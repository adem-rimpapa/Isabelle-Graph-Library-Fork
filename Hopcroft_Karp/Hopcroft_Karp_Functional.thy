theory Hopcroft_Karp_Functional
  imports Hopcroft_Karp Directed_Set_Graphs.CSR_Graph_Spec Directed_Set_Graphs.Pair_Graph_RBT
begin

provenance ai

section \<open>A Functional Instantiation of the Hopcroft-Karp Algorithm\<close>

text \<open>The algorithm of @{theory Hopcroft_Karp.Hopcroft_Karp} with purely functional data
  structures. It is complete and executable, but not meant to be efficient; the efficient
  instantiation is the imperative one, which refines the same models.

  \<^item> The vertices are the numbers below @{term n}, and @{term n} is the sentinel @{term nil}.
  \<^item> The graph is given in compressed sparse row (CSR) form (@{locale csr_graph}): a list
    \<open>bs\<close> of block starts and a list \<open>es\<close> of entries. Its functional model serves both
    as the neighbourhood collection of the breadth-first search and as the base cursors of the
    depth-first search. The cursors are functions from vertices to positions in \<open>es\<close>.
  \<^item> The mate map and the distance map are red-black trees whose lookup is completed by a default
    value (@{term n} and \<open>\<infinity>\<close>).
  \<^item> The left vertices, the seen set and the set of right vertices whose mate has been iterated
    are red-black trees.
  \<^item> The frontiers are distinct lists, built by consing.\<close>

subsection \<open>Data structures\<close>

subsubsection \<open>Maps with a default value\<close>

definition "rbt_map_upd t k v = update k v t"

definition "rbt_map_get d t k = (case lookup t k of None \<Rightarrow> d | Some x \<Rightarrow> x)"

lemma rbt_fixed_univ_map: "fixed_univ_map K M.invar rbt_map_upd (rbt_map_get d)"
  by unfold_locales (auto simp: M.map_update M.invar_update rbt_map_upd_def rbt_map_get_def)

lemma rbt_map_get_empty[simp]: "rbt_map_get d Leaf = (\<lambda>_. d)"
  by (simp add: rbt_map_get_def fun_eq_iff)

subsubsection \<open>The mate map\<close>

lemma rbt_matching_augmentation:
  "matching_augmentation {..<n} M.invar rbt_map_upd (rbt_map_get n) Leaf n"
  by (auto intro!: matching_augmentation.intro matching_augmentation_axioms.intro
                   Matching_Augmentation_Specs.intro rbt_fixed_univ_map
           simp: M.invar_def rbt_def)

subsubsection \<open>Sets of vertices\<close>

text \<open>Red-black trees whose elements lie in a universe @{term U}.\<close>

definition "rbt_set_invar U S = (vset_inv S \<and> Tree2.set_tree S \<subseteq> U)"

lemma rbt_fixed_univ_set:
  "fixed_univ_set U (rbt_set_invar U) Tree2.set_tree Leaf insert_rbt delete_rbt isin"
  by unfold_locales
     (auto simp: set.invar_empty set.invar_insert set.invar_delete set.set_empty set.set_insert
                 set.set_delete set.set_isin rbt_set_invar_def)

text \<open>The fold over a set runs over its elements in increasing order.\<close>

lemma bst_distinct_inorder:
  fixes t :: "('a::linorder \<times> 'b) tree"
  shows "Tree2.bst t \<Longrightarrow> distinct (Tree2.inorder t)"
  by (induction t) fastforce+

definition "rbt_fold f init T = foldl f init (Tree2.inorder T)"

lemma rbt_fold:
  assumes "rbt_set_invar U T"
  shows "\<exists>vs. set vs = Tree2.set_tree T \<and> distinct vs \<and>
           (\<forall>f init. rbt_fold f init T = foldl f init vs)"
proof-
  have "Tree2.bst T"
    using assms
    by (simp add: rbt_set_invar_def vset_inv_def)
  hence "distinct (Tree2.inorder T)"
    by (rule bst_distinct_inorder)
  thus ?thesis
    by (intro exI[of _ "Tree2.inorder T"]) (simp add: rbt_fold_def)
qed

subsubsection \<open>Frontiers\<close>

text \<open>A frontier is a distinct list. A push conses the vertex, and a fold runs over the list.\<close>

lemma list_frontier:
  "distinct ([]::'a list)" "set ([]::'a list) = {}"
  "\<And>x F. \<lbrakk>distinct F; x \<notin> set F\<rbrakk> \<Longrightarrow> distinct (x # F)"
  "\<And>x F. set (x # F) = Set.insert x (set F)"
  "\<And>F. F = [] \<longleftrightarrow> set F = {}"
  "\<And>F. distinct F \<Longrightarrow>
     \<exists>xs. set xs = set F \<and> distinct xs \<and> (\<forall>f init. foldl f init F = foldl f init xs)"
  by auto

subsubsection \<open>The graph in CSR form\<close>

text \<open>The end of the range of a vertex is the start of the next block.\<close>

abbreviation "csr_end bs v \<equiv> bs ! Suc v"

text \<open>The operations of the CSR model that the algorithm executes. Those of
  @{locale csr_blocks} are defined in a locale with assumptions, so their definitions are not
  code equations. Under the CSR conditions, the two agree (lemma \<open>csrf_eqs\<close>).\<close>

definition "csrf_fold bs es (c::nat \<Rightarrow> nat) v f acc =
  foldl (\<lambda>acc x. f x acc) acc (map ((!) es) [bs ! v..<bs ! Suc v])"

definition "csrf_current es (c::nat \<Rightarrow> nat) v = es ! c v"

definition "csrf_has bs (c::nat \<Rightarrow> nat) v = (c v < bs ! Suc v)"

definition "csrf_move bs (c::nat \<Rightarrow> nat) v = (if c v < bs ! Suc v then c(v := Suc (c v)) else c)"

lemma (in csr_graph) csrf_eqs:
  "csr_fold = csrf_fold B E" "csr_current = csrf_current E" "csr_has = csrf_has B"
  "csr_move = csrf_move B"
  by (simp_all add: fun_eq_iff csr_fold_def csr_list_def csrf_fold_def csr_current_def
                    csrf_current_def csr_has_def csrf_has_def csr_move_def csrf_move_def)

text \<open>The invariant of the cursors includes the CSR conditions on the lists @{term bs} and
  @{term es}. So the collection meets the specifications of the cursor layers unconditionally,
  which a global interpretation needs.\<close>

definition "csr_cur_invar n bs es c =
  (csr_graph n {..<n} bs es \<and> csr_blocks.csr_invar {..<n} bs (csr_end bs) c)"

lemma csr_fold_collection:
  "indexed_set_fold (csr_cur_invar n bs es) (csr_blocks.csr_abstract bs (csr_end bs) es) {..<n}
     (csrf_fold bs es)"
proof(unfold_locales, goal_cases)
  case (1 C i)
  then interpret csr_graph n "{..<n}" bs es
    by (simp add: csr_cur_invar_def)
  have "csr_invar C" "i \<in> {..<n}"
    using 1
    by (simp_all add: csr_cur_invar_def)
  thus ?case
    using csr.idx_fold
    by (simp add: csrf_eqs)
qed

lemma csr_cursor_collection:
  "indexed_set_cursor_independent (csr_cur_invar n bs es)
     (csr_blocks.csr_abstract bs (csr_end bs) es)
     {..<n} (csrf_current es) (csrf_has bs)
     (csr_blocks.csr_iterated bs es) (csr_blocks.csr_remaining (csr_end bs) es)
     (csrf_move bs)"
proof(intro indexed_set_cursor_independent.intro indexed_set_cursor_independent_axioms.intro)
  show "indexed_set_cursor (csr_cur_invar n bs es) (csr_blocks.csr_abstract bs (csr_end bs) es)
    {..<n}
    (csrf_current es) (csrf_has bs) (csr_blocks.csr_iterated bs es)
    (csr_blocks.csr_remaining (csr_end bs) es) (csrf_move bs)"
    unfolding csr_cur_invar_def[abs_def]
  proof(rule indexed_set_cursor_restrict)
    assume "csr_graph n {..<n} bs es"
    then interpret csr_graph n "{..<n}" bs es .
    show "indexed_set_cursor (csr_invar) (csr_blocks.csr_abstract bs (csr_end bs) es) {..<n}
      (csrf_current es) (csrf_has bs) (csr_blocks.csr_iterated bs es)
      (csr_blocks.csr_remaining (csr_end bs) es) (csrf_move bs)"
      using csr.indexed_set_cursor_axioms
      by (simp add: csrf_eqs)
  qed
next
  fix C and i j :: nat
  assume "csr_cur_invar n bs es C" "j \<noteq> i"
  then interpret csr_graph n "{..<n}" bs es
    by (simp add: csr_cur_invar_def)
  show "csrf_current es (csrf_move bs C i) j = csrf_current es C j"
    using \<open>j \<noteq> i\<close>
    by (simp add: csrf_current_def csrf_move_def)
qed

subsection \<open>The algorithm\<close>

text \<open>The parameters of the instantiation are the number @{term n} of vertices, the CSR lists
  \<open>bs\<close> and \<open>es\<close> and the set @{term left_vertices}. The graph \<open>G\<close> and its sides \<open>X\<close>
  and \<open>Y\<close> are only used in the specification. (The names \<open>L\<close>, \<open>R\<close> and \<open>B\<close> are
  taken by the red-black trees.) The constants are defined inner ones first, so that the
  definitions of the outer ones are stated in terms of the inner ones.\<close>

global_interpretation hk: Hopcroft_Karp
  where mate_K = "{..<n}" and buddy_invar = M.invar and buddy_upd = rbt_map_upd
    and mate_get = "rbt_map_get n" and mate_empty = Leaf and nil = n
    and adj_invar = "csr_cur_invar n bs es"
    and adj_abstract = "csr_blocks.csr_abstract bs (csr_end bs) es"
    and adj_K = "{..<n}" and adj_fold = "csrf_fold bs es"
    and base_invar = "csr_cur_invar n bs es"
    and base_abstract = "csr_blocks.csr_abstract bs (csr_end bs) es"
    and base_current = "csrf_current es" and base_has = "csrf_has bs"
    and base_iterated = "csr_blocks.csr_iterated bs es"
    and base_remaining = "csr_blocks.csr_remaining (csr_end bs) es"
    and base_move = "csrf_move bs" and K = "{..<n}"
    and dist_K = "{..<n}" and dist_invar = M.invar and dist_upd = rbt_map_upd
    and dist_lookup = "rbt_map_get \<infinity>"
    and vset_U = "{..<n}" and vset_invar = "rbt_set_invar {..<n}" and vset_to_set = Tree2.set_tree
    and vset_empty = Leaf and vset_insert = insert_rbt and vset_delete = delete_rbt
    and vset_isin = isin
    and U = "{..<n}" and seen_invar = "rbt_set_invar {..<n}" and seen_abstract = Tree2.set_tree
    and seen_empty = Leaf and seen_insert = insert_rbt and seen_delete = delete_rbt
    and seen_isin = isin
    and done_invar = "rbt_set_invar {..<n}" and done_abstract = Tree2.set_tree
    and done_empty = Leaf and done_insert = insert_rbt and done_delete = delete_rbt
    and done_isin = isin
    and front_U = "{..<n}" and front_invar = distinct and front_set = set and front_empty = "[]"
    and front_push = Cons and front_is_empty = "\<lambda>xs. xs = []"
    and front_iterate_rs = foldl and front_iterate_dm = foldl and front_iterate_ls = foldl
    and vset_iterate_src = rbt_fold and vset_iterate_cur = rbt_fold
    and front_iterate_search = foldl
    and G = G and L = X and R = Y and left_vertices = left_vertices
    and adj = "\<lambda>v. bs ! v" and base_init = "\<lambda>v. bs ! v" and dist_init = Leaf
  for n bs es left_vertices G X Y
  defines hkf_augment = hk.aug.augment_impl
    and hkf_invar_matching = hk.aug.invar_matching
    and hkf_matching = hk.aug.\<M>
    and hkf_adm = hk.lcs.adm
    and hkf_right_adm = hk.lcs.right_adm
    and hkf_skip = hk.lcs.skip
    and hkf_lc_current = hk.lcs.lc_current
    and hkf_lc_has = hk.lcs.lc_has
    and hkf_lc_move = hk.lcs.lc_move
    and hkf_lc_init = hk.lcs.lc_init
    and hkf_lc_invar = hk.lcs.lc_invar
    and hkf_lc_abstract = hk.lcs.lc_abstract
    and hkf_lc_iterated = hk.lcs.lc_iterated
    and hkf_lc_remaining = hk.lcs.lc_remaining
    and hkf_layered_init = hk.layered_init
    and hkf_phase = hk.hk_phase
    and hkf_loop_init = hk.loop.initial_state
    and hkf_loop = hk.loop.Hopcroft_Karp_Loop_impl
    and hkf_run = hk.Hopcroft_Karp_run
    and hkf_axiom = hk.Hopcroft_Karp_axiom
  by (intro Hopcroft_Karp.intro rbt_matching_augmentation csr_fold_collection
            csr_cursor_collection rbt_fixed_univ_map rbt_fixed_univ_set)

text \<open>The contracts of the operations on frontiers and of the folds hold, so the proofs locale
  holds under the input conditions.\<close>

lemma hk_thms:
  assumes "hkf_axiom n bs es left_vertices G X Y"
  shows "Hopcroft_Karp_thms {..<n} M.invar rbt_map_upd (rbt_map_get n) Leaf n
    (csr_cur_invar n bs es) (csr_blocks.csr_abstract bs (csr_end bs) es) {..<n}
    (csrf_fold bs es) (csr_cur_invar n bs es)
    (csr_blocks.csr_abstract bs (csr_end bs) es) (csrf_current es)
    (csrf_has bs) (csr_blocks.csr_iterated bs es)
    (csr_blocks.csr_remaining (csr_end bs) es) (csrf_move bs) {..<n}
    {..<n} M.invar rbt_map_upd (rbt_map_get \<infinity>)
    {..<n} (rbt_set_invar {..<n}) Tree2.set_tree Leaf insert_rbt delete_rbt isin
    {..<n} (rbt_set_invar {..<n}) Tree2.set_tree Leaf insert_rbt delete_rbt isin
    (rbt_set_invar {..<n}) Tree2.set_tree Leaf insert_rbt delete_rbt isin
    {..<n} distinct set [] Cons (\<lambda>xs. xs = []) foldl foldl foldl rbt_fold rbt_fold foldl
    G X Y left_vertices (\<lambda>v. bs ! v) (\<lambda>v. bs ! v) Leaf"
proof(intro Hopcroft_Karp_thms.intro Hopcroft_Karp_thms_axioms.intro hk.Hopcroft_Karp_axioms)
  show "Hopcroft_Karp.Hopcroft_Karp_axiom {..<n} (csr_cur_invar n bs es)
    (csr_blocks.csr_abstract bs (csr_end bs) es) {..<n} (csr_cur_invar n bs es)
    (csr_blocks.csr_abstract bs (csr_end bs) es) (csr_blocks.csr_iterated bs es) {..<n} {..<n}
    M.invar (rbt_map_get \<infinity>) (rbt_set_invar {..<n}) Tree2.set_tree {..<n} {..<n} G X Y
    left_vertices (\<lambda>v. bs ! v) (\<lambda>v. bs ! v) Leaf"
    using assms
    by (simp add: hkf_axiom_def)
qed (fact list_frontier(6) rbt_fold | simp)+

subsection \<open>The phase\<close>

text \<open>The breadth-first search, for a matching @{term M}.\<close>

global_interpretation bfs: Hopcroft_Karp_BFS
  where nbs_invar = "csr_cur_invar n bs es"
    and nbs_abstract = "csr_blocks.csr_abstract bs (csr_end bs) es"
    and nbs_K = "{..<n}" and nbs_fold = "csrf_fold bs es"
    and dist_K = "{..<n}" and dist_invar = M.invar and dist_upd = rbt_map_upd
    and dist_lookup = "rbt_map_get \<infinity>"
    and mate_K = "{..<n}" and nil = n and mate_invar = "hkf_invar_matching n"
    and mate_matching = "hkf_matching n" and mate_get = "rbt_map_get n"
    and front_U = "{..<n}" and front_invar = distinct and front_set = set and front_empty = "[]"
    and front_push = Cons and front_is_empty = "\<lambda>xs. xs = []"
    and G = G and L = X and R = Y
    and front_iterate_rs = foldl and front_iterate_dm = foldl and front_iterate_ls = foldl
    and vset_invar = "rbt_set_invar {..<n}" and vset_to_set = Tree2.set_tree
    and vset_iterate_src = rbt_fold and adj = "\<lambda>v. bs ! v" and left_vertices = left_vertices
    and M = M and dist_init = Leaf
  for n bs es left_vertices M G X Y
  defines hkf_bfs_free = bfs.free_vertex
    and hkf_match_step = bfs.match_step
    and hkf_right_step = bfs.right_step
    and hkf_set_dists = bfs.set_dists
    and hkf_discover = bfs.discover
    and hkf_left_step = bfs.left_step
    and hkf_src_step = bfs.src_step
    and hkf_sources = bfs.bfs_sources_set
    and hkf_bfs_init = bfs.initial_state
    and hkf_bfs = bfs.Hopcroft_Karp_BFS_impl
    and hkf_bfs_run = bfs.Hopcroft_Karp_BFS_run_impl
proof(intro Hopcroft_Karp_BFS.intro csr_fold_collection rbt_fixed_univ_map)
  show "Matching_Specs {..<n} n (hkf_invar_matching n) (hkf_matching n) (rbt_map_get n)"
    unfolding hkf_invar_matching_def hkf_matching_def
    by (rule Matching_Specs.intro)
       (fact hk.aug.matching.nil hk.aug.matching.matching hk.aug.matching.universe
             hk.aug.matching.get_partner)+
qed

text \<open>The matching specification of the mate map.\<close>

lemma hkf_matching_specs:
  "Matching_Specs {..<n} n (hkf_invar_matching n) (hkf_matching n) (rbt_map_get n)"
  unfolding hkf_invar_matching_def hkf_matching_def
  by (rule Matching_Specs.intro)
     (fact hk.aug.matching.nil hk.aug.matching.matching hk.aug.matching.universe
           hk.aug.matching.get_partner)+

text \<open>The phase, for a matching @{term M}.\<close>

global_interpretation ph: Hopcroft_Karp_Phase
  where adj_invar = "csr_cur_invar n bs es"
    and adj_abstract = "csr_blocks.csr_abstract bs (csr_end bs) es"
    and adj_K = "{..<n}" and adj_fold = "csrf_fold bs es"
    and dist_K = "{..<n}" and dist_invar = M.invar and dist_upd = rbt_map_upd
    and dist_lookup = "rbt_map_get \<infinity>"
    and mate_K = "{..<n}" and nil = n and mate_invar = "hkf_invar_matching n"
    and mate_matching = "hkf_matching n" and mate_get = "rbt_map_get n"
    and front_U = "{..<n}" and front_invar = distinct and front_set = set and front_empty = "[]"
    and front_push = Cons and front_is_empty = "\<lambda>xs. xs = []"
    and G = G and L = X and R = Y
    and front_iterate_rs = foldl and front_iterate_dm = foldl and front_iterate_ls = foldl
    and vset_invar = "rbt_set_invar {..<n}" and vset_to_set = Tree2.set_tree
    and vset_iterate_src = rbt_fold and adj = "\<lambda>v. bs ! v" and left_vertices = left_vertices
    and M = M and dist_init = Leaf
    and nbs_invar = "hkf_lc_invar n bs es left_vertices"
    and nbs_abstract = "hkf_lc_abstract n bs es left_vertices"
    and nbs_current = "hkf_lc_current n es left_vertices"
    and nbs_has = "hkf_lc_has n bs left_vertices"
    and nbs_iterated = "hkf_lc_iterated n bs es left_vertices"
    and nbs_remaining = "hkf_lc_remaining n bs es left_vertices"
    and nbs_move = "hkf_lc_move bs es left_vertices" and K = "{..<n}"
    and seen_invar = "rbt_set_invar {..<n}" and seen_abstract = Tree2.set_tree
    and seen_empty = Leaf and seen_insert = insert_rbt and seen_delete = delete_rbt
    and seen_isin = isin and U = "{..<n}"
    and layered_init = "hkf_layered_init bs es left_vertices M"
    and front_iterate_search = foldl
  for n bs es left_vertices M G X Y
  defines hkf_bfs_state = ph.phase_bfs_state
    and hkf_dists = ph.phase_dists
    and hkf_dfs_free = ph.lay.free_vertex
    and hkf_target = ph.lay.target_of
    and hkf_found = ph.dfs.hk_found
    and hkf_on_found = ph.dfs.hk_on_found
    and hkf_on_empty = ph.dfs.hk_on_empty
    and hkf_on_backtrack = ph.dfs.hk_on_backtrack
    and hkf_dfs = ph.dfs.skel.DFS_Iter_Skel_impl
    and hkf_dfs_init = ph.dfs.initial_state
    and hkf_dfs_run = ph.dfs.Hopcroft_Karp_DFS_run_impl
    and hkf_search_step = ph.search_step
    and hkf_search = ph.phase_search
    and hkf_phase_run = ph.Hopcroft_Karp_Phase_run_impl
proof(intro Hopcroft_Karp_Phase.intro bfs.Hopcroft_Karp_BFS_axioms hkf_matching_specs
            rbt_fixed_univ_set)
  show "indexed_set_cursor (hkf_lc_invar n bs es left_vertices)
    (hkf_lc_abstract n bs es left_vertices)
    {..<n} (hkf_lc_current n es left_vertices) (hkf_lc_has n bs left_vertices)
    (hkf_lc_iterated n bs es left_vertices) (hkf_lc_remaining n bs es left_vertices)
    (hkf_lc_move bs es left_vertices)"
    by unfold_locales
       (fact hk.lcs.lc.idx_partition_disjoint hk.lcs.lc.idx_partition_union hk.lcs.lc.idx_has
             hk.lcs.lc.idx_current hk.lcs.lc.idx_move_invar hk.lcs.lc.idx_move_abstract
             hk.lcs.lc.idx_move_remaining hk.lcs.lc.idx_move_iterated
             hk.lcs.lc.idx_move_remaining_other hk.lcs.lc.idx_move_iterated_other)+
qed (simp add: Hopcroft_Karp_Layered_def hkf_matching_specs)

subsection \<open>Code equations\<close>

text \<open>The definitions of the interpretations, as code equations.\<close>

lemmas hkf_code_defs[code] =
  hk.lcs.skip.simps hk.lcs.adm_def hk.lcs.right_adm_def hk.lcs.lc_current_def hk.lcs.lc_has_def
  hk.lcs.lc_move_def
  hk.lcs.lc_init_def hk.layered_init_def
  bfs.free_vertex_def bfs.match_step_def bfs.right_step_def bfs.set_dists_def bfs.discover_def
  bfs.left_step_def bfs.src_step_def bfs.bfs_sources_set_def bfs.Hopcroft_Karp_BFS_run_impl_def
  ph.phase_bfs_state_def ph.phase_dists_def ph.lay.free_vertex_def ph.lay.target_of_def
  ph.dfs.hk_on_found_def ph.dfs.hk_on_empty_def ph.dfs.hk_on_backtrack_def
  ph.dfs.initial_state_def ph.search_step_def
  ph.phase_search_def

text \<open>Code equations for the constants whose definitions refer to constants of an inner
  interpretation. The interpretations fold the inner constants first, so the heads of their
  equations are not the constants of the instantiation, e.g.\ the head of the equation of
  \<open>ph.dfs.hk_found\<close> is not @{const hkf_found}. The code equations are the equations of the
  interpretations with the heads folded, as in the imperative instantiation.

  The definitions of the outer constants mention the unfolded inner ones. Folded with the
  definitions of the inner constants, they fold the heads. The search has to be folded in two
  steps, since its head contains the head of the target test.\<close>

lemmas hkf_found_fold = hkf_found_def[folded hkf_dists_def]

lemmas hkf_dfs_fold = hkf_dfs_def[folded hkf_dists_def hkf_found_fold hkf_on_found_def
    hkf_on_empty_def hkf_on_backtrack_def]

lemmas hkf_dfs_run_fold = hkf_dfs_run_def[folded hkf_dists_def]

lemmas hkf_loop_fold = hkf_loop_def[folded hkf_augment_def hkf_phase_def]

lemmas hkf_run_fold = hkf_run_def[folded hkf_augment_def hkf_phase_def hkf_loop_init_def]

lemmas hkf_found_code[code] = ph.dfs.hk_found_def[folded hkf_found_fold]

lemmas hkf_dfs_code[code] =
  ph.dfs.skel.DFS_Iter_Skel_impl.simps[folded hkf_found_fold, folded hkf_dfs_fold]

lemmas hkf_dfs_run_code[code] =
  ph.dfs.Hopcroft_Karp_DFS_run_impl_def[folded hkf_found_fold, folded hkf_dfs_fold hkf_dfs_run_fold]

lemmas hkf_phase_run_code[code] = ph.Hopcroft_Karp_Phase_run_impl_def[folded hkf_dfs_run_fold]

lemmas hkf_phase_code[code] = hk.hk_phase_def[folded hkf_phase_run_def]

lemmas hkf_loop_code[code] = hk.loop.Hopcroft_Karp_Loop_impl.simps[folded hkf_loop_fold]

lemmas hkf_run_code[code] =
  hk.loop.Hopcroft_Karp_Loop_run_impl_def[folded hkf_run_fold hkf_loop_fold]

subsection \<open>Correctness\<close>

text \<open>Under the input conditions, the result is a maximum cardinality matching.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> hkf_correct:
  assumes "hkf_axiom n bs es left_vertices G X Y"
  shows "max_card_matching G (hkf_matching n (current_matching (hkf_run n bs es left_vertices)))"
    "hkf_invar_matching n G (current_matching (hkf_run n bs es left_vertices))"
  using Hopcroft_Karp_thms.Hopcroft_Karp_correct[OF hk_thms[OF assms]]
  by (simp_all add: hkf_matching_def hkf_invar_matching_def hkf_run_def)

text \<open>The input can also be given by the CSR lists and the left vertices alone. The neighbours of
  a vertex are the entries of its range; the graph has the edges from the left vertices to their
  neighbours; and the right side consists of these neighbours. The input conditions are then:
  the CSR conditions, all entries are vertices, the left vertices form a valid set, and no left
  vertex is a neighbour of a left vertex.\<close>

definition "csr_nbs bs es v = set (map ((!) es) [bs ! v..<bs ! Suc v])"

definition "hkf_graph bs es left_vertices =
  {{l, r} | l r. l \<in> Tree2.set_tree left_vertices \<and> r \<in> csr_nbs bs es l}"

definition "hkf_right bs es left_vertices = (\<Union>l\<in>Tree2.set_tree left_vertices. csr_nbs bs es l)"

definition "hkf_input n bs es left_vertices =
  (csr_graph n {..<n} bs es \<and> set es \<subseteq> {..<n} \<and> rbt_set_invar {..<n} left_vertices \<and>
   (\<forall>l\<in>Tree2.set_tree left_vertices. csr_nbs bs es l \<inter> Tree2.set_tree left_vertices = {}))"

lemma hkf_input_axiom:
  assumes "hkf_input n bs es left_vertices"
  shows "hkf_axiom n bs es left_vertices (hkf_graph bs es left_vertices)
    (Tree2.set_tree left_vertices) (hkf_right bs es left_vertices)"
proof-
  let ?X = "Tree2.set_tree left_vertices" and ?Y = "hkf_right bs es left_vertices"
    and ?G = "hkf_graph bs es left_vertices"
  have inp: "csr_graph n {..<n} bs es" "set es \<subseteq> {..<n}" "rbt_set_invar {..<n} left_vertices"
    "\<And>l. l \<in> ?X \<Longrightarrow> csr_nbs bs es l \<inter> ?X = {}"
    using assms
    by (auto simp: hkf_input_def)
  interpret csr_graph n "{..<n}" bs es
    by (rule inp(1))
  have abstract: "csr_abstract c v = csr_nbs bs es v" for c v
    by (simp add: csr_abstract_eq csr_nbs_def)
  have X: "?X \<subseteq> {..<n}"
    using inp(3)
    by (simp add: rbt_set_invar_def)
  have Y: "?Y \<subseteq> {..<n}"
  proof
    fix r
    assume "r \<in> ?Y"
    then obtain l i where r: "l \<in> ?X" "bs ! l \<le> i" "i < bs ! Suc l" "r = es ! i"
      by (auto simp: hkf_right_def csr_nbs_def)
    moreover have "bs ! Suc l \<le> length es"
      using B_bound[of l] X r(1)
      by auto
    ultimately have "r \<in> set es"
      by simp
    thus "r \<in> {..<n}"
      using inp(2)
      by blast
  qed
  have disj: "?X \<inter> ?Y = {}"
    using inp(4)
    by (auto simp: hkf_right_def)
  have bip: "bipartite ?G ?X ?Y"
    by (rule bipartiteI[OF disj]) (auto simp: hkf_graph_def hkf_right_def)
  have nbs: "csr_abstract (\<lambda>v. bs ! v) l = {r. {l, r} \<in> ?G}" if "l \<in> ?X" for l
  proof(intro equalityI subsetI)
    fix r
    assume "r \<in> csr_abstract (\<lambda>v. bs ! v) l"
    thus "r \<in> {r. {l, r} \<in> ?G}"
      using that
      by (auto simp: abstract hkf_graph_def)
  next
    fix r
    assume "r \<in> {r. {l, r} \<in> ?G}"
    then obtain l' r' where e: "{l, r} = {l', r'}" "l' \<in> ?X" "r' \<in> csr_nbs bs es l'"
      by (auto simp: hkf_graph_def)
    have "l' = l \<and> r' = r"
    proof(rule ccontr)
      assume "\<not> (l' = l \<and> r' = r)"
      hence "r' = l"
        using e(1)
        by (auto simp: doubleton_eq_iff)
      thus False
        using inp(4)[OF e(2)] e(3) that
        by blast
    qed
    thus "r \<in> csr_abstract (\<lambda>v. bs ! v) l"
      using e(3)
      by (simp add: abstract)
  qed
  have "finite ?Y"
    using Y finite_subset
    by blast
  moreover have "csr_cur_invar n bs es (\<lambda>v. bs ! v)"
    using csr_init_invar
    by (simp add: csr_cur_invar_def inp(1))
  moreover have "finite (csr_abstract (\<lambda>v. bs ! v) v)" for v
    by (simp add: abstract csr_nbs_def)
  ultimately show ?thesis
    using bip inp(3) X Y nbs csr_init_iterated
    by (simp add: hk.Hopcroft_Karp_axiom_def M.invar_def rbt_def)
qed

theorem \<^marker>\<open>provenance ai_human\<close> hkf_max_card_matching:
  assumes "hkf_input n bs es left_vertices"
  shows "max_card_matching (hkf_graph bs es left_vertices)
           (hkf_matching n (current_matching (hkf_run n bs es left_vertices)))"
  by (rule hkf_correct(1)[OF hkf_input_axiom[OF assms]])

subsection \<open>A small example\<close>

text \<open>The left vertices \<open>0, 1, 2\<close> and the right vertices \<open>3, 4, 5\<close>, with the edges
  \<open>{0, 3}\<close>, \<open>{0, 4}\<close>, \<open>{1, 3}\<close>, \<open>{2, 3}\<close> and \<open>{2, 5}\<close>.\<close>

definition "ex_bs = [0, 2, 3, 5, 5, 5, 5::nat]"
definition "ex_es = [3, 4, 3, 3, 5::nat]"
definition "ex_left = foldr insert_rbt [0, 1, 2::nat] Leaf"

text \<open>The run returns the mate map of the perfect matching \<open>{0, 4}\<close>, \<open>{1, 3}\<close>,
  \<open>{2, 5}\<close>.\<close>

value "Tree2.inorder (current_matching (hkf_run 6 ex_bs ex_es ex_left))"

lemma ex_run: "Tree2.inorder (current_matching (hkf_run 6 ex_bs ex_es ex_left)) =
  [(0, 4), (1, 3), (2, 5), (3, 1), (4, 0), (5, 2)]"
  by eval

text \<open>The input conditions hold, so the result is a maximum cardinality matching.\<close>

lemma ex_csr: "csr_graph 6 {..<6} ex_bs ex_es"
  by unfold_locales
     (auto simp: ex_bs_def ex_es_def less_Suc_eq numeral_eq_Suc inj_on_def)

lemma ex_input_executable:
  "set ex_es \<subseteq> set [0..<6] \<and> vset_inv ex_left \<and> Tree2.set_tree ex_left \<subseteq> set [0..<6] \<and>
   (\<forall>l\<in>Tree2.set_tree ex_left. csr_nbs ex_bs ex_es l \<inter> Tree2.set_tree ex_left = {})"
  by eval

lemma ex_input: "hkf_input 6 ex_bs ex_es ex_left"
proof-
  have eq: "{..<6::nat} = set [0..<6]"
    by (simp only: lessThan_atLeast0 atLeastLessThan_upt)
  show ?thesis
    using ex_csr ex_input_executable
    unfolding hkf_input_def rbt_set_invar_def eq
    by blast
qed

theorem ex_max_card_matching:
  "max_card_matching (hkf_graph ex_bs ex_es ex_left)
     (hkf_matching 6 (current_matching (hkf_run 6 ex_bs ex_es ex_left)))"
  by (rule hkf_max_card_matching[OF ex_input])

export_code hkf_run in SML module_name Hopcroft_Karp_Functional

end
