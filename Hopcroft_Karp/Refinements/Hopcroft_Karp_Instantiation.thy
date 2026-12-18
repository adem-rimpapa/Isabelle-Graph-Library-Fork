theory Hopcroft_Karp_Instantiation
  imports
    Hopcroft_Karp_Imperative
    Directed_Set_Graphs.CSR_Edge_Input
    Data_Structures.Imp_Array_Fun
    Data_Structures.Imp_Bool_Set_Iterate
    Data_Structures.Imp_Array_Stack
begin

provenance ai

section \<open>An Imperative Instantiation of the Hopcroft-Karp Algorithm\<close>

text \<open>The imperative algorithm of @{theory Hopcroft_Karp.Hopcroft_Karp_Imperative} is
  instantiated with data structures of fixed size, allocated once at the beginning. The vertices
  are the numbers below \<open>n\<close>.

  \<^item> The mate map is an array of size \<open>n\<close> that holds the mates themselves
    (@{const array_fun_assn}); a free vertex has the mate \<open>n\<close>, the sentinel @{term nil}.
  \<^item> The distance map is an array of size \<open>n\<close> of natural numbers, with the sentinel \<open>n + 1\<close>
    for \<open>\<infinity>\<close> (@{const dist_dec}).
  \<^item> The left vertices, the seen set and the done set are Boolean arrays of size \<open>n\<close>
    (@{const bool_array_set_assn}); the left vertices are iterated in increasing order.
  \<^item> The frontiers are arrays of size \<open>n\<close> with a fill pointer (below), the stack of the
    depth-first search is an array of size \<open>n\<close> with a stack pointer (@{const ars_assn}), and the
    path store is an array of size \<open>n + n div 2\<close>.
  \<^item> The graph is given in compressed sparse row (CSR) form: the start array \<open>B\<close> and the array
    \<open>E\<close> of the right endpoints of the edges, grouped by their left endpoints. The breadth-first
    search folds over the blocks (@{const csr_fold_imp}); the depth-first search uses the cursor
    array \<open>C\<close> (@{const csr_has_imp} etc.), which is reset to the block starts in each phase.

  The functional ADT types become the functional models that these data structures represent:
  total functions on the universe \<open>{..<n}\<close>, subsets of it, lists and the cursor functions of the
  CSR. The functional models are not executed.\<close>

section \<open>Frontiers as Arrays with a Fill Pointer\<close>

text \<open>A frontier is the list of the vertices pushed so far, distinct and below \<open>n\<close>. It is held
  in an array of size \<open>n\<close>, from the start, with the fill pointer in a reference. A push writes at
  the fill pointer; the frontier is iterated in the order of the list. The iterator carries the
  array, the fill pointer and the next position.\<close>

definition "afr_invar n F = (distinct F \<and> set F \<subseteq> {..<n})"

definition "afr_push x F = F @ [x]"

definition afr_assn :: "nat \<Rightarrow> nat list \<Rightarrow> nat array \<times> nat ref \<Rightarrow> assn" where
  "afr_assn n F = (\<lambda>(Fa, Fr). \<exists>\<^sub>Axs. Fa \<mapsto>\<^sub>a xs * Fr \<mapsto>\<^sub>r length F *
                                   \<up>(length xs = n \<and> take (length F) xs = F))"

definition afr_new :: "nat \<Rightarrow> (nat array \<times> nat ref) Heap" where
  "afr_new n = do { Fa \<leftarrow> Array.new n 0; Fr \<leftarrow> ref 0; return (Fa, Fr) }"

definition afr_clear :: "nat array \<times> nat ref \<Rightarrow> unit Heap" where
  "afr_clear = (\<lambda>(Fa, Fr). (Fr := 0))"

definition afr_push_imp :: "nat array \<times> nat ref \<Rightarrow> nat \<Rightarrow> unit Heap" where
  "afr_push_imp = (\<lambda>(Fa, Fr) x. do { l \<leftarrow> !Fr; _ \<leftarrow> Array.upd l x Fa; Fr := Suc l })"

definition afr_is_empty_imp :: "nat array \<times> nat ref \<Rightarrow> bool Heap" where
  "afr_is_empty_imp = (\<lambda>(Fa, Fr). do { l \<leftarrow> !Fr; return (l = 0) })"

definition afr_it_init :: "nat array \<times> nat ref \<Rightarrow> (nat array \<times> nat \<times> nat) Heap" where
  "afr_it_init = (\<lambda>(Fa, Fr). do { l \<leftarrow> !Fr; return (Fa, l, 0) })"

definition afr_it_has_next :: "nat array \<times> nat \<times> nat \<Rightarrow> bool Heap" where
  "afr_it_has_next = (\<lambda>(Fa, l, i). return (i < l))"

definition afr_it_next :: "nat array \<times> nat \<times> nat \<Rightarrow> (nat \<times> nat array \<times> nat \<times> nat) Heap" where
  "afr_it_next = (\<lambda>(Fa, l, i). do { x \<leftarrow> Array.nth Fa i; return (x, (Fa, l, Suc i)) })"

definition afr_is_it ::
  "nat list \<Rightarrow> nat array \<times> nat ref \<Rightarrow> nat list \<Rightarrow> nat array \<times> nat \<times> nat \<Rightarrow> assn" where
  "afr_is_it F Fi xs it = (case Fi of (Fa, Fr) \<Rightarrow> case it of (a, l, i) \<Rightarrow>
     \<up>(a = Fa \<and> l = length F \<and> i \<le> l \<and> xs = drop i F))"

lemma afr_take_upd:
  assumes "l < length xs"
  shows "list_update (take (Suc l) xs) l x = take l xs @ [x]"
  using assms
  by (simp add: take_Suc_conv_app_nth list_update_append)

lemma afr_push_length:
  assumes "afr_invar n F" "x < n" "x \<notin> set F"
  shows "length F < n"
proof-
  have "card (insert x (set F)) \<le> card {..<n}"
    using assms(1,2)
    by (intro card_mono) (auto simp: afr_invar_def)
  thus ?thesis
    using assms(1,3) distinct_card[of F]
    by (simp add: afr_invar_def)
qed

lemma afr_new_rule: "<emp> afr_new n <afr_assn n []>"
  unfolding afr_new_def afr_assn_def
  by sep_auto

lemma afr_frontier_imp:
  "frontier_imp {..<n} (afr_invar n) set [] afr_push (\<lambda>F. F = []) id (afr_assn n) afr_clear
     afr_push_imp afr_is_empty_imp afr_is_it afr_it_init afr_it_has_next afr_it_next"
proof(unfold_locales, goal_cases)
  case (1 F)
  thus ?case
    by simp
next
  case (2 F)
  thus ?case
    by (simp add: afr_invar_def)
next
  case (3 F Fi)
  show ?case
    by (cases Fi) (sep_auto simp: afr_assn_def afr_clear_def)
next
  case (4 F x Fi)
  hence l: "length F < n"
    by (intro afr_push_length) auto
  show ?case
    using l
    by (cases Fi) (sep_auto simp: afr_assn_def afr_push_imp_def afr_push_def afr_take_upd)
next
  case (5 F Fi)
  show ?case
    by (cases Fi) (sep_auto simp: afr_assn_def afr_is_empty_imp_def)
next
  case (6 F Fi)
  show ?case
    by (cases Fi) (sep_auto simp: afr_assn_def afr_it_init_def afr_is_it_def)
next
  case (7 F Fi x xs it)
  obtain Fa Fr where Fi: "Fi = (Fa, Fr)"
    by fastforce
  obtain a l i where it: "it = (a, l, i)"
    by (cases it) auto
  have nth: "ys ! i = x" if "take (length F) ys = F" "drop i F = x # xs" for ys
  proof-
    have "i < length F" "F ! i = x"
      using that(2) Cons_nth_drop_Suc[of i F]
      by (cases "i < length F"; simp)+
    thus ?thesis
      using that(1) nth_take[of i "length F" ys]
      by simp
  qed
  have drop: "drop (Suc i) F = xs" if "drop i F = x # xs"
    using that Cons_nth_drop_Suc[of i F]
    by (cases "i < length F") simp_all
  have less: "i < length F" if "drop i F = x # xs"
    using that
    by (cases "i < length F") simp_all
  show ?case
    unfolding Fi it afr_assn_def afr_is_it_def afr_it_next_def
    by (sep_auto simp: nth drop less Suc_leI)
next
  case (8 F Fi xs it)
  show ?case
    by (cases Fi, cases it) (sep_auto simp: afr_is_it_def afr_it_has_next_def)
next
  case (9 F Fi xs it)
  show ?case
    by (cases Fi, cases it) (sep_auto simp: afr_is_it_def)
qed

section \<open>The Code\<close>

subsection \<open>Further operations\<close>

text \<open>Resetting all cursors of the CSR to the block starts, in place.\<close>

definition csr_reset_all_imp :: "nat \<Rightarrow> nat array \<times> nat array \<times> nat array \<Rightarrow> unit Heap" where
  "csr_reset_all_imp n = (\<lambda>(Ba, Ea, Ca). copy_prefix_imp n Ba Ca 0)"

text \<open>The fold over a block, on the cursor handle: the cursor array is not read.\<close>

definition csr_cfold_imp ::
  "nat array \<times> nat array \<times> nat array \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'a Heap) \<Rightarrow> 'a \<Rightarrow> 'a Heap" where
  "csr_cfold_imp = (\<lambda>(Ba, Ea, Ca). csr_fold_imp (Ba, Ea))"

lemma csr_cfold_imp_inline[code_unfold]:
  "csr_cfold_imp (Ba, Ea, Ca) v f acc = csr_fold_imp (Ba, Ea) v f acc"
  by (simp add: csr_cfold_imp_def)

text \<open>The set of the left vertices: the first endpoints of the edges are inserted into a Boolean
  array.\<close>

partial_function \<^marker>\<open>provenance ai_human\<close> (heap) hk_insert_lefts :: "nat array \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool array \<Rightarrow> unit Heap"
  where
  "hk_insert_lefts Fa i m s =
     (if i < m then do {
        v \<leftarrow> Array.nth Fa i;
        bool_array_set_insert_imp v s;
        hk_insert_lefts Fa (Suc i) m s }
      else return ())"

subsection \<open>The algorithm\<close>

text \<open>The global interpretation of the code locale with the operations of the data structures.
  The programs become constants with the number of vertices as the only parameter.\<close>

global_interpretation \<^marker>\<open>provenance ai_human\<close> hk_csr: Hopcroft_Karp_imp_code
  where nil = n and dinf = "Suc n" and mate_get_imp = array_fun_lookup_imp
    and dist_get_imp = array_fun_lookup_imp and dist_upd_imp = array_fun_upd_imp
    and adj_fold_imp = csr_cfold_imp
    and front_clear_imp = afr_clear and front_push_imp = afr_push_imp
    and front_is_empty_imp = afr_is_empty_imp and front_it_init = afr_it_init
    and front_it_has_next = afr_it_has_next and front_it_next = afr_it_next
    and left_it_init = bool_array_set_it_init and left_it_has_next = bool_array_set_it_has_next
    and left_it_next = bool_array_set_it_next and vset_isin_imp = bool_array_set_isin_imp
    and base_has_imp = csr_has_imp and base_current_imp = csr_current_imp
    and base_move_imp = csr_move_imp and base_reset_imp = "csr_reset_all_imp n"
    and done_isin_imp = bool_array_set_isin_imp and done_insert_imp = bool_array_set_insert_imp
    and done_clear_imp = "bool_array_set_clear_unit n"
    and dist_clear_imp = "array_fun_clear_unit (Suc n) n"
    and seen_isin_imp = bool_array_set_isin_imp and seen_insert_imp = bool_array_set_insert_imp
    and seen_clear_imp = "bool_array_set_clear_unit n"
    and stack_is_empty_imp = ars_is_empty_imp and stack_top_imp = ars_top_imp
    and stack_push_imp = ars_push_imp and stack_pop_imp = ars_pop_imp
    and mate_upd_imp = array_fun_upd_imp
  for n
  defines hk_csr_match_step = hk_csr.bfs.match_step_imp
    and hk_csr_right_step = hk_csr.bfs.right_step_imp
    and hk_csr_set_dists = hk_csr.bfs.set_dists_imp
    and hk_csr_discover = hk_csr.bfs.discover_imp
    and hk_csr_left_step = hk_csr.bfs.left_step_imp
    and hk_csr_bfs_loop = hk_csr.bfs.bfs_loop_imp
    and hk_csr_src_step = hk_csr.bfs.src_step_imp
    and hk_csr_sources = hk_csr.bfs.sources_imp
    and hk_csr_bfs = hk_csr.bfs.bfs_imp
    and hk_csr_skip_loop = hk_csr.lcc.skip_loop_imp
    and hk_csr_skip = hk_csr.lcc.skip_imp
    and hk_csr_lc_has = hk_csr.lcc.lc_has_imp
    and hk_csr_lc_current = hk_csr.lcc.lc_current_imp
    and hk_csr_lc_move = hk_csr.lcc.lc_move_imp
    and hk_csr_lc_target = hk_csr.lcc.lc_target_imp
    and hk_csr_lc_init = hk_csr.lcc.lc_init_imp
    and hk_csr_dfs_loop = hk_csr.dfs.dfs_loop_imp
    and hk_csr_dfs = hk_csr.dfs.dfs_imp
    and hk_csr_copy_stack = hk_csr.copy_stack_imp
    and hk_csr_store_path = hk_csr.store_path_imp
    and hk_csr_search_step = hk_csr.search_step_imp
    and hk_csr_phase = hk_csr.phase_imp
    and hk_csr_augment_path = hk_csr.augment_path_imp
    and hk_csr_paths_is_empty = hk_csr.paths_is_empty_imp
    and hk_csr_augment_all = hk_csr.loop.augment_all_imp
    and hk_csr_loop = hk_csr.loop.hk_loop_imp
    and hk_csr_run_loop = hk_csr.loop.hk_run_imp
    and hk_csr_main = hk_csr.hopcroft_karp_imp
  done

subsection \<open>Initialisation\<close>

text \<open>The final program takes the number of vertices \<open>n\<close> and the arrays \<open>Fa\<close>, \<open>Ta\<close> of the
  left and the right endpoints of the edges. It builds the CSR of the right endpoints grouped by
  the left endpoints and the set of the left vertices, allocates all other data structures and
  runs the algorithm. It returns the mate array, with \<open>n\<close> for a free vertex. This is the only
  place with allocations.\<close>

definition \<^marker>\<open>provenance ai_human\<close> hopcroft_karp_csr_run :: "nat \<Rightarrow> nat array \<Rightarrow> nat array \<Rightarrow> nat array Heap" where
  "hopcroft_karp_csr_run n Fa Ta = do {
     (Ba, Ea) \<leftarrow> csr_build_heads n (Fa, Ta) 0;
     Ca \<leftarrow> csr_cursor_init n Ba;
     m \<leftarrow> Array.len Fa;
     Li \<leftarrow> Array.new n False;
     hk_insert_lefts Fa 0 m Li;
     Mi \<leftarrow> Array.new n n;
     Di \<leftarrow> Array.new n (Suc n);
     Fc \<leftarrow> afr_new n;
     Fn \<leftarrow> afr_new n;
     Si \<leftarrow> Array.new n False;
     Ki \<leftarrow> ars_empty_imp n 0;
     Doi \<leftarrow> Array.new n False;
     Pa \<leftarrow> Array.new (n + n div 2) 0;
     _ \<leftarrow> hk_csr_main n Mi Di Li Fc Fn Si Ki (Ba, Ea, Ca) Doi Pa;
     return Mi }"

subsection \<open>Code equations\<close>

text \<open>The recursive programs of the interpretations, as code equations.\<close>

declare hk_insert_lefts.simps[code] iter_fold.simps[code] bool_array_set_scan.simps[code]
  hk_csr.bfs.bfs_loop_imp.simps[code] hk_csr.lcc.skip_loop_imp.simps[code]
  hk_csr.copy_stack_imp.simps[code] hk_csr.augment_path_imp.simps[code]

text \<open>The depth-first search and the top loop are interpretations whose parameters are programs of
  other interpretations: the cursor operations and the phase. The interpretation folds these
  parameters first, so the heads of the equations of the depth-first search and of the top loop
  are not the constants of the instantiation, e.g.\ the head of the equation of
  \<open>hk_csr.dfs.dfs_loop_imp\<close> is not @{const hk_csr_dfs_loop}. The code equations are the
  equations of the interpretation with the heads folded.

  The definitions of the depth-first search mention the unfolded cursor operations. Folded with
  the definitions of the cursor operations, they fold the heads.\<close>

lemmas hk_csr_dfs_loop_fold = hk_csr_dfs_loop_def[folded hk_csr_lc_target_def hk_csr_lc_has_def
    hk_csr_lc_current_def hk_csr_lc_move_def]

lemmas hk_csr_dfs_fold = hk_csr_dfs_def[folded hk_csr_lc_target_def hk_csr_lc_has_def
    hk_csr_lc_current_def hk_csr_lc_move_def]

lemmas hk_csr_dfs_loop_code[code] = hk_csr.dfs.dfs_loop_imp.simps[folded hk_csr_dfs_loop_fold]

lemmas hk_csr_dfs_code[code] = hk_csr.dfs.dfs_imp_def[folded hk_csr_dfs_fold hk_csr_dfs_loop_fold]

lemmas hk_csr_search_step_code[code] = hk_csr.search_step_imp_def[folded hk_csr_dfs_fold]

text \<open>The definitions of the top loop abstract over the data of the phase (the \<open>for\<close> variables
  of the sublocale), so they do not match the applied heads; the folding equations are stated with
  the arguments.\<close>

lemma hk_csr_augment_all_fold:
  "hk_csr.loop.augment_all_imp Pa n = hk_csr_augment_all n Pa"
  by (simp add: hk_csr_augment_all_def hk_csr_paths_is_empty_def hk_csr_augment_path_def)

lemma hk_csr_loop_fold:
  "hk_csr.loop.hk_loop_imp n Di Li Fc Fn Si Ki Bi Doi Pa = hk_csr_loop n Di Li Fc Fn Si Ki Bi Doi Pa"
  by (simp add: hk_csr_loop_def hk_csr_phase_def hk_csr_paths_is_empty_def hk_csr_augment_path_def)

lemmas hk_csr_augment_all_code[code] =
  hk_csr.loop.augment_all_imp.simps[unfolded hk_csr_augment_all_fold]

lemmas hk_csr_loop_code[code] =
  hk_csr.loop.hk_loop_imp.simps[unfolded hk_csr_loop_fold hk_csr_augment_all_fold]

lemmas hk_csr_main_code[code] =
  hk_csr.hopcroft_karp_imp_def[unfolded hk_csr.loop.hk_run_imp_def hk_csr_loop_fold]

export_code hopcroft_karp_csr_run checking SML_imp

section \<open>Correctness\<close>

subsection \<open>The functional models\<close>

text \<open>The folds over a set of vertices run in increasing order.\<close>

definition "hk_set_fold f init V = foldl f init (sorted_list_of_set V)"

subsection \<open>The input\<close>

text \<open>The input consists of the number \<open>n\<close> of vertices and the lists @{term fs}, @{term ts} of
  the left and the right endpoints of the edges. The endpoints are below \<open>n\<close>, no vertex is both a
  left and a right endpoint, and there are no parallel edges. The left vertices are the first
  endpoints, the right vertices the second ones.\<close>

locale \<^marker>\<open>provenance ai_human\<close> hk_csr_input =
  fixes n :: nat
    and fs :: "nat list"
    and ts :: "nat list"
  assumes ts_length: "length ts = length fs"
    and fs_below: "set fs \<subseteq> {..<n}"
    and ts_below: "set ts \<subseteq> {..<n}"
    and sides_disjoint: "set fs \<inter> set ts = {}"
    and no_parallel: "distinct (zip fs ts)"
begin

abbreviation "L \<equiv> set fs"
abbreviation "R \<equiv> set ts"

definition \<^marker>\<open>provenance ai_human\<close> "G = {{fs ! i, ts ! i} | i. i < length fs}"

lemma edge_unique:
  "\<lbrakk>i < length fs; j < length fs; fs ! i = fs ! j; ts ! i = ts ! j\<rbrakk> \<Longrightarrow> i = j"
  using ts_length nth_eq_iff_index_eq[OF no_parallel, of i j]
  by simp

lemma ts_R: "i < length fs \<Longrightarrow> ts ! i \<in> R"
  using ts_length
  by simp

lemma bipartite_G: "bipartite G L R"
  unfolding bipartite_def G_def
  using ts_R sides_disjoint
  by (fastforce simp: doubleton_eq_iff)

lemma neighbours_G: "v \<in> L \<Longrightarrow> {u. {v, u} \<in> G} = {ts ! i | i. i < length fs \<and> fs ! i = v}"
  using ts_R sides_disjoint
  by (auto simp: G_def doubleton_eq_iff)

lemma card_LR: "card (L \<union> R) \<le> n"
  using card_mono[of "{..<n}" "L \<union> R"] fs_below ts_below
  by simp

subsubsection \<open>The CSR representation\<close>

sublocale ei: csr_edge_input n fs ts "e_src fs" src_imp
  by unfold_locales
     (use ts_length fs_below ts_below src_imp_rule[of _ fs ts] in auto)

text \<open>The block of a vertex holds the indices of its edges.\<close>

lemma block_edges:
  assumes "v < n"
  shows "(!) ei.inp.E_spec ` {ei.inp.B_spec ! v..<ei.inp.B_spec ! Suc v} =
         {i. i < length fs \<and> fs ! i = v}"
  using ei.block_key[OF assms]
  by (auto simp: edges_def e_src_def)

text \<open>The CSR holds the second endpoints of the edges.\<close>

definition "Et = map (e_tgt fs ts) ei.inp.E_spec"

lemma Et_nth: "j < length ei.inp.E_spec \<Longrightarrow> Et ! j = ts ! (ei.inp.E_spec ! j)"
  using ei.E_spec_ids[of "ei.inp.E_spec ! j"]
  by (simp add: Et_def)

text \<open>There are no parallel edges, so the second endpoints are distinct within each block.\<close>

lemma Et_block_inj:
  assumes "v < n"
  shows "inj_on ((!) Et) {ei.inp.B_spec ! v..<ei.inp.B_spec ! Suc v}"
proof(rule inj_onI)
  fix j j'
  assume "j \<in> {ei.inp.B_spec ! v..<ei.inp.B_spec ! Suc v}"
    "j' \<in> {ei.inp.B_spec ! v..<ei.inp.B_spec ! Suc v}" "Et ! j = Et ! j'"
  moreover from this(1,2) have "ei.inp.E_spec ! j \<in> {i. i < length fs \<and> fs ! i = v}"
    "ei.inp.E_spec ! j' \<in> {i. i < length fs \<and> fs ! i = v}"
    using block_edges[OF assms]
    by blast+
  ultimately show "j = j'"
    using ei.B_spec_bound[OF assms] ei.E_spec_distinct
          edge_unique[of "ei.inp.E_spec ! j" "ei.inp.E_spec ! j'"]
    by (auto simp: Et_nth nth_eq_iff_index_eq)
qed

sublocale graph: csr_graph_imp n "{..<n}" ei.inp.B_spec Et
proof(unfold_locales, goal_cases)
  case 1
  show ?case
    by simp
next
  case 2
  show ?case
    by (rule ei.inp.length_B_spec)
next
  case (3 v)
  thus ?case
    by (simp add: ei.inp.B_spec_nth ei.inp.start_mono)
next
  case (4 v)
  thus ?case
    by (simp add: Et_def ei.B_spec_bound)
next
  case (5 v)
  show ?case
    by (rule order.refl)
next
  case (6 v)
  thus ?case
    by (rule Et_block_inj)
qed

lemma csr_abstract_targets:
  assumes "v < n"
  shows "graph.csr_abstract c v = {ts ! i | i. i < length fs \<and> fs ! i = v}"
proof-
  have "graph.csr_abstract c v =
        (\<lambda>j. ts ! (ei.inp.E_spec ! j)) ` {ei.inp.B_spec ! v..<ei.inp.B_spec ! Suc v}"
    unfolding graph.csr_abstract_eq
    using ei.B_spec_bound[OF assms]
    by (intro image_cong refl) (simp add: Et_nth)
  also have "\<dots> = (!) ts ` (!) ei.inp.E_spec ` {ei.inp.B_spec ! v..<ei.inp.B_spec ! Suc v}"
    by (simp add: image_image)
  also have "\<dots> = (!) ts ` {i. i < length fs \<and> fs ! i = v}"
    by (simp only: block_edges[OF assms])
  finally show ?thesis
    by blast
qed

lemma csr_build_rule:
  "<Fa \<mapsto>\<^sub>a fs * Ta \<mapsto>\<^sub>a ts> csr_build_heads n (Fa, Ta) 0
   <\<lambda>(Ba, Ea). Fa \<mapsto>\<^sub>a fs * Ta \<mapsto>\<^sub>a ts * Ba \<mapsto>\<^sub>a ei.inp.B_spec * Ea \<mapsto>\<^sub>a Et>"
  unfolding csr_build_heads[symmetric] Et_def
  by (rule ei.csr_build_heads_rule)

abbreviation "B0 \<equiv> (\<lambda>v. ei.inp.B_spec ! v)"

end

text \<open>The base cursors of the CSR are independent of each other.\<close>

lemma (in csr_graph) csr_cursor_independent:
  "indexed_set_cursor_independent csr_invar csr_abstract K csr_current csr_has csr_iterated
     csr_remaining csr_move"
  by (intro indexed_set_cursor_independent.intro indexed_set_cursor_independent_axioms.intro
            csr.indexed_set_cursor_axioms)
     (simp add: csr_current_def csr_move_def)

context hk_csr_input
begin

subsection \<open>The specifications of the data structures\<close>

text \<open>The mate map, the functional parts of the algorithm, and the operations on the CSR.\<close>

lemma mate_aug: "matching_augmentation {..<n} (\<lambda>_. True) array_fun_upd array_fun_lookup (\<lambda>_. n) n"
  by (intro matching_augmentation.intro Matching_Augmentation_Specs.intro
            array_fun_fixed_univ_map matching_augmentation_axioms.intro)
     (simp_all add: array_fun_lookup_def)

lemma hk_locale:
  "Hopcroft_Karp {..<n} (\<lambda>_. True) array_fun_upd array_fun_lookup (\<lambda>_. n) n graph.csr_invar
     graph.csr_abstract {..<n} graph.csr_fold graph.csr_invar graph.csr_abstract graph.csr_current
     graph.csr_has graph.csr_iterated graph.csr_remaining graph.csr_move {..<n} {..<n} (\<lambda>_. True)
     array_fun_upd array_fun_lookup {..<n} (\<lambda>X. X \<subseteq> {..<n}) id {} insert (\<lambda>x X. X - {x})
     (\<lambda>X x. x \<in> X) {..<n} (\<lambda>X. X \<subseteq> {..<n}) id {} insert (\<lambda>x X. X - {x}) (\<lambda>X x. x \<in> X)
     (\<lambda>X. X \<subseteq> {..<n}) id {} insert (\<lambda>x X. X - {x}) (\<lambda>X x. x \<in> X)"
  by (intro Hopcroft_Karp.intro mate_aug graph.csr.indexed_set_fold_axioms
            graph.csr_cursor_independent array_fun_fixed_univ_map set_fixed_univ_set)

lemma nbs_L: "l \<in> L \<Longrightarrow> graph.csr_abstract c l = {r. {l, r} \<in> G}"
  using csr_abstract_targets[of l c] neighbours_G[of l] fs_below
  by auto

lemma hk_axiom:
  "Hopcroft_Karp.Hopcroft_Karp_axiom {..<n} graph.csr_invar graph.csr_abstract {..<n}
     graph.csr_invar graph.csr_abstract graph.csr_iterated {..<n} {..<n} (\<lambda>_. True)
     array_fun_lookup (\<lambda>X. X \<subseteq> {..<n}) id {..<n} {..<n} G L R L B0 B0 (\<lambda>_. \<infinity>)"
proof-
  have fin: "finite (graph.csr_abstract B0 v)" for v
    by (simp add: graph.csr_abstract_eq)
  have "finite R"
    by simp
  thus ?thesis
    unfolding Hopcroft_Karp.Hopcroft_Karp_axiom_def[OF hk_locale]
    using bipartite_G fs_below ts_below graph.csr_init_invar graph.csr_init_iterated nbs_L fin
    by (auto simp: array_fun_lookup_def)
qed

lemma base_reset_rule:
  "graph.csr_invar C \<Longrightarrow> <graph.csr_assn C Bi> csr_reset_all_imp n Bi <\<lambda>_. graph.csr_assn B0 Bi>"
  by (cases Bi)
     (sep_auto heap: graph.csr_cursor_copy_rule
               simp: csr_reset_all_imp_def graph.csr_assn_def graph.B_length)

lemma base_fold_rule:
  assumes "l \<in> {..<n}"
    "\<And>acc acci x. x \<in> graph.csr_abstract B0 l \<Longrightarrow>
       <acc_assn acc acci> fi x acci <\<lambda>r. acc_assn (f x acc) r>"
  shows "<graph.csr_assn C Bi * acc_assn acc acci> csr_cfold_imp Bi l fi acci
         <\<lambda>r. graph.csr_assn C Bi * acc_assn (graph.csr_fold B0 l f acc) r>"
proof-
  obtain Ba Ea Ca where Bi: "Bi = (Ba, Ea, Ca)"
    by (cases Bi) auto
  note r = graph.csr_fold_imp_refine[where c = B0 and acc_assn = acc_assn and fi = fi and f = f
                                       and v = l and Ci = "(Ba, Ea)", OF assms,
                                     unfolded graph.csr_blocks_assn_def prod.case]
  show ?thesis
    unfolding Bi csr_cfold_imp_def graph.csr_assn_def prod.case
    by (sep_auto heap: r)
qed

lemma dist_clear:
  "fixed_univ_map_clear_imp {..<n} (\<lambda>_. True) array_fun_lookup (dist_dec (Suc n))
     (array_fun_val_assn (dist_dec (Suc n)) n) array_fun_lookup_imp (\<lambda>_. \<infinity>)
     (array_fun_clear_unit (Suc n) n)"
  using array_fun_val_fixed_univ_map_clear_imp[of n "dist_dec (Suc n)" "Suc n"]
  by simp

subsection \<open>The instance of the algorithm\<close>

sublocale \<^marker>\<open>provenance ai_human\<close> hki: Hopcroft_Karp_imp where
  mate_K = "{..<n}" and buddy_invar = "\<lambda>_. True" and buddy_upd = array_fun_upd
  and mate_get = array_fun_lookup and mate_empty = "\<lambda>_. n" and nil = n
  and adj_invar = graph.csr_invar and adj_abstract = graph.csr_abstract and adj_K = "{..<n}"
  and adj_fold = graph.csr_fold
  and base_invar = graph.csr_invar and base_abstract = graph.csr_abstract
  and base_current = graph.csr_current and base_has = graph.csr_has
  and base_iterated = graph.csr_iterated and base_remaining = graph.csr_remaining
  and base_move = graph.csr_move and K = "{..<n}"
  and dist_K = "{..<n}" and dist_invar = "\<lambda>_. True" and dist_upd = array_fun_upd
  and dist_lookup = array_fun_lookup
  and vset_U = "{..<n}" and vset_invar = "\<lambda>X. X \<subseteq> {..<n}" and vset_to_set = id
  and vset_empty = "{}" and vset_insert = insert and vset_delete = "\<lambda>x X. X - {x}"
  and vset_isin = "\<lambda>X x. x \<in> X"
  and U = "{..<n}" and seen_invar = "\<lambda>X. X \<subseteq> {..<n}" and seen_abstract = id
  and seen_empty = "{}" and seen_insert = insert and seen_delete = "\<lambda>x X. X - {x}"
  and seen_isin = "\<lambda>X x. x \<in> X"
  and done_invar = "\<lambda>X. X \<subseteq> {..<n}" and done_abstract = id
  and done_empty = "{}" and done_insert = insert and done_delete = "\<lambda>x X. X - {x}"
  and done_isin = "\<lambda>X x. x \<in> X"
  and front_U = "{..<n}" and front_invar = "afr_invar n" and front_set = set
  and front_empty = "[]" and front_push = afr_push and front_is_empty = "\<lambda>F. F = []"
  and front_iterate_rs = foldl and front_iterate_dm = foldl and front_iterate_ls = foldl
  and vset_iterate_src = hk_set_fold and vset_iterate_cur = hk_set_fold
  and front_iterate_search = foldl
  and G = G and L = L and R = R and left_vertices = L and adj = B0 and base_init = B0
  and dist_init = "\<lambda>_. \<infinity>"
  and dinf = "Suc n" and adj_fold_imp = csr_cfold_imp
  and base_assn = graph.csr_assn and base_current_imp = csr_current_imp
  and base_has_imp = csr_has_imp and base_move_imp = csr_move_imp
  and dist_assn = "array_fun_val_assn (dist_dec (Suc n)) n" and dist_upd_imp = array_fun_upd_imp
  and dist_get_imp = array_fun_lookup_imp and dist_clear_imp = "array_fun_clear_unit (Suc n) n"
  and vset_assn = "bool_array_set_assn n" and vset_insert_imp = bool_array_set_insert_imp
  and vset_delete_imp = bool_array_set_delete_imp and vset_isin_imp = bool_array_set_isin_imp
  and lst = sorted_list_of_set and left_is_it = "bool_array_set_is_it n"
  and left_it_init = bool_array_set_it_init and left_it_has_next = bool_array_set_it_has_next
  and left_it_next = bool_array_set_it_next
  and seen_assn = "bool_array_set_assn n" and seen_insert_imp = bool_array_set_insert_imp
  and seen_delete_imp = bool_array_set_delete_imp and seen_isin_imp = bool_array_set_isin_imp
  and seen_clear_imp = "bool_array_set_clear_unit n"
  and done_assn = "bool_array_set_assn n" and done_insert_imp = bool_array_set_insert_imp
  and done_delete_imp = bool_array_set_delete_imp and done_isin_imp = bool_array_set_isin_imp
  and done_clear_imp = "bool_array_set_clear_unit n"
  and cap = n and stack_invar = "ars_invar n" and stack_abstract = ars_abstract
  and stack_empty = "ars_empty n 0" and stack_push = ars_push and stack_pop = ars_pop
  and stack_top = ars_top and stack_is_empty = ars_is_empty and stack_assn = ars_assn
  and stack_empty_imp = "ars_empty_imp n 0" and stack_push_imp = ars_push_imp
  and stack_pop_imp = ars_pop_imp and stack_top_imp = ars_top_imp
  and stack_is_empty_imp = ars_is_empty_imp
  and front_lst = id and front_assn = "afr_assn n" and front_clear_imp = afr_clear
  and front_push_imp = afr_push_imp and front_is_empty_imp = afr_is_empty_imp
  and front_is_it = afr_is_it and front_it_init = afr_it_init
  and front_it_has_next = afr_it_has_next and front_it_next = afr_it_next
  and base_reset_imp = "csr_reset_all_imp n" and mate_get_imp = array_fun_lookup_imp
  and mate_assn = "array_fun_assn n" and mate_upd_imp = array_fun_upd_imp
proof(rule Hopcroft_Karp_imp.intro, goal_cases)
  case 1
  show ?case
  proof(intro Hopcroft_Karp_thms.intro hk_locale Hopcroft_Karp_thms_axioms.intro hk_axiom,
        goal_cases)
    case (5 F)
    thus ?case
      by simp
  next
    case (6 F)
    thus ?case
      by (intro exI[of _ F]) (simp add: afr_invar_def)
  next
    case (7 F)
    thus ?case
      by (intro exI[of _ F]) (simp add: afr_invar_def)
  next
    case (8 F)
    thus ?case
      by (intro exI[of _ F]) (simp add: afr_invar_def)
  next
    case (9 F)
    thus ?case
      by (intro exI[of _ F]) (simp add: afr_invar_def)
  next
    case (10 V)
    thus ?case
      using finite_subset[OF 10 finite_lessThan]
      by (intro exI[of _ "sorted_list_of_set V"]) (simp add: hk_set_fold_def)
  next
    case (11 V)
    thus ?case
      using finite_subset[OF 11 finite_lessThan]
      by (intro exI[of _ "sorted_list_of_set V"]) (simp add: hk_set_fold_def)
  qed (simp_all add: afr_invar_def afr_push_def)
next
  case 2
  show ?case
    by (intro matching_augmentation_imp.intro Matching_Augmentation_Specs.intro
              array_fun_fixed_univ_map array_fun_fixed_univ_map_imp)
next
  case 3
  show ?case
    by (rule graph.csr_imp.indexed_set_cursor_imp_axioms)
next
  case 4
  show ?case
    by (rule array_fun_val_fixed_univ_map_imp)
next
  case 5
  show ?case
    by (rule dist_clear)
next
  case 6
  show ?case
    by (rule fixed_univ_set_imp.axioms(1)[OF bool_array_set_fixed_univ_set_imp])
next
  case 7
  show ?case
    by (rule bool_array_set_fixed_univ_set_iterate_imp)
next
  case 8
  show ?case
    by (rule bool_array_set_fixed_univ_set_clear_imp)
next
  case 9
  show ?case
    by (rule bool_array_set_fixed_univ_set_clear_imp)
next
  case 10
  show ?case
    by (rule ars_bounded_stack_imp)
next
  case 11
  show ?case
    by (rule afr_frontier_imp)
next
  case 12
  show ?case
  proof(intro Hopcroft_Karp_imp_axioms.intro, goal_cases)
    case (10 C Bi)
    thus ?case
      by (rule base_reset_rule)
  next
    case (11 C l acc_assn fi f Bi acc acci)
    from 11(2,3) show ?case
      by (rule base_fold_rule)
  qed (use card_LR fs_below ts_below in \<open>simp_all add: hk_set_fold_def\<close>)
qed

end

subsection \<open>Initialisation\<close>

text \<open>Inserting the elements of an array into a Boolean array, in place.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> hk_insert_lefts_rule:
  assumes "i \<le> length xs" "set xs \<subseteq> {..<n}" "S \<subseteq> {..<n}"
  shows "<La \<mapsto>\<^sub>a xs * bool_array_set_assn n S s> hk_insert_lefts La i (length xs) s
         <\<lambda>_. La \<mapsto>\<^sub>a xs * bool_array_set_assn n (S \<union> set (drop i xs)) s>"
  using assms(1,3)
proof(induction arbitrary: S rule: inc_induct)
  case base
  show ?case
    by (subst hk_insert_lefts.simps) sep_auto
next
  case (step i)
  have "xs ! i \<in> {..<n}"
    using step.hyps(2) assms(2) nth_mem
    by blast
  thus ?case
    using step.hyps(2) step.prems
    by (subst hk_insert_lefts.simps)
       (sep_auto heap: fixed_univ_set_basic_imp.fixed_univ_set_insert_rule[OF
                         fixed_univ_set_imp.axioms(1)[OF bool_array_set_fixed_univ_set_imp]]
                       step.IH[of "insert (xs ! i) S"]
                 simp: Cons_nth_drop_Suc[symmetric])
qed

lemma hk_insert_lefts_new:
  "set xs \<subseteq> {..<n} \<Longrightarrow>
   <La \<mapsto>\<^sub>a xs * s \<mapsto>\<^sub>a replicate n False> hk_insert_lefts La 0 (length xs) s
   <\<lambda>_. La \<mapsto>\<^sub>a xs * bool_array_set_assn n (set xs) s>"
  using hk_insert_lefts_rule[where i = 0 and xs = xs and n = n and S = "{}" and s = s and La = La]
  by (simp add: bool_array_set_assn_replicate)

lemma ars_new: "<emp> ars_empty_imp n (0::nat) <ars_assn (ars_empty n 0)>"
  by (sep_auto simp: ars_empty_imp_def ars_empty_def)

context hk_csr_input
begin

text \<open>The fresh data structures, as data structures with arbitrary content.\<close>

lemma init_data:
  "Di \<mapsto>\<^sub>a replicate n (Suc n) * bool_array_set_assn n L Li * afr_assn n [] Fc *
   afr_assn n [] Fn * Si \<mapsto>\<^sub>a replicate n False * ars_assn (ars_empty n 0) Ki *
   graph.csr_assn B0 Bi * Doi \<mapsto>\<^sub>a replicate n False \<Longrightarrow>\<^sub>A
   hki.data_assn Di Li Fc Fn Si Ki Bi Doi"
proof-
  have dist: "Di \<mapsto>\<^sub>a replicate n (Suc n) \<Longrightarrow>\<^sub>A hki.dist_any Di"
    unfolding hki.dist.fixed_univ_map_any_def array_fun_val_assn_def
      array_fun_assn_replicate[symmetric]
    by (rule ent_ex_postI[where x = "\<lambda>_. \<infinity>"]) sep_auto
  have front: "afr_assn n [] Fi \<Longrightarrow>\<^sub>A hki.front_any Fi" for Fi
    unfolding hki.front.front_any_def
    by (rule ent_ex_postI[where x = "[]"]) simp
  have set: "Xi \<mapsto>\<^sub>a replicate n False \<Longrightarrow>\<^sub>A fixed_univ_set_basic_imp.fixed_univ_set_any
               (\<lambda>X. X \<subseteq> {..<n}) (bool_array_set_assn n) Xi" for Xi
    unfolding fixed_univ_set_basic_imp.fixed_univ_set_any_def[OF
                fixed_univ_set_imp.axioms(1)[OF bool_array_set_fixed_univ_set_imp]]
      bool_array_set_assn_replicate[symmetric]
    by (rule ent_ex_postI[where x = "{}"]) simp
  have stack: "ars_assn (ars_empty n 0) Ki \<Longrightarrow>\<^sub>A hki.stk.stack_list_assn [] Ki"
    unfolding hki.stk.stack_list_assn_def
    by (rule ent_ex_postI[where x = "ars_empty n 0"]) (simp add: ars_defs)
  have base: "graph.csr_assn B0 Bi \<Longrightarrow>\<^sub>A hki.base_any Bi"
    unfolding graph.csr_imp.idx_any_def
    by (rule ent_ex_postI[where x = B0]) (simp add: graph.csr_init_invar)
  show ?thesis
    unfolding hki.data_assn_def
    by (intro ent_star_mono dist ent_refl front set stack base)
qed

lemma store_bound: "card (L \<union> R) + card (L \<union> R) div 2 \<le> n + n div 2"
  using card_LR div_le_mono[OF card_LR, of 2]
  by simp

lemma floor_sqrt_LR: "2 * floor_sqrt (card (L \<union> R)) \<le> 2 * floor_sqrt n"
  using mono_floor_sqrt'[OF card_LR]
  by simp

text \<open>The main program on the fresh data structures. It returns the number of phases, which is
  at most \<open>2 * \<surd>n\<close>.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> main_rule:
  "<Mi \<mapsto>\<^sub>a replicate n n *
    (Di \<mapsto>\<^sub>a replicate n (Suc n) * bool_array_set_assn n L Li * afr_assn n [] Fc *
     afr_assn n [] Fn * Si \<mapsto>\<^sub>a replicate n False * ars_assn (ars_empty n 0) Ki *
     graph.csr_assn B0 Bi * Doi \<mapsto>\<^sub>a replicate n False) *
    Pa \<mapsto>\<^sub>a replicate (n + n div 2) 0>
   hk_csr_main n Mi Di Li Fc Fn Si Ki Bi Doi Pa
   <\<lambda>c. \<exists>\<^sub>AM. array_fun_assn n M Mi * true *
        \<up>(hki.aug.invar_matching G M \<and> max_card_matching G (hki.aug.\<M> M) \<and>
          c \<le> 2 * floor_sqrt n)>"
  using hki.hopcroft_karp_imp_correct[OF store_bound, of "replicate (n + n div 2) 0" Mi Di Li Fc
                                      Fn Si Ki Bi Doi Pa, OF length_replicate,
                                      folded hk_csr_main_def]
  apply (rule ht_cons[rotated 2])
    apply (rule ent_star_mono[OF ent_star_mono[OF _ init_data] ent_refl])
    apply (simp add: array_fun_assn_replicate)
  using floor_sqrt_LR
  by (sep_auto intro: le_trans)

text \<open>The imperative algorithm computes a maximum cardinality matching of the graph, given by the
  mate array.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> hopcroft_karp_csr_run_correct:
  "<Fa \<mapsto>\<^sub>a fs * Ta \<mapsto>\<^sub>a ts> hopcroft_karp_csr_run n Fa Ta
   <\<lambda>Mi. \<exists>\<^sub>AM. Fa \<mapsto>\<^sub>a fs * Ta \<mapsto>\<^sub>a ts * array_fun_assn n M Mi * true *
         \<up>(hki.aug.invar_matching G M \<and> max_card_matching G (hki.aug.\<M> M))>"
  unfolding hopcroft_karp_csr_run_def
  by (sep_auto heap: csr_build_rule graph.csr_cursor_init_rule hk_insert_lefts_new afr_new_rule
                     ars_new main_rule
               simp: fs_below)

end

end
