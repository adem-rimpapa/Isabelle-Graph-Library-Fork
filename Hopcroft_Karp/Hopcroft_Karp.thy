theory Hopcroft_Karp
  imports Hopcroft_Karp_Top_Loop Hopcroft_Karp_Phase Hopcroft_Karp_Layered_Cursors
    Basic_Matching.Matching_Augmentation_Executable
begin

provenance ai

section \<open>The Hopcroft-Karp Algorithm\<close>

text \<open>The top loop (@{locale Hopcroft_Karp_Loop}) with the phase of the theory
  @{theory Hopcroft_Karp.Hopcroft_Karp_Phase}, whose depth-first searches iterate the
  layered graph by the iterators of @{locale Layered_Cursors}. The matching is a mate map, which
  is augmented by @{const Matching_Augmentation_Specs.augment_impl}
  (@{locale matching_augmentation}).

  The locale @{text Hopcroft_Karp} only fixes the data structures, by their specifications, and
  the input. It has no assumptions of its own, so the algorithm is defined without any
  condition. All conditions are in the proofs locale @{text Hopcroft_Karp_thms}: the input
  conditions and the contracts of the operations on vertex sets.

  The phase is defined for a fixed matching @{term M}. The loop needs it as a function of the
  matching, so it is applied to every matching through the constant of its locale. The contract
  of the phase is then discharged for every matching that satisfies the invariant, by
  interpreting the proofs locale of the phase for this matching.\<close>

subsection \<open>The locale fixing the data structures\<close>

text \<open>The data structures:
  \<^item> the mate map, with its augmentation (@{locale matching_augmentation});
  \<^item> the neighbourhoods of the left vertices, for the breadth-first search, as a collection
    that can be folded over (@{locale indexed_set_fold});
  \<^item> the neighbourhoods of the left vertices, for the depth-first search, as a collection of
    independent cursors (@{locale indexed_set_cursor_independent}), from which the iterators over
    the layered graph are built;
  \<^item> the distances (@{locale fixed_univ_map});
  \<^item> the sets of vertices: the left vertices, the seen set of the depth-first search, and the
    right vertices whose mate has been iterated (@{locale fixed_univ_set});
  \<^item> the frontiers of the breadth-first search, a generic set type with an empty frontier, a
    push of a vertex that is not in the frontier yet, and an emptiness test.

  As in the Hungarian method, the frontiers and the left vertices are folded over by one fold
  for each type of accumulator.

  The input: the graph @{term G} with the sides @{term L} and @{term R}, which are only used in
  the specification; the left vertices @{term left_vertices}; the neighbourhoods @{term adj} and
  @{term base_init}; and the map @{term dist_init} with all distances \<open>\<infinity>\<close>.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp =
  aug: matching_augmentation where K = mate_K and buddy_invar = buddy_invar
    and buddy_upd = buddy_upd and buddy_get = mate_get and buddy_empty = mate_empty
    and nil = nil +
  adj_coll: indexed_set_fold where idx_invar = adj_invar and idx_abstract = adj_abstract
    and K = adj_K and idx_fold = adj_fold +
  base: indexed_set_cursor_independent where idx_invar = base_invar
    and idx_abstract = base_abstract and idx_current = base_current and idx_has = base_has
    and idx_iterated = base_iterated and idx_remaining = base_remaining and idx_move = base_move
    and K = K +
  dist_map: fixed_univ_map where K = dist_K and fixed_univ_map_invar = dist_invar
    and fixed_univ_map_upd = dist_upd and fixed_univ_map_lookup = dist_lookup +
  vset: fixed_univ_set where U = vset_U and fixed_univ_set_invar = vset_invar
    and fixed_univ_set_abstract = vset_to_set and fixed_univ_set_empty = vset_empty
    and fixed_univ_set_insert = vset_insert and fixed_univ_set_delete = vset_delete
    and fixed_univ_set_isin = vset_isin +
  seen_set: fixed_univ_set where U = U
    and fixed_univ_set_invar = seen_invar and fixed_univ_set_abstract = seen_abstract
    and fixed_univ_set_empty = seen_empty and fixed_univ_set_insert = seen_insert
    and fixed_univ_set_delete = seen_delete and fixed_univ_set_isin = seen_isin +
  done_set: fixed_univ_set where U = K and fixed_univ_set_invar = done_invar
    and fixed_univ_set_abstract = done_abstract and fixed_univ_set_empty = done_empty
    and fixed_univ_set_insert = done_insert and fixed_univ_set_delete = done_delete
    and fixed_univ_set_isin = done_isin
  for mate_K         :: "'v set"
  and buddy_invar    :: "'mate \<Rightarrow> bool"
  and buddy_upd      :: "'mate \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'mate"
  and mate_get       :: "'mate \<Rightarrow> 'v \<Rightarrow> 'v"
  and mate_empty     :: 'mate
  and nil            :: 'v
  and adj_invar      :: "'adj \<Rightarrow> bool"
  and adj_abstract   :: "'adj \<Rightarrow> 'v \<Rightarrow> 'v set"
  and adj_K          :: "'v set"
  and adj_fold       :: "'adj \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> 'fset \<times> 'dmap \<Rightarrow> 'fset \<times> 'dmap) \<Rightarrow>
                         'fset \<times> 'dmap \<Rightarrow> 'fset \<times> 'dmap"
  and base_invar     :: "'cur \<Rightarrow> bool"
  and base_abstract  :: "'cur \<Rightarrow> 'v \<Rightarrow> 'v set"
  and base_current   :: "'cur \<Rightarrow> 'v \<Rightarrow> 'v"
  and base_has       :: "'cur \<Rightarrow> 'v \<Rightarrow> bool"
  and base_iterated  :: "'cur \<Rightarrow> 'v \<Rightarrow> 'v set"
  and base_remaining :: "'cur \<Rightarrow> 'v \<Rightarrow> 'v set"
  and base_move      :: "'cur \<Rightarrow> 'v \<Rightarrow> 'cur"
  and K              :: "'v set"
  and dist_K         :: "'v set"
  and dist_invar     :: "'dmap \<Rightarrow> bool"
  and dist_upd       :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat \<Rightarrow> 'dmap"
  and dist_lookup    :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat"
  and vset_U         :: "'v set"
  and vset_invar     :: "'vset \<Rightarrow> bool"
  and vset_to_set    :: "'vset \<Rightarrow> 'v set"
  and vset_empty     :: 'vset
  and vset_insert    :: "'v \<Rightarrow> 'vset \<Rightarrow> 'vset"
  and vset_delete    :: "'v \<Rightarrow> 'vset \<Rightarrow> 'vset"
  and vset_isin      :: "'vset \<Rightarrow> 'v \<Rightarrow> bool"
  and U              :: "'v set"
  and seen_invar     :: "'sset \<Rightarrow> bool"
  and seen_abstract  :: "'sset \<Rightarrow> 'v set"
  and seen_empty     :: "'sset"
  and seen_insert    :: "'v \<Rightarrow> 'sset \<Rightarrow> 'sset"
  and seen_delete    :: "'v \<Rightarrow> 'sset \<Rightarrow> 'sset"
  and seen_isin      :: "'sset \<Rightarrow> 'v \<Rightarrow> bool"
  and done_invar     :: "'dset \<Rightarrow> bool"
  and done_abstract  :: "'dset \<Rightarrow> 'v set"
  and done_empty     :: 'dset
  and done_insert    :: "'v \<Rightarrow> 'dset \<Rightarrow> 'dset"
  and done_delete    :: "'v \<Rightarrow> 'dset \<Rightarrow> 'dset"
  and done_isin      :: "'dset \<Rightarrow> 'v \<Rightarrow> bool" +
  fixes front_U :: "'v set"
    and front_invar :: "'fset \<Rightarrow> bool"
    and front_set :: "'fset \<Rightarrow> 'v set"
    and front_empty :: 'fset
    and front_push :: "'v \<Rightarrow> 'fset \<Rightarrow> 'fset"
    and front_is_empty :: "'fset \<Rightarrow> bool"
    and front_iterate_rs :: "('fset \<times> bool \<Rightarrow> 'v \<Rightarrow> 'fset \<times> bool) \<Rightarrow> 'fset \<times> bool \<Rightarrow> 'fset \<Rightarrow>
                             'fset \<times> bool"
    and front_iterate_dm :: "('dmap \<Rightarrow> 'v \<Rightarrow> 'dmap) \<Rightarrow> 'dmap \<Rightarrow> 'fset \<Rightarrow> 'dmap"
    and front_iterate_ls :: "('fset \<times> 'dmap \<Rightarrow> 'v \<Rightarrow> 'fset \<times> 'dmap) \<Rightarrow> 'fset \<times> 'dmap \<Rightarrow> 'fset \<Rightarrow>
                             'fset \<times> 'dmap"
    and vset_iterate_src :: "('fset \<Rightarrow> 'v \<Rightarrow> 'fset) \<Rightarrow> 'fset \<Rightarrow> 'vset \<Rightarrow> 'fset"
    and vset_iterate_cur :: "('cur \<Rightarrow> 'v \<Rightarrow> 'cur) \<Rightarrow> 'cur \<Rightarrow> 'vset \<Rightarrow> 'cur"
    and front_iterate_search ::
      "('sset \<times> ('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state \<times> 'v list list \<Rightarrow> 'v \<Rightarrow>
        'sset \<times> ('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state \<times> 'v list list) \<Rightarrow>
       'sset \<times> ('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state \<times> 'v list list \<Rightarrow> 'fset \<Rightarrow>
       'sset \<times> ('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state \<times> 'v list list"
    and G :: "'v set set" and L :: "'v set" and R :: "'v set"
    and left_vertices :: 'vset and adj :: 'adj and base_init :: 'cur and dist_init :: 'dmap
begin

subsection \<open>The algorithm\<close>

text \<open>The iterators over the layered graph. The left vertices are told apart by a membership test
  in @{term left_vertices}.\<close>

sublocale \<^marker>\<open>provenance ai_human\<close> lcs: Layered_Cursors base_invar base_abstract base_current base_has base_iterated
  base_remaining base_move K done_invar done_abstract done_empty done_insert done_delete done_isin
  mate_get nil dist_lookup "vset_isin left_vertices"
  by unfold_locales

text \<open>The sub-procedure of the phase: the iterators for a matching and a map of distances. The
  cursors of the left vertices are normalised by a fold over the left vertices.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "layered_init M dm =
  lcs.lc_init (vset_iterate_cur (\<lambda>C v. lcs.skip dm v C) base_init left_vertices) M dm"

text \<open>The phase, as a function of the matching.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "hk_phase M =
  Hopcroft_Karp_Phase.Hopcroft_Karp_Phase_run_impl adj_fold dist_upd dist_lookup nil
    mate_get front_empty front_push front_is_empty front_iterate_rs front_iterate_dm
    front_iterate_ls vset_iterate_src adj left_vertices M dist_init lcs.lc_current lcs.lc_has
    lcs.lc_move seen_empty seen_insert seen_isin (layered_init M) front_iterate_search"

sublocale \<^marker>\<open>provenance ai_human\<close> loop: Hopcroft_Karp_Loop G L R mate_empty aug.augment_impl "aug.invar_matching G"
  "aug.\<M>" hk_phase .

abbreviation \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_run \<equiv> loop.Hopcroft_Karp_Loop_run_impl"

subsection \<open>Input conditions\<close>

text \<open>The graph is bipartite with finite sides; the set @{term left_vertices} represents
  @{term L}; the collections @{term adj} and @{term base_init} have the neighbourhoods of the left
  vertices, which are finite, and no element of @{term base_init} is iterated yet; the universes of
  all maps and sets contain all vertices; and the initial distance map has the distance \<open>\<infinity>\<close>
  at all vertices.\<close>

definition "Hopcroft_Karp_axiom =
  (bipartite G L R \<and> finite R \<and> vset_invar left_vertices \<and> vset_to_set left_vertices = L \<and>
   adj_invar adj \<and> L \<subseteq> adj_K \<and> (\<forall>l\<in>L. adj_abstract adj l = {r. {l, r} \<in> G}) \<and>
   base_invar base_init \<and> (\<forall>v\<in>L. base_abstract base_init v = {r. {v, r} \<in> G}) \<and>
   (\<forall>v\<in>K. finite (base_abstract base_init v)) \<and> (\<forall>v\<in>K. base_iterated base_init v = {}) \<and>
   L \<union> R \<subseteq> mate_K \<and> L \<union> R \<subseteq> dist_K \<and> L \<union> R \<subseteq> front_U \<and> L \<union> R \<subseteq> U \<and> L \<union> R \<subseteq> K \<and>
   dist_invar dist_init \<and> (\<forall>v\<in>L \<union> R. dist_lookup dist_init v = \<infinity>))"

end

subsection \<open>The proofs\<close>

text \<open>The proofs assume the input conditions and the contracts of the operations on frontiers and
  of the folds, as in @{locale Hopcroft_Karp_Phase_thms}, together with the contract of the
  fold that normalises the cursors.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_thms = Hopcroft_Karp +
  assumes Hopcroft_Karp_axiom: Hopcroft_Karp_axiom
  and front_empty: "front_invar front_empty" "front_set front_empty = {}"
  and front_push:
    "\<And>x F. \<lbrakk>front_invar F; x \<in> front_U; x \<notin> front_set F\<rbrakk> \<Longrightarrow> front_invar (front_push x F)"
    "\<And>x F. \<lbrakk>front_invar F; x \<in> front_U; x \<notin> front_set F\<rbrakk> \<Longrightarrow>
       front_set (front_push x F) = insert x (front_set F)"
  and front_is_empty: "\<And>F. front_invar F \<Longrightarrow> front_is_empty F \<longleftrightarrow> front_set F = {}"
  and front_iterations:
    "\<And>F. front_invar F \<Longrightarrow> \<exists>xs. set xs = front_set F \<and> distinct xs \<and>
       (\<forall>f init. front_iterate_rs f init F = foldl f init xs)"
    "\<And>F. front_invar F \<Longrightarrow> \<exists>xs. set xs = front_set F \<and> distinct xs \<and>
       (\<forall>f init. front_iterate_dm f init F = foldl f init xs)"
    "\<And>F. front_invar F \<Longrightarrow> \<exists>xs. set xs = front_set F \<and> distinct xs \<and>
       (\<forall>f init. front_iterate_ls f init F = foldl f init xs)"
    "\<And>F. front_invar F \<Longrightarrow> \<exists>xs. set xs = front_set F \<and> distinct xs \<and>
       (\<forall>f init. front_iterate_search f init F = foldl f init xs)"
  and vset_iterations:
    "\<And>V. vset_invar V \<Longrightarrow> \<exists>vs. set vs = vset_to_set V \<and> distinct vs \<and>
       (\<forall>f init. vset_iterate_src f init V = foldl f init vs)"
    "\<And>V. vset_invar V \<Longrightarrow> \<exists>vs. set vs = vset_to_set V \<and> distinct vs \<and>
       (\<forall>f init. vset_iterate_cur f init V = foldl f init vs)"
begin

lemma axiom_props:
  "bipartite G L R" "finite R" "vset_invar left_vertices" "vset_to_set left_vertices = L"
  "adj_invar adj" "L \<subseteq> adj_K" "\<forall>l\<in>L. adj_abstract adj l = {r. {l, r} \<in> G}"
  "base_invar base_init" "\<forall>v\<in>L. base_abstract base_init v = {r. {v, r} \<in> G}"
  "\<forall>v\<in>K. finite (base_abstract base_init v)" "\<forall>v\<in>K. base_iterated base_init v = {}"
  "L \<union> R \<subseteq> mate_K" "L \<union> R \<subseteq> dist_K" "L \<union> R \<subseteq> front_U" "L \<union> R \<subseteq> U" "L \<union> R \<subseteq> K"
  "dist_invar dist_init" "\<forall>v\<in>L \<union> R. dist_lookup dist_init v = \<infinity>"
  using Hopcroft_Karp_axiom
  by (simp_all add: Hopcroft_Karp_axiom_def)

lemma lefts_exist: "\<exists>lefts. set lefts = L"
  using vset_iterations(1)[OF axiom_props(3)] axiom_props(4)
  by auto

lemma finite_left: "finite L"
  using lefts_exist
  by auto

lemma is_left_iff: "vset_isin left_vertices v \<longleftrightarrow> v \<in> L"
  using vset.fixed_univ_set_isin[OF axiom_props(3)] axiom_props(4)
  by simp

lemma sides_disjoint: "L \<inter> R = {}"
  using axiom_props(1)
  by (rule bipartite_disjointD)

subsubsection \<open>The iterators meet the contract of the sub-procedure\<close>

text \<open>The cursors of the left vertices are normalised by a fold over a list of the left
  vertices.\<close>

lemma layered_init_lefts:
  "\<exists>lefts. set lefts = L \<and>
     layered_init M dm = lcs.lc_init (foldl (\<lambda>C v. lcs.skip dm v C) base_init lefts) M dm"
  using vset_iterations(2)[OF axiom_props(3)] axiom_props(4)
  by (fastforce simp: layered_init_def)

lemma lefts_subset: "set lefts = L \<Longrightarrow> set lefts \<subseteq> K"
  using axiom_props(16)
  by auto

lemma lefts_complete: "set lefts = L \<Longrightarrow> \<forall>v\<in>K. vset_isin left_vertices v \<longrightarrow> v \<in> set lefts"
  using is_left_iff
  by auto

lemma layered_init_props_lefts:
  assumes "set lefts = L"
    "layered_init M dm = lcs.lc_init (foldl (\<lambda>C v. lcs.skip dm v C) base_init lefts) M dm"
  shows "lcs.lc_invar (layered_init M dm)"
    "lcs.lc_abstract (layered_init M dm) v =
       (if vset_isin left_vertices v then {r \<in> base_abstract base_init v. lcs.adm dm v r}
        else if lcs.right_adm M dm v then {mate_get M v} else {})"
    "v \<in> K \<Longrightarrow> lcs.lc_iterated (layered_init M dm) v = {}"
  using lcs.lc_init_props[OF axiom_props(8,10) lefts_subset[OF assms(1)] lefts_complete[OF assms(1)],
      where M = M and dm = dm] assms(2) axiom_props(11)
  by auto

lemma layered_init_invar: "lcs.lc_invar (layered_init M dm)"
  using layered_init_lefts[where M = M and dm = dm]
  by (auto intro: layered_init_props_lefts(1))

lemma layered_init_abstract_cases:
  "lcs.lc_abstract (layered_init M dm) v =
     (if vset_isin left_vertices v then {r \<in> base_abstract base_init v. lcs.adm dm v r}
      else if lcs.right_adm M dm v then {mate_get M v} else {})"
proof-
  obtain lefts where "set lefts = L"
    "layered_init M dm = lcs.lc_init (foldl (\<lambda>C v. lcs.skip dm v C) base_init lefts) M dm"
    using layered_init_lefts[where M = M and dm = dm]
    by blast
  thus ?thesis
    by (rule layered_init_props_lefts(2))
qed

lemma layered_init_iterated:
  assumes "v \<in> K"
  shows "lcs.lc_iterated (layered_init M dm) v = {}"
proof-
  obtain lefts where "set lefts = L"
    "layered_init M dm = lcs.lc_init (foldl (\<lambda>C v. lcs.skip dm v C) base_init lefts) M dm"
    using layered_init_lefts[where M = M and dm = dm]
    by blast
  thus ?thesis
    using assms
    by (rule layered_init_props_lefts(3))
qed

lemma mate_in_sides:
  assumes "aug.invar_matching G M" "mate_get M v \<noteq> nil"
  shows "v \<in> L \<union> R"
  using assms(2) aug.matching.get_partner[OF assms(1), of v "mate_get M v"]
    aug.matching.matching[OF assms(1)] bipartite_vs_subset[OF axiom_props(1)]
  by (auto simp: Vs_def)

lemma right_adm_in_R:
  "\<lbrakk>aug.invar_matching G M; v \<notin> L; lcs.right_adm M dm v\<rbrakk> \<Longrightarrow> v \<in> R"
  using mate_in_sides
  by (auto simp: lcs.right_adm_def)

lemma layered_inst:
  "Hopcroft_Karp_Layered mate_K nil aug.invar_matching aug.\<M> mate_get"
  by unfold_locales

lemma layered_init_abstract:
  "\<lbrakk>aug.invar_matching G M; v \<in> K\<rbrakk> \<Longrightarrow>
   lcs.lc_abstract (layered_init M dm) v =
     Pair_Graph.neighbourhood
       (Hopcroft_Karp_Layered.layered_graph_of nil mate_get G L R dist_lookup M dm) v"
  using layered_init_abstract_cases[where M = M and dm = dm and v = v] sides_disjoint axiom_props(9) is_left_iff
    right_adm_in_R[where v = v and M = M and dm = dm]
  by (cases "v \<in> L")
     (auto simp: lcs.right_adm_def lcs.adm_def Pair_Graph.neighbourhood_def
                 Hopcroft_Karp_Layered.layered_graph_of_def[OF layered_inst]
                 Hopcroft_Karp_Layered.free_vertex_def[OF layered_inst])

lemma \<^marker>\<open>provenance ai_human\<close> layered_init_contract:
  assumes "aug.invar_matching G M"
  shows "lcs.lc_invar (layered_init M dm)"
    "\<And>v. v \<in> K \<Longrightarrow> lcs.lc_iterated (layered_init M dm) v = {}"
    "\<And>v. v \<in> K \<Longrightarrow> lcs.lc_abstract (layered_init M dm) v =
       Pair_Graph.neighbourhood
         (Hopcroft_Karp_Layered.layered_graph_of nil mate_get G L R dist_lookup M dm) v"
  using assms layered_init_invar layered_init_iterated layered_init_abstract
  by auto

subsubsection \<open>The phase\<close>

text \<open>For every matching that satisfies the invariant, the assumptions of the proofs of the phase
  hold.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> phase_thms:
  assumes "aug.invar_matching G M"
  shows "Hopcroft_Karp_Phase_thms adj_invar adj_abstract adj_K adj_fold dist_K dist_invar
    dist_upd dist_lookup mate_K nil aug.invar_matching aug.\<M> mate_get front_U front_invar
    front_set front_empty front_push front_is_empty G L R front_iterate_rs front_iterate_dm
    front_iterate_ls vset_invar vset_to_set vset_iterate_src adj left_vertices M dist_init
    lcs.lc_invar lcs.lc_abstract lcs.lc_current lcs.lc_has lcs.lc_iterated lcs.lc_remaining
    lcs.lc_move K seen_invar seen_abstract seen_empty seen_insert seen_delete seen_isin U
    (layered_init M) front_iterate_search"
proof-
  interpret ph: Hopcroft_Karp_Phase where adj_invar = adj_invar and adj_abstract = adj_abstract
    and adj_K = adj_K and adj_fold = adj_fold and dist_K = dist_K and dist_invar = dist_invar
    and dist_upd = dist_upd and dist_lookup = dist_lookup and mate_K = mate_K and nil = nil
    and mate_invar = aug.invar_matching and mate_matching = aug.\<M> and mate_get = mate_get
    and front_U = front_U and front_invar = front_invar and front_set = front_set
    and front_empty = front_empty and front_push = front_push and front_is_empty = front_is_empty
    and G = G and L = L and R = R and front_iterate_rs = front_iterate_rs
    and front_iterate_dm = front_iterate_dm and front_iterate_ls = front_iterate_ls
    and vset_invar = vset_invar and vset_to_set = vset_to_set
    and vset_iterate_src = vset_iterate_src and adj = adj and left_vertices = left_vertices
    and M = M and dist_init = dist_init
    and nbs_invar = lcs.lc_invar and nbs_abstract = lcs.lc_abstract
    and nbs_current = lcs.lc_current and nbs_has = lcs.lc_has and nbs_iterated = lcs.lc_iterated
    and nbs_remaining = lcs.lc_remaining and nbs_move = lcs.lc_move and K = K
    and seen_invar = seen_invar and seen_abstract = seen_abstract and seen_empty = seen_empty
    and seen_insert = seen_insert and seen_delete = seen_delete and seen_isin = seen_isin
    and U = U and layered_init = "layered_init M" and front_iterate_search = front_iterate_search
    by unfold_locales
  show ?thesis
  proof(unfold_locales, goal_cases)
    case 1
    show ?case
      using axiom_props assms
      by (simp add: ph.Hopcroft_Karp_Phase_axiom_def ph.bfs.Hopcroft_Karp_BFS_axiom_def)
  qed (fact front_empty front_push front_is_empty front_iterations vset_iterations(1)
       | simp add: layered_init_contract[OF assms])+
qed

lemma hk_phase_augmenting:
  "\<lbrakk>aug.invar_matching G M; p \<in> set (hk_phase M)\<rbrakk> \<Longrightarrow> graph_augmenting_path G (aug.\<M> M) p"
  using Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_augmenting[OF phase_thms]
    Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_run_impl_same[OF phase_thms]
  by (simp add: hk_phase_def)

lemma hk_phase_disjoint:
  "aug.invar_matching G M \<Longrightarrow> sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) (hk_phase M)"
  using Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_disjoint[OF phase_thms]
    Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_run_impl_same[OF phase_thms]
  by (simp add: hk_phase_def)

lemma hk_phase_nonempty:
  "\<lbrakk>aug.invar_matching G M; graph_augmenting_path G (aug.\<M> M) q\<rbrakk> \<Longrightarrow> hk_phase M \<noteq> []"
  using Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_nonempty[OF phase_thms]
    Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_run_impl_same[OF phase_thms]
  by (simp add: hk_phase_def)

lemma hk_phase_shortest:
  "\<lbrakk>aug.invar_matching G M; p \<in> set (hk_phase M); graph_augmenting_path G (aug.\<M> M) q\<rbrakk>
   \<Longrightarrow> length p \<le> length q"
  using Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_shortest[OF phase_thms]
    Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_run_impl_same[OF phase_thms]
  by (simp add: hk_phase_def)

lemma hk_phase_maximal:
  "\<lbrakk>aug.invar_matching G M; graph_augmenting_path G (aug.\<M> M) q;
    \<And>q'. graph_augmenting_path G (aug.\<M> M) q' \<Longrightarrow> length q \<le> length q'\<rbrakk>
   \<Longrightarrow> \<exists>p\<in>set (hk_phase M). set p \<inter> set q \<noteq> {}"
  using Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_maximal[OF phase_thms]
    Hopcroft_Karp_Phase_thms.Hopcroft_Karp_Phase_run_impl_same[OF phase_thms]
  by (simp add: hk_phase_def)

subsubsection \<open>The loop\<close>

lemma loop_matching: "aug.invar_matching G M \<Longrightarrow> graph_matching G (aug.\<M> M)"
  by (simp add: aug.invar_matching_def)

lemma loop_empty_matching: "aug.invar_matching G mate_empty"
  using bipartite_vs_subset[OF axiom_props(1)] axiom_props(12)
  by (auto intro: aug.empty_matching_props(1))

lemma loop_axiom: "loop.Hopcroft_Karp_Loop_axiom"
  using axiom_props(1,2) finite_left
  by (simp add: loop.Hopcroft_Karp_Loop_axiom_def)

sublocale \<^marker>\<open>provenance ai_human\<close> loop: Hopcroft_Karp_Loop_thms G L R mate_empty aug.augment_impl
  "aug.invar_matching G" "aug.\<M>" hk_phase
  by unfold_locales
     (auto simp: loop_matching loop_empty_matching loop_axiom aug.empty_matching_props(2)
                 aug.augmentation_correct hk_phase_augmenting hk_phase_disjoint hk_phase_nonempty
                 hk_phase_shortest
           intro: hk_phase_maximal)

subsubsection \<open>Final correctness\<close>

text \<open>The algorithm computes a maximum cardinality matching, represented by a mate map that
  satisfies the invariant.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_correct:
  "max_card_matching G (aug.\<M> (current_matching Hopcroft_Karp_run))"
  "aug.invar_matching G (current_matching Hopcroft_Karp_run)"
  using loop.Hopcroft_Karp_Loop_correct_1 loop.Hopcroft_Karp_Loop_correct_2
  by (simp_all add: loop.Hopcroft_Karp_Loop_run_impl_same)

text \<open>The number of phases is at most \<open>2 * \<surd>n\<close>, for the \<open>n\<close> vertices of the two sides
  (@{thm loop.Hopcroft_Karp_Loop_phases_sides}).\<close>

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_phases:
  "phases Hopcroft_Karp_run \<le> 2 * floor_sqrt (card (L \<union> R))"
  using loop.Hopcroft_Karp_Loop_phases_sides
  by (simp add: loop.Hopcroft_Karp_Loop_run_impl_same)

end

end
