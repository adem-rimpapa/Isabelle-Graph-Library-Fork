theory Hopcroft_Karp_Phase
  imports Hopcroft_Karp_BFS Hopcroft_Karp_DFS Basic_Matching.Matching
begin

provenance ai

text \<open>The theory \<open>enat_misc\<close> turns \<open>enat (Suc n)\<close> into \<open>eSuc (enat n)\<close> by simplification. The
  distances are counted by \<open>enat (Suc n)\<close>, so this is switched off here, and switched on again at
  the end of the theory.\<close>

declare eSuc_enat[symmetric, simp del]

section \<open>A Phase of the Hopcroft-Karp Algorithm\<close>

text \<open>A phase computes a maximal set of vertex-disjoint shortest augmenting paths for a matching
  @{term M} of a bipartite graph @{term G}.

  \<^item> The breadth-first search (@{locale Hopcroft_Karp_BFS}) computes the alternating distances of
    the vertices from the free left vertices, up to the level @{term k} of the nearest free right
    vertices. If there is no such level, there is no augmenting path, and the phase returns no
    path.
  \<^item> Otherwise, the depth-first search (@{locale Hopcroft_Karp_DFS}) is run from every free left
    vertex that has not been seen yet, in the layered graph of these distances. The seen set and
    the iterators are passed from one search to the next, so the searches together visit every
    vertex and every edge at most once. Each successful search contributes a path.

  The paths are augmenting paths of length @{term k}, i.e.\ shortest augmenting paths; they are
  pairwise vertex-disjoint; and every shortest augmenting path shares a vertex with one of them.\<close>

subsection \<open>Auxiliary lemmas on walks\<close>

lemmas list_induct012 = induct_list012[case_names nil single cons]

lemma walk_start_in: "Vwalk.vwalk_bet E x q y \<Longrightarrow> x \<in> set q"
  by (auto simp: Vwalk.vwalk_bet_def)

lemma vwalk_bet_split_at:
  "\<lbrakk>z \<in> set q; Vwalk.vwalk_bet E x q y\<rbrakk> \<Longrightarrow>
   \<exists>su. Vwalk.vwalk_bet E z (z # su) y \<and> set su \<subseteq> set q"
  by (auto dest!: split_list dest: vwalk_bet_suff[unfolded append_Cons append_Nil])

text \<open>If no walk from a vertex of @{term S} outside @{term P} that avoids @{term P} reaches a
  vertex satisfying @{term T}, then neither does a walk that avoids @{term P} and meets
  @{term S}.\<close>

lemma dead_end_suffix:
  "\<lbrakk>\<forall>x\<in>S - P. \<forall>q y. Vwalk.vwalk_bet E x q y \<longrightarrow> set q \<inter> P = {} \<longrightarrow> \<not> T y;
    Vwalk.vwalk_bet E x q y; set q \<inter> P = {}; z \<in> set q; z \<in> S\<rbrakk> \<Longrightarrow> \<not> T y"
  using vwalk_bet_split_at[of z q E x y]
  by fastforce

subsection \<open>The locale fixing the data structures and the sub-procedure\<close>

text \<open>The phase uses the data structures of the breadth-first search and of the depth-first
  search. In addition, it has a sub-procedure @{term layered_init} that builds, for a map of
  distances, iterators over the neighbourhoods of the layered graph of these distances, with no
  neighbour iterated yet. Its contract is an assumption of the proofs locale, as are the
  contracts of the operations on frontiers, so that the definitions locale has no assumptions of
  its own and can be interpreted globally for any instance.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase =
  bfs: Hopcroft_Karp_BFS where nbs_invar = adj_invar and nbs_abstract = adj_abstract
    and nbs_K = adj_K and nbs_fold = adj_fold and dist_K = dist_K and dist_invar = dist_invar
    and dist_upd = dist_upd and dist_lookup = dist_lookup and mate_K = mate_K and nil = nil
    and mate_invar = mate_invar and mate_matching = mate_matching and mate_get = mate_get
    and front_U = front_U and front_invar = front_invar and front_set = front_set
    and front_empty = front_empty and front_push = front_push and front_is_empty = front_is_empty
    and G = G and L = L and R = R and front_iterate_rs = front_iterate_rs
    and front_iterate_dm = front_iterate_dm and front_iterate_ls = front_iterate_ls
    and vset_invar = vset_invar and vset_to_set = vset_to_set
    and vset_iterate_src = vset_iterate_src and adj = adj and left_vertices = left_vertices
    and M = M and dist_init = dist_init +
  lay: Hopcroft_Karp_Layered mate_K nil mate_invar mate_matching mate_get G L R dist_lookup M +
  cur: indexed_set_cursor where
      idx_invar = nbs_invar and idx_abstract = nbs_abstract and idx_current = nbs_current and
      idx_has = nbs_has and idx_iterated = nbs_iterated and idx_remaining = nbs_remaining and
      idx_move = nbs_move and K = K +
  seen_set: fixed_univ_set where U = U
      and fixed_univ_set_invar = seen_invar and fixed_univ_set_abstract = seen_abstract
      and fixed_univ_set_empty = seen_empty and fixed_univ_set_insert = seen_insert
      and fixed_univ_set_delete = seen_delete and fixed_univ_set_isin = seen_isin
  for adj_invar     :: "'adj \<Rightarrow> bool"
  and adj_abstract  :: "'adj \<Rightarrow> 'v \<Rightarrow> 'v set"
  and adj_K         :: "'v set"
  and adj_fold      :: "'adj \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> 'fset \<times> 'dmap \<Rightarrow> 'fset \<times> 'dmap) \<Rightarrow>
                        'fset \<times> 'dmap \<Rightarrow> 'fset \<times> 'dmap"
  and dist_K        :: "'v set"
  and dist_invar    :: "'dmap \<Rightarrow> bool"
  and dist_upd      :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat \<Rightarrow> 'dmap"
  and dist_lookup   :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat"
  and mate_K        :: "'v set"
  and nil           :: 'v
  and mate_invar    :: "'v set set \<Rightarrow> 'mate \<Rightarrow> bool"
  and mate_matching :: "'mate \<Rightarrow> 'v set set"
  and mate_get      :: "'mate \<Rightarrow> 'v \<Rightarrow> 'v"
  and front_U       :: "'v set"
  and front_invar   :: "'fset \<Rightarrow> bool"
  and front_set     :: "'fset \<Rightarrow> 'v set"
  and front_empty   :: 'fset
  and front_push    :: "'v \<Rightarrow> 'fset \<Rightarrow> 'fset"
  and front_is_empty :: "'fset \<Rightarrow> bool"
  and G             :: "'v set set"
  and L             :: "'v set"
  and R             :: "'v set"
  and front_iterate_rs :: "('fset \<times> bool \<Rightarrow> 'v \<Rightarrow> 'fset \<times> bool) \<Rightarrow> 'fset \<times> bool \<Rightarrow> 'fset \<Rightarrow>
                           'fset \<times> bool"
  and front_iterate_dm :: "('dmap \<Rightarrow> 'v \<Rightarrow> 'dmap) \<Rightarrow> 'dmap \<Rightarrow> 'fset \<Rightarrow> 'dmap"
  and front_iterate_ls :: "('fset \<times> 'dmap \<Rightarrow> 'v \<Rightarrow> 'fset \<times> 'dmap) \<Rightarrow> 'fset \<times> 'dmap \<Rightarrow> 'fset \<Rightarrow>
                           'fset \<times> 'dmap"
  and vset_invar    :: "'vset \<Rightarrow> bool"
  and vset_to_set   :: "'vset \<Rightarrow> 'v set"
  and vset_iterate_src :: "('fset \<Rightarrow> 'v \<Rightarrow> 'fset) \<Rightarrow> 'fset \<Rightarrow> 'vset \<Rightarrow> 'fset"
  and adj           :: 'adj
  and left_vertices :: 'vset
  and M             :: 'mate
  and dist_init     :: 'dmap
  and nbs_invar     :: "'nbs \<Rightarrow> bool"
  and nbs_abstract  :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'v set"
  and nbs_current   :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'v"
  and nbs_has       :: "'nbs \<Rightarrow> 'v \<Rightarrow> bool"
  and nbs_iterated  :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'v set"
  and nbs_remaining :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'v set"
  and nbs_move      :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'nbs"
  and K             :: "'v set"
  and seen_invar    :: "'sset \<Rightarrow> bool"
  and seen_abstract :: "'sset \<Rightarrow> 'v set"
  and seen_empty    :: "'sset"
  and seen_insert   :: "'v \<Rightarrow> 'sset \<Rightarrow> 'sset"
  and seen_delete   :: "'v \<Rightarrow> 'sset \<Rightarrow> 'sset"
  and seen_isin     :: "'sset \<Rightarrow> 'v \<Rightarrow> bool"
  and U             :: "'v set" +
  fixes layered_init :: "'dmap \<Rightarrow> 'nbs"
    and front_iterate_search ::
      "('sset \<times> 'nbs \<times> 'v list list \<Rightarrow> 'v \<Rightarrow> 'sset \<times> 'nbs \<times> 'v list list) \<Rightarrow>
       'sset \<times> 'nbs \<times> 'v list list \<Rightarrow> 'fset \<Rightarrow> 'sset \<times> 'nbs \<times> 'v list list"
begin

subsection \<open>The phase\<close>

text \<open>The breadth-first search, and the distances that it computes.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "phase_bfs_state = bfs.Hopcroft_Karp_BFS_run_impl"

definition \<^marker>\<open>provenance ai_human\<close> "phase_dists = Hopcroft_Karp_BFS_state.dists phase_bfs_state"

sublocale \<^marker>\<open>provenance ai_human\<close> dfs: Hopcroft_Karp_DFS where mate_K = mate_K and nil = nil and mate_invar = mate_invar
    and mate_matching = mate_matching and mate_get = mate_get and G = G and L = L and R = R
    and dist_lookup = dist_lookup and M = M and nbs_invar = nbs_invar
    and nbs_abstract = nbs_abstract and nbs_current = nbs_current and nbs_has = nbs_has
    and nbs_iterated = nbs_iterated and nbs_remaining = nbs_remaining and nbs_move = nbs_move
    and K = K and seen_invar = seen_invar and seen_abstract = seen_abstract
    and seen_empty = seen_empty and seen_insert = seen_insert and seen_delete = seen_delete
    and seen_isin = seen_isin and U = U and dists = phase_dists
  by unfold_locales

text \<open>The roots of the searches are the free left vertices, i.e.\ the sources of the
  breadth-first search.\<close>

abbreviation \<^marker>\<open>provenance ai_human\<close> "phase_roots \<equiv> bfs.bfs_sources_set"

text \<open>One search, from the root @{term r}, unless @{term r} has been seen already. The search is
  a parameter, so that the same step can be used with the search and with its executable
  twin.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "search_step search acc r =
  (case acc of (seen, cursors, paths) \<Rightarrow>
     if seen_isin seen r then acc
     else (case search r seen cursors of (res, seen', cursors') \<Rightarrow>
             (seen', cursors', case res of None \<Rightarrow> paths | Some p \<Rightarrow> p # paths)))"

definition \<^marker>\<open>provenance ai_human\<close> "phase_search search =
  front_iterate_search (search_step search) (seen_empty, layered_init phase_dists, []) phase_roots"

definition \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_Phase_run =
  (case free_level phase_bfs_state of
     None \<Rightarrow> []
   | Some k \<Rightarrow> snd (snd (phase_search dfs.Hopcroft_Karp_DFS_run)))"

definition \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_Phase_run_impl =
  (case free_level phase_bfs_state of
     None \<Rightarrow> []
   | Some k \<Rightarrow> snd (snd (phase_search dfs.Hopcroft_Karp_DFS_run_impl)))"

subsection \<open>The invariant of the searches\<close>

text \<open>After the searches from the roots @{term ds}: the seen set and the iterators can be
  passed to the next search; every path leads in the layered graph from a free left vertex to a
  target, and is seen; the paths are pairwise disjoint; every seen vertex that is not on a path
  is a dead end, i.e.\ no walk of the layered graph that avoids the paths leads from it to a
  target; and the roots are seen.\<close>

definition "invar_phase_search ds acc =
  (case acc of (seen, cursors, paths) \<Rightarrow>
     dfs.invar_search seen cursors \<and>
     (\<forall>p\<in>set paths. p \<noteq> [] \<and> hd p \<in> bfs.bfs_sources \<and> dfs.target (last p) \<and> distinct p \<and>
        successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p \<and> set p \<subseteq> seen_abstract seen) \<and>
     sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) paths \<and>
     (\<forall>x\<in>seen_abstract seen - \<Union> (set ` set paths). \<forall>q y.
        Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow> set q \<inter> \<Union> (set ` set paths) = {} \<longrightarrow>
          \<not> dfs.target y) \<and>
     set ds \<subseteq> seen_abstract seen)"

subsection \<open>Input conditions\<close>

text \<open>The input conditions of the breadth-first search; the right side is finite; and all
  vertices are in the universe of the seen set and in the index set of the iterators.\<close>

definition "Hopcroft_Karp_Phase_axiom =
  (bfs.Hopcroft_Karp_BFS_axiom \<and> finite R \<and> L \<union> R \<subseteq> U \<and> L \<union> R \<subseteq> K)"

end

subsection \<open>The proofs\<close>

text \<open>The proofs assume the input conditions, the contracts of the folds (see
  @{locale Hopcroft_Karp_BFS_thms}), including the fold of the searches, and the contract of the
  sub-procedure @{term layered_init}, for every map of distances.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_thms = Hopcroft_Karp_Phase +
  assumes Hopcroft_Karp_Phase_axiom: Hopcroft_Karp_Phase_axiom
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
  and vset_iterate_src:
    "\<And>V. vset_invar V \<Longrightarrow> \<exists>vs. set vs = vset_to_set V \<and> distinct vs \<and>
       (\<forall>f init. vset_iterate_src f init V = foldl f init vs)"
  and layered_init:
    "\<And>dm. dist_invar dm \<Longrightarrow> nbs_invar (layered_init dm)"
    "\<And>dm v. \<lbrakk>dist_invar dm; v \<in> K\<rbrakk> \<Longrightarrow> nbs_iterated (layered_init dm) v = {}"
    "\<And>dm v. \<lbrakk>dist_invar dm; v \<in> K\<rbrakk> \<Longrightarrow>
       nbs_abstract (layered_init dm) v = Pair_Graph.neighbourhood (lay.layered_graph_of dm) v"
begin

lemma phase_axiom_props:
  "bfs.Hopcroft_Karp_BFS_axiom" "finite R" "L \<union> R \<subseteq> U" "L \<union> R \<subseteq> K"
  using Hopcroft_Karp_Phase_axiom
  by (auto simp: Hopcroft_Karp_Phase_axiom_def)

sublocale bfs: Hopcroft_Karp_BFS_thms where nbs_invar = adj_invar and nbs_abstract = adj_abstract
    and nbs_K = adj_K and nbs_fold = adj_fold and dist_K = dist_K and dist_invar = dist_invar
    and dist_upd = dist_upd and dist_lookup = dist_lookup and mate_K = mate_K and nil = nil
    and mate_invar = mate_invar and mate_matching = mate_matching and mate_get = mate_get
    and front_U = front_U and front_invar = front_invar and front_set = front_set
    and front_empty = front_empty and front_push = front_push and front_is_empty = front_is_empty
    and G = G and L = L and R = R and front_iterate_rs = front_iterate_rs
    and front_iterate_dm = front_iterate_dm and front_iterate_ls = front_iterate_ls
    and vset_invar = vset_invar and vset_to_set = vset_to_set
    and vset_iterate_src = vset_iterate_src and adj = adj and left_vertices = left_vertices
    and M = M and dist_init = dist_init
proof(unfold_locales, goal_cases)
  case 1
  show ?case
    by (rule phase_axiom_props(1))
qed (fact front_empty front_push front_is_empty front_iterations(1-3) vset_iterate_src)+

sublocale dfs: Hopcroft_Karp_DFS_thms where mate_K = mate_K and nil = nil
    and mate_invar = mate_invar and mate_matching = mate_matching and mate_get = mate_get
    and G = G and L = L and R = R and dist_lookup = dist_lookup and M = M
    and nbs_invar = nbs_invar and nbs_abstract = nbs_abstract and nbs_current = nbs_current
    and nbs_has = nbs_has and nbs_iterated = nbs_iterated and nbs_remaining = nbs_remaining
    and nbs_move = nbs_move and K = K and seen_invar = seen_invar and seen_abstract = seen_abstract
    and seen_empty = seen_empty and seen_insert = seen_insert and seen_delete = seen_delete
    and seen_isin = seen_isin and U = U and dists = phase_dists
proof(unfold_locales, goal_cases)
  case 1
  show ?case
    using bfs.input_props_graph(1) bfs.finite_left bfs.input_props(3) phase_axiom_props(2-4)
    by (simp add: dfs.Hopcroft_Karp_DFS_axiom_def)
qed

lemma free_vertex_eq: "lay.free_vertex v = bfs.free_vertex v"
  by (simp add: lay.free_vertex_def bfs.free_vertex_def)

subsubsection \<open>The result of the breadth-first search\<close>

lemma phase_bfs_state_run: "phase_bfs_state = bfs.Hopcroft_Karp_BFS_run"
  by (simp add: phase_bfs_state_def bfs.Hopcroft_Karp_BFS_run_impl_same)

lemma phase_bfs_none:
  "free_level phase_bfs_state = None \<Longrightarrow> \<forall>r\<in>R. bfs.free_vertex r \<longrightarrow> bfs.alt_dist r = \<infinity>"
  using bfs.Hopcroft_Karp_BFS_correct_1
  by (simp add: phase_bfs_state_run bfs.Hopcroft_Karp_BFS_run_def)

lemma phase_bfs_some:
  assumes "free_level phase_bfs_state = Some k"
  shows "bfs.dists_exact k phase_dists" "\<exists>r\<in>R. bfs.free_vertex r \<and> bfs.alt_dist r = enat k"
    "\<forall>r\<in>R. bfs.free_vertex r \<longrightarrow> enat k \<le> bfs.alt_dist r"
  using bfs.Hopcroft_Karp_BFS_correct_2[of k] assms
  by (simp_all add: phase_dists_def phase_bfs_state_run bfs.Hopcroft_Karp_BFS_run_def)

lemma phase_dists_invar: "dist_invar phase_dists"
  using bfs.invar_1_holds[OF bfs.initial_state_props(6,1,2,3)]
  by (simp add: phase_dists_def phase_bfs_state_run bfs.Hopcroft_Karp_BFS_run_def bfs.invar_1_def)

subsubsection \<open>The searches\<close>

text \<open>The searches visit the roots in the order of a list, which is the same for the searches
  and their executable twins.\<close>

lemma phase_roots_list:
  "\<exists>rs. set rs = bfs.bfs_sources \<and> distinct rs \<and>
     (\<forall>search. phase_search search =
        foldl (search_step search) (seen_empty, layered_init phase_dists, []) rs)"
  using front_iterations(4)[OF bfs.bfs_sources_set(1)] bfs.bfs_sources_set(2)
  by (auto simp: phase_search_def)

lemma phase_search_invar_init: "invar_phase_search [] (seen_empty, layered_init phase_dists, [])"
  using layered_init[OF phase_dists_invar] seen_set.fixed_univ_set_empty
  by (auto simp: invar_phase_search_def dfs.invar_search_def)

lemma invar_phase_searchD:
  assumes "invar_phase_search ds (seen, cursors, paths)"
  shows "dfs.invar_search seen cursors"
    "\<forall>p\<in>set paths. p \<noteq> [] \<and> hd p \<in> bfs.bfs_sources \<and> dfs.target (last p) \<and> distinct p \<and>
       successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p \<and> set p \<subseteq> seen_abstract seen"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) paths"
    "\<forall>x\<in>seen_abstract seen - \<Union> (set ` set paths). \<forall>q y.
       Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow> set q \<inter> \<Union> (set ` set paths) = {} \<longrightarrow>
         \<not> dfs.target y"
    "set ds \<subseteq> seen_abstract seen"
  using assms
  by (simp_all add: invar_phase_search_def)

lemma invar_phase_searchI:
  "\<lbrakk>dfs.invar_search seen cursors;
    \<forall>p\<in>set paths. p \<noteq> [] \<and> hd p \<in> bfs.bfs_sources \<and> dfs.target (last p) \<and> distinct p \<and>
       successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p \<and> set p \<subseteq> seen_abstract seen;
    sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) paths;
    \<forall>x\<in>seen_abstract seen - \<Union> (set ` set paths). \<forall>q y.
       Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow> set q \<inter> \<Union> (set ` set paths) = {} \<longrightarrow>
         \<not> dfs.target y;
    set ds \<subseteq> seen_abstract seen\<rbrakk> \<Longrightarrow> invar_phase_search ds (seen, cursors, paths)"
  by (simp add: invar_phase_search_def)

lemma bfs_sources_vertex: "r \<in> bfs.bfs_sources \<Longrightarrow> r \<in> L \<union> R"
  by (auto simp: bfs.bfs_sources_def)

lemma phase_not_seen:
  "\<lbrakk>invar_phase_search ds (seen, cursors, paths); \<not> seen_isin seen r\<rbrakk> \<Longrightarrow> r \<notin> seen_abstract seen"
  using seen_set.fixed_univ_set_isin[of seen r]
  by (auto simp: invar_phase_search_def dfs.invar_search_def)

text \<open>A search from a root that has been seen already changes nothing.\<close>

lemma search_step_seen:
  "\<lbrakk>invar_phase_search ds (seen, cursors, paths); seen_isin seen r\<rbrakk> \<Longrightarrow>
   invar_phase_search (ds @ [r]) (seen, cursors, paths)"
  using seen_set.fixed_univ_set_isin[of seen r]
  by (auto simp: invar_phase_search_def dfs.invar_search_def)

text \<open>The dead ends after a search: a walk that avoids the paths, and the path that the search
  found, leads from a vertex seen in the search to no target.\<close>

lemma phase_dead_end_disj:
  "\<lbrakk>dfs.invar_search seen cursors; r \<in> bfs.bfs_sources; r \<notin> seen_abstract seen;
    dfs.Hopcroft_Karp_DFS_run r seen cursors = (res, seen', cursors'); set q \<inter> seen_abstract seen = {};
    x \<in> seen_abstract seen' - (set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p) \<union> P);
    Vwalk.vwalk_bet dfs.layered_graph x q y;
    set q \<inter> (set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p) \<union> P) = {}\<rbrakk> \<Longrightarrow> \<not> dfs.target y"
  using dfs.Hopcroft_Karp_DFS_run_dead_ends[of seen cursors r res seen' cursors' x q y]
    bfs_sources_vertex[of r] walk_start_in[of dfs.layered_graph x q y]
  by blast

lemma phase_dead_end_new:
  assumes "dfs.invar_search seen cursors" "r \<in> bfs.bfs_sources" "r \<notin> seen_abstract seen"
    "dfs.Hopcroft_Karp_DFS_run r seen cursors = (res, seen', cursors')"
    "\<forall>x\<in>seen_abstract seen - P. \<forall>q y. Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow>
       set q \<inter> P = {} \<longrightarrow> \<not> dfs.target y"
    "x \<in> seen_abstract seen' - (set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p) \<union> P)"
    "Vwalk.vwalk_bet dfs.layered_graph x q y"
    "set q \<inter> (set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p) \<union> P) = {}"
  shows "\<not> dfs.target y"
proof(cases "set q \<inter> seen_abstract seen = {}")
  case True
  thus ?thesis
    using phase_dead_end_disj[of seen cursors r res seen' cursors'] assms
    by blast
next
  case False
  then obtain z where "z \<in> set q" "z \<in> seen_abstract seen"
    by blast
  thus ?thesis
    using dead_end_suffix[OF assms(5,7) _ \<open>z \<in> set q\<close>] assms(8)
    by blast
qed

lemma phase_dead_ends_step:
  "\<lbrakk>dfs.invar_search seen cursors; r \<in> bfs.bfs_sources; r \<notin> seen_abstract seen;
    dfs.Hopcroft_Karp_DFS_run r seen cursors = (res, seen', cursors');
    \<forall>x\<in>seen_abstract seen - P. \<forall>q y. Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow>
      set q \<inter> P = {} \<longrightarrow> \<not> dfs.target y\<rbrakk> \<Longrightarrow>
   \<forall>x\<in>seen_abstract seen' - (set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p) \<union> P).
     \<forall>q y. Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow>
       set q \<inter> (set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p) \<union> P) = {} \<longrightarrow> \<not> dfs.target y"
  using phase_dead_end_new[of seen cursors r res seen' cursors' P]
  by blast

text \<open>A search that finds no path, and a search that finds a path, keep the invariant.\<close>

lemma phase_list_all_Cons: "\<lbrakk>\<forall>q\<in>set ps. Q q; Q p\<rbrakk> \<Longrightarrow> \<forall>q\<in>set (p # ps). Q q"
  by simp

lemma phase_paths_mono:
  "\<lbrakk>\<forall>q\<in>set paths. q \<noteq> [] \<and> hd q \<in> bfs.bfs_sources \<and> dfs.target (last q) \<and> distinct q \<and>
      successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) q \<and> set q \<subseteq> S; S \<subseteq> S'\<rbrakk> \<Longrightarrow>
   \<forall>q\<in>set paths. q \<noteq> [] \<and> hd q \<in> bfs.bfs_sources \<and> dfs.target (last q) \<and> distinct q \<and>
      successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) q \<and> set q \<subseteq> S'"
  by blast

lemma phase_paths_found:
  "\<lbrakk>\<forall>q\<in>set paths. q \<noteq> [] \<and> hd q \<in> bfs.bfs_sources \<and> dfs.target (last q) \<and> distinct q \<and>
      successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) q \<and> set q \<subseteq> S;
    set p \<inter> S = {}; sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) paths\<rbrakk> \<Longrightarrow>
   sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) (p # paths)"
  by (auto simp: disjoint_iff)

lemma search_step_none:
  "\<lbrakk>invar_phase_search ds (seen, cursors, paths); r \<in> bfs.bfs_sources; r \<notin> seen_abstract seen;
    dfs.Hopcroft_Karp_DFS_run r seen cursors = (None, seen', cursors')\<rbrakk> \<Longrightarrow>
   invar_phase_search (ds @ [r]) (seen', cursors', paths)"
proof-
  assume inv: "invar_phase_search ds (seen, cursors, paths)" and r: "r \<in> bfs.bfs_sources"
    "r \<notin> seen_abstract seen" and run: "dfs.Hopcroft_Karp_DFS_run r seen cursors = (None, seen', cursors')"
  note D = invar_phase_searchD[OF inv]
  note I = dfs.Hopcroft_Karp_DFS_run_invar[OF D(1) bfs_sources_vertex[OF r(1)] r(2) run]
  show ?thesis
  proof(rule invar_phase_searchI)
    show "dfs.invar_search seen' cursors'"
      by (fact I(1))
    show "\<forall>q\<in>set paths. q \<noteq> [] \<and> hd q \<in> bfs.bfs_sources \<and> dfs.target (last q) \<and> distinct q \<and>
        successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) q \<and> set q \<subseteq> seen_abstract seen'"
      using phase_paths_mono[OF D(2)] I(2)
      by blast
    show "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) paths"
      by (fact D(3))
    show "\<forall>x\<in>seen_abstract seen' - \<Union> (set ` set paths). \<forall>q y.
        Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow> set q \<inter> \<Union> (set ` set paths) = {} \<longrightarrow>
          \<not> dfs.target y"
      using phase_dead_ends_step[OF D(1) r(1) r(2) run D(4)]
      by simp
    show "set (ds @ [r]) \<subseteq> seen_abstract seen'"
      using D(5) I(2)
      by auto
  qed
qed

lemma search_step_found:
  "\<lbrakk>invar_phase_search ds (seen, cursors, paths); r \<in> bfs.bfs_sources; r \<notin> seen_abstract seen;
    dfs.Hopcroft_Karp_DFS_run r seen cursors = (Some p, seen', cursors')\<rbrakk> \<Longrightarrow>
   invar_phase_search (ds @ [r]) (seen', cursors', p # paths)"
proof-
  assume inv: "invar_phase_search ds (seen, cursors, paths)" and r: "r \<in> bfs.bfs_sources"
    "r \<notin> seen_abstract seen" and run: "dfs.Hopcroft_Karp_DFS_run r seen cursors = (Some p, seen', cursors')"
  note D = invar_phase_searchD[OF inv]
  note I = dfs.Hopcroft_Karp_DFS_run_invar[OF D(1) bfs_sources_vertex[OF r(1)] r(2) run]
  note F = dfs.Hopcroft_Karp_DFS_run_found[OF D(1) bfs_sources_vertex[OF r(1)] r(2) run]
  show ?thesis
  proof(rule invar_phase_searchI)
    show "dfs.invar_search seen' cursors'"
      by (fact I(1))
    show "\<forall>q\<in>set (p # paths). q \<noteq> [] \<and> hd q \<in> bfs.bfs_sources \<and> dfs.target (last q) \<and> distinct q \<and>
        successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) q \<and> set q \<subseteq> seen_abstract seen'"
    proof(rule phase_list_all_Cons)
      show "\<forall>q\<in>set paths. q \<noteq> [] \<and> hd q \<in> bfs.bfs_sources \<and> dfs.target (last q) \<and> distinct q \<and>
          successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) q \<and> set q \<subseteq> seen_abstract seen'"
        using phase_paths_mono[OF D(2)] I(2)
        by blast
      show "p \<noteq> [] \<and> hd p \<in> bfs.bfs_sources \<and> dfs.target (last p) \<and> distinct p \<and>
          successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p \<and> set p \<subseteq> seen_abstract seen'"
        using F r(1)
        by simp
    qed
    show "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) (p # paths)"
      using phase_paths_found[OF D(2) F(6) D(3)]
      by blast
    show "\<forall>x\<in>seen_abstract seen' - \<Union> (set ` set (p # paths)). \<forall>q y.
        Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow> set q \<inter> \<Union> (set ` set (p # paths)) = {} \<longrightarrow>
          \<not> dfs.target y"
      using phase_dead_ends_step[OF D(1) r(1) r(2) run D(4)]
      by simp
    show "set (ds @ [r]) \<subseteq> seen_abstract seen'"
      using D(5) I(2)
      by auto
  qed
qed

lemma search_step_none_step:
  "\<lbrakk>invar_phase_search ds (seen, cursors, paths); r \<in> bfs.bfs_sources; \<not> seen_isin seen r;
    dfs.Hopcroft_Karp_DFS_run r seen cursors = (None, seen', cursors')\<rbrakk> \<Longrightarrow>
   invar_phase_search (ds @ [r]) (search_step dfs.Hopcroft_Karp_DFS_run (seen, cursors, paths) r)"
  using search_step_none[of ds seen cursors paths r seen' cursors'] phase_not_seen[of ds seen cursors paths r]
  by (simp add: search_step_def)

lemma search_step_found_step:
  "\<lbrakk>invar_phase_search ds (seen, cursors, paths); r \<in> bfs.bfs_sources; \<not> seen_isin seen r;
    dfs.Hopcroft_Karp_DFS_run r seen cursors = (Some p, seen', cursors')\<rbrakk> \<Longrightarrow>
   invar_phase_search (ds @ [r]) (search_step dfs.Hopcroft_Karp_DFS_run (seen, cursors, paths) r)"
  using search_step_found[of ds seen cursors paths r p seen' cursors'] phase_not_seen[of ds seen cursors paths r]
  by (simp add: search_step_def)

lemma search_step_invar_triple:
  assumes "invar_phase_search ds (seen, cursors, paths)" "r \<in> bfs.bfs_sources"
  shows "invar_phase_search (ds @ [r]) (search_step dfs.Hopcroft_Karp_DFS_run (seen, cursors, paths) r)"
proof(cases "seen_isin seen r")
  case True
  thus ?thesis
    using search_step_seen[OF assms(1)]
    by (simp add: search_step_def)
next
  case False
  obtain res seen' cursors' where run: "dfs.Hopcroft_Karp_DFS_run r seen cursors = (res, seen', cursors')"
    by (cases "dfs.Hopcroft_Karp_DFS_run r seen cursors" rule: prod_cases3) blast
  show ?thesis
  proof(cases res)
    case None
    thus ?thesis
      using False assms run search_step_none_step[of ds seen cursors paths r seen' cursors']
      by simp
  next
    case (Some p)
    thus ?thesis
      using False assms run search_step_found_step[of ds seen cursors paths r p seen' cursors']
      by simp
  qed
qed

lemma search_step_invar:
  "\<lbrakk>invar_phase_search ds acc; r \<in> bfs.bfs_sources\<rbrakk> \<Longrightarrow>
   invar_phase_search (ds @ [r]) (search_step dfs.Hopcroft_Karp_DFS_run acc r)"
  by (cases acc rule: prod_cases3) (simp add: search_step_invar_triple)

lemma phase_search_invar:
  "\<lbrakk>invar_phase_search ds acc; set rs \<subseteq> bfs.bfs_sources\<rbrakk> \<Longrightarrow>
     invar_phase_search (ds @ rs) (foldl (search_step dfs.Hopcroft_Karp_DFS_run) acc rs)"
proof(induction rs arbitrary: ds acc)
  case (Cons r rs)
  thus ?case
    using search_step_invar[of ds acc r]
      Cons.IH[of "ds @ [r]" "search_step dfs.Hopcroft_Karp_DFS_run acc r"]
    by simp
qed simp

lemma phase_search_final_ex:
  "\<exists>rs. set rs = bfs.bfs_sources \<and> invar_phase_search rs (phase_search dfs.Hopcroft_Karp_DFS_run)"
  using phase_roots_list phase_search_invar[OF phase_search_invar_init]
  by auto

lemma phase_search_final:
  obtains rs where "set rs = bfs.bfs_sources"
    "invar_phase_search rs (phase_search dfs.Hopcroft_Karp_DFS_run)"
  using phase_search_final_ex
  by blast

lemma phase_search_final_triple:
  "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths) \<Longrightarrow>
   \<exists>rs. set rs = bfs.bfs_sources \<and> invar_phase_search rs (seen, cursors, paths)"
  using phase_search_final_ex
  by simp

lemma phase_search_sources_seen:
  "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths) \<Longrightarrow>
   bfs.bfs_sources \<subseteq> seen_abstract seen"
  using phase_search_final_triple[of seen cursors paths]
  by (auto dest: invar_phase_searchD(5))

lemma phase_search_dead_ends:
  assumes "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths)"
  shows "\<forall>x\<in>seen_abstract seen - \<Union> (set ` set paths). \<forall>q y.
     Vwalk.vwalk_bet dfs.layered_graph x q y \<longrightarrow> set q \<inter> \<Union> (set ` set paths) = {} \<longrightarrow>
       \<not> dfs.target y"
proof-
  obtain rs where "invar_phase_search rs (seen, cursors, paths)"
    using phase_search_final_triple[OF assms]
    by blast
  thus ?thesis
    by (rule invar_phase_searchD(4))
qed

text \<open>Every walk of the layered graph from a free left vertex to a target meets a path.\<close>

lemma phase_search_maximal:
  "\<lbrakk>phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths); s \<in> bfs.bfs_sources;
    Vwalk.vwalk_bet dfs.layered_graph s q y; dfs.target y\<rbrakk> \<Longrightarrow>
   set q \<inter> \<Union> (set ` set paths) \<noteq> {}"
  using phase_search_sources_seen[of seen cursors paths] phase_search_dead_ends[of seen cursors paths]
    walk_start_in[of dfs.layered_graph s q y]
  by blast

lemma phase_search_paths:
  assumes "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths)" "p \<in> set paths"
  shows "p \<noteq> []" "hd p \<in> bfs.bfs_sources" "dfs.target (last p)" "distinct p"
    "successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p"
  using assms phase_search_final_triple[OF assms(1)]
  by (auto simp: invar_phase_search_def)

lemma phase_search_disjoint:
  "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths) \<Longrightarrow>
   sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) paths"
  using phase_search_final_triple[of seen cursors paths]
  by (auto simp: invar_phase_search_def)

text \<open>The executable searches compute the same paths.\<close>

lemma search_step_impl_triple:
  "\<lbrakk>invar_phase_search ds (seen, cursors, paths); r \<in> bfs.bfs_sources\<rbrakk> \<Longrightarrow>
   search_step dfs.Hopcroft_Karp_DFS_run_impl (seen, cursors, paths) r =
   search_step dfs.Hopcroft_Karp_DFS_run (seen, cursors, paths) r"
  using dfs.Hopcroft_Karp_DFS_run_impl_same[of seen cursors r] bfs_sources_vertex[of r]
    phase_not_seen[of ds seen cursors paths r] invar_phase_searchD(1)[of ds seen cursors paths]
  by (auto simp: search_step_def)

lemma search_step_impl:
  "\<lbrakk>invar_phase_search ds acc; r \<in> bfs.bfs_sources\<rbrakk> \<Longrightarrow>
   search_step dfs.Hopcroft_Karp_DFS_run_impl acc r = search_step dfs.Hopcroft_Karp_DFS_run acc r"
  by (cases acc rule: prod_cases3) (simp add: search_step_impl_triple)

lemma phase_search_impl_foldl:
  "\<lbrakk>invar_phase_search ds acc; set rs \<subseteq> bfs.bfs_sources\<rbrakk> \<Longrightarrow>
     foldl (search_step dfs.Hopcroft_Karp_DFS_run_impl) acc rs =
       foldl (search_step dfs.Hopcroft_Karp_DFS_run) acc rs"
proof(induction rs arbitrary: ds acc)
  case (Cons r rs)
  thus ?case
    using search_step_invar[of ds acc r] search_step_impl[of ds acc r]
      Cons.IH[of "ds @ [r]" "search_step dfs.Hopcroft_Karp_DFS_run acc r"]
    by simp
qed simp

lemma phase_search_impl:
  "phase_search dfs.Hopcroft_Karp_DFS_run_impl = phase_search dfs.Hopcroft_Karp_DFS_run"
  using phase_roots_list phase_search_impl_foldl[OF phase_search_invar_init]
  by auto

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_run_impl_same:
  "Hopcroft_Karp_Phase_run_impl = Hopcroft_Karp_Phase_run"
  unfolding Hopcroft_Karp_Phase_run_impl_def Hopcroft_Karp_Phase_run_def phase_search_impl
  by (rule refl)

subsubsection \<open>Walks along which the alternating distance grows by one\<close>

lemma successively_weaken: "successively (\<lambda>u v. P u v \<and> Q u v) xs \<Longrightarrow> successively Q xs"
  by (induction xs rule: list_induct012) auto

lemma alt_dist_plus_one: "\<lbrakk>bfs.alt_dist y = bfs.alt_dist x + 1; bfs.alt_dist x = enat a\<rbrakk> \<Longrightarrow>
   bfs.alt_dist y = enat (Suc a)"
  by simp

lemma plus_one_walk_last:
  "\<lbrakk>successively (\<lambda>u v. bfs.alt_dist v = bfs.alt_dist u + 1) xs; xs \<noteq> [];
    bfs.alt_dist (hd xs) = enat a\<rbrakk> \<Longrightarrow> bfs.alt_dist (last xs) = enat (a + length xs - 1)"
proof(induction xs arbitrary: a rule: list_induct012)
  case (cons x y zs)
  show ?case
    using cons.prems alt_dist_plus_one[of y x a] cons.IH(2)[of "Suc a"]
    by simp
qed simp_all

lemma alt_dist_le_succ: "bfs.alt_dist y = bfs.alt_dist x + 1 \<Longrightarrow> bfs.alt_dist x \<le> bfs.alt_dist y"
  using bfs.enat_le_plus_one[of "bfs.alt_dist x"]
  by simp

lemma plus_one_walk_le_last:
  "\<lbrakk>successively (\<lambda>u v. bfs.alt_dist v = bfs.alt_dist u + 1) xs; x \<in> set xs\<rbrakk> \<Longrightarrow>
     bfs.alt_dist x \<le> bfs.alt_dist (last xs)"
proof(induction xs arbitrary: x rule: list_induct012)
  case (cons a b zs)
  show ?case
    using cons.prems cons.IH(2)[of b] cons.IH(2)[of x] alt_dist_le_succ[of b a]
      order_trans[of "bfs.alt_dist a" "bfs.alt_dist b" "bfs.alt_dist (last (b # zs))"]
    by (cases "x = a") simp_all
qed simp_all

lemma alt_dist_edge_le: "\<lbrakk>(x, y) \<in> bfs.alt_graph; bfs.alt_dist x \<le> enat a\<rbrakk> \<Longrightarrow> bfs.alt_dist y \<le> enat (Suc a)"
  using bfs.alt_dist_edge[of x y] add_right_mono[of "bfs.alt_dist x" "enat a" 1]
  by (auto intro: order_trans simp: eSuc_enat one_enat_def)

lemma alt_walk_bound_le:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs; xs \<noteq> []; bfs.alt_dist (hd xs) \<le> enat a\<rbrakk> \<Longrightarrow>
     bfs.alt_dist (last xs) \<le> enat (a + length xs - 1)"
proof(induction xs arbitrary: a rule: list_induct012)
  case (cons x y zs)
  show ?case
    using cons.prems alt_dist_edge_le[of x y a] cons.IH(2)[of "Suc a"]
    by simp
qed simp_all

lemma alt_walk_bound:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs; xs \<noteq> []; bfs.alt_dist (hd xs) = enat a\<rbrakk> \<Longrightarrow>
     bfs.alt_dist (last xs) \<le> enat (a + length xs - 1)"
  using alt_walk_bound_le[of xs a]
  by simp

lemma alt_walk_from_source:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs; xs \<noteq> []; hd xs \<in> bfs.bfs_sources\<rbrakk> \<Longrightarrow>
     bfs.alt_dist (last xs) \<le> enat (length xs - 1)"
  using alt_walk_bound[of xs 0] bfs.alt_dist_sources[of "hd xs"]
  by (simp add: zero_enat_def)

lemma enat_le_trans: "\<lbrakk>enat k \<le> (x::enat); x \<le> enat n\<rbrakk> \<Longrightarrow> k \<le> n"
  using order_trans[of "enat k" x "enat n"]
  by simp

lemma alt_dist_enat_le: "bfs.alt_dist y \<le> enat n \<Longrightarrow> \<exists>b. bfs.alt_dist y = enat b \<and> b \<le> n"
  by (cases "bfs.alt_dist y") auto

text \<open>If the alternating distance at the end of a walk is as large as the walk allows, it grows
  by one along every edge.\<close>

lemma alt_walk_tight:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs; xs \<noteq> []; bfs.alt_dist (hd xs) = enat a;
    enat (a + length xs - 1) \<le> bfs.alt_dist (last xs)\<rbrakk> \<Longrightarrow>
     successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph \<and> bfs.alt_dist v = bfs.alt_dist u + 1) xs"
proof(induction xs arbitrary: a rule: list_induct012)
  case (cons x y zs)
  obtain b where b: "bfs.alt_dist y = enat b" "b \<le> Suc a"
    using cons.prems alt_dist_edge_le[of x y a] alt_dist_enat_le[of y "Suc a"]
    by auto
  hence "bfs.alt_dist (last (y # zs)) \<le> enat (b + length zs)"
    using alt_walk_bound[of "y # zs" b] cons.prems(1)
    by simp
  hence "b = Suc a"
    using enat_le_trans[of "Suc (a + length zs)" "bfs.alt_dist (last (y # zs))" "b + length zs"]
      cons.prems(4) b(2)
    by simp
  thus ?case
    using cons.IH(2)[of "Suc a"] cons.prems b(1)
    by simp
qed simp_all

text \<open>A vertex at alternating distance @{term n} is the end of a walk from a free left vertex along
  which the alternating distance grows by one.\<close>

lemma alt_dist_parent_ex:
  "\<lbrakk>v \<notin> bfs.bfs_sources; bfs.alt_dist v \<noteq> \<infinity>\<rbrakk> \<Longrightarrow>
   \<exists>w. bfs.alt_dist w + 1 = bfs.alt_dist v \<and> (w, v) \<in> bfs.alt_graph"
  using bfs.alt_dist_parent
  by blast

lemma enat_plus_one_eq_Suc: "\<lbrakk>(x::enat) + 1 = y; y = enat (Suc n)\<rbrakk> \<Longrightarrow> x = enat n"
  by (cases x) (auto simp: one_enat_def)

lemma alt_dist_succ_not_source: "bfs.alt_dist v = enat (Suc n) \<Longrightarrow> v \<notin> bfs.bfs_sources"
  using bfs.alt_dist_sources[of v]
  by (auto simp: zero_enat_def)

lemma alt_dist_pred:
  "bfs.alt_dist v = enat (Suc n) \<Longrightarrow>
   \<exists>w. bfs.alt_dist w = enat n \<and> bfs.alt_dist v = bfs.alt_dist w + 1 \<and> (w, v) \<in> bfs.alt_graph"
  using alt_dist_parent_ex[of v] alt_dist_succ_not_source[of v n]
  by (auto dest: enat_plus_one_eq_Suc)

lemma alt_dist_walk_step:
  "\<lbrakk>(w, v) \<in> bfs.alt_graph; bfs.alt_dist v = bfs.alt_dist w + 1; xs \<noteq> []; last xs = w;
    successively (\<lambda>u w. (u, w) \<in> bfs.alt_graph \<and> bfs.alt_dist w = bfs.alt_dist u + 1) xs\<rbrakk> \<Longrightarrow>
   successively (\<lambda>u w. (u, w) \<in> bfs.alt_graph \<and> bfs.alt_dist w = bfs.alt_dist u + 1) (xs @ [v])"
  by (simp add: successively_append_iff)

lemma alt_dist_walk:
  "bfs.alt_dist v = enat n \<Longrightarrow>
     \<exists>xs. xs \<noteq> [] \<and> hd xs \<in> bfs.bfs_sources \<and> last xs = v \<and> length xs = Suc n \<and>
       successively (\<lambda>u w. (u, w) \<in> bfs.alt_graph \<and> bfs.alt_dist w = bfs.alt_dist u + 1) xs"
proof(induction n arbitrary: v)
  case 0
  thus ?case
    using bfs.alt_dist_zero[of v]
    by (auto simp: zero_enat_def intro: exI[of _ "[v]"])
next
  case (Suc n)
  then obtain w where w: "bfs.alt_dist w = enat n" "bfs.alt_dist v = bfs.alt_dist w + 1"
    "(w, v) \<in> bfs.alt_graph"
    using alt_dist_pred
    by blast
  then obtain xs where xs: "xs \<noteq> []" "hd xs \<in> bfs.bfs_sources" "last xs = w" "length xs = Suc n"
    "successively (\<lambda>u w. (u, w) \<in> bfs.alt_graph \<and> bfs.alt_dist w = bfs.alt_dist u + 1) xs"
    using Suc.IH
    by blast
  show ?case
    using xs w(2,3) alt_dist_walk_step[of w v xs]
    by (intro exI[of _ "xs @ [v]"]) simp
qed

subsubsection \<open>Walks and paths\<close>

lemma successively_vwalk_bet:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> E) xs; length xs \<ge> 2\<rbrakk> \<Longrightarrow> Vwalk.vwalk_bet E (hd xs) xs (last xs)"
proof(induction xs rule: list_induct012)
  case (cons x y zs)
  show ?case
  proof(cases zs)
    case Nil
    thus ?thesis
      using cons.prems
      by (auto simp: Vwalk.vwalk_bet_def)
  next
    case (Cons z zs')
    hence "Vwalk.vwalk_bet E y (y # zs) (last (y # zs))"
      using cons.IH(2) cons.prems
      by simp
    thus ?thesis
      using cons.prems
      by (auto simp: Vwalk.vwalk_bet_def)
  qed
qed simp_all

lemma successively_path:
  "\<lbrakk>successively (\<lambda>u v. {u, v} \<in> G) xs; xs \<noteq> [] \<Longrightarrow> hd xs \<in> Vs G\<rbrakk> \<Longrightarrow> path G xs"
proof(induction xs rule: list_induct012)
  case (cons x y zs)
  thus ?case
    using cons.IH(2)
    by (auto simp: Vs_def intro: path2)
qed (simp_all add: path1)

lemma matched_edge_G: "\<not> bfs.free_vertex u \<Longrightarrow> {u, mate_get M u} \<in> G"
  using bfs.mate.get_partner[OF bfs.input_props(3), of u "mate_get M u"]
    bfs.mate.matching[OF bfs.input_props(3)]
  by (auto simp: bfs.free_vertex_def)

lemma layered_edge_G: "(u, v) \<in> dfs.layered_graph \<Longrightarrow> {u, v} \<in> G"
  using matched_edge_G[of u]
  by (auto simp: dfs.layered_graph_iff free_vertex_eq)

lemma successively_layered_G:
  "successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) xs \<Longrightarrow> successively (\<lambda>u v. {u, v} \<in> G) xs"
  by (induction xs rule: list_induct012) (auto dest: layered_edge_G)

subsubsection \<open>Augmenting paths and walks of the graph of alternating walks\<close>

lemma nil_not_vertex: "nil \<notin> L \<union> R"
  using bfs.input_props_vertices(4) bfs.mate.nil
  by blast

lemma dblton_G: "dblton_graph G"
  using finite_parts_bipartite_graph_invar[OF bfs.finite_left phase_axiom_props(2)
          bfs.input_props_graph(1)]
  by simp

lemma free_iff: "bfs.free_vertex v \<longleftrightarrow> v \<notin> Vs (mate_matching M)"
  using bfs.mate.Vs_iff[OF bfs.input_props(3) dblton_G]
  by (auto simp: bfs.free_vertex_def)

lemma matched_iff: "{u, v} \<in> mate_matching M \<longleftrightarrow> mate_get M u = v \<and> v \<noteq> nil"
  by (rule bfs.mate.get_partner[OF bfs.input_props(3)])

lemma edge_endpoint: "{u, v} \<in> G \<Longrightarrow> u \<in> L \<union> R"
  using bipartite_vs_subset[OF bfs.input_props_graph(1)]
  by (auto simp: Vs_def)

lemma edge_sides: "{u, v} \<in> G \<Longrightarrow> (u \<in> L \<and> v \<in> R) \<or> (u \<in> R \<and> v \<in> L)"
  using bipartite_edgeD[of u v G L R] edge_endpoint[of u v] bfs.input_props_graph(1)
  by blast

lemma path_Cons_edge: "path G (x # y # zs) \<Longrightarrow> {x, y} \<in> G \<and> path G (y # zs)"
  by (auto elim: path.cases)

lemma path_sides:
  "\<lbrakk>path G xs; xs \<noteq> []\<rbrakk> \<Longrightarrow> (last xs \<in> L \<longleftrightarrow> (hd xs \<in> L \<longleftrightarrow> even (length xs - 1)))"
proof(induction xs rule: list_induct012)
  case (cons x y zs)
  have xy: "{x, y} \<in> G" "path G (y # zs)"
    using path_Cons_edge[OF cons.prems(1)]
    by simp_all
  hence "x \<in> L \<longleftrightarrow> y \<notin> L"
    using edge_sides[of x y] bfs.left_right_disjoint
    by blast
  moreover have "last (y # zs) \<in> L \<longleftrightarrow> (y \<in> L \<longleftrightarrow> even (length zs))"
    using cons.IH(2)[OF xy(2)]
    by simp
  ultimately show ?case
    by (cases "y \<in> L") auto
qed simp_all

lemma right_not_nil: "v \<in> R \<Longrightarrow> v \<noteq> nil"
  using bfs.nil_not_right
  by blast

lemma left_not_nil: "v \<in> L \<Longrightarrow> v \<noteq> nil"
  using nil_not_vertex
  by blast

lemma alt_graph_left:
  "\<lbrakk>{x, y} \<in> G; x \<in> L; {x, y} \<notin> mate_matching M\<rbrakk> \<Longrightarrow> (x, y) \<in> bfs.alt_graph"
  using edge_sides[of x y] bfs.nbs_G[of x y] matched_iff[of x y]
  by (auto simp: bfs.alt_graph_iff dest: right_not_nil)

lemma alt_graph_right:
  "\<lbrakk>x \<in> R; {x, y} \<in> mate_matching M\<rbrakk> \<Longrightarrow> (x, y) \<in> bfs.alt_graph"
  using matched_iff[of x y]
  by (auto simp: bfs.alt_graph_iff bfs.free_vertex_def)

text \<open>Along an alternating path that starts on the left with an unmatched edge, the unmatched
  edges lead from left to right and the matched edges from right to left, so it is a walk of the
  graph of alternating walks.\<close>

lemma alternating_path_alt_walk:
  "\<lbrakk>path G xs;
    (hd xs \<in> L \<and> alt_list (\<lambda>e. e \<notin> mate_matching M) (\<lambda>e. e \<in> mate_matching M) (edges_of_path xs)) \<or>
    (hd xs \<in> R \<and> alt_list (\<lambda>e. e \<in> mate_matching M) (\<lambda>e. e \<notin> mate_matching M) (edges_of_path xs))\<rbrakk>
   \<Longrightarrow> successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs"
proof(induction xs rule: list_induct012)
  case (cons x y zs)
  note xy = path_Cons_edge[OF cons.prems(1)]
  show ?case
  proof(cases "x \<in> L")
    case True
    hence yR: "y \<in> R"
      using xy edge_sides[of x y] bfs.left_right_disjoint
      by blast
    have "x \<notin> R"
      using True bfs.left_right_disjoint
      by blast
    hence "alt_list (\<lambda>e. e \<notin> mate_matching M) (\<lambda>e. e \<in> mate_matching M)
             (edges_of_path (x # y # zs))"
      using cons.prems(2)
      unfolding list.sel(1)
      by blast
    hence "{x, y} \<notin> mate_matching M"
      "alt_list (\<lambda>e. e \<in> mate_matching M) (\<lambda>e. e \<notin> mate_matching M) (edges_of_path (y # zs))"
      by (simp_all add: alt_list_step)
    thus ?thesis
      using xy yR True alt_graph_left[of x y] cons.IH(2)
      by simp
  next
    case False
    hence xR: "x \<in> R" "y \<in> L"
      using xy edge_sides[of x y]
      by blast+
    have "alt_list (\<lambda>e. e \<in> mate_matching M) (\<lambda>e. e \<notin> mate_matching M)
            (edges_of_path (x # y # zs))"
      using cons.prems(2) False
      unfolding list.sel(1)
      by blast
    hence "{x, y} \<in> mate_matching M"
      "alt_list (\<lambda>e. e \<notin> mate_matching M) (\<lambda>e. e \<in> mate_matching M) (edges_of_path (y # zs))"
      by (simp_all add: alt_list_step)
    thus ?thesis
      using xy xR alt_graph_right[of x y] cons.IH(2)
      by simp
  qed
qed simp_all

lemma augmenting_path_ne: "graph_augmenting_path G (mate_matching M) q \<Longrightarrow> q \<noteq> []"
  by (auto simp: matching_augmenting_path_def)

lemma augmenting_path_edges_ne: "graph_augmenting_path G (mate_matching M) q \<Longrightarrow> edges_of_path q \<noteq> []"
  using edges_of_path_length[of q]
  by (auto simp: matching_augmenting_path_def)

lemma augmenting_path_odd: "graph_augmenting_path G (mate_matching M) q \<Longrightarrow> odd (length q - 1)"
  using alternating_list_even_last[of "\<lambda>e. e \<notin> mate_matching M" "\<lambda>e. e \<in> mate_matching M"
          "edges_of_path q"]
    matching_augmenting_path_last_edge_nin[of "mate_matching M" q] edges_of_path_length[of q]
    augmenting_path_edges_ne[of q]
  by (auto simp: matching_augmenting_path_def)

lemma path_ends_LR: "\<lbrakk>path G q; q \<noteq> []\<rbrakk> \<Longrightarrow> hd q \<in> L \<union> R \<and> last q \<in> L \<union> R"
  using bipartite_vs_subset[OF bfs.input_props_graph(1)] mem_path_Vs[of G q "hd q"]
    mem_path_Vs[of G q "last q"]
  by auto

lemma augmenting_path_sides:
  "graph_augmenting_path G (mate_matching M) q \<Longrightarrow> hd q \<in> L \<union> R \<and> last q \<in> L \<union> R \<and> (last q \<in> L \<longleftrightarrow> hd q \<notin> L)"
  using augmenting_path_ne[of q] augmenting_path_odd[of q] path_ends_LR[of q] path_sides[of q]
  by auto

text \<open>An augmenting path can be oriented from its left end to its right end.\<close>

lemma augmenting_path_orient:
  "graph_augmenting_path G (mate_matching M) q \<Longrightarrow>
   \<exists>q'. graph_augmenting_path G (mate_matching M) q' \<and> hd q' \<in> L \<and> last q' \<in> R \<and>
        set q' = set q \<and> length q' = length q"
  using augmenting_path_sides[of q] augmenting_path_ne[of q]
    graph_augmenting_path_rev_iff[where G = G and M = "mate_matching M" and p = q]
  by (cases "hd q \<in> L") (auto simp: hd_rev last_rev intro: exI[of _ q] exI[of _ "rev q"])

lemma oriented_augmenting_path_alt_walk:
  "\<lbrakk>graph_augmenting_path G (mate_matching M) q; hd q \<in> L; last q \<in> R\<rbrakk> \<Longrightarrow>
   successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) q \<and> q \<noteq> [] \<and> hd q \<in> bfs.bfs_sources \<and>
   last q \<in> R \<and> bfs.free_vertex (last q)"
  using alternating_path_alt_walk[of q] augmenting_path_ne[of q] free_iff[of "hd q"] free_iff[of "last q"]
  by (auto simp: matching_augmenting_path_def bfs.bfs_sources_def)

text \<open>An augmenting path, oriented from its left end, is a walk of the graph of alternating walks
  from a free left vertex to a free right vertex.\<close>

lemma augmenting_path_alt_walk_ex:
  assumes "graph_augmenting_path G (mate_matching M) q"
  shows "\<exists>q'. successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) q' \<and> q' \<noteq> [] \<and> hd q' \<in> bfs.bfs_sources \<and>
        last q' \<in> R \<and> bfs.free_vertex (last q') \<and> set q' = set q \<and> length q' = length q"
proof-
  obtain q' where "graph_augmenting_path G (mate_matching M) q'" "hd q' \<in> L" "last q' \<in> R"
    "set q' = set q" "length q' = length q"
    using augmenting_path_orient[OF assms]
    by blast
  thus ?thesis
    using oriented_augmenting_path_alt_walk[of q']
    by (intro exI[of _ q']) auto
qed

text \<open>If there is an augmenting path, the breadth-first search finds a level.\<close>

lemma augmenting_path_level:
  assumes "graph_augmenting_path G (mate_matching M) q"
  shows "free_level phase_bfs_state \<noteq> None"
proof
  assume none: "free_level phase_bfs_state = None"
  obtain q' where q': "successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) q'" "q' \<noteq> []"
    "hd q' \<in> bfs.bfs_sources" "last q' \<in> R" "bfs.free_vertex (last q')"
    using augmenting_path_alt_walk_ex[OF assms]
    by blast
  thus False
    using alt_walk_from_source[OF q'(1,2,3)] phase_bfs_none[OF none]
    by simp
qed

subsubsection \<open>The layered graph and the alternating distances\<close>

lemma layered_edge_vertices: "(u, v) \<in> dfs.layered_graph \<Longrightarrow> u \<in> L \<union> R \<and> v \<in> L \<union> R"
  using dfs.layered_graph_vertices
  by (auto simp: dVs_def)

lemma alt_edge_vertices: "(u, v) \<in> bfs.alt_graph \<Longrightarrow> u \<in> L \<union> R \<and> v \<in> L \<union> R"
  using bfs.alt_graph_vertices
  by (auto simp: dVs_def)

lemma alt_dist_no_back:
  "\<lbrakk>bfs.alt_dist v = bfs.alt_dist u + 1; bfs.alt_dist u \<noteq> \<infinity>; bfs.alt_dist v + 1 = bfs.alt_dist u\<rbrakk> \<Longrightarrow> False"
  by (cases "bfs.alt_dist u") auto

lemma vertex_not_nil: "v \<in> L \<union> R \<Longrightarrow> v \<noteq> nil"
  using nil_not_vertex
  by blast

lemma mate_not_free: "\<lbrakk>v \<in> L \<union> R; v = mate_get M u\<rbrakk> \<Longrightarrow> \<not> bfs.free_vertex u"
  using vertex_not_nil[of v]
  by (auto simp: bfs.free_vertex_def)

lemma left_edge_not_mate:
  assumes "u \<in> L" "v \<in> L \<union> R" "v = mate_get M u" "bfs.alt_dist u \<noteq> \<infinity>"
    "bfs.alt_dist v = bfs.alt_dist u + 1"
  shows False
proof-
  have "u \<notin> bfs.bfs_sources"
    using mate_not_free[OF assms(2,3)]
    by (simp add: bfs.bfs_sources_def)
  hence "bfs.alt_dist v + 1 = bfs.alt_dist u"
    using bfs.alt_dist_left_parent(2)[of u] assms(1,3,4)
    by simp
  thus False
    using alt_dist_no_back assms(4,5)
    by blast
qed

lemma layered_edge_lookup:
  "(u, v) \<in> dfs.layered_graph \<Longrightarrow>
   dist_lookup phase_dists u \<noteq> \<infinity> \<and> dist_lookup phase_dists v = dist_lookup phase_dists u + 1"
  by (auto simp: dfs.layered_graph_iff)

lemma enat_plus_one_ne_inf: "(x::enat) \<noteq> \<infinity> \<Longrightarrow> x + 1 \<noteq> \<infinity>"
  by (cases x) auto

text \<open>When the breadth-first search stops at the level @{term k}, the layered graph consists of
  the edges of the graph of alternating walks along which the alternating distance grows by one,
  up to @{term k}.\<close>

context
  fixes k
  assumes level: "free_level phase_bfs_state = Some k"
begin

lemma lookup_alt_dist:
  "\<lbrakk>v \<in> L \<union> R; dist_lookup phase_dists v \<noteq> \<infinity>\<rbrakk> \<Longrightarrow>
     dist_lookup phase_dists v = bfs.alt_dist v \<and> bfs.alt_dist v \<le> enat k"
  using phase_bfs_some(1)[OF level]
  by (auto simp: bfs.dists_exact_def split: if_splits)

lemma alt_dist_lookup:
  "\<lbrakk>v \<in> L \<union> R; bfs.alt_dist v \<le> enat k\<rbrakk> \<Longrightarrow> dist_lookup phase_dists v = bfs.alt_dist v"
  using phase_bfs_some(1)[OF level]
  by (auto simp: bfs.dists_exact_def)

lemma layered_edge_dist:
  "(u, v) \<in> dfs.layered_graph \<Longrightarrow>
   bfs.alt_dist u \<noteq> \<infinity> \<and> bfs.alt_dist v = bfs.alt_dist u + 1 \<and> bfs.alt_dist v \<le> enat k"
  using layered_edge_vertices[of u v] layered_edge_lookup[of u v] enat_plus_one_ne_inf
    lookup_alt_dist[of u] lookup_alt_dist[of v]
  by auto

lemma layered_left_alt: "\<lbrakk>(u, v) \<in> dfs.layered_graph; u \<in> L\<rbrakk> \<Longrightarrow> (u, v) \<in> bfs.alt_graph"
  using layered_edge_dist[of u v] layered_edge_vertices[of u v] bfs.nbs_G[of u v]
    left_edge_not_mate[of u v] layered_edge_G[of u v]
  by (auto simp: bfs.alt_graph_iff)

lemma layered_right_alt: "\<lbrakk>(u, v) \<in> dfs.layered_graph; u \<in> R\<rbrakk> \<Longrightarrow> (u, v) \<in> bfs.alt_graph"
  by (auto simp: bfs.alt_graph_iff dfs.layered_graph_iff free_vertex_eq)

lemma layered_edge_alt_graph: "(u, v) \<in> dfs.layered_graph \<Longrightarrow> (u, v) \<in> bfs.alt_graph"
  using layered_edge_vertices[of u v] layered_left_alt layered_right_alt
  by blast

lemma layered_edge_alt:
  "(u, v) \<in> dfs.layered_graph \<Longrightarrow>
   (u, v) \<in> bfs.alt_graph \<and> bfs.alt_dist v = bfs.alt_dist u + 1 \<and> bfs.alt_dist v \<le> enat k"
  using layered_edge_alt_graph[of u v] layered_edge_dist[of u v]
  by blast

lemma alt_edge_layered:
  "\<lbrakk>(u, v) \<in> bfs.alt_graph; bfs.alt_dist v = bfs.alt_dist u + 1; bfs.alt_dist v \<le> enat k\<rbrakk> \<Longrightarrow>
     (u, v) \<in> dfs.layered_graph"
  using alt_edge_vertices[of u v] alt_dist_le_succ[of v u] alt_dist_lookup[of u] alt_dist_lookup[of v]
    bfs.nbs_G[of u v] enat_le_not_infinity order_trans[of "bfs.alt_dist u" "bfs.alt_dist v" "enat k"]
  by (auto simp: bfs.alt_graph_iff dfs.layered_graph_iff free_vertex_eq)

lemma successively_layered_alt:
  "successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) xs \<Longrightarrow>
     successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph \<and> bfs.alt_dist v = bfs.alt_dist u + 1) xs"
  by (induction xs rule: list_induct012) (auto dest: layered_edge_alt)

lemma plus_one_walk_le_k:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph \<and> bfs.alt_dist v = bfs.alt_dist u + 1) xs; x \<in> set xs;
    bfs.alt_dist (last xs) \<le> enat k\<rbrakk> \<Longrightarrow> bfs.alt_dist x \<le> enat k"
  using successively_weaken[of "\<lambda>u v. (u, v) \<in> bfs.alt_graph" "\<lambda>u v. bfs.alt_dist v = bfs.alt_dist u + 1" xs]
    plus_one_walk_le_last[of xs x]
  by (auto dest: order_trans)

lemma plus_one_walk_layered:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph \<and> bfs.alt_dist v = bfs.alt_dist u + 1) xs;
    bfs.alt_dist (last xs) \<le> enat k\<rbrakk> \<Longrightarrow>
     successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) xs"
proof(induction xs rule: list_induct012)
  case (cons x y zs)
  thus ?case
    using cons.IH(2) plus_one_walk_le_k[of "y # zs" y] alt_edge_layered[of x y]
    by auto
qed simp_all

text \<open>The targets that the layered graph reaches are the free right vertices at level
  @{term k}.\<close>

lemma alt_dist_zero_right: "\<lbrakk>r \<in> R; bfs.alt_dist r = enat 0\<rbrakk> \<Longrightarrow> False"
  using bfs.alt_dist_zero[of r] bfs.bfs_sources_left
  by (auto simp: zero_enat_def)

lemma level_positive: "0 < k"
  using phase_bfs_some(2)[OF level]
  by (cases k) (auto dest: alt_dist_zero_right)

lemma free_right_level:
  "\<lbrakk>bfs.free_vertex v; v \<in> R; bfs.alt_dist v \<le> enat k\<rbrakk> \<Longrightarrow> bfs.alt_dist v = enat k"
  using phase_bfs_some(3)[OF level]
  by (auto intro: order.antisym)

lemma target_free_right:
  assumes "bfs.free_vertex v" "v \<in> R" "bfs.alt_dist v \<le> enat k"
  shows "dfs.target v" "bfs.alt_dist v = enat k"
  using assms free_right_level[of v] alt_dist_lookup[of v] level_positive
  by (auto simp: lay.target_of_def free_vertex_eq zero_enat_def)

lemma target_at_level:
  "\<lbrakk>v \<in> R; bfs.free_vertex v; bfs.alt_dist v = enat k\<rbrakk> \<Longrightarrow> dfs.target v"
  using target_free_right(1)[of v]
  by simp

text \<open>Every augmenting path has at least @{term "k + 1"} vertices.\<close>

lemma level_le_alt_dist: "\<lbrakk>r \<in> R; bfs.free_vertex r\<rbrakk> \<Longrightarrow> enat k \<le> bfs.alt_dist r"
  using phase_bfs_some(3)[OF level]
  by blast

lemma nat_le_length_minus: "\<lbrakk>n \<le> length xs - 1; xs \<noteq> []\<rbrakk> \<Longrightarrow> n + 1 \<le> length xs"
  by (cases xs) simp_all

lemma alt_walk_level_le:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs; xs \<noteq> []; hd xs \<in> bfs.bfs_sources; last xs \<in> R;
    bfs.free_vertex (last xs)\<rbrakk> \<Longrightarrow> k \<le> length xs - 1"
  using alt_walk_from_source[of xs] level_le_alt_dist[of "last xs"]
    enat_le_trans[of k "bfs.alt_dist (last xs)" "length xs - 1"]
  by simp

lemma alt_walk_level_length:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs; xs \<noteq> []; hd xs \<in> bfs.bfs_sources; last xs \<in> R;
    bfs.free_vertex (last xs)\<rbrakk> \<Longrightarrow> k + 1 \<le> length xs"
  using alt_walk_level_le[of xs] nat_le_length_minus[of k xs]
  by blast

lemma augmenting_path_length:
  "graph_augmenting_path G (mate_matching M) q \<Longrightarrow> k + 1 \<le> length q"
  using augmenting_path_alt_walk_ex[of q]
  by (auto dest: alt_walk_level_length)

text \<open>A path of the searches is an augmenting path with @{term "k + 1"} vertices.\<close>

lemma layered_walk_dist:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p; p \<noteq> []; hd p \<in> bfs.bfs_sources\<rbrakk> \<Longrightarrow>
   bfs.alt_dist (last p) = enat (length p - 1)"
  using plus_one_walk_last[of p 0] successively_layered_alt[of p] bfs.alt_dist_sources[of "hd p"]
    successively_weaken[of "\<lambda>u v. (u, v) \<in> bfs.alt_graph" "\<lambda>u v. bfs.alt_dist v = bfs.alt_dist u + 1" p]
  by (simp add: zero_enat_def)

lemma target_in_R:
  "\<lbrakk>v \<in> L \<union> R; bfs.free_vertex v; dist_lookup phase_dists v \<noteq> 0\<rbrakk> \<Longrightarrow> v \<in> R"
  using alt_dist_lookup[of v] bfs.alt_dist_sources[of v]
  by (auto simp: bfs.bfs_sources_def)

lemma layered_path_length2:
  "\<lbrakk>p \<noteq> []; hd p \<in> bfs.bfs_sources; dfs.target (last p)\<rbrakk> \<Longrightarrow> 2 \<le> length p"
  using alt_dist_lookup[of "hd p"] bfs.alt_dist_sources[of "hd p"]
  by (cases p) (auto simp: bfs.bfs_sources_def lay.target_of_def zero_enat_def Suc_le_eq split: if_splits)

lemma list_snoc2: "2 \<le> length p \<Longrightarrow> \<exists>p' v. p = p' @ [v] \<and> p' \<noteq> []"
  by (cases p rule: rev_cases) auto

lemma successively_snoc_edge: "\<lbrakk>successively P (p' @ [v]); p' \<noteq> []\<rbrakk> \<Longrightarrow> P (last p') v"
  by (simp add: successively_append_iff)

lemma layered_snoc:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) (p' @ [v]); p' \<noteq> []\<rbrakk> \<Longrightarrow>
   v \<in> L \<union> R \<and> bfs.alt_dist v \<le> enat k"
  using successively_snoc_edge[of "\<lambda>u v. (u, v) \<in> dfs.layered_graph" p' v]
    layered_edge_vertices[of "last p'" v] layered_edge_dist[of "last p'" v]
  by blast

lemma layered_path_last:
  assumes "successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p" "2 \<le> length p"
  shows "last p \<in> L \<union> R \<and> bfs.alt_dist (last p) \<le> enat k"
proof-
  obtain p' v where p: "p = p' @ [v]" "p' \<noteq> []"
    using list_snoc2[OF assms(2)]
    by blast
  thus ?thesis
    using layered_snoc[of p' v] assms(1)
    by simp
qed

lemma target_props: "dfs.target v \<Longrightarrow> bfs.free_vertex v \<and> dist_lookup phase_dists v \<noteq> 0"
  by (simp add: lay.target_of_def free_vertex_eq)

lemma layered_path_last_R:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p; p \<noteq> []; hd p \<in> bfs.bfs_sources;
    dfs.target (last p)\<rbrakk> \<Longrightarrow> last p \<in> R"
  using layered_path_last[of p] layered_path_length2[of p] target_in_R[of "last p"]
    target_props[of "last p"]
  by blast

lemma layered_path_dist_k:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p; p \<noteq> []; hd p \<in> bfs.bfs_sources;
    dfs.target (last p)\<rbrakk> \<Longrightarrow> bfs.alt_dist (last p) = enat k"
  using target_free_right(2)[of "last p"] target_props[of "last p"] layered_path_last[of p]
    layered_path_last_R[of p] layered_path_length2[of p]
  by blast

lemma layered_path_length:
  assumes "successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p" "p \<noteq> []" "hd p \<in> bfs.bfs_sources"
    "dfs.target (last p)"
  shows "length p = k + 1"
proof-
  have "length p - 1 = k"
    using layered_walk_dist[of p] layered_path_dist_k[of p] assms
    by simp
  moreover have "2 \<le> length p"
    using layered_path_length2[of p] assms
    by blast
  ultimately show ?thesis
    by arith
qed

lemma layered_walk_hd:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p; 2 \<le> length p\<rbrakk> \<Longrightarrow> hd p \<in> Vs G"
  by (cases p; cases "tl p") (auto simp: Vs_def dest: layered_edge_G)

lemma layered_walk_path:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p; 2 \<le> length p\<rbrakk> \<Longrightarrow> path G p"
  using successively_layered_G[of p] layered_walk_hd[of p]
  by (intro successively_path) auto

lemma layered_edge_left:
  "\<lbrakk>(x, y) \<in> dfs.layered_graph; x \<in> L\<rbrakk> \<Longrightarrow> {x, y} \<notin> mate_matching M \<and> y \<in> R"
  using layered_edge_alt_graph[of x y] layered_edge_G[of x y] edge_sides[of x y] matched_iff[of x y]
    bfs.alt_graph_from_left[of x y]
  by auto

lemma layered_edge_right:
  "\<lbrakk>(x, y) \<in> dfs.layered_graph; x \<in> R\<rbrakk> \<Longrightarrow> {x, y} \<in> mate_matching M \<and> y \<in> L"
  using layered_edge_G[of x y] edge_sides[of x y] matched_iff[of x y]
  by (auto simp: dfs.layered_graph_iff free_vertex_eq lay.free_vertex_def dest: left_not_nil)

lemma layered_walk_alt_list:
  "successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) xs \<Longrightarrow>
   (hd xs \<in> L \<longrightarrow> alt_list (\<lambda>e. e \<notin> mate_matching M) (\<lambda>e. e \<in> mate_matching M) (edges_of_path xs)) \<and>
   (hd xs \<in> R \<longrightarrow> alt_list (\<lambda>e. e \<in> mate_matching M) (\<lambda>e. e \<notin> mate_matching M) (edges_of_path xs))"
proof(induction xs rule: list_induct012)
  case (cons x y zs)
  have e: "(x, y) \<in> dfs.layered_graph" "successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) (y # zs)"
    using cons.prems
    by simp_all
  show ?case
  proof(cases "x \<in> L")
    case True
    hence "{x, y} \<notin> mate_matching M" "y \<in> R"
      using layered_edge_left[OF e(1)]
      by blast+
    thus ?thesis
      using True cons.IH(2)[OF e(2)] bfs.left_right_disjoint
      unfolding list.sel(1) edges_of_path.simps(3) alt_list_step
      by blast
  next
    case False
    hence xR: "x \<in> R"
      using layered_edge_vertices[OF e(1)]
      by blast
    hence "{x, y} \<in> mate_matching M" "y \<in> L"
      using layered_edge_right[OF e(1)]
      by blast+
    thus ?thesis
      using False xR cons.IH(2)[OF e(2)] bfs.left_right_disjoint
      unfolding list.sel(1) edges_of_path.simps(3) alt_list_step
      by blast
  qed
qed (simp_all add: alt_list_empty)

lemma layered_path_augmenting:
  assumes "p \<noteq> []" "hd p \<in> bfs.bfs_sources" "dfs.target (last p)" "distinct p"
    "successively (\<lambda>u v. (u, v) \<in> dfs.layered_graph) p"
  shows "graph_augmenting_path G (mate_matching M) p" "length p = k + 1"
  using assms layered_path_length2[of p] layered_walk_alt_list[of p] layered_walk_path[of p]
    layered_path_length[of p] free_iff[of "hd p"] free_iff[of "last p"]
  by (auto simp: matching_augmenting_path_def bfs.bfs_sources_def lay.target_of_def free_vertex_eq)

text \<open>An augmenting path with @{term "k + 1"} vertices, oriented from its left end, is a walk of
  the layered graph from a free left vertex to a target.\<close>

lemma alt_walk_k_tight:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs; xs \<noteq> []; hd xs \<in> bfs.bfs_sources; last xs \<in> R;
    bfs.free_vertex (last xs); length xs = k + 1\<rbrakk> \<Longrightarrow>
   successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph \<and> bfs.alt_dist v = bfs.alt_dist u + 1) xs \<and>
   bfs.alt_dist (last xs) \<le> enat k"
  using alt_walk_tight[of xs 0] alt_walk_bound[of xs 0] level_le_alt_dist[of "last xs"]
    bfs.alt_dist_sources[of "hd xs"]
  by (auto simp: zero_enat_def)

lemma layered_walk_target:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph) xs; xs \<noteq> []; hd xs \<in> bfs.bfs_sources; last xs \<in> R;
    bfs.free_vertex (last xs); length xs = k + 1\<rbrakk> \<Longrightarrow>
   Vwalk.vwalk_bet dfs.layered_graph (hd xs) xs (last xs) \<and> dfs.target (last xs)"
  using alt_walk_k_tight[of xs] plus_one_walk_layered[of xs] level_positive
    successively_vwalk_bet[of dfs.layered_graph xs] target_free_right(1)[of "last xs"]
  by auto

lemma shortest_augmenting_path_layered:
  "\<lbrakk>graph_augmenting_path G (mate_matching M) q; length q = k + 1\<rbrakk> \<Longrightarrow>
   \<exists>q'. Vwalk.vwalk_bet dfs.layered_graph (hd q') q' (last q') \<and> hd q' \<in> bfs.bfs_sources \<and>
        dfs.target (last q') \<and> set q' = set q"
  using augmenting_path_alt_walk_ex[of q]
  by (auto dest: layered_walk_target)

text \<open>The searches find at least one path.\<close>

lemma layered_walk_of_level:
  "\<lbrakk>xs \<noteq> []; hd xs \<in> bfs.bfs_sources; last xs = r; length xs = Suc k;
    successively (\<lambda>u v. (u, v) \<in> bfs.alt_graph \<and> bfs.alt_dist v = bfs.alt_dist u + 1) xs;
    bfs.alt_dist r = enat k\<rbrakk> \<Longrightarrow> Vwalk.vwalk_bet dfs.layered_graph (hd xs) xs r"
  using plus_one_walk_layered[of xs] successively_vwalk_bet[of dfs.layered_graph xs] level_positive
  by auto

lemma layered_walk_to_level:
  "bfs.alt_dist r = enat k \<Longrightarrow>
   \<exists>xs. hd xs \<in> bfs.bfs_sources \<and> Vwalk.vwalk_bet dfs.layered_graph (hd xs) xs r"
  using alt_dist_walk[of r k] layered_walk_of_level
  by blast

lemma phase_search_nonempty:
  assumes "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths)"
  shows "paths \<noteq> []"
proof-
  obtain r where r: "r \<in> R" "bfs.free_vertex r" "bfs.alt_dist r = enat k"
    using phase_bfs_some(2)[OF level]
    by blast
  then obtain xs where xs: "hd xs \<in> bfs.bfs_sources"
    "Vwalk.vwalk_bet dfs.layered_graph (hd xs) xs r"
    using layered_walk_to_level
    by blast
  thus ?thesis
    using phase_search_maximal[OF assms xs(1,2)] target_at_level[OF r]
    by auto
qed

end

subsubsection \<open>Correctness of the phase\<close>

lemma phase_run_paths:
  assumes "p \<in> set Hopcroft_Karp_Phase_run"
  obtains k seen cursors paths where "free_level phase_bfs_state = Some k"
    "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths)" "p \<in> set paths"
    "Hopcroft_Karp_Phase_run = paths"
  using assms
  by (cases "free_level phase_bfs_state"; cases "phase_search dfs.Hopcroft_Karp_DFS_run")
     (auto simp: Hopcroft_Karp_Phase_run_def)

lemma phase_run_length:
  assumes "p \<in> set Hopcroft_Karp_Phase_run"
  shows "\<exists>k. free_level phase_bfs_state = Some k \<and> length p = k + 1"
proof-
  obtain k seen cursors paths where k: "free_level phase_bfs_state = Some k"
    and search: "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths)"
    and p: "p \<in> set paths" and "Hopcroft_Karp_Phase_run = paths"
    by (rule phase_run_paths[OF assms])
  thus ?thesis
    using layered_path_augmenting(2)[OF k phase_search_paths[OF search p]]
    by blast
qed

text \<open>The paths of the phase are augmenting paths.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_augmenting:
  "p \<in> set Hopcroft_Karp_Phase_run \<Longrightarrow> graph_augmenting_path G (mate_matching M) p"
  by (erule phase_run_paths)
     (rule layered_path_augmenting(1), assumption, (rule phase_search_paths, assumption+)+)

text \<open>They are pairwise vertex-disjoint.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_disjoint:
  "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) Hopcroft_Karp_Phase_run"
  using phase_search_disjoint
  by (cases "free_level phase_bfs_state"; cases "phase_search dfs.Hopcroft_Karp_DFS_run")
     (auto simp: Hopcroft_Karp_Phase_run_def)

text \<open>They are shortest augmenting paths.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_shortest:
  "\<lbrakk>p \<in> set Hopcroft_Karp_Phase_run; graph_augmenting_path G (mate_matching M) q\<rbrakk> \<Longrightarrow>
   length p \<le> length q"
  using phase_run_length[of p]
  by (auto dest: augmenting_path_length)

text \<open>If there is an augmenting path, the phase returns a path.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_nonempty:
  "graph_augmenting_path G (mate_matching M) q \<Longrightarrow> Hopcroft_Karp_Phase_run \<noteq> []"
  using augmenting_path_level[of q] phase_search_nonempty
  by (cases "free_level phase_bfs_state"; cases "phase_search dfs.Hopcroft_Karp_DFS_run")
     (auto simp: Hopcroft_Karp_Phase_run_def)

text \<open>Every shortest augmenting path shares a vertex with a path of the phase.\<close>

lemma phase_run_search:
  "graph_augmenting_path G (mate_matching M) q \<Longrightarrow>
   \<exists>k seen cursors paths. free_level phase_bfs_state = Some k \<and>
     phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths) \<and> Hopcroft_Karp_Phase_run = paths"
  using augmenting_path_level[of q]
  by (cases "free_level phase_bfs_state"; cases "phase_search dfs.Hopcroft_Karp_DFS_run")
     (auto simp: Hopcroft_Karp_Phase_run_def)

lemma phase_shortest_length:
  assumes "free_level phase_bfs_state = Some k"
    "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths)"
    "graph_augmenting_path G (mate_matching M) q"
    "\<And>q'. graph_augmenting_path G (mate_matching M) q' \<Longrightarrow> length q \<le> length q'"
  shows "length q = k + 1"
proof-
  obtain p where p: "p \<in> set paths"
    using phase_search_nonempty[OF assms(1,2)]
    by (cases paths) auto
  hence "length p = k + 1" "graph_augmenting_path G (mate_matching M) p"
    using layered_path_augmenting[OF assms(1) phase_search_paths[OF assms(2) p]]
    by auto
  thus ?thesis
    using assms(4)[of p] augmenting_path_length[OF assms(1,3)]
    by simp
qed

lemma phase_maximal_level:
  "\<lbrakk>free_level phase_bfs_state = Some k; phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths);
    graph_augmenting_path G (mate_matching M) q; length q = k + 1\<rbrakk> \<Longrightarrow>
   \<exists>p\<in>set paths. set p \<inter> set q \<noteq> {}"
  using shortest_augmenting_path_layered[of k q] phase_search_maximal[of seen cursors paths]
  by blast

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_maximal:
  assumes "graph_augmenting_path G (mate_matching M) q"
    "\<And>q'. graph_augmenting_path G (mate_matching M) q' \<Longrightarrow> length q \<le> length q'"
  shows "\<exists>p\<in>set Hopcroft_Karp_Phase_run. set p \<inter> set q \<noteq> {}"
proof-
  obtain k seen cursors paths where k: "free_level phase_bfs_state = Some k"
    and search: "phase_search dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths)"
    and run: "Hopcroft_Karp_Phase_run = paths"
    using phase_run_search[OF assms(1)]
    by blast
  show ?thesis
    using phase_maximal_level[OF k search assms(1) phase_shortest_length[OF k search assms]] run
    by simp
qed

end

declare eSuc_enat[symmetric, simp]

end
