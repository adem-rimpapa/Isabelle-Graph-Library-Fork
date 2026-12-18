theory Hopcroft_Karp_DFS
  imports Graph_Algorithms_Dev.DFS_Iterator_Skeleton "HOL-Library.Extended_Nat"
    Basic_Matching.Matching_Specs Undirected_Set_Graphs.Bipartite AI_Provenance.Provenance
begin

provenance ai

section \<open>The Depth-First Search of a Phase of the Hopcroft-Karp Algorithm\<close>

text \<open>The search looks for an augmenting path in the layered graph that the breadth-first search
  of the phase determines. It is an instance of the depth-first search skeleton
  @{locale DFS_Iter_Skel}.

  The layered graph has the edges that raise the distance from the free left vertices by one:
  the unmatched edges from a left vertex @{term l} to a right vertex @{term r}, and the matched
  edges from a right vertex @{term r} to its mate. The search runs over all vertices: a left
  vertex has its neighbours in the layered graph as successors, a right vertex at most its mate.
  Which edges are followed is decided by the neighbourhood iterators alone: they iterate the
  neighbourhoods of the layered graph, so the distance filter belongs to their implementation.

  The search starts from a root, usually a free left vertex, and stops when a free vertex other
  than a root is on top of the stack. The stack is then a path from the root to a free right
  vertex. A search is resumable: the seen set and the iterators of one search are the input of
  the next one, so that a phase visits every vertex and every edge at most once. The vertices
  that were seen before a search are excluded from it.\<close>

subsection \<open>The layered graph\<close>

text \<open>The layered graph and the targets of a search depend on the matching and on a map of
  distances. They are defined for every map of distances, so that the phase can state what the
  iterators over the layered graph of the distances that it computes iterate. The bipartite graph
  @{term G} with the sides @{term L} and @{term R} is only used in the specification.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Layered =
  mate: Matching_Specs where K = mate_K and nil = nil and matching_invar = mate_invar
    and matching_abstract = mate_matching and get_partner = mate_get
  for mate_K        :: "'v set"
  and nil           :: 'v
  and mate_invar    :: "'v set set \<Rightarrow> 'mate \<Rightarrow> bool"
  and mate_matching :: "'mate \<Rightarrow> 'v set set"
  and mate_get      :: "'mate \<Rightarrow> 'v \<Rightarrow> 'v" +
  fixes G :: "'v set set" and L :: "'v set" and R :: "'v set"
    and dist_lookup :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat"
    and M :: 'mate
begin

abbreviation "mate v \<equiv> mate_get M v"

definition \<^marker>\<open>provenance ai_human\<close> "free_vertex v = (mate v = nil)"

text \<open>The edges that raise the distance by one: the unmatched edges from a left vertex to a right
  vertex, and the matched edges from a right vertex to its mate.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "layered_graph_of dm =
  {(l, r) | l r. l \<in> L \<and> {l, r} \<in> G \<and> dist_lookup dm l \<noteq> \<infinity> \<and>
                 dist_lookup dm r = dist_lookup dm l + 1} \<union>
  {(r, mate r) | r. r \<in> R \<and> \<not> free_vertex r \<and> dist_lookup dm r \<noteq> \<infinity> \<and>
                    dist_lookup dm (mate r) = dist_lookup dm r + 1}"

text \<open>A target is a free vertex that is not at distance \<open>0\<close>. The roots, which are free left
  vertices, are at distance \<open>0\<close>, so the test excludes them without a test of the side.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "target_of dm v = (free_vertex v \<and> dist_lookup dm v \<noteq> 0)"

end

subsection \<open>The locale fixing the data structures\<close>

text \<open>The search accesses the neighbourhoods through iterators (@{locale indexed_set_cursor}), the
  seen vertices through a set over a fixed universe (@{locale fixed_univ_set}), the matching
  through its mate function (@{locale Matching_Specs}) and the distances @{term dists} through
  the lookup function of a map.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS =
  Hopcroft_Karp_Layered mate_K nil mate_invar mate_matching mate_get G L R dist_lookup M +
  nbs: indexed_set_cursor where
      idx_invar = nbs_invar and idx_abstract = nbs_abstract and idx_current = nbs_current and
      idx_has = nbs_has and idx_iterated = nbs_iterated and idx_remaining = nbs_remaining and
      idx_move = nbs_move and K = K +
  seen_set: fixed_univ_set where U = U
      and fixed_univ_set_invar = seen_invar and fixed_univ_set_abstract = seen_abstract
      and fixed_univ_set_empty = seen_empty and fixed_univ_set_insert = seen_insert
      and fixed_univ_set_delete = seen_delete and fixed_univ_set_isin = seen_isin
  for mate_K        :: "'v set"
  and nil           :: 'v
  and mate_invar    :: "'v set set \<Rightarrow> 'mate \<Rightarrow> bool"
  and mate_matching :: "'mate \<Rightarrow> 'v set set"
  and mate_get      :: "'mate \<Rightarrow> 'v \<Rightarrow> 'v"
  and G             :: "'v set set"
  and L             :: "'v set"
  and R             :: "'v set"
  and dist_lookup   :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat"
  and M             :: 'mate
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
  fixes dists :: 'dmap
begin

subsection \<open>The layered graph and the targets of the search\<close>

abbreviation "bfs_dist v \<equiv> dist_lookup dists v"

abbreviation "layered_graph \<equiv> layered_graph_of dists"

abbreviation "target \<equiv> target_of dists"

subsection \<open>The search as an instance of the iterator skeleton\<close>

text \<open>The search stops when a target is on top of the stack. The callbacks do nothing: the result
  is the stack.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "hk_found (dfs_state::('v, 'sset, 'nbs) DFS_Iter_Skel_state) =
   (case it_stack dfs_state of [] \<Rightarrow> False | v # stack_tl \<Rightarrow> target v)"

definition \<^marker>\<open>provenance ai_human\<close> "hk_on_found (dfs_state::('v, 'sset, 'nbs) DFS_Iter_Skel_state) = dfs_state"

definition \<^marker>\<open>provenance ai_human\<close> "hk_on_empty (dfs_state::('v, 'sset, 'nbs) DFS_Iter_Skel_state) = dfs_state"

definition \<^marker>\<open>provenance ai_human\<close> "hk_on_backtrack (v::'v) (dfs_state::('v, 'sset, 'nbs) DFS_Iter_Skel_state) = dfs_state"

sublocale \<^marker>\<open>provenance ai_human\<close> skel: DFS_Iter_Skel
  where nbs_invar = nbs_invar and nbs_abstract = nbs_abstract and nbs_current = nbs_current
    and nbs_has = nbs_has and nbs_iterated = nbs_iterated and nbs_remaining = nbs_remaining
    and nbs_move = nbs_move and K = K
    and seen_invar = seen_invar and seen_abstract = seen_abstract and seen_empty = seen_empty
    and seen_insert = seen_insert and seen_delete = seen_delete and seen_isin = seen_isin
    and U = U and G = layered_graph
    and found = hk_found and on_found = hk_on_found and on_empty = hk_on_empty
    and on_backtrack = hk_on_backtrack
  by unfold_locales

abbreviation Hopcroft_Karp_DFS where "Hopcroft_Karp_DFS \<equiv> skel.DFS_Iter_Skel"
abbreviation Hopcroft_Karp_DFS_dom where "Hopcroft_Karp_DFS_dom \<equiv> skel.DFS_Iter_Skel_dom"
abbreviation Hopcroft_Karp_DFS_impl where "Hopcroft_Karp_DFS_impl \<equiv> skel.DFS_Iter_Skel_impl"

text \<open>A search from the root @{term src}, with the seen set and the iterators of the earlier
  searches. It returns the path that it found, from the root to a target, together with the new
  seen set and the new iterators.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "initial_state src seen cursors =
  \<lparr>it_stack = [src], it_seen = seen_insert src seen, it_cursors = cursors\<rparr>"

definition \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_DFS_run src seen cursors =
  (let dfs_state = Hopcroft_Karp_DFS (initial_state src seen cursors)
   in (if it_stack dfs_state = [] then None else Some (rev (it_stack dfs_state)),
       it_seen dfs_state, it_cursors dfs_state))"

definition \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_DFS_run_impl src seen cursors =
  (let dfs_state = Hopcroft_Karp_DFS_impl (initial_state src seen cursors)
   in (if it_stack dfs_state = [] then None else Some (rev (it_stack dfs_state)),
       it_seen dfs_state, it_cursors dfs_state))"

subsection \<open>Input conditions and the condition for resuming\<close>

text \<open>The graph is bipartite and finite, @{term M} represents a matching of it, and all vertices
  are in the universe of the seen set and in the index set of the iterators.\<close>

definition "Hopcroft_Karp_DFS_axiom =
  (bipartite G L R \<and> finite L \<and> finite R \<and> mate_invar G M \<and> L \<union> R \<subseteq> U \<and> L \<union> R \<subseteq> K)"

text \<open>The seen set and the iterators between two searches: the iterators iterate the
  neighbourhoods of the layered graph, and every neighbour that they have passed is seen.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "invar_search seen cursors =
  (seen_invar seen \<and> nbs_invar cursors \<and>
   (\<forall>v\<in>K. nbs_abstract cursors v = Pair_Graph.neighbourhood layered_graph v) \<and>
   (\<forall>v\<in>K. nbs_iterated cursors v \<subseteq> seen_abstract seen))"

end

subsection \<open>The proofs\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS_thms = Hopcroft_Karp_DFS +
  assumes Hopcroft_Karp_DFS_axiom: Hopcroft_Karp_DFS_axiom
begin

lemma input_props:
  "bipartite G L R" "finite L" "finite R" "mate_invar G M" "L \<union> R \<subseteq> U" "L \<union> R \<subseteq> K"
  using Hopcroft_Karp_DFS_axiom
  by (auto simp: Hopcroft_Karp_DFS_axiom_def)

subsubsection \<open>The layered graph\<close>

lemma layered_graph_iff:
  "(u, w) \<in> layered_graph \<longleftrightarrow>
     (u \<in> L \<and> {u, w} \<in> G \<and> bfs_dist u \<noteq> \<infinity> \<and> bfs_dist w = bfs_dist u + 1) \<or>
     (u \<in> R \<and> \<not> free_vertex u \<and> w = mate u \<and> bfs_dist u \<noteq> \<infinity> \<and> bfs_dist w = bfs_dist u + 1)"
  by (auto simp: layered_graph_of_def)

lemma mate_edge: "\<not> free_vertex v \<Longrightarrow> {v, mate v} \<in> G"
  using mate.get_partner[OF input_props(4), of v "mate v"] mate.matching[OF input_props(4)]
  by (auto simp: free_vertex_def)

lemma edge_vertex: "{u, w} \<in> G \<Longrightarrow> w \<in> L \<union> R"
  using bipartite_vs_subset[OF input_props(1)]
  by (auto simp: Vs_def)

lemma mate_vertex: "\<not> free_vertex v \<Longrightarrow> mate v \<in> L \<union> R"
  using edge_vertex[OF mate_edge]
  by blast

lemma layered_graph_edge_vertices: "(u, w) \<in> layered_graph \<Longrightarrow> u \<in> L \<union> R \<and> w \<in> L \<union> R"
  using layered_graph_iff[of u w] mate_vertex[of u] edge_vertex[of u w]
  by blast

lemma layered_graph_vertices: "dVs layered_graph \<subseteq> L \<union> R"
  by (auto simp: dVs_def dest: layered_graph_edge_vertices)

lemma finite_layered_graph: "finite layered_graph"
  using finite_subset[OF layered_graph_vertices] input_props(2,3)
  by (simp add: finite_vertices_iff)

subsubsection \<open>The proofs of the skeleton\<close>

lemma layered_graph_skel_axiom: "skel.DFS_Iter_Skel_axiom"
  using finite_layered_graph layered_graph_vertices input_props(5,6)
  by (auto simp: skel.DFS_Iter_Skel_axiom_def)

sublocale skel: DFS_Iter_Skel_thms
  where nbs_invar = nbs_invar and nbs_abstract = nbs_abstract and nbs_current = nbs_current
    and nbs_has = nbs_has and nbs_iterated = nbs_iterated and nbs_remaining = nbs_remaining
    and nbs_move = nbs_move and K = K
    and seen_invar = seen_invar and seen_abstract = seen_abstract and seen_empty = seen_empty
    and seen_insert = seen_insert and seen_delete = seen_delete and seen_isin = seen_isin
    and U = U and G = layered_graph
    and found = hk_found and on_found = hk_on_found and on_empty = hk_on_empty
    and on_backtrack = hk_on_backtrack
  by unfold_locales
    (simp_all add: layered_graph_skel_axiom hk_on_found_def hk_on_empty_def hk_on_backtrack_def)

lemma hk_found_target:
  "it_stack dfs_state \<noteq> [] \<Longrightarrow> hk_found dfs_state = target (hd (it_stack dfs_state))"
  by (auto simp: hk_found_def split: list.splits)

lemma hk_ret_holds:
  "Hopcroft_Karp_DFS_dom s \<Longrightarrow>
     it_stack (Hopcroft_Karp_DFS s) = [] \<or> target (hd (it_stack (Hopcroft_Karp_DFS s)))"
  by (rule skel.ret_holds[where target = target, OF hk_found_target])

lemma hk_invar_no_target_holds:
  "\<lbrakk>Hopcroft_Karp_DFS_dom s; skel.invar_1 s; skel.invar_cursors s; skel.invar_seen_stack s;
    skel.invar_no_target target X s\<rbrakk> \<Longrightarrow> skel.invar_no_target target X (Hopcroft_Karp_DFS s)"
  by (rule skel.invar_no_target_holds[where target = target, OF hk_found_target])

subsubsection \<open>The invariants of a search\<close>

lemma initial_seen:
  "\<lbrakk>invar_search seen cursors; src \<in> L \<union> R\<rbrakk> \<Longrightarrow>
     seen_invar (seen_insert src seen) \<and>
     seen_abstract (seen_insert src seen) = insert src (seen_abstract seen) \<and> src \<in> K"
  using input_props(5,6) seen_set.fixed_univ_set_insert[of seen src]
  by (auto simp: invar_search_def)

lemma initial_state_props:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
  shows "skel.invar_1 (initial_state src seen cursors)"
    "skel.invar_cursors (initial_state src seen cursors)"
    "skel.invar_seen_stack (initial_state src seen cursors)"
    "skel.invar_iterated_seen (initial_state src seen cursors)"
    "skel.invar_stack_walk (initial_state src seen cursors)"
    "skel.invar_stack_bottom src (initial_state src seen cursors)"
    "skel.invar_excluded (seen_abstract seen) (initial_state src seen cursors)"
    "skel.invar_seen_grows (insert src (seen_abstract seen)) (initial_state src seen cursors)"
    "skel.invar_closed (seen_abstract seen) (initial_state src seen cursors)"
    "skel.invar_no_target target (seen_abstract seen) (initial_state src seen cursors)"
  using assms initial_seen[OF assms(1,2)]
  by (auto simp: invar_search_def initial_state_def skel.invar_1_def skel.invar_cursors_def
                 skel.invar_seen_stack_def skel.invar_iterated_seen_def skel.invar_stack_walk_def
                 skel.invar_stack_bottom_def skel.invar_excluded_def skel.invar_seen_grows_def
                 skel.invar_closed_def skel.invar_no_target_def)

lemma Hopcroft_Karp_DFS_terminates:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
  shows "Hopcroft_Karp_DFS_dom (initial_state src seen cursors)"
  using initial_state_props(1-3)[OF assms]
  by (rule skel.DFS_Iter_Skel_terminates)

lemma final_state_props:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
    "dfs_state = Hopcroft_Karp_DFS (initial_state src seen cursors)"
  shows "skel.invar_1 dfs_state" "skel.invar_cursors dfs_state" "skel.invar_seen_stack dfs_state"
    "skel.invar_iterated_seen dfs_state" "skel.invar_stack_walk dfs_state"
    "skel.invar_stack_bottom src dfs_state" "skel.invar_excluded (seen_abstract seen) dfs_state"
    "skel.invar_seen_grows (insert src (seen_abstract seen)) dfs_state"
    "skel.invar_closed (seen_abstract seen) dfs_state"
    "skel.invar_no_target target (seen_abstract seen) dfs_state"
    "it_stack dfs_state = [] \<or> target (hd (it_stack dfs_state))"
  using assms(1-3) Hopcroft_Karp_DFS_terminates[OF assms(1-3)] initial_state_props[OF assms(1-3)]
    hk_ret_holds[OF Hopcroft_Karp_DFS_terminates[OF assms(1-3)]]
  unfolding assms(4)
  by (auto intro: skel.invar_1_holds skel.invar_cursors_holds skel.invar_seen_stack_holds
                  skel.invar_iterated_seen_holds skel.invar_stack_walk_holds
                  skel.invar_stack_bottom_holds skel.invar_excluded_holds
                  skel.invar_seen_grows_holds skel.invar_closed_holds
                  hk_invar_no_target_holds)

subsubsection \<open>Correctness\<close>

text \<open>The result of a search is read off the final state of the skeleton.\<close>

lemma run_state:
  "\<lbrakk>Hopcroft_Karp_DFS_run src seen cursors = (res, seen', cursors');
    dfs_state = Hopcroft_Karp_DFS (initial_state src seen cursors)\<rbrakk> \<Longrightarrow>
     set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p) = set (it_stack dfs_state) \<and>
     seen' = it_seen dfs_state \<and> cursors' = it_cursors dfs_state"
  by (auto simp: Hopcroft_Karp_DFS_run_def Let_def split: if_splits)

lemma run_found_state:
  "\<lbrakk>Hopcroft_Karp_DFS_run src seen cursors = (Some p, seen', cursors');
    dfs_state = Hopcroft_Karp_DFS (initial_state src seen cursors)\<rbrakk> \<Longrightarrow>
     it_stack dfs_state \<noteq> [] \<and> p = rev (it_stack dfs_state) \<and> seen' = it_seen dfs_state"
  by (auto simp: Hopcroft_Karp_DFS_run_def Let_def split: if_splits)

text \<open>After a search, the seen set and the iterators satisfy the condition for resuming, and the
  root is seen.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS_run_invar:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
    "Hopcroft_Karp_DFS_run src seen cursors = (res, seen', cursors')"
  shows "invar_search seen' cursors'" "insert src (seen_abstract seen) \<subseteq> seen_abstract seen'"
  using final_state_props[OF assms(1-3) refl] run_state[OF assms(4) refl]
  by (auto simp: invar_search_def skel.invar_1_def skel.invar_cursors_def
                 skel.invar_iterated_seen_def skel.invar_seen_grows_def)

text \<open>A path that the search finds leads from the root to a target in the layered graph. It is
  simple, it avoids the vertices that were seen before, and its vertices are seen afterwards.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS_run_found:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
    "Hopcroft_Karp_DFS_run src seen cursors = (Some p, seen', cursors')"
  shows "p \<noteq> []" "hd p = src" "target (last p)" "distinct p"
    "successively (\<lambda>u v. (u, v) \<in> layered_graph) p" "set p \<inter> seen_abstract seen = {}"
    "set p \<subseteq> seen_abstract seen'"
  using final_state_props(3,5,6,7,11)[OF assms(1-3) refl] run_found_state[OF assms(4) refl]
  by (auto simp: skel.invar_stack_bottom_def skel.invar_seen_stack_def skel.invar_stack_walk_def
                 skel.invar_excluded_def hd_rev last_rev)

text \<open>The dead ends of a search: no walk of the layered graph that avoids the vertices seen before
  and the found path leads from a vertex seen in the search, but not on the path, to a target.\<close>

lemma final_state_closed_walk:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
    "dfs_state = Hopcroft_Karp_DFS (initial_state src seen cursors)"
    "Vwalk.vwalk_bet layered_graph x q y"
  shows "\<lbrakk>x \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - seen_abstract seen;
          set q \<inter> (seen_abstract seen \<union> set (it_stack dfs_state)) = {}\<rbrakk> \<Longrightarrow>
           y \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - seen_abstract seen"
  using final_state_props[OF assms(1-4)] skel.DFS_Iter_Skel_closed_walk[OF assms(5)]
  by blast

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS_run_dead_ends:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
    "Hopcroft_Karp_DFS_run src seen cursors = (res, seen', cursors')"
    "x \<in> seen_abstract seen' - seen_abstract seen - set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p)"
    "Vwalk.vwalk_bet layered_graph x q y"
    "set q \<inter> (seen_abstract seen \<union> set (case res of None \<Rightarrow> [] | Some p \<Rightarrow> p)) = {}"
  shows "\<not> target y"
  using final_state_props(10)[OF assms(1-3) refl] run_state[OF assms(4) refl]
    final_state_closed_walk[OF assms(1-3) refl assms(6)] assms(5,7)
  by (auto simp: skel.invar_no_target_def)

text \<open>If the search finds no path, then no walk of the layered graph that avoids the vertices
  seen before leads from the root to a target.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS_run_not_found:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
    "Hopcroft_Karp_DFS_run src seen cursors = (None, seen', cursors')"
    "Vwalk.vwalk_bet layered_graph src q y" "set q \<inter> seen_abstract seen = {}"
  shows "\<not> target y"
  using Hopcroft_Karp_DFS_run_dead_ends[OF assms(1-4) _ assms(5)]
    Hopcroft_Karp_DFS_run_invar(2)[OF assms(1-4)] assms(3,6)
  by auto

text \<open>The executable search computes the same result.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS_run_impl_same:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
  shows "Hopcroft_Karp_DFS_run_impl src seen cursors = Hopcroft_Karp_DFS_run src seen cursors"
  using skel.DFS_Iter_Skel_impl_same[OF Hopcroft_Karp_DFS_terminates[OF assms]]
  by (simp add: Hopcroft_Karp_DFS_run_impl_def Hopcroft_Karp_DFS_run_def)

end

end
