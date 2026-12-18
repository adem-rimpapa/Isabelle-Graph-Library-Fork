theory Hopcroft_Karp_BFS
  imports Directed_Set_Graphs.Dist Data_Structures.Iterable_Set_Specs
    Data_Structures.Fixed_Univ_Map_Specs Data_Structures.Fixed_Univ_Set_Specs
    Basic_Matching.Matching_Specs Undirected_Set_Graphs.Bipartite
    AI_Provenance.Provenance
begin

provenance ai

text \<open>The theory \<open>enat_misc\<close> turns \<open>enat (Suc n)\<close> into \<open>eSuc (enat n)\<close> by simplification. The
  distances of the search are counted by \<open>enat (Suc n)\<close>, so this is switched off here, and switched
  on again at the end of the theory.\<close>

declare eSuc_enat[symmetric, simp del]

section \<open>The Breadth-First Search of a Phase of the Hopcroft-Karp Algorithm\<close>

text \<open>The search computes the alternating distances of the vertices of a bipartite graph from
  the free left vertices, with respect to a matching @{term M}. In a bipartite graph, the
  alternating walks that start at free left vertices are exactly the walks of the directed graph
  @{term alt_graph}: it has the unmatched edges directed from left to right, and the matched
  edges directed from right to left. The search is therefore a breadth-first search of
  @{term alt_graph}, organised in rounds of two half-steps:

  \<^item> the matched half-step leads from the right vertices of the current level to their mates, and
    detects whether one of them is free;
  \<^item> the unmatched half-step leads from the left vertices of the next level along their edges to
    the right vertices not discovered yet.

  The search stops at the first level that contains a free right vertex, or when there is no
  further vertex to discover. Each discovered vertex gets its distance in the map
  @{term dists}; every other vertex keeps the distance \<open>\<infinity>\<close>, so the map also records which
  vertices are discovered.

  The unmatched half-step scans all edges of a left vertex, including its matched edge. This
  edge always leads to a discovered vertex, so the half-step discovers exactly the vertices that a
  scan of the unmatched edges would discover (first conclusion of lemma
  \<open>left_level_step\<close>).\<close>

subsection \<open>The program state\<close>

text \<open>The frontier holds the right vertices of the current level. When the search stops at a free
  right vertex, @{term free_level} holds the level of the free right vertices it found.\<close>

record ('fset, 'dmap) Hopcroft_Karp_BFS_state =
  frontier :: 'fset dists :: 'dmap level :: nat free_level :: "nat option"

subsection \<open>Setup for automation\<close>

named_theorems call_cond_elims
named_theorems call_cond_intros
named_theorems ret_holds_intros
named_theorems invar_props_intros
named_theorems invar_props_elims
named_theorems invar_holds_intros
named_theorems state_rel_intros
named_theorems state_rel_holds_intros

subsection \<open>The locale fixing the data structures\<close>

text \<open>The search works on an abstract bipartite graph @{term G} with the sides @{term L} and
  @{term R}. These three sets are only used in the specification. The algorithm accesses the
  neighbourhoods of the left vertices through a collection that can be folded over
  (@{locale indexed_set_fold}), the distances through a map over a fixed universe
  (@{locale fixed_univ_map}) and the matching through its mate function (@{locale Matching_Specs}).
  The map @{term dist_init} is the map of the distances before the search, with all values \<open>\<infinity>\<close>.

  The frontiers and the left vertices @{term left_vertices} are sets of two generic types, with
  the abstractions @{term front_set} and @{term vset_to_set}. A frontier is built by pushing
  vertices that are not in it yet (@{term front_push}): the search only pushes vertices that it
  has not discovered before, so an implementation needs no membership test, e.g.\ an array with a
  fill pointer. As in the Hungarian method, the algorithm folds over these sets with one fold for
  each type of accumulator (\<open>front_iterate_\<close>\<dots>, @{term vset_iterate_src}). The contracts of
  the operations are assumptions of the proofs locale.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_BFS =
  nbs: indexed_set_fold where idx_invar = nbs_invar and idx_abstract = nbs_abstract
    and K = nbs_K and idx_fold = nbs_fold +
  dist_map: fixed_univ_map where K = dist_K and fixed_univ_map_invar = dist_invar
    and fixed_univ_map_upd = dist_upd and fixed_univ_map_lookup = dist_lookup +
  mate: Matching_Specs where K = mate_K and nil = nil and matching_invar = mate_invar
    and matching_abstract = mate_matching and get_partner = mate_get
  for nbs_invar :: "'adj \<Rightarrow> bool"
  and nbs_abstract :: "'adj \<Rightarrow> 'v \<Rightarrow> 'v set"
  and nbs_K :: "'v set"
  and nbs_fold :: "'adj \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> 'fset \<times> 'dmap \<Rightarrow> 'fset \<times> 'dmap) \<Rightarrow>
                   'fset \<times> 'dmap \<Rightarrow> 'fset \<times> 'dmap"
  and dist_K :: "'v set"
  and dist_invar :: "'dmap \<Rightarrow> bool"
  and dist_upd :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat \<Rightarrow> 'dmap"
  and dist_lookup :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat"
  and mate_K :: "'v set"
  and nil :: 'v
  and mate_invar :: "'v set set \<Rightarrow> 'mate \<Rightarrow> bool"
  and mate_matching :: "'mate \<Rightarrow> 'v set set"
  and mate_get :: "'mate \<Rightarrow> 'v \<Rightarrow> 'v" +
  fixes front_U :: "'v set"
    and front_invar :: "'fset \<Rightarrow> bool"
    and front_set :: "'fset \<Rightarrow> 'v set"
    and front_empty :: 'fset
    and front_push :: "'v \<Rightarrow> 'fset \<Rightarrow> 'fset"
    and front_is_empty :: "'fset \<Rightarrow> bool"
    and G :: "'v set set" and L :: "'v set" and R :: "'v set"
    and front_iterate_rs :: "('fset \<times> bool \<Rightarrow> 'v \<Rightarrow> 'fset \<times> bool) \<Rightarrow> 'fset \<times> bool \<Rightarrow> 'fset \<Rightarrow>
                             'fset \<times> bool"
    and front_iterate_dm :: "('dmap \<Rightarrow> 'v \<Rightarrow> 'dmap) \<Rightarrow> 'dmap \<Rightarrow> 'fset \<Rightarrow> 'dmap"
    and front_iterate_ls :: "('fset \<times> 'dmap \<Rightarrow> 'v \<Rightarrow> 'fset \<times> 'dmap) \<Rightarrow> 'fset \<times> 'dmap \<Rightarrow> 'fset \<Rightarrow>
                             'fset \<times> 'dmap"
    and vset_invar :: "'vset \<Rightarrow> bool" and vset_to_set :: "'vset \<Rightarrow> 'v set"
    and vset_iterate_src :: "('fset \<Rightarrow> 'v \<Rightarrow> 'fset) \<Rightarrow> 'fset \<Rightarrow> 'vset \<Rightarrow> 'fset"
    and adj :: 'adj and left_vertices :: 'vset and M :: 'mate and dist_init :: 'dmap
begin

subsection \<open>The graph\<close>

abbreviation "mate v \<equiv> mate_get M v"

text \<open>A vertex is free if its mate is the sentinel @{term nil}. The predicate keeps the
  sentinel, which is a parameter, out of the hypotheses of the proofs.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "free_vertex v = (mate v = nil)"

text \<open>The directed graph of the alternating walks.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "alt_graph =
  {(l, r) | l r. l \<in> L \<and> {l, r} \<in> G \<and> r \<noteq> mate l} \<union>
  {(r, mate r) | r. r \<in> R \<and> \<not> free_vertex r}"

definition \<^marker>\<open>provenance ai_human\<close> "bfs_sources = {l \<in> L. free_vertex l}"

text \<open>The alternating distance of a vertex from the free left vertices. A free left vertex has
  distance \<open>0\<close> also when it has no edge.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "alt_dist v = (if v \<in> bfs_sources then 0 else distance_set alt_graph bfs_sources v)"

text \<open>The conditions on the input: the graph is bipartite with the sides @{term L} and
  @{term R}; the set @{term left_vertices} represents @{term L}; the collection @{term adj} has
  the neighbourhoods of the left vertices in @{term G}; @{term M} represents a matching of
  @{term G}; the universes of the mate function, of the distance map and of the frontiers
  contain all vertices; and the initial distance map has the distance \<open>\<infinity>\<close> at all vertices.\<close>

definition "Hopcroft_Karp_BFS_axiom =
  (bipartite G L R \<and> vset_invar left_vertices \<and> vset_to_set left_vertices = L \<and>
   nbs_invar adj \<and> L \<subseteq> nbs_K \<and> (\<forall>l\<in>L. nbs_abstract adj l = {r. {l, r} \<in> G}) \<and>
   mate_invar G M \<and> L \<union> R \<subseteq> mate_K \<and> L \<union> R \<subseteq> front_U \<and>
   L \<union> R \<subseteq> dist_K \<and> dist_invar dist_init \<and> (\<forall>v\<in>L \<union> R. dist_lookup dist_init v = \<infinity>))"

subsection \<open>The half-steps\<close>

text \<open>The matched half-step: the mates of the right vertices @{term rs}, and whether one of these
  is free.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "match_step acc r =
  (case acc of (ls, found) \<Rightarrow> if free_vertex r then (ls, True) else (front_push (mate r) ls, found))"

definition \<^marker>\<open>provenance ai_human\<close> "right_step rs = front_iterate_rs match_step (front_empty, False) rs"

text \<open>The distances of the vertices @{term vs} are set to @{term n}.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "set_dists vs n dm = front_iterate_dm (\<lambda>dm v. dist_upd dm v n) dm vs"

text \<open>The unmatched half-step: the neighbours of the left vertices @{term ls} that are not
  discovered yet are discovered at the next level @{term "Suc d"}.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "discover d r = (\<lambda>(rs, dm).
   if dist_lookup dm r = \<infinity> then (front_push r rs, dist_upd dm r (enat (Suc d))) else (rs, dm))"

definition \<^marker>\<open>provenance ai_human\<close> "left_step ls dm d =
  front_iterate_ls (\<lambda>acc l. nbs_fold adj l (discover d) acc) (front_empty, dm) ls"

subsection \<open>Using the function package to model while-loops\<close>

function \<^marker>\<open>provenance ai_human\<close> (domintros) Hopcroft_Karp_BFS ::
  "('fset, 'dmap) Hopcroft_Karp_BFS_state \<Rightarrow> ('fset, 'dmap) Hopcroft_Karp_BFS_state" where
  "Hopcroft_Karp_BFS bfs_state =
     (if front_is_empty (frontier bfs_state) then bfs_state
      else
        let rs = right_step (frontier bfs_state)
        in
          if snd rs then bfs_state \<lparr>free_level := Some (level bfs_state)\<rparr>
          else
            let ls = fst rs;
                dm = set_dists ls (enat (Suc (level bfs_state))) (dists bfs_state);
                rd = left_step ls dm (Suc (level bfs_state))
            in
              Hopcroft_Karp_BFS (bfs_state \<lparr>frontier := fst rd, dists := snd rd,
                                         level := Suc (Suc (level bfs_state))\<rparr>))"
  by pat_completeness auto

partial_function \<^marker>\<open>provenance ai_human\<close> (tailrec) Hopcroft_Karp_BFS_impl ::
  "('fset, 'dmap) Hopcroft_Karp_BFS_state \<Rightarrow> ('fset, 'dmap) Hopcroft_Karp_BFS_state" where
  "Hopcroft_Karp_BFS_impl bfs_state =
     (if front_is_empty (frontier bfs_state) then bfs_state
      else
        let rs = right_step (frontier bfs_state)
        in
          if snd rs then bfs_state \<lparr>free_level := Some (level bfs_state)\<rparr>
          else
            let ls = fst rs;
                dm = set_dists ls (enat (Suc (level bfs_state))) (dists bfs_state);
                rd = left_step ls dm (Suc (level bfs_state))
            in
              Hopcroft_Karp_BFS_impl (bfs_state \<lparr>frontier := fst rd, dists := snd rd,
                                              level := Suc (Suc (level bfs_state))\<rparr>))"

lemma Hopcroft_Karp_BFS_impl_same:
  assumes "Hopcroft_Karp_BFS_dom bfs_state"
  shows "Hopcroft_Karp_BFS_impl bfs_state = Hopcroft_Karp_BFS bfs_state"
  by (induction rule: Hopcroft_Karp_BFS.pinduct[OF assms])
     (subst Hopcroft_Karp_BFS.psimps, simp, subst Hopcroft_Karp_BFS_impl.simps,
      auto simp add: Let_def)

text \<open>The sources of the search are the free left vertices, pushed to a frontier by a fold over
  the left vertices. Initially, they have distance \<open>0\<close>, and the first unmatched half-step
  discovers the right vertices of level \<open>1\<close>.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "src_step F l = (if free_vertex l then front_push l F else F)"

definition \<^marker>\<open>provenance ai_human\<close> "bfs_sources_set = vset_iterate_src src_step front_empty left_vertices"

definition \<^marker>\<open>provenance ai_human\<close> "initial_state =
  (let rd = left_step bfs_sources_set (set_dists bfs_sources_set 0 dist_init) 0
   in \<lparr>frontier = fst rd, dists = snd rd, level = 1, free_level = None\<rparr>)"

lemmas [code] = Hopcroft_Karp_BFS_impl.simps initial_state_def

definition "Hopcroft_Karp_BFS_call_1_conds bfs_state =
  (\<not> front_is_empty (frontier bfs_state) \<and> \<not> snd (right_step (frontier bfs_state)))"

lemma Hopcroft_Karp_BFS_call_1_conds[call_cond_elims]:
  "Hopcroft_Karp_BFS_call_1_conds bfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>\<not> front_is_empty (frontier bfs_state); \<not> snd (right_step (frontier bfs_state))\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by (auto simp: Hopcroft_Karp_BFS_call_1_conds_def)

definition "Hopcroft_Karp_BFS_upd1 bfs_state =
  (let ls = fst (right_step (frontier bfs_state));
       dm = set_dists ls (enat (Suc (level bfs_state))) (dists bfs_state);
       rd = left_step ls dm (Suc (level bfs_state))
   in bfs_state \<lparr>frontier := fst rd, dists := snd rd, level := Suc (Suc (level bfs_state))\<rparr>)"

definition "Hopcroft_Karp_BFS_ret_1_conds bfs_state = front_is_empty (frontier bfs_state)"

lemma Hopcroft_Karp_BFS_ret_1_conds[call_cond_elims]:
  "Hopcroft_Karp_BFS_ret_1_conds bfs_state \<Longrightarrow> \<lbrakk>front_is_empty (frontier bfs_state) \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by (auto simp: Hopcroft_Karp_BFS_ret_1_conds_def)

lemma Hopcroft_Karp_BFS_ret_1_condsI[call_cond_intros]:
  "front_is_empty (frontier bfs_state) \<Longrightarrow> Hopcroft_Karp_BFS_ret_1_conds bfs_state"
  by (auto simp: Hopcroft_Karp_BFS_ret_1_conds_def)

abbreviation "Hopcroft_Karp_BFS_ret1 bfs_state \<equiv> bfs_state"

definition "Hopcroft_Karp_BFS_ret_2_conds bfs_state =
  (\<not> front_is_empty (frontier bfs_state) \<and> snd (right_step (frontier bfs_state)))"

lemma Hopcroft_Karp_BFS_ret_2_conds[call_cond_elims]:
  "Hopcroft_Karp_BFS_ret_2_conds bfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>\<not> front_is_empty (frontier bfs_state); snd (right_step (frontier bfs_state))\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by (auto simp: Hopcroft_Karp_BFS_ret_2_conds_def)

lemma Hopcroft_Karp_BFS_ret_2_condsI[call_cond_intros]:
  "\<lbrakk>\<not> front_is_empty (frontier bfs_state); snd (right_step (frontier bfs_state))\<rbrakk> \<Longrightarrow>
     Hopcroft_Karp_BFS_ret_2_conds bfs_state"
  by (auto simp: Hopcroft_Karp_BFS_ret_2_conds_def)

definition "Hopcroft_Karp_BFS_ret2 bfs_state = bfs_state \<lparr>free_level := Some (level bfs_state)\<rparr>"

lemma Hopcroft_Karp_BFS_cases:
  assumes "Hopcroft_Karp_BFS_call_1_conds bfs_state \<Longrightarrow> P"
      "Hopcroft_Karp_BFS_ret_1_conds bfs_state \<Longrightarrow> P"
      "Hopcroft_Karp_BFS_ret_2_conds bfs_state \<Longrightarrow> P"
  shows "P"
  using assms
  by (auto simp: Hopcroft_Karp_BFS_call_1_conds_def Hopcroft_Karp_BFS_ret_1_conds_def
                 Hopcroft_Karp_BFS_ret_2_conds_def)

lemma Hopcroft_Karp_BFS_simps:
  assumes "Hopcroft_Karp_BFS_dom bfs_state"
  shows "Hopcroft_Karp_BFS_call_1_conds bfs_state \<Longrightarrow>
           Hopcroft_Karp_BFS bfs_state = Hopcroft_Karp_BFS (Hopcroft_Karp_BFS_upd1 bfs_state)"
      "Hopcroft_Karp_BFS_ret_1_conds bfs_state \<Longrightarrow>
           Hopcroft_Karp_BFS bfs_state = Hopcroft_Karp_BFS_ret1 bfs_state"
      "Hopcroft_Karp_BFS_ret_2_conds bfs_state \<Longrightarrow>
           Hopcroft_Karp_BFS bfs_state = Hopcroft_Karp_BFS_ret2 bfs_state"
  by (auto simp add: Hopcroft_Karp_BFS.psimps[OF assms] Let_def
                     Hopcroft_Karp_BFS_call_1_conds_def Hopcroft_Karp_BFS_upd1_def
                     Hopcroft_Karp_BFS_ret_1_conds_def Hopcroft_Karp_BFS_ret_2_conds_def
                     Hopcroft_Karp_BFS_ret2_def
           split: prod.splits)

lemma Hopcroft_Karp_BFS_induct:
  assumes "Hopcroft_Karp_BFS_dom bfs_state"
  assumes "\<And>bfs_state. \<lbrakk>Hopcroft_Karp_BFS_dom bfs_state;
             Hopcroft_Karp_BFS_call_1_conds bfs_state \<Longrightarrow> P (Hopcroft_Karp_BFS_upd1 bfs_state)\<rbrakk>
           \<Longrightarrow> P bfs_state"
  shows "P bfs_state"
  apply(rule Hopcroft_Karp_BFS.pinduct[OF assms(1)])
  apply(rule assms(2)[simplified Hopcroft_Karp_BFS_call_1_conds_def Hopcroft_Karp_BFS_upd1_def])
  by (auto simp: Let_def split: prod.splits)

lemma Hopcroft_Karp_BFS_domintros:
  assumes "Hopcroft_Karp_BFS_call_1_conds bfs_state \<Longrightarrow>
             Hopcroft_Karp_BFS_dom (Hopcroft_Karp_BFS_upd1 bfs_state)"
  shows "Hopcroft_Karp_BFS_dom bfs_state"
proof(rule Hopcroft_Karp_BFS.domintros, goal_cases)
  case 1
  then show ?case
    using assms[simplified Hopcroft_Karp_BFS_call_1_conds_def Hopcroft_Karp_BFS_upd1_def]
    by (auto simp: Let_def split: prod.splits)
qed

subsection \<open>Invariants and measures\<close>

definition "invar_1 bfs_state =
  (dist_invar (dists bfs_state) \<and> front_invar (frontier bfs_state) \<and>
   front_set (frontier bfs_state) \<subseteq> R)"

text \<open>The distances in a map are exact up to a level @{term d}, and \<open>\<infinity>\<close> beyond it.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "dists_exact d dm =
  (\<forall>v\<in>L \<union> R. dist_lookup dm v = (if alt_dist v \<le> enat d then alt_dist v else \<infinity>))"

definition "invar_dists bfs_state = dists_exact (level bfs_state) (dists bfs_state)"

definition "invar_frontier bfs_state =
  (front_set (frontier bfs_state) = {v. alt_dist v = enat (level bfs_state)})"

text \<open>No free right vertex is closer than the current level.\<close>

definition "invar_free_far bfs_state =
  (\<forall>r\<in>R. free_vertex r \<longrightarrow> enat (level bfs_state) \<le> alt_dist r)"

definition "call_1_measure_1 bfs_state = card {l \<in> L. dist_lookup (dists bfs_state) l = \<infinity>}"

definition "call_1_measure_2 bfs_state = card (front_set (frontier bfs_state))"

definition "Hopcroft_Karp_BFS_term_rel' = call_1_measure_1 <*mlex*> call_1_measure_2 <*mlex*> {}"

text \<open>The result of the search. If no free right vertex is found, all distances are exact and no
  free right vertex is reachable. Otherwise, the search stops at the level @{term k} of the
  nearest free right vertices, and the distances are exact up to @{term k}.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "result_correct bfs_state =
  (case free_level bfs_state of
     None \<Rightarrow> (\<forall>v\<in>L \<union> R. dist_lookup (dists bfs_state) v = alt_dist v) \<and>
             (\<forall>r\<in>R. free_vertex r \<longrightarrow> alt_dist r = \<infinity>)
   | Some k \<Rightarrow> dists_exact k (dists bfs_state) \<and>
               (\<exists>r\<in>R. free_vertex r \<and> alt_dist r = enat k) \<and>
               (\<forall>r\<in>R. free_vertex r \<longrightarrow> enat k \<le> alt_dist r))"

definition \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_BFS_run = Hopcroft_Karp_BFS initial_state"

definition \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_BFS_run_impl = Hopcroft_Karp_BFS_impl initial_state"

end


subsection \<open>Arithmetic on distances\<close>

lemma enat_plus_one_eq[simp]: "(x::enat) + 1 = enat (Suc n) \<longleftrightarrow> x = enat n"
  by (cases x) (auto simp: one_enat_def)

lemma enat_plus_one[simp]: "enat d + 1 = enat (Suc d)"
  by (simp add: one_enat_def)

lemma enat_Suc_not_zero[simp]: "enat (Suc n) \<noteq> 0" "0 \<noteq> enat (Suc n)"
  by (simp_all add: zero_enat_def)

lemma enat_le_not_infinity: "(x::enat) \<le> enat d \<Longrightarrow> x \<noteq> \<infinity>"
  by (cases x) auto

lemma enat_next: "\<lbrakk>(x::enat) \<le> enat (Suc d); \<not> x \<le> enat d\<rbrakk> \<Longrightarrow> x = enat (Suc d)"
  by (cases x) auto

lemma enat_skip_two:
  "\<lbrakk>enat d \<le> x; x \<noteq> enat d; x \<noteq> enat (Suc d)\<rbrakk> \<Longrightarrow> enat (Suc (Suc d)) \<le> (x::enat)"
  by (cases x) auto

subsection \<open>The proofs\<close>

text \<open>The proofs assume the input conditions and the contracts of the operations on frontiers and
  of the folds. As in \<open>BFS_subprocedures_3\<close> and in the Hungarian method, a fold visits the
  elements of a set in the order of a distinct list. As in @{locale indexed_set_fold}, this order
  does not depend on the step function.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_BFS_thms = Hopcroft_Karp_BFS +
  assumes Hopcroft_Karp_BFS_axiom: Hopcroft_Karp_BFS_axiom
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
  and vset_iterate_src:
    "\<And>V. vset_invar V \<Longrightarrow> \<exists>vs. set vs = vset_to_set V \<and> distinct vs \<and>
       (\<forall>f init. vset_iterate_src f init V = foldl f init vs)"
begin

lemma input_props[simp]:
  "nbs_invar adj" "L \<inter> R = {}" "mate_invar G M" "dist_invar dist_init"
  using Hopcroft_Karp_BFS_axiom bipartite_disjointD
  by (auto simp: Hopcroft_Karp_BFS_axiom_def)

lemma input_props_graph[simp]:
  "bipartite G L R" "vset_invar left_vertices" "vset_to_set left_vertices = L"
  using Hopcroft_Karp_BFS_axiom
  by (auto simp: Hopcroft_Karp_BFS_axiom_def)

lemma input_props_vertices:
  "l \<in> L \<Longrightarrow> l \<in> nbs_K" "v \<in> L \<union> R \<Longrightarrow> v \<in> dist_K"
  "v \<in> L \<union> R \<Longrightarrow> dist_lookup dist_init v = \<infinity>" "v \<in> L \<union> R \<Longrightarrow> v \<in> mate_K"
  "v \<in> L \<union> R \<Longrightarrow> v \<in> front_U"
  using Hopcroft_Karp_BFS_axiom
  by (auto simp: Hopcroft_Karp_BFS_axiom_def)

lemma nbs_G: "l \<in> L \<Longrightarrow> r \<in> nbs_abstract adj l \<longleftrightarrow> {l, r} \<in> G"
  using Hopcroft_Karp_BFS_axiom
  by (auto simp: Hopcroft_Karp_BFS_axiom_def)

lemma right_verticesI[intro]: "\<lbrakk>l \<in> L; r \<in> nbs_abstract adj l\<rbrakk> \<Longrightarrow> r \<in> R"
  using bipartite_edgeD(1)[of l r G L R]
  by (simp add: nbs_G)

text \<open>The sets that satisfy the invariant are finite.\<close>

lemma vset_finite:
  assumes "vset_invar V"
  shows "finite (vset_to_set V)"
proof-
  obtain vs where "set vs = vset_to_set V"
    using vset_iterate_src[OF assms]
    by blast
  thus ?thesis
    using finite_set[of vs]
    by simp
qed

lemma finite_left[simp]: "finite L"
  using vset_finite[OF input_props_graph(2)]
  by simp

lemma front_empty_props[simp]: "front_invar front_empty" "front_set front_empty = {}"
  by (rule front_empty)+

lemma front_finite:
  assumes "front_invar F"
  shows "finite (front_set F)"
proof-
  obtain xs where "set xs = front_set F"
    using front_iterations(2)[OF assms]
    by blast
  thus ?thesis
    using finite_set[of xs]
    by simp
qed

lemma front_push_props:
  "\<lbrakk>front_invar F; x \<in> L \<union> R; x \<notin> front_set F\<rbrakk> \<Longrightarrow> front_invar (front_push x F)"
  "\<lbrakk>front_invar F; x \<in> L \<union> R; x \<notin> front_set F\<rbrakk> \<Longrightarrow>
     front_set (front_push x F) = insert x (front_set F)"
  using front_push input_props_vertices(5)
  by auto

lemma left_right_disjoint[simp]: "v \<in> L \<Longrightarrow> v \<notin> R" "v \<in> R \<Longrightarrow> v \<notin> L"
  using input_props(2)
  by blast+

subsubsection \<open>The matching\<close>

lemma mate_edge:
  assumes "\<not> free_vertex u"
  shows "mate (mate u) = u" "\<not> free_vertex (mate u)"
    "(u \<in> L \<and> mate u \<in> nbs_abstract adj u) \<or> (mate u \<in> L \<and> u \<in> nbs_abstract adj (mate u))"
proof-
  have "mate u \<noteq> nil"
    using assms
    by (simp add: free_vertex_def)
  hence "{u, mate u} \<in> mate_matching M"
    using mate.get_partner[OF input_props(3)]
    by blast
  hence "{u, mate u} \<in> G"
    using mate.matching[OF input_props(3)]
    by auto
  hence "u \<in> Vs G"
    by (auto simp: Vs_def)
  hence "u \<noteq> nil"
    using mate.universe[OF input_props(3)] mate.nil
    by blast
  have "{mate u, u} \<in> mate_matching M"
    using \<open>{u, mate u} \<in> mate_matching M\<close>
    by (simp add: insert_commute)
  thus "mate (mate u) = u"
    using mate.get_partner[OF input_props(3), of "mate u" u]
    by simp
  thus "\<not> free_vertex (mate u)"
    using \<open>u \<noteq> nil\<close>
    by (simp add: free_vertex_def)
  show "(u \<in> L \<and> mate u \<in> nbs_abstract adj u) \<or> (mate u \<in> L \<and> u \<in> nbs_abstract adj (mate u))"
  proof(cases "u \<in> L")
    case True
    thus ?thesis
      using \<open>{u, mate u} \<in> G\<close> nbs_G
      by auto
  next
    case False
    hence "u \<in> R"
      by (rule bipartite_vertex(3)[OF \<open>u \<in> Vs G\<close> input_props_graph(1)])
    hence "mate u \<in> L"
      using bipartite_edgeD(2)[OF \<open>{u, mate u} \<in> G\<close> input_props_graph(1)]
      by auto
    moreover have "{mate u, u} \<in> G"
      using \<open>{u, mate u} \<in> G\<close>
      by (simp add: insert_commute)
    ultimately show ?thesis
      using nbs_G
      by auto
  qed
qed

lemma nil_not_right[simp]: "nil \<notin> R"
  using input_props_vertices(4) mate.nil
  by blast

lemma free_mate_not_right: "free_vertex v \<Longrightarrow> mate v \<notin> R"
  by (simp add: free_vertex_def)

lemma mate_props:
  "\<lbrakk>\<not> free_vertex v\<rbrakk> \<Longrightarrow> mate (mate v) = v"
  "\<lbrakk>\<not> free_vertex v\<rbrakk> \<Longrightarrow> \<not> free_vertex (mate v)"
  "\<lbrakk>l \<in> L; \<not> free_vertex l\<rbrakk> \<Longrightarrow> mate l \<in> nbs_abstract adj l"
  "\<lbrakk>l \<in> L; \<not> free_vertex l\<rbrakk> \<Longrightarrow> mate l \<in> R"
  "\<lbrakk>r \<in> R; \<not> free_vertex r\<rbrakk> \<Longrightarrow> mate r \<in> L"
proof-
  show "\<not> free_vertex v \<Longrightarrow> mate (mate v) = v" "\<not> free_vertex v \<Longrightarrow> \<not> free_vertex (mate v)"
    using mate_edge(1,2)
    by blast+
  show l: "mate l \<in> nbs_abstract adj l" if "l \<in> L" "\<not> free_vertex l"
    using mate_edge(3)[OF that(2)] that(1) right_verticesI left_right_disjoint
    by blast
  show "mate l \<in> R" if "l \<in> L" "\<not> free_vertex l"
    using l[OF that] that(1) right_verticesI
    by blast
  show "mate r \<in> L" if "r \<in> R" "\<not> free_vertex r"
    using mate_edge(3)[OF that(2)] that(1) left_right_disjoint
    by blast
qed

subsubsection \<open>The graph of alternating walks\<close>

lemma alt_graph_iff:
  "(u, v) \<in> alt_graph \<longleftrightarrow>
     (u \<in> L \<and> v \<in> nbs_abstract adj u \<and> v \<noteq> mate u) \<or> (u \<in> R \<and> \<not> free_vertex u \<and> v = mate u)"
  by (auto simp: alt_graph_def nbs_G)

lemma alt_graph_from_left:
  "\<lbrakk>(l, v) \<in> alt_graph; l \<in> L\<rbrakk> \<Longrightarrow> v \<in> nbs_abstract adj l \<and> v \<noteq> mate l"
  by (auto simp: alt_graph_iff)

lemma alt_graph_from_right:
  "\<lbrakk>(r, v) \<in> alt_graph; r \<in> R\<rbrakk> \<Longrightarrow> v = mate r \<and> \<not> free_vertex r"
  by (auto simp: alt_graph_iff)

lemma alt_graph_into_left:
  assumes "(u, l) \<in> alt_graph" "l \<in> L"
  shows "u = mate l \<and> \<not> free_vertex l"
proof-
  have "\<not> (u \<in> L \<and> l \<in> nbs_abstract adj u)"
    using assms(2) right_verticesI left_right_disjoint
    by blast
  hence "u \<in> R" "\<not> free_vertex u" "l = mate u"
    using assms(1)
    by (auto simp: alt_graph_iff)
  thus ?thesis
    using mate_props(1,2)[of u]
    by auto
qed

lemma alt_graph_vertices: "dVs alt_graph \<subseteq> L \<union> R"
proof
  fix v
  assume "v \<in> dVs alt_graph"
  then obtain u w where "(u, w) \<in> alt_graph" "v = u \<or> v = w"
    by (auto simp: dVs_def)
  have "u \<in> L \<union> R \<and> w \<in> L \<union> R"
    using \<open>(u, w) \<in> alt_graph\<close>
    unfolding alt_graph_iff
  proof(elim disjE conjE)
    assume "u \<in> L" "w \<in> nbs_abstract adj u"
    thus ?thesis
      using right_verticesI
      by blast
  next
    assume "u \<in> R" "\<not> free_vertex u" "w = mate u"
    thus ?thesis
      using mate_props(5)
      by blast
  qed
  thus "v \<in> L \<union> R"
    using \<open>v = u \<or> v = w\<close>
    by blast
qed

lemma bfs_sources_left: "bfs_sources \<subseteq> L"
  by (auto simp: bfs_sources_def)

lemma src_step_foldl:
  "\<lbrakk>front_invar F; distinct vs; set vs \<subseteq> L; set vs \<inter> front_set F = {}\<rbrakk> \<Longrightarrow>
     front_invar (foldl src_step F vs) \<and>
     front_set (foldl src_step F vs) = front_set F \<union> {l \<in> set vs. free_vertex l}"
proof(induction vs arbitrary: F)
  case (Cons l vs)
  have l: "l \<in> L \<union> R" "l \<notin> front_set F"
    using Cons.prems(3,4)
    by auto
  have "front_invar (src_step F l)" "front_set (src_step F l) = front_set F \<union> {l' \<in> {l}. free_vertex l'}"
    using front_push_props[OF Cons.prems(1) l] Cons.prems(1)
    by (auto simp: src_step_def)
  moreover hence "set vs \<inter> front_set (src_step F l) = {}"
    using Cons.prems(2,4)
    by auto
  ultimately show ?case
    using Cons.IH[of "src_step F l"] Cons.prems(2,3)
    by auto
qed simp

lemma bfs_sources_set: "front_invar bfs_sources_set" "front_set bfs_sources_set = bfs_sources"
proof-
  obtain vs where vs: "set vs = L" "distinct vs"
    "vset_iterate_src src_step front_empty left_vertices = foldl src_step front_empty vs"
    using vset_iterate_src[OF input_props_graph(2)] input_props_graph(3)
    by blast
  show "front_invar bfs_sources_set" "front_set bfs_sources_set = bfs_sources"
    using src_step_foldl[OF front_empty_props(1) vs(2)] vs
    by (auto simp: bfs_sources_set_def bfs_sources_def)
qed

subsubsection \<open>Alternating distances\<close>

lemma alt_dist_sources: "v \<in> bfs_sources \<Longrightarrow> alt_dist v = 0"
  by (simp add: alt_dist_def)

lemma alt_dist_dVs:
  "u \<in> dVs alt_graph \<Longrightarrow> alt_dist u = distance_set alt_graph bfs_sources u"
  by (auto simp: alt_dist_def)

lemma alt_dist_zero: "alt_dist v = 0 \<Longrightarrow> v \<in> bfs_sources"
  using dist_set_inf[of v alt_graph bfs_sources]
  by (cases "v \<in> dVs alt_graph") (auto simp: alt_dist_def split: if_splits)

lemma alt_dist_finite:
  assumes "alt_dist v \<noteq> \<infinity>"
  shows "v \<in> L \<union> R"
proof(cases "v \<in> bfs_sources")
  case False
  hence "distance_set alt_graph bfs_sources v \<noteq> \<infinity>"
    using assms
    by (simp add: alt_dist_def)
  hence "v \<in> dVs alt_graph"
    by (cases "v \<in> dVs alt_graph") (simp_all add: dist_set_inf)
  thus ?thesis
    using alt_graph_vertices
    by blast
qed (use bfs_sources_left in blast)

lemma alt_dist_edge:
  assumes "(u, v) \<in> alt_graph"
  shows "alt_dist v \<le> alt_dist u + 1"
proof(cases "v \<in> bfs_sources")
  case False
  have "u \<in> dVs alt_graph"
    using assms
    by auto
  show ?thesis
  proof(cases "bfs_sources = {}")
    case True
    thus ?thesis
      by (simp add: alt_dist_def distance_set_def top_enat_def)
  next
    case False
    thus ?thesis
      using distance_set_neighbourhood[of v alt_graph u bfs_sources] assms
            alt_dist_dVs[OF \<open>u \<in> dVs alt_graph\<close>] \<open>v \<notin> bfs_sources\<close>
      by (auto simp: alt_dist_def Pair_Graph.neighbourhood_def)
  qed
qed (simp add: alt_dist_def)

lemma alt_dist_parent:
  assumes "v \<notin> bfs_sources" "alt_dist v \<noteq> \<infinity>"
  obtains w where "alt_dist w + 1 = alt_dist v" "(w, v) \<in> alt_graph"
proof-
  have "distance_set alt_graph bfs_sources v \<noteq> \<infinity>"
    using assms
    by (simp add: alt_dist_def)
  moreover hence "v \<in> dVs alt_graph" "bfs_sources \<noteq> {}"
    using finite_dist_nempty[of alt_graph bfs_sources v]
    by (cases "v \<in> dVs alt_graph", simp_all add: dist_set_inf)+
  moreover hence "0 < distance_set alt_graph bfs_sources v"
    using assms(1) distance_set_0[of v alt_graph bfs_sources]
    by (simp add: zero_less_iff_neq_zero)
  ultimately obtain w where "distance_set alt_graph bfs_sources w + 1 = distance_set alt_graph bfs_sources v"
    "v \<in> Pair_Graph.neighbourhood alt_graph w"
    using distance_set_parent'[of alt_graph bfs_sources v]
    by (auto simp: less_top)
  moreover hence "(w, v) \<in> alt_graph" "w \<in> dVs alt_graph"
    by (auto simp: Pair_Graph.neighbourhood_def)
  moreover have "alt_dist v = distance_set alt_graph bfs_sources v"
    using assms(1)
    by (simp add: alt_dist_def)
  ultimately show ?thesis
    using that[of w] alt_dist_dVs[of w]
    by simp
qed

text \<open>A left vertex that is not free is discovered from its mate.\<close>

lemma alt_dist_left_parent:
  assumes "l \<in> L" "l \<notin> bfs_sources" "alt_dist l \<noteq> \<infinity>"
  shows "\<not> free_vertex l" "alt_dist (mate l) + 1 = alt_dist l"
proof-
  obtain w where "alt_dist w + 1 = alt_dist l" "(w, l) \<in> alt_graph"
    using alt_dist_parent[OF assms(2,3)] .
  thus "\<not> free_vertex l" "alt_dist (mate l) + 1 = alt_dist l"
    using alt_graph_into_left[OF _ assms(1)]
    by auto
qed

text \<open>Every level below a finite distance is inhabited.\<close>

lemma alt_dist_levels:
  "\<lbrakk>alt_dist v = enat n; m \<le> n\<rbrakk> \<Longrightarrow> \<exists>w. alt_dist w = enat m"
proof(induction n arbitrary: v)
  case (Suc n)
  show ?case
  proof(cases "m = Suc n")
    case False
    have "v \<notin> bfs_sources"
      using Suc.prems(1) alt_dist_sources
      by fastforce
    then obtain w where "alt_dist w + 1 = enat (Suc n)"
      using alt_dist_parent Suc.prems(1)
      by fastforce
    hence "alt_dist w = enat n"
      by simp
    thus ?thesis
      using Suc.IH False Suc.prems(2)
      by auto
  qed (use Suc.prems in auto)
qed auto


subsubsection \<open>The half-steps\<close>

lemma set_dists_foldl:
  "\<lbrakk>dist_invar dm; set vs \<subseteq> dist_K\<rbrakk> \<Longrightarrow>
     dist_invar (foldl (\<lambda>dm v. dist_upd dm v n) dm vs) \<and>
     dist_lookup (foldl (\<lambda>dm v. dist_upd dm v n) dm vs) =
       (\<lambda>v. if v \<in> set vs then n else dist_lookup dm v)"
  by (induction vs arbitrary: dm)
     (auto simp: dist_map.fixed_univ_map_upd dist_map.fixed_univ_map_upd_invar)

lemma set_dists_props:
  assumes "dist_invar dm" "front_invar vs" "front_set vs \<subseteq> dist_K"
  shows "dist_invar (set_dists vs n dm)"
    "dist_lookup (set_dists vs n dm) = (\<lambda>v. if v \<in> front_set vs then n else dist_lookup dm v)"
proof-
  obtain xs where xs: "set xs = front_set vs"
    "set_dists vs n dm = foldl (\<lambda>dm v. dist_upd dm v n) dm xs"
    using front_iterations(2)[OF assms(2)]
    by (auto simp: set_dists_def)
  show "dist_invar (set_dists vs n dm)"
    "dist_lookup (set_dists vs n dm) = (\<lambda>v. if v \<in> front_set vs then n else dist_lookup dm v)"
    using set_dists_foldl[OF assms(1), of xs n] xs assms(3)
    by simp_all
qed

text \<open>The matched half-step pushes the mates of pairwise distinct matched right vertices, which
  are pairwise distinct.\<close>

lemma match_step_foldl:
  assumes "front_invar ls0" "set rs \<subseteq> R" "distinct rs"
    "front_set ls0 \<inter> {mate r | r. r \<in> set rs \<and> \<not> free_vertex r} = {}"
  shows "front_invar (fst (foldl match_step (ls0, f0) rs)) \<and>
    front_set (fst (foldl match_step (ls0, f0) rs)) =
      front_set ls0 \<union> {mate r | r. r \<in> set rs \<and> \<not> free_vertex r} \<and>
    (snd (foldl match_step (ls0, f0) rs) \<longleftrightarrow> f0 \<or> (\<exists>r\<in>set rs. free_vertex r))"
  using assms
proof(induction rs arbitrary: ls0 f0)
  case (Cons r rs)
  have r: "r \<in> R" "set rs \<subseteq> R" "distinct rs" "r \<notin> set rs"
    using Cons.prems(2,3)
    by auto
  show ?case
  proof(cases "free_vertex r")
    case True
    have "front_set ls0 \<inter> {mate r | r. r \<in> set rs \<and> \<not> free_vertex r} = {}"
      using Cons.prems(4)
      by auto
    thus ?thesis
      using Cons.IH[OF Cons.prems(1) r(2,3), of True] True
      by (auto simp: match_step_def)
  next
    case False
    have "mate r \<in> L \<union> R" "mate r \<notin> front_set ls0"
      using mate_props(5)[OF r(1) False] Cons.prems(4) False
      by auto
    note push = front_push_props[OF Cons.prems(1) this]
    have "mate r \<noteq> mate r'" if "r' \<in> set rs" "\<not> free_vertex r'" for r'
    proof
      assume "mate r = mate r'"
      hence "mate (mate r') = mate (mate r)"
        by simp
      hence "r' = r"
        using mate_props(1)[OF False] mate_props(1)[OF that(2)]
        by simp
      thus False
        using that(1) r(4)
        by simp
    qed
    hence "front_set (front_push (mate r) ls0) \<inter> {mate r | r. r \<in> set rs \<and> \<not> free_vertex r} = {}"
      using Cons.prems(4) push(2)
      by auto
    thus ?thesis
      using Cons.IH[OF push(1) r(2,3), of f0] False push(2)
      by (auto simp: match_step_def)
  qed
qed simp

lemma right_step_props:
  assumes "front_invar rs" "front_set rs \<subseteq> R"
  shows "front_set (fst (right_step rs)) = {mate r | r. r \<in> front_set rs \<and> \<not> free_vertex r}"
    "snd (right_step rs) \<longleftrightarrow> (\<exists>r\<in>front_set rs. free_vertex r)"
    "front_invar (fst (right_step rs))"
proof-
  obtain xs where xs: "set xs = front_set rs" "distinct xs"
    "right_step rs = foldl match_step (front_empty, False) xs"
    using front_iterations(1)[OF assms(1)]
    by (auto simp: right_step_def)
  have "set xs \<subseteq> R"
    using xs(1) assms(2)
    by simp
  note props = match_step_foldl[OF front_empty_props(1) this xs(2), of False]
  show "front_set (fst (right_step rs)) = {mate r | r. r \<in> front_set rs \<and> \<not> free_vertex r}"
    "snd (right_step rs) \<longleftrightarrow> (\<exists>r\<in>front_set rs. free_vertex r)"
    "front_invar (fst (right_step rs))"
    using props
    by (simp_all add: xs)
qed

text \<open>The accumulator of the unmatched half-step: the right vertices discovered so far, and the map
  in which they have the distance @{term "Suc d"} and every other vertex its distance in
  @{term base}.\<close>

definition "discover_inv d base acc =
  (dist_invar (snd acc) \<and> front_invar (fst acc) \<and>
   (\<forall>v\<in>L \<union> R. dist_lookup (snd acc) v =
      (if v \<in> front_set (fst acc) then enat (Suc d) else base v)) \<and>
   front_set (fst acc) \<subseteq> R \<and> (\<forall>v\<in>front_set (fst acc). base v = \<infinity>))"

text \<open>The unmatched half-step pushes only undiscovered vertices, which are not in the frontier
  being built.\<close>

lemma discover_props:
  assumes "discover_inv d base acc" "y \<in> R"
  shows "discover_inv d base (discover d y acc)"
    "front_set (fst (discover d y acc)) =
       front_set (fst acc) \<union> (if base y = \<infinity> then {y} else {})"
proof-
  obtain rs dm where acc: "acc = (rs, dm)"
    by (cases acc)
  have y: "y \<in> dist_K" "y \<in> L \<union> R"
    "dist_lookup dm y = (if y \<in> front_set rs then enat (Suc d) else base y)"
    using assms input_props_vertices(2)
    by (auto simp: discover_inv_def acc)
  have "discover_inv d base (discover d y acc) \<and>
    front_set (fst (discover d y acc)) =
       front_set (fst acc) \<union> (if base y = \<infinity> then {y} else {})"
  proof(cases "dist_lookup dm y = \<infinity>")
    case True
    hence "y \<notin> front_set rs"
      using y(3)
      by auto
    note push = front_push_props[OF _ y(2) this]
    show ?thesis
      using assms(1) y True push
      by (auto simp: discover_def discover_inv_def acc dist_map.fixed_univ_map_upd
                     dist_map.fixed_univ_map_upd_invar assms(2) split: if_splits)
  next
    case False
    show ?thesis
      using assms(1) y False
      by (auto simp: discover_def discover_inv_def acc split: if_splits)
  qed
  thus "discover_inv d base (discover d y acc)"
    "front_set (fst (discover d y acc)) =
       front_set (fst acc) \<union> (if base y = \<infinity> then {y} else {})"
    by simp_all
qed

lemma discover_foldl:
  "\<lbrakk>discover_inv d base acc; set ys \<subseteq> R\<rbrakk> \<Longrightarrow>
     discover_inv d base (foldl (\<lambda>acc r. discover d r acc) acc ys) \<and>
     front_set (fst (foldl (\<lambda>acc r. discover d r acc) acc ys)) =
       front_set (fst acc) \<union> {y\<in>set ys. base y = \<infinity>}"
proof(induction ys arbitrary: acc)
  case (Cons y ys)
  have "y \<in> R" "set ys \<subseteq> R"
    using Cons.prems(2)
    by auto
  note step = discover_props[OF Cons.prems(1) \<open>y \<in> R\<close>]
  have "discover_inv d base (foldl (\<lambda>acc r. discover d r acc) (discover d y acc) ys) \<and>
        front_set (fst (foldl (\<lambda>acc r. discover d r acc) (discover d y acc) ys)) =
          front_set (fst (discover d y acc)) \<union> {y\<in>set ys. base y = \<infinity>}"
    using Cons.IH[OF step(1) \<open>set ys \<subseteq> R\<close>] .
  thus ?case
    using step(2)
    by (auto split: if_splits)
qed simp

lemma left_step_foldl:
  "\<lbrakk>discover_inv d base acc; set ls \<subseteq> L\<rbrakk> \<Longrightarrow>
     discover_inv d base (foldl (\<lambda>acc l. nbs_fold adj l (discover d) acc) acc ls) \<and>
     front_set (fst (foldl (\<lambda>acc l. nbs_fold adj l (discover d) acc) acc ls)) =
       front_set (fst acc) \<union> {r. \<exists>l\<in>set ls. r \<in> nbs_abstract adj l \<and> base r = \<infinity>}"
proof(induction ls arbitrary: acc)
  case (Cons l ls)
  have "l \<in> nbs_K" "set ls \<subseteq> L"
    using Cons.prems(2) input_props_vertices(1)
    by auto
  then obtain xs where xs: "set xs = nbs_abstract adj l"
    "\<forall>f acc. nbs_fold adj l f acc = foldl (\<lambda>acc x. f x acc) acc xs"
    using nbs.idx_fold[OF input_props(1)]
    by blast
  have "set xs \<subseteq> R"
    using xs(1) Cons.prems(2)
    by auto
  note step = discover_foldl[OF Cons.prems(1) this]
  have fold_l: "nbs_fold adj l (discover d) acc = foldl (\<lambda>acc x. discover d x acc) acc xs"
    using xs(2)
    by blast
  have "discover_inv d base
          (foldl (\<lambda>acc l. nbs_fold adj l (discover d) acc) (nbs_fold adj l (discover d) acc) ls) \<and>
        front_set (fst (foldl (\<lambda>acc l. nbs_fold adj l (discover d) acc)
                            (nbs_fold adj l (discover d) acc) ls)) =
          front_set (fst (nbs_fold adj l (discover d) acc)) \<union>
          {r. \<exists>l\<in>set ls. r \<in> nbs_abstract adj l \<and> base r = \<infinity>}"
    using Cons.IH[OF _ \<open>set ls \<subseteq> L\<close>] step
    by (simp add: fold_l)
  thus ?case
    using step xs(1)
    by (auto simp: fold_l)
qed simp

lemma left_step_props:
  assumes "dist_invar dm" "front_invar ls" "front_set ls \<subseteq> L"
  shows "dist_invar (snd (left_step ls dm d))"
    "\<forall>v\<in>L \<union> R. dist_lookup (snd (left_step ls dm d)) v =
       (if v \<in> front_set (fst (left_step ls dm d)) then enat (Suc d) else dist_lookup dm v)"
    "front_set (fst (left_step ls dm d)) \<subseteq> R"
    "front_set (fst (left_step ls dm d)) =
       {r. \<exists>l\<in>front_set ls. r \<in> nbs_abstract adj l \<and> dist_lookup dm r = \<infinity>}"
    "front_invar (fst (left_step ls dm d))"
proof-
  obtain xs where xs: "set xs = front_set ls"
    "left_step ls dm d = foldl (\<lambda>acc l. nbs_fold adj l (discover d) acc) (front_empty, dm) xs"
    using front_iterations(3)[OF assms(2)]
    by (auto simp: left_step_def)
  have init: "discover_inv d (dist_lookup dm) (front_empty, dm)"
    using assms(1)
    by (simp add: discover_inv_def)
  have "set xs \<subseteq> L"
    using xs(1) assms(3)
    by simp
  note props = left_step_foldl[OF init this, folded xs(2), unfolded xs(1)]
  show "dist_invar (snd (left_step ls dm d))"
    "\<forall>v\<in>L \<union> R. dist_lookup (snd (left_step ls dm d)) v =
       (if v \<in> front_set (fst (left_step ls dm d)) then enat (Suc d) else dist_lookup dm v)"
    "front_set (fst (left_step ls dm d)) \<subseteq> R"
    "front_invar (fst (left_step ls dm d))"
    using conjunct1[OF props]
    unfolding discover_inv_def
    by blast+
  show "front_set (fst (left_step ls dm d)) =
       {r. \<exists>l\<in>front_set ls. r \<in> nbs_abstract adj l \<and> dist_lookup dm r = \<infinity>}"
    using conjunct2[OF props]
    by simp
qed

subsubsection \<open>The half-steps advance the search by one level\<close>

lemma enat_le_plus_one: "(x::enat) \<le> x + 1"
  by (cases x) auto

text \<open>The unmatched half-step from the left vertices of level @{term d}. The matched edges of
  these vertices lead to discovered vertices, so the half-step discovers what a scan of the
  unmatched edges, i.e.\ the edges of @{term alt_graph}, would discover.\<close>

lemma left_level_step:
  assumes "dist_invar dm" "front_set ls \<subseteq> L" "front_set ls = {v. alt_dist v = enat d}"
    "dists_exact d dm" "front_invar ls"
  shows "front_set (fst (left_step ls dm d)) =
           {r. \<exists>l\<in>front_set ls. (l, r) \<in> alt_graph \<and> dist_lookup dm r = \<infinity>}"
    "front_set (fst (left_step ls dm d)) = {v. alt_dist v = enat (Suc d)}"
    "front_set (fst (left_step ls dm d)) \<subseteq> R"
    "dist_invar (snd (left_step ls dm d))"
    "dists_exact (Suc d) (snd (left_step ls dm d))"
    "front_invar (fst (left_step ls dm d))"
proof-
  have mate_seen: "dist_lookup dm (mate l) \<noteq> \<infinity>"
    if "l \<in> front_set ls" "mate l \<in> nbs_abstract adj l" for l
  proof-
    have "l \<in> L" "mate l \<in> R"
      using that assms(2)
      by auto
    hence "l \<notin> bfs_sources"
      using free_mate_not_right[of l]
      by (auto simp: bfs_sources_def)
    hence "alt_dist (mate l) + 1 = enat d"
      using alt_dist_left_parent(2)[OF \<open>l \<in> L\<close>] that(1) assms(3)
      by auto
    hence "alt_dist (mate l) \<le> enat d"
      using enat_le_plus_one[of "alt_dist (mate l)"]
      by simp
    thus ?thesis
      using assms(4) \<open>mate l \<in> R\<close>
      by (auto simp: dists_exact_def dest: enat_le_not_infinity)
  qed
  note scanned = left_step_props(4)[OF assms(1,5,2), of d]
  show frontier: "front_set (fst (left_step ls dm d)) =
           {r. \<exists>l\<in>front_set ls. (l, r) \<in> alt_graph \<and> dist_lookup dm r = \<infinity>}"
  proof(intro equalityI subsetI)
    fix r
    assume "r \<in> front_set (fst (left_step ls dm d))"
    then obtain l where "l \<in> front_set ls" "r \<in> nbs_abstract adj l" "dist_lookup dm r = \<infinity>"
      using scanned
      by auto
    moreover have "r \<noteq> mate l"
    proof
      assume "r = mate l"
      thus False
        using mate_seen[OF \<open>l \<in> front_set ls\<close>] \<open>r \<in> nbs_abstract adj l\<close> \<open>dist_lookup dm r = \<infinity>\<close>
        by simp
    qed
    moreover have "l \<in> L"
      using \<open>l \<in> front_set ls\<close> assms(2)
      by auto
    ultimately have "(l, r) \<in> alt_graph"
      by (simp add: alt_graph_iff)
    thus "r \<in> {r. \<exists>l\<in>front_set ls. (l, r) \<in> alt_graph \<and> dist_lookup dm r = \<infinity>}"
      using \<open>l \<in> front_set ls\<close> \<open>dist_lookup dm r = \<infinity>\<close>
      by blast
  next
    fix r
    assume "r \<in> {r. \<exists>l\<in>front_set ls. (l, r) \<in> alt_graph \<and> dist_lookup dm r = \<infinity>}"
    then obtain l where "l \<in> front_set ls" "(l, r) \<in> alt_graph" "dist_lookup dm r = \<infinity>"
      by blast
    moreover hence "r \<in> nbs_abstract adj l"
      using assms(2) alt_graph_from_left
      by auto
    ultimately show "r \<in> front_set (fst (left_step ls dm d))"
      using scanned
      by blast
  qed
  have "{r. \<exists>l\<in>front_set ls. (l, r) \<in> alt_graph \<and> dist_lookup dm r = \<infinity>} =
        {v. alt_dist v = enat (Suc d)}"
  proof(intro equalityI subsetI, goal_cases)
    case (1 r)
    then obtain l where "l \<in> front_set ls" "(l, r) \<in> alt_graph" "dist_lookup dm r = \<infinity>"
      by auto
    moreover hence "r \<in> R"
      using assms(2)
      by (auto dest: alt_graph_from_left)
    moreover have "alt_dist l = enat d"
      using \<open>l \<in> front_set ls\<close> assms(3)
      by auto
    ultimately have "alt_dist r \<le> enat (Suc d)"
      using alt_dist_edge[of l r]
      by simp
    moreover have "\<not> alt_dist r \<le> enat d"
    proof
      assume "alt_dist r \<le> enat d"
      moreover hence "dist_lookup dm r = alt_dist r"
        using assms(4) \<open>r \<in> R\<close>
        by (auto simp: dists_exact_def)
      ultimately show False
        using \<open>dist_lookup dm r = \<infinity>\<close> enat_le_not_infinity
        by auto
    qed
    ultimately show ?case
      using enat_next
      by auto
  next
    case (2 v)
    hence "v \<notin> bfs_sources" "alt_dist v \<noteq> \<infinity>"
      using alt_dist_sources[of v]
      by auto
    then obtain w where "alt_dist w + 1 = alt_dist v" "(w, v) \<in> alt_graph"
      by (rule alt_dist_parent)
    moreover hence "w \<in> front_set ls"
      using 2 assms(3)
      by auto
    moreover have "v \<in> L \<union> R"
      using 2 alt_dist_finite
      by fastforce
    ultimately show ?case
      using 2 assms(4)
      by (auto simp: dists_exact_def)
  qed
  thus "front_set (fst (left_step ls dm d)) = {v. alt_dist v = enat (Suc d)}"
    using frontier
    by simp
  show "front_set (fst (left_step ls dm d)) \<subseteq> R" "dist_invar (snd (left_step ls dm d))"
    "front_invar (fst (left_step ls dm d))"
    using left_step_props[OF assms(1,5,2)]
    by auto
  show "dists_exact (Suc d) (snd (left_step ls dm d))"
    using left_step_props(2)[OF assms(1,5,2), of d] assms(4)
          \<open>front_set (fst (left_step ls dm d)) = {v. alt_dist v = enat (Suc d)}\<close>
    by (auto simp: dists_exact_def dest: enat_next)
qed

text \<open>The matched half-step from the right vertices of level @{term d}, none of which is free.\<close>

lemma right_level_step:
  assumes "front_set rs \<subseteq> R" "front_set rs = {v. alt_dist v = enat d}" "\<not> snd (right_step rs)"
    "front_invar rs"
  shows "front_set (fst (right_step rs)) = {v. alt_dist v = enat (Suc d)}"
    "front_set (fst (right_step rs)) \<subseteq> L"
    "front_invar (fst (right_step rs))"
proof-
  show "front_invar (fst (right_step rs))"
    using right_step_props(3)[OF assms(4,1)] .
  have matched: "\<And>r. r \<in> front_set rs \<Longrightarrow> \<not> free_vertex r"
    using assms(3) right_step_props(2)[OF assms(4,1)]
    by auto
  have "{mate r | r. r \<in> front_set rs \<and> \<not> free_vertex r} = mate ` front_set rs"
    using matched
    by blast
  hence mates: "front_set (fst (right_step rs)) = mate ` front_set rs"
    by (simp add: right_step_props(1)[OF assms(4,1)])
  thus "front_set (fst (right_step rs)) \<subseteq> L"
    using assms(1) mate_props(5) matched
    by auto
  have "mate ` front_set rs = {v. alt_dist v = enat (Suc d)}"
  proof(intro equalityI subsetI, goal_cases)
    case (1 l)
    then obtain r where r: "r \<in> front_set rs" "l = mate r"
      by auto
    hence "(r, l) \<in> alt_graph" "r \<in> R" "\<not> free_vertex r" "l \<in> L"
      using assms(1) matched mate_props(5)
      by (auto simp: alt_graph_iff)
    hence "alt_dist l \<le> enat (Suc d)"
      using alt_dist_edge[of r l] r(1) assms(2)
      by auto
    moreover have "\<not> alt_dist l \<le> enat d"
    proof
      assume "alt_dist l \<le> enat d"
      moreover have "mate l = r"
        using r mate_props(1) \<open>\<not> free_vertex r\<close>
        by auto
      hence "l \<notin> bfs_sources"
        using \<open>r \<in> R\<close> free_mate_not_right[of l]
        by (auto simp: bfs_sources_def)
      ultimately have "alt_dist r + 1 \<le> enat d"
        using alt_dist_left_parent(2)[OF \<open>l \<in> L\<close>] \<open>mate l = r\<close>
        by (fastforce dest: enat_le_not_infinity)
      thus False
        using r(1) assms(2)
        by auto
    qed
    ultimately show ?case
      using enat_next
      by auto
  next
    case (2 v)
    hence "v \<notin> bfs_sources" "alt_dist v \<noteq> \<infinity>"
      using alt_dist_sources[of v]
      by auto
    then obtain w where "alt_dist w + 1 = alt_dist v" "(w, v) \<in> alt_graph"
      by (rule alt_dist_parent)
    moreover hence "w \<in> front_set rs"
      using 2 assms(2)
      by auto
    ultimately show ?case
      using assms(1) alt_graph_from_right
      by fastforce
  qed
  thus "front_set (fst (right_step rs)) = {v. alt_dist v = enat (Suc d)}"
    using mates
    by simp
qed

lemma set_level_dists:
  assumes "dist_invar dm" "dists_exact d dm" "front_set ls \<subseteq> L"
    "front_set ls = {v. alt_dist v = enat (Suc d)}" "front_invar ls"
  shows "dist_invar (set_dists ls (enat (Suc d)) dm)" "dists_exact (Suc d) (set_dists ls (enat (Suc d)) dm)"
proof-
  have "front_set ls \<subseteq> dist_K"
    using assms(3) input_props_vertices(2)
    by auto
  note sd = set_dists_props[OF assms(1,5) this, of "enat (Suc d)"]
  show "dist_invar (set_dists ls (enat (Suc d)) dm)"
    using sd
    by simp
  show "dists_exact (Suc d) (set_dists ls (enat (Suc d)) dm)"
    unfolding dists_exact_def
  proof
    fix v
    assume "v \<in> L \<union> R"
    show "dist_lookup (set_dists ls (enat (Suc d)) dm) v =
            (if alt_dist v \<le> enat (Suc d) then alt_dist v else \<infinity>)"
    proof(cases "alt_dist v = enat (Suc d)")
      case True
      thus ?thesis
        using sd assms(4)
        by simp
    next
      case False
      thus ?thesis
        using sd assms(2,4) \<open>v \<in> L \<union> R\<close> enat_next[of "alt_dist v" d]
        by (auto simp: dists_exact_def)
    qed
  qed
qed

text \<open>The effect of a round of the search.\<close>

lemma upd1_props:
  assumes "Hopcroft_Karp_BFS_call_1_conds bfs_state" "invar_1 bfs_state" "invar_dists bfs_state"
    "invar_frontier bfs_state"
  shows "level (Hopcroft_Karp_BFS_upd1 bfs_state) = Suc (Suc (level bfs_state))"
    "free_level (Hopcroft_Karp_BFS_upd1 bfs_state) = free_level bfs_state"
    "front_set (fst (right_step (frontier bfs_state))) = {v. alt_dist v = enat (Suc (level bfs_state))}"
    "front_set (frontier (Hopcroft_Karp_BFS_upd1 bfs_state)) =
       {v. alt_dist v = enat (Suc (Suc (level bfs_state)))}"
    "front_set (frontier (Hopcroft_Karp_BFS_upd1 bfs_state)) \<subseteq> R"
    "dist_invar (dists (Hopcroft_Karp_BFS_upd1 bfs_state))"
    "dists_exact (Suc (Suc (level bfs_state))) (dists (Hopcroft_Karp_BFS_upd1 bfs_state))"
    "front_invar (frontier (Hopcroft_Karp_BFS_upd1 bfs_state))"
proof-
  define ls where "ls = fst (right_step (frontier bfs_state))"
  define dm where "dm = set_dists ls (enat (Suc (level bfs_state))) (dists bfs_state)"
  have ls: "front_set ls = {v. alt_dist v = enat (Suc (level bfs_state))}" "front_set ls \<subseteq> L"
    "front_invar ls"
    using right_level_step[of "frontier bfs_state" "level bfs_state"] assms
    by (auto elim!: call_cond_elims simp: invar_1_def invar_frontier_def ls_def)
  have dm: "dist_invar dm" "dists_exact (Suc (level bfs_state)) dm"
    using set_level_dists[of "dists bfs_state" "level bfs_state" ls] ls assms(2,3)
    by (auto simp: invar_1_def invar_dists_def dm_def)
  have upd1: "Hopcroft_Karp_BFS_upd1 bfs_state =
    bfs_state \<lparr>frontier := fst (left_step ls dm (Suc (level bfs_state))),
               dists := snd (left_step ls dm (Suc (level bfs_state))),
               level := Suc (Suc (level bfs_state))\<rparr>"
    by (simp add: Hopcroft_Karp_BFS_upd1_def Let_def ls_def dm_def)
  show "level (Hopcroft_Karp_BFS_upd1 bfs_state) = Suc (Suc (level bfs_state))"
    "free_level (Hopcroft_Karp_BFS_upd1 bfs_state) = free_level bfs_state"
    "front_set (fst (right_step (frontier bfs_state))) = {v. alt_dist v = enat (Suc (level bfs_state))}"
    using ls
    by (simp_all add: upd1 ls_def)
  show "front_set (frontier (Hopcroft_Karp_BFS_upd1 bfs_state)) =
       {v. alt_dist v = enat (Suc (Suc (level bfs_state)))}"
    "front_set (frontier (Hopcroft_Karp_BFS_upd1 bfs_state)) \<subseteq> R"
    "dist_invar (dists (Hopcroft_Karp_BFS_upd1 bfs_state))"
    "dists_exact (Suc (Suc (level bfs_state))) (dists (Hopcroft_Karp_BFS_upd1 bfs_state))"
    "front_invar (frontier (Hopcroft_Karp_BFS_upd1 bfs_state))"
    using left_level_step[OF dm(1) ls(2,1) dm(2) ls(3)]
    by (simp_all add: upd1)
qed

subsubsection \<open>The representation invariant\<close>

lemma invar_1_props[invar_props_elims]:
  "invar_1 bfs_state \<Longrightarrow>
     (\<lbrakk>dist_invar (dists bfs_state); front_invar (frontier bfs_state);
       front_set (frontier bfs_state) \<subseteq> R\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_1_def)

lemma invar_1_intro[invar_props_intros]:
  "\<lbrakk>dist_invar (dists bfs_state); front_invar (frontier bfs_state);
    front_set (frontier bfs_state) \<subseteq> R\<rbrakk> \<Longrightarrow> invar_1 bfs_state"
  by (auto simp: invar_1_def)

lemma invar_1_holds_upd1[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_BFS_call_1_conds bfs_state; invar_1 bfs_state; invar_dists bfs_state;
    invar_frontier bfs_state\<rbrakk> \<Longrightarrow> invar_1 (Hopcroft_Karp_BFS_upd1 bfs_state)"
  using upd1_props(5,6,8)[of bfs_state]
  by (simp add: invar_1_def)

lemma invar_1_holds_ret_1:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_1_conds bfs_state; invar_1 bfs_state\<rbrakk> \<Longrightarrow>
     invar_1 (Hopcroft_Karp_BFS_ret1 bfs_state)"
  by simp

lemma invar_1_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_2_conds bfs_state; invar_1 bfs_state\<rbrakk> \<Longrightarrow>
     invar_1 (Hopcroft_Karp_BFS_ret2 bfs_state)"
  by (auto simp: Hopcroft_Karp_BFS_ret2_def invar_1_def)

subsubsection \<open>The distances are exact up to the current level\<close>

lemma invar_dists_props[invar_props_elims]:
  "invar_dists bfs_state \<Longrightarrow> (\<lbrakk>dists_exact (level bfs_state) (dists bfs_state)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_dists_def)

lemma invar_dists_intro[invar_props_intros]:
  "\<lbrakk>dists_exact (level bfs_state) (dists bfs_state)\<rbrakk> \<Longrightarrow> invar_dists bfs_state"
  by (auto simp: invar_dists_def)

lemma invar_dists_holds_upd1[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_BFS_call_1_conds bfs_state; invar_1 bfs_state; invar_dists bfs_state;
    invar_frontier bfs_state\<rbrakk> \<Longrightarrow> invar_dists (Hopcroft_Karp_BFS_upd1 bfs_state)"
  by (simp add: invar_dists_def upd1_props)

lemma invar_dists_holds_ret_1:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_1_conds bfs_state; invar_dists bfs_state\<rbrakk> \<Longrightarrow>
     invar_dists (Hopcroft_Karp_BFS_ret1 bfs_state)"
  by simp

lemma invar_dists_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_2_conds bfs_state; invar_dists bfs_state\<rbrakk> \<Longrightarrow>
     invar_dists (Hopcroft_Karp_BFS_ret2 bfs_state)"
  by (auto simp: Hopcroft_Karp_BFS_ret2_def invar_dists_def)

subsubsection \<open>The frontier is the current level\<close>

lemma invar_frontier_props[invar_props_elims]:
  "invar_frontier bfs_state \<Longrightarrow>
     (\<lbrakk>front_set (frontier bfs_state) = {v. alt_dist v = enat (level bfs_state)}\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_frontier_def)

lemma invar_frontier_intro[invar_props_intros]:
  "\<lbrakk>front_set (frontier bfs_state) = {v. alt_dist v = enat (level bfs_state)}\<rbrakk> \<Longrightarrow>
     invar_frontier bfs_state"
  by (auto simp: invar_frontier_def)

lemma invar_frontier_holds_upd1[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_BFS_call_1_conds bfs_state; invar_1 bfs_state; invar_dists bfs_state;
    invar_frontier bfs_state\<rbrakk> \<Longrightarrow> invar_frontier (Hopcroft_Karp_BFS_upd1 bfs_state)"
  by (simp add: invar_frontier_def upd1_props)

lemma invar_frontier_holds_ret_1:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_1_conds bfs_state; invar_frontier bfs_state\<rbrakk> \<Longrightarrow>
     invar_frontier (Hopcroft_Karp_BFS_ret1 bfs_state)"
  by simp

lemma invar_frontier_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_2_conds bfs_state; invar_frontier bfs_state\<rbrakk> \<Longrightarrow>
     invar_frontier (Hopcroft_Karp_BFS_ret2 bfs_state)"
  by (auto simp: Hopcroft_Karp_BFS_ret2_def invar_frontier_def)

subsubsection \<open>No free right vertex is closer than the current level\<close>

lemma invar_free_far_props[invar_props_elims]:
  "invar_free_far bfs_state \<Longrightarrow>
     (\<lbrakk>\<forall>r\<in>R. free_vertex r \<longrightarrow> enat (level bfs_state) \<le> alt_dist r\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_free_far_def)

lemma invar_free_far_intro[invar_props_intros]:
  "\<lbrakk>\<forall>r\<in>R. free_vertex r \<longrightarrow> enat (level bfs_state) \<le> alt_dist r\<rbrakk> \<Longrightarrow> invar_free_far bfs_state"
  by (auto simp: invar_free_far_def)

text \<open>The round continues only if no free right vertex is at the current level, and the next
  level consists of left vertices.\<close>

lemma invar_free_far_holds_upd1[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_BFS_call_1_conds bfs_state; invar_1 bfs_state; invar_dists bfs_state;
    invar_frontier bfs_state; invar_free_far bfs_state\<rbrakk> \<Longrightarrow>
     invar_free_far (Hopcroft_Karp_BFS_upd1 bfs_state)"
proof(rule invar_props_intros, intro ballI impI, goal_cases)
  case (1 r)
  have f: "front_invar (frontier bfs_state)" "front_set (frontier bfs_state) \<subseteq> R"
    using 1(2)
    by (auto elim!: invar_props_elims)
  have "alt_dist r \<noteq> enat (level bfs_state)"
    using 1 right_step_props(2)[OF f]
    by (auto elim!: call_cond_elims invar_props_elims)
  moreover have "alt_dist r \<noteq> enat (Suc (level bfs_state))"
    using 1 f upd1_props(3)[of bfs_state] right_level_step(2)[of "frontier bfs_state"]
    by (fastforce elim!: call_cond_elims invar_props_elims)
  ultimately show ?case
    using 1 upd1_props(1)[of bfs_state] enat_skip_two
    by (auto elim!: invar_props_elims)
qed

lemma invar_free_far_holds_ret_1:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_1_conds bfs_state; invar_free_far bfs_state\<rbrakk> \<Longrightarrow>
     invar_free_far (Hopcroft_Karp_BFS_ret1 bfs_state)"
  by simp

lemma invar_free_far_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_2_conds bfs_state; invar_free_far bfs_state\<rbrakk> \<Longrightarrow>
     invar_free_far (Hopcroft_Karp_BFS_ret2 bfs_state)"
  by (auto simp: Hopcroft_Karp_BFS_ret2_def invar_free_far_def)

subsubsection \<open>The invariants hold for the whole search\<close>

lemma invar_1_holds[invar_holds_intros]:
  assumes "Hopcroft_Karp_BFS_dom bfs_state" "invar_1 bfs_state" "invar_dists bfs_state"
    "invar_frontier bfs_state"
  shows "invar_1 (Hopcroft_Karp_BFS bfs_state)"
  using assms(2-)
proof(induction rule: Hopcroft_Karp_BFS_induct[OF assms(1)])
  case IH: (1 bfs_state)
  show ?case
    apply(rule Hopcroft_Karp_BFS_cases[where bfs_state = bfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: Hopcroft_Karp_BFS_simps[OF IH(1)])
qed

lemma invar_dists_holds[invar_holds_intros]:
  assumes "Hopcroft_Karp_BFS_dom bfs_state" "invar_1 bfs_state" "invar_dists bfs_state"
    "invar_frontier bfs_state"
  shows "invar_dists (Hopcroft_Karp_BFS bfs_state)"
  using assms(2-)
proof(induction rule: Hopcroft_Karp_BFS_induct[OF assms(1)])
  case IH: (1 bfs_state)
  show ?case
    apply(rule Hopcroft_Karp_BFS_cases[where bfs_state = bfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: Hopcroft_Karp_BFS_simps[OF IH(1)])
qed

lemma invar_frontier_holds[invar_holds_intros]:
  assumes "Hopcroft_Karp_BFS_dom bfs_state" "invar_1 bfs_state" "invar_dists bfs_state"
    "invar_frontier bfs_state"
  shows "invar_frontier (Hopcroft_Karp_BFS bfs_state)"
  using assms(2-)
proof(induction rule: Hopcroft_Karp_BFS_induct[OF assms(1)])
  case IH: (1 bfs_state)
  show ?case
    apply(rule Hopcroft_Karp_BFS_cases[where bfs_state = bfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: Hopcroft_Karp_BFS_simps[OF IH(1)])
qed

lemma invar_free_far_holds[invar_holds_intros]:
  assumes "Hopcroft_Karp_BFS_dom bfs_state" "invar_1 bfs_state" "invar_dists bfs_state"
    "invar_frontier bfs_state" "invar_free_far bfs_state"
  shows "invar_free_far (Hopcroft_Karp_BFS bfs_state)"
  using assms(2-)
proof(induction rule: Hopcroft_Karp_BFS_induct[OF assms(1)])
  case IH: (1 bfs_state)
  show ?case
    apply(rule Hopcroft_Karp_BFS_cases[where bfs_state = bfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: Hopcroft_Karp_BFS_simps[OF IH(1)])
qed

subsubsection \<open>Termination\<close>

named_theorems termination_intros

lemma in_prod_relI[intro!,termination_intros]:
  "\<lbrakk>f1 a = f1 a'; (a, a') \<in> f2 <*mlex*> r\<rbrakk> \<Longrightarrow> (a,a') \<in> (f1 <*mlex*> f2 <*mlex*> r)"
  by (simp add: mlex_iff)+

lemma undiscovered_left:
  "dists_exact d dm \<Longrightarrow> {l \<in> L. dist_lookup dm l = \<infinity>} = {l \<in> L. \<not> alt_dist l \<le> enat d}"
  by (auto simp: dists_exact_def dest: enat_le_not_infinity)

text \<open>A round discovers new left vertices, or it is the last round, after which the frontier is
  empty.\<close>

lemma call_1_terminates[termination_intros]:
  assumes "Hopcroft_Karp_BFS_call_1_conds bfs_state" "invar_1 bfs_state" "invar_dists bfs_state"
    "invar_frontier bfs_state"
  shows "(Hopcroft_Karp_BFS_upd1 bfs_state, bfs_state) \<in> Hopcroft_Karp_BFS_term_rel'"
proof-
  let ?d = "level bfs_state"
  have measure_1:
    "call_1_measure_1 bfs_state = card {l \<in> L. \<not> alt_dist l \<le> enat ?d}"
    "call_1_measure_1 (Hopcroft_Karp_BFS_upd1 bfs_state) = card {l \<in> L. \<not> alt_dist l \<le> enat (Suc (Suc ?d))}"
    using assms(3) upd1_props(7)[OF assms]
    by (auto simp: call_1_measure_1_def undiscovered_left invar_dists_def)
  have subset: "{l \<in> L. \<not> alt_dist l \<le> enat (Suc (Suc ?d))} \<subseteq> {l \<in> L. \<not> alt_dist l \<le> enat ?d}"
    by (auto intro: order.trans)
  show ?thesis
  proof(cases "\<exists>v. alt_dist v = enat (Suc ?d)")
    case True
    then obtain l where "alt_dist l = enat (Suc ?d)"
      by blast
    moreover hence "l \<in> L"
      using upd1_props(3)[OF assms] right_level_step(2)[of "frontier bfs_state"] assms
      by (fastforce elim!: call_cond_elims invar_props_elims)
    ultimately have "{l \<in> L. \<not> alt_dist l \<le> enat (Suc (Suc ?d))} \<subset> {l \<in> L. \<not> alt_dist l \<le> enat ?d}"
      using subset
      by force
    hence "call_1_measure_1 (Hopcroft_Karp_BFS_upd1 bfs_state) < call_1_measure_1 bfs_state"
      by (simp add: measure_1 psubset_card_mono)
    thus ?thesis
      by (simp add: Hopcroft_Karp_BFS_term_rel'_def mlex_less)
  next
    case False
    hence "\<nexists>v. alt_dist v = enat (Suc (Suc ?d))"
      using alt_dist_levels[of _ "Suc (Suc ?d)" "Suc ?d"]
      by auto
    hence "front_set (frontier (Hopcroft_Karp_BFS_upd1 bfs_state)) = {}"
      using upd1_props(4)[OF assms]
      by auto
    moreover have "front_set (frontier bfs_state) \<noteq> {}" "finite (front_set (frontier bfs_state))"
      using assms(1,2) front_is_empty front_finite
      by (auto elim!: call_cond_elims invar_props_elims)
    moreover have "{l \<in> L. \<not> alt_dist l \<le> enat (Suc (Suc ?d))} = {l \<in> L. \<not> alt_dist l \<le> enat ?d}"
    proof(intro equalityI subset subsetI)
      fix l
      assume "l \<in> {l \<in> L. \<not> alt_dist l \<le> enat ?d}"
      thus "l \<in> {l \<in> L. \<not> alt_dist l \<le> enat (Suc (Suc ?d))}"
        using False \<open>\<nexists>v. alt_dist v = enat (Suc (Suc ?d))\<close> enat_skip_two[of ?d "alt_dist l"]
        by auto
    qed
    ultimately have "call_1_measure_1 (Hopcroft_Karp_BFS_upd1 bfs_state) = call_1_measure_1 bfs_state"
      "call_1_measure_2 (Hopcroft_Karp_BFS_upd1 bfs_state) < call_1_measure_2 bfs_state"
      using measure_1
      by (auto simp: call_1_measure_2_def card_gt_0_iff)
    thus ?thesis
      by (simp add: Hopcroft_Karp_BFS_term_rel'_def mlex_iff)
  qed
qed

lemma wf_term_rel: "wf Hopcroft_Karp_BFS_term_rel'"
  by (auto simp: wf_mlex Hopcroft_Karp_BFS_term_rel'_def)

lemma Hopcroft_Karp_BFS_terminates[termination_intros]:
  assumes "invar_1 bfs_state" "invar_dists bfs_state" "invar_frontier bfs_state"
  shows "Hopcroft_Karp_BFS_dom bfs_state"
  using wf_term_rel assms
proof(induction rule: wf_induct_rule)
  case (less x)
  show ?case
    by (rule Hopcroft_Karp_BFS_domintros) (auto intro!: invar_holds_intros less call_1_terminates)
qed

subsubsection \<open>Final correctness\<close>

text \<open>When the frontier is empty, no vertex is beyond the current level, so all distances are
  exact, and no free right vertex is reachable.\<close>

lemma Hopcroft_Karp_BFS_correct_ret_1:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_1_conds bfs_state; invar_1 bfs_state; invar_dists bfs_state;
    invar_frontier bfs_state; invar_free_far bfs_state; free_level bfs_state = None\<rbrakk> \<Longrightarrow>
     result_correct (Hopcroft_Karp_BFS_ret1 bfs_state)"
proof(goal_cases)
  case 1
  have empty: "front_set (frontier bfs_state) = {}"
    using 1(1,2) front_is_empty
    by (auto elim!: call_cond_elims invar_props_elims)
  have far: "alt_dist v = \<infinity>" if v_far: "\<not> alt_dist v \<le> enat (level bfs_state)" for v
  proof(rule ccontr)
    assume "alt_dist v \<noteq> \<infinity>"
    then obtain n where "alt_dist v = enat n" "level bfs_state \<le> n"
      using v_far
      by (cases "alt_dist v") auto
    then obtain w where "alt_dist w = enat (level bfs_state)"
      using alt_dist_levels
      by blast
    thus False
      using 1 empty
      by (auto elim!: invar_props_elims)
  qed
  show ?case
  proof-
    have "\<forall>v\<in>L \<union> R. dist_lookup (dists bfs_state) v = alt_dist v"
    proof
      fix v
      assume "v \<in> L \<union> R"
      thus "dist_lookup (dists bfs_state) v = alt_dist v"
        using 1 far[of v]
        by (cases "alt_dist v \<le> enat (level bfs_state)") (auto simp: invar_dists_def dists_exact_def)
    qed
    moreover have "\<forall>r\<in>R. free_vertex r \<longrightarrow> alt_dist r = \<infinity>"
    proof(intro ballI impI)
      fix r
      assume "r \<in> R" "free_vertex r"
      hence "enat (level bfs_state) \<le> alt_dist r"
        using 1
        by (auto elim!: invar_props_elims)
      moreover have "alt_dist r \<noteq> enat (level bfs_state)"
        using 1 empty
        by (auto elim!: invar_props_elims)
      ultimately show "alt_dist r = \<infinity>"
        using far[of r]
        by auto
    qed
    ultimately show ?thesis
      using 1
      by (simp add: result_correct_def)
  qed
qed

text \<open>When a free right vertex is in the frontier, its level is the level of the nearest free
  right vertices.\<close>

lemma Hopcroft_Karp_BFS_correct_ret_2:
  "\<lbrakk>Hopcroft_Karp_BFS_ret_2_conds bfs_state; invar_1 bfs_state; invar_dists bfs_state;
    invar_frontier bfs_state; invar_free_far bfs_state\<rbrakk> \<Longrightarrow>
     result_correct (Hopcroft_Karp_BFS_ret2 bfs_state)"
proof(goal_cases)
  case 1
  have f: "front_invar (frontier bfs_state)" "front_set (frontier bfs_state) \<subseteq> R"
    using 1(2)
    by (auto elim!: invar_props_elims)
  show ?case
    using 1 right_step_props(2)[OF f]
    by (fastforce elim!: call_cond_elims invar_props_elims
                  simp: result_correct_def Hopcroft_Karp_BFS_ret2_def)
qed

lemma result_correct_holds:
  assumes "Hopcroft_Karp_BFS_dom bfs_state" "invar_1 bfs_state" "invar_dists bfs_state"
    "invar_frontier bfs_state" "invar_free_far bfs_state" "free_level bfs_state = None"
  shows "result_correct (Hopcroft_Karp_BFS bfs_state)"
  using assms(2-)
proof(induction rule: Hopcroft_Karp_BFS_induct[OF assms(1)])
  case IH: (1 bfs_state)
  show ?case
  proof(rule Hopcroft_Karp_BFS_cases[where bfs_state = bfs_state])
    assume "Hopcroft_Karp_BFS_call_1_conds bfs_state"
    thus ?thesis
      using IH(3-)
      by (auto intro!: IH(2) invar_holds_intros simp: Hopcroft_Karp_BFS_simps[OF IH(1)] upd1_props(2))
  next
    assume "Hopcroft_Karp_BFS_ret_1_conds bfs_state"
    thus ?thesis
      using IH(3-)
      by (simp add: Hopcroft_Karp_BFS_simps[OF IH(1)] Hopcroft_Karp_BFS_correct_ret_1)
  next
    assume "Hopcroft_Karp_BFS_ret_2_conds bfs_state"
    thus ?thesis
      using IH(3-)
      by (simp add: Hopcroft_Karp_BFS_simps[OF IH(1)] Hopcroft_Karp_BFS_correct_ret_2)
  qed
qed

text \<open>Initially, the free left vertices are the level \<open>0\<close>, and the first unmatched half-step
  discovers the level \<open>1\<close>.\<close>

lemma initial_state_props[invar_holds_intros, termination_intros]:
  "invar_1 initial_state" "invar_dists initial_state" "invar_frontier initial_state"
  "invar_free_far initial_state" "free_level initial_state = None"
  "Hopcroft_Karp_BFS_dom initial_state"
proof-
  define srcs where "srcs = bfs_sources_set"
  define dm where "dm = set_dists srcs 0 dist_init"
  have "front_invar srcs" "front_set srcs = bfs_sources"
    using bfs_sources_set
    by (simp_all add: srcs_def)
  moreover have "bfs_sources = {v. alt_dist v = enat 0}"
    using alt_dist_sources alt_dist_zero
    by (auto simp: zero_enat_def[symmetric])
  ultimately have srcs: "front_set srcs = {v. alt_dist v = enat 0}" "front_set srcs \<subseteq> L"
    "front_invar srcs"
    using bfs_sources_left
    by auto
  have "front_set srcs \<subseteq> dist_K"
    using srcs(2) input_props_vertices(2)
    by auto
  hence sd: "dist_invar dm"
    "\<And>v. dist_lookup dm v = (if v \<in> front_set srcs then 0 else dist_lookup dist_init v)"
    using set_dists_props[OF input_props(4) srcs(3), of 0]
    by (simp_all add: dm_def)
  have "dists_exact 0 dm"
    unfolding dists_exact_def
  proof
    fix v
    assume "v \<in> L \<union> R"
    thus "dist_lookup dm v = (if alt_dist v \<le> enat 0 then alt_dist v else \<infinity>)"
      using sd(2)[of v] srcs(1) input_props_vertices(3)
      by (cases "alt_dist v") (auto simp: zero_enat_def)
  qed
  note dm = sd(1) this
  have init: "initial_state =
    \<lparr>frontier = fst (left_step srcs dm 0), dists = snd (left_step srcs dm 0), level = Suc 0,
     free_level = None\<rparr>"
    by (simp add: initial_state_def Let_def srcs_def dm_def)
  note step = left_level_step[OF dm(1) srcs(2,1) dm(2) srcs(3)]
  show "invar_1 initial_state" "invar_dists initial_state" "invar_frontier initial_state"
    "free_level initial_state = None"
    using step
    by (auto simp: init invar_1_def invar_dists_def invar_frontier_def)
  show "invar_free_far initial_state"
  proof(intro invar_props_intros ballI impI)
    fix r
    assume "r \<in> R" "free_vertex r"
    hence "alt_dist r \<noteq> 0"
      using alt_dist_zero bfs_sources_left
      by fastforce
    thus "enat (level initial_state) \<le> alt_dist r"
      by (cases "alt_dist r") (auto simp: init zero_enat_def)
  qed
  thus "Hopcroft_Karp_BFS_dom initial_state"
    using step
    by (intro Hopcroft_Karp_BFS_terminates) (auto simp: init invar_1_def invar_dists_def invar_frontier_def)
qed

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_BFS_correct: "result_correct (Hopcroft_Karp_BFS initial_state)"
  by (intro result_correct_holds) (auto intro: invar_holds_intros)

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_BFS_correct_1:
  "free_level (Hopcroft_Karp_BFS initial_state) = None \<Longrightarrow>
     (\<forall>v\<in>L \<union> R. dist_lookup (dists (Hopcroft_Karp_BFS initial_state)) v = alt_dist v) \<and>
     (\<forall>r\<in>R. free_vertex r \<longrightarrow> alt_dist r = \<infinity>)"
  using Hopcroft_Karp_BFS_correct
  by (simp add: result_correct_def)

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_BFS_correct_2:
  "free_level (Hopcroft_Karp_BFS initial_state) = Some k \<Longrightarrow>
     dists_exact k (dists (Hopcroft_Karp_BFS initial_state)) \<and>
     (\<exists>r\<in>R. free_vertex r \<and> alt_dist r = enat k) \<and>
     (\<forall>r\<in>R. free_vertex r \<longrightarrow> enat k \<le> alt_dist r)"
  using Hopcroft_Karp_BFS_correct
  by (simp add: result_correct_def)

lemma Hopcroft_Karp_BFS_impl_to_Hopcroft_Karp_BFS:
  "Hopcroft_Karp_BFS_impl initial_state = Hopcroft_Karp_BFS initial_state"
  by (intro Hopcroft_Karp_BFS_impl_same initial_state_props)

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_BFS_run_impl_same: "Hopcroft_Karp_BFS_run_impl = Hopcroft_Karp_BFS_run"
  by (simp add: Hopcroft_Karp_BFS_run_impl_def Hopcroft_Karp_BFS_run_def
                Hopcroft_Karp_BFS_impl_to_Hopcroft_Karp_BFS)

end

declare eSuc_enat[symmetric, simp]

end
