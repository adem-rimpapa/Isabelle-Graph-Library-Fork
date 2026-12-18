theory Hopcroft_Karp_Matching_Theory
  imports "Basic_Matching.Berge"
begin

provenance ai

section \<open>Matching Theory for the Running Time of the Hopcroft-Karp Algorithm\<close>

text \<open>This theory proves the two results on matchings behind the bound on the number of phases
  of the Hopcroft-Karp algorithm. They do not depend on any algorithm.

  \<^item> If a matching @{term M'} has @{term s} edges more than a matching @{term M}, then there are
    @{term s} vertex-disjoint augmenting paths w.r.t.\ @{term M}
    (@{text disjoint_augmenting_paths}).
    So, if every augmenting path has at least @{term l} vertices, then
    \<open>(card M' - card M) * l \<le> card (Vs G)\<close> (@{text matching_gap_bound}).
  \<^item> The Hopcroft-Karp lemma: augmenting along a maximal list of vertex-disjoint shortest
    augmenting paths makes every augmenting path longer by at least two vertices
    (@{text Hopcroft_Karp_lemma}).

  The lengths of paths are counted in vertices, as in the contract of a phase.\<close>

provenance ai_human

subsection \<open>Augmenting along vertex-disjoint augmenting paths\<close>

lemma edges_of_path_disjoint:
  "\<lbrakk>e \<in> set (edges_of_path q); set p \<inter> set q = {}\<rbrakk> \<Longrightarrow> e \<notin> set (edges_of_path p)"
  using edges_of_path_Vs[of p] edges_of_path_Vs[of q]
  by (fastforce simp: Vs_def dest!: in_edges_of_path_split)

provenance ai

text \<open>Changing a matching on edges that do not touch a path does not change whether the path is
  augmenting.\<close>

lemma edges_of_path_notin:
  "\<lbrakk>e \<in> set (edges_of_path q); set q \<inter> Vs X = {}\<rbrakk> \<Longrightarrow> e \<notin> X"
  by (fastforce simp: Vs_def dest!: in_edges_of_path_split)

lemma alt_path_symm_diff_disjoint:
  "set q \<inter> Vs X = {} \<Longrightarrow> alt_path (M \<oplus> X) q \<longleftrightarrow> alt_path M q"
  by (intro alt_list_cong_eq) (auto simp: in_symmetric_diff_iff dest: edges_of_path_notin)

lemma Vs_symm_diff_disjoint:
  "\<lbrakk>set q \<inter> Vs X = {}; v \<in> set q\<rbrakk> \<Longrightarrow> v \<in> Vs (M \<oplus> X) \<longleftrightarrow> v \<in> Vs M"
  unfolding Vs_def symmetric_diff_def
  by blast

lemma matching_augmenting_path_symm_diff_disjoint:
  assumes "set q \<inter> Vs X = {}"
  shows "matching_augmenting_path (M \<oplus> X) q \<longleftrightarrow> matching_augmenting_path M q"
  using assms alt_path_symm_diff_disjoint[OF assms]
  by (cases q) (auto simp: matching_augmenting_path_def Vs_symm_diff_disjoint[OF assms])

lemma disjoint_Vs_edges_of_path:
  "set p \<inter> set q = {} \<Longrightarrow> set q \<inter> Vs (set (edges_of_path p)) = {}"
  using edges_of_path_Vs[of p]
  by auto

lemma augmenting_path_disjoint_preserved:
  "\<lbrakk>matching M; graph_augmenting_path G M p; graph_augmenting_path G M q; set p \<inter> set q = {}\<rbrakk>
   \<Longrightarrow> graph_augmenting_path G (M \<oplus> set (edges_of_path p)) q"
  by (auto simp: disjoint_Vs_edges_of_path matching_augmenting_path_symm_diff_disjoint)

subsection \<open>Augmenting along a list of vertex-disjoint augmenting paths\<close>

text \<open>Augmenting along one path adds its end points to the matched vertices and one edge to the
  matching.\<close>

lemma Vs_augment_path:
  "\<lbrakk>matching M; graph_augmenting_path G M p\<rbrakk> \<Longrightarrow>
   Vs (M \<oplus> set (edges_of_path p)) = Vs M \<union> {hd p, last p}"
  using aug_paths_are_even
  by (auto simp: rematch_atl_path_Vs_change matching_augmenting_path_def)

lemma augment_path:
  "\<lbrakk>graph_matching G M; finite M; graph_augmenting_path G M p\<rbrakk> \<Longrightarrow>
   graph_matching G (M \<oplus> set (edges_of_path p)) \<and> finite (M \<oplus> set (edges_of_path p)) \<and>
   card (M \<oplus> set (edges_of_path p)) = card M + 1"
  using Berge_2(1,3)[of M p G] new_matching_plus_one[of M p]
  by (simp add: finite_symm_diff)

subsection \<open>The edges of a list of paths\<close>

definition path_edges :: "'a list list \<Rightarrow> 'a set set" where
  "path_edges ps = (\<Union>p\<in>set ps. set (edges_of_path p))"

lemma path_edges_simps[simp]:
  "path_edges [] = {}"
  "path_edges (p # ps) = set (edges_of_path p) \<union> path_edges ps"
  by (auto simp: path_edges_def)

lemma path_edges_disjoint:
  "\<forall>q\<in>set ps. set p \<inter> set q = {} \<Longrightarrow> set (edges_of_path p) \<inter> path_edges ps = {}"
  using edges_of_path_disjoint
  by (fastforce simp: path_edges_def)

lemma Vs_path_edges: "Vs (path_edges ps) \<subseteq> (\<Union>p\<in>set ps. set p)"
  using edges_of_path_Vs
  by (fastforce simp: path_edges_def Vs_def)

lemma symm_diff_Un_disjoint: "A \<inter> B = {} \<Longrightarrow> M \<oplus> (A \<union> B) = M \<oplus> A \<oplus> B"
  by (auto simp: symmetric_diff_def)

lemma augment_disjoint_paths:
  "\<lbrakk>graph_matching G M; finite M; \<forall>p\<in>set ps. graph_augmenting_path G M p;
    sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps\<rbrakk> \<Longrightarrow>
   graph_matching G (M \<oplus> path_edges ps) \<and> finite (M \<oplus> path_edges ps) \<and>
   card (M \<oplus> path_edges ps) = card M + length ps \<and>
   Vs (M \<oplus> path_edges ps) = Vs M \<union> (\<Union>p\<in>set ps. {hd p, last p})"
proof(induction ps arbitrary: M)
  case (Cons p ps)
  have "graph_matching G (M \<oplus> set (edges_of_path p)) \<and> finite (M \<oplus> set (edges_of_path p)) \<and>
        card (M \<oplus> set (edges_of_path p)) = card M + 1"
    using Cons.prems(1-3) augment_path
    by auto
  moreover have "\<forall>q\<in>set ps. graph_augmenting_path G (M \<oplus> set (edges_of_path p)) q"
    using Cons.prems augmenting_path_disjoint_preserved[of M G p]
    by auto
  moreover have "M \<oplus> path_edges (p # ps) = (M \<oplus> set (edges_of_path p)) \<oplus> path_edges ps"
    using Cons.prems(4) path_edges_disjoint[of ps p]
          symm_diff_Un_disjoint[of "set (edges_of_path p)" "path_edges ps" M]
    by auto
  ultimately show ?case
    using Cons.IH[of "M \<oplus> set (edges_of_path p)"] Vs_augment_path[of M G p] Cons.prems
    by auto
qed simp

subsection \<open>Counting over pairwise disjoint sets\<close>

lemma card_UN_sorted_wrt_disjoint:
  "\<lbrakk>sorted_wrt (\<lambda>x y. A x \<inter> A y = {}) xs; \<And>x. x \<in> set xs \<Longrightarrow> finite (A x)\<rbrakk> \<Longrightarrow>
   card (\<Union>x\<in>set xs. A x) = sum_list (map (\<lambda>x. card (A x)) xs)"
proof(induction xs)
  case (Cons x xs)
  thus ?case
    by (auto simp: card_Un_disjoint disjoint_iff)
qed simp

lemma sum_list_const_le:
  "\<lbrakk>length ps = s; \<forall>p\<in>set ps. l \<le> f p\<rbrakk> \<Longrightarrow> s * l \<le> sum_list (map f ps)"
  by (induction ps arbitrary: s) (auto intro: add_mono)

text \<open>Pairwise disjoint lists of distinct vertices of a finite set have at most as many
  vertices in total as the set.\<close>

lemma card_UN_set_disjoint:
  "\<lbrakk>\<And>p. p \<in> set ps \<Longrightarrow> distinct p; sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps\<rbrakk> \<Longrightarrow>
   card (\<Union>p\<in>set ps. set p) = sum_list (map length ps)"
  using card_UN_sorted_wrt_disjoint[of set ps]
  by (simp add: distinct_card cong: map_cong)

lemma sum_length_disjoint:
  assumes "\<And>p. p \<in> set ps \<Longrightarrow> distinct p" "\<And>p. p \<in> set ps \<Longrightarrow> set p \<subseteq> S"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps" "finite S"
  shows "sum_list (map length ps) \<le> card S"
  using assms
  by (auto simp: card_UN_set_disjoint[symmetric] intro!: card_mono)

subsection \<open>Many disjoint augmenting paths\<close>

text \<open>If @{term M'} is larger than @{term M}, then some component of @{term "M \<oplus> M'"} is an
  augmenting path w.r.t.\ @{term M} (Berge's lemma, @{thm Berge_1}). Since the path is a whole
  component, no other edge of @{term "M \<oplus> M'"} touches it.\<close>

lemma dblton_graph_symm_diff:
  "\<lbrakk>dblton_graph M; dblton_graph M'\<rbrakk> \<Longrightarrow> dblton_graph (M \<oplus> M')"
  by (blast intro: dblton_graph_union dblton_graph_subset[OF _ sym_diff_subset])

lemma dblton_graph_edge:
  "\<lbrakk>dblton_graph H; e \<in> H\<rbrakk> \<Longrightarrow> \<exists>u v. e = {u, v} \<and> u \<noteq> v"
  by (auto simp: dblton_graph_def)

lemma finite_Vs_symm_diff:
  assumes "finite M" "finite M'" "dblton_graph M" "dblton_graph M'"
  shows "finite (Vs (M \<oplus> M'))"
  using assms(1,2) dblton_graph_symm_diff[OF assms(3,4)]
  by (fastforce simp: Vs_def finite_symm_diff dblton_graph_def)

lemma unbalanced_component:
  assumes "finite M" "finite M'" "dblton_graph M" "dblton_graph M'" "card M < card M'"
  obtains C where "C \<in> connected_components (M \<oplus> M')" "finite C"
    "card (M \<inter> component_edges (M \<oplus> M') C) < card (M' \<inter> component_edges (M \<oplus> M') C)"
proof-
  have "\<forall>e\<in>M \<oplus> M'. \<exists>u v. e = {u, v}"
    using dblton_graph_symm_diff[OF assms(3,4)]
    by (fastforce simp: dblton_graph_def)
  then obtain C where C: "C \<in> connected_components (M \<oplus> M')"
    "card (M' \<inter> component_edges (M \<oplus> M') C) > card (M \<inter> component_edges (M \<oplus> M') C)"
    using one_unbalanced_comp_edges[OF assms(1,5) finite_con_comps[OF finite_Vs_symm_diff[OF assms(1-4)]]]
    by (auto simp: inf_commute components_edges_def)
  have "finite C"
    using connected_component_subs_Vs[OF C(1)] finite_Vs_symm_diff[OF assms(1-4)]
    by (rule finite_subset)
  thus thesis
    by (rule that[OF C(1) _ C(2)])
qed

lemma edge_in_component:
  "\<lbrakk>C \<in> connected_components H; v \<in> C; {v, x} \<in> H\<rbrakk> \<Longrightarrow> x \<in> C"
  using connected_components_closed'[of v C H] in_connected_componentI[OF edges_reachable[of v x H]]
  by simp

lemma edge_subset_component:
  assumes "dblton_graph H" "C \<in> connected_components H" "e \<in> H" "v \<in> e" "v \<in> C"
  shows "e \<subseteq> C"
proof-
  obtain u w where "e = {u, w}"
    using dblton_graph_edge[OF assms(1,3)]
    by blast
  thus ?thesis
    using assms(2-5) edge_in_component[of C H u w] edge_in_component[of C H w u]
    by (auto simp: insert_commute)
qed

lemma edge_meets_component:
  "\<lbrakk>dblton_graph H; C \<in> connected_components H; e \<in> H; v \<in> e; v \<in> C\<rbrakk> \<Longrightarrow>
   e \<in> component_edges H C"
  using edge_subset_component dblton_graph_edge
  by (fastforce simp: component_edges_def)

lemma component_path_augmenting:
  assumes "matching M" "matching M'" "dblton_graph M" "dblton_graph M'" "finite M" "finite M'"
    "C \<in> connected_components (M \<oplus> M')" "finite C"
    "card (M \<inter> component_edges (M \<oplus> M') C) < card (M' \<inter> component_edges (M \<oplus> M') C)"
  shows "graph_augmenting_path (M \<oplus> M') M (component_path' (M \<oplus> M') C)"
  using assms dblton_graph_edge[OF dblton_graph_symm_diff[OF assms(3,4)]] dblton_graph_edge[OF assms(3)]
  by (intro matching_augmenting_path_exists_1) (auto simp: finite_symm_diff)

lemma component_path_covers:
  assumes "matching M" "matching M'" "dblton_graph M" "dblton_graph M'" "finite M" "finite M'"
    "C \<in> connected_components (M \<oplus> M')" "finite C"
    "card (M \<inter> component_edges (M \<oplus> M') C) < card (M' \<inter> component_edges (M \<oplus> M') C)"
  shows "component_edges (M \<oplus> M') C \<subseteq> set (edges_of_path (component_path' (M \<oplus> M') C))"
  using assms dblton_graph_edge[OF dblton_graph_symm_diff[OF assms(3,4)]]
  by (intro all_edges_covered) (auto simp: finite_symm_diff)

lemma component_path_set:
  assumes "matching M" "matching M'" "dblton_graph M" "dblton_graph M'" "finite M" "finite M'"
    "C \<in> connected_components (M \<oplus> M')"
  shows "set (component_path' (M \<oplus> M') C) = C"
proof-
  interpret graph_abs "M \<oplus> M'"
    using dblton_graph_symm_diff[OF assms(3,4)] finite_Vs_symm_diff[OF assms(5,6,3,4)]
    by (simp add: graph_abs_def)
  show ?thesis
    using component_path'_works(2)[OF assms(7)] degree_symm_diff[OF assms(1,2)]
    by blast
qed

lemma augmenting_component_path:
  assumes "finite M" "finite M'" "matching M" "matching M'" "dblton_graph M" "dblton_graph M'"
    "card M < card M'"
  obtains p where "matching_augmenting_path M p" "path (M \<oplus> M') p" "distinct p"
    "\<And>e. \<lbrakk>e \<in> M \<oplus> M'; e \<inter> set p \<noteq> {}\<rbrakk> \<Longrightarrow> e \<in> set (edges_of_path p)"
proof-
  obtain C where C: "C \<in> connected_components (M \<oplus> M')" "finite C"
    "card (M \<inter> component_edges (M \<oplus> M') C) < card (M' \<inter> component_edges (M \<oplus> M') C)"
    using unbalanced_component[OF assms(1,2,5,6,7)]
    by blast
  let ?p = "component_path' (M \<oplus> M') C"
  show thesis
    using component_path_augmenting[OF assms(3,4,5,6,1,2) C(1,2,3)]
          component_path_set[OF assms(3,4,5,6,1,2) C(1)]
          component_path_covers[OF assms(3,4,5,6,1,2) C(1,2,3)]
          edge_meets_component[OF dblton_graph_symm_diff[OF assms(5,6)] C(1)]
    by (intro that[of ?p]) blast+
qed

text \<open>By induction on the difference of the sizes: augmenting @{term M} along such a component
  path leaves the other components of @{term "M \<oplus> M'"} unchanged, and the paths found in them
  are vertex-disjoint from the first one.\<close>

lemma augment_component_step:
  assumes "finite M" "matching M" "dblton_graph M" "dblton_graph M'" "card M + Suc s \<le> card M'"
    "matching_augmenting_path M p" "path (M \<oplus> M') p" "distinct p"
  shows "finite (M \<oplus> set (edges_of_path p)) \<and> matching (M \<oplus> set (edges_of_path p)) \<and>
         dblton_graph (M \<oplus> set (edges_of_path p)) \<and>
         card (M \<oplus> set (edges_of_path p)) + s \<le> card M'"
proof-
  have aug: "graph_augmenting_path (M \<union> M') M p"
    using assms(6-8) path_subset[OF assms(7) sym_diff_subset]
    by blast
  have sub: "M \<oplus> set (edges_of_path p) \<subseteq> M \<union> M'"
    using path_edges_subset[OF assms(7)] sym_diff_subset
    by (auto simp: symmetric_diff_def)
  show ?thesis
    using augment_path[OF conjI[OF assms(2) Un_upper1] assms(1) aug]
          dblton_graph_subset[OF dblton_graph_union[OF assms(3,4)] sub] assms(5)
    by auto
qed

lemma path_far_from_removed:
  "\<lbrakk>path (H - E) q; \<And>e. \<lbrakk>e \<in> H; e \<inter> set p \<noteq> {}\<rbrakk> \<Longrightarrow> e \<in> E\<rbrakk> \<Longrightarrow> set q \<inter> set p = {}"
  by (fastforce simp: Vs_def dest: mem_path_Vs)

lemma symm_diff_remove: "E \<subseteq> M \<oplus> M' \<Longrightarrow> (M \<oplus> E) \<oplus> M' = (M \<oplus> M') - E"
  by (auto simp: symmetric_diff_def)

lemma augmented_path_far:
  assumes "set (edges_of_path p) \<subseteq> M \<oplus> M'"
    "\<And>e. \<lbrakk>e \<in> M \<oplus> M'; e \<inter> set p \<noteq> {}\<rbrakk> \<Longrightarrow> e \<in> set (edges_of_path p)"
    "matching_augmenting_path (M \<oplus> set (edges_of_path p)) q"
    "path ((M \<oplus> set (edges_of_path p)) \<oplus> M') q"
  shows "set q \<inter> set p = {} \<and> matching_augmenting_path M q \<and> path (M \<oplus> M') q"
proof-
  have path_q: "path ((M \<oplus> M') - set (edges_of_path p)) q"
    using assms(4) symm_diff_remove[OF assms(1)]
    by simp
  have far: "set p \<inter> set q = {}"
    using path_far_from_removed[OF path_q assms(2)]
    by (simp add: Int_commute)
  show ?thesis
    using far path_q assms(3) matching_augmenting_path_symm_diff_disjoint[OF disjoint_Vs_edges_of_path[OF far]]
    by (auto simp: Int_commute intro: path_subset)
qed

lemma disjoint_augmenting_paths_ex:
  assumes "finite M" "finite M'" "matching M" "matching M'" "dblton_graph M" "dblton_graph M'"
    "card M + s \<le> card M'"
  shows "\<exists>ps. length ps = s \<and>
              (\<forall>p\<in>set ps. matching_augmenting_path M p \<and> path (M \<oplus> M') p \<and> distinct p) \<and>
              sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
  using assms
proof(induction s arbitrary: M)
  case (Suc s)
  obtain p where p: "matching_augmenting_path M p" "path (M \<oplus> M') p" "distinct p"
    "\<And>e. \<lbrakk>e \<in> M \<oplus> M'; e \<inter> set p \<noteq> {}\<rbrakk> \<Longrightarrow> e \<in> set (edges_of_path p)"
    using augmenting_component_path[of M M'] Suc.prems
    by auto
  then obtain ps where ps: "length ps = s" "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
    "\<forall>q\<in>set ps. matching_augmenting_path (M \<oplus> set (edges_of_path p)) q \<and>
                 path ((M \<oplus> set (edges_of_path p)) \<oplus> M') q \<and> distinct q"
    using Suc.IH[of "M \<oplus> set (edges_of_path p)"] augment_component_step[of M M' s p] Suc.prems
    by auto
  hence "\<forall>q\<in>set ps. set q \<inter> set p = {} \<and> matching_augmenting_path M q \<and> path (M \<oplus> M') q"
    using augmented_path_far[OF path_edges_subset[OF p(2)] p(4)]
    by blast
  thus ?case
    using p ps
    by (intro exI[of _ "p # ps"]) (auto simp: Int_commute)
qed auto

lemma finite_graph_matching:
  "\<lbrakk>graph_invar G; graph_matching G M\<rbrakk> \<Longrightarrow> finite M"
  by (auto simp: finite_Vs_then_finite intro: finite_subset)

lemma dblton_graph_matching:
  "\<lbrakk>graph_invar G; graph_matching G M\<rbrakk> \<Longrightarrow> dblton_graph M"
  by (auto simp: dblton_graph_def)

lemma disjoint_augmenting_paths_graph:
  assumes "graph_invar G" "graph_matching G M" "graph_matching G M'" "card M + s \<le> card M'"
  obtains ps where "length ps = s"
    "\<forall>p\<in>set ps. graph_augmenting_path G M p \<and> path (M \<oplus> M') p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
proof-
  obtain ps where ps: "length ps = s" "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
    "\<forall>p\<in>set ps. matching_augmenting_path M p \<and> path (M \<oplus> M') p \<and> distinct p"
    using disjoint_augmenting_paths_ex[OF finite_graph_matching[OF assms(1,2)]
            finite_graph_matching[OF assms(1,3)] assms(2,3)[THEN conjunct1]
            dblton_graph_matching[OF assms(1,2)] dblton_graph_matching[OF assms(1,3)] assms(4)]
    by blast
  have sub: "M \<oplus> M' \<subseteq> G"
    using assms(2,3) sym_diff_subset[of M M']
    by auto
  thus thesis
    using ps
    by (intro that) (auto intro: path_subset[OF _ sub])
qed

lemma disjoint_paths_bound:
  "\<lbrakk>length ps = s; \<forall>p\<in>set ps. l \<le> length p \<and> distinct p \<and> path G p;
    sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps; finite (Vs G)\<rbrakk> \<Longrightarrow> s * l \<le> card (Vs G)"
  by (intro order_trans[OF sum_list_const_le sum_length_disjoint]) (auto intro: mem_path_Vs)

text \<open>Hence, if every augmenting path w.r.t.\ @{term M} has at least @{term l} vertices, then
  @{term M} is at most @{term "card (Vs G) div l"} edges smaller than any other matching of
  @{term G}.\<close>

lemma matching_gap_bound:
  assumes "graph_invar G" "graph_matching G M" "graph_matching G M'"
    "\<And>q. graph_augmenting_path G M q \<Longrightarrow> l \<le> length q"
  shows "(card M' - card M) * l \<le> card (Vs G)"
proof(cases "card M \<le> card M'")
  case True
  then obtain ps where "length ps = card M' - card M"
    "\<forall>p\<in>set ps. graph_augmenting_path G M p \<and> path (M \<oplus> M') p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
    using disjoint_augmenting_paths_graph[OF assms(1-3) le_add_diff_inverse[OF True, THEN eq_imp_le]]
    by blast
  thus ?thesis
    using assms(1,4) disjoint_paths_bound[of ps "card M' - card M" l G]
    by fastforce
qed simp

subsection \<open>The Hopcroft-Karp lemma\<close>

text \<open>A list of pairwise vertex-disjoint paths of distinct vertices has one edge less per path
  than it has vertices.\<close>

lemma card_edges_of_path: "distinct p \<Longrightarrow> card (set (edges_of_path p)) = length p - 1"
  by (simp add: distinct_card distinct_edges_of_vpath edges_of_path_length)

lemma sorted_wrt_edges_disjoint:
  "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps \<Longrightarrow>
   sorted_wrt (\<lambda>p q. set (edges_of_path p) \<inter> set (edges_of_path q) = {}) ps"
  using edges_of_path_disjoint
  by (fastforce intro: sorted_wrt_mono_rel[of _ "\<lambda>p q. set p \<inter> set q = {}"])

lemma card_path_edges:
  "\<lbrakk>\<And>p. p \<in> set ps \<Longrightarrow> distinct p; sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps\<rbrakk> \<Longrightarrow>
   card (path_edges ps) = sum_list (map (\<lambda>p. length p - 1) ps)"
  unfolding path_edges_def
  by (simp add: card_UN_sorted_wrt_disjoint sorted_wrt_edges_disjoint card_edges_of_path
           cong: map_cong)

lemma card_path_edges_le:
  "\<lbrakk>\<forall>p\<in>set ps. path H p; finite H\<rbrakk> \<Longrightarrow> card (path_edges ps) \<le> card H"
  by (auto simp: path_edges_def intro!: card_mono dest: path_edges_subset)

lemma card_path_edges_const:
  "\<lbrakk>\<forall>p\<in>set P. distinct p \<and> length p = l; sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) P\<rbrakk> \<Longrightarrow>
   card (path_edges P) = length P * (l - 1)"
  by (simp add: card_path_edges sum_list_triv cong: map_cong)

lemma card_symm_diff:
  "\<lbrakk>finite X; finite Y\<rbrakk> \<Longrightarrow> card (X \<oplus> Y) = card (X - Y) + card (Y - X)"
  by (auto simp: symmetric_diff_def intro: card_Un_disjoint)

lemma card_symm_diff_Int:
  "\<lbrakk>finite X; finite Y\<rbrakk> \<Longrightarrow> card (X \<oplus> Y) + 2 * card (X \<inter> Y) = card X + card Y"
  using card_symm_diff[of X Y] card_Int_Diff[of X Y] card_Int_Diff[of Y X]
  by (simp add: Int_commute)

lemma symm_diff_twice: "M \<oplus> ((M \<oplus> X) \<oplus> Y) = X \<oplus> Y"
  by (auto simp: symmetric_diff_def)

text \<open>An augmenting path w.r.t.\ the augmented matching that meets one of the paths at a vertex
  also shares an edge with them: the vertex is matched after the augmentation, so the path
  contains its matching edge, which lies on the paths.\<close>

lemma matching_augmenting_path_ne: "matching_augmenting_path M p \<Longrightarrow> p \<noteq> []"
  by (auto simp: matching_augmenting_path_def)

lemma path_vertex_matched:
  assumes "matching_augmenting_path M p" "v \<in> set p"
  shows "v \<in> Vs M \<union> {hd p, last p}"
  using assms alt_path_vert_is_matched'[of M p v] matching_augmenting_path_ne[OF assms(1)]
  by (auto simp: matching_augmenting_path_def)

lemma matching_edge_on_path:
  assumes "matching M" "matching_augmenting_path M p" "v \<in> set p" "f \<in> M" "v \<in> f"
  shows "f \<in> set (edges_of_path p)"
  using assms alt_path_vert_is_matched[of M p v] matching_augmenting_path_ne[OF assms(2)]
  by (fastforce simp: matching_augmenting_path_def Vs_def matching_def)

lemma matched_edge_of_path:
  assumes "matching_augmenting_path N q" "v \<in> set q" "v \<in> Vs N"
  shows "\<exists>f\<in>set (edges_of_path q). v \<in> f \<and> f \<in> N"
  using assms alt_path_vert_is_matched[of N q v] matching_augmenting_path_ne[OF assms(1)]
  by (fastforce simp: matching_augmenting_path_def)

lemma augmenting_path_meets_path_edges:
  assumes "matching M" "\<And>p. p \<in> set P \<Longrightarrow> matching_augmenting_path M p"
    "Vs (M \<oplus> path_edges P) = Vs M \<union> (\<Union>p\<in>set P. {hd p, last p})"
    "matching_augmenting_path (M \<oplus> path_edges P) q"
    "p \<in> set P" "v \<in> set p" "v \<in> set q"
  shows "path_edges P \<inter> set (edges_of_path q) \<noteq> {}"
proof-
  have "v \<in> Vs (M \<oplus> path_edges P)"
    using path_vertex_matched[OF assms(2)[OF assms(5)] assms(6)] assms(3,5)
    by auto
  then obtain f where f: "f \<in> set (edges_of_path q)" "f \<in> M \<oplus> path_edges P" "v \<in> f"
    using matched_edge_of_path[OF assms(4,7)]
    by blast
  thus ?thesis
    using matching_edge_on_path[OF assms(1) assms(2)[OF assms(5)] assms(6)] assms(5)
    by (auto simp: in_symmetric_diff_iff path_edges_def)
qed

lemma disjoint_Vs_path_edges:
  "\<forall>p\<in>set P. set p \<inter> set q = {} \<Longrightarrow> set q \<inter> Vs (path_edges P) = {}"
  using Vs_path_edges[of P]
  by auto

lemma disjoint_paths_augmenting:
  assumes "graph_augmenting_path G (M \<oplus> path_edges P) q" "\<forall>p\<in>set P. set p \<inter> set q = {}"
  shows "graph_augmenting_path G M q"
  using assms matching_augmenting_path_symm_diff_disjoint[OF disjoint_Vs_path_edges[OF assms(2)]]
  by auto

lemma longer_augmenting_path:
  "\<lbrakk>matching_augmenting_path M p; matching_augmenting_path M q; length p < length q\<rbrakk> \<Longrightarrow>
   length p + 2 \<le> length q"
  using aug_paths_are_even[of M p] aug_paths_are_even[of M q]
  by presburger

lemma augment_disjoint_paths_twice:
  assumes "graph_invar G" "graph_matching G M" "\<forall>p\<in>set P. graph_augmenting_path G M p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) P" "graph_augmenting_path G (M \<oplus> path_edges P) q"
  shows "graph_matching G ((M \<oplus> path_edges P) \<oplus> set (edges_of_path q)) \<and>
         card ((M \<oplus> path_edges P) \<oplus> set (edges_of_path q)) = card M + (length P + 1)"
proof-
  have "graph_matching G (M \<oplus> path_edges P) \<and> finite (M \<oplus> path_edges P) \<and>
        card (M \<oplus> path_edges P) = card M + length P"
    using augment_disjoint_paths[OF assms(2) finite_graph_matching[OF assms(1,2)] assms(3,4)]
    by blast
  thus ?thesis
    using augment_path[where G = G and M = "M \<oplus> path_edges P" and p = q] assms(5)
    by auto
qed

lemma shortest_paths_bound:
  assumes "graph_invar G" "graph_matching G M" "graph_matching G N" "card M + s \<le> card N"
    "\<And>r. graph_augmenting_path G M r \<Longrightarrow> l \<le> length r"
  shows "s * (l - 1) \<le> card (M \<oplus> N)"
proof-
  obtain ps where ps: "length ps = s" "\<forall>p\<in>set ps. graph_augmenting_path G M p \<and> path (M \<oplus> N) p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
    using disjoint_augmenting_paths_graph[OF assms(1-4)]
    by blast
  hence "s * (l - 1) \<le> sum_list (map (\<lambda>r. length r - 1) ps)"
    using sum_list_const_le[of ps s "l - 1" "\<lambda>r. length r - 1"] assms(5)
    by (fastforce simp: diff_le_mono)
  also have "\<dots> = card (path_edges ps)"
    using ps card_path_edges[of ps]
    by fastforce
  also have "\<dots> \<le> card (M \<oplus> N)"
    using ps(2) assms(2,3) finite_graph_matching[OF assms(1,2)] finite_graph_matching[OF assms(1,3)]
    by (intro card_path_edges_le) (auto simp: finite_symm_diff)
  finally show ?thesis .
qed

lemma Hopcroft_Karp_arith:
  "\<lbrakk>(x::nat) + k \<le> a; a + 2 * c = x + j; 1 \<le> c\<rbrakk> \<Longrightarrow> k + 2 \<le> j"
  by linarith

lemma Hopcroft_Karp_shared_bound:
  assumes "graph_invar G" "graph_matching G M" "\<forall>p\<in>set P. graph_augmenting_path G M p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) P" "\<And>r. graph_augmenting_path G M r \<Longrightarrow> l \<le> length r"
    "graph_augmenting_path G (M \<oplus> path_edges P) q"
  shows "(length P + 1) * (l - 1) \<le> card (path_edges P \<oplus> set (edges_of_path q))"
proof-
  note two = augment_disjoint_paths_twice[OF assms(1-4,6)]
  show ?thesis
    using shortest_paths_bound[OF assms(1,2) two[THEN conjunct1]
            two[THEN conjunct2, THEN sym, THEN eq_imp_le] assms(5)]
          symm_diff_twice[of M "path_edges P" "set (edges_of_path q)"]
    by simp
qed

lemma Hopcroft_Karp_lemma_shared:
  assumes "graph_invar G" "graph_matching G M" "\<forall>p\<in>set P. graph_augmenting_path G M p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) P" "\<forall>p'\<in>set P. length p' = length p" "p \<in> set P"
    "\<And>r. graph_augmenting_path G M r \<Longrightarrow> length p \<le> length r"
    "graph_augmenting_path G (M \<oplus> path_edges P) q"
    "path_edges P \<inter> set (edges_of_path q) \<noteq> {}"
  shows "length p + 2 \<le> length q"
proof-
  have "card (path_edges P) = length P * (length p - 1)"
    using assms(3-5) card_path_edges_const[of P "length p"]
    by auto
  moreover have "1 \<le> card (path_edges P \<inter> set (edges_of_path q))"
    using assms(9)
    by (simp add: Suc_le_eq card_gt_0_iff path_edges_def)
  moreover have "card (set (edges_of_path q)) = length q - 1"
    using assms(8) card_edges_of_path
    by blast
  ultimately have "length p - 1 + 2 \<le> length q - 1"
    using Hopcroft_Karp_arith[where x = "length P * (length p - 1)"]
          Hopcroft_Karp_shared_bound[OF assms(1-4,7,8)]
          card_symm_diff_Int[of "path_edges P" "set (edges_of_path q)"]
    by (auto simp: path_edges_def add_mult_distrib)
  thus ?thesis
    using assms(3,6,8)
    by (auto simp: matching_augmenting_path_def)
qed

text \<open>The Hopcroft-Karp lemma. Let @{term P} be a list of vertex-disjoint shortest augmenting
  paths w.r.t.\ @{term M}, such that every shortest augmenting path meets one of them. Then every
  augmenting path w.r.t.\ the matching augmented along all paths of @{term P} has at least two
  vertices more than the paths of @{term P}.

  The proof distinguishes two cases. If the path @{term q} avoids the paths of @{term P}, it is an
  augmenting path w.r.t.\ @{term M} that is not shortest, and augmenting paths have an even number
  of vertices. Otherwise @{term q} shares an edge with them. Augmenting along @{term q} as well
  gives a matching with @{term "length P + 1"} edges more than @{term M}, so the symmetric
  difference, i.e.\ the edges of @{term P} and of @{term q} without the shared ones, contains
  @{term "length P + 1"} disjoint augmenting paths w.r.t.\ @{term M}. Counting their edges gives
  the bound.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_lemma:
  assumes "graph_invar G" "graph_matching G M"
    "\<And>p. p \<in> set P \<Longrightarrow> graph_augmenting_path G M p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) P"
    "\<And>p q. \<lbrakk>p \<in> set P; graph_augmenting_path G M q\<rbrakk> \<Longrightarrow> length p \<le> length q"
    "\<And>q. \<lbrakk>graph_augmenting_path G M q;
           \<And>q'. graph_augmenting_path G M q' \<Longrightarrow> length q \<le> length q'\<rbrakk>
          \<Longrightarrow> \<exists>p\<in>set P. set p \<inter> set q \<noteq> {}"
    "p \<in> set P" "graph_augmenting_path G (M \<oplus> path_edges P) q"
  shows "length p + 2 \<le> length q"
proof-
  have lengths: "\<forall>p'\<in>set P. length p' = length p"
    using assms(3,5,7)
    by (auto intro: antisym)
  show ?thesis
  proof(cases "\<exists>p'\<in>set P. set p' \<inter> set q \<noteq> {}")
    case True
    then obtain p' v where p': "p' \<in> set P" "v \<in> set p'" "v \<in> set q"
      by blast
    have "Vs (M \<oplus> path_edges P) = Vs M \<union> (\<Union>p\<in>set P. {hd p, last p})"
      using augment_disjoint_paths[OF assms(2) finite_graph_matching[OF assms(1,2)] _ assms(4)]
            assms(3)
      by blast
    hence "path_edges P \<inter> set (edges_of_path q) \<noteq> {}"
      using augmenting_path_meets_path_edges[OF conjunct1[OF assms(2)]
              assms(3)[THEN conjunct2, THEN conjunct2] _
              assms(8)[THEN conjunct2, THEN conjunct2] p']
      by blast
    thus ?thesis
      using Hopcroft_Karp_lemma_shared[OF assms(1,2) _ assms(4) lengths assms(7)
              assms(5)[OF assms(7)] assms(8)] assms(3)
      by blast
  next
    case False
    hence aug: "graph_augmenting_path G M q"
      using assms(8) disjoint_paths_augmenting
      by blast
    have "length q \<noteq> length p"
    proof
      assume eq: "length q = length p"
      have "\<And>q'. graph_augmenting_path G M q' \<Longrightarrow> length q \<le> length q'"
        using assms(5)[OF assms(7)] eq
        by simp
      thus False
        using assms(6)[OF aug] False
        by blast
    qed
    hence "length p < length q"
      using assms(5)[OF assms(7) aug]
      by (simp add: order_less_le eq_commute)
    thus ?thesis
      using longer_augmenting_path[OF assms(3)[OF assms(7), THEN conjunct2, THEN conjunct2]
              aug[THEN conjunct2, THEN conjunct2]]
      by blast
  qed
qed

end
