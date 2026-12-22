(*
  Author: Thomas Ammer
*)

theory Kruskal_Functional
  imports Matroids_Greedy.BestInGreedy_base Matroids_Greedy.BestInGreedy_exec Spanning_Trees Encoding
    Graph_Algorithms_Dev.DFS_Example Insertion_Sort_Desc "HOL-Library.Product_Lexorder"
    Graph_Algorithms_Dev.RBT_Map_Extension
    Undirected_Set_Graphs.Directed_Undirected
begin

provenance human

section \<open>Using the Correctness Theorems of the Best-In-Greedy Algorithm\<close>

locale Use_Greedy_Thms
  =  Indep_System_Specs +
  fixes indep_predicate input_G  c order and sort_desc :: "('b \<Rightarrow> rat) \<Rightarrow> 'b list \<Rightarrow> 'b list"
  assumes indep_system: "indep_system (to_set input_G) indep_predicate"
  assumes indep_finite: "(\<And>X. indep_predicate X \<Longrightarrow> finite X)"
  assumes indep_in_input_G: "(\<And>X. indep_predicate X \<Longrightarrow> X \<subseteq> to_set input_G)"
  assumes G_good: "set_inv input_G"
  assumes non_negative_c:"\<And> e. e \<in> to_set input_G \<Longrightarrow> c e \<ge> (0::rat)"
  assumes order_is_G: "to_set input_G = set order"
  assumes order_length_is_G_card: "distinct order"
  assumes finite_sets: "\<And> X. finite (to_set X)"
  assumes sort_desc_axioms: "sort_desc_axioms' sort_desc"
begin

lemma indep_system_abs_lift:"
    indep_system (to_set input_G) (indep_abs (\<lambda>Z. indep_predicate (to_set Z)))"
  using indep_system indep_finite
  by(subst indep_abs_def, subst to_function_def)
    (auto simp add: to_function_def from_set_def set_correct_insert_elements indep_system_def)

lemma indep_predicate_same:"
(\<lambda>S. (finite S \<longrightarrow> indep_predicate (set (sorted_list_of_set S))) \<and> finite S) = indep_predicate"
  using indep_finite by auto

lemma indep_abs_id_indep_predicate: "(Indep_System_Specs.indep_abs set_empty set_insert (\<lambda>Z. indep_predicate (to_set Z)))
       = indep_predicate"
  apply(subst indep_abs_def)
  apply(subst to_function_def)
  apply(subst from_set_def)
  apply(subst set_correct_insert_elements)
  using  indep_system indep_finite indep_in_input_G 
  by auto


lemma indep_in_same_indep:"
    (indep_system.indep_in
       (Indep_System_Specs.indep_abs set_empty set_insert (\<lambda>Z. indep_predicate (to_set Z)))
       (Indep_System_Specs.carrier_abs to_set input_G)) = indep_predicate"
  apply(subst indep_abs_id_indep_predicate)
  apply(subst carrier_abs_def)
  using  indep_system indep_finite indep_in_input_G 
  by (fastforce simp add: indep_system.indep_in_def)


lemma basis_predicate_same:
  "(indep_system.basis (to_set input_G) (indep_predicate) S) =
(indep_system.basis_in (indep_abs (\<lambda> Z. indep_predicate (to_set Z)))(carrier_abs input_G) S)"
  apply(subst indep_system.basis_in_def[OF indep_system_abs_lift])
  apply(subst indep_in_same_indep)
  by(auto simp add: carrier_abs_def)

interpretation greedy:  BestInGreedy_base set_insert set_delete set_isin set_inv union inter 
  diff cardinality to_set  set_empty input_G
  "(\<lambda> Z. indep_predicate (to_set Z))" sort_desc
  by(auto intro!: BestInGreedy_base.intro Matroid_Specs.intro simp add: Indep_System_Specs_axioms)

lemma nonnegative:"greedy.nonnegative c"
  by (simp add: G_good greedy.nonnegative_def non_negative_c set.set_isin)

lemma size_G_length_order:"cardinality input_G = length order"
  by (simp add: G_good distinct_card order_is_G order_length_is_G_card set.set_cardinality)

lemma valid_order: "greedy.valid_order order"
  by (simp add: greedy.valid_order_def order_is_G size_G_length_order)

lemma bestingreedy_axioms: "greedy.BestInGreedy_base_axioms"
  unfolding greedy.BestInGreedy_base_axioms_def invar_def finite_sets_def
  by (auto simp add: G_good finite_sets)

lemma greedy_sort_desc_axioms: "greedy.sort_desc_axioms"
  using sort_desc_axioms 
  by(auto simp add:  greedy.sort_desc_axioms_def  )

lemma indep_system_axioms2: "indep_system_axioms input_G (\<lambda>Z. indep_predicate (to_set Z))"
  using bestingreedy_axioms carrier_abs_def greedy.BestInGreedy_base_axioms_def indep_abs_id_indep_predicate 
    indep_system indep_system_abs_to_impl by presburger

lemmas BestInGreedy_base_correct_1 = greedy.BestInGreedy_base_correct_1[OF bestingreedy_axioms 
    greedy_sort_desc_axioms indep_system_axioms2 nonnegative valid_order]

lemmas BestInGreedy_base_correct_2 = greedy.BestInGreedy_base_correct_2[OF bestingreedy_axioms 
    greedy_sort_desc_axioms indep_system_axioms2 nonnegative valid_order]

lemmas BestInGreedy_base_correct_3 = greedy.BestInGreedy_base_correct_3[OF bestingreedy_axioms 
    greedy_sort_desc_axioms indep_system_axioms2 nonnegative valid_order]

lemma algo_gives_basis:
  "(indep_system.basis (to_set input_G) (indep_predicate)
 (to_set (result (greedy.BestInGreedy_base (greedy.initial_state c order)))))"
  using basis_predicate_same
    greedy.BestInGreedy_base_correct_3[OF bestingreedy_axioms 
      greedy_sort_desc_axioms indep_system_axioms2 nonnegative valid_order]
  by simp

thm greedy.valid_solution_def

lemma indep_to_set_from_set_inv:"indep_predicate S \<Longrightarrow> to_set (from_set S) = S"
  by (simp add: from_set_correct indep_finite)

lemma indep_is_valid_solution: "indep_predicate X \<Longrightarrow> greedy.valid_solution (from_set X)"
  using finite_indep_abs_expr[OF indep_finite, of X ] indep_abs_id_indep_predicate 
  by (fastforce simp add:   G_good indep_in_input_G indep_to_set_from_set_inv invar_from_set
      set.set_subseteq greedy.valid_solution_def)

lemma indep_predicate_greedy_correct:"indep_predicate X \<Longrightarrow>
indep_system.rank_quotient (to_set input_G) indep_predicate * sum c X
\<le> sum c (to_set (result (greedy.BestInGreedy_base (greedy.initial_state c order))))"
  by(subst sym[OF carrier_abs_def] , subst sym[OF indep_abs_id_indep_predicate],
      subst indep_to_set_from_set_inv[of X, symmetric])
    (auto intro: greedy.BestInGreedy_base_correct_2[OF bestingreedy_axioms 
        greedy_sort_desc_axioms indep_system_axioms2 nonnegative valid_order  indep_is_valid_solution,
        simplified greedy.c_set_def])

end

section \<open>Kruskal's Algorithm for Maximum Spanning Forest\<close>

text \<open>Since the set of spanning trees is a matroid,
we can use the Best-In-Greedy Algorithm to find a maximum weight solution.
This is also known as Kruskal's Algorithm.\<close>

(*TODO?
move lemmas on rbtsto RBT_Map_Extension?
*)

hide_const RBT_Set.insert
global_interpretation Pair_Graph_U_RBT: Pair_Graph_U_Specs
  where empty = empty and update = update and delete = delete and
    lookup = lookup and adjmap_inv = "M.invar" and vset_empty = "\<langle>\<rangle>" and
    insert = vset_insert and vset_delete = vset_delete and vset_inv = "vset_inv::(('v::linorder) rbt \<Rightarrow> bool)" and
    isin = isin and t_set = "Tree2.set_tree" and sel = sel
  defines add_edge =Pair_Graph_U_RBT.add_edge
    and  add_u_edge =Pair_Graph_U_RBT.add_u_edge
  by(simp add: Pair_Graph_U_Specs_def Pair_Graph_Specs_def Pair_Graph_U_Specs_Read_Only_def
               Pair_Graph_Specs_Read_Only_def M.Map_axioms S_C.Set_Choose_axioms)

text \<open>Instantiations for Greedy\<close>

lemma tree_split_case:
  "(case t of Leaf \<Rightarrow> True | _ \<Rightarrow> False) = (t = Leaf)"
  by (fastforce split: tree.splits) 

lemmas rbt_size_correct = rbt_size_correct[simplified
    vset_inv_def[simplified t_inv_def[symmetric], symmetric]]
lemmas rbt_nonempty_repr = rbt_nonempty_repr[simplified
    vset_inv_def[simplified t_inv_def[symmetric], symmetric]]
lemmas rbt_set_fold_correct = rbt_set_fold_correct[simplified
    vset_inv_def[simplified t_inv_def[symmetric], symmetric]]

global_interpretation Card_Set2_RBT: Card_Set2
  where empty = "\<langle>\<rangle>" and insert = insert_rbt and delete = delete_rbt and invar = "vset_inv::(('e::linorder) rbt \<Rightarrow> bool)" and
    isin = isin and set = "Tree2.set_tree" and union = "RBT.union" and inter = "RBT.inter" and diff = "RBT.diff" and
    cardinality = size
  defines subseteq = Card_Set2_RBT.subseteq
  apply (subst Card_Set2_def)
  apply(intro conjI)
  subgoal
    using RBT.Set2_axioms
    by (metis RBT_Set.empty_def dfs.set_ops.Set2_axioms)
  subgoal
    apply (subst Card_Set2_axioms_def)
    using rbt_nonempty_repr rbt_size_correct by blast
  done

interpretation Matroid_Specs_Inst: Matroid_Specs
  where set_empty = "\<langle>\<rangle>" and set_insert = insert_rbt and set_delete = delete_rbt and set_inv = "vset_inv::(('e::linorder) rbt \<Rightarrow> bool)" and
    set_isin = isin and to_set = "Tree2.set_tree" and union = "RBT.union" and inter = "RBT.inter" and diff = "RBT.diff" and
    cardinality = size 
  apply (subst Matroid_Specs_def)
  apply (subst Indep_System_Specs_def)
  using Card_Set2_RBT.Card_Set2_axioms by blast
                                                   
global_interpretation Kruskal_Graphs_Matroids: Encoding
  where empty = RBT_Set.empty and update = update and delete = RBT_Map.delete and
    lookup = lookup and adjmap_inv = "M.invar" and vset_empty = "\<langle>\<rangle>" and
    insert = insert_rbt and vset_delete = delete_rbt and vset_inv = "vset_inv::(('v::linorder) rbt \<Rightarrow> bool)" and
    isin = isin and t_set = "Tree2.set_tree" and sel = sel and
    set_empty = "\<langle>\<rangle>" and set_insert = insert_rbt and set_delete = delete_rbt and set_inv = "vset_inv::(('e::linorder) rbt \<Rightarrow> bool)" and
    set_isin = isin and to_set = "Tree2.set_tree" and union = "RBT.union" and inter = "RBT.inter" and diff = "RBT.diff" and
    adjmap_fold = "rbt_map_fold" and vset_fold = "rbt_set_fold" and set_fold_adjmap = "rbt_set_fold" and
    set_fold_vset = "rbt_set_fold"
  for v1_of :: "('e::linorder) \<Rightarrow> ('v::linorder)" and v2_of :: "('e::linorder) \<Rightarrow> ('v::linorder)" 
    and c :: "('v set) \<Rightarrow> rat" and c' :: "'e \<Rightarrow> rat"
  defines edges_to_graph = Kruskal_Graphs_Matroids.edges_to_graph
    and edges_to_vertices = Kruskal_Graphs_Matroids.edges_to_vertices
  by (auto intro: Encoding.intro simp add: Card_Set2_RBT.Set2_axioms Pair_Graph_U_RBT.Pair_Graph_U_Specs_axioms)

locale Oracle =
  fixes  input_G :: "('v::linorder \<times> 'v) rbt"
begin

definition Kruskal_E_to_G :: "('v \<times> 'v) rbt \<Rightarrow> ('v \<times> ('v rbt)) rbt" where
  "Kruskal_E_to_G = edges_to_graph fst snd"

definition Kruskal_E_to_V :: "('v \<times> 'v) rbt  \<Rightarrow> ('v rbt)" where
  "Kruskal_E_to_V = edges_to_vertices fst snd"

definition indep_graph_matroid :: "('v \<times> 'v) rbt  \<Rightarrow> bool" where
  "indep_graph_matroid = (\<lambda> E. graph_abs.has_no_cycle 
           ((\<lambda> e. {fst e, snd e}) ` (Tree2.set_tree input_G)) 
           ((\<lambda> e. {fst e, snd e}) ` (Tree2.set_tree E)) \<and> set_tree E \<subseteq> set_tree input_G)"

definition "local_indep_oracle e X = 
((Card_Set2_RBT.subseteq (vset_insert e X) input_G) \<and>
 (lookup (Kruskal_E_to_G X) (fst e) \<noteq> None \<and> lookup (Kruskal_E_to_G X) (snd e) \<noteq> None\<longrightarrow>
            return (dfs_impl (Kruskal_E_to_G X) (snd e) (dfs_initial_state (fst e))) 
                    = NotReachable))"

end

global_interpretation orcl: Oracle
  where  input_G = input_G
  for  input_G
  defines Kruskal_E_to_G=orcl.Kruskal_E_to_G
    and Kruskal_E_to_V=orcl.Kruskal_E_to_V
    and indep_graph_matroid=orcl.indep_graph_matroid
    and local_indep_oracle= orcl.local_indep_oracle
  done

global_interpretation Kruskal_Greedy: BestInGreedy_exec_thms
  where set_empty = "\<langle>\<rangle>" and set_insert = insert_rbt and set_delete = delete_rbt 
    and set_inv = "vset_inv::(('v::linorder \<times> 'v) rbt \<Rightarrow> bool)" and
    set_isin = isin and to_set = "Tree2.set_tree" and union = "RBT.union" and inter = "RBT.inter" and diff = "RBT.diff" and
    cardinality = size and
    carrier = input_G and 
    indep_fn = "indep_graph_matroid  input_G" and
    sort_desc = insort_key_desc and 
    local_indep_oracle = "local_indep_oracle  input_G"
    and wrapper_insert = insert_rbt
    and wrapper_invar = "vset_inv::(('v \<times> 'v) rbt \<Rightarrow> bool)"
    and remove_wrapper = id
    and wrapper_empty = Leaf
  for  input_G
  defines kruskal' = Kruskal_Greedy.BestInGreedy_exec
    and  kruskal = Kruskal_Greedy.BestInGreedy_base
    and   kruskal_init = Kruskal_Greedy.initial_state
    and   kruskal_init' = Kruskal_Greedy.initial_state'
    and indep' = "Kruskal_Greedy.indep'"
    and to_ordinary = Kruskal_Greedy.to_ordinary
  apply (subst BestInGreedy_exec_thms_def, subst BestInGreedy_exec_def, subst BestInGreedy_base_def)
  by(auto intro!: BestInGreedy_exec_thms_axioms.intro 
      simp add: Matroid_Specs_Inst.Matroid_Specs_axioms Pair_Graph_RBT.set.Set_axioms
      dfs.Graph.vset.set.invar_insert set.invar_empty)

locale Kruskal_Proof_Matroid_Edges =
  Oracle +
  assumes v1_never_v2:"\<And> e d. e \<in> t_set input_G \<Longrightarrow> d \<in> t_set input_G \<Longrightarrow> prod.swap e \<noteq> d"
begin

lemma Encoding_Proofs_axioms:
  " Encoding_Proofs_axioms t_set M.invar vset_inv lookup vset_inv t_set rbt_map_fold
     rbt_set_fold rbt_set_fold rbt_set_fold"
proof(rule Encoding_Proofs_axioms.intro, goal_cases)
  case (1 G S f)
  then show ?case 
    by (simp add: rbt_map_fold_correct)
next
  case (2 G S f)
  then show ?case 
    by (simp add: rbt_set_fold_correct)
next
  case (3 V f S)
  then show ?case 
    by (simp add: rbt_set_fold_correct)
next
  case (4 V f S)
  then show ?case 
    by (simp add: rbt_set_fold_correct)
qed

interpretation Kruskal_Graphs_Matroids_proofs: Encoding_Proofs
  where empty = RBT_Set.empty and update = update and delete = RBT_Map.delete and
    lookup = lookup and adjmap_inv = "M.invar" and vset_empty = "\<langle>\<rangle>" and
    insert = insert_rbt and vset_delete = delete_rbt 
    and vset_inv = "vset_inv::(('v::linorder) rbt \<Rightarrow> bool)" and
    isin = isin and t_set = "Tree2.set_tree" and sel = sel and
    set_empty = "\<langle>\<rangle>" and set_insert = insert_rbt and set_delete = delete_rbt 
    and set_inv = "vset_inv::(('v::linorder \<times> 'v) rbt \<Rightarrow> bool)" and
    set_isin = isin and to_set = "Tree2.set_tree" and union = "RBT.union" and inter = "RBT.inter" and diff = "RBT.diff" and
    adjmap_fold = "rbt_map_fold" and vset_fold = "rbt_set_fold" and set_fold_adjmap = "rbt_set_fold" and
    set_fold_vset = "rbt_set_fold"
    and v1_of = fst and v2_of = snd
  for c :: "(('v::linorder) set) \<Rightarrow> rat" and c' :: "('v \<times> 'v) \<Rightarrow> rat"
  by(auto intro!: Encoding_Proofs.intro  Encoding_Proofs_axioms 
      simp add: Encoding_def 
      Pair_Graph_U_RBT.Pair_Graph_U_Specs_axioms Card_Set2_RBT.Set2_axioms)

lemma G_arefl: "e \<in> t_set input_G \<Longrightarrow> fst e \<noteq> snd e"
  using v1_never_v2[of "(snd e, fst e)" "(fst e, snd e)"]  surjective_pairing[of e] by force

lemma pair_graph_u_invar:
  "vset_inv S \<Longrightarrow> t_set S  \<subseteq> t_set input_G \<Longrightarrow> Pair_Graph_U_RBT.pair_graph_u_invar (Kruskal_E_to_G S)"
  using Kruskal_Graphs_Matroids_proofs.edges_invar_imp_graph_invar[OF _  G_arefl]
  by(fastforce simp add: edges_to_graph_def local.Kruskal_E_to_G_def)

lemma same_dgraphabs:"dfs.Graph.digraph_abs = G.digraph_abs"
  by (simp add: RBT_Set.empty_def)

lemmas set_of_pair_def'[simp] =  set_of_pair_def[unfolded case_prod_beta]

lemma graph_abs_input_G:   
  assumes  G_good: "vset_inv input_G"
  shows "graph_abs (set_of_pair ` t_set input_G)"
  by (simp add: G_arefl G_good Kruskal_Graphs_Matroids_proofs.dbltn_set_and_ugraph_abs
      Kruskal_Graphs_Matroids_proofs.edges_invar_imp_graph_invar(1)
      Pair_Graph_U_RBT.graph_abs_ugraph)

lemma to_dbltn_inj: "S \<subseteq> t_set input_G \<Longrightarrow> inj_on set_of_pair S" 
proof(rule inj_onI, goal_cases)
  case (1 x y)
  then show ?case 
    using v1_never_v2[of x y]
    by(fastforce simp add: doubleton_eq_iff prod.swap_def prod_eqI)
qed

lemma local_indep_oracle_correct:
  assumes "vset_inv S" "indep'  input_G (id S)" 
          "Card_Set2_RBT.subseteq (id S) input_G"  "e \<notin> t_set (id S)"
  and   G_good: "vset_inv input_G"
  shows "local_indep_oracle e S = indep' input_G (vset_insert e (id S))"
proof \<^marker>\<open>provenance ai\<close> -
  let ?G = "Kruskal_E_to_G S"
  let ?D = "dfs.Graph.digraph_abs ?G"
  let ?X = "set_of_pair ` t_set S"
  interpret input: graph_abs "set_of_pair ` t_set input_G"
    by (fact graph_abs_input_G[OF G_good])
  note indep = indep'_def Kruskal_Functional.indep_graph_matroid_def indep_graph_matroid_def
  have sub: "t_set S \<subseteq> t_set input_G" and forest: "input.has_no_cycle ?X"
    using assms(2)
    by (auto simp: indep)
  have inv: "Pair_Graph_U_RBT.pair_graph_u_invar ?G"
    by (simp add: pair_graph_u_invar assms(1) sub)
  have vertices: "lookup ?G x \<noteq> None \<longleftrightarrow> x \<in> dVs ?D" for x
    unfolding same_dgraphabs Pair_Graph_U_RBT.vertices_equiv_dVs[symmetric]
      Pair_Graph_U_RBT.vertices_def2[OF inv] G.neighbourhood_def
    using Kruskal_Graphs_Matroids_proofs.edges_invar_imp_graph_invar(2)[OF assms(1) G_arefl] sub
    by (cases "lookup ?G x") (auto simp: Kruskal_E_to_G_def edges_to_graph_def dest: S_C.choose)
  have "DFS.DFS_axioms isin t_set adj_inv vset_empty vset_inv lookup ?G (fst e)"
    if "fst e \<in> dVs ?D"
    using inv that
    unfolding dfs.DFS_axioms_def Pair_Graph_U_RBT.pair_graph_u_invar_def
    by (simp add: adj_inv_def)
  note dfs = DFS_thms.intro[OF dfs.DFS_axioms DFS_thms_axioms.intro[OF this]]
  have walks: "walk_betw ?X u p v \<longleftrightarrow> vwalk_bet ?D u p v" for u p v
    using graph_abs.walk_betw_iff_vwalk_bet[OF Pair_Graph_U_RBT.graph_abs_ugraph[OF inv]]
    unfolding Pair_Graph_U_RBT.ugraph_abs_digraph_abs[OF inv] same_dgraphabs
    by (simp add: Kruskal_E_to_G_def edges_to_graph_def
                  Kruskal_Graphs_Matroids_proofs.dbltn_set_and_ugraph_abs[OF assms(1)])
  have "input.has_no_cycle (insert {fst e, snd e} ?X) = (\<nexists>p. walk_betw ?X (fst e) p (snd e))"
    if "e \<in> t_set input_G"
  proof-
    have ins: "insert {fst e, snd e} ?X \<subseteq> set_of_pair ` t_set input_G"
      using that sub
      by auto
    have "{fst e, snd e} \<notin> ?X"
      using to_dbltn_inj[of "insert e (t_set S)"] that sub assms(4)
      by auto
    moreover have "\<exists>p. walk_betw ?X (fst e) p (snd e)" if "decycle (insert {fst e, snd e} ?X) u C" for u C
      using input.decycle_edge_path[OF ins that] new_edge_in_decycle[OF _ that] forest
      unfolding input.has_no_cycle_def
      by (blast intro: walk_symmetric)
    ultimately show ?thesis
      using input.has_no_cycle_ex_unique_path[OF ins] ins
      unfolding input.has_no_cycle_def
      by auto
  qed
  thus ?thesis
    using assms(1) G_good sub vertices
      DFS_thms.DFS_correct_1_strong[OF dfs] DFS_thms.DFS_correct_2(1)[OF dfs, of "snd e"]
    by (cases "return (dfs_impl ?G (snd e) (dfs_initial_state (fst e)))")
       (auto simp: local_indep_oracle_def indep Card_Set2_RBT.set_subseteq dfs.Graph.vset.set.invar_insert
           dfs.Graph.vset.set.set_insert dfs_impl_def dfs_initial_state_def DFS_thms.DFS_impl_to_DFS[OF dfs]
           walks[simplified] dest: vwalk_bet_endpoints)
qed
end


locale Kruskal_Proof_Matroid_Edges' = 
Kruskal_Proof_Matroid_Edges where input_G = input_G
for input_G::"(('a::linorder \<times> 'a) \<times> color) tree"+
  fixes c::"('a \<times> 'a) \<Rightarrow> rat" and  order::"('a \<times> 'a ) list"
  assumes non_negative_c:"\<And> e. e \<in> t_set input_G \<Longrightarrow> c e \<ge> 0"
    and order_is_G: "t_set input_G = set order"
    and order_length_is_G_card: "distinct order"
    and G_good: "vset_inv input_G"
begin

lemma best_in_greedy_axioms:
  shows "BestInGreedy_base.BestInGreedy_base_axioms vset_inv t_set input_G
     (Kruskal_Functional.indep_graph_matroid input_G)"
  by(auto simp add:  Matroid_Specs_Inst.invar_def local.indep_graph_matroid_def
      BestInGreedy_base.BestInGreedy_base_axioms_def[OF Kruskal_Greedy.BestInGreedy_base_axioms] G_good Kruskal_Functional.indep_graph_matroid_def
      Matroid_Specs_Inst.finite_setsI)

lemma sort_desc_axioms: "sort_desc_axioms' Kruskal_Greedy.carrier_sorted"
  by (simp add: Kruskal_Greedy.sort_desc_axioms_def insort_key_desc_stable
      length_insort_key_desc set_insort_key_desc sorted_desc_f_insort_key_desc)

lemma indep_system_axioms: 
  shows "Matroid_Specs_Inst.indep_system_axioms input_G
             (Kruskal_Functional.indep_graph_matroid input_G)"
  unfolding  Matroid_Specs_Inst.indep_system_axioms_def
proof(rule conjI[OF _ conjI], goal_cases)
  case 1
  then show ?case 
    by(simp add: Card_Set2_RBT.set_subseteq[OF _ G_good, symmetric]
        Kruskal_Functional.indep_graph_matroid_def
        indep_graph_matroid_def) 
next
  case 2
  show ?case
    using graph_abs.has_no_cycle_indep_ex[OF graph_abs_input_G] graph_abs.has_no_cycle_indep_subset[OF graph_abs_input_G]
    by(auto intro!: exI[of _ Leaf] 
        simp add: Kruskal_Greedy.wrapper_axioms(5) 
        Kruskal_Functional.indep_graph_matroid_def indep_graph_matroid_def G_good)
next
  case 3
  show ?case
    unfolding Kruskal_Functional.indep_graph_matroid_def indep_graph_matroid_def
  proof((rule allI)+, (rule impI)+, goal_cases)
    case (1 X Y)
    have "graph_abs.has_no_cycle ((\<lambda>e. {fst e, snd e}) ` t_set input_G) ((\<lambda>e. {fst e, snd e}) ` t_set Y)"
      using 1(4,3) graph_abs.has_no_cycle_indep_subset[OF 
            graph_abs_input_G, of "(\<lambda>e. {fst e, snd e}) ` t_set X"]
      by(auto simp add: Card_Set2_RBT.set_subseteq [OF 1(2,1)] image_mono G_good)
    moreover have "t_set Y \<subseteq> t_set input_G"
      using "1"(1,2,3,4) Card_Set2_RBT.set_subseteq by blast
    ultimately show ?case by simp
  qed
qed

lemma nonnegative:
  shows " Kruskal_Greedy.nonnegative input_G c"
  by(auto simp add: Kruskal_Greedy.nonnegative_def Pair_Graph_RBT.set.set_isin G_good  non_negative_c )

lemma size_G_length_order:
  shows "size input_G = length order"
  by(simp add:  G_good  Kruskal_Functional.rbt_size_correct distinct_card order_is_G order_length_is_G_card)

lemma valid_order: 
  shows "Kruskal_Greedy.valid_order input_G order"
  by(simp add: Kruskal_Greedy.valid_order_def Pair_Graph_RBT.set.set_isin G_good  non_negative_c 
      size_G_length_order order_is_G)

lemma kruskal_impl_corespondence:
  shows "to_ordinary (kruskal'  input_G (kruskal_init' c order)) =
  kruskal  input_G (kruskal_init c order)"
proof((subst kruskal_def, subst indep'_def[symmetric]), rule Kruskal_Greedy.BestInGreedy_exec_corresp, goal_cases)
  case (1 S x)
  then show ?case 
    by(unfold Kruskal_Functional.local_indep_oracle_def, intro local_indep_oracle_correct)
      (auto simp add: subseteq_def G_good)
next
  case 2
  then show ?case 
    by (simp add: G_good)
next
  case 3
  then show ?case
    by (simp add: best_in_greedy_axioms indep'_def)
next
  case 4
  then show ?case 
    by (simp add: sort_desc_axioms)
next
  case 5
  then show ?case
    by (simp add: indep_system_axioms indep'_def)
next
  case 6
  then show ?case
    by (simp add: nonnegative)
next
  case 7
  then show ?case
    by (simp add: valid_order)
qed

lemma indep_finite: 
  "\<lbrakk>graph_abs.has_no_cycle (to_dbltn ` (t_set input_G)) (to_dbltn ` X);  X \<subseteq> t_set input_G \<rbrakk>
    \<Longrightarrow> finite X"
  using finite_subset graph_abs.has_no_cycle_def graph_abs_input_G 
  by fastforce

definition "has_no_cycle_in_graph E = 
(graph_abs.has_no_cycle (set_of_pair ` t_set input_G ) (set_of_pair ` E) \<and> E \<subseteq> t_set input_G)"

lemma indep_system_order:"indep_system (set order) has_no_cycle_in_graph"
  unfolding has_no_cycle_in_graph_def
proof(rule indep_system.intro, goal_cases)
  case 1
  then show ?case
    by simp
next
  case (2 X)
  then show ?case 
    using order_is_G by blast
next
  case 3
  then show ?case
    using graph_abs.has_no_cycle_indep_ex graph_abs.has_no_cycle_indep_subset graph_abs_input_G
      order_is_G by (force intro: exI[of _ "{}"] simp add: G_good)
next
  case (4 X Y)
  then show ?case 
    by(auto intro: graph_abs.has_no_cycle_indep_subset[OF graph_abs_input_G[OF G_good], simplified order_is_G set_of_pair_def']
        simp add: order_is_G )
qed

interpretation use_greedy_thms_kruskal:
  Use_Greedy_Thms Leaf vset_insert vset_delete isin t_set vset_inv vset_union
  vset_inter vset_diff  size  
  has_no_cycle_in_graph
  input_G c order Kruskal_Greedy.carrier_sorted
  by(intro Use_Greedy_Thms.intro graph_abs.has_no_cycle_indep_subset[OF graph_abs_input_G, simplified order_is_G] indep_finite)
    (auto intro!: Use_Greedy_Thms_axioms.intro
      simp add: Matroid_Specs_Inst.Matroid_Specs_axioms[simplified Matroid_Specs_def]
      G_good non_negative_c order_is_G
      indep_system_order indep_finite 
      order_length_is_G_card sort_desc_axioms has_no_cycle_in_graph_def)

lemma kruskal_returns_basis: "indep_system.basis (t_set input_G)  has_no_cycle_in_graph
 (t_set (result (kruskal input_G (kruskal_init c order))))"
  using order_is_G use_greedy_thms_kruskal.algo_gives_basis
  by(simp add:  kruskal_def Kruskal_Functional.indep_graph_matroid_def local.indep_graph_matroid_def 
      kruskal_init_def has_no_cycle_in_graph_def)

corollary kruskal_returns_spanning_forest: 
  "graph_abs.is_spanning_forest (set_of_pair ` (t_set input_G)) 
   (set_of_pair ` (t_set (result (kruskal input_G (kruskal_init c order)))))"
proof(subst graph_abs.spanning_forest_iff_basis[OF graph_abs_input_G[OF G_good]],
    subst indep_system.basis_def, goal_cases)
  case 1
  then show ?case
    using graph_abs.graph_indep_system graph_abs_input_G by (auto simp add: G_good)
next
  case 2
  show ?case
  proof(rule conjI, goal_cases)
    case 1
    then show ?case 
      using has_no_cycle_in_graph_def indep_system.basis_indep kruskal_returns_basis order_is_G
        use_greedy_thms_kruskal.indep_system by auto
  next
    case 2
    then show ?case 
    proof(rule ballI, rule notI, goal_cases)
      case (1 e)
      then obtain edir where edir_props:"edir \<in> t_set input_G" "set_of_pair edir = e"
        "edir \<notin>  t_set (result (kruskal input_G (kruskal_init c order)))" by auto
      have "graph_abs.has_no_cycle ((\<lambda>e. {fst e, snd e}) ` t_set input_G)
      (set_of_pair` (Set.insert edir (t_set (result (kruskal input_G (kruskal_init c order))))))"
        using "1"(2) edir_props(2) by auto
      moreover have "(Set.insert edir (t_set (result (kruskal input_G (kruskal_init c order)))))
                     \<subseteq> t_set input_G"
        using edir_props(1) has_no_cycle_in_graph_def indep_system.basis_indep indep_system_order
          kruskal_returns_basis order_is_G by auto
      ultimately have "has_no_cycle_in_graph (Set.insert edir (t_set (result (kruskal input_G (kruskal_init c order)))))"
        by (simp add: has_no_cycle_in_graph_def order_is_G)
      moreover have "(Set.insert edir (t_set (result (kruskal input_G (kruskal_init c order))))) \<supset>
                      (t_set (result (kruskal input_G (kruskal_init c order))))"
        using edir_props(3) by blast
      thus ?case
        using calculation edir_props(1) indep_system.basis_def kruskal_returns_basis
          use_greedy_thms_kruskal.indep_system by auto
    qed
  qed
qed

lemma has_no_cycle_in_graph_defines_matroid: 
  "matroid (t_set input_G) has_no_cycle_in_graph"
proof(rule matroid.intro[OF  use_greedy_thms_kruskal.indep_system], rule matroid_axioms.intro, goal_cases)
  case (1 X Y)
  hence XY_in_G:"X \<subseteq> t_set input_G" "Y \<subseteq> t_set input_G" 
    using use_greedy_thms_kruskal.indep_in_input_G by auto
  then obtain e where e_prop:" e\<in> set_of_pair ` X - set_of_pair ` Y"
    "graph_abs.has_no_cycle ((\<lambda>x. {fst x, snd x}) ` t_set input_G)
                    (insert e ((\<lambda>x. {fst x, snd x}) ` ( Y)))"
    using  graph_abs.graph_matroid[OF graph_abs_input_G[OF G_good]] 1
    by(unfold has_no_cycle_in_graph_def matroid_def matroid_axioms_def set_of_pair_def'
        card_image[OF to_dbltn_inj, OF XY_in_G(1), symmetric]
        card_image[OF to_dbltn_inj, OF XY_in_G(2), symmetric]) blast
  then obtain ure where ure:"set_of_pair ure = e" "ure \<in> X - Y" by blast
  show ?case 
    using XY_in_G(1,2) e_prop(2) has_no_cycle_in_graph_def ure(1,2) by (auto intro: bexI[OF _ ure(2)])
qed


lemma rank_quotient_one: "indep_system.rank_quotient (t_set input_G)has_no_cycle_in_graph = 1"
  by(subst Matroids_Theory.indep_system.matroid_iff_rq_eq_1[symmetric])
    (auto simp add: use_greedy_thms_kruskal.indep_system 
      has_no_cycle_in_graph_defines_matroid )

theorem kruskal_is_max:
 "has_no_cycle_in_graph X \<Longrightarrow>
    sum c X \<le> sum c (t_set (result (kruskal  input_G (kruskal_init c order))))"
  unfolding kruskal_def kruskal_init_def Kruskal_Functional.indep_graph_matroid_def indep_graph_matroid_def
  using use_greedy_thms_kruskal.indep_predicate_greedy_correct[of X]
  by(simp add:  rank_quotient_one  has_no_cycle_in_graph_def[simplified order_is_G[symmetric] set_of_pair_def', symmetric])+

definition "max_forest X =
 (graph_abs.is_spanning_forest (set_of_pair ` (t_set input_G)) (set_of_pair ` X) \<and> X \<subseteq> t_set input_G
\<and> (\<forall> Y. graph_abs.is_spanning_forest (set_of_pair ` (t_set input_G)) (set_of_pair ` Y) \<and> Y \<subseteq> t_set input_G \<longrightarrow>
     sum c Y \<le> sum c X))"

corollary kruskal_computes_max_spanning_forest:
  "max_forest (t_set (result (kruskal  input_G (kruskal_init c order))))"
  using kruskal_is_max kruskal_returns_spanning_forest   kruskal_returns_basis
        use_greedy_thms_kruskal.indep_system graph_abs.spanning_forest_alternative graph_abs_input_G
  by(force simp add: has_no_cycle_in_graph_def in_mono indep_system.basis_def G_good  max_forest_def)+

end

locale kruskal_correct =
  fixes G::"(('v::linorder \<times> 'v) \<times> color) tree"
  and c order
  assumes G_good:"\<And>e d. e \<in> t_set G \<Longrightarrow> d \<in> t_set G \<Longrightarrow> prod.swap e \<noteq> d"
                 "vset_inv G" "t_set G = set order" "distinct order"
and pos_c: "\<And>e. e \<in> t_set G \<Longrightarrow> (0::rat) \<le> c e"
begin

interpretation kruskal_proof_matroid_edges: Kruskal_Proof_Matroid_Edges' G 
proof(rule  Kruskal_Proof_Matroid_Edges'.intro, 
all \<open>rule Kruskal_Proof_Matroid_Edges.intro | rule Kruskal_Proof_Matroid_Edges'_axioms.intro\<close>, goal_cases)
  case (1 e d)
  then show ?case 
    using G_good by simp
next
  case (2 e)
  then show ?case 
    by (simp add: pos_c)
next
  case 3
  then show ?case 
    by (simp add: G_good(3))
next
  case 4
  then show ?case
    by (simp add: G_good(4))
next
  case 5
  then show ?case
    by (simp add: G_good(2))
qed

lemmas kruskal_computes_max_spanning_forest = 
  kruskal_proof_matroid_edges.kruskal_computes_max_spanning_forest
end

definition "edges = [(0::nat, 1::nat), (0, 2), (2, 3), (2,4), (2,1), (1,5), (5,8), (8,7), (7,1),
                     (7,2), (7,4), (4,3), (3,4), (3,3), (9, 8), (8, 1), (4,5), (5,10), (10,5), (10,1)]"

definition "G = foldr (\<lambda> x tree. vset_insert x  tree) edges empty"

definition "c_list = [((0::nat, 1::nat), 1::rat), ((0, 2), 0.5), ((2, 3), 5/8), ((2,4), 3), ((2,1), -1/3),
                      ((1,5), 4), ((5,8), 2), ((8,7), 0.1), ((7,1), 1.3),
                     ((7,2), 3), ((7,4), 3), ((4,3), 2), ((3,4), 1), ((3,3), 0), ((9, 8),2.5),
                      ((8, 1), 0), ((4,5), 2), ((5,10), 3), ((10,5), 30), ((10,1), 1000)]"

definition "c_impl = foldr (\<lambda> xy tree. update (prod.fst xy) (prod.snd xy) tree) c_list Leaf"
value "c_impl"

definition "costs  e =  (case (lookup c_impl e) of Some c \<Rightarrow> c | None \<Rightarrow> 0)"

value "kruskal_init' costs edges"
value  "kruskal' G (kruskal_init' costs edges)"
value "inorder (result (kruskal'  G (kruskal_init' costs edges)))"
end