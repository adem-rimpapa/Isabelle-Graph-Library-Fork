theory Kruskal_Imperative
  imports Spanning_Trees.Kruskal
          Separation_Logic_Imperative_HOL_Partial.Sep_Main
          "HOL-Library.Rewrite"
begin

provenance ai_human

no_notation Ref.update (\<open>_ := _\<close> 62)

section \<open>Imperative Kruskal's Algorithm\<close>

subsection \<open>Setup\<close>

text \<open>The imperative state.

  The list of remaining edges of the functional state is refined by an array together with a
  pointer into that array: the part of the array starting at the pointer is the list of
  remaining edges. Advancing in the list is thus implemented by incrementing the pointer.

  The result of the functional state is a pair of the list of chosen edges and a union-find
  structure. The list of chosen edges is refined by an array together with the number of chosen
  edges: the first entries of the array are the chosen edges, in the order in which they are
  chosen. (New edges are prepended to the functional list, so the list is in reverse order.) The
  array is allocated once, at the beginning of the algorithm. The union-find structure (of type
  \<open>'u\<close>) is refined by an imperative union-find structure (of type \<open>'ui\<close>), connected via the
  assertion \<open>uf_assn\<close>.\<close>

record ('e, 'ui) kruskal_state_imp =
  edge_array :: "'e array" edge_ptr :: nat result_array :: "'e array" result_size :: nat
  uf_impl :: 'ui

text \<open>The endpoints of an edge are obtained with \<open>endpoints_impl\<close>, which may read from the heap,
  e.g. from an array holding the endpoints of all edges.

  The array for the chosen edges has the size \<open>max_edges\<close>, and is initialised with \<open>default_edge\<close>,
  which is an arbitrary value.\<close>

locale Kruskal_imp_code =
  fixes s :: 'i
    and max_edges :: nat
    and default_edge :: "'e::{linorder, heap}"
    and uf_init_impl :: "'i \<Rightarrow> 'ui Heap"
    and uf_merge_impl :: "'ui \<Rightarrow> ('v::{linorder, heap}) \<Rightarrow> 'v \<Rightarrow> 'ui Heap"
    and uf_in_same_set_impl :: "'ui \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and endpoints_impl :: "'e \<Rightarrow> ('v \<times> 'v) Heap"
    and sort_desc_impl :: "'ci \<Rightarrow> 'e array \<Rightarrow> 'e array Heap"
begin

subsection \<open>State\<close>

text \<open>The initial state is created from an array holding the list of edges and an imperative
  cost function. The array is sorted in-place, and then becomes the edge array. The array for the
  chosen edges is allocated here.\<close>

definition "kruskal_initial_state_impl c_impl edges_array = do {
  edge_array \<leftarrow> sort_desc_impl c_impl edges_array;
  result_array \<leftarrow> Array.new max_edges default_edge;
  uf \<leftarrow> uf_init_impl s;
  Heap_Monad.return \<lparr> edge_array = edge_array, edge_ptr = 0, result_array = result_array,
    result_size = 0, uf_impl = uf \<rparr>
}"

subsection \<open>Main Algorithm\<close>

partial_function (heap) kruskal_imperative ::
  "('e, 'ui) kruskal_state_imp \<Rightarrow> ('e, 'ui) kruskal_state_imp Heap" where
  "kruskal_imperative state = do {
     len \<leftarrow> Array.len (edge_array state);
     (if edge_ptr state < len then do {
        e \<leftarrow> Array.nth (edge_array state) (edge_ptr state);
        uv \<leftarrow> endpoints_impl e;
        b \<leftarrow> uf_in_same_set_impl (uf_impl state) (fst uv) (snd uv);
        (if \<not> b then do {
           uf \<leftarrow> uf_merge_impl (uf_impl state) (fst uv) (snd uv);
           Array.upd (result_size state) e (result_array state);
           kruskal_imperative (state
             \<lparr>edge_ptr := edge_ptr state + 1, result_size := result_size state + 1,
              uf_impl := uf\<rparr>)
         }
         else
           kruskal_imperative (state \<lparr>edge_ptr := edge_ptr state + 1\<rparr>))
      }
      else Heap_Monad.return state)
  }"

text \<open>The complete algorithm returns the array of chosen edges and the number of chosen edges.
  Only the entries of the array below this number are meaningful. For a graph that is not
  connected, there may be fewer chosen edges than \<open>max_edges\<close>.\<close>

definition "kruskal_imperative' c_impl edges_array = do {
  state \<leftarrow> kruskal_initial_state_impl c_impl edges_array;
  state' \<leftarrow> kruskal_imperative state;
  Heap_Monad.return (result_array state', result_size state')
}"

lemmas [code] = kruskal_imperative.simps kruskal_initial_state_impl_def kruskal_imperative'_def

end

subsection \<open>Refinement of the Functional Algorithm\<close>

text \<open>We assume imperative implementations of the union-find operations, together with Hoare
  triples relating them to their functional counterparts. They are only required to work on
  union-find structures satisfying the invariant and on elements of the universe.

  The operation \<open>endpoints_impl\<close> refines the functional function \<open>endpoints\<close>. It is only required
  to work on the edges in \<open>order\<close>. The data on the heap that it reads are described by the
  assertion \<open>endpoints_assn\<close>. For example, if edges are natural numbers, the endpoints can be
  stored in an array of pairs, indexed by the edges.

  The array for the chosen edges has to be large enough for a spanning tree of the universe, i.e.
  its size \<open>max_edges\<close> must be at least the number of vertices minus one.

  As in \<open>BestInGreedy_Imperative\<close>, we additionally assume an imperative cost function
  \<open>c_impl\<close> (of type \<open>'ci\<close>), which refines the functional cost function \<open>c\<close> via the assertion
  \<open>cost_assn\<close>, and an imperative sorting function \<open>sort_desc_impl\<close>, which sorts an array of
  edges in \<open>order\<close> in-place and only reads the cost function. For example, \<open>c_impl\<close> can be an
  array of costs on the heap, indexed by the edges.\<close>

locale Kruskal_imp = Kruskal_thms
  where lookup = "lookup :: 'adjmap \<Rightarrow> ('v::{linorder, heap}) \<Rightarrow> 'vset option"
    and uf_invar = "uf_invar :: 'u \<Rightarrow> 'i \<Rightarrow> bool"
    and order = "order :: ('e::{linorder, heap}) list" +
  Kruskal_imp_code where uf_init_impl = "uf_init_impl :: 'i \<Rightarrow> 'ui Heap"
    and endpoints_impl = "endpoints_impl :: 'e \<Rightarrow> ('v \<times> 'v) Heap"
    and sort_desc_impl = "sort_desc_impl :: 'ci \<Rightarrow> 'e array \<Rightarrow> 'e array Heap"
  for lookup uf_invar order uf_init_impl endpoints_impl sort_desc_impl +
  fixes uf_assn :: "'u \<Rightarrow> 'ui \<Rightarrow> assn"
    and endpoints_assn :: assn
    and cost_assn :: "('e \<Rightarrow> rat) \<Rightarrow> 'ci \<Rightarrow> assn"
  assumes uf_init_impl_rule[sep_heap_rules]:
    "<emp> uf_init_impl s <uf_assn (uf_init s)>"
  and uf_merge_impl_rule[sep_heap_rules]:
    "\<lbrakk>uf_invar u s; x \<in> uf_set s; y \<in> uf_set s\<rbrakk> \<Longrightarrow>
      <uf_assn u ui> uf_merge_impl ui x y <uf_assn (merge u x y)>"
  and uf_in_same_set_impl_rule[sep_heap_rules]:
    "\<lbrakk>uf_invar u s; x \<in> uf_set s; y \<in> uf_set s\<rbrakk> \<Longrightarrow>
      <uf_assn u ui> uf_in_same_set_impl ui x y <\<lambda>r. uf_assn u ui * \<up>(r = in_same_set u x y)>"
  and endpoints_impl_rule[sep_heap_rules]:
    "e \<in> set order \<Longrightarrow>
      <endpoints_assn> endpoints_impl e <\<lambda>r. endpoints_assn * \<up>(r = endpoints e)>"
  and sort_desc_impl_rule[sep_heap_rules]:
    "set es \<subseteq> set order \<Longrightarrow>
      <cost_assn c c_impl * edges_array \<mapsto>\<^sub>a es> sort_desc_impl c_impl edges_array
      <\<lambda>r. cost_assn c c_impl * edges_array \<mapsto>\<^sub>a sort_desc c es * \<up>(r = edges_array)>"
  and finite_universe: "finite (uf_set s)"
  and max_edges_bound: "card (uf_set s) - 1 \<le> max_edges"
begin

lemma order_endpoints_in_universe[simp]:
  "e \<in> set order \<Longrightarrow> fst (endpoints e) \<in> uf_set s"
  "e \<in> set order \<Longrightarrow> snd (endpoints e) \<in> uf_set s"
  using order_edge_props(3,4)[of e "fst (endpoints e)" "snd (endpoints e)"] by auto

subsubsection \<open>The Array of Chosen Edges\<close>

text \<open>The first entries of the array are the chosen edges, in the order in which they are chosen,
  i.e. in the reverse order of the functional list.\<close>

definition "result_assn R Ra = (\<exists>\<^sub>Ars. Ra \<mapsto>\<^sub>a rs
  * \<up>(length rs = max_edges \<and> length R \<le> max_edges \<and> take (length R) rs = rev R))"

lemma result_new_rule: "<emp> Array.new max_edges default_edge <result_assn []>"
  unfolding result_assn_def by sep_auto

text \<open>There is always space for another edge: initially, every vertex is a set of the union-find
  structure, and every chosen edge merges two different sets. Hence, the number of chosen edges
  plus the number of sets is the number of vertices. If an edge is chosen, there are at least two
  sets, i.e. at most \<open>card (uf_set s) - 2\<close> edges have been chosen before.\<close>

definition "count_invar R u \<longleftrightarrow> length R + card (set_of_sets u) = card (uf_set s)"

lemma count_invar_init: "count_invar [] (uf_init s)"
  by (simp add: count_invar_def uf.card_set_of_sets_init)

lemma count_invar_insert:
  assumes "count_invar R u" "uf_invar u s" "e \<in> set order"
    "\<not> in_same_set u (fst (endpoints e)) (snd (endpoints e))"
  shows "count_invar (e # R) (merge u (fst (endpoints e)) (snd (endpoints e)))"
    "length R < max_edges"
  using uf.card_set_of_sets_merge[OF assms(2) finite_universe _ _ assms(4)] assms(1,3)
    max_edges_bound
  by (simp_all add: count_invar_def)

lemma result_upd_rule:
  "\<lbrakk>count_invar R u; uf_invar u s; e \<in> set order;
    \<not> in_same_set u (fst (endpoints e)) (snd (endpoints e))\<rbrakk> \<Longrightarrow>
    <result_assn R Ra> Array.upd (length R) e Ra <\<lambda>_. result_assn (e # R) Ra>"
  using count_invar_insert(2)[of R u e]
  unfolding result_assn_def by (sep_auto simp: take_Suc_conv_app_nth list_update_append)

subsubsection \<open>The State\<close>

text \<open>The edge array \<open>ea\<close> holds the list \<open>es\<close>, whose suffix starting at the pointer is the list of
  remaining edges. The main loop only reads the edge array, so \<open>ea\<close> and \<open>es\<close> do not change. They are
  parameters of the assertion, so that the caller still knows the content of its array afterwards.
  The invariant of the union-find structure is preserved by merging any two vertices of the
  universe, so it suffices to know that all remaining edges are edges of the graph.
  The data of the endpoints is not part of the state, since it is only read.\<close>

definition "kruskal_state_assn ea es state si \<equiv>
    ea \<mapsto>\<^sub>a es
  * \<up>(edge_array si = ea \<and> edge_ptr si \<le> length es \<and> drop (edge_ptr si) es = carrier_list state)
  * result_assn (fst (result state)) (result_array si)
  * uf_assn (snd (result state)) (uf_impl si)
  * \<up>(result_size si = length (fst (result state)) \<and> uf_invar (snd (result state)) s
      \<and> count_invar (fst (result state)) (snd (result state))
      \<and> set (carrier_list state) \<subseteq> set order)"

lemma set_sort_desc_order: "set (sort_desc c order) = set order"
  using sort_desc_axioms by (simp add: sort_desc_axioms_def)

lemma kruskal_initial_state_rule[sep_heap_rules]:
  "<cost_assn c c_impl * edges_array \<mapsto>\<^sub>a order>
     kruskal_initial_state_impl c_impl edges_array
   <\<lambda>si. cost_assn c c_impl
     * kruskal_state_assn edges_array (sort_desc c order) (kruskal_greedy.initial_state' c order) si>"
  unfolding kruskal_initial_state_impl_def kruskal_greedy.initial_state'_def kruskal_state_assn_def
  by (sep_auto heap: result_new_rule
      simp: uf.uf_init_invar count_invar_init set_sort_desc_order kruskal_wrapper_empty_def)

text \<open>Reading the head of the remaining edges from the array.\<close>

lemma drop_eq_Cons_conv:
  "drop p ys = x # xs \<longleftrightarrow> p < length ys \<and> ys ! p = x \<and> drop (Suc p) ys = xs"
  by (metis Cons_nth_drop_Suc drop_all leI list.distinct(1) list.inject)

lemma kruskal_imperative_rule[sep_heap_rules]:
  "<endpoints_assn * kruskal_state_assn ea es state statei>
     kruskal_imperative statei
   <\<lambda>ri. endpoints_assn * kruskal_state_assn ea es (kruskal_greedy.BestInGreedy_exec state) ri>"
proof (induction arbitrary: state statei rule: kruskal_imperative.fixp_induct)
  case 1
  then show ?case by simp
next
  case 2
  then show ?case by simp
next
  case (3 f)

  note IH = "3.IH"[of "\<lparr>carrier_list = cl, result = (R, uf)\<rparr>"
                     "\<lparr>edge_array = ea', edge_ptr = p, result_array = ra, result_size = k,
                       uf_impl = ui\<rparr>"
                     for cl R uf ea' p ra k ui]
  note IH[sep_heap_rules] = IH[unfolded kruskal_state_assn_def, simplified, rule_format]

  let "<?P> ?body <\<lambda>r. ?post (kruskal_greedy.BestInGreedy_exec state) r>" = ?case
  define P where "P = ?P"
  define body where "body = ?body"
  define post where "post = ?post"

  note IMP_DEFS = P_def body_def post_def kruskal_state_assn_def

  show "<P> body <\<lambda>r. post (kruskal_greedy.BestInGreedy_exec state) r>"
    apply (cases state; cases statei; simp)
    subgoal for carrier_list result edge_array edge_ptr result_array result_size uf_impl
      apply (cases result; simp)
      subgoal for R uf
        (* The functional algorithm controls the case split. *)
        apply (rewrite in "<_> _ <\<hole>>" kruskal_greedy.BestInGreedy_exec.simps)
        apply (clarsimp split!: list.split if_split
            simp: Let_def kruskal_oracle_def kruskal_wrapper_insert_def)

        subgoal (* no edges left *)
          unfolding IMP_DEFS by sep_auto

        subgoal (* the edge would close a cycle *)
          unfolding IMP_DEFS by (sep_auto simp: drop_eq_Cons_conv)

        subgoal (* the edge connects two different components *)
          unfolding IMP_DEFS
          by (sep_auto heap: result_upd_rule
              simp: drop_eq_Cons_conv uf.merge_invar count_invar_insert(1))
        done
      done
    done
qed

text \<open>The imperative algorithm returns an array holding the edges computed by the functional
  algorithm, and their number. The caller's array holds the sorted list of edges afterwards.\<close>

lemma kruskal_imperative'_rule[sep_heap_rules]:
  "<cost_assn c c_impl * endpoints_assn * edges_array \<mapsto>\<^sub>a order>
     kruskal_imperative' c_impl edges_array
   <\<lambda>(Ra, k). cost_assn c c_impl * endpoints_assn * edges_array \<mapsto>\<^sub>a sort_desc c order
     * result_assn (kruskal_result c) Ra
     * \<up>(k = length (kruskal_result c)) * true>"
  unfolding kruskal_imperative'_def kruskal_def
  by (sep_auto simp: kruskal_state_assn_def)

subsection \<open>Correctness\<close>

text \<open>The chosen edges are the first \<open>k\<close> entries of the returned array. The edge array is sorted
  in-place, and otherwise left unchanged.\<close>

theorem kruskal_imperative'_correct:
  assumes "\<And>e. e \<in> set order \<Longrightarrow> c e \<ge> 0"
  shows
    "<cost_assn c c_impl * endpoints_assn * edges_array \<mapsto>\<^sub>a order>
       kruskal_imperative' c_impl edges_array
     <\<lambda>(Ra, k). cost_assn c c_impl * endpoints_assn * edges_array \<mapsto>\<^sub>a sort_desc c order
       * (\<exists>\<^sub>Ars. Ra \<mapsto>\<^sub>a rs * \<up>(
         length rs = max_edges \<and> k \<le> max_edges
       \<and> set (take k rs) \<subseteq> set order
       \<and> graph_abs.is_spanning_forest E (set_of_edge ` set (take k rs))
       \<and> (\<forall>X. X \<subseteq> set order \<and> graph_abs.has_no_cycle E (set_of_edge ` X) \<longrightarrow>
            sum c X \<le> sum c (set (take k rs))))) * true>"
  by (rule ht_cons_post_prec[OF kruskal_imperative'_rule])
    (sep_auto simp: result_assn_def kruskal_subset[OF assms] kruskal_spanning_forest[OF assms]
      kruskal_max_weight[OF assms])

end

end
