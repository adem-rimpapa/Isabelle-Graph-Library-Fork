theory Hopcroft_Karp_DFS_Imperative
  imports Hopcroft_Karp.Hopcroft_Karp_DFS Data_Structures.Fixed_Univ_Set_Specs_Imp
    Data_Structures.Bounded_Stack_Specs_Imp
begin

provenance ai

section \<open>Imperative Refinement of the Depth-First Search of a Phase\<close>

text \<open>The depth-first search of @{locale Hopcroft_Karp_DFS}, i.e.\ the iterator skeleton with the
  target test as its stopping condition, refined to Imperative HOL. The stack is an imperative
  bounded stack (@{locale bounded_stack_imp}), the seen set an imperative fixed-universe set
  (@{locale fixed_univ_set_basic_imp}), and the iterators an imperative collection of cursors.

  The iterators of the phase and the target test read the matching and the distances, which
  the phase owns. They are therefore specified relative to a context assertion
  @{term ctx_assn}, which they leave unchanged, as the input of the imperative top loop. The
  context depends on the handle of the iterators, which also gives the target test access to the
  data of the phase.

  The search does not allocate, and it does not return the path that it found: when it stops at
  a target, the path is the content of the stack, from the bottom to the top. The caller copies
  it from there.\<close>

subsection \<open>Stacks described by lists\<close>

context bounded_stack_imp
begin

text \<open>The stack, described by the list of its elements, top first.\<close>

definition "stack_list_assn xs Ki = (\<exists>\<^sub>AS. stack_assn S Ki * \<up>(stack_invar S) * \<up>(stack_abstract S = xs))"

lemma stack_is_empty_list_rule:
  "<stack_list_assn xs Ki> stack_is_empty_imp Ki <\<lambda>r. stack_list_assn xs Ki * \<up>(r \<longleftrightarrow> xs = [])>"
  unfolding stack_list_assn_def
  by (sep_auto simp: stack_is_empty)

lemma stack_top_list_rule:
  "xs = v # vs \<Longrightarrow> <stack_list_assn xs Ki> stack_top_imp Ki <\<lambda>r. stack_list_assn xs Ki * \<up>(r = v)>"
  unfolding stack_list_assn_def
  by (sep_auto simp: stack_top)

lemma stack_push_list_rule:
  "length xs < cap \<Longrightarrow> <stack_list_assn xs Ki> stack_push_imp Ki x <\<lambda>_. stack_list_assn (x # xs) Ki>"
  unfolding stack_list_assn_def
  by (sep_auto simp: stack_push)

lemma stack_pop_list_rule:
  "xs = v # vs \<Longrightarrow> <stack_list_assn xs Ki> stack_pop_imp Ki <\<lambda>_. stack_list_assn vs Ki>"
  unfolding stack_list_assn_def
  by (sep_auto simp: stack_pop)

end

subsection \<open>The program\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS_imp_code =
  fixes target_imp :: "'ci \<Rightarrow> 'v::heap \<Rightarrow> bool Heap"
    and nbs_has_imp :: "'ci \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and nbs_current_imp :: "'ci \<Rightarrow> 'v \<Rightarrow> 'v Heap"
    and nbs_move_imp :: "'ci \<Rightarrow> 'v \<Rightarrow> unit Heap"
    and seen_isin_imp :: "'si \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and seen_insert_imp :: "'v \<Rightarrow> 'si \<Rightarrow> unit Heap"
    and stack_is_empty_imp :: "'ki \<Rightarrow> bool Heap"
    and stack_top_imp :: "'ki \<Rightarrow> 'v Heap"
    and stack_push_imp :: "'ki \<Rightarrow> 'v \<Rightarrow> unit Heap"
    and stack_pop_imp :: "'ki \<Rightarrow> unit Heap"
begin

partial_function \<^marker>\<open>provenance ai_human\<close> (heap) dfs_loop_imp :: "'ci \<Rightarrow> 'si \<Rightarrow> 'ki \<Rightarrow> bool Heap" where
  "dfs_loop_imp Ci Si Ki = do {
     e \<leftarrow> stack_is_empty_imp Ki;
     if e then return False
     else do {
       v \<leftarrow> stack_top_imp Ki;
       t \<leftarrow> target_imp Ci v;
       if t then return True
       else do {
         b \<leftarrow> nbs_has_imp Ci v;
         if b then do {
           u \<leftarrow> nbs_current_imp Ci v;
           nbs_move_imp Ci v;
           s \<leftarrow> seen_isin_imp Si u;
           if s then dfs_loop_imp Ci Si Ki
           else do {
             stack_push_imp Ki u;
             seen_insert_imp u Si;
             dfs_loop_imp Ci Si Ki } }
         else do {
           stack_pop_imp Ki;
           dfs_loop_imp Ci Si Ki } } } }"

text \<open>A search from the root @{term src}, with an empty stack. It returns whether it found a
  target.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "dfs_imp src Ci Si Ki = do {
   stack_push_imp Ki src;
   seen_insert_imp src Si;
   dfs_loop_imp Ci Si Ki }"

end

subsection \<open>The proof locale\<close>

text \<open>The iterators and the target test are specified relative to the context
  @{term ctx_assn}, for the vertices of the graph, which are the only vertices that the search
  visits. The capacity of the stack must be at least the number of vertices.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_DFS_imp =
  Hopcroft_Karp_DFS mate_K nil mate_invar mate_matching mate_get G L R dist_lookup M nbs_invar
    nbs_abstract nbs_current nbs_has nbs_iterated nbs_remaining nbs_move K seen_invar seen_abstract
    seen_empty seen_insert seen_delete seen_isin U dists +
  seen_imp: fixed_univ_set_basic_imp where U = U and fixed_univ_set_invar = seen_invar
    and fixed_univ_set_abstract = seen_abstract and fixed_univ_set_empty = seen_empty
    and fixed_univ_set_insert = seen_insert and fixed_univ_set_delete = seen_delete
    and fixed_univ_set_isin = seen_isin and fixed_univ_set_assn = seen_assn
    and fixed_univ_set_insert_imp = seen_insert_imp and fixed_univ_set_delete_imp = seen_delete_imp
    and fixed_univ_set_isin_imp = seen_isin_imp +
  stk: bounded_stack_imp cap stack_invar stack_abstract stack_empty stack_push stack_pop stack_top
    stack_is_empty stack_assn stack_empty_imp stack_push_imp stack_pop_imp stack_top_imp
    stack_is_empty_imp +
  code: Hopcroft_Karp_DFS_imp_code target_imp nbs_has_imp nbs_current_imp nbs_move_imp
    seen_isin_imp seen_insert_imp stack_is_empty_imp stack_top_imp stack_push_imp stack_pop_imp
  for mate_K :: "'v::heap set" and nil mate_invar mate_matching mate_get G L R dist_lookup M
    and nbs_invar nbs_abstract nbs_current nbs_has nbs_iterated nbs_remaining nbs_move K
    and seen_invar seen_abstract seen_empty seen_insert seen_delete seen_isin U dists
    and seen_assn seen_insert_imp seen_delete_imp seen_isin_imp
    and cap stack_invar and stack_abstract :: "'s \<Rightarrow> 'v list"
    and stack_empty stack_push stack_pop stack_top stack_is_empty
    and stack_assn stack_empty_imp stack_push_imp stack_pop_imp stack_top_imp stack_is_empty_imp
    and target_imp nbs_has_imp nbs_current_imp nbs_move_imp +
  fixes ctx_assn and nbs_assn
  assumes dfs_axiom: Hopcroft_Karp_DFS_axiom
    and cap: "card (L \<union> R) \<le> cap"
    and target_rule:
      "v \<in> L \<union> R \<Longrightarrow> <ctx_assn Ci> target_imp Ci v <\<lambda>r. ctx_assn Ci * \<up>(r = target v)>"
    and nbs_has_rule:
      "\<lbrakk>nbs_invar C; v \<in> L \<union> R\<rbrakk> \<Longrightarrow>
       <ctx_assn Ci * nbs_assn C Ci> nbs_has_imp Ci v
       <\<lambda>r. ctx_assn Ci * nbs_assn C Ci * \<up>(r = nbs_has C v)>"
    and nbs_current_rule:
      "\<lbrakk>nbs_invar C; v \<in> L \<union> R; nbs_remaining C v \<noteq> {}\<rbrakk> \<Longrightarrow>
       <ctx_assn Ci * nbs_assn C Ci> nbs_current_imp Ci v
       <\<lambda>r. ctx_assn Ci * nbs_assn C Ci * \<up>(r = nbs_current C v)>"
    and nbs_move_rule:
      "\<lbrakk>nbs_invar C; v \<in> L \<union> R; nbs_remaining C v \<noteq> {}\<rbrakk> \<Longrightarrow>
       <ctx_assn Ci * nbs_assn C Ci> nbs_move_imp Ci v <\<lambda>_. ctx_assn Ci * nbs_assn (nbs_move C v) Ci>"
begin

sublocale Hopcroft_Karp_DFS_thms
  by unfold_locales (rule dfs_axiom)

subsection \<open>Correctness\<close>

definition "dfs_state_assn s Ci Si Ki =
  nbs_assn (it_cursors s) Ci * seen_assn (it_seen s) Si * stk.stack_list_assn (it_stack s) Ki"

lemma stack_bound:
  assumes "distinct (u # xs)" "set (u # xs) \<subseteq> L \<union> R"
  shows "length xs < cap"
proof-
  have "card (set (u # xs)) \<le> card (L \<union> R)"
    using assms(2) input_props(2,3)
    by (intro card_mono) auto
  thus ?thesis
    using distinct_card[OF assms(1)] cap
    by simp
qed

lemmas stack_list_rules =
  stk.stack_is_empty_list_rule stk.stack_top_list_rule stk.stack_push_list_rule
  stk.stack_pop_list_rule

lemma \<^marker>\<open>provenance ai_human\<close> dfs_loop_imp_rule:
  assumes "Hopcroft_Karp_DFS_dom s" "skel.invar_1 s" "skel.invar_cursors s" "skel.invar_seen_stack s"
    "set (it_stack s) \<subseteq> L \<union> R"
  shows "<ctx_assn Ci * dfs_state_assn s Ci Si Ki> code.dfs_loop_imp Ci Si Ki
         <\<lambda>r. ctx_assn Ci * dfs_state_assn (Hopcroft_Karp_DFS s) Ci Si Ki *
              \<up>(r \<longleftrightarrow> it_stack (Hopcroft_Karp_DFS s) \<noteq> [])>"
  using assms(2-)
proof(induction rule: skel.DFS_Iter_Skel_induct[OF assms(1)])
  case (1 s)
  note [sep_heap_rules] = stack_list_rules
  have inv: "seen_invar (it_seen s)" "nbs_invar (it_cursors s)" "distinct (it_stack s)"
    "set (it_stack s) \<subseteq> seen_abstract (it_seen s)" "set (it_stack s) \<subseteq> K"
    using 1(5,7)
    by (auto simp: skel.invar_1_def skel.invar_seen_stack_def)
  show ?case
  proof(rule skel.DFS_Iter_Skel_cases[of s])
    assume c: "skel.DFS_Iter_Skel_ret_1_conds s"
    hence "it_stack s = []" "Hopcroft_Karp_DFS s = s"
      using skel.DFS_Iter_Skel_simps(4)[OF 1(1)]
      by (auto simp: skel.DFS_Iter_Skel_ret_1_conds_def skel.DFS_Iter_Skel_ret1_def hk_on_empty_def)
    thus ?thesis
      unfolding dfs_state_assn_def
      by (subst code.dfs_loop_imp.simps) sep_auto
  next
    assume c: "skel.DFS_Iter_Skel_ret_2_conds s"
    then obtain v stack_tl where st: "it_stack s = v # stack_tl" "hk_found s"
      by (elim skel.DFS_Iter_Skel_ret_2_conds)
    have res: "Hopcroft_Karp_DFS s = s"
      using skel.DFS_Iter_Skel_simps(5)[OF 1(1) c]
      by (simp add: skel.DFS_Iter_Skel_ret2_def hk_on_found_def)
    have "v \<in> L \<union> R" "target v"
      using 1(8) st hk_found_target[of s]
      by auto
    thus ?thesis
      unfolding dfs_state_assn_def res
      by (subst code.dfs_loop_imp.simps) (sep_auto heap: target_rule simp: st(1))
  next
    assume c: "skel.DFS_Iter_Skel_call_1_conds s"
    then obtain v stack_tl where st: "it_stack s = v # stack_tl" "\<not> hk_found s"
      "nbs_has (it_cursors s) v" "\<not> seen_isin (it_seen s) (nbs_current (it_cursors s) v)"
      by (elim skel.DFS_Iter_Skel_call_1_conds)
    obtain u where u_eq: "nbs_current (it_cursors s) v = u"
      by blast
    have cur: "v \<in> K" "nbs_remaining (it_cursors s) v \<noteq> {}" "(v, u) \<in> layered_graph"
      using skel.current_props[OF 1(5-7) st(1,3)]
      by (simp_all add: u_eq)
    have u: "u \<in> L \<union> R" "u \<in> U" "u \<notin> seen_abstract (it_seen s)"
      using cur(3) layered_graph_vertices skel.DFS_Iter_Skel_axiom_props(3) st(4) inv(1)
      by (auto simp: u_eq[symmetric])
    have v: "v \<in> L \<union> R" "\<not> target v"
      using 1(8) st(1,2) hk_found_target[of s]
      by auto
    have hu: "\<not> seen_isin (it_seen s) u"
      using st(4)
      by (simp add: u_eq)
    have len: "length (it_stack s) < cap"
      using stack_bound[of u "it_stack s"] u inv(3,4) 1(8)
      by auto
    have upd: "skel.DFS_Iter_Skel_upd1 s =
      s \<lparr>it_stack := u # it_stack s, it_seen := seen_insert u (it_seen s),
         it_cursors := nbs_move (it_cursors s) v\<rparr>"
      by (simp add: skel.DFS_Iter_Skel_upd1_def Let_def st(1) u_eq)
    have res: "Hopcroft_Karp_DFS s = Hopcroft_Karp_DFS (skel.DFS_Iter_Skel_upd1 s)"
      by (rule skel.DFS_Iter_Skel_simps(1)[OF 1(1) c])
    have stk': "set (it_stack (skel.DFS_Iter_Skel_upd1 s)) \<subseteq> L \<union> R"
      using upd u(1) 1(8)
      by simp
    note IH = 1(2)[OF c skel.invar_1_holds_1[OF c 1(5-7)] skel.invar_cursors_holds_1[OF c 1(5-7)]
                     skel.invar_seen_stack_holds_1[OF c 1(5-7)] stk', unfolded res[symmetric],
                   unfolded upd dfs_state_assn_def, simplified]
    note rules = target_rule[OF v(1)] nbs_has_rule[OF inv(2) v(1)]
      nbs_current_rule[OF inv(2) v(1) cur(2)] nbs_move_rule[OF inv(2) v(1) cur(2)]
    show ?thesis
      unfolding dfs_state_assn_def st(1)
      using len[unfolded st(1)]
      apply(subst code.dfs_loop_imp.simps)
      apply(sep_auto heap: rules simp: u_eq hu st(3) v(2) inv(1) u(2))
      by (sep_auto heap: IH[unfolded st(1)] simp: st(3))
  next
    assume c: "skel.DFS_Iter_Skel_call_2_conds s"
    then obtain v stack_tl where st: "it_stack s = v # stack_tl" "\<not> hk_found s"
      "nbs_has (it_cursors s) v" "seen_isin (it_seen s) (nbs_current (it_cursors s) v)"
      by (elim skel.DFS_Iter_Skel_call_2_conds)
    have cur: "v \<in> K" "nbs_remaining (it_cursors s) v \<noteq> {}"
      using skel.current_props[OF 1(5-7) st(1,3)]
      by simp_all
    have v: "v \<in> L \<union> R" "\<not> target v"
      using 1(8) st(1,2) hk_found_target[of s]
      by auto
    have upd: "skel.DFS_Iter_Skel_upd2 s = s \<lparr>it_cursors := nbs_move (it_cursors s) v\<rparr>"
      by (simp add: skel.DFS_Iter_Skel_upd2_def st(1))
    have res: "Hopcroft_Karp_DFS s = Hopcroft_Karp_DFS (skel.DFS_Iter_Skel_upd2 s)"
      by (rule skel.DFS_Iter_Skel_simps(2)[OF 1(1) c])
    have stk': "set (it_stack (skel.DFS_Iter_Skel_upd2 s)) \<subseteq> L \<union> R"
      using upd 1(8)
      by simp
    note IH = 1(3)[OF c skel.invar_1_holds_2[OF c 1(5-7)] skel.invar_cursors_holds_2[OF c 1(5-7)]
                     skel.invar_seen_stack_holds_2[OF c 1(5-7)] stk', unfolded res[symmetric],
                   unfolded upd dfs_state_assn_def, simplified]
    have "nbs_current (it_cursors s) v \<in> U"
      using skel.current_props(4)[OF 1(5-7) st(1,3)] skel.DFS_Iter_Skel_axiom_props(3)
      by blast
    note rules = target_rule[OF v(1)] nbs_has_rule[OF inv(2) v(1)]
      nbs_current_rule[OF inv(2) v(1) cur(2)] nbs_move_rule[OF inv(2) v(1) cur(2)]
    show ?thesis
      unfolding dfs_state_assn_def st(1)
      using \<open>nbs_current (it_cursors s) v \<in> U\<close>
      apply(subst code.dfs_loop_imp.simps)
      apply(sep_auto heap: rules simp: st(3,4) v(2) inv(1))
      by (sep_auto heap: IH[unfolded st(1)] simp: st(3,4))
  next
    assume c: "skel.DFS_Iter_Skel_call_3_conds s"
    then obtain v stack_tl where st: "it_stack s = v # stack_tl" "\<not> hk_found s"
      "\<not> nbs_has (it_cursors s) v"
      by (elim skel.DFS_Iter_Skel_call_3_conds)
    have v: "v \<in> L \<union> R" "\<not> target v" "v \<in> K"
      using 1(8) st(1,2) hk_found_target[of s] inv(5)
      by auto
    have upd: "skel.DFS_Iter_Skel_upd3 s = s \<lparr>it_stack := stack_tl\<rparr>"
      by (simp add: skel.DFS_Iter_Skel_upd3_def st(1) hk_on_backtrack_def)
    have res: "Hopcroft_Karp_DFS s = Hopcroft_Karp_DFS (skel.DFS_Iter_Skel_upd3 s)"
      by (rule skel.DFS_Iter_Skel_simps(3)[OF 1(1) c])
    have stk': "set (it_stack (skel.DFS_Iter_Skel_upd3 s)) \<subseteq> L \<union> R"
      using upd 1(8) st(1)
      by simp
    note IH = 1(4)[OF c skel.invar_1_holds_3[OF c 1(5,7)] skel.invar_cursors_holds_3[OF c 1(5,7,6)]
                     skel.invar_seen_stack_holds_3[OF c 1(5,7)] stk', unfolded res[symmetric],
                   unfolded upd dfs_state_assn_def, simplified]
    note rules = target_rule[OF v(1)] nbs_has_rule[OF inv(2) v(1)]
    show ?thesis
      unfolding dfs_state_assn_def st(1)
      apply(subst code.dfs_loop_imp.simps)
      apply(sep_auto heap: rules simp: st(3) v(2))
      by (sep_auto heap: IH)
  qed
qed

text \<open>A search from a root that is not seen yet, with an empty stack, between two searches of a
  phase. Afterwards, the stack holds the path that the search found, from the root at the bottom
  to a target on top, or is empty if there is none; this is the path of
  @{const Hopcroft_Karp_DFS_run}.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> dfs_imp_rule:
  assumes "invar_search seen cursors" "src \<in> L \<union> R" "src \<notin> seen_abstract seen"
  defines "s \<equiv> Hopcroft_Karp_DFS (initial_state src seen cursors)"
  shows "<ctx_assn Ci * nbs_assn cursors Ci * seen_assn seen Si * stk.stack_list_assn [] Ki>
         code.dfs_imp src Ci Si Ki
         <\<lambda>r. ctx_assn Ci * dfs_state_assn s Ci Si Ki * \<up>(r \<longleftrightarrow> it_stack s \<noteq> [])>"
proof-
  note init = initial_state_props(1-3)[OF assms(1-3)]
  have stk: "set (it_stack (initial_state src seen cursors)) \<subseteq> L \<union> R"
    using assms(2)
    by (simp add: initial_state_def)
  have loop: "<ctx_assn Ci * nbs_assn cursors Ci * seen_assn (seen_insert src seen) Si *
                stk.stack_list_assn [src] Ki>
               code.dfs_loop_imp Ci Si Ki
               <\<lambda>r. ctx_assn Ci * dfs_state_assn s Ci Si Ki * \<up>(r \<longleftrightarrow> it_stack s \<noteq> [])>"
    using dfs_loop_imp_rule[OF Hopcroft_Karp_DFS_terminates[OF assms(1-3)] init stk, of Ci Si Ki]
    by (simp add: s_def dfs_state_assn_def initial_state_def mult.assoc)
  have pre: "seen_invar seen" "src \<in> U"
    using assms(1,2) input_props(5)
    by (auto simp: invar_search_def)
  have "length ([]::'v list) < cap"
    using stack_bound[of src "[]"] assms(2)
    by simp
  thus ?thesis
    unfolding code.dfs_imp_def
    using pre
    by (sep_auto heap: stk.stack_push_list_rule loop)
qed

lemma dfs_run_eq:
  "Hopcroft_Karp_DFS_run src seen cursors =
     (let s = Hopcroft_Karp_DFS (initial_state src seen cursors)
      in (if it_stack s = [] then None else Some (rev (it_stack s)), it_seen s, it_cursors s))"
  by (simp add: Hopcroft_Karp_DFS_run_def)

end

end
