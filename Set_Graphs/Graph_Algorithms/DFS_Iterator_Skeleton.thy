theory DFS_Iterator_Skeleton
  imports Directed_Set_Graphs.Vwalk Data_Structures.Iterable_Set_Specs
    Data_Structures.Fixed_Univ_Set_Specs AI_Provenance.Provenance
begin

provenance ai

section \<open>A Depth-First Search Skeleton over Neighbourhood Iterators\<close>

text \<open>A generic depth-first search in the style of the theory \<open>DFS_Skeleton\<close>, whose edges are
  processed by neighbourhood iterators as in the theory \<open>DFS_by_Iterator\<close>. Every vertex has a
  cursor into its neighbourhood. In each step the search looks at the current neighbour of the
  vertex on top of the stack, advances that cursor, and pushes the neighbour if it is unseen; no
  set difference of a neighbourhood and the seen set is ever built.

  The search spine consists of the stack, the seen set and the cursors. The semantics of an
  instance are supplied by the callbacks \<open>found\<close>, \<open>on_found\<close>, \<open>on_empty\<close> and
  \<open>on_backtrack\<close>, which may only write the extensible-record slot. Which edges the search
  follows is decided by the iterators alone: the graph @{term G} is a ghost whose neighbourhoods
  the cursors iterate, so an instance that searches a subgraph (e.g.\ the layered graph of a phase
  of Hopcroft-Karp) supplies iterators over the neighbourhoods of that subgraph.

  The search is resumable: it can start from any state that satisfies the invariants, e.g.\ with
  the seen set and the cursors left behind by an earlier search. The correctness statements are
  therefore relative to a set \<open>X\<close> of excluded vertices, typically the vertices that were seen before
  the search and are not on its initial stack.\<close>

subsection \<open>The program state\<close>

record ('ver, 'sset, 'nbs) DFS_Iter_Skel_state =
  it_stack :: "'ver list" it_seen :: "'sset" it_cursors :: "'nbs"

subsection \<open>Setup for automation\<close>

named_theorems call_cond_elims
named_theorems call_cond_intros
named_theorems ret_holds_intros
named_theorems invar_props_intros
named_theorems invar_props_elims
named_theorems invar_holds_intros
named_theorems state_rel_intros
named_theorems state_rel_holds_intros

subsection \<open>The locale fixing the data structures and the callbacks\<close>

locale \<^marker>\<open>provenance ai_human\<close> DFS_Iter_Skel =
  nbs: indexed_set_cursor where
      idx_invar = nbs_invar and idx_abstract = nbs_abstract and idx_current = nbs_current and
      idx_has = nbs_has and idx_iterated = nbs_iterated and idx_remaining = nbs_remaining and
      idx_move = nbs_move and K = K +
  seen_set: fixed_univ_set where U = U
      and fixed_univ_set_invar = seen_invar and fixed_univ_set_abstract = seen_abstract
      and fixed_univ_set_empty = seen_empty and fixed_univ_set_insert = seen_insert
      and fixed_univ_set_delete = seen_delete and fixed_univ_set_isin = seen_isin
  for nbs_invar     :: "'nbs \<Rightarrow> bool"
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
  fixes G :: "('v \<times> 'v) set"
    and found :: "('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme \<Rightarrow> bool"
    and on_found :: "('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme \<Rightarrow>
                     ('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme"
    and on_empty :: "('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme \<Rightarrow>
                     ('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme"
    and on_backtrack :: "'v \<Rightarrow> ('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme \<Rightarrow>
                         ('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme"
begin

subsection \<open>Using the function package to model while-loops\<close>

function \<^marker>\<open>provenance ai_human\<close> (domintros) DFS_Iter_Skel ::
  "('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme \<Rightarrow>
   ('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme" where
  "DFS_Iter_Skel dfs_state =
     (case it_stack dfs_state of (v # stack_tl) \<Rightarrow>
       (if found dfs_state then on_found dfs_state
        else (if nbs_has (it_cursors dfs_state) v then
                let u = nbs_current (it_cursors dfs_state) v;
                    cursors' = nbs_move (it_cursors dfs_state) v
                in
                  (if seen_isin (it_seen dfs_state) u then
                     DFS_Iter_Skel (dfs_state \<lparr>it_cursors := cursors'\<rparr>)
                   else
                     DFS_Iter_Skel (dfs_state \<lparr>it_stack := u # it_stack dfs_state,
                                     it_seen := seen_insert u (it_seen dfs_state),
                                     it_cursors := cursors'\<rparr>))
              else
                DFS_Iter_Skel (on_backtrack v (dfs_state \<lparr>it_stack := stack_tl\<rparr>))))
     | _ \<Rightarrow> on_empty dfs_state)"
  by pat_completeness auto

partial_function \<^marker>\<open>provenance ai_human\<close> (tailrec) DFS_Iter_Skel_impl ::
  "('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme \<Rightarrow>
   ('v, 'sset, 'nbs, 'more) DFS_Iter_Skel_state_scheme" where
  "DFS_Iter_Skel_impl dfs_state =
     (case it_stack dfs_state of (v # stack_tl) \<Rightarrow>
       (if found dfs_state then on_found dfs_state
        else (if nbs_has (it_cursors dfs_state) v then
                let u = nbs_current (it_cursors dfs_state) v;
                    cursors' = nbs_move (it_cursors dfs_state) v
                in
                  (if seen_isin (it_seen dfs_state) u then
                     DFS_Iter_Skel_impl (dfs_state \<lparr>it_cursors := cursors'\<rparr>)
                   else
                     DFS_Iter_Skel_impl (dfs_state \<lparr>it_stack := u # it_stack dfs_state,
                                          it_seen := seen_insert u (it_seen dfs_state),
                                          it_cursors := cursors'\<rparr>))
              else
                DFS_Iter_Skel_impl (on_backtrack v (dfs_state \<lparr>it_stack := stack_tl\<rparr>))))
     | _ \<Rightarrow> on_empty dfs_state)"

lemmas [code] = DFS_Iter_Skel_impl.simps

lemma \<^marker>\<open>provenance ai_human\<close> DFS_Iter_Skel_impl_same:
  assumes "DFS_Iter_Skel_dom dfs_state"
  shows "DFS_Iter_Skel_impl dfs_state = DFS_Iter_Skel dfs_state"
  by (induction rule: DFS_Iter_Skel.pinduct[OF assms])
     (subst DFS_Iter_Skel.psimps, simp, subst DFS_Iter_Skel_impl.simps,
      auto split: list.split if_split simp add: Let_def)

definition "DFS_Iter_Skel_call_1_conds dfs_state =
    (case it_stack dfs_state of (v # stack_tl) \<Rightarrow>
       \<not> found dfs_state \<and> nbs_has (it_cursors dfs_state) v \<and>
       \<not> seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) v)
     | _ \<Rightarrow> False)"

lemma DFS_Iter_Skel_call_1_conds[call_cond_elims]:
  "DFS_Iter_Skel_call_1_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<And>v stack_tl. \<lbrakk>it_stack dfs_state = v # stack_tl; \<not> found dfs_state;
       nbs_has (it_cursors dfs_state) v;
       \<not> seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) v)\<rbrakk> \<Longrightarrow>
          P\<rbrakk> \<Longrightarrow> P"
  by (auto simp: DFS_Iter_Skel_call_1_conds_def split: list.splits)

definition "DFS_Iter_Skel_upd1 dfs_state =
  (let v = hd (it_stack dfs_state);
       u = nbs_current (it_cursors dfs_state) v
   in dfs_state \<lparr>it_stack := u # it_stack dfs_state, it_seen := seen_insert u (it_seen dfs_state),
                 it_cursors := nbs_move (it_cursors dfs_state) v\<rparr>)"

definition "DFS_Iter_Skel_call_2_conds dfs_state =
    (case it_stack dfs_state of (v # stack_tl) \<Rightarrow>
       \<not> found dfs_state \<and> nbs_has (it_cursors dfs_state) v \<and>
       seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) v)
     | _ \<Rightarrow> False)"

lemma DFS_Iter_Skel_call_2_conds[call_cond_elims]:
  "DFS_Iter_Skel_call_2_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<And>v stack_tl. \<lbrakk>it_stack dfs_state = v # stack_tl; \<not> found dfs_state;
       nbs_has (it_cursors dfs_state) v;
       seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) v)\<rbrakk> \<Longrightarrow>
          P\<rbrakk> \<Longrightarrow> P"
  by (auto simp: DFS_Iter_Skel_call_2_conds_def split: list.splits)

definition "DFS_Iter_Skel_upd2 dfs_state =
  dfs_state \<lparr>it_cursors := nbs_move (it_cursors dfs_state) (hd (it_stack dfs_state))\<rparr>"

definition "DFS_Iter_Skel_call_3_conds dfs_state =
    (case it_stack dfs_state of (v # stack_tl) \<Rightarrow>
       \<not> found dfs_state \<and> \<not> nbs_has (it_cursors dfs_state) v
     | _ \<Rightarrow> False)"

lemma DFS_Iter_Skel_call_3_conds[call_cond_elims]:
  "DFS_Iter_Skel_call_3_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<And>v stack_tl. \<lbrakk>it_stack dfs_state = v # stack_tl; \<not> found dfs_state;
       \<not> nbs_has (it_cursors dfs_state) v\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by (auto simp: DFS_Iter_Skel_call_3_conds_def split: list.splits)

definition "DFS_Iter_Skel_upd3 dfs_state =
  on_backtrack (hd (it_stack dfs_state)) (dfs_state \<lparr>it_stack := tl (it_stack dfs_state)\<rparr>)"

definition "DFS_Iter_Skel_ret_1_conds dfs_state = (it_stack dfs_state = [])"

lemma DFS_Iter_Skel_ret_1_conds[call_cond_elims]:
  "DFS_Iter_Skel_ret_1_conds dfs_state \<Longrightarrow> \<lbrakk>it_stack dfs_state = [] \<Longrightarrow>
     P\<rbrakk> \<Longrightarrow> P"
  by (auto simp: DFS_Iter_Skel_ret_1_conds_def)

lemma DFS_Iter_Skel_ret_1_condsI[call_cond_intros]:
  "it_stack dfs_state = [] \<Longrightarrow> DFS_Iter_Skel_ret_1_conds dfs_state"
  by (auto simp: DFS_Iter_Skel_ret_1_conds_def)

definition "DFS_Iter_Skel_ret1 dfs_state = on_empty dfs_state"

definition "DFS_Iter_Skel_ret_2_conds dfs_state =
    (case it_stack dfs_state of (v # stack_tl) \<Rightarrow> found dfs_state | _ \<Rightarrow> False)"

lemma DFS_Iter_Skel_ret_2_conds[call_cond_elims]:
  "DFS_Iter_Skel_ret_2_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<And>v stack_tl. \<lbrakk>it_stack dfs_state = v # stack_tl;
   found dfs_state\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by (auto simp: DFS_Iter_Skel_ret_2_conds_def split: list.splits)

lemma DFS_Iter_Skel_ret_2_condsI[call_cond_intros]:
  "\<lbrakk>it_stack dfs_state = v # stack_tl;
   found dfs_state\<rbrakk> \<Longrightarrow> DFS_Iter_Skel_ret_2_conds dfs_state"
  by (auto simp: DFS_Iter_Skel_ret_2_conds_def)

definition "DFS_Iter_Skel_ret2 dfs_state = on_found dfs_state"

lemma DFS_Iter_Skel_cases:
  assumes "DFS_Iter_Skel_call_1_conds dfs_state \<Longrightarrow> P"
      "DFS_Iter_Skel_call_2_conds dfs_state \<Longrightarrow> P"
      "DFS_Iter_Skel_call_3_conds dfs_state \<Longrightarrow> P"
      "DFS_Iter_Skel_ret_1_conds dfs_state \<Longrightarrow> P"
      "DFS_Iter_Skel_ret_2_conds dfs_state \<Longrightarrow> P"
  shows "P"
proof-
  have "DFS_Iter_Skel_call_1_conds dfs_state \<or> DFS_Iter_Skel_call_2_conds dfs_state \<or>
        DFS_Iter_Skel_call_3_conds dfs_state \<or>
        DFS_Iter_Skel_ret_1_conds dfs_state \<or> DFS_Iter_Skel_ret_2_conds dfs_state"
    by (auto simp add: DFS_Iter_Skel_call_1_conds_def DFS_Iter_Skel_call_2_conds_def
                       DFS_Iter_Skel_call_3_conds_def DFS_Iter_Skel_ret_1_conds_def
                       DFS_Iter_Skel_ret_2_conds_def
           split: list.split_asm)
  then show ?thesis
    using assms
    by auto
qed

lemma DFS_Iter_Skel_simps:
  assumes "DFS_Iter_Skel_dom dfs_state"
  shows "DFS_Iter_Skel_call_1_conds dfs_state \<Longrightarrow>
           DFS_Iter_Skel dfs_state = DFS_Iter_Skel (DFS_Iter_Skel_upd1 dfs_state)"
      "DFS_Iter_Skel_call_2_conds dfs_state \<Longrightarrow>
           DFS_Iter_Skel dfs_state = DFS_Iter_Skel (DFS_Iter_Skel_upd2 dfs_state)"
      "DFS_Iter_Skel_call_3_conds dfs_state \<Longrightarrow>
           DFS_Iter_Skel dfs_state = DFS_Iter_Skel (DFS_Iter_Skel_upd3 dfs_state)"
      "DFS_Iter_Skel_ret_1_conds dfs_state \<Longrightarrow>
         DFS_Iter_Skel dfs_state = DFS_Iter_Skel_ret1 dfs_state"
      "DFS_Iter_Skel_ret_2_conds dfs_state \<Longrightarrow>
         DFS_Iter_Skel dfs_state = DFS_Iter_Skel_ret2 dfs_state"
  by (auto simp add: DFS_Iter_Skel.psimps[OF assms] Let_def
                     DFS_Iter_Skel_call_1_conds_def DFS_Iter_Skel_upd1_def
                     DFS_Iter_Skel_call_2_conds_def DFS_Iter_Skel_upd2_def
                     DFS_Iter_Skel_call_3_conds_def DFS_Iter_Skel_upd3_def
                     DFS_Iter_Skel_ret_1_conds_def DFS_Iter_Skel_ret1_def
                     DFS_Iter_Skel_ret_2_conds_def DFS_Iter_Skel_ret2_def
            split: list.splits)

lemma DFS_Iter_Skel_induct:
  assumes "DFS_Iter_Skel_dom dfs_state"
  assumes "\<And>dfs_state. \<lbrakk>DFS_Iter_Skel_dom dfs_state;
             DFS_Iter_Skel_call_1_conds dfs_state \<Longrightarrow> P (DFS_Iter_Skel_upd1 dfs_state);
             DFS_Iter_Skel_call_2_conds dfs_state \<Longrightarrow> P (DFS_Iter_Skel_upd2 dfs_state);
             DFS_Iter_Skel_call_3_conds dfs_state \<Longrightarrow> P (DFS_Iter_Skel_upd3 dfs_state)\<rbrakk>
           \<Longrightarrow> P dfs_state"
  shows "P dfs_state"
  apply(rule DFS_Iter_Skel.pinduct[OF assms(1)])
  apply(rule assms(2)[simplified DFS_Iter_Skel_call_1_conds_def DFS_Iter_Skel_upd1_def
                                 DFS_Iter_Skel_call_2_conds_def DFS_Iter_Skel_upd2_def
                                 DFS_Iter_Skel_call_3_conds_def DFS_Iter_Skel_upd3_def])
  by (auto simp: Let_def split: list.splits)

lemma DFS_Iter_Skel_domintros:
  assumes "DFS_Iter_Skel_call_1_conds dfs_state \<Longrightarrow> DFS_Iter_Skel_dom (DFS_Iter_Skel_upd1 dfs_state)"
  assumes "DFS_Iter_Skel_call_2_conds dfs_state \<Longrightarrow> DFS_Iter_Skel_dom (DFS_Iter_Skel_upd2 dfs_state)"
  assumes "DFS_Iter_Skel_call_3_conds dfs_state \<Longrightarrow> DFS_Iter_Skel_dom (DFS_Iter_Skel_upd3 dfs_state)"
  shows "DFS_Iter_Skel_dom dfs_state"
proof(rule DFS_Iter_Skel.domintros, goal_cases)
  case (1 v stack_tl)
  then show ?case
    using assms(2)[simplified DFS_Iter_Skel_call_2_conds_def DFS_Iter_Skel_upd2_def]
    by (force simp: Let_def)
next
  case (2 v stack_tl)
  then show ?case
    using assms(1)[simplified DFS_Iter_Skel_call_1_conds_def DFS_Iter_Skel_upd1_def]
    by (force simp: Let_def)
next
  case (3 v stack_tl)
  then show ?case
    using assms(3)[simplified DFS_Iter_Skel_call_3_conds_def DFS_Iter_Skel_upd3_def]
    by force
qed

subsection \<open>Input conditions, invariants and measures\<close>

text \<open>The ghost graph is finite, and its vertices are in the universe of the seen set and in the
  index set of the iterators.\<close>

definition "DFS_Iter_Skel_axiom = (finite G \<and> dVs G \<subseteq> U \<and> dVs G \<subseteq> K)"

definition "invar_1 dfs_state = (seen_invar (it_seen dfs_state) \<and> nbs_invar (it_cursors dfs_state))"

text \<open>The cursors iterate the neighbourhoods of the ghost graph.\<close>

definition "invar_cursors dfs_state =
  (\<forall>v\<in>K. nbs_abstract (it_cursors dfs_state) v = Pair_Graph.neighbourhood G v)"

definition "invar_seen_stack dfs_state \<longleftrightarrow>
    distinct (it_stack dfs_state) \<and>
    set (it_stack dfs_state) \<subseteq> seen_abstract (it_seen dfs_state) \<and>
    set (it_stack dfs_state) \<subseteq> K"

text \<open>A neighbour that a cursor has passed is seen.\<close>

definition "invar_iterated_seen dfs_state =
  (\<forall>v\<in>K. nbs_iterated (it_cursors dfs_state) v \<subseteq> seen_abstract (it_seen dfs_state))"

text \<open>The stack, read from the bottom, is a walk of the ghost graph.\<close>

definition "invar_stack_walk dfs_state = successively (\<lambda>u v. (v, u) \<in> G) (it_stack dfs_state)"

text \<open>The stack has a fixed bottom @{term r} as long as it is not empty.\<close>

definition "invar_stack_bottom r dfs_state = (it_stack dfs_state = [] \<or> last (it_stack dfs_state) = r)"

text \<open>The excluded vertices @{term X} are seen and never on the stack.\<close>

definition "invar_excluded X dfs_state =
  (X \<subseteq> seen_abstract (it_seen dfs_state) \<and> set (it_stack dfs_state) \<inter> X = {})"

text \<open>The seen set only grows.\<close>

definition "invar_seen_grows S dfs_state = (S \<subseteq> seen_abstract (it_seen dfs_state))"

text \<open>A seen vertex that is neither on the stack nor excluded is fully explored: its cursor has
  passed its whole neighbourhood.\<close>

definition "invar_closed X dfs_state =
  (\<forall>v \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - X.
     v \<in> K \<and> nbs_remaining (it_cursors dfs_state) v = {})"

text \<open>A seen vertex that is neither on the stack nor excluded does not satisfy the predicate
  @{term target}. This is only preserved when @{term found} tests the top of the stack against
  @{term target}.\<close>

definition "invar_no_target target X dfs_state =
  (\<forall>v \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - X. \<not> target v)"

definition "call_1_measure dfs_state = card (dVs G - seen_abstract (it_seen dfs_state))"

definition "call_2_measure dfs_state =
  (\<Sum>v\<in>dVs G. card (nbs_remaining (it_cursors dfs_state) v))"

definition "call_3_measure dfs_state = length (it_stack dfs_state)"

definition "DFS_Iter_Skel_term_rel' =
  call_1_measure <*mlex*> call_2_measure <*mlex*> call_3_measure <*mlex*> {}"

end

subsection \<open>The proofs\<close>

text \<open>The callbacks must not disturb the search spine.\<close>

locale \<^marker>\<open>provenance ai_human\<close> DFS_Iter_Skel_thms = DFS_Iter_Skel +
  assumes DFS_Iter_Skel_axiom: DFS_Iter_Skel_axiom
    and on_found_stack[simp]:       "it_stack (on_found dfs_state) = it_stack dfs_state"
    and on_found_seen[simp]:        "it_seen (on_found dfs_state) = it_seen dfs_state"
    and on_found_cursors[simp]:     "it_cursors (on_found dfs_state) = it_cursors dfs_state"
    and on_empty_stack[simp]:       "it_stack (on_empty dfs_state) = it_stack dfs_state"
    and on_empty_seen[simp]:        "it_seen (on_empty dfs_state) = it_seen dfs_state"
    and on_empty_cursors[simp]:     "it_cursors (on_empty dfs_state) = it_cursors dfs_state"
    and on_backtrack_stack[simp]:   "it_stack (on_backtrack v dfs_state) = it_stack dfs_state"
    and on_backtrack_seen[simp]:    "it_seen (on_backtrack v dfs_state) = it_seen dfs_state"
    and on_backtrack_cursors[simp]: "it_cursors (on_backtrack v dfs_state) = it_cursors dfs_state"
begin

lemma DFS_Iter_Skel_axiom_props[simp]:
  "finite G" "finite (dVs G)"
  "(u, v) \<in> G \<Longrightarrow> v \<in> U" "(u, v) \<in> G \<Longrightarrow> v \<in> K"
  using DFS_Iter_Skel_axiom dVsI(2)
  by (auto simp: DFS_Iter_Skel_axiom_def finite_vertices_iff)

lemmas seen_set_simps[simp] =
  seen_set.fixed_univ_set_isin seen_set.fixed_univ_set_insert

text \<open>The current neighbour of the vertex on top of the stack.\<close>

lemma current_props:
  assumes "invar_1 dfs_state" "invar_cursors dfs_state" "invar_seen_stack dfs_state"
    "it_stack dfs_state = v # stack_tl" "nbs_has (it_cursors dfs_state) v"
  shows "v \<in> K" "nbs_remaining (it_cursors dfs_state) v \<noteq> {}"
    "nbs_current (it_cursors dfs_state) v \<in> nbs_remaining (it_cursors dfs_state) v"
    "(v, nbs_current (it_cursors dfs_state) v) \<in> G"
proof-
  have "v \<in> K" "nbs_invar (it_cursors dfs_state)"
    using assms(1,3,4)
    by (auto simp: invar_1_def invar_seen_stack_def)
  moreover hence "nbs_remaining (it_cursors dfs_state) v \<noteq> {}"
    using assms(5) nbs.idx_has
    by blast
  moreover hence "nbs_current (it_cursors dfs_state) v \<in> nbs_remaining (it_cursors dfs_state) v"
    using \<open>v \<in> K\<close> \<open>nbs_invar (it_cursors dfs_state)\<close> nbs.idx_current
    by blast
  ultimately show "v \<in> K" "nbs_remaining (it_cursors dfs_state) v \<noteq> {}"
    "nbs_current (it_cursors dfs_state) v \<in> nbs_remaining (it_cursors dfs_state) v"
    "(v, nbs_current (it_cursors dfs_state) v) \<in> G"
    using assms(2) nbs.idx_partition_union[of "it_cursors dfs_state" v]
    by (auto simp: invar_cursors_def Pair_Graph.neighbourhood_def)
qed

lemma remaining_finite:
  assumes "invar_1 dfs_state" "invar_cursors dfs_state" "v \<in> K"
  shows "finite (nbs_remaining (it_cursors dfs_state) v)"
proof-
  have "nbs_remaining (it_cursors dfs_state) v \<subseteq> Pair_Graph.neighbourhood G v"
    using assms nbs.idx_partition_union[of "it_cursors dfs_state" v]
    by (auto simp: invar_1_def invar_cursors_def)
  thus ?thesis
    by (rule finite_subset) (auto intro: finite_subset[OF subset_neighbourhood_dVs])
qed

text \<open>The effect of the three recursive branches on the spine.\<close>

lemma upd1_props:
  assumes "DFS_Iter_Skel_call_1_conds dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state"
  obtains v stack_tl u where
    "it_stack dfs_state = v # stack_tl" "u = nbs_current (it_cursors dfs_state) v"
    "v \<in> K" "(v, u) \<in> G" "u \<notin> seen_abstract (it_seen dfs_state)" "\<not> found dfs_state"
    "nbs_remaining (it_cursors dfs_state) v \<noteq> {}" "u \<in> nbs_remaining (it_cursors dfs_state) v"
    "it_stack (DFS_Iter_Skel_upd1 dfs_state) = u # v # stack_tl"
    "seen_invar (it_seen (DFS_Iter_Skel_upd1 dfs_state))"
    "seen_abstract (it_seen (DFS_Iter_Skel_upd1 dfs_state)) = insert u (seen_abstract (it_seen dfs_state))"
    "nbs_invar (it_cursors (DFS_Iter_Skel_upd1 dfs_state))"
    "\<And>w. nbs_abstract (it_cursors (DFS_Iter_Skel_upd1 dfs_state)) w = nbs_abstract (it_cursors dfs_state) w"
    "\<And>w. nbs_remaining (it_cursors (DFS_Iter_Skel_upd1 dfs_state)) w =
       (if w = v then nbs_remaining (it_cursors dfs_state) v - {u} else nbs_remaining (it_cursors dfs_state) w)"
    "\<And>w. nbs_iterated (it_cursors (DFS_Iter_Skel_upd1 dfs_state)) w =
       (if w = v then nbs_iterated (it_cursors dfs_state) v \<union> {u}
        else nbs_iterated (it_cursors dfs_state) w)"
proof-
  obtain v stack_tl where "it_stack dfs_state = v # stack_tl" "\<not> found dfs_state"
    "nbs_has (it_cursors dfs_state) v"
    "\<not> seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) v)"
    using assms(1)
    by (elim call_cond_elims)
  moreover hence "v \<in> K" "nbs_remaining (it_cursors dfs_state) v \<noteq> {}"
    "nbs_current (it_cursors dfs_state) v \<in> nbs_remaining (it_cursors dfs_state) v"
    "(v, nbs_current (it_cursors dfs_state) v) \<in> G"
    using current_props assms(2-4)
    by blast+
  moreover have "nbs_invar (it_cursors dfs_state)" "seen_invar (it_seen dfs_state)"
    using assms(2)
    by (auto simp: invar_1_def)
  ultimately show ?thesis
    by (intro that[of v stack_tl "nbs_current (it_cursors dfs_state) v"])
       (auto simp: DFS_Iter_Skel_upd1_def Let_def nbs.idx_move_invar nbs.idx_move_abstract nbs.idx_move_remaining
                   nbs.idx_move_iterated nbs.idx_move_remaining_other nbs.idx_move_iterated_other)
qed

lemma upd2_props:
  assumes "DFS_Iter_Skel_call_2_conds dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state"
  obtains v stack_tl u where
    "it_stack dfs_state = v # stack_tl" "u = nbs_current (it_cursors dfs_state) v"
    "v \<in> K" "(v, u) \<in> G" "u \<in> seen_abstract (it_seen dfs_state)" "\<not> found dfs_state"
    "nbs_remaining (it_cursors dfs_state) v \<noteq> {}" "u \<in> nbs_remaining (it_cursors dfs_state) v"
    "it_stack (DFS_Iter_Skel_upd2 dfs_state) = it_stack dfs_state"
    "it_seen (DFS_Iter_Skel_upd2 dfs_state) = it_seen dfs_state"
    "nbs_invar (it_cursors (DFS_Iter_Skel_upd2 dfs_state))"
    "\<And>w. nbs_abstract (it_cursors (DFS_Iter_Skel_upd2 dfs_state)) w = nbs_abstract (it_cursors dfs_state) w"
    "\<And>w. nbs_remaining (it_cursors (DFS_Iter_Skel_upd2 dfs_state)) w =
       (if w = v then nbs_remaining (it_cursors dfs_state) v - {u} else nbs_remaining (it_cursors dfs_state) w)"
    "\<And>w. nbs_iterated (it_cursors (DFS_Iter_Skel_upd2 dfs_state)) w =
       (if w = v then nbs_iterated (it_cursors dfs_state) v \<union> {u}
        else nbs_iterated (it_cursors dfs_state) w)"
proof-
  obtain v stack_tl where "it_stack dfs_state = v # stack_tl" "\<not> found dfs_state"
    "nbs_has (it_cursors dfs_state) v"
    "seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) v)"
    using assms(1)
    by (elim call_cond_elims)
  moreover hence "v \<in> K" "nbs_remaining (it_cursors dfs_state) v \<noteq> {}"
    "nbs_current (it_cursors dfs_state) v \<in> nbs_remaining (it_cursors dfs_state) v"
    "(v, nbs_current (it_cursors dfs_state) v) \<in> G"
    using current_props assms(2-4)
    by blast+
  moreover have "nbs_invar (it_cursors dfs_state)" "seen_invar (it_seen dfs_state)"
    using assms(2)
    by (auto simp: invar_1_def)
  ultimately show ?thesis
    by (intro that[of v stack_tl "nbs_current (it_cursors dfs_state) v"])
       (auto simp: DFS_Iter_Skel_upd2_def nbs.idx_move_invar nbs.idx_move_abstract nbs.idx_move_remaining
                   nbs.idx_move_iterated nbs.idx_move_remaining_other nbs.idx_move_iterated_other)
qed

lemma upd3_props:
  assumes "DFS_Iter_Skel_call_3_conds dfs_state" "invar_1 dfs_state" "invar_seen_stack dfs_state"
  obtains v stack_tl where
    "it_stack dfs_state = v # stack_tl" "v \<in> K" "\<not> found dfs_state"
    "nbs_remaining (it_cursors dfs_state) v = {}"
    "it_stack (DFS_Iter_Skel_upd3 dfs_state) = stack_tl"
    "it_seen (DFS_Iter_Skel_upd3 dfs_state) = it_seen dfs_state"
    "it_cursors (DFS_Iter_Skel_upd3 dfs_state) = it_cursors dfs_state"
  using assms nbs.idx_has
  by (elim call_cond_elims)
     (fastforce simp: DFS_Iter_Skel_upd3_def invar_1_def invar_seen_stack_def)

lemma ret_props[simp]:
  "it_stack (DFS_Iter_Skel_ret1 dfs_state) = it_stack dfs_state"
  "it_seen (DFS_Iter_Skel_ret1 dfs_state) = it_seen dfs_state"
  "it_cursors (DFS_Iter_Skel_ret1 dfs_state) = it_cursors dfs_state"
  "it_stack (DFS_Iter_Skel_ret2 dfs_state) = it_stack dfs_state"
  "it_seen (DFS_Iter_Skel_ret2 dfs_state) = it_seen dfs_state"
  "it_cursors (DFS_Iter_Skel_ret2 dfs_state) = it_cursors dfs_state"
  by (auto simp: DFS_Iter_Skel_ret1_def DFS_Iter_Skel_ret2_def)

subsubsection \<open>The representation invariant\<close>

lemma invar_1_props[invar_props_elims]:
  "invar_1 dfs_state \<Longrightarrow>
     (\<lbrakk>seen_invar (it_seen dfs_state);
     nbs_invar (it_cursors dfs_state)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_1_def)

lemma invar_1_intro[invar_props_intros]:
  "\<lbrakk>seen_invar (it_seen dfs_state);
   nbs_invar (it_cursors dfs_state)\<rbrakk> \<Longrightarrow> invar_1 dfs_state"
  by (auto simp: invar_1_def)

lemma invar_1_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow> invar_1 (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto intro!: invar_props_intros)

lemma invar_1_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow> invar_1 (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_1_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state;
   invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     invar_1 (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_1_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state;
   invar_1 dfs_state\<rbrakk> \<Longrightarrow> invar_1 (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_1_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state;
   invar_1 dfs_state\<rbrakk> \<Longrightarrow> invar_1 (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros)

subsubsection \<open>The cursors iterate the neighbourhoods of the ghost graph\<close>

lemma invar_cursors_props[invar_props_elims]:
  "invar_cursors dfs_state \<Longrightarrow>
     (\<lbrakk>\<forall>v\<in>K. nbs_abstract (it_cursors dfs_state) v =
                 Pair_Graph.neighbourhood G v\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_cursors_def)

lemma invar_cursors_intro[invar_props_intros]:
  "\<lbrakk>\<forall>v\<in>K. nbs_abstract (it_cursors dfs_state) v =
           Pair_Graph.neighbourhood G v\<rbrakk> \<Longrightarrow>
     invar_cursors dfs_state"
  by (auto simp: invar_cursors_def)

lemma invar_cursors_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow> invar_cursors (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_cursors_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow> invar_cursors (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_cursors_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
    invar_cursors dfs_state\<rbrakk> \<Longrightarrow> invar_cursors (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_cursors_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_cursors dfs_state\<rbrakk> \<Longrightarrow>
     invar_cursors (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_cursors_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_cursors dfs_state\<rbrakk> \<Longrightarrow>
     invar_cursors (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros)

subsubsection \<open>The stack is distinct and seen\<close>

lemma invar_seen_stack_props[invar_props_elims]:
  "invar_seen_stack dfs_state \<Longrightarrow>
     (\<lbrakk>distinct (it_stack dfs_state);
     set (it_stack dfs_state) \<subseteq> seen_abstract (it_seen dfs_state);
       set (it_stack dfs_state) \<subseteq> K\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_seen_stack_def)

lemma invar_seen_stack_intro[invar_props_intros]:
  "\<lbrakk>distinct (it_stack dfs_state); set (it_stack dfs_state) \<subseteq> seen_abstract (it_seen dfs_state);
    set (it_stack dfs_state) \<subseteq> K\<rbrakk> \<Longrightarrow> invar_seen_stack dfs_state"
  by (auto simp: invar_seen_stack_def)

lemma invar_seen_stack_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow> invar_seen_stack (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow> invar_seen_stack (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state;
   invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_stack (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_stack (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_stack (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros)

subsubsection \<open>Termination\<close>

named_theorems termination_intros

lemma in_prod_relI[intro!,termination_intros]:
  "\<lbrakk>f1 a = f1 a';
   (a, a') \<in> f2 <*mlex*> r\<rbrakk> \<Longrightarrow> (a,a') \<in> (f1 <*mlex*> f2 <*mlex*> r)"
  by (simp add: mlex_iff)+

definition "less_rel = {(x::nat, y::nat). x < y}"

lemma wf_less_rel[intro!]: "wf less_rel"
  by (auto simp: less_rel_def wf_less)

lemma call_1_terminates[termination_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     (DFS_Iter_Skel_upd1 dfs_state, dfs_state) \<in> call_1_measure <*mlex*> r"
proof(rule upd1_props[of dfs_state], goal_cases)
  case (5 v stack_tl u)
  hence "u \<in> dVs G - seen_abstract (it_seen dfs_state)"
    by auto
  moreover have "dVs G - seen_abstract (it_seen (DFS_Iter_Skel_upd1 dfs_state)) =
                 (dVs G - seen_abstract (it_seen dfs_state)) - {u}"
    using 5
    by auto
  ultimately have "call_1_measure (DFS_Iter_Skel_upd1 dfs_state) < call_1_measure dfs_state"
    using card_Diff1_less[of "dVs G - seen_abstract (it_seen dfs_state)" u]
    by (simp add: call_1_measure_def)
  thus ?case
    by (rule mlex_less)
qed auto

lemma call_2_measure_1[termination_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     call_1_measure dfs_state = call_1_measure (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto simp: call_1_measure_def)

lemma call_2_terminates[termination_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     (DFS_Iter_Skel_upd2 dfs_state, dfs_state) \<in> call_2_measure <*mlex*> r"
proof(rule upd2_props[of dfs_state], goal_cases)
  case (5 v stack_tl u)
  hence "finite (nbs_remaining (it_cursors dfs_state) v)"
    by (auto intro: remaining_finite)
  hence "card (nbs_remaining (it_cursors (DFS_Iter_Skel_upd2 dfs_state)) v) <
         card (nbs_remaining (it_cursors dfs_state) v)"
    using 5
    by (auto simp: card_gt_0_iff)
  moreover have "card (nbs_remaining (it_cursors (DFS_Iter_Skel_upd2 dfs_state)) w) \<le>
                 card (nbs_remaining (it_cursors dfs_state) w)" for w
    using 5 \<open>finite (nbs_remaining (it_cursors dfs_state) v)\<close>
    by (cases "w = v") (auto intro: card_mono)
  moreover have "v \<in> dVs G"
    using 5
    by auto
  ultimately have "call_2_measure (DFS_Iter_Skel_upd2 dfs_state) < call_2_measure dfs_state"
    unfolding call_2_measure_def
    by (intro sum_strict_mono_ex1) auto
  thus ?case
    by (rule mlex_less)
qed auto

lemma call_3_measure_1[termination_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state;
   invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     call_1_measure dfs_state = call_1_measure (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto simp: call_1_measure_def)

lemma call_3_measure_2[termination_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state;
   invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     call_2_measure dfs_state = call_2_measure (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto simp: call_2_measure_def)

lemma call_3_terminates[termination_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state;
   invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     (DFS_Iter_Skel_upd3 dfs_state, dfs_state) \<in> call_3_measure <*mlex*> r"
  by (rule upd3_props[of dfs_state]) (auto simp: call_3_measure_def intro!: mlex_less)

lemma wf_term_rel: "wf DFS_Iter_Skel_term_rel'"
  by (auto simp: wf_mlex DFS_Iter_Skel_term_rel'_def)

lemma in_DFS_Iter_Skel_term_rel'[termination_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     (DFS_Iter_Skel_upd1 dfs_state, dfs_state) \<in> DFS_Iter_Skel_term_rel'"
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     (DFS_Iter_Skel_upd2 dfs_state, dfs_state) \<in> DFS_Iter_Skel_term_rel'"
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state;
   invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     (DFS_Iter_Skel_upd3 dfs_state, dfs_state) \<in> DFS_Iter_Skel_term_rel'"
  by (simp add: DFS_Iter_Skel_term_rel'_def termination_intros)+

lemma DFS_Iter_Skel_terminates[termination_intros]:
  assumes "invar_1 dfs_state" "invar_cursors dfs_state" "invar_seen_stack dfs_state"
  shows "DFS_Iter_Skel_dom dfs_state"
  using wf_term_rel assms
proof(induction rule: wf_induct_rule)
  case (less x)
  show ?case
    by (rule DFS_Iter_Skel_domintros)
       (auto intro!: invar_holds_intros less in_DFS_Iter_Skel_term_rel')
qed

subsubsection \<open>The basic invariants hold for the whole search\<close>

lemma invar_1_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state"
  shows "invar_1 (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

lemma invar_cursors_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state"
  shows "invar_cursors (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

lemma invar_seen_stack_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state"
  shows "invar_seen_stack (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

subsubsection \<open>Iterated neighbours are seen\<close>

lemma invar_iterated_seen_props[invar_props_elims]:
  "invar_iterated_seen dfs_state \<Longrightarrow>
     (\<lbrakk>\<forall>v\<in>K. nbs_iterated (it_cursors dfs_state) v \<subseteq>
                 seen_abstract (it_seen dfs_state)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_iterated_seen_def)

lemma invar_iterated_seen_intro[invar_props_intros]:
  "\<lbrakk>\<forall>v\<in>K. nbs_iterated (it_cursors dfs_state) v \<subseteq>
           seen_abstract (it_seen dfs_state)\<rbrakk> \<Longrightarrow>
     invar_iterated_seen dfs_state"
  by (auto simp: invar_iterated_seen_def)

lemma invar_iterated_seen_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_iterated_seen dfs_state\<rbrakk> \<Longrightarrow>
     invar_iterated_seen (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto simp: invar_iterated_seen_def split: if_splits)

lemma invar_iterated_seen_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_iterated_seen dfs_state\<rbrakk> \<Longrightarrow>
     invar_iterated_seen (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto simp: invar_iterated_seen_def split: if_splits)

lemma invar_iterated_seen_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
   invar_iterated_seen dfs_state\<rbrakk> \<Longrightarrow>
     invar_iterated_seen (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto simp: invar_iterated_seen_def split: if_splits)

lemma invar_iterated_seen_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_iterated_seen dfs_state\<rbrakk> \<Longrightarrow>
     invar_iterated_seen (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto simp: invar_iterated_seen_def split: if_splits)

lemma invar_iterated_seen_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_iterated_seen dfs_state\<rbrakk> \<Longrightarrow>
     invar_iterated_seen (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto simp: invar_iterated_seen_def split: if_splits)

subsubsection \<open>The stack is a walk of the ghost graph\<close>

lemma invar_stack_walk_props[invar_props_elims]:
  "invar_stack_walk dfs_state \<Longrightarrow>
     (\<lbrakk>successively (\<lambda>u v. (v, u) \<in> G) (it_stack dfs_state)\<rbrakk> \<Longrightarrow>
        P) \<Longrightarrow> P"
  by (auto simp: invar_stack_walk_def)

lemma invar_stack_walk_intro[invar_props_intros]:
  "\<lbrakk>successively (\<lambda>u v. (v, u) \<in> G) (it_stack dfs_state)\<rbrakk> \<Longrightarrow>
     invar_stack_walk dfs_state"
  by (auto simp: invar_stack_walk_def)

lemma invar_stack_walk_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_stack_walk dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_walk (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto simp: invar_stack_walk_def split: if_splits)

lemma invar_stack_walk_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_stack_walk dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_walk (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto simp: invar_stack_walk_def split: if_splits)

lemma invar_stack_walk_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
   invar_stack_walk dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_walk (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto simp: invar_stack_walk_def successively_Cons)

lemma invar_stack_walk_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_stack_walk dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_walk (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto simp: invar_stack_walk_def split: if_splits)

lemma invar_stack_walk_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_stack_walk dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_walk (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto simp: invar_stack_walk_def split: if_splits)

subsubsection \<open>The bottom of the stack is fixed\<close>

lemma invar_stack_bottom_props[invar_props_elims]:
  "invar_stack_bottom r dfs_state \<Longrightarrow>
     (\<lbrakk>it_stack dfs_state = [] \<or> last (it_stack dfs_state) = r\<rbrakk> \<Longrightarrow>
        P) \<Longrightarrow> P"
  by (auto simp: invar_stack_bottom_def)

lemma invar_stack_bottom_intro[invar_props_intros]:
  "\<lbrakk>it_stack dfs_state = [] \<or> last (it_stack dfs_state) = r\<rbrakk> \<Longrightarrow>
     invar_stack_bottom r dfs_state"
  by (auto simp: invar_stack_bottom_def)

lemma invar_stack_bottom_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_stack_bottom r dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_bottom r (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto simp: invar_stack_bottom_def split: if_splits)

lemma invar_stack_bottom_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_stack_bottom r dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_bottom r (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto simp: invar_stack_bottom_def split: if_splits)

lemma invar_stack_bottom_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
   invar_stack_bottom r dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_bottom r (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto simp: invar_stack_bottom_def split: if_splits)

lemma invar_stack_bottom_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_stack_bottom r dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_bottom r (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto simp: invar_stack_bottom_def split: if_splits)

lemma invar_stack_bottom_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_stack_bottom r dfs_state\<rbrakk> \<Longrightarrow>
     invar_stack_bottom r (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto simp: invar_stack_bottom_def split: if_splits)

subsubsection \<open>The excluded vertices are seen and not on the stack\<close>

lemma invar_excluded_props[invar_props_elims]:
  "invar_excluded X dfs_state \<Longrightarrow>
     (\<lbrakk>X \<subseteq> seen_abstract (it_seen dfs_state);
     set (it_stack dfs_state) \<inter> X = {}\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_excluded_def)

lemma invar_excluded_intro[invar_props_intros]:
  "\<lbrakk>X \<subseteq> seen_abstract (it_seen dfs_state);
   set (it_stack dfs_state) \<inter> X = {}\<rbrakk> \<Longrightarrow> invar_excluded X dfs_state"
  by (auto simp: invar_excluded_def)

lemma invar_excluded_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_excluded X dfs_state\<rbrakk> \<Longrightarrow>
     invar_excluded X (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto simp: invar_excluded_def split: if_splits)

lemma invar_excluded_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_excluded X dfs_state\<rbrakk> \<Longrightarrow>
     invar_excluded X (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto simp: invar_excluded_def split: if_splits)

lemma invar_excluded_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
   invar_excluded X dfs_state\<rbrakk> \<Longrightarrow>
     invar_excluded X (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto simp: invar_excluded_def split: if_splits)

lemma invar_excluded_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_excluded X dfs_state\<rbrakk> \<Longrightarrow>
     invar_excluded X (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto simp: invar_excluded_def split: if_splits)

lemma invar_excluded_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_excluded X dfs_state\<rbrakk> \<Longrightarrow>
     invar_excluded X (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto simp: invar_excluded_def split: if_splits)

subsubsection \<open>The seen set grows\<close>

lemma invar_seen_grows_props[invar_props_elims]:
  "invar_seen_grows S dfs_state \<Longrightarrow>
     (\<lbrakk>S \<subseteq> seen_abstract (it_seen dfs_state)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_seen_grows_def)

lemma invar_seen_grows_intro[invar_props_intros]:
  "\<lbrakk>S \<subseteq> seen_abstract (it_seen dfs_state)\<rbrakk> \<Longrightarrow>
     invar_seen_grows S dfs_state"
  by (auto simp: invar_seen_grows_def)

lemma invar_seen_grows_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_seen_grows S dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_grows S (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto simp: invar_seen_grows_def split: if_splits)

lemma invar_seen_grows_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_seen_grows S dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_grows S (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto simp: invar_seen_grows_def split: if_splits)

lemma invar_seen_grows_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
   invar_seen_grows S dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_grows S (DFS_Iter_Skel_upd3 dfs_state)"
  by (rule upd3_props[of dfs_state]) (auto simp: invar_seen_grows_def split: if_splits)

lemma invar_seen_grows_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_seen_grows S dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_grows S (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto simp: invar_seen_grows_def split: if_splits)

lemma invar_seen_grows_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_seen_grows S dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_grows S (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto simp: invar_seen_grows_def split: if_splits)

subsubsection \<open>Seen vertices off the stack are fully explored\<close>

lemma invar_closed_props[invar_props_elims]:
  "invar_closed X dfs_state \<Longrightarrow>
     (\<lbrakk>\<forall>v \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - X.
         v \<in> K \<and> nbs_remaining (it_cursors dfs_state) v = {}\<rbrakk> \<Longrightarrow>
            P) \<Longrightarrow> P"
  by (auto simp: invar_closed_def)

lemma invar_closed_intro[invar_props_intros]:
  "\<lbrakk>\<forall>v \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - X.
         v \<in> K \<and> nbs_remaining (it_cursors dfs_state) v = {}\<rbrakk> \<Longrightarrow>
            invar_closed X dfs_state"
  by (auto simp: invar_closed_def)

lemma invar_closed_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_closed X dfs_state\<rbrakk> \<Longrightarrow>
     invar_closed X (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto simp: invar_closed_def split: if_splits)

lemma invar_closed_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_closed X dfs_state\<rbrakk> \<Longrightarrow>
     invar_closed X (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto simp: invar_closed_def split: if_splits)

lemma invar_closed_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
   invar_closed X dfs_state\<rbrakk> \<Longrightarrow>
     invar_closed X (DFS_Iter_Skel_upd3 dfs_state)"
proof(rule upd3_props[of dfs_state], goal_cases)
  case (4 v stack_tl)
  show ?case
    unfolding invar_closed_def
  proof
    fix w
    assume "w \<in> seen_abstract (it_seen (DFS_Iter_Skel_upd3 dfs_state)) -
                set (it_stack (DFS_Iter_Skel_upd3 dfs_state)) - X"
    thus "w \<in> K \<and> nbs_remaining (it_cursors (DFS_Iter_Skel_upd3 dfs_state)) w = {}"
      using 4
      by (cases "w = v") (auto simp: invar_closed_def)
  qed
qed auto

lemma invar_closed_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_closed X dfs_state\<rbrakk> \<Longrightarrow>
     invar_closed X (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto simp: invar_closed_def split: if_splits)

lemma invar_closed_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_closed X dfs_state\<rbrakk> \<Longrightarrow>
     invar_closed X (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto simp: invar_closed_def split: if_splits)

subsubsection \<open>The invariants hold for the whole search\<close>

lemma invar_iterated_seen_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state" "invar_iterated_seen dfs_state"
  shows "invar_iterated_seen (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

lemma invar_stack_walk_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state" "invar_stack_walk dfs_state"
  shows "invar_stack_walk (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

lemma invar_stack_bottom_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state" "invar_stack_bottom r dfs_state"
  shows "invar_stack_bottom r (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

lemma invar_excluded_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state" "invar_excluded X dfs_state"
  shows "invar_excluded X (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

lemma invar_seen_grows_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state" "invar_seen_grows S dfs_state"
  shows "invar_seen_grows S (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

lemma invar_closed_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state" "invar_closed X dfs_state"
  shows "invar_closed X (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

subsubsection \<open>Correctness when the stack runs empty\<close>

text \<open>When the stack is empty, every walk of the ghost graph that starts at a seen, non-excluded
  vertex and avoids the excluded vertices stays inside the seen set.\<close>

lemma DFS_Iter_Skel_correct_ret_1:
  assumes "Vwalk.vwalk_bet G x p y" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_iterated_seen dfs_state" "invar_closed X dfs_state" "DFS_Iter_Skel_ret_1_conds dfs_state"
  shows "\<lbrakk>x \<in> seen_abstract (it_seen dfs_state) - X; set p \<inter> X = {}\<rbrakk> \<Longrightarrow>
           y \<in> seen_abstract (it_seen dfs_state)"
  using assms(1)
proof(induction rule: induct_vwalk_bet)
  case (path1 v)
  thus ?case
    by simp
next
  case (path2 v v' vs b)
  have "v \<in> K" "nbs_remaining (it_cursors dfs_state) v = {}"
    using path2(4) assms(5,6)
    by (auto elim!: invar_props_elims call_cond_elims)
  hence "v' \<in> nbs_iterated (it_cursors dfs_state) v"
    using path2(1) assms(2,3) nbs.idx_partition_union[of "it_cursors dfs_state" v]
    by (auto elim!: invar_props_elims)
  hence "v' \<in> seen_abstract (it_seen dfs_state) - X"
    using path2(5) \<open>v \<in> K\<close> assms(4)
    by (auto elim!: invar_props_elims)
  thus ?case
    using path2(3,5)
    by auto
qed

text \<open>More generally, at any point of the search, a walk of the ghost graph that starts at a seen
  vertex that is neither on the stack nor excluded, and that avoids the stack and the excluded
  vertices, stays among such vertices.\<close>

lemma DFS_Iter_Skel_closed_walk:
  assumes "Vwalk.vwalk_bet G x p y" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_iterated_seen dfs_state" "invar_closed X dfs_state"
  shows "\<lbrakk>x \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - X;
          set p \<inter> (X \<union> set (it_stack dfs_state)) = {}\<rbrakk> \<Longrightarrow>
           y \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - X"
  using assms(1)
proof(induction rule: induct_vwalk_bet)
  case (path1 v)
  thus ?case
    by simp
next
  case (path2 v v' vs b)
  have "v \<in> K" "nbs_remaining (it_cursors dfs_state) v = {}"
    using path2(4) assms(5)
    by (auto simp: invar_closed_def)
  hence "v' \<in> nbs_iterated (it_cursors dfs_state) v"
    using path2(1) assms(2,3) nbs.idx_partition_union[of "it_cursors dfs_state" v]
    by (auto simp: invar_1_def invar_cursors_def)
  hence "v' \<in> seen_abstract (it_seen dfs_state)"
    using \<open>v \<in> K\<close> assms(4)
    by (auto simp: invar_iterated_seen_def)
  thus ?case
    using path2(3,5)
    by auto
qed

lemma successively_vwalk:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> E) ys;
   set ys \<subseteq> dVs E\<rbrakk> \<Longrightarrow> Vwalk.vwalk E ys"
  by (induction ys rule: induct_list012) auto

lemma successively_dVs:
  "\<lbrakk>successively (\<lambda>u v. (u, v) \<in> E) ys; ys \<noteq> []; hd ys \<in> dVs E\<rbrakk>
     \<Longrightarrow> set ys \<subseteq> dVs E"
  by (induction ys rule: induct_list012) auto

subsection \<open>Searches that test the top of the stack\<close>

text \<open>When @{term found} only tests the vertex on top of the stack against a predicate
  @{term target}, the vertices that the search has finished with do not satisfy @{term target}:
  a found search ends with a @{term target} vertex on top of the stack, and a search that runs
  empty has no @{term target} vertex reachable from a seen, non-excluded vertex.\<close>

context
  fixes target
  assumes found_target:
    "\<And>dfs_state. it_stack dfs_state \<noteq> [] \<Longrightarrow>
       found dfs_state = target (hd (it_stack dfs_state))"
begin

lemma invar_no_target_props[invar_props_elims]:
  "invar_no_target target X dfs_state \<Longrightarrow>
     (\<lbrakk>\<forall>v \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - X.
         \<not> target v\<rbrakk> \<Longrightarrow> P) \<Longrightarrow>
     P"
  by (auto simp: invar_no_target_def)

lemma invar_no_target_intro[invar_props_intros]:
  "\<lbrakk>\<forall>v \<in> seen_abstract (it_seen dfs_state) - set (it_stack dfs_state) - X.
       \<not> target v\<rbrakk> \<Longrightarrow>
     invar_no_target target X dfs_state"
  by (auto simp: invar_no_target_def)

lemma invar_no_target_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_1_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_no_target target X dfs_state\<rbrakk> \<Longrightarrow>
     invar_no_target target X (DFS_Iter_Skel_upd1 dfs_state)"
  by (rule upd1_props[of dfs_state]) (auto simp: invar_no_target_def)

lemma invar_no_target_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_2_conds dfs_state; invar_1 dfs_state; invar_cursors dfs_state;
    invar_seen_stack dfs_state; invar_no_target target X dfs_state\<rbrakk> \<Longrightarrow>
     invar_no_target target X (DFS_Iter_Skel_upd2 dfs_state)"
  by (rule upd2_props[of dfs_state]) (auto simp: invar_no_target_def)

lemma invar_no_target_holds_3[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_call_3_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
    invar_no_target target X dfs_state\<rbrakk> \<Longrightarrow>
     invar_no_target target X (DFS_Iter_Skel_upd3 dfs_state)"
proof(rule upd3_props[of dfs_state], goal_cases)
  case (4 v stack_tl)
  hence "\<not> target v"
    using found_target
    by auto
  show ?case
    unfolding invar_no_target_def
  proof
    fix w
    assume "w \<in> seen_abstract (it_seen (DFS_Iter_Skel_upd3 dfs_state)) -
                set (it_stack (DFS_Iter_Skel_upd3 dfs_state)) - X"
    thus "\<not> target w"
      using 4 \<open>\<not> target v\<close>
      by (cases "w = v") (auto simp: invar_no_target_def)
  qed
qed auto

lemma invar_no_target_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_1_conds dfs_state; invar_no_target target X dfs_state\<rbrakk> \<Longrightarrow>
     invar_no_target target X (DFS_Iter_Skel_ret1 dfs_state)"
  by (auto simp: invar_no_target_def)

lemma invar_no_target_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_Iter_Skel_ret_2_conds dfs_state; invar_no_target target X dfs_state\<rbrakk> \<Longrightarrow>
     invar_no_target target X (DFS_Iter_Skel_ret2 dfs_state)"
  by (auto simp: invar_no_target_def)

lemma invar_no_target_holds[invar_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state" "invar_1 dfs_state" "invar_cursors dfs_state"
    "invar_seen_stack dfs_state" "invar_no_target target X dfs_state"
  shows "invar_no_target target X (DFS_Iter_Skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: DFS_Iter_Skel_simps[OF IH(1)])
qed

text \<open>A search that returns with a non-empty stack has found a @{term target} vertex.\<close>

lemma DFS_Iter_Skel_correct_ret_2:
  "DFS_Iter_Skel_ret_2_conds dfs_state \<Longrightarrow> target (hd (it_stack dfs_state))"
  by (auto elim!: call_cond_elims simp: found_target)

lemma ret_holds[ret_holds_intros]:
  assumes "DFS_Iter_Skel_dom dfs_state"
  shows "it_stack (DFS_Iter_Skel dfs_state) = [] \<or> target (hd (it_stack (DFS_Iter_Skel dfs_state)))"
proof(induction rule: DFS_Iter_Skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_Iter_Skel_cases[where dfs_state = dfs_state])
    by (auto simp: DFS_Iter_Skel_simps[OF IH(1)] IH(2-) DFS_Iter_Skel_ret_1_conds_def
             dest: DFS_Iter_Skel_correct_ret_2)
qed

subsubsection \<open>Final correctness\<close>

text \<open>If the search ends with a non-empty stack, the stack is a path of the ghost graph from the
  bottom @{term r} to a @{term target} vertex that avoids the excluded vertices.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> DFS_Iter_Skel_correct_1:
  assumes "invar_1 dfs_state" "invar_cursors dfs_state" "invar_seen_stack dfs_state"
    "invar_stack_walk dfs_state" "invar_stack_bottom r dfs_state" "invar_excluded X dfs_state"
    "it_stack (DFS_Iter_Skel dfs_state) \<noteq> []"
  shows "target (hd (it_stack (DFS_Iter_Skel dfs_state)))"
    "last (it_stack (DFS_Iter_Skel dfs_state)) = r"
    "distinct (it_stack (DFS_Iter_Skel dfs_state))"
    "successively (\<lambda>u v. (v, u) \<in> G) (it_stack (DFS_Iter_Skel dfs_state))"
    "set (it_stack (DFS_Iter_Skel dfs_state)) \<inter> X = {}"
proof-
  have "DFS_Iter_Skel_dom dfs_state"
    using assms(1-3)
    by (intro DFS_Iter_Skel_terminates)
  moreover hence "invar_seen_stack (DFS_Iter_Skel dfs_state)" "invar_stack_walk (DFS_Iter_Skel dfs_state)"
    "invar_stack_bottom r (DFS_Iter_Skel dfs_state)" "invar_excluded X (DFS_Iter_Skel dfs_state)"
    using assms(1-6)
    by (auto intro!: invar_holds_intros)
  ultimately show "target (hd (it_stack (DFS_Iter_Skel dfs_state)))"
    "last (it_stack (DFS_Iter_Skel dfs_state)) = r"
    "distinct (it_stack (DFS_Iter_Skel dfs_state))"
    "successively (\<lambda>u v. (v, u) \<in> G) (it_stack (DFS_Iter_Skel dfs_state))"
    "set (it_stack (DFS_Iter_Skel dfs_state)) \<inter> X = {}"
    using assms(7) ret_holds
    by (auto elim!: invar_props_elims)
qed

text \<open>If the search ends with an empty stack, no walk of the ghost graph that avoids the excluded
  vertices leads from a seen, non-excluded vertex to a @{term target} vertex.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> DFS_Iter_Skel_correct_2:
  assumes "invar_1 dfs_state" "invar_cursors dfs_state" "invar_seen_stack dfs_state"
    "invar_iterated_seen dfs_state" "invar_closed X dfs_state" "invar_no_target target X dfs_state"
    "it_stack (DFS_Iter_Skel dfs_state) = []"
    "x \<in> seen_abstract (it_seen (DFS_Iter_Skel dfs_state)) - X"
    "Vwalk.vwalk_bet G x p y" "set p \<inter> X = {}"
  shows "\<not> target y"
proof-
  have "DFS_Iter_Skel_dom dfs_state"
    using assms(1-3)
    by (intro DFS_Iter_Skel_terminates)
  hence "invar_1 (DFS_Iter_Skel dfs_state)" "invar_cursors (DFS_Iter_Skel dfs_state)"
    "invar_iterated_seen (DFS_Iter_Skel dfs_state)" "invar_closed X (DFS_Iter_Skel dfs_state)"
    "invar_no_target target X (DFS_Iter_Skel dfs_state)"
    using assms(1-6)
    by (auto intro!: invar_holds_intros)
  moreover have "y \<in> set p"
    using assms(9)
    by (auto simp: Vwalk.vwalk_bet_def)
  ultimately have "y \<in> seen_abstract (it_seen (DFS_Iter_Skel dfs_state)) - X"
    using DFS_Iter_Skel_correct_ret_1[OF assms(9)] assms(7,8,10)
    by (auto intro: call_cond_intros)
  thus ?thesis
    using \<open>invar_no_target target X (DFS_Iter_Skel dfs_state)\<close> assms(7)
    by (auto elim!: invar_props_elims)
qed

end

end

end
