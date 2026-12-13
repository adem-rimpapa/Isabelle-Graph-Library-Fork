theory DFS_by_Iterator
  imports DFS DFS_Iterator_Skeleton Data_Structures.Iterable_Set_Specs
    Data_Structures.Fixed_Univ_Set_Specs
begin

provenance ai


section \<open>Depth-First Search by Neighbourhood Iterators\<close>

text \<open>The neighbourhoods are additionally presented by an @{locale indexed_iterable_set} over the
      vertices. Initially, the unused part of the iterator at a vertex is its whole
      neighbourhood.

      The search is the instance of the iterator skeleton of the theory
      \<open>DFS_Iterator_Skeleton\<close> whose test @{term found} checks for the target @{term t} on top of
      the stack, and whose results are written to the field @{term return}. The ghost graph of the
      skeleton is the graph @{term G} of the original DFS. Correctness follows from the skeleton.
      In addition, the search simulates the original DFS of the theory \<open>DFS\<close> if the iterators
      choose the neighbours that the original DFS selects.\<close>

record ('ver, 'sset, 'nbs) DFS_it_state = "('ver, 'sset, 'nbs) DFS_Iter_Skel_state" +
  return :: return

locale \<^marker>\<open>provenance ai_human\<close> DFS_by_Iterator =
  DFS where lookup = lookup +
  nbs: indexed_iterable_set where
      idx_invar     = nbs_invar and
      idx_abstract  = nbs_abstract and
      idx_current   = nbs_current and
      idx_has       = nbs_has and
      idx_iterated  = nbs_iterated and
      idx_remaining = nbs_remaining and
      idx_move      = nbs_move and
      idx_reset     = nbs_reset and
      K = K +
  seen_set: fixed_univ_set where U = U
      and fixed_univ_set_invar = seen_invar and fixed_univ_set_abstract = seen_abstract
      and fixed_univ_set_empty = seen_empty and fixed_univ_set_insert = seen_insert
      and fixed_univ_set_delete = seen_delete and fixed_univ_set_isin = seen_isin
  for lookup :: "'adjmapmap \<Rightarrow> 'v \<Rightarrow> 'vset option"
  and nbs_invar     :: "'nbs \<Rightarrow> bool"
  and nbs_abstract  :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'v set"
  and nbs_current   :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'v"
  and nbs_has       :: "'nbs \<Rightarrow> 'v \<Rightarrow> bool"
  and nbs_iterated  :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'v set"
  and nbs_remaining :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'v set"
  and nbs_move      :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'nbs"
  and nbs_reset     :: "'nbs \<Rightarrow> 'v \<Rightarrow> 'nbs"
  and seen_invar    :: "'sset \<Rightarrow> bool"
  and seen_abstract :: "'sset \<Rightarrow> 'v set"
  and seen_empty    :: "'sset"
  and seen_insert   :: "'v \<Rightarrow> 'sset \<Rightarrow> 'sset"
  and seen_delete   :: "'v \<Rightarrow> 'sset \<Rightarrow> 'sset"
  and seen_isin     :: "'sset \<Rightarrow> 'v \<Rightarrow> bool"
  and U             :: "'v set"
  and K             :: "'v set" +
  fixes nbs_init :: "'nbs"
begin

subsection \<open>The search as an instance of the iterator skeleton\<close>

text \<open>The search stops when the target is on top of the stack, and records whether it was found.
      Backtracking does nothing beyond popping.\<close>

definition "it_found (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
   (case it_stack dfs_state of [] \<Rightarrow> False | v # stack_tl \<Rightarrow> v = t)"

definition "it_on_found (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
  dfs_state \<lparr>return := Reachable\<rparr>"

definition "it_on_empty (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
  dfs_state \<lparr>return := NotReachable\<rparr>"

definition "it_on_backtrack (v::'v) (dfs_state::('v, 'sset, 'nbs) DFS_it_state) = dfs_state"

sublocale skel: DFS_Iter_Skel
  where nbs_invar = nbs_invar and nbs_abstract = nbs_abstract and nbs_current = nbs_current
    and nbs_has = nbs_has and nbs_iterated = nbs_iterated and nbs_remaining = nbs_remaining
    and nbs_move = nbs_move and K = K
    and seen_invar = seen_invar and seen_abstract = seen_abstract and seen_empty = seen_empty
    and seen_insert = seen_insert and seen_delete = seen_delete and seen_isin = seen_isin
    and U = U and G = "Graph.digraph_abs G"
    and found = it_found and on_found = it_on_found and on_empty = it_on_empty
    and on_backtrack = it_on_backtrack
  by unfold_locales

subsection \<open>Using the function package to model while-loops\<close>

text \<open>The search is the loop of the skeleton.\<close>

abbreviation "DFS_it \<equiv> skel.DFS_Iter_Skel"
abbreviation "DFS_it_dom \<equiv> skel.DFS_Iter_Skel_dom"
abbreviation "DFS_it_impl \<equiv> skel.DFS_Iter_Skel_impl"

text \<open>Unfolded, the loop is the search by iterators: the iterator at the top vertex is moved past
      already seen neighbours, and the first unseen neighbour is pushed.\<close>

lemma DFS_it_psimps:
  assumes "DFS_it_dom dfs_state"
  shows "DFS_it dfs_state =
     (case (it_stack dfs_state) of (v # stack_tl) \<Rightarrow>
       (if v = t then
          (dfs_state \<lparr>return := Reachable\<rparr>)
        else (if nbs_has (it_cursors dfs_state) v then
                let u = nbs_current (it_cursors dfs_state) v;
                    its' = nbs_move (it_cursors dfs_state) v
                in
                  (if seen_isin (it_seen dfs_state) u then
                     DFS_it (dfs_state \<lparr>it_cursors := its'\<rparr>)
                   else
                     DFS_it (dfs_state \<lparr>it_stack := u # (it_stack dfs_state),
                                        it_seen := seen_insert u (it_seen dfs_state),
                                        it_cursors := its'\<rparr>))
              else
                DFS_it (dfs_state \<lparr>it_stack := stack_tl\<rparr>))
      )
     | _ \<Rightarrow> (dfs_state \<lparr>return := NotReachable\<rparr>)
    )"
  by (subst skel.DFS_Iter_Skel.psimps[OF assms])
     (auto simp: it_found_def it_on_found_def it_on_empty_def it_on_backtrack_def Let_def
           split: list.split)

definition "initial_state_it =
  \<lparr>it_stack = [s], it_seen = seen_insert s seen_empty, it_cursors = nbs_init,
   return = NotReachable\<rparr>"

definition "DFS_it_call_1_conds (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
    (case it_stack dfs_state of (v # stack_tl) \<Rightarrow>
       v \<noteq> t \<and> nbs_has (it_cursors dfs_state) v \<and>
       \<not> (seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) v))
     | _ \<Rightarrow> False)"

lemma DFS_it_call_1_conds[call_cond_elims]:
  "DFS_it_call_1_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>\<exists>v stack_tl. it_stack dfs_state = v # stack_tl;
    hd (it_stack dfs_state) \<noteq> t;
    nbs_has (it_cursors dfs_state) (hd (it_stack dfs_state));
    \<not> (seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) (hd (it_stack dfs_state))))\<rbrakk>
      \<Longrightarrow> P\<rbrakk> \<Longrightarrow>
   P"
  by (auto simp: DFS_it_call_1_conds_def split: list.splits)

definition "DFS_it_upd1 (dfs_state::('v, 'sset, 'nbs) DFS_it_state) = (
    let
      v = hd (it_stack dfs_state);
      u = nbs_current (it_cursors dfs_state) v
    in
      dfs_state \<lparr>it_stack := u # (it_stack dfs_state), it_seen := seen_insert u (it_seen dfs_state),
                 it_cursors := nbs_move (it_cursors dfs_state) v\<rparr>)"

definition "DFS_it_call_2_conds (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
    (case it_stack dfs_state of (v # stack_tl) \<Rightarrow>
       v \<noteq> t \<and> nbs_has (it_cursors dfs_state) v \<and>
       seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) v)
     | _ \<Rightarrow> False)"

lemma DFS_it_call_2_conds[call_cond_elims]:
  "DFS_it_call_2_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>\<exists>v stack_tl. it_stack dfs_state = v # stack_tl;
    hd (it_stack dfs_state) \<noteq> t;
    nbs_has (it_cursors dfs_state) (hd (it_stack dfs_state));
    seen_isin (it_seen dfs_state) (nbs_current (it_cursors dfs_state) (hd (it_stack dfs_state)))\<rbrakk>
      \<Longrightarrow> P\<rbrakk> \<Longrightarrow>
   P"
  by (auto simp: DFS_it_call_2_conds_def split: list.splits)

definition "DFS_it_upd2 (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
  (dfs_state \<lparr>it_cursors := nbs_move (it_cursors dfs_state) (hd (it_stack dfs_state))\<rparr>)"

definition "DFS_it_call_3_conds (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
    (case it_stack dfs_state of (v # stack_tl) \<Rightarrow>
       v \<noteq> t \<and> \<not> nbs_has (it_cursors dfs_state) v
     | _ \<Rightarrow> False)"

lemma DFS_it_call_3_conds[call_cond_elims]:
  "DFS_it_call_3_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>\<exists>v stack_tl. it_stack dfs_state = v # stack_tl;
    hd (it_stack dfs_state) \<noteq> t;
    \<not> nbs_has (it_cursors dfs_state) (hd (it_stack dfs_state))\<rbrakk>
      \<Longrightarrow> P\<rbrakk> \<Longrightarrow>
   P"
  by (auto simp: DFS_it_call_3_conds_def split: list.splits)

definition "DFS_it_upd3 (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
  (dfs_state \<lparr>it_stack := tl (it_stack dfs_state)\<rparr>)"

definition "DFS_it_ret_1_conds (dfs_state::('v, 'sset, 'nbs) DFS_it_state) = (it_stack dfs_state = [])"

lemma DFS_it_ret_1_conds[call_cond_elims]:
  "DFS_it_ret_1_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>it_stack dfs_state = []\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow>
   P"
  by (auto simp: DFS_it_ret_1_conds_def)

lemma DFS_it_ret_1_condsI[call_cond_intros]:
  "\<lbrakk>it_stack dfs_state = []\<rbrakk> \<Longrightarrow> DFS_it_ret_1_conds dfs_state"
  by (auto simp: DFS_it_ret_1_conds_def)

definition "DFS_it_ret1 (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
  (dfs_state \<lparr>return := NotReachable\<rparr>)"

definition "DFS_it_ret_2_conds (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
   (case it_stack dfs_state of (v # stack_tl) \<Rightarrow> v = t
     | _ \<Rightarrow> False)"

lemma DFS_it_ret_2_conds[call_cond_elims]:
  "DFS_it_ret_2_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<And>v stack_tl. \<lbrakk>it_stack dfs_state = v # stack_tl;
    (hd (it_stack dfs_state)) = t\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow>
   P"
  by (auto simp: DFS_it_ret_2_conds_def split: list.splits)

lemma DFS_it_ret_2_condsI[call_cond_intros]:
  "\<And>v stack_tl. \<lbrakk>it_stack dfs_state = v # stack_tl; (hd (it_stack dfs_state)) = t\<rbrakk>
     \<Longrightarrow>
     DFS_it_ret_2_conds dfs_state"
  by (auto simp: DFS_it_ret_2_conds_def)

definition "DFS_it_ret2 (dfs_state::('v, 'sset, 'nbs) DFS_it_state) =
  (dfs_state \<lparr>return := Reachable\<rparr>)"

text \<open>The branches are those of the skeleton.\<close>

lemma DFS_it_branches_skel:
  "DFS_it_call_1_conds = skel.DFS_Iter_Skel_call_1_conds"
  "DFS_it_call_2_conds = skel.DFS_Iter_Skel_call_2_conds"
  "DFS_it_call_3_conds = skel.DFS_Iter_Skel_call_3_conds"
  "DFS_it_ret_1_conds = skel.DFS_Iter_Skel_ret_1_conds"
  "DFS_it_ret_2_conds = skel.DFS_Iter_Skel_ret_2_conds"
  "DFS_it_upd1 = skel.DFS_Iter_Skel_upd1"
  "DFS_it_upd2 = skel.DFS_Iter_Skel_upd2"
  "DFS_it_upd3 = skel.DFS_Iter_Skel_upd3"
  "DFS_it_ret1 = skel.DFS_Iter_Skel_ret1"
  "DFS_it_ret2 = skel.DFS_Iter_Skel_ret2"
  by (auto simp: fun_eq_iff DFS_it_call_1_conds_def skel.DFS_Iter_Skel_call_1_conds_def
                 DFS_it_call_2_conds_def skel.DFS_Iter_Skel_call_2_conds_def
                 DFS_it_call_3_conds_def skel.DFS_Iter_Skel_call_3_conds_def
                 DFS_it_ret_1_conds_def skel.DFS_Iter_Skel_ret_1_conds_def
                 DFS_it_ret_2_conds_def skel.DFS_Iter_Skel_ret_2_conds_def
                 DFS_it_upd1_def skel.DFS_Iter_Skel_upd1_def DFS_it_upd2_def skel.DFS_Iter_Skel_upd2_def
                 DFS_it_upd3_def skel.DFS_Iter_Skel_upd3_def DFS_it_ret1_def skel.DFS_Iter_Skel_ret1_def
                 DFS_it_ret2_def skel.DFS_Iter_Skel_ret2_def
                 it_found_def it_on_found_def it_on_empty_def it_on_backtrack_def
           split: list.splits)

lemmas DFS_it_cases = skel.DFS_Iter_Skel_cases[folded DFS_it_branches_skel]

lemmas DFS_it_simps = skel.DFS_Iter_Skel_simps[folded DFS_it_branches_skel]

lemmas DFS_it_induct = skel.DFS_Iter_Skel_induct[folded DFS_it_branches_skel]

lemmas DFS_it_domintros = skel.DFS_Iter_Skel_domintros[folded DFS_it_branches_skel]

lemmas DFS_it_impl_same = skel.DFS_Iter_Skel_impl_same

text \<open>One step of the loop. The states reached from the initial state by steps are those the
      run passes through.\<close>

definition "DFS_it_step dfs_state dfs_state' =
  ((DFS_it_call_1_conds dfs_state \<and> dfs_state' = DFS_it_upd1 dfs_state) \<or>
   (DFS_it_call_2_conds dfs_state \<and> dfs_state' = DFS_it_upd2 dfs_state) \<or>
   (DFS_it_call_3_conds dfs_state \<and> dfs_state' = DFS_it_upd3 dfs_state))"

subsection \<open>Invariants and relation to the original DFS\<close>

definition "invar_it dfs_state =
  (seen_invar (it_seen dfs_state) \<and> nbs_invar (it_cursors dfs_state) \<and>
   distinct (it_stack dfs_state) \<and>
   set (it_stack dfs_state) \<subseteq> seen_abstract (it_seen dfs_state) \<and>
   seen_abstract (it_seen dfs_state) \<subseteq> dVs (Graph.digraph_abs G) \<and>
   (\<forall>v\<in>K. nbs_abstract (it_cursors dfs_state) v = t_set (\<N>\<^sub>G v) \<and>
           nbs_iterated (it_cursors dfs_state) v \<subseteq> seen_abstract (it_seen dfs_state)))"

definition "state_rel_it dfs_state dfs_it_state =
  (stack dfs_state = it_stack dfs_it_state \<and>
   DFS_state.return dfs_state = DFS_it_state.return dfs_it_state \<and>
   t_set (seen dfs_state) = seen_abstract (it_seen dfs_it_state))"

end

locale \<^marker>\<open>provenance ai_human\<close> DFS_by_Iterator_thms =
  DFS_by_Iterator + DFS_thms where lookup = lookup +
  assumes vertices_in_U: "dVs (Graph.digraph_abs G) \<subseteq> U"
    and vertices_in_K: "dVs (Graph.digraph_abs G) \<subseteq> K"
    and nbs_init_invar: "nbs_invar nbs_init"
    and nbs_init_iterated: "\<And>v. v \<in> K \<Longrightarrow> nbs_iterated nbs_init v = {}"
    and nbs_init_remaining:
      "\<And>v. v \<in> K \<Longrightarrow> nbs_remaining nbs_init v = t_set (\<N>\<^sub>G v)"
begin

sublocale skel: DFS_Iter_Skel_thms
  where nbs_invar = nbs_invar and nbs_abstract = nbs_abstract and nbs_current = nbs_current
    and nbs_has = nbs_has and nbs_iterated = nbs_iterated and nbs_remaining = nbs_remaining
    and nbs_move = nbs_move and K = K
    and seen_invar = seen_invar and seen_abstract = seen_abstract and seen_empty = seen_empty
    and seen_insert = seen_insert and seen_delete = seen_delete and seen_isin = seen_isin
    and U = U and G = "Graph.digraph_abs G"
    and found = it_found and on_found = it_on_found and on_empty = it_on_empty
    and on_backtrack = it_on_backtrack
proof(unfold_locales, goal_cases)
  case 1
  show ?case
    using Graph.finite_vertices[OF graph_inv] vertices_in_U vertices_in_K
    by (simp add: skel.DFS_Iter_Skel_axiom_def finite_vertices_iff)
qed (simp_all add: it_on_found_def it_on_empty_def it_on_backtrack_def)

lemma it_found_target:
  "it_stack dfs_state \<noteq> [] \<Longrightarrow> it_found dfs_state = (hd (it_stack dfs_state) = t)"
  by (auto simp: it_found_def split: list.splits)

subsubsection \<open>The invariant\<close>

text \<open>The invariant is the conjunction of the basic invariants of the skeleton, together with
      the seen vertices being vertices of the graph.\<close>

lemma invar_it_skel:
  "invar_it dfs_state \<longleftrightarrow>
     skel.invar_1 dfs_state \<and> skel.invar_cursors dfs_state \<and> skel.invar_seen_stack dfs_state \<and>
     skel.invar_iterated_seen dfs_state \<and>
     seen_abstract (it_seen dfs_state) \<subseteq> dVs (Graph.digraph_abs G)"
  using vertices_in_K
  by (auto simp: invar_it_def skel.invar_1_def skel.invar_cursors_def skel.invar_seen_stack_def
                 skel.invar_iterated_seen_def)

lemma top_in_K:
  assumes "invar_it st" "it_stack st = v # stack_tl"
  shows "v \<in> K"
  using assms vertices_in_K by (auto simp: invar_it_def)

lemma current_in_neighbourhood:
  assumes "invar_it st" "v \<in> K" "nbs_has (it_cursors st) v"
  shows "nbs_remaining (it_cursors st) v \<noteq> {}" "nbs_current (it_cursors st) v \<in> t_set (\<N>\<^sub>G v)"
proof-
  have C: "nbs_invar (it_cursors st)" "nbs_abstract (it_cursors st) v = t_set (\<N>\<^sub>G v)"
    using assms(1,2) by (auto simp: invar_it_def)
  show rem: "nbs_remaining (it_cursors st) v \<noteq> {}"
    using nbs.idx_has[OF C(1) assms(2)] assms(3) by simp
  show "nbs_current (it_cursors st) v \<in> t_set (\<N>\<^sub>G v)"
    using nbs.idx_current[OF C(1) assms(2) rem] nbs.idx_partition_union[OF C(1) assms(2)] C(2)
    by blast
qed

lemma invar_it_holds:
  assumes "invar_it st"
  shows "DFS_it_call_1_conds st \<Longrightarrow> invar_it (DFS_it_upd1 st)"
        "DFS_it_call_2_conds st \<Longrightarrow> invar_it (DFS_it_upd2 st)"
        "DFS_it_call_3_conds st \<Longrightarrow> invar_it (DFS_it_upd3 st)"
proof-
  have skel: "skel.invar_1 st" "skel.invar_cursors st" "skel.invar_seen_stack st"
    "skel.invar_iterated_seen st" "seen_abstract (it_seen st) \<subseteq> dVs (Graph.digraph_abs G)"
    using assms by (auto simp: invar_it_skel)
  show "invar_it (DFS_it_upd1 st)" if "DFS_it_call_1_conds st"
  proof-
    have c: "skel.DFS_Iter_Skel_call_1_conds st"
      using that by (simp add: DFS_it_branches_skel)
    show ?thesis
      unfolding invar_it_skel DFS_it_branches_skel
      by (rule skel.upd1_props[OF c skel(1-3)])
         (use c skel in \<open>auto intro: skel.invar_1_holds_1 skel.invar_cursors_holds_1
                                  skel.invar_seen_stack_holds_1 skel.invar_iterated_seen_holds_1\<close>)
  qed
  show "invar_it (DFS_it_upd2 st)" if "DFS_it_call_2_conds st"
  proof-
    have c: "skel.DFS_Iter_Skel_call_2_conds st"
      using that by (simp add: DFS_it_branches_skel)
    show ?thesis
      unfolding invar_it_skel DFS_it_branches_skel
      by (rule skel.upd2_props[OF c skel(1-3)])
         (use c skel in \<open>auto intro: skel.invar_1_holds_2 skel.invar_cursors_holds_2
                                  skel.invar_seen_stack_holds_2 skel.invar_iterated_seen_holds_2\<close>)
  qed
  show "invar_it (DFS_it_upd3 st)" if "DFS_it_call_3_conds st"
  proof-
    have c: "skel.DFS_Iter_Skel_call_3_conds st"
      using that by (simp add: DFS_it_branches_skel)
    show ?thesis
      unfolding invar_it_skel DFS_it_branches_skel
      by (rule skel.upd3_props[OF c skel(1,3)])
         (use c skel in \<open>auto intro: skel.invar_1_holds_3 skel.invar_cursors_holds_3
                                  skel.invar_seen_stack_holds_3 skel.invar_iterated_seen_holds_3\<close>)
  qed
qed

lemma invar_it_initial: "invar_it initial_state_it"
proof-
  have U: "s \<in> U"
    using vertices_in_U by blast
  have C: "nbs_abstract nbs_init v = t_set (\<N>\<^sub>G v)" "nbs_iterated nbs_init v = {}" if "v \<in> K" for v
    using nbs.idx_partition_union[OF nbs_init_invar that] nbs_init_iterated[OF that]
          nbs_init_remaining[OF that]
    by auto
  show "invar_it initial_state_it"
    using C seen_set.fixed_univ_set_insert[OF seen_set.fixed_univ_set_empty(1) U]
    by (simp add: invar_it_def initial_state_it_def nbs_init_invar seen_set.fixed_univ_set_empty(2))
qed

text \<open>A vertex is only pushed if it is unseen, so the stack is shorter than the number of
      vertices.\<close>

lemma DFS_it_push_length:
  assumes "invar_it st" "DFS_it_call_1_conds st"
  shows "length (it_stack st) < card (dVs (Graph.digraph_abs G))"
proof-
  have "distinct (it_stack (DFS_it_upd1 st))"
    "set (it_stack (DFS_it_upd1 st)) \<subseteq> dVs (Graph.digraph_abs G)"
    using invar_it_holds(1)[OF assms] by (auto simp: invar_it_def)
  thus ?thesis
    using card_mono[OF Graph.finite_vertices[OF graph_inv], of "set (it_stack (DFS_it_upd1 st))"]
          distinct_card[of "it_stack (DFS_it_upd1 st)"]
    by (auto simp: DFS_it_upd1_def Let_def)
qed

subsubsection \<open>Termination\<close>

lemma DFS_it_terminates:
  assumes "invar_it st"
  shows "DFS_it_dom st"
  using assms
  by (auto simp: invar_it_skel intro: skel.DFS_Iter_Skel_terminates)

subsubsection \<open>Relation to the original DFS\<close>

text \<open>If, in the states the run passes through, the iterators choose the neighbour that the original
      DFS selects, the iterator version simulates the original one.\<close>

context
  assumes nbs_sel:
      "\<And>st v stack_tl X. \<lbrakk>DFS_it_step\<^sup>*\<^sup>* initial_state_it st; DFS_it_call_1_conds st;
         it_stack st = v # stack_tl; vset_inv X; t_set X = seen_abstract (it_seen st)\<rbrakk> \<Longrightarrow>
         nbs_current (it_cursors st) v = sel ((\<N>\<^sub>G v) -\<^sub>G X)"
begin

lemma DFS_it_call_1_step:
  assumes "DFS_it_call_1_conds st" "invar_it st" "DFS_it_step\<^sup>*\<^sup>* initial_state_it st"
          "state_rel_it ds st" "invar_1 ds"
  shows "DFS_call_1_conds ds" "state_rel_it (DFS_upd1 ds) (DFS_it_upd1 st)"
proof-
  obtain v stack_tl where stack: "it_stack st = v # stack_tl" and "v \<noteq> t"
    and has: "nbs_has (it_cursors st) v"
    and unseen: "\<not> seen_isin (it_seen st) (nbs_current (it_cursors st) v)"
    using assms(1) by (auto simp: DFS_it_call_1_conds_def split: list.splits)
  define u where "u = nbs_current (it_cursors st) v"
  have K: "v \<in> K"
    using top_in_K[OF assms(2) stack] .
  have invs: "seen_invar (it_seen st)"
    using assms(2) by (auto simp: invar_it_def)
  have u_N: "u \<in> t_set (\<N>\<^sub>G v)"
    using current_in_neighbourhood(2)[OF assms(2) K has] by (auto simp: u_def)
  have seen_rel: "t_set (seen ds) = seen_abstract (it_seen st)" "stack ds = it_stack st"
    using assms(4) by (auto simp: state_rel_it_def)
  have u_unseen: "u \<notin> t_set (seen ds)"
    using unseen seen_set.fixed_univ_set_isin[OF invs(1)] seen_rel(1) by (simp add: u_def)
  have seen_inv: "vset_inv (seen ds)"
    using assms(5) by (auto simp: invar_1_def)
  have diff: "t_set ((\<N>\<^sub>G v) -\<^sub>G seen ds) = t_set (\<N>\<^sub>G v) - t_set (seen ds)"
    using set_ops.set_diff[OF _ seen_inv] by simp
  hence "(\<N>\<^sub>G v) -\<^sub>G seen ds \<noteq> \<emptyset>\<^sub>N"
    using u_N u_unseen Graph.vset.emptyD(1) by blast
  thus "DFS_call_1_conds ds"
    using stack \<open>v \<noteq> t\<close> seen_rel(2) by (simp add: DFS_call_1_conds_def)
  have u_sel: "u = sel ((\<N>\<^sub>G v) -\<^sub>G seen ds)"
    using nbs_sel[OF assms(3,1) stack seen_inv seen_rel(1)] by (simp add: u_def)
  have U: "u \<in> U"
    using u_N vertices_in_U by auto
  have new_seen: "seen_abstract (seen_insert u (it_seen st)) = Set.insert u (seen_abstract (it_seen st))"
    using seen_set.fixed_univ_set_insert(2)[OF invs(1) U] .
  show "state_rel_it (DFS_upd1 ds) (DFS_it_upd1 st)"
    using seen_rel assms(4) new_seen
    by (simp add: state_rel_it_def DFS_upd1_def DFS_it_upd1_def Let_def stack
                  u_def[symmetric] u_sel[symmetric] Graph.vset.set.set_insert[OF seen_inv])
qed

lemma DFS_it_call_3_step:
  assumes "DFS_it_call_3_conds st" "invar_it st" "state_rel_it ds st" "invar_1 ds"
  shows "DFS_call_2_conds ds" "state_rel_it (DFS_upd2 ds) (DFS_it_upd3 st)"
proof-
  obtain v stack_tl where stack: "it_stack st = v # stack_tl" and "v \<noteq> t"
    and has: "\<not> nbs_has (it_cursors st) v"
    using assms(1) by (auto simp: DFS_it_call_3_conds_def split: list.splits)
  have K: "v \<in> K"
    using top_in_K[OF assms(2) stack] .
  have invs: "nbs_invar (it_cursors st)" "nbs_abstract (it_cursors st) v = t_set (\<N>\<^sub>G v)"
    "nbs_iterated (it_cursors st) v \<subseteq> seen_abstract (it_seen st)"
    using assms(2) K by (auto simp: invar_it_def)
  have seen_inv: "vset_inv (seen ds)"
    using assms(4) by (auto simp: invar_1_def)
  have "t_set (\<N>\<^sub>G v) \<subseteq> t_set (seen ds)"
    using nbs.idx_has[OF invs(1) K] nbs.idx_partition_union[OF invs(1) K] has invs(2,3) assms(3)
    by (auto simp: state_rel_it_def)
  hence "t_set ((\<N>\<^sub>G v) -\<^sub>G seen ds) = {}"
    using set_ops.set_diff[OF Graph.neighbourhood_invars'[OF graph_inv(1)] seen_inv] by auto
  hence "(\<N>\<^sub>G v) -\<^sub>G seen ds = \<emptyset>\<^sub>N"
    using Graph.vset.emptyD(2)[OF _ set_ops.invar_diff[OF Graph.neighbourhood_invars'[OF graph_inv(1)]
                                                           seen_inv]]
    by blast
  thus "DFS_call_2_conds ds"
    using stack \<open>v \<noteq> t\<close> assms(3) by (simp add: DFS_call_2_conds_def state_rel_it_def)
  show "state_rel_it (DFS_upd2 ds) (DFS_it_upd3 st)"
    using assms(3) by (simp add: state_rel_it_def DFS_upd2_def DFS_it_upd3_def)
qed

lemma DFS_it_ret_1_step:
  assumes "DFS_it_ret_1_conds st" "state_rel_it ds st"
  shows "DFS_ret_1_conds ds" "state_rel_it (DFS_ret1 ds) (DFS_it_ret1 st)"
  using assms
  by (auto simp: DFS_it_ret_1_conds_def state_rel_it_def DFS_ret1_def DFS_it_ret1_def
          intro: DFS_call_4_condsI)

lemma DFS_it_ret_2_step:
  assumes "DFS_it_ret_2_conds st" "state_rel_it ds st"
  shows "DFS_ret_2_conds ds" "state_rel_it (DFS_ret2 ds) (DFS_it_ret2 st)"
  using assms
  by (auto simp: DFS_it_ret_2_conds_def state_rel_it_def DFS_ret2_def DFS_it_ret2_def
          intro: DFS_ret_2_condsI split: list.splits)

lemma state_rel_it_holds:
  assumes "DFS_it_dom st" "invar_it st" "DFS_it_step\<^sup>*\<^sup>* initial_state_it st" "state_rel_it ds st"
          "invar_1 ds" "invar_seen_stack ds"
  shows "state_rel_it (DFS ds) (DFS_it st)"
  using assms(2-)
proof(induction arbitrary: ds rule: DFS_it_induct[OF assms(1)])
  case IH: (1 st)
  have dom: "DFS_dom ds"
    using IH(8,9) by (rule DFS_terminates)
  have reach: "DFS_it_step\<^sup>*\<^sup>* initial_state_it st'" if "DFS_it_step st st'" for st'
    using IH(6) that by (rule rtranclp.rtrancl_into_rtrancl)
  show ?case
  proof(rule DFS_it_cases[where dfs_state = st])
    assume c: "DFS_it_call_1_conds st"
    note s = DFS_it_call_1_step[OF c IH(5-8)]
    show ?thesis
      using IH(2)[OF c invar_it_holds(1)[OF IH(5) c] reach s(2) invar_1_holds_1[OF s(1) IH(8)]
                     invar_seen_stack_holds_1[OF s(1) IH(8,9)]] c
      by (simp add: DFS_it_simps(1)[OF IH(1) c] DFS_simps(1)[OF dom s(1)] DFS_it_step_def)
  next
    assume c: "DFS_it_call_2_conds st"
    show ?thesis
      using IH(3)[OF c invar_it_holds(2)[OF IH(5) c] reach _ IH(8,9)] IH(7) c
      by (simp add: DFS_it_simps(2)[OF IH(1) c] state_rel_it_def DFS_it_upd2_def DFS_it_step_def)
  next
    assume c: "DFS_it_call_3_conds st"
    note s = DFS_it_call_3_step[OF c IH(5,7,8)]
    show ?thesis
      using IH(4)[OF c invar_it_holds(3)[OF IH(5) c] reach s(2) invar_1_holds_2[OF s(1) IH(8)]
                     invar_seen_stack_holds_2[OF s(1) IH(8,9)]] c
      by (simp add: DFS_it_simps(3)[OF IH(1) c] DFS_simps(2)[OF dom s(1)] DFS_it_step_def)
  next
    assume c: "DFS_it_ret_1_conds st"
    note s = DFS_it_ret_1_step[OF c IH(7)]
    show ?thesis
      using s(2) by (simp add: DFS_it_simps(4)[OF IH(1) c] DFS_simps(3)[OF dom s(1)])
  next
    assume c: "DFS_it_ret_2_conds st"
    note s = DFS_it_ret_2_step[OF c IH(7)]
    show ?thesis
      using s(2) by (simp add: DFS_it_simps(5)[OF IH(1) c] DFS_simps(4)[OF dom s(1)])
  qed
qed

lemma initial_state_it_rel: "state_rel_it initial_state initial_state_it"
proof-
  have U: "s \<in> U"
    using vertices_in_U by blast
  show ?thesis
    using seen_set.fixed_univ_set_insert(2)[OF seen_set.fixed_univ_set_empty(1) U]
    by (simp add: state_rel_it_def initial_state_def initial_state_it_def
                  seen_set.fixed_univ_set_empty(2) Graph.vset.set.set_insert Graph.vset.set.invar_empty
                  Graph.vset.set.set_empty)
qed

lemma DFS_it_simulates_DFS:
  "state_rel_it (DFS initial_state) (DFS_it initial_state_it)"
  using state_rel_it_holds[OF DFS_it_terminates[OF invar_it_initial] invar_it_initial rtranclp.rtrancl_refl
                              initial_state_it_rel initial_state_props(1,3)] .

text \<open>The correctness of the original DFS carries over along the simulation.\<close>

lemma DFS_it_correct_1_by_DFS:
  assumes "DFS_it_state.return (DFS_it initial_state_it) = NotReachable"
  shows   "\<nexists>p. distinct p \<and> vwalk_bet (Graph.digraph_abs G) s p t"
  using DFS_correct_1 assms DFS_it_simulates_DFS by (simp add: state_rel_it_def)

lemma DFS_it_correct_2_by_DFS:
  assumes "DFS_it_state.return (DFS_it initial_state_it) = Reachable"
  shows "vwalk_bet (Graph.digraph_abs G) s (rev (it_stack (DFS_it initial_state_it))) t"
        "distinct (rev (it_stack (DFS_it initial_state_it)))"
  using DFS_correct_2 assms DFS_it_simulates_DFS by (simp add: state_rel_it_def)+

end

subsubsection \<open>Correctness\<close>

text \<open>The correctness follows from the skeleton, for any order of iteration. Initially, the stack
      is the source, which is the only seen vertex, and nothing is excluded.\<close>

lemma initial_state_it_props:
  "skel.invar_1 initial_state_it" "skel.invar_cursors initial_state_it"
  "skel.invar_seen_stack initial_state_it" "skel.invar_iterated_seen initial_state_it"
  "skel.invar_stack_walk initial_state_it" "skel.invar_stack_bottom s initial_state_it"
  "skel.invar_excluded {} initial_state_it" "skel.invar_seen_grows {s} initial_state_it"
  "skel.invar_closed {} initial_state_it" "skel.invar_no_target (\<lambda>v. v = t) {} initial_state_it"
proof-
  have "s \<in> U" "s \<in> K"
    using vertices_in_U vertices_in_K by blast+
  thus "skel.invar_1 initial_state_it" "skel.invar_cursors initial_state_it"
    "skel.invar_seen_stack initial_state_it" "skel.invar_iterated_seen initial_state_it"
    "skel.invar_stack_walk initial_state_it" "skel.invar_stack_bottom s initial_state_it"
    "skel.invar_excluded {} initial_state_it" "skel.invar_seen_grows {s} initial_state_it"
    "skel.invar_closed {} initial_state_it" "skel.invar_no_target (\<lambda>v. v = t) {} initial_state_it"
    using invar_it_initial
    by (auto simp: invar_it_skel skel.invar_stack_walk_def skel.invar_stack_bottom_def
                   skel.invar_excluded_def skel.invar_seen_grows_def skel.invar_closed_def
                   skel.invar_no_target_def initial_state_it_def seen_set.fixed_univ_set_empty(1,2))
qed

text \<open>The search answers @{term NotReachable} exactly when its stack runs empty.\<close>

lemma DFS_it_return_holds:
  assumes "DFS_it_dom st"
  shows "(DFS_it_state.return (DFS_it st) = NotReachable \<and> it_stack (DFS_it st) = []) \<or>
         (DFS_it_state.return (DFS_it st) = Reachable \<and> it_stack (DFS_it st) \<noteq> [])"
proof(induction rule: DFS_it_induct[OF assms])
  case IH: (1 st)
  show ?case
    apply(rule DFS_it_cases[where dfs_state = st])
    by (auto simp: DFS_it_simps[OF IH(1)] IH(2-) DFS_it_ret1_def DFS_it_ret2_def
             elim: DFS_it_ret_1_conds DFS_it_ret_2_conds)
qed

lemma DFS_it_correct_1_strong:
  assumes "DFS_it_state.return (DFS_it initial_state_it) = NotReachable"
  shows   "\<nexists>p. vwalk_bet (Graph.digraph_abs G) s p t"
proof
  assume "\<exists>p. vwalk_bet (Graph.digraph_abs G) s p t"
  then obtain p where p: "vwalk_bet (Graph.digraph_abs G) s p t"
    by blast
  have dom: "DFS_it_dom initial_state_it"
    using invar_it_initial by (rule DFS_it_terminates)
  hence "it_stack (DFS_it initial_state_it) = []"
    using DFS_it_return_holds assms by fastforce
  moreover have "s \<in> seen_abstract (it_seen (DFS_it initial_state_it))"
    using skel.invar_seen_grows_holds[OF dom initial_state_it_props(1-3,8)]
    by (auto simp: skel.invar_seen_grows_def)
  ultimately have "\<not> t = t"
    using skel.DFS_Iter_Skel_correct_2[where target = "\<lambda>v. v = t", OF it_found_target
            initial_state_it_props(1-4,9,10) _ _ p]
    by simp
  thus False
    by simp
qed

lemma DFS_it_correct_1:
  assumes "DFS_it_state.return (DFS_it initial_state_it) = NotReachable"
  shows   "\<nexists>p. distinct p \<and> vwalk_bet (Graph.digraph_abs G) s p t"
  using DFS_it_correct_1_strong[OF assms] by blast

lemma DFS_it_correct_2:
  assumes "DFS_it_state.return (DFS_it initial_state_it) = Reachable"
  shows "vwalk_bet (Graph.digraph_abs G) s (rev (it_stack (DFS_it initial_state_it))) t"
        "distinct (rev (it_stack (DFS_it initial_state_it)))"
proof-
  have dom: "DFS_it_dom initial_state_it"
    using invar_it_initial by (rule DFS_it_terminates)
  hence "it_stack (DFS_it initial_state_it) \<noteq> []"
    using DFS_it_return_holds assms by fastforce
  note props = skel.DFS_Iter_Skel_correct_1[where target = "\<lambda>v. v = t", OF it_found_target
                 initial_state_it_props(1-3,5-7) this]
  have walk: "successively (\<lambda>u v. (u, v) \<in> Graph.digraph_abs G)
                (rev (it_stack (DFS_it initial_state_it)))"
    using props(4) by simp
  moreover have "hd (rev (it_stack (DFS_it initial_state_it))) = s"
    "last (rev (it_stack (DFS_it initial_state_it))) = t"
    using props(1,2) \<open>it_stack (DFS_it initial_state_it) \<noteq> []\<close>
    by (simp_all add: hd_rev last_rev)
  ultimately show "vwalk_bet (Graph.digraph_abs G) s (rev (it_stack (DFS_it initial_state_it))) t"
    using \<open>it_stack (DFS_it initial_state_it) \<noteq> []\<close> skel.successively_dVs[OF walk]
          skel.successively_vwalk[OF walk]
    by (auto simp: Vwalk.vwalk_bet_def)
  show "distinct (rev (it_stack (DFS_it initial_state_it)))"
    using props(3) by simp
qed

end

end
