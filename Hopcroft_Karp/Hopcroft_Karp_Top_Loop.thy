theory Hopcroft_Karp_Top_Loop
  imports Hopcroft_Karp_Matching_Theory "Undirected_Set_Graphs.Bipartite"
    "HOL-Library.Discrete_Functions"
begin

provenance ai

section \<open>The Top Loop of the Hopcroft-Karp Algorithm over an Abstract Bipartite Graph\<close>

text \<open>The loop repeats phases until a phase returns no path. Each phase returns vertex-disjoint
  augmenting paths, and the loop augments the matching along all of them. The graph is an
  abstract bipartite graph @{term G} with the sides @{term L} and @{term R}; the matching and the
  phase are parameters.

  The contract of the phase states that the paths are augmenting paths, that they are pairwise
  vertex-disjoint, and that there is a path whenever there is an augmenting path. It also states
  that the paths are shortest augmenting paths and that every shortest augmenting path meets one
  of them. These two clauses are not needed for the correctness of the loop; they are the
  premises of the bound on the number of phases (@{text Hopcroft_Karp_Loop_phases}), which
  follows from the matching theory of @{theory Hopcroft_Karp.Hopcroft_Karp_Matching_Theory}.\<close>

subsection \<open>The program state\<close>

record \<^marker>\<open>provenance ai_human\<close> 'matching Hopcroft_Karp_Loop_state =
  current_matching :: 'matching
  phases :: nat

subsection \<open>Setup for automation\<close>

named_theorems call_cond_elims
named_theorems call_cond_intros
named_theorems ret_holds_intros
named_theorems invar_props_intros
named_theorems invar_props_elims
named_theorems invar_holds_intros

subsection \<open>The loop\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop =
  fixes G :: "'v set set" and L :: "'v set" and R :: "'v set"
    and empty_matching :: 'matching
    and augment :: "'matching \<Rightarrow> 'v list \<Rightarrow> 'matching"
    and matching_invar :: "'matching \<Rightarrow> bool"
    and matching_abstract :: "'matching \<Rightarrow> 'v set set"
    and phase :: "'matching \<Rightarrow> 'v list list"
begin

function \<^marker>\<open>provenance ai_human\<close> (domintros) Hopcroft_Karp_Loop ::
  "'matching Hopcroft_Karp_Loop_state \<Rightarrow> 'matching Hopcroft_Karp_Loop_state" where
  "Hopcroft_Karp_Loop state =
     (if phase (current_matching state) \<noteq> [] then
        let paths = phase (current_matching state) in
        Hopcroft_Karp_Loop
          (state \<lparr>current_matching := foldl augment (current_matching state) paths,
                  phases := Suc (phases state)\<rparr>)
      else state)"
  by pat_completeness auto

partial_function \<^marker>\<open>provenance ai_human\<close> (tailrec) Hopcroft_Karp_Loop_impl ::
  "'matching Hopcroft_Karp_Loop_state \<Rightarrow> 'matching Hopcroft_Karp_Loop_state" where
  "Hopcroft_Karp_Loop_impl state =
     (if phase (current_matching state) \<noteq> [] then
        let paths = phase (current_matching state) in
        Hopcroft_Karp_Loop_impl
          (state \<lparr>current_matching := foldl augment (current_matching state) paths,
                  phases := Suc (phases state)\<rparr>)
      else state)"

lemma Hopcroft_Karp_Loop_impl_same:
  assumes "Hopcroft_Karp_Loop_dom state"
  shows "Hopcroft_Karp_Loop_impl state = Hopcroft_Karp_Loop state"
  by (induction rule: Hopcroft_Karp_Loop.pinduct[OF assms])
     (auto simp add: Hopcroft_Karp_Loop_impl.simps Hopcroft_Karp_Loop.psimps)

definition \<^marker>\<open>provenance ai_human\<close> "initial_state = \<lparr>current_matching = empty_matching, phases = 0\<rparr>"

definition \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_Loop_run = Hopcroft_Karp_Loop initial_state"

definition \<^marker>\<open>provenance ai_human\<close> "Hopcroft_Karp_Loop_run_impl = Hopcroft_Karp_Loop_impl initial_state"

lemmas [code] = Hopcroft_Karp_Loop_impl.simps initial_state_def
  Hopcroft_Karp_Loop_run_impl_def

definition "Hopcroft_Karp_Loop_call_1_conds state = (phase (current_matching state) \<noteq> [])"

definition "Hopcroft_Karp_Loop_upd1 state =
  (let paths = phase (current_matching state) in
   state \<lparr>current_matching := foldl augment (current_matching state) paths,
          phases := Suc (phases state)\<rparr>)"

definition "Hopcroft_Karp_Loop_ret_1_conds state = (phase (current_matching state) = [])"

abbreviation "Hopcroft_Karp_Loop_ret1 state \<equiv> state"

definition "invar_matching state = matching_invar (current_matching state)"

definition "call_1_measure state = card G - card (matching_abstract (current_matching state))"

definition "Hopcroft_Karp_Loop_term_rel' = call_1_measure <*mlex*> {}"

lemma Hopcroft_Karp_Loop_call_1_conds[call_cond_elims]:
  "Hopcroft_Karp_Loop_call_1_conds state \<Longrightarrow>
     (phase (current_matching state) \<noteq> [] \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: Hopcroft_Karp_Loop_call_1_conds_def)

lemma Hopcroft_Karp_Loop_call_1_condsI[call_cond_intros]:
  "phase (current_matching state) \<noteq> [] \<Longrightarrow> Hopcroft_Karp_Loop_call_1_conds state"
  by (auto simp: Hopcroft_Karp_Loop_call_1_conds_def)

lemma Hopcroft_Karp_Loop_ret_1_conds[call_cond_elims]:
  "Hopcroft_Karp_Loop_ret_1_conds state \<Longrightarrow>
     (phase (current_matching state) = [] \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: Hopcroft_Karp_Loop_ret_1_conds_def)

lemma Hopcroft_Karp_Loop_ret_1_condsI[call_cond_intros]:
  "phase (current_matching state) = [] \<Longrightarrow> Hopcroft_Karp_Loop_ret_1_conds state"
  by (auto simp: Hopcroft_Karp_Loop_ret_1_conds_def)

lemma Hopcroft_Karp_Loop_cases:
  assumes "Hopcroft_Karp_Loop_call_1_conds state \<Longrightarrow> P"
    "Hopcroft_Karp_Loop_ret_1_conds state \<Longrightarrow> P"
  shows "P"
  using assms
  by (auto simp: Hopcroft_Karp_Loop_call_1_conds_def
                 Hopcroft_Karp_Loop_ret_1_conds_def)

lemma Hopcroft_Karp_Loop_simps:
  assumes "Hopcroft_Karp_Loop_dom state"
  shows "Hopcroft_Karp_Loop_call_1_conds state \<Longrightarrow>
           Hopcroft_Karp_Loop state =
             Hopcroft_Karp_Loop (Hopcroft_Karp_Loop_upd1 state)"
    "Hopcroft_Karp_Loop_ret_1_conds state \<Longrightarrow>
       Hopcroft_Karp_Loop state = Hopcroft_Karp_Loop_ret1 state"
  by (auto simp: Hopcroft_Karp_Loop.psimps[OF assms] Let_def
                 Hopcroft_Karp_Loop_upd1_def Hopcroft_Karp_Loop_call_1_conds_def
                 Hopcroft_Karp_Loop_ret_1_conds_def)

lemma Hopcroft_Karp_Loop_induct:
  assumes "Hopcroft_Karp_Loop_dom state"
  assumes "\<And>state. \<lbrakk>Hopcroft_Karp_Loop_dom state;
             Hopcroft_Karp_Loop_call_1_conds state \<Longrightarrow>
               P (Hopcroft_Karp_Loop_upd1 state)\<rbrakk> \<Longrightarrow> P state"
  shows "P state"
  apply(rule Hopcroft_Karp_Loop.pinduct[OF assms(1)])
  apply(rule assms(2)[simplified Hopcroft_Karp_Loop_call_1_conds_def
                                 Hopcroft_Karp_Loop_upd1_def])
  by (auto simp: Let_def)

lemma Hopcroft_Karp_Loop_domintros:
  assumes "Hopcroft_Karp_Loop_call_1_conds state \<Longrightarrow>
             Hopcroft_Karp_Loop_dom (Hopcroft_Karp_Loop_upd1 state)"
  shows "Hopcroft_Karp_Loop_dom state"
  using assms
  by (auto intro: Hopcroft_Karp_Loop.domintros
           simp: Hopcroft_Karp_Loop_call_1_conds_def Hopcroft_Karp_Loop_upd1_def
                 Let_def)

subsection \<open>Input conditions\<close>

text \<open>The graph is bipartite with finite sides.\<close>

definition "Hopcroft_Karp_Loop_axiom = (bipartite G L R \<and> finite L \<and> finite R)"

end

subsection \<open>The proofs\<close>

named_theorems termination_intros

text \<open>The contracts of the matching operations and of the phase.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop_thms = Hopcroft_Karp_Loop +
  assumes matching:
      "\<And>M. matching_invar M \<Longrightarrow> graph_matching G (matching_abstract M)"
      "matching_invar empty_matching"
      "matching_abstract empty_matching = {}"
    and augment:
      "\<And>M p. \<lbrakk>matching_invar M; graph_augmenting_path G (matching_abstract M) p\<rbrakk>
         \<Longrightarrow> matching_invar (augment M p)"
      "\<And>M p. \<lbrakk>matching_invar M; graph_augmenting_path G (matching_abstract M) p\<rbrakk>
         \<Longrightarrow> matching_abstract (augment M p) =
               symmetric_diff (matching_abstract M) (set (edges_of_path p))"
    and phase:
      "\<And>M p. \<lbrakk>matching_invar M; p \<in> set (phase M)\<rbrakk>
         \<Longrightarrow> graph_augmenting_path G (matching_abstract M) p"
      "\<And>M. matching_invar M \<Longrightarrow> sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) (phase M)"
      "\<And>M q. \<lbrakk>matching_invar M; graph_augmenting_path G (matching_abstract M) q\<rbrakk>
         \<Longrightarrow> phase M \<noteq> []"
      "\<And>M p q. \<lbrakk>matching_invar M; p \<in> set (phase M);
                graph_augmenting_path G (matching_abstract M) q\<rbrakk> \<Longrightarrow> length p \<le> length q"
      "\<And>M q. \<lbrakk>matching_invar M; graph_augmenting_path G (matching_abstract M) q;
              \<And>q'. graph_augmenting_path G (matching_abstract M) q' \<Longrightarrow> length q \<le> length q'\<rbrakk>
         \<Longrightarrow> \<exists>p\<in>set (phase M). set p \<inter> set q \<noteq> {}"
    and Hopcroft_Karp_Loop_axiom: Hopcroft_Karp_Loop_axiom
begin

lemma graph_invar_G[simp]: "graph_invar G"
  using Hopcroft_Karp_Loop_axiom finite_parts_bipartite_graph_invar
  by (auto simp: Hopcroft_Karp_Loop_axiom_def)

lemma finite_G[simp]: "finite G"
  by (simp add: finite_Vs_then_finite)

lemma graph_matching_finite: "graph_matching G M \<Longrightarrow> finite M"
  by (auto intro: finite_subset)

lemma finite_matching_abstract[simp]:
  "matching_invar M \<Longrightarrow> finite (matching_abstract M)"
  using matching(1) graph_matching_finite
  by blast

lemma upd1_current_matching[simp]:
  "current_matching (Hopcroft_Karp_Loop_upd1 state) =
     foldl augment (current_matching state) (phase (current_matching state))"
  by (simp add: Hopcroft_Karp_Loop_upd1_def Let_def)

lemma upd1_phases[simp]: "phases (Hopcroft_Karp_Loop_upd1 state) = Suc (phases state)"
  by (simp add: Hopcroft_Karp_Loop_upd1_def Let_def)

subsubsection \<open>Augmenting along the paths of a phase\<close>

lemma augment_keeps_paths:
  "\<lbrakk>matching_invar M; graph_augmenting_path G (matching_abstract M) p;
    matching_augmenting_path (matching_abstract M) q; set p \<inter> set q = {}\<rbrakk>
   \<Longrightarrow> matching_augmenting_path (matching_abstract (augment M p)) q"
  using matching(1)[of M]
    matching_augmenting_path_symm_diff_disjoint[where X = "set (edges_of_path p)" and q = q
      and M = "matching_abstract M"]
    disjoint_Vs_edges_of_path[of p q]
  by (auto simp: augment(2))

lemma augment_keeps_all_paths:
  "\<lbrakk>matching_invar M; \<forall>q \<in> set (p # ps). graph_augmenting_path G (matching_abstract M) q;
    sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) (p # ps)\<rbrakk>
   \<Longrightarrow> \<forall>q \<in> set ps. graph_augmenting_path G (matching_abstract (augment M p)) q"
  by (auto intro: augment_keeps_paths)

lemma augment_abstract_card:
  "\<lbrakk>matching_invar M; graph_augmenting_path G (matching_abstract M) p\<rbrakk>
   \<Longrightarrow> card (matching_abstract (augment M p)) = card (matching_abstract M) + 1"
  using matching(1)[of M] new_matching_plus_one[where M = "matching_abstract M" and p = p]
  by (auto simp: augment(2))

lemma augment_step_props:
  "\<lbrakk>matching_invar M; \<forall>q \<in> set (p # ps). graph_augmenting_path G (matching_abstract M) q;
    sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) (p # ps)\<rbrakk>
   \<Longrightarrow> matching_invar (augment M p) \<and>
       (\<forall>q \<in> set ps. graph_augmenting_path G (matching_abstract (augment M p)) q) \<and>
       card (matching_abstract (augment M p)) = card (matching_abstract M) + 1"
  by (auto intro: augment(1) augment_keeps_paths simp: augment_abstract_card)

lemma foldl_augment_props:
  "\<lbrakk>matching_invar M; \<forall>p \<in> set ps. graph_augmenting_path G (matching_abstract M) p;
    sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps\<rbrakk>
   \<Longrightarrow> matching_invar (foldl augment M ps) \<and>
       card (matching_abstract (foldl augment M ps)) = card (matching_abstract M) + length ps"
proof(induction ps arbitrary: M)
  case (Cons p ps)
  note step = augment_step_props[OF Cons.prems]
  have "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
    using Cons.prems(3)
    by simp
  hence "matching_invar (foldl augment (augment M p) ps) \<and>
         card (matching_abstract (foldl augment (augment M p) ps)) =
           card (matching_abstract (augment M p)) + length ps"
    using Cons.IH[of "augment M p"] step
    by blast
  thus ?case
    using step
    by simp
qed simp

lemma foldl_phase_props:
  "matching_invar M \<Longrightarrow>
   matching_invar (foldl augment M (phase M)) \<and>
   card (matching_abstract (foldl augment M (phase M))) =
     card (matching_abstract M) + length (phase M)"
  using foldl_augment_props[where M = M and ps = "phase M"] phase(1,2)
  by blast

lemmas foldl_phase_invar = foldl_phase_props[THEN conjunct1]
lemmas foldl_phase_card = foldl_phase_props[THEN conjunct2]

subsubsection \<open>The invariant\<close>

lemma invar_matching_props[invar_props_elims]:
  "invar_matching state \<Longrightarrow> (matching_invar (current_matching state) \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_matching_def)

lemma invar_matching_intro[invar_props_intros]:
  "matching_invar (current_matching state) \<Longrightarrow> invar_matching state"
  by (auto simp: invar_matching_def)

lemma invar_matching_holds_upd1[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_Loop_call_1_conds state; invar_matching state\<rbrakk>
   \<Longrightarrow> invar_matching (Hopcroft_Karp_Loop_upd1 state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros foldl_phase_invar)

lemma invar_matching_holds_ret_1:
  "\<lbrakk>Hopcroft_Karp_Loop_ret_1_conds state; invar_matching state\<rbrakk>
   \<Longrightarrow> invar_matching (Hopcroft_Karp_Loop_ret1 state)"
  by simp

lemma invar_matching_holds[invar_holds_intros]:
  assumes "Hopcroft_Karp_Loop_dom state" "invar_matching state"
  shows "invar_matching (Hopcroft_Karp_Loop state)"
  using assms(2)
proof(induction rule: Hopcroft_Karp_Loop_induct[OF assms(1)])
  case IH: (1 state)
  show ?case
    apply(rule Hopcroft_Karp_Loop_cases[where state = state])
    by (auto intro!: IH(2-) invar_holds_intros simp: Hopcroft_Karp_Loop_simps[OF IH(1)])
qed

subsubsection \<open>Termination\<close>

lemma phase_length_pos:
  "Hopcroft_Karp_Loop_call_1_conds state \<Longrightarrow> 0 < length (phase (current_matching state))"
  by (auto simp: Hopcroft_Karp_Loop_call_1_conds_def)

lemma card_matching_abstract_le:
  "matching_invar M \<Longrightarrow> card (matching_abstract M) \<le> card G"
  using matching(1)[of M]
  by (auto intro: card_mono)

lemma card_upd1:
  "\<lbrakk>Hopcroft_Karp_Loop_call_1_conds state; invar_matching state\<rbrakk>
   \<Longrightarrow> card (matching_abstract (current_matching (Hopcroft_Karp_Loop_upd1 state))) =
         card (matching_abstract (current_matching state)) + length (phase (current_matching state))"
  by (auto simp: foldl_phase_card elim!: invar_props_elims)

lemma card_phase_le:
  "matching_invar M \<Longrightarrow> card (matching_abstract M) + length (phase M) \<le> card G"
  using foldl_phase_card[of M] card_matching_abstract_le[of "foldl augment M (phase M)"]
    foldl_phase_invar[of M]
  by simp

lemma diff_less_gap: "\<lbrakk>(a::nat) + l \<le> c; 0 < l\<rbrakk> \<Longrightarrow> c - (a + l) < c - a"
  by arith

lemma gap_phase:
  "\<lbrakk>matching_invar M; phase M \<noteq> []\<rbrakk>
   \<Longrightarrow> card G - card (matching_abstract (foldl augment M (phase M))) <
       card G - card (matching_abstract M)"
  by (auto simp: foldl_phase_card intro: diff_less_gap card_phase_le)

lemma call_1_measure_upd1:
  "\<lbrakk>Hopcroft_Karp_Loop_call_1_conds state; invar_matching state\<rbrakk>
   \<Longrightarrow> call_1_measure (Hopcroft_Karp_Loop_upd1 state) < call_1_measure state"
  unfolding call_1_measure_def
  by (auto simp: Hopcroft_Karp_Loop_call_1_conds_def elim!: invar_props_elims intro: gap_phase)

lemma call_1_terminates[termination_intros]:
  "\<lbrakk>Hopcroft_Karp_Loop_call_1_conds state; invar_matching state\<rbrakk>
   \<Longrightarrow> (Hopcroft_Karp_Loop_upd1 state, state) \<in> call_1_measure <*mlex*> r"
  by (intro mlex_less call_1_measure_upd1)

lemma wf_term_rel: "wf Hopcroft_Karp_Loop_term_rel'"
  by (auto simp: wf_mlex Hopcroft_Karp_Loop_term_rel'_def)

lemma in_Hopcroft_Karp_Loop_term_rel'[termination_intros]:
  "\<lbrakk>Hopcroft_Karp_Loop_call_1_conds state; invar_matching state\<rbrakk> \<Longrightarrow>
     (Hopcroft_Karp_Loop_upd1 state, state) \<in> Hopcroft_Karp_Loop_term_rel'"
  by (simp add: Hopcroft_Karp_Loop_term_rel'_def call_1_terminates)

lemma Hopcroft_Karp_Loop_terminates[termination_intros]:
  assumes "invar_matching state"
  shows "Hopcroft_Karp_Loop_dom state"
  using wf_term_rel assms
proof(induction rule: wf_induct_rule)
  case (less x)
  show ?case
    by (rule Hopcroft_Karp_Loop_domintros)
       (auto intro: invar_matching_holds_upd1 less in_Hopcroft_Karp_Loop_term_rel')
qed

subsubsection \<open>Correctness\<close>

lemma no_augmenting_path_if_phase_empty:
  "\<lbrakk>matching_invar M; phase M = []\<rbrakk>
   \<Longrightarrow> \<nexists>p. graph_augmenting_path G (matching_abstract M) p"
  by (auto dest: phase(3))

lemma max_card_if_no_augmenting_path:
  "\<lbrakk>matching_invar M; \<nexists>p. graph_augmenting_path G (matching_abstract M) p\<rbrakk>
   \<Longrightarrow> max_card_matching G (matching_abstract M)"
  using matching(1)[of M] Berge[where M = "matching_abstract M" and G = G]
  by (auto simp: max_card_matching_def not_le)

lemma max_card_if_phase_empty:
  "\<lbrakk>matching_invar M; phase M = []\<rbrakk> \<Longrightarrow> max_card_matching G (matching_abstract M)"
  using max_card_if_no_augmenting_path no_augmenting_path_if_phase_empty
  by blast

lemma Hopcroft_Karp_Loop_correct_ret_1:
  "\<lbrakk>invar_matching state; Hopcroft_Karp_Loop_ret_1_conds state\<rbrakk>
   \<Longrightarrow> max_card_matching G (matching_abstract (current_matching state))"
  by (auto elim!: invar_props_elims call_cond_elims intro: max_card_if_phase_empty)

lemma ret1_holds[ret_holds_intros]:
  assumes "Hopcroft_Karp_Loop_dom state"
  shows "Hopcroft_Karp_Loop_ret_1_conds (Hopcroft_Karp_Loop state)"
proof(induction rule: Hopcroft_Karp_Loop_induct[OF assms])
  case IH: (1 state)
  show ?case
    apply(rule Hopcroft_Karp_Loop_cases[where state = state])
    by (auto intro!: IH(2-) intro: call_cond_intros
             simp: Hopcroft_Karp_Loop_simps[OF IH(1)] elim!: call_cond_elims)
qed

lemma initial_state_props:
  "invar_matching initial_state" "Hopcroft_Karp_Loop_dom initial_state"
  by (auto intro!: invar_props_intros Hopcroft_Karp_Loop_terminates
            simp: initial_state_def matching(2))

lemma Hopcroft_Karp_Loop_impl_to_Hopcroft_Karp_Loop:
  "Hopcroft_Karp_Loop_impl initial_state = Hopcroft_Karp_Loop initial_state"
  by (intro Hopcroft_Karp_Loop_impl_same initial_state_props)

lemma \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop_run_impl_same:
  "Hopcroft_Karp_Loop_run_impl = Hopcroft_Karp_Loop_run"
  by (simp add: Hopcroft_Karp_Loop_run_impl_def Hopcroft_Karp_Loop_run_def
                Hopcroft_Karp_Loop_impl_to_Hopcroft_Karp_Loop)

subsubsection \<open>Final correctness\<close>

text \<open>The loop computes a maximum cardinality matching.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop_correct_1:
  "max_card_matching G (matching_abstract (current_matching Hopcroft_Karp_Loop_run))"
  unfolding Hopcroft_Karp_Loop_run_def
  by (intro Hopcroft_Karp_Loop_correct_ret_1 invar_matching_holds ret1_holds
            initial_state_props)

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop_correct_2:
  "matching_invar (current_matching Hopcroft_Karp_Loop_run)"
  using invar_matching_holds[OF initial_state_props(2,1)]
  by (auto simp: Hopcroft_Karp_Loop_run_def elim!: invar_props_elims)

subsection \<open>The number of phases\<close>

text \<open>The number of phases is at most \<open>2 * \<surd>n\<close>, where \<open>n\<close> is the number of vertices of
  @{term G}. The argument is the classical one:
  \<^item> after @{term t} phases with paths, every augmenting path has at least \<open>2 * t + 2\<close> vertices,
    by the Hopcroft-Karp lemma (invariant @{text invar_shortest});
  \<^item> so a maximum matching has at most \<open>n div (2 * t + 2)\<close> edges more than the current matching
    (@{thm matching_gap_bound});
  \<^item> after \<open>\<surd>n\<close> phases, this is at most \<open>\<surd>n\<close>, and every further phase augments at least
    once (invariant @{text invar_phase_bound}).\<close>

subsubsection \<open>The matching after a phase\<close>

lemma augment_abstract_step:
  "\<lbrakk>matching_invar M; \<forall>q \<in> set (p # ps). graph_augmenting_path G (matching_abstract M) q;
    sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) (p # ps)\<rbrakk>
   \<Longrightarrow> matching_abstract (augment M p) \<oplus> path_edges ps =
       matching_abstract M \<oplus> path_edges (p # ps)"
  using path_edges_disjoint[of ps p]
  by (auto simp: augment(2) symm_diff_Un_disjoint)

lemma foldl_augment_abstract:
  "\<lbrakk>matching_invar M; \<forall>p \<in> set ps. graph_augmenting_path G (matching_abstract M) p;
    sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps\<rbrakk>
   \<Longrightarrow> matching_abstract (foldl augment M ps) = matching_abstract M \<oplus> path_edges ps"
proof(induction ps arbitrary: M)
  case (Cons p ps)
  note step = augment_step_props[OF Cons.prems]
  have "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
    using Cons.prems(3)
    by simp
  hence "matching_abstract (foldl augment (augment M p) ps) =
         matching_abstract (augment M p) \<oplus> path_edges ps"
    using Cons.IH[of "augment M p"] step
    by blast
  thus ?case
    using Cons.prems augment_abstract_step
    by simp
qed simp

lemma foldl_phase_abstract:
  "matching_invar M \<Longrightarrow>
   matching_abstract (foldl augment M (phase M)) = matching_abstract M \<oplus> path_edges (phase M)"
  using foldl_augment_abstract[where M = M and ps = "phase M"] phase(1,2)
  by blast

subsubsection \<open>The augmenting paths grow\<close>

definition "invar_shortest state =
  (\<forall>q. graph_augmenting_path G (matching_abstract (current_matching state)) q
       \<longrightarrow> 2 * phases state + 2 \<le> length q)"

lemma invar_shortest_props[invar_props_elims]:
  "invar_shortest state \<Longrightarrow>
   ((\<forall>q. graph_augmenting_path G (matching_abstract (current_matching state)) q
         \<longrightarrow> 2 * phases state + 2 \<le> length q) \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_shortest_def)

lemma invar_shortest_intro[invar_props_intros]:
  "\<forall>q. graph_augmenting_path G (matching_abstract (current_matching state)) q
        \<longrightarrow> 2 * phases state + 2 \<le> length q \<Longrightarrow> invar_shortest state"
  by (auto simp: invar_shortest_def)

lemma invar_shortest_initial: "invar_shortest initial_state"
  by (auto simp: invar_shortest_def initial_state_def matching_augmenting_path_def)

lemma shortest_phase_elem:
  "\<lbrakk>invar_matching state; invar_shortest state; p \<in> set (phase (current_matching state))\<rbrakk>
   \<Longrightarrow> 2 * phases state + 2 \<le> length p"
  by (auto elim!: invar_props_elims dest: phase(1))

lemma shortest_after_phase:
  assumes "matching_invar M" "p \<in> set (phase M)"
    "graph_augmenting_path G (matching_abstract M \<oplus> path_edges (phase M)) q"
  shows "length p + 2 \<le> length q"
  using assms(2,3)
  by (intro Hopcroft_Karp_lemma[OF graph_invar_G matching(1)[OF assms(1)] phase(1)[OF assms(1)]
        phase(2)[OF assms(1)] phase(4)[OF assms(1)] phase(5)[OF assms(1)]])

lemma hd_phase_in_phase:
  "Hopcroft_Karp_Loop_call_1_conds state \<Longrightarrow>
   hd (phase (current_matching state)) \<in> set (phase (current_matching state))"
  by (auto simp: Hopcroft_Karp_Loop_call_1_conds_def)

lemma shortest_upd1:
  "\<lbrakk>Hopcroft_Karp_Loop_call_1_conds state; invar_matching state; invar_shortest state;
    graph_augmenting_path G (matching_abstract (current_matching (Hopcroft_Karp_Loop_upd1 state))) q\<rbrakk>
   \<Longrightarrow> 2 * phases (Hopcroft_Karp_Loop_upd1 state) + 2 \<le> length q"
  using hd_phase_in_phase[of state]
    shortest_phase_elem[where state = state and p = "hd (phase (current_matching state))"]
    shortest_after_phase[where M = "current_matching state" and q = q
                           and p = "hd (phase (current_matching state))"]
  by (auto simp: foldl_phase_abstract elim!: invar_props_elims)

lemma invar_shortest_holds_upd1[invar_holds_intros]:
  "\<lbrakk>Hopcroft_Karp_Loop_call_1_conds state; invar_matching state; invar_shortest state\<rbrakk>
   \<Longrightarrow> invar_shortest (Hopcroft_Karp_Loop_upd1 state)"
  by (auto intro!: invar_props_intros intro: shortest_upd1)

lemma invar_shortest_holds_ret_1:
  "\<lbrakk>Hopcroft_Karp_Loop_ret_1_conds state; invar_shortest state\<rbrakk>
   \<Longrightarrow> invar_shortest (Hopcroft_Karp_Loop_ret1 state)"
  by simp

lemma invar_shortest_holds[invar_holds_intros]:
  assumes "Hopcroft_Karp_Loop_dom state" "invar_matching state" "invar_shortest state"
  shows "invar_shortest (Hopcroft_Karp_Loop state)"
  using assms(2,3)
proof(induction rule: Hopcroft_Karp_Loop_induct[OF assms(1)])
  case IH: (1 state)
  show ?case
    apply(rule Hopcroft_Karp_Loop_cases[where state = state])
    by (auto intro!: IH(2-) invar_holds_intros simp: Hopcroft_Karp_Loop_simps[OF IH(1)])
qed

subsubsection \<open>The bound\<close>

text \<open>The number of augmentations still possible from a state.\<close>

lemma matching_gap_state:
  "\<lbrakk>invar_matching state; invar_shortest state; graph_matching G Ms\<rbrakk>
   \<Longrightarrow> (card Ms - card (matching_abstract (current_matching state))) * (2 * phases state + 2)
         \<le> card (Vs G)"
  using matching_gap_bound[where G = G and M = "matching_abstract (current_matching state)"
                             and M' = Ms and l = "2 * phases state + 2"]
  by (fastforce elim!: invar_props_elims dest: matching(1))

lemma cancel_Suc_square:
  "(a::nat) * 2 * Suc s < Suc s * Suc s \<Longrightarrow> a \<le> s"
  by (simp only: mult_less_cancel2; linarith)

lemma gap_le_floor_sqrt:
  "a * (2 * floor_sqrt n + 2) \<le> n \<Longrightarrow> a \<le> floor_sqrt n"
  using Suc_floor_sqrt_power2_gt[of n]
  by (intro cancel_Suc_square) (simp add: power2_eq_square algebra_simps)

text \<open>Once \<open>\<surd>n\<close> phases have run, the number of phases plus the number of augmentations still
  possible is at most \<open>2 * \<surd>n\<close>. Each further phase augments at least once, so this sum does
  not grow.\<close>

definition "invar_phase_bound Ms state =
  (floor_sqrt (card (Vs G)) \<le> phases state \<longrightarrow>
     phases state + (card Ms - card (matching_abstract (current_matching state)))
       \<le> 2 * floor_sqrt (card (Vs G)))"

lemma invar_phase_bound_props[invar_props_elims]:
  "invar_phase_bound Ms state \<Longrightarrow>
   ((floor_sqrt (card (Vs G)) \<le> phases state \<longrightarrow>
      phases state + (card Ms - card (matching_abstract (current_matching state)))
        \<le> 2 * floor_sqrt (card (Vs G))) \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_phase_bound_def)

lemma invar_phase_bound_intro[invar_props_intros]:
  "floor_sqrt (card (Vs G)) \<le> phases state \<longrightarrow>
     phases state + (card Ms - card (matching_abstract (current_matching state)))
       \<le> 2 * floor_sqrt (card (Vs G)) \<Longrightarrow> invar_phase_bound Ms state"
  by (auto simp: invar_phase_bound_def)

lemma phase_bound_at_sqrt:
  assumes "invar_matching state" "invar_shortest state" "graph_matching G Ms"
    "phases state = floor_sqrt (card (Vs G))"
  shows "phases state + (card Ms - card (matching_abstract (current_matching state)))
           \<le> 2 * floor_sqrt (card (Vs G))"
  using gap_le_floor_sqrt[OF matching_gap_state[OF assms(1-3), unfolded assms(4)]] assms(4)
  by simp

lemma invar_phase_bound_initial:
  "graph_matching G Ms \<Longrightarrow> invar_phase_bound Ms initial_state"
  using phase_bound_at_sqrt[OF initial_state_props(1) invar_shortest_initial]
  by (auto simp: invar_phase_bound_def initial_state_def)

lemma max_card_graph_matching: "max_card_matching G Ms \<Longrightarrow> graph_matching G Ms"
  by (simp add: max_card_matching_def)

lemma card_le_max_card:
  "\<lbrakk>max_card_matching G Ms; matching_invar M\<rbrakk> \<Longrightarrow> card (matching_abstract M) \<le> card Ms"
  using matching(1)[of M]
  by (auto simp: max_card_matching_def)

lemma phase_bound_step_at_sqrt:
  "\<lbrakk>max_card_matching G Ms; Hopcroft_Karp_Loop_call_1_conds state; invar_matching state;
    invar_shortest state; phases (Hopcroft_Karp_Loop_upd1 state) = floor_sqrt (card (Vs G))\<rbrakk>
   \<Longrightarrow> phases (Hopcroft_Karp_Loop_upd1 state) +
         (card Ms - card (matching_abstract (current_matching (Hopcroft_Karp_Loop_upd1 state))))
         \<le> 2 * floor_sqrt (card (Vs G))"
  using phase_bound_at_sqrt[where state = "Hopcroft_Karp_Loop_upd1 state" and Ms = Ms]
    invar_matching_holds_upd1[of state] invar_shortest_holds_upd1[of state]
    max_card_graph_matching[of Ms]
  by auto

lemma card_upd1_le_max:
  "\<lbrakk>max_card_matching G Ms; Hopcroft_Karp_Loop_call_1_conds state; invar_matching state\<rbrakk>
   \<Longrightarrow> card (matching_abstract (current_matching (Hopcroft_Karp_Loop_upd1 state))) \<le> card Ms"
  by (auto intro: card_le_max_card foldl_phase_invar elim!: invar_props_elims)

lemma phase_bound_prev:
  "\<lbrakk>invar_phase_bound Ms state; floor_sqrt (card (Vs G)) \<le> phases state\<rbrakk>
   \<Longrightarrow> phases state + (card Ms - card (matching_abstract (current_matching state)))
         \<le> 2 * floor_sqrt (card (Vs G))"
  by (simp add: invar_phase_bound_def)

lemma phase_bound_step_above:
  "\<lbrakk>max_card_matching G Ms; Hopcroft_Karp_Loop_call_1_conds state; invar_matching state;
    invar_phase_bound Ms state; floor_sqrt (card (Vs G)) \<le> phases state\<rbrakk>
   \<Longrightarrow> phases (Hopcroft_Karp_Loop_upd1 state) +
         (card Ms - card (matching_abstract (current_matching (Hopcroft_Karp_Loop_upd1 state))))
         \<le> 2 * floor_sqrt (card (Vs G))"
  using phase_bound_prev[of Ms state] card_upd1[of state] phase_length_pos[of state]
    card_upd1_le_max[of Ms state]
  by (auto simp del: length_greater_0_conv)

lemma phase_bound_step:
  "\<lbrakk>max_card_matching G Ms; Hopcroft_Karp_Loop_call_1_conds state; invar_matching state;
    invar_shortest state; invar_phase_bound Ms state;
    floor_sqrt (card (Vs G)) \<le> phases (Hopcroft_Karp_Loop_upd1 state)\<rbrakk>
   \<Longrightarrow> phases (Hopcroft_Karp_Loop_upd1 state) +
         (card Ms - card (matching_abstract (current_matching (Hopcroft_Karp_Loop_upd1 state))))
         \<le> 2 * floor_sqrt (card (Vs G))"
  using phase_bound_step_at_sqrt[of Ms state] phase_bound_step_above[of Ms state]
  by (cases "phases (Hopcroft_Karp_Loop_upd1 state) = floor_sqrt (card (Vs G))") auto

lemma invar_phase_bound_holds_upd1[invar_holds_intros]:
  "\<lbrakk>max_card_matching G Ms; Hopcroft_Karp_Loop_call_1_conds state; invar_matching state;
    invar_shortest state; invar_phase_bound Ms state\<rbrakk>
   \<Longrightarrow> invar_phase_bound Ms (Hopcroft_Karp_Loop_upd1 state)"
  by (auto intro!: invar_props_intros intro: phase_bound_step)

lemma invar_phase_bound_holds_ret_1:
  "\<lbrakk>Hopcroft_Karp_Loop_ret_1_conds state; invar_phase_bound Ms state\<rbrakk>
   \<Longrightarrow> invar_phase_bound Ms (Hopcroft_Karp_Loop_ret1 state)"
  by simp

lemma invar_phase_bound_holds[invar_holds_intros]:
  assumes "max_card_matching G Ms" "Hopcroft_Karp_Loop_dom state" "invar_matching state"
    "invar_shortest state" "invar_phase_bound Ms state"
  shows "invar_phase_bound Ms (Hopcroft_Karp_Loop state)"
  using assms(1,3-)
proof(induction rule: Hopcroft_Karp_Loop_induct[OF assms(2)])
  case IH: (1 state)
  show ?case
    apply(rule Hopcroft_Karp_Loop_cases[where state = state])
    by (auto intro!: IH(2-) invar_holds_intros simp: Hopcroft_Karp_Loop_simps[OF IH(1)])
qed

subsubsection \<open>Final bound on the number of phases\<close>

lemma invar_phase_bound_run:
  "max_card_matching G Ms \<Longrightarrow> invar_phase_bound Ms Hopcroft_Karp_Loop_run"
  unfolding Hopcroft_Karp_Loop_run_def
  by (auto intro!: invar_phase_bound_holds initial_state_props invar_shortest_initial
                   invar_phase_bound_initial simp: max_card_matching_def)

theorem \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop_phases:
  "phases Hopcroft_Karp_Loop_run \<le> 2 * floor_sqrt (card (Vs G))"
  using invar_phase_bound_run[OF Hopcroft_Karp_Loop_correct_1]
  by (auto simp: invar_phase_bound_def)

lemma card_Vs_le_sides: "card (Vs G) \<le> card (L \<union> R)"
  using Hopcroft_Karp_Loop_axiom bipartite_vs_subset[of G L R]
  by (auto intro!: card_mono simp: Hopcroft_Karp_Loop_axiom_def)

corollary \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop_phases_sides:
  "phases Hopcroft_Karp_Loop_run \<le> 2 * floor_sqrt (card (L \<union> R))"
  using Hopcroft_Karp_Loop_phases mono_floor_sqrt'[OF card_Vs_le_sides]
  by linarith

end

end
