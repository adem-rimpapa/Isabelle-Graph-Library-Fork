theory Hopcroft_Karp_Top_Loop_Imperative
  imports Hopcroft_Karp.Hopcroft_Karp_Top_Loop
    Separation_Logic_Imperative_HOL_Partial.Sep_Main
begin

provenance ai

section \<open>Imperative Refinement of the Top Loop over an Abstract Bipartite Graph\<close>

text \<open>The imperative counterpart of @{locale Hopcroft_Karp_Loop}. As the functional loop,
  it is generic in the phase and in the augmentation along one path. The matching is updated in
  place, and the loop returns the number of phases.

  The paths of a phase are held in a store, from which the augmentation along the first path
  removes that path; the augmentation along all paths of a phase, i.e.\ the fold of
  @{term augment} over them, is the loop that augments along the first path until the store is
  empty.

  The data of the phase, e.g.\ the input and the buffers, are described by two assertions: the
  data between two phases (@{term work_assn}), and the data right after a phase, which hold the
  paths (@{term paths_assn}). The data with no path left are data between phases.

  As for the parts of the algorithm, a code locale fixes the imperative operations and defines
  the programs, and a proof locale relates them to the functional loop.\<close>

subsection \<open>The programs\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop_imp_code =
  fixes phase_imp :: "'mi \<Rightarrow> 'ips Heap"
    and paths_is_empty_imp :: "'ips \<Rightarrow> bool Heap"
    and augment_first_imp :: "'mi \<Rightarrow> 'ips \<Rightarrow> 'ips Heap"
begin

text \<open>The augmentation along all paths of the store.\<close>

partial_function \<^marker>\<open>provenance ai_human\<close> (heap) augment_all_imp :: "'mi \<Rightarrow> 'ips \<Rightarrow> 'ips Heap" where
  "augment_all_imp Mi Psi =
     do { e \<leftarrow> paths_is_empty_imp Psi;
          if e then return Psi
          else do { Psi' \<leftarrow> augment_first_imp Mi Psi;
                    augment_all_imp Mi Psi' } }"

text \<open>The loop, with the number @{term c} of the phases so far.\<close>

partial_function \<^marker>\<open>provenance ai_human\<close> (heap) hk_loop_imp :: "'mi \<Rightarrow> nat \<Rightarrow> nat Heap" where
  "hk_loop_imp Mi c =
     do { Psi \<leftarrow> phase_imp Mi;
          e \<leftarrow> paths_is_empty_imp Psi;
          if e then return c
          else do { augment_all_imp Mi Psi;
                    hk_loop_imp Mi (Suc c) } }"

definition \<^marker>\<open>provenance ai_human\<close> "hk_run_imp Mi = hk_loop_imp Mi 0"

end

subsection \<open>Correctness\<close>

text \<open>The phase is specified as the functional phase, for every matching that satisfies the
  invariant, and the augmentation along the first path as the functional augmentation, for every
  augmenting path.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Loop_imp =
  Hopcroft_Karp_Loop_thms + Hopcroft_Karp_Loop_imp_code +
  fixes matching_assn and work_assn and paths_assn
  assumes phase_imp_rule:
      "\<And>M Mi. matching_invar M \<Longrightarrow>
         <work_assn * matching_assn M Mi> phase_imp Mi
         <\<lambda>Psi. paths_assn (phase M) Psi * matching_assn M Mi>"
    and paths_is_empty_rule:
      "\<And>ps Psi. <paths_assn ps Psi> paths_is_empty_imp Psi
                <\<lambda>r. paths_assn ps Psi * \<up>(r \<longleftrightarrow> ps = [])>"
    and augment_first_rule:
      "\<And>M Mi p ps Psi. \<lbrakk>matching_invar M; graph_augmenting_path G (matching_abstract M) p\<rbrakk> \<Longrightarrow>
         <matching_assn M Mi * paths_assn (p # ps) Psi> augment_first_imp Mi Psi
         <\<lambda>Psi'. matching_assn (augment M p) Mi * paths_assn ps Psi'>"
    and paths_empty_work: "\<And>Psi. paths_assn [] Psi \<Longrightarrow>\<^sub>A work_assn"
begin

subsubsection \<open>The augmentation along all paths of a phase\<close>

lemma \<^marker>\<open>provenance ai_human\<close> augment_all_imp_rule:
  assumes "matching_invar M" "\<forall>p\<in>set ps. graph_augmenting_path G (matching_abstract M) p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
  shows "<matching_assn M Mi * paths_assn ps Psi> augment_all_imp Mi Psi
         <\<lambda>Psi'. matching_assn (foldl augment M ps) Mi * paths_assn [] Psi'>"
  using assms
proof(induction ps arbitrary: M Psi)
  case Nil
  thus ?case
    by (subst augment_all_imp.simps) (sep_auto heap: paths_is_empty_rule)
next
  case (Cons p ps)
  have gm: "graph_matching G (matching_abstract M)"
    using Cons.prems(1)
    by (rule matching(1))
  hence mf: "matching (matching_abstract M)" "finite (matching_abstract M)"
    by (auto intro: graph_matching_finite)
  have p: "graph_augmenting_path G (matching_abstract M) p"
    using Cons.prems(2)
    by simp
  have aug: "\<forall>q\<in>set ps. graph_augmenting_path G (matching_abstract (augment M p)) q"
    using Cons.prems mf p augmenting_path_disjoint_preserved[of "matching_abstract M" G p]
    by (auto simp: augment(2))
  have inv: "matching_invar (augment M p)"
    using Cons.prems(1) p
    by (rule augment(1))
  have sorted: "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) ps"
    using Cons.prems(3)
    by simp
  note IH = Cons.IH[OF inv aug sorted]
  show ?case
    using Cons.prems(1) p
    by (subst augment_all_imp.simps)
       (sep_auto heap: paths_is_empty_rule augment_first_rule IH)
qed

subsubsection \<open>The loop\<close>

lemma \<^marker>\<open>provenance ai_human\<close> hk_loop_imp_rule:
  assumes "Hopcroft_Karp_Loop_dom s" "invar_matching s"
  shows "<work_assn * matching_assn (current_matching s) Mi> hk_loop_imp Mi (phases s)
         <\<lambda>c. work_assn * matching_assn (current_matching (Hopcroft_Karp_Loop s)) Mi *
              \<up>(c = phases (Hopcroft_Karp_Loop s))>"
  using assms(2)
proof(induction rule: Hopcroft_Karp_Loop_induct[OF assms(1)])
  case IH: (1 s)
  have M: "matching_invar (current_matching s)"
    using IH(3)
    by (auto elim: invar_props_elims)
  show ?case
  proof(cases "phase (current_matching s) = []")
    case True
    hence ret: "Hopcroft_Karp_Loop s = s"
      by (intro Hopcroft_Karp_Loop_simps(2)[OF IH(1)])
         (simp add: Hopcroft_Karp_Loop_ret_1_conds_def)
    show ?thesis
      using M True
      unfolding ret
      apply (subst hk_loop_imp.simps)
      apply (sep_auto heap: phase_imp_rule[OF M, unfolded True] paths_is_empty_rule)
       apply (erule entailsD[rotated])
       apply (rule ent_star_mono[OF ent_star_mono[OF paths_empty_work ent_refl] ent_refl])
      apply simp
      done
  next
    case False
    hence call: "Hopcroft_Karp_Loop_call_1_conds s"
      by (simp add: Hopcroft_Karp_Loop_call_1_conds_def)
    have upd: "current_matching (Hopcroft_Karp_Loop_upd1 s) =
                 foldl augment (current_matching s) (phase (current_matching s))"
      "phases (Hopcroft_Karp_Loop_upd1 s) = Suc (phases s)"
      by (simp_all add: Hopcroft_Karp_Loop_upd1_def Let_def)
    have rec: "Hopcroft_Karp_Loop s =
                 Hopcroft_Karp_Loop (Hopcroft_Karp_Loop_upd1 s)"
      using call
      by (simp add: Hopcroft_Karp_Loop_simps[OF IH(1)])
    note IH' = IH(2)[OF call invar_matching_holds_upd1[OF call IH(3)], unfolded upd, folded rec]
    have aug: "\<forall>p\<in>set (phase (current_matching s)).
                 graph_augmenting_path G (matching_abstract (current_matching s)) p"
      "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) (phase (current_matching s))"
      using M phase(1,2)
      by auto
    have IH'': "<paths_assn [] Psi' *
                 matching_assn (foldl augment (current_matching s) (phase (current_matching s))) Mi>
                hk_loop_imp Mi (Suc (phases s))
                <\<lambda>c. work_assn *
                     matching_assn (current_matching (Hopcroft_Karp_Loop s)) Mi *
                     \<up>(c = phases (Hopcroft_Karp_Loop s))>" for Psi'
      by (rule ht_cons_pre[OF ent_star_mono[OF paths_empty_work ent_refl] IH'])
    show ?thesis
      using M False
      by (subst hk_loop_imp.simps)
         (sep_auto heap: phase_imp_rule paths_is_empty_rule augment_all_imp_rule[OF M aug] IH'')
  qed
qed

subsubsection \<open>Final correctness\<close>

theorem \<^marker>\<open>provenance ai_human\<close> hk_run_imp_rule:
  "<work_assn * matching_assn empty_matching Mi> hk_run_imp Mi
   <\<lambda>c. work_assn * matching_assn (current_matching Hopcroft_Karp_Loop_run) Mi *
        \<up>(c = phases Hopcroft_Karp_Loop_run)>"
  using hk_loop_imp_rule[OF initial_state_props(2,1), of Mi]
  by (simp add: hk_run_imp_def initial_state_def Hopcroft_Karp_Loop_run_def)

text \<open>The imperative loop computes a maximum cardinality matching.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> hk_run_imp_correct:
  "<work_assn * matching_assn empty_matching Mi> hk_run_imp Mi
   <\<lambda>c. \<exists>\<^sub>AM. work_assn * matching_assn M Mi *
              \<up>(matching_invar M \<and> max_card_matching G (matching_abstract M))>"
  using Hopcroft_Karp_Loop_correct_1 Hopcroft_Karp_Loop_correct_2
  by (sep_auto heap: hk_run_imp_rule)

end

end
