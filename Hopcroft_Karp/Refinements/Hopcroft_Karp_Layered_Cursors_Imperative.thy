theory Hopcroft_Karp_Layered_Cursors_Imperative
  imports Hopcroft_Karp.Hopcroft_Karp_Layered_Cursors Hopcroft_Karp_BFS_Imperative
    Data_Structures.Iterable_Set_Specs_Imp Data_Structures.Fixed_Univ_Set_Specs_Imp
begin

provenance ai

section \<open>Imperative Refinement of the Iterators over the Layered Graph\<close>

text \<open>The iterators of @{locale Layered_Cursors}, refined to Imperative HOL. The base cursors
  are an imperative cursor collection (@{locale indexed_set_cursor_imp}), e.g.\ a cursor array
  into a CSR, and the set of right vertices whose mate has been iterated is an imperative
  fixed-universe set that can be cleared in place.

  The iterators read the matching, the distances and the left vertices. These belong to the
  phase, which also reads them itself; the iterators are therefore specified relative to these
  data, which they leave unchanged. The handle of the iterators is the tuple of the handles of the
  matching, the distances, the left vertices, the base cursors and the done set; the assertion of
  the iterators only covers the latter two.

  The iterators are built once per phase: the base cursors are reset to their initial state in
  place, the cursors of the left vertices are normalised by a fold of @{term skip} over the left
  vertices, and the done set is cleared. Nothing is allocated.

  The admissibility of an edge is decided on the stored distances: with the sentinel
  @{term dinf} for \<open>\<infinity>\<close>, the edge from @{term v} to @{term r} is admissible if the distance
  \<open>x\<close> of @{term v} is not the sentinel and the distance \<open>y\<close> of @{term r} is \<open>x + 1\<close>.
  This needs no test of \<open>y\<close> against the sentinel, because \<open>x + 1\<close> is never the sentinel
  for a stored finite distance \<open>x\<close>: the phase only stores distances smaller than the number of
  vertices, and the sentinel is larger (assumption @{text dist_bound} below). Skipping
  inadmissible neighbours reads the distance of @{term v} once.\<close>

subsection \<open>Admissibility on stored distances\<close>

definition \<^marker>\<open>provenance ai_human\<close> adm_code :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "adm_code dinf x y = (x \<noteq> dinf \<and> y = Suc x)"

lemma adm_code_iff:
  "Suc x \<noteq> dinf \<Longrightarrow>
     adm_code dinf x y \<longleftrightarrow> dist_dec dinf x \<noteq> \<infinity> \<and> dist_dec dinf y = dist_dec dinf x + 1"
  by (cases "x = dinf"; cases "y = dinf")
     (auto simp: adm_code_def dist_dec_def one_enat_def simp del: eSuc_enat[symmetric])

subsection \<open>The programs\<close>

locale \<^marker>\<open>provenance ai_human\<close> Layered_Cursors_imp_code =
  fixes nil :: "'v::heap" and dinf :: nat
    and mate_get_imp :: "'mi \<Rightarrow> 'v \<Rightarrow> 'v Heap"
    and dist_get_imp :: "'di \<Rightarrow> 'v \<Rightarrow> nat Heap"
    and vset_isin_imp :: "'li \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and base_has_imp :: "'bi \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and base_current_imp :: "'bi \<Rightarrow> 'v \<Rightarrow> 'v Heap"
    and base_move_imp :: "'bi \<Rightarrow> 'v \<Rightarrow> unit Heap"
    and base_reset_imp :: "'bi \<Rightarrow> unit Heap"
    and done_isin_imp :: "'doi \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and done_insert_imp :: "'v \<Rightarrow> 'doi \<Rightarrow> unit Heap"
    and done_clear_imp :: "'doi \<Rightarrow> unit Heap"
    and left_it_init :: "'li \<Rightarrow> 'lit Heap"
    and left_it_has_next :: "'lit \<Rightarrow> bool Heap"
    and left_it_next :: "'lit \<Rightarrow> ('v \<times> 'lit) Heap"
begin

text \<open>Skipping the inadmissible neighbours of @{term v}, whose stored distance is @{term x}.\<close>

partial_function \<^marker>\<open>provenance ai_human\<close> (heap) skip_loop_imp :: "'di \<Rightarrow> 'bi \<Rightarrow> 'v \<Rightarrow> nat \<Rightarrow> unit Heap" where
  "skip_loop_imp Di Bi v x = do {
     b \<leftarrow> base_has_imp Bi v;
     if b then do {
       r \<leftarrow> base_current_imp Bi v;
       y \<leftarrow> dist_get_imp Di r;
       if adm_code dinf x y then return ()
       else do { base_move_imp Bi v; skip_loop_imp Di Bi v x } }
     else return () }"

definition \<^marker>\<open>provenance ai_human\<close> "skip_imp Di Bi v = do { x \<leftarrow> dist_get_imp Di v; skip_loop_imp Di Bi v x }"

text \<open>The operations of the iterators. A right vertex iterates its mate if the edge to it is
  admissible and the vertex is not done yet.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "lc_has_imp = (\<lambda>(Mi, Di, Li, Bi, Doi) v. do {
   l \<leftarrow> vset_isin_imp Li v;
   if l then base_has_imp Bi v
   else do {
     m \<leftarrow> mate_get_imp Mi v;
     if m = nil then return False
     else do {
       x \<leftarrow> dist_get_imp Di v;
       y \<leftarrow> dist_get_imp Di m;
       if adm_code dinf x y then do { d \<leftarrow> done_isin_imp Doi v; return (\<not> d) }
       else return False } } })"

definition \<^marker>\<open>provenance ai_human\<close> "lc_current_imp = (\<lambda>(Mi, Di, Li, Bi, Doi) v. do {
   l \<leftarrow> vset_isin_imp Li v;
   if l then base_current_imp Bi v else mate_get_imp Mi v })"

definition \<^marker>\<open>provenance ai_human\<close> "lc_move_imp = (\<lambda>(Mi, Di, Li, Bi, Doi) v. do {
   l \<leftarrow> vset_isin_imp Li v;
   if l then do {
     b \<leftarrow> base_has_imp Bi v;
     if b then do { base_move_imp Bi v; skip_imp Di Bi v } else return () }
   else done_insert_imp v Doi })"

text \<open>The target test of the depth-first search, on the same handles: a free vertex that is not
  at distance \<open>0\<close>, i.e.\ not a root.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "lc_target_imp = (\<lambda>(Mi, Di, Li, Bi, Doi) v. do {
   m \<leftarrow> mate_get_imp Mi v;
   if m = nil then do { x \<leftarrow> dist_get_imp Di v; return (x \<noteq> 0) } else return False })"

text \<open>Building the iterators for a phase.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "lc_init_imp = (\<lambda>(Mi, Di, Li, Bi, Doi). do {
   base_reset_imp Bi;
   it_fold_imp left_it_init left_it_has_next left_it_next Li (\<lambda>v _. skip_imp Di Bi v) ();
   done_clear_imp Doi })"

end

subsection \<open>The proof locale\<close>

text \<open>The iterators of @{locale Layered_Cursors} for the left vertices @{term left_vertices}, a
  set of the type of @{locale fixed_univ_set} that is also iterated in the order @{term lst}, and
  the specifications of the imperative operations.

  The phase builds the iterators for a fixed matching @{term M} and fixed distances @{term dm};
  the iterators read them through the handles of the context. The operations are specified for
  the vertices @{term V} (the vertices of the graph, in the phase): they are in the universes, the
  mate of a matched vertex is again in @{term V}, and so are the neighbours of a left vertex.
  The initial base cursors @{term base_init} are restored in place by @{term base_reset_imp}.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Layered_Cursors_imp =
  Layered_Cursors base_invar base_abstract base_current base_has base_iterated base_remaining
    base_move K done_invar done_abstract done_empty done_insert done_delete done_isin mate_get nil
    dist_lookup "vset_isin left_vertices" +
  base_imp: indexed_set_cursor_imp where idx_invar = base_invar and idx_abstract = base_abstract
    and K = K and idx_current = base_current and idx_has = base_has
    and idx_iterated = base_iterated and idx_remaining = base_remaining and idx_move = base_move
    and idx_assn = base_assn and idx_current_imp = base_current_imp
    and idx_has_imp = base_has_imp and idx_move_imp = base_move_imp +
  done_imp: fixed_univ_set_clear_imp where U = K and fixed_univ_set_invar = done_invar
    and fixed_univ_set_abstract = done_abstract and fixed_univ_set_empty = done_empty
    and fixed_univ_set_insert = done_insert and fixed_univ_set_delete = done_delete
    and fixed_univ_set_isin = done_isin and fixed_univ_set_assn = done_assn
    and fixed_univ_set_insert_imp = done_insert_imp and fixed_univ_set_delete_imp = done_delete_imp
    and fixed_univ_set_isin_imp = done_isin_imp and fixed_univ_set_clear_imp = done_clear_imp +
  dist: fixed_univ_map_basic_imp where K = dist_K and fixed_univ_map_invar = dist_invar
    and fixed_univ_map_lookup = dist_lookup and fixed_univ_map_val = "dist_dec dinf"
    and fixed_univ_map_assn = dist_assn and fixed_univ_map_lookup_imp = dist_get_imp +
  vset_imp: fixed_univ_set_basic_imp where U = vset_U and fixed_univ_set_invar = vset_invar
    and fixed_univ_set_abstract = vset_to_set and fixed_univ_set_empty = vset_empty
    and fixed_univ_set_insert = vset_insert and fixed_univ_set_delete = vset_delete
    and fixed_univ_set_isin = vset_isin and fixed_univ_set_assn = vset_assn
    and fixed_univ_set_insert_imp = vset_insert_imp and fixed_univ_set_delete_imp = vset_delete_imp
    and fixed_univ_set_isin_imp = vset_isin_imp +
  left: fixed_univ_set_iterate_imp where U = vset_U and set_invar = vset_invar
    and set_abstract = vset_to_set and set_assn = vset_assn and lst = lst and is_it = left_is_it
    and it_init = left_it_init and it_has_next = left_it_has_next and it_next = left_it_next +
  code: Layered_Cursors_imp_code nil dinf mate_get_imp dist_get_imp vset_isin_imp base_has_imp
    base_current_imp base_move_imp base_reset_imp done_isin_imp done_insert_imp done_clear_imp
    left_it_init left_it_has_next left_it_next
  for base_invar :: "'cur \<Rightarrow> bool" and base_abstract base_current base_has base_iterated
    and base_remaining base_move
    and K :: "'v::heap set"
    and done_invar :: "'dset \<Rightarrow> bool" and done_abstract done_empty done_insert done_delete done_isin
    and mate_get :: "'mate \<Rightarrow> 'v \<Rightarrow> 'v" and nil and dist_lookup :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat"
    and vset_isin :: "'vset \<Rightarrow> 'v \<Rightarrow> bool" and left_vertices :: 'vset
    and base_assn base_current_imp base_has_imp base_move_imp
    and done_assn done_insert_imp done_delete_imp done_isin_imp done_clear_imp
    and dist_K dist_invar dinf dist_assn dist_get_imp
    and vset_U vset_invar vset_to_set vset_empty vset_insert vset_delete vset_assn
    and vset_insert_imp vset_delete_imp vset_isin_imp
    and lst left_is_it left_it_init left_it_has_next left_it_next mate_get_imp base_reset_imp +
  fixes V :: "'v set" and M :: 'mate and dm :: 'dmap and base_init :: 'cur
    and mate_assn
  assumes mate_get_rule:
      "v \<in> V \<Longrightarrow> <mate_assn M Mi> mate_get_imp Mi v <\<lambda>r. mate_assn M Mi * \<up>(r = mate_get M v)>"
    and base_reset_rule:
      "base_invar C \<Longrightarrow> <base_assn C Bi> base_reset_imp Bi <\<lambda>_. base_assn base_init Bi>"
    and base_init: "base_invar base_init" "\<And>v. v \<in> K \<Longrightarrow> finite (base_abstract base_init v)"
    and dist_invar_dm: "dist_invar dm"
    and vertices: "V \<subseteq> K" "V \<subseteq> dist_K" "V \<subseteq> vset_U"
    and mate_closed: "\<And>v. \<lbrakk>v \<in> V; mate_get M v \<noteq> nil\<rbrakk> \<Longrightarrow> mate_get M v \<in> V"
    and nbs_closed: "\<And>v. \<lbrakk>v \<in> V; vset_isin left_vertices v\<rbrakk> \<Longrightarrow> base_abstract base_init v \<subseteq> V"
    and left_vertices: "vset_invar left_vertices" "vset_to_set left_vertices \<subseteq> V"
      "finite (vset_to_set left_vertices)"
    and dist_bound: "\<And>v k. \<lbrakk>v \<in> V; dist_lookup dm v = enat k\<rbrakk> \<Longrightarrow> Suc k \<noteq> dinf"
begin

subsection \<open>Assertions\<close>

text \<open>The context, which the phase owns, and the iterators: the base cursors and the done set.
  The iterators of the phase are those for @{term M} and @{term dm} whose base cursors iterate the
  neighbourhoods of @{term base_init} (@{term lc_for}).\<close>

definition "ctx_assn Mi Di Li = mate_assn M Mi * dist_assn dm Di * vset_assn left_vertices Li"

definition "lc_assn C Ci = (case Ci of (Mi, Di, Li, Bi, Doi) \<Rightarrow>
   base_assn (lc_base C) Bi * done_assn (lc_done C) Doi)"

definition "lc_for C =
  (lc_mate C = M \<and> lc_dists C = dm \<and> base_abstract (lc_base C) = base_abstract base_init)"

subsection \<open>Reading the context\<close>

lemma dist_get_rule:
  "v \<in> V \<Longrightarrow> <dist_assn dm Di> dist_get_imp Di v
   <\<lambda>x. dist_assn dm Di * \<up>(dist_dec dinf x = dist_lookup dm v)>"
  using dist.fixed_univ_map_lookup_rule[OF dist_invar_dm] vertices(2)
  by blast

lemma left_isin_rule:
  "v \<in> V \<Longrightarrow> <vset_assn left_vertices Li> vset_isin_imp Li v
   <\<lambda>r. vset_assn left_vertices Li * \<up>(r = vset_isin left_vertices v)>"
  using vset_imp.fixed_univ_set_isin_rule[OF left_vertices(1)] vertices(3)
  by blast

text \<open>The admissibility test on the stored distances of a vertex @{term v} of @{term V}. The
  sentinel is never the successor of a stored finite distance (@{text dist_bound}).\<close>

lemma Suc_stored_dist:
  assumes "v \<in> V" "dist_dec dinf x = dist_lookup dm v"
  shows "Suc x \<noteq> dinf"
proof(cases "x = dinf")
  case False
  thus ?thesis
    using assms dist_bound[of v x]
    by (simp add: dist_dec_def)
qed simp

lemma adm_code_adm:
  "\<lbrakk>v \<in> V; dist_dec dinf x = dist_lookup dm v; dist_dec dinf y = dist_lookup dm r\<rbrakk> \<Longrightarrow>
     adm_code dinf x y \<longleftrightarrow> adm dm v r"
  by (simp add: adm_code_iff[OF Suc_stored_dist] adm_def)

subsection \<open>Skipping\<close>

lemma \<^marker>\<open>provenance ai_human\<close> skip_loop_imp_rule:
  assumes "base_invar C" "v \<in> K" "finite (base_remaining C v)" "base_remaining C v \<subseteq> V"
    "dist_dec dinf x = dist_lookup dm v" "v \<in> V"
  shows "<dist_assn dm Di * base_assn C Bi> code.skip_loop_imp Di Bi v x
         <\<lambda>_. dist_assn dm Di * base_assn (skip dm v C) Bi>"
  using assms
proof(induction "card (base_remaining C v)" arbitrary: C rule: less_induct)
  case less
  show ?case
  proof(cases "base_has C v")
    case has: True
    note one = move_props[OF less.prems(1,2) has]
    have r: "base_current C v \<in> V" "base_remaining C v \<noteq> {}"
      using one(2) less.prems(4)
      by blast+
    show ?thesis
    proof(cases "adm dm v (base_current C v)")
      case True
      hence "skip dm v C = C"
        using has
        by (subst skip.simps) simp
      thus ?thesis
        using has True r less.prems(1,2,5)
        by (subst code.skip_loop_imp.simps)
           (sep_auto heap: dist_get_rule simp: adm_code_adm[OF less.prems(6,5)])
    next
      case False
      hence s: "skip dm v C = skip dm v (base_move C v)"
        using has
        by (subst skip.simps) simp
      have "card (base_remaining (base_move C v) v) < card (base_remaining C v)"
        unfolding one(4)
        using less.prems(3) one(2)
        by (rule card_Diff1_less)
      note IH = less.hyps[OF this one(1) less.prems(2) _ _ less.prems(5,6)]
      have "finite (base_remaining (base_move C v) v)" "base_remaining (base_move C v) v \<subseteq> V"
        using less.prems(3,4) one(4)
        by auto
      note IH' = IH[OF this, unfolded s[symmetric]]
      note rules = base_imp.idx_has_rule[OF less.prems(1,2)]
        base_imp.idx_current_rule[OF less.prems(1,2) r(2)]
        base_imp.idx_move_rule[OF less.prems(1,2) r(2)] dist_get_rule[OF r(1)]
      show ?thesis
        apply(subst code.skip_loop_imp.simps)
        apply(sep_auto heap: rules simp: has False adm_code_adm[OF less.prems(6,5)])
        by (sep_auto heap: IH' simp: has)
    qed
  next
    case False
    hence "skip dm v C = C"
      by (subst skip.simps) simp
    thus ?thesis
      using False less.prems(1,2)
      by (subst code.skip_loop_imp.simps) sep_auto
  qed
qed

lemma \<^marker>\<open>provenance ai_human\<close> skip_imp_rule:
  assumes "base_invar C" "v \<in> V" "finite (base_remaining C v)" "base_remaining C v \<subseteq> V"
  shows "<dist_assn dm Di * base_assn C Bi> code.skip_imp Di Bi v
         <\<lambda>_. dist_assn dm Di * base_assn (skip dm v C) Bi>"
  unfolding code.skip_imp_def
  using assms vertices(1)
  by (sep_auto heap: dist_get_rule skip_loop_imp_rule)

subsection \<open>The operations\<close>

lemma \<^marker>\<open>provenance ai_human\<close> lc_has_imp_rule:
  assumes "lc_invar C" "lc_for C" "v \<in> V"
  shows "<ctx_assn Mi Di Li * lc_assn C (Mi, Di, Li, Bi, Doi)> code.lc_has_imp (Mi, Di, Li, Bi, Doi) v
         <\<lambda>r. ctx_assn Mi Di Li * lc_assn C (Mi, Di, Li, Bi, Doi) * \<up>(r = lc_has C v)>"
proof-
  note inv = lc_invarD[OF assms(1)]
  have vK: "v \<in> K"
    using assms(3) vertices(1)
    by blast
  have C: "lc_mate C = M" "lc_dists C = dm"
    using assms(2)
    by (simp_all add: lc_for_def)
  show ?thesis
  proof(cases "vset_isin left_vertices v")
    case True
    thus ?thesis
      unfolding code.lc_has_imp_def ctx_assn_def lc_assn_def
      by (sep_auto heap: left_isin_rule[OF assms(3)] base_imp.idx_has_rule[OF inv(1) vK]
                   simp: lc_has_def)
  next
    case left: False
    show ?thesis
    proof(cases "mate_get M v = nil")
      case True
      thus ?thesis
        unfolding code.lc_has_imp_def ctx_assn_def lc_assn_def
        using left
        by (sep_auto heap: left_isin_rule[OF assms(3)] mate_get_rule[OF assms(3)]
                     simp: lc_has_def right_adm_def C)
    next
      case False
      note m = mate_closed[OF assms(3) False]
      show ?thesis
        unfolding code.lc_has_imp_def ctx_assn_def lc_assn_def
        using left False
        by (sep_auto heap: left_isin_rule[OF assms(3)] mate_get_rule[OF assms(3)]
                           dist_get_rule[OF assms(3)] dist_get_rule[OF m]
                           done_imp.fixed_univ_set_isin_rule[OF inv(2) vK]
                     simp: lc_has_def right_adm_def C adm_code_adm[OF assms(3)])
    qed
  qed
qed

lemma \<^marker>\<open>provenance ai_human\<close> lc_current_imp_rule:
  assumes "lc_invar C" "lc_for C" "v \<in> V" "lc_remaining C v \<noteq> {}"
  shows "<ctx_assn Mi Di Li * lc_assn C (Mi, Di, Li, Bi, Doi)> code.lc_current_imp (Mi, Di, Li, Bi, Doi) v
         <\<lambda>r. ctx_assn Mi Di Li * lc_assn C (Mi, Di, Li, Bi, Doi) * \<up>(r = lc_current C v)>"
proof-
  note inv = lc_invarD[OF assms(1)]
  have vK: "v \<in> K"
    using assms(3) vertices(1)
    by blast
  have C: "lc_mate C = M"
    using assms(2)
    by (simp add: lc_for_def)
  show ?thesis
  proof(cases "vset_isin left_vertices v")
    case True
    have rem: "base_remaining (lc_base C) v \<noteq> {}"
      using assms(4) True
      by (auto simp: lc_remaining_def)
    show ?thesis
      unfolding code.lc_current_imp_def ctx_assn_def lc_assn_def
      by (sep_auto heap: left_isin_rule[OF assms(3)] base_imp.idx_current_rule[OF inv(1) vK rem]
                   simp: lc_current_def True)
  next
    case False
    thus ?thesis
      unfolding code.lc_current_imp_def ctx_assn_def lc_assn_def
      by (sep_auto heap: left_isin_rule[OF assms(3)] mate_get_rule[OF assms(3)]
                   simp: lc_current_def C)
  qed
qed

lemma \<^marker>\<open>provenance ai_human\<close> lc_move_imp_rule:
  assumes "lc_invar C" "lc_for C" "v \<in> V" "lc_remaining C v \<noteq> {}"
  shows "<ctx_assn Mi Di Li * lc_assn C (Mi, Di, Li, Bi, Doi)> code.lc_move_imp (Mi, Di, Li, Bi, Doi) v
         <\<lambda>_. ctx_assn Mi Di Li * lc_assn (lc_move C v) (Mi, Di, Li, Bi, Doi)>"
proof-
  note inv = lc_invarD[OF assms(1)]
  have vK: "v \<in> K"
    using assms(3) vertices(1)
    by blast
  have C: "lc_dists C = dm" "base_abstract (lc_base C) = base_abstract base_init"
    using assms(2)
    by (simp_all add: lc_for_def)
  show ?thesis
  proof(cases "vset_isin left_vertices v")
    case left: True
    hence rem: "base_remaining (lc_base C) v \<noteq> {}"
      using assms(4)
      by (auto simp: lc_remaining_def)
    hence has: "base_has (lc_base C) v"
      using base.idx_has[OF inv(1) vK]
      by simp
    note one = move_props[OF inv(1) vK has]
    have sub: "base_remaining (base_move (lc_base C) v) v \<subseteq> base_abstract base_init v"
      using remaining_sub_abstract[OF one(1) vK] one(3) C(2)
      by simp
    hence fin: "finite (base_remaining (base_move (lc_base C) v) v)"
      using base_init(2)[OF vK] finite_subset
      by blast
    have "base_remaining (base_move (lc_base C) v) v \<subseteq> V"
      using sub nbs_closed[OF assms(3) left]
      by blast
    note sk = skip_imp_rule[OF one(1) assms(3) fin this]
    show ?thesis
      unfolding code.lc_move_imp_def ctx_assn_def lc_assn_def
      using left has
      by (sep_auto heap: left_isin_rule[OF assms(3)] base_imp.idx_has_rule[OF inv(1) vK]
                         base_imp.idx_move_rule[OF inv(1) vK rem] sk
                   simp: lc_move_def C(1))
  next
    case False
    thus ?thesis
      unfolding code.lc_move_imp_def ctx_assn_def lc_assn_def
      by (sep_auto heap: left_isin_rule[OF assms(3)] done_imp.fixed_univ_set_insert_rule[OF inv(2) vK]
                   simp: lc_move_def)
  qed
qed

text \<open>A move keeps the iterators those of the phase.\<close>

lemma lc_for_move:
  assumes "lc_invar C" "lc_for C" "v \<in> V" "lc_remaining C v \<noteq> {}"
  shows "lc_for (lc_move C v)"
proof(cases "vset_isin left_vertices v \<and> base_has (lc_base C) v")
  case True
  have "v \<in> K"
    using assms(3) vertices(1)
    by blast
  hence "\<And>j. base_abstract (skip (lc_dists C) v (base_move (lc_base C) v)) j =
              base_abstract (lc_base C) j"
    using move_left(2)[OF assms(1) _ conjunct1[OF True] conjunct2[OF True]]
    by blast
  thus ?thesis
    using True assms(2)
    by (auto simp: lc_move_def lc_for_def)
qed (use assms(2) in \<open>auto simp: lc_move_def lc_for_def\<close>)

subsection \<open>The target test\<close>

lemma dist_dec_zero: "dinf \<noteq> 0 \<Longrightarrow> dist_dec dinf x = 0 \<longleftrightarrow> x = 0"
  by (simp add: dist_dec_def zero_enat_def)

lemma \<^marker>\<open>provenance ai_human\<close> lc_target_imp_rule:
  assumes "v \<in> V" "dinf \<noteq> 0"
  shows "<ctx_assn Mi Di Li> code.lc_target_imp (Mi, Di, Li, Bi, Doi) v
         <\<lambda>r. ctx_assn Mi Di Li * \<up>(r \<longleftrightarrow> mate_get M v = nil \<and> dist_lookup dm v \<noteq> 0)>"
proof(cases "mate_get M v = nil")
  case True
  thus ?thesis
    unfolding code.lc_target_imp_def ctx_assn_def
    by (sep_auto heap: mate_get_rule[OF assms(1)] dist_get_rule[OF assms(1)]
                 simp: dist_dec_zero[OF assms(2), symmetric])
next
  case False
  thus ?thesis
    unfolding code.lc_target_imp_def ctx_assn_def
    by (sep_auto heap: mate_get_rule[OF assms(1)])
qed

subsection \<open>Building the iterators\<close>

text \<open>The base cursors normalised by the fold of @{term skip} over the left vertices, in the
  order of the imperative iteration.\<close>

definition "lc_base_init = foldl (\<lambda>C v. skip dm v C) base_init (lst (vset_to_set left_vertices))"

lemma lefts:
  "set (lst (vset_to_set left_vertices)) = vset_to_set left_vertices"
  "distinct (lst (vset_to_set left_vertices))"
  using left.lst_set left.lst_distinct left_vertices(3)
  by auto

lemma is_left_iff: "vset_isin left_vertices v \<longleftrightarrow> v \<in> vset_to_set left_vertices"
  by (rule vset_imp.fixed_univ_set_isin[OF left_vertices(1)])

text \<open>Skipping at a left vertex keeps the base cursors those of @{term base_init}.\<close>

definition "skip_inv C = (base_invar C \<and> base_abstract C = base_abstract base_init)"

lemma skip_imp_inv_rule:
  assumes "v \<in> V" "vset_isin left_vertices v"
  shows "<dist_assn dm Di * base_assn C Bi * \<up>(skip_inv C)> code.skip_imp Di Bi v
         <\<lambda>_. dist_assn dm Di * base_assn (skip dm v C) Bi * \<up>(skip_inv (skip dm v C))>"
proof(cases "skip_inv C")
  case True
  have vK: "v \<in> K"
    using assms(1) vertices(1)
    by blast
  have sub: "base_remaining C v \<subseteq> base_abstract base_init v"
    using remaining_sub_abstract[OF _ vK, of C] True
    by (simp add: skip_inv_def)
  hence fin: "finite (base_remaining C v)"
    using base_init(2)[OF vK] finite_subset
    by blast
  have subV: "base_remaining C v \<subseteq> V"
    using sub nbs_closed[OF assms]
    by blast
  have "skip_ok dm v C (skip dm v C)"
    using True vK fin
    by (intro skip_ok) (simp_all add: skip_inv_def)
  hence "skip_inv (skip dm v C)"
    using True
    by (auto simp: skip_ok_def skip_inv_def fun_eq_iff)
  thus ?thesis
    using True
    by (sep_auto heap: skip_imp_rule[OF _ assms(1) fin subV] simp: skip_inv_def)
qed sep_auto

lemma \<^marker>\<open>provenance ai_human\<close> lc_init_imp_rule:
  assumes "base_invar B" "done_invar D"
  shows "<ctx_assn Mi Di Li * base_assn B Bi * done_assn D Doi> code.lc_init_imp (Mi, Di, Li, Bi, Doi)
         <\<lambda>_. ctx_assn Mi Di Li * lc_assn (lc_init lc_base_init M dm) (Mi, Di, Li, Bi, Doi)>"
proof-
  define A where "A = (\<lambda>C (u::unit). dist_assn dm Di * base_assn C Bi * \<up>(skip_inv C))"
  define g where "g = (\<lambda>C v. skip dm v C)"
  have step: "<A (foldl g base_init ws) c> (\<lambda>v _. code.skip_imp Di Bi v) v c
              <A (foldl g base_init (ws @ [v]))>"
    if "lst (vset_to_set left_vertices) = ws @ v # vs" for ws v vs c
  proof-
    have "v \<in> set (lst (vset_to_set left_vertices))"
      using that
      by simp
    hence "v \<in> vset_to_set left_vertices"
      using lefts(1)
      by simp
    hence "v \<in> V" "vset_isin left_vertices v"
      using left_vertices(2) is_left_iff
      by auto
    thus ?thesis
      using skip_imp_inv_rule[where v = v and C = "foldl g base_init ws" and Di = Di and Bi = Bi]
      by (simp add: A_def g_def)
  qed
  have fold: "<vset_assn left_vertices Li * (dist_assn dm Di * base_assn base_init Bi)>
                it_fold_imp left_it_init left_it_has_next left_it_next Li
                  (\<lambda>v _. code.skip_imp Di Bi v) ()
              <\<lambda>_. vset_assn left_vertices Li * (dist_assn dm Di * base_assn lc_base_init Bi)>"
    using left.it_fold_imp_rule[where S = left_vertices and A = A and g = g and b = base_init
            and f = "\<lambda>v _. code.skip_imp Di Bi v" and Si = Li and c = "()", OF left_vertices(1) step]
          base_init(1)
    by (sep_auto simp: A_def g_def skip_inv_def lc_base_init_def
                 intro: ht_cons_post[rotated])
  show ?thesis
    unfolding code.lc_init_imp_def ctx_assn_def lc_assn_def
    by (sep_auto heap: base_reset_rule[OF assms(1)] fold done_imp.fixed_univ_set_clear_rule[OF assms(2)]
                 simp: lc_init_def)
qed

text \<open>The iterators built for the phase are iterators of the phase, over the layered graph of
  @{term dm} (@{thm [source] lc_init_props}).\<close>

lemma \<^marker>\<open>provenance ai_human\<close> lc_init_props_imp:
  "lc_invar (lc_init lc_base_init M dm)" "lc_for (lc_init lc_base_init M dm)"
  "\<And>v. lc_abstract (lc_init lc_base_init M dm) v =
     (if vset_isin left_vertices v then {r \<in> base_abstract base_init v. adm dm v r}
      else if right_adm M dm v then {mate_get M v} else {})"
  "\<And>v. \<lbrakk>v \<in> K; base_iterated base_init v = {}\<rbrakk> \<Longrightarrow> lc_iterated (lc_init lc_base_init M dm) v = {}"
proof-
  have lefts_K: "set (lst (vset_to_set left_vertices)) \<subseteq> K"
    using lefts(1) left_vertices(2) vertices(1)
    by blast
  have all: "\<forall>v\<in>K. vset_isin left_vertices v \<longrightarrow> v \<in> set (lst (vset_to_set left_vertices))"
    using lefts(1) is_left_iff
    by blast
  have fin: "\<forall>v\<in>K. finite (base_abstract base_init v)"
    using base_init(2)
    by blast
  note props = lc_init_props[OF base_init(1) fin lefts_K all, where dm = dm and M = M,
                             folded lc_base_init_def]
  show "lc_invar (lc_init lc_base_init M dm)"
    "\<And>v. lc_abstract (lc_init lc_base_init M dm) v =
       (if vset_isin left_vertices v then {r \<in> base_abstract base_init v. adm dm v r}
        else if right_adm M dm v then {mate_get M v} else {})"
    "\<And>v. \<lbrakk>v \<in> K; base_iterated base_init v = {}\<rbrakk> \<Longrightarrow> lc_iterated (lc_init lc_base_init M dm) v = {}"
    by (rule props)+
  have "fold_ok dm (lst (vset_to_set left_vertices)) base_init lc_base_init"
    unfolding lc_base_init_def
    using base_init lefts_K
    by (intro skip_fold_ok) auto
  thus "lc_for (lc_init lc_base_init M dm)"
    by (auto simp: lc_for_def lc_init_def fold_ok_def fun_eq_iff)
qed

end

end
