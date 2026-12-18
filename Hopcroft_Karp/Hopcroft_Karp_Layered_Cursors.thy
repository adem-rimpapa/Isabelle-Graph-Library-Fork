theory Hopcroft_Karp_Layered_Cursors
  imports Data_Structures.Iterable_Set_Specs Data_Structures.Fixed_Univ_Set_Specs
    "HOL-Library.Extended_Nat" AI_Provenance.Provenance
begin

provenance ai

section \<open>Iterators over the Layered Graph\<close>

text \<open>The depth-first search of a phase iterates the neighbourhoods of the layered graph. This
  theory builds such iterators from iterators over the neighbourhoods of the left vertices in the
  input graph (a base collection of cursors), and proves that they form a cursor collection.
  The theory \<open>Hopcroft_Karp\<close> uses them as the sub-procedure
  @{term layered_init} of the phase.

  \<^item> A left vertex @{term v} iterates the neighbours @{term r} of its base cursor with
    \<open>dist r = dist v + 1\<close>. The base cursor is kept \<^emph>\<open>normalised\<close>: its current element is
    admissible whenever it has one. Inadmissible neighbours are skipped when the iterators are
    built and after every move, so that testing for a next neighbour needs no search. Every
    neighbour is skipped at most once per phase.
  \<^item> A right vertex @{term v} iterates at most one neighbour, its mate, if
    \<open>dist (mate v) = dist v + 1\<close>. A set of right vertices whose mate has been iterated replaces
    the cursor.

  The two kinds of vertices are told apart by a test @{term is_left}. The matching and the
  distances are stored in the iterators.\<close>

record ('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state =
  lc_mate :: 'mate
  lc_dists :: 'dmap
  lc_base :: 'cur
  lc_done :: 'dset

subsection \<open>The locale\<close>

text \<open>The base cursors must be independent of each other (@{locale indexed_set_cursor_independent}):
  moving the cursor of one vertex does not change the current element of another vertex. The
  iterators keep the current element of every left vertex admissible, and a move at another
  vertex must not break this. This holds e.g.\ for a CSR, where the current element of a vertex
  only depends on its own cursor.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Layered_Cursors =
  base: indexed_set_cursor_independent where idx_invar = base_invar and idx_abstract = base_abstract
    and idx_current = base_current and idx_has = base_has and idx_iterated = base_iterated
    and idx_remaining = base_remaining and idx_move = base_move and K = K +
  done_set: fixed_univ_set where U = K and fixed_univ_set_invar = done_invar
    and fixed_univ_set_abstract = done_abstract and fixed_univ_set_empty = done_empty
    and fixed_univ_set_insert = done_insert and fixed_univ_set_delete = done_delete
    and fixed_univ_set_isin = done_isin
  for base_invar     :: "'cur \<Rightarrow> bool"
  and base_abstract  :: "'cur \<Rightarrow> 'v \<Rightarrow> 'v set"
  and base_current   :: "'cur \<Rightarrow> 'v \<Rightarrow> 'v"
  and base_has       :: "'cur \<Rightarrow> 'v \<Rightarrow> bool"
  and base_iterated  :: "'cur \<Rightarrow> 'v \<Rightarrow> 'v set"
  and base_remaining :: "'cur \<Rightarrow> 'v \<Rightarrow> 'v set"
  and base_move      :: "'cur \<Rightarrow> 'v \<Rightarrow> 'cur"
  and K              :: "'v set"
  and done_invar     :: "'dset \<Rightarrow> bool"
  and done_abstract  :: "'dset \<Rightarrow> 'v set"
  and done_empty     :: 'dset
  and done_insert    :: "'v \<Rightarrow> 'dset \<Rightarrow> 'dset"
  and done_delete    :: "'v \<Rightarrow> 'dset \<Rightarrow> 'dset"
  and done_isin      :: "'dset \<Rightarrow> 'v \<Rightarrow> bool" +
  fixes mate_get :: "'mate \<Rightarrow> 'v \<Rightarrow> 'v" and nil :: 'v
    and dist_lookup :: "'dmap \<Rightarrow> 'v \<Rightarrow> enat"
    and is_left :: "'v \<Rightarrow> bool"
begin

subsection \<open>Skipping inadmissible neighbours\<close>

definition \<^marker>\<open>provenance ai_human\<close> "adm dm v r = (dist_lookup dm v \<noteq> \<infinity> \<and> dist_lookup dm r = dist_lookup dm v + 1)"

definition \<^marker>\<open>provenance ai_human\<close> "right_adm M dm v = (mate_get M v \<noteq> nil \<and> adm dm v (mate_get M v))"

partial_function \<^marker>\<open>provenance ai_human\<close> (tailrec) skip :: "'dmap \<Rightarrow> 'v \<Rightarrow> 'cur \<Rightarrow> 'cur" where
  "skip dm v C =
     (if base_has C v \<and> \<not> adm dm v (base_current C v) then skip dm v (base_move C v) else C)"

text \<open>What skipping preserves, and that it normalises the cursor.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "skip_ok dm v C C' =
  (base_invar C' \<and> (\<forall>j. base_abstract C' j = base_abstract C j) \<and>
   base_remaining C' v \<subseteq> base_remaining C v \<and>
   {r \<in> base_remaining C' v. adm dm v r} = {r \<in> base_remaining C v. adm dm v r} \<and>
   {r \<in> base_iterated C' v. adm dm v r} = {r \<in> base_iterated C v. adm dm v r} \<and>
   (base_has C' v \<longrightarrow> adm dm v (base_current C' v)) \<and>
   (\<forall>j. j \<noteq> v \<longrightarrow> base_remaining C' j = base_remaining C j \<and>
      base_iterated C' j = base_iterated C j \<and> base_current C' j = base_current C j))"

lemma has_remaining:
  "\<lbrakk>base_invar C; v \<in> K; base_has C v\<rbrakk> \<Longrightarrow> base_remaining C v \<noteq> {}"
  using base.idx_has[where C = C and i = v]
  by blast

lemma move_props:
  assumes "base_invar C" "v \<in> K" "base_has C v"
  shows "base_invar (base_move C v)" "base_current C v \<in> base_remaining C v"
    "\<And>j. base_abstract (base_move C v) j = base_abstract C j"
    "base_remaining (base_move C v) v = base_remaining C v - {base_current C v}"
    "base_iterated (base_move C v) v = base_iterated C v \<union> {base_current C v}"
    "\<And>j. j \<noteq> v \<Longrightarrow> base_remaining (base_move C v) j = base_remaining C j"
    "\<And>j. j \<noteq> v \<Longrightarrow> base_iterated (base_move C v) j = base_iterated C j"
    "\<And>j. j \<noteq> v \<Longrightarrow> base_current (base_move C v) j = base_current C j"
  using assms has_remaining[of C v]
  by (simp_all add: base.idx_move_invar base.idx_current base.idx_move_abstract
                    base.idx_move_remaining base.idx_move_iterated base.idx_move_remaining_other
                    base.idx_move_iterated_other base.idx_move_current_other)

lemma remaining_sub_abstract:
  "\<lbrakk>base_invar C; v \<in> K\<rbrakk> \<Longrightarrow> base_remaining C v \<subseteq> base_abstract C v"
  using base.idx_partition_union
  by blast


lemma skip_unfold:
  "\<lbrakk>base_has C v; \<not> adm dm v (base_current C v)\<rbrakk> \<Longrightarrow> skip dm v C = skip dm v (base_move C v)"
  by (subst skip.simps) simp

lemma skip_stop: "\<not> (base_has C v \<and> \<not> adm dm v (base_current C v)) \<Longrightarrow> skip dm v C = C"
  by (subst skip.simps) auto

lemma skip_card:
  "\<lbrakk>base_invar C; v \<in> K; finite (base_remaining C v); base_has C v\<rbrakk> \<Longrightarrow>
     card (base_remaining (base_move C v) v) < card (base_remaining C v) \<and>
     finite (base_remaining (base_move C v) v)"
  using move_props[of C v] has_remaining[of C v]
  by (simp add: card_gt_0_iff)

lemma skip_ok_step:
  "\<lbrakk>base_invar C; v \<in> K; base_has C v; \<not> adm dm v (base_current C v);
    skip_ok dm v (base_move C v) (skip dm v (base_move C v))\<rbrakk> \<Longrightarrow>
     skip_ok dm v C (skip dm v C)"
  using move_props[of C v] skip_unfold[of C v dm]
  unfolding skip_ok_def
  by auto

lemma \<^marker>\<open>provenance ai_human\<close> skip_ok:
  assumes "base_invar C" "v \<in> K" "finite (base_remaining C v)"
  shows "skip_ok dm v C (skip dm v C)"
  using assms
proof(induction "card (base_remaining C v)" arbitrary: C rule: less_induct)
  case less
  show ?case
  proof(cases "base_has C v \<and> \<not> adm dm v (base_current C v)")
    case True
    hence "skip_ok dm v (base_move C v) (skip dm v (base_move C v))"
      using less.hyps less.prems skip_card[of C v] move_props[of C v]
      by blast
    thus ?thesis
      using True less.prems skip_ok_step[of C v dm]
      by blast
  next
    case False
    thus ?thesis
      using less.prems skip_stop[of C v dm]
      by (auto simp: skip_ok_def)
  qed
qed

definition "fold_ok dm vs C C' =
  (base_invar C' \<and> (\<forall>j. base_abstract C' j = base_abstract C j) \<and>
   (\<forall>j. {r \<in> base_iterated C' j. adm dm j r} = {r \<in> base_iterated C j. adm dm j r}) \<and>
   (\<forall>j\<in>set vs. base_has C' j \<longrightarrow> adm dm j (base_current C' j)) \<and>
   (\<forall>j. j \<notin> set vs \<longrightarrow> base_remaining C' j = base_remaining C j \<and>
      base_current C' j = base_current C j))"


lemma finite_remaining:
  "\<lbrakk>base_invar C; v \<in> K; finite (base_abstract C v)\<rbrakk> \<Longrightarrow> finite (base_remaining C v)"
  using remaining_sub_abstract[of C v]
  by (auto intro: finite_subset)

lemma skip_step_invars:
  "\<lbrakk>base_invar C; v \<in> K; \<forall>j\<in>K. finite (base_abstract C j)\<rbrakk> \<Longrightarrow>
     skip_ok dm v C (skip dm v C) \<and> base_invar (skip dm v C) \<and>
     (\<forall>j\<in>K. finite (base_abstract (skip dm v C) j))"
  using skip_ok[where C = C and v = v and dm = dm] finite_remaining[of C v]
  by (auto simp: skip_ok_def)

lemma skip_ok_iterated:
  "skip_ok dm v C C1 \<Longrightarrow>
     {r \<in> base_iterated C1 j. adm dm j r} = {r \<in> base_iterated C j. adm dm j r}"
  by (cases "j = v") (auto simp: skip_ok_def)

lemma fold_ok_iterated:
  "\<lbrakk>skip_ok dm v C C1; fold_ok dm vs C1 C'\<rbrakk> \<Longrightarrow>
     \<forall>j. {r \<in> base_iterated C' j. adm dm j r} = {r \<in> base_iterated C j. adm dm j r}"
  using skip_ok_iterated
  by (auto simp: fold_ok_def)

lemma fold_ok_Cons:
  "\<lbrakk>skip_ok dm v C C1; fold_ok dm vs C1 C';
    base_has C' v \<Longrightarrow> adm dm v (base_current C' v)\<rbrakk> \<Longrightarrow> fold_ok dm (v # vs) C C'"
  using fold_ok_iterated[of dm v C C1 vs C']
  by (auto simp: fold_ok_def skip_ok_def)

lemma fold_norm:
  "\<lbrakk>base_invar C1; v \<in> K; skip_ok dm v C C1; fold_ok dm vs C1 C'; base_has C' v\<rbrakk> \<Longrightarrow>
     adm dm v (base_current C' v)"
  using base.idx_has[where C = C1 and i = v] base.idx_has[where C = C' and i = v]
  by (cases "v \<in> set vs") (auto simp: skip_ok_def fold_ok_def)

lemma skip_fold_ok:
  "\<lbrakk>base_invar C; set vs \<subseteq> K; \<forall>v\<in>K. finite (base_abstract C v)\<rbrakk> \<Longrightarrow>
     fold_ok dm vs C (foldl (\<lambda>C v. skip dm v C) C vs)"
proof(induction vs arbitrary: C)
  case Nil
  thus ?case
    by (simp add: fold_ok_def)
next
  case (Cons v vs)
  let ?C1 = "skip dm v C"
  let ?C' = "foldl (\<lambda>C v. skip dm v C) ?C1 vs"
  have step: "skip_ok dm v C ?C1 \<and> base_invar ?C1 \<and> (\<forall>j\<in>K. finite (base_abstract ?C1 j))"
    using Cons.prems skip_step_invars[of C v dm]
    by simp
  hence "fold_ok dm vs ?C1 ?C'"
    using Cons.IH[of ?C1] Cons.prems
    by simp
  thus ?case
    using step fold_ok_Cons[of dm v C ?C1 vs ?C'] fold_norm[of ?C1 v dm C vs ?C'] Cons.prems
    by simp
qed

subsection \<open>The iterators\<close>

definition \<^marker>\<open>provenance ai_human\<close> "lc_invar (C::('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state) =
  (base_invar (lc_base C) \<and> done_invar (lc_done C) \<and>
   (\<forall>v\<in>K. is_left v \<longrightarrow> finite (base_abstract (lc_base C) v) \<and>
      (base_has (lc_base C) v \<longrightarrow> adm (lc_dists C) v (base_current (lc_base C) v))))"

definition \<^marker>\<open>provenance ai_human\<close> "lc_abstract (C::('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state) v =
  (if is_left v then {r \<in> base_abstract (lc_base C) v. adm (lc_dists C) v r}
   else if right_adm (lc_mate C) (lc_dists C) v then {mate_get (lc_mate C) v} else {})"

definition \<^marker>\<open>provenance ai_human\<close> "lc_iterated (C::('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state) v =
  (if is_left v then {r \<in> base_iterated (lc_base C) v. adm (lc_dists C) v r}
   else if right_adm (lc_mate C) (lc_dists C) v \<and> v \<in> done_abstract (lc_done C)
   then {mate_get (lc_mate C) v} else {})"

definition \<^marker>\<open>provenance ai_human\<close> "lc_remaining (C::('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state) v =
  (if is_left v then {r \<in> base_remaining (lc_base C) v. adm (lc_dists C) v r}
   else if right_adm (lc_mate C) (lc_dists C) v \<and> v \<notin> done_abstract (lc_done C)
   then {mate_get (lc_mate C) v} else {})"

definition \<^marker>\<open>provenance ai_human\<close> "lc_has (C::('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state) v =
  (if is_left v then base_has (lc_base C) v
   else right_adm (lc_mate C) (lc_dists C) v \<and> \<not> done_isin (lc_done C) v)"

definition \<^marker>\<open>provenance ai_human\<close> "lc_current (C::('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state) v =
  (if is_left v then base_current (lc_base C) v else mate_get (lc_mate C) v)"

definition \<^marker>\<open>provenance ai_human\<close> "lc_move (C::('mate, 'dmap, 'cur, 'dset) Layered_Cursors_state) v =
  (if is_left v then
     (if base_has (lc_base C) v
      then C \<lparr>lc_base := skip (lc_dists C) v (base_move (lc_base C) v)\<rparr> else C)
   else C \<lparr>lc_done := done_insert v (lc_done C)\<rparr>)"

text \<open>The iterators are built for a matching and a map of distances from base cursors
  @{term B} whose cursors of the left vertices are normalised. The normalisation is a fold of
  @{term skip} over the left vertices, which the caller performs with a fold over its set of
  left vertices (lemma \<open>lc_init_props\<close>).\<close>

definition \<^marker>\<open>provenance ai_human\<close> "lc_init B M dm = \<lparr>lc_mate = M, lc_dists = dm, lc_base = B, lc_done = done_empty\<rparr>"

lemma lc_invarD:
  assumes "lc_invar C"
  shows "base_invar (lc_base C)" "done_invar (lc_done C)"
    "\<And>v. \<lbrakk>v \<in> K; is_left v\<rbrakk> \<Longrightarrow> finite (base_abstract (lc_base C) v)"
    "\<And>v. \<lbrakk>v \<in> K; is_left v; base_has (lc_base C) v\<rbrakk> \<Longrightarrow>
       adm (lc_dists C) v (base_current (lc_base C) v)"
  using assms
  by (auto simp: lc_invar_def)


text \<open>A move of the iterator of a left vertex.\<close>

lemma skip_move_ok:
  "\<lbrakk>base_invar B; i \<in> K; base_has B i; finite (base_abstract B i)\<rbrakk> \<Longrightarrow>
     skip_ok dm i (base_move B i) (skip dm i (base_move B i))"
  using skip_ok[where C = "base_move B i" and v = i and dm = dm] move_props[of B i]
    finite_remaining[of B i]
  by auto

lemma move_left_ok:
  "\<lbrakk>lc_invar C; i \<in> K; is_left i; base_has (lc_base C) i\<rbrakk> \<Longrightarrow>
     skip_ok (lc_dists C) i (base_move (lc_base C) i)
       (skip (lc_dists C) i (base_move (lc_base C) i))"
  using skip_move_ok[of "lc_base C" i "lc_dists C"]
  by (fastforce simp: lc_invar_def)

lemma lc_current_adm:
  "\<lbrakk>lc_invar C; i \<in> K; is_left i; base_has (lc_base C) i\<rbrakk> \<Longrightarrow>
     adm (lc_dists C) i (base_current (lc_base C) i)"
  by (rule lc_invarD(4))

lemma move_left:
  assumes "lc_invar C" "i \<in> K" "is_left i" "base_has (lc_base C) i"
  defines "B' \<equiv> skip (lc_dists C) i (base_move (lc_base C) i)"
  shows "base_invar B'" "\<And>j. base_abstract B' j = base_abstract (lc_base C) j"
    "{r \<in> base_remaining B' i. adm (lc_dists C) i r} =
       {r \<in> base_remaining (lc_base C) i. adm (lc_dists C) i r} - {base_current (lc_base C) i}"
    "{r \<in> base_iterated B' i. adm (lc_dists C) i r} =
       {r \<in> base_iterated (lc_base C) i. adm (lc_dists C) i r} \<union> {base_current (lc_base C) i}"
    "base_has B' i \<Longrightarrow> adm (lc_dists C) i (base_current B' i)"
    "\<And>j. j \<noteq> i \<Longrightarrow> base_remaining B' j = base_remaining (lc_base C) j"
    "\<And>j. j \<noteq> i \<Longrightarrow> base_iterated B' j = base_iterated (lc_base C) j"
    "\<And>j. j \<noteq> i \<Longrightarrow> base_current B' j = base_current (lc_base C) j"
  using move_left_ok[OF assms(1-4)] move_props[where C = "lc_base C" and v = i]
    lc_invarD(1)[OF assms(1)] lc_current_adm[OF assms(1-4)] assms(2,4)
  by (auto simp: B'_def skip_ok_def)

lemma move_left_norm:
  assumes "lc_invar C" "i \<in> K" "is_left i" "base_has (lc_base C) i" "j \<in> K" "is_left j"
    "base_has (skip (lc_dists C) i (base_move (lc_base C) i)) j"
  shows "adm (lc_dists C) j (base_current (skip (lc_dists C) i (base_move (lc_base C) i)) j)"
proof(cases "j = i")
  case True
  thus ?thesis
    using move_left(5)[of C i] assms
    by blast
next
  case False
  thus ?thesis
    using assms move_left(1,6,8)[of C i] lc_current_adm[of C j]
      base.idx_has[where C = "lc_base C" and i = j]
      base.idx_has[where C = "skip (lc_dists C) i (base_move (lc_base C) i)" and i = j]
    by (auto simp: lc_invarD(1))
qed

lemma lc_invar_move_left:
  "\<lbrakk>lc_invar C; i \<in> K; is_left i; base_has (lc_base C) i\<rbrakk> \<Longrightarrow> lc_invar (lc_move C i)"
  using move_left[of C i] move_left_norm[of C i]
  by (auto simp: lc_move_def lc_invar_def)

lemma lc_invar_move_right:
  "\<lbrakk>lc_invar C; i \<in> K; \<not> is_left i\<rbrakk> \<Longrightarrow> lc_invar (lc_move C i)"
  using done_set.fixed_univ_set_insert(1)[where S = "lc_done C" and x = i]
  by (auto simp: lc_move_def lc_invar_def)

lemma lc_remaining_has:
  "\<lbrakk>lc_invar C; i \<in> K; is_left i; lc_remaining C i \<noteq> {}\<rbrakk> \<Longrightarrow> base_has (lc_base C) i"
  using base.idx_has[where C = "lc_base C" and i = i]
  by (auto simp: lc_remaining_def lc_invarD(1))

subsection \<open>The iterators form a cursor collection\<close>

text \<open>Each axiom of a cursor collection is a lemma of its own.\<close>

lemma lc_idx_partition_disjoint:
  "\<lbrakk>lc_invar C; i \<in> K\<rbrakk> \<Longrightarrow> lc_iterated C i \<inter> lc_remaining C i = {}"
  using base.idx_partition_disjoint[where C = "lc_base C" and i = i]
  by (auto simp: lc_iterated_def lc_remaining_def lc_invarD(1))

lemma lc_idx_partition_union:
  "\<lbrakk>lc_invar C; i \<in> K\<rbrakk> \<Longrightarrow> lc_iterated C i \<union> lc_remaining C i = lc_abstract C i"
  using base.idx_partition_union[where C = "lc_base C" and i = i]
  by (auto simp: lc_iterated_def lc_remaining_def lc_abstract_def lc_invarD(1))

lemma lc_idx_has:
  "\<lbrakk>lc_invar C; i \<in> K\<rbrakk> \<Longrightarrow> lc_has C i \<longleftrightarrow> lc_remaining C i \<noteq> {}"
  using base.idx_has[where C = "lc_base C" and i = i]
    base.idx_current[where C = "lc_base C" and i = i] lc_current_adm[of C i]
    done_set.fixed_univ_set_isin[where S = "lc_done C" and x = i]
  by (auto simp: lc_has_def lc_remaining_def lc_invarD(1,2))

lemma lc_idx_current:
  "\<lbrakk>lc_invar C; i \<in> K; lc_remaining C i \<noteq> {}\<rbrakk> \<Longrightarrow> lc_current C i \<in> lc_remaining C i"
  using base.idx_has[where C = "lc_base C" and i = i]
    base.idx_current[where C = "lc_base C" and i = i] lc_current_adm[of C i]
  by (auto simp: lc_current_def lc_remaining_def lc_invarD(1) split: if_splits)

lemma lc_idx_move_invar: "\<lbrakk>lc_invar C; i \<in> K\<rbrakk> \<Longrightarrow> lc_invar (lc_move C i)"
  using lc_invar_move_left[of C i] lc_invar_move_right[of C i]
  by (cases "is_left i") (auto simp: lc_move_def)

lemma lc_idx_move_abstract:
  "\<lbrakk>lc_invar C; i \<in> K; lc_remaining C i \<noteq> {}\<rbrakk> \<Longrightarrow>
     lc_abstract (lc_move C i) j = lc_abstract C j"
  using move_left[of C i] lc_remaining_has[of C i]
  by (cases "is_left i") (auto simp: lc_move_def lc_abstract_def)

lemma lc_idx_move_remaining:
  "\<lbrakk>lc_invar C; i \<in> K; lc_remaining C i \<noteq> {}\<rbrakk> \<Longrightarrow>
     lc_remaining (lc_move C i) i = lc_remaining C i - {lc_current C i}"
  using move_left[of C i] lc_remaining_has[of C i]
    done_set.fixed_univ_set_insert(2)[where S = "lc_done C" and x = i]
  by (cases "is_left i")
    (auto simp: lc_move_def lc_remaining_def lc_current_def lc_invarD(2))

lemma lc_idx_move_iterated:
  "\<lbrakk>lc_invar C; i \<in> K; lc_remaining C i \<noteq> {}\<rbrakk> \<Longrightarrow>
     lc_iterated (lc_move C i) i = lc_iterated C i \<union> {lc_current C i}"
  using move_left[of C i] lc_remaining_has[of C i]
    done_set.fixed_univ_set_insert(2)[where S = "lc_done C" and x = i]
  by (cases "is_left i")
    (auto simp: lc_move_def lc_iterated_def lc_remaining_def lc_current_def lc_invarD(2))

lemma lc_idx_move_remaining_other:
  "\<lbrakk>lc_invar C; i \<in> K; lc_remaining C i \<noteq> {}; j \<noteq> i\<rbrakk> \<Longrightarrow>
     lc_remaining (lc_move C i) j = lc_remaining C j"
  using move_left[of C i] lc_remaining_has[of C i]
    done_set.fixed_univ_set_insert(2)[where S = "lc_done C" and x = i]
  by (cases "is_left i") (auto simp: lc_move_def lc_remaining_def lc_invarD(2))

lemma lc_idx_move_iterated_other:
  "\<lbrakk>lc_invar C; i \<in> K; lc_remaining C i \<noteq> {}; j \<noteq> i\<rbrakk> \<Longrightarrow>
     lc_iterated (lc_move C i) j = lc_iterated C j"
  using move_left[of C i] lc_remaining_has[of C i]
    done_set.fixed_univ_set_insert(2)[where S = "lc_done C" and x = i]
  by (cases "is_left i") (auto simp: lc_move_def lc_iterated_def lc_invarD(2))

sublocale \<^marker>\<open>provenance ai_human\<close> lc: indexed_set_cursor lc_invar lc_abstract K lc_current lc_has lc_iterated lc_remaining
  lc_move
  by unfold_locales
    (fact lc_idx_partition_disjoint, fact lc_idx_partition_union, fact lc_idx_has,
     fact lc_idx_current, fact lc_idx_move_invar, fact lc_idx_move_abstract,
     fact lc_idx_move_remaining, fact lc_idx_move_iterated, fact lc_idx_move_remaining_other,
     fact lc_idx_move_iterated_other)

subsection \<open>Building the iterators\<close>

text \<open>The iterators built from fresh base cursors, normalised by a fold of @{term skip} over a
  list of vertices that contains all left vertices.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> lc_init_props:
  fixes dm
  assumes "base_invar base_init" "\<forall>v\<in>K. finite (base_abstract base_init v)"
    "set lefts \<subseteq> K" "\<forall>v\<in>K. is_left v \<longrightarrow> v \<in> set lefts"
  defines "B \<equiv> foldl (\<lambda>C v. skip dm v C) base_init lefts"
  shows "lc_invar (lc_init B M dm)"
    "\<And>v. lc_abstract (lc_init B M dm) v =
       (if is_left v then {r \<in> base_abstract base_init v. adm dm v r}
        else if right_adm M dm v then {mate_get M v} else {})"
    "\<And>v. \<lbrakk>v \<in> K; base_iterated base_init v = {}\<rbrakk> \<Longrightarrow> lc_iterated (lc_init B M dm) v = {}"
  using skip_fold_ok[OF assms(1,3,2), of dm] assms(2,4) done_set.fixed_univ_set_empty
  by (auto simp: B_def lc_invar_def lc_init_def lc_abstract_def lc_iterated_def fold_ok_def)

end

end
