theory Hopcroft_Karp_Imperative
  imports Hopcroft_Karp_Phase_Imperative Hopcroft_Karp_Top_Loop_Imperative
    Basic_Matching.Matching_Augmentation_Imperative
begin

provenance ai

section \<open>The Imperative Hopcroft-Karp Algorithm\<close>

text \<open>The imperative counterpart of @{locale Hopcroft_Karp}: the imperative top loop
  (@{locale Hopcroft_Karp_Loop_imp}) with the imperative phase
  (@{locale Hopcroft_Karp_Phase_imp}) as its phase.

  The mate map is updated in place. The phase leaves its paths in the path store, an array that
  belongs to the caller, from the returned position on, each path followed by @{term nil}. The
  augmentation reads the store forwards in a single pass: it takes the vertices of a path
  pairwise, updates the mates of both vertices of a pair, and stops at the separator. Augmenting
  paths have an even number of vertices, so a separator is never the second vertex of a pair.
  The store is empty when the position is at its end.

  As for the parts, a code locale fixes the imperative operations and defines the programs, and a
  proof locale relates them to the functional algorithm @{locale Hopcroft_Karp_thms}.\<close>

subsection \<open>The programs\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_imp_code =
  Hopcroft_Karp_Phase_imp_code nil dinf mate_get_imp dist_get_imp dist_upd_imp adj_fold_imp
    front_clear_imp front_push_imp front_is_empty_imp front_it_init front_it_has_next
    front_it_next left_it_init left_it_has_next left_it_next vset_isin_imp base_has_imp
    base_current_imp base_move_imp base_reset_imp done_isin_imp done_insert_imp done_clear_imp
    dist_clear_imp seen_isin_imp seen_insert_imp seen_clear_imp stack_is_empty_imp stack_top_imp
    stack_push_imp stack_pop_imp
  for nil :: "'v::heap" and dinf and mate_get_imp :: "'mi \<Rightarrow> 'v \<Rightarrow> 'v Heap"
    and dist_get_imp dist_upd_imp adj_fold_imp front_clear_imp front_push_imp front_is_empty_imp
    and front_it_init front_it_has_next front_it_next left_it_init left_it_has_next left_it_next
    and vset_isin_imp base_has_imp base_current_imp base_move_imp base_reset_imp done_isin_imp
    and done_insert_imp done_clear_imp dist_clear_imp seen_isin_imp seen_insert_imp
    and seen_clear_imp stack_is_empty_imp stack_top_imp stack_push_imp stack_pop_imp +
  fixes mate_upd_imp :: "'mi \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> unit Heap"
begin

text \<open>The augmentation along the path in the store from position @{term i} on. It returns the
  position after the separator.\<close>

partial_function \<^marker>\<open>provenance ai_human\<close> (heap) augment_path_imp :: "'mi \<Rightarrow> 'v array \<Rightarrow> nat \<Rightarrow> nat Heap" where
  "augment_path_imp Mi Pa i = do {
     u \<leftarrow> Array.nth Pa i;
     if u = nil then return (Suc i)
     else do {
       v \<leftarrow> Array.nth Pa (Suc i);
       mate_upd_imp Mi u v;
       mate_upd_imp Mi v u;
       augment_path_imp Mi Pa (Suc (Suc i)) } }"

definition \<^marker>\<open>provenance ai_human\<close> "paths_is_empty_imp Pa pe = do { n \<leftarrow> Array.len Pa; return (pe = n) }"

text \<open>The top loop, with the phase for the given data structures.\<close>

sublocale \<^marker>\<open>provenance ai_human\<close> loop: Hopcroft_Karp_Loop_imp_code
  "\<lambda>Mi. phase_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa" "paths_is_empty_imp Pa"
  "\<lambda>Mi. augment_path_imp Mi Pa"
  for Di Li Fc Fn Si Ki Bi Doi Pa .

text \<open>The algorithm. The mate map @{term Mi} holds the empty matching initially, and the maximum
  matching at the end. It returns the number of phases.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "hopcroft_karp_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa =
  loop.hk_run_imp Di Li Fc Fn Si Ki Bi Doi Pa Mi"

end

subsection \<open>The proof locale\<close>

text \<open>The proof locale extends the proofs locale of the functional algorithm,
  @{locale Hopcroft_Karp_thms}, with the specifications of the imperative data structures of the
  phase (@{locale Hopcroft_Karp_Phase_imp}) and the imperative augmentation of the mate
  map (@{locale matching_augmentation_imp}). The assumptions are those of the phase without the
  matching, which changes from phase to phase.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_imp =
  Hopcroft_Karp_thms where nil = nil +
  mate_imp: matching_augmentation_imp where K = mate_K and buddy_invar = buddy_invar
    and buddy_upd = buddy_upd and buddy_get = mate_get and buddy_empty = mate_empty and nil = nil
    and buddy_assn = mate_assn and buddy_upd_imp = mate_upd_imp and buddy_get_imp = mate_get_imp +
  base_imp: indexed_set_cursor_imp where idx_invar = base_invar and idx_abstract = base_abstract
    and K = K and idx_current = base_current and idx_has = base_has
    and idx_iterated = base_iterated and idx_remaining = base_remaining and idx_move = base_move
    and idx_assn = base_assn and idx_current_imp = base_current_imp
    and idx_has_imp = base_has_imp and idx_move_imp = base_move_imp +
  dist: fixed_univ_map_imp where K = dist_K and fixed_univ_map_invar = dist_invar
    and fixed_univ_map_upd = dist_upd and fixed_univ_map_lookup = dist_lookup
    and fixed_univ_map_val = "dist_dec dinf" and fixed_univ_map_assn = dist_assn
    and fixed_univ_map_upd_imp = dist_upd_imp and fixed_univ_map_lookup_imp = dist_get_imp +
  dist_clear: fixed_univ_map_clear_imp where K = dist_K and fixed_univ_map_invar = dist_invar
    and fixed_univ_map_lookup = dist_lookup and fixed_univ_map_val = "dist_dec dinf"
    and fixed_univ_map_assn = dist_assn and fixed_univ_map_lookup_imp = dist_get_imp
    and fixed_univ_map_init = dist_init and fixed_univ_map_clear_imp = dist_clear_imp +
  vset_imp: fixed_univ_set_basic_imp where U = vset_U and fixed_univ_set_invar = vset_invar
    and fixed_univ_set_abstract = vset_to_set and fixed_univ_set_empty = vset_empty
    and fixed_univ_set_insert = vset_insert and fixed_univ_set_delete = vset_delete
    and fixed_univ_set_isin = vset_isin and fixed_univ_set_assn = vset_assn
    and fixed_univ_set_insert_imp = vset_insert_imp and fixed_univ_set_delete_imp = vset_delete_imp
    and fixed_univ_set_isin_imp = vset_isin_imp +
  left: fixed_univ_set_iterate_imp where U = vset_U and set_invar = vset_invar
    and set_abstract = vset_to_set and set_assn = vset_assn and lst = lst and is_it = left_is_it
    and it_init = left_it_init and it_has_next = left_it_has_next and it_next = left_it_next +
  seen_imp: fixed_univ_set_clear_imp where U = U and fixed_univ_set_invar = seen_invar
    and fixed_univ_set_abstract = seen_abstract and fixed_univ_set_empty = seen_empty
    and fixed_univ_set_insert = seen_insert and fixed_univ_set_delete = seen_delete
    and fixed_univ_set_isin = seen_isin and fixed_univ_set_assn = seen_assn
    and fixed_univ_set_insert_imp = seen_insert_imp and fixed_univ_set_delete_imp = seen_delete_imp
    and fixed_univ_set_isin_imp = seen_isin_imp and fixed_univ_set_clear_imp = seen_clear_imp +
  done_imp: fixed_univ_set_clear_imp where U = K and fixed_univ_set_invar = done_invar
    and fixed_univ_set_abstract = done_abstract and fixed_univ_set_empty = done_empty
    and fixed_univ_set_insert = done_insert and fixed_univ_set_delete = done_delete
    and fixed_univ_set_isin = done_isin and fixed_univ_set_assn = done_assn
    and fixed_univ_set_insert_imp = done_insert_imp and fixed_univ_set_delete_imp = done_delete_imp
    and fixed_univ_set_isin_imp = done_isin_imp and fixed_univ_set_clear_imp = done_clear_imp +
  stk: bounded_stack_imp cap stack_invar stack_abstract stack_empty stack_push stack_pop stack_top
    stack_is_empty stack_assn stack_empty_imp stack_push_imp stack_pop_imp stack_top_imp
    stack_is_empty_imp +
  front: frontier_imp front_U front_invar front_set front_empty front_push front_is_empty
    front_lst front_assn front_clear_imp front_push_imp front_is_empty_imp front_is_it
    front_it_init front_it_has_next front_it_next +
  code: Hopcroft_Karp_imp_code nil dinf mate_get_imp dist_get_imp dist_upd_imp
    adj_fold_imp front_clear_imp front_push_imp front_is_empty_imp front_it_init front_it_has_next
    front_it_next left_it_init left_it_has_next left_it_next vset_isin_imp base_has_imp
    base_current_imp base_move_imp base_reset_imp done_isin_imp done_insert_imp done_clear_imp
    dist_clear_imp seen_isin_imp seen_insert_imp seen_clear_imp stack_is_empty_imp stack_top_imp
    stack_push_imp stack_pop_imp mate_upd_imp
  for nil :: "'v::heap" and dinf and adj_fold_imp
    and base_assn base_current_imp base_has_imp base_move_imp
    and dist_assn dist_upd_imp dist_get_imp dist_clear_imp
    and vset_assn vset_insert_imp vset_delete_imp vset_isin_imp
    and lst left_is_it left_it_init left_it_has_next left_it_next
    and seen_assn seen_insert_imp seen_delete_imp seen_isin_imp seen_clear_imp
    and done_assn done_insert_imp done_delete_imp done_isin_imp done_clear_imp
    and cap stack_invar and stack_abstract :: "'s \<Rightarrow> 'v list"
    and stack_empty stack_push stack_pop stack_top stack_is_empty
    and stack_assn stack_empty_imp stack_push_imp stack_pop_imp stack_top_imp stack_is_empty_imp
    and front_lst front_assn front_clear_imp front_push_imp front_is_empty_imp front_is_it
    and front_it_init front_it_has_next front_it_next base_reset_imp mate_get_imp mate_assn
    and mate_upd_imp +
  assumes vset_iterate_src_lst:
      "\<And>V f init. vset_invar V \<Longrightarrow> vset_iterate_src f init V = foldl f init (lst (vset_to_set V))"
    and vset_iterate_cur_lst:
      "\<And>V f init. vset_invar V \<Longrightarrow> vset_iterate_cur f init V = foldl f init (lst (vset_to_set V))"
    and front_iterate_rs_lst:
      "\<And>F f init. front_invar F \<Longrightarrow> front_iterate_rs f init F = foldl f init (front_lst F)"
    and front_iterate_dm_lst:
      "\<And>F f init. front_invar F \<Longrightarrow> front_iterate_dm f init F = foldl f init (front_lst F)"
    and front_iterate_ls_lst:
      "\<And>F f init. front_invar F \<Longrightarrow> front_iterate_ls f init F = foldl f init (front_lst F)"
    and front_iterate_search_lst:
      "\<And>F f init. front_invar F \<Longrightarrow> front_iterate_search f init F = foldl f init (front_lst F)"
    and left_univ: "L \<union> R \<subseteq> vset_U"
    and dinf_bound: "card (L \<union> R) < dinf"
    and cap: "card (L \<union> R) \<le> cap"
    and base_reset_rule:
      "base_invar C \<Longrightarrow> <base_assn C Bi> base_reset_imp Bi <\<lambda>_. base_assn base_init Bi>"
    and base_fold_rule:
      "\<lbrakk>base_invar C; l \<in> adj_K;
        \<And>acc acci x. x \<in> adj_abstract adj l \<Longrightarrow>
          <acc_assn acc acci> fi x acci <\<lambda>r. acc_assn (f x acc) r>\<rbrakk> \<Longrightarrow>
       <base_assn C Bi * acc_assn acc acci> adj_fold_imp Bi l fi acci
       <\<lambda>r. base_assn C Bi * acc_assn (adj_fold adj l f acc) r>"
begin


subsection \<open>The phase for every matching\<close>

text \<open>The assertions of the phase: the data structures that a phase resets before it uses
  them, with arbitrary content, as defined in the contexts of their specifications, and the path
  store, as defined in the code locale of the phase.\<close>

abbreviation "dist_any \<equiv> dist.fixed_univ_map_any"

abbreviation "seen_any \<equiv> seen_imp.fixed_univ_set_any"

abbreviation "base_any \<equiv> base_imp.idx_any"

abbreviation "done_any \<equiv> done_imp.fixed_univ_set_any"

abbreviation "front_any \<equiv> front.front_any"

abbreviation "store_assn \<equiv> code.store_assn"

text \<open>The phase for a matching that satisfies the invariant, by the phase of
  @{locale Hopcroft_Karp_Phase_imp} for this matching.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> phase_imp_rule:
  assumes M: "aug.invar_matching G M"
    and "length xs = N" "card (L \<union> R) + card (L \<union> R) div 2 \<le> N"
  shows "<mate_assn M Mi * dist_any Di * vset_assn left_vertices Li *
          front_any Fc * front_any Fn * seen_any Si * stk.stack_list_assn [] Ki * base_any Bi *
          done_any Doi * Pa \<mapsto>\<^sub>a xs>
         code.phase_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa
         <\<lambda>pe. mate_assn M Mi * dist_any Di * vset_assn left_vertices Li *
               front_any Fc * front_any Fn * seen_any Si * stk.stack_list_assn [] Ki *
               base_any Bi * done_any Doi * store_assn N (hk_phase M) Pa pe>"
proof-
  interpret phm: Hopcroft_Karp_Phase_imp where M = M
  proof(unfold_locales, goal_cases)
    case (2 v Mi)
    thus ?case
      by (rule mate_imp.buddy_get_rule[OF aug.invar_matchingD(1)[OF M]])
  next
    case (13 C l acc acci fi f Bi acc_assn)
    thus ?case
      by (rule base_fold_rule)
  qed (fact M left_univ dinf_bound cap
       | simp add: vset_iterate_src_lst vset_iterate_cur_lst front_iterate_rs_lst
                   front_iterate_dm_lst front_iterate_ls_lst front_iterate_search_lst
                   base_reset_rule)+
  show ?thesis
    by (rule phm.phase_imp_rule[OF assms(2,3)])
qed

subsection \<open>The augmentation\<close>

lemma drop_Cons_nth:
  assumes "drop i xs = x # ys"
  shows "i < length xs" "xs ! i = x" "drop (Suc i) xs = ys"
proof-
  show i: "i < length xs"
    using assms
    by (cases "i < length xs") auto
  show "xs ! i = x" "drop (Suc i) xs = ys"
    using Cons_nth_drop_Suc[OF i] assms
    by simp_all
qed

text \<open>The augmentation along a path of even length in the store, followed by the separator.\<close>

lemma \<^marker>\<open>provenance ai_human\<close> augment_path_imp_rule:
  "\<lbrakk>buddy_invar M; even (length p); set p \<subseteq> mate_K; drop i xs = p @ nil # ys\<rbrakk> \<Longrightarrow>
   <mate_assn M Mi * Pa \<mapsto>\<^sub>a xs> code.augment_path_imp Mi Pa i
   <\<lambda>i'. mate_assn (aug.augment_impl M p) Mi * Pa \<mapsto>\<^sub>a xs * \<up>(i' = i + length p + 1)>"
proof(induction M p arbitrary: i rule: aug.augment_impl.induct)
  case (1 M)
  have d: "i < length xs" "xs ! i = nil"
    using drop_Cons_nth[of i xs nil ys] 1(4)
    by simp_all
  show ?case
    using d(1)
    by (subst code.augment_path_imp.simps) (sep_auto simp: d(2))
next
  case (2 M v)
  thus ?case
    by simp
next
  case (3 M u v vs)
  have uv: "u \<in> mate_K" "v \<in> mate_K" "u \<noteq> nil"
    using 3(4) aug.in_K_not_nil
    by auto
  have d: "i < length xs" "xs ! i = u" "Suc i < length xs" "xs ! Suc i = v"
    "drop (Suc (Suc i)) xs = vs @ nil # ys"
    using drop_Cons_nth[of i xs u "v # vs @ nil # ys"]
          drop_Cons_nth[of "Suc i" xs v "vs @ nil # ys"]
          3(5)
    by simp_all
  define M' where "M' = buddy_upd (buddy_upd M u v) v u"
  have M': "buddy_invar M'"
    using 3(2) uv
    by (simp add: M'_def aug.buddy_map.fixed_univ_map_upd_invar)
  have aug: "aug.augment_impl M (u # v # vs) = aug.augment_impl M' vs"
    by (simp add: M'_def)
  note IH = 3(1)[OF M'_def M' _ _ d(5)]
  show ?case
    using 3(2,3,4) uv d(1,3) M'
    by (subst code.augment_path_imp.simps)
       (sep_auto heap: mate_imp.buddy_upd_rule IH
                 simp: d(2,4) aug M'_def[symmetric] aug.buddy_map.fixed_univ_map_upd_invar)
qed

subsection \<open>The path store\<close>

lemma length_store_list:
  "length (concat (map (\<lambda>p. p @ [nil]) ps)) = sum_list (map length ps) + length ps"
  by (induction ps) auto

lemma store_empty_iff:
  assumes "length xs = N" "pe \<le> N" "drop pe xs = concat (map (\<lambda>p. p @ [nil]) ps)"
  shows "pe = N \<longleftrightarrow> ps = []"
proof-
  have "N - pe = sum_list (map length ps) + length ps"
    using arg_cong[OF assms(3), of length] length_store_list[of ps] assms(1)
    by simp
  thus ?thesis
    using assms(2)
    by auto
qed

lemma drop_after_path:
  assumes "drop pe xs = p @ nil # ys"
  shows "drop (Suc (pe + length p)) xs = ys" "Suc (pe + length p) \<le> length xs"
proof-
  have "drop (length p + 1) (drop pe xs) = ys"
    using assms
    by simp
  thus "drop (Suc (pe + length p)) xs = ys"
    by (simp add: add.commute)
  have "length (drop pe xs) = length p + 1 + length ys"
    using assms
    by simp
  thus "Suc (pe + length p) \<le> length xs"
    by simp
qed

text \<open>The augmentation along the first path of the store.\<close>

lemma augment_store_rule:
  assumes "buddy_invar M" "even (length p)" "set p \<subseteq> mate_K"
  shows "<mate_assn M Mi * store_assn N (p # ps) Pa pe> code.augment_path_imp Mi Pa pe
         <\<lambda>pe'. mate_assn (aug.augment_impl M p) Mi * store_assn N ps Pa pe'>"
proof-
  have rule: "<mate_assn M Mi * Pa \<mapsto>\<^sub>a xs> code.augment_path_imp Mi Pa pe
              <\<lambda>pe'. mate_assn (aug.augment_impl M p) Mi * Pa \<mapsto>\<^sub>a xs *
                    \<up>(pe' \<le> length xs \<and> drop pe' xs = concat (map (\<lambda>p. p @ [nil]) ps))>"
    if "drop pe xs = concat (map (\<lambda>p. p @ [nil]) (p # ps))" for xs
  proof-
    have d: "drop pe xs = p @ nil # concat (map (\<lambda>p. p @ [nil]) ps)"
      using that
      by simp
    show ?thesis
      by (rule ht_cons_post[OF augment_path_imp_rule[OF assms d]])
         (sep_auto simp: drop_after_path[OF d])
  qed
  show ?thesis
    unfolding code.store_assn_def
    by (sep_auto heap: rule)
qed

subsection \<open>The algorithm\<close>

text \<open>The data structures of the algorithm besides the mate map and the path store: they are
  given to the algorithm with arbitrary content, except for the input and the empty stack.\<close>

definition "data_assn Di Li Fc Fn Si Ki Bi Doi =
  dist_any Di * vset_assn left_vertices Li * front_any Fc * front_any Fn *
  seen_any Si * stk.stack_list_assn [] Ki * base_any Bi * done_any Doi"

text \<open>The path store with arbitrary content.\<close>

definition "store_any N Pa = (\<exists>\<^sub>Axs. Pa \<mapsto>\<^sub>a xs * \<up>(length xs = N))"

text \<open>The data between two phases, and right after a phase.\<close>

definition "work_assn N Di Li Fc Fn Si Ki Bi Doi Pa =
  data_assn Di Li Fc Fn Si Ki Bi Doi * store_any N Pa"

definition "paths_assn N Di Li Fc Fn Si Ki Bi Doi Pa ps pe =
  data_assn Di Li Fc Fn Si Ki Bi Doi * store_assn N ps Pa pe"

text \<open>The rules of the operations of the top loop, for a path store of at least
  \<open>\<lfloor>3/2 \<cdot> card (L \<union> R)\<rfloor>\<close> entries.\<close>

lemma phase_work_rule:
  assumes "aug.invar_matching G M" and N: "card (L \<union> R) + card (L \<union> R) div 2 \<le> N"
  shows "<work_assn N Di Li Fc Fn Si Ki Bi Doi Pa * mate_assn M Mi>
         code.phase_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa
         <\<lambda>pe. paths_assn N Di Li Fc Fn Si Ki Bi Doi Pa (hk_phase M) pe * mate_assn M Mi>"
  unfolding work_assn_def paths_assn_def data_assn_def store_any_def
  by (sep_auto heap: phase_imp_rule[OF assms(1) _ N])

lemma \<^marker>\<open>provenance ai_human\<close> paths_is_empty_rule:
  "<paths_assn N Di Li Fc Fn Si Ki Bi Doi Pa ps pe> code.paths_is_empty_imp Pa pe
   <\<lambda>r. paths_assn N Di Li Fc Fn Si Ki Bi Doi Pa ps pe * \<up>(r \<longleftrightarrow> ps = [])>"
  unfolding paths_assn_def code.store_assn_def
    code.paths_is_empty_imp_def
  by (sep_auto dest: store_empty_iff)

lemma \<^marker>\<open>provenance ai_human\<close> augment_first_rule:
  assumes "aug.invar_matching G M" "graph_augmenting_path G (aug.\<M> M) p"
  shows "<mate_assn M Mi * paths_assn N Di Li Fc Fn Si Ki Bi Doi Pa (p # ps) pe>
         code.augment_path_imp Mi Pa pe
         <\<lambda>pe'. mate_assn (aug.augment_impl M p) Mi *
                paths_assn N Di Li Fc Fn Si Ki Bi Doi Pa ps pe'>"
proof-
  have "set p \<subseteq> Vs G"
    using assms(2) mem_path_Vs[of G p]
    by blast
  hence p: "even (length p)" "set p \<subseteq> mate_K"
    using assms(2) aug_paths_are_even[of "aug.\<M> M" p] bipartite_vs_subset[OF axiom_props(1)]
          axiom_props(12)
    by blast+
  show ?thesis
    unfolding paths_assn_def
    by (sep_auto heap: augment_store_rule[OF aug.invar_matchingD(1)[OF assms(1)] p])
qed

lemma paths_empty_work:
  "paths_assn N Di Li Fc Fn Si Ki Bi Doi Pa [] pe \<Longrightarrow>\<^sub>A
     work_assn N Di Li Fc Fn Si Ki Bi Doi Pa"
  unfolding paths_assn_def work_assn_def store_any_def
    code.store_assn_def
  by sep_auto

subsection \<open>Final correctness\<close>

text \<open>The imperative algorithm computes the matching and the number of phases of the functional
  algorithm @{term Hopcroft_Karp_run}. The caller gives the mate map with the empty matching, the
  input (the left vertices and the neighbourhoods), an empty stack, the other data structures and
  a path store of at least \<open>\<lfloor>3/2 \<cdot> card (L \<union> R)\<rfloor>\<close> entries, with arbitrary content. The
  proof interprets the imperative top loop with the rules above.\<close>

theorem \<^marker>\<open>provenance ai_human\<close> hopcroft_karp_imp_rule:
  assumes N: "card (L \<union> R) + card (L \<union> R) div 2 \<le> N" and xs: "length xs = N"
  shows "<mate_assn mate_empty Mi * data_assn Di Li Fc Fn Si Ki Bi Doi * Pa \<mapsto>\<^sub>a xs>
         code.hopcroft_karp_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa
         <\<lambda>c. mate_assn (current_matching Hopcroft_Karp_run) Mi *
              data_assn Di Li Fc Fn Si Ki Bi Doi * store_any N Pa *
              \<up>(c = phases Hopcroft_Karp_run)>"
proof-
  interpret lp: Hopcroft_Karp_Loop_imp G L R mate_empty aug.augment_impl
    "aug.invar_matching G" aug.\<M> hk_phase "\<lambda>Mi. code.phase_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa"
    "code.paths_is_empty_imp Pa" "\<lambda>Mi. code.augment_path_imp Mi Pa" mate_assn
    "work_assn N Di Li Fc Fn Si Ki Bi Doi Pa" "paths_assn N Di Li Fc Fn Si Ki Bi Doi Pa"
  proof(unfold_locales, goal_cases)
    case (1 M Mi)
    thus ?case
      by (rule phase_work_rule[OF _ N])
  next
    case (2 ps Psi)
    show ?case
      by (rule paths_is_empty_rule)
  next
    case (3 M Mi p ps Psi)
    thus ?case
      by (rule augment_first_rule)
  next
    case (4 Psi)
    show ?case
      by (rule paths_empty_work)
  qed
  have run: "Hopcroft_Karp_run = loop.Hopcroft_Karp_Loop_run"
    by (rule loop.Hopcroft_Karp_Loop_run_impl_same)
  show ?thesis
    unfolding code.hopcroft_karp_imp_def run
    using lp.hk_run_imp_rule[of Mi]
    by (rule ht_cons[rotated 2]) (sep_auto simp: work_assn_def store_any_def xs)+
qed

text \<open>The imperative algorithm computes a maximum cardinality matching of the graph, and it
  returns the number of phases, which is at most \<open>2 * \<surd>n\<close> for the \<open>n\<close> vertices of the two
  sides (@{thm Hopcroft_Karp_phases}).\<close>

theorem \<^marker>\<open>provenance ai_human\<close> hopcroft_karp_imp_correct:
  assumes "card (L \<union> R) + card (L \<union> R) div 2 \<le> N" "length xs = N"
  shows "<mate_assn mate_empty Mi * data_assn Di Li Fc Fn Si Ki Bi Doi * Pa \<mapsto>\<^sub>a xs>
         code.hopcroft_karp_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa
         <\<lambda>c. \<exists>\<^sub>AM. mate_assn M Mi * data_assn Di Li Fc Fn Si Ki Bi Doi * store_any N Pa *
                   \<up>(aug.invar_matching G M \<and> max_card_matching G (aug.\<M> M) \<and>
                     c \<le> 2 * floor_sqrt (card (L \<union> R)))>"
  using Hopcroft_Karp_correct Hopcroft_Karp_phases
  by (sep_auto heap: hopcroft_karp_imp_rule[OF assms])

end

end
