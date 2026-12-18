theory Hopcroft_Karp_Phase_Imperative
  imports Hopcroft_Karp.Hopcroft_Karp Hopcroft_Karp_BFS_Imperative Hopcroft_Karp_DFS_Imperative
    Hopcroft_Karp_Layered_Cursors_Imperative
begin

provenance ai

section \<open>Imperative Refinement of a Phase of the Hopcroft-Karp Algorithm\<close>

text \<open>The phase of the theory @{theory Hopcroft_Karp.Hopcroft_Karp}, i.e.\ the phase of
  @{locale Hopcroft_Karp_Phase} with the iterators of @{locale Layered_Cursors}, refined to
  Imperative HOL. It composes the imperative breadth-first search, the imperative iterators over
  the layered graph and the imperative depth-first search.

  \<^item> The distances are reset in place, and the breadth-first search computes them.
  \<^item> If it finds a free right vertex, the seen set is cleared and the iterators are built in
    place, and a depth-first search is run from every root that is not seen yet. The roots are
    the sources of the breadth-first search, recomputed into one of its buffers.
  \<^item> A search that finds a path leaves it on the stack. The path is moved into the path store
    by popping the stack, which also empties it for the next search.

  \<^emph>\<open>The path store.\<close> The paths are stored in an array @{term Pa} that belongs to the caller,
  each followed by the sentinel @{term nil}. The store is filled from the end: a new path is
  written in front of the paths found before. Reading the store from the fill position on gives
  the paths in the order of the functional phase, which adds every new path at the front of its
  list. The vertices of a path are popped from the stack top first, i.e.\ written from the end of
  the path to its start, so each vertex is written once and no reversal is needed. The paths are
  pairwise disjoint and have at least two vertices, a root and a target, so an array of one and a
  half times the number of vertices suffices.

  As for the parts, a code locale fixes the imperative operations and defines the programs, and a
  proof locale relates them to the functional phase for one matching @{term M}, as the proof
  locales of the parts do for their functional counterparts.\<close>

subsection \<open>Data structures with arbitrary content\<close>

text \<open>A phase resets the distances, the seen set, the base cursors, the done set and the
  frontiers before it uses them, so it takes them with arbitrary content, of which only the
  invariant holds. These assertions are defined in the contexts of the specifications, as the
  frontier with arbitrary content (@{const frontier_imp.front_any}).\<close>

context fixed_univ_map_basic_imp
begin

definition "fixed_univ_map_any Ai =
  (\<exists>\<^sub>AA. fixed_univ_map_assn A Ai * \<up>(fixed_univ_map_invar A))"

end

context fixed_univ_set_basic_imp
begin

definition "fixed_univ_set_any Si =
  (\<exists>\<^sub>AS. fixed_univ_set_assn S Si * \<up>(fixed_univ_set_invar S))"

end

context indexed_set_cursor_imp
begin

definition "idx_any Ci = (\<exists>\<^sub>AC. idx_assn C Ci * \<up>(idx_invar C))"

end

subsection \<open>The programs\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_imp_code =
  bfs: Hopcroft_Karp_BFS_imp_code nil dinf mate_get_imp dist_get_imp dist_upd_imp adj_fold_imp
    front_clear_imp front_push_imp front_is_empty_imp front_it_init front_it_has_next
    front_it_next left_it_init left_it_has_next left_it_next +
  lcc: Layered_Cursors_imp_code nil dinf mate_get_imp dist_get_imp vset_isin_imp base_has_imp
    base_current_imp base_move_imp base_reset_imp done_isin_imp done_insert_imp done_clear_imp
    left_it_init left_it_has_next left_it_next
  for nil :: "'v::heap" and dinf :: nat
    and mate_get_imp :: "'mi \<Rightarrow> 'v \<Rightarrow> 'v Heap"
    and dist_get_imp :: "'di \<Rightarrow> 'v \<Rightarrow> nat Heap"
    and dist_upd_imp
    and adj_fold_imp :: "'bi \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> unit \<Rightarrow> unit Heap) \<Rightarrow> unit \<Rightarrow> unit Heap"
    and front_clear_imp :: "'fi \<Rightarrow> unit Heap"
    and front_push_imp front_is_empty_imp front_it_init front_it_has_next front_it_next
    and left_it_init :: "'li \<Rightarrow> 'lit Heap"
    and left_it_has_next left_it_next vset_isin_imp
    and base_has_imp :: "'bi \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and base_current_imp base_move_imp base_reset_imp
    and done_isin_imp :: "'doi \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and done_insert_imp done_clear_imp +
  fixes dist_clear_imp :: "'di \<Rightarrow> unit Heap"
    and seen_isin_imp :: "'si \<Rightarrow> 'v \<Rightarrow> bool Heap"
    and seen_insert_imp :: "'v \<Rightarrow> 'si \<Rightarrow> unit Heap"
    and seen_clear_imp :: "'si \<Rightarrow> unit Heap"
    and stack_is_empty_imp :: "'ki \<Rightarrow> bool Heap"
    and stack_top_imp :: "'ki \<Rightarrow> 'v Heap"
    and stack_push_imp :: "'ki \<Rightarrow> 'v \<Rightarrow> unit Heap"
    and stack_pop_imp :: "'ki \<Rightarrow> unit Heap"
begin

text \<open>The depth-first search on the iterators over the layered graph.\<close>

sublocale \<^marker>\<open>provenance ai_human\<close> dfs: Hopcroft_Karp_DFS_imp_code lcc.lc_target_imp lcc.lc_has_imp lcc.lc_current_imp
  lcc.lc_move_imp seen_isin_imp seen_insert_imp stack_is_empty_imp stack_top_imp stack_push_imp
  stack_pop_imp .

text \<open>Moving the content of the stack into the store, top first, in front of position
  @{term i}.\<close>

partial_function \<^marker>\<open>provenance ai_human\<close> (heap) copy_stack_imp :: "'ki \<Rightarrow> 'v array \<Rightarrow> nat \<Rightarrow> nat Heap" where
  "copy_stack_imp Ki Pa i = do {
     e \<leftarrow> stack_is_empty_imp Ki;
     if e then return i
     else do {
       v \<leftarrow> stack_top_imp Ki;
       stack_pop_imp Ki;
       _ \<leftarrow> Array.upd (i - 1) v Pa;
       copy_stack_imp Ki Pa (i - 1) } }"

definition \<^marker>\<open>provenance ai_human\<close> "store_path_imp Ki Pa pe = do {
   _ \<leftarrow> Array.upd (pe - 1) nil Pa;
   copy_stack_imp Ki Pa (pe - 1) }"

text \<open>One step of the searches: a search from the root @{term r}, unless it is seen already.
  The store is filled down to position @{term pe}.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "search_step_imp Ci Si Ki Pa r pe = do {
   s \<leftarrow> seen_isin_imp Si r;
   if s then return pe
   else do {
     f \<leftarrow> dfs.dfs_imp r Ci Si Ki;
     if f then store_path_imp Ki Pa pe else return pe } }"

text \<open>The phase. It returns the position from which on the store holds the paths.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "phase_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa = do {
   dist_clear_imp Di;
   fl \<leftarrow> bfs.bfs_imp Li Bi Mi Di Fc Fn;
   n \<leftarrow> Array.len Pa;
   (case fl of
      None \<Rightarrow> return n
    | Some k \<Rightarrow> do {
        seen_clear_imp Si;
        lcc.lc_init_imp (Mi, Di, Li, Bi, Doi);
        bfs.sources_imp Li Mi Fn;
        bfs.front_fold_imp Fn (search_step_imp (Mi, Di, Li, Bi, Doi) Si Ki Pa) n }) }"

text \<open>The store of capacity @{term N} holds the paths @{term ps} from position @{term pe} on,
  each followed by @{term nil}.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "store_assn N ps Pa pe =
  (\<exists>\<^sub>Axs. Pa \<mapsto>\<^sub>a xs *
          \<up>(length xs = N \<and> pe \<le> N \<and> drop pe xs = concat (map (\<lambda>p. p @ [nil]) ps)))"

end

subsection \<open>The proof locale\<close>

text \<open>As in the Hungarian method, the proof locale extends the proofs locale of the functional
  algorithm, @{locale Hopcroft_Karp_thms}, whose data structures keep their generic types, with
  the specifications of the imperative data structures:
  \<^item> the mate map of the matching @{term M}, which is only read;
  \<^item> the independent base cursors over the neighbourhoods of the left vertices
    (@{locale indexed_set_cursor_imp}), which can be reset to @{term base_init}. The breadth-first
    search folds over the same imperative collection, whatever the state of its cursors: the
    fold @{term adj_fold_imp} on the base cursors refines the fold over the neighbourhoods
    @{term adj} (\<open>base_fold_rule\<close>). So one imperative collection, e.g.\ one CSR, serves
    both searches;
  \<^item> the distances, a fixed-universe map with the sentinel @{term dinf} for \<open>\<infinity>\<close>, which can be
    reset to @{term dist_init};
  \<^item> the left vertices, a fixed-universe set that is iterated in the order @{term lst};
  \<^item> the seen set and the done set, fixed-universe sets that can be cleared;
  \<^item> the stack of the depth-first search, and the frontiers of the breadth-first search, which
    are iterated in the order @{term front_lst} (@{locale frontier_imp}).

  The further assumptions are the invariant of @{term M}, that the folds of the functional
  algorithm follow the orders of the imperative iterations, and the bounds on the sentinel and on
  the capacity of the stack. The functional phase for @{term M} is obtained from
  @{locale Hopcroft_Karp_thms}: it instantiates the functional phase with the iterators of the
  layered graph (@{thm [source] Hopcroft_Karp_thms.phase_thms}), and it defines the result
  @{term Hopcroft_Karp.hk_phase} of the phase that the top loop uses.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_Phase_imp =
  Hopcroft_Karp_thms where nil = nil +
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
  code: Hopcroft_Karp_Phase_imp_code nil dinf mate_get_imp dist_get_imp dist_upd_imp
    adj_fold_imp front_clear_imp front_push_imp front_is_empty_imp front_it_init front_it_has_next
    front_it_next left_it_init left_it_has_next left_it_next vset_isin_imp base_has_imp
    base_current_imp base_move_imp base_reset_imp done_isin_imp done_insert_imp done_clear_imp
    dist_clear_imp seen_isin_imp seen_insert_imp seen_clear_imp stack_is_empty_imp stack_top_imp
    stack_push_imp stack_pop_imp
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
    and front_it_init front_it_has_next front_it_next base_reset_imp mate_get_imp +
  fixes M and mate_assn
  assumes M_invar: "aug.invar_matching G M"
    and mate_get_rule:
      "v \<in> mate_K \<Longrightarrow> <mate_assn M Mi> mate_get_imp Mi v <\<lambda>r. mate_assn M Mi * \<up>(r = mate_get M v)>"
    and vset_iterate_src_lst:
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


subsection \<open>The path store\<close>

abbreviation "store_assn \<equiv> code.store_assn"

lemma length_store:
  "length (concat (map (\<lambda>p. p @ [nil]) ps)) = sum_list (map length ps) + length ps"
  by (induction ps) auto

lemma store_used:
  "drop pe xs = concat (map (\<lambda>p. p @ [nil]) ps) \<Longrightarrow>
     length xs - pe = sum_list (map length ps) + length ps"
proof-
  assume "drop pe xs = concat (map (\<lambda>p. p @ [nil]) ps)"
  hence "length (drop pe xs) = sum_list (map length ps) + length ps"
    using length_store[of ps]
    by simp
  thus ?thesis
    by simp
qed

lemma drop_upd:
  "i < length xs \<Longrightarrow> drop i (list_update xs (i) v) = v # drop (Suc i) xs"
  using Cons_nth_drop_Suc[of i "list_update xs i v"]
  by simp

lemma drop_upd_prev:
  "\<lbrakk>0 < i; i \<le> length xs\<rbrakk> \<Longrightarrow> drop (i - Suc 0) (list_update xs (i - Suc 0) v) = v # drop i xs"
  using drop_upd[of "i - Suc 0" xs v]
  by simp

lemma \<^marker>\<open>provenance ai_human\<close> copy_stack_imp_rule:
  "\<lbrakk>length st \<le> i; i \<le> length xs\<rbrakk> \<Longrightarrow>
   <stk.stack_list_assn st Ki * Pa \<mapsto>\<^sub>a xs> code.copy_stack_imp Ki Pa i
   <\<lambda>i'. stk.stack_list_assn [] Ki * Pa \<mapsto>\<^sub>a (take (i - length st) xs @ rev st @ drop i xs) *
        \<up>(i' = i - length st)>"
proof(induction st arbitrary: i xs)
  case Nil
  thus ?case
    by (subst code.copy_stack_imp.simps) (sep_auto heap: stk.stack_is_empty_list_rule)
next
  case (Cons v st)
  have i: "0 < i" "i - 1 \<le> length (list_update xs (i - 1) v)" "length st \<le> i - 1"
    using Cons.prems
    by auto
  have xs': "take (i - 1 - length st) (list_update xs (i - 1) v) @ rev st @
               drop (i - 1) (list_update xs (i - 1) v) =
             take (i - length (v # st)) xs @ rev (v # st) @ drop i xs"
    using i Cons.prems(2)
    by (simp add: drop_upd_prev list_update_beyond)
  note IH = Cons.IH[OF i(3,2), unfolded xs']
  show ?case
    using i(1) Cons.prems(2)
    by (subst code.copy_stack_imp.simps)
       (sep_auto heap: stk.stack_is_empty_list_rule stk.stack_top_list_rule
                       stk.stack_pop_list_rule IH)
qed

lemma \<^marker>\<open>provenance ai_human\<close> store_path_imp_rule:
  assumes "length st + 1 \<le> pe"
  shows "<stk.stack_list_assn st Ki * store_assn N ps Pa pe> code.store_path_imp Ki Pa pe
         <\<lambda>pe'. stk.stack_list_assn [] Ki * store_assn N (rev st # ps) Pa pe' *
               \<up>(pe' = pe - length st - 1)>"
proof-
  have rule: "<stk.stack_list_assn st Ki * Pa \<mapsto>\<^sub>a xs> code.store_path_imp Ki Pa pe
              <\<lambda>pe'. stk.stack_list_assn [] Ki * store_assn N (rev st # ps) Pa pe' *
                    \<up>(pe' = pe - length st - 1)>"
    if xs: "length xs = N" "pe \<le> N" "drop pe xs = concat (map (\<lambda>p. p @ [nil]) ps)" for xs
  proof-
    have i: "length st \<le> pe - 1" "pe - 1 \<le> length (list_update xs (pe - 1) nil)" "0 < pe"
      using assms xs
      by auto
    define ys where "ys = take (pe - 1 - length st) (list_update xs (pe - 1) nil) @ rev st @
                            drop (pe - 1) (list_update xs (pe - 1) nil)"
    have lc: "length (concat (map (\<lambda>p. p @ [nil]) ps)) = N - pe"
      using arg_cong[OF xs(3), of length] xs(1)
      by simp
    have ys: "length ys = N" "pe - Suc (length st) \<le> N"
      "drop (pe - Suc (length st)) ys = rev st @ nil # concat (map (\<lambda>p. p @ [nil]) ps)"
      using i xs lc
      by (simp_all add: ys_def drop_upd_prev)
    have run: "<stk.stack_list_assn st Ki * Pa \<mapsto>\<^sub>a xs> code.store_path_imp Ki Pa pe
               <\<lambda>pe'. stk.stack_list_assn [] Ki * Pa \<mapsto>\<^sub>a ys * \<up>(pe' = pe - length st - 1)>"
      unfolding code.store_path_imp_def ys_def
      using i(3)
      by (sep_auto heap: copy_stack_imp_rule[OF i(1,2)])
    show ?thesis
      using run
      by (rule ht_cons_post) (sep_auto simp: code.store_assn_def ys)
  qed
  show ?thesis
    unfolding code.store_assn_def[of N ps]
    by (sep_auto heap: rule)
qed

text \<open>The capacity of the path store uses @{thm sum_length_disjoint}: pairwise disjoint paths
  of distinct vertices of a finite set have at most as many vertices in total as the set.\<close>

end

subsection \<open>Abbreviations for the data structures with arbitrary content\<close>

text \<open>The data structures that a phase resets before it uses them, by the definitions in the
  contexts of their specifications.\<close>

context Hopcroft_Karp_Phase_imp
begin

abbreviation "dist_any \<equiv> dist.fixed_univ_map_any"

abbreviation "seen_any \<equiv> seen_imp.fixed_univ_set_any"

abbreviation "base_any \<equiv> base_imp.idx_any"

abbreviation "done_any \<equiv> done_imp.fixed_univ_set_any"

abbreviation "front_any \<equiv> front.front_any"

end

subsection \<open>The parts of the phase\<close>

text \<open>The functional phase for @{term M}, obtained from the functional algorithm as in
  @{thm [source] Hopcroft_Karp_thms.phase_thms}, and the imperative breadth-first search,
  iterators and depth-first search for it. The iterators and the depth-first search are those for
  the distances that the breadth-first search computes.\<close>

context Hopcroft_Karp_Phase_imp
begin

sublocale ph: Hopcroft_Karp_Phase_thms adj_invar adj_abstract adj_K adj_fold dist_K
    dist_invar dist_upd dist_lookup mate_K nil aug.invar_matching aug.\<M> mate_get front_U
    front_invar front_set front_empty front_push front_is_empty G L R front_iterate_rs
    front_iterate_dm front_iterate_ls vset_invar vset_to_set vset_iterate_src adj left_vertices M
    dist_init lcs.lc_invar lcs.lc_abstract lcs.lc_current lcs.lc_has lcs.lc_iterated
    lcs.lc_remaining lcs.lc_move K seen_invar seen_abstract seen_empty seen_insert seen_delete
    seen_isin U "layered_init M" front_iterate_search
  by (rule phase_thms[OF M_invar])

sublocale bi: Hopcroft_Karp_BFS_imp where mate_invar = aug.invar_matching
    and mate_matching = aug.\<M> and nbs_invar = adj_invar and nbs_abstract = adj_abstract
    and nbs_K = adj_K and nbs_fold = adj_fold and M = M
    and adj_assn = "\<lambda>a Bi. base_imp.idx_any Bi * \<up>(a = adj)"
proof(unfold_locales, goal_cases)
  case (1 C i acc_assn fi f Ci acc acci)
  show ?case
  proof(cases "C = adj")
    case True
    show ?thesis
      unfolding base_imp.idx_any_def True
      by (sep_auto heap: base_fold_rule[where acc_assn = acc_assn and fi = fi and f = f and l = i,
                                        OF _ 1(2) 1(3)[unfolded True]])
  qed sep_auto
qed (simp_all add: mate_get_rule axiom_props(2) dinf_bound vset_iterate_src_lst
                   front_iterate_rs_lst front_iterate_dm_lst front_iterate_ls_lst)

text \<open>The iterators over the layered graph of the phase, on the vertices of the graph.\<close>

lemma mate_closed_LR:
  assumes "v \<in> L \<union> R" "mate_get M v \<noteq> nil"
  shows "mate_get M v \<in> L \<union> R"
proof-
  have "\<not> ph.bfs.free_vertex v"
    using assms(2)
    by (simp add: ph.bfs.free_vertex_def)
  thus ?thesis
    using assms(1) ph.bfs.mate_props(4,5)[of v]
    by blast
qed

lemma nbs_closed_LR:
  assumes "v \<in> L \<union> R" "vset_isin left_vertices v"
  shows "base_abstract base_init v \<subseteq> L \<union> R"
proof
  fix r
  assume "r \<in> base_abstract base_init v"
  moreover have "v \<in> L"
    using assms(2) is_left_iff
    by simp
  ultimately have "{v, r} \<in> G"
    using axiom_props(9)
    by blast
  thus "r \<in> L \<union> R"
    using bipartite_edgeD(1)[OF _ axiom_props(1)] \<open>v \<in> L\<close>
    by blast
qed

text \<open>The distances of the phase are alternating distances or \<open>\<infinity>\<close> (by the correctness of the
  search), and every finite alternating distance is smaller than the number of vertices, hence
  its successor is not the sentinel. The iterators rely on this to test admissibility without
  comparing the distance of the neighbour with the sentinel.\<close>

lemma phase_dists_bound:
  assumes "v \<in> L \<union> R" "dist_lookup ph.phase_dists v = enat k"
  shows "Suc k \<noteq> dinf"
proof-
  have "ph.bfs.alt_dist v = enat k"
    using ph.bfs.Hopcroft_Karp_BFS_correct assms
    by (auto simp: ph.bfs.result_correct_def ph.bfs.dists_exact_def ph.phase_dists_def
                   ph.phase_bfs_state_run ph.bfs.Hopcroft_Karp_BFS_run_def
             split: option.splits if_splits)
  hence "k < card (L \<union> R)"
    by (rule bi.alt_dist_less_card)
  thus ?thesis
    using dinf_bound
    by simp
qed

sublocale ci: Layered_Cursors_imp where V = "L \<union> R" and dm = ph.phase_dists and M = M
proof(unfold_locales, goal_cases)
  case (1 v Mi)
  thus ?case
    using mate_get_rule axiom_props(12)
    by blast
next
  case (2 C Bi)
  thus ?case
    by (rule base_reset_rule)
next
  case 3
  show ?case
    by (rule axiom_props(8))
next
  case (4 v)
  thus ?case
    using axiom_props(10)
    by blast
next
  case 5
  show ?case
    by (rule ph.phase_dists_invar)
next
  case 6
  show ?case
    by (rule axiom_props(16))
next
  case 7
  show ?case
    by (rule axiom_props(13))
next
  case 8
  show ?case
    by (rule left_univ)
next
  case (9 v)
  thus ?case
    by (rule mate_closed_LR)
next
  case (10 v)
  thus ?case
    by (rule nbs_closed_LR)
next
  case 11
  show ?case
    by (rule axiom_props(3))
next
  case 12
  show ?case
    using axiom_props(4)
    by simp
next
  case 13
  show ?case
    using finite_left axiom_props(4)
    by simp
next
  case (14 v k)
  thus ?case
    by (rule phase_dists_bound)
qed

text \<open>The context and the iterators as seen by the depth-first search.\<close>

definition "dfs_ctx Ci = (case Ci of (Mi, Di, Li, Bi, Doi) \<Rightarrow> ci.ctx_assn Mi Di Li)"

definition "dfs_nbs_assn C Ci = ci.lc_assn C Ci * \<up>(ci.lc_for C)"

lemma dinf_pos: "dinf \<noteq> 0"
  using dinf_bound
  by auto

lemma dfs_target_rule:
  assumes "v \<in> L \<union> R"
  shows "<dfs_ctx Ci> code.lcc.lc_target_imp Ci v <\<lambda>r. dfs_ctx Ci * \<up>(r = ph.dfs.target v)>"
proof-
  obtain Mi Di Li Bi Doi where Ci: "Ci = (Mi, Di, Li, Bi, Doi)"
    by (cases Ci) auto
  show ?thesis
    using ci.lc_target_imp_rule[OF assms dinf_pos, of Mi Di Li Bi Doi]
    by (simp add: Ci dfs_ctx_def ph.lay.target_of_def ph.lay.free_vertex_def)
qed

lemma dfs_has_rule:
  assumes "lcs.lc_invar C" "v \<in> L \<union> R"
  shows "<dfs_ctx Ci * dfs_nbs_assn C Ci> code.lcc.lc_has_imp Ci v
         <\<lambda>r. dfs_ctx Ci * dfs_nbs_assn C Ci * \<up>(r = lcs.lc_has C v)>"
proof-
  obtain Mi Di Li Bi Doi where Ci: "Ci = (Mi, Di, Li, Bi, Doi)"
    by (cases Ci) auto
  show ?thesis
    unfolding Ci dfs_ctx_def dfs_nbs_assn_def
    by (sep_auto heap: ci.lc_has_imp_rule[OF assms(1) _ assms(2)])
qed

lemma dfs_current_rule:
  assumes "lcs.lc_invar C" "v \<in> L \<union> R" "lcs.lc_remaining C v \<noteq> {}"
  shows "<dfs_ctx Ci * dfs_nbs_assn C Ci> code.lcc.lc_current_imp Ci v
         <\<lambda>r. dfs_ctx Ci * dfs_nbs_assn C Ci * \<up>(r = lcs.lc_current C v)>"
proof-
  obtain Mi Di Li Bi Doi where Ci: "Ci = (Mi, Di, Li, Bi, Doi)"
    by (cases Ci) auto
  show ?thesis
    unfolding Ci dfs_ctx_def dfs_nbs_assn_def
    by (sep_auto heap: ci.lc_current_imp_rule[OF assms(1) _ assms(2,3)])
qed

lemma dfs_move_rule:
  assumes "lcs.lc_invar C" "v \<in> L \<union> R" "lcs.lc_remaining C v \<noteq> {}"
  shows "<dfs_ctx Ci * dfs_nbs_assn C Ci> code.lcc.lc_move_imp Ci v
         <\<lambda>_. dfs_ctx Ci * dfs_nbs_assn (lcs.lc_move C v) Ci>"
proof-
  obtain Mi Di Li Bi Doi where Ci: "Ci = (Mi, Di, Li, Bi, Doi)"
    by (cases Ci) auto
  show ?thesis
    unfolding Ci dfs_ctx_def dfs_nbs_assn_def
    by (sep_auto heap: ci.lc_move_imp_rule[OF assms(1) _ assms(2,3)]
                 simp: ci.lc_for_move[OF assms(1) _ assms(2,3)])
qed

text \<open>The depth-first search on these iterators.\<close>

sublocale di: Hopcroft_Karp_DFS_imp where mate_invar = aug.invar_matching
    and mate_matching = aug.\<M> and M = M and dists = ph.phase_dists
    and nbs_invar = lcs.lc_invar and nbs_abstract = lcs.lc_abstract
    and nbs_current = lcs.lc_current and nbs_has = lcs.lc_has and nbs_iterated = lcs.lc_iterated
    and nbs_remaining = lcs.lc_remaining and nbs_move = lcs.lc_move
    and target_imp = code.lcc.lc_target_imp and nbs_has_imp = code.lcc.lc_has_imp
    and nbs_current_imp = code.lcc.lc_current_imp and nbs_move_imp = code.lcc.lc_move_imp
    and ctx_assn = dfs_ctx and nbs_assn = dfs_nbs_assn
  by unfold_locales
     (fact ph.dfs.Hopcroft_Karp_DFS_axiom cap dfs_target_rule dfs_has_rule dfs_current_rule
           dfs_move_rule)+

subsection \<open>The searches\<close>

text \<open>The paths found by the searches are pairwise disjoint and in the vertices of the graph.
  Every path goes from a root to a target, which are distinct as the root has distance zero and the
  target has not. Hence every path has at least two vertices, and the paths with their separators
  fit into a store of one and a half times the number of vertices.\<close>

lemma successively_set:
  "\<lbrakk>p \<noteq> []; successively (\<lambda>u v. (u, v) \<in> E) p\<rbrakk> \<Longrightarrow> set p \<subseteq> insert (hd p) (dVs E)"
  by (induction p rule: induct_list012) auto

lemma two_length_le_sum_length:
  "\<forall>p\<in>set ps. 2 \<le> length p \<Longrightarrow> 2 * length ps \<le> sum_list (map length ps)"
  by (induction ps) auto

lemma phase_paths_props:
  assumes "ph.invar_phase_search ds (seen, cursors, paths)"
    and level: "free_level ph.phase_bfs_state = Some k"
  shows "\<And>p. p \<in> set paths \<Longrightarrow> set p \<subseteq> L \<union> R"
    "sum_list (map length paths) + length paths \<le> card (L \<union> R) + card (L \<union> R) div 2"
proof-
  have inv: "\<forall>p\<in>set paths. p \<noteq> [] \<and> hd p \<in> ph.bfs.bfs_sources \<and>
               ph.dfs.target (last p) \<and> distinct p \<and>
               successively (\<lambda>u v. (u, v) \<in> ph.dfs.layered_graph) p"
    "sorted_wrt (\<lambda>p q. set p \<inter> set q = {}) paths"
    using assms
    by (auto simp: ph.invar_phase_search_def)
  show sub: "set p \<subseteq> L \<union> R" if "p \<in> set paths" for p
    using inv(1) that successively_set[of p ph.dfs.layered_graph] ph.dfs.layered_graph_vertices
          ph.bfs.bfs_sources_left
    by blast
  have fin: "finite (L \<union> R)"
    using finite_left axiom_props(2)
    by simp
  have "sum_list (map length paths) \<le> card (L \<union> R)"
    using inv sub fin
    by (intro sum_length_disjoint) auto
  moreover have "2 * length paths \<le> sum_list (map length paths)"
  proof(intro two_length_le_sum_length ballI)
    fix p
    assume "p \<in> set paths"
    hence "length p = Suc k"
      using inv(1) ph.layered_path_augmenting(2)[OF level]
      by simp
    thus "2 \<le> length p"
      using ph.level_positive[OF level]
      by simp
  qed
  ultimately show
    "sum_list (map length paths) + length paths \<le> card (L \<union> R) + card (L \<union> R) div 2"
    by linarith
qed

text \<open>The data of the searches: the seen set, the iterators, the empty stack and the store, which
  is filled down to the position given by the paths found so far.\<close>

definition "step_assn acc Ci Si Ki Pa N pe = (case acc of (seen, cursors, paths) \<Rightarrow>
   seen_assn seen Si * dfs_nbs_assn cursors Ci * stk.stack_list_assn [] Ki *
   store_assn N paths Pa pe * \<up>(pe = N - (sum_list (map length paths) + length paths)))"

lemma \<^marker>\<open>provenance ai_human\<close> search_step_imp_rule:
  assumes "ph.invar_phase_search ws (seen, cursors, paths)" "r \<in> ph.bfs.bfs_sources"
    "card (L \<union> R) + card (L \<union> R) div 2 \<le> N"
    and level: "free_level ph.phase_bfs_state = Some k"
  defines "acc' \<equiv> ph.search_step ph.dfs.Hopcroft_Karp_DFS_run (seen, cursors, paths) r"
  shows "<dfs_ctx Ci * step_assn (seen, cursors, paths) Ci Si Ki Pa N pe>
         code.search_step_imp Ci Si Ki Pa r pe
         <\<lambda>pe'. dfs_ctx Ci * step_assn acc' Ci Si Ki Pa N pe'>"
proof-
  have inv: "ph.dfs.invar_search seen cursors"
    using assms(1)
    by (simp add: ph.invar_phase_search_def)
  hence seen: "seen_invar seen"
    by (simp add: ph.dfs.invar_search_def)
  have r: "r \<in> L \<union> R" "r \<in> U"
    using assms(2) ph.bfs.bfs_sources_left axiom_props(15)
    by blast+
  note next_inv = ph.search_step_invar[OF assms(1,2), folded acc'_def]
  show ?thesis
  proof(cases "r \<in> seen_abstract seen")
    case True
    hence "acc' = (seen, cursors, paths)"
      using seen
      by (simp add: acc'_def ph.search_step_def)
    thus ?thesis
      unfolding code.search_step_imp_def step_assn_def
      using True seen r(2)
      by sep_auto
  next
    case False
    define st where "st = ph.dfs.Hopcroft_Karp_DFS (ph.dfs.initial_state r seen cursors)"
    have acc': "acc' = (it_seen st, it_cursors st,
                        if it_stack st = [] then paths else rev (it_stack st) # paths)"
      using False seen
      by (simp add: acc'_def ph.search_step_def ph.dfs.Hopcroft_Karp_DFS_run_def st_def Let_def)
    note dfs = di.dfs_imp_rule[OF inv r(1) False, of Ci Si Ki, folded st_def]
    show ?thesis
    proof(cases "it_stack st = []")
      case True
      thus ?thesis
        unfolding code.search_step_imp_def step_assn_def acc'
        using False seen r(2)
        by (sep_auto heap: dfs simp: di.dfs_state_assn_def)
    next
      case ne: False
      have "sum_list (map length (rev (it_stack st) # paths)) + length (rev (it_stack st) # paths)
              \<le> card (L \<union> R) + card (L \<union> R) div 2"
        using phase_paths_props(2)[of "ws @ [r]" "it_seen st" "it_cursors st"
                                      "rev (it_stack st) # paths", OF _ level] next_inv ne
        by (simp add: acc')
      hence capa: "length (it_stack st) + 1 \<le> N - (sum_list (map length paths) + length paths)"
        using assms(3)
        by simp
      show ?thesis
        unfolding code.search_step_imp_def step_assn_def acc'
        using False seen r(2) ne
        by (sep_auto heap: dfs store_path_imp_rule[OF capa] simp: di.dfs_state_assn_def)
    qed
  qed
qed

text \<open>The searches from all roots, i.e.\ the sources of the breadth-first search, starting with
  an empty seen set, the iterators of the phase and no paths.\<close>

definition "search_init = (seen_empty, layered_init M ph.phase_dists, [])"

lemma \<^marker>\<open>provenance ai_human\<close> roots_fold_rule:
  assumes "card (L \<union> R) + card (L \<union> R) div 2 \<le> N"
    and level: "free_level ph.phase_bfs_state = Some k"
  shows "<front_assn ph.bfs.bfs_sources_set Fn *
          (dfs_ctx Ci * step_assn search_init Ci Si Ki Pa N N)>
         code.bfs.front_fold_imp Fn (code.search_step_imp Ci Si Ki Pa) N
         <\<lambda>pe. front_assn ph.bfs.bfs_sources_set Fn *
               (dfs_ctx Ci *
                step_assn (ph.phase_search ph.dfs.Hopcroft_Karp_DFS_run) Ci Si Ki Pa N pe)>"
proof-
  define g where "g = ph.search_step ph.dfs.Hopcroft_Karp_DFS_run"
  have step: "<dfs_ctx Ci * step_assn (foldl g search_init ws) Ci Si Ki Pa N c>
                code.search_step_imp Ci Si Ki Pa r c
              <\<lambda>c'. dfs_ctx Ci * step_assn (foldl g search_init (ws @ [r])) Ci Si Ki Pa N c'>"
    if "front_lst ph.bfs.bfs_sources_set = ws @ r # rs" for ws r rs c
  proof-
    have "set ws \<subseteq> ph.bfs.bfs_sources" "r \<in> ph.bfs.bfs_sources"
      using that ph.bfs.bfs_sources_set front.front_lst_set[of ph.bfs.bfs_sources_set]
      by auto
    hence inv: "ph.invar_phase_search ws (foldl g search_init ws)"
      using ph.phase_search_invar[OF ph.phase_search_invar_init, of ws]
      by (simp add: g_def search_init_def)
    obtain seen cursors paths where acc: "foldl g search_init ws = (seen, cursors, paths)"
      by (cases "foldl g search_init ws") auto
    show ?thesis
      using search_step_imp_rule[OF inv[unfolded acc] \<open>r \<in> ph.bfs.bfs_sources\<close> assms(1) level,
                                 of Ci Si Ki Pa c, folded g_def]
      by (simp add: acc)
  qed
  show ?thesis
    using front.front_fold_imp_rule[where F = ph.bfs.bfs_sources_set
            and A = "\<lambda>acc c. dfs_ctx Ci * step_assn acc Ci Si Ki Pa N c" and g = g
            and b = search_init
            and f = "code.search_step_imp Ci Si Ki Pa" and Fi = Fn and c = N,
            OF ph.bfs.bfs_sources_set(1) step]
    by (simp add: g_def ph.phase_search_def search_init_def
                  front_iterate_search_lst[OF ph.bfs.bfs_sources_set(1)])
qed

subsection \<open>The phase\<close>

lemma layered_init_lc:
  "layered_init M ph.phase_dists = lcs.lc_init ci.lc_base_init M ph.phase_dists"
  by (simp add: layered_init_def ci.lc_base_init_def vset_iterate_cur_lst)

lemma phase_dists_run: "dists ph.bfs.Hopcroft_Karp_BFS_run = ph.phase_dists"
  by (simp add: ph.phase_dists_def ph.phase_bfs_state_run)

lemma free_level_run: "free_level ph.bfs.Hopcroft_Karp_BFS_run = free_level ph.phase_bfs_state"
  by (simp add: ph.phase_bfs_state_run)

lemma hk_phase_run:
  "hk_phase M = (case free_level ph.phase_bfs_state of
                   None \<Rightarrow> [] | Some k \<Rightarrow> snd (snd (ph.phase_search ph.dfs.Hopcroft_Karp_DFS_run)))"
  by (simp only: hk_phase_def ph.Hopcroft_Karp_Phase_run_impl_def ph.phase_search_impl)

text \<open>After the searches, the seen set and the iterators satisfy their invariants.\<close>

lemma phase_search_final_invars:
  assumes "ph.phase_search ph.dfs.Hopcroft_Karp_DFS_run = (seen, cursors, paths)"
  shows "seen_invar seen" "base_invar (lc_base cursors)" "done_invar (lc_done cursors)"
proof-
  obtain rs where "ph.invar_phase_search rs (ph.phase_search ph.dfs.Hopcroft_Karp_DFS_run)"
    by (rule ph.phase_search_final)
  hence "seen_invar seen" "lcs.lc_invar cursors"
    using assms
    by (simp_all add: ph.invar_phase_search_def ph.dfs.invar_search_def)
  thus "seen_invar seen" "base_invar (lc_base cursors)" "done_invar (lc_done cursors)"
    using lcs.lc_invarD
    by blast+
qed

lemma store_empty: "length xs = N \<Longrightarrow> Pa \<mapsto>\<^sub>a xs \<Longrightarrow>\<^sub>A store_assn N [] Pa N"
  unfolding code.store_assn_def
  by (sep_auto intro: ent_ex_postI[where x = xs])

theorem \<^marker>\<open>provenance ai_human\<close> phase_imp_rule:
  assumes "length xs = N" "card (L \<union> R) + card (L \<union> R) div 2 \<le> N"
  shows "<mate_assn M Mi * dist_any Di * vset_assn left_vertices Li *
          front_any Fc * front_any Fn * seen_any Si * stk.stack_list_assn [] Ki * base_any Bi *
          done_any Doi * Pa \<mapsto>\<^sub>a xs>
         code.phase_imp Mi Di Li Fc Fn Si Ki Bi Doi Pa
         <\<lambda>pe. mate_assn M Mi * dist_any Di * vset_assn left_vertices Li *
               front_any Fc * front_any Fn * seen_any Si * stk.stack_list_assn [] Ki *
               base_any Bi * done_any Doi * store_assn N (hk_phase M) Pa pe>"
proof-
  note bfs = bi.bfs_imp_rule[of Li Bi Mi Di Fc Fn,
                             unfolded phase_dists_run free_level_run front.front_any_def
                               base_imp.idx_any_def,
                             simplified simp_thms pure_true mult_1_right]
  show ?thesis
  proof(cases "free_level ph.phase_bfs_state")
    case None
    hence nil: "hk_phase M = []"
      by (simp add: hk_phase_run)
    show ?thesis
      unfolding code.phase_imp_def nil dist.fixed_univ_map_any_def front.front_any_def
        base_imp.idx_any_def
      using None assms(1) ph.phase_dists_invar
      by (sep_auto heap: dist_clear.fixed_univ_map_clear_rule bfs simp: code.store_assn_def)
  next
    case (Some k)
    obtain seen' cursors' paths' where fin:
      "ph.phase_search ph.dfs.Hopcroft_Karp_DFS_run = (seen', cursors', paths')"
      by (cases "ph.phase_search ph.dfs.Hopcroft_Karp_DFS_run") auto
    have hk: "hk_phase M = paths'"
      using Some
      by (simp add: hk_phase_run fin)
    note invs = phase_search_final_invars[OF fin]
    have init: "ci.lc_for (lcs.lc_init ci.lc_base_init M ph.phase_dists)"
      by (rule ci.lc_init_props_imp(2))
    have fold: "<front_assn ph.bfs.bfs_sources_set Fn * mate_assn M Mi *
                 dist_assn ph.phase_dists Di * vset_assn left_vertices Li *
                 seen_assn seen_empty Si * ci.lc_assn (lcs.lc_init ci.lc_base_init M ph.phase_dists)
                   (Mi, Di, Li, Bi, Doi) * stk.stack_list_assn [] Ki * Pa \<mapsto>\<^sub>a xs>
                code.bfs.front_fold_imp Fn (code.search_step_imp (Mi, Di, Li, Bi, Doi) Si Ki Pa)
                  (length xs)
                <\<lambda>pe. front_assn ph.bfs.bfs_sources_set Fn * mate_assn M Mi *
                      dist_assn ph.phase_dists Di * vset_assn left_vertices Li *
                      seen_assn seen' Si * base_assn (lc_base cursors') Bi *
                      done_assn (lc_done cursors') Doi * stk.stack_list_assn [] Ki *
                      store_assn N paths' Pa pe>"
      using roots_fold_rule[OF assms(2) Some, of Fn "(Mi, Di, Li, Bi, Doi)" Si Ki Pa]
      unfolding fin search_init_def step_assn_def dfs_ctx_def dfs_nbs_assn_def layered_init_lc assms(1)
      by (rule ht_cons[rotated 2])
         (sep_auto simp: code.store_assn_def init assms(1) ci.ctx_assn_def ci.lc_assn_def)+
    show ?thesis
      unfolding code.phase_imp_def hk dist.fixed_univ_map_any_def front.front_any_def
        seen_imp.fixed_univ_set_any_def base_imp.idx_any_def done_imp.fixed_univ_set_any_def
      using Some assms(1) ph.phase_dists_invar invs
      apply(sep_auto heap: dist_clear.fixed_univ_map_clear_rule bfs)
      apply(sep_auto heap: ci.lc_init_imp_rule[unfolded ci.ctx_assn_def]
                     simp: ci.ctx_assn_def)
      apply(sep_auto heap: bi.sources_imp_rule)
      by (sep_auto heap: fold)
  qed
qed

end

end
