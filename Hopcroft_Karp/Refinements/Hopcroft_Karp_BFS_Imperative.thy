theory Hopcroft_Karp_BFS_Imperative
  imports Hopcroft_Karp.Hopcroft_Karp_BFS Data_Structures.Fixed_Univ_Map_Specs_Imp
    Data_Structures.Iterable_Set_Specs_Imp Data_Structures.Fixed_Univ_Set_Iterate_Imp
begin

provenance ai

section \<open>Imperative Refinement of the Breadth-First Search of a Phase\<close>

text \<open>The breadth-first search of @{locale Hopcroft_Karp_BFS} is refined to Imperative HOL. As in
  the refinement of the path search of the Hungarian method, a code locale fixes the imperative
  operations, only by their types, and defines the programs; a proof locale combines the
  functional locale with the specifications of the imperative operations, i.e.\ their Hoare
  triples.

  \<^emph>\<open>The programs do not allocate.\<close> The distance map is updated in place, and the frontiers live
  in two buffers that belong to the caller. A buffer is emptied in place when it is reused.

  \<^item> The frontiers keep the generic type of the functional search. An imperative frontier
    (\<open>frontier_imp\<close> below) refines a functional one and is iterated in an order
    @{term front_lst} of it, as the left vertices are iterated in an order @{term lst} of their
    set. The folds of the functional search over a frontier follow this order. An array with a
    fill pointer implements this, with the list of the vertices pushed so far as the functional
    frontier.
  \<^item> The distances are stored as natural numbers, as they are; the sentinel @{term dinf}
    stands for \<open>\<infinity>\<close> (@{term dist_dec}). The sentinel must exceed every distance
    that the search stores: the proof locale assumes that it is larger than the number of
    vertices, e.g.\ \<open>n + 1\<close> for the vertices \<open>{..<n}\<close>. An array filled with the
    sentinel holds the map with all distances \<open>\<infinity>\<close>.
  \<^item> The neighbourhoods are folded over by an imperative fold (@{locale indexed_set_fold_imp}),
    and the left vertices are iterated in an order @{term lst} of their set
    (@{locale fixed_univ_set_iterate_imp}), as in the Hungarian method.\<close>

subsection \<open>Distances with a sentinel\<close>

text \<open>The distances stored with the sentinel @{term dinf} for \<open>\<infinity>\<close>.\<close>

definition \<^marker>\<open>provenance ai_human\<close> dist_dec :: "nat \<Rightarrow> nat \<Rightarrow> enat" where
  "dist_dec dinf x = (if x = dinf then \<infinity> else enat x)"

lemma dist_dec_simps[simp]:
  "dist_dec dinf dinf = \<infinity>" "x \<noteq> dinf \<Longrightarrow> dist_dec dinf x = enat x"
  "dist_dec dinf x = \<infinity> \<longleftrightarrow> x = dinf"
  by (simp_all add: dist_dec_def)

subsection \<open>Folds by iterators\<close>

text \<open>A fold by an iterator over a data structure, which is initialised from its handle.\<close>

definition it_fold_imp ::
  "('si \<Rightarrow> 'it Heap) \<Rightarrow> ('it \<Rightarrow> bool Heap) \<Rightarrow> ('it \<Rightarrow> ('a \<times> 'it) Heap) \<Rightarrow> 'si \<Rightarrow>
   ('a \<Rightarrow> 'c \<Rightarrow> 'c Heap) \<Rightarrow> 'c \<Rightarrow> 'c Heap" where
  "it_fold_imp it_init has_next next Si f c = do { it \<leftarrow> it_init Si; iter_fold has_next next f it c }"

text \<open>The steps of a fold over a list @{term xs} may rely on the elements already visited: a step
  only has to be correct for the result of the fold over a prefix.\<close>

lemma fold_pre_prefix:
  "xs = ws0 @ zs \<Longrightarrow>
     fold_pre (\<lambda>x b. \<exists>ws vs. xs = ws @ x # vs \<and> b = foldl g b0 ws) g (foldl g b0 ws0) zs"
proof(induction zs arbitrary: ws0)
  case (Cons z zs)
  have "fold_pre (\<lambda>x b. \<exists>ws vs. xs = ws @ x # vs \<and> b = foldl g b0 ws) g
          (foldl g b0 (ws0 @ [z])) zs"
    using Cons.prems
    by (intro Cons.IH) simp
  thus ?case
    using Cons.prems
    by auto
qed simp

lemma iter_fold_prefix_rule:
  assumes "\<And>xs it. <I xs it> has_next it <\<lambda>r. I xs it * \<up>(r \<longleftrightarrow> xs \<noteq> [])>"
      and "\<And>x xs it. <I (x # xs) it> next it <\<lambda>(y, it'). I xs it' * \<up>(y = x)>"
      and "\<And>it. I [] it \<Longrightarrow>\<^sub>A Q"
      and "\<And>ws v vs c. xs = ws @ v # vs \<Longrightarrow> <A (foldl g b ws) c> f v c <A (foldl g b (ws @ [v]))>"
    shows "<I xs it * A b c> iter_fold has_next next f it c <\<lambda>c'. Q * A (foldl g b xs) c'>"
proof(rule iter_fold_rule_gen[OF assms(1-3)])
  show "fold_pre (\<lambda>x b'. \<exists>ws vs. xs = ws @ x # vs \<and> b' = foldl g b ws) g b xs"
    using fold_pre_prefix[of xs "[]" xs g b]
    by simp
next
  fix x b' c
  assume "\<exists>ws vs. xs = ws @ x # vs \<and> b' = foldl g b ws"
  then obtain ws vs where "xs = ws @ x # vs" "b' = foldl g b ws"
    by blast
  thus "<A b' c> f x c <A (g b' x)>"
    using assms(4)[of ws x vs c]
    by simp
qed

lemma (in fixed_univ_set_iterate_imp) it_fold_imp_rule:
  assumes "set_invar S"
    "\<And>ws v vs c. lst (set_abstract S) = ws @ v # vs \<Longrightarrow>
       <A (foldl g b ws) c> f v c <A (foldl g b (ws @ [v]))>"
  shows "<set_assn S Si * A b c> it_fold_imp it_init it_has_next it_next Si f c
         <\<lambda>c'. set_assn S Si * A (foldl g b (lst (set_abstract S))) c'>"
  unfolding it_fold_imp_def
  by (sep_auto heap: it_init_rule[OF assms(1)] iter_fold_prefix_rule[where
        I = "\<lambda>xs it. set_assn S Si * is_it (set_abstract S) Si xs it" and A = A and g = g
        and b = b and f = f,
        OF it_has_next_rule it_next_rule quit_iteration assms(2)])

subsection \<open>Imperative frontiers\<close>

text \<open>An imperative frontier refines a functional frontier of a generic type, with the invariant
  @{term front_invar}, the abstraction @{term front_set}, the empty frontier and the push of a
  vertex over the universe @{term front_U} that is not in it yet. It can be emptied in place, and
  it is iterated in the order @{term front_lst}, a list of the vertices of the frontier. The
  iterator assertion @{term front_is_it} is indexed by the elements that remain to be visited, as
  in @{locale fixed_univ_set_iterate_imp}.\<close>

locale \<^marker>\<open>provenance ai_human\<close> frontier_imp =
  fixes front_U :: "'v set"
    and front_invar :: "'fset \<Rightarrow> bool"
    and front_set :: "'fset \<Rightarrow> 'v set"
    and front_empty :: 'fset
    and front_push :: "'v \<Rightarrow> 'fset \<Rightarrow> 'fset"
    and front_is_empty :: "'fset \<Rightarrow> bool"
    and front_lst :: "'fset \<Rightarrow> 'v list"
    and front_assn :: "'fset \<Rightarrow> 'fi \<Rightarrow> assn"
    and front_clear_imp :: "'fi \<Rightarrow> unit Heap"
    and front_push_imp :: "'fi \<Rightarrow> 'v \<Rightarrow> unit Heap"
    and front_is_empty_imp :: "'fi \<Rightarrow> bool Heap"
    and front_is_it :: "'fset \<Rightarrow> 'fi \<Rightarrow> 'v list \<Rightarrow> 'fit \<Rightarrow> assn"
    and front_it_init :: "'fi \<Rightarrow> 'fit Heap"
    and front_it_has_next :: "'fit \<Rightarrow> bool Heap"
    and front_it_next :: "'fit \<Rightarrow> ('v \<times> 'fit) Heap"
  assumes front_lst_set: "\<And>F. front_invar F \<Longrightarrow> set (front_lst F) = front_set F"
    and front_lst_distinct: "\<And>F. front_invar F \<Longrightarrow> distinct (front_lst F)"
    and front_clear_rule[sep_heap_rules]:
      "<front_assn F Fi> front_clear_imp Fi <\<lambda>_. front_assn front_empty Fi>"
    and front_push_rule[sep_heap_rules]:
      "\<lbrakk>front_invar F; x \<in> front_U; x \<notin> front_set F\<rbrakk> \<Longrightarrow>
       <front_assn F Fi> front_push_imp Fi x <\<lambda>_. front_assn (front_push x F) Fi>"
    and front_is_empty_rule[sep_heap_rules]:
      "front_invar F \<Longrightarrow>
       <front_assn F Fi> front_is_empty_imp Fi <\<lambda>r. front_assn F Fi * \<up>(r \<longleftrightarrow> front_is_empty F)>"
    and front_it_init_rule[sep_heap_rules]:
      "front_invar F \<Longrightarrow>
       <front_assn F Fi> front_it_init Fi
       <\<lambda>it. front_assn F Fi * front_is_it F Fi (front_lst F) it>"
    and front_it_next_rule[sep_heap_rules]:
      "<front_assn F Fi * front_is_it F Fi (x # xs) it> front_it_next it
       <\<lambda>(y, it'). front_assn F Fi * front_is_it F Fi xs it' * \<up>(y = x)>"
    and front_it_has_next_rule[sep_heap_rules]:
      "<front_assn F Fi * front_is_it F Fi xs it> front_it_has_next it
       <\<lambda>r. front_assn F Fi * front_is_it F Fi xs it * \<up>(r \<longleftrightarrow> xs \<noteq> [])>"
    and front_quit_iteration:
      "front_assn F Fi * front_is_it F Fi xs it \<Longrightarrow>\<^sub>A front_assn F Fi"
begin

lemma front_fold_imp_rule:
  assumes "front_invar F"
    "\<And>ws v vs c. front_lst F = ws @ v # vs \<Longrightarrow>
       <A (foldl g b ws) c> f v c <A (foldl g b (ws @ [v]))>"
  shows "<front_assn F Fi * A b c> it_fold_imp front_it_init front_it_has_next front_it_next Fi f c
         <\<lambda>c'. front_assn F Fi * A (foldl g b (front_lst F)) c'>"
  unfolding it_fold_imp_def
  by (sep_auto heap: front_it_init_rule[OF assms(1)] iter_fold_prefix_rule[where
        I = "\<lambda>xs it. front_assn F Fi * front_is_it F Fi xs it" and A = A and g = g
        and b = b and f = f,
        OF front_it_has_next_rule front_it_next_rule front_quit_iteration assms(2)])

text \<open>A frontier whose content does not matter.\<close>

definition "front_any Fi = (\<exists>\<^sub>AF. front_assn F Fi)"

end

subsection \<open>The programs\<close>

text \<open>The matched half-step reads the frontier @{term Fc} and builds the next one in the buffer
  @{term Fn}; it returns whether a free right vertex was found. The unmatched half-step reads
  @{term Fc}, builds the next frontier in @{term Fn} and stores the distance @{term x} of
  the vertices that it discovers. The loop keeps the frontier of the right vertices in the
  buffer @{term Fc}, and uses the buffer @{term Fn} for the left vertices in between. It returns
  the level of the free right vertices that it found, if any; the distances are left in the
  map.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_BFS_imp_code =
  fixes nil :: "'v::heap" and dinf :: nat
    and mate_get_imp :: "'mi \<Rightarrow> 'v \<Rightarrow> 'v Heap"
    and dist_get_imp :: "'di \<Rightarrow> 'v \<Rightarrow> nat Heap"
    and dist_upd_imp :: "'di \<Rightarrow> 'v \<Rightarrow> nat \<Rightarrow> unit Heap"
    and adj_fold_imp :: "'ai \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> unit \<Rightarrow> unit Heap) \<Rightarrow> unit \<Rightarrow> unit Heap"
    and front_clear_imp :: "'fi \<Rightarrow> unit Heap"
    and front_push_imp :: "'fi \<Rightarrow> 'v \<Rightarrow> unit Heap"
    and front_is_empty_imp :: "'fi \<Rightarrow> bool Heap"
    and front_it_init :: "'fi \<Rightarrow> 'fit Heap"
    and front_it_has_next :: "'fit \<Rightarrow> bool Heap"
    and front_it_next :: "'fit \<Rightarrow> ('v \<times> 'fit) Heap"
    and left_it_init :: "'li \<Rightarrow> 'lit Heap"
    and left_it_has_next :: "'lit \<Rightarrow> bool Heap"
    and left_it_next :: "'lit \<Rightarrow> ('v \<times> 'lit) Heap"
begin

abbreviation "front_fold_imp \<equiv> it_fold_imp front_it_init front_it_has_next front_it_next"

definition \<^marker>\<open>provenance ai_human\<close> "match_step_imp Mi Fn r found = do {
   m \<leftarrow> mate_get_imp Mi r;
   if m = nil then return True else do { front_push_imp Fn m; return found } }"

definition \<^marker>\<open>provenance ai_human\<close> "right_step_imp Mi Fc Fn = do {
   front_clear_imp Fn;
   front_fold_imp Fc (match_step_imp Mi Fn) False }"

definition \<^marker>\<open>provenance ai_human\<close> "set_dists_imp Di Fi x = front_fold_imp Fi (\<lambda>v _. dist_upd_imp Di v x) ()"

definition \<^marker>\<open>provenance ai_human\<close> "discover_imp Di Fn x r (u::unit) = do {
   dr \<leftarrow> dist_get_imp Di r;
   if dr = dinf then do { front_push_imp Fn r; dist_upd_imp Di r x } else return () }"

definition \<^marker>\<open>provenance ai_human\<close> "left_step_imp Ai Di Fc Fn x = do {
   front_clear_imp Fn;
   front_fold_imp Fc (\<lambda>l _. adj_fold_imp Ai l (discover_imp Di Fn x) ()) () }"

partial_function \<^marker>\<open>provenance ai_human\<close> (heap) bfs_loop_imp ::
  "'ai \<Rightarrow> 'mi \<Rightarrow> 'di \<Rightarrow> 'fi \<Rightarrow> 'fi \<Rightarrow> nat \<Rightarrow> nat option Heap" where
  "bfs_loop_imp Ai Mi Di Fc Fn k = do {
     e \<leftarrow> front_is_empty_imp Fc;
     if e then return None
     else do {
       found \<leftarrow> right_step_imp Mi Fc Fn;
       if found then return (Some k)
       else do {
         set_dists_imp Di Fn (Suc k);
         left_step_imp Ai Di Fn Fc (Suc (Suc k));
         bfs_loop_imp Ai Mi Di Fc Fn (Suc (Suc k)) } } }"

text \<open>The sources, i.e.\ the free left vertices, are pushed to a frontier by an iteration over the
  left vertices.\<close>

definition \<^marker>\<open>provenance ai_human\<close> "src_step_imp Mi F l (u::unit) = do {
   m \<leftarrow> mate_get_imp Mi l;
   if m = nil then front_push_imp F l else return () }"

definition \<^marker>\<open>provenance ai_human\<close> "sources_imp Li Mi F = do {
   front_clear_imp F;
   it_fold_imp left_it_init left_it_has_next left_it_next Li (src_step_imp Mi F) () }"

definition \<^marker>\<open>provenance ai_human\<close> "bfs_imp Li Ai Mi Di Fc Fn = do {
   sources_imp Li Mi Fn;
   set_dists_imp Di Fn 0;
   left_step_imp Ai Di Fn Fc 1;
   bfs_loop_imp Ai Mi Di Fc Fn 1 }"

end


subsection \<open>The proof locale\<close>

text \<open>As in the Hungarian method, the proof locale extends the proofs locale of the functional
  search, @{locale Hopcroft_Karp_BFS_thms}, with the specifications of the imperative operations:
  the mate function of the matching @{term M} is read by @{term mate_get_imp}; the distance map is
  an imperative fixed-universe map whose values are decoded by @{term "dist_dec dinf"}; the
  neighbourhoods are folded over imperatively; the left vertices are an imperative set that is
  iterated in an order @{term lst}; and the frontiers are imperative frontiers that are iterated
  in an order @{term front_lst}. The types of the functional data structures stay generic.

  The further assumptions are the bound on the distances, i.e.\ that the sentinel @{term dinf}
  exceeds the number of vertices, and that the folds of the functional search follow the orders
  of the imperative iterations.\<close>

locale \<^marker>\<open>provenance ai_human\<close> Hopcroft_Karp_BFS_imp =
  Hopcroft_Karp_BFS_thms where nil = nil +
  dist: fixed_univ_map_imp where K = dist_K and fixed_univ_map_invar = dist_invar
    and fixed_univ_map_upd = dist_upd and fixed_univ_map_lookup = dist_lookup
    and fixed_univ_map_val = "dist_dec dinf" and fixed_univ_map_assn = dist_assn
    and fixed_univ_map_upd_imp = dist_upd_imp and fixed_univ_map_lookup_imp = dist_get_imp +
  adj: indexed_set_fold_imp where idx_invar = nbs_invar and idx_abstract = nbs_abstract
    and K = nbs_K and idx_fold = nbs_fold and idx_assn = adj_assn and idx_fold_imp = adj_fold_imp +
  left: fixed_univ_set_iterate_imp where U = vset_U and set_invar = vset_invar
    and set_abstract = vset_to_set and set_assn = vset_assn and lst = lst and is_it = left_is_it
    and it_init = left_it_init and it_has_next = left_it_has_next and it_next = left_it_next +
  front: frontier_imp front_U front_invar front_set front_empty front_push front_is_empty
    front_lst front_assn front_clear_imp front_push_imp front_is_empty_imp front_is_it
    front_it_init front_it_has_next front_it_next +
  code: Hopcroft_Karp_BFS_imp_code nil dinf mate_get_imp dist_get_imp dist_upd_imp adj_fold_imp
    front_clear_imp front_push_imp front_is_empty_imp front_it_init front_it_has_next
    front_it_next left_it_init left_it_has_next left_it_next
  for nil :: "'v::heap" and dinf and dist_assn dist_upd_imp dist_get_imp adj_assn adj_fold_imp
    and vset_U vset_assn lst left_is_it left_it_init left_it_has_next left_it_next
    and front_lst front_assn front_clear_imp front_push_imp front_is_empty_imp front_is_it
    and front_it_init front_it_has_next front_it_next mate_get_imp +
  fixes mate_assn
  assumes mate_get_rule:
      "v \<in> mate_K \<Longrightarrow> <mate_assn M Mi> mate_get_imp Mi v <\<lambda>r. mate_assn M Mi * \<up>(r = mate_get M v)>"
    and finite_right: "finite R"
    and dinf_bound: "card (L \<union> R) < dinf"
    and vset_iterate_src_lst:
      "\<And>V f init. vset_invar V \<Longrightarrow> vset_iterate_src f init V = foldl f init (lst (vset_to_set V))"
    and front_iterate_rs_lst:
      "\<And>F f init. front_invar F \<Longrightarrow> front_iterate_rs f init F = foldl f init (front_lst F)"
    and front_iterate_dm_lst:
      "\<And>F f init. front_invar F \<Longrightarrow> front_iterate_dm f init F = foldl f init (front_lst F)"
    and front_iterate_ls_lst:
      "\<And>F f init. front_invar F \<Longrightarrow> front_iterate_ls f init F = foldl f init (front_lst F)"
begin

subsubsection \<open>The bound on the distances\<close>

text \<open>Every finite alternating distance is smaller than the number of vertices, hence smaller
  than the sentinel.\<close>

lemma alt_dist_less_card:
  assumes "alt_dist v = enat k"
  shows "k < card (L \<union> R)"
proof-
  have fin: "finite (L \<union> R)"
    using finite_left finite_right
    by simp
  have v: "v \<in> L \<union> R"
    using alt_dist_finite assms
    by simp
  show ?thesis
  proof(cases "v \<in> bfs_sources")
    case True
    hence "k = 0"
      using assms alt_dist_sources
      by (simp add: zero_enat_def)
    thus ?thesis
      using fin v
      by (auto simp: card_gt_0_iff)
  next
    case False
    hence d: "distance_set alt_graph bfs_sources v = enat k"
      using assms
      by (simp add: alt_dist_def)
    hence "bfs_sources \<noteq> {}"
      by (intro finite_dist_nempty[of alt_graph _ v]) simp
    then obtain s where "s \<in> bfs_sources"
      by blast
    then obtain u where u: "distance_set alt_graph bfs_sources v = distance alt_graph u v"
      using distance_set_wit[of s bfs_sources alt_graph v]
      by blast
    have "finite (dVs alt_graph)"
      using alt_graph_vertices fin finite_subset
      by blast
    hence "k < card (dVs alt_graph)"
      using distance_less_vert_card[of alt_graph u v] d u
      by (simp add: finite_vertices_iff)
    moreover have "card (dVs alt_graph) \<le> card (L \<union> R)"
      by (rule card_mono[OF fin alt_graph_vertices])
    ultimately show ?thesis
      by simp
  qed
qed

subsubsection \<open>Basic operations\<close>

lemma mate_rule:
  "v \<in> L \<union> R \<Longrightarrow> <mate_assn M Mi> mate_get_imp Mi v <\<lambda>r. mate_assn M Mi * \<up>(r = mate v)>"
  using mate_get_rule input_props_vertices(4)
  by blast

lemma front_push_rule':
  "\<lbrakk>front_invar F; x \<in> L \<union> R; x \<notin> front_set F\<rbrakk> \<Longrightarrow>
   <front_assn F Fi> front_push_imp Fi x <\<lambda>_. front_assn (front_push x F) Fi>"
  using front.front_push_rule input_props_vertices(5)
  by blast

lemma front_lst_props:
  "front_invar F \<Longrightarrow> set (front_lst F) = front_set F"
  "front_invar F \<Longrightarrow> distinct (front_lst F)"
  by (rule front.front_lst_set front.front_lst_distinct; assumption)+

subsubsection \<open>The matched half-step\<close>

lemma match_step_cases:
  "free_vertex r \<Longrightarrow> match_step (ls, found) r = (ls, True)"
  "\<not> free_vertex r \<Longrightarrow> match_step (ls, found) r = (front_push (mate r) ls, found)"
  by (simp_all add: match_step_def)

lemma \<^marker>\<open>provenance ai_human\<close> match_step_imp_rule:
  assumes "r \<in> R" "front_invar (fst acc)" "\<not> free_vertex r \<Longrightarrow> mate r \<notin> front_set (fst acc)"
  shows "<mate_assn M Mi * front_assn (fst acc) Fn * \<up>(c = snd acc)> code.match_step_imp Mi Fn r c
         <\<lambda>c'. mate_assn M Mi * front_assn (fst (match_step acc r)) Fn *
              \<up>(c' = snd (match_step acc r))>"
proof-
  obtain ls found where acc: "acc = (ls, found)"
    by fastforce
  show ?thesis
  proof(cases "free_vertex r")
    case True
    hence "mate r = nil"
      by (simp add: free_vertex_def)
    thus ?thesis
      using assms(1)
      unfolding code.match_step_imp_def acc
      by (sep_auto heap: mate_rule simp: match_step_cases(1)[OF True])
  next
    case False
    have m: "mate r \<noteq> nil" "front_invar ls" "mate r \<in> front_U" "mate r \<notin> front_set ls"
      using assms mate_props(5)[OF assms(1) False] False input_props_vertices(5)[of "mate r"]
      by (simp_all add: acc free_vertex_def)
    thus ?thesis
      using assms(1)
      unfolding code.match_step_imp_def acc
      by (sep_auto heap: mate_rule simp: match_step_cases(2)[OF False])
  qed
qed

lemma \<^marker>\<open>provenance ai_human\<close> right_step_imp_rule:
  assumes "front_invar rs" "front_set rs \<subseteq> R"
  shows "<mate_assn M Mi * front_assn rs Fc * front_assn F Fn> code.right_step_imp Mi Fc Fn
         <\<lambda>r. mate_assn M Mi * front_assn rs Fc * front_assn (fst (right_step rs)) Fn *
              \<up>(r = snd (right_step rs))>"
proof-
  define A where
    "A = (\<lambda>acc (c::bool). mate_assn M Mi * front_assn (fst acc) Fn * \<up>(c = snd acc))"
  have step: "<A (foldl match_step (front_empty, False) ws) c> code.match_step_imp Mi Fn v c
              <A (foldl match_step (front_empty, False) (ws @ [v]))>"
    if "front_lst rs = ws @ v # vs" for ws v vs c
  proof-
    have sets: "set ws \<subseteq> R" "distinct ws" "v \<in> R" "v \<notin> set ws"
      using assms front_lst_props[OF assms(1)] that
      by auto
    note inv = match_step_foldl[OF front_empty_props(1) sets(1,2), of False]
    have "mate v \<notin> front_set (fst (foldl match_step (front_empty, False) ws))"
      if "\<not> free_vertex v"
    proof
      assume "mate v \<in> front_set (fst (foldl match_step (front_empty, False) ws))"
      then obtain r where r: "r \<in> set ws" "\<not> free_vertex r" "mate v = mate r"
        using inv
        by auto
      hence "mate (mate v) = mate (mate r)"
        by simp
      hence "v = r"
        using mate_props(1)[OF that] mate_props(1)[OF r(2)]
        by simp
      thus False
        using r(1) sets(4)
        by simp
    qed
    thus ?thesis
      using match_step_imp_rule[of v "foldl match_step (front_empty, False) ws"] inv sets(3)
      by (simp add: A_def)
  qed
  have fold: "<front_assn rs Fc * (mate_assn M Mi * front_assn front_empty Fn)>
                code.front_fold_imp Fc (code.match_step_imp Mi Fn) False
              <\<lambda>c'. front_assn rs Fc * A (right_step rs) c'>"
    using front.front_fold_imp_rule[where F = rs and A = A and g = match_step
            and b = "(front_empty, False)" and f = "code.match_step_imp Mi Fn" and Fi = Fc
            and c = False, OF assms(1) step]
    by (simp add: A_def right_step_def front_iterate_rs_lst[OF assms(1)])
  show ?thesis
    unfolding code.right_step_imp_def
    by (sep_auto heap: fold simp: A_def)
qed

subsubsection \<open>Setting distances\<close>

lemma \<^marker>\<open>provenance ai_human\<close> set_dists_imp_rule:
  assumes "dist_invar dm" "front_invar vs" "front_set vs \<subseteq> dist_K"
  shows "<front_assn vs Fi * dist_assn dm Di> code.set_dists_imp Di Fi x
         <\<lambda>_. front_assn vs Fi * dist_assn (set_dists vs (dist_dec dinf x) dm) Di>"
proof-
  define g where "g = (\<lambda>dm v. dist_upd dm v (dist_dec dinf x))"
  define A where "A = (\<lambda>dm' (u::unit). dist_assn dm' Di * \<up>(dist_invar dm'))"
  have step: "<A (foldl g dm ws) c> (\<lambda>v _. dist_upd_imp Di v x) v c <A (foldl g dm (ws @ [v]))>"
    if "front_lst vs = ws @ v # vs'" for ws v vs' c
  proof-
    have "set ws \<subseteq> dist_K" "v \<in> dist_K"
      using assms(3) front_lst_props(1)[OF assms(2)] that
      by auto
    hence "dist_invar (foldl g dm ws)" "dist_invar (dist_upd (foldl g dm ws) v (dist_dec dinf x))"
      using set_dists_foldl[OF assms(1), of ws "dist_dec dinf x"] dist_map.fixed_univ_map_upd_invar
      by (simp_all add: g_def)
    thus ?thesis
      using \<open>v \<in> dist_K\<close>
      by (sep_auto heap: dist.fixed_univ_map_upd_rule simp: A_def g_def)
  qed
  show ?thesis
    using front.front_fold_imp_rule[where F = vs and A = A and g = g and b = dm
            and f = "\<lambda>v _. dist_upd_imp Di v x" and Fi = Fi and c = "()", OF assms(2) step] assms(1)
    unfolding code.set_dists_imp_def
    by (sep_auto simp: A_def g_def set_dists_def front_iterate_dm_lst[OF assms(2)])
qed

subsubsection \<open>The unmatched half-step\<close>

lemma discover_cases:
  "dist_lookup dm r = \<infinity> \<Longrightarrow>
     discover d r (rs, dm) = (front_push r rs, dist_upd dm r (enat (Suc d)))"
  "dist_lookup dm r \<noteq> \<infinity> \<Longrightarrow> discover d r (rs, dm) = (rs, dm)"
  by (auto simp: discover_def)

lemma \<^marker>\<open>provenance ai_human\<close> discover_imp_rule:
  assumes "discover_inv d base acc" "y \<in> R" "dist_dec dinf x = enat (Suc d)"
  shows "<front_assn (fst acc) Fn * dist_assn (snd acc) Di> code.discover_imp Di Fn x y u
         <\<lambda>_. front_assn (fst (discover d y acc)) Fn * dist_assn (snd (discover d y acc)) Di>"
proof-
  obtain rs dm where acc: "acc = (rs, dm)"
    by fastforce
  have y: "y \<in> dist_K" "dist_invar dm" "front_invar rs" "y \<in> front_U"
    using assms(1,2) input_props_vertices(2,5)
    by (auto simp: discover_inv_def acc)
  show ?thesis
  proof(cases "dist_lookup dm y = \<infinity>")
    case True
    have "y \<notin> front_set rs"
    proof
      assume "y \<in> front_set rs"
      hence "dist_lookup dm y = enat (Suc d)"
        using assms(1,2)
        by (auto simp: discover_inv_def acc)
      thus False
        using True
        by (simp del: eSuc_enat[symmetric])
    qed
    thus ?thesis
      using y True assms(3)
      unfolding code.discover_imp_def acc
      by (sep_auto heap: dist.fixed_univ_map_lookup_rule dist.fixed_univ_map_upd_rule
                   simp: discover_cases(1)[OF True])
  next
    case False
    thus ?thesis
      using y
      unfolding code.discover_imp_def acc
      by (sep_auto heap: dist.fixed_univ_map_lookup_rule simp: discover_cases(2)[OF False])
  qed
qed

lemma \<^marker>\<open>provenance ai_human\<close> left_step_imp_rule:
  assumes "dist_invar dm" "front_invar ls" "front_set ls \<subseteq> L"
    "front_set ls \<noteq> {} \<Longrightarrow> dist_dec dinf x = enat (Suc d)"
  shows "<adj_assn adj Ai * dist_assn dm Di * front_assn ls Fc * front_assn F Fn>
         code.left_step_imp Ai Di Fc Fn x
         <\<lambda>_. adj_assn adj Ai * dist_assn (snd (left_step ls dm d)) Di * front_assn ls Fc *
              front_assn (fst (left_step ls dm d)) Fn>"
proof-
  define B where "B = (\<lambda>acc (u::unit). front_assn (fst acc) Fn * dist_assn (snd acc) Di *
                                        \<up>(discover_inv d (dist_lookup dm) acc))"
  define g where "g = (\<lambda>acc l. nbs_fold adj l (discover d) acc)"
  have dstep: "<B acc u> code.discover_imp Di Fn x y u <\<lambda>r. B (discover d y acc) r>"
    if "y \<in> R" "dist_dec dinf x = enat (Suc d)" for acc u y
  proof(cases "discover_inv d (dist_lookup dm) acc")
    case True
    thus ?thesis
      using discover_props(1)[OF True that(1)]
      by (sep_auto heap: discover_imp_rule[OF True that] simp: B_def)
  qed (sep_auto simp: B_def)
  have inner: "<adj_assn adj Ai * B acc u> adj_fold_imp Ai l (code.discover_imp Di Fn x) u
               <\<lambda>r. adj_assn adj Ai * B (nbs_fold adj l (discover d) acc) r>"
    if "l \<in> L" "dist_dec dinf x = enat (Suc d)" for l acc u
    using that
    by (intro adj.idx_fold_rule[OF input_props(1) input_props_vertices(1)] dstep) auto
  have init: "discover_inv d (dist_lookup dm) (front_empty, dm)"
    using assms(1)
    by (simp add: discover_inv_def)
  have step: "<adj_assn adj Ai * B (foldl g (front_empty, dm) ws) c>
                (\<lambda>l _. adj_fold_imp Ai l (code.discover_imp Di Fn x) ()) v c
              <\<lambda>r. adj_assn adj Ai * B (foldl g (front_empty, dm) (ws @ [v])) r>"
    if "front_lst ls = ws @ v # vs" for ws v vs c
  proof-
    have "v \<in> front_set ls"
      using front_lst_props(1)[OF assms(2)] that
      by auto
    hence "v \<in> L" "dist_dec dinf x = enat (Suc d)"
      using assms(3,4)
      by auto
    thus ?thesis
      using inner[of v "foldl g (front_empty, dm) ws" "()"]
      by (simp add: B_def g_def)
  qed
  show ?thesis
    using front.front_fold_imp_rule[where F = ls and A = "\<lambda>acc c. adj_assn adj Ai * B acc c"
            and g = g and b = "(front_empty, dm)"
            and f = "\<lambda>l _. adj_fold_imp Ai l (code.discover_imp Di Fn x) ()"
            and Fi = Fc and c = "()", OF assms(2) step] init
    unfolding code.left_step_imp_def
    by (sep_auto simp: B_def g_def left_step_def front_iterate_ls_lst[OF assms(2)])
qed

subsubsection \<open>The loop\<close>

abbreviation "front_any \<equiv> front.front_any"

text \<open>The facts that the imperative steps of a call need.\<close>

lemma call_1_imp_props:
  assumes "Hopcroft_Karp_BFS_call_1_conds s" "invar_1 s" "invar_dists s" "invar_frontier s"
  defines "ls \<equiv> fst (right_step (frontier s))"
  defines "dm \<equiv> set_dists ls (enat (Suc (level s))) (dists s)"
  shows "front_invar (frontier s)" "front_set (frontier s) \<subseteq> R" "\<not> snd (right_step (frontier s))"
    "dist_invar (dists s)" "front_invar ls" "front_set ls \<subseteq> L" "front_set ls \<subseteq> dist_K"
    "dist_invar dm"
    "Hopcroft_Karp_BFS_upd1 s =
       s \<lparr>frontier := fst (left_step ls dm (Suc (level s))),
          dists := snd (left_step ls dm (Suc (level s))), level := Suc (Suc (level s))\<rparr>"
    "Suc (Suc (level s)) < dinf"
    "\<not> front_is_empty (frontier s)"
proof-
  show rs: "front_invar (frontier s)" "front_set (frontier s) \<subseteq> R"
    "\<not> snd (right_step (frontier s))" "dist_invar (dists s)" "\<not> front_is_empty (frontier s)"
    using assms(1,2)
    by (auto simp: invar_1_def Hopcroft_Karp_BFS_call_1_conds_def)
  have "front_set (frontier s) = {v. alt_dist v = enat (level s)}"
    using assms(4)
    by (simp add: invar_frontier_def)
  note ls = right_level_step[OF rs(2) this rs(3) rs(1)]
  show ls': "front_invar ls" "front_set ls \<subseteq> L"
    using ls
    by (simp_all add: ls_def)
  thus "front_set ls \<subseteq> dist_K"
    using input_props_vertices(2)
    by blast
  thus "dist_invar dm"
    using set_dists_props(1)[OF rs(4) ls'(1)]
    by (simp add: dm_def)
  show "Hopcroft_Karp_BFS_upd1 s =
       s \<lparr>frontier := fst (left_step ls dm (Suc (level s))),
          dists := snd (left_step ls dm (Suc (level s))), level := Suc (Suc (level s))\<rparr>"
    by (simp add: Hopcroft_Karp_BFS_upd1_def Let_def ls_def dm_def)
  text \<open>The next level is not empty, so it is below the number of vertices.\<close>
  obtain r where r: "r \<in> front_set (frontier s)"
    using rs(1,5) front_is_empty
    by blast
  hence "\<not> free_vertex r"
    using right_step_props(2)[OF rs(1,2)] rs(3)
    by blast
  hence "mate r \<in> front_set ls"
    using right_step_props(1)[OF rs(1,2)] r
    by (auto simp: ls_def)
  hence "alt_dist (mate r) = enat (Suc (level s))"
    using ls(1)
    by (simp add: ls_def)
  hence "Suc (level s) < card (L \<union> R)"
    by (rule alt_dist_less_card)
  thus "Suc (Suc (level s)) < dinf"
    using dinf_bound
    by simp
qed

lemma \<^marker>\<open>provenance ai_human\<close> bfs_loop_imp_rule:
  assumes "Hopcroft_Karp_BFS_dom s" "invar_1 s" "invar_dists s" "invar_frontier s"
    "free_level s = None"
  shows "<adj_assn adj Ai * mate_assn M Mi * dist_assn (dists s) Di * front_assn (frontier s) Fc *
          front_any Fn>
         code.bfs_loop_imp Ai Mi Di Fc Fn (level s)
         <\<lambda>r. adj_assn adj Ai * mate_assn M Mi * dist_assn (dists (Hopcroft_Karp_BFS s)) Di *
              front_any Fc * front_any Fn * \<up>(r = free_level (Hopcroft_Karp_BFS s))>"
  using assms(2-)
proof(induction arbitrary: Fc Fn rule: Hopcroft_Karp_BFS_induct[OF assms(1)])
  case (1 s)
  have fi: "front_invar (frontier s)" "front_set (frontier s) \<subseteq> R"
    using 1(3)
    by (simp_all add: invar_1_def)
  show ?case
  proof(rule Hopcroft_Karp_BFS_cases[of s])
    assume ret: "Hopcroft_Karp_BFS_ret_1_conds s"
    hence "front_is_empty (frontier s)" "Hopcroft_Karp_BFS s = s"
      using Hopcroft_Karp_BFS_simps(2)[OF 1(1)]
      by (auto simp: Hopcroft_Karp_BFS_ret_1_conds_def)
    thus ?thesis
      using 1(6)
      by (subst code.bfs_loop_imp.simps)
         (sep_auto heap: front.front_is_empty_rule[OF fi(1)] simp: front.front_any_def)
  next
    assume ret: "Hopcroft_Karp_BFS_ret_2_conds s"
    hence ne: "\<not> front_is_empty (frontier s)" "snd (right_step (frontier s))"
      "Hopcroft_Karp_BFS s = s \<lparr>free_level := Some (level s)\<rparr>"
      using Hopcroft_Karp_BFS_simps(3)[OF 1(1)]
      by (auto simp: Hopcroft_Karp_BFS_ret_2_conds_def Hopcroft_Karp_BFS_ret2_def)
    note rs = right_step_imp_rule[OF fi]
    show ?thesis
      using ne
      by (subst code.bfs_loop_imp.simps)
         (sep_auto heap: front.front_is_empty_rule[OF fi(1)] rs simp: front.front_any_def)
  next
    assume call: "Hopcroft_Karp_BFS_call_1_conds s"
    define ls where "ls = fst (right_step (frontier s))"
    define dm where "dm = set_dists ls (enat (Suc (level s))) (dists s)"
    note props = call_1_imp_props[OF call 1(3-5), folded ls_def dm_def]
    have res: "Hopcroft_Karp_BFS s = Hopcroft_Karp_BFS (Hopcroft_Karp_BFS_upd1 s)"
      using Hopcroft_Karp_BFS_simps(1)[OF 1(1) call] .
    have fl: "free_level (Hopcroft_Karp_BFS_upd1 s) = None"
      using 1(6)
      by (simp add: props(9))
    note IH = 1(2)[OF call invar_1_holds_upd1[OF call 1(3-5)] invar_dists_holds_upd1[OF call 1(3-5)]
                     invar_frontier_holds_upd1[OF call 1(3-5)] fl, unfolded props(9), simplified]
    have IH': "<adj_assn adj Ai * mate_assn M Mi * dist_assn (snd (left_step ls dm (Suc (level s)))) Di *
                front_assn (fst (left_step ls dm (Suc (level s)))) Fc * front_assn ls Fn>
               code.bfs_loop_imp Ai Mi Di Fc Fn (Suc (Suc (level s)))
               <\<lambda>r. adj_assn adj Ai * mate_assn M Mi * dist_assn (dists (Hopcroft_Karp_BFS s)) Di *
                    front_any Fc * front_any Fn * \<up>(r = free_level (Hopcroft_Karp_BFS s))>"
      unfolding res props(9)
      by (rule ht_cons_pre[OF _ IH]) (sep_auto simp: front.front_any_def)
    note rs = right_step_imp_rule[OF props(1,2), folded ls_def]
    have x: "dist_dec dinf (Suc (level s)) = enat (Suc (level s))"
      "dist_dec dinf (Suc (Suc (level s))) = enat (Suc (Suc (level s)))"
      using props(10)
      by simp_all
    note sd = set_dists_imp_rule[OF props(4,5,7), of Fn Di "Suc (level s)", unfolded x(1),
                                 folded dm_def]
    note lstep = left_step_imp_rule[OF props(8,5,6) x(2)]
    show ?thesis
      using props(3,11)
      apply(subst code.bfs_loop_imp.simps)
      apply(sep_auto heap: front.front_is_empty_rule[OF fi(1)] rs
                     simp: front.front_any_def ls_def[symmetric])
      apply(sep_auto heap: sd)
      apply(sep_auto heap: lstep)
      by (sep_auto heap: IH' simp: front.front_any_def)
  qed
qed

subsubsection \<open>The sources\<close>

lemma src_step_cases:
  "free_vertex l \<Longrightarrow> src_step F l = front_push l F" "\<not> free_vertex l \<Longrightarrow> src_step F l = F"
  by (simp_all add: src_step_def)

lemma \<^marker>\<open>provenance ai_human\<close> sources_imp_rule:
  "<vset_assn left_vertices Li * mate_assn M Mi * front_assn F Fi> code.sources_imp Li Mi Fi
   <\<lambda>_. vset_assn left_vertices Li * mate_assn M Mi * front_assn bfs_sources_set Fi>"
proof-
  define A where "A = (\<lambda>F' (u::unit). mate_assn M Mi * front_assn F' Fi)"
  have lst: "distinct (lst L)" "set (lst L) = L"
    using left.lst_distinct left.lst_set finite_left
    by auto
  have step: "<A (foldl src_step front_empty ws) c> code.src_step_imp Mi Fi v c
              <A (foldl src_step front_empty (ws @ [v]))>"
    if "lst (vset_to_set left_vertices) = ws @ v # vs" for ws v vs c
  proof-
    have sets: "distinct ws" "set ws \<subseteq> L" "v \<in> L" "v \<notin> set ws"
      using lst that
      by auto
    have ws: "front_invar (foldl src_step front_empty ws)"
      "v \<notin> front_set (foldl src_step front_empty ws)"
      using src_step_foldl[OF front_empty_props(1) sets(1,2)] sets(4)
      by auto
    have "v \<in> L \<union> R"
      using sets(3)
      by simp
    thus ?thesis
      unfolding code.src_step_imp_def
      by (cases "free_vertex v")
         (sep_auto heap: mate_rule front_push_rule'[OF ws(1) _ ws(2)]
                   simp: A_def src_step_cases free_vertex_def)+
  qed
  show ?thesis
    using left.it_fold_imp_rule[where S = left_vertices and A = A and g = src_step
            and b = front_empty and f = "code.src_step_imp Mi Fi" and Si = Li and c = "()",
            OF input_props_graph(2) step]
    unfolding code.sources_imp_def
    by (sep_auto simp: A_def bfs_sources_set_def vset_iterate_src_lst)
qed

subsubsection \<open>The search\<close>

theorem \<^marker>\<open>provenance ai_human\<close> bfs_imp_rule:
  "<vset_assn left_vertices Li * adj_assn adj Ai * mate_assn M Mi * dist_assn dist_init Di *
    front_any Fc * front_any Fn>
   code.bfs_imp Li Ai Mi Di Fc Fn
   <\<lambda>r. vset_assn left_vertices Li * adj_assn adj Ai * mate_assn M Mi *
        dist_assn (dists Hopcroft_Karp_BFS_run) Di * front_any Fc * front_any Fn *
        \<up>(r = free_level Hopcroft_Karp_BFS_run)>"
proof-
  define srcs where "srcs = bfs_sources_set"
  define dm where "dm = set_dists srcs 0 dist_init"
  have srcs: "front_invar srcs" "front_set srcs \<subseteq> L" "front_set srcs \<subseteq> dist_K"
    using bfs_sources_set(1,2) bfs_sources_left input_props_vertices(2)
    by (auto simp: srcs_def)
  have dm: "dist_invar dm"
    using set_dists_props(1)[OF input_props(4) srcs(1,3)]
    by (simp add: dm_def)
  have init: "initial_state =
    \<lparr>frontier = fst (left_step srcs dm 0), dists = snd (left_step srcs dm 0), level = 1,
     free_level = None\<rparr>"
    by (simp add: initial_state_def Let_def srcs_def dm_def)
  have lvl: "level initial_state = Suc 0"
    by (simp add: init)
  have loop: "<adj_assn adj Ai * mate_assn M Mi * dist_assn (snd (left_step srcs dm 0)) Di *
               front_assn (fst (left_step srcs dm 0)) Fc * front_assn srcs Fn>
              code.bfs_loop_imp Ai Mi Di Fc Fn (Suc 0)
              <\<lambda>r. adj_assn adj Ai * mate_assn M Mi *
                   dist_assn (dists (Hopcroft_Karp_BFS initial_state)) Di *
                   front_any Fc * front_any Fn *
                   \<up>(r = free_level (Hopcroft_Karp_BFS initial_state))>"
    using bfs_loop_imp_rule[OF initial_state_props(6,1-3,5), of Ai Mi Di Fc Fn, unfolded lvl]
    by (rule ht_cons_pre[rotated]) (sep_auto simp: init front.front_any_def)
  have zero: "dist_dec dinf 0 = 0"
    using dinf_bound
    by (simp add: zero_enat_def)
  note sd = set_dists_imp_rule[OF input_props(4) srcs(1,3), of Fn Di 0, unfolded zero,
                               folded dm_def]
  have one: "dist_dec dinf (Suc 0) = enat (Suc 0)" if ne: "front_set srcs \<noteq> {}"
  proof-
    obtain l where "l \<in> L"
      using ne srcs(2)
      by blast
    hence "0 < card (L \<union> R)"
      using finite_left finite_right
      by (auto simp: card_gt_0_iff)
    thus ?thesis
      using dinf_bound
      by simp
  qed
  note lstep = left_step_imp_rule[OF dm srcs(1,2) one]
  show ?thesis
    unfolding code.bfs_imp_def Hopcroft_Karp_BFS_run_def
    apply(sep_auto heap: sources_imp_rule simp: front.front_any_def srcs_def[symmetric])
    apply(sep_auto heap: sd)
    apply(sep_auto heap: lstep)
    by (sep_auto heap: loop simp: front.front_any_def)
qed

end

end
