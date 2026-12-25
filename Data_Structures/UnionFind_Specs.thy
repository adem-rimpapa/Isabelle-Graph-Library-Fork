(*
  Author: Adem Rimpapa
*)

theory UnionFind_Specs
  imports Main AI_Provenance.Provenance
begin

provenance human

(* The Union-Find structure consists of a ground set/universe s and the union-find structure uf. It
abstracts to a set of sets, representing a partition of the universe.

The universe s is given in a form suitable for the implementation (of type 'i), e.g. a number n 
for the universe {0..<n}, and abstracts to the set s.
The initial union-find structure uf_init s is the partition of the universe set s into singletons. *)

locale UnionFind_Specs =
  fixes uf_invar :: "'u \<Rightarrow> 'i \<Rightarrow> bool"
  fixes set_of_sets :: "'u \<Rightarrow> 'a set set"
  fixes merge :: "'u \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'u"
  fixes in_same_set :: "'u \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  fixes uf_init :: "'i \<Rightarrow> 'u"
  fixes set :: "'i \<Rightarrow> 'a set"
  assumes set_of_sets_union: "uf_invar uf s \<Longrightarrow> \<Union> (set_of_sets uf) = set s"
  assumes set_of_sets_disjoint: "uf_invar uf s \<Longrightarrow> pairwise disjnt (set_of_sets uf)"
  assumes set_of_sets_nonempty: "uf_invar uf s \<Longrightarrow> {} \<notin> set_of_sets uf"
  assumes in_same_set_correct: "uf_invar uf s \<Longrightarrow> x \<in> set s \<Longrightarrow> y \<in> set s \<Longrightarrow>
    (in_same_set uf x y = (\<exists>A \<in> set_of_sets uf. x \<in> A \<and> y \<in> A))"
  assumes merge_invar: "uf_invar uf s \<Longrightarrow> x \<in> set s \<Longrightarrow> y \<in> set s \<Longrightarrow> uf_invar (merge uf x y) s"
  assumes merge_correct: "uf_invar uf s \<Longrightarrow> x \<in> A \<Longrightarrow> y \<in> B \<Longrightarrow> A \<in> set_of_sets uf \<Longrightarrow> B \<in> set_of_sets uf \<Longrightarrow>
    set_of_sets (merge uf x y) = (set_of_sets uf - {A, B}) \<union> {A \<union> B}"
  assumes uf_init_invar: "uf_invar (uf_init s) s"
  assumes uf_init_correct: "set_of_sets (uf_init s) = (\<lambda>x. {x}) ` set s"
begin

(* The number of sets: initially, there is one set for every element of the universe, and merging
two different sets decreases the number of sets by one. *)

lemma \<^marker>\<open>provenance ai\<close> card_set_of_sets_init: "card (set_of_sets (uf_init s)) = card (set s)"
  by (simp add: uf_init_correct card_image)

lemma \<^marker>\<open>provenance ai\<close> card_set_of_sets_merge:
  assumes "uf_invar uf s" "finite (set s)" "x \<in> set s" "y \<in> set s" "\<not> in_same_set uf x y"
  shows "Suc (card (set_of_sets (merge uf x y))) = card (set_of_sets uf)"
    "2 \<le> card (set_of_sets uf)"
proof -
  obtain A B where AB: "A \<in> set_of_sets uf" "x \<in> A" "B \<in> set_of_sets uf" "y \<in> B"
    using assms(3,4) set_of_sets_union[OF assms(1)] by blast
  have neq: "A \<noteq> B"
    using AB assms(5) in_same_set_correct[OF assms(1,3,4)] by blast
  have finite: "finite (set_of_sets uf)"
    using assms(2) set_of_sets_union[OF assms(1)] by (metis finite_UnionD)
  have new: "A \<union> B \<notin> set_of_sets uf"
  proof
    assume union: "A \<union> B \<in> set_of_sets uf"
    have same: "C = D"
      if "C \<in> set_of_sets uf" "D \<in> set_of_sets uf" "z \<in> C" "z \<in> D" for C D z
      using set_of_sets_disjoint[OF assms(1)] that unfolding pairwise_def disjnt_def by blast
    have "A \<union> B = A"
      using same[OF union AB(1), of x] AB(2) by simp
    moreover have "A \<union> B = B"
      using same[OF union AB(3), of y] AB(4) by simp
    ultimately show False
      using neq by simp
  qed
  have card_diff: "card (set_of_sets uf - {A, B}) = card (set_of_sets uf) - 2"
    using AB neq finite by (simp add: card_Diff_subset)
  show two: "2 \<le> card (set_of_sets uf)"
    using card_mono[OF finite, of "{A, B}"] AB neq by simp
  show "Suc (card (set_of_sets (merge uf x y))) = card (set_of_sets uf)"
    using merge_correct[OF assms(1) AB(2,4,1,3)] new finite card_diff two by simp
qed

end

end
