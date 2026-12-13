theory Hopcroft_Karp_Code_Export
  imports
    Hopcroft_Karp_Instantiation
    Imperative.Code_Target_Machine_Int
begin

provenance ai


section \<open>Code Export of the Hopcroft-Karp Algorithm\<close>

text \<open>The program of \<open>Hopcroft_Karp_Instantiation.thy\<close>. As for the other algorithms, numbers are
  machine integers (see \<open>Imperative/Code_Target_Machine_Int.thy\<close>), so a driver passes the input
  arrays directly and the code contains no arbitrary precision arithmetic.

  The SML and the Scala code are compiled here. There is no Go compiler in Isabelle's environment,
  so the Go code is only generated.\<close>

export_code hopcroft_karp_csr_run checking SML_imp Scala_imp

text \<open>The code for each target is written to \<open>Hopcroft_Karp_code_exports/<target>\<close> next to this
  theory.\<close>

ML \<open>
  fun write_hopcroft_karp_code target dir_name file_name =
    write_machine_code \<^context> [\<^const_name>\<open>hopcroft_karp_csr_run\<close>]
      "Hopcroft_Karp" target dir_name file_name;

  write_hopcroft_karp_code "SML_imp" "SML" "Hopcroft_Karp.sml";
  write_hopcroft_karp_code "Scala_imp" "Scala" "Hopcroft_Karp.scala";
  write_hopcroft_karp_code "Go" "Go" ""
\<close>

subsection \<open>A Small Test\<close>

text \<open>The left vertices \<open>0, 1, 2\<close> and the right vertices \<open>3, 4, 5\<close>, with the edges
  \<open>{0, 3}\<close>, \<open>{0, 4}\<close>, \<open>{1, 3}\<close>, \<open>{2, 3}\<close> and \<open>{2, 5}\<close>. The maximum matching is perfect:
  \<open>{0, 4}\<close>, \<open>{1, 3}\<close>, \<open>{2, 5}\<close>. The program returns the mate array.\<close>

definition hk_test :: "nat list Heap" where
  "hk_test = do {
     Fa \<leftarrow> Array.of_list [0, 0, 1, 2, 2];
     Ta \<leftarrow> Array.of_list [3, 4, 3, 3, 5];
     Mi \<leftarrow> hopcroft_karp_csr_run 6 Fa Ta;
     Array.freeze Mi }"

ML_val \<open>
  val mates = @{code hk_test} ();
  val _ = if mates = [4, 3, 5, 1, 0, 2] then () else error "unexpected matching";
  writeln (String.concatWith " " (map Int.toString mates))
\<close>

end
