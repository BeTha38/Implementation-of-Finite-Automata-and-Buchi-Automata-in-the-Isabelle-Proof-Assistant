theory examples_and_applications

imports omega_language_classes Nat_Bijection

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Example automata and their transition relations\<close>
definition \<A>_A :: "(nat, nat) automaton" where "\<A>_A = Automaton {0, 1} {0, 1} {(0, 1, 0), (0, 0, 1), (1, 0, 1), (1, 1, 0)} 0 {1}"
definition \<A>_B :: "(nat, nat) automaton" where "\<A>_B = Automaton {0, 1} {0, 1} {(0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 1, 1)} 0 {0}"
definition \<A>_C :: "(nat, nat) automaton" where "\<A>_C = Automaton {0, 1} {0, 1} {(0, 0, 0), (0, 1, 0), (0, 0, 1)} 0 {1}"

text \<open>Well-definedness and determinism properties of the example automata\<close>
theorem \<A>_A_and_\<A>_B_well_defined: "automaton_well_defined \<A>_A \<and> automaton_well_defined \<A>_B"
  unfolding automaton_well_defined_def \<A>_A_def \<A>_B_def by force

theorem \<A>_A_and_\<A>_B_deterministic_complete_property: "deterministic_complete_property \<A>_A \<and> deterministic_complete_property \<A>_B"
  unfolding deterministic_complete_property_def \<A>_A_def \<A>_B_def by auto

theorem \<A>_C_well_defined_nondeterministic: "automaton_well_defined \<A>_C \<and> \<not> deterministic_complete_property \<A>_C"
  unfolding automaton_well_defined_def \<A>_C_def deterministic_complete_property_def by auto

text \<open>Well-definedness and acceptance of an example word\<close>
definition example_word :: "nat word" where "example_word = [0, 0, 0]"

proposition example_word_well_defined: "word_well_defined example_word (alphabet \<A>_A)"
  unfolding word_well_defined_def example_word_def \<A>_A_def by auto

proposition example_word_return_run: "return_run example_word \<A>_A = [0, 1, 1, 1]"
  unfolding return_run_def example_word_def \<A>_A_def by auto

proposition example_word_in_language_\<A>_A: "example_word \<in> language_auto \<A>_A"
proof -
  {
    fix i :: nat assume "i < 3"
    then consider (case1) "i = 0" | (case2) "i = Suc 0" | (case3) "i = Suc (Suc 0)" by fastforce
    hence "([0, 1, 1, 1] ! i, example_word ! i, [0, 1, 1, 1] ! Suc i) \<in> transitions \<A>_A" unfolding example_word_def \<A>_A_def by (cases) auto
  }
  hence "run_accepting [0, 1, 1, 1] \<A>_A example_word" unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def \<A>_A_def example_word_def by simp
  thus ?thesis unfolding language_auto_def by blast
qed

text \<open>Language equivalence for \<A>_A and \<A>_C\<close>
lemma empty_word_\<A>_A: "[] \<notin> language_auto \<A>_A"
proof
  assume "[] \<in> language_auto \<A>_A"
  then obtain run where run: "run_accepting run \<A>_A []" unfolding language_auto_def by blast
  hence "length run = Suc 0 \<and> run ! 0 = 0" unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def \<A>_A_def by auto
  hence "run = [0]" by (cases run) auto
  thus False using run unfolding run_accepting_def \<A>_A_def by simp
qed

lemma words_\<A>_A_left:
  assumes "word \<noteq> []" "word \<in> language_auto \<A>_A"
  shows "last word = 0"
proof -
  obtain run where run: "length run = Suc (length word)" "last run = 1" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions \<A>_A" using assms(2) unfolding language_auto_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def \<A>_A_def by auto
  have nonempty: "run \<noteq> []" using run(1) by auto
  have idx: "Suc (length word - 1) = length run - 1" "length word - 1 < length word" using assms(1) run(1) by simp+
  have "word ! (length word - 1) = 0" using run(3)[rule_format, OF idx(2), unfolded idx, folded last_conv_nth[OF nonempty], unfolded run(2)] unfolding \<A>_A_def by auto
  thus ?thesis using last_conv_nth[OF assms(1)] by auto
qed

lemma words_\<A>_A_right:
  assumes "word_well_defined word (alphabet \<A>_A)" "word \<noteq> []" "last word = 0"
  shows "word \<in> language_auto \<A>_A"
proof -
  obtain run where run: "run_well_defined run \<A>_A word" using exists_unique_run_for_deterministic_complete_automaton[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1] \<A>_A_and_\<A>_B_deterministic_complete_property[THEN conjunct1] assms(1)] by blast
  hence props: "length run = Suc (length word)" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions \<A>_A" unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  have nonempty: "run \<noteq> []" using props(1) by auto
  have idx: "Suc (length word - 1) = length run - 1" "length word - 1 < length word" using assms(2) props(1) by simp+
  have "last run = 1" using props(2)[rule_format, OF idx(2), unfolded idx(1), folded last_conv_nth[OF nonempty] last_conv_nth[OF assms(2), unfolded assms(3)]] unfolding \<A>_A_def by auto
  hence "run_accepting run \<A>_A word" using run unfolding run_accepting_def \<A>_A_def by auto
  thus ?thesis unfolding language_auto_def by blast
qed

theorem words_\<A>_A:
  assumes "word_well_defined word (alphabet \<A>_A)" "word \<noteq> []"
  shows "last word = 0 \<longleftrightarrow> word \<in> language_auto \<A>_A"
  using words_\<A>_A_left[OF assms(2)] words_\<A>_A_right[OF assms] by blast

lemma empty_word_\<A>_C: "[] \<notin> language_auto \<A>_C"
proof
  assume "[] \<in> language_auto \<A>_C"
  then obtain run where run: "run_accepting run \<A>_C []" unfolding language_auto_def by blast
  hence "length run = Suc 0 \<and> run ! 0 = 0" unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def \<A>_C_def by auto
  hence "run = [0]" by (cases run) auto
  thus False using run unfolding run_accepting_def \<A>_C_def by simp
qed

lemma words_\<A>_C_left:
  assumes "word \<noteq> []" "word \<in> language_auto \<A>_C"
  shows "last word = 0"
proof -
  obtain run where run:  "length run = Suc (length word)" "last run = 1" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions \<A>_C" using assms(2) unfolding language_auto_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def \<A>_C_def by auto
  have nonempty: "run \<noteq> []" using run(1) by auto
  have idx: "Suc (length word - 1) = length run - 1" "length word - 1 < length word" using assms(1) run(1) by simp+
  have "word ! (length word - 1) = 0" using run(3)[rule_format, OF idx(2), unfolded idx, folded last_conv_nth[OF nonempty], unfolded run(2)] unfolding \<A>_C_def by auto
  thus ?thesis using last_conv_nth[OF assms(1)] by auto
qed

lemma words_\<A>_C_right:
  assumes "word_well_defined word (alphabet \<A>_C)" "word \<noteq> []" "last word = 0"
  shows "word \<in> language_auto \<A>_C"
proof -
  let ?n = "length word"
  let ?run = "replicate ?n 0 @ [1]"
  have n: "0 < ?n" using assms(2) by simp
  have alphabet: "set word \<subseteq> {0, 1}" using assms(1) unfolding word_well_defined_def \<A>_C_def by simp
  {
    fix i assume i: "i < ?n"
    have symbol: "word ! i = 0 \<or> word ! i = 1" using alphabet nth_mem[OF i] by blast
    have "(?run ! i, word ! i, ?run ! Suc i) \<in> transitions \<A>_C"
    proof (cases "Suc i < ?n")
      case True
      hence "?run ! i = 0" "?run ! Suc i = 0" using i unfolding nth_append by simp+
      moreover have "(0, 0, 0) \<in> transitions \<A>_C \<and> (0, 1, 0) \<in> transitions \<A>_C" unfolding \<A>_C_def by simp
      ultimately show ?thesis using symbol by metis
    next
      case False
      hence equi: "i = ?n - 1" using i by linarith
      hence "?run ! i = 0" "?run ! Suc i = 1" using n unfolding nth_append by force+
      moreover have "(0, 0, 1) \<in> transitions \<A>_C" unfolding \<A>_C_def by simp
      ultimately show ?thesis using last_conv_nth[OF assms(2), folded equi, unfolded assms(3), symmetric] by metis
    qed
  }
  hence "run_accepting ?run \<A>_C word" using n unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def \<A>_C_def by auto
  thus ?thesis unfolding language_auto_def by blast
qed

theorem words_\<A>_C:
  assumes "word_well_defined word (alphabet \<A>_C)" "word \<noteq> []"
  shows "last word = 0 \<longleftrightarrow> word \<in> language_auto \<A>_C"
  using words_\<A>_C_left[OF assms(2)] words_\<A>_C_right[OF assms] by blast

corollary \<A>_C_language_correctness: "language_auto \<A>_C = language_auto \<A>_A"
proof
  have alphabet: "alphabet \<A>_C = alphabet \<A>_A" unfolding \<A>_C_def \<A>_A_def by simp
  have imp: "word \<in> language_auto \<A>_C \<longrightarrow> word \<noteq> []" for word using empty_word_\<A>_C by blast
  have "word \<in> language_auto \<A>_C \<longrightarrow> word \<in> language_auto \<A>_A" for word using imp[of word] words_\<A>_C[OF word_in_language_automaton_well_defined[OF \<A>_C_well_defined_nondeterministic[THEN conjunct1]], of word] words_\<A>_A[OF word_in_language_automaton_well_defined[OF \<A>_C_well_defined_nondeterministic[THEN conjunct1], unfolded alphabet], of word] by blast
  thus "language_auto \<A>_C \<subseteq> language_auto \<A>_A" by blast
  have imp: "word \<in> language_auto \<A>_A \<longrightarrow> word \<noteq> []" for word using empty_word_\<A>_A by blast
  have "word \<in> language_auto \<A>_A \<longrightarrow> word \<in> language_auto \<A>_C" for word using imp[of word] words_\<A>_A[OF word_in_language_automaton_well_defined[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1]], of word] words_\<A>_C[OF word_in_language_automaton_well_defined[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1], folded alphabet], of word] by blast
  thus "language_auto \<A>_A \<subseteq> language_auto \<A>_C" by blast
qed




text \<open>Example of automaton complementation\<close>
definition \<A>_A_complement_automaton :: "(nat, nat) automaton" where "\<A>_A_complement_automaton = Automaton {0, 1} {0, 1} {(0, 1, 0), (0, 0, 1), (1, 0, 1), (1, 1, 0)} 0 {0}"

theorem \<A>_A_complement_automaton_well_defined_deterministic_complete: "automaton_well_defined \<A>_A_complement_automaton \<and> deterministic_complete_property \<A>_A_complement_automaton"
  unfolding automaton_well_defined_def \<A>_A_complement_automaton_def deterministic_complete_property_def by force

theorem \<A>_A_complement_automaton_correctness: "\<A>_A_complement_automaton = complement_automaton \<A>_A"
  unfolding \<A>_A_complement_automaton_def complement_automaton_def \<A>_A_def by auto

corollary \<A>_A_complement_automaton_language_correctness: "language_auto \<A>_A_complement_automaton = complement_language (alphabet \<A>_A) (language_auto \<A>_A)"
  using complement_automaton_language_correctness[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1] \<A>_A_and_\<A>_B_deterministic_complete_property[THEN conjunct1], folded \<A>_A_complement_automaton_correctness] .

text \<open>Examples of product intersection and union automata\<close>
definition \<delta>_AB_product :: "(nat \<times> nat, nat) transitions" where "\<delta>_AB_product = {((0, 0), 1, (0, 0)), ((0, 1), 1, (0, 1)), ((0, 0), 0, (1, 1)), ((0, 1), 0, (1, 0)), ((1, 0), 0, (1, 1)), ((1, 1), 0, (1, 0)), ((1, 0), 1, (0, 0)), ((1, 1), 1, (0, 1))}"

lemma \<delta>_AB_product_equality: "\<delta>_AB_product = {((s1, t1), a, (s2, t2)) . (s1, a, s2) \<in> transitions \<A>_A \<and> (t1, a, t2) \<in> transitions \<A>_B}"
proof -
  have trans_A: "transitions \<A>_A = {(0, 1, 0), (0, 0, 1), (1, 0, 1), (1, 1, 0)}" unfolding \<A>_A_def by simp
  have trans_B: "transitions \<A>_B = {(0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 1, 1)}" unfolding \<A>_B_def by simp
  have sub: "\<delta>_AB_product \<subseteq> {((s1, t1), a, (s2, t2)) . (s1, a, s2) \<in> transitions \<A>_A \<and> (t1, a, t2) \<in> transitions \<A>_B}" unfolding \<delta>_AB_product_def trans_A trans_B by fast
  {
    fix tr assume "tr \<in> {((s1, t1), a, (s2, t2)) . (s1, a, s2) \<in> transitions \<A>_A \<and> (t1, a, t2) \<in> transitions \<A>_B}"
    then obtain s1 t1 a s2 t2 where tr: "tr = ((s1, t1), a, (s2, t2))" "(s1, a, s2) \<in> transitions \<A>_A" "(t1, a, t2) \<in> transitions \<A>_B" by blast
    have symbols: "a = 0 \<or> a = 1" using tr(2) unfolding trans_A by auto
    have "tr \<in> \<delta>_AB_product"
    proof (cases "a = 0")
      case True
      hence A0: "s1 = 0 \<and> s2 = 1 \<or> s1 = 1 \<and> s2 = 1" using tr(2) unfolding trans_A by auto
      have B0: "t1 = 0 \<and> t2 = 1 \<or> t1 = 1 \<and> t2 = 0" using tr(3) True unfolding trans_B by auto
      show ?thesis using tr(1) True A0 B0 unfolding \<delta>_AB_product_def by (elim disjE) simp_all
    next
      case False
      hence one: "a = 1" using symbols by simp
      hence A1: "s1 = 0 \<and> s2 = 0 \<or> s1 = 1 \<and> s2 = 0" using tr(2) unfolding trans_A by auto
      have B1: "t1 = 0 \<and> t2 = 0 \<or> t1 = 1 \<and> t2 = 1" using tr(3) one unfolding trans_B by auto
      show ?thesis using tr(1) one A1 B1 unfolding \<delta>_AB_product_def by (elim disjE) simp_all
    qed
  }
  thus ?thesis using sub by blast
qed

definition \<A>_AB_intersection_automaton :: "(nat \<times> nat, nat) automaton" where "\<A>_AB_intersection_automaton = Automaton {(0, 0), (0, 1), (1, 0), (1, 1)} {0, 1} \<delta>_AB_product (0, 0) {(1, 0)}"

theorem \<A>_AB_intersection_automaton_well_defined_deterministic_complete: "automaton_well_defined \<A>_AB_intersection_automaton \<and> deterministic_complete_property \<A>_AB_intersection_automaton"
proof -
  have props: "states \<A>_AB_intersection_automaton = {(0, 0), (0, 1), (1, 0), (1, 1)}" "alphabet \<A>_AB_intersection_automaton = {0, 1}" "transitions \<A>_AB_intersection_automaton = {((0, 0), 1, (0, 0)), ((0, 1), 1, (0, 1)), ((0, 0), 0, (1, 1)), ((0, 1), 0, (1, 0)), ((1, 0), 0, (1, 1)), ((1, 1), 0, (1, 0)), ((1, 0), 1, (0, 0)), ((1, 1), 1, (0, 1))}" unfolding \<A>_AB_intersection_automaton_def \<delta>_AB_product_def by simp+
  have "finite (states \<A>_AB_intersection_automaton)" "finite (alphabet \<A>_AB_intersection_automaton)" "\<forall> (s1, a, s2) \<in> transitions \<A>_AB_intersection_automaton . s1 \<in> states \<A>_AB_intersection_automaton \<and> a \<in> alphabet \<A>_AB_intersection_automaton \<and> s2 \<in> states \<A>_AB_intersection_automaton" unfolding props by fastforce+
  moreover have "initial_state \<A>_AB_intersection_automaton \<in> states \<A>_AB_intersection_automaton" "accepting_states \<A>_AB_intersection_automaton \<subseteq> states \<A>_AB_intersection_automaton" unfolding \<A>_AB_intersection_automaton_def by simp+
  ultimately have well_def: "automaton_well_defined \<A>_AB_intersection_automaton" unfolding automaton_well_defined_def by blast
  have "\<forall> s1 \<in> states \<A>_AB_intersection_automaton . \<forall> a \<in> alphabet \<A>_AB_intersection_automaton . \<exists>! s2 \<in> states \<A>_AB_intersection_automaton . (s1, a, s2) \<in> transitions \<A>_AB_intersection_automaton" unfolding props by auto
  thus ?thesis using well_def unfolding deterministic_complete_property_def by simp
qed

theorem \<A>_AB_intersection_automaton_correctness: "\<A>_AB_intersection_automaton = intersection_automaton \<A>_A \<A>_B"
  using \<delta>_AB_product_equality unfolding \<A>_AB_intersection_automaton_def intersection_automaton_def product_automaton_def \<A>_A_def \<A>_B_def by auto

corollary \<A>_AB_intersection_automaton_language_correctness: "language_auto \<A>_AB_intersection_automaton = language_auto \<A>_A \<inter> language_auto \<A>_B"
  using intersection_automaton_language_correctness[of \<A>_A \<A>_B, folded \<A>_AB_intersection_automaton_correctness] .

definition \<A>_AB_union_automaton :: "(nat \<times> nat, nat) automaton" where "\<A>_AB_union_automaton = Automaton {(0, 0), (0, 1), (1, 0), (1, 1)} {0, 1} \<delta>_AB_product (0, 0) {(0, 0), (1, 0), (1, 1)}"

theorem \<A>_AB_union_automaton_well_defined_deterministic_complete: "automaton_well_defined \<A>_AB_union_automaton \<and> deterministic_complete_property \<A>_AB_union_automaton"
proof -
  have props: "states \<A>_AB_union_automaton = {(0, 0), (0, 1), (1, 0), (1, 1)}" "alphabet \<A>_AB_union_automaton = {0, 1}" "transitions \<A>_AB_union_automaton = {((0, 0), 1, (0, 0)), ((0, 1), 1, (0, 1)), ((0, 0), 0, (1, 1)), ((0, 1), 0, (1, 0)), ((1, 0), 0, (1, 1)), ((1, 1), 0, (1, 0)), ((1, 0), 1, (0, 0)), ((1, 1), 1, (0, 1))}" unfolding \<A>_AB_union_automaton_def \<delta>_AB_product_def by simp+
  have "finite (states \<A>_AB_union_automaton)" "finite (alphabet \<A>_AB_union_automaton)" "\<forall> (s1, a, s2) \<in> transitions \<A>_AB_union_automaton . s1 \<in> states \<A>_AB_union_automaton \<and> a \<in> alphabet \<A>_AB_union_automaton \<and> s2 \<in> states \<A>_AB_union_automaton" unfolding props by fastforce+
  moreover have "initial_state \<A>_AB_union_automaton \<in> states \<A>_AB_union_automaton" "accepting_states \<A>_AB_union_automaton \<subseteq> states \<A>_AB_union_automaton" unfolding \<A>_AB_union_automaton_def by simp+
  ultimately have well_def: "automaton_well_defined \<A>_AB_union_automaton" unfolding automaton_well_defined_def by blast
  have "\<forall> s1 \<in> states \<A>_AB_union_automaton . \<forall> a \<in> alphabet \<A>_AB_union_automaton . \<exists>! s2 \<in> states \<A>_AB_union_automaton . (s1, a, s2) \<in> transitions \<A>_AB_union_automaton" unfolding props by auto
  thus ?thesis using well_def unfolding deterministic_complete_property_def by simp
qed

theorem \<A>_AB_union_automaton_correctness: "\<A>_AB_union_automaton = union_automaton \<A>_A \<A>_B"
  using \<delta>_AB_product_equality unfolding \<A>_AB_union_automaton_def union_automaton_def product_automaton_def \<A>_A_def \<A>_B_def by auto

corollary \<A>_AB_union_automaton_language_correctness: "language_auto \<A>_AB_union_automaton = language_auto \<A>_A \<union> language_auto \<A>_B"
  using union_automaton_language_correctness[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1] \<A>_A_and_\<A>_B_deterministic_complete_property[THEN conjunct1] \<A>_A_and_\<A>_B_well_defined[THEN conjunct2] \<A>_A_and_\<A>_B_deterministic_complete_property[THEN conjunct2], folded \<A>_AB_union_automaton_correctness] unfolding \<A>_A_def \<A>_B_def by auto

text \<open>Example of the powerset construction\<close>
definition \<A>_C_powerset_automaton :: "(nat states, nat) automaton" where "\<A>_C_powerset_automaton = Automaton {{}, {0}, {1}, {0, 1}} {0, 1} {({}, 0, {}), ({}, 1, {}), ({1}, 0, {}), ({1}, 1, {}), ({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})} {0} {{1}, {0, 1}}"

theorem \<A>_C_powerset_automaton_well_defined_deterministic_complete: "automaton_well_defined \<A>_C_powerset_automaton \<and> deterministic_complete_property \<A>_C_powerset_automaton"
proof -
  have props: "states \<A>_C_powerset_automaton = {{}, {0}, {1}, {0, 1}}" "alphabet \<A>_C_powerset_automaton = {0, 1}" "transitions \<A>_C_powerset_automaton = {({}, 0, {}), ({}, 1, {}), ({1}, 0, {}), ({1}, 1, {}), ({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})}" unfolding \<A>_C_powerset_automaton_def by simp+
  have "finite (states \<A>_C_powerset_automaton)" "finite (alphabet \<A>_C_powerset_automaton)" "\<forall> (S1, a, S2) \<in> transitions \<A>_C_powerset_automaton . S1 \<in> states \<A>_C_powerset_automaton \<and> a \<in> alphabet \<A>_C_powerset_automaton \<and> S2 \<in> states \<A>_C_powerset_automaton" unfolding props by fast+
  moreover have "initial_state \<A>_C_powerset_automaton \<in> states \<A>_C_powerset_automaton" "accepting_states \<A>_C_powerset_automaton \<subseteq> states \<A>_C_powerset_automaton" unfolding \<A>_C_powerset_automaton_def by simp+
  ultimately have well_def: "automaton_well_defined \<A>_C_powerset_automaton" unfolding automaton_well_defined_def by blast
  have "\<forall> S1 \<in> states \<A>_C_powerset_automaton . \<forall> a \<in> alphabet \<A>_C_powerset_automaton . \<exists>! S2 \<in> states \<A>_C_powerset_automaton . (S1, a, S2) \<in> transitions \<A>_C_powerset_automaton" unfolding props by auto
  thus ?thesis using well_def unfolding deterministic_complete_property_def by blast
qed

proposition \<A>_C_powerset_automaton_finite_states: "\<forall> s \<in> states \<A>_C_powerset_automaton . finite s"
  unfolding \<A>_C_powerset_automaton_def by force

theorem \<A>_C_powerset_automaton_correctness: "\<A>_C_powerset_automaton = powerset_automaton \<A>_C"
proof -
  let ?T = "{(S1, a, S2) . S1 \<in> Pow (states \<A>_C) \<and> a \<in> alphabet \<A>_C \<and> S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions \<A>_C}}"
  have states_C: "states \<A>_C = {0, 1}" unfolding \<A>_C_def by simp
  have pow_1: "Pow {1} = {{}, {1}}" using Pow_insert[of "1::nat" "{}", unfolded Pow_empty] by auto
  have states: "Pow (states \<A>_C) = {{}, {0}, {1}, {0, 1}}" using Pow_insert[of "0::nat" "{1}", unfolded pow_1, folded states_C] by auto
  have sub: "transitions \<A>_C_powerset_automaton \<subseteq> ?T" unfolding \<A>_C_powerset_automaton_def \<A>_C_def by auto
  {
    fix tr assume "tr \<in> ?T"
    then obtain S1 a S2 where tr: "tr = (S1, a, S2)" "S1 \<in> Pow (states \<A>_C)" "a \<in> alphabet \<A>_C" "S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions \<A>_C}" by blast
    have cases_S1: "S1 = {} \<or> S1 = {0} \<or> S1 = {1} \<or> S1 = {0, 1}" using tr(2) unfolding states by auto
    have symbols: "a = 0 \<or> a = 1" using tr(3) unfolding \<A>_C_def by auto
    have "tr \<in> transitions \<A>_C_powerset_automaton"
    proof (cases "a = 0")
      case True thus ?thesis using tr(1,4) cases_S1 unfolding \<A>_C_powerset_automaton_def \<A>_C_def by (elim disjE) auto
    next
      case False
      hence "a = 1" using symbols by simp
      thus ?thesis using tr(1,4) cases_S1 unfolding \<A>_C_powerset_automaton_def \<A>_C_def by (elim disjE) auto
    qed
  }
  hence "transitions \<A>_C_powerset_automaton = transitions (powerset_automaton \<A>_C)" using sub unfolding powerset_automaton_def by auto
  moreover have "states \<A>_C_powerset_automaton = states (powerset_automaton \<A>_C)" unfolding states \<A>_C_powerset_automaton_def powerset_automaton_def by auto
  moreover have "alphabet \<A>_C_powerset_automaton = alphabet (powerset_automaton \<A>_C)" "initial_state \<A>_C_powerset_automaton = initial_state (powerset_automaton \<A>_C)" "accepting_states \<A>_C_powerset_automaton = accepting_states (powerset_automaton \<A>_C)" unfolding \<A>_C_powerset_automaton_def powerset_automaton_def \<A>_C_def by force+
  ultimately show ?thesis using automaton.expand[of \<A>_C_powerset_automaton "powerset_automaton \<A>_C"] by blast
qed

corollary \<A>_C_powerset_automaton_language_correctness: "language_auto \<A>_C_powerset_automaton = language_auto \<A>_C"
  using powerset_automaton_language_correctness[OF \<A>_C_well_defined_nondeterministic[THEN conjunct1], folded \<A>_C_powerset_automaton_correctness] .




text \<open>Encoding automaton state types into natural numbers\<close>
proposition prod_encode_bij_betw: "bij_betw prod_encode A (image prod_encode A)"
  using bij_betw_subset[OF bij_prod_encode, of A "image prod_encode A"] by blast

corollary existence_prod_encode_automaton:
  assumes "automaton_well_defined (\<A> :: (nat \<times> nat, 'a) automaton)"
  shows "\<exists> \<A>' :: (nat, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using type_encode_automaton_correctness_soft[OF assms prod_encode_bij_betw] by blast

proposition set_encode_bij_betw:
  assumes "\<forall> a \<in> A . finite a"
  shows "bij_betw set_encode A (image set_encode A)"
  using set_encode_inverse[OF assms[rule_format]] unfolding bij_betw_def inj_on_def by metis

corollary existence_set_encode_automaton:
  assumes "automaton_well_defined (\<A> :: (nat states, 'a) automaton)" "\<forall> S \<in> states \<A> . finite S"
  shows "\<exists> \<A>' :: (nat, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using type_encode_automaton_correctness_soft[OF assms(1) set_encode_bij_betw[OF assms(2)]] by blast

proposition sum_unit_encode_bij_betw: "bij_betw sum_unit_encode A (image sum_unit_encode A)"
  using bij_betw_subset[OF bij_sum_unit_encode, of A "image sum_unit_encode A"] by blast

corollary existence_sum_unit_encode_automaton:
  assumes "automaton_well_defined (\<A> :: (nat + unit, 'a) automaton)"
  shows "\<exists> \<A>' :: (nat, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using type_encode_automaton_correctness_soft[OF assms sum_unit_encode_bij_betw] by blast

proposition prod_sum_unit_encode_bij_betw: "bij_betw prod_sum_unit_encode A (image prod_sum_unit_encode A)"
  using bij_betw_subset[OF bij_prod_sum_unit_encode, of A "image prod_sum_unit_encode A"] by blast

corollary existence_prod_sum_unit_encode_automaton:
  assumes "automaton_well_defined (\<A> :: (nat \<times> nat + unit, 'a) automaton)"
  shows "\<exists> \<A>' :: (nat, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using type_encode_automaton_correctness_soft[OF assms prod_sum_unit_encode_bij_betw] by blast

theorem set_encode_deterministic_complete_automaton:
  assumes "automaton_well_defined (\<A> :: (nat states, 'a) automaton)" "deterministic_complete_property \<A>" "\<forall> S \<in> states \<A> . finite S"
  shows "\<exists> \<A>' :: (nat, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using type_encode_automaton_correctness_soft[OF assms(1) set_encode_bij_betw[OF assms(3)]] type_encode_automaton_deterministic_complete_property[OF assms(1,2) set_encode_bij_betw[OF assms(3)], of id] by auto

lemma powerset_nat_automaton_states_are_finite:
  assumes "automaton_well_defined (\<A> :: (nat, 'a) automaton)"
  shows "\<forall> S \<in> states (powerset_automaton \<A>) . finite S"
  using assms unfolding powerset_automaton_def automaton_well_defined_def finite_nat_set_iff_bounded by auto

lemma powerset_automaton_finite_states:
  assumes "automaton_well_defined (\<A> :: (nat, 'a) automaton)"
  shows "\<exists> \<A>' :: (nat states, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A> \<and> (\<forall> S \<in> states \<A>' . finite S)"
  using powerset_automaton_correctness[OF assms] powerset_nat_automaton_states_are_finite[OF assms] by blast

proposition powerset_automaton_nat_encoding:
  assumes "automaton_well_defined (\<A> :: (nat, 'a) automaton)"
  shows "\<exists> \<A>' :: (nat, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using powerset_automaton_finite_states[OF assms] set_encode_deterministic_complete_automaton by fast

text \<open>Examples of automaton state encoding into natural numbers\<close>
definition \<A>_AB_intersection_encoded :: "(nat, nat) automaton" where "\<A>_AB_intersection_encoded = Automaton {0, 1, 2, 4} {0, 1} {(0, 1, 0), (1, 1, 1), (0, 0, 4), (1, 0, 2), (2, 0, 4), (4, 0, 2), (2, 1, 0), (4, 1, 1)} 0 {2}"

theorem \<A>_AB_intersection_encoded_well_defined: "automaton_well_defined \<A>_AB_intersection_encoded"
proof -
  have props: "states \<A>_AB_intersection_encoded = {0, 1, 2, 4}" "alphabet \<A>_AB_intersection_encoded = {0, 1}" "transitions \<A>_AB_intersection_encoded = {(0, 1, 0), (1, 1, 1), (0, 0, 4), (1, 0, 2), (2, 0, 4), (4, 0, 2), (2, 1, 0), (4, 1, 1)}" unfolding \<A>_AB_intersection_encoded_def by simp+
  have "finite (states \<A>_AB_intersection_encoded)" "finite (alphabet \<A>_AB_intersection_encoded)" "\<forall> (s1, a, s2) \<in> transitions \<A>_AB_intersection_encoded . s1 \<in> states \<A>_AB_intersection_encoded \<and> a \<in> alphabet \<A>_AB_intersection_encoded \<and> s2 \<in> states \<A>_AB_intersection_encoded" unfolding props by fast+
  moreover have "initial_state \<A>_AB_intersection_encoded \<in> states \<A>_AB_intersection_encoded" "accepting_states \<A>_AB_intersection_encoded \<subseteq> states \<A>_AB_intersection_encoded" unfolding \<A>_AB_intersection_encoded_def by simp+
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

lemma \<A>_AB_intersection_encoded_transition_equivalence: "transitions \<A>_AB_intersection_encoded = transitions (type_encode_automaton \<A>_AB_intersection_automaton prod_encode id)"
proof -
  have trans: "transitions \<A>_AB_intersection_automaton = {((0, 0), 1, (0, 0)), ((0, 1), 1, (0, 1)), ((0, 0), 0, (1, 1)), ((0, 1), 0, (1, 0)), ((1, 0), 0, (1, 1)), ((1, 1), 0, (1, 0)), ((1, 0), 1, (0, 0)), ((1, 1), 1, (0, 1))}" unfolding \<A>_AB_intersection_automaton_def \<delta>_AB_product_def by simp
  have encode: "prod_encode (0, 0) = 0" "prod_encode (0, 1) = 1" "prod_encode (1, 0) = 2" "prod_encode (1, 1) = 4" unfolding prod_encode_def by simp+
  have "transitions (type_encode_automaton \<A>_AB_intersection_automaton prod_encode id) = image (\<lambda>(s1, a, s2) . (prod_encode s1, id a, prod_encode s2)) (transitions \<A>_AB_intersection_automaton)" unfolding type_encode_automaton_def by simp
  also have "... = image (\<lambda>(s1, a, s2) . (prod_encode s1, id a, prod_encode s2)) {((0, 0), 1, (0, 0)), ((0, 1), 1, (0, 1)), ((0, 0), 0, (1, 1)), ((0, 1), 0, (1, 0)), ((1, 0), 0, (1, 1)), ((1, 1), 0, (1, 0)), ((1, 0), 1, (0, 0)), ((1, 1), 1, (0, 1))}" unfolding trans by blast
  also have "... = {(prod_encode (0, 0), 1, prod_encode (0, 0)), (prod_encode (0, 1), 1, prod_encode (0, 1)), (prod_encode (0, 0), 0, prod_encode (1, 1)), (prod_encode (0, 1), 0, prod_encode (1, 0)), (prod_encode (1, 0), 0, prod_encode (1, 1)), (prod_encode (1, 1), 0, prod_encode (1, 0)), (prod_encode (1, 0), 1, prod_encode (0, 0)), (prod_encode (1, 1), 1, prod_encode (0, 1))}" by simp
  also have "... = {(0, 1, 0), (1, 1, 1), (0, 0, 4), (1, 0, 2), (2, 0, 4), (4, 0, 2), (2, 1, 0), (4, 1, 1)}" unfolding encode by blast
  finally have "transitions (type_encode_automaton \<A>_AB_intersection_automaton prod_encode id) = {(0, 1, 0), (1, 1, 1), (0, 0, 4), (1, 0, 2), (2, 0, 4), (4, 0, 2), (2, 1, 0), (4, 1, 1)}" .
  thus ?thesis unfolding \<A>_AB_intersection_encoded_def by simp
qed

theorem \<A>_AB_intersection_encoded_correctness: "\<A>_AB_intersection_encoded = type_encode_automaton \<A>_AB_intersection_automaton prod_encode id"
proof -
  let ?\<A> = "type_encode_automaton \<A>_AB_intersection_automaton prod_encode id"
  have "prod_encode (0, 0) = 0" "prod_encode (0, 1) = 1" "prod_encode (1, 0) = 2" "prod_encode (1, 1) = 4" unfolding prod_encode_def by simp+
  hence "states \<A>_AB_intersection_encoded = states ?\<A>" "alphabet \<A>_AB_intersection_encoded = alphabet ?\<A>" "initial_state \<A>_AB_intersection_encoded = initial_state ?\<A>" "accepting_states \<A>_AB_intersection_encoded = accepting_states ?\<A>" unfolding \<A>_AB_intersection_encoded_def type_encode_automaton_def \<A>_AB_intersection_automaton_def by simp+
  thus ?thesis using \<A>_AB_intersection_encoded_transition_equivalence automaton.expand[of \<A>_AB_intersection_encoded ?\<A>] by blast
qed

corollary \<A>_AB_intersection_encoded_language_correctness: "language_auto \<A>_AB_intersection_encoded = language_auto \<A>_AB_intersection_automaton"
  using type_encode_automaton_language_correctness_soft[OF \<A>_AB_intersection_automaton_well_defined_deterministic_complete[THEN conjunct1] prod_encode_bij_betw, folded \<A>_AB_intersection_encoded_correctness] .

definition \<A>_C_powerset_encoded :: "(nat, nat) automaton" where "\<A>_C_powerset_encoded = Automaton {0, 1, 2, 3} {0, 1} {(0, 0, 0), (0, 1, 0), (2, 0, 0), (2, 1, 0), (1, 1, 1), (1, 0, 3), (3, 0, 3), (3, 1, 1)} 1 {2, 3}"

theorem \<A>_C_powerset_encoded_well_defined: "automaton_well_defined \<A>_C_powerset_encoded"
proof -
  have props: "states \<A>_C_powerset_encoded = {0, 1, 2, 3}" "alphabet \<A>_C_powerset_encoded = {0, 1}" "transitions \<A>_C_powerset_encoded = {(0, 0, 0), (0, 1, 0), (2, 0, 0), (2, 1, 0), (1, 1, 1), (1, 0, 3), (3, 0, 3), (3, 1, 1)}" unfolding \<A>_C_powerset_encoded_def by simp+
  have "finite (states \<A>_C_powerset_encoded)" "finite (alphabet \<A>_C_powerset_encoded)" "\<forall> (s1, a, s2) \<in> transitions \<A>_C_powerset_encoded . s1 \<in> states \<A>_C_powerset_encoded \<and> a \<in> alphabet \<A>_C_powerset_encoded \<and> s2 \<in> states \<A>_C_powerset_encoded" unfolding props by fast+
  moreover have "initial_state \<A>_C_powerset_encoded \<in> states \<A>_C_powerset_encoded" "accepting_states \<A>_C_powerset_encoded \<subseteq> states \<A>_C_powerset_encoded" unfolding \<A>_C_powerset_encoded_def by simp+
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

lemma \<A>_C_powerset_encoded_transition_equivalence: "transitions \<A>_C_powerset_encoded = transitions (type_encode_automaton \<A>_C_powerset_automaton set_encode id)"
proof -
  have trans: "transitions \<A>_C_powerset_automaton = {({}, 0, {}), ({}, 1, {}), ({1}, 0, {}), ({1}, 1, {}), ({0}, 1, {0}), ({0}, 0, {0,1}), ({0,1}, 0, {0,1}), ({0,1}, 1, {0})}" unfolding \<A>_C_powerset_automaton_def by auto
  have encode: "set_encode {} = 0" "set_encode {0} = 1" "set_encode {1} = 2" "set_encode {0,1} = 3" unfolding set_encode_def by simp+
  have "transitions (type_encode_automaton \<A>_C_powerset_automaton set_encode id) = image (\<lambda>(S1, a, S2) . (set_encode S1, id a, set_encode S2)) (transitions \<A>_C_powerset_automaton)" unfolding type_encode_automaton_def by auto
  also have "... = image (\<lambda>(S1, a, S2) . (set_encode S1, id a, set_encode S2)) {({}, 0, {}), ({}, 1, {}), ({1}, 0, {}), ({1}, 1, {}), ({0}, 1, {0}), ({0}, 0, {0,1}), ({0,1}, 0, {0,1}), ({0,1}, 1, {0})}" unfolding trans by blast
  also have "... = {(set_encode {}, 0, set_encode {}), (set_encode {}, 1, set_encode {}), (set_encode {1}, 0, set_encode {}), (set_encode {1}, 1, set_encode {}), (set_encode {0}, 1, set_encode {0}), (set_encode {0}, 0, set_encode {0,1}), (set_encode {0,1}, 0, set_encode {0,1}), (set_encode {0,1}, 1, set_encode {0})}" by auto
  also have "... = {(0, 0, 0), (0, 1, 0), (2, 0, 0), (2, 1, 0), (1, 1, 1), (1, 0, 3), (3, 0, 3), (3, 1, 1)}" unfolding encode by blast
  finally have "transitions (type_encode_automaton \<A>_C_powerset_automaton set_encode id) = {(0, 0, 0), (0, 1, 0), (2, 0, 0), (2, 1, 0), (1, 1, 1), (1, 0, 3), (3, 0, 3), (3, 1, 1)}" .
  thus ?thesis unfolding \<A>_C_powerset_encoded_def by simp
qed

theorem \<A>_C_powerset_encoded_correctness: "\<A>_C_powerset_encoded = type_encode_automaton \<A>_C_powerset_automaton set_encode id"
proof -
  let ?\<A> = "type_encode_automaton \<A>_C_powerset_automaton set_encode id"
  have "set_encode {} = 0" "set_encode {0} = 1" "set_encode {1} = 2" "set_encode {0, 1} = 3" unfolding set_encode_def by simp+
  hence "states \<A>_C_powerset_encoded = states ?\<A>" "alphabet \<A>_C_powerset_encoded = alphabet ?\<A>" "initial_state \<A>_C_powerset_encoded = initial_state ?\<A>" "accepting_states \<A>_C_powerset_encoded = accepting_states ?\<A>" unfolding \<A>_C_powerset_encoded_def type_encode_automaton_def \<A>_C_powerset_automaton_def by force+
  thus ?thesis using \<A>_C_powerset_encoded_transition_equivalence automaton.expand[of \<A>_C_powerset_encoded ?\<A>] by blast
qed

corollary \<A>_C_powerset_encoded_language_correctness: "language_auto \<A>_C_powerset_encoded = language_auto \<A>_C_powerset_automaton"
  using type_encode_automaton_language_correctness_soft[OF \<A>_C_powerset_automaton_well_defined_deterministic_complete[THEN conjunct1] set_encode_bij_betw[OF \<A>_C_powerset_automaton_finite_states], folded \<A>_C_powerset_encoded_correctness] .




text \<open>Examples of reachability\<close>
proposition \<A>_A_reachable_states: "reachable_states \<A>_A = states \<A>_A"
proof -
  have init: "initial_state \<A>_A = 0" unfolding \<A>_A_def by simp
  have "reachable_state 1 \<A>_A" using reachable_state_successor[OF initial_state_is_reachable[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1], unfolded init], of 0 1] unfolding \<A>_A_def by simp
  thus ?thesis using initial_state_is_reachable[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1], unfolded init] reachable_states_subset_states[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1]] unfolding reachable_states_def \<A>_A_def by auto
qed

lemma \<A>_C_powerset_automaton_last_state:
  assumes "run_well_defined run \<A>_C_powerset_automaton word"
  shows "last run = {0} \<or> last run = {0, 1}"
using assms proof (induction word arbitrary: run rule: rev_induct)
  case Nil
  hence "length run = Suc 0 \<and> run ! 0 = initial_state \<A>_C_powerset_automaton" unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  hence "run = [initial_state \<A>_C_powerset_automaton]" by (cases run) auto
  thus ?case unfolding \<A>_C_powerset_automaton_def by simp
next
  case (snoc a word)
  have nonempty: "run \<noteq> []" using snoc.prems unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  hence "run = butlast run @ [last run]" by simp
  hence prem: "pseudo_run_well_defined (butlast run @ [last run]) \<A>_C_powerset_automaton (initial_state \<A>_C_powerset_automaton) (word @ [a])" using snoc.prems unfolding run_well_defined_def by simp
  have run: "run_well_defined (butlast run) \<A>_C_powerset_automaton word" "(last (butlast run), a, last run) \<in> transitions \<A>_C_powerset_automaton" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by blast+
  have "({0}, a, last run) \<in> transitions \<A>_C_powerset_automaton \<or> ({0, 1}, a, last run) \<in> transitions \<A>_C_powerset_automaton" using snoc.IH[OF run(1)] run(2) by force
  thus ?case unfolding \<A>_C_powerset_automaton_def by force
qed

proposition \<A>_C_powerset_automaton_reachable_states: "reachable_states \<A>_C_powerset_automaton = {{0}, {0, 1}}"
proof -
  have init: "initial_state \<A>_C_powerset_automaton = {0}" unfolding \<A>_C_powerset_automaton_def by simp
  have "reachable_state {0, 1} \<A>_C_powerset_automaton" using reachable_state_successor[OF initial_state_is_reachable[OF \<A>_C_powerset_automaton_well_defined_deterministic_complete[THEN conjunct1], unfolded init], of 0 "{0, 1}"] unfolding \<A>_C_powerset_automaton_def by simp
  hence "{{0}, {0, 1}} \<subseteq> reachable_states \<A>_C_powerset_automaton" using initial_state_is_reachable[OF \<A>_C_powerset_automaton_well_defined_deterministic_complete[THEN conjunct1], unfolded init] unfolding reachable_states_def by blast
  moreover have "reachable_states \<A>_C_powerset_automaton \<subseteq> {{}, {0}, {1}, {0, 1}}" using reachable_states_subset_states[OF \<A>_C_powerset_automaton_well_defined_deterministic_complete[THEN conjunct1]] unfolding \<A>_C_powerset_automaton_def by simp
  moreover have "\<not> reachable_state {} \<A>_C_powerset_automaton \<and> \<not> reachable_state {1} \<A>_C_powerset_automaton" using \<A>_C_powerset_automaton_last_state unfolding reachable_state_def by auto
  ultimately show ?thesis unfolding reachable_states_def by blast
qed

text \<open>Examples of iterative reachability\<close>
proposition \<A>_A_reachable_states_iterative: "reachable_states_iterative \<A>_A = reachable_states \<A>_A"
  using \<A>_A_reachable_states unfolding reachable_states_iterative_def \<A>_A_def by force

proposition \<A>_C_powerset_reachable_states_iterative: "reachable_states_iterative \<A>_C_powerset_automaton = reachable_states \<A>_C_powerset_automaton"
proof -
  let ?\<A> = "\<A>_C_powerset_automaton"
  let ?next = "\<lambda>S . {s2 \<in> states ?\<A> . \<exists> s1 a . s1 \<in> S \<and> (s1, a, s2) \<in> transitions ?\<A>}"
  have states: "states ?\<A> = {{}, {0}, {1}, {0, 1}}" unfolding \<A>_C_powerset_automaton_def by simp
  have trans: "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({1}, 0, {}), ({1}, 1, {}), ({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})}" unfolding \<A>_C_powerset_automaton_def by simp
  have next_0: "?next {{0}} = {{0}, {0, 1}}" "?next {{0, 1}} = {{0}, {0, 1}}" unfolding trans states by force+
  have "?next {{0}, {0, 1}} = ?next {{0}} \<union> ?next {{0, 1}}" by auto
  hence next_R: "?next {{0}, {0, 1}} = {{0}, {0, 1}}" using next_0 by auto
  have fixed: "reachable_states_iterative_helper n ?\<A> {{0}, {0, 1}} = {{0}, {0, 1}}" for n using next_R by (induction n) auto
  have "card (states ?\<A>) = Suc (Suc (Suc (Suc 0)))" "initial_state ?\<A> = {0}" unfolding \<A>_C_powerset_automaton_def by simp+
  hence "reachable_states_iterative ?\<A> = {{0}, {0, 1}}" using next_0(1) fixed[rule_format, of "Suc (Suc 0)"] unfolding reachable_states_iterative_def by force
  thus ?thesis using \<A>_C_powerset_automaton_reachable_states by simp
qed

definition \<A>_C_powerset_reachable_automaton :: "(nat states, nat) automaton" where "\<A>_C_powerset_reachable_automaton = Automaton {{0}, {0, 1}} {0, 1} {({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})} {0} {{0, 1}}"

theorem \<A>_C_powerset_reachable_automaton_well_defined: "automaton_well_defined \<A>_C_powerset_reachable_automaton"
proof -
  have props: "states \<A>_C_powerset_reachable_automaton = {{0}, {0, 1}}" "alphabet \<A>_C_powerset_reachable_automaton = {0, 1}" "transitions \<A>_C_powerset_reachable_automaton = {({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})}" unfolding \<A>_C_powerset_reachable_automaton_def by simp+
  have "finite (states \<A>_C_powerset_reachable_automaton)" "finite (alphabet \<A>_C_powerset_reachable_automaton)" "\<forall> (S1, a, S2) \<in> transitions \<A>_C_powerset_reachable_automaton . S1 \<in> states \<A>_C_powerset_reachable_automaton \<and> a \<in> alphabet \<A>_C_powerset_reachable_automaton \<and> S2 \<in> states \<A>_C_powerset_reachable_automaton" unfolding props by fast+
  moreover have "initial_state \<A>_C_powerset_reachable_automaton \<in> states \<A>_C_powerset_reachable_automaton" "accepting_states \<A>_C_powerset_reachable_automaton \<subseteq> states \<A>_C_powerset_reachable_automaton" unfolding \<A>_C_powerset_reachable_automaton_def by simp+
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

theorem \<A>_C_powerset_reachable_automaton_correctness: "reachable_automaton \<A>_C_powerset_automaton = \<A>_C_powerset_reachable_automaton"
proof -
  let ?\<A> = "\<A>_C_powerset_automaton"
  have trans: "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({1}, 0, {}), ({1}, 1, {}), ({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})}" unfolding \<A>_C_powerset_automaton_def by auto
  have reach: "\<forall> S . reachable_state S ?\<A> \<longleftrightarrow> S \<in> {{0}, {0, 1}}" using \<A>_C_powerset_automaton_reachable_states unfolding reachable_states_def by blast
  {
    fix tr assume "tr \<in> {(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}"
    then obtain S1 a S2 where vars: "tr = (S1, a, S2)" "(S1, a, S2) \<in> transitions ?\<A>" "reachable_state S1 ?\<A>" "reachable_state S2 ?\<A>" by blast
    have S1: "S1 = {0} \<or> S1 = {0, 1}" using vars(3)[unfolded reach[rule_format]] by fast
    have S2: "S2 = {0} \<or> S2 = {0, 1}" using vars(4)[unfolded reach[rule_format]] by blast
    have "tr \<in> {({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})}" using vars(1,2)[unfolded trans] S1 S2 by (elim disjE) simp_all
  }
  hence "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>} \<subseteq> {({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})}" using subsetI[of "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}" "{({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})}"] by fast
  moreover have "{({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})} \<subseteq> {(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}" using reach unfolding trans by force
  ultimately have "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>} = {({0}, 1, {0}), ({0}, 0, {0, 1}), ({0, 1}, 0, {0, 1}), ({0, 1}, 1, {0})}" by blast
  hence "transitions (reachable_automaton ?\<A>) = transitions \<A>_C_powerset_reachable_automaton" unfolding reachable_automaton_def \<A>_C_powerset_reachable_automaton_def by auto
  moreover have "states (reachable_automaton ?\<A>) = states \<A>_C_powerset_reachable_automaton" using \<A>_C_powerset_automaton_reachable_states unfolding reachable_automaton_def \<A>_C_powerset_reachable_automaton_def by force
  moreover have "alphabet (reachable_automaton ?\<A>) = alphabet \<A>_C_powerset_reachable_automaton" using reachable_automaton_alphabet[of ?\<A>] unfolding \<A>_C_powerset_automaton_def \<A>_C_powerset_reachable_automaton_def by simp
  moreover have "initial_state (reachable_automaton ?\<A>) = initial_state \<A>_C_powerset_reachable_automaton" unfolding reachable_automaton_def \<A>_C_powerset_automaton_def \<A>_C_powerset_reachable_automaton_def by simp
  moreover have "accepting_states (reachable_automaton ?\<A>) = accepting_states \<A>_C_powerset_reachable_automaton" using \<A>_C_powerset_automaton_reachable_states unfolding reachable_automaton_def \<A>_C_powerset_automaton_def \<A>_C_powerset_reachable_automaton_def by simp
  ultimately show ?thesis using automaton.expand[of "reachable_automaton ?\<A>" \<A>_C_powerset_reachable_automaton] by blast
qed

corollary \<A>_C_powerset_reachable_automaton_language_correctness: "language_auto \<A>_C_powerset_reachable_automaton = language_auto \<A>_C_powerset_automaton"
  using reachable_automaton_language_correctness[OF \<A>_C_powerset_automaton_well_defined_deterministic_complete[THEN conjunct1], unfolded \<A>_C_powerset_reachable_automaton_correctness] .

text \<open>Alternative proof of language equivalence using reachability and isomorphism\<close>
definition iso_map_C_powerset_reachable_automaton_A :: "nat states \<Rightarrow> nat" where "iso_map_C_powerset_reachable_automaton_A S = (if S = {0} then 0 else 1)"

theorem \<A>_C_powerset_reachable_soft_isomorphic_\<A>_A: "soft_isomorphic_automata \<A>_C_powerset_reachable_automaton \<A>_A"
proof -
  have "bij_betw iso_map_C_powerset_reachable_automaton_A (states \<A>_C_powerset_reachable_automaton) (states \<A>_A)" "bij_betw id (alphabet \<A>_C_powerset_reachable_automaton) (alphabet \<A>_A)" unfolding bij_betw_def iso_map_C_powerset_reachable_automaton_A_def \<A>_C_powerset_reachable_automaton_def \<A>_A_def by force+
  moreover have "iso_map_C_powerset_reachable_automaton_A (initial_state \<A>_C_powerset_reachable_automaton) = initial_state \<A>_A" "image iso_map_C_powerset_reachable_automaton_A (accepting_states \<A>_C_powerset_reachable_automaton) = accepting_states \<A>_A" "image (\<lambda>(s1, a, s2) . (iso_map_C_powerset_reachable_automaton_A s1, id a, iso_map_C_powerset_reachable_automaton_A s2)) (transitions \<A>_C_powerset_reachable_automaton) = transitions \<A>_A" unfolding iso_map_C_powerset_reachable_automaton_A_def \<A>_C_powerset_reachable_automaton_def \<A>_A_def by simp+
  ultimately show ?thesis unfolding soft_isomorphic_automata_def by blast
qed

proposition \<A>_C_language_correctness_alternative: "language_auto \<A>_C = language_auto \<A>_A"
  using soft_iso_language_correctness[OF \<A>_C_powerset_reachable_automaton_well_defined \<A>_C_powerset_reachable_soft_isomorphic_\<A>_A, unfolded \<A>_C_powerset_reachable_automaton_language_correctness \<A>_C_powerset_automaton_language_correctness, symmetric] .




text \<open>Example of an automaton with epsilon-transitions\<close>
definition \<A>_eps :: "(nat, nat + unit) automaton" where "\<A>_eps = Automaton {0, 1, 2} {Inl 0, Inl 1, Inr()} {(0, Inr(), 2), (0, Inl 0, 1), (1, Inl 1, 0), (1, Inl 0, 2), (2, Inl 0, 2), (2, Inr(), 1)} 0 {2}"

proposition \<A>_eps_well_defined: "automaton_well_defined \<A>_eps"
  unfolding \<A>_eps_def automaton_well_defined_def by simp

proposition \<A>_eps_epsilon_closure_0: "epsilon_closure 0 \<A>_eps = {0, 1, 2}"
proof -
  have props: "states \<A>_eps = {0, 1, 2}" "transitions \<A>_eps = {(0, Inr(), 2), (0, Inl 0, 1), (1, Inl 1, 0), (1, Inl 0, 2), (2, Inl 0, 2), (2, Inr(), 1)}" unfolding \<A>_eps_def by auto
  have 0: "0 \<in> states \<A>_eps" unfolding \<A>_eps_def by simp
  have 2: "epsilon_connected 0 \<A>_eps 2" using epsilon_connected_successor[OF epsilon_connected_reflexivity[OF 0], of 2, unfolded props(2)] by blast
  have "epsilon_connected 0 \<A>_eps 1" using epsilon_connected_successor[OF 2, of 1, unfolded props(2)] by simp
  hence "{0, 1, 2} \<subseteq> epsilon_closure 0 \<A>_eps" using epsilon_connected_reflexivity[OF 0] 2 unfolding epsilon_closure_def by blast
  thus ?thesis using epsilon_closure_sub_states[OF \<A>_eps_well_defined, of 0, unfolded props(1)] by blast
qed

proposition \<A>_eps_epsilon_closure_1: "epsilon_closure 1 \<A>_eps = {1}"
proof -
  have 1: "1 \<in> states \<A>_eps" unfolding \<A>_eps_def by simp
  have sub: "{1} \<subseteq> epsilon_closure 1 \<A>_eps" using epsilon_connected_reflexivity[OF 1] unfolding epsilon_closure_def by fast
  {
    fix s assume "s \<in> epsilon_closure 1 \<A>_eps"
    then obtain run where run: "run ! 0 = 1" "length run > 0" "\<forall> i < length run - 1 . (run ! i, Inr(), run ! Suc i) \<in> transitions \<A>_eps" "last run = s" unfolding epsilon_closure_def epsilon_connected_def epsilon_pseudo_run_well_defined_def pseudo_run_well_defined_def by fastforce
    have "length run = Suc 0"
    proof (rule ccontr)
      assume "length run \<noteq> Suc 0"
      hence len: "0 < length run - 1" using run(2) by linarith
      have "(1, Inr(), run ! (Suc 0)) \<in> transitions \<A>_eps" using run(3)[rule_format, OF len, unfolded run(1)] by force
      thus False unfolding \<A>_eps_def by simp
    qed
    hence "run = [1]" using run(1) by (cases run) auto
    hence "s = 1" using run(4) by simp
  }
  hence "epsilon_closure 1 \<A>_eps \<subseteq> {1}" by blast
  thus ?thesis using sub by blast
qed

proposition \<A>_eps_epsilon_closure_2: "epsilon_closure 2 \<A>_eps = {1, 2}"
proof -
  have 2: "2 \<in> states \<A>_eps" unfolding \<A>_eps_def by simp
  have "epsilon_connected 2 \<A>_eps 1" using epsilon_connected_successor[OF epsilon_connected_reflexivity[OF 2], of 1] unfolding \<A>_eps_def by simp
  hence sub: "{1, 2} \<subseteq> epsilon_closure 2 \<A>_eps" using epsilon_connected_reflexivity[OF 2] unfolding epsilon_closure_def by blast
  have "0 \<notin> epsilon_closure 2 \<A>_eps"
  proof
    assume "0 \<in> epsilon_closure 2 \<A>_eps"
    then obtain run where run: "run ! 0 = 2" "length run > 0" "\<forall> i < length run - 1 . (run ! i, Inr(), run ! Suc i) \<in> transitions \<A>_eps" "last run = 0" unfolding epsilon_closure_def epsilon_connected_def epsilon_pseudo_run_well_defined_def pseudo_run_well_defined_def by fastforce
    have nonempty: "run \<noteq> []" using run(2) by auto
    show False
    proof (cases "length run = Suc 0")
      case True
      hence "run = [2]" using run(1) by (cases run) auto
      thus False using run(4) by simp
    next
      case False
      hence len: "length run - 2 < length run - 1" "Suc (length run - 2) = length run - 1" using run(2) by linarith+
      show False using run(3)[rule_format, OF len(1), unfolded len(2), folded last_conv_nth[OF nonempty, unfolded run(4)]] unfolding \<A>_eps_def by simp
    qed
  qed
  hence "epsilon_closure 2 \<A>_eps \<subseteq> {1, 2}" using epsilon_closure_sub_states[OF \<A>_eps_well_defined, of 2] unfolding \<A>_eps_def by auto
  thus ?thesis using sub by blast
qed

text \<open>Example of iterative epsilon closure\<close>
proposition \<A>_eps_epsilon_closure_iterative_0: "epsilon_closure_iterative 0 \<A>_eps = epsilon_closure 0 \<A>_eps"
  using \<A>_eps_epsilon_closure_0 unfolding epsilon_closure_iterative_def \<A>_eps_def by auto

proposition \<A>_eps_epsilon_closure_iterative_1: "epsilon_closure_iterative 1 \<A>_eps = epsilon_closure 1 \<A>_eps"
  using \<A>_eps_epsilon_closure_1 unfolding epsilon_closure_iterative_def \<A>_eps_def by force

proposition \<A>_eps_epsilon_closure_iterative_2: "epsilon_closure_iterative 2 \<A>_eps = epsilon_closure 2 \<A>_eps"
  using \<A>_eps_epsilon_closure_2 unfolding epsilon_closure_iterative_def \<A>_eps_def by force

definition \<A>_eps_free :: "(nat, nat) automaton" where "\<A>_eps_free = Automaton {0, 1, 2} {0, 1} {(0, 1, 0), (0, 0, 1), (0, 0, 2), (1, 0, 2), (1, 1, 0), (2, 1, 0), (2, 0, 2)} 0 {0, 2}"

proposition \<A>_eps_free_well_defined: "automaton_well_defined \<A>_eps_free"
  unfolding \<A>_eps_free_def automaton_well_defined_def by auto

theorem \<A>_eps_free_correctness: "\<A>_eps_free = epsilon_automaton_to_automaton \<A>_eps"
proof -
  let ?\<A> = "epsilon_automaton_to_automaton \<A>_eps"
  have trans_0: "{(0, a, s2) | s1 s2 a . s1 \<in> epsilon_closure 0 \<A>_eps \<and> (s1, Inl a, s2) \<in> transitions \<A>_eps} = {(0 :: nat, 1, 0), (0, 0, 1), (0, 0, 2)}" using \<A>_eps_epsilon_closure_0 unfolding \<A>_eps_def by auto
  have trans_1: "{(1, a, s2) | s1 s2 a . s1 \<in> epsilon_closure 1 \<A>_eps \<and> (s1, Inl a, s2) \<in> transitions \<A>_eps} = {(1 :: nat, 1, 0), (1, 0, 2)}" using \<A>_eps_epsilon_closure_1 unfolding \<A>_eps_def by auto
  have trans_2: "{(2, a, s2) | s1 s2 a . s1 \<in> epsilon_closure 2 \<A>_eps \<and> (s1, Inl a, s2) \<in> transitions \<A>_eps} = {(2 :: nat, 1, 0), (2, 0, 2)}" using \<A>_eps_epsilon_closure_2 unfolding \<A>_eps_def by force
  have "transitions ?\<A> = (\<Union> s \<in> {0, 1, 2} . {(s, a, s2) | s1 s2 a . s1 \<in> epsilon_closure s \<A>_eps \<and> (s1, Inl a, s2) \<in> transitions \<A>_eps})" unfolding epsilon_automaton_to_automaton_def \<A>_eps_def by auto
  also have "... = {(0, 1, 0), (0, 0, 1), (0, 0, 2)} \<union> {(1, 1, 0), (1, 0, 2)} \<union> {(2, 1, 0), (2, 0, 2)}" using trans_0 trans_1 trans_2 by force
  finally have "transitions \<A>_eps_free = transitions ?\<A>" unfolding \<A>_eps_free_def by auto
  moreover have "states \<A>_eps_free = states ?\<A>" "initial_state \<A>_eps_free = initial_state ?\<A>" unfolding \<A>_eps_free_def epsilon_automaton_to_automaton_def \<A>_eps_def by simp+
  moreover have "alphabet \<A>_eps_free = alphabet ?\<A>" unfolding \<A>_eps_free_def epsilon_automaton_to_automaton_def epsilon_free_alphabet_def \<A>_eps_def by auto
  moreover have "accepting_states \<A>_eps_free = accepting_states ?\<A>" using \<A>_eps_epsilon_closure_0 \<A>_eps_epsilon_closure_1 \<A>_eps_epsilon_closure_2 unfolding \<A>_eps_free_def epsilon_automaton_to_automaton_def \<A>_eps_def by force
  ultimately show ?thesis using automaton.expand[of \<A>_eps_free ?\<A>] by blast
qed

corollary \<A>_eps_free_language_correctness: "language_auto \<A>_eps_free = epsilon_free_language (language_auto \<A>_eps)"
  using epsilon_automaton_to_automaton_language_correctness[OF \<A>_eps_well_defined, folded \<A>_eps_free_correctness] .




text \<open>Example of a nonminimal automaton\<close>
definition \<A>_nonminimal :: "(nat, nat) automaton" where "\<A>_nonminimal = Automaton {0, 1, 2} {0, 1} {(0, 0, 2), (0, 1, 0), (1, 0, 2), (1, 1, 0), (2, 0, 2), (2, 1, 0)} 0 {2}"

proposition \<A>_nonminimal_well_defined_deterministic_complete: "automaton_well_defined \<A>_nonminimal \<and> deterministic_complete_property \<A>_nonminimal"
  unfolding automaton_well_defined_def \<A>_nonminimal_def deterministic_complete_property_def by force

definition \<A>_nonminimal_rev1 :: "(nat, nat) multi_initial_automaton" where "\<A>_nonminimal_rev1 = Multi_Initial_Automaton {0, 1, 2} {0, 1} {(2, 0, 0), (0, 1, 0), (2, 0, 1), (0, 1, 1), (2, 0, 2), (0, 1, 2)} {2} {0}"

proposition \<A>_nonminimal_rev1_well_defined: "automaton_well_defined_multi \<A>_nonminimal_rev1"
  unfolding automaton_well_defined_multi_def \<A>_nonminimal_rev1_def by auto

theorem \<A>_nonminimal_rev1_correctness: "\<A>_nonminimal_rev1 = reversal_automaton \<A>_nonminimal"
proof -
  let ?\<A> = "reversal_automaton \<A>_nonminimal"
  have props: "transitions \<A>_nonminimal = {(0, 0, 2), (0, 1, 0), (1, 0, 2), (1, 1, 0), (2, 0, 2), (2, 1, 0)}" unfolding \<A>_nonminimal_def by simp
  have "{(s2, a, s1) . (s1, a, s2) \<in> transitions \<A>_nonminimal} = image (\<lambda>(s1, a, s2). (s2, a, s1)) (transitions \<A>_nonminimal)" by force
  also have "... = {(2, 0, 0), (0, 1, 0), (2, 0, 1), (0, 1, 1), (2, 0, 2), (0, 1, 2)}" unfolding props by auto
  finally have "transitions_multi ?\<A> = {(2, 0, 0), (0, 1, 0), (2, 0, 1), (0, 1, 1), (2, 0, 2), (0, 1, 2)}" unfolding reversal_automaton_def by force
  hence "transitions_multi \<A>_nonminimal_rev1 = transitions_multi ?\<A>" unfolding \<A>_nonminimal_rev1_def by simp
  moreover have "states_multi \<A>_nonminimal_rev1 = states_multi ?\<A>" "alphabet_multi \<A>_nonminimal_rev1 = alphabet_multi ?\<A>" "initial_states_multi \<A>_nonminimal_rev1 = initial_states_multi ?\<A>" "accepting_states_multi \<A>_nonminimal_rev1 = accepting_states_multi ?\<A>" unfolding \<A>_nonminimal_rev1_def reversal_automaton_def \<A>_nonminimal_def by simp+
  ultimately show ?thesis using multi_initial_automaton.expand[of \<A>_nonminimal_rev1 "reversal_automaton \<A>_nonminimal"] by blast
qed

definition \<delta>_\<A>_nonminimal_pow1 :: "(nat states, nat) transitions" where "\<delta>_\<A>_nonminimal_pow1 = {({}, 0, {}), ({}, 1, {}), ({0}, 0, {}), ({0}, 1, {0, 1, 2}), ({1}, 0, {}), ({1}, 1, {}), ({2}, 0, {0, 1, 2}), ({2}, 1, {}), ({0, 1}, 0, {}), ({0, 1}, 1, {0, 1, 2}), ({0, 2}, 0, {0, 1, 2}), ({0, 2}, 1, {0, 1, 2}), ({1, 2}, 0, {0, 1, 2}), ({1, 2}, 1, {}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}"

definition \<A>_nonminimal_pow1 :: "(nat states, nat) automaton" where "\<A>_nonminimal_pow1 = Automaton {{}, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} {0, 1} \<delta>_\<A>_nonminimal_pow1 {2} {{0}, {0, 1}, {0, 2}, {0, 1, 2}}"

proposition \<A>_nonminimal_pow1_well_defined: "automaton_well_defined \<A>_nonminimal_pow1"
proof -
  let ?\<A> = "\<A>_nonminimal_pow1"
  have props: "states ?\<A> = {{}, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}" "alphabet ?\<A> = {0, 1}" "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({0}, 0, {}), ({0}, 1, {0, 1, 2}), ({1}, 0, {}), ({1}, 1, {}), ({2}, 0, {0, 1, 2}), ({2}, 1, {}), ({0, 1}, 0, {}), ({0, 1}, 1, {0, 1, 2}), ({0, 2}, 0, {0, 1, 2}), ({0, 2}, 1, {0, 1, 2}), ({1, 2}, 0, {0, 1, 2}), ({1, 2}, 1, {}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}" unfolding \<A>_nonminimal_pow1_def  \<delta>_\<A>_nonminimal_pow1_def by simp+
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "\<forall> (S1, a, S2) \<in> transitions ?\<A> . S1 \<in> states ?\<A> \<and> a \<in> alphabet ?\<A> \<and> S2 \<in> states ?\<A>" unfolding props by fastforce+
  moreover have  "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" unfolding \<A>_nonminimal_pow1_def by simp+
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

theorem \<A>_nonminimal_pow1_correctness: "\<A>_nonminimal_pow1 = powerset_automaton_multi \<A>_nonminimal_rev1"
proof -
  let ?\<A> = "\<A>_nonminimal_rev1"
  let ?\<P> = "powerset_automaton_multi ?\<A>"
  let ?T = "{(S1, a, S2) . S1 \<in> Pow (states_multi ?\<A>) \<and> a \<in> alphabet_multi ?\<A> \<and> S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions_multi ?\<A>}}"
  have pow_2: "Pow {2} = {{}, {2}}" using Pow_insert[of "2::nat" "{}", unfolded Pow_empty] by blast
  have pow_12: "Pow {1 :: nat, 2} = {{}, {1}, {2}, {1, 2}}" using Pow_insert[of "1::nat" "{2}", unfolded pow_2] by force
  have states: "Pow (states_multi ?\<A>) = {{}, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}" using Pow_insert[of "0::nat" "{1, 2}", unfolded pow_12] unfolding \<A>_nonminimal_rev1_def by auto
  have next_0: "\<forall> S . {s2 . \<exists> s1 \<in> S . (s1, 0, s2) \<in> transitions_multi ?\<A>} = (if 2 \<in> S then {0, 1, 2} else {})" unfolding \<A>_nonminimal_rev1_def by force
  have "\<forall> s1 s2 . (s1, 1, s2) \<in> transitions_multi ?\<A> \<longleftrightarrow> s1 = 0 \<and> s2 \<in> {0, 1, 2}" unfolding \<A>_nonminimal_rev1_def by auto
  hence next_1: "\<forall> S . {s2 . \<exists> s1 \<in> S . (s1, 1, s2) \<in> transitions_multi ?\<A>} = (if 0 \<in> S then {0, 1, 2} else {})" by auto
  {
    fix tr assume "tr \<in> ?T"
    then obtain S1 a S2 where tr: "tr = (S1, a, S2)" "S1 \<in> Pow (states_multi ?\<A>)" "a \<in> alphabet_multi ?\<A>" "S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions_multi ?\<A>}" by auto
    have S1: "S1 \<in> {{}, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}" using tr(2) unfolding states by simp
    have a: "a = 0 \<or> a = 1" using tr(3) unfolding \<A>_nonminimal_rev1_def by simp
    have "tr \<in> \<delta>_\<A>_nonminimal_pow1"
    proof (cases "a = 0")
      case True show ?thesis using tr(1)[unfolded True tr(4)[unfolded True next_0[rule_format, of S1]]] S1 unfolding \<delta>_\<A>_nonminimal_pow1_def by force
    next
      case False
      hence a1: "a = 1" using a by simp
      show ?thesis using tr(1)[unfolded a1 tr(4)[unfolded a1 next_1[rule_format, of S1]]] S1 unfolding \<delta>_\<A>_nonminimal_pow1_def by auto
    qed
  }
  hence sub: "?T \<subseteq> \<delta>_\<A>_nonminimal_pow1" by blast
  moreover {
    fix tr assume tr: "tr \<in> \<delta>_\<A>_nonminimal_pow1"
    obtain S1 a S2 where equi: "tr = (S1, a, S2)" by (cases tr) auto
    have S1: "S1 \<in> Pow (states_multi ?\<A>)" using tr[unfolded equi \<delta>_\<A>_nonminimal_pow1_def] unfolding states by fast
    have a: "a = 0 \<or> a = 1" using tr[unfolded equi \<delta>_\<A>_nonminimal_pow1_def] by fast
    have S2: "S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions_multi ?\<A>}"
    proof (cases "a = 0")
      case True
      have "S2 = (if 2 \<in> S1 then {0, 1, 2} else {})" using tr[unfolded True equi \<delta>_\<A>_nonminimal_pow1_def] by auto
      thus ?thesis using next_0[rule_format, of S1] True by simp
    next
      case False
      hence a1: "a = 1" using a by simp
      have "S2 = (if 0 \<in> S1 then {0, 1, 2} else {})" using tr[unfolded a1 equi \<delta>_\<A>_nonminimal_pow1_def] by force
      thus ?thesis using next_1[rule_format, of S1] a1 by simp
    qed
    hence "tr \<in> ?T" using S1 a unfolding equi \<A>_nonminimal_rev1_def by force
  }
  ultimately have "?T = \<delta>_\<A>_nonminimal_pow1" by force
  hence trans: "transitions \<A>_nonminimal_pow1 = transitions ?\<P>" unfolding \<A>_nonminimal_pow1_def powerset_automaton_multi_def by auto
  have "accepting_states_multi ?\<A> = {0}" unfolding \<A>_nonminimal_rev1_def by auto
  hence "accepting_states ?\<P> = {S \<in> {{}, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} . S \<inter> {0} \<noteq> {}}" unfolding states powerset_automaton_multi_def by auto
  also have acc_states_P: "... = {{0}, {0, 1}, {0, 2}, {0, 1, 2}}" by fast
  finally have "accepting_states ?\<P> = accepting_states \<A>_nonminimal_pow1" unfolding \<A>_nonminimal_pow1_def acc_states_P by auto
  moreover have "states \<A>_nonminimal_pow1 = states ?\<P>" using states unfolding \<A>_nonminimal_pow1_def powerset_automaton_multi_def \<A>_nonminimal_rev1_def by simp
  moreover have "alphabet \<A>_nonminimal_pow1 = alphabet ?\<P>" "initial_state \<A>_nonminimal_pow1 = initial_state ?\<P>" unfolding \<A>_nonminimal_pow1_def powerset_automaton_multi_def \<A>_nonminimal_rev1_def by simp+
  ultimately show ?thesis using trans automaton.expand[of \<A>_nonminimal_pow1 ?\<P>] by blast
qed

proposition \<A>_nonminimal_pow1_reachable_states_iterative: "reachable_states_iterative \<A>_nonminimal_pow1 = {{2}, {0, 1, 2}, {}}"
proof -
  let ?\<A> = "\<A>_nonminimal_pow1"
  let ?next = "\<lambda>S . {s2 \<in> states ?\<A> . \<exists> s1 a . s1 \<in> S \<and> (s1, a, s2) \<in> transitions ?\<A>}"
  have states: "{} \<in> states ?\<A>" "{0, 1, 2} \<in> states ?\<A>" unfolding \<A>_nonminimal_pow1_def by simp+
  have trans: "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({0}, 0, {}), ({0}, 1, {0, 1, 2}), ({1}, 0, {}), ({1}, 1, {}), ({2}, 0, {0, 1, 2}), ({2}, 1, {}), ({0, 1}, 0, {}), ({0, 1}, 1, {0, 1, 2}), ({0, 2}, 0, {0, 1, 2}), ({0, 2}, 1, {0, 1, 2}), ({1, 2}, 0, {0, 1, 2}), ({1, 2}, 1, {}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}" unfolding \<A>_nonminimal_pow1_def \<delta>_\<A>_nonminimal_pow1_def by auto
  have next_0: "?next {{2}} = {{}, {0, 1, 2}}" "?next {{}} = {{}}" using states unfolding trans by force+
  have equi: "?next {{}, {0, 1, 2}} = ?next {{}} \<union> ?next {{0, 1, 2}}" by auto
  have trans_full: "({0, 1, 2}, 0, {0, 1, 2}) \<in> transitions ?\<A>" "({0, 1, 2}, 1, {0, 1, 2}) \<in> transitions ?\<A>" unfolding trans by fast+
  have "\<forall> a s2 . ({0, 1, 2}, a, s2) \<in> transitions ?\<A> \<longrightarrow> s2 = {0, 1, 2}" unfolding trans by fastforce
  hence "?next {{0, 1, 2}} = {{0, 1, 2}}" using states(2) trans_full by blast
  hence next_R: "?next {{}, {0, 1, 2}} = {{}, {0, 1, 2}}" using next_0 equi by auto
  have fixed: "reachable_states_iterative_helper n ?\<A> {{}, {0, 1, 2}} = {{}, {0, 1, 2}}" for n using next_R by (induction n) auto
  have fin: "finite (states_multi \<A>_nonminimal_rev1)" "card (states_multi \<A>_nonminimal_rev1) = Suc (Suc (Suc 0))" unfolding \<A>_nonminimal_rev1_def by simp+
  have "card (states ?\<A>) = Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0)))))))" using card_Pow[OF fin(1), unfolded fin(2)] unfolding \<A>_nonminimal_pow1_correctness powerset_automaton_multi_def by simp
  moreover have "initial_state ?\<A> = {2}" unfolding \<A>_nonminimal_pow1_def by simp
  ultimately show ?thesis using next_0(1) fixed[rule_format, of "Suc (Suc (Suc (Suc (Suc (Suc 0)))))"] unfolding reachable_states_iterative_def by auto
qed

corollary \<A>_nonminimal_pow1_reachable_states: "reachable_states \<A>_nonminimal_pow1 = {{2}, {0, 1, 2}, {}}"
  using reachable_states_iterative_correctness[OF \<A>_nonminimal_pow1_well_defined, unfolded \<A>_nonminimal_pow1_reachable_states_iterative] .

definition \<A>_nonminimal_step1 :: "(nat states, nat) automaton" where "\<A>_nonminimal_step1 = Automaton {{2}, {0, 1, 2}, {}} {0, 1} {({}, 0, {}), ({}, 1, {}), ({2}, 1, {}), ({2}, 0, {0, 1, 2}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})} {2} {{0, 1, 2}}"

proposition \<A>_nonminimal_step1_well_defined: "automaton_well_defined \<A>_nonminimal_step1"
proof -
  let ?\<A> = "\<A>_nonminimal_step1"
  have props: "states ?\<A> = {{2}, {0, 1, 2}, {}}" "alphabet ?\<A> = {0, 1}" "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({2}, 1, {}), ({2}, 0, {0, 1, 2}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}" unfolding \<A>_nonminimal_step1_def by simp+
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "\<forall> (S1, a, S2) \<in> transitions ?\<A> . S1 \<in> states ?\<A> \<and> a \<in> alphabet ?\<A> \<and> S2 \<in> states ?\<A>" unfolding props by auto
  moreover have "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" unfolding \<A>_nonminimal_step1_def by simp+
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

theorem \<A>_nonminimal_step1_correctness: "reachable_automaton \<A>_nonminimal_pow1 = \<A>_nonminimal_step1"
proof -
  let ?\<A> = "\<A>_nonminimal_pow1"
  let ?T = "{({}, 0, {}), ({}, 1, {}), ({2}, 0, {0, 1, 2}), ({2}, 1, {}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}"
  have reach: "\<forall> S . reachable_state S ?\<A> \<longleftrightarrow> S \<in> {{2}, {0, 1, 2}, {}}" using \<A>_nonminimal_pow1_reachable_states unfolding reachable_states_def by blast
  have trans: "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({0}, 0, {}), ({0}, 1, {0, 1, 2}), ({1}, 0, {}), ({1}, 1, {}), ({2}, 0, {0, 1, 2}), ({2}, 1, {}), ({0, 1}, 0, {}), ({0, 1}, 1, {0, 1, 2}), ({0, 2}, 0, {0, 1, 2}), ({0, 2}, 1, {0, 1, 2}), ({1, 2}, 0, {0, 1, 2}), ({1, 2}, 1, {}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}" unfolding \<A>_nonminimal_pow1_def \<delta>_\<A>_nonminimal_pow1_def by auto
  {
    fix tr assume "tr \<in> {(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}"
    then obtain S1 a S2 where tr: "tr = (S1, a, S2)" "(S1, a, S2) \<in> transitions ?\<A>" "reachable_state S1 ?\<A>" "reachable_state S2 ?\<A>" by auto
    consider "S1 = {}" | "S1 = {2}" | "S1 = {0, 1, 2}" using tr(3)[unfolded reach[rule_format, of S1]] by auto
    hence "tr \<in> ?T"
    proof cases
      case 1 thus ?thesis using tr(1,2) unfolding trans by auto
    next
      case 2
      have "({2} :: nat states) \<notin> {{}, {0}, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}" by auto
      hence "a = 0 \<and> S2 = {0, 1, 2} \<or> a = 1 \<and> S2 = {}" using tr(2)[unfolded 2 trans] by fast
      thus ?thesis using tr(1)[unfolded 2] by auto
    next
      case 3
      have "({0, 1, 2} :: nat states) \<notin> {{}, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}" by fastforce
      hence "a = 0 \<and> S2 = {0, 1, 2} \<or> a = 1 \<and> S2 = {0, 1, 2}" using tr(2)[unfolded 3 trans] by fast
      thus ?thesis using tr(1)[unfolded 3] by auto
    qed
  }
  hence sub: "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>} \<subseteq> ?T"   using subsetI[of "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}" ?T] by fast
  {
    fix tr :: "(nat states, nat) transition" assume tr: "tr \<in> ?T"
    hence transition: "tr \<in> transitions ?\<A>" unfolding trans by fast
    obtain S1 a S2 where equi: "tr = (S1, a, S2)" by (cases tr) auto
    hence props: "S1 \<in> {{2}, {0, 1, 2}, {}}" "S2 \<in> {{2}, {0, 1, 2}, {}}" using tr by fast+
    have "reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>" using props(1)[folded reach[rule_format, of S1]] props(2)[folded reach[rule_format, of S2]] by auto
    hence "tr \<in> {(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}" using transition equi by fast
  }
  hence "?T \<subseteq> {(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}" using subsetI[of ?T "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}"] by fast
  hence "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>} = ?T" using sub by blast
  hence "transitions (reachable_automaton ?\<A>) = ?T" unfolding reachable_automaton_def by simp
  also have "... = transitions \<A>_nonminimal_step1" unfolding \<A>_nonminimal_step1_def by force
  finally have trans: "transitions (reachable_automaton ?\<A>) = transitions \<A>_nonminimal_step1" .
  have acc: "accepting_states ?\<A> = {{0}, {0, 1}, {0, 2}, {0, 1, 2}}" unfolding \<A>_nonminimal_pow1_def by force
  have "accepting_states (reachable_automaton ?\<A>) = accepting_states ?\<A> \<inter> reachable_states ?\<A>" unfolding reachable_automaton_def by force
  also have "... = {{0, 1, 2}}" unfolding acc \<A>_nonminimal_pow1_reachable_states by simp
  also have "... = accepting_states \<A>_nonminimal_step1" unfolding \<A>_nonminimal_step1_def by force
  finally have "accepting_states (reachable_automaton ?\<A>) = accepting_states \<A>_nonminimal_step1" .
  moreover have "states (reachable_automaton ?\<A>) = states \<A>_nonminimal_step1" using \<A>_nonminimal_pow1_reachable_states unfolding reachable_automaton_def \<A>_nonminimal_step1_def by simp
  moreover have "alphabet (reachable_automaton ?\<A>) = alphabet \<A>_nonminimal_step1" "initial_state (reachable_automaton ?\<A>) = initial_state \<A>_nonminimal_step1" unfolding reachable_automaton_def \<A>_nonminimal_pow1_def \<A>_nonminimal_step1_def by simp+
  ultimately show ?thesis using trans automaton.expand[of "reachable_automaton ?\<A>" \<A>_nonminimal_step1] by blast
qed

definition \<A>_nonminimal_rev2 :: "(nat states, nat) multi_initial_automaton" where "\<A>_nonminimal_rev2 = Multi_Initial_Automaton {{2}, {0, 1, 2}, {}} {0, 1} {({}, 0, {}), ({}, 1, {}), ({}, 1, {2}), ({0, 1, 2}, 0, {2}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})} {{0, 1, 2}} {{2}}"

proposition \<A>_nonminimal_rev2_well_defined: "automaton_well_defined_multi \<A>_nonminimal_rev2"
proof -
  let ?\<A> = "\<A>_nonminimal_rev2"
  have props: "states_multi ?\<A> = {{2}, {0, 1, 2}, {}}" "alphabet_multi ?\<A> = {0, 1}" "transitions_multi ?\<A> = {({}, 0, {}), ({}, 1, {}), ({}, 1, {2}), ({0, 1, 2}, 0, {2}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}" unfolding \<A>_nonminimal_rev2_def by simp+
  have "finite (states_multi ?\<A>)" "finite (alphabet_multi ?\<A>)" "\<forall> (S1, a, S2) \<in> transitions_multi ?\<A> . S1 \<in> states_multi ?\<A> \<and> a \<in> alphabet_multi ?\<A> \<and> S2 \<in> states_multi ?\<A>" unfolding props by auto
  moreover have "initial_states_multi ?\<A> \<subseteq> states_multi ?\<A>" "accepting_states_multi ?\<A> \<subseteq> states_multi ?\<A>" unfolding \<A>_nonminimal_rev2_def by simp+
  ultimately show ?thesis unfolding automaton_well_defined_multi_def by blast
qed

theorem \<A>_nonminimal_rev2_correctness: "\<A>_nonminimal_rev2 = reversal_automaton \<A>_nonminimal_step1"
proof -
  let ?\<A> = "reversal_automaton \<A>_nonminimal_step1"
  have props: "transitions \<A>_nonminimal_step1 = {({}, 0, {}), ({}, 1, {}), ({2}, 1, {}), ({2}, 0, {0, 1, 2}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}" unfolding \<A>_nonminimal_step1_def by force
  have "{(s2, a, s1) . (s1, a, s2) \<in> transitions \<A>_nonminimal_step1} = image (\<lambda>(s1, a, s2). (s2, a, s1)) (transitions \<A>_nonminimal_step1)" by force
  also have "... = {({}, 0, {}), ({}, 1, {}), ({}, 1, {2}), ({0, 1, 2}, 0, {2}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}" unfolding props by simp
  finally have "transitions_multi ?\<A> = {({}, 0, {}), ({}, 1, {}), ({}, 1, {2}), ({0, 1, 2}, 0, {2}), ({0, 1, 2}, 0, {0, 1, 2}), ({0, 1, 2}, 1, {0, 1, 2})}" unfolding reversal_automaton_def by simp
  hence "transitions_multi \<A>_nonminimal_rev2 = transitions_multi ?\<A>" unfolding \<A>_nonminimal_rev2_def by force
  moreover have "states_multi \<A>_nonminimal_rev2 = states_multi ?\<A>" "alphabet_multi \<A>_nonminimal_rev2 = alphabet_multi ?\<A>" "initial_states_multi \<A>_nonminimal_rev2 = initial_states_multi ?\<A>" "accepting_states_multi \<A>_nonminimal_rev2 = accepting_states_multi ?\<A>" unfolding \<A>_nonminimal_rev2_def reversal_automaton_def \<A>_nonminimal_step1_def by simp+
  ultimately show ?thesis using multi_initial_automaton.expand[of \<A>_nonminimal_rev2 ?\<A>] by blast
qed

definition \<delta>_\<A>_nonminimal_pow2 :: "((nat states) states, nat) transitions" where "\<delta>_\<A>_nonminimal_pow2 = {({}, 0, {}), ({}, 1, {}), ({{2}}, 0, {}), ({{2}}, 1, {}), ({{0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{0, 1, 2}}, 1, {{0, 1, 2}}), ({{}}, 0, {{}}), ({{}}, 1, {{}, {2}}), ({{}, {2}}, 0, {{}}), ({{}, {2}}, 1, {{}, {2}}), ({{}, {0, 1, 2}}, 0, {{}, {2}, {0, 1, 2}}), ({{}, {0, 1, 2}}, 1, {{}, {2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 1, {{0, 1, 2}}), ({{}, {2}, {0, 1, 2}}, 0, {{}, {2}, {0, 1, 2}}), ({{}, {2}, {0, 1, 2}}, 1, {{}, {2}, {0, 1, 2}})}"

definition \<A>_nonminimal_pow2 :: "((nat states) states, nat) automaton" where "\<A>_nonminimal_pow2 = Automaton {{}, {{}}, {{2}}, {{0, 1, 2}}, {{}, {2}}, {{}, {0, 1, 2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}} {0, 1} \<delta>_\<A>_nonminimal_pow2 {{0, 1, 2}} {{{2}}, {{}, {2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}}"

proposition \<A>_nonminimal_pow2_well_defined: "automaton_well_defined \<A>_nonminimal_pow2"
proof -
  let ?\<A> = "\<A>_nonminimal_pow2"
  have props: "states ?\<A> = {{}, {{}}, {{2}}, {{0, 1, 2}}, {{}, {2}}, {{}, {0, 1, 2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}}" "alphabet ?\<A> = {0, 1}" "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({{2}}, 0, {}), ({{2}}, 1, {}), ({{0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{0, 1, 2}}, 1, {{0, 1, 2}}), ({{}}, 0, {{}}), ({{}}, 1, {{}, {2}}), ({{}, {2}}, 0, {{}}), ({{}, {2}}, 1, {{}, {2}}), ({{}, {0, 1, 2}}, 0, {{}, {2}, {0, 1, 2}}), ({{}, {0, 1, 2}}, 1, {{}, {2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 1, {{0, 1, 2}}), ({{}, {2}, {0, 1, 2}}, 0, {{}, {2}, {0, 1, 2}}), ({{}, {2}, {0, 1, 2}}, 1, {{}, {2}, {0, 1, 2}})}" unfolding \<A>_nonminimal_pow2_def \<delta>_\<A>_nonminimal_pow2_def by simp+
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "\<forall> (S1, a, S2) \<in> transitions ?\<A> . S1 \<in> states ?\<A> \<and> a \<in> alphabet ?\<A> \<and> S2 \<in> states ?\<A>" unfolding props by fastforce+
  moreover have "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" unfolding \<A>_nonminimal_pow2_def by simp+
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

theorem \<A>_nonminimal_pow2_correctness: "\<A>_nonminimal_pow2 = powerset_automaton_multi \<A>_nonminimal_rev2"
proof -
  let ?\<A> = "\<A>_nonminimal_rev2"
  let ?\<P> = "powerset_automaton_multi ?\<A>"
  let ?T = "{(S1, a, S2) . S1 \<in> Pow (states_multi ?\<A>) \<and> a \<in> alphabet_multi ?\<A> \<and> S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions_multi ?\<A>}}"
  have pow_U: "Pow {{0::nat, 1, 2}} = {{}, {{0, 1, 2}}}" using Pow_insert[of "{0::nat, 1, 2}" "{}", unfolded Pow_empty] by auto
  have pow_BU: "Pow {{2::nat}, {0, 1, 2}} = {{}, {{2}}, {{0, 1, 2}}, {{2}, {0, 1, 2}}}" using Pow_insert[of "{2::nat}" "{{0, 1, 2}}", unfolded pow_U] by auto
  have insert_empty: "image (insert ({} :: nat states)) {{}, {{2}}, {{0, 1, 2}}, {{2}, {0, 1, 2}}} = {{{}}, {{}, {2}}, {{}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}}" by simp
  have states_A: "states_multi ?\<A> = {{}, {2}, {0, 1, 2}}" unfolding \<A>_nonminimal_rev2_def by auto
  have union: "{{}, {{2}}, {{0, 1, 2}}, {{2}, {0, 1, 2}}} \<union> {{{}}, {{}, {2}}, {{}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}} = {{}, {{}}, {{2}}, {{0, 1, 2}}, {{}, {2}}, {{}, {0, 1, 2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}}" by fast
  have "Pow (states_multi ?\<A>) = Pow {{}, {2}, {0, 1, 2}}" unfolding states_A by simp
  hence states: "Pow (states_multi ?\<A>) = {{}, {{}}, {{2}}, {{0, 1, 2}}, {{}, {2}}, {{}, {0, 1, 2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}}" using Pow_insert[of "{} :: nat states" "{{2}, {0, 1, 2}}", unfolded pow_BU insert_empty union] by presburger
  have trans_0: "\<forall> s1 s2 . (s1, 0, s2) \<in> transitions_multi ?\<A> \<longleftrightarrow> (s1 = {} \<and> s2 = {}) \<or> (s1 = {0, 1, 2} \<and> s2 \<in> {{2}, {0, 1, 2}})" unfolding \<A>_nonminimal_rev2_def by auto
  {
    fix S
    have "{s2 . \<exists> s1 \<in> S . (s1, 0, s2) \<in> transitions_multi ?\<A>} = {s2 . ({} \<in> S \<and> s2 = {}) \<or> ({0, 1, 2} \<in> S \<and> s2 \<in> {{2}, {0, 1, 2}})}" using trans_0[rule_format] by force
    also have "... = (if {} \<in> S then {{}} else {}) \<union> (if {0, 1, 2} \<in> S then {{2}, {0, 1, 2}} else {})" by force
    finally have "{s2 . \<exists> s1 \<in> S . (s1, 0, s2) \<in> transitions_multi ?\<A>} = (if {} \<in> S then {{}} else {}) \<union> (if {0, 1, 2} \<in> S then {{2}, {0, 1, 2}} else {})" .
  }
  hence next_0: "\<forall> S . {s2 . \<exists> s1 \<in> S . (s1, 0, s2) \<in> transitions_multi ?\<A>} = (if {} \<in> S then {{}} else {}) \<union> (if {0, 1, 2} \<in> S then {{2}, {0, 1, 2}} else {})" by blast
  have trans_1: "\<forall> s1 s2 . (s1, 1, s2) \<in> transitions_multi ?\<A> \<longleftrightarrow> (s1 = {} \<and> s2 \<in> {{}, {2}}) \<or> (s1 = {0, 1, 2} \<and> s2 = {0, 1, 2})" unfolding \<A>_nonminimal_rev2_def by auto
  {
    fix S
    have "{s2 . \<exists> s1 \<in> S . (s1, 1, s2) \<in> transitions_multi ?\<A>} = {s2 . ({} \<in> S \<and> s2 \<in> {{}, {2}}) \<or> ({0, 1, 2} \<in> S \<and> s2 = {0, 1, 2})}" using trans_1[rule_format] by force
    also have "... = (if {} \<in> S then {{}, {2}} else {}) \<union> (if {0, 1, 2} \<in> S then {{0, 1, 2}} else {})" by force
    finally have "{s2 . \<exists> s1 \<in> S . (s1, 1, s2) \<in> transitions_multi ?\<A>} = (if {} \<in> S then {{}, {2}} else {}) \<union> (if {0, 1, 2} \<in> S then {{0, 1, 2}} else {})" .
  }
  hence next_1: "\<forall> S . {s2 . \<exists> s1 \<in> S . (s1, 1, s2) \<in> transitions_multi ?\<A>} = (if {} \<in> S then {{}, {2}} else {}) \<union> (if {0, 1, 2} \<in> S then {{0, 1, 2}} else {})" by blast
  {
    fix tr assume "tr \<in> ?T"
    then obtain S1 a S2 where tr: "tr = (S1, a, S2)" "S1 \<in> Pow (states_multi ?\<A>)" "a \<in> alphabet_multi ?\<A>" "S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions_multi ?\<A>}" by blast
    have S1: "S1 \<in> {{}, {{}}, {{2}}, {{0, 1, 2}}, {{}, {2}}, {{}, {0, 1, 2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}}" using tr(2) unfolding states by blast
    have a: "a = 0 \<or> a = 1" using tr(3) unfolding \<A>_nonminimal_rev2_def by simp
    have "tr \<in> \<delta>_\<A>_nonminimal_pow2"
    proof (cases "a = 0")
      case True
      have S2: "S2 = (if {} \<in> S1 then {{}} else {}) \<union> (if {0, 1, 2} \<in> S1 then {{2}, {0, 1, 2}} else {})" using tr(4)[unfolded True next_0[rule_format, of S1]] .
      have "S1 = {} \<or> S1 = {{}} \<or> S1 = {{2}} \<or> S1 = {{0, 1, 2}} \<or> S1 = {{}, {2}} \<or> S1 = {{}, {0, 1, 2}} \<or> S1 = {{2}, {0, 1, 2}} \<or> S1 = {{}, {2}, {0, 1, 2}}" using S1 by fast
      then consider "S1 = {}" | "S1 = {{}}" | "S1 = {{2}}" | "S1 = {{0, 1, 2}}" | "S1 = {{}, {2}}" | "S1 = {{}, {0, 1, 2}}" | "S1 = {{2}, {0, 1, 2}}" | "S1 = {{}, {2}, {0, 1, 2}}" by fast
      thus ?thesis using tr(1)[unfolded True] S2 unfolding \<delta>_\<A>_nonminimal_pow2_def by (cases) auto
    next
      case False
      hence a1: "a = 1" using a by simp
      have S2: "S2 = (if {} \<in> S1 then {{}, {2}} else {}) \<union> (if {0, 1, 2} \<in> S1 then {{0, 1, 2}} else {})" using tr(4)[unfolded a1 next_1[rule_format, of S1]] .
      have "S1 = {} \<or> S1 = {{}} \<or> S1 = {{2}} \<or> S1 = {{0, 1, 2}} \<or> S1 = {{}, {2}} \<or> S1 = {{}, {0, 1, 2}} \<or> S1 = {{2}, {0, 1, 2}} \<or> S1 = {{}, {2}, {0, 1, 2}}" using S1 by fast
      then consider "S1 = {}" | "S1 = {{}}" | "S1 = {{2}}" | "S1 = {{0, 1, 2}}" | "S1 = {{}, {2}}" | "S1 = {{}, {0, 1, 2}}" | "S1 = {{2}, {0, 1, 2}}" | "S1 = {{}, {2}, {0, 1, 2}}" by fast
      thus ?thesis using tr(1)[unfolded a1] S2 unfolding \<delta>_\<A>_nonminimal_pow2_def by (cases) auto
    qed
  }
  hence sub: "?T \<subseteq> \<delta>_\<A>_nonminimal_pow2" using subsetI[of ?T "\<delta>_\<A>_nonminimal_pow2"] by fast
  moreover have "\<delta>_\<A>_nonminimal_pow2 \<subseteq> ?T" unfolding \<delta>_\<A>_nonminimal_pow2_def powerset_automaton_multi_def \<A>_nonminimal_rev2_def by auto
  ultimately have "?T = \<delta>_\<A>_nonminimal_pow2" by blast
  hence trans: "transitions \<A>_nonminimal_pow2 = transitions ?\<P>" unfolding \<A>_nonminimal_pow2_def powerset_automaton_multi_def by simp
  have "accepting_states_multi ?\<A> = {{2}}" unfolding \<A>_nonminimal_rev2_def by simp
  hence "accepting_states ?\<P> = {S \<in> {{}, {{}}, {{2}}, {{0, 1, 2}}, {{}, {2}}, {{}, {0, 1, 2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}} . S \<inter> {{2}} \<noteq> {}}" unfolding states powerset_automaton_multi_def by simp
  also have "... = {{{2}}, {{}, {2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}}" by fastforce
  finally have "accepting_states ?\<P> = accepting_states \<A>_nonminimal_pow2" unfolding \<A>_nonminimal_pow2_def by simp
  moreover have "states \<A>_nonminimal_pow2 = states ?\<P>" using states unfolding \<A>_nonminimal_pow2_def powerset_automaton_multi_def by simp
  moreover have "alphabet \<A>_nonminimal_pow2 = alphabet ?\<P>" "initial_state \<A>_nonminimal_pow2 = initial_state ?\<P>" unfolding \<A>_nonminimal_pow2_def powerset_automaton_multi_def \<A>_nonminimal_rev2_def by simp+
  ultimately show ?thesis using trans automaton.expand[of \<A>_nonminimal_pow2 ?\<P>] by blast
qed

proposition \<A>_nonminimal_pow2_reachable_states_iterative: "reachable_states_iterative \<A>_nonminimal_pow2 = {{{0, 1, 2}}, {{2}, {0, 1, 2}}}"
proof -
  let ?\<A> = "\<A>_nonminimal_pow2"
  let ?next = "\<lambda>S . {s2 \<in> states ?\<A> . \<exists> s1 a . s1 \<in> S \<and> (s1, a, s2) \<in> transitions ?\<A>}"
  have trans: "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({{2}}, 0, {}), ({{2}}, 1, {}), ({{0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{0, 1, 2}}, 1, {{0, 1, 2}}), ({{}}, 0, {{}}), ({{}}, 1, {{}, {2}}), ({{}, {2}}, 0, {{}}), ({{}, {2}}, 1, {{}, {2}}), ({{}, {0, 1, 2}}, 0, {{}, {2}, {0, 1, 2}}), ({{}, {0, 1, 2}}, 1, {{}, {2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 1, {{0, 1, 2}}), ({{}, {2}, {0, 1, 2}}, 0, {{}, {2}, {0, 1, 2}}), ({{}, {2}, {0, 1, 2}}, 1, {{}, {2}, {0, 1, 2}})}" unfolding \<A>_nonminimal_pow2_def \<delta>_\<A>_nonminimal_pow2_def by simp
  have trans_full_0: "({{0, 1, 2}}, 0, {{2}, {0, 1, 2}}) \<in> transitions ?\<A>" "({{0, 1, 2}}, 1, {{0, 1, 2}}) \<in> transitions ?\<A>" unfolding trans by force+
  have states_R: "{{0, 1, 2}} \<in> states ?\<A>" "{{2}, {0, 1, 2}} \<in> states ?\<A>" unfolding \<A>_nonminimal_pow2_def by simp+
  have imp_0: "\<forall> a s2 . ({{0, 1, 2}}, a, s2) \<in> transitions ?\<A> \<longrightarrow> s2 \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" unfolding trans by auto
  {
    fix s2 assume "s2 \<in> ?next {{{0, 1, 2}}}"
    then obtain s1 a where vars: "s1 \<in> {{{0, 1, 2}}}" "(s1, a, s2) \<in> transitions ?\<A>" by auto
    have equi: "s1 = {{0, 1, 2}}" using vars(1) by simp
    have "s2 \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" using imp_0[rule_format, of a s2, OF vars(2)[unfolded equi]] .
  }
  hence "?next {{{0, 1, 2}}} \<subseteq> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" using subsetI[of "?next {{{0, 1, 2}}}" "{{{0, 1, 2}}, {{2}, {0, 1, 2}}}"] by fast
  hence next_0: "?next {{{0, 1, 2}}} = {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" using trans_full_0 states_R by blast
  have trans_full_1: "({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}) \<in> transitions ?\<A>" "({{2}, {0, 1, 2}}, 1, {{0, 1, 2}}) \<in> transitions ?\<A>" unfolding trans by force+
  have imp_1: "\<forall> a s2 . ({{2}, {0, 1, 2}}, a, s2) \<in> transitions ?\<A> \<longrightarrow> s2 \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" unfolding trans by (simp add: doubleton_eq_iff)
  {
    fix s2 assume "s2 \<in> ?next {{{2}, {0, 1, 2}}}"
    then obtain s1 a where vars: "s1 \<in> {{{2}, {0, 1, 2}}}" "(s1, a, s2) \<in> transitions ?\<A>" by blast
    have equi: "s1 = {{2}, {0, 1, 2}}" using vars(1) by fast
    have "s2 \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" using imp_1[rule_format, of a s2, OF vars(2)[unfolded equi]] .
  }
  hence "?next {{{2}, {0, 1, 2}}} \<subseteq> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" using subsetI[of "?next {{{2}, {0, 1, 2}}}" "{{{0, 1, 2}}, {{2}, {0, 1, 2}}}"] by fast
  hence next_1: "?next {{{2}, {0, 1, 2}}} = {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" using trans_full_1 states_R by blast
  have "?next {{{0, 1, 2}}, {{2}, {0, 1, 2}}} = ?next {{{0, 1, 2}}} \<union> ?next {{{2}, {0, 1, 2}}}" by auto
  hence next_R: "?next {{{0, 1, 2}}, {{2}, {0, 1, 2}}} = {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" using next_0 next_1 by simp
  have fixed: "reachable_states_iterative_helper n ?\<A> {{{0, 1, 2}}, {{2}, {0, 1, 2}}} = {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" for n using next_R by (induction n) auto
  have fin: "finite (states_multi \<A>_nonminimal_rev2)" "card (states_multi \<A>_nonminimal_rev2) = Suc (Suc (Suc 0))" unfolding \<A>_nonminimal_rev2_def by simp+
  have "card (states ?\<A>) = Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0)))))))" using card_Pow[OF fin(1), unfolded fin(2)] unfolding \<A>_nonminimal_pow2_correctness powerset_automaton_multi_def by simp
  moreover have "initial_state ?\<A> = {{0, 1, 2}}" unfolding \<A>_nonminimal_pow2_def by simp
  ultimately show ?thesis using next_0 fixed[rule_format, of "Suc (Suc (Suc (Suc (Suc (Suc 0)))))"] unfolding reachable_states_iterative_def by force
qed

corollary \<A>_nonminimal_pow2_reachable_states: "reachable_states \<A>_nonminimal_pow2 = {{{0, 1, 2}}, {{2}, {0, 1, 2}}}"
  using reachable_states_iterative_correctness[OF \<A>_nonminimal_pow2_well_defined, unfolded \<A>_nonminimal_pow2_reachable_states_iterative] .

definition \<A>_nonminimal_min :: "((nat states) states, nat) automaton" where "\<A>_nonminimal_min = Automaton {{{0, 1, 2}}, {{2}, {0, 1, 2}}} {0, 1} {({{0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{0, 1, 2}}, 1, {{0, 1, 2}}), ({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 1, {{0, 1, 2}})} {{0, 1, 2}} {{{2}, {0, 1, 2}}}"

proposition \<A>_nonminimal_min_well_defined: "automaton_well_defined \<A>_nonminimal_min"
proof -
  let ?\<A> = "\<A>_nonminimal_min"
  have props: "states ?\<A> = {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" "alphabet ?\<A> = {0, 1}" "transitions ?\<A> = {({{0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{0, 1, 2}}, 1, {{0, 1, 2}}), ({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 1, {{0, 1, 2}})}" unfolding \<A>_nonminimal_min_def by simp+
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "\<forall> (S1, a, S2) \<in> transitions ?\<A> . S1 \<in> states ?\<A> \<and> a \<in> alphabet ?\<A> \<and> S2 \<in> states ?\<A>" unfolding props by auto
  moreover have "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" unfolding \<A>_nonminimal_min_def by simp+
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

theorem \<A>_nonminimal_min_correctness: "reachable_automaton \<A>_nonminimal_pow2 = \<A>_nonminimal_min"
proof -
  let ?\<A> = "\<A>_nonminimal_pow2"
  let ?\<R> = "\<A>_nonminimal_min"
  let ?T = "{({{0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{0, 1, 2}}, 1, {{0, 1, 2}}), ({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 1, {{0, 1, 2}})}"
  have "S \<in> reachable_states ?\<A> \<longleftrightarrow> S \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" for S using \<A>_nonminimal_pow2_reachable_states by auto
  hence reach: "reachable_state S ?\<A> \<longleftrightarrow> S \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" for S unfolding reachable_states_def by auto
  have trans: "transitions ?\<A> = {({}, 0, {}), ({}, 1, {}), ({{2}}, 0, {}), ({{2}}, 1, {}), ({{0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{0, 1, 2}}, 1, {{0, 1, 2}}), ({{}}, 0, {{}}), ({{}}, 1, {{}, {2}}), ({{}, {2}}, 0, {{}}), ({{}, {2}}, 1, {{}, {2}}), ({{}, {0, 1, 2}}, 0, {{}, {2}, {0, 1, 2}}), ({{}, {0, 1, 2}}, 1, {{}, {2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}), ({{2}, {0, 1, 2}}, 1, {{0, 1, 2}}), ({{}, {2}, {0, 1, 2}}, 0, {{}, {2}, {0, 1, 2}}), ({{}, {2}, {0, 1, 2}}, 1, {{}, {2}, {0, 1, 2}})}" unfolding \<A>_nonminimal_pow2_def \<delta>_\<A>_nonminimal_pow2_def by simp
  have trans_0: "\<forall> a S2 . ({{0, 1, 2}}, a, S2) \<in> transitions ?\<A> \<longleftrightarrow> (a = 0 \<and> S2 = {{2}, {0, 1, 2}}) \<or> (a = 1 \<and> S2 = {{0, 1, 2}})" unfolding trans by force
  have trans_full_1: "({{2}, {0, 1, 2}}, 0, {{2}, {0, 1, 2}}) \<in> transitions ?\<A>" "({{2}, {0, 1, 2}}, 1, {{0, 1, 2}}) \<in> transitions ?\<A>" unfolding trans by force+
  have successors_1: "\<forall> a S2 . ({{2}, {0, 1, 2}}, a, S2) \<in> transitions ?\<A> \<longrightarrow> S2 \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" unfolding trans by (simp add: doubleton_eq_iff)
  {
    fix a S2 assume tr: "({{2}, {0, 1, 2}}, a, S2) \<in> transitions ?\<A>"
    have a: "a = 0 \<or> a = 1" using tr[unfolded trans] by fast
    have S2: "S2 = {{0, 1, 2}} \<or> S2 = {{2}, {0, 1, 2}}" using successors_1[rule_format, of a S2, OF tr] by simp
    have "(a = 0 \<and> S2 = {{2}, {0, 1, 2}}) \<or> (a = 1 \<and> S2 = {{0, 1, 2}})"
    proof (cases "a = 0")
      case True
      have "({{2}, {0, 1, 2}}, 0, {{0, 1, 2}}) \<notin> transitions ?\<A>" unfolding trans by force
      hence "S2 = {{2}, {0, 1, 2}}" using tr[unfolded True] S2 by force
      thus ?thesis using True by blast
    next
      case False
      hence a1: "a = 1" using a by simp
      have "{{2 :: nat}, {0, 1, 2}} \<noteq> {{0, 1, 2}}" by simp
      moreover have "{{2 :: nat}, {0, 1, 2}} \<noteq> {{}, {2}, {0, 1, 2}}" by blast
      ultimately have "({{2}, {0, 1, 2}}, 1, {{2}, {0, 1, 2}}) \<notin> transitions ?\<A>" unfolding trans by force
      hence "S2 = {{0, 1, 2}}" using tr[unfolded a1] S2 by force
      thus ?thesis using a1 by fast
    qed
  }
  hence imp_1: "\<forall> a S2 . ({{2}, {0, 1, 2}}, a, S2) \<in> transitions ?\<A> \<longrightarrow> (a = 0 \<and> S2 = {{2}, {0, 1, 2}}) \<or> (a = 1 \<and> S2 = {{0, 1, 2}})" by blast
  {
    fix tr assume "tr \<in> {(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}"
    then obtain S1 a S2 where tr: "tr = (S1, a, S2)" "(S1, a, S2) \<in> transitions ?\<A>" "reachable_state S1 ?\<A>" by blast
    consider "S1 = {{0, 1, 2}}" | "S1 = {{2}, {0, 1, 2}}" using tr(3)[unfolded reach[rule_format, of S1]] by fast
    hence "tr \<in> ?T" using tr(1,2) trans_0[rule_format, of a S2] imp_1[rule_format, of a S2] by (cases) auto
  }
  hence sub: "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>} \<subseteq> ?T" using subsetI[of "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}" "?T"] by fast
  {
    fix tr :: "((nat states) states, nat) transition" assume tr: "tr \<in> ?T"
    obtain S1 a S2 where equi: "tr = (S1, a, S2)" by (cases tr) auto
    have props: "S1 \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" "S2 \<in> {{{0, 1, 2}}, {{2}, {0, 1, 2}}}" using tr unfolding equi by fast+
    have transition: "(S1, a, S2) \<in> transitions ?\<A>" using tr[unfolded equi] trans_0[rule_format, of a S2] trans_full_1 by fast
    have "reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>" using props(1)[folded reach[rule_format, of S1]] props(2)[folded reach[rule_format, of S2]] by blast
    hence "tr \<in> {(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}" using transition equi by auto
  }
  hence "?T \<subseteq> {(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}"  using subsetI[of ?T "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>}"] by fast
  hence "{(S1, a, S2) \<in> transitions ?\<A> . reachable_state S1 ?\<A> \<and> reachable_state S2 ?\<A>} = ?T" using sub by blast
  hence trans: "transitions (reachable_automaton ?\<A>) = transitions ?\<R>" unfolding reachable_automaton_def \<A>_nonminimal_min_def by force
  have acc: "accepting_states ?\<A> = {{{2}}, {{}, {2}}, {{2}, {0, 1, 2}}, {{}, {2}, {0, 1, 2}}}" unfolding \<A>_nonminimal_pow2_def by simp
  have "accepting_states (reachable_automaton ?\<A>) = accepting_states ?\<A> \<inter> reachable_states ?\<A>" unfolding reachable_automaton_def by simp
  also have "... = {{{2}, {0, 1, 2}}}" unfolding acc \<A>_nonminimal_pow2_reachable_states by simp
  also have "... = accepting_states ?\<R>" unfolding \<A>_nonminimal_min_def by simp
  finally have "accepting_states (reachable_automaton ?\<A>) = accepting_states ?\<R>" .
  moreover have "states (reachable_automaton ?\<A>) = states ?\<R>" using \<A>_nonminimal_pow2_reachable_states unfolding reachable_automaton_def \<A>_nonminimal_min_def by simp
  moreover have "alphabet (reachable_automaton ?\<A>) = alphabet ?\<R>" "initial_state (reachable_automaton ?\<A>) = initial_state ?\<R>" unfolding reachable_automaton_def \<A>_nonminimal_pow2_def \<A>_nonminimal_min_def by simp+
  ultimately show ?thesis using trans automaton.expand[of "reachable_automaton ?\<A>" ?\<R>] by blast
qed

theorem brzozowski_minimal_\<A>_nonminimal_correctness: "brzozowski_minimal_automaton \<A>_nonminimal = \<A>_nonminimal_min"
  using \<A>_nonminimal_min_correctness[unfolded \<A>_nonminimal_pow2_correctness[unfolded \<A>_nonminimal_rev2_correctness]] \<A>_nonminimal_step1_correctness[unfolded \<A>_nonminimal_pow1_correctness[unfolded \<A>_nonminimal_rev1_correctness]] unfolding brzozowski_minimal_automaton_def brzozowski_step_automaton_def by simp

definition iso_map_\<A>_A_\<A>_nonminimal_min :: "nat \<Rightarrow> ((nat states) states)" where "iso_map_\<A>_A_\<A>_nonminimal_min s = (if s = 0 then {{0, 1, 2}} else {{2}, {0, 1, 2}})"

theorem \<A>_A_soft_isomorphic_\<A>_nonminimal_min: "soft_isomorphic_automata \<A>_A \<A>_nonminimal_min"
proof -
  let ?\<A> = "\<A>_nonminimal_min"
  have "bij_betw iso_map_\<A>_A_\<A>_nonminimal_min (states \<A>_A) (states ?\<A>)" "bij_betw id (alphabet \<A>_A) (alphabet ?\<A>)" unfolding bij_betw_def iso_map_\<A>_A_\<A>_nonminimal_min_def \<A>_A_def \<A>_nonminimal_min_def by auto+
  moreover have "iso_map_\<A>_A_\<A>_nonminimal_min (initial_state \<A>_A) = initial_state ?\<A>" "image iso_map_\<A>_A_\<A>_nonminimal_min (accepting_states \<A>_A) = accepting_states ?\<A>" unfolding iso_map_\<A>_A_\<A>_nonminimal_min_def \<A>_A_def \<A>_nonminimal_min_def by auto+
  moreover have "image (\<lambda>(s1, a, s2) . (iso_map_\<A>_A_\<A>_nonminimal_min s1, id a, iso_map_\<A>_A_\<A>_nonminimal_min s2)) (transitions \<A>_A) = transitions ?\<A>" unfolding iso_map_\<A>_A_\<A>_nonminimal_min_def \<A>_A_def \<A>_nonminimal_min_def by auto
  ultimately show ?thesis unfolding soft_isomorphic_automata_def by blast
qed

corollary \<A>_A_soft_isomorphic_brzozowski_minimal_\<A>_nonminimal: "soft_isomorphic_automata \<A>_A (brzozowski_minimal_automaton \<A>_nonminimal)"
  using \<A>_A_soft_isomorphic_\<A>_nonminimal_min[folded brzozowski_minimal_\<A>_nonminimal_correctness] .

corollary brzozowski_minimal_\<A>_nonminimal_language_correctness: "language_auto (brzozowski_minimal_automaton \<A>_nonminimal) = language_auto \<A>_A"
  using soft_iso_language_correctness[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1] \<A>_A_soft_isomorphic_brzozowski_minimal_\<A>_nonminimal] .

corollary \<A>_nonminimal_language_correctness: "language_auto \<A>_nonminimal = language_auto \<A>_A"
  using brzozowski_minimal_automaton_language_correctness[OF \<A>_nonminimal_well_defined_deterministic_complete[THEN conjunct1], unfolded brzozowski_minimal_\<A>_nonminimal_language_correctness, symmetric] .

proposition \<A>_nonminimal_not_minimal: "\<not> minimal_deterministic_complete_property \<A>_nonminimal"
proof -
  have "card (states \<A>_A) < card (states \<A>_nonminimal)" "alphabet \<A>_A = alphabet \<A>_nonminimal" unfolding \<A>_A_def \<A>_nonminimal_def by force+
  thus ?thesis using \<A>_A_and_\<A>_B_well_defined[THEN conjunct1] \<A>_A_and_\<A>_B_deterministic_complete_property[THEN conjunct1] \<A>_nonminimal_language_correctness unfolding minimal_deterministic_complete_property_def by blast
qed

lemma \<A>_A_no_smaller_equivalent_automaton: "\<nexists> \<A>' :: (nat, nat) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A>_A \<and> language_auto \<A>' = language_auto \<A>_A \<and> card (states \<A>') < card (states \<A>_A)"
proof
  assume "\<exists> \<A>' :: (nat, nat) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A>_A \<and> language_auto \<A>' = language_auto \<A>_A \<and> card (states \<A>') < card (states \<A>_A)"
  then obtain \<A>' :: "(nat, nat) automaton" where A': "automaton_well_defined \<A>'" "deterministic_complete_property \<A>'" "alphabet \<A>' = alphabet \<A>_A" "language_auto \<A>' = language_auto \<A>_A" "card (states \<A>') < card (states \<A>_A)" by blast
  have card: "card (states \<A>') = 1" using well_defined_automaton_has_at_least_one_state[OF A'(1)] A'(5) unfolding \<A>_A_def by force
  show False
  proof (cases "initial_state \<A>' \<in> accepting_states \<A>'")
    case True
    hence "run_accepting [initial_state \<A>'] \<A>' []" using A'(1) unfolding automaton_well_defined_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def by auto
    hence "[] \<in> language_auto \<A>'" unfolding language_auto_def by blast
    thus False using empty_word_\<A>_A A'(4) by blast
  next
    case False
    hence acc: "accepting_states \<A>' = {}" using one_state_implies_initial_state[OF A'(1) card] A'(1) unfolding automaton_well_defined_def by auto
    show False using example_word_in_language_\<A>_A A'(4)[unfolded no_accepting_states_implies_empty_language[OF acc]] by blast
  qed
qed

theorem \<A>_A_is_minimal_automaton: "minimal_deterministic_complete_property \<A>_A"
  using \<A>_A_and_\<A>_B_well_defined[THEN conjunct1] \<A>_A_and_\<A>_B_deterministic_complete_property[THEN conjunct1] \<A>_A_no_smaller_equivalent_automaton unfolding minimal_deterministic_complete_property_def by blast

corollary \<A>_nonminimal_brzozowski_minimal_via_isomorphism: "minimal_deterministic_complete_property (brzozowski_minimal_automaton \<A>_nonminimal)"
  using soft_isomorphic_automaton_is_minimal[OF \<A>_A_is_minimal_automaton \<A>_A_soft_isomorphic_brzozowski_minimal_\<A>_nonminimal, THEN conjunct1] .

corollary \<A>_nonminimal_brzozowski_minimal: "minimal_deterministic_complete_property (brzozowski_minimal_automaton \<A>_nonminimal)"
  using brzozowski_minimal_automaton_correctness[OF \<A>_nonminimal_well_defined_deterministic_complete[THEN conjunct1], THEN conjunct1] .




text \<open>Examples: Regular expressions and sugar coating\<close>
definition RE_A :: "nat regular_expression" where "RE_A = Concatenation (Kleene_star (Concatenation (Kleene_star (Singleton 1)) (Kleene_star (Singleton 0)))) (Singleton 0)"

proposition RE_A_well_defined: "RE_well_defined RE_A {0, 1}"
  unfolding RE_well_defined_def RE_A_def by auto

notation Concatenation (infixl "\<sqdot>" 65)
notation Alternation (infixl "\<parallel>" 60)
notation Kleene_star ("(_)*" [101] 100)
syntax "regular_expression_singleton" :: "'a \<Rightarrow> 'a regular_expression" ("\<langle>_\<rangle>")
translations "\<langle>a\<rangle>" == "CONST Singleton a"

definition RE_B :: "nat regular_expression" where "RE_B = (\<langle>1\<rangle>* \<sqdot> \<langle>0\<rangle>*)* \<sqdot> \<langle>0\<rangle>"

proposition RE_B_well_defined: "RE_well_defined RE_B {0, 1}"
  unfolding RE_well_defined_def RE_B_def by auto

theorem RE_A_equals_RE_B: "RE_A = RE_B"
  unfolding RE_A_def RE_B_def by simp

corollary empty_word_RE_B: "[] \<notin> language_RE RE_B"
proof -
  have "language_RE RE_B = concatenation_language (kleene_star_language (concatenation_language (kleene_star_language {[1]}) (kleene_star_language {[0]}))) {[0]}" unfolding RE_B_def by simp
  thus ?thesis unfolding concatenation_language_def by force
qed

lemma words_RE_B_left:
  assumes "word \<in> language_RE RE_B"
  shows "last word = 0"
proof -
  have "language_RE RE_B = concatenation_language (kleene_star_language (concatenation_language (kleene_star_language {[1]}) (kleene_star_language {[0]}))) {[0]}" unfolding RE_B_def by simp
  thus ?thesis using assms unfolding concatenation_language_def by force
qed

lemma words_RE_B_right:
  assumes "word_well_defined word {0 ,1}" "word \<noteq> []" " last word = 0"
  shows "word \<in> language_RE RE_B"
proof -
  let ?L = "concatenation_language (kleene_star_language {[1]}) (kleene_star_language {[0]})"
  have lang: "language_RE RE_B = concatenation_language (kleene_star_language ?L) {[0]}" unfolding RE_B_def by simp
  {
    fix word' :: "nat word" assume assm: "set word' \<subseteq> {0, 1}"
    have "word' \<in> kleene_star_language ?L"
    using assm proof (induction word')
      case Nil show ?case using empty_string_in_kleene_star_language[of ?L] by blast
    next
      case (Cons a word')
      have props: "a = 0 \<or> a = 1" "set word' \<subseteq> {0, 1}" using Cons.prems by auto
      have "[a] \<in> ?L"
      proof (cases "a = 0")
        case True
        hence "[a] \<in> kleene_star_language {[0]}" using kleene_star_language_helper_one[of "{[0]}"] unfolding kleene_star_language_def by blast
        thus ?thesis using empty_string_in_kleene_star_language[of "{[1]}"] unfolding concatenation_language_def by blast
      next
        case False
        hence "a = 1" using props(1) by simp
        hence "[a] \<in> kleene_star_language {[1]}" using kleene_star_language_helper_one[of "{[1]}"] unfolding kleene_star_language_def by blast
        thus ?thesis using empty_string_in_kleene_star_language[of "{[0]}"] unfolding concatenation_language_def by blast
      qed
      moreover obtain n where "word' \<in> kleene_star_language_helper ?L n" using Cons.IH[OF props(2)] unfolding kleene_star_language_def by blast
      ultimately have "[a] @ word' \<in> concatenation_language ?L (kleene_star_language_helper ?L n)" unfolding concatenation_language_def by blast
      hence "[a] @ word' \<in> kleene_star_language_helper ?L (Suc n)" using kleene_star_language_helper_commute[of ?L n] by fast
      thus ?case using exI[of _ "Suc n"] unfolding kleene_star_language_def by simp
    qed
  }
  hence prefix: "\<forall> word' :: nat word . set word' \<subseteq> {0, 1} \<longrightarrow> word' \<in> kleene_star_language ?L" by blast
  have sub: "set (butlast word) \<subseteq> {0, 1}" using in_set_butlastD[of _ word] assms(1) unfolding word_well_defined_def by blast
  have "butlast word @ [0] \<in> concatenation_language (kleene_star_language ?L) {[0]}" using prefix[rule_format, OF sub] unfolding concatenation_language_def by blast
  thus ?thesis using append_butlast_last_id[OF assms(2), unfolded assms(3)] unfolding lang by simp
qed

theorem words_RE_B:
  assumes "word_well_defined word {0, 1}" "word \<noteq> []"
  shows "last word = 0 \<longleftrightarrow> word \<in> language_RE RE_B"
  using words_RE_B_left[of word] words_RE_B_right[OF assms] by blast

corollary RE_B_language_correctness: "language_RE RE_B = language_auto \<A>_A"
proof
  have alphabet: "alphabet \<A>_A = {0, 1}" unfolding \<A>_A_def by simp
  {
    fix word assume word: "word \<in> language_RE RE_B"
    hence nonempty: "word \<noteq> []" using empty_word_RE_B by blast
    have "word \<in> language_auto \<A>_A" using word[folded words_RE_B[OF language_RE_word_well_defined[OF word RE_B_well_defined] nonempty], unfolded words_\<A>_A[OF language_RE_word_well_defined[OF word RE_B_well_defined, folded alphabet] nonempty]] .
  }
  thus "language_RE RE_B \<subseteq> language_auto \<A>_A" by blast
  {
    fix word assume word: "word \<in> language_auto \<A>_A"
    hence nonempty: "word \<noteq> []" using empty_word_\<A>_A by blast
    have "word \<in> language_RE RE_B" using word[folded words_\<A>_A[OF word_in_language_automaton_well_defined[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1] word] nonempty], unfolded words_RE_B[OF word_in_language_automaton_well_defined[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1] word, unfolded alphabet] nonempty]] .
  }
  thus "language_auto \<A>_A \<subseteq> language_RE RE_B" by blast
qed




text \<open>Examples: Regular grammars and sugar coating\<close>
syntax
  "_rule_right" :: "'s non_terminal \<Rightarrow> 'a symbol \<Rightarrow> 's non_terminal \<Rightarrow> logic" ("_ \<rightarrow>R _ _" [51, 51, 51] 50)
  "_rule_left" :: "'s non_terminal \<Rightarrow> 's non_terminal \<Rightarrow> 'a symbol \<Rightarrow> logic" ("_ \<rightarrow>L _ _" [51, 51, 51] 50)
  "_rule_terminal" :: "'s non_terminal \<Rightarrow> 'a symbol \<Rightarrow> logic" ("_ \<rightarrow> _" [51, 51] 50)
  "_rule_unit" :: "'s non_terminal \<Rightarrow> 's non_terminal \<Rightarrow> logic" ("_ \<rightarrow>U _" [51, 51] 50)
  "_rule_epsilon" :: "'s non_terminal \<Rightarrow> logic" ("_ \<rightarrow> \<epsilon>" [51] 50)

translations
  "_rule_right A a B" == "CONST Nonterminal A a B"
  "_rule_left A B a" == "CONST Nonterminal A a B"
  "_rule_terminal A a" == "CONST Terminal A a"
  "_rule_unit A B" == "CONST Unit A B"
  "_rule_epsilon A" == "CONST Epsilon A"

definition RG_A :: "(string, nat) regular_grammar" where "RG_A = Grammar {''S''} {0, 1} {Nonterminal ''S'' 0 ''S'', Nonterminal ''S'' 1 ''S'', Terminal ''S'' 0} ''S''"

theorem RG_A_well_defined: "grammar_well_defined RG_A"
  unfolding RG_A_def grammar_well_defined_def by force

definition RG_B :: "(string, nat) regular_grammar" where "RG_B = Grammar {''S''} {0, 1} {''S'' \<rightarrow>R 0 ''S'', ''S'' \<rightarrow>R 1 ''S'', ''S'' \<rightarrow> 0} ''S''"

theorem RG_B_well_defined: "grammar_well_defined RG_B"
  unfolding RG_B_def grammar_well_defined_def by force

theorem RG_A_equals_RG_B: "RG_A = RG_B"
  unfolding RG_A_def RG_B_def by simp

theorem RG_A_language_correctness: "language_right_regular_grammar RG_A = language_RE RE_B"
proof
  {
    fix G A word assume "right_regular_derives (G :: (string, nat) regular_grammar) A word"
    hence "G = RG_A \<longrightarrow> word_well_defined word {0, 1} \<and> word \<noteq> [] \<and> last word = 0" unfolding word_well_defined_def RG_A_def by (induction rule: right_regular_derives.induct) auto
  }
  hence left: "\<forall> A word . right_regular_derives RG_A A word \<longrightarrow> word_well_defined word {0, 1} \<and> word \<noteq> [] \<and> last word = 0" by blast
  {
    fix word :: "nat word" assume assm: "set word \<subseteq> {0, 1}"
    have "right_regular_derives RG_A ''S'' (word @ [0])"
    using assm proof (induction word)
      case Nil
      have terminal: "Terminal ''S'' 0 \<in> production_rules RG_A" unfolding RG_A_def by simp
      show ?case using right_regular_derives.Terminal[OF terminal] by simp
    next
      case (Cons a word)
      have props: "a \<in> {0, 1}" "set word \<subseteq> {0, 1}" using Cons.prems by auto
      have rule: "Nonterminal ''S'' a ''S'' \<in> production_rules RG_A \<and> right_regular_derives RG_A ''S'' (word @ [0])" using props(1) Cons.IH[OF props(2)] unfolding RG_A_def by simp
      show ?case using right_regular_derives.Nonterminal[OF rule] by simp
    qed
  }
  hence prefix: "\<forall> word :: nat word . set word \<subseteq> {0, 1} \<longrightarrow> right_regular_derives RG_A ''S'' (word @ [0])" by blast
  {
    fix word :: "nat word" assume "word \<in> language_right_regular_grammar RG_A"
    hence rrd: "right_regular_derives RG_A ''S'' word" unfolding language_right_regular_grammar_def RG_A_def by simp
    have props: "word_well_defined word {0, 1}" "word \<noteq> []" "last word = 0" using left[rule_format, OF rrd] by blast+
    have "word \<in> language_RE RE_B" using words_RE_B_right[OF props] .
  }
  thus "language_right_regular_grammar RG_A \<subseteq> language_RE RE_B" by blast
  {
    fix word :: "nat word" assume word: "word \<in> language_RE RE_B"
    hence nonempty: "word \<noteq> []" using empty_word_RE_B by blast
    have sub: "set (butlast word) \<subseteq> {0, 1}" using in_set_butlastD[of _ word] language_RE_word_well_defined[OF word RE_B_well_defined] unfolding word_well_defined_def by blast
    have "word \<in> language_right_regular_grammar RG_A" using prefix[rule_format, OF sub, unfolded append_butlast_last_id[OF nonempty, unfolded words_RE_B_left[OF word]]] unfolding language_right_regular_grammar_def RG_A_def by simp
  }
  thus "language_RE RE_B \<subseteq> language_right_regular_grammar RG_A" by blast
qed

definition LG_A :: "(string, nat) regular_grammar" where "LG_A = Grammar {''S'', ''A''} {0, 1} {''S'' \<rightarrow>L ''A'' 0, ''A'' \<rightarrow>L ''A'' 0, ''A'' \<rightarrow>L ''A'' 1, ''A'' \<rightarrow> \<epsilon>} ''S''"

theorem LG_A_well_defined: "grammar_well_defined LG_A"
  unfolding LG_A_def grammar_well_defined_def by force

theorem LG_A_language_correctness: "language_left_regular_grammar LG_A = language_right_regular_grammar RG_A"
proof
  {
    fix G A word assume "left_regular_derives (G :: (string, nat) regular_grammar) A word"
    hence "G = LG_A \<longrightarrow> word_well_defined word {0, 1} \<and> (A = ''S'' \<longrightarrow> word \<noteq> [] \<and> last word = 0)" unfolding word_well_defined_def LG_A_def by (induction rule: left_regular_derives.induct) auto
  }
  hence left: "\<forall> A word . left_regular_derives LG_A A word \<longrightarrow> word_well_defined word {0, 1} \<and> (A = ''S'' \<longrightarrow> word \<noteq> [] \<and> last word = 0)" by blast
  {
    fix word :: "nat word" assume assm: "set word \<subseteq> {0, 1}"
    have "left_regular_derives LG_A ''A'' word"
    using assm proof (induction word rule: rev_induct)
      case Nil
      have epsilon: "Epsilon ''A'' \<in> production_rules LG_A" unfolding LG_A_def by simp
      show ?case using left_regular_derives.Epsilon[OF epsilon] by blast
    next
      case (snoc a word)
      have props: "a \<in> {0, 1}" "set word \<subseteq> {0, 1}" using snoc.prems by auto
      have rule: "Nonterminal ''A'' a ''A'' \<in> production_rules LG_A \<and> left_regular_derives LG_A ''A'' word" using props(1) snoc.IH[OF props(2)] unfolding LG_A_def by simp
      show ?case using left_regular_derives.Nonterminal[OF rule] .
    qed
  }
  hence prefix: "\<forall> word :: nat word . set word \<subseteq> {0, 1} \<longrightarrow> left_regular_derives LG_A ''A'' word" by blast
  {
    fix word :: "nat word" assume "word \<in> language_left_regular_grammar LG_A"
    hence lrd: "left_regular_derives LG_A ''S'' word" unfolding language_left_regular_grammar_def LG_A_def by simp
    have props: "word_well_defined word {0, 1}" "word \<noteq> []" "last word = 0" using left[rule_format, OF lrd] by blast+
    have "word \<in> language_right_regular_grammar RG_A" using words_RE_B_right[OF props, folded RG_A_language_correctness] .
  }
  thus "language_left_regular_grammar LG_A \<subseteq> language_right_regular_grammar RG_A" by blast
  {
    fix word :: "nat word" assume "word \<in> language_right_regular_grammar RG_A"
    hence word: "word \<in> language_RE RE_B" unfolding RG_A_language_correctness .
    hence nonempty: "word \<noteq> []" using empty_word_RE_B by blast
    have sub: "set (butlast word) \<subseteq> {0, 1}" using in_set_butlastD[of _ word] language_RE_word_well_defined[OF word RE_B_well_defined] unfolding word_well_defined_def by blast
    have rule: "Nonterminal ''S'' 0 ''A'' \<in> production_rules LG_A \<and> left_regular_derives LG_A ''A'' (butlast word)" using prefix[rule_format, OF sub] unfolding LG_A_def by simp
    have "word \<in> language_left_regular_grammar LG_A" using left_regular_derives.Nonterminal[OF rule, unfolded append_butlast_last_id[OF nonempty, unfolded words_RE_B_left[OF word]]] unfolding language_left_regular_grammar_def LG_A_def by force
  }
  thus "language_right_regular_grammar RG_A \<subseteq> language_left_regular_grammar LG_A" by blast
qed

definition RGT_\<A>_A :: "(nat, nat) regular_grammar_triple" where "RGT_\<A>_A = Grammar_triple {Inl 0, Inl 1, Inr()} {Inl 0, Inl 1, Inr()} {(Inl 0, Inl 0, Inl 1), (Inl 0, Inl 1, Inl 0), (Inl 1, Inl 0, Inl 1), (Inl 1, Inl 1, Inl 0), (Inl 1, Inr(), Inr())} (Inl 0)"

proposition RGT_\<A>_A_well_defined: "grammar_well_defined_triple RGT_\<A>_A"
  unfolding grammar_well_defined_triple_def RGT_\<A>_A_def by force

theorem RGT_\<A>_A_correctness: "RGT_\<A>_A = automaton_to_right_regular_grammar_triple \<A>_A"
  unfolding RGT_\<A>_A_def automaton_to_right_regular_grammar_triple_def \<A>_A_def by force

corollary RGT_\<A>_A_language_correctness: "language_right_regular_grammar_triple RGT_\<A>_A = language_auto \<A>_A"
  using automaton_to_right_regular_grammar_triple_language_correctness[OF \<A>_A_and_\<A>_B_well_defined[THEN conjunct1], folded RGT_\<A>_A_correctness] .




text \<open>Examples: Non-regular languages and the Pumping Lemma\<close>
definition language_a_n_b_n :: "'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a language" where "language_a_n_b_n a b = range (\<lambda>n . replicate n a @ replicate n b)"

proposition language_a_n_b_n_well_defined:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "language_well_defined (language_a_n_b_n a b) \<Sigma>"
  using assms unfolding language_well_defined_def language_a_n_b_n_def word_well_defined_def by auto

theorem language_a_n_b_n_not_regular:
  assumes "a \<noteq> b"
  shows "language_a_n_b_n a b \<notin> regular_languages {a, b}"
proof (rule ccontr)
  assume "\<not> language_a_n_b_n a b \<notin> regular_languages {a, b}"
  hence in_reg: "language_a_n_b_n a b \<in> regular_languages {a, b}" by blast
  obtain n where n: "n > 0" "\<forall> word \<in> language_a_n_b_n a b . length word \<ge> n \<longrightarrow> (\<exists> u v w . word = u @ v @ w \<and> length (u @ v) \<le> n \<and> length v \<ge> 1 \<and> (\<forall> i . u @ concat (replicate i v) @ w \<in> language_a_n_b_n a b))" using pumping_lemma[OF in_reg] by blast
  have word: "replicate n a @ replicate n b \<in> language_a_n_b_n a b" unfolding language_a_n_b_n_def by blast
  hence length: "length (replicate n a @ replicate n b) \<ge> n" by simp
  obtain u v w where uvw: "replicate n a @ replicate n b = u @ v @ w" "length (u @ v) \<le> n" "length v \<ge> 1" "\<forall> i . u @ concat (replicate i v) @ w \<in> language_a_n_b_n a b" using n(2)[rule_format, OF word length] by blast
  have "u @ v = take (length (u @ v)) (replicate n a @ replicate n b)" using uvw(1) by simp
  also have "... = replicate (length (u @ v)) a" using uvw(2) by simp
  finally have prefix: "u @ v = replicate (length (u @ v)) a" .
  have "set v \<subseteq> set (u @ v)" by auto
  hence sub: "set v \<subseteq> {a}" using prefix by fastforce
  hence v: "v = replicate (length v) a" by (induction v) auto
  have pumped: "u @ v @ v @ w \<in> language_a_n_b_n a b" using uvw(4)[rule_format, of "Suc (Suc 0)"] by simp
  then obtain k where k: "u @ v @ v @ w = replicate k a @ replicate k b" unfolding language_a_n_b_n_def by blast
  have original: "count_list (u @ v @ w) a = n" "count_list (u @ v @ w) b = n" using assms count_list_append[of "replicate n a" "replicate n b" a, unfolded uvw(1)] count_list_append[of "replicate n a" "replicate n b" b, unfolded uvw(1)] by simp+
  have "count_list (u @ v @ v @ w) a = count_list (u @ v @ w @ v) a" by simp
  also have "... = n + count_list v a" using count_list_append[of "u @ v @ w" v a, unfolded original(1)] by simp
  also have "... = n + length v" using sub by (induction v) auto
  finally have pumped_a: "count_list (u @ v @ v @ w) a = n + length v" .
  have "count_list (u @ v @ v @ w) b = count_list (u @ v @ w @ v) b" by simp
  also have "... = n + count_list v b" using count_list_append[of "u @ v @ w" v b, unfolded original(2)] by simp
  also have "... = n" using sub assms by (induction v) auto
  finally have pumped_b: "count_list (u @ v @ v @ w) b = n" .
  have "count_list (u @ v @ v @ w) a = count_list (u @ v @ v @ w) b" using k assms by simp
  thus False using pumped_a pumped_b uvw(3) by simp
qed

theorem pow2_length_a_b_language_not_regular: "pow2_length_a_b_language a b \<notin> regular_languages \<Sigma>"
proof (rule ccontr)
  assume "\<not> pow2_length_a_b_language a b \<notin> regular_languages \<Sigma>"
  hence in_reg: "pow2_length_a_b_language a b \<in> regular_languages \<Sigma>" by blast
  obtain n where n: "n > 0" "\<forall> word \<in> pow2_length_a_b_language a b . length word \<ge> n \<longrightarrow> (\<exists> u v w . word = u @ v @ w \<and> length (u @ v) \<le> n \<and> length v \<ge> 1 \<and> (\<forall> i . u @ concat (replicate i v) @ w \<in> pow2_length_a_b_language a b))" using pumping_lemma[OF in_reg] by blast
  have less: "n < 2^n" using less_exp[of n] by blast
  moreover have "length (replicate (2^n) a @ [b]) = 2^n + 1" by auto
  ultimately have length: "length (replicate (2^n) a @ [b]) \<ge> n" by linarith
  have word: "replicate (2^n) a @ [b] \<in> pow2_length_a_b_language a b" unfolding pow2_length_a_b_language_def pow2_length_language_def concatenation_language_def by blast
  obtain u v w where uvw: "replicate (2^n) a @ [b] = u @ v @ w" "length (u @ v) \<le> n" "length v \<ge> 1" "\<forall> i . u @ concat (replicate i v) @ w \<in> pow2_length_a_b_language a b" using n(2)[rule_format, OF word length] by blast
  have d_pos: "length v > 0" using uvw(3) by auto
  have "length v \<le> n" using uvw(2) by simp
  hence d_lt_pow: "length v < 2^n" using less by linarith
  have "u @ v @ v @ w \<in> pow2_length_a_b_language a b" using uvw(4)[rule_format, of "Suc (Suc 0)"] by auto
  then obtain j where j: "u @ v @ v @ w = replicate (2^j) a @ [b]" unfolding pow2_length_a_b_language_def pow2_length_language_def concatenation_language_def by blast
  have "length (u @ v @ v @ w) = 2^n + length v + 1" using arg_cong[OF uvw(1), of length] by auto
  hence "2^n + length v = 2^j" using j by simp
  thus False using pow2_gap_not_pow2[OF d_pos d_lt_pow] by blast
qed




text \<open>Example: The Eilenberg limit differs from the accepted omega-language\<close>
definition omega_word_alternating :: "'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a omega_word" where "omega_word_alternating a b n = (if even n then b else a)"

lemma omega_word_alternating_well_defined:
  assumes "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "omega_word_well_defined (omega_word_alternating a b) \<Sigma>"
  using assms unfolding omega_word_well_defined_def omega_word_alternating_def by auto

lemma odd_pre_omega_word_alternating_in_language:
  assumes "a \<in> \<Sigma>" "b \<in> \<Sigma>" "odd n"
  shows "pre_omega_word (omega_word_alternating a b) n \<in> language_auto (automaton_eventually_only_b \<Sigma> b (0::nat) 1)"
proof -
  let ?\<A> = "automaton_eventually_only_b \<Sigma> b (0::nat) 1"
  let ?word = "pre_omega_word (omega_word_alternating a b) n"
  let ?run = "replicate n (0::nat) @ [1]"
  have n: "n > 0" using assms(3) by presburger
  have last_b: "omega_word_alternating a b (n - 1) = b" using assms(3) n unfolding omega_word_alternating_def by simp
  have length: "length ?run = Suc (length ?word)" using pre_omega_word_length[of "omega_word_alternating a b" n] by auto
  moreover have "?run ! 0 = initial_state ?\<A>" "initial_state ?\<A> \<in> states ?\<A>" using n unfolding nth_append automaton_eventually_only_b_def by auto
  moreover {
    fix i assume "i < length ?word"
    hence bound: "i < n" using length by simp
    have symbol: "?word ! i \<in> \<Sigma>" using assms(1,2) pre_omega_word_nth[OF bound, of "omega_word_alternating a b"] unfolding omega_word_alternating_def by auto
    have "(?run ! i, ?word ! i, ?run ! Suc i) \<in> transitions ?\<A>"
    proof (cases "i < n - 1")
      case True
      hence "?run ! i = 0" "?run ! Suc i = 0" using n unfolding nth_append by force+
      thus ?thesis using symbol unfolding automaton_eventually_only_b_def by simp
    next
      case False
      hence equi: "i = n - 1" using bound by linarith
      hence "?run ! i = 0" "?run ! Suc i = 1" "?word ! i = b" using n nth_replicate[OF bound, of 0] pre_omega_word_nth[OF bound, of "omega_word_alternating a b", unfolded last_b[folded equi]] unfolding nth_append by force+
      thus ?thesis unfolding automaton_eventually_only_b_def by simp
    qed
  }
  ultimately have "run_accepting ?run ?\<A> ?word" unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def automaton_eventually_only_b_def by simp
  thus ?thesis unfolding language_auto_def by blast
qed

proposition omega_word_alternating_in_eilenberg:
  assumes "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "omega_word_alternating a b \<in> eilenberg_limit (language_auto (automaton_eventually_only_b \<Sigma> b (0::nat) 1))"
proof -
  have N: "odd (if odd n then Suc (Suc n) else Suc n)" "(if odd n then Suc (Suc n) else Suc n) > n" for n by auto
  have "\<exists> N > n . pre_omega_word (omega_word_alternating a b) N \<in> language_auto (automaton_eventually_only_b \<Sigma> b (0::nat) 1)" for n using odd_pre_omega_word_alternating_in_language[OF assms N(1), of n] N(2)[of n] by blast
  thus ?thesis unfolding eilenberg_limit_iff by blast
qed

proposition omega_word_alternating_not_in_language:
  assumes "a \<noteq> b"
  shows "omega_word_alternating a b \<notin> omega_language_auto (automaton_eventually_only_b \<Sigma> b (0::nat) 1)"
proof
  assume word: "omega_word_alternating a b \<in> omega_language_auto (automaton_eventually_only_b \<Sigma> b (0::nat) 1)"
  have finite: "finite {n . omega_word_alternating a b n = a}" using automaton_eventually_only_b_accepting_finitely_many_as[OF assms _ word] by simp
  have equi: "{n . omega_word_alternating a b n = a} = {n :: nat . odd n}" using assms unfolding omega_word_alternating_def by auto
  obtain m :: nat where m: "\<forall> n \<in> {n :: nat . odd n} . n \<le> m" using finite[unfolded equi finite_nat_set_iff_bounded_le] by blast
  have "odd (if odd (Suc m) then Suc m else Suc (Suc m))" by simp
  moreover have "(if odd (Suc m) then Suc m else Suc (Suc m)) > m" by simp
  ultimately show False using m by force
qed

theorem eilenberg_limit_not_equal_omega_language_auto:
  assumes "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b"
  shows "eilenberg_limit (language_auto (automaton_eventually_only_b \<Sigma> b (0::nat) 1)) \<noteq> omega_language_auto (automaton_eventually_only_b \<Sigma> b (0::nat) 1)"
  using omega_word_alternating_in_eilenberg[OF assms(1,2)] omega_word_alternating_not_in_language[OF assms(3)] by blast

text \<open>Example: The prefix language of an omega-word need not be regular\<close>
definition pow2_prefixes :: "nat language" where "pow2_prefixes = pre_omega_words (omega_word_power_of_two 1 0)"

theorem pow2_prefixes_not_regular: "pow2_prefixes \<notin> regular_languages {0, 1}"
proof
  assume assm: "pow2_prefixes \<in> regular_languages {0, 1}"
  have "{omega_word_power_of_two (1::nat) 0} \<in> omega_regular_languages {0, 1}" using eilenberg_limit_is_omega_regular[OF assm] unfolding pow2_prefixes_def eilenberg_limit_pre_omega_words .
  thus False using omega_word_power_of_two_not_omega_regular[of "1::nat" 0 "{0, 1}"] by simp
qed

end