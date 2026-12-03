theory omega_regular_expressions

imports buechi_automata_complementation

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Omega-regular expressions\<close>
datatype 'a omega_regular_expression = Omega_power "'a regular_expression" | Left_concatenation "'a regular_expression" "'a omega_regular_expression" | Omega_alternation "'a omega_regular_expression" "'a omega_regular_expression"

fun alphabet_omega_RE :: "'a omega_regular_expression \<Rightarrow> 'a alphabet" where
  "alphabet_omega_RE (Omega_power re) = alphabet_RE re" |
  "alphabet_omega_RE (Left_concatenation re r) = alphabet_RE re \<union> alphabet_omega_RE r" |
  "alphabet_omega_RE (Omega_alternation r1 r2) = alphabet_omega_RE r1 \<union> alphabet_omega_RE r2"

lemma finite_alphabet_omega_RE: "finite (alphabet_omega_RE r)"
  using finite_alphabet_RE by (induction r) auto

definition omega_RE_well_defined :: "'a omega_regular_expression \<Rightarrow> 'a alphabet \<Rightarrow> bool" where "omega_RE_well_defined r \<Sigma> = (finite \<Sigma> \<and> alphabet_omega_RE r \<subseteq> \<Sigma>)"

proposition omega_RE_well_defined_alphabet: "omega_RE_well_defined r (alphabet_omega_RE r)"
  using finite_alphabet_omega_RE unfolding omega_RE_well_defined_def by auto

proposition omega_power_RE_well_defined: "omega_RE_well_defined (Omega_power re) \<Sigma> \<longleftrightarrow> RE_well_defined re \<Sigma>"
  unfolding omega_RE_well_defined_def RE_well_defined_def by simp

proposition left_concatenation_RE_well_defined: "omega_RE_well_defined (Left_concatenation re r) \<Sigma> \<longleftrightarrow> RE_well_defined re \<Sigma> \<and> omega_RE_well_defined r \<Sigma>"
  unfolding omega_RE_well_defined_def RE_well_defined_def by auto

proposition omega_alternation_RE_well_defined: "omega_RE_well_defined (Omega_alternation r1 r2) \<Sigma> \<longleftrightarrow> omega_RE_well_defined r1 \<Sigma> \<and> omega_RE_well_defined r2 \<Sigma>"
  unfolding omega_RE_well_defined_def by auto

fun omega_language_RE :: "'a omega_regular_expression \<Rightarrow> 'a omega_language" where
  "omega_language_RE (Omega_power re) = omega_power_language (language_RE re)" |
  "omega_language_RE (Left_concatenation re r) = concatenation_omega_language (language_RE re) (omega_language_RE r)" |
  "omega_language_RE (Omega_alternation r1 r2) = omega_language_RE r1 \<union> omega_language_RE r2"

proposition omega_language_RE_word_well_defined:
  assumes "omega_word \<in> omega_language_RE r" "omega_RE_well_defined r \<Sigma>"
  shows "omega_word_well_defined omega_word \<Sigma>"
using assms proof (induction r arbitrary: omega_word)
  case (Omega_power re) thus ?case using omega_power_language_well_defined[OF language_RE_well_defined[OF Omega_power.prems(2)[unfolded omega_power_RE_well_defined[of re \<Sigma>]]]] unfolding omega_language_well_defined_def by auto
next
  case (Left_concatenation re r)
  have "omega_word \<in> concatenation_omega_language (language_RE re) (omega_language_RE r)" using Left_concatenation.prems(1) by simp
  then obtain word omega_word' where word: "omega_word = concat_list_omega word omega_word'" "word \<in> language_RE re" "omega_word' \<in> omega_language_RE r" unfolding concatenation_omega_language_def by blast
  have well_def: "RE_well_defined re \<Sigma>" "omega_RE_well_defined r \<Sigma>" using Left_concatenation.prems(2)[unfolded left_concatenation_RE_well_defined[of re r \<Sigma>]] by auto
  show ?case using concat_list_omega_well_defined[OF language_RE_word_well_defined[OF word(2) well_def(1)] Left_concatenation.IH[OF word(3) well_def(2)], folded word(1)] by auto
next
  case (Omega_alternation r1 r2)
  have well_def: "omega_RE_well_defined r1 \<Sigma>" "omega_RE_well_defined r2 \<Sigma>" using Omega_alternation.prems(2)[unfolded omega_alternation_RE_well_defined[of r1 r2 \<Sigma>]] by auto
  show ?case using Omega_alternation.prems(1) Omega_alternation.IH(1)[OF _ well_def(1), of omega_word] Omega_alternation.IH(2)[OF _ well_def(2), of omega_word] by auto
qed

proposition omega_language_RE_well_defined:
  assumes "omega_RE_well_defined r \<Sigma>"
  shows "omega_language_well_defined (omega_language_RE r) \<Sigma>"
  using assms omega_language_RE_word_well_defined[OF _ assms] unfolding omega_language_well_defined_def omega_RE_well_defined_def by blast

proposition omega_language_RE_well_defined_not_implies_omega_RE_well_defined: "\<exists> (r :: 'a omega_regular_expression) (\<Sigma> :: 'a alphabet) . omega_language_well_defined (omega_language_RE r) \<Sigma> \<and> \<not> omega_RE_well_defined r \<Sigma>"
proof -
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  let ?r = "Omega_power (Concatenation Empty_set (Singleton a))"
  have "language_RE (Concatenation Empty_set (Singleton a)) = concatenation_language {} {[a]}" by simp
  hence empty: "language_RE (Concatenation Empty_set (Singleton a)) = {}" unfolding concatenation_language_def by simp
  have "omega_language_RE ?r = {}" using omega_power_language_of_empty_language[OF empty] by simp
  hence "omega_language_well_defined (omega_language_RE ?r) {}" unfolding omega_language_well_defined_def by simp
  moreover have "\<not> omega_RE_well_defined ?r {}" unfolding omega_RE_well_defined_def by simp
  ultimately show ?thesis by blast
qed

text \<open>Construction of Büchi automata from omega-regular expressions\<close>
theorem existence_automaton_for_omega_regular_expression:
  assumes "omega_RE_well_defined (r :: 'a omega_regular_expression) \<Sigma>" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = omega_language_RE r"
using assms(1) proof (induction r)
  case (Omega_power re)
  obtain \<A>' :: "('s, 'a) automaton" where A': "automaton_well_defined \<A>'" "alphabet \<A>' = \<Sigma>" "language_auto \<A>' = language_RE re" using existence_automaton_for_regular_expression[OF Omega_power.prems[unfolded omega_power_RE_well_defined[of re \<Sigma>]] assms(2)] by blast
  obtain \<A> :: "('s, 'a) automaton" where "automaton_well_defined \<A>" "alphabet \<A> = alphabet \<A>'" "omega_language_auto \<A> = omega_power_language (language_auto \<A>')" using existence_omega_power_automaton_same_type[OF A'(1) assms(2)] by blast
  thus ?case using A'(2,3) by auto
next
  case (Left_concatenation re r)
  have well_def: "RE_well_defined re \<Sigma>" "omega_RE_well_defined r \<Sigma>" using Left_concatenation.prems[unfolded left_concatenation_RE_well_defined[of re r \<Sigma>]] by auto
  obtain \<A>1 :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1" "alphabet \<A>1 = \<Sigma>" "language_auto \<A>1 = language_RE re" using existence_automaton_for_regular_expression[OF well_def(1) assms(2)] by blast
  obtain \<A>2 :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2" "alphabet \<A>2 = \<Sigma>" "omega_language_auto \<A>2 = omega_language_RE r" using Left_concatenation.IH[OF well_def(2)] by blast
  obtain \<A> :: "('s, 'a) automaton" where "automaton_well_defined \<A>" "alphabet \<A> = alphabet \<A>1 \<union> alphabet \<A>2" "omega_language_auto \<A> = concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2)" using existence_concatenation_omega_automaton_same_type[OF A1(1) A2(1) assms(2)] by blast
  thus ?case using A1(2,3) A2(2,3) by auto
next
  case (Omega_alternation r1 r2)
  have well_def: "omega_RE_well_defined r1 \<Sigma>" "omega_RE_well_defined r2 \<Sigma>" using Omega_alternation.prems[unfolded omega_alternation_RE_well_defined[of r1 r2 \<Sigma>]] by auto
  obtain \<A>1 :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1" "alphabet \<A>1 = \<Sigma>" "omega_language_auto \<A>1 = omega_language_RE r1" using Omega_alternation.IH(1)[OF well_def(1)] by blast
  obtain \<A>2 :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2" "alphabet \<A>2 = \<Sigma>" "omega_language_auto \<A>2 = omega_language_RE r2" using Omega_alternation.IH(2)[OF well_def(2)] by blast
  obtain \<A> :: "('s, 'a) automaton" where "automaton_well_defined \<A>" "alphabet \<A> = alphabet \<A>1 \<union> alphabet \<A>2" "omega_language_auto \<A> = omega_language_auto \<A>1 \<union> omega_language_auto \<A>2" using existence_union_omega_automaton_from_multi_same_type[OF A1(1) A2(1) assms(2)] by blast
  thus ?case using A1(2,3) A2(2,3) by auto
qed




text \<open>Automaton construction for paths between two states\<close>
definition automaton_between_states :: "('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> 's state \<Rightarrow> ('s, 'a) automaton" where
  "automaton_between_states \<A> s1 s2 = Automaton
    (states \<A>)
    (alphabet \<A>)
    (transitions \<A>)
    s1
    {s2}"

lemma automaton_between_states_alphabet: "alphabet (automaton_between_states \<A> s1 s2) = alphabet \<A>"
  unfolding automaton_between_states_def by simp

proposition automaton_between_states_well_defined:
  assumes "automaton_well_defined \<A>" "s1 \<in> states \<A>" "s2 \<in> states \<A>"
  shows "automaton_well_defined (automaton_between_states \<A> s1 s2)"
  using assms unfolding automaton_well_defined_def automaton_between_states_def by force

lemma automaton_between_states_pseudo_run_iff: "pseudo_run_well_defined run (automaton_between_states \<A> s1 s2) s word \<longleftrightarrow> pseudo_run_well_defined run \<A> s word"
  unfolding pseudo_run_well_defined_def automaton_between_states_def by simp

text \<open>Omega-power language equivalence for automata between identical states\<close>
theorem automaton_between_states_omega_power_correctness:
  assumes "automaton_well_defined \<A>" "s \<in> states \<A>"
  shows "omega_language_auto (automaton_between_states \<A> s s) = omega_power_language (language_auto (automaton_between_states \<A> s s))"
  using omega_power_automaton_singleton_accepting[OF automaton_between_states_well_defined[OF assms(1) assms(2) assms(2)]] omega_power_automaton_omega_language_correctness[OF automaton_between_states_well_defined[OF assms(1) assms(2) assms(2)]] unfolding automaton_between_states_def by auto

text \<open>Concatenation of finite paths and infinite runs\<close>
theorem automaton_between_states_concatenation_omega_language:
  assumes "automaton_well_defined \<A>" "s \<in> accepting_states \<A>"
  shows "concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) s)) (omega_language_auto (automaton_between_states \<A> s s)) \<subseteq> omega_language_auto \<A>"
proof
  let ?\<A>1 = "automaton_between_states \<A> (initial_state \<A>) s"
  let ?\<A>2 = "automaton_between_states \<A> s s"
  fix omega_word' assume "omega_word' \<in> concatenation_omega_language (language_auto ?\<A>1) (omega_language_auto ?\<A>2)"
  then obtain word omega_word run omega_run where decomposition: "omega_word' = concat_list_omega word omega_word" "run_accepting run ?\<A>1 word" "omega_run_accepting omega_run ?\<A>2 omega_word" unfolding concatenation_omega_language_def language_auto_def omega_language_auto_def by blast
  have run_props: "length run = Suc (length word)" "run ! 0 = initial_state \<A>" "\<forall> i < length word . (run ! i, word ! i, run ! (Suc i)) \<in> transitions \<A>" "last run = s" using decomposition(2) unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def automaton_between_states_def by auto
  have nonempty: "run \<noteq> []" using run_props(1) by auto
  have omega_props: "omega_run 0 = s" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>" "\<forall> n . \<exists> N > n . omega_run N = s" using decomposition(3) unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def automaton_between_states_def by auto
  define omega_run' where "omega_run' = concat_list_omega (butlast run) omega_run"
  {
    fix i assume i: "i \<le> length word"
    have "omega_run' i = run ! i"
    proof (cases "i < length word")
      case True
      hence less: "i < length (butlast run)" using run_props(1) by simp
      hence "omega_run' i = (butlast run) ! i" unfolding omega_run'_def concat_list_omega_def by simp
      thus ?thesis using nth_butlast[OF less] by simp
    next
      case False
      hence index: "i = length word" using i by simp
      have "omega_run' i = last run" using run_props(1)[folded index] omega_props(1)[folded run_props(4)] unfolding omega_run'_def concat_list_omega_def by simp
      thus ?thesis using last_conv_nth[OF nonempty, unfolded run_props(1)[folded index]] by simp
    qed
  }
  hence initial_segment: "\<forall> i \<le> length word . omega_run' i = run ! i" by blast
  have infinite_segment: "\<forall> i \<ge> length word . omega_run' i = omega_run (i - length word)" using run_props(1) unfolding omega_run'_def concat_list_omega_def by simp
  have init: "omega_run' 0 = initial_state \<A>" using initial_segment[rule_format, of 0, unfolded run_props(2)] by simp
  hence "omega_run' 0 \<in> states \<A>" using assms(1) unfolding automaton_well_defined_def by simp
  moreover {
    fix n
    have trans: "(omega_run' n, omega_word' n, omega_run' (Suc n)) \<in> transitions \<A>"
    proof (cases "n < length word")
      case True
      hence "omega_run' n = run ! n" using initial_segment[rule_format, of n] by simp
      moreover have "omega_run' (Suc n) = run ! (Suc n)" using initial_segment[rule_format, of "Suc n"] True by simp
      moreover have "omega_word' n = word ! n" using decomposition(1) True unfolding concat_list_omega_def by simp
      ultimately show ?thesis using run_props(3)[rule_format, OF True] by auto
    next
      case False
      hence leq: "length word \<le> n" by simp
      have "omega_run' (Suc n) = omega_run (Suc (n - length word))" using infinite_segment[rule_format, of "Suc n", unfolded Suc_diff_le[OF leq]] leq by simp
      moreover have "omega_word' n = omega_word (n - length word)" using decomposition(1) False unfolding concat_list_omega_def by simp
      ultimately show ?thesis using infinite_segment[rule_format, OF leq] omega_props(2)[rule_format, of "n - length word"] by argo
    qed
    obtain N where N: "N > n" "omega_run N = s" using omega_props(3)[rule_format, of n] by blast
    have "n < length word + N" using N(1) by simp
    moreover have "omega_run' (length word + N) \<in> accepting_states \<A>" using infinite_segment[rule_format, of "length word + N"] assms(2)[folded N(2)] by simp
    ultimately have "(omega_run' n, omega_word' n, omega_run' (Suc n)) \<in> transitions \<A>" "\<exists> M > n . omega_run' M \<in> accepting_states \<A>" using trans by blast+
  }
  ultimately have "omega_run_accepting omega_run' \<A> omega_word'" using init unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  thus "omega_word' \<in> omega_language_auto \<A>" unfolding omega_language_auto_def by blast
qed

theorem automaton_between_states_omega_language_left:
  assumes "automaton_well_defined \<A>"
  shows "omega_language_auto \<A> \<subseteq> (\<Union> f \<in> accepting_states \<A> . concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f)))"
proof
  fix omega_word assume "omega_word \<in> omega_language_auto \<A>"
  then obtain omega_run where omega_run: "omega_run_well_defined omega_run \<A> omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>" unfolding omega_language_auto_def omega_run_accepting_def by blast
  obtain f where f: "f \<in> accepting_states \<A>" "infinite {n . omega_run n = f}" using omega_run(2)[folded infinitely_visited_accepting_states_iff[OF assms]] unfolding infinitely_visited_states_def by blast
  have recurrent: "\<forall> n . \<exists> N > n . omega_run N = f" using f(2)[unfolded infinite_nat_iff_unbounded] by blast
  then obtain i where i: "omega_run i = f" by blast
  define run where "run = pre_omega_run omega_run i"
  define word where "word = pre_omega_word omega_word i"
  have "pseudo_run_well_defined run \<A> (initial_state \<A>) word" using omega_prun_implies_pre_prun_well_defined[OF omega_run(1)[unfolded omega_run_well_defined_def], of i] unfolding run_def word_def .
  hence "run_well_defined run (automaton_between_states \<A> (initial_state \<A>) f) word" using automaton_between_states_pseudo_run_iff[of run \<A> "initial_state \<A>" f "initial_state \<A>" word] unfolding run_well_defined_def automaton_between_states_def by auto
  hence word_acc: "word \<in> language_auto (automaton_between_states \<A> (initial_state \<A>) f)" using pre_omega_run_last[of omega_run i, unfolded i] unfolding run_def language_auto_def run_accepting_def automaton_between_states_def by auto
  define omega_run' where "omega_run' = (\<lambda>n . omega_run (n + i))"
  define omega_word' where "omega_word' = (\<lambda>n . omega_word (n + i))"
  have "f \<in> states \<A>" using f(1) assms unfolding automaton_well_defined_def by fast
  hence "omega_run_well_defined omega_run' (automaton_between_states \<A> f f) omega_word'" using omega_run(1) i unfolding omega_run'_def omega_word'_def omega_run_well_defined_def omega_pseudo_run_well_defined_def automaton_between_states_def by auto
  moreover {
    fix n
    obtain N where N: "n + i < N" "omega_run N = f" using recurrent[rule_format, of "n + i"] by blast
    have "n < N - i" using N(1) by auto
    moreover have "omega_run' (N - i) \<in> accepting_states (automaton_between_states \<A> f f)" using N unfolding omega_run'_def automaton_between_states_def by simp
    ultimately have "\<exists> N > n . omega_run' N \<in> accepting_states (automaton_between_states \<A> f f)" by blast
  }
  ultimately have omega_word_acc: "omega_word' \<in> omega_language_auto (automaton_between_states \<A> f f)" unfolding omega_language_auto_def omega_run_accepting_def by blast
  have "omega_word = concat_list_omega word omega_word'" using concat_list_omega_split[of omega_word i, folded word_def omega_word'_def] by simp
  hence "omega_word \<in> concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))" using word_acc omega_word_acc unfolding concatenation_omega_language_def by blast
  thus "omega_word \<in> (\<Union> f \<in> accepting_states \<A> . concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f)))" using f(1) by blast
qed

corollary automaton_between_states_omega_language_right:
  assumes "automaton_well_defined \<A>"
  shows "(\<Union> f \<in> (accepting_states \<A>) . concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))) \<subseteq> omega_language_auto \<A>"
  using automaton_between_states_concatenation_omega_language[OF assms] by fast

theorem automaton_between_states_omega_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "(\<Union> f \<in> accepting_states \<A> . concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))) = omega_language_auto \<A>"
  using automaton_between_states_omega_language_right[OF assms] automaton_between_states_omega_language_left[OF assms] by blast

definition omega_RX :: "('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> 'a omega_regular_expression" where "omega_RX \<A> f = (SOME r . omega_RE_well_defined r (alphabet \<A>) \<and> omega_language_RE r = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f)))"

proposition omega_RX_correctness:
  assumes "\<exists> r . omega_RE_well_defined r (alphabet \<A>) \<and> omega_language_RE r = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))"
  shows "omega_RE_well_defined (omega_RX \<A> f) (alphabet \<A>) \<and> omega_language_RE (omega_RX \<A> f) = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))"
  using someI_ex[OF assms] unfolding omega_RX_def by blast

fun omega_RX_alternation :: "('s, 'a) automaton \<Rightarrow> 's state list \<Rightarrow> 'a omega_regular_expression" where
  "omega_RX_alternation \<A> [] = Omega_power Empty_set" |
  "omega_RX_alternation \<A> (f # acc_states) = Omega_alternation (omega_RX \<A> f) (omega_RX_alternation \<A> acc_states)"

proposition omega_RX_alternation_correctness:
  assumes "automaton_well_defined \<A>" "\<forall> f \<in> set acc_states . \<exists> r . omega_RE_well_defined r (alphabet \<A>) \<and> omega_language_RE r = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))"
  shows "omega_RE_well_defined (omega_RX_alternation \<A> acc_states) (alphabet \<A>) \<and> omega_language_RE (omega_RX_alternation \<A> acc_states) = (\<Union> f \<in> set acc_states . concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f)))"
using assms(2) proof (induction acc_states)
  case Nil show ?case using assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct1, folded empty_set_well_defined, folded omega_power_RE_well_defined] omega_power_language_of_empty_language[of "language_RE Empty_set", simplified] by simp
next
  case (Cons f acc_states)
  have props: "omega_RE_well_defined (omega_RX \<A> f) (alphabet \<A>)" "omega_language_RE (omega_RX \<A> f) = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))" using omega_RX_correctness[of \<A> f] Cons.prems by simp+
  moreover have "omega_RE_well_defined (omega_RX_alternation \<A> acc_states) (alphabet \<A>)" "omega_language_RE (omega_RX_alternation \<A> acc_states) = (\<Union> f \<in> set acc_states . concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f)))" using Cons by auto
  ultimately show ?case using omega_alternation_RE_well_defined[of "omega_RX \<A> f" "omega_RX_alternation \<A> acc_states" "alphabet \<A>"] by simp
qed

lemma enum_accepting_states:
  assumes "automaton_well_defined \<A>"
  shows "set (enum_of_finite (accepting_states \<A>)) = accepting_states \<A>"
  using enum_of_finite_correctness[of "accepting_states \<A>"] finite_accepting_states_and_transitions[OF assms] by blast

definition omega_RX_big_alternation :: "('s, 'a) automaton \<Rightarrow> 'a omega_regular_expression" where "omega_RX_big_alternation \<A> = omega_RX_alternation \<A> (enum_of_finite (accepting_states \<A>))"

proposition omega_RX_big_alternation_correctness:
  assumes "automaton_well_defined \<A>" "\<forall> f \<in> accepting_states \<A> . \<exists> r . omega_RE_well_defined r (alphabet \<A>) \<and> omega_language_RE r = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))"
  shows "omega_RE_well_defined (omega_RX_big_alternation \<A>) (alphabet \<A>) \<and> omega_language_RE (omega_RX_big_alternation \<A>) = (\<Union> f \<in> accepting_states \<A> . concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f)))"
  using omega_RX_alternation_correctness[OF assms(1), of "enum_of_finite (accepting_states \<A>)", unfolded enum_accepting_states[OF assms(1)], OF assms(2)] unfolding omega_RX_big_alternation_def .



text \<open>Equivalence of expressive power\<close>
theorem existence_omega_regular_expression_for_automaton:
  assumes "automaton_well_defined (\<A> :: ('s, 'a) automaton)"
  shows "\<exists> (r :: 'a omega_regular_expression) . omega_RE_well_defined r (alphabet \<A>) \<and> omega_language_RE r = omega_language_auto \<A>"
proof -
  have states: "initial_state \<A> \<in> states \<A>" "\<forall> f \<in> accepting_states \<A> . f \<in> states \<A>" using assms unfolding automaton_well_defined_def by auto
  {
    fix f assume f: "f \<in> accepting_states \<A>"
    obtain r1 r2 where r: "RE_well_defined r1 (alphabet \<A>)" "language_RE r1 = language_auto (automaton_between_states \<A> (initial_state \<A>) f)" "RE_well_defined r2 (alphabet \<A>)" "language_RE r2 = language_auto (automaton_between_states \<A> f f)" using existence_regular_expression_for_automaton[OF automaton_between_states_well_defined[OF assms states(1) states(2)[rule_format, OF f]]] existence_regular_expression_for_automaton[OF automaton_between_states_well_defined[OF assms states(2)[rule_format, OF f] states(2)[rule_format, OF f]]] unfolding automaton_between_states_alphabet by blast
    have "omega_RE_well_defined (Left_concatenation r1 (Omega_power r2)) (alphabet \<A>) \<and> omega_language_RE (Left_concatenation r1 (Omega_power r2)) = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))" using r(1-3) automaton_between_states_omega_power_correctness[OF assms states(2)[rule_format, OF f], folded r(4)] unfolding left_concatenation_RE_well_defined omega_power_RE_well_defined by simp
    hence "\<exists> r . omega_RE_well_defined r (alphabet \<A>) \<and> omega_language_RE r = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))" by blast
  }
  hence existence: "\<forall> f \<in> accepting_states \<A> . \<exists> r . omega_RE_well_defined r (alphabet \<A>) \<and> omega_language_RE r = concatenation_omega_language (language_auto (automaton_between_states \<A> (initial_state \<A>) f)) (omega_language_auto (automaton_between_states \<A> f f))" by blast
  have "omega_RE_well_defined (omega_RX_big_alternation \<A>) (alphabet \<A>) \<and> omega_language_RE (omega_RX_big_alternation \<A>) = omega_language_auto \<A>" using automaton_between_states_omega_language_correctness[OF assms] omega_RX_big_alternation_correctness[OF assms existence] by simp
  thus ?thesis by blast
qed

theorem expressive_power_automata_omega_regular_expressions:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} = {L . \<exists> (r :: 'a omega_regular_expression) . omega_RE_well_defined r \<Sigma> \<and> omega_language_RE r = L}"
  using existence_automaton_for_omega_regular_expression[OF _ assms, of _ \<Sigma>] existence_omega_regular_expression_for_automaton by blast

end