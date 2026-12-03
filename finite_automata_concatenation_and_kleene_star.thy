theory finite_automata_concatenation_and_kleene_star

imports finite_automata_with_epsilon_transitions

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Concatenation language\<close>
definition concatenation_language :: "'a language \<Rightarrow> 'a language \<Rightarrow> 'a language" where "concatenation_language L1 L2 = {word1 @ word2 | word1 word2 . word1 \<in> L1 \<and> word2 \<in> L2}"

proposition concatenation_language_associative: "concatenation_language (concatenation_language L1 L2) L3 = concatenation_language L1 (concatenation_language L2 L3)"
proof
  show "concatenation_language (concatenation_language L1 L2) L3 \<subseteq> concatenation_language L1 (concatenation_language L2 L3)" unfolding concatenation_language_def by fastforce
  {
    fix word assume "word \<in> concatenation_language L1 (concatenation_language L2 L3)"
    then obtain word1 word2 word3 where words: "word = word1 @ word2 @ word3" "word1 \<in> L1" "word2 \<in> L2" "word3 \<in> L3" unfolding concatenation_language_def by blast
    have "word \<in> concatenation_language (concatenation_language L1 L2) L3" using append_assoc[of word1 word2 word3, folded words(1)] words(2-4) unfolding concatenation_language_def by blast
  }
  thus "concatenation_language L1 (concatenation_language L2 L3) \<subseteq> concatenation_language (concatenation_language L1 L2) L3" by blast
qed

proposition concatenation_language_well_defined:
  assumes "language_well_defined L1 \<Sigma>1" "language_well_defined L2 \<Sigma>2"
  shows "language_well_defined (concatenation_language L1 L2) (\<Sigma>1 \<union> \<Sigma>2)"
  using assms unfolding language_well_defined_def concatenation_language_def word_well_defined_def by fastforce

proposition concatenation_language_well_defined_iff:
  assumes "L1 \<noteq> {}" "L2 \<noteq> {}"
  shows "language_well_defined (concatenation_language L1 L2) (\<Sigma>1 \<union> \<Sigma>2) \<longleftrightarrow> language_well_defined L1 (\<Sigma>1 \<union> \<Sigma>2) \<and> language_well_defined L2 (\<Sigma>1 \<union> \<Sigma>2)"
proof
  assume well_def: "language_well_defined (concatenation_language L1 L2) (\<Sigma>1 \<union> \<Sigma>2)"
  obtain word1 word2 where "word1 \<in> L1" "word2 \<in> L2" using assms by blast
  hence "\<forall> word \<in> L1 . word @ word2 \<in> concatenation_language L1 L2" "\<forall> word \<in> L2 . word1 @ word \<in> concatenation_language L1 L2" unfolding concatenation_language_def by fast+
  hence "\<forall> word \<in> L1 . word_well_defined word (\<Sigma>1 \<union> \<Sigma>2)" "\<forall> word \<in> L2 . word_well_defined word (\<Sigma>1 \<union> \<Sigma>2)" using well_def unfolding language_well_defined_def word_well_defined_def by fastforce+
  thus "language_well_defined L1 (\<Sigma>1 \<union> \<Sigma>2) \<and> language_well_defined L2 (\<Sigma>1 \<union> \<Sigma>2)" using well_def[unfolded language_well_defined_def, THEN conjunct1] unfolding language_well_defined_def by blast
next
  assume "language_well_defined L1 (\<Sigma>1 \<union> \<Sigma>2) \<and> language_well_defined L2 (\<Sigma>1 \<union> \<Sigma>2)"
  thus "language_well_defined (concatenation_language L1 L2) (\<Sigma>1 \<union> \<Sigma>2)" using concatenation_language_well_defined[of L1 "\<Sigma>1 \<union> \<Sigma>2" L2 "\<Sigma>1 \<union> \<Sigma>2"] by simp
qed

definition concatenation_epsilon_automaton_helper :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) automaton \<Rightarrow> ('s , 'a + unit) automaton" where
  "concatenation_epsilon_automaton_helper \<A>1 \<A>2 = Automaton
    (states \<A>1 \<union> states \<A>2)
    ((image Inl (alphabet \<A>1 \<union> alphabet \<A>2)) \<union> {Inr()})
    ((image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions \<A>1)) \<union> (image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions \<A>2)) \<union> {(s1, Inr(), s2) | s1 s2 . s1 \<in> accepting_states \<A>1 \<and> s2 = initial_state \<A>2})
    (initial_state \<A>1)
    (accepting_states \<A>2)"

proposition concatenation_epsilon_automaton_helper_well_defined:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined (concatenation_epsilon_automaton_helper \<A>1 \<A>2)"
proof -
  let ?\<A> = "concatenation_epsilon_automaton_helper \<A>1 \<A>2"
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding concatenation_epsilon_automaton_helper_def automaton_well_defined_def by auto
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    hence "(s, a, s') \<in> image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions \<A>1) \<union> image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions \<A>2) \<union> {(s1, Inr(), s2) | s1 s2 . s1 \<in> accepting_states \<A>1 \<and> s2 = initial_state \<A>2}" unfolding concatenation_epsilon_automaton_helper_def by simp
    hence "s \<in> states \<A>1 \<union> states \<A>2" "a \<in> image Inl (alphabet \<A>1 \<union> alphabet \<A>2) \<union> {Inr()}" "s' \<in> states \<A>1 \<union> states \<A>2" using assms unfolding automaton_well_defined_def by fast+
    hence "s \<in> states ?\<A>" "a \<in> alphabet ?\<A>" "s' \<in> states ?\<A>" unfolding concatenation_epsilon_automaton_helper_def by auto
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by force
qed
  
text \<open>Concatenation automaton of two automata\<close>
definition concatenation_automaton :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) automaton \<Rightarrow> ('s \<times> nat , 'a + unit) automaton" where "concatenation_automaton \<A>1 \<A>2 = concatenation_epsilon_automaton_helper (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)"

lemma concatenation_automaton_alphabet: "alphabet (concatenation_automaton \<A>1 \<A>2) = (image Inl (alphabet \<A>1 \<union> alphabet \<A>2)) \<union> {Inr()}"
  unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def type_encode_automaton_def by force

proposition concatenation_automaton_well_defined:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined (concatenation_automaton \<A>1 \<A>2)"
  using concatenation_epsilon_automaton_helper_well_defined[OF cross_renaming_iso_automaton_well_defined[OF assms(1)] cross_renaming_iso_automaton_well_defined[OF assms(2)], of 1 2] unfolding concatenation_automaton_def .

lemma concatenation_automaton_component1_transition:
  assumes "automaton_well_defined \<A>2" "(s1, Inl a, s2) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" "s1 \<in> states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)"
  shows "(s1, a, s2) \<in> transitions (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)"
proof -
  have "(s1, Inl a, s2) \<in> image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)) \<union> image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)) \<union> {(s1, Inr(), s2) | s1 s2 . s1 \<in> accepting_states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) \<and> s2 = initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)}" using assms(2) unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by force
  thus ?thesis using assms(3) transition_components_well_defined[OF cross_renaming_iso_automaton_well_defined[OF assms(1), of 2]] cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] by fast
qed

lemma concatenation_automaton_component2_transition:
  assumes "automaton_well_defined \<A>1" "(s1, Inl a, s2) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" "s1 \<in> states (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)"
  shows "(s1, a, s2) \<in> transitions (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)"
proof -
  have "(s1, Inl a, s2) \<in> image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)) \<union> image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)) \<union> {(s1, Inr(), s2) | s1 s2 . s1 \<in> accepting_states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) \<and> s2 = initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)}" using assms(2) unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by force
  thus ?thesis using assms(3) transition_components_well_defined[OF cross_renaming_iso_automaton_well_defined[OF assms(1), of 1]] cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] by fast
qed

lemma concatenation_automaton_component1_pseudo_run_left:
  assumes "pseudo_run_well_defined prun1 \<A>1 s1 word1"
  shows "pseudo_run_well_defined (map (cross_renaming_iso 1) prun1) (concatenation_automaton \<A>1 \<A>2) (s1, 1) (map Inl word1)"
proof -
  have props: "length prun1 = Suc (length word1)" "prun1 ! 0 = s1" "s1 \<in> states \<A>1" "\<forall> i < length word1 . (prun1 ! i, word1 ! i, prun1 ! Suc i) \<in> transitions \<A>1" using assms unfolding pseudo_run_well_defined_def by auto
  have "prun1 \<noteq> []" using props(1) by auto
  hence "map (cross_renaming_iso 1) prun1 ! 0 = (s1, 1)" using props(2) unfolding cross_renaming_iso_def by simp
  moreover have "(s1, 1) \<in> states (concatenation_automaton \<A>1 \<A>2)" using props(3) unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def type_encode_automaton_def cross_renaming_iso_def by auto
  moreover {
    fix i assume i: "i < length word1"
    have "((prun1 ! i, 1), word1 ! i, (prun1 ! Suc i, 1)) \<in> transitions (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)" using props(4)[rule_format, OF i] unfolding type_encode_automaton_def cross_renaming_iso_def by force
    hence "((prun1 ! i, 1), Inl (word1 ! i), (prun1 ! Suc i, 1)) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by force
    hence "(map (cross_renaming_iso 1) prun1 ! i, map Inl word1 ! i, map (cross_renaming_iso 1) prun1 ! Suc i) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" using i props(1) unfolding cross_renaming_iso_def by simp
  }
  ultimately show ?thesis using props(1) unfolding pseudo_run_well_defined_def by auto
qed

lemma concatenation_automaton_component2_pseudo_run_left:
  assumes "pseudo_run_well_defined prun2 \<A>2 s2 word2"
  shows "pseudo_run_well_defined (map (cross_renaming_iso 2) prun2) (concatenation_automaton \<A>1 \<A>2) (s2, 2) (map Inl word2)"
proof -
  have props: "length prun2 = Suc (length word2)" "prun2 ! 0 = s2" "s2 \<in> states \<A>2" "\<forall> i < length word2 . (prun2 ! i, word2 ! i, prun2 ! Suc i) \<in> transitions \<A>2" using assms unfolding pseudo_run_well_defined_def by auto
  have "prun2 \<noteq> []" using props(1) by auto
  hence "map (cross_renaming_iso 2) prun2 ! 0 = (s2, 2)" using props(2) unfolding cross_renaming_iso_def by simp
  moreover have "(s2, 2) \<in> states (concatenation_automaton \<A>1 \<A>2)" using props(3) unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def type_encode_automaton_def cross_renaming_iso_def by auto
  moreover {
    fix i assume i: "i < length word2"
    have "((prun2 ! i, 2), word2 ! i, (prun2 ! Suc i, 2)) \<in> transitions (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)" using props(4)[rule_format, OF i] unfolding type_encode_automaton_def cross_renaming_iso_def by force
    hence "((prun2 ! i, 2), Inl (word2 ! i), (prun2 ! Suc i, 2)) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by force
    hence "(map (cross_renaming_iso 2) prun2 ! i, map Inl word2 ! i, map (cross_renaming_iso 2) prun2 ! Suc i) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" using i props(1) unfolding cross_renaming_iso_def by simp
  }
  ultimately show ?thesis using props(1) unfolding pseudo_run_well_defined_def by auto
qed

lemma concatenation_automaton_language_left:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "concatenation_language (language_auto \<A>1) (language_auto \<A>2) \<subseteq> epsilon_free_language (language_auto (concatenation_automaton \<A>1 \<A>2))"
proof
  fix word assume "word \<in> concatenation_language (language_auto \<A>1) (language_auto \<A>2)"
  then obtain word1 word2 where words: "word1 \<in> language_auto \<A>1" "word2 \<in> language_auto \<A>2" "word = word1 @ word2" unfolding concatenation_language_def by blast
  obtain run1 run2 where runs: "run_accepting run1 \<A>1 word1" "run_accepting run2 \<A>2 word2" using words(1,2) unfolding language_auto_def by blast
  let ?\<A> = "concatenation_automaton \<A>1 \<A>2"
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  let ?run1 = "map (cross_renaming_iso 1) run1"
  let ?run2 = "map (cross_renaming_iso 2) run2"
  have prun: "pseudo_run_well_defined run1 \<A>1 (initial_state \<A>1) word1" "last run1 \<in> accepting_states \<A>1" "pseudo_run_well_defined run2 \<A>2 (initial_state \<A>2) word2" "last run2 \<in> accepting_states \<A>2" using runs unfolding run_accepting_def run_well_defined_def by auto
  have nonempty: "run1 \<noteq> []" "run2 \<noteq> []" using prun(1,3) unfolding pseudo_run_well_defined_def by auto
  have run: "pseudo_run_well_defined ?run1 ?\<A> (initial_state ?\<A>1) (map Inl word1)" "pseudo_run_well_defined ?run2 ?\<A> (initial_state ?\<A>2) (map Inl word2)" using concatenation_automaton_component1_pseudo_run_left[OF prun(1), of \<A>2] concatenation_automaton_component2_pseudo_run_left[OF prun(3), of \<A>1] unfolding type_encode_automaton_def cross_renaming_iso_def by auto
  have "last ?run1 \<in> accepting_states ?\<A>1" using prun(2) last_map[OF nonempty(1), of "cross_renaming_iso 1"] unfolding type_encode_automaton_def cross_renaming_iso_def by auto
  hence "(last ?run1, Inr(), initial_state ?\<A>2) \<in> {(s1, Inr(), s2) | s1 s2 . s1 \<in> accepting_states ?\<A>1 \<and> s2 = initial_state ?\<A>2}" by blast
  hence "(last ?run1, Inr(), initial_state ?\<A>2) \<in> image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions ?\<A>1) \<union> image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions ?\<A>2) \<union> {(s1, Inr(), s2) | s1 s2 . s1 \<in> accepting_states ?\<A>1 \<and> s2 = initial_state ?\<A>2}" by blast
  hence bridge_trans: "(last ?run1, Inr(), initial_state ?\<A>2) \<in> transitions ?\<A>" unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by simp
  have state: "last ?run1 \<in> states ?\<A>" using transition_components_well_defined[OF concatenation_automaton_well_defined[OF assms(1,2)] bridge_trans] by auto
  have bridge: "pseudo_run_well_defined [last ?run1, initial_state ?\<A>2] ?\<A> (last ?run1) [Inr()]" using state bridge_trans unfolding pseudo_run_well_defined_def by auto
  have "pseudo_run_well_defined (?run1 @ [initial_state ?\<A>2]) ?\<A> (initial_state ?\<A>1) (map Inl word1 @ [Inr()])" using pseudo_run_well_defined_append_tl[OF run(1) bridge] by simp
  moreover have "initial_state ?\<A>1 = initial_state ?\<A>" unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by auto
  ultimately have first: "pseudo_run_well_defined (?run1 @ [initial_state ?\<A>2]) ?\<A> (initial_state ?\<A>) (map Inl word1 @ [Inr()])" by simp
  have nonempty2: "?run2 \<noteq> []" using nonempty(2) by simp
  have init: "?run2 ! 0 = initial_state ?\<A>2" using run(2) unfolding pseudo_run_well_defined_def by auto
  have append: "?run1 @ [initial_state ?\<A>2] @ tl ?run2 = ?run1 @ ?run2" using list.collapse[OF nonempty2, unfolded hd_conv_nth[OF nonempty2], unfolded init] by auto
  have prem: "pseudo_run_well_defined ?run2 ?\<A> (last (?run1 @ [initial_state ?\<A>2])) (map Inl word2)" using run(2) by simp
  have "pseudo_run_well_defined ((?run1 @ [initial_state ?\<A>2]) @ tl ?run2) ?\<A> (initial_state ?\<A>) ((map Inl word1 @ [Inr()]) @ map Inl word2)" using pseudo_run_well_defined_append_tl[OF first prem] by blast
  hence transformed: "pseudo_run_well_defined (?run1 @ ?run2) ?\<A> (initial_state ?\<A>) (map Inl word1 @ [Inr()] @ map Inl word2)" using append by simp
  have "last ?run2 \<in> accepting_states ?\<A>" using runs(2) last_map[OF nonempty(2), of "cross_renaming_iso 2"] unfolding run_accepting_def concatenation_automaton_def concatenation_epsilon_automaton_helper_def type_encode_automaton_def cross_renaming_iso_def by force
  hence "map Inl word1 @ [Inr()] @ map Inl word2 \<in> language_auto ?\<A>" using transformed nonempty2 unfolding language_auto_def run_accepting_def run_well_defined_def by auto
  moreover have "remove_epsilon (map Inl word1 @ [Inr()] @ map Inl word2) = word" using words(3) remove_epsilon_append[of "map Inl word1" "[Inr()] @ map Inl word2", unfolded remove_epsilon_map_Inl[of word1] remove_epsilon_append[of "[Inr()]" "map Inl word2", unfolded remove_epsilon_map_Inl[of word2]]] by simp
  ultimately show "word \<in> epsilon_free_language (language_auto ?\<A>)" unfolding epsilon_free_language_def by blast
qed

lemma concatenation_automaton_component2_closed:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "(s1, a, s2) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" "s1 \<in> states (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)"
  shows "s2 \<in> states (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)"
proof (cases a)
  case (Inl b) show ?thesis using transition_components_well_defined[OF cross_renaming_iso_automaton_well_defined[OF assms(2)] concatenation_automaton_component2_transition[OF assms(1) assms(3)[unfolded Inl] assms(4)], THEN conjunct2, THEN conjunct2] .
next
  case Inr
  hence "a = Inr()" by auto
  hence "s1 \<in> accepting_states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)" using assms(3) unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by auto
  hence "s1 \<in> states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)" using cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] unfolding automaton_well_defined_def by blast
  thus ?thesis using assms(4) cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] by auto
qed

lemma concatenation_automaton_epsilon_unique:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "run_accepting run (concatenation_automaton \<A>1 \<A>2) word" "i < length word" "word ! i = Inr()" "j < length word" "word ! j = Inr()"
  shows "i = j"
proof -
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  have props: "length run = Suc (length word)" "\<forall> k < length word . (run ! k, word ! k, run ! Suc k) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" using assms(3) unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by blast+
  {
    fix k l assume kl: "k < length word" "word ! k = Inr()" "l < length word" "word ! l = Inr()" "k < l"
    have "run ! Suc k = initial_state ?\<A>2" using props(2)[rule_format, OF kl(1), unfolded kl(2)] unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by force
    hence first_A2: "run ! Suc k \<in> states ?\<A>2" using cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] unfolding automaton_well_defined_def by auto
    {
      fix n assume assm: "k < n" "n < length run"
      have "run ! n \<in> states ?\<A>2"
      using assm proof (induction n)
        case 0 show ?case using 0(1) by simp
      next
        case (Suc n)
        show ?case
        proof (cases "k = n")
          case True show ?thesis using first_A2[unfolded True] .
        next
          case False
          hence prems: "k < n" "n < length run" "n < length word" using Suc.prems props(1) by auto
          show ?thesis using concatenation_automaton_component2_closed[OF assms(1,2) props(2)[rule_format, OF prems(3)] Suc.IH[OF prems(1,2)]] .
        qed
      qed
    }
    hence run_l: "run ! l \<in> states ?\<A>2" using kl(3,5) props(1) by force
    have "run ! l \<in> accepting_states ?\<A>1" using props(2)[rule_format, OF kl(3), unfolded kl(4)] unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by force
    hence "run ! l \<in> states ?\<A>1" using cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] unfolding automaton_well_defined_def by fast
    hence False using run_l cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] by blast
  }
  hence ordered: "\<forall> k l . k < length word \<and> word ! k = Inr() \<and> l < length word \<and> word ! l = Inr() \<and> k < l \<longrightarrow> False" by blast
  show ?thesis using ordered[rule_format, of i j] ordered[rule_format, of j i] assms(4-7) by force
qed

proposition concatenation_automaton_unique_epsilon_position:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "run_accepting run (concatenation_automaton \<A>1 \<A>2) word"
  shows "\<exists>! k . k < length word \<and> word ! k = Inr()"
proof -
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  have props: "length run = Suc (length word)" "run ! 0 = initial_state (concatenation_automaton \<A>1 \<A>2)" "\<forall> k < length word . (run ! k, word ! k, run ! Suc k) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" "last run \<in> accepting_states (concatenation_automaton \<A>1 \<A>2)" using assms(3) unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by auto
  have nonempty: "run \<noteq> []" using props(1) by auto
  have last_A2: "last run \<in> states ?\<A>2" using props(4) cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def automaton_well_defined_def by fastforce
  have "\<exists> k < length word . word ! k = Inr()"
  proof (rule ccontr)
    assume "\<not> (\<exists> k < length word . word ! k = Inr())"
    hence no_eps: "Inr() \<notin> set word" using in_set_conv_nth[of "Inr()" word] by blast
    have "initial_state (concatenation_automaton \<A>1 \<A>2) = initial_state ?\<A>1" unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by simp
    hence init_A1: "run ! 0 \<in> states ?\<A>1" using props(2) cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] unfolding automaton_well_defined_def by argo
    {
      fix k assume "k < length run"
      hence "run ! k \<in> states ?\<A>1"
      proof (induction k)
        case 0 show ?case using init_A1 .
      next
        case (Suc k)
        have k_word: "k < length word" using Suc.prems props(1) by simp
        have "word ! k \<noteq> Inr()" using no_eps nth_mem[OF k_word] by auto
        then obtain a where a: "word ! k = Inl a" by (cases "word ! k") auto
        have k_run: "k < length run" using Suc.prems by simp
        show ?case using transition_components_well_defined[OF cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] concatenation_automaton_component1_transition[OF assms(2) props(3)[rule_format, OF k_word, unfolded a] Suc.IH[OF k_run]], THEN conjunct2, THEN conjunct2] .
      qed
    }
    hence "run ! length word \<in> states ?\<A>1" using props(1) by simp
    hence "last run \<in> states ?\<A>1" using last_conv_nth[OF nonempty] props(1) by simp
    thus False using last_A2 cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] by blast
  qed
  thus ?thesis using concatenation_automaton_epsilon_unique[OF assms] by blast
qed

lemma concatenation_automaton_component1_run_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "run_well_defined run (concatenation_automaton \<A>1 \<A>2) word" "Inr() \<notin> set word"
  shows "run_well_defined run (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) (remove_epsilon word)"
using assms(3,4) proof (induction word arbitrary: run rule: rev_induct)
  case Nil
  have "run = [initial_state (concatenation_automaton \<A>1 \<A>2)]" using Nil.prems(1) unfolding run_well_defined_def pseudo_run_well_defined_def by (cases run) auto
  hence "run = [initial_state (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)]" unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by simp
  thus ?case using cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] unfolding run_well_defined_def pseudo_run_well_defined_def automaton_well_defined_def by auto
next
  case (snoc a word)
  have nonempty: "run \<noteq> []" using snoc.prems(1) unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  hence prem: "pseudo_run_well_defined (butlast run @ [last run]) (concatenation_automaton \<A>1 \<A>2) (initial_state (concatenation_automaton \<A>1 \<A>2)) (word @ [a])" using snoc.prems(1) unfolding run_well_defined_def by simp
  have split: "run_well_defined (butlast run) (concatenation_automaton \<A>1 \<A>2) word" "(last (butlast run), a, last run) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by auto
  have no_eps: "Inr() \<notin> set word" "a \<noteq> Inr()" using snoc.prems(2) by auto
  obtain b where a: "a = Inl b" using no_eps(2) by (cases a) auto
  hence word: "remove_epsilon (word @ [a]) = remove_epsilon word @ [b]" using remove_epsilon_append[of word "[a]"] by simp
  show ?case using cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] prun_well_defined_induction_snoc[OF snoc.IH[OF split(1) no_eps(1), unfolded run_well_defined_def] concatenation_automaton_component1_transition[OF assms(2) split(2)[unfolded a] last_of_prun_is_state[OF cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] snoc.IH[OF split(1) no_eps(1), unfolded run_well_defined_def]]], folded word] nonempty unfolding run_well_defined_def automaton_well_defined_def by force
qed

lemma concatenation_automaton_component2_run_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "pseudo_run_well_defined run (concatenation_automaton \<A>1 \<A>2) (initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)) word" "Inr() \<notin> set word"
  shows "run_well_defined run (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) (remove_epsilon word)"
using assms(3,4) proof (induction word arbitrary: run rule: rev_induct)
  case Nil
  hence "run = [initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)]" unfolding pseudo_run_well_defined_def by (cases run) auto
  thus ?case using cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] unfolding run_well_defined_def pseudo_run_well_defined_def automaton_well_defined_def by auto
next
  case (snoc a word)
  have nonempty: "run \<noteq> []" using snoc.prems(1) unfolding pseudo_run_well_defined_def by auto
  have prem: "pseudo_run_well_defined (butlast run @ [last run]) (concatenation_automaton \<A>1 \<A>2) (initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)) (word @ [a])" using snoc.prems(1) unfolding append_butlast_last_id[OF nonempty] .
  have split: "pseudo_run_well_defined (butlast run) (concatenation_automaton \<A>1 \<A>2) (initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)) word" "(last (butlast run), a, last run) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" using prun_well_defined_snoc[OF prem] by auto
  have no_eps: "Inr() \<notin> set word" "a \<noteq> Inr()" using snoc.prems(2) by auto
  obtain b where a: "a = Inl b" using no_eps(2) by (cases a) auto
  hence word: "remove_epsilon (word @ [a]) = remove_epsilon word @ [b]" using remove_epsilon_append[of word "[a]"] by simp
  show ?case using cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] prun_well_defined_induction_snoc[OF snoc.IH[OF split(1) no_eps(1), unfolded run_well_defined_def] concatenation_automaton_component2_transition[OF assms(1) split(2)[unfolded a] last_of_prun_is_state[OF cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] snoc.IH[OF split(1) no_eps(1), unfolded run_well_defined_def]]], folded word] nonempty unfolding run_well_defined_def automaton_well_defined_def by force
qed

theorem concatenation_automaton_language_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "epsilon_free_language (language_auto (concatenation_automaton \<A>1 \<A>2)) \<subseteq> concatenation_language (language_auto \<A>1) (language_auto \<A>2)"
proof
  fix word assume "word \<in> epsilon_free_language (language_auto (concatenation_automaton \<A>1 \<A>2))"
  then obtain word' where word': "remove_epsilon word' = word" "word' \<in> language_auto (concatenation_automaton \<A>1 \<A>2)" unfolding epsilon_free_language_def by blast
  obtain run where run: "run_accepting run (concatenation_automaton \<A>1 \<A>2) word'" using word'(2) unfolding language_auto_def by blast
  hence props: "length run = Suc (length word')" "\<forall> k < length word' . (run ! k, word' ! k, run ! Suc k) \<in> transitions (concatenation_automaton \<A>1 \<A>2)" "last run \<in> accepting_states (concatenation_automaton \<A>1 \<A>2)" unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by blast+
  obtain k where k: "k < length word'" "word' ! k = Inr()" "\<forall> i < length word' . i \<noteq> k \<longrightarrow> word' ! i \<noteq> Inr()" using concatenation_automaton_unique_epsilon_position[OF assms run] by blast
  have bridge_states: "run ! k \<in> accepting_states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)" "run ! Suc k = initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)" using props(2)[rule_format, OF k(1), unfolded k(2)] unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by auto
  let ?run1 = "take (Suc k) run"
  let ?word1 = "take k word'"
  have no_eps1: "Inr() \<notin> set ?word1" using k(3) unfolding in_set_conv_nth by force
  have nonempty: "?run1 \<noteq> []" "length ?run1 = Suc k" using k(1) props(1) by force+
  have "last ?run1 = run ! k" using last_conv_nth[OF nonempty(1), unfolded nonempty(2)] by force
  hence run1acc: "run_accepting ?run1 (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) (remove_epsilon ?word1)" using concatenation_automaton_component1_run_right[OF assms(1,2) run_well_defined_take[OF run[unfolded run_accepting_def, THEN conjunct1]] no_eps1] bridge_states(1) unfolding run_accepting_def by argo
  let ?run2 = "drop (Suc k) run"
  let ?word2 = "drop (Suc k) word'"
  have no_eps2: "Inr() \<notin> set ?word2" using k(3) unfolding in_set_conv_nth by force
  have k_le: "Suc k \<le> length word'" using k(1) by simp
  have prem: "pseudo_run_well_defined ?run2 (concatenation_automaton \<A>1 \<A>2) (initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)) ?word2" using pseudo_run_well_defined_drop[OF concatenation_automaton_well_defined[OF assms(1,2)] run[unfolded run_accepting_def run_well_defined_def, THEN conjunct1] k_le, unfolded bridge_states(2)] .
  hence "?run2 \<noteq> []" unfolding pseudo_run_well_defined_def by auto
  hence "last ?run2 = last run" by auto
  moreover have "last run \<in> accepting_states (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)" using props(3) unfolding concatenation_automaton_def concatenation_epsilon_automaton_helper_def by auto
  ultimately have run2acc: "run_accepting ?run2 (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) (remove_epsilon ?word2)" using concatenation_automaton_component2_run_right[OF assms(1,2) prem no_eps2] unfolding run_accepting_def by argo
  have words: "remove_epsilon ?word1 \<in> language_auto \<A>1" "remove_epsilon ?word2 \<in> language_auto \<A>2" using cross_renaming_iso_automaton_language_correctness_soft[OF assms(1), of 1] cross_renaming_iso_automaton_language_correctness_soft[OF assms(2), of 2] run1acc run2acc unfolding language_auto_def by blast+
  have "word' = ?word1 @ [Inr()] @ ?word2" using Cons_nth_drop_Suc[OF k(1), unfolded k(2)] by force
  hence "word = remove_epsilon ?word1 @ remove_epsilon ?word2" using word'(1) remove_epsilon_append[of ?word1 "[Inr()] @ ?word2"] remove_epsilon_append[of "[Inr()]" ?word2] by simp
  thus "word \<in> concatenation_language (language_auto \<A>1) (language_auto \<A>2)" using words unfolding concatenation_language_def by blast
qed

text \<open>Language equivalence of the concatenation automaton\<close>
theorem concatenation_automaton_language_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "epsilon_free_language (language_auto (concatenation_automaton \<A>1 \<A>2)) = concatenation_language (language_auto \<A>1) (language_auto \<A>2)"
  using concatenation_automaton_language_left[OF assms] concatenation_automaton_language_right[OF assms] by blast

text \<open>Correctness of the concatenation automaton construction\<close>
theorem concatenation_automaton_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined (concatenation_automaton \<A>1 \<A>2) \<and> alphabet (concatenation_automaton \<A>1 \<A>2) = (image Inl (alphabet \<A>1 \<union> alphabet \<A>2)) \<union> {Inr()} \<and> epsilon_free_language (language_auto (concatenation_automaton \<A>1 \<A>2)) = concatenation_language (language_auto \<A>1) (language_auto \<A>2)"
  using concatenation_automaton_well_defined[OF assms] concatenation_automaton_alphabet[of \<A>1 \<A>2] concatenation_automaton_language_correctness[OF assms] by blast

theorem existence_concatenation_automaton_same_type:
  assumes "automaton_well_defined (\<A>1 :: ('t, 'a) automaton)" "automaton_well_defined (\<A>2 :: ('r, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = alphabet \<A>1 \<union> alphabet \<A>2 \<and> language_auto \<A> = concatenation_language (language_auto \<A>1) (language_auto \<A>2)"
proof -
  obtain \<A>1' :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1'" "alphabet \<A>1' = alphabet \<A>1" "language_auto \<A>1' = language_auto \<A>1" using existence_soft_iso_automaton_language[OF assms(1,3)] by blast
  obtain \<A>2' :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2'" "alphabet \<A>2' = alphabet \<A>2" "language_auto \<A>2' = language_auto \<A>2" using existence_soft_iso_automaton_language[OF assms(2,3)] by blast
  have props: "automaton_well_defined (epsilon_automaton_to_automaton (concatenation_automaton \<A>1' \<A>2'))" "alphabet (epsilon_automaton_to_automaton (concatenation_automaton \<A>1' \<A>2')) = alphabet \<A>1 \<union> alphabet \<A>2" "language_auto (epsilon_automaton_to_automaton (concatenation_automaton \<A>1' \<A>2')) = concatenation_language (language_auto \<A>1) (language_auto \<A>2)" using epsilon_automaton_to_automaton_correctness[OF concatenation_automaton_well_defined[OF A1(1) A2(1)]] concatenation_automaton_correctness[OF A1(1) A2(1)] A1(2,3) A2(2,3) unfolding epsilon_free_alphabet_def by auto
  thus ?thesis using existence_soft_iso_automaton_language[OF props(1) assms(3)] by auto
qed




fun kleene_star_language_helper :: "'a language \<Rightarrow> nat \<Rightarrow> 'a language" where
  "kleene_star_language_helper L 0 = {[]}" |
  "kleene_star_language_helper L (Suc n) = concatenation_language (kleene_star_language_helper L n) L"

proposition kleene_star_language_helper_well_defined:
  assumes "language_well_defined L \<Sigma>"
  shows "language_well_defined (kleene_star_language_helper L n) \<Sigma>"
proof (induction n)
  case 0 show ?case using assms unfolding language_well_defined_def word_well_defined_def by simp
next
  case (Suc n) show ?case using concatenation_language_well_defined[OF Suc.IH assms] by simp
qed

proposition kleene_star_language_helper_well_defined_iff:
  assumes "n > 0"
  shows "language_well_defined (kleene_star_language_helper L n) \<Sigma> \<longleftrightarrow> language_well_defined L \<Sigma>"
proof
  assume well_def: "language_well_defined (kleene_star_language_helper L n) \<Sigma>"
  show "language_well_defined L \<Sigma>"
  proof (cases "L = {}")
    case True thus ?thesis using well_def[unfolded language_well_defined_def, THEN conjunct1] unfolding language_well_defined_def by simp
  next
    case False
    {
      fix k
      have "kleene_star_language_helper L k \<noteq> {}"
      proof (induction k)
        case 0 show ?case by simp
      next
        case (Suc k)
        have "kleene_star_language_helper L (Suc k) = concatenation_language (kleene_star_language_helper L k) L" by simp
        thus ?case using False Suc unfolding concatenation_language_def by auto
      qed
    }
    hence nonempty: "\<forall> k . kleene_star_language_helper L k \<noteq> {}" by blast
    obtain k where n: "n = Suc k" using assms by (cases n) auto
    have "language_well_defined L \<Sigma> \<and> language_well_defined (kleene_star_language_helper L k) \<Sigma>" using concatenation_language_well_defined_iff[OF nonempty[rule_format, of k] False, of \<Sigma> \<Sigma>] well_def[unfolded n] by simp
    thus ?thesis by blast
  qed
next
  assume assm: "language_well_defined L \<Sigma>"
  show "language_well_defined (kleene_star_language_helper L n) \<Sigma>" using kleene_star_language_helper_well_defined[OF assm] .
qed

lemma kleene_star_language_helper_one: "kleene_star_language_helper L (Suc 0) = L"
  using kleene_star_language_helper.simps(2)[of L 0, unfolded kleene_star_language_helper.simps(1)[of L]] unfolding concatenation_language_def by simp

lemma kleene_star_language_helper_commute: "kleene_star_language_helper L (Suc n) = concatenation_language L (kleene_star_language_helper L n)"
proof (induction n)
  case 0 show ?case using kleene_star_language_helper_one[of L] unfolding concatenation_language_def by auto
next
  case (Suc n)
  hence "kleene_star_language_helper L (Suc (Suc n)) = concatenation_language (concatenation_language L (kleene_star_language_helper L n)) L" by auto
  hence "kleene_star_language_helper L (Suc (Suc n)) = concatenation_language L (concatenation_language (kleene_star_language_helper L n) L)" using concatenation_language_associative[of L "kleene_star_language_helper L n" L] by auto
  thus ?case by auto
qed

lemma kleene_star_language_helper_additive: "concatenation_language (kleene_star_language_helper L i) (kleene_star_language_helper L j) = kleene_star_language_helper L (i + j)"
proof (induction i arbitrary: j)
  case 0 show ?case unfolding concatenation_language_def by auto
next
  case (Suc i)
  have "concatenation_language (kleene_star_language_helper L (Suc i)) (kleene_star_language_helper L j) = concatenation_language (kleene_star_language_helper L i) (concatenation_language L (kleene_star_language_helper L j))" using concatenation_language_associative[of "kleene_star_language_helper L i" L "kleene_star_language_helper L j"] by simp
  also have "... = concatenation_language (kleene_star_language_helper L i) (kleene_star_language_helper L (Suc j))" using kleene_star_language_helper_commute[of L j] by auto
  also have "... = kleene_star_language_helper L (i + Suc j)" using Suc.IH[of "Suc j"] by blast
  finally show ?case by simp
qed

proposition decomposition_of_kleene_star_word:
  assumes "word \<in> kleene_star_language_helper L i"
  shows "\<exists> word_list . word = concat word_list \<and> set word_list \<subseteq> L"
using assms proof (induction i arbitrary: word)
  case 0
  hence "word = concat []" "set [] \<subseteq> L" by auto
  thus ?case by blast
next
  case (Suc i)
  hence "word \<in> concatenation_language (kleene_star_language_helper L i) L" by auto
  then obtain word1 word2 where word: "word = word1 @ word2" "word1 \<in> kleene_star_language_helper L i" "word2 \<in> L" unfolding concatenation_language_def by auto
  obtain word_list where "word1 = concat word_list" "set word_list \<subseteq> L" using Suc.IH[OF word(2)] by blast
  hence "word = concat (word_list @ [word2])" "set (word_list @ [word2]) \<subseteq> L" using word(1,3) by auto
  thus ?case by blast
qed

text \<open>Kleene star language\<close>
definition kleene_star_language :: "'a language \<Rightarrow> 'a language" where "kleene_star_language L = (\<Union> i . kleene_star_language_helper L i)"

proposition kleene_star_language_well_defined:
  assumes "language_well_defined L \<Sigma>"
  shows "language_well_defined (kleene_star_language L) \<Sigma>"
  using kleene_star_language_helper_well_defined[OF assms] unfolding language_well_defined_def kleene_star_language_def by blast

proposition kleene_star_language_well_defined_iff: "language_well_defined (kleene_star_language L) \<Sigma> \<longleftrightarrow> language_well_defined L \<Sigma>"
proof
  assume "language_well_defined (kleene_star_language L) \<Sigma>"
  moreover have "L \<subseteq> kleene_star_language L" using kleene_star_language_helper_one[of L] unfolding kleene_star_language_def by blast
  ultimately show "language_well_defined L \<Sigma>" unfolding language_well_defined_def by blast
next
  assume assm: "language_well_defined L \<Sigma>"
  show "language_well_defined (kleene_star_language L) \<Sigma>" using kleene_star_language_well_defined[OF assm] .
qed

proposition empty_string_in_kleene_star_language: "[] \<in> kleene_star_language L"
proof -
  have "[] \<in> kleene_star_language_helper L 0" by simp
  thus ?thesis unfolding kleene_star_language_def by fast
qed

lemma concat_words_in_kleene_star_language:
  assumes "set words \<subseteq> L"
  shows "concat words \<in> kleene_star_language L"
using assms proof (induction words)
  case Nil show ?case using empty_string_in_kleene_star_language[of L] by simp
next
  case (Cons word words)
  then obtain i where "concat words \<in> kleene_star_language_helper L i" unfolding kleene_star_language_def by auto
  moreover have "word \<in> kleene_star_language_helper L (Suc 0)" using Cons.prems kleene_star_language_helper_one[of L] by simp
  ultimately have "word @ concat words \<in> kleene_star_language_helper L (Suc 0 + i)" using kleene_star_language_helper_additive[of L "Suc 0" i] unfolding concatenation_language_def by blast
  hence "word @ concat words \<in> (\<Union> i . kleene_star_language_helper L i)" by blast
  thus ?case unfolding kleene_star_language_def by simp
qed

proposition kleene_star_language_iff: "word \<in> kleene_star_language L \<longleftrightarrow> (\<exists> words . word = concat words \<and> set words \<subseteq> L)"
proof
  assume "word \<in> kleene_star_language L"
  then obtain i where i: "word \<in> kleene_star_language_helper L i" unfolding kleene_star_language_def by blast
  show "\<exists> words . word = concat words \<and> set words \<subseteq> L" using decomposition_of_kleene_star_word[OF i] .
next
  assume "\<exists> words . word = concat words \<and> set words \<subseteq> L"
  thus "word \<in> kleene_star_language L" using concat_words_in_kleene_star_language[of _ L] by blast
qed

proposition kleene_star_language_remove_empty: "kleene_star_language (L - {[]}) = kleene_star_language L"
proof
  {
    fix word assume assm: "word \<in> kleene_star_language (L - {[]})"
    obtain words where words: "word = concat words" "set words \<subseteq> L - {[]}" using assm[unfolded kleene_star_language_iff] by blast
    hence "word \<in> kleene_star_language L" using kleene_star_language_iff[of word L] by blast
  }
  thus "kleene_star_language (L - {[]}) \<subseteq> kleene_star_language L" by blast
  {
    fix word assume assm: "word \<in> kleene_star_language L"
    obtain words where words: "word = concat words" "set words \<subseteq> L" using assm[unfolded kleene_star_language_iff] by blast
    have equi: "concat (filter (\<lambda>word . word \<noteq> []) words) = concat words" by (induction words) auto
    have sub: "set (filter (\<lambda>word . word \<noteq> []) words) \<subseteq> L - {[]}" using words(2) by auto
    have "word \<in> kleene_star_language (L - {[]})" using words(1)[folded equi] sub kleene_star_language_iff[of word "L - {[]}"] by blast
  }
  thus "kleene_star_language L \<subseteq> kleene_star_language (L - {[]})" by blast
qed

lemma kleene_star_language_append:
  assumes "word1 \<in> kleene_star_language L" "word2 \<in> kleene_star_language L"
  shows "word1 @ word2 \<in> kleene_star_language L"
proof -
  obtain words1 words2 where "word1 = concat words1" "set words1 \<subseteq> L" "word2 = concat words2" "set words2 \<subseteq> L" using assms(1) assms(2) unfolding kleene_star_language_iff by blast
  hence "word1 @ word2 = concat (words1 @ words2)" "set (words1 @ words2) \<subseteq> L" by auto
  thus ?thesis using kleene_star_language_iff[of "word1 @ word2" L] by blast
qed

theorem kleene_star_language_idempotent: "kleene_star_language (kleene_star_language L) = kleene_star_language L"
proof
  {
    fix word assume assm: "word \<in> kleene_star_language (kleene_star_language L)"
    obtain words where words: "word = concat words" "set words \<subseteq> kleene_star_language L" using assm[unfolded kleene_star_language_iff] by blast
    have "concat words \<in> kleene_star_language L" using words(2)
    proof (induction words)
      case Nil show ?case using empty_string_in_kleene_star_language[of L] by simp
    next
      case (Cons word' words)
      hence in_lang: "word' \<in> kleene_star_language L" "concat words \<in> kleene_star_language L" by simp+
      show ?case using kleene_star_language_append[OF in_lang] by simp
    qed
    hence "word \<in> kleene_star_language L" using words(1) by simp
  }
  thus "kleene_star_language (kleene_star_language L) \<subseteq> kleene_star_language L" by blast
  have "\<forall> word \<in> kleene_star_language L . word = concat [word] \<and> set [word] \<subseteq> kleene_star_language L" by simp
  thus "kleene_star_language L \<subseteq> kleene_star_language (kleene_star_language L)" using kleene_star_language_iff[of _ "kleene_star_language L"] by blast
qed

lemma kleene_star_language_nonempty_prefix:
  assumes "word \<in> kleene_star_language L" "word \<noteq> []"
  shows "\<exists> word1 word2 . word1 \<in> L \<and> word1 \<noteq> [] \<and> word = word1 @ word2 \<and> word2 \<in> kleene_star_language L"
proof -
  obtain words where words: "word = concat words" "set words \<subseteq> L" using assms(1)[unfolded kleene_star_language_iff] by blast
  {
    fix words' assume props: "set words' \<subseteq> L" "concat words' \<noteq> []"
    hence "\<exists> word1 word2 . word1 \<in> L \<and> word1 \<noteq> [] \<and> concat words' = word1 @ word2 \<and> word2 \<in> kleene_star_language L"
    proof (induction words')
      case Nil thus ?case by simp
    next
      case (Cons word' words')
      show ?case
      proof (cases "word' = []")
        case True thus ?thesis using Cons by simp
      next
        case False
        have "concat words' \<in> kleene_star_language L" using concat_words_in_kleene_star_language[of words' L] Cons.prems(1) by auto
        thus ?thesis using False Cons.prems(1) by auto
      qed
    qed
  }
  thus ?thesis using words assms(2)[unfolded words(1)] by blast
qed




text \<open>Automaton construction for the Kleene star language using epsilon transitions\<close>
definition kleene_star_automaton :: "('s, 'a) automaton \<Rightarrow> ('s + unit, 'a + unit) automaton" where
  "kleene_star_automaton \<A> = Automaton
    (image Inl (states \<A>) \<union> {Inr()})
    (image Inl (alphabet \<A>) \<union> {Inr()})
    (image (\<lambda>(s1, a, s2) . (Inl s1, Inl a, Inl s2)) (transitions \<A>) \<union> {(Inr(), Inr(), Inl (initial_state \<A>))} \<union> {(Inl s, Inr(), Inr()) | s . s \<in> accepting_states \<A>})
    (Inr())
    (image Inl (accepting_states \<A>) \<union> {Inr()})"

lemma kleene_star_automaton_alphabet: "alphabet (kleene_star_automaton \<A>) = image Inl (alphabet \<A>) \<union> {Inr()}"
  unfolding kleene_star_automaton_def by force

proposition kleene_star_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (kleene_star_automaton \<A>)"
proof -
  let ?\<A> = "kleene_star_automaton \<A>"
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding kleene_star_automaton_def automaton_well_defined_def by auto
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    hence "(s, a, s') \<in> image (\<lambda>(s1, a, s2) . (Inl s1, Inl a, Inl s2)) (transitions \<A>) \<union> {(Inr(), Inr(), Inl (initial_state \<A>))} \<union> {(Inl s, Inr(), Inr()) | s . s \<in> accepting_states \<A>}" unfolding kleene_star_automaton_def by auto
    hence "s \<in> image Inl (states \<A>) \<union> {Inr()}" "a \<in> image Inl (alphabet \<A>) \<union> {Inr()}" "s' \<in> image Inl (states \<A>) \<union> {Inr()}" using assms unfolding automaton_well_defined_def by fast+
    hence "s \<in> states ?\<A>" "a \<in> alphabet ?\<A>" "s' \<in> states ?\<A>" unfolding kleene_star_automaton_def by force+
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by force
qed

theorem kleene_star_automaton_contains_original_language:
  assumes "automaton_well_defined \<A>"
  shows "language_auto \<A> \<subseteq> epsilon_free_language (language_auto (kleene_star_automaton \<A>))"
proof
  fix word assume "word \<in> language_auto \<A>"
  then obtain run where run: "pseudo_run_well_defined run \<A> (initial_state \<A>) word" "last run \<in> accepting_states \<A>" unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  hence embedded: "pseudo_run_well_defined (map Inl run) (kleene_star_automaton \<A>) (Inl (initial_state \<A>)) (map Inl word)" unfolding pseudo_run_well_defined_def kleene_star_automaton_def by force
  have nonempty: "run \<noteq> []" using run(1) unfolding pseudo_run_well_defined_def by auto
  hence last: "last (Inr() # map Inl run) = Inl (last run)" using last_map[OF nonempty, of Inl] by simp
  have trans: "(Inr(), Inr(), Inl (initial_state \<A>)) \<in> transitions (kleene_star_automaton \<A>)" unfolding kleene_star_automaton_def by auto
  have "run_accepting (Inr() # map Inl run) (kleene_star_automaton \<A>) (Inr() # map Inl word)" using prun_well_defined_induction_cons[OF kleene_star_automaton_well_defined[OF assms] embedded trans] run(2) last unfolding run_accepting_def run_well_defined_def kleene_star_automaton_def by auto
  hence "Inr() # map Inl word \<in> language_auto (kleene_star_automaton \<A>)" unfolding language_auto_def by blast
  thus "word \<in> epsilon_free_language (language_auto (kleene_star_automaton \<A>))" using remove_epsilon.simps(3)[of "map Inl word", unfolded remove_epsilon_map_Inl] unfolding epsilon_free_language_def by force
qed

proposition kleene_star_automaton_decode_block_run:
  assumes "automaton_well_defined \<A>" "run_well_defined run (kleene_star_automaton \<A>) (Inr() # word)" "Inr() \<notin> set word"
  shows "run_well_defined (remove_epsilon run) \<A> (remove_epsilon word)"
using assms(2,3) proof (induction word arbitrary: run rule: rev_induct)
  case Nil
  hence props: "length run = Suc (Suc 0)" "run ! 0 = initial_state (kleene_star_automaton \<A>)" "\<forall> i < Suc 0 . (run ! i, [Inr()] ! i, run ! Suc i) \<in> transitions (kleene_star_automaton \<A>)" unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  have init: "run ! 0 = Inr()" using props(2) unfolding kleene_star_automaton_def by simp
  have "run ! Suc 0 = Inl (initial_state \<A>)" using props(3)[rule_format, of 0, simplified, unfolded init] unfolding kleene_star_automaton_def by auto
  hence "run = [Inr(), Inl (initial_state \<A>)]" using props(1) init by (cases run; cases "tl run") auto
  thus ?case using assms(1) unfolding run_well_defined_def pseudo_run_well_defined_def automaton_well_defined_def by auto
next
  case (snoc a word)
  have nonempty: "run \<noteq> []" using snoc.prems(1) unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  hence prem: "pseudo_run_well_defined (butlast run @ [last run]) (kleene_star_automaton \<A>) (initial_state (kleene_star_automaton \<A>)) ((Inr() # word) @ [a])" using snoc.prems(1) unfolding run_well_defined_def by simp
  have split: "run_well_defined (butlast run) (kleene_star_automaton \<A>) (Inr() # word)" "(last (butlast run), a, last run) \<in> transitions (kleene_star_automaton \<A>)" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by auto
  have nonempty': "butlast run \<noteq> []" using split(1) unfolding run_well_defined_def pseudo_run_well_defined_def by force
  have no_eps: "Inr() \<notin> set word" "a \<noteq> Inr()" using snoc.prems(2) by auto
  obtain b where a: "a = Inl b" using no_eps(2) by (cases a) auto
  hence "(last (butlast run), Inl b, last run) \<in> image (\<lambda>(s1, a, s2). (Inl s1, Inl a, Inl s2)) (transitions \<A>)" using split(2) unfolding kleene_star_automaton_def by force
  then obtain s1 s2 where states: "last (butlast run) = Inl s1" "last run = Inl s2" "(s1, b, s2) \<in> transitions \<A>" by fast
  have run_eq: "remove_epsilon run = remove_epsilon (butlast run) @ [s2]" using remove_epsilon_append[of "butlast run" "[Inl s2]", folded states(2), unfolded append_butlast_last_id[OF nonempty]] states(2) by auto
  have word_eq: "remove_epsilon (word @ [a]) = remove_epsilon word @ [b]" using a remove_epsilon_append[of word "[a]"] by simp
  show ?case using prun_well_defined_induction_snoc[OF snoc.IH[OF split(1) no_eps(1), unfolded run_well_defined_def] states(3)[folded last_remove_epsilon[OF states(1) nonempty']]] unfolding run_eq word_eq run_well_defined_def .
qed

theorem kleene_star_automaton_language_without_epsilon:
  assumes "automaton_well_defined \<A>" "Inr() # word \<in> language_auto (kleene_star_automaton \<A>)" "Inr() \<notin> set word"
  shows "remove_epsilon word \<in> language_auto \<A>"
proof -
  obtain run where run: "run_well_defined run (kleene_star_automaton \<A>) (Inr() # word)" "last run \<in> accepting_states (kleene_star_automaton \<A>)" using assms(2) unfolding language_auto_def run_accepting_def by blast
  have props: "length run = Suc (Suc (length word))" "run ! 0 = initial_state (kleene_star_automaton \<A>)" "\<forall> i < Suc (length word) . (run ! i, (Inr() # word) ! i, run ! Suc i) \<in> transitions (kleene_star_automaton \<A>)" using run(1) unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  have nonempty: "run \<noteq> []" using props(1) by auto
  have last_idx: "last run = run ! Suc (length word)" using last_conv_nth[OF nonempty] props(1) by force
  have init: "run ! 0 = Inr()" using props(2) unfolding kleene_star_automaton_def by simp
  have "\<exists> s . last run = Inl s"
  proof (cases word rule: rev_cases)
    case Nil
    have "run ! Suc 0 = Inl (initial_state \<A>)" using props(3)[rule_format, of 0, simplified] unfolding init kleene_star_automaton_def by auto
    thus ?thesis unfolding last_idx Nil by simp
  next
    case (snoc words a)
    hence "a \<noteq> Inr()" using assms(3) by auto
    hence "\<exists> b . (Inr() # word) ! length word = Inl b" using snoc by (cases a) auto
    thus ?thesis using props(3)[rule_format, of "length word", simplified] unfolding last_idx kleene_star_automaton_def by force
  qed
  then obtain s where s: "last run = Inl s" by blast
  hence "s \<in> accepting_states \<A>" using run(2) unfolding kleene_star_automaton_def by force
  hence "last (remove_epsilon run) \<in> accepting_states \<A>" using last_remove_epsilon[OF s nonempty] by simp
  thus ?thesis using kleene_star_automaton_decode_block_run[OF assms(1) run(1) assms(3)] unfolding language_auto_def run_accepting_def by blast
qed

lemma kleene_star_automaton_language_closed_under_concatenation:
  assumes "word1 \<in> epsilon_free_language (language_auto (kleene_star_automaton \<A>))" "word2 \<in> epsilon_free_language (language_auto (kleene_star_automaton \<A>))"
  shows "word1 @ word2 \<in> epsilon_free_language (language_auto (kleene_star_automaton \<A>))"
proof -
  let ?\<A> = "kleene_star_automaton \<A>"
  obtain word1' word2' where words: "word1' \<in> language_auto ?\<A>" "remove_epsilon word1' = word1" "word2' \<in> language_auto ?\<A>" "remove_epsilon word2' = word2" using assms unfolding epsilon_free_language_def by blast
  obtain run1 run2 where pruns: "pseudo_run_well_defined run1 ?\<A> (initial_state ?\<A>) word1'" "last run1 \<in> accepting_states ?\<A>" "pseudo_run_well_defined run2 ?\<A> (initial_state ?\<A>) word2'" "last run2 \<in> accepting_states ?\<A>" using words(1,3) unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  have run2: "run2 = Inr() # tl run2" using pruns(3) unfolding pseudo_run_well_defined_def kleene_star_automaton_def by (cases run2) auto
  have choices: "word1' @ word2' \<in> language_auto ?\<A> \<or> word1' @ [Inr()] @ word2' \<in> language_auto ?\<A>"
  proof (cases "last run1 = Inr()")
    case True
    hence prun2: "pseudo_run_well_defined run2 ?\<A> (last run1) word2'" using pruns(3) unfolding kleene_star_automaton_def by auto
    show ?thesis using pseudo_run_well_defined_append_tl[OF pruns(1) prun2] pruns(4) unfolding language_auto_def run_accepting_def run_well_defined_def by auto
  next
    case False
    hence trans: "(last run1, Inr(), Inr()) \<in> transitions ?\<A>" using pruns(2) unfolding kleene_star_automaton_def by auto
    have prem: "pseudo_run_well_defined run2 ?\<A> (last (run1 @ [Inr()])) word2'" using pruns(3) unfolding kleene_star_automaton_def by simp
    have "pseudo_run_well_defined ((run1 @ [Inr()]) @ tl run2) ?\<A> (initial_state ?\<A>) ((word1' @ [Inr()]) @ word2')" "last run2 = last ((run1 @ [Inr()]) @ tl run2)" using pseudo_run_well_defined_append_tl[OF prun_well_defined_induction_snoc[OF pruns(1) trans] prem] by blast+
    hence "pseudo_run_well_defined (run1 @ run2) ?\<A> (initial_state ?\<A>) (word1' @ [Inr()] @ word2')" "last run2 = last (run1 @ run2)" using run2 by simp+
    thus ?thesis using pruns(4) unfolding language_auto_def run_accepting_def run_well_defined_def by auto
  qed
  have "remove_epsilon (word1' @ word2') = word1 @ word2" "remove_epsilon (word1' @ [Inr()] @ word2') = word1 @ word2" using remove_epsilon_append[of word1' word2', unfolded words(2,4)] remove_epsilon_append[of word1' "[Inr()] @ word2'", unfolded words(2) remove_epsilon_append[of "[Inr()]" word2', unfolded words(4)]] by auto
  thus ?thesis using choices unfolding epsilon_free_language_def by force
qed

theorem kleene_star_automaton_language_left:
  assumes "automaton_well_defined \<A>"
  shows "kleene_star_language (language_auto \<A>) \<subseteq> epsilon_free_language (language_auto (kleene_star_automaton \<A>))"
proof -
  {
    fix i
    have "kleene_star_language_helper (language_auto \<A>) i \<subseteq> epsilon_free_language (language_auto (kleene_star_automaton \<A>))"
    proof (induction i)
      case 0
      have "pseudo_run_well_defined [initial_state (kleene_star_automaton \<A>)] (kleene_star_automaton \<A>) (initial_state (kleene_star_automaton \<A>)) []" "initial_state (kleene_star_automaton \<A>) \<in> accepting_states (kleene_star_automaton \<A>)" unfolding kleene_star_automaton_def pseudo_run_well_defined_def by auto
      hence "[] \<in> language_auto (kleene_star_automaton \<A>)" unfolding language_auto_def run_accepting_def run_well_defined_def by auto
      thus ?case unfolding epsilon_free_language_def by force
    next
      case (Suc i)
      {
        fix word assume "word \<in> kleene_star_language_helper (language_auto \<A>) (Suc i)"
        hence "word \<in> concatenation_language (kleene_star_language_helper (language_auto \<A>) i) (language_auto \<A>)" by simp
        then obtain word1 word2 where words: "word1 \<in> kleene_star_language_helper (language_auto \<A>) i" "word2 \<in> language_auto \<A>" "word = word1 @ word2" unfolding concatenation_language_def by blast
        have word1: "word1 \<in> epsilon_free_language (language_auto (kleene_star_automaton \<A>))" using Suc.IH words(1) by blast
        have word2: "word2 \<in> epsilon_free_language (language_auto (kleene_star_automaton \<A>))" using kleene_star_automaton_contains_original_language[OF assms] words(2) by blast
        have "word \<in> epsilon_free_language (language_auto (kleene_star_automaton \<A>))" using kleene_star_automaton_language_closed_under_concatenation[OF word1 word2, folded words(3)] .
      }
      thus ?case by blast
    qed
  }
  thus ?thesis unfolding kleene_star_language_def by blast
qed

lemma kleene_star_automaton_prefix_before_epsilon:
  assumes "automaton_well_defined \<A>" "run_well_defined run (kleene_star_automaton \<A>) word" "k < length word" "word ! k = Inr()" "0 < k" "Inr() \<notin> set (take (k - Suc 0) (tl word))"
  shows "run_accepting (take (Suc k) run) (kleene_star_automaton \<A>) (take k word) \<and> run ! Suc k = initial_state (kleene_star_automaton \<A>)"
proof -
  let ?\<A> = "kleene_star_automaton \<A>"
  have props: "length run = Suc (length word)" "run ! 0 = initial_state ?\<A>" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions ?\<A>" using assms(2) unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  obtain j where k: "k = Suc j" using assms(5) by (cases k) auto
  hence prev: "(run ! j, word ! j, run ! k) \<in> transitions ?\<A>" using props(3)[rule_format, of j] assms(3) by auto
  have not_inr: "run ! k \<noteq> Inr()"
  proof
    assume "run ! k = Inr()"
    then obtain s where states: "run ! j = Inl s" "word ! j = Inr()" "Inr() = initial_state (kleene_star_automaton \<A>)" using prev unfolding kleene_star_automaton_def by auto
    have "j \<noteq> 0" using states(1,3) props(2) by (cases j) auto
    then obtain i where j: "j = Suc i" by (cases j) auto
    have less: "i < length (tl word)" "i < length (take j (tl word))" using assms(3) unfolding k j by simp+
    have equi: "(take j (tl word)) ! i = Inr()" using states(2) less(2) nth_tl[OF less(1)] unfolding j by force
    show False using assms(6) nth_mem[OF less(2), unfolded equi] unfolding k by force
  qed
  have accepting: "run ! k \<in> accepting_states ?\<A>" "run ! Suc k = initial_state ?\<A>" using props(3)[rule_format, OF assms(3), unfolded assms(4)] not_inr unfolding kleene_star_automaton_def by auto
  have len: "length (take (Suc k) run) = Suc k" using props(1) assms(3) by simp
  hence nonempty: "take (Suc k) run \<noteq> []" by auto
  have last: "last (take (Suc k) run) = run ! k" using last_conv_nth[OF nonempty, unfolded len] by force
  thus ?thesis using accepting(2) run_well_defined_take[OF assms(2), of k] accepting(1)[folded last] unfolding run_accepting_def by blast
qed

theorem kleene_star_automaton_language_right:
  assumes "automaton_well_defined \<A>"
  shows "epsilon_free_language (language_auto (kleene_star_automaton \<A>)) \<subseteq> kleene_star_language (language_auto \<A>)"
proof
  let ?\<A> = "kleene_star_automaton \<A>"
  fix word assume "word \<in> epsilon_free_language (language_auto ?\<A>)"
  then obtain eps_word where eps_word: "eps_word \<in> language_auto ?\<A>" "remove_epsilon eps_word = word" unfolding epsilon_free_language_def by blast
  have "\<exists> word_list . remove_epsilon eps_word = concat word_list \<and> set word_list \<subseteq> language_auto \<A>"
  using eps_word(1) proof (induction "length eps_word" arbitrary: eps_word rule: less_induct)
    case less
    obtain run where run: "run_well_defined run ?\<A> eps_word" "last run \<in> accepting_states ?\<A>" using less.prems unfolding language_auto_def run_accepting_def by blast
    show ?case
    proof (cases eps_word)
      case Nil
      have "remove_epsilon [] = concat []" by simp
      moreover have "set [] \<subseteq> language_auto \<A>" by simp
      ultimately show ?thesis unfolding Nil by fast
    next
      case (Cons a word')
      hence "(run ! 0, eps_word ! 0, run ! Suc 0) \<in> transitions ?\<A>" "run ! 0 = initial_state ?\<A>" using run(1) unfolding run_well_defined_def pseudo_run_well_defined_def by force+
      hence "eps_word ! 0 = Inr()" unfolding kleene_star_automaton_def by auto
      hence word: "eps_word = Inr() # word'" using Cons by simp
      show ?thesis
      proof (cases "Inr() \<in> set word'")
        case True
        obtain block rest where split: "word' = block @ Inr() # rest" "Inr() \<notin> set block" using split_list_first[OF True] by blast
        let ?k = "Suc (length block)"
        have word_split: "eps_word = Inr() # block @ [Inr()] @ rest" using word unfolding split(1) by simp
        have k: "?k < length eps_word" "eps_word ! ?k = Inr()" "0 < ?k" "Inr() \<notin> set (take (?k - Suc 0) (tl eps_word))" using word_split split(2) by auto
        have props: "take ?k eps_word = Inr() # block" "length rest < length eps_word" using word_split by simp+
        have in_lang: "Inr() # block \<in> language_auto ?\<A>" using kleene_star_automaton_prefix_before_epsilon[OF assms run(1) k] unfolding props(1) language_auto_def by blast
        have bound: "Suc ?k \<le> length eps_word" using k(1) by simp
        have "drop (Suc ?k) run \<noteq> []" using run(1) k(1) unfolding run_well_defined_def pseudo_run_well_defined_def by auto
        hence "run_accepting (drop (Suc ?k) run) ?\<A> (drop (Suc ?k) eps_word)" using pseudo_run_well_defined_drop[OF kleene_star_automaton_well_defined[OF assms] run(1)[unfolded run_well_defined_def] bound, unfolded kleene_star_automaton_prefix_before_epsilon[OF assms run(1) k, THEN conjunct2]] run(2) unfolding run_accepting_def run_well_defined_def by force
        hence rest_lang: "rest \<in> language_auto ?\<A>" using word_split unfolding language_auto_def by auto
        obtain word_list where word_list: "remove_epsilon rest = concat word_list" "set word_list \<subseteq> language_auto \<A>" using less.hyps[OF props(2) rest_lang] by blast
        have "remove_epsilon eps_word = concat (remove_epsilon block # word_list)" using remove_epsilon.simps(3)[of "block @ [Inr()] @ rest", folded word_split, unfolded remove_epsilon_append[of block "[Inr()] @ rest", unfolded remove_epsilon_append[of "[Inr()]" rest, unfolded word_list(1)]]] by auto
        moreover have "set (remove_epsilon block # word_list) \<subseteq> language_auto \<A>" using kleene_star_automaton_language_without_epsilon[OF assms in_lang split(2)] word_list(2) by auto
        ultimately show ?thesis by blast
      next       
        case False
        have "set [remove_epsilon word'] \<subseteq> language_auto \<A>" "remove_epsilon eps_word = concat [remove_epsilon word']" using kleene_star_automaton_language_without_epsilon[OF assms less.prems[unfolded word] False] unfolding word by auto
        thus ?thesis by blast
      qed
    qed
  qed
  thus "word \<in> kleene_star_language (language_auto \<A>)" using eps_word(2) unfolding kleene_star_language_iff by blast
qed

text \<open>Language equivalence of the Kleene star automaton\<close>
theorem kleene_star_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "epsilon_free_language (language_auto (kleene_star_automaton \<A>)) = kleene_star_language (language_auto \<A>)"
  using kleene_star_automaton_language_left[OF assms] kleene_star_automaton_language_right[OF assms] by blast

text \<open>Correctness of the Kleene star automaton construction\<close>
theorem kleene_star_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (kleene_star_automaton \<A>) \<and> alphabet (kleene_star_automaton \<A>) = image Inl (alphabet \<A>) \<union> {Inr()} \<and> epsilon_free_language (language_auto (kleene_star_automaton \<A>)) = kleene_star_language (language_auto \<A>)"
  using kleene_star_automaton_well_defined[OF assms] kleene_star_automaton_alphabet[of \<A>] kleene_star_automaton_language_correctness[OF assms] by blast

theorem existence_kleene_star_automaton_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = kleene_star_language (language_auto \<A>)"
proof -
  obtain \<A>' :: "('t + unit, 'a) automaton" where A: "automaton_well_defined \<A>'" "alphabet \<A>' = {a . Inl a \<in> image Inl (alphabet \<A>) \<union> {Inr()}}" "language_auto \<A>' = kleene_star_language (language_auto \<A>)" using kleene_star_automaton_correctness[OF assms(1)] epsilon_automaton_to_automaton_correctness[of "kleene_star_automaton \<A>"] unfolding epsilon_free_alphabet_def by auto
  have alph: "alphabet \<A>' = alphabet \<A>" using A(2) by blast
  show ?thesis using existence_soft_iso_automaton_language[OF A(1) assms(2), unfolded alph A(3)] .
qed

end