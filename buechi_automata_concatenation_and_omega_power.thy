theory buechi_automata_concatenation_and_omega_power

imports buechi_automata_general_language_constructions

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Concatenation of a language and an omega-language\<close>

definition concatenation_omega_language :: "'a language \<Rightarrow> 'a omega_language \<Rightarrow> 'a omega_language" where "concatenation_omega_language L1 L2 = {concat_list_omega word omega_word | word omega_word . word \<in> L1 \<and> omega_word \<in> L2}"

lemma concat_list_omega_well_defined:
  assumes "word_well_defined word \<Sigma>1" "omega_word_well_defined omega_word \<Sigma>2"
  shows "omega_word_well_defined (concat_list_omega word omega_word) (\<Sigma>1 \<union> \<Sigma>2)"
  using assms unfolding word_well_defined_def omega_word_well_defined_def concat_list_omega_def by auto

proposition concatenation_omega_language_well_defined:
  assumes "language_well_defined L1 \<Sigma>1" "omega_language_well_defined L2 \<Sigma>2"
  shows "omega_language_well_defined (concatenation_omega_language L1 L2) (\<Sigma>1 \<union> \<Sigma>2)"
  using assms concat_list_omega_well_defined[of _ \<Sigma>1 _ \<Sigma>2] unfolding language_well_defined_def omega_language_well_defined_def concatenation_omega_language_def by blast

proposition concatenation_omega_language_well_defined_iff:
  assumes "L1 \<noteq> {}" "L2 \<noteq> {}"
  shows "omega_language_well_defined (concatenation_omega_language L1 L2) (\<Sigma>1 \<union> \<Sigma>2) \<longleftrightarrow> language_well_defined L1 (\<Sigma>1 \<union> \<Sigma>2) \<and> omega_language_well_defined L2 (\<Sigma>1 \<union> \<Sigma>2)"
proof
  assume well_def: "omega_language_well_defined (concatenation_omega_language L1 L2) (\<Sigma>1 \<union> \<Sigma>2)"
  obtain word1 omega_word2 where words: "word1 \<in> L1" "omega_word2 \<in> L2" using assms by blast
  {
    fix word assume "word \<in> L1"
    hence "concat_list_omega word omega_word2 \<in> concatenation_omega_language L1 L2" using words(2) unfolding concatenation_omega_language_def by blast
    hence "omega_word_well_defined (concat_list_omega word omega_word2) (\<Sigma>1 \<union> \<Sigma>2)" using well_def unfolding omega_language_well_defined_def by blast
    hence "\<forall> i < length word . word ! i \<in> \<Sigma>1 \<union> \<Sigma>2" unfolding omega_word_well_defined_def concat_list_omega_def by meson
    hence "word_well_defined word (\<Sigma>1 \<union> \<Sigma>2)" using in_set_conv_nth[of _ word] unfolding word_well_defined_def by auto
  }
  moreover {
    fix omega_word assume "omega_word \<in> L2"
    hence "concat_list_omega word1 omega_word \<in> concatenation_omega_language L1 L2" using words(1) unfolding concatenation_omega_language_def by blast
    hence "omega_word_well_defined (concat_list_omega word1 omega_word) (\<Sigma>1 \<union> \<Sigma>2)" using well_def unfolding omega_language_well_defined_def by blast
    hence "\<forall> n . concat_list_omega word1 omega_word (length word1 + n) \<in> \<Sigma>1 \<union> \<Sigma>2" unfolding omega_word_well_defined_def by auto
    hence "omega_word_well_defined omega_word (\<Sigma>1 \<union> \<Sigma>2)" unfolding concat_list_omega_def omega_word_well_defined_def by simp
  }
  ultimately show "language_well_defined L1 (\<Sigma>1 \<union> \<Sigma>2) \<and> omega_language_well_defined L2 (\<Sigma>1 \<union> \<Sigma>2)" using well_def[unfolded omega_language_well_defined_def, THEN conjunct1] unfolding language_well_defined_def omega_language_well_defined_def by blast
next
  assume "language_well_defined L1 (\<Sigma>1 \<union> \<Sigma>2) \<and> omega_language_well_defined L2 (\<Sigma>1 \<union> \<Sigma>2)"
  thus "omega_language_well_defined (concatenation_omega_language L1 L2) (\<Sigma>1 \<union> \<Sigma>2)" using concatenation_omega_language_well_defined[of L1 "\<Sigma>1 \<union> \<Sigma>2" L2 "\<Sigma>1 \<union> \<Sigma>2"] by simp
qed

text \<open>Concatenation of Büchi automata using multiple initial states\<close>
definition concatenation_omega_automaton :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) automaton \<Rightarrow> ('s \<times> nat, 'a) multi_initial_automaton" where
  "concatenation_omega_automaton \<A>1 \<A>2 = Multi_Initial_Automaton
    ({(s, 1) | s . s \<in> states \<A>1} \<union> {(s, 2) | s . s \<in> states \<A>2})
    (alphabet \<A>1 \<union> alphabet \<A>2)
    ({((s1, 1), a, (s2, 1)) | s1 a s2 . (s1, a, s2) \<in> transitions \<A>1} \<union> {((s1, 2), a, (s2, 2)) | s1 a s2 . (s1, a, s2) \<in> transitions \<A>2} \<union> {((s1, 1), a, (initial_state \<A>2, 2)) | s1 a s2 . (s1, a, s2) \<in> transitions \<A>1 \<and> s2 \<in> accepting_states \<A>1})
    (if initial_state \<A>1 \<in> accepting_states \<A>1 then {(initial_state \<A>1, 1), (initial_state \<A>2, 2)} else {(initial_state \<A>1, 1)})
    {(s, 2) | s . s \<in> accepting_states \<A>2}"

lemma concatenation_omega_automaton_alphabet: "alphabet_multi (concatenation_omega_automaton \<A>1 \<A>2) = alphabet \<A>1 \<union> alphabet \<A>2"
  unfolding concatenation_omega_automaton_def by simp

proposition concatenation_omega_automaton_well_defined:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined_multi (concatenation_omega_automaton \<A>1 \<A>2)"
proof -
  let ?\<A> = "concatenation_omega_automaton \<A>1 \<A>2"
  have "finite (states_multi ?\<A>)" "finite (alphabet_multi ?\<A>)" "initial_states_multi ?\<A> \<subseteq> states_multi ?\<A>" "accepting_states_multi ?\<A> \<subseteq> states_multi ?\<A>" using assms unfolding concatenation_omega_automaton_def automaton_well_defined_def by auto
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions_multi ?\<A>"
    hence "(\<exists> s1 s2 . s = (s1, 1) \<and> s' = (s2, 1) \<and> (s1, a, s2) \<in> transitions \<A>1) \<or> (\<exists> s1 s2 . s = (s1, 2) \<and> s' = (s2, 2) \<and> (s1, a, s2) \<in> transitions \<A>2) \<or> (\<exists> s1 s2 . s = (s1, 1) \<and> s' = (initial_state \<A>2, 2) \<and> (s1, a, s2) \<in> transitions \<A>1 \<and> s2 \<in> accepting_states \<A>1)" unfolding concatenation_omega_automaton_def by auto
    then consider "\<exists> s1 s2 . s = (s1, 1) \<and> s' = (s2, 1) \<and> (s1, a, s2) \<in> transitions \<A>1" | "\<exists> s1 s2 . s = (s1, 2) \<and> s' = (s2, 2) \<and> (s1, a, s2) \<in> transitions \<A>2" | "\<exists> s1 s2 . s = (s1, 1) \<and> s' = (initial_state \<A>2, 2) \<and> (s1, a, s2) \<in> transitions \<A>1 \<and> s2 \<in> accepting_states \<A>1" by blast
    hence "s \<in> states_multi ?\<A> \<and> a \<in> alphabet_multi ?\<A> \<and> s' \<in> states_multi ?\<A>"
    proof cases
      case 1
      then obtain s1 s2 where t: "s = (s1, 1)" "s' = (s2, 1)" "(s1, a, s2) \<in> transitions \<A>1" by blast
      show ?thesis using transition_components_well_defined[OF assms(1) t(3)] t(1,2) unfolding concatenation_omega_automaton_def by auto
    next
      case 2
      then obtain s1 s2 where t: "s = (s1, 2)" "s' = (s2, 2)" "(s1, a, s2) \<in> transitions \<A>2" by blast
      show ?thesis using transition_components_well_defined[OF assms(2) t(3)] t(1,2) unfolding concatenation_omega_automaton_def by auto
    next
      case 3
      then obtain s1 s2 where t: "s = (s1, 1)" "s' = (initial_state \<A>2, 2)"  "(s1, a, s2) \<in> transitions \<A>1" by blast
      show ?thesis using transition_components_well_defined[OF assms(1) t(3)] assms(2) t(1,2) unfolding concatenation_omega_automaton_def automaton_well_defined_def by auto
    qed
  }
  ultimately show ?thesis unfolding automaton_well_defined_multi_def by blast
qed

lemma concatenation_omega_automaton_omega_language_left:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2) \<subseteq> omega_language_auto_multi (concatenation_omega_automaton \<A>1 \<A>2)"
proof
  let ?\<A> = "concatenation_omega_automaton \<A>1 \<A>2"
  fix omega_word assume "omega_word \<in> concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2)"
  then obtain word omega_word' where word: "omega_word = concat_list_omega word omega_word'" "word \<in> language_auto \<A>1" "omega_word' \<in> omega_language_auto \<A>2" unfolding concatenation_omega_language_def by blast
  obtain run where run: "length run = Suc (length word)" "run ! 0 = initial_state \<A>1" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions \<A>1" "last run \<in> accepting_states \<A>1" using word(2) unfolding language_auto_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def by blast
  obtain omega_run where omega_run: "omega_run 0 = initial_state \<A>2" "\<forall> n . (omega_run n, omega_word' n, omega_run (Suc n)) \<in> transitions \<A>2" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>2" using word(3) unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
  let ?omega_run' = "concat_list_omega (map (\<lambda>s . (s, 1 :: nat)) (butlast run)) (\<lambda>n . (omega_run n, 2))"
  have length: "length (butlast run) = length word" using run(1) by simp
  have init: "?omega_run' 0 \<in> initial_states_multi ?\<A>"
  proof (cases "word = []")
    case True
    hence "run = [initial_state \<A>1]" using run(1,2) by (cases run) auto
    thus ?thesis using run(4) omega_run(1) unfolding concatenation_omega_automaton_def concat_list_omega_def by auto
  next
    case False
    hence nonempty: "0 < length (butlast run)" using length by simp
    hence "?omega_run' 0 = (initial_state \<A>1, 1)" using run(2) nth_butlast[OF nonempty] unfolding concat_list_omega_def by simp
    thus ?thesis unfolding concatenation_omega_automaton_def by force
  qed
  hence state: "?omega_run' 0 \<in> states_multi ?\<A>" using concatenation_omega_automaton_well_defined[OF assms] unfolding automaton_well_defined_multi_def by blast
  {
    fix i
    consider "Suc i < length word" | "Suc i = length word" | "Suc i > length word" by linarith
    hence trans: "(?omega_run' i, omega_word i, ?omega_run' (Suc i)) \<in> transitions_multi ?\<A>"
    proof cases
      case 1
      hence index: "i < length word" "i < length (butlast run)" "Suc i < length (butlast run)" using length by force+
      have "butlast run ! i = run ! i" "butlast run ! (Suc i) = run ! (Suc i)" using nth_butlast[OF index(2)] nth_butlast[OF index(3)] by auto
      hence "?omega_run' i = (run ! i, 1)" "?omega_run' (Suc i) = (run ! (Suc i), 1)" "omega_word i = word ! i" using index word(1) unfolding concat_list_omega_def by force+
      thus ?thesis using run(3)[rule_format, OF index(1)] unfolding concatenation_omega_automaton_def by auto
    next
      case 2
      hence index: "i < length word" "i < length (butlast run)" "Suc i = length (butlast run)" using length by auto
      hence equi: "?omega_run' i = (run ! i, 1)" "?omega_run' (Suc i) = (initial_state \<A>2, 2)" "omega_word i = word ! i" using nth_butlast[OF index(2)] word(1) omega_run(1) unfolding concat_list_omega_def by force+
      have nonempty: "run \<noteq> []" using run(1) by auto
      have "run ! (Suc i) \<in> accepting_states \<A>1" using run(4)[unfolded last_conv_nth[OF nonempty, unfolded run(1)[folded 2]]] by simp
      thus ?thesis using run(3)[rule_format, OF index(1)] equi unfolding concatenation_omega_automaton_def by auto
    next
      case 3
      hence index: "length word \<le> i" by linarith
      have "length (map (\<lambda>s . (s, 1)) (butlast run)) = length word" using length by simp
      hence "?omega_run' i = (omega_run (i - length word), 2)" "?omega_run' (Suc i) = (omega_run (Suc (i - length word)), 2)" "omega_word i = omega_word' (i - length word)" using index word(1) Suc_diff_le[OF index] unfolding concat_list_omega_def by force+
      thus ?thesis using omega_run(2)[rule_format, of "i - length word"] unfolding concatenation_omega_automaton_def by force
    qed
    obtain N where N: "N > i" "omega_run N \<in> accepting_states \<A>2" using omega_run(3) by blast
    have "?omega_run' (length word + N) = (omega_run N, 2)" using length unfolding concat_list_omega_def by simp
    hence "?omega_run' (length word + N) \<in> accepting_states_multi ?\<A>" using N(2) unfolding concatenation_omega_automaton_def by simp
    moreover have "length word + N > i" using N(1) by simp
    ultimately have "(?omega_run' i, omega_word i, ?omega_run' (Suc i)) \<in> transitions_multi ?\<A>" "\<exists> N > i . ?omega_run' N \<in> accepting_states_multi ?\<A>" using trans by blast+
  }
  thus "omega_word \<in> omega_language_auto_multi (concatenation_omega_automaton \<A>1 \<A>2)" using init state unfolding omega_language_auto_multi_def omega_run_accepting_multi_def omega_run_well_defined_multi_def omega_pseudo_run_well_defined_multi_def by blast
qed

lemma concatenation_omega_automaton_phase2_persistent:
  assumes "omega_run_well_defined_multi omega_run (concatenation_omega_automaton \<A>1 \<A>2) omega_word"  "omega_run n = (s, 2)"
  shows "\<forall> N \<ge> n . \<exists> t . omega_run N = (t, 2)"
proof -
  have "\<forall> i . (omega_run i, omega_word i, omega_run (Suc i)) \<in> transitions_multi (concatenation_omega_automaton \<A>1 \<A>2)" using assms(1) unfolding omega_run_well_defined_multi_def omega_pseudo_run_well_defined_multi_def by auto
  hence "\<forall> i t . omega_run i = (t, 2) \<longrightarrow> (\<exists> t' . omega_run (Suc i) = (t', 2))" unfolding concatenation_omega_automaton_def by force
  hence "\<exists> t . omega_run (n + k) = (t, 2)" for k using assms(2) by (induction k) auto
  thus ?thesis using le_iff_add[of n] by force
qed

lemma concatenation_omega_automaton_omega_language_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "omega_language_auto_multi (concatenation_omega_automaton \<A>1 \<A>2) \<subseteq> concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2)"
proof
  let ?\<A> = "concatenation_omega_automaton \<A>1 \<A>2"
  fix omega_word assume "omega_word \<in> omega_language_auto_multi ?\<A>"
  then obtain omega_run where omega_run: "omega_run_well_defined_multi omega_run ?\<A> omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states_multi ?\<A>" unfolding omega_language_auto_multi_def omega_run_accepting_multi_def by blast
  have props: "omega_run 0 \<in> initial_states_multi ?\<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions_multi ?\<A>" using omega_run(1) unfolding omega_run_well_defined_multi_def omega_pseudo_run_well_defined_multi_def by auto
  have existence: "\<exists> n s . omega_run n = (s, 2)" using omega_run(2) unfolding concatenation_omega_automaton_def by fastforce
  let ?i = "LEAST n . \<exists> s . omega_run n = (s, 2)"
  obtain s2 where s2: "omega_run ?i = (s2, 2)" using LeastI_ex[OF existence] by blast
  have "\<forall> n < ?i . \<exists> s . omega_run n = (s, 1) \<or> omega_run n = (s, 2)" using well_def_implies_omega_prun_states_multi[OF concatenation_omega_automaton_well_defined[OF assms] omega_run(1)[unfolded omega_run_well_defined_multi_def, THEN conjunct1]] unfolding concatenation_omega_automaton_def by auto  
  hence phase1: "\<forall> n < ?i . \<exists> s . omega_run n = (s, 1)" using not_less_Least[of _ "\<lambda>n . \<exists>s. omega_run n = (s, 2)"] by blast
  have prefix_init: "pre_omega_word omega_word ?i \<in> language_auto \<A>1 \<and> s2 = initial_state \<A>2"
  proof (cases "?i = 0")
    case True
    have init: "s2 = initial_state \<A>2 \<and> initial_state \<A>1 \<in> accepting_states \<A>1" using props(1)[unfolded s2[unfolded True]] unfolding concatenation_omega_automaton_def by (cases "initial_state \<A>1 \<in> accepting_states \<A>1") auto
    have "run_accepting [initial_state \<A>1] \<A>1 []" using init[THEN conjunct2] assms(1) unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def automaton_well_defined_def by auto
    hence "[] \<in> language_auto \<A>1" unfolding language_auto_def by blast
    thus ?thesis using init[THEN conjunct1] True unfolding pre_omega_word_def by simp
  next
    case False
    then obtain j where j: "?i = Suc j" by (cases ?i) auto
    then obtain s1 where s1: "omega_run j = (s1, 1)" using phase1[rule_format, of j] by auto
    then obtain s_acc where acc: "(s1, omega_word j, s_acc) \<in> transitions \<A>1" "s_acc \<in> accepting_states \<A>1" "s2 = initial_state \<A>2" using props(2)[rule_format, of j] s2 j unfolding concatenation_omega_automaton_def by auto
    let ?run = "map (\<lambda>n . fst (omega_run n)) [0..<?i] @ [s_acc]"
    have length: "length ?run = Suc (length (pre_omega_word omega_word ?i))" unfolding pre_omega_word_length by force 
    have last: "last ?run \<in> accepting_states \<A>1" using acc(2) by simp
    have first: "omega_run 0 = (initial_state \<A>1, 1)" using props(1) phase1[rule_format, of 0] False unfolding concatenation_omega_automaton_def by (cases "initial_state \<A>1 \<in> accepting_states \<A>1") auto
    have positive: "0 < ?i" using j by simp
    have "?run ! 0 = (map (\<lambda>n . fst (omega_run n)) [0..<?i]) ! 0" using positive unfolding nth_append by force
    hence run_init: "?run ! 0 = initial_state \<A>1" using positive first by force
    hence state1: "?run ! 0 \<in> states \<A>1" using assms(1) unfolding automaton_well_defined_def by argo
    {
      fix k assume k: "k < ?i"
      have "(?run ! k, (pre_omega_word omega_word ?i) ! k, ?run ! Suc k) \<in> transitions \<A>1"
      proof (cases "Suc k < ?i")
        case True
        then obtain t1 t2 where ts: "omega_run k = (t1, 1)" "omega_run (Suc k) = (t2, 1)" using phase1[rule_format, of k] phase1[rule_format, of "Suc k"] k by blast
        hence trans: "(t1, omega_word k, t2) \<in> transitions \<A>1" using props(2)[rule_format, of k] unfolding concatenation_omega_automaton_def by auto
        have equi: "?run ! k = t1" "?run ! Suc k = t2" using k ts True unfolding nth_append by force+
        show ?thesis using trans unfolding equi pre_omega_word_nth[OF k, of omega_word] .
      next
        case False
        hence kj: "k = j" using k j by simp
        hence mapupt: "map (\<lambda>n . fst (omega_run n)) [0..<Suc j] ! k = s1" using s1 nth_map_upt[of k "Suc j" 0 "\<lambda>n . fst (omega_run n)"] by simp 
        have equi: "?run ! k = s1" "?run ! Suc k = s_acc" using s1 kj unfolding mapupt j nth_append by auto
        show ?thesis using acc(1) kj unfolding equi pre_omega_word_nth[OF k, of omega_word] by blast
      qed
    }
    hence "\<forall> k < length (pre_omega_word omega_word ?i) . (?run ! k, (pre_omega_word omega_word ?i) ! k, ?run ! Suc k) \<in> transitions \<A>1" unfolding pre_omega_word_length by blast
    hence "run_accepting ?run \<A>1 (pre_omega_word omega_word ?i)" using length run_init state1 last unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by presburger
    thus ?thesis using acc(3) unfolding language_auto_def by blast
  qed
  have state2: "s2 = initial_state \<A>2" "s2 \<in> states \<A>2" using prefix_init[THEN conjunct2] assms(2) unfolding automaton_well_defined_def by blast+
  let ?omega_run' = "\<lambda>n . fst (omega_run (?i + n))"
  have phase2: "\<forall> n . \<exists> s . omega_run (?i + n) = (s, 2)" using concatenation_omega_automaton_phase2_persistent[OF omega_run(1) s2, rule_format, of "?i + _"] by simp
  {
    fix n
    obtain t1 t2 where ts: "omega_run (?i + n) = (t1, 2)" "omega_run (?i + Suc n) = (t2, 2)" using phase2[rule_format, of n] phase2[rule_format, of "Suc n"] by blast
    hence "(t1, omega_word (?i + n), t2) \<in> transitions \<A>2" using props(2)[rule_format, of "?i + n"] unfolding concatenation_omega_automaton_def by auto
    hence trans: "(?omega_run' n, omega_word (?i + n), ?omega_run' (Suc n)) \<in> transitions \<A>2" using ts by simp
    obtain N where N: "N > ?i + n" "omega_run N \<in> accepting_states_multi ?\<A>" using omega_run(2)[rule_format, of "?i + n"] by blast
    have "fst (omega_run N) \<in> accepting_states \<A>2" using N(2) unfolding concatenation_omega_automaton_def by auto
    hence "?omega_run' (N - ?i) \<in> accepting_states \<A>2" using N(1) by simp
    moreover have "N - ?i > n" using N(1) by simp
    ultimately have "(?omega_run' n, omega_word (?i + n), ?omega_run' (Suc n)) \<in> transitions \<A>2" "\<exists> N > n . ?omega_run' N \<in> accepting_states \<A>2" using trans by blast+
  }
  hence omega_run_acc: "omega_run_accepting ?omega_run' \<A>2 (\<lambda>n . omega_word (?i + n))" using state2 s2 unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by force 
  have "omega_word = concat_list_omega (pre_omega_word omega_word ?i) (\<lambda>n . omega_word (?i + n))" using concat_list_omega_split[of omega_word ?i] add.commute[of _ ?i] by force
  thus "omega_word \<in> concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2)" using prefix_init[THEN conjunct1] omega_run_acc unfolding omega_language_auto_def concatenation_omega_language_def by blast
qed

text \<open>Omega-language equivalence of the concatenation automaton with multiple initial states\<close>
theorem concatenation_omega_automaton_omega_language_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "omega_language_auto_multi (concatenation_omega_automaton \<A>1 \<A>2) = concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2)"
  using concatenation_omega_automaton_omega_language_left[OF assms] concatenation_omega_automaton_omega_language_right[OF assms] by blast

text \<open>Correctness of the concatenation automaton for Büchi automata with multiple initial states\<close>
theorem concatenation_omega_automaton_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined_multi (concatenation_omega_automaton \<A>1 \<A>2) \<and> alphabet_multi (concatenation_omega_automaton \<A>1 \<A>2) = alphabet \<A>1 \<union> alphabet \<A>2 \<and> omega_language_auto_multi (concatenation_omega_automaton \<A>1 \<A>2) = concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2)"
  using concatenation_omega_automaton_well_defined[OF assms] concatenation_omega_automaton_alphabet[of \<A>1 \<A>2] concatenation_omega_automaton_omega_language_correctness[OF assms] by blast

theorem existence_concatenation_omega_automaton_same_type:
  assumes "automaton_well_defined (\<A>1 :: ('t, 'a) automaton)" "automaton_well_defined (\<A>2 :: ('r, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = alphabet \<A>1 \<union> alphabet \<A>2 \<and> omega_language_auto \<A> = concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2)"
proof -
  obtain \<A>1' :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1'" "alphabet \<A>1' = alphabet \<A>1" "language_auto \<A>1' = language_auto \<A>1" using existence_soft_iso_automaton_language[OF assms(1,3)] by blast
  obtain \<A>2' :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2'" "alphabet \<A>2' = alphabet \<A>2" "omega_language_auto \<A>2' = omega_language_auto \<A>2" using existence_soft_iso_automaton_omega_language[OF assms(2,3)] by blast
  have props: "automaton_well_defined (multi_initial_to_automaton (concatenation_omega_automaton \<A>1' \<A>2'))" "alphabet (multi_initial_to_automaton (concatenation_omega_automaton \<A>1' \<A>2')) = alphabet \<A>1 \<union> alphabet \<A>2" "omega_language_auto (multi_initial_to_automaton (concatenation_omega_automaton \<A>1' \<A>2')) = concatenation_omega_language (language_auto \<A>1) (omega_language_auto \<A>2)" using multi_initial_to_automaton_omega_correctness[OF concatenation_omega_automaton_well_defined[OF A1(1) A2(1)]] concatenation_omega_automaton_correctness[OF A1(1) A2(1)] A1(2,3) A2(2,3) by auto
  thus ?thesis using existence_soft_iso_automaton_omega_language[OF props(1) assms(3)] by auto
qed




definition omega_power_language_words :: "'a language \<Rightarrow> 'a omega_language" where "omega_power_language_words L = {omega_word . \<exists> words . \<forall> n . words n \<in> L \<and> words n \<noteq> [] \<and> concat (map words [0..<n]) = pre_omega_word omega_word (length (concat (map words [0..<n])))}"

definition omega_power_language :: "'a language \<Rightarrow> 'a omega_language" where "omega_power_language L = {omega_word . \<exists> cut . cut 0 = 0 \<and> (\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L)}"

theorem omega_power_language_words_iff: "omega_word \<in> omega_power_language L \<longleftrightarrow> omega_word \<in> omega_power_language_words L"
proof
  assume "omega_word \<in> omega_power_language L"
  then obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L" unfolding omega_power_language_def by blast
  define words where "words = (\<lambda>n . map omega_word [cut n..<cut (Suc n)])"
  {
    fix n
    have props: "words n \<in> L" "words n \<noteq> []" using cut(2)[rule_format, of n] unfolding words_def by auto
    have "concat (map words [0..<n]) = map omega_word [0..<cut n]"
    proof (induction n)
      case 0 show ?case using cut(1) by simp
    next
      case (Suc n)
      have split: "[0..<cut (Suc n)] = [0..<cut n] @ [cut n..<cut (Suc n)]" using upt_add_eq_append[of 0 "cut n" "cut (Suc n) - cut n"] cut(2)[rule_format, of n] by simp
      have "concat (map words [0..<Suc n]) = concat (map words [0..<n]) @ words n" by simp
      thus ?case using Suc.IH split unfolding words_def by simp
    qed
    hence "concat (map words [0..<n]) = pre_omega_word omega_word (length (concat (map words [0..<n])))" unfolding pre_omega_word_def by simp
    hence "words n \<in> L \<and> words n \<noteq> [] \<and> concat (map words [0..<n]) = pre_omega_word omega_word (length (concat (map words [0..<n])))" using props by blast
  }
  thus "omega_word \<in> omega_power_language_words L" unfolding omega_power_language_words_def by blast
next
  assume "omega_word \<in> omega_power_language_words L"
  then obtain words where words: "\<forall> n . words n \<in> L \<and> words n \<noteq> [] \<and> concat (map words [0..<n]) = pre_omega_word omega_word (length (concat (map words [0..<n])))" unfolding omega_power_language_words_def by blast
  define cut where "cut = (\<lambda>n . length (concat (map words [0..<n])))"
  have cut_0: "cut 0 = 0" unfolding cut_def by simp
  have prefixes: "\<forall> n . concat (map words [0..<n]) = map omega_word [0..<cut n]" using words unfolding cut_def pre_omega_word_def by blast
  {
    fix n
    have strict: "cut n < cut (Suc n)" using words[rule_format, of n] unfolding cut_def by simp
    hence split: "[0..<cut (Suc n)] = [0..<cut n] @ [cut n..<cut (Suc n)]" using upt_add_eq_append[of 0 "cut n" "cut (Suc n) - cut n"] by simp
    have "map omega_word [cut n..<cut (Suc n)] \<in> L" using split words[rule_format, of n] prefixes[rule_format, of n] prefixes[rule_format, of "Suc n"] by auto
    hence "cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L" using strict by blast
  }
  thus "omega_word \<in> omega_power_language L" using cut_0 unfolding omega_power_language_def by blast
qed

theorem omega_power_language_of_empty_language:
  assumes "L = {}"
  shows "omega_power_language L = {}"
  using assms unfolding omega_power_language_def by fast

theorem omega_power_language_of_empty_word_language:
  assumes "L = {[]}"
  shows "omega_power_language L = {}"
  using assms unfolding omega_power_language_def by simp

proposition omega_power_language_remove_empty: "omega_power_language (L - {[]}) = omega_power_language L"
  using omega_power_language_words_iff[of _ "L - {[]}"] omega_power_language_words_iff[of _ L] unfolding omega_power_language_words_def by auto

lemma strictly_increasing_nat_ge:
  assumes "f 0 = 0" "\<forall> n . f n < f (Suc n)"
  shows "\<forall> n . n \<le> f n"
proof
  fix n
  show "n \<le> f n"
  proof (induction n)
    case 0 show ?case using assms(1) by simp
  next
    case (Suc n) thus ?case using assms(2)[rule_format, of n] by simp
  qed
qed

proposition omega_power_language_well_defined:
  assumes "language_well_defined L \<Sigma>"
  shows "omega_language_well_defined (omega_power_language L) \<Sigma>"
proof -
  {
    fix omega_word assume "omega_word \<in> omega_power_language L"
    then obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L" unfolding omega_power_language_def by blast
    have ge: "\<forall> n . n \<le> cut n" using strictly_increasing_nat_ge[of cut, OF cut(1)] cut(2) by blast
    {
      fix i
      let ?n = "LEAST n . i < cut n"
      have "i < cut (Suc i)" using ge[rule_format, of "Suc i"] by auto
      hence existence: "\<exists> n . i < cut n" by blast
      obtain n where n: "?n = Suc n" using cut(1) gr_implies_not_zero[OF LeastI_ex[OF existence]] by (cases ?n) auto
      have low: "cut n \<le> i" using not_less_Least[of n "\<lambda>n . i < cut n", unfolded n] by auto
      have "map omega_word [cut n..<cut (Suc n)] \<in> L" using cut(2)[rule_format, of n] by blast
      hence "word_well_defined (map omega_word [cut n..<cut (Suc n)]) \<Sigma>" using assms unfolding language_well_defined_def by blast
      hence "omega_word i \<in> \<Sigma>" using low LeastI_ex[OF existence, unfolded n] unfolding word_well_defined_def by auto
    }
    hence "omega_word_well_defined omega_word \<Sigma>" unfolding omega_word_well_defined_def by blast
  }
  thus ?thesis using assms unfolding omega_language_well_defined_def language_well_defined_def by blast
qed

lemma omega_power_language_periodic_word:
  assumes "word \<in> L" "word \<noteq> []"
  shows "(\<lambda>n . word ! (n mod length word)) \<in> omega_power_language L"
proof -
  let ?omega_word = "\<lambda>n . word ! (n mod length word)"
  let ?cut = "\<lambda>n . n * length word"
  {
    fix n
    have less: "?cut n < ?cut (Suc n)" using assms(2) by simp
    have length: "length (map ?omega_word [?cut n..<?cut (Suc n)]) = length word" by simp
    have "\<forall> i < length (map ?omega_word [?cut n..<?cut (Suc n)]) . map ?omega_word [?cut n..<?cut (Suc n)] ! i = word ! i" by auto
    hence "map ?omega_word [?cut n..<?cut (Suc n)] = word" using nth_equalityI[OF length] by blast
    hence "?cut n < ?cut (Suc n) \<and> map ?omega_word [?cut n..<?cut (Suc n)] \<in> L" using assms(1) less by simp
  }
  hence "\<forall> n . ?cut n < ?cut (Suc n) \<and> map ?omega_word [?cut n..<?cut (Suc n)] \<in> L" by blast
  moreover have "?cut 0 = 0" by simp
  ultimately have "\<exists> cut . cut 0 = 0 \<and> (\<forall> n . cut n < cut (Suc n) \<and> map ?omega_word [cut n..<cut (Suc n)] \<in> L)" by meson
  thus ?thesis unfolding omega_power_language_def by blast
qed

proposition omega_power_language_well_defined_iff: "omega_language_well_defined (omega_power_language L) \<Sigma> \<longleftrightarrow> language_well_defined L \<Sigma>"
proof
  assume well_def: "omega_language_well_defined (omega_power_language L) \<Sigma>"
  {
    fix word assume word: "word \<in> L"
    have "word_well_defined word \<Sigma>"
    proof (cases "word = []")
      case True  thus ?thesis unfolding word_well_defined_def by simp
    next
      case False
      let ?omega_word = "\<lambda>n . word ! (n mod length word)"
      have omega_well_def: "omega_word_well_defined ?omega_word \<Sigma>" using omega_power_language_periodic_word[OF word False] well_def unfolding omega_language_well_defined_def by blast
      have "\<forall> i < length word . ?omega_word i = word ! i" by simp
      hence "\<forall> i < length word . word ! i \<in> \<Sigma>" using omega_well_def unfolding omega_word_well_defined_def by metis
      thus ?thesis using in_set_conv_nth[of _ word] unfolding word_well_defined_def by auto
    qed
  }
  thus "language_well_defined L \<Sigma>" using well_def[unfolded omega_language_well_defined_def, THEN conjunct1] unfolding language_well_defined_def by blast
next
  assume assm: "language_well_defined L \<Sigma>"
  show "omega_language_well_defined (omega_power_language L) \<Sigma>" using omega_power_language_well_defined[OF assm] .
qed

lemma omega_power_word_decompose:
  assumes "omega_word \<in> omega_power_language L"
  shows "\<exists> word omega_word_shift . word \<in> L \<and> omega_word_shift \<in> omega_power_language L \<and> omega_word = concat_list_omega word omega_word_shift"
proof -
  obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L" using assms unfolding omega_power_language_def by blast
  define word where "word = map omega_word [0..<cut (Suc 0)]"
  define omega_word_shift where "omega_word_shift = (\<lambda>n . omega_word (cut (Suc 0) + n))"
  define cut' where "cut' = (\<lambda>n . cut (Suc n) - cut (Suc 0))"
  hence cut'_0: "cut' 0 = 0" by auto
  have word: "word \<in> L" using cut(2)[rule_format, of 0, unfolded cut(1)] unfolding word_def by auto
  {
    fix n
    have leq: "cut (Suc 0) \<le> cut (Suc n)"
    proof (induction n)
      case 0 show ?case by simp
    next
      case (Suc n) thus ?case using cut(2)[rule_format, of "Suc n"] by simp
    qed
  }
  hence shift: "\<forall> n . cut (Suc 0) + cut' n = cut (Suc n)" unfolding cut'_def by auto
  {
    fix n
    have "cut (Suc n) < cut (Suc (Suc n))" using cut(2)[rule_format, of "Suc n"] by simp
    hence mono: "cut' n < cut' (Suc n)" using shift[rule_format, of n] shift[rule_format, of "Suc n"] by arith
    have "cut (Suc (Suc n)) - cut (Suc n) = cut (Suc 0) + cut' (Suc n) - (cut (Suc 0) + cut' n)" using shift[rule_format, of n] shift[rule_format, of "Suc n"] by simp
    hence equi: "cut (Suc (Suc n)) - cut (Suc n) = cut' (Suc n) - cut' n" by simp
    hence length_equi: "length (map omega_word_shift [cut' n..<cut' (Suc n)]) = length (map omega_word [cut (Suc n)..<cut (Suc (Suc n))])" by force
    {
      fix i assume i: "i < length (map omega_word_shift [cut' n..<cut' (Suc n)])"
      hence less1: "i < length [cut' n..<cut' (Suc n)]" by simp
      hence equi1: "[cut' n..<cut' (Suc n)] ! i = cut' n + i" by auto
      have less2: "i < length [cut (Suc n)..<cut (Suc (Suc n))]" using i[unfolded length_equi] by auto
      hence equi2: "[cut (Suc n)..<cut (Suc (Suc n))] ! i = cut (Suc n) + i" by auto
      have "map omega_word_shift [cut' n..<cut' (Suc n)] ! i = map omega_word [cut (Suc n)..<cut (Suc (Suc n))] ! i" using nth_map[OF less1, of omega_word_shift, unfolded equi1] nth_map[OF less2, of omega_word, unfolded equi2 add.assoc[of "cut (Suc 0)" "cut' n" i, unfolded shift[rule_format, of n]]] unfolding omega_word_shift_def by presburger
    }
    hence map_equi: "map omega_word_shift [cut' n..<cut' (Suc n)] = map omega_word [cut (Suc n)..<cut (Suc (Suc n))]" using nth_equalityI[OF length_equi] by blast
    have "cut' n < cut' (Suc n)" "map omega_word_shift [cut' n..<cut' (Suc n)] \<in> L" using cut(2)[rule_format, of "Suc n", folded map_equi] mono by blast+
  }
  hence "omega_word_shift \<in> omega_power_language L" using cut'_0 unfolding omega_power_language_def by blast
  moreover have "omega_word = concat_list_omega word omega_word_shift" unfolding word_def omega_word_shift_def concat_list_omega_def by fastforce
  ultimately show ?thesis using word by auto
qed

proposition omega_power_language_unfold: "concatenation_omega_language L (omega_power_language L) = omega_power_language L"
proof
  show "omega_power_language L \<subseteq> concatenation_omega_language L (omega_power_language L)" using omega_power_word_decompose unfolding concatenation_omega_language_def by blast
  {
    fix omega_word assume "omega_word \<in> concatenation_omega_language L (omega_power_language L)"
    then obtain word omega_word_shift where props: "omega_word = concat_list_omega word omega_word_shift" "word \<in> L" "omega_word_shift \<in> omega_power_language L" unfolding concatenation_omega_language_def by blast
    have "omega_word \<in> omega_power_language L"
    proof (cases word)
      case Nil
      have "omega_word = omega_word_shift" using props(1)[unfolded Nil] unfolding concat_list_omega_def by simp
      thus ?thesis using props(3) by simp
    next
      case (Cons a word')
      obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word_shift [cut n..<cut (Suc n)] \<in> L" using props(3) unfolding omega_power_language_def by blast
      define cut' where "cut' = (\<lambda>n . if n = 0 then 0 else length word + cut (n - 1))"
      hence cut'_props: "cut' 0 = 0" "\<forall> n . cut' (Suc n) = length word + cut n" by simp+
      {
        fix n
        have less: "cut' n < cut' (Suc n)"
        proof (cases n)
          case 0 thus ?thesis using cut'_props(2)[rule_format, of 0, unfolded cut(1) Cons] cut'_props(1) by auto
        next
          case (Suc k) show ?thesis using cut(2)[rule_format, of k, folded Suc] cut'_props(2)[rule_format, of k, folded Suc] cut'_props(2)[rule_format, of "Suc k", folded Suc] by simp
        qed
        have "map omega_word [cut' n..<cut' (Suc n)] \<in> L"
        proof (cases n)
          case 0
          hence "map omega_word [cut' n..<cut' (Suc n)] = word" using cut'_props(1) cut'_props(2)[rule_format, of 0, unfolded cut(1)] concat_list_omega_prefix[of word omega_word_shift, folded props(1)] unfolding pre_omega_word_def by simp
          thus ?thesis using props(2) by simp
        next
          case (Suc k)
          hence length_equi: "length (map omega_word [cut' n..<cut' (Suc n)]) = length (map omega_word_shift [cut k..<cut (Suc k)])" using cut'_props(2)[rule_format, of k, folded Suc] cut'_props(2)[rule_format, of "Suc k"] by simp
          {
            fix i assume i: "i < length (map omega_word [cut' n..<cut' (Suc n)])"
            hence less1: "i < length [cut' n..<cut' (Suc n)]" by simp
            hence equi1: "[cut' n..<cut' (Suc n)] ! i = cut' n + i" by auto
            have less2: "i < length [cut k..<cut (Suc k)]" using i[unfolded length_equi] by simp
            hence equi2: "[cut k..<cut (Suc k)] ! i = cut k + i" by auto
            have "omega_word (cut' n + i) = omega_word_shift (cut k + i)" using props(1) cut'_props(2)[rule_format, of k, folded Suc] unfolding concat_list_omega_def by simp
            hence "map omega_word [cut' n..<cut' (Suc n)] ! i = map omega_word_shift [cut k..<cut (Suc k)] ! i" using nth_map[OF less1, of omega_word, unfolded equi1] nth_map[OF less2, of omega_word_shift, unfolded equi2] by simp
          }
          hence map_equi: "map omega_word [cut' n..<cut' (Suc n)] = map omega_word_shift [cut k..<cut (Suc k)]" using nth_equalityI[OF length_equi] by blast
          show ?thesis using cut(2)[rule_format, of k, folded map_equi] by simp
        qed
        hence "cut' n < cut' (Suc n)" "map omega_word [cut' n..<cut' (Suc n)] \<in> L" using less by blast+
      }
      thus ?thesis using cut'_props(1) unfolding omega_power_language_def by blast
    qed
  }
  thus "concatenation_omega_language L (omega_power_language L) \<subseteq> omega_power_language L" by blast
qed

text \<open>Omega-power of Kleene-star languages\<close>
theorem omega_power_kleene_star: "omega_power_language (kleene_star_language L) = omega_power_language L"
proof
  {
    fix omega_word assume "omega_word \<in> omega_power_language L"
    then obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L" unfolding omega_power_language_def by blast
    have "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> kleene_star_language L" using cut(2) kleene_star_language_helper_one[of L] unfolding kleene_star_language_def by blast
    hence "omega_word \<in> omega_power_language (kleene_star_language L)" using cut(1) unfolding omega_power_language_def by blast
  }
  thus "omega_power_language L \<subseteq> omega_power_language (kleene_star_language L)" by blast
  {
    fix omega_word assume "omega_word \<in> omega_power_language (kleene_star_language L)"
    then obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> kleene_star_language L" unfolding omega_power_language_def by blast
    define good where "good = (\<lambda>k . \<exists> m . k \<le> cut m \<and> map omega_word [k..<cut m] \<in> kleene_star_language L)"
    have "0 \<le> cut 0 \<and> map omega_word [0..<cut 0] \<in> kleene_star_language L" using cut(1) empty_string_in_kleene_star_language[of L] by simp
    hence good_0: "good 0" unfolding good_def by fast
    define next_part where "next_part = (\<lambda>k . SOME word . word \<in> L \<and> word \<noteq> [] \<and> word = map omega_word [k..<k + length word] \<and> good (k + length word))"
    {
      fix k assume "good k"
      then obtain m where m: "k \<le> cut m" "map omega_word [k..<cut m] \<in> kleene_star_language L" unfolding good_def by blast
      have next_cut: "cut m < cut (Suc m)" "map omega_word [cut m..<cut (Suc m)] \<in> kleene_star_language L" using cut(2)[rule_format, of m] by blast+
      have index: "cut m + (cut (Suc m) - cut m) = cut (Suc m)" using next_cut(1) by simp
      have star: "map omega_word [k..<cut (Suc m)] \<in> kleene_star_language L" using kleene_star_language_append[OF m(2) next_cut(2)] unfolding upt_add_eq_append[OF m(1), of "cut (Suc m) - cut m", unfolded index] by simp
      have bounds: "k < cut (Suc m)" using m(1) next_cut(1) by simp
      hence nonempty: "map omega_word [k..<cut (Suc m)] \<noteq> []" by simp
      obtain word rest where parts: "word \<in> L" "word \<noteq> []" "map omega_word [k..<cut (Suc m)] = word @ rest" "rest \<in> kleene_star_language L" using kleene_star_language_nonempty_prefix[OF star nonempty] by blast
      have "length word \<le> length (map omega_word [k..<cut (Suc m)])" using parts(3) by simp
      hence "length word \<le> cut (Suc m) - k" using bounds by auto
      hence length: "k + length word \<le> cut (Suc m)" using bounds by auto
      have "word = take (length word) (map omega_word [k..<cut (Suc m)])" using parts(3) by simp
      hence "word = map omega_word (take (length word) [k..<cut (Suc m)])" using take_map[of "length word" omega_word "[k..<cut (Suc m)]"] by simp
      hence prefix: "word = map omega_word [k..<k + length word]" using length by simp
      have "rest = drop (length word) (map omega_word [k..<cut (Suc m)])" using parts(3) by simp
      hence "rest = map omega_word (drop (length word) [k..<cut (Suc m)])" using drop_map[of "length word" omega_word "[k..<cut (Suc m)]"] by simp
      hence suffix: "rest = map omega_word [k + length word..<cut (Suc m)]" using length by simp
      have "good (k + length word)" using length parts(4)[unfolded suffix] unfolding good_def by blast
      hence existence: "\<exists> word . word \<in> L \<and> word \<noteq> [] \<and> word = map omega_word [k..<k + length word] \<and> good (k + length word)" using parts(1,2) prefix by blast
      have "next_part k \<in> L \<and> next_part k \<noteq> [] \<and> next_part k = map omega_word [k..<k + length (next_part k)] \<and> good (k + length (next_part k))" using someI_ex[OF existence] unfolding next_part_def .
    }
    hence next_props: "\<forall> k . good k \<longrightarrow> next_part k \<in> L \<and> next_part k \<noteq> [] \<and> next_part k = map omega_word [k..<k + length (next_part k)] \<and> good (k + length (next_part k))" by blast
    define new_cut where "new_cut = rec_nat 0 (\<lambda>n k . k + length (next_part k))"
    hence cut_props: "new_cut 0 = 0" "\<forall> n . new_cut (Suc n) = new_cut n + length (next_part (new_cut n))" by auto
    {
      fix n
      have good_cut: "good (new_cut n)"
      proof (induction n)
        case 0 show ?case using good_0 cut_props(1) by simp
      next
        case (Suc n) show ?case using next_props[rule_format, OF Suc, folded cut_props(2)[rule_format, of n]] by blast
      qed
      have "next_part (new_cut n) \<in> L" "next_part (new_cut n) \<noteq> []" "next_part (new_cut n) = map omega_word [new_cut n..<new_cut n + length (next_part (new_cut n))]" using next_props[rule_format, OF good_cut] by blast+
      hence "new_cut n < new_cut (Suc n) \<and> map omega_word [new_cut n..<new_cut (Suc n)] \<in> L" using cut_props(2)[rule_format, of n] by auto
    }
    hence "omega_word \<in> omega_power_language L" using cut_props(1) unfolding omega_power_language_def by blast
  }
  thus "omega_power_language (kleene_star_language L) \<subseteq> omega_power_language L" by blast
qed

text \<open>Omega-power automaton construction\<close>
definition omega_power_automaton :: "('s, 'a) automaton \<Rightarrow> ('s + unit, 'a) automaton" where
  "omega_power_automaton \<A> = Automaton
    (image Inl (states \<A>) \<union> {Inr()})
    (alphabet \<A>)
    (image (\<lambda>(s1, a, s2) . (Inl s1, a, Inl s2)) (transitions \<A>) \<union> {(Inr(), a, Inl s) | s a . (initial_state \<A>, a, s) \<in> transitions \<A>} \<union> {(Inr(), a, Inr()) | s a . (initial_state \<A>, a, s) \<in> transitions \<A> \<and> s \<in> accepting_states \<A>} \<union> {(Inl s1, a, Inr()) | s1 a s2 . (s1, a, s2) \<in> transitions \<A> \<and> s2 \<in> accepting_states \<A>})
    (Inr())
    ({Inr()})"

lemma omega_power_automaton_alphabet: "alphabet (omega_power_automaton \<A>) = alphabet \<A>" unfolding omega_power_automaton_def by auto

proposition omega_power_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (omega_power_automaton \<A>)"
proof -
  let ?\<A> = "omega_power_automaton \<A>"
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding omega_power_automaton_def automaton_well_defined_def by force+
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    hence "(s, a, s') \<in> image (\<lambda>(s1, a, s2) . (Inl s1, a, Inl s2)) (transitions \<A>) \<union> {(Inr(), a, Inl s) | s a . (initial_state \<A>, a, s) \<in> transitions \<A>} \<union> {(Inr(), a, Inr()) | s a . (initial_state \<A>, a, s) \<in> transitions \<A> \<and> s \<in> accepting_states \<A>} \<union> {(Inl s1, a, Inr()) | s1 a s2 . (s1, a, s2) \<in> transitions \<A> \<and> s2 \<in> accepting_states \<A>}" unfolding omega_power_automaton_def by simp
    hence "s \<in> image Inl (states \<A>) \<union> {Inr()}" "a \<in> alphabet \<A>" "s' \<in> image Inl (states \<A>) \<union> {Inr()}" using transition_components_well_defined[OF assms] by fast+
    hence "s \<in> states ?\<A>" "a \<in> alphabet ?\<A>" "s' \<in> states ?\<A>" unfolding omega_power_automaton_def by simp+
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

theorem omega_power_automaton_omega_language_left:
  assumes "automaton_well_defined \<A>"
  shows "omega_power_language (language_auto \<A>) \<subseteq> omega_language_auto (omega_power_automaton \<A>)"
proof
  let ?\<A> = "omega_power_automaton \<A>"
  fix omega_word assume "omega_word \<in> omega_power_language (language_auto \<A>)"
  then obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> language_auto \<A>" unfolding omega_power_language_def by blast
  have ge: "\<forall> n . n \<le> cut n" using strictly_increasing_nat_ge[of cut, OF cut(1)] cut(2) by blast
  have existence: "\<forall> n . \<exists> run . run_accepting run \<A> (map omega_word [cut n..<cut (Suc n)])" using cut(2) unfolding language_auto_def by blast
  define runs where "runs = (\<lambda>n . SOME run . run_accepting run \<A> (map omega_word [cut n..<cut (Suc n)]))"
  define block_index where "block_index = (\<lambda>i . LEAST n . i < cut (Suc n))"
  {
    fix i
    have "i < cut (Suc i)" using ge[rule_format, of "Suc i"] by simp
    hence existence: "\<exists> n . i < cut (Suc n)" by blast
    have "cut (block_index i) \<le> i"
    proof (cases "block_index i")
      case 0 thus ?thesis using cut(1) by simp
    next
      case (Suc n) thus ?thesis using not_less_Least[of n "\<lambda>n . i < cut (Suc n)"] unfolding block_index_def by simp
    qed
    hence "cut (block_index i) \<le> i \<and> i < cut (Suc (block_index i))" using LeastI_ex[OF existence] unfolding block_index_def by blast
  }
  hence index: "\<forall> i . cut (block_index i) \<le> i \<and> i < cut (Suc (block_index i))" by blast
  have strict: "strict_mono cut" using cut(2) lift_Suc_mono_less[of cut] strict_monoI[of cut] by blast
  define omega_run where "omega_run = (\<lambda>i . if i - cut (block_index i) = 0 then Inr() else Inl (runs (block_index i) ! (i - cut (block_index i))))"
  {
    fix n i assume assm: "cut n \<le> i \<and> i < cut (Suc n)"
    hence "n \<le> block_index i" using strict_mono_less_eq[OF strict, of "Suc (block_index i)" n] index[rule_format, of i] by simp
    moreover have "block_index i \<le> n" using assm strict_mono_less_eq[OF strict, of "Suc n" "block_index i"] index[rule_format, of i] by auto
    ultimately have equi: "block_index i = n" by simp
  }
  hence index_unique: "\<forall> n i . cut n \<le> i \<and> i < cut (Suc n) \<longrightarrow> block_index i = n" by blast
  {
    fix n
    have "block_index (cut n) = n" using index_unique[rule_format, of n "cut n"] cut(2)[rule_format, of n] by blast
    hence run_cut: "omega_run (cut n) = Inr()" unfolding omega_run_def by simp
    have "run_accepting (runs n) \<A> (map omega_word [cut n..<cut (Suc n)])" using someI_ex[OF existence[rule_format, of n]]  unfolding runs_def .
    hence props: "length (runs n) = Suc (length (map omega_word [cut n..<cut (Suc n)]))" "\<forall> k < length (map omega_word [cut n..<cut (Suc n)]) . (runs n ! k, (map omega_word [cut n..<cut (Suc n)]) ! k, runs n ! Suc k) \<in> transitions \<A>" "runs n ! 0 = initial_state \<A>" "last (runs n) \<in> accepting_states \<A>" unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by blast+
    have "length (map omega_word [cut n..<cut (Suc n)]) = cut (Suc n) - cut n" by auto
    hence length: "length (runs n) = Suc (cut (Suc n) - cut n)" using props(1) by auto
    hence "\<forall> k < cut (Suc n) - cut n . (runs n ! k, omega_word (cut n + k), runs n ! (Suc k)) \<in> transitions \<A>" using props(2) by force
    hence "length (runs n) = Suc (cut (Suc n) - cut n)" "runs n ! 0 = initial_state \<A>" "last (runs n) \<in> accepting_states \<A>" "\<forall> k < cut (Suc n) - cut n . (runs n ! k, omega_word (cut n + k), runs n ! (Suc k)) \<in> transitions \<A>" "omega_run (cut n) = Inr()" using length props(3,4) run_cut by blast+
  }
  hence run_props: "\<forall> n . length (runs n) = Suc (cut (Suc n) - cut n)" "\<forall> n . runs n ! 0 = initial_state \<A>" "\<forall> n . last (runs n) \<in> accepting_states \<A>" "\<forall> n . \<forall> k < cut (Suc n) - cut n . (runs n ! k, omega_word (cut n + k), runs n ! Suc k) \<in> transitions \<A>" "\<forall> n . omega_run (cut n) = Inr()" by blast+
  have init: "omega_run 0 = initial_state ?\<A>" using run_props(5)[rule_format, of 0, unfolded cut(1)] unfolding omega_power_automaton_def by simp
  hence init_states: "omega_run 0 \<in> states ?\<A>" unfolding omega_power_automaton_def by simp  
  {
    fix i
    let ?n = "block_index i"
    let ?k = "i - cut ?n"
    have bounds: "cut ?n \<le> i" "i < cut (Suc ?n)" using index[rule_format, of i] by auto
    hence props: "i = cut ?n + ?k" "?k < cut (Suc ?n) - cut ?n" by force+
    hence trans: "(runs ?n ! ?k, omega_word i, runs ?n ! (Suc ?k)) \<in> transitions \<A>" using run_props(4)[rule_format, of ?k ?n] by argo
    have "(omega_run i, omega_word i, omega_run (Suc i)) \<in> transitions ?\<A>"
    proof (cases "Suc i < cut (Suc ?n)")
      case True
      hence "block_index (Suc i) = ?n" using index_unique[rule_format, of ?n "Suc i"] bounds(1) by simp
      hence next_state: "omega_run (Suc i) = Inl (runs ?n ! (Suc ?k))" using Suc_diff_le[OF bounds(1)] unfolding omega_run_def by simp
      show ?thesis
      proof (cases "?k = 0")
        case True
        hence "runs ?n ! ?k = initial_state \<A>" using run_props(2)[rule_format, of ?n] by simp
        thus ?thesis using trans next_state unfolding omega_run_def omega_power_automaton_def by force
      next
        case False
        have "(Inl (runs ?n ! ?k), omega_word i, Inl (runs ?n ! (Suc ?k))) \<in> image (\<lambda>(s1, a, s2) . (Inl s1, a, Inl s2)) (transitions \<A>)" using trans by force
        hence "(Inl (runs ?n ! ?k), omega_word i, Inl (runs ?n ! (Suc ?k))) \<in> transitions ?\<A>" unfolding omega_power_automaton_def by simp
        thus ?thesis using next_state False unfolding omega_run_def by simp
      qed
    next
      case False
      hence boundary: "Suc i = cut (Suc ?n)" using bounds(2) by simp
      have nonempty: "runs ?n \<noteq> []" "Suc ?k = length (runs ?n) - 1" using run_props(1)[rule_format, of ?n, folded boundary, unfolded Suc_diff_le[OF bounds(1)]] by force+
      have "runs ?n ! (Suc ?k) \<in> accepting_states \<A>" using run_props(3)[rule_format, of ?n] last_conv_nth[OF nonempty(1), folded nonempty(2)] by argo
      thus ?thesis using trans run_props(5)[rule_format, of "Suc ?n", folded boundary] run_props(2)[rule_format, of ?n] unfolding omega_run_def omega_power_automaton_def by auto
    qed
    moreover have "i < cut (Suc i)" using ge[rule_format, of "Suc i"] by simp
    moreover have "omega_run (cut (Suc i)) \<in> accepting_states ?\<A>" using run_props(5)[rule_format, of "Suc i"] unfolding omega_power_automaton_def by simp
    ultimately have "(omega_run i, omega_word i, omega_run (Suc i)) \<in> transitions ?\<A>" "\<exists> N > i . omega_run N \<in> accepting_states ?\<A>" by blast+
  }
  hence "\<forall> i . (omega_run i, omega_word i, omega_run (Suc i)) \<in> transitions ?\<A>" "\<forall> i . \<exists> N > i . omega_run N \<in> accepting_states ?\<A>" by blast+
  hence "omega_run_accepting omega_run ?\<A> omega_word" using init init_states unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  thus "omega_word \<in> omega_language_auto ?\<A>" unfolding omega_language_auto_def by blast
qed

fun omega_power_run_cut :: "('s + unit) omega_run \<Rightarrow> nat \<Rightarrow> nat" where
  "omega_power_run_cut omega_run 0 = 0" |
  "omega_power_run_cut omega_run (Suc n) = (LEAST i . i > omega_power_run_cut omega_run n \<and> omega_run i = Inr())"

theorem omega_power_automaton_omega_language_right:
  assumes "automaton_well_defined \<A>"
  shows "omega_language_auto (omega_power_automaton \<A>) \<subseteq> omega_power_language (language_auto \<A>)"
proof
  let ?\<A> = "omega_power_automaton \<A>"
  fix omega_word assume "omega_word \<in> omega_language_auto ?\<A>"
  then obtain omega_run where omega_run: "omega_run 0 = initial_state ?\<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions ?\<A>" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states ?\<A>" unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
  have props: "omega_run 0 = Inr()" "\<forall> n . \<exists> N > n . omega_run N = Inr()" using omega_run(1,3) unfolding omega_power_automaton_def by simp+
  let ?cut = "omega_power_run_cut omega_run"
  have cut_props: "\<forall> n . ?cut n < ?cut (Suc n) \<and> omega_run (?cut (Suc n)) = Inr()" using LeastI_ex[OF props(2)[rule_format, of "?cut _"]] by simp
  have no_inr: "\<forall> n i . ?cut n < i \<and> i < ?cut (Suc n) \<longrightarrow> omega_run i \<noteq> Inr()" using not_less_Least omega_power_run_cut.simps(2) by auto
  let ?decode = "\<lambda>s . case s of Inl t \<Rightarrow> t | Inr() \<Rightarrow> initial_state \<A>"
  have decode_Inr: "?decode (Inr()) = initial_state \<A>" using old.unit.case by simp  
  {
    fix s a t assume assm: "(s, a, Inl t) \<in> transitions ?\<A>"
    have "(?decode s, a, t) \<in> transitions \<A>"
    proof (cases s)
      case (Inl s') thus ?thesis using assm unfolding omega_power_automaton_def by auto
    next
      case (Inr b)
      hence inr: "s = Inr()" by (cases b) simp
      show ?thesis using decode_Inr[folded inr] assm[unfolded inr] unfolding omega_power_automaton_def by auto
    qed
  }
  hence decode_trans_inl: "\<forall> s a t . (s, a, Inl t) \<in> transitions ?\<A> \<longrightarrow> (?decode s, a, t) \<in> transitions \<A>" by blast
  {
    fix s a assume assm: "(s, a, Inr()) \<in> transitions ?\<A>"
    have "\<exists> s_acc . (?decode s, a, s_acc) \<in> transitions \<A> \<and> s_acc \<in> accepting_states \<A>"
    proof (cases s)
      case (Inl s') thus ?thesis using assm unfolding omega_power_automaton_def by auto
    next
      case (Inr b)
      hence inr: "s = Inr()" by (cases b) simp
      show ?thesis using decode_Inr[folded inr] assm[unfolded inr] unfolding omega_power_automaton_def by auto
    qed
  }
  hence decode_trans_inr: "\<forall> s a . (s, a, Inr()) \<in> transitions ?\<A> \<longrightarrow> (\<exists> s_acc . (?decode s, a, s_acc) \<in> transitions \<A> \<and> s_acc \<in> accepting_states \<A>)" by blast
  {
    fix n
    let ?start = "?cut n"
    let ?end = "?cut (Suc n)"
    have "omega_run ?start = Inr()" using props(1) cut_props by (cases n) auto
    hence bounds: "?start < ?end" "omega_run ?start = Inr()" "omega_run ?end = Inr()" using cut_props[rule_format, of n] by blast+
    obtain m where m: "?end = Suc m" using bounds(1) by (cases ?end) auto
    obtain s_acc where acc: "(?decode (omega_run m), omega_word m, s_acc) \<in> transitions \<A>" "s_acc \<in> accepting_states \<A>" using decode_trans_inr[rule_format, OF omega_run(2)[rule_format, of m, unfolded bounds(3)[unfolded m]]] by blast
    let ?word = "map omega_word [?start..<?end]"
    let ?run = "map (\<lambda>i . ?decode (omega_run i)) [?start..<?end] @ [s_acc]"
    have len: "length ?run = Suc (length ?word)" by simp
    have last: "last ?run = s_acc" by simp
    have "0 < length (map (\<lambda>i . ?decode (omega_run i)) [?start..<?end])" using bounds(1) by simp
    hence "?run ! 0 = (map (\<lambda>i . ?decode (omega_run i)) [?start..<?end]) ! 0" unfolding nth_append by simp
    also have "... = initial_state \<A>" using decode_Inr bounds(1,2) by force
    finally have init: "?run ! 0 = initial_state \<A>" .
    hence state: "?run ! 0 \<in> states \<A>" using assms unfolding automaton_well_defined_def by simp
    {
      fix k assume k: "k < length ?word"
      let ?i = "?start + k"
      have equi_k: "?run ! k = ?decode (omega_run ?i)" "?word ! k = omega_word ?i" using k unfolding nth_append by force+
      have "(?run ! k, ?word ! k, ?run ! Suc k) \<in> transitions \<A>"
      proof (cases "Suc ?i < ?end")
        case True
        then obtain t where t: "omega_run (Suc ?i) = Inl t" using no_inr[rule_format, of n "Suc ?i"] by (cases "omega_run (Suc ?i)") auto
        have "Suc k < length ?word" using True by simp
        hence run_next: "?run ! Suc k = t" using t unfolding nth_append by simp
        have trans: "(omega_run ?i, omega_word ?i, Inl t) \<in> transitions ?\<A>" using omega_run(2)[rule_format, of ?i] t by simp
        thus ?thesis using decode_trans_inl[rule_format, OF trans] unfolding equi_k run_next by blast
      next
        case False
        hence boundary: "Suc ?i = ?end" using k by force
        hence "Suc k = length ?word" using bounds(1) by force
        hence run_next: "?run ! Suc k = s_acc" unfolding nth_append by simp
        show ?thesis using acc(1) boundary[unfolded m] unfolding equi_k run_next by blast
      qed
    }
    hence "\<forall> k < length ?word . (?run ! k, ?word ! k, ?run ! Suc k) \<in> transitions \<A>" by blast
    hence "run_accepting ?run \<A> ?word" using len init state acc(2) last unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by presburger
    hence "?word \<in> language_auto \<A>" unfolding language_auto_def by blast
  }
  hence "\<forall> n . map omega_word [?cut n..< ?cut (Suc n)] \<in> language_auto \<A>" by blast
  moreover have "?cut 0 = 0" by simp
  ultimately show "omega_word \<in> omega_power_language (language_auto \<A>)" using cut_props unfolding omega_power_language_def by blast
qed

text \<open>Omega-language equivalence of the omega-power automaton\<close>
theorem omega_power_automaton_omega_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "omega_language_auto (omega_power_automaton \<A>) = omega_power_language (language_auto \<A>)"
  using omega_power_automaton_omega_language_left[OF assms] omega_power_automaton_omega_language_right[OF assms] by blast

text \<open>Correctness of the omega-power automaton\<close>
theorem omega_power_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (omega_power_automaton \<A>) \<and> alphabet (omega_power_automaton \<A>) = alphabet \<A> \<and> omega_language_auto (omega_power_automaton \<A>) = omega_power_language (language_auto \<A>)"
  using omega_power_automaton_well_defined[OF assms] omega_power_automaton_alphabet[of \<A>] omega_power_automaton_omega_language_correctness[OF assms] by blast

theorem existence_omega_power_automaton_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> omega_language_auto \<A>' = omega_power_language (language_auto \<A>)"
  using existence_soft_iso_automaton_omega_language[OF omega_power_automaton_well_defined[OF assms(1)] assms(2)] omega_power_automaton_correctness[OF assms(1)] by auto




text \<open>Omega-power automata with a unique accepting initial state\<close>
theorem omega_power_automaton_singleton_accepting:
  assumes "automaton_well_defined \<A>" "accepting_states \<A> = {initial_state \<A>}"
  shows "omega_language_auto (omega_power_automaton \<A>) = omega_language_auto \<A>"
proof -
  let ?\<A> = "omega_power_automaton \<A>"
  define encode where "encode = (\<lambda>s . if s = initial_state \<A> then Inr() else Inl s)"
  define decode where "decode = (\<lambda>s . case s of Inl s' \<Rightarrow> s' | Inr() \<Rightarrow> initial_state \<A>)"
  have encode_init: "encode (initial_state \<A>) = initial_state ?\<A>" unfolding encode_def omega_power_automaton_def by auto
  have decode_props: "decode (Inr()) = initial_state \<A>" "\<forall> s . decode (Inl s) = s" using old.unit.case unfolding decode_def by force+
  have decode_init: "decode (initial_state ?\<A>) = initial_state \<A>" using decode_props(1) unfolding omega_power_automaton_def by force
  have encode_trans: "\<forall> s1 a s2 . (s1, a, s2) \<in> transitions \<A> \<longrightarrow> (encode s1, a, encode s2) \<in> transitions ?\<A>" using assms(2) unfolding encode_def omega_power_automaton_def by force
  {
    fix s1 a s2 assume assm: "(s1, a, s2) \<in> transitions ?\<A>"
    consider "\<exists> t1 t2 . s1 = Inl t1 \<and> s2 = Inl t2" | "\<exists> t1 . s1 = Inl t1 \<and> s2 = Inr()" | "\<exists> t2 . s1 = Inr() \<and> s2 = Inl t2" | "s1 = Inr() \<and> s2 = Inr()" by (cases s1; cases s2) auto
    hence "(decode s1, a, decode s2) \<in> transitions \<A>"
    proof cases
      case 1 thus ?thesis using assm unfolding decode_def omega_power_automaton_def by auto
    next
      case 2
      then obtain t1 where states: "s1 = Inl t1" "s2 = Inr()" by blast
      have "(t1, a, initial_state \<A>) \<in> transitions \<A>" using assm[unfolded states] assms(2) unfolding omega_power_automaton_def by auto
      thus ?thesis using decode_props(1)[folded states(2)] decode_props(2)[rule_format, of t1, folded states(1)] by simp
    next
      case 3
      then obtain t2 where states: "s1 = Inr()" "s2 = Inl t2" by blast
      have "(initial_state \<A>, a, t2) \<in> transitions \<A>" using assm[unfolded states] unfolding omega_power_automaton_def by auto
      thus ?thesis using decode_props(1)[folded states(1)] decode_props(2)[rule_format, of t2, folded states(2)] by simp
    next
      case 4 thus ?thesis using assm assms(2) decode_props(1) unfolding omega_power_automaton_def by auto
    qed
  }
  hence decode_trans: "\<forall> s1 a s2 . (s1, a, s2) \<in> transitions ?\<A> \<longrightarrow> (decode s1, a, decode s2) \<in> transitions \<A>" by blast
  have encode_acc: "\<forall> s . s \<in> accepting_states \<A> \<longrightarrow> encode s \<in> accepting_states ?\<A>" using assms(2) unfolding encode_def omega_power_automaton_def by force
  have decode_acc: "\<forall> s . s \<in> accepting_states ?\<A> \<longrightarrow> decode s \<in> accepting_states \<A>" using assms(2)[folded decode_init] unfolding omega_power_automaton_def by simp
  {
    fix omega_word assume "omega_word \<in> omega_language_auto \<A>"
    then obtain omega_run where omega_run: "omega_run 0 = initial_state \<A>" "initial_state \<A> \<in> states \<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>" unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
    define omega_run' where "omega_run' = encode \<circ> omega_run"
    have init: "omega_run' 0 = initial_state ?\<A>" using encode_init[folded omega_run(1)] unfolding omega_run'_def by simp
    hence "omega_run' 0 \<in> states ?\<A>" using omega_power_automaton_well_defined[OF assms(1)] unfolding automaton_well_defined_def by simp
    moreover have "\<forall> n . (omega_run' n, omega_word n, omega_run' (Suc n)) \<in> transitions ?\<A>" using omega_run(3) encode_trans unfolding omega_run'_def by auto
    moreover have "\<forall> n . \<exists> N > n . omega_run' N \<in> accepting_states ?\<A>" using omega_run(4) encode_acc unfolding omega_run'_def by auto
    ultimately have "omega_run_accepting omega_run' ?\<A> omega_word" using init unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
    hence "omega_word \<in> omega_language_auto ?\<A>" unfolding omega_language_auto_def by blast
  }
  moreover {
    fix omega_word assume "omega_word \<in> omega_language_auto ?\<A>"
    then obtain omega_run where omega_run: "omega_run 0 = initial_state ?\<A>" "initial_state ?\<A> \<in> states ?\<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions ?\<A>" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states ?\<A>" unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
    define omega_run' where "omega_run' = decode \<circ> omega_run"
    have init: "omega_run' 0 = initial_state \<A>" using decode_init[folded omega_run(1)] unfolding omega_run'_def by simp
    hence "omega_run' 0 \<in> states \<A>" using assms(1) unfolding automaton_well_defined_def by simp
    moreover have "\<forall> n . (omega_run' n, omega_word n, omega_run' (Suc n)) \<in> transitions \<A>" using omega_run(3) decode_trans unfolding omega_run'_def by auto
    moreover have "\<forall> n . \<exists> N > n . omega_run' N \<in> accepting_states \<A>" using omega_run(4) decode_acc unfolding omega_run'_def by auto
    ultimately have "omega_run_accepting omega_run' \<A> omega_word" using init unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
    hence "omega_word \<in> omega_language_auto \<A>" unfolding omega_language_auto_def by blast
  }
  ultimately show ?thesis by blast
qed

end