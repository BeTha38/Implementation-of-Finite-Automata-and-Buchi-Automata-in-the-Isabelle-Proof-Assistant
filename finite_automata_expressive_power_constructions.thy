theory finite_automata_expressive_power_constructions

imports finite_automata_and_languages_over_finite_words

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Determinism and completeness\<close>
proposition deterministic_complete_property_successor_card:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . card {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>} = Suc 0"
proof -
  {
    fix s a assume assm: "s \<in> states \<A>" "a \<in> alphabet \<A>"
    then obtain s' where "s' \<in> states \<A>" "(s, a, s') \<in> transitions \<A>" "(\<forall> s'' \<in> states \<A> . (s, a, s'') \<in> transitions \<A> \<longrightarrow> s'' = s')" using assms(2) unfolding deterministic_complete_property_def by fast
    hence "{s'' \<in> states \<A> . (s, a, s'') \<in> transitions \<A>} = {s'}" using transition_components_well_defined[OF assms(1), of s a, THEN conjunct2, THEN conjunct2] by blast
    hence "card {s'' \<in> states \<A> . (s, a, s'') \<in> transitions \<A>} = Suc 0" by simp
  }
  thus ?thesis by blast
qed

definition deterministic_property_card :: "('s, 'a) automaton \<Rightarrow> bool" where "deterministic_property_card \<A> = (\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . card {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>} \<le> Suc 0)"

definition deterministic_property :: "('s, 'a) automaton \<Rightarrow> bool" where "deterministic_property \<A> = (\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . \<forall> s1 \<in> states \<A> . \<forall> s2 \<in> states \<A> . (s, a, s1) \<in> transitions \<A> \<and> (s, a, s2) \<in> transitions \<A> \<longrightarrow> s1 = s2)"

lemma deterministic_property_iff_zero_or_one:
  assumes "automaton_well_defined \<A>"
  shows "deterministic_property \<A> \<longleftrightarrow> (\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>} = {} \<or> (\<exists>! s' \<in> states \<A> . s' \<in> {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>}))"
proof
  assume "deterministic_property \<A>"
  thus "\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>} = {} \<or> (\<exists>! s' \<in> states \<A> . s' \<in> {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>})" using transition_components_well_defined[OF assms] unfolding deterministic_property_def by blast
next
  assume "\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>} = {} \<or> (\<exists>! s' \<in> states \<A> . s' \<in> {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>})"
  thus "deterministic_property \<A>" unfolding deterministic_property_def by fast
qed

proposition deterministic_property_iff_card:
  assumes "automaton_well_defined \<A>"
  shows "deterministic_property \<A> \<longleftrightarrow> deterministic_property_card \<A>"
proof -
  have "\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . finite {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>}" using finite_subset[of "{s' \<in> states \<A> . (_, _, s') \<in> transitions \<A>}", OF _ assms[unfolded automaton_well_defined_def, THEN conjunct1]] transition_components_well_defined[OF assms, THEN conjunct2, THEN conjunct2] by blast
  hence "\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . (card {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>} \<le> Suc 0 \<longleftrightarrow> (\<forall> s1 \<in> {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>} . \<forall> s2 \<in> {s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>} . s1 = s2))" using card_le_Suc0_iff_eq[of "{s' \<in> states \<A> . (_, _, s') \<in> transitions \<A>}"] by simp
  thus ?thesis using deterministic_property_iff_zero_or_one[OF assms] unfolding deterministic_property_card_def by blast
qed

proposition deterministic_complete_property_imp_deterministic:
  assumes "deterministic_complete_property \<A>"
  shows "deterministic_property \<A>"
  using assms unfolding deterministic_complete_property_def deterministic_property_def by fast

definition complete_property :: "('s, 'a) automaton \<Rightarrow> bool" where "complete_property \<A> = (\<forall> s \<in> states \<A> . \<forall> a \<in> alphabet \<A> . \<exists> s' \<in> states \<A> . (s, a, s') \<in> transitions \<A>)"

proposition deterministic_complete_property_iff: "deterministic_complete_property \<A> \<longleftrightarrow> (deterministic_property \<A> \<and> complete_property \<A>)"
  unfolding deterministic_complete_property_def deterministic_property_def complete_property_def by blast

text \<open>Completion of deterministic automata with a sink state\<close>
definition complete_automaton :: "('s, 'a) automaton \<Rightarrow> ('s + unit, 'a) automaton" where
  "complete_automaton \<A> = Automaton
    ((image Inl (states \<A>)) \<union> {Inr()})
    (alphabet \<A>)
    ((image (\<lambda>(s1, a, s2) . (Inl s1, a, Inl s2)) (transitions \<A>)) \<union> {(Inl s, a, Inr()) | s a . s \<in> states \<A> \<and> a \<in> alphabet \<A> \<and> (\<nexists> s' . s' \<in> states \<A> \<and> (s, a, s') \<in> transitions \<A>)} \<union> {(Inr(), a, Inr()) | a . a \<in> alphabet \<A>})
    (Inl (initial_state \<A>))
    (image Inl (accepting_states \<A>))"

lemma complete_automaton_alphabet: "alphabet (complete_automaton \<A>) = alphabet \<A>"
  unfolding complete_automaton_def by auto

theorem complete_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (complete_automaton \<A>)"
proof -
  let ?\<A> = "complete_automaton \<A>"
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding automaton_well_defined_def complete_automaton_def by force+
  moreover {
    fix s1 a s2 assume "(s1, a, s2) \<in> transitions ?\<A>"
    hence "\<exists> t1 t2 . (t1, a, t2) \<in> transitions \<A> \<and> s1 = Inl t1 \<and> s2 = Inl t2 \<or> (\<exists> t . t \<in> states \<A> \<and> a \<in> alphabet \<A> \<and> s1 = Inl t \<and> s2 = Inr()) \<or> (s1 = Inr() \<and> a \<in> alphabet \<A> \<and> s2 = Inr())" unfolding complete_automaton_def by auto
    hence "s1 \<in> states ?\<A>" "a \<in> alphabet ?\<A>" "s2 \<in> states ?\<A>" using transition_components_well_defined[OF assms] unfolding complete_automaton_def by force+
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

theorem complete_automaton_deterministic_complete_property:
  assumes "deterministic_property \<A>"
  shows "deterministic_complete_property (complete_automaton \<A>)"
proof -
  {
    fix s a assume assm: "s \<in> states (complete_automaton \<A>)" "a \<in> alphabet (complete_automaton \<A>)"
    have "\<exists>! s' \<in> states (complete_automaton \<A>) . (s, a, s') \<in> transitions (complete_automaton \<A>)"
    proof (cases s)
      case (Inl s')
      hence src: "s' \<in> states \<A>" "a \<in> alphabet \<A>" using assm unfolding complete_automaton_def by force+
      show ?thesis
      proof (cases "\<exists> s'' \<in> states \<A> . (s', a, s'') \<in> transitions \<A>")
        case True
        then obtain s'' where s'': "s'' \<in> states \<A>" "(s', a, s'') \<in> transitions \<A>" by blast
        hence unique: "\<forall> t \<in> states \<A> . (s', a, t) \<in> transitions \<A> \<longrightarrow> t = s''" using src assms unfolding deterministic_property_def by blast
        have no_sink: "(Inl s', a, Inr()) \<notin> transitions (complete_automaton \<A>)" using s'' unfolding complete_automaton_def by auto
        {
          fix t assume t: "t \<in> states (complete_automaton \<A>)" "(Inl s', a, t) \<in> transitions (complete_automaton \<A>)"
          obtain u where u: "t = Inl u" using no_sink t(2) by (cases t) auto
          hence props: "u \<in> states \<A>" "(s', a, u) \<in> transitions \<A>" using t unfolding complete_automaton_def by force+
          hence "t = Inl s''" using unique[rule_format, OF props] u by blast
        }
        hence "\<forall> t \<in> states (complete_automaton \<A>) . (Inl s', a, t) \<in> transitions (complete_automaton \<A>) \<longrightarrow> t = Inl s''" by blast
        moreover have "Inl s'' \<in> states (complete_automaton \<A>) \<and> (Inl s', a, Inl s'') \<in> transitions (complete_automaton \<A>)" using s'' unfolding complete_automaton_def by force
        ultimately show ?thesis unfolding Inl by blast
      next
        case False
        hence "(s, a, Inr()) \<in> transitions (complete_automaton \<A>)" using Inl src unfolding complete_automaton_def by simp
        moreover have "\<forall> t \<in> states (complete_automaton \<A>) . (s, a, t) \<in> transitions (complete_automaton \<A>) \<longrightarrow> t = Inr()" using Inl False unfolding complete_automaton_def by fastforce
        moreover have "Inr() \<in> states (complete_automaton \<A>)" unfolding complete_automaton_def by simp
        ultimately show ?thesis by blast
      qed
    next
      case Inr
      moreover have "Inr() \<in> states (complete_automaton \<A>)" "(Inr(), a, Inr()) \<in> transitions (complete_automaton \<A>)" "\<forall> t \<in> states (complete_automaton \<A>) . (Inr(), a, t) \<in> transitions (complete_automaton \<A>) \<longrightarrow> t = Inr()" using assm(2) unfolding complete_automaton_def by fastforce+
      ultimately show ?thesis by auto
    qed
  }
  thus ?thesis unfolding deterministic_complete_property_def by simp
qed

lemma complete_automaton_language_left: "language_auto \<A> \<subseteq> language_auto (complete_automaton \<A>)"
proof
  fix word assume "word \<in> language_auto \<A>"
  then obtain run where props: "length run = Suc (length word)" "run ! 0 = initial_state \<A>" "initial_state \<A> \<in> states \<A>" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions \<A>" "last run \<in> accepting_states \<A>" unfolding language_auto_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def by blast
  have "length (map Inl run) = Suc (length word)" "(map Inl run) ! 0 = initial_state (complete_automaton \<A>)" "initial_state (complete_automaton \<A>) \<in> states (complete_automaton \<A>)" using props(1-3) unfolding complete_automaton_def by force+
  moreover have "\<forall> i < length word . ((map Inl run) ! i, word ! i, (map Inl run) ! Suc i) \<in> transitions (complete_automaton \<A>)" using props(1,4) unfolding complete_automaton_def by force
  ultimately have well_def: "run_well_defined (map Inl run) (complete_automaton \<A>) word" unfolding run_well_defined_def pseudo_run_well_defined_def by blast
  have nonempty: "run \<noteq> []" using props(1) by auto
  have "last (map Inl run) \<in> accepting_states (complete_automaton \<A>)" using last_map[OF nonempty, of Inl] props(5) unfolding complete_automaton_def by auto
  thus "word \<in> language_auto (complete_automaton \<A>)" using well_def unfolding language_auto_def run_accepting_def by blast
qed

text \<open>Accepting runs of a completed automaton never visit the sink state.\<close>
lemma complete_automaton_accepting_run_no_sink:
  assumes "run_accepting run (complete_automaton \<A>) word"
  shows "Inr() \<notin> set run"
proof
  assume assm: "Inr() \<in> set run"
  obtain i where i: "i < length run" "run ! i = Inr()" using assm[unfolded in_set_conv_nth] by blast
  have props: "length run = Suc (length word)" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions (complete_automaton \<A>)" "last run \<in> accepting_states (complete_automaton \<A>)" using assms unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by blast+
  have nonempty: "run \<noteq> []" using props(1) by auto
  {
    fix k assume "i + k < length run"
    hence "run ! (i + k) = Inr()"
    proof (induction k)
      case 0 show ?case using i(2) by simp
    next
      case (Suc k)
      have less: "i + k < length word" "i + k < length run" using Suc.prems unfolding props(1) by simp+
      have "run ! Suc (i + k) = Inr()" using props(2)[rule_format, OF less(1)] unfolding Suc.IH[OF less(2)] complete_automaton_def by auto
      thus ?case by simp
    qed
  }
  hence sink: "\<forall> k . i + k < length run \<longrightarrow> run ! (i + k) = Inr()" by blast
  have less: "i + (length word - i) < length run" using i(1) props(1) by force
  have "run ! length word = Inr()" using sink[rule_format, OF less] i(1) props(1) by force
  hence "last run = Inr()" using last_conv_nth[OF nonempty] props(1) by simp
  thus False using props(3) unfolding complete_automaton_def by auto
qed

lemma complete_automaton_language_right: "language_auto (complete_automaton \<A>) \<subseteq> language_auto \<A>"
proof
  fix word assume "word \<in> language_auto (complete_automaton \<A>)"
  then obtain run where run: "run_accepting run (complete_automaton \<A>) word" unfolding language_auto_def by blast
  hence run_well_def: "run_well_defined run (complete_automaton \<A>) word" "last run \<in> accepting_states (complete_automaton \<A>)" unfolding run_accepting_def by auto
  have "\<exists> run' . map Inl run' = run"
  using complete_automaton_accepting_run_no_sink[OF run] proof (induction run)
    case Nil show ?case by simp
  next
    case (Cons s run)
    then obtain s' run' where "s = Inl s'" "map Inl run' = run" by (cases s) auto
    thus ?case using exI[of _ "s' # run'"] by auto
  qed
  then obtain run' where map: "map Inl run' = run" by blast
  have props: "length run' = Suc (length word)" "run' ! 0 = initial_state \<A>" "initial_state \<A> \<in> states \<A>" "\<forall> i < length word . (run' ! i, word ! i, run' ! Suc i) \<in> transitions \<A>" using run_well_def(1)[folded map] unfolding run_well_defined_def pseudo_run_well_defined_def complete_automaton_def by force+
  hence run': "run_well_defined run' \<A> word" unfolding run_well_defined_def pseudo_run_well_defined_def by blast
  have nonempty: "run' \<noteq> []" using props(1) by auto
  have "last run = Inl (last run')" using last_map[OF nonempty, of Inl] map by blast
  hence "last run' \<in> accepting_states \<A>" using run_well_def(2) unfolding complete_automaton_def by auto
  thus "word \<in> language_auto \<A>" using run' unfolding language_auto_def run_accepting_def by blast
qed

text \<open>Language equivalence of the completed automaton\<close>
theorem complete_automaton_language_correctness: "language_auto (complete_automaton \<A>) = language_auto \<A> "
  using complete_automaton_language_left[of \<A>] complete_automaton_language_right[of \<A>] by blast

text \<open>Correctness of the automaton completion\<close>
theorem complete_automaton_correctness:
  assumes "automaton_well_defined \<A>" "deterministic_property \<A>"
  shows "automaton_well_defined (complete_automaton \<A>) \<and> deterministic_complete_property (complete_automaton \<A>) \<and> alphabet (complete_automaton \<A>) = alphabet \<A> \<and> language_auto (complete_automaton \<A>) = language_auto \<A>"
  using complete_automaton_well_defined[OF assms(1)] complete_automaton_deterministic_complete_property[OF assms(2)] complete_automaton_alphabet[of \<A>] complete_automaton_language_correctness[of \<A>] by blast

text \<open>Equivalence of the expressive power of deterministic automata and deterministic complete automata\<close>
theorem existence_deterministic_complete_automaton_from_deterministic_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "deterministic_property \<A>" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using existence_soft_iso_automaton_deterministic_complete_language[OF _ _ assms(3), of "complete_automaton \<A>"] complete_automaton_correctness[OF assms(1,2)] by simp

theorem expressive_power_deterministic_automata_deterministic_complete_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}"
  using existence_deterministic_complete_automaton_from_deterministic_same_type[OF _ _ assms] deterministic_complete_property_imp_deterministic by blast




text \<open>Powerset construction from automata to deterministic complete automata\<close>
definition powerset_automaton :: "('s, 'a) automaton \<Rightarrow> ('s states, 'a) automaton" where
  "powerset_automaton \<A> = Automaton
    (Pow (states \<A>))
    (alphabet \<A>)
    {(S1, a, S2) . S1 \<in> Pow (states \<A>) \<and> a \<in> alphabet \<A> \<and> S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions \<A>}}
    {initial_state \<A>}
    {S \<in> Pow (states \<A>) . S \<inter> (accepting_states \<A>) \<noteq> {}}"

lemma powerset_automaton_alphabet: "alphabet (powerset_automaton \<A>) = alphabet \<A>"
  unfolding powerset_automaton_def by auto

theorem powerset_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (powerset_automaton \<A>)"
  using assms unfolding powerset_automaton_def automaton_well_defined_def by auto

lemma powerset_automaton_state_existence:
  assumes "automaton_well_defined \<A>" "S1 \<in> states (powerset_automaton \<A>)" "a \<in> alphabet (powerset_automaton \<A>)"
  shows "\<exists> S2 \<in> states (powerset_automaton \<A>) . (S1, a, S2) \<in> transitions (powerset_automaton \<A>)"
  using assms(2,3) transition_components_well_defined[OF assms(1)] unfolding powerset_automaton_def by auto

text \<open>The powerset automaton is deterministic and complete\<close>
theorem powerset_automaton_deterministic_complete_property:
  assumes "automaton_well_defined \<A>"
  shows "deterministic_complete_property (powerset_automaton \<A>)"
proof -
  have "\<forall> S1 a S2 S2' . (S1, a, S2) \<in> transitions (powerset_automaton \<A>) \<and> (S1, a, S2') \<in> transitions (powerset_automaton \<A>) \<longrightarrow> S2 = S2'" unfolding powerset_automaton_def by simp
  thus ?thesis using powerset_automaton_state_existence[OF assms] unfolding deterministic_complete_property_def by blast
qed

lemma powerset_prun_left:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word"
  shows "\<exists> pRun . pseudo_run_well_defined pRun (powerset_automaton \<A>) {s} word \<and> last prun \<in> last pRun"
using assms(2) proof (induction word arbitrary: prun rule: rev_induct)
  case Nil
  hence "prun = [s] \<and> s \<in> states \<A>" unfolding pseudo_run_well_defined_def by (cases prun) auto
  hence "pseudo_run_well_defined [{s}] (powerset_automaton \<A>) {s} [] \<and> last prun \<in> last [{s}]" unfolding powerset_automaton_def pseudo_run_well_defined_def by auto
  thus ?case by blast
next
  case (snoc a word)
  have "prun \<noteq> []" using snoc.prems unfolding pseudo_run_well_defined_def by auto
  hence prem: "pseudo_run_well_defined (butlast prun @ [last prun]) \<A> s (word @ [a])" using snoc.prems by simp
  have step: "pseudo_run_well_defined (butlast prun) \<A> s word" "(last (butlast prun), a, last prun) \<in> transitions \<A>" using prun_well_defined_snoc[OF prem] by auto
  obtain pRun where pRun: "pseudo_run_well_defined pRun (powerset_automaton \<A>) {s} word" "last (butlast prun) \<in> last pRun" using snoc.IH[OF step(1)] by blast
  have a: "a \<in> alphabet (powerset_automaton \<A>)" using transition_components_well_defined[OF assms(1) step(2), THEN conjunct2, THEN conjunct1] unfolding powerset_automaton_alphabet .
  obtain S2 where S2: "(last pRun, a, S2) \<in> transitions (powerset_automaton \<A>)" using powerset_automaton_state_existence[OF assms(1) last_of_prun_is_state[OF powerset_automaton_well_defined[OF assms(1)] pRun(1)] a] by blast
  hence "last prun \<in> S2" using pRun(2) step(2) unfolding powerset_automaton_def by auto
  thus ?case using prun_well_defined_induction_snoc[OF pRun(1) S2] by auto
qed

lemma powerset_language_left:
  assumes "automaton_well_defined \<A>"
  shows "language_auto \<A> \<subseteq> language_auto (powerset_automaton \<A>)"
proof
  fix word assume "word \<in> language_auto \<A>"
  then obtain run where run: "pseudo_run_well_defined run \<A> (initial_state \<A>) word" "last run \<in> accepting_states \<A>" unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  obtain Run where Run: "pseudo_run_well_defined Run (powerset_automaton \<A>) {initial_state \<A>} word" "last run \<in> last Run" using powerset_prun_left[OF assms run(1)] by blast
  hence "run_well_defined Run (powerset_automaton \<A>) word" unfolding run_well_defined_def powerset_automaton_def by simp
  moreover have "last Run \<in> accepting_states (powerset_automaton \<A>)" using last_of_prun_is_state[OF powerset_automaton_well_defined[OF assms] Run(1)] run(2) Run(2) unfolding powerset_automaton_def by auto
  ultimately show "word \<in> language_auto (powerset_automaton \<A>)" unfolding language_auto_def run_accepting_def by blast
qed

lemma powerset_prun_right:
  assumes "pseudo_run_well_defined pRun (powerset_automaton \<A>) S word"
  shows "\<forall> s \<in> last pRun . \<exists> prun s' . s' \<in> S \<and> pseudo_run_well_defined prun \<A> s' word \<and> last prun = s"
using assms proof (induction word arbitrary: pRun rule: rev_induct)
  case Nil
  hence "pRun = [S] \<and> S \<in> states (powerset_automaton \<A>)" unfolding pseudo_run_well_defined_def by (cases pRun) auto
  hence "\<forall> s \<in> last pRun . s \<in> S \<and> pseudo_run_well_defined [s] \<A> s []" unfolding powerset_automaton_def pseudo_run_well_defined_def by auto
  thus ?case by fastforce
next
  case (snoc a word)
  have "pRun \<noteq> []" using snoc.prems unfolding pseudo_run_well_defined_def by auto
  hence prem: "pseudo_run_well_defined (butlast pRun @ [last pRun]) (powerset_automaton \<A>) S (word @ [a])" using snoc.prems by simp
  have step: "pseudo_run_well_defined (butlast pRun) (powerset_automaton \<A>) S word" "(last (butlast pRun), a, last pRun) \<in> transitions (powerset_automaton \<A>)" using prun_well_defined_snoc[OF prem] by auto
  {
    fix s' assume "s' \<in> last pRun"
    then obtain s'' where s'': "s'' \<in> last (butlast pRun)" "(s'', a, s') \<in> transitions \<A>" using step(2) unfolding powerset_automaton_def by auto
    obtain prun s''' where prun: "s''' \<in> S" "pseudo_run_well_defined prun \<A> s''' word" "last prun = s''" using snoc.IH[OF step(1), rule_format, OF s''(1)] by blast
    have "\<exists> prun s''' . s''' \<in> S \<and> pseudo_run_well_defined prun \<A> s''' (word @ [a]) \<and> last prun = s'" using prun(1) prun_well_defined_induction_snoc[OF prun(2) s''(2)[folded prun(3)]] by force
  }
  thus ?case by blast
qed

lemma powerset_language_right: "language_auto (powerset_automaton \<A>) \<subseteq> language_auto \<A>"
proof
  fix word assume "word \<in> language_auto (powerset_automaton \<A>)"
  then obtain Run where Run: "pseudo_run_well_defined Run (powerset_automaton \<A>) (initial_state (powerset_automaton \<A>)) word" "last Run \<in> accepting_states (powerset_automaton \<A>)" unfolding language_auto_def run_accepting_def run_well_defined_def by auto
  obtain s where s: "s \<in> last Run" "s \<in> accepting_states \<A>" using Run(2) unfolding powerset_automaton_def by auto
  obtain run s' where run: "s' \<in> initial_state (powerset_automaton \<A>)" "pseudo_run_well_defined run \<A> s' word" "last run = s" using powerset_prun_right[OF Run(1), rule_format, OF s(1)] by blast
  hence "run_well_defined run \<A> word" unfolding run_well_defined_def powerset_automaton_def by auto
  thus "word \<in> language_auto \<A>" using s(2)[folded run(3)] unfolding language_auto_def run_accepting_def by blast
qed

text \<open>Language equivalence of the powerset automaton\<close>
theorem powerset_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "language_auto (powerset_automaton \<A>) = language_auto \<A>"
  using powerset_language_left[OF assms] powerset_language_right[of \<A>] by auto

text \<open>Correctness of the powerset construction\<close>
theorem powerset_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (powerset_automaton \<A>) \<and> deterministic_complete_property (powerset_automaton \<A>) \<and> alphabet (powerset_automaton \<A>) = alphabet \<A> \<and> language_auto (powerset_automaton \<A>) = language_auto \<A>"
  using powerset_automaton_well_defined[OF assms] powerset_automaton_deterministic_complete_property[OF assms] powerset_automaton_alphabet[of \<A>] powerset_automaton_language_correctness[OF assms] by blast

text \<open>Equivalence of the expressive power of automata and deterministic complete automata\<close>
theorem existence_deterministic_complete_automaton_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using existence_soft_iso_automaton_deterministic_complete_language[OF _ _ assms(2), of "powerset_automaton \<A>"] powerset_automaton_correctness[OF assms(1)] by simp

theorem expressive_power_automata_deterministic_complete_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}"
  using existence_deterministic_complete_automaton_same_type[OF _ assms] by blast




text \<open>Finite automata with multiple initial states\<close>
datatype ('s, 'a) multi_initial_automaton = Multi_Initial_Automaton
  (states_multi : "'s states")
  (alphabet_multi : "'a alphabet")
  (transitions_multi : "('s, 'a) transitions")
  (initial_states_multi : "'s states")
  (accepting_states_multi : "'s states") 

text \<open>Well-defined finite automata with multiple initial states\<close>
definition automaton_well_defined_multi :: "('s, 'a) multi_initial_automaton \<Rightarrow> bool" where
  "automaton_well_defined_multi \<A> =
    (finite (states_multi \<A>) \<and>
    finite (alphabet_multi \<A>) \<and>
    initial_states_multi \<A> \<subseteq> states_multi \<A> \<and>
    (\<forall> (s1, a, s2) \<in> transitions_multi \<A> . s1 \<in> states_multi \<A> \<and> a \<in> alphabet_multi \<A> \<and> s2 \<in> states_multi \<A>) \<and>
    accepting_states_multi \<A> \<subseteq> states_multi \<A>)"

lemma transition_components_well_defined_multi:
  assumes "automaton_well_defined_multi \<A>" "(s1, a, s2) \<in> transitions_multi \<A>"
  shows "s1 \<in> states_multi \<A> \<and> a \<in> alphabet_multi \<A> \<and> s2 \<in> states_multi \<A>"
  using assms unfolding automaton_well_defined_multi_def by fast

text \<open>Well-defined pseudo-runs\<close>
definition pseudo_run_well_defined_multi :: "'s run \<Rightarrow> ('s, 'a) multi_initial_automaton \<Rightarrow> 's state \<Rightarrow> 'a word \<Rightarrow> bool" where
  "pseudo_run_well_defined_multi prun \<A> s word =
    (length prun = Suc (length word) \<and>
    prun ! 0 = s \<and> s \<in> states_multi \<A> \<and>
    (\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions_multi \<A>))"

theorem well_defined_implies_prun_states_multi:
  assumes "automaton_well_defined_multi \<A>" "pseudo_run_well_defined_multi prun \<A> s word"
  shows "set prun \<subseteq> states_multi \<A>"
proof -
  have props: "length prun = Suc (length word)" "prun ! 0 \<in> states_multi \<A>" "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions_multi \<A>" using assms(2) unfolding pseudo_run_well_defined_multi_def by auto
  have "i < length prun \<longrightarrow> prun ! i \<in> states_multi \<A>" for i using props(1,2) transition_components_well_defined_multi[OF assms(1) props(3)[rule_format], THEN conjunct2, THEN conjunct2] by (cases i) auto
  thus ?thesis unfolding subset_iff in_set_conv_nth by blast
qed

corollary last_of_prun_is_state_multi:
  assumes "automaton_well_defined_multi \<A>" "pseudo_run_well_defined_multi prun \<A> s word"
  shows "last prun \<in> states_multi \<A>"
proof - 
  have "prun \<noteq> []" using assms(2)[unfolded pseudo_run_well_defined_multi_def, THEN conjunct1] by force
  thus ?thesis using well_defined_implies_prun_states_multi[OF assms] by force
qed

theorem well_defined_implies_word_well_defined_multi:
  assumes "automaton_well_defined_multi \<A>" "pseudo_run_well_defined_multi prun \<A> s word"
  shows "word_well_defined word (alphabet_multi \<A>)"
proof -
  have trans: "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions_multi \<A>" using assms(2) unfolding pseudo_run_well_defined_multi_def by blast
  show ?thesis using transition_components_well_defined_multi[OF assms(1) trans[rule_format], THEN conjunct2, THEN conjunct1] unfolding word_well_defined_def subset_iff in_set_conv_nth by blast
qed

text \<open>Extending and decomposing pseudo-runs at the beginning of a word\<close>
lemma prun_well_defined_induction_cons_multi:
  assumes "automaton_well_defined_multi \<A>" "pseudo_run_well_defined_multi prun \<A> state word" "(s, a, state) \<in> transitions_multi \<A>"
  shows "pseudo_run_well_defined_multi (s # prun) \<A> s (a # word)"
proof -
  have props: "length prun = Suc (length word)" "prun ! 0 = state" "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions_multi \<A>" using assms(2) unfolding pseudo_run_well_defined_multi_def by blast+
  have "i < length (a # word) \<longrightarrow> ((s # prun) ! i, (a # word) ! i, (s # prun) ! Suc i) \<in> transitions_multi \<A>" for i using props(3) assms(3)[folded props(2)] by (cases i) auto
  thus ?thesis using props(1) transition_components_well_defined_multi[OF assms(1,3), THEN conjunct1] unfolding pseudo_run_well_defined_multi_def by auto
qed

text \<open>Extending and decomposing pseudo-runs at the end of a word\<close>
lemma prun_well_defined_induction_snoc_multi:
  assumes "pseudo_run_well_defined_multi prun \<A> s' word" "(last prun, a, s) \<in> transitions_multi \<A>"
  shows "pseudo_run_well_defined_multi (prun @ [s]) \<A> s' (word @ [a])"
proof -
  have props: "length prun = Suc (length word)" "prun ! 0 = s'" "s' \<in> states_multi \<A>" "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions_multi \<A>" using assms(1) unfolding pseudo_run_well_defined_multi_def by blast+
  have nonempty: "prun \<noteq> []" using props(1) by auto
  have "\<forall> i < length (word @ [a]) . i < length word \<or> i = length word" by force
  hence "\<forall> i < length (word @ [a]) . ((prun @ [s]) ! i, (word @ [a]) ! i, (prun @ [s]) ! Suc i) \<in> transitions_multi \<A>" using props(1,4) assms(2) last_conv_nth[OF nonempty] unfolding nth_append by auto
  thus ?thesis using props(1-3) unfolding pseudo_run_well_defined_multi_def nth_append by simp
qed

lemma last_transition_multi:
  assumes "pseudo_run_well_defined_multi (prun @ [s]) \<A> s' (word @ [a])"
  shows "(last prun, a, s) \<in> transitions_multi \<A>"
proof -
  have props: "length prun = Suc (length word)" "\<forall> i < length (word @ [a]) . ((prun @ [s]) ! i, (word @ [a]) ! i, (prun @ [s]) ! Suc i) \<in> transitions_multi \<A>" using assms unfolding pseudo_run_well_defined_multi_def by auto
  have nonempty: "prun \<noteq> []" using props(1) by auto
  have equi: "(prun @ [s]) ! length word = last prun" "(word @ [a]) ! length word = a" "(prun @ [s]) ! Suc (length word) = s" using props(1) last_conv_nth[OF nonempty] unfolding nth_append by auto
  show ?thesis using props(2)[rule_format, of "length word", simplified, unfolded equi] .
qed

lemma prun_well_defined_snoc_multi:
  assumes "pseudo_run_well_defined_multi (prun @ [s]) \<A> s' (word @ [a])"
  shows "pseudo_run_well_defined_multi prun \<A> s' word \<and> (last prun, a, s) \<in> transitions_multi \<A>"
proof -
  have props: "length prun = Suc (length word)" "(prun @ [s]) ! 0 = s'" "s' \<in> states_multi \<A>" "\<forall> i < length (word @ [a]) . ((prun @ [s]) ! i, (word @ [a]) ! i, (prun @ [s]) ! Suc i) \<in> transitions_multi \<A>" using assms unfolding pseudo_run_well_defined_multi_def by auto
  have "prun ! 0 = s'" using props(1,2) unfolding nth_append by simp
  moreover have "i < length word \<longrightarrow> (prun ! i, word ! i, prun ! Suc i) \<in> transitions_multi \<A>" for i using props(1) props(4)[rule_format, of i] unfolding nth_append by auto
  ultimately show ?thesis using props(1,3) last_transition_multi[OF assms] unfolding pseudo_run_well_defined_multi_def by blast
qed

proposition prun_well_defined_extension_snoc_multi: "pseudo_run_well_defined_multi (prun @ [s]) \<A> s' (word @ [a]) \<longleftrightarrow> pseudo_run_well_defined_multi prun \<A> s' word \<and> (last prun, a, s) \<in> transitions_multi \<A>"
  using prun_well_defined_snoc_multi[of prun s \<A> s' word a] prun_well_defined_induction_snoc_multi[of prun \<A> s' word a s] by blast

text \<open>A run is a pseudo-run starting in an initial state of the automaton with multiple initial states.\<close>
definition run_well_defined_multi :: "'s run \<Rightarrow> ('s, 'a) multi_initial_automaton \<Rightarrow> 'a word \<Rightarrow> bool" where "run_well_defined_multi run \<A> word = (pseudo_run_well_defined_multi run \<A> (run ! 0) word \<and> (run ! 0) \<in> initial_states_multi \<A>)"

lemma run_well_defined_induction_snoc_multi:
  assumes "run_well_defined_multi run \<A> word" "(last run, a, s) \<in> transitions_multi \<A>"
  shows "run_well_defined_multi (run @ [s]) \<A> (word @ [a])"
proof -
  have props: "pseudo_run_well_defined_multi run \<A> (run ! 0) word" "(run ! 0) \<in> initial_states_multi \<A>" using assms(1) unfolding run_well_defined_multi_def by blast+
  have "run \<noteq> []" using props(1) unfolding pseudo_run_well_defined_multi_def by force
  thus ?thesis using props(2) prun_well_defined_induction_snoc_multi[OF props(1) assms(2)] nth_append[of run "[s]" 0] unfolding run_well_defined_multi_def by simp
qed

lemma run_well_defined_snoc_multi:
  assumes "run_well_defined_multi (run @ [s]) \<A> (word @ [a])"
  shows "run_well_defined_multi run \<A> word \<and> (last run, a, s) \<in> transitions_multi \<A>"
proof -
  have props: "pseudo_run_well_defined_multi (run @ [s]) \<A> ((run @ [s]) ! 0) (word @ [a])" "((run @ [s]) ! 0) \<in> initial_states_multi \<A>" using assms unfolding run_well_defined_multi_def by auto
  have "run \<noteq> []" using props(1) unfolding pseudo_run_well_defined_multi_def by force
  thus ?thesis using props(2) prun_well_defined_snoc_multi[OF props(1)] nth_append[of run "[s]" 0] unfolding run_well_defined_multi_def by auto
qed

corollary run_well_defined_extension_snoc_multi: "run_well_defined_multi (prun @ [s]) \<A> (word @ [a]) \<longleftrightarrow> run_well_defined_multi prun \<A> word \<and> (last prun, a, s) \<in> transitions_multi \<A>"
  using run_well_defined_snoc_multi[of prun s \<A> word a] run_well_defined_induction_snoc_multi[of prun \<A> word a s] by blast

text \<open>An accepting run is a well-defined run ending in an accepting state.\<close>
definition run_accepting_multi :: "'s run \<Rightarrow> ('s, 'a) multi_initial_automaton \<Rightarrow> 'a word \<Rightarrow> bool" where "run_accepting_multi run \<A> word = (run_well_defined_multi run \<A> word \<and> last run \<in> accepting_states_multi \<A>)"

text \<open>The language accepted by a finite automaton with multiple initial states.\<close>
definition language_auto_multi :: "('s, 'a) multi_initial_automaton \<Rightarrow> 'a language" where "language_auto_multi \<A> = {word . \<exists> run . run_accepting_multi run \<A> word}"

text \<open>Words accepted by a well-defined automaton with multiple initial states are well-defined over its alphabet.\<close>
corollary word_in_language_automaton_well_defined_multi:
  assumes "automaton_well_defined_multi \<A>" "word \<in> language_auto_multi \<A>"
  shows "word_well_defined word (alphabet_multi \<A>)"
  using assms(2) well_defined_implies_word_well_defined_multi[OF assms(1), of _ _ word] unfolding language_auto_multi_def run_accepting_multi_def run_well_defined_multi_def by blast

proposition language_automaton_well_defined_multi:
  assumes "automaton_well_defined_multi \<A>"
  shows "language_well_defined (language_auto_multi \<A>) (alphabet_multi \<A>)"
  using assms word_in_language_automaton_well_defined_multi[OF assms] unfolding automaton_well_defined_multi_def language_well_defined_def by fast

text \<open>Embedding finite automata into automata with multiple initial states\<close>
definition automaton_to_multi_initial :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) multi_initial_automaton" where
  "automaton_to_multi_initial \<A> = Multi_Initial_Automaton
    (states \<A>)
    (alphabet \<A>)
    (transitions \<A>)
    {initial_state \<A>}
    (accepting_states \<A>)"

lemma automaton_to_multi_initial_alphabet: "alphabet_multi (automaton_to_multi_initial \<A>) = alphabet \<A>"
  unfolding automaton_to_multi_initial_def by auto

proposition automaton_to_multi_initial_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined_multi (automaton_to_multi_initial \<A>)"
  using assms unfolding automaton_well_defined_multi_def automaton_well_defined_def automaton_to_multi_initial_def by auto

proposition automaton_to_multi_initial_pseudo_run_iff: "pseudo_run_well_defined run \<A> s word \<longleftrightarrow> pseudo_run_well_defined_multi run (automaton_to_multi_initial \<A>) s word"
  unfolding automaton_to_multi_initial_def pseudo_run_well_defined_def pseudo_run_well_defined_multi_def by auto

text \<open>Language preservation of automaton_to_multi_initial\<close>
theorem automaton_to_multi_initial_language_correctness: "language_auto_multi (automaton_to_multi_initial \<A>) = language_auto \<A>"
proof -
  have iff: "run_well_defined_multi run (automaton_to_multi_initial \<A>) word \<longleftrightarrow> run_well_defined run \<A> word" for run word using automaton_to_multi_initial_pseudo_run_iff[of run \<A> "run ! 0" word] unfolding run_well_defined_multi_def run_well_defined_def pseudo_run_well_defined_def automaton_to_multi_initial_def by force
  have "run_accepting_multi run (automaton_to_multi_initial \<A>) word \<longleftrightarrow> run_accepting run \<A> word" for run word using iff[of run word] unfolding run_accepting_multi_def run_accepting_def automaton_to_multi_initial_def by simp
  thus ?thesis unfolding language_auto_multi_def language_auto_def by blast
qed

text \<open>Correctness of the multi-initial transformation\<close>
theorem automaton_to_multi_initial_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined_multi (automaton_to_multi_initial \<A>) \<and> alphabet_multi (automaton_to_multi_initial \<A>) = alphabet \<A> \<and> language_auto_multi (automaton_to_multi_initial \<A>) = language_auto \<A>"
  using automaton_to_multi_initial_automaton_well_defined[OF assms] automaton_to_multi_initial_alphabet[of \<A>] automaton_to_multi_initial_language_correctness[of \<A>] by auto

text \<open>Transformation from multiple initial states to a single initial state\<close>
definition multi_initial_to_automaton :: "('s, 'a) multi_initial_automaton \<Rightarrow> ('s + unit, 'a) automaton" where
  "multi_initial_to_automaton \<A> = Automaton
    ((image Inl (states_multi \<A>)) \<union> {Inr()})
    (alphabet_multi \<A>)
    ((image (\<lambda>(s1, a, s2) . (Inl s1, a, Inl s2)) (transitions_multi \<A>)) \<union> {(Inr(), a, Inl s') | s s' a . s \<in> initial_states_multi \<A> \<and> (s, a, s') \<in> transitions_multi \<A>})
    (Inr())
    (if initial_states_multi \<A> \<inter> accepting_states_multi \<A> \<noteq> {} then {Inr()} \<union> (image Inl (accepting_states_multi \<A>)) else (image Inl (accepting_states_multi \<A>)))"

lemma multi_initial_to_automaton_alphabet: "alphabet (multi_initial_to_automaton \<A>) = alphabet_multi \<A>"
  unfolding multi_initial_to_automaton_def by auto

proposition multi_initial_to_automaton_well_defined:
  assumes "automaton_well_defined_multi \<A>"
  shows "automaton_well_defined (multi_initial_to_automaton \<A>)"
proof -
  let ?\<A> = "multi_initial_to_automaton \<A>"
  have props: "finite (states_multi \<A>)" "finite (alphabet_multi \<A>)" "accepting_states_multi \<A> \<subseteq> states_multi \<A>" using assms unfolding automaton_well_defined_multi_def by blast+
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using props unfolding multi_initial_to_automaton_def by auto
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    hence "(\<exists> t1 t2 . (t1, a, t2) \<in> transitions_multi \<A> \<and> s = Inl t1 \<and> s' = Inl t2) \<or> (\<exists> t1 t2 . t1 \<in> initial_states_multi \<A> \<and> (t1, a, t2) \<in> transitions_multi \<A> \<and> s = Inr() \<and> s' = Inl t2)" unfolding multi_initial_to_automaton_def by auto
    hence "s \<in> states ?\<A>" "a \<in> alphabet ?\<A>" "s' \<in> states ?\<A>" using transition_components_well_defined_multi[OF assms] unfolding multi_initial_to_automaton_def by auto
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

proposition multi_initial_automaton_run_left:
  assumes "run_well_defined_multi run \<A> word"
  shows "run_well_defined (Inr() # map Inl (tl run)) (multi_initial_to_automaton \<A>) word"
proof -
  have props: "length run = Suc (length word)" "run ! 0 \<in> initial_states_multi \<A>" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions_multi \<A>" using assms unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def by blast+
  have len: "length (Inr() # map Inl (tl run)) = Suc (length word)" "length (tl run) = length word" using props(1) by auto
  have "(Inr() # map Inl (tl run)) ! 0 = initial_state (multi_initial_to_automaton \<A>)" "initial_state (multi_initial_to_automaton \<A>) \<in> states (multi_initial_to_automaton \<A>)" unfolding multi_initial_to_automaton_def by auto
  moreover {
    fix i assume assm: "i < length word"
    have "((Inr() # map Inl (tl run)) ! i, word ! i, (Inr() # map Inl (tl run)) ! Suc i) \<in> transitions (multi_initial_to_automaton \<A>)"
    proof (cases i)
      case 0
      hence "(run ! 0, word ! 0, run ! Suc 0) \<in> transitions_multi \<A>" using props(3)[rule_format, OF assm] by simp
      hence "(Inr(), word ! 0, Inl (run ! Suc 0)) \<in> transitions (multi_initial_to_automaton \<A>)" using props(2) unfolding multi_initial_to_automaton_def by auto
      thus ?thesis using assm[folded len(2)] 0 by (cases run) auto
    next
      case (Suc n)
      have "(Inl (run ! i), word ! i, Inl (run ! Suc i)) \<in> transitions (multi_initial_to_automaton \<A>)" using props(3)[rule_format, OF assm] unfolding multi_initial_to_automaton_def by force
      thus ?thesis using assm[folded len(2), unfolded Suc] nth_tl[of _ run] unfolding Suc by force
    qed
  }
  ultimately show ?thesis using len(1) unfolding run_well_defined_def pseudo_run_well_defined_def by auto
qed

lemma multi_initial_automaton_language_left: "language_auto_multi \<A> \<subseteq> language_auto (multi_initial_to_automaton \<A>)"
proof
  fix word assume "word \<in> language_auto_multi \<A>"
  then obtain run where run: "run_well_defined_multi run \<A> word" "last run \<in> accepting_states_multi \<A>" unfolding language_auto_multi_def run_accepting_multi_def by blast 
  have len: "length run = Suc (length word)" using run(1) unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def by auto
  have "last (Inr() # map Inl (tl run)) \<in> accepting_states (multi_initial_to_automaton \<A>)"
  proof (cases "length run = Suc 0")
    case True
    hence "last run \<in> initial_states_multi \<A>" using run(1) unfolding run_well_defined_multi_def by (cases run) auto
    thus ?thesis using run(2) True unfolding multi_initial_to_automaton_def by (cases run) auto
  next
    case False
    hence nonempty: "tl run \<noteq> []" using len by (cases run) auto
    hence "last (Inr() # map Inl (tl run)) = Inl (last run)" using last_map[OF nonempty, of Inl] by (cases run) auto
    thus ?thesis using run(2) unfolding multi_initial_to_automaton_def by auto
  qed
  thus "word \<in> language_auto (multi_initial_to_automaton \<A>)" using multi_initial_automaton_run_left[OF run(1)] unfolding language_auto_def run_accepting_def by blast
qed

proposition multi_initial_automaton_run_right:
  assumes "automaton_well_defined_multi \<A>" "run_well_defined run (multi_initial_to_automaton \<A>) (word @ [a])"
  shows "\<exists> run' . run_well_defined_multi run' \<A> (word @ [a]) \<and> Inl (last run') = last run"
using assms(2) proof (induction word arbitrary: run a rule: rev_induct)
  case Nil
  hence props: "run ! 0 = Inr()" "(run ! 0, a, run ! Suc 0) \<in> transitions (multi_initial_to_automaton \<A>)" "length run = Suc (Suc 0)" unfolding run_well_defined_def pseudo_run_well_defined_def multi_initial_to_automaton_def by force+
  obtain s s' where s: "s \<in> initial_states_multi \<A>" "(s, a, s') \<in> transitions_multi \<A>" "run ! Suc 0 = Inl s'" using props(2)[unfolded props(1)] unfolding multi_initial_to_automaton_def by auto
  have "run_well_defined_multi [s, s'] \<A> [a]" using s(1,2) transition_components_well_defined_multi[OF assms(1) s(2), THEN conjunct1] unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def by force
  moreover have "last run = Inl s'" using props(3) s(3) by (cases run; cases "tl run") auto
  ultimately show ?case by auto
next
  case (snoc a' word)
  have "run \<noteq> []" using snoc.prems unfolding run_well_defined_def pseudo_run_well_defined_def by force
  hence prem: "pseudo_run_well_defined (butlast run @ [last run]) (multi_initial_to_automaton \<A>) (initial_state (multi_initial_to_automaton \<A>)) ((word @ [a']) @ [a])" using snoc.prems unfolding run_well_defined_def by simp
  have step: "run_well_defined (butlast run) (multi_initial_to_automaton \<A>) (word @ [a'])" "(last (butlast run), a, last run) \<in> transitions (multi_initial_to_automaton \<A>)" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by auto
  obtain run' where run': "run_well_defined_multi run' \<A> (word @ [a'])" "Inl (last run') = last (butlast run)" using snoc.IH[OF step(1)] by blast
  obtain s' where s': "Inl s' = last run" "(last run', a, s') \<in> transitions_multi \<A>" using step(2)[folded run'(2)] unfolding multi_initial_to_automaton_def by auto
  have "Inl (last (run' @ [s'])) = last run" using s'(1) by simp
  thus ?case using run_well_defined_induction_snoc_multi[OF run'(1) s'(2)] by blast
qed

lemma multi_initial_automaton_language_right:
  assumes "automaton_well_defined_multi \<A>"
  shows "language_auto (multi_initial_to_automaton \<A>) \<subseteq> language_auto_multi \<A>"
proof
  fix word assume "word \<in> language_auto (multi_initial_to_automaton \<A>)"
  then obtain run where run: "run_well_defined run (multi_initial_to_automaton \<A>) word" "last run \<in> accepting_states (multi_initial_to_automaton \<A>)" unfolding language_auto_def run_accepting_def by blast
  show "word \<in> language_auto_multi \<A>"
  proof (cases word)
    case Nil
    hence "length run = Suc 0" "run ! 0 = Inr()" using run(1) unfolding run_well_defined_def pseudo_run_well_defined_def multi_initial_to_automaton_def by simp+
    hence "run = [Inr()]" by (cases run) auto
    hence "initial_states_multi \<A> \<inter> accepting_states_multi \<A> \<noteq> {}" using run(2) unfolding multi_initial_to_automaton_def by force
    then obtain s where s: "s \<in> initial_states_multi \<A>" "s \<in> accepting_states_multi \<A>" by auto
    have "s \<in> states_multi \<A>" using assms s(1) unfolding automaton_well_defined_multi_def by fast
    hence "run_well_defined_multi [s] \<A> []" using s(1) unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def by auto
    thus ?thesis using Nil s(2) unfolding run_accepting_multi_def language_auto_multi_def by auto
  next
    case (Cons a word')
    hence nonempty: "word \<noteq> []" by blast
    hence prem: "run_well_defined run (multi_initial_to_automaton \<A>) (butlast word @ [last word])" using run(1) by simp
    obtain run' where run': "run_well_defined_multi run' \<A> (butlast word @ [last word])" "Inl (last run') = last run" using multi_initial_automaton_run_right[OF assms prem] by blast
    have imp: "Inl (last run') \<in> accepting_states (multi_initial_to_automaton \<A>) \<longrightarrow> (last run') \<in> accepting_states_multi \<A>" unfolding multi_initial_to_automaton_def by auto
    have "run_well_defined_multi run' \<A> word" using run'(1) nonempty by simp
    thus ?thesis using imp[rule_format, OF run(2)[folded run'(2)]] unfolding run_accepting_multi_def language_auto_multi_def by blast
  qed
qed

text \<open>Language equivalence of the multi-initial transformation\<close>
theorem multi_initial_to_automaton_language_correctness:
  assumes "automaton_well_defined_multi \<A>"
  shows "language_auto (multi_initial_to_automaton \<A>) = language_auto_multi \<A>"
  using multi_initial_automaton_language_left[of \<A>] multi_initial_automaton_language_right[OF assms] by auto

text \<open>Correctness of the multi-initial transformation\<close>
theorem multi_initial_to_automaton_correctness:
  assumes "automaton_well_defined_multi \<A>"
  shows "automaton_well_defined (multi_initial_to_automaton \<A>) \<and> alphabet (multi_initial_to_automaton \<A>) = alphabet_multi \<A> \<and> language_auto (multi_initial_to_automaton \<A>) = language_auto_multi \<A>"
  using multi_initial_to_automaton_well_defined[OF assms] multi_initial_to_automaton_alphabet[of \<A>] multi_initial_to_automaton_language_correctness[OF assms] by fast

text \<open>Equivalence of the expressive power of automata and automata with multiple initial states\<close>
theorem existence_automaton_from_multi_initial_same_type:
  assumes "automaton_well_defined_multi (\<A> :: ('t, 'a) multi_initial_automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet_multi \<A> \<and> language_auto \<A>' = language_auto_multi \<A>"  
  using existence_soft_iso_automaton_language[OF _ assms(2), of "multi_initial_to_automaton \<A>"] multi_initial_to_automaton_correctness[OF assms(1)] by simp  

theorem expressive_power_automata_multi_initial_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (\<A> :: ('s, 'a) multi_initial_automaton) . automaton_well_defined_multi \<A> \<and> alphabet_multi \<A> = \<Sigma> \<and> language_auto_multi \<A> = L}"
  using existence_automaton_from_multi_initial_same_type[OF _ assms] automaton_to_multi_initial_correctness by fastforce




text \<open>Powerset construction for automata with multiple initial states\<close>
definition powerset_automaton_multi :: "('s, 'a) multi_initial_automaton \<Rightarrow> ('s states, 'a) automaton" where
  "powerset_automaton_multi \<A> = Automaton
    (Pow (states_multi \<A>))
    (alphabet_multi \<A>)
    {(S1, a, S2) . S1 \<in> Pow (states_multi \<A>) \<and> a \<in> alphabet_multi \<A> \<and> S2 = {s2 . \<exists> s1 \<in> S1 . (s1, a, s2) \<in> transitions_multi \<A>}}
    {s . s \<in> initial_states_multi \<A>}
    {S \<in> Pow (states_multi \<A>) . S \<inter> (accepting_states_multi \<A>) \<noteq> {}}"

lemma powerset_automaton_alphabet_multi: "alphabet (powerset_automaton_multi \<A>) = alphabet_multi \<A>"
  unfolding powerset_automaton_multi_def by auto

theorem powerset_automaton_well_defined_multi:
  assumes "automaton_well_defined_multi \<A>"
  shows "automaton_well_defined (powerset_automaton_multi \<A>)"
  using assms unfolding powerset_automaton_multi_def automaton_well_defined_def automaton_well_defined_multi_def by auto

lemma powerset_automaton_state_existence_multi:
  assumes "automaton_well_defined_multi \<A>" "S1 \<in> states (powerset_automaton_multi \<A>)" "a \<in> alphabet (powerset_automaton_multi \<A>)"
  shows "\<exists> S2 \<in> states (powerset_automaton_multi \<A>) . (S1, a, S2) \<in> transitions (powerset_automaton_multi \<A>)"
  using assms(2,3) transition_components_well_defined_multi[OF assms(1)] unfolding powerset_automaton_multi_def by force

text \<open>The powerset automaton for multiple initial states is deterministic and complete\<close>
theorem powerset_automaton_deterministic_complete_property_multi:
  assumes "automaton_well_defined_multi \<A>"
  shows "deterministic_complete_property (powerset_automaton_multi \<A>)"
proof -
  have "\<forall> S1 a S2 S2' . (S1, a, S2) \<in> transitions (powerset_automaton_multi \<A>) \<and> (S1, a, S2') \<in> transitions (powerset_automaton_multi \<A>) \<longrightarrow> S2 = S2'" unfolding powerset_automaton_multi_def by force
  thus ?thesis using powerset_automaton_state_existence_multi[OF assms] unfolding deterministic_complete_property_def by blast
qed

lemma powerset_prun_left_multi:
  assumes "automaton_well_defined_multi \<A>" "pseudo_run_well_defined_multi prun \<A> s word" "S \<in> states (powerset_automaton_multi \<A>)" "s \<in> S"
  shows "\<exists> pRun . pseudo_run_well_defined pRun (powerset_automaton_multi \<A>) S word \<and> last prun \<in> last pRun"
using assms(2) proof (induction word arbitrary: prun rule: rev_induct)
  case Nil
  hence "prun = [s]" unfolding pseudo_run_well_defined_multi_def by (cases prun) auto
  hence "pseudo_run_well_defined [S] (powerset_automaton_multi \<A>) S [] \<and> last prun \<in> last [S]" using assms(3,4) unfolding powerset_automaton_multi_def pseudo_run_well_defined_def by auto
  thus ?case by blast
next
  case (snoc a word)
  have "prun \<noteq> []" using snoc.prems unfolding pseudo_run_well_defined_multi_def by auto
  hence prem: "pseudo_run_well_defined_multi (butlast prun @ [last prun]) \<A> s (word @ [a])" using snoc.prems by simp
  have step: "pseudo_run_well_defined_multi (butlast prun) \<A> s word" "(last (butlast prun), a, last prun) \<in> transitions_multi \<A>" using prun_well_defined_snoc_multi[OF prem] by auto
  obtain pRun where pRun: "pseudo_run_well_defined pRun (powerset_automaton_multi \<A>) S word" "last (butlast prun) \<in> last pRun" using snoc.IH[OF step(1)] by blast
  have a: "a \<in> alphabet (powerset_automaton_multi \<A>)" using transition_components_well_defined_multi[OF assms(1) step(2), THEN conjunct2, THEN conjunct1] unfolding powerset_automaton_alphabet_multi .
  obtain S2 where S2: "(last pRun, a, S2) \<in> transitions (powerset_automaton_multi \<A>)" using powerset_automaton_state_existence_multi[OF assms(1) last_of_prun_is_state[OF powerset_automaton_well_defined_multi[OF assms(1)] pRun(1)] a] by blast
  hence "last prun \<in> S2" using pRun(2) step(2) unfolding powerset_automaton_multi_def by auto
  thus ?case using prun_well_defined_induction_snoc[OF pRun(1) S2] by auto
qed

lemma powerset_language_left_multi:
  assumes "automaton_well_defined_multi \<A>"
  shows "language_auto_multi \<A> \<subseteq> language_auto (powerset_automaton_multi \<A>)"
proof
  fix word assume "word \<in> language_auto_multi \<A>"
  then obtain run where run: "pseudo_run_well_defined_multi run \<A> (run ! 0) word" "run ! 0 \<in> initial_states_multi \<A>" "last run \<in> accepting_states_multi \<A>" unfolding language_auto_multi_def run_accepting_multi_def run_well_defined_multi_def by blast
  have init: "initial_states_multi \<A> \<in> states (powerset_automaton_multi \<A>)" using assms unfolding powerset_automaton_multi_def automaton_well_defined_multi_def by auto
  obtain Run where Run: "pseudo_run_well_defined Run (powerset_automaton_multi \<A>) (initial_states_multi \<A>) word" "last run \<in> last Run" using powerset_prun_left_multi[OF assms run(1) init run(2)] by blast
  hence "run_well_defined Run (powerset_automaton_multi \<A>) word" unfolding run_well_defined_def powerset_automaton_multi_def by auto
  moreover have "last Run \<in> accepting_states (powerset_automaton_multi \<A>)" using last_of_prun_is_state[OF powerset_automaton_well_defined_multi[OF assms] Run(1)] run(3) Run(2) unfolding powerset_automaton_multi_def by auto
  ultimately show "word \<in> language_auto (powerset_automaton_multi \<A>)" unfolding language_auto_def run_accepting_def by blast
qed

lemma powerset_prun_right_multi:
  assumes "pseudo_run_well_defined pRun (powerset_automaton_multi \<A>) S word"
  shows "\<forall> s \<in> last pRun . \<exists> prun s' . s' \<in> S \<and> pseudo_run_well_defined_multi prun \<A> s' word \<and> last prun = s"
using assms proof (induction word arbitrary: pRun rule: rev_induct)
  case Nil
  hence "pRun = [S] \<and> S \<in> states (powerset_automaton_multi \<A>)" unfolding pseudo_run_well_defined_def by (cases pRun) auto
  hence "\<forall> s \<in> last pRun . s \<in> S \<and> pseudo_run_well_defined_multi [s] \<A> s []" unfolding powerset_automaton_multi_def pseudo_run_well_defined_multi_def by auto
  thus ?case by fastforce
next
  case (snoc a word)
  have "pRun \<noteq> []" using snoc.prems unfolding pseudo_run_well_defined_def by auto
  hence prem: "pseudo_run_well_defined (butlast pRun @ [last pRun]) (powerset_automaton_multi \<A>) S (word @ [a])" using snoc.prems by simp
  have step: "pseudo_run_well_defined (butlast pRun) (powerset_automaton_multi \<A>) S word" "(last (butlast pRun), a, last pRun) \<in> transitions (powerset_automaton_multi \<A>)" using prun_well_defined_snoc[OF prem] by auto
  {
    fix s' assume "s' \<in> last pRun"
    then obtain s'' where s'': "s'' \<in> last (butlast pRun)" "(s'', a, s') \<in> transitions_multi \<A>" using step(2) unfolding powerset_automaton_multi_def by auto
    obtain prun s''' where prun: "s''' \<in> S" "pseudo_run_well_defined_multi prun \<A> s''' word" "last prun = s''" using snoc.IH[OF step(1), rule_format, OF s''(1)] by blast
    have "\<exists> prun s''' . s''' \<in> S \<and> pseudo_run_well_defined_multi prun \<A> s''' (word @ [a]) \<and> last prun = s'" using prun(1) prun_well_defined_induction_snoc_multi[OF prun(2) s''(2)[folded prun(3)]] by force
  }
  thus ?case by blast
qed

lemma powerset_language_right_multi: "language_auto (powerset_automaton_multi \<A>) \<subseteq> language_auto_multi \<A>"
proof
  fix word assume "word \<in> language_auto (powerset_automaton_multi \<A>)"
  then obtain Run where Run: "pseudo_run_well_defined Run (powerset_automaton_multi \<A>) (initial_state (powerset_automaton_multi \<A>)) word" "last Run \<in> accepting_states (powerset_automaton_multi \<A>)" unfolding language_auto_def run_accepting_def run_well_defined_def by auto
  obtain s where s: "s \<in> last Run" "s \<in> accepting_states_multi \<A>" using Run(2) unfolding powerset_automaton_multi_def by auto
  obtain run s' where run: "s' \<in> initial_state (powerset_automaton_multi \<A>)" "pseudo_run_well_defined_multi run \<A> s' word" "last run = s" using powerset_prun_right_multi[OF Run(1), rule_format, OF s(1)] by blast
  hence "run_well_defined_multi run \<A> word" unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def powerset_automaton_multi_def by force
  thus "word \<in> language_auto_multi \<A>" using s(2)[folded run(3)] unfolding language_auto_multi_def run_accepting_multi_def by blast
qed

text \<open>Language equivalence of the powerset automaton for multiple initial states\<close>
theorem powerset_automaton_language_correctness_multi:
  assumes "automaton_well_defined_multi \<A>"
  shows "language_auto (powerset_automaton_multi \<A>) = language_auto_multi \<A>"
  using powerset_language_left_multi[OF assms] powerset_language_right_multi[of \<A>] by auto

text \<open>Correctness of the powerset construction for multiple initial states\<close>
theorem powerset_automaton_correctness_multi:
  assumes "automaton_well_defined_multi \<A>"
  shows "automaton_well_defined (powerset_automaton_multi \<A>) \<and> deterministic_complete_property (powerset_automaton_multi \<A>) \<and> alphabet (powerset_automaton_multi \<A>) = alphabet_multi \<A> \<and> language_auto (powerset_automaton_multi \<A>) = language_auto_multi \<A>"
  using powerset_automaton_well_defined_multi[OF assms] powerset_automaton_deterministic_complete_property_multi[OF assms] powerset_automaton_alphabet_multi[of \<A>] powerset_automaton_language_correctness_multi[OF assms] by blast

theorem existence_deterministic_complete_automaton_from_powerset_multi_same_type:
  assumes "automaton_well_defined_multi (\<A> :: ('t, 'a) multi_initial_automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton. automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet_multi \<A> \<and> language_auto \<A>' = language_auto_multi \<A>"
  using existence_deterministic_complete_automaton_same_type[OF _ assms(2), of "powerset_automaton_multi \<A>"] powerset_automaton_correctness_multi[OF assms(1)] by auto

end