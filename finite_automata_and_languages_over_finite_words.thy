theory finite_automata_and_languages_over_finite_words

imports Main

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Basic types for words and languages\<close>
type_synonym 'a symbol = "'a"
type_synonym 'a alphabet = "'a symbol set"
type_synonym 'a word = "'a symbol list" 
type_synonym 'a language = "'a word set"

text \<open>Well-defined words and languages\<close>
definition word_well_defined :: "'a word \<Rightarrow> 'a alphabet \<Rightarrow> bool" where "word_well_defined word \<Sigma> = (set word \<subseteq> \<Sigma>)"

definition language_well_defined :: "'a language \<Rightarrow> 'a alphabet \<Rightarrow> bool" where "language_well_defined L \<Sigma> = (finite \<Sigma> \<and> (\<forall> word \<in> L . word_well_defined word \<Sigma>))"

text \<open>The language of all finite words over an alphabet\<close>
definition sigma_star :: "'a alphabet \<Rightarrow> 'a language" where "sigma_star \<Sigma> = {word . word_well_defined word \<Sigma>}"

proposition sigma_star_well_defined_iff: "language_well_defined (sigma_star \<Sigma>) \<Sigma> \<longleftrightarrow> finite \<Sigma>"
  unfolding language_well_defined_def sigma_star_def by blast

proposition language_well_defined_iff: 
  assumes "finite \<Sigma>"
  shows "L \<subseteq> sigma_star \<Sigma> \<longleftrightarrow> language_well_defined L \<Sigma>"
  using assms unfolding sigma_star_def language_well_defined_def by blast

text \<open>Complementation of languages relative to an alphabet\<close>
definition complement_language :: "'a alphabet \<Rightarrow> 'a language \<Rightarrow> 'a language" where "complement_language \<Sigma> L = sigma_star \<Sigma> - L"

proposition complement_language_well_defined_iff: "language_well_defined (complement_language \<Sigma> L) \<Sigma> \<longleftrightarrow> finite \<Sigma>"
  using sigma_star_well_defined_iff[of \<Sigma>] unfolding language_well_defined_def complement_language_def by blast

proposition complement_language_well_defined_not_implies_language_well_defined:
  assumes "infinite (UNIV :: 'a alphabet)"
  shows "\<exists> (L :: 'a language) (\<Sigma> :: 'a alphabet) . language_well_defined (complement_language \<Sigma> L) \<Sigma> \<and> \<not> language_well_defined L \<Sigma>"
proof -
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  obtain b :: "'a symbol" where "a \<noteq> b" using infinite_imp_nonempty[OF infinite_remove[OF assms(1), of a], folded ex_in_conv] by fast
  hence "\<not> language_well_defined {[a]} {b}" unfolding language_well_defined_def word_well_defined_def by simp
  thus ?thesis using complement_language_well_defined_iff[of "{b}" "{[a]}", simplified] by blast
qed

theorem complement_language_involution: 
  assumes "language_well_defined L \<Sigma>"
  shows "complement_language \<Sigma> (complement_language \<Sigma> L) = L"
  using assms unfolding language_well_defined_def complement_language_def sigma_star_def by blast

proposition word_complement_language_iff:
  assumes "word_well_defined word \<Sigma>"
  shows "word \<in> L \<longleftrightarrow> word \<notin> complement_language \<Sigma> L"
  using assms unfolding complement_language_def sigma_star_def by blast

text \<open>Well-definedness under union and intersection\<close>
proposition intersection_language_well_defined:
  assumes "language_well_defined L1 \<Sigma>1" "language_well_defined L2 \<Sigma>2"
  shows "language_well_defined (L1 \<inter> L2) (\<Sigma>1 \<inter> \<Sigma>2)"
  using assms unfolding language_well_defined_def word_well_defined_def by fast

proposition union_language_well_defined:
  assumes "language_well_defined L1 \<Sigma>1" "language_well_defined L2 \<Sigma>2"
  shows "language_well_defined (L1 \<union> L2) (\<Sigma>1 \<union> \<Sigma>2)"
  using assms unfolding language_well_defined_def word_well_defined_def by fast

text \<open>Language equivalence can be characterized using complementation.\<close>
theorem equivalence_of_languages:
  assumes "language_well_defined L2 \<Sigma>"
  shows "L1 = L2 \<longleftrightarrow> L1 \<union> complement_language \<Sigma> L2 = sigma_star \<Sigma> \<and> L1 \<inter> complement_language \<Sigma> L2 = {}"
  using assms[folded language_well_defined_iff[OF assms[unfolded language_well_defined_def, THEN conjunct1], of L2]] unfolding complement_language_def by auto




text \<open>Basic types for finite automata\<close>
type_synonym 's state = "'s"
type_synonym 's states = "'s state set"
type_synonym ('s, 'a) transition = "('s state \<times> 'a symbol \<times> 's state)"
type_synonym ('s, 'a) transitions = "('s, 'a) transition set"
type_synonym 's run = "'s state list"

text \<open>Finite automata\<close>
datatype ('s, 'a) automaton = Automaton
  (states : "'s states")
  (alphabet : "'a alphabet")
  (transitions : "('s, 'a) transitions")
  (initial_state : "'s state")
  (accepting_states : "'s states")

text \<open>Well-defined finite automata\<close>
definition automaton_well_defined :: "('s, 'a) automaton \<Rightarrow> bool" where
  "automaton_well_defined \<A> =
    (finite (states \<A>) \<and>
    finite (alphabet \<A>) \<and>
    initial_state \<A> \<in> states \<A> \<and>
    (\<forall> (s1, a, s2) \<in> transitions \<A> . s1 \<in> states \<A> \<and> a \<in> alphabet \<A> \<and> s2 \<in> states \<A>) \<and>
    accepting_states \<A> \<subseteq> states \<A>)"

proposition finite_accepting_states_and_transitions:
  assumes "automaton_well_defined \<A>"
  shows "finite (accepting_states \<A>) \<and> finite (transitions \<A>)"
proof -
  have props: "finite (states \<A>)" "transitions \<A> \<subseteq> states \<A> \<times> alphabet \<A> \<times> states \<A>" "finite (states \<A> \<times> alphabet \<A> \<times> states \<A>)" "accepting_states \<A> \<subseteq> states \<A>" using assms unfolding automaton_well_defined_def by auto
  show ?thesis using finite_subset[OF props(4,1)] finite_subset[OF props(2,3)] by blast
qed

lemma well_defined_automaton_has_at_least_one_state:
  assumes "automaton_well_defined \<A>"
  shows "0 < card (states \<A>)"
  using assms card_gt_0_iff[of "states \<A>"] unfolding automaton_well_defined_def by blast

proposition one_state_implies_initial_state:
  assumes "automaton_well_defined \<A>" "card (states \<A>) = 1"
  shows "states \<A> = {initial_state \<A>}"
  using assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct1] card_1_singletonE[OF assms(2)] by force

lemma transition_components_well_defined:
  assumes "automaton_well_defined \<A>" "(s1, a, s2) \<in> transitions \<A>"
  shows "s1 \<in> states \<A> \<and> a \<in> alphabet \<A> \<and> s2 \<in> states \<A>"
  using assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF assms(2)] by fast

text \<open>Deterministic and complete finite automata\<close>
definition deterministic_complete_property :: "('s, 'a) automaton \<Rightarrow> bool" where "deterministic_complete_property \<A> = (\<forall> s1 \<in> states \<A> . \<forall> a \<in> alphabet \<A> . \<exists>! s2 \<in> states \<A> . (s1, a, s2) \<in> transitions \<A>)"

text \<open>Well-defined pseudo-runs\<close>
definition pseudo_run_well_defined :: "'s run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> 'a word \<Rightarrow> bool" where
  "pseudo_run_well_defined prun \<A> s word =
    (length prun = Suc (length word) \<and>
    prun ! 0 = s \<and> s \<in> states \<A> \<and>
    (\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>))"

theorem well_defined_implies_prun_states:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word"
  shows "set prun \<subseteq> states \<A>"
proof -
  have props: "length prun = Suc (length word)" "prun ! 0 \<in> states \<A>" "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>" using assms(2) unfolding pseudo_run_well_defined_def by auto
  have "i < length prun \<longrightarrow> prun ! i \<in> states \<A>" for i using props(1,2) transition_components_well_defined[OF assms(1) props(3)[rule_format], THEN conjunct2, THEN conjunct2] by (cases i) auto
  thus ?thesis unfolding subset_iff in_set_conv_nth by blast
qed

corollary last_of_prun_is_state:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word"
  shows "last prun \<in> states \<A>"
proof - 
  have "prun \<noteq> []" using assms(2)[unfolded pseudo_run_well_defined_def, THEN conjunct1] by auto
  thus ?thesis using well_defined_implies_prun_states[OF assms] by force
qed

theorem well_defined_implies_word_well_defined:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word"
  shows "word_well_defined word (alphabet \<A>)"
proof -
  have trans: "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>" using assms(2) unfolding pseudo_run_well_defined_def by blast
  show ?thesis using transition_components_well_defined[OF assms(1) trans[rule_format], THEN conjunct2, THEN conjunct1] unfolding word_well_defined_def subset_iff in_set_conv_nth by blast
qed

text \<open>Extending and decomposing pseudo-runs at the beginning of a word\<close>
lemma prun_well_defined_induction_cons:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s' word" "(s, a, s') \<in> transitions \<A>"
  shows "pseudo_run_well_defined (s # prun) \<A> s (a # word)"
proof -
  have props: "length prun = Suc (length word)" "prun ! 0 = s'" "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>" using assms(2) unfolding pseudo_run_well_defined_def by blast+
  have "i < length (a # word) \<longrightarrow> ((s # prun) ! i, (a # word) ! i, (s # prun) ! Suc i) \<in> transitions \<A>" for i using props(3) assms(3)[folded props(2)] by (cases i) auto
  thus ?thesis using props(1) transition_components_well_defined[OF assms(1,3), THEN conjunct1] unfolding pseudo_run_well_defined_def by auto
qed

lemma prun_well_defined_cons:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined (s # prun) \<A> s (a # word)"
  shows "pseudo_run_well_defined prun \<A> (prun ! 0) word \<and> (s, a, prun ! 0) \<in> transitions \<A>"
proof -
  have props: "length prun = Suc (length word)" "\<forall> i < length (a # word) . ((s # prun) ! i, (a # word) ! i, (s # prun) ! Suc i) \<in> transitions \<A>" using assms(2) unfolding pseudo_run_well_defined_def by auto
  have "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>" using props(2) by force
  thus ?thesis using props(1) transition_components_well_defined[OF assms(1) props(2)[rule_format, of 0, simplified], THEN conjunct2, THEN conjunct2] props(2)[rule_format, of 0, simplified] unfolding pseudo_run_well_defined_def by auto
qed

proposition prun_well_defined_extension_cons:
  assumes "automaton_well_defined \<A>"
  shows "pseudo_run_well_defined (s # prun) \<A> s (a # word) \<longleftrightarrow> pseudo_run_well_defined prun \<A> (prun ! 0) word \<and> (s, a, (prun ! 0)) \<in> transitions \<A>"
  using prun_well_defined_cons[OF assms, of s prun a word] prun_well_defined_induction_cons[OF assms, of prun "prun ! 0" word s a] by blast

text \<open>Extending and decomposing pseudo-runs at the end of a word\<close>
lemma prun_well_defined_induction_snoc:
  assumes "pseudo_run_well_defined prun \<A> s' word" "(last prun, a, s) \<in> transitions \<A>"
  shows "pseudo_run_well_defined (prun @ [s]) \<A> s' (word @ [a])"
proof -
  have props: "length prun = Suc (length word)" "prun ! 0 = s'" "s' \<in> states \<A>" "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>" using assms(1) unfolding pseudo_run_well_defined_def by blast+
  have nonempty: "prun \<noteq> []" using props(1) by auto
  have "\<forall> i < length (word @ [a]) . i < length word \<or> i = length word" by force
  hence "\<forall> i < length (word @ [a]) . ((prun @ [s]) ! i, (word @ [a]) ! i, (prun @ [s]) ! Suc i) \<in> transitions \<A>" using props(1,4) assms(2) last_conv_nth[OF nonempty] unfolding nth_append by auto
  thus ?thesis using props(1-3) unfolding pseudo_run_well_defined_def nth_append by simp
qed

lemma last_transition:
  assumes "pseudo_run_well_defined (prun @ [s]) \<A> s' (word @ [a])"
  shows "(last prun, a, s) \<in> transitions \<A>"
proof -
  have props: "length prun = Suc (length word)" "\<forall> i < length (word @ [a]) . ((prun @ [s]) ! i, (word @ [a]) ! i, (prun @ [s]) ! Suc i) \<in> transitions \<A>" using assms unfolding pseudo_run_well_defined_def by auto
  have nonempty: "prun \<noteq> []" using props(1) by auto
  have equi: "(prun @ [s]) ! length word = last prun" "(word @ [a]) ! length word = a" "(prun @ [s]) ! Suc (length word) = s" using props(1) last_conv_nth[OF nonempty] unfolding nth_append by auto
  show ?thesis using props(2)[rule_format, of "length word", simplified, unfolded equi] .
qed

lemma prun_well_defined_snoc:
  assumes "pseudo_run_well_defined (prun @ [s]) \<A> s' (word @ [a])"
  shows "pseudo_run_well_defined prun \<A> s' word \<and> (last prun, a, s) \<in> transitions \<A>"
proof -
  have props: "length prun = Suc (length word)" "(prun @ [s]) ! 0 = s'" "s' \<in> states \<A>" "\<forall> i < length (word @ [a]) . ((prun @ [s]) ! i, (word @ [a]) ! i, (prun @ [s]) ! Suc i) \<in> transitions \<A>" using assms unfolding pseudo_run_well_defined_def by auto
  have "prun ! 0 = s'" using props(1,2) unfolding nth_append by simp
  moreover have "i < length word \<longrightarrow> (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>" for i using props(1) props(4)[rule_format, of i] unfolding nth_append by auto
  ultimately show ?thesis using props(1,3) last_transition[OF assms] unfolding pseudo_run_well_defined_def by blast
qed

proposition prun_well_defined_extension_snoc: "pseudo_run_well_defined (prun @ [s]) \<A> s' (word @ [a]) \<longleftrightarrow> pseudo_run_well_defined prun \<A> s' word \<and> (last prun, a, s) \<in> transitions \<A>"
  using prun_well_defined_snoc[of prun s \<A> s' word a] prun_well_defined_induction_snoc[of prun \<A> s' word a s] by blast

proposition pseudo_run_well_defined_append:
  assumes "pseudo_run_well_defined prun1 \<A> s1 word1" "pseudo_run_well_defined prun2 \<A> (last prun1) word2"
  shows "pseudo_run_well_defined (butlast prun1 @ prun2) \<A> s1 (word1 @ word2)"
using assms proof (induction word2 arbitrary: prun2 rule: rev_induct)
  case Nil
  have "prun1 \<noteq> []" using Nil.prems(1) unfolding pseudo_run_well_defined_def by auto
  moreover have "prun2 = [last prun1]" using Nil.prems(2) unfolding pseudo_run_well_defined_def by (cases prun2) auto
  ultimately show ?case using Nil.prems(1) by simp
next
  case (snoc a word2)
  have nonempty: "prun2 \<noteq> []" using snoc.prems(2) unfolding pseudo_run_well_defined_def by auto
  hence prem: "pseudo_run_well_defined (butlast prun2 @ [last prun2]) \<A> (last prun1) (word2 @ [a])" using snoc.prems(2) by simp
  have split: "pseudo_run_well_defined (butlast prun2) \<A> (last prun1) word2" "(last (butlast prun2), a, last prun2) \<in> transitions \<A>" using prun_well_defined_snoc[OF prem] by auto
  have "butlast prun2 \<noteq> []" using split(1) unfolding pseudo_run_well_defined_def by force
  hence trans: "(last (butlast prun1 @ butlast prun2), a, last prun2) \<in> transitions \<A>" using split(2) by simp
  have "(butlast prun1 @ butlast prun2) @ [last prun2] = butlast prun1 @ prun2" using nonempty by simp
  thus ?case using prun_well_defined_induction_snoc[OF snoc.IH[OF snoc.prems(1) split(1)] trans] by simp
qed

corollary pseudo_run_well_defined_append_tl:
  assumes "pseudo_run_well_defined prun1 \<A> s1 word1" "pseudo_run_well_defined prun2 \<A> (last prun1) word2"
  shows "pseudo_run_well_defined (prun1 @ tl prun2) \<A> s1 (word1 @ word2) \<and> last prun2 = last (prun1 @ tl prun2)"
proof -
  have props: "prun1 \<noteq> []" "prun2 \<noteq> []" "last prun1 = prun2 ! 0" using assms unfolding pseudo_run_well_defined_def by force+
  hence equi: "butlast prun1 @ prun2 = prun1 @ tl prun2" by (cases prun2) auto
  have "last prun2 = last (butlast prun1 @ prun2)" using props(2) by simp
  thus ?thesis using pseudo_run_well_defined_append[OF assms] unfolding equi by blast
qed

lemma pseudo_run_well_defined_take:
  assumes "pseudo_run_well_defined run \<A> s word"
  shows "pseudo_run_well_defined (take (Suc k) run) \<A> s (take k word)"
proof -
  have props: "length run = Suc (length word)" "run ! 0 = s" "s \<in> states \<A>" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions \<A>" using assms(1) unfolding pseudo_run_well_defined_def by blast+
  have len: "length (take (Suc k) run) = Suc (length (take k word))" "take (Suc k) run ! 0 = s" using props(1,2) by simp+
  have "\<forall> i < length (take k word) . (take (Suc k) run ! i, take k word ! i, take (Suc k) run ! Suc i) \<in> transitions \<A>" using props(4) by simp
  thus ?thesis using len props(3) unfolding pseudo_run_well_defined_def by blast
qed

lemma pseudo_run_well_defined_drop:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word" "k \<le> length word"
  shows "pseudo_run_well_defined (drop k prun) \<A> (prun ! k) (drop k word)"
proof -
  have props: "length prun = Suc (length word)" "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>" using assms(2) unfolding pseudo_run_well_defined_def by blast+
  have len: "length (drop k prun) = Suc (length (drop k word))" using props(1) Suc_diff_le[OF assms(3)] by auto
  have leq: "k \<le> length prun" "k < length prun" using props(1) assms(3) by auto
  have state: "prun ! k \<in> states \<A>" using well_defined_implies_prun_states[OF assms(1,2)] nth_mem[OF leq(2)] by blast
  have init: "drop k prun ! 0 = prun ! k" using nth_drop[OF leq(1), of 0] by simp
  {
    fix i assume "i < length (drop k word)"
    hence less: "k + i < length word" by auto
    have equi: "drop k prun ! i = prun ! (k + i)" "drop k word ! i = word ! (k + i)" "drop k prun ! Suc i = prun ! Suc (k + i)" using nth_drop[OF leq(1), of i] nth_drop[OF assms(3), of i] nth_drop[OF leq(1), of "Suc i", simplified] by blast+
    have "(drop k prun ! i, drop k word ! i, drop k prun ! Suc i) \<in> transitions \<A>" using props(2)[rule_format, OF less] unfolding equi .
  }
  thus ?thesis using len state init unfolding pseudo_run_well_defined_def by blast
qed

text \<open>Removal of cycles from finite pseudo-runs\<close>
lemma remove_pseudo_run_cycle:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word" "i < j" "j < length prun" "prun ! i = prun ! j"
  shows "\<exists> prun' word' . pseudo_run_well_defined prun' \<A> s word' \<and> last prun' = last prun \<and> length prun' < length prun \<and> set word' \<subseteq> set word"
proof -
  have "length prun = Suc (length word)" using assms(2) unfolding pseudo_run_well_defined_def by blast
  hence leq: "j \<le> length word" "i < length prun" using assms(3,4) by auto
  have last: "last (take (Suc i) prun) = prun ! i" using take_Suc_conv_app_nth[OF leq(2)] by auto
  have "set (take i word @ drop j word) \<subseteq> set word" using set_drop_subset[of j word] set_take_subset[of i word] by simp
  moreover have "length (take (Suc i) prun @ tl (drop j prun)) < length prun" "last (drop j prun) = last prun" using assms(3,4) by force+
  ultimately show ?thesis using pseudo_run_well_defined_append_tl[OF pseudo_run_well_defined_take[OF assms(2)] pseudo_run_well_defined_drop[OF assms(1,2) leq(1), folded assms(5) last]] by metis
qed

lemma pseudo_run_repeats_state:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word" "card (states \<A>) < length prun"
  shows "\<exists> i < length prun . \<exists> j < length prun . i < j \<and> prun ! i = prun ! j"
proof (rule ccontr)
  assume "\<not> (\<exists> i < length prun . \<exists> j < length prun . i < j \<and> prun ! i = prun ! j)"
  hence dist: "distinct prun" using distinct_conv_nth[of prun] less_linear by metis
  show False using card_mono[OF assms(1)[unfolded automaton_well_defined_def, THEN conjunct1] well_defined_implies_prun_states[OF assms(1,2)]] assms(3)[folded distinct_card[OF dist]] by simp
qed

proposition existence_bounded_pseudo_run:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word"
  shows "\<exists> prun' word' . pseudo_run_well_defined prun' \<A> s word' \<and> last prun' = last prun \<and> length prun' \<le> card (states \<A>) \<and> set word' \<subseteq> set word"
using assms(2) proof (induction "length prun" arbitrary: prun word rule: less_induct)
  case less
  show ?case
  proof (cases "length prun \<le> card (states \<A>)")
    case True thus ?thesis using less.prems by blast
  next
    case False
    hence longer: "card (states \<A>) < length prun" by simp
    obtain i j where ij: "i < j" "j < length prun" "prun ! i = prun ! j" using pseudo_run_repeats_state[OF assms(1) less.prems longer] by blast
    obtain prun' word' where prun': "pseudo_run_well_defined prun' \<A> s word'" "last prun' = last prun" "length prun' < length prun" "set word' \<subseteq> set word" using remove_pseudo_run_cycle[OF assms(1) less.prems ij] by blast
    obtain prun'' word'' where "pseudo_run_well_defined prun'' \<A> s word''" "last prun'' = last prun'" "length prun'' \<le> card (states \<A>)" "set word'' \<subseteq> set word'" using less.hyps[OF prun'(3,1)] by blast
    thus ?thesis using prun'(2,4) by auto
  qed
qed

text \<open>A well-defined word induces exactly one pseudo-run from every state of a deterministic complete automaton.\<close>
theorem exists_unique_prun_for_deterministic_complete_automaton:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "word_well_defined word (alphabet \<A>)"
  shows "\<forall> s \<in> states \<A> . \<exists>! prun . pseudo_run_well_defined prun \<A> s word"
using assms(3) proof (induction word)
  case Nil
  {
    fix s assume "s \<in> states \<A>"
    hence "pseudo_run_well_defined [s] \<A> s []" unfolding pseudo_run_well_defined_def by auto
    moreover have "pseudo_run_well_defined prun1 \<A> s [] \<and> pseudo_run_well_defined prun2 \<A> s [] \<longrightarrow> prun1 = prun2" for prun1 prun2 unfolding pseudo_run_well_defined_def by (cases prun1; cases prun2) auto
    ultimately have "\<exists>! prun . pseudo_run_well_defined prun \<A> s []" by blast
  }
  thus ?case by auto
next
  case (Cons a word)
  {
    fix s assume s: "s \<in> states \<A>"
    have word_well_def: "word_well_defined word (alphabet \<A>)" "a \<in> alphabet \<A>" using Cons.prems unfolding word_well_defined_def by auto
    obtain s' where s': "s' \<in> states \<A>" "(s, a, s') \<in> transitions \<A>" "\<forall> s'' \<in> states \<A> . (s, a, s'') \<in> transitions \<A> \<longrightarrow> s'' = s'" using assms(2) s word_well_def(2) unfolding deterministic_complete_property_def by fast
    obtain prun where prun: "pseudo_run_well_defined prun \<A> s' word" "\<forall> prun' . pseudo_run_well_defined prun' \<A> s' word \<longrightarrow> prun' = prun" using Cons.IH[OF word_well_def(1), rule_format, OF s'(1)] by fast
    {
      fix prun' assume prun': "pseudo_run_well_defined prun' \<A> s (a # word)"
      have prun_eq: "prun' = s # tl prun'" using prun' unfolding pseudo_run_well_defined_def by (cases prun') auto
      hence prem: "pseudo_run_well_defined (s # tl prun') \<A> s (a # word)" using prun' by simp
      have parts: "pseudo_run_well_defined (tl prun') \<A> (tl prun' ! 0) word" "(s, a, tl prun' ! 0) \<in> transitions \<A>" using prun_well_defined_cons[OF assms(1) prem] by blast+
      have "prun' = s # prun" using prun_eq unfolding prun(2)[rule_format, OF parts(1)[unfolded s'(3)[rule_format, OF transition_components_well_defined[OF assms(1) parts(2), THEN conjunct2, THEN conjunct2] parts(2)]]] .
    }
    hence "\<exists>! prun . pseudo_run_well_defined prun \<A> s (a # word)" using prun_well_defined_induction_cons[OF assms(1) prun(1) s'(2)] by blast
  }
  thus ?case by auto
qed

text \<open>A run is a pseudo-run starting in the initial state of the automaton.\<close>
definition run_well_defined :: "'s run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a word \<Rightarrow> bool" where "run_well_defined run \<A> word = pseudo_run_well_defined run \<A> (initial_state \<A>) word"

corollary run_well_defined_take:
  assumes "run_well_defined run \<A> word"
  shows "run_well_defined (take (Suc k) run) \<A> (take k word)"
  using pseudo_run_well_defined_take[OF assms(1)[unfolded run_well_defined_def]] unfolding run_well_defined_def .

corollary exists_unique_run_for_deterministic_complete_automaton:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "word_well_defined word (alphabet \<A>)"
  shows "\<exists>! run . run_well_defined run \<A> word"
  using exists_unique_prun_for_deterministic_complete_automaton[OF assms, rule_format, OF assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]] unfolding run_well_defined_def .

corollary existence_bounded_run:
  assumes "automaton_well_defined \<A>" "run_well_defined run \<A> word"
  shows "\<exists> run' word' . run_well_defined run' \<A> word' \<and> last run' = last run \<and> length run' \<le> card (states \<A>) \<and> set word' \<subseteq> set word"
  using existence_bounded_pseudo_run[OF assms(1,2)[unfolded run_well_defined_def]] unfolding run_well_defined_def .

text \<open>An accepting run is a well-defined run ending in an accepting state.\<close>
definition run_accepting :: "'s run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a word \<Rightarrow> bool" where "run_accepting run \<A> word = (run_well_defined run \<A> word \<and> last run \<in> accepting_states \<A>)"

text \<open>The language accepted by a finite automaton\<close>
definition language_auto :: "('s, 'a) automaton \<Rightarrow> 'a language" where "language_auto \<A> = {word . \<exists> run . run_accepting run \<A> word}"

lemma no_accepting_states_implies_empty_language:
  assumes "accepting_states \<A> = {}"
  shows "language_auto \<A> = {}"
  using assms unfolding language_auto_def run_accepting_def by blast

text \<open>Words accepted by a well-defined automaton are well-defined over its alphabet.\<close>
corollary word_in_language_automaton_well_defined:
  assumes "automaton_well_defined \<A>" "word \<in> language_auto \<A>"
  shows "word_well_defined word (alphabet \<A>)"
  using assms(2) well_defined_implies_word_well_defined[OF assms(1), of _ "initial_state \<A>" word] unfolding language_auto_def run_accepting_def run_well_defined_def by blast

proposition language_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "language_well_defined (language_auto \<A>) (alphabet \<A>)"
  using assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct1] word_in_language_automaton_well_defined[OF assms] unfolding language_well_defined_def by fast




text \<open>Images of well-defined languages under symbol mappings are well-defined over the image alphabet.\<close>
proposition image_language_well_defined:
  assumes "language_well_defined L \<Sigma>"
  shows "language_well_defined (image (map h) L) (image h \<Sigma>)"
  using assms unfolding language_well_defined_def word_well_defined_def by auto

text \<open>Image automata under symbol mappings\<close>
definition image_automaton :: "('s, 'a) automaton \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('s, 'b) automaton" where
  "image_automaton \<A> h = Automaton
    (states \<A>)
    (image h (alphabet \<A>))
    (image (\<lambda>(s1, a, s2) . (s1, h a, s2)) (transitions \<A>))
    (initial_state \<A>)
    (accepting_states \<A>)"

lemma image_automaton_alphabet: "alphabet (image_automaton \<A> h) = image h (alphabet \<A>)"
  unfolding image_automaton_def by auto

proposition image_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (image_automaton \<A> h)"
  using assms unfolding automaton_well_defined_def image_automaton_def by auto

text \<open>Language equivalence of the image automaton\<close>
theorem image_automaton_language_correctness: "language_auto (image_automaton \<A> h) = image (map h) (language_auto \<A>)"
proof
  {
    fix word assume "word \<in> language_auto (image_automaton \<A> h)"
    then obtain run where props: "length run = Suc (length word)" "run ! 0 = initial_state \<A>" "run ! 0 \<in> states \<A>" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions (image_automaton \<A> h)" "last run \<in> accepting_states \<A>" unfolding language_auto_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def image_automaton_def by auto
    have existence: "\<forall> i < length word . \<exists> a . (run ! i, a, run ! Suc i) \<in> transitions \<A> \<and> h a = word ! i" using props(4) unfolding image_automaton_def by force
    define word' where "word' = map (\<lambda>i . SOME a . (run ! i, a, run ! Suc i) \<in> transitions \<A> \<and> h a = word ! i) [0..<length word]"
    have trans: "\<forall> i < length word . (run ! i, word' ! i, run ! Suc i) \<in> transitions \<A>" "\<forall> i < length word . h (word' ! i) = word ! i" using someI_ex[OF existence[rule_format]] unfolding word'_def by auto
    have length: "length word' = length word" unfolding word'_def by simp
    hence "map h word' = word" using nth_equalityI[OF length_map[of h word', unfolded length]] nth_map[of _ word' h, unfolded length] trans(2) by simp
    moreover have "run_accepting run \<A> word'" using props(1-3,5) trans(1) length unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by auto
    ultimately have "word \<in> image (map h) (language_auto \<A>)" unfolding language_auto_def by blast
  }
  thus "language_auto (image_automaton \<A> h) \<subseteq> image (map h) (language_auto \<A>)" by blast
  {
    fix word assume "word \<in> image (map h) (language_auto \<A>)"
    then obtain word' where word': "word' \<in> language_auto \<A>" "word = map h word'" by blast
    obtain run where "run_accepting run \<A> word'" using word'(1) unfolding language_auto_def by blast
    hence "run_accepting run (image_automaton \<A> h) word" using word'(2) nth_map[of _ word' h] unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def image_automaton_def by force
    hence "word \<in> language_auto (image_automaton \<A> h)" unfolding language_auto_def by blast
  }
  thus "image (map h) (language_auto \<A>) \<subseteq> language_auto (image_automaton \<A> h)" by blast
qed

text \<open>Correctness of the image automaton construction\<close>
theorem image_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (image_automaton \<A> h) \<and> alphabet (image_automaton \<A> h) = image h (alphabet \<A>) \<and> language_auto (image_automaton \<A> h) = image (map h) (language_auto \<A>)"
  using image_automaton_well_defined[OF assms, of h] image_automaton_alphabet[of \<A> h] image_automaton_language_correctness[of \<A> h] by blast

text \<open>Automaton isomorphisms generalize state and alphabet renaming.\<close>
definition isomorphic_automata :: "('s, 'a) automaton \<Rightarrow> ('t, 'b) automaton \<Rightarrow> bool" where
  "isomorphic_automata \<A>1 \<A>2 =
    (\<exists> f h . bij_betw f (states \<A>1) (states \<A>2) \<and>
    bij_betw h (alphabet \<A>1) (alphabet \<A>2) \<and>
    f (initial_state \<A>1) = initial_state \<A>2 \<and>
    image f (accepting_states \<A>1) = accepting_states \<A>2 \<and>
    image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2)"

text \<open>Basic properties of automaton isomorphisms\<close>
theorem iso_reflexivity: "isomorphic_automata \<A> \<A>"
  unfolding isomorphic_automata_def by fastforce

theorem iso_transitivity:
  assumes "isomorphic_automata \<A>1 \<A>2" "isomorphic_automata \<A>2 \<A>3"
  shows "isomorphic_automata \<A>1 \<A>3"
proof -
  obtain f h where iso12: "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" using assms(1) unfolding isomorphic_automata_def by meson
  obtain f' h' where iso23: "bij_betw f' (states \<A>2) (states \<A>3)" "bij_betw h' (alphabet \<A>2) (alphabet \<A>3)" "f' (initial_state \<A>2) = initial_state \<A>3" "image f' (accepting_states \<A>2) = accepting_states \<A>3" "image (\<lambda>(s1, a, s2) . (f' s1, h' a, f' s2)) (transitions \<A>2) = transitions \<A>3" using assms(2) unfolding isomorphic_automata_def by meson
  have "(f' \<circ> f) (initial_state \<A>1) = initial_state \<A>3" using iso23(3)[folded iso12(3)] by simp
  moreover {
    let ?F12 = "\<lambda>(s1, a, s2) . (f s1, h a, f s2)"
    let ?F23 = "\<lambda>(s1, a, s2) . (f' s1, h' a, f' s2)"
    let ?F13 = "\<lambda>(s1, a, s2) . ((f' \<circ> f) s1, (h' \<circ> h) a, (f' \<circ> f) s2)"
    have comp: "?F23 \<circ> ?F12 = ?F13" by auto
    have "image ?F13 (transitions \<A>1) = transitions \<A>3" using image_comp[of ?F23 ?F12 "transitions \<A>1", unfolded comp] iso12(5) iso23(5) by argo
  }
  ultimately show ?thesis using image_comp[of f' f "accepting_states \<A>1", unfolded iso12(4) iso23(4)] bij_betw_trans[OF iso12(1) iso23(1)] bij_betw_trans[OF iso12(2) iso23(2)] unfolding isomorphic_automata_def by blast
qed

theorem iso_automaton_well_defined:
  assumes "automaton_well_defined \<A>1" "isomorphic_automata \<A>1 \<A>2"
  shows "automaton_well_defined \<A>2"
proof -
  obtain f h where iso: "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" using assms(2) unfolding isomorphic_automata_def by meson
  have images: "image f (states \<A>1) = states \<A>2" "image h (alphabet \<A>1) = alphabet \<A>2" using iso(1,2) unfolding bij_betw_def by auto
  have "finite (states \<A>2)" "finite (alphabet \<A>2)" using assms(1) unfolding automaton_well_defined_def images[symmetric] by auto  
  moreover {
    fix s1 a s2 assume "(s1, a, s2) \<in> transitions \<A>2"
    then obtain s1' a' s2' where pre: "(s1', a', s2') \<in> transitions \<A>1" "s1 = f s1'" "a = h a'" "s2 = f s2'" using iso(5) by fast
    have "s1 \<in> states \<A>2 \<and> a \<in> alphabet \<A>2 \<and> s2 \<in> states \<A>2" using transition_components_well_defined[OF assms(1) pre(1)] images pre(2-4) by blast
  }
  moreover have "accepting_states \<A>2 \<subseteq> states \<A>2" using iso(4) images(1) assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by fast
  moreover have "initial_state \<A>2 \<in> states \<A>2" using iso(3) images(1) assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct1] by force
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

lemma bijection_inverse_special_states:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2"
  shows "(inv_into (states \<A>1) f) (initial_state \<A>2) = initial_state \<A>1 \<and> image (inv_into (states \<A>1) f) (accepting_states \<A>2) = accepting_states \<A>1"
proof -
  have props: "initial_state \<A>1 \<in> states \<A>1" "accepting_states \<A>1 \<subseteq> states \<A>1" using assms(1) unfolding automaton_well_defined_def by auto
  show ?thesis using bij_betw_inv_into_left[OF assms(2) props(1), unfolded assms(3)] bij_betw_imp_surj_on[OF bij_betw_inv_into_subset[OF assms(2) props(2) assms(4)]] by blast
qed

lemma bijection_inverse_trans:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2"
  shows "image (\<lambda>(s1, a, s2) . ((inv_into (states \<A>1) f) s1, (inv_into (alphabet \<A>1) h) a, (inv_into (states \<A>1) f) s2)) (transitions \<A>2) = transitions \<A>1"
proof -
  let ?F = "\<lambda>(s1, a, s2) . (f s1, h a, f s2)"
  let ?G = "\<lambda>(s1, a, s2) . ((inv_into (states \<A>1) f) s1, (inv_into (alphabet \<A>1) h) a, (inv_into (states \<A>1) f) s2)"
  {
    fix tr assume tr: "tr \<in> transitions \<A>1"
    obtain s1 a s2 where tr_eq: "tr = (s1, a, s2)" by (cases tr) auto
    have states: "s1 \<in> states \<A>1" "a \<in> alphabet \<A>1" "s2 \<in> states \<A>1" using transition_components_well_defined[OF assms(1) tr[unfolded tr_eq]] by auto
    have "?G (?F tr) = tr" using bij_betw_inv_into_left[OF assms(2) states(1)] bij_betw_inv_into_left[OF assms(3) states(2)] bij_betw_inv_into_left[OF assms(2) states(3)] unfolding tr_eq by force
  }
  hence "image ?G (image ?F (transitions \<A>1)) = transitions \<A>1" using image_image[of ?G ?F "transitions \<A>1"] by auto
  thus ?thesis using assms(4) by argo
qed

theorem iso_symmetry:
  assumes "automaton_well_defined \<A>1" "isomorphic_automata \<A>1 \<A>2"
  shows "isomorphic_automata \<A>2 \<A>1"
  using assms(2)[unfolded isomorphic_automata_def] bij_betw_inv_into[of _ "states \<A>1" "states \<A>2"] bij_betw_inv_into[of _ "alphabet \<A>1" "alphabet \<A>2"] bijection_inverse_special_states[OF assms(1), of _ \<A>2] bijection_inverse_trans[OF assms(1), of _ \<A>2] unfolding isomorphic_automata_def by meson

theorem iso_deterministic_complete_property:
  assumes "automaton_well_defined \<A>1" "isomorphic_automata \<A>1 \<A>2" "deterministic_complete_property \<A>1"
  shows "deterministic_complete_property \<A>2"
proof -
  obtain f h where iso: "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" using assms(2) unfolding isomorphic_automata_def by meson
  let ?g = "inv_into (states \<A>1) f"
  {
    fix s1 a assume assm: "s1 \<in> states \<A>2" "a \<in> alphabet \<A>2"
    obtain s1' a' where vars: "s1' \<in> states \<A>1" "f s1' = s1" "a' \<in> alphabet \<A>1" "h a' = a" using assm(1)[folded bij_betw_imp_surj_on[OF iso(1)]] assm(2)[folded bij_betw_imp_surj_on[OF iso(2)]] by blast
    obtain s2' where s2': "s2' \<in> states \<A>1" "(s1', a', s2') \<in> transitions \<A>1" "\<forall> s2 \<in> states \<A>1 . (s1', a', s2) \<in> transitions \<A>1 \<longrightarrow> s2 = s2'" using assms(3) vars(1,3) unfolding deterministic_complete_property_def by blast
    have trans: "(s1, a, f s2') \<in> transitions \<A>2" using iso(5) vars(2,4) s2'(2) by force
    {
      fix s2 assume s2: "s2 \<in> states \<A>2" "(s1, a, s2) \<in> transitions \<A>2"
      have inv_trans: "(?g s1, (inv_into (alphabet \<A>1) h) a, ?g s2) \<in> transitions \<A>1" using bijection_inverse_trans[OF assms(1) iso(1,2,5)] s2(2) by force
      have equi: "?g s2 = ?g (f s2')" using s2'(3)[rule_format, OF transition_components_well_defined[OF assms(1) inv_trans, THEN conjunct2, THEN conjunct2] inv_trans[unfolded bij_betw_inv_into_left[OF iso(1) vars(1), unfolded vars(2)] bij_betw_inv_into_left[OF iso(2) vars(3), unfolded vars(4)]]] bij_betw_inv_into_left[OF iso(1) s2'(1)] by simp
      have "s2 = f s2'" using bij_betw_inv_into_right[OF iso(1) s2(1)] bij_betw_inv_into_left[OF iso(1) s2'(1), folded equi] by simp
    }
    hence "\<exists>! s2 \<in> states \<A>2 . (s1, a, s2) \<in> transitions \<A>2" using bij_betwE[OF iso(1), rule_format, OF s2'(1)] trans by blast
  }
  thus ?thesis unfolding deterministic_complete_property_def by auto
qed

text \<open>Pseudo-runs are preserved under an automaton isomorphism and its inverse.\<close>
lemma iso_prun_well_defined:
  assumes "bij_betw f (states \<A>1) (states \<A>2)" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" "pseudo_run_well_defined prun \<A>1 s word"
  shows "pseudo_run_well_defined (map f prun) \<A>2 (f s) (map h word)"
proof -
  have props: "length prun = Suc (length word)" "prun ! 0 = s" "s \<in> states \<A>1" "\<forall> i < length word . (prun ! i, word ! i, prun ! Suc i) \<in> transitions \<A>1" using assms(3) unfolding pseudo_run_well_defined_def by blast+
  have "length (map f prun) = Suc (length (map h word))" "(map f prun) ! 0 = f s" using props(1,2) by simp+
  moreover {
    fix i assume assm: "i < length (map h word)"
    hence less: "i < length word" by simp
    have "(f (prun ! i), h (word ! i), f (prun ! Suc i)) \<in> transitions \<A>2" using assms(2) props(4)[rule_format, OF less] by force
    hence "((map f prun) ! i, (map h word) ! i, (map f prun) ! Suc i) \<in> transitions \<A>2" using assm props(1) by force
  }
  ultimately show ?thesis using bij_betwE[OF assms(1), rule_format, OF props(3)] unfolding pseudo_run_well_defined_def by blast
qed

proposition iso_prun_well_defined_iff:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2"
  shows "(\<forall> prun word s . pseudo_run_well_defined prun \<A>1 s word \<longrightarrow> pseudo_run_well_defined (map f prun) \<A>2 (f s) (map h word)) \<and> (\<forall> prun word s . pseudo_run_well_defined prun \<A>2 s word \<longrightarrow> pseudo_run_well_defined (map (inv_into (states \<A>1) f) prun) \<A>1 (inv_into (states \<A>1) f s) (map (inv_into (alphabet \<A>1) h) word))"
  using iso_prun_well_defined[OF assms(2,4)] iso_prun_well_defined[OF bij_betw_inv_into[OF assms(2)] bijection_inverse_trans[OF assms]] by blast

lemma iso_run_accepting:
  assumes "bij_betw f (states \<A>1) (states \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" "run_accepting run \<A>1 word"
  shows "run_accepting (map f run) \<A>2 (map h word)"
proof -
  have props: "pseudo_run_well_defined run \<A>1 (initial_state \<A>1) word" "last run \<in> accepting_states \<A>1" using assms(5) unfolding run_accepting_def run_well_defined_def by auto
  have nonempty: "run \<noteq> []" using props(1) unfolding pseudo_run_well_defined_def by auto
  have "last (map f run) \<in> accepting_states \<A>2" using last_map[OF nonempty, of f] assms(3) props(2) by blast
  thus ?thesis using iso_prun_well_defined[OF assms(1,4) props(1), unfolded assms(2)] unfolding run_accepting_def run_well_defined_def by auto
qed

proposition iso_run_accepting_iff:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2"
  shows "(\<forall> run word . run_accepting run \<A>1 word \<longrightarrow> run_accepting (map f run) \<A>2 (map h word)) \<and> (\<forall> run word . run_accepting run \<A>2 word \<longrightarrow> run_accepting (map (inv_into (states \<A>1) f) run) \<A>1 (map (inv_into (alphabet \<A>1) h) word))"
proof -
  have inv: "inv_into (states \<A>1) f (initial_state \<A>2) = initial_state \<A>1" "image (inv_into (states \<A>1) f) (accepting_states \<A>2) = accepting_states \<A>1" using bijection_inverse_special_states[OF assms(1,2,4,5)] by auto
  show ?thesis using iso_run_accepting[OF assms(2,4-6)] iso_run_accepting[OF bij_betw_inv_into[OF assms(2)] inv bijection_inverse_trans[OF assms(1-3,6)]] by blast
qed

text \<open>Isomorphic automata accept corresponding languages under the alphabet bijection.\<close>
theorem iso_language_correctness:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2"
  shows "language_auto \<A>2 = image (map h) (language_auto \<A>1)"
proof
  have iso: "isomorphic_automata \<A>1 \<A>2" using assms(2-6) unfolding isomorphic_automata_def by blast
  {
    fix word assume word: "word \<in> language_auto \<A>2"
    have "map h (map (inv_into (alphabet \<A>1) h) word) = word" using word_in_language_automaton_well_defined[OF iso_automaton_well_defined[OF assms(1) iso] word] bij_betw_inv_into_right[OF assms(3)] unfolding word_well_defined_def by (induction word) auto
    moreover have "map (inv_into (alphabet \<A>1) h) word \<in> language_auto \<A>1" using word iso_run_accepting_iff[OF assms, THEN conjunct2] unfolding language_auto_def by blast
    ultimately have "word \<in> image (map h) (language_auto \<A>1)" by force
  }
  thus "language_auto \<A>2 \<subseteq> image (map h) (language_auto \<A>1)" by blast
  show "image (map h) (language_auto \<A>1) \<subseteq> language_auto \<A>2" using iso_run_accepting_iff[OF assms, THEN conjunct1] unfolding language_auto_def by blast
qed

corollary iso_language_correctness_from_iso:
  assumes "automaton_well_defined \<A>1" "isomorphic_automata \<A>1 \<A>2"
  obtains h where "bij_betw h (alphabet \<A>1) (alphabet \<A>2) \<and> language_auto \<A>2 = image (map h) (language_auto \<A>1)"
  using assms(2)[unfolded isomorphic_automata_def] iso_language_correctness[OF assms(1), of _ \<A>2] by meson

text \<open>Isomorphic automata preserve well-definedness, alphabets and languages under the alphabet bijection.\<close>
theorem iso_correctness:
  assumes "automaton_well_defined \<A>1" "isomorphic_automata \<A>1 \<A>2"
  obtains h where "automaton_well_defined \<A>2 \<and> bij_betw h (alphabet \<A>1) (alphabet \<A>2) \<and> language_auto \<A>2 = image (map h) (language_auto \<A>1)"
  using iso_automaton_well_defined[OF assms] iso_language_correctness_from_iso[OF assms] by auto

text \<open>Soft automaton isomorphisms preserve the alphabet and only rename states.\<close>
definition soft_isomorphic_automata :: "('s, 'a) automaton \<Rightarrow> ('t, 'a) automaton \<Rightarrow> bool" where
  "soft_isomorphic_automata \<A>1 \<A>2 =
    (\<exists> f . bij_betw f (states \<A>1) (states \<A>2) \<and>
    bij_betw id (alphabet \<A>1) (alphabet \<A>2) \<and>
    f (initial_state \<A>1) = initial_state \<A>2 \<and>
    image f (accepting_states \<A>1) = accepting_states \<A>2 \<and>
    image (\<lambda>(s1, a, s2) . (f s1, id a, f s2)) (transitions \<A>1) = transitions \<A>2)"

text \<open>Basic properties of soft automaton isomorphisms\<close>
proposition soft_iso_alphabet:
  assumes "soft_isomorphic_automata \<A>1 \<A>2"
  shows "alphabet \<A>2 = alphabet \<A>1"
  using assms unfolding soft_isomorphic_automata_def bij_betw_def by auto

theorem soft_iso_implies_isomorphic:
  assumes "soft_isomorphic_automata \<A>1 \<A>2"
  shows "isomorphic_automata \<A>1 \<A>2"
  using assms unfolding soft_isomorphic_automata_def isomorphic_automata_def by meson

theorem soft_iso_reflexivity: "soft_isomorphic_automata \<A> \<A>"
  unfolding soft_isomorphic_automata_def by force

theorem soft_iso_transitivity:
  assumes "soft_isomorphic_automata \<A>1 \<A>2" "soft_isomorphic_automata \<A>2 \<A>3"
  shows "soft_isomorphic_automata \<A>1 \<A>3"
proof -
  obtain f where iso12: "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw id (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, id a, f s2)) (transitions \<A>1) = transitions \<A>2" using assms(1) unfolding soft_isomorphic_automata_def by meson
  obtain f' where iso23: "bij_betw f' (states \<A>2) (states \<A>3)" "bij_betw id (alphabet \<A>2) (alphabet \<A>3)" "f' (initial_state \<A>2) = initial_state \<A>3" "image f' (accepting_states \<A>2) = accepting_states \<A>3" "image (\<lambda>(s1, a, s2) . (f' s1, id a, f' s2)) (transitions \<A>2) = transitions \<A>3" using assms(2) unfolding soft_isomorphic_automata_def by meson
  have "bij_betw id (alphabet \<A>1) (alphabet \<A>3)" using bij_betw_trans[OF iso12(2) iso23(2)] by simp
  moreover have "(f' \<circ> f) (initial_state \<A>1) = initial_state \<A>3" using iso23(3)[folded iso12(3)] by simp
  moreover {
    let ?F12 = "\<lambda>(s1, a, s2) . (f s1, id a, f s2)"
    let ?F23 = "\<lambda>(s1, a, s2) . (f' s1, id a, f' s2)"
    let ?F13 = "\<lambda>(s1, a, s2) . ((f' \<circ> f) s1, id a, (f' \<circ> f) s2)"
    have comp: "?F23 \<circ> ?F12 = ?F13" by auto
    have "image ?F13 (transitions \<A>1) = transitions \<A>3" using image_comp[of ?F23 ?F12 "transitions \<A>1", unfolded comp] iso12(5) iso23(5) by simp
  }
  ultimately show ?thesis using image_comp[of f' f "accepting_states \<A>1", unfolded iso12(4) iso23(4)] bij_betw_trans[OF iso12(1) iso23(1)] unfolding soft_isomorphic_automata_def by blast
qed

theorem soft_iso_automaton_well_defined:
  assumes "automaton_well_defined \<A>1" "soft_isomorphic_automata \<A>1 \<A>2"
  shows "automaton_well_defined \<A>2"
  using iso_automaton_well_defined[OF assms(1) soft_iso_implies_isomorphic[OF assms(2)]] .

theorem soft_iso_symmetry:
  assumes "automaton_well_defined \<A>1" "soft_isomorphic_automata \<A>1 \<A>2"
  shows "soft_isomorphic_automata \<A>2 \<A>1"
proof -
  obtain f where iso: "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw id (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, id a, f s2)) (transitions \<A>1) = transitions \<A>2" using assms(2) unfolding soft_isomorphic_automata_def by auto
  have "\<forall> (s1, a, s2) \<in> transitions \<A>2 . a \<in> alphabet \<A>1" using transition_components_well_defined[OF soft_iso_automaton_well_defined[OF assms], folded iso(2)[unfolded bij_betw_id_iff]] by blast
  hence "\<forall> tr \<in> transitions \<A>2 . (\<lambda>(s1, a, s2) . (inv_into (states \<A>1) f s1, inv_into (alphabet \<A>1) id a, inv_into (states \<A>1) f s2)) tr = (\<lambda>(s1, a, s2) . (inv_into (states \<A>1) f s1, id a, inv_into (states \<A>1) f s2)) tr" using inv_into_f_eq[of id "alphabet \<A>1"] by fastforce
  hence equi: "image (\<lambda>(s1, a, s2) . (inv_into (states \<A>1) f s1, inv_into (alphabet \<A>1) id a, inv_into (states \<A>1) f s2)) (transitions \<A>2) = image (\<lambda>(s1, a, s2) . (inv_into (states \<A>1) f s1, id a, inv_into (states \<A>1) f s2)) (transitions \<A>2)" by simp
  have "bij_betw id (alphabet \<A>2) (alphabet \<A>1)" using iso(2) unfolding bij_betw_def by auto
  thus ?thesis using bij_betw_inv_into[OF iso(1)] bijection_inverse_special_states[OF assms(1) iso(1,3,4)] bijection_inverse_trans[OF assms(1) iso(1,2,5), unfolded equi] unfolding soft_isomorphic_automata_def by blast
qed

theorem soft_iso_deterministic_complete_property:
  assumes "automaton_well_defined \<A>1" "deterministic_complete_property \<A>1" "soft_isomorphic_automata \<A>1 \<A>2"
  shows "deterministic_complete_property \<A>2"
  using iso_deterministic_complete_property[OF assms(1) soft_iso_implies_isomorphic[OF assms(3)] assms(2)] .

text \<open>Soft-isomorphic automata accept the same language.\<close>
theorem soft_iso_language_correctness:
  assumes "automaton_well_defined \<A>1" "soft_isomorphic_automata \<A>1 \<A>2"
  shows "language_auto \<A>2 = language_auto \<A>1"
  using assms(2)[unfolded soft_isomorphic_automata_def] iso_language_correctness[OF assms(1), of _ \<A>2 id] by auto

text \<open>Soft-isomorphic automata preserve well-definedness, alphabets and languages.\<close>
theorem soft_iso_correctness:
  assumes "automaton_well_defined \<A>1" "soft_isomorphic_automata \<A>1 \<A>2"
  shows "automaton_well_defined \<A>2 \<and> alphabet \<A>2 = alphabet \<A>1 \<and> language_auto \<A>2 = language_auto \<A>1"
  using soft_iso_automaton_well_defined[OF assms] soft_iso_alphabet[OF assms(2)] soft_iso_language_correctness[OF assms] by blast

text \<open>General type encoding of automata via state and alphabet bijections.\<close>
definition type_encode_automaton :: "('t, 'b) automaton \<Rightarrow> ('t \<Rightarrow> 's) \<Rightarrow> ('b \<Rightarrow> 'a) \<Rightarrow> ('s, 'a) automaton" where
 "type_encode_automaton \<A> f_bij h_bij = Automaton
    (image f_bij (states \<A>))
    (image h_bij (alphabet \<A>))
    (image (\<lambda>(s1, a, s2) . (f_bij s1, h_bij a, f_bij s2)) (transitions \<A>))
    (f_bij (initial_state \<A>))
    (image f_bij (accepting_states \<A>))"

proposition type_encode_automaton_isomorphic:
  assumes "bij_betw f_bij (states \<A>) (image f_bij (states \<A>))" "bij_betw h_bij (alphabet \<A>) (image h_bij (alphabet \<A>))"
  shows "isomorphic_automata \<A> (type_encode_automaton \<A> f_bij h_bij)"
  using assms unfolding isomorphic_automata_def type_encode_automaton_def by auto

corollary type_encode_automaton_well_defined:
  assumes "automaton_well_defined \<A>" "bij_betw f_bij (states \<A>) (image f_bij (states \<A>))" "bij_betw h_bij (alphabet \<A>) (image h_bij (alphabet \<A>))"
  shows "automaton_well_defined (type_encode_automaton \<A> f_bij h_bij)"
  using iso_automaton_well_defined[OF assms(1) type_encode_automaton_isomorphic[OF assms(2,3)]] .

corollary type_encode_automaton_deterministic_complete_property:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "bij_betw f_bij (states \<A>) (image f_bij (states \<A>))" "bij_betw h_bij (alphabet \<A>) (image h_bij (alphabet \<A>))"
  shows "deterministic_complete_property (type_encode_automaton \<A> f_bij h_bij)"
  using iso_deterministic_complete_property[OF assms(1) type_encode_automaton_isomorphic[OF assms(3,4)] assms(2)] .

proposition type_encode_automaton_language_correctness:
  assumes "automaton_well_defined \<A>" "bij_betw f_bij (states \<A>) (image f_bij (states \<A>))" "bij_betw h_bij (alphabet \<A>) (image h_bij (alphabet \<A>))"
  shows "language_auto (type_encode_automaton \<A> f_bij h_bij) = image (map h_bij) (language_auto \<A>)"
proof -
  have bij_f: "bij_betw f_bij (states \<A>) (states (type_encode_automaton \<A> f_bij h_bij))" using assms(2) unfolding type_encode_automaton_def by auto
  have bij_h: "bij_betw h_bij (alphabet \<A>) (alphabet (type_encode_automaton \<A> f_bij h_bij))" using assms(3) unfolding type_encode_automaton_def by auto
  show ?thesis using iso_language_correctness[OF assms(1) bij_f bij_h] unfolding type_encode_automaton_def by force
qed

proposition type_encode_automaton_soft_isomorphic:
  assumes "bij_betw f_bij (states \<A>) (image f_bij (states \<A>))"
  shows "soft_isomorphic_automata \<A> (type_encode_automaton \<A> f_bij id)"
  using assms unfolding soft_isomorphic_automata_def type_encode_automaton_def by auto

corollary type_encode_automaton_language_correctness_soft:
  assumes "automaton_well_defined \<A>" "bij_betw f_bij (states \<A>) (image f_bij (states \<A>))"
  shows "language_auto (type_encode_automaton \<A> f_bij id) = language_auto \<A>"
  using soft_iso_language_correctness[OF assms(1) type_encode_automaton_soft_isomorphic[OF assms(2)]] .

lemma type_encode_automaton_alphabet_soft: "alphabet (type_encode_automaton \<A> f_bij id) = alphabet \<A>"
  unfolding type_encode_automaton_def by auto

corollary type_encode_automaton_correctness_soft:
  assumes "automaton_well_defined \<A>" "bij_betw f_bij (states \<A>) (image f_bij (states \<A>))"
  shows "automaton_well_defined (type_encode_automaton \<A> f_bij id) \<and> alphabet (type_encode_automaton \<A> f_bij id) = alphabet \<A> \<and> language_auto (type_encode_automaton \<A> f_bij id) = language_auto \<A>"
  using type_encode_automaton_well_defined[OF assms, of id] type_encode_automaton_alphabet_soft[of \<A> f_bij] type_encode_automaton_language_correctness_soft[OF assms] by auto

text \<open>Renaming states of automata to obtain disjoint state sets\<close>
definition cross_renaming_iso :: "nat \<Rightarrow> 's state \<Rightarrow> ('s \<times> nat) state" where "cross_renaming_iso n s = (s, n)"

proposition bij_cross_renaming_iso: "bij_betw (cross_renaming_iso n) (states \<A>) (image (cross_renaming_iso n) (states \<A>))"
  unfolding bij_betw_def cross_renaming_iso_def inj_on_def by auto

corollary cross_renaming_iso_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (type_encode_automaton \<A> (cross_renaming_iso n) id)"
  using type_encode_automaton_well_defined[OF assms bij_cross_renaming_iso, of id n, simplified] .

corollary cross_renaming_iso_automaton_language_correctness_soft:
  assumes "automaton_well_defined \<A>"
  shows "language_auto (type_encode_automaton \<A> (cross_renaming_iso n) id) = language_auto \<A>"
  using type_encode_automaton_language_correctness_soft[OF assms bij_cross_renaming_iso, of n] .

proposition cross_renaming_iso_intersection_empty: "states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) \<inter> states (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) = {}"
  unfolding type_encode_automaton_def cross_renaming_iso_def by force

lemma exists_finite_set_same_card:
  assumes "infinite (UNIV :: 's set)"
  shows "\<exists> B :: 's set . finite B \<and> card A = card B"
proof -
  {
    fix n
    have "\<exists> B :: 's set . finite B \<and> n = card B"
    proof (induction n)
      case 0 show ?case by force
    next
      case (Suc n)
      obtain B :: "'s set" where B: "finite B" "n = card B" using Suc.IH by blast
      obtain x where "x \<notin> B" using ex_new_if_finite[OF assms(1) B(1)] by blast
      hence "finite (insert x B) \<and> Suc n = card (insert x B)" using B by auto
      thus ?case by blast
    qed
  }
  thus ?thesis by metis
qed

text \<open>General type conversion of finite automata\<close>
lemma existence_iso_automaton:
  assumes "automaton_well_defined (\<A> :: ('t, 'b) automaton)" "infinite (UNIV :: 's states)" "infinite (UNIV :: 'a alphabet)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . isomorphic_automata \<A> \<A>'"
proof -
  have fin: "finite (states \<A>)" "finite (alphabet \<A>)" using assms(1) unfolding automaton_well_defined_def by auto
  obtain B :: "'s states" where B: "finite B" "card (states \<A>) = card B" using exists_finite_set_same_card[OF assms(2), of "states \<A>"] by blast
  obtain f where f: "bij_betw f (states \<A>) B" using finite_same_card_bij[OF fin(1) B] by blast
  obtain C :: "'a alphabet" where C: "finite C" "card (alphabet \<A>) = card C" using exists_finite_set_same_card[OF assms(3), of "alphabet \<A>"] by blast
  obtain h where h: "bij_betw h (alphabet \<A>) C" using finite_same_card_bij[OF fin(2) C] by blast
  have bij: "bij_betw f (states \<A>) (image f (states \<A>))" "bij_betw h (alphabet \<A>) (image h (alphabet \<A>))" using f h unfolding bij_betw_def by auto
  show ?thesis using type_encode_automaton_isomorphic[OF bij] by blast
qed

lemma existence_soft_iso_automaton:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . soft_isomorphic_automata \<A> \<A>'"
proof -
  obtain B :: "'s states" where B: "finite B" "card (states \<A>) = card B" using exists_finite_set_same_card[OF assms(2), of "states \<A>"] by blast
  obtain f where "bij_betw f (states \<A>) B" using finite_same_card_bij[OF assms(1)[unfolded automaton_well_defined_def, THEN conjunct1] B] by blast
  hence bij: "bij_betw f (states \<A>) (image f (states \<A>))" unfolding bij_betw_def by blast
  show ?thesis using type_encode_automaton_soft_isomorphic[OF bij] by blast
qed

text \<open>Equivalence of the expressive power of automata of different types\<close>
corollary existence_soft_iso_automaton_language:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using existence_soft_iso_automaton[OF assms] soft_iso_correctness[OF assms(1)] by blast

corollary existence_soft_iso_automaton_deterministic_complete_language:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "deterministic_complete_property \<A>" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
  using existence_soft_iso_automaton[OF assms(1,3)] soft_iso_correctness[OF assms(1)] soft_iso_deterministic_complete_property[OF assms(1,2)] by fast

theorem expressive_power_state_types:
  assumes "infinite (UNIV :: 's states)" "infinite (UNIV :: 't states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (\<A> :: ('t, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}"
  using existence_soft_iso_automaton_language[OF _ assms(2)] existence_soft_iso_automaton_language[OF _ assms(1)] by blast

end