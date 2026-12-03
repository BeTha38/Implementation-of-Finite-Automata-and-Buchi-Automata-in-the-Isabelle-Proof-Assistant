theory finite_automata_iterative_approaches

imports finite_automata_deterministic_complete_minimization

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Extraction of the unique run of a deterministic complete automaton\<close>
fun return_run_helper :: "'s state \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a word \<Rightarrow> 's run" where
  "return_run_helper s1 \<A> [] = []" |
  "return_run_helper s1 \<A> (a # word) = (THE s2 . s2 \<in> states \<A> \<and> (s1, a, s2) \<in> transitions \<A>) # return_run_helper (THE s2 . s2 \<in> states \<A> \<and> (s1, a, s2) \<in> transitions \<A>) \<A> word"

definition return_run :: "'a word \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 's run" where "return_run word \<A> = (initial_state \<A>) # return_run_helper (initial_state \<A>) \<A> word"

lemma return_run_left:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "word_well_defined word (alphabet \<A>)"
  shows "run_well_defined (return_run word \<A>) \<A> word"
proof -
  {
    fix s assume "s \<in> states \<A>" "word_well_defined word (alphabet \<A>)"
    hence "pseudo_run_well_defined (s # return_run_helper s \<A> word) \<A> s word"
    proof (induction word arbitrary: s)
      case Nil thus ?case unfolding pseudo_run_well_defined_def by auto
    next
      case (Cons a word)
      have props: "a \<in> alphabet \<A>" "s \<in> states \<A>" "word_well_defined word (alphabet \<A>)" using Cons.prems unfolding word_well_defined_def by auto
      have unique: "\<exists>! s' . s' \<in> states \<A> \<and> (s, a, s') \<in> transitions \<A>" using props(1,2) assms(2) unfolding deterministic_complete_property_def by auto
      obtain s' where s': "(THE t . t \<in> states \<A> \<and> (s, a, t) \<in> transitions \<A>) = s'" "s' \<in> states \<A>" "(s, a, s') \<in> transitions \<A>" using theI'[OF unique] by blast
      show ?case using s'(1) prun_well_defined_induction_cons[OF assms(1) Cons.IH[OF s'(2) props(3)] s'(3)] by simp
    qed
  }
  hence "pseudo_run_well_defined (initial_state \<A> # return_run_helper (initial_state \<A>) \<A> word) \<A> (initial_state \<A>) word" using assms(1,3) unfolding automaton_well_defined_def by blast
  thus ?thesis unfolding return_run_def run_well_defined_def by simp
qed

lemma return_run_right:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "run_well_defined run \<A> word"
  shows "run = return_run word \<A> \<and> word_well_defined word (alphabet \<A>)"
proof
  show word: "word_well_defined word (alphabet \<A>)" using well_defined_implies_word_well_defined[OF assms(1) assms(3)[unfolded run_well_defined_def]] .
  show "run = return_run word \<A>" using return_run_left[OF assms(1,2) word] exists_unique_run_for_deterministic_complete_automaton[OF assms(1,2) word] assms(3) by auto
qed

text \<open>Characterization of runs in deterministic complete automata\<close>
theorem return_run_iff:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "run_well_defined run \<A> word \<longleftrightarrow> run = return_run word \<A> \<and> word_well_defined word (alphabet \<A>)"
  using return_run_left[OF assms, of word] return_run_right[OF assms, of run word] by blast




text \<open>Iterative computation of reachable states\<close>
fun reachable_states_iterative_helper :: "nat \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 's states \<Rightarrow> 's states" where
  "reachable_states_iterative_helper 0 \<A> S = S" |
  "reachable_states_iterative_helper (Suc n) \<A> S = S \<union> reachable_states_iterative_helper n \<A> {s2 \<in> states \<A> . \<exists> s1 a . s1 \<in> S \<and> (s1, a, s2) \<in> transitions \<A>}"

definition reachable_states_iterative :: "('s, 'a) automaton \<Rightarrow> 's states" where "reachable_states_iterative \<A> = reachable_states_iterative_helper (card (states \<A>) - 1) \<A> {initial_state \<A>}"

lemma reachable_iterative_implies_bounded_run:
  assumes "automaton_well_defined \<A>" "s \<in> reachable_states_iterative \<A>"
  shows "\<exists> run word . run_well_defined run \<A> word \<and> last run = s \<and> length run \<le> card (states \<A>)"
proof -
  {
    fix n S s assume "\<forall> s \<in> S . reachable_state s \<A>" "s \<in> reachable_states_iterative_helper n \<A> S"
    hence "reachable_state s \<A>"
    proof (induction n arbitrary: S s)
      case 0 thus ?case by simp
    next
      case (Suc n)
      have S': "\<forall> s' \<in> {s2 \<in> states \<A> . \<exists> s1 a . s1 \<in> S \<and> (s1, a, s2) \<in> transitions \<A>} . reachable_state s' \<A>" using reachable_state_successor[OF Suc.prems(1)[rule_format]] by blast
      show ?case using Suc.prems Suc.IH[OF S', of s] by (cases "s \<in> S") auto
    qed
  }
  moreover have "\<forall> s \<in> {initial_state \<A>} . reachable_state s \<A>" using initial_state_is_reachable[OF assms(1)] by auto
  ultimately have "reachable_state s \<A>" using assms(2) unfolding reachable_states_iterative_def by blast
  thus ?thesis using existence_bounded_run[OF assms(1)] unfolding reachable_state_def by blast
qed

lemma reachable_iterative_helper_successor:
  assumes "automaton_well_defined \<A>" "s' \<in> reachable_states_iterative_helper n \<A> S " "(s', a, s) \<in> transitions \<A>"
  shows "s \<in> reachable_states_iterative_helper (Suc n) \<A> S"
using assms(2,3) proof (induction n arbitrary: S s' s a) 
  case 0 thus ?case using transition_components_well_defined[OF assms(1) 0(2), THEN conjunct2, THEN conjunct2] by auto
next
  case (Suc n) show ?case using transition_components_well_defined[OF assms(1) Suc.prems(2), THEN conjunct2, THEN conjunct2] Suc.prems Suc.IH[OF _ Suc.prems(2), of "{s2 \<in> states \<A> . \<exists> s1 a . s1 \<in> S \<and> (s1, a, s2) \<in> transitions \<A>}"] by auto
qed

lemma bounded_run_implies_reachable_iterative:
  assumes "automaton_well_defined \<A>" "run_well_defined run \<A> word" "length run \<le> card (states \<A>)"
  shows "last run \<in> reachable_states_iterative \<A>"
proof - 
  {
    fix n assume "run_well_defined run \<A> word" "length run \<le> Suc n"
    hence in_reach: "last run \<in> reachable_states_iterative_helper n \<A> {initial_state \<A>}"
    proof (induction n arbitrary: run word)
      case 0
      hence "length run = Suc 0" "run ! 0 = initial_state \<A>" unfolding run_well_defined_def pseudo_run_well_defined_def by auto
      hence "last run = initial_state \<A>" by (cases run) auto
      thus ?case by auto
    next
      case (Suc n)
      have props: "length run = Suc (length word)" "run ! 0 = initial_state \<A>" using Suc.prems(1) unfolding run_well_defined_def pseudo_run_well_defined_def by auto
      show ?case
      proof (cases "length run = Suc 0")
        case True thus ?thesis using props by (cases run) auto
      next
        case False
        hence "run \<noteq> []" "word \<noteq> []" using props(1) by auto
        hence prem: "pseudo_run_well_defined (butlast run @ [last run]) \<A> (initial_state \<A>) (butlast word @ [last word])" using Suc.prems(1) unfolding run_well_defined_def by simp
        have split: "run_well_defined (butlast run) \<A> (butlast word)" "(last (butlast run), last word, last run) \<in> transitions \<A>" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by auto
        have len: "length (butlast run) \<le> Suc n" using Suc.prems(2) by force
        show ?thesis using reachable_iterative_helper_successor[OF assms(1) Suc.IH[OF split(1) len] split(2)] .
      qed
    qed
  }
  hence in_reach: "\<forall> n . run_well_defined run \<A> word \<and> length run \<le> Suc n \<longrightarrow> last run \<in> reachable_states_iterative_helper n \<A> {initial_state \<A>}" by blast
  have equi: "Suc (card (states \<A>) - 1) = card (states \<A>)" using well_defined_automaton_has_at_least_one_state[OF assms(1)] by simp
  show ?thesis using in_reach[rule_format, of "card (states \<A>) - 1", unfolded equi, OF conjI[OF assms(2,3)]] unfolding reachable_states_iterative_def by blast
qed

theorem reachable_iterative_iff_bounded_run:
  assumes "automaton_well_defined \<A>"
  shows "s \<in> reachable_states_iterative \<A> \<longleftrightarrow> (\<exists> run word. run_well_defined run \<A> word \<and> last run = s \<and> length run \<le> card (states \<A>))"
  using bounded_run_implies_reachable_iterative[OF assms] reachable_iterative_implies_bounded_run[OF assms, of s] by fast

text \<open>Correctness of the iterative reachable-state computation\<close>
theorem reachable_states_iterative_correctness:
  assumes "automaton_well_defined \<A>"
  shows "reachable_states \<A> = reachable_states_iterative \<A>"
  using existence_bounded_run[OF assms] reachable_iterative_iff_bounded_run[OF assms] unfolding reachable_states_def reachable_state_def by blast




text \<open>Iterative computation of epsilon closures\<close>
fun epsilon_closure_iterative_helper :: "nat \<Rightarrow> ('s, 'a + unit) automaton \<Rightarrow> 's states \<Rightarrow> 's states" where
  "epsilon_closure_iterative_helper 0 \<A> S = S" |
  "epsilon_closure_iterative_helper (Suc n) \<A> S = S \<union> epsilon_closure_iterative_helper n \<A> {s2 \<in> states \<A> . \<exists> s1 \<in> S . (s1, Inr(), s2) \<in> transitions \<A>}"

definition epsilon_closure_iterative :: "'s state \<Rightarrow> ('s, 'a + unit) automaton \<Rightarrow> 's states" where "epsilon_closure_iterative s \<A> = epsilon_closure_iterative_helper (card (states \<A>) - 1) \<A> {s}"

lemma epsilon_iterative_implies_connected: 
  assumes "automaton_well_defined \<A>" "s' \<in> states \<A>" "s \<in> epsilon_closure_iterative s' \<A>"
  shows "epsilon_connected s' \<A> s"
proof -
  {
    fix n S s assume "\<forall> s \<in> S . epsilon_connected s' \<A> s" "s \<in> epsilon_closure_iterative_helper n \<A> S"
    hence "epsilon_connected s' \<A> s"
    proof (induction n arbitrary: S s)
      case 0 thus ?case by simp
    next
      case (Suc n)
      have S': "\<forall> s \<in> {s2 \<in> states \<A> . \<exists> s1 \<in> S . (s1, Inr(), s2) \<in> transitions \<A>} . epsilon_connected s' \<A> s" using epsilon_connected_successor[OF Suc.prems(1)[rule_format]] by blast
      show ?case using Suc.prems Suc.IH[OF S', of s] by (cases "s \<in> S") auto
    qed
  }
  moreover have "\<forall> s \<in> {s'} . epsilon_connected s' \<A> s" using epsilon_connected_reflexivity[OF assms(2)] by auto
  ultimately show ?thesis using assms(3) unfolding epsilon_closure_iterative_def by blast
qed

lemma epsilon_iterative_implies_bounded_run:
  assumes "automaton_well_defined \<A>" "s' \<in> states \<A>" "s \<in> epsilon_closure_iterative s' \<A>"
  shows "\<exists> eps_run word . pseudo_run_well_defined eps_run \<A> s' word \<and> last eps_run = s \<and> length eps_run \<le> card (states \<A>) \<and> set word \<subseteq> {Inr()}"
proof -
  obtain eps_run where eps_run: "epsilon_pseudo_run_well_defined eps_run \<A> s'" "last eps_run = s" using epsilon_iterative_implies_connected[OF assms] unfolding epsilon_connected_def by blast
  have prun: "pseudo_run_well_defined eps_run \<A> s' (replicate (length eps_run - 1) (Inr()))" using eps_run(1) unfolding epsilon_pseudo_run_well_defined_def .
  obtain eps_run' word' where bounded: "pseudo_run_well_defined eps_run' \<A> s' word'" "last eps_run' = last eps_run" "length eps_run' \<le> card (states \<A>)" "set word' \<subseteq> set (replicate (length eps_run - 1) (Inr()))" using existence_bounded_pseudo_run[OF assms(1) prun] by blast
  have "set word' \<subseteq> {Inr()}" using bounded(4) by force
  thus ?thesis using bounded(1-3)[unfolded eps_run(2)] by blast
qed

lemma epsilon_iterative_helper_successor:
  assumes "automaton_well_defined \<A>" "s' \<in> epsilon_closure_iterative_helper n \<A> S" "(s', Inr(), s) \<in> transitions \<A>"
  shows "s \<in> epsilon_closure_iterative_helper (Suc n) \<A> S"
using assms(2,3) proof (induction n arbitrary: S s' s)
  case 0 thus ?case using transition_components_well_defined[OF assms(1) 0(2), THEN conjunct2, THEN conjunct2] by auto
next
  case (Suc n) show ?case using transition_components_well_defined[OF assms(1) Suc.prems(2), THEN conjunct2, THEN conjunct2] Suc.prems Suc.IH[OF _ Suc.prems(2), of "{s2 \<in> states \<A> . \<exists> s1 \<in> S . (s1, Inr(), s2) \<in> transitions \<A>}"] by auto
qed

lemma bounded_epsilon_run_implies_iterative:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined eps_run \<A> s' word" "set word \<subseteq> {Inr()}" "length eps_run \<le> card (states \<A>)"
  shows "last eps_run \<in> epsilon_closure_iterative s' \<A>"
proof -
  {
    fix n assume "pseudo_run_well_defined eps_run \<A> s' word" "set word \<subseteq> {Inr()}" "length eps_run \<le> Suc n"
    hence "last eps_run \<in> epsilon_closure_iterative_helper n \<A> {s'}"
    proof (induction n arbitrary: eps_run word s')
      case 0
      hence "length eps_run = Suc 0" "eps_run ! 0 = s'" unfolding pseudo_run_well_defined_def by auto
      hence "last eps_run = s'" by (cases eps_run) auto
      thus ?case by auto
    next
      case (Suc n)
      have props: "length eps_run = Suc (length word)" "eps_run ! 0 = s'" using Suc.prems(1) unfolding pseudo_run_well_defined_def by auto
      show ?case
      proof (cases "length eps_run = Suc 0")
        case True thus ?thesis using props by (cases eps_run) auto
      next
        case False
        hence nonempty: "eps_run \<noteq> []" "word \<noteq> []" using props(1) by auto
        hence prem: "pseudo_run_well_defined (butlast eps_run @ [last eps_run]) \<A> s' (butlast word @ [last word])" using Suc.prems(1) by simp
        have last_word: "last word = Inr()" using Suc.prems(2) nonempty(2) by force
        have split: "pseudo_run_well_defined (butlast eps_run) \<A> s' (butlast word)" "(last (butlast eps_run), Inr(), last eps_run) \<in> transitions \<A>" using prun_well_defined_snoc[OF prem, unfolded last_word] by auto
        have subset: "set (butlast word) \<subseteq> {Inr()}" using Suc.prems(2) by (cases word rule: rev_cases) auto
        have len: "length (butlast eps_run) \<le> Suc n" using Suc.prems(3) by force
        show ?thesis using epsilon_iterative_helper_successor[OF assms(1) Suc.IH[OF split(1) subset len] split(2)] .
      qed
    qed
  }
  hence in_reach: "\<forall> n . pseudo_run_well_defined eps_run \<A> s' word \<and> set word \<subseteq> {Inr()} \<and> length eps_run \<le> Suc n \<longrightarrow> last eps_run \<in> epsilon_closure_iterative_helper n \<A> {s'}" by blast
  have equi: "Suc (card (states \<A>) - Suc 0) = card (states \<A>)" using well_defined_automaton_has_at_least_one_state[OF assms(1)] by simp
  show ?thesis using in_reach[rule_format, of "card (states \<A>) - Suc 0", unfolded equi, OF conjI[OF assms(2) conjI[OF assms(3,4)]]] unfolding epsilon_closure_iterative_def by simp
qed

theorem epsilon_closure_iterative_iff_bounded_run:
  assumes "automaton_well_defined \<A>" "s' \<in> states \<A>"
  shows "s \<in> epsilon_closure_iterative s' \<A> \<longleftrightarrow> (\<exists> eps_run word . pseudo_run_well_defined eps_run \<A> s' word \<and> last eps_run = s \<and> length eps_run \<le> card (states \<A>) \<and> set word \<subseteq> {Inr()})"
  using bounded_epsilon_run_implies_iterative[OF assms(1), of _ s'] epsilon_iterative_implies_bounded_run[OF assms, of s] by blast

text \<open>Correctness of the iterative epsilon-closure computation\<close>
theorem epsilon_closure_iterative_correctness:
  assumes "automaton_well_defined \<A>" "s' \<in> states \<A>"
  shows "epsilon_closure s' \<A> = epsilon_closure_iterative s' \<A>"
proof -
  {
    fix s assume "s \<in> epsilon_closure s' \<A>"
    then obtain eps_run where eps_run: "epsilon_pseudo_run_well_defined eps_run \<A> s'" "last eps_run = s" unfolding epsilon_closure_def epsilon_connected_def by blast
    obtain eps_run' word' where bounded: "pseudo_run_well_defined eps_run' \<A> s' word'" "last eps_run' = last eps_run" "length eps_run' \<le> card (states \<A>)" "set word' \<subseteq> set (replicate (length eps_run - 1) (Inr()))" using existence_bounded_pseudo_run[OF assms(1) eps_run(1)[unfolded epsilon_pseudo_run_well_defined_def]] by blast
    have "set word' \<subseteq> {Inr()}" using bounded(4) by force
    hence "s \<in> epsilon_closure_iterative s' \<A>" using epsilon_closure_iterative_iff_bounded_run[OF assms, of s] bounded(1-3)[unfolded eps_run(2)] by blast
  }
  hence "epsilon_closure s' \<A> \<subseteq> epsilon_closure_iterative s' \<A>" by blast
  thus ?thesis using epsilon_iterative_implies_connected[OF assms] unfolding epsilon_closure_def by fast
qed

end