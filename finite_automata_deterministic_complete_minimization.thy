theory finite_automata_deterministic_complete_minimization

imports finite_automata_concatenation_and_kleene_star

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Reachability in finite automata\<close>
definition reachable_state :: "'s state \<Rightarrow> ('s, 'a) automaton \<Rightarrow> bool" where "reachable_state s \<A> = (\<exists> word run . run_well_defined run \<A> word \<and> last run = s)"

definition reachable_states :: "('s, 'a) automaton \<Rightarrow> 's states" where "reachable_states \<A> = {s . reachable_state s \<A>}"

proposition reachable_states_subset_states:
  assumes "automaton_well_defined \<A>"
  shows "reachable_states \<A> \<subseteq> states \<A>"
  using last_of_prun_is_state[OF assms] unfolding reachable_state_def reachable_states_def run_well_defined_def by fast

proposition initial_state_is_reachable: 
  assumes "automaton_well_defined \<A>"
  shows "reachable_state (initial_state \<A>) \<A>"
proof - 
  have "run_well_defined [initial_state \<A>] \<A> []" using assms unfolding automaton_well_defined_def run_well_defined_def pseudo_run_well_defined_def by auto
  thus ?thesis unfolding reachable_state_def by fastforce
qed

theorem reachable_state_successor:
  assumes "reachable_state s1 \<A>" "(s1, a, s2) \<in> transitions \<A>"
  shows "reachable_state s2 \<A>"
proof -
  obtain word run where run: "pseudo_run_well_defined run \<A> (initial_state \<A>) word" "last run = s1" using assms(1) unfolding run_well_defined_def reachable_state_def by blast  
  show ?thesis using prun_well_defined_induction_snoc[OF run(1) assms(2)[folded run(2)]] unfolding reachable_state_def run_well_defined_def by fastforce
qed

theorem reachable_state_transitivity:
  assumes "reachable_state s1 \<A>" "pseudo_run_well_defined prun \<A> s1 word"
  shows "reachable_state (last prun) \<A>"
proof -
  obtain word' run' where run': "pseudo_run_well_defined run' \<A> (initial_state \<A>) word'" "last run' = s1" using assms(1) unfolding run_well_defined_def reachable_state_def by blast
  show ?thesis using pseudo_run_well_defined_append_tl[OF run'(1) assms(2)[folded run'(2)]] unfolding reachable_state_def run_well_defined_def by auto
qed

lemma reachable_states_of_pseudo_run:
  assumes "automaton_well_defined \<A>" "reachable_state s \<A>" "pseudo_run_well_defined prun \<A> s word"
  shows "set prun \<subseteq> reachable_states \<A>"
using assms(2,3) proof (induction word arbitrary: s prun)
  case Nil
  have "prun = [s]" using Nil.prems(2) unfolding pseudo_run_well_defined_def by (cases prun) auto
  thus ?case using Nil.prems(1) unfolding reachable_states_def by auto
next
  case (Cons a word)
  have prun: "prun = s # tl prun" using Cons.prems(2) unfolding pseudo_run_well_defined_def by (cases prun) auto
  hence prem: "pseudo_run_well_defined (s # tl prun) \<A> s (a # word)" using Cons.prems(2) by simp
  have split: "pseudo_run_well_defined (tl prun) \<A> (tl prun ! 0) word" "(s, a, tl prun ! 0) \<in> transitions \<A>" using prun_well_defined_cons[OF assms(1) prem] by auto
  show ?case using Cons.IH[OF reachable_state_successor[OF Cons.prems(1) split(2)] split(1)] Cons.prems(1) list.simps(15)[of s "tl prun", folded prun] unfolding reachable_states_def by auto
qed

text \<open>First minimization construction: removal of unreachable states\<close>
definition reachable_automaton :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) automaton" where
  "reachable_automaton \<A> = Automaton
    (reachable_states \<A>)
    (alphabet \<A>)
    {(s1, a, s2) \<in> transitions \<A> . reachable_state s1 \<A> \<and> reachable_state s2 \<A>}
    (initial_state \<A>)
    (accepting_states \<A> \<inter> reachable_states \<A>)"

lemma reachable_automaton_alphabet: "alphabet (reachable_automaton \<A>) = alphabet \<A>"
  unfolding reachable_automaton_def by auto

proposition reachable_automaton_states:
  assumes "automaton_well_defined \<A>"
  shows "states (reachable_automaton \<A>) \<subseteq> states \<A>"
  using reachable_states_subset_states[OF assms] unfolding reachable_automaton_def by simp

theorem reachable_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (reachable_automaton \<A>)"
  using assms rev_finite_subset[OF assms[unfolded automaton_well_defined_def, THEN conjunct1] reachable_automaton_states[OF assms]] transition_components_well_defined[OF assms] initial_state_is_reachable[OF assms] unfolding reachable_automaton_def reachable_states_def automaton_well_defined_def by auto

theorem reachable_automaton_deterministic_complete_property:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "deterministic_complete_property (reachable_automaton \<A>)"
proof -
  let ?\<A> = "reachable_automaton \<A>"
  {
    fix s1 a assume assm: "s1 \<in> states ?\<A>" "a \<in> alphabet ?\<A>"
    hence reach: "s1 \<in> states \<A>" "reachable_state s1 \<A>" "a \<in> alphabet \<A>" using reachable_states_subset_states[OF assms(1)] unfolding reachable_automaton_def reachable_states_def by auto
    obtain s2 where s2: "s2 \<in> states \<A>" "(s1, a, s2) \<in> transitions \<A>" "\<forall> s' \<in> states \<A> . (s1, a, s') \<in> transitions \<A> \<longrightarrow> s' = s2" using assms(2) reach(1,3) unfolding deterministic_complete_property_def by fastforce
    have "s2 \<in> states ?\<A>" "(s1, a, s2) \<in> transitions ?\<A>" using assm(1) s2(2) reachable_state_successor[OF reach(2) s2(2)] unfolding reachable_automaton_def reachable_states_def by force+    
    hence "\<exists>! s' \<in> states ?\<A> . (s1, a, s') \<in> transitions ?\<A>" using s2(3) reachable_states_subset_states[OF assms(1)] unfolding reachable_automaton_def reachable_states_def by auto
  }
  thus ?thesis unfolding deterministic_complete_property_def by force
qed

lemma reachable_automaton_pseudo_run_left:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun (reachable_automaton \<A>) s word"
  shows "pseudo_run_well_defined prun \<A> s word \<and> reachable_state s \<A>"
  using assms(2) reachable_states_subset_states[OF assms(1)] unfolding pseudo_run_well_defined_def reachable_automaton_def reachable_states_def by auto

lemma reachable_automaton_pseudo_run_right:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> s word" "reachable_state s \<A>"
  shows "pseudo_run_well_defined prun (reachable_automaton \<A>) s word"
proof -
  have props: "length prun = Suc (length word)" "\<forall> k < length word . (prun ! k, word ! k, prun ! Suc k) \<in> transitions \<A>" using assms(2) unfolding pseudo_run_well_defined_def by simp+
  {
    fix i assume i: "i < length word"
    hence "prun ! i \<in> set prun" "prun ! Suc i \<in> set prun" using props(1) by auto
    hence "reachable_state (prun ! i) \<A>" "reachable_state (prun ! Suc i) \<A>" using reachable_states_of_pseudo_run[OF assms(1,3,2)] unfolding reachable_states_def by fast+
    hence "(prun ! i, word ! i, prun ! Suc i) \<in> transitions (reachable_automaton \<A>)" using props(2)[rule_format, OF i] unfolding reachable_automaton_def by simp
  }
  thus ?thesis using assms(2,3) unfolding pseudo_run_well_defined_def reachable_automaton_def reachable_states_def by simp
qed

proposition reachable_automaton_pseudo_run_iff:
  assumes "automaton_well_defined \<A>"
  shows "pseudo_run_well_defined prun \<A> s word \<and> reachable_state s \<A> \<longleftrightarrow> pseudo_run_well_defined prun (reachable_automaton \<A>) s word"
  using reachable_automaton_pseudo_run_left[OF assms, of prun s word] reachable_automaton_pseudo_run_right[OF assms, of prun s word] by blast

corollary reachable_automaton_run_iff:
  assumes "automaton_well_defined \<A>"
  shows "run_well_defined run \<A> word \<longleftrightarrow> run_well_defined run (reachable_automaton \<A>) word"
  using initial_state_is_reachable[OF assms] reachable_automaton_pseudo_run_iff[OF assms, of run "initial_state \<A>" word] unfolding run_well_defined_def reachable_automaton_def by simp

theorem reachable_automaton_all_states_reachable:
  assumes "automaton_well_defined \<A>"
  shows "states (reachable_automaton \<A>) = reachable_states (reachable_automaton \<A>)"
proof
  show "reachable_states (reachable_automaton \<A>) \<subseteq> states (reachable_automaton \<A>)" using reachable_states_subset_states[OF reachable_automaton_well_defined[OF assms]] .
  {
    fix s assume "s \<in> states (reachable_automaton \<A>)"
    hence "reachable_state s \<A>" unfolding reachable_automaton_def reachable_states_def by auto
    then obtain word run where run: "run_well_defined run \<A> word" "last run = s" unfolding reachable_state_def by blast
    have "s \<in> reachable_states (reachable_automaton \<A>)" using run[unfolded reachable_automaton_run_iff[OF assms]] unfolding reachable_state_def reachable_states_def by blast
  }
  thus "states (reachable_automaton \<A>) \<subseteq> reachable_states (reachable_automaton \<A>)" by blast
qed

theorem reachable_automaton_idempotent:
  assumes "automaton_well_defined \<A>"
  shows "reachable_automaton \<A> = reachable_automaton (reachable_automaton \<A>)"
proof -
  let ?\<A> = "reachable_automaton \<A>"
  have "accepting_states ?\<A> = accepting_states ?\<A> \<inter> reachable_states ?\<A>" using reachable_automaton_well_defined[OF assms] reachable_automaton_all_states_reachable[OF assms] unfolding automaton_well_defined_def by fast
  moreover have "transitions ?\<A> = {(s1, a, s2) \<in> transitions ?\<A> . reachable_state s1 ?\<A> \<and> reachable_state s2 ?\<A>}" using transition_components_well_defined[OF reachable_automaton_well_defined[OF assms]] reachable_automaton_all_states_reachable[OF assms] unfolding reachable_states_def by fast
  ultimately show ?thesis using reachable_automaton_all_states_reachable[OF assms] unfolding reachable_automaton_def by force
qed

definition connected_automaton_property :: "('s, 'a) automaton \<Rightarrow> bool" where "connected_automaton_property \<A> = (\<forall> s \<in> states \<A> . reachable_state s \<A>)"

theorem reachable_automaton_connected:
  assumes "automaton_well_defined \<A>"
  shows "connected_automaton_property (reachable_automaton \<A>)"
  using reachable_automaton_all_states_reachable[OF assms] unfolding connected_automaton_property_def reachable_states_def by blast

text \<open>Language equivalence of the reachable automaton\<close>
theorem reachable_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "language_auto (reachable_automaton \<A>) = language_auto \<A>"
  using assms reachable_automaton_run_iff unfolding language_auto_def run_accepting_def reachable_automaton_def reachable_states_def reachable_state_def by auto

text \<open>Correctness of the reachable automaton construction\<close>
theorem reachable_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (reachable_automaton \<A>) \<and> alphabet (reachable_automaton \<A>) = alphabet \<A> \<and> language_auto (reachable_automaton \<A>) = language_auto \<A> \<and> connected_automaton_property (reachable_automaton \<A>)"
  using reachable_automaton_well_defined[OF assms] reachable_automaton_alphabet[of \<A>] reachable_automaton_language_correctness[OF assms] reachable_automaton_connected[OF assms] by blast

proposition unreachable_state_reduces_automaton:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "\<not> connected_automaton_property \<A>"
  shows "automaton_well_defined (reachable_automaton \<A>) \<and> deterministic_complete_property (reachable_automaton \<A>) \<and> alphabet (reachable_automaton \<A>) = alphabet \<A> \<and> language_auto \<A> = language_auto (reachable_automaton \<A>) \<and> card (states (reachable_automaton \<A>)) < card (states \<A>)"
proof -
  obtain s where s: "s \<in> states \<A>" "\<not> reachable_state s \<A>" using assms(3) unfolding connected_automaton_property_def by fast
  have "s \<notin> states (reachable_automaton \<A>)" using s(2) unfolding reachable_automaton_def reachable_states_def by auto
  hence sub: "states (reachable_automaton \<A>) \<subset> states \<A>" using reachable_automaton_states[OF assms(1)] s(1) by blast
  show ?thesis using reachable_automaton_correctness[OF assms(1)] reachable_automaton_deterministic_complete_property[OF assms(1,2)] psubset_card_mono[OF assms(1)[unfolded automaton_well_defined_def, THEN conjunct1] sub] by blast
qed




text \<open>Equivalence of states\<close>
definition accepting_from_state :: "'s state \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a word \<Rightarrow> bool" where "accepting_from_state s \<A> word = (\<exists> prun . pseudo_run_well_defined prun \<A> s word \<and> last prun \<in> accepting_states \<A>)"

definition equivalent_states :: "'s state \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> bool" where "equivalent_states s1 \<A> s2 = (\<forall> word . accepting_from_state s1 \<A> word \<longleftrightarrow> accepting_from_state s2 \<A> word)"

proposition equivalent_states_reflexivity: "equivalent_states s \<A> s"
  unfolding equivalent_states_def by blast

proposition equivalent_states_symmetry: "equivalent_states s1 \<A> s2 \<longleftrightarrow> equivalent_states s2 \<A> s1"
  unfolding equivalent_states_def by blast

proposition equivalent_states_transitivity: 
  assumes "equivalent_states s1 \<A> s2" "equivalent_states s2 \<A> s3"
  shows "equivalent_states s1 \<A> s3"
  using assms unfolding equivalent_states_def by auto

lemma accepting_from_state_Nil_iff:
  assumes "automaton_well_defined \<A>"
  shows "accepting_from_state s \<A> [] \<longleftrightarrow> s \<in> accepting_states \<A>"
proof
  assume "accepting_from_state s \<A> []"
  then obtain prun where prun: "pseudo_run_well_defined prun \<A> s []" "last prun \<in> accepting_states \<A>" unfolding accepting_from_state_def by blast
  have "prun = [s]" using prun(1) unfolding pseudo_run_well_defined_def by (cases prun) auto
  thus "s \<in> accepting_states \<A>" using prun(2) by simp
next
  assume assm: "s \<in> accepting_states \<A>"
  hence "s \<in> states \<A>" using assms unfolding automaton_well_defined_def by blast
  hence "pseudo_run_well_defined [s] \<A> s []" unfolding pseudo_run_well_defined_def by auto
  thus "accepting_from_state s \<A> []" using assm unfolding accepting_from_state_def by auto
qed

lemma accepting_from_state_Cons_iff:
  assumes "automaton_well_defined \<A>"
  shows "accepting_from_state s \<A> (a # word) \<longleftrightarrow> (\<exists> t . (s, a, t) \<in> transitions \<A> \<and> accepting_from_state t \<A> word)"
proof
  assume "accepting_from_state s \<A> (a # word)"
  then obtain prun where prun: "pseudo_run_well_defined prun \<A> s (a # word)" "last prun \<in> accepting_states \<A>" unfolding accepting_from_state_def by blast
  have "prun = s # tl prun" using prun(1) unfolding pseudo_run_well_defined_def by (cases prun) auto
  hence prem: "pseudo_run_well_defined (s # tl prun) \<A> s (a # word)" using prun(1) by simp
  have split: "pseudo_run_well_defined (tl prun) \<A> (tl prun ! 0) word" "(s, a, tl prun ! 0) \<in> transitions \<A>" using prun_well_defined_cons[OF assms prem] by auto
  have "last (tl prun) \<in> accepting_states \<A>" using prun unfolding pseudo_run_well_defined_def by (cases prun; cases "tl prun") auto
  hence "accepting_from_state (tl prun ! 0) \<A> word" using split(1) unfolding accepting_from_state_def by blast
  thus "\<exists> t . (s, a, t) \<in> transitions \<A> \<and> accepting_from_state t \<A> word" using split(2) by blast
next
  assume "\<exists> t . (s, a, t) \<in> transitions \<A> \<and> accepting_from_state t \<A> word"
  then obtain t where t: "(s, a, t) \<in> transitions \<A>" "accepting_from_state t \<A> word" by blast
  obtain prun where prun: "pseudo_run_well_defined prun \<A> t word" "last prun \<in> accepting_states \<A>" using t(2) unfolding accepting_from_state_def by blast
  hence props: "prun ! 0 = t" "last (s # prun) \<in> accepting_states \<A>" unfolding pseudo_run_well_defined_def by auto
  show "accepting_from_state s \<A> (a # word)" using props(2) prun_well_defined_induction_cons[OF assms prun(1)[folded props(1)] t(1)[folded props(1)]] unfolding accepting_from_state_def by blast
qed

proposition equivalent_states_accepting_iff:
  assumes "automaton_well_defined \<A>" "equivalent_states s1 \<A> s2"
  shows "s1 \<in> accepting_states \<A> \<longleftrightarrow> s2 \<in> accepting_states \<A>"
  using assms(2) accepting_from_state_Nil_iff[OF assms(1), of s1] accepting_from_state_Nil_iff[OF assms(1), of s2] unfolding equivalent_states_def by blast

text \<open>Automaton construction for merging equivalent states\<close>
definition equivalent_states_automaton :: "'s state \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> ('s , 'a) automaton" where
  "equivalent_states_automaton s1 \<A> s2 = Automaton
    (states \<A> - {s2})
    (alphabet \<A>)
    {(s1', a, if s2' = s2 then s1 else s2') | s1' a s2'. (s1', a, s2') \<in> transitions \<A> \<and> s1' \<noteq> s2}
    (if s2 = initial_state \<A> then s1 else initial_state \<A>)
    (accepting_states \<A> - {s2})"

lemma equivalent_states_automaton_alphabet: "alphabet (equivalent_states_automaton s1 \<A> s2) = alphabet \<A>"
  unfolding equivalent_states_automaton_def by simp

theorem equivalent_states_automaton_well_defined:
  assumes "automaton_well_defined \<A>" "s1 \<in> states \<A>" "s1 \<noteq> s2"
  shows "automaton_well_defined (equivalent_states_automaton s1 \<A> s2)"
proof - 
  let ?\<A> = "equivalent_states_automaton s1 \<A> s2"
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding automaton_well_defined_def equivalent_states_automaton_def by force+  
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    then obtain t where trans: "(s, a, t) \<in> transitions \<A>" "s \<noteq> s2" "s' = (if t = s2 then s1 else t)" unfolding equivalent_states_automaton_def by auto
    have "s \<in> states \<A>" "a \<in> alphabet \<A>" "t \<in> states \<A>" using transition_components_well_defined[OF assms(1) trans(1)] by auto
    hence "s \<in> states ?\<A>" "a \<in> alphabet ?\<A>" "s' \<in> states ?\<A>" using trans(2,3) assms(2,3) unfolding equivalent_states_automaton_def by fastforce+
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by force
qed

theorem equivalent_states_automaton_deterministic_complete_property:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "s1 \<in> states \<A>" "s1 \<noteq> s2"
  shows "deterministic_complete_property (equivalent_states_automaton s1 \<A> s2)"
proof -
  let ?\<A> = "equivalent_states_automaton s1 \<A> s2"
  {
    fix s a assume "s \<in> states ?\<A>" "a \<in> alphabet ?\<A>"
    hence props: "s \<in> states \<A>" "a \<in> alphabet \<A>" "s \<noteq> s2" unfolding equivalent_states_automaton_def by auto
    obtain t where t: "t \<in> states \<A>" "(s, a, t) \<in> transitions \<A>" using props(1,2) assms(2) unfolding deterministic_complete_property_def by blast
    hence "(if t = s2 then s1 else t) \<in> states ?\<A>" "(s, a, if t = s2 then s1 else t) \<in> transitions ?\<A>" using assms(3,4) props(3) unfolding equivalent_states_automaton_def by auto
    hence "\<exists> t \<in> states ?\<A> . (s, a, t) \<in> transitions ?\<A>" by blast
  }
  moreover {
    fix s a t1 t2 assume "(s, a, t1) \<in> transitions ?\<A>" "(s, a, t2) \<in> transitions ?\<A>"
    then obtain u v where uv: "(s, a, u) \<in> transitions \<A>" "t1 = (if u = s2 then s1 else u)" "(s, a, v) \<in> transitions \<A>" "t2 = (if v = s2 then s1 else v)" unfolding equivalent_states_automaton_def by auto
    have "s \<in> states \<A>" "a \<in> alphabet \<A>" "u \<in> states \<A>" "v \<in> states \<A>" using transition_components_well_defined[OF assms(1) uv(1)] transition_components_well_defined[OF assms(1) uv(3)] by blast+
    hence "u = v" using assms(2) uv(1,3) unfolding deterministic_complete_property_def by blast
    hence "t1 = t2" using uv(2,4) by blast
  }
  ultimately show ?thesis unfolding deterministic_complete_property_def by blast
qed

theorem equivalent_states_automaton_accepting_from_state_iff:
  assumes "automaton_well_defined \<A>" "equivalent_states s1 \<A> s2" "s1 \<in> states \<A>" "s1 \<noteq> s2" "s \<in> states \<A>" "s \<noteq> s2"
  shows "accepting_from_state s (equivalent_states_automaton s1 \<A> s2) word \<longleftrightarrow> accepting_from_state s \<A> word"
using assms(5,6) proof (induction word arbitrary: s)
  case Nil
  have iff: "s \<in> accepting_states (equivalent_states_automaton s1 \<A> s2) \<longleftrightarrow> s \<in> accepting_states \<A>" using Nil.prems(2) unfolding equivalent_states_automaton_def by auto
  show ?case using accepting_from_state_Nil_iff[OF equivalent_states_automaton_well_defined[OF assms(1,3,4)], of s, unfolded iff[folded accepting_from_state_Nil_iff[OF assms(1)]]] .
next
  let ?\<A> = "equivalent_states_automaton s1 \<A> s2"
  case (Cons a word)
  {
    fix u assume trans: "(s, a, u) \<in> transitions \<A>"
    have "accepting_from_state (if u = s2 then s1 else u) ?\<A> word \<longleftrightarrow> accepting_from_state u \<A> word"
    proof (cases "u = s2")
      case True thus ?thesis using Cons.IH[OF assms(3,4)] assms(2) unfolding equivalent_states_def by auto
    next
      case False thus ?thesis using Cons.IH[OF transition_components_well_defined[OF assms(1) trans, THEN conjunct2, THEN conjunct2] False] by simp
    qed
  }
  hence succ: "\<forall> u . (s, a, u) \<in> transitions \<A> \<longrightarrow> (accepting_from_state (if u = s2 then s1 else u) ?\<A> word \<longleftrightarrow> accepting_from_state u \<A> word)" by blast
  have trans: "\<forall> t . (s, a, t) \<in> transitions ?\<A> \<longleftrightarrow> (\<exists> u . (s, a, u) \<in> transitions \<A> \<and> t = (if u = s2 then s1 else u))" using Cons.prems(2) unfolding equivalent_states_automaton_def by auto
  have "(\<exists> t . (s, a, t) \<in> transitions ?\<A> \<and> accepting_from_state t ?\<A> word) \<longleftrightarrow> (\<exists> u . (s, a, u) \<in> transitions \<A> \<and> accepting_from_state u \<A> word)"
  proof
    assume "\<exists> t . (s, a, t) \<in> transitions ?\<A> \<and> accepting_from_state t ?\<A> word"
    then obtain t where t: "(s, a, t) \<in> transitions ?\<A>" "accepting_from_state t ?\<A> word" by blast
    then obtain u where u: "(s, a, u) \<in> transitions \<A>" "t = (if u = s2 then s1 else u)" using trans[rule_format, of t] by blast
    have "accepting_from_state u \<A> word" using succ[rule_format, OF u(1)] t(2) u(2) by simp
    thus "\<exists> u . (s, a, u) \<in> transitions \<A> \<and> accepting_from_state u \<A> word" using u(1) by blast
  next
    assume "\<exists> u . (s, a, u) \<in> transitions \<A> \<and> accepting_from_state u \<A> word"
    then obtain u where u: "(s, a, u) \<in> transitions \<A>" "accepting_from_state u \<A> word" by blast
    have "(s, a, if u = s2 then s1 else u) \<in> transitions ?\<A>" using trans[rule_format, of "if u = s2 then s1 else u"] u(1) by blast
    moreover have "accepting_from_state (if u = s2 then s1 else u) ?\<A> word" using succ[rule_format, OF u(1)] u(2) by simp
    ultimately show "\<exists> t . (s, a, t) \<in> transitions ?\<A> \<and> accepting_from_state t ?\<A> word" by blast
  qed
  thus ?case unfolding accepting_from_state_Cons_iff[OF equivalent_states_automaton_well_defined[OF assms(1,3,4)]] accepting_from_state_Cons_iff[OF assms(1)] by simp
qed

text \<open>Language equivalence of the equivalent states automaton\<close>
theorem equivalent_states_automaton_language_correctness:
  assumes "automaton_well_defined \<A>" "equivalent_states s1 \<A> s2" "s1 \<in> states \<A>" "s1 \<noteq> s2"
  shows "language_auto (equivalent_states_automaton s1 \<A> s2) = language_auto \<A>"
proof (rule set_eqI)
  fix word
  have init: "initial_state \<A> \<in> states \<A>" using assms(1) unfolding automaton_well_defined_def by blast
  show "word \<in> language_auto (equivalent_states_automaton s1 \<A> s2) \<longleftrightarrow> word \<in> language_auto \<A>"
  proof (cases "initial_state \<A> = s2")
    case True
    hence "initial_state (equivalent_states_automaton s1 \<A> s2) = s1" unfolding equivalent_states_automaton_def by simp
    moreover have "accepting_from_state s1 \<A> word \<longleftrightarrow> accepting_from_state s2 \<A> word" using assms(2) unfolding equivalent_states_def by blast
    ultimately show ?thesis using True equivalent_states_automaton_accepting_from_state_iff[OF assms(1-4) assms(3,4), of word] unfolding language_auto_def run_accepting_def run_well_defined_def accepting_from_state_def by auto
  next
    case False
    hence "initial_state (equivalent_states_automaton s1 \<A> s2) = initial_state \<A>" unfolding equivalent_states_automaton_def by simp
    thus ?thesis using equivalent_states_automaton_accepting_from_state_iff[OF assms(1-4) init False, of word] unfolding language_auto_def run_accepting_def run_well_defined_def accepting_from_state_def by auto
  qed
qed

text \<open>Correctness of the equivalent states automaton construction\<close>
theorem equivalent_states_automaton_correctness:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "equivalent_states s1 \<A> s2" "s1 \<in> states \<A>" "s1 \<noteq> s2"
  shows "automaton_well_defined (equivalent_states_automaton s1 \<A> s2) \<and> deterministic_complete_property (equivalent_states_automaton s1 \<A> s2) \<and> alphabet (equivalent_states_automaton s1 \<A> s2) = alphabet \<A> \<and> language_auto (equivalent_states_automaton s1 \<A> s2) = language_auto \<A>"
  using equivalent_states_automaton_well_defined[OF assms(1,4,5)] equivalent_states_automaton_deterministic_complete_property[OF assms(1,2,4,5)] equivalent_states_automaton_alphabet[of s1 \<A> s2] equivalent_states_automaton_language_correctness[OF assms(1,3-5)] by blast

proposition equivalent_states_reduce_automaton:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "equivalent_states s1 \<A> s2" "s1 \<in> states \<A>" "s2 \<in> states \<A>" "s1 \<noteq> s2"
  shows "automaton_well_defined (equivalent_states_automaton s1 \<A> s2) \<and> deterministic_complete_property (equivalent_states_automaton s1 \<A> s2) \<and> alphabet (equivalent_states_automaton s1 \<A> s2) = alphabet \<A> \<and> language_auto \<A> = language_auto (equivalent_states_automaton s1 \<A> s2) \<and> card (states (equivalent_states_automaton s1 \<A> s2)) < card (states \<A>)"
proof -
  have sub: "states (equivalent_states_automaton s1 \<A> s2) \<subset> states \<A>" using assms(5) unfolding equivalent_states_automaton_def by auto
  show ?thesis using equivalent_states_automaton_correctness[OF assms(1-4,6)] psubset_card_mono[OF assms(1)[unfolded automaton_well_defined_def, THEN conjunct1] sub] by blast
qed

definition distinguishable_automaton_property :: "('s, 'a) automaton \<Rightarrow> bool" where "distinguishable_automaton_property \<A> = (\<nexists> s1 s2 . s1 \<in> states \<A> \<and> s2 \<in> states \<A> \<and> equivalent_states s1 \<A> s2 \<and> s1 \<noteq> s2)"




text \<open>Minimality among deterministic complete automata\<close>
definition minimal_deterministic_complete_property :: "('s, 'a) automaton \<Rightarrow> bool" where "minimal_deterministic_complete_property \<A> = (automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> (\<nexists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A> \<and> card (states \<A>') < card (states \<A>)))"

theorem minimal_automaton_connected_and_distinguishable:
  assumes "minimal_deterministic_complete_property \<A>"
  shows "connected_automaton_property \<A> \<and> distinguishable_automaton_property \<A>"
proof -
  have props: "automaton_well_defined \<A>" "deterministic_complete_property \<A>" using assms unfolding minimal_deterministic_complete_property_def by auto
  have "connected_automaton_property \<A>" using unreachable_state_reduces_automaton[OF props] assms unfolding minimal_deterministic_complete_property_def by blast
  moreover have "distinguishable_automaton_property \<A>" using equivalent_states_reduce_automaton[OF props] assms unfolding distinguishable_automaton_property_def minimal_deterministic_complete_property_def by blast
  ultimately show ?thesis by blast
qed

text \<open>Equivalence of states between automata\<close>
definition equivalent_states_between_automata :: "'s state \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 't state \<Rightarrow> ('t, 'a) automaton \<Rightarrow> bool" where "equivalent_states_between_automata s1 \<A>1 s2 \<A>2 = (\<forall> word . accepting_from_state s1 \<A>1 word \<longleftrightarrow> accepting_from_state s2 \<A>2 word)"

proposition equivalent_states_between_automata_reflexivity: "equivalent_states_between_automata s \<A> s \<A>"
  unfolding equivalent_states_between_automata_def by simp

proposition equivalent_states_between_automata_symmetry: "equivalent_states_between_automata s1 \<A>1 s2 \<A>2 \<longleftrightarrow> equivalent_states_between_automata s2 \<A>2 s1 \<A>1"
  unfolding equivalent_states_between_automata_def by blast

proposition equivalent_states_between_automata_transitivity:
  assumes "equivalent_states_between_automata s1 \<A>1 s2 \<A>2" "equivalent_states_between_automata s2 \<A>2 s3 \<A>3"
  shows "equivalent_states_between_automata s1 \<A>1 s3 \<A>3"
  using assms unfolding equivalent_states_between_automata_def by blast

proposition equivalent_states_between_automata_same_automaton: "equivalent_states_between_automata s1 \<A> s2 \<A> \<longleftrightarrow> equivalent_states s1 \<A> s2"
  unfolding equivalent_states_between_automata_def equivalent_states_def by blast

lemma initial_states_equivalent:
  assumes "language_auto \<A>1 = language_auto \<A>2"
  shows "equivalent_states_between_automata (initial_state \<A>1) \<A>1 (initial_state \<A>2) \<A>2"
  using assms unfolding equivalent_states_between_automata_def accepting_from_state_def language_auto_def run_accepting_def run_well_defined_def by auto

lemma successors_equivalent:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "deterministic_complete_property \<A>1" "deterministic_complete_property \<A>2" "(t1, a, s1) \<in> transitions \<A>1" "(t2, a, s2) \<in> transitions \<A>2" "equivalent_states_between_automata t1 \<A>1 t2 \<A>2"
  shows "equivalent_states_between_automata s1 \<A>1 s2 \<A>2"
proof -
  {
    fix word
    have "accepting_from_state s1 \<A>1 word \<longleftrightarrow> accepting_from_state t1 \<A>1 (a # word)"
    proof
      assume "accepting_from_state s1 \<A>1 word"
      thus "accepting_from_state t1 \<A>1 (a # word)" using assms(5) accepting_from_state_Cons_iff[OF assms(1), of t1 a word] by blast
    next
      assume assm: "accepting_from_state t1 \<A>1 (a # word)"
      obtain s where s: "(t1, a, s) \<in> transitions \<A>1" "accepting_from_state s \<A>1 word" using assm[unfolded accepting_from_state_Cons_iff[OF assms(1)]] by blast
      have "t1 \<in> states \<A>1" "a \<in> alphabet \<A>1" "s1 \<in> states \<A>1" "s \<in> states \<A>1" using transition_components_well_defined[OF assms(1) s(1)] transition_components_well_defined[OF assms(1,5)] by blast+
      hence equi: "s = s1" using assms(3,5) s(1) unfolding deterministic_complete_property_def by blast
      show "accepting_from_state s1 \<A>1 word" using s(2)[unfolded equi] .
    qed
    also have "... \<longleftrightarrow> accepting_from_state t2 \<A>2 (a # word)" using assms(7) unfolding equivalent_states_between_automata_def by blast
    also have "... \<longleftrightarrow> accepting_from_state s2 \<A>2 word"
    proof
      assume assm: "accepting_from_state t2 \<A>2 (a # word)"
      obtain s where s: "(t2, a, s) \<in> transitions \<A>2" "accepting_from_state s \<A>2 word" using assm[unfolded accepting_from_state_Cons_iff[OF assms(2)]] by blast
      have "t2 \<in> states \<A>2" "a \<in> alphabet \<A>2" "s2 \<in> states \<A>2" "s \<in> states \<A>2" using transition_components_well_defined[OF assms(2) s(1)] transition_components_well_defined[OF assms(2,6)] by blast+
      hence equi: "s = s2" using assms(4,6) s(1) unfolding deterministic_complete_property_def by blast
      show "accepting_from_state s2 \<A>2 word" using s(2)[unfolded equi] .
    next
      assume "accepting_from_state s2 \<A>2 word"
      thus "accepting_from_state t2 \<A>2 (a # word)" using assms(6) accepting_from_state_Cons_iff[OF assms(2), of t2 a word] by blast
    qed
    finally have "accepting_from_state s1 \<A>1 word \<longleftrightarrow> accepting_from_state s2 \<A>2 word" .
  }
  thus ?thesis unfolding equivalent_states_between_automata_def by blast
qed

proposition connected_automaton_property_equivalent_states:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "deterministic_complete_property \<A>1" "deterministic_complete_property \<A>2" "connected_automaton_property \<A>1" "alphabet \<A>1 = alphabet \<A>2" "language_auto \<A>1 = language_auto \<A>2"
  shows "\<forall> s1 \<in> states \<A>1 . \<exists> s2 \<in> states \<A>2 . equivalent_states_between_automata s1 \<A>1 s2 \<A>2"
proof
  fix s1 assume "s1 \<in> states \<A>1"
  hence "reachable_state s1 \<A>1" using assms(5) unfolding connected_automaton_property_def by blast
  then obtain word run1 where run1: "run_well_defined run1 \<A>1 word" "last run1 = s1" unfolding reachable_state_def by blast
  obtain run2 where run2: "run_well_defined run2 \<A>2 word" using exists_unique_run_for_deterministic_complete_automaton[OF assms(2,4) well_defined_implies_word_well_defined[OF assms(1) run1(1)[unfolded run_well_defined_def], unfolded assms(6)]] by blast
  have equivalent: "equivalent_states_between_automata (last run1) \<A>1 (last run2) \<A>2"
  using run1(1) run2 proof (induction word arbitrary: run1 run2 rule: rev_induct)
    case Nil
    hence "run1 = [initial_state \<A>1] \<and> run2 = [initial_state \<A>2]" unfolding run_well_defined_def pseudo_run_well_defined_def by (cases run1; cases run2) auto
    thus ?case using initial_states_equivalent[OF assms(7)] by auto
  next
    case (snoc a word)
    have "run1 \<noteq> []" "run2 \<noteq> []" using snoc.prems unfolding run_well_defined_def pseudo_run_well_defined_def by auto
    hence prem: "pseudo_run_well_defined (butlast run1 @ [last run1]) \<A>1 (initial_state \<A>1) (word @ [a])" "pseudo_run_well_defined (butlast run2 @ [last run2]) \<A>2 (initial_state \<A>2) (word @ [a])" using snoc.prems unfolding run_well_defined_def by auto
    have run: "run_well_defined (butlast run1) \<A>1 word" "(last (butlast run1), a, last run1) \<in> transitions \<A>1" "run_well_defined (butlast run2) \<A>2 word" "(last (butlast run2), a, last run2) \<in> transitions \<A>2" using prun_well_defined_snoc[OF prem(1)] prun_well_defined_snoc[OF prem(2)] unfolding run_well_defined_def by auto
    show ?case using successors_equivalent[OF assms(1-4) run(2,4) snoc.IH[OF run(1,3)]] .
  qed
  show "\<exists> s2 \<in> states \<A>2 . equivalent_states_between_automata s1 \<A>1 s2 \<A>2" using equivalent[unfolded run1(2)] last_of_prun_is_state[OF assms(2) run2[unfolded run_well_defined_def]] by blast
qed

corollary connected_automaton_property_equivalent_states_unique:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "deterministic_complete_property \<A>1" "deterministic_complete_property \<A>2" "connected_automaton_property \<A>1" "distinguishable_automaton_property \<A>2" "alphabet \<A>1 = alphabet \<A>2" "language_auto \<A>1 = language_auto \<A>2"
  shows "\<forall> s1 \<in> states \<A>1 . \<exists>! s2 \<in> states \<A>2 . equivalent_states_between_automata s1 \<A>1 s2 \<A>2"
proof
  fix s1 assume s1: "s1 \<in> states \<A>1"
  have "s2 \<in> states \<A>2 \<and> s2' \<in> states \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 s2 \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 s2' \<A>2 \<longrightarrow> s2 = s2'" for s2 s2' using equivalent_states_between_automata_transitivity[of s2 \<A>2 s1 \<A>1 s2' \<A>2, unfolded equivalent_states_between_automata_symmetry[of _ \<A>2 s1] equivalent_states_between_automata_same_automaton[of _ \<A>2]] assms(6) unfolding distinguishable_automaton_property_def by blast
  thus "\<exists>! s2 \<in> states \<A>2 . equivalent_states_between_automata s1 \<A>1 s2 \<A>2" using connected_automaton_property_equivalent_states[OF assms(1-5,7,8), rule_format, OF s1] by blast
qed

lemma existence_states_pigeonhole:
  assumes "finite (states \<A>1)" "finite (states \<A>2)" "card (states \<A>2) < card (states \<A>1)" "\<forall> s1 \<in> states \<A>1 . \<exists> s2 \<in> states \<A>2 . equivalent_states_between_automata s1 \<A>1 s2 \<A>2"
  shows "\<exists> s1 s2 s3 . s1 \<in> states \<A>1 \<and> s2 \<in> states \<A>1 \<and> s3 \<in> states \<A>2 \<and> s1 \<noteq> s2 \<and> equivalent_states_between_automata s1 \<A>1 s3 \<A>2 \<and> equivalent_states_between_automata s2 \<A>1 s3 \<A>2"
proof -
  obtain f where f: "\<forall> s1 \<in> states \<A>1 . f s1 \<in> states \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 (f s1) \<A>2" using assms(4) by metis
  hence sub: "image f (states \<A>1) \<subseteq> states \<A>2" by blast
  have card: "card (image f (states \<A>1)) < card (states \<A>1)" using card_mono[OF assms(2) sub] assms(3) by linarith
  obtain s1 s2 where vars: "s1 \<in> states \<A>1" "s2 \<in> states \<A>1" "s1 \<noteq> s2" "f s1 = f s2" using pigeonhole[OF card] unfolding inj_on_def by blast
  show ?thesis using vars(1-3) f[rule_format, OF vars(1)] f[rule_format, OF vars(2), folded vars(4)] by blast
qed

lemma reachable_automaton_accepting_from_state_iff:
  assumes "automaton_well_defined \<A>" "reachable_state s \<A>"
  shows "accepting_from_state s (reachable_automaton \<A>) word \<longleftrightarrow> accepting_from_state s \<A> word"
proof
  assume "accepting_from_state s (reachable_automaton \<A>) word"
  then obtain prun where prun: "pseudo_run_well_defined prun (reachable_automaton \<A>) s word" "last prun \<in> accepting_states (reachable_automaton \<A>)" unfolding accepting_from_state_def by blast
  have "pseudo_run_well_defined prun \<A> s word" using reachable_automaton_pseudo_run_left[OF assms(1) prun(1)] by blast
  moreover have "last prun \<in> accepting_states \<A>" using prun(2) unfolding reachable_automaton_def by auto
  ultimately show "accepting_from_state s \<A> word" unfolding accepting_from_state_def by blast
next
  assume "accepting_from_state s \<A> word"
  then obtain prun where prun: "pseudo_run_well_defined prun \<A> s word" "last prun \<in> accepting_states \<A>" unfolding accepting_from_state_def by blast
  have "last prun \<in> accepting_states (reachable_automaton \<A>)" using reachable_state_transitivity[OF assms(2) prun(1)] prun(2) unfolding reachable_automaton_def reachable_states_def by auto
  thus "accepting_from_state s (reachable_automaton \<A>) word" using reachable_automaton_pseudo_run_right[OF assms(1) prun(1) assms(2)] unfolding accepting_from_state_def by blast
qed

lemma reachable_automaton_distinguishable:
  assumes "automaton_well_defined \<A>" "distinguishable_automaton_property \<A>"
  shows "distinguishable_automaton_property (reachable_automaton \<A>)"
proof (rule ccontr)
  assume "\<not> distinguishable_automaton_property (reachable_automaton \<A>)"
  then obtain s1 s2 where states: "s1 \<in> states (reachable_automaton \<A>)" "s2 \<in> states (reachable_automaton \<A>)" "equivalent_states s1 (reachable_automaton \<A>) s2" "s1 \<noteq> s2" unfolding distinguishable_automaton_property_def by blast
  have reach: "reachable_state s1 \<A>" "reachable_state s2 \<A>" using states(1,2) unfolding reachable_automaton_def reachable_states_def by auto
  have "s1 \<in> states \<A>" "s2 \<in> states \<A>" using reachable_automaton_states[OF assms(1)] states(1,2) by blast+
  moreover have "equivalent_states s1 \<A> s2" using states(3) reachable_automaton_accepting_from_state_iff[OF assms(1) reach(1)] reachable_automaton_accepting_from_state_iff[OF assms(1) reach(2)] unfolding equivalent_states_def by blast
  ultimately show False using assms(2) states(4) unfolding distinguishable_automaton_property_def by blast
qed

theorem existence_smaller_connected_distinguishable_automaton:
  assumes "automaton_well_defined (\<A> :: ('s, 'a) automaton)" "deterministic_complete_property \<A>"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A> \<and> connected_automaton_property \<A>' \<and> distinguishable_automaton_property \<A>' \<and> card (states \<A>') \<le> card (states \<A>)"
proof -
  have "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A> \<and> distinguishable_automaton_property \<A>' \<and> card (states \<A>') \<le> card (states \<A>)"
  using assms proof (induction "card (states \<A>)" arbitrary: \<A>)
    case 0 show ?case using 0(1,2) unfolding automaton_well_defined_def by auto
  next
    case (Suc n) show ?case
    proof (cases "distinguishable_automaton_property \<A>")
      case True thus ?thesis using Suc.prems by blast
    next
      case False
      then obtain s1 s2 where states: "s1 \<in> states \<A>" "s2 \<in> states \<A>" "equivalent_states s1 \<A> s2" "s1 \<noteq> s2" unfolding distinguishable_automaton_property_def by blast
      let ?\<A> = "equivalent_states_automaton s1 \<A> s2"
      have props: "automaton_well_defined ?\<A>" "deterministic_complete_property ?\<A>" "alphabet ?\<A> = alphabet \<A>" "language_auto ?\<A> = language_auto \<A>" using equivalent_states_automaton_correctness[OF Suc.prems states(3,1,4)] by blast+
      have "states ?\<A> = states \<A> - {s2}" unfolding equivalent_states_automaton_def by simp
      hence card: "n = card (states ?\<A>)" using states(2) Suc.hyps(2) by force
      hence card_smaller: "card (states ?\<A>) < card (states \<A>)" using Suc.hyps(2) by linarith
      obtain \<A>' :: "('s, 'a) automaton" where smaller: "automaton_well_defined \<A>'" "deterministic_complete_property \<A>'" "alphabet \<A>' = alphabet \<A>" "language_auto \<A>' = language_auto \<A>" "distinguishable_automaton_property \<A>'" "card (states \<A>') \<le> card (states ?\<A>)" using Suc.hyps(1)[OF card props(1,2), unfolded props(3,4)] by blast
      have "card (states \<A>') \<le> card (states \<A>)" using smaller(6) card_smaller by linarith
      thus ?thesis using smaller(1-5) by blast
    qed
  qed
  then obtain \<A>' :: "('s, 'a) automaton" where dist: "automaton_well_defined \<A>'" "deterministic_complete_property \<A>'" "alphabet \<A>' = alphabet \<A>" "language_auto \<A>' = language_auto \<A>" "distinguishable_automaton_property \<A>'" "card (states \<A>') \<le> card (states \<A>)" by blast
  have "card (states (reachable_automaton \<A>')) \<le> card (states \<A>)" using card_mono[OF dist(1)[unfolded automaton_well_defined_def, THEN conjunct1] reachable_automaton_states[OF dist(1)]] dist(6) by linarith
  thus ?thesis using reachable_automaton_correctness[OF dist(1), unfolded dist(3,4)] reachable_automaton_deterministic_complete_property[OF dist(1,2)] reachable_automaton_distinguishable[OF dist(1,5)] by blast
qed

theorem connected_and_distinguishable_automaton_minimal: 
  assumes "automaton_well_defined (\<A> :: ('s, 'a) automaton)" "deterministic_complete_property \<A>" "connected_automaton_property \<A>" "distinguishable_automaton_property \<A>"
  shows "minimal_deterministic_complete_property \<A>"
proof (rule ccontr)
  assume "\<not> minimal_deterministic_complete_property \<A>"
  then obtain \<A>' :: "('s, 'a) automaton" where small: "automaton_well_defined \<A>'" "deterministic_complete_property \<A>'" "alphabet \<A>' = alphabet \<A>" "language_auto \<A>' = language_auto \<A>" "card (states \<A>') < card (states \<A>)" using assms(1,2) unfolding minimal_deterministic_complete_property_def by blast
  obtain \<A>'' :: "('s, 'a) automaton" where smaller: "automaton_well_defined \<A>''" "deterministic_complete_property \<A>''" "alphabet \<A>'' = alphabet \<A>" "language_auto \<A>'' = language_auto \<A>" "connected_automaton_property \<A>''" "distinguishable_automaton_property \<A>''" "card (states \<A>'') \<le> card (states \<A>')" using existence_smaller_connected_distinguishable_automaton[OF small(1,2), unfolded small(3,4)] by blast
  have card: "card (states \<A>'') < card (states \<A>)" using smaller(7) small(5) by linarith
  have fin: "finite (states \<A>)" "finite (states \<A>'')" using assms(1) smaller(1) unfolding automaton_well_defined_def by blast+
  obtain s1 s2 s3 where states: "s1 \<in> states \<A>" "s2 \<in> states \<A>" "s3 \<in> states \<A>''" "s1 \<noteq> s2" "equivalent_states_between_automata s1 \<A> s3 \<A>''" "equivalent_states_between_automata s2 \<A> s3 \<A>''" using existence_states_pigeonhole[OF fin card connected_automaton_property_equivalent_states[OF assms(1) smaller(1) assms(2) smaller(2) assms(3) smaller(3,4)[symmetric]]] by blast
  show False using equivalent_states_between_automata_transitivity[OF states(5) states(6)[unfolded equivalent_states_between_automata_symmetry[of s2]], unfolded equivalent_states_between_automata_same_automaton] assms(4) states(1,2,4) unfolding distinguishable_automaton_property_def by blast
qed

text \<open>Key Theorem: equivalence of minimal_deterministic_complete_property\<close>
theorem minimal_deterministic_complete_property_iff_connected_and_distinguishable:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "minimal_deterministic_complete_property \<A> \<longleftrightarrow> connected_automaton_property \<A> \<and> distinguishable_automaton_property \<A>"
  using minimal_automaton_connected_and_distinguishable[of \<A>] connected_and_distinguishable_automaton_minimal[OF assms] by blast




text \<open>Minimization using Brzozowski's algorithm\<close>
definition brzozowski_step_automaton :: "('s, 'a) automaton \<Rightarrow> ('s states, 'a) automaton" where "brzozowski_step_automaton \<A> = reachable_automaton (powerset_automaton_multi (reversal_automaton \<A>))"

lemma brzozowski_step_automaton_alphabet: "alphabet (brzozowski_step_automaton \<A>) = alphabet \<A>"
  using reachable_automaton_alphabet[of "powerset_automaton_multi (reversal_automaton \<A>)", unfolded powerset_automaton_alphabet_multi[of "reversal_automaton \<A>", unfolded reversal_automaton_alphabet]] unfolding brzozowski_step_automaton_def .

theorem brzozowski_step_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (brzozowski_step_automaton \<A>)"
  using reachable_automaton_well_defined[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms]]] unfolding brzozowski_step_automaton_def .

text \<open>Deterministic completeness of the Brzozowski step\<close>
theorem brzozowski_step_automaton_deterministic_complete_property:
  assumes "automaton_well_defined \<A>"
  shows "deterministic_complete_property (brzozowski_step_automaton \<A>)"
  using reachable_automaton_deterministic_complete_property[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms]] powerset_automaton_deterministic_complete_property_multi[OF reversal_automaton_well_defined[OF assms]]] unfolding brzozowski_step_automaton_def .

text \<open>Language reversal of the Brzozowski step\<close>
theorem brzozowski_step_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "language_auto (brzozowski_step_automaton \<A>) = reversal_language (language_auto \<A>)"
  using reachable_automaton_language_correctness[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms]], unfolded powerset_automaton_language_correctness_multi[OF reversal_automaton_well_defined[OF assms], unfolded reversal_automaton_language_correctness[OF assms]]] unfolding brzozowski_step_automaton_def .

proposition reversed_powerset_pseudo_run_iff:
  assumes "automaton_well_defined \<A>" "S \<in> states (brzozowski_step_automaton \<A>)"
  shows "(\<exists> prun . pseudo_run_well_defined prun \<A> s word \<and> last prun \<in> S) \<longleftrightarrow> (\<exists> pRun . pseudo_run_well_defined pRun (brzozowski_step_automaton \<A>) S (rev word) \<and> s \<in> last pRun)"
proof
  assume "\<exists> prun . pseudo_run_well_defined prun \<A> s word \<and> last prun \<in> S"
  then obtain prun where prun: "pseudo_run_well_defined prun \<A> s word" "last prun \<in> S" by blast
  have props: "length prun = Suc (length word)" "s = prun ! 0" using prun(1) unfolding pseudo_run_well_defined_def by auto
  have nonempty: "prun \<noteq> []" "rev prun \<noteq> []" using props(1) by auto
  have rev: "last (rev prun) = s" "rev prun ! 0 \<in> S" using last_rev[of prun, unfolded hd_conv_nth[OF nonempty(1)], folded props(2)] prun(2) last_rev[of "rev prun", unfolded hd_conv_nth[OF nonempty(2)]] by auto
  have S: "S \<in> states (powerset_automaton_multi (reversal_automaton \<A>))" using reachable_automaton_states[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms(1)]]] assms(2) unfolding brzozowski_step_automaton_def by blast
  obtain pRun where pRun: "pseudo_run_well_defined pRun (powerset_automaton_multi (reversal_automaton \<A>)) S (rev word)" "s \<in> last pRun" using powerset_prun_left_multi[OF reversal_automaton_well_defined[OF assms(1)] reversal_automaton_pseudo_run_left[OF assms(1) prun(1)[unfolded props(2)]] S rev(2), unfolded rev(1)] by blast
  have reach: "pseudo_run_well_defined pRun (powerset_automaton_multi (reversal_automaton \<A>)) S (rev word) \<and> reachable_state S (powerset_automaton_multi (reversal_automaton \<A>))" using pRun(1) assms(2) unfolding brzozowski_step_automaton_def reachable_automaton_def reachable_states_def by auto
  show "\<exists> pRun . pseudo_run_well_defined pRun (brzozowski_step_automaton \<A>) S (rev word) \<and> s \<in> last pRun" using reach[unfolded reachable_automaton_pseudo_run_iff[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms(1)]]]] pRun(2) unfolding brzozowski_step_automaton_def by blast
next
  assume "\<exists> pRun . pseudo_run_well_defined pRun (brzozowski_step_automaton \<A>) S (rev word) \<and> s \<in> last pRun"
  then obtain pRun where pRun: "pseudo_run_well_defined pRun (brzozowski_step_automaton \<A>) S (rev word)" "s \<in> last pRun" by blast
  have reach: "pseudo_run_well_defined pRun (powerset_automaton_multi (reversal_automaton \<A>)) S (rev word)" using pRun(1)[unfolded brzozowski_step_automaton_def, folded reachable_automaton_pseudo_run_iff[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms(1)]]]] by auto
  obtain prun s' where prun: "s' \<in> S" "pseudo_run_well_defined_multi prun (reversal_automaton \<A>) s' (rev word)" "last prun = s" using powerset_prun_right_multi[OF reach, rule_format, OF pRun(2)] by blast
  have props: "length prun = Suc (length word)" "s' = prun ! 0" using prun(2) unfolding pseudo_run_well_defined_multi_def by auto
  have nonempty: "prun \<noteq> []" "rev prun \<noteq> []" using props(1) by auto
  have rev: "last (rev prun) = s'" "rev prun ! 0 = s" using last_rev[of prun, unfolded hd_conv_nth[OF nonempty(1)], folded props(2)] last_rev[of "rev prun", unfolded hd_conv_nth[OF nonempty(2)]] prun(3) by auto
  have "pseudo_run_well_defined (rev prun) \<A> s word" using reversal_automaton_pseudo_run_right[OF assms(1) prun(2)[unfolded props(2)], unfolded rev(2)] by auto
  thus "\<exists> prun . pseudo_run_well_defined prun \<A> s word \<and> last prun \<in> S" using prun(1)[folded rev(1)] by blast
qed

proposition powerset_accepting_iff_contains_initial_state:
  assumes "automaton_well_defined \<A>" "S \<in> states (brzozowski_step_automaton \<A>)"
  shows "initial_state \<A> \<in> S \<longleftrightarrow> S \<in> accepting_states (brzozowski_step_automaton \<A>)"
proof
  assume assm: "initial_state \<A> \<in> S"
  have state: "S \<in> states (powerset_automaton_multi (reversal_automaton \<A>))" using reachable_automaton_states[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms(1)]]] assms(2) unfolding brzozowski_step_automaton_def by blast
  have "initial_state \<A> \<in> accepting_states_multi (reversal_automaton \<A>)" unfolding reversal_automaton_def by simp
  hence "S \<in> accepting_states (powerset_automaton_multi (reversal_automaton \<A>))" using state assm unfolding powerset_automaton_multi_def by auto
  thus "S \<in> accepting_states (brzozowski_step_automaton \<A>)" using assms(2) unfolding brzozowski_step_automaton_def reachable_automaton_def by auto
next
  assume "S \<in> accepting_states (brzozowski_step_automaton \<A>)"
  hence "S \<in> accepting_states (powerset_automaton_multi (reversal_automaton \<A>))" unfolding brzozowski_step_automaton_def reachable_automaton_def by auto
  hence "\<exists> s \<in> S . s \<in> accepting_states_multi (reversal_automaton \<A>)" unfolding powerset_automaton_multi_def by auto
  thus "initial_state \<A> \<in> S" unfolding reversal_automaton_def by auto
qed

lemma reachable_subset_from_same_reachable_words:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "connected_automaton_property \<A>" "S1 \<in> states (brzozowski_step_automaton \<A>)" "\<forall> word . (\<exists> run1 . run_well_defined run1 \<A> word \<and> last run1 \<in> S1) \<longleftrightarrow> (\<exists> run2 . run_well_defined run2 \<A> word \<and> last run2 \<in> S2)"
  shows "S1 \<subseteq> S2"
proof
  fix s assume s: "s \<in> S1"
  have "S1 \<in> states (powerset_automaton_multi (reversal_automaton \<A>))" using reachable_automaton_states[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms(1)]]] assms(4) unfolding brzozowski_step_automaton_def by blast
  hence "s \<in> states \<A>" using s unfolding powerset_automaton_multi_def reversal_automaton_def by auto
  hence "reachable_state s \<A>" using assms(3) unfolding connected_automaton_property_def by auto
  then obtain word run where run: "run_well_defined run \<A> word" "last run = s" unfolding reachable_state_def by blast
  obtain run' where run': "run_well_defined run' \<A> word" "last run' \<in> S2" using run(1) s[folded run(2)] assms(5)[rule_format, of word] by blast
  have equi: "run = run'" using exists_unique_run_for_deterministic_complete_automaton[OF assms(1,2) well_defined_implies_word_well_defined[OF assms(1) run(1)[unfolded run_well_defined_def]]] run(1) run'(1) by blast
  show "s \<in> S2" using run'(2)[folded equi, unfolded run(2)] .
qed

theorem brzozowski_first_step_distinguishable:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "connected_automaton_property \<A>"
  shows "distinguishable_automaton_property (brzozowski_step_automaton \<A>)"
proof (rule ccontr)
  let ?\<A> = "brzozowski_step_automaton  \<A>"
  assume "\<not> distinguishable_automaton_property ?\<A>"
  then obtain s1 s2 where states: "s1 \<in> states ?\<A>" "s2 \<in> states ?\<A>" "equivalent_states s1 ?\<A> s2" "s1 \<noteq> s2" unfolding distinguishable_automaton_property_def by blast
  have "\<forall> word . accepting_from_state s1 ?\<A> (rev word) \<longleftrightarrow> accepting_from_state s2 ?\<A> (rev word)" using states(3) unfolding equivalent_states_def by blast
  hence "\<forall> word . (\<exists> pRun . pseudo_run_well_defined pRun ?\<A> s1 (rev word) \<and> initial_state \<A> \<in> last pRun) \<longleftrightarrow> (\<exists> pRun . pseudo_run_well_defined pRun ?\<A> s2 (rev word) \<and> initial_state \<A> \<in> last pRun)" using powerset_accepting_iff_contains_initial_state[OF assms(1) last_of_prun_is_state[OF brzozowski_step_automaton_well_defined[OF assms(1)]], folded brzozowski_step_automaton_def] unfolding accepting_from_state_def by blast
  hence iff: "\<forall> word . (\<exists> run1 . run_well_defined run1 \<A> word \<and> last run1 \<in> s1) \<longleftrightarrow> (\<exists> run2 . run_well_defined run2 \<A> word \<and> last run2 \<in> s2)" using reversed_powerset_pseudo_run_iff[OF assms(1) states(1), of "initial_state \<A>"] reversed_powerset_pseudo_run_iff[OF assms(1) states(2), of "initial_state \<A>"] unfolding run_well_defined_def by simp
  hence "s2 \<subseteq> s1" using reachable_subset_from_same_reachable_words[OF assms(1-3) states(2), of s1] by auto
  thus False using reachable_subset_from_same_reachable_words[OF assms(1-3) states(1) iff] states(4) by blast
qed

definition brzozowski_minimal_automaton :: "('s, 'a) automaton \<Rightarrow> (('s states) states, 'a) automaton" where "brzozowski_minimal_automaton \<A> = brzozowski_step_automaton (brzozowski_step_automaton \<A>)"

lemma brzozowski_minimal_automaton_alphabet: "alphabet (brzozowski_minimal_automaton \<A>) = alphabet \<A>"
  using brzozowski_step_automaton_alphabet[of "brzozowski_step_automaton \<A>", unfolded brzozowski_step_automaton_alphabet[of \<A>]] unfolding brzozowski_minimal_automaton_def .

theorem brzozowski_minimal_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (brzozowski_minimal_automaton \<A>)"
  using brzozowski_step_automaton_well_defined[OF brzozowski_step_automaton_well_defined[OF assms]] unfolding brzozowski_minimal_automaton_def .

text \<open>Deterministic completeness of the Brzozowski minimal automaton\<close>
theorem brzozowski_minimal_automaton_deterministic_complete_property:
  assumes "automaton_well_defined \<A>"
  shows "deterministic_complete_property (brzozowski_minimal_automaton \<A>)"
  using brzozowski_step_automaton_deterministic_complete_property[OF brzozowski_step_automaton_well_defined[OF assms]] unfolding brzozowski_minimal_automaton_def .

text \<open>Language equivalence of the Brzozowski minimal automaton\<close>
theorem brzozowski_minimal_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "language_auto (brzozowski_minimal_automaton \<A>) = language_auto \<A>"
  using brzozowski_step_automaton_language_correctness[OF brzozowski_step_automaton_well_defined[OF assms], unfolded brzozowski_step_automaton_language_correctness[OF assms], unfolded reversal_language_involution] unfolding brzozowski_minimal_automaton_def .

text \<open>Correctness of the Brzozowski minimization construction\<close>
theorem brzozowski_minimal_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "minimal_deterministic_complete_property (brzozowski_minimal_automaton \<A>) \<and> alphabet (brzozowski_minimal_automaton \<A>) = alphabet \<A> \<and> language_auto (brzozowski_minimal_automaton \<A>) = language_auto \<A>"
proof -
  have "connected_automaton_property (brzozowski_minimal_automaton \<A>)" using reachable_automaton_connected[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF brzozowski_step_automaton_well_defined[OF assms]]]] unfolding brzozowski_minimal_automaton_def brzozowski_step_automaton_def .
  moreover have "distinguishable_automaton_property (brzozowski_minimal_automaton \<A>)" using brzozowski_first_step_distinguishable[OF brzozowski_step_automaton_well_defined[OF assms] brzozowski_step_automaton_deterministic_complete_property[OF assms] reachable_automaton_connected[OF powerset_automaton_well_defined_multi[OF reversal_automaton_well_defined[OF assms]], folded brzozowski_step_automaton_def]] unfolding brzozowski_minimal_automaton_def . 
  ultimately show ?thesis using minimal_deterministic_complete_property_iff_connected_and_distinguishable[OF brzozowski_minimal_automaton_well_defined[OF assms] brzozowski_minimal_automaton_deterministic_complete_property[OF assms]] brzozowski_minimal_automaton_alphabet[of \<A>] brzozowski_minimal_automaton_language_correctness[OF assms] by auto
qed




lemma iso_accepting_from_state_iff:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" "s \<in> states \<A>1" "word_well_defined word (alphabet \<A>1)"
  shows "accepting_from_state s \<A>1 word \<longleftrightarrow> accepting_from_state (f s) \<A>2 (map h word)"
proof
  assume "accepting_from_state s \<A>1 word"
  then obtain prun where prun: "pseudo_run_well_defined prun \<A>1 s word" "last prun \<in> accepting_states \<A>1" unfolding accepting_from_state_def by blast
  have nonempty: "prun \<noteq> []" using prun(1) unfolding pseudo_run_well_defined_def by auto
  have "last (map f prun) \<in> accepting_states \<A>2" using last_map[OF nonempty, of f] assms(5) prun(2) by blast
  thus "accepting_from_state (f s) \<A>2 (map h word)" using iso_prun_well_defined_iff[OF assms(1-3,6), THEN conjunct1, rule_format, OF prun(1)] unfolding accepting_from_state_def by blast
next
  assume "accepting_from_state (f s) \<A>2 (map h word)"
  then obtain prun where prun: "pseudo_run_well_defined prun \<A>2 (f s) (map h word)" "last prun \<in> accepting_states \<A>2" unfolding accepting_from_state_def by blast
  have nonempty: "prun \<noteq> []" using prun(1) unfolding pseudo_run_well_defined_def by auto
  have word_eq: "map (inv_into (alphabet \<A>1) h) (map h word) = word" using assms(8) bij_betw_inv_into_left[OF assms(3)] unfolding word_well_defined_def by (induction word) auto
  have "pseudo_run_well_defined (map (inv_into (states \<A>1) f) prun) \<A>1 s word" using iso_prun_well_defined_iff[OF assms(1-3,6), THEN conjunct2, rule_format, OF prun(1)] unfolding bij_betw_inv_into_left[OF assms(2,7)] word_eq .
  moreover have "last (map (inv_into (states \<A>1) f) prun) \<in> accepting_states \<A>1" using last_map[OF nonempty, of "inv_into (states \<A>1) f"] prun(2) bijection_inverse_special_states[OF assms(1,2,4,5), THEN conjunct2] by blast
  ultimately show "accepting_from_state s \<A>1 word" unfolding accepting_from_state_def by blast
qed

lemma iso_automaton_distinguishable:
  assumes "automaton_well_defined \<A>1" "distinguishable_automaton_property \<A>1" "isomorphic_automata \<A>1 \<A>2"
  shows "distinguishable_automaton_property \<A>2"
proof (rule ccontr)
  assume "\<not> distinguishable_automaton_property \<A>2"
  then obtain s1 s2 where states: "s1 \<in> states \<A>2" "s2 \<in> states \<A>2" "equivalent_states s1 \<A>2 s2" "s1 \<noteq> s2" unfolding distinguishable_automaton_property_def by blast
  obtain f h where iso: "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" using assms(3) unfolding isomorphic_automata_def by auto
  obtain s1' s2' where pre: "s1' \<in> states \<A>1" "f s1' = s1" "s2' \<in> states \<A>1" "f s2' = s2" using states(1)[folded bij_betw_imp_surj_on[OF iso(1)]] states(2)[folded bij_betw_imp_surj_on[OF iso(1)]] by blast
  have neq: "s1' \<noteq> s2'" using states(4) pre(2,4) by auto
  {
    fix word
    have "accepting_from_state s1' \<A>1 word \<longleftrightarrow> accepting_from_state s2' \<A>1 word"
    proof (cases "word_well_defined word (alphabet \<A>1)")
      case True
      have "accepting_from_state s1' \<A>1 word \<longleftrightarrow> accepting_from_state (f s2') \<A>2 (map h word)" using iso_accepting_from_state_iff[OF assms(1) iso(1-5) pre(1) True] states(3)[folded pre(2,4)] unfolding equivalent_states_def by blast
      thus ?thesis using iso_accepting_from_state_iff[OF assms(1) iso(1-5) pre(3) True] by blast
    next
      case False
      hence "\<not> accepting_from_state s1' \<A>1 word" "\<not> accepting_from_state s2' \<A>1 word" using well_defined_implies_word_well_defined[OF assms(1), of _ _ word] unfolding accepting_from_state_def by blast+
      thus ?thesis by blast
    qed
  }
  hence "equivalent_states s1' \<A>1 s2'" unfolding equivalent_states_def by blast
  thus False using assms(2) pre(1,3) neq unfolding distinguishable_automaton_property_def by blast
qed

lemma iso_automaton_connected:
  assumes "automaton_well_defined \<A>1" "connected_automaton_property \<A>1" "isomorphic_automata \<A>1 \<A>2"
  shows "connected_automaton_property \<A>2"
proof -
  obtain f h where fh: "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" using assms(3) unfolding isomorphic_automata_def by blast
  {
    fix s assume s: "s \<in> states \<A>2"
    obtain s' where s': "s' \<in> states \<A>1" "f s' = s" using s[folded bij_betw_imp_surj_on[OF fh(1)]] by blast
    have "reachable_state s' \<A>1" using s'(1) assms(2) unfolding connected_automaton_property_def by blast
    then obtain word run where run: "pseudo_run_well_defined run \<A>1 (initial_state \<A>1) word" "last run = s'" unfolding run_well_defined_def reachable_state_def by blast
    have run2: "run_well_defined (map f run) \<A>2 (map h word)" using iso_prun_well_defined_iff[OF assms(1) fh(1,2,5), THEN conjunct1, rule_format, OF run(1)] unfolding fh(3) run_well_defined_def .
    have nonempty: "run \<noteq> []" using run(1) unfolding pseudo_run_well_defined_def by auto
    have "reachable_state s \<A>2" using run2 last_map[OF nonempty, of f, unfolded run(2) s'(2)] unfolding reachable_state_def by blast
  }
  thus ?thesis unfolding connected_automaton_property_def by blast
qed

text \<open>Minimality is preserved under soft isomorphism\<close>
theorem soft_isomorphic_automaton_is_minimal:
  assumes "minimal_deterministic_complete_property (\<A>1 :: ('t, 'a) automaton)" "soft_isomorphic_automata \<A>1 \<A>2"
  shows "minimal_deterministic_complete_property (\<A>2 :: ('s, 'a) automaton) \<and> alphabet \<A>2 = alphabet \<A>1 \<and> language_auto \<A>2 = language_auto \<A>1"
  using assms(1) iso_deterministic_complete_property[OF _ soft_iso_implies_isomorphic[OF assms(2)]] iso_automaton_connected[OF _ _ soft_iso_implies_isomorphic[OF assms(2)]] iso_automaton_distinguishable[OF _ _ soft_iso_implies_isomorphic[OF assms(2)]] minimal_deterministic_complete_property_iff_connected_and_distinguishable[of \<A>1] minimal_deterministic_complete_property_iff_connected_and_distinguishable[of \<A>2] soft_iso_correctness[OF _ assms(2)] unfolding minimal_deterministic_complete_property_def by fast
  
theorem existence_of_minimal_automaton_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton. minimal_deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = language_auto \<A>"
proof -
  let ?\<A> = "brzozowski_minimal_automaton \<A>"
  have mini: "minimal_deterministic_complete_property ?\<A>" "alphabet ?\<A> = alphabet \<A>" "language_auto ?\<A> = language_auto \<A>" using brzozowski_minimal_automaton_correctness[OF assms(1)] by blast+
  obtain \<A>' :: "('s, 'a) automaton" where soft_iso: "soft_isomorphic_automata ?\<A> \<A>'" using existence_soft_iso_automaton[OF _ assms(2)] mini(1) unfolding minimal_deterministic_complete_property_def by blast
  show ?thesis using soft_isomorphic_automaton_is_minimal[OF mini(1) soft_iso, unfolded mini(2,3)] by blast
qed

lemma soft_isomorphism_of_connected_distinguishable_automata:
  assumes "automaton_well_defined (\<A>1 :: ('s, 'a) automaton)" "automaton_well_defined (\<A>2 :: ('s, 'a) automaton)" "deterministic_complete_property \<A>1" "deterministic_complete_property \<A>2" "connected_automaton_property \<A>1" "connected_automaton_property \<A>2" "distinguishable_automaton_property \<A>1" "distinguishable_automaton_property \<A>2" "alphabet \<A>1 = alphabet \<A>2" "language_auto \<A>1 = language_auto \<A>2"
  shows "soft_isomorphic_automata \<A>1 \<A>2"
proof -
  let ?f = "\<lambda>s1 . THE s2 . s2 \<in> states \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 s2 \<A>2"
  have f_eq: "\<forall> s1 s2 . s1 \<in> states \<A>1 \<and> s2 \<in> states \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 s2 \<A>2 \<longrightarrow> ?f s1 = s2" using the1_equality[OF connected_automaton_property_equivalent_states_unique[OF assms(1-5) assms(8-10), rule_format]] by blast
  {
    fix s1 assume state: "s1 \<in> states \<A>1"
    then obtain s2 where s2: "s1 \<in> states \<A>1 \<and> s2 \<in> states \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 s2 \<A>2" using connected_automaton_property_equivalent_states[OF assms(1-5) assms(9,10), rule_format, OF state] by blast
    have "?f s1 \<in> states \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 (?f s1) \<A>2" using s2[folded f_eq[rule_format, OF s2]] by blast
  }
  hence f_prop: "\<forall> s1 . s1 \<in> states \<A>1 \<longrightarrow> ?f s1 \<in> states \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 (?f s1) \<A>2" by blast
  hence "image ?f (states \<A>1) \<subseteq> states \<A>2" by blast
  moreover {
    fix s2 assume state: "s2 \<in> states \<A>2"
    obtain s1 where s1: "s1 \<in> states \<A>1" "equivalent_states_between_automata s2 \<A>2 s1 \<A>1" using connected_automaton_property_equivalent_states[OF assms(2,1,4,3,6) assms(9)[symmetric] assms(10)[symmetric], rule_format, OF state] by blast
    have s2: "s1 \<in> states \<A>1 \<and> s2 \<in> states \<A>2 \<and> equivalent_states_between_automata s1 \<A>1 s2 \<A>2" using s1(1) state s1(2)[unfolded equivalent_states_between_automata_symmetry[of s2]] by auto
    have "s2 \<in> image ?f (states \<A>1)" using f_eq[rule_format, OF s2] s1(1) by blast
  }
  ultimately have f_surj: "image ?f (states \<A>1) = states \<A>2" by blast
  moreover {
    fix s1 s1' assume states: "s1 \<in> states \<A>1" "s1' \<in> states \<A>1" "?f s1 = ?f s1'"
    have props: "equivalent_states_between_automata s1 \<A>1 (?f s1) \<A>2" "equivalent_states_between_automata s1' \<A>1 (?f s1) \<A>2" using f_prop[rule_format, OF states(1)] f_prop[rule_format, OF states(2), folded states(3)] by auto
    have "s1 = s1'" using assms(7) states(1,2) equivalent_states_between_automata_transitivity[OF props(1) props(2)[unfolded equivalent_states_between_automata_symmetry[of s1']], unfolded equivalent_states_between_automata_same_automaton] unfolding distinguishable_automaton_property_def by blast
  }
  ultimately have bij_f: "bij_betw ?f (states \<A>1) (states \<A>2)" unfolding inj_on_def bij_betw_def by blast
  have bij_h: "bij_betw id (alphabet \<A>1) (alphabet \<A>2)" using assms(9) unfolding bij_betw_def by auto
  have init: "initial_state \<A>1 \<in> states \<A>1 \<and> initial_state \<A>2 \<in> states \<A>2 \<and> equivalent_states_between_automata (initial_state \<A>1) \<A>1 (initial_state \<A>2) \<A>2" using assms(1,2) initial_states_equivalent[OF assms(10)] unfolding automaton_well_defined_def by blast+
  {
    fix s1 s2 assume "equivalent_states_between_automata s1 \<A>1 s2 \<A>2"
    moreover have "s1 \<in> accepting_states \<A>1 \<longleftrightarrow> accepting_from_state s1 \<A>1 []" using accepting_from_state_Nil_iff[OF assms(1), of s1] by blast
    ultimately have "s1 \<in> accepting_states \<A>1 \<longleftrightarrow> accepting_from_state s2 \<A>2 []" unfolding equivalent_states_between_automata_def by blast
    hence "s1 \<in> accepting_states \<A>1 \<longleftrightarrow> s2 \<in> accepting_states \<A>2" using accepting_from_state_Nil_iff[OF assms(2), of s2] by blast
  }
  hence acc_iff: "\<forall> s1 s2 . equivalent_states_between_automata s1 \<A>1 s2 \<A>2 \<longrightarrow> (s1 \<in> accepting_states \<A>1 \<longleftrightarrow> s2 \<in> accepting_states \<A>2)" by blast
  {
    fix s1 assume acc: "s1 \<in> accepting_states \<A>1"
    hence s1: "s1 \<in> states \<A>1" using assms(1) unfolding automaton_well_defined_def by blast
    have equi: "equivalent_states_between_automata s1 \<A>1 (?f s1) \<A>2" using f_prop[rule_format, OF s1] by blast
    have "?f s1 \<in> accepting_states \<A>2" using acc[unfolded acc_iff[rule_format, OF equi]] .
  }
  moreover {
    fix s2 assume acc: "s2 \<in> accepting_states \<A>2"
    hence "s2 \<in> states \<A>2" using assms(2) unfolding automaton_well_defined_def by fast
    hence "s2 \<in> image ?f (states \<A>1)" using f_surj by blast
    then obtain s1 where s1: "s1 \<in> states \<A>1" "?f s1 = s2" by blast
    have equi: "equivalent_states_between_automata s1 \<A>1 s2 \<A>2" using f_prop[rule_format, OF s1(1), unfolded s1(2)] by blast
    have "s2 \<in> image ?f (accepting_states \<A>1)" using acc[folded acc_iff[rule_format, OF equi]] s1 by blast
  }
  ultimately have f_accepting: "image ?f (accepting_states \<A>1) = accepting_states \<A>2" by blast
  {
    fix s1 a s2 assume trans: "(s1, a, s2) \<in> transitions \<A>1"
    have states: "s1 \<in> states \<A>1" "a \<in> alphabet \<A>1" "s2 \<in> states \<A>1" using transition_components_well_defined[OF assms(1) trans] by blast+
    have props: "?f s1 \<in> states \<A>2" "equivalent_states_between_automata s1 \<A>1 (?f s1) \<A>2" using f_prop[rule_format, OF states(1)] by blast+
    obtain t2 where trans2: "(?f s1, a, t2) \<in> transitions \<A>2" using states(2)[unfolded assms(9)] assms(4) props(1) unfolding deterministic_complete_property_def by blast
    have "t2 \<in> states \<A>2" using transition_components_well_defined[OF assms(2) trans2] by blast
    hence s2: "s2 \<in> states \<A>1 \<and> t2 \<in> states \<A>2 \<and> equivalent_states_between_automata s2 \<A>1 t2 \<A>2" using states(3) successors_equivalent[OF assms(1-4) trans trans2 props(2)] by blast
    have "(?f s1, a, ?f s2) \<in> transitions \<A>2" using trans2[folded f_eq[rule_format, OF s2]] .
  }
  moreover {
    fix s1 a s2 assume trans: "(s1, a, s2) \<in> transitions \<A>2"
    have states: "s1 \<in> states \<A>2" "a \<in> alphabet \<A>2" "s2 \<in> states \<A>2" using transition_components_well_defined[OF assms(2) trans] by blast+
    have "s1 \<in> image ?f (states \<A>1)" using states(1) f_surj by blast
    then obtain t1 where t1: "t1 \<in> states \<A>1" "?f t1 = s1" by blast
    have props: "equivalent_states_between_automata t1 \<A>1 s1 \<A>2" using f_prop[rule_format, OF t1(1), unfolded t1(2)] by blast
    obtain t2 where trans1: "(t1, a, t2) \<in> transitions \<A>1" using states(2)[folded assms(9)] assms(3) t1(1) unfolding deterministic_complete_property_def by fast
    have "t2 \<in> states \<A>1" using transition_components_well_defined[OF assms(1) trans1] by blast
    hence t2: "t2 \<in> states \<A>1 \<and> s2 \<in> states \<A>2 \<and> equivalent_states_between_automata t2 \<A>1 s2 \<A>2" using states(3) successors_equivalent[OF assms(1-4) trans1 trans props] by blast
    have "(s1, a, s2) = (?f t1, id a, ?f t2)" using t1(2) f_eq[rule_format, OF t2] by simp
    hence "(s1, a, s2) \<in> image (\<lambda>(s1, a, s2) . (?f s1, id a, ?f s2)) (transitions \<A>1)" using trans1 by force
  }
  ultimately have "image (\<lambda>(s1, a, s2) . (?f s1, id a, ?f s2)) (transitions \<A>1) = transitions \<A>2" by fastforce
  thus ?thesis using bij_f bij_h f_eq[rule_format, OF init] f_accepting unfolding soft_isomorphic_automata_def by blast
qed

theorem minimal_automata_soft_isomorphic:
  assumes "minimal_deterministic_complete_property (\<A>1 :: ('s, 'a) automaton)" "minimal_deterministic_complete_property (\<A>2 :: ('t, 'a) automaton)" "alphabet \<A>1 = alphabet \<A>2" "language_auto \<A>1 = language_auto \<A>2" "infinite (UNIV :: 's states)"
  shows "soft_isomorphic_automata \<A>1 \<A>2"
proof -
  have props1: "automaton_well_defined \<A>1" "deterministic_complete_property \<A>1" "connected_automaton_property \<A>1" "distinguishable_automaton_property \<A>1" "automaton_well_defined \<A>2" using minimal_automaton_connected_and_distinguishable[OF assms(1)] assms(1,2) unfolding minimal_deterministic_complete_property_def by blast+
  obtain \<A>2' :: "('s, 'a) automaton" where soft_iso: "soft_isomorphic_automata \<A>2 \<A>2'" using existence_soft_iso_automaton[OF props1(5) assms(5)] by blast
  have mini: "minimal_deterministic_complete_property \<A>2'" "alphabet \<A>2' = alphabet \<A>2" "language_auto \<A>2' = language_auto \<A>2" using soft_isomorphic_automaton_is_minimal[OF assms(2) soft_iso] by auto
  have props2: "automaton_well_defined \<A>2'" "deterministic_complete_property \<A>2'" "connected_automaton_property \<A>2'" "distinguishable_automaton_property \<A>2'" using minimal_automaton_connected_and_distinguishable[OF mini(1)] mini(1) unfolding minimal_deterministic_complete_property_def by blast+
  show ?thesis using soft_iso_transitivity[OF soft_isomorphism_of_connected_distinguishable_automata[OF props1(1) props2(1) props1(2) props2(2) props1(3) props2(3) props1(4) props2(4) assms(3)[folded mini(2)] assms(4)[folded mini(3)]] soft_iso_symmetry[OF props1(5) soft_iso]] .
qed

text \<open>Uniqueness of minimal deterministic complete automata up to soft isomorphism\<close>
theorem minimal_automaton_unique_up_to_soft_isomorphism:
  assumes "minimal_deterministic_complete_property (\<A>1 :: ('s, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "minimal_deterministic_complete_property (\<A>2 :: ('t, 'a) automaton) \<and> alphabet \<A>1 = alphabet \<A>2 \<and> language_auto \<A>1 = language_auto \<A>2 \<longleftrightarrow> soft_isomorphic_automata \<A>1 \<A>2"
  using minimal_automata_soft_isomorphic[OF assms(1) _ _ _ assms(2)] soft_isomorphic_automaton_is_minimal[OF assms(1)] by blast

end