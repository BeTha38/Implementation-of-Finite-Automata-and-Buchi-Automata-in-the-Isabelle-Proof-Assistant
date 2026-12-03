theory buechi_automata_complementation

imports buechi_automata_greedy_runs

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Construction of the upper part\<close>
definition upper_states :: "('s, 'a) automaton \<Rightarrow> ('s states list) states" where "upper_states \<A> = {S . length S \<le> card (states \<A>) \<and> distinct S \<and> pairwise (\<lambda> S_i S_j . S_i \<inter> S_j = {}) (set S) \<and> (\<forall> S_m \<in> set S . S_m \<subseteq> states \<A> \<and> S_m \<noteq> {})}"

fun upper_step :: "('s, 'a) automaton \<Rightarrow> 'a symbol \<Rightarrow> 's states list \<Rightarrow> ('s states list \<times> 's states)" where
  "upper_step \<A> a [] = ([], {})" |
  "upper_step \<A> a (S_m # S) = (let (components, seen) = upper_step \<A> a S; fresh = {s2 . \<exists>s1 \<in> S_m . (s1, a, s2) \<in> transitions \<A>} - seen in ((fresh - accepting_states \<A>) # (fresh \<inter> accepting_states \<A>) # components, seen \<union> {s2 . \<exists>s1 \<in> S_m . (s1, a, s2) \<in> transitions \<A>}))"

definition upper_transitions :: "('s, 'a) automaton \<Rightarrow> ('s states list, 'a) transitions" where "upper_transitions \<A> = {(S, a, S') . S \<in> upper_states \<A> \<and> a \<in> alphabet \<A> \<and> S' = filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> a S))}"

definition pairwise_list :: "('b \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'b list \<Rightarrow> bool" where "pairwise_list R list = (\<forall> i j . i < length list \<and> j < length list \<and> i < j \<longrightarrow> R (list ! i) (list ! j))"

lemma pairwise_list_Cons_iff: "pairwise_list R (x # xs) \<longleftrightarrow> (\<forall> y \<in> set xs . R x y) \<and> pairwise_list R xs"
proof
  assume p: "pairwise_list R (x # xs)"
  {
    fix y assume y: "y \<in> set xs"
    obtain j where j: "j < length xs" "xs ! j = y" using y[unfolded in_set_conv_nth] by blast
    have props: "0 < length (x # xs) \<and> Suc j < length (x # xs) \<and> 0 < Suc j" using j(1) by simp
    have "R x y" using p[unfolded pairwise_list_def, rule_format, OF props] j(2) by auto
  }
  hence hd: "\<forall> y \<in> set xs . R x y" by blast
  have "pairwise_list R xs" using p[unfolded pairwise_list_def, rule_format, of "Suc _" "Suc _"] unfolding pairwise_list_def by simp
  thus "(\<forall> y \<in> set xs . R x y) \<and> pairwise_list R xs" using hd by blast
next
  assume p: "(\<forall> y \<in> set xs . R x y) \<and> pairwise_list R xs"
  {
    fix i j assume assm: "i < length (x # xs)" "j < length (x # xs)" "i < j"
    have "R ((x # xs) ! i) ((x # xs) ! j)"
    proof (cases i)
      case 0
      then obtain k where k: "j = Suc k" using assm(3) by (cases j) auto
      hence "k < length xs" using assm(2) by simp
      thus ?thesis using p[THEN conjunct1, rule_format, of "xs ! k"] unfolding 0 k by simp
    next
      case (Suc k)
      then obtain l where l: "j = Suc l" using assm(3) by (cases j) auto
      have props: "k < length xs \<and> l < length xs \<and> k < l" using assm[unfolded l Suc] by simp
      show ?thesis using p[THEN conjunct2, unfolded pairwise_list_def, rule_format, OF props] Suc l by simp
    qed
  }
  thus "pairwise_list R (x # xs)" unfolding pairwise_list_def by blast
qed

lemma upper_step_invariants: "pairwise_list (\<lambda> S_i S_j . S_i \<inter> S_j = {}) (fst (upper_step \<A> a S)) \<and> \<Union> (set (fst (upper_step \<A> a S))) = snd (upper_step \<A> a S)"
proof (induction S)
  case Nil show ?case unfolding pairwise_list_def by simp
next
  case (Cons S_m S)
  obtain components seen where rec: "upper_step \<A> a S = (components, seen)" by (cases "upper_step \<A> a S") auto
  let ?fresh = "{s2 . \<exists>s1 \<in> S_m . (s1, a, s2) \<in> transitions \<A>} - seen"
  have props: "pairwise_list (\<lambda> S_i S_j . S_i \<inter> S_j = {}) components" "\<Union> (set components) = seen" using Cons.IH unfolding rec by auto
  hence "pairwise_list (\<lambda> S_i S_j . S_i \<inter> S_j = {}) ((?fresh - accepting_states \<A>) # (?fresh \<inter> accepting_states \<A>) # components)" unfolding pairwise_list_Cons_iff by auto
  moreover have "\<Union> (set ((?fresh - accepting_states \<A>) # (?fresh \<inter> accepting_states \<A>) # components)) = seen \<union> {s2 . \<exists>s1 \<in> S_m . (s1, a, s2) \<in> transitions \<A>}" using props(2) by auto
  ultimately show ?case unfolding rec upper_step.simps(2) Let_def by force
qed

lemma distinct_of_pairwise_list_disjoint_nonempty:
  assumes "pairwise_list (\<lambda> S_i S_j . S_i \<inter> S_j = {}) S" "\<forall> S_m \<in> set S . S_m \<noteq> {}"
  shows "distinct S"
proof -
  {
    fix i j assume assm: "i < length S" "j < length S" "i \<noteq> j"
    hence "i < j \<or> j < i" by linarith
    hence disj: "S ! i \<inter> S ! j = {}" using assms(1) assm unfolding pairwise_list_def by blast
    have "S ! i \<noteq> {}" using assms(2)[rule_format, of "S ! i"] assm(1) by simp
    hence "S ! i \<noteq> S ! j" using disj by blast
  }
  thus ?thesis unfolding distinct_conv_nth by blast
qed

lemma pairwise_list_disjoint_imp_pairwise:
  assumes "pairwise_list (\<lambda> A B . A \<inter> B = {}) list"
  shows "pairwise (\<lambda> A B . A \<inter> B = {}) (set list)"
proof -
  {
    fix x y assume assm: "x \<in> set list" "y \<in> set list" "x \<noteq> y"
    obtain i j where var: "i < length list" "list ! i = x" "j < length list" "list ! j = y" using assm(1)[unfolded in_set_conv_nth] assm(2)[unfolded in_set_conv_nth] by blast
    have "i \<noteq> j" using assm(3)[folded var(2,4)] by blast
    hence "i < j \<or> j < i" by force
    hence "x \<inter> y = {}" using assms[unfolded pairwise_list_def] var by blast
  }
  thus ?thesis unfolding pairwise_def by blast
qed

lemma pairwise_list_filter:
  assumes "pairwise_list R list"
  shows "pairwise_list R (filter P list)"
using assms proof (induction list)
  case Nil show ?case unfolding pairwise_list_def by simp
next
  case (Cons x xs)
  have props: "\<forall> y \<in> set xs . R x y" "pairwise_list R xs" using Cons.prems unfolding pairwise_list_Cons_iff by blast+
  show ?case using props(1) Cons.IH[OF props(2)] pairwise_list_Cons_iff[of R x "filter P xs"] by (cases "P x") auto
qed

lemma length_le_card_states_of_pairwise_disjoint_nonempty:
  assumes "automaton_well_defined \<A>" "\<forall> S_m \<in> set S . S_m \<subseteq> states \<A> \<and> S_m \<noteq> {}" "pairwise_list (\<lambda> S_i S_j . S_i \<inter> S_j = {}) S"
  shows "length S \<le> card (states \<A>)"
proof -
  have nonempty: "\<forall> S_m \<in> set S . S_m \<noteq> {}" using assms(2) by blast
  let ?pick = "\<lambda> S_m . (SOME x . x \<in> S_m)"
  have "\<forall> S_m \<in> set S . (\<exists> x . x \<in> S_m)" using assms(2)[rule_format, THEN conjunct2] by blast
  hence pick: "\<forall> S_m \<in> set S . ?pick S_m \<in> S_m" using someI_ex by meson
  hence sub: "\<forall> S_m \<in> set S . ?pick S_m \<in> states \<A>" using assms(2) by fast
  have "S_i \<in> set S \<and> S_j \<in> set S \<and> ?pick S_i = ?pick S_j \<longrightarrow>S_i = S_j" for S_i S_j using pairwise_list_disjoint_imp_pairwise[OF assms(3), unfolded pairwise_def, rule_format, of S_i S_j] pick[rule_format, of S_i] pick[rule_format, of S_j] by force 
  hence inj: "inj_on ?pick (set S)" using inj_onI[of "set S" ?pick] by blast
  have "card (set S) \<le> card (states \<A>)" using card_inj_on_le[OF inj _ assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]] sub by blast
  thus ?thesis using distinct_card[OF distinct_of_pairwise_list_disjoint_nonempty[OF assms(3) nonempty]] by auto
qed

lemma upper_transitions_target_in_upper_states:
  assumes "automaton_well_defined \<A>" "(S, a, S') \<in> upper_transitions \<A>"
  shows "S \<in> upper_states \<A> \<and> a \<in> alphabet \<A> \<and> S' \<in> upper_states \<A>"
proof -
  let ?S = "filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> a S))"
  have sub: "\<forall> S_m \<in> set ?S . S_m \<subseteq> states \<A> \<and> S_m \<noteq> {}" using transition_components_well_defined[OF assms(1)] by (induction S) (auto simp: Let_def split: prod.splits)
  hence "distinct ?S" using distinct_of_pairwise_list_disjoint_nonempty[OF pairwise_list_filter[OF upper_step_invariants[THEN conjunct1]], of "\<lambda>S_m. S_m \<noteq> {}" \<A> a S] by blast
  hence "filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> a S)) \<in> upper_states \<A>" using length_le_card_states_of_pairwise_disjoint_nonempty[OF assms(1) sub pairwise_list_filter[OF upper_step_invariants[THEN conjunct1]]] pairwise_list_disjoint_imp_pairwise[OF pairwise_list_filter[OF upper_step_invariants[THEN conjunct1]], of "\<lambda>S_m. S_m \<noteq> {}" \<A> a S] sub unfolding upper_states_def by blast
  thus ?thesis using assms(2)[unfolded upper_transitions_def] by fast
qed

definition upper_part_pure :: "('s, 'a) automaton \<Rightarrow> ('s states list, 'a) automaton" where
  "upper_part_pure \<A> = Automaton
     (upper_states \<A>)
     (alphabet \<A>)
     (upper_transitions \<A>)
     [{initial_state \<A>}]
     {[]}"

lemma upper_part_pure_alphabet: "alphabet (upper_part_pure \<A>) = alphabet \<A>"
  unfolding upper_part_pure_def by simp

theorem upper_part_pure_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (upper_part_pure \<A>)"
proof -
  let ?\<A> = "upper_part_pure \<A>"
  have props: "finite (states \<A>)" "finite (alphabet \<A>)" "initial_state \<A> \<in> states \<A>" using assms unfolding automaton_well_defined_def by auto
  have finPow: "finite (Pow (states \<A>))" using props(1) by blast
  have sub: "upper_states \<A> \<subseteq> {S . set S \<subseteq> Pow (states \<A>) \<and> length S \<le> card (states \<A>)}" unfolding upper_states_def by blast
  have fin: "finite (states ?\<A>)" "finite (alphabet ?\<A>)" using finite_subset[OF sub finite_lists_length_le[OF finPow, of "card (states \<A>)"]] props(2) unfolding upper_part_pure_def by simp+
  have init: "initial_state ?\<A> \<in> states ?\<A>" using props(3) well_defined_automaton_has_at_least_one_state[OF assms] unfolding upper_part_pure_def upper_states_def by auto
  have trans: "\<forall> (s1, a, s2) \<in> transitions ?\<A> . s1 \<in> states ?\<A> \<and> a \<in> alphabet ?\<A> \<and> s2 \<in> states ?\<A>" using upper_transitions_target_in_upper_states[OF assms] unfolding upper_part_pure_def by force
  have "accepting_states ?\<A> \<subseteq> states ?\<A>" unfolding upper_part_pure_def upper_states_def by auto
  thus ?thesis using fin init trans unfolding automaton_well_defined_def by blast
qed

proposition deterministic_complete_property_upper_part_pure:
  assumes "automaton_well_defined \<A>"
  shows "deterministic_complete_property (upper_part_pure \<A>)"
proof -
  let ?\<A> = "upper_part_pure \<A>"
  {
    fix s1 a assume assm: "s1 \<in> states ?\<A>" "a \<in> alphabet ?\<A>"
    let ?s2 = "filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> a s1))"
    have trans: "(s1, a, ?s2) \<in> transitions ?\<A>" using assm unfolding upper_part_pure_def upper_transitions_def by fastforce
    moreover have "\<forall> s2' . (s1, a, s2') \<in> transitions ?\<A> \<longrightarrow> s2' = ?s2" unfolding upper_part_pure_def upper_transitions_def by simp
    ultimately have "\<exists>! s2 \<in> states ?\<A> . (s1, a, s2) \<in> transitions ?\<A>" using transition_components_well_defined[OF upper_part_pure_well_defined[OF assms] trans, THEN conjunct2, THEN conjunct2] by blast
  }
  thus ?thesis unfolding deterministic_complete_property_def by auto
qed

definition upper_score_invariant :: "('s, 'a) automaton \<Rightarrow> 'a word \<Rightarrow> 's states list \<Rightarrow> bool" where "upper_score_invariant \<A> word S = (\<exists> (score :: nat \<Rightarrow> nat) . (\<forall> i < length S . \<forall> s \<in> (S ! i) . \<exists> run . greedy_run run \<A> word \<and> last run = s \<and> acceptance_sum \<A> run = score i) \<and> (\<forall> i j . i < j \<and> j < length S \<longrightarrow> score i < score j))"

lemma snd_upper_step_eq_successors: "snd (upper_step \<A> a S) = {s2 . \<exists> s1 \<in> \<Union> (set S) . (s1, a, s2) \<in> transitions \<A>}"
proof (induction S)
  case Nil show ?case by simp
next
  case (Cons S_m S) thus ?case unfolding upper_step.simps(2) Let_def by (cases "upper_step \<A> a S") auto
qed

lemma run_on_upper:
  assumes "automaton_well_defined \<A>" "run_well_defined run \<A> word"
  shows "\<exists> Run . run_well_defined Run (upper_part_pure \<A>) word \<and> (\<forall> i < length run . run ! i \<in> \<Union> (set (Run ! i)))"
using assms(2) proof (induction word arbitrary: run rule: rev_induct)
  case Nil
  have "run = [initial_state \<A>]" using Nil.prems unfolding run_well_defined_def pseudo_run_well_defined_def by (cases run) auto
  moreover have "run_well_defined [initial_state (upper_part_pure \<A>)] (upper_part_pure \<A>) []" using upper_part_pure_well_defined[OF assms(1)] unfolding automaton_well_defined_def run_well_defined_def pseudo_run_well_defined_def by auto
  ultimately show ?case unfolding upper_part_pure_def by force
next
  case (snoc a word)
  have nonempty: "run \<noteq> []" using snoc.prems unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  hence run': "run = butlast run @ [last run]" by simp
  hence prem: "pseudo_run_well_defined (butlast run @ [last run]) \<A> (initial_state \<A>) (word @ [a])" using snoc.prems unfolding run_well_defined_def by simp
  have props: "run_well_defined (butlast run) \<A> word" "(last (butlast run), a, last run) \<in> transitions \<A>" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by blast+
  obtain Run where Run: "run_well_defined Run (upper_part_pure \<A>) word" "\<forall> i < length (butlast run) . butlast run ! i \<in> \<Union> (set (Run ! i))" using snoc.IH[OF props(1)] by blast
  have "length (butlast run) = Suc (length word)" "length Run = Suc (length word)" using props(1) Run(1) unfolding run_well_defined_def pseudo_run_well_defined_def by blast+
  hence len: "length Run = length (butlast run)" "butlast run \<noteq> []" "Run \<noteq> []" "length (butlast run) - 1 < length (butlast run)" by force+
  let ?S' = "filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> a (last Run)))"
  have "last Run \<in> upper_states \<A>" using last_of_prun_is_state[OF upper_part_pure_well_defined[OF assms(1)] Run(1)[unfolded run_well_defined_def]] unfolding upper_part_pure_def by simp
  hence "(last Run, a, ?S') \<in> upper_transitions \<A>" using transition_components_well_defined[OF assms(1) props(2), THEN conjunct2, THEN conjunct1] unfolding upper_transitions_def by blast
  hence trans: "(last Run, a, ?S') \<in> transitions (upper_part_pure \<A>)" unfolding upper_part_pure_def by simp
  have valid: "run_well_defined (Run @ [?S']) (upper_part_pure \<A>) (word @ [a])" using prun_well_defined_induction_snoc[OF Run(1)[unfolded run_well_defined_def] trans] unfolding run_well_defined_def .
  have union: "\<Union> (set ?S') = snd (upper_step \<A> a (last Run))" using upper_step_invariants[of \<A> a "last Run"] by auto
  have last: "last run \<in> \<Union> (set ?S')" using Run(2)[rule_format, of "length (butlast run) - 1", OF len(4), folded last_conv_nth[OF len(2)] last_conv_nth[OF len(3), unfolded len(1)]] props(2) union[unfolded snd_upper_step_eq_successors[of \<A> a "last Run"]] by blast
  {
    fix i assume "i < length run"
    hence "i < length (butlast run) \<or> i = length (butlast run)" using run' by force
    hence "run ! i \<in> \<Union> (set ((Run @ [?S']) ! i))"
    proof
      assume assm: "i < length (butlast run)"
      hence equi: "run ! i = butlast run ! i" using run' nth_append[of "butlast run" "[last run]" i] by auto
      have idx: "(Run @ [?S']) ! i = Run ! i" using assm len(1) unfolding nth_append by auto
      show ?thesis using Run(2)[rule_format, OF assm, folded equi] unfolding idx .
    next
      assume assm: "i = length (butlast run)"
      hence equi: "run ! i = last run" using run' nth_append[of "butlast run" "[last run]" i] by auto
      have idx: "(Run @ [?S']) ! i = ?S'" using assm len(1) unfolding nth_append by auto
      show ?thesis using last[folded equi] unfolding idx .
    qed
  }
  hence "\<forall> i < length run . run ! i \<in> \<Union> (set ((Run @ [?S']) ! i))" by fast
  thus ?case using valid by blast
qed

lemma upper_run_covers:
  assumes "automaton_well_defined \<A>" "run_well_defined Run (upper_part_pure \<A>) word" "run_well_defined run \<A> word"
  shows "last run \<in> \<Union> (set (last Run))"
proof -
  obtain Run' where Run': "run_well_defined Run' (upper_part_pure \<A>) word" "\<forall> i < length run . run ! i \<in> \<Union> (set (Run' ! i))" using run_on_upper[OF assms(1,3)] by blast
  have "length run = Suc (length word)" "length Run' = Suc (length word)" using assms(3) Run'(1) unfolding run_well_defined_def pseudo_run_well_defined_def by blast+
  hence len: "length Run' = length run" "run \<noteq> []" "Run' \<noteq> []" "length run - 1 < length run" by auto
  have "Run' = Run" using exists_unique_run_for_deterministic_complete_automaton[OF upper_part_pure_well_defined[OF assms(1)] deterministic_complete_property_upper_part_pure[OF assms(1)] well_defined_implies_word_well_defined[OF upper_part_pure_well_defined[OF assms(1)], OF Run'(1)[unfolded run_well_defined_def]]] Run'(1) assms(2) by blast
  thus ?thesis using Run'(2)[rule_format, of "length run - 1", OF len(4), folded last_conv_nth[OF len(2)] last_conv_nth[OF len(3), unfolded len(1)]] by simp
qed

lemma upper_step_score_raw:
  assumes "\<forall> i < length (P @ S) . \<forall> s \<in> (P @ S) ! i . \<exists> run . greedy_run run \<A> word \<and> last run = s \<and> acceptance_sum \<A> run = (score :: nat \<Rightarrow> nat) i" "\<forall> i j . i < j \<and> j < length (P @ S) \<longrightarrow> score i < score j" "\<forall> run . run_well_defined run \<A> word \<longrightarrow> last run \<in> \<Union> (set (P @ S))"
  shows "\<forall> k < length (fst (upper_step \<A> a S)) . \<forall> s \<in> (fst (upper_step \<A> a S)) ! k . \<exists> run . greedy_run run \<A> (word @ [a]) \<and> last run = s \<and> acceptance_sum \<A> run = 2 * score (length P + k div 2) + k mod 2"
using assms proof (induction S arbitrary: P)
  case Nil show ?case by simp
next
  case (Cons S_m S)
  let ?Pref = "P @ [S_m]"
  obtain components seen where rec: "upper_step \<A> a S = (components, seen)" by (cases "upper_step \<A> a S") auto
  have seen: "seen = {s2 . \<exists> s1 \<in> \<Union> (set S) . (s1, a, s2) \<in> transitions \<A>}" using snd_upper_step_eq_successors[of \<A> a S] unfolding rec by simp
  have pref: "(P @ [S_m]) @ S = P @ S_m # S" by simp
  have tail: "\<forall> k < length components . \<forall> s \<in> components ! k . \<exists> run . greedy_run run \<A> (word @ [a]) \<and> last run = s \<and> acceptance_sum \<A> run = 2 * score (length ?Pref + k div 2) + k mod 2" using Cons.IH[of ?Pref, unfolded pref, OF Cons.prems] unfolding rec by simp
  let ?fresh = "{s2 . \<exists> s1 \<in> S_m . (s1, a, s2) \<in> transitions \<A>} - seen"
  let ?L = "?fresh - accepting_states \<A>"
  let ?R = "?fresh \<inter> accepting_states \<A>"
  have step: "fst (upper_step \<A> a (S_m # S)) = ?L # ?R # components" unfolding upper_step.simps(2) rec Let_def by fastforce
  {
    fix s assume s: "s \<in> ?fresh"
    then obtain s' where s': "s' \<in> S_m" "(s', a, s) \<in> transitions \<A>" by blast
    have idx: "length P < length (P @ S_m # S)" "s' \<in> (P @ S_m # S) ! length P" using s'(1) unfolding nth_append by auto
    obtain run where run: "greedy_run run \<A> word" "last run = s'" "acceptance_sum \<A> run = score (length P)" using Cons.prems(1)[rule_format, of "length P" s', OF idx] by blast
    have valid: "run_well_defined run \<A> word" using run(1) unfolding greedy_run_def by blast
    {
      fix run' assume assm: "run_well_defined run' \<A> word" "(last run', a, s) \<in> transitions \<A>"
      have "last run' \<notin> \<Union> (set S)" using seen s assm(2) by blast
      hence "last run' \<in> \<Union> (set ?Pref)" using Cons.prems(3)[rule_format, OF assm(1)] by simp
      then obtain X where X: "X \<in> set ?Pref" "last run' \<in> X" by blast
      obtain k where k: "k < length ?Pref" "?Pref ! k = X" using X(1)[unfolded in_set_conv_nth] by blast
      hence idx: "k < length (P @ (S_m # S))" "(P @ (S_m # S)) ! k = X" unfolding nth_append by fastforce+
      obtain run'' where "greedy_run run'' \<A> word" "last run'' = last run'" "acceptance_sum \<A> run'' = score k" using Cons.prems(1)[rule_format, OF idx(1) X(2)[folded idx(2)]] by blast
      hence le: "acceptance_sum \<A> run' \<le> score k" using assm(1) unfolding greedy_run_def by force
      have "k \<le> length P" using k(1) by simp
      hence "score k \<le> score (length P)" using Cons.prems(2)[rule_format, of k "length P"] by force
      hence "acceptance_sum \<A> run' \<le> acceptance_sum \<A> run" using le run(3) by simp
    }
    hence maximal: "\<forall> run' . run_well_defined run' \<A> word \<and> (last run', a, s) \<in> transitions \<A> \<longrightarrow> acceptance_sum \<A> run' \<le> acceptance_sum \<A> run" by blast
    have "\<exists> run . greedy_run run \<A> (word @ [a]) \<and> last run = s \<and> acceptance_sum \<A> run = 2 * score (length P) + acceptance_sum \<A> [s]" using greedy_run_extension_max[OF valid s'(2)[folded run(2)] maximal] acceptance_sum_snoc[of \<A> run s, unfolded run(3)] by force
  }
  hence head: "\<forall> s \<in> ?fresh . \<exists> run . greedy_run run \<A> (word @ [a]) \<and> last run = s \<and> acceptance_sum \<A> run = 2 * score (length P) + acceptance_sum \<A> [s]" by blast
  {
    fix k s assume assm: "k < length (fst (upper_step \<A> a (S_m # S)))" "s \<in> (fst (upper_step \<A> a (S_m # S))) ! k"
    consider "k = 0" | "k = Suc 0" | "\<exists> j . k = Suc (Suc j)" using nat.exhaust by metis
    hence "\<exists> run . greedy_run run \<A> (word @ [a]) \<and> last run = s \<and> acceptance_sum \<A> run = 2 * score (length P + k div 2) + k mod 2"
    proof cases
      case 1
      hence sL: "s \<in> ?L" using assm(2) step by auto
      hence fresh: "s \<in> ?fresh" by blast
      have "acceptance_sum \<A> [s] = 0" using sL by auto
      thus ?thesis using head[rule_format, OF fresh] unfolding 1 by simp
    next
      case 2
      hence sR: "s \<in> ?R" using assm(2) step by simp
      hence fresh: "s \<in> ?fresh" by blast
      have "acceptance_sum \<A> [s] = 1" using sR by simp
      thus ?thesis using head[rule_format, OF fresh] unfolding 2 by simp
    next
      case 3
      then obtain j where j: "k = Suc (Suc j)" by blast
      hence idx: "j < length components" "s \<in> components ! j" using assm step by simp+
      obtain run where "greedy_run run \<A> (word @ [a])" "last run = s" "acceptance_sum \<A> run = 2 * score (length ?Pref + j div 2) + j mod 2" using tail[rule_format, OF idx] by blast
      thus ?thesis unfolding j by auto
    qed
  }
  thus ?case by blast
qed

lemma filter_index_embedding: "\<exists> (f :: nat \<Rightarrow> nat) . (\<forall> i < length (filter P list) . f i < length list \<and> (filter P list) ! i = list ! (f i)) \<and> (\<forall> i j . i < j \<and> j < length (filter P list) \<longrightarrow> f i < f j)"
proof (induction list)
  case Nil show ?case by auto
next
  case (Cons x xs)
  obtain f where f: "\<forall> i < length (filter P xs) . f i < length xs \<and> (filter P xs) ! i = xs ! (f i)" "\<forall> i j . i < j \<and> j < length (filter P xs) \<longrightarrow> f i < f j" using Cons.IH by blast
  show ?case
  proof (cases "P x")
    case True
    let ?g = "\<lambda>i . if i = 0 then 0 else Suc (f (i - 1))"
    {
      fix i j assume assm: "i < j" "j < length (filter P (x # xs))"
      have "?g i < ?g j"
      proof (cases i)
        case 0 thus ?thesis using assm(1) by simp
      next
        case (Suc n)
        obtain m where j: "j = Suc m" using assm(1) by (cases j) auto
        have bounds: "n < m \<and> m < length (filter P xs)" using assm True unfolding Suc j by simp+
        show ?thesis using f(2)[rule_format, OF bounds] unfolding Suc j by simp
      qed
    }
    hence "\<forall> i j . i < j \<and> j < length (filter P (x # xs)) \<longrightarrow> ?g i < ?g j" by blast
    moreover have "\<forall> i < length (filter P (x # xs)) . ?g i < length (x # xs) \<and> (filter P (x # xs)) ! i = (x # xs) ! (?g i)" using f(1) True by force
    ultimately show ?thesis using exI[of _ ?g] by presburger
  next
    case False
    let ?g = "\<lambda>i . Suc (f i)"
    have "\<forall> i < length (filter P (x # xs)) . ?g i < length (x # xs) \<and> (filter P (x # xs)) ! i = (x # xs) ! (?g i)" using f(1) False by auto
    moreover have "\<forall> i j . i < j \<and> j < length (filter P (x # xs)) \<longrightarrow> ?g i < ?g j" using f(2) False by simp
    ultimately show ?thesis using exI[of _ ?g] by presburger
  qed
qed

lemma upper_score_invariant_step:
  assumes "upper_score_invariant \<A> word S" "\<forall> run . run_well_defined run \<A> word \<longrightarrow> last run \<in> \<Union> (set S)"
  shows "upper_score_invariant \<A> (word @ [a]) (filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> a S)))"
proof -
  obtain score where score: "\<forall> i < length S . \<forall> s \<in> S ! i . \<exists> run . greedy_run run \<A> word \<and> last run = s \<and> acceptance_sum \<A> run = score i" "\<forall> i j . i < j \<and> j < length S \<longrightarrow> score i < score j" using assms(1) unfolding upper_score_invariant_def by blast
  let ?C = "fst (upper_step \<A> a S)"
  let ?F = "filter (\<lambda>S_m . S_m \<noteq> {}) ?C"
  let ?g = "\<lambda>k . 2 * score (k div 2) + k mod 2"
  have raw: "\<forall> k < length ?C . \<forall> s \<in> ?C ! k . \<exists> run . greedy_run run \<A> (word @ [a]) \<and> last run = s \<and> acceptance_sum \<A> run = ?g k" using upper_step_score_raw[of "[]" S \<A> word score a, simplified, OF score assms(2)[simplified]] .
  have raw_len: "length ?C = 2 * length S" by (induction S) (auto simp: Let_def split: prod.splits)
  {
    fix k l assume assm: "k < l" "l < length ?C"
    have bound: "l div 2 < length S" using assm(2)[unfolded raw_len] by auto
    have "?g k < ?g l"
    proof (cases "k div 2 = l div 2")
      case True
      have "k div 2 * 2 + k mod 2 = k" "l div 2 * 2 + l mod 2 = l" by auto
      hence less: "k div 2 * 2 + k mod 2 < l div 2 * 2 + l mod 2" using assm(1) by argo
      have "k mod 2 < l mod 2" using less[unfolded True] by linarith
      thus ?thesis using True by force
    next
      case False
      hence less: "k div 2 < l div 2 \<and> l div 2 < length S" using assm(1) bound by linarith
      have "k mod 2 < 2" by simp
      hence mid: "2 * score (k div 2) + k mod 2 < 2 * score (l div 2)" using score(2)[rule_format, OF less] by linarith
      thus ?thesis by force
    qed
  }
  hence raw_strict: "\<forall> k l . k < l \<and> l < length ?C \<longrightarrow> ?g k < ?g l" by blast
  obtain pos where pos: "\<forall> i < length ?F . pos i < length ?C \<and> ?F ! i = ?C ! (pos i)" "\<forall> i j . i < j \<and> j < length ?F \<longrightarrow> pos i < pos j" using filter_index_embedding[of "\<lambda>S_m . S_m \<noteq> {}" ?C] by blast
  let ?score' = "\<lambda>i . ?g (pos i)"
  have "\<forall> i j . i < j \<and> j < length ?F \<longrightarrow> pos i < pos j \<and> pos j < length (fst (upper_step \<A> a S))" using pos(2) pos(1)[rule_format, THEN conjunct1] by blast
  hence "\<forall> i j . i < j \<and> j < length ?F \<longrightarrow> ?score' i < ?score' j" using raw_strict by fast
  moreover have "\<forall> i < length ?F . \<forall> s \<in> ?F ! i . \<exists> run . greedy_run run \<A> (word @ [a]) \<and> last run = s \<and> acceptance_sum \<A> run = ?score' i"  using pos(1) raw by presburger
  ultimately show ?thesis using exI[of _ ?score'] unfolding upper_score_invariant_def by presburger
qed

lemma upper_score_invariant_run:
  assumes "automaton_well_defined \<A>" "run_well_defined Run (upper_part_pure \<A>) word"
  shows "upper_score_invariant \<A> word (last Run)"
using assms(2) proof (induction word arbitrary: Run rule: rev_induct)
  case Nil
  have well_def: "run_well_defined [initial_state \<A>] \<A> []" using assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct1] unfolding run_well_defined_def pseudo_run_well_defined_def by simp
  have "run_well_defined run \<A> [] \<longrightarrow> run = [initial_state \<A>]" for run unfolding run_well_defined_def pseudo_run_well_defined_def by (cases run) auto
  hence greedy: "greedy_run [initial_state \<A>] \<A> []" using well_def unfolding greedy_run_def by blast
  moreover have "Run = [[{initial_state \<A>}]]" using Nil.prems unfolding run_well_defined_def pseudo_run_well_defined_def upper_part_pure_def by (cases Run) auto
  ultimately show ?case unfolding upper_score_invariant_def by force
next
  case (snoc a word)
  have nonempty: "Run \<noteq> []" using snoc.prems unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  obtain Run' where "Run = Run' @ [last Run]" using append_butlast_last_id[OF nonempty] by metis
  hence prem: "pseudo_run_well_defined (Run' @ [last Run]) (upper_part_pure \<A>) (initial_state (upper_part_pure \<A>)) (word @ [a])" using snoc.prems unfolding run_well_defined_def by simp
  have props: "run_well_defined Run' (upper_part_pure \<A>) word" "(last Run', a, last Run) \<in> transitions (upper_part_pure \<A>)" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by blast+
  have covers: "\<forall> run . run_well_defined run \<A> word \<longrightarrow> last run \<in> \<Union> (set (last Run'))" using upper_run_covers[OF assms(1) props(1)] by blast
  have last: "last Run = filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> a (last Run')))" using props(2) unfolding upper_part_pure_def upper_transitions_def by fastforce
  show ?case using upper_score_invariant_step[OF snoc.IH[OF props(1)] covers] unfolding last .
qed

lemma greedy_run_score_order:
  assumes "automaton_well_defined \<A>" "run_well_defined Run (upper_part_pure \<A>) word" "greedy_run run1 \<A> word" "greedy_run run2 \<A> word" "i < length (last Run)" "j < length (last Run)" "last run1 \<in> (last Run) ! i" "last run2 \<in> (last Run) ! j"
  shows "i < j \<longleftrightarrow> acceptance_sum \<A> run1 < acceptance_sum \<A> run2"
proof -
  obtain score where score: "\<forall> k < length (last Run) . \<forall> s \<in> (last Run) ! k . \<exists> run . greedy_run run \<A> word \<and> last run = s \<and> acceptance_sum \<A> run = score k" "\<forall> k l . k < l \<and> l < length (last Run) \<longrightarrow> score k < score l" using upper_score_invariant_run[OF assms(1,2)] unfolding upper_score_invariant_def by blast
  obtain run1' where run1': "greedy_run run1' \<A> word" "last run1' = last run1" "acceptance_sum \<A> run1' = score i" using score(1)[rule_format, of i "last run1", OF assms(5,7)] by blast
  obtain run2' where run2': "greedy_run run2' \<A> word" "last run2' = last run2" "acceptance_sum \<A> run2' = score j" using score(1)[rule_format, of j "last run2", OF assms(6,8)] by blast
  have eq1: "acceptance_sum \<A> run1 = score i" using assms(3) run1' unfolding greedy_run_def by force
  have eq2: "acceptance_sum \<A> run2 = score j" using assms(4) run2' unfolding greedy_run_def by force
  have "i < j \<longleftrightarrow> score i < score j" using score(2)[rule_format, of i j] score(2)[rule_format, of j i] assms(5,6) linorder_less_linear[of i j] by auto
  thus ?thesis unfolding eq1 eq2 .
qed

text \<open>Greedy runs and upper components\<close>
definition upper_child :: "('s states list) state \<Rightarrow> 'a symbol \<Rightarrow> ('s, 'a) automaton \<Rightarrow> ('s states list) state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "upper_child p a \<A> q j k = (j < length p \<and> k < length q \<and> q ! k \<subseteq> {s2 . \<exists> s1 \<in> (p ! j) . (s1, a, s2) \<in> transitions \<A>} \<and> q ! k \<inter> snd (upper_step \<A> a (drop (Suc j) p)) = {})"

lemma greedy_run_no_right_successors:
  assumes "automaton_well_defined \<A>" "run_well_defined Run (upper_part_pure \<A>) word" "greedy_run (run @ [s]) \<A> (word @ [a])" "i < length (last Run)" "last run \<in> (last Run) ! i"
  shows "s \<notin> snd (upper_step \<A> a (drop (Suc i) (last Run)))"
proof
  assume "s \<in> snd (upper_step \<A> a (drop (Suc i) (last Run)))"
  then obtain s' where s': "s' \<in> \<Union> (set (drop (Suc i) (last Run)))" "(s', a, s) \<in> transitions \<A>" using snd_upper_step_eq_successors[of \<A> a "drop (Suc i) (last Run)"] by blast
  then obtain X where X: "X \<in> set (drop (Suc i) (last Run))" "s' \<in> X" by blast
  obtain k where k: "k < length (drop (Suc i) (last Run))" "(drop (Suc i) (last Run)) ! k = X" using X(1)[unfolded in_set_conv_nth] by blast
  hence j: "i < Suc i + k" "Suc i + k < length (last Run)" "s' \<in> (last Run) ! (Suc i + k)" using X(2) by simp+
  obtain run' where run': "greedy_run run' \<A> word" "last run' = s'" using upper_score_invariant_run[OF assms(1,2), unfolded upper_score_invariant_def] j(2,3) by blast
  have valid: "run_well_defined run' \<A> word" using run'(1) unfolding greedy_run_def by blast
  have "run_well_defined (run' @ [s]) \<A> (word @ [a])" using prun_well_defined_induction_snoc[OF valid[unfolded run_well_defined_def] s'(2)[folded run'(2)]] unfolding run_well_defined_def .
  moreover have "acceptance_sum \<A> (run @ [s]) < acceptance_sum \<A> (run' @ [s])" using j(1)[unfolded greedy_run_score_order[OF assms(1,2) greedy_run_snoc[OF assms(3)] run'(1) assms(4) j(2) assms(5) j(3)[folded run'(2)]]] unfolding acceptance_sum_snoc by simp
  ultimately show False using assms(3) unfolding greedy_run_def by simp
qed

lemma greedy_run_implies_upper_child:
  assumes "automaton_well_defined \<A>" "run_well_defined Run (upper_part_pure \<A>) word" "run_well_defined (Run @ [q]) (upper_part_pure \<A>) (word @ [a])" "greedy_run (run @ [s]) \<A> (word @ [a])" "i < length (last Run)" "last run \<in> (last Run) ! i" "k < length q" "s \<in> q ! k"
  shows "upper_child (last Run) a \<A> q i k"
proof -
  {
    fix t assume t: "t \<in> q ! k"
    obtain run' where run': "greedy_run run' \<A> (word @ [a])" "last run' = t" using upper_score_invariant_run[OF assms(1,3), simplified] assms(7) t unfolding upper_score_invariant_def by blast
    have nonempty: "run' \<noteq> []" using run'(1) unfolding greedy_run_def run_well_defined_def pseudo_run_well_defined_def by auto
    obtain run'' where run'': "run' = run'' @ [t]" using append_butlast_last_id[OF nonempty, unfolded run'(2)] by metis
    have greedy: "greedy_run (run'' @ [t]) \<A> (word @ [a])" using run'(1) unfolding run'' .
    hence prem: "pseudo_run_well_defined (run'' @ [t]) \<A> (initial_state \<A>) (word @ [a])" unfolding greedy_run_def run_well_defined_def by blast
    have eq: "acceptance_sum \<A> (run @ [s]) = acceptance_sum \<A> (run'' @ [t])" using greedy_run_score_order[OF assms(1,3) assms(4) greedy, of k k, simplified, OF assms(7,8) t] greedy_run_score_order[OF assms(1,3) greedy assms(4), of k k, simplified, OF assms(7) t assms(8)] by auto
    have valid: "run_well_defined run'' \<A> word" using greedy_run_snoc[OF greedy] unfolding greedy_run_def by blast
    obtain X where X: "X \<in> set (last Run)" "last run'' \<in> X" using upper_run_covers[OF assms(1,2) valid] by blast
    obtain j where j: "j < length (last Run)" "last Run ! j = X" using X(1)[unfolded in_set_conv_nth] by blast
    have equi: "i = j" using greedy_run_score_order[OF assms(1,2) greedy_run_snoc[OF assms(4)] greedy_run_snoc[OF greedy] assms(5) j(1) assms(6) X(2)[folded j(2)]] greedy_run_score_order[OF assms(1,2) greedy_run_snoc[OF greedy] greedy_run_snoc[OF assms(4)] j(1) assms(5) X(2)[folded j(2)] assms(6)] acceptance_sum_last_equal[OF eq[unfolded acceptance_sum_snoc], THEN conjunct1] by simp
    have "(\<exists> s' \<in> last Run ! i . (s', a, t) \<in> transitions \<A>) \<and> t \<notin> snd (upper_step \<A> a (drop (Suc i) (last Run)))" using prun_well_defined_snoc[OF prem, THEN conjunct2] X(2)[folded j(2) equi] greedy_run_no_right_successors[OF assms(1,2) greedy assms(5) X(2)[folded j(2) equi]] by blast
  }
  thus ?thesis using assms(5,7) unfolding upper_child_def by blast
qed

lemma lemma_3_4_12_left:
  assumes "automaton_well_defined \<A>" "omega_greedy_run omega_run \<A> omega_word"
  shows "\<exists> omega_Run js . omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word \<and> (\<forall> i . js i < length (omega_Run i) \<and> omega_run i \<in> (omega_Run i) ! (js i) \<and> omega_run (Suc i) \<in> (omega_Run (Suc i)) ! (js (Suc i)) \<and> upper_child (omega_Run i) (omega_word i) \<A> (omega_Run (Suc i)) (js i) (js (Suc i)))"
proof -
  have omega_run: "omega_pseudo_run_well_defined omega_run \<A> (initial_state \<A>) omega_word" using assms(2) unfolding omega_greedy_run_def omega_run_well_defined_def by blast
  obtain omega_Run where omega_Run: "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" using exists_unique_omega_run_for_deterministic_complete_automaton[OF upper_part_pure_well_defined[OF assms(1)] deterministic_complete_property_upper_part_pure[OF assms(1)] well_def_implies_omega_word_well_defined[OF assms(1) omega_run, folded upper_part_pure_alphabet[of \<A>]]] by blast
  define js where "js = (\<lambda>n . LEAST j . j < length (omega_Run n) \<and> omega_run n \<in> (omega_Run n) ! j)"
  {
    fix n
    have Rpre: "run_well_defined (pre_omega_run omega_Run n) (upper_part_pure \<A>) (pre_omega_word omega_word n)" using omega_prun_implies_pre_prun_well_defined[OF omega_Run[unfolded omega_run_well_defined_def], of n] unfolding run_well_defined_def .
    have "omega_run n \<in> \<Union> (set (omega_Run n))" using upper_run_covers[OF assms(1) Rpre omega_prun_implies_pre_prun_well_defined[OF omega_run, of n, folded run_well_defined_def]] unfolding pre_omega_run_last .
    hence existence: "\<exists> j < length (omega_Run n) . omega_run n \<in> (omega_Run n) ! j" using in_set_conv_nth[of _ "omega_Run n"] by fast
    have "js n < length (omega_Run n) \<and> omega_run n \<in> (omega_Run n) ! (js n)" using LeastI_ex[OF existence] unfolding js_def by blast
  }
  hence idx: "\<forall> n . js n < length (omega_Run n) \<and> omega_run n \<in> (omega_Run n) ! (js n)" by blast
  {
    fix n
    have Rpre: "run_well_defined (pre_omega_run omega_Run n) (upper_part_pure \<A>) (pre_omega_word omega_word n)" using omega_prun_implies_pre_prun_well_defined[OF omega_Run[unfolded omega_run_well_defined_def], of n] unfolding run_well_defined_def .
    have Rnext: "run_well_defined (pre_omega_run omega_Run (Suc n)) (upper_part_pure \<A>) (pre_omega_word omega_word (Suc n))" using omega_prun_implies_pre_prun_well_defined[OF omega_Run[unfolded omega_run_well_defined_def], of "Suc n"] unfolding run_well_defined_def .
    have greedy: "greedy_run (pre_omega_run omega_run (Suc n)) \<A> (pre_omega_word omega_word (Suc n))" using assms(2) unfolding omega_greedy_run_def by blast
    have rSuc: "pre_omega_run omega_run (Suc n) = pre_omega_run omega_run n @ [omega_run (Suc n)]" unfolding pre_omega_run_def by simp
    have RSuc: "pre_omega_run omega_Run (Suc n) = pre_omega_run omega_Run n @ [omega_Run (Suc n)]" unfolding pre_omega_run_def by simp
    have wSuc: "pre_omega_word omega_word (Suc n) = pre_omega_word omega_word n @ [omega_word n]" unfolding pre_omega_word_def by simp
    have "upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))" using greedy_run_implies_upper_child[OF assms(1) Rpre Rnext[unfolded RSuc wSuc] greedy[unfolded rSuc wSuc], unfolded pre_omega_run_last, of "js n" "js (Suc n)"] idx[rule_format, of n] idx[rule_format, of "Suc n"] by blast
  }
  thus ?thesis using omega_Run idx by blast
qed

lemma upper_child_greedy_extension:
  assumes "automaton_well_defined \<A>" "run_well_defined Run (upper_part_pure \<A>) word" "greedy_run run \<A> word" "upper_child (last Run) a \<A> q i k" "last run \<in> (last Run) ! i" "(last run, a, s) \<in> transitions \<A>" "s \<in> q ! k"
  shows "greedy_run (run @ [s]) \<A> (word @ [a])"
proof -
  have right: "s \<notin> snd (upper_step \<A> a (drop (Suc i) (last Run)))" using assms(4,7) unfolding upper_child_def by blast
  obtain score where score: "\<forall> j < length (last Run) . \<forall> t \<in> (last Run) ! j . \<exists> run' . greedy_run run' \<A> word \<and> last run' = t \<and> acceptance_sum \<A> run' = score j" "\<forall> j k . j < k \<and> k < length (last Run) \<longrightarrow> score j < score k" using upper_score_invariant_run[OF assms(1,2)] unfolding upper_score_invariant_def by blast
  obtain run' where "greedy_run run' \<A> word" "last run' = last run" "acceptance_sum \<A> run' = score i" using score(1)[rule_format, of i "last run", OF assms(4)[unfolded upper_child_def, THEN conjunct1] assms(5)] by blast
  hence score_run: "acceptance_sum \<A> run = score i" using assms(3) unfolding greedy_run_def by fastforce
  {
    fix run'' assume run'': "run_well_defined run'' \<A> word" "(last run'', a, s) \<in> transitions \<A>"
    obtain X where X: "X \<in> set (last Run)" "last run'' \<in> X" using upper_run_covers[OF assms(1,2) run''(1)] by blast
    obtain j where j: "j < length (last Run)" "(last Run) ! j = X" using X(1)[unfolded in_set_conv_nth] by blast
    have ji: "j \<le> i"
    proof (rule ccontr)
      assume "\<not> j \<le> i"
      hence ij: "i < j" by simp
      hence offset: "j - Suc i < length (drop (Suc i) (last Run))" using j(1) by fastforce
      hence equi: "(drop (Suc i) (last Run)) ! (j - Suc i) = (last Run) ! j" using ij by simp
      have "last run'' \<in> \<Union> (set (drop (Suc i) (last Run)))" using X(2)[folded j(2), folded equi] offset in_set_conv_nth[of "drop (Suc i) (last Run) ! (j - Suc i)" "drop (Suc i) (last Run)"] by blast
      hence "s \<in> snd (upper_step \<A> a (drop (Suc i) (last Run)))" using run''(2) snd_upper_step_eq_successors[of \<A> a "drop (Suc i) (last Run)"] by blast
      thus False using right by blast
    qed
    obtain run''' where run''': "greedy_run run''' \<A> word" "last run''' = last run''" "acceptance_sum \<A> run''' = score j" using score(1)[rule_format, of j "last run''", OF j(1) X(2)[folded j(2)]] by blast
    have le: "acceptance_sum \<A> run'' \<le> score j" using run''' run''(1) unfolding greedy_run_def by force
    have "score j \<le> score i" using score(2)[rule_format, of j i] ji assms(4)[unfolded upper_child_def, THEN conjunct1] by (cases "j = i") auto
    hence "acceptance_sum \<A> run'' \<le> acceptance_sum \<A> run" using le score_run by simp
  }
  hence maximal: "\<forall> run'' . run_well_defined run'' \<A> word \<and> (last run'', a, s) \<in> transitions \<A> \<longrightarrow> acceptance_sum \<A> run'' \<le> acceptance_sum \<A> run" by blast
  have valid: "run_well_defined run \<A> word" using assms(3) unfolding greedy_run_def by blast
  show ?thesis using greedy_run_extension_max[OF valid assms(6) maximal] .
qed

lemma lemma_3_4_12_right:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run \<A> omega_word" "\<exists> omega_Run js . omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word \<and> (\<forall> i . js i < length (omega_Run i) \<and> omega_run i \<in> (omega_Run i) ! (js i) \<and> omega_run (Suc i) \<in> (omega_Run (Suc i)) ! (js (Suc i)) \<and> upper_child (omega_Run i) (omega_word i) \<A> (omega_Run (Suc i)) (js i) (js (Suc i)))"
  shows "omega_greedy_run omega_run \<A> omega_word"
proof -
  obtain omega_Run js where omega_Run: "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" "\<forall> i . js i < length (omega_Run i) \<and> omega_run i \<in> (omega_Run i) ! (js i) \<and> omega_run (Suc i) \<in> (omega_Run (Suc i)) ! (js (Suc i)) \<and> upper_child (omega_Run i) (omega_word i) \<A> (omega_Run (Suc i)) (js i) (js (Suc i))" using assms(3) by blast
  {
    fix n
    have "greedy_run (pre_omega_run omega_run n) \<A> (pre_omega_word omega_word n)"
    proof (induction n)
      case 0
      have r0: "omega_run 0 = initial_state \<A>" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
      have "run_well_defined [initial_state \<A>] \<A> []" using assms(1) unfolding automaton_well_defined_def run_well_defined_def pseudo_run_well_defined_def by auto
      moreover have "run_well_defined run \<A> [] \<longrightarrow> run = [initial_state \<A>]" for run unfolding run_well_defined_def pseudo_run_well_defined_def by (cases run) auto
      ultimately have "greedy_run [initial_state \<A>] \<A> []" unfolding greedy_run_def by blast
      thus ?case using r0 unfolding pre_omega_run_def pre_omega_word_def by simp
    next
      case (Suc n)
      have Rpre: "run_well_defined (pre_omega_run omega_Run n) (upper_part_pure \<A>) (pre_omega_word omega_word n)" using omega_prun_implies_pre_prun_well_defined[OF omega_Run(1)[unfolded omega_run_well_defined_def], of n] unfolding run_well_defined_def .
      have props: "omega_run n \<in> (omega_Run n) ! (js n)" "omega_run (Suc n) \<in> (omega_Run (Suc n)) ! (js (Suc n))" "upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))" using omega_Run(2)[rule_format, of n] by blast+
      have child: "upper_child (last (pre_omega_run omega_Run n)) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))" using props(3) unfolding pre_omega_run_last .
      have parent: "last (pre_omega_run omega_run n) \<in> (last (pre_omega_run omega_Run n)) ! (js n)" using props(1) unfolding pre_omega_run_last .
      have trans: "(last (pre_omega_run omega_run n), omega_word n, omega_run (Suc n)) \<in> transitions \<A>" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def pre_omega_run_last by auto
      have rSuc: "pre_omega_run omega_run (Suc n) = pre_omega_run omega_run n @ [omega_run (Suc n)]" unfolding pre_omega_run_def by simp
      have wSuc: "pre_omega_word omega_word (Suc n) = pre_omega_word omega_word n @ [omega_word n]" unfolding pre_omega_word_def by simp
      show ?case using upper_child_greedy_extension[OF assms(1) Rpre Suc.IH child parent trans props(2)] unfolding rSuc wSuc .
    qed
  }
  thus ?thesis using assms(2) unfolding omega_greedy_run_def by blast
qed

theorem lemma_3_4_12:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run \<A> omega_word"
  shows "(\<exists> omega_Run js . omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word \<and> (\<forall> i . js i < length (omega_Run i) \<and> omega_run i \<in> (omega_Run i) ! (js i) \<and> omega_run (Suc i) \<in> (omega_Run (Suc i)) ! (js (Suc i)) \<and> upper_child (omega_Run i) (omega_word i) \<A> (omega_Run (Suc i)) (js i) (js (Suc i)))) \<longleftrightarrow> omega_greedy_run omega_run \<A> omega_word"
  using lemma_3_4_12_left[OF assms(1), of omega_run omega_word] lemma_3_4_12_right[OF assms] by blast

text \<open>Upper threads and Büchi acceptance\<close>
definition upper_continued :: "('s states list) omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "upper_continued omega_Run \<A> omega_word i j = (\<exists> js . js i = j \<and> (\<forall> n \<ge> i . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))))"

definition upper_slice_continued_F :: "('s states list) omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> nat \<Rightarrow> bool" where "upper_slice_continued_F omega_Run \<A> omega_word i = (\<exists> j < length (omega_Run i) . upper_continued omega_Run \<A> omega_word i j \<and> (omega_Run i) ! j \<subseteq> accepting_states \<A>)"

definition upper_accepting_thread :: "('s states list) omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> bool" where "upper_accepting_thread omega_Run \<A> omega_word = (\<exists> js . (\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))) \<and> infinite {n . (omega_Run n) ! (js n) \<subseteq> accepting_states \<A>})"

lemma omega_run_uniform_components:
  assumes "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word"
  shows "\<forall> n j . j < length (omega_Run n) \<longrightarrow> omega_Run n ! j \<subseteq> accepting_states \<A> \<or> omega_Run n ! j \<inter> accepting_states \<A> = {}"
proof -
  {
    fix n j assume assm: "j < length (omega_Run n)"
    have "omega_Run n ! j \<subseteq> accepting_states \<A> \<or> omega_Run n ! j \<inter> accepting_states \<A> = {}"
    proof (cases n)
      case 0
      hence "omega_Run n = [{initial_state \<A>}]" using assms unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def upper_part_pure_def by simp
      thus ?thesis using assm by auto
    next
      case (Suc m)
      have "(omega_Run m, omega_word m, omega_Run (Suc m)) \<in> transitions (upper_part_pure \<A>)" using assms unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
      hence equi: "omega_Run n = filter (\<lambda>S . S \<noteq> {}) (fst (upper_step \<A> (omega_word m) (omega_Run m)))" unfolding Suc upper_part_pure_def upper_transitions_def by simp
      have uniform: "S_m \<in> set (fst (upper_step \<A> (omega_word m) S)) \<longrightarrow> S_m \<subseteq> accepting_states \<A> \<or> S_m \<inter> accepting_states \<A> = {}" for S S_m by (induction S) (auto simp: Let_def split: prod.splits)
      have in_set: "omega_Run n ! j \<in> set (fst (upper_step \<A> (omega_word m) (omega_Run m)))" using nth_mem[OF assm] unfolding equi by auto
      show ?thesis using uniform[rule_format, OF in_set] .
    qed
  }
  thus ?thesis by blast
qed

lemma upper_child_parent_exists:
  assumes "(p, a, q) \<in> upper_transitions \<A>" "k < length q"
  shows "\<exists> j < length p . upper_child p a \<A> q j k"
proof -
  have witnesses: "\<forall> X \<in> set (fst (upper_step \<A> a p)) . \<exists> j < length p . X \<subseteq> {s2 . \<exists> s1 \<in> p ! j . (s1, a, s2) \<in> transitions \<A>} \<and> X \<inter> snd (upper_step \<A> a (drop (Suc j) p)) = {}"
  proof (induction p)
    case Nil show ?case by simp
  next
    case (Cons S_m p)
    obtain components seen where rec: "upper_step \<A> a p = (components, seen)" by (cases "upper_step \<A> a p") auto
    let ?post = "{s2 . \<exists> s1 \<in> S_m . (s1, a, s2) \<in> transitions \<A>}"
    let ?fresh = "?post - seen"
    {
      fix X assume X: "X \<in> set (fst (upper_step \<A> a (S_m # p)))"
      hence alt: "X = ?fresh - accepting_states \<A> \<or> X = ?fresh \<inter> accepting_states \<A> \<or> X \<in> set components" using rec unfolding upper_step.simps(2) Let_def by auto
      have "\<exists> j < length (S_m # p) . X \<subseteq> {s2 . \<exists> s1 \<in> (S_m # p) ! j . (s1, a, s2) \<in> transitions \<A>} \<and> X \<inter> snd (upper_step \<A> a (drop (Suc j) (S_m # p))) = {}"
      proof (cases "X \<in> set components")
        case True
        then obtain j where "j < length p" "X \<subseteq> {s2 . \<exists> s1 \<in> p ! j . (s1, a, s2) \<in> transitions \<A>}" "X \<inter> snd (upper_step \<A> a (drop (Suc j) p)) = {}" using Cons.IH unfolding rec by force
        thus ?thesis using exI[of _ "Suc j"] by simp
      next
        case False
        hence "X \<subseteq> ?post" "X \<inter> seen = {}" using alt by blast+
        hence "0 < length (S_m # p)" "X \<subseteq> {s2 . \<exists> s1 \<in> (S_m # p) ! 0 . (s1, a, s2) \<in> transitions \<A>}" "X \<inter> snd (upper_step \<A> a (drop (Suc 0) (S_m # p))) = {}" using rec by auto
        thus ?thesis using exI[of _ 0] by blast
      qed
    }
    thus ?case by blast
  qed
  moreover have "q ! k \<in> set (fst (upper_step \<A> a p))" using nth_mem[OF assms(2)] assms(1) unfolding upper_transitions_def by auto
  ultimately show ?thesis using assms(2) unfolding upper_child_def by simp
qed

lemma upper_continued_implies_global_thread:
  assumes "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" "upper_continued omega_Run \<A> omega_word i j"
  shows "\<exists> js . js i = j \<and> (\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n)))"
proof -
  {
    fix i js assume tail: "\<forall> n \<ge> i . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))"
    have "\<exists> ks . (\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (ks n) (ks (Suc n))) \<and> (\<forall> n \<ge> i . ks n = js n)"
    using tail proof (induction i arbitrary: js)
      case 0 thus ?case by blast
    next
      case (Suc i)
      have lt: "js (Suc i) < length (omega_Run (Suc i))" using Suc.prems unfolding upper_child_def by blast
      have trans: "(omega_Run i, omega_word i, omega_Run (Suc i)) \<in> upper_transitions \<A>" using assms(1) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def upper_part_pure_def by auto
      obtain k where child: "upper_child (omega_Run i) (omega_word i) \<A> (omega_Run (Suc i)) k (js (Suc i))" using upper_child_parent_exists[OF trans lt] by blast
      let ?js = "js (i := k)"
      have next_n: "\<forall> n \<ge> i . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (?js n) (?js (Suc n))" using child Suc.prems by auto
      obtain ks where ks: "\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (ks n) (ks (Suc n))" "\<forall> n \<ge> i . ks n = ?js n" using Suc.IH[OF next_n] by blast
      have "\<forall> n \<ge> Suc i . ks n = js n" using ks(2) by simp
      thus ?case using ks(1) by blast
    qed
  }
  hence "\<forall> i js . (\<forall> n \<ge> i . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))) \<longrightarrow> (\<exists> ks . (\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (ks n) (ks (Suc n))) \<and> (\<forall> n \<ge> i . ks n = js n))" by blast
  moreover obtain js where "js i = j" "\<forall> n \<ge> i . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))" using assms(2) unfolding upper_continued_def by blast
  ultimately show ?thesis by blast
qed

lemma upper_child_parent_unique:
  assumes "upper_child p a \<A> q i k" "upper_child p a \<A> q j k" "q ! k \<noteq> {}"
  shows "i = j"
proof (rule ccontr)
  assume "i \<noteq> j"
  hence "i < j \<or> j < i" by auto
  then obtain m n where mn: "m < n" "upper_child p a \<A> q m k" "upper_child p a \<A> q n k" using assms(1,2) by blast
  obtain s where s: "s \<in> q ! k" using assms(3) by blast
  then obtain t where t: "t \<in> p ! n" "(t, a, s) \<in> transitions \<A>" "n < length p" using mn(3) unfolding upper_child_def by blast
  have idx: "n - Suc m < length (drop (Suc m) p)" "(drop (Suc m) p) ! (n - Suc m) = p ! n" using mn(1) t(3) by auto
  have "t \<in> \<Union> (set (drop (Suc m) p))" using t(1)[folded idx(2)] nth_mem[OF idx(1)] by blast
  hence "s \<in> snd (upper_step \<A> a (drop (Suc m) p))" using t(2) snd_upper_step_eq_successors[of \<A> a "drop (Suc m) p"] by blast
  thus False using mn(2) s unfolding upper_child_def by blast
qed

lemma finite_upper_threads:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word"
  shows "finite {js . \<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))} \<and> card {js . \<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))} \<le> card (states \<A>)"
proof -
  let ?T = "{js . \<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))}"
  have states: "\<forall> n . omega_Run n \<in> upper_states \<A>" using well_def_implies_omega_prun_states[OF upper_part_pure_well_defined[OF assms(1)] assms(2)[unfolded omega_run_well_defined_def]] unfolding upper_part_pure_def by simp
  have valid: "\<forall> js n . js \<in> ?T \<longrightarrow> js n < length (omega_Run n)" unfolding upper_child_def by blast
  have "js \<in> ?T \<and> ks \<in> ?T \<and> js (Suc n) = ks (Suc n) \<longrightarrow> omega_Run (Suc n) ! js (Suc n) \<noteq> {}" for js ks n using states[rule_format, of "Suc n"] nth_mem[OF valid[rule_format, of js "Suc n"]] unfolding upper_states_def by blast
  hence unique: "js \<in> ?T \<and> ks \<in> ?T \<and> js (Suc n) = ks (Suc n) \<longrightarrow> js n = ks n" for js ks n using upper_child_parent_unique[of "omega_Run _" "omega_word _" \<A> "omega_Run (Suc _)"] unfolding mem_Collect_eq by metis
  {
    fix js ks n assume assm: "js \<in> ?T" "ks \<in> ?T" "js n = ks n"
    have "\<forall> m \<le> n . js m = ks m"
    using assm(3) proof (induction n)
      case 0 thus ?case by blast
    next
      case (Suc n)
      have props: "js \<in> ?T \<and> ks \<in> ?T \<and> js (Suc n) = ks (Suc n)" using assm(1,2) Suc.prems by blast
      show ?case using Suc.prems Suc.IH[OF unique[rule_format, OF props]] le_SucE[of _ n "js _ = ks _"] by blast
    qed
  }
  hence prefix_eq: "\<forall> js ks n . js \<in> ?T \<and> ks \<in> ?T \<and> js n = ks n \<longrightarrow> (\<forall> m \<le> n . js m = ks m)" by blast
  {
    fix F assume assm: "F \<subseteq> ?T" "finite F"
    let ?P = "{(js, ks) \<in> F \<times> F . js \<noteq> ks}"
    let ?w = "\<lambda>(js, ks) . SOME n . js n \<noteq> ks n"
    let ?N = "Max (image ?w ?P)"
    have sub: "?P \<subseteq> F \<times> F" by blast
    have fin: "finite (F \<times> F)" using assm(2) by simp
    {
      fix js ks assume var: "js \<in> F" "ks \<in> F" "js ?N = ks ?N"
      hence in_T: "js \<in> ?T \<and> ks \<in> ?T \<and> js ?N = ks ?N" using assm(1) by blast+
      have "js = ks"
      proof (rule ccontr)
        assume ne: "js \<noteq> ks"
        hence ex: "\<exists> n . js n \<noteq> ks n" by blast
        have diff: "js (?w (js, ks)) \<noteq> ks (?w (js, ks))" using someI_ex[OF ex] by fast
        have "(js, ks) \<in> ?P" using var(1,2) ne by blast
        hence leq: "?w (js, ks) \<le> ?N" using Max_ge[of "image ?w ?P" "?w (js, ks)"] finite_subset[OF sub fin] by blast
        have "js (?w (js, ks)) = ks (?w (js, ks))" using prefix_eq[rule_format, OF in_T leq] .
        thus False using diff by blast
      qed
    }
    hence inj: "inj_on (\<lambda>js . js ?N) F" using inj_onI[of F "\<lambda>js . js ?N"] by blast
    have "card F \<le> length (omega_Run ?N)" using card_inj_on_le[OF inj, of "{..<length (omega_Run ?N)}"] valid assm(1) by auto
    also have "... \<le> card (states \<A>)" using states[rule_format, of ?N] unfolding upper_states_def by blast
    finally have "card F \<le> card (states \<A>)" .
  }
  hence "\<forall> F . F \<subseteq> ?T \<and> finite F \<longrightarrow> card F \<le> card (states \<A>)" by blast
  thus ?thesis using finite_if_finite_subsets_card_bdd[of ?T "card (states \<A>)"] by blast
qed

lemma infinite_slices_implies_upper_accepting_thread:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" "infinite {i . upper_slice_continued_F omega_Run \<A> omega_word i}"
  shows "upper_accepting_thread omega_Run \<A> omega_word"
proof -
  let ?T = "{js . \<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))}"
  {
    fix i assume assm: "upper_slice_continued_F omega_Run \<A> omega_word i"
    then obtain j where j: "upper_continued omega_Run \<A> omega_word i j" "(omega_Run i) ! j \<subseteq> accepting_states \<A>" unfolding upper_slice_continued_F_def by blast
    obtain js where js: "js i = j" "\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))" using upper_continued_implies_global_thread[OF assms(2) j(1)] by blast
    have "\<exists> js \<in> ?T . (omega_Run i) ! (js i) \<subseteq> accepting_states \<A>" using js j(2) by blast
  }
  hence cover: "{i . upper_slice_continued_F omega_Run \<A> omega_word i} \<subseteq> (\<Union> js \<in> ?T . {i . (omega_Run i) ! (js i) \<subseteq> accepting_states \<A>})" by blast
  have "\<exists> js \<in> ?T . infinite {i . (omega_Run i) ! (js i) \<subseteq> accepting_states \<A>}" using finite_upper_threads[OF assms(1,2), THEN conjunct1] finite_subset[OF cover] assms(3) by blast
  thus ?thesis unfolding upper_accepting_thread_def by blast
qed

lemma upper_thread_finite_run:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" "\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))"
  shows "\<forall> n s . s \<in> omega_Run n ! js n \<longrightarrow> (\<exists> run . run_well_defined run \<A> (pre_omega_word omega_word n) \<and> last run = s \<and> (\<forall> m \<le> n . run ! m \<in> omega_Run m ! js m))"
proof -
  {
    fix n
    have "\<forall> s \<in> omega_Run n ! js n . \<exists> run . run_well_defined run \<A> (pre_omega_word omega_word n) \<and> last run = s \<and> (\<forall> m \<le> n . run ! m \<in> omega_Run m ! js m)"
    proof (induction n)
      case 0
      have init: "omega_Run 0 = [{initial_state \<A>}]" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def upper_part_pure_def by auto
      have "js 0 < length (omega_Run 0)" using assms(3) unfolding upper_child_def by blast
      hence "js 0 = 0" using init by simp
      thus ?case using init assms(1)[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct1] exI[of _ "[initial_state \<A>]"] pre_omega_word_length[of omega_word 0] unfolding run_well_defined_def pseudo_run_well_defined_def by auto
    next
      case (Suc n)
      {
        fix s assume s: "s \<in> omega_Run (Suc n) ! js (Suc n)"
        then obtain t where t: "t \<in> omega_Run n ! js n" "(t, omega_word n, s) \<in> transitions \<A>" using assms(3) unfolding upper_child_def by blast
        obtain run where run: "run_well_defined run \<A> (pre_omega_word omega_word n)" "last run = t" "\<forall> m \<le> n . run ! m \<in> omega_Run m ! js m" using Suc.IH[rule_format, OF t(1)] by blast
        have len: "length run = Suc n" using run(1) pre_omega_word_length[of omega_word n] unfolding run_well_defined_def pseudo_run_well_defined_def by force
        have ext: "run_well_defined (run @ [s]) \<A> (pre_omega_word omega_word (Suc n))" using prun_well_defined_induction_snoc[OF run(1)[unfolded run_well_defined_def] t(2)[folded run(2)]] unfolding pre_omega_word_Suc run_well_defined_def .
        have "\<forall> m \<le> Suc n . (run @ [s]) ! m \<in> omega_Run m ! js m" using run(3) s len unfolding nth_append by fastforce
        hence "\<exists> run . run_well_defined run \<A> (pre_omega_word omega_word (Suc n)) \<and> last run = s \<and> (\<forall> m \<le> Suc n . run ! m \<in> omega_Run m ! js m)" using ext exI[of _ "run @ [s]"] by auto
      }
      thus ?case by blast
    qed
  }
  thus ?thesis by blast
qed

lemma upper_thread_has_omega_run:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" "\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))"
  shows "\<exists> omega_run . omega_run_well_defined omega_run \<A> omega_word \<and> (\<forall> n . omega_run n \<in> omega_Run n ! js n)"
proof -
  let ?R = "\<lambda>n . {run . run_well_defined run \<A> (pre_omega_word omega_word n) \<and> (\<forall> m \<le> n . run ! m \<in> omega_Run m ! js m)}"
  have valid: "\<forall> n . js n < length (omega_Run n)" using assms(3) unfolding upper_child_def by blast
  have "\<forall> n . omega_Run n \<in> upper_states \<A>" using well_def_implies_omega_prun_states[OF upper_part_pure_well_defined[OF assms(1)] assms(2)[unfolded omega_run_well_defined_def]] unfolding upper_part_pure_def by simp
  hence "\<forall> n . omega_Run n ! js n \<noteq> {}" using nth_mem[OF valid[rule_format]] unfolding upper_states_def by blast
  hence prefixes: "\<forall> n . ?R n \<noteq> {}" using upper_thread_finite_run[OF assms] by blast
  have sub: "\<forall> n . ?R n \<subseteq> {run . set run \<subseteq> states \<A> \<and> length run = Suc n}" using well_defined_implies_prun_states[OF assms(1), of _ "initial_state \<A>" "pre_omega_word omega_word _"] unfolding run_well_defined_def pseudo_run_well_defined_def pre_omega_word_length by auto
  hence fin: "\<forall> n . finite (?R n)" using finite_subset[OF sub[rule_format] finite_lists_length_eq[OF assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]]] by blast  
  have lengths: "\<forall> n run run' . run \<in> ?R n \<and> run' \<in> ?R n \<longrightarrow> length run = length run'" unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  {
    fix n run assume assm: "run \<in> ?R (Suc n)"
    hence len: "length run = Suc (Suc n)" unfolding run_well_defined_def pseudo_run_well_defined_def pre_omega_word_def by auto
    have well_def: "run_well_defined run \<A> (pre_omega_word omega_word (Suc n))" using assm by blast
    have "run_well_defined (take (Suc n) run) \<A> (pre_omega_word omega_word n)" using run_well_defined_take[OF well_def, of n] pre_omega_word_length[of omega_word n] unfolding pre_omega_word_Suc by simp
    hence "take (Suc n) run \<in> ?R n" using assm by force
    moreover have "take (Suc n) run \<prec> run" using proper_prefix_take[of "Suc n" run] len by simp
    ultimately have "\<exists> run' \<in> ?R n . run' \<prec> run" by blast
  }
  hence pred: "\<forall> n run . run \<in> ?R (Suc n) \<longrightarrow> (\<exists> run' \<in> ?R n . run' \<prec> run)" by blast
  obtain rseq where rseq: "\<forall> n . rseq n \<in> ?R n \<and> rseq n \<prec> rseq (Suc n)" using finite_prefix_tree_has_chain[OF fin lengths pred] prefixes by blast
  hence chain: "\<forall> n . rseq n \<prec> rseq (Suc n)" by blast
  have len: "\<forall> n . length (rseq (Suc n)) = Suc (Suc n)" using rseq[rule_format, of "Suc _", THEN conjunct1] pre_omega_word_length[of omega_word "Suc _"] unfolding run_well_defined_def pseudo_run_well_defined_def by simp
  have well: "\<forall> n . run_well_defined (rseq (Suc n)) \<A> (pre_omega_word omega_word (length (rseq (Suc n)) - 1))" using rseq[rule_format, of "Suc _", THEN conjunct1] unfolding len[rule_format] by simp
  have "\<forall> n . rseq (Suc n) ! n \<in> omega_Run n ! js n" using rseq[rule_format, of "Suc _", THEN conjunct1] by simp
  hence "\<forall> n . rho_from_chain rseq n \<in> omega_Run n ! js n" unfolding rho_from_chain_def .
  thus ?thesis using rho_from_chain_well_defined[OF chain well] by blast
qed

corollary cor_3_4_15_pure:
  assumes "automaton_well_defined \<A>"
  shows "omega_word \<in> omega_language_auto \<A> \<longleftrightarrow> (\<exists> omega_Run . omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word \<and> infinite {i . upper_slice_continued_F omega_Run \<A> omega_word i})"
proof
  assume assm: "omega_word \<in> omega_language_auto \<A>"
  obtain omega_run where omega_run: "omega_run_accepting omega_run \<A> omega_word" "omega_greedy_run omega_run \<A> omega_word" using cor_3_1_11[OF assms, of omega_word] assm unfolding omega_language_auto_def by blast
  obtain omega_Run js where omega_Run: "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" "\<forall> n . js n < length (omega_Run n) \<and> omega_run n \<in> (omega_Run n) ! (js n)" "\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))" using lemma_3_4_12_left[OF assms omega_run(2)] by blast
  have inf: "infinite {n . omega_run n \<in> accepting_states \<A>}" using omega_run(1) unfolding omega_run_accepting_def infinite_nat_iff_unbounded by blast
  have sub1: "{n . omega_run n \<in> accepting_states \<A>} \<subseteq> {n . (omega_Run n) ! (js n) \<subseteq> accepting_states \<A>}" using omega_Run(2) omega_run_uniform_components[OF omega_Run(1)] by blast
  have sub2: "{n . (omega_Run n) ! (js n) \<subseteq> accepting_states \<A>} \<subseteq> {i . upper_slice_continued_F omega_Run \<A> omega_word i}" using omega_Run(3) unfolding upper_slice_continued_F_def upper_continued_def upper_child_def by blast
  show "\<exists> omega_Run . omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word \<and> infinite {i . upper_slice_continued_F omega_Run \<A> omega_word i}" using omega_Run(1) infinite_super[OF subset_trans[OF sub1 sub2] inf] by blast
next
  assume "\<exists> omega_Run . omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word \<and> infinite {i . upper_slice_continued_F omega_Run \<A> omega_word i}"
  then obtain omega_Run where props: "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" "infinite {i . upper_slice_continued_F omega_Run \<A> omega_word i}" by blast
  obtain js where js: "\<forall> n . upper_child (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n))" "infinite {n . omega_Run n ! js n \<subseteq> accepting_states \<A>}" using infinite_slices_implies_upper_accepting_thread[OF assms props] unfolding upper_accepting_thread_def by blast
  obtain omega_run where run: "omega_run_well_defined omega_run \<A> omega_word" "\<forall> n . omega_run n \<in> omega_Run n ! js n" using upper_thread_has_omega_run[OF assms props(1) js(1)] by blast
  have sub: "{n . omega_Run n ! js n \<subseteq> accepting_states \<A>} \<subseteq> {n . omega_run n \<in> accepting_states \<A>}" using run(2) by blast
  show "omega_word \<in> omega_language_auto \<A>" using run(1) infinite_super[OF sub js(2)] unfolding omega_language_auto_def omega_run_accepting_def infinite_nat_iff_unbounded by blast
qed




text \<open>Upper components use the marker 3, distinguishing them from lower components with colors 0, 1, and 2.\<close>
definition upper_part :: "('s, 'a) automaton \<Rightarrow> (('s states \<times> nat) list, 'a) automaton" where "upper_part \<A> = (type_encode_automaton (upper_part_pure \<A>) (map (cross_renaming_iso 3)) id)"

lemma upper_part_alphabet: "alphabet (upper_part \<A>) = alphabet \<A>"
  unfolding upper_part_def type_encode_automaton_alphabet_soft upper_part_pure_def by simp

proposition map_cross_renaming_iso_bij_betw: "bij_betw (map (cross_renaming_iso n)) (states \<A>) (image (map (cross_renaming_iso n)) (states \<A>))"
proof -
  have "inj (cross_renaming_iso n)" unfolding cross_renaming_iso_def inj_def by auto
  hence "inj (map (cross_renaming_iso n))" by auto
  thus ?thesis unfolding bij_betw_def inj_on_def by auto
qed

theorem upper_part_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (upper_part \<A>)"
  using type_encode_automaton_well_defined[OF upper_part_pure_well_defined[OF assms] map_cross_renaming_iso_bij_betw[of 3 "upper_part_pure \<A>"], of id, simplified] unfolding upper_part_def .

theorem deterministic_complete_property_upper_part:
  assumes "automaton_well_defined \<A>"
  shows "deterministic_complete_property (upper_part \<A>)"
  using type_encode_automaton_deterministic_complete_property[OF upper_part_pure_well_defined[OF assms] deterministic_complete_property_upper_part_pure[OF assms] map_cross_renaming_iso_bij_betw[of 3 "upper_part_pure \<A>"], of id, simplified] unfolding upper_part_def .

corollary upper_part_omega_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "omega_language_auto (upper_part_pure \<A>) = omega_language_auto (upper_part \<A>)"
  using type_encode_automaton_omega_language_correctness_soft[OF upper_part_pure_well_defined[OF assms] map_cross_renaming_iso_bij_betw[of 3 "upper_part_pure \<A>"], symmetric] unfolding upper_part_def .

lemma upper_part_iso_data:
  shows "bij_betw (map (cross_renaming_iso 3)) (states (upper_part_pure \<A>)) (states (upper_part \<A>)) \<and> bij_betw id (alphabet (upper_part_pure \<A>)) (alphabet (upper_part \<A>)) \<and> map (cross_renaming_iso 3) (initial_state (upper_part_pure \<A>)) = initial_state (upper_part \<A>) \<and> image (map (cross_renaming_iso 3)) (accepting_states (upper_part_pure \<A>)) = accepting_states (upper_part \<A>) \<and> image (\<lambda>(s1,a,s2) . (map (cross_renaming_iso 3) s1, id a, map (cross_renaming_iso 3) s2)) (transitions (upper_part_pure \<A>)) = transitions (upper_part \<A>)"
  using map_cross_renaming_iso_bij_betw[of 3 "upper_part_pure \<A>"] unfolding upper_part_def type_encode_automaton_def by auto

definition enc_upper_run where "enc_upper_run Run = map (cross_renaming_iso 3) \<circ> Run"

definition dec_upper_run where "dec_upper_run Run = map fst \<circ> Run"

lemma map_fst_cross_renaming_iso: "map fst (map (cross_renaming_iso n) list) = list"
  unfolding cross_renaming_iso_def by (induction list) auto

lemma dec_enc_upper_run: "dec_upper_run (enc_upper_run Run) = Run"
  using map_fst_cross_renaming_iso[of 3 "Run _"] unfolding comp_def dec_upper_run_def enc_upper_run_def by blast

lemma enc_upper_omega_run_well_defined:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined Run (upper_part_pure \<A>) omega_word"
  shows "omega_run_well_defined (enc_upper_run Run) (upper_part \<A>) omega_word"
  using assms(2) soft_iso_omega_prun_correct[OF upper_part_pure_well_defined[OF assms(1)], of "map (cross_renaming_iso 3)" "upper_part \<A>"] upper_part_iso_data[of \<A>] unfolding omega_run_well_defined_def enc_upper_run_def omega_map_def by fastforce

lemma dec_upper_omega_run_well_defined:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined Run (upper_part \<A>) omega_word"
  shows "omega_run_well_defined (dec_upper_run Run) (upper_part_pure \<A>) omega_word"
proof -
  have word: "omega_word_well_defined omega_word (alphabet (upper_part \<A>))" using well_def_implies_omega_word_well_defined [OF upper_part_well_defined[OF assms(1)] assms(2)[unfolded omega_run_well_defined_def]] .
  obtain Run' where Run': "omega_run_well_defined Run' (upper_part_pure \<A>) omega_word" using exists_unique_omega_run_for_deterministic_complete_automaton[OF upper_part_pure_well_defined[OF assms(1)] deterministic_complete_property_upper_part_pure[OF assms(1)] word[folded upper_part_pure_alphabet[of \<A>, folded upper_part_alphabet[of \<A>]]]] by blast
  have "Run = enc_upper_run Run'" using exists_unique_omega_run_for_deterministic_complete_automaton[OF upper_part_well_defined[OF assms(1)] deterministic_complete_property_upper_part[OF assms(1)] word] assms(2) enc_upper_omega_run_well_defined[OF assms(1) Run'] by blast
  thus ?thesis using dec_enc_upper_run[of Run'] Run' by auto
qed

definition upper_child_up :: "(('s states \<times> nat) list) state \<Rightarrow> 'a symbol \<Rightarrow> ('s, 'a) automaton \<Rightarrow> (('s states \<times> nat) list) state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where "upper_child_up p a \<A> q j k = upper_child (map fst p) a \<A> (map fst q) j k"

definition upper_slice_continued_F_up :: "(('s states \<times> nat) list) omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> nat \<Rightarrow> bool" where "upper_slice_continued_F_up omega_Run \<A> omega_word i = (\<exists> j < length (omega_Run i) . fst (omega_Run i ! j) \<subseteq> accepting_states \<A> \<and> (\<exists> js . js i = j \<and> (\<forall> n \<ge> i . upper_child_up (omega_Run n) (omega_word n) \<A> (omega_Run (Suc n)) (js n) (js (Suc n)))))"

lemma upper_slice_continued_F_up_iff: "upper_slice_continued_F_up omega_Run \<A> omega_word i \<longleftrightarrow> upper_slice_continued_F (dec_upper_run omega_Run) \<A> omega_word i"
proof -
  have "\<forall> j . j < length (omega_Run i) \<longrightarrow> map fst (omega_Run i) ! j = fst (omega_Run i ! j)" by simp
  hence "\<forall> j . (j < length (omega_Run i) \<and> fst (omega_Run i ! j) \<subseteq> accepting_states \<A>) \<longleftrightarrow> (j < length (map fst (omega_Run i)) \<and> map fst (omega_Run i) ! j \<subseteq> accepting_states \<A>)" by auto
  thus ?thesis unfolding upper_slice_continued_F_up_def upper_slice_continued_F_def upper_continued_def upper_child_up_def dec_upper_run_def comp_def by auto
qed

corollary cor_3_4_15:
  assumes "automaton_well_defined \<A>"
  shows "omega_word \<in> omega_language_auto \<A> \<longleftrightarrow> (\<exists> omega_Run . omega_run_well_defined omega_Run (upper_part \<A>) omega_word \<and> infinite {i . upper_slice_continued_F_up omega_Run \<A> omega_word i})"
proof
  assume assm: "omega_word \<in> omega_language_auto \<A>"
  obtain omega_Run where props: "omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word" "infinite {i . upper_slice_continued_F omega_Run \<A> omega_word i}" using assm[unfolded cor_3_4_15_pure[OF assms]] by blast
  have "infinite {i . upper_slice_continued_F_up (enc_upper_run omega_Run) \<A> omega_word i}" using props(2) unfolding upper_slice_continued_F_up_iff dec_enc_upper_run by simp
  thus "\<exists> omega_Run . omega_run_well_defined omega_Run (upper_part \<A>) omega_word \<and> infinite {i . upper_slice_continued_F_up omega_Run \<A> omega_word i}" using enc_upper_omega_run_well_defined[OF assms props(1)] by blast
next
  assume "\<exists> omega_Run . omega_run_well_defined omega_Run (upper_part \<A>) omega_word \<and> infinite {i . upper_slice_continued_F_up omega_Run \<A> omega_word i}"
  then obtain omega_Run where props: "omega_run_well_defined omega_Run (upper_part \<A>) omega_word" "infinite {i . upper_slice_continued_F_up omega_Run \<A> omega_word i}" by blast
  have "infinite {i . upper_slice_continued_F (dec_upper_run omega_Run) \<A> omega_word i}" using props(2) unfolding upper_slice_continued_F_up_iff by simp
  thus "omega_word \<in> omega_language_auto \<A>" using cor_3_4_15_pure[OF assms, of omega_word] dec_upper_omega_run_well_defined[OF assms props(1)] by blast
qed




text \<open>Construction of the lower part\<close>
definition lower_states :: "('s, 'a) automaton \<Rightarrow> ('s states \<times> nat) list states" where "lower_states \<A> = {S . S \<noteq> [] \<and> map fst S \<in> upper_states \<A> \<and> (\<forall> S_m \<in> set S . snd S_m \<in> {0, 1, 2})}"

fun lower_step :: "('s, 'a) automaton \<Rightarrow> 'a symbol \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> ('s states \<times> nat) list \<Rightarrow> ((('s states \<times> nat) list) \<times> 's states)" where
  "lower_step \<A> a recolor [] = ([], {})" |
  "lower_step \<A> a recolor (S_m # S) = (let (components, seen) = lower_step \<A> a recolor S; fresh = {s2 . \<exists>s1 \<in> fst S_m . (s1, a, s2) \<in> transitions \<A>} - seen; (cN, cF) = recolor (snd S_m) in ((fresh - accepting_states \<A>, cN) # (fresh \<inter> accepting_states \<A>, cF) # components, seen \<union> {s2 . \<exists>s1 \<in> fst S_m . (s1, a, s2) \<in> transitions \<A>}))"

definition lower_transitions :: "('s, 'a) automaton \<Rightarrow> ((('s states \<times> nat) list), 'a) transitions" where "lower_transitions \<A> = {(S, a, S') . S \<in> lower_states \<A> \<and> a \<in> alphabet \<A> \<and> S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a (if \<forall> S_m \<in> set S . snd S_m \<noteq> 2 then (\<lambda>c . (min (2 * c) 2, 2)) else (\<lambda>c . (c, max c 1))) S)) \<and> S' \<noteq> []}"

definition lower_transitions_from_upper :: "('s, 'a) automaton \<Rightarrow> ((('s states \<times> nat) list), 'a) transitions" where "lower_transitions_from_upper \<A> = {(S, a, S') . S \<in> states (upper_part \<A>) \<and> S \<noteq> [] \<and> a \<in> alphabet \<A> \<and> S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a (\<lambda>c . (0, 2)) S)) \<and> S' \<noteq> []}"

lemma lower_step_projection: "map fst (fst (lower_step \<A> a recolor S)) = fst (upper_step \<A> a (map fst S)) \<and> snd (lower_step \<A> a recolor S) = snd (upper_step \<A> a (map fst S))"
proof (induction S)
  case Nil show ?case by simp
next
  case (Cons S_m S)
  obtain components seen where rec: "lower_step \<A> a recolor S = (components, seen)" by (cases "lower_step \<A> a recolor S") auto
  obtain components' seen' where rec': "upper_step \<A> a (map fst S) = (components', seen')" by (cases "upper_step \<A> a (map fst S)") auto
  have equi: "map fst components = components'" "seen = seen'" using Cons.IH unfolding rec rec' by auto
  obtain cN cF where colors: "recolor (snd S_m) = (cN, cF)" by (cases "recolor (snd S_m)") auto
  have map_cons: "map fst (S_m # S) = fst S_m # map fst S" by simp
  show ?case using equi unfolding lower_step.simps(2) rec colors map_cons upper_step.simps(2) rec' Let_def by force
qed

lemma lower_step_filtered_projection: "map fst (filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a recolor S))) = filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> a (map fst S)))"
  using lower_step_projection[of \<A> a recolor S] filter_map[of "\<lambda>S_m . S_m \<noteq> {}" fst "fst (lower_step \<A> a recolor S)"] unfolding comp_def by argo

lemma lower_step_target_in_lower_states:
  assumes "automaton_well_defined \<A>" "map fst S \<in> upper_states \<A>" "a \<in> alphabet \<A>" "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a recolor S))" "S' \<noteq> []" "\<forall> S_m \<in> set S . fst (recolor (snd S_m)) \<in> {0, 1, 2} \<and> snd (recolor (snd S_m)) \<in> {0, 1, 2}"
  shows "S' \<in> lower_states \<A>"
proof -
  have trans: "(map fst S, a, map fst S') \<in> upper_transitions \<A>" using assms(2-4) lower_step_filtered_projection[of \<A> a recolor S] unfolding upper_transitions_def by auto
  have "\<forall> S_m \<in> set (fst (lower_step \<A> a recolor S)) . snd S_m \<in> {0, 1, 2}"
  using assms(6) proof (induction S)
    case Nil show ?case by simp
  next
    case (Cons S_m S)
    obtain components seen where rec: "lower_step \<A> a recolor S = (components, seen)" by (cases "lower_step \<A> a recolor S") auto
    obtain cN cF where colors: "recolor (snd S_m) = (cN, cF)" by (cases "recolor (snd S_m)") auto
    have step: "fst (lower_step \<A> a recolor (S_m # S)) = ({s2 . \<exists> s1 \<in> fst S_m . (s1, a, s2) \<in> transitions \<A>} - seen - accepting_states \<A>, cN) # (({s2 . \<exists> s1 \<in> fst S_m . (s1, a, s2) \<in> transitions \<A>} - seen) \<inter> accepting_states \<A>, cF) # components" unfolding lower_step.simps(2) rec colors Let_def by force
    have "\<forall> X \<in> set components . snd X \<in> {0, 1, 2}" using Cons unfolding rec by auto
    moreover have "cN \<in> {0, 1, 2} \<and> cF \<in> {0, 1, 2}" using Cons.prems colors by simp
    ultimately show ?case unfolding step by simp
  qed
  hence "\<forall> S_m \<in> set S' . snd S_m \<in> {0, 1, 2}" using assms(4) by simp
  thus ?thesis using upper_transitions_target_in_upper_states[OF assms(1) trans, THEN conjunct2, THEN conjunct2] assms(5) unfolding lower_states_def by blast
qed

lemma lower_transitions_target_in_lower_states:
  assumes "automaton_well_defined \<A>" "(S, a, S') \<in> lower_transitions \<A>"
  shows "S \<in> lower_states \<A> \<and> a \<in> alphabet \<A> \<and> S' \<in> lower_states \<A>"
proof -
  let ?recolor = "if \<forall> S_m \<in> set S . snd S_m \<noteq> 2 then (\<lambda>c . (min (2 * c) 2, 2)) else (\<lambda>c . (c, max c 1))"
  have src: "S \<in> lower_states \<A>" "a \<in> alphabet \<A>" using assms(2) unfolding lower_transitions_def by auto
  have target: "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a ?recolor S))" "S' \<noteq> []" using assms(2) unfolding lower_transitions_def by fast+
  have color: "\<forall> S_m \<in> set S . snd S_m \<in> {0, 1, 2}" using src(1) unfolding lower_states_def by blast
  {
    fix S_m assume assm: "S_m \<in> set S"
    have "snd S_m = 0 \<or> snd S_m = 1 \<or> snd S_m = 2" using color[rule_format, OF assm] by blast
    hence "fst (?recolor (snd S_m)) \<in> {0, 1, 2} \<and> snd (?recolor (snd S_m)) \<in> {0, 1, 2}" by (elim disjE) auto
  }
  hence recolor: "\<forall> S_m \<in> set S . fst (?recolor (snd S_m)) \<in> {0, 1, 2} \<and> snd (?recolor (snd S_m)) \<in> {0, 1, 2}" by blast
  have pure: "map fst S \<in> upper_states \<A>" using src(1) unfolding lower_states_def by blast
  show ?thesis using src lower_step_target_in_lower_states[OF assms(1) pure src(2) target(1,2) recolor] by blast
qed

lemma lower_transitions_from_upper_target_in_lower_states:
  assumes "automaton_well_defined \<A>" "(S, a, S') \<in> lower_transitions_from_upper \<A>"
  shows "S \<in> states (upper_part \<A>) \<and> S \<noteq> [] \<and> a \<in> alphabet \<A> \<and> S' \<in> lower_states \<A>"
proof -
  have src: "S \<in> states (upper_part \<A>)" "S \<noteq> []" "a \<in> alphabet \<A>" using assms(2) unfolding lower_transitions_from_upper_def by fast+
  have target: "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a (\<lambda>c . (0, 2)) S))" "S' \<noteq> []" using assms(2) unfolding lower_transitions_from_upper_def by fast+
  obtain U where "U \<in> upper_states \<A>" "S = map (cross_renaming_iso 3) U" using src(1) unfolding upper_part_def type_encode_automaton_def upper_part_pure_def by auto
  hence pure: "map fst S \<in> upper_states \<A>" using map_fst_cross_renaming_iso[of 3 U] by simp
  have recolor: "\<forall> S_m \<in> set S . fst ((\<lambda>c . (0, 2)) (snd S_m)) \<in> {0, 1, 2} \<and> snd ((\<lambda>c . (0, 2)) (snd S_m)) \<in> {0, 1, 2}" by simp
  show ?thesis using src lower_step_target_in_lower_states[OF assms(1) pure src(3) target(1,2) recolor] by blast
qed

text \<open>Construction of the complement automaton\<close>
definition complement_omega_automaton :: "('s, 'a) automaton \<Rightarrow> (('s states \<times> nat) list, 'a) automaton" where
  "complement_omega_automaton \<A> = Automaton
     (states (upper_part \<A>) \<union> lower_states \<A>)
     (alphabet \<A>)
     (transitions (upper_part \<A>) \<union> lower_transitions \<A> \<union> lower_transitions_from_upper \<A>)
     (initial_state (upper_part \<A>))
     ({S \<in> lower_states \<A> . \<forall> S_m \<in> set S . snd S_m \<noteq> 2} \<union> accepting_states (upper_part \<A>))"

lemma complement_omega_automaton_alphabet: "alphabet (complement_omega_automaton \<A>) = alphabet \<A>" unfolding complement_omega_automaton_def by simp

theorem complement_omega_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (complement_omega_automaton \<A>)"
proof -
  let ?\<A> = "complement_omega_automaton \<A>"
  have fin: "finite (Pow (states \<A>) \<times> {0, 1, 2})" using assms unfolding automaton_well_defined_def by fast
  {
    fix S assume "S \<in> lower_states \<A>"
    hence props: "map fst S \<in> upper_states \<A>" "\<forall> S_m \<in> set S . snd S_m \<in> {0, 1, 2}" unfolding lower_states_def by blast+
    have len: "length S \<le> card (states \<A>)" using props(1) unfolding upper_states_def by simp
    have "\<forall> S_m \<in> set S . fst S_m \<subseteq> states \<A>" using props(1) unfolding upper_states_def by auto
    hence "set S \<subseteq> Pow (states \<A>) \<times> {0, 1, 2}" using props(2) by fastforce
    hence "S \<in> {S . set S \<subseteq> Pow (states \<A>) \<times> {0, 1, 2} \<and> length S \<le> card (states \<A>)}" using len by blast
  }
  hence sub: "lower_states \<A> \<subseteq> {S . set S \<subseteq> Pow (states \<A>) \<times> {0, 1, 2} \<and> length S \<le> card (states \<A>)}" by blast
  have fin_states: "finite (states ?\<A>)"  using upper_part_well_defined[OF assms, unfolded automaton_well_defined_def, THEN conjunct1] finite_subset[OF sub finite_lists_length_le[OF fin, of "card (states \<A>)"]] unfolding complement_omega_automaton_def by force
  have fin_alpha: "finite (alphabet ?\<A>)" using assms[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct1] unfolding complement_omega_automaton_alphabet .
  have props: "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using upper_part_well_defined[OF assms, unfolded automaton_well_defined_def] unfolding complement_omega_automaton_def by auto
  have "\<forall> (s1, a, s2) \<in> transitions (upper_part \<A>) . s1 \<in> states (upper_part \<A>) \<and> a \<in> alphabet \<A> \<and> s2 \<in> states (upper_part \<A>)" using transition_components_well_defined[OF upper_part_well_defined[OF assms], unfolded upper_part_alphabet] by blast
  moreover have "\<forall> (s1, a, s2) \<in> lower_transitions \<A> . s1 \<in> lower_states \<A> \<and> a \<in> alphabet \<A> \<and> s2 \<in> lower_states \<A>" using lower_transitions_target_in_lower_states[OF assms] by blast
  moreover have "\<forall> (s1, a, s2) \<in> lower_transitions_from_upper \<A> . s1 \<in> states (upper_part \<A>) \<and> a \<in> alphabet \<A> \<and> s2 \<in> lower_states \<A>" using lower_transitions_from_upper_target_in_lower_states[OF assms] by blast
  ultimately have "\<forall> (s1, a, s2) \<in> transitions ?\<A> . s1 \<in> states ?\<A> \<and> a \<in> alphabet ?\<A> \<and> s2 \<in> states ?\<A>" unfolding complement_omega_automaton_def by fastforce
  thus ?thesis using fin_states fin_alpha props unfolding automaton_well_defined_def by blast
qed

proposition upper_and_lower_states_disjoint: "states (upper_part \<A>) \<inter> lower_states \<A> = {}"
proof (rule ccontr)
  assume "states (upper_part \<A>) \<inter> lower_states \<A> \<noteq> {}"
  then obtain S where S: "S \<in> states (upper_part \<A>)" "S \<in> lower_states \<A>" by blast
  obtain S_m where S_m: "S_m \<in> set S" "snd S_m \<in> {0, 1, 2}" using S(2) unfolding lower_states_def by (cases S) auto
  obtain U where U: "S = map (cross_renaming_iso 3) U" using S(1) unfolding upper_part_def type_encode_automaton_def by auto
  have "snd S_m = 3" using S_m(1) unfolding U cross_renaming_iso_def by force
  thus False using S_m(2) by auto
qed

lemma upper_transition_projects_to_upper_pure:
  assumes "(S, a, S') \<in> transitions (upper_part \<A>)"
  shows "(map fst S, a, map fst S') \<in> transitions (upper_part_pure \<A>)"
proof -
  obtain p q where "(p, a, q) \<in> transitions (upper_part_pure \<A>)" "S = map (cross_renaming_iso 3) p" "S' = map (cross_renaming_iso 3) q" using assms unfolding upper_part_def type_encode_automaton_def by auto
  thus ?thesis using map_fst_cross_renaming_iso[of 3 p] map_fst_cross_renaming_iso[of 3 q] by argo
qed

lemma comp_transition_projects_to_upper:
  assumes "(S, a, S') \<in> transitions (complement_omega_automaton \<A>)"
  shows "(map fst S, a, map fst S') \<in> transitions (upper_part_pure \<A>)"
proof -
  have lower_step_projects_to_upper_transition: "\<forall> recolor . map fst S \<in> upper_states \<A> \<longrightarrow> a \<in> alphabet \<A> \<longrightarrow> S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a recolor S)) \<longrightarrow> (map fst S, a, map fst S') \<in> transitions (upper_part_pure \<A>)"  using lower_step_filtered_projection[of \<A> _ _ S] unfolding upper_part_pure_def upper_transitions_def by simp
  consider "(S, a, S') \<in> transitions (upper_part \<A>)" | "(S, a, S') \<in> lower_transitions \<A>" | "(S, a, S') \<in> lower_transitions_from_upper \<A>" using assms unfolding complement_omega_automaton_def by fastforce
  thus ?thesis
  proof cases
    case 1 show ?thesis using upper_transition_projects_to_upper_pure[OF 1] .
  next
    case 2
    hence props: "S \<in> lower_states \<A>" "a \<in> alphabet \<A>" "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a (if \<forall> S_m \<in> set S . snd S_m \<noteq> 2 then (\<lambda>c . (min (2 * c) 2, 2)) else (\<lambda>c . (c, max c 1))) S))" unfolding lower_transitions_def by fast+
    have in_upper: "map fst S \<in> upper_states \<A>" using props(1) unfolding lower_states_def by blast
    show ?thesis using lower_step_projects_to_upper_transition[rule_format, OF in_upper props(2,3)] .
  next
    case 3
    hence props: "S \<in> states (upper_part \<A>)" "a \<in> alphabet \<A>" "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a (\<lambda>c . (0, 2)) S))" unfolding lower_transitions_from_upper_def by fast+
    obtain U where "U \<in> upper_states \<A>" "S = map (cross_renaming_iso 3) U" using props(1) unfolding upper_part_def type_encode_automaton_def upper_part_pure_def by auto
    hence in_upper: "map fst S \<in> upper_states \<A>" using map_fst_cross_renaming_iso[of 3 U] by simp
    show ?thesis using lower_step_projects_to_upper_transition[rule_format, OF in_upper props(2,3)] .
  qed
qed

lemma comp_transition_child_parent_exists:
  assumes "(S, a, S') \<in> transitions (complement_omega_automaton \<A>)" "k < length S'"
  shows "\<exists> j < length S . upper_child_up S a \<A> S' j k"
proof -
  have trans: "(map fst S, a, map fst S') \<in> upper_transitions \<A>" using comp_transition_projects_to_upper[OF assms(1)] unfolding upper_part_pure_def by simp
  have "\<exists> j < length (map fst S) . upper_child (map fst S) a \<A> (map fst S') j k" using upper_child_parent_exists[OF trans, of k] assms(2) by simp
  thus ?thesis unfolding upper_child_up_def by simp
qed

proposition comp_run_projects_to_upper_pure:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word"
  shows "omega_run_well_defined (dec_upper_run omega_run) (upper_part_pure \<A>) omega_word"
proof -
  have Run0: "omega_run 0 = initial_state (upper_part \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def complement_omega_automaton_def by force
  have "map fst (initial_state (upper_part \<A>)) = initial_state (upper_part_pure \<A>)" using map_fst_cross_renaming_iso[of 3 "initial_state (upper_part_pure \<A>)"] unfolding upper_part_def type_encode_automaton_def by force
  hence init: "dec_upper_run omega_run 0 = initial_state (upper_part_pure \<A>)" using Run0 unfolding dec_upper_run_def comp_def by auto
  have trans: "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
  have "\<forall> n . (dec_upper_run omega_run n, omega_word n, dec_upper_run omega_run (Suc n)) \<in> transitions (upper_part_pure \<A>)" using comp_transition_projects_to_upper[OF trans[rule_format]] unfolding dec_upper_run_def comp_def by blast
  thus ?thesis using init upper_part_pure_well_defined[OF assms(1), unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct1] unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
qed

lemma comp_run_acceptance_criterion_via_projection:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word"
  shows "omega_word \<in> omega_language_auto \<A> \<longleftrightarrow> infinite {i . upper_slice_continued_F_up omega_run \<A> omega_word i}"
proof -
  have "\<forall> omega_Run . omega_run_well_defined omega_Run (upper_part_pure \<A>) omega_word \<longrightarrow> omega_Run = dec_upper_run omega_run" using exists_unique_omega_run_for_deterministic_complete_automaton[OF upper_part_pure_well_defined[OF assms(1)] deterministic_complete_property_upper_part_pure[OF assms(1)] well_def_implies_omega_word_well_defined[OF upper_part_pure_well_defined[OF assms(1)] comp_run_projects_to_upper_pure[OF assms(1,2), unfolded omega_run_well_defined_def]]] comp_run_projects_to_upper_pure[OF assms(1,2)] by blast 
  hence "omega_word \<in> omega_language_auto \<A> \<longleftrightarrow> infinite {i . upper_slice_continued_F (dec_upper_run omega_run) \<A> omega_word i}" using cor_3_4_15_pure[OF assms(1), of omega_word] comp_run_projects_to_upper_pure[OF assms] by blast
  thus ?thesis unfolding upper_slice_continued_F_up_iff by simp
qed

lemma comp_transition_from_lower:
  assumes "automaton_well_defined \<A>" "(S, a, S') \<in> transitions (complement_omega_automaton \<A>)" "S \<in> lower_states \<A>"
  shows "(S, a, S') \<in> lower_transitions \<A>"
proof -
  have not_upper: "S \<notin> states (upper_part \<A>)" using assms(3) upper_and_lower_states_disjoint[of \<A>] by blast
  hence "(S, a, S') \<notin> transitions (upper_part \<A>)" using transition_components_well_defined[OF upper_part_well_defined[OF assms(1)], of S a S'] by blast
  moreover have "(S, a, S') \<notin> lower_transitions_from_upper \<A>" using not_upper unfolding lower_transitions_from_upper_def by blast
  ultimately show ?thesis using assms(2) unfolding complement_omega_automaton_def by simp
qed

lemma comp_run_stays_in_lower_after_entry:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "omega_run i \<in> lower_states \<A>" "i \<le> j"
  shows "omega_run j \<in> lower_states \<A>"
proof -
  have "\<forall> n . omega_run n \<in> lower_states \<A> \<longrightarrow> (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
  hence step: "\<forall> n . omega_run n \<in> lower_states \<A> \<longrightarrow> omega_run (Suc n) \<in> lower_states \<A>" using lower_transitions_target_in_lower_states[OF assms(1) comp_transition_from_lower[OF assms(1)], THEN conjunct2, THEN conjunct2, of "omega_run _" "omega_word _" "omega_run (Suc _)"] by blast
  have tail: "omega_run (i + k) \<in> lower_states \<A>" for k using assms(3) step by (induction k) auto
  show ?thesis using tail[rule_format, of "j - i"] assms(4) by simp
qed

text \<open>Soundness of the complement automaton\<close>
lemma lower_step_child_color_split:
  assumes "X \<in> set (fst (lower_step \<A> a recolor S))" "j < length S" "fst X \<subseteq> {s2 . \<exists> s1 \<in> fst (S ! j) . (s1, a, s2) \<in> transitions \<A>}" "fst X \<inter> snd (upper_step \<A> a (drop (Suc j) (map fst S))) = {}" "fst X \<noteq> {}"
  shows "(fst X \<inter> accepting_states \<A> = {} \<and> snd X = fst (recolor (snd (S ! j)))) \<or> (fst X \<subseteq> accepting_states \<A> \<and> snd X = snd (recolor (snd (S ! j))))"
using assms proof (induction S arbitrary: X j)
  case Nil show ?case using Nil.prems(1) by auto
next
  case (Cons S_m S)
  obtain components seen where rec: "lower_step \<A> a recolor S = (components, seen)" by (cases "lower_step \<A> a recolor S") auto
  obtain cN cF where colors: "recolor (snd S_m) = (cN, cF)" by (cases "recolor (snd S_m)") auto
  have proj: "map fst components = fst (upper_step \<A> a (map fst S))" "seen = snd (upper_step \<A> a (map fst S))" using lower_step_projection[of \<A> a recolor S] unfolding rec by auto
  have "\<forall> Y \<in> set components . fst Y \<subseteq> \<Union> (set (fst (upper_step \<A> a (map fst S))))" using list.set_map[of fst components, unfolded proj(1)] by blast
  hence tail_seen: "\<forall> Y \<in> set components . fst Y \<subseteq> seen" using upper_step_invariants[of \<A> a "map fst S", folded proj(2)] by fast
  have cases: "X = (({s2 . \<exists> s1 \<in> fst S_m . (s1, a, s2) \<in> transitions \<A>} - seen) - accepting_states \<A>, cN) \<or> X = (({s2 . \<exists> s1 \<in> fst S_m . (s1, a, s2) \<in> transitions \<A>} - seen) \<inter> accepting_states \<A>, cF) \<or> X \<in> set components" using Cons.prems(1) unfolding lower_step.simps(2) rec colors Let_def by auto
  show ?case
  proof (cases j)
    case 0
    have "X \<notin> set components" using tail_seen[rule_format, of X] Cons.prems(4)[unfolded 0, simplified, folded proj(2)] Cons.prems(5) by blast
    hence "X = (({s2 . \<exists> s1 \<in> fst S_m . (s1, a, s2) \<in> transitions \<A>} - seen) - accepting_states \<A>, cN) \<or> X = (({s2 . \<exists> s1 \<in> fst S_m . (s1, a, s2) \<in> transitions \<A>} - seen) \<inter> accepting_states \<A>, cF)" using cases by argo
    thus ?thesis using colors unfolding 0 by auto
  next
    case (Suc k)
    hence idx: "k < length S" using Cons.prems(2) by simp
    hence "fst (S ! k) \<in> set (map fst S)" by auto
    hence "{s2 . \<exists> s1 \<in> fst (S ! k) . (s1, a, s2) \<in> transitions \<A>} \<subseteq> seen" using snd_upper_step_eq_successors[of \<A> a "map fst S", folded proj(2)] by blast
    hence "fst X \<subseteq> seen" using Cons.prems(3) unfolding Suc by auto
    hence "X \<in> set components" using cases Cons.prems(5) by force
    hence member: "X \<in> set (fst (lower_step \<A> a recolor S))" unfolding rec by auto
    have source: "fst X \<subseteq> {s2 . \<exists> s1 \<in> fst (S ! k) . (s1, a, s2) \<in> transitions \<A>}" using Cons.prems(3) unfolding Suc by simp
    have disj: "fst X \<inter> snd (upper_step \<A> a (drop (Suc k) (map fst S))) = {}" using Cons.prems(4) unfolding Suc by auto
    show ?thesis using Cons.IH[OF member idx source disj Cons.prems(5)] unfolding Suc by simp
  qed
qed

lemma lower_filtered_child_color_split:
  assumes "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a recolor S))" "upper_child_up S a \<A> S' j k"
  shows "(fst (S' ! k) \<inter> accepting_states \<A> = {} \<and> snd (S' ! k) = fst (recolor (snd (S ! j)))) \<or> (fst (S' ! k) \<subseteq> accepting_states \<A> \<and> snd (S' ! k) = snd (recolor (snd (S ! j))))"
proof -
  have child: "j < length S" "k < length S'" "fst (S' ! k) \<subseteq> {s2 . \<exists> s1 \<in> fst (S ! j) . (s1, a, s2) \<in> transitions \<A>}" "fst (S' ! k) \<inter> snd (upper_step \<A> a (drop (Suc j) (map fst S))) = {}" using assms(2) unfolding upper_child_up_def upper_child_def by simp+
  have props: "S' ! k \<in> set (fst (lower_step \<A> a recolor S))" "fst (S' ! k) \<noteq> {}" using nth_mem[OF child(2)] unfolding assms(1) by simp+
  show ?thesis using lower_step_child_color_split[OF props(1) child(1,3,4) props(2)] .
qed

lemma lower_transition_child_colors:
  assumes "(S, a, S') \<in> lower_transitions \<A>" "upper_child_up S a \<A> S' j k"
  shows "if \<forall> S_m \<in> set S . snd S_m \<noteq> 2 then snd (S' ! k) \<in> {min (2 * snd (S ! j)) 2, 2} else snd (S' ! k) \<in> {snd (S ! j), max (snd (S ! j)) 1}"
proof -
  let ?recolor = "if \<forall> S_m \<in> set S . snd S_m \<noteq> 2 then (\<lambda>c . (min (2 * c) 2, 2)) else (\<lambda>c . (c, max c 1))"
  have target: "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a ?recolor S))" using assms(1) unfolding lower_transitions_def by force
  show ?thesis using lower_filtered_child_color_split[OF target assms(2)] by (cases "\<forall> S_m \<in> set S . snd S_m \<noteq> 2") auto
qed

lemma lower_run_positive_persists:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "omega_run l \<in> lower_states \<A>" "snd (omega_run l ! js l) \<in> {1, 2}" "\<forall> n \<ge> l . upper_child_up (omega_run n) (omega_word n) \<A> (omega_run (Suc n)) (js n) (js (Suc n))"
  shows "\<forall> n \<ge> l . snd (omega_run n ! js n) \<in> {1, 2}"
proof -
  {
    fix k
    have "snd (omega_run (l + k) ! js (l + k)) \<in> {1, 2}"
    proof (induction k)
      case 0 show ?case using assms(4) by simp
    next
      case (Suc k)
      have trans: "(omega_run (l + k), omega_word (l + k), omega_run (Suc (l + k))) \<in> transitions (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
      show ?case using lower_transition_child_colors[OF comp_transition_from_lower[OF assms(1) trans comp_run_stays_in_lower_after_entry[OF assms(1-3), of "l + k", simplified]] assms(5)[rule_format, of "l + k", simplified]] Suc.IH by (cases "\<forall> S_m \<in> set (omega_run (l + k)) . snd S_m \<noteq> 2") auto
    qed
  }
  hence persist: "\<forall> k . snd (omega_run (l + k) ! js (l + k)) \<in> {1, 2}" by blast
  have "l \<le> n \<longrightarrow> snd (omega_run n ! js n) \<in> {1, 2}" for n using persist[rule_format, of "n - l"] by force
  thus ?thesis by blast
qed

lemma lower_run_positive_after_accepting:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "omega_run l \<in> lower_states \<A>" "snd (omega_run l ! js l) \<in> {1, 2}" "\<forall> n \<ge> l . upper_child_up (omega_run n) (omega_word n) \<A> (omega_run (Suc n)) (js n) (js (Suc n))" "l \<le> i" "omega_run i \<in> accepting_states (complement_omega_automaton \<A>)"
  shows "\<forall> n > i . snd (omega_run n ! js n) = 2"
proof -
  have "omega_run i \<notin> accepting_states (upper_part \<A>)" using comp_run_stays_in_lower_after_entry[OF assms(1-3,6)] upper_and_lower_states_disjoint[of \<A>] upper_part_well_defined[OF assms(1)] unfolding automaton_well_defined_def by blast
  hence no_two: "\<forall> S_m \<in> set (omega_run i) . snd S_m \<noteq> 2" using assms(7) unfolding complement_omega_automaton_def by auto
  have idx: "js i < length (omega_run i)" using assms(5)[rule_format, OF assms(6)] unfolding upper_child_up_def upper_child_def by auto
  have one: "snd (omega_run i ! js i) = 1" using lower_run_positive_persists[OF assms(1-5), rule_format, OF assms(6)] no_two[rule_format, OF nth_mem[OF idx]] by auto
  have "\<forall> n \<ge> l . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
  hence steps: "\<forall> n \<ge> l . (omega_run n, omega_word n, omega_run (Suc n)) \<in> lower_transitions \<A>" using comp_transition_from_lower[OF assms(1) _ comp_run_stays_in_lower_after_entry[OF assms(1-3)]] by blast
  {
    fix k
    have "snd (omega_run (Suc i + k) ! js (Suc i + k)) = 2"
    proof (induction k)
      case 0 show ?case using lower_transition_child_colors[OF steps[rule_format, OF assms(6)] assms(5)[rule_format, OF assms(6)]] one no_two by auto
    next
      case (Suc k)
      have less: "l \<le> Suc i + k" using assms(6) by auto
      have equi: "min (2 * 2) 2 = (2 :: nat)" "max 2 1 = (2 :: nat)" by simp+
      show ?case using lower_transition_child_colors[OF steps[rule_format, OF less] assms(5)[rule_format, OF less]] unfolding Suc.IH equi by simp
    qed
  }
  hence persist: "\<forall> k . snd (omega_run (Suc i + k) ! js (Suc i + k)) = 2" by blast
  have "i < n \<longrightarrow> snd (omega_run n ! js n) = 2" for n using persist[rule_format, of "n - Suc i"] by auto
  thus ?thesis by blast
qed

lemma lower_target_accepting_component_positive:
  assumes "(S, a, S') \<in> lower_transitions \<A> \<union> lower_transitions_from_upper \<A>" "j < length S'" "fst (S' ! j) \<subseteq> accepting_states \<A>"
  shows "snd (S' ! j) \<in> {1, 2}"
proof -
  have trans: "(S, a, S') \<in> transitions (complement_omega_automaton \<A>)" using assms(1) unfolding complement_omega_automaton_def by simp
  obtain k where k: "k < length S" "upper_child_up S a \<A> S' k j" using comp_transition_child_parent_exists[OF trans assms(2)] by blast
  obtain recolor where recolor: "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a recolor S))" using assms(1) unfolding lower_transitions_def lower_transitions_from_upper_def by blast
  have nonempty: "fst (S' ! j) \<noteq> {}" using nth_mem[OF assms(2)] unfolding recolor by simp
  show ?thesis
  proof (cases "(S, a, S') \<in> lower_transitions \<A>")
    case True
    let ?recolor = "if \<forall> S_m \<in> set S . snd S_m \<noteq> 2 then (\<lambda>c . (min (2 * c) 2, 2)) else (\<lambda>c . (c, max c 1))"
    have target: "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a ?recolor S))" using True unfolding lower_transitions_def by blast
    have color: "snd (S ! k) \<in> {0, 1, 2}" using True nth_mem[OF k(1)] unfolding lower_transitions_def lower_states_def by blast
    hence positive: "snd (?recolor (snd (S ! k))) \<in> {1, 2}" by (cases "\<forall> S_m \<in> set S . snd S_m \<noteq> 2") auto
    have "fst (S' ! j) \<inter> accepting_states \<A> \<noteq> {}" using assms(3) nonempty by blast
    hence "snd (S' ! j) = snd (?recolor (snd (S ! k)))" using lower_filtered_child_color_split[OF target k(2)] by argo
    thus ?thesis using positive by argo
  next
    case False
    hence "(S, a, S') \<in> lower_transitions_from_upper \<A>" using assms(1) by blast
    hence target: "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a (\<lambda>c . (0, 2)) S))" unfolding lower_transitions_from_upper_def by blast
    show ?thesis using lower_filtered_child_color_split[OF target k(2)] assms(3) nonempty by auto
  qed
qed

lemma lower_run_accepting_not_original:
  assumes "automaton_well_defined \<A>" "omega_run_accepting omega_run (complement_omega_automaton \<A>) omega_word" "omega_run l \<in> lower_states \<A>"
  shows "omega_word \<notin> omega_language_auto \<A>"
proof -
  have well_def: "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" using assms(2) unfolding omega_run_accepting_def by blast
  {
    fix i assume assm: "l < i" "upper_slice_continued_F_up omega_run \<A> omega_word i"
    obtain j js where js: "j < length (omega_run i)" "fst (omega_run i ! j) \<subseteq> accepting_states \<A>" "js i = j" "\<forall> n \<ge> i . upper_child_up (omega_run n) (omega_word n) \<A> (omega_run (Suc n)) (js n) (js (Suc n))" using assm(2) unfolding upper_slice_continued_F_up_def by blast
    obtain m where m: "i = Suc m" "l \<le> m" using assm(1) by (cases i) auto
    have trans: "(omega_run m, omega_word m, omega_run (Suc m)) \<in> transitions (complement_omega_automaton \<A>)" using well_def unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
    have positive: "snd (omega_run i ! js i) \<in> {1, 2}" using lower_target_accepting_component_positive[OF UnI1[OF comp_transition_from_lower[OF assms(1) trans comp_run_stays_in_lower_after_entry[OF assms(1) well_def assms(3) m(2)], folded m(1)]] js(1,2)] unfolding js(3) .
    have lower: "omega_run i \<in> lower_states \<A>" using comp_run_stays_in_lower_after_entry[OF assms(1) well_def assms(3), of i] assm(1) by simp
    obtain p q where vars: "i < p" "omega_run p \<in> accepting_states (complement_omega_automaton \<A>)" "p < q" "omega_run q \<in> accepting_states (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_accepting_def by blast
    have leq: "i \<le> p" "i \<le> q" using vars(1,3) by simp+
    have "omega_run q \<notin> accepting_states (upper_part \<A>)" using comp_run_stays_in_lower_after_entry[OF assms(1) well_def lower leq(2)] upper_and_lower_states_disjoint[of \<A>] upper_part_well_defined[OF assms(1)] unfolding automaton_well_defined_def by blast
    hence no_two: "\<forall> S_m \<in> set (omega_run q) . snd S_m \<noteq> 2" using vars(4) unfolding complement_omega_automaton_def by simp
    have idx: "js q < length (omega_run q)" using js(4)[rule_format, OF leq(2)] unfolding upper_child_up_def upper_child_def by auto
    have False using no_two[rule_format, OF nth_mem[OF idx]] lower_run_positive_after_accepting[OF assms(1) well_def lower positive js(4) leq(1) vars(2), rule_format, OF vars(3)] by fast
  }
  hence sub: "{i . upper_slice_continued_F_up omega_run \<A> omega_word i} \<subseteq> {..l}" using not_le[of _ l] by blast
  show ?thesis using finite_subset[OF sub, simplified] comp_run_acceptance_criterion_via_projection[OF assms(1) assms(2)[unfolded omega_run_accepting_def, THEN conjunct1]] by simp
qed

lemma comp_run_upper_sink_not_original:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "omega_run l = []"
  shows "omega_word \<notin> omega_language_auto \<A>"
proof -
  {
    fix k
    have "omega_run (l + k) = []"
    proof (induction k)
      case 0 show ?case using assms(3) by simp
    next
      case (Suc k)
      have trans: "(omega_run (l + k), omega_word (l + k), omega_run (Suc (l + k))) \<in> transitions (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
      have "map fst (omega_run (Suc (l + k))) = []" using comp_transition_projects_to_upper[OF trans, unfolded Suc] unfolding upper_part_pure_def upper_transitions_def by simp
      thus ?case by (cases "omega_run (Suc (l + k))") auto
    qed
  }
  hence sink: "\<forall> k . omega_run (l + k) = []" by blast
  have empty: "l \<le> i \<longrightarrow> omega_run i = []" for i using sink[rule_format, of "i - l"] by force
  hence "\<forall> i \<ge> l . \<not> upper_slice_continued_F_up omega_run \<A> omega_word i" unfolding upper_slice_continued_F_up_def by auto
  hence sub: "{i . upper_slice_continued_F_up omega_run \<A> omega_word i} \<subseteq> {..l}" using not_le[of _ l] by force
  show ?thesis using comp_run_acceptance_criterion_via_projection[OF assms(1,2)] finite_subset[OF sub, simplified] by blast
qed

lemma lemma_3_4_16:
  assumes "automaton_well_defined \<A>" "omega_word \<in> omega_language_auto \<A>"
  shows "omega_word \<notin> omega_language_auto (complement_omega_automaton \<A>)"
proof
  assume "omega_word \<in> omega_language_auto (complement_omega_automaton \<A>)"
  then obtain omega_run where acc: "omega_run_accepting omega_run (complement_omega_automaton \<A>) omega_word" unfolding omega_language_auto_def by blast
  show False
  proof (cases "\<exists> l . omega_run l \<in> lower_states \<A>")
    case True
    then obtain l where lower: "omega_run l \<in> lower_states \<A>" by fast
    show ?thesis using lower_run_accepting_not_original[OF assms(1) acc lower] assms(2) by blast
  next
    case False
    obtain i where "omega_run i \<in> accepting_states (complement_omega_automaton \<A>)" using acc unfolding omega_run_accepting_def by auto
    hence "omega_run i \<in> accepting_states (upper_part \<A>)" using False unfolding complement_omega_automaton_def by simp
    hence sink: "omega_run i = []" using upper_part_iso_data[of \<A>] unfolding upper_part_pure_def by auto
    show ?thesis using comp_run_upper_sink_not_original[OF assms(1) acc[unfolded omega_run_accepting_def, THEN conjunct1] sink] assms(2) by blast
  qed
qed

text \<open>Completeness of the complement automaton\<close>
lemma lower_run_nonaccepting_two_segment:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "\<forall> n \<ge> l . omega_run n \<in> lower_states \<A>" "\<forall> n \<ge> l . omega_run n \<notin> accepting_states (complement_omega_automaton \<A>)" "l \<le> m" "k < length (omega_run m)" "snd (omega_run m ! k) = 2"
  shows "\<exists> ks . length ks = Suc (m - l) \<and> (\<forall> i < length ks . ks ! i < length (omega_run (l + i)) \<and> snd (omega_run (l + i) ! (ks ! i)) = 2) \<and> (\<forall> i < m - l . upper_child_up (omega_run (l + i)) (omega_word (l + i)) \<A> (omega_run (Suc (l + i))) (ks ! i) (ks ! Suc i)) \<and> ks ! (m - l) = k"
using assms(5-7) proof (induction "m - l" arbitrary: m k)
  case 0
  have "m = l" using 0(1,2) by simp
  hence "length [k] = Suc (m - l) \<and> (\<forall> i < length [k] . [k] ! i < length (omega_run (l + i)) \<and> snd (omega_run (l + i) ! ([k] ! i)) = 2) \<and> (\<forall> i < m - l. upper_child_up (omega_run (l + i)) (omega_word (l + i)) \<A> (omega_run (Suc (l + i))) ([k] ! i) ([k] ! Suc i)) \<and> [k] ! (m - l) = k" using 0(3,4) by auto
  thus ?case by blast
next
  case (Suc d)
  then obtain m' where m': "m = Suc m'" "l \<le> m'" by (cases m) auto
  hence diff: "d = m' - l" using Suc.hyps(2) by linarith
  have trans: "(omega_run m', omega_word m', omega_run (Suc m')) \<in> transitions (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
  have two: "\<exists> S_m \<in> set (omega_run m') . snd S_m = 2" using assms(3,4) m'(2) unfolding complement_omega_automaton_def by auto
  obtain j where j: "j < length (omega_run m')" "upper_child_up (omega_run m') (omega_word m') \<A> (omega_run (Suc m')) j k" using comp_transition_child_parent_exists[OF trans Suc.prems(2)[unfolded m'(1)]] by blast
  have "snd (omega_run (Suc m') ! k) \<in> {snd (omega_run m' ! j), if snd (omega_run m' ! j) \<le> 1 then 1 else snd (omega_run m' ! j)}" using two lower_transition_child_colors[OF comp_transition_from_lower[OF assms(1) trans assms(3)[rule_format, OF m'(2)]] j(2)] unfolding max_def by meson
  hence color: "snd (omega_run m' ! j) = 2" using Suc.prems(3)[unfolded m'(1)] by (cases "snd (omega_run m' ! j) \<le> 1") auto
  obtain ks where ks: "length ks = Suc (m' - l)" "\<forall> i < length ks . ks ! i < length (omega_run (l + i)) \<and> snd (omega_run (l + i) ! (ks ! i)) = 2" "\<forall> i < m' - l . upper_child_up (omega_run (l + i)) (omega_word (l + i)) \<A> (omega_run (Suc (l + i))) (ks ! i) (ks ! Suc i)" "ks ! (m' - l) = j" using Suc.hyps(1)[OF diff m'(2) j(1) color] by blast
  have len: "length (ks @ [k]) = Suc (m - l)" "l + length ks = m" using ks(1) m' by auto
  {
    fix i assume i: "i < length (ks @ [k])"
    have "(ks @ [k]) ! i < length (omega_run (l + i)) \<and> snd (omega_run (l + i) ! ((ks @ [k]) ! i)) = 2"
    proof (cases "i < length ks")
      case True thus ?thesis using ks(2)[rule_format, OF True] unfolding nth_append by auto
    next
      case False
      hence equi: "i = length ks" using i by simp
      show ?thesis using Suc.prems(2,3) unfolding equi len(2) by simp
    qed
  }
  hence colors: "\<forall> i < length (ks @ [k]) . (ks @ [k]) ! i < length (omega_run (l + i)) \<and> snd (omega_run (l + i) ! ((ks @ [k]) ! i)) = 2" by blast
  {
    fix i assume i: "i < m - l"
    have "upper_child_up (omega_run (l + i)) (omega_word (l + i)) \<A> (omega_run (Suc (l + i))) ((ks @ [k]) ! i) ((ks @ [k]) ! Suc i)"
    proof (cases "i < m' - l")
      case True thus ?thesis using ks(3)[rule_format, OF True] unfolding nth_append ks(1) by auto
    next
      case False
      hence last: "i = m' - l" using i[unfolded m'(1)] by auto
      hence equi: "l + i = m'" using m'(2) by auto
      show ?thesis using j(2) last unfolding equi nth_append ks(1) ks(4)[folded last] by simp
    qed
  }
  hence children: "\<forall> i < m - l . upper_child_up (omega_run (l + i)) (omega_word (l + i)) \<A> (omega_run (Suc (l + i))) ((ks @ [k]) ! i) ((ks @ [k]) ! Suc i)" by blast
  have endpoint: "(ks @ [k]) ! (m - l) = k" using ks(1) m'(2) unfolding m'(1) nth_append by auto
  show ?case using len(1) colors children endpoint by blast
qed

lemma lower_run_nonaccepting_infinite_two_chain:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "\<forall> n \<ge> l . omega_run n \<in> lower_states \<A>" "\<forall> n \<ge> l . omega_run n \<notin> accepting_states (complement_omega_automaton \<A>)"
  shows "\<exists> js . \<forall> n \<ge> l . js n < length (omega_run n) \<and> snd (omega_run n ! js n) = 2 \<and> upper_child_up (omega_run n) (omega_word n) \<A> (omega_run (Suc n)) (js n) (js (Suc n))"
proof -
  let ?R = "\<lambda>n . {ks . length ks = Suc n \<and> (\<forall> i < length ks . ks ! i < length (omega_run (l + i)) \<and> snd (omega_run (l + i) ! (ks ! i)) = 2) \<and> (\<forall> i < n . upper_child_up (omega_run (l + i)) (omega_word (l + i)) \<A> (omega_run (Suc (l + i))) (ks ! i) (ks ! Suc i))}"
  have bound: "\<forall> i . length (omega_run (l + i)) \<le> card (states \<A>)" using assms(3) unfolding lower_states_def upper_states_def by force
  have "\<forall> m \<ge> l . (\<exists> S_m \<in> set (omega_run m) . snd S_m = 2)" using assms(3,4) unfolding complement_omega_automaton_def by simp
  hence two: "\<forall> m \<ge> l . (\<exists> k < length (omega_run m) . snd (omega_run m ! k) = 2)" using in_set_conv_nth[of _ "omega_run _"] by metis
  {
    fix n
    {
      fix ks assume "ks \<in> ?R n"
      hence props: "length ks = Suc n" "\<forall> i < length ks . ks ! i < length (omega_run (l + i))" by blast+
      have "\<forall> i < length ks . ks ! i < card (states \<A>)" using props(2) bound less_le_trans by blast
      hence "set ks \<subseteq> {..<card (states \<A>)}" unfolding subset_iff in_set_conv_nth by blast
      hence "ks \<in> {ks . set ks \<subseteq> {..<card (states \<A>)} \<and> length ks = Suc n}" using props(1) by blast
    }
    hence sub: "?R n \<subseteq> {ks . set ks \<subseteq> {..<card (states \<A>)} \<and> length ks = Suc n}" by blast
    {
      fix ks assume assm: "ks \<in> ?R (Suc n)"
      hence len: "length ks = Suc (Suc n)" by fast
      hence "take (Suc n) ks \<in> ?R n" using assm by force
      moreover have "take (Suc n) ks \<prec> ks" using proper_prefix_take[of "Suc n" ks] len by simp
      ultimately have "\<exists> ks' \<in> ?R n . ks' \<prec> ks" by blast
    }
    hence pred: "\<forall> ks . ks \<in> ?R (Suc n) \<longrightarrow> (\<exists> ks' \<in> ?R n . ks' \<prec> ks)" by blast
    obtain k where k: "k < length (omega_run (l + Suc n))" "snd (omega_run (l + Suc n) ! k) = 2" using two[rule_format, of "l + Suc n", simplified] by auto
    have "?R (Suc n) \<noteq> {}" using lower_run_nonaccepting_two_segment[OF assms(1-4), of "l + Suc n" k, OF _ k, simplified] by blast
    hence "finite (?R n)" "?R (Suc n) \<noteq> {}" "\<forall> ks . ks \<in> ?R (Suc n) \<longrightarrow> (\<exists> ks' \<in> ?R n . ks' \<prec> ks)" using pred finite_subset[OF sub finite_lists_length_eq[of "{..<card (states \<A>)}" "Suc n"], simplified] by blast+
  }
  hence props: "\<forall> n . finite (?R n)" "\<forall> n . ?R (Suc n) \<noteq> {}" "\<forall> n ks . ks \<in> ?R (Suc n) \<longrightarrow> (\<exists> ks' \<in> ?R n . ks' \<prec> ks)" by blast+
  have lengths: "\<forall> n ks ks' . ks \<in> ?R n \<and> ks' \<in> ?R n \<longrightarrow> length ks = length ks'" by auto
  obtain rseq where rseq: "\<forall> n . rseq n \<in> ?R n \<and> rseq n \<prec> rseq (Suc n)" using finite_prefix_tree_has_chain[OF props(1) lengths props(3,2)] by blast
  have chain: "\<forall> n . rseq n \<prec> rseq (Suc n)" using rseq by blast
  have len: "length (rseq (Suc n)) = Suc (Suc n)" for n using rseq[rule_format, of "Suc n", THEN conjunct1] by blast
  have at_n: "rho_from_chain rseq n = rseq (Suc n) ! n" "rho_from_chain rseq (Suc n) = rseq (Suc n) ! Suc n" for n using rho_from_chain_nth[OF chain, of n "Suc n", unfolded len, simplified] rho_from_chain_nth[OF chain, of "Suc n" "Suc n", unfolded len, simplified] by auto
  have tail: "rho_from_chain rseq n < length (omega_run (l + n)) \<and> snd (omega_run (l + n) ! rho_from_chain rseq n) = 2 \<and> upper_child_up (omega_run (l + n)) (omega_word (l + n)) \<A> (omega_run (Suc (l + n))) (rho_from_chain rseq n) (rho_from_chain rseq (Suc n))" for n using at_n[of n] rseq[rule_format, of "Suc n", THEN conjunct1] by simp
  let ?js = "\<lambda>n . rho_from_chain rseq (n - l)"
  have equi: "l \<le> n \<longrightarrow> Suc (n - l) = Suc n - l \<and> l + (n - l) = n" for n by auto
  have "l \<le> n \<longrightarrow> ?js n < length (omega_run n) \<and> snd (omega_run n ! ?js n) = 2 \<and> upper_child_up (omega_run n) (omega_word n) \<A> (omega_run (Suc n)) (?js n) (?js (Suc n))" for n using equi[of n] tail[rule_format, of "n - l"] by argo
  thus ?thesis by meson
qed

lemma lower_run_positive_chain_has_F_origin:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "\<forall> n \<ge> l . omega_run n \<in> lower_states \<A>" "\<exists> S a . (S, a, omega_run l) \<in> lower_transitions_from_upper \<A>" "l \<le> m" "snd (omega_run m ! js m) \<in> {1, 2}" "\<forall> n \<ge> m . upper_child_up (omega_run n) (omega_word n) \<A> (omega_run (Suc n)) (js n) (js (Suc n))"
  shows "\<exists> i \<ge> l . i \<le> m \<and> upper_slice_continued_F_up omega_run \<A> omega_word i"
using assms(5-7) proof (induction "m - l" arbitrary: m js)
  case 0
  have equi: "m = l" using 0(1,2) by simp
  obtain S a where jump: "(S, a, omega_run m) \<in> lower_transitions_from_upper \<A>" using assms(4) unfolding equi by blast
  have idx: "js m < length (omega_run m)" using 0(4)[rule_format, of m, simplified] unfolding upper_child_up_def upper_child_def by simp
  have trans: "(S, a, omega_run m) \<in> transitions (complement_omega_automaton \<A>)" using jump unfolding complement_omega_automaton_def by simp
  obtain j where child: "upper_child_up S a \<A> (omega_run m) j (js m)" using comp_transition_child_parent_exists[OF trans idx] by blast
  have target: "omega_run m = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> a (\<lambda>c . (0, 2)) S))" using jump unfolding lower_transitions_from_upper_def by blast
  have "fst (omega_run m ! js m) \<subseteq> accepting_states \<A>" using lower_filtered_child_color_split[OF target child] 0(3) by auto
  hence "upper_slice_continued_F_up omega_run \<A> omega_word m" using idx 0(4) unfolding upper_slice_continued_F_up_def by blast
  thus ?case unfolding equi by blast
next
  case (Suc d)
  then obtain m' where m': "m = Suc m'" "l \<le> m'" by (cases m) auto
  hence diff: "d = m' - l" using Suc.hyps(2) by linarith
  have trans: "(omega_run m', omega_word m', omega_run (Suc m')) \<in> transitions (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
  have idx: "js m < length (omega_run m)" using Suc.prems(3)[rule_format, of m, simplified] unfolding upper_child_up_def upper_child_def by simp
  obtain j where child: "j < length (omega_run m')" "upper_child_up (omega_run m') (omega_word m') \<A> (omega_run m) j (js m)" using comp_transition_child_parent_exists[OF trans, folded m'(1), OF idx] by blast
  show ?case
  proof (cases "fst (omega_run m ! js m) \<subseteq> accepting_states \<A>")
    case True
    have "upper_slice_continued_F_up omega_run \<A> omega_word m" using idx True Suc.prems(3) unfolding upper_slice_continued_F_up_def by blast
    thus ?thesis using Suc.prems(1) by blast
  next
    case False
    let ?recolor = "if \<forall> S_m \<in> set (omega_run m') . snd S_m \<noteq> 2 then (\<lambda>c . (min (2 * c) 2, 2)) else (\<lambda>c . (c, max c 1))"
    have target: "omega_run m = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> (omega_word m') ?recolor (omega_run m')))" using comp_transition_from_lower[OF assms(1) trans assms(3)[rule_format, OF m'(2)], folded m'(1)] unfolding lower_transitions_def by blast
    have color: "snd (omega_run m' ! j) \<in> {0, 1, 2}" using assms(3)[rule_format, OF m'(2)] nth_mem[OF child(1)] unfolding lower_states_def by blast
    have "snd (omega_run m ! js m) = fst (?recolor (snd (omega_run m' ! j)))" using lower_filtered_child_color_split[OF target child(2)] False by blast
    hence positive: "snd (omega_run m' ! j) \<in> {1, 2}" using Suc.prems(2) color by (cases "\<forall> S_m \<in> set (omega_run m') . snd S_m \<noteq> 2") auto
    let ?js = "js (m' := j)"
    have chain: "\<forall> n \<ge> m' . upper_child_up (omega_run n) (omega_word n) \<A> (omega_run (Suc n)) (?js n) (?js (Suc n))" using child(2) Suc.prems(3) unfolding m'(1) by auto
    have "\<exists> i \<ge> l . i \<le> m' \<and> upper_slice_continued_F_up omega_run \<A> omega_word i" using Suc.hyps(1)[OF diff m'(2) _ chain] positive by simp
    thus ?thesis unfolding m' by force
  qed
qed

lemma lower_run_no_continued_F_accepting:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "omega_run l \<in> lower_states \<A>" "\<exists> S a . (S, a, omega_run l) \<in> lower_transitions_from_upper \<A>" "\<forall> i \<ge> l . \<not> upper_slice_continued_F_up omega_run \<A> omega_word i"
  shows "omega_run_accepting omega_run (complement_omega_automaton \<A>) omega_word"
proof (rule ccontr)
  assume "\<not> omega_run_accepting omega_run (complement_omega_automaton \<A>) omega_word"
  then obtain n where "\<forall> N > n . omega_run N \<notin> accepting_states (complement_omega_automaton \<A>)" using assms(2) unfolding omega_run_accepting_def by blast
  hence no_acc: "\<forall> N \<ge> max l (Suc n) . omega_run N \<notin> accepting_states (complement_omega_automaton \<A>)" by simp
  have lower: "\<forall> N \<ge> l . omega_run N \<in> lower_states \<A>" using comp_run_stays_in_lower_after_entry[OF assms(1-3)] by blast
  hence lower_m: "\<forall> N \<ge> max l (Suc n) . omega_run N \<in> lower_states \<A>" by simp
  obtain js where js: "\<forall> N \<ge> max l (Suc n) . js N < length (omega_run N) \<and> snd (omega_run N ! js N) = 2 \<and> upper_child_up (omega_run N) (omega_word N) \<A> (omega_run (Suc N)) (js N) (js (Suc N))" using lower_run_nonaccepting_infinite_two_chain[OF assms(1,2) lower_m no_acc] by blast
  hence props: "snd (omega_run (max l (Suc n)) ! js (max l (Suc n))) \<in> {1, 2}" "\<forall> N \<ge> max l (Suc n) . upper_child_up (omega_run N) (omega_word N) \<A> (omega_run (Suc N)) (js N) (js (Suc N))" by blast+
  obtain i where "l \<le> i" "upper_slice_continued_F_up omega_run \<A> omega_word i" using lower_run_positive_chain_has_F_origin[OF assms(1,2) lower assms(4) _ props] by auto
  thus False using assms(5) by blast
qed

lemma upper_part_empty_state_accepting:
  assumes "omega_run_well_defined omega_Run (upper_part \<A>) omega_word" "omega_Run l = []"
  shows "omega_run_accepting omega_Run (upper_part \<A>) omega_word"
proof -
  {
    fix k
    have "omega_Run (l + k) = []"
    proof (induction k)
      case 0 show ?case using assms(2) by simp
    next
      case (Suc k)
      have trans: "(omega_Run (l + k), omega_word (l + k), omega_Run (Suc (l + k))) \<in> transitions (upper_part \<A>)" using assms(1) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
      have "omega_Run (Suc (l + k)) = []" using upper_transition_projects_to_upper_pure[OF trans[unfolded Suc.IH]] unfolding upper_part_pure_def upper_transitions_def by (cases "omega_Run (Suc (l + k))") auto
      thus ?case by simp
    qed
  }
  hence tail: "\<forall> k . omega_Run (l + k) = []" by blast
  have acc: "[] \<in> accepting_states (upper_part \<A>)" unfolding upper_part_def type_encode_automaton_def upper_part_pure_def by simp
  have "omega_Run (Suc (max l n)) = []" for n using tail[rule_format, of "Suc (max l n) - l"] by fastforce
  hence "\<exists> N > n . omega_Run N \<in> accepting_states (upper_part \<A>)" for n using acc exI[of _ "Suc (max l n)"] by simp
  thus ?thesis using assms(1) unfolding omega_run_accepting_def by auto
qed

lemma lower_prun_follows_upper:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_Run (upper_part \<A>) omega_word" "\<forall> n . omega_Run n \<noteq> []" "S \<in> lower_states \<A>" "map fst S = map fst (omega_Run l)"
  shows "(omega_prun_from S (complement_omega_automaton \<A>) (\<lambda>n . omega_word (l + n)) n, omega_word (l + n), omega_prun_from S (complement_omega_automaton \<A>) (\<lambda>n . omega_word (l + n)) (Suc n)) \<in> lower_transitions \<A>"
proof -
  let ?omega_run = "omega_prun_from S (complement_omega_automaton \<A>) (\<lambda>n . omega_word (l + n))"
  let ?P = "\<lambda>n . ?omega_run n \<in> lower_states \<A> \<and> map fst (?omega_run n) = map fst (omega_Run (l + n))"
  {
    fix m assume current: "?P m"
    let ?recolor = "if \<forall> S_m \<in> set (?omega_run m) . snd S_m \<noteq> 2 then (\<lambda>c . (min (2 * c) 2, 2)) else (\<lambda>c . (c, max c 1))"
    define S' where "S' = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> (omega_word (l + m)) ?recolor (?omega_run m)))"
    have trans: "(omega_Run (l + m), omega_word (l + m), omega_Run (Suc (l + m))) \<in> transitions (upper_part \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
    have up: "(map fst (?omega_run m), omega_word (l + m), map fst (omega_Run (Suc (l + m)))) \<in> transitions (upper_part_pure \<A>)" using upper_transition_projects_to_upper_pure[OF trans] current by simp
    hence "map fst (omega_Run (Suc (l + m))) = filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> (omega_word (l + m)) (map fst (?omega_run m))))" unfolding upper_part_pure_def upper_transitions_def by simp
    hence proj: "map fst S' = map fst (omega_Run (Suc (l + m)))" using lower_step_filtered_projection[of \<A> "omega_word (l + m)" ?recolor "?omega_run m"] unfolding S'_def by argo
    hence "S' \<noteq> []" using assms(3)[rule_format, of "Suc (l + m)"] by (cases S') auto
    hence lower: "(?omega_run m, omega_word (l + m), S') \<in> lower_transitions \<A>" using current transition_components_well_defined[OF upper_part_pure_well_defined[OF assms(1)] up, THEN conjunct2, THEN conjunct1, unfolded upper_part_pure_alphabet] unfolding lower_transitions_def S'_def by blast
    have in_states: "S' \<in> states (complement_omega_automaton \<A>) \<and> (?omega_run m, omega_word (l + m), S') \<in> transitions (complement_omega_automaton \<A>)" using lower_transitions_target_in_lower_states[OF assms(1) lower, THEN conjunct2, THEN conjunct2] lower unfolding complement_omega_automaton_def by force
    hence "(THE T . T \<in> states (complement_omega_automaton \<A>) \<and> (?omega_run m, omega_word (l + m), T) \<in> transitions (complement_omega_automaton \<A>)) = S'" using comp_transition_from_lower[OF assms(1) _ current[THEN conjunct1], of "omega_word (l + m)"] lower unfolding lower_transitions_def by fast
    hence "?omega_run (Suc m) = S'" by simp
    hence "?P (Suc m) \<and> (?omega_run m, omega_word (l + m), ?omega_run (Suc m)) \<in> lower_transitions \<A>" using lower_transitions_target_in_lower_states[OF assms(1) lower, THEN conjunct2, THEN conjunct2] proj lower by simp
  }
  hence step: "\<forall> m . ?P m \<longrightarrow> ?P (Suc m) \<and> (?omega_run m, omega_word (l + m), ?omega_run (Suc m)) \<in> lower_transitions \<A>" by blast
  {
    fix m
    have "?P m"
    proof (induction m)
      case 0 show ?case using assms(4,5) by simp
    next
      case (Suc m) show ?case using step[rule_format, OF Suc.IH] by argo
    qed
  }
  thus ?thesis using step[rule_format, of n] by blast
qed

lemma upper_run_nonempty_can_jump_to_lower_at:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_Run (upper_part \<A>) omega_word" "\<forall> n . omega_Run n \<noteq> []" "0 < l"
  shows "\<exists> omega_run . omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word \<and> omega_run l \<in> lower_states \<A> \<and> (\<exists> S a . (S, a, omega_run l) \<in> lower_transitions_from_upper \<A>)"
proof -
  obtain p where p: "l = Suc p" using assms(4) by (cases l) auto
  hence trans: "(omega_Run p, omega_word p, omega_Run l) \<in> transitions (upper_part \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
  define L where "L = filter (\<lambda>S_m . fst S_m \<noteq> {}) (fst (lower_step \<A> (omega_word p) (\<lambda>c . (0, 2)) (omega_Run p)))"
  have "(map fst (omega_Run p), omega_word p, map fst (omega_Run l)) \<in> upper_transitions \<A>" using upper_transition_projects_to_upper_pure[OF trans] unfolding upper_part_pure_def by simp
  hence "map fst (omega_Run l) = filter (\<lambda>S_m . S_m \<noteq> {}) (fst (upper_step \<A> (omega_word p) (map fst (omega_Run p))))" unfolding upper_transitions_def by blast
  hence proj: "map fst L = map fst (omega_Run l)" using lower_step_filtered_projection[of \<A> "omega_word p" "\<lambda>c . (0, 2)" "omega_Run p"] unfolding L_def by argo
  hence "L \<noteq> []" using assms(3)[rule_format, of l] by (cases L) auto
  hence jump: "(omega_Run p, omega_word p, L) \<in> lower_transitions_from_upper \<A>" using assms(3)[rule_format, of p] transition_components_well_defined[OF upper_part_well_defined[OF assms(1)] trans, unfolded upper_part_alphabet] unfolding lower_transitions_from_upper_def L_def by blast
  let ?omega_prun = "omega_prun_from L (complement_omega_automaton \<A>) (\<lambda>n . omega_word (l + n))"
  define omega_run where "omega_run = (\<lambda>n . if n < l then omega_Run n else ?omega_prun (n - l))"
  have props: "omega_Run 0 = initial_state (upper_part \<A>)" "\<forall> n . (omega_Run n, omega_word n, omega_Run (Suc n)) \<in> transitions (upper_part \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast+
  have "omega_run 0 = initial_state (complement_omega_automaton \<A>)" using props(1) assms(4) unfolding omega_run_def complement_omega_automaton_def by simp
  moreover have "initial_state (complement_omega_automaton \<A>) \<in> states (complement_omega_automaton \<A>)" using complement_omega_automaton_well_defined[OF assms(1)] unfolding automaton_well_defined_def by blast
  moreover {
    fix n
    have "(omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (complement_omega_automaton \<A>)"
    proof -
      consider "Suc n < l" | "Suc n = l" | "l \<le> n" by linarith
      thus ?thesis
      proof cases
        case 1 thus ?thesis using props(2)[rule_format, of n] unfolding omega_run_def complement_omega_automaton_def by auto
      next
        case 2
        hence equi: "n = p" unfolding p by blast
        hence "omega_run n = omega_Run p" "omega_run (Suc n) = L" using 2 unfolding omega_run_def by auto
        thus ?thesis using jump unfolding equi complement_omega_automaton_def by auto
      next
        case 3
        hence equi: "Suc n - l = Suc (n - l)" "l + (n - l) = n" by linarith+
        hence "omega_run n = ?omega_prun (n - l)" "omega_run (Suc n) = ?omega_prun (Suc (n - l))" using 3 unfolding omega_run_def by simp+
        moreover have "omega_word (l + (n - l)) = omega_word n" unfolding equi(2) by auto
        ultimately show ?thesis using lower_prun_follows_upper[OF assms(1-3) lower_transitions_from_upper_target_in_lower_states[OF assms(1) jump, THEN conjunct2, THEN conjunct2, THEN conjunct2] proj, of "n - l"] unfolding complement_omega_automaton_def by auto
      qed
    qed
  }
  ultimately have "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
  moreover have "omega_run l = L" unfolding omega_run_def by simp
  ultimately show ?thesis using jump lower_transitions_from_upper_target_in_lower_states[OF assms(1) jump, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
qed

lemma lemma_3_4_17:
  assumes "automaton_well_defined \<A>" "omega_word_well_defined omega_word (alphabet \<A>)" "omega_word \<notin> omega_language_auto \<A>"
  shows "\<exists> omega_run . omega_run_accepting omega_run (complement_omega_automaton \<A>) omega_word"
proof -
  obtain omega_Run where omega_Run: "omega_run_well_defined omega_Run (upper_part \<A>) omega_word" using exists_unique_omega_run_for_deterministic_complete_automaton[OF upper_part_well_defined[OF assms(1)] deterministic_complete_property_upper_part[OF assms(1)] assms(2)[folded upper_part_alphabet[of \<A>]]] by blast
  show ?thesis
  proof (cases "\<exists> n . omega_Run n = []")
    case True
    hence "omega_run_accepting omega_Run (upper_part \<A>) omega_word" using upper_part_empty_state_accepting[OF omega_Run] by blast
    hence "omega_Run 0 = initial_state (upper_part \<A>)" "\<forall> n . (omega_Run n, omega_word n, omega_Run (Suc n)) \<in> transitions (upper_part \<A>)" "\<forall> n . \<exists> N > n . omega_Run N \<in> accepting_states (upper_part \<A>)" unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast+
    hence "omega_Run 0 = initial_state (complement_omega_automaton \<A>)" "\<forall> n . (omega_Run n, omega_word n, omega_Run (Suc n)) \<in> transitions (complement_omega_automaton \<A>)" "\<forall> n . \<exists> N > n . omega_Run N \<in> accepting_states (complement_omega_automaton \<A>)" unfolding complement_omega_automaton_def by auto
    moreover have "initial_state (complement_omega_automaton \<A>) \<in> states (complement_omega_automaton \<A>)" using complement_omega_automaton_well_defined[OF assms(1)] unfolding automaton_well_defined_def by blast
    ultimately have "omega_run_accepting omega_Run (complement_omega_automaton \<A>) omega_word" unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
    thus ?thesis by blast
  next
    case False
    hence nonempty: "\<forall> n . omega_Run n \<noteq> []" by blast
    have fin: "finite {i . upper_slice_continued_F_up omega_Run \<A> omega_word i}" using cor_3_4_15[OF assms(1), of omega_word] assms(3) omega_Run by blast
    obtain k where no_F: "\<forall> i \<ge> k . \<not> upper_slice_continued_F_up omega_Run \<A> omega_word i" using fin[unfolded finite_nat_set_iff_bounded_le] not_less_eq_eq by blast
    obtain omega_run where run: "omega_run_well_defined omega_run (complement_omega_automaton \<A>) omega_word" "omega_run (Suc k) \<in> lower_states \<A>" "\<exists> S a . (S, a, omega_run (Suc k)) \<in> lower_transitions_from_upper \<A>" using upper_run_nonempty_can_jump_to_lower_at[OF assms(1) omega_Run nonempty, of "Suc k"] by blast
    have "dec_upper_run omega_Run = dec_upper_run omega_run" using dec_upper_omega_run_well_defined[OF assms(1) omega_Run] comp_run_projects_to_upper_pure[OF assms(1) run(1)] exists_unique_omega_run_for_deterministic_complete_automaton[OF upper_part_pure_well_defined[OF assms(1)] deterministic_complete_property_upper_part_pure[OF assms(1)] well_def_implies_omega_word_well_defined[OF upper_part_pure_well_defined[OF assms(1)] dec_upper_omega_run_well_defined[OF assms(1) omega_Run, unfolded omega_run_well_defined_def]]] by blast
    hence no_F_lower: "\<forall> i \<ge> Suc k . \<not> upper_slice_continued_F_up omega_run \<A> omega_word i" using no_F unfolding upper_slice_continued_F_up_iff by auto
    show ?thesis using lower_run_no_continued_F_accepting[OF assms(1) run no_F_lower] by blast
  qed
qed

text \<open>Omega-language equivalence of the complement automaton\<close>
theorem complement_omega_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "omega_language_auto (complement_omega_automaton \<A>) = omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)"
proof
  have imp: "omega_word \<in> omega_language_auto (complement_omega_automaton \<A>) \<longrightarrow> omega_word \<notin> omega_language_auto \<A>" for omega_word using lemma_3_4_16[OF assms, of omega_word] by blast
  have "omega_word \<in> omega_language_auto (complement_omega_automaton \<A>) \<longrightarrow> omega_word \<in> omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)" for omega_word using imp[of omega_word] omega_word_in_omega_language_automaton_well_defined[OF complement_omega_automaton_well_defined[OF assms], unfolded complement_omega_automaton_alphabet, of omega_word] unfolding omega_complement_language_def sigma_omega_def by blast
  thus "omega_language_auto (complement_omega_automaton \<A>) \<subseteq> omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)" by blast
  have imp: "omega_word \<in> omega_complement_language (alphabet \<A>) (omega_language_auto \<A>) \<longrightarrow> omega_word_well_defined omega_word (alphabet \<A>) \<and> omega_word \<notin> omega_language_auto \<A>" for omega_word unfolding omega_complement_language_def sigma_omega_def by auto
  have "omega_word \<in> omega_complement_language (alphabet \<A>) (omega_language_auto \<A>) \<longrightarrow> omega_word \<in> omega_language_auto (complement_omega_automaton \<A>)" for omega_word using imp[of omega_word] lemma_3_4_17[OF assms, of omega_word] unfolding omega_language_auto_def by blast
  thus "omega_complement_language (alphabet \<A>) (omega_language_auto \<A>) \<subseteq> omega_language_auto (complement_omega_automaton \<A>)" by blast
qed

text \<open>Correctness of the complement automaton\<close>
theorem complement_omega_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (complement_omega_automaton \<A>) \<and> alphabet (complement_omega_automaton \<A>) = alphabet \<A> \<and> omega_language_auto (complement_omega_automaton \<A>) = omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)"
  using complement_omega_automaton_well_defined[OF assms] complement_omega_automaton_alphabet[of \<A>] complement_omega_automaton_language_correctness[OF assms] by blast

theorem existence_complement_omega_automaton_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> omega_language_auto \<A>' = omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)"
  using existence_soft_iso_automaton_omega_language[OF complement_omega_automaton_well_defined[OF assms(1)] assms(2)] complement_omega_automaton_correctness[OF assms(1)] by simp

end