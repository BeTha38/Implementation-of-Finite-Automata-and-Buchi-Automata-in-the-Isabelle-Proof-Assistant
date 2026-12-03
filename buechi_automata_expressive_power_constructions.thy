theory buechi_automata_expressive_power_constructions

imports buechi_automata_and_omega_languages

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Completion of deterministic automata with a sink state\<close>
lemma complete_automaton_omega_language_left: "omega_language_auto \<A> \<subseteq> omega_language_auto (complete_automaton \<A>)"
proof
  fix omega_word assume "omega_word \<in> omega_language_auto \<A>"
  then obtain omega_run where omega_run: "omega_run_well_defined omega_run \<A> omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>" unfolding omega_language_auto_def omega_run_accepting_def by blast
  have "omega_run_well_defined (Inl \<circ> omega_run) (complete_automaton \<A>) omega_word" using omega_run(1) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def complete_automaton_def by force
  moreover have "\<forall> n . \<exists> N > n . (Inl \<circ> omega_run) N \<in> accepting_states (complete_automaton \<A>)" using omega_run(2) unfolding complete_automaton_def by fastforce
  ultimately show "omega_word \<in> omega_language_auto (complete_automaton \<A>)" unfolding omega_language_auto_def omega_run_accepting_def by blast
qed

text \<open>Accepting omega-runs of a completed automaton never visit the sink state.\<close>
lemma complete_automaton_omega_accepting_run_no_sink:
  assumes "omega_run_accepting omega_run (complete_automaton \<A>) omega_word"
  shows "\<forall> i . omega_run i \<noteq> Inr()"
proof
  fix i
  show "omega_run i \<noteq> Inr()"
  proof
    assume sink: "omega_run i = Inr()"
    obtain N where N: "N > i" "omega_run N \<in> accepting_states (complete_automaton \<A>)" using assms unfolding omega_run_accepting_def by blast
    {
      fix k
      have "omega_run (i + k) = Inr()"
      proof (induction k)
        case 0 show ?case using sink by simp
      next
        case (Suc k)
        have trans: "(omega_run (i + k), omega_word (i + k), omega_run (Suc (i + k))) \<in> transitions (complete_automaton \<A>)" using assms unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
        show ?case using trans[unfolded Suc.IH] unfolding complete_automaton_def by auto
      qed
    }
    hence "omega_run (i + (N - i)) = Inr()" by blast
    hence inr_N: "omega_run N = Inr()" using N(1) by simp
    show False using N(2)[unfolded inr_N] unfolding complete_automaton_def by auto
  qed
qed

lemma complete_automaton_omega_language_right: "omega_language_auto (complete_automaton \<A>) \<subseteq> omega_language_auto \<A>"
proof
  fix omega_word assume "omega_word \<in> omega_language_auto (complete_automaton \<A>)"
  then obtain omega_run where omega_run: "omega_run_accepting omega_run (complete_automaton \<A>) omega_word" unfolding omega_language_auto_def by blast
  hence props: "omega_run 0 = initial_state (complete_automaton \<A>)" "omega_run 0 \<in> states (complete_automaton \<A>)" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (complete_automaton \<A>)" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states (complete_automaton \<A>)" unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  define omega_run' where "omega_run' = inv Inl \<circ> omega_run"
  {
    fix n
    have map_inl: "omega_run n = Inl (omega_run' n)" using complete_automaton_omega_accepting_run_no_sink[OF omega_run, rule_format, of n] unfolding omega_run'_def by (cases "omega_run n") auto
    have map_next: "omega_run (Suc n) = Inl (omega_run' (Suc n))" using complete_automaton_omega_accepting_run_no_sink[OF omega_run, rule_format, of "Suc n"] unfolding omega_run'_def by (cases "omega_run (Suc n)") auto
    have "(omega_run' n, omega_word n, omega_run' (Suc n)) \<in> transitions \<A>" using props(3)[rule_format, of n, unfolded map_inl map_next] unfolding complete_automaton_def by auto
    hence "omega_run n = Inl (omega_run' n)" "(omega_run' n, omega_word n, omega_run' (Suc n)) \<in> transitions \<A>" unfolding map_inl by blast+
  }
  hence map_trans: "\<forall> n . omega_run n = Inl (omega_run' n)" "\<forall> n . (omega_run' n, omega_word n, omega_run' (Suc n)) \<in> transitions \<A>" by blast+
  have "omega_run' 0 = initial_state \<A>" "omega_run' 0 \<in> states \<A>" using props(1,2)[unfolded map_trans(1)[rule_format, of 0]] unfolding complete_automaton_def by force+
  hence "omega_run_well_defined omega_run' \<A> omega_word" using map_trans(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  moreover have "\<forall> n . \<exists> N > n . omega_run' N \<in> accepting_states \<A>" using props(4) map_trans(1) unfolding complete_automaton_def by auto
  ultimately show "omega_word \<in> omega_language_auto \<A>" unfolding omega_language_auto_def omega_run_accepting_def by blast
qed

text \<open>Omega-language equivalence of the completed automaton\<close>
theorem complete_automaton_omega_language_correctness: "omega_language_auto (complete_automaton \<A>) = omega_language_auto \<A>"
  using complete_automaton_omega_language_left[of \<A>] complete_automaton_omega_language_right[of \<A>] by blast

text \<open>Correctness of the automaton completion for Büchi automata\<close>
theorem complete_automaton_omega_correctness:
  assumes "automaton_well_defined \<A>" "deterministic_property \<A>"
  shows "automaton_well_defined (complete_automaton \<A>) \<and> deterministic_complete_property (complete_automaton \<A>) \<and> alphabet (complete_automaton \<A>) = alphabet \<A> \<and> omega_language_auto (complete_automaton \<A>) = omega_language_auto \<A>"
  using complete_automaton_well_defined[OF assms(1)] complete_automaton_deterministic_complete_property[OF assms(2)] complete_automaton_alphabet[of \<A>] complete_automaton_omega_language_correctness[of \<A>] by blast

text \<open>Equivalence of the expressive power of deterministic and deterministic complete Büchi automata\<close>
theorem omega_existence_deterministic_complete_automaton_from_deterministic_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "deterministic_property \<A>" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> omega_language_auto \<A>' = omega_language_auto \<A>"
  using complete_automaton_omega_correctness[OF assms(1,2)] existence_soft_iso_automaton[OF _ assms(3), of "complete_automaton \<A>"] soft_iso_omega_correctness[of "complete_automaton \<A>"] soft_iso_deterministic_complete_property[of "complete_automaton \<A>"] by metis

theorem omega_expressive_power_deterministic_automata_deterministic_complete_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
  using omega_existence_deterministic_complete_automaton_from_deterministic_same_type[OF _ _ assms] deterministic_complete_property_imp_deterministic by blast




text \<open>Büchi automata with multiple initial states\<close>
definition omega_pseudo_run_well_defined_multi :: "'s omega_run \<Rightarrow> ('s, 'a) multi_initial_automaton \<Rightarrow> 's state \<Rightarrow> 'a omega_word \<Rightarrow> bool" where 
  "omega_pseudo_run_well_defined_multi omega_prun \<A> s omega_word =
    (omega_prun 0 = s \<and> s \<in> states_multi \<A> \<and>
    (\<forall> i . (omega_prun i, omega_word i, omega_prun (Suc i)) \<in> transitions_multi \<A>))"

theorem well_def_implies_omega_prun_states_multi:
  assumes "automaton_well_defined_multi \<A>" "omega_pseudo_run_well_defined_multi omega_prun \<A> s omega_word"
  shows "\<forall> n . omega_prun n \<in> states_multi \<A>"
  using assms(2) transition_components_well_defined_multi[OF assms(1)] unfolding omega_pseudo_run_well_defined_multi_def by blast

theorem well_def_implies_omega_word_well_defined_multi:
  assumes "automaton_well_defined_multi \<A>" "omega_pseudo_run_well_defined_multi omega_prun \<A> s omega_word"
  shows "omega_word_well_defined omega_word (alphabet_multi \<A>)"
  using assms(2) transition_components_well_defined_multi[OF assms(1)] unfolding omega_pseudo_run_well_defined_multi_def omega_word_well_defined_def by blast

definition omega_run_well_defined_multi :: "'s omega_run \<Rightarrow> ('s, 'a) multi_initial_automaton \<Rightarrow> 'a omega_word \<Rightarrow> bool" where "omega_run_well_defined_multi omega_run \<A> omega_word = (omega_pseudo_run_well_defined_multi omega_run \<A> (omega_run 0) omega_word \<and> (omega_run 0) \<in> initial_states_multi \<A>)"

definition omega_run_accepting_multi :: "'s omega_run \<Rightarrow> ('s, 'a) multi_initial_automaton \<Rightarrow> 'a omega_word \<Rightarrow> bool" where "omega_run_accepting_multi omega_run \<A> omega_word = (omega_run_well_defined_multi omega_run \<A> omega_word \<and> (\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states_multi \<A>))"

definition omega_language_auto_multi :: "('s, 'a) multi_initial_automaton \<Rightarrow> 'a omega_language" where "omega_language_auto_multi \<A> = {omega_word . \<exists> omega_run . omega_run_accepting_multi omega_run \<A> omega_word}"

corollary omega_word_in_omega_language_automaton_well_defined_multi:
  assumes "automaton_well_defined_multi \<A>" "omega_word \<in> omega_language_auto_multi \<A>"
  shows "omega_word_well_defined omega_word (alphabet_multi \<A>)"
  using assms(2) well_def_implies_omega_word_well_defined_multi[OF assms(1)] unfolding omega_language_auto_multi_def omega_run_accepting_multi_def omega_run_well_defined_multi_def by blast

proposition omega_language_automaton_well_defined_multi:
  assumes "automaton_well_defined_multi \<A>"
  shows "omega_language_well_defined (omega_language_auto_multi \<A>) (alphabet_multi \<A>)"
  using assms omega_word_in_omega_language_automaton_well_defined_multi[OF assms] unfolding automaton_well_defined_multi_def omega_language_well_defined_def by blast

text \<open>Embedding finite automata into automata with multiple initial states\<close>
proposition automaton_to_multi_initial_omega_pseudo_run_iff: "omega_pseudo_run_well_defined omega_run \<A> s omega_word \<longleftrightarrow> omega_pseudo_run_well_defined_multi omega_run (automaton_to_multi_initial \<A>) s omega_word"
  unfolding automaton_to_multi_initial_def omega_pseudo_run_well_defined_def omega_pseudo_run_well_defined_multi_def by auto

text \<open>Omega-language preservation of automaton_to_multi_initial\<close>
theorem automaton_to_multi_initial_omega_language_correctness: "omega_language_auto_multi (automaton_to_multi_initial \<A>) = omega_language_auto \<A>"
proof -
  have iff: "omega_run_well_defined_multi omega_run (automaton_to_multi_initial \<A>) omega_word \<longleftrightarrow> omega_run_well_defined omega_run \<A> omega_word" for omega_run omega_word using automaton_to_multi_initial_omega_pseudo_run_iff[of omega_run \<A> "omega_run 0" omega_word] unfolding omega_run_well_defined_multi_def omega_run_well_defined_def omega_pseudo_run_well_defined_def automaton_to_multi_initial_def by force
  have "omega_run_accepting_multi omega_run (automaton_to_multi_initial \<A>) omega_word \<longleftrightarrow> omega_run_accepting omega_run \<A> omega_word" for omega_run omega_word using iff[of omega_run omega_word] unfolding omega_run_accepting_multi_def omega_run_accepting_def automaton_to_multi_initial_def by simp
  thus ?thesis unfolding omega_language_auto_multi_def omega_language_auto_def by auto
qed

text \<open>Correctness of the multi-initial transformation for Büchi automata\<close>
theorem automaton_to_multi_initial_omega_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined_multi (automaton_to_multi_initial \<A>) \<and> alphabet_multi (automaton_to_multi_initial \<A>) = alphabet \<A> \<and> omega_language_auto_multi (automaton_to_multi_initial \<A>) = omega_language_auto \<A>"
  using automaton_to_multi_initial_automaton_well_defined[OF assms] automaton_to_multi_initial_alphabet[of \<A>] automaton_to_multi_initial_omega_language_correctness[of \<A>] by auto

text \<open>Transformation from Büchi automata of multiple initial states to a single initial state\<close>
proposition omega_run_transformation_left:
  assumes "omega_run_well_defined_multi omega_run \<A> omega_word"
  shows "omega_run_well_defined (\<lambda>n . if n = 0 then Inr() else Inl (omega_run n)) (multi_initial_to_automaton \<A>) omega_word"
proof -
  have props: "omega_run 0 \<in> initial_states_multi \<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions_multi \<A>" using assms unfolding omega_run_well_defined_multi_def omega_pseudo_run_well_defined_multi_def by blast+
  have "(\<lambda>n . if n = 0 then Inr() else Inl (omega_run n)) 0 = initial_state (multi_initial_to_automaton \<A>)" "initial_state (multi_initial_to_automaton \<A>) \<in> states (multi_initial_to_automaton \<A>)" unfolding multi_initial_to_automaton_def by auto
  moreover {
    fix i
    have "((\<lambda>n . if n = 0 then Inr() else Inl (omega_run n)) i, omega_word i, (\<lambda>n . if n = 0 then Inr() else Inl (omega_run n)) (Suc i)) \<in> transitions (multi_initial_to_automaton \<A>)"
    proof (cases i)
      case 0 thus ?thesis using props(1) props(2)[rule_format, of 0] unfolding multi_initial_to_automaton_def by auto
    next
      case (Suc n) thus ?thesis using props(2)[rule_format, of i] unfolding multi_initial_to_automaton_def by force
    qed
  }
  ultimately show ?thesis unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
qed

lemma multi_initial_automaton_omega_language_left: "omega_language_auto_multi \<A> \<subseteq> omega_language_auto (multi_initial_to_automaton \<A>)"
proof
  fix omega_word assume "omega_word \<in> omega_language_auto_multi \<A>"
  then obtain omega_run where omega_run: "omega_run_well_defined_multi omega_run \<A> omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states_multi \<A>" unfolding omega_language_auto_multi_def omega_run_accepting_multi_def by blast
  {
    fix n
    obtain N where N: "N > n" "omega_run N \<in> accepting_states_multi \<A>" using omega_run(2)[rule_format, of n] by blast
    hence "(\<lambda>n . if n = 0 then Inr() else Inl (omega_run n)) N \<in> accepting_states (multi_initial_to_automaton \<A>)" unfolding multi_initial_to_automaton_def by auto
    hence "\<exists> N > n . (\<lambda>n . if n = 0 then Inr() else Inl (omega_run n)) N \<in> accepting_states (multi_initial_to_automaton \<A>)" using N(1) by blast
  }
  thus "omega_word \<in> omega_language_auto (multi_initial_to_automaton \<A>)" using omega_run_transformation_left[OF omega_run(1)] unfolding omega_language_auto_def omega_run_accepting_def by blast
qed

proposition omega_run_transformation_right:
  assumes "automaton_well_defined_multi \<A>" "omega_run_well_defined omega_run (multi_initial_to_automaton \<A>) omega_word"
  shows "\<exists> omega_run' . omega_run_well_defined_multi omega_run' \<A> omega_word \<and> (\<forall> n > 0 . Inl (omega_run' n) = omega_run n)"
proof -
  have props: "omega_run 0 = Inr()" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (multi_initial_to_automaton \<A>)" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def multi_initial_to_automaton_def by auto
  obtain s s' where s: "s \<in> initial_states_multi \<A>" "(s, omega_word 0, s') \<in> transitions_multi \<A>" "omega_run (Suc 0) = Inl s'" using props(2)[rule_format, of 0, unfolded props(1)] unfolding multi_initial_to_automaton_def by auto
  define omega_run' where "omega_run' = (\<lambda>n . if n = 0 then s else inv Inl (omega_run n))"
  {
    fix n :: nat assume assm: "0 < n"
    hence "omega_run n \<noteq> Inr()"
    proof (cases n)
      case 0 show ?thesis using assm[unfolded 0] by auto
    next
      case (Suc k) thus ?thesis using props(2)[rule_format, of k] unfolding multi_initial_to_automaton_def by force
    qed
    hence "Inl (omega_run' n) = omega_run n" using assm inv_f_f[OF inj_Inl, of s] unfolding omega_run'_def by (cases "omega_run n") auto
  }
  hence map: "\<forall> n > 0 . Inl (omega_run' n) = omega_run n" by blast
  have "omega_run' 0 \<in> initial_states_multi \<A>" "omega_run' 0 \<in> states_multi \<A>" using s(1) assms(1) omega_run'_def unfolding automaton_well_defined_multi_def by auto
  moreover {
    fix n
    have "(omega_run' n, omega_word n, omega_run' (Suc n)) \<in> transitions_multi \<A>"
    proof (cases n)
      case 0
      have equi: "omega_run' 0 = s" "omega_run' (Suc 0) = s'" using map[rule_format, of "Suc n", unfolded 0] s(3) unfolding omega_run'_def by auto
      show ?thesis using s(2)[folded equi] 0 by force
    next
      case (Suc k)
      have "(Inl (omega_run' n), omega_word n, Inl (omega_run' (Suc n))) \<in> transitions (multi_initial_to_automaton \<A>)" using props(2)[rule_format, of n] map[rule_format, of n] map[rule_format, of "Suc n"] Suc by auto
      thus ?thesis unfolding multi_initial_to_automaton_def by force
    qed
  }
  ultimately have "omega_run_well_defined_multi omega_run' \<A> omega_word" unfolding omega_run_well_defined_multi_def omega_pseudo_run_well_defined_multi_def by blast
  thus ?thesis using map by blast
qed

lemma multi_initial_automaton_omega_language_right:
  assumes "automaton_well_defined_multi \<A>"
  shows "omega_language_auto (multi_initial_to_automaton \<A>) \<subseteq> omega_language_auto_multi \<A>"
proof
  fix omega_word assume "omega_word \<in> omega_language_auto (multi_initial_to_automaton \<A>)"
  then obtain omega_run where omega_run: "omega_run_well_defined omega_run (multi_initial_to_automaton \<A>) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states (multi_initial_to_automaton \<A>)" unfolding omega_language_auto_def omega_run_accepting_def by blast
  obtain omega_run' where omega_run': "omega_run_well_defined_multi omega_run' \<A> omega_word" "\<forall> n > 0 . Inl (omega_run' n) = omega_run n" using omega_run_transformation_right[OF assms omega_run(1)] by blast
  {
    fix n
    obtain N where N: "N > n" "omega_run N \<in> accepting_states (multi_initial_to_automaton \<A>)" using omega_run(2)[rule_format, of n] by blast
    hence "Inl (omega_run' N) \<in> accepting_states (multi_initial_to_automaton \<A>)" using omega_run'(2) by auto
    moreover have "Inl (omega_run' N) \<in> accepting_states (multi_initial_to_automaton \<A>) \<longrightarrow> omega_run' N \<in> accepting_states_multi \<A>" unfolding multi_initial_to_automaton_def by auto
    ultimately have "omega_run' N \<in> accepting_states_multi \<A>" by auto
    hence "\<exists> N > n . omega_run' N \<in> accepting_states_multi \<A>" using N(1) by blast
  }
  thus "omega_word \<in> omega_language_auto_multi \<A>" using omega_run'(1) unfolding omega_language_auto_multi_def omega_run_accepting_multi_def by blast
qed

text \<open>Omega-language equivalence of the multi-initial transformation\<close>
theorem multi_initial_to_automaton_omega_language_correctness:
  assumes "automaton_well_defined_multi \<A>"
  shows "omega_language_auto (multi_initial_to_automaton \<A>) = omega_language_auto_multi \<A>"
  using multi_initial_automaton_omega_language_left[of \<A>] multi_initial_automaton_omega_language_right[OF assms] by blast

text \<open>Correctness of the multi-initial transformation for Büchi automata\<close>
theorem multi_initial_to_automaton_omega_correctness:
  assumes "automaton_well_defined_multi \<A>"
  shows "automaton_well_defined (multi_initial_to_automaton \<A>) \<and> alphabet (multi_initial_to_automaton \<A>) = alphabet_multi \<A> \<and> omega_language_auto (multi_initial_to_automaton \<A>) = omega_language_auto_multi \<A>"
  using multi_initial_to_automaton_well_defined[OF assms] multi_initial_to_automaton_alphabet[of \<A>] multi_initial_to_automaton_omega_language_correctness[OF assms] by blast

text \<open>Equivalence of the expressive power of Büchi automata and Büchi automata with multiple initial states\<close>
theorem omega_existence_automaton_from_multi_initial_same_type:
  assumes "automaton_well_defined_multi (\<A> :: ('t, 'a) multi_initial_automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet_multi \<A> \<and> omega_language_auto \<A>' = omega_language_auto_multi \<A>"
  using existence_soft_iso_automaton_omega_language[OF _ assms(2), of "multi_initial_to_automaton \<A>"] multi_initial_to_automaton_omega_correctness[OF assms(1)] by auto

theorem omega_expressive_power_automata_multi_initial_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} = {L . \<exists> (\<A> :: ('s, 'a) multi_initial_automaton) . automaton_well_defined_multi \<A> \<and> alphabet_multi \<A> = \<Sigma> \<and> omega_language_auto_multi \<A> = L}"
  using omega_existence_automaton_from_multi_initial_same_type[OF _ assms] automaton_to_multi_initial_omega_correctness by fastforce




text \<open>Eilenberg limit of a language of finite words\<close>
definition eilenberg_limit :: "'a language \<Rightarrow> 'a omega_language" where "eilenberg_limit L = {omega_word . infinite (pre_omega_words omega_word \<inter> L)}"

theorem eilenberg_limit_iff: "omega_word \<in> eilenberg_limit L \<longleftrightarrow> (\<forall> n . \<exists> N > n . pre_omega_word omega_word N \<in> L)"
proof -
  have inj: "inj_on (pre_omega_word omega_word) {N . pre_omega_word omega_word N \<in> L}" using pre_omega_word_length[of omega_word] unfolding inj_on_def by metis
  have equi: "image (pre_omega_word omega_word) {N . pre_omega_word omega_word N \<in> L} = pre_omega_words omega_word \<inter> L" unfolding pre_omega_words_def by blast
  show ?thesis using infinite_nat_iff_unbounded[of "{N . pre_omega_word omega_word N \<in> L}"] finite_image_iff[OF inj, unfolded equi] unfolding eilenberg_limit_def by blast 
qed

proposition eilenberg_limit_well_defined:
  assumes "language_well_defined L \<Sigma>"
  shows "omega_language_well_defined (eilenberg_limit L) \<Sigma>"
proof -
  {
    fix omega_word assume assm: "omega_word \<in> eilenberg_limit L"
    {
      fix n
      obtain N where N: "N > n" "pre_omega_word omega_word N \<in> L" using assm[unfolded eilenberg_limit_iff] by blast
      hence "word_well_defined (pre_omega_word omega_word N) \<Sigma>" using assms unfolding language_well_defined_def by blast
      hence "omega_word n \<in> \<Sigma>" using pre_omega_word_nth[OF N(1), of omega_word] pre_omega_word_length[of omega_word N] in_set_conv_nth[of "omega_word n" "pre_omega_word omega_word N"] N(1) unfolding word_well_defined_def by auto
    }
    hence "omega_word_well_defined omega_word \<Sigma>" unfolding omega_word_well_defined_def by blast
  }
  thus ?thesis using assms unfolding language_well_defined_def omega_language_well_defined_def by blast
qed

lemma eilenberg_limit_pre_omega_words: "eilenberg_limit (pre_omega_words omega_word) = {omega_word}"
proof
  {
    fix omega_word' assume "omega_word' \<in> eilenberg_limit (pre_omega_words omega_word)"
    hence prefix: "\<forall> n . \<exists> N > n . pre_omega_word omega_word' N \<in> pre_omega_words omega_word" unfolding eilenberg_limit_iff by blast
    {
      fix n
      obtain N where N: "N > n" "pre_omega_word omega_word' N \<in> pre_omega_words omega_word" using prefix[rule_format, of n] by blast
      then obtain M where M: "pre_omega_word omega_word' N = pre_omega_word omega_word M" unfolding pre_omega_words_def by blast
      hence equi: "M = N" using pre_omega_word_length[of omega_word' N] pre_omega_word_length[of omega_word M] by auto
      have "omega_word' n = omega_word n" using pre_omega_word_nth[OF N(1), of omega_word', unfolded M equi pre_omega_word_nth[OF N(1), of omega_word], symmetric] .
    }
    hence "omega_word' \<in> {omega_word}" by blast
  }
  thus "eilenberg_limit (pre_omega_words omega_word) \<subseteq> {omega_word}" by blast
  have "\<forall> n . \<exists> N > n . pre_omega_word omega_word N \<in> pre_omega_words omega_word" unfolding pre_omega_words_def by blast
  thus "{omega_word} \<subseteq> eilenberg_limit (pre_omega_words omega_word)" using eilenberg_limit_iff[of omega_word "pre_omega_words omega_word"] by blast
qed

text \<open>The converse of well-definedness preservation does not hold\<close>
proposition finite_language_eilenberg_limit_empty:
  assumes "finite L"
  shows "eilenberg_limit L = {}"
  using finite_subset[OF _ assms, of "pre_omega_words _ \<inter> L"] unfolding eilenberg_limit_def by blast

theorem eilenberg_limit_well_defined_counterexample: "omega_language_well_defined (eilenberg_limit {[a]}) {} \<and> \<not> language_well_defined {[a]} {}"
proof -
  have equi: "eilenberg_limit {[a]} = {}" using finite_language_eilenberg_limit_empty[of "{[a]}"] by simp
  have "\<not> language_well_defined {[a]} {}" unfolding language_well_defined_def word_well_defined_def by auto
  thus ?thesis using equi[folded omega_language_well_defined_empty_alphabet_iff] by blast
qed

theorem existence_eilenberg_limit_well_defined_language_not_well_defined: "\<exists> (L :: 'a language) (\<Sigma> :: 'a alphabet) . \<not> language_well_defined L \<Sigma> \<and> omega_language_well_defined (eilenberg_limit L) \<Sigma>"
  using eilenberg_limit_well_defined_counterexample by fast

text \<open>The omega-language of a deterministic complete Büchi automaton is the Eilenberg limit of its language over finite words\<close>
theorem deterministic_complete_omega_language_eilenberg_limit:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "omega_language_auto \<A> = eilenberg_limit (language_auto \<A>)"
proof
  {
    fix omega_word assume "omega_word \<in> omega_language_auto \<A>"
    then obtain omega_run where omega_run: "omega_pseudo_run_well_defined omega_run \<A> (initial_state \<A>) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>" unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def by blast
    {
      fix n
      obtain N where N: "N > n" "omega_run N \<in> accepting_states \<A>" using omega_run(2)[rule_format, of n] by blast
      have "run_accepting (pre_omega_run omega_run N) \<A> (pre_omega_word omega_word N)" using omega_prun_implies_pre_prun_well_defined[OF omega_run(1), of N]  N(2)[folded pre_omega_run_last[of omega_run N]] unfolding run_accepting_def run_well_defined_def by auto
      hence "\<exists> N > n . pre_omega_word omega_word N \<in> language_auto \<A>" using N(1) unfolding language_auto_def by blast
    }
    hence "omega_word \<in> eilenberg_limit (language_auto \<A>)" using eilenberg_limit_iff[of omega_word "language_auto \<A>"] by blast
  }
  thus "omega_language_auto \<A> \<subseteq> eilenberg_limit (language_auto \<A>)" by blast
  {
    fix omega_word assume omega_word: "omega_word \<in> eilenberg_limit (language_auto \<A>)"
    hence well_def: "omega_word_well_defined omega_word (alphabet \<A>)" using eilenberg_limit_well_defined[OF language_automaton_well_defined[OF assms(1)]] unfolding omega_language_well_defined_def by blast
    obtain omega_run where omega_run: "omega_pseudo_run_well_defined omega_run \<A> (initial_state \<A>) omega_word" using exists_unique_omega_run_for_deterministic_complete_automaton[OF assms well_def] unfolding omega_run_well_defined_def by blast
    {
      fix n
      obtain N where N: "N > n" "pre_omega_word omega_word N \<in> language_auto \<A>" using omega_word[unfolded eilenberg_limit_iff] by blast
      obtain run where run: "run_well_defined run \<A> (pre_omega_word omega_word N)" "last run \<in> accepting_states \<A>" using N(2) unfolding language_auto_def run_accepting_def by blast
      have "run_well_defined (pre_omega_run omega_run N) \<A> (pre_omega_word omega_word N)" using omega_prun_implies_pre_prun_well_defined[OF omega_run, of N] unfolding run_well_defined_def .
      hence equi: "run = pre_omega_run omega_run N" using run(1) exists_unique_run_for_deterministic_complete_automaton[OF assms pre_omega_word_well_defined[OF well_def, of N]] by blast
      have "\<exists> N > n . omega_run N \<in> accepting_states \<A>" using N(1) run(2)[unfolded pre_omega_run_last[of omega_run N, folded equi]] by blast
    }
    hence "omega_word \<in> omega_language_auto \<A>" using omega_run unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def by blast
  }
  thus "eilenberg_limit (language_auto \<A>) \<subseteq> omega_language_auto \<A>" by blast
qed

text \<open>Equivalence of the expressive power of deterministic complete Büchi automata and Eilenberg limits of regular languages\<close>
theorem omega_expressive_power_deterministic_complete_automata_eilenberg_limits:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} = image eilenberg_limit (regular_languages \<Sigma>)"
proof
  show "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} \<subseteq> image eilenberg_limit (regular_languages \<Sigma>)" using expressive_power_regular_languages_deterministic_complete_automata[OF assms, of \<Sigma>] deterministic_complete_omega_language_eilenberg_limit by blast
  {
    fix L assume "L \<in> image eilenberg_limit (regular_languages \<Sigma>)"
    then obtain L' where L': "L' \<in> regular_languages \<Sigma>" "eilenberg_limit L' = L" by blast
    then obtain \<A> :: "('s, 'a) automaton" where A: "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "alphabet \<A> = \<Sigma>" "language_auto \<A> = L'" using expressive_power_regular_languages_deterministic_complete_automata[OF assms, of \<Sigma>] by blast
    have "L \<in> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}" using A(1-3) deterministic_complete_omega_language_eilenberg_limit[OF A(1,2), unfolded L'(2)[folded A(4)]] by blast
  }
  thus "image eilenberg_limit (regular_languages \<Sigma>) \<subseteq> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}" by blast
qed




text \<open>Nondeterministic Büchi automata are strictly more expressive than deterministic Büchi automata\<close>
definition automaton_eventually_only_b :: "'a alphabet \<Rightarrow> 'a symbol \<Rightarrow> 's state \<Rightarrow> 's state \<Rightarrow> ('s, 'a) automaton" where "automaton_eventually_only_b \<Sigma> b s1 s2 = Automaton {s1, s2} \<Sigma> ({(s1, a, s1) | a . a \<in> \<Sigma>} \<union> {(s1, b, s2), (s2, b, s2)}) s1 {s2}"

proposition automaton_eventually_only_b_well_defined_nondeterministic:
  assumes "finite \<Sigma>" "b \<in> \<Sigma>" "s1 \<noteq> s2"
  shows "automaton_well_defined (automaton_eventually_only_b \<Sigma> b s1 s2) \<and> \<not> deterministic_complete_property (automaton_eventually_only_b \<Sigma> b s1 s2)"
proof -
  have well_def: "automaton_well_defined (automaton_eventually_only_b \<Sigma> b s1 s2)" using assms(1,2) unfolding automaton_well_defined_def automaton_eventually_only_b_def by auto
  have "(s1, b, s1) \<in> transitions (automaton_eventually_only_b \<Sigma> b s1 s2)" "(s1, b, s2) \<in> transitions (automaton_eventually_only_b \<Sigma> b s1 s2)" "s1 \<in> states (automaton_eventually_only_b \<Sigma> b s1 s2)" "s2 \<in> states (automaton_eventually_only_b \<Sigma> b s1 s2)" "b \<in> alphabet (automaton_eventually_only_b \<Sigma> b s1 s2)" using assms(2) unfolding automaton_eventually_only_b_def by auto
  hence "\<not> deterministic_complete_property (automaton_eventually_only_b \<Sigma> b s1 s2)" using assms(3) unfolding deterministic_complete_property_def by auto
  thus ?thesis using well_def by blast
qed

lemma automaton_eventually_only_b_accepting_finitely_many_as:
  assumes "a \<noteq> b" "s1 \<noteq> s2" "omega_word \<in> omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
  shows "finite {n . omega_word n = a}"
proof -
  obtain omega_run where omega_run: "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (automaton_eventually_only_b \<Sigma> b s1 s2)" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states (automaton_eventually_only_b \<Sigma> b s1 s2)" using assms(3) unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
  obtain N where N: "omega_run N = s2" using omega_run(2) unfolding automaton_eventually_only_b_def by auto
  have "\<forall> n . omega_run n = s2 \<longrightarrow> omega_run (Suc n) = s2" using omega_run(1) unfolding automaton_eventually_only_b_def by auto
  hence "omega_run (N + k) = s2" for k using N by (induction k) auto
  hence "\<forall> n \<ge> N . omega_run n = s2" using le_iff_add[of N] by auto
  hence "\<forall> n \<ge> N . omega_word n \<noteq> a" using omega_run(1) assms(1,2) unfolding automaton_eventually_only_b_def by auto
  hence sub: "{n . omega_word n = a} \<subseteq> {..<N}" using leI[of _ N] by blast
  show ?thesis using finite_subset[OF sub] by blast
qed

definition omega_word_a_b :: "'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a omega_word" where "omega_word_a_b a b n = (if n = 0 then a else b)"

proposition omega_word_a_b_well_defined:
  assumes "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "omega_word_well_defined (omega_word_a_b a b) \<Sigma>"
  using assms unfolding omega_word_well_defined_def omega_word_a_b_def by auto

lemma count_list_pre_omega_word_omega_word_a_b:
  assumes "a \<noteq> b" "N > 0"
  shows "count_list (pre_omega_word (omega_word_a_b a b) N) a = Suc 0"
using assms(2) proof (induction N)
  case 0 thus ?case by simp
next
  case (Suc N)
  show ?case
  proof (cases N)
    case 0 thus ?thesis unfolding pre_omega_word_def omega_word_a_b_def by simp
  next
    case (Suc k) thus ?thesis using Suc.IH count_list_append[of "pre_omega_word (omega_word_a_b a b) N" "[omega_word_a_b a b N]" a, folded pre_omega_word_Suc] assms(1) unfolding omega_word_a_b_def by auto
  qed
qed

definition concat_list_omega :: "'t list \<Rightarrow> (nat \<Rightarrow> 't) \<Rightarrow> (nat \<Rightarrow> 't)" where "concat_list_omega list f n = (if n < length list then list ! n else f (n - length list))"

lemma concat_list_omega_prefix: "pre_omega_word (concat_list_omega list f) (length list) = list"
proof -
  have equi: "map (concat_list_omega list f) [0..<length list] = map (nth list) [0..<length list]" unfolding concat_list_omega_def by auto
  show ?thesis using map_nth[of list, folded equi] unfolding pre_omega_word_def .
qed

lemma concat_list_omega_prefix_append: "pre_omega_word (concat_list_omega list f) (length list + n) = list @ pre_omega_word f n"
proof (induction n)
  case 0 show ?case using concat_list_omega_prefix[of list f] unfolding pre_omega_word_def by simp
next
  case (Suc n)
  have "pre_omega_word (concat_list_omega list f) (length list + Suc n) = pre_omega_word (concat_list_omega list f) (length list + n) @ [concat_list_omega list f (length list + n)]" using pre_omega_word_Suc[of "concat_list_omega list f" "length list + n"] by auto
  also have "... = list @ pre_omega_word f n @ [f n]" using Suc.IH unfolding concat_list_omega_def by simp
  also have "... = list @ pre_omega_word f (Suc n)" using pre_omega_word_Suc[of f n] by auto
  finally show ?case .
qed

lemma concat_list_omega_split: "concat_list_omega (pre_omega_word omega_word k) (\<lambda>n . omega_word (n + k)) = omega_word"
  unfolding concat_list_omega_def pre_omega_word_def by auto

lemma automaton_eventually_only_b_accepts_concat_omega_word_a_b:
  assumes "a \<in> \<Sigma>" "word_well_defined word \<Sigma>"
  shows "concat_list_omega word (omega_word_a_b a b) \<in> omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
proof -
  let ?\<A> = "automaton_eventually_only_b \<Sigma> b s1 s2"
  let ?omega_run = "\<lambda>(n::nat) . if n \<le> Suc (length word) then s1 else s2"
  have "?omega_run 0 = initial_state ?\<A>" "?omega_run 0 \<in> states ?\<A>" unfolding automaton_eventually_only_b_def by auto
  moreover {
    fix n
    have trans: "(?omega_run n, concat_list_omega word (omega_word_a_b a b) n, ?omega_run (Suc n)) \<in> transitions ?\<A>"
    proof (cases "n < length word")
      case True
      hence "concat_list_omega word (omega_word_a_b a b) n \<in> \<Sigma>" using assms(2) unfolding concat_list_omega_def word_well_defined_def by auto
      thus ?thesis using True unfolding concat_list_omega_def automaton_eventually_only_b_def by auto
    next
      case False
      hence "n = length word \<or> n \<ge> Suc (length word)" by force
      thus ?thesis using assms(1) unfolding concat_list_omega_def omega_word_a_b_def automaton_eventually_only_b_def by fastforce
    qed
    have "n < Suc (max n (Suc (length word)))" by force
    moreover have "?omega_run (Suc (max n (Suc (length word)))) \<in> accepting_states ?\<A>" unfolding automaton_eventually_only_b_def by simp
    ultimately have "(?omega_run n, concat_list_omega word (omega_word_a_b a b) n, ?omega_run (Suc n)) \<in> transitions ?\<A>" "\<exists> N > n . ?omega_run N \<in> accepting_states ?\<A>" using trans by blast+
  }
  ultimately have "omega_run_accepting ?omega_run ?\<A> (concat_list_omega word (omega_word_a_b a b))" unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  thus ?thesis unfolding omega_language_auto_def by blast
qed

lemma next_word_exists:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "eilenberg_limit L = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)" "word_well_defined w_i \<Sigma>" "count_list w_i a = Suc i"
  shows "\<exists> w_next u_i . w_next \<in> pre_omega_words (concat_list_omega w_i (omega_word_a_b a b)) \<inter> L \<and> count_list w_next a = Suc (Suc i) \<and> w_next = w_i @ u_i"
proof -
  obtain N where N: "N > length w_i" "pre_omega_word (concat_list_omega w_i (omega_word_a_b a b)) N \<in> L" using automaton_eventually_only_b_accepts_concat_omega_word_a_b[OF assms(1,4), of b s1 s2, folded assms(3), unfolded eilenberg_limit_iff, rule_format, of "length w_i"] by blast
  have decomp: "pre_omega_word (concat_list_omega w_i (omega_word_a_b a b)) N = w_i @ pre_omega_word (omega_word_a_b a b) (N - length w_i)" using concat_list_omega_prefix_append[of w_i "omega_word_a_b a b" "N - length w_i"] N(1) by simp
  have count: "count_list (pre_omega_word (concat_list_omega w_i (omega_word_a_b a b)) N) a = Suc (Suc i)" using count_list_append[of w_i "pre_omega_word (omega_word_a_b a b) (N - length w_i)" a, folded decomp, unfolded assms(5)] N(1) count_list_pre_omega_word_omega_word_a_b[OF assms(2), of "N - length w_i"] by simp  
  have "pre_omega_word (concat_list_omega w_i (omega_word_a_b a b)) N \<in> pre_omega_words (concat_list_omega w_i (omega_word_a_b a b)) \<inter> L" using N(2) unfolding pre_omega_words_def by blast
  thus ?thesis using decomp count by blast
qed

fun w_i_fun :: "nat \<Rightarrow> 'a alphabet \<Rightarrow> 'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a language \<Rightarrow> 'a word" where
  "w_i_fun 0 \<Sigma> a b L = (SOME w0 . w0 \<in> L \<and> count_list w0 a = Suc 0)" |
  "w_i_fun (Suc i) \<Sigma> a b L = (SOME w_next . w_next \<in> pre_omega_words (concat_list_omega (w_i_fun i \<Sigma> a b L) (omega_word_a_b a b)) \<inter> L \<and> count_list w_next a = Suc (Suc i) \<and> (\<exists> u_i . w_next = (w_i_fun i \<Sigma> a b L) @ u_i))"

lemma w_i_fun_properties:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "language_well_defined L \<Sigma>" "eilenberg_limit L = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
  shows "w_i_fun i \<Sigma> a b L \<in> L \<and> count_list (w_i_fun i \<Sigma> a b L) a = Suc i"
proof (induction i)
  case 0
  have acc: "omega_word_a_b a b \<in> omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)" using automaton_eventually_only_b_accepts_concat_omega_word_a_b[OF assms(1), of "[]" b s1 s2] unfolding concat_list_omega_def word_well_defined_def by simp
  obtain N where N: "N > 0" "pre_omega_word (omega_word_a_b a b) N \<in> L" using acc[folded assms(4), unfolded eilenberg_limit_iff, rule_format, of 0] by blast
  hence existence: "\<exists> w0 . w0 \<in> L \<and> count_list w0 a = Suc 0" using N(2) count_list_pre_omega_word_omega_word_a_b[OF assms(2) N(1)] by blast
  show ?case using someI_ex[OF existence] by auto
next
  case (Suc i)
  let ?w_i = "w_i_fun i \<Sigma> a b L"
  let ?pre_omega_words = "pre_omega_words (concat_list_omega ?w_i (omega_word_a_b a b))"
  have word_well_def: "word_well_defined ?w_i \<Sigma>" using Suc assms(3) unfolding language_well_defined_def by blast
  have existence: "\<exists> w_next . w_next \<in> ?pre_omega_words \<inter> L \<and> count_list w_next a = Suc (Suc i) \<and> (\<exists> u_i . w_next = ?w_i @ u_i)" using next_word_exists[OF assms(1,2,4) word_well_def, of i] Suc.IH by blast
  show ?case using someI_ex[OF existence] by auto
qed

proposition w_i_fun_well_defined:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "language_well_defined L \<Sigma>" "eilenberg_limit L = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
  shows "word_well_defined (w_i_fun i \<Sigma> a b L) \<Sigma>"
  using w_i_fun_properties[OF assms, of i, THEN conjunct1] assms(3) unfolding language_well_defined_def by blast

lemma w_i_fun_prefix:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "language_well_defined L \<Sigma>" "eilenberg_limit L = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)" "i \<le> j"
  shows "w_i_fun i \<Sigma> a b L = take (length (w_i_fun i \<Sigma> a b L)) (w_i_fun j \<Sigma> a b L)"
using assms(5) proof (induction j)
  case 0 thus ?case by auto
next
  case (Suc j)
  thus ?case
  proof (cases "i \<le> j")
    case True
    have len: "length (w_i_fun i \<Sigma> a b L) \<le> length (w_i_fun j \<Sigma> a b L)" using Suc.IH[OF True] min.cobounded1[of "length (w_i_fun j \<Sigma> a b L)" "length (w_i_fun i \<Sigma> a b L)", folded length_take] by auto
    have props: "word_well_defined (w_i_fun j \<Sigma> a b L) \<Sigma>" "count_list (w_i_fun j \<Sigma> a b L) a = Suc j" using w_i_fun_properties[OF assms(1-4), of j] assms(3) unfolding language_well_defined_def by blast+
    have existence: "\<exists> w_next . w_next \<in> pre_omega_words (concat_list_omega (w_i_fun j \<Sigma> a b L) (omega_word_a_b a b)) \<inter> L \<and> count_list w_next a = Suc (Suc j) \<and> (\<exists> u . w_next = w_i_fun j \<Sigma> a b L @ u)" using next_word_exists[OF assms(1,2,4) props] by blast
    have "\<exists> u . w_i_fun (Suc j) \<Sigma> a b L = w_i_fun j \<Sigma> a b L @ u" using someI_ex[OF existence] by simp
    thus ?thesis using Suc.IH[OF True] len by force
  next
    case False
    hence "i = Suc j" using Suc.prems by force
    thus ?thesis by force
  qed
qed

definition limit_word :: "'a alphabet \<Rightarrow> 'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a language \<Rightarrow> 'a omega_word" where "limit_word \<Sigma> a b L = (SOME omega_word . \<forall> i . pre_omega_word omega_word (length (w_i_fun i \<Sigma> a b L)) = w_i_fun i \<Sigma> a b L)"

lemma limit_word_prefix_eq_w_i:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "language_well_defined L \<Sigma>" "eilenberg_limit L = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
  shows "pre_omega_word (limit_word \<Sigma> a b L) (length (w_i_fun i \<Sigma> a b L)) = w_i_fun i \<Sigma> a b L"
proof -
  have prefixes: "\<forall> i j . i \<le> j \<longrightarrow> (\<exists> word . w_i_fun j \<Sigma> a b L = w_i_fun i \<Sigma> a b L @ word)" using append_take_drop_id[of "length (w_i_fun _ \<Sigma> a b L)" "w_i_fun _ \<Sigma> a b L"] w_i_fun_prefix[OF assms] by metis
  have unbounded: "\<forall> n . \<exists> i . n < length (w_i_fun i \<Sigma> a b L)" using count_le_length[of "w_i_fun _ \<Sigma> a b L" a, unfolded w_i_fun_properties[OF assms, THEN conjunct2]] unfolding Suc_le_eq by blast
  show ?thesis using someI_ex[OF increasing_word_prefixes_define_omega_word[OF prefixes unbounded]] unfolding limit_word_def by blast
qed

proposition limit_word_well_defined:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "language_well_defined L \<Sigma>" "eilenberg_limit L = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
  shows "omega_word_well_defined (limit_word \<Sigma> a b L) \<Sigma>"
proof -
  have bound: "\<forall> n . n < length (w_i_fun n \<Sigma> a b L)" using count_le_length[of "w_i_fun _ \<Sigma> a b L" a, unfolded w_i_fun_properties[OF assms, THEN conjunct2]] unfolding Suc_le_eq by simp
  have "\<forall> n . limit_word \<Sigma> a b L n \<in> \<Sigma>" using nth_mem[OF bound[rule_format], unfolded pre_omega_word_nth[OF bound[rule_format], of "limit_word \<Sigma> a b L", unfolded limit_word_prefix_eq_w_i[OF assms]]] w_i_fun_well_defined[OF assms] unfolding word_well_defined_def by blast
  thus ?thesis unfolding omega_word_well_defined_def by blast
qed

lemma limit_word_in_eilenberg_limit:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "language_well_defined L \<Sigma>" "eilenberg_limit L = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
  shows "limit_word \<Sigma> a b L \<in> eilenberg_limit L"
proof -
  {
    fix i j assume "w_i_fun i \<Sigma> a b L = w_i_fun j \<Sigma> a b L"
    hence "i = j" using w_i_fun_properties[OF assms, of i, THEN conjunct2] w_i_fun_properties[OF assms, of j, THEN conjunct2] by presburger
  }
  hence inj: "inj (\<lambda>i . w_i_fun i \<Sigma> a b L)" using injI[of "\<lambda>i . w_i_fun i \<Sigma> a b L"] by blast
  have inf: "infinite (range (\<lambda>i . w_i_fun i \<Sigma> a b L))" using finite_image_iff[OF inj] by blast
  {
   fix word assume "word \<in> range (\<lambda>i . w_i_fun i \<Sigma> a b L)"
   then obtain i where i: "word = w_i_fun i \<Sigma> a b L" by blast
   hence "word = pre_omega_word (limit_word \<Sigma> a b L) (length (w_i_fun i \<Sigma> a b L))" using limit_word_prefix_eq_w_i[OF assms, of i] by simp
   hence "word \<in> pre_omega_words (limit_word \<Sigma> a b L) \<inter> L" using w_i_fun_properties[OF assms, of i, folded i, THEN conjunct1] unfolding pre_omega_words_def by blast
  }
  hence sub: "range (\<lambda>i . w_i_fun i \<Sigma> a b L) \<subseteq> pre_omega_words (limit_word \<Sigma> a b L) \<inter> L" by blast
  show ?thesis using inf finite_subset[OF sub] unfolding eilenberg_limit_def by blast
qed

lemma limit_word_not_in_omega_language:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "language_well_defined L \<Sigma>" "eilenberg_limit L = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)" "s1 \<noteq> s2"
  shows "limit_word \<Sigma> a b L \<notin> omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
proof
  assume assm: "limit_word \<Sigma> a b L \<in> omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
  {
    fix i
    let ?word = "w_i_fun i \<Sigma> a b L"
    have a_in: "a \<in> set (drop i ?word)"
    proof (rule ccontr)
      assume "a \<notin> set (drop i ?word)"
      hence count0: "count_list (drop i ?word) a = 0" by (induction "drop i ?word") auto
      have "count_list ?word a = count_list (take i ?word) a" using count_list_append[of "take i ?word" "drop i ?word" a, unfolded count0] by force
      moreover have "count_list (take i ?word) a \<le> i" using count_le_length[of "take i ?word" a] by auto
      ultimately show False using w_i_fun_properties[OF assms(1-4), of i, THEN conjunct2] by simp
    qed
    obtain k where k: "k < length (drop i ?word)" "drop i ?word ! k = a" using a_in[unfolded in_set_conv_nth] by blast
    hence props: "i + k < length ?word" "?word ! (i + k) = a" by auto
    have "\<exists> n \<ge> i . limit_word \<Sigma> a b L n = a" using pre_omega_word_nth[OF props(1), of "limit_word \<Sigma> a b L", unfolded limit_word_prefix_eq_w_i[OF assms(1-4), of i], unfolded props(2), symmetric] le_add1[of i k] by blast
  }
  hence "infinite {n . limit_word \<Sigma> a b L n = a}" using Suc_le_eq unfolding infinite_nat_iff_unbounded by blast
  thus False using automaton_eventually_only_b_accepting_finitely_many_as[OF assms(2,5) assm] by blast
qed

proposition no_deterministic_complete_automaton_for_eventually_only_b:
  assumes "a \<in> \<Sigma>" "a \<noteq> b" "s1 \<noteq> s2"
  shows "\<nexists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)"
proof (rule ccontr)
  assume "\<not> (\<nexists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2))"
  then obtain \<A> :: "('s, 'a) automaton" where A: "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "alphabet \<A> = \<Sigma>" "omega_language_auto \<A> = omega_language_auto (automaton_eventually_only_b \<Sigma> b s1 s2)" by blast
  show False using deterministic_complete_omega_language_eilenberg_limit[OF A(1,2), unfolded A(4)] limit_word_in_eilenberg_limit[OF assms(1,2) language_automaton_well_defined[OF A(1), unfolded A(3)] deterministic_complete_omega_language_eilenberg_limit[OF A(1,2), unfolded A(4), symmetric]] limit_word_not_in_omega_language[OF assms(1,2) language_automaton_well_defined[OF A(1), unfolded A(3)] deterministic_complete_omega_language_eilenberg_limit[OF A(1,2), unfolded A(4), symmetric] assms(3)] by blast
qed

theorem omega_existence_nondeterministic_automaton_not_determinizable:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" "infinite (UNIV :: 's states)"
  shows "\<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> (\<nexists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = \<Sigma> \<and> omega_language_auto \<A>' = omega_language_auto \<A>)"
proof -
  obtain s1 :: "'s state" where "s1 \<in> UNIV" by blast
  obtain s2 :: "'s state" where states: "s1 \<noteq> s2" using infinite_imp_nonempty[OF infinite_remove[OF assms(5), of s1], folded ex_in_conv] by fast
  have "automaton_well_defined (automaton_eventually_only_b \<Sigma> b s1 s2)" using automaton_eventually_only_b_well_defined_nondeterministic[OF assms(1,3) states] by blast
  moreover have "alphabet (automaton_eventually_only_b \<Sigma> b s1 s2) = \<Sigma>" unfolding automaton_eventually_only_b_def by simp
  ultimately show ?thesis using no_deterministic_complete_automaton_for_eventually_only_b[OF assms(2,4) states] by blast
qed

lemma alphabet_card_ge_two_obtain_symbols:
  assumes "2 \<le> card \<Sigma>"
  obtains a b where "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b"
proof -
  obtain a where a: "a \<in> \<Sigma>" using assms by fastforce
  hence "0 < card (\<Sigma> - {a})" using assms by simp
  hence "\<Sigma> - {a} \<noteq> {}" by force
  then obtain b where b: "b \<in> \<Sigma>" "a \<noteq> b" by blast
  have fin: "finite \<Sigma>" using assms le_0_eq[of "card \<Sigma>"] by fastforce
  show thesis using that[OF fin a b] .
qed

theorem omega_expressive_power_deterministic_complete_strictly_less:
  assumes "2 \<le> card \<Sigma>" "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} \<subset> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
proof -
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  obtain \<A> :: "('s, 'a) automaton" where A: "automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> (\<nexists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> deterministic_complete_property \<A>' \<and> alphabet \<A>' = \<Sigma> \<and> omega_language_auto \<A>' = omega_language_auto \<A>)" using omega_existence_nondeterministic_automaton_not_determinizable[OF var assms(2)] by blast
  thus ?thesis by blast
qed

text \<open>Expressive power over alphabets of size at most one\<close>
lemma empty_alphabet_imp_deterministic_complete:
  assumes "alphabet \<A> = {}"
  shows "deterministic_complete_property \<A>"
  using assms unfolding deterministic_complete_property_def by auto

theorem omega_expressive_power_deterministic_complete_empty_alphabet: "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = {} \<and> omega_language_auto \<A> = L} = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = {} \<and> omega_language_auto \<A> = L}"
  using empty_alphabet_imp_deterministic_complete by blast

definition automaton_singleton_empty :: "'a alphabet \<Rightarrow> 'a symbol \<Rightarrow> 's state \<Rightarrow> ('s, 'a) automaton" where "automaton_singleton_empty \<Sigma> a s = Automaton {s} \<Sigma> {(s, a, s)} s {}"

definition automaton_singleton_full :: "'a alphabet \<Rightarrow> 'a symbol \<Rightarrow> 's state \<Rightarrow> ('s, 'a) automaton" where "automaton_singleton_full \<Sigma> a s = Automaton {s} \<Sigma> {(s, a, s)} s {s}"

proposition automata_singleton_correctness:
  assumes "\<Sigma> = {a}"
  shows "automaton_well_defined (automaton_singleton_empty \<Sigma> a s) \<and> deterministic_complete_property (automaton_singleton_empty \<Sigma> a s) \<and> alphabet (automaton_singleton_empty \<Sigma> a s) = \<Sigma> \<and> omega_language_auto (automaton_singleton_empty \<Sigma> a s) = {} \<and> automaton_well_defined (automaton_singleton_full \<Sigma> a s) \<and> deterministic_complete_property (automaton_singleton_full \<Sigma> a s) \<and> alphabet (automaton_singleton_full \<Sigma> a s) = \<Sigma> \<and> omega_language_auto (automaton_singleton_full \<Sigma> a s) = {\<lambda>n . a}"
proof -
  let ?\<A>1 = "automaton_singleton_empty \<Sigma> a s"
  let ?\<A>2 = "automaton_singleton_full \<Sigma> a s"
  have props: "automaton_well_defined ?\<A>1" "deterministic_complete_property ?\<A>1" "alphabet ?\<A>1 = \<Sigma>" "automaton_well_defined ?\<A>2" "deterministic_complete_property ?\<A>2" "alphabet ?\<A>2 = \<Sigma>" using assms unfolding automaton_well_defined_def deterministic_complete_property_def automaton_singleton_empty_def automaton_singleton_full_def by force+
  have empty: "omega_language_auto ?\<A>1 = {}" using no_accepting_states_implies_empty_omega_language[of ?\<A>1] unfolding automaton_singleton_empty_def by auto
  have well_def: "omega_run_well_defined (\<lambda>n . s) ?\<A>2 (\<lambda>n . a)" unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def automaton_singleton_full_def by simp
  have "\<forall> n :: nat . \<exists> N > n . (\<lambda>n . s) N \<in> accepting_states ?\<A>2" using exI[of _ "Suc _"] unfolding automaton_singleton_full_def by auto
  hence "(\<lambda>n . a) \<in> omega_language_auto ?\<A>2" using well_def unfolding omega_language_auto_def omega_run_accepting_def by blast
  hence "omega_language_auto ?\<A>2 = {\<lambda>n . a}" using omega_language_automaton_well_defined[OF props(4), unfolded props(6), unfolded assms omega_language_well_defined_singleton_alphabet_iff] assms by force
  thus ?thesis using props empty by blast
qed

theorem omega_expressive_power_deterministic_complete_singleton_alphabet:
  assumes "card \<Sigma> = 1"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
proof
  show "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} \<subseteq> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}" by blast
  obtain a where Sigma: "\<Sigma> = {a}" using card_1_singletonE[OF assms] .
  obtain s :: "'s state" where "s \<in> UNIV" by blast
  {
    fix L assume "L \<in> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
    then obtain \<A> :: "('s, 'a) automaton" where A: "automaton_well_defined \<A>" "alphabet \<A> = \<Sigma>" "omega_language_auto \<A> = L" by blast
    have "L \<in> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}" using omega_language_singleton_cases[OF A(1) A(2)[unfolded Sigma], unfolded A(3)] automata_singleton_correctness[OF Sigma, of s] by blast
  }
  thus "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} \<subseteq> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}" by blast
qed

theorem omega_expressive_power_deterministic_complete_vs_nondeterministic:
  assumes "infinite (UNIV :: 's states)"
  shows "if card \<Sigma> \<le> 1 then {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} else {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} \<subset> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
proof -
  consider "card \<Sigma> = 0 \<and> finite \<Sigma>" | "card \<Sigma> = 0 \<and> infinite \<Sigma>" | "card \<Sigma> = 1" | "2 \<le> card \<Sigma>" by fastforce
  thus ?thesis
  proof cases
    case 1 thus ?thesis using omega_expressive_power_deterministic_complete_empty_alphabet by force
  next
    case 2
    hence "\<nexists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma>" unfolding automaton_well_defined_def by fast
    moreover have "card \<Sigma> \<le> 1" using 2 by simp
    ultimately show ?thesis by auto
  next
    case 3 thus ?thesis using omega_expressive_power_deterministic_complete_singleton_alphabet[of \<Sigma>] by force
  next
    case 4 thus ?thesis using omega_expressive_power_deterministic_complete_strictly_less[OF _ assms, of \<Sigma>] by auto
  qed
qed

end