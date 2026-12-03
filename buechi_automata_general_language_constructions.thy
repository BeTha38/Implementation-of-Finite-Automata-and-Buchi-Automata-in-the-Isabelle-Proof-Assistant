theory buechi_automata_general_language_constructions

imports buechi_automata_expressive_power_constructions

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Omega-language equivalence of the sigma-star automaton\<close>
theorem sigma_star_automaton_omega_language_correctness: "omega_language_auto (sigma_star_automaton \<Sigma> s) = sigma_omega \<Sigma>"
proof
  {
    fix omega_word assume "omega_word \<in> omega_language_auto (sigma_star_automaton \<Sigma> s)"
    then obtain omega_run where "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (sigma_star_automaton \<Sigma> s)" unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
    hence "\<forall> n . omega_word n \<in> \<Sigma>" unfolding sigma_star_automaton_def by auto
    hence "omega_word \<in> sigma_omega \<Sigma>" unfolding sigma_omega_def omega_word_well_defined_def by blast
  }
  thus "omega_language_auto (sigma_star_automaton \<Sigma> s) \<subseteq> sigma_omega \<Sigma>" by blast
  {
    fix omega_word assume assm: "omega_word \<in> sigma_omega \<Sigma>"
    let ?omega_run = "\<lambda>(n::nat) . s"
    have init: "?omega_run 0 = initial_state (sigma_star_automaton \<Sigma> s)" "?omega_run 0 \<in> states (sigma_star_automaton \<Sigma> s)" unfolding sigma_star_automaton_def by auto
    moreover {
      fix n
      have "omega_word n \<in> \<Sigma>" using assm unfolding sigma_omega_def omega_word_well_defined_def by blast
      hence trans: "(?omega_run n, omega_word n, ?omega_run (Suc n)) \<in> transitions (sigma_star_automaton \<Sigma> s)" unfolding sigma_star_automaton_def by auto
      have "Suc n > n \<and> ?omega_run (Suc n) \<in> accepting_states (sigma_star_automaton \<Sigma> s)" unfolding sigma_star_automaton_def by simp
      hence "(?omega_run n, omega_word n, ?omega_run (Suc n)) \<in> transitions (sigma_star_automaton \<Sigma> s)" "\<exists> N > n . ?omega_run N \<in> accepting_states (sigma_star_automaton \<Sigma> s)" using trans by blast+
    }
    ultimately have "omega_run_accepting ?omega_run (sigma_star_automaton \<Sigma> s) omega_word" unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
    hence "omega_word \<in> omega_language_auto (sigma_star_automaton \<Sigma> s)" unfolding omega_language_auto_def by blast
  }
  thus "sigma_omega \<Sigma> \<subseteq> omega_language_auto (sigma_star_automaton \<Sigma> s)" by blast
qed

text \<open>Correctness of the sigma-star automaton for omega-languages\<close>
theorem sigma_star_automaton_omega_correctness:
  assumes "finite \<Sigma>"
  shows "automaton_well_defined (sigma_star_automaton \<Sigma> s) \<and> alphabet (sigma_star_automaton \<Sigma> s) = \<Sigma> \<and> omega_language_auto (sigma_star_automaton \<Sigma> s) = sigma_omega \<Sigma>"
  using sigma_star_automaton_well_defined[OF assms, of s] sigma_star_automaton_alphabet[of \<Sigma> s] sigma_star_automaton_omega_language_correctness[of \<Sigma> s] by blast

theorem existence_sigma_star_omega_automaton_same_type:
  assumes "finite \<Sigma>"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = sigma_omega \<Sigma>"
  using sigma_star_automaton_omega_correctness[OF assms] by fast




text \<open>Union of Büchi automata using multi-initial automata\<close>
lemma union_automaton_multi_omega_language_left1:
  assumes "automaton_well_defined \<A>1"
  shows "omega_language_auto \<A>1 \<subseteq> omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2)"
proof
  fix omega_word assume "omega_word \<in> omega_language_auto \<A>1"
  hence "omega_word \<in> omega_language_auto (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)" using cross_renaming_iso_automaton_omega_language_correctness_soft[OF assms, of 1] by blast
  then obtain omega_run where "omega_run_well_defined omega_run (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)" unfolding omega_language_auto_def omega_run_accepting_def by blast
  hence "omega_run_well_defined_multi omega_run (union_automaton_multi \<A>1 \<A>2) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states_multi (union_automaton_multi \<A>1 \<A>2)" unfolding omega_run_well_defined_def omega_run_well_defined_multi_def omega_pseudo_run_well_defined_def omega_pseudo_run_well_defined_multi_def union_automaton_multi_def union_automaton_multi_helper_def by auto
  thus "omega_word \<in> omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2)" unfolding omega_language_auto_multi_def omega_run_accepting_multi_def by blast
qed

lemma union_automaton_multi_omega_language_left2:
  assumes "automaton_well_defined \<A>2"
  shows "omega_language_auto \<A>2 \<subseteq> omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2)"
proof
  fix omega_word assume "omega_word \<in> omega_language_auto \<A>2"
  hence "omega_word \<in> omega_language_auto (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)" using cross_renaming_iso_automaton_omega_language_correctness_soft[OF assms, of 2] by blast
  then obtain omega_run where "omega_run_well_defined omega_run (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)" unfolding omega_language_auto_def omega_run_accepting_def by blast
  hence "omega_run_well_defined_multi omega_run (union_automaton_multi \<A>1 \<A>2) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states_multi (union_automaton_multi \<A>1 \<A>2)" unfolding omega_run_well_defined_def omega_run_well_defined_multi_def omega_pseudo_run_well_defined_def omega_pseudo_run_well_defined_multi_def union_automaton_multi_def union_automaton_multi_helper_def by auto
  thus "omega_word \<in> omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2)" unfolding omega_language_auto_multi_def omega_run_accepting_multi_def by blast
qed

theorem union_automaton_multi_omega_language_left:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "omega_language_auto \<A>1 \<union> omega_language_auto \<A>2 \<subseteq> omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2)"
  using union_automaton_multi_omega_language_left1[OF assms(1), of \<A>2] union_automaton_multi_omega_language_left2[OF assms(2), of \<A>1] by auto

lemma union_automaton_multi_helper_omega_pseudo_run_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "states \<A>1 \<inter> states \<A>2 = {}" "omega_pseudo_run_well_defined_multi omega_run (union_automaton_multi_helper \<A>1 \<A>2) s omega_word" "s \<in> states \<A>1"
  shows "omega_pseudo_run_well_defined omega_run \<A>1 s omega_word"
proof -
  have props: "omega_run 0 = s" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>1 \<union> transitions \<A>2" using assms(4) unfolding omega_pseudo_run_well_defined_multi_def union_automaton_multi_helper_def by simp+
  {
    fix n
    have "omega_run n \<in> states \<A>1"
    proof (induction n)
      case 0 show ?case using props(1) assms(5) by simp
    next
      case (Suc n)
      have "omega_run n \<notin> states \<A>2" using Suc.IH assms(3) by blast
      hence in_trans: "(omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>1" using props(2)[rule_format, of n] transition_components_well_defined[OF assms(2), of "omega_run n" "omega_word n" "omega_run (Suc n)"] by blast
      show ?case using transition_components_well_defined[OF assms(1) in_trans, THEN conjunct2, THEN conjunct2] .
    qed
  }
  hence "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>1" using assms(3) props(2) transition_components_well_defined[OF assms(2)] by blast
  thus ?thesis using props(1) assms(5) unfolding omega_pseudo_run_well_defined_def by auto
qed

lemma union_automaton_multi_omega_pseudo_run_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "omega_pseudo_run_well_defined_multi omega_run (union_automaton_multi \<A>1 \<A>2) s omega_word"
  shows "omega_pseudo_run_well_defined omega_run (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) s omega_word \<or> omega_pseudo_run_well_defined omega_run (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) s omega_word"
proof -
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  have "s \<in> states ?\<A>1 \<union> states ?\<A>2" using assms(3) unfolding omega_pseudo_run_well_defined_multi_def union_automaton_multi_def union_automaton_multi_helper_def by auto
  thus ?thesis
  proof
    assume assm: "s \<in> states ?\<A>1"
    show ?thesis using union_automaton_multi_helper_omega_pseudo_run_right[OF cross_renaming_iso_automaton_well_defined[OF assms(1)] cross_renaming_iso_automaton_well_defined[OF assms(2)] cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] assms(3)[unfolded union_automaton_multi_def] assm] by blast
  next
    assume assm: "s \<in> states ?\<A>2"
    have disj: "states ?\<A>2 \<inter> states ?\<A>1 = {}" using cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] by blast
    have "union_automaton_multi_helper ?\<A>1 ?\<A>2 = union_automaton_multi_helper ?\<A>2 ?\<A>1" unfolding union_automaton_multi_helper_def by blast
    hence prun: "omega_pseudo_run_well_defined_multi omega_run (union_automaton_multi_helper ?\<A>2 ?\<A>1) s omega_word" using assms(3) unfolding union_automaton_multi_def by simp
    show ?thesis using union_automaton_multi_helper_omega_pseudo_run_right[OF cross_renaming_iso_automaton_well_defined[OF assms(2)] cross_renaming_iso_automaton_well_defined[OF assms(1)] disj prun assm] by blast
  qed
qed

lemma union_automaton_multi_omega_run_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "omega_run_well_defined_multi omega_run (union_automaton_multi \<A>1 \<A>2) omega_word"
  shows "omega_run_well_defined omega_run (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) omega_word \<or> omega_run_well_defined omega_run (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) omega_word"
proof -
  have prun: "omega_pseudo_run_well_defined_multi omega_run (union_automaton_multi \<A>1 \<A>2) (omega_run 0) omega_word" "omega_run 0 = initial_state (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) \<or> omega_run 0 = initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)" using assms(3) unfolding omega_run_well_defined_multi_def union_automaton_multi_def union_automaton_multi_helper_def by auto
  show ?thesis
  proof (cases "omega_pseudo_run_well_defined omega_run (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) (omega_run 0) omega_word")
    case True
    hence "omega_run 0 \<in> states (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)" unfolding omega_pseudo_run_well_defined_def by blast
    hence "omega_run 0 = initial_state (type_encode_automaton \<A>1 (cross_renaming_iso 1) id)" using prun(2) cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] unfolding automaton_well_defined_def by fastforce
    thus ?thesis using True unfolding omega_run_well_defined_def by simp
  next
    case False
    hence prun2: "omega_pseudo_run_well_defined omega_run (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) (omega_run 0) omega_word" using union_automaton_multi_omega_pseudo_run_right[OF assms(1,2) prun(1)] by blast
    hence "omega_run 0 \<in> states (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)" unfolding omega_pseudo_run_well_defined_def by blast
    hence "omega_run 0 = initial_state (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)" using prun(2) cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] unfolding automaton_well_defined_def by fastforce
    thus ?thesis using prun2 unfolding omega_run_well_defined_def by simp
  qed
qed

theorem union_automaton_multi_omega_language_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2) \<subseteq> omega_language_auto \<A>1 \<union> omega_language_auto \<A>2"
proof
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  fix omega_word assume "omega_word \<in> omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2)"
  then obtain omega_run where omega_run: "omega_run_well_defined_multi omega_run (union_automaton_multi \<A>1 \<A>2) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states_multi (union_automaton_multi \<A>1 \<A>2)" unfolding omega_language_auto_multi_def omega_run_accepting_multi_def by blast
  have acc: "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states ?\<A>1 \<union> accepting_states ?\<A>2" using omega_run(2) unfolding union_automaton_multi_def union_automaton_multi_helper_def by auto
  show "omega_word \<in> omega_language_auto \<A>1 \<union> omega_language_auto \<A>2"
  proof (cases "omega_run_well_defined omega_run ?\<A>1 omega_word")
    case True
    have "\<forall> n . omega_run n \<notin> accepting_states ?\<A>2" using well_def_implies_omega_prun_states[OF cross_renaming_iso_automaton_well_defined[OF assms(1)] True[unfolded omega_run_well_defined_def]] cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] unfolding automaton_well_defined_def by blast
    hence "omega_word \<in> omega_language_auto ?\<A>1" using acc True unfolding omega_language_auto_def omega_run_accepting_def by auto
    thus ?thesis using cross_renaming_iso_automaton_omega_language_correctness_soft[OF assms(1), of 1] by blast
  next
    case False
    hence omega_run2: "omega_run_well_defined omega_run ?\<A>2 omega_word" using union_automaton_multi_omega_run_right[OF assms omega_run(1)] by blast
    have "\<forall> n . omega_run n \<notin> accepting_states ?\<A>1" using well_def_implies_omega_prun_states[OF cross_renaming_iso_automaton_well_defined[OF assms(2)] omega_run2[unfolded omega_run_well_defined_def]] cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] unfolding automaton_well_defined_def by blast
    hence "omega_word \<in> omega_language_auto ?\<A>2" using acc omega_run2 unfolding omega_language_auto_def omega_run_accepting_def by auto
    thus ?thesis using cross_renaming_iso_automaton_omega_language_correctness_soft[OF assms(2), of 2] by blast
  qed
qed

text \<open>Omega-language equivalence of the union automaton with multiple initial states\<close>
theorem union_automaton_multi_omega_language_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2) = omega_language_auto \<A>1 \<union> omega_language_auto \<A>2"
  using union_automaton_multi_omega_language_left[OF assms] union_automaton_multi_omega_language_right[OF assms] by blast

text \<open>Correctness of the union automaton construction with multiple initial states\<close>
theorem union_automaton_multi_omega_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined_multi (union_automaton_multi \<A>1 \<A>2) \<and> alphabet_multi (union_automaton_multi \<A>1 \<A>2) = alphabet \<A>1 \<union> alphabet \<A>2 \<and> omega_language_auto_multi (union_automaton_multi \<A>1 \<A>2) = omega_language_auto \<A>1 \<union> omega_language_auto \<A>2"
  using union_automaton_multi_well_defined[OF assms] union_automaton_multi_alphabet[of \<A>1 \<A>2] union_automaton_multi_omega_language_correctness[OF assms] by blast

theorem existence_union_omega_automaton_from_multi_same_type:
  assumes "automaton_well_defined (\<A>1 :: ('t, 'a) automaton)" "automaton_well_defined (\<A>2 :: ('r, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = alphabet \<A>1 \<union> alphabet \<A>2 \<and> omega_language_auto \<A> = omega_language_auto \<A>1 \<union> omega_language_auto \<A>2"
proof -
  obtain \<A>1' :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1'" "alphabet \<A>1' = alphabet \<A>1" "omega_language_auto \<A>1' = omega_language_auto \<A>1" using existence_soft_iso_automaton_omega_language[OF assms(1,3)] by blast
  obtain \<A>2' :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2'" "alphabet \<A>2' = alphabet \<A>2" "omega_language_auto \<A>2' = omega_language_auto \<A>2" using existence_soft_iso_automaton_omega_language[OF assms(2,3)] by blast
  have props: "automaton_well_defined (multi_initial_to_automaton (union_automaton_multi \<A>1' \<A>2'))" "alphabet (multi_initial_to_automaton (union_automaton_multi \<A>1' \<A>2')) = alphabet \<A>1 \<union> alphabet \<A>2" "omega_language_auto (multi_initial_to_automaton (union_automaton_multi \<A>1' \<A>2')) = omega_language_auto \<A>1 \<union> omega_language_auto \<A>2" using multi_initial_to_automaton_omega_correctness[OF union_automaton_multi_well_defined[OF A1(1) A2(1)]] union_automaton_multi_omega_correctness[OF A1(1) A2(1)] A1(2,3) A2(2,3) by auto
  thus ?thesis using existence_soft_iso_automaton_omega_language[OF props(1) assms(3)] by auto
qed




text \<open>Product automaton for omega-language intersection\<close>
fun intersection_omega_next_phase :: "('s, 'a) automaton \<Rightarrow> ('t, 'a) automaton \<Rightarrow> nat \<Rightarrow> 's state \<Rightarrow> 't state \<Rightarrow> nat" where
  "intersection_omega_next_phase \<A>1 \<A>2 0 s t = (if s \<in> accepting_states \<A>1 then Suc 0 else 0)" |
  "intersection_omega_next_phase \<A>1 \<A>2 (Suc 0) s t = (if t \<in> accepting_states \<A>2 then Suc (Suc 0) else Suc 0)" |
  "intersection_omega_next_phase \<A>1 \<A>2 (Suc (Suc n)) s t = 0"

lemma intersection_omega_next_phase_range: "intersection_omega_next_phase \<A>1 \<A>2 n s t \<in> {0, Suc 0, Suc (Suc 0)}"
proof (cases n)
  case 0 thus ?thesis by simp
next
  case (Suc m) thus ?thesis by (cases m) auto
qed

definition intersection_omega_automaton :: "('s, 'a) automaton \<Rightarrow> ('t, 'a) automaton \<Rightarrow> (('s \<times> 't \<times> nat), 'a) automaton" where
  "intersection_omega_automaton \<A>1 \<A>2 = Automaton
    {(s, t, n) . s \<in> states \<A>1 \<and> t \<in> states \<A>2 \<and> n \<in> {0, Suc 0, Suc (Suc 0)}}
    (alphabet \<A>1 \<inter> alphabet \<A>2)
    {((s1, t1, n), a, (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 n s2 t2)) | s1 t1 n a s2 t2 . (s1, a, s2) \<in> transitions \<A>1 \<and> (t1, a, t2) \<in> transitions \<A>2 \<and> n \<in> {0, Suc 0, Suc (Suc 0)}}
    (initial_state \<A>1, initial_state \<A>2, 0)
    {(s, t, Suc (Suc 0)) | s t . s \<in> states \<A>1 \<and> t \<in> states \<A>2}"

lemma intersection_omega_automaton_alphabet: "alphabet (intersection_omega_automaton \<A>1 \<A>2) = alphabet \<A>1 \<inter> alphabet \<A>2"
  unfolding intersection_omega_automaton_def by simp

proposition intersection_omega_automaton_well_defined:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined (intersection_omega_automaton \<A>1 \<A>2)"
proof -
  let ?\<A> = "intersection_omega_automaton \<A>1 \<A>2"
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding intersection_omega_automaton_def automaton_well_defined_def by auto
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    hence "(s, a, s') \<in> {((s1, t1, n), a, (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 n s2 t2)) |  s1 t1 n a s2 t2 . (s1, a, s2) \<in> transitions \<A>1 \<and> (t1, a, t2) \<in> transitions \<A>2 \<and> n \<in> {0, Suc 0, Suc (Suc 0)}}" unfolding intersection_omega_automaton_def by simp
    then obtain s1 t1 n s2 t2 where trans: "s = (s1, t1, n)" "s' = (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 n s2 t2)" "(s1, a, s2) \<in> transitions \<A>1" "(t1, a, t2) \<in> transitions \<A>2" "n \<in> {0, Suc 0, Suc (Suc 0)}" by blast
    have states: "s1 \<in> states \<A>1" "s2 \<in> states \<A>1" "t1 \<in> states \<A>2" "t2 \<in> states \<A>2" "a \<in> alphabet \<A>1" "a \<in> alphabet \<A>2" using transition_components_well_defined[OF assms(1) trans(3)] transition_components_well_defined[OF assms(2) trans(4)] by auto
    hence "s \<in> states ?\<A>" "a \<in> alphabet ?\<A>" "s' \<in> states ?\<A>" using trans(1,2,5) intersection_omega_next_phase_range[of \<A>1 \<A>2 n s2 t2] unfolding intersection_omega_automaton_def by force+
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

text \<open>Projection of omega-runs of the intersection automaton\<close>
lemma intersection_omega_automaton_run_right:
  assumes "omega_run_well_defined omega_run (intersection_omega_automaton \<A>1 \<A>2) omega_word"
  shows "omega_run_well_defined (\<lambda>n . fst (omega_run n)) \<A>1 omega_word \<and> omega_run_well_defined (\<lambda>n . fst (snd (omega_run n))) \<A>2 omega_word"
proof -
  have "(\<lambda>n . fst (omega_run n)) 0 = initial_state \<A>1" "(\<lambda>n . fst (snd (omega_run n))) 0 = initial_state \<A>2" "initial_state \<A>1 \<in> states \<A>1" "initial_state \<A>2 \<in> states \<A>2" using assms unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def intersection_omega_automaton_def by auto
  moreover {
    fix i
    have trans: "(omega_run i, omega_word i, omega_run (Suc i)) \<in> transitions (intersection_omega_automaton \<A>1 \<A>2)" using assms unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
    hence "(omega_run i, omega_word i, omega_run (Suc i)) \<in> {((s1, t1, n), a, (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 n s2 t2)) | s1 t1 n a s2 t2 . (s1, a, s2) \<in> transitions \<A>1 \<and> (t1, a, t2) \<in> transitions \<A>2 \<and> n \<in> {0, Suc 0, Suc (Suc 0)}}" unfolding intersection_omega_automaton_def by simp
    then obtain s1 t1 k s2 t2 where "omega_run i = (s1, t1, k)" "omega_run (Suc i) = (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 k s2 t2)" "(s1, omega_word i, s2) \<in> transitions \<A>1" "(t1, omega_word i, t2) \<in> transitions \<A>2" by blast
    hence "((\<lambda>n . fst (omega_run n)) i, omega_word i,(\<lambda>n . fst (omega_run n)) (Suc i)) \<in> transitions \<A>1" "((\<lambda>n . fst (snd (omega_run n))) i, omega_word i, (\<lambda>n . fst (snd (omega_run n))) (Suc i)) \<in> transitions \<A>2" by auto
  }
  ultimately show ?thesis unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
qed

text \<open>Omega-language inclusion from the intersection automaton to its components\<close>
theorem intersection_omega_automaton_omega_language_right: "omega_language_auto (intersection_omega_automaton \<A>1 \<A>2) \<subseteq> omega_language_auto \<A>1 \<inter> omega_language_auto \<A>2"
proof
  fix omega_word assume "omega_word \<in> omega_language_auto (intersection_omega_automaton \<A>1 \<A>2)"
  then obtain omega_run where omega_run: "omega_run_well_defined omega_run (intersection_omega_automaton \<A>1 \<A>2) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states (intersection_omega_automaton \<A>1 \<A>2)" unfolding omega_language_auto_def omega_run_accepting_def by blast
  have props: "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (intersection_omega_automaton \<A>1 \<A>2)" using omega_run(1) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  let ?phase = "\<lambda>n . snd (snd (omega_run n))"
  have omega_runs: "omega_run_well_defined (\<lambda>n . fst (omega_run n)) \<A>1 omega_word" "omega_run_well_defined (\<lambda>n . fst (snd (omega_run n))) \<A>2 omega_word" using intersection_omega_automaton_run_right[OF omega_run(1)] by auto
  have accepting: "\<forall> n . \<exists> N > n . ?phase N = Suc (Suc 0)" using omega_run(2) unfolding intersection_omega_automaton_def by fastforce
  {
    fix n assume phase: "?phase n = Suc (Suc 0)"
    have "(omega_run n, omega_word n, omega_run (Suc n)) \<in> {((s1, t1, k), a, (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 k s2 t2)) | s1 t1 k a s2 t2 . (s1, a, s2) \<in> transitions \<A>1 \<and> (t1, a, t2) \<in> transitions \<A>2 \<and> k \<in> {0, Suc 0, Suc (Suc 0)}}" using props[rule_format, of n] unfolding intersection_omega_automaton_def by simp
    then obtain s1 t1 k s2 t2 where step: "omega_run n = (s1, t1, k)" "omega_run (Suc n) = (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 k s2 t2)" by blast
    hence k: "k = Suc (Suc 0)" using phase by simp
    have "?phase (Suc n) = 0" using step(2) k by auto
  }
  hence phase2_to_0: "\<forall> n . ?phase n = Suc (Suc 0) \<longrightarrow> ?phase (Suc n) = 0" by blast
  {
    fix n
    obtain N where N: "N > n" "?phase N = Suc (Suc 0)" using accepting[rule_format, of n] by blast
    obtain M where "M > Suc N" "?phase M = Suc (Suc 0)" using accepting[rule_format, of "Suc N"] by blast
    hence existence: "\<exists> j . ?phase (Suc N + j) \<noteq> 0" using exI[of "\<lambda>j . ?phase (Suc N + j) \<noteq> 0" "M - Suc N"] by force
    have "(LEAST j . ?phase (Suc N + j) \<noteq> 0) \<noteq> 0" using LeastI_ex[OF existence] phase2_to_0[rule_format, of N, OF N(2)] Nat.add_0_right[of "Suc N"] by metis
    then obtain h where j: "(LEAST j . ?phase (Suc N + j) \<noteq> 0) = Suc h" by (cases "LEAST j . ?phase (Suc N + j) \<noteq> 0") auto
    have before: "?phase (Suc N + h) = 0" using not_less_Least[of h "\<lambda>j . ?phase (Suc N + j) \<noteq> 0", unfolded j] by simp
    let ?k = "Suc N + h"
    have after: "?phase (Suc ?k) \<noteq> 0" using LeastI_ex[OF existence, unfolded j] by simp
    have "(omega_run ?k, omega_word ?k, omega_run (Suc ?k)) \<in> {((s1, t1, p), a, (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 p s2 t2)) | s1 t1 p a s2 t2 . (s1, a, s2) \<in> transitions \<A>1 \<and> (t1, a, t2) \<in> transitions \<A>2 \<and> p \<in> {0, Suc 0, Suc (Suc 0)}}" using props[rule_format, of ?k] unfolding intersection_omega_automaton_def by simp
    then obtain s1 t1 p s2 t2 where step: "omega_run ?k = (s1, t1, p)" "omega_run (Suc ?k) = (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 p s2 t2)" by blast
    have "p = 0" using before[unfolded step(1)] by simp
    hence "intersection_omega_next_phase \<A>1 \<A>2 p s2 t2 = (if s2 \<in> accepting_states \<A>1 then Suc 0 else 0)" by simp
    moreover have "intersection_omega_next_phase \<A>1 \<A>2 p s2 t2 \<noteq> 0" using after[unfolded step(2)] by simp
    ultimately have "s2 \<in> accepting_states \<A>1" by argo
    hence "(\<lambda>n . fst (omega_run n)) (Suc ?k) \<in> accepting_states \<A>1" using step(2) by simp
    moreover have "Suc ?k > n" using N(1) by simp
    ultimately have in1: "\<exists> N > n . (\<lambda>n . fst (omega_run n)) N \<in> accepting_states \<A>1" by blast
    obtain N where N: "N > n" "?phase N = Suc (Suc 0)" using accepting[rule_format, of n] by blast
    then obtain m where "N = Suc m" by (cases N) auto
    hence "(omega_run m, omega_word m, omega_run N) \<in> transitions (intersection_omega_automaton \<A>1 \<A>2)" using props[rule_format, of m] by simp
    hence "(omega_run m, omega_word m, omega_run N) \<in> {((s1, t1, k), a, (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 k s2 t2)) | s1 t1 k a s2 t2 . (s1, a, s2) \<in> transitions \<A>1 \<and> (t1, a, t2) \<in> transitions \<A>2 \<and> k \<in> {0, Suc 0, Suc (Suc 0)}}" unfolding intersection_omega_automaton_def by simp
    then obtain s1 t1 k s2 t2 where step: "omega_run m = (s1, t1, k)" "omega_run N = (s2, t2, intersection_omega_next_phase \<A>1 \<A>2 k s2 t2)" "k \<in> {0, Suc 0, Suc (Suc 0)}" by blast
    have phase: "intersection_omega_next_phase \<A>1 \<A>2 k s2 t2 = Suc (Suc 0)" using N(2)[unfolded step(2)] by simp
    have "k = 0 \<or> k = Suc 0 \<or> k = Suc (Suc 0)" using step(3) by auto
    hence "t2 \<in> accepting_states \<A>2" using phase Zero_not_Suc[of "Suc 0"] n_not_Suc_n[of 0] intersection_omega_next_phase.simps(1)[of \<A>1 \<A>2 s2 t2] intersection_omega_next_phase.simps(2)[of \<A>1 \<A>2 s2 t2] intersection_omega_next_phase.simps(3)[of \<A>1 \<A>2 0 s2 t2] by presburger
    hence "(\<lambda>n . fst (snd (omega_run n))) N \<in> accepting_states \<A>2" using step(2) by simp
    hence "\<exists> N > n . (\<lambda>n . fst (omega_run n)) N \<in> accepting_states \<A>1" "\<exists> N > n . (\<lambda>n . fst (snd (omega_run n))) N \<in> accepting_states \<A>2" using N(1) in1 by blast+
  }
  thus "omega_word \<in> omega_language_auto \<A>1 \<inter> omega_language_auto \<A>2" using omega_runs unfolding omega_language_auto_def omega_run_accepting_def by blast
qed

fun intersection_omega_run_phase :: "'s omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 't omega_run \<Rightarrow> ('t, 'a) automaton \<Rightarrow> nat \<Rightarrow> nat" where
  "intersection_omega_run_phase omega_run1 \<A>1 omega_run2 \<A>2 0 = 0" |
  "intersection_omega_run_phase omega_run1 \<A>1 omega_run2 \<A>2 (Suc n) = intersection_omega_next_phase \<A>1 \<A>2 (intersection_omega_run_phase omega_run1 \<A>1 omega_run2 \<A>2 n) (omega_run1 (Suc n)) (omega_run2 (Suc n))"

lemma intersection_omega_run_phase_range: "intersection_omega_run_phase omega_run1 \<A>1 omega_run2 \<A>2 i \<in> {0, Suc 0, Suc (Suc 0)}"
  using intersection_omega_next_phase_range[of \<A>1 \<A>2] by (induction i) auto

definition intersection_omega_product_run :: "'s omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 't omega_run \<Rightarrow> ('t, 'a) automaton \<Rightarrow> ('s \<times> 't \<times> nat) omega_run" where "intersection_omega_product_run omega_run1 \<A>1 omega_run2 \<A>2 n = (omega_run1 n, omega_run2 n, intersection_omega_run_phase omega_run1 \<A>1 omega_run2 \<A>2 n)"

lemma intersection_omega_product_run_correct:
  assumes "omega_run_well_defined omega_run1 \<A>1 omega_word" "omega_run_well_defined omega_run2 \<A>2 omega_word"
  shows "omega_run_well_defined (intersection_omega_product_run omega_run1 \<A>1 omega_run2 \<A>2) (intersection_omega_automaton \<A>1 \<A>2) omega_word"
proof -
  have "(intersection_omega_product_run omega_run1 \<A>1 omega_run2 \<A>2) 0 = initial_state (intersection_omega_automaton \<A>1 \<A>2)" "initial_state (intersection_omega_automaton \<A>1 \<A>2) \<in> states (intersection_omega_automaton \<A>1 \<A>2)" using assms unfolding intersection_omega_product_run_def intersection_omega_automaton_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  moreover have "\<forall> n . ((intersection_omega_product_run omega_run1 \<A>1 omega_run2 \<A>2) n, omega_word n, (intersection_omega_product_run omega_run1 \<A>1 omega_run2 \<A>2) (Suc n)) \<in> transitions (intersection_omega_automaton \<A>1 \<A>2)" using assms intersection_omega_run_phase_range[of omega_run1 \<A>1 omega_run2 \<A>2] unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def intersection_omega_product_run_def intersection_omega_automaton_def by force
  ultimately show ?thesis unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by force
qed

theorem intersection_omega_automaton_omega_language_left:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "omega_word \<in> omega_language_auto \<A>1 \<inter> omega_language_auto \<A>2"
  shows "omega_word \<in> omega_language_auto (intersection_omega_automaton \<A>1 \<A>2)"
proof -
  obtain omega_run1 omega_run2 where omega_runs: "omega_run_well_defined omega_run1 \<A>1 omega_word" "\<forall> n . \<exists> N > n . omega_run1 N \<in> accepting_states \<A>1" "omega_run_well_defined omega_run2 \<A>2 omega_word" "\<forall> n . \<exists> N > n . omega_run2 N \<in> accepting_states \<A>2" using assms(3) unfolding omega_language_auto_def omega_run_accepting_def by blast
  let ?phase = "intersection_omega_run_phase omega_run1 \<A>1 omega_run2 \<A>2"
  {
    fix i assume phase: "?phase i = Suc 0"
    have "\<exists> j > i . ?phase j = Suc (Suc 0)"
    proof (rule ccontr)
      assume assm: "\<not> (\<exists> j > i . ?phase j = Suc (Suc 0))"
      {
        fix k
        have "?phase (i + k) = Suc 0"
        proof (induction k)
          case 0 show ?case using phase by simp
        next
          case (Suc k)
          have phase: "?phase (i + Suc k) = (if omega_run2 (i + Suc k) \<in> accepting_states \<A>2 then Suc (Suc 0) else Suc 0)" using Suc.IH by simp
          have "i < i + Suc k" by simp
          hence "?phase (i + Suc k) \<noteq> Suc (Suc 0)" using assm by blast
          thus ?case using phase by auto
        qed
      }
      hence stay: "\<forall> k . ?phase (i + k) = Suc 0" by blast
      obtain j where j: "j > Suc i" "omega_run2 j \<in> accepting_states \<A>2" using omega_runs(4)[rule_format, of "Suc i"] by blast
      obtain m where m: "j = Suc m" using j(1) by (cases j) auto
      hence equi: "?phase m = Suc 0" using stay[rule_format, of "m - i"] j(1) by simp
      have equi_j: "?phase j = intersection_omega_next_phase \<A>1 \<A>2 (?phase m) (omega_run1 j) (omega_run2 j)" using m by simp
      have "?phase j = Suc (Suc 0)" using equi_j[unfolded equi] j(2) by simp
      thus False using assm j(1) by auto
    qed
  }
  hence progress1: "\<forall> i . ?phase i = Suc 0 \<longrightarrow> (\<exists> j > i . ?phase j = Suc (Suc 0))" by blast
  {
    fix i assume phase: "?phase i = 0"
    have "\<exists> j > i . ?phase j \<noteq> 0"
    proof (rule ccontr)
      assume assm: "\<not> (\<exists> j > i . ?phase j \<noteq> 0)"
      {
        fix k
        have "?phase (i + k) = 0"
        proof (induction k)
          case 0 show ?case using phase by simp
        next
          case (Suc k)
          have "i < i + Suc k" by simp
          thus ?case using assm by blast
        qed
      }
      hence stay: "\<forall> k . ?phase (i + k) = 0" by blast
      obtain j where j: "j > Suc i" "omega_run1 j \<in> accepting_states \<A>1" using omega_runs(2)[rule_format, of "Suc i"] by blast
      obtain m where m: "j = Suc m" using j(1) by (cases j) auto
      hence equi: "?phase m = 0" using stay[rule_format, of "m - i"] j(1) by simp
      have equi_j: "?phase j = intersection_omega_next_phase \<A>1 \<A>2 (?phase m) (omega_run1 j) (omega_run2 j)" using m by simp
      have "?phase j = Suc 0" using j(2) equi_j[unfolded equi] by simp
      thus False using assm j(1) by auto
    qed
    then obtain j where j: "j > i" "?phase j \<noteq> 0" by force
    have "?phase j = Suc 0 \<or> ?phase j = Suc (Suc 0)" using intersection_omega_run_phase_range[of omega_run1 \<A>1 omega_run2 \<A>2 j] j(2) by auto
    hence "\<exists> k > i . ?phase k = Suc (Suc 0)"
    proof
      assume assm: "?phase j = Suc 0"
      obtain k where k: "k > j" "?phase k = Suc (Suc 0)" using progress1[rule_format, OF assm] by blast
      have "k > i" using k(1) j(1) by simp
      thus ?thesis using k(2) by blast
    next
      assume "?phase j = Suc (Suc 0)"
      thus ?thesis using j(1) by blast
    qed
  }
  hence progress0: "\<forall> i . ?phase i = 0 \<longrightarrow> (\<exists> j > i . ?phase j = Suc (Suc 0))" by blast
  have "\<forall> n . \<exists> N > n . ?phase N = Suc (Suc 0)" using intersection_omega_run_phase_range[of omega_run1 \<A>1 omega_run2 \<A>2 "Suc _"] progress0[rule_format, of "Suc _"] progress1[rule_format, of "Suc _"] Suc_lessD by blast
  moreover have "\<forall> n . omega_run1 n \<in> states \<A>1 \<and> omega_run2 n \<in> states \<A>2" using well_def_implies_omega_prun_states[OF assms(1) omega_runs(1)[unfolded omega_run_well_defined_def]] well_def_implies_omega_prun_states[OF assms(2) omega_runs(3)[unfolded omega_run_well_defined_def]] by blast
  ultimately have "\<forall> n . \<exists> N > n . (intersection_omega_product_run omega_run1 \<A>1 omega_run2 \<A>2) N \<in> accepting_states (intersection_omega_automaton \<A>1 \<A>2)"  unfolding intersection_omega_product_run_def intersection_omega_automaton_def by auto
  hence "omega_run_accepting (intersection_omega_product_run omega_run1 \<A>1 omega_run2 \<A>2) (intersection_omega_automaton \<A>1 \<A>2) omega_word" using intersection_omega_product_run_correct[OF omega_runs(1,3), unfolded omega_run_accepting_def] unfolding omega_run_accepting_def by blast
  thus ?thesis unfolding omega_language_auto_def by blast
qed

text \<open>Omega-language equivalence of the intersection automaton\<close>
theorem intersection_omega_automaton_omega_language_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "omega_language_auto (intersection_omega_automaton \<A>1 \<A>2) = omega_language_auto \<A>1 \<inter> omega_language_auto \<A>2"
  using intersection_omega_automaton_omega_language_left[OF assms] intersection_omega_automaton_omega_language_right[of \<A>1 \<A>2] by blast

text \<open>Correctness of the intersection automaton construction for omega-languages\<close>
theorem intersection_omega_automaton_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined (intersection_omega_automaton \<A>1 \<A>2) \<and> alphabet (intersection_omega_automaton \<A>1 \<A>2) = alphabet \<A>1 \<inter> alphabet \<A>2 \<and> omega_language_auto (intersection_omega_automaton \<A>1 \<A>2) = omega_language_auto \<A>1 \<inter> omega_language_auto \<A>2"
  using intersection_omega_automaton_well_defined[OF assms] intersection_omega_automaton_alphabet[of \<A>1 \<A>2] intersection_omega_automaton_omega_language_correctness[OF assms] by blast

theorem existence_intersection_omega_automaton_same_type:
  assumes "automaton_well_defined (\<A>1 :: ('t, 'a) automaton)" "automaton_well_defined (\<A>2 :: ('r, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = alphabet \<A>1 \<inter> alphabet \<A>2 \<and> omega_language_auto \<A> = omega_language_auto \<A>1 \<inter> omega_language_auto \<A>2"
  using existence_soft_iso_automaton_omega_language[OF _ assms(3), of "intersection_omega_automaton \<A>1 \<A>2"] intersection_omega_automaton_correctness[OF assms(1,2)] by simp




text \<open>Complementation of deterministic and complete Büchi automata\<close>
definition complement_deterministic_complete_omega_automaton :: "('s, 'a) automaton \<Rightarrow> (('s \<times> nat), 'a) automaton" where
  "complement_deterministic_complete_omega_automaton \<A> = Automaton
    ({(s, 1) | s . s \<in> states \<A>} \<union> {(s, 2) | s . s \<in> states \<A> \<and> s \<notin> accepting_states \<A>})
    (alphabet \<A>)
    ({((s1, 1), a, (s2, 1)) | s1 a s2 . (s1, a, s2) \<in> transitions \<A>} \<union> {((s1, 1), a, (s2, 2)) | s1 a s2 . (s1, a, s2) \<in> transitions \<A> \<and> s2 \<notin> accepting_states \<A>} \<union> {((s1, 2), a, (s2, 2)) | s1 a s2 . (s1, a, s2) \<in> transitions \<A> \<and> s1 \<notin> accepting_states \<A> \<and> s2 \<notin> accepting_states \<A>})
    (initial_state \<A>, 1)
    {(s, 2) | s . s \<in> states \<A> \<and> s \<notin> accepting_states \<A>}"

lemma complement_deterministic_complete_omega_automaton_alphabet: "alphabet (complement_deterministic_complete_omega_automaton \<A>) = alphabet \<A>"
  unfolding complement_deterministic_complete_omega_automaton_def by simp

proposition complement_deterministic_complete_omega_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (complement_deterministic_complete_omega_automaton \<A>)"
proof -
  let ?\<A> = "complement_deterministic_complete_omega_automaton \<A>"
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding complement_deterministic_complete_omega_automaton_def automaton_well_defined_def by force+
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    hence "\<exists> s1 s2 n m . s = (s1, n) \<and> s' = (s2, m) \<and> (s1, a, s2) \<in> transitions \<A> \<and> n \<in> {1, 2} \<and> m \<in> {1, 2} \<and> (n = 2 \<longrightarrow> s1 \<notin> accepting_states \<A>) \<and> (m = 2 \<longrightarrow> s2 \<notin> accepting_states \<A>)" unfolding complement_deterministic_complete_omega_automaton_def by auto
    then obtain s1 s2 n m where trans: "s = (s1, n)" "s' = (s2, m)" "(s1, a, s2) \<in> transitions \<A>" "n \<in> {1, 2}" "m \<in> {1, 2}" "n = 2 \<longrightarrow> s1 \<notin> accepting_states \<A>" "m = 2 \<longrightarrow> s2 \<notin> accepting_states \<A>" unfolding complement_deterministic_complete_omega_automaton_def by blast
    have "s1 \<in> states \<A>" "s2 \<in> states \<A>" "a \<in> alphabet \<A>" using transition_components_well_defined[OF assms trans(3)] by blast+
    hence "s \<in> states ?\<A>" "a \<in> alphabet ?\<A>" "s' \<in> states ?\<A>" using trans unfolding complement_deterministic_complete_omega_automaton_def by force+
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

lemma complement_deterministic_complete_omega_automaton_omega_language_left:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "omega_complement_language (alphabet \<A>) (omega_language_auto \<A>) \<subseteq> omega_language_auto (complement_deterministic_complete_omega_automaton \<A>)"
proof
  let ?\<A> = "complement_deterministic_complete_omega_automaton \<A>"
  fix omega_word
  assume "omega_word \<in> omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)"
  hence omega_word: "omega_word_well_defined omega_word (alphabet \<A>)" "omega_word \<notin> omega_language_auto \<A>" unfolding omega_complement_language_def sigma_omega_def by auto
  obtain omega_run where omega_run: "omega_pseudo_run_well_defined omega_run \<A> (initial_state \<A>) omega_word" using exists_unique_omega_run_for_deterministic_complete_automaton[OF assms omega_word(1)] unfolding omega_run_well_defined_def by blast
  hence "\<not> (\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>)" using omega_word(2) unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def by blast
  then obtain n where n: "\<forall> N > n . omega_run N \<notin> accepting_states \<A>" by blast
  let ?omega_run = "\<lambda>k . (omega_run k, if k \<le> n then 1 else 2)"
  have props: "omega_run 0 = initial_state \<A>" "\<forall> i . (omega_run i, omega_word i, omega_run (Suc i)) \<in> transitions \<A>" using omega_run unfolding omega_pseudo_run_well_defined_def by auto
  have "?omega_run 0 = initial_state ?\<A>" using props(1) unfolding complement_deterministic_complete_omega_automaton_def by auto
  moreover have "initial_state ?\<A> \<in> states ?\<A>" using complement_deterministic_complete_omega_automaton_well_defined[OF assms(1)] unfolding automaton_well_defined_def by blast
  moreover {
    fix i
    have trans: "(?omega_run i, omega_word i, ?omega_run (Suc i)) \<in> transitions ?\<A>" using props(2)[rule_format, of i] n[rule_format, of i] n[rule_format, of "Suc i"] unfolding complement_deterministic_complete_omega_automaton_def by (cases i) auto
    have less: "i < Suc (max i n)" "n < Suc (max i n)" by force+
    have "?omega_run (Suc (max i n)) \<in> accepting_states ?\<A>" using transition_components_well_defined[OF assms(1) props(2)[rule_format, of "Suc (max i n)"], THEN conjunct1] n[rule_format, OF less(2)] unfolding complement_deterministic_complete_omega_automaton_def by auto
    hence "\<exists> N > i . ?omega_run N \<in> accepting_states ?\<A>" using less(1) by blast
    hence "(?omega_run i, omega_word i, ?omega_run (Suc i)) \<in> transitions ?\<A>" "\<exists> N > i . ?omega_run N \<in> accepting_states ?\<A>" using trans by blast+
  } 
  ultimately have "omega_run_accepting ?omega_run ?\<A> omega_word" unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  thus "omega_word \<in> omega_language_auto ?\<A>" unfolding omega_language_auto_def by blast
qed

lemma complement_deterministic_complete_omega_automaton_accepting_persistent:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run (complement_deterministic_complete_omega_automaton \<A>) omega_word" "omega_run n \<in> accepting_states (complement_deterministic_complete_omega_automaton \<A>)"
  shows "\<forall> N \<ge> n . omega_run N \<in> accepting_states (complement_deterministic_complete_omega_automaton \<A>)"
proof -
  let ?\<A> = "complement_deterministic_complete_omega_automaton \<A>"
  have trans: "\<forall> i . (omega_run i, omega_word i, omega_run (Suc i)) \<in> transitions ?\<A>" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  {
    fix i assume "omega_run i \<in> accepting_states ?\<A>"
    then obtain s where s: "omega_run i = (s, 2)" unfolding complement_deterministic_complete_omega_automaton_def by auto
    obtain s' where "omega_run (Suc i) = (s', 2)" using trans[rule_format, of i, unfolded s] unfolding complement_deterministic_complete_omega_automaton_def by force
    hence "omega_run (Suc i) \<in> accepting_states ?\<A>" using transition_components_well_defined[OF complement_deterministic_complete_omega_automaton_well_defined[OF assms(1)] trans[rule_format, of i], THEN conjunct2, THEN conjunct2] unfolding complement_deterministic_complete_omega_automaton_def by fastforce
  }
  hence "\<forall> i . omega_run i \<in> accepting_states ?\<A> \<longrightarrow> omega_run (Suc i) \<in> accepting_states ?\<A>" by blast
  hence "omega_run (n + k) \<in> accepting_states ?\<A>" for k using assms(3) by (induction k) auto
  thus ?thesis using le_iff_add[of n] by force
qed

lemma complement_deterministic_complete_omega_automaton_run_right:
  assumes "omega_run_well_defined omega_run (complement_deterministic_complete_omega_automaton \<A>) omega_word"
  shows "omega_run_well_defined (\<lambda>n . fst (omega_run n)) \<A> omega_word"
proof -
  let ?\<A> = "complement_deterministic_complete_omega_automaton \<A>"
  have props: "omega_run 0 = initial_state ?\<A>" "initial_state ?\<A> \<in> states ?\<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions ?\<A>" using assms unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  have "(\<lambda>n . fst (omega_run n)) 0 = initial_state \<A>" "initial_state \<A> \<in> states \<A>" using props(1,2) unfolding complement_deterministic_complete_omega_automaton_def by force+
  moreover have "((\<lambda>n . fst (omega_run n)) n, omega_word n, (\<lambda>n . fst (omega_run n)) (Suc n)) \<in> transitions \<A>" for n using props(3)[rule_format, of n] unfolding complement_deterministic_complete_omega_automaton_def by auto
  ultimately show ?thesis unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
qed

lemma complement_deterministic_complete_omega_automaton_disjoint:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "omega_language_auto \<A> \<inter> omega_language_auto (complement_deterministic_complete_omega_automaton \<A>) = {}"
proof -
  {
    fix omega_word assume assm: "omega_word \<in> omega_language_auto \<A> \<inter> omega_language_auto (complement_deterministic_complete_omega_automaton \<A>)"
    then obtain omega_run where omega_run: "omega_run_well_defined omega_run (complement_deterministic_complete_omega_automaton \<A>) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states (complement_deterministic_complete_omega_automaton \<A>)" unfolding omega_language_auto_def omega_run_accepting_def by blast
    have omega_word_well_def: "omega_word_well_defined omega_word (alphabet \<A>)" using assm omega_word_in_omega_language_automaton_well_defined[OF assms(1), of omega_word] by simp
    have "\<exists> omega_run . omega_run_accepting omega_run \<A> omega_word" using assm unfolding omega_language_auto_def by blast
    hence "omega_run_accepting (\<lambda>n . fst (omega_run n)) \<A> omega_word" using exists_unique_omega_run_for_deterministic_complete_automaton[OF assms omega_word_well_def] complement_deterministic_complete_omega_automaton_run_right[OF omega_run(1)] unfolding omega_run_accepting_def by blast
    hence acc: "\<forall> n . \<exists> N > n . (\<lambda>n . fst (omega_run n)) N \<in> accepting_states \<A>" unfolding omega_run_accepting_def by blast
    obtain n where n: "omega_run n \<in> accepting_states (complement_deterministic_complete_omega_automaton \<A>)" using omega_run(2) by blast
    have "\<forall> N \<ge> n . (\<lambda>n . fst (omega_run n)) N \<notin> accepting_states \<A>" using complement_deterministic_complete_omega_automaton_accepting_persistent[OF assms(1) omega_run(1) n] unfolding complement_deterministic_complete_omega_automaton_def by auto
    hence False using acc[rule_format, of n] le_less[of n] by blast
  }
  thus ?thesis by blast
qed

lemma complement_deterministic_complete_omega_automaton_omega_language_right:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "omega_language_auto (complement_deterministic_complete_omega_automaton \<A>) \<subseteq> omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)"
  using omega_language_automaton_well_defined[OF complement_deterministic_complete_omega_automaton_well_defined[OF assms(1)], unfolded complement_deterministic_complete_omega_automaton_alphabet] complement_deterministic_complete_omega_automaton_disjoint[OF assms] unfolding omega_complement_language_def omega_language_well_defined_def sigma_omega_def by blast

text \<open>Omega-language equivalence of the complement automaton\<close>
theorem complement_deterministic_complete_omega_automaton_omega_language_correctness:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "omega_language_auto (complement_deterministic_complete_omega_automaton \<A>) = omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)"
  using complement_deterministic_complete_omega_automaton_omega_language_left[OF assms] complement_deterministic_complete_omega_automaton_omega_language_right[OF assms] by blast

text \<open>Correctness of the complement automaton construction\<close>
theorem complement_deterministic_complete_omega_automaton_correctness:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "automaton_well_defined (complement_deterministic_complete_omega_automaton \<A>) \<and> alphabet (complement_deterministic_complete_omega_automaton \<A>) = alphabet \<A> \<and> omega_language_auto (complement_deterministic_complete_omega_automaton \<A>) = omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)"
  using complement_deterministic_complete_omega_automaton_well_defined[OF assms(1)] complement_deterministic_complete_omega_automaton_alphabet[of \<A>] complement_deterministic_complete_omega_automaton_omega_language_correctness[OF assms] by blast

theorem existence_complement_deterministic_complete_omega_automaton_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "deterministic_complete_property \<A>" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> omega_language_auto \<A>' = omega_complement_language (alphabet \<A>) (omega_language_auto \<A>)"
  using existence_soft_iso_automaton_omega_language[OF complement_deterministic_complete_omega_automaton_well_defined[OF assms(1)] assms(3)] complement_deterministic_complete_omega_automaton_correctness[OF assms(1,2)] by auto

end