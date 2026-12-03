theory omega_regular_languages

imports omega_regular_expressions

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Omega-regular languages and expressive power\<close>
definition omega_regular_languages :: "'a alphabet \<Rightarrow> 'a omega_language set" where "omega_regular_languages \<Sigma> = {L . \<exists> (r :: 'a omega_regular_expression) . omega_RE_well_defined r \<Sigma> \<and> omega_language_RE r = L}"

proposition omega_regular_languages_word_well_defined:
  assumes "omega_word \<in> L" "L \<in> omega_regular_languages \<Sigma>"
  shows "omega_word_well_defined omega_word \<Sigma>"
  using assms omega_language_RE_word_well_defined[of omega_word _ \<Sigma>] unfolding omega_regular_languages_def by blast

corollary omega_regular_languages_well_defined:
  assumes "L \<in> omega_regular_languages \<Sigma>"
  shows "omega_language_well_defined L \<Sigma>"
  using assms omega_language_RE_well_defined[of _ \<Sigma>] unfolding omega_regular_languages_def by blast

theorem infinite_alphabet_iff_omega_regular_languages_empty: "infinite \<Sigma> \<longleftrightarrow> omega_regular_languages \<Sigma> = {}"
proof
  assume "infinite \<Sigma>"
  thus "omega_regular_languages \<Sigma> = {}" unfolding omega_regular_languages_def omega_RE_well_defined_def by blast
next
  assume assm: "omega_regular_languages \<Sigma> = {}"
  show "infinite \<Sigma>"
  proof (rule ccontr)
    assume "\<not> infinite \<Sigma>"
    hence "omega_RE_well_defined (Omega_power Empty_set) \<Sigma>" unfolding omega_RE_well_defined_def by simp
    hence "{} \<in> omega_regular_languages \<Sigma>" using omega_power_language_of_empty_language[of "language_RE Empty_set"] unfolding omega_regular_languages_def by force
    thus False using assm by blast
  qed
qed

theorem expressive_power_omega_regular_languages_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "omega_regular_languages \<Sigma> = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
  using expressive_power_automata_omega_regular_expressions[OF assms, of \<Sigma>] unfolding omega_regular_languages_def by simp

theorem expressive_power_omega_regular_languages_deterministic_complete_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "if card \<Sigma> \<le> 1 then omega_regular_languages \<Sigma> = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} else omega_regular_languages \<Sigma> \<supset> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
  using expressive_power_omega_regular_languages_automata[OF assms, of \<Sigma>] omega_expressive_power_deterministic_complete_vs_nondeterministic[OF assms, of \<Sigma>] by presburger

corollary expressive_power_omega_regular_languages_deterministic_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "if card \<Sigma> \<le> 1 then omega_regular_languages \<Sigma> = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} else omega_regular_languages \<Sigma> \<supset> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
  using expressive_power_omega_regular_languages_deterministic_complete_automata[OF assms, of \<Sigma>, unfolded omega_expressive_power_deterministic_automata_deterministic_complete_automata[OF assms, of \<Sigma>]] .

corollary expressive_power_omega_regular_languages_eilenberg_limits: "if card \<Sigma> \<le> 1 then omega_regular_languages \<Sigma> = image eilenberg_limit (regular_languages \<Sigma>) else omega_regular_languages \<Sigma> \<supset>  image eilenberg_limit (regular_languages \<Sigma>)"
  using expressive_power_omega_regular_languages_deterministic_complete_automata[OF infinite_UNIV_nat, of \<Sigma>, unfolded omega_expressive_power_deterministic_complete_automata_eilenberg_limits[OF infinite_UNIV_nat, of \<Sigma>]] .

theorem expressive_power_omega_regular_languages_multi_initial_automata:
  assumes "infinite (UNIV :: 's states)"
  shows "omega_regular_languages \<Sigma> = {L . \<exists> (\<A> :: ('s, 'a) multi_initial_automaton) . automaton_well_defined_multi \<A> \<and> alphabet_multi \<A> = \<Sigma> \<and> omega_language_auto_multi \<A> = L}"
  using expressive_power_omega_regular_languages_automata[OF assms, of \<Sigma>] omega_expressive_power_automata_multi_initial_automata[OF assms, of \<Sigma>] by simp




text \<open>Closure properties\<close>
proposition sigma_omega_is_omega_regular:
  assumes "finite \<Sigma>"
  shows "sigma_omega \<Sigma> \<in> omega_regular_languages \<Sigma>"
  using existence_sigma_star_omega_automaton_same_type[OF assms] expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] by blast

proposition complement_is_omega_regular:
  assumes "L \<in> omega_regular_languages \<Sigma>"
  shows "omega_complement_language \<Sigma> L \<in> omega_regular_languages \<Sigma>"
  using assms expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] existence_complement_omega_automaton_same_type[OF _ infinite_UNIV_nat] by auto

proposition intersection_is_omega_regular:
  assumes "L1 \<in> omega_regular_languages \<Sigma>1" "L2 \<in> omega_regular_languages \<Sigma>2"
  shows "L1 \<inter> L2 \<in> omega_regular_languages (\<Sigma>1 \<inter> \<Sigma>2)"
proof -
  have "L1 \<in> {L . \<exists> (\<A> :: (nat, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma>1 \<and> omega_language_auto \<A> = L}" "L2 \<in> {L . \<exists> (\<A> :: (nat, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma>2 \<and> omega_language_auto \<A> = L}" using assms expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>1] expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>2] by auto
  hence "\<exists> (\<A> :: (nat, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma>1 \<inter> \<Sigma>2 \<and> omega_language_auto \<A> = L1 \<inter> L2" using existence_intersection_omega_automaton_same_type[OF _ _ infinite_UNIV_nat] by blast
  thus ?thesis using expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of "\<Sigma>1 \<inter> \<Sigma>2"] by auto
qed

proposition relative_complement_is_omega_regular:
  assumes "L1 \<in> omega_regular_languages \<Sigma>" "L2 \<in> omega_regular_languages \<Sigma>"
  shows "L1 - L2 \<in> omega_regular_languages \<Sigma>"
proof -
  have equi: "L1 - L2 = L1 \<inter> omega_complement_language \<Sigma> L2" using omega_regular_languages_well_defined[OF assms(1)] unfolding omega_complement_language_def sigma_omega_def omega_language_well_defined_def by blast
  show ?thesis using intersection_is_omega_regular[OF assms(1) complement_is_omega_regular[OF assms(2)], folded equi] by simp
qed

proposition union_is_omega_regular:
  assumes "L1 \<in> omega_regular_languages \<Sigma>1" "L2 \<in> omega_regular_languages \<Sigma>2"
  shows "L1 \<union> L2 \<in> omega_regular_languages (\<Sigma>1 \<union> \<Sigma>2)"
proof -
  obtain r1 r2 where "omega_RE_well_defined r1 \<Sigma>1" "omega_language_RE r1 = L1" "omega_RE_well_defined r2 \<Sigma>2" "omega_language_RE r2 = L2" using assms unfolding omega_regular_languages_def by blast
  hence "omega_RE_well_defined (Omega_alternation r1 r2) (\<Sigma>1 \<union> \<Sigma>2)" "omega_language_RE (Omega_alternation r1 r2) = L1 \<union> L2" unfolding omega_RE_well_defined_def by auto
  thus ?thesis unfolding omega_regular_languages_def by blast
qed

proposition concatenation_is_omega_regular:
  assumes "L1 \<in> regular_languages \<Sigma>1" "L2 \<in> omega_regular_languages \<Sigma>2"
  shows "concatenation_omega_language L1 L2 \<in> omega_regular_languages (\<Sigma>1 \<union> \<Sigma>2)"
proof -
  obtain r1 r2 where "RE_well_defined r1 \<Sigma>1" "language_RE r1 = L1" "omega_RE_well_defined r2 \<Sigma>2" "omega_language_RE r2 = L2" using assms unfolding regular_languages_def omega_regular_languages_def by blast
  hence "omega_RE_well_defined (Left_concatenation r1 r2) (\<Sigma>1 \<union> \<Sigma>2)" "omega_language_RE (Left_concatenation r1 r2) = concatenation_omega_language L1 L2" unfolding omega_RE_well_defined_def RE_well_defined_def by auto
  thus ?thesis unfolding omega_regular_languages_def by blast
qed

proposition omega_power_is_omega_regular:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "omega_power_language L \<in> omega_regular_languages \<Sigma>"
proof -
  obtain r where "RE_well_defined r \<Sigma>" "language_RE r = L" using assms unfolding regular_languages_def by blast
  hence "omega_RE_well_defined (Omega_power r) \<Sigma>" "omega_language_RE (Omega_power r) = omega_power_language L" unfolding omega_RE_well_defined_def RE_well_defined_def by auto
  thus ?thesis unfolding omega_regular_languages_def by blast
qed

proposition eilenberg_limit_is_omega_regular:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "eilenberg_limit L \<in> omega_regular_languages \<Sigma>"
proof -
  obtain \<A> :: "(nat, 'a) automaton" where A: "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "alphabet \<A> = \<Sigma>" "language_auto \<A> = L" using assms expressive_power_regular_languages_deterministic_complete_automata[OF infinite_UNIV_nat, of \<Sigma>] by blast
  hence "omega_language_auto \<A> = eilenberg_limit L" using deterministic_complete_omega_language_eilenberg_limit[OF A(1,2)] by simp
  thus ?thesis using A(1,3) expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] by blast
qed

corollary eilenberg_limit_kleene_star_is_omega_regular:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "eilenberg_limit (kleene_star_language L) \<in> omega_regular_languages \<Sigma>"
  using eilenberg_limit_is_omega_regular[OF kleene_star_is_regular[OF assms]] .

proposition image_is_omega_regular:
  assumes "L \<in> omega_regular_languages \<Sigma>"
  shows "image (omega_map h) L \<in> omega_regular_languages (image h \<Sigma>)"
proof -
  obtain \<A> :: "(nat, 'a) automaton" where A: "automaton_well_defined \<A>" "alphabet \<A> = \<Sigma>" "omega_language_auto \<A> = L" using assms expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] by blast
  have "automaton_well_defined (image_automaton \<A> h)" "alphabet (image_automaton \<A> h) = image h \<Sigma>" "omega_language_auto (image_automaton \<A> h) = image (omega_map h) L" using image_automaton_omega_correctness[OF A(1), of h] A(2,3) by auto
  thus ?thesis using expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of "image h \<Sigma>"] by auto
qed




text \<open>Finite omega-languages are not necessarily omega-regular\<close>
definition omega_word_power_of_two :: "'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a omega_word" where "omega_word_power_of_two a b n = (if (\<exists> k . n = 2^k) then a else b)"

proposition omega_word_power_of_two_well_defined:
  assumes "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "omega_word_well_defined (omega_word_power_of_two a b) \<Sigma>"
  using assms unfolding omega_word_well_defined_def omega_word_power_of_two_def by auto

definition pump_omega_sequence_once :: "(nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a)" where "pump_omega_sequence_once f i j = (\<lambda>n . if n < i then f n else if n < j + (j - i) then f (i + ((n - i) mod (j - i))) else f (n - (j - i)))"

lemma mod_suc_not_zero:
  assumes "(Suc n) mod d \<noteq> 0"
  shows "(Suc n) mod d = Suc (n mod d)"
  using assms mod_Suc[of n d] by argo

lemma mod_suc_zero_pred:
  assumes "Suc n mod d = 0"
  shows "n mod d = d - 1"
  using assms mod_Suc[of n d] diff_Suc_1[of "n mod d"] nat.distinct(1)[of "n mod d"] by metis

text \<open>Pumping accepting omega-runs\<close>
lemma omega_accepting_run_pumping:
  assumes "omega_run_accepting omega_run \<A> omega_word" "i < j" "omega_run i = omega_run j"
  shows "pump_omega_sequence_once omega_word i j \<in> omega_language_auto \<A>"
proof -
  let ?d = "j - i"
  let ?omega_word = "pump_omega_sequence_once omega_word i j"
  let ?omega_run = "pump_omega_sequence_once omega_run i j"
  have props: "omega_run 0 = initial_state \<A>" "initial_state \<A> \<in> states \<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>" using assms(1) unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast+
  have "?omega_run 0 = initial_state \<A>" "initial_state \<A> \<in> states \<A>" using props(1,2) unfolding pump_omega_sequence_once_def by force+
  moreover {
    fix n
    have cases: "Suc n < i \<or> Suc n = i \<or> i \<le> n" by force
    have "i \<le> n \<Longrightarrow> (i \<le> n \<and> Suc n < j + ?d) \<or> (n < j + ?d \<and> Suc n = j + ?d) \<or> j + ?d \<le> n" by linarith
    then consider (before) "Suc n < i" | (enter) "Suc n = i" | (loop) "i \<le> n \<and> Suc n < j + ?d" | (exit) "n < j + ?d \<and> Suc n = j + ?d" | (after) "j + ?d \<le> n" using cases by fast
    hence trans: "(?omega_run n, ?omega_word n, ?omega_run (Suc n)) \<in> transitions \<A>"
    proof cases
      case before thus ?thesis using props(3)[rule_format, of n] unfolding pump_omega_sequence_once_def by force
    next
      case enter
      hence "?omega_run n = omega_run n" "?omega_word n = omega_word n" "?omega_run (Suc n) = omega_run (Suc n)" using assms(2) unfolding pump_omega_sequence_once_def by force+
      thus ?thesis using props(3)[rule_format, of n] by auto
    next
      case loop
      let ?m = "i + ((n - i) mod ?d)"
      have r_n: "?omega_run n = omega_run ?m" "?omega_word n = omega_word ?m" using loop unfolding pump_omega_sequence_once_def by simp+
      consider (wrap) "(Suc n - i) mod ?d = 0" | (nowrap) "(Suc n - i) mod ?d \<noteq> 0" by blast
      thus ?thesis
      proof cases
        case wrap
        have equi: "Suc n - i = Suc (n - i)" using loop Suc_diff_le[of i n] by presburger
        have m: "Suc ?m = j" using assms(2) mod_suc_zero_pred[OF wrap[unfolded equi]] by force
        have "?omega_run (Suc n) = omega_run i" using loop wrap unfolding pump_omega_sequence_once_def by auto
        thus ?thesis using assms(3) props(3)[rule_format, of ?m, folded r_n, unfolded m] by argo
      next
        case nowrap
        have equi: "Suc n - i = Suc (n - i)" using loop Suc_diff_le[of i n] by presburger
        hence "(Suc n - i) mod ?d = Suc ((n - i) mod ?d)" using mod_suc_not_zero[OF nowrap[unfolded equi]] by presburger
        hence m: "i + ((Suc n - i) mod ?d) = Suc ?m" by presburger
        have "\<not> Suc n < i" "Suc n < j + ?d" using loop by simp+
        hence "?omega_run (Suc n) = omega_run (i + ((Suc n - i) mod ?d))" unfolding pump_omega_sequence_once_def by presburger
        hence "?omega_run (Suc n) = omega_run (Suc ?m)" using m by presburger
        thus ?thesis using props(3)[rule_format, of ?m, folded r_n] by argo
      qed
    next
      case exit
      hence leq: "i \<le> n" using assms(2) by linarith
      have step: "Suc n - i = Suc (n - i)" using Suc_diff_le[OF leq] by presburger
      have "j = i + ?d" using assms(2) by auto
      hence "Suc n = i + (?d + ?d)" using exit by auto
      hence equi: "(Suc n - i) mod ?d = 0" by auto
      have mapped: "i + ((n - i) mod ?d) = j - 1" using assms(2) mod_suc_zero_pred[OF equi[unfolded step]] by auto
      have bounds: "\<not> n < i" "n < j + ?d" using leq exit by linarith+
      hence "?omega_run n = omega_run (i + ((n - i) mod ?d))" "?omega_word n = omega_word (i + ((n - i) mod ?d))" unfolding pump_omega_sequence_once_def by presburger+
      hence r_n: "?omega_run n = omega_run (j - 1)" "?omega_word n = omega_word (j - 1)" using mapped by presburger+
      have bounds: "\<not> Suc n < i" "\<not> Suc n < j + ?d" using exit assms(2) by linarith+
      have index: "Suc n - ?d = j" using exit by auto
      have "?omega_run (Suc n) = omega_run (Suc n - ?d)" using bounds unfolding pump_omega_sequence_once_def by presburger
      hence r_suc: "?omega_run (Suc n) = omega_run j" using index by argo
      have "Suc (j - 1) = j" using assms(2) by simp
      thus ?thesis using r_n r_suc props(3)[rule_format, of "j - 1"] by auto
    next
      case after
      hence r_n: "?omega_run n = omega_run (n - ?d)" "?omega_word n = omega_word (n - ?d)" unfolding pump_omega_sequence_once_def by force+
      have bounds: "\<not> Suc n < i" "\<not> Suc n < j + ?d" using after assms(2) by linarith+
      have leq: "?d \<le> n" using after by simp
      have index: "Suc n - ?d = Suc (n - ?d)" using Suc_diff_le[OF leq] by presburger
      have "?omega_run (Suc n) = omega_run (Suc n - ?d)" using bounds unfolding pump_omega_sequence_once_def by presburger
      hence "?omega_run (Suc n) = omega_run (Suc (n - ?d))" using index by argo
      thus ?thesis using r_n props(3)[rule_format, of "n - ?d"] by argo
    qed
    obtain M where M: "M > max n j + ?d" "omega_run M \<in> accepting_states \<A>" using props(4) by blast
    have bounds: "\<not> M + ?d < i" "\<not> M + ?d < j + ?d" using M(1) assms(2) by linarith+
    hence "?omega_run (M + ?d) = omega_run (M + ?d - ?d)" unfolding pump_omega_sequence_once_def by argo
    hence "?omega_run (M + ?d) = omega_run M" by auto
    moreover have "M + ?d > n" using M by linarith
    ultimately have "\<exists> N > n . ?omega_run N \<in> accepting_states \<A>" using M by metis
    hence "(?omega_run n, ?omega_word n, ?omega_run (Suc n)) \<in> transitions \<A>" "\<exists> N > n . ?omega_run N \<in> accepting_states \<A>" using trans by blast+
  }
  ultimately have "omega_run_accepting ?omega_run \<A> ?omega_word" unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
  thus ?thesis unfolding omega_language_auto_def by blast
qed

theorem omega_word_power_of_two_not_omega_regular:
  assumes "a \<noteq> b"
  shows "{omega_word_power_of_two a b} \<notin> omega_regular_languages \<Sigma>"
proof
  assume "{omega_word_power_of_two a b} \<in> omega_regular_languages \<Sigma>"
  then obtain \<A> :: "(nat, 'a) automaton" where A: "automaton_well_defined \<A>" "alphabet \<A> = \<Sigma>" "omega_language_auto \<A> = {omega_word_power_of_two a b}" using expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] by auto
  obtain omega_run where run: "omega_run_accepting omega_run \<A> (omega_word_power_of_two a b)" using A(3) unfolding omega_language_auto_def by blast
  define c where "c = card (states \<A>)"
  have trans: "\<forall> n . (omega_run n, omega_word_power_of_two a b n, omega_run (Suc n)) \<in> transitions \<A>" using run unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
  have im: "image omega_run {..<Suc c} \<subseteq> states \<A>" using transition_components_well_defined[OF A(1) trans[rule_format], THEN conjunct1] by blast
  have "\<not> inj_on omega_run {..<Suc c}" using card_image[of omega_run "{..<Suc c}"] card_mono[OF A(1)[unfolded automaton_well_defined_def, THEN conjunct1] im, folded c_def] by fastforce
  then obtain i j where ij: "i < Suc c" "j < Suc c" "i \<noteq> j" "omega_run i = omega_run j" unfolding inj_on_def by blast
  then obtain p q where pq: "p < q" "q < Suc c" "omega_run p = omega_run q" using less_linear[of i j] by presburger
  define d where "d = q - p"
  let ?omega_word = "omega_word_power_of_two a b"
  let ?pumped = "pump_omega_sequence_once ?omega_word p q"
  have d_pos: "d > 0" using pq(1) unfolding d_def by auto
  have "d \<le> q" unfolding d_def by auto
  moreover have q_lt_pow: "q < 2^(Suc c)" using pq(2) less_exp[of "Suc c"] by fastforce
  ultimately have d_lt_pow: "d < 2^(Suc c)" by linarith
  have pumped_eq: "?pumped = ?omega_word" using omega_accepting_run_pumping[OF run pq(1,3), unfolded A(3)] by blast
  have "\<not> 2^(Suc c) + d < p" "\<not> 2^(Suc c) + d < q + d" using pq q_lt_pow by linarith+
  hence "?pumped (2^(Suc c) + d) = ?omega_word (2^(Suc c) + d - d)" unfolding pump_omega_sequence_once_def d_def by presburger
  moreover have "2^(Suc c) + d - d = 2^(Suc c)" by simp
  moreover have "?omega_word (2^(Suc c)) = a" unfolding omega_word_power_of_two_def by metis
  ultimately have pumped_a: "?pumped (2^(Suc c) + d) = a" by argo
  have "?omega_word (2^(Suc c) + d) = b" using pow2_gap_not_pow2[OF d_pos d_lt_pow] unfolding omega_word_power_of_two_def d_def by presburger
  thus False using pumped_eq pumped_a assms by presburger
qed

theorem finite_omega_languages_not_implies_omega_regular:
  assumes "2 \<le> card \<Sigma>"
  shows "\<exists> L . finite L \<and> omega_language_well_defined L \<Sigma> \<and> L \<notin> omega_regular_languages \<Sigma>"
proof -
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  have "finite {omega_word_power_of_two a b}" by simp
  moreover have "omega_language_well_defined {omega_word_power_of_two a b} \<Sigma>" using var(1) omega_word_power_of_two_well_defined[OF var(2,3)] unfolding omega_language_well_defined_def omega_word_well_defined_def by auto
  ultimately show ?thesis using omega_word_power_of_two_not_omega_regular[OF var(4)] by blast
qed

theorem omega_language_well_defined_implies_omega_regular_small_alphabet:
  assumes "card \<Sigma> \<le> 1" "omega_language_well_defined L \<Sigma>"
  shows "L \<in> omega_regular_languages \<Sigma>"
proof (cases "card \<Sigma> = 0")
  case True
  have fin: "finite \<Sigma>" using assms(2) unfolding omega_language_well_defined_def by blast
  hence equi: "\<Sigma> = {}" using True by simp
  have "(alphabet_omega_RE (Omega_power Empty_set) \<subseteq> \<Sigma> \<and> finite \<Sigma>) \<and> omega_language_RE (Omega_power Empty_set) = L" using fin omega_power_language_of_empty_language[of "language_RE Empty_set"] assms(2)[unfolded equi omega_language_well_defined_empty_alphabet_iff] by simp
  thus ?thesis unfolding omega_regular_languages_def omega_RE_well_defined_def by blast
next
  case False
  have fin: "finite \<Sigma>" using assms(2) unfolding omega_language_well_defined_def by blast
  have card1: "card \<Sigma> = 1" using False assms(1) by simp
  obtain a where Sigma: "\<Sigma> = {a}" using card_1_singletonE[OF card1] .
  have "(alphabet_omega_RE (Omega_power Empty_set) \<subseteq> \<Sigma> \<and> finite \<Sigma>) \<and> omega_language_RE (Omega_power Empty_set) = {}" using fin omega_power_language_of_empty_language[of "language_RE Empty_set"] by simp
  hence empty: "{} \<in> omega_regular_languages \<Sigma>" unfolding omega_regular_languages_def omega_RE_well_defined_def by blast
  have "sigma_omega \<Sigma> = {\<lambda>n . a}" using omega_word_well_defined_singleton[of _ a] Sigma unfolding sigma_omega_def omega_word_well_defined_def by blast
  hence "{\<lambda>n . a} \<in> omega_regular_languages \<Sigma>" using sigma_omega_is_omega_regular[OF fin] by simp
  thus ?thesis using assms(2)[unfolded Sigma, unfolded omega_language_well_defined_singleton_alphabet_iff] empty by blast
qed

text \<open>Expressive power of omega-regular languages over alphabets\<close>
theorem omega_expressive_power_well_defined_vs_regular: "if card \<Sigma> \<le> 1 then omega_regular_languages \<Sigma> = {L . omega_language_well_defined L \<Sigma>} else omega_regular_languages \<Sigma> \<subset> {L . omega_language_well_defined L \<Sigma>}"
proof (cases "card \<Sigma> \<le> 1")
  case True thus ?thesis using omega_language_well_defined_implies_omega_regular_small_alphabet[OF True] omega_regular_languages_well_defined[of _ \<Sigma>] by auto
next
  case False
  hence leq: "2 \<le> card \<Sigma>" by simp
  have "\<exists> L . omega_language_well_defined L \<Sigma> \<and> L \<notin> omega_regular_languages \<Sigma>" using finite_omega_languages_not_implies_omega_regular[OF leq] by blast
  thus ?thesis using False omega_regular_languages_well_defined[of _ \<Sigma>] by auto
qed

end