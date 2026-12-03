theory finite_automata_general_language_constructions

imports finite_automata_expressive_power_constructions

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>An automaton accepting all finite words over an alphabet\<close>
definition sigma_star_automaton :: "'a alphabet \<Rightarrow> 's state \<Rightarrow> ('s, 'a) automaton" where "sigma_star_automaton \<Sigma> s = Automaton {s} \<Sigma> {(s, a, s) | a .  a \<in> \<Sigma>} s {s}"

lemma sigma_star_automaton_alphabet: "alphabet (sigma_star_automaton \<Sigma> s) = \<Sigma>"
  unfolding sigma_star_automaton_def by auto

proposition sigma_star_automaton_well_defined:
  assumes "finite \<Sigma>"
  shows "automaton_well_defined (sigma_star_automaton \<Sigma> s)"
  using assms unfolding sigma_star_automaton_def automaton_well_defined_def by auto

text \<open>Language equivalence of the sigma-star automaton\<close>
theorem sigma_star_automaton_language_correctness: "language_auto (sigma_star_automaton \<Sigma> s) = sigma_star \<Sigma>"
proof
  {
    fix word assume "word \<in> language_auto (sigma_star_automaton \<Sigma> s)"
    then obtain run where "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions (sigma_star_automaton \<Sigma> s)" unfolding language_auto_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def by blast
    hence "\<forall> i < length word . word ! i \<in> \<Sigma>" unfolding sigma_star_automaton_def by auto
    hence "word \<in> sigma_star \<Sigma>" unfolding sigma_star_def word_well_defined_def subset_iff in_set_conv_nth by blast
  }
  thus "language_auto (sigma_star_automaton \<Sigma> s) \<subseteq> sigma_star \<Sigma>" by blast
  {
    fix word assume assm: "word \<in> sigma_star \<Sigma>"
    let ?run = "replicate (Suc (length word)) s"
    have "length ?run = Suc (length word)" by simp
    moreover have "?run ! 0 = initial_state (sigma_star_automaton \<Sigma> s)" "?run !  0 \<in> states (sigma_star_automaton \<Sigma> s)"unfolding sigma_star_automaton_def by auto
    moreover {
      fix i assume i: "i < length word"
      hence less: "i < Suc (length word)" "Suc i < Suc (length word)" by auto
      have "word ! i \<in> \<Sigma>" using assm i unfolding sigma_star_def word_well_defined_def subset_iff in_set_conv_nth by blast
      hence "(?run ! i, word ! i, ?run ! Suc i) \<in> transitions (sigma_star_automaton \<Sigma> s)" using nth_replicate[OF less(1), of s] nth_replicate[OF less(2), of s] unfolding sigma_star_automaton_def by simp
   }
    ultimately have "run_well_defined ?run (sigma_star_automaton \<Sigma> s) word" unfolding run_well_defined_def pseudo_run_well_defined_def by auto
    moreover have "last ?run \<in> accepting_states (sigma_star_automaton \<Sigma> s)" unfolding sigma_star_automaton_def by simp
    ultimately have "word \<in> language_auto (sigma_star_automaton \<Sigma> s)" unfolding language_auto_def run_accepting_def by blast
  }
  thus "sigma_star \<Sigma> \<subseteq> language_auto (sigma_star_automaton \<Sigma> s)" by blast
qed

text \<open>Correctness of the sigma-star automaton construction\<close>
theorem sigma_star_automaton_correctness:
  assumes "finite \<Sigma>"
  shows "automaton_well_defined (sigma_star_automaton \<Sigma> s) \<and> alphabet (sigma_star_automaton \<Sigma> s) = \<Sigma> \<and> language_auto (sigma_star_automaton \<Sigma> s) = sigma_star \<Sigma>"
  using sigma_star_automaton_well_defined[OF assms, of s] sigma_star_automaton_alphabet[of \<Sigma> s] sigma_star_automaton_language_correctness[of \<Sigma> s] by blast

theorem existence_sigma_star_automaton_same_type:
  assumes "finite \<Sigma>"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = sigma_star \<Sigma>"
  using sigma_star_automaton_correctness[OF assms] by fast




text \<open>Complementation of deterministic and complete automata\<close>
definition complement_automaton :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) automaton" where 
  "complement_automaton \<A> = Automaton
    (states \<A>)
    (alphabet \<A>)
    (transitions \<A>)
    (initial_state \<A>)
    {s \<in> states \<A> . s \<notin> accepting_states \<A>}"

lemma complement_automaton_alphabet: "alphabet (complement_automaton \<A>) = alphabet \<A>"
  unfolding complement_automaton_def by auto

theorem complement_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (complement_automaton \<A>)"
  using assms unfolding complement_automaton_def automaton_well_defined_def by force

theorem complement_automaton_deterministic_complete_property:
  assumes "deterministic_complete_property \<A>"
  shows "deterministic_complete_property (complement_automaton \<A>)"
  using assms unfolding complement_automaton_def deterministic_complete_property_def by auto

proposition complement_complement_automaton:
  assumes "automaton_well_defined \<A>"
  shows "complement_automaton (complement_automaton \<A>) = \<A>"
  using assms unfolding complement_automaton_def automaton_well_defined_def by (cases \<A>) auto

proposition complement_automaton_run_iff: "run_well_defined run \<A> word \<longleftrightarrow> run_well_defined run (complement_automaton \<A>) word"
  unfolding complement_automaton_def run_well_defined_def pseudo_run_well_defined_def by auto

text \<open>Language equivalence of the complementation automaton\<close>
theorem complement_automaton_language_correctness:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "language_auto (complement_automaton \<A>) = complement_language (alphabet \<A>) (language_auto \<A>)"
proof -
  {
    fix word
    have "word \<in> language_auto (complement_automaton \<A>) \<longleftrightarrow> word \<in> complement_language (alphabet \<A>) (language_auto \<A>)"
    proof (cases "word_well_defined word (alphabet \<A>)")
      case True
      obtain run where run: "run_well_defined run \<A> word" "\<forall> run' . run_well_defined run' \<A> word \<longrightarrow> run' = run" using exists_unique_run_for_deterministic_complete_automaton[OF assms(1,2) True] by blast
      hence "word \<in> language_auto \<A> \<longleftrightarrow> last run \<in> accepting_states \<A>" "word \<in> language_auto (complement_automaton \<A>) \<longleftrightarrow> last run \<in> accepting_states (complement_automaton \<A>)" using complement_automaton_run_iff[of _ \<A> word] unfolding language_auto_def run_accepting_def by blast+
      thus ?thesis using True last_of_prun_is_state[OF assms(1) run(1)[unfolded run_well_defined_def]] unfolding complement_automaton_def complement_language_def sigma_star_def by auto
    next
      case False
      hence "word \<notin> language_auto (complement_automaton \<A>)" using word_in_language_automaton_well_defined[OF complement_automaton_well_defined[OF assms(1)], of word] unfolding complement_automaton_def by auto
      thus ?thesis using False unfolding complement_language_def sigma_star_def by auto
    qed
  }
  thus ?thesis by blast
qed

text \<open>Correctness of the complementation automaton construction\<close>
theorem complement_automaton_correctness:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>"
  shows "automaton_well_defined (complement_automaton \<A>) \<and> alphabet (complement_automaton \<A>) = alphabet \<A> \<and> language_auto (complement_automaton \<A>) = complement_language (alphabet \<A>) (language_auto \<A>)"
  using complement_automaton_well_defined[OF assms(1)] complement_automaton_alphabet[of \<A>] complement_automaton_language_correctness[OF assms] by blast

theorem existence_complement_automaton_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = complement_language (alphabet \<A>) (language_auto \<A>)"
  using existence_deterministic_complete_automaton_same_type[OF assms] complement_automaton_correctness by metis




text \<open>Since the intersection and union product automata differ only in their accepting states, we use a more general product automaton\<close>
definition product_automaton :: "('s, 'a) automaton \<Rightarrow> ('t , 'a) automaton \<Rightarrow> ('s \<times> 't) states \<Rightarrow> (('s \<times> 't), 'a) automaton" where
  "product_automaton \<A>1 \<A>2 F = Automaton
    {(s1, s2) . s1 \<in> states \<A>1 \<and> s2 \<in> states \<A>2}
    (alphabet \<A>1 \<inter> alphabet \<A>2)
    {((s1, t1), a, (s2, t2)) . (s1, a, s2) \<in> transitions \<A>1 \<and> (t1, a, t2) \<in> transitions \<A>2}
    (initial_state \<A>1, initial_state \<A>2)
    F"

text \<open>Product automaton for language intersection\<close>
definition intersection_automaton :: "('s, 'a) automaton \<Rightarrow> ('t , 'a) automaton \<Rightarrow> (('s \<times> 't), 'a) automaton" where "intersection_automaton \<A>1 \<A>2 = product_automaton \<A>1 \<A>2 {(s1, s2) . s1 \<in> accepting_states \<A>1 \<and> s2 \<in> accepting_states \<A>2}"

lemma intersection_automaton_alphabet: "alphabet (intersection_automaton \<A>1 \<A>2) = alphabet \<A>1 \<inter> alphabet \<A>2"
  unfolding intersection_automaton_def product_automaton_def by simp

lemma intersection_automaton_accepting_states_subset:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "accepting_states (intersection_automaton \<A>1 \<A>2) \<subseteq> states (intersection_automaton \<A>1 \<A>2)"
  using assms unfolding automaton_well_defined_def intersection_automaton_def product_automaton_def by auto

text \<open>Product automaton for language union\<close>
definition union_automaton :: "('s, 'a) automaton \<Rightarrow> ('t , 'a) automaton \<Rightarrow> (('s \<times> 't), 'a) automaton" where "union_automaton \<A>1 \<A>2 = product_automaton \<A>1 \<A>2 {(s1, s2) . s1 \<in> states \<A>1 \<and> s2 \<in> states \<A>2 \<and> (s1 \<in> accepting_states \<A>1 \<or> s2 \<in> accepting_states \<A>2)}"

lemma union_automaton_alphabet: "alphabet (union_automaton \<A>1 \<A>2) = alphabet \<A>1 \<inter> alphabet \<A>2"
  unfolding union_automaton_def product_automaton_def by simp

lemma union_automaton_accepting_states_subset:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "accepting_states (union_automaton \<A>1 \<A>2) \<subseteq> states (union_automaton \<A>1 \<A>2)"
  using assms unfolding automaton_well_defined_def union_automaton_def product_automaton_def by auto

text \<open>Inheritance of predicates from the general product automaton\<close>
theorem product_automaton_inheritance:
  assumes "\<forall> F . P (product_automaton \<A>1 \<A>2 F)"
  shows "P (intersection_automaton \<A>1 \<A>2) \<and> P (union_automaton \<A>1 \<A>2)"
  using assms unfolding intersection_automaton_def union_automaton_def by auto

text \<open>The product automaton is well-defined\<close>
theorem product_automaton_well_defined:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "accepting_states (product_automaton \<A>1 \<A>2 F) \<subseteq> states (product_automaton \<A>1 \<A>2 F)"
  shows "automaton_well_defined (product_automaton \<A>1 \<A>2 F)"
  using assms unfolding product_automaton_def automaton_well_defined_def by auto

text \<open>Hence, the intersection and union product automata are well-defined\<close>
corollary intersection_union_automata_well_defined:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined (intersection_automaton \<A>1 \<A>2) \<and> automaton_well_defined (union_automaton \<A>1 \<A>2)"
  using product_automaton_well_defined[OF assms intersection_automaton_accepting_states_subset[OF assms, unfolded intersection_automaton_def]] product_automaton_well_defined[OF assms union_automaton_accepting_states_subset[OF assms, unfolded union_automaton_def]] unfolding intersection_automaton_def union_automaton_def by blast

text \<open>The product automaton of two deterministic complete automata over the same alphabet is a deterministic complete automaton\<close>
theorem product_automaton_deterministic_complete_property:
  assumes "deterministic_complete_property \<A>1" "deterministic_complete_property \<A>2" "alphabet \<A>1 = alphabet \<A>2"
  shows "deterministic_complete_property (product_automaton \<A>1 \<A>2 F)"
proof -
  {
    fix s1 s2 a assume "(s1, s2) \<in> states (product_automaton \<A>1 \<A>2 F) \<and> a \<in> alphabet (product_automaton \<A>1 \<A>2 F)"
    hence props: "s1 \<in> states \<A>1" "s2 \<in> states \<A>2" "a \<in> alphabet \<A>1" "a \<in> alphabet \<A>2" using assms(3) unfolding product_automaton_def by auto
    have "\<exists>! t1 \<in> states \<A>1 . (s1, a, t1) \<in> transitions \<A>1" "\<exists>! t2 \<in> states \<A>2 . (s2, a, t2) \<in> transitions \<A>2" using assms(1,2) props unfolding deterministic_complete_property_def by auto
    hence "\<exists>! t \<in> states (product_automaton \<A>1 \<A>2 F) . ((s1, s2), a, t) \<in> transitions (product_automaton \<A>1 \<A>2 F)" unfolding product_automaton_def by auto
  }
  thus ?thesis unfolding deterministic_complete_property_def by force
qed

text \<open>Hence, the intersection and union product automata of two deterministic complete automata over the same alphabet are deterministic complete automata\<close>
corollary intersection_union_automata_deterministic_complete_property:
  assumes "deterministic_complete_property \<A>1" "deterministic_complete_property \<A>2" "alphabet \<A>1 = alphabet \<A>2"
  shows "deterministic_complete_property (intersection_automaton \<A>1 \<A>2) \<and> deterministic_complete_property (union_automaton \<A>1 \<A>2)"
  using product_automaton_inheritance[of deterministic_complete_property \<A>1 \<A>2] product_automaton_deterministic_complete_property[OF assms] by blast

theorem intersection_automaton_language_left: "language_auto \<A>1 \<inter> language_auto \<A>2 \<subseteq> language_auto (intersection_automaton \<A>1 \<A>2)"
proof
  fix word assume "word \<in> language_auto \<A>1 \<inter> language_auto \<A>2"
  then obtain run1 run2 where runs: "pseudo_run_well_defined run1 \<A>1 (initial_state \<A>1) word" "last run1 \<in> accepting_states \<A>1" "pseudo_run_well_defined run2 \<A>2 (initial_state \<A>2) word" "last run2 \<in> accepting_states \<A>2" unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  have props: "run1 \<noteq> []" "run2 \<noteq> []" "length run1 = length run2" using runs(1,3) unfolding pseudo_run_well_defined_def by force+
  have "last (zip run1 run2) \<in> accepting_states (intersection_automaton \<A>1 \<A>2)" using last_zip[OF props] runs(2,4) unfolding intersection_automaton_def product_automaton_def by auto
  moreover have "run_well_defined (zip run1 run2) (intersection_automaton \<A>1 \<A>2) word" using runs(1,3) unfolding pseudo_run_well_defined_def intersection_automaton_def product_automaton_def run_well_defined_def by simp
  ultimately show "word \<in> language_auto (intersection_automaton \<A>1 \<A>2)" unfolding language_auto_def run_accepting_def by blast
qed

theorem intersection_automaton_language_right: "language_auto (intersection_automaton \<A>1 \<A>2) \<subseteq> language_auto \<A>1 \<inter> language_auto \<A>2"
proof
  fix word assume "word \<in> language_auto (intersection_automaton \<A>1 \<A>2)"
  then obtain run where run: "pseudo_run_well_defined run (product_automaton \<A>1 \<A>2 (accepting_states (intersection_automaton \<A>1 \<A>2))) (initial_state \<A>1, initial_state \<A>2) word" "last run \<in> accepting_states (intersection_automaton \<A>1 \<A>2)" unfolding language_auto_def run_accepting_def run_well_defined_def intersection_automaton_def product_automaton_def by force
  have nonempty: "run \<noteq> []" using run(1) unfolding pseudo_run_well_defined_def by force
  have "last run = (last (map fst run), last (map snd run))" using last_map[OF nonempty, of fst] last_map[OF nonempty, of snd] by auto
  hence "last (map fst run) \<in> accepting_states \<A>1" "last (map snd run) \<in> accepting_states \<A>2" using run(2) unfolding intersection_automaton_def product_automaton_def by auto
  moreover have "run_well_defined (map fst run) \<A>1 word" "run_well_defined (map snd run) \<A>2 word" using run(1) unfolding pseudo_run_well_defined_def intersection_automaton_def product_automaton_def run_well_defined_def by force+
  ultimately show "word \<in> language_auto \<A>1 \<inter> language_auto \<A>2" unfolding language_auto_def run_accepting_def by blast
qed

text \<open>Language equivalence of the intersection automaton\<close>
theorem intersection_automaton_language_correctness: "language_auto (intersection_automaton \<A>1 \<A>2) = language_auto \<A>1 \<inter> language_auto \<A>2"
  using intersection_automaton_language_left[of \<A>1 \<A>2] intersection_automaton_language_right[of \<A>1 \<A>2] by blast

text \<open>Correctness of the intersection automaton construction\<close>
theorem intersection_automaton_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined (intersection_automaton \<A>1 \<A>2) \<and> alphabet (intersection_automaton \<A>1 \<A>2) = alphabet \<A>1 \<inter> alphabet \<A>2 \<and> language_auto (intersection_automaton \<A>1 \<A>2) = language_auto \<A>1 \<inter> language_auto \<A>2"
  using intersection_union_automata_well_defined[OF assms, THEN conjunct1] intersection_automaton_alphabet[of \<A>1 \<A>2] intersection_automaton_language_correctness[of \<A>1 \<A>2] by auto

theorem existence_intersection_automaton_same_type:
  assumes "automaton_well_defined (\<A>1 :: ('t, 'a) automaton)" "automaton_well_defined (\<A>2 :: ('r, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = alphabet \<A>1 \<inter> alphabet \<A>2 \<and> language_auto \<A> = language_auto \<A>1 \<inter> language_auto \<A>2"
  using existence_soft_iso_automaton_language[OF _ assms(3), of "intersection_automaton \<A>1 \<A>2"] intersection_automaton_correctness[OF assms(1,2)] by simp

text \<open>For union, an accepting run of either component can be extended to an accepting run of the product automaton, provided both automata use the same alphabet\<close>
lemma union_automaton_language_left1:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "deterministic_complete_property \<A>2" "alphabet \<A>1 = alphabet \<A>2"
  shows "language_auto \<A>1 \<subseteq> language_auto (union_automaton \<A>1 \<A>2)"
proof
  fix word assume "word \<in> language_auto \<A>1"
  then obtain run1 where run1: "pseudo_run_well_defined run1 \<A>1 (initial_state \<A>1) word" "last run1 \<in> accepting_states \<A>1" unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  obtain run2 where run2: "pseudo_run_well_defined run2 \<A>2 (initial_state \<A>2) word" using exists_unique_run_for_deterministic_complete_automaton[OF assms(2,3) well_defined_implies_word_well_defined[OF assms(1) run1(1), unfolded assms(4)]] unfolding run_well_defined_def by blast
  hence props: "run1 \<noteq> []" "run2 \<noteq> []" "length run1 = length run2" using run1(1) unfolding pseudo_run_well_defined_def by auto 
  have "last (zip run1 run2) \<in> accepting_states (union_automaton \<A>1 \<A>2)" using last_zip[OF props] run1(2) last_of_prun_is_state[OF assms(2) run2] assms(1) unfolding union_automaton_def product_automaton_def automaton_well_defined_def by fastforce
  moreover have "run_well_defined (zip run1 run2) (union_automaton \<A>1 \<A>2) word" using run1(1) run2 unfolding pseudo_run_well_defined_def union_automaton_def product_automaton_def run_well_defined_def by simp
  ultimately show "word \<in> language_auto (union_automaton \<A>1 \<A>2)" unfolding language_auto_def run_accepting_def by blast
qed

lemma union_automaton_language_left2:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "deterministic_complete_property \<A>1" "alphabet \<A>1 = alphabet \<A>2"
  shows "language_auto \<A>2 \<subseteq> language_auto (union_automaton \<A>1 \<A>2)"
proof
  fix word assume "word \<in> language_auto \<A>2"
  then obtain run2 where run2: "pseudo_run_well_defined run2 \<A>2 (initial_state \<A>2) word" "last run2 \<in> accepting_states \<A>2" unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  obtain run1 where run1: "pseudo_run_well_defined run1 \<A>1 (initial_state \<A>1) word" using exists_unique_run_for_deterministic_complete_automaton[OF assms(1,3) well_defined_implies_word_well_defined[OF assms(2) run2(1), folded assms(4)]] unfolding run_well_defined_def by blast
  hence props: "run1 \<noteq> []" "run2 \<noteq> []" "length run1 = length run2" using run2(1) unfolding pseudo_run_well_defined_def by auto
  have "last (zip run1 run2) \<in> accepting_states (union_automaton \<A>1 \<A>2)" using last_zip[OF props] run2(2) last_of_prun_is_state[OF assms(1) run1] assms(2) unfolding union_automaton_def product_automaton_def automaton_well_defined_def by auto
  moreover have "run_well_defined (zip run1 run2) (union_automaton \<A>1 \<A>2) word" using run1 run2(1) unfolding pseudo_run_well_defined_def union_automaton_def product_automaton_def run_well_defined_def by simp
  ultimately show "word \<in> language_auto (union_automaton \<A>1 \<A>2)" unfolding language_auto_def run_accepting_def by blast
qed

theorem union_automaton_language_left:
  assumes "automaton_well_defined \<A>1" "deterministic_complete_property \<A>1" "automaton_well_defined \<A>2" "deterministic_complete_property \<A>2" "alphabet \<A>1 = alphabet \<A>2"
  shows "language_auto \<A>1 \<union> language_auto \<A>2 \<subseteq> language_auto (union_automaton \<A>1 \<A>2)"
  using union_automaton_language_left1[OF assms(1,3-5)] union_automaton_language_left2[OF assms(1,3,2,5)] by blast

theorem union_automaton_language_right: "language_auto (union_automaton \<A>1 \<A>2) \<subseteq> language_auto \<A>1 \<union> language_auto \<A>2"
proof
  fix word assume "word \<in> language_auto (union_automaton \<A>1 \<A>2)"
  then obtain run where run: "pseudo_run_well_defined run (product_automaton \<A>1 \<A>2 (accepting_states (union_automaton \<A>1 \<A>2))) (initial_state \<A>1, initial_state \<A>2) word" "last run \<in> accepting_states (union_automaton \<A>1 \<A>2)" unfolding language_auto_def run_accepting_def run_well_defined_def union_automaton_def product_automaton_def by force
  have nonempty: "run \<noteq> []" using run(1) unfolding pseudo_run_well_defined_def by fastforce
  have "last run = (last (map fst run), last (map snd run))" using last_map[OF nonempty, of fst] last_map[OF nonempty, of snd] by auto
  hence "last (map fst run) \<in> accepting_states \<A>1 \<or> last (map snd run) \<in> accepting_states \<A>2" using run(2) unfolding union_automaton_def product_automaton_def by auto
  moreover have "run_well_defined (map fst run) \<A>1 word" "run_well_defined (map snd run) \<A>2 word" using run(1) unfolding pseudo_run_well_defined_def intersection_automaton_def product_automaton_def run_well_defined_def by force+
  ultimately show "word \<in> language_auto \<A>1 \<union> language_auto \<A>2" unfolding language_auto_def run_accepting_def by blast
qed

text \<open>Language equivalence of the union automaton\<close>
theorem union_automaton_language_correctness:
  assumes "automaton_well_defined \<A>1" "deterministic_complete_property \<A>1" "automaton_well_defined \<A>2" "deterministic_complete_property \<A>2" "alphabet \<A>1 = alphabet \<A>2"
  shows "language_auto (union_automaton \<A>1 \<A>2) = language_auto \<A>1 \<union> language_auto \<A>2"
  using union_automaton_language_left[OF assms] union_automaton_language_right[of \<A>1 \<A>2] by blast

text \<open>Correctness of the union automaton construction\<close>
theorem union_automaton_correctness:
  assumes "automaton_well_defined \<A>1" "deterministic_complete_property \<A>1" "automaton_well_defined \<A>2" "deterministic_complete_property \<A>2" "alphabet \<A>1 = alphabet \<A>2"
  shows "automaton_well_defined (union_automaton \<A>1 \<A>2) \<and> alphabet (union_automaton \<A>1 \<A>2) = alphabet \<A>1 \<and> language_auto (union_automaton \<A>1 \<A>2) = language_auto \<A>1 \<union> language_auto \<A>2"
  using intersection_union_automata_well_defined[OF assms(1,3), THEN conjunct2] union_automaton_alphabet[of \<A>1 \<A>2] assms(5) union_automaton_language_correctness[OF assms] by blast

theorem existence_union_automaton_from_deterministic_complete_same_type:
  assumes "automaton_well_defined (\<A>1 :: ('t, 'a) automaton)" "deterministic_complete_property \<A>1" "automaton_well_defined (\<A>2 :: ('r, 'a) automaton)" "deterministic_complete_property \<A>2" "alphabet \<A>1 = alphabet \<A>2" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = alphabet \<A>1 \<and> language_auto \<A> = language_auto \<A>1 \<union> language_auto \<A>2"
  using existence_soft_iso_automaton_language[OF _ assms(6), of "union_automaton \<A>1 \<A>2"] union_automaton_correctness[OF assms(1-5)] by auto 

theorem existence_union_automaton_same_type:
  assumes "automaton_well_defined (\<A>1 :: ('t, 'a) automaton)" "automaton_well_defined (\<A>2 :: ('r, 'a) automaton)" "alphabet \<A>1 = alphabet \<A>2" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = alphabet \<A>1 \<and> language_auto \<A> = language_auto \<A>1 \<union> language_auto \<A>2"
proof -
  obtain \<A>1' :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1'" "deterministic_complete_property \<A>1'" "alphabet \<A>1' = alphabet \<A>1" "language_auto \<A>1' = language_auto \<A>1" using existence_deterministic_complete_automaton_same_type[OF assms(1,4)] by auto
  obtain \<A>2' :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2'" "deterministic_complete_property \<A>2'" "alphabet \<A>2' = alphabet \<A>2" "language_auto \<A>2' = language_auto \<A>2" using existence_deterministic_complete_automaton_same_type[OF assms(2,4)] by auto
  have props: "alphabet \<A>1' = alphabet \<A>2'" "language_auto \<A>1' \<union> language_auto \<A>2' = language_auto \<A>1 \<union> language_auto \<A>2" using A1(3,4) A2(3,4) assms(3) by auto
  show ?thesis using existence_union_automaton_from_deterministic_complete_same_type[OF A1(1,2) A2(1,2) props(1) assms(4), unfolded props(2) A1(3)] . 
qed

text \<open>Alternative union construction using automata with multiple initial states\<close>
definition union_automaton_multi_helper :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) automaton \<Rightarrow> ('s, 'a) multi_initial_automaton" where
  "union_automaton_multi_helper \<A>1 \<A>2 = Multi_Initial_Automaton
    (states \<A>1 \<union> states \<A>2)
    (alphabet \<A>1 \<union> alphabet \<A>2)
    (transitions \<A>1 \<union> transitions \<A>2)
    {initial_state \<A>1, initial_state \<A>2}
    (accepting_states \<A>1 \<union> accepting_states \<A>2)"

proposition union_automaton_multi_helper_well_defined:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined_multi (union_automaton_multi_helper \<A>1 \<A>2)"
  using assms unfolding union_automaton_multi_helper_def automaton_well_defined_def automaton_well_defined_multi_def by auto

definition union_automaton_multi :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) automaton \<Rightarrow> ('s \<times> nat, 'a) multi_initial_automaton" where "union_automaton_multi \<A>1 \<A>2 = union_automaton_multi_helper (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) (type_encode_automaton \<A>2 (cross_renaming_iso 2) id)"

lemma union_automaton_multi_alphabet: "alphabet_multi (union_automaton_multi \<A>1 \<A>2) = alphabet \<A>1 \<union> alphabet \<A>2"
  using type_encode_automaton_alphabet_soft[of \<A>1 "cross_renaming_iso 1"] type_encode_automaton_alphabet_soft[of \<A>2 "cross_renaming_iso 2"] unfolding union_automaton_multi_helper_def union_automaton_multi_def by auto

proposition union_automaton_multi_well_defined:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined_multi (union_automaton_multi \<A>1 \<A>2)"
  using union_automaton_multi_helper_well_defined[OF cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] cross_renaming_iso_automaton_well_defined[OF assms(2), of 2]] unfolding union_automaton_multi_def .

lemma union_automaton_multi_language_left1:
  assumes "automaton_well_defined \<A>1"
  shows "language_auto \<A>1 \<subseteq> language_auto_multi (union_automaton_multi \<A>1 \<A>2)"
proof
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  fix word assume "word \<in> language_auto \<A>1"
  hence "word \<in> language_auto ?\<A>1" unfolding cross_renaming_iso_automaton_language_correctness_soft[OF assms, of 1] .
  then obtain run where "pseudo_run_well_defined run ?\<A>1 (initial_state ?\<A>1) word" "last run \<in> accepting_states ?\<A>1" unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  hence "run_well_defined_multi run (union_automaton_multi \<A>1 \<A>2) word" "last run \<in> accepting_states_multi (union_automaton_multi \<A>1 \<A>2)" unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def pseudo_run_well_defined_def union_automaton_multi_def union_automaton_multi_helper_def by auto
  thus "word \<in> language_auto_multi (union_automaton_multi \<A>1 \<A>2)" unfolding language_auto_multi_def run_accepting_multi_def by blast
qed

lemma union_automaton_multi_language_left2:
  assumes "automaton_well_defined \<A>2"
  shows "language_auto \<A>2 \<subseteq> language_auto_multi (union_automaton_multi \<A>1 \<A>2)"
proof
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  fix word assume "word \<in> language_auto \<A>2"
  hence "word \<in> language_auto ?\<A>2" unfolding cross_renaming_iso_automaton_language_correctness_soft[OF assms, of 2] .
  then obtain run where "pseudo_run_well_defined run ?\<A>2 (initial_state ?\<A>2) word" "last run \<in> accepting_states ?\<A>2" unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  hence "run_well_defined_multi run (union_automaton_multi \<A>1 \<A>2) word" "last run \<in> accepting_states_multi (union_automaton_multi \<A>1 \<A>2)" unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def pseudo_run_well_defined_def union_automaton_multi_def union_automaton_multi_helper_def by auto
  thus "word \<in> language_auto_multi (union_automaton_multi \<A>1 \<A>2)" unfolding language_auto_multi_def run_accepting_multi_def by blast
qed

theorem union_automaton_multi_language_left:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "language_auto \<A>1 \<union> language_auto \<A>2 \<subseteq> language_auto_multi (union_automaton_multi \<A>1 \<A>2)"
  using union_automaton_multi_language_left1[OF assms(1), of \<A>2] union_automaton_multi_language_left2[OF assms(2), of \<A>1] by auto

lemma union_automaton_multi_helper_pseudo_run_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "states \<A>1 \<inter> states \<A>2 = {}" "pseudo_run_well_defined_multi prun (union_automaton_multi_helper \<A>1 \<A>2) s word" "last prun \<in> states \<A>1"
  shows "pseudo_run_well_defined prun \<A>1 s word"
using assms(4,5) proof (induction word arbitrary: prun s rule: rev_induct)
  case Nil
  hence "prun = [s]" unfolding pseudo_run_well_defined_multi_def by (cases prun) auto
  thus ?case using Nil.prems(2) unfolding pseudo_run_well_defined_def by auto
next
  case (snoc a word)
  have nonempty: "prun \<noteq> []" using snoc.prems(1) unfolding pseudo_run_well_defined_multi_def by auto
  hence prem: "pseudo_run_well_defined_multi (butlast prun @ [last prun]) (union_automaton_multi_helper \<A>1 \<A>2) s (word @ [a])" using snoc.prems(1) by simp
  have step: "pseudo_run_well_defined_multi (butlast prun) (union_automaton_multi_helper \<A>1 \<A>2) s word" "(last (butlast prun), a, last prun) \<in> transitions_multi (union_automaton_multi_helper \<A>1 \<A>2)" using prun_well_defined_snoc_multi[OF prem] by auto
  have "last prun \<notin> states \<A>2" using snoc.prems(2) assms(3) by blast
  hence trans: "(last (butlast prun), a, last prun) \<in> transitions \<A>1" using step(2) transition_components_well_defined[OF assms(2)] unfolding union_automaton_multi_helper_def by auto
  show ?case using prun_well_defined_induction_snoc[OF snoc.IH[OF step(1) transition_components_well_defined[OF assms(1) trans, THEN conjunct1]] trans] nonempty by simp
qed

theorem union_automaton_multi_pseudo_run_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "pseudo_run_well_defined_multi prun (union_automaton_multi \<A>1 \<A>2) s word"
  shows "pseudo_run_well_defined prun (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) s word \<or> pseudo_run_well_defined prun (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) s word"
proof -
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  have "last prun \<in> states ?\<A>1 \<union> states ?\<A>2" using last_of_prun_is_state_multi[OF union_automaton_multi_well_defined[OF assms(1,2)] assms(3)] unfolding union_automaton_multi_def union_automaton_multi_helper_def by auto
  thus ?thesis
  proof
    assume assm: "last prun \<in> states ?\<A>1"
    show ?thesis using union_automaton_multi_helper_pseudo_run_right[OF cross_renaming_iso_automaton_well_defined[OF assms(1)] cross_renaming_iso_automaton_well_defined[OF assms(2)] cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] assms(3)[unfolded union_automaton_multi_def] assm] by auto
  next
    assume assm: "last prun \<in> states ?\<A>2"
    have disj: "states ?\<A>2 \<inter> states ?\<A>1 = {}" using cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] by blast
    have "union_automaton_multi_helper ?\<A>1 ?\<A>2 = union_automaton_multi_helper ?\<A>2 ?\<A>1" unfolding union_automaton_multi_helper_def by blast
    hence prun: "pseudo_run_well_defined_multi prun (union_automaton_multi_helper ?\<A>2 ?\<A>1) s word" using assms(3) unfolding union_automaton_multi_def by auto
    show ?thesis using union_automaton_multi_helper_pseudo_run_right[OF cross_renaming_iso_automaton_well_defined[OF assms(2)] cross_renaming_iso_automaton_well_defined[OF assms(1)] disj prun assm] by blast
  qed
qed

theorem union_automaton_multi_run_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2" "run_well_defined_multi run (union_automaton_multi \<A>1 \<A>2) word"
  shows "run_well_defined run (type_encode_automaton \<A>1 (cross_renaming_iso 1) id) word \<or> run_well_defined run (type_encode_automaton \<A>2 (cross_renaming_iso 2) id) word"
proof -
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  have prun: "pseudo_run_well_defined_multi run (union_automaton_multi \<A>1 \<A>2) (run ! 0) word" "run ! 0 = initial_state ?\<A>1 \<or> run ! 0 = initial_state ?\<A>2" using assms(3) unfolding run_well_defined_multi_def union_automaton_multi_def union_automaton_multi_helper_def by auto
  show ?thesis
  proof (cases "pseudo_run_well_defined run ?\<A>1 (run ! 0) word")
    case True
    hence "run ! 0 \<in> states ?\<A>1" unfolding pseudo_run_well_defined_def by blast
    hence "run ! 0 = initial_state ?\<A>1" using prun(2) cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] unfolding automaton_well_defined_def by fastforce
    thus ?thesis using True unfolding run_well_defined_def by simp
  next
    case False
    hence prun2: "pseudo_run_well_defined run ?\<A>2 (run ! 0) word" using union_automaton_multi_pseudo_run_right[OF assms(1,2) prun(1)] by blast
    hence "run ! 0 \<in> states ?\<A>2" unfolding pseudo_run_well_defined_def by blast
    hence "run ! 0 = initial_state ?\<A>2" using prun(2) cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] unfolding automaton_well_defined_def by fastforce
    thus ?thesis using prun2 unfolding run_well_defined_def by simp
  qed
qed

theorem union_automaton_multi_language_right:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "language_auto_multi (union_automaton_multi \<A>1 \<A>2) \<subseteq> language_auto \<A>1 \<union> language_auto \<A>2"
proof
  let ?\<A>1 = "type_encode_automaton \<A>1 (cross_renaming_iso 1) id"
  let ?\<A>2 = "type_encode_automaton \<A>2 (cross_renaming_iso 2) id"
  fix word assume "word \<in> language_auto_multi (union_automaton_multi \<A>1 \<A>2)"
  then obtain run where run: "run_well_defined_multi run (union_automaton_multi \<A>1 \<A>2) word" "last run \<in> accepting_states_multi (union_automaton_multi \<A>1 \<A>2)" unfolding language_auto_multi_def run_accepting_multi_def by blast
  have acc: "last run \<in> accepting_states ?\<A>1 \<or> last run \<in> accepting_states ?\<A>2" using run(2) unfolding union_automaton_multi_def union_automaton_multi_helper_def by auto
  show "word \<in> language_auto \<A>1 \<union> language_auto \<A>2"
  proof (cases "run_well_defined run ?\<A>1 word")
    case True
    have "last run \<notin> accepting_states ?\<A>2" using last_of_prun_is_state[OF cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] True[unfolded run_well_defined_def]] cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] unfolding automaton_well_defined_def by blast
    hence "word \<in> language_auto ?\<A>1" using True acc unfolding language_auto_def run_accepting_def by blast
    thus ?thesis using cross_renaming_iso_automaton_language_correctness_soft[OF assms(1), of 1] by blast
  next
    case False
    hence run2: "run_well_defined run ?\<A>2 word" using union_automaton_multi_run_right[OF assms run(1)] by blast   
    have "last run \<notin> accepting_states ?\<A>1" using last_of_prun_is_state[OF cross_renaming_iso_automaton_well_defined[OF assms(2), of 2] run2[unfolded run_well_defined_def]] cross_renaming_iso_automaton_well_defined[OF assms(1), of 1] cross_renaming_iso_intersection_empty[of \<A>1 \<A>2] unfolding automaton_well_defined_def by blast
    hence "word \<in> language_auto ?\<A>2" using run2 acc unfolding language_auto_def run_accepting_def by blast
    thus ?thesis using cross_renaming_iso_automaton_language_correctness_soft[OF assms(2), of 2] by blast
  qed
qed

text \<open>Language equivalence of the union automaton with multiple initial states\<close>
theorem union_automaton_multi_language_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "language_auto_multi (union_automaton_multi \<A>1 \<A>2) = language_auto \<A>1 \<union> language_auto \<A>2"
  using union_automaton_multi_language_left[OF assms] union_automaton_multi_language_right[OF assms] by blast

text \<open>Correctness of the union automaton construction with multiple initial states\<close>
theorem union_automaton_multi_correctness:
  assumes "automaton_well_defined \<A>1" "automaton_well_defined \<A>2"
  shows "automaton_well_defined_multi (union_automaton_multi \<A>1 \<A>2) \<and> alphabet_multi (union_automaton_multi \<A>1 \<A>2) = alphabet \<A>1 \<union> alphabet \<A>2 \<and> language_auto_multi (union_automaton_multi \<A>1 \<A>2) = language_auto \<A>1 \<union> language_auto \<A>2"
  using union_automaton_multi_well_defined[OF assms] union_automaton_multi_alphabet[of \<A>1 \<A>2] union_automaton_multi_language_correctness[OF assms] by blast

theorem existence_union_automaton_from_multi_same_type:
  assumes "automaton_well_defined (\<A>1 :: ('t, 'a) automaton)" "automaton_well_defined (\<A>2 :: ('r, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = alphabet \<A>1 \<union> alphabet \<A>2 \<and> language_auto \<A> = language_auto \<A>1 \<union> language_auto \<A>2"
proof -
  obtain \<A>1' :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1'" "alphabet \<A>1' = alphabet \<A>1" "language_auto \<A>1' = language_auto \<A>1" using existence_soft_iso_automaton_language[OF assms(1,3)] by blast
  obtain \<A>2' :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2'" "alphabet \<A>2' = alphabet \<A>2" "language_auto \<A>2' = language_auto \<A>2" using existence_soft_iso_automaton_language[OF assms(2,3)] by blast
  have props: "automaton_well_defined (multi_initial_to_automaton (union_automaton_multi \<A>1' \<A>2'))" "alphabet (multi_initial_to_automaton (union_automaton_multi \<A>1' \<A>2')) = alphabet \<A>1 \<union> alphabet \<A>2" "language_auto (multi_initial_to_automaton (union_automaton_multi \<A>1' \<A>2')) = language_auto \<A>1 \<union> language_auto \<A>2" using multi_initial_to_automaton_correctness[OF union_automaton_multi_well_defined[OF A1(1) A2(1)]] union_automaton_multi_correctness[OF A1(1) A2(1)] A1(2,3) A2(2,3) by auto
  thus ?thesis using existence_soft_iso_automaton_language[OF props(1) assms(3)] by auto
qed




text \<open>Reversal of languages\<close>
definition reversal_language :: "'a language \<Rightarrow> 'a language" where "reversal_language L = image rev L"

proposition reversal_language_well_defined_iff: "language_well_defined (reversal_language L) \<Sigma> \<longleftrightarrow> language_well_defined L \<Sigma>"
  unfolding reversal_language_def language_well_defined_def word_well_defined_def by force

proposition reversal_language_involution: "reversal_language (reversal_language L) = L"
  unfolding reversal_language_def by force

proposition reversal_language_symmetry:  "L1 = reversal_language L2 \<longleftrightarrow> reversal_language L1 = L2"
  using reversal_language_involution[of L1] reversal_language_involution[of L2] by blast

text \<open>Transformation of an automaton into its reversal automaton with multiple initial states\<close>
definition reversal_automaton :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) multi_initial_automaton" where
  "reversal_automaton \<A> = Multi_Initial_Automaton
    (states \<A>)
    (alphabet \<A>)
    {(s2, a, s1) . (s1, a, s2) \<in> transitions \<A>}
    (accepting_states \<A>)
    {initial_state \<A>}"

lemma reversal_automaton_alphabet: "alphabet_multi (reversal_automaton \<A>) = alphabet \<A>"
  unfolding reversal_automaton_def by auto

proposition reversal_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined_multi (reversal_automaton \<A>)"
  using assms unfolding automaton_well_defined_def automaton_well_defined_multi_def reversal_automaton_def by auto

definition reversal_automaton_multi :: "('s, 'a) multi_initial_automaton \<Rightarrow> ('s, 'a) automaton" where
  "reversal_automaton_multi \<A> = Automaton
    (states_multi \<A>)
    (alphabet_multi \<A>)
    {(s2, a, s1) . (s1, a, s2) \<in> transitions_multi \<A>}
    (THE s . s \<in> accepting_states_multi \<A>)
    (initial_states_multi \<A>)"

proposition reversal_automaton_multi_well_defined:
  assumes "automaton_well_defined_multi \<A>" "card (accepting_states_multi \<A>) = 1"
  shows "automaton_well_defined (reversal_automaton_multi \<A>)"
proof -
  obtain s where s: "accepting_states_multi \<A> = {s}" using card_1_singletonE[OF assms(2)] by blast
  hence "(THE s . s \<in> accepting_states_multi \<A>) = s" by simp
  thus ?thesis using assms(1) s unfolding reversal_automaton_multi_def automaton_well_defined_multi_def automaton_well_defined_def by auto
qed

proposition reversal_reversal_automaton: "reversal_automaton_multi (reversal_automaton \<A>) = \<A>"
  unfolding reversal_automaton_multi_def reversal_automaton_def by (cases \<A>) auto

lemma reversal_automaton_pseudo_run_left:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> (prun ! 0) word"
  shows "pseudo_run_well_defined_multi (rev prun) (reversal_automaton \<A>) (rev prun ! 0) (rev word)"
using assms(2) proof (induction word arbitrary: prun rule: rev_induct)
  case Nil
  then obtain s where s: "prun = [s]" unfolding pseudo_run_well_defined_def by (cases prun) auto
  hence "s \<in> states \<A>" using Nil unfolding pseudo_run_well_defined_def by auto
  thus ?case using s unfolding pseudo_run_well_defined_multi_def reversal_automaton_def by auto
next
  case (snoc a word)
  have nonempty: "prun \<noteq> []" "rev prun \<noteq> []" using snoc.prems unfolding pseudo_run_well_defined_def by force+
  have prem: "pseudo_run_well_defined (butlast prun @ [last prun]) \<A> (prun ! 0) (word @ [a])" using snoc.prems nonempty(1) by simp
  have step: "pseudo_run_well_defined (butlast prun) \<A> (prun ! 0) word" "(last (butlast prun), a, last prun) \<in> transitions \<A>" using prun_well_defined_snoc[OF prem] by auto
  have prun': "pseudo_run_well_defined (butlast prun) \<A> (butlast prun ! 0) word" using step(1) unfolding pseudo_run_well_defined_def by simp
  hence nonempty': "rev (butlast prun) \<noteq> []" unfolding pseudo_run_well_defined_def by force
  have trans: "(last prun, a, rev (butlast prun) ! 0) \<in> transitions_multi (reversal_automaton \<A>)" using step(2)[unfolded hd_conv_nth[OF nonempty', unfolded hd_rev[of "butlast prun"]]] unfolding reversal_automaton_def by auto
  have rev_prun: "rev prun = last prun # rev (butlast prun)" using nonempty(1) by simp
  have rev_word: "rev (word @ [a]) = a # rev word" by simp
  show ?case using prun_well_defined_induction_cons_multi[OF reversal_automaton_well_defined[OF assms(1)] snoc.IH[OF prun'] trans, folded rev_prun rev_word hd_rev[of prun, unfolded hd_conv_nth[OF nonempty(2)]]] .
qed

theorem reversal_automaton_language_left:
  assumes "automaton_well_defined \<A>"
  shows "reversal_language (language_auto \<A>) \<subseteq> language_auto_multi (reversal_automaton \<A>)"
proof
  fix word assume "word \<in> reversal_language (language_auto \<A>)"
  then obtain word' run where run: "word = rev word'" "pseudo_run_well_defined run \<A> (initial_state \<A>) word'" "last run \<in> accepting_states \<A>" unfolding reversal_language_def language_auto_def run_accepting_def run_well_defined_def by blast
  have nonempty: "run \<noteq> []" "rev run \<noteq> []" "run ! 0 = initial_state \<A>" using run(2) unfolding pseudo_run_well_defined_def by force+
  have "last (rev run) = initial_state \<A>" "rev run ! 0 = last run" using nonempty(3)[folded hd_conv_nth[OF nonempty(1)]] hd_rev[of "rev run"] hd_conv_nth[OF nonempty(2), unfolded hd_rev[of run]] by auto
  hence "rev run ! 0 \<in> initial_states_multi (reversal_automaton \<A>)" "last (rev run) \<in> accepting_states_multi (reversal_automaton \<A>)" using run(3) unfolding reversal_automaton_def by auto
  hence "run_accepting_multi (rev run) (reversal_automaton \<A>) word" using reversal_automaton_pseudo_run_left[OF assms run(2)[folded nonempty(3)], folded run(1)] unfolding run_accepting_multi_def run_well_defined_multi_def by blast
  thus "word \<in> language_auto_multi (reversal_automaton \<A>)" unfolding language_auto_multi_def by blast
qed

lemma reversal_automaton_pseudo_run_right:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined_multi prun (reversal_automaton \<A>) (prun ! 0) word"
  shows "pseudo_run_well_defined (rev prun) \<A> (rev prun ! 0) (rev word)"
using assms(2) proof (induction word arbitrary: prun rule: rev_induct)
  case Nil
  then obtain s where s: "prun = [s]" unfolding pseudo_run_well_defined_multi_def by (cases prun) auto
  hence "s \<in> states \<A>" using Nil unfolding pseudo_run_well_defined_multi_def reversal_automaton_def by auto
  thus ?case using s unfolding pseudo_run_well_defined_def by auto
next
  case (snoc a word)
  have nonempty: "prun \<noteq> []" "rev prun \<noteq> []" using snoc.prems unfolding pseudo_run_well_defined_multi_def by force+
  have prem: "pseudo_run_well_defined_multi (butlast prun @ [last prun]) (reversal_automaton \<A>) (prun ! 0) (word @ [a])" using snoc.prems nonempty(1) by simp
  have step: "pseudo_run_well_defined_multi (butlast prun) (reversal_automaton \<A>) (prun ! 0) word" "(last (butlast prun), a, last prun) \<in> transitions_multi (reversal_automaton \<A>)" using prun_well_defined_snoc_multi[OF prem] by auto
  have prun': "pseudo_run_well_defined_multi (butlast prun) (reversal_automaton \<A>) (butlast prun ! 0) word" using step(1) unfolding pseudo_run_well_defined_multi_def by simp
  hence nonempty': "rev (butlast prun) \<noteq> []" unfolding pseudo_run_well_defined_multi_def by force
  have trans: "(last prun, a, rev (butlast prun) ! 0) \<in> transitions \<A>" using step(2)[folded hd_rev[of "butlast prun", unfolded hd_conv_nth[OF nonempty']]] unfolding reversal_automaton_def by auto
  have rev_prun: "rev prun = last prun # rev (butlast prun)" using nonempty(1) by simp
  have rev_word: "rev (word @ [a]) = a # rev word" by simp
  show ?case using prun_well_defined_induction_cons[OF assms(1) snoc.IH[OF prun'] trans, folded rev_prun rev_word hd_rev[of prun, unfolded hd_conv_nth[OF nonempty(2)]]] .
qed

theorem reversal_automaton_language_right:
  assumes "automaton_well_defined \<A>"
  shows "language_auto_multi (reversal_automaton \<A>) \<subseteq> reversal_language (language_auto \<A>)"
proof
  fix word assume "word \<in> language_auto_multi (reversal_automaton \<A>)"
  then obtain run where run: "pseudo_run_well_defined_multi run (reversal_automaton \<A>) (run ! 0) word" "run ! 0 \<in> initial_states_multi (reversal_automaton \<A>)" "last run \<in> accepting_states_multi (reversal_automaton \<A>)" unfolding language_auto_multi_def run_accepting_multi_def run_well_defined_multi_def by blast
  have nonempty: "run \<noteq> []" "rev run \<noteq> []" using run(1) unfolding pseudo_run_well_defined_multi_def by force+
  have "rev run ! 0 = last run" "last (rev run) = run ! 0" using hd_rev[of run, unfolded hd_conv_nth[OF nonempty(2)]] hd_rev[of "rev run"] hd_conv_nth[OF nonempty(1)] by auto
  hence "rev run ! 0 = initial_state \<A>" "last (rev run) \<in> accepting_states \<A>" using run(2,3) unfolding reversal_automaton_def by auto
  hence "run_accepting (rev run) \<A> (rev word)" using reversal_automaton_pseudo_run_right[OF assms run(1)] unfolding run_accepting_def run_well_defined_def by auto
  thus "word \<in> reversal_language (language_auto \<A>)" unfolding reversal_language_def language_auto_def by force
qed

text \<open>Language equivalence of the reversal automaton\<close>
theorem reversal_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "language_auto_multi (reversal_automaton \<A>) = reversal_language (language_auto \<A>)"
  using reversal_automaton_language_left[OF assms] reversal_automaton_language_right[OF assms] by blast

corollary reversal_automaton_language_correctness_rev:
  assumes "automaton_well_defined \<A>"
  shows "reversal_language (language_auto_multi (reversal_automaton \<A>)) = language_auto \<A>"
  using reversal_automaton_language_correctness[OF assms] reversal_language_involution[of "language_auto \<A>"] by auto

text \<open>Correctness of the reversal automaton construction\<close>
theorem reversal_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined_multi (reversal_automaton \<A>) \<and> alphabet_multi (reversal_automaton \<A>) = alphabet \<A> \<and> language_auto_multi (reversal_automaton \<A>) = reversal_language (language_auto \<A>)"
  using reversal_automaton_well_defined[OF assms] reversal_automaton_alphabet[of \<A>] reversal_automaton_language_correctness[OF assms] by blast

theorem existence_reversal_automaton_same_type:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> language_auto \<A>' = reversal_language (language_auto \<A>)"
  using existence_soft_iso_automaton_language[OF _ assms(2), of "multi_initial_to_automaton (reversal_automaton \<A>)"] reversal_automaton_correctness[OF assms(1)] multi_initial_to_automaton_correctness[OF reversal_automaton_well_defined[OF assms(1)]] by simp

end