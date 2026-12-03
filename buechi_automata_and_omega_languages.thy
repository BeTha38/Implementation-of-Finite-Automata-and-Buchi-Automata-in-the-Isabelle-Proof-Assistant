theory buechi_automata_and_omega_languages

imports regular_languages_and_pumping_lemma

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Basic types for omega-words and omega-languages\<close>
type_synonym 'a omega_word = "nat \<Rightarrow> 'a symbol"
type_synonym 'a omega_language = "'a omega_word set"
type_synonym 's omega_run = "nat \<Rightarrow> 's state"

text \<open>Well-defined omega-words and omega-languages\<close>
definition omega_word_well_defined :: "'a omega_word \<Rightarrow> 'a alphabet \<Rightarrow> bool" where "omega_word_well_defined omega_word \<Sigma> = (\<forall> n . omega_word n \<in> \<Sigma>)"

definition omega_language_well_defined :: "'a omega_language \<Rightarrow> 'a alphabet \<Rightarrow> bool" where "omega_language_well_defined L \<Sigma> = (finite \<Sigma> \<and> (\<forall> omega_word \<in> L . omega_word_well_defined omega_word \<Sigma>))"

proposition omega_language_well_defined_empty_alphabet_iff: "omega_language_well_defined L {} \<longleftrightarrow> L = {}"
  unfolding omega_language_well_defined_def omega_word_well_defined_def by blast

lemma omega_word_well_defined_singleton:
  assumes "omega_word_well_defined omega_word {a}"
  shows "omega_word = (\<lambda>n . a)"
  using assms unfolding omega_word_well_defined_def by blast

proposition omega_language_well_defined_singleton_alphabet_iff: "omega_language_well_defined L {a} \<longleftrightarrow> L = {} \<or> L = {\<lambda>n . a}"
proof
  assume "omega_language_well_defined L {a}"
  thus "L = {} \<or> L = {\<lambda>n . a}" using omega_word_well_defined_singleton[of _ a] unfolding omega_language_well_defined_def by blast
next
  assume "L = {} \<or> L = {\<lambda>n . a}"
  thus "omega_language_well_defined L {a}" unfolding omega_language_well_defined_def omega_word_well_defined_def by auto
qed

text \<open>The language of all omega-words over an alphabet\<close>
definition sigma_omega :: "'a alphabet \<Rightarrow> 'a omega_language" where "sigma_omega \<Sigma> = {omega_word . omega_word_well_defined omega_word \<Sigma>}"

proposition sigma_omega_well_defined_iff: "omega_language_well_defined (sigma_omega \<Sigma>) \<Sigma> \<longleftrightarrow> finite \<Sigma>"
  unfolding sigma_omega_def omega_language_well_defined_def by blast

proposition omega_language_well_defined_iff:
  assumes "finite \<Sigma>"
  shows "L \<subseteq> sigma_omega \<Sigma> \<longleftrightarrow> omega_language_well_defined L \<Sigma>"
  using assms unfolding sigma_omega_def omega_language_well_defined_def by blast

text \<open>Complementation of omega-languages relative to an alphabet\<close>
definition omega_complement_language :: "'a alphabet \<Rightarrow> 'a omega_language \<Rightarrow> 'a omega_language" where "omega_complement_language \<Sigma> L = sigma_omega \<Sigma> - L"

proposition omega_complement_language_well_defined_iff: "omega_language_well_defined (omega_complement_language \<Sigma> L) \<Sigma> \<longleftrightarrow> finite \<Sigma>"
  using sigma_omega_well_defined_iff[of \<Sigma>] unfolding omega_complement_language_def omega_language_well_defined_def by blast

proposition omega_complement_language_well_defined_not_implies_omega_language_well_defined:
  assumes "infinite (UNIV :: 'a alphabet)"
  shows "\<exists> (L :: 'a omega_language) (\<Sigma> :: 'a alphabet) . omega_language_well_defined (omega_complement_language \<Sigma> L) \<Sigma> \<and> \<not> omega_language_well_defined L \<Sigma>"
proof -
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  obtain b :: "'a symbol" where symbols: "a \<noteq> b" using infinite_imp_nonempty[OF infinite_remove[OF assms(1), of a], folded ex_in_conv] by fast
  have "\<not> omega_language_well_defined {\<lambda>n . a} {b}" using symbols unfolding omega_language_well_defined_def omega_word_well_defined_def by auto
  thus ?thesis using omega_complement_language_well_defined_iff[of "{b}" "{\<lambda>n . a}", simplified] by blast
qed

theorem omega_complement_language_involution:
  assumes "omega_language_well_defined L \<Sigma>"
  shows "omega_complement_language \<Sigma> (omega_complement_language \<Sigma> L) = L"
  using assms unfolding omega_complement_language_def sigma_omega_def omega_language_well_defined_def by blast

proposition omega_word_omega_complement_language_iff:
  assumes "omega_word_well_defined omega_word \<Sigma>"
  shows "omega_word \<in> L \<longleftrightarrow> omega_word \<notin> omega_complement_language \<Sigma> L"
  using assms unfolding omega_complement_language_def sigma_omega_def by blast

text \<open>Well-definedness under union and intersection\<close>
proposition intersection_omega_language_well_defined:
  assumes "omega_language_well_defined L1 \<Sigma>1" "omega_language_well_defined L2 \<Sigma>2"
  shows "omega_language_well_defined (L1 \<inter> L2) (\<Sigma>1 \<union> \<Sigma>2)"
  using assms unfolding omega_language_well_defined_def omega_word_well_defined_def by fast

proposition union_omega_language_well_defined:
  assumes "omega_language_well_defined L1 \<Sigma>1" "omega_language_well_defined L2 \<Sigma>2"
  shows "omega_language_well_defined (L1 \<union> L2) (\<Sigma>1 \<union> \<Sigma>2)"
  using assms unfolding omega_language_well_defined_def omega_word_well_defined_def by fast

text \<open>Omega-language equivalence can be characterized using complementation.\<close>
theorem equivalence_of_omega_languages:
  assumes "omega_language_well_defined L2 \<Sigma>"
  shows "L1 = L2 \<longleftrightarrow> L1 \<union> omega_complement_language \<Sigma> L2 = sigma_omega \<Sigma> \<and> L1 \<inter> omega_complement_language \<Sigma> L2 = {}"
  using assms omega_language_well_defined_iff[of \<Sigma> L2] unfolding omega_complement_language_def omega_language_well_defined_def by blast




text \<open>Well-defined omega-pseudo-runs\<close>
definition omega_pseudo_run_well_defined :: "'s omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> 'a omega_word \<Rightarrow> bool" where
  "omega_pseudo_run_well_defined omega_prun \<A> s omega_word =
    (omega_prun 0 = s \<and> s \<in> states \<A> \<and>
    (\<forall> n . (omega_prun n, omega_word n, omega_prun (Suc n)) \<in> transitions \<A>))"

theorem well_def_implies_omega_prun_states:
  assumes "automaton_well_defined \<A>" "omega_pseudo_run_well_defined omega_prun \<A> s omega_word"
  shows "\<forall> n . omega_prun n \<in> states \<A>"
  using assms(2) transition_components_well_defined[OF assms(1)] unfolding omega_pseudo_run_well_defined_def by blast

theorem well_def_implies_omega_word_well_defined:
  assumes "automaton_well_defined \<A>" "omega_pseudo_run_well_defined omega_prun \<A> s omega_word"
  shows "omega_word_well_defined omega_word (alphabet \<A>)"
  using assms(2) transition_components_well_defined[OF assms(1)] unfolding omega_pseudo_run_well_defined_def omega_word_well_defined_def by blast

text \<open>A well-defined omega-word induces exactly one omega-pseudo-run from every state of a deterministic complete automaton.\<close>
fun omega_prun_from :: "'s state \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> nat \<Rightarrow> 's state" where
  "omega_prun_from s \<A> omega_word 0 = s" |
  "omega_prun_from s \<A> omega_word (Suc n) = (THE s' . s' \<in> states \<A> \<and> (omega_prun_from s \<A> omega_word n, omega_word n, s') \<in> transitions \<A>)"

theorem exists_unique_omega_prun_for_deterministic_complete_automaton:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "omega_word_well_defined omega_word (alphabet \<A>)"
  shows "\<forall> s \<in> states \<A> . \<exists>! omega_prun . omega_pseudo_run_well_defined omega_prun \<A> s omega_word"
proof
  fix s assume s: "s \<in> states \<A>"
  { 
    fix n
    have "omega_prun_from s \<A> omega_word n \<in> states \<A>"
    proof (induction n)
      case 0 show ?case using s by simp
    next
      case (Suc n)
      hence ex: "\<exists>! s' . s' \<in> states \<A> \<and> (omega_prun_from s \<A> omega_word n, omega_word n, s') \<in> transitions \<A>" using assms(2,3) unfolding deterministic_complete_property_def omega_word_well_defined_def by simp
      show ?case using theI'[OF ex] by simp
    qed
    hence ex: "\<exists>! s' . s' \<in> states \<A> \<and> (omega_prun_from s \<A> omega_word n, omega_word n, s') \<in> transitions \<A>" using assms(2,3) unfolding deterministic_complete_property_def omega_word_well_defined_def by simp
    have "(omega_prun_from s \<A> omega_word n, omega_word n, omega_prun_from s \<A> omega_word (Suc n)) \<in> transitions \<A>" using theI'[OF ex] by auto
  }
  hence "omega_pseudo_run_well_defined (omega_prun_from s \<A> omega_word) \<A> s omega_word" using s unfolding omega_pseudo_run_well_defined_def by auto
  moreover {
    fix omega_prun1 omega_prun2 assume assm: "omega_pseudo_run_well_defined omega_prun1 \<A> s omega_word" "omega_pseudo_run_well_defined omega_prun2 \<A> s omega_word"
    {
      fix n
      have "omega_prun1 n = omega_prun2 n"
      proof (induction n)
        case 0 show ?case using assm unfolding omega_pseudo_run_well_defined_def by argo
      next
        case (Suc n)
        have trans: "(omega_prun1 n, omega_word n, omega_prun1 (Suc n)) \<in> transitions \<A>" "(omega_prun2 n, omega_word n, omega_prun2 (Suc n)) \<in> transitions \<A>" using assm unfolding omega_pseudo_run_well_defined_def by blast+
        have "omega_prun1 n \<in> states \<A>" "omega_word n \<in> alphabet \<A>" "omega_prun1 (Suc n) \<in> states \<A>" "omega_prun2 (Suc n) \<in> states \<A>" using assm transition_components_well_defined[OF assms(1) trans(1)] transition_components_well_defined[OF assms(1) trans(2)] by blast+
        thus ?case using assms(2) trans(1) trans(2)[folded Suc.IH] unfolding deterministic_complete_property_def by auto
      qed
    }
  }
  ultimately show "\<exists>! omega_prun . omega_pseudo_run_well_defined omega_prun \<A> s omega_word" by blast
qed

text \<open>An omega-run is an omega-pseudo-run starting in the initial state of the automaton.\<close>
definition omega_run_well_defined :: "'s omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> bool" where "omega_run_well_defined omega_run \<A> omega_word = omega_pseudo_run_well_defined omega_run \<A> (initial_state \<A>) omega_word"

corollary exists_unique_omega_run_for_deterministic_complete_automaton:
  assumes "automaton_well_defined \<A>" "deterministic_complete_property \<A>" "omega_word_well_defined omega_word (alphabet \<A>)"
  shows "\<exists>! omega_run . omega_run_well_defined omega_run \<A> omega_word"
  using exists_unique_omega_prun_for_deterministic_complete_automaton[OF assms, rule_format, of "initial_state \<A>"] assms(1) unfolding automaton_well_defined_def omega_run_well_defined_def by auto

text \<open>States visited infinitely often by an omega-run\<close>
definition infinitely_visited_states :: "'s omega_run \<Rightarrow> 's states" where "infinitely_visited_states omega_run = {s . infinite {n . omega_run n = s}}"

proposition infinitely_visited_states_subset:
  assumes "automaton_well_defined \<A>" "omega_pseudo_run_well_defined omega_run \<A> s omega_word"
  shows "infinitely_visited_states omega_run \<subseteq> states \<A>"
proof -
  {
    fix s assume "s \<in> infinitely_visited_states omega_run"
    hence "infinite {n . omega_run n = s}" unfolding infinitely_visited_states_def by simp
    hence "{n . omega_run n = s} \<noteq> {}" by force
    then obtain n where "omega_run n = s" by blast
    hence "s \<in> range omega_run" by blast
  }
  hence "infinitely_visited_states omega_run \<subseteq> range omega_run" by blast
  thus ?thesis using well_def_implies_omega_prun_states[OF assms] by blast
qed

lemma infinite_nat_iff_unbounded: "infinite (S :: nat set) \<longleftrightarrow> (\<forall> n . \<exists> N > n . N \<in> S)"
  using finite_nat_set_iff_bounded_le[of S] not_le by metis

text \<open>Equivalence of the two Büchi acceptance criteria\<close>
proposition infinitely_visited_accepting_states_iff:
  assumes "automaton_well_defined \<A>"
  shows "infinitely_visited_states omega_run \<inter> accepting_states \<A> \<noteq> {} \<longleftrightarrow> (\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>)"
proof
  assume "infinitely_visited_states omega_run \<inter> accepting_states \<A> \<noteq> {}"
  then obtain s where s: "s \<in> accepting_states \<A>" "infinite {n . omega_run n = s}" unfolding infinitely_visited_states_def by blast
  show "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>" using s(2)[unfolded infinite_nat_iff_unbounded] s(1) by auto
next
  assume assm: "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>"
  hence inf: "infinite {n . omega_run n \<in> accepting_states \<A>}" unfolding infinite_nat_iff_unbounded by blast
  have "{n . omega_run n \<in> accepting_states \<A>} = (\<Union> s \<in> accepting_states \<A> . {n . omega_run n = s})" by blast
  hence "\<exists> s \<in> accepting_states \<A> . infinite {n . omega_run n = s}" using inf finite_accepting_states_and_transitions[OF assms, THEN conjunct1] by simp
  thus "infinitely_visited_states omega_run \<inter> accepting_states \<A> \<noteq> {}" unfolding infinitely_visited_states_def by blast
qed

text \<open>An accepting omega-run visits accepting states infinitely often.\<close>
definition omega_run_accepting :: "'s omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> bool" where "omega_run_accepting omega_run \<A> omega_word = (omega_run_well_defined omega_run \<A> omega_word \<and> (\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>))"

text \<open>The omega-language accepted by an automaton\<close>
definition omega_language_auto :: "('s, 'a) automaton \<Rightarrow> 'a omega_language" where "omega_language_auto \<A> = {omega_word . \<exists> omega_run . omega_run_accepting omega_run \<A> omega_word}"

lemma no_accepting_states_implies_empty_omega_language:
  assumes "accepting_states \<A> = {}"
  shows "omega_language_auto \<A> = {}"
  using assms unfolding omega_language_auto_def omega_run_accepting_def by blast

text \<open>Omega-words accepted by a well-defined automaton are well-defined over its alphabet.\<close>
corollary omega_word_in_omega_language_automaton_well_defined:
  assumes "automaton_well_defined \<A>" "omega_word \<in> omega_language_auto \<A>"
  shows "omega_word_well_defined omega_word (alphabet \<A>)"
  using assms(2) well_def_implies_omega_word_well_defined[OF assms(1), of _ _ omega_word] unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def by blast

proposition omega_language_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "omega_language_well_defined (omega_language_auto \<A>) (alphabet \<A>)"
  using assms omega_word_in_omega_language_automaton_well_defined[OF assms] unfolding automaton_well_defined_def omega_language_well_defined_def by fast

lemma omega_language_singleton_cases:
  assumes "automaton_well_defined \<A>" "alphabet \<A> = {a}"
  shows "omega_language_auto \<A> = {} \<or> omega_language_auto \<A> = {\<lambda>n . a}"
  using omega_language_automaton_well_defined[OF assms(1), unfolded assms(2), unfolded omega_language_well_defined_singleton_alphabet_iff] .




text \<open>Finite prefixes of omega-words\<close>
definition pre_omega_word :: "'a omega_word \<Rightarrow> nat \<Rightarrow> 'a word" where "pre_omega_word omega_word n = map omega_word [0..<n]"

lemma pre_omega_word_length: "length (pre_omega_word omega_word n) = n"
  unfolding pre_omega_word_def by simp

lemma pre_omega_word_Suc: "pre_omega_word omega_word (Suc n) = pre_omega_word omega_word n @ [omega_word n]"
  unfolding pre_omega_word_def by simp

lemma pre_omega_word_nth:
  assumes "i < n"
  shows "(pre_omega_word omega_word n) ! i = omega_word i"
  using assms unfolding pre_omega_word_def by simp

proposition pre_omega_word_well_defined:
  assumes "omega_word_well_defined omega_word \<Sigma>"
  shows "word_well_defined (pre_omega_word omega_word n) \<Sigma>"
  using assms unfolding omega_word_well_defined_def word_well_defined_def pre_omega_word_def by auto

text \<open>The language of all finite prefixes of an omega-word\<close>
definition pre_omega_words :: "'a omega_word \<Rightarrow> 'a language" where "pre_omega_words omega_word = range (pre_omega_word omega_word)"

proposition pre_omega_words_well_defined_iff: "language_well_defined (pre_omega_words omega_word) \<Sigma> \<longleftrightarrow> omega_word_well_defined omega_word \<Sigma> \<and> finite \<Sigma>"
proof
  assume "language_well_defined (pre_omega_words omega_word) \<Sigma>"
  hence props: "finite \<Sigma>" "\<forall> n . word_well_defined (pre_omega_word omega_word n) \<Sigma>" unfolding language_well_defined_def pre_omega_words_def by auto
  {
    fix n
    have len: "n < length (pre_omega_word omega_word (Suc n))" using pre_omega_word_length[of omega_word "Suc n"] by auto
    have "pre_omega_word omega_word (Suc n) ! n \<in> set (pre_omega_word omega_word (Suc n))" using nth_mem[OF len] by blast
    moreover have "pre_omega_word omega_word (Suc n) ! n = omega_word n" using pre_omega_word_nth[of n "Suc n" omega_word] by simp
    ultimately have "omega_word n \<in> \<Sigma>" using props(2)[rule_format, of "Suc n"] unfolding word_well_defined_def by auto
  }
  hence "omega_word_well_defined omega_word \<Sigma>" unfolding omega_word_well_defined_def by blast
  thus "omega_word_well_defined omega_word \<Sigma> \<and> finite \<Sigma>" using props(1) by blast
next
  assume "omega_word_well_defined omega_word \<Sigma> \<and> finite \<Sigma>"
  thus "language_well_defined (pre_omega_words omega_word) \<Sigma>" using pre_omega_word_well_defined[of omega_word \<Sigma>] unfolding pre_omega_words_def language_well_defined_def by auto
qed

text \<open>Construction of omega-words from increasing prefixes\<close>
lemma increasing_word_prefixes_define_omega_word:
  assumes "\<forall> i j . i \<le> j \<longrightarrow> (\<exists> word . (words :: nat \<Rightarrow> 'a word) j = words i @ word)" "\<forall> n . \<exists> i . n < length (words i)"
  shows "\<exists> omega_word . \<forall> i . pre_omega_word omega_word (length (words i)) = words i"
proof -
  let ?omega_word = "\<lambda>n . words (LEAST i . n < length (words i)) ! n"
  {
    fix i n assume n: "n < length (pre_omega_word ?omega_word (length (words i)))"
    hence bound: "n < length (words i)" using pre_omega_word_length[of ?omega_word "length (words i)"] by simp
    let ?j = "LEAST j . n < length (words j)"
    obtain word where word: "words i = words ?j @ word" using assms(1)[rule_format, OF Least_le[of "\<lambda>j . n < length (words j)" i, OF bound]] by blast
    hence "words i ! n = (words ?j @ word) ! n" by simp
    also have "... = words ?j ! n" using nth_append[of "words ?j" word n] LeastI_ex[of "\<lambda>j . n < length (words j)", OF assms(2)[rule_format]] by argo
    finally have equi: "?omega_word n = words i ! n" by simp
    have "pre_omega_word ?omega_word (length (words i)) ! n = words i ! n" using pre_omega_word_nth[OF bound, of ?omega_word] equi by simp
  }
  thus ?thesis using nth_equalityI[OF pre_omega_word_length[of ?omega_word "length (words _)"]] by blast
qed




text \<open>Finite prefixes of omega-runs\<close>
definition pre_omega_run :: "'s omega_run \<Rightarrow> nat \<Rightarrow> 's run" where "pre_omega_run omega_run n = map omega_run [0..<Suc n]"

lemma pre_omega_run_length: "length (pre_omega_run omega_run n) = Suc n"
  unfolding pre_omega_run_def by simp

lemma pre_omega_run_nth:
  assumes "i < Suc n"
  shows "(pre_omega_run omega_run n) ! i = omega_run i"
  using assms nth_map_upt[of i "Suc n" 0 omega_run] unfolding pre_omega_run_def by auto

lemma pre_omega_run_last: "last (pre_omega_run omega_run n) = omega_run n"
  using last_conv_nth[of "pre_omega_run omega_run n", unfolded pre_omega_run_length[of omega_run n]] pre_omega_run_length[of omega_run n] pre_omega_run_nth[of n n omega_run] by force

theorem omega_prun_implies_pre_prun_well_defined:
  assumes "omega_pseudo_run_well_defined omega_run \<A> s omega_word"
  shows "pseudo_run_well_defined (pre_omega_run omega_run n) \<A> s (pre_omega_word omega_word n)"
proof -
  have props: "omega_run 0 = s" "s \<in> states \<A>" "\<forall> i . (omega_run i, omega_word i, omega_run (Suc i)) \<in> transitions \<A>" using assms unfolding omega_pseudo_run_well_defined_def by blast+
  have "\<forall> i < n . i < n \<and> Suc i < Suc n \<and> i < Suc n" by linarith
  hence "\<forall> i < n . (pre_omega_run omega_run n ! i, pre_omega_word omega_word n ! i, pre_omega_run omega_run n ! Suc i) \<in> transitions \<A>" using props(3) pre_omega_run_nth[of _ n omega_run] pre_omega_run_nth[of "Suc _" "Suc n" omega_run] pre_omega_word_nth[of _ n omega_word] by presburger  
  moreover have "(pre_omega_run omega_run n) ! 0 = s" using pre_omega_run_nth[of 0 n omega_run, unfolded props(1)] by simp
  ultimately show ?thesis using props(2) pre_omega_run_length[of omega_run n] pre_omega_word_length[of omega_word n] unfolding pseudo_run_well_defined_def by auto
qed

corollary omega_run_implies_pre_states_and_word_well_defined:
  assumes "automaton_well_defined \<A>" "omega_pseudo_run_well_defined omega_run \<A> s omega_word"
  shows "set (pre_omega_run omega_run n) \<subseteq> states \<A> \<and> word_well_defined (pre_omega_word omega_word n) (alphabet \<A>)"
  using well_defined_implies_prun_states[OF assms(1) omega_prun_implies_pre_prun_well_defined[OF assms(2)], of n] well_defined_implies_word_well_defined[OF assms(1) omega_prun_implies_pre_prun_well_defined[OF assms(2)], of n] by blast




text \<open>Mapping of omega-words under symbol functions\<close>
definition omega_map :: "('a \<Rightarrow> 'b) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'b)" where "omega_map h omega_object = (h \<circ> omega_object)"

text \<open>Images of well-defined omega-languages under symbol mappings are well-defined over the image alphabet.\<close>
proposition image_omega_language_well_defined:
  assumes "omega_language_well_defined L \<Sigma>"
  shows "omega_language_well_defined (image (omega_map h) L) (image h \<Sigma>)"
  using assms unfolding omega_language_well_defined_def omega_word_well_defined_def omega_map_def by auto

text \<open>Omega-language equivalence of the image automaton\<close>
theorem image_automaton_omega_language_correctness: "omega_language_auto (image_automaton \<A> h) = image (omega_map h) (omega_language_auto \<A>)"
proof
  {
    fix omega_word assume "omega_word \<in> omega_language_auto (image_automaton \<A> h)"
    then obtain omega_run where props: "omega_run 0 = initial_state \<A>" "omega_run 0 \<in> states \<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (image_automaton \<A> h)" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>" unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def image_automaton_def by auto
    have existence: "\<forall> n . \<exists> a . (omega_run n, a, omega_run (Suc n)) \<in> transitions \<A> \<and> h a = omega_word n" using props(3) unfolding image_automaton_def by force
    define omega_word' where "omega_word' = (\<lambda>n . SOME a . (omega_run n, a, omega_run (Suc n)) \<in> transitions \<A> \<and> h a = omega_word n)"
    have trans: "\<forall> n . (omega_run n, omega_word' n, omega_run (Suc n)) \<in> transitions \<A>" "\<forall> n . h (omega_word' n) = omega_word n" using someI_ex[OF existence[rule_format]] unfolding omega_word'_def by auto
    have "omega_word = omega_map h omega_word'" using trans(2) unfolding omega_map_def by auto
    moreover have "omega_run_accepting omega_run \<A> omega_word'" using props trans(1) unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
    ultimately have "omega_word \<in> image (omega_map h) (omega_language_auto \<A>)" unfolding omega_language_auto_def by blast
  }
  thus "omega_language_auto (image_automaton \<A> h) \<subseteq> image (omega_map h) (omega_language_auto \<A>)" by blast
  {
    fix omega_word assume "omega_word \<in> image (omega_map h) (omega_language_auto \<A>)"
    then obtain omega_word' where omega_word': "omega_word' \<in> omega_language_auto \<A>" "omega_word = omega_map h omega_word'" by blast
    then obtain omega_run where "omega_run_accepting omega_run \<A> omega_word'" unfolding omega_language_auto_def by blast
    hence "omega_run_accepting omega_run (image_automaton \<A> h) omega_word" using omega_word'(2) unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def image_automaton_def omega_map_def by force
    hence "omega_word \<in> omega_language_auto (image_automaton \<A> h)" unfolding omega_language_auto_def by blast
  }
  thus "image (omega_map h) (omega_language_auto \<A>) \<subseteq> omega_language_auto (image_automaton \<A> h)" by blast
qed

text \<open>Correctness of the image automaton construction for omega-languages\<close>
theorem image_automaton_omega_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (image_automaton \<A> h) \<and> alphabet (image_automaton \<A> h) = image h (alphabet \<A>) \<and> omega_language_auto (image_automaton \<A> h) = image (omega_map h) (omega_language_auto \<A>)"
  using image_automaton_well_defined[OF assms] image_automaton_alphabet[of \<A> h] image_automaton_omega_language_correctness[of \<A> h] by blast

text \<open>Omega-pseudo-runs are preserved under an automaton isomorphism and its inverse.\<close>
lemma iso_omega_prun_well_defined:
  assumes "bij_betw f (states \<A>1) (states \<A>2)" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" "omega_pseudo_run_well_defined omega_prun \<A>1 s omega_word"
  shows "omega_pseudo_run_well_defined (omega_map f omega_prun) \<A>2 (f s) (omega_map h omega_word)"
proof -
  have props: "omega_prun 0 = s" "s \<in> states \<A>1" "\<forall> n . (omega_prun n, omega_word n, omega_prun (Suc n)) \<in> transitions \<A>1" using assms(3) unfolding omega_pseudo_run_well_defined_def by blast+ 
  have trans: "(f (omega_prun n), h (omega_word n), f (omega_prun (Suc n))) \<in> transitions \<A>2" for n using props(3)[rule_format, of n] assms(2) by force
  have "((omega_map f omega_prun) n, (omega_map h omega_word) n, (omega_map f omega_prun) (Suc n)) \<in> transitions \<A>2" for n using trans[of n] unfolding omega_map_def by auto
  moreover have "(omega_map f omega_prun) 0 = f s" using props(1) unfolding omega_map_def by simp
  moreover have "f s \<in> states \<A>2" using assms(1) props(2) unfolding bij_betw_def by blast 
  ultimately show ?thesis unfolding omega_pseudo_run_well_defined_def by blast
qed

lemma iso_omega_run_accepting:
  assumes "bij_betw f (states \<A>1) (states \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2" "omega_run_accepting omega_run \<A>1 omega_word"
  shows "omega_run_accepting (omega_map f omega_run) \<A>2 (omega_map h omega_word)"
proof -
  have props: "omega_pseudo_run_well_defined omega_run \<A>1 (initial_state \<A>1) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>1" using assms(5) unfolding omega_run_accepting_def omega_run_well_defined_def by blast+
  have "\<forall> n . \<exists> N > n . (omega_map f omega_run) N \<in> accepting_states \<A>2" using assms(3) props(2) unfolding omega_map_def by fastforce
  thus ?thesis using iso_omega_prun_well_defined[OF assms(1,4) props(1), unfolded assms(2)] unfolding omega_run_accepting_def omega_run_well_defined_def by blast
qed

proposition iso_omega_run_accepting_iff:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2"
  shows "(\<forall> omega_run omega_word . omega_run_accepting omega_run \<A>1 omega_word \<longrightarrow> omega_run_accepting (omega_map f omega_run) \<A>2 (omega_map h omega_word)) \<and> (\<forall> omega_run omega_word . omega_run_accepting omega_run \<A>2 omega_word \<longrightarrow> omega_run_accepting (omega_map (inv_into (states \<A>1) f) omega_run) \<A>1 (omega_map (inv_into (alphabet \<A>1) h) omega_word))"
proof -
  have inv: "inv_into (states \<A>1) f (initial_state \<A>2) = initial_state \<A>1" "image (inv_into (states \<A>1) f) (accepting_states \<A>2) = accepting_states \<A>1" using bijection_inverse_special_states[OF assms(1,2,4,5)] by auto
  show ?thesis using iso_omega_run_accepting[OF assms(2,4-6)] iso_omega_run_accepting[OF bij_betw_inv_into[OF assms(2)] inv bijection_inverse_trans[OF assms(1-3,6)]] by blast
qed

text \<open>Isomorphic automata accept corresponding omega-languages under the alphabet bijection.\<close>
theorem iso_omega_language_correctness:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw h (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, h a, f s2)) (transitions \<A>1) = transitions \<A>2"
  shows "omega_language_auto \<A>2 = image (omega_map h) (omega_language_auto \<A>1)"
proof
  have iso: "isomorphic_automata \<A>1 \<A>2" using assms(2-6) unfolding isomorphic_automata_def by blast
  {
    fix omega_word assume omega_word: "omega_word \<in> omega_language_auto \<A>2"
    have "omega_map h (omega_map (inv_into (alphabet \<A>1) h) omega_word) = omega_word" using omega_word_in_omega_language_automaton_well_defined[OF iso_automaton_well_defined[OF assms(1) iso] omega_word] bij_betw_inv_into_right[OF assms(3)] unfolding omega_word_well_defined_def omega_map_def by auto
    moreover have "omega_map (inv_into (alphabet \<A>1) h) omega_word \<in> omega_language_auto \<A>1" using omega_word iso_omega_run_accepting_iff[OF assms] unfolding omega_language_auto_def by blast
    ultimately have "omega_word \<in> image (omega_map h) (omega_language_auto \<A>1)" by force
  }
  thus "omega_language_auto \<A>2 \<subseteq> image (omega_map h) (omega_language_auto \<A>1)" by blast
  {
    fix omega_word assume "omega_word \<in> image (omega_map h) (omega_language_auto \<A>1)"
    then obtain omega_word' where "omega_word' \<in> omega_language_auto \<A>1" "omega_word = omega_map h omega_word'" by blast
    hence "omega_word \<in> omega_language_auto \<A>2" using iso_omega_run_accepting_iff[OF assms] unfolding omega_language_auto_def by blast
  }
  thus "image (omega_map h) (omega_language_auto \<A>1) \<subseteq> omega_language_auto \<A>2" by blast
qed

corollary iso_omega_language_correctness_from_iso:
  assumes "automaton_well_defined \<A>1" "isomorphic_automata \<A>1 \<A>2"
  obtains h where "bij_betw h (alphabet \<A>1) (alphabet \<A>2) \<and> omega_language_auto \<A>2 = image (omega_map h) (omega_language_auto \<A>1)"
  using assms(2) iso_omega_language_correctness[OF assms(1), of _ \<A>2] unfolding isomorphic_automata_def by meson

text \<open>Omega-pseudo-runs are preserved under soft isomorphisms.\<close>
theorem soft_iso_omega_prun_correct:
  assumes "automaton_well_defined \<A>1" "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw id (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, id a, f s2)) (transitions \<A>1) = transitions \<A>2"
  shows "(\<forall> omega_prun omega_word s . omega_pseudo_run_well_defined omega_prun \<A>1 s omega_word \<longrightarrow> omega_pseudo_run_well_defined (omega_map f omega_prun) \<A>2 (f s) omega_word) \<and> (\<forall> omega_prun omega_word s . omega_pseudo_run_well_defined omega_prun \<A>2 s omega_word \<longrightarrow> omega_pseudo_run_well_defined (omega_map (inv_into (states \<A>1) f) omega_prun) \<A>1 (inv_into (states \<A>1) f s) omega_word)"
proof -
  have well_def: "automaton_well_defined \<A>2" using iso_automaton_well_defined[OF assms(1), of \<A>2] assms(2-6) unfolding isomorphic_automata_def by blast
  {
    fix omega_prun omega_word s assume assm: "omega_pseudo_run_well_defined omega_prun \<A>2 s omega_word"
    have equi: "alphabet \<A>1 = alphabet \<A>2" using assms(3) unfolding bij_betw_def by auto
    have "\<forall> n . omega_word n \<in> alphabet \<A>1" using well_def_implies_omega_word_well_defined[OF well_def assm, folded equi] unfolding omega_word_well_defined_def .
    hence omega_word: "omega_map (inv_into (alphabet \<A>1) id) omega_word = omega_word" using inv_into_f_f[of id "alphabet \<A>1"] unfolding omega_map_def by fastforce
    have "omega_pseudo_run_well_defined (omega_map (inv_into (states \<A>1) f) omega_prun) \<A>1 (inv_into (states \<A>1) f s) omega_word" using iso_omega_prun_well_defined[OF bij_betw_inv_into[OF assms(2)] bijection_inverse_trans[OF assms(1-3,6)] assm, unfolded omega_word] .
  }
  thus ?thesis using iso_omega_prun_well_defined[OF assms(2,6)] unfolding omega_map_def by auto
qed

text \<open>Soft-isomorphic automata accept the same omega-language.\<close>
theorem soft_iso_omega_language_correctness:
  assumes "automaton_well_defined \<A>1" "soft_isomorphic_automata \<A>1 \<A>2"
  shows "omega_language_auto \<A>2 = omega_language_auto \<A>1"
proof -
  obtain f where iso: "bij_betw f (states \<A>1) (states \<A>2)" "bij_betw id (alphabet \<A>1) (alphabet \<A>2)" "f (initial_state \<A>1) = initial_state \<A>2" "image f (accepting_states \<A>1) = accepting_states \<A>2" "image (\<lambda>(s1, a, s2) . (f s1, id a, f s2)) (transitions \<A>1) = transitions \<A>2" using assms(2) unfolding soft_isomorphic_automata_def by meson
  have "omega_language_auto \<A>2 = image (omega_map id) (omega_language_auto \<A>1)" using iso_omega_language_correctness[OF assms(1) iso] .
  thus ?thesis unfolding omega_map_def by simp
qed

text \<open>Soft-isomorphic automata preserve well-definedness, alphabets and omega-languages.\<close>
theorem soft_iso_omega_correctness:
  assumes "automaton_well_defined \<A>1" "soft_isomorphic_automata \<A>1 \<A>2"
  shows "automaton_well_defined \<A>2 \<and> alphabet \<A>2 = alphabet \<A>1 \<and> omega_language_auto \<A>2 = omega_language_auto \<A>1"
  using soft_iso_automaton_well_defined[OF assms] soft_iso_alphabet[OF assms(2)] soft_iso_omega_language_correctness[OF assms] by blast

corollary type_encode_automaton_omega_language_correctness_soft:
  assumes "automaton_well_defined \<A>" "bij_betw f_bij (states \<A>) (image f_bij (states \<A>))"
  shows "omega_language_auto (type_encode_automaton \<A> f_bij id) = omega_language_auto \<A>"
  using soft_iso_omega_language_correctness[OF assms(1) type_encode_automaton_soft_isomorphic[OF assms(2)]] .

corollary cross_renaming_iso_automaton_omega_language_correctness_soft:
  assumes "automaton_well_defined \<A>"
  shows "omega_language_auto (type_encode_automaton \<A> (cross_renaming_iso n) id) = omega_language_auto \<A>"
  using type_encode_automaton_omega_language_correctness_soft[OF assms bij_cross_renaming_iso, of n] .

text \<open>Equivalence of the expressive power of Büchi automata of different types\<close>
corollary existence_soft_iso_automaton_omega_language:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A>' :: ('s, 'a) automaton . automaton_well_defined \<A>' \<and> alphabet \<A>' = alphabet \<A> \<and> omega_language_auto \<A>' = omega_language_auto \<A>"
  using existence_soft_iso_automaton[OF assms] soft_iso_omega_correctness[OF assms(1)] by blast

theorem omega_expressive_power_state_types:
  assumes "infinite (UNIV :: 's states)" "infinite (UNIV :: 't states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L} = {L . \<exists> (\<A> :: ('t, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> omega_language_auto \<A> = L}"
  using existence_soft_iso_automaton_omega_language[OF _ assms(2)] existence_soft_iso_automaton_omega_language[OF _ assms(1)] by blast




text \<open>Reachability in Büchi automata\<close>
proposition omega_run_states_reachable:
  assumes "automaton_well_defined \<A>" "omega_run_well_defined omega_run \<A> omega_word"
  shows "\<forall> n . reachable_state (omega_run n) \<A>"
proof
  fix n
  show "reachable_state (omega_run n) \<A>"
  proof (induction n)
    case 0 thus ?case using assms(2) initial_state_is_reachable[OF assms(1)] unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by auto
  next
    case (Suc n)
    have trans: "(omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>" using assms(2) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
    show ?case using reachable_state_successor[OF Suc.IH trans] by simp
  qed
qed

text \<open>Omega-language equivalence of the reachable automaton\<close>
theorem reachable_automaton_omega_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "omega_language_auto (reachable_automaton \<A>) = omega_language_auto \<A>"
proof -
  {
    fix omega_run omega_word
    have "omega_run_well_defined omega_run \<A> omega_word \<longleftrightarrow> omega_run_well_defined omega_run (reachable_automaton \<A>) omega_word"
    proof
      assume assm: "omega_run_well_defined omega_run \<A> omega_word"
      hence "omega_run 0 = initial_state \<A>" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>" unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast+
      hence "omega_run 0 = initial_state (reachable_automaton \<A>)" "omega_run 0 \<in> states (reachable_automaton \<A>)" "\<forall> n . (omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions (reachable_automaton \<A>)" using omega_run_states_reachable[OF assms assm] initial_state_is_reachable[OF assms] unfolding reachable_automaton_def reachable_states_def by auto
      thus "omega_run_well_defined omega_run (reachable_automaton \<A>) omega_word" unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by presburger
    next
      assume "omega_run_well_defined omega_run (reachable_automaton \<A>) omega_word"
      thus "omega_run_well_defined omega_run \<A> omega_word" using reachable_states_subset_states[OF assms] unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def reachable_automaton_def by auto
    qed
    moreover have "\<forall> n . omega_run_well_defined omega_run \<A> omega_word \<longrightarrow> (omega_run n \<in> accepting_states \<A> \<longleftrightarrow> omega_run n \<in> accepting_states (reachable_automaton \<A>))" using omega_run_states_reachable[OF assms] unfolding reachable_automaton_def reachable_states_def by simp
    ultimately have "omega_run_accepting omega_run \<A> omega_word \<longleftrightarrow> omega_run_accepting omega_run (reachable_automaton \<A>) omega_word" unfolding omega_run_accepting_def by blast
  }
  thus ?thesis unfolding omega_language_auto_def by auto
qed

text \<open>Correctness of the reachable automaton construction for Büchi automata\<close>
theorem reachable_automaton_omega_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (reachable_automaton \<A>) \<and> alphabet (reachable_automaton \<A>) = alphabet \<A> \<and> omega_language_auto (reachable_automaton \<A>) = omega_language_auto \<A> \<and> connected_automaton_property (reachable_automaton \<A>)"
  using reachable_automaton_well_defined[OF assms] reachable_automaton_alphabet[of \<A>] reachable_automaton_omega_language_correctness[OF assms] reachable_automaton_connected[OF assms] by blast




text \<open>An accepted omega-word induces infinitely many accepted finite prefixes.\<close>
lemma accepted_omega_word_implies_infinite_language:
  assumes "omega_word \<in> omega_language_auto \<A>"
  shows "infinite (language_auto \<A>)"
proof -
  obtain omega_run where omega_run: "omega_pseudo_run_well_defined omega_run \<A> (initial_state \<A>) omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states \<A>" using assms unfolding omega_language_auto_def omega_run_accepting_def omega_run_well_defined_def by blast
  {
    fix n
    obtain N where N: "N > n" "omega_run N \<in> accepting_states \<A>" using omega_run(2)[rule_format, of n] by blast
    have "run_accepting (pre_omega_run omega_run N) \<A> (pre_omega_word omega_word N)" using omega_prun_implies_pre_prun_well_defined[OF omega_run(1), of N] pre_omega_run_last[of omega_run N] N(2) unfolding run_accepting_def run_well_defined_def by simp
    hence "\<exists> N > n . pre_omega_word omega_word N \<in> language_auto \<A>" using N(1) unfolding language_auto_def by blast
  }
  hence inf: "infinite {N . pre_omega_word omega_word N \<in> language_auto \<A>}" unfolding infinite_nat_iff_unbounded by blast
  have inj: "inj_on (pre_omega_word omega_word) {N . pre_omega_word omega_word N \<in> language_auto \<A>}" using pre_omega_word_length[of omega_word] unfolding inj_on_def by metis
  thus ?thesis using inf[folded finite_image_iff[OF inj]] finite_subset[of "image (pre_omega_word omega_word) {N . pre_omega_word omega_word N \<in> language_auto \<A>}" "language_auto \<A>"] by blast
qed

theorem nonempty_omega_language_implies_infinite_language:
  assumes "omega_language_auto \<A> \<noteq> {}"
  shows "infinite (language_auto \<A>)"
  using assms accepted_omega_word_implies_infinite_language[of _ \<A>] by blast

corollary finite_language_implies_empty_omega_language:
  assumes "finite (language_auto \<A>)"
  shows "omega_language_auto \<A> = {}"
  using assms accepted_omega_word_implies_infinite_language[of _ \<A>] by blast

text \<open>An automaton with an infinite language but an empty omega-language\<close>
definition automaton_infinite_language_empty_omega_language :: "'s state \<Rightarrow> 's state \<Rightarrow> 'a symbol \<Rightarrow> ('s, 'a) automaton" where "automaton_infinite_language_empty_omega_language s1 s2 a = Automaton {s1, s2} {a} {(s1, a, s1), (s1, a, s2)} s1 {s2}"

proposition automaton_infinite_language_empty_omega_language_well_defined:
  assumes "s1 \<noteq> s2"
  shows "automaton_well_defined (automaton_infinite_language_empty_omega_language s1 s2 a)"
  unfolding automaton_infinite_language_empty_omega_language_def automaton_well_defined_def by auto

lemma automaton_infinite_language_empty_omega_language_run_accepting:
  assumes "s1 \<noteq> s2"
  shows "run_accepting (replicate (Suc n) s1 @ [s2]) (automaton_infinite_language_empty_omega_language s1 s2 a) (replicate (Suc n) a)"
proof -
  let ?\<A> = "automaton_infinite_language_empty_omega_language s1 s2 a"
  let ?run = "replicate (Suc n) s1 @ [s2]"
  have "length ?run = Suc (length (replicate (Suc n) a))" by auto
  moreover have "?run ! 0 = initial_state ?\<A>" "initial_state ?\<A> \<in> states ?\<A>" unfolding automaton_infinite_language_empty_omega_language_def by auto
  moreover {
    fix i assume assm: "i < length (replicate (Suc n) a)"
    hence i: "i < Suc n" by simp
    hence "?run ! i = s1" using nth_append[of "replicate (Suc n) s1" "[s2]" i, unfolded nth_replicate[OF i, of s1]] by auto
    moreover have "?run ! Suc i = (if i = n then s2 else s1)" using i nth_replicate[of "Suc i" "Suc n" s1] unfolding nth_append by force
    ultimately have "(?run ! i, replicate (Suc n) a ! i, ?run ! Suc i) \<in> transitions ?\<A>" using nth_replicate[OF i, of a] unfolding automaton_infinite_language_empty_omega_language_def by auto
  }
  ultimately have "run_well_defined ?run ?\<A> (replicate (Suc n) a)" unfolding run_well_defined_def pseudo_run_well_defined_def by blast
  moreover have "last ?run \<in> accepting_states ?\<A>" unfolding automaton_infinite_language_empty_omega_language_def by simp
  ultimately show ?thesis unfolding run_accepting_def by blast
qed

lemma automaton_infinite_language_empty_omega_language_infinite_language:
  assumes "s1 \<noteq> s2"
  shows "infinite (language_auto (automaton_infinite_language_empty_omega_language s1 s2 a))"
proof -
  have subset: "range (\<lambda>n . replicate (Suc n) a) \<subseteq> language_auto (automaton_infinite_language_empty_omega_language s1 s2 a)" using automaton_infinite_language_empty_omega_language_run_accepting[OF assms, of _ a] unfolding language_auto_def by fast
  have "\<forall> m n . replicate (Suc m) a = replicate (Suc n) a \<longrightarrow> m = n" by simp
  hence inj: "inj_on (\<lambda>n . replicate (Suc n) a) UNIV" using injI[of "\<lambda>n . replicate (Suc n) a"] by blast
  have "infinite (range (\<lambda>n . replicate (Suc n) a))" using infinite_UNIV_nat finite_image_iff[OF inj] by blast
  thus ?thesis using finite_subset[OF subset] by blast
qed

lemma automaton_infinite_language_empty_omega_language_empty_omega_language:
  assumes "s1 \<noteq> s2"
  shows "omega_language_auto (automaton_infinite_language_empty_omega_language s1 s2 a) = {}"
proof (rule ccontr)
  let ?\<A> = "automaton_infinite_language_empty_omega_language s1 s2 a"
  assume "omega_language_auto ?\<A> \<noteq> {}"
  then obtain omega_word omega_run where omega_run: "omega_run_well_defined omega_run ?\<A> omega_word" "\<forall> n . \<exists> N > n . omega_run N \<in> accepting_states ?\<A>" unfolding omega_language_auto_def omega_run_accepting_def by blast
  obtain N where "omega_run N \<in> accepting_states ?\<A>" using omega_run(2) by blast
  hence "omega_run N = s2" unfolding automaton_infinite_language_empty_omega_language_def by simp
  moreover have "(omega_run N, omega_word N, omega_run (Suc N)) \<in> transitions ?\<A>" using omega_run(1) unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
  ultimately show False using assms unfolding automaton_infinite_language_empty_omega_language_def by auto
qed

theorem existence_automaton_infinite_language_empty_omega_language_same_type:
  assumes "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> infinite (language_auto \<A>) \<and> omega_language_auto \<A> = {}"
proof -
  obtain s1 :: "'s state" where "s1 \<in> UNIV" by blast
  obtain s2 :: "'s state" where states: "s1 \<noteq> s2" using infinite_imp_nonempty[OF infinite_remove[OF assms, of s1], folded ex_in_conv] by fast
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  show ?thesis using automaton_infinite_language_empty_omega_language_well_defined[OF states, of a] automaton_infinite_language_empty_omega_language_infinite_language[OF states, of a] automaton_infinite_language_empty_omega_language_empty_omega_language[OF states, of a] by blast 
qed




text \<open>Independence of finite and omega-languages of Büchi automata\<close>
definition automaton_positive_a_star :: "'s state \<Rightarrow> 's state \<Rightarrow> 'a symbol \<Rightarrow> ('s, 'a) automaton" where "automaton_positive_a_star s1 s2 a = Automaton {s1, s2} {a} {(s1, a, s2), (s2, a, s2)} s1 {s2}"

proposition automaton_positive_a_star_well_defined: "automaton_well_defined (automaton_positive_a_star s1 s2 a)"
  unfolding automaton_positive_a_star_def automaton_well_defined_def by auto

lemma automaton_positive_a_star_omega_language: "omega_language_auto (automaton_positive_a_star s1 s2 a) = {\<lambda>n . a}"
proof -
  have sub: "omega_language_auto (automaton_positive_a_star s1 s2 a) \<subseteq> {\<lambda>n . a}" using omega_language_automaton_well_defined[OF automaton_positive_a_star_well_defined, of s1 s2 a] omega_language_well_defined_singleton_alphabet_iff[of "omega_language_auto (automaton_positive_a_star s1 s2 a)" a] unfolding automaton_positive_a_star_def by auto
  have "omega_run_well_defined (\<lambda>n . if n = 0 then s1 else s2) (automaton_positive_a_star s1 s2 a) (\<lambda>n . a)" unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def automaton_positive_a_star_def by auto
  moreover have "\<forall> n . \<exists> N > n . (\<lambda>(n::nat) . if n = 0 then s1 else s2) N \<in> accepting_states (automaton_positive_a_star s1 s2 a)" unfolding automaton_positive_a_star_def by auto 
  ultimately have "(\<lambda>n . a) \<in> omega_language_auto (automaton_positive_a_star s1 s2 a)" unfolding omega_language_auto_def omega_run_accepting_def by blast
  thus ?thesis using sub by blast
qed

lemma automata_positive_a_star_same_language:
  assumes "(s1 :: 's state) \<noteq> s2"
  shows "language_auto (automaton_infinite_language_empty_omega_language s1 s2 a) = language_auto (automaton_positive_a_star s1 s2 a)"
proof -
  let ?\<A>1 = "automaton_infinite_language_empty_omega_language s1 s2 a"
  let ?\<A>2 = "automaton_positive_a_star s1 s2 a"
  have well_def: "automaton_well_defined ?\<A>1" "automaton_well_defined ?\<A>2" using automaton_infinite_language_empty_omega_language_well_defined[OF assms, of a] automaton_positive_a_star_well_defined[of s1 s2 a] by fast+
  {
    fix \<A> :: "('s, 'a) automaton" assume assm: "initial_state \<A> = s1" "accepting_states \<A> = {s2}"
    {
      assume "[] \<in> language_auto \<A>"
      then obtain run where run: "length run = Suc 0" "run ! 0 = s1" "last run = s2" using assm unfolding language_auto_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def by auto
      have "run = [s1]" using run(1,2) by (cases run) auto
      hence False using run(3) assms by simp
    }
    hence "[] \<notin> language_auto \<A>" by blast
  }
  hence no_empty: "[] \<notin> language_auto ?\<A>1 \<and> [] \<notin> language_auto ?\<A>2" unfolding automaton_infinite_language_empty_omega_language_def automaton_positive_a_star_def by auto
  {
    fix word assume word: "word \<in> language_auto ?\<A>1 \<union> language_auto ?\<A>2"
    hence nonempty: "word \<noteq> []" using no_empty by auto
    have "set word \<subseteq> {a}" using word language_automaton_well_defined[OF well_def(1)] language_automaton_well_defined[OF well_def(2)] unfolding language_well_defined_def automaton_infinite_language_empty_omega_language_def automaton_positive_a_star_def word_well_defined_def by auto
    hence "word = replicate (length word) a" by (induction word) auto
    hence "word \<in> range (\<lambda>n . replicate (Suc n) a)" using nonempty by (cases "length word") auto
  }
  hence sub: "language_auto ?\<A>1 \<union> language_auto ?\<A>2 \<subseteq> range (\<lambda>n . replicate (Suc n) a)" by blast
  have L1: "range (\<lambda>n . replicate (Suc n) a) \<subseteq> language_auto ?\<A>1" using automaton_infinite_language_empty_omega_language_run_accepting[OF assms, of _ a] unfolding language_auto_def by fast
  {
    fix word assume "word \<in> range (\<lambda>n . replicate (Suc n) a)"
    then obtain n where word: "word = replicate (Suc n) a" by blast
    let ?run = "s1 # replicate (Suc n) s2"
    have "length ?run = Suc (length word)" using word by simp
    moreover have "?run ! 0 = initial_state ?\<A>2" "initial_state ?\<A>2 \<in> states ?\<A>2" unfolding automaton_positive_a_star_def by auto
    moreover {
      fix i assume i: "i < length word"
      have "(?run ! i, word ! i, ?run ! Suc i) \<in> transitions ?\<A>2"
      proof (cases i)
        case 0 thus ?thesis using word unfolding automaton_positive_a_star_def by simp
      next
        case (Suc k)
        have props: "k < n" "word ! i = a" using Suc i word by simp+
        hence less: "k < Suc n" by auto
        have "?run ! i = s2" "?run ! Suc i = s2" using Suc nth_replicate[OF less, of s2] props(1) by auto
        thus ?thesis using props(2) unfolding automaton_positive_a_star_def by simp
      qed
    }
    ultimately have "run_well_defined ?run ?\<A>2 word" unfolding run_well_defined_def pseudo_run_well_defined_def by blast
    moreover have "last ?run \<in> accepting_states ?\<A>2" unfolding automaton_positive_a_star_def by simp
    ultimately have "word \<in> language_auto ?\<A>2" unfolding language_auto_def run_accepting_def by blast
  }
  thus ?thesis using sub L1 by blast
qed

theorem existence_automata_same_finite_language_different_omega_languages:
  assumes "infinite (UNIV :: 's states)"
  shows "\<exists> (\<A>1 :: ('s, 'a) automaton) (\<A>2 :: ('s, 'a) automaton) . automaton_well_defined \<A>1 \<and> automaton_well_defined \<A>2 \<and> alphabet \<A>1 = alphabet \<A>2 \<and> language_auto \<A>1 = language_auto \<A>2 \<and> omega_language_auto \<A>1 \<noteq> omega_language_auto \<A>2"
proof -
  obtain s1 :: "'s state" where "s1 \<in> UNIV" by blast
  obtain s2 :: "'s state" where states: "s1 \<noteq> s2" using infinite_imp_nonempty[OF infinite_remove[OF assms, of s1], folded ex_in_conv] by fast
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  have "automaton_well_defined (automaton_infinite_language_empty_omega_language s1 s2 a)" "automaton_well_defined (automaton_positive_a_star s1 s2 a)" using automaton_infinite_language_empty_omega_language_well_defined[OF states, of a] automaton_positive_a_star_well_defined[of s1 s2 a] by fast+
  moreover have "alphabet (automaton_infinite_language_empty_omega_language s1 s2 a) = alphabet (automaton_positive_a_star s1 s2 a)" unfolding automaton_infinite_language_empty_omega_language_def automaton_positive_a_star_def by simp
  moreover have "omega_language_auto (automaton_infinite_language_empty_omega_language s1 s2 a) \<noteq> omega_language_auto (automaton_positive_a_star s1 s2 a)" using automaton_infinite_language_empty_omega_language_empty_omega_language[OF states, of a] automaton_positive_a_star_omega_language[of s1 s2 a] by blast
  ultimately show ?thesis using automata_positive_a_star_same_language[OF states, of a] by blast
qed

theorem existence_automata_same_omega_language_different_finite_languages: "\<exists> (\<A>1 :: ('s, 'a) automaton) (\<A>2 :: ('s, 'a) automaton) . automaton_well_defined \<A>1 \<and> automaton_well_defined \<A>2 \<and> alphabet \<A>1 = alphabet \<A>2 \<and> language_auto \<A>1 \<noteq> language_auto \<A>2 \<and> omega_language_auto \<A>1 = omega_language_auto \<A>2"
proof -
  obtain s :: "'s state" where "s \<in> UNIV" by blast
  let ?\<A>1 = "automaton_for_empty_set ({} :: 'a alphabet) s"
  let ?\<A>2 = "automaton_for_empty_string ({} :: 'a alphabet) s"
  have fin: "finite ({} :: 'a alphabet)" by blast
  have props1: "automaton_well_defined ?\<A>1 \<and> alphabet ?\<A>1 = {} \<and> language_auto ?\<A>1 = {}" using automaton_for_empty_set_correctness[OF fin, of s] by blast
  have props2: "automaton_well_defined ?\<A>2 \<and> alphabet ?\<A>2 = {} \<and> language_auto ?\<A>2 = {[]}" using automaton_for_empty_string_correctness[OF fin, of s] by blast
  have "omega_language_auto ?\<A>1 = {}" using omega_language_automaton_well_defined[of ?\<A>1] props1 omega_language_well_defined_empty_alphabet_iff[of "omega_language_auto (automaton_for_empty_set {} s)"] by auto
  moreover have "omega_language_auto ?\<A>2 = {}" using omega_language_automaton_well_defined[of ?\<A>2] props2 omega_language_well_defined_empty_alphabet_iff[of "omega_language_auto (automaton_for_empty_string {} s)"] by auto
  ultimately have "automaton_well_defined ?\<A>1 \<and> automaton_well_defined ?\<A>2 \<and> alphabet ?\<A>1 = alphabet ?\<A>2 \<and> language_auto ?\<A>1 \<noteq> language_auto ?\<A>2 \<and> omega_language_auto ?\<A>1 = omega_language_auto ?\<A>2" using props1 props2 by simp
  thus ?thesis by blast
qed

end