theory finite_automata_with_epsilon_transitions

imports finite_automata_general_language_constructions

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Evaluation of words with epsilon transitions, where Inr() represents epsilon\<close>
fun remove_epsilon :: "('a + unit) list \<Rightarrow> 'a list" where
  "remove_epsilon [] = []" |
  "remove_epsilon (Inl a # list) = a # remove_epsilon list" |
  "remove_epsilon (Inr() # list) = remove_epsilon list"

proposition remove_epsilon_append: "remove_epsilon (list1 @ list2) = remove_epsilon list1 @ remove_epsilon list2"
  by (induction list1 rule: remove_epsilon.induct) auto

lemma remove_epsilon_map_Inl: "remove_epsilon (map Inl list) = list"
  by (induction list) auto

lemma map_Inl_remove_epsilon:
  assumes "Inr() \<notin> set list"
  shows "map Inl (remove_epsilon list) = list"
  using assms by (induction list rule: remove_epsilon.induct) auto

lemma last_remove_epsilon:
  assumes "last list = Inl x" "list \<noteq> []"
  shows "last (remove_epsilon list) = x"
  using assms by (induction list rule: rev_induct) (auto simp: remove_epsilon_append)

definition epsilon_free_language :: "('a + unit) language \<Rightarrow> 'a language" where "epsilon_free_language L = image remove_epsilon L"

definition epsilon_free_alphabet :: "('a + unit) alphabet \<Rightarrow> 'a alphabet" where "epsilon_free_alphabet \<Sigma> = {a . Inl a \<in> \<Sigma>}"

lemma word_well_defined_inheritance:
  assumes "word_well_defined word' \<Sigma>" "word = remove_epsilon word'"
  shows "word_well_defined word (epsilon_free_alphabet \<Sigma>)"
  using assms unfolding word_well_defined_def epsilon_free_alphabet_def by (induction word' arbitrary: word rule: remove_epsilon.induct) auto

proposition epsilon_free_language_well_defined:
  assumes "language_well_defined L \<Sigma>"
  shows "language_well_defined (epsilon_free_language L) (epsilon_free_alphabet \<Sigma>)"
  using assms finite_vimageI[OF _ inj_Inl, of \<Sigma>] word_well_defined_inheritance[OF _ refl, of _ \<Sigma>] unfolding language_well_defined_def epsilon_free_language_def epsilon_free_alphabet_def vimage_def by blast

text \<open>Embedding an automaton into the epsilon-transition setting\<close>
definition automaton_to_epsilon_automaton :: "('s, 'a) automaton \<Rightarrow> ('s, 'a + unit) automaton" where
  "automaton_to_epsilon_automaton \<A> = Automaton
    (states \<A>)
    (image Inl (alphabet \<A>))
    (image (\<lambda>(s1, a, s2) . (s1, Inl a, s2)) (transitions \<A>))
    (initial_state \<A>)
    (accepting_states \<A>)"

lemma automaton_to_epsilon_automaton_alphabet: "epsilon_free_alphabet (alphabet (automaton_to_epsilon_automaton \<A>)) = alphabet \<A>"
  unfolding automaton_to_epsilon_automaton_def epsilon_free_alphabet_def by auto

proposition automaton_to_epsilon_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (automaton_to_epsilon_automaton \<A>)"
  using assms unfolding automaton_well_defined_def automaton_to_epsilon_automaton_def by auto

proposition automaton_to_epsilon_automaton_run_accepting_iff: "run_accepting run \<A> word \<longleftrightarrow> run_accepting run (automaton_to_epsilon_automaton \<A>) (map Inl word)"
  unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def automaton_to_epsilon_automaton_def by force

text \<open>Language equivalence of the epsilon-automaton embedding\<close>
theorem automaton_to_epsilon_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "language_auto \<A> = epsilon_free_language (language_auto (automaton_to_epsilon_automaton \<A>))"
proof -
  have words: "\<forall> word' \<in> language_auto (automaton_to_epsilon_automaton \<A>) . Inr() \<notin> set word'" using language_automaton_well_defined[OF automaton_to_epsilon_automaton_well_defined[OF assms]] unfolding language_well_defined_def word_well_defined_def automaton_to_epsilon_automaton_def by auto
  have "word \<in> language_auto \<A> \<longleftrightarrow> map Inl word \<in> language_auto (automaton_to_epsilon_automaton \<A>)" for word using automaton_to_epsilon_automaton_run_accepting_iff[of _ \<A> word] unfolding language_auto_def by blast
  hence "word \<in> language_auto \<A> \<longleftrightarrow> word \<in> epsilon_free_language (language_auto (automaton_to_epsilon_automaton \<A>))" for word using map_Inl_remove_epsilon[OF words[rule_format]] remove_epsilon_map_Inl[of word] unfolding epsilon_free_language_def by force
  thus ?thesis by blast
qed

text \<open>Correctness of the epsilon-automaton embedding\<close>
theorem automaton_to_epsilon_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (automaton_to_epsilon_automaton \<A>) \<and> epsilon_free_alphabet (alphabet (automaton_to_epsilon_automaton \<A>)) = alphabet \<A> \<and> epsilon_free_language (language_auto (automaton_to_epsilon_automaton \<A>)) = language_auto \<A>"
  using automaton_to_epsilon_automaton_well_defined[OF assms] automaton_to_epsilon_automaton_alphabet[of \<A>] automaton_to_epsilon_automaton_language_correctness[OF assms] by blast

text \<open>Pseudo-runs consisting only of epsilon-transitions\<close>
definition epsilon_pseudo_run_well_defined :: "'s run \<Rightarrow> ('s, 'a + unit) automaton \<Rightarrow> 's state \<Rightarrow> bool" where "epsilon_pseudo_run_well_defined eps_run \<A> s = pseudo_run_well_defined eps_run \<A> s (replicate (length eps_run - 1) (Inr()))"

text \<open>Epsilon connectivity between states\<close>
definition epsilon_connected :: "'s state \<Rightarrow> ('s, 'a + unit) automaton \<Rightarrow> 's state \<Rightarrow> bool" where "epsilon_connected s1 \<A> s2 = (\<exists> eps_run . epsilon_pseudo_run_well_defined eps_run \<A> s1 \<and> last eps_run = s2)"

lemma epsilon_connected_reflexivity:
  assumes "s \<in> states \<A>"
  shows "epsilon_connected s \<A> s"
proof -
  have "epsilon_pseudo_run_well_defined [s] \<A> s" using assms unfolding epsilon_pseudo_run_well_defined_def pseudo_run_well_defined_def by auto
  thus ?thesis unfolding epsilon_connected_def by force
qed

lemma epsilon_connected_successor:
  assumes "epsilon_connected s1 \<A> s2" "(s2, Inr(), s) \<in> transitions \<A>"
  shows "epsilon_connected s1 \<A> s"
proof -
  obtain eps_run where eps_run: "epsilon_pseudo_run_well_defined eps_run \<A> s1" "last eps_run = s2" using assms(1) unfolding epsilon_connected_def by blast
  have nonempty: "eps_run \<noteq> []" using eps_run(1) unfolding epsilon_pseudo_run_well_defined_def pseudo_run_well_defined_def by auto
  hence Suc: "Suc (length eps_run - 1) = length (eps_run @ [s]) - 1" by auto
  have "epsilon_pseudo_run_well_defined (eps_run @ [s]) \<A> s1" using prun_well_defined_induction_snoc[OF eps_run(1)[unfolded epsilon_pseudo_run_well_defined_def] assms(2)[folded eps_run(2)], unfolded replicate_append_same[folded replicate_Suc[unfolded Suc]]] nonempty unfolding epsilon_pseudo_run_well_defined_def by simp
  thus ?thesis unfolding epsilon_connected_def by auto
qed

theorem epsilon_connected_transitivity:
  assumes "epsilon_connected s1 \<A> s2" "epsilon_connected s2 \<A> s3"
  shows "epsilon_connected s1 \<A> s3"
proof -
  obtain eps_run1 eps_run2 where eps_run: "epsilon_pseudo_run_well_defined eps_run1 \<A> s1" "last eps_run1 = s2" "epsilon_pseudo_run_well_defined eps_run2 \<A> s2" "last eps_run2 = s3" using assms unfolding epsilon_connected_def by blast
  have nonempty: "eps_run2 \<noteq> []" using eps_run(3) unfolding epsilon_pseudo_run_well_defined_def pseudo_run_well_defined_def by force
  then obtain n where "length eps_run2 = Suc n" by (cases eps_run2) auto
  hence len: "(length eps_run1 - 1) + (length eps_run2 - 1) = length (butlast eps_run1 @ eps_run2) - 1" by auto
  have "epsilon_pseudo_run_well_defined (butlast eps_run1 @ eps_run2) \<A> s1" using pseudo_run_well_defined_append[OF eps_run(1)[unfolded epsilon_pseudo_run_well_defined_def] eps_run(3)[folded eps_run(2), unfolded epsilon_pseudo_run_well_defined_def], unfolded replicate_add[of "length eps_run1 - 1" "length eps_run2 - 1" "Inr()", unfolded len, symmetric]] unfolding epsilon_pseudo_run_well_defined_def .
  moreover have "last (butlast eps_run1 @ eps_run2) = s3" using nonempty eps_run(4) by simp
  ultimately show ?thesis unfolding epsilon_connected_def by blast
qed

definition epsilon_closure :: "'s state \<Rightarrow> ('s, 'a + unit) automaton \<Rightarrow> 's states" where "epsilon_closure s \<A> = {s' . epsilon_connected s \<A> s'}"

proposition epsilon_closure_sub_states:
  assumes "automaton_well_defined \<A>"
  shows "epsilon_closure s \<A> \<subseteq> states \<A>"
using last_of_prun_is_state[OF assms] unfolding epsilon_closure_def epsilon_connected_def epsilon_pseudo_run_well_defined_def by blast

text \<open>Transformation of epsilon-automata into epsilon-free automata\<close>
definition epsilon_automaton_to_automaton :: "('s, 'a + unit) automaton \<Rightarrow> ('s, 'a) automaton" where
  "epsilon_automaton_to_automaton \<A> = Automaton
    (states \<A>)
    (epsilon_free_alphabet (alphabet \<A>))
    (\<Union> s \<in> states \<A> . {(s, a, s2) | s1 s2 a . s1 \<in> epsilon_closure s \<A> \<and> (s1, Inl a, s2) \<in> transitions \<A>})
    (initial_state \<A>)
    {s \<in> states \<A> . epsilon_closure s \<A> \<inter> accepting_states \<A> \<noteq> {}}"

lemma epsilon_automaton_to_automaton_alphabet: "alphabet (epsilon_automaton_to_automaton \<A>) = epsilon_free_alphabet (alphabet \<A>)"
  unfolding epsilon_automaton_to_automaton_def by simp

proposition epsilon_automaton_to_automaton_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (epsilon_automaton_to_automaton \<A>)"
proof -
  let ?\<A> = "epsilon_automaton_to_automaton \<A>"
  have "finite (states ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding automaton_well_defined_def epsilon_automaton_to_automaton_def by force+
  moreover have "finite (alphabet ?\<A>)" using assms finite_vimageI[OF _ inj_Inl, of "alphabet \<A>"] unfolding automaton_well_defined_def epsilon_automaton_to_automaton_def epsilon_free_alphabet_def vimage_def by force
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    then obtain s1 where s1: "s \<in> states \<A>" "s1 \<in> epsilon_closure s \<A>" "(s1, Inl a, s') \<in> transitions \<A>" unfolding epsilon_automaton_to_automaton_def by auto
    have "s' \<in> states \<A>" "Inl a \<in> alphabet \<A>" using transition_components_well_defined[OF assms s1(3)] by auto
    hence "s \<in> states ?\<A> \<and> a \<in> alphabet ?\<A> \<and> s' \<in> states ?\<A>" using s1(1) unfolding epsilon_automaton_to_automaton_def epsilon_free_alphabet_def by auto
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by force
qed

text \<open>Removal of epsilon-transitions from runs\<close>
fun remove_epsilon_run_by_word_helper :: "'s run \<Rightarrow> ('a + unit) word \<Rightarrow> 's run" where
  "remove_epsilon_run_by_word_helper _ [] = []" |
  "remove_epsilon_run_by_word_helper [] _ = []" |
  "remove_epsilon_run_by_word_helper (s # run) (Inr() # word) = remove_epsilon_run_by_word_helper run word" |
  "remove_epsilon_run_by_word_helper (s # run) (Inl a # word) = s # remove_epsilon_run_by_word_helper run word"

definition remove_epsilon_run_by_word :: "'s run \<Rightarrow> ('a + unit) word \<Rightarrow> 's run" where "remove_epsilon_run_by_word run word = (run ! 0) # remove_epsilon_run_by_word_helper (tl run) word"

lemma remove_epsilon_run_by_word_helper_append:
  assumes "length run1 = length word1"
  shows "remove_epsilon_run_by_word_helper (run1 @ run2) (word1 @ word2) = remove_epsilon_run_by_word_helper run1 word1 @ remove_epsilon_run_by_word_helper run2 word2"
  using assms by (induction run1 word1 rule: remove_epsilon_run_by_word_helper.induct) auto

proposition remove_epsilon_run_by_word_snoc:
  assumes "length (run1 :: 's run) = Suc (length word1)"
  shows "remove_epsilon_run_by_word (run1 @ run2) (word1 @ word2) = remove_epsilon_run_by_word run1 word1 @ remove_epsilon_run_by_word_helper run2 word2 \<and> length (remove_epsilon_run_by_word run1 word1) = Suc (length (remove_epsilon word1))"
proof - 
  {
    fix run word assume "length (run :: 's run) = length (word :: ('a + unit) word)"
    hence "remove_epsilon_run_by_word_helper (run @ run2) (word @ word2) = remove_epsilon_run_by_word_helper run word @ remove_epsilon_run_by_word_helper run2 word2" "length (remove_epsilon_run_by_word_helper run word) = length (remove_epsilon word)" by (induction run word rule: remove_epsilon_run_by_word_helper.induct) auto
  }
  thus ?thesis using assms unfolding remove_epsilon_run_by_word_def by (cases run1) auto
qed

lemma last_element_of_remove_epsilon_run_by_word:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined (run @ [s]) \<A> s' word"
  shows "last (remove_epsilon_run_by_word (run @ [s]) word) = s \<or> epsilon_connected (last (remove_epsilon_run_by_word (run @ [s]) word)) \<A> s"
using assms(2) proof (induction word arbitrary: run s rule: rev_induct)
  case Nil thus ?case unfolding run_well_defined_def pseudo_run_well_defined_def remove_epsilon_run_by_word_def by force
next
  case (snoc a word)
  have prun: "pseudo_run_well_defined (run @ [s]) \<A> s' (word @ [a])" using snoc.prems by auto
  hence len: "length run = Suc (length word)" unfolding pseudo_run_well_defined_def by auto
  hence nonempty: "run \<noteq> []" by auto
  have split: "pseudo_run_well_defined run \<A> s' word" "(last run, a, s) \<in> transitions \<A>" using prun_well_defined_snoc[OF prun] by auto
  show ?case
  proof (cases a)
    case (Inl b) thus ?thesis using remove_epsilon_run_by_word_snoc[OF len, of "[s]" "[a]", THEN conjunct1] by simp
  next
    case Inr
    hence eps: "a = Inr()" by simp
    have prem: "pseudo_run_well_defined (butlast run @ [last run]) \<A> s' word" using split(1) nonempty by simp
    have "last (remove_epsilon_run_by_word run word) = last run \<or> epsilon_connected (last (remove_epsilon_run_by_word run word)) \<A> (last run)" using snoc.IH[OF prem] nonempty by simp
    hence "epsilon_connected (last (remove_epsilon_run_by_word run word)) \<A> s" using epsilon_connected_reflexivity[OF transition_components_well_defined[OF assms(1) split(2), THEN conjunct1]] epsilon_connected_successor[OF _ split(2)[unfolded eps], of "last (remove_epsilon_run_by_word run word)"] by auto
    thus ?thesis using remove_epsilon_run_by_word_snoc[OF len, of "[s]" "[a]", THEN conjunct1] unfolding eps by simp
  qed
qed

lemma remove_epsilon_run_by_word_transitions:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined run \<A> s' word"
  shows "\<forall> i < length (remove_epsilon word) . (remove_epsilon_run_by_word run word ! i, remove_epsilon word ! i, remove_epsilon_run_by_word run word ! Suc i) \<in> transitions (epsilon_automaton_to_automaton \<A>)"
using assms(2) proof (induction word arbitrary: run rule: rev_induct)
  case Nil show ?case unfolding remove_epsilon_run_by_word_def by auto
next
  case (snoc a word)
  have len: "length run = Suc (Suc (length word))" using snoc.prems unfolding pseudo_run_well_defined_def by auto
  hence nonempty: "run \<noteq> []" by auto
  hence prem: "pseudo_run_well_defined (butlast run @ [last run]) \<A> s' (word @ [a])" using snoc.prems by simp
  have split: "pseudo_run_well_defined (butlast run) \<A> s' word" "(last (butlast run), a, last run) \<in> transitions \<A>" using prun_well_defined_snoc[OF prem] by auto
  have len': "length (butlast run) = Suc (length word)" using len by simp
  have cut: "remove_epsilon_run_by_word run (word @ [a]) = remove_epsilon_run_by_word (butlast run) word @ remove_epsilon_run_by_word_helper [last run] [a]" using remove_epsilon_run_by_word_snoc[OF len', of "[last run]" "[a]", THEN conjunct1] nonempty by simp
  show ?case
  proof (cases a)
    let ?cut = "remove_epsilon_run_by_word (butlast run) word"
    let ?word = "remove_epsilon word"
    case (Inl b)
    hence cut_eq: "remove_epsilon_run_by_word run (word @ [a]) = ?cut @ [last run]" using cut by simp
    have word_eq: "remove_epsilon (word @ [a]) = ?word @ [b]" using Inl remove_epsilon_append[of word "[a]"] by auto
    have first: "\<forall> i < length ?word . ((?cut @ [last run]) ! i, (?word @ [b]) ! i, (?cut @ [last run]) ! Suc i) \<in> transitions (epsilon_automaton_to_automaton \<A>)" using snoc.IH[OF split(1)] remove_epsilon_run_by_word_snoc[OF len', THEN conjunct2] unfolding nth_append by force
    have nonempty': "butlast run \<noteq> []" using len' by force
    hence prem': "pseudo_run_well_defined (butlast (butlast run) @ [last (butlast run)]) \<A> s' word" using split(1) by simp
    have last_prop: "last ?cut = last (butlast run) \<or> epsilon_connected (last ?cut) \<A> (last (butlast run))" using last_element_of_remove_epsilon_run_by_word[OF assms(1) prem'] nonempty' by simp
    hence cut_state: "last ?cut \<in> states \<A>" using transition_components_well_defined[OF assms(1) split(2), THEN conjunct1] unfolding epsilon_connected_def epsilon_pseudo_run_well_defined_def pseudo_run_well_defined_def by fastforce
    have "epsilon_connected (last ?cut) \<A> (last (butlast run))" using last_prop epsilon_connected_reflexivity[OF cut_state] by auto
    hence "last (butlast run) \<in> epsilon_closure (last ?cut) \<A>" unfolding epsilon_closure_def by simp
    hence trans: "(last ?cut, b, last run) \<in> transitions (epsilon_automaton_to_automaton \<A>)" using cut_state split(2) Inl unfolding epsilon_automaton_to_automaton_def by auto   
    have nonempty_cut: "?cut \<noteq> []" using remove_epsilon_run_by_word_snoc[OF len', THEN conjunct2] by auto
    have equi: "(?cut @ [last run]) ! length ?word = last ?cut" "(?word @ [b]) ! length ?word = b" "(?cut @ [last run]) ! Suc (length ?word) = last run" using remove_epsilon_run_by_word_snoc[OF len', THEN conjunct2] last_conv_nth[OF nonempty_cut] unfolding nth_append by auto
    have last_step: "((?cut @ [last run]) ! length ?word, (?word @ [b]) ! length ?word, (?cut @ [last run]) ! Suc (length ?word)) \<in> transitions (epsilon_automaton_to_automaton \<A>)" using trans unfolding equi .    
    have "\<forall> i < length (?word @ [b]) . i < length ?word \<or> i = length ?word" by force
    hence "\<forall> i < length (?word @ [b]) . ((?cut @ [last run]) ! i, (?word @ [b]) ! i, (?cut @ [last run]) ! Suc i) \<in> transitions (epsilon_automaton_to_automaton \<A>)" using first last_step by blast
    thus ?thesis using cut_eq word_eq by simp
  next
    case Inr
    hence "remove_epsilon_run_by_word run (word @ [a]) = remove_epsilon_run_by_word (butlast run) word" using cut by simp
    moreover have "remove_epsilon (word @ [a]) = remove_epsilon word" using Inr remove_epsilon_append[of word "[a]"] by simp
    ultimately show ?thesis using snoc.IH[OF split(1)] by simp
  qed
qed

lemma epsilon_automaton_to_automaton_language_left:
  assumes "automaton_well_defined \<A>"
  shows "epsilon_free_language (language_auto \<A>) \<subseteq> language_auto (epsilon_automaton_to_automaton \<A>)"
proof
  fix word assume "word \<in> epsilon_free_language (language_auto \<A>)"
  then obtain word' where word': "word' \<in> language_auto \<A>" "word = remove_epsilon word'" unfolding epsilon_free_language_def by blast
  obtain run where run: "pseudo_run_well_defined run \<A> (initial_state \<A>) word'" "last run \<in> accepting_states \<A>" using word'(1) unfolding language_auto_def run_accepting_def run_well_defined_def by blast
  have props: "length run = Suc (length word')" "run ! 0 = initial_state \<A>" using run(1) unfolding pseudo_run_well_defined_def by auto
  have nonempty: "run \<noteq> []" using props(1) by auto
  have prem: "pseudo_run_well_defined (butlast run @ [last run]) \<A> (initial_state \<A>) word'" using run(1) nonempty by simp
  have "(remove_epsilon_run_by_word run word') ! 0 = initial_state (epsilon_automaton_to_automaton \<A>)" using props(2) unfolding remove_epsilon_run_by_word_def epsilon_automaton_to_automaton_def by auto
  moreover have "initial_state (epsilon_automaton_to_automaton \<A>) \<in> states (epsilon_automaton_to_automaton \<A>)" using epsilon_automaton_to_automaton_well_defined[OF assms] unfolding automaton_well_defined_def by blast
  ultimately have run': "run_well_defined (remove_epsilon_run_by_word run word') (epsilon_automaton_to_automaton \<A>) (remove_epsilon word')" using remove_epsilon_run_by_word_transitions[OF assms run(1)] remove_epsilon_run_by_word_snoc[OF props(1), THEN conjunct2] unfolding run_well_defined_def pseudo_run_well_defined_def by blast
  have "epsilon_connected (last (remove_epsilon_run_by_word run word')) \<A> (last run)" using last_element_of_remove_epsilon_run_by_word[OF assms prem] epsilon_connected_reflexivity[OF last_of_prun_is_state[OF assms run(1)]] nonempty by auto
  hence "last (remove_epsilon_run_by_word run word') \<in> accepting_states (epsilon_automaton_to_automaton \<A>)" using last_of_prun_is_state[OF epsilon_automaton_to_automaton_well_defined[OF assms] run'[unfolded run_well_defined_def]] run(2) unfolding epsilon_automaton_to_automaton_def epsilon_closure_def by auto
  thus "word \<in> language_auto (epsilon_automaton_to_automaton \<A>)" using run' word'(2) unfolding language_auto_def run_accepting_def by blast
qed

lemma remove_epsilon_replicate: "remove_epsilon (replicate n (Inr())) = []"
  by (induction n) auto

lemma epsilon_automaton_to_automaton_run_right:
  assumes "automaton_well_defined \<A>" "run_well_defined run (epsilon_automaton_to_automaton \<A>) word"
  shows "\<exists> run' word' . run_well_defined run' \<A> word' \<and> last run' = last run \<and> remove_epsilon word' = word"
using assms(2) proof (induction word arbitrary: run rule: rev_induct)
  case Nil
  hence "length run = Suc 0" "run ! 0 = initial_state (epsilon_automaton_to_automaton \<A>)" unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  hence "last run = initial_state \<A>" unfolding epsilon_automaton_to_automaton_def by (cases run) auto
  hence "run_well_defined [initial_state \<A>] \<A> [] \<and> last [initial_state \<A>] = last run \<and> remove_epsilon [] = []" using assms(1) unfolding run_well_defined_def pseudo_run_well_defined_def automaton_well_defined_def by auto
  thus ?case by blast
next
  case (snoc a word)
  have "run \<noteq> []" using snoc.prems unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  hence prem: "pseudo_run_well_defined (butlast run @ [last run]) (epsilon_automaton_to_automaton \<A>) (initial_state (epsilon_automaton_to_automaton \<A>)) (word @ [a])" using snoc.prems unfolding run_well_defined_def by simp
  have split: "run_well_defined (butlast run) (epsilon_automaton_to_automaton \<A>) word" "(last (butlast run), a, last run) \<in> transitions (epsilon_automaton_to_automaton \<A>)" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by auto
  obtain run_eps word_eps where run_eps: "run_well_defined run_eps \<A> word_eps" "last run_eps = last (butlast run)" "remove_epsilon word_eps = word" using snoc.IH[OF split(1)] by blast
  obtain s where s: "s \<in> epsilon_closure (last (butlast run)) \<A>" "(s, Inl a, last run) \<in> transitions \<A>" using split(2) unfolding epsilon_automaton_to_automaton_def by auto
  obtain eps_run where eps: "epsilon_pseudo_run_well_defined eps_run \<A> (last (butlast run))" "last eps_run = s" using s(1) unfolding epsilon_closure_def epsilon_connected_def by blast
  have eps_prun: "pseudo_run_well_defined eps_run \<A> (last run_eps) (replicate (length eps_run - 1) (Inr()))" using eps(1)[folded run_eps(2)] unfolding epsilon_pseudo_run_well_defined_def by auto
  have prefix: "pseudo_run_well_defined (run_eps @ tl eps_run) \<A> (initial_state \<A>) (word_eps @ replicate (length eps_run - 1) (Inr()))" "last eps_run = last (run_eps @ tl eps_run)" using pseudo_run_well_defined_append_tl[OF run_eps(1)[unfolded run_well_defined_def] eps_prun] by auto
  have "run_well_defined (run_eps @ tl eps_run @ [last run]) \<A> (word_eps @ replicate (length eps_run - 1) (Inr()) @ [Inl a])" using prun_well_defined_induction_snoc[OF prefix(1) s(2)[unfolded prefix(2)[unfolded eps(2)]]] unfolding run_well_defined_def by simp
  moreover have "remove_epsilon (word_eps @ replicate (length eps_run - 1) (Inr()) @ [Inl a]) = word @ [a]" using remove_epsilon_append[of word_eps "replicate (length eps_run - 1) (Inr()) @ [Inl a]", unfolded run_eps(3) remove_epsilon_append[of "replicate (length eps_run - 1) (Inr())" "[Inl a]", unfolded remove_epsilon_replicate[of "length eps_run - 1"]]] by auto
  ultimately show ?case by force
qed

lemma epsilon_automaton_to_automaton_language_right:
  assumes "automaton_well_defined \<A>"
  shows "language_auto (epsilon_automaton_to_automaton \<A>) \<subseteq> epsilon_free_language (language_auto \<A>)"
proof
  fix word assume "word \<in> language_auto (epsilon_automaton_to_automaton \<A>)"
  then obtain run where run: "run_well_defined run (epsilon_automaton_to_automaton \<A>) word" "last run \<in> accepting_states (epsilon_automaton_to_automaton \<A>)" unfolding language_auto_def run_accepting_def by blast
  obtain s where s: "epsilon_connected (last run) \<A> s" "s \<in> accepting_states \<A>" using run(2) unfolding epsilon_automaton_to_automaton_def epsilon_closure_def by auto
  obtain run' word' where run': "run_well_defined run' \<A> word'" "last run' = last run" "remove_epsilon word' = word" using epsilon_automaton_to_automaton_run_right[OF assms run(1)] by blast
  obtain eps_run where eps: "epsilon_pseudo_run_well_defined eps_run \<A> (last run)" "last eps_run = s" using s(1) unfolding epsilon_connected_def by blast
  have eps_prun: "pseudo_run_well_defined eps_run \<A> (last run') (replicate (length eps_run - 1) (Inr()))" using eps(1)[folded run'(2)] unfolding epsilon_pseudo_run_well_defined_def by auto
  have "run_well_defined (run' @ tl eps_run) \<A> (word' @ replicate (length eps_run - 1) (Inr()))" "last (run' @ tl eps_run) = s" using pseudo_run_well_defined_append_tl[OF run'(1)[unfolded run_well_defined_def] eps_prun] eps(2) unfolding run_well_defined_def by auto
  hence "word' @ replicate (length eps_run - 1) (Inr()) \<in> language_auto \<A>" using s(2) unfolding language_auto_def run_accepting_def by blast
  moreover have "remove_epsilon (word' @ replicate (length eps_run - 1) (Inr())) = word" using remove_epsilon_append[of word' "replicate (length eps_run - 1) (Inr())", unfolded run'(3) remove_epsilon_replicate[of "length eps_run - 1"]] by simp
  ultimately show "word \<in> epsilon_free_language (language_auto \<A>)" unfolding epsilon_free_language_def by blast
qed

text \<open>Language equivalence of the epsilon-automaton-to-automaton\<close>
theorem epsilon_automaton_to_automaton_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "language_auto (epsilon_automaton_to_automaton \<A>) = epsilon_free_language (language_auto \<A>)"
  using epsilon_automaton_to_automaton_language_left[OF assms] epsilon_automaton_to_automaton_language_right[OF assms] by blast

text \<open>Correctness of the epsilon-automaton-to-automaton construction\<close>
theorem epsilon_automaton_to_automaton_correctness:
  assumes "automaton_well_defined \<A>"
  shows "automaton_well_defined (epsilon_automaton_to_automaton \<A>) \<and> alphabet (epsilon_automaton_to_automaton \<A>) = epsilon_free_alphabet (alphabet \<A>) \<and> language_auto (epsilon_automaton_to_automaton \<A>) = epsilon_free_language (language_auto \<A>)"
  using epsilon_automaton_to_automaton_well_defined[OF assms] epsilon_automaton_to_automaton_alphabet[of \<A>] epsilon_automaton_to_automaton_language_correctness[OF assms] by blast

theorem expressive_power_automata_epsilon_automata: "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and>  alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = image epsilon_free_language {L . \<exists> (\<A> :: ('s, 'a + unit) automaton) . automaton_well_defined \<A> \<and> epsilon_free_alphabet (alphabet \<A>) = \<Sigma> \<and> language_auto \<A> = L}"
proof
  show "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A>  = L} \<subseteq> image epsilon_free_language {L . \<exists> (\<A> :: ('s, 'a + unit) automaton) . automaton_well_defined \<A> \<and> epsilon_free_alphabet (alphabet \<A>) = \<Sigma> \<and> language_auto \<A> = L}" using automaton_to_epsilon_automaton_correctness by blast
  show "image epsilon_free_language {L . \<exists> (\<A> :: ('s, 'a + unit) automaton) . automaton_well_defined \<A> \<and> epsilon_free_alphabet (alphabet \<A>) = \<Sigma> \<and> language_auto \<A> = L} \<subseteq> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}" using epsilon_automaton_to_automaton_correctness by blast
qed




text \<open>Transformation of a multi-initial automaton into an epsilon-automaton with a single initial state\<close>
definition multi_initial_to_epsilon_automaton :: "('s, 'a) multi_initial_automaton \<Rightarrow> ('s + unit, 'a + unit) automaton" where
  "multi_initial_to_epsilon_automaton \<A> = Automaton
    ((image Inl (states_multi \<A>)) \<union> {Inr()})
    (image Inl (alphabet_multi \<A>) \<union> {Inr()})
    ((image (\<lambda>(s1, a, s2) . (Inl s1, Inl a, Inl s2)) (transitions_multi \<A>)) \<union> {(Inr(), Inr(), Inl s) | s . s \<in> initial_states_multi \<A>})
    (Inr())
    (image Inl (accepting_states_multi \<A>))"

lemma multi_initial_to_epsilon_automaton_alphabet: "alphabet (epsilon_automaton_to_automaton (multi_initial_to_epsilon_automaton \<A>)) = alphabet_multi \<A>"
  unfolding epsilon_automaton_to_automaton_def multi_initial_to_epsilon_automaton_def epsilon_free_alphabet_def by force

proposition multi_initial_to_epsilon_automaton_well_defined:
  assumes "automaton_well_defined_multi \<A>"
  shows "automaton_well_defined (multi_initial_to_epsilon_automaton \<A>)"
proof -
  let ?\<A> = "multi_initial_to_epsilon_automaton \<A>"
  have "finite (states ?\<A>)" "finite (alphabet ?\<A>)" "initial_state ?\<A> \<in> states ?\<A>" "accepting_states ?\<A> \<subseteq> states ?\<A>" using assms unfolding multi_initial_to_epsilon_automaton_def automaton_well_defined_multi_def by auto
  moreover {
    fix s a s' assume "(s, a, s') \<in> transitions ?\<A>"
    hence cases: "(\<exists> t1 b t2 . (t1, b, t2) \<in> transitions_multi \<A> \<and> s = Inl t1 \<and> a = Inl b \<and> s' = Inl t2) \<or> (\<exists> t . t \<in> initial_states_multi \<A> \<and> s = Inr() \<and> a = Inr() \<and> s' = Inl t)" unfolding multi_initial_to_epsilon_automaton_def by auto
    hence "s \<in> states ?\<A> \<and> a \<in> alphabet ?\<A> \<and> s' \<in> states ?\<A>"
    proof (cases "\<exists> t . t \<in> initial_states_multi \<A> \<and> s = Inr() \<and> a = Inr() \<and> s' = Inl t")
      case True
      then obtain t where "t \<in> initial_states_multi \<A>" "s = Inr()" "a = Inr()" "s' = Inl t" by blast
      thus ?thesis using assms unfolding automaton_well_defined_multi_def multi_initial_to_epsilon_automaton_def by auto
    next
      case False
      then obtain t1 b t2 where trans: "(t1, b, t2) \<in> transitions_multi \<A>" "s = Inl t1" "a = Inl b" "s' = Inl t2" using cases by blast
      show ?thesis using transition_components_well_defined_multi[OF assms trans(1)] trans(2-4) unfolding multi_initial_to_epsilon_automaton_def by auto
    qed
  }
  ultimately show ?thesis unfolding automaton_well_defined_def by blast
qed

proposition multi_initial_to_epsilon_automaton_run_left:
  assumes "automaton_well_defined_multi \<A>" "run_well_defined_multi run \<A> word"
  shows "run_well_defined (Inr() # map Inl run) (multi_initial_to_epsilon_automaton \<A>) (Inr() # map Inl word) \<and> last (Inr() # map Inl run) = Inl (last run)"
proof -
  have props: "length run = Suc (length word)" "run ! 0 \<in> initial_states_multi \<A>" "\<forall> i < length word . (run ! i, word ! i, run ! Suc i) \<in> transitions_multi \<A>" using assms(2) unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def by auto
  have nonempty: "run \<noteq> []" using props(1) by auto
  hence "last (Inr() # map Inl run) = Inl (last run)" using last_map[OF nonempty, of Inl] by simp
  moreover {
    fix i assume i: "i < length (Inr() # map Inl word)"
    have "((Inr() # map Inl run) ! i, (Inr() # map Inl word) ! i, (Inr() # map Inl run) ! Suc i) \<in> transitions (multi_initial_to_epsilon_automaton \<A>)"
    proof (cases i)
      case 0 thus ?thesis using nonempty props(2) unfolding multi_initial_to_epsilon_automaton_def by auto
    next
      case (Suc j)
      hence j: "j < length word" using i by simp
      thus ?thesis using Suc props(1) props(3)[rule_format, OF j] unfolding multi_initial_to_epsilon_automaton_def by force
    qed
  }
  moreover have "initial_state (multi_initial_to_epsilon_automaton \<A>) \<in> states (multi_initial_to_epsilon_automaton \<A>)" using multi_initial_to_epsilon_automaton_well_defined[OF assms(1)] unfolding automaton_well_defined_def by blast
  moreover have "(Inr() # map Inl run) ! 0 = initial_state (multi_initial_to_epsilon_automaton \<A>)" unfolding multi_initial_to_epsilon_automaton_def by simp
  ultimately show ?thesis using props(1) unfolding run_well_defined_def pseudo_run_well_defined_def by force
qed

lemma multi_initial_to_epsilon_automaton_language_left:
  assumes "automaton_well_defined_multi \<A>"
  shows "image (\<lambda>word . Inr() # map Inl word) (language_auto_multi \<A>) \<subseteq> language_auto (multi_initial_to_epsilon_automaton \<A>)"
proof
  fix word assume "word \<in> image (\<lambda>word . Inr() # map Inl word) (language_auto_multi \<A>)"
  then obtain word' where word': "word' \<in> language_auto_multi \<A>" "word = Inr() # map Inl word'" by blast
  then obtain run where run: "run_well_defined_multi run \<A> word'" "last run \<in> accepting_states_multi \<A>" unfolding language_auto_multi_def run_accepting_multi_def by blast
  have transformed: "run_well_defined (Inr() # map Inl run) (multi_initial_to_epsilon_automaton \<A>) (Inr() # map Inl word')" "last (Inr() # map Inl run) = Inl (last run)" using multi_initial_to_epsilon_automaton_run_left[OF assms run(1)] by auto
  have "last (Inr() # map Inl run) \<in> accepting_states (multi_initial_to_epsilon_automaton \<A>)" using transformed(2) run(2) unfolding multi_initial_to_epsilon_automaton_def by auto
  thus "word \<in> language_auto (multi_initial_to_epsilon_automaton \<A>)" using transformed(1)[folded word'(2)] unfolding language_auto_def run_accepting_def by blast
qed

proposition multi_initial_to_epsilon_automaton_run_right:
  assumes "automaton_well_defined_multi \<A>" "run_well_defined run (multi_initial_to_epsilon_automaton \<A>) (word @ [a])"
  shows "\<exists> run' word' . run_well_defined_multi run' \<A> word' \<and> Inl (last run') = last run \<and> Inr() # map Inl word' = word @ [a]"
using assms(2) proof (induction word arbitrary: run a rule: rev_induct)
  case Nil
  hence props: "run ! 0 = Inr()" "(run ! 0, a, run ! Suc 0) \<in> transitions (multi_initial_to_epsilon_automaton \<A>)" "length run = Suc (Suc 0)" unfolding run_well_defined_def pseudo_run_well_defined_def multi_initial_to_epsilon_automaton_def by auto
  obtain s where s: "a = Inr()" "s \<in> initial_states_multi \<A>" "run ! Suc 0 = Inl s" using props(2)[unfolded props(1)] unfolding multi_initial_to_epsilon_automaton_def by auto
  have "s \<in> states_multi \<A>" using s(2) assms(1) unfolding automaton_well_defined_multi_def by auto
  hence "run_well_defined_multi [s] \<A> []" using s(2) unfolding run_well_defined_multi_def pseudo_run_well_defined_multi_def by auto
  moreover have "last run = Inl s" using props(3) s(3) by (cases run; cases "tl run") auto
  ultimately show ?case using s(1) by auto
next
  case (snoc a' word)
  have nonempty: "run \<noteq> []" using snoc.prems unfolding run_well_defined_def pseudo_run_well_defined_def by auto
  hence prem: "pseudo_run_well_defined (butlast run @ [last run]) (multi_initial_to_epsilon_automaton \<A>) (initial_state (multi_initial_to_epsilon_automaton \<A>)) ((word @ [a']) @ [a])" using snoc.prems unfolding run_well_defined_def by simp
  have split: "run_well_defined (butlast run) (multi_initial_to_epsilon_automaton \<A>) (word @ [a'])" "(last (butlast run), a, last run) \<in> transitions (multi_initial_to_epsilon_automaton \<A>)" using prun_well_defined_snoc[OF prem] unfolding run_well_defined_def by auto
  obtain run' word' where run': "run_well_defined_multi run' \<A> word'" "Inl (last run') = last (butlast run)" "Inr() # map Inl word' = word @ [a']" using snoc.IH[OF split(1)] by blast
  obtain b s where trans: "a = Inl b" "last run = Inl s" "(last run', b, s) \<in> transitions_multi \<A>" using split(2)[folded run'(2)] unfolding multi_initial_to_epsilon_automaton_def by auto
  have "Inr() # map Inl (word' @ [b]) = (word @ [a']) @ [a]" using run'(3) trans(1) by simp
  thus ?case using run_well_defined_induction_snoc_multi[OF run'(1) trans(3)] trans(2) by fastforce
qed

lemma multi_initial_to_epsilon_automaton_language_right:
  assumes "automaton_well_defined_multi \<A>"
  shows "language_auto (multi_initial_to_epsilon_automaton \<A>) \<subseteq> image (\<lambda>word . Inr() # map Inl word) (language_auto_multi \<A>)"
proof
  fix word assume "word \<in> language_auto (multi_initial_to_epsilon_automaton \<A>)"
  then obtain run where run: "run_well_defined run (multi_initial_to_epsilon_automaton \<A>) word" "last run \<in> accepting_states (multi_initial_to_epsilon_automaton \<A>)" unfolding language_auto_def run_accepting_def by blast
  hence nonempty: "word \<noteq> []" unfolding run_well_defined_def pseudo_run_well_defined_def multi_initial_to_epsilon_automaton_def by (cases run) auto
  obtain word' where word': "word = word' @ [last word]" using append_butlast_last_id[OF nonempty] by metis
  hence prem: "run_well_defined run (multi_initial_to_epsilon_automaton \<A>) (word' @ [last word])" using run(1) by simp
  obtain run'' word'' where run'': "run_well_defined_multi run'' \<A> word''" "Inl (last run'') = last run" "Inr() # map Inl word'' = word" using multi_initial_to_epsilon_automaton_run_right[OF assms prem, folded word'] by blast
  have "word'' \<in> language_auto_multi \<A>" using run''(1) run(2)[folded run''(2)] unfolding language_auto_multi_def run_accepting_multi_def multi_initial_to_epsilon_automaton_def by auto
  thus "word \<in> image (\<lambda>word . Inr() # map Inl word) (language_auto_multi \<A>)" using run''(3) by blast
qed

text \<open>Language equivalence of the multi-initial-to-epsilon-automaton\<close>
theorem multi_initial_to_epsilon_automaton_image_language_correctness:
  assumes "automaton_well_defined_multi \<A>"
  shows "language_auto (multi_initial_to_epsilon_automaton \<A>) = image (\<lambda>word . Inr() # map Inl word) (language_auto_multi \<A>)"
  using multi_initial_to_epsilon_automaton_language_left[OF assms] multi_initial_to_epsilon_automaton_language_right[OF assms] by blast

lemma remove_epsilon_image_multi_initial: "image remove_epsilon (image (\<lambda>word . Inr() # map Inl word) (language_auto_multi \<A>)) = language_auto_multi \<A>"
  using image_image[of remove_epsilon "\<lambda>word . Inr() # map Inl word" "language_auto_multi \<A>", unfolded remove_epsilon.simps(3)[of "map Inl _", unfolded remove_epsilon_map_Inl]] by simp

corollary multi_initial_to_epsilon_automaton_epsilon_free_language_correctness:
  assumes "automaton_well_defined_multi \<A>"
  shows "epsilon_free_language (language_auto (multi_initial_to_epsilon_automaton \<A>)) = language_auto_multi \<A>"
  using multi_initial_to_epsilon_automaton_image_language_correctness[OF assms] remove_epsilon_image_multi_initial[of \<A>] unfolding epsilon_free_language_def by argo

text \<open>Language equivalence of the combined multi-initial-to-epsilon-automaton and epsilon-elimination constructions\<close>
theorem multi_initial_to_epsilon_automaton_language_correctness:
  assumes "automaton_well_defined_multi \<A>"
  shows "language_auto (epsilon_automaton_to_automaton (multi_initial_to_epsilon_automaton \<A>)) = language_auto_multi \<A>"
  using epsilon_automaton_to_automaton_language_correctness[OF multi_initial_to_epsilon_automaton_well_defined[OF assms]] multi_initial_to_epsilon_automaton_epsilon_free_language_correctness[OF assms] by simp

text \<open>Correctness of the combined multi-initial-to-automaton transformation\<close>
theorem multi_initial_via_epsilon_automaton_correctness:
  assumes "automaton_well_defined_multi \<A>"
  shows "automaton_well_defined (epsilon_automaton_to_automaton (multi_initial_to_epsilon_automaton \<A>)) \<and> alphabet (epsilon_automaton_to_automaton (multi_initial_to_epsilon_automaton \<A>)) = alphabet_multi \<A> \<and> language_auto (epsilon_automaton_to_automaton (multi_initial_to_epsilon_automaton \<A>)) = language_auto_multi \<A>"
  using epsilon_automaton_to_automaton_well_defined[OF multi_initial_to_epsilon_automaton_well_defined[OF assms]] multi_initial_to_epsilon_automaton_alphabet[of \<A>] multi_initial_to_epsilon_automaton_language_correctness[OF assms] unfolding epsilon_automaton_to_automaton_def by blast

end