theory regular_expressions

imports finite_automata_iterative_approaches

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

datatype 'a regular_expression = Empty_set | Empty_string | Singleton "'a symbol" | Concatenation "'a regular_expression" "'a regular_expression" | Alternation "'a regular_expression" "'a regular_expression" | Kleene_star "'a regular_expression"

fun alphabet_RE :: "'a regular_expression \<Rightarrow> 'a alphabet" where
  "alphabet_RE Empty_set = {}" |
  "alphabet_RE Empty_string = {}" |
  "alphabet_RE (Singleton a) = {a}" |
  "alphabet_RE (Concatenation r1 r2) = alphabet_RE r1 \<union> alphabet_RE r2" |
  "alphabet_RE (Alternation r1 r2) = alphabet_RE r1 \<union> alphabet_RE r2" |
  "alphabet_RE (Kleene_star r) = alphabet_RE r"

lemma finite_alphabet_RE: "finite (alphabet_RE r)"
  by (induction r) auto

definition RE_well_defined :: "'a regular_expression \<Rightarrow> 'a alphabet \<Rightarrow> bool" where "RE_well_defined r \<Sigma> = (finite \<Sigma> \<and> alphabet_RE r \<subseteq> \<Sigma>)"

proposition empty_set_well_defined: "RE_well_defined Empty_set \<Sigma> \<longleftrightarrow> finite \<Sigma>"
 unfolding RE_well_defined_def by auto

proposition empty_string_well_defined: "RE_well_defined Empty_string \<Sigma> \<longleftrightarrow> finite \<Sigma>"
 unfolding RE_well_defined_def by auto

proposition singleton_well_defined: "RE_well_defined (Singleton a) \<Sigma> \<longleftrightarrow> finite \<Sigma> \<and> a \<in> \<Sigma>"
 unfolding RE_well_defined_def by auto

proposition concatenation_well_defined: "RE_well_defined (Concatenation r1 r2) \<Sigma> \<longleftrightarrow> RE_well_defined r1 \<Sigma> \<and> RE_well_defined r2 \<Sigma>"
  unfolding RE_well_defined_def by auto

proposition alternation_well_defined: "RE_well_defined (Alternation r1 r2) \<Sigma> \<longleftrightarrow> RE_well_defined r1 \<Sigma> \<and> RE_well_defined r2 \<Sigma>"
  unfolding RE_well_defined_def by auto

proposition kleene_star_well_defined: "RE_well_defined (Kleene_star r) \<Sigma> \<longleftrightarrow> RE_well_defined r \<Sigma>"
  unfolding RE_well_defined_def by auto

fun language_RE :: "'a regular_expression \<Rightarrow> 'a language" where
  "language_RE Empty_set = {}" |
  "language_RE Empty_string = {[]}" |
  "language_RE (Singleton a) = {[a]}" |
  "language_RE (Concatenation r1 r2) = concatenation_language (language_RE r1) (language_RE r2)" |
  "language_RE (Alternation r1 r2) = language_RE r1 \<union> language_RE r2" |
  "language_RE (Kleene_star r) = kleene_star_language (language_RE r)"

proposition language_RE_word_well_defined:
  assumes "word \<in> language_RE r" "RE_well_defined r \<Sigma>"
  shows "word_well_defined word \<Sigma>"
using assms proof (induction r arbitrary: word)
  case Empty_set thus ?case by auto
next
  case Empty_string thus ?case unfolding word_well_defined_def by auto
next
  case (Singleton a) thus ?case unfolding word_well_defined_def RE_well_defined_def by auto
next
  case (Concatenation r1 r2)
  have "word \<in> concatenation_language (language_RE r1) (language_RE r2)" using Concatenation.prems(1) by auto
  then obtain word1 word2 where word: "word = word1 @ word2" "word1 \<in> language_RE r1" "word2 \<in> language_RE r2" unfolding concatenation_language_def by auto
  have well_def: "RE_well_defined r1 \<Sigma>" "RE_well_defined r2 \<Sigma>" using Concatenation.prems(2)[unfolded concatenation_well_defined[of r1 r2 \<Sigma>]] by auto
  show ?case using Concatenation.IH(1)[OF word(2) well_def(1)] Concatenation.IH(2)[OF word(3) well_def(2)] word(1) unfolding word_well_defined_def by auto
next
  case (Alternation r1 r2) thus ?case using alternation_well_defined[of r1 r2 \<Sigma>] by auto
next
  case (Kleene_star r)
  have "word \<in> kleene_star_language (language_RE r)" using Kleene_star.prems(1) by auto
  then obtain i where "word \<in> kleene_star_language_helper (language_RE r) i" unfolding kleene_star_language_def by fast
  thus ?case
  proof (induction i arbitrary: word)
    case 0 thus ?case unfolding word_well_defined_def by auto
  next
    case (Suc i)
    have "word \<in> concatenation_language (kleene_star_language_helper (language_RE r) i) (language_RE r)" using Suc.prems by simp
    then obtain word1 word2 where words: "word = word1 @ word2" "word1 \<in> kleene_star_language_helper (language_RE r) i" "word2 \<in> language_RE r" unfolding concatenation_language_def by auto
    show ?case using Suc.IH[OF words(2)] Kleene_star.IH[OF words(3) Kleene_star.prems(2)[unfolded kleene_star_well_defined[of r \<Sigma>]]] words(1) unfolding word_well_defined_def by simp
  qed
qed

proposition language_RE_well_defined:
  assumes "RE_well_defined r \<Sigma>"
  shows "language_well_defined (language_RE r) \<Sigma>"
  using assms language_RE_word_well_defined[OF _ assms] unfolding language_well_defined_def RE_well_defined_def by auto

proposition language_RE_well_defined_not_implies_RE_well_defined:
  assumes "infinite (UNIV :: 'a alphabet)"
  shows "\<exists> (r :: 'a regular_expression) (\<Sigma> :: 'a alphabet) . language_well_defined (language_RE r) \<Sigma> \<and> \<not> RE_well_defined r \<Sigma>"
proof -
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  obtain b :: "'a symbol" where symbols: "a \<noteq> b" using infinite_imp_nonempty[OF infinite_remove[OF assms(1), of a], folded ex_in_conv] by fast
  let ?r = "Concatenation Empty_set (Singleton a)"
  have "language_RE ?r = concatenation_language {} {[a]}" by simp
  hence "language_RE ?r = {}" unfolding concatenation_language_def by simp
  hence "language_well_defined (language_RE ?r) {b}" unfolding language_well_defined_def by simp
  moreover have "\<not> RE_well_defined ?r {b}" using symbols unfolding RE_well_defined_def by simp
  ultimately show ?thesis by blast
qed




text \<open>Automaton constructions for the basic regular expressions\<close>
definition automaton_for_empty_set :: "'a alphabet \<Rightarrow> 's state \<Rightarrow> ('s, 'a) automaton" where "automaton_for_empty_set \<Sigma> s = Automaton {s} \<Sigma> {} s {}"

proposition automaton_for_empty_set_correctness:
  assumes "finite \<Sigma>"
  shows "automaton_well_defined (automaton_for_empty_set \<Sigma> s) \<and> alphabet (automaton_for_empty_set \<Sigma> s) = \<Sigma> \<and> language_auto (automaton_for_empty_set \<Sigma> s) = {}"
  using assms no_accepting_states_implies_empty_language[of "automaton_for_empty_set \<Sigma> s"] unfolding automaton_well_defined_def automaton_for_empty_set_def by force

corollary existence_automaton_for_empty_set_same_type:
  assumes "finite \<Sigma>"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = {}"
  using automaton_for_empty_set_correctness[OF assms] by fast

definition automaton_for_empty_string :: "'a alphabet \<Rightarrow> 's state \<Rightarrow> ('s, 'a) automaton" where "automaton_for_empty_string \<Sigma> s = Automaton {s} \<Sigma> {} s {s}"

proposition automaton_for_empty_string_correctness:
  assumes "finite \<Sigma>"
  shows "automaton_well_defined (automaton_for_empty_string \<Sigma> s) \<and> alphabet (automaton_for_empty_string \<Sigma> s) = \<Sigma> \<and> language_auto (automaton_for_empty_string \<Sigma> s) = {[]}"
proof -
  have "automaton_well_defined (automaton_for_empty_string \<Sigma> s)" using assms unfolding automaton_well_defined_def automaton_for_empty_string_def by auto
  moreover have "alphabet (automaton_for_empty_string \<Sigma> s) = \<Sigma>" unfolding automaton_for_empty_string_def by auto
  moreover have "language_auto (automaton_for_empty_string \<Sigma> s) = {[]}"
  proof
    {
      fix word assume "word \<in> language_auto (automaton_for_empty_string \<Sigma> s)"
      then obtain run where "run_accepting run (automaton_for_empty_string \<Sigma> s) word" unfolding language_auto_def by blast
      hence "word = []" unfolding automaton_for_empty_string_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def by (cases word) auto
    }
    thus "language_auto (automaton_for_empty_string \<Sigma> s) \<subseteq> {[]}" by blast
    {
      fix word :: "'a word" assume "word \<in> {[]}"
      hence "word = []" by simp
      moreover have "run_accepting [s] (automaton_for_empty_string \<Sigma> s) []" unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def automaton_for_empty_string_def by force
      ultimately have "word \<in> language_auto (automaton_for_empty_string \<Sigma> s)" unfolding language_auto_def by blast
    }
    thus "{[]} \<subseteq> language_auto (automaton_for_empty_string \<Sigma> s)" by blast
  qed
  ultimately show ?thesis by blast
qed

corollary existence_automaton_for_empty_string_same_type:
  assumes "finite \<Sigma>"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = {[]}"
  using automaton_for_empty_string_correctness[OF assms] by metis

definition automaton_for_singleton :: "'a alphabet \<Rightarrow> 'a symbol \<Rightarrow> 's state \<Rightarrow> 's state \<Rightarrow> ('s, 'a) automaton" where "automaton_for_singleton \<Sigma> a s1 s2 = Automaton {s1, s2} \<Sigma> {(s1, a, s2)} s1 {s2}"

proposition automaton_for_singleton_correctness:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "s1 \<noteq> s2"
  shows "automaton_well_defined (automaton_for_singleton \<Sigma> a s1 s2) \<and> alphabet (automaton_for_singleton \<Sigma> a s1 s2) = \<Sigma> \<and> language_auto (automaton_for_singleton \<Sigma> a s1 s2) = {[a]}"
proof -
  have "automaton_well_defined (automaton_for_singleton \<Sigma> a s1 s2)" using assms(1,2) unfolding automaton_well_defined_def automaton_for_singleton_def by auto
  moreover have "alphabet (automaton_for_singleton \<Sigma> a s1 s2) = \<Sigma>" unfolding automaton_for_singleton_def by auto
  moreover have "language_auto (automaton_for_singleton \<Sigma> a s1 s2) = {[a]}"
  proof
    {
      fix word assume "word \<in> language_auto (automaton_for_singleton \<Sigma> a s1 s2)"
      then obtain run where run: "run_accepting run (automaton_for_singleton \<Sigma> a s1 s2) word" unfolding language_auto_def by blast
      have "word \<in> {[a]}"
      proof (cases word)
        case Nil
        hence props: "length run = Suc 0" "run ! 0 = s1" "last run = s2" using run unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def automaton_for_singleton_def by force+
        have "run = [s1]" using props(1,2) by (cases run) auto
        thus ?thesis using props(3) assms(3) by simp
      next
        case (Cons b word')
        hence cons1: "word = b # word'" by blast
        show ?thesis
        proof (cases word')
          case Nil
          have equi: "b = a" using run[unfolded cons1 Nil] unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def automaton_for_singleton_def by force
          show ?thesis using cons1[unfolded equi Nil] by simp
        next
          case (Cons c word'')
          have "(run ! 0, b, run ! Suc 0) \<in> transitions (automaton_for_singleton \<Sigma> a s1 s2)" "(run ! Suc 0, c, run ! Suc (Suc 0)) \<in> transitions (automaton_for_singleton \<Sigma> a s1 s2)" using run[unfolded cons1 Cons] unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def by force+
          thus ?thesis using assms(3) unfolding automaton_for_singleton_def by force
        qed
      qed
    }
    thus "language_auto (automaton_for_singleton \<Sigma> a s1 s2) \<subseteq> {[a]}" by blast
    {
      fix word assume "word \<in> {[a]}"
      hence "word = [a]" by simp
      moreover have "run_accepting [s1, s2] (automaton_for_singleton \<Sigma> a s1 s2) [a]" unfolding run_accepting_def run_well_defined_def pseudo_run_well_defined_def automaton_for_singleton_def by force
      ultimately have "word \<in> language_auto (automaton_for_singleton \<Sigma> a s1 s2)" unfolding language_auto_def by blast
    }
    thus "{[a]} \<subseteq> language_auto (automaton_for_singleton \<Sigma> a s1 s2)" by auto
  qed
  ultimately show ?thesis by blast
qed

corollary existence_automaton_for_singleton_same_type:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = {[a]}"
proof -
  obtain s1 :: 's where "s1 \<in> UNIV" by blast
  obtain s2 :: 's where states: "s1 \<noteq> s2" using infinite_imp_nonempty[OF infinite_remove[OF assms(3), of s1], folded ex_in_conv] by fast
  show ?thesis using automaton_for_singleton_correctness[OF assms(1,2) states] by blast
qed

text \<open>Construction of finite automata from regular expressions\<close>
theorem existence_automaton_for_regular_expression:
  assumes "RE_well_defined (r :: 'a regular_expression) \<Sigma>" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = language_RE r"
using assms(1) proof (induction r)
  case Empty_set thus ?case using existence_automaton_for_empty_set_same_type[of \<Sigma>] unfolding RE_well_defined_def by auto
next
  case Empty_string thus ?case using existence_automaton_for_empty_string_same_type[of \<Sigma>] unfolding RE_well_defined_def by auto
next
  case (Singleton a) thus ?case using existence_automaton_for_singleton_same_type[OF _ _ assms(2), of \<Sigma> a] unfolding RE_well_defined_def by auto
next
  case (Concatenation r1 r2)
  have well_def: "RE_well_defined r1 \<Sigma>" "RE_well_defined r2 \<Sigma>" using Concatenation.prems[unfolded concatenation_well_defined[of r1 r2 \<Sigma>]] by auto
  obtain \<A>1 :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1" "alphabet \<A>1 = \<Sigma>" "language_auto \<A>1 = language_RE r1" using Concatenation.IH(1)[OF well_def(1)] by blast
  obtain \<A>2 :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2" "alphabet \<A>2 = \<Sigma>" "language_auto \<A>2 = language_RE r2" using Concatenation.IH(2)[OF well_def(2)] by blast
  obtain \<A> :: "('s, 'a) automaton" where "automaton_well_defined \<A>" "alphabet \<A> = alphabet \<A>1 \<union> alphabet \<A>2" "language_auto \<A> = concatenation_language (language_auto \<A>1) (language_auto \<A>2)" using existence_concatenation_automaton_same_type[OF A1(1) A2(1) assms(2)] by blast
  thus ?case using A1(2,3) A2(2,3) by auto
next
  case (Alternation r1 r2)
  have well_def: "RE_well_defined r1 \<Sigma>" "RE_well_defined r2 \<Sigma>" using Alternation.prems[unfolded alternation_well_defined[of r1 r2 \<Sigma>]] by auto
  obtain \<A>1 :: "('s, 'a) automaton" where A1: "automaton_well_defined \<A>1" "alphabet \<A>1 = \<Sigma>" "language_auto \<A>1 = language_RE r1" using Alternation.IH(1)[OF well_def(1)] by blast
  obtain \<A>2 :: "('s, 'a) automaton" where A2: "automaton_well_defined \<A>2" "alphabet \<A>2 = \<Sigma>" "language_auto \<A>2 = language_RE r2" using Alternation.IH(2)[OF well_def(2)] by blast
  obtain \<A> :: "('s, 'a) automaton" where "automaton_well_defined \<A>" "alphabet \<A> = alphabet \<A>1 \<union> alphabet \<A>2" "language_auto \<A> = language_auto \<A>1 \<union> language_auto \<A>2" using existence_union_automaton_from_multi_same_type[OF A1(1) A2(1) assms(2)] by blast
  thus ?case using A1(2,3) A2(2,3) by auto
next
  case (Kleene_star r)
  obtain \<A>' :: "('s, 'a) automaton" where A': "automaton_well_defined \<A>'" "alphabet \<A>' = \<Sigma>" "language_auto \<A>' = language_RE r" using Kleene_star.IH[OF Kleene_star.prems[unfolded kleene_star_well_defined[of r \<Sigma>]]] by blast
  obtain \<A> :: "('s, 'a) automaton" where "automaton_well_defined \<A>" "alphabet \<A> = alphabet \<A>'" "language_auto \<A> = kleene_star_language (language_auto \<A>')" using existence_kleene_star_automaton_same_type[OF A'(1) assms(2)] by blast
  thus ?case using A'(2,3) by auto
qed




text \<open>Construction of regular expressions from finite automata\<close>
fun alternation_list :: "'a list \<Rightarrow> 'a regular_expression" where
  "alternation_list [] = Empty_set" |
  "alternation_list (a # list) = Alternation (Singleton a) (alternation_list list)"

lemma alphabet_RE_alternation_list: "alphabet_RE (alternation_list alist) = set alist"
  by (induction alist) auto

lemma language_RE_alternation_list: "language_RE (alternation_list alist) = {[a] | a . a \<in> set alist}"
  by (induction alist) auto

definition enum_of_finite :: "'a set \<Rightarrow> 'a list" where "enum_of_finite S = (SOME list . set list = S \<and> distinct list)"

theorem enum_of_finite_correctness:
  assumes "finite S"
  shows "set (enum_of_finite S) = S"
  using exE_some[OF finite_distinct_list[OF assms], of "enum_of_finite S", THEN conjunct1] unfolding enum_of_finite_def by blast

definition transition_symbols_from_x_to_y :: "('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> 's state \<Rightarrow> 'a set" where "transition_symbols_from_x_to_y \<A> x y = {a . (x, a, y) \<in> transitions \<A>}"

lemma transition_symbols_subset_alphabet:
  assumes "automaton_well_defined \<A>"
  shows "transition_symbols_from_x_to_y \<A> x y \<subseteq> alphabet \<A>"
  using transition_components_well_defined[OF assms] unfolding transition_symbols_from_x_to_y_def by fast

definition transition_RE_from_x_to_y :: "('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> 's state \<Rightarrow> 'a regular_expression" where "transition_RE_from_x_to_y \<A> x y = alternation_list (enum_of_finite (transition_symbols_from_x_to_y \<A> x y))"

proposition transition_RE_from_x_to_y_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "RE_well_defined (transition_RE_from_x_to_y \<A> x y) (alphabet \<A>)"
proof -
  have "alphabet_RE (transition_RE_from_x_to_y \<A> x y) = transition_symbols_from_x_to_y \<A> x y" using alphabet_RE_alternation_list[of "enum_of_finite (transition_symbols_from_x_to_y \<A> x y)", folded transition_RE_from_x_to_y_def] unfolding enum_of_finite_correctness[OF finite_subset[OF transition_symbols_subset_alphabet[OF assms] assms[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct1]]] .
  thus ?thesis using assms transition_symbols_subset_alphabet[OF assms, of x y] unfolding RE_well_defined_def automaton_well_defined_def by argo
qed

definition RX_empty :: "('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> 's state \<Rightarrow> 'a regular_expression" where "RX_empty \<A> x y = Alternation (if x = y then Empty_string else Empty_set) (transition_RE_from_x_to_y \<A> x y)" 

proposition RX_empty_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "RE_well_defined (RX_empty \<A> x y) (alphabet \<A>)"
  using assms[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct1, folded empty_set_well_defined] assms[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct1, folded empty_string_well_defined] transition_RE_from_x_to_y_well_defined[OF assms, of x y] unfolding RX_empty_def alternation_well_defined by auto

lemma RX_empty_language:
  assumes "automaton_well_defined \<A>"
  shows "language_RE (RX_empty \<A> x y) = (if x = y then {[]} \<union> {[a] | a . (x, a, y) \<in> transitions \<A>} else {[a] | a . (x, a, y) \<in> transitions \<A>})"
proof -
  have "language_RE (transition_RE_from_x_to_y \<A> x y) = {[a] | a . a \<in> transition_symbols_from_x_to_y \<A> x y}" using language_RE_alternation_list[of "enum_of_finite (transition_symbols_from_x_to_y \<A> x y)", folded transition_RE_from_x_to_y_def] unfolding enum_of_finite_correctness[OF finite_subset[OF transition_symbols_subset_alphabet[OF assms] assms[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct1]]] .
  hence "language_RE (transition_RE_from_x_to_y \<A> x y) = {[a] | a . (x, a, y) \<in> transitions \<A>}" unfolding transition_symbols_from_x_to_y_def by simp
  thus ?thesis unfolding RX_empty_def by auto
qed

function (domintros) RX :: "'s states \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 's state \<Rightarrow> 's state \<Rightarrow> 'a regular_expression" where "RX X \<A> x y = (if X = {} then RX_empty \<A> x y else let z = SOME z . z \<in> X in Alternation (Concatenation (RX (X - {z}) \<A> x z) (Concatenation (Kleene_star (RX (X - {z}) \<A> z z)) (RX (X - {z}) \<A> z y))) (RX (X - {z}) \<A> x y))"
  by pat_completeness auto

lemma RX_termination:
  assumes "finite X"
  shows "RX_dom (X, \<A>, x, y)"
using assms proof (induction "card X" arbitrary: X x y)
  case 0
  hence "X = {}" by simp  
  thus ?case using RX.domintros by fast
next
  case (Suc n)
  define z where "z = (SOME z . z \<in> X)"
  have "X \<noteq> {}" using Suc.hyps(2) by force
  hence "z \<in> X" unfolding some_in_eq z_def .
  hence props: "n = card (X - {z})" "finite (X - {z})" using Suc.hyps(2) Suc.prems by auto
  have "RX_dom (X - {z}, \<A>, x, z)" "RX_dom (X - {z}, \<A>, z, z)" "RX_dom (X - {z}, \<A>, z, y)" "RX_dom (X - {z}, \<A>, x, y)" using Suc.hyps(1)[OF props] by auto
  thus ?case using RX.domintros unfolding z_def by fast
qed

proposition RX_empty_set: "RX {} \<A> x y = RX_empty \<A> x y"
  using RX.psimps[OF RX_termination[of "{}" \<A> x y], simplified] .

proposition RX_well_defined:
  assumes "automaton_well_defined \<A>" "X \<subseteq> states \<A>"
  shows "RE_well_defined (RX X \<A> x y) (alphabet \<A>)"
using assms(2) proof (induction "card X" arbitrary: X x y)
  case 0
  have "X = {}" using finite_subset[OF 0(2) assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]] 0(1) by auto
  thus ?case using RX_empty_well_defined[OF assms(1), of x y, folded RX_empty_set] by auto
next
  case (Suc n)
  define z where "z = (SOME z . z \<in> X)"
  have nonempty: "X \<noteq> {}" using Suc.hyps(2) by auto
  hence "z \<in> X" unfolding some_in_eq z_def .
  hence props: "n = card (X - {z})" "X - {z} \<subseteq> states \<A>" using Suc.hyps(2) finite_subset[OF Suc.prems assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]] Suc.prems by force+
  have "RX X \<A> x y = Alternation (Concatenation (RX (X - {z}) \<A> x z) (Concatenation (Kleene_star (RX (X - {z}) \<A> z z)) (RX (X - {z}) \<A> z y))) (RX (X - {z}) \<A> x y)" using RX.psimps[OF RX_termination[OF finite_subset[OF Suc.prems assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]]], of \<A> x y] nonempty unfolding z_def by meson
  thus ?case using Suc.hyps(1)[OF props] alternation_well_defined[of "Concatenation (RX (X - {z}) \<A> x z) (Concatenation (Kleene_star (RX (X - {z}) \<A> z z)) (RX (X - {z}) \<A> z y))" "RX (X - {z}) \<A> x y" "alphabet \<A>", unfolded concatenation_well_defined[of "RX (X - {z}) \<A> x z" "Concatenation (Kleene_star (RX (X - {z}) \<A> z z)) (RX (X - {z}) \<A> z y)" "alphabet \<A>", unfolded concatenation_well_defined[of "Kleene_star (RX (X - {z}) \<A> z z)" "RX (X - {z}) \<A> z y" "alphabet \<A>", unfolded kleene_star_well_defined[of "RX (X - {z}) \<A> z z" "alphabet \<A>"]]]] by presburger
qed

definition LX :: "('s, 'a) automaton \<Rightarrow> 's states \<Rightarrow> 's state \<Rightarrow> 's state \<Rightarrow> 'a language" where "LX \<A> X x y = {word . \<exists> run . pseudo_run_well_defined run \<A> x word \<and> last run = y \<and> set (butlast (tl run)) \<subseteq> X}"

proposition LX_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "language_well_defined (LX \<A> X x y) (alphabet \<A>)"
  using assms well_defined_implies_word_well_defined[OF assms] unfolding LX_def automaton_well_defined_def language_well_defined_def by fast

lemma LX_empty_word_iff:
  assumes "x \<in> states \<A>"
  shows "[] \<in> LX \<A> X x y \<longleftrightarrow> x = y"
proof
  assume "[] \<in> LX \<A> X x y"
  then obtain run where "pseudo_run_well_defined run \<A> x []" "last run = y" unfolding LX_def by blast
  thus "x = y" unfolding pseudo_run_well_defined_def by (cases run) auto
next
  assume "x = y"
  hence "pseudo_run_well_defined [x] \<A> x []" "last [x] = y" "set (butlast (tl [x])) \<subseteq> X" using assms unfolding pseudo_run_well_defined_def by auto
  thus "[] \<in> LX \<A> X x y" unfolding LX_def by blast
qed

lemma LX_empty_language:
  assumes "automaton_well_defined \<A>" "x \<in> states \<A>"
  shows "LX \<A> {} x y = language_RE (RX_empty \<A> x y)"
proof
  {
    fix word assume "word \<in> LX \<A> {} x y"
    then obtain run where run: "pseudo_run_well_defined run \<A> x word" "last run = y" "set (butlast (tl run)) \<subseteq> {}" unfolding LX_def by blast
    have props: "length run = Suc (length word)" "run ! 0 = x" "\<forall> k < length word . (run ! k, word ! k, run ! Suc k) \<in> transitions \<A>" using run(1) unfolding pseudo_run_well_defined_def by auto
    have nonempty: "run \<noteq> []" using props(1) by force
    hence length: "length run = Suc 0 \<or> length run = Suc (Suc 0)" using run(3) by (cases run; cases "tl run"; cases "tl (tl run)") auto
    have "word \<in> language_RE (RX_empty \<A> x y)"
    proof (cases "length run = Suc 0")
      case True
      hence "word = [] \<and> x = y" using run(2) props(1,2) by (cases run) auto
      thus ?thesis using RX_empty_language[OF assms(1), of x y] by auto
    next
      case False
      hence false: "length run = Suc (Suc 0)" using length by blast
      hence equi: "last run = run ! Suc 0" using last_conv_nth[OF nonempty] by auto
      have "length word = Suc 0" "(x, word ! 0, y) \<in> transitions \<A>" using false props(1) props(3)[rule_format, of 0] unfolding props(2) run(2)[unfolded equi] by auto
      then obtain a where "word = [a]" "(x, a, y) \<in> transitions \<A>" by (cases word) auto
      thus ?thesis using RX_empty_language[OF assms(1), of x y] by auto
    qed
  }
  thus "LX \<A> {} x y \<subseteq> language_RE (RX_empty \<A> x y)" by blast
  {
    fix word assume "word \<in> language_RE (RX_empty \<A> x y)"
    hence word: "word \<in> (if x = y then {[]} \<union> {[a] | a . (x, a, y) \<in> transitions \<A>} else {[a] | a . (x, a, y) \<in> transitions \<A>})" using RX_empty_language[OF assms(1), of x y] by simp
    have "word \<in> LX \<A> {} x y"
    proof (cases "word = []")
      case True
      hence equi: "x = y" using word by (cases "x = y") auto
      show ?thesis using equi[folded LX_empty_word_iff[OF assms(2), of "{}", folded True]] .
    next
      case False
      then obtain a where a: "word = [a]" "(x, a, y) \<in> transitions \<A>" using word by (cases "x = y") auto
      have "pseudo_run_well_defined [x, y] \<A> x [a]" using assms(2) a(2) unfolding pseudo_run_well_defined_def by auto
      hence "[a] \<in> LX \<A> {} x y" unfolding LX_def by auto
      thus ?thesis using a(1) by simp
    qed
  }
  thus "language_RE (RX_empty \<A> x y) \<subseteq> LX \<A> {} x y" by blast
qed

lemma word_partition_prun:
  assumes "automaton_well_defined \<A>" "pseudo_run_well_defined prun \<A> x word" "last prun = y" "z \<in> set (butlast prun)" "set (butlast prun) \<subseteq> X \<union> {z}"
  shows "\<exists> word1 word2 prun1 prun2 . word = word1 @ word2 \<and> set (butlast prun1) \<subseteq> X \<and> pseudo_run_well_defined prun1 \<A> x word1 \<and> last prun1 = z \<and> pseudo_run_well_defined prun2 \<A> z word2 \<and> last prun2 = y \<and> set (butlast (tl prun2)) \<subseteq> X \<union> {z}"
proof -
  obtain xs ys where split: "butlast prun = xs @ z # ys" "z \<notin> set xs" using split_list_first[OF assms(4)] by blast
  have len: "length prun = Suc (length word)" using assms(2) unfolding pseudo_run_well_defined_def by blast
  hence nonempty: "prun \<noteq> []" by auto
  have prun_eq: "prun = xs @ z # (ys @ [last prun])" using append_butlast_last_id[OF nonempty] split(1) by simp
  let ?k = "length xs"
  have "?k < length (butlast prun)" "(butlast prun) ! ?k = z" using split(1) unfolding nth_append by auto
  hence k: "?k < length prun" "prun ! ?k = z" unfolding butlast_conv_take by auto
  have k_word: "?k \<le> length word" using k(1) len by simp
  have prefix: "take (Suc ?k) prun = xs @ [z]"  using arg_cong[OF prun_eq, of "take (Suc ?k)"] by simp
  hence in_X: "set (butlast (take (Suc ?k) prun)) \<subseteq> X" using split assms(5) by auto
  have "butlast (tl (drop ?k prun)) = ys" using arg_cong[OF prun_eq, of "\<lambda>l . butlast (tl (drop ?k l))"] by simp
  hence tail: "set (butlast (tl (drop ?k prun))) \<subseteq> X \<union> {z}" using split(1) assms(5) by auto
  have "word = take ?k word @ drop ?k word" by simp
  moreover have "last (take (Suc ?k) prun) = z" using prefix by simp
  moreover have "last (drop ?k prun) = y" using prun_eq assms(3) by auto
  ultimately show ?thesis using in_X tail pseudo_run_well_defined_drop[OF assms(1,2) k_word, unfolded k(2)] pseudo_run_well_defined_take[OF assms(2)] by blast
qed

proposition LX_partition:
  assumes "automaton_well_defined \<A>" "X \<subseteq> states \<A>" "word \<in> LX \<A> (X \<union> {z}) x y"
  shows "word \<in> LX \<A> X x y \<or> (\<exists> word1 word2 . word = word1 @ word2 \<and> word1 \<noteq> [] \<and> word1 \<in> LX \<A> X x z \<and> word2 \<in> LX \<A> (X \<union> {z}) z y)"
proof (cases "z \<in> X")
  case True
  hence "X \<union> {z} = X" by blast
  thus ?thesis using assms(3) by auto
next
  case False
  hence false: "z \<notin> X" by blast
  obtain run where run: "pseudo_run_well_defined run \<A> x word" "last run = y" "set (butlast (tl run)) \<subseteq> X \<union> {z}" using assms(3) unfolding LX_def by blast
  have props: "length run = Suc (length word)" "run ! 0 = x" using run(1) unfolding pseudo_run_well_defined_def by auto
  show ?thesis
  proof (cases "z \<in> set (butlast (tl run))")
    case True
    hence len: "length run > Suc (Suc 0)" by (cases run; cases "tl run"; cases "tl (tl run)") auto
    hence "word \<noteq> []" using props(1) by auto
    hence word_equi: "word = word ! 0 # tl word" by (cases word) auto
    have "run = x # tl run" using props by (cases run) auto
    hence prem: "pseudo_run_well_defined (x # tl run) \<A> x (word ! 0 # tl word)" using run(1) word_equi by simp
    have tl_run: "pseudo_run_well_defined (tl run) \<A> (tl run ! 0) (tl word)" "(x, word ! 0, tl run ! 0) \<in> transitions \<A>" using prun_well_defined_cons[OF assms(1) prem] by blast+
    have last_tl: "last (tl run) = y" using len run(2) by (cases run) auto
    obtain word1 word2 prun1 prun2 where part: "tl word = word1 @ word2" "set (butlast prun1) \<subseteq> X" "pseudo_run_well_defined prun1 \<A> (tl run ! 0) word1" "last prun1 = z" "pseudo_run_well_defined prun2 \<A> z word2" "last prun2 = y" "set (butlast (tl prun2)) \<subseteq> X \<union> {z}" using word_partition_prun[OF assms(1) tl_run(1) last_tl True run(3)] by blast
    have "prun1 \<noteq> []" using part(3) unfolding pseudo_run_well_defined_def by force
    hence "last (x # prun1) = z" using part(4) by simp
    moreover have "set (butlast (tl (x # prun1))) \<subseteq> X" using part(2) by simp
    ultimately have "word ! 0 # word1 \<in> LX \<A> X x z" using prun_well_defined_induction_cons[OF assms(1) part(3) tl_run(2)] unfolding LX_def by blast
    moreover have "word = (word ! 0 # word1) @ word2" using word_equi part(1) by simp
    moreover have "word2 \<in> LX \<A> (X \<union> {z}) z y" using part(5-7) unfolding LX_def by blast
    ultimately show ?thesis by blast
  next
    case False
    hence "set (butlast (tl run)) \<subseteq> X" using run(3) false by blast
    thus ?thesis using run unfolding LX_def by blast
  qed
qed

lemma LX_append:
  assumes "automaton_well_defined \<A>" "word1 \<in> LX \<A> X x z" "word2 \<in> LX \<A> X z y" "z \<in> X"
  shows "word1 @ word2 \<in> LX \<A> X x y"
proof -
  obtain prun1 prun2 where pruns: "pseudo_run_well_defined prun1 \<A> x word1" "last prun1 = z" "set (butlast (tl prun1)) \<subseteq> X" "pseudo_run_well_defined prun2 \<A> z word2" "last prun2 = y" "set (butlast (tl prun2)) \<subseteq> X" using assms(2,3) unfolding LX_def by blast
  have prun': "pseudo_run_well_defined prun2 \<A> (last prun1) word2" using pruns(2,4) by auto
  have nonempty: "prun1 \<noteq> []" "prun2 \<noteq> []" using pruns(1,4) unfolding pseudo_run_well_defined_def by force+
  have "tl (prun1 @ tl prun2) = tl prun1 @ tl prun2" using nonempty(1) by auto
  moreover have "set (tl prun1) \<subseteq> set (butlast (tl prun1)) \<union> {last prun1}"
  proof (cases "tl prun1 = []")
    case True thus ?thesis by simp
  next
    case False
    hence "tl prun1 = butlast (tl prun1) @ [last (tl prun1)]" by simp
    hence "set (tl prun1) = set (butlast (tl prun1) @ [last (tl prun1)])" by argo
    hence "set (tl prun1) = set (butlast (tl prun1)) \<union> {last (tl prun1)}" by simp
    moreover have "last (tl prun1) = last prun1" using False last_tl[of prun1] by blast
    ultimately show ?thesis by blast
  qed
  ultimately have "set (butlast (tl (prun1 @ tl prun2))) \<subseteq> set (butlast (tl prun1)) \<union> {last prun1} \<union> set (butlast (tl prun2))" using butlast_append[of "tl prun1" "tl prun2"] by (cases "tl prun2 = []") auto
  hence "set (butlast (tl (prun1 @ tl prun2))) \<subseteq> X" using pruns(2,3,6) assms(4) by blast
  moreover have "pseudo_run_well_defined (prun1 @ tl prun2) \<A> x (word1 @ word2)" "last (prun1 @ tl prun2) = y" using pseudo_run_well_defined_append_tl[OF pruns(1) prun', unfolded pruns(5)] by blast+
  ultimately show ?thesis unfolding LX_def by blast
qed

theorem LX_recursion_left:
  assumes "automaton_well_defined \<A>" "X \<subseteq> states \<A>" "word \<in> LX \<A> (X \<union> {z}) x y"
  shows "word \<in> concatenation_language (LX \<A> X x z) (concatenation_language (kleene_star_language (LX \<A> X z z)) (LX \<A> X z y)) \<union> LX \<A> X x y"
using assms(3) proof (induction word arbitrary: x y rule: length_induct)
  case (1 word)
  have partition: "word \<in> LX \<A> X x y \<or> (\<exists> word1 word2 . word = word1 @ word2 \<and> word1 \<noteq> [] \<and> word1 \<in> LX \<A> X x z \<and> word2 \<in> LX \<A> (X \<union> {z}) z y)" using LX_partition[OF assms(1,2) 1(2)] by blast
  show ?case
  proof (cases "word \<in> LX \<A> X x y")
    case True thus ?thesis by blast
  next
    case False
    then obtain word1 word2 where words: "word = word1 @ word2" "word1 \<noteq> []" "word1 \<in> LX \<A> X x z" "word2 \<in> LX \<A> (X \<union> {z}) z y" using partition by blast
    have "length word2 < length word" using words(1,2) by simp
    hence step: "word2 \<in> concatenation_language (LX \<A> X z z) (concatenation_language (kleene_star_language (LX \<A> X z z)) (LX \<A> X z y)) \<union> LX \<A> X z y" using 1(1) words(4) by blast
    show ?thesis
    proof (cases "word2 \<in> LX \<A> X z y")
      case True
      hence "word2 \<in> concatenation_language (kleene_star_language (LX \<A> X z z)) (LX \<A> X z y)" using empty_string_in_kleene_star_language[of "LX \<A> X z z"] unfolding concatenation_language_def by blast
      thus ?thesis using words(1,3) unfolding concatenation_language_def by blast
    next
      case False
      hence "word2 \<in> concatenation_language (LX \<A> X z z) (concatenation_language (kleene_star_language (LX \<A> X z z)) (LX \<A> X z y))" using step by blast
      then obtain word3 word4 word5 where more_words: "word2 = word3 @ word4 @ word5" "word3 \<in> LX \<A> X z z" "word4 \<in> kleene_star_language (LX \<A> X z z)" "word5 \<in> LX \<A> X z y" unfolding concatenation_language_def by blast
      obtain i where "word4 \<in> kleene_star_language_helper (LX \<A> X z z) i" using more_words(3) unfolding kleene_star_language_def by blast
      hence "word3 @ word4 \<in> kleene_star_language_helper (LX \<A> X z z) (Suc i)" using kleene_star_language_helper_commute[of "LX \<A> X z z" i] more_words(2) unfolding concatenation_language_def by blast
      hence "word3 @ word4 \<in> kleene_star_language (LX \<A> X z z)" unfolding kleene_star_language_def by blast
      moreover have "word2 = (word3 @ word4) @ word5" using more_words(1) by simp
      ultimately have "word2 \<in> concatenation_language (kleene_star_language (LX \<A> X z z)) (LX \<A> X z y)" using more_words(4) unfolding concatenation_language_def by blast
      thus ?thesis using words(1,3) unfolding concatenation_language_def by blast
    qed
  qed
qed

theorem LX_recursion_right:
  assumes "automaton_well_defined \<A>" "X \<subseteq> states \<A>" "z \<in> states \<A>" "word \<in> concatenation_language (LX \<A> X x z) (concatenation_language (kleene_star_language (LX \<A> X z z)) (LX \<A> X z y)) \<union> LX \<A> X x y"
  shows "word \<in> LX \<A> (X \<union> {z}) x y"
proof (cases "word \<in> LX \<A> X x y")
  case True thus ?thesis unfolding LX_def by blast
next
  case False
  hence "word \<in> concatenation_language (LX \<A> X x z) (concatenation_language (kleene_star_language (LX \<A> X z z)) (LX \<A> X z y))" using assms(4) by blast
  then obtain word1 word2 word3 where word: "word = word1 @ word2 @ word3" "word1 \<in> LX \<A> X x z" "word2 \<in> kleene_star_language (LX \<A> X z z)" "word3 \<in> LX \<A> X z y" unfolding concatenation_language_def by blast
  obtain i where i: "word2 \<in> kleene_star_language_helper (LX \<A> X z z) i" using word(3) unfolding kleene_star_language_def by blast
  obtain word_list where words: "word2 = concat word_list" "set word_list \<subseteq> LX \<A> X z z" using decomposition_of_kleene_star_word[OF i] by blast
  have "concat word_list \<in> LX \<A> (X \<union> {z}) z z"
  using words(2) proof (induction word_list rule: rev_induct)
    case Nil show ?case using LX_empty_word_iff[OF assms(3), of "(X \<union> {z})" z] by auto
  next
    case (snoc word word_list)
    have props: "word \<in> LX \<A> (X \<union> {z}) z z" "set word_list \<subseteq> LX \<A> X z z" using snoc.prems unfolding LX_def by auto
    show ?case using LX_append[OF assms(1) snoc.IH[OF props(2)] props(1)] by auto
  qed
  hence word2: "word2 \<in> LX \<A> (X \<union> {z}) z z" using words(1) by simp
  have more_words: "word1 \<in> LX \<A> (X \<union> {z}) x z" "word3 \<in> LX \<A> (X \<union> {z}) z y" using word(2,4) unfolding LX_def by fast+
  show ?thesis using LX_append[OF assms(1) LX_append[OF assms(1) more_words(1) word2] more_words(2)] word(1) by force
qed

theorem LX_recursion_correctness:
  assumes "automaton_well_defined \<A>" "X \<subseteq> states \<A>" "z \<in> states \<A>"
  shows "LX \<A> (X \<union> {z}) x y = concatenation_language (LX \<A> X x z) (concatenation_language (kleene_star_language (LX \<A> X z z)) (LX \<A> X z y)) \<union> LX \<A> X x y"
  using LX_recursion_left[OF assms(1,2), of _ z x y] LX_recursion_right[OF assms, of _ x y] by blast

theorem LX_RX_equivalence:
  assumes "automaton_well_defined \<A>" "X \<subseteq> states \<A>" "x \<in> states \<A>"
  shows "LX \<A> X x y = language_RE (RX X \<A> x y)"
using assms(2,3) proof (induction "card X" arbitrary: X x y)
  case 0
  have "X = {}" using 0(1) finite_subset[OF 0(2) assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]] by simp
  thus ?case using LX_empty_language[OF assms(1) 0(3), of y, folded RX_empty_set] by auto
next
  case (Suc n)
  define z where "z = (SOME z . z \<in> X)"
  have nonempty: "X \<noteq> {}" using Suc.hyps(2) by auto
  hence z: "z \<in> X" unfolding some_in_eq z_def .
  hence props: "n = card (X - {z})" "X - {z} \<subseteq> states \<A>" "z \<in> states \<A>" using Suc.hyps(2) finite_subset[OF Suc.prems(1) assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]] Suc.prems by auto
  have equi: "LX \<A> X x y = LX \<A> ((X - {z}) \<union> {z}) x y" using insert_absorb[OF z] by auto
  have "LX \<A> X x y = concatenation_language (language_RE (RX (X - {z}) \<A> x z)) (concatenation_language (kleene_star_language (language_RE (RX (X - {z}) \<A> z z))) (language_RE (RX (X - {z}) \<A> z y))) \<union> language_RE (RX (X - {z}) \<A> x y)" using LX_recursion_correctness[OF assms(1) props(2,3), of x y, folded equi] Suc.hyps(1)[OF props(1,2) Suc.prems(2)] Suc.hyps(1)[OF props(1,2) props(3)] by presburger
  hence "LX \<A> X x y = language_RE (Alternation (Concatenation (RX (X - {z}) \<A> x z) (Concatenation (Kleene_star (RX (X - {z}) \<A> z z)) (RX (X - {z}) \<A> z y))) (RX (X - {z}) \<A> x y))" by auto
  thus ?case using RX.psimps[OF RX_termination[OF finite_subset[OF Suc.prems(1) assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]]], of \<A> x y] nonempty unfolding z_def by metis
qed

proposition language_auto_union_LX:
  assumes "automaton_well_defined \<A>"
  shows "language_auto \<A> = (\<Union> f \<in> (accepting_states \<A>) . LX \<A> (states \<A>) (initial_state \<A>) f)"
proof
  {
    fix word assume "word \<in> language_auto \<A>"
    then obtain run where run: "pseudo_run_well_defined run \<A> (initial_state \<A>) word" "last run \<in> accepting_states \<A>" unfolding language_auto_def run_accepting_def run_well_defined_def by blast
    have "set (butlast (tl run)) \<subseteq> states \<A>" using well_defined_implies_prun_states[OF assms run(1)] in_set_butlastD[of _ "tl run"] by (cases run) auto
    hence "word \<in> LX \<A> (states \<A>) (initial_state \<A>) (last run)" using run(1) unfolding LX_def by blast
    hence "word \<in> (\<Union> f \<in> accepting_states \<A> . LX \<A> (states \<A>) (initial_state \<A>) f)" using run(2) by blast
  }
  thus "language_auto \<A> \<subseteq> (\<Union> f \<in> accepting_states \<A> . LX \<A> (states \<A>) (initial_state \<A>) f)" by blast
  {
    fix word assume "word \<in> (\<Union> f \<in> accepting_states \<A> . LX \<A> (states \<A>) (initial_state \<A>) f)"
    then obtain f where f: "f \<in> accepting_states \<A>" "word \<in> LX \<A> (states \<A>) (initial_state \<A>) f" by blast
    then obtain run where run: "run_accepting run \<A> word" unfolding LX_def run_well_defined_def run_accepting_def by blast
    hence "word \<in> language_auto \<A>" unfolding language_auto_def by blast
  }
  thus "(\<Union> f \<in> accepting_states \<A> . LX \<A> (states \<A>) (initial_state \<A>) f) \<subseteq> language_auto \<A>" by blast
qed

fun RX_accepting_states_list :: "('s, 'a) automaton \<Rightarrow> 's state list \<Rightarrow> 'a regular_expression" where
  "RX_accepting_states_list \<A> [] = Empty_set" |
  "RX_accepting_states_list \<A> (f # list) = Alternation (RX (states \<A>) \<A> (initial_state \<A>) f) (RX_accepting_states_list \<A> list)"

proposition RX_accepting_states_list_correctness:
  assumes "automaton_well_defined \<A>"
  shows "RE_well_defined (RX_accepting_states_list \<A> list) (alphabet \<A>) \<and> language_RE (RX_accepting_states_list \<A> list) = (\<Union> f \<in> set list . language_RE (RX (states \<A>) \<A> (initial_state \<A>) f))"
proof (induction list)
  case Nil show ?case using assms[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct1, folded empty_set_well_defined] by auto
next
  case (Cons f list)
  have "RE_well_defined (RX (states \<A>) \<A> (initial_state \<A>) f) (alphabet \<A>)" using RX_well_defined[OF assms, of "states \<A>" "initial_state \<A>" f] by blast
  thus ?case using Cons.IH alternation_well_defined[of "RX (states \<A>) \<A> (initial_state \<A>) f" "RX_accepting_states_list \<A> list" "alphabet \<A>"] by simp
qed

definition RX_accepting_states :: "('s, 'a) automaton \<Rightarrow> 'a regular_expression" where "RX_accepting_states \<A> = RX_accepting_states_list \<A> (enum_of_finite (accepting_states \<A>))"

proposition RX_accepting_states_correctness:
  assumes "automaton_well_defined \<A>"
  shows "RE_well_defined (RX_accepting_states \<A>) (alphabet \<A>) \<and> language_RE (RX_accepting_states \<A>) = (\<Union> f \<in> accepting_states \<A> . language_RE (RX (states \<A>) \<A> (initial_state \<A>) f))"
  using RX_accepting_states_list_correctness[OF assms, of "enum_of_finite (accepting_states \<A>)", unfolded enum_of_finite_correctness[OF finite_accepting_states_and_transitions[OF assms, THEN conjunct1]]] unfolding RX_accepting_states_def by blast

text \<open>Equivalence of expressive power\<close>
theorem existence_regular_expression_for_automaton:
  assumes "automaton_well_defined (\<A> :: ('s, 'a) automaton)"
  shows "\<exists> (r :: 'a regular_expression) . RE_well_defined r (alphabet \<A>) \<and> language_RE r = language_auto \<A>"
  using LX_RX_equivalence[OF assms, of "states \<A>" "initial_state \<A>", simplified, OF assms[unfolded automaton_well_defined_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]] language_auto_union_LX[OF assms] RX_accepting_states_correctness[OF assms] by auto

theorem expressive_power_automata_regular_expressions:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (r :: 'a regular_expression) . RE_well_defined r \<Sigma> \<and> language_RE r = L}"
  using existence_automaton_for_regular_expression[OF _ assms, of _ \<Sigma>] existence_regular_expression_for_automaton by blast

end