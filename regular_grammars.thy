theory regular_grammars

imports regular_expressions

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

type_synonym 's non_terminal = "'s"
type_synonym 's non_terminals = "'s non_terminal set"

text \<open>Regular grammars: Definition and well-definedness\<close>
datatype ('s, 'a) regular_production_rule = Terminal "'s non_terminal" "'a symbol" | Nonterminal "'s non_terminal" "'a symbol" "'s non_terminal"  | Unit "'s non_terminal" "'s non_terminal" | Epsilon "'s non_terminal"

type_synonym ('s, 'a) production_rule = "('s, 'a) regular_production_rule"
type_synonym ('s, 'a) production_rules = "('s, 'a) production_rule set"

datatype ('s, 'a) regular_grammar = Grammar
  (non_terminals : "'s non_terminals")
  (alphabet_grammar : "'a alphabet")
  (production_rules : "('s, 'a) production_rule set")
  (starting_non_terminal : "'s non_terminal")

fun production_rule_well_defined :: "('s, 'a) regular_production_rule \<Rightarrow> 's non_terminals \<Rightarrow> 'a alphabet \<Rightarrow> bool" where
  "production_rule_well_defined (Terminal A a) N \<Sigma> = (A \<in> N \<and> a \<in> \<Sigma>)" |
  "production_rule_well_defined (Nonterminal A a B) N \<Sigma> = (A \<in> N \<and> a \<in> \<Sigma> \<and> B \<in> N)" |
  "production_rule_well_defined (Unit A B) N \<Sigma> = (A \<in> N \<and> B \<in> N)" |
  "production_rule_well_defined (Epsilon A) N \<Sigma> = (A \<in> N)"

definition grammar_well_defined :: "('s, 'a) regular_grammar \<Rightarrow> bool" where
  "grammar_well_defined G =
    (finite (non_terminals G) \<and>
    finite (alphabet_grammar G) \<and>
    starting_non_terminal G \<in> non_terminals G \<and>
    (\<forall> P \<in> production_rules G . production_rule_well_defined P (non_terminals G) (alphabet_grammar G)))"

text \<open>Right-regular grammars: Derivations and languages\<close>
inductive right_regular_derives :: "('s, 'a) regular_grammar \<Rightarrow> 's non_terminal \<Rightarrow> 'a word \<Rightarrow> bool" where
  Epsilon: "Epsilon A \<in> production_rules G \<Longrightarrow> right_regular_derives G A []" |
  Terminal: "Terminal A a \<in> production_rules G \<Longrightarrow> right_regular_derives G A [a]" |
  Unit: "Unit A B \<in> production_rules G \<and> right_regular_derives G B word \<Longrightarrow> right_regular_derives G A word" |
  Nonterminal: "Nonterminal A a B \<in> production_rules G \<and> right_regular_derives G B word \<Longrightarrow> right_regular_derives G A (a # word)"

lemma right_regular_derives_non_terminal_well_defined:
  assumes "grammar_well_defined G" "right_regular_derives G A word"
  shows "A \<in> non_terminals G"
proof -
  have "grammar_well_defined G \<longrightarrow> A \<in> non_terminals G" using assms(2) unfolding grammar_well_defined_def by (induction rule: right_regular_derives.induct) auto
  thus ?thesis using assms(1) by simp
qed

lemma right_regular_derives_word_well_defined:
  assumes "grammar_well_defined G" "right_regular_derives G A word"
  shows "word_well_defined word (alphabet_grammar G)"
proof -
  have "grammar_well_defined G \<longrightarrow> word_well_defined word (alphabet_grammar G)" using assms(2) unfolding grammar_well_defined_def word_well_defined_def by (induction rule: right_regular_derives.induct) auto
  thus ?thesis using assms(1) by simp
qed

definition language_right_regular_grammar :: "('s, 'a) regular_grammar \<Rightarrow> 'a language" where "language_right_regular_grammar G = {word . right_regular_derives G (starting_non_terminal G) word}"

proposition language_right_regular_grammar_well_defined:
  assumes "grammar_well_defined G"
  shows "language_well_defined (language_right_regular_grammar G) (alphabet_grammar G)"
  using right_regular_derives_word_well_defined[OF assms] assms unfolding language_well_defined_def language_right_regular_grammar_def grammar_well_defined_def by blast

text \<open>Regular grammars represented by triples\<close>
type_synonym ('s, 'a) production_rule_triple = "('s non_terminal \<times> 'a symbol \<times> 's non_terminal)"
type_synonym ('s, 'a) production_rules_triple = "('s, 'a) production_rule_triple set"
type_synonym 's production_rule_sequence = "('s + unit) non_terminal list"

datatype ('s, 'a) regular_grammar_triple = Grammar_triple
  (non_terminals_triple : "('s + unit) non_terminals")
  (alphabet_grammar_triple : "('a + unit) alphabet")
  (production_rules_triple : "('s + unit, 'a + unit) production_rules_triple")
  (starting_non_terminal_triple : "('s + unit) non_terminal")

definition grammar_well_defined_triple :: "('s, 'a) regular_grammar_triple \<Rightarrow> bool" where
  "grammar_well_defined_triple G = 
    (finite (non_terminals_triple G) \<and>
    finite (alphabet_grammar_triple G) \<and>
    starting_non_terminal_triple G \<in> non_terminals_triple G \<and> starting_non_terminal_triple G \<noteq> Inr() \<and>
    (\<forall> (A, a, B) \<in> production_rules_triple G . A \<in> non_terminals_triple G \<and> A \<noteq> Inr() \<and> a \<in> alphabet_grammar_triple G \<and> B \<in> non_terminals_triple G))"

lemma triple_components_well_defined:
  assumes "grammar_well_defined_triple G" "(A, a, B) \<in> production_rules_triple G"
  shows "A \<in> non_terminals_triple G \<and> a \<in> alphabet_grammar_triple G \<and> B \<in> non_terminals_triple G"
  using assms unfolding grammar_well_defined_triple_def by fast

text \<open>Right-regular grammars represented by triples: Derivations and languages\<close>
definition right_pseudo_production_rule_sequence_well_defined :: "'s production_rule_sequence \<Rightarrow> ('s, 'a) regular_grammar_triple \<Rightarrow> ('s + unit) non_terminal \<Rightarrow> ('a + unit) word \<Rightarrow> bool" where
  "right_pseudo_production_rule_sequence_well_defined rseq G A word =
    (length rseq = Suc (length word) \<and>
    rseq ! 0 = A \<and> A \<in> non_terminals_triple G \<and>
    (\<forall> i < length word . (rseq ! i, word ! i, rseq ! Suc i) \<in> production_rules_triple G))"

theorem well_defined_implies_prseq_non_terminals:
  assumes "grammar_well_defined_triple G" "right_pseudo_production_rule_sequence_well_defined rseq G A word"
  shows "set rseq \<subseteq> non_terminals_triple G"
proof -
  have props: "length rseq = Suc (length word)" "rseq ! 0 \<in> non_terminals_triple G" "\<forall> i < length word . (rseq ! i, word ! i, rseq ! Suc i) \<in> production_rules_triple G" using assms(2) unfolding right_pseudo_production_rule_sequence_well_defined_def by auto
  have "i < length rseq \<longrightarrow> rseq ! i \<in> non_terminals_triple G" for i using props(1,2) triple_components_well_defined[OF assms(1) props(3)[rule_format], THEN conjunct2, THEN conjunct2] by (cases i) auto
  thus ?thesis unfolding subset_iff in_set_conv_nth by blast
qed

theorem well_defined_implies_triple_word_well_defined:
  assumes "grammar_well_defined_triple G" "right_pseudo_production_rule_sequence_well_defined rseq G A word"
  shows "word_well_defined word (alphabet_grammar_triple G)"
proof -
  have trans: "\<forall> i < length word . (rseq ! i, word ! i, rseq ! Suc i) \<in> production_rules_triple G" using assms(2) unfolding right_pseudo_production_rule_sequence_well_defined_def by blast
  show ?thesis using triple_components_well_defined[OF assms(1) trans[rule_format], THEN conjunct2, THEN conjunct1] unfolding word_well_defined_def subset_iff in_set_conv_nth by blast
qed

definition right_production_rule_sequence_well_defined :: "'s production_rule_sequence \<Rightarrow> ('s, 'a) regular_grammar_triple \<Rightarrow> ('a + unit) word \<Rightarrow> bool" where "right_production_rule_sequence_well_defined rseq G word = right_pseudo_production_rule_sequence_well_defined rseq G (starting_non_terminal_triple G) word"

lemma rseq_well_defined_induction_cons:
  assumes "grammar_well_defined_triple G" "right_pseudo_production_rule_sequence_well_defined rseq G B word" "(A, a, B) \<in> production_rules_triple G"
  shows "right_pseudo_production_rule_sequence_well_defined (A # rseq) G A (a # word)"
proof -
  have props: "length rseq = Suc (length word)" "rseq ! 0 = B" "\<forall> i < length word . (rseq ! i, word ! i, rseq ! Suc i) \<in> production_rules_triple G" using assms(2) unfolding right_pseudo_production_rule_sequence_well_defined_def by blast+
  have "i < length (a # word) \<longrightarrow> ((A # rseq) ! i, (a # word) ! i, (A # rseq) ! Suc i) \<in> production_rules_triple G" for i using props(3) assms(3)[folded props(2)] by (cases i) auto
  thus ?thesis using props(1) triple_components_well_defined[OF assms(1,3), THEN conjunct1] unfolding right_pseudo_production_rule_sequence_well_defined_def by auto
qed

lemma rseq_well_defined_cons:
  assumes "grammar_well_defined_triple G" "right_pseudo_production_rule_sequence_well_defined (A # rseq) G A (a # word)"
  shows "right_pseudo_production_rule_sequence_well_defined rseq G (rseq ! 0) word \<and> (A, a, rseq ! 0) \<in> production_rules_triple G"
proof -
  have props: "length rseq = Suc (length word)" "\<forall> i < length (a # word) . ((A # rseq) ! i, (a # word) ! i, (A # rseq) ! Suc i) \<in> production_rules_triple G" using assms(2) unfolding right_pseudo_production_rule_sequence_well_defined_def by auto
  have "\<forall> i < length word . (rseq ! i, word ! i, rseq ! Suc i) \<in> production_rules_triple G" using props(2) by force
  thus ?thesis using props(1) triple_components_well_defined[OF assms(1) props(2)[rule_format, of 0, simplified], THEN conjunct2, THEN conjunct2] props(2)[rule_format, of 0, simplified] unfolding right_pseudo_production_rule_sequence_well_defined_def by auto
qed

proposition rseq_well_defined_extension_cons:
  assumes "grammar_well_defined_triple G"
  shows "right_pseudo_production_rule_sequence_well_defined (A # rseq) G A (a # word) \<longleftrightarrow> right_pseudo_production_rule_sequence_well_defined rseq G (rseq ! 0) word \<and> (A, a, rseq ! 0) \<in> production_rules_triple G"
  using rseq_well_defined_cons[OF assms, of A rseq a word] rseq_well_defined_induction_cons[OF assms, of rseq "rseq ! 0" word A a] by blast

lemma rseq_well_defined_induction_snoc:
  assumes "right_pseudo_production_rule_sequence_well_defined rseq G A word" "(last rseq, a, S) \<in> production_rules_triple G"
  shows "right_pseudo_production_rule_sequence_well_defined (rseq @ [S]) G A (word @ [a])"
proof -
  have props: "length rseq = Suc (length word)" "rseq ! 0 = A" "A \<in> non_terminals_triple G" "\<forall> i < length word . (rseq ! i, word ! i, rseq ! Suc i) \<in> production_rules_triple G" using assms(1) unfolding right_pseudo_production_rule_sequence_well_defined_def by blast+
  have nonempty: "rseq \<noteq> []" using props(1) by auto
  have "\<forall> i < length (word @ [a]) . i < length word \<or> i = length word" by force
  hence "\<forall> i < length (word @ [a]) . ((rseq @ [S]) ! i, (word @ [a]) ! i, (rseq @ [S]) ! Suc i) \<in> production_rules_triple G" using props(1,4) assms(2) last_conv_nth[OF nonempty] unfolding nth_append by auto
  thus ?thesis using props(1-3) unfolding right_pseudo_production_rule_sequence_well_defined_def nth_append by simp
qed

lemma rseq_well_defined_last_rule:
  assumes "right_pseudo_production_rule_sequence_well_defined (rseq @ [S]) G A (word @ [a])"
  shows "(last rseq, a, S) \<in> production_rules_triple G"
proof -
  have props: "length rseq = Suc (length word)" "\<forall> i < length (word @ [a]) . ((rseq @ [S]) ! i, (word @ [a]) ! i, (rseq @ [S]) ! Suc i) \<in> production_rules_triple G" using assms unfolding right_pseudo_production_rule_sequence_well_defined_def by auto
  have nonempty: "rseq \<noteq> []" using props(1) by auto
  have equi: "(rseq @ [S]) ! length word = last rseq" "(word @ [a]) ! length word = a" "(rseq @ [S]) ! Suc (length word) = S" using props(1) last_conv_nth[OF nonempty] unfolding nth_append by auto
  show ?thesis using props(2)[rule_format, of "length word", simplified, unfolded equi] .
qed

lemma rseq_well_defined_snoc:
  assumes "right_pseudo_production_rule_sequence_well_defined (rseq @ [S]) G A (word @ [a])"
  shows "right_pseudo_production_rule_sequence_well_defined rseq G A word \<and> (last rseq, a, S) \<in> production_rules_triple G"
proof -
  have props: "length rseq = Suc (length word)" "(rseq @ [S]) ! 0 = A" "A \<in> non_terminals_triple G" "\<forall> i < length (word @ [a]) . ((rseq @ [S]) ! i, (word @ [a]) ! i, (rseq @ [S]) ! Suc i) \<in> production_rules_triple G" using assms unfolding right_pseudo_production_rule_sequence_well_defined_def by auto
  have "rseq ! 0 = A" using props(1,2) unfolding nth_append by simp
  moreover have "i < length word \<longrightarrow> (rseq ! i, word ! i, rseq ! Suc i) \<in> production_rules_triple G" for i using props(1) props(4)[rule_format, of i] unfolding nth_append by auto
  ultimately show ?thesis using props(1,3) rseq_well_defined_last_rule[OF assms] unfolding right_pseudo_production_rule_sequence_well_defined_def by blast
qed

proposition rseq_well_defined_extension_snoc: "right_pseudo_production_rule_sequence_well_defined (rseq @ [S]) G A (word @ [a]) \<longleftrightarrow> right_pseudo_production_rule_sequence_well_defined rseq G A word \<and> (last rseq, a, S) \<in> production_rules_triple G"
  using rseq_well_defined_snoc[of rseq S G A word a] rseq_well_defined_induction_snoc[of rseq G A word a S] by blast

definition right_production_rule_sequence_terminated :: "'s production_rule_sequence \<Rightarrow> ('s, 'a) regular_grammar_triple \<Rightarrow> ('a + unit) word \<Rightarrow> bool" where "right_production_rule_sequence_terminated rseq G word = (right_production_rule_sequence_well_defined rseq G word \<and> last rseq = Inr())"

definition language_right_regular_grammar_triple :: "('s, 'a) regular_grammar_triple \<Rightarrow> 'a language" where "language_right_regular_grammar_triple G = epsilon_free_language {word . \<exists> rseq . right_production_rule_sequence_terminated rseq G word}"

proposition language_right_regular_grammar_triple_well_defined:
  assumes "grammar_well_defined_triple G"
  shows "language_well_defined (language_right_regular_grammar_triple G) (epsilon_free_alphabet (alphabet_grammar_triple G))"
proof -
  have well_def: "language_well_defined {word . \<exists> rseq . right_production_rule_sequence_terminated rseq G word} (alphabet_grammar_triple G)" using assms well_defined_implies_triple_word_well_defined[OF assms, of _ "starting_non_terminal_triple G"] unfolding language_well_defined_def grammar_well_defined_triple_def right_production_rule_sequence_terminated_def right_production_rule_sequence_well_defined_def by blast
  show ?thesis using epsilon_free_language_well_defined[OF well_def] unfolding language_right_regular_grammar_triple_def by blast
qed

text \<open>Translation between production rules and triples\<close>
fun production_rule_to_triple :: "('s, 'a) regular_production_rule \<Rightarrow> ('s + unit, 'a + unit) production_rule_triple" where
  "production_rule_to_triple (Terminal A a) = (Inl A, Inl a, Inr())" |
  "production_rule_to_triple (Nonterminal A a B) = (Inl A, Inl a, Inl B)" |
  "production_rule_to_triple (Unit A B) = (Inl A, Inr(), Inl B)" |
  "production_rule_to_triple (Epsilon A) = (Inl A, Inr(), Inr())"

fun triple_to_production_rule :: "('s + unit, 'a + unit) production_rule_triple \<Rightarrow> ('s, 'a) regular_production_rule option" where
  "triple_to_production_rule (Inl A, Inl a, Inr()) = Some (Terminal A a)" |
  "triple_to_production_rule (Inl A, Inl a, Inl B) = Some (Nonterminal A a B)" |
  "triple_to_production_rule (Inl A, Inr(), Inl B) = Some (Unit A B)" |
  "triple_to_production_rule (Inl A, Inr(), Inr()) = Some (Epsilon A)" |
  "triple_to_production_rule _ = None"

lemma production_rule_to_triple_inverse:
  assumes "triple_to_production_rule P = Some R"
  shows "production_rule_to_triple R = P"
proof -
  obtain A a B where P: "P = (A, a, B)" by (cases P) auto
  show ?thesis using assms unfolding P by (cases A; cases a; cases B) auto
qed

text \<open>Translation between sets of production rules and triples\<close>
definition production_rules_to_triples :: "('s, 'a) production_rules \<Rightarrow> ('s + unit, 'a + unit) production_rules_triple" where "production_rules_to_triples P = image production_rule_to_triple P"

definition triples_to_production_rules :: "('s + unit, 'a + unit) production_rules_triple \<Rightarrow> ('s, 'a) production_rules" where "triples_to_production_rules P = {R . \<exists> p \<in> P . triple_to_production_rule p = Some R}"

text \<open>Translation between regular grammars and triple representations\<close>
definition regular_grammar_to_regular_grammar_triple :: "('s, 'a) regular_grammar \<Rightarrow> ('s, 'a) regular_grammar_triple" where
  "regular_grammar_to_regular_grammar_triple G = Grammar_triple
    (image Inl (non_terminals G) \<union> {Inr()})
    (image Inl (alphabet_grammar G) \<union> {Inr()})
    (production_rules_to_triples (production_rules G))
    (Inl (starting_non_terminal G))"

lemma regular_grammar_to_regular_grammar_triple_alphabet: "epsilon_free_alphabet (alphabet_grammar_triple (regular_grammar_to_regular_grammar_triple G)) = alphabet_grammar G"
  unfolding regular_grammar_to_regular_grammar_triple_def epsilon_free_alphabet_def by auto

proposition regular_grammar_to_regular_grammar_triple_well_defined:
  assumes "grammar_well_defined G"
  shows "grammar_well_defined_triple (regular_grammar_to_regular_grammar_triple G)"
proof -
  let ?G = "regular_grammar_to_regular_grammar_triple G"
  have "finite (non_terminals_triple ?G)" "finite (alphabet_grammar_triple ?G)" "starting_non_terminal_triple ?G \<in> non_terminals_triple ?G \<and> starting_non_terminal_triple ?G \<noteq> Inr()" using assms unfolding regular_grammar_to_regular_grammar_triple_def grammar_well_defined_def by auto
  moreover {
    fix A a B assume "(A, a, B) \<in> production_rules_triple ?G"
    then obtain P where P: "P \<in> production_rules G" "(A, a, B) = production_rule_to_triple P" unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by auto
    have "production_rule_well_defined P (non_terminals G) (alphabet_grammar G)" using P(1) assms unfolding grammar_well_defined_def by blast
    hence "A \<in> non_terminals_triple ?G \<and> A \<noteq> Inr() \<and> a \<in> alphabet_grammar_triple ?G \<and> B \<in> non_terminals_triple ?G" using P(2) unfolding regular_grammar_to_regular_grammar_triple_def by (cases P) auto
  }
  ultimately show ?thesis unfolding grammar_well_defined_triple_def by blast
qed

lemma right_pseudo_production_rule_sequence_terminated_single:
  assumes "grammar_well_defined_triple G" "(A, a, Inr()) \<in> production_rules_triple G"
  shows "right_pseudo_production_rule_sequence_well_defined [A, Inr()] G A [a] \<and> last [A, Inr()] = Inr()"
  using assms(2) triple_components_well_defined[OF assms(1) assms(2), THEN conjunct1] unfolding right_pseudo_production_rule_sequence_well_defined_def by simp

lemma right_regular_grammar_language_left:
  assumes "grammar_well_defined G"
  shows "language_right_regular_grammar G \<subseteq> language_right_regular_grammar_triple (regular_grammar_to_regular_grammar_triple G)"
proof
  fix word assume "word \<in> language_right_regular_grammar G"
  hence rrd: "right_regular_derives G (starting_non_terminal G) word" unfolding language_right_regular_grammar_def by simp
  hence "grammar_well_defined G \<longrightarrow> (\<exists> rseq word' . right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl (starting_non_terminal G)) word' \<and> last rseq = Inr() \<and> remove_epsilon word' = word)"
  proof (induction rule: right_regular_derives.induct)
    case (Epsilon A G)
    hence step: "(Inl A, Inr(), Inr()) \<in> production_rules_triple (regular_grammar_to_regular_grammar_triple G)" unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by force
    show ?case using right_pseudo_production_rule_sequence_terminated_single[OF regular_grammar_to_regular_grammar_triple_well_defined step] by force
  next
    case (Terminal A a G)
    hence step: "(Inl A, Inl a, Inr()) \<in> production_rules_triple (regular_grammar_to_regular_grammar_triple G)" unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by force
    show ?case using right_pseudo_production_rule_sequence_terminated_single[OF regular_grammar_to_regular_grammar_triple_well_defined step] by force
  next
    case (Unit A B G word)
    {
      assume well: "grammar_well_defined G"
      then obtain rseq word' where rseq: "right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl B) word'" "last rseq = Inr()" "remove_epsilon word' = word" using Unit by blast
      have trans: "(Inl A, Inr(), Inl B) \<in> production_rules_triple (regular_grammar_to_regular_grammar_triple G)" using Unit unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by force
      have "last (Inl A # rseq) = Inr()" using rseq(1,2) unfolding right_pseudo_production_rule_sequence_well_defined_def by force
      moreover have "remove_epsilon (Inr() # word') = word" using rseq(3) by auto
      ultimately have "\<exists> rseq word' . right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl A) word' \<and> last rseq = Inr() \<and> remove_epsilon word' = word" using rseq_well_defined_induction_cons[OF regular_grammar_to_regular_grammar_triple_well_defined[OF well] rseq(1) trans] by blast 
    }
    thus ?case by blast  
  next
    case (Nonterminal A a B G word)
    {
      assume well: "grammar_well_defined G"
      then obtain rseq word' where rseq: "right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl B) word'" "last rseq = Inr()" "remove_epsilon word' = word" using Nonterminal by blast
      have trans: "(Inl A, Inl a, Inl B) \<in> production_rules_triple (regular_grammar_to_regular_grammar_triple G)" using Nonterminal unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by force
      have "last (Inl A # rseq) = Inr()" using rseq(1,2) unfolding right_pseudo_production_rule_sequence_well_defined_def by force
      moreover have "remove_epsilon (Inl a # word') = a # word" using rseq(3) by auto
      ultimately have "\<exists>rseq word'. right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl A) word' \<and> last rseq = Inr () \<and> remove_epsilon word' = a # word" using rseq_well_defined_induction_cons[OF regular_grammar_to_regular_grammar_triple_well_defined[OF well] rseq(1) trans] by blast
    }
    thus ?case by blast
  qed
  hence "\<exists> rseq word' . right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl (starting_non_terminal G)) word' \<and> last rseq = Inr() \<and> remove_epsilon word' = word" using assms by blast
  then obtain rseq word' where rseq: "right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl (starting_non_terminal G)) word'" "last rseq = Inr()" "remove_epsilon word' = word" by blast
  have "right_production_rule_sequence_terminated rseq (regular_grammar_to_regular_grammar_triple G) word'" using rseq(1,2) unfolding right_production_rule_sequence_terminated_def right_production_rule_sequence_well_defined_def regular_grammar_to_regular_grammar_triple_def by auto
  thus "word \<in> language_right_regular_grammar_triple (regular_grammar_to_regular_grammar_triple G)" using rseq(3) unfolding language_right_regular_grammar_triple_def epsilon_free_language_def by blast
qed

lemma right_regular_grammar_language_right:
  assumes "grammar_well_defined G"
  shows "language_right_regular_grammar_triple (regular_grammar_to_regular_grammar_triple G) \<subseteq> language_right_regular_grammar G"
proof
  fix word assume "word \<in> language_right_regular_grammar_triple (regular_grammar_to_regular_grammar_triple G)"
  then obtain rseq word' where rseq: "right_production_rule_sequence_terminated rseq (regular_grammar_to_regular_grammar_triple G) word'" "remove_epsilon word' = word" unfolding language_right_regular_grammar_triple_def epsilon_free_language_def by blast
  have props: "right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl (starting_non_terminal G)) word' \<and> last rseq = Inr()" using rseq(1) unfolding right_production_rule_sequence_terminated_def right_production_rule_sequence_well_defined_def regular_grammar_to_regular_grammar_triple_def by auto
  {
    fix A assume "right_pseudo_production_rule_sequence_well_defined rseq (regular_grammar_to_regular_grammar_triple G) (Inl A) word'" "last rseq = Inr()"
    hence "right_regular_derives G A (remove_epsilon word')"
    proof (induction word' arbitrary: A rseq)
      case Nil
      hence "rseq = [Inl A]" unfolding right_pseudo_production_rule_sequence_well_defined_def by (cases rseq) auto
      thus ?case using Nil.prems(2) by simp
    next
      case (Cons a word')
      have len: "length rseq = Suc (length (a # word'))" "rseq ! 0 = Inl A" using Cons.prems(1) unfolding right_pseudo_production_rule_sequence_well_defined_def by blast+
      then obtain rseq' where rseq': "rseq = Inl A # rseq'" by (cases rseq) auto
      hence "rseq' \<noteq> []" using len(1) by auto
      hence last: "last rseq' = Inr()" using Cons.prems(2)[unfolded rseq'] by simp
      have props: "right_pseudo_production_rule_sequence_well_defined rseq' (regular_grammar_to_regular_grammar_triple G) (rseq' ! 0) word'" "(Inl A, a, rseq' ! 0) \<in> production_rules_triple (regular_grammar_to_regular_grammar_triple G)" using rseq_well_defined_cons[OF regular_grammar_to_regular_grammar_triple_well_defined[OF assms(1)] Cons.prems(1)[unfolded rseq']] by blast+
      show ?case
      proof (cases "rseq' ! 0")
        case (Inl B)
        hence rseq'_0: "rseq' ! 0 = Inl B" .
        show ?thesis
        proof (cases a)
          case (Inl b)
          obtain P where "P \<in> production_rules G" "production_rule_to_triple P = (Inl A, Inl b, Inl B)" using props(2)[unfolded Inl rseq'_0] unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by force
          hence "Nonterminal A b B \<in> production_rules G" by (cases P) auto
          hence N: "Nonterminal A b B \<in> production_rules G \<and> right_regular_derives G B (remove_epsilon word')" using Cons.IH[OF props(1)[unfolded rseq'_0] last] by blast
          show ?thesis using right_regular_derives.Nonterminal[OF N] Inl by auto
        next
          case Inr
          obtain P where "P \<in> production_rules G" "production_rule_to_triple P = (Inl A, Inr(), Inl B)" using props(2)[unfolded Inr rseq'_0] unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by force
          hence "Unit A B \<in> production_rules G" by (cases P) auto
          hence U: "Unit A B \<in> production_rules G \<and> right_regular_derives G B (remove_epsilon word')" using Cons.IH[OF props(1)[unfolded rseq'_0] last] by blast
          thus ?thesis using right_regular_derives.Unit[OF U] Inr by auto
        qed
      next
        case Inr
        hence rseq'_0: "rseq' ! 0 = Inr()" by simp
        have empty: "word' = []"
        proof (rule ccontr)
          assume "word' \<noteq> []"
          then obtain b word'' where word: "word' = b # word''" by (cases word') auto
          have "(Inr(), b, rseq' ! Suc 0) \<in> production_rules_triple (regular_grammar_to_regular_grammar_triple G)" using props(1)[unfolded rseq'_0] unfolding word right_pseudo_production_rule_sequence_well_defined_def by force
          then obtain P where "(Inr(), b, rseq' ! Suc 0) = production_rule_to_triple P" unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by auto
          thus False by (cases P) auto
        qed
        show ?thesis
        proof (cases a)
          case (Inl b)
          obtain P where "P \<in> production_rules G" "production_rule_to_triple P = (Inl A, Inl b, Inr())" using props(2)[unfolded Inl rseq'_0] unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by force
          hence T: "Terminal A b \<in> production_rules G" by (cases P) auto
          show ?thesis using Inl empty right_regular_derives.Terminal[OF T] by auto
        next
          case Inr
          obtain P where "P \<in> production_rules G" "production_rule_to_triple P = (Inl A, Inr(), Inr())" using props(2)[unfolded Inr rseq'_0] unfolding regular_grammar_to_regular_grammar_triple_def production_rules_to_triples_def by force
          hence E: "Epsilon A \<in> production_rules G" by (cases P) auto
          show ?thesis using Inr empty right_regular_derives.Epsilon[OF E] by auto
        qed
      qed
    qed
  }
  hence "right_regular_derives G (starting_non_terminal G) (remove_epsilon word')" using props by blast
  thus "word \<in> language_right_regular_grammar G" using rseq(2) unfolding language_right_regular_grammar_def by simp
qed

text \<open>Language equivalence of right-regular grammars and their triple representations\<close>
theorem regular_grammar_to_regular_grammar_triple_right_language_correctness: 
  assumes "grammar_well_defined G"
  shows "language_right_regular_grammar_triple (regular_grammar_to_regular_grammar_triple G) = language_right_regular_grammar G"
  using right_regular_grammar_language_left[OF assms] right_regular_grammar_language_right[OF assms] by blast

text \<open>Correctness of the right-regular-grammar-to-triple construction\<close>
theorem regular_grammar_to_regular_grammar_triple_right_correctness:
  assumes "grammar_well_defined G"
  shows "grammar_well_defined_triple (regular_grammar_to_regular_grammar_triple G) \<and> epsilon_free_alphabet (alphabet_grammar_triple (regular_grammar_to_regular_grammar_triple G)) = alphabet_grammar G \<and> language_right_regular_grammar_triple (regular_grammar_to_regular_grammar_triple G) = language_right_regular_grammar G"
  using regular_grammar_to_regular_grammar_triple_well_defined[OF assms] regular_grammar_to_regular_grammar_triple_alphabet[of G] regular_grammar_to_regular_grammar_triple_right_language_correctness[OF assms] by blast

definition regular_grammar_triple_to_regular_grammar :: "('s, 'a) regular_grammar_triple \<Rightarrow> ('s, 'a) regular_grammar" where
  "regular_grammar_triple_to_regular_grammar G = Grammar
    {A . Inl A \<in> non_terminals_triple G}
    {a . Inl a \<in> alphabet_grammar_triple G}
    (triples_to_production_rules (production_rules_triple G))
    (THE A . starting_non_terminal_triple G = Inl A)"

lemma regular_grammar_triple_to_regular_grammar_alphabet: "alphabet_grammar (regular_grammar_triple_to_regular_grammar G) = epsilon_free_alphabet (alphabet_grammar_triple G)"
  unfolding regular_grammar_triple_to_regular_grammar_def epsilon_free_alphabet_def by auto

proposition regular_grammar_triple_to_regular_grammar_well_defined:
  assumes "grammar_well_defined_triple G"
  shows "grammar_well_defined (regular_grammar_triple_to_regular_grammar G)"
proof -
  let ?G = "regular_grammar_triple_to_regular_grammar G"
  have "finite (non_terminals ?G)" "finite (alphabet_grammar ?G)" using assms finite_vimageI[OF _ inj_Inl, of "alphabet_grammar_triple G"] finite_vimageI[OF _ inj_Inl, of "non_terminals_triple G"] unfolding grammar_well_defined_triple_def regular_grammar_triple_to_regular_grammar_def vimage_def by force+
  moreover have "starting_non_terminal ?G \<in> non_terminals ?G" using assms unfolding grammar_well_defined_triple_def regular_grammar_triple_to_regular_grammar_def by (cases "starting_non_terminal_triple G") auto
  moreover {
    fix P assume "P \<in> production_rules ?G"
    then obtain p where p: "p \<in> production_rules_triple G" "triple_to_production_rule p = Some P" unfolding regular_grammar_triple_to_regular_grammar_def triples_to_production_rules_def by auto
    obtain A a B where p_def: "p = (A, a, B)" by (cases p) auto
    have "A \<in> non_terminals_triple G" "A \<noteq> Inr()" "a \<in> alphabet_grammar_triple G" "B \<in> non_terminals_triple G" using p(1)[unfolded p_def] assms unfolding grammar_well_defined_triple_def by fast+
    hence "production_rule_well_defined P (non_terminals ?G) (alphabet_grammar ?G)" using p(2)[unfolded p_def] unfolding regular_grammar_triple_to_regular_grammar_def by (cases A; cases a; cases B) auto
  }
  ultimately show ?thesis unfolding grammar_well_defined_def by blast
qed

lemma regular_grammar_triple_normalization_rules:
  assumes "grammar_well_defined_triple G"
  shows "production_rules_triple (regular_grammar_to_regular_grammar_triple (regular_grammar_triple_to_regular_grammar G)) = production_rules_triple G"
proof -
  {
    fix P assume P: "P \<in> production_rules_triple G"
    obtain A a B where P_def: "P = (A, a, B)" by (cases P) auto
    have "A \<noteq> Inr()" using assms P[unfolded P_def] unfolding grammar_well_defined_triple_def by fast
    hence "triple_to_production_rule P \<noteq> None" using P_def by (cases A; cases a; cases B) auto
    then obtain R where R: "triple_to_production_rule P = Some R" by (cases "triple_to_production_rule P") auto
    hence "P \<in> production_rules_to_triples (triples_to_production_rules (production_rules_triple G))" using P production_rule_to_triple_inverse[OF R] unfolding production_rules_to_triples_def triples_to_production_rules_def by blast
  }
  hence "production_rules_to_triples (triples_to_production_rules (production_rules_triple G)) = production_rules_triple G" using production_rule_to_triple_inverse unfolding production_rules_to_triples_def triples_to_production_rules_def by blast
  thus ?thesis unfolding regular_grammar_to_regular_grammar_triple_def regular_grammar_triple_to_regular_grammar_def by simp
qed

lemma regular_grammar_triple_language_normalization:
  assumes "grammar_well_defined_triple G"
  shows "language_right_regular_grammar_triple (regular_grammar_to_regular_grammar_triple (regular_grammar_triple_to_regular_grammar G)) = language_right_regular_grammar_triple G"
proof -
  obtain A where A: "starting_non_terminal_triple G = Inl A" using assms unfolding grammar_well_defined_triple_def by (cases "starting_non_terminal_triple G") auto
  hence "starting_non_terminal_triple (regular_grammar_to_regular_grammar_triple (regular_grammar_triple_to_regular_grammar G)) = starting_non_terminal_triple G" unfolding regular_grammar_to_regular_grammar_triple_def regular_grammar_triple_to_regular_grammar_def by simp
  moreover have init: "starting_non_terminal_triple G \<in> non_terminals_triple G" using assms unfolding grammar_well_defined_triple_def by simp
  moreover have "starting_non_terminal_triple (regular_grammar_to_regular_grammar_triple (regular_grammar_triple_to_regular_grammar G)) \<in> non_terminals_triple (regular_grammar_to_regular_grammar_triple (regular_grammar_triple_to_regular_grammar G))" using A init unfolding regular_grammar_to_regular_grammar_triple_def regular_grammar_triple_to_regular_grammar_def by auto
  ultimately have "\<forall> rseq word . right_production_rule_sequence_terminated rseq (regular_grammar_to_regular_grammar_triple (regular_grammar_triple_to_regular_grammar G)) word = right_production_rule_sequence_terminated rseq G word" using regular_grammar_triple_normalization_rules[OF assms] unfolding right_production_rule_sequence_well_defined_def right_pseudo_production_rule_sequence_well_defined_def right_production_rule_sequence_terminated_def by auto
  thus ?thesis unfolding language_right_regular_grammar_triple_def by auto
qed

text \<open>Language equivalence of triple representations and right-regular grammars\<close>
theorem regular_grammar_triple_to_regular_grammar_right_language_correctness:
  assumes "grammar_well_defined_triple G"
  shows "language_right_regular_grammar (regular_grammar_triple_to_regular_grammar G) = language_right_regular_grammar_triple G"
  using regular_grammar_to_regular_grammar_triple_right_language_correctness[OF regular_grammar_triple_to_regular_grammar_well_defined[OF assms]] regular_grammar_triple_language_normalization[OF assms] by auto

text \<open>Correctness of the triple-to-right-regular-grammar construction\<close>
theorem regular_grammar_triple_to_regular_grammar_right_correctness:
  assumes "grammar_well_defined_triple G"
  shows "grammar_well_defined (regular_grammar_triple_to_regular_grammar G) \<and> alphabet_grammar (regular_grammar_triple_to_regular_grammar G) = epsilon_free_alphabet (alphabet_grammar_triple G) \<and> language_right_regular_grammar (regular_grammar_triple_to_regular_grammar G) = language_right_regular_grammar_triple G"
  using regular_grammar_triple_to_regular_grammar_well_defined[OF assms] regular_grammar_triple_to_regular_grammar_alphabet[of G] regular_grammar_triple_to_regular_grammar_right_language_correctness[OF assms] by blast

text \<open>Equivalence of expressive power of right-regular grammars and triple representations\<close>
theorem expressive_power_right_regular_grammars_triple: "{L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L} = {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}"
proof
  show "{L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L} \<subseteq> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}" using regular_grammar_to_regular_grammar_triple_right_correctness by blast
  show "{L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L} \<subseteq> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}" using regular_grammar_triple_to_regular_grammar_right_correctness by blast
qed




definition right_regular_grammar_triple_to_epsilon_automaton :: "('s, 'a) regular_grammar_triple \<Rightarrow> ('s + unit, 'a + unit) automaton" where
  "right_regular_grammar_triple_to_epsilon_automaton G = Automaton
    (non_terminals_triple G \<union> {Inr()})
    (alphabet_grammar_triple G)
    (production_rules_triple G)
    (starting_non_terminal_triple G)
    {Inr()}"

lemma right_regular_grammar_triple_to_epsilon_automaton_alphabet: "alphabet (right_regular_grammar_triple_to_epsilon_automaton G) = alphabet_grammar_triple G "
  unfolding right_regular_grammar_triple_to_epsilon_automaton_def by auto

proposition right_regular_grammar_triple_to_epsilon_automaton_well_defined:
  assumes "grammar_well_defined_triple G"
  shows "automaton_well_defined (right_regular_grammar_triple_to_epsilon_automaton G)"
  using assms unfolding grammar_well_defined_triple_def automaton_well_defined_def right_regular_grammar_triple_to_epsilon_automaton_def by force

text \<open>Language equivalence of the right-regular-grammar-triple-to-epsilon-automaton construction\<close>
theorem right_regular_grammar_triple_to_epsilon_automaton_language_correctness:
  assumes "grammar_well_defined_triple G"
  shows "epsilon_free_language (language_auto (right_regular_grammar_triple_to_epsilon_automaton G)) = language_right_regular_grammar_triple G"
proof
  let ?\<A> = "right_regular_grammar_triple_to_epsilon_automaton G"
  {
    fix word assume "word \<in> epsilon_free_language (language_auto ?\<A>)"
    then obtain word' run where run: "remove_epsilon word' = word" "run_well_defined run ?\<A> word'" "last run \<in> accepting_states ?\<A>" unfolding epsilon_free_language_def language_auto_def run_accepting_def by blast
    have "right_production_rule_sequence_terminated run G word'" using run(2,3) assms unfolding right_production_rule_sequence_terminated_def right_production_rule_sequence_well_defined_def right_pseudo_production_rule_sequence_well_defined_def run_well_defined_def pseudo_run_well_defined_def right_regular_grammar_triple_to_epsilon_automaton_def grammar_well_defined_triple_def by auto   
    hence "word \<in> language_right_regular_grammar_triple G" using run(1) unfolding language_right_regular_grammar_triple_def epsilon_free_language_def by blast
  }
  thus "epsilon_free_language (language_auto ?\<A>) \<subseteq> language_right_regular_grammar_triple G" by blast
  {
    fix word assume "word \<in> language_right_regular_grammar_triple G"
    then obtain word' rseq where rseq: "remove_epsilon word' = word" "right_pseudo_production_rule_sequence_well_defined rseq G (starting_non_terminal_triple G) word'" "last rseq = Inr()" unfolding language_right_regular_grammar_triple_def epsilon_free_language_def right_production_rule_sequence_terminated_def right_production_rule_sequence_well_defined_def by blast
    have "run_accepting rseq ?\<A> word'" using rseq(2,3) assms unfolding right_regular_grammar_triple_to_epsilon_automaton_def run_accepting_def run_well_defined_def pseudo_run_well_defined_def right_pseudo_production_rule_sequence_well_defined_def grammar_well_defined_triple_def by force
    hence "word \<in> epsilon_free_language (language_auto ?\<A>)" using rseq(1) unfolding language_auto_def epsilon_free_language_def by blast
  }
  thus "language_right_regular_grammar_triple G \<subseteq> epsilon_free_language (language_auto ?\<A>)" by blast
qed

text \<open>Correctness of the right-regular-grammar-triple-to-epsilon-automaton construction\<close>
theorem right_regular_grammar_triple_to_epsilon_automaton_correctness:
  assumes "grammar_well_defined_triple G"
  shows "automaton_well_defined (right_regular_grammar_triple_to_epsilon_automaton G) \<and> alphabet (right_regular_grammar_triple_to_epsilon_automaton G) = alphabet_grammar_triple G \<and> epsilon_free_language (language_auto (right_regular_grammar_triple_to_epsilon_automaton G)) = language_right_regular_grammar_triple G"
  using right_regular_grammar_triple_to_epsilon_automaton_well_defined[OF assms] right_regular_grammar_triple_to_epsilon_automaton_alphabet[of G] right_regular_grammar_triple_to_epsilon_automaton_language_correctness[OF assms] by blast

text \<open>Existence of an equivalent automaton with the same state type for a right-regular grammar triple\<close>
theorem existence_right_regular_grammar_triple_automaton_same_type:
  assumes "grammar_well_defined_triple (G :: ('t, 'a) regular_grammar_triple)" "infinite (UNIV :: 's states)"
  shows "\<exists> \<A> :: ('s, 'a) automaton . automaton_well_defined \<A> \<and> alphabet \<A> = epsilon_free_alphabet (alphabet_grammar_triple G) \<and> language_auto \<A> = language_right_regular_grammar_triple G"
proof -
  obtain \<A> :: "('t + unit, 'a) automaton" where eps: "automaton_well_defined \<A>" "alphabet \<A> = epsilon_free_alphabet (alphabet_grammar_triple G)" "language_auto \<A> = language_right_regular_grammar_triple G" using right_regular_grammar_triple_to_epsilon_automaton_correctness[OF assms(1)] epsilon_automaton_to_automaton_correctness[of "right_regular_grammar_triple_to_epsilon_automaton G"] by auto
  thus ?thesis using existence_soft_iso_automaton_language[OF eps(1) assms(2)] by auto
qed

definition automaton_to_right_regular_grammar_triple :: "('s, 'a) automaton \<Rightarrow> ('s, 'a) regular_grammar_triple" where
  "automaton_to_right_regular_grammar_triple \<A> = Grammar_triple
    (image Inl (states \<A>) \<union> {Inr()})
    (image Inl (alphabet \<A>) \<union> {Inr()})
    (image (\<lambda>(s1, a, s2) . (Inl s1, Inl a, Inl s2)) (transitions \<A>) \<union> {(Inl s, Inr(), Inr()) | s . s \<in> accepting_states \<A>})
    (Inl (initial_state \<A>))"

lemma automaton_to_right_regular_grammar_triple_alphabet: "epsilon_free_alphabet (alphabet_grammar_triple (automaton_to_right_regular_grammar_triple \<A>)) = alphabet \<A>"
  unfolding automaton_to_right_regular_grammar_triple_def epsilon_free_alphabet_def by auto

proposition automaton_to_right_regular_grammar_triple_well_defined:
  assumes "automaton_well_defined \<A>"
  shows "grammar_well_defined_triple (automaton_to_right_regular_grammar_triple \<A>)"
proof -
  let ?G = "automaton_to_right_regular_grammar_triple \<A>"
  have "finite (non_terminals_triple ?G)" "finite (alphabet_grammar_triple ?G)" "starting_non_terminal_triple ?G \<in> non_terminals_triple ?G" "starting_non_terminal_triple ?G \<noteq> Inr()" using assms unfolding automaton_to_right_regular_grammar_triple_def automaton_well_defined_def by auto
  moreover {
    fix A a B assume "(A, a, B) \<in> production_rules_triple ?G"
    hence cases: "(\<exists> s1 b s2 . (s1, b, s2) \<in> transitions \<A> \<and> A = Inl s1 \<and> a = Inl b \<and> B = Inl s2) \<or> (\<exists> s \<in> accepting_states \<A> . A = Inl s \<and> a = Inr() \<and> B = Inr())" unfolding automaton_to_right_regular_grammar_triple_def by auto
    have "A \<in> non_terminals_triple ?G \<and> A \<noteq> Inr() \<and> a \<in> alphabet_grammar_triple ?G \<and> B \<in> non_terminals_triple ?G"
    proof (cases "\<exists> s \<in> accepting_states \<A> . A = Inl s \<and> a = Inr() \<and> B = Inr()")
      case True thus ?thesis using assms unfolding automaton_well_defined_def automaton_to_right_regular_grammar_triple_def by auto
    next
      case False
      then obtain s1 b s2 where trans: "(s1, b, s2) \<in> transitions \<A>" "A = Inl s1" "a = Inl b" "B = Inl s2" using cases by fast
      thus ?thesis using transition_components_well_defined[OF assms trans(1)] unfolding automaton_to_right_regular_grammar_triple_def by auto
    qed
  }
  ultimately show ?thesis unfolding grammar_well_defined_triple_def by blast
qed

lemma automaton_to_right_regular_grammar_triple_rseq_to_run:
  assumes "automaton_well_defined \<A>" "right_production_rule_sequence_well_defined rseq (automaton_to_right_regular_grammar_triple \<A>) word"
  shows "run_well_defined (remove_epsilon rseq) \<A> (remove_epsilon word)"
using assms(2) proof (induction word arbitrary: rseq rule: rev_induct)
  case Nil
  hence rseq: "rseq = [starting_non_terminal_triple (automaton_to_right_regular_grammar_triple \<A>)]" unfolding right_production_rule_sequence_well_defined_def right_pseudo_production_rule_sequence_well_defined_def by (cases rseq) auto
  hence "rseq ! 0 \<noteq> Inr()" "rseq ! 0 \<in> non_terminals_triple (automaton_to_right_regular_grammar_triple \<A>)" using automaton_to_right_regular_grammar_triple_well_defined[OF assms(1)] unfolding grammar_well_defined_triple_def by auto
  thus ?case using rseq unfolding run_well_defined_def pseudo_run_well_defined_def automaton_to_right_regular_grammar_triple_def by force
next
  case (snoc a word)
  have nonempty: "rseq \<noteq> []" using snoc.prems unfolding right_production_rule_sequence_well_defined_def right_pseudo_production_rule_sequence_well_defined_def by fastforce
  hence prem: "right_pseudo_production_rule_sequence_well_defined (butlast rseq @ [last rseq]) (automaton_to_right_regular_grammar_triple \<A>) (starting_non_terminal_triple (automaton_to_right_regular_grammar_triple \<A>)) (word @ [a])" using snoc.prems unfolding right_production_rule_sequence_well_defined_def by simp
  have props: "right_production_rule_sequence_well_defined (butlast rseq) (automaton_to_right_regular_grammar_triple \<A>) word" "(last (butlast rseq), a, last rseq) \<in> production_rules_triple (automaton_to_right_regular_grammar_triple \<A>)" using rseq_well_defined_snoc[OF prem] unfolding right_production_rule_sequence_well_defined_def by blast+
  hence nonempty': "butlast rseq \<noteq> []" unfolding right_production_rule_sequence_well_defined_def right_pseudo_production_rule_sequence_well_defined_def by force
  show ?case
  proof (cases a)
    case (Inl b)
    then obtain s1 s2 where states: "last (butlast rseq) = Inl s1" "last rseq = Inl s2" "(s1, b, s2) \<in> transitions \<A>" using props(2) unfolding automaton_to_right_regular_grammar_triple_def by fastforce
    have last: "last (remove_epsilon (butlast rseq)) = s1" using last_remove_epsilon[OF states(1) nonempty'] by blast
    have "run_well_defined (remove_epsilon (butlast rseq) @ [s2]) \<A> (remove_epsilon word @ [b])" using prun_well_defined_induction_snoc[OF snoc.IH[OF props(1), unfolded run_well_defined_def] states(3)[folded last]] unfolding run_well_defined_def by blast
    moreover have "remove_epsilon rseq = remove_epsilon (butlast rseq) @ [s2]" using remove_epsilon_append[of "butlast rseq" "[last rseq]"] states(2) unfolding append_butlast_last_id[OF nonempty] by simp
    moreover have "remove_epsilon (word @ [a]) = remove_epsilon word @ [b]" using Inl remove_epsilon_append[of word "[a]"] by auto
    ultimately show ?thesis by argo
  next
    case Inr
    hence epsilon: "a = Inr()" by simp
    hence "last rseq = Inr()" using props(2) unfolding automaton_to_right_regular_grammar_triple_def by auto
    hence "remove_epsilon rseq = remove_epsilon (butlast rseq)" using remove_epsilon_append[of "butlast rseq" "[last rseq]"] unfolding append_butlast_last_id[OF nonempty] by simp
    moreover have "remove_epsilon (word @ [a]) = remove_epsilon word" using epsilon remove_epsilon_append[of word "[a]"] by auto
    ultimately show ?thesis using snoc.IH[OF props(1)] by auto
  qed
qed

text \<open>Language equivalence of the automaton-to-right-regular-grammar-triple construction\<close>
theorem automaton_to_right_regular_grammar_triple_language_correctness:
  assumes "automaton_well_defined \<A>"
  shows "language_right_regular_grammar_triple (automaton_to_right_regular_grammar_triple \<A>) = language_auto \<A>"
proof
  {
    fix word assume "word \<in> language_right_regular_grammar_triple (automaton_to_right_regular_grammar_triple \<A>)"
    then obtain rseq word' where rseq: "right_production_rule_sequence_well_defined rseq (automaton_to_right_regular_grammar_triple \<A>) word'" "last rseq = Inr()" "remove_epsilon word' = word" unfolding language_right_regular_grammar_triple_def epsilon_free_language_def right_production_rule_sequence_terminated_def by blast
    have props: "length rseq = Suc (length word')" "rseq ! 0 = Inl (initial_state \<A>)" using rseq(1) unfolding right_production_rule_sequence_well_defined_def right_pseudo_production_rule_sequence_well_defined_def automaton_to_right_regular_grammar_triple_def by auto
    have nonempty: "rseq \<noteq> []" using props(1) by auto
    have nonempty_word: "word' \<noteq> []" using props rseq(2) by (cases rseq) auto
    have prem: "right_pseudo_production_rule_sequence_well_defined (butlast rseq @ [last rseq]) (automaton_to_right_regular_grammar_triple \<A>) (starting_non_terminal_triple (automaton_to_right_regular_grammar_triple \<A>)) (butlast word' @ [last word'])" using rseq(1) unfolding right_production_rule_sequence_well_defined_def append_butlast_last_id[OF nonempty] append_butlast_last_id[OF nonempty_word] .
    have butlast: "right_pseudo_production_rule_sequence_well_defined (butlast rseq) (automaton_to_right_regular_grammar_triple \<A>) (starting_non_terminal_triple (automaton_to_right_regular_grammar_triple \<A>)) (butlast word')" "(last (butlast rseq), last word', last rseq) \<in> production_rules_triple (automaton_to_right_regular_grammar_triple \<A>)" using rseq_well_defined_snoc[OF prem] by blast+
    have nonempty': "butlast rseq \<noteq> []" using butlast(1) unfolding right_pseudo_production_rule_sequence_well_defined_def by force
    obtain s where state: "last (butlast rseq) = Inl s" "s \<in> accepting_states \<A>" "last word' = Inr()" using butlast(2)[unfolded rseq(2)] unfolding automaton_to_right_regular_grammar_triple_def by auto
    have rer: "remove_epsilon rseq = remove_epsilon (butlast rseq)" using remove_epsilon_append[of "butlast rseq" "[last rseq]"] rseq(2) unfolding append_butlast_last_id[OF nonempty] by simp
    have "last (remove_epsilon rseq) \<in> accepting_states \<A>" using last_remove_epsilon[OF state(1) nonempty'] state(2) rer by simp
    hence "run_accepting (remove_epsilon rseq) \<A> (remove_epsilon word')" using automaton_to_right_regular_grammar_triple_rseq_to_run[OF assms rseq(1)] unfolding run_accepting_def by blast
    hence "word \<in> language_auto \<A>" using rseq(3) unfolding language_auto_def by blast
  }
  thus "language_right_regular_grammar_triple (automaton_to_right_regular_grammar_triple \<A>) \<subseteq> language_auto \<A>" by blast
  {
    fix word assume "word \<in> language_auto \<A>"
    then obtain run where run: "run_well_defined run \<A> word" "last run \<in> accepting_states \<A>" unfolding language_auto_def run_accepting_def by blast
    have rseq: "right_production_rule_sequence_well_defined (map Inl run) (automaton_to_right_regular_grammar_triple \<A>) (map Inl word)" using run(1) unfolding run_well_defined_def pseudo_run_well_defined_def right_production_rule_sequence_well_defined_def right_pseudo_production_rule_sequence_well_defined_def automaton_to_right_regular_grammar_triple_def by force
    have rule: "(Inl (last run), Inr(), Inr()) \<in> production_rules_triple (automaton_to_right_regular_grammar_triple \<A>)" using run(2) unfolding automaton_to_right_regular_grammar_triple_def by fastforce
    have nonempty: "run \<noteq> []" using run(1) unfolding run_well_defined_def pseudo_run_well_defined_def by auto
    have terminated: "right_production_rule_sequence_terminated (map Inl run @ [Inr()]) (automaton_to_right_regular_grammar_triple \<A>) (map Inl word @ [Inr()])" using rseq_well_defined_induction_snoc[OF rseq[unfolded right_production_rule_sequence_well_defined_def] rule[folded last_map[OF nonempty]]] unfolding right_production_rule_sequence_terminated_def right_production_rule_sequence_well_defined_def automaton_to_right_regular_grammar_triple_def by auto
    have "remove_epsilon (map Inl word @ [Inr()]) = word" using remove_epsilon_append[of "map Inl word" "[Inr()]", unfolded remove_epsilon_map_Inl] by simp
    hence "word \<in> language_right_regular_grammar_triple (automaton_to_right_regular_grammar_triple \<A>)" using terminated unfolding language_right_regular_grammar_triple_def epsilon_free_language_def by force
  }
  thus "language_auto \<A> \<subseteq> language_right_regular_grammar_triple (automaton_to_right_regular_grammar_triple \<A>)" by blast
qed

text \<open>Correctness of the automaton-to-right-regular-grammar-triple construction\<close>
theorem automaton_to_right_regular_grammar_triple_correctness:
  assumes "automaton_well_defined \<A>"
  shows "grammar_well_defined_triple (automaton_to_right_regular_grammar_triple \<A>) \<and> epsilon_free_alphabet (alphabet_grammar_triple (automaton_to_right_regular_grammar_triple \<A>)) = alphabet \<A> \<and> language_right_regular_grammar_triple (automaton_to_right_regular_grammar_triple \<A>) = language_auto \<A>"
  using automaton_to_right_regular_grammar_triple_well_defined[OF assms] automaton_to_right_regular_grammar_triple_alphabet[of \<A>] automaton_to_right_regular_grammar_triple_language_correctness[OF assms] by blast

text \<open>Existence of an equivalent right-regular grammar triple for an automaton\<close>
theorem existence_right_regular_grammar_triple_for_automaton:
  assumes "automaton_well_defined (\<A> :: ('t, 'a) automaton)" "infinite (UNIV :: 's states)"
  shows "\<exists> G :: ('s, 'a) regular_grammar_triple . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = alphabet \<A> \<and> language_right_regular_grammar_triple G = language_auto \<A>"
  using existence_soft_iso_automaton_language[OF assms] automaton_to_right_regular_grammar_triple_correctness by fast

text \<open>Equivalence of expressive power of finite automata and right-regular grammar triples\<close>
theorem expressive_power_automata_right_regular_grammar_triples:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}"
  using existence_right_regular_grammar_triple_automaton_same_type[OF _ assms] existence_right_regular_grammar_triple_for_automaton[OF _ assms] by blast

text \<open>Equivalence of expressive power of finite automata and right-regular grammars\<close>
corollary expressive_power_automata_right_regular_grammars:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}"
  using expressive_power_right_regular_grammars_triple[of \<Sigma>] expressive_power_automata_right_regular_grammar_triples[OF assms, of \<Sigma>] by auto




text \<open>Left-regular grammars represented by triples: Derivations and languages\<close>
definition left_pseudo_production_rule_sequence_well_defined :: "'s production_rule_sequence \<Rightarrow> ('s, 'a) regular_grammar_triple \<Rightarrow> ('s + unit) non_terminal \<Rightarrow> ('a + unit) word \<Rightarrow> bool" where
  "left_pseudo_production_rule_sequence_well_defined rseq G A word =
    (length rseq = Suc (length word) \<and>
    rseq ! 0 = A \<and> A \<in> non_terminals_triple G \<and>
    (\<forall> i < length word . (rseq ! i, word ! (length word - Suc i), rseq ! Suc i) \<in> production_rules_triple G))"

definition left_production_rule_sequence_well_defined :: "'s production_rule_sequence \<Rightarrow> ('s, 'a) regular_grammar_triple \<Rightarrow> ('a + unit) word \<Rightarrow> bool" where "left_production_rule_sequence_well_defined rseq G word = left_pseudo_production_rule_sequence_well_defined rseq G (starting_non_terminal_triple G) word"

definition left_production_rule_sequence_terminated :: "'s production_rule_sequence \<Rightarrow> ('s, 'a) regular_grammar_triple \<Rightarrow> ('a + unit) word \<Rightarrow> bool" where "left_production_rule_sequence_terminated rseq G word = (left_production_rule_sequence_well_defined rseq G word \<and> last rseq = Inr())"

definition language_left_regular_grammar_triple :: "('s, 'a) regular_grammar_triple \<Rightarrow> 'a language" where "language_left_regular_grammar_triple G = epsilon_free_language {word . \<exists> rseq . left_production_rule_sequence_terminated rseq G word}"

lemma left_right_pseudo_sequence_iff: "left_pseudo_production_rule_sequence_well_defined rseq G A word \<longleftrightarrow> right_pseudo_production_rule_sequence_well_defined rseq G A (rev word)"
  using rev_nth[of _ word] unfolding left_pseudo_production_rule_sequence_well_defined_def right_pseudo_production_rule_sequence_well_defined_def by force

theorem well_defined_implies_left_prseq_non_terminals:
  assumes "grammar_well_defined_triple G" "left_pseudo_production_rule_sequence_well_defined rseq G A word"
  shows "set rseq \<subseteq> non_terminals_triple G"
  using well_defined_implies_prseq_non_terminals[OF assms(1) assms(2)[unfolded left_right_pseudo_sequence_iff]] .

theorem well_defined_implies_left_triple_word_well_defined:
  assumes "grammar_well_defined_triple G" "left_pseudo_production_rule_sequence_well_defined rseq G A word"
  shows "word_well_defined word (alphabet_grammar_triple G)"
  using well_defined_implies_triple_word_well_defined[OF assms(1) assms(2)[unfolded left_right_pseudo_sequence_iff]] unfolding word_well_defined_def by auto

proposition language_left_regular_grammar_triple_well_defined:
  assumes "grammar_well_defined_triple G"
  shows "language_well_defined (language_left_regular_grammar_triple G) (epsilon_free_alphabet (alphabet_grammar_triple G))"
proof -
  have left: "language_well_defined {word . \<exists> rseq . left_production_rule_sequence_terminated rseq G word} (alphabet_grammar_triple G)" using assms well_defined_implies_left_triple_word_well_defined[OF assms, of _ "starting_non_terminal_triple G"] unfolding language_well_defined_def grammar_well_defined_triple_def left_production_rule_sequence_terminated_def left_production_rule_sequence_well_defined_def by fast
  show ?thesis using epsilon_free_language_well_defined[OF left] unfolding language_left_regular_grammar_triple_def .
qed

lemma remove_epsilon_rev: "remove_epsilon (rev word) = rev (remove_epsilon word)"
proof (induction word)
  case Nil show ?case by simp
next
  case (Cons a word) thus ?case by (cases a) (simp_all add: remove_epsilon_append)
qed

text \<open>Language equivalence of left-regular and right-regular grammar triples under reversal\<close>
theorem left_right_regular_grammar_triple_language_reversal: "language_left_regular_grammar_triple G = reversal_language (language_right_regular_grammar_triple G)"
proof
  have equi: "\<forall> rseq word . left_production_rule_sequence_terminated rseq G word \<longleftrightarrow> right_production_rule_sequence_terminated rseq G (rev word)" using left_right_pseudo_sequence_iff[of _ G "starting_non_terminal_triple G"] unfolding left_production_rule_sequence_terminated_def right_production_rule_sequence_terminated_def left_production_rule_sequence_well_defined_def right_production_rule_sequence_well_defined_def by simp 
  {
    fix word assume "word \<in> language_left_regular_grammar_triple G"
    then obtain word' rseq where props: "word = remove_epsilon word'" "left_production_rule_sequence_terminated rseq G word'" unfolding language_left_regular_grammar_triple_def epsilon_free_language_def by blast
    have "rev word \<in> language_right_regular_grammar_triple G" using props(2)[unfolded equi[rule_format]] remove_epsilon_rev[of word', folded props(1)] unfolding language_right_regular_grammar_triple_def epsilon_free_language_def by force
  }
  thus "language_left_regular_grammar_triple G \<subseteq> reversal_language (language_right_regular_grammar_triple G)" unfolding reversal_language_def by force
  {
    fix word assume "word \<in> reversal_language (language_right_regular_grammar_triple G)"
    hence "rev word \<in> language_right_regular_grammar_triple G" unfolding reversal_language_def by force
    then obtain word' rseq where props: "rev word = remove_epsilon word'" "right_production_rule_sequence_terminated rseq G word'" unfolding language_right_regular_grammar_triple_def epsilon_free_language_def by blast
    have revrev: "rev (rev word') = word'" by auto
    have "word \<in> language_left_regular_grammar_triple G" using props(2)[folded equi[rule_format, of rseq "rev word'", unfolded revrev]] props(1)[unfolded remove_epsilon_rev[of "rev word'", unfolded revrev]] unfolding language_left_regular_grammar_triple_def epsilon_free_language_def by blast
  }
  thus "reversal_language (language_right_regular_grammar_triple G) \<subseteq> language_left_regular_grammar_triple G" by blast
qed

text \<open>Closure of right-regular grammar triple languages under reversal\<close>
lemma reversal_closed_right_regular_grammar_triples:
  assumes "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}" "infinite (UNIV :: 's states)"
  shows "reversal_language L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}"
proof -
  have "L \<in> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}" using expressive_power_automata_right_regular_grammar_triples[OF assms(2), of \<Sigma>] assms(1) by argo
  hence "reversal_language L \<in> {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}" using existence_reversal_automaton_same_type[OF _ assms(2)] by blast
  thus ?thesis using expressive_power_automata_right_regular_grammar_triples[OF assms(2), of \<Sigma>] by argo
qed

theorem expressive_power_left_right_regular_grammar_triples:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_left_regular_grammar_triple G = L} = {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}"
proof
  {
    fix L assume "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_left_regular_grammar_triple G = L}"
    then obtain G :: "('s, 'a) regular_grammar_triple" where G: "grammar_well_defined_triple G" "epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma>" "language_left_regular_grammar_triple G = L" by blast
    have rev_in: "reversal_language L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}" using G(1,2) reversal_language_involution[of "language_right_regular_grammar_triple G", folded left_right_regular_grammar_triple_language_reversal[of G, unfolded G(3)]] by blast
    have "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}" using reversal_closed_right_regular_grammar_triples[OF rev_in assms, unfolded reversal_language_involution] .
  }
  thus "{L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_left_regular_grammar_triple G = L} \<subseteq> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}" by blast
  {
    fix L assume assm: "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}"
    obtain G :: "('s, 'a) regular_grammar_triple" where G: "grammar_well_defined_triple G" "epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma>" "language_right_regular_grammar_triple G = reversal_language L" using reversal_closed_right_regular_grammar_triples[OF assm assms] by blast
    have "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_left_regular_grammar_triple G = L}" using G(1,2) reversal_language_involution[of L, folded left_right_regular_grammar_triple_language_reversal[of G, unfolded G(3)]] by blast
  }
  thus "{L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L} \<subseteq> {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_left_regular_grammar_triple G = L}" by blast
qed

text \<open>Equivalence of expressive power of finite automata and left-regular grammar triples\<close>
corollary expressive_power_automata_left_regular_grammar_triples:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_left_regular_grammar_triple G = L}"
  using expressive_power_left_right_regular_grammar_triples[OF assms, of \<Sigma>] expressive_power_automata_right_regular_grammar_triples[OF assms, of \<Sigma>] by argo

inductive left_regular_derives :: "('s, 'a) regular_grammar \<Rightarrow> 's non_terminal \<Rightarrow> 'a word \<Rightarrow> bool" where
  Epsilon: "Epsilon A \<in> production_rules G \<Longrightarrow> left_regular_derives G A []" |
  Terminal: "Terminal A a \<in> production_rules G \<Longrightarrow> left_regular_derives G A [a]" |
  Unit: "Unit A B \<in> production_rules G \<and> left_regular_derives G B word \<Longrightarrow> left_regular_derives G A word" |
  Nonterminal: "Nonterminal A a B \<in> production_rules G \<and> left_regular_derives G B word \<Longrightarrow> left_regular_derives G A (word @ [a])"

lemma left_regular_derives_non_terminal_well_defined:
  assumes "grammar_well_defined G" "left_regular_derives G A word"
  shows "A \<in> non_terminals G"
proof -
  have "grammar_well_defined G \<longrightarrow> A \<in> non_terminals G" using assms(2) unfolding grammar_well_defined_def by (induction rule: left_regular_derives.induct) auto
  thus ?thesis using assms(1) by simp
qed

lemma left_regular_derives_word_well_defined:
  assumes "grammar_well_defined G" "left_regular_derives G A word"
  shows "word_well_defined word (alphabet_grammar G)"
proof -
  have "grammar_well_defined G \<longrightarrow> word_well_defined word (alphabet_grammar G)" using assms(2) unfolding grammar_well_defined_def word_well_defined_def by (induction rule: left_regular_derives.induct) auto
  thus ?thesis using assms(1) by simp
qed

definition language_left_regular_grammar :: "('s, 'a) regular_grammar \<Rightarrow> 'a language" where "language_left_regular_grammar G = {word . left_regular_derives G (starting_non_terminal G) word}"

proposition language_left_regular_grammar_well_defined:
  assumes "grammar_well_defined G"
  shows "language_well_defined (language_left_regular_grammar G) (alphabet_grammar G)"
  using left_regular_derives_word_well_defined[OF assms] assms unfolding language_well_defined_def language_left_regular_grammar_def grammar_well_defined_def by blast

text \<open>Equivalence of left-regular and right-regular derivations under reversal\<close>
lemma left_right_regular_derives_reversal: "left_regular_derives G A word \<longleftrightarrow> right_regular_derives G A (rev word)"
proof
  assume "left_regular_derives G A word"
  thus "right_regular_derives G A (rev word)"
  proof (induction rule: left_regular_derives.induct)
    case (Epsilon A G) show ?case using right_regular_derives.Epsilon[OF Epsilon] by auto
  next
    case (Terminal A a G) show ?case using right_regular_derives.Terminal[OF Terminal] by auto
  next
    case (Unit A B G word) thus ?case using right_regular_derives.Unit[of A B G "rev word"] by blast
  next
    case (Nonterminal A a B G word) thus ?case using right_regular_derives.Nonterminal[of A a B G "rev word"] by auto
  qed
next
  assume "right_regular_derives G A (rev word)"
  hence "left_regular_derives G A (rev (rev word))"
  proof (induction rule: right_regular_derives.induct)
    case (Epsilon A G) show ?case using left_regular_derives.Epsilon[OF Epsilon] by auto
  next
    case (Terminal A a G) show ?case using left_regular_derives.Terminal[OF Terminal] by auto
  next
    case (Unit A B G word) thus ?case using left_regular_derives.Unit[of A B G "rev word"] by blast
  next
    case (Nonterminal A a B G word) thus ?case using left_regular_derives.Nonterminal[of A a B G "rev word"] by auto
  qed
  thus "left_regular_derives G A word" by auto
qed

text \<open>Language equivalence of left-regular and right-regular grammars under reversal\<close>
theorem left_right_regular_grammar_language_reversal: "language_left_regular_grammar G = reversal_language (language_right_regular_grammar G)"
  using left_right_regular_derives_reversal[of G] unfolding language_left_regular_grammar_def language_right_regular_grammar_def reversal_language_def by force

text \<open>Closure of right-regular grammar languages under reversal\<close>
lemma reversal_closed_right_regular_grammars:
  assumes "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}" "infinite (UNIV :: 's states)"
  shows "reversal_language L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}"
  using assms(1) expressive_power_right_regular_grammars_triple[of \<Sigma>] reversal_closed_right_regular_grammar_triples[OF _ assms(2), of L \<Sigma>] by blast

text \<open>Equivalence of expressive power of left-regular and right-regular grammars\<close>
theorem expressive_power_left_right_regular_grammars:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_left_regular_grammar G = L} = {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}"
proof
  {
    fix L assume "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_left_regular_grammar G = L}"
    then obtain G :: "('s, 'a) regular_grammar" where G: "grammar_well_defined G" "alphabet_grammar G = \<Sigma>" "language_left_regular_grammar G = L" by blast
    have rev_in: "reversal_language L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}" using G(1,2) reversal_language_involution[of "language_right_regular_grammar G", folded left_right_regular_grammar_language_reversal[of G, unfolded G(3)]] by blast
    have "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}" using reversal_closed_right_regular_grammars[OF rev_in assms, unfolded reversal_language_involution] .
  }
  thus "{L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_left_regular_grammar G = L} \<subseteq> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}" by blast
  {
    fix L assume assm: "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}"
    obtain G :: "('s, 'a) regular_grammar" where G: "grammar_well_defined G" "alphabet_grammar G = \<Sigma>" "language_right_regular_grammar G = reversal_language L" using reversal_closed_right_regular_grammars[OF assm assms] by blast
    have "L \<in> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_left_regular_grammar G = L}" using G(1,2) reversal_language_involution[of L, folded left_right_regular_grammar_language_reversal[of G, unfolded G(3)]] by blast
  }
  thus "{L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L} \<subseteq> {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_left_regular_grammar G = L}" by blast
qed

text \<open>Equivalence of expressive power of finite automata and left-regular grammars\<close>
corollary expressive_power_automata_left_regular_grammars:
  assumes "infinite (UNIV :: 's states)"
  shows "{L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L} = {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_left_regular_grammar G = L}"
  using expressive_power_left_right_regular_grammars[OF assms, of \<Sigma>] expressive_power_automata_right_regular_grammars[OF assms, of \<Sigma>] by argo

end