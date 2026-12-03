theory regular_languages_and_pumping_lemma

imports regular_grammars

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Regular languages and expressive power\<close>
definition regular_languages :: "'a alphabet \<Rightarrow> 'a language set" where "regular_languages \<Sigma> = {L . \<exists> (r :: 'a regular_expression) . RE_well_defined r \<Sigma> \<and> language_RE r = L}"

proposition regular_languages_word_well_defined:
  assumes "word \<in> L" "L \<in> regular_languages \<Sigma>"
  shows "word_well_defined word \<Sigma>"
  using assms language_RE_word_well_defined[of word _ \<Sigma>] unfolding regular_languages_def by blast

corollary regular_languages_well_defined:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "language_well_defined L \<Sigma>"
  using assms language_RE_well_defined[of _ \<Sigma>] unfolding regular_languages_def by blast

theorem infinite_alphabet_iff_regular_languages_empty: "infinite \<Sigma> \<longleftrightarrow> regular_languages \<Sigma> = {}"
proof
  assume "infinite \<Sigma>"
  thus "regular_languages \<Sigma> = {}" unfolding regular_languages_def RE_well_defined_def by blast
next
  assume assm: "regular_languages \<Sigma> = {}"
  show "infinite \<Sigma>"
  proof (rule ccontr)
    assume "\<not> infinite \<Sigma>"
    hence "RE_well_defined Empty_set \<Sigma>" unfolding RE_well_defined_def by simp
    hence "{} \<in> regular_languages \<Sigma>" unfolding regular_languages_def by auto
    thus False using assm by blast
  qed
qed

theorem expressive_power_regular_languages_automata:
  assumes "infinite (UNIV :: 's states)" 
  shows "regular_languages \<Sigma> = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}"
  using expressive_power_automata_regular_expressions[OF assms, of \<Sigma>] unfolding regular_languages_def by simp

theorem expressive_power_regular_languages_deterministic_complete_automata:
  assumes "infinite (UNIV :: 's states)" 
  shows "regular_languages \<Sigma> = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_complete_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}"
  using expressive_power_regular_languages_automata[OF assms, of \<Sigma>] expressive_power_automata_deterministic_complete_automata[OF assms, of \<Sigma>] by simp

corollary expressive_power_regular_languages_deterministic_automata:
  assumes "infinite (UNIV :: 's states)" 
  shows "regular_languages \<Sigma> = {L . \<exists> (\<A> :: ('s, 'a) automaton) . automaton_well_defined \<A> \<and> deterministic_property \<A> \<and> alphabet \<A> = \<Sigma> \<and> language_auto \<A> = L}"
  using expressive_power_regular_languages_deterministic_complete_automata[OF assms, of \<Sigma>] expressive_power_deterministic_automata_deterministic_complete_automata[OF assms, of \<Sigma>] by simp

theorem expressive_power_regular_languages_multi_initial_automata:
  assumes "infinite (UNIV :: 's states)" 
  shows "regular_languages \<Sigma> = {L . \<exists> (\<A> :: ('s, 'a) multi_initial_automaton) . automaton_well_defined_multi \<A> \<and> alphabet_multi \<A> = \<Sigma> \<and> language_auto_multi \<A> = L}"
  using expressive_power_regular_languages_automata[OF assms, of \<Sigma>] expressive_power_automata_multi_initial_automata[OF assms, of \<Sigma>] by simp

theorem expressive_power_regular_languages_epsilon_automata:
  assumes "infinite (UNIV :: 's states)" 
  shows "regular_languages \<Sigma> = image epsilon_free_language {L . \<exists> (\<A> :: ('s, 'a + unit) automaton) . automaton_well_defined \<A> \<and> epsilon_free_alphabet (alphabet \<A>) = \<Sigma> \<and> language_auto \<A> = L}"
  using expressive_power_regular_languages_automata[OF assms, of \<Sigma>] expressive_power_automata_epsilon_automata[of \<Sigma>] by simp

theorem expressive_power_regular_languages_right_regular_grammars:
  assumes "infinite (UNIV :: 's states)"
  shows "regular_languages \<Sigma> = {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_right_regular_grammar G = L}"
  using expressive_power_regular_languages_automata[OF assms, of \<Sigma>] expressive_power_automata_right_regular_grammars[OF assms, of \<Sigma>] by simp

theorem expressive_power_regular_languages_left_regular_grammars:
  assumes "infinite (UNIV :: 's states)"
  shows "regular_languages \<Sigma> = {L . \<exists> (G :: ('s, 'a) regular_grammar) . grammar_well_defined G \<and> alphabet_grammar G = \<Sigma> \<and> language_left_regular_grammar G = L}"
  using expressive_power_regular_languages_automata[OF assms, of \<Sigma>] expressive_power_automata_left_regular_grammars[OF assms, of \<Sigma>] by simp

theorem expressive_power_regular_languages_right_regular_grammars_triple:
  assumes "infinite (UNIV :: 's states)" 
  shows "regular_languages \<Sigma> = {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_right_regular_grammar_triple G = L}"
  using expressive_power_regular_languages_automata[OF assms, of \<Sigma>] expressive_power_automata_right_regular_grammar_triples[OF assms, of \<Sigma>] by simp

theorem expressive_power_regular_languages_left_regular_grammars_triple:
  assumes "infinite (UNIV :: 's states)" 
  shows "regular_languages \<Sigma> = {L . \<exists> (G :: ('s, 'a) regular_grammar_triple) . grammar_well_defined_triple G \<and> epsilon_free_alphabet (alphabet_grammar_triple G) = \<Sigma> \<and> language_left_regular_grammar_triple G = L}"
  using expressive_power_regular_languages_automata[OF assms, of \<Sigma>] expressive_power_automata_left_regular_grammar_triples[OF assms, of \<Sigma>] by simp




text \<open>Closure properties\<close>
proposition sigma_star_is_regular:
  assumes "finite \<Sigma>"
  shows "sigma_star \<Sigma> \<in> regular_languages \<Sigma>"
  using existence_sigma_star_automaton_same_type[OF assms] expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] by blast

lemma existence_regular_expression_for_word:
  assumes "finite \<Sigma>" "word_well_defined word \<Sigma>"
  shows "\<exists> r . RE_well_defined r \<Sigma> \<and> language_RE r = {word}"
using assms(2) proof (induction word rule: rev_induct)
  case Nil show ?case using assms(1) alphabet_RE.simps(2) unfolding RE_well_defined_def by fastforce
next
  case (snoc a word)
  have well_def: "word_well_defined word \<Sigma>" "a \<in> \<Sigma>" using snoc.prems unfolding word_well_defined_def by auto
  obtain r where r: "RE_well_defined r \<Sigma>" "language_RE r = {word}" using snoc.IH[OF well_def(1)] by blast
  have "RE_well_defined (Singleton a) \<Sigma>" using assms(1) well_def(2) unfolding RE_well_defined_def by simp
  hence RE: "RE_well_defined (Concatenation r (Singleton a)) \<Sigma>" using concatenation_well_defined[of r "Singleton a" \<Sigma>] r(1) by blast
  have "language_RE (Concatenation r (Singleton a)) = concatenation_language {word} {[a]}" using r(2) by simp
  hence "language_RE (Concatenation r (Singleton a)) = {word @ [a]}" unfolding concatenation_language_def by simp
  thus ?case using RE by blast
qed

proposition finite_languages_are_regular:
  assumes "language_well_defined L \<Sigma>" "finite L"
  shows "L \<in> regular_languages \<Sigma>"
using assms proof (induction "card L" arbitrary: L)
  case 0
  have "L = {}" using 0(1,3) by auto
  thus ?case using 0(2)[unfolded language_well_defined_def, THEN conjunct1, folded empty_set_well_defined] unfolding regular_languages_def by auto
next
  case (Suc n)
  have "L \<noteq> {}" using Suc.hyps(2) by auto
  then obtain word where word: "word \<in> L" "word_well_defined word \<Sigma>" using Suc.prems unfolding language_well_defined_def by blast
  have props: "n = card (L - {word})" "language_well_defined (L - {word}) \<Sigma>" "finite (L - {word})" using Suc.prems Suc.hyps(2) word(1) unfolding language_well_defined_def by auto
  obtain r1 where r1: "RE_well_defined r1 \<Sigma>" "language_RE r1 = (L - {word})" using Suc.hyps(1)[OF props] unfolding regular_languages_def by blast
  obtain r2 where r2: "RE_well_defined r2 \<Sigma>" "language_RE r2 = {word}" using existence_regular_expression_for_word[OF Suc.prems(1)[unfolded language_well_defined_def, THEN conjunct1] word(2)] by blast
  have RE: "RE_well_defined (Alternation r1 r2) \<Sigma>" using alternation_well_defined[of r1 r2 \<Sigma>] r1(1) r2(1) by simp
  have "language_RE (Alternation r1 r2) = (L - {word}) \<union> {word}" using r1(2) r2(2) by auto
  hence "language_RE (Alternation r1 r2) = L" using word(1) by blast
  thus ?case using RE unfolding regular_languages_def by blast
qed

proposition complement_is_regular:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "complement_language \<Sigma> L \<in> regular_languages \<Sigma>"
  using assms expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] existence_complement_automaton_same_type[OF _ infinite_UNIV_nat] by auto

proposition intersection_is_regular:
  assumes "L1 \<in> regular_languages \<Sigma>1" "L2 \<in> regular_languages \<Sigma>2"
  shows "L1 \<inter> L2 \<in> regular_languages (\<Sigma>1 \<inter> \<Sigma>2)"
proof -
  have "L1 \<in> {L . \<exists> (\<A> :: (nat, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma>1 \<and> language_auto \<A> = L}" "L2 \<in> {L . \<exists> (\<A> :: (nat, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma>2 \<and> language_auto \<A> = L}" using assms expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>1] expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>2] by auto
  hence "\<exists> (\<A> :: (nat, 'a) automaton) . automaton_well_defined \<A> \<and> alphabet \<A> = \<Sigma>1 \<inter> \<Sigma>2 \<and> language_auto \<A> = L1 \<inter> L2" using existence_intersection_automaton_same_type[OF _ _ infinite_UNIV_nat] by blast
  thus ?thesis using expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of "\<Sigma>1 \<inter> \<Sigma>2"] by auto
qed

proposition relative_complement_is_regular:
  assumes "L1 \<in> regular_languages \<Sigma>" "L2 \<in> regular_languages \<Sigma>"
  shows "L1 - L2 \<in> regular_languages \<Sigma>"
proof -
  have equi: "L1 - L2 = L1 \<inter> complement_language \<Sigma> L2" using regular_languages_well_defined[OF assms(1)] unfolding complement_language_def sigma_star_def language_well_defined_def by blast
  show ?thesis using intersection_is_regular[OF assms(1) complement_is_regular[OF assms(2)], folded equi] by simp
qed

proposition union_is_regular:
  assumes "L1 \<in> regular_languages \<Sigma>1" "L2 \<in> regular_languages \<Sigma>2"
  shows "L1 \<union> L2 \<in> regular_languages (\<Sigma>1 \<union> \<Sigma>2)"
proof -
  obtain r1 r2 where "RE_well_defined r1 \<Sigma>1" "language_RE r1 = L1" "RE_well_defined r2 \<Sigma>2" "language_RE r2 = L2" using assms unfolding regular_languages_def by blast
  hence "RE_well_defined (Alternation r1 r2) (\<Sigma>1 \<union> \<Sigma>2)" "language_RE (Alternation r1 r2) = L1 \<union> L2" unfolding RE_well_defined_def by auto
  thus ?thesis unfolding regular_languages_def by blast
qed

proposition reversal_is_regular:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "reversal_language L \<in> regular_languages \<Sigma>"
  using assms expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] existence_reversal_automaton_same_type[OF _ infinite_UNIV_nat] by auto

proposition concatenation_is_regular:
  assumes "L1 \<in> regular_languages \<Sigma>1" "L2 \<in> regular_languages \<Sigma>2"
  shows "concatenation_language L1 L2 \<in> regular_languages (\<Sigma>1 \<union> \<Sigma>2)"
proof -
  obtain r1 r2 where "RE_well_defined r1 \<Sigma>1" "language_RE r1 = L1" "RE_well_defined r2 \<Sigma>2" "language_RE r2 = L2" using assms unfolding regular_languages_def by blast
  hence "RE_well_defined (Concatenation r1 r2) (\<Sigma>1 \<union> \<Sigma>2)" "language_RE (Concatenation r1 r2) = concatenation_language L1 L2" unfolding RE_well_defined_def by auto
  thus ?thesis unfolding regular_languages_def by blast
qed

proposition kleene_star_is_regular:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "kleene_star_language L \<in> regular_languages \<Sigma>"
proof -
  obtain r where "RE_well_defined r \<Sigma>" "language_RE r = L" using assms unfolding regular_languages_def by blast
  hence "RE_well_defined (Kleene_star r) \<Sigma>" "language_RE (Kleene_star r) = kleene_star_language L" using kleene_star_well_defined by auto
  thus ?thesis unfolding regular_languages_def by blast
qed

proposition image_is_regular:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "image (map h) L \<in> regular_languages (image h \<Sigma>)"
proof -
  obtain \<A> :: "(nat, 'a) automaton" where A: "automaton_well_defined \<A>" "alphabet \<A> = \<Sigma>" "language_auto \<A> = L" using assms expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] by blast
  have "automaton_well_defined (image_automaton \<A> h)" "alphabet (image_automaton \<A> h) = image h \<Sigma>" "language_auto (image_automaton \<A> h) = image (map h) L" using image_automaton_correctness[OF A(1), of h] A(2,3) by auto
  thus ?thesis using expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of "image h \<Sigma>"] by auto
qed




text \<open>Pumping lemma for regular languages\<close>
lemma pseudo_run_well_defined_pump:
  assumes "pseudo_run_well_defined prun1 \<A> s u" "pseudo_run_well_defined prun2 \<A> (last prun1) v" "last prun2 = last prun1" "pseudo_run_well_defined prun3 \<A> (last prun2) w"
  shows "\<exists> prun . pseudo_run_well_defined prun \<A> s (u @ concat (replicate n v) @ w) \<and> last prun3 = last prun"
proof -
  have concat: "concat (replicate (Suc k) v) = concat (replicate k v) @ v" for k by (induction k) auto
  have "\<exists> prun . pseudo_run_well_defined prun \<A> s (u @ concat (replicate n v)) \<and> last prun = last prun1"
  proof (induction n)
    case 0 thus ?case using assms(1) by auto
  next
    case (Suc n)
    obtain prun where prun: "pseudo_run_well_defined prun \<A> s (u @ concat (replicate n v))" "last prun = last prun1" using Suc.IH by blast
    have append: "pseudo_run_well_defined (prun @ tl prun2) \<A> s (u @ concat (replicate n v) @ v)" "last prun2 = last (prun @ tl prun2)" using pseudo_run_well_defined_append_tl[OF prun(1) assms(2)[folded prun(2)]] by auto
    show ?case using append(1)[folded concat] append(2)[unfolded assms(3)] by auto
  qed
  then obtain prun where prun: "pseudo_run_well_defined prun \<A> s (u @ concat (replicate n v))" "last prun = last prun1" by blast
  show ?thesis using pseudo_run_well_defined_append_tl[OF prun(1) assms(4)[unfolded assms(3), folded prun(2)]] by auto
qed

theorem pumping_lemma:
  assumes "L \<in> regular_languages \<Sigma>"
  shows "\<exists> n > 0 . \<forall> word \<in> L . length word \<ge> n \<longrightarrow> (\<exists> u v w . word = u @ v @ w \<and> length (u @ v) \<le> n \<and> length v \<ge> 1 \<and> (\<forall> i . u @ concat (replicate i v) @ w \<in> L))"
proof -
  obtain \<A> :: "(nat, 'a) automaton" where auto: "automaton_well_defined \<A>" "alphabet \<A> = \<Sigma>" "language_auto \<A> = L" using assms expressive_power_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] by auto
  let ?n = "card (states \<A>)"
  {
    fix word assume word: "word \<in> L" "length word \<ge> ?n"
    obtain run where run: "pseudo_run_well_defined run \<A> (initial_state \<A>) word" "last run \<in> accepting_states \<A>" using word(1) auto(3) unfolding language_auto_def run_accepting_def run_well_defined_def by blast
    have length: "length run = Suc (length word)" using run(1) unfolding pseudo_run_well_defined_def by blast
    hence len_prefix: "length (take (Suc ?n) run) = Suc ?n" using word(2) by auto
    hence n_le: "?n < length (take (Suc ?n) run)" by simp
    obtain p q where "p < q" "q < length (take (Suc ?n) run)" "(take (Suc ?n) run) ! p = (take (Suc ?n) run) ! q" using pseudo_run_repeats_state[OF auto(1) pseudo_run_well_defined_take[OF run(1)] n_le] by blast
    hence pq: "p < q" "q \<le> ?n" "run ! p = run ! q" using len_prefix by auto
    let ?u = "take p word"
    let ?v = "take (q - p) (drop p word)"
    let ?w = "drop q word"
    have pq_word: "p \<le> length word" "q \<le> length word" using pq(1,2) word(2) by linarith+
    have q_equi: "q = p + (q - p)" using pq(1) by auto    
    have word_equi: "word = take q word @ drop q word" by auto
    have word_decomp: "word = ?u @ ?v @ ?w" using word_equi[folded take_add[of p "q - p" word, folded q_equi, symmetric]] by force
    have len_uv: "length (?u @ ?v) \<le> ?n" using take_add[of p "q - p" word, folded q_equi, symmetric] pq_word(1) pq(2) by simp
    have "q - p \<le> length (drop p word)" using pq_word(2) by force
    hence "length ?v = q - p" using length_take[of "q - p" "drop p word"] by linarith
    hence len_v: "length ?v \<ge> 1" using pq(1) by linarith
    have p_run: "p < length run" using length pq_word(1) by auto
    have last1: "last (take (Suc p) run) = run ! p" using take_Suc_conv_app_nth[OF p_run] by auto
    have q_run: "q < length run" using length pq_word(2) by auto
    have p_le: "p \<le> q" using pq(1) by simp
    have less: "q - p < length (drop p run)" using diff_less_mono[OF q_run p_le] by auto
    have last2: "last (take (Suc (q - p)) (drop p run)) = run ! q" using take_Suc_conv_app_nth[OF less, unfolded nth_drop[OF less_imp_le[OF p_run], of "q - p", folded q_equi]] by auto
    {
      fix k
      obtain prun' where prun': "pseudo_run_well_defined prun' \<A> (initial_state \<A>) (?u @ concat (replicate k ?v) @ ?w)" "last (drop q run) = last prun'" using pseudo_run_well_defined_pump[OF pseudo_run_well_defined_take[OF run(1)] pseudo_run_well_defined_take[OF pseudo_run_well_defined_drop[OF auto(1) run(1) pq_word(1)], folded last1] pq(3)[folded last1 last2, symmetric] pseudo_run_well_defined_drop[OF auto(1) run(1) pq_word(2), folded last2]] by blast
      have "?u @ concat (replicate k ?v) @ ?w \<in> L" using auto(3) prun'(1) run(2)[unfolded prun'(2)[unfolded last_drop[OF q_run]]] unfolding language_auto_def run_accepting_def run_well_defined_def by blast
    }
    hence "\<exists> u v w . word = u @ v @ w \<and> length (u @ v) \<le> ?n \<and> length v \<ge> 1 \<and> (\<forall> k . u @ concat (replicate k v) @ w \<in> L)" using word_decomp len_uv len_v by blast
  }
  thus ?thesis using well_defined_automaton_has_at_least_one_state[OF auto(1)] by blast
qed

text \<open>Example of a well-defined non-regular language\<close>
definition pow2_length_language :: "'a symbol \<Rightarrow> 'a language" where "pow2_length_language a = range (\<lambda>k . replicate (2^k) a)"

proposition pow2_length_language_well_defined:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>"
  shows "language_well_defined (pow2_length_language a) \<Sigma>"
  using assms unfolding pow2_length_language_def language_well_defined_def word_well_defined_def by auto

lemma pow2_gap_not_pow2:
  assumes "(d :: nat) > 0" "d < 2^k"
  shows "\<nexists> l . 2^k + d = 2^l"
proof
  assume "\<exists> l . 2^k + d = 2^l"
  then obtain l where l: "2^k + d = 2^l" by blast
  thus False
  proof (cases "l \<le> k")
    case True
    have leq: "(2 :: nat)^l \<le> 2^k" using power_increasing[OF True, of "2 :: nat"] by simp 
    show False using leq[folded l] assms(1) by simp
  next
    case False
    hence suc: "Suc k \<le> l" by simp
    hence leq: "(2 :: nat)^(Suc k) \<le> 2^l" using power_increasing[OF suc, of "2 :: nat"] by simp
    have "2^k + d < 2^(Suc k)" using assms(2) by simp
    thus False using leq[folded l] by force
  qed
qed

theorem pow2_length_language_not_regular:
  assumes "a \<in> \<Sigma>"
  shows "pow2_length_language a \<notin> regular_languages \<Sigma>"
proof (rule ccontr)
  assume "\<not> pow2_length_language a \<notin> regular_languages \<Sigma>"
  hence in_reg: "pow2_length_language a \<in> regular_languages \<Sigma>" by blast
  obtain n where n: "n > 0" "\<forall> word \<in> pow2_length_language a . length word \<ge> n \<longrightarrow> (\<exists> u v w . word = u @ v @ w \<and> length (u @ v) \<le> n \<and> length v \<ge> 1 \<and> (\<forall> i . u @ concat (replicate i v) @ w \<in> pow2_length_language a))" using pumping_lemma[OF in_reg] by blast
  have less: "n < 2^n" using less_exp[of n] by blast
  hence length: "length (replicate (2^n) a) \<ge> n" by auto
  have word: "replicate (2^n) a \<in> pow2_length_language a" unfolding pow2_length_language_def by blast
  obtain u v w where uvw: "replicate (2^n) a = u @ v @ w" "length (u @ v) \<le> n" "length v \<ge> 1" "\<forall> i . u @ concat (replicate i v) @ w \<in> pow2_length_language a" using n(2)[rule_format, OF word length] by blast
  have d_pos: "length v > 0" using uvw(3) by auto
  have "length v \<le> n" using uvw(2) by simp
  hence d_lt_pow: "length v < 2^n" using less by linarith
  have "u @ v @ v @ w \<in> pow2_length_language a" using uvw(4)[rule_format, of "Suc (Suc 0)"] by auto
  then obtain j where j: "u @ v @ v @ w = replicate (2^j) a" unfolding pow2_length_language_def by blast 
  have "length (u @ v @ v @ w) = 2^n + length v" using arg_cong[OF uvw(1), of length] by auto
  hence "2^n + length v = 2^j" using j by simp
  thus False using pow2_gap_not_pow2[OF d_pos d_lt_pow] by blast
qed

text \<open>Expressive power of regular languages over alphabets\<close>
theorem expressive_power_well_defined_vs_regular: "if card \<Sigma> = 0 then regular_languages \<Sigma> = {L . language_well_defined L \<Sigma>} else regular_languages \<Sigma> \<subset> {L . language_well_defined L \<Sigma>}"
proof - 
  consider "card \<Sigma> = 0 \<and> finite \<Sigma>" | "card \<Sigma> = 0 \<and> infinite \<Sigma>" | "1 \<le> card \<Sigma>" by fastforce
  thus ?thesis
  proof cases
    case 1
    hence sub: "\<forall> L  . language_well_defined L \<Sigma> \<longrightarrow> L \<subseteq> {[]}" unfolding language_well_defined_def word_well_defined_def by auto
    have "\<forall> L . language_well_defined L \<Sigma> \<longrightarrow> L \<in> regular_languages \<Sigma>" using finite_languages_are_regular[OF _ finite_subset, of _ \<Sigma> "{[]}", OF _ sub[rule_format]] by blast
    thus ?thesis using 1 regular_languages_well_defined[of _ \<Sigma>] by auto
  next
    case 2
    hence "{L . language_well_defined L \<Sigma>} = {}" unfolding language_well_defined_def by blast
    thus ?thesis using 2[unfolded infinite_alphabet_iff_regular_languages_empty] by simp
  next
    case 3
    then obtain a where a: "a \<in> \<Sigma>" by force
    have fin: "finite \<Sigma>" using 3 le_0_eq[of "card \<Sigma>"] by fastforce
    have "regular_languages \<Sigma> \<subseteq> {L . language_well_defined L \<Sigma>}" using regular_languages_well_defined[of _ \<Sigma>] by blast
    thus ?thesis using pow2_length_language_well_defined[OF fin a] pow2_length_language_not_regular[OF a] 3 by auto
  qed
qed

end