theory omega_language_classes

imports omega_regular_languages

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

text \<open>Relationship between omega-power languages and Eilenberg limits\<close>
theorem omega_power_language_subset_eilenberg_limit: "omega_power_language L \<subseteq> eilenberg_limit (kleene_star_language L)"
proof
  fix omega_word assume "omega_word \<in> omega_power_language L"
  then obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L" unfolding omega_power_language_def by blast
  define words where "words = (\<lambda>n . map omega_word [cut n..<cut (Suc n)])"
  {
    fix n
    have sub: "set (map words [0..<n]) \<subseteq> L" using cut(2) unfolding words_def by auto
    have "concat (map words [0..<n]) = pre_omega_word omega_word (cut n)"
    proof (induction n)
      case 0 show ?case using cut(1) unfolding pre_omega_word_def by simp
    next
      case (Suc n)
      have "[0..<cut (Suc n)] = [0..<cut n] @ [cut n..<cut (Suc n)]" using upt_add_eq_append[of 0 "cut n" "cut (Suc n) - cut n"] cut(2)[rule_format, of n] by simp
      thus ?case using Suc.IH unfolding words_def pre_omega_word_def by simp
    qed
    hence "pre_omega_word omega_word (cut n) \<in> kleene_star_language L" using concat_words_in_kleene_star_language[OF sub] by simp
  }
  hence prefix: "\<forall> n . pre_omega_word omega_word (cut n) \<in> kleene_star_language L" by blast
  have "n < cut (Suc n)" for n using strictly_increasing_nat_ge[of cut, OF cut(1), rule_format, of "Suc n"] cut(2)[rule_format, THEN conjunct1] by simp
  hence "\<forall> n . \<exists> N > n . pre_omega_word omega_word N \<in> kleene_star_language L" using prefix[rule_format, of "Suc _"] by auto
  thus "omega_word \<in> eilenberg_limit (kleene_star_language L)" using eilenberg_limit_iff[of omega_word "kleene_star_language L"] by blast
qed




text \<open>Strict inclusion and non-representability of an Eilenberg limit as an omega-power\<close>
definition language_a_b_star :: "'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a language" where "language_a_b_star a b = range (\<lambda>n . a # replicate n b)"

proposition language_a_b_star_well_defined:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "language_well_defined (language_a_b_star a b) \<Sigma>"
  using assms unfolding language_well_defined_def language_a_b_star_def word_well_defined_def by auto

lemma eilenberg_limit_language_a_b_star: "eilenberg_limit (language_a_b_star a b) = {omega_word_a_b a b}"
proof
  {
    fix omega_word assume omega_word: "omega_word \<in> eilenberg_limit (language_a_b_star a b)"
    {
      fix n
      obtain N where N: "n < N" "pre_omega_word omega_word N \<in> language_a_b_star a b" using omega_word unfolding eilenberg_limit_iff by blast
      then obtain k where k: "pre_omega_word omega_word N = a # replicate k b" unfolding language_a_b_star_def by blast
      have "omega_word n = pre_omega_word omega_word N ! n" using nth_map[of n "[0..<N]" omega_word] N(1) unfolding pre_omega_word_def by simp
      hence "omega_word n = (a # replicate k b) ! n" using k by simp
      moreover have "N = Suc k" using arg_cong[OF k, of length] pre_omega_word_length[of omega_word N] by simp
      ultimately have "omega_word n = omega_word_a_b a b n" using N(1) unfolding omega_word_a_b_def by (cases n) auto
    }
    hence "omega_word = omega_word_a_b a b" by blast
  }
  thus "eilenberg_limit (language_a_b_star a b) \<subseteq> {omega_word_a_b a b}" by blast
  {
    fix n
    have "pre_omega_word (omega_word_a_b a b) (Suc n) = a # replicate n b"
    proof (induction n)
      case 0 show ?case unfolding pre_omega_word_def omega_word_a_b_def by simp
    next
      case (Suc n)
      have "pre_omega_word (omega_word_a_b a b) (Suc (Suc n)) = a # replicate n b @ [b]" using pre_omega_word_Suc[of "omega_word_a_b a b" "Suc n", unfolded Suc.IH] unfolding omega_word_a_b_def by simp
      thus ?case using replicate_append_same[of n b] by simp
    qed
    hence "pre_omega_word (omega_word_a_b a b) (Suc n) \<in> language_a_b_star a b" unfolding language_a_b_star_def by blast
    hence "\<exists> N > n . pre_omega_word (omega_word_a_b a b) N \<in> language_a_b_star a b" by blast
  }
  hence "omega_word_a_b a b \<in> eilenberg_limit (language_a_b_star a b)" unfolding eilenberg_limit_iff by blast
  thus "{omega_word_a_b a b} \<subseteq> eilenberg_limit (language_a_b_star a b)" by blast
qed

lemma omega_word_a_b_in_omega_power_implies_constant_b:
  assumes "omega_word_a_b a b \<in> omega_power_language L"
  shows "(\<lambda>n . b) \<in> omega_power_language L"
proof -
  obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map (omega_word_a_b a b) [cut n..<cut (Suc n)] \<in> L" using assms unfolding omega_power_language_def by blast
  have bounds: "0 < cut (Suc 0)" "cut (Suc 0) < cut (Suc (Suc 0))" using cut(1,2) by metis+
  define d where "d = cut (Suc (Suc 0)) - cut (Suc 0)"
  hence d_pos: "d > 0" using bounds by simp
  have "map (omega_word_a_b a b) [cut (Suc 0)..<cut (Suc (Suc 0))] = map (\<lambda>_ . b) [cut (Suc 0)..<cut (Suc (Suc 0))]" using bounds unfolding omega_word_a_b_def by auto
  hence "map (omega_word_a_b a b) [cut (Suc 0)..<cut (Suc (Suc 0))] = replicate d b" using map_replicate_const[of b "[cut (Suc 0)..<cut (Suc (Suc 0))]"] unfolding d_def by simp
  hence word: "replicate d b \<in> L" using cut(2)[rule_format, of "(Suc 0)"] by simp
  have "(\<lambda>n . replicate d b ! (n mod length (replicate d b))) \<in> omega_power_language L" using omega_power_language_periodic_word[OF word] d_pos by simp
  moreover have "(\<lambda>n . replicate d b ! (n mod length (replicate d b))) = (\<lambda>n . b)" using d_pos by auto
  ultimately show ?thesis by simp
qed

lemma constant_b_not_in_eilenberg_limit_language_a_b_star:
  assumes "a \<noteq> b"
  shows "(\<lambda>n . b) \<notin> eilenberg_limit (kleene_star_language (language_a_b_star a b))"
proof
  assume "(\<lambda>n . b) \<in> eilenberg_limit (kleene_star_language (language_a_b_star a b))"
  then obtain N where N: "0 < N" "pre_omega_word (\<lambda>n . b) N \<in> kleene_star_language (language_a_b_star a b)" unfolding eilenberg_limit_iff by blast
  have nonempty: "pre_omega_word (\<lambda>n . b) N \<noteq> []" using N(1) pre_omega_word_length[of "\<lambda>n . b" N] by auto
  obtain word rest where words: "word \<in> language_a_b_star a b" "word \<noteq> []" "pre_omega_word (\<lambda>n . b) N = word @ rest" using kleene_star_language_nonempty_prefix[OF N(2) nonempty] by blast
  then obtain k where k: "word = a # replicate k b" unfolding language_a_b_star_def by blast
  have nonempty': "[0..<N] \<noteq> []" using N(1) by simp
  have "hd (pre_omega_word (\<lambda>n . b) N) = a" using words(3) k by simp
  thus False using assms hd_map[OF nonempty', of "\<lambda>n . b"] unfolding pre_omega_word_def by blast
qed

theorem eilenberg_limit_kleene_star_language_a_b_star_not_omega_power:
  assumes "a \<noteq> b"
  shows "\<forall> L . eilenberg_limit (kleene_star_language (language_a_b_star a b)) \<noteq> omega_power_language L"
proof
  fix L
  have "omega_word_a_b a b \<in> eilenberg_limit (language_a_b_star a b)" using eilenberg_limit_language_a_b_star[of a b] by simp
  hence omega: "omega_word_a_b a b \<in> eilenberg_limit (kleene_star_language (language_a_b_star a b))" using kleene_star_language_helper_one[of "language_a_b_star a b"] unfolding eilenberg_limit_iff kleene_star_language_def by fast
  show "eilenberg_limit (kleene_star_language (language_a_b_star a b)) \<noteq> omega_power_language L" using omega_word_a_b_in_omega_power_implies_constant_b[of a b L] omega constant_b_not_in_eilenberg_limit_language_a_b_star[OF assms] by fast
qed

theorem omega_power_language_strictly_subset_eilenberg_limit:
  assumes "a \<noteq> b"
  shows "omega_power_language (language_a_b_star a b) \<subset> eilenberg_limit (kleene_star_language (language_a_b_star a b))"
  using omega_power_language_subset_eilenberg_limit[of "language_a_b_star a b"] eilenberg_limit_kleene_star_language_a_b_star_not_omega_power[OF assms] by blast

theorem omega_power_language_strictly_subset_eilenberg_limit_existence:
  assumes "2 \<le> card \<Sigma>"
  shows "\<exists> L . language_well_defined L \<Sigma> \<and> omega_power_language L \<subset> eilenberg_limit (kleene_star_language L)"
proof -
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  show ?thesis using language_a_b_star_well_defined[OF var(1-3)] omega_power_language_strictly_subset_eilenberg_limit[OF var(4)] by blast
qed




text \<open>Equality of omega-power languages and Eilenberg limits over alphabets of cardinality at most one\<close>
theorem omega_power_language_eilenberg_limit_empty_alphabet:
  assumes "language_well_defined L {}"
  shows "omega_power_language L = eilenberg_limit (kleene_star_language L)"
  using omega_power_language_well_defined[OF assms] eilenberg_limit_well_defined[OF kleene_star_language_well_defined[OF assms]] omega_language_well_defined_empty_alphabet_iff by blast

theorem omega_power_language_eilenberg_limit_singleton_alphabet:
  assumes "language_well_defined L {a}"
  shows "omega_power_language L = eilenberg_limit (kleene_star_language L)"
proof
  show "omega_power_language L \<subseteq> eilenberg_limit (kleene_star_language L)" using omega_power_language_subset_eilenberg_limit[of L] .
  {
    fix omega_word assume assm: "omega_word \<in> eilenberg_limit (kleene_star_language L)"
    hence well_def: "omega_word_well_defined omega_word {a}" using eilenberg_limit_well_defined[OF kleene_star_language_well_defined[OF assms]] unfolding omega_language_well_defined_def by blast
    have omega_word: "omega_word = (\<lambda>n . a)" using omega_word_well_defined_singleton[OF well_def] by blast
    obtain N where N: "0 < N" "pre_omega_word omega_word N \<in> kleene_star_language L" using assm unfolding eilenberg_limit_iff by blast
    have nonempty: "pre_omega_word omega_word N \<noteq> []" using N(1) pre_omega_word_length[of omega_word N] by auto
    then obtain word where word: "word \<in> L" "word \<noteq> []" using kleene_star_language_nonempty_prefix[OF N(2) nonempty] by blast
    have "set word \<subseteq> {a}" using word(1) assms unfolding language_well_defined_def word_well_defined_def by blast
    hence word_rep: "word = replicate (length word) a" by (induction word) auto
    define cut where "cut = (\<lambda>n . n * length word)"
    have "\<forall> n . cut n < cut (Suc n)" using word(2) unfolding cut_def by simp
    moreover have "\<forall> n . map omega_word [cut n..<cut (Suc n)] \<in> L" using word(1) word_rep map_replicate_const[of a "[cut _..<cut (Suc _)]", folded omega_word] unfolding cut_def by simp
    ultimately have "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L"by blast
    moreover have "cut 0 = 0" unfolding cut_def by simp
    ultimately have "omega_word \<in> omega_power_language L" unfolding omega_power_language_def by blast
  }
  thus "eilenberg_limit (kleene_star_language L) \<subseteq> omega_power_language L" by blast
qed

theorem omega_power_language_eilenberg_limit_card_le_one:
  assumes "language_well_defined L \<Sigma>" "card \<Sigma> \<le> 1"
  shows "omega_power_language L = eilenberg_limit (kleene_star_language L)"
proof (cases "card \<Sigma> = 0")
  case True
  hence empty: "\<Sigma> = {}" using assms(1) unfolding language_well_defined_def by simp
  show ?thesis using omega_power_language_eilenberg_limit_empty_alphabet[OF assms(1)[unfolded empty]] .
next
  case False
  hence card: "card \<Sigma> = 1" using assms(2) by auto
  then obtain a where a: "\<Sigma> = {a}" using card_1_singleton_iff[of \<Sigma>] by auto
  show ?thesis using omega_power_language_eilenberg_limit_singleton_alphabet[OF assms(1)[unfolded a]] .
qed

theorem omega_power_language_eilenberg_limit_iff_card_le_one: "(\<forall> L . language_well_defined L \<Sigma> \<longrightarrow> omega_power_language L = eilenberg_limit (kleene_star_language L)) \<longleftrightarrow> card \<Sigma> \<le> 1"
proof
  assume "\<forall> L . language_well_defined L \<Sigma> \<longrightarrow> omega_power_language L = eilenberg_limit (kleene_star_language L)"
  thus "card \<Sigma> \<le> 1" using omega_power_language_strictly_subset_eilenberg_limit_existence[of \<Sigma>] by force
next
  assume assm: "card \<Sigma> \<le> 1"
  show "\<forall> L . language_well_defined L \<Sigma> \<longrightarrow> omega_power_language L = eilenberg_limit (kleene_star_language L)" using omega_power_language_eilenberg_limit_card_le_one[OF _ assm] by blast
qed




text \<open>Non-regular languages with omega-regular images\<close>
lemma omega_power_singleton_symbol: "omega_power_language {[a]} = {\<lambda>n . a}"
proof
  have imp: "omega_word \<in> omega_power_language {[a]} \<longrightarrow> omega_word_well_defined omega_word {a}" for omega_word using omega_power_language_well_defined[of "{[a]}" "{a}"] unfolding language_well_defined_def omega_language_well_defined_def word_well_defined_def by auto
  have "omega_word \<in> omega_power_language {[a]} \<longrightarrow> omega_word = (\<lambda>n . a)" for omega_word using imp[of omega_word] omega_word_well_defined_singleton[of omega_word a] by fast
  thus "omega_power_language {[a]} \<subseteq> {\<lambda>n . a}" by blast
  show "{\<lambda>n . a} \<subseteq> omega_power_language {[a]}" using omega_power_language_periodic_word[of "[a]" "{[a]}"] by simp
qed

lemma omega_power_pow2_length_language: "omega_power_language (pow2_length_language a) = {\<lambda>n . a}"
proof
  have imp: "omega_word \<in> omega_power_language (pow2_length_language a) \<longrightarrow> omega_word_well_defined omega_word {a}" for omega_word using omega_power_language_well_defined[OF pow2_length_language_well_defined[of "{a}" a]] unfolding omega_language_well_defined_def by blast
  have "omega_word \<in> omega_power_language (pow2_length_language a) \<longrightarrow> omega_word = (\<lambda>n . a)" for omega_word using imp[of omega_word] omega_word_well_defined_singleton[of omega_word a] by fast
  thus "omega_power_language (pow2_length_language a) \<subseteq> {\<lambda>n . a}" by blast
  have "[a] = replicate (2^0) a" by simp
  hence "[a] \<in> pow2_length_language a" unfolding pow2_length_language_def by blast
  thus "{\<lambda>n . a} \<subseteq> omega_power_language (pow2_length_language a)" using omega_power_language_periodic_word[of "[a]" "pow2_length_language a"] by auto
qed

proposition omega_power_pow2_length_language_regular: "omega_power_language (pow2_length_language a) \<in> omega_regular_languages {a}"
  using omega_power_is_omega_regular[OF finite_languages_are_regular[of "{[a]}" "{a}"], folded omega_power_pow2_length_language[folded omega_power_singleton_symbol]] unfolding language_well_defined_def word_well_defined_def by auto

theorem omega_power_regular_not_implies_regular: "\<exists> (L :: 'a language) (\<Sigma> :: 'a alphabet) . language_well_defined L \<Sigma> \<and> L \<notin> regular_languages \<Sigma> \<and> omega_power_language L \<in> omega_regular_languages \<Sigma>"
proof -
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  have "language_well_defined (pow2_length_language a) {a}" using pow2_length_language_well_defined[of "{a}" a] by simp
  moreover have "pow2_length_language a \<notin> regular_languages {a}" using pow2_length_language_not_regular[of a "{a}"] by blast
  moreover have "omega_power_language (pow2_length_language a) \<in> omega_regular_languages {a}" using omega_power_pow2_length_language_regular[of a] .
  ultimately show ?thesis by blast
qed

lemma eilenberg_limit_pow2_length_language: "eilenberg_limit (pow2_length_language a) = {\<lambda>n . a}"
proof
  have imp: "omega_word \<in> eilenberg_limit (pow2_length_language a) \<longrightarrow> omega_word_well_defined omega_word {a}" for omega_word using eilenberg_limit_well_defined[OF pow2_length_language_well_defined[of "{a}" a]] unfolding omega_language_well_defined_def by blast
  have "omega_word \<in> eilenberg_limit (pow2_length_language a) \<longrightarrow> omega_word = (\<lambda>n . a)" for omega_word using imp[of omega_word] omega_word_well_defined_singleton[of omega_word a] by fast
  thus "eilenberg_limit (pow2_length_language a) \<subseteq> {\<lambda>n . a}" by blast
  {
    fix n
    have less: "n < 2^n" using less_exp[of n] by blast
    have "pre_omega_word (\<lambda>n . a) (2^n) = replicate (2^n) a" using map_replicate_trivial[of a "2^n"] unfolding pre_omega_word_def by blast
    hence "pre_omega_word (\<lambda>n . a) (2^n) \<in> pow2_length_language a" unfolding pow2_length_language_def by auto
    hence "\<exists> N > n . pre_omega_word (\<lambda>n . a) N \<in> pow2_length_language a" using less by blast
  }
  hence "(\<lambda>n . a) \<in> eilenberg_limit (pow2_length_language a)" unfolding eilenberg_limit_iff by blast
  thus "{\<lambda>n . a} \<subseteq> eilenberg_limit (pow2_length_language a)" by blast
qed

proposition eilenberg_limit_pow2_length_language_regular: "eilenberg_limit (pow2_length_language a) \<in> omega_regular_languages {a}"
  using omega_power_is_omega_regular[OF finite_languages_are_regular[of "{[a]}" "{a}"], folded eilenberg_limit_pow2_length_language[folded omega_power_singleton_symbol]] unfolding language_well_defined_def word_well_defined_def by auto

theorem eilenberg_limit_regular_not_implies_regular: "\<exists> (L :: 'a language) (\<Sigma> :: 'a alphabet) . language_well_defined L \<Sigma> \<and> L \<notin> regular_languages \<Sigma> \<and> eilenberg_limit L \<in> omega_regular_languages \<Sigma>"
proof -
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  have "language_well_defined (pow2_length_language a) {a}" using pow2_length_language_well_defined[of "{a}" a] by simp
  moreover have "pow2_length_language a \<notin> regular_languages {a}" using pow2_length_language_not_regular[of a "{a}"] by blast
  ultimately show ?thesis using eilenberg_limit_pow2_length_language_regular[of a] by blast
qed

lemma eilenberg_limit_kleene_star_pow2_length_language: "eilenberg_limit (kleene_star_language (pow2_length_language a)) = {\<lambda>n . a}"
  using omega_power_language_eilenberg_limit_singleton_alphabet[OF pow2_length_language_well_defined[of "{a}" a], unfolded omega_power_pow2_length_language] by simp

proposition eilenberg_limit_kleene_star_pow2_length_language_regular: "eilenberg_limit (kleene_star_language (pow2_length_language a)) \<in> omega_regular_languages {a}"
  using eilenberg_limit_kleene_star_pow2_length_language[of a, folded omega_power_pow2_length_language[of a]] omega_power_pow2_length_language_regular[of a] by simp

theorem eilenberg_limit_kleene_star_regular_not_implies_regular: "\<exists> (L :: 'a language) (\<Sigma> :: 'a alphabet) . language_well_defined L \<Sigma> \<and> L \<notin> regular_languages \<Sigma> \<and> eilenberg_limit (kleene_star_language L) \<in> omega_regular_languages \<Sigma>"
proof -
  obtain a :: "'a symbol" where "a \<in> UNIV" by blast
  have "language_well_defined (pow2_length_language a) {a}" using pow2_length_language_well_defined[of "{a}" a] by simp
  moreover have "pow2_length_language a \<notin> regular_languages {a}" using pow2_length_language_not_regular[of a "{a}"] by blast
  ultimately show ?thesis using eilenberg_limit_kleene_star_pow2_length_language_regular[of a] by blast
qed




text \<open>Equality of omega-power languages and Eilenberg limits for finite and prefix-free languages\<close>
lemma finite_kleene_star_unbounded_suffix:
  assumes "finite L" "\<forall> n . \<exists> N > n . map omega_word [k..<N] \<in> kleene_star_language L"
  shows "\<exists> word \<in> L . word \<noteq> [] \<and> word = map omega_word [k..<k + length word] \<and> (\<forall> n . \<exists> N > n . map omega_word [k + length word..<N] \<in> kleene_star_language L)"
proof -
  let ?C = "{word \<in> L . word \<noteq> [] \<and> word = map omega_word [k..<k + length word]}"
  let ?T = "\<lambda>word . {N . k + length word \<le> N \<and> map omega_word [k + length word..<N] \<in> kleene_star_language L}"
  {
    fix n
    obtain N where N: "max n k < N" "map omega_word [k..<N] \<in> kleene_star_language L" using assms(2)[rule_format, of "max n k"] by blast
    hence "\<exists> N > n . N \<in> {N . k < N \<and> map omega_word [k..<N] \<in> kleene_star_language L}" by auto
  }
  hence infinite_S: "infinite {N . k < N \<and> map omega_word [k..<N] \<in> kleene_star_language L}" unfolding infinite_nat_iff_unbounded by blast
  {
    fix N assume "N \<in> {N . k < N \<and> map omega_word [k..<N] \<in> kleene_star_language L}"
    hence N: "k < N" "map omega_word [k..<N] \<in> kleene_star_language L" by auto
    hence nonempty: "map omega_word [k..<N] \<noteq> []" by simp
    obtain word rest where words: "word \<in> L" "word \<noteq> []" "map omega_word [k..<N] = word @ rest" "rest \<in> kleene_star_language L" using kleene_star_language_nonempty_prefix[OF N(2) nonempty] by blast
    have "N - k = length word + length rest" using arg_cong[OF words(3), of length] by simp
    hence length: "N = k + length word + length rest" using arg_cong[OF words(3), of length] N(1) by linarith
    have equi_take: "word = take (length word) (map omega_word [k..<N])" using words(3) by simp
    have prefix: "word = map omega_word [k..<k + length word]" using take_map[of "length word" omega_word "[k..<N]", folded equi_take, unfolded length] by simp
    have equi_drop: "rest = drop (length word) (map omega_word [k..<N])" using words(3) by simp
    have suffix: "rest = map omega_word [k + length word..<N]" using drop_map[of "length word" omega_word "[k..<N]", folded equi_drop] length by simp
    have "word \<in> ?C" using words(1,2) prefix by blast
    moreover have "N \<in> ?T word" using suffix words(4) length by auto
    ultimately have "N \<in> (\<Union> word \<in> ?C . ?T word)" by blast
  }
  hence cover: "{N . k < N \<and> map omega_word [k..<N] \<in> kleene_star_language L} \<subseteq> (\<Union> word \<in> ?C . ?T word)" by blast
  have "finite ?C" using assms(1) by auto
  then obtain word where word: "word \<in> ?C" "infinite (?T word)" using infinite_S finite_subset[OF cover] by blast
  have "\<forall> n . \<exists> N > n . map omega_word [k + length word..<N] \<in> kleene_star_language L" using word(2) unfolding infinite_nat_iff_unbounded by blast
  thus ?thesis using word(1) by blast
qed

definition prefix_free_language :: "'a language \<Rightarrow> bool" where "prefix_free_language L = (\<forall> word \<in> L . \<forall> word' \<in> L . (\<exists> rest . word' = word @ rest) \<longrightarrow> word = word')"

lemma prefix_free_kleene_star_unbounded_suffix:
  assumes "prefix_free_language L" "\<forall> n . \<exists> N > n . map omega_word [k..<N] \<in> kleene_star_language L"
  shows "\<exists> word \<in> L . word \<noteq> [] \<and> word = map omega_word [k..<k + length word] \<and> (\<forall> n . \<exists> N > n . map omega_word [k + length word..<N] \<in> kleene_star_language L)"
proof -
  obtain M where M: "k < M" "map omega_word [k..<M] \<in> kleene_star_language L" using assms(2)[rule_format, of k] by blast
  have nonempty: "map omega_word [k..<M] \<noteq> []" using M(1) by simp
  obtain word rest where first: "word \<in> L" "word \<noteq> []" "map omega_word [k..<M] = word @ rest" "rest \<in> kleene_star_language L" using kleene_star_language_nonempty_prefix[OF M(2) nonempty] by blast
  have length: "k + length word \<le> M" using arg_cong[OF first(3), of length] M(1) by simp
  have "word = map omega_word (take (length word) [k..<M])" using first(3) take_map[of "length word" omega_word "[k..<M]"] by simp
  hence prefix: "word = map omega_word [k..<k + length word]" using length by auto
  {
    fix n
    obtain N where N: "max n M < N" "map omega_word [k..<N] \<in> kleene_star_language L" using assms(2)[rule_format, of "max n M"] by blast
    have nonempty: "map omega_word [k..<N] \<noteq> []" using N(1) M(1) by simp
    obtain word' rest' where parts: "word' \<in> L" "word' \<noteq> []" "map omega_word [k..<N] = word' @ rest'" "rest' \<in> kleene_star_language L" using kleene_star_language_nonempty_prefix[OF N(2) nonempty] by blast
    have length': "k + length word' \<le> N" using arg_cong[OF parts(3), of length] N(1) M(1) by auto
    have "word' = map omega_word (take (length word') [k..<N])" using parts(3) take_map[of "length word'" omega_word "[k..<N]"] by simp
    hence prefix': "word' = map omega_word [k..<k + length word']" using length' by auto
    have "(\<exists> r . word' = word @ r) \<or> (\<exists> r . word = word' @ r)"
    proof (cases "length word \<le> length word'")
      case True
      have "take (length word) word' = map omega_word (take (length word) [k..<k + length word'])" using prefix' take_map[of "length word" omega_word "[k..<k + length word']"] by simp
      also have "... = map omega_word [k..<k + length word]" using True by simp
      finally have "take (length word) word' = word" using prefix by simp
      thus ?thesis using append_take_drop_id[of "length word" word'] by metis
    next
      case False
      hence le: "length word' \<le> length word" by simp
      have "take (length word') word = map omega_word (take (length word') [k..<k + length word])" using prefix take_map[of "length word'" omega_word "[k..<k + length word]"] by simp
      also have "... = map omega_word [k..<k + length word']" using le by simp
      finally have "take (length word') word = word'" using prefix' by simp
      thus ?thesis using append_take_drop_id[of "length word'" word] by metis
    qed
    hence "word = word'" using first(1) parts(1) assms(1) unfolding prefix_free_language_def by blast
    moreover have "rest' = map omega_word (drop (length word') [k..<N])" using parts(3) drop_map[of "length word'" omega_word "[k..<N]"] by simp
    ultimately have "rest' = map omega_word [k + length word..<N]" using length' by simp
    hence "\<exists> N > n . map omega_word [k + length word..<N] \<in> kleene_star_language L" using N(1) parts(4) by auto
  }
  thus ?thesis using first(1,2) prefix by blast
qed

theorem omega_power_eilenberg_limit_from_unbounded_suffix:
  assumes "\<forall> omega_word k. (\<forall> n . \<exists> N > n . map omega_word [k..<N] \<in> kleene_star_language L) \<longrightarrow> (\<exists> word \<in> L . word \<noteq> [] \<and> word = map omega_word [k..<k + length word] \<and> (\<forall> n . \<exists> N > n . map omega_word [k + length word..<N] \<in> kleene_star_language L))"
  shows "omega_power_language L = eilenberg_limit (kleene_star_language L)"
proof
  show "omega_power_language L \<subseteq> eilenberg_limit (kleene_star_language L)" using omega_power_language_subset_eilenberg_limit[of L] .
  {
    fix omega_word assume assm: "omega_word \<in> eilenberg_limit (kleene_star_language L)"
    define good where "good = (\<lambda>k . \<forall> n . \<exists> N > n . map omega_word [k..<N] \<in> kleene_star_language L)"
    hence good_0: "good 0" using assm[unfolded eilenberg_limit_iff] unfolding pre_omega_word_def by blast
    define next_part where "next_part = (\<lambda>k . SOME word . word \<in> L \<and> word \<noteq> [] \<and> word = map omega_word [k..<k + length word] \<and> good (k + length word))"
    {
      fix k assume assm: "good k"
      have existence: "\<exists> word . word \<in> L \<and> word \<noteq> [] \<and> word = map omega_word [k..<k + length word] \<and> good (k + length word)" using assms[rule_format, of omega_word k] assm[unfolded good_def] unfolding good_def by blast
      have "next_part k \<in> L \<and> next_part k \<noteq> [] \<and> next_part k = map omega_word [k..<k + length (next_part k)] \<and> good (k + length (next_part k))" using someI_ex[OF existence] unfolding next_part_def by blast
    }
    hence next_props: "\<forall> k . good k \<longrightarrow> next_part k \<in> L \<and> next_part k \<noteq> [] \<and> next_part k = map omega_word [k..<k + length (next_part k)] \<and> good (k + length (next_part k))" by blast
    define cut where "cut = rec_nat 0 (\<lambda>n k . k + length (next_part k))"
    hence cut_props: "cut 0 = 0" "\<forall> n . cut (Suc n) = cut n + length (next_part (cut n))" by auto
    {
      fix n
      have good_cut: "good (cut n)"
      proof (induction n)
        case 0 show ?case using good_0 cut_props(1) by simp
      next
        case (Suc n) show ?case using next_props[rule_format, OF Suc, folded cut_props(2)[rule_format, of n]] by simp
      qed
      have "next_part (cut n) \<in> L" "next_part (cut n) \<noteq> []" "next_part (cut n) = map omega_word [cut n..<cut n + length (next_part (cut n))]" using next_props[rule_format, OF good_cut] by blast+
      hence "cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> L" using cut_props(2)[rule_format, of n] by auto
    }
    hence "omega_word \<in> omega_power_language L" using cut_props(1) unfolding omega_power_language_def by blast
  }
  thus "eilenberg_limit (kleene_star_language L) \<subseteq> omega_power_language L" by blast
qed

theorem omega_power_eilenberg_limit_prefix_free:
  assumes "prefix_free_language L"
  shows "omega_power_language L = eilenberg_limit (kleene_star_language L)"
  using omega_power_eilenberg_limit_from_unbounded_suffix[of L] prefix_free_kleene_star_unbounded_suffix[OF assms] by blast

theorem omega_power_language_eilenberg_limit_finite:
  assumes "finite L"
  shows "omega_power_language L = eilenberg_limit (kleene_star_language L)"
  using omega_power_eilenberg_limit_from_unbounded_suffix[of L] finite_kleene_star_unbounded_suffix[OF assms] by blast

corollary finite_language_omega_power_eilenberg_limits:
  assumes "finite L"
  shows "eilenberg_limit L = {} \<and> omega_power_language L = eilenberg_limit (kleene_star_language L)"
  using finite_language_eilenberg_limit_empty[OF assms] omega_power_language_eilenberg_limit_finite[OF assms] by blast




text \<open>Classes of omega-languages generated by regular languages\<close>
definition omega_power_regular_languages :: "'a alphabet \<Rightarrow> 'a omega_language set" where "omega_power_regular_languages \<Sigma> = image omega_power_language (regular_languages \<Sigma>)"

definition eilenberg_limit_regular_languages :: "'a alphabet \<Rightarrow> 'a omega_language set" where "eilenberg_limit_regular_languages \<Sigma> = image eilenberg_limit (regular_languages \<Sigma>)"

definition eilenberg_limit_kleene_star_regular_languages :: "'a alphabet \<Rightarrow> 'a omega_language set" where "eilenberg_limit_kleene_star_regular_languages \<Sigma> = image (\<lambda>L . eilenberg_limit (kleene_star_language L)) (regular_languages \<Sigma>)"

proposition omega_language_classes_subset_omega_regular: "omega_power_regular_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma> \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma>"
  using omega_power_is_omega_regular[of _ \<Sigma>] eilenberg_limit_is_omega_regular[of _ \<Sigma>] eilenberg_limit_kleene_star_is_omega_regular[of _ \<Sigma>] unfolding omega_power_regular_languages_def eilenberg_limit_regular_languages_def eilenberg_limit_kleene_star_regular_languages_def by blast

corollary omega_power_regular_languages_well_defined:
  assumes "L \<in> omega_power_regular_languages \<Sigma>"
  shows "omega_language_well_defined L \<Sigma>"
  using assms omega_language_classes_subset_omega_regular[of \<Sigma>] omega_regular_languages_well_defined[of L \<Sigma>] by blast

corollary eilenberg_limit_regular_languages_well_defined:
  assumes "L \<in> eilenberg_limit_regular_languages \<Sigma>"
  shows "omega_language_well_defined L \<Sigma>"
  using assms omega_language_classes_subset_omega_regular[of \<Sigma>] omega_regular_languages_well_defined[of L \<Sigma>] by blast

corollary eilenberg_limit_kleene_star_regular_languages_well_defined:
  assumes "L \<in> eilenberg_limit_kleene_star_regular_languages \<Sigma>"
  shows "omega_language_well_defined L \<Sigma>"
  using assms omega_language_classes_subset_omega_regular[of \<Sigma>] omega_regular_languages_well_defined[of L \<Sigma>] by blast

theorem expressive_power_eilenberg_limit_kleene_star_subset_eilenberg_limit: "eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subseteq> eilenberg_limit_regular_languages \<Sigma>"
proof
  fix K assume "K \<in> eilenberg_limit_kleene_star_regular_languages \<Sigma>"
  then obtain L where L: "L \<in> regular_languages \<Sigma>" "K = eilenberg_limit (kleene_star_language L)" unfolding eilenberg_limit_kleene_star_regular_languages_def by blast
  show "K \<in> eilenberg_limit_regular_languages \<Sigma>" using L(2) kleene_star_is_regular[OF L(1)] unfolding eilenberg_limit_regular_languages_def by blast
qed




text \<open>Expressive power over alphabets of cardinality at most one\<close>
theorem expressive_power_omega_language_classes_infinite_alphabet:
  assumes "infinite \<Sigma>"
  shows "omega_power_regular_languages \<Sigma> = {} \<and> eilenberg_limit_regular_languages \<Sigma> = {} \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> = {}"
  using assms[unfolded infinite_alphabet_iff_regular_languages_empty] unfolding omega_power_regular_languages_def eilenberg_limit_regular_languages_def eilenberg_limit_kleene_star_regular_languages_def by auto

theorem expressive_power_omega_language_classes_empty_alphabet: "omega_power_regular_languages {} = {{}} \<and> eilenberg_limit_regular_languages {} = {{}} \<and> eilenberg_limit_kleene_star_regular_languages {} = {{}}"
proof -
  have reg: "regular_languages {} = {{}, {[]}}"
  proof
    show "regular_languages {} \<subseteq> {{}, {[]}}" using regular_languages_well_defined[of _ "{}"] unfolding language_well_defined_def word_well_defined_def by force
    show "{{}, {[]}} \<subseteq> regular_languages {}" using finite_languages_are_regular[of "{}" "{}"] finite_languages_are_regular[of "{[]}" "{}"] unfolding language_well_defined_def word_well_defined_def by auto
  qed
  have "omega_power_regular_languages {} = {{}}" using omega_power_language_of_empty_language[of "{}"] omega_power_language_of_empty_word_language[of "{[]}"] unfolding omega_power_regular_languages_def reg by simp
  moreover have "eilenberg_limit_regular_languages {} = {{}}" using finite_language_eilenberg_limit_empty[of "{}"] finite_language_eilenberg_limit_empty[of "{[]}"] unfolding eilenberg_limit_regular_languages_def reg by simp
  moreover have "eilenberg_limit_kleene_star_regular_languages {} = {{}}" using omega_power_language_eilenberg_limit_empty_alphabet[of "{}"] omega_power_language_of_empty_language[of "{}"] omega_power_language_eilenberg_limit_empty_alphabet[of "{[]}"] omega_power_language_of_empty_word_language[of "{[]}"] unfolding language_well_defined_def word_well_defined_def eilenberg_limit_kleene_star_regular_languages_def reg by auto
  ultimately show ?thesis by blast
qed

theorem expressive_power_omega_language_classes_singleton_alphabet: "omega_power_regular_languages {a} = {{}, {\<lambda>n . a}} \<and> eilenberg_limit_regular_languages {a} = {{}, {\<lambda>n . a}} \<and> eilenberg_limit_kleene_star_regular_languages {a} = {{}, {\<lambda>n . a}}"
proof -
  have reg: "omega_regular_languages {a} = {{}, {\<lambda>n . a}}" using omega_expressive_power_well_defined_vs_regular[of "{a}", unfolded omega_language_well_defined_singleton_alphabet_iff] by auto
  have sub: "omega_power_regular_languages {a} \<subseteq> {{}, {\<lambda>n . a}}" "eilenberg_limit_regular_languages {a} \<subseteq> {{}, {\<lambda>n . a}}" "eilenberg_limit_kleene_star_regular_languages {a} \<subseteq> {{}, {\<lambda>n . a}}" using omega_power_is_omega_regular[of _ "{a}"] eilenberg_limit_is_omega_regular[of _ "{a}"] eilenberg_limit_kleene_star_is_omega_regular[of _ "{a}"] unfolding omega_power_regular_languages_def eilenberg_limit_regular_languages_def eilenberg_limit_kleene_star_regular_languages_def reg by blast+
  have regular: "{} \<in> regular_languages {a}" "{[a]} \<in> regular_languages {a}" using finite_languages_are_regular[of "{}" "{a}"] finite_languages_are_regular[of "{[a]}" "{a}"] unfolding language_well_defined_def word_well_defined_def by auto
  have empty: "omega_power_language {} = {}" using omega_power_language_of_empty_language[of "{}"] by simp
  have star_empty: "eilenberg_limit (kleene_star_language {}) = {}" using omega_power_language_eilenberg_limit_finite[of "{}", unfolded empty] by blast
  have star_periodic: "eilenberg_limit (kleene_star_language {[a]}) = {\<lambda>n . a}" using omega_power_language_eilenberg_limit_finite[of "{[a]}", unfolded omega_power_singleton_symbol[of a]] by simp
  have "{} \<in> omega_power_regular_languages {a}" "{\<lambda>n . a} \<in> omega_power_regular_languages {a}" "{} \<in> eilenberg_limit_kleene_star_regular_languages {a}" "{\<lambda>n . a} \<in> eilenberg_limit_kleene_star_regular_languages {a}" using regular empty omega_power_singleton_symbol[of a] star_empty star_periodic unfolding omega_power_regular_languages_def eilenberg_limit_kleene_star_regular_languages_def by blast+
  thus ?thesis using sub expressive_power_eilenberg_limit_kleene_star_subset_eilenberg_limit[of "{a}"] by fast
qed

theorem expressive_power_omega_language_classes_card_le_one:
  assumes "card \<Sigma> \<le> 1"
  shows "omega_power_regular_languages \<Sigma> = eilenberg_limit_regular_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> = eilenberg_limit_kleene_star_regular_languages \<Sigma>"
proof -
  consider "card \<Sigma> = 0 \<and> finite \<Sigma>" | "card \<Sigma> = 0 \<and> infinite \<Sigma>" | "card \<Sigma> = 1" using assms by fastforce
  thus ?thesis
  proof cases
    case 1
    hence "\<Sigma> = {}" by force
    thus ?thesis using expressive_power_omega_language_classes_empty_alphabet by metis
  next
    case 2 thus ?thesis using expressive_power_omega_language_classes_infinite_alphabet[of \<Sigma>] by auto
  next
    case 3
    obtain a where "\<Sigma> = {a}" using card_1_singletonE[OF 3] .
    thus ?thesis using expressive_power_omega_language_classes_singleton_alphabet[of a] by simp
  qed
qed




text \<open>Strict inclusion of Eilenberg-limit language classes\<close>
lemma eilenberg_limit_kleene_star_contains_periodic:
  assumes "eilenberg_limit (kleene_star_language L) \<noteq> {}"
  shows "\<exists> word \<in> L . word \<noteq> [] \<and> (\<lambda>n . word ! (n mod length word)) \<in> eilenberg_limit (kleene_star_language L)"
proof -
  obtain omega_word where omega_word: "omega_word \<in> eilenberg_limit (kleene_star_language L)" using assms by blast
  obtain N where N: "0 < N" "pre_omega_word omega_word N \<in> kleene_star_language L" using omega_word unfolding eilenberg_limit_iff by blast
  have nonempty: "pre_omega_word omega_word N \<noteq> []" using N(1) pre_omega_word_length[of omega_word N] by auto
  obtain word where word: "word \<in> L" "word \<noteq> []" using kleene_star_language_nonempty_prefix[OF N(2) nonempty] by blast
  thus ?thesis using omega_power_language_periodic_word[OF word] omega_power_language_subset_eilenberg_limit[of L] by blast
qed

lemma omega_word_a_b_not_periodic:
  assumes "a \<noteq> b" "word \<noteq> []"
  shows "(\<lambda>n . word ! (n mod length word)) \<noteq> omega_word_a_b a b"
proof
  assume assm: "(\<lambda>n . word ! (n mod length word)) = omega_word_a_b a b"
  have "word ! 0 = a" using fun_cong[OF assm, of 0] unfolding omega_word_a_b_def by simp
  moreover have "word ! 0 = b" using fun_cong[OF assm, of "length word"] assms(2) unfolding omega_word_a_b_def by simp
  ultimately show False using assms(1) by simp
qed

lemma language_a_b_star_regular:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "language_a_b_star a b \<in> regular_languages \<Sigma>"
proof -
  have "kleene_star_language {[b]} = range (\<lambda>n . replicate n b)"
  proof
    {
      fix word assume "word \<in> kleene_star_language {[b]}"
      then obtain words where words: "word = concat words" "set words \<subseteq> {[b]}" unfolding kleene_star_language_iff by blast
      have "concat words = replicate (length words) b" using words(2) by (induction words) auto
      hence "word \<in> range (\<lambda>n . replicate n b)" using words(1) by blast
    }
    thus "kleene_star_language {[b]} \<subseteq> range (\<lambda>n . replicate n b)" by blast
    {
      fix word assume "word \<in> range (\<lambda>n . replicate n b)"
      then obtain n where "word = replicate n b" by blast
      hence "word = concat (replicate n [b])" by simp
      hence "word \<in> kleene_star_language {[b]}" unfolding kleene_star_language_iff by fastforce
    }
    thus "range (\<lambda>n . replicate n b) \<subseteq> kleene_star_language {[b]}" by blast
  qed
  moreover have "concatenation_language {[a]} (range (\<lambda>n . replicate n b)) = range (\<lambda>n . a # replicate n b)" unfolding concatenation_language_def by auto
  ultimately have "language_RE (Concatenation (Singleton a) (Kleene_star (Singleton b))) = language_a_b_star a b" unfolding language_a_b_star_def by simp
  moreover have "RE_well_defined (Concatenation (Singleton a) (Kleene_star (Singleton b))) \<Sigma>" using assms unfolding RE_well_defined_def by auto
  ultimately show ?thesis unfolding regular_languages_def by blast
qed

theorem expressive_power_eilenberg_limit_kleene_star_strictly_subset_eilenberg_limit:
  assumes "2 \<le> card \<Sigma>"
  shows "eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subset> eilenberg_limit_regular_languages \<Sigma>"
proof -
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  let ?omega_word = "omega_word_a_b a b"
  have "{?omega_word} \<in> eilenberg_limit_regular_languages \<Sigma>" using eilenberg_limit_language_a_b_star[of a b] language_a_b_star_regular[OF var(1-3)] unfolding eilenberg_limit_regular_languages_def by blast
  moreover have "{?omega_word} \<notin> eilenberg_limit_kleene_star_regular_languages \<Sigma>"
  proof
    assume "{?omega_word} \<in> eilenberg_limit_kleene_star_regular_languages \<Sigma>"
    then obtain K where K: "K \<in> regular_languages \<Sigma>" "eilenberg_limit (kleene_star_language K) = {?omega_word}" unfolding eilenberg_limit_kleene_star_regular_languages_def by blast
    have nonempty: "eilenberg_limit (kleene_star_language K) \<noteq> {}" using K(2) by simp
    obtain word where word: "word \<in> K" "word \<noteq> []" "(\<lambda>n . word ! (n mod length word)) \<in> eilenberg_limit (kleene_star_language K)" using eilenberg_limit_kleene_star_contains_periodic[OF nonempty] by blast
    hence "(\<lambda>n . word ! (n mod length word)) = ?omega_word" using K(2) by blast
    thus False using omega_word_a_b_not_periodic[OF var(4) word(2)] by blast
  qed
  ultimately show ?thesis using expressive_power_eilenberg_limit_kleene_star_subset_eilenberg_limit[of \<Sigma>] by blast
qed




text \<open>Incomparability of omega-power and Eilenberg-limit language classes\<close>
theorem expressive_power_eilenberg_limit_kleene_star_not_subset_omega_power:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subseteq> omega_power_regular_languages \<Sigma>"
proof
  assume assm: "eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subseteq> omega_power_regular_languages \<Sigma>"
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  let ?K = "eilenberg_limit (kleene_star_language (language_a_b_star a b))"
  have "?K \<in> eilenberg_limit_kleene_star_regular_languages \<Sigma>" using language_a_b_star_regular[OF var(1-3)] unfolding eilenberg_limit_kleene_star_regular_languages_def by blast
  hence "?K \<in> omega_power_regular_languages \<Sigma>" using assm by blast
  thus False using eilenberg_limit_kleene_star_language_a_b_star_not_omega_power[OF var(4)] unfolding omega_power_regular_languages_def by blast
qed

corollary expressive_power_eilenberg_limit_not_subset_omega_power:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> eilenberg_limit_regular_languages \<Sigma> \<subseteq> omega_power_regular_languages \<Sigma>"
  using expressive_power_eilenberg_limit_kleene_star_not_subset_omega_power[OF assms] expressive_power_eilenberg_limit_kleene_star_subset_eilenberg_limit[of \<Sigma>] by blast

definition language_double_a_or_b :: "'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a language" where "language_double_a_or_b a b = {[b]} \<union> concatenation_language {[a, a]} (kleene_star_language {[a], [b]})"

proposition language_double_a_or_b_well_defined:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "language_well_defined (language_double_a_or_b a b) \<Sigma>"
  using assms unfolding language_well_defined_def word_well_defined_def language_double_a_or_b_def concatenation_language_def kleene_star_language_iff by fastforce

lemma language_double_a_or_b_regular:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "language_double_a_or_b a b \<in> regular_languages \<Sigma>"
proof -
  have reg1: "{[b]} \<in> regular_languages \<Sigma>" using finite_languages_are_regular[of "{[b]}" \<Sigma>] assms(1,3) unfolding language_well_defined_def word_well_defined_def by auto
  have reg2: "{[a, a]} \<in> regular_languages \<Sigma>" using finite_languages_are_regular[of "{[a, a]}" \<Sigma>] assms(1,2) unfolding language_well_defined_def word_well_defined_def by auto
  have reg3: "{[a], [b]} \<in> regular_languages \<Sigma>" using finite_languages_are_regular[of "{[a], [b]}" \<Sigma>] assms unfolding language_well_defined_def word_well_defined_def by auto
  have reg4: "concatenation_language {[a, a]} (kleene_star_language {[a], [b]}) \<in> regular_languages \<Sigma>" using concatenation_is_regular[OF reg2 kleene_star_is_regular[OF reg3]] by simp
  thus ?thesis using union_is_regular[OF reg1 reg4] unfolding language_double_a_or_b_def by simp
qed

lemma language_double_a_or_b_eventually_b:
  assumes "set w \<subseteq> {a, b}"
  shows "concat_list_omega (a # a # w) (\<lambda>n . b) \<in> omega_power_language (language_double_a_or_b a b)"
proof -
  let ?L = "language_double_a_or_b a b"
  have "concat (map (\<lambda>x . [x]) w) = w" by (induction w) auto
  moreover have "set (map (\<lambda>x . [x]) w) \<subseteq> {[a], [b]}" using assms by auto
  ultimately have "w \<in> kleene_star_language {[a], [b]}" unfolding kleene_star_language_iff by metis
  hence word: "a # a # w \<in> ?L" unfolding language_double_a_or_b_def concatenation_language_def by auto
  have in_lang: "[b] \<in> ?L" unfolding language_double_a_or_b_def by simp
  have "(\<lambda>n . b) \<in> omega_power_language ?L" using omega_power_language_periodic_word[OF in_lang] by simp
  hence "concat_list_omega (a # a # w) (\<lambda>n . b) \<in> concatenation_omega_language ?L (omega_power_language ?L)" using word unfolding concatenation_omega_language_def by blast
  thus ?thesis using omega_power_language_unfold[of ?L] by simp
qed

lemma language_double_a_or_b_no_isolated_as:
  assumes "a \<noteq> b" "omega_word 0 = a" "\<forall> n \<ge> 2 . omega_word n = a \<longrightarrow> omega_word (Suc n) \<noteq> a" "\<forall> n . \<exists> N > n . omega_word N = a"
  shows "omega_word \<notin> omega_power_language (language_double_a_or_b a b)"
proof
  assume "omega_word \<in> omega_power_language (language_double_a_or_b a b)"
  then obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> language_double_a_or_b a b" unfolding omega_power_language_def by blast
  let ?L = "language_double_a_or_b a b"
  have shape: "\<forall> word \<in> ?L . word = [b] \<or> (\<exists> w . word = [a, a] @ w)" unfolding language_double_a_or_b_def concatenation_language_def by blast
  have first: "map omega_word [0..<cut (Suc 0)] \<in> ?L" using cut by metis
  have "map omega_word [0..<cut (Suc 0)] \<noteq> [b]" using assms(1,2) cut by (cases "cut (Suc 0)") auto
  then obtain word where word: "map omega_word [0..<cut (Suc 0)] = [a, a] @ word" using shape[rule_format, OF first] by blast
  hence "length (map omega_word [0..<cut (Suc 0)]) = 2 + length word" by simp
  hence first_len: "2 \<le> cut (Suc 0)" by simp
  {
    fix n
    have lower: "2 \<le> cut (Suc n)"
    proof (induction n)
      case 0 show ?case using first_len .
    next
      case (Suc n) thus ?case using cut(2)[rule_format, of "Suc n"] by auto
    qed
    have part: "map omega_word [cut (Suc n)..<cut (Suc (Suc n))] \<in> ?L" using cut(2)[rule_format, of "Suc n"] by simp
    have block: "map omega_word [cut (Suc n)..<cut (Suc (Suc n))] = [b]"
    proof (rule ccontr)
      assume "map omega_word [cut (Suc n)..<cut (Suc (Suc n))] \<noteq> [b]"
      then obtain word' where word': "map omega_word [cut (Suc n)..<cut (Suc (Suc n))] = [a, a] @ word'" using shape[rule_format, OF part] by blast
      hence "2 \<le> length (map omega_word [cut (Suc n)..<cut (Suc (Suc n))])" by auto
      hence bound: "Suc (cut (Suc n)) < cut (Suc (Suc n))" by simp
      hence "omega_word (cut (Suc n)) = map omega_word [cut (Suc n)..<cut (Suc (Suc n))] ! 0" by simp
      hence first_a: "omega_word (cut (Suc n)) = a" using word' by simp
      have "omega_word (Suc (cut (Suc n))) = map omega_word [cut (Suc n)..<cut (Suc (Suc n))] ! 1" using bound by force
      hence "omega_word (Suc (cut (Suc n))) = a" using word' by simp
      thus False using assms(3)[rule_format, OF lower first_a] by blast
    qed
    hence "length (map omega_word [cut (Suc n)..<cut (Suc (Suc n))]) = 1" by simp
    hence "cut (Suc (Suc n)) - cut (Suc n) = 1" by simp
    hence step: "cut (Suc (Suc n)) = Suc (cut (Suc n))" using cut(2)[rule_format, of "Suc n"] by linarith
    moreover have "omega_word (cut (Suc n)) = b" using block step by auto
    ultimately have "cut (Suc (Suc n)) = Suc (cut (Suc n)) \<and> omega_word (cut (Suc n)) = b" by blast
  }
  hence later: "\<forall> n . cut (Suc (Suc n)) = Suc (cut (Suc n)) \<and> omega_word (cut (Suc n)) = b" by blast
  {
    fix n
    have "cut (Suc n) = cut (Suc 0) + n"
    proof (induction n)
      case 0 show ?case by simp
    next
      case (Suc n) thus ?case using later[rule_format, of n] by simp
    qed
  }
  hence tail: "\<forall> n . omega_word (cut (Suc 0) + n) = b" using later by metis
  obtain N where N: "cut (Suc 0) < N" "omega_word N = a" using assms(4) by blast
  thus False using tail[rule_format, of "N - cut (Suc 0)"] assms(1) by auto
qed

theorem omega_power_double_a_or_b_not_eilenberg_limit:
  assumes "a \<noteq> b"
  shows "\<forall> K . omega_power_language (language_double_a_or_b a b) \<noteq> eilenberg_limit K"
proof -
  {
    fix K assume assm: "omega_power_language (language_double_a_or_b a b) = eilenberg_limit K"
    define next_b where "next_b = (\<lambda>word . SOME m . 0 < m \<and> (a # a # word) @ replicate m b \<in> K)"
    {
      fix word assume sub: "set word \<subseteq> {a, b}"
      let ?word = "a # a # word"
      obtain N where N: "length ?word < N" "pre_omega_word (concat_list_omega ?word (\<lambda>n . b)) N \<in> K" using language_double_a_or_b_eventually_b[OF sub, unfolded assm] unfolding eilenberg_limit_iff by blast
      define m where "m = N - length ?word"
      hence positive: "0 < m" using N(1) by auto
      have "N = length ?word + m" using N(1) unfolding m_def by linarith
      hence "pre_omega_word (concat_list_omega ?word (\<lambda>n . b)) N = ?word @ pre_omega_word (\<lambda>n . b) m" using concat_list_omega_prefix_append[of ?word "\<lambda>n . b" m] by blast
      also have "... = ?word @ replicate m b" using map_replicate_trivial[of b m] unfolding pre_omega_word_def by simp
      finally have "pre_omega_word (concat_list_omega ?word (\<lambda>n . b)) N = ?word @ replicate m b" .
      hence existence: "\<exists> m > 0 . ?word @ replicate m b \<in> K" using N(2) positive by auto
      have "0 < next_b word \<and> (a # a # word) @ replicate (next_b word) b \<in> K" using someI_ex[OF existence] unfolding next_b_def .
    }
    hence next_props: "\<forall> word . set word \<subseteq> {a, b} \<longrightarrow> 0 < next_b word \<and> (a # a # word) @ replicate (next_b word) b \<in> K" by blast
    define word_fun where "word_fun = rec_nat [] (\<lambda>n word . word @ replicate (next_b word) b @ [a])"
    hence word_props: "word_fun 0 = []" "\<forall> n . word_fun (Suc n) = word_fun n @ replicate (next_b (word_fun n)) b @ [a]" by auto
    {
      fix n
      have sub: "set (word_fun n) \<subseteq> {a, b} \<and> n \<le> length (word_fun n)"
      proof (induction n)
        case 0 show ?case using word_props(1) by simp
      next
        case (Suc n) thus ?case using word_props(2)[rule_format, of n] by auto
      qed
      hence "n < length (a # a # word_fun n)" by simp
      hence "set (word_fun n) \<subseteq> {a, b} \<and> n \<le> length (word_fun n) \<and> (\<exists> i . n < length (a # a # word_fun i))" using sub by fast
    }
    hence word_sub: "\<forall> n . set (word_fun n) \<subseteq> {a, b}" "\<forall> n . n \<le> length (word_fun n)" "\<forall> n . \<exists> i . n < length (a # a # word_fun i)" by blast+
    have in_K: "\<forall> n . (a # a # word_fun n) @ replicate (next_b (word_fun n)) b \<in> K" using next_props word_sub(1) by blast
    {
      fix i j assume le: "(i :: nat) \<le> j"
      have "\<exists> word . word_fun j = word_fun i @ word"
      using le proof (induction j)
        case 0 thus ?case by auto
      next
        case (Suc j)
        show ?case
        proof (cases "i \<le> j")
          case True
          obtain word where word: "word_fun j = word_fun i @ word" using Suc.IH[OF True] by blast
          have "word_fun (Suc j) = word_fun i @ (word @ replicate (next_b (word_fun j)) b @ [a])" using word_props(2)[rule_format, of j] unfolding word by simp
          thus ?thesis by blast
        next
          case False
          hence "i = Suc j" using Suc.prems by simp
          thus ?thesis by auto
        qed
      qed
    }
    hence prefixes: "\<forall> i j . i \<le> j \<longrightarrow> (\<exists> word . (a # a # word_fun j) = (a # a # word_fun i) @ word)" by auto
    obtain omega_word where prefix: "\<forall> i . pre_omega_word omega_word (length (a # a # word_fun i)) = a # a # word_fun i" using increasing_word_prefixes_define_omega_word[OF prefixes word_sub(3)] by blast    
    hence nth: "\<forall> i n . n < length (a # a # word_fun i) \<longrightarrow> omega_word n = (a # a # word_fun i) ! n" using pre_omega_word_nth[of _ _ omega_word] by metis
    {
      fix n
      let ?word = "(a # a # word_fun n) @ replicate (next_b (word_fun n)) b"
      have "a # a # word_fun (Suc n) = ?word @ [a]" using word_props(2)[rule_format, of n] by simp
      hence "pre_omega_word omega_word (Suc (length ?word)) = ?word @ [a]" using prefix[rule_format, of "Suc n"] by simp
      hence "pre_omega_word omega_word (length ?word) = ?word" using pre_omega_word_Suc[of omega_word "length ?word"] by force
      moreover have "n < length ?word" using word_sub(2)[rule_format, of n] by simp
      ultimately have pre: "\<exists> N > n . pre_omega_word omega_word N \<in> K" using in_K[rule_format, of n] by auto
      let ?index = "length ?word"
      have equi: "a # a # word_fun (Suc n) = ?word @ [a]" using word_props(2)[rule_format, of n] by simp
      hence bound: "?index < length (a # a # word_fun (Suc n))" by simp
      have val: "omega_word ?index = a" using nth[rule_format, OF bound, unfolded equi] unfolding nth_append by simp
      have "n < ?index" using word_sub(2)[rule_format, of n] by simp
      hence "\<exists> N > n . pre_omega_word omega_word N \<in> K" "\<exists> N > n . omega_word N = a" using val pre by blast+
    }
    hence in_limit: "omega_word \<in> eilenberg_limit K" "\<forall> n . \<exists> N > n . omega_word N = a" unfolding eilenberg_limit_iff by blast+
    have "pre_omega_word omega_word (Suc (Suc 0)) = [a, a]" using prefix[rule_format, of 0] word_props(1) by simp
    hence first_a: "omega_word 0 = a" using pre_omega_word_nth[of 0 "Suc (Suc 0)" omega_word] by simp
    {
      fix n
      have "\<forall> i . Suc i < length (word_fun n) \<longrightarrow> word_fun n ! i = a \<longrightarrow> word_fun n ! (Suc i) \<noteq> a"
      proof (induction n)
        case 0 show ?case using word_props(1) by simp
      next
        case (Suc n)
        let ?word = "word_fun n"
        let ?m = "next_b ?word"
        {
          fix i
          assume assm: "Suc i < length (word_fun (Suc n))" "word_fun (Suc n) ! i = a"
          consider "Suc i < length ?word" | "i < length ?word" "Suc i = length ?word" | "length ?word \<le> i" by linarith
          hence "word_fun (Suc n) ! (Suc i) \<noteq> a"
          proof cases
            case 1
            hence old_a: "?word ! i = a" using assm(2)[unfolded word_props(2)[rule_format, of n]] unfolding nth_append by simp
            show ?thesis using 1 Suc.IH[rule_format, OF 1 old_a] word_props(2)[rule_format, of n] nth_append[of "?word @ replicate ?m b" "[a]" "Suc i"] nth_append[of ?word "replicate ?m b" "Suc i"] by simp
          next
            case 2
            hence "word_fun (Suc n) ! (Suc i) = b" using word_props(2)[rule_format, of n] next_props[rule_format, OF word_sub(1)[rule_format], of n] nth_append[of "?word @ replicate ?m b" "[a]" "Suc i"] nth_append[of ?word "replicate ?m b" "Suc i"] by simp
            thus ?thesis using assms(1) by simp
          next
            case 3
            have "i < length ?word + ?m" using assm(1)[unfolded word_props(2)[rule_format, of n]] by simp
            hence "word_fun (Suc n) ! i = b" using word_props(2)[rule_format, of n] 3 nth_append[of "?word @ replicate ?m b" "[a]" i] nth_append[of ?word "replicate ?m b" i] by simp
            thus ?thesis using assms(1)[folded assm(2)] by simp
          qed
        }
        thus ?case by blast
      qed
    }
    hence no_double_a: "\<forall> n i . Suc i < length (word_fun n) \<longrightarrow> word_fun n ! i = a \<longrightarrow> word_fun n ! (Suc i) \<noteq> a" by blast
    {
      fix n assume bound: "2 \<le> (n :: nat)"
      let ?i = "n - 2"
      let ?j = "Suc (Suc (Suc ?i))"
      have n: "n = Suc (Suc ?i)" using bound by simp
      have len: "Suc ?i < length (word_fun ?j)" using word_sub(2)[rule_format, of ?j] by simp
      hence bound1: "Suc (Suc ?i) < length (a # a # word_fun ?j)" by simp
      have bound2: "Suc (Suc (Suc ?i)) < length (a # a # word_fun ?j)" using len by simp
      have first: "omega_word (Suc (Suc ?i)) = word_fun ?j ! ?i" using nth[rule_format, OF bound1] by simp
      have second: "omega_word (Suc (Suc (Suc ?i))) = word_fun ?j ! (Suc ?i)" using nth[rule_format, OF bound2] by simp
      hence "omega_word n = a \<longrightarrow> omega_word (Suc n) \<noteq> a" using first no_double_a[rule_format, OF len] n by argo
    }
    hence isolated: "\<forall> n \<ge> 2 . omega_word n = a \<longrightarrow> omega_word (Suc n) \<noteq> a" by blast
    have False using in_limit(1)[folded assm] language_double_a_or_b_no_isolated_as[OF assms first_a isolated in_limit(2)] by simp
  }
  thus ?thesis by blast
qed

theorem expressive_power_omega_power_not_subset_eilenberg_limit:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> omega_power_regular_languages \<Sigma> \<subseteq> eilenberg_limit_regular_languages \<Sigma>"
proof
  assume sub: "omega_power_regular_languages \<Sigma> \<subseteq> eilenberg_limit_regular_languages \<Sigma>"
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  have "omega_power_language (language_double_a_or_b a b) \<in> eilenberg_limit_regular_languages \<Sigma>" using sub language_double_a_or_b_regular[OF var(1-3)] unfolding omega_power_regular_languages_def by blast
  thus False using omega_power_double_a_or_b_not_eilenberg_limit[OF var(4)] unfolding eilenberg_limit_regular_languages_def by blast
qed

corollary expressive_power_omega_power_not_subset_eilenberg_limit_kleene_star:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> omega_power_regular_languages \<Sigma> \<subseteq> eilenberg_limit_kleene_star_regular_languages \<Sigma>"
  using expressive_power_omega_power_not_subset_eilenberg_limit[OF assms] expressive_power_eilenberg_limit_kleene_star_subset_eilenberg_limit[of \<Sigma>] by blast




text \<open>Expressive power of omega-language classes generated by regular languages\<close>
theorem expressive_power_omega_language_classes:
  shows "if card \<Sigma> \<le> 1 then omega_power_regular_languages \<Sigma> = eilenberg_limit_regular_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> = eilenberg_limit_kleene_star_regular_languages \<Sigma> else eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subset> eilenberg_limit_regular_languages \<Sigma> \<and> \<not> omega_power_regular_languages \<Sigma> \<subseteq> eilenberg_limit_regular_languages \<Sigma> \<and> \<not> eilenberg_limit_regular_languages \<Sigma> \<subseteq> omega_power_regular_languages \<Sigma> \<and> \<not> omega_power_regular_languages \<Sigma> \<subseteq> eilenberg_limit_kleene_star_regular_languages \<Sigma> \<and> \<not> eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subseteq> omega_power_regular_languages \<Sigma>"
proof (cases "card \<Sigma> \<le> 1")
  case True thus ?thesis using expressive_power_omega_language_classes_card_le_one[OF True] by simp
next
  case False
  hence card: "2 \<le> card \<Sigma>" by simp
  thus ?thesis using expressive_power_eilenberg_limit_kleene_star_strictly_subset_eilenberg_limit[OF card] expressive_power_omega_power_not_subset_eilenberg_limit[OF card] expressive_power_eilenberg_limit_not_subset_omega_power[OF card] expressive_power_omega_power_not_subset_eilenberg_limit_kleene_star[OF card] expressive_power_eilenberg_limit_kleene_star_not_subset_omega_power[OF card] by simp
qed

theorem omega_language_classes_strictly_subset_omega_regular:
  assumes "2 \<le> card \<Sigma>"
  shows "omega_power_regular_languages \<Sigma> \<subset> omega_regular_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> \<subset> omega_regular_languages \<Sigma> \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subset> omega_regular_languages \<Sigma>"
  using omega_language_classes_subset_omega_regular[of \<Sigma>] expressive_power_eilenberg_limit_not_subset_omega_power[OF assms] expressive_power_omega_power_not_subset_eilenberg_limit[OF assms] expressive_power_eilenberg_limit_kleene_star_strictly_subset_eilenberg_limit[OF assms] by blast

theorem expressive_power_omega_language_classes_vs_omega_regular:
  shows "if card \<Sigma> \<le> 1 then omega_power_regular_languages \<Sigma> = omega_regular_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> = omega_regular_languages \<Sigma> \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> = omega_regular_languages \<Sigma> else omega_power_regular_languages \<Sigma> \<subset> omega_regular_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> \<subset> omega_regular_languages \<Sigma> \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subset> omega_regular_languages \<Sigma>"
proof (cases "card \<Sigma> \<le> 1")
  case True thus ?thesis using expressive_power_omega_regular_languages_eilenberg_limits[of \<Sigma>] expressive_power_omega_language_classes_card_le_one[OF True] unfolding eilenberg_limit_regular_languages_def by simp
next
  case False
  hence leq: "2 \<le> card \<Sigma>" by simp
  thus ?thesis using omega_language_classes_strictly_subset_omega_regular[OF leq] by auto
qed




text \<open>Classes of omega-languages generated by well-defined languages\<close>
definition omega_power_well_defined_languages :: "'a alphabet \<Rightarrow> 'a omega_language set" where "omega_power_well_defined_languages \<Sigma> = image omega_power_language {L . language_well_defined L \<Sigma>}"

definition eilenberg_limit_well_defined_languages :: "'a alphabet \<Rightarrow> 'a omega_language set" where "eilenberg_limit_well_defined_languages \<Sigma> = image eilenberg_limit {L . language_well_defined L \<Sigma>}"

definition eilenberg_limit_kleene_star_well_defined_languages :: "'a alphabet \<Rightarrow> 'a omega_language set" where "eilenberg_limit_kleene_star_well_defined_languages \<Sigma> = image (\<lambda>L . eilenberg_limit (kleene_star_language L)) {L . language_well_defined L \<Sigma>}"

proposition omega_well_defined_language_classes_subset_well_defined: "omega_power_well_defined_languages \<Sigma> \<subseteq> {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_well_defined_languages \<Sigma> \<subseteq> {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subseteq> {L . omega_language_well_defined L \<Sigma>}"
  using omega_power_language_well_defined[of _ \<Sigma>] eilenberg_limit_well_defined[of _ \<Sigma>] eilenberg_limit_well_defined[OF kleene_star_language_well_defined[of _ \<Sigma>]] unfolding omega_power_well_defined_languages_def eilenberg_limit_well_defined_languages_def eilenberg_limit_kleene_star_well_defined_languages_def by blast

corollary omega_power_well_defined_languages_well_defined:
  assumes "L \<in> omega_power_well_defined_languages \<Sigma>"
  shows "omega_language_well_defined L \<Sigma>"
  using assms omega_well_defined_language_classes_subset_well_defined[of \<Sigma>] by blast

corollary eilenberg_limit_well_defined_languages_well_defined:
  assumes "L \<in> eilenberg_limit_well_defined_languages \<Sigma>"
  shows "omega_language_well_defined L \<Sigma>"
  using assms omega_well_defined_language_classes_subset_well_defined[of \<Sigma>] by blast

corollary eilenberg_limit_kleene_star_well_defined_languages_well_defined:
  assumes "L \<in> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
  shows "omega_language_well_defined L \<Sigma>"
  using assms omega_well_defined_language_classes_subset_well_defined[of \<Sigma>] by blast

proposition omega_regular_language_classes_subset_well_defined_classes: "omega_power_regular_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> \<subseteq> eilenberg_limit_well_defined_languages \<Sigma> \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subseteq> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
  using regular_languages_well_defined[of _ \<Sigma>] unfolding omega_power_regular_languages_def eilenberg_limit_regular_languages_def eilenberg_limit_kleene_star_regular_languages_def omega_power_well_defined_languages_def eilenberg_limit_well_defined_languages_def eilenberg_limit_kleene_star_well_defined_languages_def by blast

theorem expressive_power_regular_vs_well_defined_classes_card_le_one:
  assumes "card \<Sigma> \<le> 1"
  shows "omega_power_regular_languages \<Sigma> = omega_power_well_defined_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> = eilenberg_limit_well_defined_languages \<Sigma> \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> = eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
  using omega_regular_language_classes_subset_well_defined_classes[of \<Sigma>] omega_well_defined_language_classes_subset_well_defined[of \<Sigma>] expressive_power_omega_language_classes_vs_omega_regular[of \<Sigma>] omega_expressive_power_well_defined_vs_regular[of \<Sigma>] assms by force

corollary expressive_power_well_defined_classes_card_le_one:
  assumes "card \<Sigma> \<le> 1"
  shows "omega_power_well_defined_languages \<Sigma> = {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_well_defined_languages \<Sigma> = {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> = {L . omega_language_well_defined L \<Sigma>}"
  using expressive_power_regular_vs_well_defined_classes_card_le_one[OF assms] expressive_power_omega_language_classes_vs_omega_regular[of \<Sigma>] omega_expressive_power_well_defined_vs_regular[of \<Sigma>] assms by auto




text \<open>Expressive power of omega-language classes generated by well-defined languages\<close>
theorem expressive_power_eilenberg_limit_kleene_star_well_defined_subset_eilenberg_limit_well_defined: "eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subseteq> eilenberg_limit_well_defined_languages \<Sigma>"
  using kleene_star_language_well_defined[of _ \<Sigma>] unfolding eilenberg_limit_kleene_star_well_defined_languages_def eilenberg_limit_well_defined_languages_def by blast

theorem expressive_power_eilenberg_limit_kleene_star_well_defined_strictly_subset_eilenberg_limit_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subset> eilenberg_limit_well_defined_languages \<Sigma>"
proof -
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  let ?omega_word = "omega_word_a_b a b"
  have "{?omega_word} \<in> eilenberg_limit_well_defined_languages \<Sigma>" using eilenberg_limit_language_a_b_star[of a b] regular_languages_well_defined[OF language_a_b_star_regular[OF var(1-3)]] unfolding eilenberg_limit_well_defined_languages_def by blast
  moreover have "{?omega_word} \<notin> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
  proof
    assume "{?omega_word} \<in> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
    then obtain K where K: "language_well_defined K \<Sigma>" "eilenberg_limit (kleene_star_language K) = {?omega_word}" unfolding eilenberg_limit_kleene_star_well_defined_languages_def by blast
    obtain word where word: "word \<in> K" "word \<noteq> []" "(\<lambda>n . word ! (n mod length word)) \<in> eilenberg_limit (kleene_star_language K)" using eilenberg_limit_kleene_star_contains_periodic[of K] K(2) by blast
    hence "(\<lambda>n . word ! (n mod length word)) = ?omega_word" using K(2) by blast
    thus False using omega_word_a_b_not_periodic[OF var(4) word(2)] by blast
  qed
  ultimately show ?thesis using expressive_power_eilenberg_limit_kleene_star_well_defined_subset_eilenberg_limit_well_defined[of \<Sigma>] by blast
qed

theorem expressive_power_eilenberg_limit_kleene_star_well_defined_not_subset_omega_power_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma>"
proof
  assume sub: "eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma>"
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  let ?K = "eilenberg_limit (kleene_star_language (language_a_b_star a b))"
  have "?K \<in> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>" using language_a_b_star_well_defined[OF var(1-3)] unfolding eilenberg_limit_kleene_star_well_defined_languages_def by blast
  hence "?K \<in> omega_power_well_defined_languages \<Sigma>" using sub by blast
  thus False using eilenberg_limit_kleene_star_language_a_b_star_not_omega_power[OF var(4)] unfolding omega_power_well_defined_languages_def by blast
qed

corollary expressive_power_eilenberg_limit_well_defined_not_subset_omega_power_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> eilenberg_limit_well_defined_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma>"
  using expressive_power_eilenberg_limit_kleene_star_well_defined_not_subset_omega_power_well_defined[OF assms] expressive_power_eilenberg_limit_kleene_star_well_defined_subset_eilenberg_limit_well_defined[of \<Sigma>] by blast

theorem expressive_power_omega_power_well_defined_not_subset_eilenberg_limit_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> omega_power_well_defined_languages \<Sigma> \<subseteq> eilenberg_limit_well_defined_languages \<Sigma>"
proof
  assume assm: "omega_power_well_defined_languages \<Sigma> \<subseteq> eilenberg_limit_well_defined_languages \<Sigma>"
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  show False using omega_power_double_a_or_b_not_eilenberg_limit[OF var(4)] assm language_double_a_or_b_well_defined[OF var(1-3)] unfolding omega_power_well_defined_languages_def eilenberg_limit_well_defined_languages_def by blast
qed

corollary expressive_power_omega_power_well_defined_not_subset_eilenberg_limit_kleene_star_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> omega_power_well_defined_languages \<Sigma> \<subseteq> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
  using expressive_power_omega_power_well_defined_not_subset_eilenberg_limit_well_defined[OF assms] expressive_power_eilenberg_limit_kleene_star_well_defined_subset_eilenberg_limit_well_defined[of \<Sigma>] by blast

theorem expressive_power_omega_well_defined_language_classes:
  shows "if card \<Sigma> \<le> 1 then omega_power_well_defined_languages \<Sigma> = eilenberg_limit_well_defined_languages \<Sigma> \<and> eilenberg_limit_well_defined_languages \<Sigma> = eilenberg_limit_kleene_star_well_defined_languages \<Sigma> else eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subset> eilenberg_limit_well_defined_languages \<Sigma> \<and> \<not> omega_power_well_defined_languages \<Sigma> \<subseteq> eilenberg_limit_well_defined_languages \<Sigma> \<and> \<not> eilenberg_limit_well_defined_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma> \<and> \<not> omega_power_well_defined_languages \<Sigma> \<subseteq> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<and> \<not> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma>"
proof (cases "card \<Sigma> \<le> 1")
  case True thus ?thesis using expressive_power_well_defined_classes_card_le_one[OF True] by simp
next
  case False
  hence card: "2 \<le> card \<Sigma>" by simp
  thus ?thesis using expressive_power_eilenberg_limit_kleene_star_well_defined_strictly_subset_eilenberg_limit_well_defined[OF card] expressive_power_omega_power_well_defined_not_subset_eilenberg_limit_well_defined[OF card] expressive_power_eilenberg_limit_well_defined_not_subset_omega_power_well_defined[OF card] expressive_power_omega_power_well_defined_not_subset_eilenberg_limit_kleene_star_well_defined[OF card] expressive_power_eilenberg_limit_kleene_star_well_defined_not_subset_omega_power_well_defined[OF card] by simp
qed




text \<open>Non-omega-regular languages generated by well-defined languages\<close>
definition pow2_length_a_b_language :: "'a symbol \<Rightarrow> 'a symbol \<Rightarrow> 'a language" where "pow2_length_a_b_language a b = concatenation_language (pow2_length_language a) {[b]}"

proposition pow2_length_a_b_language_well_defined:
  assumes "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>"
  shows "language_well_defined (pow2_length_a_b_language a b) \<Sigma>"
  using concatenation_language_well_defined[OF pow2_length_language_well_defined[OF assms(1,2)], of "{[b]}" \<Sigma>] assms unfolding pow2_length_a_b_language_def language_well_defined_def word_well_defined_def by auto

lemma pow2_length_a_b_language_iff: "word \<in> pow2_length_a_b_language a b \<longleftrightarrow> (\<exists> k . word = replicate (2^k) a @ [b])"
  unfolding pow2_length_a_b_language_def pow2_length_language_def concatenation_language_def by auto

lemma omega_power_pow2_length_a_b_first_b:
  assumes "a \<noteq> b" "omega_word \<in> omega_power_language (pow2_length_a_b_language a b)" "\<forall> i < m . omega_word i = a" "omega_word m = b"
  shows "\<exists> k . m = 2^k"
proof -
  obtain cut where cut: "cut 0 = 0" "\<forall> n . cut n < cut (Suc n) \<and> map omega_word [cut n..<cut (Suc n)] \<in> pow2_length_a_b_language a b" using assms(2) unfolding omega_power_language_def by blast
  obtain k where first: "map omega_word [0..<cut (Suc 0)] = replicate (2^k) a @ [b]" using cut(2)[rule_format, of 0, unfolded cut(1) pow2_length_a_b_language_iff] by blast
  have len: "cut (Suc 0) = Suc (2^k)" using arg_cong[OF first, of length] by simp
  have b: "omega_word (2^k) = b" using first[unfolded len] by auto
  {
    fix i :: nat assume i: "i < 2^k"
    hence length: "i < length [0..<Suc (2 ^ k)]" "0 + i < Suc (2 ^ k)" by auto
    have "omega_word i = map omega_word [0..<Suc (2^k)] ! i" using nth_map[OF length(1), of omega_word, unfolded nth_upt[OF length(2)]] by simp
    hence "omega_word i = (replicate (2^k) a @ [b]) ! i" using first[unfolded len] by simp
    hence "omega_word i = a" using i nth_append[of "replicate (2^k) a" "[b]" i] by simp
  }
  hence a: "\<forall> i < 2^k . omega_word i = a" by blast
  have "m = 2^k"
  proof (rule ccontr)
    assume "m \<noteq> 2^k"
    hence "m < 2^k \<or> 2^k < m" by auto
    thus False using assms(1,3,4) a b by blast
  qed
  thus ?thesis by blast
qed

theorem omega_power_pow2_length_a_b_not_omega_regular:
  assumes "a \<noteq> b"
  shows "omega_power_language (pow2_length_a_b_language a b) \<notin> omega_regular_languages \<Sigma>"
proof
  assume reg: "omega_power_language (pow2_length_a_b_language a b) \<in> omega_regular_languages \<Sigma>"
  obtain \<A> :: "(nat, 'a) automaton" where A: "automaton_well_defined \<A>" "alphabet \<A> = \<Sigma>" "omega_language_auto \<A> = omega_power_language (pow2_length_a_b_language a b)" using reg expressive_power_omega_regular_languages_automata[OF infinite_UNIV_nat, of \<Sigma>] by blast
  define c where "c = card (states \<A>)"
  let ?tail = "\<lambda>n . [a, b] ! (n mod length [a,b])"
  let ?omega_word = "concat_list_omega (replicate (2^(Suc c)) a @ [b]) ?tail"
  have first: "replicate (2^(Suc c)) a @ [b] \<in> pow2_length_a_b_language a b" unfolding pow2_length_a_b_language_iff by blast
  have "[a, b] = replicate (2 ^ 0) a @ [b]" by simp
  hence second: "[a, b] \<in> pow2_length_a_b_language a b" using pow2_length_a_b_language_iff[of "[a, b]" a b] by blast
  have tail: "?tail \<in> omega_power_language (pow2_length_a_b_language a b)" using omega_power_language_periodic_word[OF second] by blast
  have omega: "?omega_word \<in> omega_power_language (pow2_length_a_b_language a b)" using first tail omega_power_language_unfold[of "pow2_length_a_b_language a b"] unfolding concatenation_omega_language_def by blast
  have prefix: "\<forall> n < 2^(Suc c) . ?omega_word n = a" using nth_append[of "replicate (2^(Suc c)) a" "[b]"] unfolding concat_list_omega_def by simp
  have at_m: "?omega_word (2^(Suc c)) = b" using nth_append_length[of "replicate (2^(Suc c)) a" b "[]"] unfolding concat_list_omega_def by simp
  obtain omega_run where run: "omega_run_accepting omega_run \<A> ?omega_word" using omega A(3) unfolding omega_language_auto_def by blast
  have finite_states: "finite (states \<A>)" using A(1) unfolding automaton_well_defined_def by blast
  have trans: "\<forall> n . (omega_run n, ?omega_word n, omega_run (Suc n)) \<in> transitions \<A>" using run unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
  have "\<forall> n . omega_run n \<in> states \<A>" using transition_components_well_defined[OF A(1) trans[rule_format]] by blast
  hence im: "image omega_run {..<Suc c} \<subseteq> states \<A>" by blast
  have "\<not> inj_on omega_run {..<Suc c}" using card_image[of omega_run "{..<Suc c}"] card_mono[OF finite_states im, folded c_def] by force
  then obtain i j where ij: "i < Suc c" "j < Suc c" "i \<noteq> j" "omega_run i = omega_run j" unfolding inj_on_def by blast
  then obtain p q where pq: "p < q" "q < Suc c" "omega_run p = omega_run q" using less_linear[of i j] by presburger
  define d where "d = q - p"
  let ?pumped = "pump_omega_sequence_once ?omega_word p q"
  have d_pos: "0 < d" using pq(1) unfolding d_def by auto
  have q_lt_m: "q < 2^(Suc c)" using pq(2) less_exp[of "Suc c"] by auto
  hence d_lt_m: "d < 2^(Suc c)" unfolding d_def by force
  {
    fix n assume n: "n < 2^(Suc c) + d"
    consider "n < p" | "p \<le> n \<and> n < q + d" | "q + d \<le> n" by linarith
    hence "?pumped n = a"
    proof cases
      case 1
      hence less: "n < 2^(Suc c)" using pq(1) q_lt_m by linarith
      show ?thesis using prefix[rule_format, OF less] 1 unfolding pump_omega_sequence_once_def by simp
    next
      case 2
      have less: "p + ((n - p) mod d) < 2^(Suc c)" using mod_less_divisor[OF d_pos, of "n - p"] pq(1) q_lt_m unfolding d_def by linarith
      show ?thesis using prefix[rule_format, OF less] 2 unfolding pump_omega_sequence_once_def d_def by auto
    next
      case 3
      hence less: "n - d < 2^(Suc c)" using n by simp
      have "\<not> n < p" "\<not> n < q + (q - p)" using 3 pq(1) unfolding d_def by linarith+
      hence "?pumped n = ?omega_word (n - d)" unfolding pump_omega_sequence_once_def d_def by presburger
      thus ?thesis using prefix[rule_format, OF less] by presburger
    qed
  }
  hence pumped_prefix: "\<forall> n < 2^(Suc c) + d . ?pumped n = a" by blast
  have pumped_b: "?pumped (2^(Suc c) + d) = b" using at_m q_lt_m unfolding pump_omega_sequence_once_def d_def by force
  obtain k where "2^(Suc c) + d = 2^k" using omega_power_pow2_length_a_b_first_b[OF assms omega_accepting_run_pumping[OF run pq(1,3), unfolded A(3)] pumped_prefix pumped_b] by blast
  thus False using pow2_gap_not_pow2[OF d_pos d_lt_m] by blast
qed

lemma pow2_length_a_b_language_prefix_free_property:
  assumes "a \<noteq> b"
  shows "prefix_free_language (pow2_length_a_b_language a b)"
proof -
  {
    fix word word' assume w: "word \<in> pow2_length_a_b_language a b" "word' \<in> pow2_length_a_b_language a b" "\<exists> rest . word' = word @ rest"
    obtain k l where word: "word = replicate (2^k) a @ [b]" "word' = replicate (2^l) a @ [b]" using w(1,2) unfolding pow2_length_a_b_language_iff by blast
    obtain rest where rest: "word' = word @ rest" using w(3) by blast
    have "length (replicate (2^k) a @ [b]) \<le> length (replicate (2^l) a @ [b])" using arg_cong[OF rest[unfolded word], of length] by simp
    hence le: "(2^k :: nat) \<le> 2^l" by simp
    have "(2^k :: nat) = 2^l"
    proof (rule ccontr)
      assume "(2^k :: nat) \<noteq> 2^l"
      hence less: "(2^k :: nat) < 2^l" using le by linarith
      have equi: "word' = replicate (2^k) a @ (b # rest)" using rest[unfolded word(1)] by simp
      show False using nth_append_length[of "replicate (2^k) a" b rest, folded equi] less nth_append[of "replicate (2^l) a" "[b]" "2^k", folded word(2)] assms(1) by simp
    qed
    hence "word = word'" unfolding word by simp
  }
  thus ?thesis unfolding prefix_free_language_def by blast
qed




text \<open>Comparison of regular-generated and well-defined-generated omega-language classes\<close>
theorem expressive_power_omega_well_defined_classes_not_subset_omega_regular:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> omega_power_well_defined_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma> \<and> \<not> eilenberg_limit_well_defined_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma> \<and> \<not> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma>"
proof -
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  have "omega_power_language (pow2_length_a_b_language a b) \<in> omega_power_well_defined_languages \<Sigma>" using pow2_length_a_b_language_well_defined[OF var(1-3)] unfolding omega_power_well_defined_languages_def by blast
  moreover have "omega_power_language (pow2_length_a_b_language a b) \<in> eilenberg_limit_well_defined_languages \<Sigma>" using kleene_star_language_well_defined[OF pow2_length_a_b_language_well_defined[OF var(1-3)]] omega_power_eilenberg_limit_prefix_free[OF pow2_length_a_b_language_prefix_free_property[OF var(4)]] unfolding eilenberg_limit_well_defined_languages_def by blast
  moreover have "omega_power_language (pow2_length_a_b_language a b) \<in> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>" using pow2_length_a_b_language_well_defined[OF var(1-3)] omega_power_eilenberg_limit_prefix_free[OF pow2_length_a_b_language_prefix_free_property[OF var(4)]] unfolding eilenberg_limit_kleene_star_well_defined_languages_def by blast
  ultimately show ?thesis using omega_power_pow2_length_a_b_not_omega_regular[OF var(4)] by blast
qed

theorem expressive_power_omega_power_regular_strictly_subset_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "omega_power_regular_languages \<Sigma> \<subset> omega_power_well_defined_languages \<Sigma>"
  using omega_regular_language_classes_subset_well_defined_classes[of \<Sigma>] omega_language_classes_subset_omega_regular[of \<Sigma>] expressive_power_omega_well_defined_classes_not_subset_omega_regular[OF assms] by blast

theorem expressive_power_eilenberg_limit_regular_strictly_subset_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "eilenberg_limit_regular_languages \<Sigma> \<subset> eilenberg_limit_well_defined_languages \<Sigma>"
  using omega_regular_language_classes_subset_well_defined_classes[of \<Sigma>] omega_language_classes_subset_omega_regular[of \<Sigma>] expressive_power_omega_well_defined_classes_not_subset_omega_regular[OF assms] by blast

theorem expressive_power_eilenberg_limit_kleene_star_regular_strictly_subset_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subset> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
  using omega_regular_language_classes_subset_well_defined_classes[of \<Sigma>] omega_language_classes_subset_omega_regular[of \<Sigma>] expressive_power_omega_well_defined_classes_not_subset_omega_regular[OF assms] by blast

theorem expressive_power_regular_vs_well_defined_classes:
  shows "if card \<Sigma> \<le> 1 then omega_power_regular_languages \<Sigma> = omega_power_well_defined_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> = eilenberg_limit_well_defined_languages \<Sigma> \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> = eilenberg_limit_kleene_star_well_defined_languages \<Sigma> else omega_power_regular_languages \<Sigma> \<subset> omega_power_well_defined_languages \<Sigma> \<and> eilenberg_limit_regular_languages \<Sigma> \<subset> eilenberg_limit_well_defined_languages \<Sigma> \<and> eilenberg_limit_kleene_star_regular_languages \<Sigma> \<subset> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
proof (cases "card \<Sigma> \<le> 1")
  case True thus ?thesis using expressive_power_regular_vs_well_defined_classes_card_le_one[OF True] by simp
next
  case False
  hence card: "2 \<le> card \<Sigma>" by simp
  thus ?thesis using expressive_power_omega_power_regular_strictly_subset_well_defined[OF card] expressive_power_eilenberg_limit_regular_strictly_subset_well_defined[OF card] expressive_power_eilenberg_limit_kleene_star_regular_strictly_subset_well_defined[OF card] by simp
qed




text \<open>Comparison with omega-regular and all well-defined omega-languages\<close>
theorem expressive_power_omega_regular_not_subset_eilenberg_limit_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> omega_regular_languages \<Sigma> \<subseteq> eilenberg_limit_well_defined_languages \<Sigma>"
proof
  assume sub: "omega_regular_languages \<Sigma> \<subseteq> eilenberg_limit_well_defined_languages \<Sigma>"
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  have "omega_power_language (language_double_a_or_b a b) \<in> eilenberg_limit_well_defined_languages \<Sigma>" using sub omega_power_is_omega_regular[OF language_double_a_or_b_regular[OF var(1-3)]] by blast
  thus False using omega_power_double_a_or_b_not_eilenberg_limit[OF var(4)] unfolding eilenberg_limit_well_defined_languages_def by blast
qed

theorem expressive_power_omega_regular_not_subset_omega_power_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> omega_regular_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma>"
proof
  assume assm: "omega_regular_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma>"
  obtain a b where var: "finite \<Sigma>" "a \<in> \<Sigma>" "b \<in> \<Sigma>" "a \<noteq> b" using alphabet_card_ge_two_obtain_symbols[OF assms(1)] .
  have "eilenberg_limit (kleene_star_language (language_a_b_star a b)) \<in> omega_power_well_defined_languages \<Sigma>" using assm eilenberg_limit_kleene_star_is_omega_regular[OF language_a_b_star_regular[OF var(1-3)]] by blast
  thus False using eilenberg_limit_kleene_star_language_a_b_star_not_omega_power[OF var(4)] unfolding omega_power_well_defined_languages_def by blast
qed

corollary expressive_power_omega_regular_not_subset_eilenberg_limit_kleene_star_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "\<not> omega_regular_languages \<Sigma> \<subseteq> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
  using expressive_power_omega_regular_not_subset_eilenberg_limit_well_defined[OF assms] expressive_power_eilenberg_limit_kleene_star_well_defined_subset_eilenberg_limit_well_defined[of \<Sigma>] by blast

theorem expressive_power_omega_well_defined_classes_vs_omega_regular:
  shows "if card \<Sigma> \<le> 1 then omega_power_well_defined_languages \<Sigma> = omega_regular_languages \<Sigma> \<and> eilenberg_limit_well_defined_languages \<Sigma> = omega_regular_languages \<Sigma> \<and> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> = omega_regular_languages \<Sigma> else \<not> omega_power_well_defined_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma> \<and> \<not> omega_regular_languages \<Sigma> \<subseteq> omega_power_well_defined_languages \<Sigma> \<and> \<not> eilenberg_limit_well_defined_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma> \<and> \<not> omega_regular_languages \<Sigma> \<subseteq> eilenberg_limit_well_defined_languages \<Sigma> \<and> \<not> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subseteq> omega_regular_languages \<Sigma> \<and> \<not> omega_regular_languages \<Sigma> \<subseteq> eilenberg_limit_kleene_star_well_defined_languages \<Sigma>"
proof (cases "card \<Sigma> \<le> 1")
  case True thus ?thesis using expressive_power_well_defined_classes_card_le_one[OF True] omega_expressive_power_well_defined_vs_regular[of \<Sigma>] by simp
next
  case False
  hence card: "2 \<le> card \<Sigma>" by simp
  thus ?thesis using expressive_power_omega_well_defined_classes_not_subset_omega_regular[OF card] expressive_power_omega_regular_not_subset_omega_power_well_defined[OF card] expressive_power_omega_regular_not_subset_eilenberg_limit_well_defined[OF card] expressive_power_omega_regular_not_subset_eilenberg_limit_kleene_star_well_defined[OF card] by simp
qed

theorem omega_well_defined_language_classes_strictly_subset_well_defined:
  assumes "2 \<le> card \<Sigma>"
  shows "omega_power_well_defined_languages \<Sigma> \<subset> {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_well_defined_languages \<Sigma> \<subset> {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subset> {L . omega_language_well_defined L \<Sigma>}"
  using omega_well_defined_language_classes_subset_well_defined[of \<Sigma>] expressive_power_omega_power_well_defined_not_subset_eilenberg_limit_well_defined[OF assms] expressive_power_eilenberg_limit_well_defined_not_subset_omega_power_well_defined[OF assms] expressive_power_eilenberg_limit_kleene_star_well_defined_strictly_subset_eilenberg_limit_well_defined[OF assms] by blast

theorem expressive_power_omega_well_defined_classes_vs_well_defined:
  shows "if card \<Sigma> \<le> 1 then omega_power_well_defined_languages \<Sigma> = {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_well_defined_languages \<Sigma> = {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> = {L . omega_language_well_defined L \<Sigma>} else omega_power_well_defined_languages \<Sigma> \<subset> {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_well_defined_languages \<Sigma> \<subset> {L . omega_language_well_defined L \<Sigma>} \<and> eilenberg_limit_kleene_star_well_defined_languages \<Sigma> \<subset> {L . omega_language_well_defined L \<Sigma>}"
proof (cases "card \<Sigma> \<le> 1")
  case True thus ?thesis using expressive_power_well_defined_classes_card_le_one[OF True] by simp
next
  case False
  hence card: "2 \<le> card \<Sigma>" by simp
  thus ?thesis using omega_well_defined_language_classes_strictly_subset_well_defined[OF card] by simp
qed

end