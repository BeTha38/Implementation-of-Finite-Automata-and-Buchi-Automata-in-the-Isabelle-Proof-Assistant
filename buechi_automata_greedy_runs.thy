theory buechi_automata_greedy_runs

imports buechi_automata_concatenation_and_omega_power

begin

text \<open>Author: Benno Thalmann, last update: 3.12.2026\<close>

fun acceptance_sum :: "('s, 'a) automaton \<Rightarrow> 's run \<Rightarrow> nat" where
  "acceptance_sum \<A> [] = 0" |
  "acceptance_sum \<A> (s # run) = (if s \<in> accepting_states \<A> then (2 ^ length run + acceptance_sum \<A> run) else acceptance_sum \<A> run)"

proposition acceptance_sum_bounded: "acceptance_sum \<A> run \<le> 2 ^ (length run) - 1"
  by (induction run) auto

proposition acceptance_sum_snoc: "acceptance_sum \<A> (run @ [s]) = 2 * acceptance_sum \<A> run + acceptance_sum \<A> [s]"
  by (induction run) auto

lemma acceptance_sum_last_equal:
  assumes "2 * acceptance_sum \<A> run1 + acceptance_sum \<A> [s1] = 2 * acceptance_sum \<A> run2 + acceptance_sum \<A> [s2]"
  shows "acceptance_sum \<A> run1 = acceptance_sum \<A> run2 \<and> acceptance_sum \<A> [s1] = acceptance_sum \<A> [s2]"
proof -
  have "acceptance_sum \<A> [s1] = acceptance_sum \<A> [s2]" using arg_cong[OF assms, of "\<lambda>n. n mod 2"] by auto
  thus ?thesis using assms by simp
qed

lemma acceptance_sum_less_implies_first_difference:
  assumes "length run1 = length run2" "acceptance_sum \<A> run1 < acceptance_sum \<A> run2"
  shows "\<exists> k < length run1 . run1 ! k \<notin> accepting_states \<A> \<and> run2 ! k \<in> accepting_states \<A> \<and> (\<forall> l < k . run1 ! l \<in> accepting_states \<A> \<longleftrightarrow> run2 ! l \<in> accepting_states \<A>)"
using assms proof (induction run1 arbitrary: run2)
  case Nil thus ?case by simp
next
  case (Cons s1 run1)
  obtain s2 run2' where run2: "run2 = s2 # run2'" using Cons.prems(1) by (cases run2) auto
  have len: "length run1 = length run2'" using Cons.prems(1)[unfolded run2] by simp
  show ?case
  proof (cases "s1 \<notin> accepting_states \<A> \<and> s2 \<in> accepting_states \<A>")
    case True thus ?thesis unfolding run2 by auto
  next
    case False
    have same: "s1 \<in> accepting_states \<A> \<longleftrightarrow> s2 \<in> accepting_states \<A>"
    proof (rule ccontr)
      assume "(s1 \<in> accepting_states \<A>) \<noteq> (s2 \<in> accepting_states \<A>)"
      hence props: "s1 \<in> accepting_states \<A> \<and> s2 \<notin> accepting_states \<A>" using False by blast
      have "acceptance_sum \<A> run2' \<le> 2 ^ length run1 - 1" using acceptance_sum_bounded[of \<A> run2'] unfolding len by simp
      thus False using Cons.prems(2)[unfolded run2] props by force
    qed
    hence gt: "acceptance_sum \<A> run1 < acceptance_sum \<A> run2'" using Cons.prems(2)[unfolded run2] len by auto
    obtain k where k: "k < length run1" "run1 ! k \<notin> accepting_states \<A>" "run2' ! k \<in> accepting_states \<A>" "\<forall> l < k . run1 ! l \<in> accepting_states \<A> \<longleftrightarrow> run2' ! l \<in> accepting_states \<A>" using Cons.IH[OF len gt] by blast
    have "l < Suc k \<longrightarrow> ((s1 # run1) ! l \<in> accepting_states \<A> \<longleftrightarrow> (s2 # run2') ! l \<in> accepting_states \<A>)" for l using same k(4) by (cases l) auto
    thus ?thesis using run2 k(1-3) exI[of _ "Suc k"] by force
  qed
qed




section \<open>Greedy runs\<close>
definition greedy_run :: "'s run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a word \<Rightarrow> bool" where "greedy_run run \<A> word = (run_well_defined run \<A> word \<and> (\<nexists> run' . run_well_defined run' \<A> word \<and> last run' = last run \<and> acceptance_sum \<A> run < acceptance_sum \<A> run'))"

proposition greedy_run_snoc:
  assumes "greedy_run (run @ [s]) \<A> (word @ [a])"
  shows "greedy_run run \<A> word"
proof (rule ccontr)
  have prun: "pseudo_run_well_defined (run @ [s]) \<A> (initial_state \<A>) (word @ [a])" using assms unfolding greedy_run_def run_well_defined_def by blast
  have props: "run_well_defined run \<A> word" "(last run, a, s) \<in> transitions \<A>" using prun_well_defined_snoc[OF prun] unfolding run_well_defined_def by blast+
  assume "\<not> greedy_run run \<A> word"
  then obtain run' where run': "pseudo_run_well_defined run' \<A> (initial_state \<A>) word" "last run' = last run" "acceptance_sum \<A> run < acceptance_sum \<A> run'" using props(1) unfolding greedy_run_def run_well_defined_def by blast
  have "acceptance_sum \<A> (run @ [s]) < acceptance_sum \<A> (run' @ [s])" using run'(3) unfolding acceptance_sum_snoc by auto
  thus False using assms prun_well_defined_induction_snoc[OF run'(1) props(2)[folded run'(2)], folded run_well_defined_def] unfolding greedy_run_def by force
qed

lemma greedy_run_extension_max:
  assumes "run_well_defined run \<A> word" "(last run, a, s) \<in> transitions \<A>" "\<forall> run' . run_well_defined run' \<A> word \<and> (last run', a, s) \<in> transitions \<A> \<longrightarrow> acceptance_sum \<A> run' \<le> acceptance_sum \<A> run"
  shows "greedy_run (run @ [s]) \<A> (word @ [a])"
proof -
  {
    fix run' assume assm: "pseudo_run_well_defined run' \<A> (initial_state \<A>) (word @ [a])" "last run' = s"
    have "run' \<noteq> []" using assm(1) unfolding pseudo_run_well_defined_def by auto
    hence equi: "run' = butlast run' @ [s]" using assm(2) by auto
    hence prem: "pseudo_run_well_defined (butlast run' @ [s]) \<A> (initial_state \<A>) (word @ [a])" using assm(1) by simp
    have "acceptance_sum \<A> (butlast run' @ [s]) \<le> acceptance_sum \<A> (run @ [s])" using assms(3)[rule_format, OF prun_well_defined_snoc[OF prem, folded run_well_defined_def]] unfolding acceptance_sum_snoc by simp
    hence "acceptance_sum \<A> run' \<le> acceptance_sum \<A> (run @ [s])" using equi by simp
  }
  thus ?thesis using prun_well_defined_induction_snoc[OF assms(1)[unfolded run_well_defined_def] assms(2)] unfolding greedy_run_def run_well_defined_def by force
qed

lemma greedy_run_take:
  assumes "greedy_run run \<A> word"
  shows "greedy_run (take (Suc m) run) \<A> (take m word)"
using assms proof (induction word arbitrary: run m rule: rev_induct)
  case Nil
  have "length run = Suc 0" using Nil.prems unfolding greedy_run_def run_well_defined_def pseudo_run_well_defined_def by simp
  thus ?case using Nil.prems by auto
next
  case (snoc a word)
  show ?case
  proof (cases "length (word @ [a]) \<le> m")
    case True
    have "length run = Suc (length (word @ [a]))" using snoc.prems unfolding greedy_run_def run_well_defined_def pseudo_run_well_defined_def by blast
    thus ?thesis using snoc.prems True by simp
  next
    case False
    hence mle: "m \<le> length word" by simp
    have len: "length run = Suc (length (word @ [a]))" using snoc.prems unfolding greedy_run_def run_well_defined_def pseudo_run_well_defined_def by blast
    hence nonempty: "run \<noteq> []" by auto
    hence prem: "greedy_run (butlast run @ [last run]) \<A> (word @ [a])" using snoc.prems by simp
    have "take (Suc m) run = take (Suc m) (butlast run)" using arg_cong[OF append_butlast_last_id[OF nonempty, symmetric], of "take (Suc m)"] mle len by force
    thus ?thesis using snoc.IH[OF greedy_run_snoc[OF prem], of m] mle by simp
  qed
qed

lemma greedy_run_exists:
  assumes "\<exists> run . run_well_defined run \<A> word \<and> last run = s"
  shows "\<exists> run . greedy_run run \<A> word \<and> last run = s"
proof -
  define runs_with_end where "runs_with_end = {run . run_well_defined run \<A> word \<and> last run = s}"
  have lengths: "\<forall> run \<in> runs_with_end . length run = Suc (length word)" unfolding runs_with_end_def run_well_defined_def pseudo_run_well_defined_def by blast
  {
    fix x assume "x \<in> image (acceptance_sum \<A>) runs_with_end"
    then obtain run where run: "run \<in> runs_with_end" "x = acceptance_sum \<A> run" by blast
    have "x \<in> {..2 ^ Suc (length word) - 1}" using acceptance_sum_bounded[of \<A> run, unfolded lengths[rule_format, OF run(1)], folded run(2)] by simp
  }
  hence subset: "image (acceptance_sum \<A>) runs_with_end \<subseteq> {..2 ^ Suc (length word) - 1}" by blast
  have "runs_with_end \<noteq> {}" using assms unfolding runs_with_end_def by blast
  hence nonempty: "image (acceptance_sum \<A>) runs_with_end \<noteq> {}" by blast
  obtain run where run: "run \<in> runs_with_end" "acceptance_sum \<A> run = Max (image (acceptance_sum \<A>) runs_with_end)" using Max_in[OF finite_subset[OF subset, simplified] nonempty] by force
  have "\<forall> run' \<in> runs_with_end . acceptance_sum \<A> run' \<le> acceptance_sum \<A> run" using Max_ge[OF finite_subset[OF subset, simplified]] run(2) by auto
  thus ?thesis using run(1) unfolding runs_with_end_def greedy_run_def by force
qed

theorem greedy_run_iff_finite_case: "(\<exists> run . run_well_defined run \<A> word \<and> last run = s) \<longleftrightarrow> (\<exists> run . greedy_run run \<A> word \<and> last run = s)"
  using greedy_run_exists[of \<A> word s] unfolding greedy_run_def by blast




section \<open>Omega greedy runs\<close>
definition omega_greedy_run :: "'s omega_run \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> bool" where "omega_greedy_run omega_run \<A> omega_word = (omega_run_well_defined omega_run \<A> omega_word \<and> (\<forall> n . greedy_run (pre_omega_run omega_run n) \<A> (pre_omega_word omega_word n)))"

fun pos_i :: "nat \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 's omega_run \<Rightarrow> nat" where
  "pos_i 0 \<A> omega_run = (LEAST i . omega_run i \<in> accepting_states \<A>)" |
  "pos_i (Suc i) \<A> omega_run = (LEAST n . pos_i i \<A> omega_run < n \<and> omega_run n \<in> accepting_states \<A>)"

lemma pos_i_zero_accepting:
  assumes "omega_run_accepting omega_run \<A> omega_word"
  shows "omega_run (pos_i 0 \<A> omega_run) \<in> accepting_states \<A>"
proof -
  have ex: "\<exists> i . omega_run i \<in> accepting_states \<A>" using assms unfolding omega_run_accepting_def by blast
  show ?thesis using LeastI_ex[OF ex] by simp
qed

lemma pos_i_Suc_greater_accepting:
  assumes "omega_run_accepting omega_run \<A> omega_word"
  shows "pos_i i \<A> omega_run < pos_i (Suc i) \<A> omega_run \<and> omega_run (pos_i (Suc i) \<A> omega_run) \<in> accepting_states \<A>"
proof -
  have ex: "\<exists> n . pos_i i \<A> omega_run < n \<and> omega_run n \<in> accepting_states \<A>" using assms unfolding omega_run_accepting_def by blast
  show ?thesis using LeastI_ex[OF ex] by simp
qed

lemma pos_i_greater_equal_index:
  assumes "omega_run_accepting omega_run \<A> omega_word"
  shows "i \<le> pos_i i \<A> omega_run"
using assms proof (induction i)
  case 0 show ?case by simp
next
  case (Suc i) show ?case using pos_i_Suc_greater_accepting[OF assms, of i, THEN conjunct1] Suc.IH[OF Suc.prems] by auto
qed

fun R_i :: "nat \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> 's omega_run set" where
  "R_i 0 \<A> omega_word = {omega_run . omega_run_accepting omega_run \<A> omega_word}" |
  "R_i (Suc i) \<A> omega_word = {omega_run \<in> R_i i \<A> omega_word . pos_i i \<A> omega_run = (LEAST n . n \<in> image (pos_i i \<A>) (R_i i \<A> omega_word))}"

lemma R_i_mem_accepting:
  assumes "omega_run \<in> R_i i \<A> omega_word"
  shows "omega_run_accepting omega_run \<A> omega_word"
  using assms unfolding R_i.simps(1) by (induction i) auto

corollary cor_3_1_4: "(\<forall> i . R_i i \<A> omega_word \<noteq> {}) \<longleftrightarrow> omega_word \<in> omega_language_auto \<A>"
proof
  assume assm: "\<forall> i . R_i i \<A> omega_word \<noteq> {}"
  show "omega_word \<in> omega_language_auto \<A>" using assm[rule_format, of 0] unfolding omega_language_auto_def R_i.simps(1) by blast
next
  assume assm: "omega_word \<in> omega_language_auto \<A>"
  {
    fix i
    have "R_i i \<A> omega_word \<noteq> {}"
    proof (induction i)
      case 0 show ?case using assm unfolding omega_language_auto_def R_i.simps(1) by blast
    next
      case (Suc i)
      hence ex: "\<exists> n . n \<in> image (pos_i i \<A>) (R_i i \<A> omega_word)" by blast
      thus ?case using LeastI_ex[OF ex] by force
    qed
  }
  thus "\<forall> i . R_i i \<A> omega_word \<noteq> {}" by blast
qed

fun R_i_tilde :: "nat \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> 's run set" where
  "R_i_tilde 0 \<A> omega_word = {[]}" |
  "R_i_tilde (Suc i) \<A> omega_word = {pre_omega_run omega_run (pos_i i \<A> omega_run) | omega_run . omega_run \<in> R_i (Suc i) \<A> omega_word}"

lemma R_i_tilde_length_constant:
  assumes "run \<in> R_i_tilde (Suc i) \<A> omega_word"
  shows "length run = Suc (LEAST n . n \<in> image (pos_i i \<A>) (R_i i \<A> omega_word))"
  using assms pre_omega_run_length by force

definition prefix :: "'s run \<Rightarrow> 's run \<Rightarrow> bool" (infix "\<preceq>" 50) where "run' \<preceq> run = (\<exists> suffix . run = run' @ suffix)"

lemma prefix_transitive:
  assumes "run'' \<preceq> run'" "run' \<preceq> run"
  shows "run'' \<preceq> run"
  using assms unfolding prefix_def by auto

lemma nth_prefix:
  assumes "run' \<preceq> run" "k < length run'"
  shows "run ! k = run' ! k"
  using assms nth_append[of run' _ k] unfolding prefix_def by auto

definition proper_prefix :: "'s run \<Rightarrow> 's run \<Rightarrow> bool" (infix "\<prec>" 50) where "run' \<prec> run = (\<exists> suffix . suffix \<noteq> [] \<and> run = run' @ suffix)"

lemma proper_prefix_by_prefix:
  assumes "run' \<prec> run"
  shows "run' \<preceq> run"
  using assms unfolding prefix_def proper_prefix_def by blast

lemma proper_prefix_take:
  assumes "n < length run"
  shows "take n run \<prec> run"
proof -
  have "run = take n run @ drop n run" by simp
  moreover have "drop n run \<noteq> []" using assms by simp
  ultimately show ?thesis unfolding proper_prefix_def by blast
qed

lemma chain_prefix:
  assumes "\<forall> i . rseq i \<prec> rseq (Suc i)" "i \<le> j"
  shows "rseq i \<preceq> rseq j"
using assms(2) proof (induction j arbitrary: i)
  case 0 thus ?case unfolding prefix_def by simp
next
  case (Suc j)
  show ?case
  proof (cases "i = Suc j")
    case True thus ?thesis unfolding prefix_def by simp
  next
    case False
    hence le: "i \<le> j" using Suc.prems by simp
    show ?thesis using prefix_transitive[OF Suc.IH[OF le] proper_prefix_by_prefix[OF assms(1)[rule_format, of j]]] .
  qed
qed

lemma chain_length_lower_bound:
  assumes "\<forall> i . rseq i \<prec> rseq (Suc i)"
  shows "n < length (rseq (Suc n))"
proof (induction n)
  case 0 show ?case using assms[rule_format, of 0] unfolding proper_prefix_def by auto
next
  case (Suc n)
  have "length (rseq (Suc n)) < length (rseq (Suc (Suc n)))" using assms[rule_format, of "Suc n"] unfolding proper_prefix_def by auto
  thus ?case using Suc.IH by simp
qed

lemma finite_prefix_tree_has_chain:
  assumes "\<forall> i . finite ((R :: nat \<Rightarrow> 's run set) i)" "\<forall> i run run' . run \<in> R i \<and> run' \<in> R i \<longrightarrow> length run = length run'" "\<forall> i run . run \<in> R (Suc i) \<longrightarrow> (\<exists> run' \<in> R i . run' \<prec> run)" "\<forall> i . R (Suc i) \<noteq> {}"
  shows "\<exists> rseq . \<forall> i . rseq i \<in> R i \<and> rseq i \<prec> rseq (Suc i)"
proof -
  let ?Ch = "\<lambda>i run' . {run \<in> R (Suc i) . run' \<prec> run}"
  let ?D = "\<lambda>i run' . {run . \<exists> j \<ge> i . run \<in> R j \<and> run' \<preceq> run}"
  {
    fix i j run assume assm: "i \<le> j" "run \<in> R j"
    have "\<exists> run' \<in> R i . run' \<preceq> run"
    using assm proof (induction j arbitrary: i run)
      case 0 thus ?case unfolding prefix_def by blast
    next
      case (Suc j)
      show ?case
      proof (cases "i = Suc j")
        case True thus ?thesis using Suc.prems(2) unfolding prefix_def by blast
      next
        case False
        hence le: "i \<le> j" using Suc.prems(1) by simp
        obtain run' where run': "run' \<in> R j" "run' \<prec> run" using assms(3)[rule_format, OF Suc.prems(2)] by blast
        obtain run'' where run'': "run'' \<in> R i" "run'' \<preceq> run'" using Suc.IH[OF le run'(1)] by blast
        show ?thesis using run''(1) prefix_transitive[OF run''(2) proper_prefix_by_prefix[OF run'(2)]] by blast
      qed
    qed
  }
  hence ancestor: "\<forall> i j run . i \<le> j \<and> run \<in> R j \<longrightarrow> (\<exists> run' \<in> R i . run' \<preceq> run)" by blast
  have prefix_take: "\<forall> run run' . (run' :: 's run) \<preceq> run \<longrightarrow> take (length run') run = run'" unfolding prefix_def by auto
  {
    fix i run' run assume assm: "run' \<in> R i" "run \<in> ?D i run'" "run \<notin> R i"
    obtain j where j: "i \<le> j" "run \<in> R j" "run' \<preceq> run" using assm(2) by blast
    have "i \<noteq> j" using j(2) assm(3) by blast
    hence le: "Suc i \<le> j" using j(1) by auto
    obtain run'' where run'': "run'' \<in> R (Suc i)" "run'' \<preceq> run" using ancestor[rule_format, OF conjI[OF le j(2)]] by blast
    obtain run''' where run''': "run''' \<in> R i" "run''' \<prec> run''" using assms(3)[rule_format, OF run''(1)] by blast
    have "run \<in> ?D (Suc i) run''" using le j(2) run''(2) by blast
    hence "\<exists> run'' \<in> ?Ch i run' . run \<in> ?D (Suc i) run''" using run''(1) run'''(2)[folded prefix_take[rule_format, OF prefix_transitive[OF proper_prefix_by_prefix[OF run'''(2)] run''(2)], unfolded prefix_take[rule_format, OF j(3), unfolded assms(2)[rule_format, OF conjI[OF assm(1) run'''(1)]]]]] by blast
  }
  hence cover: "\<forall> i run' run . run' \<in> R i \<and> run \<in> ?D i run' \<and> run \<notin> R i \<longrightarrow> (\<exists> run'' \<in> ?Ch i run' . run \<in> ?D (Suc i) run'')" by blast
  {
    fix i run assume assm: "run \<in> R i" "infinite (?D i run)"
    have sub: "?D i run \<subseteq> R i \<union> (\<Union> run' \<in> ?Ch i run . ?D (Suc i) run')" using cover assm(1) by fast
    have fin: "finite (?Ch i run)" using assms(1)[rule_format, of "Suc i"] by simp
    have "\<exists> run' \<in> ?Ch i run . infinite (?D (Suc i) run')"
    proof (rule ccontr)
      assume "\<not> (\<exists> run' \<in> ?Ch i run . infinite (?D (Suc i) run'))"
      hence "\<forall> run' \<in> ?Ch i run . finite (?D (Suc i) run')" by blast
      hence "finite (\<Union> run' \<in> ?Ch i run . ?D (Suc i) run')" using fin by blast
      hence fin_union: "finite (R i \<union> (\<Union> run' \<in> ?Ch i run . ?D (Suc i) run'))" using assms(1)[rule_format, of i] by blast
      show False using assm(2) finite_subset[OF sub fin_union] by blast
    qed
  }
  hence choose_child: "\<forall> i run . run \<in> R i \<and> infinite (?D i run) \<longrightarrow> (\<exists> run' \<in> ?Ch i run . infinite (?D (Suc i) run'))" by blast
  {
    fix i run
    have "run \<in> R i \<longrightarrow> i \<le> length run"
    proof (induction i arbitrary: run)
      case 0 show ?case by simp
    next
      case (Suc i)
      show ?case
      proof
        assume mem: "run \<in> R (Suc i)"
        obtain run' where prev: "run' \<in> R i" "run' \<prec> run" using assms(3)[rule_format, OF mem] by blast
        have leq: "i \<le> length run'" using Suc.IH[of run'] prev(1) by blast
        have "length run' < length run" using prev(2) unfolding proper_prefix_def by auto
        thus "Suc i \<le> length run" using leq by simp
      qed
    qed
  }
  hence lower: "\<forall> i run . run \<in> R i \<longrightarrow> i \<le> length run" by blast
  have inf: "infinite (\<Union> i . R i)"
  proof
    assume fin: "finite (\<Union> i . R i)"
    define m where "m = Max (image length (\<Union> i . R i))"
    obtain run where mem: "run \<in> R (Suc m)" using assms(4)[rule_format, of m] by blast
    have "m < length run" using lower[rule_format, of run "Suc m", OF mem] by auto
    moreover have "length run \<le> m" using Max_ge[OF finite_imageI[OF fin], of "length run" length] mem unfolding m_def by blast
    ultimately show False by simp
  qed
  {
    fix run assume "run \<in> (\<Union> i . R i)"
    then obtain j where j: "run \<in> R j" by blast
    then obtain run' where "run' \<in> R 0" "run' \<preceq> run" using ancestor[rule_format, of 0 j run] by blast
    hence "run \<in> (\<Union> run' \<in> R 0 . ?D 0 run')" using j by blast
  }
  hence roots_cover: "(\<Union> i . R i) \<subseteq> (\<Union> run \<in> R 0 . ?D 0 run)" by fast
  have root_exists: "\<exists> run \<in> R 0 . infinite (?D 0 run)"
  proof (rule ccontr)
    assume "\<not> (\<exists> run \<in> R 0 . infinite (?D 0 run))"
    hence "\<forall> run \<in> R 0 . finite (?D 0 run)" by blast
    hence fin_union: "finite (\<Union> run \<in> R 0 . ?D 0 run)" using assms(1)[rule_format, of 0] by fast
    show False using inf finite_subset[OF roots_cover fin_union] by blast
  qed
  obtain run0 where run0: "run0 \<in> R 0" "infinite (?D 0 run0)" using root_exists by blast
  define rseq where "rseq = rec_nat run0 (\<lambda>i run' . SOME run . run \<in> ?Ch i run' \<and> infinite (?D (Suc i) run))"
  hence rseq0: "rseq 0 = run0" by simp
  have step: "\<forall> i . rseq (Suc i) = (SOME run . run \<in> ?Ch i (rseq i) \<and> infinite (?D (Suc i) run))" unfolding rseq_def by force
  {
    fix i
    have inv: "rseq i \<in> R i \<and> infinite (?D i (rseq i))"
    proof (induction i)
    case 0 show ?case using rseq0 run0 by force
    next
      case (Suc i)
      have ex: "\<exists> run . run \<in> ?Ch i (rseq i) \<and> infinite (?D (Suc i) run)" using choose_child[rule_format, OF Suc.IH] by blast
      show ?case using someI_ex[OF ex, folded step[rule_format, of i]] by blast
    qed
    have ex: "\<exists> run . run \<in> ?Ch i (rseq i) \<and> infinite (?D (Suc i) run)" using choose_child[rule_format, OF inv] by blast
    have "rseq i \<in> R i \<and> rseq i \<prec> rseq (Suc i)" using inv[THEN conjunct1] someI_ex[OF ex, folded step[rule_format, of i], THEN conjunct1] by blast
  }
  thus ?thesis by blast
qed

lemma lemma_3_1_8:
  assumes "run \<in> R_i_tilde (Suc i) \<A> omega_word"
  shows "\<exists> run' \<in> R_i_tilde i \<A> omega_word . run' \<prec> run"
proof (cases i)
  case 0
  have "run \<noteq> []" using R_i_tilde_length_constant[OF assms[unfolded 0]] by force
  thus ?thesis unfolding 0 proper_prefix_def by auto
next
  case (Suc n)
  obtain omega_run where omega_run: "omega_run \<in> R_i (Suc i) \<A> omega_word" "run = pre_omega_run omega_run (pos_i i \<A> omega_run)" using assms unfolding R_i_tilde.simps(2) by blast
  define run' where "run' = pre_omega_run omega_run (pos_i n \<A> omega_run)"
  have mem: "omega_run \<in> R_i (Suc n) \<A> omega_word" using omega_run(1) unfolding Suc R_i.simps(2) by blast
  hence prev: "run' \<in> R_i_tilde (Suc n) \<A> omega_word" unfolding R_i_tilde.simps(2) run'_def by blast
  have prefix: "run' = take (Suc (pos_i n \<A> omega_run)) run" using pos_i_Suc_greater_accepting[OF R_i_mem_accepting[OF mem], of n, THEN conjunct1] take_map[of "Suc (pos_i n \<A> omega_run)" omega_run "[0..<Suc (pos_i (Suc n) \<A> omega_run)]", folded omega_run(2)[unfolded Suc pre_omega_run_def]] unfolding run'_def pre_omega_run_def by force
  have cut: "Suc (pos_i n \<A> omega_run) < length run" using pos_i_Suc_greater_accepting[OF R_i_mem_accepting[OF mem], of n, THEN conjunct1] pre_omega_run_length[of omega_run "pos_i i \<A> omega_run", folded omega_run(2)] unfolding Suc by auto
  show ?thesis using prev proper_prefix_take[OF cut, folded prefix] unfolding Suc by blast
qed

lemma lemma_3_1_9:
  assumes "automaton_well_defined \<A>" "omega_word \<in> omega_language_auto \<A>"
  shows "\<exists> rseq . \<forall> i . rseq i \<in> R_i_tilde i \<A> omega_word \<and> rseq i \<prec> rseq (Suc i)"
proof -
  {
    fix i
    have "finite (R_i_tilde i \<A> omega_word)"
    proof (cases i)
      case 0 thus ?thesis by auto
    next
      case (Suc j)
      let ?k = "(LEAST n . n \<in> image (pos_i j \<A>) (R_i j \<A> omega_word))"
      {
        fix run assume "run \<in> R_i_tilde (Suc j) \<A> omega_word"
        then obtain omega_run where omega_run: "omega_run \<in> R_i (Suc j) \<A> omega_word" "run = pre_omega_run omega_run (pos_i j \<A> omega_run)" unfolding R_i_tilde.simps(2) by blast
        have well_def: "omega_pseudo_run_well_defined omega_run \<A> (initial_state \<A>) omega_word" using R_i_mem_accepting[OF omega_run(1)] unfolding omega_run_accepting_def omega_run_well_defined_def by simp
        have "length run = Suc ?k" using omega_run(1) pre_omega_run_length[of omega_run "pos_i j \<A> omega_run", folded omega_run(2)] by simp
        hence "run \<in> {run . set run \<subseteq> states \<A> \<and> length run = Suc ?k}" using omega_run_implies_pre_states_and_word_well_defined[OF assms(1) well_def, of "pos_i j \<A> omega_run", folded omega_run(2), THEN conjunct1] by blast
      }
      hence sub: "R_i_tilde (Suc j) \<A> omega_word \<subseteq> {run . set run \<subseteq> states \<A> \<and> length run = Suc ?k}" by blast
      show ?thesis using finite_subset[OF sub finite_lists_length_eq[OF assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]]] unfolding Suc .
    qed
  }
  hence fin: "\<forall> i . finite (R_i_tilde i \<A> omega_word)" by blast
  {
    fix i run run' assume assm: "run \<in> R_i_tilde i \<A> omega_word" "run' \<in> R_i_tilde i \<A> omega_word"
    have "length run = length run'"
    proof (cases i)
      case 0 thus ?thesis using assm by simp
    next
      case (Suc j) show ?thesis using R_i_tilde_length_constant[OF assm(1)[unfolded Suc], folded R_i_tilde_length_constant[OF assm(2)[unfolded Suc]]] .
    qed
  }
  hence lengths: "\<forall> i run run' . run \<in> R_i_tilde i \<A> omega_word \<and> run' \<in> R_i_tilde i \<A> omega_word \<longrightarrow> length run = length run'" by blast
  have pred: "\<forall> i run . run \<in> R_i_tilde (Suc i) \<A> omega_word \<longrightarrow> (\<exists> run' \<in> R_i_tilde i \<A> omega_word . run' \<prec> run)" using lemma_3_1_8 by blast
  have nonempty: "\<forall> i . R_i_tilde (Suc i) \<A> omega_word \<noteq> {}" using assms(2)[folded cor_3_1_4] unfolding R_i_tilde.simps(2) by fast
  show ?thesis using finite_prefix_tree_has_chain[OF fin lengths pred nonempty] .
qed

definition rho_from_chain :: "(nat \<Rightarrow> 's run) \<Rightarrow> 's omega_run" where "rho_from_chain rseq = (\<lambda>n . (rseq (Suc n)) ! n)"

lemma rho_from_chain_nth:
  assumes "\<forall> i . rseq i \<prec> rseq (Suc i)" "k < length (rseq j)"
  shows "rho_from_chain rseq k = rseq j ! k"
proof (cases "j \<le> Suc k")
  case True show ?thesis using nth_prefix[OF chain_prefix[OF assms(1) True] assms(2)] unfolding rho_from_chain_def .
next
  case False
  hence leq: "Suc k \<le> j" by simp
  show ?thesis using nth_prefix[OF chain_prefix[OF assms(1) leq] chain_length_lower_bound[OF assms(1), of k], symmetric] unfolding rho_from_chain_def .
qed

lemma rho_from_chain_well_defined:
  assumes "\<forall> i . rseq i \<prec> rseq (Suc i)" "\<forall> i . run_well_defined (rseq (Suc i)) \<A> (pre_omega_word omega_word (length (rseq (Suc i)) - 1))"
  shows "omega_run_well_defined (rho_from_chain rseq) \<A> omega_word"
proof -
  have init: "rho_from_chain rseq 0 = initial_state \<A> \<and> initial_state \<A> \<in> states \<A>" using assms(2)[rule_format, of 0] unfolding rho_from_chain_def run_well_defined_def pseudo_run_well_defined_def by blast
  {
    fix n
    have bound: "n < length (rseq (Suc (Suc n))) - 1" using chain_length_lower_bound[OF assms(1), of "Suc n"] by force
    have trans: "\<forall> k < length (pre_omega_word omega_word (length (rseq (Suc (Suc n))) - 1)) . (rseq (Suc (Suc n)) ! k, pre_omega_word omega_word (length (rseq (Suc (Suc n))) - 1) ! k, rseq (Suc (Suc n)) ! Suc k) \<in> transitions \<A>" using assms(2)[rule_format, of "Suc n"] unfolding run_well_defined_def pseudo_run_well_defined_def by blast
    have "(rseq (Suc (Suc n)) ! n, omega_word n, rseq (Suc (Suc n)) ! Suc n) \<in> transitions \<A>" using trans[rule_format, of n] bound pre_omega_word_nth[OF bound, of omega_word] unfolding pre_omega_word_length by argo
    hence "(rho_from_chain rseq n, omega_word n, rho_from_chain rseq (Suc n)) \<in> transitions \<A>" using nth_prefix[OF chain_prefix[OF assms(1), of "Suc n" "Suc (Suc n)", simplified] chain_length_lower_bound[OF assms(1), of n]] unfolding rho_from_chain_def by auto
  }
  thus ?thesis using init unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
qed

lemma rho_from_chain_R_i_tilde_accepting:
  assumes "\<forall> i . rseq i \<in> R_i_tilde i \<A> omega_word \<and> rseq i \<prec> rseq (Suc i)"
  shows "omega_run_accepting (rho_from_chain rseq) \<A> omega_word"
proof -
  have chain: "\<forall> i . rseq i \<prec> rseq (Suc i)" using assms by blast
  {
    fix i
    obtain omega_run where omega_run: "omega_run \<in> R_i (Suc i) \<A> omega_word" "rseq (Suc i) = pre_omega_run omega_run (pos_i i \<A> omega_run)" using assms[rule_format, of "Suc i", THEN conjunct1] unfolding R_i_tilde.simps(2) by blast
    have omega_prun: "omega_pseudo_run_well_defined omega_run \<A> (initial_state \<A>) omega_word" using R_i_mem_accepting[OF omega_run(1)] unfolding omega_run_accepting_def omega_run_well_defined_def by blast
    have "run_well_defined (rseq (Suc i)) \<A> (pre_omega_word omega_word (length (rseq (Suc i)) - 1))" using omega_prun_implies_pre_prun_well_defined[OF omega_prun, of "pos_i i \<A> omega_run"] unfolding run_well_defined_def omega_run(2) pre_omega_run_length by simp
  }
  hence well: "\<forall> i . run_well_defined (rseq (Suc i)) \<A> (pre_omega_word omega_word (length (rseq (Suc i)) - 1))" by blast
  {
    fix n
    obtain omega_run where run: "omega_run \<in> R_i (Suc (Suc n)) \<A> omega_word" "rseq (Suc (Suc n)) = pre_omega_run omega_run (pos_i (Suc n) \<A> omega_run)" using assms[rule_format, of "Suc (Suc n)", THEN conjunct1] unfolding R_i_tilde.simps(2) by blast
    let ?N = "pos_i (Suc n) \<A> omega_run"
    have bound: "?N < length (rseq (Suc (Suc n)))" using pre_omega_run_length[of omega_run ?N, folded run(2)] by simp
    have equi: "rho_from_chain rseq ?N = omega_run ?N" using rho_from_chain_nth[OF chain bound] pre_omega_run_nth[of ?N ?N omega_run, folded run(2)] by simp
    have "n < ?N" using pos_i_greater_equal_index[OF R_i_mem_accepting[OF run(1)], of "Suc n"] by simp
    hence "\<exists> N > n . rho_from_chain rseq N \<in> accepting_states \<A>" using pos_i_Suc_greater_accepting[OF R_i_mem_accepting[OF run(1)], of n, THEN conjunct2, folded equi] by blast
  }
  thus ?thesis using rho_from_chain_well_defined[OF chain well] unfolding omega_run_accepting_def by blast
qed

definition splice_omega_run :: "'s run \<Rightarrow> 's omega_run \<Rightarrow> 's omega_run" where "splice_omega_run run omega_run = (\<lambda>k . if k < length run then run ! k else omega_run k)"

lemma splice_omega_run_accepting:
  assumes "omega_run_accepting omega_run \<A> omega_word" "run_well_defined run \<A> (pre_omega_word omega_word (length run - 1))" "last run = omega_run (length run - 1)"
  shows "omega_run_accepting (splice_omega_run run omega_run) \<A> omega_word"
proof -
  let ?omega_run = "splice_omega_run run omega_run"
  have props: "length run = Suc (length (pre_omega_word omega_word (length run - 1)))" "run ! 0 = initial_state \<A>" "initial_state \<A> \<in> states \<A>" "\<forall> i < length (pre_omega_word omega_word (length run - 1)) . (run ! i, (pre_omega_word omega_word (length run - 1)) ! i, run ! Suc i) \<in> transitions \<A>" using assms(2) unfolding run_well_defined_def pseudo_run_well_defined_def by blast+
  have nonempty: "run \<noteq> []" using props(1) by auto
  have "?omega_run 0 = initial_state \<A> \<and> initial_state \<A> \<in> states \<A>" using props(1-3) unfolding splice_omega_run_def by auto
  moreover {
    fix n
    have trans: "(?omega_run n, omega_word n, ?omega_run (Suc n)) \<in> transitions \<A>"
    proof (cases "Suc n < length run")
      case True
      hence less: "n < length (pre_omega_word omega_word (length run - 1))" "n < length run - 1" using props(1) by simp+
      have equi: "?omega_run n = run ! n" "?omega_run (Suc n) = run ! Suc n" using True unfolding splice_omega_run_def by auto
      show ?thesis using props(4)[rule_format, OF less(1), unfolded pre_omega_word_nth[OF less(2), of omega_word]] unfolding equi .
    next
      case False
      have "(omega_run n, omega_word n, omega_run (Suc n)) \<in> transitions \<A>" using assms(1) unfolding omega_run_accepting_def omega_run_well_defined_def omega_pseudo_run_well_defined_def by blast
      moreover have "?omega_run n = omega_run n"
      proof (cases "n < length run")
        case True
        hence equi: "n = length run - 1" using False by linarith
        show ?thesis using True last_conv_nth[OF nonempty, unfolded assms(3), folded equi] unfolding splice_omega_run_def by simp
      next
        case False thus ?thesis unfolding splice_omega_run_def by simp
      qed
      moreover have "?omega_run (Suc n) = omega_run (Suc n)" using False unfolding splice_omega_run_def by simp
      ultimately show ?thesis by simp
    qed
  }
  ultimately have well: "omega_run_well_defined (splice_omega_run run omega_run) \<A> omega_word" unfolding omega_run_well_defined_def omega_pseudo_run_well_defined_def by simp
  {
    fix n
    obtain N where N: "N > n + length run" "omega_run N \<in> accepting_states \<A>" using assms(1) unfolding omega_run_accepting_def by blast
    have "?omega_run N = omega_run N" using N(1) unfolding splice_omega_run_def by simp
    moreover have "N > n" using N(1) by simp
    ultimately have "\<exists> N > n . ?omega_run N \<in> accepting_states \<A>" using N(2) by force
  }
  thus ?thesis using well unfolding omega_run_accepting_def by blast
qed

lemma pos_i_equi_if_same_acceptance_upto:
  assumes "omega_run_accepting omega_run1 \<A> omega_word" "\<forall> k \<le> pos_i i \<A> omega_run1 . (omega_run1 k \<in> accepting_states \<A> \<longleftrightarrow> omega_run2 k \<in> accepting_states \<A>)"
  shows "pos_i i \<A> omega_run1 = pos_i i \<A> omega_run2"
using assms(2) proof (induction i)
  case 0
  let ?p = "pos_i 0 \<A> omega_run1"
  have acc2: "omega_run2 ?p \<in> accepting_states \<A>" using 0[rule_format, of ?p] pos_i_zero_accepting[OF assms(1)] by blast
  {
    fix n assume assm: "omega_run2 n \<in> accepting_states \<A>"
    have "?p \<le> n"
    proof (rule ccontr)
      assume "\<not> ?p \<le> n"
      hence less: "n < ?p" "n \<le> ?p" by auto
      show False using assm[folded 0[rule_format, OF less(2)]] not_less_Least[OF less(1)[unfolded pos_i.simps(1)]] by auto
    qed
  }
  hence minimal: "\<forall> n . omega_run2 n \<in> accepting_states \<A> \<longrightarrow> ?p \<le> n" by blast
  show ?case using Least_equality[of "\<lambda>k . omega_run2 k \<in> accepting_states \<A>" ?p, OF acc2 minimal[rule_format]] by simp
next
  case (Suc i)
  let ?p = "pos_i (Suc i) \<A> omega_run1"
  have props: "pos_i i \<A> omega_run1 < ?p" "omega_run1 ?p \<in> accepting_states \<A>" using pos_i_Suc_greater_accepting[OF assms(1), of i] by auto
  have "\<forall> k \<le> pos_i i \<A> omega_run1 . k \<le> pos_i (Suc i) \<A> omega_run1" using props(1) by auto
  hence upto: "\<forall> k \<le> pos_i i \<A> omega_run1 . (omega_run1 k \<in> accepting_states \<A> \<longleftrightarrow> omega_run2 k \<in> accepting_states \<A>)" using Suc.prems by blast
  have acc2: "pos_i i \<A> omega_run2 < ?p \<and> omega_run2 ?p \<in> accepting_states \<A>" using props(1)[unfolded Suc.IH[OF upto]] Suc.prems[rule_format, of ?p] props(2) by blast
  {
    fix n assume assm: "pos_i i \<A> omega_run2 < n \<and> omega_run2 n \<in> accepting_states \<A>"
    have "?p \<le> n"
    proof (rule ccontr)
      assume "\<not> ?p \<le> n"
      hence less: "n < ?p" "n \<le> ?p" by auto
      show False using assm[folded Suc.IH[OF upto] Suc.prems[rule_format, OF less(2)]] not_less_Least[OF less(1)[unfolded pos_i.simps(2)]] by auto
    qed
  }
  hence minimal: "\<forall> n . pos_i i \<A> omega_run2 < n \<and> omega_run2 n \<in> accepting_states \<A> \<longrightarrow> ?p \<le> n" by blast
  show ?case using Least_equality[of "\<lambda>k . k > pos_i i \<A> omega_run2 \<and> omega_run2 k \<in> accepting_states \<A>" ?p, OF acc2 minimal[rule_format]] by simp
qed

lemma rho_from_chain_pos_i_Least:
  assumes "\<forall> i . rseq i \<in> R_i_tilde i \<A> omega_word \<and> rseq i \<prec> rseq (Suc i)"
  shows "pos_i i \<A> (rho_from_chain rseq) = (LEAST n . n \<in> image (pos_i i \<A>) (R_i i \<A> omega_word))"
proof -
  let ?rho = "rho_from_chain rseq"
  have chain: "\<forall> i . rseq i \<prec> rseq (Suc i)" using assms by blast
  obtain omega_run where omega_run: "omega_run \<in> R_i (Suc i) \<A> omega_word" "rseq (Suc i) = pre_omega_run omega_run (pos_i i \<A> omega_run)" using assms[rule_format, of "Suc i", THEN conjunct1] unfolding R_i_tilde.simps(2) by blast
  {
    fix k assume k: "k \<le> pos_i i \<A> omega_run"
    hence bound: "k < length (rseq (Suc i))" using pre_omega_run_length[of omega_run "pos_i i \<A> omega_run", folded omega_run(2)] by auto
    have less: "k < Suc (pos_i i \<A> omega_run)" using k by simp
    have "?rho k = omega_run k" using pre_omega_run_nth[OF less, of omega_run, folded omega_run(2), folded rho_from_chain_nth[OF chain bound]] .
  }
  hence upto: "\<forall> k \<le> pos_i i \<A> omega_run . (omega_run k \<in> accepting_states \<A> \<longleftrightarrow> ?rho k \<in> accepting_states \<A>)" by auto
  show ?thesis using pos_i_equi_if_same_acceptance_upto[OF R_i_mem_accepting[OF omega_run(1)] upto] omega_run(1) unfolding R_i.simps(2) by force
qed

lemma existence_of_n_for_pos_i:
  assumes "omega_run_accepting omega_run \<A> omega_word" "omega_run n \<in> accepting_states \<A>"
  shows "\<exists> i . pos_i i \<A> omega_run = n"
proof -
  let ?i = "LEAST i . n \<le> pos_i i \<A> omega_run"
  have "pos_i ?i \<A> omega_run \<le> n"
  proof (cases ?i)
    case 0
    have "(LEAST k . omega_run k \<in> accepting_states \<A>) \<le> n" using assms(2) Least_le[of _ n] by force
    thus ?thesis using 0 by simp
  next
    case (Suc j)
    hence less_i: "j < ?i" by simp
    have "(LEAST k . pos_i j \<A> omega_run < k \<and> omega_run k \<in> accepting_states \<A>) \<le> n" using not_less_Least[OF less_i] assms(2) Least_le[of _ n] by simp
    thus ?thesis using Suc by simp
  qed
  moreover have "n \<le> pos_i ?i \<A> omega_run" using pos_i_greater_equal_index[OF assms(1), of n] LeastI[of _ n] by meson
  ultimately show ?thesis by auto
qed

lemma lemma_3_1_10:
  assumes "automaton_well_defined \<A>" "omega_word \<in> omega_language_auto \<A>"
  shows "\<exists> omega_run . omega_run_accepting omega_run \<A> omega_word \<and> omega_greedy_run omega_run \<A> omega_word"
proof -
  obtain rseq where rseq: "\<forall> i . rseq i \<in> R_i_tilde i \<A> omega_word \<and> rseq i \<prec> rseq (Suc i)" using lemma_3_1_9[OF assms] by blast
  let ?omega_run = "rho_from_chain rseq"
  have omega_run_accepting: "omega_run_accepting ?omega_run \<A> omega_word" using rho_from_chain_R_i_tilde_accepting[OF rseq] .
  have "omega_greedy_run ?omega_run \<A> omega_word"
  proof (rule ccontr)
    assume "\<not> omega_greedy_run ?omega_run \<A> omega_word"
    then obtain n where not_greedy: "\<not> greedy_run (pre_omega_run ?omega_run n) \<A> (pre_omega_word omega_word n)" using omega_run_accepting unfolding omega_greedy_run_def omega_run_accepting_def by blast
    let ?run = "pre_omega_run ?omega_run n"
    let ?word = "pre_omega_word omega_word n"
    have run: "run_well_defined ?run \<A> ?word" using omega_prun_implies_pre_prun_well_defined[OF omega_run_accepting[unfolded omega_run_accepting_def omega_run_well_defined_def, THEN conjunct1], of n] unfolding run_well_defined_def .
    obtain run2 where run2: "run_well_defined run2 \<A> ?word" "last run2 = last ?run" "acceptance_sum \<A> ?run < acceptance_sum \<A> run2" using not_greedy run unfolding greedy_run_def by blast
    have lengths: "length ?run = length run2" "length run2 = Suc n" using run2(1) run unfolding run_well_defined_def pseudo_run_well_defined_def pre_omega_word_length by simp+
    obtain k where k: "k < length ?run" "run2 ! k \<in> accepting_states \<A>" "?run ! k \<notin> accepting_states \<A>" "\<forall> l < k . (run2 ! l \<in> accepting_states \<A> \<longleftrightarrow> ?run ! l \<in> accepting_states \<A>)" using acceptance_sum_less_implies_first_difference[OF lengths(1) run2(3)] by blast
    have nonempty: "length run2 - 1 = n" "?run \<noteq> []" using lengths by auto
    have last: "last run2 = ?omega_run (length run2 - 1)" using pre_omega_run_nth[of n n ?omega_run] last_conv_nth[OF nonempty(2), unfolded lengths(1), folded run2(2)] unfolding nonempty(1) by auto
    let ?omega_run' = "splice_omega_run run2 ?omega_run"
    have omega_run'_accepting: "omega_run_accepting ?omega_run' \<A> omega_word" using splice_omega_run_accepting[OF omega_run_accepting run2(1)[folded nonempty(1)] last] .
    have omega_run'_acc: "?omega_run' k \<in> accepting_states \<A>" using k(2) k(1)[unfolded lengths(1)] unfolding splice_omega_run_def by auto
    obtain i where i: "pos_i i \<A> ?omega_run' = k" using existence_of_n_for_pos_i[OF omega_run'_accepting omega_run'_acc] by blast
    have "\<forall> l < k . l < length run2" using k(1)[unfolded lengths(1)] by simp
    hence agree: "\<forall> l < k . (?omega_run' l \<in> accepting_states \<A> \<longleftrightarrow> ?omega_run l \<in> accepting_states \<A>)" using k(4) pre_omega_run_nth[of _ n ?omega_run, folded lengths(2)] unfolding splice_omega_run_def by force
    have mono: "strict_mono (\<lambda>j . pos_i j \<A> ?omega_run')" using pos_i_Suc_greater_accepting[OF omega_run'_accepting, THEN conjunct1] unfolding strict_mono_Suc_iff by blast
    have "\<forall> j < i . pos_i j \<A> ?omega_run' < k" using strict_monoD[OF mono, of _ i, unfolded i] by blast
    hence "\<forall> j < i . (\<forall> l \<le> pos_i j \<A> ?omega_run' . (?omega_run' l \<in> accepting_states \<A> \<longleftrightarrow> ?omega_run l \<in> accepting_states \<A>))" using agree by auto
    hence pos_eq: "\<forall> j < i . pos_i j \<A> ?omega_run' = pos_i j \<A> ?omega_run" using pos_i_equi_if_same_acceptance_upto[OF omega_run'_accepting] by blast
    {
      fix t assume "t \<le> i"
      hence "?omega_run' \<in> R_i t \<A> omega_word"
      proof (induction t)
        case 0 show ?case using omega_run'_accepting unfolding R_i.simps(1) by blast
      next
        case (Suc t)
        have less: "t < i" "t \<le> i" using Suc.prems by simp+
        show ?case using Suc.IH[OF less(2)] pos_eq[rule_format, of t, OF less(1), unfolded rho_from_chain_pos_i_Least[OF rseq, of t]] unfolding R_i.simps(2) by blast
      qed
    }
    hence "?omega_run' \<in> R_i i \<A> omega_word" by fast
    hence candidate: "k \<in> image (pos_i i \<A>) (R_i i \<A> omega_word)" using i by blast
    have acc_i: "?omega_run (pos_i i \<A> ?omega_run) \<in> accepting_states \<A>" using pos_i_zero_accepting[OF omega_run_accepting] pos_i_Suc_greater_accepting[OF omega_run_accepting, THEN conjunct2] by (cases i) auto
    hence lt: "pos_i i \<A> ?omega_run < k" using le_neq_implies_less[OF Least_le[of "\<lambda>n . n \<in> image (pos_i i \<A>) (R_i i \<A> omega_word)", OF candidate, folded rho_from_chain_pos_i_Least[OF rseq, of i]]] k(3)[unfolded pre_omega_run_nth[OF k(1)[unfolded lengths], of ?omega_run]] by blast
    have upto: "\<forall> l \<le> pos_i i \<A> ?omega_run . (?omega_run l \<in> accepting_states \<A> \<longleftrightarrow> ?omega_run' l \<in> accepting_states \<A>)" using agree lt by auto
    show False using pos_i_equi_if_same_acceptance_upto[OF omega_run_accepting upto, unfolded i] lt by blast
  qed
  thus ?thesis using omega_run_accepting by blast
qed

corollary cor_3_1_11:
  assumes "automaton_well_defined \<A>"
  shows "(\<exists> omega_run . omega_run_accepting omega_run \<A> omega_word) \<longleftrightarrow> (\<exists> omega_run . omega_run_accepting omega_run \<A> omega_word \<and> omega_greedy_run omega_run \<A> omega_word)"
  using lemma_3_1_10[OF assms] unfolding omega_language_auto_def by blast




section \<open>Existence of omega greedy runs\<close>
definition R_greedy :: "nat \<Rightarrow> ('s, 'a) automaton \<Rightarrow> 'a omega_word \<Rightarrow> 's run set" where "R_greedy n \<A> omega_word = {run . greedy_run run \<A> (pre_omega_word omega_word n)}"

lemma R_greedy_length:
  assumes "run \<in> R_greedy n \<A> omega_word"
  shows "length run = Suc n"
  using assms pre_omega_word_length[of omega_word n] unfolding R_greedy_def greedy_run_def run_well_defined_def pseudo_run_well_defined_def by auto

theorem omega_run_exists_if_all_prefix_runs:
  assumes "automaton_well_defined \<A>" "\<forall> n . \<exists> run . run_well_defined run \<A> (pre_omega_word omega_word (Suc n))"
  shows "\<exists> omega_run . omega_greedy_run omega_run \<A> omega_word"
proof -
  have sub: "\<forall> i . R_greedy i \<A> omega_word \<subseteq> {run . set run \<subseteq> states \<A> \<and> length run = Suc i}" using well_defined_implies_prun_states[OF assms(1), of _ "initial_state \<A>" "pre_omega_word omega_word _"] pre_omega_word_length[of omega_word] unfolding R_greedy_def greedy_run_def run_well_defined_def pseudo_run_well_defined_def by auto
  have fin: "\<forall> i . finite (R_greedy i \<A> omega_word)" using finite_subset[OF sub[rule_format] finite_lists_length_eq[OF assms(1)[unfolded automaton_well_defined_def, THEN conjunct1]]] by blast
  have lengths: "\<forall> i run run' . run \<in> R_greedy i \<A> omega_word \<and> run' \<in> R_greedy i \<A> omega_word \<longrightarrow> length run = length run'" using R_greedy_length[of _ _ \<A> omega_word] by force
  {
    fix i run assume mem: "run \<in> R_greedy (Suc i) \<A> omega_word"
    have greedy: "greedy_run run \<A> (pre_omega_word omega_word (Suc i))" using mem unfolding R_greedy_def by simp
    have take_word: "take i (pre_omega_word omega_word (Suc i)) = pre_omega_word omega_word i" unfolding pre_omega_word_def by simp
    have prev: "take (Suc i) run \<in> R_greedy i \<A> omega_word" using greedy_run_take[OF greedy, of i, unfolded take_word] unfolding pre_omega_word_length R_greedy_def by auto
    have less: "Suc i < length run" using R_greedy_length[OF mem] by simp
    have "\<exists> run' \<in> R_greedy i \<A> omega_word . run' \<prec> run" using prev proper_prefix_take[OF less] by blast
  }
  hence pred: "\<forall> i run . run \<in> R_greedy (Suc i) \<A> omega_word \<longrightarrow> (\<exists> run' \<in> R_greedy i \<A> omega_word . run' \<prec> run)" by blast
  have nonempty: "\<forall> i . R_greedy (Suc i) \<A> omega_word \<noteq> {}" using greedy_run_exists[of \<A>] assms(2) unfolding R_greedy_def by blast
  obtain rseq where rseq: "\<forall> i . rseq i \<in> R_greedy i \<A> omega_word \<and> rseq i \<prec> rseq (Suc i)" using finite_prefix_tree_has_chain[OF fin lengths pred nonempty] by blast
  hence chain: "\<forall> i . rseq i \<prec> rseq (Suc i)" by blast
  have equi: "\<forall> i . length (rseq (Suc i)) - 1 = Suc i" using R_greedy_length[OF rseq[rule_format, of "Suc _", THEN conjunct1]] by simp
  have "\<forall> i . run_well_defined (rseq (Suc i)) \<A> (pre_omega_word omega_word (length (rseq (Suc i)) - 1))" using rseq[rule_format, of "Suc _", THEN conjunct1] unfolding R_greedy_def greedy_run_def equi[rule_format] by blast
  hence well: "\<forall> i . run_well_defined (rseq (Suc i)) \<A> (pre_omega_word omega_word (length (rseq (Suc i)) - 1))" by blast
  have "\<forall> k n . k < length (pre_omega_run (rho_from_chain rseq) n) \<longrightarrow> pre_omega_run (rho_from_chain rseq) n ! k = rseq n ! k" using pre_omega_run_nth[of _ _ "rho_from_chain rseq", folded R_greedy_length[OF rseq[rule_format, THEN conjunct1]]] rho_from_chain_nth[OF chain] unfolding pre_omega_run_length[of "rho_from_chain rseq", folded R_greedy_length[OF rseq[rule_format, THEN conjunct1]]] by simp
  hence "\<forall> k n . pre_omega_run (rho_from_chain rseq) n = rseq n" using nth_equalityI[OF pre_omega_run_length[of "rho_from_chain rseq", folded R_greedy_length[OF rseq[rule_format, THEN conjunct1]]]] by blast
  hence "\<forall> n . greedy_run (pre_omega_run (rho_from_chain rseq) n) \<A> (pre_omega_word omega_word n)" using rseq unfolding R_greedy_def by simp
  thus ?thesis using rho_from_chain_well_defined[OF chain well] unfolding omega_greedy_run_def by blast
qed

corollary omega_run_exists_iff_omega_greedy_run_exists:
  assumes "automaton_well_defined \<A>"
  shows "(\<exists> omega_run . omega_run_well_defined omega_run \<A> omega_word) \<longleftrightarrow> (\<exists> omega_run . omega_greedy_run omega_run \<A> omega_word)"
proof
  assume "\<exists> omega_run . omega_run_well_defined omega_run \<A> omega_word"
  then obtain omega_run where omega_run: "omega_run_well_defined omega_run \<A> omega_word" by blast
  have prefixes: "\<forall> n . \<exists> run . run_well_defined run \<A> (pre_omega_word omega_word (Suc n))" using omega_prun_implies_pre_prun_well_defined[OF omega_run[unfolded omega_run_well_defined_def]] unfolding run_well_defined_def by blast
  show "\<exists> omega_run . omega_greedy_run omega_run \<A> omega_word" using omega_run_exists_if_all_prefix_runs[OF assms prefixes] .
next
  assume "\<exists> omega_run . omega_greedy_run omega_run \<A> omega_word"
  thus "\<exists> omega_run . omega_run_well_defined omega_run \<A> omega_word" unfolding omega_greedy_run_def by blast
qed

end