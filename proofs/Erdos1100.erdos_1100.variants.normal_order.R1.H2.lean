import OMAReductions.R_Erdos1100_erdos_1100_variants_normal_order_R1
import Mathlib
open Filter renaming eventually_ge_atTop → 𝓅,eventually_gt_atTop → 𝓥,eventually_atTop → 𝔡,tendsto_atTop_atTop → 𝖀,tendsto_atTop → 𝖁
open Finset renaming sum_le_sum → 𝒢,sum_congr → 𝒥,sum_le_sum_of_subset_of_nonneg → 𝒩,mul_sum → 𝒯,sum_comm → 𝒵,sum_filter → 𝒽,sum_nonneg → 𝓁,sum_mul → 𝓂,sum_eq_zero → 𝓆,sum_add_distrib → 𝓋,nonempty_iff_ne_empty → 𝓍,card_le_card → 𝓐,sum_empty → 𝓒,sum_filter_add_sum_filter_not → 𝓜,sum_const → 𝓩,sum_div → 𝓺,sum_product → 𝓼,sum_insert → 𝓿,mem_sigma → 𝔃,sum_range_succ' → 𝔅,card_union_le → 𝔈,sum_fiberwise_of_maps_to → 𝔖,mem_insert_self → 𝔥,card_biUnion_le → 𝔦,univ → 𝔪,card → 𝔫,sum_range_sub → 𝔭,disjoint_left → 𝔮,insert_erase → 𝔱,induction_on → 𝔲,erase_subset → 𝔳,sum_subset → 𝔵,sum_image → 𝔹,mem_image → 𝔾,sum_union_inter → 𝕘,sum_sub_distrib → 𝕙,sum_sigma' → 𝕚,sum_bij → 𝕛,sum_Ico_succ_top → 𝕜,single_le_sum → 𝕝,prod_pow_eq_pow_sum → 𝕞,prod_pos → 𝕟,prod_le_prod' → 𝕠,prod_le_prod → 𝕡,prod_insert → 𝕢,prod_dvd_prod_of_subset → 𝕣,prod_div_distrib → 𝕤,prod_const_one → 𝕥,prod_const → 𝕦,prod_congr → 𝕧,prod_add → 𝕨,mul_prod_erase → 𝕩,mem_insert_of_mem → 𝕪,inter_eq_right → 𝕫,insert_subset → 𝕬,insert_eq_of_mem → 𝕭,filter_union → 𝕮,filter_true_of_mem → 𝕯,filter_subset_filter → 𝕰,filter_mem_eq_inter → 𝕱,filter_eq_empty_iff → 𝕲,erase_subset_erase → 𝕳,erase_insert → 𝕴,dvd_prod_of_mem → 𝕵,card_union_of_disjoint → 𝕶,card_range → 𝕷,card_powersetCard → 𝕸,card_insert_of_notMem → 𝕹,card_filter_add_card_filter_not → 𝕺,card_erase_of_mem → 𝕻,card_eq_sum_card_fiberwise → 𝕼,biUnion_insert → 𝕽,abs_sum_le_sum_abs → 𝕾,Ico_eq_empty → 𝕿
open Function renaming comp_apply → 𝔨
open Nat renaming primesLE → 𝒪,cast_nonneg → 𝒳,mul_le_mul_left → 𝓀,mem_primesLE → 𝓃,pow_le_pow_right → 𝓇,lt_floor_add_one → 𝓊,cast_div_le → 𝓑,eq_zero_or_pos → 𝓓,floor_le → 𝓖,le_of_dvd → 𝓗,mul_pos → 𝓘,prime_of_mem_primeFactors → 𝓙,dvd_of_mem_divisors → 𝓛,le_mul_of_pos_left → 𝓢,cast_sub → 𝓧,one_le_iff_ne_zero → 𝓫,dvd_of_mem_primeFactors → 𝓬,support_factorization → 𝓯,pos_of_ne_zero → 𝓲,Coprime → 𝓳,cast_one → 𝓵,factorial_pos → 𝓶,le_div_iff_mul_le → 𝓷,Ioc_filter_dvd_card_eq_div → 𝓸,mem_primeFactors → 𝓹,mul_div_cancel' → 𝓻,le_floor → 𝓽,zero_le → 𝔁,gcd_dvd_right → 𝔂,lt_pow_succ_log_self → 𝔄,pos_of_dvd_of_pos → 𝔉,choose_zero_right → 𝔊,Prime → 𝔐,pow_log_le_self → 𝔒,ceil_lt_add_one → 𝔓,log_mono_right → 𝔔,cast_pos → 𝔘,cast_mul → 𝔙,card_Ioc → 𝔚,ceil_eq_zero → 𝔜,lt_of_mul_lt_mul_left → 𝔤,cast_zero → 𝔧,gcd_pos_of_pos_left → 𝔬,lt_or_ge → 𝔯,div_div_eq_div_mul → 𝔰,le_ceil → 𝔴,pow_le_pow_left → 𝔸,lt_of_le_of_lt → 𝕁,factorial_succ → 𝕂,coprime_primes → 𝕃,primesLE_mono → 𝕆,le_induction → 𝕊,gcd_dvd_left → 𝕌,le_self_pow → 𝕍,cast_add → 𝕔
open Nat.Prime renaming factorization_pos_of_dvd → 𝔍,dvd_factorial → 𝕗
open Real renaming log → 𝒜,exp → 𝒞,log_nonneg → 𝒦,log_le_log → 𝒬,rpow_le_rpow_of_nonpos → 𝒰,rpow_le_rpow_of_exponent_le → 𝒱,rpow_natCast → 𝒲,log_pos → 𝒴,rpow_le_rpow → 𝒶,rpow_add → 𝒷,rpow_mul → 𝒸,rpow_nonneg → 𝒹,rpow_pos_of_pos → 𝒻,add_one_le_exp → 𝒾,exp_pos → 𝒿,tendsto_log_atTop → 𝓈,rpow_def_of_pos → 𝓉,log_pow → 𝓌,log_exp → 𝓎,exp_one_lt_d9 → 𝓏,exp_neg → 𝓔,exp_le_exp → 𝓚,mul_rpow → 𝓠,div_rpow → 𝓡,sqrt_nonneg → 𝓣,hasDerivAt_rpow_const → 𝓦,rpow_one → 𝓨,exp_log → 𝓭,exp_add → 𝓮,rpow_neg → 𝓰,sqrt → 𝓱,log_mul → 𝓴,exp_one_gt_d9 → 𝓾,rpow_neg_one → 𝔀,log_div → 𝔇,zero_rpow → 𝔎,rpow_zero → 𝔏,log_rpow → 𝔑,sqrt_sq → 𝔗,one_le_rpow → 𝔛,pow_div_factorial_le_exp → 𝔞,log_le_sub_one_of_pos → 𝔟,one_rpow → 𝔢,exp_zero → 𝔣,le_sqrt → 𝔩,log_two_lt_d9 → 𝔶,log_two_gt_d9 → 𝔷,sqrt_le_sqrt → 𝕀,exp_nat_mul → 𝕄,sqrt_lt' → 𝕎,sqrt_div → 𝕏,rpow_sub → 𝕐,sq_sqrt → 𝕒,log_one → 𝕓,summable_nat_rpow_inv → 𝖂,summable_nat_pow_inv → 𝖃,rpow_lt_rpow_of_exponent_lt → 𝖄,one_sub_inv_le_log_of_pos → 𝖅,log_zero → 𝖆,log_nat_eq_sum_factorization → 𝖇,log_lt_log → 𝖈,log_le_rpow_div → 𝖉,inv_rpow → 𝖊,exp_sum → 𝖋,dist_eq → 𝖌
open Set renaming Ioo_subset_Icc_self → 𝓪


/-!
Proof of hypothesis H2 of reduction `Erdos1100.erdos_1100.variants.normal_order.R1`
(Erdős–Tenenbaum 1989, Section 4, (4.5): normal-order upper bound on the number
`W^<(n, α)` of non-consecutive close coprime divisor pairs).

Strategy:
1. Mertens' first and second theorems (telescoping boilerplate adapted from
   `Erdos1100.erdos_1100.variants.normal_order.R1.H4`, crediting `@marcusbuffett`
   and `@senamakel`) + Turán–Kubilius variance.
2. Even-order Bonferroni short-interval upper bound for `∑_{A < m ≤ B} 3^(-Ω(m, d))`
   and dyadic-shell upper bound for `∑_{2^j < m ≤ 2^(j+1)} 3^(-Ω(m)) / m`.
3. Uniform truncated-`Ω` upper bound on a density-1 set via Turán–Kubilius at a
   constant number of checkpoints + bounded square-divisor excess.
4. Five-variable divisor factorization `n = k * a * b * u * x * y'` with weight
   `3^(-Ω(n, d)) * (log(3d))^(log 3)`, four-case split (`k ≥ N^(1/8)`, `a ≥ N^(1/9)`,
   `b ≥ N^(1/9)`, `u ≥ N^(1/9)`), and Markov's inequality.
-/

namespace OMA.Erdos1100H2

open Filter Finset Real ArithmeticFunction
open scoped Classical BigOperators Topology

/-! ### Part 1: Mertens First & Second Theorems -/

private lemma log_factorial_eq_sum (N : ℕ) :
    𝒜        (N.factorial : ℝ) =
      ∑ p ∈ 𝒪            N, ((N.factorial.factorization p : ℕ) : ℝ) * 𝒜        p := by
  rw [𝖇                                ]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [𝓯                        , 𝓹                   ] at hp
    rw [𝓃               ]
    exact ⟨(𝕗                       hp.1).1 hp.2.1, hp.1⟩
  · intro p _; simp

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  simpa using 𝕝                    (f := fun i => N / p ^ i) (fun _ _ => 𝔁           _) h1

private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

private lemma log_factorial_le (N : ℕ) : 𝒜        (N.factorial : ℝ) ≤ N * 𝒜        N := by
  rcases 𝓓                  N with rfl | hN
  · simp
  rw [← 𝓌           ]
  apply 𝒬               (by exact_mod_cast 𝓶                 N)
  exact_mod_cast Nat.factorial_le_pow N

private lemma log_factorial_ge (N : ℕ) : N * 𝒜        N - N ≤ 𝒜        (N.factorial : ℝ) := by
  rcases 𝓓                  N with rfl | hN
  · simp
  have h := 𝔞                             (N : ℝ) (𝒳               N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast 𝓶                 N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := 𝒬               (by positivity) h
  rw [𝓎           , 𝔇            hNp.ne' hf.ne', 𝓌           ] at h2
  linarith

private lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (𝖂.mpr                          (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases 𝔯            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (𝒦               (by linarith)); nlinarith
  · rcases 𝔯            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : 𝒜        n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        𝖉                    hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← 𝒷             hn]; norm_num; ring
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ 𝒜        n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (𝒦               (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

private lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ 𝒪            N, 𝒜        p / p ≤ 𝒜        N + 𝒜        4 := by
  rcases 𝓓                  N with rfl | hN
  · simp only [Nat.primesLE_zero, 𝓒               , 𝔧            , 𝖆            , zero_add]
    exact 𝒦               (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ 𝒪            N, 𝒜        p * ((N : ℝ) / p - 1) ≤ 𝒜        (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply 𝒢                
    intro p hp
    have hpp := (𝓃.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒦               (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ 𝒪            N, 𝒜        p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ 𝒪            N, 𝒜        p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, 𝒯             , ← 𝕙                     ]
    exact 𝒥                rfl fun p _ => by ring
  have hth := Chebyshev.theta_le_log4_mul_x (𝒳               N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  exact le_of_mul_le_mul_left (by nlinarith) hNr

private noncomputable def primePowerConst : ℝ :=
  ∑' n : ℕ, 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))

private lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases 𝔯            n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (𝒦               (by linarith)); nlinarith

private lemma sum_log_div_ge_nat (N : ℕ) :
    𝒜        N - 1 - primePowerConst ≤ ∑ p ∈ 𝒪            N, 𝒜        p / p := by
  rcases 𝓓                  N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢; linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : 𝒜        (N.factorial : ℝ) ≤
      ∑ p ∈ 𝒪            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply 𝒢                
    intro p hp
    have hpp := (𝓃.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒦               (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := 𝓑              
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [𝓧            hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hsplit : ∑ p ∈ 𝒪            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ 𝒪            N, 𝒜        p / p +
        ∑ p ∈ 𝒪            N, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← 𝓋                     , 𝒯             ]
    exact 𝒥                rfl fun p _ => by ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (𝒪            N)
  have hf := log_factorial_ge N
  exact le_of_mul_le_mul_left (by nlinarith) hNr

private noncomputable def mertens1Const : ℝ := 𝒜        4 + 1 + primePowerConst

private lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ 𝒪            N, 𝒜        p / p - 𝒜        N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 : 0 ≤ primePowerConst := by simpa using sum_log_div_mul_sub_one_le ∅
  have h4 : 0 ≤ 𝒜        4 := 𝒦               (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

private lemma sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒪            (N + 1), f p =
      (∑ p ∈ 𝒪            N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [𝓿                , add_comm]
    intro hm; have := (𝓃.mp                hm).1; omega
  · simp

private lemma recip_step (N : ℕ) :
    (∑ p ∈ 𝒪            (N + 1), (1 : ℝ) / p) - ∑ p ∈ 𝒪            N, (1 : ℝ) / p =
      ((∑ p ∈ 𝒪            (N + 1), 𝒜        p / p) - ∑ p ∈ 𝒪            N, 𝒜        p / p) /
        𝒜        ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < 𝒜        ((N + 1 : ℕ) : ℝ) := 𝒴            (by exact_mod_cast h.one_lt)
    field_simp; ring
  · simp

private lemma abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (𝒜        b - 𝒜        a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : 𝒜        b - 𝒜        a = 𝒜        (b / a) := (𝔇            hb.ne' ha.ne').symm
  have hup := 𝔟                          hq
  have hlo := 𝖅                              hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]; constructor <;> nlinarith

private noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ 𝒪            N, (1 : ℝ) / p) - 𝒜        (𝒜        N) -
    ((∑ p ∈ 𝒪            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N

private lemma mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / 𝒜        N - 1 / 𝒜        ((N + 1 : ℕ) : ℝ)) := by
  set a := 𝒜        N
  set b := 𝒜        ((N + 1 : ℕ) : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := 𝒴            (by linarith)
  have hab : a ≤ b := 𝒬               (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = 𝒜        (((N + 1 : ℕ) : ℝ) / N) :=
      (𝔇            (by positivity) (by positivity)).symm
    have h2 := 𝔟                          (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast; rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; linarith
    linarith
  set S0 := ∑ p ∈ 𝒪            N, 𝒜        p / p
  set S1 := ∑ p ∈ 𝒪            (N + 1), 𝒜        p / p
  set F0 := ∑ p ∈ 𝒪            N, (1 : ℝ) / p
  set F1 := ∑ p ∈ 𝒪            (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (𝒜        b - 𝒜        a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (𝒜        b - 𝒜        a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]; ring
    rw [e, hstep]; field_simp; ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (𝒜        b - 𝒜        a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (𝒜        b - 𝒜        a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]; gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

private lemma mertensG_diff (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    |mertensG n - mertensG m| ≤ (mertens1Const + 1) * (1 / 𝒜        m - 1 / 𝒜        n) := by
  induction n, hn using 𝕊                with
  | base => simp
  | succ n hn ih =>
    calc |mertensG (n + 1) - mertensG m|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG m)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG m| := abs_add_le _ _
      _ ≤ _ := add_le_add (mertensG_step n (hm.trans hn)) ih
      _ = _ := by ring

private lemma mertens_second_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n →
      |(∑ p ∈ 𝒪            n, (1 : ℝ) / p) - 𝒜        (𝒜        n)| ≤ C := by
  have hC0 : 0 ≤ mertens1Const := (abs_nonneg _).trans (abs_sum_log_div_sub_log_le_nat 2)
  have hlog3 : 0 < 𝒜        (3 : ℝ) := 𝒴            (by norm_num)
  refine ⟨|mertensG 3| + (mertens1Const + 1) / 𝒜        3 + mertens1Const / 𝒜        3,
    by positivity, fun n hn => ?_⟩
  have hlogn : 𝒜        3 ≤ 𝒜        (n : ℝ) :=
    𝒬               (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < 𝒜        (n : ℝ) := lt_of_lt_of_le hlog3 hlogn
  have hG := mertensG_diff 3 n (by decide) hn
  have hR : |((∑ p ∈ 𝒪            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n| ≤
      mertens1Const / 𝒜        3 := by
    rw [abs_div, abs_of_pos hlogn_pos]
    calc |∑ p ∈ 𝒪            n, 𝒜        p / p - 𝒜        n| / 𝒜        n
        ≤ mertens1Const / 𝒜        n := div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat n) hlogn_pos.le
      _ ≤ mertens1Const / 𝒜        3 := div_le_div_of_nonneg_left hC0 hlog3 hlogn
  have h1 : (∑ p ∈ 𝒪            n, (1 : ℝ) / p) - 𝒜        (𝒜        n) =
      (mertensG n - mertensG 3) + mertensG 3 +
        ((∑ p ∈ 𝒪            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n := by
    simp only [mertensG]; ring
  have hG2 : (mertens1Const + 1) * (1 / 𝒜        3 - 1 / 𝒜        n) ≤
      (mertens1Const + 1) / 𝒜        3 := by
    rw [mul_sub, mul_one_div]
    have : 0 ≤ (mertens1Const + 1) * (1 / 𝒜        n) := by positivity
    linarith
  rw [h1]
  calc |(mertensG n - mertensG 3) + mertensG 3 +
          ((∑ p ∈ 𝒪            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n|
      ≤ |(mertensG n - mertensG 3) + mertensG 3| +
          |((∑ p ∈ 𝒪            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n| := abs_add_le _ _
    _ ≤ |mertensG n - mertensG 3| + |mertensG 3| +
          |((∑ p ∈ 𝒪            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n| := by
        linarith [abs_add_le (mertensG n - mertensG 3) (mertensG 3)]
    _ ≤ (mertens1Const + 1) / 𝒜        3 + |mertensG 3| + mertens1Const / 𝒜        3 := by
        linarith
    _ = _ := by ring

/-! ### Part 2: Even-Order Bonferroni Short-Interval Bound -/

/-- Partial binomial expansion `∑_{k ≤ m} C(s, k) (-t)^k`. -/
private def bonfSum (s m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), (s.choose k : ℝ) * (-t) ^ k

private lemma bonfSum_succ (s m : ℕ) (t : ℝ) :
    bonfSum (s + 1) (m + 1) t = bonfSum s (m + 1) t - t * bonfSum s m t := by
  unfold bonfSum
  rw [𝔅                     ]
  simp only [𝔊                    , 𝓵           , pow_zero, mul_one]
  have h1 : ∑ k ∈ range (m + 1), ((s + 1).choose (k + 1) : ℝ) * (-t) ^ (k + 1) =
      ∑ k ∈ range (m + 1), (s.choose (k + 1) : ℝ) * (-t) ^ (k + 1) +
      ∑ k ∈ range (m + 1), (s.choose k : ℝ) * (-t) ^ (k + 1) := by
    rw [← 𝓋                     ]
    refine 𝒥                rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, 𝕔           ]; ring
  rw [h1]
  have h2 : ∑ k ∈ range (m + 1), (s.choose (k + 1) : ℝ) * (-t) ^ (k + 1) + 1 =
      ∑ k ∈ range (m + 2), (s.choose k : ℝ) * (-t) ^ k := by
    symm
    rw [𝔅                     ]
    simp only [𝔊                    , 𝓵           , pow_zero, mul_one]
  have h3 : ∑ k ∈ range (m + 1), (s.choose k : ℝ) * (-t) ^ (k + 1) =
      -t * ∑ k ∈ range (m + 1), (s.choose k : ℝ) * (-t) ^ k := by
    rw [𝒯             ]
    refine 𝒥                rfl fun k _ => by rw [pow_succ]; ring
  linarith

private lemma bonf_alt_sign (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ s m : ℕ,
      (Even m → (1 - t) ^ s ≤ bonfSum s m t) ∧
      (Odd m → bonfSum s m t ≤ (1 - t) ^ s) := by
  intro s
  induction s with
  | zero =>
    intro m
    have h0 : bonfSum 0 m t = 1 := by
      unfold bonfSum
      rw [𝔅                     ]
      simp only [𝔊                    , 𝓵           , pow_zero, mul_one]
      have : ∑ k ∈ range m, ((0 : ℕ).choose (k + 1) : ℝ) * (-t) ^ (k + 1) = 0 := by
        refine 𝓆                  fun k _ => ?_
        simp [Nat.choose_zero_succ]
      linarith
    rw [h0, pow_zero]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | succ s ih =>
    intro m
    cases m with
    | zero =>
      constructor
      · intro _
        have h0 : bonfSum (s + 1) 0 t = 1 := by simp [bonfSum]
        rw [h0]
        exact pow_le_one₀ (by linarith) (by linarith)
      · intro hodd; exact absurd hodd (by decide)
    | succ m =>
      rw [bonfSum_succ]
      constructor
      · intro heven
        have hodd : Odd m := by
          obtain ⟨r, hr⟩ := heven
          exact ⟨r - 1, by omega⟩
        have h1 := (ih (m + 1)).1 heven
        have h2 := (ih m).2 hodd
        have hmul := mul_le_mul_of_nonneg_left h2 ht0
        rw [pow_succ]; nlinarith
      · intro hodd
        have heven : Even m := by
          obtain ⟨r, hr⟩ := hodd
          exact ⟨r, by omega⟩
        have h1 := (ih (m + 1)).2 hodd
        have h2 := (ih m).1 heven
        have hmul := mul_le_mul_of_nonneg_left h2 ht0
        rw [pow_succ]; nlinarith

/-- Truncated prime-factor multiplicity `Ω(n, z) = ∑_{p | n, p ≤ z} v_p(n)`. -/
private def omegaTrunc (n z : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (· ≤ z), n.factorization p

private lemma omegaTrunc_mono_right {n z₁ z₂ : ℕ} (h : z₁ ≤ z₂) :
    omegaTrunc n z₁ ≤ omegaTrunc n z₂ := by
  unfold omegaTrunc
  exact 𝒩                                    
    (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans h⟩)
    (fun _ _ _ => 𝔁           _)

private lemma omegaTrunc_le_cardFactors (n z : ℕ) : omegaTrunc n z ≤ cardFactors n := by
  unfold omegaTrunc
  rw [cardFactors_eq_sum_factorization]
  exact 𝒩                                     (filter_subset _ _) (fun _ _ _ => 𝔁           _)

private lemma omegaTrunc_eq_cardFactors_of_le {n z : ℕ} (hn : n ≠ 0) (hz : n ≤ z) :
    omegaTrunc n z = cardFactors n := by
  unfold omegaTrunc
  rw [cardFactors_eq_sum_factorization]
  congr 1
  exact 𝕯                         fun p hp =>
    (𝓗             (𝓲                  hn) (𝓬                           hp)).trans hz

private lemma omegaTrunc_mul {a b z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaTrunc (a * b) z = omegaTrunc a z + omegaTrunc b z := by
  unfold omegaTrunc
  have hsub : (a * b).primeFactors.filter (· ≤ z) =
      a.primeFactors.filter (· ≤ z) ∪ b.primeFactors.filter (· ≤ z) := by
    ext p; simp [Nat.primeFactors_mul ha hb]; tauto
  rw [hsub]
  have hfac : ∀ p, (a * b).factorization p = a.factorization p + b.factorization p := fun p => by
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  simp_rw [hfac, 𝓋                     ]
  congr 1
  · rw [← 𝔵                 subset_union_left]
    intro p hpu hp
    rw [mem_filter, not_and_or] at hp
    rcases hp with hna | hnz
    · exact Finsupp.notMem_support_iff.mp (by rwa [𝓯                        ])
    · exfalso; exact hnz (by rcases mem_union.mp hpu with h1 | h2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2)
  · rw [← 𝔵                 subset_union_right]
    intro p hpu hp
    rw [mem_filter, not_and_or] at hp
    rcases hp with hnb | hnz
    · exact Finsupp.notMem_support_iff.mp (by rwa [𝓯                        ])
    · exfalso; exact hnz (by rcases mem_union.mp hpu with h1 | h2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2)

private lemma card_primeFactors_filter_le_omegaTrunc (n z : ℕ) :
    (n.primeFactors.filter (· ≤ z)).card ≤ omegaTrunc n z := by
  unfold omegaTrunc
  calc (n.primeFactors.filter (· ≤ z)).card
      = ∑ _p ∈ n.primeFactors.filter (· ≤ z), 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.filter (· ≤ z), n.factorization p := by
        refine 𝒢                 fun p hp => ?_
        have hpf := (mem_filter.mp hp).1
        exact 𝔍                                  (𝓙                             hpf)
          (𝓹.mp                    hpf).2.2
          (𝓬                           hpf)

/-- For any `m ≥ 1`, `z`, and `r`, `3^(-Ω(m, z)) ≤ ∑_{S ⊆ primesLE z, |S| ≤ 2r, (∏ S) | m} (-2/3)^|S|`. -/
private lemma third_pow_omegaTrunc_le_bonf {m : ℕ} (hm : 0 < m) (z r : ℕ) :
    (1 / 3 : ℝ) ^ omegaTrunc m z ≤
      ∑ S ∈ (𝒪            z).powerset.filter (fun S => S.card ≤ 2 * r),
        if (∏ p ∈ S, p) ∣ m then (-(2 / 3 : ℝ)) ^ S.card else 0 := by
  set Q := m.primeFactors.filter (· ≤ z)
  have hQsub : Q ⊆ 𝒪            z := by
    intro p hp
    rw [𝓃               ]
    exact ⟨(mem_filter.mp hp).2, 𝓙                             (mem_filter.mp hp).1⟩
  have hle1 : (1 / 3 : ℝ) ^ omegaTrunc m z ≤ (1 - 2 / 3 : ℝ) ^ Q.card := by
    rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_primeFactors_filter_le_omegaTrunc m z)
  have hbonf := (bonf_alt_sign (2 / 3) (by norm_num) (by norm_num) Q.card (2 * r)).1 ⟨r, by ring⟩
  refine hle1.trans (hbonf.trans ?_)
  have hdvd_iff : ∀ S ∈ (𝒪            z).powerset, (∏ p ∈ S, p) ∣ m ↔ S ⊆ Q := by
    intro S hS
    have hSp : ∀ p ∈ S, p.Prime ∧ p ≤ z := fun p hp => by
      have := 𝓃.mp                (mem_powerset.mp hS hp)
      exact ⟨this.2, this.1⟩
    constructor
    · intro hdvd p hp
      exact mem_filter.mpr ⟨𝓹.mpr                   
        ⟨(hSp p hp).1, (𝕵                      _ hp).trans hdvd, hm.ne'⟩, (hSp p hp).2⟩
    · intro hsub
      have hprod_dvd : ∀ T : Finset ℕ, T ⊆ Q → (∏ p ∈ T, p) ∣ m := by
        intro T
        induction T using 𝔲                   with
        | empty => intro _; simp
        | insert p T hpT ih =>
          intro hTQ
          rw [𝕢                  hpT]
          have hpQ : p ∈ Q := hTQ (𝔥                      p T)
          have hTQ' : T ⊆ Q := fun q hq => hTQ (𝕪                        hq)
          have hp_pr : p.Prime := 𝓙                             (mem_filter.mp hpQ).1
          have hcop : 𝓳           p (∏ q ∈ T, q) := 𝓳.prod_right           fun q hq =>
            (𝕃                  hp_pr (𝓙                             (mem_filter.mp (hTQ' hq)).1)).mpr
              (fun h => hpT (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (𝓬                           (mem_filter.mp hpQ).1) (ih hTQ')
      exact hprod_dvd S hsub
  rw [← 𝒽                ]
  have hfilt : ((𝒪            z).powerset.filter (fun S => S.card ≤ 2 * r)).filter
      (fun S => (∏ p ∈ S, p) ∣ m) = Q.powerset.filter (fun S => S.card ≤ 2 * r) := by
    ext S
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hSz, hcard⟩, hdvd⟩
      exact ⟨(hdvd_iff S (mem_powerset.mpr hSz)).mp hdvd, hcard⟩
    · rintro ⟨hSQ, hcard⟩
      have hSz : S ⊆ 𝒪            z := hSQ.trans hQsub
      exact ⟨⟨hSz, hcard⟩, (hdvd_iff S (mem_powerset.mpr hSz)).mpr hSQ⟩
  rw [hfilt]
  unfold bonfSum
  have hgroup := 𝔖                              
    (s := Q.powerset.filter (fun S => S.card ≤ 2 * r))
    (t := range (2 * r + 1))
    (g := 𝔫          )
    (fun S hS => mem_range.mpr (by have := (mem_filter.mp hS).2; omega))
    (fun S => (-(2 / 3 : ℝ)) ^ S.card)
  rw [← hgroup]
  refine le_of_eq (𝒥                rfl fun k hk => ?_)
  have hfib : (Q.powerset.filter (fun S => S.card ≤ 2 * r)).filter (fun S => S.card = k) =
      Q.powersetCard k := by
    ext S
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    have hk' := mem_range.mp hk
    constructor
    · rintro ⟨⟨hSQ, _⟩, rfl⟩; exact ⟨hSQ, rfl⟩
    · rintro ⟨hSQ, rfl⟩; exact ⟨⟨hSQ, by omega⟩, rfl⟩
  rw [hfib]
  trans ∑ _S ∈ Q.powersetCard k, (-(2 / 3 : ℝ)) ^ k
  · rw [𝓩               , 𝕸                       , nsmul_eq_mul]
  · exact 𝒥                rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]

/-- Subset-product identity `∏_{p ∈ P} (1 - t/p) = ∑_{S ⊆ P} (-t)^|S| / ∏ S`. -/
private lemma prod_one_sub_div_eq_sum_powerset (P : Finset ℕ) (t : ℝ) :
    ∏ p ∈ P, (1 - t / (p : ℝ)) =
      ∑ S ∈ P.powerset, (-t) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) := by
  have h := 𝕨               (fun p : ℕ => (-t) / (p : ℝ)) (fun _ : ℕ => (1 : ℝ)) P
  have hl : ∏ p ∈ P, (1 - t / (p : ℝ)) = ∏ p ∈ P, ((-t) / (p : ℝ) + (1 : ℝ)) :=
    𝕧                 rfl fun p _ => by ring
  rw [hl, h]
  refine 𝒥                rfl fun S _ => ?_
  rw [𝕥                    , mul_one, 𝕤                      , 𝕦                , Nat.cast_prod]

/-- Tail of `∑_{S ⊆ P, |S| > m} t^|S| / ∏ S` bounded by `∑_{k > m} (t * ∑_{p ∈ P} 1/p)^k / k!`. -/
private lemma sum_powersetCard_div_prod_le (P : Finset ℕ) (k : ℕ) :
    ∑ S ∈ P.powersetCard k, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast 𝓶                 k
  rw [le_div_iff₀ hfac_pos]
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1 : ℝ) * ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
        ∑ p ∈ P, ((1 : ℝ) / p) * ∑ T ∈ (P.erase p).powersetCard k,
          (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ) := by
      have hLHS : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
          ∑ S ∈ P.powersetCard (k + 1), ∑ _p ∈ S, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) := by
        rw [𝒯             ]
        refine 𝒥                rfl fun S hS => ?_
        rw [𝓩               , (mem_powersetCard.mp hS).2, nsmul_eq_mul]
      rw [show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, hLHS]
      have hpair : ∑ S ∈ P.powersetCard (k + 1), ∑ _p ∈ S, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) =
          ∑ p ∈ P, ∑ S ∈ (P.powersetCard (k + 1)).filter (p ∈ ·),
            (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) := by
        have h1 : ∀ S ∈ P.powersetCard (k + 1),
            ∑ _p ∈ S, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) =
            ∑ p ∈ P, if p ∈ S then (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) else 0 := by
          intro S hS
          rw [← 𝒽                , 𝕱                         ,
            𝕫.mpr                     (mem_powersetCard.mp hS).1]
        rw [𝒥                rfl h1, 𝒵              ]
        exact 𝒥                rfl fun p _ => (𝒽                 _ _).symm
      rw [hpair]
      refine 𝒥                rfl fun p hp => ?_
      rw [𝒯             ]
      refine 𝕛              (fun S _ => S.erase p) ?_ ?_ ?_ ?_
      · intro S hS
        rw [mem_filter, mem_powersetCard] at hS
        rw [mem_powersetCard]
        exact ⟨𝕳                         p hS.1.1, by rw [𝕻                        hS.2, hS.1.2]; simp⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [mem_filter] at hS₁ hS₂
        rw [← 𝔱                   hS₁.2, ← 𝔱                   hS₂.2, heq]
      · intro T hT
        rw [mem_powersetCard] at hT
        have hpT : p ∉ T := fun h => (mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert p T, ?_, 𝕴                   hpT⟩
        rw [mem_filter, mem_powersetCard]
        exact ⟨⟨𝕬                    hp (hT.1.trans (𝔳                   p P)),
          by rw [𝕹                            hpT, hT.2]⟩, 𝔥                      p T⟩
      · intro S hS
        rw [mem_filter] at hS
        rw [← 𝕩                     S (fun q => q) hS.2, 𝔙           , one_div_mul_one_div]
    calc (∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) *
            ((k + 1).factorial : ℝ)
        = (k.factorial : ℝ) * ((k + 1 : ℝ) *
            ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
          rw [𝕂                 , 𝔙           , 𝕔           , 𝓵           ]; ring
      _ = (k.factorial : ℝ) * ∑ p ∈ P, ((1 : ℝ) / p) *
            ∑ T ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ) := by
          rw [hstep]
      _ = ∑ p ∈ P, ((1 : ℝ) / p) *
            ((∑ T ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) *
              (k.factorial : ℝ)) := by
          rw [𝒯             ]
          exact 𝒥                rfl fun p _ => by ring
      _ ≤ ∑ p ∈ P, ((1 : ℝ) / p) * (∑ q ∈ P.erase p, (1 : ℝ) / q) ^ k := by
          refine 𝒢                 fun p _ =>
            mul_le_mul_of_nonneg_left (ih (P.erase p) (by exact_mod_cast 𝓶                 k)) (by positivity)
      _ ≤ ∑ p ∈ P, ((1 : ℝ) / p) * (∑ q ∈ P, (1 : ℝ) / q) ^ k := by
          refine 𝒢                 fun p _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (𝓁                 fun _ _ => by positivity)
              (𝒩                                     (𝔳                   p P)
                (fun _ _ _ => by positivity)) k)
            (by positivity)
      _ = (∑ p ∈ P, (1 : ℝ) / p) ^ (k + 1) := by
          rw [← 𝓂             , pow_succ']

/-- Key Bonferroni short-interval sum bound for `3^(-Ω(m, z))`. -/
private lemma sum_Ioc_third_pow_omegaTrunc_le (A B z r : ℕ) (hAB : A ≤ B) :
    ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z ≤
      ((B - A : ℕ) : ℝ) *
        (𝒞        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) +
          ∑ k ∈ Ioc (2 * r) (𝒪            z).card,
            ((2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) ^ k / (k.factorial : ℝ)) +
      ((z + 1 : ℝ) ^ (2 * r)) := by
  set P := 𝒪            z
  set F := P.powerset.filter (fun S => S.card ≤ 2 * r)
  have h1 : ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z ≤
      ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card *
        (((Ioc A B).filter (fun m => (∏ p ∈ S, p) ∣ m)).card : ℝ) := by
    calc ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z
        ≤ ∑ m ∈ Ioc A B, ∑ S ∈ F,
            if (∏ p ∈ S, p) ∣ m then (-(2 / 3 : ℝ)) ^ S.card else 0 := by
          refine 𝒢                 fun m hm =>
            third_pow_omegaTrunc_le_bonf (𝕁                  (𝔁           A) (mem_Ioc.mp hm).1) z r
      _ = ∑ S ∈ F, ∑ m ∈ Ioc A B,
            if (∏ p ∈ S, p) ∣ m then (-(2 / 3 : ℝ)) ^ S.card else 0 := 𝒵              
      _ = _ := by
          refine 𝒥                rfl fun S _ => ?_
          rw [← 𝒽                , 𝓩               , nsmul_eq_mul, mul_comm]
  have hmult : ∀ d : ℕ, 0 < d →
      |(((Ioc A B).filter (fun m => d ∣ m)).card : ℝ) - ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
    intro d hd
    have hcard : ((Ioc A B).filter (fun m => d ∣ m)).card = B / d - A / d := by
      have hsplit : Ioc 0 B = Ioc 0 A ∪ Ioc A B := by
        ext x; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc 0 A) (Ioc A B) := by
        rw [𝔮                   ]; intro x hx hy
        simp only [mem_Ioc] at hx hy; omega
      have hfilt := congrArg (fun s => (s.filter (fun m => d ∣ m)).card) hsplit
      rw [𝕮                  , 𝕶                            
        (hdisj.mono (filter_subset _ _) (filter_subset _ _))] at hfilt
      simp only [𝓸                             ] at hfilt
      omega
    rw [hcard]
    have hAB_div : A / d ≤ B / d := Nat.div_le_div_right hAB
    rw [𝓧            hAB_div, 𝓧            hAB, sub_div]
    have hB1 : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / d := 𝓑              
    have hB0 : (B : ℝ) / d - 1 ≤ ((B / d : ℕ) : ℝ) := real_div_sub_one_le_nat_div B d hd
    have hA1 : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := 𝓑              
    have hA0 : (A : ℝ) / d - 1 ≤ ((A / d : ℕ) : ℝ) := real_div_sub_one_le_nat_div A d hd
    rw [abs_le]; constructor <;> linarith
  have h2 : ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card *
        (((Ioc A B).filter (fun m => (∏ p ∈ S, p) ∣ m)).card : ℝ) ≤
      ((B - A : ℕ) : ℝ) * ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) +
      (F.card : ℝ) := by
    have hterm : ∀ S ∈ F,
        (-(2 / 3 : ℝ)) ^ S.card * (((Ioc A B).filter (fun m => (∏ p ∈ S, p) ∣ m)).card : ℝ) ≤
        ((B - A : ℕ) : ℝ) * ((-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) + 1 := by
      intro S hS
      have hpos : 0 < ∏ p ∈ S, p := 𝕟               fun p hp =>
        (𝓃.mp                (mem_powerset.mp (mem_filter.mp hS).1 hp)).2.pos
      have hm := hmult (∏ p ∈ S, p) hpos
      have hpow : |(-(2 / 3 : ℝ)) ^ S.card| ≤ 1 := by
        rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hdiff : |(-(2 / 3 : ℝ)) ^ S.card *
          ((((Ioc A B).filter (fun m => (∏ p ∈ S, p) ∣ m)).card : ℝ) -
            ((B - A : ℕ) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ))| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg ((-(2 / 3 : ℝ)) ^ S.card)]
      have hle := (abs_le.mp hdiff).2
      linarith [show (-(2 / 3 : ℝ)) ^ S.card * (((B - A : ℕ) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) =
        ((B - A : ℕ) : ℝ) * ((-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) by ring]
    calc _ ≤ ∑ S ∈ F, (((B - A : ℕ) : ℝ) * ((-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) + 1) :=
          𝒢                 hterm
      _ = _ := by rw [𝓋                     , ← 𝒯             , 𝓩               , nsmul_eq_mul, mul_one]
  -- Bound the main sum via product + tail
  have hmain : ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      𝒞        (-(2 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) +
      ∑ k ∈ Ioc (2 * r) P.card, ((2 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) := by
    have hsplit : ∑ S ∈ P.powerset, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) =
        ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) +
        ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
          (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) :=
      (𝓜                                    _ _ _).symm
    have hprod : ∑ S ∈ P.powerset, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
        𝒞        (-(2 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
      rw [← prod_one_sub_div_eq_sum_powerset P (2 / 3), 𝒯             , 𝖋           ]
      refine 𝕡                   (fun p hp => ?_) (fun p _ => ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝓃.mp                hp).2.two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · have h := 𝒾                   (-(2 / 3 : ℝ) * ((1 : ℝ) / p))
        linarith [show -(2 / 3 : ℝ) * ((1 : ℝ) / p) + 1 = 1 - (2 / 3 : ℝ) / p by ring]
    have htail : |∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
        (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)| ≤
        ∑ k ∈ Ioc (2 * r) P.card, ((2 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) := by
      calc |∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
              (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)|
          ≤ ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
              |(-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)| := 𝕾                         _ _
        _ = ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
              (2 / 3 : ℝ) ^ S.card * ((1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
            refine 𝒥                rfl fun S _ => ?_
            rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
              abs_of_nonneg (𝒳               _), div_eq_mul_one_div]
        _ = ∑ k ∈ Ioc (2 * r) P.card,
              (2 / 3 : ℝ) ^ k * ∑ S ∈ P.powersetCard k, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
            have hgrp := 𝔖                              
              (s := P.powerset.filter (fun S => ¬ S.card ≤ 2 * r))
              (t := Ioc (2 * r) P.card)
              (g := 𝔫          )
              (fun S hS => mem_Ioc.mpr ⟨by have := (mem_filter.mp hS).2; omega,
                𝓐                   (mem_powerset.mp (mem_filter.mp hS).1)⟩)
              (fun S => (2 / 3 : ℝ) ^ S.card * ((1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)))
            rw [← hgrp]
            refine 𝒥                rfl fun k hk => ?_
            have hfib : (P.powerset.filter (fun S => ¬ S.card ≤ 2 * r)).filter (fun S => S.card = k) =
                P.powersetCard k := by
              ext S; simp only [mem_filter, mem_powerset, mem_powersetCard]
              have hk' := (mem_Ioc.mp hk).1
              constructor
              · rintro ⟨⟨hSP, _⟩, rfl⟩; exact ⟨hSP, rfl⟩
              · rintro ⟨hSP, rfl⟩; exact ⟨⟨hSP, by omega⟩, rfl⟩
            rw [hfib, 𝒯             ]
            exact 𝒥                rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
        _ ≤ ∑ k ∈ Ioc (2 * r) P.card,
              (2 / 3 : ℝ) ^ k * ((∑ p ∈ P, (1 : ℝ) / p) ^ k / (k.factorial : ℝ)) := by
            refine 𝒢                 fun k _ =>
              mul_le_mul_of_nonneg_left (sum_powersetCard_div_prod_le P k) (by positivity)
        _ = _ := by
            refine 𝒥                rfl fun k _ => by rw [mul_pow]; ring
    linarith [(abs_le.mp htail).1]
  -- Bound F.card ≤ (z + 1)^(2*r)
  have hFcard : (F.card : ℝ) ≤ (z + 1 : ℝ) ^ (2 * r) := by
    have hPcard : P.card ≤ z := by
      calc P.card ≤ (Ioc 0 z).card := 𝓐                   fun p hp =>
              mem_Ioc.mpr ⟨(𝓃.mp                hp).2.pos, (𝓃.mp                hp).1⟩
        _ = z := by simp
    have hFnat : F.card ≤ (z + 1) ^ (2 * r) := by
      have hgrp : F.card = ∑ k ∈ range (2 * r + 1), (P.powersetCard k).card := by
        have h1 := 𝕼                                
          (s := F) (t := range (2 * r + 1)) (f := 𝔫          )
          (fun S hS => mem_range.mpr (by have := (mem_filter.mp hS).2; omega))
        rw [h1]
        refine 𝒥                rfl fun k hk => ?_
        congr 1; ext S; simp only [F, mem_filter, mem_powerset, mem_powersetCard]
        have hk' := mem_range.mp hk
        constructor
        · rintro ⟨⟨hSP, _⟩, rfl⟩; exact ⟨hSP, rfl⟩
        · rintro ⟨hSP, rfl⟩; exact ⟨⟨hSP, by omega⟩, rfl⟩
      rw [hgrp]
      calc ∑ k ∈ range (2 * r + 1), (P.powersetCard k).card
          = ∑ k ∈ range (2 * r + 1), P.card.choose k := by simp
        _ ≤ ∑ k ∈ range (2 * r + 1), z ^ k := by
            refine 𝒢                 fun k _ => ?_
            exact (Nat.choose_le_choose k hPcard).trans (Nat.choose_le_pow z k)
        _ ≤ ∑ k ∈ range (2 * r + 1), (2 * r).choose k * z ^ k := by
            refine 𝒢                 fun k hk => ?_
            have hpos : 1 ≤ (2 * r).choose k := Nat.choose_pos (by have := mem_range.mp hk; omega)
            exact 𝓢                      _ hpos
        _ = (z + 1) ^ (2 * r) := by
            rw [add_pow]
            refine 𝒥                rfl fun k _ => by simp [mul_comm]
    exact_mod_cast hFnat
  have hBA_nn : (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) := 𝒳               _
  linarith [h1, h2, mul_le_mul_of_nonneg_left hmain hBA_nn, hFcard]

private lemma factorial_tail_bound {u : ℝ} (hu0 : 0 ≤ u) {K M : ℕ} (hK : 1 ≤ K)
    (huK : 6 * u ≤ (K : ℝ)) :
    ∑ k ∈ Ioc K M, u ^ k / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ K := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKfac : (0 : ℝ) < K.factorial := by exact_mod_cast 𝓶                 K
  have h1 : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ 𝒞        K :=
    𝔞                             (K : ℝ) hKpos.le K
  have hbase : u ^ K / (K.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ K := by
    have hpow : (u * 𝒞        1 / (K : ℝ)) ^ K ≤ (1 / 2 : ℝ) ^ K := by
      refine pow_le_pow_left₀ (by positivity) ?_ K
      rw [div_le_iff₀ hKpos]
      have he : 𝒞        1 < 3 := lt_trans 𝓏                  (by norm_num)
      nlinarith
    calc u ^ K / (K.factorial : ℝ)
        = (u / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := by
          rw [div_pow]; field_simp [hKpos.ne', hKfac.ne']
      _ ≤ (u / (K : ℝ)) ^ K * 𝒞        K :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (u * 𝒞        1 / (K : ℝ)) ^ K := by
          rw [show 𝒞        K = (𝒞        1) ^ K by rw [← 𝕄               , mul_one]]
          rw [← mul_pow]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ K := hpow
  have hterm : ∀ k ∈ Ioc K M, u ^ k / (k.factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ K * (1 / 6 : ℝ) ^ (k - K) := by
    intro k hk
    have hKk : K < k := (mem_Ioc.mp hk).1
    have hfac_ge : (K.factorial : ℝ) * (K : ℝ) ^ (k - K) ≤ (k.factorial : ℝ) := by
      have hnat : K.factorial * K ^ (k - K) ≤ k.factorial := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hKk.le
        rw [hj, Nat.add_sub_cancel_left]
        clear hKk hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← Nat.add_assoc, 𝕂                 , pow_succ]
          calc K.factorial * (K ^ j * K)
              = (K.factorial * K ^ j) * K := by ring
            _ ≤ (K + j).factorial * (K + j + 1) := Nat.mul_le_mul ih (show K ≤ K + j + 1 by omega)
            _ = (K + j + 1) * (K + j).factorial := by ring
      exact_mod_cast hnat
    have hu_le : u / (K : ℝ) ≤ 1 / 6 := by rw [div_le_iff₀ hKpos]; linarith
    have hk_eq : k = K + (k - K) := by omega
    calc u ^ k / (k.factorial : ℝ)
        = (u ^ K * u ^ (k - K)) / (k.factorial : ℝ) := by rw [← pow_add, ← hk_eq]
      _ ≤ (u ^ K * u ^ (k - K)) / ((K.factorial : ℝ) * (K : ℝ) ^ (k - K)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
      _ = (u ^ K / (K.factorial : ℝ)) * (u / (K : ℝ)) ^ (k - K) := by
          rw [div_pow]; field_simp [hKfac.ne', (pow_pos hKpos _).ne']
      _ ≤ (1 / 2 : ℝ) ^ K * (1 / 6 : ℝ) ^ (k - K) :=
          mul_le_mul hbase (pow_le_pow_left₀ (by positivity) hu_le _) (by positivity) (by positivity)
  calc ∑ k ∈ Ioc K M, u ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Ioc K M, (1 / 2 : ℝ) ^ K * (1 / 6 : ℝ) ^ (k - K) := 𝒢                 hterm
    _ = (1 / 2 : ℝ) ^ K * ∑ k ∈ Ioc K M, (1 / 6 : ℝ) ^ (k - K) := (𝒯              ..).symm
    _ ≤ (1 / 2 : ℝ) ^ K * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_le : ∑ k ∈ Ioc K M, (1 / 6 : ℝ) ^ (k - K) ≤
            ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ (j + 1) := by
          calc ∑ k ∈ Ioc K M, (1 / 6 : ℝ) ^ (k - K)
              = ∑ j ∈ (Ioc K M).image (fun k => k - K - 1), (1 / 6 : ℝ) ^ (j + 1) := by
                rw [𝔹                (fun a ha b hb h => by
                  have := (mem_Ioc.mp ha).1; have := (mem_Ioc.mp hb).1; omega)]
                refine 𝒥                rfl fun k hk => by have := (mem_Ioc.mp hk).1; congr 1; omega
            _ ≤ ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ (j + 1) :=
                𝒩                                     (fun j hj => by
                  obtain ⟨k, hk, rfl⟩ := 𝔾.mp                hj
                  rw [mem_range]; have := mem_Ioc.mp hk; omega) (fun _ _ _ => by positivity)
        have hgeom : ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ (j + 1) ≤ 1 := by
          have h1 : ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ (j + 1) =
              (1 / 6 : ℝ) * ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ j := by
            rw [𝒯             ]
            exact 𝒥                rfl fun j _ => by rw [pow_succ']
          rw [h1, geom_sum_eq (by norm_num : (1 / 6 : ℝ) ≠ 1)]
          have hpow : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ (M + 1) := by positivity
          have hnum : (1 / 6 : ℝ) ^ (M + 1) - 1 ≥ -1 := by linarith
          have hdiv : ((1 / 6 : ℝ) ^ (M + 1) - 1) / (1 / 6 - 1) ≤ 6 / 5 := by
            have : (1 / 6 : ℝ) - 1 = -(5 / 6) := by norm_num
            rw [this, div_neg, neg_le_iff_add_nonneg]
            linarith
          nlinarith
        exact hsum_le.trans hgeom
    _ = (1 / 2 : ℝ) ^ K := mul_one _

/-- Asymptotic cutoffs for choosing the Bonferroni parameters `r` and `z` at scale `B`. -/
private lemma bonf_asymptotic_cutoffs (η C_M : ℝ) (hη : 0 < η) (hCM0 : 0 ≤ C_M) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      let r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
      (32 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1)) ^ (2 / 3 : ℝ) ≤
        (𝒜        (3 * (B : ℝ))) ^ η ∧
      (4 : ℝ) ^ r * 𝒜        (3 * (B : ℝ)) ≤ (B : ℝ) ^ (1 / 4 : ℝ) ∧
      (4 : ℝ) ≤ (B : ℝ) ^ (1 / (16 * (r : ℝ))) ∧
      𝒜        (3 * (B : ℝ)) ≤ 2 * 𝒜        (B : ℝ) ∧
      𝒞        1 < 𝒜        (3 * (B : ℝ)) := by
  have hlogTop : Tendsto (fun B : ℕ => 𝒜        (B : ℝ)) atTop atTop :=
    𝓈.comp                      tendsto_natCast_atTop_atTop
  have hlog3Top : Tendsto (fun B : ℕ => 𝒜        (3 * (B : ℝ))) atTop atTop :=
    𝓈.comp                      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hllTop : Tendsto (fun B : ℕ => 𝒜        (𝒜        (3 * (B : ℝ)))) atTop atTop :=
    𝓈.comp                      hlog3Top
  have hev_rpow : ∀ᶠ B : ℕ in atTop,
      (32 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1)) ^ (2 / 3 : ℝ) ≤
        (𝒜        (3 * (B : ℝ))) ^ η := by
    have hlim : Tendsto (fun x : ℝ => (32 * (3 * (𝒜        x + C_M + 1) + 1)) / x ^ (3 * η / 2))
        atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ => 96 * (𝒜        x / x ^ (3 * η / 2))) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 * η / 2 by positivity)).tendsto_div_nhds_zero.const_mul 96
      have hb : Tendsto (fun x : ℝ => (96 * (C_M + 1) + 32) / x ^ (3 * η / 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
      refine (by simpa using ha.add hb : Tendsto (fun x : ℝ =>
        96 * (𝒜        x / x ^ (3 * η / 2)) + (96 * (C_M + 1) + 32) / x ^ (3 * η / 2)) atTop (nhds 0)).congr' ?_
      filter_upwards [𝓥                          (0 : ℝ)] with x _; ring
    filter_upwards [(hlim.comp hlog3Top).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hlog3Top.eventually_gt_atTop 1, hllTop.eventually_gt_atTop 0] with B hB h1 h2
    have hpos : 0 < (𝒜        (3 * (B : ℝ))) ^ (3 * η / 2) := 𝒻                    (by linarith) _
    have hlt := (div_lt_iff₀ hpos).mp hB
    calc (32 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1)) ^ (2 / 3 : ℝ)
        ≤ ((𝒜        (3 * (B : ℝ))) ^ (3 * η / 2)) ^ (2 / 3 : ℝ) :=
          𝒶                 (by positivity) (by linarith) (by norm_num)
      _ = (𝒜        (3 * (B : ℝ))) ^ η := by rw [← 𝒸             (by linarith)]; congr 1; ring
  have hev_err : ∀ᶠ B : ℕ in atTop,
      (4 : ℝ) ^ (⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊) * 𝒜        (3 * (B : ℝ)) ≤
        (B : ℝ) ^ (1 / 4 : ℝ) := by
    have hlim : Tendsto (fun B : ℕ =>
        (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4 + 1) / (B : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (𝒜        x) ^ (3 * 𝒜        4 + 1) / x ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
        have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 / 4 : ℝ) / (3 * 𝒜        4 + 1) by positivity)
        have ht := hlo.tendsto_div_nhds_zero.rpow_const (p := 3 * 𝒜        4 + 1) (Or.inr (by positivity))
        rw [𝔎              (by positivity)] at ht
        refine ht.congr' ?_
        filter_upwards [𝓥                          (1 : ℝ)] with x hx
        rw [𝓡             (𝒦               hx.le) (by positivity), ← 𝒸             (by linarith)]
        congr 2; field_simp
      have h3 : Tendsto (fun B : ℕ => 3 * (B : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      have hcomp := (h1.comp h3).const_mul ((3 : ℝ) ^ (1 / 4 : ℝ))
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [𝓅                          1] with B hB
      have hBp : (0 : ℝ) < B := by exact_mod_cast hB
      rw [𝔨                  , 𝓠             (by norm_num) hBp.le]; field_simp
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 𝒞        (-𝒜        4 * (3 * C_M + 4)))),
      hlog3Top.eventually_gt_atTop 1, 𝓅                          1] with B hB hlog1 hB1
    set r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
    have hr_le : (r : ℝ) ≤ 3 * 𝒜        (𝒜        (3 * (B : ℝ))) + (3 * C_M + 4) := by
      have := (𝔓                   (show (0 : ℝ) ≤ 3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) by
        have : 0 ≤ 𝒜        (𝒜        (3 * (B : ℝ))) := 𝒦               hlog1.le
        positivity)).le
      linarith
    have h4r : (4 : ℝ) ^ r ≤ 𝒞        (𝒜        4 * (3 * C_M + 4)) * (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4) := by
      have h1 : (4 : ℝ) ^ r = 𝒞        ((r : ℝ) * 𝒜        4) := by
        rw [← 𝒲                , 𝓉                    (by norm_num)]; ring_nf
      rw [h1, 𝓉                    (by linarith), ← 𝓮           ]
      apply 𝓚.mpr              
      have hlog4 : 0 < 𝒜        (4 : ℝ) := 𝒴            (by norm_num)
      nlinarith
    have hBp : (0 : ℝ) < (B : ℝ) ^ (1 / 4 : ℝ) := 𝒻                    (by exact_mod_cast hB1) _
    have hlt := (div_lt_iff₀ hBp).mp hB
    have hrpow_add : (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4) * 𝒜        (3 * (B : ℝ)) =
        (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4 + 1) := by
      rw [𝒷             (by linarith), 𝓨            ]
    have hexp_inv : 𝒞        (𝒜        4 * (3 * C_M + 4)) * 𝒞        (-𝒜        4 * (3 * C_M + 4)) = 1 := by
      rw [← 𝓮           ]; simp
    have hmul := mul_le_mul_of_nonneg_left hlt.le (𝒿            (𝒜        4 * (3 * C_M + 4))).le
    have hmul2 : 𝒞        (𝒜        4 * (3 * C_M + 4)) *
        (𝒞        (-𝒜        4 * (3 * C_M + 4)) * (B : ℝ) ^ (1 / 4 : ℝ)) = (B : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← mul_assoc, hexp_inv, one_mul]
    rw [hmul2] at hmul
    calc (4 : ℝ) ^ r * 𝒜        (3 * (B : ℝ))
        ≤ (𝒞        (𝒜        4 * (3 * C_M + 4)) * (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4)) *
            𝒜        (3 * (B : ℝ)) := mul_le_mul_of_nonneg_right h4r (by linarith)
      _ = 𝒞        (𝒜        4 * (3 * C_M + 4)) * (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4 + 1) := by
          rw [mul_assoc, hrpow_add]
      _ ≤ (B : ℝ) ^ (1 / 4 : ℝ) := hmul
  have hev_z : ∀ᶠ B : ℕ in atTop,
      let r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
      (4 : ℝ) ≤ (B : ℝ) ^ (1 / (16 * (r : ℝ))) ∧ 𝒜        (3 * (B : ℝ)) ≤ 2 * 𝒜        (B : ℝ) := by
    have hlim : Tendsto (fun B : ℕ =>
        𝒜        (B : ℝ) / (16 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1))) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => (16 * (3 * (𝒜        x + C_M + 1) + 1)) / x) atTop (nhds 0) := by
        have ha : Tendsto (fun x : ℝ => 48 * (𝒜        x / x)) atTop (nhds 0) := by
          have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.const_mul 48
          rw [mul_zero] at this
          refine this.congr' ?_
          filter_upwards [𝓥                          (0 : ℝ)] with x _; rw [𝓨            ]
        have hb : Tendsto (fun x : ℝ => (48 * (C_M + 1) + 16) / x) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine (by simpa using ha.add hb : Tendsto (fun x : ℝ =>
          48 * (𝒜        x / x) + (48 * (C_M + 1) + 16) / x) atTop (nhds 0)).congr' ?_
        filter_upwards [𝓥                          (0 : ℝ)] with x _; ring
      rw [𝖁                   ]
      intro M
      filter_upwards [(h1.comp hlog3Top).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 * max M 1)⁻¹)),
        hlogTop.eventually_gt_atTop (𝒜        3), hlog3Top.eventually_gt_atTop 1,
        hllTop.eventually_gt_atTop 0] with B hB hB3 hl1 hll0
      have hlog3_le : 𝒜        (3 * (B : ℝ)) ≤ 2 * 𝒜        (B : ℝ) := by
        have hBp : (0 : ℝ) < B := by
          by_contra h; push Not at h
          have : B = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
          subst this; simp at hB3; linarith [𝒴            (by norm_num : (1 : ℝ) < 3)]
        rw [𝓴            (by norm_num) hBp.ne']; linarith
      have hden_pos : 0 < 16 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1) := by positivity
      have hlt := (div_lt_iff₀ (by linarith : 0 < 𝒜        (3 * (B : ℝ)))).mp hB
      rw [le_div_iff₀ hden_pos]
      have hM1 : M ≤ max M 1 := le_max_left _ _
      have hposM : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h2 : 16 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1) * (2 * max M 1) ≤
          𝒜        (3 * (B : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hlt.le (show (0 : ℝ) ≤ 2 * max M 1 by positivity)
        have hinv : (2 * max M 1)⁻¹ * 𝒜        (3 * (B : ℝ)) * (2 * max M 1) = 𝒜        (3 * (B : ℝ)) := by
          field_simp [hposM.ne']
        linarith
      nlinarith
    filter_upwards [hlim.eventually_ge_atTop (𝒜        4), hlogTop.eventually_gt_atTop (𝒜        3),
      hlog3Top.eventually_gt_atTop 1, hllTop.eventually_gt_atTop 0, 𝓅                          3] with B hB hB3 hl1 hll0 hBge
    have hBp : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    set r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
    have hr_pos : (0 : ℝ) < r := by
      have : 1 ≤ r := 𝓫.mpr                      (fun h => by have := 𝔜.mp                h; linarith)
      exact_mod_cast this
    have hr_le : (r : ℝ) ≤ 3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1 :=
      (𝔓                   (by positivity)).le
    constructor
    · rw [𝓉                    hBp]
      calc (4 : ℝ) = 𝒞        (𝒜        4) := (𝓭            (by norm_num)).symm
        _ ≤ 𝒞        (𝒜        (B : ℝ) * (1 / (16 * (r : ℝ)))) := by
            apply 𝓚.mpr              
            rw [mul_one_div]
            exact hB.trans (div_le_div_of_nonneg_left (𝒦               (by exact_mod_cast (by omega : 1 ≤ B)))
              (by positivity) (by linarith))
    · rw [𝓴            (by norm_num) hBp.ne']; linarith
  obtain ⟨B₀, hB₀⟩ := 𝔡.mp                      
    (hev_rpow.and (hev_err.and (hev_z.and (hlog3Top.eventually_gt_atTop (𝒞        1)))))
  exact ⟨B₀, fun B hB => let ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hB₀ B hB; ⟨h1, h2, h3, h4, h5⟩⟩

set_option maxHeartbeats 400000 in
/-- Short-interval upper bound for `∑_{A < m ≤ B} 3^(-Ω(m, d))` when `B - A ≥ √B`. -/
private lemma short_interval_third_pow_omegaTrunc_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B d : ℕ, A < B → 1 ≤ d →
      (B : ℝ) ^ (1 / 2 : ℝ) ≤ ((B - A : ℕ) : ℝ) →
      ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d ≤
        C * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
  by_cases hη_big : 2 / 3 ≤ η
  · refine ⟨1, one_pos, fun A B d hAB hd _ => ?_⟩
    have hlog1 : 1 ≤ 𝒜        (3 * (min d B : ℕ)) := by
      have hm1 : (3 : ℝ) ≤ 3 * (min d B : ℕ) := by
        have : 1 ≤ min d B := le_min hd (by omega)
        exact_mod_cast (show 3 ≤ 3 * min d B by omega)
      have he : 𝒞        1 ≤ 3 := 𝓏.le.trans                  (by norm_num)
      simpa [𝓎           ] using 𝒬               (𝒿            1) (he.trans hm1)
    have hrpow : 1 ≤ (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
      𝔛                hlog1 (by linarith)
    calc ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d
        ≤ ∑ _m ∈ Ioc A B, (1 : ℝ) :=
          𝒢                 fun _ _ => pow_le_one₀ (by norm_num) (by norm_num)
      _ = ((B - A : ℕ) : ℝ) := by simp
      _ ≤ 1 * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
          nlinarith [show (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) by positivity]
  push_neg at hη_big
  obtain ⟨C_M, hCM0, hCM⟩ := mertens_second_bound
  obtain ⟨B₀, hB₀⟩ := bonf_asymptotic_cutoffs η C_M hη hCM0
  set C₀ : ℝ := max (2 * 𝒞        ((2 / 3 : ℝ) * C_M) + 2)
    ((𝒜        (3 * (max B₀ 3 : ℕ))) ^ (2 / 3 : ℝ))
  refine ⟨C₀, by positivity, fun A B d hAB hd hgap => ?_⟩
  by_cases hsmall : B < B₀ ∨ d < 3
  · have hmin_le : min d B ≤ max B₀ 3 := by omega
    have hlog_pos : 0 < 𝒜        (3 * (min d B : ℕ)) := by
      apply 𝒴           
      have : 1 ≤ min d B := le_min hd (by omega)
      exact_mod_cast (show 1 < 3 * min d B by omega)
    have hlog_le : 𝒜        (3 * (min d B : ℕ)) ≤ 𝒜        (3 * (max B₀ 3 : ℕ)) :=
      𝒬               (by have : 1 ≤ min d B := le_min hd (by omega); exact_mod_cast (show 0 < 3 * min d B by omega))
        (by exact_mod_cast 𝓀                   3 hmin_le)
    have hrpow_ge : (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (-(2 / 3 : ℝ)) ≤
        (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
      have h1 : (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (-(2 / 3 : ℝ)) ≤
          (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ)) :=
        𝒰                           hlog_pos hlog_le (by norm_num)
      have hlog1 : 1 ≤ 𝒜        (3 * (min d B : ℕ)) := by
        have hm1 : (3 : ℝ) ≤ 3 * (min d B : ℕ) := by
          have : 1 ≤ min d B := le_min hd (by omega)
          exact_mod_cast (show 3 ≤ 3 * min d B by omega)
        have he : 𝒞        1 ≤ 3 := 𝓏.le.trans                  (by norm_num)
        simpa [𝓎           ] using 𝒬               (𝒿            1) (he.trans hm1)
      exact h1.trans (𝒱                                hlog1 (by linarith))
    have hC0_ge : (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (2 / 3 : ℝ) ≤ C₀ := le_max_right _ _
    have hprod_ge : 1 ≤ C₀ * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
      have hlogM_pos : 0 < 𝒜        (3 * (max B₀ 3 : ℕ)) := lt_of_lt_of_le hlog_pos hlog_le
      calc (1 : ℝ) = (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (2 / 3 : ℝ) *
              (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (-(2 / 3 : ℝ)) := by
            rw [← 𝒷             hlogM_pos]; norm_num
        _ ≤ C₀ * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
            mul_le_mul hC0_ge hrpow_ge (by positivity) (by positivity)
    calc ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d
        ≤ ∑ _m ∈ Ioc A B, (1 : ℝ) :=
          𝒢                 fun _ _ => pow_le_one₀ (by norm_num) (by norm_num)
      _ = ((B - A : ℕ) : ℝ) := by simp
      _ ≤ ((B - A : ℕ) : ℝ) * (C₀ * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η)) :=
          le_mul_of_one_le_right (𝒳               _) hprod_ge
      _ = C₀ * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  push_neg at hsmall
  obtain ⟨hBge, hd3⟩ := hsmall
  obtain ⟨hrpow_B, herr_B, hz4, hlog3B2, hlog3_gt⟩ := hB₀ B hBge
  set r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
  set z₀ := ⌊(B : ℝ) ^ (1 / (8 * (r : ℝ)))⌋₊
  set z := min d z₀
  have hlog3B_pos : 0 < 𝒜        (3 * (B : ℝ)) := lt_trans (𝒿            1) hlog3_gt
  have hll_pos : 0 < 𝒜        (𝒜        (3 * (B : ℝ))) :=
    𝒴            (lt_trans (lt_trans (by norm_num : (1 : ℝ) < 2) (by linarith [𝓾                 ])) hlog3_gt)
  have hr_ge : 3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) ≤ (r : ℝ) := 𝔴           _
  have hr_pos : 1 ≤ r := 𝓫.mpr                      fun h => by
    have := 𝔜.mp                h; linarith
  have hBp : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hz₀_ge_sq : (B : ℝ) ^ (1 / (16 * (r : ℝ))) ≤ (z₀ : ℝ) := by
    have hsq : (B : ℝ) ^ (1 / (8 * (r : ℝ))) = ((B : ℝ) ^ (1 / (16 * (r : ℝ)))) ^ 2 := by
      rw [← 𝒲                , ← 𝒸             hBp.le]; congr 1; push_cast; ring
    have hlt := 𝓊                    ((B : ℝ) ^ (1 / (8 * (r : ℝ))))
    nlinarith
  have hz₀_ge3 : 3 ≤ z₀ := by
    have : (4 : ℝ) ≤ (z₀ : ℝ) := hz4.trans hz₀_ge_sq
    exact_mod_cast (show (3 : ℝ) ≤ z₀ by linarith)
  have hz3 : 3 ≤ z := le_min hd3 hz₀_ge3
  have hzd : z ≤ d := min_le_left _ _
  have hzB : z ≤ B := by
    refine (min_le_right _ _).trans ?_
    have hle : (z₀ : ℝ) ≤ (B : ℝ) ^ (1 / (8 * (r : ℝ))) := 𝓖            (by positivity)
    have hleB : (B : ℝ) ^ (1 / (8 * (r : ℝ))) ≤ (B : ℝ) := by
      have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
      calc (B : ℝ) ^ (1 / (8 * (r : ℝ))) ≤ (B : ℝ) ^ (1 : ℝ) :=
            𝒱                                hB1 (by
              have : (1 : ℝ) ≤ 8 * (r : ℝ) := by
                have : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
                linarith
              exact (div_le_one (by positivity)).mpr this)
        _ = (B : ℝ) := 𝓨             _
    exact_mod_cast hle.trans hleB
  have hstep0 : ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d ≤
      ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z :=
    𝒢                 fun m _ =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (omegaTrunc_mono_right hzd)
  have hbonf := sum_Ioc_third_pow_omegaTrunc_le A B z r hAB.le
  have hlog3M_pos : 0 < 𝒜        (3 * (min d B : ℕ)) := by
    apply 𝒴           
    have : 3 ≤ min d B := le_min hd3 (by omega)
    exact_mod_cast (show 1 < 3 * min d B by omega)
  have hlog3M_le_B : 𝒜        (3 * (min d B : ℕ)) ≤ 𝒜        (3 * (B : ℝ)) := by
    have : (3 * (min d B : ℕ) : ℝ) ≤ 3 * (B : ℝ) := by exact_mod_cast 𝓀                   3 (min_le_right d B)
    exact 𝒬               (by have : 3 ≤ min d B := le_min hd3 (by omega); exact_mod_cast (show 0 < 3 * min d B by omega)) this
  have hlog3B_rpow_le : (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
    𝒰                           hlog3M_pos hlog3M_le_B (by linarith)
  have hlogz_pos : 0 < 𝒜        (z : ℝ) := 𝒴            (by exact_mod_cast (by omega : 1 < z))
  have hexp_bound : 𝒞        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) ≤
      2 * 𝒞        ((2 / 3 : ℝ) * C_M) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
    have hmert := (abs_le.mp (hCM z hz3)).1
    have hexp1 : 𝒞        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) ≤
        𝒞        ((2 / 3 : ℝ) * C_M) * (𝒜        (z : ℝ)) ^ (-(2 / 3 : ℝ)) := by
      rw [𝓉                    hlogz_pos, ← 𝓮           ]
      apply 𝓚.mpr              ; linarith
    have hlogz_rpow : (𝒜        (z : ℝ)) ^ (-(2 / 3 : ℝ)) ≤
        2 * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
      rcases le_total d z₀ with hdz | hzd0
      · have hzeq : z = d := min_eq_left hdz
        have hmeq : min d B = d := min_eq_left (hzeq ▸ hzB)
        rw [hzeq, hmeq]
        have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hlog3d : 𝒜        (3 * (d : ℝ)) ≤ 2 * 𝒜        (d : ℝ) := by
          rw [𝓴            (by norm_num) hdpos.ne']
          have : 𝒜        (3 : ℝ) ≤ 𝒜        (d : ℝ) := 𝒬               (by norm_num) (by exact_mod_cast hd3)
          linarith
        have hlog3d_pos : 0 < 𝒜        (3 * (d : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * d by omega))
        have h1 : (𝒜        (d : ℝ)) ^ (-(2 / 3 : ℝ)) ≤
            (2 : ℝ) ^ (2 / 3 : ℝ) * (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ)) := by
          have hrev : (𝒜        (d : ℝ)) ^ (-(2 / 3 : ℝ)) ≤ (𝒜        (3 * (d : ℝ)) / 2) ^ (-(2 / 3 : ℝ)) :=
            𝒰                           (by positivity) (by linarith) (by norm_num)
          have heq : (𝒜        (3 * (d : ℝ)) / 2) ^ (-(2 / 3 : ℝ)) =
              (2 : ℝ) ^ (2 / 3 : ℝ) * (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ)) := by
            rw [𝓡             hlog3d_pos.le (by norm_num),
              show (2 : ℝ) ^ (-(2 / 3 : ℝ)) = ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ from 𝓰             (by norm_num) _,
              div_inv_eq_mul, mul_comm]
          exact hrev.trans_eq heq
        have h2pow : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                𝒱                                (by norm_num) (by norm_num)
            _ = 2 := 𝓨             2
        have hlog1 : 1 ≤ 𝒜        (3 * (d : ℝ)) := by
          have h3d : (3 : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast (show 3 ≤ 3 * d by omega)
          have : 𝒞        1 ≤ 3 * (d : ℝ) := 𝓏.le.trans                  (by linarith)
          simpa [𝓎           ] using 𝒬               (𝒿            1) this
        have h3 : (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ)) ≤
            (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
          𝒱                                hlog1 (by linarith)
        calc (𝒜        (d : ℝ)) ^ (-(2 / 3 : ℝ))
            ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ)) := h1
          _ ≤ 2 * (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
              nlinarith [𝒻                    hlog3d_pos (-(2 / 3 : ℝ))]
      · have hzeq : z = z₀ := min_eq_right hzd0
        rw [hzeq]
        have hrp : (0 : ℝ) < r := by exact_mod_cast hr_pos
        have hlogz₀ : 𝒜        (3 * (B : ℝ)) / (32 * (r : ℝ)) ≤ 𝒜        (z₀ : ℝ) := by
          have h1 := 𝒬               (𝒻                    hBp _) hz₀_ge_sq
          rw [𝔑             hBp, one_div_mul_eq_div] at h1
          have h2 : 𝒜        (3 * (B : ℝ)) / (32 * (r : ℝ)) ≤ 𝒜        (B : ℝ) / (16 * (r : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          exact h2.trans h1
        have hr_le_ub : (r : ℝ) ≤ 3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1 :=
          (𝔓                   (by positivity)).le
        have h32r : (32 * (r : ℝ)) ^ (2 / 3 : ℝ) ≤ (𝒜        (3 * (B : ℝ))) ^ η :=
          (𝒶                 (by positivity) (by linarith) (by norm_num)).trans hrpow_B
        have heq_div : (𝒜        (3 * (B : ℝ)) / (32 * (r : ℝ))) ^ (-(2 / 3 : ℝ)) =
            (32 * (r : ℝ)) ^ (2 / 3 : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ)) := by
          rw [𝓡             hlog3B_pos.le (by positivity),
            show (32 * (r : ℝ)) ^ (-(2 / 3 : ℝ)) = ((32 * (r : ℝ)) ^ (2 / 3 : ℝ))⁻¹ from
              𝓰             (by positivity) _,
            div_inv_eq_mul, mul_comm]
        calc (𝒜        (z₀ : ℝ)) ^ (-(2 / 3 : ℝ))
            ≤ (𝒜        (3 * (B : ℝ)) / (32 * (r : ℝ))) ^ (-(2 / 3 : ℝ)) :=
              𝒰                           (div_pos hlog3B_pos (by positivity)) hlogz₀ (by norm_num)
          _ = (32 * (r : ℝ)) ^ (2 / 3 : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ)) := heq_div
          _ ≤ (𝒜        (3 * (B : ℝ))) ^ η * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right h32r (𝒹                hlog3B_pos.le _)
          _ = (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
              rw [← 𝒷             hlog3B_pos, add_comm]
          _ ≤ 2 * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
              linarith [hlog3B_rpow_le, 𝒻                    hlog3M_pos (-(2 / 3 : ℝ) + η)]
    calc 𝒞        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p)
        ≤ 𝒞        ((2 / 3 : ℝ) * C_M) * (𝒜        (z : ℝ)) ^ (-(2 / 3 : ℝ)) := hexp1
      _ ≤ 𝒞        ((2 / 3 : ℝ) * C_M) * (2 * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left hlogz_rpow (by positivity)
      _ = 2 * 𝒞        ((2 / 3 : ℝ) * C_M) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  have htail_bound : ∑ k ∈ Ioc (2 * r) (𝒪            z).card,
      ((2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) ≤
      (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
    have hmert_u := (abs_le.mp (hCM z hz3)).2
    have hlogz_le : 𝒜        (𝒜        (z : ℝ)) ≤ 𝒜        (𝒜        (3 * (B : ℝ))) :=
      𝒬               hlogz_pos (𝒬               (by positivity) (by exact_mod_cast (show z ≤ 3 * B by omega)))
    have hu_nn : 0 ≤ (2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p :=
      mul_nonneg (by norm_num) (𝓁                 fun _ _ => by positivity)
    have hu_le : 6 * ((2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) ≤ ((2 * r : ℕ) : ℝ) := by
      push_cast; linarith
    have hft := factorial_tail_bound (M := (𝒪            z).card) hu_nn (show 1 ≤ 2 * r by omega) hu_le
    have hhalf : (1 / 2 : ℝ) ^ (2 * r) ≤ (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      have hlog2 : (1 / 2 : ℝ) ≤ 𝒜        2 := by linarith [𝔷                 ]
      have h1 : (1 / 2 : ℝ) ^ (2 * r) ≤ 𝒞        (-𝒜        (𝒜        (3 * (B : ℝ)))) := by
        rw [show (1 / 2 : ℝ) ^ (2 * r) = 𝒞        (-((2 * r : ℕ) : ℝ) * 𝒜        2) by
          rw [← 𝒲                , 𝓉                    (by norm_num), 𝔇            one_ne_zero (by norm_num),
            𝕓           , zero_sub]; ring_nf]
        apply 𝓚.mpr              ; push_cast; nlinarith
      rw [𝓔           , 𝓭            hlog3B_pos, ← 𝔀                ] at h1
      exact h1.trans (𝒱                                (by linarith [𝓾                 ]) (by linarith))
    exact hft.trans (hhalf.trans hlog3B_rpow_le)
  have herr_bound : ((z + 1 : ℝ) ^ (2 * r)) ≤
      ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
    have hz1_le : (z + 1 : ℝ) ≤ 2 * (B : ℝ) ^ (1 / (8 * (r : ℝ))) := by
      have h1 : (z : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast min_le_right d z₀
      have h2 : (z₀ : ℝ) ≤ (B : ℝ) ^ (1 / (8 * (r : ℝ))) := 𝓖            (by positivity)
      have h3 : (1 : ℝ) ≤ (B : ℝ) ^ (1 / (8 * (r : ℝ))) :=
        𝔛                (by exact_mod_cast (by omega : 1 ≤ B)) (by positivity)
      linarith
    have hpow_le : (z + 1 : ℝ) ^ (2 * r) ≤ (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ) := by
      calc (z + 1 : ℝ) ^ (2 * r)
          ≤ (2 * (B : ℝ) ^ (1 / (8 * (r : ℝ)))) ^ (2 * r) :=
            pow_le_pow_left₀ (by positivity) hz1_le (2 * r)
        _ = (2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ (1 / (8 * (r : ℝ)))) ^ (2 * r) := mul_pow ..
        _ = (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ) := by
            rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
            congr 1
            rw [← 𝒲                , ← 𝒸             hBp.le]
            congr 1; push_cast; field_simp [show (r : ℝ) ≠ 0 by positivity]; ring
    have hdiv : (4 : ℝ) ^ r ≤ (B : ℝ) ^ (1 / 4 : ℝ) / 𝒜        (3 * (B : ℝ)) :=
      (le_div_iff₀ hlog3B_pos).mpr herr_B
    have hB14_sq : (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) = (B : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← 𝒷             hBp]; norm_num
    have h4r_B14 : (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ) ≤
        ((B - A : ℕ) : ℝ) / 𝒜        (3 * (B : ℝ)) := by
      calc (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ)
          ≤ ((B : ℝ) ^ (1 / 4 : ℝ) / 𝒜        (3 * (B : ℝ))) * (B : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (B : ℝ) ^ (1 / 2 : ℝ) / 𝒜        (3 * (B : ℝ)) := by
            rw [div_mul_eq_mul_div, hB14_sq]
        _ ≤ ((B - A : ℕ) : ℝ) / 𝒜        (3 * (B : ℝ)) :=
            div_le_div_of_nonneg_right hgap hlog3B_pos.le
    have hinv1 : (𝒜        (3 * (B : ℝ)))⁻¹ ≤ (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      rw [← 𝔀                ]
      exact 𝒱                                (by linarith [𝓾                 ]) (by linarith)
    calc (z + 1 : ℝ) ^ (2 * r)
        ≤ (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ) := hpow_le
      _ ≤ ((B - A : ℕ) : ℝ) / 𝒜        (3 * (B : ℝ)) := h4r_B14
      _ = ((B - A : ℕ) : ℝ) * (𝒜        (3 * (B : ℝ)))⁻¹ := div_eq_mul_inv ..
      _ ≤ ((B - A : ℕ) : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
          mul_le_mul_of_nonneg_left hinv1 (𝒳               _)
      _ ≤ ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
          mul_le_mul_of_nonneg_left hlog3B_rpow_le (𝒳               _)
  have hC0_ge : 2 * 𝒞        ((2 / 3 : ℝ) * C_M) + 2 ≤ C₀ := le_max_left _ _
  have hBA_nn : (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) := 𝒳               _
  have hrpow_nn : 0 ≤ (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by positivity
  have hcomb : 𝒞        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) +
      ∑ k ∈ Ioc (2 * r) (𝒪            z).card,
        ((2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) ≤
      (2 * 𝒞        ((2 / 3 : ℝ) * C_M) + 1) *
        (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by linarith
  calc ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d
      ≤ ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z := hstep0
    _ ≤ ((B - A : ℕ) : ℝ) *
          (𝒞        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) +
            ∑ k ∈ Ioc (2 * r) (𝒪            z).card,
              ((2 / 3 : ℝ) * ∑ p ∈ 𝒪            z, (1 : ℝ) / p) ^ k / (k.factorial : ℝ)) +
        ((z + 1 : ℝ) ^ (2 * r)) := hbonf
    _ ≤ ((B - A : ℕ) : ℝ) * ((2 * 𝒞        ((2 / 3 : ℝ) * C_M) + 1) *
          (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η)) +
        ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
        add_le_add (mul_le_mul_of_nonneg_left hcomb hBA_nn) herr_bound
    _ = (2 * 𝒞        ((2 / 3 : ℝ) * C_M) + 2) * ((B - A : ℕ) : ℝ) *
          (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by ring
    _ ≤ C₀ * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
        nlinarith [mul_nonneg hBA_nn hrpow_nn]

/-- Dyadic-shell bound `∑_{2^j < m ≤ 2^(j+1)} 3^(-Ω(m)) / m ≤ C * (j + 1)^(-2/3 + η)`. -/
private lemma sum_dyadic_third_pow_div_le (η : ℝ) (hη : 0 < η) (hη2 : η < 2 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) ≤
        C * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := by
  obtain ⟨C₁, hC₁, hshort⟩ := short_interval_third_pow_omegaTrunc_bound η hη
  set C : ℝ := max (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) (2 * (2 : ℝ) ^ (2 / 3 : ℝ))
  refine ⟨C, by positivity, fun j => ?_⟩
  by_cases hj : j < 2
  · have hsum_le : ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) ≤ 1 := by
      calc ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
          ≤ ∑ _m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
            refine 𝒢                 fun m hm => ?_
            have hm1 : 2 ^ j < m := (mem_Ioc.mp hm).1
            calc (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
                ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (𝒳               _)
              _ ≤ 1 / ((2 ^ j : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm1.le)
        _ = ((2 ^ (j + 1) - 2 ^ j : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
            rw [𝓩               , 𝔚           , nsmul_eq_mul, mul_one_div]
        _ = 1 := by
            have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
            rw [hsub, div_self (by positivity)]
    have hj_le : ((j + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show j + 1 ≤ 2 by omega)
    have hrpow : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := by
      have h1 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
        𝒰                           (by positivity) hj_le (by norm_num)
      have h2 : ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) :=
        𝒱                                (by exact_mod_cast (show 1 ≤ j + 1 by omega)) (by linarith)
      exact h1.trans h2
    have hC_ge : 2 * (2 : ℝ) ^ (2 / 3 : ℝ) ≤ C := le_max_right _ _
    have hprod : 1 ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := by
      have hinv : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
        rw [← 𝒷             (by norm_num)]; norm_num
      have hC_ge1 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ C := by linarith [𝒻                    (by norm_num : (0 : ℝ) < 2) (2 / 3 : ℝ)]
      calc (1 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := hinv.symm
        _ ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := mul_le_mul hC_ge1 hrpow (by positivity) (by positivity)
    exact hsum_le.trans hprod
  push Not at hj
  have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
  have hgap : ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 ^ (j + 1) - 2 ^ j : ℕ) : ℝ) := by
    rw [hsub]
    have hsq : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 := by
      have : 2 ^ (j + 1) ≤ (2 ^ j) ^ 2 := by
        rw [pow_succ, sq]
        exact 𝓀                   (2 ^ j) (by
          have : 2 ^ 2 ≤ 2 ^ j := 𝓇                    (by decide) hj
          omega)
      exact_mod_cast this
    calc ((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        ≤ (((2 ^ j : ℕ) : ℝ) ^ 2) ^ (1 / 2 : ℝ) := 𝒶                 (𝒳               _) hsq (by norm_num)
      _ = ((2 ^ j : ℕ) : ℝ) := by
          rw [← 𝒲                , ← 𝒸             (𝒳               _)]; norm_num
  have hsh := hshort (2 ^ j) (2 ^ (j + 1)) (2 ^ (j + 1))
    (by rw [pow_succ]; have : 0 < 2 ^ j := Nat.pow_pos (by decide); omega)
    (Nat.one_le_pow _ _ (by decide)) hgap
  rw [min_self, hsub] at hsh
  have heq_sum : ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m =
      ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ omegaTrunc m (2 ^ (j + 1)) := by
    refine 𝒥                rfl fun m hm => ?_
    rw [omegaTrunc_eq_cardFactors_of_le (by have := (mem_Ioc.mp hm).1; omega) (mem_Ioc.mp hm).2]
  have hlog_ge : ((j + 1 : ℕ) : ℝ) * 𝒜        2 ≤ 𝒜        (3 * ((2 ^ (j + 1) : ℕ) : ℝ)) := by
    rw [← 𝓌           ]
    refine 𝒬               (by positivity) ?_
    push_cast; linarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity]
  have hrpow_le : (𝒜        (3 * ((2 ^ (j + 1) : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := by
    have hlog2_pos : 0 < 𝒜        2 := 𝒴            (by norm_num)
    calc (𝒜        (3 * ((2 ^ (j + 1) : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)
        ≤ (((j + 1 : ℕ) : ℝ) * 𝒜        2) ^ (-(2 / 3 : ℝ) + η) :=
          𝒰                           (by positivity) hlog_ge (by linarith)
      _ = (𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := by
          rw [𝓠             (by positivity) hlog2_pos.le, mul_comm]
  calc ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
      ≤ ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / ((2 ^ j : ℕ) : ℝ) := by
        refine 𝒢                 fun m hm =>
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast (mem_Ioc.mp hm).1.le)
    _ = (∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m) / ((2 ^ j : ℕ) : ℝ) :=
        (𝓺              ..).symm
    _ ≤ (C₁ * ((2 ^ j : ℕ) : ℝ) * (𝒜        (3 * ((2 ^ (j + 1) : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) /
          ((2 ^ j : ℕ) : ℝ) := by
        rw [heq_sum]; exact div_le_div_of_nonneg_right hsh (by positivity)
    _ = C₁ * (𝒜        (3 * ((2 ^ (j + 1) : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
        field_simp [show ((2 ^ j : ℕ) : ℝ) ≠ 0 by positivity]
    _ ≤ C₁ * ((𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) :=
        mul_le_mul_of_nonneg_left hrpow_le hC₁.le
    _ = (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := by ring
    _ ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Short-interval weighted bound for strict open interval `e^(-Δ) X < m < X` (all `X ≥ 1`). -/
private lemma sum_short_lower_third_pow_div_le (η : ℝ) (hη : 0 < η) (hη2 : η < 2 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ X : ℕ, 1 ≤ X →
      ∑ m ∈ (Icc 1 X).filter (fun m : ℕ => 𝒞        (-Δ) * (X : ℝ) < (m : ℝ) ∧ m < X),
        (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) ≤
        C * Δ * (𝒜        (12 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
  obtain ⟨C₁, hC₁, hshort⟩ := short_interval_third_pow_omegaTrunc_bound η hη
  refine ⟨max (4 * C₁) 16, by positivity, fun Δ hΔ0 hΔ1 X hX => ?_⟩
  set S := (Icc 1 X).filter (fun m : ℕ => 𝒞        (-Δ) * (X : ℝ) < (m : ℝ) ∧ m < X)
  by_cases hS : S = ∅
  · rw [hS, 𝓒               ]
    have hlog12 : 0 ≤ 𝒜        (12 / Δ ^ 2) := 𝒦               (by
      rw [one_le_div (by positivity)]; nlinarith)
    have hlog3X : 0 < 𝒜        (3 * (X : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * X by omega))
    positivity
  have hS_ne : S.Nonempty := 𝓍.mpr                            hS
  obtain ⟨m₀, hm₀⟩ := hS_ne
  obtain ⟨_, hlo₀, hhi₀⟩ := mem_filter.mp hm₀
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hexp_lo : 1 - Δ ≤ 𝒞        (-Δ) := by linarith [𝒾                   (-Δ)]
  have hexp_hi : 𝒞        (-Δ) ≤ 1 - Δ / 2 := by
    have h1 := 𝒾                   Δ
    rw [𝓔           , inv_le_comm₀ (𝒿            Δ) (by linarith)]
    have h2 : (1 - Δ / 2)⁻¹ ≤ 1 + Δ := by
      rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hΔX_gt1 : 1 < Δ * (X : ℝ) := by
    have hm1 : (m₀ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast (show m₀ + 1 ≤ X by omega)
    nlinarith
  set A := ⌊𝒞        (-Δ) * (X : ℝ)⌋₊
  have hA_lt_X : A < X := by
    have hA_le : (A : ℝ) ≤ 𝒞        (-Δ) * (X : ℝ) := 𝓖            (by positivity)
    have : (A : ℝ) < (X : ℝ) := lt_of_le_of_lt hA_le (lt_trans hlo₀ (by exact_mod_cast hhi₀))
    exact_mod_cast this
  have hS_sub : S ⊆ Ioc A X := by
    intro m hm
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hm
    rw [mem_Ioc]
    refine ⟨?_, hhi.le⟩
    have : (A : ℝ) < (m : ℝ) := lt_of_le_of_lt (𝓖            (by positivity)) hlo
    exact_mod_cast this
  have hXA_le : ((X - A : ℕ) : ℝ) ≤ 2 * Δ * (X : ℝ) := by
    rw [𝓧            hA_lt_X.le]
    have hlt := 𝓊                    (𝒞        (-Δ) * (X : ℝ))
    nlinarith
  have hlog3X_pos : 0 < 𝒜        (3 * (X : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * X by omega))
  have hlog12_nn : 0 ≤ 𝒜        (12 / Δ ^ 2) := 𝒦               (by
    rw [one_le_div (by positivity)]; nlinarith)
  by_cases hlarge : (X : ℝ) ^ (1 / 2 : ℝ) ≤ ((X - A : ℕ) : ℝ)
  · have hsh := hshort A X X hA_lt_X hX hlarge
    rw [min_self] at hsh
    have heq_sum : ∑ m ∈ Ioc A X, (1 / 3 : ℝ) ^ cardFactors m =
        ∑ m ∈ Ioc A X, (1 / 3 : ℝ) ^ omegaTrunc m X := by
      refine 𝒥                rfl fun m hm => ?_
      rw [omegaTrunc_eq_cardFactors_of_le (by have := (mem_Ioc.mp hm).1; omega) (mem_Ioc.mp hm).2]
    have hinv_m : ∀ m ∈ S, (1 / (m : ℝ)) ≤ 2 / (X : ℝ) := by
      intro m hm
      have hlo := (mem_filter.mp hm).2.1
      have hhalf : (X : ℝ) / 2 < (m : ℝ) := by nlinarith
      rw [div_le_div_iff₀ (by linarith) hXpos]; linarith
    calc ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
        ≤ ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m * (2 / (X : ℝ)) := by
          refine 𝒢                 fun m hm => ?_
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (hinv_m m hm) (by positivity)
      _ = (∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m) * (2 / (X : ℝ)) := (𝓂              ..).symm
      _ ≤ (∑ m ∈ Ioc A X, (1 / 3 : ℝ) ^ cardFactors m) * (2 / (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (𝒩                                     hS_sub (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ (C₁ * ((X - A : ℕ) : ℝ) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η)) * (2 / (X : ℝ)) := by
          rw [heq_sum]; exact mul_le_mul_of_nonneg_right hsh (by positivity)
      _ ≤ (C₁ * (2 * Δ * (X : ℝ)) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η)) * (2 / (X : ℝ)) := by
          gcongr
      _ = 4 * C₁ * Δ * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
          field_simp [hXpos.ne']; ring
      _ ≤ max (4 * C₁) 16 * Δ * (𝒜        (12 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
          have hrp : 0 ≤ (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by positivity
          calc 4 * C₁ * Δ * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η)
              ≤ max (4 * C₁) 16 * Δ * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ0.le) hrp
            _ = max (4 * C₁) 16 * Δ * 1 * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
            _ ≤ max (4 * C₁) 16 * Δ * (𝒜        (12 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hrp
  · push_neg at hlarge
    have hX_small : (X : ℝ) ≤ 4 / Δ ^ 2 := by
      have hXA_ge0 : Δ * (X : ℝ) / 2 ≤ ((X - A : ℕ) : ℝ) := by
        rw [𝓧            hA_lt_X.le]
        have hA_le : (A : ℝ) ≤ 𝒞        (-Δ) * (X : ℝ) := 𝓖            (by positivity)
        nlinarith
      have hsq : Δ * (X : ℝ) / 2 < (X : ℝ) ^ (1 / 2 : ℝ) := lt_of_le_of_lt hXA_ge0 hlarge
      have hsq2 : (Δ * (X : ℝ) / 2) ^ 2 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsq.le 2
      rw [← 𝒲                 ((X : ℝ) ^ (1 / 2 : ℝ)), ← 𝒸             hXpos.le] at hsq2
      norm_num at hsq2
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hlog3X_le : 𝒜        (3 * (X : ℝ)) ≤ 𝒜        (12 / Δ ^ 2) := by
      apply 𝒬               (by positivity)
      calc 3 * (X : ℝ) ≤ 3 * (4 / Δ ^ 2) := by linarith
        _ = 12 / Δ ^ 2 := by ring
    have htriv : ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) ≤ 4 * Δ := by
      calc ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
          ≤ ∑ _m ∈ S, (2 : ℝ) / (X : ℝ) := by
            refine 𝒢                 fun m hm => ?_
            have hlo := (mem_filter.mp hm).2.1
            have hhalf : (X : ℝ) / 2 < (m : ℝ) := by nlinarith
            calc (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
                ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (𝒳               _)
              _ ≤ 2 / (X : ℝ) := by rw [div_le_div_iff₀ (by linarith) hXpos]; linarith
        _ = (S.card : ℝ) * (2 / (X : ℝ)) := by simp
        _ ≤ ((X - A : ℕ) : ℝ) * (2 / (X : ℝ)) := by
            have : S.card ≤ X - A := by simpa [𝔚           ] using 𝓐                   hS_sub
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
        _ ≤ (2 * Δ * (X : ℝ)) * (2 / (X : ℝ)) := mul_le_mul_of_nonneg_right hXA_le (by positivity)
        _ = 4 * Δ := by field_simp [hXpos.ne']; ring
    have hlog1 : 1 ≤ 𝒜        (3 * (X : ℝ)) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have he : 𝒞        1 ≤ 3 * (X : ℝ) := 𝓏.le.trans                  (by linarith)
      simpa [𝓎           ] using 𝒬               (𝒿            1) he
    have hrpow_ge : (𝒜        (3 * (X : ℝ)))⁻¹ ≤ (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      rw [← 𝔀                ]; exact 𝒱                                hlog1 (by linarith)
    have hprod : 1 ≤ (𝒜        (12 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      calc (1 : ℝ) = 𝒜        (3 * (X : ℝ)) * (𝒜        (3 * (X : ℝ)))⁻¹ := (mul_inv_cancel₀ hlog3X_pos.ne').symm
        _ ≤ (𝒜        (12 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
            mul_le_mul (by linarith) hrpow_ge (by positivity) (by linarith)
    have hC16 : (16 : ℝ) ≤ max (4 * C₁) 16 := le_max_right _ _
    calc ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
        ≤ 4 * Δ := htriv
      _ ≤ max (4 * C₁) 16 * Δ * 1 := by nlinarith
      _ ≤ max (4 * C₁) 16 * Δ * ((𝒜        (12 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = max (4 * C₁) 16 * Δ * (𝒜        (12 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring

/-- Short-interval weighted bound for strict open interval `X < m < e^Δ X` (all `X ≥ 1`). -/
private lemma sum_short_upper_third_pow_div_le (η : ℝ) (hη : 0 < η) (hη2 : η < 2 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ X : ℕ, 1 ≤ X →
      ∑ m ∈ (Icc 1 (2 * X)).filter (fun m : ℕ => (X : ℝ) < (m : ℝ) ∧ (m : ℝ) < 𝒞        Δ * (X : ℝ)),
        (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) ≤
        C * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
  obtain ⟨C₁, hC₁, hshort⟩ := short_interval_third_pow_omegaTrunc_bound η hη
  refine ⟨max (4 * C₁) 16, by positivity, fun Δ hΔ0 hΔ1 X hX => ?_⟩
  set S := (Icc 1 (2 * X)).filter (fun m : ℕ => (X : ℝ) < (m : ℝ) ∧ (m : ℝ) < 𝒞        Δ * (X : ℝ))
  have hlog3X_pos : 0 < 𝒜        (3 * (X : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * X by omega))
  have hlog24_nn : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by
    rw [one_le_div (by positivity)]; nlinarith)
  by_cases hS : S = ∅
  · rw [hS, 𝓒               ]; positivity
  obtain ⟨m₀, hm₀⟩ := 𝓍.mpr                            hS
  obtain ⟨_, hlo₀, hhi₀⟩ := mem_filter.mp hm₀
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hexp_lo : 1 + Δ ≤ 𝒞        Δ := by linarith [𝒾                   Δ]
  have hexp_hi : 𝒞        Δ ≤ 1 + 2 * Δ := by
    have h1 := 𝒾                   (-Δ)
    rw [𝓔           ] at h1
    have h3 : 𝒞        Δ ≤ (1 - Δ)⁻¹ := (le_inv_comm₀ (by linarith) (𝒿            Δ)).mp (by linarith)
    have h4 : (1 - Δ)⁻¹ ≤ 1 + 2 * Δ := by
      rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hΔX_gt : 1 / 2 < Δ * (X : ℝ) := by
    have hm1 : (X : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show X < m₀ by exact_mod_cast hlo₀)
    nlinarith
  set B := ⌊𝒞        Δ * (X : ℝ)⌋₊
  have hX_lt_B : X < B := by
    have hm_le : m₀ ≤ B := 𝓽            hhi₀.le
    have : X < m₀ := by exact_mod_cast hlo₀
    omega
  have hS_sub : S ⊆ Ioc X B := by
    intro m hm
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hm
    exact mem_Ioc.mpr ⟨by exact_mod_cast hlo, 𝓽            hhi.le⟩
  have hBX_le : ((B - X : ℕ) : ℝ) ≤ 2 * Δ * (X : ℝ) := by
    rw [𝓧            hX_lt_B.le]
    have hB_le : (B : ℝ) ≤ 𝒞        Δ * (X : ℝ) := 𝓖            (by positivity)
    nlinarith
  have hB_le_2X : B ≤ 2 * X := by
    have hB_le : (B : ℝ) ≤ 𝒞        Δ * (X : ℝ) := 𝓖            (by positivity)
    exact_mod_cast (show (B : ℝ) ≤ 2 * (X : ℝ) by nlinarith)
  by_cases hlarge : (B : ℝ) ^ (1 / 2 : ℝ) ≤ ((B - X : ℕ) : ℝ)
  · have hsh := hshort X B B hX_lt_B (by omega) hlarge
    rw [min_self] at hsh
    have heq_sum : ∑ m ∈ Ioc X B, (1 / 3 : ℝ) ^ cardFactors m =
        ∑ m ∈ Ioc X B, (1 / 3 : ℝ) ^ omegaTrunc m B := by
      refine 𝒥                rfl fun m hm => ?_
      rw [omegaTrunc_eq_cardFactors_of_le (by have := (mem_Ioc.mp hm).1; omega) (mem_Ioc.mp hm).2]
    have hrpow_le : (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
        (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
      𝒰                           hlog3X_pos
        (𝒬               (by positivity) (by exact_mod_cast 𝓀                   3 hX_lt_B.le))
        (by linarith)
    calc ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
        ≤ ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (X : ℝ) := by
          refine 𝒢                 fun m hm =>
            div_le_div_of_nonneg_left (by positivity) hXpos (mem_filter.mp hm).2.1.le
      _ = (∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m) / (X : ℝ) := (𝓺              ..).symm
      _ ≤ (∑ m ∈ Ioc X B, (1 / 3 : ℝ) ^ cardFactors m) / (X : ℝ) :=
          div_le_div_of_nonneg_right (𝒩                                     hS_sub (fun _ _ _ => by positivity)) hXpos.le
      _ ≤ (C₁ * ((B - X : ℕ) : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η)) / (X : ℝ) := by
          rw [heq_sum]; exact div_le_div_of_nonneg_right hsh hXpos.le
      _ ≤ (C₁ * (2 * Δ * (X : ℝ)) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η)) / (X : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hBX_le hC₁.le) hrpow_le
              (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * B by omega))) _)
              (by positivity))
            hXpos.le
      _ = 2 * C₁ * Δ * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
          field_simp [hXpos.ne']
      _ ≤ max (4 * C₁) 16 * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
          have h2C : 2 * C₁ ≤ max (4 * C₁) 16 := le_trans (by linarith) (le_max_left _ _)
          have hrp : 0 ≤ (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by positivity
          calc 2 * C₁ * Δ * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η)
              ≤ max (4 * C₁) 16 * Δ * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2C hΔ0.le) hrp
            _ = max (4 * C₁) 16 * Δ * 1 * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
            _ ≤ max (4 * C₁) 16 * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hrp
  · push_neg at hlarge
    have hX_small : (X : ℝ) ≤ 8 / Δ ^ 2 := by
      have hBX_ge : Δ * (X : ℝ) - 1 < ((B - X : ℕ) : ℝ) := by
        rw [𝓧            hX_lt_B.le]
        have hlt := 𝓊                    (𝒞        Δ * (X : ℝ))
        nlinarith
      by_cases h2 : Δ * (X : ℝ) ≤ 2
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · push_neg at h2
        have hlt2 : Δ * (X : ℝ) / 2 < (B : ℝ) ^ (1 / 2 : ℝ) := by linarith
        have hB2X : (B : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hB_le_2X
        have hsq : (Δ * (X : ℝ) / 2) ^ 2 ≤ ((B : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlt2.le 2
        rw [← 𝒲                 ((B : ℝ) ^ (1 / 2 : ℝ)), ← 𝒸             (𝒳               B)] at hsq
        norm_num at hsq
        rw [le_div_iff₀ (by positivity)]; nlinarith
    have hlog3X_le : 𝒜        (3 * (X : ℝ)) ≤ 𝒜        (24 / Δ ^ 2) := by
      apply 𝒬               (by positivity)
      calc 3 * (X : ℝ) ≤ 3 * (8 / Δ ^ 2) := by linarith
        _ = 24 / Δ ^ 2 := by ring
    have htriv : ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) ≤ 2 * Δ := by
      calc ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
          ≤ ∑ _m ∈ S, (1 : ℝ) / (X : ℝ) := by
            refine 𝒢                 fun m hm => ?_
            calc (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
                ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (𝒳               _)
              _ ≤ 1 / (X : ℝ) := one_div_le_one_div_of_le hXpos (mem_filter.mp hm).2.1.le
        _ = (S.card : ℝ) / (X : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ((B - X : ℕ) : ℝ) / (X : ℝ) := by
            have : S.card ≤ B - X := by simpa [𝔚           ] using 𝓐                   hS_sub
            exact div_le_div_of_nonneg_right (by exact_mod_cast this) hXpos.le
        _ ≤ (2 * Δ * (X : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right hBX_le hXpos.le
        _ = 2 * Δ := by field_simp [hXpos.ne']
    have hlog1 : 1 ≤ 𝒜        (3 * (X : ℝ)) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have he : 𝒞        1 ≤ 3 * (X : ℝ) := 𝓏.le.trans                  (by linarith)
      simpa [𝓎           ] using 𝒬               (𝒿            1) he
    have hrpow_ge : (𝒜        (3 * (X : ℝ)))⁻¹ ≤ (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      rw [← 𝔀                ]; exact 𝒱                                hlog1 (by linarith)
    have hprod : 1 ≤ (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      calc (1 : ℝ) = 𝒜        (3 * (X : ℝ)) * (𝒜        (3 * (X : ℝ)))⁻¹ := (mul_inv_cancel₀ hlog3X_pos.ne').symm
        _ ≤ (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
            mul_le_mul (by linarith) hrpow_ge (by positivity) (by linarith)
    have hC16 : (16 : ℝ) ≤ max (4 * C₁) 16 := le_max_right _ _
    calc ∑ m ∈ S, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)
        ≤ 2 * Δ := htriv
      _ ≤ max (4 * C₁) 16 * Δ * 1 := by nlinarith
      _ ≤ max (4 * C₁) 16 * Δ * ((𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = max (4 * C₁) 16 * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (X : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring

/-! ### Part 3: Uniform Truncated-`Ω` Bound on a Density-1 Set -/

private noncomputable def pmass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p
private def pcnt (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (· ∣ n)).card
private def phit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private lemma sum_phit (N p : ℕ) : ∑ n ∈ Ioc 0 N, phit p n = (N / p : ℕ) := by
  simp [phit, ← 𝓸                             ]

private lemma pcnt_sum (P : Finset ℕ) (n : ℕ) : (pcnt P n : ℝ) = ∑ p ∈ P, phit p n := by
  simp [pcnt, phit]

private lemma tk_first (P : Finset ℕ) (N : ℕ) (hP : ∀ p ∈ P, 𝔐         p) :
    N * pmass P - P.card ≤ ∑ n ∈ Ioc 0 N, (pcnt P n : ℝ) := by
  simp_rw [pcnt_sum]; rw [sum_comm]; simp_rw [sum_phit]
  calc _ = ∑ p ∈ P, ((N : ℝ) / p - 1) := by simp [pmass, mul_sum, sum_sub_distrib, div_eq_mul_inv]
       _ ≤ _ := sum_le_sum fun p hp => real_div_sub_one_le_nat_div N p (hP p hp).pos

private lemma tk_pair_sum (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∑ n ∈ Ioc 0 N, phit p n * phit q n ≤
      (N : ℝ) * ((1 / (p : ℝ)) * (1 / q)) + (if p = q then (N : ℝ) / p else 0) := by
  by_cases he : p = q
  · subst q; simp only [if_pos rfl]
    have h : ∀ n, phit p n * phit p n = phit p n := fun n => by unfold phit; split_ifs <;> norm_num
    simp_rw [h, sum_phit]
    exact (𝓑               (α := ℝ)).trans (le_add_of_nonneg_left (by positivity))
  · have hc := (𝕃                  hp hq).mpr he
    have h (n) : phit p n * phit q n = phit (p * q) n := by
      have eq : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
         fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [phit, eq]; split_ifs <;> simp_all
    simp_rw [h, sum_phit, if_neg he, add_zero]
    calc _ ≤ (N : ℝ) / (p * q : ℕ) := 𝓑              
         _ = _ := by push_cast; ring

private lemma tk_second (P : Finset ℕ) (N : ℕ) (hP : ∀ p ∈ P, 𝔐         p) :
    ∑ n ∈ Ioc 0 N, (pcnt P n : ℝ) ^ 2 ≤ (N : ℝ) * (pmass P) ^ 2 + N * pmass P := by
  have eq (n) : (pcnt P n : ℝ) ^ 2 = ∑ p ∈ P, ∑ q ∈ P, phit p n * phit q n := by
    rw [pcnt_sum, pow_two, sum_mul]; exact sum_congr rfl fun p _ => mul_sum ..
  simp_rw [eq]; rw [sum_comm]; simp_rw [sum_comm (s := Ioc 0 N) (t := P)]
  calc _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((N : ℝ) * ((1 / (p : ℝ)) * (1 / q)) + (if p = q then (N : ℝ) / p else 0)) :=
            sum_le_sum fun p hp => sum_le_sum fun q hq => tk_pair_sum N p q (hP p hp) (hP q hq)
       _ = _ := by
         simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, pmass]
         simp only [sum_ite_mem, inter_self]
         simp [mul_sum, sum_mul, pow_two, mul_assoc, div_eq_mul_inv]

private lemma tk_bad_count (P : Finset ℕ) (N : ℕ) (hP : ∀ p ∈ P, 𝔐         p) (hc : P.card ≤ N)
    (δ t : ℝ) (ht : 0 < t) (hd : 3 * pmass P ≤ δ * t ^ 2) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ δ * N ∧
      ∀ n ∈ Ioc 0 N, n ∉ E → |(pcnt P n : ℝ) - pmass P| < t := by
  have hm : 0 ≤ pmass P := sum_nonneg fun _ _ => by positivity
  have hvar : ∑ n ∈ Ioc 0 N, ((pcnt P n : ℝ) - pmass P) ^ 2 ≤ 3 * N * pmass P := by
    have e (n) : ((pcnt P n : ℝ) - pmass P) ^ 2 =
        (pcnt P n : ℝ) ^ 2 - 2 * pmass P * (pcnt P n : ℝ) + (pmass P) ^ 2 := by ring
    simp_rw [e]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp only [sum_const, 𝔚           , Nat.sub_zero, nsmul_eq_mul]
    have hcr : (P.card : ℝ) ≤ N := by exact_mod_cast hc
    nlinarith only [tk_first P N hP, tk_second P N hP,
      mul_nonneg hm (sub_nonneg.mpr (tk_first P N hP)), mul_nonneg hm (sub_nonneg.mpr hcr)]
  let E := (Ioc 0 N).filter fun n => t ≤ |(pcnt P n : ℝ) - pmass P|
  refine ⟨E, le_of_mul_le_mul_right ?_ (sq_pos_of_pos ht), fun n hn he =>
    lt_of_not_ge fun h => he (mem_filter.mpr ⟨hn, h⟩)⟩
  calc (E.card : ℝ) * t ^ 2
      = ∑ _n ∈ E, t ^ 2 := by simp
    _ ≤ ∑ n ∈ E, ((pcnt P n : ℝ) - pmass P) ^ 2 := sum_le_sum fun n hn => by
        have h := (mem_filter.mp hn).2
        simpa using sq_le_sq' (by linarith [abs_nonneg ((pcnt P n : ℝ) - pmass P)]) h
    _ ≤ 3 * N * pmass P :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hvar
    _ ≤ (δ * N) * t ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hd (𝒳               N)]

private lemma bounded_square_excess (δ : ℝ) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ N : ℕ, ∃ E : Finset ℕ, (E.card : ℝ) ≤ δ * N ∧
      ∀ n ∈ Ioc 0 N, n ∉ E → cardFactors n ≤ n.primeFactors.card + M₀ := by
  have hs : Summable (fun a : ℕ => (1 : ℝ) / (a : ℝ) ^ 2) := by
    simpa only [one_div] using 𝖃.mpr                         (by decide : 1 < 2)
  let s := ∑' a : ℕ, (1 : ℝ) / (a : ℝ) ^ 2
  obtain ⟨A, hA⟩ := (hs.hasSum.tendsto_sum_nat.eventually_const_lt (show s - δ < s by linarith)).exists
  have htail : ∀ N : ℕ, ∑ a ∈ Icc A N, (1 : ℝ) / (a : ℝ) ^ 2 ≤ δ := fun N => by
    have hd : Disjoint (range A) (Icc A N) := by
      rw [𝔮                   ]; intro x hx hy
      exact (mem_range.mp hx).not_ge (mem_Icc.mp hy).1
    have h := hs.sum_le_tsum (range A ∪ Icc A N) (fun a _ => by positivity)
    rw [sum_union hd] at h; change _ ≤ s at h; linarith
  let M₀ := ∑ b ∈ range A, 2 * cardFactors b
  refine ⟨M₀, fun N => ?_⟩
  let E := (Icc A N).biUnion fun a => (Ioc 0 N).filter (a ^ 2 ∣ ·)
  have hE : (E.card : ℝ) ≤ δ * N := by
    have h1 : (E.card : ℝ) ≤ N * ∑ a ∈ Icc A N, (1 : ℝ) / (a : ℝ) ^ 2 := by
      calc (E.card : ℝ) ≤ ((∑ a ∈ Icc A N, ((Ioc 0 N).filter (a ^ 2 ∣ ·)).card : ℕ) : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ = ∑ a ∈ Icc A N, ((N / a ^ 2 : ℕ) : ℝ) := by simp [𝓸                             ]
        _ ≤ ∑ a ∈ Icc A N, (N : ℝ) / (a ^ 2 : ℕ) := sum_le_sum fun _ _ => 𝓑              
        _ = N * ∑ a ∈ Icc A N, (1 : ℝ) / (a : ℝ) ^ 2 := by simp [mul_sum, div_eq_mul_inv]
    nlinarith [htail N, 𝒳               (α := ℝ) N]
  refine ⟨E, hE, fun n hn he => ?_⟩
  obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
  obtain ⟨a, b, ha, hb, eq, sf⟩ := Nat.sq_mul_squarefree_of_pos hn0
  have dvd : b ^ 2 ∣ n := ⟨a, eq.symm⟩
  have bd : b ≤ N := (𝓗             hn0 ((dvd_pow_self b (by decide : 2 ≠ 0)).trans dvd)).trans hnN
  have hbA : b < A := lt_of_not_ge fun h =>
    he (mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨h, bd⟩, mem_filter.mpr ⟨hn, dvd⟩⟩)
  have hm : 2 * cardFactors b ≤ M₀ :=
    single_le_sum (f := fun j => 2 * cardFactors j) (fun _ _ => 𝔁           _) (mem_range.mpr hbA)
  have eq1 : cardFactors n = 2 * cardFactors b + cardFactors a := by
    rw [← eq, cardFactors_mul (pow_ne_zero _ hb.ne') ha.ne', cardFactors_pow]
  have eq2 : cardFactors a = a.primeFactors.card := by
    rw [cardFactors_apply, ← Nat.toFinset_factors]
    exact (List.toFinset_card_of_nodup sf.nodup_primeFactorsList).symm
  have hsub := card_le_card (Nat.primeFactors_mono (show a ∣ n from eq ▸ dvd_mul_left a (b ^ 2)) hn0.ne')
  omega

/-- Uniform truncated-`Ω` bound on a density-1 set: for any `η, ε > 0`, there is `M₀` such that
eventually in `N`, all `n ∈ (0, N]` outside an exception set of size `≤ ε N` satisfy
`Ω(n, d) ≤ log(log(3d)) + η * log(log(3N)) + M₀` simultaneously for all `d ∈ [1, N]`. -/
private lemma uniform_omega_good (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ ε * N ∧
      ∀ n ∈ Ioc 0 N, n ∉ E → ∀ d ∈ Icc 1 N,
        (omegaTrunc n d : ℝ) ≤ 𝒜        (𝒜        (3 * (d : ℝ))) + η * 𝒜        (𝒜        (3 * (N : ℝ))) + (M₀ : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := bounded_square_excess (ε / 2) (by positivity)
  obtain ⟨C_M, hCM0, hCM⟩ := mertens_second_bound
  set K : ℕ := ⌈4 / η⌉₊
  have hK_pos : 1 ≤ K := by
    by_contra h
    have h0 : K = 0 := by omega
    have hle : 4 / η ≤ 0 := 𝔜.mp                h0
    have hpos : (0 : ℝ) < 4 / η := by positivity
    linarith
  have hK_ge : 4 / η ≤ (K : ℝ) := 𝔴           _
  have hlog3Top : Tendsto (fun N : ℕ => 𝒜        (3 * (N : ℝ))) atTop atTop :=
    𝓈.comp                      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hllTop : Tendsto (fun N : ℕ => 𝒜        (𝒜        (3 * (N : ℝ)))) atTop atTop :=
    𝓈.comp                      hlog3Top
  refine ⟨M₀, ?_⟩
  filter_upwards [
    hllTop.eventually_gt_atTop (max C_M (max (4 * (C_M + 1) / η) (max (3 * (2 * (K : ℝ) / ε) * 2 / (η / 4) ^ 2) (2 * (K : ℝ) * 𝒜        (𝒜        9) + 4)))),
    hlog3Top.eventually_gt_atTop (𝒞        1),
    𝓅                          10] with N hL hlog3 hN10
  set L : ℝ := 𝒜        (𝒜        (3 * (N : ℝ)))
  have hLCM : C_M < L := lt_of_le_of_lt (le_max_left _ _) hL
  have hL_rest : max (4 * (C_M + 1) / η) (max (3 * (2 * (K : ℝ) / ε) * 2 / (η / 4) ^ 2) (2 * (K : ℝ) * 𝒜        (𝒜        9) + 4)) < L :=
    lt_of_le_of_lt (le_max_right _ _) hL
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL_rest.le)
  have hL1 : 4 * (C_M + 1) / η < L := lt_of_le_of_lt (le_max_left _ _) hL_rest
  have hL2 : 3 * (2 * (K : ℝ) / ε) * 2 / (η / 4) ^ 2 < L :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hL_rest
  have hL3 : 2 * (K : ℝ) * 𝒜        (𝒜        9) + 4 < L :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hL_rest
  -- Define K checkpoints t_r = min N ⌊exp(exp((r+1)/K * L))⌋₊
  let t : Fin K → ℕ := fun r => min N ⌊𝒞        (𝒞        (((r.val + 1 : ℕ) : ℝ) / (K : ℝ) * L))⌋₊
  -- For each r, apply tk_bad_count to P_r = Nat.primesLE (t r)
  have hchk : ∀ r : Fin K, ∃ Er : Finset ℕ, (Er.card : ℝ) ≤ (ε / (2 * (K : ℝ))) * N ∧
      ∀ n ∈ Ioc 0 N, n ∉ Er → |(pcnt (𝒪            (t r)) n : ℝ) - pmass (𝒪            (t r))| < (η / 4) * L := by
    intro r
    have hPcard : (𝒪            (t r)).card ≤ N := by
      calc (𝒪            (t r)).card ≤ (Ioc 0 (t r)).card := 𝓐                   fun p hp =>
              mem_Ioc.mpr ⟨(𝓃.mp                hp).2.pos, (𝓃.mp                hp).1⟩
        _ = t r := by simp
        _ ≤ N := min_le_left _ _
    have hmass_le : pmass (𝒪            (t r)) ≤ 2 * L := by
      have h1 : pmass (𝒪            (t r)) ≤ pmass (𝒪            N) :=
        𝒩                                     (𝕆                 (min_le_left _ _)) (fun _ _ _ => by positivity)
      have hmN := (abs_le.mp (hCM N (by omega))).2
      have hlogN_le : 𝒜        (𝒜        (N : ℝ)) ≤ L := by
        apply 𝒬               (𝒴            (by exact_mod_cast (by omega : 1 < N)))
        exact 𝒬               (by positivity) (by linarith [show (0 : ℝ) < N by positivity])
      dsimp only [pmass] at h1 ⊢
      linarith
    have hcond : 3 * pmass (𝒪            (t r)) ≤ (ε / (2 * (K : ℝ))) * ((η / 4) * L) ^ 2 := by
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK_pos
      have hden : 0 < (η / 4) ^ 2 := by positivity
      have hlt := (div_lt_iff₀ hden).mp hL2
      have h1 : 6 * (2 * (K : ℝ) / ε) < L * (η / 4) ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1.le (show (0 : ℝ) ≤ ε / (2 * (K : ℝ)) by positivity)
      have hcancel : (ε / (2 * (K : ℝ))) * (6 * (2 * (K : ℝ) / ε)) = 6 := by
        field_simp [hε.ne', hKpos.ne']
      rw [hcancel] at h2
      nlinarith
    exact tk_bad_count (𝒪            (t r)) N (fun p hp => (𝓃.mp                hp).2) hPcard
      (ε / (2 * (K : ℝ))) ((η / 4) * L) (by positivity) hcond
  choose E_r hEr_card hEr_good using hchk
  obtain ⟨E_sq, hEsq_card, hEsq_good⟩ := hM₀ N
  let E := E_sq ∪ 𝔪.biUnion           E_r
  have hE_card : (E.card : ℝ) ≤ ε * N := by
    have h1 : (E.card : ℝ) ≤ (E_sq.card : ℝ) + ((𝔪.biUnion           E_r).card : ℝ) := by
      exact_mod_cast 𝔈                    E_sq _
    have h2 : ((𝔪.biUnion           E_r).card : ℝ) ≤ ∑ r : Fin K, ((E_r r).card : ℝ) := by
      exact_mod_cast 𝔦                     
    have h3 : ∑ r : Fin K, ((E_r r).card : ℝ) ≤ (ε / 2) * N := by
      calc ∑ r : Fin K, ((E_r r).card : ℝ)
          ≤ ∑ _r : Fin K, (ε / (2 * (K : ℝ))) * N := 𝒢                 fun r _ => hEr_card r
        _ = (K : ℝ) * ((ε / (2 * (K : ℝ))) * N) := by simp
        _ = (ε / 2) * N := by field_simp [show (K : ℝ) ≠ 0 by positivity]
    linarith
  refine ⟨E, hE_card, fun n hn hnE d hd => ?_⟩
  have hnEsq : n ∉ E_sq := fun h => hnE (mem_union_left _ h)
  have hnEr : ∀ r : Fin K, n ∉ E_r r := fun r h => hnE (mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ r, h⟩))
  -- Excess bound: omegaTrunc n d ≤ pcnt (primesLE d) n + M₀
  have hexcess : omegaTrunc n d ≤ pcnt (𝒪            d) n + M₀ := by
    have htot := hEsq_good n hn hnEsq
    have h1 : omegaTrunc n d - (n.primeFactors.filter (· ≤ d)).card ≤
        cardFactors n - n.primeFactors.card := by
      have hcard_eq : cardFactors n = omegaTrunc n d +
          ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ d), n.factorization p := by
        rw [cardFactors_eq_sum_factorization, omegaTrunc]
        exact (𝓜                                    _ _ _).symm
      have hpf_eq : n.primeFactors.card = (n.primeFactors.filter (· ≤ d)).card +
          (n.primeFactors.filter (fun p => ¬ p ≤ d)).card :=
        (𝕺                                      _).symm
      have htail_ge : (n.primeFactors.filter (fun p => ¬ p ≤ d)).card ≤
          ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ d), n.factorization p := by
        calc (n.primeFactors.filter (fun p => ¬ p ≤ d)).card
            = ∑ _p ∈ n.primeFactors.filter (fun p => ¬ p ≤ d), 1 := by simp
          _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ d), n.factorization p :=
              𝒢                 fun p hp =>
                𝔍                                  (𝓙                             (mem_filter.mp hp).1)
                  (mem_Ioc.mp hn).1.ne'
                  (𝓬                           (mem_filter.mp hp).1)
      have hle1 := card_primeFactors_filter_le_omegaTrunc n d
      omega
    have hpcnt_eq : pcnt (𝒪            d) n = (n.primeFactors.filter (· ≤ d)).card := by
      unfold pcnt; congr 1; ext p
      simp only [mem_filter, 𝓃               , 𝓹                   ]
      have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
      tauto
    have hle1 := card_primeFactors_filter_le_omegaTrunc n d
    omega
  -- Choose checkpoint r such that d ≤ t r and log(log(t r)) ≤ log(log(3d)) + (η/2) L
  have ht_last : t ⟨K - 1, by omega⟩ = N := by
    dsimp only [t]
    have hK_eq : (((K - 1 + 1 : ℕ) : ℝ) / (K : ℝ)) * L = L := by
      have : K - 1 + 1 = K := by omega
      rw [this, div_self (by positivity), one_mul]
    rw [hK_eq, 𝓭            (lt_trans (𝒿            1) hlog3), 𝓭            (by positivity)]
    have hle : N ≤ ⌊3 * (N : ℝ)⌋₊ := 𝓽            (by linarith [show (0 : ℝ) ≤ N by positivity])
    exact min_eq_left hle
  -- Find minimal r with d ≤ t r
  have hex_r : ∃ r : Fin K, d ≤ t r := ⟨⟨K - 1, by omega⟩, ht_last ▸ (mem_Icc.mp hd).2⟩
  let r₀ : ℕ := Nat.find (show ∃ j : ℕ, ∃ hj : j < K, d ≤ t ⟨j, hj⟩ from
    let ⟨r, hr⟩ := hex_r; ⟨r.val, r.isLt, hr⟩)
  obtain ⟨hr₀_lt, hd_le_tr⟩ := Nat.find_spec (show ∃ j : ℕ, ∃ hj : j < K, d ≤ t ⟨j, hj⟩ from
    let ⟨r, hr⟩ := hex_r; ⟨r.val, r.isLt, hr⟩)
  let r : Fin K := ⟨r₀, hr₀_lt⟩
  have hpcnt_mono : pcnt (𝒪            d) n ≤ pcnt (𝒪            (t r)) n :=
    𝓐                   (𝕰                           _ (𝕆                 hd_le_tr))
  have hgood_r := (abs_lt.mp (hEr_good r n hn (hnEr r))).2
  -- Bound pmass (primesLE (t r)) ≤ log(log(3d)) + (η/2) * L
  have htr_ge3 : 3 ≤ t r := by
    dsimp only [t]
    refine le_min (by omega) ?_
    have harg : 𝒜        (𝒜        9) ≤ (((r.val + 1 : ℕ) : ℝ) / (K : ℝ)) * L := by
      have h1 : (1 : ℝ) / (K : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ r.val + 1 by omega)) (by positivity)
      have h2 : 𝒜        (𝒜        9) ≤ (1 / (K : ℝ)) * L := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        have : 0 ≤ 𝒜        (𝒜        9) := 𝒦               (by
          have : 𝒞        1 ≤ 9 := 𝓏.le.trans                  (by norm_num)
          simpa [𝓎           ] using 𝒬               (𝒿            1) this)
        nlinarith
      exact h2.trans (mul_le_mul_of_nonneg_right h1 hL_pos.le)
    have hexp1 : 𝒜        9 ≤ 𝒞        (((r.val + 1 : ℕ) : ℝ) / (K : ℝ) * L) := by
      have hlog9_pos : 0 < 𝒜        (9 : ℝ) := 𝒴            (by norm_num)
      calc 𝒜        9 = 𝒞        (𝒜        (𝒜        9)) := (𝓭            hlog9_pos).symm
        _ ≤ 𝒞        (((r.val + 1 : ℕ) : ℝ) / (K : ℝ) * L) := 𝓚.mpr               harg
    have hexp2 : (9 : ℝ) ≤ 𝒞        (𝒞        (((r.val + 1 : ℕ) : ℝ) / (K : ℝ) * L)) := by
      calc (9 : ℝ) = 𝒞        (𝒜        9) := (𝓭            (by norm_num)).symm
        _ ≤ 𝒞        (𝒞        (((r.val + 1 : ℕ) : ℝ) / (K : ℝ) * L)) := 𝓚.mpr               hexp1
    exact 𝓽            (by linarith)
  have hmass_tr : pmass (𝒪            (t r)) ≤ 𝒜        (𝒜        (t r : ℝ)) + C_M := by
    have := (abs_le.mp (hCM (t r) htr_ge3)).2
    unfold pmass; linarith
  have hll_tr_le : 𝒜        (𝒜        (t r : ℝ)) ≤ (((r.val + 1 : ℕ) : ℝ) / (K : ℝ)) * L := by
    have htr_le : (t r : ℝ) ≤ 𝒞        (𝒞        (((r.val + 1 : ℕ) : ℝ) / (K : ℝ) * L)) := by
      calc (t r : ℝ) ≤ (⌊𝒞        (𝒞        (((r.val + 1 : ℕ) : ℝ) / (K : ℝ) * L))⌋₊ : ℝ) := by
            exact_mod_cast min_le_right _ _
        _ ≤ 𝒞        (𝒞        (((r.val + 1 : ℕ) : ℝ) / (K : ℝ) * L)) := 𝓖            (by positivity)
    have h1 := 𝒬               (by exact_mod_cast (by omega : 0 < t r)) htr_le
    rw [𝓎           ] at h1
    have h2 := 𝒬               (𝒴            (by exact_mod_cast (by omega : 1 < t r))) h1
    rwa [𝓎           ] at h2
  have hll_step : (((r.val + 1 : ℕ) : ℝ) / (K : ℝ)) * L ≤
      𝒜        (𝒜        (3 * (d : ℝ))) + (η / 2) * L := by
    have h1K : (1 : ℝ) / (K : ℝ) ≤ η / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ hη).mp hK_ge; linarith
    by_cases hr0 : r₀ = 0
    · have hll3d_nn : 0 ≤ 𝒜        (𝒜        (3 * (d : ℝ))) := by
        apply 𝒦              
        have h3d : (3 : ℝ) ≤ 3 * (d : ℝ) := by
          exact_mod_cast (show 3 ≤ 3 * d by have := (mem_Icc.mp hd).1; omega)
        have : 𝒞        1 ≤ 3 * (d : ℝ) := 𝓏.le.trans                  (by linarith)
        simpa [𝓎           ] using 𝒬               (𝒿            1) this
      have hrval : r.val = 0 := hr0
      rw [hrval]; simp only [zero_add, 𝓵           ]
      nlinarith
    · have hprev_lt : t ⟨r₀ - 1, by omega⟩ < d := by
        by_contra hge; push Not at hge
        have hmin := Nat.find_min (show ∃ j : ℕ, ∃ hj : j < K, d ≤ t ⟨j, hj⟩ from
          let ⟨r', hr'⟩ := hex_r; ⟨r'.val, r'.isLt, hr'⟩) (show r₀ - 1 < r₀ by omega)
        exact hmin ⟨by omega, hge⟩
      have hprev_eq : t ⟨r₀ - 1, by omega⟩ =
          ⌊𝒞        (𝒞        (((r₀ : ℕ) : ℝ) / (K : ℝ) * L))⌋₊ := by
        have hltN : t ⟨r₀ - 1, by omega⟩ < N := lt_of_lt_of_le hprev_lt (mem_Icc.mp hd).2
        dsimp only [t] at hltN ⊢
        have hsub : r₀ - 1 + 1 = r₀ := by omega
        rw [hsub] at hltN ⊢
        omega
      have hexp_le_3d : 𝒞        (𝒞        (((r₀ : ℕ) : ℝ) / (K : ℝ) * L)) ≤ 3 * (d : ℝ) := by
        have hlt := 𝓊                    (𝒞        (𝒞        (((r₀ : ℕ) : ℝ) / (K : ℝ) * L)))
        rw [← hprev_eq] at hlt
        have : (t ⟨r₀ - 1, by omega⟩ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hprev_lt
        linarith [show (0 : ℝ) < d by exact_mod_cast (show 0 < d by have := (mem_Icc.mp hd).1; omega)]
      have hll_prev : ((r₀ : ℕ) : ℝ) / (K : ℝ) * L ≤ 𝒜        (𝒜        (3 * (d : ℝ))) := by
        have h1 := 𝒬               (𝒿            _) hexp_le_3d
        rw [𝓎           ] at h1
        have h2 := 𝒬               (𝒿            _) h1
        rwa [𝓎           ] at h2
      have hsplit : (((r.val + 1 : ℕ) : ℝ) / (K : ℝ)) * L =
          (((r₀ : ℕ) : ℝ) / (K : ℝ)) * L + (1 / (K : ℝ)) * L := by
        change (((r₀ + 1 : ℕ) : ℝ) / (K : ℝ)) * L = _; push_cast; ring
      rw [hsplit]
      nlinarith
  have hCM_le : C_M ≤ (η / 4) * L := by
    have := (div_lt_iff₀ hη).mp hL1; linarith
  have hexcess_r : (omegaTrunc n d : ℝ) ≤ (pcnt (𝒪            (t r)) n : ℝ) + (M₀ : ℝ) := by
    exact_mod_cast hexcess.trans (Nat.add_le_add_right hpcnt_mono M₀)
  linarith

/-! ### Part 4: Harmonic Sum Helpers & 5-Variable Divisor Factorization -/

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using 𝔲                   with
  | empty => simp
  | insert a s has ih =>
    rw [𝕽                    , 𝓿                 has]
    calc ∑ x ∈ t a ∪ s.biUnion t, f x
        ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
          have h := 𝕘                      (s₁ := t a) (s₂ := s.biUnion t) (f := f)
          have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := 𝓁                 fun x _ => hf x
          linarith
      _ ≤ ∑ x ∈ t a, f x + ∑ b ∈ s, ∑ x ∈ t b, f x := add_le_add le_rfl ih

/-- Elementary `∑_{j=0}^{J-1} (j + 1)^p ≤ C * (J + 1)^(p + 1)` for `p > -1`. -/
private lemma sum_nat_rpow_le {p : ℝ} (hp : -1 < p) :
    ∀ J : ℕ, ∑ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p ≤ (1 / (p + 1) + 1) * ((J + 1 : ℕ) : ℝ) ^ (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ p ≤ (((k + 1 : ℕ) : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1)) / (p + 1) ∨
      (k : ℝ) ^ p ≤ ((k : ℝ) ^ (p + 1) - ((k - 1 : ℕ) : ℝ) ^ (p + 1)) / (p + 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    by_cases hp0 : 0 ≤ p
    · left
      have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => t ^ (p + 1)) ((p + 1) * x ^ p) x := fun x hx => by
        have hxpos : 0 < x := lt_of_lt_of_le hk_pos hx.1
        simpa [add_sub_cancel_right] using 𝓦                          (Or.inl hxpos.ne') (p := p + 1)
      have hle : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (p + 1))
        (fun t => (p + 1) * t ^ p) hle
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => hderiv x (𝓪                       hx))
      have hden : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hden, div_one] at hmv
      have hkc : (k : ℝ) ^ p ≤ c ^ p := 𝒶                 hk_pos.le hc.1.le hp0
      rw [le_div_iff₀ hp1]; nlinarith
    · right
      push Not at hp0
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp only [𝓵           , 𝔢            , Nat.sub_self, 𝔧            ,
          𝔎              hp1.ne', sub_zero]
        rw [le_div_iff₀ hp1]; linarith
      · have hkm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
        have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - 1 < k by omega)
        have hderiv : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ),
            HasDerivAt (fun t : ℝ => t ^ (p + 1)) ((p + 1) * x ^ p) x := fun x hx => by
          have hxpos : 0 < x := lt_of_lt_of_le hkm_pos hx.1
          simpa [add_sub_cancel_right] using 𝓦                          (Or.inl hxpos.ne') (p := p + 1)
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (p + 1))
          (fun t => (p + 1) * t ^ p) hlt
          (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
          (fun x hx => hderiv x (𝓪                       hx))
        have hden : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
          rw [𝓧            hk]; simp
        rw [hden, div_one] at hmv
        have hkc : (k : ℝ) ^ p ≤ c ^ p :=
          𝒰                           (lt_of_lt_of_le hkm_pos hc.1.le) hc.2.le hp0.le
        rw [le_div_iff₀ hp1]; nlinarith
  intro J
  by_cases hp0 : 0 ≤ p
  · have htel : ∑ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p ≤
        (((J + 1 : ℕ) : ℝ) ^ (p + 1) - (1 : ℝ) ^ (p + 1)) / (p + 1) := by
      have hterm : ∀ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p ≤
          (((j + 2 : ℕ) : ℝ) ^ (p + 1) - ((j + 1 : ℕ) : ℝ) ^ (p + 1)) / (p + 1) := by
        intro j _
        have hle : ((j + 1 : ℕ) : ℝ) < ((j + 2 : ℕ) : ℝ) := by push_cast; linarith
        have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hderiv : ∀ x ∈ Set.Icc ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => t ^ (p + 1)) ((p + 1) * x ^ p) x := fun x hx => by
          simpa [add_sub_cancel_right] using 𝓦                          (Or.inl (lt_of_lt_of_le hjpos hx.1).ne') (p := p + 1)
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (p + 1))
          (fun t => (p + 1) * t ^ p) hle
          (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
          (fun x hx => hderiv x (𝓪                       hx))
        have hden : ((j + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [hden, div_one] at hmv
        have hkc : ((j + 1 : ℕ) : ℝ) ^ p ≤ c ^ p := 𝒶                 hjpos.le hc.1.le hp0
        rw [le_div_iff₀ hp1]; nlinarith
      calc ∑ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p
          ≤ ∑ j ∈ range J, ((((j + 1 + 1 : ℕ) : ℝ) ^ (p + 1) - ((j + 1 : ℕ) : ℝ) ^ (p + 1)) / (p + 1)) :=
            𝒢                 hterm
        _ = (∑ j ∈ range J, (((j + 1 + 1 : ℕ) : ℝ) ^ (p + 1) - ((j + 1 : ℕ) : ℝ) ^ (p + 1))) / (p + 1) :=
            (𝓺              ..).symm
        _ = (((J + 1 : ℕ) : ℝ) ^ (p + 1) - (1 : ℝ) ^ (p + 1)) / (p + 1) := by
            rw [𝔭                    (fun j => ((j + 1 : ℕ) : ℝ) ^ (p + 1))]; simp
    have hnn : (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ (p + 1) := by positivity
    rw [𝔢            ] at htel
    have h1 : (((J + 1 : ℕ) : ℝ) ^ (p + 1) - 1) / (p + 1) ≤ (1 / (p + 1)) * ((J + 1 : ℕ) : ℝ) ^ (p + 1) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hp1.le
    nlinarith
  · push Not at hp0
    have hterm : ∀ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p ≤
        (((j + 1 : ℕ) : ℝ) ^ (p + 1) - (j : ℝ) ^ (p + 1)) / (p + 1) := by
      intro j _
      rcases eq_or_lt_of_le (𝔁           j) with rfl | hj
      · simp only [zero_add, 𝓵           , 𝔢            , 𝔧            , 𝔎              hp1.ne', sub_zero]
        rw [le_div_iff₀ hp1]; linarith
      · have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
        have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hderiv : ∀ x ∈ Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => t ^ (p + 1)) ((p + 1) * x ^ p) x := fun x hx => by
          simpa [add_sub_cancel_right] using 𝓦                          (Or.inl (lt_of_lt_of_le hjpos hx.1).ne') (p := p + 1)
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (p + 1))
          (fun t => (p + 1) * t ^ p) hlt
          (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
          (fun x hx => hderiv x (𝓪                       hx))
        have hden : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
        rw [hden, div_one] at hmv
        have hkc : ((j + 1 : ℕ) : ℝ) ^ p ≤ c ^ p :=
          𝒰                           (lt_of_lt_of_le hjpos hc.1.le) hc.2.le hp0.le
        rw [le_div_iff₀ hp1]; nlinarith
    have htel : ∑ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p ≤ (J : ℝ) ^ (p + 1) / (p + 1) := by
      calc ∑ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p
          ≤ ∑ j ∈ range J, ((((j + 1 : ℕ) : ℝ) ^ (p + 1) - (j : ℝ) ^ (p + 1)) / (p + 1)) :=
            𝒢                 hterm
        _ = (∑ j ∈ range J, (((j + 1 : ℕ) : ℝ) ^ (p + 1) - (j : ℝ) ^ (p + 1))) / (p + 1) :=
            (𝓺              ..).symm
        _ = ((J : ℝ) ^ (p + 1) - (0 : ℝ) ^ (p + 1)) / (p + 1) := by
            rw [𝔭                    (fun j => (j : ℝ) ^ (p + 1))]; simp
        _ = (J : ℝ) ^ (p + 1) / (p + 1) := by rw [𝔎              hp1.ne', sub_zero]
    have hJle : (J : ℝ) ^ (p + 1) ≤ ((J + 1 : ℕ) : ℝ) ^ (p + 1) :=
      𝒶                 (𝒳               J) (by push_cast; linarith) hp1.le
    have hnn : (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ (p + 1) := by positivity
    calc ∑ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p
        ≤ (J : ℝ) ^ (p + 1) / (p + 1) := htel
      _ ≤ ((J + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) := div_le_div_of_nonneg_right hJle hp1.le
      _ ≤ (1 / (p + 1) + 1) * ((J + 1 : ℕ) : ℝ) ^ (p + 1) := by
          rw [add_mul, one_div_mul_eq_div, one_mul]; linarith

/-- Elementary tail `∑_{j ∈ Ico J₀ J} (j + 1)^(-q) ≤ (1/(q - 1) + 1) * (J₀ + 1)^(1 - q)` for `q > 1`. -/
private lemma sum_nat_rpow_tail_le {q : ℝ} (hq : 1 < q) (J₀ J : ℕ) :
    ∑ j ∈ Ico J₀ J, ((j + 1 : ℕ) : ℝ) ^ (-q) ≤ (1 / (q - 1) + 1) * ((J₀ + 1 : ℕ) : ℝ) ^ (1 - q) := by
  have hq1 : 0 < q - 1 := by linarith
  by_cases hJ : J ≤ J₀
  · rw [𝕿                   (by omega), 𝓒               ]; positivity
  push Not at hJ
  have hterm : ∀ j ∈ Ico (J₀ + 1) J, ((j + 1 : ℕ) : ℝ) ^ (-q) ≤
      (((j : ℝ) ^ (1 - q) - ((j + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1)) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by have := (mem_Ico.mp hj).1; omega)
    have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hderiv : ∀ x ∈ Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - q)) ((1 - q) * x ^ (-q)) x := fun x hx => by
      have hxpos : 0 < x := lt_of_lt_of_le hj_pos hx.1
      simpa [show 1 - q - 1 = -q by ring] using 𝓦                          (Or.inl hxpos.ne') (p := 1 - q)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - q))
      (fun t => (1 - q) * t ^ (-q)) hlt
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (𝓪                       hx))
    have hden : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hmv
    have hkc : ((j + 1 : ℕ) : ℝ) ^ (-q) ≤ c ^ (-q) :=
      𝒰                           (lt_of_lt_of_le hj_pos hc.1.le) hc.2.le (by linarith)
    rw [le_div_iff₀ hq1]; nlinarith
  have hsplit : Ico J₀ J = insert J₀ (Ico (J₀ + 1) J) := by
    ext x; simp only [mem_Ico, mem_insert]; omega
  rw [hsplit, 𝓿                 (by simp)]
  have htail : ∑ j ∈ Ico (J₀ + 1) J, ((j + 1 : ℕ) : ℝ) ^ (-q) ≤
      (((J₀ + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := by
    calc ∑ j ∈ Ico (J₀ + 1) J, ((j + 1 : ℕ) : ℝ) ^ (-q)
        ≤ ∑ j ∈ Ico (J₀ + 1) J, (((j : ℝ) ^ (1 - q) - ((j + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1)) :=
          𝒢                 hterm
      _ = (∑ j ∈ Ico (J₀ + 1) J, ((j : ℝ) ^ (1 - q) - ((j + 1 : ℕ) : ℝ) ^ (1 - q))) / (q - 1) :=
          (𝓺              ..).symm
      _ = (((J₀ + 1 : ℕ) : ℝ) ^ (1 - q) - (J : ℝ) ^ (1 - q)) / (q - 1) := by
          have htel : ∀ a b : ℕ, a ≤ b →
              ∑ j ∈ Ico a b, ((j : ℝ) ^ (1 - q) - ((j + 1 : ℕ) : ℝ) ^ (1 - q)) =
              (a : ℝ) ^ (1 - q) - (b : ℝ) ^ (1 - q) := by
            intro a b hab
            induction b, hab using 𝕊                with
            | base => simp
            | succ k hak ih =>
              rw [𝕜                       hak, ih]; ring
          rw [htel (J₀ + 1) J (by omega)]
      _ ≤ (((J₀ + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1) :=
          div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (J : ℝ) ^ (1 - q) by positivity]) hq1.le
  have hfirst : ((J₀ + 1 : ℕ) : ℝ) ^ (-q) ≤ ((J₀ + 1 : ℕ) : ℝ) ^ (1 - q) :=
    𝒱                                (by exact_mod_cast (show 1 ≤ J₀ + 1 by omega)) (by linarith)
  rw [add_mul, one_div_mul_eq_div, one_mul]
  linarith

/-- Weighted harmonic sum `∑_{m=1}^M 3^(-Ω(m)) / m * (log(3m))^γ ≤ C * (log(3M))^(γ + 1/3 + η)` for `γ > -1/3`. -/
private lemma sum_weighted_rpow_le (γ η : ℝ) (hγ : -(1 / 3 : ℝ) < γ) (hη : 0 < η) (hη2 : η < 2 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Icc 1 M, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ ≤
        C * (𝒜        (3 * (M : ℝ))) ^ (γ + 1 / 3 + η) := by
  obtain ⟨C₁, hC₁, hdyad⟩ := sum_dyadic_third_pow_div_le η hη hη2
  set p := γ - 2 / 3 + η
  have hp : -1 < p := by dsimp [p]; linarith
  have hlog2_pos : 0 < 𝒜        2 := 𝒴            (by norm_num)
  have hlog3_pos : 0 < 𝒜        3 := 𝒴            (by norm_num)
  set K_log : ℝ := max ((𝒜        2) ^ γ) ((2 * 𝒜        3) ^ γ)
  have hKlog_pos : 0 < K_log := lt_of_lt_of_le (𝒻                    hlog2_pos γ) (le_max_left _ _)
  set C₂ : ℝ := C₁ * K_log * (1 / (p + 1) + 1) * ((3 / 𝒜        2) ^ (p + 1)) + (𝒜        3) ^ γ / (𝒜        3) ^ (p + 1)
  have hC₂_pos : 0 < C₂ := by
    have hp1 : 0 < p + 1 := by linarith
    have h1 : 0 < (𝒜        3) ^ γ := 𝒻                    hlog3_pos γ
    have h2 : 0 < (𝒜        3) ^ (p + 1) := 𝒻                    hlog3_pos (p + 1)
    have h3 : 0 < (3 / 𝒜        2) ^ (p + 1) := 𝒻                    (by positivity) (p + 1)
    dsimp only [C₂]; positivity
  refine ⟨C₂, hC₂_pos, fun M hM => ?_⟩
  set J := Nat.log 2 M + 1
  have hcov : Icc 1 M ⊆ insert 1 ((range J).biUnion fun j => Ioc (2 ^ j) (2 ^ (j + 1))) := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · exact mem_insert_self 1 _
    · refine mem_insert_of_mem (mem_biUnion.mpr ⟨Nat.log 2 (m - 1), ?_, ?_⟩)
      · rw [mem_range]
        have : Nat.log 2 (m - 1) ≤ Nat.log 2 M := 𝔔                  (by omega)
        omega
      · rw [mem_Ioc]
        have h1 : 2 ^ Nat.log 2 (m - 1) ≤ m - 1 := 𝔒                   2 (by omega)
        have h2 : m - 1 < 2 ^ (Nat.log 2 (m - 1) + 1) := 𝔄                        (by decide) (m - 1)
        omega
  have hsum_cov : ∑ m ∈ Icc 1 M, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ ≤
      (𝒜        3) ^ γ +
      ∑ j ∈ range J, ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)),
        (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ := by
    calc _ ≤ ∑ m ∈ insert 1 ((range J).biUnion fun j => Ioc (2 ^ j) (2 ^ (j + 1))),
            (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ :=
          𝒩                                     hcov (fun m hm _ => by
            have : 0 ≤ 𝒜        (3 * (m : ℝ)) := by
              rcases 𝓓                  m with rfl | hm0
              · simp
              · exact 𝒦               (by exact_mod_cast (show 1 ≤ 3 * m by omega))
            positivity)
      _ ≤ (𝒜        3) ^ γ + ∑ m ∈ (range J).biUnion fun j => Ioc (2 ^ j) (2 ^ (j + 1)),
            (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ := by
          by_cases h1 : 1 ∈ (range J).biUnion fun j => Ioc (2 ^ j) (2 ^ (j + 1))
          · rw [𝕭                       h1]; linarith [𝒻                    hlog3_pos γ]
          · rw [𝓿                 h1]; simp
      _ ≤ (𝒜        3) ^ γ + ∑ j ∈ range J, ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)),
            (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ := by
          gcongr
          exact sum_biUnion_le_nonneg fun m => by
            rcases 𝓓                  m with rfl | hm0
            · simp
            · have : 0 ≤ 𝒜        (3 * (m : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * m by omega))
              positivity
  -- Bound each shell j
  have hshell : ∀ j ∈ range J,
      ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ ≤
        (C₁ * K_log) * ((j + 1 : ℕ) : ℝ) ^ p := by
    intro j _
    have hlog_rpow : ∀ m : ℕ, m ∈ Ioc ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)) →
        (𝒜        (3 * (m : ℝ))) ^ γ ≤ K_log * ((j + 1 : ℕ) : ℝ) ^ γ := by
      intro m hm
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
      have hlo_log : ((j + 1 : ℕ) : ℝ) * 𝒜        2 ≤ 𝒜        (3 * (m : ℝ)) := by
        rw [← 𝓌           ]
        refine 𝒬               (by positivity) ?_
        have : 2 ^ (j + 1) ≤ 3 * m := by rw [pow_succ]; omega
        exact_mod_cast this
      have hhi_log : 𝒜        (3 * (m : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) * (2 * 𝒜        3) := by
        have hm0 : 0 < m := by omega
        have h1 : 3 * (m : ℝ) ≤ (3 : ℝ) ^ (2 * (j + 1)) := by
          have : 3 * m ≤ 3 ^ (2 * (j + 1)) := by
            calc 3 * m ≤ 3 * 2 ^ (j + 1) := 𝓀                   3 hhi
              _ ≤ 3 * 3 ^ (j + 1) := 𝓀                   3 (𝔸                   (by decide) _)
              _ = 3 ^ (j + 2) := by ring
              _ ≤ 3 ^ (2 * (j + 1)) := 𝓇                    (by decide) (by omega)
          exact_mod_cast this
        have h2 := 𝒬               (by positivity) h1
        rw [𝓌           ] at h2; push_cast at h2 ⊢; linarith
      by_cases hγ0 : 0 ≤ γ
      · calc (𝒜        (3 * (m : ℝ))) ^ γ
            ≤ (((j + 1 : ℕ) : ℝ) * (2 * 𝒜        3)) ^ γ :=
              𝒶                 (𝒦               (by exact_mod_cast (show 1 ≤ 3 * m by omega))) hhi_log hγ0
          _ = (2 * 𝒜        3) ^ γ * ((j + 1 : ℕ) : ℝ) ^ γ := by
              rw [𝓠             (by positivity) (by positivity), mul_comm]
          _ ≤ K_log * ((j + 1 : ℕ) : ℝ) ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · push Not at hγ0
        calc (𝒜        (3 * (m : ℝ))) ^ γ
            ≤ (((j + 1 : ℕ) : ℝ) * 𝒜        2) ^ γ :=
              𝒰                           (by positivity) hlo_log hγ0.le
          _ = (𝒜        2) ^ γ * ((j + 1 : ℕ) : ℝ) ^ γ := by
              rw [𝓠             (by positivity) hlog2_pos.le, mul_comm]
          _ ≤ K_log * ((j + 1 : ℕ) : ℝ) ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ
        ≤ ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (K_log * ((j + 1 : ℕ) : ℝ) ^ γ) :=
          𝒢                 fun m hm => mul_le_mul_of_nonneg_left (hlog_rpow m hm) (by positivity)
      _ = (∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)) * (K_log * ((j + 1 : ℕ) : ℝ) ^ γ) :=
          (𝓂              ..).symm
      _ ≤ (C₁ * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) * (K_log * ((j + 1 : ℕ) : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_right (hdyad j) (by positivity)
      _ = (C₁ * K_log) * ((j + 1 : ℕ) : ℝ) ^ p := by
          rw [show (C₁ * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) * (K_log * ((j + 1 : ℕ) : ℝ) ^ γ) =
            (C₁ * K_log) * (((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ γ) by ring,
            ← 𝒷             (by positivity)]
          congr 2; dsimp [p]; ring
  have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ (3 / 𝒜        2) * 𝒜        (3 * (M : ℝ)) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ) := by exact_mod_cast 𝔒                   2 (by omega)
    have hlogM : (Nat.log 2 M : ℝ) * 𝒜        2 ≤ 𝒜        (M : ℝ) := by
      rw [← 𝓌           ]; exact 𝒬               (by positivity) hpow
    have hlog3M : 𝒜        3 + 𝒜        (M : ℝ) = 𝒜        (3 * (M : ℝ)) :=
      (𝓴            (by norm_num) (by exact_mod_cast (show M ≠ 0 by omega))).symm
    have hlog23 : 2 * 𝒜        2 ≤ 2 * 𝒜        3 := by
      have : 𝒜        2 ≤ 𝒜        3 := 𝒬               (by norm_num) (by norm_num)
      linarith
    have hJeq : ((J + 1 : ℕ) : ℝ) = (Nat.log 2 M : ℝ) + 2 := by dsimp [J]; push_cast; ring
    rw [hJeq, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    nlinarith [𝒦               (show (1 : ℝ) ≤ M by exact_mod_cast hM)]
  have hp1_eq : p + 1 = γ + 1 / 3 + η := by dsimp [p]; ring
  have hp1_pos : 0 < p + 1 := by linarith
  have hsum_shells : ∑ j ∈ range J, ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)),
        (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ ≤
      C₁ * K_log * (1 / (p + 1) + 1) * ((3 / 𝒜        2) ^ (p + 1)) * (𝒜        (3 * (M : ℝ))) ^ (p + 1) := by
    calc _ ≤ ∑ j ∈ range J, (C₁ * K_log) * ((j + 1 : ℕ) : ℝ) ^ p := 𝒢                 hshell
      _ = (C₁ * K_log) * ∑ j ∈ range J, ((j + 1 : ℕ) : ℝ) ^ p := (𝒯              ..).symm
      _ ≤ (C₁ * K_log) * ((1 / (p + 1) + 1) * ((J + 1 : ℕ) : ℝ) ^ (p + 1)) :=
          mul_le_mul_of_nonneg_left (sum_nat_rpow_le hp J) (by positivity)
      _ ≤ (C₁ * K_log) * ((1 / (p + 1) + 1) * (((3 / 𝒜        2) * 𝒜        (3 * (M : ℝ))) ^ (p + 1))) := by
          gcongr
      _ = C₁ * K_log * (1 / (p + 1) + 1) * ((3 / 𝒜        2) ^ (p + 1)) * (𝒜        (3 * (M : ℝ))) ^ (p + 1) := by
          rw [𝓠             (by positivity) (𝒦               (by exact_mod_cast (show 1 ≤ 3 * M by omega)))]; ring
  have hlog3M_ge : 𝒜        3 ≤ 𝒜        (3 * (M : ℝ)) :=
    𝒬               (by norm_num) (by exact_mod_cast (show 3 ≤ 3 * M by omega))
  have hfirst_le : (𝒜        3) ^ γ ≤
      ((𝒜        3) ^ γ / (𝒜        3) ^ (p + 1)) * (𝒜        (3 * (M : ℝ))) ^ (p + 1) := by
    have hrpow_ge : (𝒜        3) ^ (p + 1) ≤ (𝒜        (3 * (M : ℝ))) ^ (p + 1) :=
      𝒶                 hlog3_pos.le hlog3M_ge hp1_pos.le
    calc (𝒜        3) ^ γ
        = ((𝒜        3) ^ γ / (𝒜        3) ^ (p + 1)) * (𝒜        3) ^ (p + 1) := by
          field_simp [(𝒻                    hlog3_pos (p + 1)).ne']
      _ ≤ ((𝒜        3) ^ γ / (𝒜        3) ^ (p + 1)) * (𝒜        (3 * (M : ℝ))) ^ (p + 1) :=
          mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
  rw [← hp1_eq]
  calc _ ≤ (𝒜        3) ^ γ + ∑ j ∈ range J, ∑ m ∈ Ioc (2 ^ j) (2 ^ (j + 1)),
            (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) * (𝒜        (3 * (m : ℝ))) ^ γ := hsum_cov
    _ ≤ ((𝒜        3) ^ γ / (𝒜        3) ^ (p + 1)) * (𝒜        (3 * (M : ℝ))) ^ (p + 1) +
        C₁ * K_log * (1 / (p + 1) + 1) * ((3 / 𝒜        2) ^ (p + 1)) * (𝒜        (3 * (M : ℝ))) ^ (p + 1) :=
        add_le_add hfirst_le hsum_shells
    _ = C₂ * (𝒜        (3 * (M : ℝ))) ^ (p + 1) := by dsimp [C₂]; ring

/-- Shifted log harmonic sum `∑_{a=1}^M 3^(-Ω(a))/a * (log(3 a U))^(-2/3 + η) ≤ C * (log(3 U))^(-1/3 + 2η)`. -/
private lemma sum_log_shift_le (η : ℝ) (hη : 0 < η) (hη12 : η < 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ U M : ℕ, 1 ≤ U → 1 ≤ M →
      ∑ a ∈ Icc 1 M, (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
        C * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) := by
  obtain ⟨C₀, hC₀, hbase⟩ := sum_weighted_rpow_le 0 η (by norm_num) hη (by linarith)
  obtain ⟨C₁, hC₁, hdyad⟩ := sum_dyadic_third_pow_div_le η hη (by linarith)
  set q : ℝ := 4 / 3 - 2 * η
  have hq : 1 < q := by dsimp [q]; linarith
  have hlog2_pos : 0 < 𝒜        2 := 𝒴            (by norm_num)
  set C_tail : ℝ := C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η) * (1 / (q - 1) + 1) * ((3 / 𝒜        2) ^ (1 / 3 - 2 * η))
  refine ⟨C₀ + C_tail, by positivity, fun U M hU hM => ?_⟩
  have hsplit : ∑ a ∈ Icc 1 M, (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) =
      (∑ a ∈ (Icc 1 M).filter (· ≤ U), (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) +
      (∑ a ∈ (Icc 1 M).filter (fun a : ℕ => ¬ a ≤ U), (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
    (𝓜                                    _ _ _).symm
  have hlog3U_pos : 0 < 𝒜        (3 * (U : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * U by omega))
  -- Part 1: a ≤ U
  have hpart1 : ∑ a ∈ (Icc 1 M).filter (· ≤ U),
        (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      C₀ * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) := by
    have hsub : (Icc 1 M).filter (· ≤ U) ⊆ Icc 1 U := fun a ha =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
    calc _ ≤ ∑ a ∈ (Icc 1 M).filter (· ≤ U),
            (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * (U : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
          refine 𝒢                 fun a ha => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have ha1 : 1 ≤ a := (mem_Icc.mp (mem_filter.mp ha).1).1
          exact 𝒰                           hlog3U_pos
            (𝒬               (by positivity) (by exact_mod_cast (show 3 * U ≤ 3 * (a * U) by nlinarith)))
            (by linarith)
      _ = (∑ a ∈ (Icc 1 M).filter (· ≤ U), (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
            (𝒜        (3 * (U : ℝ))) ^ (-(2 / 3 : ℝ) + η) := (𝓂              ..).symm
      _ ≤ (∑ a ∈ Icc 1 U, (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * (a : ℝ))) ^ (0 : ℝ)) *
            (𝒜        (3 * (U : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simp_rw [𝔏             , mul_one]
          exact 𝒩                                     hsub (fun _ _ _ => by positivity)
      _ ≤ (C₀ * (𝒜        (3 * (U : ℝ))) ^ (0 + 1 / 3 + η)) * (𝒜        (3 * (U : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
          mul_le_mul_of_nonneg_right (hbase U hU) (by positivity)
      _ = C₀ * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) := by
          rw [mul_assoc, ← 𝒷             hlog3U_pos]; congr 2; ring
  -- Part 2: a > U
  have hpart2 : ∑ a ∈ (Icc 1 M).filter (fun a : ℕ => ¬ a ≤ U),
        (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      C_tail * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) := by
    set J₀ := Nat.log 2 U
    set J := Nat.log 2 M + 1
    have hcov : (Icc 1 M).filter (fun a : ℕ => ¬ a ≤ U) ⊆ (Ico J₀ J).biUnion fun j => Ioc (2 ^ j) (2 ^ (j + 1)) := by
      intro a ha
      obtain ⟨haIcc, haU⟩ := mem_filter.mp ha
      obtain ⟨ha1, haM⟩ := mem_Icc.mp haIcc
      push Not at haU
      refine mem_biUnion.mpr ⟨Nat.log 2 (a - 1), ?_, ?_⟩
      · rw [mem_Ico]
        exact ⟨𝔔                  (by omega), by have := 𝔔                  (b := 2) (show a - 1 ≤ M by omega); omega⟩
      · rw [mem_Ioc]
        exact ⟨𝕁                  (𝔒                   2 (by omega)) (by omega),
          by have := 𝔄                        (by decide : 1 < 2) (a - 1); omega⟩
    have hshell : ∀ j ∈ Ico J₀ J,
        ∑ a ∈ Ioc (2 ^ j) (2 ^ (j + 1)),
          (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
          (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) * ((j + 1 : ℕ) : ℝ) ^ (-q) := by
      intro j _
      have hlog_bd : ∀ a ∈ Ioc (2 ^ j) (2 ^ (j + 1)),
          (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
            (𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := by
        intro a ha
        have hlo : ((j + 1 : ℕ) : ℝ) * 𝒜        2 ≤ 𝒜        (3 * ((a * U : ℕ) : ℝ)) := by
          rw [← 𝓌           ]
          refine 𝒬               (by positivity) ?_
          have ha_gt : 2 ^ j < a := (mem_Ioc.mp ha).1
          have : 2 ^ (j + 1) ≤ 3 * (a * U) := by
            have h1 : 2 ^ (j + 1) ≤ 3 * a := by rw [pow_succ]; omega
            exact h1.trans (𝓀                   3 (Nat.le_mul_of_pos_right a hU))
          exact_mod_cast this
        calc (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)
            ≤ (((j + 1 : ℕ) : ℝ) * 𝒜        2) ^ (-(2 / 3 : ℝ) + η) :=
              𝒰                           (by positivity) hlo (by linarith)
          _ = (𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) := by
              rw [𝓠             (by positivity) hlog2_pos.le, mul_comm]
      calc _ ≤ ∑ a ∈ Ioc (2 ^ j) (2 ^ (j + 1)),
              (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) *
                ((𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) :=
            𝒢                 fun a ha => mul_le_mul_of_nonneg_left (hlog_bd a ha) (by positivity)
        _ = (∑ a ∈ Ioc (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
              ((𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) :=
            (𝓂              ..).symm
        _ ≤ (C₁ * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) *
              ((𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) :=
            mul_le_mul_of_nonneg_right (hdyad j) (by positivity)
        _ = (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) * ((j + 1 : ℕ) : ℝ) ^ (-q) := by
            rw [show (C₁ * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) *
                ((𝒜        2) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) =
              (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) *
                (((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η) * ((j + 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ) + η)) by ring,
              ← 𝒷             (by positivity)]
            congr 2; dsimp [q]; ring
    have hJ₀_ge : (𝒜        2 / 3) * 𝒜        (3 * (U : ℝ)) ≤ ((J₀ + 1 : ℕ) : ℝ) := by
      have hU_lt : (U : ℝ) < (2 : ℝ) ^ (J₀ + 1) := by
        exact_mod_cast 𝔄                        (by decide : 1 < 2) U
      have h3U : 3 * (U : ℝ) ≤ (2 : ℝ) ^ (J₀ + 3) := by
        calc 3 * (U : ℝ) ≤ 4 * (2 : ℝ) ^ (J₀ + 1) := by linarith
          _ = (2 : ℝ) ^ (J₀ + 3) := by ring
      have hlog := 𝒬               (by positivity) h3U
      rw [𝓌           ] at hlog
      have hJ3 : ((J₀ + 3 : ℕ) : ℝ) ≤ 3 * ((J₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1 : 𝒜        (3 * (U : ℝ)) ≤ 3 * ((J₀ + 1 : ℕ) : ℝ) * 𝒜        2 := by nlinarith
      have hlog2_le1 : 𝒜        2 ≤ 1 := by linarith [𝔶                 ]
      -- wait: we want (log 2 / 3) * log(3U) ≤ J₀ + 1, which is log(3U) ≤ (3 / log 2) * (J₀ + 1)!
      -- Above gives log(3U) ≤ 3 * log 2 * (J₀ + 1) ≤ (3 / log 2) * (J₀ + 1) since log 2 ≤ 1!
      have h2 : 3 * ((J₀ + 1 : ℕ) : ℝ) * 𝒜        2 * 𝒜        2 ≤ 3 * ((J₀ + 1 : ℕ) : ℝ) := by nlinarith
      nlinarith
    have hrpow_J₀ : ((J₀ + 1 : ℕ) : ℝ) ^ (1 - q) ≤
        ((3 / 𝒜        2) ^ (1 / 3 - 2 * η)) * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) := by
      have h1q : 1 - q = -(1 / 3 : ℝ) + 2 * η := by dsimp [q]; ring
      rw [h1q]
      calc ((J₀ + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + 2 * η)
          ≤ ((𝒜        2 / 3) * 𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) :=
            𝒰                           (by positivity) hJ₀_ge (by linarith)
        _ = (𝒜        2 / 3) ^ (-(1 / 3 : ℝ) + 2 * η) * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) :=
            𝓠             (by positivity) hlog3U_pos.le
        _ = ((3 / 𝒜        2) ^ (1 / 3 - 2 * η)) * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) := by
            congr 1
            rw [show -(1 / 3 : ℝ) + 2 * η = -(1 / 3 - 2 * η) by ring,
              𝓰             (by positivity), ← 𝖊             (by positivity), inv_div]
    calc _ ≤ ∑ a ∈ (Ico J₀ J).biUnion fun j => Ioc (2 ^ j) (2 ^ (j + 1)),
            (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
          𝒩                                     hcov (fun a _ _ => by
            rcases 𝓓                  a with rfl | ha0
            · simp
            · have : 0 ≤ 𝒜        (3 * ((a * U : ℕ) : ℝ)) :=
                𝒦               (by exact_mod_cast (show 1 ≤ 3 * (a * U) by nlinarith))
              positivity)
      _ ≤ ∑ j ∈ Ico J₀ J, ∑ a ∈ Ioc (2 ^ j) (2 ^ (j + 1)),
            (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * U : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
          sum_biUnion_le_nonneg fun a => by
            rcases 𝓓                  a with rfl | ha0
            · simp
            · have : 0 ≤ 𝒜        (3 * ((a * U : ℕ) : ℝ)) :=
                𝒦               (by exact_mod_cast (show 1 ≤ 3 * (a * U) by nlinarith))
              positivity
      _ ≤ ∑ j ∈ Ico J₀ J, (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) * ((j + 1 : ℕ) : ℝ) ^ (-q) :=
          𝒢                 hshell
      _ = (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) * ∑ j ∈ Ico J₀ J, ((j + 1 : ℕ) : ℝ) ^ (-q) :=
          (𝒯              ..).symm
      _ ≤ (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) * ((1 / (q - 1) + 1) * ((J₀ + 1 : ℕ) : ℝ) ^ (1 - q)) :=
          mul_le_mul_of_nonneg_left (sum_nat_rpow_tail_le hq J₀ J) (by positivity)
      _ ≤ (C₁ * (𝒜        2) ^ (-(2 / 3 : ℝ) + η)) *
            ((1 / (q - 1) + 1) * (((3 / 𝒜        2) ^ (1 / 3 - 2 * η)) * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η))) := by
          gcongr
      _ = C_tail * (𝒜        (3 * (U : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) := by dsimp [C_tail]; ring
  rw [hsplit, add_mul]; exact add_le_add hpart1 hpart2

/-- Double sum `∑_{u, b ≤ M} 3^(-Ω(u)-Ω(b))/(ub) * (log(3 b u))^(-2/3 + η) ≤ C * (log(3 M))^(3η)`. -/
private lemma sum_pair_log_shift_le (η : ℝ) (hη : 0 < η) (hη12 : η < 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∑ u ∈ Icc 1 M, ∑ b ∈ Icc 1 M,
        (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
        C * (𝒜        (3 * (M : ℝ))) ^ (3 * η) := by
  obtain ⟨C₁, hC₁, hsh⟩ := sum_log_shift_le η hη hη12
  obtain ⟨C₂, hC₂, hwt⟩ := sum_weighted_rpow_le (-(1 / 3 : ℝ) + 2 * η) η (by linarith) hη (by linarith)
  refine ⟨C₁ * C₂, by positivity, fun M hM => ?_⟩
  calc ∑ u ∈ Icc 1 M, ∑ b ∈ Icc 1 M,
          (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
            (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)
      = ∑ u ∈ Icc 1 M, (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) *
          ∑ b ∈ Icc 1 M, (1 / 3 : ℝ) ^ cardFactors b / (b : ℝ) *
            (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
        refine 𝒥                rfl fun u _ => ?_
        rw [𝒯             ]
        exact 𝒥                rfl fun b _ => by ring
    _ ≤ ∑ u ∈ Icc 1 M, (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) *
          (C₁ * (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η)) := by
        refine 𝒢                 fun u hu =>
          mul_le_mul_of_nonneg_left (hsh u M (mem_Icc.mp hu).1 hM) (by positivity)
    _ = C₁ * ∑ u ∈ Icc 1 M, (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) *
          (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) := by
        rw [𝒯             ]; exact 𝒥                rfl fun u _ => by ring
    _ ≤ C₁ * (C₂ * (𝒜        (3 * (M : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η + 1 / 3 + η)) :=
        mul_le_mul_of_nonneg_left (hwt M hM) hC₁.le
    _ = (C₁ * C₂) * (𝒜        (3 * (M : ℝ))) ^ (3 * η) := by
        rw [show -(1 / 3 : ℝ) + 2 * η + 1 / 3 + η = 3 * η by ring]; ring

/-- Elementary `omegaTrunc` lower bound when `m ≤ 2 * d` and `2 ≤ d`: at most one prime factor of `m` exceeds `d`. -/
private lemma cardFactors_le_omegaTrunc_add_one {m d : ℕ} (hm : 0 < m) (hd : 2 ≤ d) (hmd : m ≤ 2 * d) :
    cardFactors m ≤ omegaTrunc m d + 1 := by
  have hsplit : cardFactors m = omegaTrunc m d +
      ∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), m.factorization p := by
    rw [cardFactors_eq_sum_factorization, omegaTrunc]
    exact (𝓜                                    _ _ _).symm
  suffices h : ∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), m.factorization p ≤ 1 by omega
  by_contra hgt
  have hge2 : 2 ≤ ∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), m.factorization p := by omega
  have hprod : ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), p ^ m.factorization p ∣ m := by
    have h1 : ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), p ^ m.factorization p ∣
        ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      𝕣                              _ _ _ (filter_subset _ _)
    have hprod_eq : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      have h := Nat.factorization_prod_pow_eq_self hm.ne'
      rwa [Finsupp.prod, 𝓯                        ] at h
    exact h1.trans (dvd_of_eq hprod_eq)
  have hle_m : ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), p ^ m.factorization p ≤ m :=
    𝓗             hm hprod
  have hge_d : (d + 1) ^ (∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), m.factorization p) ≤
      ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), p ^ m.factorization p := by
    rw [← 𝕞                         ]
    exact 𝕠                    fun p hp =>
      𝔸                   (by have := (mem_filter.mp hp).2; omega) _
  have hsq : (d + 1) ^ 2 ≤ (d + 1) ^ (∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ d), m.factorization p) :=
    𝓇                    (by omega) hge2
  nlinarith

/-- Divisor factorization of a non-consecutive close coprime divisor triple `(d, t, d')` of `n`. -/
private lemma divisor_triple_factorization {n d t d' : ℕ} {Δ : ℝ}
    (hn : 0 < n) (hd : d ∣ n) (ht : t ∣ n) (hd' : d' ∣ n)
    (hdt : d < t) (htd' : t < d') (hcop : 𝓳           d d')
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4) (hlog : 𝒜        ((d' : ℝ) / (d : ℝ)) ≤ Δ) :
    let a := Nat.gcd t d
    let b := Nat.gcd t d'
    let u := t / (a * b)
    let x := d / a
    let y := d' / b
    let k := n / (a * b * u * x * y)
    0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < x ∧ 0 < y ∧ 0 < k ∧
    d = a * x ∧ d' = b * y ∧ t = a * b * u ∧ k * (a * b * u * x * y) = n ∧
    𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
    ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
    omegaTrunc k d + cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y ≤
      omegaTrunc n d + 2 := by
  intro a b u x y k
  have hd0 : 0 < d := 𝔉                     hd hn
  have ht0 : 0 < t := by omega
  have hd'0 : 0 < d' := by omega
  have ha0 : 0 < a := 𝔬                       d ht0
  have hb0 : 0 < b := 𝔬                       d' ht0
  have hab_cop : 𝓳           a b := hcop.coprime_dvd_left (𝔂                 t d) |>.coprime_dvd_right (𝔂                 t d')
  have hab_dvd_t : a * b ∣ t := hab_cop.mul_dvd_of_dvd_of_dvd (𝕌                t d) (𝕌                t d')
  have ht_eq : t = a * b * u := (𝓻                   hab_dvd_t).symm
  have hd_eq : d = a * x := (𝓻                   (𝔂                 t d)).symm
  have hd'_eq : d' = b * y := (𝓻                   (𝔂                 t d')).symm
  have hu0 : 0 < u := 𝓲                  fun h => by simp [h] at ht_eq; omega
  have hx0 : 0 < x := 𝓲                  fun h => by simp [h] at hd_eq; omega
  have hy0 : 0 < y := 𝓲                  fun h => by simp [h] at hd'_eq; omega
  have hdd'_dvd : d * d' ∣ n := hcop.mul_dvd_of_dvd_of_dvd hd hd'
  have hgcd_t_dd' : Nat.gcd t (d * d') = a * b := 𝓳.gcd_mul           t hcop
  have hlcm_dvd : a * b * u * x * y ∣ n := by
    have hlcm_eq : Nat.lcm t (d * d') = a * b * u * x * y := by
      have h1 := Nat.gcd_mul_lcm t (d * d')
      rw [hgcd_t_dd'] at h1
      have h2 : a * b * (a * b * u * x * y) = t * (d * d') := by
        rw [ht_eq, hd_eq, hd'_eq]; ring
      exact Nat.eq_of_mul_eq_mul_left (𝓘           ha0 hb0) (h1.trans h2.symm)
    rw [← hlcm_eq]
    exact Nat.lcm_dvd ht hdd'_dvd
  have hk_eq : k * (a * b * u * x * y) = n := by
    rw [mul_comm]; exact 𝓻                   hlcm_dvd
  have hk0 : 0 < k := 𝓲                  fun h => by simp [h] at hk_eq; omega
  have hratio : (d' : ℝ) ≤ 𝒞        Δ * (d : ℝ) := by
    have h1 := 𝓚.mpr               hlog
    rw [𝓭            (div_pos (by exact_mod_cast hd'0) (by exact_mod_cast hd0)),
      div_le_iff₀ (by exact_mod_cast hd0)] at h1
    linarith
  have hlt1 : x < b * u := by
    have : a * x < a * (b * u) := by rw [← hd_eq, ← mul_assoc, ← ht_eq]; exact hdt
    exact 𝔤                         this
  have hlt2 : a * u < y := by
    have : b * (a * u) < b * y := by
      rw [show b * (a * u) = a * b * u by ring, ← ht_eq, ← hd'_eq]; exact htd'
    exact 𝔤                         this
  have hlo_x : 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) := by
    have h1 : ((a * b * u : ℕ) : ℝ) < 𝒞        Δ * ((a * x : ℕ) : ℝ) := by
      rw [← ht_eq, ← hd_eq]
      exact lt_of_lt_of_le (by exact_mod_cast htd') hratio
    push_cast at h1
    have h2 : (b : ℝ) * (u : ℝ) < 𝒞        Δ * (x : ℝ) :=
      lt_of_mul_lt_mul_left (show (a : ℝ) * ((b : ℝ) * (u : ℝ)) < (a : ℝ) * (𝒞        Δ * (x : ℝ)) by linarith)
        (by positivity)
    have hmul := mul_lt_mul_of_pos_left h2 (𝒿            (-Δ))
    have hmul' : 𝒞        (-Δ) * ((b : ℝ) * (u : ℝ)) < (𝒞        (-Δ) * 𝒞        Δ) * (x : ℝ) := by linarith
    rw [← 𝓮           , neg_add_cancel, 𝔣            , one_mul] at hmul'
    simpa [𝔙           ] using hmul'
  have hhi_y : (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ) := by
    have h1 : (b : ℝ) * (y : ℝ) ≤ 𝒞        Δ * ((a : ℝ) * (x : ℝ)) := by
      have : (d' : ℝ) ≤ 𝒞        Δ * (d : ℝ) := hratio
      rw [hd'_eq, hd_eq] at this; push_cast at this; linarith
    have h2 : (a : ℝ) * (x : ℝ) < (a : ℝ) * ((b : ℝ) * (u : ℝ)) := by
      have : (x : ℝ) < (b : ℝ) * (u : ℝ) := by exact_mod_cast hlt1
      nlinarith [show (0 : ℝ) < a by exact_mod_cast ha0]
    have h3 : (b : ℝ) * (y : ℝ) < (b : ℝ) * (𝒞        Δ * ((a : ℝ) * (u : ℝ))) := by
      have := mul_lt_mul_of_pos_left h2 (𝒿            Δ)
      linarith
    have h4 := lt_of_mul_lt_mul_left h3 (show (0 : ℝ) ≤ b by positivity)
    simpa [𝔙           ] using h4
  have hexp_le2 : 𝒞        Δ ≤ 2 := by
    have h1 := 𝒾                   (-Δ)
    rw [𝓔           ] at h1
    have h2 : (1 - Δ) ≤ (𝒞        Δ)⁻¹ := by linarith
    have h3 := (le_inv_comm₀ (by linarith) (𝒿            Δ)).mp h2
    have h4 : (1 - Δ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hd_ge2 : 2 ≤ d := by
    by_contra h1; push Not at h1
    have hd1 : d = 1 := by omega
    have : (d' : ℝ) ≤ 2 := by rw [hd1] at hratio; simp at hratio; linarith
    have hd'2 : d' ≤ 2 := by exact_mod_cast this
    omega
  have hd'_le_2d : d' ≤ 2 * d := by
    have : (d' : ℝ) ≤ 2 * (d : ℝ) := by nlinarith [show (0 : ℝ) < d by exact_mod_cast hd0]
    exact_mod_cast this
  have hu_le_2d : u ≤ 2 * d := by
    have : u ≤ t := by rw [ht_eq]; exact 𝓢                      u (𝓘           ha0 hb0)
    omega
  have homega : omegaTrunc k d + cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y ≤
      omegaTrunc n d + 2 := by
    have hn_eq : n = k * (d * d' * u) := by rw [← hk_eq, hd_eq, hd'_eq]; ring
    have hmul1 : omegaTrunc n d = omegaTrunc k d + omegaTrunc d d + omegaTrunc d' d + omegaTrunc u d := by
      rw [hn_eq, omegaTrunc_mul hk0.ne' (by positivity), omegaTrunc_mul (by positivity) hu0.ne',
        omegaTrunc_mul hd0.ne' hd'0.ne']; ring
    have hdd : omegaTrunc d d = cardFactors a + cardFactors x := by
      rw [omegaTrunc_eq_cardFactors_of_le hd0.ne' le_rfl, hd_eq, cardFactors_mul ha0.ne' hx0.ne']
    have hd'_bd : cardFactors b + cardFactors y ≤ omegaTrunc d' d + 1 := by
      rw [← cardFactors_mul hb0.ne' hy0.ne', ← hd'_eq]
      exact cardFactors_le_omegaTrunc_add_one hd'0 hd_ge2 hd'_le_2d
    have hu_bd : cardFactors u ≤ omegaTrunc u d + 1 :=
      cardFactors_le_omegaTrunc_add_one hu0 hd_ge2 hu_le_2d
    omega
  exact ⟨ha0, hb0, hu0, hx0, hy0, hk0, hd_eq, hd'_eq, ht_eq, hk_eq,
    hlo_x, hlt1, by exact_mod_cast hlt2, hhi_y, homega⟩

/-! ### Part 5: Four-Case Weighted Sum Bound, Markov & Main Theorem -/

/-- Helper: sum of `3^(-Ω(m))` over integers `m ∈ (L, R]` when `B = ⌊R⌋₊ ≥ K` and `R - L ≥ √R + 2`. -/
private lemma short_real_interval_third_pow_le (η : ℝ) (hη : 0 < η) (hη2 : η < 2 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N K : ℕ) (L R : ℝ),
      1 ≤ K → (K : ℝ) ≤ R → 0 ≤ L → R ≤ (N : ℝ) →
      R ^ (1 / 2 : ℝ) + 2 ≤ R - L →
      ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => L < (m : ℝ) ∧ (m : ℝ) ≤ R), (1 / 3 : ℝ) ^ cardFactors m ≤
        C * (R - L + 1) * (𝒜        (3 * (K : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
  obtain ⟨C₁, hC₁, hshort⟩ := short_interval_third_pow_omegaTrunc_bound η hη
  refine ⟨C₁, hC₁, fun N K L R hK hKR hL0 hRN hgap => ?_⟩
  set A := ⌊L⌋₊
  set B := ⌊R⌋₊
  have hB_le_R : (B : ℝ) ≤ R := 𝓖            (by linarith [show (0 : ℝ) < K by exact_mod_cast hK])
  have hR_lt_B1 : R < (B : ℝ) + 1 := 𝓊                    R
  have hA_le_L : (A : ℝ) ≤ L := 𝓖            hL0
  have hL_lt_A1 : L < (A : ℝ) + 1 := 𝓊                    L
  have hB_ge_K : K ≤ B := 𝓽            hKR
  have hAB : A < B := by
    have hR0 : 0 ≤ R ^ (1 / 2 : ℝ) := 𝒹                (by linarith [show (0 : ℝ) < K by exact_mod_cast hK]) _
    have : (A : ℝ) < (B : ℝ) := by linarith
    exact_mod_cast this
  have hBA_ge : (B : ℝ) ^ (1 / 2 : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
    rw [𝓧            hAB.le]
    have h1 : (B : ℝ) ^ (1 / 2 : ℝ) ≤ R ^ (1 / 2 : ℝ) := 𝒶                 (𝒳               B) hB_le_R (by norm_num)
    linarith
  have hBA_le : ((B - A : ℕ) : ℝ) ≤ R - L + 1 := by
    rw [𝓧            hAB.le]; linarith
  have hsub : (Icc 1 N).filter (fun m : ℕ => L < (m : ℝ) ∧ (m : ℝ) ≤ R) ⊆ Ioc A B := by
    intro m hm
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hm
    exact mem_Ioc.mpr ⟨by exact_mod_cast lt_of_le_of_lt hA_le_L hlo, 𝓽            hhi⟩
  have hsh := hshort A B B hAB (by omega) hBA_ge
  rw [min_self] at hsh
  have heq : ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ cardFactors m =
      ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m B := by
    refine 𝒥                rfl fun m hm => ?_
    rw [omegaTrunc_eq_cardFactors_of_le (by have := (mem_Ioc.mp hm).1; omega) (mem_Ioc.mp hm).2]
  have hlogK_pos : 0 < 𝒜        (3 * (K : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * K by omega))
  have hrpow_le : (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (𝒜        (3 * (K : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
    𝒰                           hlogK_pos
      (𝒬               (by positivity) (by exact_mod_cast 𝓀                   3 hB_ge_K)) (by linarith)
  calc _ ≤ ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ cardFactors m :=
        𝒩                                     hsub (fun _ _ _ => by positivity)
    _ ≤ C₁ * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by rw [heq]; exact hsh
    _ ≤ C₁ * (R - L + 1) * (𝒜        (3 * (K : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBA_le hC₁.le) hrpow_le
          (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * B by omega))) _)
          (mul_nonneg hC₁.le (by linarith))

/-- Elementary `(x + y + z)^p ≤ 3 * (x^p + y^p + z^p)` for `x, y, z ≥ 0` and `0 ≤ p ≤ 1`. -/
private lemma add_three_rpow_le {x y z p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (x + y + z) ^ p ≤ 3 * (x ^ p + y ^ p + z ^ p) := by
  set M := max x (max y z)
  have hM0 : 0 ≤ M := le_trans hx (le_max_left _ _)
  have hle : x + y + z ≤ 3 * M := by
    have h1 : x ≤ M := le_max_left _ _
    have h2 : y ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : z ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have h3p : (3 : ℝ) ^ p ≤ 3 := by
    calc (3 : ℝ) ^ p ≤ (3 : ℝ) ^ (1 : ℝ) := 𝒱                                (by norm_num) hp1
      _ = 3 := 𝓨             3
  have hMp : M ^ p ≤ x ^ p + y ^ p + z ^ p := by
    dsimp only [M]
    rcases le_total x (max y z) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total y z with h2 | h2
      · rw [max_eq_right h2]; linarith [𝒹                hx p, 𝒹                hy p]
      · rw [max_eq_left h2]; linarith [𝒹                hx p, 𝒹                hz p]
    · rw [max_eq_left h1]; linarith [𝒹                hy p, 𝒹                hz p]
  calc (x + y + z) ^ p ≤ (3 * M) ^ p := 𝒶                 (by linarith) hle hp0
    _ = (3 : ℝ) ^ p * M ^ p := 𝓠             (by norm_num) hM0
    _ ≤ 3 * M ^ p := mul_le_mul_of_nonneg_right h3p (𝒹                hM0 p)
    _ ≤ 3 * (x ^ p + y ^ p + z ^ p) := by linarith

/-- The set `W^<(n, α)` of non-consecutive close coprime divisor pairs of `n`. -/
private noncomputable def WSet (n : ℕ) (α : ℝ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun p =>
    p.1 < p.2 ∧ 𝓳           p.1 p.2 ∧
      𝒜        ((p.2 : ℝ) / (p.1 : ℝ)) ≤ 𝒜        (n : ℝ) ^ (-α) ∧
      ∃ t ∈ n.divisors, p.1 < t ∧ t < p.2

set_option maxHeartbeats 1600000 in
/-- Case 1 bound (`k ≥ K₁`): weighted sum over `(a, b, u, x, y, k)` with `K₁ ≤ k`. -/
private lemma case1_weighted_bound (η : ℝ) (hη : 0 < η) (hη12 : η < 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Δ : ℝ),
      10000 ≤ N → 0 < Δ → Δ ≤ 1 / 4 →
      let K₁ := ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let S₁ := (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
        fun q =>
          let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
          K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
          𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
          ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
      ∑ q ∈ S₁,
        (1 / 3 : ℝ) ^ omegaTrunc q.2.2 (q.1.1.1 * q.1.2.2) *
        (1 / 3 : ℝ) ^ (cardFactors q.1.1.1 + cardFactors q.1.1.2 + cardFactors q.1.2.1 +
          cardFactors q.1.2.2 + cardFactors q.2.1) *
        (𝒜        (3 * ((q.1.1.1 * q.1.2.2 : ℕ) : ℝ))) ^ 𝒜        3 ≤
      C * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 *
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
  obtain ⟨C_sh, hCsh, hshort⟩ := short_interval_third_pow_omegaTrunc_bound η hη
  obtain ⟨C_lo, hClo, hlo⟩ := sum_short_lower_third_pow_div_le η hη (by linarith)
  obtain ⟨C_hi, hChi, hhi⟩ := sum_short_upper_third_pow_div_le η hη (by linarith)
  obtain ⟨C_ls, hCls, hls⟩ := sum_log_shift_le η hη hη12
  obtain ⟨C_pr, hCpr, hpr⟩ := sum_pair_log_shift_le η hη hη12
  have hlog3_gt : (1.09 : ℝ) < 𝒜        3 := by
    have h : (2 : ℝ) ^ 19 ≤ (3 : ℝ) ^ 12 := by norm_num
    have hl := 𝒬               (by positivity) h
    rw [𝓌           , 𝓌           ] at hl; push_cast at hl
    linarith [𝔷                 ]
  have hlog3_lt : 𝒜        3 < (1.11 : ℝ) := by
    have h : (3 : ℝ) ^ 17 ≤ (2 : ℝ) ^ 27 := by norm_num
    have hl := 𝒬               (by positivity) h
    rw [𝓌           , 𝓌           ] at hl; push_cast at hl
    linarith [𝔶                 ]
  set γ_u : ℝ := 𝒜        3 - 4 / 3 + 5 * η
  set γ_a : ℝ := 𝒜        3 - 4 / 3 + 2 * η
  obtain ⟨C_wu, hCwu, hwu⟩ := sum_weighted_rpow_le γ_u η (by dsimp [γ_u]; linarith) hη (by linarith)
  obtain ⟨C_wa, hCwa, hwa⟩ := sum_weighted_rpow_le γ_a η (by dsimp [γ_a]; linarith) hη (by linarith)
  set C_tot : ℝ := 48 * C_sh * C_lo * C_hi * (C_ls * C_ls * C_wu + 2 * C_wa * C_pr)
  refine ⟨C_tot, by positivity, fun N Δ hN hΔ0 hΔ1 => ?_⟩
  dsimp only
  set K₁ := ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊
  have hK₁_ge : (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (K₁ : ℝ) := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h28 : (2 : ℝ) ^ 8 ≤ (N : ℝ) := by exact_mod_cast (show 256 ≤ N by omega)
      calc (2 : ℝ) = ((2 : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by rw [← 𝒲                , ← 𝒸             (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) := 𝒶                 (by positivity) h28 (by norm_num)
    have hlt := 𝓊                    ((N : ℝ) ^ (1 / 8 : ℝ))
    linarith
  have hK₁_pos : 1 ≤ K₁ := by
    have : (1 : ℝ) ≤ (K₁ : ℝ) := by
      have h28 : (2 : ℝ) ^ 8 ≤ (N : ℝ) := by exact_mod_cast (show 256 ≤ N by omega)
      have : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by rw [← 𝒲                , ← 𝒸             (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) := 𝒶                 (by positivity) h28 (by norm_num)
      linarith
    exact_mod_cast this
  -- Group by (a, b, u, x, y) and sum k first
  let P5 := (Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N) ×ˢ Icc 1 N
  -- Actually keep the exact nested product structure ((a, b), (u, x), (y, k))
  let S₁ := (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
    fun q =>
      let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
      K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
      𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
      ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
  -- For fixed a, b, u, x, y with k in Ioc (N/(2P)) (N/P) and K₁ ≤ N/P:
  have hk_bound : ∀ a b u x y : ℕ, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → 1 ≤ u → u ≤ N →
      1 ≤ x → x ≤ N → 1 ≤ y → y ≤ N →
      ∑ k ∈ (Icc 1 N).filter (fun k : ℕ => K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N),
        (1 / 3 : ℝ) ^ omegaTrunc k (a * x) ≤
      16 * C_sh * ((N : ℝ) / ((a * b * u * x * y : ℕ) : ℝ)) *
        (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    intro a b u x y ha1 haN hb1 hbN hu1 huN hx1 hxN hy1 hyN
    set P := a * b * u * x * y
    have hP0 : 0 < P := by positivity
    set Sk := (Icc 1 N).filter (fun k : ℕ => K₁ ≤ k ∧ N / 2 < k * P ∧ k * P ≤ N)
    by_cases hSk : Sk = ∅
    · rw [hSk, 𝓒               ]
      have : 0 < 𝒜        (3 * ((a * x : ℕ) : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * (a * x) by nlinarith))
      positivity
    obtain ⟨k₀, hk₀⟩ := 𝓍.mpr                            hSk
    obtain ⟨_, hk₀_K, hk₀_lo, hk₀_hi⟩ := mem_filter.mp hk₀
    set B := N / P
    set A := N / (2 * P)
    have hK₁_le_B : K₁ ≤ B := hk₀_K.trans ((𝓷                     hP0).mpr hk₀_hi)
    have hSk_sub : Sk ⊆ Ioc A B := by
      intro k hk
      obtain ⟨_, _, hlo, hhi⟩ := mem_filter.mp hk
      refine mem_Ioc.mpr ⟨?_, (𝓷                     hP0).mpr hhi⟩
      by_contra hle; push Not at hle
      have h1 : k * (2 * P) ≤ N := (𝓷                     (by positivity)).mp hle
      have h2 : 2 * (k * P) ≤ N := by linarith
      omega
    have hB_ge3 : 3 ≤ B := by
      have h3 : (3 : ℝ) ≤ (K₁ : ℝ) := by
        have h1 : (3.1 : ℝ) ^ 8 ≤ (10000 : ℝ) := by norm_num
        have hN10 : (10000 : ℝ) ≤ N := by exact_mod_cast hN
        have h31 : (3.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
          calc (3.1 : ℝ) = ((3.1 : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by
                rw [← 𝒲                , ← 𝒸             (by norm_num)]; norm_num
            _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) := 𝒶                 (by positivity) (by linarith) (by norm_num)
        have hlt := 𝓊                    ((N : ℝ) ^ (1 / 8 : ℝ))
        have : (2.1 : ℝ) < (K₁ : ℝ) := by linarith
        have : 3 ≤ K₁ := by
          by_contra h; push Not at h
          have : (K₁ : ℝ) ≤ 2 := by exact_mod_cast (show K₁ ≤ 2 by omega)
          linarith
        exact_mod_cast this
      have : 3 ≤ K₁ := by exact_mod_cast h3
      omega
    have hA_le_B2 : A ≤ B / 2 := by
      rw [𝔰                     , mul_comm]
    have hAB : A < B := by omega
    have hBA_ge : (B : ℝ) ^ (1 / 2 : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
      have hB_ge_sub : (B + 1) / 2 ≤ B - A := by omega
      have hsq : B ≤ ((B + 1) / 2) ^ 2 := by
        have : 3 ≤ B := hB_ge3
        have h2 : 2 * ((B + 1) / 2) ≥ B := by omega
        nlinarith
      calc (B : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((((B + 1) / 2 : ℕ) : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
            𝒶                 (𝒳               B) (by exact_mod_cast hsq) (by norm_num)
        _ = (((B + 1) / 2 : ℕ) : ℝ) := by
            rw [← 𝒲                , ← 𝒸             (𝒳               _)]; norm_num
        _ ≤ ((B - A : ℕ) : ℝ) := by exact_mod_cast hB_ge_sub
    have hsh := hshort A B (a * x) hAB (𝓘           ha1 hx1) hBA_ge
    have hBA_le_NP : ((B - A : ℕ) : ℝ) ≤ (N : ℝ) / (P : ℝ) :=
      (by exact_mod_cast Nat.sub_le B A : ((B - A : ℕ) : ℝ) ≤ (B : ℝ)).trans 𝓑              
    -- Compare log(3 * min (a*x) B) with (1/16) * log(3 * (a*x))
    have hlog_cmp : (𝒜        (3 * ((a * x : ℕ) : ℝ))) / 16 ≤ 𝒜        (3 * (min (a * x) B : ℕ)) := by
      rcases le_total (a * x) B with hle | hge
      · rw [min_eq_left hle]
        have : 0 ≤ 𝒜        (3 * ((a * x : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (a * x) by nlinarith))
        linarith
      · rw [min_eq_right hge]
        have hax_le_N : a * x ≤ N := by
          have : a * x ≤ P := by
            have : 1 ≤ b * u * y := 𝓘           (𝓘           hb1 hu1) hy1
            calc a * x = a * x * 1 := by ring
              _ ≤ a * x * (b * u * y) := 𝓀                   _ this
              _ = P := by dsimp [P]; ring
          exact this.trans (by
            have : P ≤ k₀ * P := 𝓢                      P (by omega)
            omega)
        have hlog_ax : 𝒜        (3 * ((a * x : ℕ) : ℝ)) ≤ 𝒜        (3 * (N : ℝ)) :=
          𝒬               (by positivity) (by exact_mod_cast 𝓀                   3 hax_le_N)
        have h3B_ge : (3 * (N : ℝ)) ^ (1 / 16 : ℝ) ≤ 3 * (B : ℝ) := by
          have hB_ge : (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (B : ℝ) := hK₁_ge.trans (by exact_mod_cast hK₁_le_B)
          have h3_16 : (3 : ℝ) ^ (1 / 16 : ℝ) ≤ 3 / 2 := by
            have h1 : (3 : ℝ) ≤ (3 / 2 : ℝ) ^ (16 : ℕ) := by norm_num
            calc (3 : ℝ) ^ (1 / 16 : ℝ)
                ≤ ((3 / 2 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := 𝒶                 (by norm_num) h1 (by norm_num)
              _ = 3 / 2 := by rw [← 𝒲                , ← 𝒸             (by norm_num)]; norm_num
          have hN_16 : (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
            𝒱                                (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
          calc (3 * (N : ℝ)) ^ (1 / 16 : ℝ)
              = (3 : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) := 𝓠             (by norm_num) (𝒳               N)
            _ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul h3_16 hN_16 (by positivity) (by norm_num)
            _ = 3 * ((N : ℝ) ^ (1 / 8 : ℝ) / 2) := by ring
            _ ≤ 3 * (B : ℝ) := by linarith
        have hlog3B : 𝒜        (3 * (N : ℝ)) / 16 ≤ 𝒜        (3 * (B : ℝ)) := by
          have h1 := 𝒬               (by positivity) h3B_ge
          rw [𝔑             (by positivity), one_div_mul_eq_div] at h1
          exact h1
        linarith
    have hlogax_pos : 0 < 𝒜        (3 * ((a * x : ℕ) : ℝ)) :=
      𝒴            (by exact_mod_cast (show 1 < 3 * (a * x) by nlinarith))
    have hrpow_cmp : (𝒜        (3 * (min (a * x) B : ℕ))) ^ (-(2 / 3 : ℝ) + η) ≤
        16 * (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      have h16 : (16 : ℝ) ^ (2 / 3 - η) ≤ 16 := by
        calc (16 : ℝ) ^ (2 / 3 - η) ≤ (16 : ℝ) ^ (1 : ℝ) :=
              𝒱                                (by norm_num) (by linarith)
          _ = 16 := 𝓨             16
      have hrev : (𝒜        (3 * (min (a * x) B : ℕ))) ^ (-(2 / 3 : ℝ) + η) ≤
          (𝒜        (3 * ((a * x : ℕ) : ℝ)) / 16) ^ (-(2 / 3 : ℝ) + η) :=
        𝒰                           (div_pos hlogax_pos (by norm_num)) hlog_cmp (by linarith)
      have heq : (𝒜        (3 * ((a * x : ℕ) : ℝ)) / 16) ^ (-(2 / 3 : ℝ) + η) =
          (16 : ℝ) ^ (2 / 3 - η) * (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
        rw [𝓡             hlogax_pos.le (by norm_num),
          show -(2 / 3 : ℝ) + η = -(2 / 3 - η) by ring,
          show (16 : ℝ) ^ (-(2 / 3 - η)) = ((16 : ℝ) ^ (2 / 3 - η))⁻¹ from 𝓰             (by norm_num) _,
          div_inv_eq_mul, mul_comm]
      calc _ ≤ (16 : ℝ) ^ (2 / 3 - η) * (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := hrev.trans_eq heq
        _ ≤ 16 * (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
            mul_le_mul_of_nonneg_right h16 (by positivity)
    calc ∑ k ∈ Sk, (1 / 3 : ℝ) ^ omegaTrunc k (a * x)
        ≤ ∑ k ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc k (a * x) :=
          𝒩                                     hSk_sub (fun _ _ _ => by positivity)
      _ ≤ C_sh * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min (a * x) B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := hsh
      _ ≤ C_sh * ((N : ℝ) / (P : ℝ)) * (16 * (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBA_le_NP hCsh.le) hrpow_cmp
            (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * min (a * x) B by have := 𝓘           ha1 hx1; omega))) _)
            (by positivity)
      _ = 16 * C_sh * ((N : ℝ) / (P : ℝ)) * (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  -- Now sum over (a, b, u, x, y, k) by expanding the product finset
  have hlog_split : ∀ a b u x : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ u → 1 ≤ x → x < b * u →
      (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (𝒜        3 - 2 / 3 + η) ≤
        3 * ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
          (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
          (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) := by
    intro a b u x ha1 hb1 hu1 hx1 hxbu
    have hax_le : 3 * ((a * x : ℕ) : ℝ) ≤ (3 * (a : ℝ)) * (3 * (b : ℝ)) * (3 * (u : ℝ)) := by
      have : a * x ≤ a * (b * u) := 𝓀                   a hxbu.le
      have hcast : ((a * x : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) * (u : ℝ) := by
        have : a * x ≤ a * b * u := by linarith
        exact_mod_cast this
      nlinarith [show (0 : ℝ) < (a : ℝ) * (b : ℝ) * (u : ℝ) by positivity]
    have hlog_le : 𝒜        (3 * ((a * x : ℕ) : ℝ)) ≤
        𝒜        (3 * (a : ℝ)) + 𝒜        (3 * (b : ℝ)) + 𝒜        (3 * (u : ℝ)) := by
      have h1 := 𝒬               (by positivity) hax_le
      conv_rhs at h1 => rw [𝓴            (by positivity) (by positivity), 𝓴            (by positivity) (by positivity)]
      exact h1
    have hp0 : 0 ≤ 𝒜        3 - 2 / 3 + η := by linarith
    have hp1 : 𝒜        3 - 2 / 3 + η ≤ 1 := by linarith
    calc (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (𝒜        3 - 2 / 3 + η)
        ≤ (𝒜        (3 * (a : ℝ)) + 𝒜        (3 * (b : ℝ)) + 𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) :=
          𝒶                 (𝒦               (by exact_mod_cast (show 1 ≤ 3 * (a * x) by nlinarith))) hlog_le hp0
      _ ≤ _ := add_three_rpow_le
          (𝒦               (by exact_mod_cast (show 1 ≤ 3 * a by omega)))
          (𝒦               (by exact_mod_cast (show 1 ≤ 3 * b by omega)))
          (𝒦               (by exact_mod_cast (show 1 ≤ 3 * u by omega))) hp0 hp1
  -- Expand S₁ into nested sums over a, b, u, x, y, k
  have hexpand : ∑ q ∈ S₁,
        (1 / 3 : ℝ) ^ omegaTrunc q.2.2 (q.1.1.1 * q.1.2.2) *
        (1 / 3 : ℝ) ^ (cardFactors q.1.1.1 + cardFactors q.1.1.2 + cardFactors q.1.2.1 +
          cardFactors q.1.2.2 + cardFactors q.2.1) *
        (𝒜        (3 * ((q.1.1.1 * q.1.2.2 : ℕ) : ℝ))) ^ 𝒜        3 ≤
      48 * C_sh * (N : ℝ) *
        ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
           (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
           (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
          (∑ x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u),
            (1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
          (∑ y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)),
            (1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)) := by
    rw [𝒽                ]
    simp_rw [𝓼                 ]
    rw [𝒯             ]; refine 𝒢                 fun a ha => ?_
    rw [𝒯             ]; refine 𝒢                 fun b hb => ?_
    rw [𝒯             ]; refine 𝒢                 fun u hu => ?_
    obtain ⟨ha1, haN⟩ := mem_Icc.mp ha
    obtain ⟨hb1, hbN⟩ := mem_Icc.mp hb
    obtain ⟨hu1, huN⟩ := mem_Icc.mp hu
    -- Swap x, y, k inside
    have hxyk : ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
          (if K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
              𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
              ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
           then (1 / 3 : ℝ) ^ omegaTrunc k (a * x) *
                (1 / 3 : ℝ) ^ (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y) *
                (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ 𝒜        3 else 0) ≤
        48 * C_sh * (N : ℝ) *
          (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
           (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
           (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
          (∑ x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u),
            (1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
          (∑ y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)),
            (1 / 3 : ℝ) ^ cardFactors y / (y : ℝ))) := by
      have hexp2 : 𝒞        Δ ≤ 2 := by
        have h1 := 𝒾                   (-Δ)
        rw [𝓔           ] at h1
        have h2 : 𝒞        Δ ≤ (1 - Δ)⁻¹ := (le_inv_comm₀ (by linarith) (𝒿            Δ)).mp (by linarith)
        have h3 : (1 - Δ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        linarith
      set Sx := (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
      set Sy := (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
      have hterm_xy : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N,
          ∑ k ∈ Icc 1 N,
            (if K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
                𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
                ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
             then (1 / 3 : ℝ) ^ omegaTrunc k (a * x) *
                  (1 / 3 : ℝ) ^ (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y) *
                  (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ 𝒜        3 else 0) ≤
          if x ∈ Sx ∧ y ∈ Sy then
            48 * C_sh * (N : ℝ) *
              (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
              ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
              ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
              ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
               (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
               (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
              ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
              ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)))
          else 0 := by
        intro x hx y hy
        obtain ⟨hx1, hxN⟩ := mem_Icc.mp hx
        obtain ⟨hy1, hyN⟩ := mem_Icc.mp hy
        by_cases hcond : 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
            ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
        · have hxSx : x ∈ Sx := mem_filter.mpr ⟨mem_Icc.mpr ⟨hx1, hcond.2.1.le⟩, hcond.1, hcond.2.1⟩
          have hySy : y ∈ Sy := mem_filter.mpr ⟨mem_Icc.mpr ⟨hy1, by
            have : (y : ℝ) ≤ 2 * ((a * u : ℕ) : ℝ) := by nlinarith [hcond.2.2.2, show (0 : ℝ) < (a * u : ℕ) by positivity]
            exact_mod_cast this⟩, hcond.2.2.1, hcond.2.2.2⟩
          rw [if_pos ⟨hxSx, hySy⟩]
          have hrew : ∑ k ∈ Icc 1 N,
              (if K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
                  𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
                  ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
               then (1 / 3 : ℝ) ^ omegaTrunc k (a * x) *
                    (1 / 3 : ℝ) ^ (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y) *
                    (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ 𝒜        3 else 0) =
              (∑ k ∈ (Icc 1 N).filter (fun k : ℕ => K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N),
                (1 / 3 : ℝ) ^ omegaTrunc k (a * x)) *
              ((1 / 3 : ℝ) ^ (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y) *
                (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ 𝒜        3) := by
            rw [𝓂             , 𝒽                ]
            refine 𝒥                rfl fun k _ => ?_
            by_cases hk : K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N
            · rw [if_pos ⟨hk.1, hk.2.1, hk.2.2, hcond⟩, if_pos hk]; ring
            · have hneg : ¬ (K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
                  𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
                  ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)) :=
                fun h => hk ⟨h.1, h.2.1, h.2.2.1⟩
              rw [if_neg hneg, if_neg hk]
          rw [hrew]
          have hkb := hk_bound a b u x y ha1 haN hb1 hbN hu1 huN hx1 hxN hy1 hyN
          have hlogax_pos : 0 < 𝒜        (3 * ((a * x : ℕ) : ℝ)) :=
            𝒴            (by exact_mod_cast (show 1 < 3 * (a * x) by nlinarith))
          have hrpow_comb : (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
              (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ 𝒜        3 =
              (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (𝒜        3 - 2 / 3 + η) := by
            rw [← 𝒷             hlogax_pos]; congr 1; ring
          have hsp := hlog_split a b u x ha1 hb1 hu1 hx1 hcond.2.1
          calc _ ≤ (16 * C_sh * ((N : ℝ) / ((a * b * u * x * y : ℕ) : ℝ)) *
                (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) *
                ((1 / 3 : ℝ) ^ (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y) *
                  (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ 𝒜        3) :=
                mul_le_mul_of_nonneg_right hkb (by positivity)
            _ = 16 * C_sh * (N : ℝ) *
                (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                 ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                 ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                 ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                 ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ))) *
                (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ (𝒜        3 - 2 / 3 + η) := by
                rw [← hrpow_comb, pow_add, pow_add, pow_add, pow_add]
                push_cast; field_simp
            _ ≤ 16 * C_sh * (N : ℝ) *
                (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                 ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                 ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                 ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                 ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ))) *
                (3 * ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                  (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                  (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η))) :=
                mul_le_mul_of_nonneg_left hsp (by positivity)
            _ = _ := by ring
        · have hzero : ∀ k ∈ Icc 1 N,
              (if K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
                  𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
                  ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
               then (1 / 3 : ℝ) ^ omegaTrunc k (a * x) *
                    (1 / 3 : ℝ) ^ (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y) *
                    (𝒜        (3 * ((a * x : ℕ) : ℝ))) ^ 𝒜        3 else 0) = 0 := fun k _ =>
            if_neg fun h => hcond ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
          rw [𝓆                  hzero]
          split_ifs
          · have : 0 ≤ 𝒜        (3 * (a : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * a by omega))
            have : 0 ≤ 𝒜        (3 * (b : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * b by omega))
            have : 0 ≤ 𝒜        (3 * (u : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * u by omega))
            positivity
          · exact le_rfl
      calc _ ≤ ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            if x ∈ Sx ∧ y ∈ Sy then
              48 * C_sh * (N : ℝ) *
                (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                 (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                 (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
                ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)))
            else 0 := 𝒢                 fun x hx => 𝒢                 fun y hy => hterm_xy x hx y hy
        _ ≤ ∑ x ∈ Sx, ∑ y ∈ Sy,
              48 * C_sh * (N : ℝ) *
                (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                 (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                 (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
                ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ))) := by
            have h1 : ∀ x ∈ Icc 1 N,
                (∑ y ∈ Icc 1 N, if x ∈ Sx ∧ y ∈ Sy then
                  48 * C_sh * (N : ℝ) *
                    (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                    ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                     (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                     (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
                    ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)))
                else 0) ≤
                if x ∈ Sx then ∑ y ∈ Sy,
                  48 * C_sh * (N : ℝ) *
                    (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                    ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                     (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                     (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
                    ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)))
                else 0 := by
              intro x _
              by_cases hxS : x ∈ Sx
              · rw [if_pos hxS]
                simp_rw [hxS, true_and, ← 𝒽                ]
                exact 𝒩                                     (fun y hy => (mem_filter.mp hy).2) (fun y _ _ => by
                  have : 0 ≤ 𝒜        (3 * (a : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * a by omega))
                  have : 0 ≤ 𝒜        (3 * (b : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * b by omega))
                  have : 0 ≤ 𝒜        (3 * (u : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * u by omega))
                  positivity)
              · rw [if_neg hxS]; simp [hxS]
            calc _ ≤ ∑ x ∈ Icc 1 N, if x ∈ Sx then ∑ y ∈ Sy,
                  48 * C_sh * (N : ℝ) *
                    (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                    ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                     (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
                     (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
                    ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ))) else 0 := 𝒢                 h1
              _ ≤ _ := by
                  rw [← 𝒽                ]
                  exact 𝒩                                     (fun x hx => (mem_filter.mp hx).2) (fun x _ _ =>
                    𝓁                 fun y _ => by
                      have : 0 ≤ 𝒜        (3 * (a : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * a by omega))
                      have : 0 ≤ 𝒜        (3 * (b : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * b by omega))
                      have : 0 ≤ 𝒜        (3 * (u : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * u by omega))
                      positivity)
        _ = _ := by
            simp_rw [← mul_assoc, ← 𝒯             , ← 𝓂             , ← 𝒯             ]; try ring
    exact hxyk
  -- Apply short-interval bounds on x and y
  have hlog12_le24 : 𝒜        (12 / Δ ^ 2) + 1 ≤ 𝒜        (24 / Δ ^ 2) + 1 := by
    gcongr; norm_num
  have hxy_bd : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
        ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
        ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
        ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
        ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
         (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
         (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
        (∑ x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u),
          (1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
        (∑ y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)),
          (1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)) ≤
      (C_lo * C_hi * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2) *
        ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
           (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
           (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    rw [𝒯             ]; refine 𝒢                 fun a ha => ?_
    rw [𝒯             ]; refine 𝒢                 fun b hb => ?_
    rw [𝒯             ]; refine 𝒢                 fun u hu => ?_
    have ha1 := (mem_Icc.mp ha).1; have hb1 := (mem_Icc.mp hb).1; have hu1 := (mem_Icc.mp hu).1
    have hx : ∑ x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u),
          (1 / 3 : ℝ) ^ cardFactors x / (x : ℝ) ≤
        C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
      (hlo Δ hΔ0 hΔ1 (b * u) (𝓘           hb1 hu1)).trans (by
        have h1 : 0 ≤ 𝒜        (3 * ((b * u : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (b * u) by nlinarith))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog12_le24 (by positivity)) (𝒹                h1 _))
    have hy := hhi Δ hΔ0 hΔ1 (a * u) (𝓘           ha1 hu1)
    have hnn_pre : 0 ≤ ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
        ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
        ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
         (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
         (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) := by
      have : 0 ≤ 𝒜        (3 * (a : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * a by omega))
      have : 0 ≤ 𝒜        (3 * (b : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * b by omega))
      have : 0 ≤ 𝒜        (3 * (u : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * u by omega))
      positivity
    have hprod := mul_le_mul hx hy (𝓁                 fun _ _ => by positivity) (by
      have h1 : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by rw [one_le_div (by positivity)]; nlinarith)
      have h2 : 0 ≤ 𝒜        (3 * ((b * u : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (b * u) by nlinarith))
      exact mul_nonneg (mul_nonneg (mul_nonneg hClo.le hΔ0.le) (by linarith)) (𝒹                h2 _))
    calc _ = (((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
              ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
              ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
               (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
               (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η))) *
              ((∑ x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u),
                (1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
              (∑ y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)),
                (1 / 3 : ℝ) ^ cardFactors y / (y : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hprod hnn_pre).trans_eq (by ring)
  -- Bound the 3 triple sums over a, b, u
  have hlog3N_pos : 0 < 𝒜        (3 * (N : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * N by omega))
  have hsum_u : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
        ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
        ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
        (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
        (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
        (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (C_ls * C_ls * C_wu) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
    have hreord : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) =
        ∑ u ∈ Icc 1 N, ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) * (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
          (∑ a ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) *
          (∑ b ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors b / (b : ℝ) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) := by
      rw [𝒵              ]
      trans ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)
      · exact 𝒥                rfl fun b _ => 𝒵              
      · rw [𝒵              ]
        refine 𝒥                rfl fun u _ => ?_
        simp_rw [𝒯             , 𝓂             ]
        rw [𝒵              ]
        refine 𝒥                rfl fun b _ => 𝒥                rfl fun a _ => by ring
    rw [hreord]
    calc _ ≤ ∑ u ∈ Icc 1 N, ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) * (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
            (C_ls * (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η)) *
            (C_ls * (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η)) := by
          refine 𝒢                 fun u hu => ?_
          have hu1 := (mem_Icc.mp hu).1
          have hlog3u : 0 ≤ 𝒜        (3 * (u : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * u by omega))
          have ha_bd := hls u N hu1 (by omega)
          have hb_bd := hls u N hu1 (by omega)
          have hprod := mul_le_mul ha_bd hb_bd
            (𝓁                 fun b hb => by
              have : 0 ≤ 𝒜        (3 * ((b * u : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (b * u) by have := (mem_Icc.mp hb).1; nlinarith))
              positivity)
            (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) * (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) by positivity)
          linarith [show ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) * (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
              (C_ls * (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) * (C_ls * (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η))) =
              ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) * (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
              (C_ls * (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η)) * (C_ls * (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η)) by ring,
            show ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) * (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
              ((∑ a ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) *
               (∑ b ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors b / (b : ℝ) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η))) =
              ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) * (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
              (∑ a ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) *
              (∑ b ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors b / (b : ℝ) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) by ring]
      _ = (C_ls * C_ls) * ∑ u ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * (𝒜        (3 * (u : ℝ))) ^ γ_u := by
          rw [𝒯             ]
          refine 𝒥                rfl fun u hu => ?_
          have hlog3u_pos : 0 < 𝒜        (3 * (u : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * u by have := (mem_Icc.mp hu).1; omega))
          have hrp : (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
              (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) *
              (𝒜        (3 * (u : ℝ))) ^ (-(1 / 3 : ℝ) + 2 * η) = (𝒜        (3 * (u : ℝ))) ^ γ_u := by
            rw [← 𝒷             hlog3u_pos, ← 𝒷             hlog3u_pos]; congr 1; dsimp [γ_u]; ring
          rw [← hrp]; ring
      _ ≤ (C_ls * C_ls) * (C_wu * (𝒜        (3 * (N : ℝ))) ^ (γ_u + 1 / 3 + η)) :=
          mul_le_mul_of_nonneg_left (hwu N (by omega)) (by positivity)
      _ = (C_ls * C_ls * C_wu) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
          rw [show γ_u + 1 / 3 + η = 𝒜        3 - 1 + 6 * η by dsimp [γ_u]; ring]; ring
  have hsum_a : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
        ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
        ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
        (𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
        (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
        (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (C_wa * C_pr) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
    have hstep1 : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ u ∈ Icc 1 N,
        (𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
        (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
        (𝒜        (3 * (a : ℝ))) ^ γ_a := by
      intro a ha _ _ u hu
      have ha1 := (mem_Icc.mp ha).1; have hu1 := (mem_Icc.mp hu).1
      have hlog3a_pos : 0 < 𝒜        (3 * (a : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * a by omega))
      have hle : (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
          (𝒜        (3 * (a : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
        𝒰                           hlog3a_pos
          (𝒬               (by positivity) (by exact_mod_cast (show 3 * a ≤ 3 * (a * u) by nlinarith))) (by linarith)
      calc _ ≤ (𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) * (𝒜        (3 * (a : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (𝒜        (3 * (a : ℝ))) ^ γ_a := by rw [← 𝒷             hlog3a_pos]; congr 1; dsimp [γ_a]; ring
    calc _ ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
            ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * (a : ℝ))) ^ γ_a) *
            ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
              (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) := by
          refine 𝒢                 fun a ha => 𝒢                 fun b hb => 𝒢                 fun u hu => ?_
          have h1 := hstep1 a ha b hb u hu
          have hnn : 0 ≤ ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
              ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
            have : 0 ≤ 𝒜        (3 * ((b * u : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (b * u) by have := (mem_Icc.mp hb).1; have := (mem_Icc.mp hu).1; nlinarith))
            positivity
          have hmul := mul_le_mul_of_nonneg_left h1 hnn
          linarith
      _ = (∑ a ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors a / (a : ℝ) * (𝒜        (3 * (a : ℝ))) ^ γ_a) *
          (∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
            (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
              (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) := by
          simp_rw [← 𝒯             , ← 𝓂             ]; congr 1; exact 𝒵              
      _ ≤ (C_wa * (𝒜        (3 * (N : ℝ))) ^ (γ_a + 1 / 3 + η)) * (C_pr * (𝒜        (3 * (N : ℝ))) ^ (3 * η)) :=
          mul_le_mul (hwa N (by omega)) (hpr N (by omega))
            (𝓁                 fun u hu => 𝓁                 fun b hb => by
              have : 0 ≤ 𝒜        (3 * ((b * u : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (b * u) by have := (mem_Icc.mp hb).1; have := (mem_Icc.mp hu).1; nlinarith))
              positivity)
            (by positivity)
      _ = (C_wa * C_pr) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
          rw [show (C_wa * (𝒜        (3 * (N : ℝ))) ^ (γ_a + 1 / 3 + η)) * (C_pr * (𝒜        (3 * (N : ℝ))) ^ (3 * η)) =
            (C_wa * C_pr) * ((𝒜        (3 * (N : ℝ))) ^ (γ_a + 1 / 3 + η) * (𝒜        (3 * (N : ℝ))) ^ (3 * η)) by ring,
            ← 𝒷             hlog3N_pos]
          congr 2; dsimp [γ_a]; ring
  have hsum_b : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
        ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
        ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
        (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
        (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
        (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (C_wa * C_pr) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
    rw [𝒵              ]
    have hrew : ∑ b ∈ Icc 1 N, ∑ a ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) =
        ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          (𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
      𝒥                rfl fun a _ => 𝒥                rfl fun b _ => 𝒥                rfl fun u _ => by ring
    rw [hrew]; exact hsum_a
  have hsum_tot : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
        ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
        ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
        ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
         (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
         (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
        (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
        (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (C_ls * C_ls * C_wu + 2 * C_wa * C_pr) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
    have hsplit : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          ((𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
           (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) +
           (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η)) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) =
        (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          (𝒜        (3 * (a : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) +
        (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          (𝒜        (3 * (b : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) +
        (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N,
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
          (𝒜        (3 * (u : ℝ))) ^ (𝒜        3 - 2 / 3 + η) *
          (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
          (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) := by
      simp_rw [← 𝓋                     ]
      exact 𝒥                rfl fun a _ => 𝒥                rfl fun b _ => 𝒥                rfl fun u _ => by ring
    rw [hsplit]; linarith
  calc _ ≤ 48 * C_sh * (N : ℝ) *
        (C_lo * C_hi * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 *
          ((C_ls * C_ls * C_wu + 2 * C_wa * C_pr) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η))) := by
        exact hexpand.trans (mul_le_mul_of_nonneg_left (hxy_bd.trans (mul_le_mul_of_nonneg_left hsum_tot (by positivity))) (by positivity))
    _ = C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 *
          (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by dsimp [C_tot]; ring

/-- Log comparison for `K₂ = ⌊N^(1/9)⌋₊`: `(log(3 K₂))^(-2/3 + η) ≤ 18 * (log(3 N))^(-2/3 + η)`. -/
private lemma rpow_log_K2_le {N : ℕ} {η : ℝ} (hN : 2 ^ 180 ≤ N) (hη : 0 < η) (hη12 : η < 1 / 12) :
    let K₂ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
    1 ≤ K₂ ∧ (N : ℝ) ^ (1 / 9 : ℝ) / 2 ≤ (K₂ : ℝ) ∧
    (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤ 18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
  intro K₂
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN9 : (2 : ℝ) ^ 20 ≤ (N : ℝ) ^ (1 / 9 : ℝ) := by
    calc (2 : ℝ) ^ 20 = ((2 : ℝ) ^ 180) ^ (1 / 9 : ℝ) := by
          rw [← 𝒲                 (2 : ℝ) 180, ← 𝒸             (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 9 : ℝ) := 𝒶                 (by positivity) hN1 (by norm_num)
  have hK₂_ge : (N : ℝ) ^ (1 / 9 : ℝ) / 2 ≤ (K₂ : ℝ) := by
    have hlt := 𝓊                    ((N : ℝ) ^ (1 / 9 : ℝ))
    have : (2 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    linarith
  have hK₂_pos : 1 ≤ K₂ := by
    have : (1 : ℝ) ≤ (K₂ : ℝ) := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
      linarith
    exact_mod_cast this
  have h3K_ge : (3 * (N : ℝ)) ^ (1 / 18 : ℝ) ≤ 3 * (K₂ : ℝ) := by
    have h3_18 : (3 : ℝ) ^ (1 / 18 : ℝ) ≤ 3 / 2 := by
      have h1 : (3 : ℝ) ≤ (3 / 2 : ℝ) ^ (18 : ℕ) := by norm_num
      calc (3 : ℝ) ^ (1 / 18 : ℝ)
          ≤ ((3 / 2 : ℝ) ^ (18 : ℕ)) ^ (1 / 18 : ℝ) := 𝒶                 (by norm_num) h1 (by norm_num)
        _ = 3 / 2 := by rw [← 𝒲                , ← 𝒸             (by norm_num)]; norm_num
    have hN_18 : (N : ℝ) ^ (1 / 18 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) :=
      𝒱                                (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num]) (by norm_num)
    calc (3 * (N : ℝ)) ^ (1 / 18 : ℝ)
        = (3 : ℝ) ^ (1 / 18 : ℝ) * (N : ℝ) ^ (1 / 18 : ℝ) := 𝓠             (by norm_num) (𝒳               N)
      _ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ) := mul_le_mul h3_18 hN_18 (by positivity) (by norm_num)
      _ = 3 * ((N : ℝ) ^ (1 / 9 : ℝ) / 2) := by ring
      _ ≤ 3 * (K₂ : ℝ) := by linarith
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog3N_pos : 0 < 𝒜        (3 * (N : ℝ)) := 𝒴            (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num])
  have hlog_cmp : 𝒜        (3 * (N : ℝ)) / 18 ≤ 𝒜        (3 * (K₂ : ℝ)) := by
    have h1 := 𝒬               (by positivity) h3K_ge
    rwa [𝔑             (by positivity), one_div_mul_eq_div] at h1
  have h18 : (18 : ℝ) ^ (2 / 3 - η) ≤ 18 := by
    calc (18 : ℝ) ^ (2 / 3 - η) ≤ (18 : ℝ) ^ (1 : ℝ) :=
          𝒱                                (by norm_num) (by linarith)
      _ = 18 := 𝓨             18
  have hrev : (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (𝒜        (3 * (N : ℝ)) / 18) ^ (-(2 / 3 : ℝ) + η) :=
    𝒰                           (div_pos hlog3N_pos (by norm_num)) hlog_cmp (by linarith)
  have heq : (𝒜        (3 * (N : ℝ)) / 18) ^ (-(2 / 3 : ℝ) + η) =
      (18 : ℝ) ^ (2 / 3 - η) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    rw [𝓡             hlog3N_pos.le (by norm_num),
      show -(2 / 3 : ℝ) + η = -(2 / 3 - η) by ring,
      show (18 : ℝ) ^ (-(2 / 3 - η)) = ((18 : ℝ) ^ (2 / 3 - η))⁻¹ from 𝓰             (by norm_num) _,
      div_inv_eq_mul, mul_comm]
  refine ⟨hK₂_pos, hK₂_ge, ?_⟩
  calc _ ≤ (18 : ℝ) ^ (2 / 3 - η) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := hrev.trans_eq heq
    _ ≤ 18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
        mul_le_mul_of_nonneg_right h18 (by positivity)

/-- Gap check for `R ≥ N^(1/9)/2` and `Δ ≥ N^(-1/36)` when `N ≥ 2^180`: `R^(1/2) + 2 ≤ Δ * R / 2`. -/
private lemma large_R_gap_le {N : ℕ} {Δ R : ℝ} (hN : 2 ^ 180 ≤ N)
    (hΔ_lo : (N : ℝ) ^ (-(1 / 36 : ℝ)) ≤ Δ) (hR : (N : ℝ) ^ (1 / 9 : ℝ) / 2 ≤ R) :
    R ^ (1 / 2 : ℝ) + 2 ≤ Δ * R / 2 := by
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 180 by positivity]
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hN36 : (32 : ℝ) ≤ (N : ℝ) ^ (1 / 36 : ℝ) := by
    calc (32 : ℝ) = ((2 : ℝ) ^ 180) ^ (1 / 36 : ℝ) := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← 𝒲                ,
            ← 𝒲                , ← 𝒸             (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 36 : ℝ) := 𝒶                 (by positivity) hN1 (by norm_num)
  have hR_half : (N : ℝ) ^ (1 / 18 : ℝ) / 2 ≤ R ^ (1 / 2 : ℝ) := by
    have h1 : ((N : ℝ) ^ (1 / 9 : ℝ) / 2) ^ (1 / 2 : ℝ) ≤ R ^ (1 / 2 : ℝ) :=
      𝒶                 (by positivity) hR (by norm_num)
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒱                                (by norm_num) (by norm_num)
        _ = 2 := 𝓨             2
    rw [𝓡             (by positivity) (by norm_num), ← 𝒸             hNp.le] at h1
    norm_num at h1
    have h3 : (N : ℝ) ^ (1 / 18 : ℝ) / 2 ≤ (N : ℝ) ^ (1 / 18 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    exact h3.trans h1
  have hR_ge4 : (2 : ℝ) ≤ R ^ (1 / 2 : ℝ) := by
    have hN18 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 18 : ℝ) := by
      calc (4 : ℝ) ≤ (32 : ℝ) := by norm_num
        _ ≤ (N : ℝ) ^ (1 / 36 : ℝ) := hN36
        _ ≤ (N : ℝ) ^ (1 / 18 : ℝ) := 𝒱                                (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num]) (by norm_num)
    linarith
  have hprod : 4 ≤ Δ * R ^ (1 / 2 : ℝ) := by
    have h1 : (N : ℝ) ^ (-(1 / 36 : ℝ)) * ((N : ℝ) ^ (1 / 18 : ℝ) / 2) ≤ Δ * R ^ (1 / 2 : ℝ) :=
      mul_le_mul hΔ_lo hR_half (by positivity) (by linarith [show (0 : ℝ) < (N : ℝ) ^ (-(1 / 36 : ℝ)) by positivity])
    have h2 : (N : ℝ) ^ (-(1 / 36 : ℝ)) * ((N : ℝ) ^ (1 / 18 : ℝ) / 2) = (N : ℝ) ^ (1 / 36 : ℝ) / 2 := by
      rw [mul_div_assoc', ← 𝒷             hNp]; norm_num
    linarith
  have hR_eq : R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
    rw [← 𝒷             hR_pos]; norm_num
  have h2 : 2 * R ^ (1 / 2 : ℝ) ≤ Δ * R / 2 := by
    have := mul_le_mul_of_nonneg_right hprod (show 0 ≤ R ^ (1 / 2 : ℝ) by positivity)
    rw [mul_assoc, hR_eq] at this
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- Case 2 bound (`k < K₁` and `K₂ ≤ a`): weighted sum over `(a, b, u, x, y, k)`. -/
private lemma case2_weighted_bound (η : ℝ) (hη : 0 < η) (hη12 : η < 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Δ : ℝ),
      2 ^ 180 ≤ N → (N : ℝ) ^ (-(1 / 36 : ℝ)) ≤ Δ → Δ ≤ 1 / 4 →
      let K₂ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
      let S₂ := (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
        fun q =>
          let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
          K₂ ≤ a ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
          𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
          ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
      ∑ q ∈ S₂,
        (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
          cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
        (𝒜        (3 * (N : ℝ))) ^ 𝒜        3 ≤
      C * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) *
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
  obtain ⟨C_r, hCr, hr⟩ := short_real_interval_third_pow_le η hη (by linarith)
  obtain ⟨C_lo, hClo, hlo⟩ := sum_short_lower_third_pow_div_le η hη (by linarith)
  obtain ⟨C_k, hCk, hk_sum⟩ := sum_weighted_rpow_le 0 η (by norm_num) hη (by linarith)
  obtain ⟨C_pr, hCpr, hpr⟩ := sum_pair_log_shift_le η hη hη12
  set C_tot : ℝ := (18 * C_r * 2) * (18 * C_r * 4) * C_lo * C_k * C_pr
  refine ⟨C_tot, by positivity, fun N Δ hN hΔ_lo hΔ1 => ?_⟩
  dsimp only
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_lo
  obtain ⟨hK₂_pos, hK₂_ge, hrpow_K₂⟩ := rpow_log_K2_le hN hη hη12
  set K₂ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
  have hexp_lo : 1 - Δ ≤ 𝒞        (-Δ) := by linarith [𝒾                   (-Δ)]
  have hexp_hi : 𝒞        (-Δ) ≤ 1 - Δ / 2 := by
    have h1 := 𝒾                   Δ
    rw [𝓔           , inv_le_comm₀ (𝒿            Δ) (by linarith)]
    have : (1 - Δ / 2)⁻¹ ≤ 1 + Δ := by rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  -- Step 1: Bound the a-sum for fixed (b, u, x, y, k)
  have ha_sum : ∀ y u : ℕ, 1 ≤ u → (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) → (y : ℝ) / (u : ℝ) ≤ (N : ℝ) →
      ∑ a ∈ (Icc 1 N).filter (fun a : ℕ => 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ)),
        (1 / 3 : ℝ) ^ cardFactors a ≤
      (18 * C_r * 2) * Δ * ((y : ℝ) / (u : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    intro y u hu1 hKR hRN
    set R := (y : ℝ) / (u : ℝ)
    set L := 𝒞        (-Δ) * R
    have hR_ge : (N : ℝ) ^ (1 / 9 : ℝ) / 2 ≤ R := hK₂_ge.trans hKR
    have hgap0 := large_R_gap_le hN hΔ_lo hR_ge
    have hRL_ge : Δ * R / 2 ≤ R - L := by dsimp [L]; nlinarith
    have hRL_le : R - L + 1 ≤ 2 * Δ * R := by
      have h1 : R - L ≤ Δ * R := by dsimp [L]; nlinarith
      have h2 : (1 : ℝ) ≤ Δ * R / 2 := by
        have : (0 : ℝ) ≤ R ^ (1 / 2 : ℝ) := by positivity
        linarith
      linarith
    have hsh := hr N K₂ L R hK₂_pos hKR (by positivity) hRN (hgap0.trans hRL_ge)
    calc _ ≤ C_r * (R - L + 1) * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) := hsh
      _ ≤ C_r * (2 * Δ * R) * (18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRL_le hCr.le) hrpow_K₂
            (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * K₂ by omega))) _)
            (by positivity)
      _ = (18 * C_r * 2) * Δ * R * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  -- Step 2: Bound the y-sum for fixed (k, b, x)
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog3N_pos : 0 < 𝒜        (3 * (N : ℝ)) := 𝒴            (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num])
  have hy_sum : ∀ k b x : ℕ, 1 ≤ k → 1 ≤ b → 1 ≤ x →
      ∑ y ∈ (Icc 1 N).filter (fun y : ℕ => K₂ ≤ y ∧
          (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
          (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ)),
        (y : ℝ) * (1 / 3 : ℝ) ^ cardFactors y ≤
      (18 * C_r * 4) * ((N : ℝ) / ((k * b * x : ℕ) : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    intro k b x hk1 hb1 hx1
    set D := (k * b * x : ℕ)
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by positivity)
    set Sy := (Icc 1 N).filter (fun y : ℕ => K₂ ≤ y ∧ (N : ℝ) / (2 * (D : ℝ)) < (y : ℝ) ^ 2 ∧ (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / (D : ℝ))
    by_cases hSy : Sy = ∅
    · rw [hSy, 𝓒               ]
      positivity
    obtain ⟨y₀, hy₀⟩ := 𝓍.mpr                            hSy
    obtain ⟨_, hy₀_K, hy₀_lo, hy₀_hi⟩ := mem_filter.mp hy₀
    set R := 𝓱         (2 * (N : ℝ) / (D : ℝ))
    set L := 𝓱         ((N : ℝ) / (2 * (D : ℝ)))
    have hR_sq : R ^ 2 = 2 * (N : ℝ) / (D : ℝ) := 𝕒            (by positivity)
    have hL_eq : L = R / 2 := by
      have h1 : (N : ℝ) / (2 * (D : ℝ)) = (2 * (N : ℝ) / (D : ℝ)) / 4 := by ring
      rw [show L = 𝓱         ((N : ℝ) / (2 * (D : ℝ))) from rfl, h1, 𝕏             (by positivity),
        show 𝓱         4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝔗            (by norm_num)]]
    have hKR : (K₂ : ℝ) ≤ R := by
      have h1 : (K₂ : ℝ) ^ 2 ≤ R ^ 2 := by
        rw [hR_sq]
        have : (K₂ : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy₀_K
        nlinarith
      exact le_of_sq_le_sq (by nlinarith) (𝓣                _)
    have hRN : R ≤ (N : ℝ) := by
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (𝓫.mpr                      (by positivity : D ≠ 0))
      have h1 : 2 * (N : ℝ) / (D : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num]
        rw [div_le_iff₀ hDpos]; nlinarith
      calc R ≤ 𝓱         ((N : ℝ) ^ 2) := 𝕀                 h1
        _ = (N : ℝ) := 𝔗            (𝒳               N)
    have hgap : R ^ (1 / 2 : ℝ) + 2 ≤ R - L := by
      have h1 := large_R_gap_le hN hΔ_lo (hK₂_ge.trans hKR)
      rw [hL_eq]; nlinarith [show (0 : ℝ) ≤ R by positivity]
    have hsub : Sy ⊆ (Icc 1 N).filter (fun y : ℕ => L < (y : ℝ) ∧ (y : ℝ) ≤ R) := by
      intro y hy
      obtain ⟨hyIcc, _, hlo, hhi⟩ := mem_filter.mp hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := 𝔘.mpr            (mem_Icc.mp hyIcc).1
      refine mem_filter.mpr ⟨hyIcc, ?_, ?_⟩
      · exact 𝕎             hy_pos |>.mpr (by linarith)
      · exact (𝔩            (𝒳               y) (by positivity)).mpr (by linarith)
    have hsh := hr N K₂ L R hK₂_pos hKR (𝓣                _) hRN hgap
    have hRL_le : R - L + 1 ≤ R := by
      have hR4 : (4 : ℝ) ≤ R := by
        have h1 : (2 : ℝ) ^ 20 ≤ (N : ℝ) ^ (1 / 9 : ℝ) := by
          calc (2 : ℝ) ^ 20 = ((2 : ℝ) ^ 180) ^ (1 / 9 : ℝ) := by
                rw [← 𝒲                 (2 : ℝ) 180, ← 𝒸             (by norm_num)]; norm_num
            _ ≤ (N : ℝ) ^ (1 / 9 : ℝ) := 𝒶                 (by positivity) hN1 (by norm_num)
        have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
        linarith [hK₂_ge.trans hKR]
      rw [hL_eq]; linarith
    calc ∑ y ∈ Sy, (y : ℝ) * (1 / 3 : ℝ) ^ cardFactors y
        ≤ ∑ y ∈ Sy, R * (1 / 3 : ℝ) ^ cardFactors y := by
          refine 𝒢                 fun y hy =>
            mul_le_mul_of_nonneg_right (mem_filter.mp (hsub hy)).2.2 (by positivity)
      _ = R * ∑ y ∈ Sy, (1 / 3 : ℝ) ^ cardFactors y := (𝒯              ..).symm
      _ ≤ R * ∑ y ∈ (Icc 1 N).filter (fun y : ℕ => L < (y : ℝ) ∧ (y : ℝ) ≤ R), (1 / 3 : ℝ) ^ cardFactors y :=
          mul_le_mul_of_nonneg_left (𝒩                                     hsub (fun _ _ _ => by positivity))
            (𝓣                _)
      _ ≤ R * (C_r * (R - L + 1) * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left hsh (𝓣                _)
      _ ≤ R * (C_r * R * (18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hRL_le hCr.le) hrpow_K₂
              (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * K₂ by omega))) _)
              (by positivity))
            (𝓣                _)
      _ = 18 * C_r * R ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
      _ = 18 * C_r * (2 * (N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by rw [hR_sq]
      _ ≤ (18 * C_r * 4) * ((N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
          have hrp : 0 ≤ (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := 𝒹                hlog3N_pos.le _
          have hND : 0 ≤ (N : ℝ) / (D : ℝ) := by positivity
          calc 18 * C_r * (2 * (N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)
              = (36 * C_r) * ((N : ℝ) / (D : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) := by ring
            _ ≤ (18 * C_r * 4) * ((N : ℝ) / (D : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hND hrp)
            _ = (18 * C_r * 4) * ((N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  -- Step 3: Put together the nested sum over k, b, u, x, y, a
  have hS2_eq : ∀ q ∈ (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)),
      let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
      (K₂ ≤ a ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
        𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
        ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)) →
      (𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
        (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
        K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
        (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧
        x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)) := by
    intro q hq; dsimp only; rintro ⟨haK, hnlo, hnhi, hxlo, hxhi, hylo, hyhi⟩
    set a := q.1.1.1; set b := q.1.1.2; set u := q.1.2.1; set x := q.1.2.2; set y := q.2.1; set k := q.2.2
    have hmem := mem_product.mp hq
    have h1 := mem_product.mp hmem.1
    have ha1 := (mem_Icc.mp (mem_product.mp h1.1).1).1
    have hb1 := (mem_Icc.mp (mem_product.mp h1.1).2).1
    have hu1 := (mem_Icc.mp (mem_product.mp h1.2).1).1
    have hx1 := (mem_Icc.mp (mem_product.mp h1.2).2).1
    have hy1 := (mem_Icc.mp (mem_product.mp hmem.2).1).1
    have hyN := (mem_Icc.mp (mem_product.mp hmem.2).1).2
    have hk1 := (mem_Icc.mp (mem_product.mp hmem.2).2).1
    have hup : (0 : ℝ) < u := by exact_mod_cast hu1
    have ha_lt_yu : (a : ℝ) < (y : ℝ) / (u : ℝ) := by
      rw [lt_div_iff₀ hup]; push_cast at hylo; linarith
    have ha_gt_yu : 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) := by
      have h1' : (y : ℝ) < 𝒞        Δ * ((a : ℝ) * (u : ℝ)) := by push_cast at hyhi; linarith
      have h2' : 𝒞        (-Δ) * (y : ℝ) < (𝒞        (-Δ) * 𝒞        Δ) * ((a : ℝ) * (u : ℝ)) := by
        have := mul_lt_mul_of_pos_left h1' (𝒿            (-Δ)); linarith
      rw [← 𝓮           , neg_add_cancel, 𝔣            , one_mul] at h2'
      rw [mul_div_assoc', div_lt_iff₀ hup]; linarith
    have hKR : (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) := le_trans (by exact_mod_cast haK) ha_lt_yu.le
    have hRN : (y : ℝ) / (u : ℝ) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hup]
      have : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hyN
      have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
      nlinarith
    have hyK : K₂ ≤ y := by
      have : (K₂ : ℝ) ≤ (y : ℝ) := by
        have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        nlinarith [le_div_iff₀ hup |>.mp hKR]
      exact_mod_cast this
    have hkbx_pos : (0 : ℝ) < (k * b * x : ℕ) := by exact_mod_cast (show 0 < k * b * x by positivity)
    have hylo2 : (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 := by
      have hnlo_r : (N : ℝ) / 2 < (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) := by
        have : N < 2 * (k * (a * b * u * x * y)) := by omega
        have hcast : (N : ℝ) < 2 * ((k * (a * b * u * x * y) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hau_lt_y : (a : ℝ) * (u : ℝ) < (y : ℝ) := by push_cast at hylo; linarith
      have h1' : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) < ((k * b * x : ℕ) : ℝ) * (y : ℝ) ^ 2 := by
        have : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) = ((k * b * x : ℕ) : ℝ) * ((a : ℝ) * (u : ℝ)) * (y : ℝ) := by push_cast; ring
        rw [this]
        have : 0 < ((k * b * x : ℕ) : ℝ) * (y : ℝ) := by positivity
        nlinarith
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hyhi2 : (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) := by
      have hnhi_r : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) ≤ (N : ℝ) := by
        have hcast : ((k * (a * b * u * x * y) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnhi
        push_cast at hcast; linarith
      have hau_gt : (y : ℝ) / 2 < (a : ℝ) * (u : ℝ) := by
        have h1' : (y : ℝ) / (2 * (u : ℝ)) < (a : ℝ) := by
          have : (1 / 2 : ℝ) * ((y : ℝ) / (u : ℝ)) ≤ 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) := by
            nlinarith [show (0 : ℝ) ≤ (y : ℝ) / (u : ℝ) by positivity]
          have : (y : ℝ) / (2 * (u : ℝ)) = (1 / 2 : ℝ) * ((y : ℝ) / (u : ℝ)) := by ring
          linarith
        have h2' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (u : ℝ))).mp h1'
        linarith
      have h1' : ((k * b * x : ℕ) : ℝ) * ((y : ℝ) ^ 2 / 2) ≤ (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) := by
        have : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) = ((k * b * x : ℕ) : ℝ) * ((a : ℝ) * (u : ℝ)) * (y : ℝ) := by push_cast; ring
        rw [this]; nlinarith [show (0 : ℝ) < ((k * b * x : ℕ) : ℝ) * (y : ℝ) by positivity]
      rw [le_div_iff₀ hkbx_pos]; linarith
    exact ⟨ha_gt_yu, ha_lt_yu.le, hKR, hRN, hyK, hylo2, hyhi2,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hx1, hxhi.le⟩, hxlo, hxhi⟩⟩
  -- Pull out (log(3N))^(log 3) and sum in order a -> y -> x -> (k, b, u)
  rw [← 𝓂             ]
  have hinner : ∑ q ∈ (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
        (fun q =>
          let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
          K₂ ≤ a ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
          𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
          ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)),
        (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
          cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) ≤
      C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) *
        (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
    rw [𝒽                ]
    have hle_ind : ∑ q ∈ ((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N),
          (if K₂ ≤ q.1.1.1 ∧ N / 2 < q.2.2 * (q.1.1.1 * q.1.1.2 * q.1.2.1 * q.1.2.2 * q.2.1) ∧
              q.2.2 * (q.1.1.1 * q.1.1.2 * q.1.2.1 * q.1.2.2 * q.2.1) ≤ N ∧
              𝒞        (-Δ) * ((q.1.1.2 * q.1.2.1 : ℕ) : ℝ) < (q.1.2.2 : ℝ) ∧ q.1.2.2 < q.1.1.2 * q.1.2.1 ∧
              ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ) < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < 𝒞        Δ * ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ)
           then (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
                cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) else 0) ≤
        ∑ q ∈ ((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N),
          (if 𝒞        (-Δ) * ((q.2.1 : ℝ) / (q.1.2.1 : ℝ)) < (q.1.1.1 : ℝ) ∧
              (q.1.1.1 : ℝ) ≤ (q.2.1 : ℝ) / (q.1.2.1 : ℝ) ∧
              (K₂ : ℝ) ≤ (q.2.1 : ℝ) / (q.1.2.1 : ℝ) ∧ (q.2.1 : ℝ) / (q.1.2.1 : ℝ) ≤ (N : ℝ) ∧
              K₂ ≤ q.2.1 ∧ (N : ℝ) / (2 * ((q.2.2 * q.1.1.2 * q.1.2.2 : ℕ) : ℝ)) < (q.2.1 : ℝ) ^ 2 ∧
              (q.2.1 : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((q.2.2 * q.1.1.2 * q.1.2.2 : ℕ) : ℝ) ∧
              q.1.2.2 ∈ (Icc 1 (q.1.1.2 * q.1.2.1)).filter (fun x : ℕ => 𝒞        (-Δ) * ((q.1.1.2 * q.1.2.1 : ℕ) : ℝ) < (x : ℝ) ∧ x < q.1.1.2 * q.1.2.1)
           then (1 / 3 : ℝ) ^ cardFactors q.2.2 * (1 / 3 : ℝ) ^ cardFactors q.1.1.2 *
                (1 / 3 : ℝ) ^ cardFactors q.1.2.1 * (1 / 3 : ℝ) ^ cardFactors q.1.2.2 *
                (1 / 3 : ℝ) ^ cardFactors q.2.1 * (1 / 3 : ℝ) ^ cardFactors q.1.1.1 else 0) := by
      refine 𝒢                 fun q hq => ?_
      split_ifs with h1 h2
      · rw [pow_add, pow_add, pow_add, pow_add, pow_add]; exact le_of_eq (by ring)
      · exact absurd (hS2_eq q hq h1) h2
      · positivity
      · exact le_rfl
    refine hle_ind.trans ?_
    simp_rw [𝓼                 ]
    -- Reorder to sum over b, u, x, k, y, a (push a to the innermost sum)
    -- Step A: move a inside b, u, x, y, k
    have hswap : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
          (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
              (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
              K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
              (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧
              x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0) =
        ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
          (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
              (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
              K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
              (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧
              x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0) := by
      -- Move a to innermost: a <-> b, a <-> u, a <-> x, a <-> y, a <-> k
      rw [𝒵              ]
      trans ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
          (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
              (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
              K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
              (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧
              x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0)
      · refine 𝒥                rfl fun b _ => ?_
        rw [𝒵              ]
        refine 𝒥                rfl fun u _ => ?_
        rw [𝒵              ]
        refine 𝒥                rfl fun x _ => ?_
        rw [𝒵              ]
        refine 𝒥                rfl fun y _ => 𝒵              
      · -- Move k to outermost, then swap b and u
        have h1 : ∀ b : ℕ, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
            (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
                (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
                K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧
                x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
             then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                  (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                  (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0) =
            ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
            (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
                (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
                K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧
                x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
             then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                  (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                  (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0) := fun b => by
          let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun u x y k => ∑ a ∈ Icc 1 N,
            (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
                (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
                K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧
                x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
             then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                  (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                  (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0)
          change ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g u x y k =
              ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, g u x y k
          calc ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g u x y k
              = ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ y ∈ Icc 1 N, g u x y k :=
                𝒥                rfl fun u _ => 𝒥                rfl fun x _ => 𝒵              
            _ = ∑ u ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, g u x y k :=
                𝒥                rfl fun u _ => 𝒵              
            _ = ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, g u x y k := 𝒵              
        simp_rw [h1]
        rw [𝒵              ]
        exact 𝒥                rfl fun k _ => 𝒵              
    rw [hswap]
    -- Apply ha_sum, hy_sum, hlo, hk_sum, hpr
    have hstep_y : ∀ k ∈ Icc 1 N, ∀ u ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ x ∈ Icc 1 N,
        ∑ y ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
          (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
              (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
              K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
              (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧
              x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0) ≤
        if x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u) then
          (18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) *
            ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
            ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
            ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
            ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
            (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η)
        else 0 := by
      intro k hk u hu b hb x hx
      have hk1 := (mem_Icc.mp hk).1; have hu1 := (mem_Icc.mp hu).1; have hb1 := (mem_Icc.mp hb).1; have hx1 := (mem_Icc.mp hx).1
      set Sx := (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
      by_cases hxS : x ∈ Sx
      · rw [if_pos hxS]
        have hy_term : ∀ y ∈ Icc 1 N,
            ∑ a ∈ Icc 1 N,
              (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
                  (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
                  K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                  (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧ x ∈ Sx
               then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                    (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                    (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0) ≤
            if K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) then
              ((18 * C_r * 2) * Δ / (u : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x) *
              ((y : ℝ) * (1 / 3 : ℝ) ^ cardFactors y)
            else 0 := by
          intro y _
          by_cases hcond : (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
              K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
              (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ)
          · rw [if_pos ⟨hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2⟩]
            have hrew : ∑ a ∈ Icc 1 N,
                (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
                    (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
                    K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                    (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧ x ∈ Sx
                 then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                      (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                      (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0) =
                ((1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                  (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                  (1 / 3 : ℝ) ^ cardFactors y) *
                ∑ a ∈ (Icc 1 N).filter (fun a : ℕ => 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ)),
                  (1 / 3 : ℝ) ^ cardFactors a := by
              rw [𝒯             , 𝒽                ]
              refine 𝒥                rfl fun a _ => ?_
              by_cases ha : 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ)
              · rw [if_pos ⟨ha.1, ha.2, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hxS⟩, if_pos ha]
              · have hneg : ¬ (𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
                    (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
                    K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                    (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧ x ∈ Sx) :=
                  fun h => ha ⟨h.1, h.2.1⟩
                rw [if_neg hneg, if_neg ha]
            rw [hrew]
            calc _ ≤ ((1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                    (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                    (1 / 3 : ℝ) ^ cardFactors y) *
                  ((18 * C_r * 2) * Δ * ((y : ℝ) / (u : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
                  mul_le_mul_of_nonneg_left (ha_sum y u hu1 hcond.1 hcond.2.1) (by positivity)
              _ = _ := by ring
          · have hzero : ∀ a ∈ Icc 1 N,
                (if 𝒞        (-Δ) * ((y : ℝ) / (u : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧
                    (K₂ : ℝ) ≤ (y : ℝ) / (u : ℝ) ∧ (y : ℝ) / (u : ℝ) ≤ (N : ℝ) ∧
                    K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                    (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) ∧ x ∈ Sx
                 then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                      (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x *
                      (1 / 3 : ℝ) ^ cardFactors y * (1 / 3 : ℝ) ^ cardFactors a else 0) = 0 := fun a _ =>
              if_neg fun h => hcond ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
            rw [𝓆                  hzero]; split_ifs <;> positivity
        calc _ ≤ ∑ y ∈ Icc 1 N,
              if K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                  (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ) then
                ((18 * C_r * 2) * Δ / (u : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                  (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                  (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x) *
                ((y : ℝ) * (1 / 3 : ℝ) ^ cardFactors y)
              else 0 := 𝒢                 hy_term
          _ = ((18 * C_r * 2) * Δ / (u : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x) *
              ∑ y ∈ (Icc 1 N).filter (fun y : ℕ => K₂ ≤ y ∧ (N : ℝ) / (2 * ((k * b * x : ℕ) : ℝ)) < (y : ℝ) ^ 2 ∧
                  (y : ℝ) ^ 2 ≤ 2 * (N : ℝ) / ((k * b * x : ℕ) : ℝ)),
                (y : ℝ) * (1 / 3 : ℝ) ^ cardFactors y := by
              rw [← 𝒽                , ← 𝒯             ]
          _ ≤ ((18 * C_r * 2) * Δ / (u : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors b *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors x) *
              ((18 * C_r * 4) * ((N : ℝ) / ((k * b * x : ℕ) : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
              mul_le_mul_of_nonneg_left (hy_sum k b x hk1 hb1 hx1) (by positivity)
          _ = _ := by
              have hrp : (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                  (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) =
                  (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) := by
                rw [← 𝒷             hlog3N_pos]; congr 1; ring
              push_cast; rw [← hrp]; ring
      · rw [if_neg hxS]
        refine le_of_eq (𝓆                  fun y _ => 𝓆                  fun a _ =>
          if_neg fun h => hxS h.2.2.2.2.2.2.2)
    have hlog12_le24 : 𝒜        (12 / Δ ^ 2) + 1 ≤ 𝒜        (24 / Δ ^ 2) + 1 := by gcongr; norm_num
    calc _ ≤ ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ x ∈ Icc 1 N,
            if x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u) then
              (18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) *
                ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η)
            else 0 := 𝒢                 fun k hk => 𝒢                 fun u hu =>
              𝒢                 fun b hb => 𝒢                 fun x hx => hstep_y k hk u hu b hb x hx
      _ ≤ (18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
          (∑ k ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
          (∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
            (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
            (C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η))) := by
          have h1 : ∀ k ∈ Icc 1 N, ∀ u ∈ Icc 1 N, ∀ b ∈ Icc 1 N,
              (∑ x ∈ Icc 1 N,
                if x ∈ (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u) then
                  (18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) *
                    ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                    (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η)
                else 0) ≤
              (18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
                ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                (C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η))) := by
            intro k _ u hu b hb
            set Sx := (Icc 1 (b * u)).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u)
            rw [← 𝒽                ]
            have hx_bd : ∑ x ∈ Sx, (1 / 3 : ℝ) ^ cardFactors x / (x : ℝ) ≤
                C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
              (hlo Δ hΔ0 hΔ1 (b * u) (𝓘           (mem_Icc.mp hb).1 (mem_Icc.mp hu).1)).trans (by
                have h1 : 0 ≤ 𝒜        (3 * ((b * u : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (b * u) by have := (mem_Icc.mp hb).1; have := (mem_Icc.mp hu).1; nlinarith))
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog12_le24 (by positivity)) (𝒹                h1 _))
            calc _ ≤ ∑ x ∈ Sx, (18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) *
                    ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors x / (x : ℝ)) *
                    (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) :=
                  𝒩                                     (fun x hx => (mem_filter.mp hx).2) (fun _ _ _ => by positivity)
              _ = ((18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
                    ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)))) *
                  ∑ x ∈ Sx, (1 / 3 : ℝ) ^ cardFactors x / (x : ℝ) := by
                  rw [𝒯             ]; exact 𝒥                rfl fun x _ => by ring
              _ ≤ _ := (mul_le_mul_of_nonneg_left hx_bd (by positivity)).trans_eq (by ring)
          calc _ ≤ ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
                  (18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
                    ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                    (C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η))) :=
                𝒢                 fun k hk => 𝒢                 fun u hu => 𝒢                 fun b hb => h1 k hk u hu b hb
            _ = _ := by
                simp_rw [← 𝒯             , ← 𝓂             , ← 𝒯             ]; try ring
      _ ≤ (18 * C_r * 2) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
          (C_k * (𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η)) *
          (C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (C_pr * (𝒜        (3 * (N : ℝ))) ^ (3 * η))) := by
          have hk_bd : ∑ k ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors k / (k : ℝ) ≤
              C_k * (𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η) := by
            have := hk_sum N (by omega)
            simpa [𝔏             ] using this
          have hbu_bd : ∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
                (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                (C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) ≤
              C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (C_pr * (𝒜        (3 * (N : ℝ))) ^ (3 * η)) := by
            have hrew : ∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
                  (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                  (C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) =
                (C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1)) * ∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
                  (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
                  (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
              simp_rw [𝒯             ]; exact 𝒥                rfl fun u _ => 𝒥                rfl fun b _ => by ring
            rw [hrew]
            have : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by rw [one_le_div (by positivity)]; nlinarith)
            exact mul_le_mul_of_nonneg_left (hpr N (by omega)) (by positivity)
          have hnn1 : 0 ≤ ∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
              (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
              (C_lo * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((b * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
            𝓁                 fun u hu => 𝓁                 fun b hb => by
              have : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by rw [one_le_div (by positivity)]; nlinarith)
              have : 0 ≤ 𝒜        (3 * ((b * u : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (b * u) by have := (mem_Icc.mp hb).1; have := (mem_Icc.mp hu).1; nlinarith))
              positivity
          have : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by rw [one_le_div (by positivity)]; nlinarith)
          gcongr
      _ = C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
          have hrp : (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
              (𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η) *
              (𝒜        (3 * (N : ℝ))) ^ (3 * η) =
              (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
            rw [← 𝒷             hlog3N_pos, ← 𝒷             hlog3N_pos]; congr 1; ring
          dsimp [C_tot]; rw [← hrp]; ring
  calc _ ≤ (C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) *
          (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η)) * (𝒜        (3 * (N : ℝ))) ^ 𝒜        3 :=
        mul_le_mul_of_nonneg_right hinner (by positivity)
    _ = C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) *
          (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
        rw [mul_assoc, ← 𝒷             hlog3N_pos]; congr 2; ring

set_option maxHeartbeats 1600000 in
/-- Case 3 bound (`k < K₁` and `K₂ ≤ b`): symmetric to Case 2. -/
private lemma case3_weighted_bound (η : ℝ) (hη : 0 < η) (hη12 : η < 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Δ : ℝ),
      2 ^ 180 ≤ N → (N : ℝ) ^ (-(1 / 36 : ℝ)) ≤ Δ → Δ ≤ 1 / 4 →
      let K₂ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
      let S₃ := (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
        fun q =>
          let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
          K₂ ≤ b ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
          𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
          ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
      ∑ q ∈ S₃,
        (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
          cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
        (𝒜        (3 * (N : ℝ))) ^ 𝒜        3 ≤
      C * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) *
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
  obtain ⟨C_r, hCr, hr⟩ := short_real_interval_third_pow_le η hη (by linarith)
  obtain ⟨C_hi, hChi, hhi⟩ := sum_short_upper_third_pow_div_le η hη (by linarith)
  obtain ⟨C_k, hCk, hk_sum⟩ := sum_weighted_rpow_le 0 η (by norm_num) hη (by linarith)
  obtain ⟨C_pr, hCpr, hpr⟩ := sum_pair_log_shift_le η hη hη12
  set C_tot : ℝ := (18 * C_r * 3) * (18 * C_r * 4) * C_hi * C_k * C_pr
  refine ⟨C_tot, by positivity, fun N Δ hN hΔ_lo hΔ1 => ?_⟩
  dsimp only
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_lo
  obtain ⟨hK₂_pos, hK₂_ge, hrpow_K₂⟩ := rpow_log_K2_le hN hη hη12
  set K₂ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
  have hexp_lo : 1 + Δ ≤ 𝒞        Δ := by linarith [𝒾                   Δ]
  have hexp_hi : 𝒞        Δ ≤ 1 + 2 * Δ := by
    have h1 := 𝒾                   (-Δ)
    rw [𝓔           ] at h1
    have h2 : 𝒞        Δ ≤ (1 - Δ)⁻¹ := (le_inv_comm₀ (by linarith) (𝒿            Δ)).mp (by linarith)
    have h3 : (1 - Δ)⁻¹ ≤ 1 + 2 * Δ := by
      rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog3N_pos : 0 < 𝒜        (3 * (N : ℝ)) := 𝒴            (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num])
  have hx_sum : ∀ k a y : ℕ, 1 ≤ k → 1 ≤ a → 1 ≤ y →
      ∑ x ∈ (Icc 1 N).filter (fun x : ℕ => K₂ / 2 ≤ x ∧
          (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
          (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ)),
        (x : ℝ) * (1 / 3 : ℝ) ^ cardFactors x ≤
      (18 * C_r * 4) * ((N : ℝ) / ((k * a * y : ℕ) : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    intro k a y hk1 ha1 hy1
    set D := (k * a * y : ℕ)
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by positivity)
    set Sx := (Icc 1 N).filter (fun x : ℕ => K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * (D : ℝ)) < (x : ℝ) ^ 2 ∧ (x : ℝ) ^ 2 ≤ (N : ℝ) / (D : ℝ))
    by_cases hSx : Sx = ∅
    · rw [hSx, 𝓒               ]; positivity
    obtain ⟨x₀, hx₀⟩ := 𝓍.mpr                            hSx
    obtain ⟨_, hx₀_K, _, hx₀_hi⟩ := mem_filter.mp hx₀
    set R := 𝓱         ((N : ℝ) / (D : ℝ))
    set L := 𝓱         ((N : ℝ) / (4 * (D : ℝ)))
    have hR_sq : R ^ 2 = (N : ℝ) / (D : ℝ) := 𝕒            (by positivity)
    have hL_eq : L = R / 2 := by
      have h1 : (N : ℝ) / (4 * (D : ℝ)) = ((N : ℝ) / (D : ℝ)) / 4 := by ring
      rw [show L = 𝓱         ((N : ℝ) / (4 * (D : ℝ))) from rfl, h1, 𝕏             (by positivity),
        show 𝓱         4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝔗            (by norm_num)]]
    set K₃ := K₂ / 2
    have hK₂_ge100 : 100 ≤ K₂ := by
      have hN9 : (2 : ℝ) ^ 20 ≤ (N : ℝ) ^ (1 / 9 : ℝ) := by
        calc (2 : ℝ) ^ 20 = ((2 : ℝ) ^ 180) ^ (1 / 9 : ℝ) := by
              rw [← 𝒲                 (2 : ℝ) 180, ← 𝒸             (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 9 : ℝ) := 𝒶                 (by positivity) hN1 (by norm_num)
      have : (100 : ℝ) ≤ (K₂ : ℝ) := by linarith [show (200 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
      exact_mod_cast this
    have hK₃_pos : 1 ≤ K₃ := by omega
    have hK₃R : (K₃ : ℝ) ≤ R :=
      (by exact_mod_cast hx₀_K : (K₃ : ℝ) ≤ (x₀ : ℝ)).trans ((𝔩            (𝒳               x₀) (by positivity)).mpr (by linarith))
    have hRN : R ≤ (N : ℝ) := by
      have h1 : (N : ℝ) / (D : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (𝓫.mpr                      (by positivity : D ≠ 0))
        have hN2 : (1 : ℝ) ≤ (N : ℝ) := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num]
        rw [div_le_iff₀ hDpos]; nlinarith
      calc R ≤ 𝓱         ((N : ℝ) ^ 2) := 𝕀                 h1
        _ = (N : ℝ) := 𝔗            (𝒳               N)
    have hR_ge16 : (16 : ℝ) ≤ R := by
      have : (16 : ℝ) ≤ (K₃ : ℝ) := by exact_mod_cast (show 16 ≤ K₂ / 2 by omega)
      linarith
    have hgap : R ^ (1 / 2 : ℝ) + 2 ≤ R - L := by
      rw [hL_eq]
      have hsq : R ^ (1 / 2 : ℝ) ≤ R / 4 := by
        have h1 : (R ^ (1 / 2 : ℝ)) ^ 2 ≤ (R / 4) ^ 2 := by
          rw [← 𝒲                 (R ^ (1 / 2 : ℝ)), ← 𝒸             (by linarith)]; norm_num; nlinarith
        exact le_of_sq_le_sq h1 (by linarith)
      linarith
    have hsub : Sx ⊆ (Icc 1 N).filter (fun x : ℕ => L < (x : ℝ) ∧ (x : ℝ) ≤ R) := fun x hx => by
      obtain ⟨hxIcc, _, hlo, hhi⟩ := mem_filter.mp hx
      have hx_pos : (0 : ℝ) < (x : ℝ) := 𝔘.mpr            (mem_Icc.mp hxIcc).1
      exact mem_filter.mpr ⟨hxIcc, 𝕎             hx_pos |>.mpr (by linarith),
        (𝔩            (𝒳               x) (by positivity)).mpr (by linarith)⟩
    have hsh := hr N K₃ L R hK₃_pos hK₃R (𝓣                _) hRN hgap
    have hrpow_K₃ : (𝒜        (3 * (K₃ : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
        2 * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      have hlogK₂_pos : 0 < 𝒜        (3 * (K₂ : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * K₂ by omega))
      have hlog3K₃ : 𝒜        (3 * (K₂ : ℝ)) / 2 ≤ 𝒜        (3 * (K₃ : ℝ)) := by
        have h1 : (3 * (K₂ : ℝ)) ≤ (3 * (K₃ : ℝ)) ^ 2 := by
          have : 3 * K₂ ≤ (3 * K₃) ^ 2 := by
            have : K₂ ≤ 2 * K₃ + 1 := by omega
            have : 50 ≤ K₃ := by omega
            nlinarith
          exact_mod_cast this
        have h2 := 𝒬               (by positivity) h1
        rw [𝓌           ] at h2; push_cast at h2; linarith
      have hrev : (𝒜        (3 * (K₃ : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
          (𝒜        (3 * (K₂ : ℝ)) / 2) ^ (-(2 / 3 : ℝ) + η) :=
        𝒰                           (div_pos hlogK₂_pos (by norm_num)) hlog3K₃ (by linarith)
      have heq : (𝒜        (3 * (K₂ : ℝ)) / 2) ^ (-(2 / 3 : ℝ) + η) =
          (2 : ℝ) ^ (2 / 3 - η) * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
        rw [𝓡             hlogK₂_pos.le (by norm_num),
          show -(2 / 3 : ℝ) + η = -(2 / 3 - η) by ring,
          show (2 : ℝ) ^ (-(2 / 3 - η)) = ((2 : ℝ) ^ (2 / 3 - η))⁻¹ from 𝓰             (by norm_num) _,
          div_inv_eq_mul, mul_comm]
      have h2p : (2 : ℝ) ^ (2 / 3 - η) ≤ 2 := by
        calc (2 : ℝ) ^ (2 / 3 - η) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒱                                (by norm_num) (by linarith)
          _ = 2 := 𝓨             2
      calc _ ≤ (2 : ℝ) ^ (2 / 3 - η) * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) := hrev.trans_eq heq
        _ ≤ 2 * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) := mul_le_mul_of_nonneg_right h2p (by positivity)
    have hRL_le : R - L + 1 ≤ R := by rw [hL_eq]; linarith
    calc ∑ x ∈ Sx, (x : ℝ) * (1 / 3 : ℝ) ^ cardFactors x
        ≤ R * ∑ x ∈ Sx, (1 / 3 : ℝ) ^ cardFactors x := by
          rw [𝒯             ]
          exact 𝒢                 fun x hx => mul_le_mul_of_nonneg_right (mem_filter.mp (hsub hx)).2.2 (by positivity)
      _ ≤ R * (C_r * (R - L + 1) * (𝒜        (3 * (K₃ : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left ((𝒩                                     hsub (fun _ _ _ => by positivity)).trans hsh)
            (𝓣                _)
      _ ≤ R * (C_r * R * (2 * (18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hRL_le hCr.le)
              (hrpow_K₃.trans (mul_le_mul_of_nonneg_left hrpow_K₂ (by norm_num)))
              (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * K₃ by omega))) _)
              (by positivity))
            (𝓣                _)
      _ = 36 * C_r * R ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
      _ = 36 * C_r * ((N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by rw [hR_sq]
      _ ≤ (18 * C_r * 4) * ((N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
          have hrp : 0 ≤ (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := 𝒹                hlog3N_pos.le _
          have hND : 0 ≤ (N : ℝ) / (D : ℝ) := by positivity
          calc 36 * C_r * ((N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)
              = (36 * C_r) * ((N : ℝ) / (D : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) := by ring
            _ ≤ (18 * C_r * 4) * ((N : ℝ) / (D : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hND hrp)
            _ = (18 * C_r * 4) * ((N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  have hS3_eq : ∀ q ∈ (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)),
      let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
      (K₂ ≤ b ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
        𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
        ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)) →
      ((x : ℝ) / (u : ℝ) < (b : ℝ) ∧ (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
        (K₂ : ℝ) / 2 ≤ (x : ℝ) / (u : ℝ) ∧
        K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
        (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧
        y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))) := by
    intro q hq; dsimp only; rintro ⟨hbK, hnlo, hnhi, hxlo, hxhi, hylo, hyhi⟩
    set a := q.1.1.1; set b := q.1.1.2; set u := q.1.2.1; set x := q.1.2.2; set y := q.2.1; set k := q.2.2
    have hmem := mem_product.mp hq
    have h1 := mem_product.mp hmem.1
    have hbN := (mem_Icc.mp (mem_product.mp h1.1).2).2
    have hu1 := (mem_Icc.mp (mem_product.mp h1.2).1).1
    have hy1 := (mem_Icc.mp (mem_product.mp hmem.2).1).1
    have hup : (0 : ℝ) < u := by exact_mod_cast hu1
    have hb_gt : (x : ℝ) / (u : ℝ) < (b : ℝ) := by
      rw [div_lt_iff₀ hup]; exact_mod_cast hxhi
    have hb_le : (b : ℝ) ≤ 𝒞        Δ * ((x : ℝ) / (u : ℝ)) := by
      have h1' : 𝒞        (-Δ) * ((b : ℝ) * (u : ℝ)) < (x : ℝ) := by push_cast at hxlo; linarith
      have h2' : (𝒞        Δ * 𝒞        (-Δ)) * ((b : ℝ) * (u : ℝ)) < 𝒞        Δ * (x : ℝ) := by
        have := mul_lt_mul_of_pos_left h1' (𝒿            Δ); linarith
      rw [← 𝓮           , add_neg_cancel, 𝔣            , one_mul] at h2'
      rw [mul_div_assoc', le_div_iff₀ hup]; linarith
    have hxu_ge : (K₂ : ℝ) / 2 ≤ (x : ℝ) / (u : ℝ) := by
      have h1' : (K₂ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbK
      have h2' : 𝒞        Δ ≤ 2 := by linarith
      nlinarith [show (0 : ℝ) ≤ (x : ℝ) / (u : ℝ) by positivity]
    have hxK : K₂ / 2 ≤ x := by
      have h1' : (K₂ : ℝ) / 2 ≤ (x : ℝ) := by
        have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        nlinarith [(le_div_iff₀ hup).mp hxu_ge]
      have h2' : ((K₂ / 2 : ℕ) : ℝ) ≤ (K₂ : ℝ) / 2 := 𝓑              
      exact_mod_cast h2'.trans h1'
    have hkay_pos : (0 : ℝ) < (k * a * y : ℕ) := by
      have hk1 := (mem_Icc.mp (mem_product.mp hmem.2).2).1
      have ha1 := (mem_Icc.mp (mem_product.mp h1.1).1).1
      exact_mod_cast (show 0 < k * a * y by positivity)
    have hxlo2 : (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 := by
      have hnlo_r : (N : ℝ) / 2 < (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) := by
        have : N < 2 * (k * (a * b * u * x * y)) := by omega
        have hcast : (N : ℝ) < 2 * ((k * (a * b * u * x * y) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hbu_le : (b : ℝ) * (u : ℝ) ≤ 2 * (x : ℝ) := by
        have hbu' : (b : ℝ) * (u : ℝ) ≤ 𝒞        Δ * (x : ℝ) :=
          (le_div_iff₀ hup).mp (by rwa [← mul_div_assoc'])
        have : 𝒞        Δ ≤ 2 := by linarith
        nlinarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]
      have h1' : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) ≤ ((k * a * y : ℕ) : ℝ) * (2 * (x : ℝ) ^ 2) := by
        have : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) = ((k * a * y : ℕ) : ℝ) * ((b : ℝ) * (u : ℝ)) * (x : ℝ) := by push_cast; ring
        rw [this]; nlinarith [show (0 : ℝ) ≤ ((k * a * y : ℕ) : ℝ) * (x : ℝ) by positivity]
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hxhi2 : (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) := by
      have hnhi_r : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) ≤ (N : ℝ) := by
        have hcast : ((k * (a * b * u * x * y) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnhi
        push_cast at hcast; linarith
      have hbu_gt : (x : ℝ) < (b : ℝ) * (u : ℝ) := by exact_mod_cast hxhi
      have h1' : ((k * a * y : ℕ) : ℝ) * (x : ℝ) ^ 2 ≤ (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) := by
        have : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) = ((k * a * y : ℕ) : ℝ) * ((b : ℝ) * (u : ℝ)) * (x : ℝ) := by push_cast; ring
        rw [this]; nlinarith [show (0 : ℝ) ≤ ((k * a * y : ℕ) : ℝ) * (x : ℝ) by positivity]
      rw [le_div_iff₀ hkay_pos]; linarith
    have hy_mem : y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hy1, ?_⟩, hylo, hyhi⟩
      have : (y : ℝ) ≤ 2 * ((a * u : ℕ) : ℝ) := by nlinarith [hyhi, show (0 : ℝ) ≤ ((a * u : ℕ) : ℝ) by positivity]
      exact_mod_cast this
    exact ⟨hb_gt, le_min (by exact_mod_cast hbN) hb_le, hxu_ge, hxK, hxlo2, hxhi2, hy_mem⟩
  have hb_sum' : ∀ x u : ℕ, 1 ≤ u → (x : ℝ) / (u : ℝ) ≤ (N : ℝ) →
      ∑ b ∈ (Icc 1 N).filter (fun b : ℕ => K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧ (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ)))),
        (1 / 3 : ℝ) ^ cardFactors b ≤
      (18 * C_r * 3) * Δ * ((x : ℝ) / (u : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    intro x u hu1 hxu_le
    set L := (x : ℝ) / (u : ℝ)
    set R := min (N : ℝ) (𝒞        Δ * L)
    set R' := 𝒞        Δ * L
    by_cases hcond : (K₂ : ℝ) ≤ R'
    · have hsub : (Icc 1 N).filter (fun b : ℕ => K₂ ≤ b ∧ L < (b : ℝ) ∧ (b : ℝ) ≤ R) ⊆
          (Icc 1 (2 * N)).filter (fun b : ℕ => L < (b : ℝ) ∧ (b : ℝ) ≤ R') := fun b hb => by
        obtain ⟨hbI, _, hlo, hhi⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hbI).1, by have := (mem_Icc.mp hbI).2; omega⟩,
          hlo, hhi.trans (min_le_right _ _)⟩
      have hR'N : R' ≤ ((2 * N : ℕ) : ℝ) := by push_cast; dsimp [R']; nlinarith [show (0 : ℝ) ≤ L by positivity]
      have hgap0 := large_R_gap_le hN hΔ_lo (hK₂_ge.trans hcond)
      have hRL_ge : Δ * R' / 2 ≤ R' - L := by
        have h1 : R' - L ≥ Δ * L := by dsimp [R']; nlinarith [show (0 : ℝ) ≤ L by positivity]
        have h2 : R' ≤ 2 * L := by dsimp [R']; nlinarith [show (0 : ℝ) ≤ L by positivity]
        nlinarith
      have hRL_le : R' - L + 1 ≤ 3 * Δ * L := by
        have h1 : R' - L ≤ 2 * Δ * L := by dsimp [R']; nlinarith [show (0 : ℝ) ≤ L by positivity]
        have h2 : (1 : ℝ) ≤ Δ * L := by
          have : (0 : ℝ) ≤ R' ^ (1 / 2 : ℝ) := by positivity
          have : R' ≤ 2 * L := by dsimp [R']; nlinarith [show (0 : ℝ) ≤ L by positivity]
          nlinarith
        linarith
      have hsh := hr (2 * N) K₂ L R' hK₂_pos hcond (by positivity) hR'N (hgap0.trans hRL_ge)
      calc _ ≤ ∑ b ∈ (Icc 1 (2 * N)).filter (fun b : ℕ => L < (b : ℝ) ∧ (b : ℝ) ≤ R'), (1 / 3 : ℝ) ^ cardFactors b :=
            𝒩                                     hsub (fun _ _ _ => by positivity)
        _ ≤ C_r * (R' - L + 1) * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) := hsh
        _ ≤ C_r * (3 * Δ * L) * (18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRL_le hCr.le) hrpow_K₂
              (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * K₂ by omega))) _)
              (by positivity)
        _ = (18 * C_r * 3) * Δ * L * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
    · push Not at hcond
      have hemp : (Icc 1 N).filter (fun b : ℕ => K₂ ≤ b ∧ L < (b : ℝ) ∧ (b : ℝ) ≤ R) = ∅ := by
        rw [𝕲                         ]
        intro b _ ⟨hbK, _, hhi⟩
        have h1 : (K₂ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbK
        have h2 : (b : ℝ) ≤ R' := hhi.trans (min_le_right _ _)
        linarith
      rw [hemp, 𝓒               ]
      positivity
  rw [← 𝓂             ]
  have hinner : ∑ q ∈ (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
        (fun q =>
          let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
          K₂ ≤ b ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
          𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
          ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)),
        (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
          cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) ≤
      C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) *
        (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
    rw [𝒽                ]
    have hle_ind : ∑ q ∈ ((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N),
          (if K₂ ≤ q.1.1.2 ∧ N / 2 < q.2.2 * (q.1.1.1 * q.1.1.2 * q.1.2.1 * q.1.2.2 * q.2.1) ∧
              q.2.2 * (q.1.1.1 * q.1.1.2 * q.1.2.1 * q.1.2.2 * q.2.1) ≤ N ∧
              𝒞        (-Δ) * ((q.1.1.2 * q.1.2.1 : ℕ) : ℝ) < (q.1.2.2 : ℝ) ∧ q.1.2.2 < q.1.1.2 * q.1.2.1 ∧
              ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ) < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < 𝒞        Δ * ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ)
           then (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
                cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) else 0) ≤
        ∑ q ∈ ((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N),
          (if K₂ ≤ q.1.1.2 ∧ (q.1.2.2 : ℝ) / (q.1.2.1 : ℝ) < (q.1.1.2 : ℝ) ∧
              (q.1.1.2 : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((q.1.2.2 : ℝ) / (q.1.2.1 : ℝ))) ∧
              K₂ / 2 ≤ q.1.2.2 ∧ (N : ℝ) / (4 * ((q.2.2 * q.1.1.1 * q.2.1 : ℕ) : ℝ)) < (q.1.2.2 : ℝ) ^ 2 ∧
              (q.1.2.2 : ℝ) ^ 2 ≤ (N : ℝ) / ((q.2.2 * q.1.1.1 * q.2.1 : ℕ) : ℝ) ∧
              q.2.1 ∈ (Icc 1 (2 * (q.1.1.1 * q.1.2.1))).filter (fun y : ℕ => ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ))
           then (1 / 3 : ℝ) ^ cardFactors q.2.2 * (1 / 3 : ℝ) ^ cardFactors q.1.1.1 *
                (1 / 3 : ℝ) ^ cardFactors q.1.2.1 * (1 / 3 : ℝ) ^ cardFactors q.2.1 *
                (1 / 3 : ℝ) ^ cardFactors q.1.2.2 * (1 / 3 : ℝ) ^ cardFactors q.1.1.2 else 0) := by
      refine 𝒢                 fun q hq => ?_
      split_ifs with h1 h2
      · rw [pow_add, pow_add, pow_add, pow_add, pow_add]; exact le_of_eq (by ring)
      · have hs := hS3_eq q hq h1
        exact absurd ⟨h1.1, hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩ h2
      · positivity
      · exact le_rfl
    refine hle_ind.trans ?_
    simp_rw [𝓼                 ]
    -- Reorder to k, u, a, y, x, b
    have hswap : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
          (if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
              (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
              K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
              (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧
              y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0) =
        ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
          (if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
              (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
              K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
              (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧
              y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0) := by
      -- For fixed a: move b to innermost, swap x and y, move k to outermost
      have h1 : ∀ a : ℕ, ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
          (if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
              (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
              K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
              (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧
              y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0) =
          ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
          (if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
              (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
              K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
              (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧
              y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0) := fun a => by
        let g : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun b u x y k =>
          if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
              (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
              K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
              (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧
              y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0
        change ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g b u x y k =
            ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ b ∈ Icc 1 N, g b u x y k
        calc ∑ b ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g b u x y k
            = ∑ u ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g b u x y k := 𝒵              
          _ = ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g b u x y k :=
              𝒥                rfl fun u _ => 𝒵              
          _ = ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g b u x y k :=
              𝒥                rfl fun u _ => 𝒥                rfl fun x _ => 𝒵              
          _ = ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ b ∈ Icc 1 N, g b u x y k :=
              𝒥                rfl fun u _ => 𝒥                rfl fun x _ => 𝒥                rfl fun y _ => 𝒵              
          _ = ∑ u ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ b ∈ Icc 1 N, g b u x y k :=
              𝒥                rfl fun u _ => 𝒵              
          _ = ∑ u ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ b ∈ Icc 1 N, g b u x y k :=
              𝒥                rfl fun u _ => 𝒥                rfl fun y _ => 𝒵              
          _ = ∑ u ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ b ∈ Icc 1 N, g b u x y k :=
              𝒥                rfl fun u _ => 𝒵              
          _ = ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ b ∈ Icc 1 N, g b u x y k := 𝒵              
      simp_rw [h1]
      rw [𝒵              ]
      exact 𝒥                rfl fun k _ => 𝒵              
    rw [hswap]
    have hstep_x : ∀ k ∈ Icc 1 N, ∀ u ∈ Icc 1 N, ∀ a ∈ Icc 1 N, ∀ y ∈ Icc 1 N,
        ∑ x ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
          (if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
              (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
              K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
              (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧
              y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0) ≤
        if y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)) then
          (18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) *
            ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
            ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
            ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
            ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)) *
            (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η)
        else 0 := by
      intro k hk u hu a ha y hy
      have hk1 := (mem_Icc.mp hk).1; have hu1 := (mem_Icc.mp hu).1; have ha1 := (mem_Icc.mp ha).1; have hy1 := (mem_Icc.mp hy).1
      set Sy := (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
      by_cases hyS : y ∈ Sy
      · rw [if_pos hyS]
        have hx_term : ∀ x ∈ Icc 1 N,
            ∑ b ∈ Icc 1 N,
              (if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
                  (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
                  K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
                  (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧ y ∈ Sy
               then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                    (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                    (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0) ≤
            if K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
                (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) then
              ((18 * C_r * 3) * Δ / (u : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y) *
              ((x : ℝ) * (1 / 3 : ℝ) ^ cardFactors x)
            else 0 := by
          intro x hx
          have hxN := (mem_Icc.mp hx).2
          by_cases hcond : K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
              (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ)
          · rw [if_pos hcond]
            have hrew : ∑ b ∈ Icc 1 N,
                (if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
                    (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
                    K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
                    (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧ y ∈ Sy
                 then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                      (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                      (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0) =
                ((1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                  (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                  (1 / 3 : ℝ) ^ cardFactors x) *
                ∑ b ∈ (Icc 1 N).filter (fun b : ℕ => K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧ (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ)))),
                  (1 / 3 : ℝ) ^ cardFactors b := by
              rw [𝒯             , 𝒽                ]
              refine 𝒥                rfl fun b _ => ?_
              by_cases hb : K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧ (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ)))
              · rw [if_pos ⟨hb.1, hb.2.1, hb.2.2, hcond.1, hcond.2.1, hcond.2.2, hyS⟩, if_pos hb]
              · have hneg : ¬ (K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
                    (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
                    K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
                    (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧ y ∈ Sy) :=
                  fun h => hb ⟨h.1, h.2.1, h.2.2.1⟩
                rw [if_neg hneg, if_neg hb]
            rw [hrew]
            have hxu_le : (x : ℝ) / (u : ℝ) ≤ (N : ℝ) := by
              rw [div_le_iff₀ (by exact_mod_cast hu1)]
              have : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
              have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
              nlinarith
            calc _ ≤ ((1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                    (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                    (1 / 3 : ℝ) ^ cardFactors x) *
                  ((18 * C_r * 3) * Δ * ((x : ℝ) / (u : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
                  mul_le_mul_of_nonneg_left (hb_sum' x u hu1 hxu_le) (by positivity)
              _ = _ := by ring
          · have hzero : ∀ b ∈ Icc 1 N,
                (if K₂ ≤ b ∧ (x : ℝ) / (u : ℝ) < (b : ℝ) ∧
                    (b : ℝ) ≤ min (N : ℝ) (𝒞        Δ * ((x : ℝ) / (u : ℝ))) ∧
                    K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
                    (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) ∧ y ∈ Sy
                 then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                      (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y *
                      (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors b else 0) = 0 := fun b _ =>
              if_neg fun h => hcond ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
            rw [𝓆                  hzero, if_neg hcond]
        calc _ ≤ ∑ x ∈ Icc 1 N,
              if K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
                  (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ) then
                ((18 * C_r * 3) * Δ / (u : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                  (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                  (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y) *
                ((x : ℝ) * (1 / 3 : ℝ) ^ cardFactors x)
              else 0 := 𝒢                 hx_term
          _ = ((18 * C_r * 3) * Δ / (u : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y) *
              ∑ x ∈ (Icc 1 N).filter (fun x : ℕ => K₂ / 2 ≤ x ∧ (N : ℝ) / (4 * ((k * a * y : ℕ) : ℝ)) < (x : ℝ) ^ 2 ∧
                  (x : ℝ) ^ 2 ≤ (N : ℝ) / ((k * a * y : ℕ) : ℝ)),
                (x : ℝ) * (1 / 3 : ℝ) ^ cardFactors x := by
              rw [← 𝒽                , ← 𝒯             ]
          _ ≤ ((18 * C_r * 3) * Δ / (u : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors u * (1 / 3 : ℝ) ^ cardFactors y) *
              ((18 * C_r * 4) * ((N : ℝ) / ((k * a * y : ℕ) : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
              mul_le_mul_of_nonneg_left (hx_sum k a y hk1 ha1 hy1) (by positivity)
          _ = _ := by
              have hrp : (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
                  (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) =
                  (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) := by
                rw [← 𝒷             hlog3N_pos]; congr 1; ring
              push_cast; rw [← hrp]; ring
      · rw [if_neg hyS]
        refine le_of_eq (𝓆                  fun x _ => 𝓆                  fun b _ =>
          if_neg fun h => hyS h.2.2.2.2.2.2)
    calc _ ≤ ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            if y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)) then
              (18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) *
                ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)) *
                (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η)
            else 0 := 𝒢                 fun k hk => 𝒢                 fun u hu =>
              𝒢                 fun a ha => 𝒢                 fun y hy => hstep_x k hk u hu a ha y hy
      _ ≤ (18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
          (∑ k ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
          (∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
            (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
            (C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η))) := by
          have h1 : ∀ k ∈ Icc 1 N, ∀ u ∈ Icc 1 N, ∀ a ∈ Icc 1 N,
              (∑ y ∈ Icc 1 N,
                if y ∈ (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)) then
                  (18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) *
                    ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)) *
                    (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η)
                else 0) ≤
              (18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
                ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                (C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η))) := by
            intro k _ u hu a ha
            set Sy := (Icc 1 (2 * (a * u))).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ))
            rw [← 𝒽                ]
            have hy_bd := hhi Δ hΔ0 hΔ1 (a * u) (𝓘           (mem_Icc.mp ha).1 (mem_Icc.mp hu).1)
            calc _ ≤ ∑ y ∈ Sy, (18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) *
                    ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors y / (y : ℝ)) *
                    (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) :=
                  𝒩                                     (fun y hy => (mem_filter.mp hy).2) (fun _ _ _ => by positivity)
              _ = ((18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
                    ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)))) *
                  ∑ y ∈ Sy, (1 / 3 : ℝ) ^ cardFactors y / (y : ℝ) := by
                  rw [𝒯             ]; exact 𝒥                rfl fun y _ => by ring
              _ ≤ _ := (mul_le_mul_of_nonneg_left hy_bd (by positivity)).trans_eq (by ring)
          calc _ ≤ ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
                  (18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
                    ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) *
                    ((1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                    (C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η))) :=
                𝒢                 fun k hk => 𝒢                 fun u hu => 𝒢                 fun a ha => h1 k hk u hu a ha
            _ = _ := by simp_rw [← 𝒯             , ← 𝓂             , ← 𝒯             ]; try ring
      _ ≤ (18 * C_r * 3) * (18 * C_r * 4) * Δ * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
          (C_k * (𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η)) *
          (C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (C_pr * (𝒜        (3 * (N : ℝ))) ^ (3 * η))) := by
          have hk_bd : ∑ k ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors k / (k : ℝ) ≤
              C_k * (𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η) := by
            have := hk_sum N (by omega); simpa [𝔏             ] using this
          have hau_bd : ∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
                (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                (C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) ≤
              C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (C_pr * (𝒜        (3 * (N : ℝ))) ^ (3 * η)) := by
            have hrew : ∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
                  (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                  (C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) =
                (C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1)) * ∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
                  (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
                  (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
              simp_rw [𝒯             ]; exact 𝒥                rfl fun u _ => 𝒥                rfl fun a _ => by ring
            rw [hrew]
            have : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by rw [one_le_div (by positivity)]; nlinarith)
            exact mul_le_mul_of_nonneg_left (hpr N (by omega)) (by positivity)
          have hnn1 : 0 ≤ ∑ u ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
              (1 / 3 : ℝ) ^ cardFactors u / (u : ℝ) * ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
              (C_hi * Δ * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * ((a * u : ℕ) : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
            𝓁                 fun u hu => 𝓁                 fun a ha => by
              have : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by rw [one_le_div (by positivity)]; nlinarith)
              have : 0 ≤ 𝒜        (3 * ((a * u : ℕ) : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * (a * u) by have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hu).1; nlinarith))
              positivity
          have : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by rw [one_le_div (by positivity)]; nlinarith)
          gcongr
      _ = C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
          have hrp : (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
              (𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η) *
              (𝒜        (3 * (N : ℝ))) ^ (3 * η) =
              (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
            rw [← 𝒷             hlog3N_pos, ← 𝒷             hlog3N_pos]; congr 1; ring
          dsimp [C_tot]; rw [← hrp]; ring
  calc _ ≤ (C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) *
          (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η)) * (𝒜        (3 * (N : ℝ))) ^ 𝒜        3 :=
        mul_le_mul_of_nonneg_right hinner (by positivity)
    _ = C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) *
          (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
        rw [mul_assoc, ← 𝒷             hlog3N_pos]; congr 2; ring

set_option maxHeartbeats 1600000 in
/-- Case 4 bound (`k < K₁` and `K₂ ≤ u`). -/
private lemma case4_weighted_bound (η : ℝ) (hη : 0 < η) (hη12 : η < 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Δ : ℝ),
      2 ^ 180 ≤ N → (N : ℝ) ^ (-(1 / 36 : ℝ)) ≤ Δ → Δ ≤ 1 / 4 →
      let K₂ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
      let S₄ := (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
        fun q =>
          let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
          K₂ ≤ u ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
          𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
          ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
      ∑ q ∈ S₄,
        (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
          cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
        (𝒜        (3 * (N : ℝ))) ^ 𝒜        3 ≤
      C * (N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
  obtain ⟨C_r, hCr, hr⟩ := short_real_interval_third_pow_le η hη (by linarith)
  obtain ⟨C_k, hCk, hk_sum⟩ := sum_weighted_rpow_le 0 η (by norm_num) hη (by linarith)
  set C_tot : ℝ := (18 * C_r * 2) * (18 * C_r * 3) * (18 * C_r * 2) * C_k ^ 3
  refine ⟨C_tot, by positivity, fun N Δ hN hΔ_lo hΔ1 => ?_⟩
  dsimp only
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_lo
  obtain ⟨hK₂_pos, hK₂_ge, hrpow_K₂⟩ := rpow_log_K2_le hN hη hη12
  set K₂ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog3N_pos : 0 < 𝒜        (3 * (N : ℝ)) := 𝒴            (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num])
  have hexp_lo : 1 - Δ ≤ 𝒞        (-Δ) := by linarith [𝒾                   (-Δ)]
  have hexp_hi : 𝒞        (-Δ) ≤ 1 - Δ / 2 := by
    have h1 := 𝒾                   Δ
    rw [𝓔           , inv_le_comm₀ (𝒿            Δ) (by linarith)]
    have : (1 - Δ / 2)⁻¹ ≤ 1 + Δ := by rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hexp_lo' : 1 + Δ ≤ 𝒞        Δ := by linarith [𝒾                   Δ]
  have hexp_hi' : 𝒞        Δ ≤ 1 + 2 * Δ := by
    have h1 := 𝒾                   (-Δ)
    rw [𝓔           ] at h1
    have h2 : 𝒞        Δ ≤ (1 - Δ)⁻¹ := (le_inv_comm₀ (by linarith) (𝒿            Δ)).mp (by linarith)
    have h3 : (1 - Δ)⁻¹ ≤ 1 + 2 * Δ := by
      rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hx_bd : ∀ b u : ℕ, 1 ≤ b → K₂ ≤ u → b * u ≤ N →
      ∑ x ∈ (Icc 1 N).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ)),
        (1 / 3 : ℝ) ^ cardFactors x ≤
      (18 * C_r * 2) * Δ * ((b * u : ℕ) : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    intro b u hb1 huK hbuN
    set R := ((b * u : ℕ) : ℝ)
    set L := 𝒞        (-Δ) * R
    have hKR : (K₂ : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast huK.trans (𝓢                      u hb1)
    have hgap0 := large_R_gap_le hN hΔ_lo (hK₂_ge.trans hKR)
    have hRL_ge : Δ * R / 2 ≤ R - L := by dsimp [L]; nlinarith
    have hRL_le : R - L + 1 ≤ 2 * Δ * R := by
      have h1 : R - L ≤ Δ * R := by dsimp [L]; nlinarith
      have : (0 : ℝ) ≤ R ^ (1 / 2 : ℝ) := by positivity
      linarith
    have hRN : R ≤ (N : ℝ) := by dsimp only [R]; exact_mod_cast hbuN
    have hsh := hr N K₂ L R hK₂_pos hKR (by positivity) hRN (hgap0.trans hRL_ge)
    calc _ ≤ C_r * (R - L + 1) * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) := hsh
      _ ≤ C_r * (2 * Δ * R) * (18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRL_le hCr.le) hrpow_K₂
            (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * K₂ by omega))) _)
            (by positivity)
      _ = (18 * C_r * 2) * Δ * R * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  have hy_bd : ∀ a u : ℕ, 1 ≤ a → K₂ ≤ u → a * u ≤ N →
      ∑ y ∈ (Icc 1 N).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ)),
        (1 / 3 : ℝ) ^ cardFactors y ≤
      (18 * C_r * 3) * Δ * ((a * u : ℕ) : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    intro a u ha1 huK hauN
    set L := ((a * u : ℕ) : ℝ)
    set R' := 𝒞        Δ * L
    have hKL : (K₂ : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast huK.trans (𝓢                      u ha1)
    have hL0 : 0 ≤ L := by dsimp only [L]; positivity
    have hKR' : (K₂ : ℝ) ≤ R' := hKL.trans (by dsimp [R']; nlinarith)
    have hR'N : R' ≤ ((2 * N : ℕ) : ℝ) := by
      push_cast; dsimp [R']
      have : L ≤ (N : ℝ) := by dsimp only [L]; exact_mod_cast hauN
      nlinarith
    have hgap0 := large_R_gap_le hN hΔ_lo (hK₂_ge.trans hKR')
    have hRL_ge : Δ * R' / 2 ≤ R' - L := by
      have : R' - L ≥ Δ * L := by dsimp [R']; nlinarith
      have : R' ≤ 2 * L := by dsimp [R']; nlinarith
      nlinarith
    have hRL_le : R' - L + 1 ≤ 3 * Δ * L := by
      have h1 : R' - L ≤ 2 * Δ * L := by dsimp [R']; nlinarith
      have : (0 : ℝ) ≤ R' ^ (1 / 2 : ℝ) := by positivity
      have : R' ≤ 2 * L := by dsimp [R']; nlinarith
      nlinarith
    have hsub : (Icc 1 N).filter (fun y : ℕ => L < (y : ℝ) ∧ (y : ℝ) ≤ R') ⊆
        (Icc 1 (2 * N)).filter (fun y : ℕ => L < (y : ℝ) ∧ (y : ℝ) ≤ R') := fun y hy => by
      obtain ⟨hyI, hlo, hhi⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hyI).1, by have := (mem_Icc.mp hyI).2; omega⟩, hlo, hhi⟩
    have hsh := hr (2 * N) K₂ L R' hK₂_pos hKR' (by positivity) hR'N (hgap0.trans hRL_ge)
    calc _ ≤ ∑ y ∈ (Icc 1 (2 * N)).filter (fun y : ℕ => L < (y : ℝ) ∧ (y : ℝ) ≤ R'), (1 / 3 : ℝ) ^ cardFactors y :=
          𝒩                                     hsub (fun _ _ _ => by positivity)
      _ ≤ C_r * (R' - L + 1) * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η) := hsh
      _ ≤ C_r * (3 * Δ * L) * (18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRL_le hCr.le) hrpow_K₂
            (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * K₂ by omega))) _)
            (by positivity)
      _ = (18 * C_r * 3) * Δ * L * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  have hu_bd : ∀ k a b : ℕ, 1 ≤ k → 1 ≤ a → 1 ≤ b →
      ∑ u ∈ (Icc 1 N).filter (fun u : ℕ => K₂ ≤ u ∧
          (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
          (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)),
        (u : ℝ) ^ 2 * (1 / 3 : ℝ) ^ cardFactors u ≤
      (18 * C_r * 2) * ((N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
    intro k a b hk1 ha1 hb1
    set D := (k * a ^ 2 * b ^ 2 : ℕ)
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by positivity)
    set Su := (Icc 1 N).filter (fun u : ℕ => K₂ ≤ u ∧ (N : ℝ) / (4 * (D : ℝ)) < (u : ℝ) ^ 3 ∧ (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / (D : ℝ))
    by_cases hSu : Su = ∅
    · rw [hSu, 𝓒               ]; positivity
    obtain ⟨u₀, hu₀⟩ := 𝓍.mpr                            hSu
    obtain ⟨_, hu₀_K, _, hu₀_hi⟩ := mem_filter.mp hu₀
    set R := (2 * (N : ℝ) / (D : ℝ)) ^ (1 / 3 : ℝ)
    set L := ((N : ℝ) / (4 * (D : ℝ))) ^ (1 / 3 : ℝ)
    have hR3 : R ^ 3 = 2 * (N : ℝ) / (D : ℝ) := by
      dsimp [R]; rw [← 𝒲                , ← 𝒸             (by positivity)]; norm_num
    have hL3 : L ^ 3 = (N : ℝ) / (4 * (D : ℝ)) := by
      dsimp [L]; rw [← 𝒲                , ← 𝒸             (by positivity)]; norm_num
    have hL_eq : L = R / 2 := by
      have h1 : (N : ℝ) / (4 * (D : ℝ)) = (2 * (N : ℝ) / (D : ℝ)) / 8 := by ring
      dsimp [L, R]; rw [h1, 𝓡             (by positivity) (by norm_num)]
      have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← 𝒲                 (2 : ℝ) 3, ← 𝒸             (by norm_num)]; norm_num
      rw [h8]
    have hKR : (K₂ : ℝ) ≤ R := by
      have h1 : (K₂ : ℝ) ^ 3 ≤ R ^ 3 := by
        rw [hR3]
        have hku : (K₂ : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu₀_K
        exact (pow_le_pow_left₀ (𝒳               K₂) hku 3).trans hu₀_hi
      by_contra hlt; push Not at hlt
      have : R ^ 3 < (K₂ : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
      linarith
    have hRN : R ≤ (N : ℝ) := by
      have h1 : R ^ 3 ≤ (N : ℝ) ^ 3 := by
        rw [hR3]
        have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (𝓫.mpr                      (by positivity : D ≠ 0))
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num]
        rw [div_le_iff₀ hDpos]
        calc 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          _ ≤ (N : ℝ) ^ 3 := by nlinarith [sq_nonneg (N : ℝ)]
          _ ≤ (N : ℝ) ^ 3 * (D : ℝ) := le_mul_of_one_le_right (by positivity) hD1
      by_contra hlt; push Not at hlt
      have : (N : ℝ) ^ 3 < R ^ 3 := pow_lt_pow_left₀ hlt (𝒳               N) (by decide)
      linarith
    have hgap : R ^ (1 / 2 : ℝ) + 2 ≤ R - L := by
      have h1 := large_R_gap_le hN hΔ_lo (hK₂_ge.trans hKR)
      rw [hL_eq]; nlinarith [show (0 : ℝ) ≤ R by positivity]
    have hsub : Su ⊆ (Icc 1 N).filter (fun u : ℕ => L < (u : ℝ) ∧ (u : ℝ) ≤ R) := fun u hu => by
      obtain ⟨huI, _, hlo, hhi⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨huI, ?_, ?_⟩
      · by_contra hle; push Not at hle
        have : (u : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (𝒳               u) hle 3
        linarith
      · by_contra hgt; push Not at hgt
        have : R ^ 3 < (u : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
        linarith
    have hsh := hr N K₂ L R hK₂_pos hKR (by positivity) hRN hgap
    have hRL_le : R - L + 1 ≤ R := by
      have hR4 : (4 : ℝ) ≤ R := by
        have hN9 : (2 : ℝ) ^ 20 ≤ (N : ℝ) ^ (1 / 9 : ℝ) := by
          calc (2 : ℝ) ^ 20 = ((2 : ℝ) ^ 180) ^ (1 / 9 : ℝ) := by
                rw [← 𝒲                 (2 : ℝ) 180, ← 𝒸             (by norm_num)]; norm_num
            _ ≤ (N : ℝ) ^ (1 / 9 : ℝ) := 𝒶                 (by positivity) hN1 (by norm_num)
        have : (8 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
        linarith [hK₂_ge.trans hKR]
      rw [hL_eq]; linarith
    calc ∑ u ∈ Su, (u : ℝ) ^ 2 * (1 / 3 : ℝ) ^ cardFactors u
        ≤ R ^ 2 * ∑ u ∈ Su, (1 / 3 : ℝ) ^ cardFactors u := by
          rw [𝒯             ]
          exact 𝒢                 fun u hu =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (𝒳               u) (mem_filter.mp (hsub hu)).2.2 2) (by positivity)
      _ ≤ R ^ 2 * (C_r * (R - L + 1) * (𝒜        (3 * (K₂ : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left ((𝒩                                     hsub (fun _ _ _ => by positivity)).trans hsh)
            (by positivity)
      _ ≤ R ^ 2 * (C_r * R * (18 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hRL_le hCr.le) hrpow_K₂
              (𝒹                (𝒦               (by exact_mod_cast (show 1 ≤ 3 * K₂ by omega))) _)
              (by positivity))
            (by positivity)
      _ = 18 * C_r * R ^ 3 * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
      _ = 18 * C_r * (2 * (N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by rw [hR3]
      _ = (18 * C_r * 2) * ((N : ℝ) / (D : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  -- Combine x, y, u, then k, a, b
  rw [← 𝓂             ]
  have hS4_eq : ∀ q ∈ (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)),
      let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
      (K₂ ≤ u ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
        𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
        ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)) →
      (K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
        𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
        ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
        (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
        (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) := by
    intro q hq; dsimp only; rintro ⟨huK, hnlo, hnhi, hxlo, hxhi, hylo, hyhi⟩
    set a := q.1.1.1; set b := q.1.1.2; set u := q.1.2.1; set x := q.1.2.2; set y := q.2.1; set k := q.2.2
    have hmem := mem_product.mp hq
    have h1 := mem_product.mp hmem.1
    have ha1 := (mem_Icc.mp (mem_product.mp h1.1).1).1
    have hb1 := (mem_Icc.mp (mem_product.mp h1.1).2).1
    have hu1 := (mem_Icc.mp (mem_product.mp h1.2).1).1
    have hx1 := (mem_Icc.mp (mem_product.mp h1.2).2).1
    have hy1 := (mem_Icc.mp (mem_product.mp hmem.2).1).1
    have hk1 := (mem_Icc.mp (mem_product.mp hmem.2).2).1
    have hbuN : b * u ≤ N := by
      have : b * u ≤ k * (a * b * u * x * y) := by
        calc b * u = 1 * (1 * (b * u) * 1 * 1) := by ring
          _ ≤ k * (a * (b * u) * x * y) := by gcongr
          _ = k * (a * b * u * x * y) := by ring
      omega
    have hauN : a * u ≤ N := by
      have : a * u ≤ k * (a * b * u * x * y) := by
        calc a * u = 1 * (a * 1 * u * 1 * 1) := by ring
          _ ≤ k * (a * b * u * x * y) := by gcongr
      omega
    have hDpos : (0 : ℝ) < (k * a ^ 2 * b ^ 2 : ℕ) := by exact_mod_cast (show 0 < k * a ^ 2 * b ^ 2 by positivity)
    have hulo3 : (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 := by
      have hnlo_r : (N : ℝ) / 2 < (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) := by
        have : N < 2 * (k * (a * b * u * x * y)) := by omega
        have hcast : (N : ℝ) < 2 * ((k * (a * b * u * x * y) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hx_le : (x : ℝ) ≤ (b : ℝ) * (u : ℝ) := by exact_mod_cast hxhi.le
      have hy_le : (y : ℝ) ≤ 2 * ((a : ℝ) * (u : ℝ)) := by push_cast at hyhi; nlinarith [show (0 : ℝ) ≤ (a : ℝ) * (u : ℝ) by positivity]
      have hprod : (x : ℝ) * (y : ℝ) ≤ 2 * (a : ℝ) * (b : ℝ) * (u : ℝ) ^ 2 := by
        have := mul_le_mul hx_le hy_le (𝒳               y) (by positivity)
        linarith
      have h1' : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) ≤
          2 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ) * (u : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) by positivity)
        push_cast; linarith
      rw [div_lt_iff₀ (by positivity)]; linarith
    have huhi3 : (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ) := by
      have hnhi_r : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) ≤ (N : ℝ) := by
        have hcast : ((k * (a * b * u * x * y) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnhi
        push_cast at hcast; linarith
      have hx_ge : (1 / 2 : ℝ) * ((b : ℝ) * (u : ℝ)) ≤ (x : ℝ) := by push_cast at hxlo; nlinarith [show (0 : ℝ) ≤ (b : ℝ) * (u : ℝ) by positivity]
      have hy_ge : (a : ℝ) * (u : ℝ) ≤ (y : ℝ) := by push_cast at hylo; linarith
      have hprod : (1 / 2 : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) ^ 2 ≤ (x : ℝ) * (y : ℝ) := by
        have := mul_le_mul hx_ge hy_ge (by positivity) (𝒳               x)
        linarith
      have h1' : ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ) * (u : ℝ) ^ 3 / 2 ≤
          (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) := by
        have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) by positivity)
        push_cast; linarith
      rw [le_div_iff₀ hDpos]; linarith
    exact ⟨huK, hbuN, hauN, hxlo, by exact_mod_cast hxhi.le, hylo, hyhi.le, hulo3, huhi3⟩
  have hinner : ∑ q ∈ (((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)).filter
        (fun q =>
          let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
          K₂ ≤ u ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
          𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
          ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)),
        (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
          cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) ≤
      C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
    rw [𝒽                ]
    have hle_ind : ∑ q ∈ ((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N),
          (if K₂ ≤ q.1.2.1 ∧ N / 2 < q.2.2 * (q.1.1.1 * q.1.1.2 * q.1.2.1 * q.1.2.2 * q.2.1) ∧
              q.2.2 * (q.1.1.1 * q.1.1.2 * q.1.2.1 * q.1.2.2 * q.2.1) ≤ N ∧
              𝒞        (-Δ) * ((q.1.1.2 * q.1.2.1 : ℕ) : ℝ) < (q.1.2.2 : ℝ) ∧ q.1.2.2 < q.1.1.2 * q.1.2.1 ∧
              ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ) < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < 𝒞        Δ * ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ)
           then (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
                cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) else 0) ≤
        ∑ q ∈ ((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N),
          (if K₂ ≤ q.1.2.1 ∧ q.1.1.2 * q.1.2.1 ≤ N ∧ q.1.1.1 * q.1.2.1 ≤ N ∧
              𝒞        (-Δ) * ((q.1.1.2 * q.1.2.1 : ℕ) : ℝ) < (q.1.2.2 : ℝ) ∧ (q.1.2.2 : ℝ) ≤ ((q.1.1.2 * q.1.2.1 : ℕ) : ℝ) ∧
              ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ) < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) ≤ 𝒞        Δ * ((q.1.1.1 * q.1.2.1 : ℕ) : ℝ) ∧
              (N : ℝ) / (4 * ((q.2.2 * q.1.1.1 ^ 2 * q.1.1.2 ^ 2 : ℕ) : ℝ)) < (q.1.2.1 : ℝ) ^ 3 ∧
              (q.1.2.1 : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((q.2.2 * q.1.1.1 ^ 2 * q.1.1.2 ^ 2 : ℕ) : ℝ)
           then (1 / 3 : ℝ) ^ cardFactors q.2.2 * (1 / 3 : ℝ) ^ cardFactors q.1.1.1 *
                (1 / 3 : ℝ) ^ cardFactors q.1.1.2 * (1 / 3 : ℝ) ^ cardFactors q.1.2.1 *
                (1 / 3 : ℝ) ^ cardFactors q.1.2.2 * (1 / 3 : ℝ) ^ cardFactors q.2.1 else 0) := by
      refine 𝒢                 fun q hq => ?_
      split_ifs with h1 h2
      · rw [pow_add, pow_add, pow_add, pow_add, pow_add]
      · exact absurd (hS4_eq q hq h1) h2
      · positivity
      · exact le_rfl
    refine hle_ind.trans ?_
    simp_rw [𝓼                 ]
    -- Move k past y, x, u so order is a, b, k, u, x, y
    have hswap : ∀ a b : ℕ, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
          (if K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
              𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
              ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
              (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
              (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors y else 0) =
        ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
          (if K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
              𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
              ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
              (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
              (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors y else 0) := fun a b => by
      let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun u x y k =>
        if K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
            𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
            ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
            (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
            (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)
         then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
              (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u *
              (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors y else 0
      change ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g u x y k =
          ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, g u x y k
      calc ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ Icc 1 N, g u x y k
          = ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ y ∈ Icc 1 N, g u x y k :=
            𝒥                rfl fun u _ => 𝒥                rfl fun x _ => 𝒵              
        _ = ∑ u ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, g u x y k :=
            𝒥                rfl fun u _ => 𝒵              
        _ = ∑ k ∈ Icc 1 N, ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, g u x y k := 𝒵              
    simp_rw [hswap]
    have hstep_abk : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ k ∈ Icc 1 N,
        ∑ u ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
          (if K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
              𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
              ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
              (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
              (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)
           then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u *
                (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors y else 0) ≤
        (18 * C_r * 2) * (18 * C_r * 3) * (18 * C_r * 2) * Δ ^ 2 * (N : ℝ) *
          (𝒜        (3 * (N : ℝ))) ^ (-2 + 3 * η) *
          ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
          ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) := by
      intro a ha b hb k hk
      have ha1 := (mem_Icc.mp ha).1; have hb1 := (mem_Icc.mp hb).1; have hk1 := (mem_Icc.mp hk).1
      have hu_term : ∀ u ∈ Icc 1 N,
          ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            (if K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
                𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
                ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
                (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
                (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)
             then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                  (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u *
                  (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors y else 0) ≤
          if K₂ ≤ u ∧ (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
              (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ) then
            ((18 * C_r * 2) * (18 * C_r * 3) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
              (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a * (1 / 3 : ℝ) ^ cardFactors b *
              (a : ℝ) * (b : ℝ)) *
            ((u : ℝ) ^ 2 * (1 / 3 : ℝ) ^ cardFactors u)
          else 0 := by
        intro u _
        by_cases hcond : K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
            (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
            (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)
        · rw [if_pos ⟨hcond.1, hcond.2.2.2.1, hcond.2.2.2.2⟩]
          have hrew : ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
              (if K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
                  𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
                  ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
                  (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
                  (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)
               then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                    (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u *
                    (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors y else 0) =
              ((1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u) *
              ((∑ x ∈ (Icc 1 N).filter (fun x : ℕ => 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ)),
                (1 / 3 : ℝ) ^ cardFactors x) *
               (∑ y ∈ (Icc 1 N).filter (fun y : ℕ => ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ)),
                (1 / 3 : ℝ) ^ cardFactors y)) := by
            rw [𝓂             , 𝒯             ]
            rw [𝒽                ]
            refine 𝒥                rfl fun x _ => ?_
            by_cases hx : 𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ)
            · rw [if_pos hx, 𝒯             , 𝒯             , 𝒽                ]
              refine 𝒥                rfl fun y _ => ?_
              by_cases hy : ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ)
              · rw [if_pos ⟨hcond.1, hcond.2.1, hcond.2.2.1, hx.1, hx.2, hy.1, hy.2, hcond.2.2.2.1, hcond.2.2.2.2⟩,
                  if_pos hy]; ring
              · have hneg : ¬ (K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
                    𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
                    ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
                    (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
                    (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) :=
                  fun h => hy ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
                rw [if_neg hneg, if_neg hy]
            · rw [if_neg hx]
              refine 𝓆                  fun y _ => ?_
              have hneg : ¬ (K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
                  𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
                  ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
                  (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
                  (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) :=
                fun h => hx ⟨h.2.2.2.1, h.2.2.2.2.1⟩
              exact if_neg hneg
          rw [hrew]
          have hxb := hx_bd b u hb1 hcond.1 hcond.2.1
          have hyb := hy_bd a u ha1 hcond.1 hcond.2.2.1
          have hprod := mul_le_mul hxb hyb (𝓁                 fun _ _ => by positivity) (by positivity)
          have hrp : (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) *
              (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) =
              (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) := by
            rw [← 𝒷             hlog3N_pos]; congr 1; ring
          calc _ ≤ ((1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                  (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u) *
                (((18 * C_r * 2) * Δ * ((b * u : ℕ) : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) *
                 ((18 * C_r * 3) * Δ * ((a * u : ℕ) : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η))) :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = _ := by push_cast; rw [← hrp]; ring
        · have hzero : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N,
              (if K₂ ≤ u ∧ b * u ≤ N ∧ a * u ≤ N ∧
                  𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ ((b * u : ℕ) : ℝ) ∧
                  ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
                  (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
                  (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)
               then (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a *
                    (1 / 3 : ℝ) ^ cardFactors b * (1 / 3 : ℝ) ^ cardFactors u *
                    (1 / 3 : ℝ) ^ cardFactors x * (1 / 3 : ℝ) ^ cardFactors y else 0) = 0 := fun x _ y _ =>
            if_neg fun h => hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
          rw [𝓆                  fun x hx => 𝓆                  fun y hy => hzero x hx y hy]
          split_ifs <;> positivity
      calc _ ≤ ∑ u ∈ Icc 1 N,
            if K₂ ≤ u ∧ (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
                (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ) then
              ((18 * C_r * 2) * (18 * C_r * 3) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
                (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a * (1 / 3 : ℝ) ^ cardFactors b *
                (a : ℝ) * (b : ℝ)) *
              ((u : ℝ) ^ 2 * (1 / 3 : ℝ) ^ cardFactors u)
            else 0 := 𝒢                 hu_term
        _ = ((18 * C_r * 2) * (18 * C_r * 3) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
              (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a * (1 / 3 : ℝ) ^ cardFactors b *
              (a : ℝ) * (b : ℝ)) *
            ∑ u ∈ (Icc 1 N).filter (fun u : ℕ => K₂ ≤ u ∧
                (N : ℝ) / (4 * ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) < (u : ℝ) ^ 3 ∧
                (u : ℝ) ^ 3 ≤ 2 * (N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)),
              (u : ℝ) ^ 2 * (1 / 3 : ℝ) ^ cardFactors u := by
            rw [← 𝒽                , ← 𝒯             ]
        _ ≤ ((18 * C_r * 2) * (18 * C_r * 3) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
              (1 / 3 : ℝ) ^ cardFactors k * (1 / 3 : ℝ) ^ cardFactors a * (1 / 3 : ℝ) ^ cardFactors b *
              (a : ℝ) * (b : ℝ)) *
            ((18 * C_r * 2) * ((N : ℝ) / ((k * a ^ 2 * b ^ 2 : ℕ) : ℝ)) * (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η)) :=
            mul_le_mul_of_nonneg_left (hu_bd k a b hk1 ha1 hb1) (by positivity)
        _ = _ := by
            have hrp : (𝒜        (3 * (N : ℝ))) ^ (-(4 / 3 : ℝ) + 2 * η) *
                (𝒜        (3 * (N : ℝ))) ^ (-(2 / 3 : ℝ) + η) =
                (𝒜        (3 * (N : ℝ))) ^ (-2 + 3 * η) := by
              rw [← 𝒷             hlog3N_pos]; congr 1; ring
            push_cast; rw [← hrp]
            have ha0 : (a : ℝ) ≠ 0 := by positivity
            have hb0 : (b : ℝ) ≠ 0 := by positivity
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp
    have hk_bd : ∑ m ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ) ≤
        C_k * (𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η) := by
      have := hk_sum N (by omega); simpa [𝔏             ] using this
    calc _ ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
            (18 * C_r * 2) * (18 * C_r * 3) * (18 * C_r * 2) * Δ ^ 2 * (N : ℝ) *
              (𝒜        (3 * (N : ℝ))) ^ (-2 + 3 * η) *
              ((1 / 3 : ℝ) ^ cardFactors a / (a : ℝ)) *
              ((1 / 3 : ℝ) ^ cardFactors b / (b : ℝ)) *
              ((1 / 3 : ℝ) ^ cardFactors k / (k : ℝ)) :=
          𝒢                 fun a ha => 𝒢                 fun b hb => 𝒢                 fun k hk => hstep_abk a ha b hb k hk
      _ = (18 * C_r * 2) * (18 * C_r * 3) * (18 * C_r * 2) * Δ ^ 2 * (N : ℝ) *
            (𝒜        (3 * (N : ℝ))) ^ (-2 + 3 * η) *
            (∑ m ∈ Icc 1 N, (1 / 3 : ℝ) ^ cardFactors m / (m : ℝ)) ^ 3 := by
          simp_rw [← 𝒯             , ← 𝓂             , ← 𝒯             , ← 𝓂             , ← 𝒯             ]; ring
      _ ≤ (18 * C_r * 2) * (18 * C_r * 3) * (18 * C_r * 2) * Δ ^ 2 * (N : ℝ) *
            (𝒜        (3 * (N : ℝ))) ^ (-2 + 3 * η) *
            (C_k * (𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η)) ^ 3 := by gcongr
      _ = C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
          rw [mul_pow, ← 𝒲                 ((𝒜        (3 * (N : ℝ))) ^ (1 / 3 + η)) 3,
            ← 𝒸             hlog3N_pos.le]
          have hrp : (𝒜        (3 * (N : ℝ))) ^ (-2 + 3 * η) *
              (𝒜        (3 * (N : ℝ))) ^ ((1 / 3 + η) * ((3 : ℕ) : ℝ)) =
              (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η) := by
            rw [← 𝒷             hlog3N_pos]; congr 1; push_cast; ring
          dsimp only [C_tot]
          calc (18 * C_r * 2) * (18 * C_r * 3) * (18 * C_r * 2) * Δ ^ 2 * (N : ℝ) *
                (𝒜        (3 * (N : ℝ))) ^ (-2 + 3 * η) * (C_k ^ 3 * (𝒜        (3 * (N : ℝ))) ^ ((1 / 3 + η) * ((3 : ℕ) : ℝ)))
              = (18 * C_r * 2) * (18 * C_r * 3) * (18 * C_r * 2) * C_k ^ 3 * (N : ℝ) * Δ ^ 2 *
                ((𝒜        (3 * (N : ℝ))) ^ (-2 + 3 * η) * (𝒜        (3 * (N : ℝ))) ^ ((1 / 3 + η) * ((3 : ℕ) : ℝ))) := by ring
            _ = _ := by rw [hrp]
  calc _ ≤ (C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (-1 + 6 * η)) *
          (𝒜        (3 * (N : ℝ))) ^ 𝒜        3 := mul_le_mul_of_nonneg_right hinner (by positivity)
    _ = C_tot * (N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
        rw [mul_assoc, ← 𝒷             hlog3N_pos]; congr 2; ring

set_option maxHeartbeats 1600000 in
/-- Master weighted sum bound on the dyadic interval `Ioc (N / 2) N`. -/
private lemma weighted_W_sum_bound (α η : ℝ) (hα0 : 0 < α) (hα1 : α < (𝒜        3 - 1) / 2)
    (hη : 0 < η) (hη12 : η < 1 / 12) :
    ∀ᶠ N : ℕ in atTop,
      ∑ n ∈ Ioc (N / 2) N, ∑ p ∈ WSet n α,
        (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 ≤
      (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + 7 * η) := by
  obtain ⟨C₁, hC₁, hc1⟩ := case1_weighted_bound η hη hη12
  obtain ⟨C₂, hC₂, hc2⟩ := case2_weighted_bound η hη hη12
  obtain ⟨C₃, hC₃, hc3⟩ := case3_weighted_bound η hη hη12
  obtain ⟨C₄, hC₄, hc4⟩ := case4_weighted_bound η hη hη12
  set C_all : ℝ := 9 * (C₁ + C₂ + C₃ + C₄)
  have hlogTop : Tendsto (fun N : ℕ => 𝒜        (N : ℝ)) atTop atTop :=
    𝓈.comp                      tendsto_natCast_atTop_atTop
  have hlog3Top : Tendsto (fun N : ℕ => 𝒜        (3 * (N : ℝ))) atTop atTop :=
    𝓈.comp                      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hΔ_small : ∀ᶠ N : ℕ in atTop, (𝒜        ((N / 2 : ℕ) : ℝ)) ^ (-α) ≤ 1 / 4 := by
    have h1 : Tendsto (fun N : ℕ => 𝒜        ((N / 2 : ℕ) : ℝ)) atTop atTop :=
      𝓈.comp                      (tendsto_natCast_atTop_atTop.comp (𝖀.mpr                          fun b => ⟨2 * b, fun n hn => by omega⟩))
    have h2 : Tendsto (fun N : ℕ => (𝒜        ((N / 2 : ℕ) : ℝ)) ^ (-α)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hα0).comp h1
    exact (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h => h.le
  have hΔ_lo : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 / 36 : ℝ)) ≤ (𝒜        ((N / 2 : ℕ) : ℝ)) ^ (-α) := by
    have h1 : Tendsto (fun N : ℕ => 𝒜        (N : ℝ) / (N : ℝ) ^ (1 / (36 * α))) atTop (nhds 0) :=
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (36 * α) by positivity)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      𝓅                          10] with N hN hN10
    have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlt := (div_lt_iff₀ (𝒻                    hNp _)).mp hN
    have hlog_le : 𝒜        ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / (36 * α)) :=
      (𝒬               (by exact_mod_cast (show 0 < N / 2 by omega))
        (by exact_mod_cast Nat.div_le_self N 2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ))).trans (by linarith)
    have hlog_pos : 0 < 𝒜        ((N / 2 : ℕ) : ℝ) := 𝒴            (by exact_mod_cast (show 1 < N / 2 by omega))
    calc (N : ℝ) ^ (-(1 / 36 : ℝ))
        = ((N : ℝ) ^ (1 / (36 * α))) ^ (-α) := by
          rw [← 𝒸             hNp.le]; congr 1; field_simp [hα0.ne']
      _ ≤ (𝒜        ((N / 2 : ℕ) : ℝ)) ^ (-α) :=
          𝒰                           hlog_pos hlog_le (by linarith)
  have hlog_absorb : ∀ᶠ N : ℕ in atTop,
      C_all * (4 : ℝ) ^ (2 * α) * (𝒜        (24 * (𝒜        (3 * (N : ℝ))) ^ (2 * α)) + 1) ^ 2 ≤
        (𝒜        (3 * (N : ℝ))) ^ η := by
    have hlim : Tendsto (fun x : ℝ => (𝒜        (24 * x ^ (2 * α)) + 1) / x ^ (η / 2)) atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ => (2 * α) * (𝒜        x / x ^ (η / 2))) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).tendsto_div_nhds_zero.const_mul (2 * α)
      have hb : Tendsto (fun x : ℝ => (𝒜        24 + 1) / x ^ (η / 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
      refine (by simpa using ha.add hb : Tendsto (fun x : ℝ =>
        (2 * α) * (𝒜        x / x ^ (η / 2)) + (𝒜        24 + 1) / x ^ (η / 2)) atTop (nhds 0)).congr' ?_
      filter_upwards [𝓥                          (1 : ℝ)] with x hx
      rw [𝓴            (by norm_num) (𝒻                    (by linarith) _).ne',
        𝔑             (by linarith)]
      ring
    have hsq : Tendsto (fun x : ℝ => ((𝒜        (24 * x ^ (2 * α)) + 1) / x ^ (η / 2)) ^ 2) atTop (nhds 0) := by
      simpa using hlim.pow 2
    filter_upwards [(hsq.comp hlog3Top).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (C_all * (4 : ℝ) ^ (2 * α))⁻¹)),
      hlog3Top.eventually_gt_atTop 1] with N hN hl1
    have hxpos : 0 < 𝒜        (3 * (N : ℝ)) := by linarith
    have hrp : ((𝒜        (3 * (N : ℝ))) ^ (η / 2)) ^ 2 = (𝒜        (3 * (N : ℝ))) ^ η := by
      rw [← 𝒲                , ← 𝒸             hxpos.le]; congr 1; push_cast; ring
    rw [𝔨                  , div_pow, hrp, div_lt_iff₀ (𝒻                    hxpos η)] at hN
    have hmul := mul_le_mul_of_nonneg_left hN.le (show 0 ≤ C_all * (4 : ℝ) ^ (2 * α) by positivity)
    have hinv : C_all * (4 : ℝ) ^ (2 * α) * ((C_all * (4 : ℝ) ^ (2 * α))⁻¹ * (𝒜        (3 * (N : ℝ))) ^ η) =
        (𝒜        (3 * (N : ℝ))) ^ η := by
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    linarith
  filter_upwards [hΔ_small, hΔ_lo, hlog_absorb, 𝓅                          (2 ^ 180)] with N hΔ1 hΔlo habs hN
  set Δ : ℝ := (𝒜        ((N / 2 : ℕ) : ℝ)) ^ (-α)
  have hΔ0 : 0 < Δ := 𝒻                    (𝒴            (by
    have : 4 ≤ N / 2 := by have : 2 ^ 10 ≤ N := le_trans (𝓇                    (by decide) (by decide)) hN; omega
    exact_mod_cast (show 1 < N / 2 by omega))) _
  set K₁ := ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set K₂ := ⌊(N : ℝ) ^ (1 / 9 : ℝ)⌋₊
  -- Inject sigma-finset {(n, (d, d')) | n ∈ Ioc (N/2) N, (d, d') ∈ WSet n α} into 6-tuples
  let dom := (Ioc (N / 2) N).sigma (fun n => WSet n α)
  let box := ((Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)) ×ˢ (Icc 1 N ×ˢ Icc 1 N)
  let S₁ := box.filter fun q =>
    let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
    K₁ ≤ k ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
    𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
    ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
  let S₂ := box.filter fun q =>
    let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
    K₂ ≤ a ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
    𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
    ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
  let S₃ := box.filter fun q =>
    let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
    K₂ ≤ b ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
    𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
    ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
  let S₄ := box.filter fun q =>
    let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
    K₂ ≤ u ∧ N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
    𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
    ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ)
  -- Map each (n, (d, d')) ∈ dom to its 6-tuple q = Φ(n, (d, d'))
  let Φ : (Σ n : ℕ, ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) := fun s =>
    if h : ∃ t ∈ s.1.divisors, s.2.1 < t ∧ t < s.2.2 then
      let t := Classical.choose h
      let a := Nat.gcd t s.2.1
      let b := Nat.gcd t s.2.2
      let u := t / (a * b)
      let x := s.2.1 / a
      let y := s.2.2 / b
      let k := s.1 / (a * b * u * x * y)
      (((a, b), (u, x)), (y, k))
    else (((1, 1), (1, 1)), (1, 1))
  have hΦ_spec : ∀ s ∈ dom,
      let q := Φ s
      let a := q.1.1.1; let b := q.1.1.2; let u := q.1.2.1; let x := q.1.2.2; let y := q.2.1; let k := q.2.2
      q ∈ box ∧ s.2.1 = a * x ∧ s.2.2 = b * y ∧ k * (a * b * u * x * y) = s.1 ∧
      N / 2 < k * (a * b * u * x * y) ∧ k * (a * b * u * x * y) ≤ N ∧
      𝒞        (-Δ) * ((b * u : ℕ) : ℝ) < (x : ℝ) ∧ x < b * u ∧
      ((a * u : ℕ) : ℝ) < (y : ℝ) ∧ (y : ℝ) < 𝒞        Δ * ((a * u : ℕ) : ℝ) ∧
      (1 / 3 : ℝ) ^ omegaTrunc s.1 s.2.1 ≤
        9 * ((1 / 3 : ℝ) ^ omegaTrunc k (a * x) *
          (1 / 3 : ℝ) ^ (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y)) ∧
      (q ∈ S₁ ∨ ((q ∈ S₂ ∨ q ∈ S₃ ∨ q ∈ S₄) ∧ omegaTrunc k (a * x) = cardFactors k)) := by
    intro s hs
    obtain ⟨hn, hp⟩ := 𝔃.mp                hs
    obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp hn
    obtain ⟨hp_div, hlt, hcop, hlog_n, hex_t⟩ := mem_filter.mp hp
    have hn0 : 0 < s.1 := by omega
    have hlog_Δ : 𝒜        ((s.2.2 : ℝ) / (s.2.1 : ℝ)) ≤ Δ := by
      refine hlog_n.trans ?_
      have h1 : 𝒜        ((N / 2 : ℕ) : ℝ) ≤ 𝒜        (s.1 : ℝ) :=
        𝒬               (by exact_mod_cast (show 0 < N / 2 by
          have : 2 ^ 10 ≤ N := le_trans (𝓇                    (by decide) (by decide)) hN; omega))
          (by exact_mod_cast hn_lo.le)
      have hpos : 0 < 𝒜        ((N / 2 : ℕ) : ℝ) := 𝒴            (by
        have : 2 ^ 10 ≤ N := le_trans (𝓇                    (by decide) (by decide)) hN
        exact_mod_cast (show 1 < N / 2 by omega))
      exact 𝒰                           hpos h1 (by linarith)
    have hΦ_eq : Φ s =
        let t := Classical.choose hex_t
        let a := Nat.gcd t s.2.1
        let b := Nat.gcd t s.2.2
        let u := t / (a * b)
        let x := s.2.1 / a
        let y := s.2.2 / b
        let k := s.1 / (a * b * u * x * y)
        (((a, b), (u, x)), (y, k)) := dif_pos hex_t
    set t := Classical.choose hex_t
    obtain ⟨ht_div, hdt, htd'⟩ := Classical.choose_spec hex_t
    have hd_dvd : s.2.1 ∣ s.1 := 𝓛                       (mem_product.mp hp_div).1
    have hd'_dvd : s.2.2 ∣ s.1 := 𝓛                       (mem_product.mp hp_div).2
    have ht_dvd : t ∣ s.1 := 𝓛                       ht_div
    obtain ⟨ha0, hb0, hu0, hx0, hy0, hk0, hd_eq, hd'_eq, ht_eq, hk_eq,
      hxlo, hxhi, hylo, hyhi, homega⟩ :=
      divisor_triple_factorization hn0 hd_dvd ht_dvd hd'_dvd hdt htd' hcop hΔ0 hΔ1 hlog_Δ
    set a := Nat.gcd t s.2.1; set b := Nat.gcd t s.2.2; set u := t / (a * b)
    set x := s.2.1 / a; set y := s.2.2 / b; set k := s.1 / (a * b * u * x * y)
    have hleN : a ≤ N ∧ b ≤ N ∧ u ≤ N ∧ x ≤ N ∧ y ≤ N ∧ k ≤ N := by
      have hprod_le : k * (a * b * u * x * y) ≤ N := hk_eq.le.trans hn_hi
      have hprod_pos : 0 < k * (a * b * u * x * y) := by omega
      refine ⟨(𝓗             hprod_pos ⟨k * b * u * x * y, by ring⟩).trans hprod_le,
        (𝓗             hprod_pos ⟨k * a * u * x * y, by ring⟩).trans hprod_le,
        (𝓗             hprod_pos ⟨k * a * b * x * y, by ring⟩).trans hprod_le,
        (𝓗             hprod_pos ⟨k * a * b * u * y, by ring⟩).trans hprod_le,
        (𝓗             hprod_pos ⟨k * a * b * u * x, by ring⟩).trans hprod_le,
        (𝓗             hprod_pos ⟨a * b * u * x * y, by ring⟩).trans hprod_le⟩
    have hbox : Φ s ∈ box := by
      rw [hΦ_eq]
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha0, hleN.1⟩, mem_Icc.mpr ⟨hb0, hleN.2.1⟩⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨hu0, hleN.2.2.1⟩, mem_Icc.mpr ⟨hx0, hleN.2.2.2.1⟩⟩⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨hy0, hleN.2.2.2.2.1⟩, mem_Icc.mpr ⟨hk0, hleN.2.2.2.2.2⟩⟩⟩
    have hpow_bd : (1 / 3 : ℝ) ^ omegaTrunc s.1 s.2.1 ≤
        9 * ((1 / 3 : ℝ) ^ omegaTrunc k (a * x) *
          (1 / 3 : ℝ) ^ (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y)) := by
      have h1 : (1 / 3 : ℝ) ^ (omegaTrunc s.1 s.2.1 + 2) ≤
          (1 / 3 : ℝ) ^ (omegaTrunc k (a * x) + (cardFactors a + cardFactors b + cardFactors u + cardFactors x + cardFactors y)) := by
        rw [← hd_eq]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_add, pow_add] at h1
      have : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
      linarith
    have hcases : Φ s ∈ S₁ ∨ ((Φ s ∈ S₂ ∨ Φ s ∈ S₃ ∨ Φ s ∈ S₄) ∧ omegaTrunc k (a * x) = cardFactors k) := by
      by_cases hkK : K₁ ≤ k
      · left; rw [hΦ_eq]
        exact mem_filter.mpr ⟨hΦ_eq ▸ hbox, hkK, hk_eq.symm ▸ hn_lo, hk_eq.le.trans hn_hi, hxlo, hxhi, hylo, hyhi⟩
      · right; push Not at hkK
        have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
        have hK₁_le : (K₁ : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := 𝓖            (by positivity)
        have hK₂_le : (K₂ : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) := 𝓖            (by positivity)
        have hexp2 : 𝒞        Δ ≤ 2 := by
          have h1 := 𝒾                   (-Δ); rw [𝓔           ] at h1
          have h2 : 𝒞        Δ ≤ (1 - Δ)⁻¹ := (le_inv_comm₀ (by linarith) (𝒿            Δ)).mp (by linarith)
          have h3 : (1 - Δ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          linarith
        have hmem234 : Φ s ∈ S₂ ∨ Φ s ∈ S₃ ∨ Φ s ∈ S₄ := by
          by_contra hnone; push Not at hnone
          have ha_lt : a < K₂ := by
            by_contra h; push Not at h
            exact hnone.1 (hΦ_eq ▸ mem_filter.mpr ⟨hΦ_eq ▸ hbox, h, hk_eq.symm ▸ hn_lo, hk_eq.le.trans hn_hi, hxlo, hxhi, hylo, hyhi⟩)
          have hb_lt : b < K₂ := by
            by_contra h; push Not at h
            exact hnone.2.1 (hΦ_eq ▸ mem_filter.mpr ⟨hΦ_eq ▸ hbox, h, hk_eq.symm ▸ hn_lo, hk_eq.le.trans hn_hi, hxlo, hxhi, hylo, hyhi⟩)
          have hu_lt : u < K₂ := by
            by_contra h; push Not at h
            exact hnone.2.2 (hΦ_eq ▸ mem_filter.mpr ⟨hΦ_eq ▸ hbox, h, hk_eq.symm ▸ hn_lo, hk_eq.le.trans hn_hi, hxlo, hxhi, hylo, hyhi⟩)
          have hprod_lt : (s.1 : ℝ) ≤ 2 * (N : ℝ) ^ (65 / 72 : ℝ) := by
            have hk_r : (k : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := (by exact_mod_cast hkK.le : (k : ℝ) ≤ (K₁ : ℝ)).trans hK₁_le
            have ha_r : (a : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) := (by exact_mod_cast ha_lt.le : (a : ℝ) ≤ (K₂ : ℝ)).trans hK₂_le
            have hb_r : (b : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) := (by exact_mod_cast hb_lt.le : (b : ℝ) ≤ (K₂ : ℝ)).trans hK₂_le
            have hu_r : (u : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) := (by exact_mod_cast hu_lt.le : (u : ℝ) ≤ (K₂ : ℝ)).trans hK₂_le
            have hx_r : (x : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ) :=
              (by exact_mod_cast hxhi.le : (x : ℝ) ≤ (b : ℝ) * (u : ℝ)).trans (mul_le_mul hb_r hu_r (by positivity) (by positivity))
            have hy_r : (y : ℝ) ≤ 2 * ((N : ℝ) ^ (1 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ)) := by
              have h1 : (y : ℝ) ≤ 2 * ((a : ℝ) * (u : ℝ)) := by push_cast at hyhi; nlinarith [show (0 : ℝ) ≤ (a : ℝ) * (u : ℝ) by positivity]
              have h2 := mul_le_mul ha_r hu_r (by positivity) (by positivity)
              linarith
            have hseq : (s.1 : ℝ) = (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) := by
              rw [← hk_eq]; push_cast; ring
            rw [hseq]
            have hmul1 : (k : ℝ) * (a : ℝ) * (b : ℝ) * (u : ℝ) * (x : ℝ) * (y : ℝ) ≤
                2 * ((N : ℝ) ^ (1 / 8 : ℝ) * ((N : ℝ) ^ (1 / 9 : ℝ)) ^ 7) := by
              have h1 := mul_le_mul hk_r ha_r (by positivity) (by positivity)
              have h2 := mul_le_mul h1 hb_r (by positivity) (by positivity)
              have h3 := mul_le_mul h2 hu_r (by positivity) (by positivity)
              have h4 := mul_le_mul h3 hx_r (by positivity) (by positivity)
              have h5 := mul_le_mul h4 hy_r (by positivity) (by positivity)
              linarith [show (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ) *
                ((N : ℝ) ^ (1 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ)) * (2 * ((N : ℝ) ^ (1 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ))) =
                2 * ((N : ℝ) ^ (1 / 8 : ℝ) * ((N : ℝ) ^ (1 / 9 : ℝ)) ^ 7) by ring]
            refine hmul1.trans_eq ?_
            congr 1
            rw [← 𝒲                 ((N : ℝ) ^ (1 / 9 : ℝ)) 7, ← 𝒸             (𝒳               N),
              ← 𝒷             (by linarith [show (0 : ℝ) < (2 : ℝ) ^ 180 by positivity])]
            congr 1; norm_num
          have hN_big : 2 * (N : ℝ) ^ (65 / 72 : ℝ) < (N : ℝ) / 2 := by
            have hN7 : (4 : ℝ) < (N : ℝ) ^ (7 / 72 : ℝ) := by
              have h1 : (2 : ℝ) ^ 17 < ((2 : ℝ) ^ 180) ^ (7 / 72 : ℝ) := by
                rw [← 𝒲                 (2 : ℝ) 17, ← 𝒲                 (2 : ℝ) 180, ← 𝒸             (by norm_num)]
                exact 𝖄                                (by norm_num) (by norm_num)
              have h2 : ((2 : ℝ) ^ 180) ^ (7 / 72 : ℝ) ≤ (N : ℝ) ^ (7 / 72 : ℝ) :=
                𝒶                 (by positivity) hN1 (by norm_num)
              linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 17 by norm_num]
            have hadd : (N : ℝ) ^ (65 / 72 : ℝ) * (N : ℝ) ^ (7 / 72 : ℝ) = (N : ℝ) := by
              rw [← 𝒷             (by linarith [show (0 : ℝ) < (2 : ℝ) ^ 180 by positivity])]; norm_num
            nlinarith [𝒻                    (show (0 : ℝ) < N by linarith [show (0 : ℝ) < (2 : ℝ) ^ 180 by positivity]) (65 / 72 : ℝ)]
          have hs_gt : (N : ℝ) / 2 < (s.1 : ℝ) := by
            have : N < 2 * s.1 := by omega
            have : (N : ℝ) < 2 * (s.1 : ℝ) := by exact_mod_cast this
            linarith
          linarith
        have hk_le_ax : k ≤ a * x := by
          by_contra hgt; push Not at hgt
          have hd_le : a * x ≤ K₁ := by omega
          have hprod_le : (s.1 : ℝ) ≤ 8 * (N : ℝ) ^ (3 / 4 : ℝ) := by
            have hd_r : (s.2.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
              rw [hd_eq]; exact (by exact_mod_cast hd_le : ((a * x : ℕ) : ℝ) ≤ (K₁ : ℝ)).trans hK₁_le
            have hd'_r : (s.2.2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
              have hs21 : 0 < s.2.1 := by rw [hd_eq]; exact 𝓘           ha0 hx0
              have hs22 : 0 < s.2.2 := by rw [hd'_eq]; exact 𝓘           hb0 hy0
              have h1 : (s.2.2 : ℝ) ≤ 𝒞        Δ * (s.2.1 : ℝ) := by
                have := 𝓚.mpr               hlog_Δ
                rw [𝓭            (div_pos (by exact_mod_cast hs22) (by exact_mod_cast hs21)),
                  div_le_iff₀ (by exact_mod_cast hs21)] at this
                linarith
              nlinarith [show (0 : ℝ) ≤ (s.2.1 : ℝ) by positivity]
            have hu_r : (u : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
              have : u ≤ t := by rw [ht_eq]; exact 𝓢                      u (𝓘           ha0 hb0)
              have : (u : ℝ) ≤ (s.2.2 : ℝ) := by exact_mod_cast (this.trans htd'.le)
              linarith
            have hk_r : (k : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := (by exact_mod_cast hkK.le : (k : ℝ) ≤ (K₁ : ℝ)).trans hK₁_le
            have hseq : (s.1 : ℝ) = (k : ℝ) * (s.2.1 : ℝ) * (s.2.2 : ℝ) * (u : ℝ) := by
              rw [← hk_eq, hd_eq, hd'_eq]; push_cast; ring
            rw [hseq]
            have h1 := mul_le_mul hk_r hd_r (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hd'_r (by positivity) (by positivity)
            have h3 := mul_le_mul h2 hu_r (by positivity) (by positivity)
            have h4 : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) * (2 * (N : ℝ) ^ (1 / 8 : ℝ)) * (2 * (N : ℝ) ^ (1 / 8 : ℝ)) =
                4 * ((N : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := by ring
            rw [h4, ← 𝒲                 ((N : ℝ) ^ (1 / 8 : ℝ)) 4, ← 𝒸             (𝒳               N)] at h3
            norm_num at h3
            have h5 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
              𝒱                                (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num]) (by norm_num)
            linarith
          have hN_big : 8 * (N : ℝ) ^ (3 / 4 : ℝ) < (N : ℝ) / 2 := by
            have hN4 : (16 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := by
              have h1 : (2 : ℝ) ^ 45 = ((2 : ℝ) ^ 180) ^ (1 / 4 : ℝ) := by
                rw [← 𝒲                , ← 𝒲                , ← 𝒸             (by norm_num)]; norm_num
              have h2 : ((2 : ℝ) ^ 180) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
                𝒶                 (by positivity) hN1 (by norm_num)
              linarith [show (16 : ℝ) < (2 : ℝ) ^ 45 by norm_num]
            have hadd : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
              rw [← 𝒷             (by linarith [show (0 : ℝ) < (2 : ℝ) ^ 180 by positivity])]; norm_num
            nlinarith [𝒻                    (show (0 : ℝ) < N by linarith [show (0 : ℝ) < (2 : ℝ) ^ 180 by positivity]) (3 / 4 : ℝ)]
          have hs_gt : (N : ℝ) / 2 < (s.1 : ℝ) := by
            have : N < 2 * s.1 := by omega
            have : (N : ℝ) < 2 * (s.1 : ℝ) := by exact_mod_cast this
            linarith
          linarith
        exact ⟨hmem234, omegaTrunc_eq_cardFactors_of_le hk0.ne' hk_le_ax⟩
    rw [hΦ_eq] at hbox hcases ⊢
    exact ⟨hbox, hd_eq, hd'_eq, hk_eq, hk_eq.symm ▸ hn_lo, hk_eq.le.trans hn_hi,
      hxlo, hxhi, hylo, hyhi, hpow_bd, hcases⟩
  have hΦ_inj : Set.InjOn Φ dom := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := hΦ_spec s₁ hs₁
    have h2 := hΦ_spec s₂ hs₂
    have hn_eq : s₁.1 = s₂.1 := by rw [← h1.2.2.2.1, ← h2.2.2.2.1, heq]
    have hd_eq : s₁.2.1 = s₂.2.1 := by rw [h1.2.1, h2.2.1, heq]
    have hd'_eq : s₁.2.2 = s₂.2.2 := by rw [h1.2.2.1, h2.2.2.1, heq]
    cases s₁; cases s₂; dsimp at hn_eq hd_eq hd'_eq; subst hn_eq
    congr 1; exact Prod.ext hd_eq hd'_eq
  -- Sum over dom ≤ 9 * (S₁_sum + S₂_sum + S₃_sum + S₄_sum)
  have hN1 : (2 : ℝ) ^ 180 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog3N_pos : 0 < 𝒜        (3 * (N : ℝ)) := 𝒴            (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num])
  have hsum_dom : ∑ n ∈ Ioc (N / 2) N, ∑ p ∈ WSet n α,
        (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 ≤
      9 * ((∑ q ∈ S₁, (1 / 3 : ℝ) ^ omegaTrunc q.2.2 (q.1.1.1 * q.1.2.2) *
          (1 / 3 : ℝ) ^ (cardFactors q.1.1.1 + cardFactors q.1.1.2 + cardFactors q.1.2.1 +
            cardFactors q.1.2.2 + cardFactors q.2.1) *
          (𝒜        (3 * ((q.1.1.1 * q.1.2.2 : ℕ) : ℝ))) ^ 𝒜        3) +
        (∑ q ∈ S₂, (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
            cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
          (𝒜        (3 * (N : ℝ))) ^ 𝒜        3) +
        (∑ q ∈ S₃, (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
            cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
          (𝒜        (3 * (N : ℝ))) ^ 𝒜        3) +
        (∑ q ∈ S₄, (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
            cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
          (𝒜        (3 * (N : ℝ))) ^ 𝒜        3)) := by
    have hsig : ∑ n ∈ Ioc (N / 2) N, ∑ p ∈ WSet n α,
          (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 =
        ∑ s ∈ dom, (1 / 3 : ℝ) ^ omegaTrunc s.1 s.2.1 * (𝒜        (3 * (s.2.1 : ℝ))) ^ 𝒜        3 :=
      𝕚                 (Ioc (N / 2) N) (fun n => WSet n α)
        (fun n p => (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3)
    rw [hsig]
    let f1 : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → ℝ := fun q =>
      (1 / 3 : ℝ) ^ omegaTrunc q.2.2 (q.1.1.1 * q.1.2.2) *
      (1 / 3 : ℝ) ^ (cardFactors q.1.1.1 + cardFactors q.1.1.2 + cardFactors q.1.2.1 +
        cardFactors q.1.2.2 + cardFactors q.2.1) *
      (𝒜        (3 * ((q.1.1.1 * q.1.2.2 : ℕ) : ℝ))) ^ 𝒜        3
    let f2 : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → ℝ := fun q =>
      (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
        cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
      (𝒜        (3 * (N : ℝ))) ^ 𝒜        3
    have hpt : ∀ s ∈ dom,
        (1 / 3 : ℝ) ^ omegaTrunc s.1 s.2.1 * (𝒜        (3 * (s.2.1 : ℝ))) ^ 𝒜        3 ≤
        9 * ((if Φ s ∈ S₁ then f1 (Φ s) else 0) + (if Φ s ∈ S₂ then f2 (Φ s) else 0) +
          (if Φ s ∈ S₃ then f2 (Φ s) else 0) + (if Φ s ∈ S₄ then f2 (Φ s) else 0)) := by
      intro s hs
      have hsp := hΦ_spec s hs
      have hf1_nn : 0 ≤ f1 (Φ s) := by
        dsimp [f1]
        have : 1 ≤ (Φ s).1.1.1 * (Φ s).1.2.2 := by
          have := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hsp.1).1).1).1
          have := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hsp.1).1).2).2
          nlinarith
        have : 0 ≤ 𝒜        (3 * (((Φ s).1.1.1 * (Φ s).1.2.2 : ℕ) : ℝ)) :=
          𝒦               (by exact_mod_cast (show 1 ≤ 3 * ((Φ s).1.1.1 * (Φ s).1.2.2) by omega))
        positivity
      have hf2_nn : 0 ≤ f2 (Φ s) := by dsimp [f2]; positivity
      have hbd1 : (1 / 3 : ℝ) ^ omegaTrunc s.1 s.2.1 * (𝒜        (3 * (s.2.1 : ℝ))) ^ 𝒜        3 ≤ 9 * f1 (Φ s) := by
        have h1 := hsp.2.2.2.2.2.2.2.2.2.2.1
        have h2 : 𝒜        (3 * (s.2.1 : ℝ)) = 𝒜        (3 * (((Φ s).1.1.1 * (Φ s).1.2.2 : ℕ) : ℝ)) := by
          rw [hsp.2.1]
        dsimp [f1]; rw [← h2]
        have hlog_nn : 0 ≤ 𝒜        (3 * (s.2.1 : ℝ)) := by
          have h1' : 1 ≤ s.2.1 := by
            have := hsp.2.1
            have := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hsp.1).1).1).1
            have := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hsp.1).1).2).2
            nlinarith
          exact 𝒦               (by exact_mod_cast (show 1 ≤ 3 * s.2.1 by omega))
        have := mul_le_mul_of_nonneg_right h1 (𝒹                hlog_nn (𝒜        3))
        linarith
      rcases hsp.2.2.2.2.2.2.2.2.2.2.2 with hS1 | ⟨hS234, hom⟩
      · rw [if_pos hS1]
        have h02 : 0 ≤ (if Φ s ∈ S₂ then f2 (Φ s) else 0) := by split_ifs <;> linarith
        have h03 : 0 ≤ (if Φ s ∈ S₃ then f2 (Φ s) else 0) := by split_ifs <;> linarith
        have h04 : 0 ≤ (if Φ s ∈ S₄ then f2 (Φ s) else 0) := by split_ifs <;> linarith
        linarith
      · have hf1_le_f2 : f1 (Φ s) ≤ f2 (Φ s) := by
          dsimp [f1, f2]; rw [hom]
          have hpow : (1 / 3 : ℝ) ^ cardFactors (Φ s).2.2 *
              (1 / 3 : ℝ) ^ (cardFactors (Φ s).1.1.1 + cardFactors (Φ s).1.1.2 +
                cardFactors (Φ s).1.2.1 + cardFactors (Φ s).1.2.2 + cardFactors (Φ s).2.1) =
              (1 / 3 : ℝ) ^ (cardFactors (Φ s).2.2 + cardFactors (Φ s).1.1.1 + cardFactors (Φ s).1.1.2 +
                cardFactors (Φ s).1.2.1 + cardFactors (Φ s).1.2.2 + cardFactors (Φ s).2.1) := by
            rw [← pow_add]; congr 1; ring
          rw [hpow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hax_le_N : (Φ s).1.1.1 * (Φ s).1.2.2 ≤ N := by
            rw [← hsp.2.1]
            have h1 := (mem_Ioc.mp (𝔃.mp                hs).1).2
            have h2 := 𝓗             (by have := (mem_Ioc.mp (𝔃.mp                hs).1).1; omega)
              (𝓛                       (mem_product.mp (mem_filter.mp (𝔃.mp                hs).2).1).1)
            exact h2.trans h1
          have hax_pos : 1 ≤ (Φ s).1.1.1 * (Φ s).1.2.2 := by
            have := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hsp.1).1).1).1
            have := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hsp.1).1).2).2
            nlinarith
          exact 𝒶                 (𝒦               (by exact_mod_cast (show 1 ≤ 3 * ((Φ s).1.1.1 * (Φ s).1.2.2) by omega)))
            (𝒬               (by positivity) (by exact_mod_cast 𝓀                   3 hax_le_N))
            (𝒦               (by norm_num))
        have h01 : 0 ≤ (if Φ s ∈ S₁ then f1 (Φ s) else 0) := by split_ifs <;> linarith
        have h02 : 0 ≤ (if Φ s ∈ S₂ then f2 (Φ s) else 0) := by split_ifs <;> linarith
        have h03 : 0 ≤ (if Φ s ∈ S₃ then f2 (Φ s) else 0) := by split_ifs <;> linarith
        have h04 : 0 ≤ (if Φ s ∈ S₄ then f2 (Φ s) else 0) := by split_ifs <;> linarith
        rcases hS234 with h2 | h3 | h4
        · rw [if_pos h2]; linarith
        · rw [if_pos h3]; linarith
        · rw [if_pos h4]; linarith
    have hinj_sum : ∀ (T : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))) (g : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → ℝ),
        (∀ q ∈ T, 0 ≤ g q) →
        ∑ s ∈ dom, (if Φ s ∈ T then g (Φ s) else 0) ≤ ∑ q ∈ T, g q := by
      intro T g hg
      rw [← 𝒽                ]
      have h1 : ∑ s ∈ dom.filter (fun s => Φ s ∈ T), g (Φ s) =
          ∑ q ∈ (dom.filter (fun s => Φ s ∈ T)).image Φ, g q :=
        (𝔹                fun s₁ hs₁ s₂ hs₂ h => hΦ_inj (mem_filter.mp hs₁).1 (mem_filter.mp hs₂).1 h).symm
      rw [h1]
      refine 𝒩                                     (fun q hq => ?_) (fun q hq _ => hg q hq)
      obtain ⟨s, hs, rfl⟩ := 𝔾.mp                hq
      exact (mem_filter.mp hs).2
    calc ∑ s ∈ dom, (1 / 3 : ℝ) ^ omegaTrunc s.1 s.2.1 * (𝒜        (3 * (s.2.1 : ℝ))) ^ 𝒜        3
        ≤ ∑ s ∈ dom, 9 * ((if Φ s ∈ S₁ then f1 (Φ s) else 0) + (if Φ s ∈ S₂ then f2 (Φ s) else 0) +
            (if Φ s ∈ S₃ then f2 (Φ s) else 0) + (if Φ s ∈ S₄ then f2 (Φ s) else 0)) := 𝒢                 hpt
      _ = 9 * ((∑ s ∈ dom, if Φ s ∈ S₁ then f1 (Φ s) else 0) +
               (∑ s ∈ dom, if Φ s ∈ S₂ then f2 (Φ s) else 0) +
               (∑ s ∈ dom, if Φ s ∈ S₃ then f2 (Φ s) else 0) +
               (∑ s ∈ dom, if Φ s ∈ S₄ then f2 (Φ s) else 0)) := by
          rw [← 𝒯             , 𝓋                     , 𝓋                     , 𝓋                     ]
      _ ≤ 9 * ((∑ q ∈ S₁, f1 q) + (∑ q ∈ S₂, f2 q) + (∑ q ∈ S₃, f2 q) + (∑ q ∈ S₄, f2 q)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) (by norm_num)
          · exact hinj_sum S₁ f1 fun q hq => by
              dsimp [f1]
              have hbox := (mem_filter.mp hq).1
              have : 1 ≤ q.1.1.1 * q.1.2.2 := by
                have := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hbox).1).1).1
                have := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hbox).1).2).2
                nlinarith
              have : 0 ≤ 𝒜        (3 * ((q.1.1.1 * q.1.2.2 : ℕ) : ℝ)) :=
                𝒦               (by exact_mod_cast (show 1 ≤ 3 * (q.1.1.1 * q.1.2.2) by omega))
              positivity
          · exact hinj_sum S₂ f2 fun _ _ => by dsimp [f2]; positivity
          · exact hinj_sum S₃ f2 fun _ _ => by dsimp [f2]; positivity
          · exact hinj_sum S₄ f2 fun _ _ => by dsimp [f2]; positivity
  -- Apply the 4 case bounds and absorb constants into (log(3N))^η
  have hb1 := hc1 N Δ (le_trans (by decide : 10000 ≤ 2 ^ 180) hN) hΔ0 hΔ1
  have hb2 := hc2 N Δ hN hΔlo hΔ1
  have hb3 := hc3 N Δ hN hΔlo hΔ1
  have hb4 := hc4 N Δ hN hΔlo hΔ1
  have hlog24_ge1 : (1 : ℝ) ≤ 𝒜        (24 / Δ ^ 2) + 1 := by
    have : 0 ≤ 𝒜        (24 / Δ ^ 2) := 𝒦               (by rw [one_le_div (by positivity)]; nlinarith)
    linarith
  have hlog24_sq : 𝒜        (24 / Δ ^ 2) + 1 ≤ (𝒜        (24 / Δ ^ 2) + 1) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (𝒜        (24 / Δ ^ 2) + 1) ^ 2 := by nlinarith
  have hcomb : 9 * ((∑ q ∈ S₁, (1 / 3 : ℝ) ^ omegaTrunc q.2.2 (q.1.1.1 * q.1.2.2) *
          (1 / 3 : ℝ) ^ (cardFactors q.1.1.1 + cardFactors q.1.1.2 + cardFactors q.1.2.1 +
            cardFactors q.1.2.2 + cardFactors q.2.1) *
          (𝒜        (3 * ((q.1.1.1 * q.1.2.2 : ℕ) : ℝ))) ^ 𝒜        3) +
        (∑ q ∈ S₂, (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
            cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
          (𝒜        (3 * (N : ℝ))) ^ 𝒜        3) +
        (∑ q ∈ S₃, (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
            cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
          (𝒜        (3 * (N : ℝ))) ^ 𝒜        3) +
        (∑ q ∈ S₄, (1 / 3 : ℝ) ^ (cardFactors q.2.2 + cardFactors q.1.1.1 + cardFactors q.1.1.2 +
            cardFactors q.1.2.1 + cardFactors q.1.2.2 + cardFactors q.2.1) *
          (𝒜        (3 * (N : ℝ))) ^ 𝒜        3)) ≤
      C_all * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 *
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by
    have hnn : 0 ≤ (N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by positivity
    have hb2' : _ ≤ C₂ * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 *
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) :=
      hb2.trans (by
        calc C₂ * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)
            = C₂ * (𝒜        (24 / Δ ^ 2) + 1) * ((N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) := by ring
          _ ≤ C₂ * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 * ((N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog24_sq hC₂.le) hnn
          _ = _ := by ring)
    have hb3' : _ ≤ C₃ * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 *
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) :=
      hb3.trans (by
        calc C₃ * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)
            = C₃ * (𝒜        (24 / Δ ^ 2) + 1) * ((N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) := by ring
          _ ≤ C₃ * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 * ((N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog24_sq hC₃.le) hnn
          _ = _ := by ring)
    have hb4' : _ ≤ C₄ * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 *
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) :=
      hb4.trans (by
        calc C₄ * (N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)
            = C₄ * 1 * ((N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) := by ring
          _ ≤ C₄ * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 * ((N : ℝ) * Δ ^ 2 * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_sq hC₄.le) hnn
          _ = _ := by ring)
    dsimp [C_all]; linarith
  -- Compare Δ with (log(3N))^(-α)
  have hlogN2 : 𝒜        (3 * (N : ℝ)) / 4 ≤ 𝒜        ((N / 2 : ℕ) : ℝ) := by
    have h1 : 3 * (N : ℝ) ≤ ((N / 2 : ℕ) : ℝ) ^ 4 := by
      have hN2 : 2 ^ 170 ≤ N / 2 := by
        have : 2 ^ 180 ≤ N := hN
        have : 2 ^ 171 ≤ 2 ^ 180 := 𝓇                    (by decide) (by decide)
        omega
      have : 3 * N ≤ (N / 2) ^ 4 := by
        have : N ≤ 3 * (N / 2) := by omega
        have hsq : 9 ≤ (N / 2) ^ 3 := by
          have : 9 ≤ 2 ^ 170 := by decide
          calc 9 ≤ N / 2 := le_trans this hN2
            _ ≤ (N / 2) ^ 3 := 𝕍               (by decide) _
        nlinarith
      exact_mod_cast this
    have h2 := 𝒬               (by positivity) h1
    rw [𝓌           ] at h2; push_cast at h2; linarith
  have hΔ_ub : Δ ≤ (4 : ℝ) ^ α * (𝒜        (3 * (N : ℝ))) ^ (-α) := by
    dsimp [Δ]
    have h1 : (𝒜        ((N / 2 : ℕ) : ℝ)) ^ (-α) ≤ (𝒜        (3 * (N : ℝ)) / 4) ^ (-α) :=
      𝒰                           (div_pos hlog3N_pos (by norm_num)) hlogN2 (by linarith)
    have heq : (𝒜        (3 * (N : ℝ)) / 4) ^ (-α) = (4 : ℝ) ^ α * (𝒜        (3 * (N : ℝ))) ^ (-α) := by
      rw [𝓡             hlog3N_pos.le (by norm_num),
        show (4 : ℝ) ^ (-α) = ((4 : ℝ) ^ α)⁻¹ from 𝓰             (by norm_num) _,
        div_inv_eq_mul, mul_comm]
    exact h1.trans_eq heq
  have hΔ2_ub : Δ ^ 2 ≤ (4 : ℝ) ^ (2 * α) * (𝒜        (3 * (N : ℝ))) ^ (-2 * α) := by
    calc Δ ^ 2 ≤ ((4 : ℝ) ^ α * (𝒜        (3 * (N : ℝ))) ^ (-α)) ^ 2 :=
          pow_le_pow_left₀ hΔ0.le hΔ_ub 2
      _ = ((4 : ℝ) ^ α) ^ 2 * ((𝒜        (3 * (N : ℝ))) ^ (-α)) ^ 2 := mul_pow ..
      _ = (4 : ℝ) ^ (2 * α) * (𝒜        (3 * (N : ℝ))) ^ (-2 * α) := by
          rw [← 𝒲                 ((4 : ℝ) ^ α) 2, ← 𝒸             (by norm_num),
            ← 𝒲                 ((𝒜        (3 * (N : ℝ))) ^ (-α)) 2, ← 𝒸             hlog3N_pos.le]
          push_cast; ring_nf
  have hΔ_lb : (𝒜        (3 * (N : ℝ))) ^ (-α) ≤ Δ := by
    dsimp [Δ]
    have h1 : 𝒜        ((N / 2 : ℕ) : ℝ) ≤ 𝒜        (3 * (N : ℝ)) :=
      𝒬               (by exact_mod_cast (show 0 < N / 2 by
        have : 2 ^ 10 ≤ N := le_trans (𝓇                    (by decide) (by decide)) hN; omega))
        (by exact_mod_cast (show N / 2 ≤ 3 * N by omega))
    exact 𝒰                           (𝒴            (by
      have : 2 ^ 10 ≤ N := le_trans (𝓇                    (by decide) (by decide)) hN
      exact_mod_cast (show 1 < N / 2 by omega))) h1 (by linarith)
  have hlog24_ub : 𝒜        (24 / Δ ^ 2) + 1 ≤ 𝒜        (24 * (𝒜        (3 * (N : ℝ))) ^ (2 * α)) + 1 := by
    gcongr
    have h1 : (𝒜        (3 * (N : ℝ))) ^ (-2 * α) ≤ Δ ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) hΔ_lb 2
      rwa [← 𝒲                , ← 𝒸             hlog3N_pos.le,
        show -α * ((2 : ℕ) : ℝ) = -2 * α by push_cast; ring] at h2
    rw [div_le_iff₀ (by positivity)]
    have hinv : (𝒜        (3 * (N : ℝ))) ^ (2 * α) * (𝒜        (3 * (N : ℝ))) ^ (-2 * α) = 1 := by
      rw [← 𝒷             hlog3N_pos]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 24 * (𝒜        (3 * (N : ℝ))) ^ (2 * α) by positivity)]
  calc ∑ n ∈ Ioc (N / 2) N, ∑ p ∈ WSet n α,
          (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3
      ≤ C_all * (N : ℝ) * Δ ^ 2 * (𝒜        (24 / Δ ^ 2) + 1) ^ 2 *
          (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := hsum_dom.trans hcomb
    _ ≤ C_all * (N : ℝ) * ((4 : ℝ) ^ (2 * α) * (𝒜        (3 * (N : ℝ))) ^ (-2 * α)) *
          (𝒜        (24 * (𝒜        (3 * (N : ℝ))) ^ (2 * α)) + 1) ^ 2 *
          (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η) := by gcongr
    _ = (C_all * (4 : ℝ) ^ (2 * α) * (𝒜        (24 * (𝒜        (3 * (N : ℝ))) ^ (2 * α)) + 1) ^ 2) *
          ((N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-2 * α) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) := by ring
    _ ≤ (𝒜        (3 * (N : ℝ))) ^ η *
          ((N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-2 * α) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) :=
          mul_le_mul_of_nonneg_right habs (by positivity)
    _ = (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + 7 * η) := by
          rw [show (𝒜        (3 * (N : ℝ))) ^ η *
              ((N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (-2 * α) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) =
            (N : ℝ) * ((𝒜        (3 * (N : ℝ))) ^ η * (𝒜        (3 * (N : ℝ))) ^ (-2 * α) *
              (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 + 6 * η)) by ring,
            ← 𝒷             hlog3N_pos, ← 𝒷             hlog3N_pos]
          congr 2; ring

/-- Markov on a dyadic block `Ioc (N / 2) N`: bad count is `≤ ε * N`. -/
private lemma bad_W_dyadic_bound (α δ ε : ℝ) (hα0 : 0 < α) (hα1 : α < (𝒜        3 - 1) / 2)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((Ioc (N / 2) N).filter fun n =>
        ¬ ((WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)).card : ℝ) ≤ ε * N := by
  set η : ℝ := min (δ / 20) (1 / 24)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη12 : η < 1 / 12 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηδ : 10 * η ≤ δ / 2 := by have := min_le_left (δ / 20) (1 / 24); linarith
  obtain ⟨M₀, hgood⟩ := uniform_omega_good η (ε / 2) hη (by positivity)
  have hlog3Top : Tendsto (fun N : ℕ => 𝒜        (3 * (N : ℝ))) atTop atTop :=
    𝓈.comp                      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hthresh : ∀ᶠ N : ℕ in atTop,
      (3 : ℝ) ^ M₀ * (4 : ℝ) ^ (|𝒜        3 - 1 - 2 * α + δ|) / (ε / 2) ≤
        (𝒜        (3 * (N : ℝ))) ^ (δ / 4) := by
    have h1 : Tendsto (fun N : ℕ => (𝒜        (3 * (N : ℝ))) ^ (δ / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp hlog3Top
    exact h1.eventually_ge_atTop _
  filter_upwards [hgood, weighted_W_sum_bound α η hα0 hα1 hη hη12, hthresh,
    𝓅                          (2 ^ 20)] with N ⟨E, hE_card, hE_good⟩ hWsum hthr hN
  set Bad := (Ioc (N / 2) N).filter fun n =>
    ¬ ((WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)
  have hBad_sub : Bad ⊆ E ∪ (Bad \ E) := fun n hn => by
    by_cases h : n ∈ E
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn, h⟩)
  have hlog3N_pos : 0 < 𝒜        (3 * (N : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * N by omega))
  -- For every n ∈ Bad \ E, the weighted sum over WSet n α is large
  have hlow : ∀ n ∈ Bad \ E,
      (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + δ - η * 𝒜        3) /
          ((3 : ℝ) ^ M₀ * (4 : ℝ) ^ (|𝒜        3 - 1 - 2 * α + δ|)) ≤
        ∑ p ∈ WSet n α, (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 := by
    intro n hn
    obtain ⟨hnBad, hnE⟩ := mem_sdiff.mp hn
    obtain ⟨hnIoc, hWgt⟩ := mem_filter.mp hnBad
    push Not at hWgt
    have hnIoc0 : n ∈ Ioc 0 N := mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hnIoc).1; omega, (mem_Ioc.mp hnIoc).2⟩
    have hterm : ∀ p ∈ WSet n α,
        1 / ((3 : ℝ) ^ M₀ * (𝒜        (3 * (N : ℝ))) ^ (η * 𝒜        3)) ≤
          (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 := by
      intro p hp
      have hp1_dvd := 𝓛                       (mem_product.mp (mem_filter.mp hp).1).1
      have hp1_pos : 1 ≤ p.1 := 𝔉                     hp1_dvd (mem_Ioc.mp hnIoc0).1
      have hp1_le : p.1 ≤ N := (𝓗             (mem_Ioc.mp hnIoc0).1 hp1_dvd).trans (mem_Ioc.mp hnIoc0).2
      have hom := hE_good n hnIoc0 hnE p.1 (mem_Icc.mpr ⟨hp1_pos, hp1_le⟩)
      have hlog3p_pos : 0 < 𝒜        (3 * (p.1 : ℝ)) := 𝒴            (by exact_mod_cast (show 1 < 3 * p.1 by omega))
      have hlog3_pos : 0 < 𝒜        3 := 𝒴            (by norm_num)
      have h1 : (1 / 3 : ℝ) ^ (omegaTrunc n p.1 : ℝ) = 𝒞        (-(omegaTrunc n p.1 : ℝ) * 𝒜        3) := by
        rw [𝓉                    (by norm_num), 𝔇            one_ne_zero (by norm_num), 𝕓           , zero_sub]
        ring_nf
      have h2 : (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 = 𝒞        (𝒜        (𝒜        (3 * (p.1 : ℝ))) * 𝒜        3) :=
        𝓉                    hlog3p_pos _
      have h3 : ((3 : ℝ) ^ M₀ * (𝒜        (3 * (N : ℝ))) ^ (η * 𝒜        3))⁻¹ =
          𝒞        (-((M₀ : ℝ) + η * 𝒜        (𝒜        (3 * (N : ℝ)))) * 𝒜        3) := by
        rw [mul_inv, ← 𝒲                 (3 : ℝ) M₀, 𝓉                    (by norm_num),
          𝓉                    hlog3N_pos, ← 𝓔           , ← 𝓔           , ← 𝓮           ]
        congr 1; ring
      rw [← 𝒲                 (1 / 3 : ℝ) (omegaTrunc n p.1), h1, h2, ← 𝓮           , one_div, h3]
      apply 𝓚.mpr              
      nlinarith
    have hsum_ge : ((WSet n α).card : ℝ) / ((3 : ℝ) ^ M₀ * (𝒜        (3 * (N : ℝ))) ^ (η * 𝒜        3)) ≤
        ∑ p ∈ WSet n α, (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 := by
      calc _ = ∑ _p ∈ WSet n α, 1 / ((3 : ℝ) ^ M₀ * (𝒜        (3 * (N : ℝ))) ^ (η * 𝒜        3)) := by
            rw [𝓩               , nsmul_eq_mul, mul_one_div]
        _ ≤ _ := 𝒢                 hterm
    -- Compare (log n)^β with (log(3N))^β / 4^|β|
    set β : ℝ := 𝒜        3 - 1 - 2 * α + δ
    have hlogn_lo : 𝒜        (3 * (N : ℝ)) / 4 ≤ 𝒜        (n : ℝ) := by
      have h1 : 3 * (N : ℝ) ≤ (n : ℝ) ^ 4 := by
        have hn_ge : N / 2 < n := (mem_Ioc.mp hnIoc).1
        have : 3 * N ≤ n ^ 4 := by
          have hN2n : N ≤ 2 * n := by omega
          have : 2 ^ 19 ≤ n := by omega
          have : 9 ≤ n ^ 3 := by
            calc 9 ≤ 2 ^ 19 := by decide
              _ ≤ n := this
              _ ≤ n ^ 3 := 𝕍               (by decide) n
          nlinarith
        exact_mod_cast this
      have h2 := 𝒬               (by positivity) h1
      rw [𝓌           ] at h2; push_cast at h2; linarith
    have hlogn_hi : 𝒜        (n : ℝ) ≤ 𝒜        (3 * (N : ℝ)) :=
      𝒬               (by exact_mod_cast (mem_Ioc.mp hnIoc0).1) (by exact_mod_cast (show n ≤ 3 * N by have := (mem_Ioc.mp hnIoc).2; omega))
    have hlogn_rpow : (𝒜        (3 * (N : ℝ))) ^ β / (4 : ℝ) ^ |β| ≤ (𝒜        (n : ℝ)) ^ β := by
      by_cases hβ0 : 0 ≤ β
      · rw [abs_of_nonneg hβ0]
        calc (𝒜        (3 * (N : ℝ))) ^ β / (4 : ℝ) ^ β
            = (𝒜        (3 * (N : ℝ)) / 4) ^ β := (𝓡             hlog3N_pos.le (by norm_num : (0 : ℝ) ≤ 4) β).symm
          _ ≤ (𝒜        (n : ℝ)) ^ β := 𝒶                 (by positivity) hlogn_lo hβ0
      · push Not at hβ0
        have h1 : (𝒜        (3 * (N : ℝ))) ^ β ≤ (𝒜        (n : ℝ)) ^ β :=
          𝒰                           (𝒴            (by exact_mod_cast (show 1 < n by have := (mem_Ioc.mp hnIoc).1; omega))) hlogn_hi hβ0.le
        have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ |β| := 𝔛                (by norm_num) (abs_nonneg β)
        exact (div_le_self (by positivity) h4ge1).trans h1
    have hdiv_eq : ((𝒜        (3 * (N : ℝ))) ^ β / (4 : ℝ) ^ |β|) /
        ((3 : ℝ) ^ M₀ * (𝒜        (3 * (N : ℝ))) ^ (η * 𝒜        3)) =
        (𝒜        (3 * (N : ℝ))) ^ (β - η * 𝒜        3) / ((3 : ℝ) ^ M₀ * (4 : ℝ) ^ |β|) := by
      rw [𝕐             hlog3N_pos]; ring
    calc (𝒜        (3 * (N : ℝ))) ^ (β - η * 𝒜        3) / ((3 : ℝ) ^ M₀ * (4 : ℝ) ^ |β|)
        = ((𝒜        (3 * (N : ℝ))) ^ β / (4 : ℝ) ^ |β|) /
            ((3 : ℝ) ^ M₀ * (𝒜        (3 * (N : ℝ))) ^ (η * 𝒜        3)) := hdiv_eq.symm
      _ ≤ ((WSet n α).card : ℝ) / ((3 : ℝ) ^ M₀ * (𝒜        (3 * (N : ℝ))) ^ (η * 𝒜        3)) :=
          div_le_div_of_nonneg_right (hlogn_rpow.trans hWgt.le) (by positivity)
      _ ≤ _ := hsum_ge
  -- Markov on Bad \ E
  have hmarkov : ((Bad \ E).card : ℝ) ≤ (ε / 2) * N := by
    have hlog3_lt2 : 𝒜        3 < 2 := by
      have : (3 : ℝ) < 𝒞        2 := by
        have h1 := 𝓾                 
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, 𝕄               ]
        nlinarith
      have h2 := 𝖈               (by norm_num) this
      rwa [𝓎           ] at h2
    have hexp_gap : δ / 4 ≤ (𝒜        3 - 1 - 2 * α + δ - η * 𝒜        3) - (𝒜        3 - 1 - 2 * α + 7 * η) := by
      nlinarith
    have hlog1 : 1 ≤ 𝒜        (3 * (N : ℝ)) := by
      have h3N : (3 : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (show 3 ≤ 3 * N by omega)
      have : 𝒞        1 ≤ 3 * (N : ℝ) := 𝓏.le.trans                  (by linarith)
      simpa [𝓎           ] using 𝒬               (𝒿            1) this
    have hratio : (3 : ℝ) ^ M₀ * (4 : ℝ) ^ |𝒜        3 - 1 - 2 * α + δ| / (ε / 2) ≤
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + δ - η * 𝒜        3) /
        (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + 7 * η) := by
      rw [← 𝕐             hlog3N_pos]
      exact hthr.trans (𝒱                                hlog1 hexp_gap)
    have hsum1 : ((Bad \ E).card : ℝ) *
        ((𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + δ - η * 𝒜        3) /
          ((3 : ℝ) ^ M₀ * (4 : ℝ) ^ |𝒜        3 - 1 - 2 * α + δ|)) ≤
        (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + 7 * η) := by
      calc _ = ∑ _n ∈ Bad \ E, (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + δ - η * 𝒜        3) /
              ((3 : ℝ) ^ M₀ * (4 : ℝ) ^ |𝒜        3 - 1 - 2 * α + δ|) := by rw [𝓩               , nsmul_eq_mul]
        _ ≤ ∑ n ∈ Bad \ E, ∑ p ∈ WSet n α,
              (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 := 𝒢                 hlow
        _ ≤ ∑ n ∈ Ioc (N / 2) N, ∑ p ∈ WSet n α,
              (1 / 3 : ℝ) ^ omegaTrunc n p.1 * (𝒜        (3 * (p.1 : ℝ))) ^ 𝒜        3 :=
            𝒩                                     (fun n hn => (mem_filter.mp (mem_sdiff.mp hn).1).1)
              (fun n hn _ => 𝓁                 fun p hp => by
                have hp1_pos : 1 ≤ p.1 := 𝔉                    
                  (𝓛                       (mem_product.mp (mem_filter.mp hp).1).1)
                  (by have := (mem_Ioc.mp hn).1; omega)
                have : 0 ≤ 𝒜        (3 * (p.1 : ℝ)) := 𝒦               (by exact_mod_cast (show 1 ≤ 3 * p.1 by omega))
                positivity)
        _ ≤ _ := hWsum
    have hpos_f : 0 < (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + δ - η * 𝒜        3) /
        ((3 : ℝ) ^ M₀ * (4 : ℝ) ^ |𝒜        3 - 1 - 2 * α + δ|) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos_f
    refine hsum1.trans ?_
    have h1 := (div_le_div_iff₀ (by positivity) (by positivity)).mp hratio
    have h2 : (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + 7 * η) *
        ((3 : ℝ) ^ M₀ * (4 : ℝ) ^ |𝒜        3 - 1 - 2 * α + δ|) ≤
        (ε / 2) * (N : ℝ) * (𝒜        (3 * (N : ℝ))) ^ (𝒜        3 - 1 - 2 * α + δ - η * 𝒜        3) := by
      have hN0 : (0 : ℝ) ≤ N := 𝒳               N
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have hcard : (Bad.card : ℝ) ≤ (E.card : ℝ) + ((Bad \ E).card : ℝ) := by
    have h1 : Bad.card ≤ (E ∪ (Bad \ E)).card := 𝓐                   hBad_sub
    have h2 : (E ∪ (Bad \ E)).card ≤ E.card + (Bad \ E).card := 𝔈                    E _
    exact_mod_cast h1.trans h2
  linarith

end OMA.Erdos1100H2

open Filter Finset Real ArithmeticFunction
open scoped Topology Classical
open OMA.R_Erdos1100_erdos_1100_variants_normal_order_R1

theorem OMA.solution : OMA.R_Erdos1100_erdos_1100_variants_normal_order_R1.H2 := by
  intro α hα0 hα1 δ hδ
  apply hasDensity_one_iff_compl_zero.mpr
  rw [Set.HasDensity, Metric.tendsto_nhds]
  intro ε hε
  -- Choose L₀ so that 2^(-L₀) < ε / 4
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, (1 : ℝ) / (2 : ℝ) ^ L₀ < ε / 4 := by
    have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
    exact ⟨k, by simpa [one_div_pow] using hk⟩
  obtain ⟨N₀, hN₀⟩ := 𝔡.mp                      
    (OMA.Erdos1100H2.bad_W_dyadic_bound α δ (ε / 4) hα0 hα1 hδ (by positivity))
  filter_upwards [𝓅                          (max (N₀ * 2 ^ L₀ + 2 ^ L₀) (⌈(4 / ε)⌉₊ + 1))] with N hN
  have hNpos : 0 < N := by omega
  rw [𝖌           , sub_zero, abs_of_nonneg (pd_nonneg _ _), pd_eq]
  rw [div_lt_iff₀ (𝔘.mpr            hNpos)]
  set BadAll := (range N).filter fun n : ℕ =>
    ¬ (((n.divisors ×ˢ n.divisors).filter fun p =>
        p.1 < p.2 ∧ 𝓳           p.1 p.2 ∧
          𝒜        ((p.2 : ℝ) / (p.1 : ℝ)) ≤ 𝒜        (n : ℝ) ^ (-α) ∧
          ∃ t ∈ n.divisors, p.1 < t ∧ t < p.2).card : ℝ) ≤
      𝒜        (n : ℝ) ^ (𝒜        3 - 1 - 2 * α + δ)
  -- Cover range N by range (N / 2^L₀ + 1) ∪ ⋃_{m < L₀} Ioc ((N / 2^m) / 2) (N / 2^m)
  have hcov : BadAll ⊆ range (N / 2 ^ L₀ + 1) ∪
      (range L₀).biUnion fun m => (Ioc ((N / 2 ^ m) / 2) (N / 2 ^ m)).filter fun n =>
        ¬ ((OMA.Erdos1100H2.WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ) := by
    intro n hn
    obtain ⟨hnN, hbad⟩ := mem_filter.mp hn
    by_cases hsm : n ≤ N / 2 ^ L₀
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · push Not at hsm
      -- Find largest m < L₀ with n ≤ N / 2^m
      have hex_gen : ∀ k : ℕ, N / 2 ^ k < n → n ≤ N → ∃ m : ℕ, m < k ∧ (N / 2 ^ m) / 2 < n ∧ n ≤ N / 2 ^ m := by
        intro k
        induction k with
        | zero => intro h1 h2; simp at h1; omega
        | succ k ih =>
          intro h1 h2
          by_cases hk : n ≤ N / 2 ^ k
          · refine ⟨k, by omega, ?_, hk⟩
            have hdiv : N / 2 ^ (k + 1) = (N / 2 ^ k) / 2 := by rw [pow_succ, 𝔰                     ]
            omega
          · push Not at hk
            obtain ⟨m, hm, hm1, hm2⟩ := ih hk h2
            exact ⟨m, by omega, hm1, hm2⟩
      obtain ⟨m, hm, h1, h2⟩ := hex_gen L₀ hsm (by have := mem_range.mp hnN; omega)
      exact mem_union_right _ (mem_biUnion.mpr ⟨m, mem_range.mpr hm, mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, hbad⟩⟩)
  have hcard1 : (BadAll.card : ℝ) ≤ ((N / 2 ^ L₀ + 1 : ℕ) : ℝ) +
      ∑ m ∈ range L₀, (((Ioc ((N / 2 ^ m) / 2) (N / 2 ^ m)).filter fun n =>
        ¬ ((OMA.Erdos1100H2.WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)).card : ℝ) := by
    have h1 : BadAll.card ≤ (range (N / 2 ^ L₀ + 1)).card +
        ((range L₀).biUnion fun m => (Ioc ((N / 2 ^ m) / 2) (N / 2 ^ m)).filter fun n =>
          ¬ ((OMA.Erdos1100H2.WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)).card :=
      (𝓐                   hcov).trans (𝔈                    _ _)
    have h2 : ((range L₀).biUnion fun m => (Ioc ((N / 2 ^ m) / 2) (N / 2 ^ m)).filter fun n =>
          ¬ ((OMA.Erdos1100H2.WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)).card ≤
        ∑ m ∈ range L₀, ((Ioc ((N / 2 ^ m) / 2) (N / 2 ^ m)).filter fun n =>
          ¬ ((OMA.Erdos1100H2.WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)).card :=
      𝔦                     
    rw [𝕷                ] at h1
    have h3 : BadAll.card ≤ N / 2 ^ L₀ + 1 +
        ∑ m ∈ range L₀, ((Ioc ((N / 2 ^ m) / 2) (N / 2 ^ m)).filter fun n =>
          ¬ ((OMA.Erdos1100H2.WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)).card :=
      h1.trans (Nat.add_le_add_left h2 _)
    exact_mod_cast h3
  have hsum_dyad : ∑ m ∈ range L₀, (((Ioc ((N / 2 ^ m) / 2) (N / 2 ^ m)).filter fun n =>
        ¬ ((OMA.Erdos1100H2.WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)).card : ℝ) ≤
      (ε / 2) * (N : ℝ) := by
    have hterm : ∀ m ∈ range L₀,
        (((Ioc ((N / 2 ^ m) / 2) (N / 2 ^ m)).filter fun n =>
          ¬ ((OMA.Erdos1100H2.WSet n α).card : ℝ) ≤ (𝒜        (n : ℝ)) ^ (𝒜        3 - 1 - 2 * α + δ)).card : ℝ) ≤
        (ε / 4) * ((N : ℝ) / (2 : ℝ) ^ m) := by
      intro m hm
      have hm_lt : m < L₀ := mem_range.mp hm
      have hge_N0 : N₀ ≤ N / 2 ^ m := by
        have hpow : 2 ^ m ≤ 2 ^ L₀ := 𝓇                    (by decide) hm_lt.le
        have hN_ge : N₀ * 2 ^ L₀ ≤ N := le_trans (Nat.le_add_right _ _) (le_trans (le_max_left _ _) hN)
        have hmul : N₀ * 2 ^ m ≤ N := (𝓀                   N₀ hpow).trans hN_ge
        exact (𝓷                     (by positivity)).mpr hmul
      have h1 := hN₀ (N / 2 ^ m) hge_N0
      have h2 : ((N / 2 ^ m : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ m := by
        have := 𝓑               (α := ℝ) (m := N) (n := 2 ^ m)
        simpa using this
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc _ ≤ ∑ m ∈ range L₀, (ε / 4) * ((N : ℝ) / (2 : ℝ) ^ m) := 𝒢                 hterm
      _ = (ε / 4) * (N : ℝ) * ∑ m ∈ range L₀, (1 / 2 : ℝ) ^ m := by
          rw [𝒯             ]; refine 𝒥                rfl fun m _ => ?_; rw [one_div_pow]; ring
      _ ≤ (ε / 4) * (N : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L₀ := by positivity
          have heq : ((1 / 2 : ℝ) ^ L₀ - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L₀ := by ring
          linarith
      _ = (ε / 2) * (N : ℝ) := by ring
  have hsmall1 : ((N / 2 ^ L₀ : ℕ) : ℝ) < (ε / 4) * (N : ℝ) := by
    have h1 : ((N / 2 ^ L₀ : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ L₀ := by
      simpa using (𝓑               (α := ℝ) (m := N) (n := 2 ^ L₀))
    have h2 : (N : ℝ) / (2 : ℝ) ^ L₀ = (1 / (2 : ℝ) ^ L₀) * (N : ℝ) := by ring
    rw [h2] at h1
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hL₀ (𝔘.mpr            hNpos))
  have hsmall2 : (1 : ℝ) < (ε / 4) * (N : ℝ) := by
    have h1 : ⌈4 / ε⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : 4 / ε < (N : ℝ) := lt_of_le_of_lt (𝔴           _) (by exact_mod_cast (show ⌈4 / ε⌉₊ < N by omega))
    have h3 := (div_lt_iff₀ hε).mp h2
    linarith
  have hgoal_eq : (((range N).filter (· ∈ {n : ℕ |
      (((n.divisors ×ˢ n.divisors).filter fun p =>
          p.1 < p.2 ∧ 𝓳           p.1 p.2 ∧
            𝒜        ((p.2 : ℝ) / (p.1 : ℝ)) ≤ 𝒜        (n : ℝ) ^ (-α) ∧
            ∃ t ∈ n.divisors, p.1 < t ∧ t < p.2).card : ℝ) ≤
        𝒜        (n : ℝ) ^ (𝒜        3 - 1 - 2 * α + δ)}ᶜ)).card : ℝ) = (BadAll.card : ℝ) := by
    congr 1
  rw [hgoal_eq]
  push_cast at hcard1
  linarith

