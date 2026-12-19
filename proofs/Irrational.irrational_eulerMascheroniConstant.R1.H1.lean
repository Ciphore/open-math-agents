import OMAReductions.R_Irrational_irrational_eulerMascheroniConstant_R1
open Filter.Eventually renaming of_forall → 𝒬
open Finset renaming Icc → 𝒜,sum_congr → 𝒢,sum_sub_distrib → 𝒰,sum_bij → 𝒳,sum_filter → 𝒴,sum_mul → 𝒵,mul_sum → 𝒶,disjoint_left → 𝒷,sum_neg_distrib → 𝒸,prod_ne_zero_iff → 𝒹,sum_add_distrib → 𝒻,Ico → 𝒽,sum_union → 𝓂,sum_le_sum → 𝓌,sum_insert → 𝓍,sum_div → 𝓑,sum_Icc_succ_top → 𝓖,prod_bij → 𝓘,sum_product → 𝓢,prod_nonneg → 𝓣,sum_const → 𝓦,abs_sum_le_sum_abs → 𝓩,sum_product_right → 𝓪,prod_Icc_succ_top → 𝓫,sum_Ico_succ_top → 𝓬,prod_inv_distrib → 𝓭,mem_of_mem_erase → 𝓮,range → 𝓯,mul_prod_erase → 𝓰,add_sum_erase → 𝓳,prod_le_prod → 𝓶,prod_union → 𝓹,sum_sigma → 𝓻,sum_comm → 𝔀,dvd_lcm → 𝔅,sum_subset → 𝔚,sum_nonneg → 𝔛,sum_ite_eq → 𝔜,prod_pos → 𝔞,prod_neg → 𝔟,prod_insert → 𝔡,prod_div_distrib → 𝔢,Icc_subset_Icc_right → 𝔣
open Int renaming cast_add → 𝓴,cast_natCast → 𝔉,cast_mul → 𝔔
open List renaming sum_cons → 𝒯,map → 𝓀,sum_nil → 𝓅,foldl → 𝔳
open MeasureTheory renaming volume → 𝒲
open Nat renaming factorial_ne_zero → 𝒾,div_mul_cancel → 𝒿,cast_ne_zero → 𝓃,factorial_succ → 𝓆,cast_nonneg → 𝓈,lt_floor_add_one → 𝓉,succ_le_succ → 𝓊,add_sub_cancel → 𝓋,sqrt → 𝓏,cast_sub → 𝓒,cast_add → 𝓓,card_Icc → 𝓔,sub_sub_self → 𝓗,cast_one → 𝓙,cast_mul → 𝓚,le_div_iff_mul_le → 𝓛,zero_le → 𝓜,choose_mul_factorial_mul_factorial → 𝓠,mem_divisors → 𝓧,div_add_mod → 𝓨,exists_eq_add_of_le → 𝓲,one_le_iff_ne_zero → 𝓵,lcmUpto → 𝓷,div_le_div_right → 𝓸,div_mul_le_self → 𝓺,mod_lt → 𝓼,pos_of_ne_zero → 𝓽,mul_div_cancel → 𝓾,cast_injective → 𝓿,div_eq_of_lt → 𝔈,mul_add_div → 𝔊,lcmUpto_pos → 𝔍,choose_symm → 𝔎,le_of_dvd → 𝔑,le_floor → 𝔒,floor_le → 𝔓,div_pos → 𝔖
open Real renaming log → 𝒞,log_pow → 𝒥,log_mul → 𝒦,log_le_log → 𝒩,sqrt → 𝒪,eulerMascheroniConstant → 𝒱,log_le_sub_one_of_pos → 𝓁,log_nonneg → 𝓇,log_div → 𝓎,one_sub_inv_le_log_of_pos → 𝓐,exp → 𝓥,le_sqrt → 𝓱,sqrt_nonneg → 𝔁,sqrt_le_iff → 𝔂,norm_eq_abs → 𝔃,exp_nat_mul → 𝔄,log_one → 𝔐,tendsto_harmonic_sub_log → 𝔤,sqrt_mul → 𝔥,sqrt_div → 𝔦,sq_sqrt → 𝔧,mul_self_sqrt → 𝔨,lt_sqrt → 𝔩,log_sqrt → 𝔪,log_nonpos → 𝔫,log_lt_log_iff → 𝔬,log_lt_iff_lt_exp → 𝔭,log_inv → 𝔮,exp_pos → 𝔯,exp_one_lt_d9 → 𝔰,exp_one_gt_d9 → 𝔱,continuousAt_log → 𝔲


/-!
# Proof of `Irrational.irrational_eulerMascheroniConstant.R1.H1`

Sondow's integral remainder bound for Euler's constant (`arXiv:math/0209070`),
paired with an explicit elementary Chebyshev bound `ψ x ≤ 1.498 * log 2 * x + O(√x)`.

-- Credit: @longvvy
-/

open scoped BigOperators
open Finset Real Filter Topology ArithmeticFunction

namespace OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1

noncomputable def T_fn (x : ℝ) : ℝ := 𝒞        ((⌊x⌋₊.factorial : ℕ) : ℝ)

lemma floor_div_nat (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hmpos : 0 < m := 𝓽                  hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hmR]
    have h1 : ((⌊x⌋₊ / m : ℕ) : ℝ) * (m : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast 𝓺                   ⌊x⌋₊ m
    exact h1.trans (𝔓            hx)
  · rw [div_lt_iff₀ hmR]
    have hlt : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / m + 1) * m := by
      have hdm := 𝓨               ⌊x⌋₊ m
      have hml := 𝓼          ⌊x⌋₊ hmpos
      nlinarith
    have hltR : (⌊x⌋₊ : ℝ) + 1 ≤ ((⌊x⌋₊ / m : ℕ) + 1) * (m : ℝ) := by exact_mod_cast hlt
    linarith [𝓉                    x]

lemma log_factorial_eq_sum (N : ℕ) :
    𝒞        ((N.factorial : ℕ) : ℝ) = ∑ k ∈ 𝒜          1 N, 𝒞        (k : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [𝓖                       (𝓊                (𝓜           N)), ← ih, 𝓆                 ,
      𝓚           , 𝒦            (by positivity) (by exact_mod_cast 𝒾                     N)]
    ring

lemma T_eq_sum_psi (x : ℝ) (hx : 0 ≤ x) :
    T_fn x = ∑ m ∈ 𝒜          1 ⌊x⌋₊, Chebyshev.psi (x / (m : ℝ)) := by
  unfold T_fn
  set N := ⌊x⌋₊
  rw [log_factorial_eq_sum]
  have hv : ∀ k ∈ 𝒜          1 N, 𝒞        (k : ℝ) = ∑ d ∈ k.divisors, Λ d := fun k _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
  rw [𝒢                rfl hv, (𝓻                (𝒜          1 N) (fun k => k.divisors) (fun p => Λ p.2)).symm]
  have hbij : ∑ p ∈ (𝒜          1 N).sigma (fun k => k.divisors), Λ p.2 =
      ∑ p ∈ (𝒜          1 N).sigma (fun m => 𝒜          1 (N / m)), Λ p.2 := by
    refine 𝒳              (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, d⟩ hp
      simp only [mem_sigma, mem_Icc, 𝓧               ] at hp ⊢
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
      have hkd : k / d * d = k := 𝒿                  hp.2.1
      have hqpos : 1 ≤ k / d := 𝔖           (𝔑             (by omega) hp.2.1) (by omega)
      have hqle : k / d ≤ N := (Nat.div_le_self k d).trans hp.1.2
      have hdle : d ≤ N / (k / d) := (𝓛                     (by omega)).mpr (by rw [mul_comm, hkd]; exact hp.1.2)
      exact ⟨⟨hqpos, hqle⟩, ⟨hdpos, hdle⟩⟩
    · intro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      simp only [mem_sigma, 𝓧               ] at hp₁ hp₂
      have h1 := 𝒿                  hp₁.2.1
      have h2 := 𝒿                  hp₂.2.1
      ext; · dsimp; rw [← h1, ← h2, hq]
      · rfl
    · intro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      have hmd_le : m * d ≤ N := by
        have := (𝓛                     (by omega : 0 < m)).mp hp.2.2
        linarith [mul_comm m d]
      have hmd_pos : 1 ≤ m * d := 𝓵.mpr                      (mul_ne_zero (by omega) (by omega))
      refine ⟨⟨m * d, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, 𝓧               ]
        exact ⟨⟨hmd_pos, hmd_le⟩, dvd_mul_left d m, by omega⟩
      · simp only [𝓾                  _ (by omega : 0 < d)]
    · intro _ _; rfl
  rw [hbij, 𝓻                (𝒜          1 N) (fun m => 𝒜          1 (N / m)) (fun p => Λ p.2)]
  refine 𝒢                rfl fun m _ => ?_
  have hfl : ⌊x / (m : ℝ)⌋₊ = N / m := floor_div_nat x hx m
  rw [Chebyshev.psi, hfl]
  rfl

lemma abel_sum_Icc (f p : ℕ → ℝ) (M : ℕ) (hf0 : f 0 = 0) (hpM : p (M + 1) = 0) :
    ∑ m ∈ 𝒜          1 M, f m * (p m - p (m + 1)) =
      ∑ m ∈ 𝒜          1 M, (f m - f (m - 1)) * p m := by
  have hgen : ∀ K : ℕ,
      ∑ m ∈ 𝒜          1 K, f m * (p m - p (m + 1)) =
        (∑ m ∈ 𝒜          1 K, (f m - f (m - 1)) * p m) - f K * p (K + 1) := by
    intro K
    induction K with
    | zero => simp [hf0]
    | succ K ih =>
      rw [𝓖                       (𝓊                (𝓜           K)),
          𝓖                       (𝓊                (𝓜           K)), ih]
      simp only [𝓋                 ]
      ring
  rw [hgen M, hpM, mul_zero, sub_zero]

lemma nat_div_sub_prev (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ((m / d : ℕ) : ℝ) - (((m - 1) / d : ℕ) : ℝ) = if d ∣ m then 1 else 0 := by
  have hdiv : m / d = (m - 1) / d + if d ∣ m then 1 else 0 := by
    by_cases h : d ∣ m
    · rw [if_pos h]
      obtain ⟨k, rfl⟩ := h
      have hk : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hm
      have h1 : d * k / d = k := Nat.mul_div_cancel_left k (by omega)
      have h2 : (d * k - 1) / d = k - 1 := by
        have heq : d * k - 1 = d * (k - 1) + (d - 1) := by
          have : d * k = d * (k - 1) + d := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, mul_add, mul_one]
          omega
        rw [heq, 𝔊               (by omega), 𝔈                (by omega), add_zero]
      omega
    · rw [if_neg h, add_zero]
      have hmod : 1 ≤ m % d := by
        have h0 : m % d ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        omega
      have heq : m - 1 = d * (m / d) + (m % d - 1) := by
        have := 𝓨               m d; omega
      have hlt : m % d - 1 < d := by
        have := 𝓼          m (by omega : 0 < d); omega
      rw [heq, 𝔊               (by omega), 𝔈                hlt, add_zero]
  rw [hdiv]
  split_ifs <;> push_cast <;> ring

lemma T_eq_abel_sum (x : ℝ) (hx : 0 ≤ x) (d M : ℕ) (hd : 1 ≤ d) (hM : ⌊x⌋₊ ≤ M) :
    T_fn (x / (d : ℝ)) =
      ∑ m ∈ 𝒜          1 M, ((m / d : ℕ) : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
  have hpM : Chebyshev.psi (x / ((M + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < ((M + 1 : ℕ) : ℝ) := lt_of_lt_of_le (𝓉                    x) (by exact_mod_cast 𝓊                hM)
    have hdiv : x / ((M + 1 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr hlt
    linarith
  rw [abel_sum_Icc (fun m => ((m / d : ℕ) : ℝ)) (fun m => Chebyshev.psi (x / (m : ℝ))) M (by simp) hpM]
  have hterm : ∀ m ∈ 𝒜          1 M,
      (((m / d : ℕ) : ℝ) - (((m - 1) / d : ℕ) : ℝ)) * Chebyshev.psi (x / (m : ℝ)) =
        if d ∣ m then Chebyshev.psi (x / (m : ℝ)) else 0 := by
    intro m hm
    rw [nat_div_sub_prev m d (mem_Icc.mp hm).1 hd]
    split_ifs <;> ring
  rw [𝒢                rfl hterm, ← 𝒴                ]
  have hbij : ∑ m ∈ (𝒜          1 M).filter (fun m => d ∣ m), Chebyshev.psi (x / (m : ℝ)) =
      ∑ k ∈ 𝒜          1 (M / d), Chebyshev.psi ((x / (d : ℝ)) / (k : ℝ)) := by
    refine 𝒳              (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      have hq1 : 1 ≤ m / d := 𝔖           (𝔑             (by omega) hm.2) (by omega)
      exact ⟨hq1, 𝓸                    hm.1.2⟩
    · intro m₁ h1 m₂ h2 heq
      simp only [mem_filter] at h1 h2
      rw [← 𝒿                  h1.2, ← 𝒿                  h2.2, heq]
    · intro k hk
      simp only [mem_Icc] at hk
      have hkd : k * d ≤ M := (𝓛                     (by omega)).mp hk.2
      refine ⟨k * d, ?_, 𝓾                  k (by omega)⟩
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨𝓵.mpr                      (mul_ne_zero (by omega) (by omega)), hkd⟩, dvd_mul_left d k⟩
    · intro m hm
      simp only [mem_filter] at hm
      rw [div_div]
      congr 2
      have hdm : d * (m / d) = m := by rw [mul_comm]; exact 𝒿                  hm.2
      exact_mod_cast hdm.symm
  rw [hbij, T_eq_sum_psi (x / (d : ℝ)) (by positivity)]
  have hsub : 𝒜          1 ⌊x / (d : ℝ)⌋₊ ⊆ 𝒜          1 (M / d) := by
    rw [floor_div_nat x hx d]
    exact 𝔣                           (𝓸                    hM)
  refine 𝔚                 hsub ?_
  intro k hk hnot
  simp only [mem_Icc] at hk hnot
  have hk_gt : ⌊x / (d : ℝ)⌋₊ < k := by omega
  apply Chebyshev.psi_eq_zero_of_lt_two
  have hlt : x / (d : ℝ) < (k : ℝ) := lt_of_lt_of_le (𝓉                    _) (by exact_mod_cast hk_gt)
  have hdiv : (x / (d : ℝ)) / (k : ℝ) < 1 := (div_lt_one (by exact_mod_cast (show 0 < k by omega))).mpr hlt
  linarith

lemma nat_stirling_lower (k : ℕ) : (k : ℝ) * 𝒞        (k : ℝ) - (k : ℝ) ≤ 𝒞        ((k.factorial : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝓆                 , 𝓚           , 𝒦            (by positivity) (by exact_mod_cast 𝒾                     k)]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast 𝓽                  hk0
      have hlog : 𝒞        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have h1 := 𝓁                          (show 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) by positivity)
        have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by push_cast; field_simp [hkpos.ne']; ring
        linarith
      rw [𝓎            (by positivity) hkpos.ne'] at hlog
      have hmul : (k : ℝ) * (𝒞        ((k + 1 : ℕ) : ℝ) - 𝒞        (k : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hkpos.le
        have hkr : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hkpos.ne']
        linarith
      push_cast at ih hmul ⊢
      linarith

lemma nat_stirling_upper (k : ℕ) : 𝒞        ((k.factorial : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * 𝒞        ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝓆                 , 𝓚           , 𝒦            (by positivity) (by exact_mod_cast 𝒾                     k)]
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := 𝓐                              hpos
    rw [𝓎            (by positivity) (by positivity)] at hlog
    have hinv : 1 - (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹ = 1 / ((k + 2 : ℕ) : ℝ) := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]; push_cast; ring
    rw [hinv] at hlog
    have hmul : 1 ≤ ((k + 2 : ℕ) : ℝ) * (𝒞        ((k + 2 : ℕ) : ℝ) - 𝒞        ((k + 1 : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by positivity)
      have h2 : ((k + 2 : ℕ) : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) = 1 := by field_simp [show ((k + 2 : ℕ) : ℝ) ≠ 0 by positivity]
      linarith
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    push_cast at ih hmul ⊢
    linarith

lemma T_bounds (y : ℝ) (hy : 0 ≤ y) :
    y * 𝒞        y - y - 𝒞        (y + 1) - 1 ≤ T_fn y ∧
      T_fn y ≤ y * 𝒞        y - y + 𝒞        (y + 1) + 2 := by
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    have hT : T_fn y = 0 := by simp [T_fn, hfl]
    rw [hT]
    have hlog_nonneg : 0 ≤ 𝒞        (y + 1) := 𝓇               (by linarith)
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hlogy_le : 𝒞        y ≤ 0 := 𝔫               hy hy1.le
      have hyl_ge : y - 1 ≤ y * 𝒞        y := by
        have h1 := 𝓐                              hypos
        have := mul_le_mul_of_nonneg_left h1 hypos.le
        have hmul : y * (1 - y⁻¹) = y - 1 := by field_simp [hypos.ne']
        linarith
      constructor
      · nlinarith
      · linarith
  · push Not at hy1
    set k := ⌊y⌋₊
    have hk1 : 1 ≤ k := 𝔒            (by simpa using hy1)
    have hky : (k : ℝ) ≤ y := 𝔓            hy
    have hyk : y < (k : ℝ) + 1 := 𝓉                    y
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hypos : 0 < y := by linarith
    constructor
    · have hlow := nat_stirling_lower k
      have hlog_yk : 𝒞        (y / (k : ℝ)) ≤ y / (k : ℝ) - 1 :=
        𝓁                          (by positivity)
      rw [𝓎            hypos.ne' hkpos.ne'] at hlog_yk
      have hkmul : (k : ℝ) * (𝒞        y - 𝒞        (k : ℝ)) ≤ y - (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_yk hkpos.le
        have hr : (k : ℝ) * (y / (k : ℝ) - 1) = y - (k : ℝ) := by field_simp [hkpos.ne']
        linarith
      have hlogy_pos : 0 ≤ 𝒞        y := 𝓇               hy1
      have hlogy_le : 𝒞        y ≤ 𝒞        (y + 1) := 𝒩               hypos (by linarith)
      have hdiff : (y - (k : ℝ)) * 𝒞        y ≤ 𝒞        (y + 1) := by nlinarith
      change _ ≤ 𝒞        ((k.factorial : ℕ) : ℝ)
      linarith
    · have hup := nat_stirling_upper k
      have hlog_k1 : 𝒞        ((k + 1 : ℕ) : ℝ) ≤ 𝒞        (y + 1) :=
        𝒩               (by positivity) (by push_cast; linarith)
      have hlog_y1 : 𝒞        ((y + 1) / y) ≤ 1 / y := by
        have h1 := 𝓁                          (show 0 < (y + 1) / y by positivity)
        have h2 : (y + 1) / y - 1 = 1 / y := by field_simp [hypos.ne']; ring
        linarith
      rw [𝓎            (by positivity) hypos.ne'] at hlog_y1
      have hymul : y * (𝒞        (y + 1) - 𝒞        y) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_y1 hypos.le
        have hr : y * (1 / y) = 1 := by field_simp [hypos.ne']
        linarith
      have hlog_nonneg : 0 ≤ 𝒞        (y + 1) := 𝓇               (by linarith)
      have hstep : ((k + 1 : ℕ) : ℝ) * 𝒞        ((k + 1 : ℕ) : ℝ) ≤ (y + 1) * 𝒞        (y + 1) := by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ y + 1 := by push_cast; linarith
        have hlog_nn : 0 ≤ 𝒞        ((k + 1 : ℕ) : ℝ) := 𝓇               (by exact_mod_cast (show 1 ≤ k + 1 by omega))
        exact mul_le_mul hk1_le hlog_k1 hlog_nn (by linarith)
      change 𝒞        ((k.factorial : ℕ) : ℝ) ≤ _
      linarith

def certTerms : List (ℕ × ℤ) := [(1, 5000), (2, -2500), (3, -1667), (5, -1000), (6, 833), (7, -714), (10, 500), (11, -455), (13, -251), (14, 234), (15, 205), (17, -294), (19, -110), (20, -32), (21, 119), (22, 227), (23, -217), (26, 126), (28, 62), (29, -172), (30, -102), (33, 75), (34, 52), (35, 128), (37, -113), (38, 69), (39, 50), (40, 16), (41, -120), (42, -20), (43, -31), (45, -38), (46, 109), (47, 2), (49, -2), (53, -72), (54, 4), (55, 65), (57, 37), (58, 86), (59, -85), (60, 11), (61, 6), (63, 1), (64, -1), (65, 6), (66, -38), (69, 47), (70, -39), (71, -40), (72, -10), (74, 57), (75, -4)]
def posTerms : List (ℕ × ℕ) := [(1, 5000), (6, 4998), (10, 5000), (14, 3276), (15, 3075), (21, 2499), (22, 4994), (26, 3276), (28, 1736), (33, 2475), (34, 1768), (35, 4480), (38, 2622), (39, 1950), (40, 640), (46, 5014), (47, 94), (54, 216), (55, 3575), (57, 2109), (58, 4988), (60, 660), (61, 366), (63, 63), (65, 390), (69, 3243), (74, 4218)]
def negTerms : List (ℕ × ℕ) := [(2, 5000), (3, 5001), (5, 5000), (7, 4998), (11, 5005), (13, 3263), (17, 4998), (19, 2090), (20, 640), (23, 4991), (29, 4988), (30, 3060), (37, 4181), (41, 4920), (42, 840), (43, 1333), (45, 1710), (49, 98), (53, 3816), (59, 5015), (64, 64), (66, 2508), (70, 2730), (71, 2840), (72, 720), (75, 300)]
def dropsList : List (ℕ × ℕ) := [(3, 1), (6, 3), (11, 4), (12, 3), (15, 1911), (18, 1), (21, 230), (22, 11), (34, 705), (35, 518), (36, 3), (77, 110), (87, 2611), (88, 11), (95, 1933), (96, 3), (215, 742), (216, 507), (221, 336), (261, 30), (266, 53), (267, 1), (306, 85), (377, 23), (497, 1082), (498, 3), (540, 42), (852, 532), (903, 11), (906, 3), (1005, 1079), (1007, 906), (1360, 80), (1479, 490), (1888, 134), (2193, 311), (2501, 63217)]

def S_int (m : ℕ) : ℤ :=
  (certTerms.map (fun p => (p.1 : ℤ) * p.2 * ((m / p.1 : ℕ) : ℤ))).sum

def b_int (m : ℕ) : ℤ :=
  (5000 : ℤ) - (dropsList.map (fun p => if p.1 ≤ m then (p.2 : ℤ) else 0)).sum

def sumDivNat (l : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  l.foldl (fun acc p => acc + p.2 * (m / p.1)) 0

def dropSumNat (m : ℕ) : ℕ :=
  dropsList.foldl (fun acc p => if p.1 ≤ m then acc + p.2 else acc) 0

def checkOne (m : ℕ) : Bool :=
  5000 + sumDivNat negTerms m ≤ dropSumNat m + sumDivNat posTerms m

def checkTree (start : ℕ) : ℕ → Bool
  | 0 => checkOne start
  | d + 1 => checkTree start d && checkTree (start + 2 ^ d) d

lemma check_1 : checkTree 1 9 = true := by decide
lemma check_2 : checkTree 513 9 = true := by decide
lemma check_3 : checkTree 1025 9 = true := by decide
lemma check_4 : checkTree 1537 9 = true := by decide
lemma check_5 : checkTree 2049 9 = true := by decide

lemma checkTree_spec (start depth m : ℕ) (h : checkTree start depth = true)
    (hm1 : start ≤ m) (hm2 : m < start + 2 ^ depth) : checkOne m = true := by
  induction depth generalizing start with
  | zero =>
    have hms : m = start := by simp at hm2; omega
    subst hms; exact h
  | succ d ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : m < start + 2 ^ d
    · exact ih start h.1 hm1 hlt
    · exact ih (start + 2 ^ d) h.2 (by omega) (by omega)

lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [𝔳         , 𝓀       , 𝒯            , ih, Nat.add_assoc]

lemma sumDivNat_eq (l : List (ℕ × ℕ)) (m : ℕ) :
    sumDivNat l m = (l.map (fun p => p.2 * (m / p.1))).sum := by
  simpa [sumDivNat] using foldl_add_eq_sum l (fun p => p.2 * (m / p.1)) 0

lemma dropSumNat_eq (m : ℕ) :
    dropSumNat m = (dropsList.map (fun p => if p.1 ≤ m then p.2 else 0)).sum := by
  have h1 : dropSumNat m = dropsList.foldl (fun acc p => acc + if p.1 ≤ m then p.2 else 0) 0 := by
    unfold dropSumNat; congr 1; funext acc p; split_ifs <;> omega
  rw [h1]
  simpa using foldl_add_eq_sum dropsList (fun p => if p.1 ≤ m then p.2 else 0) 0

lemma S_int_eq_pos_sub_neg (m : ℕ) :
    S_int m = (sumDivNat posTerms m : ℤ) - (sumDivNat negTerms m : ℤ) := by
  rw [sumDivNat_eq, sumDivNat_eq]
  unfold S_int certTerms posTerms negTerms
  simp only [𝓀       , 𝒯            , 𝓅           , 𝓓           , 𝓚           , add_zero]
  ring

lemma b_int_le_S_int_le_2500 (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2500) : b_int m ≤ S_int m := by
  have hchk : checkOne m = true := by
    by_cases h1 : m < 513
    · exact checkTree_spec 1 9 m check_1 (by omega) h1
    · by_cases h2 : m < 1025
      · exact checkTree_spec 513 9 m check_2 (by omega) h2
      · by_cases h3 : m < 1537
        · exact checkTree_spec 1025 9 m check_3 (by omega) h3
        · by_cases h4 : m < 2049
          · exact checkTree_spec 1537 9 m check_4 (by omega) h4
          · exact checkTree_spec 2049 9 m check_5 (by omega) (by omega)
  simp only [checkOne, decide_eq_true_eq] at hchk
  have hchkZ : (5000 : ℤ) + (sumDivNat negTerms m : ℤ) ≤ (dropSumNat m : ℤ) + (sumDivNat posTerms m : ℤ) := by
    exact_mod_cast hchk
  rw [S_int_eq_pos_sub_neg]
  have hdrop : (dropSumNat m : ℤ) = (dropsList.map (fun p => if p.1 ≤ m then (p.2 : ℤ) else 0)).sum := by
    rw [dropSumNat_eq]
    clear hchk hchkZ
    induction dropsList with
    | nil => simp
    | cons p t ih =>
      simp only [𝓀       , 𝒯            , 𝓓           , ih]
      split_ifs <;> simp
  unfold b_int
  linarith

lemma b_int_le_S_int_gt_2500 (m : ℕ) (hm : 2500 < m) : b_int m ≤ S_int m := by
  have hb : b_int m = -(72725 : ℤ) := by
    unfold b_int dropsList
    simp only [𝓀       , 𝒯            , 𝓅           ]
    repeat (rw [if_pos (by omega)])
    norm_num
  rw [hb]
  suffices hQ : -(72725 : ℚ) ≤ (S_int m : ℚ) by exact_mod_cast hQ
  have hterm : ∀ (n : ℕ) (q : ℤ), 1 ≤ n →
      (q : ℚ) * (m : ℚ) - (if 0 < q then ((n : ℚ) * (q : ℚ)) else 0) ≤
        (((n : ℤ) * q * ((m / n : ℕ) : ℤ) : ℤ) : ℚ) := by
    intro n q hn
    have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    have hdiv_le : ((m / n : ℕ) : ℚ) ≤ (m : ℚ) / (n : ℚ) := by
      rw [le_div_iff₀ hn0]; exact_mod_cast 𝓺                   m n
    have hdiv_ge : (m : ℚ) / (n : ℚ) - 1 ≤ ((m / n : ℕ) : ℚ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hn0]
      have hlt : m < (m / n) * n + n := by
        have := 𝓨               m n
        have := 𝓼          m (by omega : 0 < n)
        nlinarith
      have hle : (m : ℚ) ≤ ((m / n : ℕ) : ℚ) * (n : ℚ) + (n : ℚ) := by exact_mod_cast hlt.le
      linarith
    simp only [𝔔           , 𝔉               ]
    split_ifs with hq
    · have hnq : 0 ≤ (n : ℚ) * (q : ℚ) := by
        have : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
        positivity
      have := mul_le_mul_of_nonneg_left hdiv_ge hnq
      have hmul : (n : ℚ) * (q : ℚ) * ((m : ℚ) / (n : ℚ) - 1) = (q : ℚ) * (m : ℚ) - (n : ℚ) * (q : ℚ) := by
        field_simp [hn0.ne']
      linarith
    · have hnq : (n : ℚ) * (q : ℚ) ≤ 0 := by
        have : (q : ℚ) ≤ 0 := by exact_mod_cast (not_lt.mp hq)
        exact mul_nonpos_of_nonneg_of_nonpos hn0.le this
      have := mul_le_mul_of_nonpos_left hdiv_le hnq
      have hmul : (n : ℚ) * (q : ℚ) * ((m : ℚ) / (n : ℚ)) = (q : ℚ) * (m : ℚ) := by
        field_simp [hn0.ne']
      linarith
  have hsum_le : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1) →
      (l.map (fun p => (p.2 : ℚ) * (m : ℚ) - (if 0 < p.2 then ((p.1 : ℚ) * (p.2 : ℚ)) else 0))).sum ≤
        ((l.map (fun p => (p.1 : ℤ) * p.2 * ((m / p.1 : ℕ) : ℤ))).sum : ℚ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons p t ih =>
      simp only [𝓀       , 𝒯            , 𝓴           ]
      have h1 := hterm p.1 p.2 (hl p (by simp))
      have h2 := ih (fun x hx => hl x (by simp [hx]))
      linarith
  have hcert := hsum_le certTerms (by decide)
  have hlhs : (certTerms.map (fun p => (p.2 : ℚ) * (m : ℚ) - (if 0 < p.2 then ((p.1 : ℚ) * (p.2 : ℚ)) else 0))).sum = -(72725 : ℚ) := by
    unfold certTerms
    simp only [𝓀       , 𝒯            , 𝓅           ]
    norm_num
    ring
  rw [hlhs] at hcert
  exact hcert

lemma b_int_le_S_int (m : ℕ) (hm : 1 ≤ m) : b_int m ≤ S_int m := by
  by_cases h : m ≤ 2500
  · exact b_int_le_S_int_le_2500 m hm h
  · exact b_int_le_S_int_gt_2500 m (by omega)

lemma cert_sum_q : (certTerms.map (fun p => (p.2 : ℝ))).sum = 0 := by
  unfold certTerms; simp only [𝓀       , 𝒯            , 𝓅           ]; norm_num

lemma cert_log_upper :
    -(certTerms.map (fun p => (p.2 : ℝ) * 𝒞        (p.1 : ℝ))).sum ≤
      (1417931 : ℝ) / 200 * 𝒞        2 := by
  have hlog_6 : 𝒞        (6 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (3 : ℝ) := by rw [show (6 : ℝ) = (2 : ℝ) * (3 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_10 : 𝒞        (10 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (5 : ℝ) := by rw [show (10 : ℝ) = (2 : ℝ) * (5 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_14 : 𝒞        (14 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (7 : ℝ) := by rw [show (14 : ℝ) = (2 : ℝ) * (7 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_15 : 𝒞        (15 : ℝ) = 𝒞        (3 : ℝ) + 𝒞        (5 : ℝ) := by rw [show (15 : ℝ) = (3 : ℝ) * (5 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_20 : 𝒞        (20 : ℝ) = (2 : ℝ) * 𝒞        (2 : ℝ) + 𝒞        (5 : ℝ) := by rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) by norm_num]; simp [𝒦           , 𝒥           ]
  have hlog_21 : 𝒞        (21 : ℝ) = 𝒞        (3 : ℝ) + 𝒞        (7 : ℝ) := by rw [show (21 : ℝ) = (3 : ℝ) * (7 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_22 : 𝒞        (22 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (11 : ℝ) := by rw [show (22 : ℝ) = (2 : ℝ) * (11 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_26 : 𝒞        (26 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (13 : ℝ) := by rw [show (26 : ℝ) = (2 : ℝ) * (13 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_28 : 𝒞        (28 : ℝ) = (2 : ℝ) * 𝒞        (2 : ℝ) + 𝒞        (7 : ℝ) := by rw [show (28 : ℝ) = (2 : ℝ) ^ 2 * (7 : ℝ) by norm_num]; simp [𝒦           , 𝒥           ]
  have hlog_30 : 𝒞        (30 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (3 : ℝ) + 𝒞        (5 : ℝ) := by rw [show (30 : ℝ) = (2 : ℝ) * (3 : ℝ) * (5 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_33 : 𝒞        (33 : ℝ) = 𝒞        (3 : ℝ) + 𝒞        (11 : ℝ) := by rw [show (33 : ℝ) = (3 : ℝ) * (11 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_34 : 𝒞        (34 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (17 : ℝ) := by rw [show (34 : ℝ) = (2 : ℝ) * (17 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_35 : 𝒞        (35 : ℝ) = 𝒞        (5 : ℝ) + 𝒞        (7 : ℝ) := by rw [show (35 : ℝ) = (5 : ℝ) * (7 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_38 : 𝒞        (38 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (19 : ℝ) := by rw [show (38 : ℝ) = (2 : ℝ) * (19 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_39 : 𝒞        (39 : ℝ) = 𝒞        (3 : ℝ) + 𝒞        (13 : ℝ) := by rw [show (39 : ℝ) = (3 : ℝ) * (13 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_40 : 𝒞        (40 : ℝ) = (3 : ℝ) * 𝒞        (2 : ℝ) + 𝒞        (5 : ℝ) := by rw [show (40 : ℝ) = (2 : ℝ) ^ 3 * (5 : ℝ) by norm_num]; simp [𝒦           , 𝒥           ]
  have hlog_42 : 𝒞        (42 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (3 : ℝ) + 𝒞        (7 : ℝ) := by rw [show (42 : ℝ) = (2 : ℝ) * (3 : ℝ) * (7 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_45 : 𝒞        (45 : ℝ) = (2 : ℝ) * 𝒞        (3 : ℝ) + 𝒞        (5 : ℝ) := by rw [show (45 : ℝ) = (3 : ℝ) ^ 2 * (5 : ℝ) by norm_num]; simp [𝒦           , 𝒥           ]
  have hlog_46 : 𝒞        (46 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (23 : ℝ) := by rw [show (46 : ℝ) = (2 : ℝ) * (23 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_49 : 𝒞        (49 : ℝ) = (2 : ℝ) * 𝒞        (7 : ℝ) := by rw [show (49 : ℝ) = (7 : ℝ) ^ 2 by norm_num]; simp [𝒥           ]
  have hlog_54 : 𝒞        (54 : ℝ) = 𝒞        (2 : ℝ) + (3 : ℝ) * 𝒞        (3 : ℝ) := by rw [show (54 : ℝ) = (2 : ℝ) * (3 : ℝ) ^ 3 by norm_num]; simp [𝒦           , 𝒥           ]
  have hlog_55 : 𝒞        (55 : ℝ) = 𝒞        (5 : ℝ) + 𝒞        (11 : ℝ) := by rw [show (55 : ℝ) = (5 : ℝ) * (11 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_57 : 𝒞        (57 : ℝ) = 𝒞        (3 : ℝ) + 𝒞        (19 : ℝ) := by rw [show (57 : ℝ) = (3 : ℝ) * (19 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_58 : 𝒞        (58 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (29 : ℝ) := by rw [show (58 : ℝ) = (2 : ℝ) * (29 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_60 : 𝒞        (60 : ℝ) = (2 : ℝ) * 𝒞        (2 : ℝ) + 𝒞        (3 : ℝ) + 𝒞        (5 : ℝ) := by rw [show (60 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) * (5 : ℝ) by norm_num]; simp [𝒦           , 𝒥           ]
  have hlog_63 : 𝒞        (63 : ℝ) = (2 : ℝ) * 𝒞        (3 : ℝ) + 𝒞        (7 : ℝ) := by rw [show (63 : ℝ) = (3 : ℝ) ^ 2 * (7 : ℝ) by norm_num]; simp [𝒦           , 𝒥           ]
  have hlog_64 : 𝒞        (64 : ℝ) = (6 : ℝ) * 𝒞        (2 : ℝ) := by rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num]; simp [𝒥           ]
  have hlog_65 : 𝒞        (65 : ℝ) = 𝒞        (5 : ℝ) + 𝒞        (13 : ℝ) := by rw [show (65 : ℝ) = (5 : ℝ) * (13 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_66 : 𝒞        (66 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (3 : ℝ) + 𝒞        (11 : ℝ) := by rw [show (66 : ℝ) = (2 : ℝ) * (3 : ℝ) * (11 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_69 : 𝒞        (69 : ℝ) = 𝒞        (3 : ℝ) + 𝒞        (23 : ℝ) := by rw [show (69 : ℝ) = (3 : ℝ) * (23 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_70 : 𝒞        (70 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (5 : ℝ) + 𝒞        (7 : ℝ) := by rw [show (70 : ℝ) = (2 : ℝ) * (5 : ℝ) * (7 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_72 : 𝒞        (72 : ℝ) = (3 : ℝ) * 𝒞        (2 : ℝ) + (2 : ℝ) * 𝒞        (3 : ℝ) := by rw [show (72 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 2 by norm_num]; simp [𝒦           , 𝒥           ]
  have hlog_74 : 𝒞        (74 : ℝ) = 𝒞        (2 : ℝ) + 𝒞        (37 : ℝ) := by rw [show (74 : ℝ) = (2 : ℝ) * (37 : ℝ) by norm_num]; simp [𝒦           ]
  have hlog_75 : 𝒞        (75 : ℝ) = 𝒞        (3 : ℝ) + (2 : ℝ) * 𝒞        (5 : ℝ) := by rw [show (75 : ℝ) = (3 : ℝ) * (5 : ℝ) ^ 2 by norm_num]; simp [𝒦           , 𝒥           ]
  have hp_3 : 𝒞        (3 : ℝ) ≤ (317 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (3 : ℕ) ^ 200 ≤ 2 ^ 317 := by decide
    have hpow : ((3 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 317 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_5 : 𝒞        (5 : ℝ) ≤ (465 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (5 : ℕ) ^ 200 ≤ 2 ^ 465 := by decide
    have hpow : ((5 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 465 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_7 : 𝒞        (7 : ℝ) ≤ (562 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (7 : ℕ) ^ 200 ≤ 2 ^ 562 := by decide
    have hpow : ((7 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 562 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_11 : 𝒞        (11 : ℝ) ≤ (692 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (11 : ℕ) ^ 200 ≤ 2 ^ 692 := by decide
    have hpow : ((11 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 692 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_13 : 𝒞        (13 : ℝ) ≤ (741 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (13 : ℕ) ^ 200 ≤ 2 ^ 741 := by decide
    have hpow : ((13 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 741 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_17 : 𝒞        (17 : ℝ) ≤ (818 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (17 : ℕ) ^ 200 ≤ 2 ^ 818 := by decide
    have hpow : ((17 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 818 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_19 : 𝒞        (19 : ℝ) ≤ (850 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (19 : ℕ) ^ 200 ≤ 2 ^ 850 := by decide
    have hpow : ((19 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 850 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_23 : 𝒞        (23 : ℝ) ≤ (905 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (23 : ℕ) ^ 200 ≤ 2 ^ 905 := by decide
    have hpow : ((23 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 905 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_29 : 𝒞        (29 : ℝ) ≤ (972 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (29 : ℕ) ^ 200 ≤ 2 ^ 972 := by decide
    have hpow : ((29 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 972 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_37 : 𝒞        (37 : ℝ) ≤ (1042 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (37 : ℕ) ^ 200 ≤ 2 ^ 1042 := by decide
    have hpow : ((37 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1042 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_41 : 𝒞        (41 : ℝ) ≤ (1072 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (41 : ℕ) ^ 200 ≤ 2 ^ 1072 := by decide
    have hpow : ((41 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1072 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_43 : 𝒞        (43 : ℝ) ≤ (1086 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (43 : ℕ) ^ 200 ≤ 2 ^ 1086 := by decide
    have hpow : ((43 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1086 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_47 : (1110 : ℝ) / 200 * 𝒞        2 ≤ 𝒞        (47 : ℝ) := by
    have hpowN : (2 : ℕ) ^ 1110 ≤ (47 : ℕ) ^ 200 := by decide
    have hpow : (2 : ℝ) ^ 1110 ≤ ((47 : ℝ) ^ 200) := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_53 : 𝒞        (53 : ℝ) ≤ (1146 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (53 : ℕ) ^ 200 ≤ 2 ^ 1146 := by decide
    have hpow : ((53 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1146 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_59 : 𝒞        (59 : ℝ) ≤ (1177 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (59 : ℕ) ^ 200 ≤ 2 ^ 1177 := by decide
    have hpow : ((59 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1177 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_61 : (1186 : ℝ) / 200 * 𝒞        2 ≤ 𝒞        (61 : ℝ) := by
    have hpowN : (2 : ℕ) ^ 1186 ≤ (61 : ℕ) ^ 200 := by decide
    have hpow : (2 : ℝ) ^ 1186 ≤ ((61 : ℝ) ^ 200) := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hp_71 : 𝒞        (71 : ℝ) ≤ (1230 : ℝ) / 200 * 𝒞        2 := by
    have hpowN : (71 : ℕ) ^ 200 ≤ 2 ^ 1230 := by decide
    have hpow : ((71 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1230 := by exact_mod_cast hpowN
    have hlg := 𝒩               (by positivity) hpow
    rw [𝒥           , 𝒥           ] at hlg; push_cast at hlg; linarith
  have hexpand : -(certTerms.map (fun p => (p.2 : ℝ) * 𝒞        (p.1 : ℝ))).sum =
      (308 : ℝ) * 𝒞        (2 : ℝ) + (536 : ℝ) * 𝒞        (3 : ℝ) + (288 : ℝ) * 𝒞        (5 : ℝ) + (233 : ℝ) * 𝒞        (7 : ℝ) + (126 : ℝ) * 𝒞        (11 : ℝ) + (69 : ℝ) * 𝒞        (13 : ℝ) + (242 : ℝ) * 𝒞        (17 : ℝ) + (4 : ℝ) * 𝒞        (19 : ℝ) + (61 : ℝ) * 𝒞        (23 : ℝ) + (86 : ℝ) * 𝒞        (29 : ℝ) + (56 : ℝ) * 𝒞        (37 : ℝ) + (120 : ℝ) * 𝒞        (41 : ℝ) + (31 : ℝ) * 𝒞        (43 : ℝ) + (-2 : ℝ) * 𝒞        (47 : ℝ) + (72 : ℝ) * 𝒞        (53 : ℝ) + (85 : ℝ) * 𝒞        (59 : ℝ) + (-6 : ℝ) * 𝒞        (61 : ℝ) + (40 : ℝ) * 𝒞        (71 : ℝ) := by
    unfold certTerms
    simp only [𝓀       , 𝒯            , 𝓅           , 𝓙           , 𝔐           ]
    norm_num
    simp only [hlog_6, hlog_10, hlog_14, hlog_15, hlog_20, hlog_21, hlog_22, hlog_26, hlog_28, hlog_30, hlog_33, hlog_34, hlog_35, hlog_38, hlog_39, hlog_40, hlog_42, hlog_45, hlog_46, hlog_49, hlog_54, hlog_55, hlog_57, hlog_58, hlog_60, hlog_63, hlog_64, hlog_65, hlog_66, hlog_69, hlog_70, hlog_72, hlog_74, hlog_75]
    ring
  rw [hexpand]
  linarith

lemma sum_b_abel (x : ℝ) (_hx : 0 ≤ x) (M : ℕ) (hM1 : ⌊x⌋₊ ≤ M) (hM2 : 2501 ≤ M) :
    ∑ m ∈ 𝒜          1 M, (b_int m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
      (5000 : ℝ) * Chebyshev.psi x - (dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum := by
  have hpM : Chebyshev.psi (x / ((M + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < ((M + 1 : ℕ) : ℝ) := lt_of_lt_of_le (𝓉                    x) (by exact_mod_cast 𝓊                hM1)
    have hdiv : x / ((M + 1 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr hlt
    linarith
  have hgen : ∀ f : ℕ → ℝ, ∀ p : ℕ → ℝ, p (M + 1) = 0 →
      ∑ m ∈ 𝒜          1 M, f m * (p m - p (m + 1)) =
        f 1 * p 1 + ∑ m ∈ 𝒜          2 M, (f m - f (m - 1)) * p m := by
    intro f p hp
    have h1 := abel_sum_Icc (fun m => if m = 0 then 0 else f m) p M (by simp) hp
    have hlhs : ∑ m ∈ 𝒜          1 M, (if m = 0 then 0 else f m) * (p m - p (m + 1)) =
        ∑ m ∈ 𝒜          1 M, f m * (p m - p (m + 1)) :=
      𝒢                rfl fun m hm => by rw [if_neg (by have := (mem_Icc.mp hm).1; omega)]
    rw [← hlhs, h1]
    have hsp : 𝒜          1 M = insert 1 (𝒜          2 M) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, 𝓍                 (by simp)]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, sub_zero]
    congr 1
    refine 𝒢                rfl fun m hm => ?_
    have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hgen (fun m => (b_int m : ℝ)) (fun m => Chebyshev.psi (x / (m : ℝ))) hpM]
  have hb1 : (b_int 1 : ℝ) = (5000 : ℝ) := by
    unfold b_int dropsList; simp only [𝓀       , 𝒯            , 𝓅           ]; norm_num
  rw [hb1, 𝓙           , div_one]
  have hdiff : ∀ m : ℕ, 2 ≤ m →
      (b_int m : ℝ) - (b_int (m - 1) : ℝ) =
        -(dropsList.map (fun p => if p.1 = m then (p.2 : ℝ) else 0)).sum := by
    intro m hm
    unfold b_int
    simp only [Int.cast_sub, Int.cast_ofNat]
    suffices h : ((dropsList.map (fun p => if p.1 ≤ m then (p.2 : ℤ) else 0)).sum : ℝ) -
        ((dropsList.map (fun p => if p.1 ≤ m - 1 then (p.2 : ℤ) else 0)).sum : ℝ) =
        (dropsList.map (fun p => if p.1 = m then (p.2 : ℝ) else 0)).sum by linarith
    induction dropsList with
    | nil => simp
    | cons p t ih =>
      simp only [𝓀       , 𝒯            , 𝓴           ]
      have hite : (((if p.1 ≤ m then (p.2 : ℤ) else 0) : ℤ) : ℝ) -
          (((if p.1 ≤ m - 1 then (p.2 : ℤ) else 0) : ℤ) : ℝ) =
          if p.1 = m then (p.2 : ℝ) else 0 := by
        rcases lt_trichotomy p.1 m with hlt | heq | hgt
        · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; simp
        · rw [if_pos (by omega), if_neg (by omega), if_pos heq]; simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
      linarith
  have hsum2 : ∑ m ∈ 𝒜          2 M, ((b_int m : ℝ) - (b_int (m - 1) : ℝ)) * Chebyshev.psi (x / (m : ℝ)) =
      -(dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum := by
    have hstep : ∀ m ∈ 𝒜          2 M,
        ((b_int m : ℝ) - (b_int (m - 1) : ℝ)) * Chebyshev.psi (x / (m : ℝ)) =
          -(dropsList.map (fun p => if p.1 = m then (p.2 : ℝ) * Chebyshev.psi (x / (m : ℝ)) else 0)).sum := by
      intro m hm
      rw [hdiff m (mem_Icc.mp hm).1, neg_mul]
      congr 1
      clear hm
      induction dropsList with
      | nil => simp
      | cons p t ih =>
        simp only [𝓀       , 𝒯            , add_mul, ih]
        split_ifs <;> ring
    rw [𝒢                rfl hstep, 𝒸                     ]
    congr 1
    have hswap : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, 2 ≤ p.1 ∧ p.1 ≤ M) →
        ∑ m ∈ 𝒜          2 M, (l.map (fun p => if p.1 = m then (p.2 : ℝ) * Chebyshev.psi (x / (m : ℝ)) else 0)).sum =
          (l.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [𝓀       , 𝒯            , 𝒻                     ]
        rw [ih (fun q hq => hl q (by simp [hq]))]
        congr 1
        have hpM' : p.1 ∈ 𝒜          2 M := mem_Icc.mpr (hl p (by simp))
        rw [𝔜                 (𝒜          2 M) p.1 (fun m => (p.2 : ℝ) * Chebyshev.psi (x / (m : ℝ)))]
        simp [hpM']
    exact hswap dropsList (fun p hp => by
      have hbound : 2 ≤ p.1 ∧ p.1 ≤ 2501 := by
        revert p hp; decide
      exact ⟨hbound.1, hbound.2.trans hM2⟩)
  rw [hsum2]; ring

lemma cheb_step_ineq (x : ℝ) (hx : 1 ≤ x) :
    (5000 : ℝ) * Chebyshev.psi x - (dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum ≤
      (1417931 : ℝ) / 200 * 𝒞        2 * x + 200000 * 𝒞        (x + 1) + 400000 := by
  set M := max ⌊x⌋₊ 2501
  have hM1 : ⌊x⌋₊ ≤ M := le_max_left _ _
  have hM2 : 2501 ≤ M := le_max_right _ _
  have hlow : (5000 : ℝ) * Chebyshev.psi x - (dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum ≤
      (certTerms.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum := by
    rw [← sum_b_abel x (by linarith) M hM1 hM2]
    have hS : (certTerms.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum =
        ∑ m ∈ 𝒜          1 M, (S_int m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
      have hterm_abel : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1) →
          (l.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum =
            ∑ m ∈ 𝒜          1 M,
              ((l.map (fun p => (p.1 : ℤ) * p.2 * ((m / p.1 : ℕ) : ℤ))).sum : ℝ) *
                (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          simp only [𝓀       , 𝒯            , 𝓴           , add_mul, 𝒻                     ]
          rw [ih (fun q hq => hl q (by simp [hq])), T_eq_abel_sum x (by linarith) p.1 M (hl p (by simp)) hM1, 𝒶             ]
          congr 1
          refine 𝒢                rfl fun m _ => ?_
          simp only [𝔔           , 𝔉               ]; ring
      exact hterm_abel certTerms (by decide)
    rw [hS]
    refine 𝓌                 fun m hm => ?_
    have hmono : 0 ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) := by
      have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by have := (mem_Icc.mp hm).1; omega)
        exact div_le_div_of_nonneg_left (by linarith) hm0 (by push_cast; linarith)
      linarith [Chebyshev.psi_mono hle]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b_int_le_S_int m (mem_Icc.mp hm).1) hmono
  have hup : (certTerms.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum ≤
      -(certTerms.map (fun p => (p.2 : ℝ) * 𝒞        (p.1 : ℝ))).sum * x +
        (certTerms.map (fun p => |(p.1 : ℝ) * (p.2 : ℝ)|)).sum * (𝒞        (x + 1) + 2) := by
    have heach : ∀ (n : ℕ) (q : ℤ), 1 ≤ n →
        ((n : ℝ) * (q : ℝ)) * T_fn (x / (n : ℝ)) ≤
          (q : ℝ) * (x * 𝒞        x - x) - (q : ℝ) * 𝒞        (n : ℝ) * x +
            |(n : ℝ) * (q : ℝ)| * (𝒞        (x + 1) + 2) := by
      intro n q hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hyn : 0 ≤ x / (n : ℝ) := by positivity
      have hTb := T_bounds (x / (n : ℝ)) hyn
      have hlog_le : 𝒞        (x / (n : ℝ) + 1) ≤ 𝒞        (x + 1) := by
        apply 𝒩               (by positivity)
        have : x / (n : ℝ) ≤ x := div_le_self (by linarith) (by exact_mod_cast hn)
        linarith
      have hmain : ((n : ℝ) * (q : ℝ)) * (x / (n : ℝ) * 𝒞        (x / (n : ℝ)) - x / (n : ℝ)) =
          (q : ℝ) * (x * 𝒞        x - x) - (q : ℝ) * 𝒞        (n : ℝ) * x := by
        rw [𝓎            (by linarith) hn0.ne']
        field_simp [hn0.ne']; ring
      by_cases hq : 0 ≤ (n : ℝ) * (q : ℝ)
      · rw [abs_of_nonneg hq]
        have := mul_le_mul_of_nonneg_left hTb.2 hq
        have h1 : ((n : ℝ) * (q : ℝ)) * (𝒞        (x / (n : ℝ) + 1) + 2) ≤ ((n : ℝ) * (q : ℝ)) * (𝒞        (x + 1) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hq
        linarith
      · push Not at hq
        rw [abs_of_neg hq]
        have := mul_le_mul_of_nonpos_left hTb.1 hq.le
        have h1 : -((n : ℝ) * (q : ℝ)) * (𝒞        (x / (n : ℝ) + 1) + 1) ≤ -((n : ℝ) * (q : ℝ)) * (𝒞        (x + 1) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
    have hlist : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1) →
        (l.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum ≤
          (l.map (fun p => (p.2 : ℝ))).sum * (x * 𝒞        x - x) -
            (l.map (fun p => (p.2 : ℝ) * 𝒞        (p.1 : ℝ))).sum * x +
            (l.map (fun p => |(p.1 : ℝ) * (p.2 : ℝ)|)).sum * (𝒞        (x + 1) + 2) := by
      intro l hl
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [𝓀       , 𝒯            ]
        have h1 := heach p.1 p.2 (hl p (by simp))
        have h2 := ih (fun q hq => hl q (by simp [hq]))
        linarith
    have hcert := hlist certTerms (by decide)
    rw [cert_sum_q, zero_mul, zero_sub] at hcert
    linarith
  have habs_le : (certTerms.map (fun p => |(p.1 : ℝ) * (p.2 : ℝ)|)).sum ≤ 200000 := by
    unfold certTerms; simp only [𝓀       , 𝒯            , 𝓅           ]; norm_num
  have hlog_nn : 0 ≤ 𝒞        (x + 1) + 2 := by
    have : 0 ≤ 𝒞        (x + 1) := 𝓇               (by linarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_right cert_log_upper (by linarith : 0 ≤ x)
  have h2 := mul_le_mul_of_nonneg_right habs_le hlog_nn
  linarith

lemma psi_le_linear_add_sqrt :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x →
      Chebyshev.psi x ≤ (1498 / 1000 * 𝒞        2) * x + B * 𝒪         x := by
  refine ⟨1000, by norm_num, fun x hx => ?_⟩
  suffices hN : ∀ N : ℕ, ∀ y : ℝ, 0 ≤ y → ⌊y⌋₊ = N →
      Chebyshev.psi y ≤ (1498 / 1000 * 𝒞        2) * y + 1000 * 𝒪         y by
    exact hN ⌊x⌋₊ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro y hy hfl
    by_cases hy2 : y < 2
    · rw [Chebyshev.psi_eq_zero_of_lt_two hy2]
      have : 0 ≤ 𝒞        2 := 𝓇               (by norm_num)
      positivity
    · push Not at hy2
      have hstep := cheb_step_ineq y (by linarith)
      have hdrops_le : (dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (y / (p.1 : ℝ)))).sum ≤
          (dropsList.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * ((1498 / 1000 * 𝒞        2) * y) +
            (dropsList.map (fun p => (p.2 : ℝ) / (𝓏        p.1 : ℝ))).sum * (1000 * 𝒪         y) := by
        have hlist : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, 3 ≤ p.1) →
            (l.map (fun p => (p.2 : ℝ) * Chebyshev.psi (y / (p.1 : ℝ)))).sum ≤
              (l.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * ((1498 / 1000 * 𝒞        2) * y) +
                (l.map (fun p => (p.2 : ℝ) / (𝓏        p.1 : ℝ))).sum * (1000 * 𝒪         y) := by
          intro l hl
          induction l with
          | nil => simp
          | cons p t ih_l =>
            simp only [𝓀       , 𝒯            , add_mul]
            have hp3 : 3 ≤ p.1 := hl p (by simp)
            have hppos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
            have hfl_lt : ⌊y / (p.1 : ℝ)⌋₊ < N := by
              rw [floor_div_nat y hy p.1, hfl]
              have hN2 : 2 ≤ N := by rw [← hfl]; exact 𝔒            (by simpa using hy2)
              exact Nat.div_lt_self (by omega) (by omega)
            have hih := ih ⌊y / (p.1 : ℝ)⌋₊ hfl_lt (y / (p.1 : ℝ)) (by positivity) rfl
            have hsqrt_le : 𝒪         (y / (p.1 : ℝ)) ≤ 𝒪         y / (𝓏        p.1 : ℝ) := by
              rw [𝔦             hy]
              have hsq_pos : (0 : ℝ) < (𝓏        p.1 : ℝ) := by
                exact_mod_cast Nat.sqrt_pos.mpr (by omega)
              have hsq_le : (𝓏        p.1 : ℝ) ≤ 𝒪         (p.1 : ℝ) := by
                rw [𝓱            (by positivity) (by positivity), sq]
                exact_mod_cast Nat.sqrt_le p.1
              exact div_le_div_of_nonneg_left (𝔁                y) hsq_pos hsq_le
            have hp_bound : (p.2 : ℝ) * Chebyshev.psi (y / (p.1 : ℝ)) ≤
                ((p.2 : ℝ) / (p.1 : ℝ)) * ((1498 / 1000 * 𝒞        2) * y) +
                  ((p.2 : ℝ) / (𝓏        p.1 : ℝ)) * (1000 * 𝒪         y) := by
              have h1 := mul_le_mul_of_nonneg_left hih (𝓈               (α := ℝ) p.2)
              have h2 : (p.2 : ℝ) * (1000 * 𝒪         (y / (p.1 : ℝ))) ≤
                  (p.2 : ℝ) * (1000 * (𝒪         y / (𝓏        p.1 : ℝ))) := by
                gcongr
              have h3 : (p.2 : ℝ) * ((1498 / 1000 * 𝒞        2) * (y / (p.1 : ℝ))) =
                  ((p.2 : ℝ) / (p.1 : ℝ)) * ((1498 / 1000 * 𝒞        2) * y) := by ring
              have h4 : (p.2 : ℝ) * (1000 * (𝒪         y / (𝓏        p.1 : ℝ))) =
                  ((p.2 : ℝ) / (𝓏        p.1 : ℝ)) * (1000 * 𝒪         y) := by ring
              linarith
            have htail := ih_l (fun q hq => hl q (by simp [hq]))
            linarith
        exact hlist dropsList (by decide)
      have hrat_x : (1417931 : ℝ) / 200 +
          (dropsList.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * (1498 / 1000) ≤
            (5000 : ℝ) * (1498 / 1000) := by
        unfold dropsList; simp only [𝓀       , 𝒯            , 𝓅           ]; norm_num
      have hrat_sq : (dropsList.map (fun p => (p.2 : ℝ) / (𝓏        p.1 : ℝ))).sum ≤ 3100 := by
        unfold dropsList; simp only [𝓀       , 𝒯            , 𝓅           ]; norm_num
      have hlog_sq : 200000 * 𝒞        (y + 1) + 400000 ≤ 1900 * (1000 * 𝒪         y) := by
        have hsq2 : 1 ≤ 𝒪         y := by rw [𝓱            (by norm_num) hy]; linarith
        have h1 : 𝒞        (y + 1) ≤ 2 * 𝒪         y := by
          have hl := 𝓁                          (show 0 < 𝒪         (y + 1) by positivity)
          have h2 : 𝒞        (y + 1) = 2 * 𝒞        (𝒪         (y + 1)) := by
            rw [𝔪             (by linarith)]; ring
          have h3 : 𝒪         (y + 1) ≤ 𝒪         y + 1 := by
            rw [𝔂               ]
            exact ⟨by positivity, by nlinarith [𝔧            hy]⟩
          linarith
        linarith
      have hlog2_pos : 0 ≤ 𝒞        2 := 𝓇               (by norm_num)
      have hx_term : (1417931 : ℝ) / 200 * 𝒞        2 * y +
          (dropsList.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * ((1498 / 1000 * 𝒞        2) * y) ≤
            (5000 : ℝ) * ((1498 / 1000 * 𝒞        2) * y) := by
        have := mul_le_mul_of_nonneg_right hrat_x (mul_nonneg hlog2_pos hy)
        linarith
      have hsq_term : (dropsList.map (fun p => (p.2 : ℝ) / (𝓏        p.1 : ℝ))).sum * (1000 * 𝒪         y) ≤
          3100 * (1000 * 𝒪         y) :=
        mul_le_mul_of_nonneg_right hrat_sq (by positivity)
      linarith

theorem cheb_lcmUpto_bound :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (3 : ℝ) * (𝓷           (2 * n) : ℝ) / (16 : ℝ) ^ n < (1 / 2 : ℝ) ^ n := by
  obtain ⟨B, hB0, hpsi⟩ := psi_le_linear_add_sqrt
  have hlog2 : (1 : ℝ) / 2 < 𝒞        2 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have he : 𝓥        1 < 3 := lt_trans 𝔰                  (by norm_num)
    have hsq : (𝓥        ((1 : ℝ) / 2)) ^ 2 = 𝓥        1 := by
      rw [← 𝔄               ]; norm_num
    nlinarith [𝔯            ((1 : ℝ) / 2)]
  have hlog3 : 𝒞        3 < 2 := by
    rw [𝔭                      (by norm_num)]
    have he : (2 : ℝ) < 𝓥        1 := lt_trans (by norm_num) 𝔱                 
    have hsq : 𝓥        2 = (𝓥        1) ^ 2 := by
      rw [← 𝔄               ]; norm_num
    nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1000 * B + 2000) ^ 2)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hnsq : 1000 * B + 2000 < 𝒪         (n : ℝ) := by
    rw [𝔩            (by positivity)]
    linarith
  have hsqrt2 : 𝒪         (2 * (n : ℝ)) ≤ 2 * 𝒪         (n : ℝ) := by
    rw [𝔥             (by norm_num)]
    have h2 : 𝒪         2 ≤ 2 := by rw [𝔂               ]; norm_num
    nlinarith [𝔁                (n : ℝ)]
  have hpsi_n := hpsi (2 * (n : ℝ)) (by positivity)
  rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring] at hpsi_n
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi_n
  have hdn_pos : (0 : ℝ) < (𝓷           (2 * n) : ℝ) := by exact_mod_cast 𝔍               (2 * n)
  rw [← 𝔬                   (by positivity) (by positivity)]
  rw [𝓎            (by positivity) (by positivity), 𝒦            (by norm_num) hdn_pos.ne',
      𝒥           , 𝒥           ]
  have h16 : 𝒞        16 = 4 * 𝒞        2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, 𝒥           ]; norm_num
  have hhalf : 𝒞        (1 / 2 : ℝ) = -𝒞        2 := by
    rw [one_div, 𝔮           ]
  rw [h16, hhalf]
  have hn_sq : (n : ℝ) = 𝒪         (n : ℝ) * 𝒪         (n : ℝ) := (𝔨                  (by positivity)).symm
  have hgap : B * 𝒪         ((2 * n : ℕ) : ℝ) + 𝒞        3 < (4 / 1000 * 𝒞        2) * (n : ℝ) := by
    have hsq_pos : 1 ≤ 𝒪         (n : ℝ) := by
      rw [𝓱            (by norm_num) (by positivity)]; exact_mod_cast hn1
    have h2n_eq : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [h2n_eq]
    have hmain : B * (2 * 𝒪         (n : ℝ)) + 2 < (2 / 1000) * (𝒪         (n : ℝ) * 𝒪         (n : ℝ)) := by
      nlinarith
    have hBmul : B * 𝒪         (2 * (n : ℝ)) ≤ B * (2 * 𝒪         (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt2 hB0
    have hcoef : (2 / 1000 : ℝ) * (n : ℝ) < (4 / 1000 * 𝒞        2) * (n : ℝ) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    linarith
  have h2n_eq : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have hpsi_n' : 𝒞        (𝓷           (2 * n) : ℝ) ≤
      (2996 / 1000 * 𝒞        2) * (n : ℝ) + B * 𝒪         ((2 * n : ℕ) : ℝ) := by
    have : (1498 / 1000 * 𝒞        2) * ((2 * n : ℕ) : ℝ) = (2996 / 1000 * 𝒞        2) * (n : ℝ) := by
      rw [h2n_eq]; ring
    linarith
  linarith

noncomputable def d_fn (n : ℕ) : ℕ := (𝒜          1 (2 * n)).lcm id

noncomputable def L_fn (n : ℕ) : ℝ :=
  ∑ k ∈ 𝒜          1 n,
    ∑ i ∈ 𝒜          0 (min (k - 1) (n - k)),
      ∑ j ∈ 𝒜          (i + 1) (n - i),
        ((2 * (d_fn n / j) * (n.choose i) ^ 2 : ℕ) : ℝ) * 𝒞        (n + k : ℕ)

noncomputable def z_fn (n : ℕ) : ℕ :=
  ∑ i ∈ 𝒜          0 n, (n.choose i) ^ 2 * ∑ j ∈ 𝒜          1 (n + i), (d_fn n / j)

noncomputable def R_fn (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) / ∏ j ∈ 𝒜          0 n, (x + (j : ℝ))

noncomputable def a_fn (n i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (n.choose i : ℝ)

noncomputable def b_fn (n i : ℕ) : ℝ :=
  2 * ((n.choose i : ℝ) ^ 2) * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ))

noncomputable def F_fn (n : ℕ) (x : ℝ) : ℝ :=
  -(∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / (x + (i : ℝ))) +
    ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        (x + (i : ℝ))

lemma prod_Icc_eq_factorial (m : ℕ) : ∏ k ∈ 𝒜          1 m, (k : ℝ) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [𝓫                        (𝓊                (𝓜           m)), ih, 𝓆                 ]
    push_cast; ring

lemma R_fn_succ (n : ℕ) (x : ℝ) (hx : ∀ j ∈ 𝒜          0 (n + 1), x + (j : ℝ) ≠ 0) :
    R_fn (n + 1) x = R_fn n x - R_fn n (x + 1) := by
  unfold R_fn
  have hprod_shift : ∏ j ∈ 𝒜          0 n, (x + 1 + (j : ℝ)) =
      ∏ j ∈ 𝒜          1 (n + 1), (x + (j : ℝ)) := by
    refine 𝓘               (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro j hj; simp only [mem_Icc] at hj; exact ⟨j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; push_cast; ring
  rw [hprod_shift]
  have h1 : ∏ j ∈ 𝒜          0 (n + 1), (x + (j : ℝ)) =
      (∏ j ∈ 𝒜          0 n, (x + (j : ℝ))) * (x + ((n + 1 : ℕ) : ℝ)) := by
    rw [← 𝓫                        (by omega : 0 ≤ n + 1)]
  have h2 : ∏ j ∈ 𝒜          0 (n + 1), (x + (j : ℝ)) =
      (x + (0 : ℕ)) * ∏ j ∈ 𝒜          1 (n + 1), (x + (j : ℝ)) := by
    have hsplit : 𝒜          0 (n + 1) = insert 0 (𝒜          1 (n + 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, 𝔡                  (by simp)]
  have hp0 : ∏ j ∈ 𝒜          0 n, (x + (j : ℝ)) ≠ 0 :=
    𝒹.mpr                       fun j hj => hx j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
  have hp1 : ∏ j ∈ 𝒜          1 (n + 1), (x + (j : ℝ)) ≠ 0 :=
    𝒹.mpr                       fun j hj => hx j (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hj).2⟩)
  have hpf : ∏ j ∈ 𝒜          0 (n + 1), (x + (j : ℝ)) ≠ 0 :=
    𝒹.mpr                       hx
  rw [div_sub_div _ _ hp0 hp1, div_eq_div_iff hpf (mul_ne_zero hp0 hp1)]
  rw [𝓆                 , 𝓚           , 𝓓           , 𝓙           ]
  have h1' : (∏ j ∈ 𝒜          0 n, (x + (j : ℝ))) * (x + (n : ℝ) + 1) =
      ∏ j ∈ 𝒜          0 (n + 1), (x + (j : ℝ)) := by
    simpa [𝓓           , 𝓙           , add_assoc] using h1.symm
  have h2' : x * ∏ j ∈ 𝒜          1 (n + 1), (x + (j : ℝ)) =
      ∏ j ∈ 𝒜          0 (n + 1), (x + (j : ℝ)) := by
    simpa [Nat.cast_zero, add_zero] using h2.symm
  calc ((n : ℝ) + 1) * (n.factorial : ℝ) *
        ((∏ j ∈ 𝒜          0 n, (x + (j : ℝ))) * ∏ j ∈ 𝒜          1 (n + 1), (x + (j : ℝ)))
      = (n.factorial : ℝ) * (((∏ j ∈ 𝒜          0 n, (x + (j : ℝ))) * (x + (n : ℝ) + 1)) *
          (∏ j ∈ 𝒜          1 (n + 1), (x + (j : ℝ))) -
        (∏ j ∈ 𝒜          0 n, (x + (j : ℝ))) *
          (x * ∏ j ∈ 𝒜          1 (n + 1), (x + (j : ℝ)))) := by ring
    _ = ((n.factorial : ℝ) * ∏ j ∈ 𝒜          1 (n + 1), (x + (j : ℝ)) -
          (∏ j ∈ 𝒜          0 n, (x + (j : ℝ))) * (n.factorial : ℝ)) *
          ∏ j ∈ 𝒜          0 (n + 1), (x + (j : ℝ)) := by rw [h1', h2']; ring

lemma R_eq_sum (n : ℕ) (x : ℝ) (hx : ∀ j ∈ 𝒜          0 n, x + (j : ℝ) ≠ 0) :
    R_fn n x = ∑ i ∈ 𝒜          0 n, a_fn n i / (x + (i : ℝ)) := by
  induction n generalizing x with
  | zero =>
    simp [R_fn, a_fn]
  | succ n ih =>
    rw [R_fn_succ n x hx]
    have hx0 : ∀ j ∈ 𝒜          0 n, x + (j : ℝ) ≠ 0 :=
      fun j hj => hx j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
    have hx1 : ∀ j ∈ 𝒜          0 n, (x + 1) + (j : ℝ) ≠ 0 := by
      intro j hj
      have := hx (j + 1) (mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp hj).2; omega⟩)
      simpa [𝓓           , 𝓙           , add_assoc, add_comm, add_left_comm] using this
    rw [ih x hx0, ih (x + 1) hx1]
    have hshift : ∑ i ∈ 𝒜          0 n, a_fn n i / (x + 1 + (i : ℝ)) =
        ∑ i ∈ 𝒜          1 (n + 1), a_fn n (i - 1) / (x + (i : ℝ)) := by
      refine 𝒳              (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro i hi; simp only [mem_Icc] at hi; exact ⟨i - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; simp only [𝓋                 ]; push_cast; ring_nf
    rw [hshift]
    have hsplit_left : 𝒜          0 n = insert 0 (𝒜          1 n) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hsplit_right : 𝒜          1 (n + 1) = insert (n + 1) (𝒜          1 n) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hsplit_all : 𝒜          0 (n + 1) = insert 0 (insert (n + 1) (𝒜          1 n)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit_left, 𝓍                 (by simp), hsplit_right, 𝓍                 (by simp)]
    rw [hsplit_all, 𝓍                 (by simp), 𝓍                 (by simp)]
    have h0 : a_fn n 0 = a_fn (n + 1) 0 := by simp [a_fn]
    have htop : -a_fn n n = a_fn (n + 1) (n + 1) := by
      simp [a_fn, pow_succ]
    have hmid : ∑ i ∈ 𝒜          1 n, a_fn n i / (x + (i : ℝ)) -
        ∑ i ∈ 𝒜          1 n, a_fn n (i - 1) / (x + (i : ℝ)) =
        ∑ i ∈ 𝒜          1 n, a_fn (n + 1) i / (x + (i : ℝ)) := by
      rw [← 𝒰                     ]
      refine 𝒢                rfl fun i hi => ?_
      simp only [mem_Icc] at hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [← sub_div]
      congr 1
      simp only [a_fn, Nat.succ_sub_one, Nat.choose_succ_succ, 𝓓           , pow_succ]
      ring
    simp only [𝓋                 ]
    rw [← h0, ← htop]
    have hdiv : -a_fn n n / (x + ((n + 1 : ℕ) : ℝ)) = -(a_fn n n / (x + ((n + 1 : ℕ) : ℝ))) := neg_div _ _
    rw [hdiv]
    linarith [hmid]

lemma prod_erase_sub (n i : ℕ) (hi : i ≤ n) :
    ∏ r ∈ (𝒜          0 n).erase i, ((r : ℝ) - (i : ℝ)) =
      (-1 : ℝ) ^ i * (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
  have hsplit : (𝒜          0 n).erase i =
      𝒽          0 i ∪ 𝒜          (i + 1) n := by
    ext r; simp only [mem_erase, mem_Icc, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (𝒽          0 i) (𝒜          (i + 1) n) := by
    rw [𝒷                   ]; intro r hr1 hr2
    simp only [mem_Ico, mem_Icc] at hr1 hr2; omega
  rw [hsplit, 𝓹                 hdisj]
  have hleft : ∏ r ∈ 𝒽          0 i, ((r : ℝ) - (i : ℝ)) = (-1 : ℝ) ^ i * (i.factorial : ℝ) := by
    have hbij : ∏ r ∈ 𝒽          0 i, ((r : ℝ) - (i : ℝ)) =
        ∏ k ∈ 𝒜          1 i, -((k : ℝ)) := by
      refine 𝓘               (fun r _ => i - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Ico, mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Ico] at hr₁ hr₂; omega
      · intro k hk; simp only [mem_Icc] at hk
        exact ⟨i - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [mem_Ico] at hr
        rw [𝓒            hr.2.le]; ring
    rw [hbij, 𝔟              , 𝓔           ]
    simp only [𝓋                 ]
    rw [prod_Icc_eq_factorial]
  have hright : ∏ r ∈ 𝒜          (i + 1) n, ((r : ℝ) - (i : ℝ)) = ((n - i).factorial : ℝ) := by
    have hbij : ∏ r ∈ 𝒜          (i + 1) n, ((r : ℝ) - (i : ℝ)) =
        ∏ k ∈ 𝒜          1 (n - i), (k : ℝ) := by
      refine 𝓘               (fun r _ => r - i) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Icc] at hr₁ hr₂; omega
      · intro k hk; simp only [mem_Icc] at hk
        exact ⟨k + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [mem_Icc] at hr
        rw [𝓒            (by omega)]
    rw [hbij, prod_Icc_eq_factorial]
  rw [hleft, hright]

lemma sum_inv_erase_sub (n i : ℕ) (hi : i ≤ n) :
    ∑ r ∈ (𝒜          0 n).erase i, ((r : ℝ) - (i : ℝ))⁻¹ =
      (harmonic (n - i) : ℝ) - (harmonic i : ℝ) := by
  have hsplit : (𝒜          0 n).erase i =
      𝒽          0 i ∪ 𝒜          (i + 1) n := by
    ext r; simp only [mem_erase, mem_Icc, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (𝒽          0 i) (𝒜          (i + 1) n) := by
    rw [𝒷                   ]; intro r hr1 hr2
    simp only [mem_Ico, mem_Icc] at hr1 hr2; omega
  rw [hsplit, 𝓂                hdisj]
  have hharm (m : ℕ) : (harmonic m : ℝ) = ∑ k ∈ 𝒜          1 m, (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  have hleft : ∑ r ∈ 𝒽          0 i, ((r : ℝ) - (i : ℝ))⁻¹ = -(harmonic i : ℝ) := by
    rw [hharm, ← 𝒸                     ]
    refine 𝒳              (fun r _ => i - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Ico, mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Ico] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_Icc] at hk
      exact ⟨i - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [mem_Ico] at hr
      rw [𝓒            hr.2.le, ← inv_neg]; congr 1; ring
  have hright : ∑ r ∈ 𝒜          (i + 1) n, ((r : ℝ) - (i : ℝ))⁻¹ = (harmonic (n - i) : ℝ) := by
    rw [hharm]
    refine 𝒳              (fun r _ => r - i) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Icc] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_Icc] at hk
      exact ⟨k + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [mem_Icc] at hr
      rw [𝓒            (by omega)]
  rw [hleft, hright]; ring

lemma sum_a_div_sub (n i : ℕ) (hi : i ≤ n) :
    ∑ r ∈ (𝒜          0 n).erase i, a_fn n r / ((r : ℝ) - (i : ℝ)) =
      a_fn n i * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) := by
  let S := (𝒜          0 n).erase i
  let g : ℝ → ℝ := fun x => (n.factorial : ℝ) * ∏ r ∈ S, (x + (r : ℝ))⁻¹
  let h : ℝ → ℝ := fun x => ∑ r ∈ S, a_fn n r / (x + (r : ℝ))
  let x₀ : ℝ := -(i : ℝ)
  have hne : ∀ r ∈ S, x₀ + (r : ℝ) ≠ 0 := by
    intro r hr
    simp only [S, mem_erase, mem_Icc] at hr
    have : (r : ℝ) ≠ (i : ℝ) := 𝓿.ne                  hr.1
    dsimp only [x₀]; intro h0; apply this; linarith
  have hgx₀ : g x₀ = a_fn n i := by
    dsimp only [g, x₀]
    rw [𝓭                      ]
    have hprod : ∏ r ∈ S, (-(i : ℝ) + (r : ℝ)) =
        (-1 : ℝ) ^ i * (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
      convert prod_erase_sub n i hi using 2 with r
      ring
    rw [hprod]
    have hch := 𝓠                                      hi
    have hchR : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hch
    have hif : (i.factorial : ℝ) ≠ 0 := 𝓃.mpr                (𝒾                     i)
    have hnf : ((n - i).factorial : ℝ) ≠ 0 := 𝓃.mpr                (𝒾                     (n - i))
    have hpow : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
    have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [a_fn, ← hchR]
    field_simp [hif, hnf, hpow]
    rw [hsq]; ring
  have hd_prod : HasDerivAt g
      ((n.factorial : ℝ) * ∑ r ∈ S,
        (∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹) * (-((x₀ + (r : ℝ)) ^ 2)⁻¹)) x₀ := by
    have h1 : ∀ r ∈ S, HasDerivAt (fun x : ℝ => (x + (r : ℝ))⁻¹) (-((x₀ + (r : ℝ)) ^ 2)⁻¹) x₀ := by
      intro r hr
      have ha : HasDerivAt (fun x : ℝ => x + (r : ℝ)) 1 x₀ := (hasDerivAt_id x₀).add_const (r : ℝ)
      refine (ha.inv (hne r hr)).congr_deriv ?_
      ring
    have hp := HasDerivAt.finsetProd h1
    have hp' : HasDerivAt (fun x => ∏ r ∈ S, (x + (r : ℝ))⁻¹)
        (∑ r ∈ S, (∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹) * (-((x₀ + (r : ℝ)) ^ 2)⁻¹)) x₀ := by
      refine (hp.congr_of_eventuallyEq (𝒬                           fun x => by simp)).congr_deriv ?_
      simp [smul_eq_mul]
    exact hp'.const_mul (n.factorial : ℝ)
  have hderiv_val : (n.factorial : ℝ) * ∑ r ∈ S,
      (∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹) * (-((x₀ + (r : ℝ)) ^ 2)⁻¹) =
      a_fn n i * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) := by
    have hterm : ∀ r ∈ S,
        (∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹) * (-((x₀ + (r : ℝ)) ^ 2)⁻¹) =
          -(∏ s ∈ S, (x₀ + (s : ℝ))⁻¹) * (x₀ + (r : ℝ))⁻¹ := by
      intro r hr
      have hpr : ∏ s ∈ S, (x₀ + (s : ℝ))⁻¹ = (x₀ + (r : ℝ))⁻¹ * ∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹ :=
        (𝓰                     S _ hr).symm
      rw [hpr]
      have hnr := hne r hr
      field_simp [hnr]
    rw [𝒢                rfl hterm, ← 𝒶             ]
    have hsum : ∑ r ∈ S, (x₀ + (r : ℝ))⁻¹ = (harmonic (n - i) : ℝ) - (harmonic i : ℝ) := by
      convert sum_inv_erase_sub n i hi using 2 with r
      dsimp only [x₀]; ring
    rw [hsum]
    calc (n.factorial : ℝ) * (-(∏ s ∈ S, (x₀ + (s : ℝ))⁻¹) * ((harmonic (n - i) : ℝ) - (harmonic i : ℝ)))
        = g x₀ * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) := by dsimp only [g]; ring
      _ = a_fn n i * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) := by rw [hgx₀]
  rw [hderiv_val] at hd_prod
  have hge : g =ᶠ[𝓝 x₀] fun x => a_fn n i + (x + (i : ℝ)) * h x := by
    have hmem : Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) ∈ 𝓝 x₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with x hx
    by_cases hxi : x = x₀
    · subst hxi; simp [hgx₀, x₀]
    · have hne_all : ∀ j ∈ 𝒜          0 n, x + (j : ℝ) ≠ 0 := by
        intro j hj
        by_cases hji : j = i
        · subst hji; intro h0; apply hxi; dsimp only [x₀]; linarith
        · have hdiff : |(j : ℝ) - (i : ℝ)| ≥ 1 := by
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          have hxabs : |x - x₀| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
          intro h0
          have : x - x₀ = -((j : ℝ) - (i : ℝ)) := by dsimp only [x₀]; linarith
          rw [this, abs_neg] at hxabs
          linarith
      have hR := R_eq_sum n x hne_all
      have hi_mem : i ∈ 𝒜          0 n := mem_Icc.mpr ⟨𝓜           i, hi⟩
      have hprod_split : ∏ j ∈ 𝒜          0 n, (x + (j : ℝ)) =
          (x + (i : ℝ)) * ∏ r ∈ S, (x + (r : ℝ)) := (𝓰                     _ _ hi_mem).symm
      have hsum_split : ∑ j ∈ 𝒜          0 n, a_fn n j / (x + (j : ℝ)) =
          a_fn n i / (x + (i : ℝ)) + h x := (𝓳                    _ _ hi_mem).symm
      have hxi0 : x + (i : ℝ) ≠ 0 := hne_all i hi_mem
      have hgx : g x = (x + (i : ℝ)) * R_fn n x := by
        dsimp only [g, R_fn]
        rw [hprod_split, 𝓭                      ]
        have hpS : ∏ r ∈ S, (x + (r : ℝ)) ≠ 0 :=
          𝒹.mpr                       fun r hr => hne_all r (𝓮                       hr)
        field_simp [hxi0, hpS]
      rw [hgx, hR, hsum_split]
      field_simp [hxi0]
  have hd_h : ∃ h', HasDerivAt h h' x₀ := by
    refine ⟨∑ r ∈ S, a_fn n r * (-((x₀ + (r : ℝ)) ^ 2)⁻¹), ?_⟩
    have h1 : ∀ r ∈ S, HasDerivAt (fun x : ℝ => a_fn n r / (x + (r : ℝ)))
        (a_fn n r * (-((x₀ + (r : ℝ)) ^ 2)⁻¹)) x₀ := by
      intro r hr
      have ha : HasDerivAt (fun x : ℝ => x + (r : ℝ)) 1 x₀ := (hasDerivAt_id x₀).add_const (r : ℝ)
      have hi' := (ha.inv (hne r hr)).const_mul (a_fn n r)
      refine (hi'.congr_of_eventuallyEq (𝒬                           fun x => ?_)).congr_deriv ?_
      · dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv]
      · ring
    exact HasDerivAt.fun_sum h1
  obtain ⟨h', hh'⟩ := hd_h
  have hd_rhs : HasDerivAt (fun x => a_fn n i + (x + (i : ℝ)) * h x) (h x₀) x₀ := by
    have h1 : HasDerivAt (fun x => x + (i : ℝ)) 1 x₀ := (hasDerivAt_id x₀).add_const (i : ℝ)
    have h2 := h1.mul hh'
    have hzero : x₀ + (i : ℝ) = 0 := by dsimp only [x₀]; ring
    have h2' : HasDerivAt (fun x => (x + (i : ℝ)) * h x) (h x₀) x₀ := by
      refine (h2.congr_of_eventuallyEq (𝒬                           fun _ => rfl)).congr_deriv ?_
      rw [hzero]; ring
    exact h2'.const_add (a_fn n i)
  have hd_rhs' : HasDerivAt g (h x₀) x₀ := hd_rhs.congr_of_eventuallyEq hge
  have heq := hd_rhs'.unique hd_prod
  convert heq using 1
  dsimp only [h, x₀]
  refine 𝒢                rfl fun r _ => ?_
  ring

lemma R_sq_eq (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (R_fn n x) ^ 2 =
      (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / (x + (i : ℝ)) ^ 2) +
      ∑ i ∈ 𝒜          0 n, b_fn n i / (x + (i : ℝ)) := by
  have hne : ∀ j ∈ 𝒜          0 n, x + (j : ℝ) ≠ 0 := fun j _ => by positivity
  rw [R_eq_sum n x hne, sq, 𝒵             ]
  have h1 : ∑ i ∈ 𝒜          0 n, (a_fn n i / (x + (i : ℝ))) *
      (∑ r ∈ 𝒜          0 n, a_fn n r / (x + (r : ℝ))) =
      (∑ i ∈ 𝒜          0 n, (a_fn n i / (x + (i : ℝ))) ^ 2) +
      ∑ i ∈ 𝒜          0 n, ∑ r ∈ (𝒜          0 n).erase i,
        (a_fn n i / (x + (i : ℝ))) * (a_fn n r / (x + (r : ℝ))) := by
    rw [← 𝒻                     ]
    refine 𝒢                rfl fun i hi => ?_
    rw [𝒶             , ← 𝓳                    _ _ hi, sq]
  rw [h1]
  have hdiag : ∑ i ∈ 𝒜          0 n, (a_fn n i / (x + (i : ℝ))) ^ 2 =
      ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / (x + (i : ℝ)) ^ 2 := by
    refine 𝒢                rfl fun i _ => ?_
    rw [div_pow, a_fn, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  rw [hdiag]
  congr 1
  have hoff_pf : ∀ i ∈ 𝒜          0 n, ∀ r ∈ (𝒜          0 n).erase i,
      (a_fn n i / (x + (i : ℝ))) * (a_fn n r / (x + (r : ℝ))) =
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (i : ℝ))) -
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (r : ℝ))) := by
    intro i hi r hr
    have hri : (r : ℝ) - (i : ℝ) ≠ 0 := by
      have : r ≠ i := (mem_erase.mp hr).1
      exact sub_ne_zero.mpr (𝓿.ne                  this)
    have hxi : x + (i : ℝ) ≠ 0 := hne i hi
    have hxr : x + (r : ℝ) ≠ 0 := hne r (𝓮                       hr)
    field_simp [hri, hxi, hxr]
    ring
  have hoff_split : ∑ i ∈ 𝒜          0 n, ∑ r ∈ (𝒜          0 n).erase i,
        (a_fn n i / (x + (i : ℝ))) * (a_fn n r / (x + (r : ℝ))) =
      (∑ i ∈ 𝒜          0 n, ∑ r ∈ (𝒜          0 n).erase i,
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (i : ℝ)))) -
      (∑ i ∈ 𝒜          0 n, ∑ r ∈ (𝒜          0 n).erase i,
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (r : ℝ)))) := by
    rw [← 𝒰                     ]
    refine 𝒢                rfl fun i hi => ?_
    rw [← 𝒰                     ]
    exact 𝒢                rfl fun r hr => hoff_pf i hi r hr
  rw [hoff_split]
  have hswap : (∑ i ∈ 𝒜          0 n, ∑ r ∈ (𝒜          0 n).erase i,
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (r : ℝ)))) =
      -(∑ i ∈ 𝒜          0 n, ∑ r ∈ (𝒜          0 n).erase i,
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (i : ℝ)))) := by
    have h1' : ∀ f : ℕ → ℕ → ℝ,
        ∑ i ∈ 𝒜          0 n, ∑ r ∈ (𝒜          0 n).erase i, f i r =
        ∑ p ∈ (𝒜          0 n ×ˢ 𝒜          0 n).filter (fun p => p.1 ≠ p.2), f p.1 p.2 := by
      intro f
      rw [𝒴                , 𝓢                 ]
      refine 𝒢                rfl fun i _ => ?_
      rw [← 𝒴                ]
      congr 1; ext r; simp only [mem_erase, mem_filter]; tauto
    rw [h1', h1', ← 𝒸                     ]
    refine 𝒳              (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p₁ _ p₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro p hp; simp only [mem_filter, mem_product] at hp
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩
    · intro p _; dsimp only
      have : (p.1 : ℝ) - (p.2 : ℝ) = -((p.2 : ℝ) - (p.1 : ℝ)) := by ring
      rw [this, div_neg]; ring
  rw [hswap, sub_neg_eq_add, ← two_mul, 𝒶             ]
  refine 𝒢                rfl fun i hi => ?_
  have hinner : ∑ r ∈ (𝒜          0 n).erase i,
      (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (i : ℝ))) =
      (a_fn n i / (x + (i : ℝ))) * ∑ r ∈ (𝒜          0 n).erase i, a_fn n r / ((r : ℝ) - (i : ℝ)) := by
    rw [𝒶             ]
    refine 𝒢                rfl fun r _ => ?_
    ring
  rw [hinner, sum_a_div_sub n i (mem_Icc.mp hi).2]
  have ha2 : (a_fn n i) ^ 2 = (n.choose i : ℝ) ^ 2 := by
    rw [a_fn, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
  rw [b_fn]
  have : 2 * (a_fn n i / (x + (i : ℝ)) * (a_fn n i * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)))) =
      2 * (a_fn n i) ^ 2 * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) / (x + (i : ℝ)) := by ring
  rw [this, ha2]

lemma b_fn_symm (n i : ℕ) (hi : i ≤ n) : b_fn n (n - i) = -b_fn n i := by
  unfold b_fn
  rw [𝔎               hi, 𝓗                hi]
  ring

lemma sum_b_eq_zero (n : ℕ) : ∑ i ∈ 𝒜          0 n, b_fn n i = 0 := by
  have hrev : ∑ i ∈ 𝒜          0 n, b_fn n i = ∑ i ∈ 𝒜          0 n, b_fn n (n - i) := by
    refine 𝒳              (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
    · intro j hj; simp only [mem_Icc] at hj; exact ⟨n - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [𝓗                (mem_Icc.mp hi).2]
  have hneg : ∑ i ∈ 𝒜          0 n, b_fn n (n - i) = -∑ i ∈ 𝒜          0 n, b_fn n i := by
    rw [← 𝒸                     ]
    exact 𝒢                rfl fun i hi => b_fn_symm n i (mem_Icc.mp hi).2
  linarith

lemma sum_choose_sq (n : ℕ) : ∑ i ∈ 𝒜          0 n, (n.choose i) ^ 2 = (2 * n).choose n := by
  have h := Nat.add_choose_eq n n n
  rw [← Nat.two_mul] at h
  have h1 : 𝒜          0 n = 𝓯            (n + 1) := by
    ext k; simp only [mem_Icc, mem_range]; omega
  rw [h1, h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * n.choose j)]
  refine 𝒢                rfl fun i hi => ?_
  rw [sq, 𝔎               (Nat.lt_succ_iff.mp (mem_range.mp hi))]

lemma sum_mul_b_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ 𝒜          0 n, (i : ℝ) * b_fn n i = ∑ i ∈ 𝒜          0 n, (n.choose i : ℝ) ^ 2 := by
  have h_id : ∀ x : ℝ, 0 < x →
      x ^ 2 * (R_fn n x) ^ 2 =
        (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * (x / (x + (i : ℝ))) ^ 2) -
        ∑ i ∈ 𝒜          0 n, (i : ℝ) * b_fn n i * (x / (x + (i : ℝ))) := by
    intro x hx
    rw [R_sq_eq n x hx, mul_add]
    have h1 : x ^ 2 * ∑ i ∈ 𝒜          0 n, (n.choose i : ℝ) ^ 2 / (x + (i : ℝ)) ^ 2 =
        ∑ i ∈ 𝒜          0 n, (n.choose i : ℝ) ^ 2 * (x / (x + (i : ℝ))) ^ 2 := by
      rw [𝒶             ]; refine 𝒢                rfl fun i _ => ?_; rw [div_pow]; ring
    have h2 : x ^ 2 * ∑ i ∈ 𝒜          0 n, b_fn n i / (x + (i : ℝ)) =
        -(∑ i ∈ 𝒜          0 n, (i : ℝ) * b_fn n i * (x / (x + (i : ℝ)))) := by
      have hz : ∑ i ∈ 𝒜          0 n, b_fn n i / x = 0 := by
        rw [← 𝓑             , sum_b_eq_zero, zero_div]
      calc x ^ 2 * ∑ i ∈ 𝒜          0 n, b_fn n i / (x + (i : ℝ))
          = x ^ 2 * (∑ i ∈ 𝒜          0 n, b_fn n i / (x + (i : ℝ)) - ∑ i ∈ 𝒜          0 n, b_fn n i / x) := by
            rw [hz, sub_zero]
        _ = ∑ i ∈ 𝒜          0 n, x ^ 2 * (b_fn n i / (x + (i : ℝ)) - b_fn n i / x) := by
            rw [← 𝒰                     , 𝒶             ]
        _ = -(∑ i ∈ 𝒜          0 n, (i : ℝ) * b_fn n i * (x / (x + (i : ℝ)))) := by
            rw [← 𝒸                     ]
            refine 𝒢                rfl fun i _ => ?_
            have hx0 : x ≠ 0 := hx.ne'
            have hxi : x + (i : ℝ) ≠ 0 := by positivity
            field_simp [hx0, hxi]; ring
    rw [h1, h2]; ring
  have hLHS : Tendsto (fun x : ℝ => x ^ 2 * (R_fn n x) ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ x : ℝ, 1 ≤ x → |x ^ 2 * (R_fn n x) ^ 2| ≤ ((n.factorial : ℝ) ^ 2) / x ^ 2 := by
      intro x hx
      rw [abs_of_nonneg (by positivity)]
      unfold R_fn
      have hprod_ge : x ^ (n + 1) ≤ ∏ j ∈ 𝒜          0 n, (x + (j : ℝ)) := by
        calc x ^ (n + 1) = ∏ _j ∈ 𝒜          0 n, x := by simp [𝓔           ]
          _ ≤ ∏ j ∈ 𝒜          0 n, (x + (j : ℝ)) :=
            𝓶                   (fun _ _ => by linarith) (fun j _ => by linarith [𝓈               (α := ℝ) j])
      have hprod_pos : 0 < ∏ j ∈ 𝒜          0 n, (x + (j : ℝ)) :=
        𝔞               fun j _ => by positivity
      have hR : R_fn n x ≤ (n.factorial : ℝ) / x ^ (n + 1) := by
        unfold R_fn
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
      have hR0 : 0 ≤ R_fn n x := div_nonneg (by positivity) hprod_pos.le
      have hsq : (R_fn n x) ^ 2 ≤ ((n.factorial : ℝ) / x ^ (n + 1)) ^ 2 :=
        pow_le_pow_left₀ hR0 hR 2
      calc x ^ 2 * ((n.factorial : ℝ) / ∏ j ∈ 𝒜          0 n, (x + (j : ℝ))) ^ 2
          ≤ x ^ 2 * ((n.factorial : ℝ) / x ^ (n + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (n.factorial : ℝ) ^ 2 / x ^ (2 * n) := by
            rw [div_pow, ← pow_mul]
            have hx0 : x ≠ 0 := by linarith
            have : (n + 1) * 2 = 2 + 2 * n := by ring
            rw [this, pow_add]
            field_simp [hx0]
        _ ≤ (n.factorial : ℝ) ^ 2 / x ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_right₀ hx (by omega)
    have ht0 : Tendsto (fun x : ℝ => ((n.factorial : ℝ) ^ 2) / x ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul ((n.factorial : ℝ) ^ 2)
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simpa [𝔃               ] using hbound x hx
  have hdiv_tendsto (i : ℕ) : Tendsto (fun x : ℝ => x / (x + (i : ℝ))) atTop (𝓝 1) := by
    have h1 : (fun x : ℝ => x / (x + (i : ℝ))) =ᶠ[atTop] fun x => (1 + (i : ℝ) * x⁻¹)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx0 : x ≠ 0 := hx.ne'
      have hxi : x + (i : ℝ) ≠ 0 := by positivity
      field_simp [hx0, hxi]
    refine Tendsto.congr' h1.symm ?_
    have hlim : Tendsto (fun x : ℝ => 1 + (i : ℝ) * x⁻¹) atTop (𝓝 (1 + (i : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (i : ℝ))
    have hlim' : Tendsto (fun x : ℝ => (1 + (i : ℝ) * x⁻¹)⁻¹) atTop (𝓝 ((1 + (i : ℝ) * 0)⁻¹)) :=
      hlim.inv₀ (by norm_num)
    simpa using hlim'
  have hRHS : Tendsto (fun x : ℝ =>
      (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * (x / (x + (i : ℝ))) ^ 2) -
      ∑ i ∈ 𝒜          0 n, (i : ℝ) * b_fn n i * (x / (x + (i : ℝ)))) atTop
      (𝓝 ((∑ i ∈ 𝒜          0 n, (n.choose i : ℝ) ^ 2) - ∑ i ∈ 𝒜          0 n, (i : ℝ) * b_fn n i)) := by
    refine Tendsto.sub ?_ ?_
    · refine tendsto_finsetSum _ fun i _ => ?_
      simpa using ((hdiv_tendsto i).pow 2).const_mul ((n.choose i : ℝ) ^ 2)
    · refine tendsto_finsetSum _ fun i _ => ?_
      simpa using (hdiv_tendsto i).const_mul ((i : ℝ) * b_fn n i)
  have hRHS' : Tendsto (fun x : ℝ => x ^ 2 * (R_fn n x) ^ 2) atTop
      (𝓝 ((∑ i ∈ 𝒜          0 n, (n.choose i : ℝ) ^ 2) - ∑ i ∈ 𝒜          0 n, (i : ℝ) * b_fn n i)) :=
    hRHS.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (h_id x hx).symm)
  have heq := tendsto_nhds_unique hLHS hRHS'
  linarith

lemma hasDerivAt_F (n : ℕ) (x : ℝ) (hx : 0 < x) : HasDerivAt (F_fn n) ((R_fn n x) ^ 2) x := by
  rw [R_sq_eq n x hx]
  unfold F_fn
  have h1 : HasDerivAt (fun t : ℝ => ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / (t + (i : ℝ)))
      (∑ i ∈ 𝒜          0 n, -((n.choose i : ℝ) ^ 2) / (x + (i : ℝ)) ^ 2) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hxi : x + (i : ℝ) ≠ 0 := by positivity
    have ha : HasDerivAt (fun t : ℝ => t + (i : ℝ)) 1 x := (hasDerivAt_id x).add_const (i : ℝ)
    have hi' := (ha.inv hxi).const_mul ((n.choose i : ℝ) ^ 2)
    refine (hi'.congr_of_eventuallyEq (𝒬                           fun t => ?_)).congr_deriv ?_
    · dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv]
    · ring
  have h1neg : HasDerivAt (fun t : ℝ => -(∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / (t + (i : ℝ))))
      (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / (x + (i : ℝ)) ^ 2) x := by
    refine (h1.neg.congr_of_eventuallyEq (𝒬                           fun _ => rfl)).congr_deriv ?_
    rw [← 𝒸                     ]
    refine 𝒢                rfl fun i _ => ?_; ring
  have h2 : HasDerivAt (fun t : ℝ => ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        (t + (i : ℝ)))
      (∑ i ∈ 𝒜          0 n, b_fn n i / (x + (i : ℝ))) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hxi : x + (i : ℝ) ≠ 0 := by positivity
    have ha : HasDerivAt (fun t : ℝ => t + (i : ℝ)) 1 x := (hasDerivAt_id x).add_const (i : ℝ)
    have hl := (ha.log hxi).const_mul (b_fn n i)
    refine (hl.congr_of_eventuallyEq (𝒬                           fun _ => rfl)).congr_deriv ?_
    ring
  exact h1neg.add h2

noncomputable def A_fn (n M : ℕ) : ℝ :=
  ∑ m ∈ 𝒜          (n + 1) M, ∫ x in (m : ℝ)..(M : ℝ), (R_fn n x) ^ 2

lemma continuousOn_R_sq (n : ℕ) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun x => (R_fn n x) ^ 2) (Set.Icc a b) := by
  have hR : ContinuousOn (R_fn n) (Set.Icc a b) := by
    unfold R_fn
    refine continuousOn_const.div ?_ ?_
    · exact continuousOn_finsetProd _ fun j _ => continuousOn_id.add continuousOn_const
    · intro x hx
      refine 𝒹.mpr                       fun j _ => ?_
      have : 0 < x := lt_of_lt_of_le ha hx.1
      positivity
  exact hR.pow 2

lemma A_fn_nonneg (n M : ℕ) : 0 ≤ A_fn n M := by
  unfold A_fn
  refine 𝔛                 fun m hm => ?_
  have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
  exact intervalIntegral.integral_nonneg hmM fun x _ => sq_nonneg _

lemma A_fn_le (n M : ℕ) (hn : 1 ≤ n) (hM : n + 1 ≤ M) :
    A_fn n M ≤ 3 / (16 : ℝ) ^ n := by
  have h_int_split : ∀ m ∈ 𝒜          (n + 1) M,
      ∫ x in (m : ℝ)..(M : ℝ), (R_fn n x) ^ 2 =
        ∑ k ∈ 𝒽          m M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 := by
    intro m hm
    have hm_low : n + 1 ≤ m := (mem_Icc.mp hm).1
    have hmM : m ≤ M := (mem_Icc.mp hm).2
    obtain ⟨d, hd⟩ := 𝓲                       hmM
    subst hd
    clear hM hm hmM
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, 𝓬                       (by omega : m ≤ m + d)]
      rw [← ih]
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hmd0 : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + d by omega)
      have h1 : IntervalIntegrable (fun x => (R_fn n x) ^ 2) 𝒲                    (m : ℝ) ((m + d : ℕ) : ℝ) :=
        (continuousOn_R_sq n (m : ℝ) ((m + d : ℕ) : ℝ) hm0).intervalIntegrable_of_Icc (by push_cast; linarith)
      have h2 : IntervalIntegrable (fun x => (R_fn n x) ^ 2) 𝒲                    ((m + d : ℕ) : ℝ) ((m + d + 1 : ℕ) : ℝ) :=
        (continuousOn_R_sq n _ _ hmd0).intervalIntegrable_of_Icc (by push_cast; linarith)
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hA_swap : A_fn n M =
      ∑ k ∈ 𝒽          (n + 1) M, ((k - n : ℕ) : ℝ) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 := by
    unfold A_fn
    rw [𝒢                rfl h_int_split]
    have hcomm' : ∑ m ∈ 𝒜          (n + 1) M, ∑ k ∈ 𝒽          m M,
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 =
        ∑ k ∈ 𝒽          (n + 1) M, ∑ _m ∈ 𝒜          (n + 1) k,
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 := by
      trans ∑ p ∈ (𝒜          (n + 1) M ×ˢ 𝒽          (n + 1) M).filter (fun p => p.1 ≤ p.2),
            ∫ x in (p.2 : ℝ)..((p.2 + 1 : ℕ) : ℝ), (R_fn n x) ^ 2
      · rw [𝒴                , 𝓢                 ]
        refine 𝒢                rfl fun m hm => ?_
        rw [← 𝒴                ]
        congr 1; ext k; simp only [mem_Ico, mem_filter, mem_Icc] at hm ⊢; omega
      · rw [𝒴                , 𝓪                       ]
        refine 𝒢                rfl fun k hk => ?_
        rw [← 𝒴                ]
        congr 1; ext m; simp only [mem_Ico, mem_filter, mem_Icc] at hk ⊢; omega
    rw [hcomm']
    refine 𝒢                rfl fun k hk => ?_
    rw [𝓦               , 𝓔           , nsmul_eq_mul]
    have hkn : n + 1 ≤ k := (mem_Ico.mp hk).1
    congr 2; omega
  have hA_le_int : A_fn n M ≤ ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 := by
    rw [hA_swap]
    have hterm_le : ∀ k ∈ 𝒽          (n + 1) M,
        ((k - n : ℕ) : ℝ) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 ≤
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 := by
      intro k hk
      rw [← intervalIntegral.integral_const_mul]
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (mem_Ico.mp hk).1; omega)
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hc1 : IntervalIntegrable (fun x => ((k - n : ℕ) : ℝ) * (R_fn n x) ^ 2) 𝒲                    (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        ((continuousOn_R_sq n (k : ℝ) ((k + 1 : ℕ) : ℝ) hk0).const_mul _).intervalIntegrable_of_Icc hle
      have hc2 : IntervalIntegrable (fun x => (x - (n : ℝ)) * (R_fn n x) ^ 2) 𝒲                    (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        ((continuousOn_id.sub continuousOn_const).mul (continuousOn_R_sq n (k : ℝ) ((k + 1 : ℕ) : ℝ) hk0)).intervalIntegrable_of_Icc hle
      refine intervalIntegral.integral_mono_on hle hc1 hc2 fun x hx => ?_
      have hkn : n ≤ k := by have := (mem_Ico.mp hk).1; omega
      have hsub : ((k - n : ℕ) : ℝ) ≤ x - (n : ℝ) := by
        rw [𝓒            hkn]; linarith [hx.1]
      exact mul_le_mul_of_nonneg_right hsub (sq_nonneg _)
    calc ∑ k ∈ 𝒽          (n + 1) M, ((k - n : ℕ) : ℝ) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2
        ≤ ∑ k ∈ 𝒽          (n + 1) M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 :=
          𝓌                 hterm_le
      _ = ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 := by
          obtain ⟨d, hd⟩ := 𝓲                       hM
          subst hd
          clear h_int_split hA_swap hterm_le
          induction d with
          | zero => simp
          | succ d ih =>
            rw [← add_assoc, 𝓬                       (by omega : n + 1 ≤ n + 1 + d), ih (by omega)]
            have h0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have h0' : (0 : ℝ) < ((n + 1 + d : ℕ) : ℝ) := by positivity
            have h1 : IntervalIntegrable (fun x => (x - (n : ℝ)) * (R_fn n x) ^ 2) 𝒲                   
                ((n + 1 : ℕ) : ℝ) ((n + 1 + d : ℕ) : ℝ) :=
              ((continuousOn_id.sub continuousOn_const).mul
                (continuousOn_R_sq n _ _ h0)).intervalIntegrable_of_Icc (by push_cast; linarith)
            have h2 : IntervalIntegrable (fun x => (x - (n : ℝ)) * (R_fn n x) ^ 2) 𝒲                   
                ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ) :=
              ((continuousOn_id.sub continuousOn_const).mul
                (continuousOn_R_sq n _ _ h0')).intervalIntegrable_of_Icc (by push_cast; linarith)
            exact intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hR_bound : ∀ x : ℝ, ((n + 1 : ℕ) : ℝ) ≤ x →
      (R_fn n x) ^ 2 ≤ (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2) := by
    intro x hx
    have hxpos : 0 < x := by linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]
    have hprod_le : ∏ j ∈ 𝒜          0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) / (x + (j : ℝ)) ≤
        ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (n + 1) := by
      calc ∏ j ∈ 𝒜          0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) / (x + (j : ℝ))
          ≤ ∏ _j ∈ 𝒜          0 n, ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) := by
            refine 𝓶                   (fun j _ => by positivity) (fun j hj => ?_)
            have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hj).2
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast at hx ⊢
            nlinarith
        _ = ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (n + 1) := by simp [𝓔           , ← div_pow]
    have hR_ratio : R_fn n x = R_fn n ((n + 1 : ℕ) : ℝ) *
        ∏ j ∈ 𝒜          0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) / (x + (j : ℝ)) := by
      unfold R_fn
      rw [𝔢                      ]
      have hp1 : ∏ j ∈ 𝒜          0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) ≠ 0 :=
        𝒹.mpr                       fun j _ => by positivity
      have hp2 : ∏ j ∈ 𝒜          0 n, (x + (j : ℝ)) ≠ 0 :=
        𝒹.mpr                       fun j _ => by positivity
      field_simp [hp1, hp2]
    have hR0 : 0 ≤ R_fn n ((n + 1 : ℕ) : ℝ) := by
      unfold R_fn; exact div_nonneg (by positivity) (𝓣                  fun j _ => by positivity)
    have hRx0 : 0 ≤ R_fn n x := by
      unfold R_fn; exact div_nonneg (by positivity) (𝓣                  fun j _ => by positivity)
    have h1 : R_fn n x ≤ R_fn n ((n + 1 : ℕ) : ℝ) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (n + 1) := by
      rw [hR_ratio]; exact mul_le_mul_of_nonneg_left hprod_le hR0
    have h2 := pow_le_pow_left₀ hRx0 h1 2
    simpa [mul_pow, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring] using h2
  have hG_int : ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ),
      (x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2) ≤ 3 := by
    let c : ℝ := (2 * (n : ℝ) + 1) ^ (2 * n + 2)
    let G : ℝ → ℝ := fun x =>
      c * (-(1 / ((2 * n : ℝ) * (x + (n : ℝ)) ^ (2 * n))) +
        (2 * (n : ℝ)) / ((2 * (n : ℝ) + 1) * (x + (n : ℝ)) ^ (2 * n + 1)))
    have hderiv : ∀ x ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) (M : ℝ),
        HasDerivAt G ((x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by exact_mod_cast hM)] at hx
      have hxn : 0 < x + (n : ℝ) := by
        have : ((n + 1 : ℕ) : ℝ) ≤ x := hx.1
        push_cast at this; linarith [𝓈               (α := ℝ) n]
      have hxn0 : x + (n : ℝ) ≠ 0 := hxn.ne'
      have h2n0 : (2 * n : ℝ) ≠ 0 := by positivity
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have ha : HasDerivAt (fun t => t + (n : ℝ)) 1 x := (hasDerivAt_id x).add_const (n : ℝ)
      have hp1 : HasDerivAt (fun t => (t + (n : ℝ)) ^ (2 * n)) ((2 * n : ℕ) * (x + (n : ℝ)) ^ (2 * n - 1) * 1) x :=
        ha.pow (2 * n)
      have hp2 : HasDerivAt (fun t => (t + (n : ℝ)) ^ (2 * n + 1)) ((2 * n + 1 : ℕ) * (x + (n : ℝ)) ^ (2 * n) * 1) x :=
        ha.pow (2 * n + 1)
      have hinv1 := (hp1.const_mul (2 * n : ℝ)).inv (mul_ne_zero h2n0 (pow_ne_zero _ hxn0))
      have hinv2 := (hp2.const_mul (2 * (n : ℝ) + 1)).inv (mul_ne_zero h2n1 (pow_ne_zero _ hxn0))
      have hG1 : HasDerivAt (fun t => -(1 / ((2 * n : ℝ) * (t + (n : ℝ)) ^ (2 * n))))
          (1 / (x + (n : ℝ)) ^ (2 * n + 1)) x := by
        refine (hinv1.neg.congr_of_eventuallyEq (𝒬                           fun t => ?_)).congr_deriv ?_
        · dsimp only [Pi.neg_apply, Pi.inv_apply]; rw [one_div]
        · set k := 2 * n - 1
          have hk : 2 * n = k + 1 := by omega
          have hkR : (k : ℝ) = 2 * (n : ℝ) - 1 := by
            have : (k : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast hk.symm
            linarith
          rw [hk]
          push_cast
          field_simp [h2n0, hxn0]
          rw [hkR]; ring
      have hG2 : HasDerivAt (fun t => (2 * (n : ℝ)) / ((2 * (n : ℝ) + 1) * (t + (n : ℝ)) ^ (2 * n + 1)))
          (-(2 * (n : ℝ)) / (x + (n : ℝ)) ^ (2 * n + 2)) x := by
        refine ((hinv2.const_mul (2 * (n : ℝ))).congr_of_eventuallyEq (𝒬                           fun t => ?_)).congr_deriv ?_
        · dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv]
        · push_cast
          field_simp [h2n1, hxn0]
          rw [show (x + (n : ℝ)) ^ (2 * n + 2) = (x + (n : ℝ)) ^ (2 * n) * (x + (n : ℝ)) ^ 2 by rw [← pow_add]]
          rw [show ((x + (n : ℝ)) ^ (2 * n + 1)) ^ 2 = (x + (n : ℝ)) ^ (2 * n) * (x + (n : ℝ)) ^ (2 * n) * (x + (n : ℝ)) ^ 2 by
            rw [pow_succ]; ring]
          ring
      have hG := (hG1.add hG2).const_mul c
      refine (hG.congr_of_eventuallyEq (𝒬                           fun _ => rfl)).congr_deriv ?_
      dsimp only [c]
      rw [div_pow]
      have : (x + (n : ℝ)) ^ (2 * n + 2) = (x + (n : ℝ)) ^ (2 * n + 1) * (x + (n : ℝ)) := by rw [pow_succ]
      field_simp [hxn0]
      rw [this]; ring
    have hint_g : IntervalIntegrable (fun x => (x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2))
        𝒲                    ((n + 1 : ℕ) : ℝ) (M : ℝ) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hM) ?_
      refine (continuousOn_id.sub continuousOn_const).mul ?_
      refine (continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_).pow _
      intro x hx; have : ((n + 1 : ℕ) : ℝ) ≤ x := hx.1; push_cast at this; dsimp; linarith [𝓈               (α := ℝ) n]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    have hGM : G (M : ℝ) ≤ 0 := by
      dsimp only [G, c]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have hMn : (2 * (n : ℝ) + 1) ≤ (M : ℝ) + (n : ℝ) := by
        have : (n + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have hMn_pos : 0 < (M : ℝ) + (n : ℝ) := by positivity
      have h2n_pos : 0 < (2 * n : ℝ) := by positivity
      have h2n1_pos : 0 < (2 * (n : ℝ) + 1) := by positivity
      rw [neg_add_le_iff_le_add, add_zero]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [pow_succ]
      have hquad : (2 * (n : ℝ)) * (2 * (n : ℝ)) ≤ (2 * (n : ℝ) + 1) * ((M : ℝ) + (n : ℝ)) := by nlinarith
      have hpow_pos : 0 ≤ ((M : ℝ) + (n : ℝ)) ^ (2 * n) := by positivity
      nlinarith
    have hGn1 : -G ((n + 1 : ℕ) : ℝ) ≤ 3 := by
      dsimp only [G, c]
      have hsum : ((n + 1 : ℕ) : ℝ) + (n : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
      rw [hsum]
      have h2n0 : (2 * n : ℝ) ≠ 0 := by positivity
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hval : -((2 * (n : ℝ) + 1) ^ (2 * n + 2) *
          (-(1 / ((2 * n : ℝ) * (2 * (n : ℝ) + 1) ^ (2 * n))) +
            2 * (n : ℝ) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * n + 1)))) =
          (4 * (n : ℝ) + 1) / (2 * (n : ℝ)) := by
        field_simp [h2n0, h2n1]
        rw [show (2 * (n : ℝ) + 1) ^ (2 * n + 1) = (2 * (n : ℝ) + 1) ^ (2 * n) * (2 * (n : ℝ) + 1) by rw [pow_succ]]
        rw [show (2 * (n : ℝ) + 1) ^ (2 * n + 2) = (2 * (n : ℝ) + 1) ^ (2 * n) * (2 * (n : ℝ) + 1) ^ 2 by rw [← pow_add]]
        ring
      rw [hval, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  have hRn1 : R_fn n ((n + 1 : ℕ) : ℝ) ≤ 1 / (4 : ℝ) ^ n := by
    have hprod_eq : ∏ j ∈ 𝒜          0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) =
        ((2 * n + 1).factorial : ℝ) / (n.factorial : ℝ) := by
      have hbij : ∏ j ∈ 𝒜          0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) =
          ∏ k ∈ 𝒜          (n + 1) (2 * n + 1), (k : ℝ) := by
        refine 𝓘               (fun j _ => n + 1 + j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro k hk; simp only [mem_Icc] at hk
          exact ⟨k - (n + 1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; push_cast; ring
      rw [hbij]
      have hsplit : 𝒜          1 (2 * n + 1) = 𝒜          1 n ∪ 𝒜          (n + 1) (2 * n + 1) := by
        ext k; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (𝒜          1 n) (𝒜          (n + 1) (2 * n + 1)) := by
        rw [𝒷                   ]; intro k hk1 hk2; simp only [mem_Icc] at hk1 hk2; omega
      have hfull := prod_Icc_eq_factorial (2 * n + 1)
      rw [hsplit, 𝓹                 hdisj, prod_Icc_eq_factorial n] at hfull
      have hnf : (n.factorial : ℝ) ≠ 0 := 𝓃.mpr                (𝒾                     n)
      rw [eq_div_iff hnf, mul_comm, hfull]
    have hReq : R_fn n ((n + 1 : ℕ) : ℝ) = 1 / (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ)) := by
      unfold R_fn
      rw [hprod_eq]
      have hch := 𝓠                                      (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at hch
      have hchR : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) = ((2 * n).factorial : ℝ) := by
        exact_mod_cast hch
      have hfac2 : ((2 * n + 1).factorial : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
        rw [𝓆                 ]; push_cast; ring
      rw [hfac2, ← hchR]
      have hnf : (n.factorial : ℝ) ≠ 0 := 𝓃.mpr                (𝒾                     n)
      have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hch0 : ((2 * n).choose n : ℝ) ≠ 0 := 𝓃.mpr                (Nat.choose_pos (by omega)).ne'
      field_simp [hnf, h2n1, hch0]
    rw [hReq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h4 : (4 : ℕ) ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
      calc (4 : ℕ) ^ n = (2 ^ 2) ^ n := by norm_num
        _ = 2 ^ (2 * n) := by rw [← pow_mul]
        _ = ∑ k ∈ 𝓯            (2 * n + 1), (2 * n).choose k := (Nat.sum_range_choose (2 * n)).symm
        _ ≤ ∑ _k ∈ 𝓯            (2 * n + 1), (2 * n).choose n :=
          𝓌                 fun k _ => by simpa using Nat.choose_le_middle k (2 * n)
        _ = (2 * n + 1) * (2 * n).choose n := by simp
    exact_mod_cast h4
  have h0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hint_lhs : IntervalIntegrable (fun x => (x - (n : ℝ)) * (R_fn n x) ^ 2)
      𝒲                    ((n + 1 : ℕ) : ℝ) (M : ℝ) :=
    ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_R_sq n _ _ h0)).intervalIntegrable_of_Icc (by exact_mod_cast hM)
  have hint_rhs : IntervalIntegrable
      (fun x => (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 * ((x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2)))
      𝒲                    ((n + 1 : ℕ) : ℝ) (M : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hM) ?_
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul ?_)
    refine (continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_).pow _
    intro x hx; have : ((n + 1 : ℕ) : ℝ) ≤ x := hx.1; push_cast at this; dsimp; linarith [𝓈               (α := ℝ) n]
  have hmono : ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 ≤
      (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 *
        ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by exact_mod_cast hM) hint_lhs hint_rhs fun x hx => ?_
    have hxn_nonneg : 0 ≤ x - (n : ℝ) := by
      have : ((n + 1 : ℕ) : ℝ) ≤ x := hx.1; push_cast at this; linarith
    have hb := hR_bound x hx.1
    nlinarith
  have hR_nonneg : 0 ≤ R_fn n ((n + 1 : ℕ) : ℝ) := by
    unfold R_fn; exact div_nonneg (by positivity) (𝓣                  fun j _ => by positivity)
  have hR_sq_le : (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (16 : ℝ) ^ n := by
    have h := pow_le_pow_left₀ hR_nonneg hRn1 2
    simpa [div_pow, ← pow_mul, show (4 : ℝ) ^ (n * 2) = (16 : ℝ) ^ n by
      rw [mul_comm, pow_mul]; norm_num] using h
  calc A_fn n M
      ≤ ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 := hA_le_int
    _ ≤ (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 *
          ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2) := hmono
    _ ≤ (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 * 3 := mul_le_mul_of_nonneg_left hG_int (sq_nonneg _)
    _ ≤ (1 / (16 : ℝ) ^ n) * 3 := mul_le_mul_of_nonneg_right hR_sq_le (by norm_num)
    _ = 3 / (16 : ℝ) ^ n := by ring

lemma d_fn_pos (n : ℕ) : 0 < d_fn n := 𝔍               (2 * n)

lemma z_fn_div_d (n : ℕ) :
    (z_fn n : ℝ) / (d_fn n : ℝ) =
      ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * (harmonic (n + i) : ℝ) := by
  have hdpos : (0 : ℝ) < (d_fn n : ℝ) := by exact_mod_cast d_fn_pos n
  rw [div_eq_iff hdpos.ne', 𝒵             ]
  unfold z_fn
  push_cast
  refine 𝒢                rfl fun i hi => ?_
  have hi_le : i ≤ n := (mem_Icc.mp hi).2
  have hharm : (harmonic (n + i) : ℝ) = ∑ j ∈ 𝒜          1 (n + i), (j : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [hharm, mul_assoc, 𝒵             , 𝒶             , 𝒶             ]
  refine 𝒢                rfl fun j hj => ?_
  have hj_mem : j ∈ 𝒜          1 (2 * n) := by
    simp only [mem_Icc] at hj ⊢; omega
  have hdvd : j ∣ d_fn n := 𝔅              (f := id) hj_mem
  have hj0 : (j : ℝ) ≠ 0 := 𝓃.mpr                (by have := (mem_Icc.mp hj).1; omega)
  have hdiv : ((d_fn n / j : ℕ) : ℝ) = (d_fn n : ℝ) / (j : ℝ) := by
    rw [eq_div_iff hj0]
    exact_mod_cast 𝒿                  hdvd
  rw [hdiv]; ring

lemma L_fn_div_d (n : ℕ) :
    L_fn n / (d_fn n : ℝ) =
      ∑ i ∈ 𝒜          0 n, b_fn n i * ∑ k ∈ 𝒜          1 i, 𝒞        ((n + k : ℕ) : ℝ) := by
  have hdpos : (0 : ℝ) < (d_fn n : ℝ) := by exact_mod_cast d_fn_pos n
  -- Swap i and k on RHS
  have hswap : ∑ i ∈ 𝒜          0 n, b_fn n i * ∑ k ∈ 𝒜          1 i, 𝒞        ((n + k : ℕ) : ℝ) =
      ∑ k ∈ 𝒜          1 n, (∑ i ∈ 𝒜          k n, b_fn n i) * 𝒞        ((n + k : ℕ) : ℝ) := by
    simp_rw [𝒶             , 𝒵             ]
    trans ∑ p ∈ (𝒜          0 n ×ˢ 𝒜          1 n).filter (fun p => p.2 ≤ p.1),
          b_fn n p.1 * 𝒞        ((n + p.2 : ℕ) : ℝ)
    · rw [𝒴                , 𝓢                 ]
      refine 𝒢                rfl fun i hi => ?_
      rw [← 𝒴                ]
      congr 1; ext k; simp only [mem_Icc, mem_filter] at hi ⊢; omega
    · rw [𝒴                , 𝓪                       ]
      refine 𝒢                rfl fun k hk => ?_
      rw [← 𝒴                ]
      congr 1; ext i; simp only [mem_Icc, mem_filter] at hk ⊢; omega
  rw [hswap, div_eq_iff hdpos.ne', 𝒵             ]
  unfold L_fn
  refine 𝒢                rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hkn : k ≤ n := (mem_Icc.mp hk).2
  -- Simplify ∑ i ∈ Icc k n, b_fn n i
  have hb_tail : ∑ i ∈ 𝒜          k n, b_fn n i =
      ∑ i ∈ 𝒜          0 (min (k - 1) (n - k)),
        ∑ j ∈ 𝒜          (i + 1) (n - i),
          2 * ((n.choose i : ℝ) ^ 2) * (j : ℝ)⁻¹ := by
    let S1 := 𝒜          k (n - k)
    let S2 := 𝒜          (max k (n - k + 1)) n
    have hpart : 𝒜          k n = S1 ∪ S2 := by
      ext i; simp only [S1, S2, mem_Icc, mem_union]; omega
    have hdisj : Disjoint S1 S2 := by
      rw [𝒷                   ]; intro i h1 h2; simp only [S1, S2, mem_Icc] at h1 h2; omega
    rw [hpart, 𝓂                hdisj]
    have hS1_zero : ∑ i ∈ S1, b_fn n i = 0 := by
      have hrev : ∑ i ∈ S1, b_fn n i = ∑ i ∈ S1, b_fn n (n - i) := by
        refine 𝒳              (fun i _ => n - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [S1, mem_Icc] at hi ⊢; omega
        · intro i₁ h1 i₂ h2 h; simp only [S1, mem_Icc] at h1 h2; omega
        · intro j hj; simp only [S1, mem_Icc] at hj
          exact ⟨n - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [S1, mem_Icc] at hi; rw [𝓗                (by omega)]
      have hneg : ∑ i ∈ S1, b_fn n (n - i) = -∑ i ∈ S1, b_fn n i := by
        rw [← 𝒸                     ]
        exact 𝒢                rfl fun i hi => b_fn_symm n i (by simp only [S1, mem_Icc] at hi; omega)
      linarith
    rw [hS1_zero, zero_add]
    have hbij : ∑ i ∈ S2, b_fn n i = ∑ i' ∈ 𝒜          0 (min (k - 1) (n - k)), (-b_fn n i') := by
      refine 𝒳              (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [S2, mem_Icc] at hi ⊢; omega
      · intro i₁ h1 i₂ h2 h; simp only [S2, mem_Icc] at h1 h2; omega
      · intro j hj; simp only [S2, mem_Icc, le_min_iff, max_le_iff] at hj ⊢
        exact ⟨n - j, ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; simp only [S2, mem_Icc] at hi
        have := b_fn_symm n (n - i) (by omega)
        rw [𝓗                (by omega)] at this
        linarith
    rw [hbij]
    refine 𝒢                rfl fun i hi => ?_
    have hi_le : i ≤ n - i := by simp only [mem_Icc] at hi; omega
    have hharm_diff : (harmonic (n - i) : ℝ) - (harmonic i : ℝ) =
        ∑ j ∈ 𝒜          (i + 1) (n - i), (j : ℝ)⁻¹ := by
      have h1 : (harmonic (n - i) : ℝ) = ∑ j ∈ 𝒜          1 (n - i), (j : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have h2 : (harmonic i : ℝ) = ∑ j ∈ 𝒜          1 i, (j : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have hsp : 𝒜          1 (n - i) = 𝒜          1 i ∪ 𝒜          (i + 1) (n - i) := by
        ext j; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (𝒜          1 i) (𝒜          (i + 1) (n - i)) := by
        rw [𝒷                   ]; intro j h1' h2'; simp only [mem_Icc] at h1' h2'; omega
      rw [h1, h2, hsp, 𝓂                hdj, add_sub_cancel_left]
    rw [b_fn, ← 𝒶             ]
    rw [← hharm_diff]; ring
  rw [hb_tail, 𝒵             , 𝒵             ]
  refine 𝒢                rfl fun i hi => ?_
  rw [𝒵             , 𝒵             ]
  refine 𝒢                rfl fun j hj => ?_
  have hj_mem : j ∈ 𝒜          1 (2 * n) := by
    simp only [mem_Icc] at hi hj ⊢; omega
  have hdvd : j ∣ d_fn n := 𝔅              (f := id) hj_mem
  have hj0 : (j : ℝ) ≠ 0 := 𝓃.mpr                (by have := (mem_Icc.mp hj).1; omega)
  have hdiv : ((d_fn n / j : ℕ) : ℝ) = (d_fn n : ℝ) / (j : ℝ) := by
    rw [eq_div_iff hj0]
    exact_mod_cast 𝒿                  hdvd
  push_cast
  rw [hdiv]; ring

lemma A_fn_eq_F (n M : ℕ) (hM : n + 1 ≤ M) :
    A_fn n M = ((M - n : ℕ) : ℝ) * F_fn n M - ∑ m ∈ 𝒜          (n + 1) M, F_fn n m := by
  unfold A_fn
  have hterm : ∀ m ∈ 𝒜          (n + 1) M,
      ∫ x in (m : ℝ)..(M : ℝ), (R_fn n x) ^ 2 = F_fn n (M : ℝ) - F_fn n (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (mem_Icc.mp hm).1; omega
    have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hderiv : ∀ x ∈ Set.uIcc (m : ℝ) (M : ℝ), HasDerivAt (F_fn n) ((R_fn n x) ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le hmM] at hx
      exact hasDerivAt_F n x (lt_of_lt_of_le hm0 hx.1)
    have hint : IntervalIntegrable (fun x => (R_fn n x) ^ 2) 𝒲                    (m : ℝ) (M : ℝ) :=
      (continuousOn_R_sq n (m : ℝ) (M : ℝ) hm0).intervalIntegrable_of_Icc hmM
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [𝒢                rfl hterm, 𝒰                     , 𝓦               , 𝓔           , nsmul_eq_mul]
  congr 1
  have : M + 1 - (n + 1) = M - n := by omega
  rw [this]

lemma abs_log_one_add_sub_le {u : ℝ} (hu : 0 ≤ u) : |𝒞        (1 + u) - u| ≤ u ^ 2 := by
  have h1 : 𝒞        (1 + u) ≤ u := by
    have := 𝓁                          (show 0 < 1 + u by linarith)
    linarith
  have h2 : u - u ^ 2 ≤ 𝒞        (1 + u) := by
    have hlog := 𝓐                              (show 0 < 1 + u by linarith)
    have hrat : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      have hpos : 0 < 1 + u := by linarith
      have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
      rw [this]
      have hdiff : u / (1 + u) + u ^ 2 - u = u ^ 3 / (1 + u) := by field_simp [hpos.ne']; ring
      have h3 : 0 ≤ u ^ 3 / (1 + u) := by positivity
      linarith
    linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma tendsto_mul_F (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ => ((M - n : ℕ) : ℝ) * F_fn n M) atTop (𝓝 0) := by
  let C : ℝ := (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * (n : ℝ)) +
    ∑ i ∈ 𝒜          0 n, |b_fn n i| * (n : ℝ) ^ 2
  have hF_bound : ∀ M : ℕ, 1 ≤ M → |F_fn n (M : ℝ)| ≤ C / (M : ℝ) ^ 2 := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have h1 : ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        ((M : ℝ) + (i : ℝ)) =
        ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        (1 + (i : ℝ) / (M : ℝ)) := by
      have hz : ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        (M : ℝ) = 0 := by
        rw [← 𝒵             , sum_b_eq_zero, zero_mul]
      calc ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        ((M : ℝ) + (i : ℝ))
          = ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        ((M : ℝ) + (i : ℝ)) -
              ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        (M : ℝ) := by rw [hz, sub_zero]
        _ = ∑ i ∈ 𝒜          0 n, b_fn n i * (𝒞        ((M : ℝ) + (i : ℝ)) - 𝒞        (M : ℝ)) := by
            rw [← 𝒰                     ]; refine 𝒢                rfl fun i _ => by ring
        _ = ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        (1 + (i : ℝ) / (M : ℝ)) := by
            refine 𝒢                rfl fun i _ => ?_
            rw [← 𝓎            (by positivity) hMpos.ne']
            congr 2; field_simp [hMpos.ne']
    have h2 : F_fn n (M : ℝ) =
        (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * (1 / (M : ℝ) - 1 / ((M : ℝ) + (i : ℝ)))) +
        ∑ i ∈ 𝒜          0 n, b_fn n i * (𝒞        (1 + (i : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ)) := by
      unfold F_fn
      rw [h1]
      have hcancel : (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / (M : ℝ)) =
          ∑ i ∈ 𝒜          0 n, b_fn n i * ((i : ℝ) / (M : ℝ)) := by
        rw [← 𝓑             , ← sum_mul_b_eq n hn, 𝓑             ]
        refine 𝒢                rfl fun i _ => by ring
      have hsum1 : ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * (1 / (M : ℝ) - 1 / ((M : ℝ) + (i : ℝ))) =
          (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / (M : ℝ)) -
          ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / ((M : ℝ) + (i : ℝ)) := by
        rw [← 𝒰                     ]; refine 𝒢                rfl fun i _ => by ring
      have hsum2 : ∑ i ∈ 𝒜          0 n, b_fn n i * (𝒞        (1 + (i : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ)) =
          (∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        (1 + (i : ℝ) / (M : ℝ))) -
          ∑ i ∈ 𝒜          0 n, b_fn n i * ((i : ℝ) / (M : ℝ)) := by
        rw [← 𝒰                     ]; refine 𝒢                rfl fun i _ => by ring
      rw [hsum1, hsum2, hcancel]; ring
    rw [h2]
    have ha1 : |∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * (1 / (M : ℝ) - 1 / ((M : ℝ) + (i : ℝ)))| ≤
        (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * (n : ℝ)) / (M : ℝ) ^ 2 := by
      refine (𝓩                         _ _).trans ?_
      rw [𝓑             ]
      refine 𝓌                 fun i hi => ?_
      have hdiff : 1 / (M : ℝ) - 1 / ((M : ℝ) + (i : ℝ)) = (i : ℝ) / ((M : ℝ) * ((M : ℝ) + (i : ℝ))) := by
        have hMi : (M : ℝ) + (i : ℝ) ≠ 0 := by positivity
        field_simp [hMpos.ne', hMi]; ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      have hle : (i : ℝ) / ((M : ℝ) * ((M : ℝ) + (i : ℝ))) ≤ (n : ℝ) / (M : ℝ) ^ 2 := by
        have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hi).2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hMi : (M : ℝ) ≤ (M : ℝ) + (i : ℝ) := by linarith [𝓈               (α := ℝ) i]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := 𝓈               i
        calc (i : ℝ) * (M : ℝ) ^ 2 = (i : ℝ) * ((M : ℝ) * (M : ℝ)) := by ring
          _ ≤ (i : ℝ) * ((M : ℝ) * ((M : ℝ) + (i : ℝ))) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMi hMpos.le) hi0
          _ ≤ (n : ℝ) * ((M : ℝ) * ((M : ℝ) + (i : ℝ))) :=
              mul_le_mul_of_nonneg_right hin (by positivity)
      calc (n.choose i : ℝ) ^ 2 * ((i : ℝ) / ((M : ℝ) * ((M : ℝ) + (i : ℝ))))
          ≤ (n.choose i : ℝ) ^ 2 * ((n : ℝ) / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = (n.choose i : ℝ) ^ 2 * (n : ℝ) / (M : ℝ) ^ 2 := by ring
    have ha2 : |∑ i ∈ 𝒜          0 n, b_fn n i * (𝒞        (1 + (i : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ))| ≤
        (∑ i ∈ 𝒜          0 n, |b_fn n i| * (n : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
      refine (𝓩                         _ _).trans ?_
      rw [𝓑             ]
      refine 𝓌                 fun i hi => ?_
      rw [abs_mul]
      have hlog := abs_log_one_add_sub_le (show 0 ≤ (i : ℝ) / (M : ℝ) by positivity)
      have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hi).2
      have hsq : ((i : ℝ) / (M : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hin 2) (by positivity)
      calc |b_fn n i| * |𝒞        (1 + (i : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ)|
          ≤ |b_fn n i| * ((n : ℝ) ^ 2 / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hlog.trans hsq) (abs_nonneg _)
        _ = |b_fn n i| * (n : ℝ) ^ 2 / (M : ℝ) ^ 2 := by ring
    refine (abs_add_le _ _).trans ?_
    dsimp only [C]; rw [add_div]; linarith
  have ht0 : Tendsto (fun M : ℕ => C / (M : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero_norm' ?_ ht0
  filter_upwards [eventually_ge_atTop (n + 1)] with M hM
  rw [𝔃               , abs_mul, abs_of_nonneg (by positivity)]
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMn : ((M - n : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M n
  calc ((M - n : ℕ) : ℝ) * |F_fn n (M : ℝ)|
      ≤ (M : ℝ) * (C / (M : ℝ) ^ 2) := mul_le_mul hMn (hF_bound M hM1) (abs_nonneg _) hMpos.le
    _ = C / (M : ℝ) := by field_simp [hMpos.ne']

lemma tendsto_neg_sum_F (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ => -(∑ m ∈ 𝒜          (n + 1) M, F_fn n m)) atTop
      (𝓝 (((2 * n).choose n : ℝ) * 𝒱                            +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ))) := by
  -- Express -(∑_{m=n+1}^M F_fn n m) explicitly for M ≥ n + 1
  have h_id : ∀ M : ℕ, n + 1 ≤ M →
      -(∑ m ∈ 𝒜          (n + 1) M, F_fn n m) =
        ((2 * n).choose n : ℝ) * ((harmonic M : ℝ) - 𝒞        (M : ℝ)) +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ) +
        (∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * ((harmonic (M + i) : ℝ) - (harmonic M : ℝ))) -
        (∑ i ∈ 𝒜          0 n, b_fn n i * ∑ s ∈ 𝒜          1 i, 𝒞        (1 + (s : ℝ) / (M : ℝ))) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    unfold F_fn
    rw [𝒻                     , 𝒸                     , neg_add, neg_neg]
    -- Part 1: harmonic sum
    have hpart1 : ∑ m ∈ 𝒜          (n + 1) M, ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) / ((m : ℝ) + (i : ℝ)) =
        ((2 * n).choose n : ℝ) * (harmonic M : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ) +
        ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * ((harmonic (M + i) : ℝ) - (harmonic M : ℝ)) := by
      rw [𝔀              ]
      have hinner : ∀ i ∈ 𝒜          0 n,
          ∑ m ∈ 𝒜          (n + 1) M, ((n.choose i : ℝ) ^ 2) / ((m : ℝ) + (i : ℝ)) =
            ((n.choose i : ℝ) ^ 2) * ((harmonic (M + i) : ℝ) - (harmonic (n + i) : ℝ)) := by
        intro i _
        simp_rw [div_eq_mul_inv, ← 𝒶             ]
        congr 1
        have h1 : (harmonic (M + i) : ℝ) = ∑ r ∈ 𝒜          1 (M + i), (r : ℝ)⁻¹ := by
          rw [harmonic_eq_sum_Icc]; push_cast; rfl
        have h2 : (harmonic (n + i) : ℝ) = ∑ r ∈ 𝒜          1 (n + i), (r : ℝ)⁻¹ := by
          rw [harmonic_eq_sum_Icc]; push_cast; rfl
        have hsp : 𝒜          1 (M + i) = 𝒜          1 (n + i) ∪ 𝒜          (n + i + 1) (M + i) := by
          ext r; simp only [mem_Icc, mem_union]; omega
        have hdj : Disjoint (𝒜          1 (n + i)) (𝒜          (n + i + 1) (M + i)) := by
          rw [𝒷                   ]; intro r h1' h2'; simp only [mem_Icc] at h1' h2'; omega
        rw [h1, h2, hsp, 𝓂                hdj, add_sub_cancel_left]
        refine 𝒳              (fun m _ => m + i) ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_Icc] at hm ⊢; omega
        · intro m₁ _ m₂ _ h; omega
        · intro r hr; simp only [mem_Icc] at hr
          exact ⟨r - i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m _; push_cast; rfl
      rw [𝒢                rfl hinner, z_fn_div_d]
      have hch : ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) = ((2 * n).choose n : ℝ) := by
        exact_mod_cast sum_choose_sq n
      rw [← hch, 𝒵             , ← 𝒰                     , ← 𝒻                     ]
      refine 𝒢                rfl fun i _ => by ring
    -- Part 2: log sum
    have hpart2 : -(∑ m ∈ 𝒜          (n + 1) M, ∑ i ∈ 𝒜          0 n, b_fn n i * 𝒞        ((m : ℝ) + (i : ℝ))) =
        -((2 * n).choose n : ℝ) * 𝒞        (M : ℝ) + L_fn n / (d_fn n : ℝ) -
        ∑ i ∈ 𝒜          0 n, b_fn n i * ∑ s ∈ 𝒜          1 i, 𝒞        (1 + (s : ℝ) / (M : ℝ)) := by
      rw [𝔀              ]
      have hinner : ∀ i ∈ 𝒜          0 n,
          ∑ m ∈ 𝒜          (n + 1) M, b_fn n i * 𝒞        ((m : ℝ) + (i : ℝ)) =
            b_fn n i * (∑ r ∈ 𝒜          (n + 1) M, 𝒞        (r : ℝ)) +
            b_fn n i * ((i : ℝ) * 𝒞        (M : ℝ)) +
            b_fn n i * (∑ s ∈ 𝒜          1 i, 𝒞        (1 + (s : ℝ) / (M : ℝ))) -
            b_fn n i * (∑ k ∈ 𝒜          1 i, 𝒞        ((n + k : ℕ) : ℝ)) := by
        intro i hi
        rw [← 𝒶             ]
        have hshift : ∑ m ∈ 𝒜          (n + 1) M, 𝒞        ((m : ℝ) + (i : ℝ)) =
            ∑ r ∈ 𝒜          (n + 1 + i) (M + i), 𝒞        (r : ℝ) := by
          refine 𝒳              (fun m _ => m + i) ?_ ?_ ?_ ?_
          · intro m hm; simp only [mem_Icc] at hm ⊢; omega
          · intro m₁ _ m₂ _ h; omega
          · intro r hr; simp only [mem_Icc] at hr
            exact ⟨r - i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m _; push_cast; rfl
        have hsp1 : 𝒜          (n + 1) (M + i) = 𝒜          (n + 1) (n + i) ∪ 𝒜          (n + 1 + i) (M + i) := by
          ext r; simp only [mem_Icc, mem_union]; omega
        have hdj1 : Disjoint (𝒜          (n + 1) (n + i)) (𝒜          (n + 1 + i) (M + i)) := by
          rw [𝒷                   ]; intro r h1' h2'; simp only [mem_Icc] at h1' h2'; omega
        have hsp2 : 𝒜          (n + 1) (M + i) = 𝒜          (n + 1) M ∪ 𝒜          (M + 1) (M + i) := by
          ext r; simp only [mem_Icc, mem_union]; omega
        have hdj2 : Disjoint (𝒜          (n + 1) M) (𝒜          (M + 1) (M + i)) := by
          rw [𝒷                   ]; intro r h1' h2'; simp only [mem_Icc] at h1' h2'; omega
        have htele : ∑ r ∈ 𝒜          (n + 1 + i) (M + i), 𝒞        (r : ℝ) =
            (∑ r ∈ 𝒜          (n + 1) M, 𝒞        (r : ℝ)) +
            (∑ r ∈ 𝒜          (M + 1) (M + i), 𝒞        (r : ℝ)) -
            ∑ r ∈ 𝒜          (n + 1) (n + i), 𝒞        (r : ℝ) := by
          have eq1 := 𝓂                hdj1 (f := fun r : ℕ => 𝒞        (r : ℝ))
          have eq2 := 𝓂                hdj2 (f := fun r : ℕ => 𝒞        (r : ℝ))
          rw [← hsp1] at eq1; rw [← hsp2] at eq2; linarith
        have htail : ∑ r ∈ 𝒜          (M + 1) (M + i), 𝒞        (r : ℝ) =
            (i : ℝ) * 𝒞        (M : ℝ) + ∑ s ∈ 𝒜          1 i, 𝒞        (1 + (s : ℝ) / (M : ℝ)) := by
          have hbij : ∑ r ∈ 𝒜          (M + 1) (M + i), 𝒞        (r : ℝ) =
              ∑ s ∈ 𝒜          1 i, (𝒞        (M : ℝ) + 𝒞        (1 + (s : ℝ) / (M : ℝ))) := by
            refine 𝒳              (fun r _ => r - M) ?_ ?_ ?_ ?_
            · intro r hr; simp only [mem_Icc] at hr ⊢; omega
            · intro r₁ h1' r₂ h2' h; simp only [mem_Icc] at h1' h2'; omega
            · intro s hs; simp only [mem_Icc] at hs
              exact ⟨M + s, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro r hr; simp only [mem_Icc] at hr
              rw [← 𝒦            hMpos.ne' (by positivity)]
              congr 1
              have hsub : ((r - M : ℕ) : ℝ) = (r : ℝ) - (M : ℝ) := 𝓒            (by omega)
              rw [hsub]; field_simp [hMpos.ne']; ring
          rw [hbij, 𝒻                     , 𝓦               , 𝓔           , nsmul_eq_mul]
          simp only [𝓋                 ]
        have hhead : ∑ r ∈ 𝒜          (n + 1) (n + i), 𝒞        (r : ℝ) =
            ∑ k ∈ 𝒜          1 i, 𝒞        ((n + k : ℕ) : ℝ) := by
          refine 𝒳              (fun r _ => r - n) ?_ ?_ ?_ ?_
          · intro r hr; simp only [mem_Icc] at hr ⊢; omega
          · intro r₁ h1' r₂ h2' h; simp only [mem_Icc] at h1' h2'; omega
          · intro k hk; simp only [mem_Icc] at hk
            exact ⟨n + k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; simp only [mem_Icc] at hr; congr 2; omega
        rw [hshift, htele, htail, hhead]; ring
      rw [𝒢                rfl hinner]
      simp_rw [𝒰                     , 𝒻                     ]
      have hz1 : ∑ i ∈ 𝒜          0 n, b_fn n i * ∑ r ∈ 𝒜          (n + 1) M, 𝒞        (r : ℝ) = 0 := by
        rw [← 𝒵             , sum_b_eq_zero, zero_mul]
      have hlogM : ∑ i ∈ 𝒜          0 n, b_fn n i * ((i : ℝ) * 𝒞        (M : ℝ)) =
          ((2 * n).choose n : ℝ) * 𝒞        (M : ℝ) := by
        have hch : ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) = ((2 * n).choose n : ℝ) := by
          exact_mod_cast sum_choose_sq n
        calc ∑ i ∈ 𝒜          0 n, b_fn n i * ((i : ℝ) * 𝒞        (M : ℝ))
            = (∑ i ∈ 𝒜          0 n, (i : ℝ) * b_fn n i) * 𝒞        (M : ℝ) := by
              rw [𝒵             ]; refine 𝒢                rfl fun i _ => by ring
          _ = ((2 * n).choose n : ℝ) * 𝒞        (M : ℝ) := by rw [sum_mul_b_eq n hn, hch]
      rw [hz1, zero_add, hlogM, ← L_fn_div_d]; ring
    rw [hpart1, hpart2]; ring
  -- Take limits as M -> ∞
  have hlim_main : Tendsto (fun M : ℕ =>
      ((2 * n).choose n : ℝ) * ((harmonic M : ℝ) - 𝒞        (M : ℝ)) +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ)) atTop
      (𝓝 (((2 * n).choose n : ℝ) * 𝒱                            +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ))) := by
    refine ((𝔤.const_mul                             _).add tendsto_const_nhds).sub tendsto_const_nhds
  have hlim_err1 : Tendsto (fun M : ℕ =>
      ∑ i ∈ 𝒜          0 n, ((n.choose i : ℝ) ^ 2) * ((harmonic (M + i) : ℝ) - (harmonic M : ℝ)))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _i ∈ 𝒜          0 n, ((n.choose _i : ℝ) ^ 2) * (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine Tendsto.const_mul _ ?_
    have hdiff_eq : ∀ M : ℕ, (harmonic (M + i) : ℝ) - (harmonic M : ℝ) =
        ∑ s ∈ 𝒜          1 i, ((M : ℝ) + (s : ℝ))⁻¹ := by
      intro M
      have h1 : (harmonic (M + i) : ℝ) = ∑ r ∈ 𝒜          1 (M + i), (r : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have h2 : (harmonic M : ℝ) = ∑ r ∈ 𝒜          1 M, (r : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have hsp : 𝒜          1 (M + i) = 𝒜          1 M ∪ 𝒜          (M + 1) (M + i) := by
        ext r; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (𝒜          1 M) (𝒜          (M + 1) (M + i)) := by
        rw [𝒷                   ]; intro r h1' h2'; simp only [mem_Icc] at h1' h2'; omega
      rw [h1, h2, hsp, 𝓂                hdj, add_sub_cancel_left]
      refine 𝒳              (fun r _ => r - M) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Icc] at hr ⊢; omega
      · intro r₁ h1' r₂ h2' h; simp only [mem_Icc] at h1' h2'; omega
      · intro s hs; simp only [mem_Icc] at hs
        exact ⟨M + s, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [mem_Icc] at hr
        have : (M : ℝ) + ((r - M : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Nat.add_sub_of_le (by omega)
        rw [this]
    simp_rw [hdiff_eq]
    have hz' : (0 : ℝ) = ∑ _s ∈ 𝒜          1 i, (0 : ℝ) := by simp
    rw [hz']
    refine tendsto_finsetSum _ fun s _ => ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_err2 : Tendsto (fun M : ℕ =>
      ∑ i ∈ 𝒜          0 n, b_fn n i * ∑ s ∈ 𝒜          1 i, 𝒞        (1 + (s : ℝ) / (M : ℝ)))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ i ∈ 𝒜          0 n, b_fn n i * ∑ _s ∈ 𝒜          1 i, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ <| tendsto_finsetSum _ fun s _ => ?_
    have h1 : Tendsto (fun M : ℕ => 1 + (s : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun M : ℕ => 1 + (s : ℝ) / (M : ℝ)) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (s : ℝ)
      simpa using h0
    simpa [Function.comp_def, 𝔐           ] using (𝔲                     (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
  have hlim_all := (hlim_main.add hlim_err1).sub hlim_err2
  simp only [add_zero, sub_zero] at hlim_all
  refine hlim_all.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with M hM
  exact (h_id M hM).symm

theorem sondow_main_bound (n : ℕ) (hn : 1 ≤ n) :
    let r := ((d_fn n * (2 * n).choose n : ℕ) : ℝ) * 𝒱                            + L_fn n - (z_fn n : ℤ)
    0 ≤ r ∧ r ≤ 3 * (d_fn n : ℝ) / (16 : ℝ) ^ n := by
  have hA_lim : Tendsto (fun M : ℕ => A_fn n M) atTop
      (𝓝 (((2 * n).choose n : ℝ) * 𝒱                            +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ))) := by
    have hsub := (tendsto_mul_F n hn).add (tendsto_neg_sum_F n hn)
    simp only [zero_add] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with M hM
    rw [A_fn_eq_F n M hM]; ring
  have hlow : 0 ≤ ((2 * n).choose n : ℝ) * 𝒱                            +
      L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ) :=
    ge_of_tendsto hA_lim (𝒬                           fun M => A_fn_nonneg n M)
  have hhigh : ((2 * n).choose n : ℝ) * 𝒱                            +
      L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ) ≤ 3 / (16 : ℝ) ^ n :=
    le_of_tendsto hA_lim (by filter_upwards [eventually_ge_atTop (n + 1)] with M hM using A_fn_le n M hn hM)
  have hdpos : (0 : ℝ) < (d_fn n : ℝ) := by exact_mod_cast d_fn_pos n
  have hmul : ((d_fn n * (2 * n).choose n : ℕ) : ℝ) * 𝒱                            + L_fn n - ((z_fn n : ℤ) : ℝ) =
      (d_fn n : ℝ) * (((2 * n).choose n : ℝ) * 𝒱                            +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ)) := by
    push_cast
    field_simp [hdpos.ne']
  dsimp only
  rw [hmul]
  constructor
  · exact mul_nonneg hdpos.le hlow
  · calc (d_fn n : ℝ) * _ ≤ (d_fn n : ℝ) * (3 / (16 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hhigh hdpos.le
      _ = 3 * (d_fn n : ℝ) / (16 : ℝ) ^ n := by ring

end OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1

theorem OMA.solution : OMA.R_Irrational_irrational_eulerMascheroniConstant_R1.H1 := by
  obtain ⟨N₀, hN₀⟩ := OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1.cheb_lcmUpto_bound
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hb := OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1.sondow_main_bound n hn1
  have hlt := hN₀ n hn0
  exact ⟨(OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1.z_fn n : ℤ), hb.1, lt_of_le_of_lt hb.2 hlt⟩
