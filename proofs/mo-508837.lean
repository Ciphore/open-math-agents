import OMAStatements.S_mo_508837
open Complex renaming exp → 𝒦,ofReal_re → 𝒻,exp_add → 𝒽,imCLM → 𝓂,ofReal_sin → 𝓅,ofReal_cos → 𝓆,ofReal_im → 𝓇,exp_mul_I → 𝓈,ofReal_zero → 𝓊,imCLM_apply → 𝓋,ofRealCLM → 𝓐,mul_im → 𝓖,exp_int_mul_two_pi_mul_I → 𝓙,I_re → 𝓦,I_im → 𝓧,mul_re → 𝓨,add_im → 𝓩,cos → 𝓬,cos_neg → 𝓱,I_mul_I → 𝓲,add_re → 𝓷,I_sq → 𝓿,continuous_ofReal → 𝔉,reCLM → 𝔊,reCLM_apply → 𝔗,ofReal_one → 𝔙,ofReal_mul → 𝔚,norm_real → 𝔜,norm_exp → 𝔡,im_sum → 𝔤,re → 𝔫,sin_neg → 𝕏,sin → 𝕐,real_smul → 𝕒,re_ofNat → 𝕓,ofReal_tsum → 𝕔,ofReal_pow → 𝕕,ofReal_ofNat → 𝕖,ofReal_div → 𝕗,natCast_re → 𝕘,natCast_im → 𝕙,im_ofNat → 𝕚,exp_zero → 𝕛,cpow_natCast → 𝕜
open Finset renaming range → 𝒥,Icc → 𝒪,mem_Icc → 𝒰,sum_range_succ → 𝒳,mem_range → 𝒴,sum_congr → 𝒵,mul_sum → 𝒷,sum_insert → 𝓀,mem_insert → 𝓁,prod_Ico_succ_top → 𝓉,mem_product → 𝓫,sum_subset → 𝓮,range_mono → 𝓯,sum_range_zero → 𝓵,sum_mul → 𝓸,sum_singleton → 𝓻,le_sup → 𝓽,sum_le_sum → 𝔂,range_zero → 𝔃,sum_empty → 𝔄,Icc_self → 𝔇,abs_sum_le_sum_abs → 𝔍,sum_neg_distrib → 𝔑,sum_eq_zero → 𝔛,prod_empty → 𝔟,Ico_self → 𝔣,Ico → 𝔰,sum_union → 𝕝,sum_range_one → 𝕞,sum_range_add → 𝕟,sum_product' → 𝕠,sum_product → 𝕡,sum_nonneg → 𝕢,sum_le_sum_of_subset_of_nonneg → 𝕣,sum_const → 𝕤,sum_bij → 𝕥,sum_add_distrib → 𝕦,mem_union → 𝕧,disjoint_left → 𝕨,abs_prod → 𝕩
open Function renaming uncurry → 𝓒,comp → 𝔈,comp_apply → 𝔓,Injective → 𝔖
open Int renaming cast_natCast → 𝓴,cast_neg → 𝔅,cast_zero → 𝔒,natAbs → 𝔳
open Nat renaming succ_pos → 𝒱,factorial_succ → 𝒾,le_induction → 𝓳,cast_zero → 𝔁,lt_succ_of_le → 𝔧,not_le → 𝔲
open Polynomial renaming C → 𝓌,coeff_eq_zero_of_natDegree_lt → 𝓎,X → 𝓜,coeff_C_of_ne_zero → 𝔀,natDegree_sub_le → 𝔴,natDegree_mul_le → 𝔵,natDegree_C_mul_le → 𝔶,eval_sub → 𝔷,eval_prod → 𝔹,eval_pow → 𝔾,eval_mul → 𝕀,eval_eq_sum_range' → 𝕁,eval_X → 𝕂,eval_C → 𝕃,coeff_sub → 𝕄,coeff_mul_X_pow' → 𝕆,coeff_mul_C → 𝕊,coeff_C_zero → 𝕌,coeff_C_mul → 𝕍
open Real renaming sin → 𝒜,cos → 𝒢,norm_eq_abs → 𝒩,pi_pos → 𝒬,cot → 𝒯,sin_pos_of_pos_of_lt_pi → 𝒲,Gamma → 𝒶,cot_eq_cos_div_sin → 𝒹,rpow_pos_of_pos → 𝒿,sin_pi_div_six → 𝓃,hasDerivAt_sin → 𝓍,sin_sq_add_cos_sq → 𝓏,rpow_le_rpow_of_nonpos → 𝓑,sin_le_sin_of_le_of_le_pi_div_two → 𝓓,Gamma_add_one → 𝓔,cos_pos_of_mem_Ioo → 𝓘,rpow_natCast → 𝓚,sin_two_mul → 𝓠,rpow_le_one → 𝓢,rpow_add → 𝓣,summable_one_div_nat_pow → 𝓥,abs_cos_le_one → 𝓪,sin_three_mul → 𝓭,rpow_nonneg → 𝓰,sin_pi_div_three → 𝓹,cos_pi_div_three → 𝓺,zero_rpow → 𝓼,pi_lt_d2 → 𝔐,Gamma_pos_of_pos → 𝔘,abs_sin_le_abs → 𝔞,cos_two_mul → 𝔦,cos_sub_pi → 𝔨,sin_zero → 𝔩,exp_zero → 𝔪,sin_sub → 𝔬,sin_neg → 𝔭,sin_add → 𝔮,cos_neg → 𝔯,sqrt → 𝔱,sqrt_one → 𝕪,sqrt_le_sqrt → 𝕫,sq_sqrt → 𝕬,sin_pi_sub → 𝕭,sin_pi_div_two → 𝕮,sin_lt_sin_of_lt_of_le_pi_div_two → 𝕯,sin_add_pi_div_two → 𝕰,rpow_one → 𝕱,rpow_le_rpow_of_exponent_ge → 𝕲,pow_div_factorial_le_exp → 𝕳,one_le_rpow_of_pos_of_le_one_of_nonpos → 𝕴,hasDerivAt_cos → 𝕵,exp → 𝕶,dist_eq → 𝕷,cos_three_mul → 𝕸,cos_sq' → 𝕹,cos_pi_div_two → 𝕺,cos_pi_div_six → 𝕻,cos_le_cos_of_nonneg_of_le_pi → 𝕼,cos_add_pi_div_two → 𝕽,cos_add_int_mul_two_pi → 𝕾,continuousAt_rpow_const → 𝕿,Gamma_one → 𝖀,Gamma_nat_eq_factorial → 𝖁,Gamma_mul_Gamma_one_sub → 𝖂
open Set renaming uIoc_of_le → 𝒸,uIcc_of_le → 𝓛,uIcc_subset_uIcc → 𝓾,uIoc → 𝔎,uIcc → 𝔏,Ioc_subset_Icc_self → 𝔔,right_mem_uIcc → 𝔢,left_mem_uIcc → 𝔥


namespace MO508837Proof

open Filter Topology MeasureTheory
open scoped Real

/-- The `m`-th derivative of `ε ↦ OMA.S_mo_508837.g k ε` at `ε = 0`. -/
noncomputable def G (m k : ℕ) : ℝ :=
  iteratedDeriv m (OMA.S_mo_508837.g (k : ℝ)) 0

/-- Explicit closed-form rational coefficient `s_{2n}` for `n ≥ 2`:
`s_{2n} = (2n - 4)! * (n - 7/4 + 1 / 4^(n - 1) - 1 / (4 * 9^(n - 1)))`. -/
def sCoeff (n : ℕ) : ℚ :=
  ((2 * n - 4).factorial : ℚ) *
    ((n : ℚ) - 7 / 4 + 1 / (4 : ℚ) ^ (n - 1) - 1 / (4 * (9 : ℚ) ^ (n - 1)))

/-! ### Section 1: Gamma reflection factorization of `g(k, x)` -/

/-- The polynomial factor `∏_{j=1}^{k-1} (j^2 - x^2)`. -/
noncomputable def prodTerm (k : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ 𝔰          1 k, ((j : ℝ) ^ 2 - x ^ 2)

/-- The coefficient `c_k(x) = prodTerm k x / (2k)!`. -/
noncomputable def cTerm (k : ℕ) (x : ℝ) : ℝ :=
  prodTerm k x / ((2 * k).factorial : ℝ)

/-- The rational factor `prodTerm k x / ((2k)! * (k^2 - x^2))`. -/
noncomputable def rTerm (k : ℕ) (x : ℝ) : ℝ :=
  prodTerm k x / (((2 * k).factorial : ℝ) * ((k : ℝ) ^ 2 - x ^ 2))

/-- The reciprocal sinc factor `π x / sin(π x)` (with removable singularity `1` at `0`). -/
noncomputable def sincInv (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.pi * x / 𝒜        (Real.pi * x)

/-- Real value of `ζ(m) = ∑_{j=0}^∞ 1 / (j + 1)^m`. -/
noncomputable def zetaReal (m : ℕ) : ℝ :=
  ∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℝ) ^ m)

lemma gamma_one_add_mul_one_sub {x : ℝ} :
    𝒶          (1 + x) * 𝒶          (1 - x) = sincInv x := by
  by_cases hx : x = 0
  · subst hx
    simp [sincInv, 𝖀             ]
  · rw [sincInv, if_neg hx]
    have h1 : 𝒶          (1 + x) = x * 𝒶          x := by
      rw [add_comm]
      exact 𝓔                  hx
    rw [h1, mul_assoc, 𝖂                           ]
    ring

lemma gamma_shift_prod {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    𝒶          ((k : ℝ) + 1 + x) * 𝒶          ((k : ℝ) + 1 - x) =
      ((k : ℝ) ^ 2 - x ^ 2) * prodTerm k x * sincInv x := by
  induction k, hk using 𝓳                with
  | base =>
    simp only [Nat.cast_one, prodTerm, 𝔣              , 𝔟                , mul_one]
    have h1 : (1 : ℝ) + 1 + x = (1 + x) + 1 := by ring
    have h2 : (1 : ℝ) + 1 - x = (1 - x) + 1 := by ring
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [(abs_lt.mp hx).1]
    have hx2 : (1 : ℝ) - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    rw [h1, h2, 𝓔                  hx1, 𝓔                  hx2]
    calc
      (1 + x) * 𝒶          (1 + x) * ((1 - x) * 𝒶          (1 - x))
          = (1 ^ 2 - x ^ 2) * (𝒶          (1 + x) * 𝒶          (1 - x)) := by ring
      _ = (1 ^ 2 - x ^ 2) * sincInv x := by rw [gamma_one_add_mul_one_sub]
  | succ k hk ih =>
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h1 : ((k + 1 : ℕ) : ℝ) + 1 + x = ((k : ℝ) + 1 + x) + 1 := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : ℝ) + 1 - x = ((k : ℝ) + 1 - x) + 1 := by push_cast; ring
    have hx1 : (k : ℝ) + 1 + x ≠ 0 := by linarith [(abs_lt.mp hx).1]
    have hx2 : (k : ℝ) + 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    rw [h1, h2, 𝓔                  hx1, 𝓔                  hx2]
    have hprod : prodTerm (k + 1) x = prodTerm k x * ((k : ℝ) ^ 2 - x ^ 2) := by
      unfold prodTerm
      exact 𝓉                        hk _
    calc
      ((k : ℝ) + 1 + x) * 𝒶          ((k : ℝ) + 1 + x) *
          (((k : ℝ) + 1 - x) * 𝒶          ((k : ℝ) + 1 - x))
          = (((k + 1 : ℕ) : ℝ) ^ 2 - x ^ 2) *
              (𝒶          ((k : ℝ) + 1 + x) * 𝒶          ((k : ℝ) + 1 - x)) := by
            push_cast; ring
      _ = (((k + 1 : ℕ) : ℝ) ^ 2 - x ^ 2) *
            (((k : ℝ) ^ 2 - x ^ 2) * prodTerm k x * sincInv x) := by rw [ih]
      _ = (((k + 1 : ℕ) : ℝ) ^ 2 - x ^ 2) * prodTerm (k + 1) x * sincInv x := by
            rw [hprod]; ring

lemma g_eq_sincInv_mul_rTerm {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    OMA.S_mo_508837.g (k : ℝ) x = sincInv x * rTerm k x := by
  unfold OMA.S_mo_508837.g rTerm
  have hgam : 𝒶          (2 * (k : ℝ) + 1) = ((2 * k).factorial : ℝ) := by
    have h2 : 2 * (k : ℝ) + 1 = ((2 * k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h2, 𝖁                          ]
  have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (k : ℝ) ^ 2 - x ^ 2 ≠ 0 := by
    have hlt : x ^ 2 < 1 := by nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
    nlinarith
  have hp1 : 0 < (k : ℝ) + 1 + x := by linarith [(abs_lt.mp hx).1]
  have hp2 : 0 < (k : ℝ) + 1 - x := by linarith [(abs_lt.mp hx).2]
  have hgp : 𝒶          ((k : ℝ) + 1 + x) * 𝒶          ((k : ℝ) + 1 - x) ≠ 0 :=
    mul_ne_zero (ne_of_gt (𝔘                     hp1)) (ne_of_gt (𝔘                     hp2))
  have ha1 : (k : ℝ) + x + 1 = (k : ℝ) + 1 + x := by ring
  have ha2 : (k : ℝ) - x + 1 = (k : ℝ) + 1 - x := by ring
  rw [hgam, ha1, ha2,
    show ((k : ℝ) + x) ^ 2 * ((k : ℝ) - x) ^ 2 = ((k : ℝ) ^ 2 - x ^ 2) ^ 2 by ring]
  have hsimp :
      1 / (((k : ℝ) ^ 2 - x ^ 2) ^ 2 *
          (((2 * k).factorial : ℝ) /
            (𝒶          ((k : ℝ) + 1 + x) * 𝒶          ((k : ℝ) + 1 - x)))) =
      (𝒶          ((k : ℝ) + 1 + x) * 𝒶          ((k : ℝ) + 1 - x)) /
        (((k : ℝ) ^ 2 - x ^ 2) ^ 2 * ((2 * k).factorial : ℝ)) := by
    field_simp
  rw [hsimp, gamma_shift_prod hk hx]
  field_simp

lemma riemannZeta_two_mul_re {n : ℕ} (hn : 1 ≤ n) :
    (riemannZeta (2 * (n : ℂ))).re = zetaReal (2 * n) := by
  have hre : 1 < (2 * (n : ℂ)).re := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [𝓨             , 𝕓               , 𝕘                 , 𝕚               ,
      𝕙                 , mul_zero, sub_zero]
    linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hterm : ∀ j : ℕ, (1 : ℂ) / ((j : ℂ) + 1) ^ (2 * (n : ℂ)) =
      (((1 : ℝ) / ((j + 1 : ℝ) ^ (2 * n)) : ℝ) : ℂ) := by
    intro j
    have hpow : ((j : ℂ) + 1) ^ (2 * (n : ℂ)) = (((j + 1 : ℝ) ^ (2 * n) : ℝ) : ℂ) := by
      have : (2 * (n : ℂ)) = ((2 * n : ℕ) : ℂ) := by push_cast; ring
      rw [this, 𝕜                   ]
      push_cast
      rfl
    rw [hpow]
    push_cast
    rfl
  simp_rw [hterm]
  rw [← 𝕔                  , 𝒻                ]
  rfl

lemma abs_cTerm_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| ≤ 1) :
    |cTerm k x| ≤ (1 / 4 : ℝ) ^ (k - 1) := by
  induction k, hk using 𝓳                with
  | base =>
    simp [cTerm, prodTerm]
    norm_num
  | succ k hk ih =>
    have hprod : prodTerm (k + 1) x = prodTerm k x * ((k : ℝ) ^ 2 - x ^ 2) := by
      unfold prodTerm
      exact 𝓉                        hk _
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, 𝒾                 , 𝒾                 ]
      push_cast
      ring
    have hc : cTerm (k + 1) x =
        cTerm k x * (((k : ℝ) ^ 2 - x ^ 2) /
          (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) := by
      unfold cTerm
      rw [hprod, hfac]
      ring
    rw [hc, abs_mul]
    have hhk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hxsq : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 :=
      ⟨sq_nonneg x, by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]⟩
    have hratio : |((k : ℝ) ^ 2 - x ^ 2) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))| ≤
        1 / 4 := by
      rw [abs_of_nonneg (div_nonneg (by nlinarith) (by positivity))]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      nlinarith
    have hpow : (1 / 4 : ℝ) ^ (k + 1 - 1) = (1 / 4 : ℝ) ^ (k - 1) * (1 / 4 : ℝ) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow]
    exact mul_le_mul ih hratio (abs_nonneg _) (by positivity)

/-! ### Section 2: Fourier proof of cotangent partial fractions & zeta generating function -/

/-- Auxiliary continuous function `t ↦ cos(z * (t - π))` lifted to `AddCircle (2π)`. -/
noncomputable def cosCircle (z : ℝ) : C(AddCircle (2 * Real.pi), ℂ) :=
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  ⟨AddCircle.liftIco (2 * Real.pi) 0 (fun t : ℝ => 𝓬           ((z : ℂ) * ((t : ℂ) - Real.pi))),
    AddCircle.liftIco_continuous (by
      simp only [zero_add, 𝓊                  , zero_sub, mul_neg, 𝓱              ]
      congr 1
      push_cast
      ring)
      (by
        apply Continuous.continuousOn
        fun_prop)⟩

lemma fourierCoeff_cosCircle [Fact (0 < 2 * Real.pi)] {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (n : ℤ) :
    fourierCoeff (cosCircle z) n =
      ((𝒜        (Real.pi * z) / Real.pi : ℝ) : ℂ) * ((z : ℂ) / ((z : ℂ) ^ 2 - (n : ℂ) ^ 2)) := by
  rw [fourierCoeff_eq_intervalIntegral (cosCircle z) n 0]
  have hcongr :
      ∫ x in (0 : ℝ)..0 + 2 * Real.pi, (fourier (-n) (x : AddCircle (2 * Real.pi))) •
          (cosCircle z (x : AddCircle (2 * Real.pi))) =
      ∫ x in (0 : ℝ)..2 * Real.pi,
          𝒦           (-Complex.I * (n : ℂ) * (x : ℂ)) *
            𝓬           ((z : ℂ) * ((x : ℂ) - Real.pi)) := by
    rw [zero_add]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [𝒸              (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hx
    by_cases hlt : x < 2 * Real.pi
    · have hxIco : x ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := ⟨le_of_lt hx.1, by linarith⟩
      change (fourier (-n) (x : AddCircle (2 * Real.pi))) *
          AddCircle.liftIco (2 * Real.pi) 0 _ (x : AddCircle (2 * Real.pi)) = _
      rw [AddCircle.liftIco_coe_apply hxIco, fourier_coe_apply]
      congr 1
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    · have hxeq : x = 2 * Real.pi := le_antisymm hx.2 (not_lt.mp hlt)
      subst hxeq
      have hzero : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
        simp [AddCircle.coe_period]
      change (fourier (-n) ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi))) *
          AddCircle.liftIco (2 * Real.pi) 0 _ ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = _
      rw [hzero, AddCircle.liftIco_coe_apply
        (⟨le_refl _, by positivity⟩ : (0 : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi))]
      rw [fourier_coe_apply]
      have hexp : 𝒦           (-Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have : -Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            (-n : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, 𝓙                               ]
      rw [hexp, one_mul]
      simp only [𝓊                  , mul_zero, zero_div, 𝕛               , one_mul, zero_sub,
        mul_neg, 𝓱              ]
      congr 1
      push_cast
      ring
  rw [hcongr]
  have hzn1 : (z : ℂ) - (n : ℂ) ≠ 0 := by
    intro h
    have hre : z = (n : ℝ) := by
      have := congr_arg 𝔫          h
      simp at this
      linarith
    have : (0 : ℤ) < n ∧ n < 1 := by
      constructor
      · exact_mod_cast (hre ▸ hz0)
      · exact_mod_cast (hre ▸ hz1)
    omega
  have hzn2 : (z : ℂ) + (n : ℂ) ≠ 0 := by
    intro h
    have hre : z = -(n : ℝ) := by
      have := congr_arg 𝔫          h
      simp at this
      linarith
    have : (0 : ℤ) < -n ∧ -n < 1 := by
      constructor
      · exact_mod_cast (hre ▸ hz0)
      · exact_mod_cast (hre ▸ hz1)
    omega
  let F : ℝ → ℂ := fun t =>
    𝒦           (Complex.I * ((z : ℂ) - (n : ℂ)) * (t : ℂ) - Complex.I * (z : ℂ) * Real.pi) /
        (2 * Complex.I * ((z : ℂ) - (n : ℂ))) -
      𝒦           (-Complex.I * ((z : ℂ) + (n : ℂ)) * (t : ℂ) + Complex.I * (z : ℂ) * Real.pi) /
        (2 * Complex.I * ((z : ℂ) + (n : ℂ)))
  have hderiv : ∀ t ∈ 𝔏        (0 : ℝ) (2 * Real.pi),
      HasDerivAt F
        (𝒦           (-Complex.I * (n : ℂ) * (t : ℂ)) *
          𝓬           ((z : ℂ) * ((t : ℂ) - Real.pi))) t := by
    intro t _
    have hA : HasDerivAt
        (fun x : ℝ => 𝒦           (Complex.I * ((z : ℂ) - (n : ℂ)) * (x : ℂ) -
          Complex.I * (z : ℂ) * Real.pi) / (2 * Complex.I * ((z : ℂ) - (n : ℂ))))
        (𝒦           (Complex.I * ((z : ℂ) - (n : ℂ)) * (t : ℂ) -
          Complex.I * (z : ℂ) * Real.pi) / 2) t := by
      have hl : HasDerivAt
          (fun x : ℝ => Complex.I * ((z : ℂ) - (n : ℂ)) * (x : ℂ) -
            Complex.I * (z : ℂ) * Real.pi)
          (Complex.I * ((z : ℂ) - (n : ℂ))) t := by
        simpa using ((𝓐.hasDerivAt                 (x := t)).const_mul
          (Complex.I * ((z : ℂ) - (n : ℂ)))).sub_const (Complex.I * (z : ℂ) * Real.pi)
      have he := (hl.cexp).div_const (2 * Complex.I * ((z : ℂ) - (n : ℂ)))
      have heq : 𝒦           (Complex.I * ((z : ℂ) - (n : ℂ)) * (t : ℂ) -
          Complex.I * (z : ℂ) * Real.pi) * (Complex.I * ((z : ℂ) - (n : ℂ))) /
          (2 * Complex.I * ((z : ℂ) - (n : ℂ))) =
          𝒦           (Complex.I * ((z : ℂ) - (n : ℂ)) * (t : ℂ) -
            Complex.I * (z : ℂ) * Real.pi) / 2 := by
        field_simp [Complex.I_ne_zero, hzn1]
      exact heq ▸ he
    have hB : HasDerivAt
        (fun x : ℝ => 𝒦           (-Complex.I * ((z : ℂ) + (n : ℂ)) * (x : ℂ) +
          Complex.I * (z : ℂ) * Real.pi) / (2 * Complex.I * ((z : ℂ) + (n : ℂ))))
        (-𝒦           (-Complex.I * ((z : ℂ) + (n : ℂ)) * (t : ℂ) +
          Complex.I * (z : ℂ) * Real.pi) / 2) t := by
      have hl : HasDerivAt
          (fun x : ℝ => -Complex.I * ((z : ℂ) + (n : ℂ)) * (x : ℂ) +
            Complex.I * (z : ℂ) * Real.pi)
          (-Complex.I * ((z : ℂ) + (n : ℂ))) t := by
        simpa using ((𝓐.hasDerivAt                 (x := t)).const_mul
          (-Complex.I * ((z : ℂ) + (n : ℂ)))).add_const (Complex.I * (z : ℂ) * Real.pi)
      have he := (hl.cexp).div_const (2 * Complex.I * ((z : ℂ) + (n : ℂ)))
      have heq : 𝒦           (-Complex.I * ((z : ℂ) + (n : ℂ)) * (t : ℂ) +
          Complex.I * (z : ℂ) * Real.pi) * (-Complex.I * ((z : ℂ) + (n : ℂ))) /
          (2 * Complex.I * ((z : ℂ) + (n : ℂ))) =
          -𝒦           (-Complex.I * ((z : ℂ) + (n : ℂ)) * (t : ℂ) +
            Complex.I * (z : ℂ) * Real.pi) / 2 := by
        field_simp [Complex.I_ne_zero, hzn2]
      exact heq ▸ he
    have hsub := hA.sub hB
    have hEq :
        𝒦           (Complex.I * ((z : ℂ) - (n : ℂ)) * (t : ℂ) -
            Complex.I * (z : ℂ) * Real.pi) / 2 -
          -𝒦           (-Complex.I * ((z : ℂ) + (n : ℂ)) * (t : ℂ) +
            Complex.I * (z : ℂ) * Real.pi) / 2 =
        𝒦           (-Complex.I * (n : ℂ) * (t : ℂ)) *
          𝓬           ((z : ℂ) * ((t : ℂ) - Real.pi)) := by
      rw [𝓬          ]
      have he1 : Complex.I * ((z : ℂ) - (n : ℂ)) * (t : ℂ) - Complex.I * (z : ℂ) * Real.pi =
          -Complex.I * (n : ℂ) * (t : ℂ) + (z : ℂ) * ((t : ℂ) - Real.pi) * Complex.I := by ring
      have he2 : -Complex.I * ((z : ℂ) + (n : ℂ)) * (t : ℂ) + Complex.I * (z : ℂ) * Real.pi =
          -Complex.I * (n : ℂ) * (t : ℂ) + -((z : ℂ) * ((t : ℂ) - Real.pi) * Complex.I) := by ring
      rw [he1, he2, 𝒽              , 𝒽              ]
      ring
    exact hEq ▸ hsub
  have hint : IntervalIntegrable
      (fun t : ℝ => 𝒦           (-Complex.I * (n : ℂ) * (t : ℂ)) *
        𝓬           ((z : ℂ) * ((t : ℂ) - Real.pi))) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have he_n1 : 𝒦           (Complex.I * ((z : ℂ) - (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) -
      Complex.I * (z : ℂ) * Real.pi) = 𝒦           (Complex.I * (z : ℂ) * Real.pi) := by
    have : Complex.I * ((z : ℂ) - (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) -
        Complex.I * (z : ℂ) * Real.pi =
        Complex.I * (z : ℂ) * Real.pi + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, 𝒽              , 𝓙                               , mul_one]
  have he_n2 : 𝒦           (-Complex.I * ((z : ℂ) + (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) +
      Complex.I * (z : ℂ) * Real.pi) = 𝒦           (-Complex.I * (z : ℂ) * Real.pi) := by
    have : -Complex.I * ((z : ℂ) + (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) +
        Complex.I * (z : ℂ) * Real.pi =
        -Complex.I * (z : ℂ) * Real.pi + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, 𝒽              , 𝓙                               , mul_one]
  rw [he_n1, he_n2]
  simp only [𝓊                  , mul_zero, zero_sub, zero_add]
  have hsin2 : 𝒦           (Complex.I * (z : ℂ) * Real.pi) -
      𝒦           (-(Complex.I * (z : ℂ) * Real.pi)) =
      2 * Complex.I * ((𝒜        (Real.pi * z) : ℝ) : ℂ) := by
    rw [𝓅                 , 𝕐          ]
    have e1 : -((Real.pi : ℂ) * (z : ℂ)) * Complex.I = -(Complex.I * (z : ℂ) * Real.pi) := by ring
    have e2 : (Real.pi : ℂ) * (z : ℂ) * Complex.I = Complex.I * (z : ℂ) * Real.pi := by ring
    simp only [𝔚                 , e1, e2]
    have hI2 : Complex.I * Complex.I = -1 := 𝓲              
    linear_combination
      -(𝒦           (-(Complex.I * ↑z * ↑π)) - 𝒦           (Complex.I * ↑z * ↑π)) * hI2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsq : (z : ℂ) ^ 2 - (n : ℂ) ^ 2 = ((z : ℂ) - (n : ℂ)) * ((z : ℂ) + (n : ℂ)) := by ring
  have hsqne : (z : ℂ) ^ 2 - (n : ℂ) ^ 2 ≠ 0 := hsq ▸ mul_ne_zero hzn1 hzn2
  simp only [𝕒                , 𝕗                 , 𝔙                 , 𝔚                 ,
    𝕖                   ]
  have hneg : -Complex.I * (z : ℂ) * Real.pi = -(Complex.I * (z : ℂ) * Real.pi) := by ring
  have hcomb :
      𝒦           (Complex.I * (z : ℂ) * Real.pi) / (2 * Complex.I * ((z : ℂ) - (n : ℂ))) -
      𝒦           (-(Complex.I * (z : ℂ) * Real.pi)) / (2 * Complex.I * ((z : ℂ) + (n : ℂ))) -
      (𝒦           (-(Complex.I * (z : ℂ) * Real.pi)) / (2 * Complex.I * ((z : ℂ) - (n : ℂ))) -
      𝒦           (Complex.I * (z : ℂ) * Real.pi) / (2 * Complex.I * ((z : ℂ) + (n : ℂ)))) =
      (𝒦           (Complex.I * (z : ℂ) * Real.pi) -
        𝒦           (-(Complex.I * (z : ℂ) * Real.pi))) *
        (1 / (2 * Complex.I * ((z : ℂ) - (n : ℂ))) +
          1 / (2 * Complex.I * ((z : ℂ) + (n : ℂ)))) := by ring
  rw [hneg, hcomb, hsin2]
  field_simp [Complex.I_ne_zero, hzn1, hzn2, hpi, hsqne]
  ring

lemma hasSum_cot_partial_frac_int {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun n : ℤ => z / (z ^ 2 - (n : ℝ) ^ 2)) (Real.pi * 𝒯        (Real.pi * z)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hfc : ∀ n : ℤ, fourierCoeff (cosCircle z) n =
      ((𝒜        (Real.pi * z) / Real.pi * (z / (z ^ 2 - (n : ℝ) ^ 2)) : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeff_cosCircle hz0 hz1 n]
    push_cast
    rfl
  have hsumm_real : Summable (fun n : ℤ => z / (z ^ 2 - (n : ℝ) ^ 2)) := by
    have hnat : Summable (fun m : ℕ => z / (z ^ 2 - ((m : ℝ) ^ 2))) := by
      have htail : Summable (fun m : ℕ => |z / (z ^ 2 - ((m + 2 : ℕ) : ℝ) ^ 2)|) := by
        apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (f := fun m : ℕ => 2 * z / ((m + 2 : ℝ) ^ 2))
        · intro m
          have hm : (2 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 m
          have hden : ((m + 2 : ℕ) : ℝ) ^ 2 - z ^ 2 ≥ ((m + 2 : ℕ) : ℝ) ^ 2 / 2 := by
            nlinarith
          have hpos : 0 < ((m + 2 : ℕ) : ℝ) ^ 2 - z ^ 2 := by nlinarith
          rw [abs_of_neg (div_neg_of_pos_of_neg hz0 (by linarith))]
          have hsub : -(z / (z ^ 2 - ((m + 2 : ℕ) : ℝ) ^ 2)) =
              z / (((m + 2 : ℕ) : ℝ) ^ 2 - z ^ 2) := by
            rw [← div_neg]; congr 1; ring
          rw [hsub]
          have h1 : z / (((m + 2 : ℕ) : ℝ) ^ 2 - z ^ 2) ≤ z / (((m + 2 : ℕ) : ℝ) ^ 2 / 2) :=
            div_le_div_of_nonneg_left (le_of_lt hz0) (by positivity) hden
          calc z / (((m + 2 : ℕ) : ℝ) ^ 2 - z ^ 2)
              ≤ z / (((m + 2 : ℕ) : ℝ) ^ 2 / 2) := h1
            _ = 2 * z / ((m + 2 : ℝ) ^ 2) := by
                have hmne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
                push_cast at hmne ⊢
                field_simp [hmne]
        · have h2 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) :=
            𝓥.mpr                             (by norm_num)
          have hshift := (summable_nat_add_iff 2).mpr h2
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hshift.mul_left (2 * z)
      exact (summable_nat_add_iff 2).mp htail.of_abs
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat, ?_⟩
    simpa using hnat
  have hsumm_fc : Summable (fourierCoeff (cosCircle z)) := by
    have h1 := hsumm_real.mul_left (𝒜        (Real.pi * z) / Real.pi)
    have h2 : Summable (fun n : ℤ =>
        ((𝒜        (Real.pi * z) / Real.pi * (z / (z ^ 2 - (n : ℝ) ^ 2)) : ℝ) : ℂ)) :=
      𝓐.summable                 h1
    have hfc_eq : fourierCoeff (cosCircle z) =
        fun n : ℤ => ((𝒜        (Real.pi * z) / Real.pi * (z / (z ^ 2 - (n : ℝ) ^ 2)) : ℝ) : ℂ) :=
      funext hfc
    rw [hfc_eq]
    exact h2
  have hfs := hasSum_fourier_series_of_summable hsumm_fc
  have heval := hfs.map (ContinuousMap.evalCLM ℂ (0 : AddCircle (2 * Real.pi)))
    (ContinuousLinearMap.continuous _)
  have h0coe : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by simp
  have hzero : cosCircle z (0 : AddCircle (2 * Real.pi)) = ((𝒢        (Real.pi * z) : ℝ) : ℂ) := by
    rw [h0coe]
    dsimp only [cosCircle, ContinuousMap.coe_mk]
    rw [AddCircle.liftIco_coe_apply
      (⟨le_refl _, by positivity⟩ : (0 : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi))]
    simp only [𝓊                  , zero_sub, mul_neg, 𝓱              , 𝓆                 ]
    congr 1
    push_cast
    ring
  have hf0 : ∀ n : ℤ, (fourier n (0 : AddCircle (2 * Real.pi)) : ℂ) = 1 := by
    intro n
    rw [h0coe]
    simp
  have hre : HasSum (fun n : ℤ => 𝒜        (Real.pi * z) / Real.pi * (z / (z ^ 2 - (n : ℝ) ^ 2)))
      (𝒢        (Real.pi * z)) := by
    have hmap := heval.map 𝔊             𝔊.continuous            
    have hval : 𝔊             ((ContinuousMap.evalCLM ℂ (0 : AddCircle (2 * Real.pi)))
        (cosCircle z)) = 𝒢        (Real.pi * z) := by
      simp only [ContinuousMap.evalCLM_apply, hzero, 𝔗                  , 𝒻                ]
    rw [hval] at hmap
    refine hmap.congr_fun fun n => ?_
    simp only [𝔓                  , ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hf0, mul_one, hfc, 𝔗                  , 𝒻                ]
  have hsin_pos : 0 < 𝒜        (Real.pi * z) :=
    𝒲                            (mul_pos 𝒬           hz0)
      (by nlinarith [𝒬          ])
  have hsin_ne : 𝒜        (Real.pi * z) ≠ 0 := ne_of_gt hsin_pos
  have hmul := hre.mul_left (Real.pi / 𝒜        (Real.pi * z))
  have hsimp : (fun n : ℤ => Real.pi / 𝒜        (Real.pi * z) *
      (𝒜        (Real.pi * z) / Real.pi * (z / (z ^ 2 - (n : ℝ) ^ 2)))) =
      (fun n : ℤ => z / (z ^ 2 - (n : ℝ) ^ 2)) := by
    funext n
    field_simp [hsin_ne, Real.pi_ne_zero]
  rw [hsimp] at hmul
  have hrhs : Real.pi / 𝒜        (Real.pi * z) * 𝒢        (Real.pi * z) =
      Real.pi * 𝒯        (Real.pi * z) := by
    rw [𝒹                      ]
    ring
  exact hrhs ▸ hmul

lemma tendsto_sum_cot_partial_frac {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Tendsto (fun M : ℕ => ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ), (1 : ℝ) / (z + (j : ℝ)))
      atTop (𝓝 (Real.pi * 𝒯        (Real.pi * z))) := by
  have hsum := hasSum_cot_partial_frac_int hz0 hz1
  have hsplit : ∀ M : ℕ,
      ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ), z / (z ^ 2 - (j : ℝ) ^ 2) =
      1 / z + ∑ n ∈ 𝒥            M, 2 * z / (z ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro M
    induction M with
    | zero =>
      simp only [𝔁            , neg_zero, 𝔇              , 𝓻                   , 𝔒            ,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, 𝔃                ,
        𝔄               , add_zero]
      field_simp [ne_of_gt hz0]
    | succ M ih =>
      have hIcc : 𝒪          (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ))
            (𝒪          (-(M : ℤ)) (M : ℤ))) := by
        ext j; simp only [𝒰             , 𝓁                ]; omega
      have hmem1 : ((M + 1 : ℕ) : ℤ) ∉ insert (-((M + 1 : ℕ) : ℤ))
          (𝒪          (-(M : ℤ)) (M : ℤ)) := by
        simp only [𝓁                , 𝒰             ]; omega
      have hmem2 : (-((M + 1 : ℕ) : ℤ)) ∉ 𝒪          (-(M : ℤ)) (M : ℤ) := by
        simp only [𝒰             ]; omega
      rw [hIcc, 𝓀                 hmem1, 𝓀                 hmem2, ih, 𝒳                    ]
      simp only [𝔅           , 𝓴               , neg_sq]
      ring
  have hfil : Tendsto (fun M : ℕ => 𝒪          (-(M : ℤ)) (M : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun x => x.natAbs), fun M hM x hx => ?_⟩
    simp only [𝒰             ]
    have hle : x.natAbs ≤ M := le_trans (𝓽             (f := 𝔳         ) hx) hM
    omega
  have htend : Tendsto (fun M : ℕ =>
      ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ), z / (z ^ 2 - (j : ℝ) ^ 2))
      atTop (𝓝 (Real.pi * 𝒯        (Real.pi * z))) := hsum.comp hfil
  have heq : ∀ M : ℕ,
      ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ), (1 : ℝ) / (z + (j : ℝ)) =
      ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ), z / (z ^ 2 - (j : ℝ) ^ 2) := by
    intro M
    rw [hsplit M]
    induction M with
    | zero =>
      simp
    | succ M ih =>
      have hIcc : 𝒪          (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ))
            (𝒪          (-(M : ℤ)) (M : ℤ))) := by
        ext j; simp only [𝒰             , 𝓁                ]; omega
      have hmem1 : ((M + 1 : ℕ) : ℤ) ∉ insert (-((M + 1 : ℕ) : ℤ))
          (𝒪          (-(M : ℤ)) (M : ℤ)) := by
        simp only [𝓁                , 𝒰             ]; omega
      have hmem2 : (-((M + 1 : ℕ) : ℤ)) ∉ 𝒪          (-(M : ℤ)) (M : ℤ) := by
        simp only [𝒰             ]; omega
      rw [hIcc, 𝓀                 hmem1, 𝓀                 hmem2, ih, 𝒳                    ]
      simp only [𝔅           , 𝓴               ]
      have hp1 : z + ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp2 : z + -((M + 1 : ℕ) : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            M
        linarith
      have hsq : z ^ 2 - ((M + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by
        have : z ^ 2 - ((M + 1 : ℕ) : ℝ) ^ 2 =
            (z + ((M + 1 : ℕ) : ℝ)) * (z + -((M + 1 : ℕ) : ℝ)) := by ring
        rw [this]
        exact mul_ne_zero hp1 hp2
      field_simp [hp1, hp2, hsq]
      ring
  exact htend.congr (fun M => (heq M).symm)

lemma zetaReal_le_two {m : ℕ} (hm : 2 ≤ m) : zetaReal m ≤ 2 := by
  have hsumm : Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℝ) ^ m)) := by
    have h2 : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) ^ m)) :=
      𝓥.mpr                             (by omega)
    simpa using (summable_nat_add_iff 1).mpr h2
  have htele : HasSum (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℝ) * (j + 2 : ℝ))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
    have hsum : ∀ N : ℕ, ∑ j ∈ 𝒥            N, (1 : ℝ) / ((j + 1 : ℝ) * (j + 2 : ℝ)) =
        1 - 1 / ((N + 1 : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [𝒳                    , ih]
        have h1 : (N + 1 : ℝ) ≠ 0 := by positivity
        have h2 : (N + 2 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [h1, h2]
        ring
    simp_rw [hsum]
    have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hsplit : zetaReal m = 1 + ∑' j : ℕ, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ^ m := by
    unfold zetaReal
    rw [hsumm.tsum_eq_zero_add]
    simp only [𝔁            , zero_add, one_pow, div_one]
  rw [hsplit]
  have hle : ∑' j : ℕ, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ^ m ≤
      ∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℝ) * (j + 2 : ℝ)) := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 1).mpr hsumm) htele.summable
    intro j
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have hge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have h2 : (((j + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ m :=
      pow_le_pow_right₀ hge1 hm
    push_cast at h2 ⊢
    nlinarith
  linarith [htele.tsum_eq]

lemma hasSum_zeta_partial_frac {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => z ^ 2 / (((m + 1 : ℕ) : ℝ) ^ 2 - z ^ 2))
      ((1 - Real.pi * z * 𝒯        (Real.pi * z)) / 2) := by
  have hcot := hasSum_cot_partial_frac_int hz0 hz1
  have hsplit : ∀ M : ℕ,
      ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ), z / (z ^ 2 - (j : ℝ) ^ 2) =
      1 / z + ∑ m ∈ 𝒥            M, 2 * z / (z ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro M
    induction M with
    | zero =>
      simp only [𝔁            , neg_zero, 𝔇              , 𝓻                   , 𝔒            ,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, 𝔃                ,
        𝔄               , add_zero]
      field_simp [ne_of_gt hz0]
    | succ M ih =>
      have hIcc : 𝒪          (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ))
            (𝒪          (-(M : ℤ)) (M : ℤ))) := by
        ext j; simp only [𝒰             , 𝓁                ]; omega
      have hmem1 : ((M + 1 : ℕ) : ℤ) ∉ insert (-((M + 1 : ℕ) : ℤ))
          (𝒪          (-(M : ℤ)) (M : ℤ)) := by
        simp only [𝓁                , 𝒰             ]; omega
      have hmem2 : (-((M + 1 : ℕ) : ℤ)) ∉ 𝒪          (-(M : ℤ)) (M : ℤ) := by
        simp only [𝒰             ]; omega
      rw [hIcc, 𝓀                 hmem1, 𝓀                 hmem2, ih, 𝒳                    ]
      simp only [𝔅           , 𝓴               , neg_sq]
      ring
  have hfil : Tendsto (fun M : ℕ => 𝒪          (-(M : ℤ)) (M : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun x => x.natAbs), fun M hM x hx => ?_⟩
    simp only [𝒰             ]
    have hle : x.natAbs ≤ M := le_trans (𝓽             (f := 𝔳         ) hx) hM
    omega
  have htend := (hcot.comp hfil).sub (tendsto_const_nhds (x := 1 / z))
  have htend2 : Tendsto (fun M : ℕ =>
      ∑ m ∈ 𝒥            M, z ^ 2 / (((m + 1 : ℕ) : ℝ) ^ 2 - z ^ 2))
      atTop (𝓝 ((1 - Real.pi * z * 𝒯        (Real.pi * z)) / 2)) := by
    have hm := htend.const_mul (-z / 2)
    have hrhs : -z / 2 * (Real.pi * 𝒯        (Real.pi * z) - 1 / z) =
        (1 - Real.pi * z * 𝒯        (Real.pi * z)) / 2 := by
      field_simp [ne_of_gt hz0]
      ring
    rw [hrhs] at hm
    refine hm.congr fun M => ?_
    dsimp only [𝔈            ]
    rw [hsplit M, add_sub_cancel_left, 𝒷             ]
    apply 𝒵                rfl
    intro m _
    have hden : ((m + 1 : ℕ) : ℝ) ^ 2 - z ^ 2 ≠ 0 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            m
      nlinarith
    have hden2 : z ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := fun h => hden (by linarith)
    field_simp [hden, hden2]
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · exact htend2
  · intro m
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            m
    apply div_nonneg (sq_nonneg _)
    nlinarith

/-- Helper: general Fubini summability on `ℕ × ℕ` from a summable row-norm majorant. -/
lemma summable_uncurry_of_norm_row_bound {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hb : Summable b) (hrow : ∀ k : ℕ, Summable (fun m => ‖a k m‖))
    (hle : ∀ k : ℕ, ∑' m : ℕ, ‖a k m‖ ≤ b k) :
    Summable (𝓒                a) := by
  have habs : Summable (fun p : ℕ × ℕ => ‖𝓒                a p‖) := by
    apply summable_of_sum_le (c := ∑' k : ℕ, b k) (fun _ => norm_nonneg _)
    intro s
    let K := s.sup Prod.fst + 1
    let M := s.sup Prod.snd + 1
    have hsub : s ⊆ 𝒥            K ×ˢ 𝒥            M := by
      intro ⟨k, m⟩ hkm
      simp only [𝓫                 , 𝒴               ]
      exact ⟨𝔧                 (𝓽             (f := Prod.fst) hkm),
             𝔧                 (𝓽             (f := Prod.snd) hkm)⟩
    calc ∑ p ∈ s, ‖𝓒                a p‖
        ≤ ∑ p ∈ 𝒥            K ×ˢ 𝒥            M, ‖𝓒                a p‖ :=
          𝕣                                     hsub (fun _ _ _ => norm_nonneg _)
      _ = ∑ k ∈ 𝒥            K, ∑ m ∈ 𝒥            M, ‖a k m‖ := 𝕡                  ..
      _ ≤ ∑ k ∈ 𝒥            K, b k := by
          apply 𝔂                
          intro k _
          exact le_trans ((hrow k).sum_le_tsum (𝒥            M) (fun _ _ => norm_nonneg _)) (hle k)
      _ ≤ ∑' k : ℕ, b k :=
          hb.sum_le_tsum (𝒥            K)
            (fun k _ => le_trans (tsum_nonneg fun _ => norm_nonneg _) (hle k))
  exact habs.of_norm

lemma hasSum_zeta_gf {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun n : ℕ => zetaReal (2 * (n + 1)) * z ^ (2 * (n + 1)))
      ((1 - Real.pi * z * 𝒯        (Real.pi * z)) / 2) := by
  have hnat := hasSum_zeta_partial_frac hz0 hz1
  let a : ℕ → ℕ → ℝ := fun m n => z ^ (2 * (n + 1)) / (((m + 1 : ℕ) : ℝ) ^ (2 * (n + 1)))
  have ha_nonneg : ∀ m n, 0 ≤ a m n := fun m n => by dsimp [a]; positivity
  have hrow : ∀ m : ℕ, HasSum (a m) (z ^ 2 / (((m + 1 : ℕ) : ℝ) ^ 2 - z ^ 2)) := by
    intro m
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            m
    have hq_nonneg : 0 ≤ z ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hq_lt : z ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have hgeom := (hasSum_geometric_of_lt_one hq_nonneg hq_lt).mul_left
      (z ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2)
    have hrhs : z ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 * (1 - z ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
        z ^ 2 / (((m + 1 : ℕ) : ℝ) ^ 2 - z ^ 2) := by
      have hmne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hden : ((m + 1 : ℕ) : ℝ) ^ 2 - z ^ 2 ≠ 0 := by nlinarith
      field_simp [hmne, hden]
    rw [hrhs] at hgeom
    refine hgeom.congr_fun fun n => ?_
    dsimp only [a]
    rw [div_pow, ← pow_mul, ← pow_mul]
    have h1 : z ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 * (z ^ (2 * n) / ((m + 1 : ℕ) : ℝ) ^ (2 * n)) =
        (z ^ 2 * z ^ (2 * n)) / (((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * n)) := by ring
    rw [h1, ← pow_add, ← pow_add]
    have : 2 + 2 * n = 2 * (n + 1) := by ring
    rw [this]
  have hcol : ∀ n : ℕ, HasSum (fun m => a m n) (zetaReal (2 * (n + 1)) * z ^ (2 * (n + 1))) := by
    intro n
    have hsumm : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + 1)))) := by
      have h2 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ (2 * (n + 1)))) :=
        𝓥.mpr                             (by omega)
      simpa using (summable_nat_add_iff 1).mpr h2
    have hm := hsumm.hasSum.mul_right (z ^ (2 * (n + 1)))
    refine hm.congr_fun fun m => ?_
    dsimp only [a]
    push_cast
    ring
  have hn_summ : Summable (fun n : ℕ => z ^ (2 * (n + 1))) := by
    have hgeom : Summable (fun n : ℕ => (z ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg z) (by nlinarith)
    have hm := hgeom.mul_left (z ^ 2)
    refine hm.congr fun n => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hprod_summ : Summable (𝓒                a) := by
    refine summable_uncurry_of_norm_row_bound hnat.summable ?_ ?_
    · intro m
      have h := (hrow m).summable
      refine h.congr fun n => ?_
      rw [𝒩               , abs_of_nonneg (ha_nonneg m n)]
    · intro m
      have heq : (fun n => ‖a m n‖) = a m := by
        funext n; rw [𝒩               , abs_of_nonneg (ha_nonneg m n)]
      rw [heq, (hrow m).tsum_eq]
  have hcol_summ : Summable (fun n : ℕ => zetaReal (2 * (n + 1)) * z ^ (2 * (n + 1))) := by
    apply Summable.of_nonneg_of_le
      (fun n => mul_nonneg (tsum_nonneg fun _ => by positivity) (by positivity))
      _ (hn_summ.mul_left 2)
    intro n
    exact mul_le_mul_of_nonneg_right (zetaReal_le_two (by omega)) (by positivity)
  have htsum_eq : ∑' n : ℕ, zetaReal (2 * (n + 1)) * z ^ (2 * (n + 1)) =
      (1 - Real.pi * z * 𝒯        (Real.pi * z)) / 2 := by
    calc ∑' n : ℕ, zetaReal (2 * (n + 1)) * z ^ (2 * (n + 1))
        = ∑' n : ℕ, ∑' m : ℕ, a m n := by simp_rw [fun n => (hcol n).tsum_eq]
      _ = ∑' m : ℕ, ∑' n : ℕ, a m n := hprod_summ.tsum_comm
      _ = ∑' m : ℕ, z ^ 2 / (((m + 1 : ℕ) : ℝ) ^ 2 - z ^ 2) := by
          simp_rw [fun m => (hrow m).tsum_eq]
      _ = (1 - Real.pi * z * 𝒯        (Real.pi * z)) / 2 := hnat.tsum_eq
  exact htsum_eq ▸ hcol_summ.hasSum

lemma hasSum_zeta_gf_deriv {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * zetaReal (2 * (n + 1)) * z ^ (2 * (n + 1)))
      (Real.pi ^ 2 * z ^ 2 / (4 * 𝒜        (Real.pi * z) ^ 2) -
        Real.pi * z * 𝒯        (Real.pi * z) / 4) := by
  let t : Set ℝ := Set.Ioo 0 (1 / 2)
  have ht_open : IsOpen t := isOpen_Ioo
  have ht_conn : IsPreconnected t := isPreconnected_Ioo
  let gfn : ℕ → ℝ → ℝ := fun n y => zetaReal (2 * (n + 1)) * y ^ (2 * (n + 1))
  let gfn' : ℕ → ℝ → ℝ := fun n y =>
    ((2 * (n + 1) : ℕ) : ℝ) * zetaReal (2 * (n + 1)) * y ^ (2 * n + 1)
  let u : ℕ → ℝ := fun n => 4 * ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * n + 1)
  have hu : Summable u := by
    have hgeom : Summable (fun n : ℕ => ((n : ℝ) * (1 / 2 : ℝ) ^ n)) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
      simpa using h
    have hsub : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hgeom
    apply Summable.of_nonneg_of_le (fun _ => by dsimp [u]; positivity) _ (hsub.mul_left 4)
    intro n
    dsimp [u]
    have hp : (1 / 2 : ℝ) ^ (2 * n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  have hbound : ∀ n : ℕ, ∀ y ∈ t, ‖gfn' n y‖ ≤ u n := by
    intro n y hy
    dsimp only [gfn', u]
    have hz_nonneg : 0 ≤ zetaReal (2 * (n + 1)) := tsum_nonneg fun _ => by positivity
    have hz_le : zetaReal (2 * (n + 1)) ≤ 2 := zetaReal_le_two (by omega)
    rw [𝒩               , abs_of_nonneg (by have := hy.1; positivity)]
    have hy_pow : y ^ (2 * n + 1) ≤ (1 / 2 : ℝ) ^ (2 * n + 1) :=
      pow_le_pow_left₀ (le_of_lt hy.1) (le_of_lt hy.2) _
    have h1 : ((2 * (n + 1) : ℕ) : ℝ) * zetaReal (2 * (n + 1)) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have h2 : 0 ≤ ((2 * (n + 1) : ℕ) : ℝ) * zetaReal (2 * (n + 1)) := by positivity
    exact mul_le_mul h1 hy_pow (pow_nonneg (le_of_lt hy.1) _) (by positivity)
  have hderiv_tsum : HasDerivAt (fun y => ∑' n : ℕ, gfn n y) (∑' n : ℕ, gfn' n z) z := by
    apply hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conn _ hbound (y₀ := z) ⟨hz0, hz1⟩ _
      ⟨hz0, hz1⟩
    · intro n y _
      have hp := (hasDerivAt_pow (2 * (n + 1)) y).const_mul (zetaReal (2 * (n + 1)))
      have heq : zetaReal (2 * (n + 1)) * (((2 * (n + 1) : ℕ) : ℝ) * y ^ (2 * (n + 1) - 1)) =
          gfn' n y := by
        dsimp only [gfn']
        have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [this]
        ring
      exact heq ▸ hp
    · exact (hasSum_zeta_gf hz0 (by linarith)).summable
  have hderiv_lhs : HasDerivAt (fun y => (1 - Real.pi * y * 𝒯        (Real.pi * y)) / 2)
      (Real.pi ^ 2 * z / (2 * 𝒜        (Real.pi * z) ^ 2) -
        Real.pi * 𝒯        (Real.pi * z) / 2) z := by
    have hsin_pos : 0 < 𝒜        (Real.pi * z) :=
      𝒲                            (mul_pos 𝒬           hz0) (by nlinarith [𝒬          ])
    have hsin_ne : 𝒜        (Real.pi * z) ≠ 0 := ne_of_gt hsin_pos
    have hmul : HasDerivAt (fun y => Real.pi * y) Real.pi z := by
      simpa using (hasDerivAt_id z).const_mul Real.pi
    have hcos : HasDerivAt (fun y => 𝒢        (Real.pi * y))
        (-𝒜        (Real.pi * z) * Real.pi) z := hmul.cos
    have hsin : HasDerivAt (fun y => 𝒜        (Real.pi * y))
        (𝒢        (Real.pi * z) * Real.pi) z := hmul.sin
    have hcot : HasDerivAt (fun y => 𝒯        (Real.pi * y))
        (-Real.pi / 𝒜        (Real.pi * z) ^ 2) z := by
      have hdiv := hcos.div hsin hsin_ne
      change HasDerivAt (fun y => 𝒢        (Real.pi * y) / 𝒜        (Real.pi * y)) _ z at hdiv
      have hfun : (fun y => 𝒢        (Real.pi * y) / 𝒜        (Real.pi * y)) =
          (fun y => 𝒯        (Real.pi * y)) := by
        funext y; exact (𝒹                       _).symm
      rw [hfun] at hdiv
      have hval : (-𝒜        (Real.pi * z) * Real.pi * 𝒜        (Real.pi * z) -
          𝒢        (Real.pi * z) * (𝒢        (Real.pi * z) * Real.pi)) /
          𝒜        (Real.pi * z) ^ 2 = -Real.pi / 𝒜        (Real.pi * z) ^ 2 := by
        have hsc := 𝓏                      (Real.pi * z)
        field_simp [hsin_ne]
        nlinarith
      exact hval ▸ hdiv
    have hprod := hmul.mul hcot
    have hfinal := ((hasDerivAt_const z (1 : ℝ)).sub hprod).div_const 2
    have hval : (0 - (Real.pi * 𝒯        (Real.pi * z) +
        Real.pi * z * (-Real.pi / 𝒜        (Real.pi * z) ^ 2))) / 2 =
        Real.pi ^ 2 * z / (2 * 𝒜        (Real.pi * z) ^ 2) -
          Real.pi * 𝒯        (Real.pi * z) / 2 := by
      field_simp [hsin_ne]
      ring
    exact hval ▸ hfinal
  have heq_nhds : (fun y => (1 - Real.pi * y * 𝒯        (Real.pi * y)) / 2) =ᶠ[𝓝 z]
      (fun y => ∑' n : ℕ, gfn n y) := by
    filter_upwards [ht_open.mem_nhds ⟨hz0, hz1⟩] with y hy
    exact (hasSum_zeta_gf hy.1 (by linarith [hy.2])).tsum_eq.symm
  have hd_eq : ∑' n : ℕ, gfn' n z =
      Real.pi ^ 2 * z / (2 * 𝒜        (Real.pi * z) ^ 2) -
        Real.pi * 𝒯        (Real.pi * z) / 2 :=
    (hderiv_tsum.congr_of_eventuallyEq heq_nhds).unique hderiv_lhs
  have hsumm_g' : Summable (fun n : ℕ => gfn' n z) :=
    Summable.of_norm_bounded hu (fun n => hbound n z ⟨hz0, hz1⟩)
  have hmul := (hd_eq ▸ hsumm_g'.hasSum).mul_left (z / 2)
  have hfun : (fun n : ℕ => z / 2 * gfn' n z) =
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * zetaReal (2 * (n + 1)) * z ^ (2 * (n + 1))) := by
    funext n
    dsimp only [gfn']
    have hpow : z * z ^ (2 * n + 1) = z ^ (2 * (n + 1)) := by
      rw [← pow_succ']
      rfl
    push_cast
    linarith [show z / 2 * (2 * ((n : ℝ) + 1) * zetaReal (2 * (n + 1)) * z ^ (2 * n + 1)) =
        ((n : ℝ) + 1) * zetaReal (2 * (n + 1)) * (z * z ^ (2 * n + 1)) by ring,
      congrArg (fun w => ((n : ℝ) + 1) * zetaReal (2 * (n + 1)) * w) hpow]
  have hrhs : z / 2 * (Real.pi ^ 2 * z / (2 * 𝒜        (Real.pi * z) ^ 2) -
      Real.pi * 𝒯        (Real.pi * z) / 2) =
      Real.pi ^ 2 * z ^ 2 / (4 * 𝒜        (Real.pi * z) ^ 2) -
        Real.pi * z * 𝒯        (Real.pi * z) / 4 := by ring
  rw [hfun, hrhs] at hmul
  exact hmul

/-! ### Section 3: Cosine series `∑_{k≥1} c_k(x) (2 sin θ)^{2k} = (1 - cos(2xθ)) / x^2` via ODE -/

lemma hasSum_cos_sin_series {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 6) :
    HasSum (fun k : ℕ => cTerm (k + 1) x * (2 * 𝒜        θ) ^ (2 * (k + 1)))
      ((1 - 𝒢        (2 * x * θ)) / x ^ 2) := by
  let I : Set ℝ := Set.Ioo (-(3 / 5 : ℝ)) (3 / 5)
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_conn : IsPreconnected I := isPreconnected_Ioo
  have hθ_mem : θ ∈ I := by
    refine ⟨by linarith, ?_⟩
    have hpi : Real.pi < 3.15 := 𝔐            
    linarith
  have h0_mem : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hsin_bd : ∀ t ∈ I, |2 * 𝒜        t| ≤ 6 / 5 := by
    intro t ht
    have h1 : |𝒜        t| ≤ |t| := 𝔞                  
    have h2 : |t| ≤ 3 / 5 := by rw [abs_le]; exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hx_abs : |x| ≤ 1 := by rw [abs_of_pos hx0]; linarith
  let f : ℕ → ℝ → ℝ := fun k t => cTerm (k + 1) x * (2 * 𝒜        t) ^ (2 * (k + 1))
  let f' : ℕ → ℝ → ℝ := fun k t =>
    cTerm (k + 1) x * (4 * ((k + 1 : ℕ) : ℝ) * (2 * 𝒜        t) ^ (2 * k + 1) * 𝒢        t)
  let f'' : ℕ → ℝ → ℝ := fun k t =>
    cTerm (k + 1) x *
      (4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (2 * 𝒜        t) ^ (2 * k) -
        4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * 𝒜        t) ^ (2 * (k + 1)))
  have hf_deriv : ∀ k : ℕ, ∀ t ∈ I, HasDerivAt (f k) (f' k t) t := by
    intro k t _
    have hs : HasDerivAt (fun y => 2 * 𝒜        y) (2 * 𝒢        t) t := by
      simpa using (𝓍                   t).const_mul 2
    have hp := (hs.pow (2 * (k + 1))).const_mul (cTerm (k + 1) x)
    have heq : cTerm (k + 1) x *
        (((2 * (k + 1) : ℕ) : ℝ) * (2 * 𝒜        t) ^ (2 * (k + 1) - 1) * (2 * 𝒢        t)) =
        f' k t := by
      dsimp only [f']
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
    exact heq ▸ hp
  have hf'_deriv : ∀ k : ℕ, ∀ t ∈ I, HasDerivAt (f' k) (f'' k t) t := by
    intro k t _
    have hs : HasDerivAt (fun y => 2 * 𝒜        y) (2 * 𝒢        t) t := by
      simpa using (𝓍                   t).const_mul 2
    have hp := (hs.pow (2 * k + 1)).mul (𝕵                   t)
    have hfull := (hp.const_mul (4 * ((k + 1 : ℕ) : ℝ))).const_mul (cTerm (k + 1) x)
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hfull
    have hfun : (fun y => cTerm (k + 1) x *
        (4 * ((k + 1 : ℕ) : ℝ) * ((2 * 𝒜        y) ^ (2 * k + 1) * 𝒢        y))) = f' k := by
      funext y; dsimp only [f']; ring
    rw [hfun] at hfull
    have hval : cTerm (k + 1) x * (4 * ((k + 1 : ℕ) : ℝ) *
        ((((2 * k + 1 : ℕ) : ℝ) * (2 * 𝒜        t) ^ (2 * k + 1 - 1) * (2 * 𝒢        t)) *
            𝒢        t +
          (2 * 𝒜        t) ^ (2 * k + 1) * -𝒜        t)) = f'' k t := by
      dsimp only [f'']
      have hsc : 𝒢        t ^ 2 = 1 - 𝒜        t ^ 2 := 𝕹            t
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      have hpow1 : (2 * 𝒜        t) ^ (2 * k + 1) = (2 * 𝒜        t) ^ (2 * k) * (2 * 𝒜        t) :=
        pow_succ _ _
      have hpow2 : (2 * 𝒜        t) ^ (2 * (k + 1)) =
          (2 * 𝒜        t) ^ (2 * k) * (2 * 𝒜        t) ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      rw [hsub, hpow1, hpow2]
      push_cast
      have hcos2 : 2 * 𝒢        t * 𝒢        t = 2 - (2 * 𝒜        t) ^ 2 / 2 := by
        nlinarith [hsc]
      linear_combination
        cTerm (k + 1) x * (4 * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 1) * (2 * 𝒜        t) ^ (2 * k))) *
          hcos2
    exact hval ▸ hfull
  let q : ℝ := 9 / 25
  have hq_lt : q < 1 := by norm_num [q]
  have hq_nn : 0 ≤ q := by norm_num [q]
  have hpow_bd : ∀ k : ℕ, ∀ t ∈ I,
      |cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)| ≤ q ^ k := by
    intro k t ht
    have hc : |cTerm (k + 1) x| ≤ (1 / 4 : ℝ) ^ k := by
      simpa using abs_cTerm_le (𝒱            k) hx_abs
    have hs : |(2 * 𝒜        t) ^ (2 * k)| ≤ (36 / 25 : ℝ) ^ k := by
      rw [abs_pow, pow_mul]
      have h1 : |2 * 𝒜        t| ^ 2 ≤ (6 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hsin_bd t ht) 2
      have h2 : (6 / 5 : ℝ) ^ 2 = 36 / 25 := by norm_num
      rw [h2] at h1
      exact pow_le_pow_left₀ (sq_nonneg _) h1 k
    calc |cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)|
        ≤ (1 / 4 : ℝ) ^ k * (36 / 25 : ℝ) ^ k :=
          mul_le_mul hc hs (abs_nonneg _) (by positivity)
      _ = ((1 / 4 : ℝ) * (36 / 25 : ℝ)) ^ k := (mul_pow _ _ k).symm
      _ = q ^ k := by norm_num [q]
  let u1 : ℕ → ℝ := fun k => 8 * ((k + 1 : ℕ) : ℝ) * q ^ k
  let u2 : ℕ → ℝ := fun k => 32 * ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k
  have hu1 : Summable u1 := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
      (by rw [𝒩               , abs_of_nonneg hq_nn]; exact hq_lt)
    have h2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * q ^ k) := by
      have hg := summable_geometric_of_lt_one hq_nn hq_lt
      simpa [add_mul, one_mul, pow_one] using h.add hg
    simpa [u1, mul_assoc] using h2.mul_left 8
  have hu2 : Summable u2 := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := q)
      (by rw [𝒩               , abs_of_nonneg hq_nn]; exact hq_lt)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
      (by rw [𝒩               , abs_of_nonneg hq_nn]; exact hq_lt)
    have h0 := summable_geometric_of_lt_one hq_nn hq_lt
    have hsum : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k) := by
      have hcomb := (h2.add (h1.mul_left 2)).add h0
      refine hcomb.congr fun k => ?_
      push_cast; ring
    simpa [u2, mul_assoc] using hsum.mul_left 32
  have hf'_bd : ∀ k : ℕ, ∀ t ∈ I, ‖f' k t‖ ≤ u1 k := by
    intro k t ht
    dsimp only [f', u1]
    rw [𝒩               , abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    have hpow : |(2 * 𝒜        t) ^ (2 * k + 1)| =
        |(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t| := by
      rw [pow_succ, abs_mul]
    rw [hpow]
    have hcos : |𝒢        t| ≤ 1 := 𝓪                   t
    have hsb := hsin_bd t ht
    have hpb := hpow_bd k t ht
    have h1 : |cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t| * |𝒢        t| ≤
        q ^ k * 2 := by
      have ha : |2 * 𝒜        t| * |𝒢        t| ≤ 2 := by
        nlinarith [abs_nonneg (2 * 𝒜        t), abs_nonneg (𝒢        t)]
      calc |cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t| * |𝒢        t|
          = (|cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)|) *
              (|2 * 𝒜        t| * |𝒢        t|) := by ring
        _ ≤ q ^ k * 2 := mul_le_mul hpb ha (by positivity) (by positivity)
    calc |cTerm (k + 1) x| * (4 * ((k + 1 : ℕ) : ℝ) *
            (|(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t|) * |𝒢        t|)
        = 4 * ((k + 1 : ℕ) : ℝ) *
            (|cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t| *
              |𝒢        t|) := by ring
      _ ≤ 4 * ((k + 1 : ℕ) : ℝ) * (q ^ k * 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * ((k + 1 : ℕ) : ℝ) * q ^ k := by ring
  have hf''_bd : ∀ k : ℕ, ∀ t ∈ I, ‖f'' k t‖ ≤ u2 k := by
    intro k t ht
    dsimp only [f'', u2]
    rw [𝒩               , abs_mul]
    have htri : |4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (2 * 𝒜        t) ^ (2 * k) -
        4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * 𝒜        t) ^ (2 * (k + 1))| ≤
        32 * ((k + 1 : ℕ) : ℝ) ^ 2 * |(2 * 𝒜        t) ^ (2 * k)| := by
      have hsub := abs_sub
        (4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (2 * 𝒜        t) ^ (2 * k))
        (4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * 𝒜        t) ^ (2 * (k + 1)))
      have hpow2 : |(2 * 𝒜        t) ^ (2 * (k + 1))| =
          |(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t| ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, abs_mul, abs_pow, abs_pow]
      have hsb2 : |2 * 𝒜        t| ^ 2 ≤ 2 := by
        have := hsin_bd t ht; nlinarith [abs_nonneg (2 * 𝒜        t)]
      have h1 : |4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) *
          (2 * 𝒜        t) ^ (2 * k)| =
          4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) *
            |(2 * 𝒜        t) ^ (2 * k)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      have h2 : |4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * 𝒜        t) ^ (2 * (k + 1))| =
          4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (|(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t| ^ 2) := by
        rw [abs_mul, abs_of_pos (by positivity), hpow2]
      rw [h1, h2] at hsub
      have hcoef : 4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) +
          4 * ((k + 1 : ℕ) : ℝ) ^ 2 * 2 ≤ 32 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hterm2 : 4 * ((k + 1 : ℕ) : ℝ) ^ 2 *
          (|(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t| ^ 2) ≤
          4 * ((k + 1 : ℕ) : ℝ) ^ 2 * 2 * |(2 * 𝒜        t) ^ (2 * k)| := by
        have : |(2 * 𝒜        t) ^ (2 * k)| * |2 * 𝒜        t| ^ 2 ≤
            2 * |(2 * 𝒜        t) ^ (2 * k)| := by
          nlinarith [abs_nonneg ((2 * 𝒜        t) ^ (2 * k))]
        nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]
      calc |4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (2 * 𝒜        t) ^ (2 * k) -
              4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * 𝒜        t) ^ (2 * (k + 1))|
          ≤ 4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * |(2 * 𝒜        t) ^ (2 * k)| +
              4 * ((k + 1 : ℕ) : ℝ) ^ 2 * 2 * |(2 * 𝒜        t) ^ (2 * k)| := by linarith
        _ = (4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) +
              4 * ((k + 1 : ℕ) : ℝ) ^ 2 * 2) * |(2 * 𝒜        t) ^ (2 * k)| := by ring
        _ ≤ 32 * ((k + 1 : ℕ) : ℝ) ^ 2 * |(2 * 𝒜        t) ^ (2 * k)| :=
            mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    calc |cTerm (k + 1) x| *
            |4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * (2 * 𝒜        t) ^ (2 * k) -
              4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * 𝒜        t) ^ (2 * (k + 1))|
        ≤ |cTerm (k + 1) x| * (32 * ((k + 1 : ℕ) : ℝ) ^ 2 * |(2 * 𝒜        t) ^ (2 * k)|) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = 32 * ((k + 1 : ℕ) : ℝ) ^ 2 * (|cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)|) := by
          ring
      _ ≤ 32 * ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k :=
          mul_le_mul_of_nonneg_left (hpow_bd k t ht) (by positivity)
  have hf_summ : ∀ t ∈ I, Summable (fun k => f k t) := by
    intro t ht
    have hgeom := summable_geometric_of_lt_one hq_nn hq_lt
    apply Summable.of_norm_bounded (hgeom.mul_left 2)
    intro k
    dsimp only [f]
    rw [𝒩               , abs_mul, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, abs_mul]
    have hsb2 : |(2 * 𝒜        t) ^ 2| ≤ 2 := by
      rw [abs_pow]; have := hsin_bd t ht; nlinarith [abs_nonneg (2 * 𝒜        t)]
    calc |cTerm (k + 1) x| * (|(2 * 𝒜        t) ^ (2 * k)| * |(2 * 𝒜        t) ^ 2|)
        = (|cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)|) * |(2 * 𝒜        t) ^ 2| := by ring
      _ ≤ q ^ k * 2 := mul_le_mul (hpow_bd k t ht) hsb2 (abs_nonneg _) (by positivity)
      _ = 2 * q ^ k := by ring
  let Y : ℝ → ℝ := fun t => 1 - x ^ 2 * ∑' k : ℕ, f k t
  let Y' : ℝ → ℝ := fun t => -x ^ 2 * ∑' k : ℕ, f' k t
  let Y'' : ℝ → ℝ := fun t => -x ^ 2 * ∑' k : ℕ, f'' k t
  have hY_deriv : ∀ t ∈ I, HasDerivAt Y (Y' t) t := by
    intro t ht
    have hd := hasDerivAt_tsum_of_isPreconnected hu1 hI_open hI_conn hf_deriv hf'_bd
      (y₀ := 0) h0_mem (hf_summ 0 h0_mem) ht
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub (hd.const_mul (x ^ 2))
    have hval : 0 - x ^ 2 * ∑' k : ℕ, f' k t = Y' t := by dsimp [Y']; ring
    exact hval ▸ h1
  have hY'_deriv : ∀ t ∈ I, HasDerivAt Y' (Y'' t) t := by
    intro t ht
    have hf'0 : Summable (fun k => f' k 0) :=
      Summable.of_norm_bounded hu1 (fun k => hf'_bd k 0 h0_mem)
    have hd := hasDerivAt_tsum_of_isPreconnected hu2 hI_open hI_conn hf'_deriv hf''_bd
      (y₀ := 0) h0_mem hf'0 ht
    exact hd.const_mul (-x ^ 2)
  have hODE : ∀ t ∈ I, Y'' t + 4 * x ^ 2 * Y t = 0 := by
    intro t ht
    dsimp only [Y'', Y]
    -- Split `f'' k t = A k - B k`
    let A : ℕ → ℝ := fun k =>
      cTerm (k + 1) x * (4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) *
        (2 * 𝒜        t) ^ (2 * k))
    let B : ℕ → ℝ := fun k =>
      cTerm (k + 1) x * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 * 𝒜        t) ^ (2 * (k + 1)))
    have hA_summ : Summable A := by
      apply Summable.of_norm_bounded hu2
      intro k
      dsimp only [A, u2]
      rw [𝒩               , abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))]
      have hcoef : 4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ≤
          32 * ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      calc |cTerm (k + 1) x| *
              (4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) *
                |(2 * 𝒜        t) ^ (2 * k)|)
          = (4 * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) *
              (|cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)|) := by ring
        _ ≤ 32 * ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k :=
            mul_le_mul hcoef (hpow_bd k t ht) (by positivity) (by positivity)
    have hB_summ : Summable B := by
      apply Summable.of_norm_bounded hu2
      intro k
      dsimp only [B, u2]
      rw [𝒩               , abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * ((k + 1 : ℕ) : ℝ) ^ 2),
        show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, abs_mul, abs_pow, abs_pow]
      have hsb2 : |2 * 𝒜        t| ^ 2 ≤ 2 := by
        have := hsin_bd t ht; nlinarith [abs_nonneg (2 * 𝒜        t)]
      calc |cTerm (k + 1) x| *
              (4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (|2 * 𝒜        t| ^ (2 * k) * |2 * 𝒜        t| ^ 2))
          = (4 * ((k + 1 : ℕ) : ℝ) ^ 2 * |2 * 𝒜        t| ^ 2) *
              (|cTerm (k + 1) x| * |(2 * 𝒜        t) ^ (2 * k)|) := by rw [abs_pow]; ring
        _ ≤ (32 * ((k + 1 : ℕ) : ℝ) ^ 2) * q ^ k :=
            mul_le_mul (by nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)])
              (hpow_bd k t ht) (by positivity) (by positivity)
    have hf''_eq : (fun k => f'' k t) = fun k => A k - B k := by
      funext k; dsimp only [f'', A, B]; ring
    rw [hf''_eq, hA_summ.tsum_sub hB_summ, hA_summ.tsum_eq_zero_add]
    have hA0 : A 0 = 4 := by
      dsimp only [A, cTerm, prodTerm]
      norm_num
    have hshift : ∀ k : ℕ, A (k + 1) - B k = -4 * x ^ 2 * f k t := by
      intro k
      dsimp only [A, B, f, cTerm]
      have hprod : prodTerm (k + 2) x = prodTerm (k + 1) x * (((k + 1 : ℕ) : ℝ) ^ 2 - x ^ 2) := by
        unfold prodTerm
        exact 𝓉                        (𝒱            k) _
      have hfac : ((2 * (k + 2)).factorial : ℝ) =
          ((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
            ((2 * (k + 1)).factorial : ℝ) := by
        have h1 : 2 * (k + 2) = (2 * (k + 1) + 1) + 1 := by omega
        rw [h1, 𝒾                 , 𝒾                 ]
        push_cast; ring
      have hne1 : ((2 * (k + 2) : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      rw [hprod, hfac]
      field_simp [hne1, hne2, hne3]
      push_cast
      ring
    have hA_shift_summ : Summable (fun k => A (k + 1)) := (summable_nat_add_iff 1).mpr hA_summ
    rw [hA0, add_sub_assoc, ← hA_shift_summ.tsum_sub hB_summ]
    simp_rw [hshift]
    rw [tsum_mul_left]
    ring
  -- Energy uniqueness on `I`
  let D : ℝ → ℝ := fun t => Y t - 𝒢        (2 * x * t)
  let D' : ℝ → ℝ := fun t => Y' t + 2 * x * 𝒜        (2 * x * t)
  let E : ℝ → ℝ := fun t => 4 * x ^ 2 * D t ^ 2 + D' t ^ 2
  have hE_deriv : ∀ t ∈ I, HasDerivAt E 0 t := by
    intro t ht
    have hlin : HasDerivAt (fun y => 2 * x * y) (2 * x) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * x)
    have hD : HasDerivAt D (D' t) t := by
      have h1 := (hY_deriv t ht).sub hlin.cos
      have hval : Y' t - -𝒜        (2 * x * t) * (2 * x) = D' t := by dsimp [D']; ring
      exact hval ▸ h1
    have hD' : HasDerivAt D' (-4 * x ^ 2 * D t) t := by
      have h1 := (hY'_deriv t ht).add (hlin.sin.const_mul (2 * x))
      have hval : Y'' t + 2 * x * (𝒢        (2 * x * t) * (2 * x)) = -4 * x ^ 2 * D t := by
        dsimp [D]
        linarith [hODE t ht]
      exact hval ▸ h1
    have hE1 := ((hD.pow 2).const_mul (4 * x ^ 2)).add (hD'.pow 2)
    have hval : 4 * x ^ 2 * (2 * D t ^ (2 - 1) * D' t) +
        2 * D' t ^ (2 - 1) * (-4 * x ^ 2 * D t) = 0 := by ring
    exact hval ▸ hE1
  have hE_const : E θ = E 0 := by
    by_cases hθz : θ = 0
    · rw [hθz]
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
      have hcont : ContinuousOn E (Set.Icc 0 θ) := by
        intro t ht
        have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2, hθ_mem.2]⟩
        exact (hE_deriv t htI).continuousAt.continuousWithinAt
      have hd : ∀ t ∈ Set.Ioo 0 θ, HasDerivAt E 0 t := by
        intro t ht
        exact hE_deriv t ⟨by linarith [ht.1], by linarith [ht.2, hθ_mem.2]⟩
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hθpos hcont hd
      have hdiv : (E θ - E 0) / (θ - 0) = 0 := hslope.symm
      rw [sub_zero, div_eq_zero_iff] at hdiv
      have hsub : E θ - E 0 = 0 := hdiv.resolve_right (ne_of_gt hθpos)
      linarith
  have hE0 : E 0 = 0 := by
    have hf0 : ∀ k : ℕ, f k 0 = 0 := by
      intro k; dsimp only [f]; simp [zero_pow (by omega : 2 * (k + 1) ≠ 0)]
    have hf'0 : ∀ k : ℕ, f' k 0 = 0 := by
      intro k; dsimp only [f']; simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
    dsimp only [E, D, D', Y, Y']
    simp [hf0, hf'0]
  have hDθ : D θ = 0 := by
    have h0 : 4 * x ^ 2 * D θ ^ 2 + D' θ ^ 2 = 0 := hE_const.trans hE0
    have hsq : 4 * x ^ 2 * D θ ^ 2 = 0 := by nlinarith [sq_nonneg (D' θ), sq_nonneg (D θ)]
    have h4x : 4 * x ^ 2 ≠ 0 := by positivity
    have hDsq : D θ ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left h4x
    exact sq_eq_zero_iff.mp hDsq
  have htsum : ∑' k : ℕ, f k θ = (1 - 𝒢        (2 * x * θ)) / x ^ 2 := by
    dsimp only [D, Y] at hDθ
    have hx2 : x ^ 2 ≠ 0 := by positivity
    field_simp [hx2]
    linarith
  exact htsum ▸ (hf_summ θ hθ_mem).hasSum

/-! ### Section 4: Integral representation, IBP, telescoping `J(x)`, and 6-term trig collapse -/

lemma two_sin_ge_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 6) : t ≤ 2 * 𝒜        t := by
  by_cases h0 : t = 0
  · subst h0; simp
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  let h : ℝ → ℝ := fun u => 2 * 𝒜        u - u
  have hderiv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt h (2 * 𝒢        u - 1) u := by
    intro u _
    have hs : HasDerivAt (fun y => 2 * 𝒜        y) (2 * 𝒢        u) u := by
      simpa using (𝓍                   u).const_mul 2
    exact hs.sub (hasDerivAt_id u)
  have hcont : ContinuousOn h (Set.Icc 0 t) := (by fun_prop : Continuous h).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun u => 2 * 𝒢        u - 1) htpos hcont
    hderiv
  have hcos : 𝒢        (Real.pi / 6) ≤ 𝒢        c := by
    apply 𝕼                                  (le_of_lt hc.1) (by linarith [𝒬          ])
    linarith [hc.2]
  have hsqrt : (1 : ℝ) / 2 ≤ 𝒢        (Real.pi / 6) := by
    rw [𝕻                  ]
    have : (1 : ℝ) ≤ 𝔱         3 := by
      rw [← 𝕪            ]; exact 𝕫                 (by norm_num)
    linarith
  have hd_nonneg : 0 ≤ 2 * 𝒢        c - 1 := by linarith
  have hht : 0 ≤ (h t - h 0) / (t - 0) := hslope ▸ hd_nonneg
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero, div_nonneg_iff] at hht
  rcases hht with ⟨h1, _⟩ | ⟨_, h2⟩
  · dsimp [h] at h1; linarith
  · linarith

lemma intervalIntegrable_two_sin_rpow {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => (2 * 𝒜        t) ^ p) volume 0 (Real.pi / 6) := by
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  by_cases hp0 : 0 ≤ p
  · have hcont : ContinuousOn (fun t : ℝ => (2 * 𝒜        t) ^ p) (Set.Icc 0 (Real.pi / 6)) := by
      intro t ht
      refine (ContinuousWithinAt.rpow_const ?_ (Or.inr hp0))
      exact (by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hpi6
  · push Not at hp0
    have hdom : IntervalIntegrable (fun t : ℝ => t ^ p) volume 0 (Real.pi / 6) :=
      intervalIntegral.intervalIntegrable_rpow' hp
    refine hdom.mono_fun' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => (2 * 𝒜        t) ^ p) (Set.Ioo 0 (Real.pi / 6)) := by
        intro t ht
        have hpos : 0 < 2 * 𝒜        t := by
          have := two_sin_ge_self (le_of_lt ht.1) (le_of_lt ht.2); linarith [ht.1]
        exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
          (Or.inl (ne_of_gt hpos))
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (2 * 𝒜        t) ^ p)
          (volume.restrict (Set.Ioo 0 (Real.pi / 6))) :=
        hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
      have hae : (volume.restrict (𝔎        0 (Real.pi / 6))) =
          (volume.restrict (Set.Ioo 0 (Real.pi / 6))) := by
        rw [𝒸              hpi6, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hae ▸ hmeas
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [𝒸              hpi6] at ht
      have hts : t ≤ 2 * 𝒜        t := two_sin_ge_self (le_of_lt ht.1) ht.2
      have hpos : 0 < 2 * 𝒜        t := by linarith [ht.1]
      rw [𝒩               , abs_of_pos (𝒿                    hpos p)]
      exact 𝓑                           ht.1 hts (le_of_lt hp0)

lemma tendsto_integral_left_nhdsGT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {b : ℝ} (hb : 0 < b) (hf : IntervalIntegrable f volume 0 b) :
    Tendsto (fun δ : ℝ => ∫ t in δ..b, f t) (𝓝[>] 0) (𝓝 (∫ t in 0..b, f t)) := by
  have hb0 : 0 ≤ b := le_of_lt hb
  have hcont : ContinuousOn (fun δ : ℝ => ∫ t in (0 : ℝ)..δ, f t) (Set.Icc 0 b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hf (𝔥                )
    simpa [𝓛              hb0] using h
  have h0 : Tendsto (fun δ : ℝ => ∫ t in (0 : ℝ)..δ, f t) (𝓝[>] 0) (𝓝 0) := by
    have hwithin : Tendsto (fun δ : ℝ => ∫ t in (0 : ℝ)..δ, f t) (𝓝[Set.Icc 0 b] 0)
        (𝓝 (∫ t in (0 : ℝ)..0, f t)) := hcont 0 ⟨le_refl 0, hb0⟩
    rw [intervalIntegral.integral_same] at hwithin
    refine hwithin.mono_left ?_
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
    exact ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩
  have hsub := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..b, f t)).sub h0
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
  have h1 : IntervalIntegrable f volume 0 δ :=
    hf.mono_set (𝓾                    (𝔥                )
      (by rw [𝓛              hb0]; exact ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩))
  have h2 : IntervalIntegrable f volume δ b :=
    hf.mono_set (𝓾                   
      (by rw [𝓛              hb0]; exact ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩)
      (𝔢                 ))
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [← hadd]
  abel

lemma integral_two_sin_pow_diff {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 4) :
    ∫ θ in (0 : ℝ)..Real.pi / 6,
        ((2 * 𝒜        θ) ^ (2 * (k : ℝ) - 2 * x - 1) -
          (2 * 𝒜        θ) ^ (2 * (k : ℝ) + 2 * x - 1)) * (2 * 𝒢        θ) =
      x / ((k : ℝ) ^ 2 - x ^ 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp1 : 1 ≤ 2 * (k : ℝ) - 2 * x := by linarith
  have hp2 : 1 ≤ 2 * (k : ℝ) + 2 * x := by linarith
  have hne1 : 2 * (k : ℝ) - 2 * x ≠ 0 := by linarith
  have hne2 : 2 * (k : ℝ) + 2 * x ≠ 0 := by linarith
  have hk_sub : (k : ℝ) - x ≠ 0 := by linarith
  have hk_add : (k : ℝ) + x ≠ 0 := by linarith
  let F : ℝ → ℝ := fun θ =>
    (2 * 𝒜        θ) ^ (2 * (k : ℝ) - 2 * x) / (2 * (k : ℝ) - 2 * x) -
      (2 * 𝒜        θ) ^ (2 * (k : ℝ) + 2 * x) / (2 * (k : ℝ) + 2 * x)
  have hderiv : ∀ θ ∈ 𝔏        (0 : ℝ) (Real.pi / 6),
      HasDerivAt F
        (((2 * 𝒜        θ) ^ (2 * (k : ℝ) - 2 * x - 1) -
            (2 * 𝒜        θ) ^ (2 * (k : ℝ) + 2 * x - 1)) * (2 * 𝒢        θ)) θ := by
    intro θ _
    have hs : HasDerivAt (fun y => 2 * 𝒜        y) (2 * 𝒢        θ) θ := by
      simpa using (𝓍                   θ).const_mul 2
    have hA := (hs.rpow_const (Or.inr hp1)).div_const (2 * (k : ℝ) - 2 * x)
    have hB := (hs.rpow_const (Or.inr hp2)).div_const (2 * (k : ℝ) + 2 * x)
    have hval : 2 * 𝒢        θ * (2 * (k : ℝ) - 2 * x) *
          (2 * 𝒜        θ) ^ (2 * (k : ℝ) - 2 * x - 1) / (2 * (k : ℝ) - 2 * x) -
        2 * 𝒢        θ * (2 * (k : ℝ) + 2 * x) *
          (2 * 𝒜        θ) ^ (2 * (k : ℝ) + 2 * x - 1) / (2 * (k : ℝ) + 2 * x) =
        ((2 * 𝒜        θ) ^ (2 * (k : ℝ) - 2 * x - 1) -
          (2 * 𝒜        θ) ^ (2 * (k : ℝ) + 2 * x - 1)) * (2 * 𝒢        θ) := by
      field_simp [hne1, hne2, hk_sub, hk_add]
    exact hval ▸ hA.sub hB
  have hint : IntervalIntegrable (fun θ =>
      ((2 * 𝒜        θ) ^ (2 * (k : ℝ) - 2 * x - 1) -
        (2 * 𝒜        θ) ^ (2 * (k : ℝ) + 2 * x - 1)) * (2 * 𝒢        θ))
      volume 0 (Real.pi / 6) := by
    have hcont : ContinuousOn (fun θ =>
        ((2 * 𝒜        θ) ^ (2 * (k : ℝ) - 2 * x - 1) -
          (2 * 𝒜        θ) ^ (2 * (k : ℝ) + 2 * x - 1)) * (2 * 𝒢        θ))
        (Set.Icc 0 (Real.pi / 6)) := by
      intro θ _
      refine (ContinuousWithinAt.sub ?_ ?_).mul
        ((by fun_prop : Continuous (fun y => 2 * 𝒢        y)).continuousWithinAt)
      · exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
          (Or.inr (by linarith))
      · exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
          (Or.inr (by linarith))
    exact hcont.intervalIntegrable_of_Icc (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [𝓃                  , 𝔩            ]
  norm_num
  rw [𝓼              hne1, 𝓼              hne2]
  have hsq : (k : ℝ) ^ 2 - x ^ 2 ≠ 0 := by nlinarith
  field_simp [hne1, hne2, hk_sub, hk_add, hsq]
  ring

lemma x_cubed_mul_S_eq_ibp {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 4) :
    x ^ 3 * (∑' k : ℕ, rTerm (k + 1) x) =
      -(1 - 𝒢        (Real.pi * x / 3)) / x +
        ∫ θ in (0 : ℝ)..Real.pi / 6,
          ((2 * 𝒜        θ) ^ (-2 * x) + (2 * 𝒜        θ) ^ (2 * x)) * 𝒜        (2 * x * θ) := by
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have hx_abs : |x| ≤ 1 := by rw [abs_of_pos hx0]; linarith
  -- Step A: Fubini sum of `k`-th integrals
  let Fk : ℕ → ℝ → ℝ := fun k θ =>
    cTerm (k + 1) x * (((2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) - 2 * x - 1) -
      (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) + 2 * x - 1)) * (2 * 𝒢        θ))
  let Fsum : ℝ → ℝ := fun θ =>
    ((2 * 𝒜        θ) ^ (-2 * x - 1) - (2 * 𝒜        θ) ^ (2 * x - 1)) *
      (2 * 𝒢        θ) * ((1 - 𝒢        (2 * x * θ)) / x ^ 2)
  have hFubini : HasSum (fun k : ℕ => ∫ θ in (0 : ℝ)..Real.pi / 6, Fk k θ)
      (∫ θ in (0 : ℝ)..Real.pi / 6, Fsum θ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun k _ => 4 * (1 / 4 : ℝ) ^ k)
    · intro k
      have hcont : ContinuousOn (Fk k) (Set.Icc 0 (Real.pi / 6)) := by
        intro θ _
        dsimp only [Fk]
        refine continuousWithinAt_const.mul ((ContinuousWithinAt.sub ?_ ?_).mul
          ((by fun_prop : Continuous (fun y => 2 * 𝒢        y)).continuousWithinAt))
        · exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
            (Or.inr (by have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            k
                        linarith))
        · exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
            (Or.inr (by have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            k
                        linarith))
      have hsub_ioc : 𝔎        0 (Real.pi / 6) ⊆ Set.Icc 0 (Real.pi / 6) := by
        rw [𝒸              hpi6]; exact 𝔔                      
      exact (hcont.mono hsub_ioc).aestronglyMeasurable measurableSet_uIoc
    · intro k
      filter_upwards with θ hθ
      rw [𝒸              hpi6] at hθ
      dsimp only [Fk]
      have h0s : 0 ≤ 2 * 𝒜        θ := by
        have := two_sin_ge_self (le_of_lt hθ.1) hθ.2; linarith [hθ.1]
      have hs1 : 2 * 𝒜        θ ≤ 1 := by
        have hsin : 𝒜        θ ≤ 𝒜        (Real.pi / 6) :=
          𝓓                                      (by linarith [𝒬          , hθ.1])
            (by linarith [𝒬          ]) hθ.2
        rw [𝓃                  ] at hsin
        linarith
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            k
      have hp1 : 0 ≤ (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) - 2 * x - 1) ∧
          (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) - 2 * x - 1) ≤ 1 :=
        ⟨𝓰                h0s _, 𝓢                h0s hs1 (by linarith)⟩
      have hp2 : 0 ≤ (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) + 2 * x - 1) ∧
          (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) + 2 * x - 1) ≤ 1 :=
        ⟨𝓰                h0s _, 𝓢                h0s hs1 (by linarith)⟩
      rw [𝒩               , abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdiff : |(2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) - 2 * x - 1) -
          (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) + 2 * x - 1)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      have hcos : |𝒢        θ| ≤ 1 := 𝓪                   θ
      have hc : |cTerm (k + 1) x| ≤ (1 / 4 : ℝ) ^ k := by
        simpa using abs_cTerm_le (𝒱            k) hx_abs
      have hprod : |(2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) - 2 * x - 1) -
          (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) + 2 * x - 1)| * (2 * |𝒢        θ|) ≤ 4 := by
        nlinarith [abs_nonneg (𝒢        θ)]
      calc |cTerm (k + 1) x| *
              (|(2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) - 2 * x - 1) -
                (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) + 2 * x - 1)| * (2 * |𝒢        θ|))
          ≤ (1 / 4 : ℝ) ^ k * 4 := mul_le_mul hc hprod (by positivity) (by positivity)
        _ = 4 * (1 / 4 : ℝ) ^ k := by ring
    · filter_upwards with _ _
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
    · exact intervalIntegrable_const
    · filter_upwards with θ hθ
      rw [𝒸              hpi6] at hθ
      have hpos : 0 < 2 * 𝒜        θ := by
        have := two_sin_ge_self (le_of_lt hθ.1) hθ.2; linarith [hθ.1]
      have hcos_sum := (hasSum_cos_sin_series hx0 (by linarith) (le_of_lt hθ.1) hθ.2).mul_left
        (((2 * 𝒜        θ) ^ (-2 * x - 1) - (2 * 𝒜        θ) ^ (2 * x - 1)) * (2 * 𝒢        θ))
      refine hcos_sum.congr_fun fun k => ?_
      dsimp only [Fk]
      have hr1 : (2 * 𝒜        θ) ^ (-2 * x - 1) * (2 * 𝒜        θ) ^ (2 * (k + 1)) =
          (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) - 2 * x - 1) := by
        rw [← 𝓚                 (2 * 𝒜        θ) (2 * (k + 1)), ← 𝓣             hpos]
        congr 1; push_cast; ring
      have hr2 : (2 * 𝒜        θ) ^ (2 * x - 1) * (2 * 𝒜        θ) ^ (2 * (k + 1)) =
          (2 * 𝒜        θ) ^ (2 * ((k + 1 : ℕ) : ℝ) + 2 * x - 1) := by
        rw [← 𝓚                 (2 * 𝒜        θ) (2 * (k + 1)), ← 𝓣             hpos]
        congr 1; push_cast; ring
      rw [← hr1, ← hr2]
      ring
  have hFk_eval : ∀ k : ℕ, ∫ θ in (0 : ℝ)..Real.pi / 6, Fk k θ = x * rTerm (k + 1) x := by
    intro k
    dsimp only [Fk, rTerm, cTerm]
    rw [intervalIntegral.integral_const_mul, integral_two_sin_pow_diff (𝒱            k) hx0 hx1]
    have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hsq : (((k + 1 : ℕ) : ℝ) ^ 2 - x ^ 2) ≠ 0 := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            k
      nlinarith
    rw [Nat.succ_eq_add_one]
    field_simp [hfac, hsq]
  simp_rw [hFk_eval] at hFubini
  have hS_int : x ^ 3 * (∑' k : ℕ, rTerm (k + 1) x) =
      ∫ θ in (0 : ℝ)..Real.pi / 6,
        ((2 * 𝒜        θ) ^ (-2 * x - 1) - (2 * 𝒜        θ) ^ (2 * x - 1)) *
          (2 * 𝒢        θ) * (1 - 𝒢        (2 * x * θ)) := by
    have h1 : x * (∑' k : ℕ, rTerm (k + 1) x) = ∫ θ in (0 : ℝ)..Real.pi / 6, Fsum θ := by
      rw [← tsum_mul_left, hFubini.tsum_eq]
    have h2 : x ^ 2 * (∫ θ in (0 : ℝ)..Real.pi / 6, Fsum θ) =
        ∫ θ in (0 : ℝ)..Real.pi / 6,
          ((2 * 𝒜        θ) ^ (-2 * x - 1) - (2 * 𝒜        θ) ^ (2 * x - 1)) *
            (2 * 𝒢        θ) * (1 - 𝒢        (2 * x * θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only [Fsum]
      have hx2 : x ^ 2 ≠ 0 := by positivity
      field_simp [hx2]
    calc x ^ 3 * (∑' k : ℕ, rTerm (k + 1) x)
        = x ^ 2 * (x * (∑' k : ℕ, rTerm (k + 1) x)) := by ring
      _ = x ^ 2 * (∫ θ in (0 : ℝ)..Real.pi / 6, Fsum θ) := by rw [h1]
      _ = _ := h2
  rw [hS_int]
  -- Step B: Integration by parts on `[δ, π/6]` and limit `δ → 0⁺`
  let L : ℝ → ℝ := fun θ =>
    ((2 * 𝒜        θ) ^ (-2 * x - 1) - (2 * 𝒜        θ) ^ (2 * x - 1)) *
      (2 * 𝒢        θ) * (1 - 𝒢        (2 * x * θ))
  let R : ℝ → ℝ := fun θ =>
    ((2 * 𝒜        θ) ^ (-2 * x) + (2 * 𝒜        θ) ^ (2 * x)) * 𝒜        (2 * x * θ)
  have h1subcos : ∀ θ : ℝ, 0 ≤ 1 - 𝒢        (2 * x * θ) ∧
      1 - 𝒢        (2 * x * θ) ≤ 2 * x ^ 2 * θ ^ 2 := by
    intro θ
    have hhalf : 1 - 𝒢        (2 * x * θ) = 2 * 𝒜        (x * θ) ^ 2 := by
      have := 𝔦                (x * θ)
      have hsc := 𝓏                      (x * θ)
      rw [show 2 * x * θ = 2 * (x * θ) by ring, this]
      nlinarith
    rw [hhalf]
    refine ⟨by positivity, ?_⟩
    have hs : |𝒜        (x * θ)| ≤ |x * θ| := 𝔞                  
    have hsq : 𝒜        (x * θ) ^ 2 ≤ (x * θ) ^ 2 := by
      nlinarith [sq_abs (𝒜        (x * θ)), sq_abs (x * θ), abs_nonneg (𝒜        (x * θ)),
        abs_nonneg (x * θ)]
    nlinarith
  have hL_int : IntervalIntegrable L volume 0 (Real.pi / 6) := by
    refine (intervalIntegrable_const (c := (8 : ℝ))).mono_fun' ?_ ?_
    · have hcont : ContinuousOn L (Set.Ioo 0 (Real.pi / 6)) := by
        intro θ hθ
        have hpos : 0 < 2 * 𝒜        θ := by
          have := two_sin_ge_self (le_of_lt hθ.1) (le_of_lt hθ.2); linarith [hθ.1]
        dsimp only [L]
        refine ((ContinuousWithinAt.sub ?_ ?_).mul
          ((by fun_prop : Continuous (fun y => 2 * 𝒢        y)).continuousWithinAt)).mul
          ((by fun_prop : Continuous (fun y => 1 - 𝒢        (2 * x * y))).continuousWithinAt)
        · exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
            (Or.inl (ne_of_gt hpos))
        · exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
            (Or.inl (ne_of_gt hpos))
      have hae : (volume.restrict (𝔎        0 (Real.pi / 6))) =
          (volume.restrict (Set.Ioo 0 (Real.pi / 6))) := by
        rw [𝒸              hpi6, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hae ▸ hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      rw [𝒸              hpi6] at hθ
      have hts : θ ≤ 2 * 𝒜        θ := two_sin_ge_self (le_of_lt hθ.1) hθ.2
      have hpos : 0 < 2 * 𝒜        θ := by linarith [hθ.1]
      have hθ1 : θ ≤ 1 := by linarith [𝔐            , hθ.2]
      have hpow1 : (2 * 𝒜        θ) ^ (-2 * x - 1) ≤ θ ^ (-2 * x - 1) :=
        𝓑                           hθ.1 hts (by linarith)
      have hpow2 : (2 * 𝒜        θ) ^ (2 * x - 1) ≤ θ ^ (2 * x - 1) :=
        𝓑                           hθ.1 hts (by linarith)
      have hpow3 : θ ^ (2 * x - 1) ≤ θ ^ (-2 * x - 1) :=
        𝕲                                hθ.1 hθ1 (by linarith)
      have hdiff : |(2 * 𝒜        θ) ^ (-2 * x - 1) - (2 * 𝒜        θ) ^ (2 * x - 1)| ≤
          2 * θ ^ (-2 * x - 1) := by
        have hp1 := 𝒿                    hpos (-2 * x - 1)
        have hp2 := 𝒿                    hpos (2 * x - 1)
        rw [abs_le]; constructor <;> linarith
      have hsc := h1subcos θ
      have hcomb : θ ^ (-2 * x - 1) * θ ^ 2 ≤ 1 := by
        rw [← 𝓚                 θ 2, ← 𝓣             hθ.1]
        exact 𝓢                (le_of_lt hθ.1) hθ1 (by push_cast; linarith)
      dsimp only [L]
      rw [𝒩               , abs_mul, abs_mul, abs_of_nonneg hsc.1, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcos : |𝒢        θ| ≤ 1 := 𝓪                   θ
      have h2x2 : 2 * x ^ 2 ≤ 1 := by nlinarith
      have hθp_nn : 0 ≤ θ ^ (-2 * x - 1) := 𝓰                (le_of_lt hθ.1) _
      calc |(2 * 𝒜        θ) ^ (-2 * x - 1) - (2 * 𝒜        θ) ^ (2 * x - 1)| *
              (2 * |𝒢        θ|) * (1 - 𝒢        (2 * x * θ))
          ≤ (2 * θ ^ (-2 * x - 1)) * 2 * (2 * x ^ 2 * θ ^ 2) := by
            apply mul_le_mul
            · apply mul_le_mul hdiff (by linarith) (by positivity) (by linarith)
            · exact hsc.2
            · exact hsc.1
            · linarith
        _ = 4 * (2 * x ^ 2) * (θ ^ (-2 * x - 1) * θ ^ 2) := by ring
        _ ≤ 4 * 1 * 1 := by nlinarith [𝒿                    hθ.1 (-2 * x - 1)]
        _ ≤ 8 := by norm_num
  have hR_int : IntervalIntegrable R volume 0 (Real.pi / 6) := by
    have h1 := intervalIntegrable_two_sin_rpow (p := -2 * x) (by linarith)
    have h2 := intervalIntegrable_two_sin_rpow (p := 2 * x) (by linarith)
    have hsum := h1.add h2
    exact hsum.mul_continuousOn
      ((by fun_prop : Continuous (fun y => 𝒜        (2 * x * y))).continuousOn)
  have hibp_delta : ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 6),
      ∫ θ in δ..Real.pi / 6, L θ =
        -(1 - 𝒢        (Real.pi * x / 3)) / x +
          (1 - 𝒢        (2 * x * δ)) *
            ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x)) / (2 * x) +
          ∫ θ in δ..Real.pi / 6, R θ := by
    intro δ hδ
    let u : ℝ → ℝ := fun θ => 1 - 𝒢        (2 * x * θ)
    let u' : ℝ → ℝ := fun θ => 2 * x * 𝒜        (2 * x * θ)
    let v : ℝ → ℝ := fun θ => (2 * 𝒜        θ) ^ (-2 * x) + (2 * 𝒜        θ) ^ (2 * x)
    let v' : ℝ → ℝ := fun θ =>
      -2 * x * (((2 * 𝒜        θ) ^ (-2 * x - 1) - (2 * 𝒜        θ) ^ (2 * x - 1)) *
        (2 * 𝒢        θ))
    have hu_d : ∀ θ ∈ 𝔏        δ (Real.pi / 6), HasDerivAt u (u' θ) θ := by
      intro θ _
      have hlin : HasDerivAt (fun y => 2 * x * y) (2 * x) θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 * x)
      have h := (hasDerivAt_const θ (1 : ℝ)).sub hlin.cos
      have hval : 0 - -𝒜        (2 * x * θ) * (2 * x) = u' θ := by dsimp [u']; ring
      exact hval ▸ h
    have hv_d : ∀ θ ∈ 𝔏        δ (Real.pi / 6), HasDerivAt v (v' θ) θ := by
      intro θ hθ
      rw [𝓛              (le_of_lt hδ.2)] at hθ
      have hpos : 0 < 2 * 𝒜        θ := by
        have := two_sin_ge_self (by linarith [hδ.1, hθ.1]) hθ.2; linarith [hδ.1, hθ.1]
      have hs : HasDerivAt (fun y => 2 * 𝒜        y) (2 * 𝒢        θ) θ := by
        simpa using (𝓍                   θ).const_mul 2
      have hA := hs.rpow_const (Or.inl (ne_of_gt hpos)) (p := -2 * x)
      have hB := hs.rpow_const (Or.inl (ne_of_gt hpos)) (p := 2 * x)
      have hval : 2 * 𝒢        θ * (-2 * x) * (2 * 𝒜        θ) ^ (-2 * x - 1) +
          2 * 𝒢        θ * (2 * x) * (2 * 𝒜        θ) ^ (2 * x - 1) = v' θ := by
        dsimp [v']; ring
      exact hval ▸ hA.add hB
    have hu'_int : IntervalIntegrable u' volume δ (Real.pi / 6) :=
      (by fun_prop : Continuous u').intervalIntegrable _ _
    have hv'_int : IntervalIntegrable v' volume δ (Real.pi / 6) := by
      have hcont : ContinuousOn v' (Set.Icc δ (Real.pi / 6)) := by
        intro θ hθ
        have hpos : 0 < 2 * 𝒜        θ := by
          have := two_sin_ge_self (by linarith [hδ.1, hθ.1]) hθ.2; linarith [hδ.1, hθ.1]
        dsimp only [v']
        refine continuousWithinAt_const.mul ((ContinuousWithinAt.sub ?_ ?_).mul
          ((by fun_prop : Continuous (fun y => 2 * 𝒢        y)).continuousWithinAt))
        · exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
            (Or.inl (ne_of_gt hpos))
        · exact ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
            (Or.inl (ne_of_gt hpos))
      exact hcont.intervalIntegrable_of_Icc (le_of_lt hδ.2)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hu'_int hv'_int
    have hLHS : ∫ θ in δ..Real.pi / 6, u θ * v' θ = -2 * x * ∫ θ in δ..Real.pi / 6, L θ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro θ _; dsimp only [u, v', L]; ring
    have hRHS : ∫ θ in δ..Real.pi / 6, u' θ * v θ = 2 * x * ∫ θ in δ..Real.pi / 6, R θ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro θ _; dsimp only [u', v, R]; ring
    rw [hLHS, hRHS] at hibp
    have hvp : v (Real.pi / 6) = 2 := by
      dsimp only [v]; rw [𝓃                  ]; norm_num
    have hup : u (Real.pi / 6) = 1 - 𝒢        (Real.pi * x / 3) := by
      dsimp only [u]; congr 2; ring
    rw [hvp, hup] at hibp
    have hxne : x ≠ 0 := ne_of_gt hx0
    have hmul_eq : (-2 * x) * (∫ θ in δ..Real.pi / 6, L θ) =
        (-2 * x) * (-(1 - 𝒢        (Real.pi * x / 3)) / x +
          (1 - 𝒢        (2 * x * δ)) *
            ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x)) / (2 * x) +
          ∫ θ in δ..Real.pi / 6, R θ) := by
      dsimp only [u, v] at hibp
      rw [hibp]
      have h1 : (-2 * x) * (-(1 - 𝒢        (Real.pi * x / 3)) / x) =
          (1 - 𝒢        (Real.pi * x / 3)) * 2 := by field_simp [hxne]
      have h2 : (-2 * x) * ((1 - 𝒢        (2 * x * δ)) *
          ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x)) / (2 * x)) =
          -((1 - 𝒢        (2 * x * δ)) *
            ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x))) := by
        rw [show (-2 * x) * ((1 - 𝒢        (2 * x * δ)) *
            ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x)) / (2 * x)) =
            -((2 * x) * ((1 - 𝒢        (2 * x * δ)) *
              ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x)) / (2 * x))) by ring,
          mul_div_cancel₀ _ (by linarith : 2 * x ≠ 0)]
      linarith
    exact mul_left_cancel₀ (by linarith : (-2 * x) ≠ 0) hmul_eq
  have hpi6_pos : (0 : ℝ) < Real.pi / 6 := by positivity
  have htL : Tendsto (fun δ => ∫ θ in δ..Real.pi / 6, L θ) (𝓝[>] 0)
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi / 6, L θ)) :=
    tendsto_integral_left_nhdsGT hpi6_pos hL_int
  have htR : Tendsto (fun δ => ∫ θ in δ..Real.pi / 6, R θ) (𝓝[>] 0)
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi / 6, R θ)) :=
    tendsto_integral_left_nhdsGT hpi6_pos hR_int
  have htBdry : Tendsto (fun δ : ℝ =>
      (1 - 𝒢        (2 * x * δ)) *
        ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x)) / (2 * x))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow0 : Tendsto (fun δ : ℝ => 2 * x * δ ^ (2 - 2 * x)) (𝓝[>] 0) (𝓝 0) := by
      have h := (𝕿                            (0 : ℝ) (2 - 2 * x) (Or.inr (by linarith))).tendsto
      rw [𝓼              (by linarith)] at h
      simpa using (h.mono_left nhdsWithin_le_nhds).const_mul (2 * x)
    refine squeeze_zero' ?_ ?_ hpow0
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 6)] with δ hδ
      have hpos : 0 < 2 * 𝒜        δ := by
        have := two_sin_ge_self (le_of_lt hδ.1) (le_of_lt hδ.2); linarith [hδ.1]
      have hsc := (h1subcos δ).1
      have hp1 := 𝒿                    hpos (-2 * x)
      have hp2 := 𝒿                    hpos (2 * x)
      positivity
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 6)] with δ hδ
      have hts : δ ≤ 2 * 𝒜        δ := two_sin_ge_self (le_of_lt hδ.1) (le_of_lt hδ.2)
      have hpos : 0 < 2 * 𝒜        δ := by linarith [hδ.1]
      have hs1 : 2 * 𝒜        δ ≤ 1 := by
        have hsin : 𝒜        δ ≤ 𝒜        (Real.pi / 6) :=
          𝓓                                      (by linarith [𝒬          , hδ.1])
            (by linarith [𝒬          ]) (le_of_lt hδ.2)
        rw [𝓃                  ] at hsin; linarith
      have hδ1 : δ ≤ 1 := by linarith [𝔐            , hδ.2]
      have hp1 : (2 * 𝒜        δ) ^ (-2 * x) ≤ δ ^ (-2 * x) :=
        𝓑                           hδ.1 hts (by linarith)
      have hp2 : (2 * 𝒜        δ) ^ (2 * x) ≤ 1 :=
        𝓢                (le_of_lt hpos) hs1 (by linarith)
      have hp3 : (1 : ℝ) ≤ δ ^ (-2 * x) :=
        𝕴                                           hδ.1 hδ1 (by linarith)
      have hsc := h1subcos δ
      have hsum_bd : (2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x) ≤
          2 * δ ^ (-2 * x) := by linarith
      have hpow_eq : δ ^ 2 * δ ^ (-2 * x) = δ ^ (2 - 2 * x) := by
        rw [← 𝓚                 δ 2, ← 𝓣             hδ.1]
        congr 1; push_cast; ring
      have hmul_bd : (1 - 𝒢        (2 * x * δ)) *
          ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x)) ≤
          (2 * x ^ 2 * δ ^ 2) * (2 * δ ^ (-2 * x)) :=
        mul_le_mul hsc.2 hsum_bd (by positivity) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      calc (1 - 𝒢        (2 * x * δ)) *
              ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x))
          ≤ (2 * x ^ 2 * δ ^ 2) * (2 * δ ^ (-2 * x)) := hmul_bd
        _ = 4 * x ^ 2 * (δ ^ 2 * δ ^ (-2 * x)) := by ring
        _ = 2 * x * δ ^ (2 - 2 * x) * (2 * x) := by rw [hpow_eq]; ring
  have htRHS : Tendsto (fun δ : ℝ =>
      -(1 - 𝒢        (Real.pi * x / 3)) / x +
        (1 - 𝒢        (2 * x * δ)) *
          ((2 * 𝒜        δ) ^ (-2 * x) + (2 * 𝒜        δ) ^ (2 * x)) / (2 * x) +
        ∫ θ in δ..Real.pi / 6, R θ)
      (𝓝[>] 0) (𝓝 (-(1 - 𝒢        (Real.pi * x / 3)) / x +
        ∫ θ in (0 : ℝ)..Real.pi / 6, R θ)) := by
    have h := ((tendsto_const_nhds (x := -(1 - 𝒢        (Real.pi * x / 3)) / x)).add htBdry).add htR
    simpa using h
  have htL' : Tendsto (fun δ => ∫ θ in δ..Real.pi / 6, L θ) (𝓝[>] 0)
      (𝓝 (-(1 - 𝒢        (Real.pi * x / 3)) / x + ∫ θ in (0 : ℝ)..Real.pi / 6, R θ)) := by
    refine htRHS.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 6)] with δ hδ
    exact (hibp_delta δ hδ).symm
  exact tendsto_nhds_unique htL htL'

lemma intervalIntegrable_two_sin_rpow_complex {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ => (((2 * 𝒜        t) ^ p : ℝ) : ℂ)) volume 0 (Real.pi / 6) := by
  have h := intervalIntegrable_two_sin_rpow hp
  exact ⟨𝓐.integrable_comp                 h.1, 𝓐.integrable_comp                 h.2⟩

/-- Complex telescoping integrand `f_α(t) = (2 sin t)^α * exp(i α (t - π/2))`. -/
noncomputable def teleF (α : ℝ) (t : ℝ) : ℂ :=
  (((2 * 𝒜        t) ^ α : ℝ) : ℂ) * 𝒦           (Complex.I * (α : ℂ) * ((t : ℂ) - Real.pi / 2))

lemma integral_teleF_step {α : ℝ} (hα : 1 / 2 < α) :
    (∫ t in (0 : ℝ)..Real.pi / 6, teleF α t) -
      (∫ t in (0 : ℝ)..Real.pi / 6, teleF (α - 1) t) =
      𝒦           (-Complex.I * (α : ℂ) * (Real.pi / 3)) / (2 * Complex.I * (α : ℂ)) := by
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have hpi6_pos : (0 : ℝ) < Real.pi / 6 := by positivity
  have hα_ne : (α : ℂ) ≠ 0 := by exact_mod_cast (by linarith : α ≠ 0)
  have hint_a : IntervalIntegrable (teleF α) volume 0 (Real.pi / 6) :=
    (intervalIntegrable_two_sin_rpow_complex (p := α) (by linarith)).mul_continuousOn
      (by fun_prop : Continuous _).continuousOn
  have hint_am1 : IntervalIntegrable (teleF (α - 1)) volume 0 (Real.pi / 6) :=
    (intervalIntegrable_two_sin_rpow_complex (p := α - 1) (by linarith)).mul_continuousOn
      (by fun_prop : Continuous _).continuousOn
  have hdelta : ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.pi / 6),
      (∫ t in δ..Real.pi / 6, (teleF α t - teleF (α - 1) t)) =
        teleF α (Real.pi / 6) / (2 * Complex.I * (α : ℂ)) -
          teleF α δ / (2 * Complex.I * (α : ℂ)) := by
    intro δ hδ
    have hderiv : ∀ t ∈ 𝔏        δ (Real.pi / 6),
        HasDerivAt (fun y => teleF α y / (2 * Complex.I * (α : ℂ)))
          (teleF α t - teleF (α - 1) t) t := by
      intro t ht
      rw [𝓛              (le_of_lt hδ.2)] at ht
      have hpos : 0 < 2 * 𝒜        t := by
        have := two_sin_ge_self (by linarith [hδ.1, ht.1]) ht.2; linarith [hδ.1, ht.1]
      have hs : HasDerivAt (fun y => 2 * 𝒜        y) (2 * 𝒢        t) t := by
        simpa using (𝓍                   t).const_mul 2
      have hrp := hs.rpow_const (Or.inl (ne_of_gt hpos)) (p := α)
      have hrpC : HasDerivAt (fun y => (((2 * 𝒜        y) ^ α : ℝ) : ℂ))
          (((2 * 𝒢        t * α * (2 * 𝒜        t) ^ (α - 1) : ℝ) : ℂ)) t :=
        hrp.ofReal_comp
      have hlin : HasDerivAt (fun y : ℝ => Complex.I * (α : ℂ) * ((y : ℂ) - Real.pi / 2))
          (Complex.I * (α : ℂ)) t := by
        have :=
          ((𝓐.hasDerivAt                 (x := t)).sub_const ((Real.pi / 2 : ℝ) : ℂ)).const_mul
          (Complex.I * (α : ℂ))
        simpa using this
      have hprod := (hrpC.mul hlin.cexp).div_const (2 * Complex.I * (α : ℂ))
      have hpow_step : (2 * 𝒜        t) ^ α = (2 * 𝒜        t) ^ (α - 1) * (2 * 𝒜        t) := by
        conv_lhs => rw [show α = (α - 1) + 1 by ring, 𝓣             hpos, 𝕱            ]
      have hexp_step : 𝒦           (Complex.I * ((α - 1 : ℝ) : ℂ) * ((t : ℂ) - Real.pi / 2)) =
          𝒦           (Complex.I * (α : ℂ) * ((t : ℂ) - Real.pi / 2)) *
            𝒦           (-Complex.I * ((t : ℂ) - Real.pi / 2)) := by
        rw [← 𝒽              ]
        congr 1; push_cast; ring
      have heuler : 𝒦           (-Complex.I * ((t : ℂ) - Real.pi / 2)) =
          ((𝒜        t : ℝ) : ℂ) + Complex.I * ((𝒢        t : ℝ) : ℂ) := by
        have h1 : -Complex.I * ((t : ℂ) - Real.pi / 2) =
            (Real.pi / 2 : ℂ) * Complex.I + (-(t : ℂ)) * Complex.I := by ring
        rw [h1, 𝒽              , 𝓈                , 𝓈                ]
        simp only [𝓱              , 𝕏              , ← 𝓆                 , ← 𝓅                 ,
          show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
          𝕺                  , 𝕮                  , 𝓊                  , 𝔙                 ,
          zero_add, one_mul]
        have hI2 : Complex.I * Complex.I = -1 := 𝓲              
        linear_combination -((𝒜        t : ℝ) : ℂ) * hI2
      have hval : ((((2 * 𝒢        t * α * (2 * 𝒜        t) ^ (α - 1) : ℝ) : ℂ) *
            𝒦           (Complex.I * (α : ℂ) * ((t : ℂ) - Real.pi / 2)) +
            (((2 * 𝒜        t) ^ α : ℝ) : ℂ) *
              (𝒦           (Complex.I * (α : ℂ) * ((t : ℂ) - Real.pi / 2)) *
                (Complex.I * (α : ℂ)))) / (2 * Complex.I * (α : ℂ))) =
          teleF α t - teleF (α - 1) t := by
        dsimp only [teleF]
        rw [hpow_step, hexp_step, heuler]
        push_cast
        have hI2 : Complex.I * Complex.I = -1 := 𝓲              
        field_simp [Complex.I_ne_zero, hα_ne]
        ring_nf
        simp [𝓿           ]
      exact hval ▸ hprod
    have hint_sub : IntervalIntegrable (fun t => teleF α t - teleF (α - 1) t)
        volume δ (Real.pi / 6) :=
      (hint_a.sub hint_am1).mono_set (𝓾                   
        (by rw [𝓛              hpi6]; exact ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩)
        𝔢                 )
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sub
  have htL : Tendsto (fun δ => ∫ t in δ..Real.pi / 6, (teleF α t - teleF (α - 1) t))
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..Real.pi / 6, (teleF α t - teleF (α - 1) t))) :=
    tendsto_integral_left_nhdsGT hpi6_pos (hint_a.sub hint_am1)
  have ht0 : Tendsto (fun δ => teleF α δ / (2 * Complex.I * (α : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (teleF α) 0 := by
      have h1 : ContinuousAt (fun y : ℝ => (2 * 𝒜        y) ^ α) 0 :=
        ((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousAt).rpow_const
          (Or.inr (by linarith))
      exact (𝔉.continuousAt.comp                         h1).mul
        (by fun_prop : Continuous _).continuousAt
    have hval0 : teleF α 0 = 0 := by
      dsimp only [teleF]
      rw [𝔩            , mul_zero, 𝓼              (by linarith), 𝓊                  , zero_mul]
    have h : Tendsto (fun δ => teleF α δ / (2 * Complex.I * (α : ℂ))) (𝓝[>] 0)
        (𝓝 (teleF α 0 / (2 * Complex.I * (α : ℂ)))) :=
      (hcont.div_const (2 * Complex.I * (α : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [hval0] using h
  have htR : Tendsto (fun δ => teleF α (Real.pi / 6) / (2 * Complex.I * (α : ℂ)) -
      teleF α δ / (2 * Complex.I * (α : ℂ))) (𝓝[>] 0)
      (𝓝 (teleF α (Real.pi / 6) / (2 * Complex.I * (α : ℂ)))) := by
    simpa using
      (tendsto_const_nhds (x := teleF α (Real.pi / 6) / (2 * Complex.I * (α : ℂ)))).sub ht0
  have heq_int : ∫ t in (0 : ℝ)..Real.pi / 6, (teleF α t - teleF (α - 1) t) =
      teleF α (Real.pi / 6) / (2 * Complex.I * (α : ℂ)) := by
    refine tendsto_nhds_unique htL (htR.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 6)] with δ hδ
    exact (hdelta δ hδ).symm
  rw [← intervalIntegral.integral_sub hint_a hint_am1, heq_int]
  dsimp only [teleF]
  rw [𝓃                  ]
  norm_num
  congr 2
  ring

lemma tendsto_integral_teleF {β : ℝ} (hβ1 : -1 / 2 < β) (_hβ2 : β < 1 / 2) :
    Tendsto (fun N : ℕ => (Complex.I / 2) *
        ∑ m ∈ 𝒥            N,
          𝒦           (-Complex.I * (((m + 1 : ℕ) : ℝ) + β : ℂ) * (Real.pi / 3)) /
            ((((m + 1 : ℕ) : ℝ) + β : ℂ)))
      atTop (𝓝 (∫ t in (0 : ℝ)..Real.pi / 6, teleF β t)) := by
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have htele : ∀ N : ℕ,
      (∫ t in (0 : ℝ)..Real.pi / 6, teleF ((N : ℝ) + β) t) -
        (∫ t in (0 : ℝ)..Real.pi / 6, teleF β t) =
        ∑ m ∈ 𝒥            N,
          𝒦           (-Complex.I * (((m + 1 : ℕ) : ℝ) + β : ℂ) * (Real.pi / 3)) /
            (2 * Complex.I * ((((m + 1 : ℕ) : ℝ) + β : ℂ))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [𝒳                    , ← ih]
      have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            N
      have hstep := integral_teleF_step (α := ((N + 1 : ℕ) : ℝ) + β) (by linarith)
      have hsub : ((N + 1 : ℕ) : ℝ) + β - 1 = (N : ℝ) + β := by push_cast; ring
      rw [hsub] at hstep
      push_cast at hstep ⊢
      linear_combination hstep
  have htail : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..Real.pi / 6, teleF ((N : ℝ) + β) t)
      atTop (𝓝 0) := by
    have h0 : ∫ _ in (0 : ℝ)..Real.pi / 6, (0 : ℂ) = 0 := by simp
    rw [← h0]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hcont : ContinuousOn (teleF ((N : ℝ) + β)) (Set.Icc 0 (Real.pi / 6)) := by
        intro t _
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hpos : 0 ≤ (N : ℝ) + β := by linarith
        exact (𝔉.continuousWithinAt.comp                        
          (((by fun_prop : Continuous (fun y => 2 * 𝒜        y)).continuousWithinAt).rpow_const
            (Or.inr hpos)) (Set.mapsTo_univ _ _)).mul
          (by fun_prop : Continuous _).continuousWithinAt
      have hsub_ioc : 𝔎        0 (Real.pi / 6) ⊆ Set.Icc 0 (Real.pi / 6) := by
        rw [𝒸              hpi6]; exact 𝔔                      
      exact (hcont.mono hsub_ioc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [eventually_ge_atTop 1] with N hN
      filter_upwards with t ht
      rw [𝒸              hpi6] at ht
      dsimp only [teleF]
      have h0s : 0 ≤ 2 * 𝒜        t := by
        have := two_sin_ge_self (le_of_lt ht.1) ht.2; linarith [ht.1]
      have hs1 : 2 * 𝒜        t ≤ 1 := by
        have hsin : 𝒜        t ≤ 𝒜        (Real.pi / 6) :=
          𝓓                                      (by linarith [𝒬          , ht.1])
            (by linarith [𝒬          ]) ht.2
        rw [𝓃                  ] at hsin; linarith
      have hexp_norm : ‖𝒦           (Complex.I * (((N : ℝ) + β : ℝ) : ℂ) *
          ((t : ℂ) - Real.pi / 2))‖ = 1 := by
        have hre : (Complex.I * (((N : ℝ) + β : ℝ) : ℂ) * ((t : ℂ) - Real.pi / 2)).re = 0 := by
          simp [𝓨             ]
        rw [𝔡               , hre, 𝔪            ]
      rw [norm_mul, hexp_norm, mul_one, 𝔜                , 𝒩               ,
        abs_of_nonneg (𝓰                h0s _)]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hpos : 0 ≤ (N : ℝ) + β := by linarith
      exact 𝓢                h0s hs1 hpos
    · have hae : ∀ᵐ t ∂volume, t ∈ 𝔎        0 (Real.pi / 6) → t < Real.pi / 6 := by
        have hne : ∀ᵐ t ∂volume, t ≠ Real.pi / 6 := by
          rw [ae_iff]; simp
        filter_upwards [hne] with t ht hmem
        rw [𝒸              hpi6] at hmem
        exact lt_of_le_of_ne hmem.2 ht
      filter_upwards [hae] with t ht hmem
      have hlt := ht hmem
      rw [𝒸              hpi6] at hmem
      have h0s : 0 < 2 * 𝒜        t := by
        have := two_sin_ge_self (le_of_lt hmem.1) hmem.2; linarith [hmem.1]
      have hs1 : 2 * 𝒜        t < 1 := by
        have hsin : 𝒜        t < 𝒜        (Real.pi / 6) :=
          𝕯                                      (by linarith [𝒬          , hmem.1])
            (by linarith [𝒬          ]) hlt
        rw [𝓃                  ] at hsin; linarith
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ N : ℕ, ‖teleF ((N : ℝ) + β) t‖ =
          (2 * 𝒜        t) ^ β * (2 * 𝒜        t) ^ N := by
        intro N
        dsimp only [teleF]
        have hexp_norm : ‖𝒦           (Complex.I * (((N : ℝ) + β : ℝ) : ℂ) *
            ((t : ℂ) - Real.pi / 2))‖ = 1 := by
          have hre : (Complex.I * (((N : ℝ) + β : ℝ) : ℂ) * ((t : ℂ) - Real.pi / 2)).re = 0 := by
            simp [𝓨             ]
          rw [𝔡               , hre, 𝔪            ]
        rw [norm_mul, hexp_norm, mul_one, 𝔜                , 𝒩               ,
          abs_of_pos (𝒿                    h0s _), 𝓣             h0s, 𝓚                , mul_comm]
      simp_rw [hnorm]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt h0s) hs1).const_mul
        ((2 * 𝒜        t) ^ β)
  have hsub := htail.sub (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..Real.pi / 6, teleF β t))
  have hneg := hsub.neg
  simp only [zero_sub, neg_neg] at hneg
  refine hneg.congr fun N => ?_
  rw [htele N, 𝒷             , ← 𝔑                     ]
  apply 𝒵                rfl
  intro m _
  have hI2 : Complex.I * Complex.I = -1 := 𝓲              
  have hmne : ((((m + 1 : ℕ) : ℝ) + β : ℝ) : ℂ) ≠ 0 := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast 𝒱            m
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + β := by linarith
    exact_mod_cast ne_of_gt hpos
  push_cast at hmne ⊢
  field_simp [Complex.I_ne_zero, hmne]
  ring_nf
  simp [𝓿           ]

lemma trig_six_term_sum {α : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi / 6) :
    ∑ r ∈ 𝒥            6,
      𝒢        (α - (r : ℝ) * Real.pi / 3) * 𝒯        (α + (r : ℝ) * Real.pi / 6) =
      3 / 𝒜        (3 * α) := by
  have hs0 : 𝒜        α ≠ 0 :=
    ne_of_gt (𝒲                            hα0 (by linarith [𝒬          ]))
  have hs1 : 𝒜        (Real.pi / 3 - α) ≠ 0 :=
    ne_of_gt (𝒲                            (by linarith [𝒬          ]) (by linarith [𝒬          ]))
  have hs2 : 𝒜        (α + Real.pi / 3) ≠ 0 :=
    ne_of_gt (𝒲                            (by linarith [𝒬          ]) (by linarith [𝒬          ]))
  have hs3 : 𝒜        (3 * α) ≠ 0 :=
    ne_of_gt (𝒲                            (by linarith) (by linarith [𝒬          ]))
  -- Pair `r` with `r + 3`: `cot(u) + tan(u) = 2 / sin(2u)`
  have hpair : ∀ u : ℝ, 𝒜        u ≠ 0 → 𝒢        u ≠ 0 →
      𝒯        u - 𝒯        (u + Real.pi / 2) = 2 / 𝒜        (2 * u) := by
    intro u hsu hcu
    rw [𝒹                      , 𝒹                      , 𝕽                      ,
      𝕰                      , 𝓠               ]
    have hsc := 𝓏                      u
    field_simp [hsu, hcu]
    nlinarith
  have hcos_shift : ∀ a : ℝ, 𝒢        (a - Real.pi) = -𝒢        a := by
    intro a; rw [𝔨              ]
  have hsum6 : ∑ r ∈ 𝒥            6,
      𝒢        (α - (r : ℝ) * Real.pi / 3) * 𝒯        (α + (r : ℝ) * Real.pi / 6) =
      𝒢        α * (𝒯        α - 𝒯        (α + Real.pi / 2)) +
      𝒢        (α - Real.pi / 3) *
        (𝒯        (α + Real.pi / 6) - 𝒯        (α + Real.pi / 6 + Real.pi / 2)) +
      𝒢        (α - 2 * Real.pi / 3) *
        (𝒯        (α + Real.pi / 3) - 𝒯        (α + Real.pi / 3 + Real.pi / 2)) := by
    simp only [𝒳                    , 𝓵                    , zero_add]
    push_cast
    have h3 : 𝒢        (α - 3 * Real.pi / 3) = -𝒢        α := by
      rw [show α - 3 * Real.pi / 3 = α - Real.pi by ring, hcos_shift]
    have h4 : 𝒢        (α - 4 * Real.pi / 3) = -𝒢        (α - Real.pi / 3) := by
      rw [show α - 4 * Real.pi / 3 = (α - Real.pi / 3) - Real.pi by ring, hcos_shift]
    have h5 : 𝒢        (α - 5 * Real.pi / 3) = -𝒢        (α - 2 * Real.pi / 3) := by
      rw [show α - 5 * Real.pi / 3 = (α - 2 * Real.pi / 3) - Real.pi by ring, hcos_shift]
    rw [h3, h4, h5]
    have a0 : α - 0 * Real.pi / 3 = α := by ring
    have a1 : α - 1 * Real.pi / 3 = α - Real.pi / 3 := by ring
    have b0 : α + 0 * Real.pi / 6 = α := by ring
    have b1 : α + 1 * Real.pi / 6 = α + Real.pi / 6 := by ring
    have b2 : α + 2 * Real.pi / 6 = α + Real.pi / 3 := by ring
    have b3 : α + 3 * Real.pi / 6 = α + Real.pi / 2 := by ring
    have b4 : α + 4 * Real.pi / 6 = α + Real.pi / 6 + Real.pi / 2 := by ring
    have b5 : α + 5 * Real.pi / 6 = α + Real.pi / 3 + Real.pi / 2 := by ring
    rw [a0, a1, b0, b1, b2, b3, b4, b5]
    ring
  rw [hsum6]
  have hc0 : 𝒢        α ≠ 0 :=
    ne_of_gt (𝓘                       ⟨by linarith [𝒬          ], by linarith [𝒬          ]⟩)
  have hsu1 : 𝒜        (α + Real.pi / 6) ≠ 0 :=
    ne_of_gt (𝒲                            (by linarith [𝒬          ]) (by linarith [𝒬          ]))
  have hcu1 : 𝒢        (α + Real.pi / 6) ≠ 0 :=
    ne_of_gt (𝓘                       ⟨by linarith [𝒬          ], by linarith [𝒬          ]⟩)
  have hcu2 : 𝒢        (α + Real.pi / 3) ≠ 0 :=
    ne_of_gt (𝓘                       ⟨by linarith [𝒬          ], by linarith [𝒬          ]⟩)
  rw [hpair α hs0 hc0, hpair (α + Real.pi / 6) hsu1 hcu1, hpair (α + Real.pi / 3) hs2 hcu2]
  have ht0 : 𝒢        α * (2 / 𝒜        (2 * α)) = 1 / 𝒜        α := by
    rw [𝓠               ]; field_simp [hs0, hc0]
  have ht1 : 𝒢        (α - Real.pi / 3) * (2 / 𝒜        (2 * (α + Real.pi / 6))) =
      1 / 𝒜        (Real.pi / 3 - α) := by
    have hsin_eq : 𝒜        (2 * (α + Real.pi / 6)) =
        2 * 𝒜        (Real.pi / 3 - α) * 𝒢        (α - Real.pi / 3) := by
      rw [show 2 * (α + Real.pi / 6) = Real.pi - 2 * (Real.pi / 3 - α) by ring,
        𝕭              , 𝓠               , show Real.pi / 3 - α = -(α - Real.pi / 3) by ring,
        𝔯           ]
    have hcos_ne : 𝒢        (α - Real.pi / 3) ≠ 0 :=
      ne_of_gt (𝓘                       ⟨by linarith [𝒬          ], by linarith [𝒬          ]⟩)
    rw [hsin_eq]
    set a := 𝒢        (α - Real.pi / 3)
    set b := 𝒜        (Real.pi / 3 - α)
    field_simp [hs1, hcos_ne]
  have ht2 : 𝒢        (α - 2 * Real.pi / 3) * (2 / 𝒜        (2 * (α + Real.pi / 3))) =
      -(1 / 𝒜        (α + Real.pi / 3)) := by
    have hcos_eq : 𝒢        (α - 2 * Real.pi / 3) = -𝒢        (α + Real.pi / 3) := by
      rw [show α - 2 * Real.pi / 3 = (α + Real.pi / 3) - Real.pi by ring, 𝔨              ]
    rw [hcos_eq, 𝓠               ]
    set a := 𝒢        (α + Real.pi / 3)
    set b := 𝒜        (α + Real.pi / 3)
    field_simp [hs2, hcu2]
  rw [ht0, ht1, ht2]
  -- Reduce `1/sin α + 1/sin(π/3 - α) - 1/sin(α + π/3) = 3/sin(3α)`
  rw [𝔬           , 𝔮           , 𝓹                    , 𝓺                    ,
    𝓭                 ]
  set s := 𝒜        α
  set c := 𝒢        α
  set r := 𝔱         3
  have hsc : s ^ 2 + c ^ 2 = 1 := 𝓏                      α
  have hsqrt3 : r ^ 2 = 3 := 𝕬            (by norm_num)
  have hd1 : r * c - s ≠ 0 := by
    have : r / 2 * c - 1 / 2 * s ≠ 0 := by
      simpa [𝔬           , 𝓹                    , 𝓺                    , s, c, r] using hs1
    intro h; apply this; linarith
  have hd2 : r * c + s ≠ 0 := by
    have : s * (1 / 2) + c * (r / 2) ≠ 0 := by
      simpa [𝔮           , 𝓹                    , 𝓺                    , s, c, r] using hs2
    intro h; apply this; linarith
  have hd3 : 3 - 4 * s ^ 2 ≠ 0 := by
    have : 3 * s - 4 * s ^ 3 ≠ 0 := by simpa [𝓭                 , s] using hs3
    intro h; apply this
    rw [show 3 * s - 4 * s ^ 3 = s * (3 - 4 * s ^ 2) by ring, h, mul_zero]
  have hd1' : r / 2 * c - 1 / 2 * s ≠ 0 := fun h => hd1 (by linarith)
  have hd2' : s * (1 / 2) + c * (r / 2) ≠ 0 := fun h => hd2 (by linarith)
  have hd3' : 3 * s - 4 * s ^ 3 ≠ 0 := by simpa [𝓭                 , s] using hs3
  have hr1 : 1 / (r / 2 * c - 1 / 2 * s) = 2 / (r * c - s) := by
    field_simp [hd1, hd1']
  have hr2 : 1 / (s * (1 / 2) + c * (r / 2)) = 2 / (r * c + s) := by
    field_simp [hd2, hd2']; ring
  have hr3 : 3 / (3 * s - 4 * s ^ 3) = 3 / (s * (3 - 4 * s ^ 2)) := by
    congr 1; ring
  rw [hr1, hr2, hr3]
  have hdiff : 2 / (r * c - s) - 2 / (r * c + s) = 4 * s / (3 - 4 * s ^ 2) := by
    rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
    linear_combination -4 * s * c ^ 2 * hsqrt3 - 12 * s * hsc
  rw [add_assoc, ← sub_eq_add_neg, hdiff, div_add_div _ _ hs0 hd3,
    div_eq_div_iff (mul_ne_zero hs0 hd3) (mul_ne_zero hs0 hd3)]
  ring

lemma eval_J_integral {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 4) :
    ∫ θ in (0 : ℝ)..Real.pi / 6,
        ((2 * 𝒜        θ) ^ (-2 * x) + (2 * 𝒜        θ) ^ (2 * x)) * 𝒜        (2 * x * θ) =
      Real.pi / (4 * 𝒜        (Real.pi * x)) - 𝒢        (Real.pi * x / 3) / (4 * x) := by
  -- Evaluate `∫ (2 sin t)^{±2x} sin(2xt)` via `tendsto_integral_teleF`
  have hpos := tendsto_integral_teleF (β := 2 * x) (by linarith) (by linarith)
  have hneg := tendsto_integral_teleF (β := -2 * x) (by linarith) (by linarith)
  have hpos_im : Tendsto (fun N : ℕ =>
      (1 / 2 : ℝ) * ∑ m ∈ 𝒥            N,
        𝒢        ((x - ((m + 1 : ℕ) : ℝ)) * Real.pi / 3) / (((m + 1 : ℕ) : ℝ) + 2 * x))
      atTop (𝓝 (∫ t in (0 : ℝ)..Real.pi / 6,
        (2 * 𝒜        t) ^ (2 * x) * 𝒜        (2 * x * t))) := by
    have hmul := 𝓂.continuous.continuousAt.tendsto.comp            
      (hpos.const_mul (𝒦           (Complex.I * Real.pi * (x : ℂ))))
    have hint_eq : 𝓂             (𝒦           (Complex.I * Real.pi * (x : ℂ)) *
        ∫ t in (0 : ℝ)..Real.pi / 6, teleF (2 * x) t) =
        ∫ t in (0 : ℝ)..Real.pi / 6, (2 * 𝒜        t) ^ (2 * x) * 𝒜        (2 * x * t) := by
      have hint_a : IntervalIntegrable (teleF (2 * x)) volume 0 (Real.pi / 6) :=
        (intervalIntegrable_two_sin_rpow_complex (p := 2 * x) (by linarith)).mul_continuousOn
          (by fun_prop : Continuous _).continuousOn
      rw [← intervalIntegral.integral_const_mul,
        ← 𝓂.intervalIntegral_comp_comm             (hint_a.const_mul _)]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [teleF, 𝓋                  ]
      rw [← mul_assoc, mul_comm (𝒦           _) (((2 * 𝒜        t) ^ (2 * x) : ℝ) : ℂ),
        mul_assoc, ← 𝒽              ]
      have hexp : Complex.I * Real.pi * (x : ℂ) +
          Complex.I * ((2 * x : ℝ) : ℂ) * ((t : ℂ) - Real.pi / 2) =
          ((2 * x * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, 𝓈                , ← 𝓆                 , ← 𝓅                 ]
      simp only [𝓖             , 𝓩             , 𝓷             , 𝒻                ,
        𝓇                , 𝓦           , 𝓧           , mul_zero, zero_mul, add_zero, zero_add,
        mul_one]
    rw [hint_eq] at hmul
    refine hmul.congr fun N => ?_
    dsimp only [𝔈            , 𝓋                  ]
    rw [← mul_assoc, 𝒷             , 𝔤             , 𝒷             ]
    apply 𝒵                rfl
    intro m _
    have h1 : 𝒦           (Complex.I * Real.pi * (x : ℂ)) * (Complex.I / 2) *
        (𝒦           (-Complex.I * (((m + 1 : ℕ) : ℝ) + ((2 * x : ℝ) : ℂ)) * (Real.pi / 3)) /
          ((((m + 1 : ℕ) : ℝ) + ((2 * x : ℝ) : ℂ)))) =
        Complex.I * 𝒦           ((((x - ((m + 1 : ℕ) : ℝ)) * Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
          ((((1 / 2 : ℝ) / (((m + 1 : ℕ) : ℝ) + 2 * x) : ℝ) : ℂ)) := by
      have hexp : 𝒦           (Complex.I * Real.pi * (x : ℂ)) *
          𝒦           (-Complex.I * (((m + 1 : ℕ) : ℝ) + ((2 * x : ℝ) : ℂ)) * (Real.pi / 3)) =
          𝒦           ((((x - ((m + 1 : ℕ) : ℝ)) * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
        rw [← 𝒽              ]; congr 1; push_cast; ring
      rw [show ((((1 / 2 : ℝ) / (((m + 1 : ℕ) : ℝ) + 2 * x) : ℝ) : ℂ)) =
          (1 / 2 : ℂ) / ((((m + 1 : ℕ) : ℝ) : ℂ) + ((2 * x : ℝ) : ℂ)) by push_cast; rfl,
        ← hexp]
      ring
    rw [h1, 𝓈                , ← 𝓆                 , ← 𝓅                 ]
    simp only [𝓖             , 𝓨             , 𝓩             , 𝓷             , 𝒻                ,
      𝓇                , 𝓦           , 𝓧           , mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, sub_zero]
    ring
  have hneg_im : Tendsto (fun N : ℕ =>
      (1 / 2 : ℝ) * ∑ m ∈ 𝒥            N,
        𝒢        ((x + ((m + 1 : ℕ) : ℝ)) * Real.pi / 3) / (2 * x - ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 (∫ t in (0 : ℝ)..Real.pi / 6,
        (2 * 𝒜        t) ^ (-2 * x) * 𝒜        (2 * x * t))) := by
    have hmul := (𝓂.continuous.continuousAt.tendsto.comp            
      (hneg.const_mul (𝒦           (-Complex.I * Real.pi * (x : ℂ))))).neg
    have hint_eq : -𝓂             (𝒦           (-Complex.I * Real.pi * (x : ℂ)) *
        ∫ t in (0 : ℝ)..Real.pi / 6, teleF (-2 * x) t) =
        ∫ t in (0 : ℝ)..Real.pi / 6, (2 * 𝒜        t) ^ (-2 * x) * 𝒜        (2 * x * t) := by
      have hint_a : IntervalIntegrable (teleF (-2 * x)) volume 0 (Real.pi / 6) :=
        (intervalIntegrable_two_sin_rpow_complex (p := -2 * x) (by linarith)).mul_continuousOn
          (by fun_prop : Continuous _).continuousOn
      rw [← intervalIntegral.integral_const_mul,
        ← 𝓂.intervalIntegral_comp_comm             (hint_a.const_mul _),
        ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [teleF, 𝓋                  ]
      rw [← mul_assoc, mul_comm (𝒦           _) (((2 * 𝒜        t) ^ (-2 * x) : ℝ) : ℂ),
        mul_assoc, ← 𝒽              ]
      have hexp : -Complex.I * Real.pi * (x : ℂ) +
          Complex.I * ((-2 * x : ℝ) : ℂ) * ((t : ℂ) - Real.pi / 2) =
          ((-2 * x * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, 𝓈                , ← 𝓆                 , ← 𝓅                 ]
      simp only [𝓖             , 𝓩             , 𝓷             , 𝒻                ,
        𝓇                , 𝓦           , 𝓧           , mul_zero, zero_mul, add_zero, zero_add,
        mul_one]
      rw [show -2 * x * t = -(2 * x * t) by ring, 𝔭           ]
      ring
    rw [hint_eq] at hmul
    refine hmul.congr fun N => ?_
    dsimp only [𝔈            , 𝓋                  ]
    rw [← mul_assoc, 𝒷             , 𝔤             , ← 𝔑                     , 𝒷             ]
    apply 𝒵                rfl
    intro m _
    have h1 : 𝒦           (-Complex.I * Real.pi * (x : ℂ)) * (Complex.I / 2) *
        (𝒦           (-Complex.I * (((m + 1 : ℕ) : ℝ) + ((-2 * x : ℝ) : ℂ)) * (Real.pi / 3)) /
          ((((m + 1 : ℕ) : ℝ) + ((-2 * x : ℝ) : ℂ)))) =
        Complex.I * 𝒦           (((-(x + ((m + 1 : ℕ) : ℝ)) * Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
          ((((1 / 2 : ℝ) / (((m + 1 : ℕ) : ℝ) - 2 * x) : ℝ) : ℂ)) := by
      have hexp : 𝒦           (-Complex.I * Real.pi * (x : ℂ)) *
          𝒦           (-Complex.I * (((m + 1 : ℕ) : ℝ) + ((-2 * x : ℝ) : ℂ)) * (Real.pi / 3)) =
          𝒦           (((-(x + ((m + 1 : ℕ) : ℝ)) * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
        rw [← 𝒽              ]; congr 1; push_cast; ring
      rw [show ((((1 / 2 : ℝ) / (((m + 1 : ℕ) : ℝ) - 2 * x) : ℝ) : ℂ)) =
          (1 / 2 : ℂ) / ((((m + 1 : ℕ) : ℝ) : ℂ) + ((-2 * x : ℝ) : ℂ)) by
            push_cast; congr 1; ring,
        ← hexp]
      ring
    rw [h1, 𝓈                , ← 𝓆                 , ← 𝓅                 ]
    simp only [𝓖             , 𝓨             , 𝓩             , 𝓷             , 𝒻                ,
      𝓇                , 𝓦           , 𝓧           , mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, sub_zero]
    rw [show -(x + ((m + 1 : ℕ) : ℝ)) * Real.pi / 3 = -((x + ((m + 1 : ℕ) : ℝ)) * Real.pi / 3)
        by ring, 𝔯           ]
    have hden : 2 * x - ((m + 1 : ℕ) : ℝ) = -(((m + 1 : ℕ) : ℝ) - 2 * x) := by ring
    rw [hden, div_neg]
    ring
  -- Combine into symmetric sum `S_N = (1/2) * ∑_{m=-N}^{N} cos((x - m) π / 3) / (2x + m)`
  have hint_pos : IntervalIntegrable (fun t => (2 * 𝒜        t) ^ (2 * x) * 𝒜        (2 * x * t))
      volume 0 (Real.pi / 6) :=
    (intervalIntegrable_two_sin_rpow (p := 2 * x) (by linarith)).mul_continuousOn
      (by fun_prop : Continuous _).continuousOn
  have hint_neg : IntervalIntegrable (fun t => (2 * 𝒜        t) ^ (-2 * x) * 𝒜        (2 * x * t))
      volume 0 (Real.pi / 6) :=
    (intervalIntegrable_two_sin_rpow (p := -2 * x) (by linarith)).mul_continuousOn
      (by fun_prop : Continuous _).continuousOn
  have hJ_split :
      (∫ θ in (0 : ℝ)..Real.pi / 6,
          ((2 * 𝒜        θ) ^ (-2 * x) + (2 * 𝒜        θ) ^ (2 * x)) * 𝒜        (2 * x * θ)) =
      (∫ θ in (0 : ℝ)..Real.pi / 6, (2 * 𝒜        θ) ^ (-2 * x) * 𝒜        (2 * x * θ)) +
      (∫ θ in (0 : ℝ)..Real.pi / 6, (2 * 𝒜        θ) ^ (2 * x) * 𝒜        (2 * x * θ)) := by
    rw [← intervalIntegral.integral_add hint_neg hint_pos]
    apply intervalIntegral.integral_congr; intro θ _; ring
  let term : ℤ → ℝ := fun m => 𝒢        ((x - (m : ℝ)) * Real.pi / 3) / (2 * x + (m : ℝ))
  have hsym : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * ∑ m ∈ 𝒪          (-(N : ℤ)) (N : ℤ), term m)
      atTop (𝓝 ((∫ θ in (0 : ℝ)..Real.pi / 6,
          ((2 * 𝒜        θ) ^ (-2 * x) + (2 * 𝒜        θ) ^ (2 * x)) * 𝒜        (2 * x * θ)) +
        𝒢        (Real.pi * x / 3) / (4 * x))) := by
    have hadd := (hneg_im.add hpos_im).add
      (tendsto_const_nhds (x := 𝒢        (Real.pi * x / 3) / (4 * x)))
    rw [← hJ_split] at hadd
    refine hadd.congr fun N => ?_
    induction N with
    | zero =>
      simp only [𝔃                , 𝔄               , mul_zero, add_zero, zero_add, 𝔁            ,
        neg_zero, 𝔇              , 𝓻                   , term, 𝔒            , sub_zero]
      ring
    | succ N ih =>
      have hIcc : 𝒪          (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ))
            (𝒪          (-(N : ℤ)) (N : ℤ))) := by
        ext j; simp only [𝒰             , 𝓁                ]; omega
      have hmem1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ))
          (𝒪          (-(N : ℤ)) (N : ℤ)) := by
        simp only [𝓁                , 𝒰             ]; omega
      have hmem2 : (-((N + 1 : ℕ) : ℤ)) ∉ 𝒪          (-(N : ℤ)) (N : ℤ) := by
        simp only [𝒰             ]; omega
      rw [hIcc, 𝓀                 hmem1, 𝓀                 hmem2, 𝒳                    ,
        𝒳                    ]
      have hsub : (1 / 2 : ℝ) * (∑ m ∈ 𝒥            N,
            𝒢        ((x + ((m + 1 : ℕ) : ℝ)) * Real.pi / 3) / (2 * x - ((m + 1 : ℕ) : ℝ)) +
            𝒢        ((x + ((N + 1 : ℕ) : ℝ)) * Real.pi / 3) / (2 * x - ((N + 1 : ℕ) : ℝ))) +
          (1 / 2 : ℝ) * (∑ m ∈ 𝒥            N,
            𝒢        ((x - ((m + 1 : ℕ) : ℝ)) * Real.pi / 3) / (((m + 1 : ℕ) : ℝ) + 2 * x) +
            𝒢        ((x - ((N + 1 : ℕ) : ℝ)) * Real.pi / 3) / (((N + 1 : ℕ) : ℝ) + 2 * x)) +
          𝒢        (Real.pi * x / 3) / (4 * x) =
          ((1 / 2 : ℝ) * ∑ m ∈ 𝒥            N,
            𝒢        ((x + ((m + 1 : ℕ) : ℝ)) * Real.pi / 3) / (2 * x - ((m + 1 : ℕ) : ℝ)) +
          (1 / 2 : ℝ) * ∑ m ∈ 𝒥            N,
            𝒢        ((x - ((m + 1 : ℕ) : ℝ)) * Real.pi / 3) / (((m + 1 : ℕ) : ℝ) + 2 * x) +
          𝒢        (Real.pi * x / 3) / (4 * x)) +
          (1 / 2 : ℝ) * (𝒢        ((x + ((N + 1 : ℕ) : ℝ)) * Real.pi / 3) /
            (2 * x - ((N + 1 : ℕ) : ℝ)) +
            𝒢        ((x - ((N + 1 : ℕ) : ℝ)) * Real.pi / 3) / (((N + 1 : ℕ) : ℝ) + 2 * x)) := by
        ring
      rw [hsub, ih]
      dsimp only [term]
      simp only [𝔅           , 𝓴               , sub_neg_eq_add]
      ring
  -- Evaluate subsequence `N = 6 * M` by grouping mod 6
  have hsubseq := hsym.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
    Tendsto (fun M : ℕ => 6 * M) atTop atTop)
  have hmod6 : Tendsto (fun M : ℕ =>
      (1 / 2 : ℝ) * ∑ r ∈ 𝒥            6,
        𝒢        ((x - (r : ℝ)) * Real.pi / 3) *
          ((1 / 6 : ℝ) * ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ),
            (1 : ℝ) / ((2 * x + (r : ℝ)) / 6 + (j : ℝ))))
      atTop (𝓝 (Real.pi / (4 * 𝒜        (Real.pi * x)))) := by
    have hsum_t : Tendsto (fun M : ℕ =>
        (1 / 2 : ℝ) * ∑ r ∈ 𝒥            6,
          𝒢        ((x - (r : ℝ)) * Real.pi / 3) *
            ((1 / 6 : ℝ) * ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ),
              (1 : ℝ) / ((2 * x + (r : ℝ)) / 6 + (j : ℝ))))
        atTop (𝓝 ((1 / 2 : ℝ) * ∑ r ∈ 𝒥            6,
          𝒢        ((x - (r : ℝ)) * Real.pi / 3) *
            ((1 / 6 : ℝ) * (Real.pi * 𝒯        (Real.pi * ((2 * x + (r : ℝ)) / 6)))))) := by
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro r hr
      have hr6 : r < 6 := 𝒴.mp                hr
      have hz0 : 0 < (2 * x + (r : ℝ)) / 6 := by positivity
      have hz1 : (2 * x + (r : ℝ)) / 6 < 1 := by
        have : (r : ℝ) ≤ 5 := by exact_mod_cast (by omega : r ≤ 5)
        linarith
      exact ((tendsto_sum_cot_partial_frac hz0 hz1).const_mul (1 / 6)).const_mul _
    have hval : (1 / 2 : ℝ) * ∑ r ∈ 𝒥            6,
          𝒢        ((x - (r : ℝ)) * Real.pi / 3) *
            ((1 / 6 : ℝ) * (Real.pi * 𝒯        (Real.pi * ((2 * x + (r : ℝ)) / 6)))) =
        Real.pi / (4 * 𝒜        (Real.pi * x)) := by
      have hfactor : ∑ r ∈ 𝒥            6,
          𝒢        ((x - (r : ℝ)) * Real.pi / 3) *
            ((1 / 6 : ℝ) * (Real.pi * 𝒯        (Real.pi * ((2 * x + (r : ℝ)) / 6)))) =
          (Real.pi / 6) * ∑ r ∈ 𝒥            6,
            𝒢        (Real.pi * x / 3 - (r : ℝ) * Real.pi / 3) *
              𝒯        (Real.pi * x / 3 + (r : ℝ) * Real.pi / 6) := by
        rw [𝒷             ]
        apply 𝒵                rfl
        intro r _
        have e1 : (x - (r : ℝ)) * Real.pi / 3 = Real.pi * x / 3 - (r : ℝ) * Real.pi / 3 := by ring
        have e2 : Real.pi * ((2 * x + (r : ℝ)) / 6) = Real.pi * x / 3 + (r : ℝ) * Real.pi / 6 := by
          ring
        rw [e1, e2]; ring
      rw [hfactor, trig_six_term_sum (by positivity) (by nlinarith [𝒬          ])]
      rw [show 3 * (Real.pi * x / 3) = Real.pi * x by ring]
      ring
    exact hval ▸ hsum_t
  -- Show difference between `∑_{m=-6M}^{6M+5} term m` and `∑_{m=-6M}^{6M} term m` goes to `0`
  have hblock : ∀ M : ℕ,
      ∑ r ∈ 𝒥            6,
        𝒢        ((x - (r : ℝ)) * Real.pi / 3) *
          ((1 / 6 : ℝ) * ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ),
            (1 : ℝ) / ((2 * x + (r : ℝ)) / 6 + (j : ℝ))) =
      ∑ m ∈ 𝒪          (-(6 * (M : ℤ))) (6 * (M : ℤ) + 5), term m := by
    intro M
    have hinner : ∀ r ∈ 𝒥            6,
        𝒢        ((x - (r : ℝ)) * Real.pi / 3) *
          ((1 / 6 : ℝ) * ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ),
            (1 : ℝ) / ((2 * x + (r : ℝ)) / 6 + (j : ℝ))) =
        ∑ j ∈ 𝒪          (-(M : ℤ)) (M : ℤ), term (6 * j + (r : ℤ)) := by
      intro r _
      rw [𝒷             , 𝒷             ]
      apply 𝒵                rfl
      intro j _
      dsimp only [term]
      have hcos : 𝒢        ((x - ((6 * j + (r : ℤ) : ℤ) : ℝ)) * Real.pi / 3) =
          𝒢        ((x - (r : ℝ)) * Real.pi / 3) := by
        have harg : (x - ((6 * j + (r : ℤ) : ℤ) : ℝ)) * Real.pi / 3 =
            (x - (r : ℝ)) * Real.pi / 3 + ((-j : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [harg, 𝕾                          ]
      rw [hcos]
      push_cast
      have hden : 2 * x + (6 * (j : ℝ) + (r : ℝ)) = 6 * ((2 * x + (r : ℝ)) / 6 + (j : ℝ)) := by
        ring
      rw [hden, div_mul_eq_div_div_swap]
      ring
    rw [𝒵                rfl hinner, ← 𝕠                  ]
    refine 𝕥              (fun (p : ℕ × ℤ) _ => 6 * p.2 + (p.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro ⟨r, j⟩ hp
      simp only [𝓫                 , 𝒴               , 𝒰             ] at hp ⊢
      omega
    · intro ⟨r1, j1⟩ hp1 ⟨r2, j2⟩ hp2 heq
      simp only [𝓫                 , 𝒴               , 𝒰             ] at hp1 hp2
      have : j1 = j2 ∧ r1 = r2 := by omega
      exact Prod.ext this.2 this.1
    · intro m hm
      simp only [𝒰             ] at hm
      refine ⟨((m % 6).toNat, m / 6), ?_, ?_⟩
      · simp only [𝓫                 , 𝒴               , 𝒰             ]
        omega
      · have hmod : 0 ≤ m % 6 := Int.emod_nonneg m (by norm_num)
        have hdiv := Int.mul_ediv_add_emod m 6
        omega
    · intro _ _; rfl
  have hdiff_zero : Tendsto (fun M : ℕ =>
      (1 / 2 : ℝ) * ∑ m ∈ 𝒪          (6 * (M : ℤ) + 1) (6 * (M : ℤ) + 5), term m)
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun M : ℕ => (5 / 2 : ℝ) / (6 * (M : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => 6 * (M : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (5 / 2 : ℝ)
    refine squeeze_zero_norm ?_ hbd
    intro M
    rw [𝒩               , abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum_le : |∑ m ∈ 𝒪          (6 * (M : ℤ) + 1) (6 * (M : ℤ) + 5), term m| ≤
        ∑ m ∈ 𝒪          (6 * (M : ℤ) + 1) (6 * (M : ℤ) + 5), (1 : ℝ) / (6 * (M : ℝ) + 1) := by
      refine le_trans (𝔍                         _ _) (𝔂                 fun m hm => ?_)
      simp only [𝒰             ] at hm
      dsimp only [term]
      have hm1 : 6 * (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hpos : 0 < 2 * x + (m : ℝ) := by linarith
      rw [abs_div, abs_of_pos hpos]
      exact div_le_div₀ zero_le_one (𝓪                   _) (by positivity) (by linarith)
    have hcard : (𝒪          (6 * (M : ℤ) + 1) (6 * (M : ℤ) + 5)).card = 5 := by
      rw [Int.card_Icc]; omega
    rw [𝕤               , hcard, nsmul_eq_mul] at hsum_le
    norm_num at hsum_le
    have h52 : (5 / 2 : ℝ) / (6 * (M : ℝ) + 1) = (1 / 2 : ℝ) * (5 * (6 * (M : ℝ) + 1)⁻¹) := by ring
    linarith
  have hmod6_eq : Tendsto (fun M : ℕ =>
      (1 / 2 : ℝ) * ∑ m ∈ 𝒪          (-((6 * M : ℕ) : ℤ)) ((6 * M : ℕ) : ℤ), term m)
      atTop (𝓝 (Real.pi / (4 * 𝒜        (Real.pi * x)))) := by
    have hsub := hmod6.sub hdiff_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun M => ?_
    rw [hblock M]
    have hsplit : 𝒪          (-(6 * (M : ℤ))) (6 * (M : ℤ) + 5) =
        𝒪          (-((6 * M : ℕ) : ℤ)) ((6 * M : ℕ) : ℤ) ∪
          𝒪          (6 * (M : ℤ) + 1) (6 * (M : ℤ) + 5) := by
      ext m; simp only [𝒰             , 𝕧               ]; push_cast; omega
    have hdisj : Disjoint (𝒪          (-((6 * M : ℕ) : ℤ)) ((6 * M : ℕ) : ℤ))
        (𝒪          (6 * (M : ℤ) + 1) (6 * (M : ℤ) + 5)) := by
      rw [𝕨                   ]
      intro m hm1 hm2
      simp only [𝒰             ] at hm1 hm2
      push_cast at hm1
      omega
    rw [hsplit, 𝕝                hdisj]
    ring
  have hEq := tendsto_nhds_unique hsubseq hmod6_eq
  linarith

lemma x_pow_four_mul_S_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 4) :
    x ^ 4 * (∑' k : ℕ, rTerm (k + 1) x) =
      Real.pi * x / (4 * 𝒜        (Real.pi * x)) - 1 + 3 / 4 * 𝒢        (Real.pi * x / 3) := by
  have h1 := x_cubed_mul_S_eq_ibp hx0 hx1
  rw [eval_J_integral hx0 hx1] at h1
  have hmul := congrArg (fun w => x * w) h1
  have hxne : x ≠ 0 := ne_of_gt hx0
  calc x ^ 4 * (∑' k : ℕ, rTerm (k + 1) x)
      = x * (x ^ 3 * (∑' k : ℕ, rTerm (k + 1) x)) := by ring
    _ = x * (-(1 - 𝒢        (Real.pi * x / 3)) / x +
          (Real.pi / (4 * 𝒜        (Real.pi * x)) - 𝒢        (Real.pi * x / 3) / (4 * x))) := hmul
    _ = Real.pi * x / (4 * 𝒜        (Real.pi * x)) - 1 + 3 / 4 * 𝒢        (Real.pi * x / 3) := by
        field_simp [hxne]
        ring

/-! ### Section 5: Trig collapse to the zeta power series & power-series machinery -/

/-- Power-series coefficient of `F(x) = ∑_{k≥1} g(k, x)` at `x^m`. -/
noncomputable def targetCoeff (m : ℕ) : ℝ :=
  if m % 2 = 0 then
    let n := m / 2 + 2
    ((n : ℝ) - 7 / 4 + 1 / (4 : ℝ) ^ (n - 1) - 1 / (4 * (9 : ℝ) ^ (n - 1))) * zetaReal (2 * n)
  else 0

lemma hasSum_even_iff {f : ℕ → ℝ} {L : ℝ} (hodd : ∀ m : ℕ, m % 2 ≠ 0 → f m = 0) :
    HasSum f L ↔ HasSum (fun j : ℕ => f (2 * j)) L := by
  have hinj : 𝔖                  (fun j : ℕ => 2 * j) := fun a b h => by dsimp only at h; omega
  have hsupp : ∀ m ∉ Set.range (fun j : ℕ => 2 * j), f m = 0 := by
    intro m hm
    apply hodd m
    intro hev
    apply hm
    exact ⟨m / 2, by dsimp only; omega⟩
  exact (hinj.hasSum_iff hsupp).symm

lemma hasFPowerSeriesOnBall_ofScalars {f : ℝ → ℝ} {c : ℕ → ℝ} {r : NNReal}
    (hr : 0 < (r : ℝ)) {C : ℝ} (hbd : ∀ m : ℕ, |c m| * (r : ℝ) ^ m ≤ C)
    (hsum : ∀ y : ℝ, |y| < (r : ℝ) → HasSum (fun m : ℕ => c m * y ^ m) (f y)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 (r : ENNReal) := by
  have hnorm : ∀ m : ℕ, ‖FormalMultilinearSeries.ofScalars ℝ c m‖ ≤ |c m| := by
    intro m
    refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v => ?_
    simp only [FormalMultilinearSeries.ofScalars, 𝒩               ]
    change |c m * (List.ofFn v).prod| ≤ |c m| * ∏ x : Fin m, |v x|
    rw [abs_mul, List.ofFn_eq_map, ← Fin.prod_univ_def, 𝕩              ]
  have hrad : (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ C
    intro m
    calc ‖FormalMultilinearSeries.ofScalars ℝ c m‖ * (r : ℝ) ^ m
        ≤ |c m| * (r : ℝ) ^ m := mul_le_mul_of_nonneg_right (hnorm m) (by positivity)
      _ ≤ C := hbd m
  refine HasFPowerSeriesOnBall.mk hrad (by exact_mod_cast hr) ?_
  intro y hy
  rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at hy
  have hy_abs : |y| < (r : ℝ) := by
    rw [← 𝒩               , ← coe_nnnorm]
    exact_mod_cast hy
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum y hy_abs

lemma iteratedDeriv_eq_factorial_mul_of_hasFPowerSeriesOnBall {f : ℝ → ℝ} {c : ℕ → ℝ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r)
    (m : ℕ) :
    iteratedDeriv m f 0 = (m.factorial : ℝ) * c m := by
  have hA : AnalyticAt ℝ f 0 := ⟨_, hf.hasFPowerSeriesAt⟩
  have hEq := hA.hasFPowerSeriesAt.eq_formalMultilinearSeries hf.hasFPowerSeriesAt
  have hval := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p m (fun _ => (1 : ℝ))) hEq
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hval
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac] at hval
  linarith

lemma trig_collapse_F {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 4) :
    (Real.pi ^ 2 * x ^ 2 / (4 * 𝒜        (Real.pi * x) ^ 2) -
        Real.pi * x * 𝒯        (Real.pi * x) / 4) +
      (-7 / 4) * ((1 - Real.pi * x * 𝒯        (Real.pi * x)) / 2) +
      4 * ((1 - Real.pi * (x / 2) * 𝒯        (Real.pi * (x / 2))) / 2) +
      (-9 / 4) * ((1 - Real.pi * (x / 3) * 𝒯        (Real.pi * (x / 3))) / 2) =
    (Real.pi * x / 𝒜        (Real.pi * x)) *
      (Real.pi * x / (4 * 𝒜        (Real.pi * x)) - 1 + 3 / 4 * 𝒢        (Real.pi * x / 3)) := by
  have hs1 : 𝒜        (Real.pi * x) ≠ 0 :=
    ne_of_gt (𝒲                            (mul_pos 𝒬           hx0) (by nlinarith [𝒬          ]))
  have hs2 : 𝒜        (Real.pi * (x / 2)) ≠ 0 :=
    ne_of_gt (𝒲                            (by positivity) (by nlinarith [𝒬          ]))
  have hs3 : 𝒜        (Real.pi * (x / 3)) ≠ 0 :=
    ne_of_gt (𝒲                            (by positivity) (by nlinarith [𝒬          ]))
  have h2 : 𝒜        (Real.pi * x) * 𝒯        (Real.pi * (x / 2)) = 1 + 𝒢        (Real.pi * x) := by
    rw [𝒹                      , show Real.pi * x = 2 * (Real.pi * (x / 2)) by ring,
      𝓠               , 𝔦               ]
    set θ2 := Real.pi * (x / 2)
    field_simp [hs2]
    ring
  have h3 : 𝒜        (Real.pi * x) * 𝒯        (Real.pi * (x / 3)) =
      𝒢        (Real.pi * x) + 2 * 𝒢        (Real.pi * x / 3) := by
    rw [𝒹                      , show Real.pi * x = 3 * (Real.pi * (x / 3)) by ring,
      𝓭                 , 𝕸                 , show Real.pi * (x / 3) = Real.pi * x / 3 by ring]
    have hs3' : 𝒜        (Real.pi * x / 3) ≠ 0 := by
      simpa [show Real.pi * (x / 3) = Real.pi * x / 3 by ring] using hs3
    have hsc := 𝓏                      (Real.pi * x / 3)
    set θ3 := Real.pi * x / 3
    field_simp [hs3']
    linear_combination -4 * 𝒢        θ3 * hsc
  have h1 : 𝒜        (Real.pi * x) * 𝒯        (Real.pi * x) = 𝒢        (Real.pi * x) := by
    rw [𝒹                      ]
    field_simp [hs1]
  have hmul : 𝒜        (Real.pi * x) *
      ((Real.pi ^ 2 * x ^ 2 / (4 * 𝒜        (Real.pi * x) ^ 2) -
          Real.pi * x * 𝒯        (Real.pi * x) / 4) +
        (-7 / 4) * ((1 - Real.pi * x * 𝒯        (Real.pi * x)) / 2) +
        4 * ((1 - Real.pi * (x / 2) * 𝒯        (Real.pi * (x / 2))) / 2) +
        (-9 / 4) * ((1 - Real.pi * (x / 3) * 𝒯        (Real.pi * (x / 3))) / 2)) =
      𝒜        (Real.pi * x) *
        ((Real.pi * x / 𝒜        (Real.pi * x)) *
          (Real.pi * x / (4 * 𝒜        (Real.pi * x)) - 1 +
            3 / 4 * 𝒢        (Real.pi * x / 3))) := by
    have hsq : 𝒜        (Real.pi * x) * (Real.pi ^ 2 * x ^ 2 / (4 * 𝒜        (Real.pi * x) ^ 2)) =
        Real.pi ^ 2 * x ^ 2 / (4 * 𝒜        (Real.pi * x)) := by field_simp [hs1]
    have hrhs_s : 𝒜        (Real.pi * x) *
        ((Real.pi * x / 𝒜        (Real.pi * x)) *
          (Real.pi * x / (4 * 𝒜        (Real.pi * x)) - 1 + 3 / 4 * 𝒢        (Real.pi * x / 3))) =
        Real.pi ^ 2 * x ^ 2 / (4 * 𝒜        (Real.pi * x)) -
          Real.pi * x + 3 / 4 * Real.pi * x * 𝒢        (Real.pi * x / 3) := by
      field_simp [hs1]
    rw [hrhs_s]
    linear_combination
      hsq + (5 / 8 * Real.pi * x) * h1 + (-Real.pi * x) * h2 + (3 / 8 * Real.pi * x) * h3
  exact mul_left_cancel₀ hs1 hmul

lemma hasSum_targetCoeff_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 4) :
    HasSum (fun m : ℕ => targetCoeff m * x ^ m) (sincInv x * ∑' k : ℕ, rTerm (k + 1) x) := by
  have H0 := hasSum_zeta_gf_deriv hx0 (by linarith)
  have H1 := (hasSum_zeta_gf hx0 (by linarith)).mul_left (-7 / 4 : ℝ)
  have H2 := (hasSum_zeta_gf (z := x / 2) (by linarith) (by linarith)).mul_left (4 : ℝ)
  have H3 := (hasSum_zeta_gf (z := x / 3) (by linarith) (by linarith)).mul_left (-9 / 4 : ℝ)
  have Hsum := ((H0.add H1).add H2).add H3
  rw [trig_collapse_F hx0 hx1, ← x_pow_four_mul_S_eq hx0 hx1] at Hsum
  have hterm : ∀ j : ℕ,
      (((j + 1 : ℕ) : ℝ) * zetaReal (2 * (j + 1)) * x ^ (2 * (j + 1)) +
        (-7 / 4) * (zetaReal (2 * (j + 1)) * x ^ (2 * (j + 1))) +
        4 * (zetaReal (2 * (j + 1)) * (x / 2) ^ (2 * (j + 1))) +
        (-9 / 4) * (zetaReal (2 * (j + 1)) * (x / 3) ^ (2 * (j + 1)))) =
      (((j + 1 : ℕ) : ℝ) - 7 / 4 + 1 / (4 : ℝ) ^ j - 1 / (4 * (9 : ℝ) ^ j)) *
        zetaReal (2 * (j + 1)) * x ^ (2 * (j + 1)) := by
    intro j
    have h2pow : (x / 2) ^ (2 * (j + 1)) = x ^ (2 * (j + 1)) / (4 * (4 : ℝ) ^ j) := by
      rw [div_pow, show (2 : ℝ) ^ (2 * (j + 1)) = 4 * (4 : ℝ) ^ j by
        rw [pow_mul]; norm_num; rw [pow_succ']]
    have h3pow : (x / 3) ^ (2 * (j + 1)) = x ^ (2 * (j + 1)) / (9 * (9 : ℝ) ^ j) := by
      rw [div_pow, show (3 : ℝ) ^ (2 * (j + 1)) = 9 * (9 : ℝ) ^ j by
        rw [pow_mul]; norm_num; rw [pow_succ']]
    rw [h2pow, h3pow]
    have h4ne : (4 : ℝ) ^ j ≠ 0 := by positivity
    have h9ne : (9 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [h4ne, h9ne]
    ring
  have Hsum' := Hsum.congr_fun (fun j => (hterm j).symm)
  have Hshift : HasSum (fun j : ℕ =>
      (((j + 2 : ℕ) : ℝ) - 7 / 4 + 1 / (4 : ℝ) ^ (j + 1) - 1 / (4 * (9 : ℝ) ^ (j + 1))) *
        zetaReal (2 * (j + 2)) * x ^ (2 * (j + 2)))
      ((Real.pi * x / 𝒜        (Real.pi * x)) * (x ^ 4 * ∑' k : ℕ, rTerm (k + 1) x)) := by
    rw [← hasSum_nat_add_iff' 1] at Hsum'
    have hsub0 : (Real.pi * x / 𝒜        (Real.pi * x)) * (x ^ 4 * ∑' k : ℕ, rTerm (k + 1) x) -
        ∑ i ∈ 𝒥            1, ((((i + 1 : ℕ) : ℝ) - 7 / 4 + 1 / (4 : ℝ) ^ i -
          1 / (4 * (9 : ℝ) ^ i)) * zetaReal (2 * (i + 1)) * x ^ (2 * (i + 1))) =
        (Real.pi * x / 𝒜        (Real.pi * x)) * (x ^ 4 * ∑' k : ℕ, rTerm (k + 1) x) := by
      rw [𝕞                   ]; norm_num
    rw [hsub0] at Hsum'
    exact Hsum'
  have Hdiv := Hshift.mul_left ((x ^ 4)⁻¹)
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hx4ne : x ^ 4 ≠ 0 := by positivity
  have hrhs : (x ^ 4)⁻¹ * ((Real.pi * x / 𝒜        (Real.pi * x)) *
      (x ^ 4 * ∑' k : ℕ, rTerm (k + 1) x)) = sincInv x * ∑' k : ℕ, rTerm (k + 1) x := by
    rw [sincInv, if_neg hxne]
    field_simp [hx4ne]
  rw [hrhs] at Hdiv
  have Heven : HasSum (fun j : ℕ => targetCoeff (2 * j) * x ^ (2 * j))
      (sincInv x * ∑' k : ℕ, rTerm (k + 1) x) := by
    refine Hdiv.congr_fun fun j => ?_
    dsimp only [targetCoeff]
    have hmod : (2 * j) % 2 = 0 := by omega
    have hdiv2 : (2 * j) / 2 + 2 = j + 2 := by omega
    rw [if_pos hmod, hdiv2, show j + 2 - 1 = j + 1 by omega]
    have hpow : x ^ (2 * (j + 2)) = x ^ 4 * x ^ (2 * j) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hx4ne]
  exact (hasSum_even_iff (fun m hm => by simp [targetCoeff, hm])).mpr Heven

/-! ### Section 6: Analyticity of `sincInv`, power series for `rTerm`, Leibniz rule, main -/

/-- The normalized sinc function `sin(π x) / (π x)` with value `1` at `0`. -/
noncomputable def sincFn (x : ℝ) : ℝ :=
  if x = 0 then 1 else 𝒜        (Real.pi * x) / (Real.pi * x)

/-- Power-series coefficients of `sincFn`. -/
noncomputable def sincCoeff (m : ℕ) : ℝ :=
  if m % 2 = 0 then (-1 : ℝ) ^ (m / 2) * Real.pi ^ m / ((m + 1).factorial : ℝ) else 0

lemma analyticAt_sincInv : AnalyticAt ℝ sincInv 0 := by
  have hsum_sin : ∀ t : ℝ,
      HasSum (fun n : ℕ => (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
        (𝒜        t) := by
    intro t
    have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (Complex.I * (t : ℂ))
    have him := hexp.map 𝓂             𝓂.continuous            
    have hrhs : 𝓂             (NormedSpace.exp (Complex.I * (t : ℂ))) = 𝒜        t := by
      rw [← Complex.exp_eq_exp_ℂ, show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
        𝓈                , ← 𝓆                 , ← 𝓅                 ]
      simp only [𝓋                  , 𝓩             , 𝓖             , 𝒻                ,
        𝓇                , 𝓦           , 𝓧           , mul_zero, mul_one, add_zero, zero_add]
    rw [hrhs] at him
    have hterm_im : ∀ m : ℕ,
        𝓂             ((Complex.I * (t : ℂ)) ^ m / (m.factorial : ℂ)) =
        if m % 2 = 1 then (-1 : ℝ) ^ (m / 2) * t ^ m / (m.factorial : ℝ) else 0 := by
      intro m
      simp only [𝓋                  , mul_pow, ← 𝕕                 ]
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        have hmod : ¬ (k + k) % 2 = 1 := by omega
        rw [if_neg hmod, show k + k = 2 * k by omega, pow_mul, 𝓿           ]
        have hreal : ((-1 : ℂ) ^ k * ((t ^ (2 * k) : ℝ) : ℂ)) / ((2 * k).factorial : ℂ) =
            ((((-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hreal, 𝓇                ]
      · subst hk
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        rw [if_pos hmod, hdiv, pow_succ, pow_mul, 𝓿           ]
        have hval : (((-1 : ℂ) ^ k * Complex.I) * ((t ^ (2 * k + 1) : ℝ) : ℂ)) /
              ((2 * k + 1).factorial : ℂ) =
            ((((-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) : ℝ) : ℂ) *
              Complex.I := by
          push_cast; ring
        rw [hval]
        simp only [𝓖             , 𝒻                , 𝓇                , 𝓦           , 𝓧           ,
          mul_one, zero_mul, add_zero]
    have him' := him.congr_fun (fun m => (hterm_im m).symm)
    have hinj : 𝔖                  (fun n : ℕ => 2 * n + 1) :=
      fun a b h => by dsimp only at h; omega
    have hodd := (hinj.hasSum_iff (fun m hm => by
      have hmod : ¬ m % 2 = 1 := by
        intro h1; apply hm; exact ⟨m / 2, by dsimp only; omega⟩
      rw [if_neg hmod])).mpr him'
    refine hodd.congr_fun fun n => ?_
    dsimp only [𝔓                  ]
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [if_pos hmod, hdiv]
  have hsum_sinc : ∀ y : ℝ, HasSum (fun m : ℕ => sincCoeff m * y ^ m) (sincFn y) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [sincFn, if_pos rfl]
      have h := hasSum_single (0 : ℕ) (f := fun m : ℕ => sincCoeff m * (0 : ℝ) ^ m)
        (fun m hm => by rw [zero_pow hm, mul_zero])
      simpa [sincCoeff] using h
    · rw [sincFn, if_neg hy]
      have hs := (hsum_sin (Real.pi * y)).mul_left ((Real.pi * y)⁻¹)
      have hpy : Real.pi * y ≠ 0 := mul_ne_zero Real.pi_ne_zero hy
      have hrhs : (Real.pi * y)⁻¹ * 𝒜        (Real.pi * y) =
          𝒜        (Real.pi * y) / (Real.pi * y) := by ring
      rw [hrhs] at hs
      have heven : HasSum (fun n : ℕ => sincCoeff (2 * n) * y ^ (2 * n))
          (𝒜        (Real.pi * y) / (Real.pi * y)) := by
        refine hs.congr_fun fun n => ?_
        dsimp only [sincCoeff]
        have hmod : (2 * n) % 2 = 0 := by omega
        have hdiv : (2 * n) / 2 = n := by omega
        rw [if_pos hmod, hdiv, pow_succ, mul_pow]
        field_simp [hpy]
      exact (hasSum_even_iff (fun m hm => by simp [sincCoeff, hm])).mpr heven
  have hbd : ∀ m : ℕ, |sincCoeff m| * (1 : ℝ) ^ m ≤ 𝕶        Real.pi := by
    intro m
    rw [one_pow, mul_one]
    dsimp only [sincCoeff]
    split_ifs with h
    · rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ m),
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))]
      have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ m)
      have h1 : Real.pi ^ m / ((m + 1).factorial : ℝ) ≤ Real.pi ^ m / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_le
      exact le_trans h1 (𝕳                             Real.pi (le_of_lt 𝒬          ) m)
    · rw [abs_zero]; positivity
  have hfps : HasFPowerSeriesOnBall sincFn (FormalMultilinearSeries.ofScalars ℝ sincCoeff) 0
      ((1 : NNReal) : ENNReal) :=
    hasFPowerSeriesOnBall_ofScalars (r := 1) (by norm_num) hbd (fun y _ => hsum_sinc y)
  have hA : AnalyticAt ℝ sincFn 0 := ⟨_, hfps.hasFPowerSeriesAt⟩
  have h0 : sincFn 0 ≠ 0 := by simp [sincFn]
  have hinv_eq : sincInv = (sincFn)⁻¹ := by
    funext x
    by_cases hx : x = 0
    · simp [sincInv, sincFn, hx]
    · simp [sincInv, sincFn, hx]
  rw [hinv_eq]
  exact hA.inv h0

/-- Polynomial `polyTerm k = (1 / (2k)!) * ∏_{j=1}^{k-1} (j^2 - X^2)`. -/
noncomputable def polyTerm (k : ℕ) : Polynomial ℝ :=
  𝓌            (1 / ((2 * k).factorial : ℝ)) *
    ∏ j ∈ 𝔰          1 k, (𝓌            ((j : ℝ) ^ 2) - 𝓜            ^ 2)

lemma polyTerm_eval (k : ℕ) (x : ℝ) : (polyTerm k).eval x = cTerm k x := by
  unfold polyTerm cTerm prodTerm
  simp only [𝕀                  , 𝕃                , 𝔹                   , 𝔷                  ,
    𝔾                  , 𝕂                ]
  ring

lemma polyTerm_natDegree_le {k : ℕ} (hk : 1 ≤ k) : (polyTerm k).natDegree ≤ 2 * k := by
  induction k, hk using 𝓳                with
  | base =>
    simp [polyTerm]
  | succ k hk ih =>
    have hstep : polyTerm (k + 1) =
        𝓌            (1 / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) *
          (polyTerm k * (𝓌            ((k : ℝ) ^ 2) - 𝓜            ^ 2)) := by
      unfold polyTerm
      rw [𝓉                        hk]
      have hfac : ((2 * (k + 1)).factorial : ℝ) =
          ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, 𝒾                 , 𝒾                 ]
        push_cast; ring
      rw [hfac, show (1 : ℝ) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) *
          ((2 * k).factorial : ℝ)) =
          (1 / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) *
            (1 / ((2 * k).factorial : ℝ)) by ring, map_mul]
      ring
    rw [hstep]
    have h1 := 𝔶                            
      (1 / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)))
      (polyTerm k * (𝓌            ((k : ℝ) ^ 2) - 𝓜            ^ 2))
    have h2 := 𝔵                           (p := polyTerm k)
      (q := 𝓌            ((k : ℝ) ^ 2) - 𝓜            ^ 2)
    have h3 : (𝓌            ((k : ℝ) ^ 2) - 𝓜            ^ 2).natDegree ≤ 2 := by
      refine le_trans (𝔴                           _ _) (max_le ?_ ?_)
      · simp
      · simp
    omega

lemma polyTerm_coeff_majorant {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ 𝒥            (2 * k + 1), |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i ≤
      (1 / 2 : ℝ) ^ (k - 1) := by
  induction k, hk using 𝓳                with
  | base =>
    simp only [polyTerm, 𝔣              , 𝔟                , mul_one,
      𝒳                    , 𝓵                    , zero_add, 𝕌                      ,
      𝔀                             (by omega : 1 ≠ 0),
      𝔀                             (by omega : 2 ≠ 0)]
    norm_num
  | succ k hk ih =>
    have hstep : polyTerm (k + 1) =
        𝓌            (1 / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) *
          (polyTerm k * (𝓌            ((k : ℝ) ^ 2) - 𝓜            ^ 2)) := by
      unfold polyTerm
      rw [𝓉                        hk]
      have hfac : ((2 * (k + 1)).factorial : ℝ) =
          ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, 𝒾                 , 𝒾                 ]
        push_cast; ring
      rw [hfac, show (1 : ℝ) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) *
          ((2 * k).factorial : ℝ)) =
          (1 / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) *
            (1 / ((2 * k).factorial : ℝ)) by ring, map_mul]
      ring
    set c : ℝ := 1 / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))
    have hc_pos : 0 < c := by positivity
    have hdeg := polyTerm_natDegree_le hk
    have hcoeff : ∀ i : ℕ,
        |(polyTerm (k + 1)).coeff i| * (1 / 2 : ℝ) ^ i ≤
        c * ((k : ℝ) ^ 2 * |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i +
          (if 2 ≤ i then (1 / 4 : ℝ) * |(polyTerm k).coeff (i - 2)| * (1 / 2 : ℝ) ^ (i - 2)
            else 0)) := by
      intro i
      rw [hstep, 𝕍                     , mul_sub, 𝕄                   , 𝕊                     ,
        𝕆                          , abs_mul, abs_of_pos hc_pos]
      have htri : |(polyTerm k).coeff i * (k : ℝ) ^ 2 -
            if 2 ≤ i then (polyTerm k).coeff (i - 2) else 0| * (1 / 2 : ℝ) ^ i ≤
          (k : ℝ) ^ 2 * |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i +
            (if 2 ≤ i then (1 / 4 : ℝ) * |(polyTerm k).coeff (i - 2)| * (1 / 2 : ℝ) ^ (i - 2)
              else 0) := by
        have hs := abs_sub ((polyTerm k).coeff i * (k : ℝ) ^ 2)
          (if 2 ≤ i then (polyTerm k).coeff (i - 2) else 0)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ))] at hs
        have h1 := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i)
        rw [add_mul] at h1
        have h2 : |if 2 ≤ i then (polyTerm k).coeff (i - 2) else 0| * (1 / 2 : ℝ) ^ i =
            if 2 ≤ i then (1 / 4 : ℝ) * |(polyTerm k).coeff (i - 2)| * (1 / 2 : ℝ) ^ (i - 2)
            else 0 := by
          split_ifs with hi
          · rw [show i = (i - 2) + 2 by omega, pow_add]
            norm_num
            ring
          · simp
        rw [h2] at h1
        linarith
      calc c * |(polyTerm k).coeff i * (k : ℝ) ^ 2 -
              if 2 ≤ i then (polyTerm k).coeff (i - 2) else 0| * (1 / 2 : ℝ) ^ i
          = c * (|(polyTerm k).coeff i * (k : ℝ) ^ 2 -
              if 2 ≤ i then (polyTerm k).coeff (i - 2) else 0| * (1 / 2 : ℝ) ^ i) := by ring
        _ ≤ c * _ := mul_le_mul_of_nonneg_left htri (le_of_lt hc_pos)
    have hsum1 : ∑ i ∈ 𝒥            (2 * (k + 1) + 1),
        (k : ℝ) ^ 2 * |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i =
        (k : ℝ) ^ 2 * ∑ i ∈ 𝒥            (2 * k + 1), |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i := by
      have hzero : ∀ i, 2 * k + 1 ≤ i → (polyTerm k).coeff i = 0 := fun i hi =>
        𝓎                                        (by omega)
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, 𝒳                    ,
        𝒳                    , hzero (2 * k + 1) (by omega), hzero (2 * k + 2) (by omega)]
      simp only [abs_zero, mul_zero, zero_mul, add_zero, 𝒷             ]
      apply 𝒵                rfl; intro i _; ring
    have hsum2 : ∑ i ∈ 𝒥            (2 * (k + 1) + 1),
        (if 2 ≤ i then (1 / 4 : ℝ) * |(polyTerm k).coeff (i - 2)| * (1 / 2 : ℝ) ^ (i - 2) else 0) =
        (1 / 4 : ℝ) * ∑ i ∈ 𝒥            (2 * k + 1), |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i := by
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, 𝕟                   ,
        𝒳                    , 𝒳                    , 𝓵                    ]
      simp only [zero_add, 𝔲.mpr          (by omega : 0 < 2), 𝔲.mpr          (by omega : 1 < 2),
        ↓reduceIte, add_zero, 𝒷             ]
      apply 𝒵                rfl
      intro i _
      rw [if_pos (by omega : 2 ≤ 2 + i), show 2 + i - 2 = i by omega]
      ring
    have hratio : c * ((k : ℝ) ^ 2 + 1 / 4) ≤ 1 / 2 := by
      dsimp only [c]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      nlinarith
    have hpow : (1 / 2 : ℝ) ^ (k + 1 - 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
    calc ∑ i ∈ 𝒥            (2 * (k + 1) + 1), |(polyTerm (k + 1)).coeff i| * (1 / 2 : ℝ) ^ i
        ≤ ∑ i ∈ 𝒥            (2 * (k + 1) + 1),
            c * ((k : ℝ) ^ 2 * |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i +
              (if 2 ≤ i then (1 / 4 : ℝ) * |(polyTerm k).coeff (i - 2)| * (1 / 2 : ℝ) ^ (i - 2)
                else 0)) := 𝔂                 fun i _ => hcoeff i
      _ = c * ((k : ℝ) ^ 2 + 1 / 4) *
            ∑ i ∈ 𝒥            (2 * k + 1), |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i := by
          rw [← 𝒷             , 𝕦                     , hsum1, hsum2]; ring
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) :=
          mul_le_mul hratio ih (𝕢                 fun _ _ => by positivity) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1 - 1) := hpow.symm

/-- Coefficients of `1 / (k^2 - x^2) = ∑_{j=0}^∞ qCoeff k j * x^j`. -/
noncomputable def qCoeff (k j : ℕ) : ℝ :=
  if j % 2 = 0 then 1 / ((k : ℝ) ^ (j + 2)) else 0

/-- Power-series coefficients of `rTerm k x = (polyTerm k).eval x / (k^2 - x^2)`. -/
noncomputable def betaCoeff (k m : ℕ) : ℝ :=
  ∑ i ∈ 𝒥            (m + 1), (polyTerm k).coeff i * qCoeff k (m - i)

lemma hasSum_qCoeff {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ => qCoeff k j * x ^ j) (1 / ((k : ℝ) ^ 2 - x ^ 2)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_nn : 0 ≤ x ^ 2 / (k : ℝ) ^ 2 := by positivity
  have hq_lt : x ^ 2 / (k : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have hxsq : x ^ 2 < 1 := by nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
    nlinarith
  have hgeom := (hasSum_geometric_of_lt_one hq_nn hq_lt).mul_left (1 / (k : ℝ) ^ 2)
  have hrhs : 1 / (k : ℝ) ^ 2 * (1 - x ^ 2 / (k : ℝ) ^ 2)⁻¹ = 1 / ((k : ℝ) ^ 2 - x ^ 2) := by
    have hkne : (k : ℝ) ≠ 0 := by positivity
    have hden : (k : ℝ) ^ 2 - x ^ 2 ≠ 0 := by
      have hxsq : x ^ 2 < 1 := by nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
      nlinarith
    field_simp [hkne, hden]
  rw [hrhs] at hgeom
  have heven : HasSum (fun d : ℕ => qCoeff k (2 * d) * x ^ (2 * d))
      (1 / ((k : ℝ) ^ 2 - x ^ 2)) := by
    refine hgeom.congr_fun fun d => ?_
    dsimp only [qCoeff]
    rw [if_pos (by omega : (2 * d) % 2 = 0), div_pow, ← pow_mul, ← pow_mul]
    have h1 : (k : ℝ) ^ (2 * d + 2) = (k : ℝ) ^ 2 * (k : ℝ) ^ (2 * d) := by
      rw [← pow_add]; congr 1; omega
    rw [h1]; ring
  exact (hasSum_even_iff (fun m hm => by simp [qCoeff, hm])).mpr heven

lemma hasSum_betaCoeff {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ => betaCoeff k m * x ^ m) (rTerm k x) := by
  have hdeg := polyTerm_natDegree_le hk
  have hshift : ∀ i ∈ 𝒥            (2 * k + 1),
      HasSum (fun m : ℕ => if i ≤ m then (polyTerm k).coeff i * qCoeff k (m - i) * x ^ m else 0)
        ((polyTerm k).coeff i * x ^ i * (1 / ((k : ℝ) ^ 2 - x ^ 2))) := by
    intro i _
    have hq := (hasSum_qCoeff hk hx).mul_left ((polyTerm k).coeff i * x ^ i)
    rw [← hasSum_nat_add_iff' i]
    have hzero : ∑ m ∈ 𝒥            i,
        (if i ≤ m then (polyTerm k).coeff i * qCoeff k (m - i) * x ^ m else 0) = 0 := by
      apply 𝔛                 
      intro m hm
      rw [if_neg (by have := 𝒴.mp                hm; omega)]
    rw [hzero, sub_zero]
    refine hq.congr_fun fun j => ?_
    rw [if_pos (by omega : i ≤ j + i), show j + i - i = j by omega, pow_add]
    ring
  have hfin := hasSum_sum hshift
  have hrhs : ∑ i ∈ 𝒥            (2 * k + 1),
      (polyTerm k).coeff i * x ^ i * (1 / ((k : ℝ) ^ 2 - x ^ 2)) = rTerm k x := by
    rw [← 𝓸             ]
    have heval : ∑ i ∈ 𝒥            (2 * k + 1), (polyTerm k).coeff i * x ^ i =
        (polyTerm k).eval x := by
      rw [𝕁                             (by omega : (polyTerm k).natDegree < 2 * k + 1)]
    rw [heval, polyTerm_eval]
    unfold rTerm cTerm
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hden : (k : ℝ) ^ 2 - x ^ 2 ≠ 0 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hxsq : x ^ 2 < 1 := by nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
      nlinarith
    field_simp [hfac, hden]
  rw [hrhs] at hfin
  refine hfin.congr_fun fun m => ?_
  rw [betaCoeff, 𝓸             ]
  have hzero : ∀ i, 2 * k + 1 ≤ i → (polyTerm k).coeff i = 0 := fun i hi =>
    𝓎                                        (by omega)
  by_cases hle : m ≤ 2 * k
  · have hsub : 𝒥            (m + 1) ⊆ 𝒥            (2 * k + 1) :=
      𝓯                 (by omega)
    rw [← 𝓮                 hsub]
    · apply 𝒵                rfl
      intro i hi
      rw [if_pos (by have := 𝒴.mp                hi; omega)]
    · intro i _ hnot
      rw [if_neg (by simp only [𝒴               ] at hnot; omega)]
  · have hsub : 𝒥            (2 * k + 1) ⊆ 𝒥            (m + 1) :=
      𝓯                 (by omega)
    rw [𝓮                 hsub]
    · apply 𝒵                rfl
      intro i hi
      rw [if_pos (by have := 𝒴.mp                hi; omega)]
    · intro i _ hnot
      simp only [𝒴               ] at hnot
      rw [hzero i (by omega), zero_mul, zero_mul]
      simp only [ite_self]

lemma betaCoeff_abs_majorant {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun m : ℕ => |betaCoeff k m| * (1 / 2 : ℝ) ^ m) ∧
    ∑' m : ℕ, |betaCoeff k m| * (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ (k - 1) := by
  have hdeg := polyTerm_natDegree_le hk
  have hq_nn : ∀ j, 0 ≤ qCoeff k j := fun j => by
    dsimp only [qCoeff]; split_ifs <;> positivity
  have hq_sum : HasSum (fun j : ℕ => qCoeff k j * (1 / 2 : ℝ) ^ j)
      (1 / ((k : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2)) :=
    hasSum_qCoeff hk (by norm_num)
  have hshift : ∀ i ∈ 𝒥            (2 * k + 1),
      HasSum (fun m : ℕ => if i ≤ m then
          |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i * (qCoeff k (m - i) * (1 / 2 : ℝ) ^ (m - i))
        else 0)
        (|(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i * (1 / ((k : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2))) := by
    intro i _
    have hq := hq_sum.mul_left (|(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i)
    rw [← hasSum_nat_add_iff' i]
    have hzero : ∑ m ∈ 𝒥            i,
        (if i ≤ m then
          |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i * (qCoeff k (m - i) * (1 / 2 : ℝ) ^ (m - i))
        else 0) = 0 := by
      apply 𝔛                 ; intro m hm
      rw [if_neg (by have := 𝒴.mp                hm; omega)]
    rw [hzero, sub_zero]
    refine hq.congr_fun fun j => ?_
    rw [if_pos (by omega : i ≤ j + i), show j + i - i = j by omega]
  have hmaj := hasSum_sum hshift
  have hle_pt : ∀ m : ℕ, |betaCoeff k m| * (1 / 2 : ℝ) ^ m ≤
      ∑ i ∈ 𝒥            (2 * k + 1),
        (if i ≤ m then
          |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i * (qCoeff k (m - i) * (1 / 2 : ℝ) ^ (m - i))
        else 0) := by
    intro m
    have hzero : ∀ i, 2 * k + 1 ≤ i → (polyTerm k).coeff i = 0 := fun i hi =>
      𝓎                                        (by omega)
    have htri := 𝔍                        
      (fun i => (polyTerm k).coeff i * qCoeff k (m - i)) (𝒥            (m + 1))
    calc |betaCoeff k m| * (1 / 2 : ℝ) ^ m
        ≤ (∑ i ∈ 𝒥            (m + 1), |(polyTerm k).coeff i * qCoeff k (m - i)|) *
            (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = ∑ i ∈ 𝒥            (m + 1),
            |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i *
              (qCoeff k (m - i) * (1 / 2 : ℝ) ^ (m - i)) := by
          rw [𝓸             ]
          apply 𝒵                rfl
          intro i hi
          have him : i ≤ m := by have := 𝒴.mp                hi; omega
          have hpow : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ (m - i) := by
            rw [← pow_add, Nat.add_sub_of_le him]
          rw [abs_mul, abs_of_nonneg (hq_nn _), hpow]
          ring
      _ = ∑ i ∈ 𝒥            (2 * k + 1),
            (if i ≤ m then
              |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i * (qCoeff k (m - i) * (1 / 2 : ℝ) ^ (m - i))
            else 0) := by
          by_cases hle : m ≤ 2 * k
          · have hsub : 𝒥            (m + 1) ⊆ 𝒥            (2 * k + 1) :=
              𝓯                 (by omega)
            rw [← 𝓮                 hsub]
            · apply 𝒵                rfl
              intro i hi; rw [if_pos (by have := 𝒴.mp                hi; omega)]
            · intro i _ hnot; rw [if_neg (by simp only [𝒴               ] at hnot; omega)]
          · have hsub : 𝒥            (2 * k + 1) ⊆ 𝒥            (m + 1) :=
              𝓯                 (by omega)
            rw [𝓮                 hsub]
            · apply 𝒵                rfl
              intro i hi; rw [if_pos (by have := 𝒴.mp                hi; omega)]
            · intro i _ hnot
              simp only [𝒴               ] at hnot
              rw [hzero i (by omega), abs_zero, zero_mul, zero_mul]
              simp only [ite_self]
  have hsumm : Summable (fun m : ℕ => |betaCoeff k m| * (1 / 2 : ℝ) ^ m) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle_pt hmaj.summable
  refine ⟨hsumm, ?_⟩
  have htsum_le := hsumm.tsum_le_tsum hle_pt hmaj.summable
  rw [hmaj.tsum_eq, ← 𝓸             ] at htsum_le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_le : 1 / ((k : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have hq_nn2 : 0 ≤ 1 / ((k : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2) := div_nonneg zero_le_one (by nlinarith)
  calc ∑' m : ℕ, |betaCoeff k m| * (1 / 2 : ℝ) ^ m
      ≤ (∑ i ∈ 𝒥            (2 * k + 1), |(polyTerm k).coeff i| * (1 / 2 : ℝ) ^ i) *
          (1 / ((k : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2)) := htsum_le
    _ ≤ (1 / 2 : ℝ) ^ (k - 1) * 2 :=
        mul_le_mul (polyTerm_coeff_majorant hk) hq_le hq_nn2 (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ (k - 1) := by ring

/-- The sum `S(x) = ∑_{k≥1} rTerm k x`. -/
noncomputable def Sfn (x : ℝ) : ℝ :=
  ∑' k : ℕ, rTerm (k + 1) x

/-- The generating function `F(x) = sincInv x * S(x) = ∑_{k≥1} g(k, x)`. -/
noncomputable def Ffn (x : ℝ) : ℝ :=
  sincInv x * Sfn x

lemma hasSum_iteratedDeriv_rTerm (m : ℕ) :
    ContDiffAt ℝ (↑m) Sfn 0 ∧
    (∀ k : ℕ, ContDiffAt ℝ (↑m) (rTerm (k + 1)) 0) ∧
    HasSum (fun k : ℕ => iteratedDeriv m (rTerm (k + 1)) 0) (iteratedDeriv m Sfn 0) := by
  have hr_fps : ∀ k : ℕ,
      HasFPowerSeriesOnBall (rTerm (k + 1))
        (FormalMultilinearSeries.ofScalars ℝ (betaCoeff (k + 1))) 0
        (((1 / 2 : ℝ).toNNReal : NNReal) : ENNReal) := by
    intro k
    have hr : (0 : ℝ) < ((1 / 2 : ℝ).toNNReal : NNReal) := by norm_num
    have hmaj := betaCoeff_abs_majorant (𝒱            k)
    refine hasFPowerSeriesOnBall_ofScalars hr (C := 2 * (1 / 2 : ℝ) ^ k) ?_ ?_
    · intro d
      have h1 : (((1 / 2 : ℝ).toNNReal : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [h1]
      exact le_trans (hmaj.1.le_tsum d (fun _ _ => by positivity)) (by simpa using hmaj.2)
    · intro y hy
      have h1 : (((1 / 2 : ℝ).toNNReal : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [h1] at hy
      exact hasSum_betaCoeff (𝒱            k) (by linarith)
  have hS_coeff_summ : ∀ d : ℕ, Summable (fun k : ℕ => betaCoeff (k + 1) d) := by
    intro d
    have hgeom := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (2 * (2 : ℝ) ^ d)
    apply Summable.of_norm_bounded hgeom
    intro k
    have hmaj := betaCoeff_abs_majorant (k := k + 1) (𝒱            k)
    have hmaj2 : ∑' m : ℕ, |betaCoeff (k + 1) m| * (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ k := by
      rw [Nat.add_sub_cancel] at hmaj
      exact hmaj.2
    have h1 : |betaCoeff (k + 1) d| * (1 / 2 : ℝ) ^ d ≤ 2 * (1 / 2 : ℝ) ^ k :=
      le_trans (hmaj.1.le_tsum d (fun _ _ => by positivity)) hmaj2
    rw [𝒩               ]
    have h2 : |betaCoeff (k + 1) d| = |betaCoeff (k + 1) d| * (1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [h2]
    calc |betaCoeff (k + 1) d| * (1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d
        ≤ (2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k := by ring
  let sCoeff_d : ℕ → ℝ := fun d => ∑' k : ℕ, betaCoeff (k + 1) d
  have hS_fps : HasFPowerSeriesOnBall Sfn
      (FormalMultilinearSeries.ofScalars ℝ sCoeff_d) 0
      (((1 / 2 : ℝ).toNNReal : NNReal) : ENNReal) := by
    have hr : (0 : ℝ) < ((1 / 2 : ℝ).toNNReal : NNReal) := by norm_num
    refine hasFPowerSeriesOnBall_ofScalars hr (C := 4) ?_ ?_
    · intro d
      have h1 : (((1 / 2 : ℝ).toNNReal : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [h1]
      have hgeom : HasSum (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k) 4 := by
        have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_left 2
        norm_num at h
        exact h
      have hsumm_abs : Summable (fun k : ℕ => |betaCoeff (k + 1) d| * (1 / 2 : ℝ) ^ d) := by
        apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hgeom.summable
        intro k
        have hmaj := betaCoeff_abs_majorant (𝒱            k)
        exact le_trans (hmaj.1.le_tsum d (fun _ _ => by positivity)) (by simpa using hmaj.2)
      have habs_le : |sCoeff_d d| * (1 / 2 : ℝ) ^ d ≤
          ∑' k : ℕ, |betaCoeff (k + 1) d| * (1 / 2 : ℝ) ^ d := by
        have htri : |sCoeff_d d| ≤ ∑' k : ℕ, |betaCoeff (k + 1) d| := by
          have hnorm := norm_tsum_le_tsum_norm (f := fun k => betaCoeff (k + 1) d)
          have hsn : Summable (fun k => ‖betaCoeff (k + 1) d‖) := by
            have := hsumm_abs.mul_right ((2 : ℝ) ^ d)
            refine this.congr fun k => ?_
            rw [𝒩               , mul_assoc, ← mul_pow]; norm_num
          simpa [𝒩               , sCoeff_d] using hnorm hsn
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right htri (by positivity)
      refine le_trans habs_le ?_
      rw [← hgeom.tsum_eq]
      apply hsumm_abs.tsum_le_tsum _ hgeom.summable
      intro k
      have hmaj := betaCoeff_abs_majorant (𝒱            k)
      exact le_trans (hmaj.1.le_tsum d (fun _ _ => by positivity)) (by simpa using hmaj.2)
    · intro y hy
      have h1 : (((1 / 2 : ℝ).toNNReal : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [h1] at hy
      let a : ℕ → ℕ → ℝ := fun k d => betaCoeff (k + 1) d * y ^ d
      have ha_prod : Summable (𝓒                a) := by
        apply summable_uncurry_of_norm_row_bound
          (b := fun k => 2 * (1 / 2 : ℝ) ^ k)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
        · intro k
          have hmaj := betaCoeff_abs_majorant (𝒱            k)
          apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hmaj.1
          intro d
          dsimp only [a]
          rw [𝒩               , abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hy) d) (abs_nonneg _)
        · intro k
          have hmaj := betaCoeff_abs_majorant (𝒱            k)
          have hrow_s : Summable (fun d => ‖a k d‖) := by
            apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hmaj.1
            intro d; dsimp only [a]
            rw [𝒩               , abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hy) d) (abs_nonneg _)
          refine le_trans (hrow_s.tsum_le_tsum (fun d => ?_) hmaj.1) (by simpa using hmaj.2)
          dsimp only [a]
          rw [𝒩               , abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hy) d) (abs_nonneg _)
      have hsumm_d : Summable (fun d : ℕ => sCoeff_d d * y ^ d) := by
        have hgeom : Summable (fun d : ℕ => 4 * (|y| * 2) ^ d) :=
          (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 4
        apply Summable.of_norm_bounded hgeom
        intro d
        have hgeom2 : HasSum (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k) 4 := by
          have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).mul_left 2
          norm_num at h; exact h
        have hsumm_abs : Summable (fun k : ℕ => |betaCoeff (k + 1) d| * (1 / 2 : ℝ) ^ d) := by
          apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hgeom2.summable
          intro k
          have hmaj := betaCoeff_abs_majorant (𝒱            k)
          exact le_trans (hmaj.1.le_tsum d (fun _ _ => by positivity)) (by simpa using hmaj.2)
        have hbd_d : |sCoeff_d d| * (1 / 2 : ℝ) ^ d ≤ 4 := by
          have htri : |sCoeff_d d| ≤ ∑' k : ℕ, |betaCoeff (k + 1) d| := by
            have hsn : Summable (fun k => ‖betaCoeff (k + 1) d‖) := by
              have := hsumm_abs.mul_right ((2 : ℝ) ^ d)
              refine this.congr fun k => ?_
              rw [𝒩               , mul_assoc, ← mul_pow]; norm_num
            simpa [𝒩               , sCoeff_d] using norm_tsum_le_tsum_norm hsn
          have hle1 : |sCoeff_d d| * (1 / 2 : ℝ) ^ d ≤
              ∑' k : ℕ, |betaCoeff (k + 1) d| * (1 / 2 : ℝ) ^ d := by
            rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right htri (by positivity)
          refine le_trans hle1 ?_
          rw [← hgeom2.tsum_eq]
          apply hsumm_abs.tsum_le_tsum _ hgeom2.summable
          intro k
          have hmaj := betaCoeff_abs_majorant (𝒱            k)
          exact le_trans (hmaj.1.le_tsum d (fun _ _ => by positivity)) (by simpa using hmaj.2)
        rw [𝒩               , abs_mul, abs_pow]
        have hrew : |sCoeff_d d| * |y| ^ d = (|sCoeff_d d| * (1 / 2 : ℝ) ^ d) * (|y| * 2) ^ d := by
          rw [mul_pow, mul_assoc, ← mul_assoc ((1 / 2 : ℝ) ^ d), mul_comm ((1 / 2 : ℝ) ^ d),
            mul_assoc, ← mul_pow]; norm_num
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hbd_d (by positivity)
      have htsum_eq : ∑' d : ℕ, sCoeff_d d * y ^ d = Sfn y := by
        calc ∑' d : ℕ, sCoeff_d d * y ^ d
            = ∑' d : ℕ, ∑' k : ℕ, a k d := by
                apply tsum_congr; intro d; dsimp only [sCoeff_d, a]; rw [tsum_mul_right]
          _ = ∑' k : ℕ, ∑' d : ℕ, a k d := ha_prod.tsum_comm
          _ = ∑' k : ℕ, rTerm (k + 1) y := by
                apply tsum_congr; intro k
                exact (hasSum_betaCoeff (𝒱            k) (by linarith)).tsum_eq
          _ = Sfn y := rfl
      exact htsum_eq ▸ hsumm_d.hasSum
  refine ⟨AnalyticAt.contDiffAt ⟨_, hS_fps.hasFPowerSeriesAt⟩,
    fun k => AnalyticAt.contDiffAt ⟨_, (hr_fps k).hasFPowerSeriesAt⟩, ?_⟩
  have hS_der := iteratedDeriv_eq_factorial_mul_of_hasFPowerSeriesOnBall hS_fps m
  have hr_der : ∀ k : ℕ,
      iteratedDeriv m (rTerm (k + 1)) 0 = (m.factorial : ℝ) * betaCoeff (k + 1) m :=
    fun k => iteratedDeriv_eq_factorial_mul_of_hasFPowerSeriesOnBall (hr_fps k) m
  simp_rw [hr_der, hS_der]
  exact (hS_coeff_summ m).hasSum.mul_left (m.factorial : ℝ)

lemma hasSum_G_eq_iteratedDeriv_F (m : ℕ) :
    HasSum (fun k : ℕ => G m (k + 1)) (iteratedDeriv m Ffn 0) := by
  have hS_all := hasSum_iteratedDeriv_rTerm
  have hcd_sinc : ContDiffAt ℝ (↑m) sincInv 0 := analyticAt_sincInv.contDiffAt
  have hcd_S : ContDiffAt ℝ (↑m) Sfn 0 := (hS_all m).1
  have hF_leib : iteratedDeriv m Ffn 0 =
      ∑ i ∈ 𝒥            (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i sincInv 0 * iteratedDeriv (m - i) Sfn 0 := by
    have hEq : Ffn = sincInv * Sfn := rfl
    rw [hEq, iteratedDeriv_mul hcd_sinc hcd_S]
  have hG_leib : ∀ k : ℕ, G m (k + 1) =
      ∑ i ∈ 𝒥            (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i sincInv 0 * iteratedDeriv (m - i) (rTerm (k + 1)) 0 := by
    intro k
    unfold G
    have hev : OMA.S_mo_508837.g ((k + 1 : ℕ) : ℝ) =ᶠ[𝓝 0] (sincInv * rTerm (k + 1)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with y hy
      rw [Metric.mem_ball, 𝕷           , sub_zero] at hy
      exact g_eq_sincInv_mul_rTerm (𝒱            k) hy
    rw [hev.iteratedDeriv_eq, iteratedDeriv_mul hcd_sinc ((hS_all m).2.1 k)]
  rw [hF_leib]
  simp_rw [hG_leib]
  refine hasSum_sum fun i _ => ?_
  have h := ((hS_all (m - i)).2.2).mul_left ((m.choose i : ℝ) * iteratedDeriv i sincInv 0)
  simpa [mul_assoc] using h

lemma iteratedDeriv_F_eq (m : ℕ) :
    iteratedDeriv m Ffn 0 = (m.factorial : ℝ) * targetCoeff m := by
  have hbd : ∀ d : ℕ, |targetCoeff d| * (1 / 4 : ℝ) ^ d ≤ 8 := by
    intro d
    dsimp only [targetCoeff]
    split_ifs with h
    · set n := d / 2 + 2
      have hn : 2 ≤ n := by omega
      have hzeta_nn : 0 ≤ zetaReal (2 * n) := tsum_nonneg fun _ => by positivity
      have hzeta_le : zetaReal (2 * n) ≤ 2 := zetaReal_le_two (by omega)
      have hcoef_nn :
          0 ≤ (n : ℝ) - 7 / 4 + 1 / (4 : ℝ) ^ (n - 1) - 1 / (4 * (9 : ℝ) ^ (n - 1)) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
        have h19 : 1 / (4 * (9 : ℝ) ^ (n - 1)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h4pos : 0 ≤ 1 / (4 : ℝ) ^ (n - 1) := by positivity
        linarith
      have hcoef_le : (n : ℝ) - 7 / 4 + 1 / (4 : ℝ) ^ (n - 1) - 1 / (4 * (9 : ℝ) ^ (n - 1)) ≤
          (n : ℝ) := by
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
        have h14 : 1 / (4 : ℝ) ^ (n - 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact h4
        have h9pos : 0 ≤ 1 / (4 * (9 : ℝ) ^ (n - 1)) := by positivity
        linarith
      rw [abs_mul, abs_of_nonneg hcoef_nn, abs_of_nonneg hzeta_nn]
      have hd_pow : (n : ℝ) * (1 / 4 : ℝ) ^ d ≤ 4 := by
        have h2d : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have h2pow : (2 : ℝ) ^ d * (1 / 4 : ℝ) ^ d ≤ 1 := by
          rw [← mul_pow]; norm_num
          exact pow_le_one₀ (by norm_num) (by norm_num)
        have hn_le : (n : ℝ) ≤ (d : ℝ) + 2 := by
          have : d / 2 ≤ d := Nat.div_le_self d 2
          exact_mod_cast (by omega : n ≤ d + 2)
        have hpow_le : (1 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) d]
      calc ((n : ℝ) - 7 / 4 + 1 / (4 : ℝ) ^ (n - 1) - 1 / (4 * (9 : ℝ) ^ (n - 1))) *
              zetaReal (2 * n) * (1 / 4 : ℝ) ^ d
          ≤ (n : ℝ) * 2 * (1 / 4 : ℝ) ^ d := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul hcoef_le hzeta_le hzeta_nn (by positivity)
            · positivity
        _ = 2 * ((n : ℝ) * (1 / 4 : ℝ) ^ d) := by ring
        _ ≤ 2 * 4 := by linarith
        _ = 8 := by norm_num
    · rw [abs_zero, zero_mul]; norm_num
  have hsum_all : ∀ y : ℝ, |y| < 1 / 4 → HasSum (fun d : ℕ => targetCoeff d * y ^ d) (Ffn y) := by
    intro y hy
    rcases lt_trichotomy y 0 with hy_neg | hy_zero | hy_pos
    · have hpos := hasSum_targetCoeff_pos (x := -y) (by linarith) (by linarith [(abs_lt.mp hy).1])
      have hFeven : Ffn (-y) = Ffn y := by
        unfold Ffn Sfn sincInv rTerm prodTerm
        have hne : y ≠ 0 := ne_of_lt hy_neg
        have hne2 : -y ≠ 0 := ne_of_gt (by linarith)
        rw [if_neg hne, if_neg hne2, mul_neg, 𝔭           ]
        simp only [neg_sq]
        ring_nf
      rw [show sincInv (-y) * ∑' k : ℕ, rTerm (k + 1) (-y) = Ffn (-y) from rfl, hFeven] at hpos
      refine hpos.congr_fun fun d => ?_
      dsimp only [targetCoeff]
      split_ifs with h
      · have hev : Even d := Nat.even_iff.mpr h
        rw [hev.neg_pow]
      · simp
    · subst hy_zero
      -- Equality at `y = 0` by continuity of both sides as `x → 0⁺`
      have hF_cont : ContinuousAt Ffn 0 :=
        analyticAt_sincInv.continuousAt.mul ((hasSum_iteratedDeriv_rTerm 0).1.continuousAt)
      let Gfn : ℝ → ℝ := fun z => ∑' d : ℕ, targetCoeff d * z ^ d
      have hG_fps : HasFPowerSeriesOnBall Gfn
          (FormalMultilinearSeries.ofScalars ℝ targetCoeff) 0
          (((1 / 4 : ℝ).toNNReal : NNReal) : ENNReal) := by
        refine hasFPowerSeriesOnBall_ofScalars (by norm_num) (C := 8) ?_ ?_
        · intro d
          have h1 : (((1 / 4 : ℝ).toNNReal : NNReal) : ℝ) = 1 / 4 := by norm_num
          rw [h1]; exact hbd d
        · intro z hz
          have h1 : (((1 / 4 : ℝ).toNNReal : NNReal) : ℝ) = 1 / 4 := by norm_num
          rw [h1] at hz
          have hsumm : Summable (fun d : ℕ => targetCoeff d * z ^ d) := by
            have hgeom := (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ |z| * 4)
              (by linarith)).mul_left 8
            apply Summable.of_norm_bounded hgeom
            intro d
            rw [𝒩               , abs_mul, abs_pow]
            have hrew : |targetCoeff d| * |z| ^ d =
                (|targetCoeff d| * (1 / 4 : ℝ) ^ d) * (|z| * 4) ^ d := by
              rw [mul_pow, mul_assoc, ← mul_assoc ((1 / 4 : ℝ) ^ d), mul_comm ((1 / 4 : ℝ) ^ d),
                mul_assoc, ← mul_pow]; norm_num
            rw [hrew]
            exact mul_le_mul_of_nonneg_right (hbd d) (by positivity)
          exact hsumm.hasSum
      have hG_cont : ContinuousAt Gfn 0 := AnalyticAt.continuousAt ⟨_, hG_fps.hasFPowerSeriesAt⟩
      have htF : Tendsto Ffn (𝓝[>] 0) (𝓝 (Ffn 0)) := hF_cont.tendsto.mono_left nhdsWithin_le_nhds
      have htG : Tendsto Gfn (𝓝[>] 0) (𝓝 (Gfn 0)) := hG_cont.tendsto.mono_left nhdsWithin_le_nhds
      have htEq : Tendsto Gfn (𝓝[>] 0) (𝓝 (Ffn 0)) := by
        refine htF.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
        exact (hasSum_targetCoeff_pos hz.1 hz.2).tsum_eq.symm
      have h0eq : Gfn 0 = Ffn 0 := tendsto_nhds_unique htG htEq
      have h0sum : HasSum (fun d : ℕ => targetCoeff d * (0 : ℝ) ^ d) (targetCoeff 0) := by
        have h := hasSum_single (0 : ℕ) (f := fun d : ℕ => targetCoeff d * (0 : ℝ) ^ d)
          (fun d hd => by rw [zero_pow hd, mul_zero])
        simpa using h
      have hG0 : Gfn 0 = targetCoeff 0 := h0sum.tsum_eq
      rw [← h0eq, hG0]
      exact h0sum
    · exact hasSum_targetCoeff_pos hy_pos (by linarith [(abs_lt.mp hy).2])
  have hF_fps : HasFPowerSeriesOnBall Ffn (FormalMultilinearSeries.ofScalars ℝ targetCoeff) 0
      (((1 / 4 : ℝ).toNNReal : NNReal) : ENNReal) := by
    refine hasFPowerSeriesOnBall_ofScalars (by norm_num) (C := 8) ?_ ?_
    · intro d
      have h1 : (((1 / 4 : ℝ).toNNReal : NNReal) : ℝ) = 1 / 4 := by norm_num
      rw [h1]; exact hbd d
    · intro y hy
      have h1 : (((1 / 4 : ℝ).toNNReal : NNReal) : ℝ) = 1 / 4 := by norm_num
      rw [h1] at hy
      exact hsum_all y hy
  exact iteratedDeriv_eq_factorial_mul_of_hasFPowerSeriesOnBall hF_fps m

lemma main_general (n : ℕ) (hn : 2 ≤ n) :
    HasSum (fun k : ℕ => G (2 * n - 4) (k + 1))
      ((sCoeff n : ℝ) * (riemannZeta (2 * (n : ℂ))).re) := by
  have h := hasSum_G_eq_iteratedDeriv_F (2 * n - 4)
  rw [iteratedDeriv_F_eq] at h
  rw [riemannZeta_two_mul_re (by omega)]
  have hrhs : ((2 * n - 4).factorial : ℝ) * targetCoeff (2 * n - 4) =
      (sCoeff n : ℝ) * zetaReal (2 * n) := by
    unfold targetCoeff sCoeff
    have hmod : (2 * n - 4) % 2 = 0 := by omega
    have hdiv : (2 * n - 4) / 2 + 2 = n := by omega
    rw [if_pos hmod]
    dsimp only
    rw [hdiv]
    push_cast
    ring
  exact hrhs ▸ h

lemma main_proof :
    ∀ n : ℕ, 2 ≤ n →
      ∃ s : ℚ,
        HasSum (fun k : ℕ => iteratedDeriv (2 * n - 4) (OMA.S_mo_508837.g ((k : ℝ) + 1)) 0)
          ((s : ℝ) * (riemannZeta (2 * (n : ℂ))).re) := by
  intro n hn
  refine ⟨sCoeff n, ?_⟩
  have h := main_general n hn
  refine h.congr_fun fun k => ?_
  unfold G
  push_cast
  rfl

end MO508837Proof

/-- Proof of Conjecture 1 of MathOverflow 508837 via the explicit closed-form rational
coefficient `s_{2n} = (2n - 4)! * (n - 7/4 + 1 / 4^(n - 1) - 1 / (4 * 9^(n - 1)))`. -/
theorem OMA.solution : type_of% @OMA.S_mo_508837.main :=
  MO508837Proof.main_proof
