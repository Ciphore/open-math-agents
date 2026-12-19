import OMAReductions.R_arxiv_2109_08369_R1
import Mathlib
open Complex renaming ofReal_mul → 𝒳,norm_real → 𝒵,continuous_ofReal → 𝒶,ofRealCLM → 𝓃,real_smul → 𝓍,conjCLE → 𝓥,ofRealCLM_apply → 𝓰,inner → 𝓵,exp → 𝓹,norm_polarCoord_symm → 𝓼,finrank_real_complex → 𝓽,ofReal_pow → 𝔇,ofReal_exp → 𝔈,ext → 𝔗,ofReal_one → 𝔨,ofReal_inv → 𝔩,norm_I → 𝔪,mul_conj' → 𝔫,lintegral_comp_polarCoord_symm → 𝔬,integral_rpow_mul_exp_neg_mul_rpow → 𝔭,integral_comp_polarCoord_symm → 𝔮,conjCLE_apply → 𝔯,I_sq → 𝔰
open ENNReal renaming ofReal → 𝒞,ofReal_mul → 𝒱,ofReal_lt_top → 𝒷,ofReal_rpow_of_pos → 𝒿,continuous_ofReal → 𝓀,toReal_ofReal → 𝓁,ofReal_rpow_of_nonneg → 𝓂,ofReal_ne_top → 𝓌,mul_lt_top → 𝓗,ofReal_le_ofReal → 𝓮,mul_rpow_of_nonneg → 𝔁,toReal_mul → 𝔞,toReal_mono → 𝔟,rpow_le_rpow → 𝔡,ofReal_toReal → 𝔢,ofReal_one → 𝔣,mul_top → 𝔤,mul_ne_top → 𝔥,lintegral_mul_le_Lp_mul_Lq → 𝔦,div_le_iff → 𝔧
open Filter renaming Tendsto → 𝓔,atTop → 𝓘,tendsto_add_atTop_nat → 𝕎,eventually_ge_atTop → 𝕏
open Filter.Eventually renaming of_forall → 𝓴
open Finset renaming range → 𝒢,mem_filter → 𝒹,mul_sum → 𝓋,sum_le_sum → 𝓙,mem_range → 𝓜,sum_const → 𝓱,mem_union_right → 𝓳,sum_nonneg → 𝓷,sum_congr → 𝓺,mem_union_left → 𝔄,card_le_card → 𝔅,Ico → 𝔉,sum_union_inter → 𝔲,sum_sub_distrib → 𝔳,sum_pos → 𝔴,sum_le_sum_of_subset_of_nonneg → 𝔵,sum_ite → 𝔶,sum_attach → 𝔷,not_nonempty_iff_eq_empty → 𝔸,nonempty_range_iff → 𝔹,min'_mem → 𝔾,min'_le → 𝕀,mem_union → 𝕁,mem_singleton → 𝕂,mem_insert → 𝕃,mem_Ico → 𝕄,card_union_le → 𝕆,card_range → 𝕊,card_le_two → 𝕌,card_filter_le → 𝕍
open Function renaming HasTemperateGrowth → 𝓇,onFun → 𝔎
open MeasureTheory renaming integral_integral_swap → 𝓲
open Nat renaming cast_ofNat → 𝓖,cast_le → 𝓧,cast_pos → 𝓩,cast_nonneg → 𝔖,succ_pos → 𝔜
open Real renaming exp → 𝒜,Gamma → 𝒥,exp_pos → 𝒦,norm_of_nonneg → 𝒪,pi_pos → 𝒬,log → 𝒯,rpow_add → 𝒰,rpow_nonneg → 𝒲,continuous_exp → 𝒴,fourierChar → 𝒸,Gamma_pos_of_pos → 𝒻,rpow_one → 𝒽,rpow_pos_of_pos → 𝓅,exp_add → 𝓉,rpow_two → 𝓊,exp_log → 𝓎,rpow_natCast → 𝓏,rpow_mul → 𝓑,mul_rpow → 𝓒,log_pow → 𝓛,fourierInv_eq_fourier_neg → 𝓠,rpow_neg → 𝓣,rpow_def_of_pos → 𝓦,rpow_zero → 𝓫,fourierInv_eq → 𝓬,exp_injective → 𝓭,rpow_neg_one → 𝓯,hasDerivAt_exp → 𝓶,exp_mul → 𝓸,sqrt → 𝓾,exp_nat_mul → 𝓿,GammaIntegral_convergent → 𝔀,continuous_fourierChar → 𝔂,inv_rpow → 𝔃,sqrt_eq_rpow → 𝔏,volume_Ioo → 𝔑,volume_Ioc → 𝔒,exp_le_exp → 𝔓,zero_rpow → 𝔔,sqrt_pos → 𝔙,sq_sqrt → 𝔚,log_exp → 𝔛,volume_Icc → 𝕐,rpow_le_rpow → 𝕒,pow_div_factorial_le_exp → 𝕓,one_rpow → 𝕔,measurable_log → 𝕕,holderConjugate_iff → 𝕖,fourier_congr_ae → 𝕗,fourierInv_comp_linearIsometry → 𝕘,exp_neg → 𝕙,exp_le_one_iff → 𝕚,contDiff_exp → 𝕛
open Set renaming mem_Ioi → 𝒾,indicator_of_mem → 𝓆,univ → 𝓐,mem_image → 𝓓,indicator_of_notMem → 𝓚,InjOn → 𝓪,mem_univ → 𝓻,mem_Ioc → 𝔊,union_compl_self → 𝔍,disjoint_iff → 𝔐,mem_iUnion → 𝔘


-- Credit: @dynamicwebpaige

/-!
# Proof of Step H1 for Sharp L^p Estimates of Powers of the Complex Riesz Transform (arxiv-2109.08369.R1.H1)

We prove `OMA.R_arxiv_2109_08369_R1.H1` (Theorem 1.2 of Carbonaro–Dragičević–Kovač):
for every `k ≥ 1` and every `p > 2`, with conjugate exponent `q = p / (p - 1)`,
```
  ENNReal.ofReal (gammaRatio k p q) ≤ rieszPowNorm k p.
```

The proof avoids Bessel/Hankel functions completely via a finite geometric superposition of
complex Hermite–Gaussian Schwartz test functions:
1. **Schwartz Gaussian building blocks**:
   - Construct `gaussSchwartz t ht : 𝓢(ℂ, ℂ)` (`z ↦ exp(-π t ‖z‖²)`) by strong induction on
     the derivative order via `norm_iteratedFDeriv_smul_le` and `HasTemperateGrowth`.
   - Define `hermiteGauss k t ht : 𝓢(ℂ, ℂ)` (`z ↦ (star z)^k * exp(-π t ‖z‖²)`) and prove
     `𝓕 (hermiteGauss k t ht) ζ = (-I)^k * t^(-(k+1)) * (star ζ)^k * exp(-π ‖ζ‖² / t)`
     by induction on `k` using `SchwartzMap.lineDerivOp_fourier_eq` and the Cauchy–Riemann
     identity `(∂₁ - i ∂_I)(star ζ) = 0`.
2. **Exact scaling & Mellin evaluation of the radial profile `Φ_k`**:
   - Define `phiComplex k w = 𝓕⁻ (ξ ↦ ‖ξ‖^k * exp(-π ‖ξ‖²)) w`, show it is radial
     (`phiComplex k w = phiRadial k ‖w‖`), and prove
     `rieszPow k (hermiteGauss k t ht) x = (-I)^k * t^(-k/2) * phiRadial k (√t ‖x‖)`.
   - Using Plancherel (`fourierInv_ae_eq_Lp` from `R1`) and Cauchy–Schwarz on `{‖x‖ > 1}`
     (valid precisely because `p > 2 ⇔ q < 2`), prove `‖x‖^(-2/q) * Φ_k(x)` is integrable on `ℂ`.
   - Evaluate `∫ x, ‖x‖^(-2/q) * Φ_k(x) = π^(1/q - k/2) * Γ(1/p) * Γ(1/q + k/2) / Γ(1/q)`
     via Gaussian Mellin Fubini and `integral_fourierInv_mul_eq_of_integrable` (from `R1`).
3. **Log-polar coordinates & finite geometric superposition**:
   - Form `F_{h, N} = ∑ j < N, h e^(α j h) • hermiteGauss k (e^(j h))` (`α = 1/p + k/2`).
   - In logarithmic polar coordinates `s = log(‖z‖²)`, bound the unimodal input sum uniformly
     by `I₀ + 2 h M₀`, giving `‖F_{h, N}‖_p^p ≤ π N h I₀ (I₀ + 2 h M₀)^(p - 1)`.
   - Bound `‖rieszPow k F_{h, N}‖_p` from below via Hölder's inequality on `[-N h, 0]`.
   - Letting `N → ∞`, then `M → ∞`, then `h → 0⁺` yields `gammaRatio k p q`.
-/

namespace OMA.P_arxiv_2109_08369_R1_H1

open MeasureTheory FourierTransform Real
open scoped ENNReal ComplexInnerProductSpace ContDiff LineDeriv

open OMA.S_arxiv_2109_08369
open OMA.R_arxiv_2109_08369_R1

/-! ### Part 1: Gaussian and Hermite–Gaussian Schwartz functions -/

lemma real_exp_neg_mul_norm_sq_smooth (c : ℝ) :
    ContDiff ℝ ∞ (fun w : ℂ => 𝒜        (-c * ‖w‖ ^ 2)) := by
  have hrew : (fun w : ℂ => 𝒜        (-c * ‖w‖ ^ 2)) =
      (fun w : ℂ => 𝒜        (-c * inner ℝ w w)) := by
    ext w
    rw [real_inner_self_eq_norm_sq]
  rw [hrew]
  exact 𝕛.comp                 (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))

lemma fderiv_real_exp_neg_mul_norm_sq (c : ℝ) :
    fderiv ℝ (fun w : ℂ => 𝒜        (-c * ‖w‖ ^ 2)) =
      fun w : ℂ => 𝒜        (-c * ‖w‖ ^ 2) • ((-2 * c) • (innerSL ℝ w)) := by
  ext w v
  have h1 : HasFDerivAt (fun z : ℂ => inner ℝ z z) (2 • innerSL ℝ w) w := by
    have h := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
    refine h.congr_fderiv ?_
    ext u
    simp [two_smul, real_inner_comm]
  have h2 : HasFDerivAt (fun z : ℂ => -c * ‖z‖ ^ 2) ((-2 * c) • innerSL ℝ w) w := by
    have hrew : (fun z : ℂ => -c * ‖z‖ ^ 2) = fun z : ℂ => (-c) * inner ℝ z z := by
      ext z; rw [real_inner_self_eq_norm_sq]
    rw [hrew]
    refine (h1.const_mul (-c)).congr_fderiv ?_
    ext u
    simp [two_smul]
    ring
  have h3 : HasFDerivAt (fun z : ℂ => 𝒜        (-c * ‖z‖ ^ 2))
      (𝒜        (-c * ‖w‖ ^ 2) • ((-2 * c) • innerSL ℝ w)) w := h2.exp
  rw [h3.fderiv]

lemma decay_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    ∀ (n m : ℕ), ∃ C : ℝ, ∀ z : ℂ,
      ‖z‖ ^ m * ‖iteratedFDeriv ℝ n (fun w : ℂ => 𝒜        (-c * ‖w‖ ^ 2)) z‖ ≤ C := by
  let g : ℂ → ℝ := fun w => 𝒜        (-c * ‖w‖ ^ 2)
  have hg_smooth : ContDiff ℝ ∞ g := real_exp_neg_mul_norm_sq_smooth c
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro m
      refine ⟨max 1 ((m.factorial : ℝ) / c ^ m), fun z => ?_⟩
      rw [norm_iteratedFDeriv_zero, 𝒪                   (𝒦            _).le]
      set r : ℝ := ‖z‖
      have hr : 0 ≤ r := norm_nonneg z
      by_cases hr1 : r ≤ 1
      · calc r ^ m * 𝒜        (-c * r ^ 2)
            ≤ 1 ^ m * 1 := by
              apply mul_le_mul (pow_le_pow_left₀ hr hr1 m)
              · exact 𝕚.mpr                   (by nlinarith)
              · exact (𝒦            _).le
              · norm_num
          _ = 1 := by simp
          _ ≤ max 1 ((m.factorial : ℝ) / c ^ m) := le_max_left _ _
      · push Not at hr1
        have hrm : r ^ m ≤ (r ^ 2) ^ m := by
          apply pow_le_pow_left₀ hr
          nlinarith
        have hexp : (c * r ^ 2) ^ m / (m.factorial : ℝ) ≤ 𝒜        (c * r ^ 2) :=
          𝕓                             (c * r ^ 2) (by positivity) m
        have hfac_pos : (0 : ℝ) < m.factorial := 𝓩.mpr            (Nat.factorial_pos m)
        have hcm_pos : (0 : ℝ) < c ^ m := pow_pos hc m
        have hbound : (r ^ 2) ^ m * 𝒜        (-c * r ^ 2) ≤ (m.factorial : ℝ) / c ^ m := by
          rw [show -c * r ^ 2 = -(c * r ^ 2) by ring, 𝕙           , ← div_eq_mul_inv,
            div_le_iff₀ (𝒦            _)]
          have h1 : (c * r ^ 2) ^ m ≤ 𝒜        (c * r ^ 2) * (m.factorial : ℝ) :=
            (div_le_iff₀ hfac_pos).mp hexp
          rw [mul_pow, mul_comm (𝒜        (c * r ^ 2))] at h1
          have h2 : (r ^ 2) ^ m ≤ (m.factorial : ℝ) / c ^ m * 𝒜        (c * r ^ 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hcm_pos]
            linarith
          exact h2
        calc r ^ m * 𝒜        (-c * r ^ 2)
            ≤ (r ^ 2) ^ m * 𝒜        (-c * r ^ 2) :=
              mul_le_mul_of_nonneg_right hrm (𝒦            _).le
          _ ≤ (m.factorial : ℝ) / c ^ m := hbound
          _ ≤ max 1 ((m.factorial : ℝ) / c ^ m) := le_max_right _ _
    | succ k =>
      intro m
      let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := (-2 * c) • innerSL ℝ
      have hL_temp : 𝓇                           L := L.hasTemperateGrowth
      obtain ⟨l, CL, hCL0, hL_bound⟩ := hL_temp.norm_iteratedFDeriv_le_uniform k
      have hih_bound : ∀ i ∈ 𝒢            (k + 1), ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ z : ℂ,
          ‖z‖ ^ m * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ *
            ‖iteratedFDeriv ℝ (k - i) L z‖) ≤ Ci := by
        intro i hi
        have hik : i < k + 1 := 𝓜.mp                hi
        obtain ⟨C1, hC1⟩ := ih i hik m
        obtain ⟨C2, hC2⟩ := ih i hik (m + l)
        let B : ℝ := max C1 0 + max C2 0
        have hB0 : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
        refine ⟨(k.choose i : ℝ) * CL * 2 ^ l * B, by positivity, fun z => ?_⟩
        have h1z : (1 + ‖z‖) ^ l ≤ 2 ^ l * (1 + ‖z‖ ^ l) := by
          have hmax : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
            rcases le_total 1 ‖z‖ with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; linarith
          calc (1 + ‖z‖) ^ l
              ≤ (2 * max 1 ‖z‖) ^ l := pow_le_pow_left₀ (by positivity) hmax l
            _ = 2 ^ l * (max 1 ‖z‖) ^ l := mul_pow _ _ _
            _ ≤ 2 ^ l * (1 + ‖z‖ ^ l) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rcases le_total 1 ‖z‖ with h | h
                · rw [max_eq_right h]; linarith
                · rw [max_eq_left h]; simp [pow_nonneg (norm_nonneg z) l]
        have hLi : ‖iteratedFDeriv ℝ (k - i) L z‖ ≤ CL * (1 + ‖z‖) ^ l :=
          hL_bound (k - i) (Nat.sub_le k i) z
        have hzm1 : ‖z‖ ^ m * ‖iteratedFDeriv ℝ i g z‖ ≤ max C1 0 :=
          le_trans (hC1 z) (le_max_left _ _)
        have hzm2 : ‖z‖ ^ (m + l) * ‖iteratedFDeriv ℝ i g z‖ ≤ max C2 0 :=
          le_trans (hC2 z) (le_max_left _ _)
        have hprod : ‖z‖ ^ m * (1 + ‖z‖) ^ l * ‖iteratedFDeriv ℝ i g z‖ ≤ 2 ^ l * B := by
          calc ‖z‖ ^ m * (1 + ‖z‖) ^ l * ‖iteratedFDeriv ℝ i g z‖
              ≤ ‖z‖ ^ m * (2 ^ l * (1 + ‖z‖ ^ l)) * ‖iteratedFDeriv ℝ i g z‖ := by
                gcongr
            _ = 2 ^ l * (‖z‖ ^ m * ‖iteratedFDeriv ℝ i g z‖ +
                  ‖z‖ ^ (m + l) * ‖iteratedFDeriv ℝ i g z‖) := by
                rw [pow_add]; ring
            _ ≤ 2 ^ l * B := by
                apply mul_le_mul_of_nonneg_left (add_le_add hzm1 hzm2) (by positivity)
        calc ‖z‖ ^ m * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ *
              ‖iteratedFDeriv ℝ (k - i) L z‖)
            ≤ ‖z‖ ^ m * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ *
              (CL * (1 + ‖z‖) ^ l)) := by gcongr
          _ = (k.choose i : ℝ) * CL * (‖z‖ ^ m * (1 + ‖z‖) ^ l * ‖iteratedFDeriv ℝ i g z‖) := by ring
          _ ≤ (k.choose i : ℝ) * CL * (2 ^ l * B) := by gcongr
          _ = (k.choose i : ℝ) * CL * 2 ^ l * B := by ring
      choose Cfun hCfun using hih_bound
      refine ⟨∑ i ∈ (𝒢            (k + 1)).attach, Cfun i.1 i.2, fun z => ?_⟩
      have hfd : ‖iteratedFDeriv ℝ (k + 1) g z‖ =
          ‖iteratedFDeriv ℝ k (fun w => g w • L w) z‖ := by
        rw [← norm_iteratedFDeriv_fderiv, fderiv_real_exp_neg_mul_norm_sq c]
        rfl
      rw [hfd]
      have hleib : ‖iteratedFDeriv ℝ k (fun w => g w • L w) z‖ ≤
          ∑ i ∈ 𝒢            (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ * ‖iteratedFDeriv ℝ (k - i) L z‖ :=
        norm_iteratedFDeriv_smul_le hg_smooth L.contDiff z (WithTop.coe_le_coe.mpr le_top)
      calc ‖z‖ ^ m * ‖iteratedFDeriv ℝ k (fun w => g w • L w) z‖
          ≤ ‖z‖ ^ m * ∑ i ∈ 𝒢            (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ * ‖iteratedFDeriv ℝ (k - i) L z‖ :=
            mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg z) m)
        _ = ∑ i ∈ (𝒢            (k + 1)).attach,
              ‖z‖ ^ m * ((k.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 g z‖ *
                ‖iteratedFDeriv ℝ (k - i.1) L z‖) := by
            rw [𝓋             , ← 𝔷                 (𝒢            (k + 1))]
        _ ≤ ∑ i ∈ (𝒢            (k + 1)).attach, Cfun i.1 i.2 :=
            𝓙                 fun i _ => (hCfun i.1 i.2).2 z

noncomputable def realGaussSchwartz (t : ℝ) (ht : 0 < t) : SchwartzMap ℂ ℝ where
  toFun := fun z => 𝒜        (-(Real.pi * t) * ‖z‖ ^ 2)
  smooth' := real_exp_neg_mul_norm_sq_smooth (Real.pi * t)
  decay' := fun m n => decay_exp_neg_mul_norm_sq (mul_pos 𝒬           ht) n m

lemma realGaussSchwartz_apply (t : ℝ) (ht : 0 < t) (z : ℂ) :
    realGaussSchwartz t ht z = 𝒜        (-(Real.pi * t) * ‖z‖ ^ 2) := rfl

noncomputable def gaussSchwartz (t : ℝ) (ht : 0 < t) : SchwartzMap ℂ ℂ :=
  (realGaussSchwartz t ht).postcompCLM 𝓃                

lemma gaussSchwartz_apply (t : ℝ) (ht : 0 < t) (z : ℂ) :
    gaussSchwartz t ht z = ((𝒜        (-(Real.pi * t) * ‖z‖ ^ 2) : ℝ) : ℂ) := rfl

lemma gaussSchwartz_apply_cexp (t : ℝ) (ht : 0 < t) (z : ℂ) :
    gaussSchwartz t ht z = 𝓹           (-(Real.pi * t : ℂ) * (‖z‖ : ℂ) ^ 2) := by
  rw [gaussSchwartz_apply, 𝔈                 ]
  congr 1
  push_cast
  ring

lemma hasTemperateGrowth_star_pow (k : ℕ) :
    𝓇                           (fun z : ℂ => (star z) ^ k) := by
  have h1 : 𝓇                           (fun z : ℂ => star z) :=
    (𝓥               : ℂ →L[ℝ] ℂ).hasTemperateGrowth
  exact h1.pow k

noncomputable def hermiteGauss (k : ℕ) (t : ℝ) (ht : 0 < t) : SchwartzMap ℂ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ => (star z) ^ k) (gaussSchwartz t ht)

lemma hermiteGauss_apply (k : ℕ) (t : ℝ) (ht : 0 < t) (z : ℂ) :
    hermiteGauss k t ht z = (star z) ^ k * ((𝒜        (-(Real.pi * t) * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [hermiteGauss, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_star_pow k),
    gaussSchwartz_apply, smul_eq_mul]

/-! ### Part 2: Exact Fourier transform of `hermiteGauss k t ht` -/

lemma fourier_gaussSchwartz {t : ℝ} (ht : 0 < t) (ζ : ℂ) :
    𝓕 (⇑(gaussSchwartz t ht)) ζ =
      ((t⁻¹ : ℝ) : ℂ) * ((𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ) := by
  have hrew : (⇑(gaussSchwartz t ht) : ℂ → ℂ) =
      fun z => 𝓹           (-(Real.pi * t : ℂ) * (‖z‖ : ℂ) ^ 2) := by
    ext z; exact gaussSchwartz_apply_cexp t ht z
  rw [hrew]
  have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by
    simpa using mul_pos 𝒬           ht
  have hF := fourier_gaussian_innerProductSpace (V := ℂ) (b := ((Real.pi * t : ℝ) : ℂ)) hb ζ
  simp only [𝓽                           ] at hF
  norm_num at hF
  have hrew2 : (fun z : ℂ => 𝓹           (-(Real.pi * t : ℂ) * (‖z‖ : ℂ) ^ 2)) =
      fun v : ℂ => 𝓹           (-((Real.pi : ℂ) * (t : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    ext z; congr 1; ring
  rw [hrew2, hF]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [𝔈                 ]
  congr 1
  · push_cast
    field_simp
  · congr 1
    push_cast
    field_simp

lemma fourier_hermiteGauss (k : ℕ) {t : ℝ} (ht : 0 < t) (ζ : ℂ) :
    𝓕 (⇑(hermiteGauss k t ht)) ζ =
      (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1)) * (star ζ) ^ k *
        ((𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ) := by
  induction k generalizing ζ with
  | zero =>
    have h0 : (⇑(hermiteGauss 0 t ht) : ℂ → ℂ) = ⇑(gaussSchwartz t ht) := by
      ext z; simp [hermiteGauss_apply, gaussSchwartz_apply]
    rw [h0, fourier_gaussSchwartz ht ζ]
    simp
  | succ k ih =>
    let f : SchwartzMap ℂ ℂ := hermiteGauss k t ht
    let Ff : SchwartzMap ℂ ℂ := 𝓕 f
    -- Express `hermiteGauss (k + 1) t ht` as `-(2 π I)⁻¹ • (inner · 1 - I • inner · I) • f`.
    have hline1 := SchwartzMap.lineDerivOp_fourier_eq f (1 : ℂ)
    have hlineI := SchwartzMap.lineDerivOp_fourier_eq f Complex.I
    have htemp1 : 𝓇                           (fun z : ℂ => inner ℝ z (1 : ℂ)) :=
      ((innerSL ℝ).flip (1 : ℂ)).hasTemperateGrowth
    have htempI : 𝓇                           (fun z : ℂ => inner ℝ z Complex.I) :=
      ((innerSL ℝ).flip Complex.I).hasTemperateGrowth
    have hcomb_schwartz :
        (-(2 * Real.pi * Complex.I) : ℂ) • hermiteGauss (k + 1) t ht =
          (-(2 * Real.pi * Complex.I) : ℂ) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℂ)) f -
          Complex.I • ((-(2 * Real.pi * Complex.I) : ℂ) •
            SchwartzMap.smulLeftCLM ℂ (inner ℝ · Complex.I) f) := by
      ext z
      simp only [smul_apply, sub_apply,
        SchwartzMap.smulLeftCLM_apply_apply htemp1, SchwartzMap.smulLeftCLM_apply_apply htempI,
        hermiteGauss_apply, smul_eq_mul, f, 𝓍                ]
      have hre : inner ℝ z (1 : ℂ) = z.re := by simp [𝓵            ]
      have him : inner ℝ z Complex.I = z.im := by simp [𝓵            ]
      have hstar : (z.re : ℂ) - Complex.I * (z.im : ℂ) = star z := by
        apply 𝔗           <;> simp
      rw [hre, him, pow_succ]
      calc -(2 * (Real.pi : ℂ) * Complex.I) * (star z ^ k * star z * ↑(𝒜        (-(Real.pi * t) * ‖z‖ ^ 2)))
          = -(2 * (Real.pi : ℂ) * Complex.I) * ((z.re : ℂ) - Complex.I * (z.im : ℂ)) *
              (star z ^ k * ↑(𝒜        (-(Real.pi * t) * ‖z‖ ^ 2))) := by
            rw [hstar]; ring
        _ = _ := by ring
    have hFcomb_clean :
        (-(2 * Real.pi * Complex.I) : ℂ) * 𝓕 (⇑(hermiteGauss (k + 1) t ht)) ζ =
          fderiv ℝ (⇑Ff) ζ (1 : ℂ) - Complex.I * fderiv ℝ (⇑Ff) ζ Complex.I := by
      have hLHS : ((-(2 * Real.pi * Complex.I) : ℂ) • 𝓕 (hermiteGauss (k + 1) t ht)) ζ =
          (∂_{(1 : ℂ)} Ff - Complex.I • ∂_{Complex.I} Ff) ζ := by
        have heq : (-(2 * Real.pi * Complex.I) : ℂ) • 𝓕 (hermiteGauss (k + 1) t ht) =
            ∂_{(1 : ℂ)} Ff - Complex.I • ∂_{Complex.I} Ff := by
          rw [hline1, hlineI]
          simp only [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), ← map_smul, ← map_sub]
          congr 1
        rw [heq]
      simpa [SchwartzMap.fourier_coe, SchwartzMap.lineDerivOp_apply_eq_fderiv, Ff] using hLHS
    -- Compute the derivative of `⇑Ff` using the induction hypothesis.
    set ck : ℂ := (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1))
    have hFf_eq : (⇑Ff : ℂ → ℂ) = fun w =>
        ck * (star w) ^ k * ((𝒜        (-(Real.pi / t) * ‖w‖ ^ 2) : ℝ) : ℂ) := by
      ext w
      change 𝓕 (⇑(hermiteGauss k t ht)) w = _
      exact ih w
    have hd_star : HasFDerivAt (fun w : ℂ => star w) 𝓥.toContinuousLinearMap               ζ :=
      𝓥.toContinuousLinearMap.hasFDerivAt              
    have hd_pow : HasFDerivAt (fun w : ℂ => (star w) ^ k)
        (((k : ℂ) * (star ζ) ^ (k - 1)) • 𝓥.toContinuousLinearMap              ) ζ := by
      refine (hd_star.pow k).congr_fderiv ?_
      ext v
      simp [nsmul_eq_mul]
    have hd_exp : HasFDerivAt (fun w : ℂ => ((𝒜        (-(Real.pi / t) * ‖w‖ ^ 2) : ℝ) : ℂ))
        ((𝓃.comp                 (𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) •
          ((-2 * (Real.pi / t)) • innerSL ℝ ζ)))) ζ := by
      have hre : HasFDerivAt (fun w : ℂ => 𝒜        (-(Real.pi / t) * ‖w‖ ^ 2))
          (𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) • ((-2 * (Real.pi / t)) • innerSL ℝ ζ)) ζ := by
        have h := ((real_exp_neg_mul_norm_sq_smooth (Real.pi / t)).differentiable (by simp) ζ).hasFDerivAt
        rwa [congrFun (fderiv_real_exp_neg_mul_norm_sq (Real.pi / t)) ζ] at h
      exact 𝓃.hasFDerivAt.comp                 ζ hre
    have hd_prod : HasFDerivAt (⇑Ff)
        ((ck * (star ζ) ^ k) • (𝓃.comp                 (𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) •
          ((-2 * (Real.pi / t)) • innerSL ℝ ζ))) +
        (((𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ)) •
          (ck • (((k : ℂ) * (star ζ) ^ (k - 1)) • 𝓥.toContinuousLinearMap              ))) ζ := by
      rw [hFf_eq]
      exact (hd_pow.const_mul ck).mul hd_exp
    have hfd_val : ∀ v : ℂ, fderiv ℝ (⇑Ff) ζ v =
        ck * (star ζ) ^ k * ((𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) * (-2 * (Real.pi / t) * inner ℝ ζ v) : ℝ) : ℂ) +
        ((𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ) * ck * (k : ℂ) * (star ζ) ^ (k - 1) * star v := by
      intro v
      rw [hd_prod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, 𝓰                      ,
        innerSL_apply_apply, ContinuousLinearEquiv.coe_coe, 𝔯                    , RCLike.star_def,
        smul_eq_mul]
      ring
    have hre : inner ℝ ζ (1 : ℂ) = ζ.re := by simp [𝓵            ]
    have him : inner ℝ ζ Complex.I = ζ.im := by simp [𝓵            ]
    have hstar : (ζ.re : ℂ) - Complex.I * (ζ.im : ℂ) = star ζ := by
      apply 𝔗           <;> simp
    have hcr : star (1 : ℂ) - Complex.I * star Complex.I = 0 := by simp
    have h2piI : (-(2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hsimp : fderiv ℝ (⇑Ff) ζ (1 : ℂ) - Complex.I * fderiv ℝ (⇑Ff) ζ Complex.I =
        (-(2 * (Real.pi : ℂ) * Complex.I)) *
          ((-Complex.I) ^ (k + 1) * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1 + 1)) * (star ζ) ^ (k + 1) *
            ((𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ)) := by
      rw [hfd_val 1, hfd_val Complex.I, hre, him]
      set E : ℂ := ((𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ)
      have hfactor :
          (ck * (star ζ) ^ k * ↑(𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) * (-2 * (Real.pi / t) * ζ.re)) +
            E * ck * ↑k * (star ζ) ^ (k - 1) * star 1) -
          Complex.I * (ck * (star ζ) ^ k * ↑(𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) * (-2 * (Real.pi / t) * ζ.im)) +
            E * ck * ↑k * (star ζ) ^ (k - 1) * star Complex.I) =
          ck * (star ζ) ^ k * E * (-(2 * (Real.pi : ℂ) / (t : ℂ))) * ((ζ.re : ℂ) - Complex.I * (ζ.im : ℂ)) +
          E * ck * ↑k * (star ζ) ^ (k - 1) * (star (1 : ℂ) - Complex.I * star Complex.I) := by
        dsimp only [E]; push_cast; ring
      rw [hfactor, hcr, mul_zero, add_zero, hstar]
      have hp1 : (-Complex.I) ^ (k + 1) = (-Complex.I) ^ k * (-Complex.I) := pow_succ _ k
      have hp2 : (((t⁻¹ : ℝ) : ℂ) ^ (k + 1 + 1)) = (((t⁻¹ : ℝ) : ℂ) ^ (k + 1)) * ((t : ℂ)⁻¹) := by
        rw [pow_succ, 𝔩                 ]
      have hp3 : (star ζ) ^ (k + 1) = (star ζ) ^ k * star ζ := pow_succ _ k
      rw [hp1, hp2, hp3, div_eq_mul_inv]
      dsimp only [ck]
      have hI2 : Complex.I ^ 2 = -1 := 𝔰           
      linear_combination (-(2 * (Real.pi : ℂ) * (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1)) *
        (t : ℂ)⁻¹ * (star ζ) ^ k * star ζ * E)) * hI2
    exact mul_left_cancel₀ h2piI (hFcomb_clean.trans hsimp)

/-! ### Part 3: Radial profile `Φ_k`, scaling of `rieszPow`, and Gaussian–Mellin evaluation -/

noncomputable def rieszKernelFourier (k : ℕ) (ξ : ℂ) : ℂ :=
  ((‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)

noncomputable def phiComplex (k : ℕ) (w : ℂ) : ℂ :=
  𝓕⁻ (rieszKernelFourier k) w

noncomputable def phiRadial (k : ℕ) (r : ℝ) : ℂ :=
  phiComplex k (r : ℂ)

lemma rieszKernelFourier_integrable (k : ℕ) :
    Integrable (rieszKernelFourier k) volume := by
  have h1 : Integrable (fun ξ : ℂ => ‖ξ‖ ^ (k : ℝ) * 𝒜        (-Real.pi * ‖ξ‖ ^ (2 : ℝ))) volume := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℂ => ‖ξ‖ ^ (k : ℝ) * 𝒜        (-Real.pi * ‖ξ‖ ^ (2 : ℝ))) volume :=
      ((continuous_norm.rpow_const (fun _ => Or.inr (𝔖               k))).mul
        (𝒴.comp                   (continuous_const.mul
          (continuous_norm.rpow_const (fun _ => Or.inr (by norm_num)))))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hlt : (∫⁻ ξ : ℂ, ‖‖ξ‖ ^ (k : ℝ) * 𝒜        (-Real.pi * ‖ξ‖ ^ (2 : ℝ))‖ₑ) < ⊤ := by
      have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℂ,
          ‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2) ≤ C * 𝒜        (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
        obtain ⟨C, hC⟩ := decay_exp_neg_mul_norm_sq (c := Real.pi / 2) (by positivity) 0 k
        refine ⟨max C 0, le_max_right _ _, fun ξ => ?_⟩
        have hξ := hC ξ
        rw [norm_iteratedFDeriv_zero, 𝒪                   (𝒦            _).le] at hξ
        calc ‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)
            = (‖ξ‖ ^ k * 𝒜        (-(Real.pi / 2) * ‖ξ‖ ^ 2)) *
                𝒜        (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
              rw [mul_assoc, ← 𝓉           ]; congr 2; ring
          _ ≤ max C 0 * 𝒜        (-(Real.pi / 2) * ‖ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (le_trans hξ (le_max_left _ _)) (𝒦            _).le
      obtain ⟨C, hC0, hC⟩ := hC
      have hg_int : Integrable (fun ξ : ℂ => C * 𝒜        (-(Real.pi / 2) * ‖ξ‖ ^ 2)) volume := by
        have hg := ((realGaussSchwartz (1 / 2) (by norm_num)).integrable (μ := volume)).const_mul C
        convert hg using 1
        ext ξ
        rw [realGaussSchwartz_apply]
        congr 2; ring
      have hdom : ∀ ξ : ℂ,
          ‖‖ξ‖ ^ (k : ℝ) * 𝒜        (-Real.pi * ‖ξ‖ ^ (2 : ℝ))‖ ≤
            C * 𝒜        (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
        intro ξ
        rw [𝒪                   (by positivity), 𝓏                , 𝓊            ]
        exact hC ξ
      exact (hg_int.mono' hmeas (ae_of_all _ hdom)).2
    exact hlt
  have hrew : rieszKernelFourier k =
      fun ξ : ℂ => ((‖ξ‖ ^ (k : ℝ) * 𝒜        (-Real.pi * ‖ξ‖ ^ (2 : ℝ)) : ℝ) : ℂ) := by
    ext ξ; simp [rieszKernelFourier, 𝓏                ]
  rw [hrew]
  exact 𝓃.integrable_comp                 h1

lemma rieszKernelFourier_memLp_two (k : ℕ) :
    MemLp (rieszKernelFourier k) 2 volume := by
  have hcont : Continuous (rieszKernelFourier k) := by
    unfold rieszKernelFourier
    fun_prop
  have hsq : Integrable (fun ξ : ℂ => ‖rieszKernelFourier k ξ‖ ^ 2) volume := by
    have hrew : (fun ξ : ℂ => ‖rieszKernelFourier k ξ‖ ^ 2) =
        fun ξ : ℂ => ‖ξ‖ ^ (2 * k) * 𝒜        (-(2 * Real.pi) * ‖ξ‖ ^ 2) := by
      ext ξ
      simp only [rieszKernelFourier, 𝒵                ,
        𝒪                   (mul_nonneg (pow_nonneg (norm_nonneg _) _) (𝒦            _).le),
        mul_pow, ← pow_mul, mul_comm k 2, ← 𝓿               ]
      congr 2; ring
    rw [hrew]
    obtain ⟨C, hC⟩ := decay_exp_neg_mul_norm_sq (c := Real.pi) 𝒬           0 (2 * k)
    have hg_int : Integrable (fun ξ : ℂ => max C 0 * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) volume := by
      have hg := ((realGaussSchwartz 1 zero_lt_one).integrable (μ := volume)).const_mul (max C 0)
      convert hg using 1
      ext ξ
      rw [realGaussSchwartz_apply]
      congr 2; ring
    refine hg_int.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    have hξ := hC ξ
    rw [norm_iteratedFDeriv_zero, 𝒪                   (𝒦            _).le] at hξ
    rw [𝒪                   (by positivity)]
    calc ‖ξ‖ ^ (2 * k) * 𝒜        (-(2 * Real.pi) * ‖ξ‖ ^ 2)
        = (‖ξ‖ ^ (2 * k) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2) := by
          rw [mul_assoc, ← 𝓉           ]; congr 2; ring
      _ ≤ max C 0 * 𝒜        (-Real.pi * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_trans hξ (le_max_left _ _)) (𝒦            _).le
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  exact hsq

lemma phiComplex_continuous (k : ℕ) : Continuous (phiComplex k) := by
  unfold phiComplex
  have hcont : Continuous (fun p : ℂ × ℂ => (-innerₗ ℂ) p.1 p.2) :=
    (continuous_inner (𝕜 := ℝ)).neg
  exact VectorFourier.fourierIntegral_continuous 𝔂                           hcont
    (rieszKernelFourier_integrable k)

lemma phiComplex_norm_le (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖phiComplex k w‖ ≤ M := by
  refine ⟨∫ ξ : ℂ, ‖rieszKernelFourier k ξ‖, integral_nonneg (fun _ => norm_nonneg _), fun w => ?_⟩
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

lemma phiComplex_memLp_two (k : ℕ) : MemLp (phiComplex k) 2 volume := by
  have hae := fourierInv_ae_eq_Lp (rieszKernelFourier_integrable k) (rieszKernelFourier_memLp_two k)
  exact (Lp.memLp _).ae_eq hae.symm

lemma phiComplex_radial (k : ℕ) (w : ℂ) : phiComplex k w = phiRadial k ‖w‖ := by
  unfold phiRadial phiComplex
  by_cases hw : w = 0
  · subst hw; simp
  · set u : ℂ := w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_ne_zero_iff.mpr hw]
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    let A : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun z => u * z
        invFun := fun z => u⁻¹ * z
        left_inv := fun z => by simp [← mul_assoc, inv_mul_cancel₀ hu_ne]
        right_inv := fun z => by simp [← mul_assoc, mul_inv_cancel₀ hu_ne]
        map_add' := fun x y => mul_add u x y
        map_smul' := fun r x => by simp [𝓍                ]; ring
        norm_map' := fun z => by simp [hu_norm] }
    have hAw : A (‖w‖ : ℂ) = w := by
      change u * (‖w‖ : ℂ) = w
      simp [u, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
    have hcomp : rieszKernelFourier k ∘ A = rieszKernelFourier k := by
      ext ξ
      simp [rieszKernelFourier, A, hu_norm]
    conv_lhs => rw [← hAw]
    rw [← 𝕘                                   A, hcomp]

lemma rieszPow_hermiteGauss (k : ℕ) {t : ℝ} (ht : 0 < t) (x : ℂ) :
    rieszPow k (⇑(hermiteGauss k t ht)) x =
      (-Complex.I) ^ k * ((t ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        phiRadial k (𝓾         t * ‖x‖) := by
  unfold rieszPow
  have hzero : volume ({0} : Set ℂ) = 0 := by simp
  have hae_ne : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ 0 := by rw [ae_iff]; simp [hzero]
  have hae_eq : (fun ζ : ℂ => (ζ / (‖ζ‖ : ℂ)) ^ k * 𝓕 (⇑(hermiteGauss k t ht)) ζ) =ᵐ[volume]
      fun ζ : ℂ => (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1)) *
        ((‖ζ‖ ^ k * 𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [hae_ne] with ζ hζ
    rw [fourier_hermiteGauss k ht ζ]
    have hprod : (ζ / (‖ζ‖ : ℂ)) * star ζ = (‖ζ‖ : ℂ) := by
      have hconj : ζ * star ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, 𝔫                ]
        norm_cast
      have hnorm_ne : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ)
      rw [div_mul_eq_mul_div, hconj, 𝔇                 , sq, mul_div_cancel_right₀ _ hnorm_ne]
    calc (ζ / (‖ζ‖ : ℂ)) ^ k *
            ((-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) * (star ζ) ^ k *
              ↑(𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2)))
        = (-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
            ((ζ / (‖ζ‖ : ℂ)) * star ζ) ^ k * ↑(𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2)) := by
          rw [mul_pow]; ring
      _ = (-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
            ↑(‖ζ‖ ^ k * 𝒜        (-(Real.pi / t) * ‖ζ‖ ^ 2)) := by
          rw [hprod]; push_cast; ring
  rw [𝓠                             , 𝕗                     hae_eq, ← 𝓠                             ]
  rw [𝓬                 ]
  have hpull : (∫ v : ℂ, 𝒸                (inner ℝ v x) •
      ((-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
        ↑(‖v‖ ^ k * 𝒜        (-(Real.pi / t) * ‖v‖ ^ 2)))) =
      (-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
        ∫ v : ℂ, 𝒸                (inner ℝ v x) •
          ((‖v‖ ^ k * 𝒜        (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr 1; ext v
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hpull]
  -- Change of variables `v = Real.sqrt t • ξ` in the integral over `ℂ`.
  set s : ℝ := 𝓾         t
  have hs_pos : 0 < s := 𝔙.mpr             ht
  have hs_sq : s ^ 2 = t := 𝔚            ht.le
  have hchg : (∫ v : ℂ, 𝒸                (inner ℝ v x) •
      ((‖v‖ ^ k * 𝒜        (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ)) =
      ((s ^ 2 : ℝ) : ℂ) * ∫ ξ : ℂ, 𝒸                (inner ℝ (s • ξ) x) •
        ((‖s • ξ‖ ^ k * 𝒜        (-(Real.pi / t) * ‖s • ξ‖ ^ 2) : ℝ) : ℂ) := by
    have h := Measure.integral_comp_smul (μ := (volume : Measure ℂ))
      (fun v : ℂ => 𝒸                (inner ℝ v x) •
        ((‖v‖ ^ k * 𝒜        (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ)) s
    rw [𝓽                           , abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs_pos))] at h
    have h2 : ((s ^ 2 : ℝ) : ℂ) * (((s ^ 2)⁻¹ : ℝ) •
        ∫ v : ℂ, 𝒸                (inner ℝ v x) •
          ((‖v‖ ^ k * 𝒜        (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ)) =
        ∫ v : ℂ, 𝒸                (inner ℝ v x) •
          ((‖v‖ ^ k * 𝒜        (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ) := by
      rw [𝓍                , ← mul_assoc]
      have : ((s ^ 2 : ℝ) : ℂ) * (((s ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← 𝒳                 , mul_inv_cancel₀ (pow_ne_zero 2 hs_pos.ne'), 𝔨                 ]
      rw [this, one_mul]
    rw [← h2, ← h]
  rw [hchg]
  have hinner : ∀ ξ : ℂ, inner ℝ (s • ξ) x = inner ℝ ξ (s • x) := fun ξ => by
    rw [real_inner_smul_left, real_inner_smul_right]
  have hnorm_s : ∀ ξ : ℂ, ‖s • ξ‖ = s * ‖ξ‖ := fun ξ => by
    rw [norm_smul, 𝒪                   hs_pos.le]
  have hexp_s : ∀ ξ : ℂ, -(Real.pi / t) * ‖s • ξ‖ ^ 2 = -Real.pi * ‖ξ‖ ^ 2 := fun ξ => by
    rw [hnorm_s, mul_pow, hs_sq]
    field_simp [ht.ne']
  have hint_eq : (∫ ξ : ℂ, 𝒸                (inner ℝ (s • ξ) x) •
      ((‖s • ξ‖ ^ k * 𝒜        (-(Real.pi / t) * ‖s • ξ‖ ^ 2) : ℝ) : ℂ)) =
      ((s ^ k : ℝ) : ℂ) * phiComplex k (s • x) := by
    unfold phiComplex rieszKernelFourier
    rw [𝓬                 , ← integral_const_mul]
    congr 1; ext ξ
    rw [hinner, hexp_s, hnorm_s, mul_pow]
    simp only [Circle.smul_def, smul_eq_mul]
    push_cast; ring
  rw [hint_eq, phiComplex_radial, norm_smul, 𝒪                   hs_pos.le]
  have hscalar : ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) * ((s ^ 2 : ℝ) : ℂ) * ((s ^ k : ℝ) : ℂ) =
      ((t ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hs_sq, ← 𝔇                 , ← 𝒳                 , ← 𝒳                 ]
    congr 1
    have hs_rpow : s ^ k = t ^ ((k : ℝ) / 2) := by
      rw [show s = t ^ ((1 : ℝ) / 2) from 𝔏                 t,
        ← 𝓏                 (t ^ ((1 : ℝ) / 2)) k, ← 𝓑             ht.le]
      congr 1; ring
    rw [hs_rpow, pow_succ, mul_assoc (t⁻¹ ^ k), inv_mul_cancel₀ ht.ne', mul_one, inv_pow,
      ← 𝓏                 t k, ← 𝓣             ht.le, ← 𝒰             ht]
    congr 1; ring
  calc (-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
          (((s ^ 2 : ℝ) : ℂ) * (((s ^ k : ℝ) : ℂ) * phiRadial k (s * ‖x‖)))
      = (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1) * ((s ^ 2 : ℝ) : ℂ) * ((s ^ k : ℝ) : ℂ)) *
          phiRadial k (s * ‖x‖) := by ring
    _ = (-Complex.I) ^ k * ((t ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * phiRadial k (s * ‖x‖) := by
        rw [hscalar]

/-! ### Part 4: Polar and logarithmic-polar integration on `ℂ` -/

lemma lintegral_radial_complex (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ x : ℂ, f ‖x‖ = 𝒞              (2 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), 𝒞              r * f r := by
  rw [← 𝔬                                     , polarCoord_target]
  simp_rw [𝓼                           , smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmul1 : (fun p : ℝ × ℝ => 𝒞              p.1 * f |p.1|) =
      fun p : ℝ × ℝ => (𝒞              p.1 * f |p.1|) * (1 : ENNReal) := by
    ext p; simp
  have hprod := lintegral_prod_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
    (f := fun r : ℝ => 𝒞              r * f |r|) (g := fun _ : ℝ => (1 : ENNReal))
    (𝓀.measurable.mul                         (hf.comp continuous_abs.measurable)).aemeasurable
    aemeasurable_const
  rw [hmul1, hprod]
  have h1 : ∫⁻ r in Set.Ioi (0 : ℝ), 𝒞              r * f |r| =
      ∫⁻ r in Set.Ioi (0 : ℝ), 𝒞              r * f r := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [abs_of_pos hr]
  have h2 : ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ENNReal) = 𝒞              (2 * Real.pi) := by
    rw [setLIntegral_one, 𝔑              ]
    congr 1; ring
  rw [h1, h2, mul_comm]

lemma lintegral_log_polar_complex (H : ℝ → ENNReal) (hH : Measurable H) :
    ∫⁻ x : ℂ, ‖x‖ₑ ^ (-2 : ℝ) * H (𝒯        (‖x‖ ^ 2)) =
      𝒞              Real.pi * ∫⁻ s : ℝ, H s := by
  have hmeas_f : Measurable (fun r : ℝ => 𝒞              r ^ (-2 : ℝ) * H (𝒯        (r ^ 2))) :=
    (𝓀.measurable.pow_const                         (-2 : ℝ)).mul
      (hH.comp (𝕕.comp                   (measurable_id.pow_const 2)))
  have hrad := lintegral_radial_complex (fun r => 𝒞              r ^ (-2 : ℝ) * H (𝒯        (r ^ 2))) hmeas_f
  have hrew : (fun x : ℂ => ‖x‖ₑ ^ (-2 : ℝ) * H (𝒯        (‖x‖ ^ 2))) =
      fun x : ℂ => 𝒞              ‖x‖ ^ (-2 : ℝ) * H (𝒯        (‖x‖ ^ 2)) := by
    ext x; rw [ofReal_norm]
  rw [hrew, hrad]
  have hsub : ∫⁻ r in Set.Ioi (0 : ℝ), 𝒞              r * (𝒞              r ^ (-2 : ℝ) * H (𝒯        (r ^ 2))) =
      𝒞              (1 / 2) * ∫⁻ s : ℝ, H s := by
    have himg : (fun s : ℝ => 𝒜        (s / 2)) '' 𝓐        = Set.Ioi (0 : ℝ) := by
      ext r; simp only [𝓓            , 𝓻           , true_and, 𝒾          ]
      constructor
      · rintro ⟨s, rfl⟩; exact 𝒦            _
      · intro hr; exact ⟨2 * 𝒯        r, by rw [mul_div_cancel_left₀ _ two_ne_zero, 𝓎            hr]⟩
    have hderiv : ∀ s ∈ (𝓐        : Set ℝ),
        HasDerivWithinAt (fun u : ℝ => 𝒜        (u / 2)) ((1 / 2) * 𝒜        (s / 2)) 𝓐        s := by
      intro s _
      have h : HasDerivAt (fun u : ℝ => 𝒜        (u / 2)) ((1 / 2) * 𝒜        (s / 2)) s := by
        simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id' s).div_const 2).exp
      exact h.hasDerivWithinAt
    have hinj : 𝓪         (fun s : ℝ => 𝒜        (s / 2)) 𝓐        := fun a _ b _ h => by
      have h1 := 𝓭                  h
      linarith
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj]
    rw [Measure.restrict_univ, ← lintegral_const_mul' _ _ 𝓌                    ]
    congr 1; ext s
    have hexp_pos : 0 < 𝒜        (s / 2) := 𝒦            _
    rw [abs_of_pos (mul_pos (by norm_num) hexp_pos)]
    have hlog : 𝒯        (𝒜        (s / 2) ^ 2) = s := by
      rw [← 𝓿               , 𝔛           ]; ring
    rw [hlog]
    have hcancel : 𝒞              (1 / 2 * 𝒜        (s / 2)) *
        (𝒞              (𝒜        (s / 2)) * 𝒞              (𝒜        (s / 2)) ^ (-2 : ℝ)) =
        𝒞              (1 / 2) := by
      rw [𝒱                  (by norm_num), mul_assoc]
      have h1 : 𝒞              (𝒜        (s / 2)) *
          (𝒞              (𝒜        (s / 2)) * 𝒞              (𝒜        (s / 2)) ^ (-2 : ℝ)) = 1 := by
        rw [← mul_assoc, ← 𝒱                  hexp_pos.le, ← sq,
          𝒿                          hexp_pos, ← 𝒱                  (sq_nonneg _),
          ← 𝓊            , ← 𝒰             hexp_pos]
        norm_num
      rw [h1, mul_one]
    calc 𝒞              (1 / 2 * 𝒜        (s / 2)) *
            (𝒞              (𝒜        (s / 2)) * (𝒞              (𝒜        (s / 2)) ^ (-2 : ℝ) * H s))
        = (𝒞              (1 / 2 * 𝒜        (s / 2)) *
            (𝒞              (𝒜        (s / 2)) * 𝒞              (𝒜        (s / 2)) ^ (-2 : ℝ))) * H s := by
          ring
      _ = 𝒞              (1 / 2) * H s := by rw [hcancel]
  rw [hsub, ← mul_assoc, ← 𝒱                  (by positivity)]
  congr 2; ring

lemma integral_log_polar_complex (H : ℝ → ℂ) :
    ∫ x : ℂ, ((‖x‖ ^ (-2 : ℝ) : ℝ) : ℂ) * H (𝒯        (‖x‖ ^ 2)) =
      (Real.pi : ℂ) * ∫ s : ℝ, H s := by
  rw [← 𝔮                                    , polarCoord_target]
  simp_rw [𝓼                           , 𝓍                ]
  have hprod : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (p.1 : ℂ) * (((|p.1| ^ (-2 : ℝ) : ℝ) : ℂ) * H (𝒯        (|p.1| ^ 2))) =
      (∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * (((|r| ^ (-2 : ℝ) : ℝ) : ℂ) * H (𝒯        (|r| ^ 2)))) *
        ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ) := by
    have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun r : ℝ => (r : ℂ) * (((|r| ^ (-2 : ℝ) : ℝ) : ℂ) * H (𝒯        (|r| ^ 2))))
      (g := fun _ : ℝ => (1 : ℂ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
    simpa [Measure.volume_eq_prod] using h
  rw [hprod]
  have hang : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [setIntegral_const, 𝓍                , mul_one, Measure.real_def, 𝔑              ,
      𝓁                     (by linarith [𝒬          ])]
    push_cast; ring
  rw [hang]
  have hrad : ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * (((|r| ^ (-2 : ℝ) : ℝ) : ℂ) * H (𝒯        (|r| ^ 2))) =
      ((1 / 2 : ℝ) : ℂ) * ∫ s : ℝ, H s := by
    have hcongr : ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * (((|r| ^ (-2 : ℝ) : ℝ) : ℂ) * H (𝒯        (|r| ^ 2))) =
        ∫ r in Set.Ioi (0 : ℝ), ((r⁻¹ : ℝ) : ℂ) * H (𝒯        (r ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [abs_of_pos hr, ← mul_assoc, ← 𝒳                 ]
      congr 2
      nth_rw 1 [← 𝒽             r]
      rw [← 𝒰             hr]
      norm_num [𝓯                ]
    rw [hcongr]
    have himg : (fun s : ℝ => 𝒜        (s / 2)) '' 𝓐        = Set.Ioi (0 : ℝ) := by
      ext r; simp only [𝓓            , 𝓻           , true_and, 𝒾          ]
      constructor
      · rintro ⟨s, rfl⟩; exact 𝒦            _
      · intro hr; exact ⟨2 * 𝒯        r, by rw [mul_div_cancel_left₀ _ two_ne_zero, 𝓎            hr]⟩
    have hderiv : ∀ s ∈ (𝓐        : Set ℝ),
        HasDerivWithinAt (fun u : ℝ => 𝒜        (u / 2)) ((1 / 2) * 𝒜        (s / 2)) 𝓐        s := by
      intro s _
      have h : HasDerivAt (fun u : ℝ => 𝒜        (u / 2)) ((1 / 2) * 𝒜        (s / 2)) s := by
        simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id' s).div_const 2).exp
      exact h.hasDerivWithinAt
    have hinj : 𝓪         (fun s : ℝ => 𝒜        (s / 2)) 𝓐        := fun a _ b _ h => by
      have h1 := 𝓭                  h
      linarith
    rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
      Measure.restrict_univ, ← integral_const_mul]
    congr 1; ext s
    have hexp_pos : 0 < 𝒜        (s / 2) := 𝒦            _
    rw [abs_of_pos (mul_pos (by norm_num) hexp_pos), 𝓍                , ← mul_assoc,
      ← 𝒳                 ]
    have hlog : 𝒯        (𝒜        (s / 2) ^ 2) = s := by
      rw [← 𝓿               , 𝔛           ]; ring
    rw [hlog, mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one]
  rw [hrad]
  push_cast; ring

/-! ### Part 5: Integrability and exact Gaussian–Mellin evaluation of `‖x‖^(-2/q) * Φ_k(x)` -/

lemma integrableOn_rpow_mul_exp_neg_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s ^ (a - 1) * 𝒜        (-b * s)) (Set.Ioi 0) volume := by
  have h1 : IntegrableOn (fun u : ℝ => 𝒜        (-u) * u ^ (a - 1)) (Set.Ioi 0) volume :=
    𝔀                             ha
  have himg : (fun s : ℝ => b * s) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [𝓓            , 𝒾          ]
    exact ⟨fun ⟨s, hs, hsu⟩ => hsu ▸ mul_pos hb hs,
      fun hu => ⟨u / b, div_pos hu hb, mul_div_cancel₀ u hb.ne'⟩⟩
  have hd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => b * x) b (Set.Ioi 0) s := fun s _ => by
    simpa [mul_one] using ((hasDerivAt_id' s).const_mul b).hasDerivWithinAt
  have hinj : 𝓪         (fun x : ℝ => b * x) (Set.Ioi 0) := fun _ _ _ _ h => mul_left_cancel₀ hb.ne' h
  rw [← himg] at h1
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj _).mp h1
  refine IntegrableOn.congr_fun (h2.const_mul (b⁻¹ * b ^ (-(a - 1)))) (fun s hs => ?_) measurableSet_Ioi
  have hs0 : 0 < s := hs
  rw [abs_of_pos hb, smul_eq_mul, 𝓒             hb.le hs0.le]
  have hbc : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
    rw [← 𝒰             hb, neg_add_cancel, 𝓫             ]
  have hneg : -(b * s) = -b * s := by ring
  rw [hneg]
  calc b⁻¹ * b ^ (-(a - 1)) * (b * (𝒜        (-b * s) * (b ^ (a - 1) * s ^ (a - 1))))
      = (b⁻¹ * b) * (b ^ (-(a - 1)) * b ^ (a - 1)) * (s ^ (a - 1) * 𝒜        (-b * s)) := by ring
    _ = s ^ (a - 1) * 𝒜        (-b * s) := by rw [inv_mul_cancel₀ hb.ne', hbc, one_mul, one_mul]

lemma integrable_rpow_mul_phiComplex (k : ℕ) {p : ℝ} (hp : 2 < p) :
    Integrable (fun x : ℂ => ((‖x‖ ^ (-2 / (p / (p - 1))) : ℝ) : ℂ) * phiComplex k x) volume := by
  set q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by
    dsimp only [q]; rw [one_lt_div (by linarith : 0 < p - 1)]; linarith
  have hq2 : q < 2 := by
    dsimp only [q]; rw [div_lt_iff₀ (by linarith : 0 < p - 1)]; linarith
  have hq_pos : 0 < q := by linarith
  have hmeas : AEStronglyMeasurable
      (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x) volume := by
    have hm1 : Measurable (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ)) :=
      𝒶.measurable.comp                         (continuous_norm.measurable.pow_const (-2 / q))
    exact hm1.aestronglyMeasurable.mul (phiComplex_continuous k).aestronglyMeasurable
  let B : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  -- Part A: Integrable on the unit ball `B` using boundedness of `phiComplex k`.
  have hOnB : IntegrableOn (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x) B volume := by
    obtain ⟨M, hM0, hM⟩ := phiComplex_norm_le k
    have hrad_B : ∫⁻ x : ℂ, B.indicator (fun y => ‖y‖ₑ ^ (-2 / q)) x < ⊤ := by
      have hrew : (fun x : ℂ => B.indicator (fun y => ‖y‖ₑ ^ (-2 / q)) x) =
          fun x : ℂ => (if ‖x‖ ≤ 1 then 𝒞              ‖x‖ ^ (-2 / q) else 0) := by
        ext x; by_cases hx : ‖x‖ ≤ 1
        · have hxB : x ∈ B := by simpa [B] using hx
          simp [hx, hxB, ofReal_norm]
        · have hxB : x ∉ B := by simpa [B] using hx
          simp [hx, hxB]
      rw [hrew, lintegral_radial_complex (fun r => if r ≤ 1 then 𝒞              r ^ (-2 / q) else 0)
        (Measurable.ite measurableSet_Iic (𝓀.measurable.pow_const                         _) measurable_const)]
      apply 𝓗                  𝒷                    
      have hIoc : ∫⁻ r in Set.Ioi (0 : ℝ),
            𝒞              r * (if r ≤ 1 then 𝒞              r ^ (-2 / q) else 0) =
          ∫⁻ r in Set.Ioc (0 : ℝ) 1, 𝒞              (r ^ (1 - 2 / q)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext r
        by_cases h1 : 0 < r
        · by_cases h2 : r ≤ 1
          · simp only [𝒾          , 𝔊          , h1, h2, and_self, 𝓆                   , ↓reduceIte]
            rw [𝒿                          h1, ← 𝒱                  h1.le,
              show r * r ^ (-2 / q) = r ^ (1 - 2 / q) from by
                nth_rw 1 [← 𝒽             r]; rw [← 𝒰             h1]; ring_nf]
          · simp [𝒾          , 𝔊          , h1, h2]
        · simp [𝒾          , 𝔊          , h1]
      rw [hIoc]
      have hexp : (-1 : ℝ) < 1 - 2 / q := by
        have h : 2 / q < 2 := by rw [div_lt_iff₀ hq_pos]; linarith
        linarith
      have hint_Ioc : IntegrableOn (fun r : ℝ => r ^ (1 - 2 / q)) (Set.Ioc 0 1) volume :=
        intervalIntegral.intervalIntegrable_rpow' hexp |>.1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => 𝒲                hr.1.le _))]
      exact 𝒷                    
    refine ⟨hmeas.restrict, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ x in B, ‖((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x‖ₑ ≤
        𝒞              M * ∫⁻ x : ℂ, B.indicator (fun y => ‖y‖ₑ ^ (-2 / q)) x := by
      rw [← lintegral_indicator hB_meas, ← lintegral_const_mul' _ _ 𝓌                    ]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · simp only [hx, 𝓆                   , enorm_mul]
        rw [mul_comm (𝒞              M)]
        apply mul_le_mul'
        · rw [← ofReal_norm, 𝒵                ,
            𝒪                   (𝒲                (norm_nonneg _) _),
            ← ofReal_norm]
          by_cases hx0 : x = 0
          · subst hx0
            have hneg : -2 / q < 0 := by rw [div_lt_iff₀ hq_pos]; norm_num
            simp [𝔔              hneg.ne]
          · rw [𝒿                          (norm_pos_iff.mpr hx0)]
        · rw [← ofReal_norm]; exact 𝓮                        (hM x)
      · simp [hx]
    exact lt_of_le_of_lt hle (𝓗                  𝒷                     hrad_B)
  -- Part B: Integrable on `Bᶜ` via Cauchy–Schwarz (`phiComplex k ∈ L^2` and `‖x‖^(-2/q) ∈ L^2(Bᶜ)`).
  have hOnBc : IntegrableOn (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x) Bᶜ volume := by
    let g : ℂ → ℂ := Bᶜ.indicator (fun x => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ))
    have hg_meas : AEStronglyMeasurable g volume :=
      (𝒶.measurable.comp                        
        (continuous_norm.measurable.pow_const (-2 / q))).aestronglyMeasurable.indicator hB_meas.compl
    have hg_L2 : MemLp g 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hg_meas]
      refine ⟨hg_meas.norm.pow 2, ?_⟩
      rw [HasFiniteIntegral]
      have hrad_Bc : ∫⁻ x : ℂ, ‖‖g x‖ ^ 2‖ₑ < ⊤ := by
        have hrew : (fun x : ℂ => ‖‖g x‖ ^ 2‖ₑ) =
            fun x : ℂ => if 1 < ‖x‖ then 𝒞              (‖x‖ ^ (-4 / q)) else 0 := by
          ext x
          by_cases hx : 1 < ‖x‖
          · have hxBc : x ∈ Bᶜ := by simpa [B] using hx
            have hpos : 0 < ‖x‖ := by linarith
            simp only [g, hxBc, 𝓆                   , hx, ↓reduceIte,
              𝒵                , 𝒪                   (𝒲                hpos.le _),
              ← ofReal_norm, 𝒪                   (sq_nonneg _)]
            congr 1
            rw [← 𝓊            , ← 𝓑             hpos.le]
            congr 1; ring
          · have hxBc : x ∉ Bᶜ := by simpa [B] using hx
            simp [g, hxBc, hx]
        rw [hrew, lintegral_radial_complex (fun r => if 1 < r then 𝒞              (r ^ (-4 / q)) else 0)
          (Measurable.ite measurableSet_Ioi
            (𝓀.measurable.comp                         (measurable_id.pow_const _)) measurable_const)]
        apply 𝓗                  𝒷                    
        have hIoi : ∫⁻ r in Set.Ioi (0 : ℝ),
              𝒞              r * (if 1 < r then 𝒞              (r ^ (-4 / q)) else 0) =
            ∫⁻ r in Set.Ioi (1 : ℝ), 𝒞              (r ^ (1 - 4 / q)) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          congr 1; ext r
          by_cases h1 : 1 < r
          · have h0 : 0 < r := by linarith
            simp only [𝒾          , h0, h1, 𝓆                   , ↓reduceIte]
            rw [← 𝒱                  h0.le]
            congr 1
            nth_rw 1 [← 𝒽             r]
            rw [← 𝒰             h0]
            ring_nf
          · simp [𝒾          , h1]
        rw [hIoi]
        have hexp : 1 - 4 / q < -1 := by
          have h : 2 < 4 / q := by rw [lt_div_iff₀ hq_pos]; linarith
          linarith
        have hint_Ioi : IntegrableOn (fun r : ℝ => r ^ (1 - 4 / q)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
        rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi
          (ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => 𝒲                (by have : 1 < r := hr; linarith) _))]
        exact 𝒷                    
      exact hrad_Bc
    have hmul : Integrable (fun x : ℂ => g x * phiComplex k x) volume :=
      hg_L2.integrable_mul (phiComplex_memLp_two k)
    have heq : (fun x : ℂ => g x * phiComplex k x) =
        Bᶜ.indicator (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x) := by
      ext x; by_cases hx : x ∈ Bᶜ <;> simp [g, hx]
    rwa [heq, integrable_indicator_iff hB_meas.compl] at hmul
  rw [← integrableOn_univ, ← 𝔍                    B]
  exact hOnB.union hOnBc

lemma integral_rpow_mul_phiComplex (k : ℕ) {p : ℝ} (hp : 2 < p) :
    ∫ x : ℂ, ((‖x‖ ^ (-2 / (p / (p - 1))) : ℝ) : ℂ) * phiComplex k x =
      ((Real.pi ^ (1 / (p / (p - 1)) - (k : ℝ) / 2) *
        (𝒥          (1 / p) * 𝒥          (1 / (p / (p - 1)) + (k : ℝ) / 2) /
          𝒥          (1 / (p / (p - 1)))) : ℝ) : ℂ) := by
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hGamma_q_pos : 0 < 𝒥          (1 / q) := 𝒻                     (by positivity)
  have hGamma_p_pos : 0 < 𝒥          (1 / p) := 𝒻                     (by positivity)
  -- Express `‖x‖^(-2/q)` as a Gaussian Mellin integral for `x ≠ 0`.
  have hmellin : ∀ x : ℂ, x ≠ 0 →
      ‖x‖ ^ (-2 / q) = (Real.pi ^ (1 / q) / 𝒥          (1 / q)) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) := by
    intro x hx
    have hpos : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos 𝒬           (sq_pos_of_pos (norm_pos_iff.mpr hx))
    have hG := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1 / q - 1) (b := Real.pi * ‖x‖ ^ 2)
      zero_lt_one (by linarith [div_pos zero_lt_one hq_pos]) hpos
    simp only [𝒽            , sub_add_cancel, div_one, mul_one] at hG
    rw [hG, 𝓒             𝒬.le           (sq_nonneg ‖x‖),
      ← 𝓊             ‖x‖, ← 𝓑             (norm_nonneg x)]
    have hpi_cancel : Real.pi ^ (1 / q) * Real.pi ^ (-(1 / q)) = 1 := by
      rw [← 𝒰             𝒬          , add_neg_cancel, 𝓫             ]
    have hexp_eq : 2 * -(1 / q) = -2 / q := by ring
    rw [hexp_eq]
    calc ‖x‖ ^ (-2 / q)
        = (Real.pi ^ (1 / q) * Real.pi ^ (-(1 / q))) * (𝒥          (1 / q) / 𝒥          (1 / q)) *
            ‖x‖ ^ (-2 / q) := by rw [hpi_cancel, div_self hGamma_q_pos.ne', one_mul, one_mul]
      _ = Real.pi ^ (1 / q) / 𝒥          (1 / q) *
            (Real.pi ^ (-(1 / q)) * ‖x‖ ^ (-2 / q) * 𝒥          (1 / q)) := by ring
  have hzero : volume ({0} : Set ℂ) = 0 := by simp
  have hae_ne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [hzero]
  -- Step 1: Replace `‖x‖^(-2/q)` by the Mellin integral and swap `∫ x` and `∫ s`.
  have hstep1 : ∫ x : ℂ, ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x =
      ((Real.pi ^ (1 / q) / 𝒥          (1 / q) : ℝ) : ℂ) *
        ∫ x : ℂ, ∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hae_ne] with x hx
    have hpos : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos 𝒬           (sq_pos_of_pos (norm_pos_iff.mpr hx))
    rw [hmellin x hx, 𝒳                 , mul_assoc]
    congr 1
    have hof : ((∫ s in Set.Ioi (0 : ℝ), s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) =
        ∫ s in Set.Ioi (0 : ℝ), ((s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) := by
      simpa [𝓰                      ] using
        (𝓃.integral_comp_comm                 (integrableOn_rpow_mul_exp_neg_mul (by positivity) hpos)).symm
    rw [hof, ← integral_mul_const]
  -- Joint integrability of `(x, s) ↦ s^(1/q-1) * exp(-(π ‖x‖^2) * s) * phiComplex k x` on `ℂ × Ioi 0`.
  have hjoint1 : Integrable
      (fun p : ℂ × ℝ => ((p.2 ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖p.1‖ ^ 2) * p.2) : ℝ) : ℂ) *
        phiComplex k p.1)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hmeas1 : AEStronglyMeasurable
        (fun p : ℂ × ℝ => ((p.2 ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖p.1‖ ^ 2) * p.2) : ℝ) : ℂ) *
          phiComplex k p.1)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hm_norm2 : Measurable (fun p : ℂ × ℝ => ‖p.1‖ ^ 2) :=
        (continuous_norm.measurable.comp measurable_fst).pow_const 2
      have hm : Measurable (fun p : ℂ × ℝ =>
          ((p.2 ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖p.1‖ ^ 2) * p.2) : ℝ) : ℂ) *
            phiComplex k p.1) :=
        (𝒶.measurable.comp                        
          ((measurable_snd.pow_const (1 / q - 1)).mul
            (𝒴.measurable.comp                  
              (((measurable_const.mul hm_norm2).neg).mul measurable_snd)))).mul
          ((phiComplex_continuous k).measurable.comp measurable_fst)
      exact hm.aestronglyMeasurable
    refine ⟨hmeas1, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas1.enorm]
    have hinner : ∀ᵐ x : ℂ ∂volume,
        ∫⁻ s in Set.Ioi (0 : ℝ),
            ‖((s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x‖ₑ =
          𝒞              (𝒥          (1 / q) / Real.pi ^ (1 / q)) *
            ‖((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x‖ₑ := by
      filter_upwards [hae_ne] with x hx
      have hpos : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos 𝒬           (sq_pos_of_pos (norm_pos_iff.mpr hx))
      have hfactor : ∀ s ∈ Set.Ioi (0 : ℝ),
          ‖((s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x‖ₑ =
            𝒞              (s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s)) * ‖phiComplex k x‖ₑ := by
        intro s hs
        rw [enorm_mul, ← ofReal_norm, 𝒵                ,
          𝒪                   (mul_nonneg (𝒲                hs.le _) (𝒦            _).le)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hfactor, lintegral_mul_const _ (by measurability)]
      have hint_s : IntegrableOn (fun s : ℝ => s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s))
          (Set.Ioi 0) volume := integrableOn_rpow_mul_exp_neg_mul (by positivity) hpos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => mul_nonneg (𝒲                hs.le _) (𝒦            _).le))]
      have hval : ∫ s in Set.Ioi (0 : ℝ), s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) =
          (𝒥          (1 / q) / Real.pi ^ (1 / q)) * ‖x‖ ^ (-2 / q) := by
        have hpiq_ne : Real.pi ^ (1 / q) ≠ 0 := (𝓅                    𝒬           _).ne'
        rw [hmellin x hx, ← mul_assoc]
        have hcancel : 𝒥          (1 / q) / Real.pi ^ (1 / q) * (Real.pi ^ (1 / q) / 𝒥          (1 / q)) = 1 := by
          field_simp [hGamma_q_pos.ne', hpiq_ne]
        rw [hcancel, one_mul]
      rw [hval, 𝒱                  (by positivity), mul_assoc, enorm_mul]
      congr 2
      rw [← ofReal_norm, 𝒵                , 𝒪                   (𝒲                (norm_nonneg _) _)]
    rw [lintegral_congr_ae hinner, lintegral_const_mul' _ _ 𝓌                    ]
    exact 𝓗                  𝒷                     (integrable_rpow_mul_phiComplex k hp).2
  -- Swap `∫ x` and `∫ s`!
  rw [hstep1, 𝓲                                    hjoint1]
  -- Step 2: For each `s > 0`, apply Fourier Fubini to `∫ x, exp(-π s ‖x‖^2) * phiComplex k x`.
  have hparseval : ∀ s ∈ Set.Ioi (0 : ℝ),
      ∫ x : ℂ, ((s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x =
        ∫ ξ : ℂ, ((s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) *
          (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hpull : ∫ x : ℂ, ((s ^ (1 / q - 1) * 𝒜        (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x =
        ((s ^ (1 / q - 1) : ℝ) : ℂ) * ∫ x : ℂ, 𝓕⁻ (rieszKernelFourier k) x * gaussSchwartz s hs_pos x := by
      rw [← integral_const_mul]
      congr 1; ext x
      rw [gaussSchwartz_apply, phiComplex]
      have hexp : -(Real.pi * ‖x‖ ^ 2) * s = -(Real.pi * s) * ‖x‖ ^ 2 := by ring
      rw [hexp]; push_cast; ring
    rw [hpull]
    have hFub := integral_fourierInv_mul_eq_of_integrable (rieszKernelFourier_integrable k)
      ((gaussSchwartz s hs_pos).integrable (μ := volume))
    rw [hFub, ← integral_const_mul]
    congr 1; ext ξ
    have hFinv_gauss : 𝓕⁻ (⇑(gaussSchwartz s hs_pos)) ξ =
        ((s⁻¹ : ℝ) : ℂ) * ((𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [𝓠                             , fourier_gaussSchwartz hs_pos (-ξ), norm_neg]
    rw [hFinv_gauss, rieszKernelFourier]
    have hspow : s ^ (1 / q - 1) * s⁻¹ = s ^ (1 / q - 2) := by
      rw [← 𝓯                 s, ← 𝒰             hs_pos]; congr 1; ring
    calc ((s ^ (1 / q - 1) : ℝ) : ℂ) *
            (((‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
              (((s⁻¹ : ℝ) : ℂ) * ((𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) : ℝ) : ℂ)))
        = (((s ^ (1 / q - 1) * s⁻¹) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hspow]
  rw [setIntegral_congr_fun measurableSet_Ioi hparseval]
  -- Integrability of the outer `ξ`-integrand `‖ξ‖^(k - 2/p) * exp(-π ‖ξ‖^2)`.
  have houter_int : Integrable (fun ξ : ℂ => ‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) volume := by
    have hmeas_ξ : AEStronglyMeasurable
        (fun ξ : ℂ => ‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) volume :=
      ((continuous_norm.measurable.pow_const ((k : ℝ) - 2 / p)).mul
        (𝒴.measurable.comp                  
          (measurable_const.mul (continuous_norm.measurable.pow_const 2)))).aestronglyMeasurable
    refine ⟨hmeas_ξ, ?_⟩
    rw [HasFiniteIntegral]
    have hrew_l : (fun ξ : ℂ => ‖‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)‖ₑ) =
        fun ξ : ℂ => 𝒞              (‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) := by
      ext ξ; rw [← ofReal_norm, 𝒪                   (by positivity)]
    rw [hrew_l, lintegral_radial_complex (fun r => 𝒞              (r ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * r ^ 2)))
      (𝓀.measurable.comp                         ((measurable_id.pow_const _).mul
        (𝒴.measurable.comp                   (measurable_const.mul (measurable_id.pow_const 2)))))]
    apply 𝓗                  𝒷                    
    have h1 : ∀ r ∈ Set.Ioi (0 : ℝ),
        𝒞              r * 𝒞              (r ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * r ^ 2)) =
          𝒞              (r ^ ((k : ℝ) - 2 / p + 1) * 𝒜        (-Real.pi * r ^ 2)) := by
      intro r hr
      rw [← 𝒱                  hr.le]
      congr 1
      rw [← mul_assoc, show r * r ^ ((k : ℝ) - 2 / p) = r ^ ((k : ℝ) - 2 / p + 1) from by
        nth_rw 1 [← 𝒽             r]; rw [← 𝒰             hr]; ring_nf]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1]
    have hG_int : IntegrableOn (fun u : ℝ => 𝒜        (-u) * u ^ ((1 / q + (k : ℝ) / 2) - 1))
        (Set.Ioi 0) volume := 𝔀                             (by positivity)
    have hsub_u : IntegrableOn (fun r : ℝ => r ^ ((k : ℝ) - 2 / p + 1) * 𝒜        (-Real.pi * r ^ 2))
        (Set.Ioi 0) volume := by
      have himg : (fun r : ℝ => Real.pi * r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext u; simp only [𝓓            , 𝒾          ]
        constructor
        · rintro ⟨r, hr, rfl⟩; positivity
        · intro hu; exact ⟨𝓾         (u / Real.pi), 𝔙.mpr             (div_pos hu 𝒬          ), by
            rw [𝔚            (div_nonneg hu.le 𝒬.le          ), mul_div_cancel₀ _ Real.pi_ne_zero]⟩
      have hd : ∀ r ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) (Set.Ioi 0) r := by
        intro r _
        have h : HasDerivAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) r := by
          refine ((hasDerivAt_pow 2 r).const_mul Real.pi).congr_deriv ?_
          ring
        exact h.hasDerivWithinAt
      have hinj : 𝓪         (fun x : ℝ => Real.pi * x ^ 2) (Set.Ioi 0) := fun a ha b hb h => by
        have hsq : a ^ 2 = b ^ 2 := mul_left_cancel₀ Real.pi_ne_zero h
        nlinarith [𝒾.mp           ha, 𝒾.mp           hb]
      rw [← himg] at hG_int
      have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj _).mp hG_int
      have hconst := hpull.const_mul ((2 * Real.pi)⁻¹ * Real.pi ^ (1 / p - (k : ℝ) / 2))
      refine IntegrableOn.congr_fun hconst (fun r hr => ?_) measurableSet_Ioi
      have hr0 : 0 < r := hr
      rw [abs_of_pos (by positivity), smul_eq_mul, 𝓒             𝒬.le           (sq_nonneg r)]
      nth_rw 2 [← 𝓊             r]
      rw [← 𝓑             hr0.le]
      have hexp_pi : 1 / p - (k : ℝ) / 2 + (1 / q + (k : ℝ) / 2 - 1) = 0 := by linarith [hpq]
      have hpi_c : Real.pi ^ (1 / p - (k : ℝ) / 2) * Real.pi ^ (1 / q + (k : ℝ) / 2 - 1) = 1 := by
        rw [← 𝒰             𝒬          , hexp_pi, 𝓫             ]
      have hr_c : r * r ^ (2 * (1 / q + (k : ℝ) / 2 - 1)) = r ^ ((k : ℝ) - 2 / p + 1) := by
        nth_rw 1 [← 𝒽             r]; rw [← 𝒰             hr0]
        have h2p : 2 / p = 2 * (1 / p) := by ring
        congr 1; linarith [hpq, h2p]
      have hneg_r : -(Real.pi * r ^ 2) = -Real.pi * r ^ 2 := by ring
      rw [hneg_r]
      calc (2 * Real.pi)⁻¹ * Real.pi ^ (1 / p - (k : ℝ) / 2) *
              (2 * Real.pi * r * (𝒜        (-Real.pi * r ^ 2) *
                (Real.pi ^ (1 / q + (k : ℝ) / 2 - 1) * r ^ (2 * (1 / q + (k : ℝ) / 2 - 1)))))
          = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) *
              (Real.pi ^ (1 / p - (k : ℝ) / 2) * Real.pi ^ (1 / q + (k : ℝ) / 2 - 1)) *
              ((r * r ^ (2 * (1 / q + (k : ℝ) / 2 - 1))) * 𝒜        (-Real.pi * r ^ 2)) := by ring
        _ = r ^ ((k : ℝ) - 2 / p + 1) * 𝒜        (-Real.pi * r ^ 2) := by
            rw [inv_mul_cancel₀ (by positivity), hpi_c, hr_c, one_mul, one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_u
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => mul_nonneg (𝒲                hr.le _) (𝒦            _).le))]
    exact 𝒷                    
  -- Step 3: Swap `∫ s` and `∫ ξ` on the nonnegative real integrand!
  have hjoint2 : Integrable
      (fun p : ℝ × ℂ => ((p.1 ^ (1 / q - 2) * 𝒜        (-(Real.pi / p.1) * ‖p.2‖ ^ 2) *
        (‖p.2‖ ^ k * 𝒜        (-Real.pi * ‖p.2‖ ^ 2)) : ℝ) : ℂ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hmeas2 : AEStronglyMeasurable
        (fun p : ℝ × ℂ => ((p.1 ^ (1 / q - 2) * 𝒜        (-(Real.pi / p.1) * ‖p.2‖ ^ 2) *
          (‖p.2‖ ^ k * 𝒜        (-Real.pi * ‖p.2‖ ^ 2)) : ℝ) : ℂ))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hm : Measurable (fun p : ℝ × ℂ =>
          ((p.1 ^ (1 / q - 2) * 𝒜        (-(Real.pi / p.1) * ‖p.2‖ ^ 2) *
            (‖p.2‖ ^ k * 𝒜        (-Real.pi * ‖p.2‖ ^ 2)) : ℝ) : ℂ)) :=
        𝒶.measurable.comp                        
          (((measurable_fst.pow_const (1 / q - 2)).mul
            (𝒴.measurable.comp                  
              ((measurable_const.div measurable_fst).neg.mul
                ((continuous_norm.measurable.comp measurable_snd).pow_const 2)))).mul
            (((continuous_norm.measurable.comp measurable_snd).pow_const k).mul
              (𝒴.measurable.comp                  
                (measurable_const.mul ((continuous_norm.measurable.comp measurable_snd).pow_const 2)))))
      exact hm.aestronglyMeasurable
    refine ⟨hmeas2, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas2.enorm]
    have hinner2 : ∀ᵐ ξ : ℂ ∂volume,
        ∫⁻ s in Set.Ioi (0 : ℝ),
            ‖((s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) *
              (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ)‖ₑ =
          𝒞              (𝒥          (1 / p) * Real.pi ^ (-(1 / p)) *
            (‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2))) := by
      filter_upwards [hae_ne] with ξ hξ
      have hpos : 0 < Real.pi * ‖ξ‖ ^ 2 := mul_pos 𝒬           (sq_pos_of_pos (norm_pos_iff.mpr hξ))
      have hrew_s : ∀ s ∈ Set.Ioi (0 : ℝ),
          ‖((s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ)‖ₑ =
          𝒞              (s ^ (1 / q - 2) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * s⁻¹)) *
            𝒞              (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) := by
        intro s hs
        rw [← ofReal_norm, 𝒵                ,
          𝒪                   (mul_nonneg (mul_nonneg (𝒲                hs.le _) (𝒦            _).le)
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (𝒦            _).le)),
          𝒱                  (mul_nonneg (𝒲                hs.le _) (𝒦            _).le)]
        congr 4; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew_s, lintegral_mul_const _ (by measurability)]
      have himg : (fun t : ℝ => t⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext s; simp only [𝓓            , 𝒾          ]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact inv_pos.mpr ht
        · intro hs; exact ⟨s⁻¹, inv_pos.mpr hs, inv_inv s⟩
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) (Set.Ioi 0) t := fun t ht =>
        (hasDerivAt_inv ht.ne').hasDerivWithinAt
      have hinj : 𝓪         (fun t : ℝ => t⁻¹) (Set.Ioi 0) := fun a _ b _ h => inv_injective h
      have hchg_t : ∫⁻ s in Set.Ioi (0 : ℝ),
            𝒞              (s ^ (1 / q - 2) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * s⁻¹)) =
          ∫⁻ t in Set.Ioi (0 : ℝ),
            𝒞              (t ^ (1 / p - 1) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * t)) := by
        conv_lhs => rw [← himg]
        rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht)),
          ← 𝒱                  (inv_nonneg.mpr (sq_nonneg t)), inv_inv]
        congr 1
        have hpow : (t ^ 2)⁻¹ * (t⁻¹) ^ (1 / q - 2) = t ^ (1 / p - 1) := by
          rw [𝔃             ht.le, ← 𝓣             ht.le, ← 𝓊            , ← 𝓣             ht.le,
            ← 𝒰             ht]
          congr 1; linarith [hpq]
        calc (t ^ 2)⁻¹ * ((t⁻¹) ^ (1 / q - 2) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * t))
            = ((t ^ 2)⁻¹ * (t⁻¹) ^ (1 / q - 2)) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * t) := by ring
          _ = t ^ (1 / p - 1) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * t) := by rw [hpow]
      rw [hchg_t]
      have hint_t : IntegrableOn (fun t : ℝ => t ^ (1 / p - 1) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * t))
          (Set.Ioi 0) volume := integrableOn_rpow_mul_exp_neg_mul (by positivity) hpos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => mul_nonneg (𝒲                ht.le _) (𝒦            _).le))]
      have hGt := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1 / p - 1) (b := Real.pi * ‖ξ‖ ^ 2)
        zero_lt_one (by linarith [div_pos zero_lt_one hp_pos]) hpos
      simp only [𝒽            , sub_add_cancel, div_one, mul_one] at hGt
      rw [hGt, ← 𝒱                  (by positivity)]
      congr 1
      rw [𝓒             𝒬.le           (sq_nonneg ‖ξ‖)]
      nth_rw 1 [← 𝓊             ‖ξ‖]
      rw [← 𝓑             (norm_nonneg ξ), ← 𝓏                 ‖ξ‖ k]
      have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hpow_ξ : ‖ξ‖ ^ (2 * -(1 / p)) * ‖ξ‖ ^ (k : ℝ) = ‖ξ‖ ^ ((k : ℝ) - 2 / p) := by
        rw [← 𝒰             hξpos]; congr 1; ring
      calc (Real.pi ^ (-(1 / p)) * ‖ξ‖ ^ (2 * -(1 / p))) * 𝒥          (1 / p) *
              (‖ξ‖ ^ (k : ℝ) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2))
          = 𝒥          (1 / p) * Real.pi ^ (-(1 / p)) *
              ((‖ξ‖ ^ (2 * -(1 / p)) * ‖ξ‖ ^ (k : ℝ)) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) := by ring
        _ = 𝒥          (1 / p) * Real.pi ^ (-(1 / p)) *
              (‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) := by rw [hpow_ξ]
    rw [lintegral_congr_ae hinner2]
    have hconst_int := houter_int.const_mul (𝒥          (1 / p) * Real.pi ^ (-(1 / p)))
    rw [← ofReal_integral_eq_lintegral_ofReal hconst_int (ae_of_all _ (fun _ => by positivity))]
    exact 𝒷                    
  rw [𝓲                                    hjoint2]
  -- Evaluate the inner `s`-integral for each `ξ ≠ 0` and then the outer `ξ`-integral!
  have hinner_val : ∀ᵐ ξ : ℂ ∂volume,
      ∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) =
        ((𝒥          (1 / p) * Real.pi ^ (-(1 / p)) : ℝ) : ℂ) *
          ((‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [hae_ne] with ξ hξ
    have hpos : 0 < Real.pi * ‖ξ‖ ^ 2 := mul_pos 𝒬           (sq_pos_of_pos (norm_pos_iff.mpr hξ))
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hreal_int : ∫ s in Set.Ioi (0 : ℝ),
        s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) *
          (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) =
        𝒥          (1 / p) * Real.pi ^ (-(1 / p)) *
          (‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) := by
      rw [integral_mul_const]
      have hchg : ∫ s in Set.Ioi (0 : ℝ), s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) =
          ∫ t in Set.Ioi (0 : ℝ), t ^ (1 / p - 1) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * t) := by
        have h := integral_comp_rpow_Ioi
          (fun y : ℝ => y ^ (1 / q - 2) * 𝒜        (-(Real.pi / y) * ‖ξ‖ ^ 2)) (p := -1) (by norm_num)
        rw [← h]
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht0 : 0 < t := ht
        rw [abs_neg, abs_one, one_mul, smul_eq_mul, 𝓯                , div_inv_eq_mul]
        have hpow : t ^ (-1 - 1 : ℝ) * (t⁻¹) ^ (1 / q - 2) = t ^ (1 / p - 1) := by
          rw [𝔃             ht0.le, ← 𝓣             ht0.le, ← 𝒰             ht0]
          congr 1; linarith [hpq]
        have hexp_t : -(Real.pi * t) * ‖ξ‖ ^ 2 = -(Real.pi * ‖ξ‖ ^ 2) * t := by ring
        rw [hexp_t, ← mul_assoc, hpow]
      rw [hchg]
      have hGt := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1 / p - 1) (b := Real.pi * ‖ξ‖ ^ 2)
        zero_lt_one (by linarith [div_pos zero_lt_one hp_pos]) hpos
      simp only [𝒽            , sub_add_cancel, div_one, mul_one] at hGt
      rw [hGt, 𝓒             𝒬.le           (sq_nonneg ‖ξ‖)]
      nth_rw 1 [← 𝓊             ‖ξ‖]
      rw [← 𝓑             (norm_nonneg ξ), ← 𝓏                 ‖ξ‖ k]
      have hpow_ξ : ‖ξ‖ ^ (2 * -(1 / p)) * ‖ξ‖ ^ (k : ℝ) = ‖ξ‖ ^ ((k : ℝ) - 2 / p) := by
        rw [← 𝒰             hξpos]; congr 1; ring
      calc Real.pi ^ (-(1 / p)) * ‖ξ‖ ^ (2 * -(1 / p)) * 𝒥          (1 / p) *
              (‖ξ‖ ^ (k : ℝ) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2))
          = 𝒥          (1 / p) * Real.pi ^ (-(1 / p)) *
              ((‖ξ‖ ^ (2 * -(1 / p)) * ‖ξ‖ ^ (k : ℝ)) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) := by ring
        _ = 𝒥          (1 / p) * Real.pi ^ (-(1 / p)) *
              (‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) := by rw [hpow_ξ]
    have hcomp : ∫ s in Set.Ioi (0 : ℝ),
        ((s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) *
          (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) =
        ((∫ s in Set.Ioi (0 : ℝ),
          s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
      have hint_t : IntegrableOn (fun t : ℝ => t ^ (1 / p - 1) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * t))
          (Set.Ioi 0) volume := integrableOn_rpow_mul_exp_neg_mul (by positivity) hpos
      have himg : (fun t : ℝ => t⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext s; simp only [𝓓            , 𝒾          ]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact inv_pos.mpr ht
        · intro hs; exact ⟨s⁻¹, inv_pos.mpr hs, inv_inv s⟩
      have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) (Set.Ioi 0) t := fun t ht =>
        (hasDerivAt_inv ht.ne').hasDerivWithinAt
      have hinj : 𝓪         (fun t : ℝ => t⁻¹) (Set.Ioi 0) := fun a _ b _ h => inv_injective h
      have hs_int : IntegrableOn (fun s : ℝ => s ^ (1 / q - 2) * 𝒜        (-(Real.pi / s) * ‖ξ‖ ^ 2))
          (Set.Ioi 0) volume := by
        rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
        refine hint_t.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have ht0 : 0 < t := ht
        rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0)), smul_eq_mul, div_inv_eq_mul]
        have hpow : (t ^ 2)⁻¹ * (t⁻¹) ^ (1 / q - 2) = t ^ (1 / p - 1) := by
          rw [𝔃             ht0.le, ← 𝓣             ht0.le, ← 𝓊            , ← 𝓣             ht0.le,
            ← 𝒰             ht0]
          congr 1; linarith [hpq]
        calc t ^ (1 / p - 1) * 𝒜        (-(Real.pi * ‖ξ‖ ^ 2) * t)
            = ((t ^ 2)⁻¹ * (t⁻¹) ^ (1 / q - 2)) * 𝒜        (-(Real.pi * t) * ‖ξ‖ ^ 2) := by
              rw [hpow]; congr 2; ring
          _ = _ := by ring
      exact 𝓃.integral_comp_comm                 (hs_int.mul_const (‖ξ‖ ^ k * 𝒜        (-Real.pi * ‖ξ‖ ^ 2)))
    rw [hcomp, hreal_int, 𝒳                 ]
  rw [integral_congr_ae hinner_val, integral_const_mul]
  have houter_real : ∫ ξ : ℂ, ‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2) =
      Real.pi ^ (1 / p - (k : ℝ) / 2) * 𝒥          (1 / q + (k : ℝ) / 2) := by
    have hlt_exp : (-2 : ℝ) < (k : ℝ) - 2 / p := by
      have : 2 / p < 1 := by rw [div_lt_one hp_pos]; linarith
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := 𝔖               k
      linarith
    have hC := 𝔭                                          (p := 2) (q := (k : ℝ) - 2 / p)
      (b := Real.pi) (by norm_num) hlt_exp 𝒬          
    simp only [𝓊            ] at hC
    rw [hC]
    have h2p : 2 / p = 2 * (1 / p) := by ring
    have harg : ((k : ℝ) - 2 / p + 2) / 2 = 1 / q + (k : ℝ) / 2 := by linarith [hpq, h2p]
    have hpi_pow : (2 * Real.pi / 2) * Real.pi ^ (-((k : ℝ) - 2 / p + 2) / 2) =
        Real.pi ^ (1 / p - (k : ℝ) / 2) := by
      have h1 : 2 * Real.pi / 2 = Real.pi ^ (1 : ℝ) := by rw [𝒽            ]; ring
      rw [h1, ← 𝒰             𝒬          ]
      congr 1; ring
    rw [harg, hpi_pow]
  have houter_C : ∫ ξ : ℂ, ((‖ξ‖ ^ ((k : ℝ) - 2 / p) * 𝒜        (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ((Real.pi ^ (1 / p - (k : ℝ) / 2) * 𝒥          (1 / q + (k : ℝ) / 2) : ℝ) : ℂ) := by
    exact (𝓃.integral_comp_comm                 houter_int).trans (by rw [𝓰                      , houter_real])
  rw [houter_C, ← 𝒳                 , ← 𝒳                 ]
  congr 1
  have hpi_comb : Real.pi ^ (1 / q) * Real.pi ^ (-(1 / p)) * Real.pi ^ (1 / p - (k : ℝ) / 2) =
      Real.pi ^ (1 / q - (k : ℝ) / 2) := by
    rw [← 𝒰             𝒬          , ← 𝒰             𝒬          ]
    congr 1; ring
  calc Real.pi ^ (1 / q) / 𝒥          (1 / q) *
          (𝒥          (1 / p) * Real.pi ^ (-(1 / p)) *
            (Real.pi ^ (1 / p - (k : ℝ) / 2) * 𝒥          (1 / q + (k : ℝ) / 2)))
      = (Real.pi ^ (1 / q) * Real.pi ^ (-(1 / p)) * Real.pi ^ (1 / p - (k : ℝ) / 2)) *
          (𝒥          (1 / p) * 𝒥          (1 / q + (k : ℝ) / 2) / 𝒥          (1 / q)) := by ring
    _ = _ := by rw [hpi_comb]

/-! ### Part 6: Unimodal Riemann-sum bound and log-polar profiles -/

lemma psi0_integrable {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : ℝ => 𝒜        (α * y) * 𝒜        (-Real.pi * 𝒜        y)) volume := by
  have h3 : IntegrableOn (fun u : ℝ => u ^ (α - 1) * 𝒜        (-Real.pi * u)) (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul hα 𝒬          
  have himg : 𝒜        '' 𝓐        = Set.Ioi (0 : ℝ) := by
    ext u; simp only [𝓓            , 𝓻           , true_and, 𝒾          ]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ 𝒦            y, fun hu => ⟨𝒯        u, 𝓎            hu⟩⟩
  have hd : ∀ y ∈ (𝓐        : Set ℝ), HasDerivWithinAt 𝒜        (𝒜        y) 𝓐        y :=
    fun y _ => (𝓶                   y).hasDerivWithinAt
  have hinj : 𝓪         𝒜        𝓐        := fun _ _ _ _ h => 𝓭                  h
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj,
    integrableOn_univ] at h3
  refine h3.congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [abs_of_pos (𝒦            y), smul_eq_mul, ← 𝓸           , ← mul_assoc, ← 𝓉           ]
  congr 2; ring

lemma psi0_integral {α : ℝ} (hα : 0 < α) :
    ∫ y : ℝ, 𝒜        (α * y) * 𝒜        (-Real.pi * 𝒜        y) = Real.pi ^ (-α) * 𝒥          α := by
  have himg : 𝒜        '' 𝓐        = Set.Ioi (0 : ℝ) := by
    ext u; simp only [𝓓            , 𝓻           , true_and, 𝒾          ]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ 𝒦            y, fun hu => ⟨𝒯        u, 𝓎            hu⟩⟩
  have hd : ∀ y ∈ (𝓐        : Set ℝ), HasDerivWithinAt 𝒜        (𝒜        y) 𝓐        y :=
    fun y _ => (𝓶                   y).hasDerivWithinAt
  have hinj : 𝓪         𝒜        𝓐        := fun _ _ _ _ h => 𝓭                  h
  have hG := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := α - 1) (b := Real.pi)
    zero_lt_one (by linarith) 𝒬          
  simp only [𝒽            , sub_add_cancel, div_one, mul_one] at hG
  rw [← hG, ← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj,
    Measure.restrict_univ]
  congr 1; ext y
  rw [abs_of_pos (𝒦            y), smul_eq_mul, ← 𝓸           , ← mul_assoc, ← 𝓉           ,
    ← 𝓉           , ← 𝓉           ]
  congr 1; ring

lemma finset_sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] (A B : Finset ι) {f : ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := 𝔲                      (s₁ := A) (s₂ := B) (f := f)
  have h0 : 0 ≤ ∑ x ∈ A ∩ B, f x := 𝓷                 fun x _ => hf x
  linarith

lemma unimodal_riemann_sum_le {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (N : ℕ) (s : ℝ) :
    h * ∑ j ∈ 𝒢            N, (𝒜        (α * (s + (j : ℝ) * h)) *
        𝒜        (-Real.pi * 𝒜        (s + (j : ℝ) * h))) ≤
      Real.pi ^ (-α) * 𝒥          α +
        2 * h * (𝒜        (α * 𝒯        (α / Real.pi)) *
          𝒜        (-Real.pi * 𝒜        (𝒯        (α / Real.pi)))) := by
  classical
  let ψ : ℝ → ℝ := fun y => 𝒜        (α * y) * 𝒜        (-Real.pi * 𝒜        y)
  have hψ_nonneg : ∀ y : ℝ, 0 ≤ ψ y := fun y => mul_nonneg (𝒦            _).le (𝒦            _).le
  set y₀ : ℝ := 𝒯        (α / Real.pi)
  set M₀ : ℝ := ψ y₀
  have hderiv : ∀ y : ℝ, HasDerivAt ψ ((α - Real.pi * 𝒜        y) * ψ y) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => 𝒜        (α * u)) (α * 𝒜        (α * y)) y := by
      refine (((hasDerivAt_id' y).const_mul α).exp).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun u : ℝ => 𝒜        (-Real.pi * 𝒜        u))
        (-Real.pi * 𝒜        y * 𝒜        (-Real.pi * 𝒜        y)) y := by
      refine (((𝓶                   y).const_mul (-Real.pi)).exp).congr_deriv ?_; ring
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [ψ]; ring
  have hmono : MonotoneOn ψ (Set.Iic y₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic y₀)
    · exact (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
    · exact (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [(hderiv y).deriv]
      apply mul_nonneg _ (hψ_nonneg y)
      have hle : y ≤ y₀ := le_of_lt (by simpa [interior_Iic] using hy)
      have hexp : 𝒜        y ≤ α / Real.pi := by
        calc 𝒜        y ≤ 𝒜        y₀ := 𝔓.mpr               hle
          _ = α / Real.pi := 𝓎            (div_pos hα 𝒬          )
      have := (le_div_iff₀ 𝒬          ).mp hexp
      linarith
  have hanti : AntitoneOn ψ (Set.Ici y₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici y₀)
    · exact (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
    · exact (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [(hderiv y).deriv]
      apply mul_nonpos_of_nonpos_of_nonneg _ (hψ_nonneg y)
      have hge : y₀ ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      have hexp : α / Real.pi ≤ 𝒜        y := by
        calc α / Real.pi = 𝒜        y₀ := (𝓎            (div_pos hα 𝒬          )).symm
          _ ≤ 𝒜        y := 𝔓.mpr               hge
      have := (div_le_iff₀ 𝒬          ).mp hexp
      linarith
  have hmax : ∀ y : ℝ, ψ y ≤ M₀ := by
    intro y
    rcases le_total y y₀ with h | h
    · exact hmono h (le_refl y₀) h
    · exact hanti (le_refl y₀) h h
  have hψ_int_val : ∫ y : ℝ, ψ y = Real.pi ^ (-α) * 𝒥          α := psi0_integral hα
  have hψ_int : Integrable ψ volume := psi0_integrable hα
  -- Split `Finset.range N` into left (monotone), right (antitone), and peak (`≤ 2` terms).
  let S₁ : Finset ℕ := (𝒢            N).filter (fun j => s + ((j + 1 : ℕ) : ℝ) * h ≤ y₀)
  let S₂ : Finset ℕ := (𝒢            N).filter (fun j => y₀ + h ≤ s + (j : ℝ) * h)
  let S₃ : Finset ℕ := (𝒢            N).filter (fun j =>
    y₀ < s + ((j + 1 : ℕ) : ℝ) * h ∧ s + (j : ℝ) * h < y₀ + h)
  have hcov : 𝒢            N ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro j hj
    by_cases h1 : s + ((j + 1 : ℕ) : ℝ) * h ≤ y₀
    · exact 𝔄                     _ (𝒹.mpr                 ⟨hj, h1⟩)
    · by_cases h2 : y₀ + h ≤ s + (j : ℝ) * h
      · exact 𝓳                      _ (𝔄                     _ (𝒹.mpr                 ⟨hj, h2⟩))
      · push Not at h1 h2
        exact 𝓳                      _ (𝓳                      _ (𝒹.mpr                 ⟨hj, h1, h2⟩))
  have hsum_split : h * ∑ j ∈ 𝒢            N, ψ (s + (j : ℝ) * h) ≤
      (∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)) +
      (∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h)) +
      (∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h)) := by
    rw [𝓋             ]
    calc ∑ j ∈ 𝒢            N, h * ψ (s + (j : ℝ) * h)
        ≤ ∑ j ∈ S₁ ∪ (S₂ ∪ S₃), h * ψ (s + (j : ℝ) * h) :=
          𝔵                                     hcov (fun _ _ _ => mul_nonneg hh.le (hψ_nonneg _))
      _ ≤ (∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)) +
            ∑ j ∈ S₂ ∪ S₃, h * ψ (s + (j : ℝ) * h) :=
          finset_sum_union_le_of_nonneg S₁ (S₂ ∪ S₃) (fun _ => mul_nonneg hh.le (hψ_nonneg _))
      _ ≤ (∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)) +
            ((∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h)) +
              ∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h)) :=
          add_le_add le_rfl (finset_sum_union_le_of_nonneg S₂ S₃ (fun _ => mul_nonneg hh.le (hψ_nonneg _)))
      _ = _ := by ring
  -- Bound `S₁` by `∫_{Iic y₀} ψ`.
  have hS₁_le : ∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h) ≤ ∫ y in Set.Iic y₀, ψ y := by
    let I : ℕ → Set ℝ := fun j => Set.Ioc (s + (j : ℝ) * h) (s + ((j + 1 : ℕ) : ℝ) * h)
    have hterm : ∀ j ∈ S₁, h * ψ (s + (j : ℝ) * h) ≤ ∫ y in I j, ψ y := by
      intro j hj
      have hj_le : s + ((j + 1 : ℕ) : ℝ) * h ≤ y₀ := (𝒹.mp                 hj).2
      have hlen : s + (j : ℝ) * h ≤ s + ((j + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      have hconst : h * ψ (s + (j : ℝ) * h) = ∫ _ in I j, ψ (s + (j : ℝ) * h) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, 𝔒              ,
          𝓁                     (by push_cast; linarith)]
        push_cast; ring
      rw [hconst]
      apply setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hψ_int.integrableOn measurableSet_Ioc
      intro y hy
      exact hmono (show s + (j : ℝ) * h ≤ y₀ by linarith [hlen, hj_le])
        (show y ≤ y₀ from le_trans hy.2 hj_le) hy.1.le
    have hdisj : (S₁ : Set ℕ).PairwiseDisjoint I := by
      intro a _ b _ hab
      rw [𝔎             , 𝔐               ]
      intro y ⟨hya, hyb⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a + 1 : ℕ) ≤ b := hlt
        have hle : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := 𝓧.mpr           this
        have : s + ((a + 1 : ℕ) : ℝ) * h ≤ s + (b : ℝ) * h := by nlinarith
        linarith [hya.2, hyb.1]
      · have : (b + 1 : ℕ) ≤ a := hgt
        have hle : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := 𝓧.mpr           this
        have : s + ((b + 1 : ℕ) : ℝ) * h ≤ s + (a : ℝ) * h := by nlinarith
        linarith [hyb.2, hya.1]
    have hsub : (⋃ j ∈ S₁, I j) ⊆ Set.Iic y₀ := by
      intro y hy
      simp only [𝔘             ] at hy
      obtain ⟨j, hj, hyj⟩ := hy
      exact le_trans hyj.2 (𝒹.mp                 hj).2
    calc ∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)
        ≤ ∑ j ∈ S₁, ∫ y in I j, ψ y := 𝓙                 hterm
      _ = ∫ y in ⋃ j ∈ S₁, I j, ψ y :=
          (integral_biUnion_finset S₁ (fun _ _ => measurableSet_Ioc) hdisj
            (fun _ _ => hψ_int.integrableOn)).symm
      _ ≤ ∫ y in Set.Iic y₀, ψ y :=
          setIntegral_mono_set hψ_int.integrableOn (ae_of_all _ hψ_nonneg)
            (LE.le.eventuallyLE hsub)
  -- Bound `S₂` by `∫_{Ici y₀} ψ`.
  have hS₂_le : ∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h) ≤ ∫ y in Set.Ici y₀, ψ y := by
    let J : ℕ → Set ℝ := fun j => Set.Ioc (s + (j : ℝ) * h - h) (s + (j : ℝ) * h)
    have hterm : ∀ j ∈ S₂, h * ψ (s + (j : ℝ) * h) ≤ ∫ y in J j, ψ y := by
      intro j hj
      have hj_ge : y₀ + h ≤ s + (j : ℝ) * h := (𝒹.mp                 hj).2
      have hconst : h * ψ (s + (j : ℝ) * h) = ∫ _ in J j, ψ (s + (j : ℝ) * h) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, 𝔒              ,
          𝓁                     (by linarith)]
        ring
      rw [hconst]
      apply setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hψ_int.integrableOn measurableSet_Ioc
      intro y hy
      exact hanti (show y₀ ≤ y by linarith [hy.1, hj_ge])
        (show y₀ ≤ s + (j : ℝ) * h by linarith [hj_ge, hh]) hy.2
    have hdisj : (S₂ : Set ℕ).PairwiseDisjoint J := by
      intro a _ b _ hab
      rw [𝔎             , 𝔐               ]
      intro y ⟨hya, hyb⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        have : s + (a : ℝ) * h ≤ s + (b : ℝ) * h - h := by nlinarith
        linarith [hya.2, hyb.1]
      · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
        have : s + (b : ℝ) * h ≤ s + (a : ℝ) * h - h := by nlinarith
        linarith [hyb.2, hya.1]
    have hsub : (⋃ j ∈ S₂, J j) ⊆ Set.Ici y₀ := by
      intro y hy
      simp only [𝔘             ] at hy
      obtain ⟨j, hj, hyj⟩ := hy
      have hj_ge : y₀ + h ≤ s + (j : ℝ) * h := (𝒹.mp                 hj).2
      have hy1 : s + (j : ℝ) * h - h < y := hyj.1
      exact Set.mem_Ici.mpr (le_of_lt (show y₀ < y by linarith))
    calc ∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h)
        ≤ ∑ j ∈ S₂, ∫ y in J j, ψ y := 𝓙                 hterm
      _ = ∫ y in ⋃ j ∈ S₂, J j, ψ y :=
          (integral_biUnion_finset S₂ (fun _ _ => measurableSet_Ioc) hdisj
            (fun _ _ => hψ_int.integrableOn)).symm
      _ ≤ ∫ y in Set.Ici y₀, ψ y :=
          setIntegral_mono_set hψ_int.integrableOn (ae_of_all _ hψ_nonneg)
            (LE.le.eventuallyLE hsub)
  -- Bound `S₃.card ≤ 2`.
  have hS₃_card : S₃.card ≤ 2 := by
    by_cases hne : S₃.Nonempty
    · let j₀ : ℕ := S₃.min' hne
      have hj₀ : j₀ ∈ S₃ := 𝔾               S₃ hne
      have hsub : S₃ ⊆ {j₀, j₀ + 1} := by
        intro j hj
        have hge : j₀ ≤ j := 𝕀              S₃ j hj
        have h1 := (𝒹.mp                 hj₀).2.1
        have h2 := (𝒹.mp                 hj).2.2
        have hlt2 : (j : ℝ) * h < ((j₀ + 1 : ℕ) : ℝ) * h + h := by linarith
        have hlt2' : (j : ℝ) < (j₀ : ℝ) + 2 := by
          push_cast at hlt2
          nlinarith
        have hj_le : j ≤ j₀ + 1 := by
          have : (j : ℝ) < ((j₀ + 2 : ℕ) : ℝ) := by push_cast; linarith
          have hnat : j < j₀ + 2 := Nat.cast_lt.mp this
          omega
        simp only [𝕃                , 𝕂                   ]
        omega
      calc S₃.card ≤ ({j₀, j₀ + 1} : Finset ℕ).card := 𝔅                   hsub
        _ ≤ 2 := 𝕌                 
    · rw [𝔸.mp                                hne]; simp
  have hS₃_le : ∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h) ≤ 2 * h * M₀ := by
    calc ∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h)
        ≤ ∑ _ ∈ S₃, h * M₀ := 𝓙                 fun j _ => mul_le_mul_of_nonneg_left (hmax _) hh.le
      _ = (S₃.card : ℝ) * (h * M₀) := by simp
      _ ≤ 2 * (h * M₀) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS₃_card) (mul_nonneg hh.le (hψ_nonneg _))
      _ = 2 * h * M₀ := by ring
  -- Combine `∫_{Iic y₀} ψ + ∫_{Ici y₀} ψ = ∫_ℝ ψ = π^(-α) * Γ(α)`.
  have hIic_Ici : (∫ y in Set.Iic y₀, ψ y) + (∫ y in Set.Ici y₀, ψ y) = ∫ y : ℝ, ψ y := by
    have hIci_eq : ∫ y in Set.Ici y₀, ψ y = ∫ y in Set.Ioi y₀, ψ y :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hIci_eq, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hψ_int.integrableOn hψ_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  calc h * ∑ j ∈ 𝒢            N, ψ (s + (j : ℝ) * h)
      ≤ (∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)) +
          (∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h)) +
          (∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h)) := hsum_split
    _ ≤ ((∫ y in Set.Iic y₀, ψ y) + (∫ y in Set.Ici y₀, ψ y)) + 2 * h * M₀ := by linarith
    _ = Real.pi ^ (-α) * 𝒥          α + 2 * h * M₀ := by rw [hIic_Ici, hψ_int_val]

/-! ### Part 7: Log-polar profiles and finite geometric superposition -/

noncomputable def psi0 (α : ℝ) (y : ℝ) : ℝ :=
  𝒜        (α * y) * 𝒜        (-Real.pi * 𝒜        y)

noncomputable def psi1 (k : ℕ) (p : ℝ) (y : ℝ) : ℂ :=
  ((𝒜        ((1 / p) * y) : ℝ) : ℂ) * phiRadial k (𝒜        (y / 2))

lemma psi1_integrable (k : ℕ) {p : ℝ} (hp : 2 < p) :
    Integrable (psi1 k p) volume := by
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hC_int := integrable_rpow_mul_phiComplex k hp
  have hcont_psi1 : Continuous (psi1 k p) :=
    (𝒶.comp                         (𝒴.comp                   (continuous_const.mul continuous_id))).mul
      ((phiComplex_continuous k).comp (𝒶.comp                        
        (𝒴.comp                   (continuous_id.div_const 2))))
  have hmeas : AEStronglyMeasurable (psi1 k p) volume := hcont_psi1.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hlog := lintegral_log_polar_complex (fun y => ‖psi1 k p y‖ₑ)
    (continuous_enorm.comp hcont_psi1).measurable
  have hEq_C : ∫⁻ x : ℂ, ‖x‖ₑ ^ (-2 : ℝ) * ‖psi1 k p (𝒯        (‖x‖ ^ 2))‖ₑ =
      ∫⁻ x : ℂ, ‖((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x‖ₑ := by
    have hzero : volume ({0} : Set ℂ) = 0 := by simp
    have hae_ne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [hzero]
    apply lintegral_congr_ae
    filter_upwards [hae_ne] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hexp_half : 𝒜        (𝒯        (‖x‖ ^ 2) / 2) = ‖x‖ := by
      rw [𝓛           , 𝓖             , mul_div_cancel_left₀ _ two_ne_zero, 𝓎            hxpos]
    have hexp_p : 𝒜        ((1 / p) * 𝒯        (‖x‖ ^ 2)) = ‖x‖ ^ (2 / p) := by
      rw [𝓛           , 𝓖             , show (1 / p) * (2 * 𝒯        ‖x‖) = 𝒯        ‖x‖ * (2 / p) by ring,
        ← 𝓦                    hxpos]
    simp only [psi1, hexp_half, hexp_p, ← phiComplex_radial k x, enorm_mul, ← mul_assoc]
    congr 1
    have hnorm1 : ‖((‖x‖ ^ (2 / p) : ℝ) : ℂ)‖ₑ = 𝒞              (‖x‖ ^ (2 / p)) := by
      rw [← ofReal_norm, 𝒵                , 𝒪                   (𝒲                hxpos.le _)]
    have hnorm2 : ‖((‖x‖ ^ (-2 / q) : ℝ) : ℂ)‖ₑ = 𝒞              (‖x‖ ^ (-2 / q)) := by
      rw [← ofReal_norm, 𝒵                , 𝒪                   (𝒲                hxpos.le _)]
    rw [hnorm1, hnorm2, ← ofReal_norm, 𝒿                          hxpos,
      ← 𝒱                  (𝒲                hxpos.le _), ← 𝒰             hxpos]
    have h2p : 2 / p = 2 * (1 / p) := by ring
    have h2q : -2 / q = -2 * (1 / q) := by ring
    congr 2; linarith [hpq, h2p, h2q]
  have hfin : 𝒞              Real.pi * ∫⁻ s : ℝ, ‖psi1 k p s‖ₑ < ⊤ := by
    rw [← hlog, hEq_C]; exact hC_int.2
  by_contra htop
  have htop' : ∫⁻ s : ℝ, ‖psi1 k p s‖ₑ = ⊤ := eq_top_iff.mpr (not_lt.mp htop)
  rw [htop', 𝔤               (by simp [𝒬          ])] at hfin
  exact lt_irrefl ⊤ hfin

lemma psi1_integral (k : ℕ) {p : ℝ} (hp : 2 < p) :
    ∫ s : ℝ, psi1 k p s =
      ((Real.pi ^ (-(1 / p + (k : ℝ) / 2)) *
        (𝒥          (1 / p) * 𝒥          (1 / (p / (p - 1)) + (k : ℝ) / 2) /
          𝒥          (1 / (p / (p - 1)))) : ℝ) : ℂ) := by
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hlog := integral_log_polar_complex (psi1 k p)
  have hEq_C : ∫ x : ℂ, ((‖x‖ ^ (-2 : ℝ) : ℝ) : ℂ) * psi1 k p (𝒯        (‖x‖ ^ 2)) =
      ∫ x : ℂ, ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x := by
    have hzero : volume ({0} : Set ℂ) = 0 := by simp
    have hae_ne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [hzero]
    apply integral_congr_ae
    filter_upwards [hae_ne] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hexp_half : 𝒜        (𝒯        (‖x‖ ^ 2) / 2) = ‖x‖ := by
      rw [𝓛           , 𝓖             , mul_div_cancel_left₀ _ two_ne_zero, 𝓎            hxpos]
    have hexp_p : 𝒜        ((1 / p) * 𝒯        (‖x‖ ^ 2)) = ‖x‖ ^ (2 / p) := by
      rw [𝓛           , 𝓖             , show (1 / p) * (2 * 𝒯        ‖x‖) = 𝒯        ‖x‖ * (2 / p) by ring,
        ← 𝓦                    hxpos]
    simp only [psi1, hexp_half, hexp_p, ← phiComplex_radial k x, ← mul_assoc, ← 𝒳                 ]
    rw [← 𝒰             hxpos]
    have h2p : 2 / p = 2 * (1 / p) := by ring
    have h2q : -2 / q = -2 * (1 / q) := by ring
    congr 3; linarith [hpq, h2p, h2q]
  have hval := integral_rpow_mul_phiComplex k hp
  rw [hEq_C, hval] at hlog
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hpi_ne
  rw [← hlog, ← 𝒳                 ]
  congr 1
  have hpi_exp : Real.pi * Real.pi ^ (-(1 / p + (k : ℝ) / 2)) = Real.pi ^ (1 / q - (k : ℝ) / 2) := by
    nth_rw 1 [← 𝒽             Real.pi]
    rw [← 𝒰             𝒬          ]
    congr 1; linarith [hpq]
  calc Real.pi ^ (1 / q - (k : ℝ) / 2) *
          (𝒥          (1 / p) * 𝒥          (1 / q + (k : ℝ) / 2) / 𝒥          (1 / q))
      = (Real.pi * Real.pi ^ (-(1 / p + (k : ℝ) / 2))) *
          (𝒥          (1 / p) * 𝒥          (1 / q + (k : ℝ) / 2) / 𝒥          (1 / q)) := by
        rw [hpi_exp]
    _ = Real.pi * (Real.pi ^ (-(1 / p + (k : ℝ) / 2)) *
          (𝒥          (1 / p) * 𝒥          (1 / q + (k : ℝ) / 2) / 𝒥          (1 / q))) := by ring

noncomputable def superpositionSchwartz (k : ℕ) (p h : ℝ) (N : ℕ) : SchwartzMap ℂ ℂ :=
  ∑ j ∈ 𝒢            N,
    ((h * 𝒜        ((1 / p + (k : ℝ) / 2) * (j : ℝ) * h) : ℝ) : ℂ) •
      hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _)

lemma superpositionSchwartz_apply (k : ℕ) (p h : ℝ) (N : ℕ) (z : ℂ) :
    superpositionSchwartz k p h N z =
      ∑ j ∈ 𝒢            N,
        ((h * 𝒜        ((1 / p + (k : ℝ) / 2) * (j : ℝ) * h) : ℝ) : ℂ) *
          hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _) z := by
  simp [superpositionSchwartz, smul_eq_mul]

lemma superposition_norm_eq (k : ℕ) {p h : ℝ} (hh : 0 < h) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖superpositionSchwartz k p h N z‖ =
      ‖z‖ ^ (-2 / p) *
        (h * ∑ j ∈ 𝒢            N, psi0 (1 / p + (k : ℝ) / 2) (𝒯        (‖z‖ ^ 2) + (j : ℝ) * h)) := by
  set α : ℝ := 1 / p + (k : ℝ) / 2
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hfac : superpositionSchwartz k p h N z = (star z) ^ k *
      ((h * ∑ j ∈ 𝒢            N,
          𝒜        (α * (j : ℝ) * h) * 𝒜        (-(Real.pi * 𝒜        ((j : ℝ) * h)) * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [superpositionSchwartz_apply]
    simp_rw [hermiteGauss_apply]
    dsimp only [α]
    push_cast
    rw [𝓋             , 𝓋             ]
    congr 1; ext j; ring
  rw [hfac, norm_mul, norm_pow, norm_star, 𝒵                ,
    𝒪                   (mul_nonneg hh.le (𝓷                 fun _ _ =>
      mul_nonneg (𝒦            _).le (𝒦            _).le))]
  have hterm : ∀ j : ℕ,
      ‖z‖ ^ k * (𝒜        (α * (j : ℝ) * h) * 𝒜        (-(Real.pi * 𝒜        ((j : ℝ) * h)) * ‖z‖ ^ 2)) =
        ‖z‖ ^ (-2 / p) * psi0 α (𝒯        (‖z‖ ^ 2) + (j : ℝ) * h) := by
    intro j
    have h1 : 𝒜        (𝒯        (‖z‖ ^ 2) + (j : ℝ) * h) = 𝒜        ((j : ℝ) * h) * ‖z‖ ^ 2 := by
      rw [𝓉           , 𝓎            (sq_pos_of_pos hz_pos), mul_comm]
    have h2 : 𝒜        (α * (𝒯        (‖z‖ ^ 2) + (j : ℝ) * h)) =
        ‖z‖ ^ (2 * α) * 𝒜        (α * (j : ℝ) * h) := by
      rw [mul_add, 𝓉           , show α * 𝒯        (‖z‖ ^ 2) = 𝒯        ‖z‖ * (2 * α) by
        rw [𝓛           , 𝓖             ]; ring, ← 𝓦                    hz_pos]
      congr 2; ring
    have h3 : ‖z‖ ^ (-2 / p) * ‖z‖ ^ (2 * α) = ‖z‖ ^ k := by
      rw [← 𝒰             hz_pos, ← 𝓏                 ‖z‖ k]
      congr 1; dsimp only [α]; ring
    dsimp only [psi0]
    rw [h1, h2]
    calc ‖z‖ ^ k * (𝒜        (α * (j : ℝ) * h) * 𝒜        (-(Real.pi * 𝒜        ((j : ℝ) * h)) * ‖z‖ ^ 2))
        = (‖z‖ ^ (-2 / p) * ‖z‖ ^ (2 * α)) * (𝒜        (α * (j : ℝ) * h) *
            𝒜        (-Real.pi * (𝒜        ((j : ℝ) * h) * ‖z‖ ^ 2))) := by
          rw [h3]; congr 2; congr 1; ring
      _ = _ := by ring
  calc ‖z‖ ^ k * (h * ∑ j ∈ 𝒢            N,
          𝒜        (α * (j : ℝ) * h) * 𝒜        (-(Real.pi * 𝒜        ((j : ℝ) * h)) * ‖z‖ ^ 2))
      = h * (‖z‖ ^ k * ∑ j ∈ 𝒢            N,
          𝒜        (α * (j : ℝ) * h) * 𝒜        (-(Real.pi * 𝒜        ((j : ℝ) * h)) * ‖z‖ ^ 2)) := by ring
    _ = h * ∑ j ∈ 𝒢            N,
          ‖z‖ ^ k * (𝒜        (α * (j : ℝ) * h) * 𝒜        (-(Real.pi * 𝒜        ((j : ℝ) * h)) * ‖z‖ ^ 2)) := by
        rw [𝓋             ]
    _ = h * ∑ j ∈ 𝒢            N, ‖z‖ ^ (-2 / p) * psi0 α (𝒯        (‖z‖ ^ 2) + (j : ℝ) * h) := by
        congr 1; exact 𝓺                rfl fun j _ => hterm j
    _ = ‖z‖ ^ (-2 / p) * (h * ∑ j ∈ 𝒢            N, psi0 α (𝒯        (‖z‖ ^ 2) + (j : ℝ) * h)) := by
        rw [← 𝓋             ]; ring

lemma superposition_eLpNorm_ne_zero (k : ℕ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) {N : ℕ} (hN : 0 < N) :
    eLpNorm (⇑(superpositionSchwartz k p h N)) (𝒞              p) volume ≠ 0 := by
  set F := superpositionSchwartz k p h N
  intro h0
  have hp0 : 𝒞              p ≠ 0 := by simp [hp]
  have hae : (⇑F : ℂ → ℂ) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff F.continuous.aestronglyMeasurable hp0).mp h0
  have hzero_all : ∀ z : ℂ, F z = 0 :=
    fun z => congrFun (Measure.eq_of_ae_eq hae F.continuous continuous_const) z
  have hnorm1 := superposition_norm_eq k hh N (p := p) one_ne_zero
  rw [show superpositionSchwartz k p h N 1 = F 1 from rfl, hzero_all 1, norm_zero, norm_one,
    𝕔            , one_mul] at hnorm1
  have hpos1 : 0 < h * ∑ j ∈ 𝒢            N, psi0 (1 / p + (k : ℝ) / 2) (𝒯        (1 ^ 2) + (j : ℝ) * h) := by
    apply mul_pos hh
    refine 𝔴              (fun j _ => mul_pos (𝒦            _) (𝒦            _)) ?_
    exact 𝔹.mpr                         hN.ne'
  linarith

lemma superposition_eLpNorm_le (k : ℕ) {p h : ℝ} (hp : 2 < p) (hh : 0 < h) (N : ℕ) :
    let α : ℝ := 1 / p + (k : ℝ) / 2
    let I₀ : ℝ := Real.pi ^ (-α) * 𝒥          α
    let M₀ : ℝ := psi0 α (𝒯        (α / Real.pi))
    eLpNorm (⇑(superpositionSchwartz k p h N)) (𝒞              p) volume ≤
      𝒞              ((Real.pi * (N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p)) := by
  intro α I₀ M₀
  have hp_pos : 0 < p := by linarith
  have hα : 0 < α := by positivity
  have hI₀_pos : 0 < I₀ := mul_pos (𝓅                    𝒬           _) (𝒻                     hα)
  have hM₀_nonneg : 0 ≤ M₀ := mul_nonneg (𝒦            _).le (𝒦            _).le
  have hp_ne0 : 𝒞              p ≠ 0 := by simp [hp_pos]
  have hp_ne_top : 𝒞              p ≠ ⊤ := 𝓌                    
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top, eLpNorm', 𝓁                     hp_pos.le,
    ← 𝓂                             (by positivity) (by positivity)]
  apply 𝔡                    _ (by positivity)
  let G₀ : ℝ → ℝ := fun s => h * ∑ j ∈ 𝒢            N, psi0 α (s + (j : ℝ) * h)
  have hG₀_nonneg : ∀ s : ℝ, 0 ≤ G₀ s := fun s =>
    mul_nonneg hh.le (𝓷                 fun _ _ => mul_nonneg (𝒦            _).le (𝒦            _).le)
  have hG₀_le : ∀ s : ℝ, G₀ s ≤ I₀ + 2 * h * M₀ := fun s =>
    unimodal_riemann_sum_le hα hh N s
  have hzero : volume ({0} : Set ℂ) = 0 := by simp
  have hae_ne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp [hzero]
  have hrew_F : ∫⁻ z : ℂ, ‖superpositionSchwartz k p h N z‖ₑ ^ p =
      ∫⁻ z : ℂ, ‖z‖ₑ ^ (-2 : ℝ) * 𝒞              ((G₀ (𝒯        (‖z‖ ^ 2))) ^ p) := by
    apply lintegral_congr_ae
    filter_upwards [hae_ne] with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [← ofReal_norm, superposition_norm_eq k hh N hz,
      𝓂                             (mul_nonneg (𝒲                hz_pos.le _) (hG₀_nonneg _)) hp_pos.le,
      𝓒             (𝒲                hz_pos.le _) (hG₀_nonneg _),
      ← 𝓑             hz_pos.le, div_mul_cancel₀ (-2 : ℝ) hp_pos.ne',
      𝒱                  (𝒲                hz_pos.le _),
      ← 𝒿                          hz_pos, ofReal_norm]
  have hG₀_cont : Continuous G₀ := by
    have hψ₀_cont : Continuous (psi0 α) :=
      (𝒴.comp                   (continuous_const.mul continuous_id)).mul
        (𝒴.comp                   (continuous_const.mul 𝒴                  ))
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      hψ₀_cont.comp (continuous_id.add continuous_const))
  rw [hrew_F, lintegral_log_polar_complex (fun s => 𝒞              ((G₀ s) ^ p))
    (𝓀.measurable.comp                         (hG₀_cont.measurable.pow_const p))]
  have hG₀_pow : ∀ s : ℝ, (G₀ s) ^ p ≤ (I₀ + 2 * h * M₀) ^ (p - 1) * G₀ s := by
    intro s
    have hs0 : 0 ≤ G₀ s := hG₀_nonneg s
    have h1 : (G₀ s) ^ (p - 1) ≤ (I₀ + 2 * h * M₀) ^ (p - 1) :=
      𝕒                 hs0 (hG₀_le s) (by linarith)
    by_cases h0 : G₀ s = 0
    · rw [h0, 𝔔              hp_pos.ne', mul_zero]
    · have hpos : 0 < G₀ s := lt_of_le_of_ne hs0 (Ne.symm h0)
      calc (G₀ s) ^ p = (G₀ s) ^ (p - 1) * G₀ s := by
            nth_rw 3 [← 𝒽             (G₀ s)]
            rw [← 𝒰             hpos]; ring_nf
        _ ≤ (I₀ + 2 * h * M₀) ^ (p - 1) * G₀ s := mul_le_mul_of_nonneg_right h1 hs0
  have hψ₀_int : Integrable (psi0 α) volume := psi0_integrable hα
  have hψ₀_val : ∫ y : ℝ, psi0 α y = I₀ := psi0_integral hα
  have hG₀_int : Integrable G₀ volume :=
    (integrable_finsetSum (𝒢            N) fun j _ => hψ₀_int.comp_add_right ((j : ℝ) * h)).const_mul h
  have hG₀_integral : ∫ s : ℝ, G₀ s = (N : ℝ) * h * I₀ := by
    dsimp only [G₀]
    rw [integral_const_mul, integral_finsetSum (𝒢            N) (fun j _ => hψ₀_int.comp_add_right _)]
    simp_rw [integral_add_right_eq_self (psi0 α), hψ₀_val]
    simp [𝓱               , nsmul_eq_mul]; ring
  have hlint_le : ∫⁻ s : ℝ, 𝒞              ((G₀ s) ^ p) ≤
      𝒞              ((N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) := by
    calc ∫⁻ s : ℝ, 𝒞              ((G₀ s) ^ p)
        ≤ ∫⁻ s : ℝ, 𝒞              ((I₀ + 2 * h * M₀) ^ (p - 1) * G₀ s) :=
          lintegral_mono fun s => 𝓮                        (hG₀_pow s)
      _ = 𝒞              (∫ s : ℝ, (I₀ + 2 * h * M₀) ^ (p - 1) * G₀ s) :=
          (ofReal_integral_eq_lintegral_ofReal (hG₀_int.const_mul _)
            (ae_of_all _ fun s => mul_nonneg (𝒲                (by positivity) _) (hG₀_nonneg s))).symm
      _ = 𝒞              ((N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) := by
          rw [integral_const_mul, hG₀_integral]; congr 1; ring
  calc 𝒞              Real.pi * ∫⁻ s : ℝ, 𝒞              ((G₀ s) ^ p)
      ≤ 𝒞              Real.pi * 𝒞              ((N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) := by
        gcongr
    _ = 𝒞              (Real.pi * (N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) := by
        rw [← 𝒱                  𝒬.le          ]; congr 1; ring

lemma rieszPow_superposition_eq (k : ℕ) (p h : ℝ) (N : ℕ) {x : ℂ} (hx : x ≠ 0) :
    rieszPow k (⇑(superpositionSchwartz k p h N)) x =
      (-Complex.I) ^ k * ((‖x‖ ^ (-2 / p) : ℝ) : ℂ) *
        ((h : ℂ) * ∑ j ∈ 𝒢            N, psi1 k p (𝒯        (‖x‖ ^ 2) + (j : ℝ) * h)) := by
  set α : ℝ := 1 / p + (k : ℝ) / 2
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlin : rieszPow k (⇑(superpositionSchwartz k p h N)) x =
      ∑ j ∈ 𝒢            N, ((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ) *
        rieszPow k (⇑(hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _))) x := by
    unfold rieszPow
    have hFF : 𝓕 (⇑(superpositionSchwartz k p h N)) = fun ζ =>
        ∑ j ∈ 𝒢            N, ((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ) *
          𝓕 (⇑(hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _))) ζ := by
      ext ζ
      have h1 : 𝓕 (superpositionSchwartz k p h N) = ∑ j ∈ 𝒢            N,
          ((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ) •
            𝓕 (hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _)) := by
        simp only [superpositionSchwartz, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
          map_sum, map_smul, α]
      have h2 := congrArg (fun g : SchwartzMap ℂ ℂ => g ζ) h1
      simpa [smul_eq_mul, SchwartzMap.fourier_coe] using h2
    rw [𝓬                 , hFF]
    have hterm_int : ∀ j ∈ 𝒢            N,
        Integrable (fun ζ : ℂ =>
          𝒸                (inner ℝ ζ x) •
            (((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ) *
              ((ζ / (‖ζ‖ : ℂ)) ^ k *
                𝓕 (⇑(hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _))) ζ))) volume := by
      intro j _
      have hint := (rieszSymbol_mul_fourier_integrable k
        (hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _))).const_mul
          ((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ)
      have hchar : Continuous (fun ζ : ℂ => 𝒸                (inner ℝ ζ x)) :=
        𝔂.comp                           ((continuous_inner (𝕜 := ℝ)).comp (continuous_id.prodMk continuous_const))
      refine hint.mono (hchar.aestronglyMeasurable.smul hint.aestronglyMeasurable) (ae_of_all _ fun ζ => ?_)
      rw [Circle.norm_smul]
    have hrew_sum : (fun ζ : ℂ => 𝒸                (inner ℝ ζ x) •
          ((ζ / (‖ζ‖ : ℂ)) ^ k * ∑ j ∈ 𝒢            N,
            ((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ) *
              𝓕 (⇑(hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _))) ζ)) =
        fun ζ : ℂ => ∑ j ∈ 𝒢            N,
          𝒸                (inner ℝ ζ x) •
            (((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ) *
              ((ζ / (‖ζ‖ : ℂ)) ^ k *
                𝓕 (⇑(hermiteGauss k (𝒜        ((j : ℝ) * h)) (𝒦            _))) ζ)) := by
      ext ζ; simp_rw [Circle.smul_def, smul_eq_mul, 𝓋             ]; congr 1; ext j; ring
    rw [hrew_sum, integral_finsetSum (𝒢            N) hterm_int]
    congr 1; ext j
    rw [𝓬                 , ← integral_const_mul]
    congr 1; ext ζ
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hlin]
  simp_rw [rieszPow_hermiteGauss k (𝒦            _) x]
  have hterm : ∀ j : ℕ,
      ((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ) *
        ((-Complex.I) ^ k * ((𝒜        ((j : ℝ) * h) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          phiRadial k (𝓾         (𝒜        ((j : ℝ) * h)) * ‖x‖)) =
      (-Complex.I) ^ k * ((‖x‖ ^ (-2 / p) : ℝ) : ℂ) *
        ((h : ℂ) * psi1 k p (𝒯        (‖x‖ ^ 2) + (j : ℝ) * h)) := by
    intro j
    have hsqrt : 𝓾         (𝒜        ((j : ℝ) * h)) * ‖x‖ =
        𝒜        ((𝒯        (‖x‖ ^ 2) + (j : ℝ) * h) / 2) := by
      rw [add_div, 𝓉           , 𝓛           , 𝓖             ,
        mul_div_cancel_left₀ _ two_ne_zero, 𝓎            hx_pos, 𝔏                ,
        ← 𝓸           , mul_comm]
      congr 2; ring
    have hexp_p : 𝒜        ((1 / p) * (𝒯        (‖x‖ ^ 2) + (j : ℝ) * h)) =
        ‖x‖ ^ (2 / p) * 𝒜        ((1 / p) * ((j : ℝ) * h)) := by
      rw [mul_add, 𝓉           , 𝓛           , 𝓖             ,
        show (1 / p) * (2 * 𝒯        ‖x‖) = 𝒯        ‖x‖ * (2 / p) by ring,
        ← 𝓦                    hx_pos]
    have hcancel_x : ‖x‖ ^ (-2 / p) * ‖x‖ ^ (2 / p) = 1 := by
      rw [← 𝒰             hx_pos, neg_div, neg_add_cancel, 𝓫             ]
    have hcancel_t : 𝒜        (α * (j : ℝ) * h) * (𝒜        ((j : ℝ) * h)) ^ (-(k : ℝ) / 2) =
        𝒜        ((1 / p) * ((j : ℝ) * h)) := by
      rw [← 𝓸           , ← 𝓉           ]
      congr 1; dsimp only [α]; ring
    dsimp only [psi1]
    rw [hsqrt, hexp_p]
    have hR : (h * 𝒜        (α * (j : ℝ) * h)) * (𝒜        ((j : ℝ) * h)) ^ (-(k : ℝ) / 2) =
        ‖x‖ ^ (-2 / p) * (h * (‖x‖ ^ (2 / p) * 𝒜        ((1 / p) * ((j : ℝ) * h)))) := by
      calc (h * 𝒜        (α * (j : ℝ) * h)) * (𝒜        ((j : ℝ) * h)) ^ (-(k : ℝ) / 2)
          = h * (𝒜        (α * (j : ℝ) * h) * (𝒜        ((j : ℝ) * h)) ^ (-(k : ℝ) / 2)) := by ring
        _ = h * 𝒜        ((1 / p) * ((j : ℝ) * h)) := by rw [hcancel_t]
        _ = (‖x‖ ^ (-2 / p) * ‖x‖ ^ (2 / p)) * (h * 𝒜        ((1 / p) * ((j : ℝ) * h))) := by
            rw [hcancel_x, one_mul]
        _ = _ := by ring
    calc ((h * 𝒜        (α * (j : ℝ) * h) : ℝ) : ℂ) *
            ((-Complex.I) ^ k * ((𝒜        ((j : ℝ) * h) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
              phiRadial k (𝒜        ((𝒯        (‖x‖ ^ 2) + (j : ℝ) * h) / 2)))
        = (-Complex.I) ^ k *
            ((((h * 𝒜        (α * (j : ℝ) * h)) * (𝒜        ((j : ℝ) * h)) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) *
            phiRadial k (𝒜        ((𝒯        (‖x‖ ^ 2) + (j : ℝ) * h) / 2)) := by
          conv_rhs => rw [𝒳                 ]
          ring
      _ = (-Complex.I) ^ k *
            (((‖x‖ ^ (-2 / p) * (h * (‖x‖ ^ (2 / p) * 𝒜        ((1 / p) * ((j : ℝ) * h)))) : ℝ) : ℂ)) *
            phiRadial k (𝒜        ((𝒯        (‖x‖ ^ 2) + (j : ℝ) * h) / 2)) := by
          rw [hR]
      _ = _ := by
          rw [𝒳                 , 𝒳                 ]; ring
  rw [𝓺                rfl fun j _ => hterm j, ← 𝓋             , ← 𝓋             ]

lemma superposition_avg_ge (k : ℕ) {p h : ℝ} (hp : 2 < p) (hh : 0 < h) {M N : ℕ}
    (hN : 2 * M + 1 ≤ N) :
    let q : ℝ := p / (p - 1)
    let Ckp : ℝ := Real.pi ^ (-(1 / p + (k : ℝ) / 2)) *
      (𝒥          (1 / p) * 𝒥          (1 / q + (k : ℝ) / 2) / 𝒥          (1 / q))
    let G₁ : ℝ → ℂ := fun s => (h : ℂ) * ∑ j ∈ 𝒢            N, psi1 k p (s + (j : ℝ) * h)
    Ckp - (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) -
        ((2 * M : ℝ) / (N : ℝ)) * (∫ y : ℝ, ‖psi1 k p y‖) ≤
      ‖((N : ℝ) * h)⁻¹ • ∫ s in Set.Icc (-(N : ℝ) * h) 0, G₁ s‖ := by
  intro q Ckp G₁
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := 𝓩.mpr            (by omega)
  have hCkp_pos : 0 < Ckp := by
    apply mul_pos (𝓅                    𝒬           _)
    exact div_pos (mul_pos (𝒻                     (by positivity))
      (𝒻                     (by positivity))) (𝒻                     (by positivity))
  have hψ₁_int : Integrable (psi1 k p) volume := psi1_integrable k hp
  have hψ₁_integral : ∫ s : ℝ, psi1 k p s = (Ckp : ℂ) := psi1_integral k hp
  let J : Set ℝ := Set.Icc (-(N : ℝ) * h) 0
  have hJ_meas : MeasurableSet J := measurableSet_Icc
  have hsum_int : ∫ s in J, G₁ s =
      (h : ℂ) * ∑ j ∈ 𝒢            N, ∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y := by
    dsimp only [G₁]
    rw [integral_const_mul, integral_finsetSum (𝒢            N) (fun j _ => (hψ₁_int.comp_add_right _).integrableOn)]
    congr 1
    refine 𝓺                rfl fun j hj => ?_
    have hjN : j < N := 𝓜.mp                hj
    rw [← integral_indicator hJ_meas, ← integral_indicator measurableSet_Icc]
    have hcomp := integral_add_right_eq_self (μ := volume)
      (fun y : ℝ => (Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h)).indicator (psi1 k p) y) ((j : ℝ) * h)
    rw [← hcomp]
    congr 1; ext s
    have hiff : s ∈ J ↔ s + (j : ℝ) * h ∈ Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h) := by
      simp only [J, Set.mem_Icc]
      have hsub : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN.le
      rw [hsub]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hs : s ∈ J
    · rw [𝓆                    hs, 𝓆                    (hiff.mp hs)]
    · rw [𝓚                       hs, 𝓚                       (mt hiff.mpr hs)]
  have hdiff_le : ‖((N : ℝ) * h)⁻¹ • (∫ s in J, G₁ s) - (Ckp : ℂ)‖ ≤
      (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
        ((2 * M : ℝ) / (N : ℝ)) * ∫ y : ℝ, ‖psi1 k p y‖ := by
    rw [hsum_int, ← hψ₁_integral]
    have hrew_diff : ((N : ℝ) * h)⁻¹ • ((h : ℂ) * ∑ j ∈ 𝒢            N,
          ∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ 𝒢            N,
          ((∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y) := by
      set S : ℂ := ∑ j ∈ 𝒢            N,
        ∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y
      set Ival : ℂ := ∫ y : ℝ, psi1 k p y
      rw [𝔳                     , 𝓱               , 𝕊                , nsmul_eq_mul,
        𝓍                ]
      change (((((N : ℝ) * h)⁻¹ : ℝ) : ℂ) * ((h : ℂ) * S)) - Ival =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * (S - (N : ℂ) * Ival)
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      push_cast
      field_simp [hNC, hhC]
    rw [hrew_diff, norm_mul, 𝒵                , 𝒪                   (inv_nonneg.mpr hN_pos.le)]
    have hterm_err : ∀ j ∈ 𝒢            N,
        ‖(∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y‖ ≤
          if M ≤ j ∧ j + M ≤ N then
            ∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖
          else ∫ y : ℝ, ‖psi1 k p y‖ := by
      intro j hj
      have hjN : j < N := 𝓜.mp                hj
      let A : Set ℝ := Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h)
      have hA_meas : MeasurableSet A := measurableSet_Icc
      have hsub_int : (∫ y in A, psi1 k p y) - ∫ y : ℝ, psi1 k p y = -(∫ y in Aᶜ, psi1 k p y) := by
        have htot : (∫ y in A, psi1 k p y) + (∫ y in Aᶜ, psi1 k p y) = ∫ y : ℝ, psi1 k p y := by
          rw [← setIntegral_union disjoint_compl_right hA_meas.compl
            hψ₁_int.integrableOn hψ₁_int.integrableOn, 𝔍                   , setIntegral_univ]
        exact eq_neg_of_add_eq_zero_left (by linear_combination htot)
      rw [hsub_int, norm_neg]
      have hle_Ac : ‖∫ y in Aᶜ, psi1 k p y‖ ≤ ∫ y in Aᶜ, ‖psi1 k p y‖ :=
        norm_integral_le_integral_norm _
      split_ifs with hmid
      · refine le_trans hle_Ac (setIntegral_mono_set hψ₁_int.norm.integrableOn
          (ae_of_all _ fun _ => norm_nonneg _) (LE.le.eventuallyLE ?_))
        intro y hy hyM
        apply hy
        have hMj : (M : ℝ) ≤ (j : ℝ) := 𝓧.mpr           hmid.1
        have hMNj : (M : ℝ) ≤ ((N - j : ℕ) : ℝ) := 𝓧.mpr           (by omega)
        exact ⟨by nlinarith [hyM.1], by nlinarith [hyM.2]⟩
      · refine le_trans hle_Ac ?_
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set hψ₁_int.norm.integrableOn
          (ae_of_all _ fun _ => norm_nonneg _) (LE.le.eventuallyLE (Set.subset_univ _))
    have hbad_card : ((𝒢            N).filter (fun j => ¬ (M ≤ j ∧ j + M ≤ N))).card ≤ 2 * M := by
      have hsub : (𝒢            N).filter (fun j => ¬ (M ≤ j ∧ j + M ≤ N)) ⊆
          𝒢            M ∪ 𝔉          (N - M) N := by
        intro j hj
        have hjN : j < N := 𝓜.mp                (𝒹.mp                 hj).1
        have hnot := (𝒹.mp                 hj).2
        rw [𝕁               , 𝓜               , 𝕄             ]
        omega
      calc ((𝒢            N).filter (fun j => ¬ (M ≤ j ∧ j + M ≤ N))).card
          ≤ (𝒢            M ∪ 𝔉          (N - M) N).card := 𝔅                   hsub
        _ ≤ (𝒢            M).card + (𝔉          (N - M) N).card := 𝕆                    _ _
        _ = M + (N - (N - M)) := by simp
        _ = 2 * M := by omega
    have hsum_le : ‖∑ j ∈ 𝒢            N,
          ((∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y)‖ ≤
        (N : ℝ) * (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
          (2 * M : ℝ) * ∫ y : ℝ, ‖psi1 k p y‖ := by
      calc ‖∑ j ∈ 𝒢            N,
              ((∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y)‖
          ≤ ∑ j ∈ 𝒢            N,
              ‖(∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ 𝒢            N,
              (if M ≤ j ∧ j + M ≤ N then
                ∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖
              else ∫ y : ℝ, ‖psi1 k p y‖) := 𝓙                 hterm_err
        _ = (((𝒢            N).filter (fun j => M ≤ j ∧ j + M ≤ N)).card : ℝ) *
              (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
            (((𝒢            N).filter (fun j => ¬ (M ≤ j ∧ j + M ≤ N))).card : ℝ) *
              (∫ y : ℝ, ‖psi1 k p y‖) := by
            rw [𝔶             , 𝓱               , 𝓱               , nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
            (2 * M : ℝ) * ∫ y : ℝ, ‖psi1 k p y‖ := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_right _ (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => norm_nonneg _)
              have hle : ((𝒢            N).filter (fun j => M ≤ j ∧ j + M ≤ N)).card ≤ N := by
                simpa using 𝕍                     (𝒢            N) (fun j => M ≤ j ∧ j + M ≤ N)
              exact 𝓧.mpr           hle
            · apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => norm_nonneg _)
              exact_mod_cast hbad_card
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ 𝒢            N,
            ((∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y)‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
            (2 * M : ℝ) * ∫ y : ℝ, ‖psi1 k p y‖) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
      _ = (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
            ((2 * M : ℝ) / (N : ℝ)) * ∫ y : ℝ, ‖psi1 k p y‖ := by
          field_simp [hN_pos.ne']
  have htri : Ckp ≤ ‖((N : ℝ) * h)⁻¹ • ∫ s in J, G₁ s‖ +
      ‖((N : ℝ) * h)⁻¹ • (∫ s in J, G₁ s) - (Ckp : ℂ)‖ := by
    have hCnorm : ‖(Ckp : ℂ)‖ = Ckp := by
      rw [𝒵                , 𝒪                   hCkp_pos.le]
    conv_lhs => rw [← hCnorm]
    calc ‖(Ckp : ℂ)‖
        = ‖(((N : ℝ) * h)⁻¹ • ∫ s in J, G₁ s) -
            ((((N : ℝ) * h)⁻¹ • ∫ s in J, G₁ s) - (Ckp : ℂ))‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

lemma superposition_rieszPow_eLpNorm_ge (k : ℕ) {p h : ℝ} (hp : 2 < p) (hh : 0 < h) {N : ℕ} (hN : 0 < N) :
    let G₁ : ℝ → ℂ := fun s => (h : ℂ) * ∑ j ∈ 𝒢            N, psi1 k p (s + (j : ℝ) * h)
    𝒞              ((Real.pi * (N : ℝ) * h) ^ (1 / p) *
        ‖((N : ℝ) * h)⁻¹ • ∫ s in Set.Icc (-(N : ℝ) * h) 0, G₁ s‖) ≤
      eLpNorm (rieszPow k ⇑(superpositionSchwartz k p h N)) (𝒞              p) volume := by
  intro G₁
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hpq_conj : p.HolderConjugate q := 𝕖.mpr                        ⟨hp1, by
    dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring⟩
  have hpq : 1 / p + 1 / q = 1 := by
    simpa [one_div] using hpq_conj.inv_add_inv_eq_one
  have hN_pos : (0 : ℝ) < (N : ℝ) := 𝓩.mpr            hN
  have hψ₁_int : Integrable (psi1 k p) volume := psi1_integrable k hp
  have hG₁_int : Integrable G₁ volume :=
    (integrable_finsetSum (𝒢            N) fun j _ => hψ₁_int.comp_add_right ((j : ℝ) * h)).const_mul (h : ℂ)
  let J : Set ℝ := Set.Icc (-(N : ℝ) * h) 0
  have hJ_vol : volume J = 𝒞              ((N : ℝ) * h) := by
    simp [J, 𝕐              ]
  have hp_ne0 : 𝒞              p ≠ 0 := by simp [hp_pos]
  have hp_ne_top : 𝒞              p ≠ ⊤ := 𝓌                    
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top, eLpNorm', 𝓁                     hp_pos.le]
  have hzero : volume ({0} : Set ℂ) = 0 := by simp
  have hae_ne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [hzero]
  have hG₁_cont : Continuous G₁ := by
    have hψ₁_cont : Continuous (psi1 k p) :=
      (𝒶.comp                         (𝒴.comp                   (continuous_const.mul continuous_id))).mul
        ((phiComplex_continuous k).comp (𝒶.comp                        
          (𝒴.comp                   (continuous_id.div_const 2))))
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      hψ₁_cont.comp (continuous_id.add continuous_const))
  have hrew_RF : ∫⁻ x : ℂ, ‖rieszPow k (⇑(superpositionSchwartz k p h N)) x‖ₑ ^ p =
      𝒞              Real.pi * ∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p := by
    rw [← lintegral_log_polar_complex (fun s => ‖G₁ s‖ₑ ^ p)
      ((continuous_enorm.comp hG₁_cont).measurable.pow_const p)]
    apply lintegral_congr_ae
    filter_upwards [hae_ne] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [rieszPow_superposition_eq k p h N hx, enorm_mul, enorm_mul, enorm_pow, enorm_neg,
      ← ofReal_norm, 𝔪             , 𝔣                 , one_pow, one_mul,
      𝔁                          _ _ hp_pos.le]
    congr 1
    rw [← ofReal_norm, 𝒵                , 𝒪                   (𝒲                hx_pos.le _),
      𝓂                             (𝒲                hx_pos.le _) hp_pos.le,
      ← 𝓑             hx_pos.le, div_mul_cancel₀ (-2 : ℝ) hp_pos.ne',
      ← 𝒿                          hx_pos, ofReal_norm]
  rw [hrew_RF]
  have hholder_J : 𝒞              ‖∫ s in J, G₁ s‖ ≤
      (𝒞              ((N : ℝ) * h)) ^ (1 / q) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) := by
    calc 𝒞              ‖∫ s in J, G₁ s‖
        = ‖∫ s in J, G₁ s‖ₑ := ofReal_norm _
      _ ≤ ∫⁻ s in J, ‖G₁ s‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ s in J, (1 : ENNReal) * ‖G₁ s‖ₑ := by simp
      _ ≤ (∫⁻ _ in J, (1 : ENNReal) ^ q) ^ (1 / q) * (∫⁻ s in J, ‖G₁ s‖ₑ ^ p) ^ (1 / p) :=
          𝔦                                  (volume.restrict J) hpq_conj.symm
            (aemeasurable_const (b := (1 : ENNReal))) hG₁_int.aestronglyMeasurable.restrict.enorm
      _ ≤ (𝒞              ((N : ℝ) * h)) ^ (1 / q) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) := by
          rw [show (fun _ : ℝ => (1 : ENNReal) ^ q) = fun _ => 1 from by ext; simp,
            setLIntegral_one, hJ_vol]
          gcongr
          exact Measure.restrict_le_self
  have havg_norm : ‖((N : ℝ) * h)⁻¹ • ∫ s in J, G₁ s‖ = ((N : ℝ) * h)⁻¹ * ‖∫ s in J, G₁ s‖ := by
    rw [norm_smul, 𝒪                   (inv_nonneg.mpr (mul_nonneg hN_pos.le hh.le))]
  rw [havg_norm, 𝒱                  (by positivity), 𝒱                  (inv_nonneg.mpr (by positivity))]
  have hcoef : 𝒞              ((Real.pi * (N : ℝ) * h) ^ (1 / p)) * 𝒞              ((N : ℝ) * h)⁻¹ *
        (𝒞              ((N : ℝ) * h)) ^ (1 / q) = 𝒞              Real.pi ^ (1 / p) := by
    rw [𝓂                             (by positivity) (by positivity),
      ← 𝒱                  (by positivity), ← 𝒱                  (by positivity),
      𝓂                             𝒬.le           (by positivity)]
    congr 1
    have hNh : 0 < (N : ℝ) * h := mul_pos hN_pos hh
    rw [mul_assoc Real.pi (N : ℝ) h, 𝓒             𝒬.le           hNh.le,
      ← 𝓯                 ((N : ℝ) * h)]
    have hNh_c : ((N : ℝ) * h) ^ (1 / p) * ((N : ℝ) * h) ^ (-1 : ℝ) * ((N : ℝ) * h) ^ (1 / q) = 1 := by
      rw [← 𝒰             hNh, ← 𝒰             hNh]
      have : 1 / p + -1 + 1 / q = 0 := by linarith [hpq]
      rw [this, 𝓫             ]
    calc Real.pi ^ (1 / p) * ((N : ℝ) * h) ^ (1 / p) * ((N : ℝ) * h) ^ (-1 : ℝ) *
            ((N : ℝ) * h) ^ (1 / q)
        = Real.pi ^ (1 / p) *
            (((N : ℝ) * h) ^ (1 / p) * ((N : ℝ) * h) ^ (-1 : ℝ) * ((N : ℝ) * h) ^ (1 / q)) := by ring
      _ = Real.pi ^ (1 / p) := by rw [hNh_c, mul_one]
  calc 𝒞              ((Real.pi * (N : ℝ) * h) ^ (1 / p)) *
          (𝒞              ((N : ℝ) * h)⁻¹ * 𝒞              ‖∫ s in J, G₁ s‖)
      ≤ 𝒞              ((Real.pi * (N : ℝ) * h) ^ (1 / p)) *
          (𝒞              ((N : ℝ) * h)⁻¹ *
            ((𝒞              ((N : ℝ) * h)) ^ (1 / q) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p))) := by
        gcongr
    _ = (𝒞              ((Real.pi * (N : ℝ) * h) ^ (1 / p)) * 𝒞              ((N : ℝ) * h)⁻¹ *
          (𝒞              ((N : ℝ) * h)) ^ (1 / q)) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) := by ring
    _ = 𝒞              Real.pi ^ (1 / p) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) := by rw [hcoef]
    _ = (𝒞              Real.pi * ∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) :=
        (𝔁                          _ _ (by positivity)).symm

/-! ### Part 8: Assembly of Theorem 1.2 (`H1`) -/

lemma solve_H1 (k : ℕ) (_hk : 1 ≤ k) (p : ℝ) (hp : 2 < p) :
    𝒞              (gammaRatio k p (p / (p - 1))) ≤ rieszPowNorm k p := by
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  set α : ℝ := 1 / p + (k : ℝ) / 2
  have hα : 0 < α := by positivity
  set I₀ : ℝ := Real.pi ^ (-α) * 𝒥          α
  have hI₀_pos : 0 < I₀ := mul_pos (𝓅                    𝒬           _) (𝒻                     hα)
  set Ckp : ℝ := Real.pi ^ (-α) * (𝒥          (1 / p) * 𝒥          (1 / q + (k : ℝ) / 2) / 𝒥          (1 / q))
  have hratio : Ckp / I₀ = gammaRatio k p q := by
    unfold gammaRatio
    dsimp only [Ckp, I₀, α]
    have hpi_ne : Real.pi ^ (-(1 / p + (k : ℝ) / 2)) ≠ 0 := (𝓅                    𝒬           _).ne'
    have hGq_ne : 𝒥          (1 / q) ≠ 0 := (𝒻                     (by positivity)).ne'
    have hGα_ne : 𝒥          (1 / p + (k : ℝ) / 2) ≠ 0 := (𝒻                     (by positivity)).ne'
    field_simp [hpi_ne, hGq_ne, hGα_ne]
  set M₀ : ℝ := psi0 α (𝒯        (α / Real.pi))
  have hM₀_nonneg : 0 ≤ M₀ := mul_nonneg (𝒦            _).le (𝒦            _).le
  have hψ₁_int : Integrable (psi1 k p) volume := psi1_integrable k hp
  -- If `rieszPowNorm k p = ⊤`, the inequality is trivial.
  by_cases htop : rieszPowNorm k p = ⊤
  · rw [htop]; exact le_top
  set Rnorm : ℝ := (rieszPowNorm k p).toReal
  suffices hreal : Ckp / I₀ ≤ Rnorm by
    rw [← hratio]
    calc 𝒞              (Ckp / I₀)
        ≤ 𝒞              Rnorm := 𝓮                        hreal
      _ = rieszPowNorm k p := 𝔢                     htop
  -- Core estimate for any `h > 0`, `M ≥ 1`, `N ≥ 2 * M + 1`.
  have hcore : ∀ (h : ℝ), 0 < h → ∀ (M : ℕ), 1 ≤ M → ∀ (N : ℕ), 2 * M + 1 ≤ N →
      (Ckp - (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) -
        ((2 * M : ℝ) / (N : ℝ)) * ∫ y : ℝ, ‖psi1 k p y‖) ≤
      Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
    intro h hh M _hM N hN
    have hN_pos_nat : 0 < N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := 𝓩.mpr            hN_pos_nat
    let F := superpositionSchwartz k p h N
    have hF_ne0 : eLpNorm (⇑F) (𝒞              p) volume ≠ 0 :=
      superposition_eLpNorm_ne_zero k hp_pos hh hN_pos_nat
    have hF_ne_top : eLpNorm (⇑F) (𝒞              p) volume ≠ ⊤ :=
      (F.memLp (𝒞              p) volume).eLpNorm_lt_top.ne
    have hF_eLp_le := superposition_eLpNorm_le k hp hh N
    have hRF_eLp_ge := superposition_rieszPow_eLpNorm_ge k hp hh hN_pos_nat
    have hG₁_avg := superposition_avg_ge k hp hh hN
    have hsup : eLpNorm (rieszPow k ⇑F) (𝒞              p) volume ≤
        rieszPowNorm k p * eLpNorm (⇑F) (𝒞              p) volume := by
      have h := le_iSup₂ (f := fun (g : SchwartzMap ℂ ℂ) (_ : eLpNorm (⇑g) (𝒞              p) volume ≠ 0) =>
        eLpNorm (rieszPow k ⇑g) (𝒞              p) volume / eLpNorm (⇑g) (𝒞              p) volume) F hF_ne0
      exact (𝔧                  hF_ne0 hF_ne_top).mp h
    have hchain : 𝒞              ((Real.pi * (N : ℝ) * h) ^ (1 / p) *
          ‖((N : ℝ) * h)⁻¹ • ∫ s in Set.Icc (-(N : ℝ) * h) 0,
            ((h : ℂ) * ∑ j ∈ 𝒢            N, psi1 k p (s + (j : ℝ) * h))‖) ≤
        rieszPowNorm k p *
          𝒞              ((Real.pi * (N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p)) :=
      le_trans hRF_eLp_ge (le_trans hsup (by gcongr))
    have hreal_chain := 𝔟                   (𝔥                  htop 𝓌                    ) hchain
    rw [𝓁                     (by positivity), 𝔞                 ,
      𝓁                     (by positivity)] at hreal_chain
    have hsplit_rhs : (Real.pi * (N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) =
        (Real.pi * (N : ℝ) * h) ^ (1 / p) * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
      rw [mul_assoc (Real.pi * (N : ℝ) * h), 𝓒             (by positivity) (by positivity)]
    rw [hsplit_rhs] at hreal_chain
    have hpref_pos : 0 < (Real.pi * (N : ℝ) * h) ^ (1 / p) := 𝓅                    (by positivity) _
    have hnorm_le : ‖((N : ℝ) * h)⁻¹ • ∫ s in Set.Icc (-(N : ℝ) * h) 0,
          ((h : ℂ) * ∑ j ∈ 𝒢            N, psi1 k p (s + (j : ℝ) * h))‖ ≤
        Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
      apply le_of_mul_le_mul_left _ hpref_pos
      linarith
    exact le_trans hG₁_avg hnorm_le
  -- Take `N → ∞`, then `M → ∞`, then `h → 0⁺`!
  have hstep_N : ∀ (h : ℝ), 0 < h → ∀ (M : ℕ), 1 ≤ M →
      Ckp - (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) ≤
        Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
    intro h hh M hM
    apply le_of_forall_pos_le_add
    intro ε hε
    set A : ℝ := ∫ y : ℝ, ‖psi1 k p y‖
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * M : ℝ) * A / ε)
    set N : ℕ := max N₀ (2 * M + 1)
    have hN_ge : 2 * M + 1 ≤ N := le_max_right _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := 𝓩.mpr            (by omega)
    have herr : ((2 * M : ℝ) / (N : ℝ)) * A ≤ ε := by
      have hN_gt : (2 * M : ℝ) * A / ε < (N : ℝ) :=
        lt_of_lt_of_le hN₀ (𝓧.mpr           (le_max_left _ _))
      rw [div_lt_iff₀ hε] at hN_gt
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      linarith
    have hc := hcore h hh M hM N hN_ge
    linarith
  have hstep_M : ∀ (h : ℝ), 0 < h →
      Ckp ≤ Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
    intro h hh
    have htend : 𝓔             
        (fun M : ℕ => ∫ y in (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ, ‖psi1 k p y‖)
        𝓘            (nhds 0) := by
      have hrew : (fun M : ℕ => ∫ y in (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ, ‖psi1 k p y‖) =
          fun M : ℕ => ∫ y : ℝ, ((Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ).indicator
            (fun u => ‖psi1 k p u‖) y := by
        ext M; rw [integral_indicator measurableSet_Icc.compl]
      rw [hrew, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      apply tendsto_integral_of_dominated_convergence (fun y => ‖psi1 k p y‖)
      · intro M; exact hψ₁_int.norm.aestronglyMeasurable.indicator measurableSet_Icc.compl
      · exact hψ₁_int.norm
      · intro M; filter_upwards with y
        by_cases hy : y ∈ (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ
        · rw [𝓆                    hy, 𝒪                   (norm_nonneg _)]
        · rw [𝓚                       hy, norm_zero]
          exact norm_nonneg _
      · filter_upwards with y
        apply tendsto_const_nhds.congr'
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (|y| / h)
        filter_upwards [𝕏                          M₀] with M hM
        have hM_gt : |y| / h < ((M + 1 : ℕ) : ℝ) := by
          have h1 : (M₀ : ℝ) ≤ (M : ℝ) := 𝓧.mpr           hM
          push_cast; linarith
        have hy_mem : y ∈ Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h) := by
          have habs : |y| < ((M + 1 : ℕ) : ℝ) * h := (div_lt_iff₀ hh).mp hM_gt
          exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
        rw [𝓚                       (Set.notMem_compl_iff.mpr hy_mem)]
    have hle_ev : ∀ M : ℕ,
        Ckp - (∫ y in (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ, ‖psi1 k p y‖) ≤
          Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) :=
      fun M => hstep_N h hh (M + 1) (𝔜            M)
    have htend2 : 𝓔             
        (fun M : ℕ => Ckp - ∫ y in (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ, ‖psi1 k p y‖)
        𝓘            (nhds (Ckp - 0)) := tendsto_const_nhds.sub htend
    simpa using le_of_tendsto htend2 (𝓴                           hle_ev)
  -- Finally let `h → 0⁺` via `h = 1 / (n + 1)`!
  have htend_h : 𝓔             
      (fun n : ℕ => Rnorm * (I₀ * (I₀ + 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * M₀) ^ (p - 1)) ^ (1 / p))
      𝓘            (nhds (Rnorm * (I₀ * I₀ ^ (p - 1)) ^ (1 / p))) := by
    have hinv : 𝓔              (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) 𝓘            (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (𝕎                            1))
    have h1 : 𝓔              (fun n : ℕ => I₀ + 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * M₀) 𝓘            (nhds I₀) := by
      simpa using (tendsto_const_nhds (x := I₀)).add
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hinv).mul tendsto_const_nhds)
    have h2 : 𝓔              (fun n : ℕ => (I₀ + 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * M₀) ^ (p - 1))
        𝓘            (nhds (I₀ ^ (p - 1))) :=
      h1.rpow_const (Or.inl hI₀_pos.ne')
    have h3 : 𝓔              (fun n : ℕ => (I₀ * (I₀ + 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * M₀) ^ (p - 1)) ^ (1 / p))
        𝓘            (nhds ((I₀ * I₀ ^ (p - 1)) ^ (1 / p))) :=
      (tendsto_const_nhds.mul h2).rpow_const (Or.inl (mul_pos hI₀_pos (𝓅                    hI₀_pos _)).ne')
    exact tendsto_const_nhds.mul h3
  have hCkp_le : Ckp ≤ Rnorm * (I₀ * I₀ ^ (p - 1)) ^ (1 / p) :=
    ge_of_tendsto htend_h (𝓴                           fun n =>
      hstep_M ((n + 1 : ℕ) : ℝ)⁻¹ (inv_pos.mpr (𝓩.mpr            (𝔜            n))))
  have hI₀_simp : (I₀ * I₀ ^ (p - 1)) ^ (1 / p) = I₀ := by
    rw [show I₀ * I₀ ^ (p - 1) = I₀ ^ p from by
      nth_rw 1 [← 𝒽             I₀]
      rw [← 𝒰             hI₀_pos]; ring_nf]
    rw [← 𝓑             hI₀_pos.le, mul_one_div_cancel hp_pos.ne', 𝒽            ]
  rw [hI₀_simp] at hCkp_le
  exact (div_le_iff₀ hI₀_pos).mpr hCkp_le

end OMA.P_arxiv_2109_08369_R1_H1

theorem OMA.solution : OMA.R_arxiv_2109_08369_R1.H1 :=
  fun k hk p hp => OMA.P_arxiv_2109_08369_R1_H1.solve_H1 k hk p hp
