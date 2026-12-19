import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1
import Mathlib
open ArithmeticFunction renaming sigma → 𝓳,zeta → 𝓷,zeta_mul_pow_eq_sigma → 𝔢,sigma_zero_apply → 𝔣,pow_zero_eq_zeta → 𝔤,natCoe_mul → 𝔥,natCoe_apply → 𝔦
open Complex renaming norm_cpow_eq_rpow_re_of_pos → 𝒞,Gamma → 𝒦,re → 𝒬,norm_ofNat → 𝒱,norm_of_nonneg → 𝒲,exp → 𝒷,im → 𝒻,cpow_def_of_ne_zero → 𝒿,normSq_eq_norm_sq → 𝓀,cos → 𝓂,norm_natCast → 𝓃,abs_re_le_norm → 𝓈,differentiableOn_dslope → 𝓌,ofReal_log → 𝓍,abs_im_le_norm → 𝓎,norm_real → 𝓏,sin → 𝓒,ofReal_ofNat → 𝓓,normSq_apply → 𝓔,ofReal_one → 𝓗,ofReal_mul → 𝓘,norm_I → 𝓛,ext → 𝓢,norm_exp → 𝓪,ofReal_natCast → 𝓬,continuous_re → 𝓮,Gamma_add_one → 𝓯,ofReal_neg → 𝓶,norm_le_abs_re_add_abs_im → 𝓸,Gamma_mul_Gamma_one_sub → 𝓼,continuous_ofReal → 𝔄,ofReal_zero → 𝔎,ofReal_sinh → 𝔏,ofReal_sub → 𝔑,ofReal_div → 𝔒,sin_mul_I → 𝔓,cpow_zero → 𝔔,one_cpow → 𝔙,zero_cpow → 𝕀,sin_eq_zero_iff → 𝕁,ofReal_re → 𝕂,ofReal_cpow → 𝕃,ofReal_cosh → 𝕄,ofReal_add → 𝕆,ne_zero_of_one_lt_re → 𝕊,mul_re → 𝕌,mul_conj → 𝕍,log → 𝕎,integral_boundary_rect_eq_zero_of_differentiableOn → 𝕏,hasDerivAt_exp → 𝕐,exp_zero → 𝕒,exp_sub → 𝕓,exp_conj → 𝕔,differentiableAt_Gamma → 𝕕,cpow_one → 𝕖,cpow_add → 𝕗,cos_sub_pi_div_two → 𝕘,cos_pi_div_two_sub → 𝕙,cos_neg → 𝕚,cos_mul_I → 𝕛,cos_add_pi → 𝕜,continuous_conj → 𝕝,conj_ofReal → 𝕞,add_conj → 𝕟,I_sq → 𝕠,Gamma_ne_zero_of_re_pos → 𝕡,Gamma_eq_integral → 𝕢,Gamma_conj → 𝕣,GammaIntegral → 𝕤
open ENNReal renaming ofReal → 𝔀,tsum_le_tsum → 𝔶,ofReal_tsum_of_nonneg → 𝔷,ofReal_ne_top → 𝔸,ofReal_mul → 𝔹,ofReal_le_ofReal → 𝔾
open Filter renaming eventually_atTop → 𝔅,eventually_ge_atTop → 𝕲
open Finset renaming Icc → 𝒶,mem_Icc → 𝓅,mem_filter → 𝓜,sum_le_sum_of_subset_of_nonneg → 𝓱,mem_singleton → 𝔍,sum_le_sum → 𝔖,sum_filter → 𝔗,mem_insert → 𝔘,sum_image → 𝔚,mem_image → 𝔛,mem_coe → 𝔡,sum_pair → 𝕥,sum_congr → 𝕦,sum_add_distrib → 𝕧,range → 𝕨,prod_le_prod → 𝕩,prod_ite → 𝕪,prod_div_distrib → 𝕫,prod_const_one → 𝕬,prod_const → 𝕭,prod_congr → 𝕮,mul_sum → 𝕯,mem_range → 𝕰,card_le_card → 𝕱
open Nat renaming cast_nonneg → 𝓑,lt_floor_add_one → 𝓵,floor_le → 𝔐,pos_of_ne_zero → 𝔞,sub_pos_of_lt → 𝔟,succ_ne_zero → 𝔩,cast_zero → 𝔰,le_floor → 𝔱,cast_sub → 𝔲,cast_lt → 𝔴
open Real renaming log → 𝒜,exp → 𝒢,pi_pos → 𝒥,sqrt → 𝒩,rpow_le_rpow_of_exponent_le → 𝒯,arctan → 𝒰,pi_gt_three → 𝒳,sinh → 𝒴,cosh → 𝒵,Gamma → 𝒸,rpow_le_rpow → 𝒽,Gamma_pos_of_pos → 𝒾,norm_eq_abs → 𝓁,eulerMascheroniConstant → 𝓇,rpow_le_one_of_one_le_of_nonpos → 𝓉,exp_add → 𝓊,rpow_natCast → 𝓋,rpow_mul → 𝓐,one_le_rpow → 𝓖,rpow_one → 𝓙,div_rpow → 𝓚,sqrt_eq_rpow → 𝓠,rpow_add → 𝓣,arctan_neg → 𝓥,add_one_le_exp → 𝓦,log_pos → 𝓧,exp_pos → 𝓨,sqrt_le_sqrt → 𝓩,mul_rpow → 𝓫,rpow_nonneg → 𝓭,log_div → 𝓰,rpow_def_of_pos → 𝓲,rpow_sub → 𝓹,rpow_neg → 𝓺,cosh_pos → 𝓻,sinh_eq_zero → 𝓽,rpow_le_rpow_of_exponent_ge → 𝓾,one_sub_inv_le_log_of_pos → 𝓿,GammaIntegral_convergent → 𝔁,pi_lt_four → 𝔂,log_le_log → 𝔃,sqrt_mul → 𝔇,cosh_eq → 𝔈,arctan_inv_of_pos → 𝔉,Gamma_eq_integral → 𝔊,sinh_two_mul → 𝔜,one_le_exp → 𝔧,exp_le_exp → 𝔨,rpow_zero → 𝔪,sqrt_sq → 𝔬,sq_sqrt → 𝔭,sinh_eq → 𝔮,log_one → 𝔯,zero_rpow → 𝕳,volume_Ioc → 𝕴,two_le_pi → 𝕵,summable_one_div_nat_rpow → 𝕶,strictAnti_eulerMascheroniSeq' → 𝕷,sqrt_le_left → 𝕸,sinh_pos_iff → 𝕹,sinh_nonpos_iff → 𝕺,sinh_nonneg_iff → 𝕻,sinh_neg → 𝕼,rpow_sub_one → 𝕽,rpow_pos_of_pos → 𝕾,rpow_neg_one → 𝕿,rpow_le_one → 𝖀,rpow_add_one → 𝖁,neg_pi_div_two_lt_arctan → 𝖂,log_two_gt_d9 → 𝖃,log_rpow → 𝖄,log_neg → 𝖅,log_ne_zero_of_pos_of_ne_one → 𝖆,log_le_sub_one_of_pos → 𝖇,le_sqrt → 𝖈,hasDerivAt_exp → 𝖉,hasDerivAt_arctan → 𝖊,finsetProd_rpow → 𝖋,exp_zero → 𝖌,exp_one_lt_d9 → 𝖍,exp_nat_mul → 𝖎,exp_mul → 𝖏,eulerMascheroniSeq' → 𝖐,cosh_neg → 𝖑,arctan_lt_pi_div_two → 𝖒
open Set renaming uIoc → 𝓴,uIoc_of_le → 𝔫,InjOn → 𝔵


/-!
# Effective Perron formula, Cauchy contour shift, and convexity bounds for the divisor problem

This file proves `OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H1`, the
first analytic step in the truncated Voronoï reduction for the Dirichlet divisor problem:
for `0 < ε ≤ 1 / 8`, setting `T(x) = 2 * π * √((⌊√x⌋₊ + 1 / 2) * x)`,

`divisorError x - (1 / π) * ∫ t in 1..T(x), Re(ζ(-ε + i t) ^ 2 * x ^ (-ε + i t) / (-ε + i t))`
`= O_ε(x ^ (1 / 4 + ε))`.

The proof proceeds in five stages:
1. Elementary rectangle boundary integrals for `1 / (s - p)` and `1 / (s - p) ^ 2`.
2. Prime-power divisor bound `d(n) ≪_δ n ^ δ` and Dirichlet series `ζ(s) ^ 2 = ∑' n, d(n) / n ^ s`.
3. Effective truncated Perron formula on `Re s = 1 + ε` via contour shifts and termwise bounds.
4. Vertical-strip bounds for `completedRiemannZeta₀`, `Gamma`, `chi`, and the Phragmén-Lindelöf
   convexity bound `‖ζ(σ + i T)‖ ≪_ε |T| ^ ((1 + ε - σ) / 2)` on `Re s ∈ [-ε, 1 + ε]`.
5. Cauchy rectangle shift from `Re s = 1 + ε` to `Re s = -ε` using Mathlib's `riemannZeta₁`
   and `dslope`, extracting the residues at `s = 1` and `s = 0` and bounding the horizontal
   segments and the `[0, 1]` vertical piece.
-/

-- Credit: @carterleffen

namespace DDP_H1

open Complex Real Set Filter Topology MeasureTheory LSeries ArithmeticFunction
open scoped Real ComplexConjugate Interval

noncomputable section

/- ========================================================================== -/
/- Section 1: Elementary rectangle boundary integrals                         -/
/- ========================================================================== -/

/-- Counterclockwise boundary integral of `f` around `[a, b] × [-T, T]`, matching
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with `z = a - T * I` and
`w = b + T * I`. -/
def rectIntegral (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (-T : ℝ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℝ) * I)) +
  I * (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b T : ℝ}
    (H : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[-T, T]])) :
    rectIntegral f a b T = 0 := by
  have hz : ((a : ℂ) + (-T : ℝ) * I).re = a := by simp
  have hzi : ((a : ℂ) + (-T : ℝ) * I).im = -T := by simp
  have hw : ((b : ℂ) + (T : ℝ) * I).re = b := by simp
  have hwi : ((b : ℂ) + (T : ℝ) * I).im = T := by simp
  have h0 := 𝕏                                                          f
    ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℝ) * I) (by simpa [hz, hzi, hw, hwi] using H)
  simpa [rectIntegral, hz, hzi, hw, hwi, smul_eq_mul] using h0

lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectIntegral (fun s => c * f s) a b T = c * rectIntegral f a b T := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_sub {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s - g s) a b T =
      rectIntegral f a b T - rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_sub hf1 hg1,
      intervalIntegral.integral_sub hf2 hg2,
      intervalIntegral.integral_sub hf3 hg3,
      intervalIntegral.integral_sub hf4 hg4]
  ring

lemma rectIntegral_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s + g s) a b T =
      rectIntegral f a b T + rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_add hf1 hg1,
      intervalIntegral.integral_add hf2 hg2,
      intervalIntegral.integral_add hf3 hg3,
      intervalIntegral.integral_add hf4 hg4]
  ring

lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ x in u..v, c / (x ^ 2 + c ^ 2) = 𝒰           (v / c) - 𝒰           (u / c) := by
  have hderiv : ∀ x ∈ uIcc u v,
      HasDerivAt (fun t => 𝒰           (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
    have h2 := (𝖊                      (x / c)).comp x h1
    refine h2.congr_deriv ?_
    have hpos1 : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hpos2 : 1 + (x / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc.ne', hpos1, hpos2]
    ring
  have hcont : Continuous (fun x : ℝ => c / (x ^ 2 + c ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)

lemma integral_vertical_inv_sub {d T : ℝ} (hd : d ≠ 0) :
    ∫ y : ℝ in (-T)..T, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      ((𝒰           (T / d) - 𝒰           ((-T) / d) : ℝ) : ℂ) := by
  have hrew : ∀ y : ℝ, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      (((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) := by
    intro y
    have hpos : (y ^ 2 + d ^ 2 : ℝ) ≠ 0 := by positivity
    apply inv_eq_of_mul_eq_one_right
    apply 𝓢          
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_re]
      field_simp [hpos]
      ring
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_im]
      field_simp [hpos]
      ring
  simp_rw [hrew]
  have hcont1 : Continuous (fun y : ℝ => ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ)) :=
    𝔄.comp                         (continuous_const.div (by fun_prop) (fun y => by positivity))
  have hcont2 : Continuous (fun y : ℝ => ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) :=
    (𝔄.comp                        
      (continuous_neg.div (by fun_prop) (fun y => by positivity))).mul continuous_const
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hodd : ∫ y : ℝ in (-T)..T, ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    suffices ∫ y : ℝ in (-T)..T, -y / (y ^ 2 + d ^ 2) = 0 by simp [this]
    have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => -y / (y ^ 2 + d ^ 2))
      (a := -T) (b := T)
    simp only [neg_neg] at hneg
    have heq : (fun y : ℝ => y / ((-y) ^ 2 + d ^ 2)) = fun y => -(-y / (y ^ 2 + d ^ 2)) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  rcases lt_or_gt_of_ne hd with hdlt | hdgt
  · have hpos : 0 < -d := by linarith
    have h := integral_div_sq_add_sq hpos (-T) T
    have h1 : ∀ y : ℝ, d / (y ^ 2 + d ^ 2) = -((-d) / (y ^ 2 + (-d) ^ 2)) := by
      intro y; ring
    simp_rw [h1, intervalIntegral.integral_neg, h]
    simp only [div_neg, 𝓥              ]
    ring
  · exact integral_div_sq_add_sq hdgt (-T) T

/-- Boundary integral of `(s - p)⁻¹` around `[a, b] × [-T, T]` for `a < p < b` and `0 < T`. -/
lemma rectIntegral_inv_sub {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => (s - (p : ℂ))⁻¹) a b T = 2 * (π : ℂ) * I := by
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) =
      2 * I * ((𝒰           ((b - p) / T) - 𝒰           ((a - p) / T) : ℝ) : ℂ) := by
    have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg 𝒻          h; simp at this; linarith
    have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg 𝒻          h; simp at this; linarith
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hdiff : ∀ x : ℝ,
        ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹ - ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹ =
        2 * I * ((T / ((x - p) ^ 2 + T ^ 2) : ℝ) : ℂ) := by
      intro x
      have h1 : (x : ℂ) + (-T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg 𝒻          h; simp at this; linarith
      have h2 : (x : ℂ) + (T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg 𝒻          h; simp at this; linarith
      have hprod : ((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) * ((x : ℂ) + (T : ℝ) * I - (p : ℂ)) =
          (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [𝕠           ]
      rw [inv_sub_inv h1 h2, hprod]
      push_cast
      have hden : (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (x - p) ^ 2 + T ^ 2 ≠ 0 by positivity)
      have hden' : ((x : ℂ) - (p : ℂ)) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by
        simpa using hden
      rw [div_eq_iff hden']
      field_simp [hden']
      ring
    simp_rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (u ^ 2 + T ^ 2)) p (a := a) (b := b)
    rw [hcomp, integral_div_sq_add_sq hT]
  have hright : ∫ y : ℝ in (-T)..T, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((2 * 𝒰           (T / (b - p)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((b - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hpb.ne')]
    simp only [neg_div, 𝓥              , sub_neg_eq_add, two_mul]
  have hleft : ∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((-2 * 𝒰           (T / (p - a)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((a - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hap.ne)]
    have hneg : T / (a - p) = -(T / (p - a)) := by
      rw [← div_neg]; congr 1; ring
    have hneg2 : (-T) / (a - p) = T / (p - a) := by
      rw [show a - p = -(p - a) by ring, neg_div_neg_eq]
    rw [hneg, hneg2, 𝓥              ]
    congr 1; ring
  have h1 : 𝒰           ((b - p) / T) + 𝒰           (T / (b - p)) = π / 2 := by
    have hbp : 0 < (b - p) / T := div_pos (sub_pos.mpr hpb) hT
    have hinv := 𝔉                      hbp
    rw [inv_div] at hinv
    linarith
  have h2 : 𝒰           ((p - a) / T) + 𝒰           (T / (p - a)) = π / 2 := by
    have hpa : 0 < (p - a) / T := div_pos (sub_pos.mpr hap) hT
    have hinv := 𝔉                      hpa
    rw [inv_div] at hinv
    linarith
  have ha_neg : 𝒰           ((a - p) / T) = -𝒰           ((p - a) / T) := by
    rw [show (a - p) / T = -((p - a) / T) by ring, 𝓥              ]
  have hreal :
      2 * (𝒰           ((b - p) / T) - 𝒰           ((a - p) / T)) +
      2 * 𝒰           (T / (b - p)) - (-2 * 𝒰           (T / (p - a))) = 2 * π := by
    linarith [h1, h2, ha_neg]
  unfold rectIntegral
  rw [hhoriz, hright, hleft]
  calc 2 * I * ↑(𝒰           ((b - p) / T) - 𝒰           ((a - p) / T)) +
        I * ↑(2 * 𝒰           (T / (b - p))) - I * ↑(-2 * 𝒰           (T / (p - a)))
      = I * ↑(2 * (𝒰           ((b - p) / T) - 𝒰           ((a - p) / T)) +
          2 * 𝒰           (T / (b - p)) - (-2 * 𝒰           (T / (p - a)))) := by
        simp only [𝔑                 , 𝕆                 , 𝓘                 , 𝓶                 ,
          𝓓                   ]
        ring
    _ = I * ↑(2 * π) := by rw [hreal]
    _ = 2 * (π : ℂ) * I := by simp only [𝓘                 , 𝓓                   ]; ring

/-- Boundary integral of `((s - p) ^ 2)⁻¹` around `[a, b] × [-T, T]` is zero when `a < p < b`
and `0 < T`. -/
lemma rectIntegral_inv_sub_sq {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => ((s - (p : ℂ)) ^ 2)⁻¹) a b T = 0 := by
  let F : ℂ → ℂ := fun s => -((s - (p : ℂ))⁻¹)
  have hderivF : ∀ s : ℂ, s ≠ (p : ℂ) → HasDerivAt F (((s - (p : ℂ)) ^ 2)⁻¹) s := by
    intro s hs
    have hne : s - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hs
    have h1 := (((hasDerivAt_id s).sub_const (p : ℂ)).inv hne).neg
    refine h1.congr_deriv ?_
    simp [div_eq_mul_inv]
  have hbot : ∫ x : ℝ in a..b, (((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (-T : ℝ) * I) - F ((a : ℂ) + (-T : ℝ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((t : ℂ) + (-T : ℝ) * I)) (fun x _ => ?_) ?_
    · have hne : (x : ℂ) + (-T : ℝ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg 𝒻          h; simp at this; linarith
      have hc := ((hderivF _ hne).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const ((-T : ℝ) * I))).congr_deriv (mul_one _)
      exact hc.comp_ofReal
    · refine (Continuous.inv₀ (by fun_prop) (fun x h => ?_)).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg 𝒻          this; simp at h'; linarith
  have htop : ∫ x : ℝ in a..b, (((x : ℂ) + (T : ℝ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (T : ℝ) * I) - F ((a : ℂ) + (T : ℝ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((t : ℂ) + (T : ℝ) * I)) (fun x _ => ?_) ?_
    · have hne : (x : ℂ) + (T : ℝ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg 𝒻          h; simp at this; linarith
      have hc := ((hderivF _ hne).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const ((T : ℝ) * I))).congr_deriv (mul_one _)
      exact hc.comp_ofReal
    · refine (Continuous.inv₀ (by fun_prop) (fun x h => ?_)).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg 𝒻          this; simp at h'; linarith
  have hright : I * ∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (T : ℝ) * I) - F ((b : ℂ) + (-T : ℝ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((b : ℂ) + (t : ℂ) * I)) (fun y _ => ?_) ?_
    · have hne : (b : ℂ) + (y : ℂ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg 𝒬          h; simp at this; linarith
      have hpath : HasDerivAt (fun z : ℂ => (b : ℂ) + z * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (b : ℂ)
      have hc := ((hderivF _ hne).comp (y : ℂ) hpath).congr_deriv (mul_comm _ _)
      exact hc.comp_ofReal
    · refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h => ?_))).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg 𝒬          this; simp at h'; linarith
  have hleft : I * ∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((a : ℂ) + (T : ℝ) * I) - F ((a : ℂ) + (-T : ℝ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I)) (fun y _ => ?_) ?_
    · have hne : (a : ℂ) + (y : ℂ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg 𝒬          h; simp at this; linarith
      have hpath : HasDerivAt (fun z : ℂ => (a : ℂ) + z * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (a : ℂ)
      have hc := ((hderivF _ hne).comp (y : ℂ) hpath).congr_deriv (mul_comm _ _)
      exact hc.comp_ofReal
    · refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h => ?_))).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg 𝒬          this; simp at h'; linarith
  unfold rectIntegral
  rw [hbot, htop, hright, hleft]
  ring

/- ========================================================================== -/
/- Section 2: Divisor bound and Dirichlet series for `ζ(s)^2`                 -/
/- ========================================================================== -/

/-- Prime-power divisor bound: for every `δ > 0`, `d(n) ≤ C * n ^ δ` for all `n ≥ 1`. -/
lemma card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let A : ℝ := 1 + 2 / (δ * 𝒜        2)
  have hlog2 : 0 < 𝒜        2 := 𝓧            (by norm_num)
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have : 0 < 2 / (δ * 𝒜        2) := by positivity
    linarith
  let M : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1
  refine ⟨A ^ M, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn0
  have hnprod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn0).symm
    conv_lhs => rw [hfac]
    rw [Nat.cast_prod, ← 𝖋                    _ _ (fun p _ => by positivity)]
    refine 𝕮                 rfl fun p _ => ?_
    rw [Nat.cast_pow, ← 𝓋                , ← 𝓐             (𝓑               p),
        mul_comm, 𝓐             (𝓑               p), 𝓋                ]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < M then A else 1 := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set k := n.factorization p
    split_ifs with hlt
    · have hpow1 : (2 : ℝ) ^ (δ * k) ≤ ((p : ℝ) ^ δ) ^ k := by
        rw [← 𝓋                , ← 𝓐             hp_pos.le]
        exact 𝒽                 (by norm_num) hp2 (by positivity)
      have hexp : 1 + (k : ℝ) * (δ * 𝒜        2) ≤ (2 : ℝ) ^ (δ * k) := by
        rw [𝓲                    (by norm_num : (0 : ℝ) < 2)]
        have := 𝓦                   (𝒜        2 * (δ * k))
        linarith
      have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
      rw [div_le_iff₀ hden_pos]
      have hlin : ((k + 1 : ℕ) : ℝ) ≤ A * (1 + (k : ℝ) * (δ * 𝒜        2)) := by
        push_cast
        dsimp only [A]
        have hmul : (2 / (δ * 𝒜        2)) * ((k : ℝ) * (δ * 𝒜        2)) = 2 * (k : ℝ) := by
          field_simp [hδ.ne', hlog2.ne']
        have h1 : 0 ≤ 2 / (δ * 𝒜        2) := by positivity
        have h2 : 0 ≤ (k : ℝ) * (δ * 𝒜        2) := by positivity
        nlinarith
      calc ((k + 1 : ℕ) : ℝ)
          ≤ A * (1 + (k : ℝ) * (δ * 𝒜        2)) := hlin
        _ ≤ A * (2 : ℝ) ^ (δ * k) := by gcongr
        _ ≤ A * ((p : ℝ) ^ δ) ^ k := by gcongr
    · push Not at hlt
      have h2le : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have hceil : (2 : ℝ) ^ (1 / δ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        have hMp : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ p by omega)
        linarith
      have hbase : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have := 𝒽                 (by positivity) h2le hδ.le
        rwa [← 𝓐             (by norm_num), one_div_mul_cancel hδ.ne', 𝓙            ] at this
      have hpow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
      rw [div_le_one hden_pos]
      exact hpow.trans (pow_le_pow_left₀ (by norm_num) hbase k)
  have hprod_le :
      (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤
        ∏ p ∈ n.primeFactors, (if p < M then A else 1) := by
    rw [hcard, hnprod, ← 𝕫                      ]
    exact 𝕩                   (fun p _ => by positivity) hfactor
  have hprod_bound : ∏ p ∈ n.primeFactors, (if p < M then A else 1) ≤ A ^ M := by
    rw [𝕪              , 𝕬                    , mul_one, 𝕭                ]
    have hsub : (n.primeFactors.filter (· < M)) ⊆ 𝕨            M := by
      intro p hp
      simp only [𝓜                , 𝕰               ] at hp ⊢
      exact hp.2
    have hcard_le : (n.primeFactors.filter (· < M)).card ≤ M := by
      simpa using 𝕱                   hsub
    exact pow_le_pow_right₀ hA1 hcard_le
  have hnpos : 0 < (n : ℝ) ^ δ := by positivity
  rw [← div_le_iff₀ hnpos]
  exact hprod_le.trans hprod_bound

/-- For `1 < s.re`, `ζ(s)^2 = ∑' n : ℕ, d(n) / n^s` and the series converges absolutely. -/
lemma sq_zeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s ^ 2 = ∑' n : ℕ, (n.divisors.card : ℂ) / (n : ℂ) ^ s ∧
      Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ s.re) := by
  set Z : ArithmeticFunction ℂ :=
    ((𝓷                       : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((𝓷                       n : ℕ) : ℂ) := by funext n; simp [Z]
  have h1 : (fun n => ((𝓳                        0 n : ℕ) : ℂ)) = ⇑(Z * Z) := by
    rw [← 𝔢                                       , 𝔤                                  ]
    funext n; simp only [Z, ← 𝔥                            , 𝔦                              ]
  have hsZ : LSeriesSummable ⇑Z s := by
    rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs
  have hmul := LSeries_mul' hsZ hsZ
  have hsmul := LSeriesSummable_mul hsZ hsZ
  rw [← h1] at hmul hsmul
  rw [hZ, LSeries_zeta_eq_riemannZeta hs, ← sq] at hmul
  have hterm : ∀ n : ℕ, LSeries.term (fun m => ((𝓳                        0 m : ℕ) : ℂ)) s n =
      (n.divisors.card : ℂ) / (n : ℂ) ^ s := by
    intro n
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, 𝔩               , ↓reduceIte, 𝔣                                  ]
  constructor
  · rw [← hmul, LSeries]
    exact tsum_congr hterm
  · have hnorm := hsmul.norm
    refine hnorm.congr fun n => ?_
    rw [hterm n]
    cases n with
    | zero => simp
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      rw [norm_div, 𝓃                   , ← 𝓬                     ,
          𝒞                                   hkpos]

/-- On `Re s = σ > 1`, `‖ζ(σ + i t)‖ ≤ ∑' n : ℕ, 1 / n ^ σ`. -/
lemma norm_zeta_le_tsum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ := by
  have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ σ) :=
    𝕶.mpr                              hσ
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (1 : ℝ) / (n : ℝ) ^ σ := by
    intro n
    cases n with
    | zero =>
      have hne : (σ : ℂ) + (t : ℂ) * I ≠ 0 := 𝕊                            hre
      have hσ0 : σ ≠ 0 := by linarith
      simp [𝕀                 hne, 𝕳              hσ0]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      rw [norm_div, norm_one, ← 𝓬                     ,
          𝒞                                   hkpos]
      simp
  have hsn : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)

/- ========================================================================== -/
/- Section 3: Effective Perron formula                                        -/
/- ========================================================================== -/

/-- Truncated Perron integral `(1 / (2 π)) ∫_{-T}^{T} y^{c + i t} / (c + i t) dt`. -/
def perronInt (y c T : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) : ‖𝒷           ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ u ∈ [[(0 : ℝ), θ]],
      HasDerivAt (fun t : ℝ => 𝒷           ((t : ℂ) * I)) (I * 𝒷           ((u : ℂ) * I)) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℂ => 𝒷           (z * I))
        (𝒷           ((u : ℂ) * I) * I) (u : ℂ) := by
      have := (𝕐                      ((u : ℂ) * I)).comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).mul_const I)
      exact this.congr_deriv (by ring)
    exact (h1.congr_deriv (mul_comm _ _)).comp_ofReal
  have hcont : Continuous (fun u : ℝ => I * 𝒷           ((u : ℂ) * I)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
  simp only [𝔎                  , zero_mul, 𝕒               ] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ 𝓴        (0 : ℝ) θ, ‖I * 𝒷           ((u : ℂ) * I)‖ ≤ 1 := by
    intro u _
    rw [norm_mul, 𝓛             , one_mul, 𝓪               ]
    simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

lemma perronInt_one {c T : ℝ} (hc : 0 < c) :
    perronInt 1 c T = ((𝒰           (T / c) / π : ℝ) : ℂ) := by
  unfold perronInt
  simp only [𝓗                 , 𝔙               , one_div]
  rw [integral_vertical_inv_sub hc.ne']
  have hneg : 𝒰           ((-T) / c) = -𝒰           (T / c) := by
    rw [neg_div, 𝓥              ]
  rw [hneg, sub_neg_eq_add, ← two_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast 𝒥.ne'          
  push_cast
  field_simp [hπ]

lemma norm_perronInt_sub_rpow_mul_one {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤
      y ^ c * T * |𝒜        y| / π := by
  have hcont1 : Continuous (fun t : ℝ =>
      ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div ?_ (by fun_prop) (fun t h => ?_)
    · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simpa using hy))
    · have := congrArg 𝒬          h; simp at this; linarith
  have hcont2 : Continuous (fun t : ℝ =>
      ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun t h => ?_)
    have := congrArg 𝒬          h; simp at this; linarith
  have hdiff : perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T =
      (1 / (2 * (π : ℂ))) * ((y ^ c : ℝ) : ℂ) *
        ∫ t : ℝ in (-T)..T,
          (𝒷           (((t * 𝒜        y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I) := by
    unfold perronInt
    have hstep1 :
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
        ((y ^ c : ℝ) : ℂ) * ((1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (π : ℂ))) *
          ((∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
           ((y ^ c : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) := by
      ring
    simp only [𝓗                 ]
    rw [hstep1, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ),
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
          ((hcont2.intervalIntegrable _ _).const_mul _),
        mul_assoc, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [𝔙               ]
    have hpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        ((y ^ c : ℝ) : ℂ) * 𝒷           (((t * 𝒜        y : ℝ) : ℂ) * I) := by
      rw [𝕗                _ _ (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← 𝕃                   hy.le,
          𝒿                           (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← 𝓍                  hy.le]
      congr 2
      push_cast
      ring
    rw [hpow]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_div, norm_one, norm_mul, 𝒱                 ,
      𝒲                      𝒥.le          , 𝒲                      (𝓭                hy.le c)]
  have hbound : ∀ t ∈ 𝓴        (-T) T,
      ‖(𝒷           (((t * 𝒜        y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        |𝒜        y| := by
    intro t _
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [norm_div]
      have hnum : ‖𝒷           (((t * 𝒜        y : ℝ) : ℂ) * I) - 1‖ ≤ |t| * |𝒜        y| := by
        simpa [abs_mul] using norm_cexp_I_mul_sub_one_le (t * 𝒜        y)
      have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa using 𝓎                      ((c : ℂ) + (t : ℂ) * I)
      have htpos : 0 < |t| := abs_pos.mpr ht
      calc ‖𝒷           (((t * 𝒜        y : ℝ) : ℂ) * I) - 1‖ / ‖(c : ℂ) + (t : ℂ) * I‖
          ≤ (|t| * |𝒜        y|) / |t| := by gcongr
        _ = |𝒜        y| := mul_div_cancel_left₀ _ htpos.ne'
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hlen] at hint
  calc 1 / (2 * π) * y ^ c *
        ‖∫ t : ℝ in (-T)..T,
          (𝒷           (((t * 𝒜        y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖
      ≤ 1 / (2 * π) * y ^ c * (|𝒜        y| * (2 * T)) := by gcongr
    _ = y ^ c * T * |𝒜        y| / π := by field_simp [𝒥.ne'          ]

lemma integral_rpow_const {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (u v : ℝ) :
    ∫ σ : ℝ in u..v, y ^ σ = (y ^ v - y ^ u) / 𝒜        y := by
  have hlog : 𝒜        y ≠ 0 := 𝖆                                 hy hy1
  have hderiv : ∀ σ ∈ [[u, v]],
      HasDerivAt (fun t : ℝ => y ^ t / 𝒜        y) (y ^ σ) σ := by
    intro σ _
    have h2 : HasDerivAt (fun t : ℝ => 𝒢        (t * 𝒜        y) / 𝒜        y) (y ^ σ) σ := by
      have ha : HasDerivAt (fun t : ℝ => t * 𝒜        y) (𝒜        y) σ := by
        simpa using (hasDerivAt_id σ).mul_const (𝒜        y)
      have hb := (𝖉                   (σ * 𝒜        y)).comp σ ha
      have hc := hb.div_const (𝒜        y)
      refine hc.congr_deriv ?_
      rw [𝓲                    hy, mul_comm (𝒜        y) σ]
      field_simp [hlog]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [𝓲                    hy, mul_comm]
  have hcont : Continuous (fun σ : ℝ => y ^ σ) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hy.ne')
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable u v)

/-- Perron bound for `y > 1`: `‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * log y)`. -/
lemma norm_perronInt_gt_one_sub_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * 𝒜        y) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < 𝒜        y := 𝓧            hy
  have hstep : ∀ R : ℝ, 0 < R →
      ‖perronInt y c T - 1‖ ≤ T / (π * R) + y ^ c / (π * T * 𝒜        y) := by
    intro R hR
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hfd : Differentiable ℂ (dslope g 0) := by
      rw [← differentiableOn_univ]
      exact (𝓌                               univ_mem).mpr hgd.differentiableOn
    have hrect0 : rectIntegral (dslope g 0) (-R) c T = 0 :=
      rectIntegral_eq_zero_of_differentiableOn hfd.differentiableOn
    have hinv : rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T = 2 * (π : ℂ) * I :=
      rectIntegral_inv_sub (by linarith) hc hT
    have hrel : ∀ s : ℂ, s ≠ 0 → dslope g 0 s = g s / s - (s - (0 : ℂ))⁻¹ := by
      intro s hs
      rw [dslope_of_ne _ hs, slope_def_field]
      simp only [g, sub_zero, 𝔔                , sub_div, one_div]
    have hrect_eq : rectIntegral (dslope g 0) (-R) c T =
        rectIntegral (fun s => g s / s) (-R) c T - rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T := by
      have hne_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg 𝒻          h; simp at this; linarith
      have hne_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg 𝒻          h; simp at this; linarith
      have hne_r : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg 𝒬          h; simp at this; linarith
      have hne_l : ∀ t : ℝ, (((-R : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg 𝒬          h; simp at this; linarith
      have hcongr : rectIntegral (dslope g 0) (-R) c T =
          rectIntegral (fun s => g s / s - (s - (0 : ℂ))⁻¹) (-R) c T := by
        unfold rectIntegral
        congr 1; congr 1; congr 1
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_bot σ)
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_top σ)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_r t)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_l t)
      rw [hcongr]
      refine rectIntegral_sub ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_bot).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_bot σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_top).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_top σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_r).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_r t)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_l).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_l t)).intervalIntegrable _ _
    have hrectG : rectIntegral (fun s => g s / s) (-R) c T = 2 * (π : ℂ) * I := by
      linear_combination hrect_eq.symm + hrect0 + hinv
    set Ibot := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 2 * (π : ℂ) * I := hrectG
    have hsplit : perronInt y c T - 1 =
        (1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot + (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Ir - 1 = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast 𝒥.ne'          
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination hrectG'
    rw [hsplit]
    have hnorm_l : ‖(1 / (2 * (π : ℂ))) * Il‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, 𝒱                 ,
          𝒲                      𝒥.le          ]
      have hb : ∀ t ∈ 𝓴        (-T) T,
          ‖g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, 𝒞                                   hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ (-R) ≤ 1 := 𝓉                                    hy.le (by linarith)
        have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I‖ := by
          have := 𝓈                      (((-R : ℝ) : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Il‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [𝒥.ne'          , hR.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * 𝒜        y) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, 𝒱                 ,
          𝒲                      𝒥.le          , 𝓛             , mul_one]
      have hle : ∀ σ ∈ Ioc (-R) c,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, 𝒞                                   hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := 𝓎                      ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume (-R) c :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -R ≤ c)
        (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy.ne'] at hi
      have hsub : (y ^ c - y ^ (-R)) / 𝒜        y / T ≤ y ^ c / (T * 𝒜        y) := by
        have hpos : 0 ≤ y ^ (-R) := 𝓭                hy0.le (-R)
        rw [div_div, mul_comm (𝒜        y) T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in (-R)..c,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * 𝒜        y)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * 𝒜        y) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * 𝒜        y) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * 𝒜        y) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_add_le ((1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_sub_le ((1 / (2 * (π : ℂ))) * Il) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * 𝒜        y) + y ^ c / (2 * π * T * 𝒜        y) =
        y ^ c / (π * T * 𝒜        y) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * 𝒜        y)) atTop
      (𝓝 (0 + y ^ c / (π * T * 𝒜        y))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (𝔅.mpr                       ⟨1, fun R hR => hstep R (by linarith)⟩)

/-- Perron bound for `0 < y < 1`: `‖perronInt y c T‖ ≤ y ^ c / (π * T * |log y|)`. -/
lemma norm_perronInt_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T‖ ≤ y ^ c / (π * T * |𝒜        y|) := by
  have hlog_neg : 𝒜        y < 0 := 𝖅            hy0 hy1
  have habs_log : |𝒜        y| = -𝒜        y := abs_of_neg hlog_neg
  have hstep : ∀ R : ℝ, c < R →
      ‖perronInt y c T‖ ≤ T / (π * R) + y ^ c / (π * T * |𝒜        y|) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hrectG : rectIntegral (fun s => g s / s) c R T = 0 := by
      refine rectIntegral_eq_zero_of_differentiableOn ?_
      refine hgd.differentiableOn.div differentiableOn_id (fun s hs h0 => ?_)
      have hre : s.re ∈ [[c, R]] := hs.1
      rw [uIcc_of_le hR.le] at hre
      rw [h0, zero_re] at hre
      linarith [hre.1]
    set Ibot := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 0 := hrectG
    have hsplit : perronInt y c T =
        (1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot - (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Il = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast 𝒥.ne'          
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination -hrectG'
    rw [hsplit]
    have hnorm_r : ‖(1 / (2 * (π : ℂ))) * Ir‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, 𝒱                 ,
          𝒲                      𝒥.le          ]
      have hb : ∀ t ∈ 𝓴        (-T) T,
          ‖g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, 𝒞                                   hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ R ≤ 1 := 𝖀                hy0.le hy1.le hR0.le
        have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
          have := 𝓈                      ((R : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Ir‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [𝒥.ne'          , hR0.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in c..R, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * |𝒜        y|) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, 𝒱                 ,
          𝒲                      𝒥.le          , 𝓛             , mul_one]
      have hle : ∀ σ ∈ Ioc c R,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, 𝒞                                   hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := 𝓎                      ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume c R :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le hR.le (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy1.ne] at hi
      have hsub : (y ^ R - y ^ c) / 𝒜        y / T ≤ y ^ c / (T * |𝒜        y|) := by
        have hpos : 0 ≤ y ^ R := 𝓭                hy0.le R
        have heq : (y ^ R - y ^ c) / 𝒜        y = (y ^ c - y ^ R) / |𝒜        y| := by
          rw [habs_log, div_neg, ← neg_div, neg_sub]
        rw [heq, div_div, mul_comm |𝒜        y| T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in c..R,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * |𝒜        y|)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * |𝒜        y|) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * |𝒜        y|) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * |𝒜        y|) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_sub_le ((1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_add_le ((1 / (2 * (π : ℂ))) * Ir) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * |𝒜        y|) + y ^ c / (2 * π * T * |𝒜        y|) =
        y ^ c / (π * T * |𝒜        y|) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * |𝒜        y|)) atTop
      (𝓝 (0 + y ^ c / (π * T * |𝒜        y|))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (𝔅.mpr                       ⟨c + 1, fun R hR => hstep R (by linarith)⟩)

/-- Uniform bound on `perronInt y c T` when `1 / 2 ≤ y ≤ 2`, `0 < c ≤ 2`, `1 ≤ T`. -/
lemma norm_perronInt_near_one {y c T : ℝ}
    (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 2) (hc0 : 0 < c) (hc2 : c ≤ 2) (hT : 1 ≤ T) :
    ‖perronInt y c T‖ ≤ 4 := by
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hyc : y ^ c ≤ 4 := by
    calc y ^ c ≤ 2 ^ c := 𝒽                 hy0.le hy2 hc0.le
      _ ≤ 2 ^ (2 : ℝ) := 𝒯                                (by norm_num) hc2
      _ = 4 := by norm_num
  have hπ3 : (3 : ℝ) < π := 𝒳               
  by_cases hsmall : T * |𝒜        y| ≤ 1
  · have h1 := norm_perronInt_sub_rpow_mul_one hy0 hc0 hT0
    have h2 : ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤ y ^ c / 2 := by
      rw [perronInt_one hc0, norm_mul, 𝒲                      (𝓭                hy0.le c),
          𝓏                , 𝓁               , abs_div, abs_of_pos 𝒥          ]
      have harc : |𝒰           (T / c)| ≤ π / 2 := by
        rw [abs_le]
        exact ⟨(𝖂                             _).le, (𝖒                         _).le⟩
      have hdiv : |𝒰           (T / c)| / π ≤ 1 / 2 := by
        rw [div_le_iff₀ 𝒥          ]; linarith
      calc y ^ c * (|𝒰           (T / c)| / π) ≤ y ^ c * (1 / 2) := by gcongr
        _ = y ^ c / 2 := by ring
    have h3 : y ^ c * T * |𝒜        y| / π ≤ y ^ c / 3 := by
      have : y ^ c * T * |𝒜        y| ≤ y ^ c := by
        calc y ^ c * T * |𝒜        y| = y ^ c * (T * |𝒜        y|) := by ring
          _ ≤ y ^ c * 1 := by gcongr
          _ = y ^ c := mul_one _
      calc y ^ c * T * |𝒜        y| / π ≤ y ^ c / π := by gcongr
        _ ≤ y ^ c / 3 := by gcongr
    have htri : ‖perronInt y c T‖ ≤
        ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ +
          ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ := by
      simpa using norm_add_le (perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
        (((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
    linarith
  · push Not at hsmall
    have hne1 : y ≠ 1 := by
      intro h; rw [h, 𝔯           , abs_zero, mul_zero] at hsmall; linarith
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have h1 := norm_perronInt_lt_one hy0 hlt hc0 hT0
      have hden : 3 ≤ π * T * |𝒜        y| := by
        nlinarith [𝒳               ]
      calc ‖perronInt y c T‖ ≤ y ^ c / (π * T * |𝒜        y|) := h1
        _ ≤ 4 / 3 := by gcongr
        _ ≤ 4 := by norm_num
    · have h1 := norm_perronInt_gt_one_sub_one hgt hc0 hT0
      have hlog : 𝒜        y = |𝒜        y| := (abs_of_pos (𝓧            hgt)).symm
      have hden : 3 ≤ π * T * 𝒜        y := by
        rw [hlog]; nlinarith [𝒳               ]
      have htri : ‖perronInt y c T‖ ≤ ‖perronInt y c T - 1‖ + 1 := by
        simpa using norm_add_le (perronInt y c T - 1) 1
      have hq : y ^ c / (π * T * 𝒜        y) ≤ 4 / 3 := by gcongr
      linarith

/-- Swapping the truncated vertical integral on `Re s = c > 1` with the Dirichlet series of `ζ^2`. -/
lemma perron_swap {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T,
        riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
    ∑' n : ℕ, (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T := by
  have hc0 : 0 < c := by linarith
  have hsum_d : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ c) := by
    have hre : 1 < ((c : ℂ)).re := by simpa using hc
    simpa using (sq_zeta_eq_tsum hre).2
  let f : ℕ → ℝ → ℂ := fun n t =>
    (n.divisors.card : ℂ) *
      ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))
  have hpoint : ∀ t : ℝ,
      riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, f n t := by
    intro t
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc
    rw [(sq_zeta_eq_tsum hre).1, ← tsum_mul_right, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [f]
    | succ k =>
      simp only [f]
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdiv : ((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
        rw [𝒿                           (Complex.ofReal_ne_zero.mpr (div_pos hx hkpos).ne'),
            𝒿                           (Complex.ofReal_ne_zero.mpr hx.ne'),
            𝒿                           (Nat.cast_ne_zero.mpr (𝔩                k)),
            ← 𝓬                     ,
            ← 𝓍                  (div_pos hx hkpos).le,
            ← 𝓍                  hx.le,
            ← 𝓍                  hkpos.le,
            𝓰            hx.ne' hkpos.ne',
            𝔑                 , sub_mul, 𝕓              ]
      rw [hdiv]
      ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioc (-T) T)) := by
    intro n
    cases n with
    | zero =>
      have : f 0 = 0 := by ext t; simp [f]
      rw [this]; exact aestronglyMeasurable_const
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      have hcont : Continuous (f (k + 1)) := by
        refine continuous_const.mul (Continuous.div ?_ (by fun_prop) (fun t h => ?_))
        · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by rw [𝕂                ]; exact hdivpos))
        · have := congrArg 𝒬          h; simp at this; linarith
      exact hcont.aestronglyMeasurable
  have hnorm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖f n t‖ ≤ (x ^ c / c) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c) := by
    intro n t
    cases n with
    | zero => simp [f]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      simp only [f]
      rw [norm_mul, 𝓃                   , norm_div, 𝒞                                   hdivpos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      rw [𝓚             hx.le hkpos.le]
      have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have := 𝓈                      ((c : ℂ) + (t : ℂ) * I)
        simpa [abs_of_pos hc0] using this
      calc ((k + 1).divisors.card : ℝ) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / ‖(c : ℂ) + (t : ℂ) * I‖)
          ≤ ((k + 1).divisors.card : ℝ) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c) := by gcongr
        _ = (x ^ c / c) * (((k + 1).divisors.card : ℝ) / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  have hfin : ∑' n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≠ ⊤ := by
    have hle_enn : ∀ n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
        𝔀              ((2 * T * (x ^ c / c)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)) := by
      intro n
      have h1 : ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
          ∫⁻ _ in Ioc (-T) T, 𝔀              ((x ^ c / c) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
        rw [← ofReal_norm]
        exact 𝔾                        (hnorm_le n t)
      refine h1.trans ?_
      rw [setLIntegral_const, 𝕴              , sub_neg_eq_add, ← two_mul,
          ← 𝔹                  (by positivity)]
      exact le_of_eq (congrArg 𝔀              (by ring))
    have hsum_real : Summable (fun n : ℕ =>
        (2 * T * (x ^ c / c)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)) :=
      hsum_d.mul_left _
    refine ne_top_of_le_ne_top ?_ (𝔶                    hle_enn)
    rw [← 𝔷                             (fun n => by positivity) hsum_real]
    exact 𝔸                    
  rw [MeasureTheory.integral_tsum hmeas hfin, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold perronInt
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  simp only [f, integral_const_mul]
  ring

/-- Helper: harmonic sum bound `∑ k ∈ Icc 1 N, 1 / k ≤ 1 + log N` for `1 ≤ N`. -/
lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ 𝒶          1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + 𝒜        (N : ℝ) := by
  have hharm : ∑ k ∈ 𝒶          1 N, (1 : ℝ) / (k : ℝ) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hharm]
  have hanti := 𝕷.antitone                                   hN
  unfold 𝖐                        at hanti
  rw [if_neg (by omega), if_neg (by omega)] at hanti
  have hh1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ, harmonic_zero]
  simp only [hh1, Nat.cast_one, 𝔯           , sub_zero] at hanti
  linarith

/-- Helper bound for the middle Perron error terms `x / 2 < n < 2 * x`, `n ∉ {⌊x⌋₊, ⌊x⌋₊ + 1}`. -/
lemma perron_mid_sum_bound {ε Cd x T : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hCd_pos : 0 < Cd)
    (hCd : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ (ε / 2))
    (hx : 4 ≤ x) (hT : 4 * x ^ ((3 : ℝ) / 4) ≤ T) :
    let N : ℕ := ⌊x⌋₊
    let c : ℝ := 1 + ε
    let Bmid : ℕ → ℝ := fun n =>
      if (n ≠ N ∧ n ≠ N + 1) ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x then
        (n.divisors.card : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |𝒜        (x / (n : ℝ))|))
      else 0
    ∑ n ∈ 𝒶          1 (2 * N + 2), Bmid n ≤ 64 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
  intro N c Bmid
  have hx0 : 0 < x := by linarith
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc2 : c ≤ 2 := by dsimp [c]; linarith
  have hT0 : 0 < T := by
    have : 0 < x ^ ((3 : ℝ) / 4) := by positivity
    linarith
  have hN4 : 4 ≤ N := 𝔱            (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := 𝔐            hx0.le
  have hxN1 : x < (N : ℝ) + 1 := 𝓵                    x
  have hdn_bound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) < 2 * x →
      (n.divisors.card : ℝ) ≤ 2 * Cd * x ^ (ε / 2) := by
    intro n hn1 hlt2
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 := hCd n hn1
    have h2 : (n : ℝ) ^ (ε / 2) ≤ (2 * x) ^ (ε / 2) :=
      𝒽                 hn0.le hlt2.le (by positivity)
    have h3 : (2 * x) ^ (ε / 2) ≤ 2 * x ^ (ε / 2) := by
      rw [𝓫             (by norm_num) hx0.le]
      have : (2 : ℝ) ^ (ε / 2) ≤ 2 := by
        calc (2 : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              𝒯                                (by norm_num) (by linarith)
          _ = 2 := 𝓙             2
      gcongr
    calc (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ (ε / 2) := h1
      _ ≤ Cd * (2 * x) ^ (ε / 2) := by gcongr
      _ ≤ Cd * (2 * x ^ (ε / 2)) := by gcongr
      _ = 2 * Cd * x ^ (ε / 2) := by ring
  have hmid_term : ∀ n ∈ 𝒶          1 (2 * N + 2),
      Bmid n ≤
        (16 * Cd * x ^ (1 + ε / 2) / (π * T)) *
          (if n < N then 1 / ((N - n : ℕ) : ℝ)
           else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (𝓅.mp              hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [Bmid]
    split_ifs with h hltN hgtN1
    · rcases h with ⟨⟨_, _⟩, hlt1, hlt2⟩
      have hy_gt : 1 < x / (n : ℝ) :=
        (one_lt_div hn0).mpr (lt_of_lt_of_le (by exact_mod_cast hltN) hNx)
      have hlog_ge : ((N - n : ℕ) : ℝ) / (2 * x) ≤ |𝒜        (x / (n : ℝ))| := by
        rw [abs_of_pos (𝓧            hy_gt)]
        have h1 := 𝓿                              (div_pos hx0 hn0)
        rw [inv_div] at h1
        have h2 : 1 - (n : ℝ) / x = (x - (n : ℝ)) / x := by field_simp [hx0.ne']
        rw [h2] at h1
        have h3 : ((N - n : ℕ) : ℝ) ≤ x - (n : ℝ) := by rw [𝔲            hltN.le]; linarith
        calc ((N - n : ℕ) : ℝ) / (2 * x) ≤ (x - (n : ℝ)) / (2 * x) := by gcongr
          _ ≤ (x - (n : ℝ)) / x := by
              have hxn : 0 ≤ x - (n : ℝ) := by linarith
              gcongr
              linarith
          _ ≤ 𝒜        (x / (n : ℝ)) := h1
      have hpow_le : (x / (n : ℝ)) ^ c ≤ 4 := by
        have hy2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
        calc (x / (n : ℝ)) ^ c ≤ 2 ^ c := 𝒽                 (by positivity) hy2 hc0.le
          _ ≤ 2 ^ (2 : ℝ) := 𝒯                                (by norm_num) hc2
          _ = 4 := by norm_num
      have hdn := hdn_bound n hn1 hlt2
      have hNsub_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by exact_mod_cast 𝔟                 hltN
      have hxp : x ^ (ε / 2) * x = x ^ (1 + ε / 2) := by
        rw [𝓣             hx0, 𝓙            , mul_comm]
      calc (n.divisors.card : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |𝒜        (x / (n : ℝ))|))
          ≤ (2 * Cd * x ^ (ε / 2)) * (4 / (π * T * (((N - n : ℕ) : ℝ) / (2 * x)))) := by gcongr
        _ = (16 * Cd * (x ^ (ε / 2) * x) / (π * T)) * (1 / ((N - n : ℕ) : ℝ)) := by
            field_simp [𝒥.ne'          , hT0.ne', hx0.ne', hNsub_pos.ne']; ring
        _ = (16 * Cd * x ^ (1 + ε / 2) / (π * T)) * (1 / ((N - n : ℕ) : ℝ)) := by rw [hxp]
    · rcases h with ⟨⟨_, _⟩, hlt1, hlt2⟩
      have hx_lt_n : x < (n : ℝ) := lt_of_lt_of_le hxN1 (by exact_mod_cast hgtN1.le)
      have hy_lt : x / (n : ℝ) < 1 := (div_lt_one hn0).mpr hx_lt_n
      have hlog_ge : ((n - (N + 1) : ℕ) : ℝ) / (2 * x) ≤ |𝒜        (x / (n : ℝ))| := by
        have hinv : 𝒜        (x / (n : ℝ)) = -𝒜        ((n : ℝ) / x) := by
          rw [𝓰            hx0.ne' hn0.ne', 𝓰            hn0.ne' hx0.ne']; ring
        rw [hinv, abs_neg, abs_of_pos (𝓧            ((one_lt_div hx0).mpr hx_lt_n))]
        have h1 := 𝓿                              (div_pos hn0 hx0)
        rw [inv_div] at h1
        have h2 : 1 - x / (n : ℝ) = ((n : ℝ) - x) / (n : ℝ) := by field_simp [hn0.ne']
        rw [h2] at h1
        have h3 : ((n - (N + 1) : ℕ) : ℝ) ≤ (n : ℝ) - x := by
          rw [𝔲            hgtN1.le]; push_cast; linarith
        calc ((n - (N + 1) : ℕ) : ℝ) / (2 * x) ≤ ((n : ℝ) - x) / (2 * x) := by gcongr
          _ ≤ ((n : ℝ) - x) / (n : ℝ) := by gcongr
          _ ≤ 𝒜        ((n : ℝ) / x) := h1
      have hpow_le : (x / (n : ℝ)) ^ c ≤ 4 := by
        have hy2 : x / (n : ℝ) ≤ 2 := by linarith
        calc (x / (n : ℝ)) ^ c ≤ 2 ^ c := 𝒽                 (by positivity) hy2 hc0.le
          _ ≤ 2 ^ (2 : ℝ) := 𝒯                                (by norm_num) hc2
          _ = 4 := by norm_num
      have hdn := hdn_bound n hn1 hlt2
      have hnsub_pos : (0 : ℝ) < ((n - (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast 𝔟                 hgtN1
      have hxp : x ^ (ε / 2) * x = x ^ (1 + ε / 2) := by
        rw [𝓣             hx0, 𝓙            , mul_comm]
      calc (n.divisors.card : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |𝒜        (x / (n : ℝ))|))
          ≤ (2 * Cd * x ^ (ε / 2)) * (4 / (π * T * (((n - (N + 1) : ℕ) : ℝ) / (2 * x)))) := by gcongr
        _ = (16 * Cd * (x ^ (ε / 2) * x) / (π * T)) * (1 / ((n - (N + 1) : ℕ) : ℝ)) := by
            field_simp [𝒥.ne'          , hT0.ne', hx0.ne', hnsub_pos.ne']; ring
        _ = (16 * Cd * x ^ (1 + ε / 2) / (π * T)) * (1 / ((n - (N + 1) : ℕ) : ℝ)) := by rw [hxp]
    · exfalso; omega
    · positivity
    · positivity
    · positivity
  have hsum1 := 𝔖                 hmid_term
  rw [← 𝕯             ] at hsum1
  have hharm_sum :
      ∑ n ∈ 𝒶          1 (2 * N + 2),
        (if n < N then 1 / ((N - n : ℕ) : ℝ)
         else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) ≤
      2 * (1 + 𝒜        ((2 * N + 2 : ℕ) : ℝ)) := by
    have hsplit_sum :
        ∑ n ∈ 𝒶          1 (2 * N + 2),
          (if n < N then 1 / ((N - n : ℕ) : ℝ)
           else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) ≤
        (∑ n ∈ (𝒶          1 (2 * N + 2)).filter (· < N), (1 : ℝ) / ((N - n : ℕ) : ℝ)) +
        (∑ n ∈ (𝒶          1 (2 * N + 2)).filter (N + 1 < ·), (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ)) := by
      rw [𝔗                , 𝔗                , ← 𝕧                     ]
      refine 𝔖                 fun n _ => ?_
      by_cases h1 : n < N
      · have h2 : ¬ N + 1 < n := by omega
        simp [h1, h2]
      · by_cases h2 : N + 1 < n
        · simp [h1, h2]
        · simp [h1, h2]
    have hleft_le :
        ∑ n ∈ (𝒶          1 (2 * N + 2)).filter (· < N), (1 : ℝ) / ((N - n : ℕ) : ℝ) ≤
        ∑ k ∈ 𝒶          1 (2 * N + 2), (1 : ℝ) / (k : ℝ) := by
      let S := (𝒶          1 (2 * N + 2)).filter (· < N)
      have hinj : 𝔵         (fun n : ℕ => N - n) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [S, 𝔡             , 𝓜                , 𝓅             ] at ha hb
        omega
      have himg : S.image (fun n => N - n) ⊆ 𝒶          1 (2 * N + 2) := by
        intro k hk
        rcases 𝔛.mp                hk with ⟨n, hn, rfl⟩
        simp only [S, 𝓜                , 𝓅             ] at hn ⊢
        omega
      calc ∑ n ∈ S, (1 : ℝ) / ((N - n : ℕ) : ℝ)
          = ∑ k ∈ S.image (fun n => N - n), (1 : ℝ) / (k : ℝ) :=
            (𝔚                (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ 𝒶          1 (2 * N + 2), (1 : ℝ) / (k : ℝ) :=
            𝓱                                     himg (fun _ _ _ => by positivity)
    have hright_le :
        ∑ n ∈ (𝒶          1 (2 * N + 2)).filter (N + 1 < ·), (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ) ≤
        ∑ k ∈ 𝒶          1 (2 * N + 2), (1 : ℝ) / (k : ℝ) := by
      let S := (𝒶          1 (2 * N + 2)).filter (N + 1 < ·)
      have hinj : 𝔵         (fun n : ℕ => n - (N + 1)) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [S, 𝔡             , 𝓜                , 𝓅             ] at ha hb
        omega
      have himg : S.image (fun n => n - (N + 1)) ⊆ 𝒶          1 (2 * N + 2) := by
        intro k hk
        rcases 𝔛.mp                hk with ⟨n, hn, rfl⟩
        simp only [S, 𝓜                , 𝓅             ] at hn ⊢
        omega
      calc ∑ n ∈ S, (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ)
          = ∑ k ∈ S.image (fun n => n - (N + 1)), (1 : ℝ) / (k : ℝ) :=
            (𝔚                (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ 𝒶          1 (2 * N + 2), (1 : ℝ) / (k : ℝ) :=
            𝓱                                     himg (fun _ _ _ => by positivity)
    have hharm := sum_inv_Icc_le (2 * N + 2) (by omega)
    linarith
  have hlog_bound : 1 + 𝒜        ((2 * N + 2 : ℕ) : ℝ) ≤ 4 * (1 + 2 / ε) * x ^ (ε / 2) := by
    have h2N : ((2 * N + 2 : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith
    have hl : 𝒜        ((2 * N + 2 : ℕ) : ℝ) ≤ 𝒜        (4 * x) :=
      𝔃               (by positivity) h2N
    have hlog_rpow : 𝒜        (4 * x) ≤ (2 / ε) * (4 * x) ^ (ε / 2) := by
      have h1 := 𝖇                          (show 0 < (4 * x) ^ (ε / 2) by positivity)
      rw [𝖄             (by positivity)] at h1
      calc 𝒜        (4 * x) = (2 / ε) * (ε / 2 * 𝒜        (4 * x)) := by field_simp [hε.ne']
        _ ≤ (2 / ε) * ((4 * x) ^ (ε / 2) - 1) := by gcongr
        _ ≤ (2 / ε) * (4 * x) ^ (ε / 2) := by gcongr; linarith
    have h4pow : (4 * x) ^ (ε / 2) ≤ 4 * x ^ (ε / 2) := by
      rw [𝓫             (by norm_num) hx0.le]
      have : (4 : ℝ) ^ (ε / 2) ≤ 4 := by
        calc (4 : ℝ) ^ (ε / 2) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              𝒯                                (by norm_num) (by linarith)
          _ = 4 := 𝓙             4
      gcongr
    have hx1 : (1 : ℝ) ≤ x ^ (ε / 2) := 𝓖                (by linarith) (by positivity)
    have hmul : (2 / ε) * (4 * x) ^ (ε / 2) ≤ (2 / ε) * (4 * x ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left h4pow (by positivity)
    calc 1 + 𝒜        ((2 * N + 2 : ℕ) : ℝ)
        ≤ 1 + (2 / ε) * (4 * x ^ (ε / 2)) := by linarith [hl, hlog_rpow, hmul]
      _ ≤ 4 * x ^ (ε / 2) + 4 * (2 / ε) * x ^ (ε / 2) := by nlinarith
      _ = 4 * (1 + 2 / ε) * x ^ (ε / 2) := by ring
  have hpow_comb : x ^ (1 + ε / 2) * x ^ (ε / 2) / x ^ ((3 : ℝ) / 4) = x ^ ((1 : ℝ) / 4 + ε) := by
    rw [← 𝓣             hx0, ← 𝓹             hx0]; congr 1; ring
  have hπT : 4 * x ^ ((3 : ℝ) / 4) ≤ π * T := by
    have : 1 ≤ π := by linarith [𝒳               ]
    nlinarith
  calc ∑ n ∈ 𝒶          1 (2 * N + 2), Bmid n
      ≤ (16 * Cd * x ^ (1 + ε / 2) / (π * T)) * (2 * (1 + 𝒜        ((2 * N + 2 : ℕ) : ℝ))) :=
        hsum1.trans (by gcongr)
    _ ≤ (16 * Cd * x ^ (1 + ε / 2) / (4 * x ^ ((3 : ℝ) / 4))) *
          (2 * (4 * (1 + 2 / ε) * x ^ (ε / 2))) := by gcongr
    _ = 32 * Cd * (1 + 2 / ε) * (x ^ (1 + ε / 2) * x ^ (ε / 2) / x ^ ((3 : ℝ) / 4)) := by ring
    _ = 32 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by rw [hpow_comb]
    _ ≤ 64 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
        have : 0 ≤ Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by positivity
        linarith

/-- Effective Perron formula for `divisorSummatory x` on `Re s = 1 + ε`. -/
lemma perron_divisorSummatory_error {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 4 ≤ x → ∀ T : ℝ, 4 * x ^ ((3 : ℝ) / 4) ≤ T →
      ‖(DirichletDivisorProblem.divisorSummatory x : ℂ) -
        (1 / (2 * (π : ℂ))) *
          (∫ t : ℝ in (-T)..T,
            riemannZeta (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 *
              (x : ℂ) ^ (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) /
              (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      C * x ^ ((1 : ℝ) / 4 + ε) := by
  set c : ℝ := 1 + ε
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc2 : c ≤ 2 := by dsimp [c]; linarith
  obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := ε / 2) (by linarith)
  have hsum_d : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ c) := by
    have hre : 1 < ((c : ℂ)).re := by simpa using hc1
    simpa using (sq_zeta_eq_tsum hre).2
  set Z2 : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ c
  have hZ2_nonneg : 0 ≤ Z2 := tsum_nonneg (fun n => by positivity)
  let C : ℝ := 20 * Cd + Z2 + 64 * Cd * (1 + 2 / ε)
  refine ⟨C, by positivity, fun x hx T hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 4) := 𝓖                (by linarith) (by norm_num)
    linarith
  have hT0 : 0 < T := by linarith
  rw [perron_swap hx0 hc1 hT0]
  let N : ℕ := ⌊x⌋₊
  have hN4 : 4 ≤ N := 𝔱            (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := 𝔐            hx0.le
  have hxN1 : x < (N : ℝ) + 1 := 𝓵                    x
  let ind : ℕ → ℂ := fun n => if 1 ≤ n ∧ n ≤ N then (n.divisors.card : ℂ) else 0
  have hsum_ind : Summable ind := by
    refine summable_of_ne_finset_zero (s := 𝒶          1 N) fun n hn => ?_
    simp only [𝓅             ] at hn
    simp [ind, hn]
  have hD_tsum : (DirichletDivisorProblem.divisorSummatory x : ℂ) = ∑' n : ℕ, ind n := by
    unfold DirichletDivisorProblem.divisorSummatory
    rw [tsum_eq_sum (s := 𝒶          1 N)]
    · push_cast
      refine 𝕦                rfl fun n hn => ?_
      simp only [𝓅             ] at hn
      simp [ind, hn]
    · intro n hn
      simp only [𝓅             ] at hn
      simp [ind, hn]
  have hsum_per : Summable (fun n : ℕ => (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ =>
        (2 * T * x ^ c / c) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)) (hsum_d.mul_left _) fun n => ?_
    cases n with
    | zero => simp
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx0 hkpos
      rw [norm_mul, 𝓃                   ]
      unfold perronInt
      rw [norm_mul, norm_div, norm_one, norm_mul, 𝒱                 ,
          𝒲                      𝒥.le          ]
      have hb : ∀ t ∈ 𝓴        (-T) T,
          ‖(((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
          (x / ((k + 1 : ℕ) : ℝ)) ^ c / c := by
        intro t _
        rw [norm_div, 𝒞                                   hdivpos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
          have := 𝓈                      ((c : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hc0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen, 𝓚             hx0.le hkpos.le] at hi
      have h1 : 1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T)) ≤
          2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c := by
        have hπ1 : (1 : ℝ) ≤ π := by linarith [𝒳               ]
        have h1' : 1 / (2 * π) * (2 * T) ≤ 2 * T := by
          have : 1 / (2 * π) * (2 * T) = T / π := by field_simp [𝒥.ne'          ]
          rw [this]
          have : T / π ≤ T := div_le_self hT0.le hπ1
          linarith
        calc 1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T))
            = (1 / (2 * π) * (2 * T)) * (x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
          _ ≤ (2 * T) * (x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by gcongr
          _ = 2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c := by ring
      calc ((k + 1).divisors.card : ℝ) * (1 / (2 * π) *
              ‖∫ t : ℝ in (-T)..T,
                (((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖)
          ≤ ((k + 1).divisors.card : ℝ) * (1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T))) := by
            gcongr
        _ ≤ ((k + 1).divisors.card : ℝ) * (2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by gcongr
        _ = 2 * T * x ^ c / c * (((k + 1).divisors.card : ℝ) / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  rw [hD_tsum, ← hsum_ind.tsum_sub hsum_per]
  let Bnear : ℕ → ℝ := fun n =>
    if n = N ∨ n = N + 1 then 5 * (n.divisors.card : ℝ) else 0
  let Bmid : ℕ → ℝ := fun n =>
    if (n ≠ N ∧ n ≠ N + 1) ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x then
      (n.divisors.card : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |𝒜        (x / (n : ℝ))|))
    else 0
  let Bfar : ℕ → ℝ := fun n =>
    (2 * x ^ c / (π * T)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)
  have hterm_le : ∀ n : ℕ,
      ‖ind n - (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T‖ ≤
        Bnear n + Bmid n + Bfar n := by
    intro n
    have hBnear_nn : 0 ≤ Bnear n := by dsimp [Bnear]; split_ifs <;> positivity
    have hBmid_nn : 0 ≤ Bmid n := by dsimp [Bmid]; split_ifs <;> positivity
    have hBfar_nn : 0 ≤ Bfar n := by dsimp [Bfar]; positivity
    cases n with
    | zero =>
      have hz : ‖ind 0 - ((0 : ℕ).divisors.card : ℂ) * perronInt (x / ((0 : ℕ) : ℝ)) c T‖ = 0 := by
        simp [ind]
      linarith
    | succ k =>
      set m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hypos : 0 < x / (m : ℝ) := div_pos hx0 hmpos
      by_cases hnear : m = N ∨ m = N + 1
      · have hy1 : 1 / 2 ≤ x / (m : ℝ) := by
          rw [le_div_iff₀ hmpos]
          rcases hnear with hmN | hmN1
          · rw [hmN]; linarith
          · rw [hmN1]; push_cast; linarith
        have hy2 : x / (m : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hmpos]
          rcases hnear with hmN | hmN1
          · rw [hmN]; have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
            linarith
          · rw [hmN1]; push_cast; linarith
        have hp := norm_perronInt_near_one hy1 hy2 hc0 hc2 hT1
        have hle5 : ‖ind m - (m.divisors.card : ℂ) * perronInt (x / (m : ℝ)) c T‖ ≤
            5 * (m.divisors.card : ℝ) := by
          by_cases hleN : m ≤ N
          · have hind : ind m = (m.divisors.card : ℂ) := by
              dsimp [ind]; rw [if_pos ⟨hm1, hleN⟩]
            rw [hind]
            have htri := norm_sub_le (m.divisors.card : ℂ)
              ((m.divisors.card : ℂ) * perronInt (x / (m : ℝ)) c T)
            rw [norm_mul, 𝓃                   ] at htri
            have hmul := mul_le_mul_of_nonneg_left hp (𝓑               m.divisors.card)
            linarith
          · have hind : ind m = 0 := by
              dsimp [ind]; rw [if_neg (fun h => hleN h.2)]
            rw [hind, zero_sub, norm_neg, norm_mul, 𝓃                   ]
            have hmul := mul_le_mul_of_nonneg_left hp (𝓑               m.divisors.card)
            linarith
        have hBn : Bnear m = 5 * (m.divisors.card : ℝ) := by simp [Bnear, hnear]
        linarith
      · push Not at hnear
        have hbase : ‖ind m - (m.divisors.card : ℂ) * perronInt (x / (m : ℝ)) c T‖ ≤
            (m.divisors.card : ℝ) * ((x / (m : ℝ)) ^ c / (π * T * |𝒜        (x / (m : ℝ))|)) := by
          by_cases hleN : m ≤ N
          · have hlt : m < N := lt_of_le_of_ne hleN hnear.1
            have hm_lt_x : (m : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hlt) hNx
            have hy_gt : 1 < x / (m : ℝ) := (one_lt_div hmpos).mpr hm_lt_x
            have hind : ind m = (m.divisors.card : ℂ) := by
              dsimp [ind]; rw [if_pos ⟨hm1, hleN⟩]
            rw [hind]
            have hfac : (m.divisors.card : ℂ) - (m.divisors.card : ℂ) * perronInt (x / (m : ℝ)) c T =
                -((m.divisors.card : ℂ) * (perronInt (x / (m : ℝ)) c T - 1)) := by ring
            rw [hfac, norm_neg, norm_mul, 𝓃                   , abs_of_pos (𝓧            hy_gt)]
            exact mul_le_mul_of_nonneg_left (norm_perronInt_gt_one_sub_one hy_gt hc0 hT0) (𝓑               _)
          · have hgt : N + 1 < m := by omega
            have hx_lt_m : x < (m : ℝ) := lt_of_lt_of_le hxN1 (by exact_mod_cast hgt.le)
            have hy_lt : x / (m : ℝ) < 1 := (div_lt_one hmpos).mpr hx_lt_m
            have hind : ind m = 0 := by
              dsimp [ind]; rw [if_neg (fun h => hleN h.2)]
            rw [hind, zero_sub, norm_neg, norm_mul, 𝓃                   ]
            exact mul_le_mul_of_nonneg_left (norm_perronInt_lt_one hypos hy_lt hc0 hT0) (𝓑               _)
        by_cases hmid : x / 2 < (m : ℝ) ∧ (m : ℝ) < 2 * x
        · have hBm : Bmid m = (m.divisors.card : ℝ) *
              ((x / (m : ℝ)) ^ c / (π * T * |𝒜        (x / (m : ℝ))|)) := by
            simp [Bmid, hnear, hmid]
          linarith
        · have hlog2 : (1 : ℝ) / 2 ≤ 𝒜        2 := by
            have := 𝖃                 ; linarith
          have hlog_ge : (1 : ℝ) / 2 ≤ |𝒜        (x / (m : ℝ))| := by
            rcases not_and_or.mp hmid with hle | hge
            · push Not at hle
              have hy2 : 2 ≤ x / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by linarith)
              have hl : 𝒜        2 ≤ 𝒜        (x / (m : ℝ)) := 𝔃               (by norm_num) hy2
              rw [abs_of_pos (by linarith)]
              linarith
            · push Not at hge
              have hy2 : 2 ≤ (m : ℝ) / x := (le_div_iff₀ hx0).mpr (by linarith)
              have hl : 𝒜        2 ≤ 𝒜        ((m : ℝ) / x) := 𝔃               (by norm_num) hy2
              have hinv : 𝒜        (x / (m : ℝ)) = -𝒜        ((m : ℝ) / x) := by
                rw [𝓰            hx0.ne' hmpos.ne', 𝓰            hmpos.ne' hx0.ne']; ring
              rw [hinv, abs_neg, abs_of_pos (by linarith)]
              linarith
          have hfar_le :
              (m.divisors.card : ℝ) * ((x / (m : ℝ)) ^ c / (π * T * |𝒜        (x / (m : ℝ))|)) ≤
              Bfar m := by
            dsimp only [Bfar]
            rw [𝓚             hx0.le hmpos.le]
            calc (m.divisors.card : ℝ) * (x ^ c / (m : ℝ) ^ c / (π * T * |𝒜        (x / (m : ℝ))|))
                ≤ (m.divisors.card : ℝ) * (x ^ c / (m : ℝ) ^ c / (π * T * (1 / 2))) := by gcongr
              _ = 2 * x ^ c / (π * T) * ((m.divisors.card : ℝ) / (m : ℝ) ^ c) := by ring
          linarith
  have hsum_Bnear : Summable Bnear := by
    refine summable_of_ne_finset_zero (s := {N, N + 1}) fun n hn => ?_
    simp only [𝔘                , 𝔍                   ] at hn
    simp [Bnear, hn]
  have hsum_Bmid : Summable Bmid := by
    refine summable_of_ne_finset_zero (s := 𝒶          1 (2 * N + 2)) fun n hn => ?_
    simp only [𝓅             ] at hn
    dsimp only [Bmid]
    split_ifs with h
    · exfalso
      rcases h with ⟨_, hlt1, hlt2⟩
      have h1 : 1 ≤ n := 𝔞                  (by intro h0; rw [h0, 𝔰            ] at hlt1; linarith)
      have h2 : n ≤ 2 * N + 2 := by
        have : (n : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact (𝔴.mp           this).le
      exact hn ⟨h1, h2⟩
    · rfl
  have hsum_Bfar : Summable Bfar := hsum_d.mul_left _
  have hsum_B : Summable (fun n => Bnear n + Bmid n + Bfar n) :=
    (hsum_Bnear.add hsum_Bmid).add hsum_Bfar
  have hsum_norm : Summable (fun n => ‖ind n - (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T‖) :=
    hsum_B.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have hmain : ‖∑' n : ℕ, (ind n - (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T)‖ ≤
      (∑' n, Bnear n) + (∑' n, Bmid n) + (∑' n, Bfar n) := by
    have h1 := (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_B)
    rwa [(hsum_Bnear.add hsum_Bmid).tsum_add hsum_Bfar, hsum_Bnear.tsum_add hsum_Bmid] at h1
  have hbound_near : ∑' n, Bnear n ≤ 20 * Cd * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [tsum_eq_sum (s := {N, N + 1})]
    · rw [𝕥               (by omega : N ≠ N + 1)]
      simp only [Bnear, true_or, or_true, ↓reduceIte]
      have hN1 : (N : ℝ) ≤ 2 * x := by linarith
      have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
      have hdN := hCd N (by omega)
      have hdN1 := hCd (N + 1) (by omega)
      have hpow_le : (2 * x) ^ (ε / 2) ≤ 2 * x ^ ((1 : ℝ) / 4 + ε) := by
        rw [𝓫             (by norm_num) hx0.le]
        have h2e : (2 : ℝ) ^ (ε / 2) ≤ 2 := by
          calc (2 : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                𝒯                                (by norm_num) (by linarith)
            _ = 2 := 𝓙             2
        have hxe : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
          𝒯                                (by linarith) (by linarith)
        gcongr
      have h1 : (N.divisors.card : ℝ) ≤ Cd * (2 * x) ^ (ε / 2) := hdN.trans (by gcongr)
      have h2 : ((N + 1).divisors.card : ℝ) ≤ Cd * (2 * x) ^ (ε / 2) := hdN1.trans (by gcongr)
      nlinarith
    · intro n hn
      simp only [𝔘                , 𝔍                   ] at hn
      simp [Bnear, hn]
  have hbound_far : ∑' n, Bfar n ≤ Z2 * x ^ ((1 : ℝ) / 4 + ε) := by
    dsimp only [Bfar]
    rw [tsum_mul_left]
    have hpow : x ^ c / x ^ ((3 : ℝ) / 4) = x ^ ((1 : ℝ) / 4 + ε) := by
      rw [← 𝓹             hx0]; congr 1; dsimp [c]; ring
    have hfrac : 2 * x ^ c / (π * T) ≤ x ^ ((1 : ℝ) / 4 + ε) := by
      have hπT : 2 * x ^ ((3 : ℝ) / 4) ≤ π * T := by
        have := 𝒳               
        have hxp : 0 ≤ x ^ ((3 : ℝ) / 4) := by positivity
        nlinarith
      calc 2 * x ^ c / (π * T)
          ≤ 2 * x ^ c / (2 * x ^ ((3 : ℝ) / 4)) := by gcongr
        _ = x ^ c / x ^ ((3 : ℝ) / 4) := by ring
        _ = x ^ ((1 : ℝ) / 4 + ε) := hpow
    calc 2 * x ^ c / (π * T) * Z2 ≤ x ^ ((1 : ℝ) / 4 + ε) * Z2 := by gcongr
      _ = Z2 * x ^ ((1 : ℝ) / 4 + ε) := mul_comm _ _
  have hbound_mid : ∑' n, Bmid n ≤ 64 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [tsum_eq_sum (s := 𝒶          1 (2 * N + 2))]
    · exact perron_mid_sum_bound hε hε8 hCd_pos hCd hx hT
    · intro n hn
      simp only [𝓅             ] at hn
      dsimp only [Bmid]
      split_ifs with h
      · exfalso
        rcases h with ⟨_, hlt1, hlt2⟩
        have h1 : 1 ≤ n := 𝔞                  (by intro h0; rw [h0, 𝔰            ] at hlt1; linarith)
        have h2 : n ≤ 2 * N + 2 := by
          have : (n : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact (𝔴.mp           this).le
        exact hn ⟨h1, h2⟩
      · rfl
  calc ‖∑' n : ℕ, (ind n - (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T)‖
      ≤ (∑' n, Bnear n) + (∑' n, Bmid n) + (∑' n, Bfar n) := hmain
    _ ≤ 20 * Cd * x ^ ((1 : ℝ) / 4 + ε) + 64 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) +
        Z2 * x ^ ((1 : ℝ) / 4 + ε) := by linarith [hbound_near, hbound_mid, hbound_far]
    _ = C * x ^ ((1 : ℝ) / 4 + ε) := by dsimp [C]; ring

/- ========================================================================== -/
/- Section 4: Strip bounds and Phragmén-Lindelöf convexity bound for `ζ`      -/
/- ========================================================================== -/

/-- `completedRiemannZeta₀` is uniformly bounded on the vertical strip `-1 ≤ Re s ≤ 2`. -/
lemma norm_completedRiemannZeta₀_strip :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖completedRiemannZeta₀ s‖ ≤ M₀ := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin ((-1 / 2 : ℝ) : ℂ)).1
  have hB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((1 : ℝ) : ℂ) - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin ((1 : ℝ) : ℂ)).1
  let dom : ℝ → ℝ := fun t =>
    ‖(t : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) • P.f_modif t‖ +
      ‖(t : ℂ) ^ (((1 : ℝ) : ℂ) - 1) • P.f_modif t‖
  have hdom_int : IntegrableOn dom (Ioi 0) := hA.norm.add hB.norm
  let M₀ : ℝ := (∫ t in Ioi (0 : ℝ), dom t) / 2 + 1
  have hdom_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), dom t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => by dsimp [dom]; positivity
  refine ⟨M₀, by dsimp [M₀]; linarith, fun s hs1 hs2 => ?_⟩
  have heq : completedRiemannZeta₀ s = P.Λ₀ (s / 2) / 2 := rfl
  rw [heq, norm_div, 𝒱                 ]
  have hre1 : -1 / 2 ≤ (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp
    linarith
  have hre2 : (s / 2).re ≤ 1 := by
    have : (s / 2).re = s.re / 2 := by simp
    linarith
  have hle_pt : ∀ t ∈ Ioi (0 : ℝ),
      ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤ dom t := by
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only [dom]
    rw [norm_smul, norm_smul, norm_smul,
        𝒞                                   ht0,
        𝒞                                   ht0,
        𝒞                                   ht0]
    simp only [sub_re, one_re, ofReal_re]
    have hpow : t ^ ((s / 2).re - 1) ≤ t ^ ((-1 / 2 : ℝ) - 1) + t ^ ((1 : ℝ) - 1) := by
      rcases le_total t 1 with ht1 | ht1
      · exact le_add_of_le_of_nonneg
          (𝓾                                ht0 ht1 (by linarith)) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (𝒯                                ht1 (by linarith))
    calc t ^ ((s / 2).re - 1) * ‖P.f_modif t‖
        ≤ (t ^ ((-1 / 2 : ℝ) - 1) + t ^ ((1 : ℝ) - 1)) * ‖P.f_modif t‖ := by gcongr
      _ = t ^ ((-1 / 2 : ℝ) - 1) * ‖P.f_modif t‖ + t ^ ((1 : ℝ) - 1) * ‖P.f_modif t‖ := by ring
  have hΛ : ‖P.Λ₀ (s / 2)‖ ≤ ∫ t in Ioi (0 : ℝ), dom t := by
    change ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤ _
    refine norm_integral_le_of_norm_le hdom_int ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle_pt)
  dsimp only [M₀]
  linarith

/-- Uniform bound on `‖Gamma z‖` in the strip `1 / 4 ≤ Re z ≤ 2`. -/
lemma norm_Gamma_strip {z : ℂ} (hz1 : 1 / 4 ≤ z.re) (hz2 : z.re ≤ 2) :
    ‖𝒦             z‖ ≤ 𝒸          (1 / 4) + 𝒸          2 := by
  have hz0 : 0 < z.re := by linarith
  rw [𝕢                         hz0, 𝕤                    ]
  have hA := 𝔁                             (s := 1 / 4) (by norm_num)
  have hB := 𝔁                             (s := 2) (by norm_num)
  have hdom : IntegrableOn (fun t : ℝ => 𝒢        (-t) * t ^ ((1 : ℝ) / 4 - 1) +
      𝒢        (-t) * t ^ ((2 : ℝ) - 1)) (Ioi 0) := hA.add hB
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      ‖(𝒢        (-t) : ℂ) * (t : ℂ) ^ (z - 1)‖ ≤
        𝒢        (-t) * t ^ ((1 : ℝ) / 4 - 1) + 𝒢        (-t) * t ^ ((2 : ℝ) - 1) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [norm_mul, 𝒲                      (𝓨            _).le,
        𝒞                                   ht0]
    simp only [sub_re, one_re]
    have hpow : t ^ (z.re - 1) ≤ t ^ ((1 : ℝ) / 4 - 1) + t ^ ((2 : ℝ) - 1) := by
      rcases le_total t 1 with ht1 | ht1
      · exact le_add_of_le_of_nonneg
          (𝓾                                ht0 ht1 (by linarith)) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (𝒯                                ht1 (by linarith))
    calc 𝒢        (-t) * t ^ (z.re - 1)
        ≤ 𝒢        (-t) * (t ^ ((1 : ℝ) / 4 - 1) + t ^ ((2 : ℝ) - 1)) := by gcongr
      _ = 𝒢        (-t) * t ^ ((1 : ℝ) / 4 - 1) + 𝒢        (-t) * t ^ ((2 : ℝ) - 1) := by ring
  have hint := norm_integral_le_of_norm_le hdom
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle))
  rw [integral_add hA hB, ← 𝔊                      (by norm_num),
      ← 𝔊                      (by norm_num)] at hint
  exact hint

lemma norm_cos_le_exp_im (w : ℂ) : ‖𝓂           w‖ ≤ 𝒢        |w.im| := by
  rw [𝓂          , norm_div, 𝒱                 ]
  have h1 : ‖𝒷           (w * I)‖ ≤ 𝒢        |w.im| := by
    rw [𝓪               ]; simp [neg_le_abs]
  have h2 : ‖𝒷           (-w * I)‖ ≤ 𝒢        |w.im| := by
    rw [𝓪               ]; simp [le_abs_self]
  have htri := norm_add_le (𝒷           (w * I)) (𝒷           (-w * I))
  linarith

lemma norm_sin_le_exp_im (w : ℂ) : ‖𝓒           w‖ ≤ 𝒢        |w.im| := by
  have h : 𝓒           w = 𝓂           (w - (π / 2 : ℝ)) := by
    simpa [𝔒                 , 𝓓                   ] using (𝕘                          w).symm
  rw [h]
  have him : (w - ((π / 2 : ℝ) : ℂ)).im = w.im := by simp
  simpa [him] using norm_cos_le_exp_im (w - ((π / 2 : ℝ) : ℂ))

/-- Crude exponential bound on `riemannZeta₁` on the strip `-1 / 4 ≤ Re s ≤ 3 / 2`. -/
lemma norm_riemannZeta₁_strip_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 4 ≤ s.re → s.re ≤ 3 / 2 →
      ‖riemannZeta₁ s‖ ≤ C * (1 + |s.im|) ^ 2 * 𝒢        (π * |s.im| / 2) := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := norm_completedRiemannZeta₀_strip
  let MΓ : ℝ := 𝒸          (1 / 4) + 𝒸          2
  have hMΓ_pos : 0 < MΓ := by
    dsimp [MΓ]
    have h1 := 𝒾                     (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 := 𝒾                     (show (0 : ℝ) < 2 by norm_num)
    linarith
  -- Compact box `[-1/4, 3/2] × [-1, 1]`
  have hbox_cpt : IsCompact (Icc ((-1 : ℝ) / 4) (3 / 2) ×ℂ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨Mbox, hMbox⟩ := hbox_cpt.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  let Mbox' : ℝ := max Mbox 0
  let Cfar : ℝ := (9 * M₀ + 1) * MΓ * π ^ ((3 : ℝ) / 4)
  let C : ℝ := max Mbox' Cfar + 1
  refine ⟨C, by dsimp [C, Mbox', Cfar]; positivity, fun s hs1 hs2 => ?_⟩
  by_cases him : |s.im| ≤ 1
  · have hmem : s ∈ Icc ((-1 : ℝ) / 4) (3 / 2) ×ℂ Icc (-1 : ℝ) 1 :=
      ⟨⟨hs1, hs2⟩, abs_le.mp him⟩
    have hb := hMbox s hmem
    have h1 : (1 : ℝ) ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
    have h2 : (1 : ℝ) ≤ 𝒢        (π * |s.im| / 2) := 𝔧               (by positivity)
    have hCM : Mbox ≤ C := by dsimp [C, Mbox']; linarith [le_max_left Mbox' Cfar, le_max_left Mbox 0]
    have hC0 : 0 ≤ C := by dsimp [C, Mbox', Cfar]; positivity
    calc ‖riemannZeta₁ s‖ ≤ Mbox := hb
      _ ≤ C := hCM
      _ = C * 1 * 1 := by ring
      _ ≤ C * (1 + |s.im|) ^ 2 * 𝒢        (π * |s.im| / 2) := by gcongr
  · push Not at him
    have him0 : s.im ≠ 0 := fun h => by rw [h, abs_zero] at him; linarith
    have hs_ne1 : s ≠ 1 := fun h => him0 (by simp [h])
    have hs_ne0 : s ≠ 0 := fun h => him0 (by simp [h])
    have h1_sub : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
    have hζ1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      have h := riemannZeta_eq_inv_sub_mul hs_ne1
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hζ1, riemannZeta_eq_mul_completedRiemannZeta₀]
    have hnum_eq :
        (s - 1) * (s * completedRiemannZeta₀ s - 1 - s / (1 - s)) =
        (s - 1) * s * completedRiemannZeta₀ s + 1 := by
      field_simp [h1_sub]
      ring
    rw [mul_div_assoc', hnum_eq]
    -- Use reflection formula for `(Gamma (s / 2 + 1))⁻¹`
    have hrefl : 𝒦             (s / 2 + 1) * 𝒦             (1 - s / 2) =
        (s / 2) * ((π : ℂ) / 𝓒           ((π : ℂ) * (s / 2))) := by
      have hs2 : s / 2 ≠ 0 := div_ne_zero hs_ne0 two_ne_zero
      rw [𝓯                     _ hs2, mul_assoc, 𝓼                              ]
    have hΓne : 𝒦             (s / 2 + 1) ≠ 0 :=
      𝕡                               (by simp; linarith)
    have hsin_ne : 𝓒           ((π : ℂ) * (s / 2)) ≠ 0 := by
      intro hsin
      rw [𝕁                      ] at hsin
      rcases hsin with ⟨k, hk⟩
      have himk := congrArg 𝒻          hk
      simp only [mul_im, ofReal_re, ofReal_im, div_ofNat_im, div_ofNat_re, zero_mul, add_zero,
        intCast_im, mul_zero] at himk
      have : s.im = 0 := by nlinarith [𝒥          ]
      exact him0 this
    have hinvΓ : (𝒦             (s / 2 + 1))⁻¹ =
        𝒦             (1 - s / 2) * 𝓒           ((π : ℂ) * (s / 2)) / ((π : ℂ) * (s / 2)) := by
      have hπne : (π : ℂ) ≠ 0 := by exact_mod_cast 𝒥.ne'          
      have hs2ne : s / 2 ≠ 0 := div_ne_zero hs_ne0 two_ne_zero
      apply mul_left_cancel₀ hΓne
      rw [mul_inv_cancel₀ hΓne, ← mul_div_assoc, ← mul_assoc, hrefl]
      have hsin_ne' : 𝓒           (s * (π : ℂ) / 2) ≠ 0 := by
        have heq : s * (π : ℂ) / 2 = (π : ℂ) * (s / 2) := by ring
        rw [heq]; exact hsin_ne
      field_simp [hπne, hs2ne, hsin_ne, hsin_ne']
    rw [div_eq_mul_inv, mul_inv, mul_inv, hinvΓ]
    -- Bound each factor
    have hnum_le : ‖(s - 1) * s * completedRiemannZeta₀ s + 1‖ ≤ (9 * M₀ + 1) * (1 + |s.im|) ^ 2 := by
      have hs_norm : ‖s‖ ≤ 2 + |s.im| := by
        have h1 := 𝓸                                 s
        have h2 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hs1_norm : ‖s - 1‖ ≤ 2 + |s.im| := by
        have h1 := 𝓸                                 (s - 1)
        have h2 : |(s - 1).re| ≤ 2 := by
          simp only [sub_re, one_re]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have h3 : |(s - 1).im| = |s.im| := by simp
        linarith
      have h2t : 2 + |s.im| ≤ 3 * (1 + |s.im|) := by linarith [abs_nonneg s.im]
      have hΛ : ‖completedRiemannZeta₀ s‖ ≤ M₀ := hM₀ s (by linarith) (by linarith)
      have hsq : (1 : ℝ) ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
      calc ‖(s - 1) * s * completedRiemannZeta₀ s + 1‖
          ≤ ‖(s - 1) * s * completedRiemannZeta₀ s‖ + 1 :=
            (norm_add_le _ (1 : ℂ)).trans_eq (by rw [norm_one])
        _ = ‖s - 1‖ * ‖s‖ * ‖completedRiemannZeta₀ s‖ + 1 := by rw [norm_mul, norm_mul]
        _ ≤ (3 * (1 + |s.im|)) * (3 * (1 + |s.im|)) * M₀ + 1 * (1 + |s.im|) ^ 2 := by
            gcongr
            · linarith
            · linarith
            · linarith
        _ = (9 * M₀ + 1) * (1 + |s.im|) ^ 2 := by ring
    have hΓ_le : ‖𝒦             (1 - s / 2)‖ ≤ MΓ := by
      refine norm_Gamma_strip ?_ ?_
      · simp only [sub_re, one_re, div_ofNat_re]; linarith
      · simp only [sub_re, one_re, div_ofNat_re]; linarith
    have hsin_le : ‖𝓒           ((π : ℂ) * (s / 2))‖ ≤ 𝒢        (π * |s.im| / 2) := by
      have him' : ((π : ℂ) * (s / 2)).im = π * s.im / 2 := by simp; ring
      have habs : |π * s.im / 2| = π * |s.im| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos 𝒥          , abs_two]
      simpa [him', habs] using norm_sin_le_exp_im ((π : ℂ) * (s / 2))
    have hden_ge : 1 ≤ ‖(π : ℂ) * (s / 2)‖ := by
      rw [norm_mul, norm_div, 𝒲                      𝒥.le          , 𝒱                 ]
      have hsn : 1 ≤ ‖s‖ := (le_of_lt him).trans (𝓎                      s)
      have hπ2 : (2 : ℝ) ≤ π := 𝕵             
      calc (1 : ℝ) ≤ π / 2 * 1 := by linarith
        _ ≤ π / 2 * ‖s‖ := by gcongr
        _ = π * (‖s‖ / 2) := by ring
    have hπpow_le : ‖((π : ℂ) ^ (-s / 2))⁻¹‖ ≤ π ^ ((3 : ℝ) / 4) := by
      rw [norm_inv, 𝒞                                   𝒥          , ← 𝓺             𝒥.le          ]
      have hre : -(-s / 2).re ≤ 3 / 4 := by
        have : (-s / 2).re = -s.re / 2 := by simp
        linarith
      exact 𝒯                                (by linarith [𝒳               ]) hre
    have hinv2 : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by rw [norm_inv, 𝒱                 ]; norm_num
    have hCfar_le : Cfar ≤ C := by dsimp [C]; linarith [le_max_right Mbox' Cfar]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul]
    calc ‖(s - 1) * s * completedRiemannZeta₀ s + 1‖ *
          (‖(2 : ℂ)⁻¹‖ * ‖((π : ℂ) ^ (-s / 2))⁻¹‖ *
            (‖𝒦             (1 - s / 2)‖ * ‖𝓒           ((π : ℂ) * (s / 2))‖ / ‖(π : ℂ) * (s / 2)‖))
        ≤ ((9 * M₀ + 1) * (1 + |s.im|) ^ 2) *
          (1 * π ^ ((3 : ℝ) / 4) * (MΓ * 𝒢        (π * |s.im| / 2) / 1)) := by
            gcongr
      _ = Cfar * (1 + |s.im|) ^ 2 * 𝒢        (π * |s.im| / 2) := by dsimp [Cfar]; ring
      _ ≤ C * (1 + |s.im|) ^ 2 * 𝒢        (π * |s.im| / 2) := by gcongr

/-- Reusable Phragmén-Lindelöf interpolation on a vertical strip `a ≤ Re z ≤ b` with exponential
interior growth and power-law bounds on the two vertical edges. -/
lemma phragmen_lindelof_power_strip {f : ℂ → ℂ} {a b α β M_a M_b C_in A_in : ℝ}
    (hab : a < b) (hMa : 0 ≤ M_a) (hMb : 0 ≤ M_b) (hCin : 0 ≤ C_in) (hAin : 0 ≤ A_in)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf : DiffContOnCl ℂ f (𝒬          ⁻¹' Ioo a b))
    (hin : ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖f z‖ ≤ C_in * (1 + |z.im|) ^ 2 * 𝒢        (A_in * |z.im|))
    (hed_a : ∀ t : ℝ, ‖f ((a : ℂ) + (t : ℂ) * I)‖ ≤ M_a * (1 + |t|) ^ α)
    (hed_b : ∀ t : ℝ, ‖f ((b : ℂ) + (t : ℂ) * I)‖ ≤ M_b * (1 + |t|) ^ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ T : ℝ, 2 ≤ T →
      ‖f ((σ : ℂ) + (T : ℂ) * I)‖ ≤
        K * T ^ (α * (b - σ) / (b - a) + β * (σ - a) / (b - a)) := by
  let Ka : ℝ := M_a * 𝒢        (a ^ 2 + α ^ 2 / 4) * (2 : ℝ) ^ α
  let Kb : ℝ := M_b * 𝒢        (b ^ 2 + β ^ 2 / 4) * (2 : ℝ) ^ β
  let K : ℝ := max Ka Kb + 1
  have hKpos : 0 < K := by dsimp [K, Ka, Kb]; positivity
  refine ⟨K, hKpos, fun σ hσa hσb T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  let L : ℂ → ℂ := fun s =>
    (α : ℂ) * ((b : ℂ) - s) / ((b - a : ℝ) : ℂ) +
      (β : ℂ) * (s - (a : ℂ)) / ((b - a : ℝ) : ℂ)
  have hLre : ∀ z : ℂ, (L z).re = α * (b - z.re) / (b - a) + β * (z.re - a) / (b - a) := by
    intro z
    dsimp only [L]
    have h1 : (((α : ℂ) * ((b : ℂ) - z)) / ((b - a : ℝ) : ℂ)).re = α * (b - z.re) / (b - a) := by
      rw [div_ofReal_re]; simp
    have h2 : (((β : ℂ) * (z - (a : ℂ))) / ((b - a : ℝ) : ℂ)).re = β * (z.re - a) / (b - a) := by
      rw [div_ofReal_re]; simp
    rw [add_re, h1, h2]
  let g : ℂ → ℂ := fun s =>
    f s * 𝒷           ((s - (T : ℂ) * I) ^ 2) * (T : ℂ) ^ (-L s)
  have hg_diff : DiffContOnCl ℂ g (𝒬          ⁻¹' Ioo a b) := by
    have h1 : Differentiable ℂ (fun s : ℂ => 𝒷           ((s - (T : ℂ) * I) ^ 2)) := by fun_prop
    have hLdiff : Differentiable ℂ L := by
      dsimp only [L]
      fun_prop
    have h2 : Differentiable ℂ (fun s : ℂ => (T : ℂ) ^ (-L s)) := fun s =>
      ((hLdiff s).hasDerivAt.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hT0.ne'))).differentiableAt
    exact ⟨(hf.1.mul h1.differentiableOn).mul h2.differentiableOn,
      (hf.2.mul h1.continuous.continuousOn).mul h2.continuous.continuousOn⟩
  -- Helper: `‖cexp ((z - T * I)^2)‖ = exp (z.re ^ 2 - (z.im - T) ^ 2)`
  have hnorm_gauss : ∀ z : ℂ,
      ‖𝒷           ((z - (T : ℂ) * I) ^ 2)‖ = 𝒢        (z.re ^ 2 - (z.im - T) ^ 2) := by
    intro z
    rw [𝓪               ]
    congr 1
    simp [sq, 𝕌             ]
  -- Helper: `‖(T : ℂ) ^ (-L z)‖ = T ^ (-(L z).re)`
  have hnorm_T : ∀ z : ℂ, ‖(T : ℂ) ^ (-L z)‖ = T ^ (-(L z).re) := by
    intro z
    rw [𝒞                                   hT0, neg_re]
  -- Helper: edge bound `((1 + |t|) / T) ^ γ * exp (-(t - T)^2) ≤ 2 ^ γ * exp (γ^2 / 4)`
  have hedge_aux : ∀ γ : ℝ, 0 ≤ γ → ∀ t : ℝ,
      ((1 + |t|) / T) ^ γ * 𝒢        (-(t - T) ^ 2) ≤ (2 : ℝ) ^ γ * 𝒢        (γ ^ 2 / 4) := by
    intro γ hγ t
    have h1 : (1 + |t|) / T ≤ 2 * 𝒢        |t - T| := by
      have htri : |t| ≤ |t - T| + T := by
        have := abs_add_le (t - T) T
        simpa [sub_add_cancel, abs_of_pos hT0] using this
      have hq : (1 + |t|) / T ≤ 2 * (1 + |t - T|) := by
        rw [div_le_iff₀ hT0]
        nlinarith [abs_nonneg (t - T)]
      have hexp : 1 + |t - T| ≤ 𝒢        |t - T| := by linarith [𝓦                   |t - T|]
      linarith
    have hpow : ((1 + |t|) / T) ^ γ ≤ (2 : ℝ) ^ γ * 𝒢        (γ * |t - T|) := by
      calc ((1 + |t|) / T) ^ γ
          ≤ (2 * 𝒢        |t - T|) ^ γ := 𝒽                 (by positivity) h1 hγ
        _ = (2 : ℝ) ^ γ * (𝒢        |t - T|) ^ γ := 𝓫             (by norm_num) (𝓨            _).le
        _ = (2 : ℝ) ^ γ * 𝒢        (γ * |t - T|) := by
            rw [← 𝖏           ]; congr 2; ring
    have hcsq : γ * |t - T| - (t - T) ^ 2 ≤ γ ^ 2 / 4 := by
      have hsq : (|t - T| - γ / 2) ^ 2 ≥ 0 := sq_nonneg _
      have habs : |t - T| ^ 2 = (t - T) ^ 2 := sq_abs (t - T)
      nlinarith
    calc ((1 + |t|) / T) ^ γ * 𝒢        (-(t - T) ^ 2)
        ≤ ((2 : ℝ) ^ γ * 𝒢        (γ * |t - T|)) * 𝒢        (-(t - T) ^ 2) := by gcongr
      _ = (2 : ℝ) ^ γ * 𝒢        (γ * |t - T| - (t - T) ^ 2) := by
          rw [mul_assoc, ← 𝓊           , ← sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ γ * 𝒢        (γ ^ 2 / 4) := by gcongr
  -- Growth bound inside strip: `g` is uniformly bounded on `re ⁻¹' Ioo a b`!
  have hgrowth : ∃ c < π / (b - a), ∃ B : ℝ,
      g =O[comap (_root_.abs ∘ 𝒻         ) atTop ⊓ 𝓟 (𝒬          ⁻¹' Ioo a b)]
        fun z => 𝒢        (B * 𝒢        (c * |z.im|)) := by
    refine ⟨0, div_pos 𝒥           hba, 0, ?_⟩
    let M_in : ℝ :=
      C_in * 𝒢        (max (a ^ 2) (b ^ 2) + (A_in + 2) * T + (A_in + 2) ^ 2 / 4)
    rw [Asymptotics.isBigO_iff]
    refine ⟨M_in, ?_⟩
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun z hz => ?_
    have hza : a ≤ z.re := hz.1.le
    have hzb : z.re ≤ b := hz.2.le
    simp only [zero_mul, 𝖌            , 𝓁               , abs_one, mul_one]
    have hLnn : 0 ≤ (L z).re := by
      rw [hLre]
      have h1 : 0 ≤ α * (b - z.re) / (b - a) := div_nonneg (mul_nonneg hα (by linarith)) hba.le
      have h2 : 0 ≤ β * (z.re - a) / (b - a) := div_nonneg (mul_nonneg hβ (by linarith)) hba.le
      linarith
    have hTle1 : ‖(T : ℂ) ^ (-L z)‖ ≤ 1 := by
      rw [hnorm_T]
      exact 𝓉                                    (by linarith) (by linarith)
    have hre2 : z.re ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
      rcases le_total 0 z.re with h0 | h0
      · have : z.re ^ 2 ≤ b ^ 2 := by nlinarith
        exact this.trans (le_max_right _ _)
      · have : z.re ^ 2 ≤ a ^ 2 := by nlinarith
        exact this.trans (le_max_left _ _)
    have h1t : (1 + |z.im|) ^ 2 ≤ 𝒢        (2 * |z.im|) := by
      have h1 : 1 + |z.im| ≤ 𝒢        |z.im| := by linarith [𝓦                   |z.im|]
      calc (1 + |z.im|) ^ 2 ≤ (𝒢        |z.im|) ^ 2 := by gcongr
        _ = 𝒢        (2 * |z.im|) := by rw [← 𝖎               ]; push_cast; rfl
    have hexp_le :
        2 * |z.im| + A_in * |z.im| + (z.re ^ 2 - (z.im - T) ^ 2) ≤
          max (a ^ 2) (b ^ 2) + (A_in + 2) * T + (A_in + 2) ^ 2 / 4 := by
      have htri : |z.im| ≤ |z.im - T| + T := by
        have := abs_add_le (z.im - T) T
        simpa [sub_add_cancel, abs_of_pos hT0] using this
      have hsq : (|z.im - T| - (A_in + 2) / 2) ^ 2 ≥ 0 := sq_nonneg _
      have habs : |z.im - T| ^ 2 = (z.im - T) ^ 2 := sq_abs (z.im - T)
      nlinarith
    rw [norm_mul, norm_mul, hnorm_gauss]
    calc ‖f z‖ * 𝒢        (z.re ^ 2 - (z.im - T) ^ 2) * ‖(T : ℂ) ^ (-L z)‖
        ≤ (C_in * (1 + |z.im|) ^ 2 * 𝒢        (A_in * |z.im|)) *
            𝒢        (z.re ^ 2 - (z.im - T) ^ 2) * 1 := by
              gcongr
              exact hin z hza hzb
      _ ≤ C_in * 𝒢        (2 * |z.im|) * 𝒢        (A_in * |z.im|) *
            𝒢        (z.re ^ 2 - (z.im - T) ^ 2) := by
              rw [mul_one]; gcongr
      _ = C_in * 𝒢        (2 * |z.im| + A_in * |z.im| + (z.re ^ 2 - (z.im - T) ^ 2)) := by
              rw [mul_assoc, mul_assoc, ← 𝓊           , ← 𝓊           ]; congr 2; ring
      _ ≤ M_in := by dsimp [M_in]; gcongr
  -- Boundary `Re z = a`
  have hle_a : ∀ z : ℂ, z.re = a → ‖g z‖ ≤ K := by
    intro z hza
    have hz_eq : z = (a : ℂ) + (z.im : ℂ) * I := by
      apply 𝓢           <;> simp [hza]
    have hLza : (L z).re = α := by
      rw [hLre, hza, sub_self, mul_zero, zero_div, add_zero, mul_div_cancel_right₀ _ hba.ne']
    rw [norm_mul, norm_mul, hnorm_gauss, hnorm_T, hza, hLza]
    have hfz : ‖f z‖ ≤ M_a * (1 + |z.im|) ^ α := by
      simpa [← hz_eq] using hed_a z.im
    have hcomb : (1 + |z.im|) ^ α * T ^ (-α) = ((1 + |z.im|) / T) ^ α := by
      rw [𝓚             (by positivity) hT0.le, 𝓺             hT0.le, div_eq_mul_inv]
    have hexp_split : 𝒢        (a ^ 2 - (z.im - T) ^ 2) = 𝒢        (a ^ 2) * 𝒢        (-(z.im - T) ^ 2) := by
      rw [← 𝓊           , sub_eq_add_neg]
    calc ‖f z‖ * 𝒢        (a ^ 2 - (z.im - T) ^ 2) * T ^ (-α)
        ≤ (M_a * (1 + |z.im|) ^ α) * 𝒢        (a ^ 2 - (z.im - T) ^ 2) * T ^ (-α) := by gcongr
      _ = M_a * 𝒢        (a ^ 2) * (((1 + |z.im|) ^ α * T ^ (-α)) * 𝒢        (-(z.im - T) ^ 2)) := by
          rw [hexp_split]; ring
      _ = M_a * 𝒢        (a ^ 2) * (((1 + |z.im|) / T) ^ α * 𝒢        (-(z.im - T) ^ 2)) := by
          rw [hcomb]
      _ ≤ M_a * 𝒢        (a ^ 2) * ((2 : ℝ) ^ α * 𝒢        (α ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (hedge_aux α hα z.im) (by positivity)
      _ = Ka := by dsimp [Ka]; rw [𝓊           ]; ring
      _ ≤ K := by dsimp [K]; linarith [le_max_left Ka Kb]
  -- Boundary `Re z = b`
  have hle_b : ∀ z : ℂ, z.re = b → ‖g z‖ ≤ K := by
    intro z hzb
    have hz_eq : z = (b : ℂ) + (z.im : ℂ) * I := by
      apply 𝓢           <;> simp [hzb]
    have hLzb : (L z).re = β := by
      rw [hLre, hzb, sub_self, mul_zero, zero_div, zero_add, mul_div_cancel_right₀ _ hba.ne']
    rw [norm_mul, norm_mul, hnorm_gauss, hnorm_T, hzb, hLzb]
    have hfz : ‖f z‖ ≤ M_b * (1 + |z.im|) ^ β := by
      simpa [← hz_eq] using hed_b z.im
    have hcomb : (1 + |z.im|) ^ β * T ^ (-β) = ((1 + |z.im|) / T) ^ β := by
      rw [𝓚             (by positivity) hT0.le, 𝓺             hT0.le, div_eq_mul_inv]
    have hexp_split : 𝒢        (b ^ 2 - (z.im - T) ^ 2) = 𝒢        (b ^ 2) * 𝒢        (-(z.im - T) ^ 2) := by
      rw [← 𝓊           , sub_eq_add_neg]
    calc ‖f z‖ * 𝒢        (b ^ 2 - (z.im - T) ^ 2) * T ^ (-β)
        ≤ (M_b * (1 + |z.im|) ^ β) * 𝒢        (b ^ 2 - (z.im - T) ^ 2) * T ^ (-β) := by gcongr
      _ = M_b * 𝒢        (b ^ 2) * (((1 + |z.im|) ^ β * T ^ (-β)) * 𝒢        (-(z.im - T) ^ 2)) := by
          rw [hexp_split]; ring
      _ = M_b * 𝒢        (b ^ 2) * (((1 + |z.im|) / T) ^ β * 𝒢        (-(z.im - T) ^ 2)) := by
          rw [hcomb]
      _ ≤ M_b * 𝒢        (b ^ 2) * ((2 : ℝ) ^ β * 𝒢        (β ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (hedge_aux β hβ z.im) (by positivity)
      _ = Kb := by dsimp [Kb]; rw [𝓊           ]; ring
      _ ≤ K := by dsimp [K]; linarith [le_max_right Ka Kb]
  -- Apply `PhragmenLindelof.vertical_strip` at `z = σ + T * I`
  have hPL := PhragmenLindelof.vertical_strip hg_diff hgrowth hle_a hle_b
    (z := (σ : ℂ) + (T : ℂ) * I) (by simpa using hσa) (by simpa using hσb)
  rw [norm_mul, norm_mul, hnorm_gauss, hnorm_T] at hPL
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
    add_im, mul_im, zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hPL
  have hLval : (L ((σ : ℂ) + (T : ℂ) * I)).re = α * (b - σ) / (b - a) + β * (σ - a) / (b - a) := by
    rw [hLre]; simp
  rw [hLval] at hPL
  have hge1 : 1 ≤ 𝒢        (σ ^ 2) := 𝔧               (sq_nonneg σ)
  have hTpow_pos : 0 < T ^ (α * (b - σ) / (b - a) + β * (σ - a) / (b - a)) := by positivity
  have h1 : ‖f ((σ : ℂ) + (T : ℂ) * I)‖ *
      T ^ (-(α * (b - σ) / (b - a) + β * (σ - a) / (b - a))) ≤ K := by
    calc ‖f ((σ : ℂ) + (T : ℂ) * I)‖ * T ^ (-(α * (b - σ) / (b - a) + β * (σ - a) / (b - a)))
        = ‖f ((σ : ℂ) + (T : ℂ) * I)‖ * 1 * T ^ (-(α * (b - σ) / (b - a) + β * (σ - a) / (b - a))) := by
          ring
      _ ≤ ‖f ((σ : ℂ) + (T : ℂ) * I)‖ * 𝒢        (σ ^ 2) *
            T ^ (-(α * (b - σ) / (b - a) + β * (σ - a) / (b - a))) := by gcongr
      _ ≤ K := hPL
  have hmul := mul_le_mul_of_nonneg_right h1 hTpow_pos.le
  rw [mul_assoc, ← 𝓣             hT0, neg_add_cancel, 𝔪             , mul_one] at hmul
  exact hmul

/-- The functional-equation factor `χ(s) = 2 * (2π)^{s-1} * Γ(1 - s) * cos(π (1 - s) / 2)`. -/
def chi (s : ℂ) : ℂ :=
  2 * ((2 * π : ℝ) : ℂ) ^ (s - 1) * 𝒦             (1 - s) * 𝓂           ((π : ℂ) * (1 - s) / 2)

lemma zeta_eq_chi_mul {s : ℂ} (hs : s.im ≠ 0) :
    riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs
    have := congrArg 𝒻          h
    simpa using this
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs
    have : s = 0 := by linear_combination -h
    simp [this]
  have hfe := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at hfe
  rw [hfe, chi, neg_sub]
  simp only [𝓘                 , 𝓓                   ]

/-- Exact norm-squared of `Γ(1 - i t)` for `t ≠ 0` via Euler reflection. -/
lemma norm_Gamma_one_sub_I_mul_sq {t : ℝ} (ht : t ≠ 0) :
    ‖𝒦             (1 - (t : ℂ) * I)‖ ^ 2 = π * t / 𝒴         (π * t) := by
  have hconj : conj (𝒦             (1 - (t : ℂ) * I)) = 𝒦             (1 + (t : ℂ) * I) := by
    rw [← 𝕣                 ]
    congr 1
    simp [sub_eq_add_neg]
  have hsq : (‖𝒦             (1 - (t : ℂ) * I)‖ ^ 2 : ℂ) =
      𝒦             (1 + (t : ℂ) * I) * 𝒦             (1 - (t : ℂ) * I) := by
    rw [← hconj, mul_comm (conj _), 𝕍               , 𝓀                        ]
    norm_cast
  have htI : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hprod : 𝒦             (1 + (t : ℂ) * I) * 𝒦             (1 - (t : ℂ) * I) =
      (((π * t / 𝒴         (π * t) : ℝ) : ℂ)) := by
    rw [add_comm (1 : ℂ), 𝓯                     _ htI, mul_assoc, 𝓼                              ]
    have hsin : 𝓒           ((π : ℂ) * ((t : ℂ) * I)) = ((𝒴         (π * t) : ℝ) : ℂ) * I := by
      have : (π : ℂ) * ((t : ℂ) * I) = (((π * t : ℝ) : ℂ)) * I := by push_cast; ring
      rw [this, 𝔓                , 𝔏                  ]
    rw [hsin]
    have hsh : 𝒴         (π * t) ≠ 0 := 𝓽.not.mpr                 (mul_ne_zero 𝒥.ne'           ht)
    have hshC : ((𝒴         (π * t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh
    push_cast
    field_simp [hshC, Complex.I_ne_zero]
  rw [hprod] at hsq
  exact_mod_cast hsq

/-- Bound on `‖chi (t * I)‖` along `Re s = 0`. -/
lemma norm_chi_re_zero (t : ℝ) : ‖chi ((t : ℂ) * I)‖ ≤ 2 * (1 + |t|) ^ ((1 : ℝ) / 2) := by
  unfold chi
  have h2π : (0 : ℝ) < 2 * π := by positivity
  rw [norm_mul, norm_mul, norm_mul, 𝒱                 ,
      𝒞                                   h2π]
  have hre : ((t : ℂ) * I - 1).re = -1 := by simp
  rw [hre, 𝕿                ]
  have hcoef : 2 * (2 * π)⁻¹ = 1 / π := by field_simp [𝒥.ne'          ]
  rw [hcoef]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hcos : 𝓂           ((π : ℂ) * (1 - (t : ℂ) * I) / 2) =
        ((𝒴         (π * t / 2) : ℝ) : ℂ) * I := by
      have harg : (π : ℂ) * (1 - (t : ℂ) * I) / 2 = (π : ℂ) / 2 - (((π * t / 2 : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [harg, 𝕙                         , 𝔓                , 𝔏                  ]
    have hsq_le : (‖𝒦             (1 - (t : ℂ) * I)‖ *
        ‖𝓂           ((π : ℂ) * (1 - (t : ℂ) * I) / 2)‖) ^ 2 ≤ π * |t| / 2 := by
      rw [mul_pow, norm_Gamma_one_sub_I_mul_sq ht, hcos, norm_mul, 𝓛             , mul_one,
          𝓏                , 𝓁               , sq_abs]
      have h2u : 𝒴         (π * t) = 2 * 𝒴         (π * t / 2) * 𝒵         (π * t / 2) := by
        have := 𝔜                 (π * t / 2)
        have h : 2 * (π * t / 2) = π * t := by ring
        rw [h] at this
        exact this
      have hsh_ne : 𝒴         (π * t / 2) ≠ 0 :=
        𝓽.not.mpr                 (by intro h; apply ht; nlinarith [𝒥          ])
      have hch_pos : 0 < 𝒵         (π * t / 2) := 𝓻             _
      rw [h2u]
      have hsimp : π * t / (2 * 𝒴         (π * t / 2) * 𝒵         (π * t / 2)) *
          𝒴         (π * t / 2) ^ 2 = (π * t / 2) * (𝒴         (π * t / 2) / 𝒵         (π * t / 2)) := by
        field_simp [hsh_ne, hch_pos.ne']
      rw [hsimp]
      have htanh : |𝒴         (π * t / 2) / 𝒵         (π * t / 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos hch_pos, div_le_one hch_pos, abs_le, 𝔮           , 𝔈           ]
        constructor <;> linarith [𝓨            (π * t / 2), 𝓨            (-(π * t / 2))]
      calc (π * t / 2) * (𝒴         (π * t / 2) / 𝒵         (π * t / 2))
          ≤ |(π * t / 2) * (𝒴         (π * t / 2) / 𝒵         (π * t / 2))| := le_abs_self _
        _ = |π * t / 2| * |𝒴         (π * t / 2) / 𝒵         (π * t / 2)| := abs_mul _ _
        _ ≤ |π * t / 2| * 1 := by gcongr
        _ = π * |t| / 2 := by rw [mul_one, abs_div, abs_mul, abs_of_pos 𝒥          , abs_two]
    have hprod_le : ‖𝒦             (1 - (t : ℂ) * I)‖ *
        ‖𝓂           ((π : ℂ) * (1 - (t : ℂ) * I) / 2)‖ ≤ 𝒩         (π * |t| / 2) := by
      rw [← 𝔬            (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact 𝓩                 hsq_le
    have h1 : 𝒩         (π * |t| / 2) ≤ 𝒩         π * (1 + |t|) ^ ((1 : ℝ) / 2) := by
      rw [𝓠                , 𝓠                , ← 𝓫             𝒥.le           (by positivity)]
      refine 𝒽                 (by positivity) ?_ (by norm_num)
      nlinarith [𝒥          , abs_nonneg t]
    have hπ1 : 1 / π * 𝒩         π ≤ 2 := by
      have : 𝒩         π ≤ π := by
        rw [𝕸                 𝒥.le          ]
        nlinarith [𝒳               ]
      calc 1 / π * 𝒩         π ≤ 1 / π * π := by gcongr
        _ = 1 := one_div_mul_cancel 𝒥.ne'          
        _ ≤ 2 := by norm_num
    calc 1 / π * ‖𝒦             (1 - (t : ℂ) * I)‖ *
          ‖𝓂           ((π : ℂ) * (1 - (t : ℂ) * I) / 2)‖
        = 1 / π * (‖𝒦             (1 - (t : ℂ) * I)‖ *
            ‖𝓂           ((π : ℂ) * (1 - (t : ℂ) * I) / 2)‖) := by ring
      _ ≤ 1 / π * 𝒩         (π * |t| / 2) := by gcongr
      _ ≤ 1 / π * (𝒩         π * (1 + |t|) ^ ((1 : ℝ) / 2)) := by gcongr
      _ = (1 / π * 𝒩         π) * (1 + |t|) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ 2 * (1 + |t|) ^ ((1 : ℝ) / 2) := by gcongr

/-- Bound on `‖chi (-1 + t * I)‖` along `Re s = -1`. -/
lemma norm_chi_re_neg_one (t : ℝ) :
    ‖chi ((-1 : ℂ) + (t : ℂ) * I)‖ ≤ 8 * (𝒸          (1 / 4) + 𝒸          2 + 1) * (1 + |t|) ^ ((3 : ℝ) / 2) := by
  unfold chi
  have h2π : (0 : ℝ) < 2 * π := by positivity
  rw [norm_mul, norm_mul, norm_mul, 𝒱                 ,
      𝒞                                   h2π]
  have hre : ((-1 : ℂ) + (t : ℂ) * I - 1).re = -2 := by simp; norm_num
  rw [hre]
  have hcoef : 2 * (2 * π) ^ (-2 : ℝ) ≤ 1 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, 𝓺             h2π.le, 𝓋                ]
    have : 2 ≤ (2 * π) ^ 2 := by nlinarith [𝒳               ]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact this
  have h1s : 1 - ((-1 : ℂ) + (t : ℂ) * I) = (2 : ℂ) - (t : ℂ) * I := by ring
  rw [h1s]
  have hcos : 𝓂           ((π : ℂ) * ((2 : ℂ) - (t : ℂ) * I) / 2) = -((𝒵         (π * t / 2) : ℝ) : ℂ) := by
    have harg : (π : ℂ) * ((2 : ℂ) - (t : ℂ) * I) / 2 = -(((π * t / 2 : ℝ) : ℂ) * I) + (π : ℂ) := by
      push_cast; ring
    rw [harg, 𝕜                 , 𝕚              , 𝕛                , 𝕄                  ]
  rw [hcos, norm_neg, 𝓏                , 𝓁               , abs_of_pos (𝓻             _)]
  by_cases ht1 : |t| ≤ 1
  · have hΓ : ‖𝒦             ((2 : ℂ) - (t : ℂ) * I)‖ ≤ 𝒸          (1 / 4) + 𝒸          2 := by
      refine norm_Gamma_strip ?_ ?_
      · simp; norm_num
      · simp
    have hch : 𝒵         (π * t / 2) ≤ 8 := by
      rw [𝔈           ]
      have h1 : |π * t / 2| ≤ 2 := by
        rw [abs_div, abs_mul, abs_of_pos 𝒥          , abs_two]
        have := 𝔂              
        nlinarith
      have h2 : 𝒢        (π * t / 2) ≤ 𝒢        2 := 𝔨.mpr               (by linarith [le_abs_self (π * t / 2)])
      have h3 : 𝒢        (-(π * t / 2)) ≤ 𝒢        2 := 𝔨.mpr               (by linarith [neg_le_abs (π * t / 2)])
      have he2 : 𝒢        2 ≤ 8 := by
        have h := 𝖍                 
        have hpos := 𝓨            1
        have : 𝒢        2 = 𝒢        1 * 𝒢        1 := by rw [← 𝓊           ]; norm_num
        nlinarith
      linarith
    have hpow : (1 : ℝ) ≤ (1 + |t|) ^ ((3 : ℝ) / 2) :=
      𝓖                (by linarith [abs_nonneg t]) (by norm_num)
    have hΓpos : 0 < 𝒸          (1 / 4) + 𝒸          2 := by
      have := 𝒾                     (show (0 : ℝ) < 1 / 4 by norm_num)
      have := 𝒾                     (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc 2 * (2 * π) ^ (-2 : ℝ) * ‖𝒦             ((2 : ℂ) - (t : ℂ) * I)‖ * 𝒵         (π * t / 2)
        ≤ 1 * (𝒸          (1 / 4) + 𝒸          2) * 8 := by gcongr
      _ ≤ 8 * (𝒸          (1 / 4) + 𝒸          2 + 1) * 1 := by linarith
      _ ≤ 8 * (𝒸          (1 / 4) + 𝒸          2 + 1) * (1 + |t|) ^ ((3 : ℝ) / 2) := by gcongr
  · push Not at ht1
    have ht : t ≠ 0 := fun h => by rw [h, abs_zero] at ht1; linarith
    have hΓstep : 𝒦             ((2 : ℂ) - (t : ℂ) * I) =
        (1 - (t : ℂ) * I) * 𝒦             (1 - (t : ℂ) * I) := by
      have hne : (1 : ℂ) - (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg 𝒬          h; simp at this
      have := 𝓯                     ((1 : ℂ) - (t : ℂ) * I) hne
      convert this using 2
      ring
    have hsq_le : (‖𝒦             ((2 : ℂ) - (t : ℂ) * I)‖ * 𝒵         (π * t / 2)) ^ 2 ≤
        16 * (1 + |t|) ^ 3 := by
      rw [hΓstep, norm_mul, mul_pow, mul_pow, norm_Gamma_one_sub_I_mul_sq ht]
      have h1t : ‖(1 : ℂ) - (t : ℂ) * I‖ ^ 2 = 1 + t ^ 2 := by
        rw [← 𝓀                        , 𝓔                   ]
        simp; ring
      rw [h1t]
      have h2u : 𝒴         (π * t) = 2 * 𝒴         (π * t / 2) * 𝒵         (π * t / 2) := by
        have := 𝔜                 (π * t / 2)
        have h : 2 * (π * t / 2) = π * t := by ring
        rw [h] at this
        exact this
      have hsh_ne : 𝒴         (π * t / 2) ≠ 0 :=
        𝓽.not.mpr                 (by intro h; apply ht; nlinarith [𝒥          ])
      have hch_pos : 0 < 𝒵         (π * t / 2) := 𝓻             _
      rw [h2u]
      have hsimp : (1 + t ^ 2) * (π * t / (2 * 𝒴         (π * t / 2) * 𝒵         (π * t / 2))) *
          𝒵         (π * t / 2) ^ 2 =
          (1 + t ^ 2) * (π * t / 2) * (𝒵         (π * t / 2) / 𝒴         (π * t / 2)) := by
        field_simp [hsh_ne, hch_pos.ne']
      rw [hsimp]
      -- For `|t| > 1`, `|π * t / 2| ≥ 3 / 2`, so `|cosh u / sinh u| ≤ 2`
      have hcoth : |𝒵         (π * t / 2) / 𝒴         (π * t / 2)| ≤ 2 := by
        set u : ℝ := |π * t / 2|
        have hu : 3 / 2 ≤ u := by
          dsimp [u]
          rw [abs_div, abs_mul, abs_of_pos 𝒥          , abs_two]
          nlinarith [𝒳               ]
        have habs_ch : 𝒵         (π * t / 2) = 𝒵         u := by
          dsimp [u]; rcases le_total 0 (π * t / 2) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, 𝖑            ]
        have habs_sh : |𝒴         (π * t / 2)| = 𝒴         u := by
          dsimp [u]; rcases le_total 0 (π * t / 2) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (𝕻.mpr                    h)]
          · rw [abs_of_nonpos h, 𝕼            , abs_of_nonpos (𝕺.mpr                    h)]
        rw [abs_div, abs_of_pos hch_pos, habs_ch, habs_sh]
        have hsh_pos : 0 < 𝒴         u := 𝕹.mpr                 (by linarith)
        rw [div_le_iff₀ hsh_pos, 𝔈           , 𝔮           ]
        have hexp : 3 ≤ 𝒢        (2 * u) := by
          have := 𝓦                   (2 * u); linarith
        have hmul : 𝒢        u * 𝒢        (-u) = 1 := by rw [← 𝓊           ]; simp
        have h2e : 𝒢        u * 𝒢        u = 𝒢        (2 * u) := by
          rw [← 𝓊           ]; congr 1; ring
        have hpos_e : 0 < 𝒢        u := 𝓨            u
        nlinarith [mul_pos hpos_e hpos_e]
      have h1t_le : (1 + t ^ 2) * (π * |t| / 2) * 2 ≤ 16 * (1 + |t|) ^ 3 := by
        have hπ4 := 𝔂              
        have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        rw [htsq]
        have ha : 0 ≤ |t| := abs_nonneg t
        nlinarith [sq_nonneg |t|, mul_nonneg ha (sq_nonneg |t|)]
      calc (1 + t ^ 2) * (π * t / 2) * (𝒵         (π * t / 2) / 𝒴         (π * t / 2))
          ≤ |(1 + t ^ 2) * (π * t / 2) * (𝒵         (π * t / 2) / 𝒴         (π * t / 2))| :=
            le_abs_self _
        _ = (1 + t ^ 2) * (π * |t| / 2) * |𝒵         (π * t / 2) / 𝒴         (π * t / 2)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + t ^ 2),
                abs_div, abs_mul, abs_of_pos 𝒥          , abs_two]
        _ ≤ (1 + t ^ 2) * (π * |t| / 2) * 2 := by gcongr
        _ ≤ 16 * (1 + |t|) ^ 3 := h1t_le
    have hprod_le : ‖𝒦             ((2 : ℂ) - (t : ℂ) * I)‖ * 𝒵         (π * t / 2) ≤
        4 * (1 + |t|) ^ ((3 : ℝ) / 2) := by
      have h1 : ‖𝒦             ((2 : ℂ) - (t : ℂ) * I)‖ * 𝒵         (π * t / 2) ≤
          𝒩         (16 * (1 + |t|) ^ 3) := by
        rw [← 𝔬            (mul_nonneg (norm_nonneg _) (𝓻             _).le)]
        exact 𝓩                 hsq_le
      refine h1.trans_eq ?_
      rw [𝔇             (by norm_num), show 𝒩         16 = 4 by norm_num,
          𝓠                , ← 𝓋                , ← 𝓐             (by positivity)]
      norm_num
    have hΓpos : 0 ≤ 𝒸          (1 / 4) + 𝒸          2 := by
      have := 𝒾                     (show (0 : ℝ) < 1 / 4 by norm_num)
      have := 𝒾                     (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc 2 * (2 * π) ^ (-2 : ℝ) * ‖𝒦             ((2 : ℂ) - (t : ℂ) * I)‖ * 𝒵         (π * t / 2)
        = (2 * (2 * π) ^ (-2 : ℝ)) * (‖𝒦             ((2 : ℂ) - (t : ℂ) * I)‖ * 𝒵         (π * t / 2)) := by
          ring
      _ ≤ 1 * (4 * (1 + |t|) ^ ((3 : ℝ) / 2)) := by gcongr
      _ ≤ 8 * (𝒸          (1 / 4) + 𝒸          2 + 1) * (1 + |t|) ^ ((3 : ℝ) / 2) := by
          have : 0 ≤ (1 + |t|) ^ ((3 : ℝ) / 2) := by positivity
          nlinarith

/-- Upper bound `‖chi (σ + T * I)‖ ≤ M * T ^ (1 / 2 - σ)` for `σ ∈ [-1, 0]` and `T ≥ 2`. -/
lemma norm_chi_strip :
    ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, -1 ≤ σ → σ ≤ 0 → ∀ T : ℝ, 2 ≤ T →
      ‖chi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ M * T ^ ((1 : ℝ) / 2 - σ) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hdiff : DiffContOnCl ℂ chi (𝒬          ⁻¹' Ioo (-1 : ℝ) 0) := by
    have hopen : DifferentiableOn ℂ chi {s : ℂ | s.re < 1} := by
      intro s hs
      have h1s : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := by
        intro m h
        have hre := congrArg 𝒬          h
        simp only [sub_re, one_re, neg_re, natCast_re] at hre
        have : (0 : ℝ) ≤ (m : ℝ) := 𝓑               m
        linarith [show s.re < 1 from hs]
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((2 * π : ℝ) : ℂ) ^ (z - 1)) s :=
        ((hasDerivAt_id s).sub_const 1).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr h2π.ne')) |>.differentiableAt
      have hd2 : DifferentiableAt ℂ (fun z : ℂ => 𝒦             (1 - z)) s :=
        (𝕕                              (1 - s) h1s).comp s (by fun_prop)
      have hd3 : DifferentiableAt ℂ (fun z : ℂ => 𝓂           ((π : ℂ) * (1 - z) / 2)) s := by
        fun_prop
      exact (((differentiableAt_const _).mul hd1).mul hd2).mul hd3 |>.differentiableWithinAt
    have hsub : closure (𝒬          ⁻¹' Ioo (-1 : ℝ) 0) ⊆ {s : ℂ | s.re < 1} := by
      intro z hz
      have hcl : closure (𝒬          ⁻¹' Ioo (-1 : ℝ) 0) ⊆ 𝒬          ⁻¹' Icc (-1 : ℝ) 0 := by
        refine closure_minimal (preimage_mono Ioo_subset_Icc_self) ?_
        exact isClosed_Icc.preimage 𝓮                    
      have hmem := hcl hz
      change z.re < 1
      linarith [hmem.2]
    exact ⟨hopen.mono (subset_closure.trans hsub), (hopen.mono hsub).continuousOn⟩
  let MΓ : ℝ := 𝒸          (1 / 4) + 𝒸          2
  have hMΓ : 0 ≤ MΓ := by
    dsimp [MΓ]
    have := 𝒾                     (show (0 : ℝ) < 1 / 4 by norm_num)
    have := 𝒾                     (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hin : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 0 →
      ‖chi z‖ ≤ (2 * MΓ) * (1 + |z.im|) ^ 2 * 𝒢        ((π / 2) * |z.im|) := by
    intro z hz1 hz2
    unfold chi
    rw [norm_mul, norm_mul, norm_mul, 𝒱                 ,
        𝒞                                   h2π]
    have hpow : (2 * π) ^ (z - 1).re ≤ 1 := by
      refine 𝓉                                    (by linarith [𝒳               ]) ?_
      simp; linarith
    have hΓ : ‖𝒦             (1 - z)‖ ≤ MΓ :=
      norm_Gamma_strip (by simp; linarith) (by simp; linarith)
    have hcos : ‖𝓂           ((π : ℂ) * (1 - z) / 2)‖ ≤ 𝒢        ((π / 2) * |z.im|) := by
      have him : ((π : ℂ) * (1 - z) / 2).im = -(π / 2 * z.im) := by simp; ring
      have habs : |-(π / 2 * z.im)| = π / 2 * |z.im| := by
        rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
      simpa [him, habs] using norm_cos_le_exp_im ((π : ℂ) * (1 - z) / 2)
    have h1 : (1 : ℝ) ≤ (1 + |z.im|) ^ 2 := by nlinarith [abs_nonneg z.im]
    calc 2 * (2 * π) ^ (z - 1).re * ‖𝒦             (1 - z)‖ * ‖𝓂           ((π : ℂ) * (1 - z) / 2)‖
        ≤ 2 * 1 * MΓ * 𝒢        ((π / 2) * |z.im|) := by gcongr
      _ = 2 * MΓ * 1 * 𝒢        ((π / 2) * |z.im|) := by ring
      _ ≤ (2 * MΓ) * (1 + |z.im|) ^ 2 * 𝒢        ((π / 2) * |z.im|) := by gcongr
  obtain ⟨M, hMpos, hM⟩ := phragmen_lindelof_power_strip
    (a := -1) (b := 0) (α := 3 / 2) (β := 1 / 2)
    (M_a := 8 * (MΓ + 1)) (M_b := 2) (C_in := 2 * MΓ) (A_in := π / 2)
    (by norm_num) (by positivity) (by norm_num) (by positivity) (by positivity)
    (by norm_num) (by norm_num) hdiff hin
    (fun t => by
      have := norm_chi_re_neg_one t
      dsimp only [MΓ]
      simpa [𝓶                 , 𝓗                 ] using this)
    (fun t => by simpa using norm_chi_re_zero t)
  refine ⟨M, hMpos, fun σ hσ1 hσ2 T hT => ?_⟩
  have h := hM σ hσ1 hσ2 T hT
  have hexp : (3 : ℝ) / 2 * (0 - σ) / (0 - -1) + (1 : ℝ) / 2 * (σ - -1) / (0 - -1) = 1 / 2 - σ := by
    ring
  rwa [hexp] at h

/-- Phragmén-Lindelöf convexity bound for `riemannZeta`:
for `0 < ε ≤ 1 / 8`, `σ ∈ [-ε, 1 + ε]`, `|T| ≥ 2`,
`‖ζ(σ + i T)‖ ≤ C * |T| ^ ((1 + ε - σ) / 2)`. -/
lemma norm_zeta_convexity {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, -ε ≤ σ → σ ≤ 1 + ε → ∀ T : ℝ, 2 ≤ |T| →
      ‖riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * |T| ^ ((1 + ε - σ) / 2) := by
  obtain ⟨Cexp, hCexp_pos, hCexp⟩ := norm_riemannZeta₁_strip_exp
  obtain ⟨Mχ, hMχ_pos, hMχ⟩ := norm_chi_strip
  let Z1 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (1 + ε)
  have hZ1_nn : 0 ≤ Z1 := tsum_nonneg fun _ => by positivity
  -- Compact bound for `ζ(-ε + i t)` when `|t| ≤ 2`
  have hcont_left : Continuous (fun t : ℝ => riemannZeta (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
      have := congrArg 𝒬          h; simp at this; linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
  obtain ⟨Mloc, hMloc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2 : ℝ) 2) hcont_left.continuousOn
  let Mloc' : ℝ := max Mloc 0
  -- Bound `f(s) = riemannZeta₁ s / (s + 2)` on `[-ε, 1 + ε]`
  let f : ℂ → ℂ := fun s => riemannZeta₁ s / (s + 2)
  have hdiff : DiffContOnCl ℂ f (𝒬          ⁻¹' Ioo (-ε) (1 + ε)) := by
    have hopen : DifferentiableOn ℂ f {s : ℂ | -1 < s.re} := by
      intro s hs
      have hne : s + 2 ≠ 0 := fun h => by
        have := congrArg 𝒬          h; simp at this; linarith [show -1 < s.re from hs]
      exact (differentiable_riemannZeta₁ s).div (by fun_prop) hne |>.differentiableWithinAt
    have hsub : closure (𝒬          ⁻¹' Ioo (-ε) (1 + ε)) ⊆ {s : ℂ | -1 < s.re} := by
      intro z hz
      have hcl : closure (𝒬          ⁻¹' Ioo (-ε) (1 + ε)) ⊆ 𝒬          ⁻¹' Icc (-ε) (1 + ε) :=
        closure_minimal (preimage_mono Ioo_subset_Icc_self)
          (isClosed_Icc.preimage 𝓮                    )
      have hmem := hcl hz
      change -1 < z.re
      linarith [hmem.1]
    exact ⟨hopen.mono (subset_closure.trans hsub), (hopen.mono hsub).continuousOn⟩
  have hin : ∀ z : ℂ, -ε ≤ z.re → z.re ≤ 1 + ε →
      ‖f z‖ ≤ Cexp * (1 + |z.im|) ^ 2 * 𝒢        ((π / 2) * |z.im|) := by
    intro z hz1 hz2
    dsimp only [f]
    rw [norm_div]
    have hden : 1 ≤ ‖z + 2‖ := by
      have := 𝓈                      (z + 2)
      have hre : (z + 2).re = z.re + 2 := by simp
      rw [hre, abs_of_pos (by linarith)] at this
      linarith
    have hnum := hCexp z (by linarith) (by linarith)
    calc ‖riemannZeta₁ z‖ / ‖z + 2‖ ≤ ‖riemannZeta₁ z‖ / 1 := by gcongr
      _ = ‖riemannZeta₁ z‖ := div_one _
      _ ≤ Cexp * (1 + |z.im|) ^ 2 * 𝒢        (π * |z.im| / 2) := hnum
      _ = Cexp * (1 + |z.im|) ^ 2 * 𝒢        ((π / 2) * |z.im|) := by ring_nf
  -- Helper: `‖(s - 1) / (s + 2)‖ ≤ 1` when `s.re = -ε` or `s.re = 1 + ε`
  have hfrac_le1 : ∀ s : ℂ, -1 / 2 ≤ s.re → ‖(s - 1) / (s + 2)‖ ≤ 1 := by
    intro s hs
    have hne : s + 2 ≠ 0 := fun h => by
      have := congrArg 𝒬          h; simp at this; linarith
    rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← 𝓀                        ,
        ← 𝓀                        , 𝓔                   , 𝓔                   ]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im,
      add_zero, re_ofNat, im_ofNat]
    nlinarith
  -- Right edge `Re s = 1 + ε`
  have hed_b : ∀ t : ℝ, ‖f (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Z1 * (1 + |t|) ^ (0 : ℝ) := by
    intro t
    simp only [𝔪             , mul_one]
    set s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * I
    have hs1 : s ≠ 1 := fun h => by
      have := congrArg 𝒬          h; simp [s] at this; linarith
    have hf_eq : f s = ((s - 1) / (s + 2)) * riemannZeta s := by
      dsimp only [f]
      have h := riemannZeta_eq_inv_sub_mul hs1
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [h1]; ring
    rw [hf_eq, norm_mul]
    have hfr := hfrac_le1 s (by simp [s]; linarith)
    have hζ := norm_zeta_le_tsum (σ := 1 + ε) (by linarith) t
    calc ‖(s - 1) / (s + 2)‖ * ‖riemannZeta s‖ ≤ 1 * Z1 := by gcongr
      _ = Z1 := one_mul _
  -- Left edge `Re s = -ε`
  let Ma : ℝ := max Mloc' (Mχ * Z1)
  have hed_a : ∀ t : ℝ, ‖f (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by
    intro t
    set s : ℂ := ((-ε : ℝ) : ℂ) + (t : ℂ) * I
    have hs1 : s ≠ 1 := fun h => by
      have := congrArg 𝒬          h; simp [s] at this; linarith
    have hf_eq : f s = ((s - 1) / (s + 2)) * riemannZeta s := by
      dsimp only [f]
      have h := riemannZeta_eq_inv_sub_mul hs1
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [h1]; ring
    rw [hf_eq, norm_mul]
    have hfr := hfrac_le1 s (by simp [s]; linarith)
    have hζ_le : ‖riemannZeta s‖ ≤ Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by
      by_cases ht2 : |t| ≤ 2
      · have hmem : t ∈ Icc (-2 : ℝ) 2 := abs_le.mp ht2
        have hloc := hMloc t hmem
        have hpow : (1 : ℝ) ≤ (1 + |t|) ^ ((1 : ℝ) / 2 + ε) :=
          𝓖                (by linarith [abs_nonneg t]) (by positivity)
        have hMa_ge : Mloc ≤ Ma := (le_max_left Mloc 0).trans (le_max_left Mloc' (Mχ * Z1))
        have hMa_nn : 0 ≤ Ma := by dsimp [Ma, Mloc']; positivity
        calc ‖riemannZeta s‖ ≤ Mloc := hloc
          _ ≤ Ma := hMa_ge
          _ = Ma * 1 := (mul_one _).symm
          _ ≤ Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by gcongr
      · push Not at ht2
        -- Use conjugate symmetry to reduce to `t ≥ 2`
        have hsym : ‖riemannZeta s‖ = ‖riemannZeta (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I)‖ := by
          rcases le_total 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0]
          · rw [abs_of_nonpos ht0]
            have hconj : ((-ε : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = conj s := by
              apply 𝓢           <;> simp [s]
            rw [hconj, riemannZeta_conj, norm_conj]
        rw [hsym]
        have him_ne : (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I).im ≠ 0 := by
          intro h; simp only [add_im, ofReal_im, ofReal_re, mul_im, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add] at h; linarith
        rw [zeta_eq_chi_mul him_ne, norm_mul]
        have hχ := hMχ (-ε) (by linarith) (by linarith) |t| ht2.le
        have h1s : 1 - (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I) =
            ((1 + ε : ℝ) : ℂ) + ((-|t| : ℝ) : ℂ) * I := by
          apply 𝓢           <;> simp
        have hζr : ‖riemannZeta (1 - (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I))‖ ≤ Z1 := by
          rw [h1s]; exact norm_zeta_le_tsum (by linarith) (-|t|)
        have hpow : |t| ^ ((1 : ℝ) / 2 - (-ε)) ≤ (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by
          rw [sub_neg_eq_add]
          exact 𝒽                 (abs_nonneg t) (by linarith) (by positivity)
        have hMa_ge : Mχ * Z1 ≤ Ma := le_max_right Mloc' (Mχ * Z1)
        calc ‖chi (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I)‖ *
              ‖riemannZeta (1 - (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I))‖
            ≤ (Mχ * |t| ^ ((1 : ℝ) / 2 - (-ε))) * Z1 := by gcongr
          _ = (Mχ * Z1) * |t| ^ ((1 : ℝ) / 2 - (-ε)) := by ring
          _ ≤ Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by gcongr
    calc ‖(s - 1) / (s + 2)‖ * ‖riemannZeta s‖
        ≤ 1 * (Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε)) := by gcongr
      _ = Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := one_mul _
  obtain ⟨K, hKpos, hK⟩ := phragmen_lindelof_power_strip
    (a := -ε) (b := 1 + ε) (α := 1 / 2 + ε) (β := 0)
    (M_a := Ma) (M_b := Z1) (C_in := Cexp) (A_in := π / 2)
    (by linarith) (by dsimp [Ma, Mloc']; positivity) hZ1_nn hCexp_pos.le (by positivity)
    (by positivity) le_rfl hdiff hin hed_a hed_b
  refine ⟨3 * K, by positivity, fun σ hσ1 hσ2 T hT => ?_⟩
  -- Reduce to `|T| ≥ 2` using `riemannZeta_conj`
  have hsym : ‖riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ =
      ‖riemannZeta ((σ : ℂ) + ((|T| : ℝ) : ℂ) * I)‖ := by
    rcases le_total 0 T with hT0 | hT0
    · rw [abs_of_nonneg hT0]
    · rw [abs_of_nonpos hT0]
      have hconj : (σ : ℂ) + ((-T : ℝ) : ℂ) * I = conj ((σ : ℂ) + (T : ℂ) * I) := by
        apply 𝓢           <;> simp
      rw [hconj, riemannZeta_conj, norm_conj]
  rw [hsym]
  have hPL := hK σ hσ1 hσ2 |T| hT
  have hexp : ((1 : ℝ) / 2 + ε) * ((1 + ε) - σ) / ((1 + ε) - (-ε)) +
      0 * (σ - (-ε)) / ((1 + ε) - (-ε)) = (1 + ε - σ) / 2 := by
    have hden : (1 + ε) - (-ε) ≠ 0 := by linarith
    field_simp [hden]
    ring
  rw [hexp] at hPL
  set s : ℂ := (σ : ℂ) + ((|T| : ℝ) : ℂ) * I
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg 𝒻          h
    simp only [s, add_im, ofReal_im, ofReal_re, mul_im, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, one_im] at this
    linarith
  have hf_eq : f s = ((s - 1) / (s + 2)) * riemannZeta s := by
    dsimp only [f]
    have h := riemannZeta_eq_inv_sub_mul hs1
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [h1]; ring
  rw [hf_eq, norm_mul] at hPL
  -- Show `1 / 3 ≤ ‖(s - 1) / (s + 2)‖` since `|T| ≥ 2` and `σ + 2 ≤ 4`
  have hlow : (1 : ℝ) / 3 ≤ ‖(s - 1) / (s + 2)‖ := by
    have hne : s + 2 ≠ 0 := fun h => by
      have := congrArg 𝒬          h; simp [s] at this; linarith
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hne)]
    have hsq : ((1 : ℝ) / 3 * ‖s + 2‖) ^ 2 ≤ ‖s - 1‖ ^ 2 := by
      rw [mul_pow, ← 𝓀                        , ← 𝓀                        ,
          𝓔                   , 𝓔                   ]
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, add_im, mul_im, zero_add, sub_re, one_re, sub_im, one_im,
        re_ofNat, im_ofNat]
      have hσ_lo : -1 ≤ σ := by linarith
      have hσ_hi : σ ≤ 2 := by linarith
      nlinarith [sq_nonneg (σ - 1)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have h1 : (1 : ℝ) / 3 * ‖riemannZeta s‖ ≤ K * |T| ^ ((1 + ε - σ) / 2) :=
    (mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hPL
  linarith

/- ========================================================================== -/
/- Section 5: Cauchy rectangle shift, symmetry, and edge bounds               -/
/- ========================================================================== -/

/-- The Perron integrand `ζ(s)^2 * x^s / s`. -/
def integrand (x : ℝ) (s : ℂ) : ℂ :=
  riemannZeta s ^ 2 * (x : ℂ) ^ s / s

/-- Truncation height `T(x) = 2 * π * √((⌊√x⌋₊ + 1 / 2) * x)`. -/
def Tfun (x : ℝ) : ℝ :=
  2 * π * 𝒩         (((⌊𝒩         x⌋₊ : ℝ) + 1 / 2) * x)

/-- Elementary size bounds for `Tfun x` when `x ≥ 10000`. -/
lemma Tfun_bounds {x : ℝ} (hx : 10000 ≤ x) :
    4 * x ^ ((3 : ℝ) / 4) ≤ Tfun x ∧ Tfun x ≤ 10 * x ^ ((3 : ℝ) / 4) ∧
      2 ≤ Tfun x ∧ 1 ≤ x / Tfun x := by
  have hx0 : 0 < x := by linarith
  have hsq : 100 ≤ 𝒩         x := by
    rw [𝖈            (by norm_num) hx0.le]; norm_num; linarith
  have hsq_pos : 0 < 𝒩         x := by linarith
  have hfl_lo : 𝒩         x - 1 < (⌊𝒩         x⌋₊ : ℝ) := by
    have := 𝓵                    (𝒩         x); linarith
  have hfl_hi : (⌊𝒩         x⌋₊ : ℝ) ≤ 𝒩         x := 𝔐            hsq_pos.le
  have hhalf_lo : (1 / 2 : ℝ) * 𝒩         x ≤ (⌊𝒩         x⌋₊ : ℝ) + 1 / 2 := by linarith
  have hhalf_hi : (⌊𝒩         x⌋₊ : ℝ) + 1 / 2 ≤ (3 / 2 : ℝ) * 𝒩         x := by linarith
  have hsqx : 𝒩         (𝒩         x * x) = x ^ ((3 : ℝ) / 4) := by
    rw [𝓠                , 𝓠                , ← 𝖁                 hx0.ne',
        ← 𝓐             hx0.le]
    congr 1; norm_num
  have hlo : 4 * x ^ ((3 : ℝ) / 4) ≤ Tfun x := by
    unfold Tfun
    have hmul : (1 / 2 : ℝ) * (𝒩         x * x) ≤ (((⌊𝒩         x⌋₊ : ℝ) + 1 / 2) * x) := by
      nlinarith
    have hrt : 𝒩         (1 / 2) * x ^ ((3 : ℝ) / 4) ≤
        𝒩         (((⌊𝒩         x⌋₊ : ℝ) + 1 / 2) * x) := by
      rw [← hsqx, ← 𝔇             (by norm_num)]
      exact 𝓩                 hmul
    have hconst : 4 ≤ 2 * π * 𝒩         (1 / 2) := by
      have hsq1 : (4 : ℝ) ^ 2 ≤ (2 * π * 𝒩         (1 / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, 𝔭            (by norm_num)]
        have := 𝒳               
        nlinarith
      exact le_of_sq_le_sq hsq1 (by positivity)
    calc 4 * x ^ ((3 : ℝ) / 4)
        ≤ (2 * π * 𝒩         (1 / 2)) * x ^ ((3 : ℝ) / 4) := by gcongr
      _ = 2 * π * (𝒩         (1 / 2) * x ^ ((3 : ℝ) / 4)) := by ring
      _ ≤ 2 * π * 𝒩         (((⌊𝒩         x⌋₊ : ℝ) + 1 / 2) * x) := by gcongr
  have hhi : Tfun x ≤ 10 * x ^ ((3 : ℝ) / 4) := by
    unfold Tfun
    have hmul : (((⌊𝒩         x⌋₊ : ℝ) + 1 / 2) * x) ≤ (3 / 2 : ℝ) * (𝒩         x * x) := by
      nlinarith
    have hrt : 𝒩         (((⌊𝒩         x⌋₊ : ℝ) + 1 / 2) * x) ≤
        𝒩         (3 / 2) * x ^ ((3 : ℝ) / 4) := by
      rw [← hsqx, ← 𝔇             (by norm_num)]
      exact 𝓩                 hmul
    have hconst : 2 * π * 𝒩         (3 / 2) ≤ 10 := by
      have hsq1 : (2 * π * 𝒩         (3 / 2)) ^ 2 ≤ (10 : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, 𝔭            (by norm_num)]
        have := 𝔂              
        have := 𝒥          
        nlinarith
      exact le_of_sq_le_sq hsq1 (by norm_num)
    calc 2 * π * 𝒩         (((⌊𝒩         x⌋₊ : ℝ) + 1 / 2) * x)
        ≤ 2 * π * (𝒩         (3 / 2) * x ^ ((3 : ℝ) / 4)) := by gcongr
      _ = (2 * π * 𝒩         (3 / 2)) * x ^ ((3 : ℝ) / 4) := by ring
      _ ≤ 10 * x ^ ((3 : ℝ) / 4) := by gcongr
  have h2 : 2 ≤ Tfun x := by
    have : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 4) := 𝓖                (by linarith) (by norm_num)
    linarith
  have hdiv : 1 ≤ x / Tfun x := by
    rw [one_le_div (by linarith)]
    have h10 : 10 * x ^ ((3 : ℝ) / 4) ≤ x := by
      have hq : 10 ≤ x ^ ((1 : ℝ) / 4) := by
        have h4 : (10 : ℝ) ^ (4 : ℕ) ≤ x := by norm_num; linarith
        have hpow := 𝒽                 (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← 𝓋                , ← 𝓐             (by norm_num)] at hpow
        norm_num at hpow
        exact hpow
      have hmul : 10 * x ^ ((3 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) := by gcongr
      rw [← 𝓣             hx0] at hmul
      norm_num at hmul
      exact hmul
    linarith
  exact ⟨hlo, hhi, h2, hdiv⟩

/-- Cauchy rectangle shift identity from `Re s = 1 + ε` to `Re s = -ε`, extracting the double-pole
residue at `s = 1` and the simple-pole residue `1 / 4` at `s = 0`. -/
lemma cauchy_shift_identity {ε x T : ℝ} (hε : 0 < ε) (hx : 0 < x) (hT : 0 < T) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T, integrand x (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)) -
      ((x * 𝒜        x + (2 * 𝓇                            - 1) * x : ℝ) : ℂ) -
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T, integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) =
    ((1 / 4 : ℝ) : ℂ) -
    (1 / (2 * (π : ℂ) * I)) *
      (∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (-T : ℝ) * I)) +
    (1 / (2 * (π : ℂ) * I)) *
      (∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (T : ℝ) * I)) := by
  let R1 : ℂ := ((x * 𝒜        x + (2 * 𝓇                            - 1) * x : ℝ) : ℂ)
  let P1 : ℂ → ℂ := fun s => (x : ℂ) * ((s - 1) ^ 2)⁻¹ + R1 * (s - 1)⁻¹
  let P0 : ℂ → ℂ := fun s => ((1 / 4 : ℝ) : ℂ) * (s - (0 : ℂ))⁻¹
  -- Holomorphic numerator at `s = 1`: `h s = riemannZeta₁ s ^ 2 * x ^ s / s`
  let h : ℂ → ℂ := fun s => riemannZeta₁ s ^ 2 * (x : ℂ) ^ s / s
  have hdiff_h : DifferentiableOn ℂ h ({0}ᶜ) := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta₁ z ^ 2) s :=
      (differentiable_riemannZeta₁ s).pow 2
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
      ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableAt
    exact ((h1.mul h2).div differentiableAt_id hs).differentiableWithinAt
  have hh1 : h 1 = (x : ℂ) := by
    simp [h]
  have hhderiv1 : HasDerivAt h R1 1 := by
    have hd1 : HasDerivAt riemannZeta₁ (𝓇                            : ℂ) 1 := by
      have := (differentiable_riemannZeta₁ 1).hasDerivAt
      rwa [deriv_riemannZeta₁_one] at this
    have hd1sq : HasDerivAt (fun z : ℂ => riemannZeta₁ z ^ 2)
        (2 * (𝓇                            : ℂ)) 1 := by
      have := hd1.pow 2
      refine this.congr_deriv ?_
      simp [riemannZeta₁_one]
    have hd2 : HasDerivAt (fun z : ℂ => (x : ℂ) ^ z) ((x : ℂ) * 𝕎           (x : ℂ)) 1 := by
      have := (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      refine this.congr_deriv ?_
      simp
    have hdmul := hd1sq.mul hd2
    have hddiv := hdmul.div (hasDerivAt_id (1 : ℂ)) one_ne_zero
    refine hddiv.congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, riemannZeta₁_one, one_pow, 𝕖               , one_mul,
      mul_one, div_one, ← 𝓍                  hx.le]
    dsimp only [R1]
    push_cast
    ring
  -- Twice-desloped function `F1` differentiable on `{0}ᶜ`
  let F1 : ℂ → ℂ := dslope (dslope h 1) 1
  have h1mem : ({0}ᶜ : Set ℂ) ∈ 𝓝 (1 : ℂ) := isOpen_compl_singleton.mem_nhds one_ne_zero
  have hdiff_d1 : DifferentiableOn ℂ (dslope h 1) ({0}ᶜ) :=
    (𝓌                               h1mem).mpr hdiff_h
  have hdiff_F1 : DifferentiableOn ℂ F1 ({0}ᶜ) :=
    (𝓌                               h1mem).mpr hdiff_d1
  have hF1_eq : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → F1 s = integrand x s - P1 s := by
    intro s hs0 hs1
    have hne1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hds1 : dslope h 1 1 = R1 := by
      rw [dslope_same, hhderiv1.deriv]
    have hds_s : dslope h 1 s = (h s - (x : ℂ)) / (s - 1) := by
      rw [dslope_of_ne _ hs1, slope_def_field, hh1]
    have hF1s : F1 s = (dslope h 1 s - R1) / (s - 1) := by
      dsimp only [F1]
      rw [dslope_of_ne _ hs1, slope_def_field, hds1]
    have hint_eq : integrand x s = h s / (s - 1) ^ 2 := by
      unfold integrand
      dsimp only [h]
      rw [riemannZeta_eq_inv_sub_mul hs1]
      field_simp [hs0, hne1]
    rw [hF1s, hds_s, hint_eq]
    dsimp only [P1]
    field_simp [hne1]
    ring
  -- Desloped function `F0` at `s = 0`, differentiable on `{1}ᶜ`
  let g0 : ℂ → ℂ := fun s => riemannZeta s ^ 2 * (x : ℂ) ^ s
  have hdiff_g0 : DifferentiableOn ℂ g0 ({1}ᶜ) := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta z ^ 2) s :=
      (differentiableAt_riemannZeta hs).pow 2
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
      ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableAt
    exact (h1.mul h2).differentiableWithinAt
  let F0 : ℂ → ℂ := dslope g0 0
  have h0mem : ({1}ᶜ : Set ℂ) ∈ 𝓝 (0 : ℂ) := isOpen_compl_singleton.mem_nhds zero_ne_one
  have hdiff_F0 : DifferentiableOn ℂ F0 ({1}ᶜ) :=
    (𝓌                               h0mem).mpr hdiff_g0
  have hF0_eq : ∀ s : ℂ, s ≠ 0 → F0 s = integrand x s - P0 s := by
    intro s hs0
    dsimp only [F0, P0]
    rw [dslope_of_ne _ hs0, slope_def_field]
    have hg0 : g0 0 = ((1 / 4 : ℝ) : ℂ) := by
      dsimp only [g0]
      rw [riemannZeta_zero, 𝔔                , mul_one]
      norm_num
    rw [hg0]
    unfold integrand
    dsimp only [g0]
    simp only [sub_zero, div_eq_mul_inv]
    ring
  -- Glue into an entire function `F`
  let F : ℂ → ℂ := fun s => if s = 0 then F0 0 - P1 0 else F1 s - P0 s
  have hdiff_P0 : DifferentiableOn ℂ P0 ({0}ᶜ) := by
    intro s hs
    have hne : s - (0 : ℂ) ≠ 0 := by simpa using hs
    have hinv : DifferentiableAt ℂ (fun z : ℂ => (z - (0 : ℂ))⁻¹) s :=
      ((differentiableAt_id).sub (differentiableAt_const _)).inv hne
    exact ((differentiableAt_const _).mul hinv).differentiableWithinAt
  have hdiff_P1 : DifferentiableOn ℂ P1 ({1}ᶜ) := by
    intro s hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) * ((z - 1) ^ 2)⁻¹) s :=
      (differentiableAt_const _).mul
        ((((differentiableAt_id).sub (differentiableAt_const _)).pow 2).inv (pow_ne_zero 2 hne))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => R1 * (z - 1)⁻¹) s :=
      (differentiableAt_const _).mul (((differentiableAt_id).sub (differentiableAt_const _)).inv hne)
    exact (h1.add h2).differentiableWithinAt
  have hdiff_F : Differentiable ℂ F := by
    intro s
    by_cases hs0 : s = 0
    · subst hs0
      have hagree : F =ᶠ[𝓝 (0 : ℂ)] fun z => F0 z - P1 z := by
        filter_upwards [h0mem] with z hz
        dsimp only [F]
        by_cases hz0 : z = 0
        · rw [if_pos hz0, hz0]
        · rw [if_neg hz0, hF1_eq z hz0 hz, hF0_eq z hz0]
          ring
      exact ((hdiff_F0.sub hdiff_P1).differentiableAt h0mem).congr_of_eventuallyEq hagree
    · have hsmem : ({0}ᶜ : Set ℂ) ∈ 𝓝 s := isOpen_compl_singleton.mem_nhds hs0
      have hagree : F =ᶠ[𝓝 s] fun z => F1 z - P0 z := by
        filter_upwards [hsmem] with z hz
        dsimp only [F]
        rw [if_neg (Set.mem_compl_singleton_iff.mp hz)]
      exact ((hdiff_F1.sub hdiff_P0).differentiableAt hsmem).congr_of_eventuallyEq hagree
  have hrectF : rectIntegral F (-ε) (1 + ε) T = 0 :=
    rectIntegral_eq_zero_of_differentiableOn hdiff_F.differentiableOn
  -- Evaluate `rectIntegral P1` and `rectIntegral P0`
  have hrectP1 : rectIntegral P1 (-ε) (1 + ε) T = R1 * (2 * (π : ℂ) * I) := by
    have hne_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) - 1 ≠ 0 := fun σ h => by
      have := congrArg 𝒻          h; simp at this; linarith
    have hne_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) - 1 ≠ 0 := fun σ h => by
      have := congrArg 𝒻          h; simp at this; linarith
    have hne_r : ∀ t : ℝ, (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) - 1 ≠ 0 := fun t h => by
      have := congrArg 𝒬          h; simp at this; linarith
    have hne_l : ∀ t : ℝ, (((-ε : ℝ) : ℂ) + (t : ℂ) * I) - 1 ≠ 0 := fun t h => by
      have := congrArg 𝒬          h; simp at this; linarith
    dsimp only [P1]
    rw [rectIntegral_add
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun σ => pow_ne_zero 2 (hne_bot σ)))).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_bot)).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun σ => pow_ne_zero 2 (hne_top σ)))).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_top)).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun t => pow_ne_zero 2 (hne_r t)))).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_r)).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun t => pow_ne_zero 2 (hne_l t)))).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_l)).intervalIntegrable _ _)]
    rw [rectIntegral_const_mul, rectIntegral_const_mul]
    have hr1 := rectIntegral_inv_sub_sq (a := -ε) (b := 1 + ε) (p := 1) (T := T)
      (by linarith) (by linarith) hT
    have hr2 := rectIntegral_inv_sub (a := -ε) (b := 1 + ε) (p := 1) (T := T)
      (by linarith) (by linarith) hT
    simp only [𝓗                 ] at hr1 hr2
    rw [hr1, hr2]
    simp
  have hrectP0 : rectIntegral P0 (-ε) (1 + ε) T = ((1 / 4 : ℝ) : ℂ) * (2 * (π : ℂ) * I) := by
    dsimp only [P0]
    rw [rectIntegral_const_mul]
    have hr0 := rectIntegral_inv_sub (a := -ε) (b := 1 + ε) (p := 0) (T := T)
      (by linarith) (by linarith) hT
    simp only [𝔎                  ] at hr0
    rw [hr0]
  -- Relate `rectIntegral F` to `rectIntegral (integrand x) - rectIntegral P1 - rectIntegral P0`
  have hF_bdry : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → F s = integrand x s - (P1 s + P0 s) := by
    intro s hs0 hs1
    dsimp only [F]
    rw [if_neg hs0, hF1_eq s hs0 hs1]
    ring
  have hcont_int : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ContinuousAt (integrand x) s := by
    intro s hs0 hs1
    have h1 : ContinuousAt (fun z : ℂ => riemannZeta z ^ 2) s :=
      (differentiableAt_riemannZeta hs1).continuousAt.pow 2
    have h2 : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z) s :=
      ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuousAt
    exact (h1.mul h2).div continuousAt_id hs0
  have hcont_P : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ContinuousAt (fun z => P1 z + P0 z) s := by
    intro s hs0 hs1
    exact (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)).continuousAt.add
      (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds hs0)).continuousAt
  have hne0_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 0 := fun σ h => by
    have := congrArg 𝒻          h; simp at this; linarith
  have hne1_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 1 := fun σ h => by
    have := congrArg 𝒻          h; simp at this; linarith
  have hne0_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 0 := fun σ h => by
    have := congrArg 𝒻          h; simp at this; linarith
  have hne1_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 1 := fun σ h => by
    have := congrArg 𝒻          h; simp at this; linarith
  have hne0_r : ∀ t : ℝ, (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
    have := congrArg 𝒬          h; simp at this; linarith
  have hne1_r : ∀ t : ℝ, (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := fun t h => by
    have := congrArg 𝒬          h; simp at this; linarith
  have hne0_l : ∀ t : ℝ, (((-ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
    have := congrArg 𝒬          h; simp at this; linarith
  have hne1_l : ∀ t : ℝ, (((-ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := fun t h => by
    have := congrArg 𝒬          h; simp at this; linarith
  have hrect_split : rectIntegral F (-ε) (1 + ε) T =
      rectIntegral (integrand x) (-ε) (1 + ε) T -
        (rectIntegral P1 (-ε) (1 + ε) T + rectIntegral P0 (-ε) (1 + ε) T) := by
    have hcongr : rectIntegral F (-ε) (1 + ε) T =
        rectIntegral (fun s => integrand x s - (P1 s + P0 s)) (-ε) (1 + ε) T := by
      unfold rectIntegral
      congr 1; congr 1; congr 1
      · exact intervalIntegral.integral_congr fun σ _ => hF_bdry _ (hne0_bot σ) (hne1_bot σ)
      · exact intervalIntegral.integral_congr fun σ _ => hF_bdry _ (hne0_top σ) (hne1_top σ)
      · congr 1; exact intervalIntegral.integral_congr fun t _ => hF_bdry _ (hne0_r t) (hne1_r t)
      · congr 1; exact intervalIntegral.integral_congr fun t _ => hF_bdry _ (hne0_l t) (hne1_l t)
    rw [hcongr]
    have hsub := rectIntegral_sub (f := integrand x) (g := fun s => P1 s + P0 s) (a := -ε) (b := 1 + ε) (T := T)
      ((continuous_iff_continuousAt.mpr fun σ => (hcont_int _ (hne0_bot σ) (hne1_bot σ)).comp
        (f := fun u : ℝ => (u : ℂ) + (-T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ => (hcont_P _ (hne0_bot σ) (hne1_bot σ)).comp
        (f := fun u : ℝ => (u : ℂ) + (-T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ => (hcont_int _ (hne0_top σ) (hne1_top σ)).comp
        (f := fun u : ℝ => (u : ℂ) + (T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ => (hcont_P _ (hne0_top σ) (hne1_top σ)).comp
        (f := fun u : ℝ => (u : ℂ) + (T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t => (hcont_int _ (hne0_r t) (hne1_r t)).comp
        (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t => (hcont_P _ (hne0_r t) (hne1_r t)).comp
        (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t => (hcont_int _ (hne0_l t) (hne1_l t)).comp
        (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t => (hcont_P _ (hne0_l t) (hne1_l t)).comp
        (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
    have hadd := rectIntegral_add (f := P1) (g := P0) (a := -ε) (b := 1 + ε) (T := T)
      ((continuous_iff_continuousAt.mpr fun σ =>
        (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds (hne1_bot σ))).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (-T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ =>
        (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds (hne0_bot σ))).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (-T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ =>
        (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds (hne1_top σ))).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ =>
        (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds (hne0_top σ))).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds (hne1_r t))).continuousAt.comp
          (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds (hne0_r t))).continuousAt.comp
          (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds (hne1_l t))).continuousAt.comp
          (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds (hne0_l t))).continuousAt.comp
          (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
    rw [hsub, hadd]
  have hrectG : rectIntegral (integrand x) (-ε) (1 + ε) T =
      (R1 + ((1 / 4 : ℝ) : ℂ)) * (2 * (π : ℂ) * I) := by
    linear_combination hrectF - hrect_split + hrectP1 + hrectP0
  set Ibot := ∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (-T : ℝ) * I)
  set Itop := ∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (T : ℝ) * I)
  set Ir := ∫ t : ℝ in (-T)..T, integrand x (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)
  set Il := ∫ t : ℝ in (-T)..T, integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)
  have hrectG' : Ibot - Itop + I * Ir - I * Il = (R1 + ((1 / 4 : ℝ) : ℂ)) * (2 * (π : ℂ) * I) :=
    hrectG
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast 𝒥.ne'          
  have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
  apply mul_left_cancel₀ h2πI
  change (2 * (π : ℂ) * I) * ((1 / (2 * (π : ℂ))) * Ir - R1 - (1 / (2 * (π : ℂ))) * Il) =
    (2 * (π : ℂ) * I) * (((1 / 4 : ℝ) : ℂ) - (1 / (2 * (π : ℂ) * I)) * Ibot + (1 / (2 * (π : ℂ) * I)) * Itop)
  field_simp [hπ, Complex.I_ne_zero]
  linear_combination hrectG'

/-- Conjugate symmetry on the left vertical segment `Re s = -ε`. -/
lemma left_vertical_eq_two_re {ε x T : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T, integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) =
    (((1 / π) * ∫ t : ℝ in (0 : ℝ)..T, (integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t => integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne0 : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
      have := congrArg 𝒬          h; simp at this; linarith
    have hne1 : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
      have := congrArg 𝒬          h; simp at this; linarith
    have h1 : ContinuousAt (fun z : ℂ => riemannZeta z ^ 2) (((-ε : ℝ) : ℂ) + (t : ℂ) * I) :=
      (differentiableAt_riemannZeta hne1).continuousAt.pow 2
    have h2 : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z) (((-ε : ℝ) : ℂ) + (t : ℂ) * I) :=
      ((hasDerivAt_id _).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuousAt
    exact ((h1.mul h2).div continuousAt_id hne0).comp
      (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
  have hconj : ∀ t : ℝ, g (-t) = conj (g t) := by
    intro t
    dsimp only [g, integrand]
    have harg : ((-ε : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = conj (((-ε : ℝ) : ℂ) + (t : ℂ) * I) := by
      apply 𝓢           <;> simp
    have hcpow : (x : ℂ) ^ (conj (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) =
        conj ((x : ℂ) ^ (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) := by
      rw [𝒿                           (Complex.ofReal_ne_zero.mpr hx.ne'),
          𝒿                           (Complex.ofReal_ne_zero.mpr hx.ne'),
          ← 𝕔               , map_mul, ← 𝓍                  hx.le, 𝕞                  ]
    rw [harg, riemannZeta_conj, hcpow, map_div₀, map_mul, map_pow]
  have hsplit : ∫ t : ℝ in (-T)..T, g t = (∫ t : ℝ in (-T)..0, g t) + (∫ t : ℝ in (0 : ℝ)..T, g t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)).symm
  have hneg : ∫ t : ℝ in (-T)..0, g t = ∫ t : ℝ in (0 : ℝ)..T, conj (g t) := by
    have h1 := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := T)
    simp only [neg_zero] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun t _ => hconj t
  have hsum : ∫ t : ℝ in (-T)..T, g t = 2 * ((∫ t : ℝ in (0 : ℝ)..T, (g t).re : ℝ) : ℂ) := by
    have hcont_conj : Continuous (fun t : ℝ => conj (g t)) := 𝕝.comp                       hcont
    rw [hsplit, hneg, ← intervalIntegral.integral_add
        (hcont_conj.intervalIntegrable 0 T) (hcont.intervalIntegrable 0 T)]
    have hadd : ∀ t : ℝ, conj (g t) + g t = 2 * ((g t).re : ℂ) := fun t => by
      rw [add_comm, 𝕟               , 𝓘                 , 𝓓                   ]
    simp_rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  change (1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, g t) =
    (((1 / π) * ∫ t : ℝ in (0 : ℝ)..T, (g t).re : ℝ) : ℂ)
  rw [hsum]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast 𝒥.ne'          
  rw [𝓘                 , 𝔒                 , 𝓗                 ]
  field_simp [hπ]

/-- Horizontal edge bound on `Im s = ±T(x)` from Phragmén-Lindelöf convexity. -/
lemma norm_horizontal_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 10000 ≤ x → ∀ sgn : ℝ, |sgn| = Tfun x →
      ‖∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        C * x ^ ((1 : ℝ) / 4 + ε) := by
  obtain ⟨Cζ, hCζ_pos, hCζ⟩ := norm_zeta_convexity hε hε8
  refine ⟨Cζ ^ 2, by positivity, fun x hx sgn hsgn => ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨hTlo, _, hT2, hxT⟩ := Tfun_bounds hx
  set T : ℝ := Tfun x
  have hT0 : 0 < T := by linarith
  have hle : ∀ σ ∈ 𝓴        (-ε) (1 + ε),
      ‖integrand x ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ (Cζ ^ 2 / 4) * x ^ ((1 : ℝ) / 4 + ε) := by
    intro σ hσ
    rw [𝔫              (by linarith)] at hσ
    have hσ1 : -ε ≤ σ := hσ.1.le
    have hσ2 : σ ≤ 1 + ε := hσ.2
    unfold integrand
    rw [norm_div, norm_mul, norm_pow, 𝒞                                   hx0]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
    have hζ := hCζ σ hσ1 hσ2 sgn (by linarith)
    rw [hsgn] at hζ
    have hζ2 : ‖riemannZeta ((σ : ℂ) + (sgn : ℝ) * I)‖ ^ 2 ≤ Cζ ^ 2 * T ^ (1 + ε - σ) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hζ 2
      rw [mul_pow, ← 𝓋                 (T ^ _), ← 𝓐             hT0.le] at hsq
      have hexp : (1 + ε - σ) / 2 * (2 : ℕ) = 1 + ε - σ := by push_cast; ring
      rwa [hexp] at hsq
    have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
      have := 𝓎                      ((σ : ℂ) + (sgn : ℝ) * I)
      simpa [hsgn] using this
    have hcomb : T ^ (1 + ε - σ) * x ^ σ / T = T ^ ε * (x / T) ^ σ := by
      rw [𝓚             hx0.le hT0.le, mul_div_right_comm, ← 𝕽                 hT0.ne',
          show 1 + ε - σ - 1 = ε - σ by ring, 𝓹             hT0]
      ring
    have hxT_pow : (x / T) ^ σ ≤ (x / T) ^ (1 + ε) :=
      𝒯                                hxT hσ2
    have hcancel : T ^ ε * (x / T) ^ (1 + ε) = x ^ (1 + ε) / T := by
      rw [𝓚             hx0.le hT0.le, 𝓣             hT0, 𝓙            ]
      have hTe : T ^ ε ≠ 0 := (𝕾                    hT0 ε).ne'
      field_simp [hTe, hT0.ne']
    have hfinal : x ^ (1 + ε) / T ≤ (1 / 4) * x ^ ((1 : ℝ) / 4 + ε) := by
      calc x ^ (1 + ε) / T
          ≤ x ^ (1 + ε) / (4 * x ^ ((3 : ℝ) / 4)) := by gcongr
        _ = (1 / 4) * (x ^ (1 + ε) / x ^ ((3 : ℝ) / 4)) := by ring
        _ = (1 / 4) * x ^ ((1 : ℝ) / 4 + ε) := by
            rw [← 𝓹             hx0]; congr 2; ring
    calc ‖riemannZeta ((σ : ℂ) + (sgn : ℝ) * I)‖ ^ 2 * x ^ σ / ‖(σ : ℂ) + (sgn : ℝ) * I‖
        ≤ (Cζ ^ 2 * T ^ (1 + ε - σ)) * x ^ σ / T := by gcongr
      _ = Cζ ^ 2 * (T ^ (1 + ε - σ) * x ^ σ / T) := by ring
      _ = Cζ ^ 2 * (T ^ ε * (x / T) ^ σ) := by rw [hcomb]
      _ ≤ Cζ ^ 2 * (T ^ ε * (x / T) ^ (1 + ε)) := by gcongr
      _ = Cζ ^ 2 * (x ^ (1 + ε) / T) := by rw [hcancel]
      _ ≤ Cζ ^ 2 * ((1 / 4) * x ^ ((1 : ℝ) / 4 + ε)) := by gcongr
      _ = (Cζ ^ 2 / 4) * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hlen : |(1 + ε) - (-ε)| ≤ 2 := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
  calc ‖∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (sgn : ℝ) * I)‖
      ≤ (Cζ ^ 2 / 4) * x ^ ((1 : ℝ) / 4 + ε) * |(1 + ε) - (-ε)| := hi
    _ ≤ (Cζ ^ 2 / 4) * x ^ ((1 : ℝ) / 4 + ε) * 2 := by gcongr
    _ ≤ Cζ ^ 2 * x ^ ((1 : ℝ) / 4 + ε) := by
        have : 0 ≤ Cζ ^ 2 * x ^ ((1 : ℝ) / 4 + ε) := by positivity
        linarith

/-- Uniform `O_ε(1)` bound for the `[0, 1]` piece of the left vertical integral. -/
lemma norm_left_unit_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∫ t : ℝ in (0 : ℝ)..1, (integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re| ≤ C := by
  let q : ℝ → ℂ := fun t =>
    riemannZeta (((-ε : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (((-ε : ℝ) : ℂ) + (t : ℂ) * I)
  have hcont : Continuous q := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne0 : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
      have := congrArg 𝒬          h; simp at this; linarith
    have hne1 : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
      have := congrArg 𝒬          h; simp at this; linarith
    have h1 : ContinuousAt (fun z : ℂ => riemannZeta z ^ 2 / z) (((-ε : ℝ) : ℂ) + (t : ℂ) * I) :=
      ((differentiableAt_riemannZeta hne1).continuousAt.pow 2).div continuousAt_id hne0
    exact h1.comp (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hle : ∀ t ∈ 𝓴        (0 : ℝ) 1,
      ‖(integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re‖ ≤ max M 0 + 1 := by
    intro t ht
    rw [𝔫              zero_le_one] at ht
    have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h1 : ‖(integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re‖ ≤
        ‖integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
      rw [𝓁               ]; exact 𝓈                      _
    have h2 : ‖integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ = ‖q t‖ * x ^ (-ε) := by
      have heq : integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I) =
          q t * (x : ℂ) ^ (((-ε : ℝ) : ℂ) + (t : ℂ) * I) := by
        unfold integrand; dsimp [q]; ring
      rw [heq, norm_mul, 𝒞                                   hx0]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
    have hpow : x ^ (-ε) ≤ 1 := 𝓉                                    hx (by linarith)
    have hqt : ‖q t‖ ≤ max M 0 + 1 := by linarith [hM t hmem, le_max_left M 0]
    calc ‖(integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re‖
        ≤ ‖integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ := h1
      _ = ‖q t‖ * x ^ (-ε) := h2
      _ ≤ (max M 0 + 1) * 1 := by gcongr
      _ = max M 0 + 1 := mul_one _
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa [𝓁               ] using hi

end
end DDP_H1

/- ========================================================================== -/
/- Section 6: Final theorem                                                   -/
/- ========================================================================== -/

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H1 := by
  intro ε hε hε8
  obtain ⟨Cper, hCper_pos, hCper⟩ := DDP_H1.perron_divisorSummatory_error hε hε8
  obtain ⟨Chor, hChor_pos, hChor⟩ := DDP_H1.norm_horizontal_le hε hε8
  obtain ⟨Cunit, hCunit_pos, hCunit⟩ := DDP_H1.norm_left_unit_le hε
  let Ctot : ℝ := Cper + 1 + Chor + Cunit
  apply Asymptotics.IsBigO.of_bound Ctot
  filter_upwards [𝕲                          (10000 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hx4 : 4 ≤ x := by linarith
  obtain ⟨hTlo, _, hT2, _⟩ := DDP_H1.Tfun_bounds hx
  set T : ℝ := DDP_H1.Tfun x
  have hT0 : 0 < T := by linarith
  have hpow1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
    𝓖                (by linarith) (by positivity)
  -- Continuity of the left vertical real integrand for splitting `∫ 0..T = ∫ 0..1 + ∫ 1..T`
  have hcont_re : Continuous (fun t : ℝ =>
      (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re) := by
    refine 𝓮.comp                     (continuous_iff_continuousAt.mpr fun t => ?_)
    have hne0 : ((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg 𝒬          h; simp at this; linarith
    have hne1 : ((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg 𝒬          h; simp at this; linarith
    have h1 : ContinuousAt (fun z : ℂ => riemannZeta z ^ 2) (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      (differentiableAt_riemannZeta hne1).continuousAt.pow 2
    have h2 : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z) (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      ((hasDerivAt_id _).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousAt
    exact ((h1.mul h2).div continuousAt_id hne0).comp
      (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  have hsplit_0T :
      ∫ t : ℝ in (0 : ℝ)..T, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      (∫ t : ℝ in (0 : ℝ)..1, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re) +
      (∫ t : ℝ in (1 : ℝ)..T, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_re.intervalIntegrable 0 1) (hcont_re.intervalIntegrable 1 T)).symm
  -- Assemble the complex identity
  have hper := hCper x hx4 T hTlo
  have hshift := DDP_H1.cauchy_shift_identity hε hx0 hT0
  have hsym := DDP_H1.left_vertical_eq_two_re hε hx0 (T := T)
  set Ir : ℂ := (1 / (2 * (Real.pi : ℂ))) *
    (∫ t : ℝ in (-T)..T, DDP_H1.integrand x (((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set Il : ℂ := (1 / (2 * (Real.pi : ℂ))) *
    (∫ t : ℝ in (-T)..T, DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set Ibot : ℂ := (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (∫ σ : ℝ in (-ε)..(1 + ε), DDP_H1.integrand x ((σ : ℂ) + (-T : ℝ) * Complex.I))
  set Itop : ℂ := (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (∫ σ : ℝ in (-ε)..(1 + ε), DDP_H1.integrand x ((σ : ℂ) + (T : ℝ) * Complex.I))
  set J01 : ℝ := (1 / Real.pi) *
    ∫ t : ℝ in (0 : ℝ)..1, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
  set J1T : ℝ := (1 / Real.pi) *
    ∫ t : ℝ in (1 : ℝ)..T, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
  have hIl_eq : Il = ((J01 + J1T : ℝ) : ℂ) := by
    rw [hsym, hsplit_0T]
    dsimp only [J01, J1T]
    push_cast
    ring
  have hmain_eq :
      ((DirichletDivisorProblem.divisorError x - J1T : ℝ) : ℂ) =
      ((DirichletDivisorProblem.divisorSummatory x : ℂ) - Ir) +
      (((1 / 4 : ℝ) : ℂ) - Ibot + Itop) + ((J01 : ℝ) : ℂ) := by
    unfold DirichletDivisorProblem.divisorError
    have hshift' : Ir - ((x * 𝒜        x + (2 * 𝓇                            - 1) * x : ℝ) : ℂ) - Il =
        ((1 / 4 : ℝ) : ℂ) - Ibot + Itop := hshift
    rw [hIl_eq] at hshift'
    push_cast at hshift' ⊢
    linear_combination hshift'
  have hnorm_lhs :
      ‖DirichletDivisorProblem.divisorError x - J1T‖ =
      ‖((DirichletDivisorProblem.divisorError x - J1T : ℝ) : ℂ)‖ := by
    rw [𝓏                ]
  -- Bound each of the four pieces
  have hb_per : ‖(DirichletDivisorProblem.divisorSummatory x : ℂ) - Ir‖ ≤
      Cper * x ^ ((1 : ℝ) / 4 + ε) := hper
  have hb_bot : ‖Ibot‖ ≤ (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) := by
    dsimp only [Ibot]
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, 𝒱                 ,
        𝒲                      𝒥.le          , 𝓛             , mul_one]
    have h1 := hChor x hx (-T) (by rw [abs_neg, abs_of_pos hT0])
    have hπ1 : (1 : ℝ) ≤ Real.pi := by linarith [𝒳               ]
    have hcoef : 1 / (2 * Real.pi) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    calc 1 / (2 * Real.pi) *
          ‖∫ σ : ℝ in (-ε)..(1 + ε), DDP_H1.integrand x ((σ : ℂ) + (-T : ℝ) * Complex.I)‖
        ≤ (1 / 2) * (Chor * x ^ ((1 : ℝ) / 4 + ε)) := by gcongr
      _ = (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hb_top : ‖Itop‖ ≤ (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) := by
    dsimp only [Itop]
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, 𝒱                 ,
        𝒲                      𝒥.le          , 𝓛             , mul_one]
    have h1 := hChor x hx T (abs_of_pos hT0)
    have hπ1 : (1 : ℝ) ≤ Real.pi := by linarith [𝒳               ]
    have hcoef : 1 / (2 * Real.pi) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    calc 1 / (2 * Real.pi) *
          ‖∫ σ : ℝ in (-ε)..(1 + ε), DDP_H1.integrand x ((σ : ℂ) + (T : ℝ) * Complex.I)‖
        ≤ (1 / 2) * (Chor * x ^ ((1 : ℝ) / 4 + ε)) := by gcongr
      _ = (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hb_unit : ‖((J01 : ℝ) : ℂ)‖ ≤ Cunit * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [𝓏                , 𝓁               ]
    dsimp only [J01]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have h1 := hCunit x (by linarith)
    have hπ1 : (1 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one 𝒥          ]; linarith [𝒳               ]
    calc (1 / Real.pi) * |∫ t : ℝ in (0 : ℝ)..1,
            (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re|
        ≤ 1 * Cunit := by gcongr
      _ = Cunit * 1 := by ring
      _ ≤ Cunit * x ^ ((1 : ℝ) / 4 + ε) := by gcongr
  have hb_quarter : ‖((1 / 4 : ℝ) : ℂ)‖ ≤ 1 * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [𝓏                , 𝓁               ]
    norm_num
    linarith
  have hmatch :
      DirichletDivisorProblem.divisorError x -
        (1 / Real.pi) *
          (∫ t in (1 : ℝ)..(2 * Real.pi * 𝒩         (((⌊𝒩         x⌋₊ : ℝ) + 1 / 2) * x)),
            (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
              (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) =
      DirichletDivisorProblem.divisorError x - J1T := by
    dsimp only [J1T, T, DDP_H1.Tfun, DDP_H1.integrand]
    simp only [𝓶                 ]
  rw [hmatch, hnorm_lhs, hmain_eq, 𝓁               , abs_of_nonneg (by positivity)]
  have htri1 := norm_add_le
    (((DirichletDivisorProblem.divisorSummatory x : ℂ) - Ir) + (((1 / 4 : ℝ) : ℂ) - Ibot + Itop))
    ((J01 : ℝ) : ℂ)
  have htri2 := norm_add_le
    ((DirichletDivisorProblem.divisorSummatory x : ℂ) - Ir)
    (((1 / 4 : ℝ) : ℂ) - Ibot + Itop)
  have htri3 := norm_add_le (((1 / 4 : ℝ) : ℂ) - Ibot) Itop
  have htri4 := norm_sub_le ((1 / 4 : ℝ) : ℂ) Ibot
  have hsumC :
      Cper * x ^ ((1 : ℝ) / 4 + ε) + 1 * x ^ ((1 : ℝ) / 4 + ε) +
        (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) + (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) +
        Cunit * x ^ ((1 : ℝ) / 4 + ε) =
      Ctot * x ^ ((1 : ℝ) / 4 + ε) := by
    dsimp only [Ctot]; ring
  linarith

