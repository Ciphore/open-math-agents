import OMAStatements.S_mo_334161
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝓎,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → 𝔴,LSeriesSummable_vonMangoldt → 𝔵
open Complex renaming exp → 𝒢,norm_real → 𝒬,im → 𝒱,norm_exp → 𝒲,continuous_ofReal → 𝒽,re → 𝓉,ofReal_re → 𝓗,ofReal_im → 𝓘,abs_re_le_norm → 𝓙,integral_boundary_rect_eq_zero_of_differentiableOn → 𝓥,mul_im → 𝓩,add_im → 𝓪,I_re → 𝓭,I_im → 𝓮,norm_I → 𝓶,ofReal_neg → 𝔀,mul_re → 𝔈,add_re → 𝔉,differentiable_exp → 𝔊,I_sq → 𝔐,abs_im_le_norm → 𝔓,ofReal_exp → 𝔡,zero_re → 𝕐,sq_norm → 𝕒,ofReal_zero → 𝕓,ofReal_sum → 𝕔,ofReal_natCast → 𝕖,ofReal_log → 𝕗,norm_ofNat → 𝕘,norm_natCast_cpow_of_pos → 𝕙,normSq_apply → 𝕚,ext → 𝕛,exp_neg → 𝕜,exp_add → 𝕝,differentiableOn_dslope → 𝕞,cpow_def_of_ne_zero → 𝕟,continuous_re → 𝕠,continuous_exp → 𝕡,analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt → 𝕢
open Finset renaming mem_filter → 𝒥,Icc → 𝒯,mem_Icc → 𝒳,card_le_card → 𝒶,prod_const → 𝓈,prod_le_prod → 𝓌,range → 𝓏,mem_powersetCard → 𝓖,mem_sdiff → 𝓦,mem_union_right → 𝓱,sum_range_succ → 𝓳,mem_union_left → 𝓴,mem_Ioc → 𝓸,mem_singleton → 𝓺,card_union_le → 𝓻,sum_le_sum_of_subset_of_nonneg → 𝓽,mem_range → 𝔂,card_le_card_of_injOn → 𝔅,min'_le → 𝔍,card_powersetCard → 𝔎,mem_of_mem_erase → 𝔒,sum_range_zero → 𝔗,mul_prod_erase → 𝔘,prod_le_prod' → 𝔛,inter_eq_left → 𝔜,insert_erase → 𝔟,sum_le_sum → 𝔨,card_sdiff → 𝔩,prod_pos → 𝔮,card_pos → 𝔯,mul_sum → 𝔲,sum_mul → 𝕣,sum_image → 𝕤,sum_const → 𝕥,sum_congr → 𝕦,singleton_union → 𝕧,single_le_sum → 𝕨,prod_singleton → 𝕩,prod_insert → 𝕪,prod_empty → 𝕫,one_lt_card → 𝕬,not_nonempty_iff_eq_empty → 𝕭,min'_mem → 𝕮,mem_singleton_self → 𝕯,mem_sigma → 𝕰,mem_insert_self → 𝕱,mem_insert_of_mem → 𝕲,mem_image → 𝕳,mem_biUnion → 𝕴,induction_on → 𝕵,dvd_prod_of_mem → 𝕶,card_sigma → 𝕷,card_erase_of_mem → 𝕸,card_eq_zero → 𝕹,card_eq_one → 𝕺,card_empty → 𝕻,card_biUnion_le → 𝕼,Ioc → 𝕽
open Function renaming update_of_ne → 𝓜,update → 𝓯,comp_apply → 𝓹,comp_def → 𝕏
open Nat renaming primeCounting → 𝒦,prod_primeFactors_of_squarefree → 𝒪,prime_of_mem_primeFactors → 𝒵,cast_nonneg → 𝒿,primeCounting_eq_primeCounting'_succ → 𝓀,cast_pos → 𝓁,mem_primeFactors → 𝓂,primesBelow_card_eq_primeCounting' → 𝓃,pos_of_ne_zero → 𝓇,mem_primesBelow → 𝓍,prime_of_mem_primesBelow → 𝓑,minFac_dvd → 𝓒,minFac_prime → 𝓓,primesLE_card_eq_primeCounting → 𝓚,factorial_pos → 𝓣,cast_prod → 𝓨,le_floor → 𝓫,dvd_of_mem_primeFactors → 𝓬,floor_le → 𝓵,one_le_iff_ne_zero → 𝓷,descFactorial_eq_factorial_mul_choose → 𝓼,cast_le → 𝓿,primesLE → 𝔃,lt_succ_of_le → 𝔄,mem_primesLE → 𝔇,cast_sub → 𝔞,ceil → 𝔥,minFac_le_of_dvd → 𝔧,sub_add_cancel → 𝔬,factorial_zero → 𝔭,factorial_one → 𝔱,cast_ne_zero → 𝔸,lt_succ_iff → 𝔾,floor_mono → 𝕀,factorial → 𝕄,floor_lt → 𝕊,cast_sum → 𝕌,cast_one → 𝕍
open Real renaming log → 𝒜,exp → 𝒞,norm_eq_abs → 𝒩,arctan → 𝒰,rpow_one → 𝒷,rpow_natCast → 𝒸,rpow_le_rpow_of_exponent_le → 𝒹,rpow_mul → 𝒻,log_pos → 𝒾,exp_pos → 𝓅,exp_le_exp → 𝓊,tendsto_log_atTop → 𝓐,log_nonneg → 𝓔,exp_add → 𝓠,rpow_lt_rpow → 𝓢,exp_zero → 𝓧,sqrt → 𝓰,exp_log → 𝓲,rpow_add → 𝔁,sum_le_exp_of_nonneg → 𝔑,log_rpow → 𝔔,log_le_iff_le_exp → 𝔚,rpow_pos_of_pos → 𝔣,rpow_def_of_pos → 𝔤,rpow_le_rpow → 𝔫,log_le_log → 𝔶,arctan_neg → 𝔷,exp_bound → 𝔹,sq_sqrt → 𝕁,log_div → 𝕂,dist_eq → 𝕃,pi_pos → 𝕆,tendsto_exp_atBot → 𝕾,sqrt_pos → 𝕿,sqrt_ne_zero' → 𝖀,sqrt_eq_rpow → 𝖁,rpow_neg → 𝖂,rpow_lt_rpow_of_exponent_lt → 𝖃,one_le_rpow → 𝖄,mul_rpow → 𝖅,log_sqrt → 𝖆,log_prod → 𝖇,log_one → 𝖈,log_le_sub_one_of_pos → 𝖉,le_log_iff_exp_le → 𝖊,exp_neg → 𝖋,exp_nat_mul → 𝖌,continuous_exp → 𝖍,continuousAt_log → 𝖎,arctan_one → 𝖏,arctan_inv_of_pos → 𝖐
open Set renaming uIcc_of_le → 𝒴,uIoc_of_le → 𝓆,uIcc → 𝓋,mem_Ioi → 𝓛,mem_Ici → 𝓾,uIoc → 𝔏,indicator → 𝔖,indicator_of_notMem → 𝔙,mem_singleton_iff → 𝔢,indicator_of_mem → 𝔦,Ioi_subset_Ioi → 𝔪,diff_eq_empty → 𝔰


open OMA.S_mo_334161
open Filter Topology MeasureTheory Complex Set
open scoped Chebyshev ArithmeticFunction.vonMangoldt Nat.Prime

namespace OMA.P_mo_334161

private lemma hasDerivAt_arctan_div (a : ℝ) (ha : 0 < a) (y : ℝ) :
    HasDerivAt (fun t : ℝ => 𝒰           (t / a)) (a / (y ^ 2 + a ^ 2)) y := by
  have hpos : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
  have h1 := ((hasDerivAt_id y).div_const a).arctan
  refine h1.congr_deriv ?_
  simp only [id_eq]
  have e1 : 1 + (y / a) ^ 2 = (y ^ 2 + a ^ 2) / a ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 ha.ne'), add_mul, one_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    ring
  rw [e1, one_div_div, div_mul_div_comm, mul_one,
    div_eq_div_iff (mul_ne_zero hpos.ne' ha.ne') hpos.ne']
  ring

private lemma inv_aux (A Y D : ℂ) (hD : D ≠ 0) (h : Y ^ 2 + A ^ 2 = D) :
    (A + Y * I) * (A / D + -Y / D * I) = 1 := by
  have e : (A + Y * I) * (A / D + -Y / D * I) = (Y ^ 2 + A ^ 2 - Y ^ 2 * (I ^ 2 + 1)) / D := by
    ring
  rw [e, 𝔐           , neg_add_cancel, mul_zero, sub_zero, h, div_self hD]

/-! ### Part 1: Rectangular Newman Tauberian Theorem -/

private lemma integral_inv_rect (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) +
      I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) =
      2 * Real.pi * I := by
  have h_bot_top :
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) =
        ((2 * (𝒰           1 + 𝒰           (δ / R)) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub]
    · have h_eq : ∀ x : ℝ, ((x : ℂ) - R * I)⁻¹ - ((x : ℂ) + R * I)⁻¹ =
          ((2 * R / (x ^ 2 + R ^ 2) : ℝ) : ℂ) * I := by
        intro x
        have h1 : (x : ℂ) - R * I ≠ 0 := by
          intro h
          have := congr_arg 𝒱          h
          simp at this
          linarith
        have h2 : (x : ℂ) + R * I ≠ 0 := by
          intro h
          have := congr_arg 𝒱          h
          simp at this
          linarith
        have h3 : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
          have : ((x ^ 2 + R ^ 2 : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < x ^ 2 + R ^ 2).ne'
          simpa using this
        rw [inv_sub_inv h1 h2]
        push_cast
        rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1 h2) h3]
        linear_combination (2 * (R : ℂ) ^ 3 * I) * 𝔐           
      simp_rw [h_eq]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
      congr 1
      norm_cast
      have hderiv : ∀ x ∈ 𝓋        (-δ) R,
          HasDerivAt (fun t : ℝ => 2 * 𝒰           (t / R)) (2 * R / (x ^ 2 + R ^ 2)) x := by
        intro x _
        have h2 := (hasDerivAt_arctan_div R hR x).const_mul 2
        refine h2.congr_deriv ?_
        ring
      have hint : IntervalIntegrable (fun x : ℝ => 2 * R / (x ^ 2 + R ^ 2)) volume (-δ) R := by
        refine ContinuousOn.intervalIntegrable ?_
        refine Continuous.continuousOn ?_
        exact continuous_const.div (by fun_prop) (fun x => by positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      rw [div_self hR.ne', neg_div, 𝔷              ]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
      intro h
      have := congr_arg 𝒱          h
      simp at this
      linarith
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
      intro h
      have := congr_arg 𝒱          h
      simp at this
      linarith
  have h_vert : ∀ a : ℝ, 0 < a →
      I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + y * I)⁻¹) =
        ((2 * 𝒰           (R / a) : ℝ) : ℂ) * I := by
    intro a ha
    have h_eq : ∀ y : ℝ, ((a : ℂ) + y * I)⁻¹ =
        ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + a ^ 2) : ℝ) : ℂ) * I := by
      intro y
      have h1 : (a : ℂ) + y * I ≠ 0 := by
        intro h
        have := congr_arg 𝓉          h
        simp at this
        linarith
      have h2 : (y : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
        have : ((y ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < y ^ 2 + a ^ 2).ne'
        simpa using this
      apply inv_eq_of_mul_eq_one_right
      push_cast
      exact inv_aux _ _ _ h2 rfl
    simp_rw [h_eq]
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal]
      have h_odd : ∫ y : ℝ in (-R)..R, (-y / (y ^ 2 + a ^ 2)) = 0 := by
        have hd : ∀ y ∈ 𝓋        (-R) R,
            HasDerivAt (fun t : ℝ => -(1 / 2) * 𝒜        (t ^ 2 + a ^ 2))
              (-y / (y ^ 2 + a ^ 2)) y := by
          intro y _
          have hpos : y ^ 2 + a ^ 2 ≠ 0 := by positivity
          have h1 := ((hasDerivAt_pow 2 y).add_const (a ^ 2)).log hpos
          have h2 := h1.const_mul (-(1 / 2 : ℝ))
          refine h2.congr_deriv ?_
          have e : ((2 : ℕ) : ℝ) * y ^ (2 - 1) = 2 * y := by norm_num
          first | (rw [e]; ring) | (norm_num <;> ring)
        have hint : IntervalIntegrable (fun y : ℝ => -y / (y ^ 2 + a ^ 2)) volume (-R) R :=
          (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)).continuousOn.intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        simp
      rw [h_odd]
      simp only [𝕓                  , zero_mul, add_zero]
      have h_even : ∫ y : ℝ in (-R)..R, (a / (y ^ 2 + a ^ 2)) = 2 * 𝒰           (R / a) := by
        have hd : ∀ y ∈ 𝓋        (-R) R,
            HasDerivAt (fun t : ℝ => 𝒰           (t / a)) (a / (y ^ 2 + a ^ 2)) y := by
          intro y _
          exact hasDerivAt_arctan_div a ha y
        have hint : IntervalIntegrable (fun y : ℝ => a / (y ^ 2 + a ^ 2)) volume (-R) R :=
          (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)).continuousOn.intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        rw [neg_div, 𝔷              ]
        ring
      rw [h_even]
      ring
    · exact (𝒽.comp                        
        (continuous_const.div (by fun_prop) (fun y => by positivity))).continuousOn.intervalIntegrable
    · exact ((𝒽.comp                        
        ((by fun_prop : Continuous fun y : ℝ => -y).div (by fun_prop) (fun y => by positivity))).mul
        continuous_const).continuousOn.intervalIntegrable
  have h_right := h_vert R hR
  have h_left : - (I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹)) =
      ((2 * 𝒰           (R / δ) : ℝ) : ℂ) * I := by
    have h_neg : ∀ y : ℝ, ((-δ : ℂ) + y * I)⁻¹ = - (((δ : ℂ) + (-y : ℝ) * I)⁻¹) := by
      intro y
      have : (-δ : ℂ) + (y : ℂ) * I = - ((δ : ℂ) + ((-y : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [this, inv_neg]
    simp_rw [h_neg]
    rw [intervalIntegral.integral_neg, mul_neg, neg_neg]
    have h_sub := intervalIntegral.integral_comp_neg (f := fun y : ℝ => ((δ : ℂ) + y * I)⁻¹)
      (a := -R) (b := R)
    simp only [neg_neg] at h_sub
    rw [h_sub]
    exact h_vert δ hδ
  have h_sum :
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) +
        I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) -
        I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) =
      ((∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹)) +
        (I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹)) +
        (- (I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹))) := by ring
  rw [h_sum, h_bot_top, h_right, h_left, div_self hR.ne']
  have harctan : 𝒰           (δ / R) + 𝒰           (R / δ) = Real.pi / 2 := by
    have h1 : δ / R = (R / δ)⁻¹ := by field_simp [hδ.ne', hR.ne']
    rw [h1, 𝖐                      (div_pos hR hδ)]
    ring
  have h1 : 𝒰           1 = Real.pi / 4 := 𝖏              
  have hreal : (2 * (𝒰           1 + 𝒰           (δ / R)) +
      2 * 𝒰           1 + 2 * 𝒰           (R / δ) : ℝ) = 2 * Real.pi := by
    linarith
  calc ((2 * (𝒰           1 + 𝒰           (δ / R)) : ℝ) : ℂ) * I +
        ((2 * 𝒰           1 : ℝ) : ℂ) * I +
        ((2 * 𝒰           (R / δ) : ℝ) : ℂ) * I
      = (((2 * (𝒰           1 + 𝒰           (δ / R)) +
          2 * 𝒰           1 + 2 * 𝒰           (R / δ) : ℝ) : ℂ)) * I := by
        push_cast; ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * I := by rw [hreal]
    _ = 2 * Real.pi * I := by push_cast; ring

private lemma cauchy_rect_origin {F : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {U : Set ℂ} (hU : IsOpen U) (hrect : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U)
    (hF : DifferentiableOn ℂ F U) :
    2 * Real.pi * I * F 0 =
      (∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      I * (∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I)) := by
  have h0_mem : (0 : ℂ) ∈ U := hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simp; first | linarith | (constructor <;> linarith)⟩
  have hdslope : DifferentiableOn ℂ (dslope F 0) U :=
    (𝕞                               (hU.mem_nhds h0_mem)).mpr hF
  have hrect' : 𝓋        (-δ) R ×ℂ 𝓋        (-R) R ⊆ U := by
    rw [𝒴              (by linarith), 𝒴              (by linarith)]
    exact hrect
  have hcg := 𝓥                                                          (dslope F 0)
    ((-δ : ℝ) + (-R : ℝ) * I) ((R : ℝ) + (R : ℝ) * I) (by
      simpa using hdslope.mono hrect')
  simp only [𝔉             , 𝓗                , 𝔈             , 𝓭           , mul_zero,
    𝓘                , 𝓮           , mul_one, sub_zero, add_zero, 𝓪             ,
    𝓩             , zero_add, smul_eq_mul] at hcg
  simp only [𝔀                 , neg_mul, ← sub_eq_add_neg] at hcg
  have h_on_nz : ∀ z : ℂ, z ≠ 0 → dslope F 0 z = F z / z - F 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]
  have hcont_F : ContinuousOn F U := hF.continuousOn
  have h_bot : ∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) - R * I) =
      (∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I)) -
        F 0 * (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) := by
    have heq : ∀ x : ℝ, dslope F 0 ((x : ℂ) - R * I) =
        F (x - R * I) / (x - R * I) - F 0 * ((x : ℂ) - R * I)⁻¹ := fun x =>
      h_on_nz _ (fun h => by have := congr_arg 𝒱          h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun x : ℝ => (x : ℂ) - R * I) (𝓋        (-δ) R) U := by
        intro x hx
        rw [𝒴              (by linarith)] at hx
        exact hrect ⟨by simpa using hx, by simp; first | linarith | (constructor <;> linarith)⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun x _ h => by have := congr_arg 𝒱          h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun x h => by have := congr_arg 𝒱          h; simp at this; linarith)).continuousOn)
  have h_top : ∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) + R * I) =
      (∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I)) -
        F 0 * (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) := by
    have heq : ∀ x : ℝ, dslope F 0 ((x : ℂ) + R * I) =
        F (x + R * I) / (x + R * I) - F 0 * ((x : ℂ) + R * I)⁻¹ := fun x =>
      h_on_nz _ (fun h => by have := congr_arg 𝒱          h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun x : ℝ => (x : ℂ) + R * I) (𝓋        (-δ) R) U := by
        intro x hx
        rw [𝒴              (by linarith)] at hx
        exact hrect ⟨by simpa using hx, by simp; first | linarith | (constructor <;> linarith)⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun x _ h => by have := congr_arg 𝒱          h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun x h => by have := congr_arg 𝒱          h; simp at this; linarith)).continuousOn)
  have h_right : ∫ y : ℝ in (-R)..R, dslope F 0 ((R : ℂ) + y * I) =
      (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        F 0 * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) := by
    have heq : ∀ y : ℝ, dslope F 0 ((R : ℂ) + y * I) =
        F (R + y * I) / (R + y * I) - F 0 * ((R : ℂ) + y * I)⁻¹ := fun y =>
      h_on_nz _ (fun h => by have := congr_arg 𝓉          h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun y : ℝ => (R : ℂ) + y * I) (𝓋        (-R) R) U := by
        intro y hy
        rw [𝒴              (by linarith)] at hy
        exact hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun y _ h => by have := congr_arg 𝓉          h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun y h => by have := congr_arg 𝓉          h; simp at this; linarith)).continuousOn)
  have h_left : ∫ y : ℝ in (-R)..R, dslope F 0 ((-δ : ℂ) + y * I) =
      (∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I)) -
        F 0 * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) := by
    have heq : ∀ y : ℝ, dslope F 0 ((-δ : ℂ) + y * I) =
        F (-δ + y * I) / (-δ + y * I) - F 0 * ((-δ : ℂ) + y * I)⁻¹ := fun y =>
      h_on_nz _ (fun h => by have := congr_arg 𝓉          h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun y : ℝ => (-δ : ℂ) + y * I) (𝓋        (-R) R) U := by
        intro y hy
        rw [𝒴              (by linarith)] at hy
        exact hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun y _ h => by have := congr_arg 𝓉          h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun y h => by have := congr_arg 𝓉          h; simp at this; linarith)).continuousOn)
  have hcg' :
      (∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) - R * I)) -
      (∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) + R * I)) +
      I * (∫ y : ℝ in (-R)..R, dslope F 0 ((R : ℂ) + y * I)) -
      I * (∫ y : ℝ in (-R)..R, dslope F 0 ((-δ : ℂ) + y * I)) = 0 := by
    first
      | exact hcg
      | simpa [sub_eq_add_neg] using hcg
  rw [h_bot, h_top, h_right, h_left] at hcg'
  have hinv := integral_inv_rect δ R hδ hR
  linear_combination -hcg' - F 0 * hinv

private lemma differentiable_laplace_trunc {f : ℝ → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ t ≥ 0, |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ t in (0 : ℝ)..T, (f t : ℂ) * 𝒢           (-z * t)) := by
  intro z₀
  let s : Set ℂ := Metric.ball z₀ 1
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * 𝒢           (-z * t)
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * (f t : ℂ) * 𝒢           (-z * t)
  let M : ℝ := (|B| + 1) * (T + 1) * 𝒞        ((‖z₀‖ + 1) * T)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (𝔏        0 T)) := by
    intro z
    exact (𝒽.comp_aestronglyMeasurable                         hf_meas.restrict).mul
      (by fun_prop : Continuous fun t : ℝ => 𝒢           (-z * t)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)) (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [𝓆              hT] at ht
    simp only [F, norm_mul, 𝒬                , 𝒩               , 𝒲               ]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      have h1 : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
      rw [h1]
      have h2 : -z₀.re ≤ ‖z₀‖ := le_trans (neg_le_abs _) (𝓙                      z₀)
      calc -z₀.re * t ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right h2 ht.1.le
        _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bound t ht.1.le)
    calc |f t| * 𝒞        (-z₀ * (t : ℂ)).re
        ≤ B * 𝒞        (‖z₀‖ * T) :=
          mul_le_mul (hf_bound t ht.1.le) (𝓊.mpr               hre) (𝓅            _).le hB0
      _ ≤ (|B| + 1) * (T + 1) * 𝒞        ((‖z₀‖ + 1) * T) := by
          have hB1 : B ≤ (|B| + 1) * (T + 1) := by
            nlinarith [mul_nonneg (abs_nonneg B) hT, le_abs_self B, abs_nonneg B]
          have hexp : 𝒞        (‖z₀‖ * T) ≤ 𝒞        ((‖z₀‖ + 1) * T) :=
            𝓊.mpr               (by nlinarith [norm_nonneg z₀])
          exact mul_le_mul hB1 hexp (𝓅            _).le (by positivity)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (𝔏        0 T)) := by
    exact ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).aestronglyMeasurable.mul
      (𝒽.comp_aestronglyMeasurable                         hf_meas.restrict)).mul
      (by fun_prop : Continuous fun t : ℝ => 𝒢           (-z₀ * t)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ 𝔏        0 T → ∀ z ∈ s, ‖F' z t‖ ≤ M := by
    filter_upwards with t ht z hz
    rw [𝓆              hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := Metric.mem_ball.mp hz
      have htri := norm_sub_norm_le z z₀
      rw [dist_eq_norm] at this
      linarith
    simp only [F', norm_mul, norm_neg, 𝒬                , 𝒩               , 𝒲               ]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [h1]
      have h2 : -z.re ≤ ‖z₀‖ + 1 :=
        le_trans (le_trans (neg_le_abs _) (𝓙                      z)) hz_norm
      calc -z.re * t ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right h2 ht.1.le
        _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have hft : |f t| ≤ |B| + 1 := le_trans (hf_bound t ht.1.le) (by linarith [le_abs_self B])
    have ht_abs : |t| ≤ T + 1 := by rw [abs_of_pos ht.1]; linarith [ht.2]
    calc |t| * |f t| * 𝒞        (-z * (t : ℂ)).re
        ≤ (T + 1) * (|B| + 1) * 𝒞        ((‖z₀‖ + 1) * T) := by
          gcongr
      _ = M := by ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ 𝔏        0 T → ∀ z ∈ s,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards with t _ z _
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      have h0 := (hasDerivAt_id z).neg.mul_const (t : ℂ)
      refine h0.congr_deriv ?_
      ring
    have h2 := (h1.cexp).const_mul (f t : ℂ)
    refine h2.congr_deriv ?_
    show _ = -(t : ℂ) * (f t : ℂ) * 𝒢           (-z * t)
    ring
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  exact hres.2.differentiableAt

private lemma norm_quad_factor_horiz {x R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have heq : 1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2 =
      ((x : ℂ) / (R : ℂ) ^ 2) * ((x : ℂ) + 2 * (s * R : ℝ) * I) := by
    field_simp [hR_ne]
    push_cast
    have : ((s : ℂ) ^ 2) = 1 := by exact_mod_cast hs2
    ring_nf
    simp [𝔐           , this]
  rw [heq, norm_mul, norm_div, norm_pow, 𝒬                , 𝒬                ,
    𝒩               , 𝒩               , abs_of_pos hR]
  have hnorm : ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖2 * (s * R : ℝ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |s * R| := by
          simp [𝒬                , 𝒩               , norm_mul]
      _ = |x| + 2 * R := by
          rw [abs_mul, abs_of_pos hR]
          have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
          rw [this, one_mul]
      _ ≤ R + 2 * R := by linarith
      _ = 3 * R := by ring
  calc |x| / R ^ 2 * ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖
      ≤ |x| / R ^ 2 * (3 * R) := by gcongr
    _ = 3 * |x| / R := by field_simp [hR.ne']

private lemma norm_quad_factor_vert {y R : ℝ} (hR : 0 < R) (hy : |y| ≤ R) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ‖1 + ((s * R : ℝ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm_z : ‖((s * R : ℝ) : ℂ) + y * I‖ ≤ 2 * R := by
    calc ‖((s * R : ℝ) : ℂ) + y * I‖
        ≤ ‖((s * R : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |s * R| + |y| := by simp [𝒬                , 𝒩               ]
      _ = R + |y| := by rw [abs_mul, hs_abs, one_mul, abs_of_pos hR]
      _ ≤ 2 * R := by linarith
  have hsq : ‖((s * R : ℝ) : ℂ) + y * I‖ ^ 2 ≤ 2 * R ^ 2 := by
    rw [𝕒              , 𝕚                   ]
    simp only [𝔉             , 𝓗                , 𝔈             , 𝓭           , mul_zero,
      𝓘                , 𝓮           , mul_one, sub_zero, add_zero, 𝓪             ,
      𝓩             , zero_add]
    have h1 : (s * R) * (s * R) = R ^ 2 := by
      rcases hs with rfl | rfl <;> ring
    have h2 : y * y ≤ R ^ 2 := by nlinarith [abs_le.mp hy]
    linarith
  calc ‖1 + (((s * R : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖
      ≤ ‖(1 : ℂ)‖ + ‖(((s * R : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖((s * R : ℝ) : ℂ) + y * I‖ ^ 2 / R ^ 2 := by
        simp [norm_div, norm_pow, 𝒬                , 𝒩               , abs_of_pos hR]
    _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
    _ = 3 := by field_simp [hR.ne']; ring

set_option maxHeartbeats 4000000 in
private lemma newman_tauberian {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ t ≥ 0, |f t| ≤ B)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hU_half : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re →
      g z = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * 𝒢           (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (24 * B / (Real.pi * ε))
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  -- Compact vertical segment {0} x [-R, R] lies in open U, so some [-δ, 0] x [-R, R] ⊆ U
  have hK_compact : IsCompact (Set.Icc (0 : ℝ) 0 ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) 0 ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    exact hU_half (by simpa using hz.1.1)
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_compact.exists_thickening_subset_open hU hK_sub
  let δ : ℝ := min (r / 2) R
  have hδ_pos : 0 < δ := lt_min (by positivity) hR_pos
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_half hre
    · push Not at hre
      apply hr_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℝ) + z.im * I, ⟨by simp, by simpa using hz.2⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : z - ((0 : ℝ) + z.im * I) = (z.re : ℂ) := by
        apply 𝕛           <;> simp
      rw [hsub, 𝒬                , 𝒩               , abs_of_neg hre]
      have h1 : -δ ≤ z.re := hz.1.1
      have h2 : δ ≤ r / 2 := min_le_left _ _
      linarith
  -- Bound |g(z) * (1 + z^2 / R^2) / z| on the 3 left edges of [-δ, 0] x [-R, R]
  let Q : ℂ → ℂ := fun z => g z * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hQ_cont : ContinuousOn Q ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
    refine ((hg_diff.continuousOn.mono (diff_subset.trans hrect_sub)).mul
      (by fun_prop : Continuous fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).continuousOn).div
      continuousOn_id (fun z hz => hz.2)
  have h_edge_bound : ∃ M : ℝ, 0 < M ∧
      (∀ y ∈ Set.Icc (-R) R, ‖Q ((-δ : ℂ) + y * I)‖ ≤ M) ∧
      (∀ x ∈ Set.Icc (-δ) 0, ‖Q ((x : ℂ) + R * I)‖ ≤ M) ∧
      (∀ x ∈ Set.Icc (-δ) 0, ‖Q ((x : ℂ) - R * I)‖ ≤ M) := by
    have h1 : IsCompact ((fun y : ℝ => ‖Q ((-δ : ℂ) + y * I)‖) '' Set.Icc (-R) R) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro y hy
      refine ⟨⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩, ?_⟩
      intro h; have := congr_arg 𝓉          h; simp at this; linarith
    have h2 : IsCompact ((fun x : ℝ => ‖Q ((x : ℂ) + R * I)‖) '' Set.Icc (-δ) 0) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro x hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]),
        by simp; first | linarith | (constructor <;> linarith)⟩, ?_⟩
      intro h; have := congr_arg 𝒱          h; simp at this; linarith
    have h3 : IsCompact ((fun x : ℝ => ‖Q ((x : ℂ) - R * I)‖) '' Set.Icc (-δ) 0) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro x hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]),
        by simp; first | linarith | (constructor <;> linarith)⟩, ?_⟩
      intro h; have := congr_arg 𝒱          h; simp at this; linarith
    obtain ⟨M1, hM1⟩ := h1.isBounded.subset_closedBall 0
    obtain ⟨M2, hM2⟩ := h2.isBounded.subset_closedBall 0
    obtain ⟨M3, hM3⟩ := h3.isBounded.subset_closedBall 0
    refine ⟨max 1 (max M1 (max M2 M3)), by positivity, ?_, ?_, ?_⟩
    · intro y hy
      have := hM1 (mem_image_of_mem _ hy)
      rw [Metric.mem_closedBall, dist_zero_right, 𝒩               , abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    · intro x hx
      have := hM2 (mem_image_of_mem _ hx)
      rw [Metric.mem_closedBall, dist_zero_right, 𝒩               , abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · intro x hx
      have := hM3 (mem_image_of_mem _ hx)
      rw [Metric.mem_closedBall, dist_zero_right, 𝒩               , abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨M, hM_pos, hM_left, hM_top, hM_bot⟩ := h_edge_bound
  -- Choose T₀ large enough so 2 R M exp(-T δ) + 2 M / T < π ε
  have h_small : ∀ᶠ T : ℝ in atTop, 2 * R * M * 𝒞        (-T * δ) + 2 * M / T < Real.pi * ε := by
    have h1 : Tendsto (fun T : ℝ => 2 * R * M * 𝒞        (-T * δ)) atTop (𝓝 0) := by
      have ht : Tendsto (fun T : ℝ => -T * δ) atTop atBot := by
        have h0 : Tendsto (fun T : ℝ => T * δ) atTop atTop :=
          tendsto_id.atTop_mul_const hδ_pos
        refine (tendsto_neg_atTop_atBot.comp h0).congr (fun T => ?_)
        simp
      simpa using (𝕾.comp                      ht).const_mul (2 * R * M)
    have h2 : Tendsto (fun T : ℝ => 2 * M / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun T : ℝ => 2 * R * M * 𝒞        (-T * δ) + 2 * M / T) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact h3.eventually (gt_mem_nhds (by positivity))
  rw [eventually_atTop] at h_small
  obtain ⟨T₀, hT₀⟩ := h_small
  refine ⟨max 1 T₀, fun T hT => ?_⟩
  have hT_pos : 0 < T := by linarith [le_max_left 1 T₀]
  have hT_ge : T₀ ≤ T := le_trans (le_max_right 1 T₀) hT
  have hT_small := hT₀ T hT_ge
  let gT : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..T, (f t : ℂ) * 𝒢           (-z * t)
  have hgT_diff : Differentiable ℂ gT := differentiable_laplace_trunc hf_meas hf_bound hT_pos.le
  let F : ℂ → ℂ := fun z => (g z - gT z) * 𝒢           (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hF_diff : DifferentiableOn ℂ F U := by
    refine ((hg_diff.sub hgT_diff.differentiableOn).mul ?_).mul ?_
    · exact (𝔊.comp                          (differentiable_id.const_mul (T : ℂ))).differentiableOn
    · exact (by fun_prop : Differentiable ℂ fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).differentiableOn
  have hF0 : F 0 = g 0 - ∫ t in (0 : ℝ)..T, (f t : ℂ) := by
    simp [F, gT]
  -- Bound on tail integral for Re(z) > 0
  have h_tail_bound : ∀ z : ℂ, 0 < z.re → ‖(g z - gT z) * 𝒢           (T * z)‖ ≤ B / z.re := by
    intro z hz
    have hint_Ioi : IntegrableOn (fun t : ℝ => (f t : ℂ) * 𝒢           (-z * t)) (Set.Ioi 0) volume := by
      have hexp_int : IntegrableOn (fun t : ℝ => B * 𝒞        (-z.re * t)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul B
      refine hexp_int.mono' ((𝒽.comp_aestronglyMeasurable                         hf_meas.restrict).mul
        (by fun_prop : Continuous fun t : ℝ => 𝒢           (-z * t)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [norm_mul, 𝒬                , 𝒩               , 𝒲               ]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
      gcongr
      exact hf_bound t ht.le
    have hsplit : g z - gT z = ∫ t in Set.Ioi T, (f t : ℂ) * 𝒢           (-z * t) := by
      rw [hg_eq z hz]
      have h1 : gT z = ∫ t in Set.Ioc 0 T, (f t : ℂ) * 𝒢           (-z * t) :=
        intervalIntegral.integral_of_le hT_pos.le
      rw [h1]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_Ioi.mono_set (Set.Ioc_subset_Ioi_self))
        (hint_Ioi.mono_set (𝔪                  hT_pos.le))]
      ring
    rw [hsplit, norm_mul, 𝒲               ]
    have hre_Tz : ((T : ℂ) * z).re = T * z.re := by simp
    rw [hre_Tz]
    have hint_norm : ‖∫ t in Set.Ioi T, (f t : ℂ) * 𝒢           (-z * t)‖ ≤
        ∫ t in Set.Ioi T, B * 𝒞        (-z.re * t) := by
      calc ‖∫ t in Set.Ioi T, (f t : ℂ) * 𝒢           (-z * t)‖
          ≤ ∫ t in Set.Ioi T, ‖(f t : ℂ) * 𝒢           (-z * t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi T, B * 𝒞        (-z.re * t) := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
            · exact (hint_Ioi.mono_set (𝔪                  hT_pos.le)).norm
            · exact (integrableOn_exp_mul_Ioi (by linarith) T).const_mul B
            · intro t ht
              simp only [norm_mul, 𝒬                , 𝒩               , 𝒲               ]
              have : (-z * (t : ℂ)).re = -z.re * t := by simp
              rw [this]
              gcongr
              exact hf_bound t (le_trans hT_pos.le ht.le)
    have heval : ∫ t in Set.Ioi T, B * 𝒞        (-z.re * t) = B * 𝒞        (-z.re * T) / z.re := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) T]
      ring
    calc ‖∫ t in Set.Ioi T, (f t : ℂ) * 𝒢           (-z * t)‖ * 𝒞        (T * z.re)
        ≤ (B * 𝒞        (-z.re * T) / z.re) * 𝒞        (T * z.re) := by
          gcongr
          rw [← heval]; exact hint_norm
      _ = B / z.re * (𝒞        (-z.re * T) * 𝒞        (T * z.re)) := by ring
      _ = B / z.re := by
          rw [← 𝓠           , show -z.re * T + T * z.re = 0 by ring, 𝓧            , mul_one]
  -- Bound on gT(z) * exp(T z) for Re(z) < 0
  have h_head_bound : ∀ z : ℂ, z.re < 0 → ‖gT z * 𝒢           (T * z)‖ ≤ B / (-z.re) := by
    intro z hz
    rw [norm_mul, 𝒲               ]
    have hre_Tz : ((T : ℂ) * z).re = T * z.re := by simp
    rw [hre_Tz]
    have h1 : ‖gT z‖ ≤ ∫ t in (0 : ℝ)..T, B * 𝒞        (-z.re * t) := by
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hT_pos.le
        (f := fun t : ℝ => (f t : ℂ) * 𝒢           (-z * t))
      refine le_trans hle ?_
      refine intervalIntegral.integral_mono_on hT_pos.le ?_ ?_ ?_
      · exact (intervalIntegrable_iff.mpr (by
          rw [𝓆              hT_pos.le]
          refine (Integrable.norm ?_)
          refine Integrable.mono' (integrableOn_const (C := B * 𝒞        (-z.re * T)) (hs := measure_Ioc_lt_top.ne))
            ((𝒽.comp_aestronglyMeasurable                         hf_meas.restrict).mul
              (by fun_prop : Continuous fun t : ℝ => 𝒢           (-z * t)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp only [norm_mul, 𝒬                , 𝒩               , 𝒲               ]
          have : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [this]
          calc |f t| * 𝒞        (-z.re * t) ≤ B * 𝒞        (-z.re * T) :=
                mul_le_mul (hf_bound t ht.1.le)
                  (𝓊.mpr               (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
                  (𝓅            _).le hB.le))
      · exact (Continuous.const_mul (by fun_prop) B).continuousOn.intervalIntegrable
      · intro t ht
        simp only [norm_mul, 𝒬                , 𝒩               , 𝒲               ]
        have : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [this]
        gcongr
        exact hf_bound t ht.1
    have heval : ∫ t in (0 : ℝ)..T, B * 𝒞        (-z.re * t) =
        B * (𝒞        (-z.re * T) - 1) / (-z.re) := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ 𝓋        0 T,
          HasDerivAt (fun u : ℝ => 𝒞        (-z.re * u) / (-z.re)) (𝒞        (-z.re * t)) t := by
        intro t _
        have hpos : -z.re ≠ 0 := by linarith
        have h0 := ((hasDerivAt_id t).const_mul (-z.re)).exp.div_const (-z.re)
        refine h0.congr_deriv ?_
        simp only [id_eq, mul_one]
        first | exact mul_div_cancel_right₀ _ hpos | field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => 𝒞        (-z.re * t)).continuousOn.intervalIntegrable]
      simp [sub_div, mul_div_assoc]
    have hpos : 0 < -z.re := by linarith
    calc ‖gT z‖ * 𝒞        (T * z.re)
        ≤ (B * (𝒞        (-z.re * T) - 1) / (-z.re)) * 𝒞        (T * z.re) := by
          gcongr
          rw [← heval]; exact h1
      _ ≤ (B * 𝒞        (-z.re * T) / (-z.re)) * 𝒞        (T * z.re) := by
          gcongr
          linarith
      _ = B / (-z.re) * (𝒞        (-z.re * T) * 𝒞        (T * z.re)) := by ring
      _ = B / (-z.re) := by
          rw [← 𝓠           , show -z.re * T + T * z.re = 0 by ring, 𝓧            , mul_one]
  -- Apply Cauchy rectangle formula at 0 on [-δ, R] x [-R, R]
  have hcauchy := cauchy_rect_origin hδ_pos hR_pos hU hrect_sub hF_diff
  -- Also apply Cauchy-Goursat to HT(z) = gT(z) * exp(T z) * (1 + z^2 / R^2) / z on [-R, -δ] x [-R, R]
  let HT : ℂ → ℂ := fun z => gT z * 𝒢           (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hHT_diff : DifferentiableOn ℂ HT (𝓋        (-R) (-δ) ×ℂ 𝓋        (-R) R) := by
    refine (((hgT_diff.differentiableOn.mul
      (𝔊.comp                          (differentiable_id.const_mul (T : ℂ))).differentiableOn).mul
      (by fun_prop : Differentiable ℂ fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).differentiableOn).div
      differentiableOn_id ?_)
    intro z hz h0
    rw [h0] at hz
    have hre : (0 : ℝ) ∈ 𝓋        (-R) (-δ) := hz.1
    rw [𝒴              (by linarith)] at hre
    linarith [hre.2]
  have hHT_rect := 𝓥                                                          HT
    ((-R : ℝ) + (-R : ℝ) * I) ((-δ : ℝ) + (R : ℝ) * I) (by simpa using hHT_diff)
  simp only [𝔉             , 𝓗                , 𝔈             , 𝓭           , mul_zero,
    𝓘                , 𝓮           , mul_one, sub_zero, add_zero, 𝓪             ,
    𝓩             , zero_add, smul_eq_mul] at hHT_rect
  simp only [𝔀                 , neg_mul, ← sub_eq_add_neg] at hHT_rect
  have hHT_rect' :
      (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) - R * I)) -
      (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT ((-δ : ℂ) + y * I)) -
      I * (∫ y : ℝ in (-R)..R, HT ((-R : ℂ) + y * I)) = 0 := by
    first
      | exact hHT_rect
      | simpa [sub_eq_add_neg] using hHT_rect
  -- Split integrals along [-δ, R] into [-δ, 0] and [0, R], and split F/z = Q*exp(Tz) - HT on left
  have hF_split : ∀ z : ℂ, F z / z = Q z * 𝒢           (T * z) - HT z := by
    intro z; simp only [F, Q, HT]; ring
  have h_cont_Fdiv : ContinuousOn (fun z : ℂ => F z / z) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
    (hF_diff.continuousOn.mono (diff_subset.trans hrect_sub)).div continuousOn_id (fun z hz => hz.2)
  have h_cont_HT : ContinuousOn HT ({0}ᶜ) := by
    refine (((hgT_diff.continuous.continuousOn.mul
      (𝕡.comp                      (continuous_const.mul continuous_id)).continuousOn).mul
      (by fun_prop : Continuous fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).continuousOn).div
      continuousOn_id (fun z hz => hz))
  have h_bot_split :
      ∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I) =
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * 𝒢           (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, HT (x - R * I)) +
      (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
    · congr 1
      simp_rw [hF_split]
      rw [intervalIntegral.integral_sub]
      · refine ContinuousOn.intervalIntegrable ?_
        refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
        intro x hx; rw [𝒴              (by linarith)] at hx
        exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
          fun h => by have := congr_arg 𝒱          h; simp at this; linarith⟩
      · refine ContinuousOn.intervalIntegrable ?_
        exact h_cont_HT.comp (by fun_prop) (fun x _ h => by
          have := congr_arg 𝒱          h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [𝒴              (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg 𝒱          h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [𝒴              (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg 𝒱          h; simp at this; linarith⟩
  have h_top_split :
      ∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I) =
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * 𝒢           (T * (x + R * I))) -
      (∫ x : ℝ in (-δ)..0, HT (x + R * I)) +
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
    · congr 1
      simp_rw [hF_split]
      rw [intervalIntegral.integral_sub]
      · refine ContinuousOn.intervalIntegrable ?_
        refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
        intro x hx; rw [𝒴              (by linarith)] at hx
        exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
          fun h => by have := congr_arg 𝒱          h; simp at this; linarith⟩
      · refine ContinuousOn.intervalIntegrable ?_
        exact h_cont_HT.comp (by fun_prop) (fun x _ h => by
          have := congr_arg 𝒱          h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [𝒴              (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg 𝒱          h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [𝒴              (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg 𝒱          h; simp at this; linarith⟩
  have h_left_split :
      ∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I) =
      (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * 𝒢           (T * (-δ + y * I))) -
      (∫ y : ℝ in (-R)..R, HT (-δ + y * I)) := by
    simp_rw [hF_split]
    rw [intervalIntegral.integral_sub]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
      intro y hy; rw [𝒴              (by linarith)] at hy
      exact ⟨⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩,
        fun h => by have := congr_arg 𝓉          h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      exact h_cont_HT.comp (by fun_prop) (fun y _ h => by
        have := congr_arg 𝓉          h; simp at this; linarith)
  -- Combine [-R, -δ] and [-δ, 0] for HT
  have hHT_bot_merge :
      (∫ x : ℝ in (-R)..(-δ), HT (x - R * I)) + (∫ x : ℝ in (-δ)..0, HT (x - R * I)) =
      ∫ x : ℝ in (-R)..0, HT (x - R * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg 𝒱          h; simp at this; linarith)).intervalIntegrable
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg 𝒱          h; simp at this; linarith)).intervalIntegrable
  have hHT_top_merge :
      (∫ x : ℝ in (-R)..(-δ), HT (x + R * I)) + (∫ x : ℝ in (-δ)..0, HT (x + R * I)) =
      ∫ x : ℝ in (-R)..0, HT (x + R * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg 𝒱          h; simp at this; linarith)).intervalIntegrable
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg 𝒱          h; simp at this; linarith)).intervalIntegrable
  -- Assemble the identity for 2 * pi * I * F 0
  have h_id : 2 * Real.pi * I * F 0 =
      (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
      (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * 𝒢           (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * 𝒢           (T * (x + R * I))) -
      I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * 𝒢           (T * (-δ + y * I))) := by
    rw [h_bot_split, h_top_split, h_left_split] at hcauchy
    linear_combination hcauchy + hHT_rect' - hHT_bot_merge + hHT_top_merge
  -- Now bound each of the 9 terms!
  -- 1 & 2: F on [0, R] ± iR: each ≤ 3 B / R
  have h_F_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (0 : ℝ)..R, F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R := by
    intro s hs
    have hnorm : ∀ x ∈ Set.Ioc (0 : ℝ) R,
        ‖F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro x hx
      have hz_re : ((x : ℂ) + (s * R : ℝ) * I).re = x := by simp
      have hz_norm : R ≤ ‖(x : ℂ) + (s * R : ℝ) * I‖ := by
        have him : |((x : ℂ) + (s * R : ℝ) * I).im| = R := by
          simp only [𝓪             , 𝓘                , 𝓩             , 𝓗                ,
            𝓮           , mul_one, 𝓭           , mul_zero, add_zero, zero_add]
          rw [abs_mul, abs_of_pos hR_pos]
          rcases hs with rfl | rfl <;> simp
        linarith [𝔓                      ((x : ℂ) + (s * R : ℝ) * I)]
      simp only [F, norm_div, norm_mul]
      have h1 := h_tail_bound ((x : ℂ) + (s * R : ℝ) * I) (by rw [hz_re]; exact hx.1)
      rw [hz_re] at h1
      have h2 := norm_quad_factor_horiz hR_pos (by rw [abs_of_pos hx.1]; exact hx.2) s hs
      rw [abs_of_pos hx.1] at h2
      calc ‖g ((x : ℂ) + (s * R : ℝ) * I) - gT ((x : ℂ) + (s * R : ℝ) * I)‖ *
            ‖𝒢           (T * ((x : ℂ) + (s * R : ℝ) * I))‖ *
            ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ /
            ‖(x : ℂ) + (s * R : ℝ) * I‖
          ≤ (B / x) * (3 * x / R) / R := by
            rw [norm_mul] at h1
            gcongr
            all_goals first
              | exact div_nonneg hB.le hx.1.le
              | exact mul_nonneg (div_nonneg hB.le hx.1.le)
                  (div_nonneg (mul_nonneg (by norm_num) hx.1.le) hR_pos.le)
        _ = 3 * B / R ^ 2 := by field_simp [hx.1.ne', hR_pos.ne']
    calc ‖∫ x : ℝ in (0 : ℝ)..R, F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
          rw [𝓆              hR_pos.le] at hx; exact hnorm x hx)
      _ = 3 * B / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  -- 3: F on R + iy: ≤ 6 B / R
  have h_F_right : ‖I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I))‖ ≤ 6 * B / R := by
    rw [norm_mul, 𝓶             , one_mul]
    have hnorm : ∀ y ∈ Set.Ioc (-R) R, ‖F (R + y * I) / (R + y * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      have hz_re : ((R : ℂ) + y * I).re = R := by simp
      have hz_norm : R ≤ ‖(R : ℂ) + y * I‖ := by
        have := 𝓙                      ((R : ℂ) + y * I)
        rw [hz_re, abs_of_pos hR_pos] at this; exact this
      simp only [F, norm_div, norm_mul]
      have h1 := h_tail_bound ((R : ℂ) + y * I) (by rw [hz_re]; exact hR_pos)
      rw [hz_re, norm_mul] at h1
      have h2 := norm_quad_factor_vert hR_pos (abs_le.mpr ⟨hy.1.le, hy.2⟩) 1 (Or.inl rfl)
      simp only [one_mul] at h2
      calc ‖g ((R : ℂ) + y * I) - gT ((R : ℂ) + y * I)‖ *
            ‖𝒢           (T * ((R : ℂ) + y * I))‖ *
            ‖1 + ((R : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ / ‖(R : ℂ) + y * I‖
          ≤ (B / R) * 3 / R := by gcongr
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)‖
        ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
          rw [𝓆              (by linarith)] at hy; exact hnorm y hy)
      _ = 6 * B / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp [hR_pos.ne']; ring
  -- 4 & 5: HT on [-R, 0] ± iR: each ≤ 3 B / R
  have h_HT_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (-R)..0, HT (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R := by
    intro s hs
    have h_ae : ∀ᵐ x ∂volume, x ∈ 𝔏        (-R) 0 →
        ‖HT (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with x hx0 hx
      rw [𝓆              (by linarith)] at hx
      have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
      have hz_re : ((x : ℂ) + (s * R : ℝ) * I).re = x := by simp
      have hz_norm : R ≤ ‖(x : ℂ) + (s * R : ℝ) * I‖ := by
        have him : |((x : ℂ) + (s * R : ℝ) * I).im| = R := by
          simp only [𝓪             , 𝓘                , 𝓩             , 𝓗                ,
            𝓮           , mul_one, 𝓭           , mul_zero, add_zero, zero_add]
          rw [abs_mul, abs_of_pos hR_pos]
          rcases hs with rfl | rfl <;> simp
        linarith [𝔓                      ((x : ℂ) + (s * R : ℝ) * I)]
      simp only [HT, norm_div, norm_mul]
      have h1 := h_head_bound ((x : ℂ) + (s * R : ℝ) * I) (by rw [hz_re]; exact hx_neg)
      rw [hz_re, norm_mul] at h1
      have h2 := norm_quad_factor_horiz hR_pos (abs_le.mpr ⟨hx.1.le, by linarith⟩) s hs
      rw [abs_of_neg hx_neg] at h2
      calc ‖gT ((x : ℂ) + (s * R : ℝ) * I)‖ *
            ‖𝒢           (T * ((x : ℂ) + (s * R : ℝ) * I))‖ *
            ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ /
            ‖(x : ℂ) + (s * R : ℝ) * I‖
          ≤ (B / (-x)) * (3 * (-x) / R) / R := by
            gcongr
            all_goals first
              | exact div_nonneg hB.le (neg_nonneg.mpr hx_neg.le)
              | exact mul_nonneg (div_nonneg hB.le (neg_nonneg.mpr hx_neg.le))
                  (div_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hx_neg.le)) hR_pos.le)
        _ = 3 * B / R ^ 2 := by field_simp [(neg_pos.mpr hx_neg).ne', hR_pos.ne']
    calc ‖∫ x : ℝ in (-R)..0, HT (x + (s * R : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |0 - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const_ae h_ae
      _ = 3 * B / R := by rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  -- 6: HT on -R + iy: ≤ 6 B / R
  have h_HT_left : ‖I * (∫ y : ℝ in (-R)..R, HT (-R + y * I))‖ ≤ 6 * B / R := by
    rw [norm_mul, 𝓶             , one_mul]
    have hnorm : ∀ y ∈ Set.Ioc (-R) R, ‖HT (-R + y * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      have hz_re : ((-R : ℂ) + y * I).re = -R := by simp
      have hz_norm : R ≤ ‖(-R : ℂ) + y * I‖ := by
        have := 𝓙                      ((-R : ℂ) + y * I)
        rw [hz_re, abs_neg, abs_of_pos hR_pos] at this; exact this
      simp only [HT, norm_div, norm_mul]
      have h1 := h_head_bound ((-R : ℂ) + y * I) (by rw [hz_re]; linarith)
      rw [hz_re, neg_neg, norm_mul] at h1
      have h2 := norm_quad_factor_vert hR_pos (abs_le.mpr ⟨hy.1.le, hy.2⟩) (-1) (Or.inr rfl)
      simp only [neg_one_mul, 𝔀                 ] at h2
      calc ‖gT ((-R : ℂ) + y * I)‖ *
            ‖𝒢           (T * ((-R : ℂ) + y * I))‖ *
            ‖1 + ((-R : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ / ‖(-R : ℂ) + y * I‖
          ≤ (B / R) * 3 / R := by gcongr
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ y : ℝ in (-R)..R, HT (-R + y * I)‖
        ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
          rw [𝓆              (by linarith)] at hy; exact hnorm y hy)
      _ = 6 * B / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp [hR_pos.ne']; ring
  -- 7 & 8: Q * exp(Tz) on [-δ, 0] ± iR: each ≤ M / T
  have h_Q_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (-δ)..0, Q (x + (s * R : ℝ) * I) * 𝒢           (T * (x + (s * R : ℝ) * I))‖ ≤
        M / T := by
    intro s hs
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -δ) (b := 0) (by linarith)
      (f := fun x : ℝ => Q (x + (s * R : ℝ) * I) * 𝒢           (T * (x + (s * R : ℝ) * I)))
    have hint1 : IntervalIntegrable (fun x : ℝ =>
        ‖Q (x + (s * R : ℝ) * I) * 𝒢           (T * (x + (s * R : ℝ) * I))‖) volume (-δ) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)).norm
      intro x hx; rw [𝒴              (by linarith)] at hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), ?_⟩, ?_⟩
      · rcases hs with rfl | rfl <;> simp <;> first | linarith | (constructor <;> linarith)
      · intro h; have := congr_arg 𝒱          h
        rcases hs with rfl | rfl <;> simp at this <;> linarith
    have hint2 : IntervalIntegrable (fun x : ℝ => M * 𝒞        (T * x)) volume (-δ) 0 :=
      (Continuous.const_mul (by fun_prop) M).continuousOn.intervalIntegrable
    have hmono : ∫ x : ℝ in (-δ)..0,
        ‖Q (x + (s * R : ℝ) * I) * 𝒢           (T * (x + (s * R : ℝ) * I))‖ ≤
        ∫ x : ℝ in (-δ)..0, M * 𝒞        (T * x) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint1 hint2 ?_
      intro x hx
      rw [norm_mul, 𝒲               ]
      have hre : ((T : ℂ) * ((x : ℂ) + (s * R : ℝ) * I)).re = T * x := by simp
      rw [hre]
      gcongr
      rcases hs with rfl | rfl
      · simpa using hM_top x hx
      · have : (x : ℂ) + ((-1 * R : ℝ) : ℂ) * I = (x : ℂ) - R * I := by push_cast; ring
        rw [this]; exact hM_bot x hx
    have heval : ∫ x : ℝ in (-δ)..0, M * 𝒞        (T * x) = M * (1 - 𝒞        (T * (-δ))) / T := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ x ∈ 𝓋        (-δ) 0,
          HasDerivAt (fun u : ℝ => 𝒞        (T * u) / T) (𝒞        (T * x)) x := by
        intro x _
        have h0 := ((hasDerivAt_id x).const_mul T).exp.div_const T
        refine h0.congr_deriv ?_
        simp only [id_eq, mul_one]
        first | exact mul_div_cancel_right₀ _ hT_pos.ne' | field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun x : ℝ => 𝒞        (T * x)).continuousOn.intervalIntegrable]
      simp [sub_div, mul_div_assoc]
    calc ‖∫ x : ℝ in (-δ)..0, Q (x + (s * R : ℝ) * I) * 𝒢           (T * (x + (s * R : ℝ) * I))‖
        ≤ M * (1 - 𝒞        (T * (-δ))) / T := by rw [← heval]; exact le_trans hle hmono
      _ ≤ M / T := by
          have : 0 < 𝒞        (T * (-δ)) := 𝓅            _
          have h1 : M * (1 - 𝒞        (T * (-δ))) ≤ M := by nlinarith [mul_pos hM_pos this]
          exact div_le_div_of_nonneg_right h1 hT_pos.le
  -- 9: Q * exp(Tz) on -δ + iy: ≤ 2 R M exp(-T δ)
  have h_Q_left : ‖I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * 𝒢           (T * (-δ + y * I)))‖ ≤
      2 * R * M * 𝒞        (-T * δ) := by
    rw [norm_mul, 𝓶             , one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Q (-δ + y * I) * 𝒢           (T * (-δ + y * I))‖
        ≤ (M * 𝒞        (-T * δ)) * |R - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
            rw [𝓆              (by linarith)] at hy
            rw [norm_mul, 𝒲               ]
            have hre : ((T : ℂ) * ((-δ : ℂ) + y * I)).re = -T * δ := by simp
            rw [hre]
            gcongr
            exact hM_left y ⟨hy.1.le, hy.2⟩)
      _ = 2 * R * M * 𝒞        (-T * δ) := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]; ring
  -- Combine all 9 bounds!
  have h_F_bot : ‖∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => F ((x : ℂ) - R * I) / ((x : ℂ) - R * I)) =
        (fun x : ℝ => F ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1 <;> (push_cast; ring)
    rw [heq]; exact h_F_horiz (-1) (Or.inr rfl)
  have h_F_top : ‖∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => F ((x : ℂ) + R * I) / ((x : ℂ) + R * I)) =
        (fun x : ℝ => F ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I) / ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1 <;> (push_cast; ring)
    rw [heq]; exact h_F_horiz 1 (Or.inl rfl)
  have h_HT_bot : ‖∫ x : ℝ in (-R)..0, HT (x - R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => HT ((x : ℂ) - R * I)) =
        (fun x : ℝ => HT ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1; push_cast; ring
    rw [heq]; exact h_HT_horiz (-1) (Or.inr rfl)
  have h_HT_top : ‖∫ x : ℝ in (-R)..0, HT (x + R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => HT ((x : ℂ) + R * I)) =
        (fun x : ℝ => HT ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1; push_cast; ring
    rw [heq]; exact h_HT_horiz 1 (Or.inl rfl)
  have h_Q_bot : ‖∫ x : ℝ in (-δ)..0, Q (x - R * I) * 𝒢           (T * (x - R * I))‖ ≤ M / T := by
    have heq : (fun x : ℝ => Q ((x : ℂ) - R * I) * 𝒢           (T * ((x : ℂ) - R * I))) =
        (fun x : ℝ => Q ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I) * 𝒢           (T * ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I))) := by
      ext x; congr 1 <;> (congr 1; push_cast; ring)
    rw [heq]; exact h_Q_horiz (-1) (Or.inr rfl)
  have h_Q_top : ‖∫ x : ℝ in (-δ)..0, Q (x + R * I) * 𝒢           (T * (x + R * I))‖ ≤ M / T := by
    have heq : (fun x : ℝ => Q ((x : ℂ) + R * I) * 𝒢           (T * ((x : ℂ) + R * I))) =
        (fun x : ℝ => Q ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I) * 𝒢           (T * ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I))) := by
      ext x; congr 1 <;> (congr 1; push_cast; ring)
    rw [heq]; exact h_Q_horiz 1 (Or.inl rfl)
  have h_total : ‖2 * Real.pi * I * F 0‖ ≤ 24 * B / R + (2 * R * M * 𝒞        (-T * δ) + 2 * M / T) := by
    rw [h_id]
    have htri := norm_sub_le
      ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
      (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * 𝒢           (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * 𝒢           (T * (x + R * I))))
      (I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * 𝒢           (T * (-δ + y * I))))
    linarith [htri,
      norm_sub_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
        (∫ x : ℝ in (-δ)..0, Q (x - R * I) * 𝒢           (T * (x - R * I))))
        (∫ x : ℝ in (-δ)..0, Q (x + R * I) * 𝒢           (T * (x + R * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)))
        (∫ x : ℝ in (-δ)..0, Q (x - R * I) * 𝒢           (T * (x - R * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)))
        (I * (∫ y : ℝ in (-R)..R, HT (-R + y * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)))
        (∫ x : ℝ in (-R)..0, HT (x + R * I)),
      norm_sub_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)))
        (∫ x : ℝ in (-R)..0, HT (x - R * I)),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)))
        (I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I))),
      norm_sub_le
        (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I))
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)),
      h_F_bot, h_F_top, h_F_right, h_HT_bot, h_HT_top, h_HT_left, h_Q_bot, h_Q_top, h_Q_left,
      (by ring : 24 * B / R = 24 * (B / R)), (by ring : 3 * B / R = 3 * (B / R)),
      (by ring : 6 * B / R = 6 * (B / R)), (by ring : 2 * M / T = 2 * (M / T))]
  have h24 : 24 * B / R ≤ Real.pi * ε := by
    rw [div_le_iff₀ hR_pos]
    have hR2 : 24 * B / (Real.pi * ε) ≤ R := le_max_right _ _
    have hpi : 0 < Real.pi * ε := by positivity
    calc 24 * B = (Real.pi * ε) * (24 * B / (Real.pi * ε)) := by field_simp [hpi.ne']
      _ ≤ (Real.pi * ε) * R := by gcongr
  have hlhs : ‖2 * Real.pi * I * F 0‖ = 2 * Real.pi * dist (∫ t in (0 : ℝ)..T, (f t : ℂ)) (g 0) := by
    rw [hF0, dist_eq_norm, norm_sub_rev, norm_mul, norm_mul, norm_mul,
      𝓶             , mul_one, 𝕘                 , 𝒬                , 𝒩               ,
      abs_of_pos 𝕆          ]
  rw [hlhs] at h_total
  nlinarith [𝕆          ]

/-! ### Part 2: Prime Number Theorem via Newman Tauberian Theorem -/

private lemma riemannZeta_mul_sub_one_differentiable :
    Differentiable ℂ (𝓯               (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) := by
  intro s
  by_cases hs : s = 1
  · subst hs
    refine (𝕢                                                                      ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ 1 := ht
      have h_eq : 𝓯               (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 =ᶠ[𝓝 t]
          (fun s : ℂ => (s - 1) * riemannZeta s) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with u hu
        exact 𝓜                     hu _ _
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta hne)).congr_of_eventuallyEq h_eq)
    · simpa [continuousAt_update_same] using riemannZeta_residue_one
  · have h_eq : 𝓯               (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 =ᶠ[𝓝 s]
        (fun s : ℂ => (s - 1) * riemannZeta s) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with u hu
      exact 𝓜                     hu _ _
    exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq h_eq)

private lemma exists_analytic_continuation_psi_laplace :
    ∃ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧
      DifferentiableOn ℂ g U ∧
      ∀ z : ℂ, 0 < z.re →
        g z = (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  let h : ℂ → ℂ := fun z => 𝓯               (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 (z + 1)
  have hh_diff : Differentiable ℂ h :=
    riemannZeta_mul_sub_one_differentiable.comp (differentiable_id.add (differentiable_const 1))
  have hh_ne : ∀ z : ℂ, 0 ≤ z.re → h z ≠ 0 := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0; simp [h]
    · have h1 : z + 1 ≠ 1 := by intro he; apply h0; linear_combination he
      simp only [h, 𝓜                     h1, add_sub_cancel_right]
      exact mul_ne_zero h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  let U : Set ℂ := {z : ℂ | h z ≠ 0 ∧ z + 1 ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage hh_diff.continuous).inter
      (isOpen_ne.preimage (continuous_id.add continuous_const))
  have hU_half : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    refine ⟨hh_ne z hz, ?_⟩
    intro h0
    have := congr_arg 𝓉          h0
    simp at this
    have hz' : 0 ≤ z.re := hz
    linarith
  let g : ℂ → ℂ := fun z => -1 / (z + 1) - deriv h z / (h z * (z + 1))
  have hg_diff : DifferentiableOn ℂ g U := by
    have hh'_diff : Differentiable ℂ (deriv h) := hh_diff.deriv
    refine ((differentiableOn_const (-1 : ℂ)).div
      (differentiableOn_id.add (differentiableOn_const 1)) (fun z hz => hz.2)).sub ?_
    exact hh'_diff.differentiableOn.div
      (hh_diff.differentiableOn.mul (differentiableOn_id.add (differentiableOn_const 1)))
      (fun z hz => mul_ne_zero hz.1 hz.2)
  refine ⟨g, U, hU_open, hU_half, hg_diff, ?_⟩
  intro z hz
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hz1_ne : z + 1 ≠ 0 := by
    intro h0; have := congr_arg 𝓉          h0; simp at this; linarith
  have hζ_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have h_eq_nhds : h =ᶠ[𝓝 z] (fun w : ℂ => w * riemannZeta (w + 1)) := by
    filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw
    have hw1 : w + 1 ≠ 1 := by intro he; apply hw; linear_combination he
    simp [h, 𝓜                     hw1]
  have h_val : h z = z * riemannZeta (z + 1) := h_eq_nhds.eq_of_nhds
  have h_deriv : deriv h z = riemannZeta (z + 1) + z * deriv riemannZeta (z + 1) := by
    rw [h_eq_nhds.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    have hz1 : z + 1 ≠ 1 := by intro he; apply hz_ne; linear_combination he
    have hd2 : HasDerivAt (fun w : ℂ => riemannZeta (w + 1)) (deriv riemannZeta (z + 1)) z :=
      HasDerivAt.comp_add_const z 1 (differentiableAt_riemannZeta hz1).hasDerivAt
    have hd3 : HasDerivAt (fun w : ℂ => w * riemannZeta (w + 1))
        (1 * riemannZeta (z + 1) + z * deriv riemannZeta (z + 1)) z := hd1.mul hd2
    rw [hd3.deriv, one_mul]
  simp only [g, h_val, h_deriv]
  field_simp [hz_ne, hz1_ne, hζ_ne]
  ring

private lemma psi_laplace_eq {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ),
      (((𝒞        (-t) * Chebyshev.psi (𝒞        t) - 1 : ℝ) : ℂ) * 𝒢           (-z * t)) =
      (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  let s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s]; linarith
  have hs_ne : s ≠ 0 := by
    intro h0
    have h1 : s.re = 0 := by rw [h0, 𝕐              ]
    linarith
  -- Split into ∫ ψ(e^t) e^{-st} dt - ∫ e^{-zt} dt
  have h_exp_int : IntegrableOn (fun t : ℝ => 𝒢           (-z * t)) (Set.Ioi 0) volume := by
    have := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    refine this.mono' (by fun_prop : Continuous fun t : ℝ => 𝒢           (-z * t)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [𝒲               ]; simp
  have h_exp_val : ∫ t in Set.Ioi (0 : ℝ), 𝒢           (-z * t) = 1 / z := by
    rw [integral_exp_mul_complex_Ioi (by simp; linarith) 0]
    simp [div_neg, neg_div]
  -- Define F n t = Λ(n) * 1_{log n ≤ t} * e^{-st} (for n ≥ 1)
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else 𝔖             (Set.Ici (𝒜        n))
      (fun u => (Λ n : ℂ) * 𝒢           (-s * u)) t
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi 0) volume := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · have h_log_nonneg : 0 ≤ 𝒜        n := 𝓔               (by exact_mod_cast 𝓷.mpr                      hn)
      have h_int_s : IntegrableOn (fun u : ℝ => (Λ n : ℂ) * 𝒢           (-s * u)) (Set.Ioi 0) volume := by
        have := (integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) 0).const_mul (Λ n)
        refine this.mono' (by fun_prop : Continuous fun u : ℝ => (Λ n : ℂ) * 𝒢           (-s * u)).aestronglyMeasurable ?_
        filter_upwards with u
        rw [norm_mul, 𝒬                , 𝒩               , abs_of_nonneg 𝓎                                    ,
          𝒲               ]
        simp
      simp only [F, hn, ↓reduceIte]
      exact h_int_s.indicator measurableSet_Ici
  have hF_norm_eval : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
        if n = 0 then 0 else Λ n * (n : ℝ) ^ (-s.re) / s.re := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      have h_log_nonneg : 0 ≤ 𝒜        n :=
        𝓔               (by exact_mod_cast 𝓷.mpr                      hn)
      have heq : ∀ t : ℝ, ‖𝔖             (Set.Ici (𝒜        n))
          (fun u => (Λ n : ℂ) * 𝒢           (-s * u)) t‖ =
          𝔖             (Set.Ici (𝒜        n)) (fun u => Λ n * 𝒞        (-s.re * u)) t := by
        intro t
        by_cases ht : t ∈ Set.Ici (𝒜        n)
        · simp [𝔦                    ht, norm_mul, 𝒬                , 𝒩               ,
            abs_of_nonneg 𝓎                                    , 𝒲               ]
        · simp [𝔙                       ht]
      simp_rw [heq]
      rw [setIntegral_indicator measurableSet_Ici]
      have hset : (Set.Ioi (0 : ℝ) ∩ Set.Ici (𝒜        n) : Set ℝ) =ᵐ[volume] (Set.Ioi (𝒜        n) : Set ℝ) := by
        have hsub : Set.Ioi (𝒜        n) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (𝒜        n) :=
          fun t ht => ⟨𝓛.mpr           (lt_of_le_of_lt h_log_nonneg (𝓛.mp           ht)),
            𝓾.mpr           (le_of_lt (𝓛.mp           ht))⟩
        have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici (𝒜        n)) \ Set.Ioi (𝒜        n) ⊆ {𝒜        n} := by
          intro t ⟨⟨_, hge⟩, hnot⟩
          simp only [𝓛          , not_lt] at hnot
          exact 𝔢.mpr                     (le_antisymm hnot (𝓾.mp           hge))
        exact EventuallyEq.symm (ae_eq_set.mpr ⟨by simp [𝔰.mpr                 hsub],
          measure_mono_null hdiff (measure_singleton _)⟩)
      rw [setIntegral_congr_set hset, integral_const_mul, integral_exp_mul_Ioi (by linarith) (𝒜        n)]
      have hpow : 𝒞        (-s.re * 𝒜        n) = (n : ℝ) ^ (-s.re) := by
        rw [𝔤                    (by exact_mod_cast 𝓇                  hn), mul_comm]
      rw [hpow]
      ring
  have hF_sum : Summable (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_norm_eval]
    have hL : LSeriesSummable (fun n => (Λ n : ℂ)) s :=
      𝔵                                              hs
    have hL' : Summable (fun n : ℕ => ‖LSeries.term (fun m => (Λ m : ℂ)) s n‖ / s.re) :=
      hL.norm.div_const s.re
    refine hL'.congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, norm_div, 𝒬                ,
        𝒩               , abs_of_nonneg 𝓎                                    ,
        𝕙                                (𝓇                  hn)]
      rw [𝖂             (𝒿               n), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hF_eval : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), F n t = LSeries.term (fun m => (Λ m : ℂ)) s n / s := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
      have h_log_nonneg : 0 ≤ 𝒜        n :=
        𝓔               (by exact_mod_cast 𝓷.mpr                      hn)
      rw [setIntegral_indicator measurableSet_Ici]
      have hset : (Set.Ioi (0 : ℝ) ∩ Set.Ici (𝒜        n) : Set ℝ) =ᵐ[volume] (Set.Ioi (𝒜        n) : Set ℝ) := by
        have hsub : Set.Ioi (𝒜        n) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (𝒜        n) :=
          fun t ht => ⟨𝓛.mpr           (lt_of_le_of_lt h_log_nonneg (𝓛.mp           ht)),
            𝓾.mpr           (le_of_lt (𝓛.mp           ht))⟩
        have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici (𝒜        n)) \ Set.Ioi (𝒜        n) ⊆ {𝒜        n} := by
          intro t ⟨⟨_, hge⟩, hnot⟩
          simp only [𝓛          , not_lt] at hnot
          exact 𝔢.mpr                     (le_antisymm hnot (𝓾.mp           hge))
        exact EventuallyEq.symm (ae_eq_set.mpr ⟨by simp [𝔰.mpr                 hsub],
          measure_mono_null hdiff (measure_singleton _)⟩)
      rw [setIntegral_congr_set hset, integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp; linarith) (𝒜        n)]
      have hpow : 𝒢           (-s * (𝒜        n : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        rw [𝕟                           (𝔸.mpr                hn), ← 𝕜              ]
        congr 1
        rw [𝕗                  (𝒿               n), 𝕖                     ]
        ring
      rw [hpow]
      field_simp [hs_ne]
  have htsum_eq : ∀ t : ℝ, 0 < t →
      ∑' n : ℕ, F n t = (Chebyshev.psi (𝒞        t) : ℂ) * 𝒢           (-s * t) := by
    intro t ht
    rw [tsum_eq_sum (s := 𝕽          0 ⌊𝒞        t⌋₊)]
    · rw [Chebyshev.psi, 𝕔                 , 𝕣             ]
      refine 𝕦                rfl (fun n hn => ?_)
      have hn0 : n ≠ 0 := by have := (𝓸.mp              hn).1; omega
      have hle : 𝒜        n ≤ t := by
        rw [𝔚                      (𝓁.mpr            (𝓇                  hn0))]
        exact (Nat.le_floor_iff (𝓅            t).le).mp (𝓸.mp              hn).2
      simp [F, hn0, 𝔦                    (𝓾.mpr           hle)]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [F, hn0]
      · simp only [𝓸             , not_and, not_le] at hn
        have hgt : ⌊𝒞        t⌋₊ < n := hn (𝓇                  hn0)
        have hlt : 𝒞        t < n := (𝕊            (𝓅            t).le).mp hgt
        have hnot : ¬ (𝒜        n ≤ t) := by
          rw [𝔚                      (𝓁.mpr            (𝓇                  hn0))]
          linarith
        simp only [F, hn0, ↓reduceIte, 𝔙                       (show t ∉ Set.Ici (𝒜        n) from hnot)]
  have h_psi_int_eq :
      ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (𝒞        t) : ℂ) * 𝒢           (-s * t) =
        (-deriv riemannZeta s / riemannZeta s) / s := by
    have h1 := integral_tsum_of_summable_integral_norm hF_int hF_sum
    have h2 : ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n t =
        ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (𝒞        t) : ℂ) * 𝒢           (-s * t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => htsum_eq t ht)
    rw [← h2, ← h1]
    simp_rw [hF_eval]
    rw [tsum_div_const, ← LSeries, 𝔴                                                               hs]
  have h_psi_integrable :
      IntegrableOn (fun t : ℝ => (Chebyshev.psi (𝒞        t) : ℂ) * 𝒢           (-s * t))
        (Set.Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (Chebyshev.psi (𝒞        t) : ℂ) * 𝒢           (-s * t))
        (volume.restrict (Set.Ioi 0)) := by
      have hpsi_mono : Monotone (fun t : ℝ => Chebyshev.psi (𝒞        t)) :=
        fun a b hab => Chebyshev.psi_mono (𝓊.mpr               hab)
      exact (𝒽.comp_aestronglyMeasurable                        
        hpsi_mono.measurable.aestronglyMeasurable.restrict).mul
        (by fun_prop : Continuous fun t : ℝ => 𝒢           (-s * t)).aestronglyMeasurable
    have hdom : IntegrableOn (fun t : ℝ => (𝒜        4 + 4) * 𝒞        (-z.re * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, 𝒬                , 𝒩               , abs_of_nonneg (Chebyshev.psi_nonneg _),
      𝒲               ]
    have hre : (-s * (t : ℂ)).re = -z.re * t - t := by simp [s]; ring
    rw [hre, sub_eq_add_neg, 𝓠           ]
    calc Chebyshev.psi (𝒞        t) * (𝒞        (-z.re * t) * 𝒞        (-t))
        ≤ ((𝒜        4 + 4) * 𝒞        t) * (𝒞        (-z.re * t) * 𝒞        (-t)) := by
          gcongr
          exact Chebyshev.psi_le_const_mul_self (𝓅            t).le
      _ = (𝒜        4 + 4) * 𝒞        (-z.re * t) * (𝒞        t * 𝒞        (-t)) := by ring
      _ = (𝒜        4 + 4) * 𝒞        (-z.re * t) := by
          rw [← 𝓠           , add_neg_cancel, 𝓧            , mul_one]
  have h_integrand : ∀ t : ℝ,
      (((𝒞        (-t) * Chebyshev.psi (𝒞        t) - 1 : ℝ) : ℂ) * 𝒢           (-z * t)) =
        (Chebyshev.psi (𝒞        t) : ℂ) * 𝒢           (-s * t) - 𝒢           (-z * t) := by
    intro t
    push_cast
    rw [sub_mul, one_mul]
    congr 1
    have : 𝒢           (-s * (t : ℂ)) = (𝒞        (-t) : ℂ) * 𝒢           (-z * (t : ℂ)) := by
      rw [𝔡                 , ← 𝕝              ]
      congr 1
      simp only [s]
      push_cast; ring
    rw [this, 𝔡                 ]; push_cast; ring
  simp_rw [h_integrand]
  rw [integral_sub h_psi_integrable h_exp_int, h_psi_int_eq, h_exp_val]

private lemma psi_asymptotic :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun t => 𝒞        (-t) * Chebyshev.psi (𝒞        t) - 1
  have hf_meas : AEStronglyMeasurable f volume := by
    have hmono : Monotone (fun t : ℝ => Chebyshev.psi (𝒞        t)) :=
      fun a b hab => Chebyshev.psi_mono (𝓊.mpr               hab)
    exact ((𝖍.comp                   continuous_neg).measurable.mul
      hmono.measurable).sub measurable_const |>.aestronglyMeasurable
  have hf_bound : ∀ t ≥ 0, |f t| ≤ 𝒜        4 + 5 := by
    intro t _
    have h1 : 0 ≤ 𝒞        (-t) * Chebyshev.psi (𝒞        t) :=
      mul_nonneg (𝓅            _).le (Chebyshev.psi_nonneg _)
    have h2 : 𝒞        (-t) * Chebyshev.psi (𝒞        t) ≤ 𝒜        4 + 4 := by
      calc 𝒞        (-t) * Chebyshev.psi (𝒞        t)
          ≤ 𝒞        (-t) * ((𝒜        4 + 4) * 𝒞        t) := by
            gcongr; exact Chebyshev.psi_le_const_mul_self (𝓅            t).le
        _ = (𝒜        4 + 4) * (𝒞        (-t) * 𝒞        t) := by ring
        _ = 𝒜        4 + 4 := by rw [← 𝓠           , neg_add_cancel, 𝓧            , mul_one]
    have hlog4 : 0 ≤ 𝒜        4 := 𝓔               (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨g, U, hU, hU_half, hg_diff, hg_eq⟩ := exists_analytic_continuation_psi_laplace
  have hconv_c := newman_tauberian (B := 𝒜        4 + 5) (by positivity) hf_meas hf_bound
    hU hU_half hg_diff (fun z hz => by rw [hg_eq z hz, psi_laplace_eq hz])
  have hconv : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0).re) := by
    have := 𝕠.continuousAt.tendsto.comp                     hconv_c
    refine this.congr (fun T => ?_)
    simp [intervalIntegral.integral_ofReal]
  have hf_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := 𝒜        4 + 5) (hs := measure_Ioc_lt_top.ne)) hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [𝓆              hab] at ht
    rw [𝒩               ]
    exact hf_bound t (le_trans ha ht.1.le)
  -- Deduce ψ(x)/x → 1 from convergence of ∫_0^T f(t) dt
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- Cauchy condition on ∫_0^T f(t) dt
  have hcauchy := Metric.tendsto_atTop.mp hconv (δ ^ 2 / 8) (by positivity)
  obtain ⟨T₀, hT₀⟩ := hcauchy
  have h_int_small : ∀ A B : ℝ, max 0 T₀ ≤ A → A ≤ B →
      |∫ t in A..B, f t| < δ ^ 2 / 4 := by
    intro A B hA hAB
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA
    have hAT : T₀ ≤ A := le_trans (le_max_right 0 T₀) hA
    have hBT : T₀ ≤ B := le_trans hAT hAB
    have hsub : ∫ t in A..B, f t = (∫ t in (0 : ℝ)..B, f t) - (∫ t in (0 : ℝ)..A, f t) := by
      have := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 A le_rfl hA0) (hf_int A B hA0 hAB)
      linarith
    rw [hsub]
    have h1 := hT₀ B hBT
    have h2 := hT₀ A hAT
    rw [𝕃           ] at h1 h2
    have htri := abs_sub_le (∫ t in (0 : ℝ)..B, f t) (g 0).re (∫ t in (0 : ℝ)..A, f t)
    rw [abs_sub_comm (g 0).re] at htri
    linarith
  refine ⟨𝒞        (max 0 T₀ + 1), fun x hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (𝓅            _) hx
  have hlogx : max 0 T₀ + 1 ≤ 𝒜        x := by
    rw [𝖊                      hx_pos]; exact hx
  rw [𝕃           , abs_lt]
  constructor
  · -- Lower bound: 1 - ε < ψ(x) / x
    by_contra hle
    push Not at hle
    have hψ_le : Chebyshev.psi x ≤ (1 - δ) * x := by
      have : Chebyshev.psi x / x ≤ 1 - δ := by linarith
      exact (div_le_iff₀ hx_pos).mp this
    let A : ℝ := 𝒜        x - δ
    let B : ℝ := 𝒜        x
    have hA_ge : max 0 T₀ ≤ A := by linarith
    have hAB : A ≤ B := by linarith
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA_ge
    -- On [A, B], e^{-t} ψ(e^t) - 1 ≤ e^{-t} (1 - δ) e^B - 1 = (1 - δ) e^{B - t} - 1
    have hupper : ∫ t in A..B, f t ≤
        ∫ t in A..B, ((1 - δ) * 𝒞        (B - t) - 1) := by
      refine intervalIntegral.integral_mono_on hAB (hf_int A B hA0 hAB)
        (by fun_prop : Continuous fun t : ℝ => (1 - δ) * 𝒞        (B - t) - 1).continuousOn.intervalIntegrable ?_
      intro t ht
      simp only [f]
      have hmono : Chebyshev.psi (𝒞        t) ≤ Chebyshev.psi x := by
        apply Chebyshev.psi_mono
        calc 𝒞        t ≤ 𝒞        B := 𝓊.mpr               ht.2
          _ = x := 𝓲            hx_pos
      calc 𝒞        (-t) * Chebyshev.psi (𝒞        t) - 1
          ≤ 𝒞        (-t) * ((1 - δ) * x) - 1 := by
            gcongr; exact le_trans hmono hψ_le
        _ = (1 - δ) * (𝒞        (-t) * 𝒞        B) - 1 := by rw [𝓲            hx_pos]; ring
        _ = (1 - δ) * 𝒞        (B - t) - 1 := by rw [← 𝓠           , show -t + B = B - t by ring]
    have heval : ∫ t in A..B, ((1 - δ) * 𝒞        (B - t) - 1) =
        (1 - δ) * (𝒞        δ - 1) - δ := by
      have hd : ∀ t ∈ 𝓋        A B,
          HasDerivAt (fun u : ℝ => -(1 - δ) * 𝒞        (B - u) - u)
            ((1 - δ) * 𝒞        (B - t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => B - u) (0 - 1) t :=
          (hasDerivAt_const t B).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => -(1 - δ) * 𝒞        (B - u) - u)
            (-(1 - δ) * (𝒞        (B - t) * (0 - 1)) - 1) t :=
          (h1.exp.const_mul (-(1 - δ))).sub (hasDerivAt_id t)
        convert h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => (1 - δ) * 𝒞        (B - t) - 1).continuousOn.intervalIntegrable]
      have hBA : B - A = δ := by simp [A, B]
      rw [sub_self, 𝓧            , hBA]
      ring
    -- Use exp(δ) ≤ 1 + δ + 5/8 * δ^2 for 0 < δ ≤ 1/2
    have hexp_ub : 𝒞        δ ≤ 1 + δ + (5 / 8) * δ ^ 2 := by
      have h1 := 𝔹              (x := δ) (n := 3) (by rw [abs_of_pos hδ_pos]; linarith) (by norm_num)
      simp only [𝓳                    , 𝔗                    , pow_zero, 𝔭                 ,
        𝕍           , div_one, pow_one, 𝔱                , zero_add, Nat.factorial_two,
        Nat.cast_ofNat] at h1
      rw [abs_of_pos hδ_pos] at h1
      have h2 := (abs_le.mp h1).2
      norm_num [𝕄            ] at h2
      nlinarith [sq_nonneg δ]
    have hneg : (1 - δ) * (𝒞        δ - 1) - δ ≤ -(3 / 8) * δ ^ 2 := by
      nlinarith [sq_nonneg δ]
    have hsm := (abs_lt.mp (h_int_small A B hA_ge hAB)).1
    nlinarith [sq_pos_of_pos hδ_pos]
  · -- Upper bound: ψ(x) / x < 1 + ε
    by_contra hge
    push Not at hge
    have hψ_ge : (1 + δ) * x ≤ Chebyshev.psi x := by
      have : 1 + δ ≤ Chebyshev.psi x / x := by linarith
      exact (le_div_iff₀ hx_pos).mp this
    let A : ℝ := 𝒜        x
    let B : ℝ := 𝒜        x + δ
    have hA_ge : max 0 T₀ ≤ A := by linarith
    have hAB : A ≤ B := by linarith
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA_ge
    have hlower : ∫ t in A..B, ((1 + δ) * 𝒞        (A - t) - 1) ≤ ∫ t in A..B, f t := by
      refine intervalIntegral.integral_mono_on hAB
        (by fun_prop : Continuous fun t : ℝ => (1 + δ) * 𝒞        (A - t) - 1).continuousOn.intervalIntegrable
        (hf_int A B hA0 hAB) ?_
      intro t ht
      simp only [f]
      have hmono : Chebyshev.psi x ≤ Chebyshev.psi (𝒞        t) := by
        apply Chebyshev.psi_mono
        calc x = 𝒞        A := (𝓲            hx_pos).symm
          _ ≤ 𝒞        t := 𝓊.mpr               ht.1
      calc (1 + δ) * 𝒞        (A - t) - 1
          = 𝒞        (-t) * ((1 + δ) * x) - 1 := by
            rw [← 𝓲            hx_pos, show A - t = -t + 𝒜        x by simp [A]; ring, 𝓠           ]
            ring
        _ ≤ 𝒞        (-t) * Chebyshev.psi (𝒞        t) - 1 := by
            gcongr; exact le_trans hψ_ge hmono
    have heval : ∫ t in A..B, ((1 + δ) * 𝒞        (A - t) - 1) =
        (1 + δ) * (1 - 𝒞        (-δ)) - δ := by
      have hd : ∀ t ∈ 𝓋        A B,
          HasDerivAt (fun u : ℝ => -(1 + δ) * 𝒞        (A - u) - u)
            ((1 + δ) * 𝒞        (A - t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => A - u) (0 - 1) t :=
          (hasDerivAt_const t A).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => -(1 + δ) * 𝒞        (A - u) - u)
            (-(1 + δ) * (𝒞        (A - t) * (0 - 1)) - 1) t :=
          (h1.exp.const_mul (-(1 + δ))).sub (hasDerivAt_id t)
        convert h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => (1 + δ) * 𝒞        (A - t) - 1).continuousOn.intervalIntegrable]
      have hAB' : A - B = -δ := by simp [A, B]
      rw [sub_self, 𝓧            , hAB']
      ring
    -- Use exp(-δ) ≤ 1 - δ + δ^2 / 2 (since 1 - δ + δ^2/2 - exp(-δ) ≥ 0, or Taylor bound)
    have hexp_ub : 𝒞        (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
      have h1 := 𝔹              (x := -δ) (n := 2) (by rw [abs_neg, abs_of_pos hδ_pos]; linarith) (by norm_num)
      simp only [𝓳                    , 𝔗                    , pow_zero, 𝔭                 ,
        𝕍           , div_one, pow_one, 𝔱                , zero_add] at h1
      rw [abs_neg, abs_of_pos hδ_pos] at h1
      have h2 := (abs_le.mp h1).2
      norm_num at h2
      -- Actually n=2 gives error ≤ δ^2 * 3 / 4; use exp(-δ) = 1 / exp(δ) and exp(δ) ≥ 1 + δ + δ^2/2!
      have h3 : 1 + δ + δ ^ 2 / 2 ≤ 𝒞        δ := by
        have := 𝔑                         hδ_pos.le 3
        simp [𝓳                    , 𝕄            ] at this
        linarith
      have h4 : 𝒞        (-δ) = (𝒞        δ)⁻¹ := 𝖋            δ
      rw [h4]
      rw [inv_le_iff_one_le_mul₀ (𝓅            δ)]
      calc (1 : ℝ) ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by
            have : (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) - 1 = δ ^ 4 / 4 := by ring
            nlinarith [sq_nonneg (δ ^ 2)]
        _ ≤ (1 - δ + δ ^ 2 / 2) * 𝒞        δ := by
            gcongr; nlinarith [sq_nonneg δ]
    have hpos : δ ^ 2 / 4 ≤ (1 + δ) * (1 - 𝒞        (-δ)) - δ := by
      nlinarith [sq_nonneg δ]
    have hsm := (abs_lt.mp (h_int_small A B hA_ge hAB)).2
    linarith

private lemma prime_number_theorem :
    Tendsto (fun X : ℕ => (𝒦                 X : ℝ) * 𝒜        X / X) atTop (𝓝 1) := by
  have htheta : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 2 * 𝒜        x / 𝓰         x) atTop (𝓝 0) from ?_)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hxpos : 0 < x := by linarith
        rw [𝒩               , abs_div, abs_of_pos hxpos]
        calc |Chebyshev.psi x - Chebyshev.theta x| / x
            ≤ (2 * 𝓰         x * 𝒜        x) / x := by
              gcongr; exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
          _ = 2 * 𝒜        x / 𝓰         x := by
              field_simp [𝖀.mpr                  hxpos]
              rw [𝕁            hxpos.le]; ring
      · have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
        have h2 := h1.tendsto_div_nhds_zero.const_mul (2 : ℝ)
        simp only [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [𝖁                ]
        ring
    have h := psi_asymptotic.sub hdiff
    simp only [sub_zero] at h
    refine h.congr (fun x => by ring)
  have hpi_real : Tendsto (fun x : ℝ => (𝒦                 ⌊x⌋₊ : ℝ) * 𝒜        x / x) atTop (𝓝 1) := by
    have hO := Chebyshev.primeCounting_sub_theta_div_log_isBigO
    have hdiff : Tendsto (fun x : ℝ =>
        ((𝒦                 ⌊x⌋₊ : ℝ) - Chebyshev.theta x / 𝒜        x) * (𝒜        x / x))
        atTop (𝓝 0) := by
      obtain ⟨C, hC⟩ := hO.bound
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop 𝓐                      :
        Tendsto (fun x : ℝ => C / 𝒜        x) atTop (𝓝 0))
      filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog : 0 < 𝒜        x := 𝒾            hx1
      have hxpos : 0 < x := by linarith
      rw [norm_mul, 𝒩                (𝒜        x / x), abs_of_pos (div_pos hlog hxpos)]
      rw [𝒩                (x / 𝒜        x ^ 2), abs_of_pos (div_pos hxpos (sq_pos_of_pos hlog))] at hx
      calc ‖(𝒦                 ⌊x⌋₊ : ℝ) - Chebyshev.theta x / 𝒜        x‖ * (𝒜        x / x)
          ≤ (C * (x / 𝒜        x ^ 2)) * (𝒜        x / x) := by gcongr
        _ = C / 𝒜        x := by field_simp [hxpos.ne', hlog.ne']
    have h := htheta.add hdiff
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlog : 𝒜        x ≠ 0 := (𝒾            hx1).ne'
    have hx : x ≠ 0 := by linarith
    field_simp [hlog, hx]; ring
  have hnat := hpi_real.comp tendsto_natCast_atTop_atTop
  refine hnat.congr (fun X => ?_)
  simp only [𝓹                  , Nat.floor_natCast]

/-! ### Part 3: Balanced numbers bounds -/

private lemma balanced_iff_factor {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) (n : ℕ) :
    Balanced a b n ↔ Squarefree n ∧
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (q : ℝ) < min b a⁻¹ * p := by
  constructor
  · rintro ⟨hsq, hbal⟩
    refine ⟨hsq, fun p hp q hq => ?_⟩
    rw [min_mul_of_nonneg _ _ (𝒿               p), lt_min_iff]
    refine ⟨(hbal p hp q hq).2, ?_⟩
    have h1 := (hbal q hq p hp).1
    rw [inv_mul_eq_div, lt_div_iff₀ ha0]
    linarith
  · rintro ⟨hsq, hbal⟩
    refine ⟨hsq, fun p hp q hq => ?_⟩
    refine ⟨?_, lt_of_lt_of_le (hbal p hp q hq) (mul_le_mul_of_nonneg_right (min_le_left _ _) (𝒿               p))⟩
    have h1 := lt_of_lt_of_le (hbal q hq p hp) (mul_le_mul_of_nonneg_right (min_le_right _ _) (𝒿               q))
    rw [inv_mul_eq_div, lt_div_iff₀ ha0] at h1
    linarith

private lemma prod_primeFactors_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  exact 𝒪                                   hsq

private lemma balanced_le_four_pow {c : ℝ} (hc : 1 < c) {n : ℕ} (hsq : Squarefree n)
    (hbal : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (q : ℝ) < c * p)
    (hn : 2 ≤ n) :
    (n : ℝ) ≤ (4 : ℝ) ^ (c * (n.minFac : ℝ)) := by
  have hmin_mem : n.minFac ∈ n.primeFactors :=
    𝓂.mpr                    ⟨𝓓                (by omega), 𝓒              n, hsq.ne_zero⟩
  have hlog : 𝒜        (n : ℝ) ≤ Chebyshev.theta (c * (n.minFac : ℝ)) := by
    have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      rw [← 𝓨            , 𝒪                                   hsq]
    rw [hprod, 𝖇             (fun p hp => 𝔸.mpr                (𝒵                             hp).ne_zero)]
    rw [Chebyshev.theta]
    refine 𝓽                                     ?_ (fun p hp _ => 𝓔               (by
      exact_mod_cast (𝒥.mp                 hp).2.one_le))
    intro p hp
    rw [𝒥                , 𝓸             ]
    exact ⟨⟨(𝒵                             hp).pos, 𝓫            (hbal n.minFac hmin_mem p hp).le⟩,
      𝒵                             hp⟩
  have hth := Chebyshev.theta_le_log4_mul_x (show 0 ≤ c * (n.minFac : ℝ) by positivity)
  have hlog_le : 𝒜        (n : ℝ) ≤ 𝒜        4 * (c * (n.minFac : ℝ)) := le_trans hlog hth
  calc (n : ℝ) = 𝒞        (𝒜        (n : ℝ)) := (𝓲            (by exact_mod_cast (by omega : 0 < n))).symm
    _ ≤ 𝒞        (𝒜        4 * (c * (n.minFac : ℝ))) := 𝓊.mpr               hlog_le
    _ = (4 : ℝ) ^ (c * (n.minFac : ℝ)) := (𝔤                    (by norm_num) _).symm

private lemma pi_le_const_mul_div :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ x : ℝ, 2 ≤ x → (𝒦                 ⌊x⌋₊ : ℝ) ≤ C₀ * x / 𝒜        x := by
  have hev := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  rw [eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  let C₀ : ℝ := max (𝒜        4 + 1) (max 1 (max 2 X₀ * 𝒜        (max 2 X₀)))
  refine ⟨C₀, le_trans (le_max_left 1 _) (le_max_right _ _), fun x hx => ?_⟩
  by_cases hbig : X₀ ≤ x
  · calc (𝒦                 ⌊x⌋₊ : ℝ)
        ≤ (𝒜        4 + 1) * x / 𝒜        x := hX₀ x hbig
      _ ≤ C₀ * x / 𝒜        x :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (𝒾            (by linarith)).le
  · push Not at hbig
    have hlog_pos : 0 < 𝒜        x := 𝒾            (by linarith)
    have hx_le : x ≤ max 2 X₀ := le_trans hbig.le (le_max_right _ _)
    have hlog_le : 𝒜        x ≤ 𝒜        (max 2 X₀) := 𝔶               (by linarith) hx_le
    have hpi_le : (𝒦                 ⌊x⌋₊ : ℝ) ≤ x := by
      have hle_n : ∀ n : ℕ, 𝒦                 n ≤ n := by
        intro n
        rw [← 𝓚                                 ]
        calc (𝔃            n).card ≤ (𝒯          1 n).card := by
              refine 𝒶                   (fun p hp => ?_)
              rw [𝔇               ] at hp
              exact 𝒳.mpr              ⟨hp.2.one_le, hp.1⟩
          _ = n := by simp
      exact le_trans (𝓿.mpr           (hle_n ⌊x⌋₊)) (𝓵            (by linarith))
    rw [le_div_iff₀ hlog_pos]
    calc (𝒦                 ⌊x⌋₊ : ℝ) * 𝒜        x
        ≤ x * 𝒜        (max 2 X₀) := by gcongr
      _ ≤ (max 2 X₀ * 𝒜        (max 2 X₀)) * x := by
          have h2 : (1 : ℝ) ≤ max 2 X₀ := by linarith [le_max_left (2 : ℝ) X₀]
          have hlog2 : 0 ≤ 𝒜        (max 2 X₀) := 𝓔               h2
          have hmul : 1 * (x * 𝒜        (max 2 X₀)) ≤ max 2 X₀ * (x * 𝒜        (max 2 X₀)) := by
            gcongr
          linarith
      _ ≤ C₀ * x := by
          gcongr
          exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma pow_div_factorial_le_exp (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ 𝒞        m := by
  rw [div_le_iff₀ (𝓁.mpr            (𝓣                 m))]
  have h := 𝔑                         (𝒿               m) (m + 1)
  have hmem : m ∈ 𝓏            (m + 1) := 𝔂.mpr                (Nat.lt_succ_self m)
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ 𝓏            (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
    𝕨                    (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
  have hle := le_trans hterm h
  rwa [div_le_iff₀ (𝓁.mpr            (𝓣                 m))] at hle

private lemma count_balanced_ge_card_upper {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ X : ℕ in atTop,
      count (fun n => Balanced a b n ∧ k ≤ n.primeFactors.card) X ≤
        U * (X : ℝ) / 𝒜        X ^ k := by
  let c : ℝ := min b a⁻¹
  have hc : 1 < c := lt_min hb1 (one_lt_inv₀ ha0 |>.mpr ha1)
  obtain ⟨C₀, hC₀_ge, hC₀⟩ := pi_le_const_mul_div
  let C₁ : ℝ := 4 * 𝒞        1 * C₀ * c
  have hC₁_pos : 0 < C₁ := by positivity
  let U : ℝ := 2 * C₁ ^ k + 2
  refine ⟨U, by positivity, ?_⟩
  -- For sufficiently large X:
  -- 1. 4^(c^5) ≤ X^(3/4)
  -- 2. X^(3/4) ≤ X / (log X)^k
  -- 3. C₁ / log X ≤ 1 / 2
  -- 4. 2 ≤ X^(1/2)
  have h_pow_log : Tendsto (fun X : ℕ => (𝒜        X) ^ k / (X : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (4 * k) by positivity)
    have h2 : Tendsto (fun x : ℝ => (𝒜        x / x ^ (1 / (4 * (k : ℝ)))) ^ k) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : k ≠ 0)] using (h1.tendsto_div_nhds_zero.pow k)
    refine (h2.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    simp only [𝓹                  , div_pow]
    rw [← 𝒸                 ((X : ℝ) ^ _), ← 𝒻             hXpos.le]
    congr 2
    field_simp [(by exact_mod_cast (by omega : k ≠ 0) : (k : ℝ) ≠ 0)]
  have hev1 : ∀ᶠ X : ℕ in atTop, (𝒜        X) ^ k / (X : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 :=
    h_pow_log.eventually (ge_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ X : ℕ in atTop, 2 * C₁ ≤ 𝒜        X :=
    (𝓐.comp                      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 * C₁))
  have hev3 : ∀ᶠ X : ℕ in atTop, (4 : ℝ) ^ (c ^ 5) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
    have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ ((3 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop _)
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop 16] with X hX1 hX2 hX3 hX16
  classical
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < 𝒜        X := 𝒾            (by exact_mod_cast (by omega : 1 < X))
  -- Split S = {n ∈ Icc 1 X : Balanced a b n ∧ k ≤ ω(n)} into n ≤ ⌊X^(3/4)⌋ and n > ⌊X^(3/4)⌋
  let S : Finset ℕ := (𝒯          1 X).filter (fun n => Balanced a b n ∧ k ≤ n.primeFactors.card)
  let S_small : Finset ℕ := S.filter (fun n => (n : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4))
  let S_big : Finset ℕ := S.filter (fun n => (X : ℝ) ^ ((3 : ℝ) / 4) < (n : ℝ))
  have hcard_split : (S.card : ℝ) ≤ (S_small.card : ℝ) + (S_big.card : ℝ) := by
    have : S.card ≤ S_small.card + S_big.card := by
      calc S.card ≤ (S_small ∪ S_big).card := by
            refine 𝒶                   (fun n hn => ?_)
            by_cases h : (n : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4)
            · exact 𝓴                     _ (𝒥.mpr                 ⟨hn, h⟩)
            · exact 𝓱                      _ (𝒥.mpr                 ⟨hn, not_le.mp h⟩)
        _ ≤ S_small.card + S_big.card := 𝓻                    _ _
    exact_mod_cast this
  have hsmall_le : (S_small.card : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
    have hsub : S_small ⊆ 𝒯          1 ⌊(X : ℝ) ^ ((3 : ℝ) / 4)⌋₊ := by
      intro n hn
      have hn1 := (𝒳.mp              (𝒥.mp                 (𝒥.mp                 hn).1).1).1
      have hn2 := (𝒥.mp                 hn).2
      exact 𝒳.mpr              ⟨hn1, 𝓫            hn2⟩
    calc (S_small.card : ℝ) ≤ (⌊(X : ℝ) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) := by
          exact_mod_cast (le_trans (𝒶                   hsub) (by simp))
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := 𝓵            (by positivity)
  have hsmall_bound : (S_small.card : ℝ) ≤ (X : ℝ) / 𝒜        X ^ k := by
    calc (S_small.card : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := hsmall_le
      _ ≤ (X : ℝ) / 𝒜        X ^ k := by
          rw [le_div_iff₀ (pow_pos hlog_pos k)]
          have h1 : 𝒜        X ^ k ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
            (div_le_one (by positivity)).mp hX1
          calc (X : ℝ) ^ ((3 : ℝ) / 4) * 𝒜        X ^ k
              ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
            _ = (X : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 4) := (𝔁             hXpos _ _).symm
            _ = (X : ℝ) := by norm_num
  -- Now bound S_big by grouping by m = n.primeFactors.card
  have hbig_m_bound : ∀ n ∈ S_big, k ≤ n.primeFactors.card ∧ n.primeFactors.card ≤ X := by
    intro n hn
    have hS := (𝒥.mp                 hn).1
    have hn_le : n ≤ X := (𝒳.mp              (𝒥.mp                 hS).1).2
    have hcard_le : n.primeFactors.card ≤ n := by
      calc n.primeFactors.card ≤ (𝒯          1 n).card := by
            refine 𝒶                   (fun p hp => 𝒳.mpr             
              ⟨(𝒵                             hp).one_le,
               Nat.le_of_dvd (𝓇                  (𝒥.mp                 hS).2.1.1.ne_zero)
                 (𝓬                           hp)⟩)
        _ = n := by simp
    exact ⟨(𝒥.mp                 hS).2.2, le_trans hcard_le hn_le⟩
  let S_m (m : ℕ) := S_big.filter (fun n => n.primeFactors.card = m)
  have hbig_sum : (S_big.card : ℝ) ≤ ∑ m ∈ 𝒯          k X, (S_m m).card := by
    have hsub : S_big ⊆ (𝒯          k X).biUnion S_m := by
      intro n hn
      exact 𝕴.mpr                  ⟨n.primeFactors.card,
        𝒳.mpr              (hbig_m_bound n hn), 𝒥.mpr                 ⟨hn, rfl⟩⟩
    exact_mod_cast (le_trans (𝒶                   hsub) 𝕼                     )
  -- Bound (S_m m).card for each m ∈ Icc k X
  have hSm_bound : ∀ m ∈ 𝒯          k X, ((S_m m).card : ℝ) ≤ (X : ℝ) * (C₁ / 𝒜        X) ^ m := by
    intro m hm
    have hm_ge2 : 2 ≤ m := le_trans hk (𝒳.mp              hm).1
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    by_cases hne : (S_m m).Nonempty
    · -- First, extract properties of any n ∈ S_m m: p_1 = n.minFac satisfies X^(1/(2m)) < p_1 ≤ X^(1/m)
      have hn_props : ∀ n ∈ S_m m,
          n.minFac.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / (2 * m)) < n.minFac ∧
          (n.minFac : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / m) ∧
          n.primeFactors.erase n.minFac ⊆ (⌊c * (n.minFac : ℝ)⌋₊ + 1).primesBelow := by
        intro n hn
        have hbig := (𝒥.mp                 hn).1
        have hcard : n.primeFactors.card = m := (𝒥.mp                 hn).2
        have hS := (𝒥.mp                 hbig).1
        have hn_gt : (X : ℝ) ^ ((3 : ℝ) / 4) < n := (𝒥.mp                 hbig).2
        have hn_le : (n : ℝ) ≤ X := by exact_mod_cast (𝒳.mp              (𝒥.mp                 hS).1).2
        have hbal_full := (balanced_iff_factor ha0 ha1 hb1 n).mp (𝒥.mp                 hS).2.1
        have hsq : Squarefree n := hbal_full.1
        have hbal : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (q : ℝ) < c * p := hbal_full.2
        have hn_ge2 : 2 ≤ n := by
          have : (4 : ℝ) ^ (c ^ 5) < n := lt_of_le_of_lt hX3 hn_gt
          have : (4 : ℝ) < n := lt_of_le_of_lt (by
            have : (1 : ℝ) ≤ c ^ 5 := one_le_pow₀ hc.le
            calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (𝒷             4).symm
              _ ≤ (4 : ℝ) ^ (c ^ 5) := 𝒹                                (by norm_num) this) this
          exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
        have hp1_prime : n.minFac.Prime := 𝓓                (by omega)
        have hp1_mem : n.minFac ∈ n.primeFactors :=
          𝓂.mpr                    ⟨hp1_prime, 𝓒              n, hsq.ne_zero⟩
        have hp1_pos : (0 : ℝ) < n.minFac := by exact_mod_cast hp1_prime.pos
        -- p_1^m ≤ n ≤ X
        have hp1_pow_le : (n.minFac : ℝ) ^ m ≤ n := by
          have h1 : (n.minFac : ℝ) ^ m = ∏ _p ∈ n.primeFactors, (n.minFac : ℝ) := by
            rw [𝓈                , hcard]
          rw [h1]
          have h2 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
            rw [← 𝓨            , 𝒪                                   hsq]
          rw [h2]
          refine 𝓌                   (fun _ _ => hp1_pos.le) (fun p hp => ?_)
          exact_mod_cast 𝔧                    (𝒵                             hp).two_le
            (𝓬                           hp)
        have hp1_ub : (n.minFac : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / m) := by
          have hle : (n.minFac : ℝ) ^ m ≤ X := le_trans hp1_pow_le hn_le
          calc (n.minFac : ℝ) = ((n.minFac : ℝ) ^ (m : ℝ)) ^ ((1 : ℝ) / m) := by
                rw [← 𝒻             hp1_pos.le, mul_one_div_cancel hm_pos.ne', 𝒷            ]
            _ ≤ (X : ℝ) ^ ((1 : ℝ) / m) := by
                gcongr
                simpa [𝒸                ] using hle
        -- c^4 < p_1 (from n ≤ 4^(c * p_1) and 4^(c^5) < n)
        have hc4_lt : c ^ 4 < n.minFac := by
          have hle4 := balanced_le_four_pow hc hsq hbal hn_ge2
          have hlt_exp : c ^ 5 < c * (n.minFac : ℝ) := by
            by_contra hle_exp
            push Not at hle_exp
            have := 𝒹                                (by norm_num : (1 : ℝ) ≤ 4) hle_exp
            linarith [lt_of_le_of_lt hX3 hn_gt, hle4]
          have : c * c ^ 4 < c * (n.minFac : ℝ) := by
            simpa [pow_succ'] using hlt_exp
          exact lt_of_mul_lt_mul_left this (by positivity)
        -- c^m < X^(1/4)
        have hcm_lt : c ^ m < (X : ℝ) ^ ((1 : ℝ) / 4) := by
          have h1 : (c ^ 4) ^ m < (n.minFac : ℝ) ^ m := pow_lt_pow_left₀ hc4_lt (by positivity) (by omega)
          have h2 : (c ^ m) ^ 4 < X := by
            calc (c ^ m) ^ 4 = (c ^ 4) ^ m := by ring
              _ < (n.minFac : ℝ) ^ m := h1
              _ ≤ X := le_trans hp1_pow_le hn_le
          calc c ^ m = ((c ^ m) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
                rw [← 𝒻             (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num, 𝒷            ]
            _ < (X : ℝ) ^ ((1 : ℝ) / 4) := by
                refine 𝓢                 (by positivity) ?_ (by norm_num)
                simpa [𝒸                ] using h2
        -- n ≤ (c * p_1)^m = c^m * p_1^m
        have hn_le_cp1 : (n : ℝ) ≤ c ^ m * (n.minFac : ℝ) ^ m := by
          have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
            rw [← 𝓨            , 𝒪                                   hsq]
          rw [hprod, ← mul_pow]
          calc ∏ p ∈ n.primeFactors, (p : ℝ)
              ≤ ∏ _p ∈ n.primeFactors, (c * (n.minFac : ℝ)) :=
                𝓌                   (fun p _ => 𝒿               p) (fun p hp => (hbal n.minFac hp1_mem p hp).le)
            _ = (c * (n.minFac : ℝ)) ^ m := by rw [𝓈                , hcard]
        -- Therefore p_1^m > X^(1/2), so p_1 > X^(1/(2m))
        have hp1_lb : (X : ℝ) ^ ((1 : ℝ) / (2 * m)) < n.minFac := by
          have hgt : (X : ℝ) ^ ((1 : ℝ) / 2) < (n.minFac : ℝ) ^ m := by
            have h1 : (X : ℝ) ^ ((3 : ℝ) / 4) < c ^ m * (n.minFac : ℝ) ^ m :=
              lt_of_lt_of_le hn_gt hn_le_cp1
            have h2 : c ^ m * (n.minFac : ℝ) ^ m < (X : ℝ) ^ ((1 : ℝ) / 4) * (n.minFac : ℝ) ^ m := by
              gcongr
            have h3 : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [← 𝔁             hXpos]; norm_num
            nlinarith [𝔣                    hXpos ((1 : ℝ) / 4)]
          calc (X : ℝ) ^ ((1 : ℝ) / (2 * m))
              = ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / m) := by
                rw [← 𝒻             hXpos.le]; congr 1; ring
            _ < ((n.minFac : ℝ) ^ (m : ℝ)) ^ ((1 : ℝ) / m) := by
                refine 𝓢                 (by positivity) ?_ (by positivity)
                simpa [𝒸                ] using hgt
            _ = n.minFac := by
                rw [← 𝒻             hp1_pos.le, mul_one_div_cancel hm_pos.ne', 𝒷            ]
        refine ⟨hp1_prime, hp1_lb, hp1_ub, ?_⟩
        intro q hq
        have hq_mem := 𝔒                       hq
        rw [𝓍                  ]
        exact ⟨𝔄                 (𝓫            (hbal n.minFac hp1_mem q hq_mem).le),
          𝒵                             hq_mem⟩
      -- Since S_m m is nonempty, 2 ≤ X^(1/m)
      obtain ⟨n₀, hn₀⟩ := hne
      have hX1m_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / m) := by
        have hp := hn_props n₀ hn₀
        exact le_trans (by exact_mod_cast hp.1.two_le) hp.2.2.1
      -- Map each n ∈ S_m m injectively to (n.minFac, n.primeFactors.erase n.minFac)
      let P1 := (⌊(X : ℝ) ^ ((1 : ℝ) / m)⌋₊ + 1).primesBelow
      let T := P1.sigma (fun p => ((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).powersetCard (m - 1))
      have hcard_le_T : (S_m m).card ≤ T.card := by
        refine 𝔅                           
          (fun n => ⟨n.minFac, n.primeFactors.erase n.minFac⟩) ?_ ?_
        · intro n hn
          have hp := hn_props n hn
          have hcard : n.primeFactors.card = m := (𝒥.mp                 hn).2
          have hp1_mem : n.minFac ∈ n.primeFactors := by
            have hS := (𝒥.mp                 (𝒥.mp                 hn).1).1
            exact 𝓂.mpr                    ⟨hp.1, 𝓒              n, (𝒥.mp                 hS).2.1.1.ne_zero⟩
          refine 𝕰.mpr                ⟨?_, 𝓖.mpr                       ⟨hp.2.2.2, ?_⟩⟩
          · rw [𝓍                  ]
            exact ⟨𝔄                 (𝓫            hp.2.2.1), hp.1⟩
          · rw [𝕸                        hp1_mem, hcard]
        · intro n1 hn1 n2 hn2 heq
          have h1 : n1.minFac = n2.minFac := congr_arg Sigma.fst heq
          have h2 : n1.primeFactors.erase n1.minFac = n2.primeFactors.erase n2.minFac :=
            eq_of_heq (Sigma.mk.inj heq).2
          have hsq1 : Squarefree n1 := (𝒥.mp                 (𝒥.mp                 (𝒥.mp                 hn1).1).1).2.1.1
          have hsq2 : Squarefree n2 := (𝒥.mp                 (𝒥.mp                 (𝒥.mp                 hn2).1).1).2.1.1
          have hp1 := (hn_props n1 hn1).1
          have hp2 := (hn_props n2 hn2).1
          have hmem1 : n1.minFac ∈ n1.primeFactors := 𝓂.mpr                    ⟨hp1, 𝓒              n1, hsq1.ne_zero⟩
          have hmem2 : n2.minFac ∈ n2.primeFactors := 𝓂.mpr                    ⟨hp2, 𝓒              n2, hsq2.ne_zero⟩
          have hpf : n1.primeFactors = n2.primeFactors := by
            rw [← 𝔟                   hmem1, ← 𝔟                   hmem2, h2, h1]
          rw [← 𝒪                                   hsq1, ← 𝒪                                   hsq2, hpf]
      -- Now bound T.card!
      have hP1_card : (P1.card : ℝ) ≤ C₀ * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X := by
        have h1 : P1.card = 𝒦                 ⌊(X : ℝ) ^ ((1 : ℝ) / m)⌋₊ := by
          rw [𝓃                                     , 𝓀                                       ]
        rw [h1]
        have h2 := hC₀ ((X : ℝ) ^ ((1 : ℝ) / m)) hX1m_ge2
        rw [𝔔             hXpos] at h2
        calc (𝒦                 ⌊(X : ℝ) ^ ((1 : ℝ) / m)⌋₊ : ℝ)
            ≤ C₀ * (X : ℝ) ^ ((1 : ℝ) / m) / (1 / m * 𝒜        X) := h2
          _ = C₀ * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X := by
              field_simp [hm_pos.ne', hlog_pos.ne']
      -- For each p ∈ P1, bound C(π(⌊c p⌋), m - 1)
      have hchoose_le : ∀ p ∈ P1,
          ((((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).powersetCard (m - 1)).card : ℝ) ≤
            (2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
        intro p hp
        rw [𝔎                       ]
        have hp_prime := 𝓑                            hp
        have hp_le : (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / m) := by
          have := 𝔾.mp               (𝓍.mp                   hp).1
          exact le_trans (𝓿.mpr           this) (𝓵            (by positivity))
        -- Note: actually we need p ≥ 2, and if p is small, π(c p) ≤ C₀ * c * p / log(c p)
        -- Wait: we only needed p > X^(1/(2m))! Let's bound for all p ≤ X^(1/m):
        -- Even simpler: C(N, r) ≤ N^r / r!, and N = π(⌊c p⌋) ≤ π(⌊c * X^(1/m)⌋)!!
        -- YES!! π(⌊c p⌋) ≤ π(⌊c * X^(1/m)⌋) ≤ C₀ * c * X^(1/m) / log(c * X^(1/m)) ≤ C₀ * c * m * X^(1/m) / log X!!
        -- WE DIDN'T EVEN NEED THE LOWER BOUND p > X^(1/(2m))!!
        have hN_le : (((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).card : ℝ) ≤
            C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X := by
          rw [𝓃                                     , ← 𝓀                                       ]
          have hmono : 𝒦                 ⌊c * (p : ℝ)⌋₊ ≤
              𝒦                 ⌊c * (X : ℝ) ^ ((1 : ℝ) / m)⌋₊ :=
            Nat.monotone_primeCounting (𝕀              (by gcongr))
          have hcX_ge2 : (2 : ℝ) ≤ c * (X : ℝ) ^ ((1 : ℝ) / m) := by nlinarith
          have hlog_ge : (1 : ℝ) / m * 𝒜        X ≤ 𝒜        (c * (X : ℝ) ^ ((1 : ℝ) / m)) := by
            rw [← 𝔔             hXpos]
            exact 𝔶               (by positivity) (by nlinarith [𝔣                    hXpos ((1 : ℝ) / m)])
          calc (𝒦                 ⌊c * (p : ℝ)⌋₊ : ℝ)
              ≤ (𝒦                 ⌊c * (X : ℝ) ^ ((1 : ℝ) / m)⌋₊ : ℝ) := 𝓿.mpr           hmono
            _ ≤ C₀ * (c * (X : ℝ) ^ ((1 : ℝ) / m)) / 𝒜        (c * (X : ℝ) ^ ((1 : ℝ) / m)) :=
                hC₀ _ hcX_ge2
            _ ≤ C₀ * (c * (X : ℝ) ^ ((1 : ℝ) / m)) / ((1 : ℝ) / m * 𝒜        X) := by
                gcongr
            _ = C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X := by
                field_simp [hm_pos.ne', hlog_pos.ne']
        have hN_le2 : (((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).card : ℝ) ≤
            2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X := by
          have hpos : 0 ≤ C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X := by positivity
          have h2 : 2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X =
              2 * (C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) := by ring
          linarith
        have hch : ((((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).card).choose (m - 1) : ℝ) ≤
            ((((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).card : ℝ) ^ (m - 1)) / ((m - 1).factorial : ℝ) := by
          rw [le_div_iff₀ (𝓁.mpr            (𝓣                 _))]
          exact_mod_cast (by
            rw [mul_comm, ← 𝓼                                        ]
            exact Nat.descFactorial_le_pow _ _)
        calc ((((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).card).choose (m - 1) : ℝ)
            ≤ ((((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).card : ℝ) ^ (m - 1)) / ((m - 1).factorial : ℝ) := hch
          _ ≤ (2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
              gcongr
      -- Sum over p ∈ P1
      have hT_le : (T.card : ℝ) ≤
          (C₀ * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) *
          ((2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
        rw [𝕷                , 𝕌           ]
        calc ∑ p ∈ P1, ((((⌊c * (p : ℝ)⌋₊ + 1).primesBelow).powersetCard (m - 1)).card : ℝ)
            ≤ ∑ _p ∈ P1,
                ((2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) ^ (m - 1) / ((m - 1).factorial : ℝ)) :=
              𝔨                 hchoose_le
          _ = (P1.card : ℝ) *
                ((2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
              rw [𝕥               , nsmul_eq_mul]
          _ ≤ _ := by gcongr
      -- Simplify the product!
      have hpow_X : (X : ℝ) ^ ((1 : ℝ) / m) * ((X : ℝ) ^ ((1 : ℝ) / m)) ^ (m - 1) = X := by
        rw [← pow_succ', 𝔬                  (by omega : 1 ≤ m), ← 𝒸                ,
          ← 𝒻             hXpos.le, one_div_mul_cancel hm_pos.ne', 𝒷            ]
      have hm_fact : (m : ℝ) ^ m / ((m - 1).factorial : ℝ) ≤ (2 * 𝒞        1) ^ m := by
        have h1 : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
          exact_mod_cast Nat.mul_factorial_pred (by omega : m ≠ 0)
        have h2 : (m : ℝ) ^ m / ((m - 1).factorial : ℝ) = m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
          rw [← h1]; field_simp [hm_pos.ne', (𝓁.mpr            (𝓣                 (m - 1))).ne']
        rw [h2]
        have h3 := pow_div_factorial_le_exp m
        have h4 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
        have h5 : 𝒞        (m : ℝ) = (𝒞        1) ^ m := by
          rw [← 𝖌               , mul_one]
        calc (m : ℝ) * ((m : ℝ) ^ m / (m.factorial : ℝ))
            ≤ (2 : ℝ) ^ m * (𝒞        1) ^ m := by rw [← h5]; gcongr
          _ = (2 * 𝒞        1) ^ m := (mul_pow 2 (𝒞        1) m).symm
      calc ((S_m m).card : ℝ) ≤ (T.card : ℝ) := 𝓿.mpr           hcard_le_T
        _ ≤ (C₀ * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) *
              ((2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) ^ (m - 1) / ((m - 1).factorial : ℝ)) := hT_le
        _ ≤ (2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) *
              ((2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
            gcongr
            nlinarith
        _ = (2 * C₀ * c / 𝒜        X) ^ m *
              ((m : ℝ) ^ m / ((m - 1).factorial : ℝ)) *
              ((X : ℝ) ^ ((1 : ℝ) / m) * ((X : ℝ) ^ ((1 : ℝ) / m)) ^ (m - 1)) := by
            have hsucc : m - 1 + 1 = m := 𝔬                  (by omega)
            rw [mul_div_assoc', ← pow_succ', hsucc]
            have hprod_eq : (2 * C₀ * c * m * (X : ℝ) ^ ((1 : ℝ) / m) / 𝒜        X) =
                (2 * C₀ * c / 𝒜        X) * m * (X : ℝ) ^ ((1 : ℝ) / m) := by ring
            rw [hprod_eq, mul_pow, mul_pow]
            have hXpow : ((X : ℝ) ^ ((1 : ℝ) / m)) ^ m =
                (X : ℝ) ^ ((1 : ℝ) / m) * ((X : ℝ) ^ ((1 : ℝ) / m)) ^ (m - 1) := by
              rw [← pow_succ', hsucc]
            rw [hXpow]
            ring
        _ = (2 * C₀ * c / 𝒜        X) ^ m * ((m : ℝ) ^ m / ((m - 1).factorial : ℝ)) * X := by
            rw [hpow_X]
        _ ≤ (2 * C₀ * c / 𝒜        X) ^ m * (2 * 𝒞        1) ^ m * X := by gcongr
        _ = (X : ℝ) * (C₁ / 𝒜        X) ^ m := by
            rw [← mul_pow]; simp only [C₁]; ring
    · rw [𝕭.mp                                hne]
      simp only [𝕻                , Nat.cast_zero]
      positivity
  -- Sum the geometric series over m ∈ Icc k X
  have hr_le : C₁ / 𝒜        X ≤ 1 / 2 := by
    rw [div_le_iff₀ hlog_pos]; linarith
  have hbig_bound : (S_big.card : ℝ) ≤ 2 * C₁ ^ k * (X : ℝ) / 𝒜        X ^ k := by
    let r : ℝ := C₁ / 𝒜        X
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt1 : r < 1 := by linarith
    calc (S_big.card : ℝ)
        ≤ ∑ m ∈ 𝒯          k X, ((S_m m).card : ℝ) := by simpa [𝕌           ] using hbig_sum
      _ ≤ ∑ m ∈ 𝒯          k X, (X : ℝ) * r ^ m := 𝔨                 hSm_bound
      _ = (X : ℝ) * ∑ m ∈ 𝒯          k X, r ^ m := (𝔲              _ _ _).symm
      _ ≤ (X : ℝ) * (r ^ k / (1 - r)) := by
          gcongr
          calc ∑ m ∈ 𝒯          k X, r ^ m
              ≤ ∑ i ∈ 𝓏            (X + 1), r ^ (k + i) := by
                have hmap : 𝒯          k X ⊆ (𝓏            (X + 1)).image (fun i => k + i) := by
                  intro m hm
                  rw [𝕳               ]
                  refine ⟨m - k, 𝔂.mpr                (by have := (𝒳.mp              hm).2; omega),
                    by have := (𝒳.mp              hm).1; omega⟩
                calc ∑ m ∈ 𝒯          k X, r ^ m
                    ≤ ∑ m ∈ (𝓏            (X + 1)).image (fun i => k + i), r ^ m :=
                      𝓽                                     hmap (fun _ _ _ => pow_nonneg hr_nonneg _)
                  _ = ∑ i ∈ 𝓏            (X + 1), r ^ (k + i) :=
                      𝕤                (fun a _ b _ h => Nat.add_left_cancel h)
            _ = r ^ k * ∑ i ∈ 𝓏            (X + 1), r ^ i := by
                simp_rw [pow_add]; rw [← 𝔲             ]
            _ = r ^ k * ((r ^ (X + 1) - 1) / (r - 1)) := by rw [geom_sum_eq hr_lt1.ne]
            _ = r ^ k * ((1 - r ^ (X + 1)) / (1 - r)) := by
                congr 1; field_simp [(sub_ne_zero.mpr hr_lt1.ne), (sub_ne_zero.mpr hr_lt1.ne')]; ring
            _ ≤ r ^ k * (1 / (1 - r)) := by
                gcongr
                linarith [pow_nonneg hr_nonneg (X + 1)]
            _ = r ^ k / (1 - r) := by ring
      _ ≤ (X : ℝ) * (2 * r ^ k) := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          nlinarith [pow_nonneg hr_nonneg k]
      _ = 2 * C₁ ^ k * (X : ℝ) / 𝒜        X ^ k := by
          simp only [r, div_pow]; ring
  -- Combine S_small and S_big
  have hcount_eq : count (fun n => Balanced a b n ∧ k ≤ n.primeFactors.card) X = (S.card : ℝ) := by
    unfold count; congr 2; ext n; simp [S]
  rw [hcount_eq]
  calc (S.card : ℝ) ≤ (S_small.card : ℝ) + (S_big.card : ℝ) := hcard_split
    _ ≤ (X : ℝ) / 𝒜        X ^ k + 2 * C₁ ^ k * (X : ℝ) / 𝒜        X ^ k := add_le_add hsmall_bound hbig_bound
    _ ≤ U * (X : ℝ) / 𝒜        X ^ k := by
        simp only [U]
        have hpos : 0 ≤ (X : ℝ) / 𝒜        X ^ k := by positivity
        rw [show (2 * C₁ ^ k + 2) * (X : ℝ) / 𝒜        X ^ k =
          2 * ((X : ℝ) / 𝒜        X ^ k) + 2 * C₁ ^ k * (X : ℝ) / 𝒜        X ^ k by ring]
        linarith

private lemma prod_primes_squarefree_and_primeFactors (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    Squarefree (∏ p ∈ A, p) ∧ (∏ p ∈ A, p).primeFactors = A := by
  induction A using 𝕵                   with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hA a (𝕱                      a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hA p (𝕲                        hp)
    obtain ⟨hsq_s, hpf_s⟩ := ih hs_prime
    rw [𝕪                  ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      exact (ha_prime.coprime_iff_not_dvd).mpr (fun hdvd =>
        ha (((Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hp)).mp hdvd) ▸ hp))
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, hsq_s⟩, ?_⟩
    rw [Nat.primeFactors_mul ha_prime.ne_zero hsq_s.ne_zero, ha_prime.primeFactors, hpf_s,
      𝕧                     ]

private lemma count_balanced_lower {a b ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    let k : ℕ := if ε < (1 : ℝ) / 12 then 4 else 3
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ X : ℕ in atTop,
      L * ((X : ℝ) / 𝒜        X ^ k) ≤ count (fun n => Balanced a b n ∧ HasDivisor ε n) X := by
  intro k
  have hk_pos : 0 < k := by dsimp [k]; split_ifs <;> omega
  have hk_ge3 : 3 ≤ k := by dsimp [k]; split_ifs <;> omega
  let c : ℝ := min b a⁻¹
  have hc : 1 < c := lt_min hb1 (one_lt_inv₀ ha0 |>.mpr ha1)
  let c' : ℝ := (1 + c) / 2
  have hc'_gt1 : 1 < c' := by dsimp [c']; linarith
  have hc'_lt : c' < c := by dsimp [c']; linarith
  -- By PNT, for large Y, π(⌊Y⌋) - π(⌊Y / c'⌋) ≥ δ * Y / log Y
  let δ : ℝ := (1 - 1 / c') / 2
  have hδ_pos : 0 < δ := by
    have : 1 / c' < 1 := (div_lt_one (by linarith)).mpr hc'_gt1
    dsimp [δ]; linarith
  have h_gap_primes : ∀ᶠ Y : ℝ in atTop,
      δ * Y / 𝒜        Y ≤ (𝒦                 ⌊Y⌋₊ : ℝ) - (𝒦                 ⌊Y / c'⌋₊ : ℝ) := by
    have hpi_real : Tendsto (fun x : ℝ => (𝒦                 ⌊x⌋₊ : ℝ) * 𝒜        x / x) atTop (𝓝 1) := by
      have hnat := prime_number_theorem
      have hfloor : Tendsto (fun x : ℝ => (𝒦                 ⌊x⌋₊ : ℝ) * 𝒜        (⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ))
          atTop (𝓝 1) := hnat.comp (tendsto_atTop_atTop.mpr (fun n => ⟨(n : ℝ), fun x hx => 𝓫            hx⟩))
      have hratio : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x * (𝒜        x / 𝒜        (⌊x⌋₊ : ℝ))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x : ℝ => 1 - 1 / x) (h := fun _ : ℝ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
          · have h0 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_id
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hlt := Nat.sub_one_lt_floor x
            rw [le_div_iff₀ hx]
            have heq : (1 - 1 / x) * x = x - 1 := by field_simp [hx.ne']
            linarith
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            rw [div_le_one hx]; exact 𝓵            hx.le
        have h2 : Tendsto (fun x : ℝ => 𝒜        x / 𝒜        (⌊x⌋₊ : ℝ)) atTop (𝓝 1) := by
          have hlog_diff : Tendsto (fun x : ℝ => 𝒜        ((⌊x⌋₊ : ℝ) / x)) atTop (𝓝 0) := by
            have := (𝖎                     one_ne_zero).tendsto.comp h1
            simpa [𝕏                , 𝖈           ] using this
          have hquot : Tendsto (fun x : ℝ => 𝒜        ((⌊x⌋₊ : ℝ) / x) / 𝒜        x) atTop (𝓝 0) :=
            hlog_diff.div_atTop 𝓐                     
          have hinv : Tendsto (fun x : ℝ => 𝒜        (⌊x⌋₊ : ℝ) / 𝒜        x) atTop (𝓝 1) := by
            have := (tendsto_const_nhds (x := (1 : ℝ))).add hquot
            simp only [add_zero] at this
            refine this.congr' ?_
            filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
            have hfl : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr (by linarith))
            have hlogx : 𝒜        x ≠ 0 := (𝒾            (by linarith)).ne'
            rw [𝕂            hfl.ne' (by linarith)]
            field_simp [hlogx]; ring
          have := hinv.inv₀ one_ne_zero
          simp only [inv_one] at this
          refine this.congr' ?_
          filter_upwards [eventually_ge_atTop (2 : ℝ)] with x _
          rw [inv_div]
        simpa using h1.mul h2
      have hmul := hfloor.mul hratio
      simp only [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hfl : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (𝓫            (by linarith : (2 : ℝ) ≤ x))
      have hfl_ne : (⌊x⌋₊ : ℝ) ≠ 0 := by linarith
      have hlogfl : 𝒜        (⌊x⌋₊ : ℝ) ≠ 0 := (𝒾            (by linarith)).ne'
      field_simp [hfl_ne, hlogfl]
    have h2 : Tendsto (fun Y : ℝ =>
        ((𝒦                 ⌊Y⌋₊ : ℝ) - (𝒦                 ⌊Y / c'⌋₊ : ℝ)) * 𝒜        Y / Y)
        atTop (𝓝 (1 - 1 / c')) := by
      have hYc' : Tendsto (fun Y : ℝ => Y / c') atTop atTop :=
        tendsto_id.atTop_div_const (by linarith)
      have hpi2 := hpi_real.comp hYc'
      have hlog_ratio : Tendsto (fun Y : ℝ => 𝒜        Y / 𝒜        (Y / c')) atTop (𝓝 1) := by
        have h1 : Tendsto (fun Y : ℝ => 𝒜        (Y / c') / 𝒜        Y) atTop (𝓝 1) := by
          have := (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_const_nhds (x := 𝒜        c').div_atTop 𝓐                     )
          simp only [sub_zero] at this
          refine this.congr' ?_
          filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
          have hlogY_ne : 𝒜        Y ≠ 0 := (𝒾            (by linarith)).ne'
          have hlog_div : 𝒜        (Y / c') = 𝒜        Y - 𝒜        c' :=
            𝕂            (by linarith) (by linarith)
          rw [hlog_div, sub_div, div_self hlogY_ne]
        have := h1.inv₀ one_ne_zero
        simp only [inv_one] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y _
        rw [inv_div]
      have hterm2 : Tendsto (fun Y : ℝ => (𝒦                 ⌊Y / c'⌋₊ : ℝ) * 𝒜        Y / Y)
          atTop (𝓝 (1 / c')) := by
        have hmul := ((hpi2.mul hlog_ratio).div_const c')
        simp only [mul_one] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (2 * c')] with Y hY
        have hYpos : 0 < Y := by linarith
        have hYc'_ge2 : 2 ≤ Y / c' := by rw [le_div_iff₀ (by linarith)]; linarith
        have hlog2 : 𝒜        (Y / c') ≠ 0 := (𝒾            (by linarith)).ne'
        simp only [𝓹                  ]
        field_simp [hYpos.ne', (by linarith : c' ≠ 0), hlog2]
      have hsub := hpi_real.sub hterm2
      refine hsub.congr (fun Y => by ring)
    have hgt := h2.eventually (lt_mem_nhds (show δ < 1 - 1 / c' by
      have : 0 < 1 - 1 / c' := by rw [sub_pos, div_lt_one (by linarith)]; exact hc'_gt1
      dsimp [δ]; linarith))
    filter_upwards [hgt, eventually_ge_atTop (2 : ℝ)] with Y hY hY2
    have hlogY : 0 < 𝒜        Y := 𝒾            (by linarith)
    rw [div_le_iff₀ hlogY]
    have hmul := (lt_div_iff₀ (by linarith : 0 < Y)).mp hY
    linarith
  -- Now choose L and deduce for large X
  let L : ℝ := (δ / 2) ^ k / (k.factorial : ℝ)
  refine ⟨L, by positivity, ?_⟩
  have hY_tendsto : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / k)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hev_gap := hY_tendsto.eventually h_gap_primes
  have hev_bigY : ∀ᶠ X : ℕ in atTop,
      max (2 * (k : ℝ) / δ + 2) (max (c' ^ 2) (c' * (c' ^ (1 / ε) + 1) + 1)) ≤
        (X : ℝ) ^ ((1 : ℝ) / k) :=
    hY_tendsto.eventually (eventually_ge_atTop _)
  have hev_N_large : ∀ᶠ X : ℕ in atTop,
      2 * (k : ℝ) ≤ δ * (X : ℝ) ^ ((1 : ℝ) / k) / 𝒜        ((X : ℝ) ^ ((1 : ℝ) / k)) := by
    have ht : Tendsto (fun Y : ℝ => δ * Y / 𝒜        Y) atTop atTop := by
      have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
      have h1' : Tendsto (fun Y : ℝ => 𝒜        Y / Y ^ (1 : ℝ)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1.tendsto_div_nhds_zero (by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
          exact div_pos (𝒾            hY) (by simpa using (by linarith : 0 < Y)))
      have h2 := (h1'.inv_tendsto_nhdsGT_zero).const_mul_atTop hδ_pos
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
      simp only [Pi.inv_apply, 𝒷            , inv_div]; ring
    exact (ht.comp hY_tendsto).eventually (eventually_ge_atTop (2 * (k : ℝ)))
  filter_upwards [hev_gap, hev_bigY, hev_N_large, eventually_ge_atTop 16] with X hgap hbigY hNlarge hX16
  classical
  let Y : ℝ := (X : ℝ) ^ ((1 : ℝ) / k)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hYpos : 0 < Y := by positivity
  have hlogX : 0 < 𝒜        X := 𝒾            (by exact_mod_cast (by omega : 1 < X))
  have hlogY : 𝒜        Y = 𝒜        X / k := by
    simp only [Y, 𝔔             hXpos]; ring
  have hlogY_pos : 0 < 𝒜        Y := by rw [hlogY]; positivity
  -- Let P = primes in (⌊Y/c'⌋, ⌊Y⌋]
  let P := ((⌊Y⌋₊ + 1).primesBelow) \ ((⌊Y / c'⌋₊ + 1).primesBelow)
  have hP_card : (P.card : ℝ) = (𝒦                 ⌊Y⌋₊ : ℝ) - (𝒦                 ⌊Y / c'⌋₊ : ℝ) := by
    have hsub : (⌊Y / c'⌋₊ + 1).primesBelow ⊆ (⌊Y⌋₊ + 1).primesBelow := by
      intro p hp
      rw [𝓍                  ] at hp ⊢
      have hle : ⌊Y / c'⌋₊ ≤ ⌊Y⌋₊ := 𝕀              (div_le_self hYpos.le hc'_gt1.le)
      exact ⟨by omega, hp.2⟩
    rw [𝔩                , 𝔜.mpr                    hsub, 𝔞            (𝒶                   hsub),
      𝓃                                     , 𝓃                                     ,
      ← 𝓀                                       , ← 𝓀                                       ]
  -- Map each k-element subset A of P to ∏ p ∈ A, p
  let fprod : Finset ℕ → ℕ := fun A => ∏ p ∈ A, p
  have hf_maps : ∀ A ∈ P.powersetCard k,
      fprod A ∈ (𝒯          1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n) := by
    intro A hA
    rw [𝓖                      ] at hA
    rcases hA with ⟨hAP, hAcard⟩
    have hA_prime : ∀ p ∈ A, p.Prime := fun p hp =>
      𝓑                            (𝓦.mp                (hAP hp)).1
    have hA_bounds : ∀ p ∈ A, Y / c' < (p : ℝ) ∧ (p : ℝ) ≤ Y := by
      intro p hp
      have hmem := 𝓦.mp                (hAP hp)
      have h1 : p ≤ ⌊Y⌋₊ := 𝔾.mp               (𝓍.mp                   hmem.1).1
      have h2 : ¬ p ≤ ⌊Y / c'⌋₊ := fun hle => hmem.2 (𝓍.mpr                   ⟨𝔄                 hle, hA_prime p hp⟩)
      push Not at h2
      exact ⟨(𝕊            (by positivity)).mp h2, le_trans (𝓿.mpr           h1) (𝓵            hYpos.le)⟩
    have hsq : Squarefree (fprod A) := (prod_primes_squarefree_and_primeFactors A hA_prime).1
    have hpf : (fprod A).primeFactors = A := (prod_primes_squarefree_and_primeFactors A hA_prime).2
    have hpos : 0 < fprod A := 𝔮               (fun p hp => (hA_prime p hp).pos)
    have hleX : fprod A ≤ X := by
      have hle : (fprod A : ℝ) ≤ Y ^ k := by
        rw [𝓨            ]
        calc ∏ p ∈ A, (p : ℝ) ≤ ∏ _p ∈ A, Y :=
              𝓌                   (fun p _ => 𝒿               p) (fun p hp => (hA_bounds p hp).2)
          _ = Y ^ k := by rw [𝓈                , hAcard]
      have hYk : Y ^ k = X := by
        simp only [Y, ← 𝒸                , ← 𝒻             hXpos.le,
          one_div_mul_cancel (by exact_mod_cast hk_pos.ne' : (k : ℝ) ≠ 0), 𝒷            ]
      rw [hYk] at hle
      exact_mod_cast hle
    have hbal : Balanced a b (fprod A) := by
      rw [balanced_iff_factor ha0 ha1 hb1]
      refine ⟨hsq, fun p hp q hq => ?_⟩
      rw [hpf] at hp hq
      calc (q : ℝ) ≤ Y := (hA_bounds q hq).2
        _ = c' * (Y / c') := by field_simp [(by linarith : c' ≠ 0)]
        _ < c' * p := by gcongr; exact (hA_bounds p hp).1
        _ < c * p := by gcongr; exact 𝓁.mpr            (hA_prime p hp).pos
    have hdiv : HasDivisor ε (fprod A) := by
      have hAne : A.Nonempty := 𝔯.mp               (by omega)
      let p₁ := A.min' hAne
      have hp₁_mem : p₁ ∈ A := 𝕮               A hAne
      have hp₁_dvd : p₁ ∣ fprod A := 𝕶                      _ hp₁_mem
      refine ⟨p₁, Nat.mem_divisors.mpr ⟨hp₁_dvd, hpos.ne'⟩, ?_, ?_⟩
      · -- (fprod A)^(1/4 - ε) < p₁
        have hY_big : c' * (c' ^ (1 / ε) + 1) + 1 ≤ Y :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbigY
        have hp₁_gt : c' ^ (1 / ε) < (p₁ : ℝ) := by
          have h1 := (hA_bounds p₁ hp₁_mem).1
          have : c' ^ (1 / ε) < Y / c' := by rw [lt_div_iff₀ (by linarith)]; linarith
          linarith
        have h_n_le : (fprod A : ℝ) ≤ (c' * p₁) ^ k := by
          rw [𝓨            ]
          calc ∏ p ∈ A, (p : ℝ) ≤ ∏ _p ∈ A, Y :=
                𝓌                   (fun p _ => 𝒿               p) (fun p hp => (hA_bounds p hp).2)
            _ ≤ ∏ _p ∈ A, (c' * p₁) :=
                𝓌                   (fun _ _ => hYpos.le) (fun _ _ => by
                  have := (hA_bounds p₁ hp₁_mem).1
                  have := (div_lt_iff₀ (by linarith : 0 < c')).mp this
                  linarith)
            _ = (c' * p₁) ^ k := by rw [𝓈                , hAcard]
        have hp₁_pos : (0 : ℝ) < p₁ := 𝓁.mpr            (hA_prime p₁ hp₁_mem).pos
        have h_exp : (k : ℝ) * ((1 : ℝ) / 4 - ε) ≤ 1 - ε := by
          dsimp [k]; split_ifs with hlt <;> push_cast <;> linarith
        have hcp1_ge1 : (1 : ℝ) ≤ c' * p₁ := by
          have : (1 : ℝ) ≤ p₁ := by exact_mod_cast (hA_prime p₁ hp₁_mem).one_le
          nlinarith
        calc ((fprod A : ℝ)) ^ ((1 : ℝ) / 4 - ε)
            ≤ ((c' * p₁) ^ (k : ℝ)) ^ ((1 : ℝ) / 4 - ε) := by
              refine 𝔫                 (by positivity) ?_ (by linarith)
              simpa [𝒸                ] using h_n_le
          _ = (c' * p₁) ^ ((k : ℝ) * ((1 : ℝ) / 4 - ε)) := (𝒻             (by positivity) _ _).symm
          _ ≤ (c' * p₁) ^ (1 - ε) := 𝒹                                hcp1_ge1 h_exp
          _ = c' ^ (1 - ε) * (p₁ : ℝ) ^ (1 - ε) := 𝖅             (by positivity) hp₁_pos.le
          _ < c' * (p₁ : ℝ) ^ (1 - ε) := by
              gcongr
              calc c' ^ (1 - ε) < c' ^ (1 : ℝ) := 𝖃                                hc'_gt1 (by linarith)
                _ = c' := 𝒷             c'
          _ < (p₁ : ℝ) ^ ε * (p₁ : ℝ) ^ (1 - ε) := by
              gcongr
              calc c' = (c' ^ (1 / ε)) ^ ε := by
                    rw [← 𝒻             (by positivity), one_div_mul_cancel hε0.ne', 𝒷            ]
                _ < (p₁ : ℝ) ^ ε := 𝓢                 (by positivity) hp₁_gt hε0
          _ = p₁ := by rw [← 𝔁             hp₁_pos, add_sub_cancel, 𝒷            ]
      · -- p₁ < (fprod A)^(1/4 + ε)
        have hp₁_pow_lt : (p₁ : ℝ) ^ k < fprod A := by
          have hcard_gt1 : 1 < A.card := by omega
          obtain ⟨x, hx, y, hy, hxy⟩ := 𝕬.mp                  hcard_gt1
          have hex : ∃ p₂ ∈ A, p₁ < p₂ := by
            by_cases hxp : x = p₁
            · exact ⟨y, hy, lt_of_le_of_ne (𝔍              A y hy) (by rw [← hxp]; exact hxy)⟩
            · exact ⟨x, hx, lt_of_le_of_ne (𝔍              A x hx) (Ne.symm hxp)⟩
          obtain ⟨p₂, hp₂_mem, hp₁_lt_p₂⟩ := hex
          have h_nat : p₁ ^ k < fprod A := by
            rw [← hAcard, ← 𝓈                ]
            change ∏ _p ∈ A, p₁ < ∏ p ∈ A, p
            rw [← 𝔘                     A (fun _ => p₁) hp₂_mem,
              ← 𝔘                     A (fun p => p) hp₂_mem]
            refine Nat.mul_lt_mul_of_lt_of_le' hp₁_lt_p₂ ?_ (𝔮               (fun _ _ =>
              (hA_prime p₁ hp₁_mem).pos))
            exact 𝔛                    (fun p hp => 𝔍              A p (𝔒                       hp))
          exact_mod_cast h_nat
        have h_exp : (1 : ℝ) / k ≤ 1 / 4 + ε := by
          dsimp [k]; split_ifs with hlt <;> push_cast <;> linarith
        have hf_ge1 : (1 : ℝ) ≤ fprod A := by exact_mod_cast hpos
        have hp₁_pos : (0 : ℝ) < p₁ := 𝓁.mpr            (hA_prime p₁ hp₁_mem).pos
        calc (p₁ : ℝ) = ((p₁ : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / k) := by
              rw [← 𝒻             hp₁_pos.le, mul_one_div_cancel (by exact_mod_cast hk_pos.ne'), 𝒷            ]
          _ < (fprod A : ℝ) ^ ((1 : ℝ) / k) := by
              refine 𝓢                 (by positivity) ?_ (by positivity)
              simpa [𝒸                ] using hp₁_pow_lt
          _ ≤ (fprod A : ℝ) ^ ((1 : ℝ) / 4 + ε) := 𝒹                                hf_ge1 h_exp
    exact 𝒥.mpr                 ⟨𝒳.mpr              ⟨hpos, hleX⟩, hbal, hdiv⟩
  have hf_inj : Set.InjOn fprod (P.powersetCard k : Set (Finset ℕ)) := by
    intro A hA B hB heq
    have hA_prime : ∀ p ∈ A, p.Prime := fun p hp =>
      𝓑                            (𝓦.mp                ((𝓖.mp                       hA).1 hp)).1
    have hB_prime : ∀ p ∈ B, p.Prime := fun p hp =>
      𝓑                            (𝓦.mp                ((𝓖.mp                       hB).1 hp)).1
    have h1 : (fprod A).primeFactors = A := (prod_primes_squarefree_and_primeFactors A hA_prime).2
    have h2 : (fprod B).primeFactors = B := (prod_primes_squarefree_and_primeFactors B hB_prime).2
    rw [← h1, ← h2, heq]
  have hcard_ge : (P.card.choose k : ℝ) ≤ count (fun n => Balanced a b n ∧ HasDivisor ε n) X := by
    unfold count
    have h1 : (P.powersetCard k).card ≤ ((𝒯          1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n)).card :=
      𝔅                            fprod hf_maps hf_inj
    rw [𝔎                       ] at h1
    have h2 : ((𝒯          1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n)).card =
        ((𝒯          1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n)).card := rfl
    exact_mod_cast (by convert h1)
  -- Lower bound P.card.choose k ≥ (P.card - k)^k / k! ≥ (δ/2 * Y / log Y)^k / k! ≥ L * X / (log X)^k
  have hP_ge : δ * Y / 𝒜        Y ≤ P.card := by rw [hP_card]; exact hgap
  have hP_sub : (δ / 2) * Y / 𝒜        Y ≤ (P.card : ℝ) - k := by
    have hhalf : (δ / 2) * Y / 𝒜        Y = (δ * Y / 𝒜        Y) / 2 := by ring
    linarith
  have hchoose_ge : ((P.card : ℝ) - k) ^ k / (k.factorial : ℝ) ≤ (P.card.choose k : ℝ) := by
    rw [div_le_iff₀ (𝓁.mpr            (𝓣                 k))]
    have hle : k ≤ P.card := by
      have : (k : ℝ) ≤ P.card := by linarith
      exact_mod_cast this
    have hnat : (P.card - k) ^ k ≤ P.card.descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range]
      calc (P.card - k) ^ k = ∏ _i ∈ 𝓏            k, (P.card - k) := by simp [𝓈                ]
        _ ≤ ∏ i ∈ 𝓏            k, (P.card - i) :=
            𝔛                    (fun i hi => Nat.sub_le_sub_left (𝔂.mp                hi).le P.card)
    have hnat' : ((P.card - k : ℕ) : ℝ) ^ k ≤ (P.card.choose k : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast (by rw [mul_comm, ← 𝓼                                        ]; exact hnat)
    rwa [𝔞            hle] at hnat'
  calc L * ((X : ℝ) / 𝒜        X ^ k)
      = ((δ / 2) ^ k / (k.factorial : ℝ)) * (Y ^ k / 𝒜        X ^ k) := by
        have hYk : Y ^ k = X := by
          simp only [Y, ← 𝒸                , ← 𝒻             hXpos.le,
            one_div_mul_cancel (by exact_mod_cast hk_pos.ne' : (k : ℝ) ≠ 0), 𝒷            ]
        rw [hYk]
    _ ≤ ((δ / 2) * Y / 𝒜        Y) ^ k / (k.factorial : ℝ) := by
        rw [hlogY]
        have h1 : (δ / 2) * Y / (𝒜        X / k) = (k : ℝ) * ((δ / 2) * Y / 𝒜        X) := by
          field_simp [hlogX.ne', (by exact_mod_cast hk_pos.ne' : (k : ℝ) ≠ 0)]
        rw [h1, mul_pow]
        have heq : ((δ / 2) * Y / 𝒜        X) ^ k = (δ / 2) ^ k * (Y ^ k / 𝒜        X ^ k) := by
          rw [div_pow, mul_pow]; ring
        rw [heq]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hk_pos)
        calc (δ / 2) ^ k / (k.factorial : ℝ) * (Y ^ k / 𝒜        X ^ k)
            = 1 * ((δ / 2) ^ k * (Y ^ k / 𝒜        X ^ k) / (k.factorial : ℝ)) := by ring
          _ ≤ (k : ℝ) ^ k * ((δ / 2) ^ k * (Y ^ k / 𝒜        X ^ k) / (k.factorial : ℝ)) := by gcongr
          _ = (k : ℝ) ^ k * ((δ / 2) ^ k * (Y ^ k / 𝒜        X ^ k)) / (k.factorial : ℝ) := by ring
    _ ≤ ((P.card : ℝ) - k) ^ k / (k.factorial : ℝ) := by gcongr
    _ ≤ (P.card.choose k : ℝ) := hchoose_ge
    _ ≤ count (fun n => Balanced a b n ∧ HasDivisor ε n) X := hcard_ge

private lemma hasDivisor_large_card {a b ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    let k : ℕ := if ε < (1 : ℝ) / 12 then 4 else 3
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Balanced a b n → HasDivisor ε n → k ≤ n.primeFactors.card := by
  intro k
  let c : ℝ := min b a⁻¹
  have hc : 1 < c := lt_min hb1 (one_lt_inv₀ ha0 |>.mpr ha1)
  -- For m < k and d | n with r prime factors (0 ≤ r ≤ m):
  -- If r = 0, d = 1 ≤ n^(1/4 - ε) for n ≥ 2.
  -- If r ≥ 1, then r/m ≥ 1/m ≥ 1/(k-1) > 1/4 + ε!
  -- Specifically: d ≥ p₁^r, and n < (c * p₁)^m = c^m * p₁^m, so d > n^(r/m) / c^r ≥ n^(1/(k-1)) / c^k!
  -- Let η = 1/(k-1) - (1/4 + ε) > 0. Once n^η > c^k, d > n^(1/4 + ε), contradiction!
  let η : ℝ := 1 / ((k - 1 : ℕ) : ℝ) - (1 / 4 + ε)
  have hη_pos : 0 < η := by
    dsimp [η, k]; split_ifs with hlt <;> norm_num <;> linarith
  let N₀ : ℕ := max 2 (𝔥        (c ^ ((k : ℝ) / η)) + 1)
  refine ⟨N₀, fun n hn hbal hdiv => ?_⟩
  by_contra hlt_k
  push Not at hlt_k
  obtain ⟨hsq, hbal_c⟩ := (balanced_iff_factor ha0 ha1 hb1 n).mp hbal
  obtain ⟨d, hd_mem, hd_lb, hd_ub⟩ := hdiv
  have hn_ge2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
  have hd_sq : Squarefree d := hsq.squarefree_of_dvd hd_dvd
  have hd_pos : 0 < d := 𝓇                  hd_sq.ne_zero
  have hd_sub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd_dvd hsq.ne_zero
  by_cases hd1 : d = 1
  · subst hd1
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - ε) :=
      𝖄                (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    linarith
  · have hd_ge2 : 2 ≤ d := by omega
    have hmin_mem : n.minFac ∈ n.primeFactors :=
      𝓂.mpr                    ⟨𝓓                (by omega), 𝓒              n, hsq.ne_zero⟩
    have hp1_pos : (0 : ℝ) < n.minFac := 𝓁.mpr            (𝓓                (by omega)).pos
    let m := n.primeFactors.card
    have hm_pos : 0 < m := 𝔯.mpr               ⟨n.minFac, hmin_mem⟩
    have hm_le : m ≤ k - 1 := by omega
    -- n ≤ (c * p₁)^m
    have hn_le : (n : ℝ) ≤ (c * n.minFac) ^ m := by
      have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
        rw [← 𝓨            , 𝒪                                   hsq]
      rw [hprod]
      calc ∏ p ∈ n.primeFactors, (p : ℝ)
          ≤ ∏ _p ∈ n.primeFactors, (c * n.minFac) :=
            𝓌                   (fun p _ => 𝒿               p) (fun p hp => (hbal_c n.minFac hmin_mem p hp).le)
        _ = (c * n.minFac) ^ m := by rw [𝓈                ]
    -- d ≥ p₁ (since d has at least one prime factor, which is ≥ n.minFac)
    have hd_ge_p1 : (n.minFac : ℝ) ≤ d := by
      have hq_mem : d.minFac ∈ n.primeFactors :=
        hd_sub (𝓂.mpr                    ⟨𝓓                (by omega), 𝓒              d, hd_sq.ne_zero⟩)
      have h1 : n.minFac ≤ d.minFac :=
        𝔧                    (𝓓                (by omega)).two_le (𝓬                           hq_mem)
      have h2 : d.minFac ≤ d := Nat.minFac_le hd_pos
      exact_mod_cast le_trans h1 h2
    -- Therefore n^(1/m) ≤ c * p₁ ≤ c * d
    have h_n1m : (n : ℝ) ^ ((1 : ℝ) / m) ≤ c * d := by
      calc (n : ℝ) ^ ((1 : ℝ) / m)
          ≤ ((c * n.minFac) ^ (m : ℝ)) ^ ((1 : ℝ) / m) := by
            refine 𝔫                 hn_pos.le ?_ (by positivity)
            simpa [𝒸                ] using hn_le
        _ = c * n.minFac := by
            rw [← 𝒻             (by positivity), mul_one_div_cancel (by exact_mod_cast hm_pos.ne'), 𝒷            ]
        _ ≤ c * d := by gcongr
    have h_n_exp : (n : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / m) := by
      refine 𝒹                                (by exact_mod_cast (by omega : 1 ≤ n)) ?_
      exact one_div_le_one_div_of_le (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le)
    have h_n_eta : c < (n : ℝ) ^ η := by
      have h1 : c ^ ((k : ℝ) / η) < n := by
        have : (𝔥        (c ^ ((k : ℝ) / η)) + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
        have h2 : c ^ ((k : ℝ) / η) ≤ 𝔥        (c ^ ((k : ℝ) / η)) := Nat.le_ceil _
        have h3 : ((𝔥        (c ^ ((k : ℝ) / η)) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
        linarith
      have h2 : c ^ (k : ℝ) < (n : ℝ) ^ η := by
        calc c ^ (k : ℝ) = (c ^ ((k : ℝ) / η)) ^ η := by
              rw [← 𝒻             (by positivity), div_mul_cancel₀ _ hη_pos.ne']
          _ < (n : ℝ) ^ η := 𝓢                 (by positivity) h1 hη_pos
      have h3 : c ≤ c ^ (k : ℝ) := by
        calc c = c ^ (1 : ℝ) := (𝒷             c).symm
          _ ≤ c ^ (k : ℝ) := 𝒹                                hc.le (by exact_mod_cast (by omega : 1 ≤ k))
      linarith
    have h_contra : (n : ℝ) ^ ((1 : ℝ) / 4 + ε) < d := by
      have hprod : (n : ℝ) ^ ((1 : ℝ) / 4 + ε) * c < (n : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 4 + ε) * c
            < (n : ℝ) ^ ((1 : ℝ) / 4 + ε) * (n : ℝ) ^ η := by gcongr
          _ = (n : ℝ) ^ ((1 : ℝ) / 4 + ε + η) := (𝔁             hn_pos _ _).symm
          _ = (n : ℝ) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) := by simp only [η]; ring_nf
      nlinarith
    linarith

end OMA.P_mo_334161

theorem OMA.solution : type_of% @OMA.S_mo_334161.main := by
  classical
  intro a b ha0 ha1 hb1
  refine ⟨?_, ?_⟩
  · -- First conjunct: count (Balanced a b) X * log X / X → 1
    obtain ⟨U, hU_pos, hU⟩ := OMA.P_mo_334161.count_balanced_ge_card_upper ha0 ha1 hb1 2 le_rfl
    have h_diff_zero : Tendsto (fun X : ℕ =>
        (count (Balanced a b) X - (𝒦                 X : ℝ)) * 𝒜        X / X) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (show Tendsto (fun X : ℕ => (U + 4) / 𝒜        X) atTop (𝓝 0) from
          tendsto_const_nhds.div_atTop (𝓐.comp                      tendsto_natCast_atTop_atTop))
      filter_upwards [hU, eventually_ge_atTop 3] with X hUX hX3
      have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlog_pos : 0 < 𝒜        X := 𝒾            (by exact_mod_cast (by omega : 1 < X))
      -- Primes ≤ X are a subset of Balanced a b in Icc 1 X
      have h_primes_sub : 𝔃            X ⊆ (𝒯          1 X).filter (Balanced a b) := by
        intro p hp
        rw [𝔇               ] at hp
        refine 𝒥.mpr                 ⟨𝒳.mpr              ⟨hp.2.one_le, hp.1⟩, ?_⟩
        refine ⟨hp.2.squarefree, fun q hq r hr => ?_⟩
        rw [hp.2.primeFactors] at hq hr
        rw [𝓺.mp                    hq, 𝓺.mp                    hr]
        have hp_pos : (0 : ℝ) < p := 𝓁.mpr            hp.2.pos
        exact ⟨by nlinarith, by nlinarith⟩
      have h_ge : (𝒦                 X : ℝ) ≤ count (Balanced a b) X := by
        unfold count
        rw [← 𝓚                                 ]
        have h1 := 𝒶                   h_primes_sub
        exact_mod_cast (by convert h1)
      -- Elements in Balanced a b \ primesLE X are either 1 or have ≥ 2 prime factors
      have h_diff_sub : ((𝒯          1 X).filter (Balanced a b)) \ 𝔃            X ⊆
          {1} ∪ (𝒯          1 X).filter (fun n => Balanced a b n ∧ 2 ≤ n.primeFactors.card) := by
        intro n hn
        rw [𝓦               ] at hn
        have hn_mem := 𝒥.mp                 hn.1
        have hn1 := (𝒳.mp              hn_mem.1).1
        have hnX := (𝒳.mp              hn_mem.1).2
        by_cases h1 : n = 1
        · exact 𝓴                     _ (𝓺.mpr                    h1)
        · refine 𝓱                      _ (𝒥.mpr                 ⟨hn_mem.1, hn_mem.2, ?_⟩)
          by_contra hlt2
          push Not at hlt2
          have hcard0 : n.primeFactors.card ≠ 0 := by
            intro h0
            have hEmpty := 𝕹.mp                   h0
            have := 𝒪                                   hn_mem.2.1
            rw [hEmpty, 𝕫                ] at this
            exact h1 this.symm
          have hcard1 : n.primeFactors.card = 1 := by omega
          obtain ⟨p, hp⟩ := 𝕺.mp                  hcard1
          have hp_mem : p ∈ n.primeFactors := by rw [hp]; exact 𝕯                         p
          have hp_prime : p.Prime := 𝒵                             hp_mem
          have hnp : n = p := by
            have := 𝒪                                   hn_mem.2.1
            rw [hp, 𝕩                    ] at this
            exact this.symm
          exact hn.2 (𝔇.mpr                ⟨by omega, hnp ▸ hp_prime⟩)
      have h_le : count (Balanced a b) X - (𝒦                 X : ℝ) ≤
          1 + count (fun n => Balanced a b n ∧ 2 ≤ n.primeFactors.card) X := by
        have hc1 : count (Balanced a b) X = (((𝒯          1 X).filter (Balanced a b)).card : ℝ) := by
          unfold count; congr 2
        have hc2 : count (fun n => Balanced a b n ∧ 2 ≤ n.primeFactors.card) X =
            (((𝒯          1 X).filter (fun n => Balanced a b n ∧ 2 ≤ n.primeFactors.card)).card : ℝ) := by
          unfold count; congr 2; ext n; simp
        rw [hc1, hc2, ← 𝓚                                 , ← 𝔞            (𝒶                   h_primes_sub),
          ← 𝔜.mpr                    h_primes_sub, ← 𝔩                ]
        have h1 : (((𝒯          1 X).filter (Balanced a b)) \ 𝔃            X).card ≤
            1 + ((𝒯          1 X).filter (fun n => Balanced a b n ∧ 2 ≤ n.primeFactors.card)).card :=
          le_trans (𝒶                   h_diff_sub) (le_trans (𝓻                    _ _) (by simp))
        exact_mod_cast h1
      rw [𝒩               , abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr h_ge) hlog_pos.le) hXpos.le)]
      calc (count (Balanced a b) X - (𝒦                 X : ℝ)) * 𝒜        X / X
          ≤ (1 + U * (X : ℝ) / 𝒜        X ^ 2) * 𝒜        X / X := by gcongr; linarith
        _ = 𝒜        X / X + U / 𝒜        X := by field_simp [hXpos.ne', hlog_pos.ne']
        _ ≤ 4 / 𝒜        X + U / 𝒜        X := by
            refine add_le_add ?_ le_rfl
            rw [div_le_div_iff₀ hXpos hlog_pos]
            have hsq : 𝒜        X ≤ 2 * 𝓰         X := by
              have h1 := 𝖉                          (𝕿.mpr             hXpos)
              have h2 : 𝒜        (𝓰         X) = 𝒜        X / 2 := 𝖆             hXpos.le
              linarith
            have hsq2 : 𝒜        X ^ 2 ≤ 4 * X := by
              calc 𝒜        X ^ 2 ≤ (2 * 𝓰         X) ^ 2 := by gcongr
                _ = 4 * (𝓰         X ^ 2) := by ring
                _ = 4 * X := by rw [𝕁            hXpos.le]
            linarith
        _ = (U + 4) / 𝒜        X := by ring
    have h := OMA.P_mo_334161.prime_number_theorem.add h_diff_zero
    simp only [add_zero] at h
    refine h.congr (fun X => by ring)
  · -- Second conjunct: ∀ ε ∈ (0, 1/4), bothOrders a b ε
    intro ε hε0 hε1
    dsimp [bothOrders]
    let k : ℕ := if ε < (1 : ℝ) / 12 then 4 else 3
    have hk2 : 2 ≤ k := by dsimp [k]; split_ifs <;> omega
    obtain ⟨L, hL_pos, hL⟩ := OMA.P_mo_334161.count_balanced_lower ha0 ha1 hb1 hε0 hε1
    obtain ⟨U₀, hU₀_pos, hU₀⟩ := OMA.P_mo_334161.count_balanced_ge_card_upper ha0 ha1 hb1 k hk2
    obtain ⟨N₀, hN₀⟩ := OMA.P_mo_334161.hasDivisor_large_card ha0 ha1 hb1 hε0 hε1
    refine ⟨L, U₀ + 1, hL_pos, by positivity, ?_⟩
    have hN₀_small : ∀ᶠ X : ℕ in atTop, (N₀ : ℝ) ≤ (X : ℝ) / 𝒜        X ^ k := by
      have ht : Tendsto (fun X : ℕ => (X : ℝ) / 𝒜        X ^ k) atTop atTop := by
        have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / k by
          have : 0 < k := by omega
          positivity)
        have h2 : Tendsto (fun x : ℝ => (𝒜        x / x ^ (1 / (k : ℝ))) ^ k) atTop (𝓝 0) := by
          simpa [zero_pow (by omega : k ≠ 0)] using (h1.tendsto_div_nhds_zero.pow k)
        have h3 : Tendsto (fun x : ℝ => (𝒜        x ^ k / x)⁻¹) atTop atTop := by
          have h2' : Tendsto (fun x : ℝ => 𝒜        x ^ k / x) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h2.congr' (by
              filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
              rw [div_pow, ← 𝒸                 (x ^ _), ← 𝒻             (by linarith),
                one_div_mul_cancel (by exact_mod_cast (by omega : k ≠ 0)), 𝒷            ])) (by
              filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
              exact div_pos (pow_pos (𝒾            hx) k) (by linarith))
          exact h2'.inv_tendsto_nhdsGT_zero
        exact (h3.comp tendsto_natCast_atTop_atTop).congr (fun X => by simp [inv_div])
      exact ht.eventually (eventually_ge_atTop (N₀ : ℝ))
    filter_upwards [hL, hU₀, hN₀_small] with X hLX hUX hN0X
    refine ⟨hLX, ?_⟩
    have hsub : (𝒯          1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n) ⊆
        𝒯          1 N₀ ∪ (𝒯          1 X).filter (fun n => Balanced a b n ∧ k ≤ n.primeFactors.card) := by
      intro n hn
      have hn_mem := 𝒥.mp                 hn
      by_cases hle : n ≤ N₀
      · exact 𝓴                     _ (𝒳.mpr              ⟨(𝒳.mp              hn_mem.1).1, hle⟩)
      · exact 𝓱                      _ (𝒥.mpr                
          ⟨hn_mem.1, hn_mem.2.1, hN₀ n (by omega) hn_mem.2.1 hn_mem.2.2⟩)
    have hcard_le : count (fun n => Balanced a b n ∧ HasDivisor ε n) X ≤
        (N₀ : ℝ) + count (fun n => Balanced a b n ∧ k ≤ n.primeFactors.card) X := by
      have hc1 : count (fun n => Balanced a b n ∧ HasDivisor ε n) X =
          (((𝒯          1 X).filter (fun n => Balanced a b n ∧ HasDivisor ε n)).card : ℝ) := by
        unfold count; congr 2; ext n; simp
      have hc2 : count (fun n => Balanced a b n ∧ k ≤ n.primeFactors.card) X =
          (((𝒯          1 X).filter (fun n => Balanced a b n ∧ k ≤ n.primeFactors.card)).card : ℝ) := by
        unfold count; congr 2; ext n; simp
      rw [hc1, hc2]
      have h1 := le_trans (𝒶                   hsub) (𝓻                    _ _)
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    calc count (fun n => Balanced a b n ∧ HasDivisor ε n) X
        ≤ (N₀ : ℝ) + U₀ * (X : ℝ) / 𝒜        X ^ k := le_trans hcard_le (by linarith)
      _ ≤ (X : ℝ) / 𝒜        X ^ k + U₀ * (X : ℝ) / 𝒜        X ^ k := by linarith
      _ = (U₀ + 1) * ((X : ℝ) / 𝒜        X ^ k) := by ring
