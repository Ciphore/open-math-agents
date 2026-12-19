import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1
import Mathlib
open Complex renaming exp → 𝒰,norm_real → 𝒴,normSq_eq_norm_sq → 𝒶,normSq_apply → 𝒹,sq_norm → 𝒿,measurableEquivRealProd → 𝓀,sinh → 𝓃,basisOneI → 𝓇,mul_re → 𝓍,mul_im → 𝓎,coe_basisOneI → 𝓒,div_ofNat_re → 𝓓,div_ofNat_im → 𝓔,cosh → 𝓙,add_re → 𝓛,add_im → 𝓜,abs_re_le_norm → 𝓦,volume_preserving_equiv_real_prod → 𝓨,normSq_ofReal → 𝓪,normSq_mul → 𝓭,exp_add → 𝓵,one_re → 𝓸,one_im → 𝓹,normSq → 𝓺,coe_basisOneI_repr → 𝓻,I_re → 𝔁,I_im → 𝔂,sinh_ofReal_re → 𝔃,sinh_ofReal_im → 𝔄,cosh_ofReal_re → 𝔅,cosh_ofReal_im → 𝔇,sin_ofReal_re → 𝔍,sin_ofReal_im → 𝔎,cos_ofReal_re → 𝔏,cos_ofReal_im → 𝔐,continuous_im → 𝔑,sinh_mul_I → 𝔟,cosh_mul_I → 𝔡,real_smul → 𝔦,ofReal_re → 𝔧,ofReal_im → 𝔨,norm_conj → 𝔩,exp_zero → 𝔮,sub_re → 𝔱,sub_im → 𝔲,sinh_add → 𝕕,re_ofReal_mul → 𝕖,re_add_im → 𝕗,ofReal_neg → 𝕘,ofReal_add → 𝕙,norm_exp → 𝕚,normSq_sub → 𝕛,normSq_neg → 𝕜,normSq_mk → 𝕝,normSq_add → 𝕞,neg_re → 𝕟,mul_conj → 𝕠,im → 𝕡,hasDerivAt_cosh → 𝕢,finrank_real_complex → 𝕣,exp_eq_exp_iff_exists_int → 𝕤,cosh_add → 𝕥,continuous_re → 𝕦,conj_ofReal → 𝕧
open ENNReal renaming ofReal → 𝒜,ofReal_mul → 𝒥,ofReal_ne_top → 𝒬,ofReal_le_ofReal → 𝒸,ofReal_sum_of_nonneg → 𝓅,ofReal_add → 𝓌,mul_le_mul_iff_right → 𝓶,ofReal_zero → 𝕎,ofReal_one → 𝕏,ofReal_le_ofReal_iff → 𝕐,ofReal_inv_of_pos → 𝕒,ofNat_ne_top → 𝕓,mul_inv_cancel → 𝕔
open Filter renaming Tendsto → 𝓽,atTop → 𝔉,tendsto_atTop_add_const_right → 𝖄
open Filter.Eventually renaming of_forall → 𝓁
open Finset renaming range → 𝒪,sum_congr → 𝒯,sum_add_distrib → 𝒲,mul_sum → 𝒻,mem_range → 𝒽,sum_const → 𝓉,sum_le_sum → 𝓏,sum_sub_distrib → 𝓐,mem_filter → 𝓣,mem_univ → 𝓩,subset_univ → 𝓯,mem_product → 𝓰,sum_div → 𝓼,sum_add_sum_compl → 𝓿,sum_range_succ' → 𝔊,univ → 𝔓,sum_eq_single → 𝔗,add_sum_erase → 𝔘,card_le_univ → 𝔜,card_eq_zero → 𝔞,sum_product → 𝔥,sum_subset → 𝔬,sum_nonneg → 𝔭,sum_image → 𝔯,sum_singleton → 𝕨,sum_range → 𝕩,sum_product' → 𝕪,sum_neg_distrib → 𝕫,sum_mul_sum → 𝕬,sum_mul → 𝕭,sum_le_sum_of_subset_of_nonneg → 𝕮,sum_filter_add_sum_filter_not → 𝕯,sum_filter → 𝕰,sum_fiberwise_of_maps_to → 𝕱,sum_eq_zero_iff_of_nonpos → 𝕲,sum_eq_zero_iff_of_nonneg → 𝕳,sum_eq_zero → 𝕴,sum_empty → 𝕵,sum_bij → 𝕶,ssubset_iff_of_subset → 𝕷,smul_sum → 𝕸,mem_image → 𝕹,exists_min_image → 𝕺,card_singleton → 𝕻,card_nsmul_le_sum → 𝕼,card_lt_card → 𝕽,card_image_of_injOn → 𝕾,card_eq_two → 𝕿,card_eq_three → 𝖀,card_eq_one → 𝖁,card_empty → 𝖂,card_compl → 𝖃
open Matrix renaming cons_val_zero → 𝔖,cons_val_one → 𝔛,det_fin_two → 𝔤
open MeasureTheory renaming setLIntegral_congr_fun → 𝒵,lintegral_const_mul → 𝓊,lintegral_image_eq_lintegral_abs_det_fderiv_mul → 𝓋,ofReal_integral_eq_lintegral_ofReal → 𝓖,integral_Ioc_eq_integral_Ioo → 𝓢,lintegral_finsetSum → 𝓫,setLIntegral_mono' → 𝓬,setLIntegral_prod → 𝕆,setLIntegral_le_lintegral → 𝕊,lintegral_mono_set → 𝕌,lintegral_image_eq_lintegral_abs_deriv_mul → 𝕍
open Nat renaming succ_ne_zero → 𝓷,lt_succ_iff → 𝓾,cast_zero → 𝔒,cast_smul_eq_nsmul → 𝔚,add_sub_of_le → 𝔶,cast_sum → 𝕄
open Rat renaming cast_mul → 𝓴,cast_ofNat → 𝔀,cast_div → 𝔙,cast_natCast → 𝔸,cast_sum → 𝕂,cast_add → 𝕃
open Real renaming cos → 𝒞,sin → 𝒢,cosh → 𝒦,sqrt → 𝒩,norm_of_nonneg → 𝒱,sin_sq_add_cos_sq → 𝒷,pi_pos → 𝒾,sqrt_nonneg → 𝓂,sq_sqrt → 𝓆,sinh → 𝓈,sqrt_sq → 𝓑,tan → 𝓗,sin_pos_of_pos_of_lt_pi → 𝓚,abs_cos_le_one → 𝓠,cosh_sq_sub_sinh_sq → 𝓥,one_le_cosh → 𝓧,sin_zero → 𝓱,cos_lt_cos_of_nonneg_of_le_pi → 𝓳,sqrt_pos → 𝔈,sin_sq → 𝔢,arsinh → 𝔣,hasDerivAt_cos → 𝔪,sinh_pos_iff → 𝔰,sqrt_le_one → 𝔴,sinh_arsinh → 𝔵,sin_two_pi → 𝔷,sqrt_mul → 𝔹,lt_sqrt → 𝕀,volume_Ioo → 𝖅,tan_pos_of_pos_of_lt_pi_div_two → 𝖆,tan_eq_sin_div_cos → 𝖇,strictMonoOn_tan → 𝖈,sqrt_le_left → 𝖉,sinh_zero → 𝖊,sinh_strictMono → 𝖋,sin_two_pi_sub → 𝖌,sin_sq_le_one → 𝖍,sin_pi → 𝖎,pi_gt_d6 → 𝖏,neg_one_le_cos → 𝖐,injOn_cos → 𝖑,hasDerivAt_tan → 𝖒,hasDerivAt_sin → 𝖓,hasDerivAt_arsinh → 𝖔,hasDerivAt_arctan → 𝖕,exp_lt_one_iff → 𝖖,exp → 𝖗,cosh_pos → 𝖘,cosh_arsinh → 𝖙,cos_zero → 𝖚,cos_two_pi_sub → 𝖛,cos_pos_of_mem_Ioo → 𝖜,cos_pi_div_two → 𝖝,cos_pi → 𝖞,cos_le_one → 𝖟,cos_arccos → Ā,arctan → ā,arccos_pos → Ă,arccos_lt_pi → ă,arccos → Ą
open Set renaming univ → 𝓘,InjOn → 𝓮,indicator_apply → 𝓲,Ioo_subset_Icc_self → 𝔔,inter_eq_left → 𝔳,mem_image → 𝔾,mem_univ → 𝕁


namespace Erdos114H2Proof

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal

section AffineInvariance

private lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix 𝓇                , 𝔤                 ]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (𝓇                 0) = c := by
    simp [𝓒                    ]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (𝓇                 1) = c * Complex.I := by
    simp [𝓒                    ]
  simp only [LinearMap.toMatrix_apply, h0, h1, 𝓻                         ,
    𝔖                   , 𝔛                  ,
    𝓍             , 𝓎             , 𝔁           , 𝔂           ]
  rw [𝒿              , 𝒹                   ]
  ring

private noncomputable def f2 (t : ℝ) (a b z : ℂ) : ℝ :=
  ‖1 / (z - a)‖ + t * ‖1 / (z - b)‖ - ‖1 / (z - a) + (t : ℂ) * (1 / (z - b))‖

private lemma f2_nonneg {t : ℝ} (ht : 0 ≤ t) (a b z : ℂ) : 0 ≤ f2 t a b z := by
  unfold f2
  have htri := norm_add_le (1 / (z - a)) ((t : ℂ) * (1 / (z - b)))
  rw [norm_mul, 𝒴                , 𝒱                   ht] at htri
  linarith

private lemma measurable_f2 (t : ℝ) (a b : ℂ) : Measurable (fun z : ℂ => f2 t a b z) := by
  unfold f2
  fun_prop

private noncomputable def E2 (t : ℝ) (a b : ℂ) : ℝ≥0∞ :=
  (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜              (f2 t a b z)

private lemma E2_self {t : ℝ} (ht : 0 ≤ t) (a : ℂ) : E2 t a a = 0 := by
  unfold E2
  have hf : ∀ z : ℂ, f2 t a a z = 0 := by
    intro z
    unfold f2
    have h1 : (1 : ℂ) / (z - a) + (t : ℂ) * (1 / (z - a)) = ((1 + t : ℝ) : ℂ) * (1 / (z - a)) := by
      push_cast; ring
    rw [h1, norm_mul, 𝒴                , 𝒱                   (by linarith)]
    ring
  simp [hf]

private lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ

private lemma E2_scale {t : ℝ} (ht : 0 ≤ t) (a b : ℂ) :
    E2 t a b = 𝒜              ‖b - a‖ * E2 t 0 1 := by
  by_cases hab : b = a
  · subst hab
    simp [E2_self ht]
  · set c : ℂ := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr hab
    have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let T : ℂ → ℂ := fun w => a + c * w
    have hT_img : T '' 𝓘        = 𝓘        := by
      ext z
      simp only [𝔾            , 𝕁           , true_and, iff_true]
      refine ⟨c⁻¹ * (z - a), ?_⟩
      dsimp [T]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
    have hT_inj : 𝓮         T 𝓘        := by
      intro x _ y _ hxy
      dsimp [T] at hxy
      exact mul_left_cancel₀ hc (add_left_cancel hxy)
    have hT_deriv : ∀ w ∈ (𝓘        : Set ℂ),
        HasFDerivWithinAt T ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) 𝓘        w := by
      intro w _
      have hd : HasDerivAt T c w := by
        simpa [T, mul_one] using ((hasDerivAt_id w).const_mul c).const_add a
      exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
    have hcov := 𝓋                                                            
      (μ := (volume : Measure ℂ)) MeasurableSet.univ hT_deriv hT_inj
      (fun z => 𝒜              (f2 t a b z))
    rw [hT_img, Measure.restrict_univ] at hcov
    have hpt : ∀ w : ℂ,
        𝒜              |((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det| *
          𝒜              (f2 t a b (T w)) =
        𝒜              ‖c‖ * 𝒜              (f2 t 0 1 w) := by
      intro w
      rw [det_complex_smul, abs_of_nonneg (sq_nonneg ‖c‖),
        ← 𝒥                  (sq_nonneg ‖c‖), ← 𝒥                  hc_norm.le]
      congr 1
      have h1 : T w - a = c * w := by dsimp [T]; ring
      have h2 : T w - b = c * (w - 1) := by dsimp [T, c]; ring
      have hdiv1 : (1 : ℂ) / (T w - a) = c⁻¹ * (1 / (w - 0)) := by
        rw [h1, sub_zero, one_div, mul_inv, one_div, mul_comm]
      have hdiv2 : (1 : ℂ) / (T w - b) = c⁻¹ * (1 / (w - 1)) := by
        rw [h2, one_div, mul_inv, one_div, mul_comm]
      unfold f2
      rw [hdiv1, hdiv2]
      have hcomb : c⁻¹ * (1 / (w - 0)) + (t : ℂ) * (c⁻¹ * (1 / (w - 1))) =
          c⁻¹ * (1 / (w - 0) + (t : ℂ) * (1 / (w - 1))) := by ring
      rw [hcomb, norm_mul, norm_mul, norm_mul, norm_inv]
      have hnorm0 : ‖c‖ ≠ 0 := hc_norm.ne'
      field_simp
    unfold E2
    rw [hcov]
    simp_rw [hpt]
    rw [𝓊                                 _ ((measurable_f2 t 0 1).ennreal_ofReal)]
    ring

end AffineInvariance

section EllipticPullback

private noncomputable def Phi (w : ℂ) : ℂ := (1 + 𝓙            w) / 2

private def strip : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.im < 2 * Real.pi}

private lemma measurableSet_strip : MeasurableSet strip := by
  have h1 : MeasurableSet {w : ℂ | (0 : ℝ) < w.re} :=
    isOpen_lt continuous_const 𝕦                     |>.measurableSet
  have h2 : MeasurableSet {w : ℂ | (0 : ℝ) < w.im} :=
    isOpen_lt continuous_const 𝔑                     |>.measurableSet
  have h3 : MeasurableSet {w : ℂ | w.im < 2 * Real.pi} :=
    isOpen_lt 𝔑                     continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

private lemma injOn_Phi_strip : 𝓮         Phi strip := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hcosh : 𝓙            w₁ = 𝓙            w₂ := by
    unfold Phi at heq
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z - 1) heq
    simpa [mul_div_cancel₀ _ h2] using this
  have hexp_eq : 𝒰           w₁ + 𝒰           (-w₁) = 𝒰           w₂ + 𝒰           (-w₂) := by
    unfold 𝓙            at hcosh
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z) hcosh
    simpa [mul_div_cancel₀ _ h2] using this
  have hfac : (𝒰           w₁ - 𝒰           w₂) *
      (1 - 𝒰           (-(w₁ + w₂))) = 0 := by
    have ha : 𝒰           (-(w₁ + w₂)) = 𝒰           (-w₁) * 𝒰           (-w₂) := by
      rw [neg_add, 𝓵              ]
    rw [ha]
    have h1 : 𝒰           w₁ * 𝒰           (-w₁) = 1 := by
      rw [← 𝓵              , add_neg_cancel, 𝔮               ]
    have h2 : 𝒰           w₂ * 𝒰           (-w₂) = 1 := by
      rw [← 𝓵              , add_neg_cancel, 𝔮               ]
    linear_combination hexp_eq - 𝒰           (-w₂) * h1 + 𝒰           (-w₁) * h2
  have hne : 1 - 𝒰           (-(w₁ + w₂)) ≠ 0 := by
    intro h0
    have he1 : 𝒰           (-(w₁ + w₂)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm he1
    rw [𝕚               , norm_one] at hnorm
    have hneg : (-(w₁ + w₂)).re < 0 := by
      simp only [𝕟             , 𝓛             ]
      linarith [hw₁.1, hw₂.1]
    have hlt : 𝖗        (-(w₁ + w₂)).re < 1 := 𝖖.mpr                   hneg
    linarith
  have he : 𝒰           w₁ = 𝒰           w₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  obtain ⟨n, hn⟩ := 𝕤.mp                                 he
  have him : w₁.im = w₂.im + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg 𝕡          hn
    simpa [𝓜             , 𝓎             , 𝔂           , 𝔁           ] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  simpa [hn0] using hn

private lemma cosh_re_im (u v : ℝ) :
    (𝓙            ((u : ℂ) + (v : ℂ) * Complex.I)).re = 𝒦         u * 𝒞        v ∧
    (𝓙            ((u : ℂ) + (v : ℂ) * Complex.I)).im = 𝓈         u * 𝒢        v := by
  rw [𝕥               , 𝔡                 , 𝔟                 ]
  constructor <;>
    simp [𝓛             , 𝓜             , 𝓍             , 𝓎             ,
      𝔅                     , 𝔇                     , 𝔃                     ,
      𝔄                     , 𝔏                    , 𝔐                    ,
      𝔍                    , 𝔎                    ]

private lemma sinh_re_im (u v : ℝ) :
    (𝓃            ((u : ℂ) + (v : ℂ) * Complex.I)).re = 𝓈         u * 𝒞        v ∧
    (𝓃            ((u : ℂ) + (v : ℂ) * Complex.I)).im = 𝒦         u * 𝒢        v := by
  rw [𝕕               , 𝔡                 , 𝔟                 ]
  constructor <;>
    simp [𝓛             , 𝓜             , 𝓍             , 𝓎             ,
      𝔅                     , 𝔇                     , 𝔃                     ,
      𝔄                     , 𝔏                    , 𝔐                    ,
      𝔍                    , 𝔎                    ]

private lemma elliptic_identities {u v : ℝ} (hu : 0 < u) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ‖Phi w‖ = (𝒦         u + 𝒞        v) / 2 ∧
    ‖Phi w - 1‖ = (𝒦         u - 𝒞        v) / 2 ∧
    ‖𝓃            w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ ∧
    Phi w ≠ 0 ∧ Phi w - 1 ≠ 0 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  obtain ⟨hsre, hsim⟩ := sinh_re_im u v
  have hcs : 𝒦         u ^ 2 - 𝓈         u ^ 2 = 1 := 𝓥                        u
  have hsc : 𝒢        v ^ 2 + 𝒞        v ^ 2 = 1 := 𝒷                      v
  have hcosh_gt : 1 < 𝒦         u := by
    have h1 := 𝓧                u
    have hsh : 0 < 𝓈         u := 𝔰.mpr                 hu
    nlinarith [hcs, hsh]
  have hcos_bounds : -1 ≤ 𝒞        v ∧ 𝒞        v ≤ 1 := abs_le.mp (𝓠                   v)
  have hpos1 : 0 < (𝒦         u + 𝒞        v) / 2 := by linarith
  have hpos2 : 0 < (𝒦         u - 𝒞        v) / 2 := by linarith
  have hPre : (Phi w).re = (1 + 𝒦         u * 𝒞        v) / 2 := by
    dsimp only [w, Phi]
    simp only [𝓓                   , 𝓛             , 𝓸             , hcre]
  have hPim : (Phi w).im = (𝓈         u * 𝒢        v) / 2 := by
    dsimp only [w, Phi]
    simp only [𝓔                   , 𝓜             , 𝓹             , zero_add, hcim]
  have hn1_sq : ‖Phi w‖ ^ 2 = ((𝒦         u + 𝒞        v) / 2) ^ 2 := by
    rw [𝒿              , 𝒹                   , hPre, hPim]
    linear_combination (-𝒢        v ^ 2 / 4) * hcs + ((𝒦         u ^ 2 - 1) / 4) * hsc
  have hn2_sq : ‖Phi w - 1‖ ^ 2 = ((𝒦         u - 𝒞        v) / 2) ^ 2 := by
    rw [𝒿              , 𝒹                   ]
    simp only [𝔱             , 𝔲             , 𝓸             , 𝓹             , hPre, hPim]
    linear_combination (-𝒢        v ^ 2 / 4) * hcs + ((𝒦         u ^ 2 - 1) / 4) * hsc
  have hn1 : ‖Phi w‖ = (𝒦         u + 𝒞        v) / 2 := by
    nlinarith [norm_nonneg (Phi w), hpos1, hn1_sq]
  have hn2 : ‖Phi w - 1‖ = (𝒦         u - 𝒞        v) / 2 := by
    nlinarith [norm_nonneg (Phi w - 1), hpos2, hn2_sq]
  have hdet : ‖𝓃            w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ := by
    rw [hn1, hn2, 𝒿              , 𝒹                   ]
    dsimp only [w]
    simp only [𝓓                   , 𝓔                   , hsre, hsim]
    linear_combination (-𝒞        v ^ 2 / 4) * hcs + (𝒦         u ^ 2 / 4) * hsc
  have hne1 : Phi w ≠ 0 := norm_pos_iff.mp (by rw [hn1]; exact hpos1)
  have hne2 : Phi w - 1 ≠ 0 := norm_pos_iff.mp (by rw [hn2]; exact hpos2)
  exact ⟨hn1, hn2, hdet, hne1, hne2⟩

private lemma elliptic_sq_diff (t u v : ℝ) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    (((1 + t) * 𝒦         u + (t - 1) * 𝒞        v) / 2) ^ 2 -
      ‖(Phi w - 1) + (t : ℂ) * Phi w‖ ^ 2 = t * 𝒢        v ^ 2 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  have hcs : 𝒦         u ^ 2 - 𝓈         u ^ 2 = 1 := 𝓥                        u
  have hsc : 𝒢        v ^ 2 + 𝒞        v ^ 2 = 1 := 𝒷                      v
  have hre : ((Phi w - 1) + (t : ℂ) * Phi w).re =
      ((1 + t) * 𝒦         u * 𝒞        v + (t - 1)) / 2 := by
    dsimp only [w, Phi]
    simp only [𝓛             , 𝔱             , 𝓸             , 𝓍             ,
      𝔧                , 𝔨                , 𝓓                   , 𝓔                   , hcre]
    ring
  have him : ((Phi w - 1) + (t : ℂ) * Phi w).im = ((1 + t) * 𝓈         u * 𝒢        v) / 2 := by
    dsimp only [w, Phi]
    simp only [𝓜             , 𝔲             , 𝓹             , 𝓎             ,
      𝔧                , 𝔨                , 𝓓                   , 𝓔                   , hcim]
    ring
  rw [𝒿              , 𝒹                   , hre, him]
  have haux : ((1 + t) * 𝒦         u * 𝒞        v + (t - 1)) ^ 2 +
      ((1 + t) * 𝓈         u * 𝒢        v) ^ 2 =
      ((1 + t) * 𝒦         u + (t - 1) * 𝒞        v) ^ 2 - 4 * t * 𝒢        v ^ 2 := by
    linear_combination -((1 + t) ^ 2 * 𝒢        v ^ 2) * hcs +
      ((1 + t) ^ 2 * 𝒦         u ^ 2 - (t - 1) ^ 2) * hsc
  linarith

private noncomputable def gEll (t u v : ℝ) : ℝ :=
  ((1 + t) * 𝒦         u + (t - 1) * 𝒞        v) / 2 -
    ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖

private lemma E2_ge_elliptic {t : ℝ} (_ht : 0 ≤ t) :
    (𝒜              Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll t u v) ≤ E2 t 0 1 := by
  have hderiv : ∀ w ∈ strip,
      HasFDerivWithinAt Phi
        (((𝓃            w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) strip w := by
    intro w _
    have hd : HasDerivAt Phi (𝓃            w / 2) w := by
      unfold Phi
      simpa using ((𝕢                       w).const_add (1 : ℂ)).div_const (2 : ℂ)
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := 𝓋                                                            
    (μ := (volume : Measure ℂ)) measurableSet_strip hderiv injOn_Phi_strip
    (fun z => 𝒜              (f2 t 0 1 z))
  have hle : ∫⁻ w in strip,
      𝒜              |(((𝓃            w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * 𝒜              (f2 t 0 1 (Phi w)) ≤
      ∫⁻ z : ℂ, 𝒜              (f2 t 0 1 z) := by
    rw [← hcov]
    exact 𝕊                                       _ _
  have hval : ∀ w ∈ strip,
      𝒜              |(((𝓃            w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * 𝒜              (f2 t 0 1 (Phi w)) =
      𝒜              (gEll t w.re w.im) := by
    intro w hw
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := 𝕗                 w
    obtain ⟨hn1, hn2, hdet, hne1, hne2⟩ := elliptic_identities (u := w.re) (v := w.im) hw.1
    rw [hw_eq] at hn1 hn2 hdet hne1 hne2
    rw [det_complex_smul, abs_of_nonneg (sq_nonneg _), ← 𝒥                  (sq_nonneg _)]
    congr 1
    rw [hdet]
    unfold f2 gEll
    rw [hw_eq, sub_zero]
    have hcomb : (1 : ℂ) / Phi w + (t : ℂ) * (1 / (Phi w - 1)) =
        ((Phi w - 1) + (t : ℂ) * Phi w) / (Phi w * (Phi w - 1)) := by
      field_simp [hne1, hne2]
    rw [hcomb]
    simp only [norm_div, norm_mul, norm_one]
    have hn1_pos : ‖Phi w‖ ≠ 0 := norm_ne_zero_iff.mpr hne1
    have hn2_pos : ‖Phi w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hne2
    have hring : ‖Phi w‖ * ‖Phi w - 1‖ *
        (1 / ‖Phi w‖ + t * (1 / ‖Phi w - 1‖) -
          ‖Phi w - 1 + (t : ℂ) * Phi w‖ / (‖Phi w‖ * ‖Phi w - 1‖)) =
        ‖Phi w - 1‖ + t * ‖Phi w‖ - ‖Phi w - 1 + (t : ℂ) * Phi w‖ := by
      field_simp [hn1_pos, hn2_pos]
    rw [hring, hn1, hn2]
    ring
  have hstrip_eq : ∫⁻ w in strip, 𝒜              (gEll t w.re w.im) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll t u v) := by
    have mp := 𝓨                                        
    have hmeq : ∀ w : ℂ, 𝓀                               w = (w.re, w.im) := fun _ => rfl
    have hpre : 𝓀                               ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = strip := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, hmeq]
      rfl
    have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll t p.1 p.2) =
        ∫⁻ w in strip, 𝒜              (gEll t w.re w.im) := by
      rw [← hpre]
      exact (mp.setLIntegral_comp_preimage_emb 𝓀.measurableEmbedding                              
        (fun p : ℝ × ℝ => 𝒜              (gEll t p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).symm
    rw [← h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => 𝒜              (gEll t p.1 p.2)) := by
      unfold gEll Phi
      fun_prop
    exact 𝕆                               (fun p : ℝ × ℝ => 𝒜              (gEll t p.1 p.2))
      hmeas.aemeasurable
  unfold E2
  gcongr
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          𝒜              (gEll t u v)
      = ∫⁻ w in strip, 𝒜              (gEll t w.re w.im) := hstrip_eq.symm
    _ = ∫⁻ w in strip,
          𝒜              |(((𝓃            w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).det| * 𝒜              (f2 t 0 1 (Phi w)) :=
        𝒵                                    measurableSet_strip (fun w hw => (hval w hw).symm)
    _ ≤ ∫⁻ z : ℂ, 𝒜              (f2 t 0 1 z) := hle

end EllipticPullback

section PartTwoLowerBound

private def cQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => cQ k * (2 * k + 1) / (2 * k + 4)

private def wQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => wQ k * (2 * k + 3) / (2 * k + 4)

private def vQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => vQ k * (2 * k + 1) / (2 * k + 2)

private lemma cQ_nonneg (k : ℕ) : 0 ≤ cQ k := by
  induction k with
  | zero => norm_num [cQ]
  | succ k ih =>
    unfold cQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma wQ_nonneg (k : ℕ) : 0 ≤ wQ k := by
  induction k with
  | zero => norm_num [wQ]
  | succ k ih =>
    unfold wQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma vQ_nonneg (k : ℕ) : 0 ≤ vQ k := by
  induction k with
  | zero => norm_num [vQ]
  | succ k ih =>
    unfold vQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma cQ_eq_catalan (k : ℕ) : cQ k = (catalan k : ℚ) / (2 * 4 ^ k) := by
  induction k with
  | zero => simp [cQ]
  | succ k ih =>
    rw [cQ, ih]
    have hcb : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hc1 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    have hc2 : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
    have hrec : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = (4 * (k : ℚ) + 2) * (catalan k : ℚ) := by
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1
      push_cast at hcb hc1 hc2
      linear_combination (k + 1 : ℚ) * hc2 + hcb - 2 * (2 * k + 1) * hc1
    have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have hd2 : (4 : ℚ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd1, hd2]
    linear_combination -2 * hrec

private lemma cQ_conv (n : ℕ) :
    ∑ i ∈ 𝒪            (n + 1), cQ i * cQ (n - i) = 2 * cQ (n + 1) := by
  have h1 : ∀ i ∈ 𝒪            (n + 1),
      cQ i * cQ (n - i) = ((catalan i * catalan (n - i) : ℕ) : ℚ) / (4 * 4 ^ n) := by
    intro i hi
    have hle : i ≤ n := 𝓾.mp               (𝒽.mp                hi)
    rw [cQ_eq_catalan, cQ_eq_catalan, Nat.cast_mul, div_mul_div_comm]
    congr 1
    calc (2 * (4 : ℚ) ^ i) * (2 * 4 ^ (n - i))
        = 4 * (4 ^ i * 4 ^ (n - i)) := by ring
      _ = 4 * 4 ^ (i + (n - i)) := by rw [← pow_add]
      _ = 4 * 4 ^ n := by rw [𝔶                 hle]
  have hcat : (∑ i ∈ 𝒪            (n + 1), catalan i * catalan (n - i)) = catalan (n + 1) := by
    rw [catalan_succ, 𝕩               ]
  rw [𝒯                rfl h1, ← 𝓼             , ← 𝕄           , hcat,
    cQ_eq_catalan, pow_succ]
  have hd : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hd]

private lemma catalan_poly_le_one_sub_sqrt (N : ℕ) (hN : 1 ≤ N) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ 𝒪            N, (cQ k : ℝ) * x ^ (k + 1) ≤ 1 - 𝒩         (1 - x) := by
  let P : ℝ → ℝ := fun y => ∑ k ∈ 𝒪            N, (cQ k : ℝ) * y ^ (k + 1)
  have hsq_ge : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ (1 - P y) ^ 2 := by
    intro y hy
    have hsq : (P y) ^ 2 =
        ∑ p ∈ 𝒪            N ×ˢ 𝒪            N,
          ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      rw [sq, 𝕬                 , ← 𝕪                  ]
      apply 𝒯                rfl
      intro p _
      rw [pow_add, pow_add]
      ring
    let lo := (𝒪            N ×ˢ 𝒪            N).filter (fun p => p.1 + p.2 + 1 < N)
    let hi := (𝒪            N ×ˢ 𝒪            N).filter (fun p => ¬ (p.1 + p.2 + 1 < N))
    have hsplit : (P y) ^ 2 =
        (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) +
        (∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) := by
      rw [hsq, 𝕯                                   ]
    have hhi_nn : 0 ≤ ∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      apply 𝔭                
      intro p _
      have h1 : (0 : ℝ) ≤ (cQ p.1 : ℝ) := by exact_mod_cast cQ_nonneg p.1
      have h2 : (0 : ℝ) ≤ (cQ p.2 : ℝ) := by exact_mod_cast cQ_nonneg p.2
      positivity
    have hlo_eq : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
        2 * P y - y := by
      have hfiber : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          ∑ n ∈ 𝒪            (N - 1),
            ∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
              ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
        rw [← 𝕱                               (g := fun p : ℕ × ℕ => p.1 + p.2)]
        intro p hp
        simp only [lo, 𝓣                , 𝓰                 , 𝒽               ] at hp ⊢
        omega
      rw [hfiber]
      have hterm : ∀ n ∈ 𝒪            (N - 1),
          (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          2 * (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        intro n hn
        have hnlt : n < N - 1 := 𝒽.mp                hn
        have hbij : (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
            ∑ i ∈ 𝒪            (n + 1), ((cQ i * cQ (n - i) : ℚ) : ℝ) * y ^ (n + 2) := by
          symm
          refine 𝕶              (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' : i ≤ n := 𝓾.mp               (𝒽.mp                hi)
            simp only [lo, 𝓣                , 𝓰                 , 𝒽               ]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Prod.fst h
          · intro p hp
            simp only [lo, 𝓣                , 𝓰                 , 𝒽               ] at hp
            refine ⟨p.1, 𝒽.mpr                (by omega), ?_⟩
            ext
            · rfl
            · dsimp only; omega
          · intro i hi
            have hi' : i ≤ n := 𝓾.mp               (𝒽.mp                hi)
            rw [𝔶                 hi', 𝓴           ]
        rw [hbij, ← 𝕭             , ← 𝕂           , cQ_conv n]
        push_cast; ring
      rw [𝒯                rfl hterm]
      have hP_split : P y = (cQ 0 : ℝ) * y ^ 1 +
          ∑ n ∈ 𝒪            (N - 1), (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        dsimp [P]
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [𝔊                     ]
        rw [add_comm]
      have hc0 : (cQ 0 : ℝ) = 1 / 2 := by norm_num [cQ]
      rw [hP_split, hc0, mul_add, 𝒻             ]
      simp_rw [← mul_assoc]
      ring
    nlinarith [hsplit, hhi_nn, hlo_eq]
  have hP_le1 : ∀ y : ℝ, 0 ≤ y → y < 1 → P y ≤ 1 := by
    intro y hy0 hy1
    by_contra! hgt
    have hcont : ContinuousOn (fun s => 1 - P s) (Set.Icc 0 y) := by
      dsimp [P]
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (1 - P y) (1 - P 0) := by
      have hP0 : P 0 = 0 := by
        dsimp [P]
        apply 𝕴                 
        intro k _
        simp [zero_pow (𝓷                k)]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy0 hcont hmem
    dsimp only at hz0
    have hbad := hsq_ge z hz.1
    rw [hz0] at hbad
    linarith [hz.2]
  have hPx_le1 : P x ≤ 1 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hcont : Continuous P := by dsimp [P]; fun_prop
      have htend : 𝓽              (fun n : ℕ => P (1 - 1 / ((n : ℝ) + 2)))
          𝔉            (𝓝 (P 1)) := by
        have h1 : 𝓽              (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            𝔉            (𝓝 1) := by
          have ha : 𝓽              (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) 𝔉            (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (𝖄                                    _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub ha
        exact hcont.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (𝓁                           fun n => by
        apply hP_le1
        · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one this]; linarith
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith)
    · exact hP_le1 x hx0 hlt
  have hrt : 𝒩         (1 - x) ≤ 1 - P x := by
    rw [𝖉                 (by linarith)]
    exact hsq_ge x hx0
  linarith

private lemma integral_sin_even (k : ℕ) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), 𝒢        v ^ (2 * (k + 1)) = 2 * Real.pi * (wQ k : ℝ) := by
  induction k with
  | zero =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 0
    simp only [𝔒            , zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, 𝓱            , 𝔷              , pow_one, zero_mul, sub_self, zero_div] at h
    norm_num [wQ]
    linarith
  | succ k ih =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * (k + 1))
    rw [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega] at h
    rw [h, ih]
    simp only [𝓱            , 𝔷              , zero_pow (𝓷                _), zero_mul, sub_self,
      zero_div, zero_add, wQ, 𝔙           , 𝓴           , 𝕃           , 𝔀             ,
      𝔸               ]
    push_cast
    ring

private lemma integral_cos_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k) = (Real.pi / 2) * (vQ k : ℝ) := by
  induction k with
  | zero =>
    simp [vQ]
  | succ k ih =>
    have h := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    rw [h, ih]
    simp only [𝖝                  , 𝓱            , zero_pow (𝓷                _), zero_mul,
      mul_zero, sub_self, zero_div, zero_add, vQ, 𝔙           , 𝓴           , 𝕃           ,
      𝔀             , 𝔸               ]
    push_cast
    ring

private lemma lintegral_inv_cosh_odd_ge (k : ℕ) :
    𝒜              ((Real.pi / 2) * (vQ k : ℝ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), 𝒜              (((𝒦         u) ^ (2 * k + 1))⁻¹) := by
  let f : ℝ → ℝ := fun θ => 𝔣           (𝓗        θ)
  have hsub : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := by
    rintro u ⟨θ, hθ, rfl⟩
    dsimp [f]
    have htan : 0 < 𝓗        θ := 𝖆                                    hθ.1 hθ.2
    have hsh : 𝓈         0 < 𝓈         (𝔣           (𝓗        θ)) := by
      rw [𝖊             , 𝔵               ]; exact htan
    exact 𝖋.lt_iff_lt.mp                    hsh
  have hinj : 𝓮         f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb hab
    have htan : 𝓗        a = 𝓗        b := by
      have := congrArg 𝓈         hab
      simpa [f, 𝔵               ] using this
    exact 𝖈.injOn                    
      ⟨by linarith [𝒾          , ha.1], ha.2⟩
      ⟨by linarith [𝒾          , hb.1], hb.2⟩ htan
  have hcos_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < 𝒞        θ := fun θ hθ =>
    𝖜                       ⟨by linarith [𝒾          , hθ.1], hθ.2⟩
  have hrt_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      𝒩         (1 + 𝓗        θ ^ 2) = (𝒞        θ)⁻¹ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [𝖇                      ]
    have h1 : 1 + (𝒢        θ / 𝒞        θ) ^ 2 = ((𝒞        θ)⁻¹) ^ 2 := by
      field_simp [hc.ne']
      nlinarith [𝒷                      θ]
    rw [h1, 𝓑            (by positivity)]
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (𝒞        θ)⁻¹ (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    have h1 : HasDerivAt 𝓗        (𝒞        θ ^ 2)⁻¹ θ := by
      simpa [one_div] using 𝖒                   hc.ne'
    have h2 : HasDerivAt 𝔣           (𝒩         (1 + 𝓗        θ ^ 2))⁻¹ (𝓗        θ) :=
      𝖔                      (𝓗        θ)
    have h3 := h2.comp θ h1
    rw [hrt_cos θ hθ, inv_inv] at h3
    have hsimp : 𝒞        θ * (𝒞        θ ^ 2)⁻¹ = (𝒞        θ)⁻¹ := by
      field_simp [hc.ne']
    rw [hsimp] at h3
    exact h3.hasDerivWithinAt
  have hcov := 𝕍                                                       
    measurableSet_Ioo hderiv hinj
    (fun u => 𝒜              (((𝒦         u) ^ (2 * k + 1))⁻¹))
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      𝒜              |(𝒞        θ)⁻¹| * 𝒜              (((𝒦         (f θ)) ^ (2 * k + 1))⁻¹) =
        𝒜              (𝒞        θ ^ (2 * k)) := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [abs_of_pos (inv_pos.mpr hc), ← 𝒥                  (by positivity)]
    congr 1
    dsimp [f]
    rw [𝖙               , hrt_cos θ hθ, inv_pow, inv_inv, pow_succ]
    field_simp [hc.ne']
  have hint_oo : IntegrableOn (fun θ => 𝒞        θ ^ (2 * k)) (Set.Ioo 0 (Real.pi / 2)) volume :=
    ((by fun_prop : Continuous _).integrableOn_Icc).mono_set 𝔔                      
  have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))]
      fun θ => 𝒞        θ ^ (2 * k) :=
    𝓁                           (fun θ => by
      dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  calc 𝒜              ((Real.pi / 2) * (vQ k : ℝ))
      = 𝒜              (∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k)) := by
        rw [integral_cos_even k]
    _ = 𝒜              (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), 𝒞        θ ^ (2 * k)) := by
        rw [intervalIntegral.integral_of_le (by positivity), 𝓢                                         ]
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), 𝒜              (𝒞        θ ^ (2 * k)) :=
        𝓖                                                 hint_oo hnn_oo
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          𝒜              |(𝒞        θ)⁻¹| * 𝒜              (((𝒦         (f θ)) ^ (2 * k + 1))⁻¹) :=
        𝒵                                    measurableSet_Ioo (fun θ hθ => (hpt θ hθ).symm)
    _ = ∫⁻ u in f '' Set.Ioo (0 : ℝ) (Real.pi / 2),
          𝒜              (((𝒦         u) ^ (2 * k + 1))⁻¹) := hcov.symm
    _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), 𝒜              (((𝒦         u) ^ (2 * k + 1))⁻¹) :=
        𝕌                                hsub

def aNat : ℕ → ℕ
  | 0 => 250000000
  | k + 1 => (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))

def sumNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, a, acc =>
    let k := 38 - (n + 1)
    sumNat n ((a * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))) (acc + a)

private lemma aNat_le_term (k : ℕ) :
    (aNat k : ℚ) / 1000000000 ≤ cQ k * wQ k * vQ k := by
  induction k with
  | zero => norm_num [aNat, cQ, wQ, vQ]
  | succ k ih =>
    have hdiv : ((aNat (k + 1) : ℕ) : ℚ) *
        (((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) : ℚ) ≤
        ((aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1))
        ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))
    have hden_pos : (0 : ℚ) < ((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) := by positivity
    have hstep : (aNat (k + 1) : ℚ) / 1000000000 ≤
        ((aNat k : ℚ) / 1000000000) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      push_cast at hdiv hden_pos
      have h1 : (aNat (k + 1) : ℚ) ≤
          ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) :=
        (le_div_iff₀ hden_pos).mpr hdiv
      have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1000000000)
      linarith [show ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) / 1000000000 =
          ((aNat k : ℚ) / 1000000000) *
            (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
              ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) by ring]
    have hfac_nn : (0 : ℚ) ≤
        ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
          ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
    have hrhs : cQ (k + 1) * wQ (k + 1) * vQ (k + 1) =
        (cQ k * wQ k * vQ k) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      rw [cQ, wQ, vQ]
      have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
      have hd2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hd1, hd2]
    linarith

private lemma sumNat_eq (n : ℕ) (hn : n ≤ 38) (acc : ℕ) :
    sumNat n (aNat (38 - n)) acc = acc + ∑ j ∈ 𝒪            n, aNat (38 - n + j) := by
  induction n generalizing acc with
  | zero => simp [sumNat]
  | succ n ih =>
    have hn' : n ≤ 38 := by omega
    have hk : 38 - (n + 1) + 1 = 38 - n := by omega
    unfold sumNat
    dsimp only
    have ha : (aNat (38 - (n + 1)) * (2 * (38 - (n + 1)) + 1) * (2 * (38 - (n + 1)) + 3) *
        (2 * (38 - (n + 1)) + 1)) /
        ((2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 2)) =
        aNat (38 - n) := by
      rw [← hk, aNat]
    rw [ha, ih hn', 𝔊                     ]
    have hidx : ∀ j : ℕ, 38 - n + j = 38 - (n + 1) + (j + 1) := fun j => by omega
    simp_rw [hidx, Nat.add_zero]
    omega

private lemma nat_sum38_ge : 91300000000000 ≤ 314159 * sumNat 38 250000000 0 := by decide

private lemma rational_sum38_ge :
    (913 / 1000 : ℚ) ≤ (314159 / 100000 : ℚ) * ∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k := by
  have heq : ∑ k ∈ 𝒪            38, aNat k = sumNat 38 250000000 0 := by
    have h := sumNat_eq 38 le_rfl 0
    simpa [aNat] using h.symm
  have hle : ((∑ k ∈ 𝒪            38, aNat k : ℕ) : ℚ) / 1000000000 ≤
      ∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k := by
    rw [𝕄           , 𝓼             ]
    exact 𝓏                 (fun k _ => aNat_le_term k)
  have hnat : (91300000000000 : ℚ) ≤ 314159 * ((∑ k ∈ 𝒪            38, aNat k : ℕ) : ℚ) := by
    rw [heq]
    exact_mod_cast nat_sum38_ge
  linarith

private lemma elliptic_one_ge : 𝒜              (913 / 1000 : ℝ) ≤
    (𝒜              Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll 1 u v) := by
  have hg1 : ∀ u v : ℝ, 0 < u →
      ∑ k ∈ 𝒪            38,
        (cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) * ((𝒦         u) ^ (2 * k + 1))⁻¹ ≤
        gEll 1 u v := by
    intro u v hu
    have hcosh_pos : 0 < 𝒦         u := 𝖘             u
    have hcosh_ge1 : 1 ≤ 𝒦         u := 𝓧                u
    have hR_sq : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        𝒦         u ^ 2 - 𝒢        v ^ 2 := by
      have hd := elliptic_sq_diff 1 u v
      norm_num at hd
      linarith
    have hR : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ =
        𝒩         (𝒦         u ^ 2 - 𝒢        v ^ 2) := by
      rw [← hR_sq, 𝓑            (norm_nonneg _)]
    have hg_eq : gEll 1 u v = 𝒦         u * (1 - 𝒩         (1 - 𝒢        v ^ 2 / 𝒦         u ^ 2)) := by
      unfold gEll
      norm_num
      rw [hR]
      have hfactor : 𝒦         u ^ 2 - 𝒢        v ^ 2 =
          𝒦         u ^ 2 * (1 - 𝒢        v ^ 2 / 𝒦         u ^ 2) := by
        field_simp [hcosh_pos.ne']
      rw [hfactor, 𝔹             (sq_nonneg _), 𝓑            hcosh_pos.le]
      ring
    rw [hg_eq]
    have hx0 : 0 ≤ 𝒢        v ^ 2 / 𝒦         u ^ 2 := by positivity
    have hx1 : 𝒢        v ^ 2 / 𝒦         u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs : 𝒢        v ^ 2 ≤ 1 := 𝖍                  v
      nlinarith [hcosh_ge1, hs]
    have hpoly := catalan_poly_le_one_sub_sqrt 38 (by omega)
      (𝒢        v ^ 2 / 𝒦         u ^ 2) hx0 hx1
    have hmul := mul_le_mul_of_nonneg_left hpoly hcosh_pos.le
    rw [𝒻             ] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    apply 𝒯                rfl
    intro k _
    rw [div_pow, ← pow_mul, ← pow_mul]
    have hpow : 𝒦         u * (𝒦         u ^ (2 * (k + 1)))⁻¹ =
        (𝒦         u ^ (2 * k + 1))⁻¹ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_inv]
      field_simp [hcosh_pos.ne']
    have hring : (cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) * (𝒦         u ^ (2 * k + 1))⁻¹ =
        𝒦         u * ((cQ k : ℝ) * (𝒢        v ^ (2 * (k + 1)) / 𝒦         u ^ (2 * (k + 1)))) := by
      rw [div_eq_mul_inv]
      linear_combination (cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) * hpow.symm
    exact hring
  have hterm_int : ∀ k : ℕ,
      𝒜              (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          𝒜              ((cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) * ((𝒦         u) ^ (2 * k + 1))⁻¹) := by
    intro k
    have hc_nn : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
    have hpt : ∀ u v : ℝ,
        𝒜              ((cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) * ((𝒦         u) ^ (2 * k + 1))⁻¹) =
        𝒜              (cQ k : ℝ) * 𝒜              (((𝒦         u) ^ (2 * k + 1))⁻¹) *
          𝒜              (𝒢        v ^ (2 * (k + 1))) := by
      intro u v
      have hs_nn : 0 ≤ 𝒢        v ^ (2 * (k + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hc_pos : 0 ≤ ((𝒦         u) ^ (2 * k + 1))⁻¹ := by positivity
      rw [← 𝒥                  hc_nn, ← 𝒥                  (mul_nonneg hc_nn hc_pos)]
      congr 1; ring
    simp_rw [hpt]
    have hsin_eq : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (𝒢        v ^ (2 * (k + 1))) =
        𝒜              (2 * Real.pi * (wQ k : ℝ)) := by
      have hint : IntegrableOn (fun v => 𝒢        v ^ (2 * (k + 1)))
          (Set.Ioo 0 (2 * Real.pi)) volume :=
        ((by fun_prop : Continuous _).integrableOn_Icc).mono_set 𝔔                      
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
          fun v => 𝒢        v ^ (2 * (k + 1)) :=
        𝓁                           fun v => by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      rw [← 𝓖                                                 hint hnn,
        ← 𝓢                                         ,
        ← intervalIntegral.integral_of_le (by positivity), integral_sin_even k]
    have hpull : ∀ u : ℝ,
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          𝒜              (cQ k : ℝ) * 𝒜              (((𝒦         u) ^ (2 * k + 1))⁻¹) *
            𝒜              (𝒢        v ^ (2 * (k + 1))) =
        (𝒜              (cQ k : ℝ) * 𝒜              (2 * Real.pi * (wQ k : ℝ))) *
          𝒜              (((𝒦         u) ^ (2 * k + 1))⁻¹) := by
      intro u
      rw [𝓊                                 _ (by fun_prop), hsin_eq]
      ring
    simp_rw [hpull]
    rw [𝓊                                 _ (by fun_prop)]
    have hw_nn : (0 : ℝ) ≤ (wQ k : ℝ) := by exact_mod_cast wQ_nonneg k
    have hv_nn : (0 : ℝ) ≤ (vQ k : ℝ) := by exact_mod_cast vQ_nonneg k
    have hprod_eq : 𝒜              (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) =
        (𝒜              (cQ k : ℝ) * 𝒜              (2 * Real.pi * (wQ k : ℝ))) *
          𝒜              ((Real.pi / 2) * (vQ k : ℝ)) := by
      rw [← 𝒥                  hc_nn,
        ← 𝒥                  (mul_nonneg hc_nn (by positivity))]
      congr 1
      push_cast
      ring
    rw [hprod_eq]
    gcongr
    exact lintegral_inv_cosh_odd_ge k
  have hsum_le : 𝒜              (Real.pi ^ 2 * (∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll 1 u v) := by
    have hcast : 𝒜              (Real.pi ^ 2 * (∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ)) =
        ∑ k ∈ 𝒪            38, 𝒜              (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) := by
      rw [𝕂           , 𝒻             , 𝓅                           ]
      intro k _
      have hqnn : 0 ≤ cQ k * wQ k * vQ k :=
        mul_nonneg (mul_nonneg (cQ_nonneg k) (wQ_nonneg k)) (vQ_nonneg k)
      have hR : (0 : ℝ) ≤ (cQ k * wQ k * vQ k : ℚ) := by exact_mod_cast hqnn
      positivity
    rw [hcast]
    calc ∑ k ∈ 𝒪            38, 𝒜              (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ))
        ≤ ∑ k ∈ 𝒪            38,
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              𝒜              ((cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) *
                ((𝒦         u) ^ (2 * k + 1))⁻¹) :=
          𝓏                 (fun k _ => hterm_int k)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∑ k ∈ 𝒪            38,
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              𝒜              ((cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) *
                ((𝒦         u) ^ (2 * k + 1))⁻¹) := by
          rw [𝓫                                ]
          intro k _
          have hm : Measurable (fun p : ℝ × ℝ =>
              𝒜              ((cQ k : ℝ) * 𝒢        p.2 ^ (2 * (k + 1)) *
                ((𝒦         p.1) ^ (2 * k + 1))⁻¹)) := by fun_prop
          exact hm.lintegral_prod_right'
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∑ k ∈ 𝒪            38,
              𝒜              ((cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) *
                ((𝒦         u) ^ (2 * k + 1))⁻¹) := by
          refine 𝒵                                    measurableSet_Ioi (fun u _ => ?_)
          rw [𝓫                                ]
          intro k _; fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (∑ k ∈ 𝒪            38,
              (cQ k : ℝ) * 𝒢        v ^ (2 * (k + 1)) * ((𝒦         u) ^ (2 * k + 1))⁻¹) := by
          refine 𝒵                                    measurableSet_Ioi (fun u _ => ?_)
          refine 𝒵                                    measurableSet_Ioo (fun v _ => ?_)
          rw [𝓅                           ]
          intro k _
          have h1 : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
          have h2 : 0 ≤ 𝒢        v ^ (2 * (k + 1)) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          have h3 : 0 ≤ ((𝒦         u) ^ (2 * k + 1))⁻¹ := by positivity
          positivity
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (gEll 1 u v) := by
          refine 𝓬                                measurableSet_Ioi (fun u hu => ?_)
          exact 𝓬                                measurableSet_Ioo
            (fun v _ => 𝒸                        (hg1 u v hu))
  have hpi_bound : (913 / 1000 : ℝ) ≤ Real.pi * (∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ) := by
    have hq : (913 / 1000 : ℝ) ≤ (314159 / 100000 : ℝ) *
        ((∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr rational_sum38_ge
      simpa only [𝓴           , 𝔙           , 𝔀             ] using h
    have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [𝖏            ]
    have hsum_nn : (0 : ℝ) ≤ ((∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have : 0 ≤ (314159 / 100000 : ℝ) * ((∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
        linarith
      nlinarith
    exact hq.trans (mul_le_mul_of_nonneg_right hpi hsum_nn)
  have hdiv_pi : 𝒜              (Real.pi * (∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ)) =
      (𝒜              Real.pi)⁻¹ *
        𝒜              (Real.pi ^ 2 * (∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ)) := by
    rw [← 𝕒                         𝒾          , ← 𝒥                  (by positivity)]
    congr 1
    field_simp [𝒾.ne'          ]
  calc 𝒜              (913 / 1000 : ℝ)
      ≤ 𝒜              (Real.pi * (∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ)) :=
        𝒸                        hpi_bound
    _ = (𝒜              Real.pi)⁻¹ *
          𝒜              (Real.pi ^ 2 * (∑ k ∈ 𝒪            38, cQ k * wQ k * vQ k : ℚ)) :=
        hdiv_pi
    _ ≤ (𝒜              Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (gEll 1 u v) := by gcongr

end PartTwoLowerBound

end Erdos114H2Proof


namespace Erdos114H3A

open MeasureTheory Set
open scoped ENNReal

lemma poisson_integral {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, (1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2) = Real.pi := by
  have hden1 : ∀ v : ℝ, 0 < 1 + r * 𝒞        v := by
    intro v
    have h1 : |r * 𝒞        v| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (𝓠                   v)
    have h2 : -|r| ≤ r * 𝒞        v := (abs_le.mp h1).1
    linarith
  have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * 𝒞        v + r ^ 2 := by
    intro v
    have h1 : 1 + 2 * r * 𝒞        v + r ^ 2 = (1 + r * 𝒞        v) ^ 2 + (r * 𝒢        v) ^ 2 := by
      nlinarith [𝒷                      v]
    rw [h1]
    have hp := hden1 v
    positivity
  let F : ℝ → ℝ := fun v => v - 2 * ā           (r * 𝒢        v / (1 + r * 𝒞        v))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2)) v := by
    intro v _
    have hd1 : 1 + r * 𝒞        v ≠ 0 := (hden1 v).ne'
    have hd2 : 1 + 2 * r * 𝒞        v + r ^ 2 ≠ 0 := (hden2 v).ne'
    have hnum : HasDerivAt (fun x => r * 𝒢        x) (r * 𝒞        v) v :=
      (𝖓                   v).const_mul r
    have hden : HasDerivAt (fun x => 1 + r * 𝒞        x) (-(r * 𝒢        v)) v := by
      simpa [mul_neg] using ((𝔪                   v).const_mul r).const_add 1
    have hq := hnum.div hden hd1
    have hq_val : (r * 𝒞        v * (1 + r * 𝒞        v) - r * 𝒢        v * -(r * 𝒢        v)) /
        (1 + r * 𝒞        v) ^ 2 = (r * 𝒞        v + r ^ 2) / (1 + r * 𝒞        v) ^ 2 := by
      congr 1
      nlinarith [𝒷                      v]
    rw [hq_val] at hq
    have hatan := (𝖕                      (r * 𝒢        v / (1 + r * 𝒞        v))).comp v hq
    have hF := (hasDerivAt_id v).sub (hatan.const_mul 2)
    have hsimp : 1 - 2 * (1 / (1 + (r * 𝒢        v / (1 + r * 𝒞        v)) ^ 2) *
        ((r * 𝒞        v + r ^ 2) / (1 + r * 𝒞        v) ^ 2)) =
        (1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2) := by
      have hsq : 1 + (r * 𝒢        v / (1 + r * 𝒞        v)) ^ 2 =
          (1 + 2 * r * 𝒞        v + r ^ 2) / (1 + r * 𝒞        v) ^ 2 := by
        field_simp [hd1]
        nlinarith [𝒷                      v]
      rw [hsq]
      field_simp [hd1, hd2]
      ring
    exact hF.congr_deriv hsimp
  have hint : IntervalIntegrable (fun v => (1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun v => (hden2 v).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

lemma sin_sq_div_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, 𝒢        v ^ 2 / (1 + 2 * r * 𝒞        v + r ^ 2) = Real.pi / 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_one]
    have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) 0
    simp only [𝔒            , zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, 𝓱            , 𝖎          , pow_one, zero_mul, sub_self, zero_div] at h
    linarith
  · have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * 𝒞        v + r ^ 2 := by
      intro v
      have h1 : |r * 𝒞        v| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (𝓠                   v)
      have h2 : -|r| ≤ r * 𝒞        v := (abs_le.mp h1).1
      have hpos : 0 < 1 + r * 𝒞        v := by linarith
      have hsq : 1 + 2 * r * 𝒞        v + r ^ 2 = (1 + r * 𝒞        v) ^ 2 + (r * 𝒢        v) ^ 2 := by
        nlinarith [𝒷                      v]
      rw [hsq]; positivity
    have hrew : ∀ v : ℝ,
        𝒢        v ^ 2 / (1 + 2 * r * 𝒞        v + r ^ 2) =
        (1 / (4 * r ^ 2)) *
          ((1 + r ^ 2 - 2 * r * 𝒞        v) -
            (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2))) := by
      intro v
      have hd := (hden2 v).ne'
      have h4r : 4 * r ^ 2 ≠ 0 := by positivity
      field_simp [hd, h4r]
      nlinarith [𝒷                      v]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun v => 1 + r ^ 2 - 2 * r * 𝒞        v) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun v => (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2))) volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) (fun v => (hden2 v).ne'))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, poisson_integral hr]
    have hcos : ∫ v in (0 : ℝ)..Real.pi, (1 + r ^ 2 - 2 * r * 𝒞        v) =
        (1 + r ^ 2) * Real.pi := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos]
      simp [sub_zero, mul_comm]
    rw [hcos]
    field_simp [hr0]
    ring
lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix 𝓇                , 𝔤                 ]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (𝓇                 0) = c := by
    simp [𝓒                    ]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (𝓇                 1) = c * Complex.I := by
    simp [𝓒                    ]
  simp only [LinearMap.toMatrix_apply, h0, h1, 𝓻                         ,
    𝔖                   , 𝔛                  ,
    𝓍             , 𝓎             , 𝔁           , 𝔂           ]
  rw [𝒿              , 𝒹                   ]
  ring
lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ


private lemma integral_sin_sq_div_add_cos_pi {A B : ℝ} (hAB : |B| < A) :
    ∫ v in (0 : ℝ)..Real.pi, 𝒢        v ^ 2 / (A + B * 𝒞        v) =
      Real.pi / (A + 𝒩         (A ^ 2 - B ^ 2)) := by
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hA2B2 : 0 < A ^ 2 - B ^ 2 := by
    have : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA0])
    linarith
  let D : ℝ := A + 𝒩         (A ^ 2 - B ^ 2)
  have hD0 : 0 < D := by dsimp [D]; positivity
  let r : ℝ := B / D
  have hr_abs : |r| < 1 := by
    dsimp [r, D]
    rw [abs_div, abs_of_pos hD0, div_lt_one hD0]
    linarith [𝔈.mpr             hA2B2]
  have hrel : ∀ v : ℝ,
      A + B * 𝒞        v = (D / 2) * (1 + 2 * r * 𝒞        v + r ^ 2) := by
    intro v
    have hsq : 𝒩         (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := 𝓆            hA2B2.le
    dsimp [r]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
    dsimp [D]
    nlinarith [hsq]
  have hrew : ∀ v : ℝ, 𝒢        v ^ 2 / (A + B * 𝒞        v) =
      (2 / D) * (𝒢        v ^ 2 / (1 + 2 * r * 𝒞        v + r ^ 2)) := by
    intro v
    rw [hrel v]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, sin_sq_div_poisson hr_abs]
  dsimp [D]
  field_simp [hD0.ne']

lemma image_cos_Ioo : 𝒞        '' Ioo 0 Real.pi = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    constructor
    · have := 𝓳                                  h0.le le_rfl hπ
      rwa [𝖞          ] at this
    · have := 𝓳                                  le_rfl hπ.le h0
      rwa [𝖚            ] at this
  · rintro ⟨h1, h2⟩
    exact ⟨Ą           y, ⟨Ă.mpr               h2, ă.mpr                 h1⟩,
      Ā               h1.le h2.le⟩

lemma lintegral_cos_subst (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (-1) 1, g y =
      ∫⁻ θ in Ioo 0 Real.pi, 𝒜              (𝒢        θ) * g (𝒞        θ) := by
  rw [← image_cos_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun θ => -𝒢        θ)
    (fun θ _ => (𝔪                   θ).hasDerivWithinAt)
    (𝖑.mono              Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  rw [abs_neg, abs_of_pos (𝓚                            hθ.1 hθ.2)]

lemma lintegral_scale_subst {lam : ℝ} (hl : 0 < lam) (A B : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (lam * A) (lam * B), g y =
      𝒜              lam * ∫⁻ Y in Ioo A B, g (lam * Y) := by
  rw [← Set.image_mul_left_Ioo hl]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => lam)
    (fun Y _ => by simpa using ((hasDerivAt_id Y).const_mul lam).hasDerivWithinAt)
    ((mul_right_injective₀ hl.ne').injOn)]
  rw [abs_of_pos hl, lintegral_const_mul' _ _ 𝒬                    ]

lemma lintegral_reflect_subst (c A B : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (c - B) (c - A), g y = ∫⁻ Y in Ioo A B, g (c - Y) := by
  rw [← Set.image_const_sub_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => -1)
    (fun Y _ => by simpa using ((hasDerivAt_id Y).const_sub c).hasDerivWithinAt)
    ((sub_right_injective).injOn)]
  simp

noncomputable def Lam (d q : ℝ) : ℝ := 1 / (d + 𝒩         (d ^ 2 - q))

lemma semicircle_stieltjes {d h : ℝ} (hdh : |h| < d) :
    ∫⁻ y in Ioo (-1) 1, 𝒜              (𝒩         (1 - y ^ 2) / (d - h * y)) =
      𝒜              (Real.pi * Lam d (h ^ 2)) := by
  have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg h) hdh
  have hden : ∀ v : ℝ, 0 < d + (-h) * 𝒞        v := by
    intro v
    have h1 : |(-h) * 𝒞        v| ≤ |h| := by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg h) (𝓠                   v)
    have h2 : -|h| ≤ (-h) * 𝒞        v := (abs_le.mp h1).1
    linarith
  rw [lintegral_cos_subst]
  have hpt : ∀ θ ∈ Ioo 0 Real.pi,
      𝒜              (𝒢        θ) *
          𝒜              (𝒩         (1 - 𝒞        θ ^ 2) / (d - h * 𝒞        θ)) =
        𝒜              (𝒢        θ ^ 2 / (d + (-h) * 𝒞        θ)) := by
    intro θ hθ
    have hs : 0 < 𝒢        θ := 𝓚                            hθ.1 hθ.2
    rw [← 𝒥                  hs.le]
    congr 1
    have hsq : 𝒩         (1 - 𝒞        θ ^ 2) = 𝒢        θ := by
      rw [← 𝔢          , 𝓑            hs.le]
    rw [hsq]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
  have hcont : Continuous (fun v => 𝒢        v ^ 2 / (d + (-h) * 𝒞        v)) :=
    (by fun_prop : Continuous _).div (by fun_prop) (fun v => (hden v).ne')
  have hint : IntegrableOn (fun v => 𝒢        v ^ 2 / (d + (-h) * 𝒞        v))
      (Ioo 0 Real.pi) volume :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun v => 𝒢        v ^ 2 / (d + (-h) * 𝒞        v) :=
    𝓁                           fun v => div_nonneg (sq_nonneg _) (hden v).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le 𝒾.le          ,
    integral_sin_sq_div_add_cos_pi (by rwa [abs_neg])]
  unfold Lam
  congr 1
  rw [neg_sq]
  ring


lemma cs_bound {a b x : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (hx : x ^ 2 ≤ 1) :
    |a| * |x| + |b| * 𝒩         (1 - x ^ 2) ≤ 1 := by
  have hs : 𝒩         (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := 𝓆            (by linarith)
  have hs0 : 0 ≤ 𝒩         (1 - x ^ 2) := 𝓂                _
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h1 : (|a| * |x| + |b| * 𝒩         (1 - x ^ 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (|a| * 𝒩         (1 - x ^ 2) - |b| * |x|)]
  have h0 : 0 ≤ |a| * |x| + |b| * 𝒩         (1 - x ^ 2) := by positivity
  nlinarith

noncomputable def LHSv (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioo 0 (2 * Real.pi),
    𝒜              (𝒢        v ^ 2 * Lam (C + a * 𝒞        v) (b ^ 2 * 𝒢        v ^ 2))

noncomputable def LHSx (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-1) 1,
    𝒜              (𝒩         (1 - x ^ 2) * Lam (C + a * x) (b ^ 2 * (1 - x ^ 2)))

lemma LHSv_eq (C a b : ℝ) : LHSv C a b = 2 * LHSx C a b := by
  unfold LHSv LHSx
  set g : ℝ → ℝ≥0∞ := fun v =>
    𝒜              (𝒢        v ^ 2 * Lam (C + a * 𝒞        v) (b ^ 2 * 𝒢        v ^ 2)) with hg
  have hpi := 𝒾          
  have hsplit : ∫⁻ v in Ioo 0 (2 * Real.pi), g v =
      (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v := by
    calc ∫⁻ v in Ioo 0 (2 * Real.pi), g v
        = ∫⁻ v in Ioo 0 Real.pi ∪ Ico Real.pi (2 * Real.pi), g v := by
          rw [Set.Ioo_union_Ico_eq_Ioo hpi (by linarith : Real.pi ≤ 2 * Real.pi)]
      _ = (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ico Real.pi (2 * Real.pi), g v :=
          lintegral_union measurableSet_Ico
            (Set.disjoint_left.mpr (fun x h1 h2 => lt_irrefl _ (h1.2.trans_le h2.1)))
      _ = (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v := by
          congr 1
          exact (setLIntegral_congr Ioo_ae_eq_Ico).symm
  have hrefl : ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v = ∫⁻ v in Ioo 0 Real.pi, g v := by
    have h := lintegral_reflect_subst (2 * Real.pi) 0 Real.pi g
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
    simp only [hg, 𝖌                  , 𝖛                  , neg_sq]
  have hhalf : ∫⁻ v in Ioo 0 Real.pi, g v = ∫⁻ x in Ioo (-1) 1,
      𝒜              (𝒩         (1 - x ^ 2) * Lam (C + a * x) (b ^ 2 * (1 - x ^ 2))) := by
    rw [lintegral_cos_subst]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    have hs : 0 < 𝒢        θ := 𝓚                            hθ.1 hθ.2
    have hsq : 𝒩         (1 - 𝒞        θ ^ 2) = 𝒢        θ := by
      rw [← 𝔢          , 𝓑            hs.le]
    simp only [hg]
    rw [← 𝒥                  hs.le, hsq, ← 𝔢          ]
    congr 1
    ring
  rw [hsplit, hrefl, hhalf]
  ring

noncomputable def Qxy (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-1) 1, ∫⁻ y in Ioo (-1) 1,
    𝒜              (𝒩         (1 - x ^ 2) *
      (𝒩         (1 - y ^ 2) / (C + a * x - b * 𝒩         (1 - x ^ 2) * y)))

lemma denom_pos {C a b x : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) (hx : x ^ 2 ≤ 1) :
    |b * 𝒩         (1 - x ^ 2)| < C + a * x := by
  have hcs := cs_bound hab hx
  rw [abs_mul, abs_of_nonneg (𝓂                _)]
  have : -(|a| * |x|) ≤ a * x := by rw [← abs_mul]; exact neg_abs_le _
  linarith

lemma LHSx_eq {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    𝒜              Real.pi * LHSx C a b = Qxy C a b := by
  unfold LHSx Qxy
  rw [← lintegral_const_mul' _ _ 𝒬                    ]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hs0 : 0 ≤ 𝒩         (1 - x ^ 2) := 𝓂                _
  have hs2 : 𝒩         (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := 𝓆            (by linarith)
  have hst := semicircle_stieltjes (denom_pos hC hab hx2)
  have hpt : ∀ y : ℝ, 𝒜              (𝒩         (1 - x ^ 2) *
      (𝒩         (1 - y ^ 2) / (C + a * x - b * 𝒩         (1 - x ^ 2) * y))) =
      𝒜              (𝒩         (1 - x ^ 2)) *
        𝒜              (𝒩         (1 - y ^ 2) /
          ((C + a * x) - (b * 𝒩         (1 - x ^ 2)) * y)) := by
    intro y
    rw [← 𝒥                  hs0]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ 𝒬                    , hst,
    ← 𝒥                  𝒾.le          , ← 𝒥                  hs0]
  congr 1
  rw [mul_pow, hs2]
  ring


lemma mem_Ioo_sqrt_iff {u Y : ℝ} (hu : 0 ≤ u) :
    Y ∈ Ioo (-𝒩         u) (𝒩         u) ↔ Y ^ 2 < u := by
  constructor
  · rintro ⟨h1, h2⟩
    have := sq_lt_sq' h1 h2
    rwa [𝓆            hu] at this
  · intro h
    have h' : Y ^ 2 < 𝒩         u ^ 2 := by rwa [𝓆            hu]
    exact abs_lt_of_sq_lt_sq' h' (𝓂                u)

lemma ofReal_sqrt_eq_lintegral {y : ℝ} (_hy : y ^ 2 ≤ 1) :
    𝒜              (𝒩         (1 - y ^ 2)) =
      ∫⁻ s in Ioo 0 1, (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) := by
  have hr1 : 𝒩         (1 - y ^ 2) ≤ 1 := by
    rw [𝔴               ]; nlinarith
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) =
      (Ioo 0 (𝒩         (1 - y ^ 2))).indicator 1 s := by
    intro s hs
    rw [𝓲                  ]
    have hiff : s ^ 2 + y ^ 2 < 1 ↔ s ∈ Ioo 0 (𝒩         (1 - y ^ 2)) := by
      constructor
      · intro h
        exact ⟨hs.1, (𝕀            hs.1.le).mpr (by linarith)⟩
      · intro h
        have := (𝕀            hs.1.le).mp h.2
        linarith
    by_cases h : s ^ 2 + y ^ 2 < 1
    · rw [if_pos h, if_pos (hiff.mp h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_indicator_one measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo]
  rw [𝔳.mpr                 (Ioo_subset_Ioo le_rfl hr1), 𝖅              , sub_zero]

noncomputable def Kf (C α β x Y : ℝ) : ℝ≥0∞ :=
  if x ^ 2 + Y ^ 2 < 1 then 𝒜              (1 / (C + α * x - β * Y)) else 0

lemma inner_y_eq {C a b x : ℝ} (hx : x ^ 2 < 1) :
    ∫⁻ y in Ioo (-1) 1, 𝒜              (𝒩         (1 - x ^ 2) *
      (𝒩         (1 - y ^ 2) / (C + a * x - b * 𝒩         (1 - x ^ 2) * y))) =
    ∫⁻ s in Ioo 0 1, 𝒜              (𝒩         (1 - s ^ 2)) *
      ∫⁻ Y, Kf C a (b * 𝒩         (1 - s ^ 2)) x Y := by
  have hρ0 : 0 < 𝒩         (1 - x ^ 2) := 𝔈.mpr             (by linarith)
  set ρ := 𝒩         (1 - x ^ 2) with hρ
  set f : ℝ → ℝ≥0∞ := fun y => 𝒜              (ρ / (C + a * x - b * ρ * y)) with hf
  have step1 : ∀ y ∈ Ioo (-1 : ℝ) 1,
      𝒜              (ρ * (𝒩         (1 - y ^ 2) / (C + a * x - b * ρ * y))) =
      ∫⁻ s in Ioo 0 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) := by
    intro y hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hmul : ∀ s : ℝ, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
        (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) * f y := by
      intro s; split_ifs <;> simp
    simp_rw [hmul]
    rw [lintegral_mul_const' _ _ 𝒬                    , ← ofReal_sqrt_eq_lintegral hy2,
      ← 𝒥                  (𝓂                _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo step1]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hr0 : 0 < 𝒩         (1 - s ^ 2) := 𝔈.mpr             (by nlinarith [hs.1, hs.2])
  set r := 𝒩         (1 - s ^ 2) with hr
  have hr1 : r ≤ 1 := by rw [hr, 𝔴               ]; nlinarith [sq_nonneg s]
  have hA : ∫⁻ y in Ioo (-1) 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
      ∫⁻ y in Ioo (-r) r, f y := by
    have hpt : ∀ y ∈ Ioo (-1 : ℝ) 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
        (Ioo (-r) r).indicator f y := by
      intro y _
      rw [𝓲                  ]
      have hiff : s ^ 2 + y ^ 2 < 1 ↔ y ∈ Ioo (-r) r := by
        rw [hr, mem_Ioo_sqrt_iff hs2]; constructor <;> intro h <;> linarith
      by_cases h : s ^ 2 + y ^ 2 < 1
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt, setLIntegral_indicator measurableSet_Ioo,
      𝔳.mpr                 (Ioo_subset_Ioo (by linarith) hr1)]
  have hB : ∫⁻ y in Ioo (-r) r, f y =
      𝒜              r * ∫⁻ Y in Ioo (-ρ) ρ, 𝒜              (1 / (C + a * x - (b * r) * Y)) := by
    have hl : 0 < r / ρ := div_pos hr0 hρ0
    have hI : Ioo (-r) r = Ioo ((r / ρ) * (-ρ)) ((r / ρ) * ρ) := by
      congr 1 <;> field_simp
    rw [hI, lintegral_scale_subst hl, ← lintegral_const_mul' _ _ 𝒬                    ,
      ← lintegral_const_mul' _ _ 𝒬                    ]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun Y _ => ?_)
    rw [hf]
    simp only
    rw [← 𝒥                  hl.le, ← 𝒥                  hr0.le]
    congr 1
    have h1 : b * ρ * (r / ρ * Y) = b * r * Y := by field_simp
    rw [h1]
    field_simp
  have hC : ∫⁻ Y in Ioo (-ρ) ρ, 𝒜              (1 / (C + a * x - (b * r) * Y)) =
      ∫⁻ Y, Kf C a (b * r) x Y := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext Y
    unfold Kf
    rw [𝓲                  ]
    have hx2 : 0 ≤ 1 - x ^ 2 := by linarith
    have hiff : x ^ 2 + Y ^ 2 < 1 ↔ Y ∈ Ioo (-ρ) ρ := by
      rw [hρ, mem_Ioo_sqrt_iff hx2]; constructor <;> intro h <;> linarith
    by_cases h : x ^ 2 + Y ^ 2 < 1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [hA, hB, hC]

noncomputable def Dk (C α β : ℝ) : ℝ≥0∞ := ∫⁻ x, ∫⁻ Y, Kf C α β x Y

lemma Qxy_eq {C a b : ℝ} :
    Qxy C a b = ∫⁻ s in Ioo 0 1,
      𝒜              (𝒩         (1 - s ^ 2)) * Dk C a (b * 𝒩         (1 - s ^ 2)) := by
  unfold Qxy
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun x hx => inner_y_eq (C := C) (a := a) (b := b) (by nlinarith [hx.1, hx.2]))]
  have hzero : ∀ x : ℝ, x ∉ Ioo (-1 : ℝ) 1 → ∀ s Y : ℝ,
      Kf C a (b * 𝒩         (1 - s ^ 2)) x Y = 0 := by
    intro x hx s Y
    unfold Kf
    have hx1 : 1 ≤ x ^ 2 := by
      by_contra hcon
      push_neg at hcon
      exact hx ⟨by nlinarith, by nlinarith⟩
    rw [if_neg (by nlinarith [sq_nonneg Y])]
  rw [setLIntegral_eq_of_support_subset]
  swap
  · intro x hx
    by_contra hcon
    apply hx
    simp only
    have : ∀ s, 𝒜              (𝒩         (1 - s ^ 2)) *
        ∫⁻ Y, Kf C a (b * 𝒩         (1 - s ^ 2)) x Y = 0 := by
      intro s
      simp [hzero x hcon s]
    simp [this]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    apply Measurable.mul (by fun_prop)
    have hK : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        Kf C a (b * 𝒩         (1 - q.1.2 ^ 2)) q.1.1 q.2) := by
      unfold Kf
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
        measurable_const
    exact hK.lintegral_prod_right'
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
  unfold Dk
  rw [lintegral_const_mul' _ _ 𝒬                    ]


noncomputable def Dball (C : ℝ) (ω : ℂ) : ℝ≥0∞ :=
  ∫⁻ p : ℂ, if ‖p‖ < 1 then 𝒜              (1 / (C + (ω * p).re)) else 0

lemma Dk_eq (C α β : ℝ) : Dk C α β = Dball C ⟨α, β⟩ := by
  have hmeas : Measurable (fun q : ℝ × ℝ => Kf C α β q.1 q.2) := by
    unfold Kf
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  have h1 : Dk C α β = ∫⁻ q : ℝ × ℝ, Kf C α β q.1 q.2 := by
    unfold Dk
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  have h2 : ∫⁻ q : ℝ × ℝ, Kf C α β q.1 q.2 = ∫⁻ p : ℂ, Kf C α β p.re p.im :=
    (𝓨.lintegral_comp_emb                                        
      𝓀.measurableEmbedding                               (fun q => Kf C α β q.1 q.2)).symm
  rw [h1, h2]
  unfold Dball Kf
  congr 1
  ext p
  have hn : ‖p‖ < 1 ↔ p.re ^ 2 + p.im ^ 2 < 1 := by
    have h := 𝒿               p
    rw [𝒹                   ] at h
    constructor
    · intro hp
      have : ‖p‖ ^ 2 < 1 := by
        have h0 := norm_nonneg p
        nlinarith
      nlinarith
    · intro hp
      have h0 := norm_nonneg p
      by_contra hcon
      push_neg at hcon
      nlinarith
  have hre : ((⟨α, β⟩ : ℂ) * p).re = α * p.re - β * p.im := by
    simp [𝓍             ]
  by_cases h : p.re ^ 2 + p.im ^ 2 < 1
  · rw [if_pos h, if_pos (hn.mpr h), hre]
    congr 2
    ring
  · rw [if_neg h, if_neg (fun h' => h (hn.mp h'))]

lemma lintegral_rot (c : ℂ) (hc : ‖c‖ = 1) (g : ℂ → ℝ≥0∞) :
    ∫⁻ p, g (c * p) = ∫⁻ p, g p := by
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hT_img : (fun w => c * w) '' 𝓘        = 𝓘        := by
    ext z
    simp only [𝔾            , 𝕁           , true_and, iff_true]
    exact ⟨c⁻¹ * z, by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩
  have hT_inj : 𝓮         (fun w => c * w) 𝓘        :=
    fun x _ y _ h => mul_left_cancel₀ hc0 h
  have hT_deriv : ∀ w ∈ (𝓘        : Set ℂ), HasFDerivWithinAt (fun w => c * w)
      ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) 𝓘        w := by
    intro w _
    have hd : HasDerivAt (fun w => c * w) c w := by
      simpa using (hasDerivAt_id w).const_mul c
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
    MeasurableSet.univ hT_deriv hT_inj g
  rw [hT_img, Measure.restrict_univ] at hcov
  rw [hcov, det_complex_smul, hc]
  simp

lemma Dball_rot (C : ℝ) (ω c : ℂ) (hc : ‖c‖ = 1) : Dball C (ω * c) = Dball C ω := by
  unfold Dball
  have h := lintegral_rot c hc (fun p : ℂ =>
    if ‖p‖ < 1 then 𝒜              (1 / (C + (ω * p).re)) else 0)
  rw [← h]
  refine lintegral_congr (fun p => ?_)
  simp only [norm_mul, hc, one_mul, mul_assoc]

lemma Dball_norm (C : ℝ) (ω : ℂ) : Dball C ω = Dball C (‖ω‖ : ℂ) := by
  by_cases hω : ω = 0
  · subst hω; simp
  · have hn : 0 < ‖ω‖ := norm_pos_iff.mpr hω
    have hc : ‖(starRingEnd ℂ ω) / (‖ω‖ : ℂ)‖ = 1 := by
      rw [norm_div, 𝔩                , 𝒴                , 𝒱                   hn.le,
        div_self hn.ne']
    have hmul : ω * ((starRingEnd ℂ ω) / (‖ω‖ : ℂ)) = (‖ω‖ : ℂ) := by
      rw [mul_div_assoc', 𝕠               , 𝒶                        ]
      have : (‖ω‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      push_cast
      ring
    rw [← Dball_rot C ω _ hc, hmul]

lemma Dball_neg (C : ℝ) (ω : ℂ) : Dball C (-ω) = Dball C ω := by
  have h := Dball_rot C ω (-1) (by simp)
  rwa [mul_neg_one] at h

lemma Dball_meas (C : ℝ) (ω : ℂ) : Measurable (fun p : ℂ =>
    if ‖p‖ < 1 then 𝒜              (1 / (C + (ω * p).re)) else 0) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

lemma Dball_sym {C ρ : ℝ} (hC : 1 < C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Dball C (ρ : ℂ) + Dball C (ρ : ℂ) = ∫⁻ p : ℂ,
      if ‖p‖ < 1 then 𝒜              (2 * C / (C ^ 2 - ρ ^ 2 * p.re ^ 2)) else 0 := by
  nth_rewrite 2 [← Dball_neg]
  unfold Dball
  rw [← lintegral_add_left (Dball_meas C _)]
  congr 1
  ext p
  by_cases h : ‖p‖ < 1
  · rw [if_pos h, if_pos h, if_pos h]
    have hre : |p.re| < 1 := lt_of_le_of_lt (𝓦                      p) h
    have hb : |ρ * p.re| < 1 := by
      rw [abs_mul, abs_of_nonneg hρ0]
      nlinarith [abs_nonneg p.re]
    have h1 : 0 < C + ρ * p.re := by linarith [neg_abs_le (ρ * p.re)]
    have h2 : 0 < C - ρ * p.re := by linarith [le_abs_self (ρ * p.re)]
    have e1 : ((ρ : ℂ) * p).re = ρ * p.re := by simp
    have e2 : (-(ρ : ℂ) * p).re = -(ρ * p.re) := by simp
    rw [e1, e2, ← 𝓌                  (by positivity) (by positivity)]
    congr 1
    have hpos : 0 < C ^ 2 - ρ ^ 2 * p.re ^ 2 := by
      have : C ^ 2 - ρ ^ 2 * p.re ^ 2 = (C + ρ * p.re) * (C - ρ * p.re) := by ring
      rw [this]; exact mul_pos h1 h2
    have h2' : 0 < C + -(ρ * p.re) := by linarith
    rw [div_add_div _ _ h1.ne' h2'.ne', div_eq_div_iff (mul_pos h1 h2').ne' hpos.ne']
    ring
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

lemma Dball_mono_real {C ρ ρ' : ℝ} (hC : 1 < C) (hρ0 : 0 ≤ ρ) (h : ρ ≤ ρ') (h1 : ρ' ≤ 1) :
    Dball C (ρ : ℂ) ≤ Dball C (ρ' : ℂ) := by
  have key : Dball C (ρ : ℂ) + Dball C (ρ : ℂ) ≤ Dball C (ρ' : ℂ) + Dball C (ρ' : ℂ) := by
    rw [Dball_sym hC hρ0 (h.trans h1), Dball_sym hC (hρ0.trans h) h1]
    apply lintegral_mono
    intro p
    dsimp only
    by_cases hp : ‖p‖ < 1
    · rw [if_pos hp, if_pos hp]
      apply 𝒸                       
      have hre : |p.re| < 1 := lt_of_le_of_lt (𝓦                      p) hp
      have hx2 : p.re ^ 2 < 1 := by
        have := sq_abs p.re; nlinarith [abs_nonneg p.re]
      have hρ2 : ρ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ hρ0 h 2
      have hρ'2 : ρ' ^ 2 ≤ 1 := by nlinarith
      have hpos : 0 < C ^ 2 - ρ' ^ 2 * p.re ^ 2 := by
        nlinarith [sq_nonneg p.re, mul_le_mul hρ'2 hx2.le (sq_nonneg _) zero_le_one]
      apply div_le_div_of_nonneg_left (by linarith) hpos
      nlinarith [mul_le_mul_of_nonneg_right hρ2 (sq_nonneg p.re)]
    · rw [if_neg hp, if_neg hp]
  have h2 : (2 : ℝ≥0∞) * Dball C (ρ : ℂ) ≤ 2 * Dball C (ρ' : ℂ) := by
    rw [two_mul, two_mul]; exact key
  exact (𝓶                            two_ne_zero 𝕓                   ).mp h2

lemma Dball_mono {C : ℝ} (hC : 1 < C) {ω ω' : ℂ} (h : ‖ω‖ ≤ ‖ω'‖) (h1 : ‖ω'‖ ≤ 1) :
    Dball C ω ≤ Dball C ω' := by
  rw [Dball_norm C ω, Dball_norm C ω']
  exact Dball_mono_real hC (norm_nonneg _) h h1

lemma LHSv_formula {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    𝒜              Real.pi * LHSv C a b = 2 * ∫⁻ s in Ioo 0 1,
      𝒜              (𝒩         (1 - s ^ 2)) * Dball C ⟨a, b * 𝒩         (1 - s ^ 2)⟩ := by
  rw [LHSv_eq, mul_left_comm, LHSx_eq hC hab, Qxy_eq]
  simp_rw [Dk_eq]

lemma normsq_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [𝒿              , 𝕝                ]; ring

theorem main_comparison {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 = 1) :
    LHSv C 0 1 ≤ LHSv C a b := by
  have h1 := LHSv_formula hC (a := 0) (b := 1) (by norm_num)
  have h2 := LHSv_formula hC hab.le
  have hle : 𝒜              Real.pi * LHSv C 0 1 ≤ 𝒜              Real.pi * LHSv C a b := by
    rw [h1, h2]
    refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo (fun s hs => ?_))
    refine mul_le_mul' le_rfl ?_
    apply Dball_mono hC
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := 𝓆            hs2
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), normsq_mk, normsq_mk]
      rw [mul_pow, hsq]
      nlinarith [sq_nonneg a, sq_nonneg s, mul_le_mul_of_nonneg_right hb2 (sq_nonneg s)]
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := 𝓆            hs2
      rw [← sq_le_one_iff₀ (norm_nonneg _), normsq_mk, mul_pow, hsq]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg s, mul_nonneg (sq_nonneg b) (sq_nonneg s)]
  exact (𝓶                            (by simp [𝒾          ]) 𝒬                    ).mp hle

end Erdos114H3A

namespace Erdos114H2Proof

open MeasureTheory Set
open scoped ENNReal

def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    𝒜              (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, 𝒜              (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

private lemma gEll_eq {t u v η σ : ℝ} (ht : 0 < t) (hη : η * (1 + t) = t - 1) (_hσ0 : 0 ≤ σ)
    (hσ : σ ^ 2 * (1 + t) ^ 2 = 4 * t) :
    gEll t u v = 2 * t / (1 + t) *
      (𝒢        v ^ 2 * Erdos114H3A.Lam (𝒦         u + η * 𝒞        v)
        (σ ^ 2 * 𝒢        v ^ 2)) := by
  have hsq : (((1 + t) * 𝒦         u + (t - 1) * 𝒞        v) / 2) ^ 2 -
      ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = t * 𝒢        v ^ 2 :=
    elliptic_sq_diff t u v
  have hX0 : 0 ≤ ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ := norm_nonneg _
  have hdef : gEll t u v = ((1 + t) * 𝒦         u + (t - 1) * 𝒞        v) / 2 -
      ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ := rfl
  rw [hdef]
  set X := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ with hX
  set d := 𝒦         u + η * 𝒞        v with hd
  have hL : ((1 + t) * 𝒦         u + (t - 1) * 𝒞        v) / 2 = (1 + t) / 2 * d := by
    rw [hd, ← hη]; ring
  rw [hL] at hsq ⊢
  have ht' : t = ((1 + t) / 2) ^ 2 * σ ^ 2 := by nlinarith [hσ]
  have hQ : X ^ 2 = ((1 + t) / 2) ^ 2 * (d ^ 2 - σ ^ 2 * 𝒢        v ^ 2) := by
    linear_combination (-1 : ℝ) * hsq - 𝒢        v ^ 2 * ht'
  have h1t : 0 < (1 + t) / 2 := by linarith
  have hQ0 : 0 ≤ d ^ 2 - σ ^ 2 * 𝒢        v ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have : ((1 + t) / 2) ^ 2 * (d ^ 2 - σ ^ 2 * 𝒢        v ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith [sq_nonneg X]
  have hXe : X = (1 + t) / 2 * 𝒩         (d ^ 2 - σ ^ 2 * 𝒢        v ^ 2) := by
    rw [← 𝓑            hX0, hQ, 𝔹             (by positivity), 𝓑            h1t.le]
  have hη1 : η < 1 := by nlinarith
  have hη2 : -1 < η := by nlinarith
  have hd0 : 0 < d := by
    have hc1 := 𝖟               v
    have hc2 := 𝖐                   v
    have hch := 𝓧                u
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hη1.le),
      mul_nonneg (neg_le_iff_add_nonneg.1 hc2) (neg_lt_iff_pos_add.1 hη2).le]
  rw [hXe]
  unfold Erdos114H3A.Lam
  set q := 𝒩         (d ^ 2 - σ ^ 2 * 𝒢        v ^ 2) with hqdef
  have hq0 : 0 ≤ q := 𝓂                _
  have hq2 : q ^ 2 = d ^ 2 - σ ^ 2 * 𝒢        v ^ 2 := 𝓆            hQ0
  have hD : 0 < d + q := by linarith
  have hrhs : 2 * t / (1 + t) * (𝒢        v ^ 2 * (1 / (d + q))) =
      (2 * t * 𝒢        v ^ 2) / ((1 + t) * (d + q)) := by
    field_simp
  rw [hrhs, eq_div_iff (mul_pos (by linarith) hD).ne']
  linear_combination (-(1 + t) ^ 2 / 2) * hq2 + (𝒢        v ^ 2 / 2) * hσ

private lemma inner_gEll_eq {t u η σ : ℝ} (ht : 0 < t) (hη : η * (1 + t) = t - 1)
    (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 * (1 + t) ^ 2 = 4 * t) :
    ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), 𝒜              (gEll t u v) =
      𝒜              (2 * t / (1 + t)) * Erdos114H3A.LHSv (𝒦         u) η σ := by
  unfold Erdos114H3A.LHSv
  rw [← lintegral_const_mul' _ _ 𝒬                    ]
  refine lintegral_congr (fun v => ?_)
  rw [gEll_eq ht hη hσ0 hσ, 𝒥                  (by positivity)]

private lemma inner_compare {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    𝒜              (2 * t / (1 + t)) *
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), 𝒜              (gEll 1 u v) ≤
      ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), 𝒜              (gEll t u v) := by
  have hcosh : 1 < 𝒦         u := by
    have h1 := 𝓧                u
    have hsh : 0 < 𝓈         u := 𝔰.mpr                 hu
    nlinarith [𝓥                        u, hsh]
  have h1 := inner_gEll_eq (t := 1) (u := u) (η := 0) (σ := 1) one_pos (by norm_num)
    zero_le_one (by norm_num)
  have hst : 0 ≤ 𝒩         t := 𝓂                t
  have hst2 : 𝒩         t ^ 2 = t := 𝓆            ht.le
  have h1t : 0 < 1 + t := by linarith
  have h2 := inner_gEll_eq (t := t) (u := u) (η := (t - 1) / (1 + t))
    (σ := 2 * 𝒩         t / (1 + t)) ht (by field_simp) (by positivity)
    (by rw [div_pow, mul_pow, hst2]; field_simp; ring)
  rw [h1, h2]
  norm_num
  refine mul_le_mul' le_rfl (Erdos114H3A.main_comparison hcosh ?_)
  rw [div_pow, div_pow, mul_pow, hst2]
  field_simp
  ring

private lemma E2_sharp {t : ℝ} (ht : 0 < t) :
    𝒜              (913 / 500 * (t / (1 + t))) ≤ E2 t 0 1 := by
  refine le_trans ?_ (E2_ge_elliptic ht.le)
  have h1t : 0 < 1 + t := by linarith
  calc 𝒜              (913 / 500 * (t / (1 + t)))
      = 𝒜              (2 * t / (1 + t)) * 𝒜              (913 / 1000) := by
        rw [← 𝒥                  (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ 𝒜              (2 * t / (1 + t)) * ((𝒜              Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (gEll 1 u v)) := mul_le_mul' le_rfl elliptic_one_ge
    _ = (𝒜              Real.pi)⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ),
          𝒜              (2 * t / (1 + t)) *
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), 𝒜              (gEll 1 u v) := by
        rw [lintegral_const_mul' _ _ 𝒬                    ]
        ring
    _ ≤ (𝒜              Real.pi)⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ),
          ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), 𝒜              (gEll t u v) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_))
        exact inner_compare ht hu

theorem pair_bound : PairBound := by
  intro α β hα hβ p q
  rcases hα.eq_or_lt with h0 | hαpos
  · subst h0; simp
  rcases hβ.eq_or_lt with h0 | hβpos
  · subst h0; simp
  set t := β / α with htdef
  have ht : 0 < t := div_pos hβpos hαpos
  have hpt : ∀ z : ℂ, 𝒜              (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
      ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖) =
      𝒜              α * 𝒜              (f2 t p q z) := by
    intro z
    rw [← 𝒥                  hαpos.le]
    congr 1
    unfold f2
    have hc : (α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹ =
        (α : ℂ) * (1 / (z - p) + (t : ℂ) * (1 / (z - q))) := by
      have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hαpos.ne'
      have hab : (α : ℂ) * ((β : ℂ) / (α : ℂ)) = β := by field_simp
      rw [htdef]
      push_cast
      linear_combination (-(1 / (z - q))) * hab
    rw [hc, norm_mul, 𝒴                , 𝒱                   hαpos.le, one_div, one_div]
    rw [htdef]
    field_simp
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ 𝒬                    ]
  have hE : ∫⁻ z, 𝒜              (f2 t p q z) = 𝒜              Real.pi * E2 t p q := by
    unfold E2
    rw [← mul_assoc, 𝕔                      (by simp [𝒾          ]) 𝒬                    ,
      one_mul]
  rw [hE, E2_scale ht.le]
  calc 𝒜              (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖)
      = 𝒜              α * (𝒜              Real.pi * (𝒜              ‖q - p‖ *
          𝒜              (913 / 500 * (t / (1 + t))))) := by
        rw [← 𝒥                  (norm_nonneg _), ← 𝒥                  𝒾.le          ,
          ← 𝒥                  hαpos.le]
        congr 1
        rw [norm_sub_rev q p, htdef]
        field_simp
    _ ≤ 𝒜              α * (𝒜              Real.pi * (𝒜              ‖q - p‖ * E2 t 0 1)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (E2_sharp ht)))

end Erdos114H2Proof


namespace Erdos114H3B
open MeasureTheory
open scoped ENNReal

def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    𝒜              (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, 𝒜              (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

def CentralAbs : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    𝒜              (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, 𝒜              ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)

noncomputable section

/-! Real algebra for the three point base case. -/

lemma tangent (x t P : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : t ≤ x ^ 2 * P) :
    (3 * (433 / 500) / 2) * t - ((433 / 500) ^ 3 / 2) * P ≤ t * x := by
  rcases le_total x (3 * (433 / 500) / 2) with hc | hc
  · have h1 : x ^ 2 * P * (x - 3 * (433 / 500) / 2) ≤ t * (x - 3 * (433 / 500) / 2) :=
      mul_le_mul_of_nonpos_right h (by linarith)
    have h2 : 0 ≤ P * ((x - 433 / 500) ^ 2 * (x + (433 / 500) / 2)) :=
      mul_nonneg hP (mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith [h1, h2]
  · nlinarith [mul_le_mul_of_nonneg_left hc ht]

lemma tri_le (ri aj ak p q R : ℝ) (_hri : 0 ≤ ri) (haj : 0 ≤ aj) (hak : 0 ≤ ak)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hR' : R ≤ p * q)
    (hc : ri ^ 2 = (aj * p) ^ 2 + (ak * q) ^ 2 + 2 * aj * ak * R) :
    ri ≤ aj * p + ak * q := by
  have hX : 0 ≤ aj * p + ak * q := add_nonneg (mul_nonneg haj hp) (mul_nonneg hak hq)
  have h : ri ^ 2 ≤ (aj * p + ak * q) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hR' (mul_nonneg haj hak)]
  nlinarith [h, _hri, hX]

def pt (T p q D : ℝ) : ℝ := 2 * (T / (2 * p) * (T / (2 * q)) / (T / (2 * p) + T / (2 * q))) * D

lemma pt_nonneg (T p q D : ℝ) (hT : 0 ≤ T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D) :
    0 ≤ pt T p q D := by
  unfold pt
  have h1 : 0 ≤ T / (2 * p) := div_nonneg hT (by linarith)
  have h2 : 0 ≤ T / (2 * q) := div_nonneg hT (by linarith)
  exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg h1 h2) (add_nonneg h1 h2))) hD

lemma pair_real (S ri aj ak p q D R : ℝ) (hS : 0 < S) (hri : 0 ≤ ri) (haj : 0 ≤ aj)
    (hak : 0 ≤ ak) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hDsq : D ^ 2 = p ^ 2 + q ^ 2 - 2 * R) (hR : -(p * q) ≤ R) (hR' : R ≤ p * q)
    (hc : ri ^ 2 = (aj * p) ^ 2 + (ak * q) ^ 2 + 2 * aj * ak * R)
    (hSdef : S = ri + aj * p + ak * q) :
    (3 * (433 / 500) / 2) * (aj * p + ak * q - ri)
      - ((433 / 500) ^ 3 / 2) * (4 * (aj * p) * (ak * q)) / S
      ≤ pt (aj * p + ak * q - ri) p q D := by
  have hT0 : 0 ≤ aj * p + ak * q - ri := by
    have := tri_le ri aj ak p q R hri haj hak hp hq hR' hc
    linarith
  have hQ : 0 ≤ ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (aj * p) * (ak * q)) / S :=
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg haj hp)) (mul_nonneg hak hq))) hS.le
  rcases hT0.eq_or_lt with h0 | hpos
  · have hz : pt (aj * p + ak * q - ri) p q D = 0 := by rw [← h0]; simp [pt]
    rw [hz, ← h0]
    linarith
  · have hlow : (aj * p - ak * q) ^ 2 ≤ ri ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hR (mul_nonneg haj hak)]
    have h1 : ak * q - aj * p ≤ ri := by nlinarith [hlow, hri]
    have h2 : aj * p - ak * q ≤ ri := by nlinarith [hlow, hri]
    have hrj : 0 < aj * p := by linarith
    have hrk : 0 < ak * q := by linarith
    have hp0 : 0 < p := by
      rcases hp.eq_or_lt with h | h
      · rw [← h] at hrj; simp at hrj
      · exact h
    have hq0 : 0 < q := by
      rcases hq.eq_or_lt with h | h
      · rw [← h] at hrk; simp at hrk
      · exact h
    have hpq : 0 < p + q := by linarith
    have hTne : aj * p + ak * q - ri ≠ 0 := hpos.ne'
    have hpne : p ≠ 0 := hp0.ne'
    have hqne : q ≠ 0 := hq0.ne'
    have hpqne : p + q ≠ 0 := hpq.ne'
    have hx : pt (aj * p + ak * q - ri) p q D = (aj * p + ak * q - ri) * (D / (p + q)) := by
      unfold pt
      field_simp
      ring
    rw [hx]
    subst hSdef
    have e : D ^ 2 * (4 * (aj * p) * (ak * q))
        - (aj * p + ak * q - ri) * (ri + aj * p + ak * q) * (p + q) ^ 2
        = 2 * aj * ak * (p - q) ^ 2 * (p * q + R) := by
      linear_combination (4 * aj * ak * p * q) * hDsq + (p + q) ^ 2 * hc
    have e2 : 0 ≤ 2 * aj * ak * (p - q) ^ 2 * (p * q + R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) haj) hak) (sq_nonneg _))
        (by linarith)
    have hxn : 0 ≤ D / (p + q) := div_nonneg hD hpq.le
    have hyp : (aj * p + ak * q - ri) * (ri + aj * p + ak * q)
        ≤ (D / (p + q)) ^ 2 * (4 * (aj * p) * (ak * q)) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have ht := tangent (D / (p + q)) ((aj * p + ak * q - ri) * (ri + aj * p + ak * q))
      (4 * (aj * p) * (ak * q)) hxn (mul_nonneg hT0 hS.le)
      (by positivity) hyp
    have hdiv : (3 * (433 / 500) / 2 * (aj * p + ak * q - ri)
        - (aj * p + ak * q - ri) * (D / (p + q))) * (ri + aj * p + ak * q)
        ≤ (433 / 500) ^ 3 / 2 * (4 * (aj * p) * (ak * q)) := by
      linarith
    have := (le_div_iff₀ hS).mpr hdiv
    linarith

lemma three_real (a1 a2 a3 p1 p2 p3 D12 D13 D23 R12 R13 R23 : ℝ)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hd12 : 0 ≤ D12) (hd13 : 0 ≤ D13) (hd23 : 0 ≤ D23)
    (hD12 : D12 ^ 2 = p1 ^ 2 + p2 ^ 2 - 2 * R12)
    (hD13 : D13 ^ 2 = p1 ^ 2 + p3 ^ 2 - 2 * R13)
    (hD23 : D23 ^ 2 = p2 ^ 2 + p3 ^ 2 - 2 * R23)
    (hR12 : -(p1 * p2) ≤ R12) (hR12' : R12 ≤ p1 * p2)
    (hR13 : -(p1 * p3) ≤ R13) (hR13' : R13 ≤ p1 * p3)
    (hR23 : -(p2 * p3) ≤ R23) (hR23' : R23 ≤ p2 * p3)
    (hc3 : (a3 * p3) ^ 2 = (a1 * p1) ^ 2 + (a2 * p2) ^ 2 + 2 * a1 * a2 * R12)
    (hc2 : (a2 * p2) ^ 2 = (a1 * p1) ^ 2 + (a3 * p3) ^ 2 + 2 * a1 * a3 * R13)
    (hc1 : (a1 * p1) ^ 2 = (a2 * p2) ^ 2 + (a3 * p3) ^ 2 + 2 * a2 * a3 * R23) :
    (433 / 500) * (a1 * p1 + a2 * p2 + a3 * p3) ≤
      pt (a1 * p1 + a2 * p2 - a3 * p3) p1 p2 D12
      + pt (a1 * p1 + a3 * p3 - a2 * p2) p1 p3 D13
      + pt (a2 * p2 + a3 * p3 - a1 * p1) p2 p3 D23 := by
  have r1 : 0 ≤ a1 * p1 := mul_nonneg h1 hp1
  have r2 : 0 ≤ a2 * p2 := mul_nonneg h2 hp2
  have r3 : 0 ≤ a3 * p3 := mul_nonneg h3 hp3
  have t3 := tri_le (a3 * p3) a1 a2 p1 p2 R12 r3 h1 h2 hp1 hp2 hR12' hc3
  have t2 := tri_le (a2 * p2) a1 a3 p1 p3 R13 r2 h1 h3 hp1 hp3 hR13' hc2
  have t1 := tri_le (a1 * p1) a2 a3 p2 p3 R23 r1 h2 h3 hp2 hp3 hR23' hc1
  have n3 := pt_nonneg (a1 * p1 + a2 * p2 - a3 * p3) p1 p2 D12 (by linarith) hp1 hp2 hd12
  have n2 := pt_nonneg (a1 * p1 + a3 * p3 - a2 * p2) p1 p3 D13 (by linarith) hp1 hp3 hd13
  have n1 := pt_nonneg (a2 * p2 + a3 * p3 - a1 * p1) p2 p3 D23 (by linarith) hp2 hp3 hd23
  rcases (add_nonneg (add_nonneg r1 r2) r3).eq_or_lt with hS | hS
  · rw [← hS]; linarith
  · have P3 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a3 * p3) a1 a2 p1 p2 D12 R12 hS r3
      h1 h2 hp1 hp2 hd12 hD12 hR12 hR12' hc3 (by ring)
    have P2 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a2 * p2) a1 a3 p1 p3 D13 R13 hS r2
      h1 h3 hp1 hp3 hd13 hD13 hR13 hR13' hc2 (by ring)
    have P1 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a1 * p1) a2 a3 p2 p3 D23 R23 hS r1
      h2 h3 hp2 hp3 hd23 hD23 hR23 hR23' hc1 (by ring)
    have hσ : ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a1 * p1) * (a2 * p2)) / (a1 * p1 + a2 * p2 + a3 * p3)
        + ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a1 * p1) * (a3 * p3)) / (a1 * p1 + a2 * p2 + a3 * p3)
        + ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a2 * p2) * (a3 * p3)) / (a1 * p1 + a2 * p2 + a3 * p3)
        ≤ (433 / 500) / 2 * (a1 * p1 + a2 * p2 + a3 * p3) := by
      rw [← add_div, ← add_div, div_le_iff₀ hS]
      nlinarith [sq_nonneg (a1 * p1 - a2 * p2), sq_nonneg (a1 * p1 - a3 * p3),
        sq_nonneg (a2 * p2 - a3 * p3), mul_nonneg r1 r2, mul_nonneg r1 r3, mul_nonneg r2 r3]
    linarith

/-! Complex facts. -/

lemma cos_rule (u v w : ℂ) (h : u + v + w = 0) :
    𝓺              w = 𝓺              u + 𝓺              v + 2 * (u * (starRingEnd ℂ) v).re := by
  have hw : w = -(u + v) := by linear_combination h
  rw [hw, 𝕜                 , 𝕞                 ]

lemma scaled_re (a b : ℝ) (z1 z2 : ℂ) :
    ((a : ℂ) * z1 * (starRingEnd ℂ) ((b : ℂ) * z2)).re = a * b * (z1 * (starRingEnd ℂ) z2).re := by
  rw [map_mul, 𝕧                  ]
  rw [show (a : ℂ) * z1 * ((b : ℂ) * (starRingEnd ℂ) z2)
      = ((a * b : ℝ) : ℂ) * (z1 * (starRingEnd ℂ) z2) by push_cast; ring, 𝕖                    ]

lemma cos_real (a1 a2 a3 : ℝ) (z1 z2 z3 : ℂ)
    (h : (a1 : ℂ) * z1 + (a2 : ℂ) * z2 + (a3 : ℂ) * z3 = 0) :
    (a3 * ‖z3‖) ^ 2 = (a1 * ‖z1‖) ^ 2 + (a2 * ‖z2‖) ^ 2
      + 2 * a1 * a2 * (z1 * (starRingEnd ℂ) z2).re := by
  have := cos_rule _ _ _ h
  rw [scaled_re, 𝓭                 , 𝓭                 , 𝓭                 ,
    𝓪                    , 𝓪                    , 𝓪                    ,
    𝒶                        , 𝒶                        , 𝒶                        ] at this
  linear_combination this

lemma re_bound (z1 z2 : ℂ) :
    -(‖z1‖ * ‖z2‖) ≤ (z1 * (starRingEnd ℂ) z2).re ∧ (z1 * (starRingEnd ℂ) z2).re ≤ ‖z1‖ * ‖z2‖ := by
  have h := 𝓦                      (z1 * (starRingEnd ℂ) z2)
  rw [norm_mul, 𝔩                ] at h
  exact abs_le.mp h

lemma dist_sq (z1 z2 : ℂ) :
    ‖z1 - z2‖ ^ 2 = ‖z1‖ ^ 2 + ‖z2‖ ^ 2 - 2 * (z1 * (starRingEnd ℂ) z2).re := by
  rw [← 𝒶                        , ← 𝒶                        , ← 𝒶                        ]
  exact 𝕛                  z1 z2

/-! Weighted energy. -/

def linR {m : ℕ} (w f : Fin m → ℝ) : ℝ := ∑ j, w j * f j

def linC {m : ℕ} (w : Fin m → ℝ) (g : Fin m → ℂ) : ℂ := ∑ j, (w j : ℂ) * g j

def Fw {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  linR w (fun j => ‖(z - ξ j)⁻¹‖) - ‖linC w (fun j => (z - ξ j)⁻¹)‖

def Ww {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, 𝒜              (Fw ξ w z)

def Kc : ℝ := Real.pi * (913 / 1000) * (433 / 500)

def Claim {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : Prop :=
  𝒜              (Kc * linR w (fun j => ‖ξ j‖)) ≤ Ww ξ w

def supp {m : ℕ} (w : Fin m → ℝ) : Finset (Fin m) := 𝔓.filter           (fun j => w j ≠ 0)

variable {m : ℕ}

lemma mem_supp {w : Fin m → ℝ} {j : Fin m} : j ∈ supp w ↔ w j ≠ 0 := by
  simp [supp]

lemma linR_comb (a b f : Fin m → ℝ) (l μ : ℝ) :
    linR (fun j => l * a j + μ * b j) f = l * linR a f + μ * linR b f := by
  simp only [linR, 𝒻             , ← 𝒲                     ]
  exact 𝒯                rfl fun j _ => by ring

lemma linC_comb (a b : Fin m → ℝ) (g : Fin m → ℂ) (l μ : ℝ) :
    linC (fun j => l * a j + μ * b j) g = (l : ℂ) * linC a g + (μ : ℂ) * linC b g := by
  simp only [linC, 𝒻             , ← 𝒲                     ]
  exact 𝒯                rfl fun j _ => by push_cast; ring

lemma linR_add (a b f : Fin m → ℝ) : linR (a + b) f = linR a f + linR b f := by
  simp only [linR, Pi.add_apply, add_mul, 𝒲                     ]

lemma linC_add (a b : Fin m → ℝ) (g : Fin m → ℂ) : linC (a + b) g = linC a g + linC b g := by
  simp only [linC, Pi.add_apply, 𝕙                 , add_mul, 𝒲                     ]

lemma linR_single (j : Fin m) (α : ℝ) (f : Fin m → ℝ) : linR (Pi.single j α) f = α * f j := by
  unfold linR
  rw [𝔗                    j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (𝓩               j) h

lemma linC_single (j : Fin m) (α : ℝ) (g : Fin m → ℂ) : linC (Pi.single j α) g = α * g j := by
  unfold linC
  rw [𝔗                    j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (𝓩               j) h

lemma linC_eq {w w' c : Fin m → ℝ} {ε : ℝ} (h : ∀ j, w' j = w j + ε * c j) (g : Fin m → ℂ) :
    linC w' g = linC w g + (ε : ℂ) * linC c g := by
  simp only [linC, 𝒻             , ← 𝒲                     ]
  exact 𝒯                rfl fun j _ => by rw [h j]; push_cast; ring

lemma linR_nonneg {w f : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, 0 ≤ f j) : 0 ≤ linR w f :=
  𝔭                 fun j _ => mul_nonneg (hw j) (hf j)

lemma norm_linC_le {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (g : Fin m → ℂ) :
    ‖linC w g‖ ≤ linR w (fun j => ‖g j‖) := by
  unfold linC linR
  refine (norm_sum_le _ _).trans (le_of_eq (𝒯                rfl fun j _ => ?_))
  rw [norm_mul, 𝒴                , 𝒱                   (hw j)]

lemma Fw_nonneg (ξ : Fin m → ℂ) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (z : ℂ) :
    0 ≤ Fw ξ w z :=
  sub_nonneg.2 (norm_linC_le hw _)

lemma Fw_concave (ξ : Fin m → ℂ) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) (a b : Fin m → ℝ) (z : ℂ) :
    l * Fw ξ a z + μ * Fw ξ b z ≤ Fw ξ (fun j => l * a j + μ * b j) z := by
  unfold Fw
  rw [linR_comb, linC_comb]
  have h1 : ‖(l : ℂ) * linC a (fun j => (z - ξ j)⁻¹) + (μ : ℂ) * linC b (fun j => (z - ξ j)⁻¹)‖
      ≤ l * ‖linC a (fun j => (z - ξ j)⁻¹)‖ + μ * ‖linC b (fun j => (z - ξ j)⁻¹)‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, 𝒴                , 𝒴                , 𝒱                   hl,
      𝒱                   hμ]
  linarith

lemma Ww_concave (ξ : Fin m → ℂ) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) {a b w : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, w j = l * a j + μ * b j) :
    𝒜              l * Ww ξ a + 𝒜              μ * Ww ξ b ≤ Ww ξ w := by
  have hw' : w = fun j => l * a j + μ * b j := funext hw
  subst hw'
  unfold Ww
  calc 𝒜              l * (∫⁻ z, 𝒜              (Fw ξ a z))
        + 𝒜              μ * (∫⁻ z, 𝒜              (Fw ξ b z))
      ≤ (∫⁻ z, 𝒜              l * 𝒜              (Fw ξ a z))
        + ∫⁻ z, 𝒜              μ * 𝒜              (Fw ξ b z) :=
        add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _)
    _ ≤ ∫⁻ z, (𝒜              l * 𝒜              (Fw ξ a z)
        + 𝒜              μ * 𝒜              (Fw ξ b z)) := le_lintegral_add _ _
    _ ≤ _ := by
      refine lintegral_mono fun z => ?_
      rw [← 𝒥                  hl, ← 𝒥                  hμ,
        ← 𝓌                  (mul_nonneg hl (Fw_nonneg ξ ha z)) (mul_nonneg hμ (Fw_nonneg ξ hb z))]
      exact 𝒸                        (Fw_concave ξ hl hμ a b z)

lemma Ww_superadd (ξ : Fin m → ℂ) {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    Ww ξ a + Ww ξ b ≤ Ww ξ (a + b) := by
  have h := Ww_concave ξ zero_le_one zero_le_one ha hb (w := a + b)
    (fun j => by simp)
  simpa using h

lemma nn_add {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) : ∀ j, 0 ≤ (a + b) j :=
  fun j => by simp only [Pi.add_apply]; exact add_nonneg (ha j) (hb j)

lemma single_nn (i : Fin m) {α : ℝ} (h : 0 ≤ α) : ∀ j, 0 ≤ (Pi.single i α : Fin m → ℝ) j := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]

lemma Ww_pair (ξ : Fin m → ℂ) (j k : Fin m) (α β : ℝ) :
    Ww ξ (Pi.single j α + Pi.single k β) = ∫⁻ z : ℂ, 𝒜              (α * ‖(z - ξ j)⁻¹‖
      + β * ‖(z - ξ k)⁻¹‖ - ‖(α : ℂ) * (z - ξ j)⁻¹ + (β : ℂ) * (z - ξ k)⁻¹‖) := by
  unfold Ww Fw
  simp only [linR_add, linC_add, linR_single, linC_single]

lemma pairle (hp : PairBound) (ξ : Fin m → ℂ) (j k : Fin m) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    𝒜              (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖ξ j - ξ k‖)
      ≤ Ww ξ (Pi.single j α + Pi.single k β) :=
  (hp α β hα hβ (ξ j) (ξ k)).trans (Ww_pair ξ j k α β).ge

lemma X_nonneg (D : ℝ) (hD : 0 ≤ D) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ Real.pi * (913 / 500) * (α * β / (α + β)) * D :=
  mul_nonneg (mul_nonneg (by positivity) (div_nonneg (mul_nonneg hα hβ) (add_nonneg hα hβ))) hD

lemma three_measure (hp : PairBound) (ξ : Fin m → ℂ) (i1 i2 i3 : Fin m) (a1 a2 a3 : ℝ)
    (α12 β12 α13 β13 α23 β23 : ℝ) (h12 : 0 ≤ α12) (k12 : 0 ≤ β12) (h13 : 0 ≤ α13)
    (k13 : 0 ≤ β13) (h23 : 0 ≤ α23) (k23 : 0 ≤ β23)
    (hm1 : α12 + α13 ≤ a1) (hm2 : β12 + α23 ≤ a2) (hm3 : β13 + β23 ≤ a3) :
    𝒜              (Real.pi * (913 / 500) * (α12 * β12 / (α12 + β12)) * ‖ξ i1 - ξ i2‖
      + Real.pi * (913 / 500) * (α13 * β13 / (α13 + β13)) * ‖ξ i1 - ξ i3‖
      + Real.pi * (913 / 500) * (α23 * β23 / (α23 + β23)) * ‖ξ i2 - ξ i3‖)
      ≤ Ww ξ (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3) := by
  have hw : (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3 : Fin m → ℝ) =
      (((Pi.single i1 α12 + Pi.single i2 β12) + (Pi.single i1 α13 + Pi.single i3 β13))
        + (Pi.single i2 α23 + Pi.single i3 β23))
      + (Pi.single i1 (a1 - (α12 + α13)) + Pi.single i2 (a2 - (β12 + α23))
        + Pi.single i3 (a3 - (β13 + β23))) := by
    simp only [Pi.single_sub, Pi.single_add]
    abel
  rw [hw, 𝓌                  (add_nonneg (X_nonneg _ (norm_nonneg _) h12 k12)
      (X_nonneg _ (norm_nonneg _) h13 k13)) (X_nonneg _ (norm_nonneg _) h23 k23),
    𝓌                  (X_nonneg _ (norm_nonneg _) h12 k12) (X_nonneg _ (norm_nonneg _) h13 k13)]
  have n12 := nn_add (single_nn (m := m) i1 h12) (single_nn i2 k12)
  have n13 := nn_add (single_nn (m := m) i1 h13) (single_nn i3 k13)
  have n23 := nn_add (single_nn (m := m) i2 h23) (single_nn i3 k23)
  have nd := nn_add (nn_add (single_nn (m := m) i1 (show 0 ≤ a1 - (α12 + α13) by linarith))
    (single_nn i2 (show 0 ≤ a2 - (β12 + α23) by linarith)))
    (single_nn i3 (show 0 ≤ a3 - (β13 + β23) by linarith))
  refine le_trans ?_ (Ww_superadd ξ (nn_add (nn_add n12 n13) n23) nd)
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Ww_superadd ξ (nn_add n12 n13) n23)
  refine le_trans ?_ (add_le_add (Ww_superadd ξ n12 n13) le_rfl)
  exact add_le_add (add_le_add (pairle hp ξ i1 i2 h12 k12) (pairle hp ξ i1 i3 h13 k13))
    (pairle hp ξ i2 i3 h23 k23)

lemma mass_le (a p T T' : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (h : T + T' = 2 * a * p) :
    T / (2 * p) + T' / (2 * p) ≤ a := by
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0]; simp [ha]
  · rw [← add_div, div_le_iff₀ (by positivity)]
    linarith

lemma three_claim (hp : PairBound) (ξ : Fin m → ℂ) (i1 i2 i3 : Fin m) (a1 a2 a3 : ℝ)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hm : (a1 : ℂ) * ξ i1 + (a2 : ℂ) * ξ i2 + (a3 : ℂ) * ξ i3 = 0) :
    𝒜              (Kc * (a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖))
      ≤ Ww ξ (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3) := by
  have hc3 := cos_real a1 a2 a3 (ξ i1) (ξ i2) (ξ i3) hm
  have hc2 := cos_real a1 a3 a2 (ξ i1) (ξ i3) (ξ i2) (by linear_combination hm)
  have hc1 := cos_real a2 a3 a1 (ξ i2) (ξ i3) (ξ i1) (by linear_combination hm)
  obtain ⟨hR12, hR12'⟩ := re_bound (ξ i1) (ξ i2)
  obtain ⟨hR13, hR13'⟩ := re_bound (ξ i1) (ξ i3)
  obtain ⟨hR23, hR23'⟩ := re_bound (ξ i2) (ξ i3)
  have hp1 := norm_nonneg (ξ i1)
  have hp2 := norm_nonneg (ξ i2)
  have hp3 := norm_nonneg (ξ i3)
  have r1 : 0 ≤ a1 * ‖ξ i1‖ := mul_nonneg h1 hp1
  have r2 : 0 ≤ a2 * ‖ξ i2‖ := mul_nonneg h2 hp2
  have r3 : 0 ≤ a3 * ‖ξ i3‖ := mul_nonneg h3 hp3
  have t3 := tri_le _ _ _ _ _ _ r3 h1 h2 hp1 hp2 hR12' hc3
  have t2 := tri_le _ _ _ _ _ _ r2 h1 h3 hp1 hp3 hR13' hc2
  have t1 := tri_le _ _ _ _ _ _ r1 h2 h3 hp2 hp3 hR23' hc1
  have hreal := three_real a1 a2 a3 ‖ξ i1‖ ‖ξ i2‖ ‖ξ i3‖ ‖ξ i1 - ξ i2‖ ‖ξ i1 - ξ i3‖
    ‖ξ i2 - ξ i3‖ _ _ _ h1 h2 h3 hp1 hp2 hp3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (dist_sq _ _) (dist_sq _ _) (dist_sq _ _) hR12 hR12' hR13 hR13' hR23 hR23' hc3 hc2 hc1
  have T3 : 0 ≤ a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖ := by linarith
  have T2 : 0 ≤ a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖ := by linarith
  have T1 : 0 ≤ a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖ := by linarith
  have key := three_measure hp ξ i1 i2 i3 a1 a2 a3
    ((a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖) / (2 * ‖ξ i1‖))
    ((a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖) / (2 * ‖ξ i2‖))
    ((a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖) / (2 * ‖ξ i1‖))
    ((a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖) / (2 * ‖ξ i3‖))
    ((a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖) / (2 * ‖ξ i2‖))
    ((a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖) / (2 * ‖ξ i3‖))
    (div_nonneg T3 (by linarith)) (div_nonneg T3 (by linarith))
    (div_nonneg T2 (by linarith)) (div_nonneg T2 (by linarith))
    (div_nonneg T1 (by linarith)) (div_nonneg T1 (by linarith))
    (mass_le _ _ _ _ h1 hp1 (by ring)) (mass_le _ _ _ _ h2 hp2 (by ring))
    (mass_le _ _ _ _ h3 hp3 (by ring))
  refine le_trans (𝒸                        ?_) key
  unfold pt at hreal
  have hpi : 0 ≤ Real.pi * (913 / 1000) := by positivity
  have := mul_le_mul_of_nonneg_left hreal hpi
  unfold Kc
  linarith

/-! Base case: support of size at most three. -/

lemma claim_of_rep (hp : PairBound) (ξ : Fin m → ℂ) (w : Fin m → ℝ) (x y z : Fin m)
    (b1 b2 b3 : ℝ) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (hrep : w = Pi.single x b1 + Pi.single y b2 + Pi.single z b3) (hm : linC w ξ = 0) :
    Claim ξ w := by
  subst hrep
  rw [linC_add, linC_add, linC_single, linC_single, linC_single] at hm
  unfold Claim
  simp only [linR_add, linR_single]
  exact three_claim hp ξ x y z b1 b2 b3 h1 h2 h3 hm

lemma base (hp : PairBound) (ξ : Fin m → ℂ) (w : Fin m → ℝ) (h3 : (supp w).card ≤ 3)
    (hw : ∀ j, 0 ≤ w j) (hm : linC w ξ = 0) : Claim ξ w := by
  rcases (by omega : (supp w).card = 0 ∨ (supp w).card = 1 ∨ (supp w).card = 2 ∨
      (supp w).card = 3) with h | h | h | h
  · have h0 := 𝔞.mp                   h
    have hz : ∀ j, w j = 0 := by
      intro j
      by_contra hj
      have := mem_supp.mpr hj
      rw [h0] at this
      simp at this
    have : linR w (fun j => ‖ξ j‖) = 0 := by simp [linR, hz]
    unfold Claim
    rw [this, mul_zero, 𝕎                  ]
    exact bot_le
  · obtain ⟨x, hx⟩ := 𝖁.mp                  h
    have hs : ∀ j, w j ≠ 0 → j = x := fun j hj => by
      have := mem_supp.mpr hj
      rw [hx] at this
      simpa using this
    refine claim_of_rep hp ξ w x x x (w x) 0 0 (hw x) le_rfl le_rfl ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hj : j = x
    · subst hj; simp
    · simp only [hj, if_false, add_zero]
      by_contra hne
      exact hj (hs j hne)
  · obtain ⟨x, y, hxy, hs0⟩ := 𝕿.mp                  h
    have hs : ∀ j, w j ≠ 0 → j = x ∨ j = y := fun j hj => by
      have := mem_supp.mpr hj
      rw [hs0] at this
      simpa using this
    refine claim_of_rep hp ξ w x y y (w x) (w y) 0 (hw x) (hw y) le_rfl ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjx : j = x
    · subst hjx; simp [hxy]
    · by_cases hjy : j = y
      · subst hjy; simp [hjx]
      · simp only [hjx, hjy, if_false, add_zero]
        by_contra hne
        rcases hs j hne with h' | h'
        · exact hjx h'
        · exact hjy h'
  · obtain ⟨x, y, z, hxy, hxz, hyz, hs0⟩ := 𝖀.mp                    h
    have hs : ∀ j, w j ≠ 0 → j = x ∨ j = y ∨ j = z := fun j hj => by
      have := mem_supp.mpr hj
      rw [hs0] at this
      simpa using this
    refine claim_of_rep hp ξ w x y z (w x) (w y) (w z) (hw x) (hw y) (hw z) ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjx : j = x
    · subst hjx; simp [hxy, hxz]
    · by_cases hjy : j = y
      · subst hjy; simp [hjx, hyz]
      · by_cases hjz : j = z
        · subst hjz; simp [hjx, hjy]
        · simp only [hjx, hjy, hjz, if_false, add_zero]
          by_contra hne
          rcases hs j hne with h' | h' | h'
          · exact hjx h'
          · exact hjy h'
          · exact hjz h'

/-! Reduction step. -/

lemma step (w c : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hsupp : ∀ j, w j = 0 → c j = 0)
    (hneg : ∃ j, c j < 0) :
    ∃ ε > 0, ∃ w' : Fin m → ℝ, (∀ j, w' j = w j + ε * c j) ∧ (∀ j, 0 ≤ w' j) ∧
      (supp w').card < (supp w).card := by
  have hN : (𝔓.filter           (fun j => c j < 0)).Nonempty := by
    obtain ⟨j, hj⟩ := hneg
    exact ⟨j, by simp [hj]⟩
  obtain ⟨j0, hj0N, hmin⟩ := 𝕺                       _ (fun j => w j / (-c j)) hN
  have hc0 : c j0 < 0 := by simpa using hj0N
  have hw0 : 0 < w j0 := lt_of_le_of_ne (hw j0) (fun h => by
    have := hsupp j0 h.symm
    linarith)
  have hεpos : 0 < w j0 / (-c j0) := div_pos hw0 (by linarith)
  refine ⟨w j0 / (-c j0), hεpos, fun j => w j + w j0 / (-c j0) * c j, fun j => rfl, ?_, ?_⟩
  · intro j
    by_cases hcj : c j < 0
    · have h1 := hmin j (by simp [hcj])
      have h' : w j0 / (-c j0) * (-c j) ≤ w j := (le_div_iff₀ (by linarith)).mp h1
      show 0 ≤ w j + w j0 / (-c j0) * c j
      linarith
    · push Not at hcj
      have := mul_nonneg hεpos.le hcj
      show 0 ≤ w j + w j0 / (-c j0) * c j
      linarith [hw j]
  · apply 𝕽                  
    rw [𝕷                           ]
    · refine ⟨j0, mem_supp.mpr hw0.ne', ?_⟩
      rw [mem_supp, not_not]
      have : w j0 / (-c j0) * c j0 = -w j0 := by
        rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hc0.ne)]
        ring
      show w j0 + w j0 / (-c j0) * c j0 = 0
      linarith
    · intro j hj
      rw [mem_supp] at hj ⊢
      intro h
      apply hj
      show w j + w j0 / (-c j0) * c j = 0
      rw [h, hsupp j h]
      ring

lemma reduce (ξ : Fin m → ℂ) (w c : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hm : linC w ξ = 0)
    (hsupp : ∀ j, w j = 0 → c j = 0) (hcm : linC c ξ = 0) (hneg : ∃ j, c j < 0)
    (hpos : ∃ j, 0 < c j)
    (ih : ∀ w' : Fin m → ℝ, (supp w').card < (supp w).card → (∀ j, 0 ≤ w' j) →
      linC w' ξ = 0 → Claim ξ w') : Claim ξ w := by
  obtain ⟨e1, he1, w1, hw1, hn1, hc1⟩ := step w c hw hsupp hneg
  obtain ⟨e2, he2, w2, hw2, hn2, hc2⟩ := step w (fun j => -c j) hw
    (fun j h => by simp [hsupp j h]) (by obtain ⟨j, hj⟩ := hpos; exact ⟨j, by linarith⟩)
  have hm1 : linC w1 ξ = 0 := by rw [linC_eq hw1, hm, hcm]; simp
  have hcm' : linC (fun j => -c j) ξ = 0 := by
    have : linC (fun j => -c j) ξ = -linC c ξ := by
      simp only [linC, 𝕘                 , neg_mul, 𝕫                     ]
    rw [this, hcm, neg_zero]
  have hm2 : linC w2 ξ = 0 := by rw [linC_eq hw2, hm, hcm']; simp
  have H1 := ih w1 hc1 hn1 hm1
  have H2 := ih w2 hc2 hn2 hm2
  have hsum : 0 < e1 + e2 := by linarith
  have hl : 0 ≤ e2 / (e1 + e2) := div_nonneg he2.le hsum.le
  have hμ : 0 ≤ e1 / (e1 + e2) := div_nonneg he1.le hsum.le
  have hcomb : ∀ j, w j = e2 / (e1 + e2) * w1 j + e1 / (e1 + e2) * w2 j := by
    intro j
    rw [hw1 j, hw2 j]
    field_simp
    ring
  have hM : linR w (fun j => ‖ξ j‖)
      = e2 / (e1 + e2) * linR w1 (fun j => ‖ξ j‖) + e1 / (e1 + e2) * linR w2 (fun j => ‖ξ j‖) := by
    rw [← linR_comb]
    congr 1
    exact funext hcomb
  have hM1 : 0 ≤ Kc * linR w1 (fun j => ‖ξ j‖) :=
    mul_nonneg (by unfold Kc; positivity) (linR_nonneg hn1 (fun j => norm_nonneg _))
  have hM2 : 0 ≤ Kc * linR w2 (fun j => ‖ξ j‖) :=
    mul_nonneg (by unfold Kc; positivity) (linR_nonneg hn2 (fun j => norm_nonneg _))
  unfold Claim at H1 H2 ⊢
  calc 𝒜              (Kc * linR w (fun j => ‖ξ j‖))
      = 𝒜              (e2 / (e1 + e2) * (Kc * linR w1 (fun j => ‖ξ j‖))
          + e1 / (e1 + e2) * (Kc * linR w2 (fun j => ‖ξ j‖))) := by
        rw [hM]; ring_nf
    _ = 𝒜              (e2 / (e1 + e2)) * 𝒜              (Kc * linR w1 (fun j => ‖ξ j‖))
          + 𝒜              (e1 / (e1 + e2)) * 𝒜              (Kc * linR w2 (fun j => ‖ξ j‖)) := by
        rw [𝓌                  (mul_nonneg hl hM1) (mul_nonneg hμ hM2),
          𝒥                  hl, 𝒥                  hμ]
    _ ≤ 𝒜              (e2 / (e1 + e2)) * Ww ξ w1 + 𝒜              (e1 / (e1 + e2)) * Ww ξ w2 :=
        by gcongr
    _ ≤ Ww ξ w := Ww_concave ξ hl hμ hn1 hn2 hcomb

/-! Existence of a signed relation on a support of size at least four. -/

lemma exists_rel (ξ : Fin m → ℂ) (w : Fin m → ℝ) (h4 : 4 ≤ (supp w).card) :
    ∃ c : Fin m → ℝ, (∀ j, w j = 0 → c j = 0) ∧ linC c ξ = 0 ∧ ∑ j, c j = 0 ∧
      ∃ j, c j ≠ 0 := by
  classical
  by_cases hinj : 𝓮         ξ (supp w)
  · have ht : ((supp w).image ξ).card = (supp w).card := 𝕾                          hinj
    have hfr : Module.finrank ℝ ℂ + 1 < ((supp w).image ξ).card := by
      rw [𝕣                           , ht]; omega
    obtain ⟨f, hf1, hf2, x, hx, hfx⟩ :=
      Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card hfr
    refine ⟨fun j => if j ∈ supp w then f (ξ j) else 0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have : j ∉ supp w := fun h => (mem_supp.mp h) hj
      simp [this]
    · calc linC (fun j => if j ∈ supp w then f (ξ j) else 0) ξ
          = ∑ j ∈ supp w, (f (ξ j) : ℂ) * ξ j := by
            unfold linC
            rw [← 𝔬                 (𝓯                  (supp w))]
            · exact 𝒯                rfl (fun j hj => by simp [hj])
            · intro j _ hj
              simp [hj]
        _ = ∑ e ∈ (supp w).image ξ, (f e : ℂ) * e :=
            (𝔯                (f := fun e => (f e : ℂ) * e) hinj).symm
        _ = ∑ e ∈ (supp w).image ξ, f e • e :=
            𝒯                rfl (fun e _ => 𝔦.symm                )
        _ = 0 := hf1
    · calc ∑ j, (if j ∈ supp w then f (ξ j) else 0)
          = ∑ j ∈ supp w, f (ξ j) := by
            rw [← 𝔬                 (𝓯                  (supp w))]
            · exact 𝒯                rfl (fun j hj => by simp [hj])
            · intro j _ hj
              simp [hj]
        _ = ∑ e ∈ (supp w).image ξ, f e := (𝔯                hinj).symm
        _ = 0 := hf2
    · obtain ⟨j, hj, rfl⟩ := 𝕹.mp                hx
      exact ⟨j, by simp [hj, hfx]⟩
  · unfold 𝓮         at hinj
    push Not at hinj
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hinj
    have ha' : w a ≠ 0 := mem_supp.mp ha
    have hb' : w b ≠ 0 := mem_supp.mp hb
    refine ⟨Pi.single a 1 + Pi.single b (-1), ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hja : j ≠ a := fun h => ha' (h ▸ hj)
      have hjb : j ≠ b := fun h => hb' (h ▸ hj)
      simp [hja, hjb]
    · rw [linC_add, linC_single, linC_single, hab]
      push_cast
      ring
    · simp [𝒲                     ]
    · exact ⟨a, by simp [hne]⟩

lemma signs (c : Fin m → ℝ) (hs : ∑ j, c j = 0) (hne : ∃ j, c j ≠ 0) :
    (∃ j, c j < 0) ∧ ∃ j, 0 < c j := by
  obtain ⟨j, hj⟩ := hne
  constructor
  · by_contra h
    push Not at h
    have := (𝕳                                (fun i _ => h i)).mp hs
    exact hj (this j (𝓩               j))
  · by_contra h
    push Not at h
    have := (𝕲                                (fun i _ => h i)).mp hs
    exact hj (this j (𝓩               j))

theorem claim_main (hp : PairBound) (ξ : Fin m → ℂ) :
    ∀ n : ℕ, ∀ w : Fin m → ℝ, (supp w).card ≤ n → (∀ j, 0 ≤ w j) → linC w ξ = 0 →
      Claim ξ w := by
  intro n
  induction n with
  | zero => intro w hc hw hm; exact base hp ξ w (by omega) hw hm
  | succ n ih =>
    intro w hc hw hm
    by_cases h3 : (supp w).card ≤ 3
    · exact base hp ξ w h3 hw hm
    · obtain ⟨c, hcs, hcm, hcsum, hcne⟩ := exists_rel ξ w (by omega)
      obtain ⟨hneg, hpos⟩ := signs c hcsum hcne
      exact reduce ξ w c hw hm hcs hcm hneg hpos
        (fun w' hlt hw' hm' => ih w' (by omega) hw' hm')

end

theorem central_abs (hp : PairBound) : CentralAbs := by
  intro m ξ hsum
  have h := claim_main hp ξ m (fun _ => 1)
    ((𝔜                   _).trans (by simp)) (fun _ => zero_le_one)
    (by simp [linC, hsum])
  simpa [Claim, Kc, linR, linC, Ww, Fw] using h

end Erdos114H3B


namespace Erdos114H3C
open MeasureTheory Real
open scoped ENNReal

def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    𝒜              (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, 𝒜              (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)

def CentralAbs : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    𝒜              (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, 𝒜              ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)

def H3 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ ξ : Fin m → ℂ, ∑ i, ξ i = 0 →
    (∀ i, 𝒜              (913 / 500 * ‖ξ i‖) ≤
        𝒜              (1 / π) *
          ∫⁻ z : ℂ, 𝒜              ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)) ∧
    ∀ A : ℝ, 0 < A →
      𝒜              (1 / π) *
          ∫⁻ z : ℂ, 𝒜              ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
        𝒜              (913 / 500 * A) →
      (∑ i, ‖ξ i‖) ≤ 1000 / 433 * A ∧
      (∑ i, max (‖ξ i‖ - (1000 / 433 * A + A) / ((m : ℝ) - 1)) 0) ≤
        A - (1000 / 433 * A + A) / ((m : ℝ) - 1)

lemma card_compl_real {m : ℕ} (H : Finset (Fin m)) (hhm : H.card < m) :
    (Hᶜ.card : ℝ) = (m : ℝ) - H.card := by
  rw [𝖃                , Fintype.card_fin, Nat.cast_sub hhm.le]

lemma sum_pairs_eq {M : Type*} [AddCommGroup M] [Module ℝ M] {m : ℕ} (H : Finset (Fin m))
    (hhm : H.card < m) (α β : ℝ) (hα : ((m : ℝ) - H.card) * α = 1)
    (hβ : (H.card : ℝ) * β = 1) (f : Fin m → M) :
    ∑ x ∈ H ×ˢ Hᶜ, (α • f x.1 + β • f x.2) = ∑ i, f i := by
  have hc := card_compl_real H hhm
  rw [𝔥                 , ← 𝓿                        H f]
  have e1 : ∀ i ∈ H, ∑ j ∈ Hᶜ, (α • f i + β • f j) = f i + ∑ j ∈ Hᶜ, β • f j := by
    intro i _
    rw [𝒲                     , 𝓉               , ← 𝔚                      ℝ, smul_smul, hc,
      hα, one_smul]
  rw [𝒯                rfl e1, 𝒲                     , 𝓉               ,
    ← 𝔚                      ℝ, ← 𝕸              , smul_smul, hβ, one_smul]

lemma pointwise {m : ℕ} (H : Finset (Fin m)) (hhm : H.card < m) (α β : ℝ)
    (hα : ((m : ℝ) - H.card) * α = 1) (hβ : (H.card : ℝ) * β = 1) (a : Fin m → ℂ) :
    ∑ x ∈ H ×ˢ Hᶜ, (α * ‖a x.1‖ + β * ‖a x.2‖ - ‖(α : ℂ) * a x.1 + (β : ℂ) * a x.2‖) ≤
      (∑ j, ‖a j‖) - ‖∑ j, a j‖ := by
  rw [𝓐                     ]
  have e1 := sum_pairs_eq H hhm α β hα hβ (fun j => ‖a j‖)
  have e2 := sum_pairs_eq H hhm α β hα hβ a
  simp only [smul_eq_mul] at e1
  simp only [𝔦                ] at e2
  rw [e1]
  have : ‖∑ j, a j‖ ≤ ∑ x ∈ H ×ˢ Hᶜ, ‖(α : ℂ) * a x.1 + (β : ℂ) * a x.2‖ := by
    rw [← e2]
    exact norm_sum_le _ _
  linarith

lemma K1 (hp : PairBound) {m : ℕ} (ξ : Fin m → ℂ) (H : Finset (Fin m))
    (hhm : H.card < m) (α β : ℝ)
    (hα : ((m : ℝ) - H.card) * α = 1) (hβ : (H.card : ℝ) * β = 1) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hab : α * β / (α + β) = 1 / m) :
    𝒜              (π * (913 / 500) * ((∑ x ∈ H ×ˢ Hᶜ, ‖ξ x.1 - ξ x.2‖) / m)) ≤
      ∫⁻ z : ℂ, 𝒜              ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) := by
  have hG : ∀ x : Fin m × Fin m, ∀ z : ℂ, 0 ≤ α * ‖(z - ξ x.1)⁻¹‖ + β * ‖(z - ξ x.2)⁻¹‖ -
      ‖(α : ℂ) * (z - ξ x.1)⁻¹ + (β : ℂ) * (z - ξ x.2)⁻¹‖ := by
    intro x z
    have := norm_add_le ((α : ℂ) * (z - ξ x.1)⁻¹) ((β : ℂ) * (z - ξ x.2)⁻¹)
    rw [norm_mul, norm_mul, 𝒴                , 𝒴                , 𝒱                   hα0,
      𝒱                   hβ0] at this
    linarith
  calc 𝒜              (π * (913 / 500) * ((∑ x ∈ H ×ˢ Hᶜ, ‖ξ x.1 - ξ x.2‖) / m))
      = ∑ x ∈ H ×ˢ Hᶜ,
          𝒜              (π * (913 / 500) * (α * β / (α + β)) * ‖ξ x.1 - ξ x.2‖) := by
        rw [← 𝓅                           ]
        · congr 1
          rw [hab, 𝓼             , 𝒻             ]
          refine 𝒯                rfl (fun x _ => by ring)
        · intro x _
          rw [hab]
          positivity
    _ ≤ ∑ x ∈ H ×ˢ Hᶜ, ∫⁻ z : ℂ, 𝒜              (α * ‖(z - ξ x.1)⁻¹‖ +
          β * ‖(z - ξ x.2)⁻¹‖ - ‖(α : ℂ) * (z - ξ x.1)⁻¹ + (β : ℂ) * (z - ξ x.2)⁻¹‖) :=
        𝓏                 (fun x _ => hp α β hα0 hβ0 (ξ x.1) (ξ x.2))
    _ = ∫⁻ z : ℂ, ∑ x ∈ H ×ˢ Hᶜ, 𝒜              (α * ‖(z - ξ x.1)⁻¹‖ +
          β * ‖(z - ξ x.2)⁻¹‖ - ‖(α : ℂ) * (z - ξ x.1)⁻¹ + (β : ℂ) * (z - ξ x.2)⁻¹‖) := by
        rw [lintegral_finsetSum]
        intro x _
        fun_prop
    _ = ∫⁻ z : ℂ, 𝒜              (∑ x ∈ H ×ˢ Hᶜ, (α * ‖(z - ξ x.1)⁻¹‖ +
          β * ‖(z - ξ x.2)⁻¹‖ - ‖(α : ℂ) * (z - ξ x.1)⁻¹ + (β : ℂ) * (z - ξ x.2)⁻¹‖)) := by
        congr 1
        funext z
        rw [𝓅                           ]
        intro x _
        exact hG x z
    _ ≤ _ := by
        apply lintegral_mono
        intro z
        apply 𝒸                       
        exact pointwise H hhm α β hα hβ (fun j => (z - ξ j)⁻¹)

lemma K1' (hp : PairBound) {m : ℕ} (ξ : Fin m → ℂ) (H : Finset (Fin m)) (hh : 0 < H.card)
    (hhm : H.card < m) :
    𝒜              (π * (913 / 500) * ((∑ x ∈ H ×ˢ Hᶜ, ‖ξ x.1 - ξ x.2‖) / m)) ≤
      ∫⁻ z : ℂ, 𝒜              ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) := by
  have hmh : (H.card : ℝ) < m := by exact_mod_cast hhm
  have hh' : (0 : ℝ) < H.card := by exact_mod_cast hh
  have h1 : (m : ℝ) - H.card ≠ 0 := by linarith
  have h2 : (H.card : ℝ) ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  apply K1 hp ξ H hhm (1 / ((m : ℝ) - H.card)) (1 / (H.card : ℝ))
  · field_simp
  · field_simp
  · exact div_nonneg zero_le_one (by linarith)
  · positivity
  · field_simp
    ring_nf
    field_simp

lemma K2 {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∑ i, ξ i = 0) (H : Finset (Fin m))
    (hh : 0 < H.card) (hhm : H.card < m) :
    (m : ℝ) * ((m : ℝ) - H.card) * ∑ i ∈ H, ‖ξ i‖ ≤
      ((m : ℝ) + H.card - 2) * ∑ x ∈ H ×ˢ Hᶜ, ‖ξ x.1 - ξ x.2‖ := by
  have hmh : (H.card : ℝ) < m := by exact_mod_cast hhm
  have hh' : (1 : ℝ) ≤ H.card := by exact_mod_cast hh
  set T := ∑ j ∈ Hᶜ, ξ j with hT
  set w : Fin m → ℂ := fun i => ∑ j ∈ Hᶜ, (ξ i - ξ j) with hwdef
  have hc := card_compl_real H hhm
  have hcC : (Hᶜ.card : ℂ) = (m : ℂ) - H.card := by exact_mod_cast hc
  have hw : ∀ i, w i = ((m : ℂ) - H.card) * ξ i - T := by
    intro i
    simp only [hwdef]
    rw [𝓐                     , 𝓉               , nsmul_eq_mul, hcC]
  have hHT : ∑ i ∈ H, ξ i = -T := by
    have := 𝓿                        H ξ
    rw [hξ] at this
    linear_combination this
  have hsumw : ∑ j ∈ H, w j = -(m : ℂ) * T := by
    rw [𝒯                rfl (fun i _ => hw i), 𝓐                     , ← 𝒻             , hHT,
      𝓉               , nsmul_eq_mul]
    ring
  set W := ∑ i ∈ H, ‖w i‖ with hWdef
  have hpt : ∀ i ∈ H, (m : ℝ) * ((m : ℝ) - H.card) * ‖ξ i‖ ≤ ((m : ℝ) - 2) * ‖w i‖ + W := by
    intro i hi
    have e2 := 𝔘                    H w hi
    rw [hsumw] at e2
    have hid : (((m : ℝ) * ((m : ℝ) - H.card) : ℝ) : ℂ) * ξ i =
        (((m : ℝ) - 1 : ℝ) : ℂ) * w i - ∑ j ∈ H.erase i, w j := by
      push_cast
      linear_combination (-(m : ℂ)) * hw i + e2
    have e3 := 𝔘                    H (fun j => ‖w j‖) hi
    have n1 := norm_sub_le ((((m : ℝ) - 1 : ℝ) : ℂ) * w i) (∑ j ∈ H.erase i, w j)
    have n2 := norm_sum_le (H.erase i) w
    rw [← hid, norm_mul, norm_mul, 𝒴                , 𝒴                ,
      𝒱                   (by nlinarith), 𝒱                   (by linarith)] at n1
    linarith
  have hWB : W ≤ ∑ x ∈ H ×ˢ Hᶜ, ‖ξ x.1 - ξ x.2‖ := by
    rw [𝔥                 ]
    exact 𝓏                 (fun i _ => norm_sum_le _ _)
  have hsum : (m : ℝ) * ((m : ℝ) - H.card) * ∑ i ∈ H, ‖ξ i‖ ≤ ((m : ℝ) + H.card - 2) * W := by
    rw [𝒻             ]
    calc ∑ i ∈ H, (m : ℝ) * ((m : ℝ) - H.card) * ‖ξ i‖
        ≤ ∑ i ∈ H, (((m : ℝ) - 2) * ‖w i‖ + W) := 𝓏                 hpt
      _ = ((m : ℝ) + H.card - 2) * W := by
        rw [𝒲                     , ← 𝒻             , 𝓉               , nsmul_eq_mul]
        ring
  have hcoef : 0 ≤ (m : ℝ) + H.card - 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hWB hcoef]

lemma excess {m : ℕ} (hm : 5 ≤ m) (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) (A : ℝ) (hA : 0 < A)
    (hS : ∑ i, b i ≤ 1000 / 433 * A)
    (hpre : ∀ H : Finset (Fin m), 0 < H.card → H.card < m →
      ((m : ℝ) - H.card) * ∑ i ∈ H, b i ≤ ((m : ℝ) + H.card - 2) * A) :
    (∑ i, max (b i - (1000 / 433 * A + A) / ((m : ℝ) - 1)) 0) ≤
      A - (1000 / 433 * A + A) / ((m : ℝ) - 1) := by
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  set S := 1000 / 433 * A with hSdef
  set D := (S + A) / ((m : ℝ) - 1) with hDdef
  have hD : D * ((m : ℝ) - 1) = S + A := by
    rw [hDdef]
    exact div_mul_cancel₀ _ (by linarith)
  have hDpos : 0 < D := by
    rw [hDdef]
    apply div_pos <;> linarith
  set P := 𝔓.filter           (fun i => D < b i) with hP
  have hmax : ∑ i, max (b i - D) 0 = ∑ i ∈ P, (b i - D) := by
    rw [hP, 𝕰                ]
    apply 𝒯                rfl
    intro i _
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [hmax, 𝓐                     , 𝓉               , nsmul_eq_mul]
  have hPlow : (P.card : ℝ) * D ≤ ∑ i ∈ P, b i := by
    have := 𝕼                        P b D (fun i hi => by
      rw [hP, 𝓣                ] at hi
      exact hi.2.le)
    rw [nsmul_eq_mul] at this
    exact this
  have hPle : ∑ i ∈ P, b i ≤ ∑ i, b i :=
    𝕮                                     (𝓯                  _) (fun i _ _ => hb i)
  have hPm : P.card ≤ m := by
    have := 𝔜                   P
    rwa [Fintype.card_fin] at this
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · have hPe : P = ∅ := 𝔞.1                   h0
    rw [hPe, 𝕵               , 𝖂                ]
    have hDA : D ≤ A := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_lt_mul_of_pos_left hcon (show (0 : ℝ) < m - 1 by linarith)]
    simp only [𝔒            , zero_mul]
    linarith
  · rcases lt_or_eq_of_le hPm with hlt | heq
    · have h1 : (1 : ℝ) ≤ P.card := by exact_mod_cast hpos
      have h2 : (P.card : ℝ) < m := by exact_mod_cast hlt
      by_cases hcase : S ≤ A + ((P.card : ℝ) - 1) * D
      · nlinarith
      · rw [not_le] at hcase
        have hpr := hpre P hpos hlt
        have key : 2 * A < ((m : ℝ) - P.card) * D := by nlinarith
        have h3 : ((m : ℝ) - P.card) * ∑ i ∈ P, b i ≤
            ((m : ℝ) - P.card) * (A + ((P.card : ℝ) - 1) * D) := by
          nlinarith [mul_le_mul_of_nonneg_left key.le (show 0 ≤ (P.card : ℝ) - 1 by linarith)]
        have h4 := le_of_mul_le_mul_left h3 (by linarith : (0 : ℝ) < m - P.card)
        nlinarith
    · exfalso
      rw [heq] at hPlow
      nlinarith

theorem h3_of (hp : PairBound) (hc : CentralAbs) : H3 := by
  intro m hm ξ hξ
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := 𝒾          
  refine ⟨fun i => ?_, fun A hA hU => ?_⟩
  · have hcard : ({i} : Finset (Fin m)).card = 1 := 𝕻                     i
    have hK1 := K1' hp ξ {i} (by rw [hcard]; norm_num) (by rw [hcard]; omega)
    have hK2 := K2 ξ hξ {i} (by rw [hcard]; norm_num) (by rw [hcard]; omega)
    rw [hcard, 𝕨                   ] at hK2
    set B := ∑ x ∈ ({i} : Finset (Fin m)) ×ˢ ({i} : Finset (Fin m))ᶜ, ‖ξ x.1 - ξ x.2‖
    have hle : ‖ξ i‖ ≤ B / m := by
      rw [le_div_iff₀ (by linarith)]
      push_cast at hK2
      have hpos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      nlinarith
    calc 𝒜              (913 / 500 * ‖ξ i‖)
        ≤ 𝒜              (1 / π * (π * (913 / 500) * (B / m))) := by
          apply 𝒸                       
          rw [show 1 / π * (π * (913 / 500) * (B / m)) = 913 / 500 * (B / m) by
            field_simp]
          linarith
      _ = 𝒜              (1 / π) * 𝒜              (π * (913 / 500) * (B / m)) :=
          𝒥                  (by positivity)
      _ ≤ _ := by gcongr
  · set U := ∫⁻ z : ℂ, 𝒜              ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) with hUdef
    have hU' : U ≤ 𝒜              (π * ((913 / 500) * A)) := by
      calc U = 𝒜              π * (𝒜              (1 / π) * U) := by
            rw [← mul_assoc, ← 𝒥                  hpi.le, mul_one_div_cancel hpi.ne',
              𝕏                 , one_mul]
        _ ≤ 𝒜              π * 𝒜              (913 / 500 * A) := by gcongr
        _ = 𝒜              (π * ((913 / 500) * A)) := by
            rw [← 𝒥                  hpi.le]
    have hle : ∀ x : ℝ, 𝒜              (π * x) ≤ U → x ≤ 913 / 500 * A := by
      intro x hx
      have := (𝕐                            (by positivity)).1 (hx.trans hU')
      exact le_of_mul_le_mul_left this hpi
    have hS : (∑ i, ‖ξ i‖) ≤ 1000 / 433 * A := by
      have h := hc m ξ hξ
      rw [show π * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖ =
        π * ((913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) by ring] at h
      have := hle _ h
      linarith
    refine ⟨hS, ?_⟩
    apply excess hm (fun i => ‖ξ i‖) (fun i => norm_nonneg _) A hA hS
    intro H hh hhm
    have hK1 := K1' hp ξ H hh hhm
    rw [mul_assoc] at hK1
    have hB := hle _ hK1
    have hK2 := K2 ξ hξ H hh hhm
    have hmh : (H.card : ℝ) < m := by exact_mod_cast hhm
    have hh' : (1 : ℝ) ≤ H.card := by exact_mod_cast hh
    set B := ∑ x ∈ H ×ˢ Hᶜ, ‖ξ x.1 - ξ x.2‖
    have hBm : B ≤ m * A := by
      have hB' : B / m ≤ A := by linarith
      rw [div_le_iff₀ (by linarith)] at hB'
      linarith
    have hcoef : 0 ≤ (m : ℝ) + H.card - 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_left hBm hcoef
    have h6 : (m : ℝ) * (((m : ℝ) - H.card) * ∑ i ∈ H, ‖ξ i‖) ≤
        (m : ℝ) * (((m : ℝ) + H.card - 2) * A) := by nlinarith
    exact le_of_mul_le_mul_left h6 (by linarith)

end Erdos114H3C

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1.H3 := by
  refine ⟨Erdos114H2Proof.pair_bound, Erdos114H3B.central_abs Erdos114H2Proof.pair_bound, ?_⟩
  intro m hm ξ hξ A hA hU
  have h := Erdos114H3C.h3_of Erdos114H2Proof.pair_bound
    (Erdos114H3B.central_abs Erdos114H2Proof.pair_bound) m hm ξ hξ
  exact (h.2 A hA hU).2
