import OMAStatements.S_arxiv_2606_18654
open Complex renaming exp → 𝒜,continuous_ofReal → 𝒩,norm_real → 𝒯,norm_exp → 𝒰,exp_add → 𝒲,ofReal_re → 𝒳,mul_re → 𝒴,continuous_exp → 𝒵,ofReal_pow → 𝒷,ofReal_im → 𝒸,ofReal_exp → 𝒹,ofReal_zero → 𝒾,mul_im → 𝓁,differentiable_exp → 𝓂,ofReal_mul → 𝓃,mul_conj' → 𝓆,real_smul → 𝓈,abs_im_le_norm → 𝓉,reCLM_apply → 𝓎,conj_ofReal → 𝓏,I_re → 𝓐,I_im → 𝓑,ofReal_inv → 𝓗,norm_conj → 𝓚,add_re → 𝓧,ofReal_sum → 𝓮,exp_conj → 𝓲,norm_I → 𝓶,add_im → 𝓷,ofReal_injective → 𝓻,continuous_conj → 𝓾,continuous_re → 𝔂,exp_ne_zero → 𝔊,ofReal_sin → 𝔒,ofReal_one → 𝔓,ofReal_neg → 𝔔,ofReal_cos → 𝔖,re_add_im → 𝔚,exp_mul_I → 𝔛,exp_zero → 𝔡,exp_sum → 𝔦,re_sum → 𝔩,conj_I → 𝔪,sub_re → 𝕔,re_le_norm → 𝕕,ofReal_ofNat → 𝕖,ofReal_eq_zero → 𝕗,ofReal_div → 𝕘,ofRealCLM → 𝕙,norm_ofNat → 𝕚,norm_mul_exp_arg_mul_I → 𝕛,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝕜,norm_intCast → 𝕝,ext → 𝕞,exp_eq_one_iff → 𝕟,div_ofNat_re → 𝕠,continuous_im → 𝕡,conj_re → 𝕢,borelCaratheodory_zero → 𝕣,arg_nonneg_iff → 𝕤,arg_lt_pi_div_two_iff → 𝕥,arg_eq_zero_iff → 𝕦,I_sq → 𝕧
open ENNReal renaming ofReal → 𝒢,ofReal_lt_top → 𝓋,ofReal_le_ofReal → 𝓛,toReal_ofReal → 𝓥,toReal_ofNat → 𝓨,ofReal_mul → 𝓭,ofReal_le_ofReal_iff → 𝓴,ofReal_div_of_pos → 𝓹,continuous_ofReal → 𝓺,toReal_nonneg → 𝔁,toReal_pow → 𝔏,toReal_inv → 𝔐,one_ne_top → 𝔑,tsum_le_tsum → 𝕀,tsum_coe_ne_top_iff_summable → 𝕁,toReal_sum → 𝕂,toReal_mul → 𝕃,toReal_mono → 𝕄,ofReal_tsum_of_nonneg → 𝕆,ofReal_toReal → 𝕊,ofReal_pos → 𝕌,ofReal_one → 𝕍,ofReal_ofNat → 𝕎,ofReal_ne_top → 𝕏,natCast_ne_top → 𝕐,le_div_iff_mul_le → 𝕒,inv_mul_cancel → 𝕓
open Finset renaming range → 𝒥,sum_congr → 𝒱,mul_sum → 𝒽,sum_const → 𝓀,card_range → 𝓊,mem_range → 𝓌,measurable_prod → 𝓢,sum_div → 𝓩,sum_filter_add_sum_filter_not → 𝓬,mem_filter → 𝓱,univ → 𝓳,sum_mul → 𝓸,card_erase_of_mem → 𝓽,ne_of_mem_erase → 𝔀,measurable_sum → 𝔅,add_sum_erase → 𝔉,Iic → 𝔘,sum_le_sum → 𝔞,prod_const → 𝔟,sum_apply → 𝔤,card_univ → 𝔥,sum_sub_distrib → 𝕪,sum_nonneg → 𝕫,sum_mul_sq_le_sq_mul_sq → 𝕬,sum_bij → 𝕭,prod_mul_distrib → 𝕮,prod_le_prod → 𝕯,prod_congr → 𝕰,mem_univ → 𝕱,mem_Iic → 𝕲
open Fintype renaming card_fin → 𝓜,prod_sum → 𝔵,card_pi → 𝔶,card_embedding_eq → 𝔷,card_congr → 𝔸,card_coe → 𝔹,card → 𝔾
open Function renaming comp_def → 𝒬,Injective → 𝒶,uncurry → 𝓰,comp_apply → 𝔴
open Matrix renaming cons_val_zero → 𝓍,cons_val_one → 𝓓
open NNReal renaming mk → 𝓅,toReal → 𝕨,summable_coe → 𝕩
open Nat renaming descFactorial → 𝒪,cast_ne_zero → 𝓇,cast_nonneg → 𝓖,cast_ofNat → 𝓿,factorial → 𝔃,cast_sub → 𝔍,cast_pow → 𝔎,lt_two_pow_self → 𝔣,pos_of_ne_zero → 𝔧,lt_succ_of_lt → 𝔬,cast_pos → 𝔱,cast_one → 𝔲
open Rat renaming denseRange_cast → 𝔢,cast_le → 𝔳
open Real renaming exp → 𝒞,norm_eq_abs → 𝒦,exp_add → 𝒻,exp_pos → 𝒿,exp_le_exp → 𝓔,sq_sqrt → 𝓘,tan → 𝓙,dist_eq → 𝓦,log → 𝓪,pi_pos → 𝓫,exp_zero → 𝓯,sqrt_nonneg → 𝓵,cos → 𝓼,toNNReal_of_nonneg → 𝔄,sin_sq_add_cos_sq → 𝔈,sin → 𝔗,enorm_eq_ofReal → 𝔙,add_one_le_exp → 𝔜,exp_nat_mul → 𝔫,volume_Ioc → 𝔭,cos_zero → 𝔯,exp_log → 𝔰,volume_singleton → 𝕳,volume_Ioo → 𝕴,tan_zero → 𝕵,tan_eq_sin_div_cos → 𝕶,sqrt_zero → 𝕷,sqrt_pos → 𝕸,sin_zero → 𝕹,sin_pi_div_two_sub → 𝕺,rpow_natCast → 𝕻,pi_gt_three → 𝕼,log_nonneg → 𝕽,hasDerivAt_sin → 𝕾,exp_neg → 𝕿,exp_injective → 𝖀,cos_pos_of_mem_Ioo → 𝖁,cos_pi_div_two_sub → 𝖂,continuous_sqrt → 𝖃,continuous_exp → 𝖄,continuousAt_tan → 𝖅
open Set renaming indicator_of_mem → 𝓒,univ → 𝓣,indicator_of_notMem → 𝔇


open MeasureTheory ProbabilityTheory Complex Filter Topology Set Metric
open scoped ENNReal NNReal Real BigOperators

namespace OMA.S_arxiv_2606_18654_Proof

/-! ### Helper: Identity theorem for entire functions agreeing on the real axis -/

private lemma entire_eq_of_eq_on_real {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hreal : ∀ t : ℝ, f t = g t) : ∀ z : ℂ, f z = g z := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, 𝒯                , 𝒦               ,
        abs_of_pos (half_pos hε)]
      linarith
    · refine ⟨hreal (ε / 2), ?_⟩
      simp only [mem_compl_iff, mem_singleton_iff, 𝕗                     ]
      linarith
  have heq : EqOn f g 𝓣        :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
      (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ 0) hfreq
  intro z
  exact heq (mem_univ z)

/-! ### Section 1: Hardy's uncertainty principle -/

private lemma abs_mul_exp_bound (R : ℝ) (x : ℝ) :
    |x| * 𝒞        (R * |x| - x ^ 2 / 2) ≤
      𝒞        ((|R| + 1) ^ 2) * 𝒞        (-(1 / 4 : ℝ) * x ^ 2) := by
  have h1 : |x| ≤ 𝒞        |x| := by linarith [𝔜                   |x|]
  have h2 : |x| * 𝒞        (R * |x| - x ^ 2 / 2) ≤
      𝒞        (|x| + R * |x| - x ^ 2 / 2) := by
    calc |x| * 𝒞        (R * |x| - x ^ 2 / 2)
        ≤ 𝒞        |x| * 𝒞        (R * |x| - x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (𝒿            _).le
      _ = 𝒞        (|x| + R * |x| - x ^ 2 / 2) := by rw [← 𝒻           ]; ring_nf
  refine h2.trans ?_
  rw [← 𝒻           ]
  apply 𝓔.mpr              
  have hR : R * |x| ≤ |R| * |x| := mul_le_mul_of_nonneg_right (le_abs_self R) (abs_nonneg x)
  have hsq : 0 ≤ (|x| / 2 - (|R| + 1)) ^ 2 := sq_nonneg _
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith

private lemma hardy_fourier_eq_gaussian_one {h : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hm : Measurable h)
    (hbound : ∀ x : ℝ, 0 ≤ h x ∧ h x ≤ C₁ * 𝒞        (-x ^ 2 / 2))
    (hfourier : ∀ t : ℝ, ‖∫ x : ℝ, 𝒜           (I * t * x) * (h x : ℂ)‖ ≤ C₂ * 𝒞        (-t ^ 2 / 2))
    (heven : ∀ t : ℝ,
      (∫ x : ℝ, 𝒜           (I * (-t : ℝ) * x) * (h x : ℂ)) =
        ∫ x : ℝ, 𝒜           (I * t * x) * (h x : ℂ)) :
    ∀ t : ℝ, (∫ x : ℝ, 𝒜           (I * t * x) * (h x : ℂ)) =
      (∫ x : ℝ, (h x : ℂ)) * 𝒜           (-(t : ℂ) ^ 2 / 2) := by
  let F : ℂ → ℂ := fun z => ∫ x : ℝ, 𝒜           (I * z * x) * (h x : ℂ)
  have h_norm_integrand : ∀ (z : ℂ) (x : ℝ),
      ‖𝒜           (I * z * x) * (h x : ℂ)‖ ≤
        C₁ * 𝒞        (z.im ^ 2 / 2) * 𝒞        (-(1 / 2 : ℝ) * (x + z.im) ^ 2) := by
    intro z x
    rw [norm_mul, 𝒰               , 𝒯                , 𝒦               ,
      abs_of_nonneg (hbound x).1]
    have hre : (I * z * (x : ℂ)).re = -z.im * x := by
      simp [𝒴             , 𝓁             ]
    rw [hre]
    calc 𝒞        (-z.im * x) * h x
        ≤ 𝒞        (-z.im * x) * (C₁ * 𝒞        (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (hbound x).2 (𝒿            _).le
      _ = C₁ * (𝒞        (-z.im * x) * 𝒞        (-x ^ 2 / 2)) := by ring
      _ = C₁ * 𝒞        (-z.im * x + -x ^ 2 / 2) := by rw [← 𝒻           ]
      _ = C₁ * 𝒞        (z.im ^ 2 / 2 + -(1 / 2 : ℝ) * (x + z.im) ^ 2) := by
          congr 2; ring
      _ = C₁ * 𝒞        (z.im ^ 2 / 2) * 𝒞        (-(1 / 2 : ℝ) * (x + z.im) ^ 2) := by
          rw [𝒻           ]; ring
  have h_int_shift : ∀ s : ℝ, Integrable (fun x : ℝ => 𝒞        (-(1 / 2 : ℝ) * (x + s) ^ 2)) := by
    intro s
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_add_right s
  have h_int_F : ∀ z : ℂ, Integrable (fun x : ℝ => 𝒜           (I * z * x) * (h x : ℂ)) := by
    intro z
    refine Integrable.mono' ((h_int_shift z.im).const_mul (C₁ * 𝒞        (z.im ^ 2 / 2))) ?_ ?_
    · exact ((𝒵.comp                     
        ((continuous_const.mul 𝒩                        ))).measurable.mul
        (𝒩.measurable.comp                         hm)).aestronglyMeasurable
    · exact ae_of_all _ (fun x => h_norm_integrand z x)
  have hF_bound : ∀ z : ℂ, ‖F z‖ ≤ C₁ * √(2 * π) * 𝒞        (z.im ^ 2 / 2) := by
    intro z
    calc ‖F z‖
        ≤ ∫ x : ℝ, ‖𝒜           (I * z * x) * (h x : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, C₁ * 𝒞        (z.im ^ 2 / 2) * 𝒞        (-(1 / 2 : ℝ) * (x + z.im) ^ 2) := by
          refine integral_mono (h_int_F z).norm ((h_int_shift z.im).const_mul _)
            (fun x => h_norm_integrand z x)
      _ = C₁ * 𝒞        (z.im ^ 2 / 2) * ∫ x : ℝ, 𝒞        (-(1 / 2 : ℝ) * (x + z.im) ^ 2) :=
          integral_const_mul _ _
      _ = C₁ * 𝒞        (z.im ^ 2 / 2) * ∫ x : ℝ, 𝒞        (-(1 / 2 : ℝ) * x ^ 2) := by
          congr 1
          exact integral_add_right_eq_self (fun x : ℝ => 𝒞        (-(1 / 2 : ℝ) * x ^ 2)) z.im
      _ = C₁ * 𝒞        (z.im ^ 2 / 2) * √(π / (1 / 2 : ℝ)) := by
          congr 1
          simpa [neg_mul] using integral_gaussian (1 / 2 : ℝ)
      _ = C₁ * √(2 * π) * 𝒞        (z.im ^ 2 / 2) := by
          have : π / (1 / 2 : ℝ) = 2 * π := by ring
          rw [this]; ring
  have hF_diff : Differentiable ℂ F := by
    intro z₀
    let R : ℝ := |z₀.im| + 1
    let bound : ℝ → ℝ := fun x =>
      C₁ * 𝒞        ((|R| + 1) ^ 2) * 𝒞        (-(1 / 4 : ℝ) * x ^ 2)
    have hbound_int : Integrable bound :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z x => 𝒜           (I * z * (x : ℂ)) * (h x : ℂ))
      (F' := fun z x => (I * (x : ℂ)) * 𝒜           (I * z * (x : ℂ)) * (h x : ℂ))
      (bound := bound)
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z => (h_int_F z).aestronglyMeasurable)
      (h_int_F z₀)
      (by
        have h1 : Measurable (fun x : ℝ => (I * (x : ℂ)) * 𝒜           (I * z₀ * (x : ℂ)) * (h x : ℂ)) :=
          ((measurable_const.mul 𝒩.measurable                        ).mul
            (𝒵.measurable.comp                     
              (measurable_const.mul 𝒩.measurable                        ))).mul
            (𝒩.measurable.comp                         hm)
        exact h1.aestronglyMeasurable)
      (ae_of_all _ fun x z hz => by
        have hzim : |z.im| ≤ R := by
          have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have him : |z.im - z₀.im| ≤ 1 := by
            calc |z.im - z₀.im| = |(z - z₀).im| := by simp
              _ ≤ ‖z - z₀‖ := 𝓉                      _
              _ ≤ 1 := hdist.le
          have := abs_sub_abs_le_abs_sub z.im z₀.im
          linarith
        have hre : (I * z * (x : ℂ)).re = -z.im * x := by
          simp [𝒴             , 𝓁             ]
        rw [norm_mul, norm_mul, norm_mul, 𝓶             , one_mul, 𝒯                ,
          𝒦               , 𝒰               , hre, 𝒯                , 𝒦               ,
          abs_of_nonneg (hbound x).1]
        have hlin : -z.im * x ≤ R * |x| := by
          calc -z.im * x ≤ |-z.im * x| := le_abs_self _
            _ = |z.im| * |x| := by rw [abs_mul, abs_neg]
            _ ≤ R * |x| := mul_le_mul_of_nonneg_right hzim (abs_nonneg x)
        calc |x| * 𝒞        (-z.im * x) * h x
            ≤ |x| * 𝒞        (R * |x|) * (C₁ * 𝒞        (-x ^ 2 / 2)) := by
              gcongr
              · exact (hbound x).1
              · exact (hbound x).2
          _ = C₁ * (|x| * 𝒞        (R * |x| - x ^ 2 / 2)) := by
              rw [show R * |x| - x ^ 2 / 2 = R * |x| + (-x ^ 2 / 2) by ring, 𝒻           ]; ring
          _ ≤ C₁ * (𝒞        ((|R| + 1) ^ 2) * 𝒞        (-(1 / 4 : ℝ) * x ^ 2)) :=
              mul_le_mul_of_nonneg_left (abs_mul_exp_bound R x) hC₁
          _ = bound x := by simp only [bound]; ring)
      hbound_int
      (ae_of_all _ fun x z _ => by
        have h1 : HasDerivAt (fun w : ℂ => I * w * (x : ℂ)) (I * (x : ℂ)) z := by
          have := ((hasDerivAt_id z).const_mul I).mul_const (x : ℂ)
          simpa [mul_assoc] using this
        have h2 : HasDerivAt (fun w : ℂ => 𝒜           (I * w * (x : ℂ)))
            (𝒜           (I * z * (x : ℂ)) * (I * (x : ℂ))) z := h1.cexp
        have h3 := h2.mul_const (h x : ℂ)
        have hderiv_eq : 𝒜           (I * z * (x : ℂ)) * (I * (x : ℂ)) * (h x : ℂ) =
            I * (x : ℂ) * 𝒜           (I * z * (x : ℂ)) * (h x : ℂ) := by ring
        rwa [hderiv_eq] at h3)
    exact hdiff.2.differentiableAt
  -- Symmetries of F
  have hF_even : ∀ z : ℂ, F (-z) = F z := by
    refine entire_eq_of_eq_on_real (hF_diff.comp differentiable_neg) hF_diff ?_
    intro t
    simpa [F] using heven t
  have hF_conj : ∀ z : ℂ, starRingEnd ℂ (F z) = F (starRingEnd ℂ z) := by
    intro z
    have h1 : starRingEnd ℂ (F z) = ∫ x : ℝ, starRingEnd ℂ (𝒜           (I * z * (x : ℂ)) * (h x : ℂ)) :=
      (integral_conj).symm
    rw [h1]
    have h2 : (fun x : ℝ => starRingEnd ℂ (𝒜           (I * z * (x : ℂ)) * (h x : ℂ))) =
        (fun x : ℝ => 𝒜           (I * (-(starRingEnd ℂ z)) * (x : ℂ)) * (h x : ℂ)) := by
      ext x
      rw [map_mul, ← 𝓲               , map_mul, map_mul, 𝔪             , 𝓏                  ,
        𝓏                  ]
      congr 2; ring
    rw [h2]
    exact hF_even (starRingEnd ℂ z)
  -- Bound G(z) = exp(z^2/2) * F(z) in Quadrant I via Phragmen-Lindelof on horizontal strip
  let C : ℝ := max C₂ (C₁ * √(2 * π))
  have hC_nonneg : 0 ≤ C := le_trans hC₂ (le_max_left _ _)
  let G : ℂ → ℂ := fun z => 𝒜           (z ^ 2 / 2) * F z
  have hG_diff : Differentiable ℂ G :=
    (𝓂.comp                          ((differentiable_id.pow 2).div_const 2)).mul hF_diff
  have hG_quadI_open : ∀ z : ℂ, 0 < z.re → 0 < z.im → ‖G z‖ ≤ C := by
    intro z hzr hzi
    have hz_ne : z ≠ 0 := fun h => by simp [h] at hzr
    have harg_pos : 0 < z.arg :=
      lt_of_le_of_ne (𝕤.mpr                      hzi.le)
        (fun h => hzi.ne' (𝕦.mp                       h.symm).2)
    have harg_lt : z.arg < π / 2 := by
      rw [𝕥                            ]
      exact Or.inl hzr
    -- For every 0 < δ < min (π/4) (π/2 - z.arg), bound K_δ(z) ≤ C
    have hK_bound : ∀ δ : ℝ, 0 < δ → δ < π / 4 → z.arg ≤ π / 2 - δ →
        ‖𝒜           ((1 + I * (𝓙        δ : ℂ)) / 2 * z ^ 2) * F z‖ ≤ C := by
      intro δ hδ0 hδ4 harg_le
      let α : ℂ := (1 + I * (𝓙        δ : ℂ)) / 2
      let fδ : ℂ → ℂ := fun w => 𝒜           (α * (𝒜           w) ^ 2) * F (𝒜           w)
      have hfδ_diff : Differentiable ℂ fδ := by
        refine (𝓂.comp                          ?_).mul (hF_diff.comp 𝓂                         )
        exact differentiable_const α |>.mul (𝓂.pow                          2)
      have hb_pos : 0 < π / 2 - δ := by linarith [𝓫          ]
      have h_pl := PhragmenLindelof.horizontal_strip (a := 0) (b := π / 2 - δ) (C := C)
        (f := fδ) (z := (𝓪        ‖z‖ : ℂ) + (z.arg : ℂ) * I)
        (hfδ_diff.diffContOnCl)
        (by
          refine ⟨2, ?_, (‖α‖ + 1 / 2), ?_⟩
          · rw [sub_zero, lt_div_iff₀ hb_pos]
            linarith
          · rw [Asymptotics.isBigO_iff]
            refine ⟨C, Eventually.of_forall fun w => ?_⟩
            have h1 : ‖fδ w‖ ≤ C * 𝒞        ((‖α‖ + 1 / 2) * 𝒞        (2 * |w.re|)) := by
              calc ‖fδ w‖
                  = ‖𝒜           (α * (𝒜           w) ^ 2)‖ * ‖F (𝒜           w)‖ := norm_mul _ _
                _ ≤ 𝒞        (‖α * (𝒜           w) ^ 2‖) *
                      (C₁ * √(2 * π) * 𝒞        ((𝒜           w).im ^ 2 / 2)) := by
                    gcongr
                    · rw [𝒰               ]
                      exact 𝓔.mpr               (𝕕                  _)
                    · exact hF_bound _
                _ ≤ 𝒞        (‖α‖ * 𝒞        (2 * |w.re|)) *
                      (C * 𝒞        ((1 / 2) * 𝒞        (2 * |w.re|))) := by
                    have hnorm_sq : ‖𝒜           w‖ ^ 2 ≤ 𝒞        (2 * |w.re|) := by
                      rw [𝒰               , ← 𝔫               ]
                      push_cast
                      exact 𝓔.mpr               (by linarith [le_abs_self w.re])
                    have him_sq : (𝒜           w).im ^ 2 ≤ 𝒞        (2 * |w.re|) := by
                      have him_le : (𝒜           w).im ^ 2 ≤ ‖𝒜           w‖ ^ 2 := by
                        have h_abs := 𝓉                      (𝒜           w)
                        nlinarith [sq_abs (𝒜           w).im, abs_nonneg (𝒜           w).im,
                          norm_nonneg (𝒜           w)]
                      exact him_le.trans hnorm_sq
                    gcongr
                    · rw [norm_mul, norm_pow]
                      exact mul_le_mul_of_nonneg_left hnorm_sq (norm_nonneg α)
                    · exact le_max_right _ _
                    · linarith
                _ = C * 𝒞        ((‖α‖ + 1 / 2) * 𝒞        (2 * |w.re|)) := by
                    rw [mul_left_comm, ← 𝒻           ]; ring_nf
            rw [𝒦               , abs_of_pos (𝒿            _)]
            exact h1)
        (by
          intro w hw
          set r : ℝ := 𝒞        w.re
          set tδ : ℝ := 𝓙        δ
          have hexp_real : 𝒜           w = (r : ℂ) := by
            rw [← 𝔚                 w, hw, 𝒾                  , zero_mul, add_zero]
            exact (𝒹                  w.re).symm
          rw [show fδ w = 𝒜           (α * (r : ℂ) ^ 2) * F (r : ℂ) by
            simp only [fδ, hexp_real]]
          rw [norm_mul, 𝒰               ]
          have hre_α : (α * (r : ℂ) ^ 2).re = r ^ 2 / 2 := by
            have hα : α = ((1 / 2 : ℝ) : ℂ) + ((tδ / 2 : ℝ) : ℂ) * I := by
              simp only [α, tδ]; push_cast; ring
            rw [hα, ← 𝒷                 ]
            simp only [𝒴             , 𝓧             , 𝒳                , 𝒸                ,
              𝓐           , 𝓑           , mul_zero, mul_one, sub_zero, add_zero]
            ring
          rw [hre_α]
          calc 𝒞        (r ^ 2 / 2) * ‖F (r : ℂ)‖
              ≤ 𝒞        (r ^ 2 / 2) * (C₂ * 𝒞        (-r ^ 2 / 2)) := by
                gcongr
                simpa [F] using hfourier r
            _ = C₂ * (𝒞        (r ^ 2 / 2) * 𝒞        (-r ^ 2 / 2)) := by ring
            _ = C₂ := by rw [← 𝒻           ]; ring_nf; simp
            _ ≤ C := le_max_left _ _)
        (by
          intro w hw
          have hcos_pos : 0 < 𝓼        δ := 𝖁                       ⟨by linarith [𝓫          ], by linarith [𝓫          ]⟩
          have hcos_ne : 𝓼        δ ≠ 0 := hcos_pos.ne'
          set r : ℝ := 𝒞        w.re
          set sδ : ℝ := 𝔗        δ
          set cδ : ℝ := 𝓼        δ
          set tδ : ℝ := 𝓙        δ
          have hexp_w : 𝒜           w = (r : ℂ) * ((sδ : ℂ) + (cδ : ℂ) * I) := by
            rw [← 𝔚                 w, hw, 𝒲              , ← 𝒹                 , 𝔛                ,
              ← 𝔖                 , ← 𝔒                 ,
              𝖂                      , 𝕺                      ]
          have him_exp : (𝒜           w).im = r * cδ := by
            rw [hexp_w]
            simp [𝓁             ]
          have hre_α : (α * (𝒜           w) ^ 2).re = -r ^ 2 / 2 := by
            rw [hexp_w]
            have hα : α = ((1 / 2 : ℝ) : ℂ) + ((tδ / 2 : ℝ) : ℂ) * I := by
              simp only [α, tδ]; push_cast; ring
            have hsq : ((r : ℂ) * ((sδ : ℂ) + (cδ : ℂ) * I)) ^ 2 =
                ((r ^ 2 * (sδ ^ 2 - cδ ^ 2) : ℝ) : ℂ) +
                  ((r ^ 2 * (2 * sδ * cδ) : ℝ) : ℂ) * I := by
              push_cast; ring_nf; rw [𝕧           ]; ring
            rw [hα, hsq]
            have hprod : ((((1 / 2 : ℝ) : ℂ) + ((tδ / 2 : ℝ) : ℂ) * I) *
                (((r ^ 2 * (sδ ^ 2 - cδ ^ 2) : ℝ) : ℂ) +
                  ((r ^ 2 * (2 * sδ * cδ) : ℝ) : ℂ) * I)).re =
                r ^ 2 * ((sδ ^ 2 - cδ ^ 2) - tδ * (2 * sδ * cδ)) / 2 := by
              simp only [𝒴             , 𝓧             , 𝓁             , 𝓷             ,
                𝒳                , 𝒸                , 𝓐           , 𝓑           ,
                mul_zero, mul_one, sub_zero, add_zero, zero_add]
              ring
            rw [hprod]
            have htrig : (sδ ^ 2 - cδ ^ 2) - tδ * (2 * sδ * cδ) = -1 := by
              have hc : 𝓼        δ ≠ 0 := hcos_ne
              simp only [sδ, cδ, tδ, 𝕶                      ]
              field_simp [hc]
              nlinarith [𝔈                      δ]
            rw [htrig]; ring
          show ‖𝒜           (α * (𝒜           w) ^ 2) * F (𝒜           w)‖ ≤ C
          rw [norm_mul, 𝒰               , hre_α]
          calc 𝒞        (-r ^ 2 / 2) * ‖F (𝒜           w)‖
              ≤ 𝒞        (-r ^ 2 / 2) *
                  (C₁ * √(2 * π) * 𝒞        ((𝒜           w).im ^ 2 / 2)) := by
                gcongr; exact hF_bound _
            _ = C₁ * √(2 * π) * 𝒞        (-r ^ 2 / 2 + (r * cδ) ^ 2 / 2) := by
                rw [him_exp, mul_left_comm, ← 𝒻           ]
            _ ≤ C₁ * √(2 * π) * 𝒞        0 := by
                gcongr
                have hcos_le : cδ ^ 2 ≤ 1 := by
                  simp only [cδ]
                  nlinarith [𝔈                      δ, sq_nonneg (𝔗        δ)]
                nlinarith [sq_nonneg r]
            _ = C₁ * √(2 * π) := by simp
            _ ≤ C := le_max_right _ _)
        (by simp [harg_pos.le])
        (by simp [harg_le])
      have hexp_eq : 𝒜           ((𝓪        ‖z‖ : ℂ) + (z.arg : ℂ) * I) = z := by
        rw [𝒲              , ← 𝒹                 , 𝔰            (norm_pos_iff.mpr hz_ne)]
        exact 𝕛                              z
      simpa [fδ, α, hexp_eq] using h_pl
    -- Take δ_n → 0⁺
    let δ₀ : ℝ := min (π / 4) (π / 2 - z.arg)
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by linarith)
    let δ : ℕ → ℝ := fun n => δ₀ / (n + 2 : ℝ)
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont : ContinuousAt (fun d : ℝ =>
        ‖𝒜           ((1 + I * (𝓙        d : ℂ)) / 2 * z ^ 2) * F z‖) 0 := by
      have htan : ContinuousAt 𝓙        0 :=
        𝖅.mpr                     (by simp [𝔯            ])
      have h1 : ContinuousAt (fun d : ℝ => (1 + I * (𝓙        d : ℂ)) / 2 * z ^ 2) 0 :=
        (((continuousAt_const.add (continuousAt_const.mul
          (𝒩.continuousAt.comp                         htan))).div_const 2).mul continuousAt_const)
      exact continuous_norm.continuousAt.comp
        ((𝒵.continuousAt.comp                      h1).mul continuousAt_const)
    have hlim : Tendsto (fun n => ‖𝒜           ((1 + I * (𝓙        (δ n) : ℂ)) / 2 * z ^ 2) * F z‖)
        atTop (𝓝 ‖G z‖) := by
      have h0 := hcont.tendsto.comp hδ_tendsto
      have hval : ‖𝒜           ((1 + I * (𝓙        0 : ℂ)) / 2 * z ^ 2) * F z‖ = ‖G z‖ := by
        simp only [G, 𝕵            , 𝒾                  , mul_zero, add_zero]
        congr 2; ring
      rw [hval] at h0
      exact h0
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hδ_lt_δ₀ : δ n < δ₀ := div_lt_self hδ₀_pos (by linarith : (1 : ℝ) < (n + 2 : ℝ))
    exact hK_bound (δ n) (div_pos hδ₀_pos hn_pos)
      (hδ_lt_δ₀.trans_le (min_le_left _ _))
      (by linarith [hδ_lt_δ₀.trans_le (min_le_right _ _)])
  -- Extend from open Quadrant I to closed Quadrant I by continuity
  have hG_quadI : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → ‖G z‖ ≤ C := by
    intro z hzr hzi
    let w : ℕ → ℂ := fun n => z + ((1 / (n + 1 : ℝ) : ℝ) : ℂ) + ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * I
    have hw_tendsto : Tendsto w atTop (𝓝 z) := by
      have hε : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => ((1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        have := 𝒩.continuousAt.tendsto.comp                         hε
        simpa only [𝒬                , 𝒾                  ] using this
      simpa [w] using (tendsto_const_nhds.add h1).add (h1.mul tendsto_const_nhds)
    have hlim : Tendsto (fun n => ‖G (w n)‖) atTop (𝓝 ‖G z‖) :=
      (continuous_norm.comp hG_diff.continuous).continuousAt.tendsto.comp hw_tendsto
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    apply hG_quadI_open
    · simp only [w, 𝓧             , 𝒳                , 𝒴             , 𝓐           , mul_zero,
        𝒸                , 𝓑           , mul_one, sub_self, add_zero]
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    · simp only [w, 𝓷             , 𝒸                , add_zero, 𝓁             , 𝒳                ,
        𝓑           , mul_one, 𝓐           , mul_zero]
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
  -- Extend to all of ℂ by symmetries G(-z) = G(z) and ‖G(conj z)‖ = ‖G z‖
  have hG_all : ∀ z : ℂ, ‖G z‖ ≤ C := by
    intro z
    have hG_neg : ∀ w : ℂ, ‖G (-w)‖ = ‖G w‖ := fun w => by
      simp only [G, neg_sq, hF_even]
    have hG_conj : ∀ w : ℂ, ‖G (starRingEnd ℂ w)‖ = ‖G w‖ := fun w => by
      have h1 : G (starRingEnd ℂ w) = starRingEnd ℂ (G w) := by
        simp only [G, map_mul, ← 𝓲               , map_div₀, map_pow, map_ofNat, hF_conj]
      rw [h1, 𝓚                ]
    rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
    · exact hG_quadI z hre him
    · rw [← hG_conj z]
      exact hG_quadI (starRingEnd ℂ z) (by simpa using hre) (by simp; linarith)
    · rw [← hG_neg z, ← hG_conj (-z)]
      exact hG_quadI (starRingEnd ℂ (-z)) (by simp; linarith) (by simp; linarith)
    · rw [← hG_neg z]
      exact hG_quadI (-z) (by simp; linarith) (by simp; linarith)
  -- Apply Liouville's theorem
  have hG_bounded : Bornology.IsBounded (Set.range G) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hG_all z
  obtain ⟨c₀, hc₀⟩ := hG_diff.exists_const_forall_eq_of_bounded hG_bounded
  have hc₀_val : c₀ = F 0 := by
    have := hc₀ 0
    simpa [G] using this.symm
  intro t
  have ht : G (t : ℂ) = F 0 := by rw [hc₀ (t : ℂ), hc₀_val]
  have hmul : 𝒜           ((t : ℂ) ^ 2 / 2) * F (t : ℂ) = F 0 := ht
  calc F (t : ℂ)
      = 𝒜           (-(t : ℂ) ^ 2 / 2) * (𝒜           ((t : ℂ) ^ 2 / 2) * F (t : ℂ)) := by
        rw [← mul_assoc, ← 𝒲              ]
        have : -((t : ℂ) ^ 2) / 2 + (t : ℂ) ^ 2 / 2 = 0 := by ring
        rw [this, 𝔡               , one_mul]
    _ = F 0 * 𝒜           (-(t : ℂ) ^ 2 / 2) := by rw [hmul, mul_comm]
    _ = (∫ x : ℝ, (h x : ℂ)) * 𝒜           (-(t : ℂ) ^ 2 / 2) := by
        simp [F]

private lemma hardy_fourier_eq_gaussian {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hm : Measurable h)
    (hbound : ∀ x : ℝ, 0 ≤ h x ∧ h x ≤ C₁ * 𝒞        (-x ^ 2 / (2 * a)))
    (hfourier : ∀ t : ℝ, ‖∫ x : ℝ, 𝒜           (I * t * x) * (h x : ℂ)‖ ≤
      C₂ * 𝒞        (-a * t ^ 2 / 2))
    (heven : ∀ t : ℝ,
      (∫ x : ℝ, 𝒜           (I * (-t : ℝ) * x) * (h x : ℂ)) =
        ∫ x : ℝ, 𝒜           (I * t * x) * (h x : ℂ)) :
    ∀ t : ℝ, (∫ x : ℝ, 𝒜           (I * t * x) * (h x : ℂ)) =
      (∫ x : ℝ, (h x : ℂ)) * 𝒜           (-(a : ℂ) * (t : ℂ) ^ 2 / 2) := by
  let s : ℝ := √a
  have hs_pos : 0 < s := 𝕸.mpr             ha
  have hs_sq : s ^ 2 = a := 𝓘            ha.le
  let h₁ : ℝ → ℝ := fun u => s * h (s * u)
  have hchange : ∀ w : ℝ,
      (∫ u : ℝ, 𝒜           (I * (w : ℂ) * (u : ℂ)) * (h₁ u : ℂ)) =
        ∫ x : ℝ, 𝒜           (I * ((w / s : ℝ) : ℂ) * (x : ℂ)) * (h x : ℂ) := by
    intro w
    have hsub := Measure.integral_comp_mul_left
      (fun x : ℝ => 𝒜           (I * ((w / s : ℝ) : ℂ) * (x : ℂ)) * (h x : ℂ)) s
    have hsmul : (|s⁻¹| : ℝ) •
        (∫ x : ℝ, 𝒜           (I * ((w / s : ℝ) : ℂ) * (x : ℂ)) * (h x : ℂ)) =
        ((s⁻¹ : ℝ) : ℂ) * (∫ x : ℝ, 𝒜           (I * ((w / s : ℝ) : ℂ) * (x : ℂ)) * (h x : ℂ)) := by
      rw [abs_of_pos (inv_pos.mpr hs_pos), 𝓈                ]
    rw [hsmul] at hsub
    have h_eq_integrand :
        (fun u : ℝ => 𝒜           (I * (w : ℂ) * (u : ℂ)) * (h₁ u : ℂ)) =
        (fun u : ℝ => (s : ℂ) * (𝒜           (I * ((w / s : ℝ) : ℂ) * ((s * u : ℝ) : ℂ)) * (h (s * u) : ℂ))) := by
      ext u
      simp only [h₁, 𝓃                 , 𝕘                 ]
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hexp : I * (w : ℂ) * (u : ℂ) = I * ((w : ℂ) / (s : ℂ)) * ((s : ℂ) * (u : ℂ)) := by
        field_simp [hsne]
      rw [hexp]; ring
    rw [h_eq_integrand, integral_const_mul, hsub, ← mul_assoc, ← 𝓃                 ,
      mul_inv_cancel₀ hs_pos.ne', 𝔓                 , one_mul]
  have h_one := hardy_fourier_eq_gaussian_one (h := h₁) (C₁ := s * C₁) (C₂ := C₂)
    (mul_nonneg hs_pos.le hC₁) hC₂
    (measurable_const.mul (hm.comp (measurable_const.mul measurable_id)))
    (fun u => by
      refine ⟨mul_nonneg hs_pos.le (hbound (s * u)).1, ?_⟩
      calc s * h (s * u)
          ≤ s * (C₁ * 𝒞        (-(s * u) ^ 2 / (2 * a))) :=
            mul_le_mul_of_nonneg_left (hbound (s * u)).2 hs_pos.le
        _ = s * C₁ * 𝒞        (-u ^ 2 / 2) := by
            have : -(s * u) ^ 2 / (2 * a) = -u ^ 2 / 2 := by
              rw [mul_pow, hs_sq]; field_simp [ha.ne']
            rw [this]; ring)
    (fun w => by
      rw [hchange w]
      have := hfourier (w / s)
      have hsq : -a * (w / s) ^ 2 / 2 = -w ^ 2 / 2 := by
        rw [div_pow, hs_sq]; field_simp [ha.ne']
      rwa [hsq] at this)
    (fun w => by
      rw [hchange (-w), hchange w]
      have : -w / s = -(w / s) := by ring
      rw [this]
      exact heven (w / s))
  intro t
  have h0 := h_one (s * t)
  rw [hchange (s * t)] at h0
  have hst : s * t / s = t := mul_div_cancel_left₀ t hs_pos.ne'
  rw [hst] at h0
  have h0' : (∫ u : ℝ, (h₁ u : ℂ)) = ∫ x : ℝ, (h x : ℂ) := by
    have := hchange 0
    simpa using this
  rw [h0'] at h0
  have hexp : -((s * t : ℝ) : ℂ) ^ 2 / 2 = -(a : ℂ) * (t : ℂ) ^ 2 / 2 := by
    rw [𝓃                 , mul_pow, ← 𝒷                 , hs_sq]; ring
  rwa [hexp] at h0

private lemma hardy_measure_charFun {a : ℝ} (ha : 0 < a) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hle : ν ≤ gaussianReal 0 (𝓅         a ha.le))
    (hfourier : ∀ t : ℝ, ‖charFun ν t‖ ≤ 𝒞        (-a * t ^ 2 / 2))
    (heven : ∀ t : ℝ, charFun ν (-t) = charFun ν t) :
    ∀ t : ℝ, charFun ν t = (ν.real 𝓣        : ℂ) * 𝒜           (-(a : ℂ) * (t : ℂ) ^ 2 / 2) := by
  set v : ℝ≥0 := 𝓅         a ha.le
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg 𝕨             h
    exact ha.ne' this
  set γ : Measure ℝ := gaussianReal 0 v
  have hγ_eq : γ = volume.withDensity (gaussianPDF 0 v) := gaussianReal_of_var_ne_zero 0 hv
  have hac : ν ≪ γ := Measure.absolutelyContinuous_of_le hle
  have hrn_le : ν.rnDeriv γ ≤ᵐ[γ] 1 := Measure.rnDeriv_le_one_of_le hle
  let g : ℝ → ℝ := fun x => min ((ν.rnDeriv γ x).toReal) 1
  let h : ℝ → ℝ := fun x => g x * gaussianPDFReal 0 v x
  have hg_meas : Measurable g := ((Measure.measurable_rnDeriv ν γ).ennreal_toReal).min measurable_const
  have hh_meas : Measurable h := hg_meas.mul (measurable_gaussianPDFReal 0 v)
  have hg_ae : ∀ᵐ x ∂volume, 𝒢              (g x) = ν.rnDeriv γ x := by
    have hγ_ae : ∀ᵐ x ∂(volume.withDensity (gaussianPDF 0 v)), ν.rnDeriv γ x ≤ 1 := by
      rw [← hγ_eq]; exact hrn_le
    rw [ae_withDensity_iff (measurable_gaussianPDF 0 v)] at hγ_ae
    filter_upwards [hγ_ae] with x hx
    have hpos : gaussianPDF 0 v x ≠ 0 := (gaussianPDF_pos 0 hv x).ne'
    have hle1 : ν.rnDeriv γ x ≤ 1 := hx hpos
    have hne_top : ν.rnDeriv γ x ≠ ∞ := ne_top_of_le_ne_top 𝔑                  hle1
    have htoReal : (ν.rnDeriv γ x).toReal ≤ 1 := by
      simpa using 𝕄                   𝔑                  hle1
    simp only [g, min_eq_left htoReal, 𝕊                     hne_top]
  have hν_eq : ν = volume.withDensity (fun x => 𝒢              (h x)) := by
    have h1 : ν = γ.withDensity (ν.rnDeriv γ) := (Measure.withDensity_rnDeriv_eq ν γ hac).symm
    have h2 : γ.withDensity (ν.rnDeriv γ) =
        volume.withDensity (fun x => gaussianPDF 0 v x * ν.rnDeriv γ x) := by
      rw [hγ_eq, ← withDensity_mul _ (measurable_gaussianPDF 0 v) (Measure.measurable_rnDeriv ν _)]
      rfl
    rw [h1, h2]
    refine withDensity_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    rw [← hx, gaussianPDF_def, ← 𝓭                  (gaussianPDFReal_nonneg 0 v x), mul_comm]
  have hchar : ∀ t : ℝ, charFun ν t = ∫ x : ℝ, 𝒜           (I * t * x) * (h x : ℂ) := by
    intro t
    rw [charFun_apply_real, hν_eq]
    have h_int := integral_withDensity_eq_integral_toReal_smul (μ := volume)
      (f := fun x => 𝒢              (h x))
      (g := fun x => 𝒜           ((t : ℂ) * (x : ℂ) * I))
      (Measurable.ennreal_ofReal hh_meas)
      (ae_of_all _ fun x => 𝓋                    )
    rw [h_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hh_nonneg : 0 ≤ h x := mul_nonneg
      (le_min 𝔁                     zero_le_one) (gaussianPDFReal_nonneg 0 v x)
    rw [𝓥                     hh_nonneg, 𝓈                , mul_comm]
    congr 2
    ring
  have h_hardy := hardy_fourier_eq_gaussian ha
    (C₁ := (√(2 * π * a))⁻¹) (C₂ := 1) (h := h)
    (by positivity) zero_le_one hh_meas
    (fun x => by
      have hg0 : 0 ≤ g x := le_min 𝔁                     zero_le_one
      have hg1 : g x ≤ 1 := min_le_right _ _
      refine ⟨mul_nonneg hg0 (gaussianPDFReal_nonneg 0 v x), ?_⟩
      calc g x * gaussianPDFReal 0 v x
          ≤ 1 * gaussianPDFReal 0 v x :=
            mul_le_mul_of_nonneg_right hg1 (gaussianPDFReal_nonneg 0 v x)
        _ = (√(2 * π * a))⁻¹ * 𝒞        (-x ^ 2 / (2 * a)) := by
            simp only [one_mul, gaussianPDFReal, sub_zero, v]; rfl)
    (fun t => by rw [← hchar t]; simpa using hfourier t)
    (fun t => by rw [← hchar (-t), ← hchar t]; exact heven t)
  intro t
  have ht := h_hardy t
  rw [← hchar t] at ht
  have h0 : (∫ x : ℝ, (h x : ℂ)) = (ν.real 𝓣        : ℂ) := by
    have := hchar 0
    rw [charFun_zero] at this
    simpa using this.symm
  rw [h0] at ht
  exact ht

/-! ### Section 2: Cramer's theorem for symmetrized probability measures -/

private lemma cramer_symmetrized {a : ℝ} (ha : 0 < a) {η : Measure ℝ} [IsProbabilityMeasure η]
    (hchar : ∀ t : ℝ, ‖charFun η t‖ ^ 2 = 𝒞        (-a * t ^ 2 / 2)) :
    ∃ m : ℝ, ∀ t : ℝ, charFun η t = 𝒜           (I * (m : ℂ) * (t : ℂ) - (a : ℂ) * (t : ℂ) ^ 2 / 4) := by
  let v : ℝ≥0 := ⟨a, ha.le⟩
  let η_neg : Measure ℝ := η.map (fun x : ℝ => -x)
  have : IsProbabilityMeasure η_neg := Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  -- Step 1: Identify η ∗ η_neg = gaussianReal 0 v
  have hconv_eq : η ∗ η_neg = gaussianReal 0 v := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_conv, charFun_gaussianReal]
    have hneg : charFun η_neg t = starRingEnd ℂ (charFun η t) := by
      rw [← charFun_neg]
      simp only [η_neg, charFun_apply_real]
      rw [integral_map measurable_neg.aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        push_cast; ring_nf
      · fun_prop
    rw [hneg, 𝓆                , ← 𝒷                 , hchar t, 𝒹                 ]
    have hv_coe : (v : ℝ) = a := rfl
    simp only [𝒾                  , mul_zero, zero_mul, zero_sub, hv_coe]
    congr 1
    push_cast; ring
  -- Step 2: Exponential integrability and growth bound on ∫ exp(s*x) dη
  have h_exists_r : ∃ r : ℝ, 0 < r ∧ (1 / 2 : ℝ≥0∞) ≤ η (Icc (-r) r) := by
    have hU : (⋃ n : ℕ, Icc (-(n : ℝ)) (n : ℝ)) = 𝓣        := by
      ext x
      simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have htend : Tendsto (fun n : ℕ => η (Icc (-(n : ℝ)) (n : ℝ))) atTop (𝓝 (η 𝓣       )) := by
      rw [← hU]
      exact tendsto_measure_iUnion_atTop (fun n m hnm x hx => by
        have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [measure_univ] at htend
    have hlt : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
    obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
    refine ⟨(N + 1 : ℝ), by positivity, ?_⟩
    exact hN.le.trans (measure_mono (Icc_subset_Icc (by linarith) (by linarith)))
  obtain ⟨r, hr_pos, hr_meas⟩ := h_exists_r
  have h_mgf_prod : ∀ s : ℝ,
      (∫⁻ x, 𝒢              (𝒞        (s * x)) ∂η) *
        (∫⁻ y, 𝒢              (𝒞        (-s * y)) ∂η) =
        𝒢              (𝒞        (a * s ^ 2 / 2)) := by
    intro s
    have h1 : (∫⁻ x, 𝒢              (𝒞        (s * x)) ∂η) *
        (∫⁻ y, 𝒢              (𝒞        (-s * y)) ∂η) =
        ∫⁻ p : ℝ × ℝ, 𝒢              (𝒞        (s * (p.1 + p.2))) ∂(η.prod η_neg) := by
      have h_inner : ∫⁻ p : ℝ × ℝ, 𝒢              (𝒞        (s * (p.1 + p.2))) ∂(η.prod η_neg) =
          ∫⁻ x, (∫⁻ y, 𝒢              (𝒞        (s * (x + y))) ∂η_neg) ∂η :=
        lintegral_prod _ (by fun_prop)
      rw [h_inner]
      have h_step : ∀ x : ℝ,
          ∫⁻ y, 𝒢              (𝒞        (s * (x + y))) ∂η_neg =
            𝒢              (𝒞        (s * x)) * ∫⁻ y, 𝒢              (𝒞        (-s * y)) ∂η := by
        intro x
        rw [show η_neg = η.map (fun y : ℝ => -y) from rfl,
          lintegral_map (by fun_prop) measurable_neg]
        simp_rw [mul_add, mul_neg, 𝒻           ,
          𝓭                  (𝒿            _).le]
        rw [lintegral_const_mul _ (by fun_prop)]
        simp [neg_mul]
      simp_rw [h_step]
      rw [lintegral_mul_const _ (by fun_prop)]
    rw [h1]
    have h2 : ∫⁻ p : ℝ × ℝ, 𝒢              (𝒞        (s * (p.1 + p.2))) ∂(η.prod η_neg) =
        ∫⁻ u, 𝒢              (𝒞        (s * u)) ∂(η ∗ η_neg) := by
      rw [Measure.conv, lintegral_map (by fun_prop) measurable_add]
    rw [h2, hconv_eq]
    have h_int_g : Integrable (fun u : ℝ => 𝒞        (s * u)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal s
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_g (ae_of_all _ fun u => (𝒿            _).le)]
    have hmgf : ∫ u : ℝ, 𝒞        (s * u) ∂(gaussianReal 0 v) = 𝒞        (a * s ^ 2 / 2) := by
      have hv_coe : (v : ℝ) = a := rfl
      have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) s
      simpa [mgf, hv_coe] using this
    rw [hmgf]
  have h_exp_bound_lintegral : ∀ s : ℝ,
      ∫⁻ x, 𝒢              (𝒞        (s * x)) ∂η ≤
        𝒢              (2 * 𝒞        (a * s ^ 2 / 2 + r * |s|)) := by
    intro s
    have hhalf : 𝒢              (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [𝓹                         zero_lt_two, 𝕍                 , 𝕎                   ]
    have hlow : 𝒢              (1 / 2 * 𝒞        (-(r * |s|))) ≤
        ∫⁻ y, 𝒢              (𝒞        (-s * y)) ∂η := by
      calc 𝒢              (1 / 2 * 𝒞        (-(r * |s|)))
          = 𝒢              (𝒞        (-(r * |s|))) * (1 / 2 : ℝ≥0∞) := by
            rw [mul_comm, 𝓭                  (𝒿            _).le, hhalf]
        _ ≤ 𝒢              (𝒞        (-(r * |s|))) * η (Icc (-r) r) := by gcongr
        _ = ∫⁻ _ in Icc (-r) r, 𝒢              (𝒞        (-(r * |s|))) ∂η :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Icc (-r) r, 𝒢              (𝒞        (-s * y)) ∂η := by
            refine setLIntegral_mono' measurableSet_Icc (fun y hy => ?_)
            apply 𝓛                       
            apply 𝓔.mpr              
            have hy_abs : |y| ≤ r := abs_le.mpr ⟨hy.1, hy.2⟩
            have h1 : |-s * y| ≤ r * |s| := by
              rw [abs_mul, abs_neg, mul_comm]; exact mul_le_mul_of_nonneg_right hy_abs (abs_nonneg s)
            linarith [neg_abs_le (-s * y)]
        _ ≤ ∫⁻ y, 𝒢              (𝒞        (-s * y)) ∂η := setLIntegral_le_lintegral _ _
    have hlow_pos : 0 < 𝒢              (1 / 2 * 𝒞        (-(r * |s|))) :=
      𝕌.mpr                  (by positivity)
    have hlow_ne_top : 𝒢              (1 / 2 * 𝒞        (-(r * |s|))) ≠ ∞ := 𝕏                    
    have hprod := h_mgf_prod s
    have hmul_le : (∫⁻ x, 𝒢              (𝒞        (s * x)) ∂η) *
        𝒢              (1 / 2 * 𝒞        (-(r * |s|))) ≤
        𝒢              (𝒞        (a * s ^ 2 / 2)) := by
      rw [← hprod]
      gcongr
    calc ∫⁻ x, 𝒢              (𝒞        (s * x)) ∂η
        ≤ 𝒢              (𝒞        (a * s ^ 2 / 2)) /
            𝒢              (1 / 2 * 𝒞        (-(r * |s|))) :=
          𝕒                         (Or.inl hlow_pos.ne') (Or.inl hlow_ne_top) |>.mpr hmul_le
      _ = 𝒢              (𝒞        (a * s ^ 2 / 2) / (1 / 2 * 𝒞        (-(r * |s|)))) :=
          (𝓹                         (by positivity)).symm
      _ = 𝒢              (2 * 𝒞        (a * s ^ 2 / 2 + r * |s|)) := by
          congr 1
          rw [𝒻           , 𝕿           ]
          field_simp [(𝒿            _).ne']
  have h_exp_int : ∀ s : ℝ, Integrable (fun x : ℝ => 𝒞        (s * x)) η := by
    intro s
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    have h_eq : ∀ x : ℝ, (‖𝒞        (s * x)‖ₑ) = 𝒢              (𝒞        (s * x)) := fun x => by
      rw [𝔙                    (𝒿            _).le]
    simp_rw [h_eq]
    exact lt_of_le_of_lt (h_exp_bound_lintegral s) 𝓋                    
  have h_exp_bound : ∀ s : ℝ, ∫ x, 𝒞        (s * x) ∂η ≤
      2 * 𝒞        (a * s ^ 2 / 2 + r * |s|) := by
    intro s
    have h := h_exp_bound_lintegral s
    rw [← ofReal_integral_eq_lintegral_ofReal (h_exp_int s) (ae_of_all _ fun x => (𝒿            _).le)] at h
    exact (𝓴                            (by positivity)).mp h
  -- Step 3: Entire extension φ(z) = ∫ exp(I * z * x) dη(x)
  let φ : ℂ → ℂ := fun z => ∫ x : ℝ, 𝒜           (I * z * (x : ℂ)) ∂η
  have hφ_int : ∀ z : ℂ, Integrable (fun x : ℝ => 𝒜           (I * z * (x : ℂ))) η := by
    intro z
    refine Integrable.mono' (h_exp_int (-z.im)) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [𝒰               ]
    have hre : (I * z * (x : ℂ)).re = -z.im * x := by simp [𝒴             , 𝓁             ]
    rw [hre]
  have hφ_bound : ∀ z : ℂ, ‖φ z‖ ≤ 2 * 𝒞        (a * ‖z‖ ^ 2 / 2 + r * ‖z‖) := by
    intro z
    calc ‖φ z‖
        ≤ ∫ x, ‖𝒜           (I * z * (x : ℂ))‖ ∂η := norm_integral_le_integral_norm _
      _ = ∫ x, 𝒞        (-z.im * x) ∂η := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [𝒰               ]
          have hre : (I * z * (x : ℂ)).re = -z.im * x := by simp [𝒴             , 𝓁             ]
          rw [hre]
      _ ≤ 2 * 𝒞        (a * (-z.im) ^ 2 / 2 + r * |-z.im|) := h_exp_bound (-z.im)
      _ ≤ 2 * 𝒞        (a * ‖z‖ ^ 2 / 2 + r * ‖z‖) := by
          have him : |z.im| ≤ ‖z‖ := 𝓉                      z
          have hsq : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
            nlinarith [him, abs_nonneg z.im, sq_abs z.im, norm_nonneg z]
          rw [neg_sq, abs_neg]
          gcongr
  have hφ_diff : Differentiable ℂ φ := by
    intro z₀
    let R : ℝ := |z₀.im| + 1
    let bound : ℝ → ℝ := fun x => 𝒞        ((R + 1) * x) + 𝒞        (-(R + 1) * x)
    have hbound_int : Integrable bound η := (h_exp_int (R + 1)).add (h_exp_int (-(R + 1)))
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z x => 𝒜           (I * z * (x : ℂ)))
      (F' := fun z x => (I * (x : ℂ)) * 𝒜           (I * z * (x : ℂ)))
      (bound := bound)
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z => (hφ_int z).aestronglyMeasurable)
      (hφ_int z₀)
      (by fun_prop)
      (ae_of_all _ fun x z hz => by
        have hzim : |z.im| ≤ R := by
          have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have him : |z.im - z₀.im| ≤ 1 := by
            calc |z.im - z₀.im| = |(z - z₀).im| := by simp
              _ ≤ ‖z - z₀‖ := 𝓉                      _
              _ ≤ 1 := hdist.le
          linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
        have hre : (I * z * (x : ℂ)).re = -z.im * x := by simp [𝒴             , 𝓁             ]
        rw [norm_mul, norm_mul, 𝓶             , one_mul, 𝒯                , 𝒦               ,
          𝒰               , hre]
        have h1 : |x| ≤ 𝒞        |x| := by linarith [𝔜                   |x|]
        have h2 : -z.im * x ≤ R * |x| := by
          calc -z.im * x ≤ |-z.im * x| := le_abs_self _
            _ = |z.im| * |x| := by rw [abs_mul, abs_neg]
            _ ≤ R * |x| := mul_le_mul_of_nonneg_right hzim (abs_nonneg x)
        calc |x| * 𝒞        (-z.im * x)
            ≤ 𝒞        |x| * 𝒞        (R * |x|) := by gcongr
          _ = 𝒞        ((R + 1) * |x|) := by rw [← 𝒻           ]; ring_nf
          _ ≤ 𝒞        ((R + 1) * x) + 𝒞        (-(R + 1) * x) := by
              rcases le_total 0 x with hx | hx
              · rw [abs_of_nonneg hx]; linarith [𝒿            (-(R + 1) * x)]
              · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
                linarith [𝒿            ((R + 1) * x)])
      hbound_int
      (ae_of_all _ fun x z _ => by
        have h1 : HasDerivAt (fun w : ℂ => I * w * (x : ℂ)) (I * (x : ℂ)) z := by
          simpa [mul_assoc] using ((hasDerivAt_id z).const_mul I).mul_const (x : ℂ)
        simpa [mul_comm] using h1.cexp)
    exact hdiff.2.differentiableAt
  have hφ_real : ∀ t : ℝ, φ (t : ℂ) = charFun η t := by
    intro t
    simp only [φ, charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    congr 1; ring
  have hφ_zero : φ 0 = 1 := by
    simpa [charFun_zero] using hφ_real 0
  have hφ_prod : ∀ z : ℂ, φ z * φ (-z) = 𝒜           (-(a : ℂ) * z ^ 2 / 2) := by
    refine entire_eq_of_eq_on_real
      (hφ_diff.mul (hφ_diff.comp differentiable_neg))
      (𝓂.comp                          (((differentiable_const _).mul (differentiable_id.pow 2)).div_const 2))
      ?_
    intro t
    have h1 : φ (t : ℂ) = charFun η t := hφ_real t
    have h2 : φ (-(t : ℂ)) = starRingEnd ℂ (charFun η t) := by
      rw [← 𝔔                 , hφ_real (-t), charFun_neg]
    rw [h1, h2, 𝓆                , ← 𝒷                 , hchar t, 𝒹                 ]
    push_cast; ring
  have hφ_ne_zero : ∀ z : ℂ, φ z ≠ 0 := by
    intro z hz
    have := hφ_prod z
    rw [hz, zero_mul] at this
    exact 𝔊                   _ this.symm
  -- Step 4: Global holomorphic logarithm g with φ = exp ∘ g and g 0 = 0
  have hlog_diff : Differentiable ℂ (fun z => deriv φ z / φ z) :=
    (hφ_diff.deriv).div hφ_diff hφ_ne_zero
  obtain ⟨g, hg0, hg_deriv⟩ := hlog_diff.isExactOn_univ.with_val_at 0 0
  have hg_diff : Differentiable ℂ g := fun z => (hg_deriv z (mem_univ z)).differentiableAt
  have hφ_eq_exp : ∀ z : ℂ, φ z = 𝒜           (g z) := by
    let q : ℂ → ℂ := fun z => φ z * 𝒜           (-g z)
    have hq_deriv : ∀ z : ℂ, HasDerivAt q 0 z := by
      intro z
      have h1 : HasDerivAt φ (deriv φ z) z := (hφ_diff z).hasDerivAt
      have h2 : HasDerivAt (fun w => 𝒜           (-g w))
          (𝒜           (-g z) * -(deriv φ z / φ z)) z :=
        ((hg_deriv z (mem_univ z)).neg).cexp
      have h3 := h1.mul h2
      have hzero : deriv φ z * 𝒜           (-g z) +
          φ z * (𝒜           (-g z) * -(deriv φ z / φ z)) = 0 := by
        have hne := hφ_ne_zero z
        field_simp [hne]
        ring
      rwa [hzero] at h3
    have hq_diff : Differentiable ℂ q := fun z => (hq_deriv z).differentiableAt
    have hq_const : ∀ z : ℂ, q z = q 0 := fun z =>
      is_const_of_deriv_eq_zero hq_diff (fun w => (hq_deriv w).deriv) z 0
    intro z
    have hqz : φ z * 𝒜           (-g z) = 1 := by
      change q z = 1
      rw [hq_const z]
      simp [q, hφ_zero, hg0]
    calc φ z = (φ z * 𝒜           (-g z)) * 𝒜           (g z) := by
          rw [mul_assoc, ← 𝒲              , neg_add_cancel, 𝔡               , mul_one]
      _ = 𝒜           (g z) := by rw [hqz, one_mul]
  -- Step 5: Borel-Caratheodory + Cauchy estimate => iteratedDeriv 3 g = 0 => g is quadratic
  let C : ℝ := max 1 (𝓪        2 + r + a / 2)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_re_le : ∀ z : ℂ, (g z).re ≤ C * (1 + ‖z‖ ^ 2) := by
    intro z
    have h1 : 𝒞        (g z).re ≤ 2 * 𝒞        (a * ‖z‖ ^ 2 / 2 + r * ‖z‖) := by
      rw [← 𝒰               , ← hφ_eq_exp z]
      exact hφ_bound z
    have h2 : 𝒞        (g z).re ≤ 𝒞        (𝓪        2 + (a * ‖z‖ ^ 2 / 2 + r * ‖z‖)) := by
      rw [𝒻           , 𝔰            (by norm_num : (0 : ℝ) < 2)]
      exact h1
    have h3 : (g z).re ≤ 𝓪        2 + a * ‖z‖ ^ 2 / 2 + r * ‖z‖ := by
      linarith [𝓔.mp               h2]
    have hnorm : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    have hlog2 : 0 ≤ 𝓪        2 := 𝕽               (by norm_num)
    have hC1 : 𝓪        2 + r + a / 2 ≤ C := le_max_right _ _
    nlinarith [sq_nonneg ‖z‖]
  have hg_norm_ball : ∀ (R : ℝ) (z : ℂ), 1 ≤ R → ‖z‖ ≤ R →
      ‖g z‖ ≤ 2 * (C * (1 + 4 * R ^ 2)) := by
    intro R z hR hz
    have hM_pos : 0 < C * (1 + 4 * R ^ 2) := by positivity
    have hbc := 𝕣                              (f := g) (M := C * (1 + 4 * R ^ 2))
      (R := 2 * R) (z := z) hM_pos hg_diff.differentiableOn
      (fun w hw => by
        simp only [mem_ofPred_eq]
        have hwR : ‖w‖ < 2 * R := by simpa [Metric.mem_ball, dist_zero_right] using hw
        calc (g w).re ≤ C * (1 + ‖w‖ ^ 2) := hg_re_le w
          _ ≤ C * (1 + (2 * R) ^ 2) := by
              gcongr
          _ = C * (1 + 4 * R ^ 2) := by ring)
      (by linarith) (by simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖z‖ < 2 * R))
      hg0
    have hfrac : ‖z‖ / (2 * R - ‖z‖) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    calc ‖g z‖ ≤ 2 * (C * (1 + 4 * R ^ 2)) * ‖z‖ / (2 * R - ‖z‖) := hbc
      _ = 2 * (C * (1 + 4 * R ^ 2)) * (‖z‖ / (2 * R - ‖z‖)) := by ring
      _ ≤ 2 * (C * (1 + 4 * R ^ 2)) * 1 := by gcongr
      _ = 2 * (C * (1 + 4 * R ^ 2)) := mul_one _
  have hg_deriv3_zero : ∀ c : ℂ, iteratedDeriv 3 g c = 0 := by
    intro c
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    have htend : Tendsto (fun R : ℝ => (𝔃             3 : ℝ) * (2 * (C * (1 + 4 * (2 * R) ^ 2))) / R ^ 3)
        atTop (𝓝 0) := by
      have hrew : ∀ᶠ R : ℝ in atTop,
          (𝔃             3 : ℝ) * (2 * (C * (1 + 4 * (2 * R) ^ 2))) / R ^ 3 =
            (12 * C) * (R ^ 3)⁻¹ + (192 * C) * R⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have h3 : (𝔃             3 : ℝ) = 6 := by norm_num
        rw [h3]
        field_simp [hR.ne']
        ring
      rw [tendsto_congr' hrew]
      have h1 : Tendsto (fun R : ℝ => (12 * C) * (R ^ 3)⁻¹) atTop (𝓝 0) := by
        have h1' : Tendsto (fun R : ℝ => (12 * C) * (R ^ 3)⁻¹) atTop (𝓝 ((12 * C) * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0)))
        simpa using h1'
      have h2 : Tendsto (fun R : ℝ => (192 * C) * R⁻¹) atTop (𝓝 0) := by
        have h2' : Tendsto (fun R : ℝ => (192 * C) * R⁻¹) atTop (𝓝 ((192 * C) * 0)) :=
          tendsto_const_nhds.mul tendsto_inv_atTop_zero
        simpa using h2'
      simpa using h1.add h2
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (max 1 ‖c‖)] with R hR
    have hR1 : 1 ≤ R := (le_max_left 1 ‖c‖).trans hR
    have hRc : ‖c‖ ≤ R := (le_max_right 1 ‖c‖).trans hR
    exact 𝕜                                                          3 (by linarith)
      hg_diff.diffContOnCl (fun z hz => by
        have hzc : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hz2R : ‖z‖ ≤ 2 * R := by
          calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
            _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
            _ = R + ‖c‖ := by rw [hzc]
            _ ≤ 2 * R := by linarith
        exact hg_norm_ball (2 * R) z (by linarith) hz2R)
  -- Integrate iteratedDeriv 3 g = 0 three times
  have hg_d1_diff : Differentiable ℂ (deriv g) := hg_diff.deriv
  have hg_d2_diff : Differentiable ℂ (deriv (deriv g)) := hg_d1_diff.deriv
  have hg_d2_deriv_zero : ∀ z : ℂ, deriv (deriv (deriv g)) z = 0 := by
    intro z
    have := hg_deriv3_zero z
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using this
  let c₂ : ℂ := deriv (deriv g) 0 / 2
  have hg_d2_const : ∀ z : ℂ, deriv (deriv g) z = 2 * c₂ := by
    intro z
    have := is_const_of_deriv_eq_zero hg_d2_diff hg_d2_deriv_zero z 0
    simp only [c₂]
    linear_combination this
  let c₁ : ℂ := deriv g 0
  have hg_d1_lin : ∀ z : ℂ, deriv g z = c₁ + 2 * c₂ * z := by
    intro z
    let p : ℂ → ℂ := fun w => deriv g w - 2 * c₂ * w
    have hp_diff : Differentiable ℂ p := hg_d1_diff.sub ((differentiable_const _).mul differentiable_id)
    have hp_deriv : ∀ w : ℂ, deriv p w = 0 := by
      intro w
      have h1 : HasDerivAt (fun u => deriv g u) (2 * c₂) w := by
        rw [← hg_d2_const w]; exact (hg_d1_diff w).hasDerivAt
      have h2 : HasDerivAt (fun u => 2 * c₂ * u) (2 * c₂) w := by
        simpa using (hasDerivAt_id w).const_mul (2 * c₂)
      have h3 : HasDerivAt (fun u => deriv g u - 2 * c₂ * u) (2 * c₂ - 2 * c₂) w := h1.sub h2
      rw [sub_self] at h3
      exact h3.deriv
    have := is_const_of_deriv_eq_zero hp_diff hp_deriv z 0
    simp only [p, mul_zero, sub_zero] at this
    linear_combination this
  have hg_quad : ∀ z : ℂ, g z = c₁ * z + c₂ * z ^ 2 := by
    intro z
    let p : ℂ → ℂ := fun w => g w - (c₁ * w + c₂ * w ^ 2)
    have hp_diff : Differentiable ℂ p :=
      hg_diff.sub (((differentiable_const _).mul differentiable_id).add
        ((differentiable_const _).mul (differentiable_id.pow 2)))
    have hp_deriv : ∀ w : ℂ, deriv p w = 0 := by
      intro w
      have h1 : HasDerivAt g (c₁ + 2 * c₂ * w) w := by
        rw [← hg_d1_lin w]; exact (hg_diff w).hasDerivAt
      have h2 : HasDerivAt (fun u => c₁ * u + c₂ * u ^ 2) (c₁ + 2 * c₂ * w) w := by
        have ha1 : HasDerivAt (fun u => c₁ * u) c₁ w := by simpa using (hasDerivAt_id w).const_mul c₁
        have ha2 : HasDerivAt (fun u => c₂ * u ^ 2) (2 * c₂ * w) w := by
          have hpow : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w) w := by
            simpa using (hasDerivAt_pow 2 w)
          have hmul := hpow.const_mul c₂
          have heq : c₂ * (2 * w) = 2 * c₂ * w := by ring
          rwa [heq] at hmul
        exact ha1.add ha2
      have h3 : HasDerivAt (fun u => g u - (c₁ * u + c₂ * u ^ 2))
          ((c₁ + 2 * c₂ * w) - (c₁ + 2 * c₂ * w)) w := h1.sub h2
      rw [sub_self] at h3
      exact h3.deriv
    have := is_const_of_deriv_eq_zero hp_diff hp_deriv z 0
    simp only [p, hg0, mul_zero, zero_pow two_ne_zero, add_zero, sub_zero] at this
    linear_combination this
  -- Step 6: Determine c₂ = -a/4 and c₁.re = 0
  have hc₂_eq : c₂ = -(a : ℂ) / 4 := by
    let α : ℂ := 2 * c₂ + (a : ℂ) / 2
    have hα_exp : ∀ z : ℂ, 𝒜           (α * z ^ 2) = 1 := by
      intro z
      have h1 : 𝒜           (2 * c₂ * z ^ 2) = 𝒜           (-(a : ℂ) * z ^ 2 / 2) := by
        have hp := hφ_prod z
        rw [hφ_eq_exp z, hφ_eq_exp (-z), ← 𝒲              , hg_quad z, hg_quad (-z)] at hp
        convert hp using 2; ring
      calc 𝒜           (α * z ^ 2)
          = 𝒜           (2 * c₂ * z ^ 2) * 𝒜           ((a : ℂ) * z ^ 2 / 2) := by
            rw [← 𝒲              ]; congr 1; simp only [α]; ring
        _ = 𝒜           (-(a : ℂ) * z ^ 2 / 2) * 𝒜           ((a : ℂ) * z ^ 2 / 2) := by rw [h1]
        _ = 1 := by rw [← 𝒲              ]; ring_nf; simp
    have hα_zero : α = 0 := by
      by_contra hne
      let t : ℝ := 1 / (‖α‖ + 1)
      have ht_pos : 0 < t := by positivity
      have hnorm_lt : ‖α * ((t : ℂ) ^ 2)‖ < 2 * π := by
        rw [norm_mul, norm_pow, 𝒯                , 𝒦               , abs_of_pos ht_pos]
        have hle1 : ‖α‖ * t ^ 2 < 1 := by
          have h1 : ‖α‖ < ‖α‖ + 1 := by linarith
          have h2 : t ≤ 1 := div_le_one_of_le₀ (by linarith [norm_nonneg α]) (by positivity)
          calc ‖α‖ * t ^ 2 = (‖α‖ * t) * t := by ring
            _ < 1 * 1 := by
              have hlt1 : ‖α‖ * t < 1 := by
                simp only [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
              nlinarith [mul_nonneg (norm_nonneg α) ht_pos.le]
            _ = 1 := one_mul 1
        linarith [𝕼               ]
      obtain ⟨k, hk⟩ := 𝕟.mp                      (hα_exp (t : ℂ))
      have hk_norm : (|k| : ℝ) * (2 * π) < 2 * π := by
        have hEq : ‖α * (t : ℂ) ^ 2‖ = (|k| : ℝ) * (2 * π) := by
          rw [hk, norm_mul, norm_mul, norm_mul, 𝕝                   , 𝕚                 ,
            𝒯                , 𝒦               , abs_of_pos 𝓫          , 𝓶             , mul_one]
        linarith
      have hk_lt_one : (|k| : ℝ) < 1 := by
        nlinarith [𝓫          ]
      have hk0 : k = 0 := by
        have : |k| < 1 := by exact_mod_cast hk_lt_one
        have := abs_lt.mp this
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hk
      have ht_ne : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht_pos.ne')
      exact hne ((mul_eq_zero.mp hk).resolve_right ht_ne)
    simp only [α] at hα_zero
    linear_combination hα_zero / 2
  have hc₁_re : c₁.re = 0 := by
    have h1 := hchar 1
    rw [← hφ_real 1, 𝔓                 , hφ_eq_exp 1, hg_quad 1, hc₂_eq, 𝒰               ] at h1
    have hre : (c₁ * 1 + -(a : ℂ) / 4 * 1 ^ 2).re = c₁.re - a / 4 := by
      simp [𝕠                   , sub_eq_add_neg]; ring
    rw [hre, ← 𝔫               ] at h1
    have hlin : (2 : ℝ) * (c₁.re - a / 4) = -a * 1 ^ 2 / 2 := by
      have := 𝖀                  h1
      simpa using this
    linarith
  set m : ℝ := c₁.im
  refine ⟨m, fun t => ?_⟩
  rw [← hφ_real t, hφ_eq_exp t, hg_quad t, hc₂_eq]
  congr 1
  have hc₁_eq : c₁ = I * (m : ℂ) := by
    apply 𝕞           <;> simp [hc₁_re, m]
  rw [hc₁_eq]
  ring

/-! ### Section 3: Exchangeability on path space, empirical limits, and product identity -/

private def IsFinitePerm (τ : Equiv.Perm ℕ) : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, M ≤ n → τ n = n

private lemma isFinitePerm_one : IsFinitePerm (1 : Equiv.Perm ℕ) :=
  ⟨0, fun _ _ => rfl⟩

private lemma isFinitePerm_swap (a b : ℕ) : IsFinitePerm (Equiv.swap a b) :=
  ⟨max a b + 1, fun n hn => Equiv.swap_apply_of_ne_of_ne
    (by omega) (by omega)⟩

private lemma isFinitePerm_mul {τ₁ τ₂ : Equiv.Perm ℕ}
    (h₁ : IsFinitePerm τ₁) (h₂ : IsFinitePerm τ₂) : IsFinitePerm (τ₁ * τ₂) := by
  obtain ⟨M₁, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂⟩ := h₂
  refine ⟨max M₁ M₂, fun n hn => ?_⟩
  rw [Equiv.Perm.mul_apply, hM₂ n (le_trans (le_max_right _ _) hn),
    hM₁ n (le_trans (le_max_left _ _) hn)]

private lemma isFinitePerm_symm {τ : Equiv.Perm ℕ} (hτ : IsFinitePerm τ) :
    IsFinitePerm τ.symm := by
  obtain ⟨M, hM⟩ := hτ
  refine ⟨M, fun n hn => ?_⟩
  have := hM n hn
  simpa using congrArg τ.symm this.symm

private def permMeasEquiv (τ : Equiv.Perm ℕ) : (ℕ → ℝ) ≃ᵐ (ℕ → ℝ) where
  toFun x := x ∘ τ
  invFun x := x ∘ τ.symm
  left_inv x := by ext n; simp
  right_inv x := by ext n; simp
  measurable_toFun := measurable_pi_lambda _ (fun i => measurable_pi_apply (τ i))
  measurable_invFun := measurable_pi_lambda _ (fun i => measurable_pi_apply (τ.symm i))

private lemma exists_finitePerm_of_injective :
    ∀ (k : ℕ) (j : Fin k → ℕ), 𝒶                  j →
      ∃ τ : Equiv.Perm ℕ, IsFinitePerm τ ∧ ∀ r : Fin k, τ r.1 = j r := by
  intro k
  induction k with
  | zero =>
    intro j _
    exact ⟨1, isFinitePerm_one, fun r => Fin.elim0 r⟩
  | succ k ih =>
    intro j hj
    have hj' : 𝒶                  (fun r : Fin k => j r.castSucc) :=
      fun a b hab => Fin.castSucc_injective k (hj hab)
    obtain ⟨τ₁, hτ₁, hτ₁_eq⟩ := ih (fun r : Fin k => j r.castSucc) hj'
    let a : ℕ := τ₁.symm (j (Fin.last k))
    have ha_ge : k ≤ a := by
      by_contra hlt
      push Not at hlt
      have h1 : τ₁ a = j ⟨a, 𝔬                 hlt⟩ := by
        simpa using hτ₁_eq ⟨a, hlt⟩
      have h2 : τ₁ a = j (Fin.last k) := by simp [a]
      have h3 : (⟨a, 𝔬                 hlt⟩ : Fin (k + 1)) = Fin.last k :=
        hj (h1.symm.trans h2)
      have h4 : a = k := congrArg Fin.val h3
      omega
    refine ⟨τ₁ * Equiv.swap k a, isFinitePerm_mul hτ₁ (isFinitePerm_swap k a), fun r => ?_⟩
    rw [Equiv.Perm.mul_apply]
    by_cases hr : r.1 < k
    · have hne_k : r.1 ≠ k := ne_of_lt hr
      have hne_a : r.1 ≠ a := by omega
      rw [Equiv.swap_apply_of_ne_of_ne hne_k hne_a]
      have hEq : r = (⟨r.1, hr⟩ : Fin k).castSucc := by ext; rfl
      rw [hEq]
      exact hτ₁_eq ⟨r.1, hr⟩
    · have hrk : r.1 = k := by omega
      have hEq : r = Fin.last k := by ext; exact hrk
      rw [hrk, Equiv.swap_apply_left, hEq]
      simp [a]

private lemma measurePreserving_perm_of_exchangeable
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ν.map (fun x (i : Fin n) => x (σ i)) = ν.map (fun x (i : Fin n) => x i))
    {τ : Equiv.Perm ℕ} (hτ : IsFinitePerm τ) :
    MeasurePreserving (permMeasEquiv τ) ν ν := by
  have hmeas : Measurable (permMeasEquiv τ) := (permMeasEquiv τ).measurable
  refine ⟨hmeas, ?_⟩
  obtain ⟨M, hM⟩ := hτ
  have hτ_lt : ∀ n : ℕ, n < M → τ n < M := by
    intro n hn
    by_contra hge
    push Not at hge
    have h1 : τ (τ n) = τ n := hM (τ n) hge
    have h2 : τ n = n := τ.injective h1
    omega
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro s hs
    rw [measurableCylinders_nat] at hs
    simp only [mem_iUnion, mem_singleton_iff] at hs
    obtain ⟨a, S, hSm, rfl⟩ := hs
    let N : ℕ := max M (a + 1)
    have hN_ge : M ≤ N := le_max_left _ _
    have ha_lt : a < N := lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_right _ _)
    have hτ_ltN : ∀ n : ℕ, n < N → τ n < N := by
      intro n hn
      by_cases hlt : n < M
      · exact lt_of_lt_of_le (hτ_lt n hlt) hN_ge
      · push Not at hlt; rw [hM n hlt]; exact hn
    have hτ_symm_ltN : ∀ n : ℕ, n < N → τ.symm n < N := by
      intro n hn
      by_contra hge
      push Not at hge
      have h1 : τ (τ.symm n) = τ.symm n := hM (τ.symm n) (le_trans hN_ge hge)
      simp only [Equiv.apply_symm_apply] at h1
      omega
    let σ : Equiv.Perm (Fin N) :=
      { toFun := fun i => ⟨τ i.1, hτ_ltN i.1 i.2⟩
        invFun := fun i => ⟨τ.symm i.1, hτ_symm_ltN i.1 i.2⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp }
    let proj : (Fin N → ℝ) → (∀ i : 𝔘          a, ℝ) :=
      fun y i => y ⟨i.1, lt_of_le_of_lt (𝕲.mp              i.2) ha_lt⟩
    have hproj_meas : Measurable proj :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have hcyl_eq : cylinder (𝔘          a) S =
        (fun x : ℕ → ℝ => fun i : Fin N => x i.1) ⁻¹' (proj ⁻¹' S) := by
      ext x
      simp only [mem_preimage, cylinder, proj]
      rfl
    have hpre_eq : (permMeasEquiv τ) ⁻¹' cylinder (𝔘          a) S =
        (fun x : ℕ → ℝ => fun i : Fin N => x (σ i).1) ⁻¹' (proj ⁻¹' S) := by
      ext x
      simp only [mem_preimage, permMeasEquiv, Equiv.coe_fn_mk, cylinder, proj, σ]
      rfl
    rw [Measure.map_apply hmeas hSm.cylinder, hpre_eq, hcyl_eq]
    have hprojS : MeasurableSet (proj ⁻¹' S) := hproj_meas hSm
    have hmeas1 : Measurable (fun x : ℕ → ℝ => fun i : Fin N => x (σ i).1) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have hmeas2 : Measurable (fun x : ℕ → ℝ => fun i : Fin N => x i.1) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    rw [← Measure.map_apply hmeas1 hprojS, ← Measure.map_apply hmeas2 hprojS, hexch N σ]
  · rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ]

private noncomputable def empAvg (N : ℕ) (f : ℝ → ℂ) (x : ℕ → ℝ) : ℂ :=
  ((N : ℝ) : ℂ)⁻¹ * ∑ j ∈ 𝒥            N, f (x j)

private def empCauchySet (f : ℝ → ℂ) : Set (ℕ → ℝ) :=
  ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
    {x : ℕ → ℝ | ‖empAvg (2 ^ m) f x - empAvg (2 ^ n) f x‖ ≤ 1 / (k + 1 : ℝ)}

private noncomputable def empLim (f : ℝ → ℂ) (x : ℕ → ℝ) : ℂ := by
  classical
  exact if x ∈ empCauchySet f then Filter.limUnder atTop (fun m => empAvg (2 ^ m) f x) else 0

private lemma measurable_empAvg {N : ℕ} {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (empAvg N f) := by
  unfold empAvg
  refine measurable_const.mul (𝔅                     _ fun j _ => hf.comp (measurable_pi_apply j))

private lemma mem_empCauchySet_iff {f : ℝ → ℂ} {x : ℕ → ℝ} :
    x ∈ empCauchySet f ↔ CauchySeq (fun m => empAvg (2 ^ m) f x) := by
  rw [Metric.cauchySeq_iff]
  simp only [empCauchySet, mem_iInter, mem_iUnion, mem_ofPred_eq, dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (hN m hm n hn) hk⟩
  · intro h k
    have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    obtain ⟨N, hN⟩ := h (1 / (k + 1 : ℝ)) hε
    exact ⟨N, fun m hm n hn => (hN m hm n hn).le⟩

private lemma measurableSet_empCauchySet {f : ℝ → ℂ} (hf : Measurable f) :
    MeasurableSet (empCauchySet f) := by
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((measurable_empAvg hf).sub (measurable_empAvg hf)).norm measurable_const

private lemma measurable_empLim {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (empLim f) := by
  classical
  let g : ℕ → (ℕ → ℝ) → ℂ := fun m => (empCauchySet f).indicator (empAvg (2 ^ m) f)
  have hg_meas : ∀ m, Measurable (g m) := fun m =>
    (measurable_empAvg hf).indicator (measurableSet_empCauchySet hf)
  have hg_tendsto : Tendsto g atTop (𝓝 (empLim f)) := by
    rw [tendsto_pi_nhds]
    intro x
    by_cases hx : x ∈ empCauchySet f
    · simp only [g, 𝓒                    hx, empLim, if_pos hx]
      have hc : CauchySeq (fun m => empAvg (2 ^ m) f x) := mem_empCauchySet_iff.mp hx
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
      rw [hl.limUnder_eq]
      exact hl
    · simp only [g, 𝔇                       hx, empLim, if_neg hx]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hg_meas hg_tendsto

private lemma empAvg_perm_eq {f : ℝ → ℂ} {τ : Equiv.Perm ℕ} {M N : ℕ}
    (hM : ∀ n, M ≤ n → τ n = n) (hMN : M ≤ N) (x : ℕ → ℝ) :
    empAvg N f (x ∘ τ) = empAvg N f x := by
  unfold empAvg
  congr 1
  refine 𝕭              (fun j _ => τ j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [𝓌               ] at hj ⊢
    by_cases hlt : j < M
    · by_contra hge
      push Not at hge
      have h1 : τ (τ j) = τ j := hM (τ j) (le_trans hMN hge)
      have h2 : τ j = j := τ.injective h1
      omega
    · push Not at hlt; rw [hM j hlt]; exact hj
  · intro j₁ _ j₂ _ h; exact τ.injective h
  · intro b hb
    rw [𝓌               ] at hb
    refine ⟨τ.symm b, ?_, by simp⟩
    rw [𝓌               ]
    by_contra hge
    push Not at hge
    have h1 : τ (τ.symm b) = τ.symm b := hM (τ.symm b) (le_trans hMN hge)
    simp only [Equiv.apply_symm_apply] at h1
    omega
  · intro j _; rfl

private lemma empLim_perm_eq {f : ℝ → ℂ} {τ : Equiv.Perm ℕ} (hτ : IsFinitePerm τ) (x : ℕ → ℝ) :
    empLim f (x ∘ τ) = empLim f x := by
  classical
  obtain ⟨M, hM⟩ := hτ
  have hev : (fun m => empAvg (2 ^ m) f (x ∘ τ)) =ᶠ[atTop] (fun m => empAvg (2 ^ m) f x) := by
    filter_upwards [eventually_ge_atTop M] with m hm
    have hMN : M ≤ 2 ^ m := le_trans hm (𝔣.le                  )
    exact empAvg_perm_eq hM hMN x
  have hc_iff : x ∘ τ ∈ empCauchySet f ↔ x ∈ empCauchySet f := by
    rw [mem_empCauchySet_iff, mem_empCauchySet_iff]
    constructor
    · intro hc
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
      exact (hl.congr' hev).cauchySeq
    · intro hc
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
      exact (hl.congr' hev.symm).cauchySeq
  by_cases hx : x ∈ empCauchySet f
  · have hx' : x ∘ τ ∈ empCauchySet f := hc_iff.mpr hx
    simp only [empLim, if_pos hx, if_pos hx']
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (mem_empCauchySet_iff.mp hx)
    rw [hl.limUnder_eq, (hl.congr' hev.symm).limUnder_eq]
  · have hx' : x ∘ τ ∉ empCauchySet f := fun h => hx (hc_iff.mp h)
    simp only [empLim, if_neg hx, if_neg hx']

private lemma empAvg_norm_le {N : ℕ} {f : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ y, ‖f y‖ ≤ B) (x : ℕ → ℝ) : ‖empAvg N f x‖ ≤ B := by
  by_cases hN : N = 0
  · simp [empAvg, hN, hB]
  · unfold empAvg
    rw [norm_mul, norm_inv, 𝒯                , 𝒦               , abs_of_nonneg (𝓖               N)]
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ 𝒥            N, f (x j)‖
        ≤ (N : ℝ)⁻¹ * ∑ j ∈ 𝒥            N, ‖f (x j)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ _j ∈ 𝒥            N, B := by
          gcongr; exact hfB _
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * B) := by simp
      _ = B := by field_simp [𝓇.mpr                hN]

private lemma empLim_norm_le {f : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ y, ‖f y‖ ≤ B) (x : ℕ → ℝ) : ‖empLim f x‖ ≤ B := by
  classical
  by_cases hx : x ∈ empCauchySet f
  · simp only [empLim, if_pos hx]
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (mem_empCauchySet_iff.mp hx)
    rw [hl.limUnder_eq]
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hl)
      (Eventually.of_forall fun m => empAvg_norm_le hB hfB x)
  · simp only [empLim, if_neg hx, norm_zero]
    exact hB

private lemma integral_empAvg_sub_sq_le
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    (hperm : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → MeasurePreserving (permMeasEquiv τ) ν ν)
    {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_L2 : Integrable (fun x : ℕ → ℝ => ‖f (x 0)‖ ^ 2) ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M : ℕ}, 0 < N → N ≤ M →
      ∫ x, ‖empAvg N f x - empAvg M f x‖ ^ 2 ∂ν ≤ C / (N : ℝ) := by
  have h_pair_mp : ∀ (j k : ℕ), j ≠ k →
      ∃ τ : Equiv.Perm ℕ, IsFinitePerm τ ∧ τ 0 = j ∧ τ 1 = k := by
    intro j k hjk
    have hinj : 𝒶                  (![j, k] : Fin 2 → ℕ) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    obtain ⟨τ, hτ, hτeq⟩ := exists_finitePerm_of_injective 2 ![j, k] hinj
    exact ⟨τ, hτ, by simpa using hτeq 0, by simpa using hτeq 1⟩
  have h_int_sq : ∀ j : ℕ, Integrable (fun x : ℕ → ℝ => ‖f (x j)‖ ^ 2) ν := by
    intro j
    have hmp := hperm (Equiv.swap 0 j) (isFinitePerm_swap 0 j)
    have h1 := hmp.integrable_comp_of_integrable hf_L2
    simpa [permMeasEquiv, 𝒬                ] using h1
  have h_int_mul : ∀ j k : ℕ, Integrable (fun x : ℕ → ℝ => f (x j) * starRingEnd ℂ (f (x k))) ν := by
    intro j k
    refine Integrable.mono' ((h_int_sq j).add (h_int_sq k)) ?_ (ae_of_all _ fun x => ?_)
    · exact ((hf_meas.comp (measurable_pi_apply j)).mul
        (𝓾.measurable.comp                       (hf_meas.comp (measurable_pi_apply k)))).aestronglyMeasurable
    · simp only [Pi.add_apply, norm_mul, 𝓚                ]
      nlinarith [sq_nonneg (‖f (x j)‖ - ‖f (x k)‖)]
  let α : ℂ := ∫ x, f (x 0) * starRingEnd ℂ (f (x 0)) ∂ν
  let β : ℂ := ∫ x, f (x 0) * starRingEnd ℂ (f (x 1)) ∂ν
  have h_diag : ∀ j : ℕ, ∫ x, f (x j) * starRingEnd ℂ (f (x j)) ∂ν = α := by
    intro j
    have hmp := hperm (Equiv.swap 0 j) (isFinitePerm_swap 0 j)
    have := hmp.integral_comp' (g := fun x : ℕ → ℝ => f (x 0) * starRingEnd ℂ (f (x 0)))
    simpa [α, permMeasEquiv, 𝒬                ] using this
  have h_off : ∀ j k : ℕ, j ≠ k → ∫ x, f (x j) * starRingEnd ℂ (f (x k)) ∂ν = β := by
    intro j k hjk
    obtain ⟨τ, hτ, hτ0, hτ1⟩ := h_pair_mp j k hjk
    have hmp := hperm τ hτ
    have := hmp.integral_comp' (g := fun x : ℕ → ℝ => f (x 0) * starRingEnd ℂ (f (x 1)))
    simpa [β, permMeasEquiv, 𝒬                , hτ0, hτ1] using this
  have h_expand_emp : ∀ (P Q : ℕ) (x : ℕ → ℝ),
      empAvg P f x * starRingEnd ℂ (empAvg Q f x) =
        (((P : ℝ) : ℂ)⁻¹ * ((Q : ℝ) : ℂ)⁻¹) *
          ∑ j ∈ 𝒥            P, ∑ k ∈ 𝒥            Q, f (x j) * starRingEnd ℂ (f (x k)) := by
    intro P Q x
    simp only [empAvg, map_mul, map_inv₀, 𝓏                  , map_sum]
    rw [mul_mul_mul_comm, 𝓸             ]
    congr 1
    exact 𝒱                rfl fun j _ => 𝒽              _ _ _
  have h_inner_prod : ∀ {P Q : ℕ}, 0 < P → P ≤ Q →
      ∫ x, empAvg P f x * starRingEnd ℂ (empAvg Q f x) ∂ν =
        β + (α - β) / ((Q : ℝ) : ℂ) := by
    intro P Q hP hPQ
    simp_rw [h_expand_emp P Q]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => h_int_mul j k))]
    have hsum : ∑ j ∈ 𝒥            P, ∫ x, ∑ k ∈ 𝒥            Q, f (x j) * starRingEnd ℂ (f (x k)) ∂ν =
        ((P : ℝ) : ℂ) * (α + (((Q : ℝ) - 1 : ℝ) : ℂ) * β) := by
      have hterm : ∀ j ∈ 𝒥            P,
          ∫ x, ∑ k ∈ 𝒥            Q, f (x j) * starRingEnd ℂ (f (x k)) ∂ν =
            α + (((Q : ℝ) - 1 : ℝ) : ℂ) * β := by
        intro j hj
        rw [integral_finsetSum _ (fun k _ => h_int_mul j k)]
        have hjQ : j ∈ 𝒥            Q := 𝓌.mpr                (lt_of_lt_of_le (𝓌.mp                hj) hPQ)
        rw [← 𝔉                    _ _ hjQ, h_diag j]
        have herase : ∑ k ∈ (𝒥            Q).erase j,
            ∫ x, f (x j) * starRingEnd ℂ (f (x k)) ∂ν = (((Q : ℝ) - 1 : ℝ) : ℂ) * β := by
          have hcongr : ∑ k ∈ (𝒥            Q).erase j,
              ∫ x, f (x j) * starRingEnd ℂ (f (x k)) ∂ν =
              ∑ _k ∈ (𝒥            Q).erase j, β :=
            𝒱                rfl (fun k hk => h_off j k (𝔀                      hk).symm)
          rw [hcongr, 𝓀               , 𝓽                        hjQ, 𝓊                , nsmul_eq_mul]
          congr 1
          have hQ1 : 1 ≤ Q := lt_of_lt_of_le hP hPQ
          rw [𝔍            hQ1, 𝔲           ]; push_cast; ring
        rw [herase]
      rw [𝒱                rfl hterm, 𝓀               , 𝓊                , nsmul_eq_mul]
      push_cast; rfl
    rw [hsum]
    have hP0 : (P : ℂ) ≠ 0 := 𝓇.mpr                hP.ne'
    have hQ0 : (Q : ℂ) ≠ 0 := 𝓇.mpr                (lt_of_lt_of_le hP hPQ).ne'
    push_cast
    field_simp [hP0, hQ0]
    ring
  have h_emp_cross : ∀ {N M : ℕ}, Integrable (fun x : ℕ → ℝ => empAvg N f x * starRingEnd ℂ (empAvg M f x)) ν := by
    intro N M
    simp_rw [h_expand_emp N M]
    exact (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h_int_mul j k).const_mul _
  have h_re_nonneg : 0 ≤ (α - β).re := by
    have hdiff : ∫ x, (‖f (x 0) - f (x 1)‖ ^ 2 : ℝ) ∂ν = 2 * (α - β).re := by
      have h_int_p1 : Integrable (fun x : ℕ → ℝ =>
          f (x 0) * starRingEnd ℂ (f (x 0)) + f (x 1) * starRingEnd ℂ (f (x 1))) ν :=
        (h_int_mul 0 0).add (h_int_mul 1 1)
      have h_int_p2 : Integrable (fun x : ℕ → ℝ =>
          f (x 0) * starRingEnd ℂ (f (x 1)) + f (x 1) * starRingEnd ℂ (f (x 0))) ν :=
        (h_int_mul 0 1).add (h_int_mul 1 0)
      have hEq : (fun x : ℕ → ℝ => (f (x 0) - f (x 1)) * starRingEnd ℂ (f (x 0) - f (x 1))) =
          fun x => (f (x 0) * starRingEnd ℂ (f (x 0)) + f (x 1) * starRingEnd ℂ (f (x 1))) -
            (f (x 0) * starRingEnd ℂ (f (x 1)) + f (x 1) * starRingEnd ℂ (f (x 0))) := by
        ext x; simp [map_sub]; ring
      have h_int_sub : Integrable (fun x : ℕ → ℝ =>
          (f (x 0) - f (x 1)) * starRingEnd ℂ (f (x 0) - f (x 1))) ν := by
        rw [hEq]; exact h_int_p1.sub h_int_p2
      have h_re : ∫ x, (‖f (x 0) - f (x 1)‖ ^ 2 : ℝ) ∂ν =
          (∫ x, (f (x 0) - f (x 1)) * starRingEnd ℂ (f (x 0) - f (x 1)) ∂ν).re := by
        rw [← 𝓎                  , ← ContinuousLinearMap.integral_comp_comm _ h_int_sub]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [𝓎                  , 𝓆                , ← 𝒷                 , 𝒳                ]
      rw [h_re, hEq, integral_sub h_int_p1 h_int_p2,
        integral_add (h_int_mul 0 0) (h_int_mul 1 1),
        integral_add (h_int_mul 0 1) (h_int_mul 1 0),
        h_diag 0, h_diag 1, h_off 0 1 (by norm_num), h_off 1 0 (by norm_num)]
      simp; ring
    have hnonneg : 0 ≤ ∫ x, (‖f (x 0) - f (x 1)‖ ^ 2 : ℝ) ∂ν :=
      integral_nonneg (fun x => sq_nonneg _)
    linarith
  refine ⟨(α - β).re, h_re_nonneg, ?_⟩
  intro N M hN hNM
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have h_int_p1 : Integrable (fun x : ℕ → ℝ =>
      empAvg N f x * starRingEnd ℂ (empAvg N f x) +
        empAvg M f x * starRingEnd ℂ (empAvg M f x)) ν :=
    h_emp_cross.add h_emp_cross
  have h_int_p2 : Integrable (fun x : ℕ → ℝ =>
      empAvg N f x * starRingEnd ℂ (empAvg M f x) +
        empAvg M f x * starRingEnd ℂ (empAvg N f x)) ν :=
    h_emp_cross.add h_emp_cross
  have hEq : (fun x : ℕ → ℝ =>
      (empAvg N f x - empAvg M f x) * starRingEnd ℂ (empAvg N f x - empAvg M f x)) =
      fun x => (empAvg N f x * starRingEnd ℂ (empAvg N f x) +
          empAvg M f x * starRingEnd ℂ (empAvg M f x)) -
        (empAvg N f x * starRingEnd ℂ (empAvg M f x) +
          empAvg M f x * starRingEnd ℂ (empAvg N f x)) := by
    ext x; simp [map_sub]; ring
  have h_int_sub : Integrable (fun x : ℕ → ℝ =>
      (empAvg N f x - empAvg M f x) * starRingEnd ℂ (empAvg N f x - empAvg M f x)) ν := by
    rw [hEq]; exact h_int_p1.sub h_int_p2
  have h_eq_re : ∫ x, ‖empAvg N f x - empAvg M f x‖ ^ 2 ∂ν =
      (∫ x, (empAvg N f x - empAvg M f x) * starRingEnd ℂ (empAvg N f x - empAvg M f x) ∂ν).re := by
    rw [← 𝓎                  , ← ContinuousLinearMap.integral_comp_comm _ h_int_sub]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [𝓎                  , 𝓆                , ← 𝒷                 , 𝒳                ]
  have hconj_cross : ∫ x, empAvg M f x * starRingEnd ℂ (empAvg N f x) ∂ν =
      starRingEnd ℂ (∫ x, empAvg N f x * starRingEnd ℂ (empAvg M f x) ∂ν) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [mul_comm]
  rw [h_eq_re, hEq, integral_sub h_int_p1 h_int_p2,
    integral_add h_emp_cross h_emp_cross,
    integral_add h_emp_cross h_emp_cross,
    hconj_cross, h_inner_prod hN le_rfl, h_inner_prod hM le_rfl, h_inner_prod hN hNM]
  have hre_div : ∀ (z : ℂ) (k : ℕ), (z / ((k : ℝ) : ℂ)).re = z.re / (k : ℝ) := fun z k => by
    rw [div_eq_mul_inv, ← 𝓗                 , 𝒴             , 𝒳                , 𝒸                ,
      mul_zero, sub_zero, div_eq_mul_inv]
  have hre_calc : (((β + (α - β) / ((N : ℝ) : ℂ)) + (β + (α - β) / ((M : ℝ) : ℂ))) -
      ((β + (α - β) / ((M : ℝ) : ℂ)) + starRingEnd ℂ (β + (α - β) / ((M : ℝ) : ℂ)))).re =
      (α - β).re / (N : ℝ) - (α - β).re / (M : ℝ) := by
    simp only [𝕔             , 𝓧             , 𝕢              , hre_div]
    ring
  rw [hre_calc]
  have hM_nonneg : 0 ≤ (α - β).re / (M : ℝ) := div_nonneg h_re_nonneg (𝓖               M)
  linarith

private lemma integrable_empAvg_sq
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    (hperm : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → MeasurePreserving (permMeasEquiv τ) ν ν)
    {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_L2 : Integrable (fun x : ℕ → ℝ => ‖f (x 0)‖ ^ 2) ν) (K : ℕ) :
    Integrable (fun x : ℕ → ℝ => ‖empAvg K f x‖ ^ 2) ν := by
  have h_sq_j : ∀ j : ℕ, Integrable (fun x : ℕ → ℝ => ‖f (x j)‖ ^ 2) ν := fun j => by
    have hmp := hperm (Equiv.swap 0 j) (isFinitePerm_swap 0 j)
    simpa [permMeasEquiv, 𝒬                ] using hmp.integrable_comp_of_integrable hf_L2
  by_cases hK : K = 0
  · simp [empAvg, hK]
  · refine Integrable.mono'
      (integrable_finsetSum (𝒥            K) (fun j _ => h_sq_j j))
      (((measurable_empAvg hf_meas).norm.pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [𝒦               , abs_of_nonneg (by positivity)]
    unfold empAvg
    rw [norm_mul, norm_inv, 𝒯                , 𝒦               ,
      abs_of_nonneg (𝓖               K), mul_pow, inv_pow]
    have hcs : ‖∑ j ∈ 𝒥            K, f (x j)‖ ^ 2 ≤
        (K : ℝ) * ∑ j ∈ 𝒥            K, ‖f (x j)‖ ^ 2 := by
      calc ‖∑ j ∈ 𝒥            K, f (x j)‖ ^ 2
          ≤ (∑ j ∈ 𝒥            K, ‖f (x j)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ _j ∈ 𝒥            K, (1 : ℝ) ^ 2) * ∑ j ∈ 𝒥            K, ‖f (x j)‖ ^ 2 := by
            simpa using 𝕬                              (𝒥            K)
              (fun _ => (1 : ℝ)) (fun j => ‖f (x j)‖)
        _ = (K : ℝ) * ∑ j ∈ 𝒥            K, ‖f (x j)‖ ^ 2 := by simp
    have hK_pos : (0 : ℝ) < (K : ℝ) := 𝔱.mpr            (𝔧                  hK)
    calc ((K : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ 𝒥            K, f (x j)‖ ^ 2
        ≤ ((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * ∑ j ∈ 𝒥            K, ‖f (x j)‖ ^ 2) := by gcongr
      _ = (K : ℝ)⁻¹ * ∑ j ∈ 𝒥            K, ‖f (x j)‖ ^ 2 := by field_simp [hK_pos.ne']
      _ ≤ 1 * ∑ j ∈ 𝒥            K, ‖f (x j)‖ ^ 2 := by
          have hinv : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (𝔧                  hK))
          gcongr
      _ = ∑ j ∈ 𝒥            K, ‖f (x j)‖ ^ 2 := one_mul _

private lemma integrable_empAvg_sub_sq
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    (hperm : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → MeasurePreserving (permMeasEquiv τ) ν ν)
    {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_L2 : Integrable (fun x : ℕ → ℝ => ‖f (x 0)‖ ^ 2) ν) (N M : ℕ) :
    Integrable (fun x : ℕ → ℝ => ‖empAvg N f x - empAvg M f x‖ ^ 2) ν := by
  have hsum : Integrable (fun x : ℕ → ℝ => 2 * (‖empAvg N f x‖ ^ 2 + ‖empAvg M f x‖ ^ 2)) ν :=
    ((integrable_empAvg_sq hperm hf_meas hf_L2 N).add
      (integrable_empAvg_sq hperm hf_meas hf_L2 M)).const_mul 2
  refine Integrable.mono' hsum
    ((((measurable_empAvg hf_meas).sub (measurable_empAvg hf_meas)).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [𝒦               , abs_of_nonneg (by positivity)]
  have htri : ‖empAvg N f x - empAvg M f x‖ ≤ ‖empAvg N f x‖ + ‖empAvg M f x‖ := norm_sub_le _ _
  nlinarith [sq_nonneg (‖empAvg N f x‖ - ‖empAvg M f x‖), norm_nonneg (empAvg N f x - empAvg M f x)]

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg1 : Integrable g μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  let m : ℝ := ∫ x, g x ∂μ
  have h0 : 0 ≤ ∫ x, (g x - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hsub : Integrable (fun x => g x ^ 2 - (2 * m) * g x) μ := hg2.sub (hg1.const_mul (2 * m))
  have hexp : (fun x => (g x - m) ^ 2) = fun x => (g x ^ 2 - (2 * m) * g x) + m ^ 2 := by
    ext x; ring
  rw [hexp, integral_add hsub (integrable_const _), integral_sub hg2 (hg1.const_mul _),
    integral_const_mul, integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  linarith

private lemma empAvg_ae_tendsto_and_L2
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    (hperm : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → MeasurePreserving (permMeasEquiv τ) ν ν)
    {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_L2 : Integrable (fun x : ℕ → ℝ => ‖f (x 0)‖ ^ 2) ν) :
    (∀ᵐ x ∂ν, Tendsto (fun m => empAvg (2 ^ m) f x) atTop (𝓝 (empLim f x))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      ∫ x, ‖empAvg N f x - empLim f x‖ ^ 2 ∂ν ≤ C / (N : ℝ)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := integral_empAvg_sub_sq_le hperm hf_meas hf_L2
  have h_L1_step : ∀ m : ℕ,
      ∫⁻ x, ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ₑ ∂ν ≤
        𝒢              (√C * ((√2)⁻¹) ^ m) := by
    intro m
    have h2m_pos : (0 : ℕ) < 2 ^ m := pow_pos zero_lt_two m
    have h2m_le : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right zero_lt_two (Nat.le_succ m)
    have hsq := hC h2m_pos h2m_le
    have hdiff_meas : Measurable (fun x : ℕ → ℝ => ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖) :=
      ((measurable_empAvg hf_meas).sub (measurable_empAvg hf_meas)).norm
    have h_int_sq : Integrable (fun x : ℕ → ℝ => ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ ^ 2) ν :=
      integrable_empAvg_sub_sq hperm hf_meas hf_L2 (2 ^ m) (2 ^ (m + 1))
    have h_int_L1 : Integrable (fun x : ℕ → ℝ => ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖) ν := by
      refine Integrable.mono' (h_int_sq.add (integrable_const (1 : ℝ)))
        hdiff_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, 𝒦               , abs_of_nonneg (norm_nonneg _)]
      nlinarith [sq_nonneg (‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ - 1)]
    have h_cs := sq_integral_le_integral_sq h_int_L1 h_int_sq
    have h_L1_bound : ∫ x, ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ ∂ν ≤
        √C * ((√2)⁻¹) ^ m := by
      have hsq' : (∫ x, ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ ∂ν) ^ 2 ≤
          C / ((2 ^ m : ℕ) : ℝ) := h_cs.trans hsq
      have h_rhs_sq : (√C * ((√2)⁻¹) ^ m) ^ 2 = C / ((2 ^ m : ℕ) : ℝ) := by
        rw [mul_pow, 𝓘            hC0, ← pow_mul, mul_comm m 2, pow_mul, inv_pow,
          𝓘            zero_le_two, inv_pow, 𝔎           , 𝓿             , div_eq_mul_inv]
      rw [← h_rhs_sq] at hsq'
      exact le_of_sq_le_sq hsq' (by positivity)
    calc ∫⁻ x, ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ₑ ∂ν
        = ∫⁻ x, 𝒢              ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ ∂ν :=
          lintegral_congr fun x => (ofReal_norm _).symm
      _ = 𝒢              (∫ x, ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ ∂ν) :=
          (ofReal_integral_eq_lintegral_ofReal h_int_L1 (ae_of_all _ fun _ => norm_nonneg _)).symm
      _ ≤ 𝒢              (√C * ((√2)⁻¹) ^ m) := 𝓛                        h_L1_bound
  have hmeas_step : ∀ m : ℕ, Measurable (fun x : ℕ → ℝ => ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ₑ) :=
    fun m => ((measurable_empAvg hf_meas).sub (measurable_empAvg hf_meas)).enorm
  have h_tsum_lt_top : ∫⁻ x, ∑' m : ℕ, ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ₑ ∂ν < ∞ := by
    rw [lintegral_tsum (fun m => (hmeas_step m).aemeasurable)]
    have hgeom : Summable (fun m : ℕ => √C * ((√2)⁻¹) ^ m) := by
      refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
      rw [inv_lt_one_iff₀]
      right
      have : (1 : ℝ) ^ 2 < (√2) ^ 2 := by rw [𝓘            zero_le_two]; norm_num
      nlinarith [𝓵                2]
    calc ∑' m : ℕ, ∫⁻ x, ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖ₑ ∂ν
        ≤ ∑' m : ℕ, 𝒢              (√C * ((√2)⁻¹) ^ m) := 𝕀                    h_L1_step
      _ = 𝒢              (∑' m : ℕ, √C * ((√2)⁻¹) ^ m) :=
          (𝕆                             (fun m => by positivity) hgeom).symm
      _ < ∞ := 𝓋                    
  have h_ae_cauchy : ∀ᵐ x ∂ν, x ∈ empCauchySet f := by
    filter_upwards [ae_lt_top (Measurable.tsum hmeas_step) h_tsum_lt_top.ne] with x hx
    rw [mem_empCauchySet_iff]
    have hsum_nn : Summable (fun m : ℕ => ‖empAvg (2 ^ m) f x - empAvg (2 ^ (m + 1)) f x‖₊) := by
      rw [← 𝕁                                   ]
      simpa [enorm_eq_nnnorm] using hx.ne
    have hsum_real : Summable (fun m : ℕ => dist (empAvg (2 ^ m) f x) (empAvg (2 ^ (m + 1)) f x)) := by
      simpa only [dist_eq_norm, coe_nnnorm] using 𝕩.mpr                   hsum_nn
    exact cauchySeq_of_summable_dist hsum_real
  have h_ae_tendsto : ∀ᵐ x ∂ν, Tendsto (fun m => empAvg (2 ^ m) f x) atTop (𝓝 (empLim f x)) := by
    filter_upwards [h_ae_cauchy] with x hx
    simp only [empLim, if_pos hx]
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (mem_empCauchySet_iff.mp hx)
    rwa [hl.limUnder_eq]
  refine ⟨h_ae_tendsto, C, hC0, fun {N} hN => ?_⟩
  have h_fatou : ∫⁻ x, 𝒢              (‖empAvg N f x - empLim f x‖ ^ 2) ∂ν ≤
      𝒢              (C / (N : ℝ)) := by
    have h_ae_lim : ∀ᵐ x ∂ν,
        𝒢              (‖empAvg N f x - empLim f x‖ ^ 2) =
          liminf (fun m => 𝒢              (‖empAvg N f x - empAvg (2 ^ m) f x‖ ^ 2)) atTop := by
      filter_upwards [h_ae_tendsto] with x hx
      have ht : Tendsto (fun m => 𝒢              (‖empAvg N f x - empAvg (2 ^ m) f x‖ ^ 2))
          atTop (𝓝 (𝒢              (‖empAvg N f x - empLim f x‖ ^ 2))) :=
        𝓺.continuousAt.tendsto.comp                        
          ((continuous_norm.pow 2).continuousAt.tendsto.comp (tendsto_const_nhds.sub hx))
      exact ht.liminf_eq.symm
    rw [lintegral_congr_ae h_ae_lim]
    refine (lintegral_liminf_le (fun m =>
      𝓺.measurable.comp                        
        ((((measurable_empAvg hf_meas).sub (measurable_empAvg hf_meas)).norm).pow_const 2))).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) (fun b hb => ?_)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hb
    let m : ℕ := max m₀ N
    have hm_ge : m₀ ≤ m := le_max_left _ _
    have hN_le_2m : N ≤ 2 ^ m := le_trans (le_max_right m₀ N) (𝔣.le                  )
    refine (hm₀ m hm_ge).trans ?_
    have h_int_sq_m := integrable_empAvg_sub_sq hperm hf_meas hf_L2 N (2 ^ m)
    change ∫⁻ x, 𝒢              (‖empAvg N f x - empAvg (2 ^ m) f x‖ ^ 2) ∂ν ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_sq_m (ae_of_all _ fun _ => sq_nonneg _)]
    exact 𝓛                        (hC hN hN_le_2m)
  have h_int_lim : Integrable (fun x : ℕ → ℝ => ‖empAvg N f x - empLim f x‖ ^ 2) ν := by
    refine ⟨((((measurable_empAvg hf_meas).sub (measurable_empLim hf_meas)).norm).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_eq : ∀ x, ‖‖empAvg N f x - empLim f x‖ ^ 2‖ₑ =
        𝒢              (‖empAvg N f x - empLim f x‖ ^ 2) := fun x =>
      𝔙                    (sq_nonneg _)
    simp_rw [h_eq]
    exact lt_of_le_of_lt h_fatou 𝓋                    
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_lim (ae_of_all _ fun _ => sq_nonneg _)] at h_fatou
  exact (𝓴                            (div_nonneg hC0 (𝓖               N))).mp h_fatou

private lemma empAvg_tendsto_L1_of_bounded
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    (hperm : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → MeasurePreserving (permMeasEquiv τ) ν ν)
    {f : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hf_meas : Measurable f) (hfB : ∀ y, ‖f y‖ ≤ B) :
    Tendsto (fun N : ℕ => ∫ x, ‖empAvg N f x - empLim f x‖ ∂ν) atTop (𝓝 0) := by
  have hf_L2 : Integrable (fun x : ℕ → ℝ => ‖f (x 0)‖ ^ 2) ν :=
    Integrable.mono' (integrable_const (B ^ 2))
      ((hf_meas.comp (measurable_pi_apply 0)).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [𝒦               , abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hfB _) 2)
  obtain ⟨_, C, hC0, hC⟩ := empAvg_ae_tendsto_and_L2 hperm hf_meas hf_L2
  refine squeeze_zero_norm' (a := fun N : ℕ => √(C / (N : ℝ))) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have h_int_L1 : Integrable (fun x : ℕ → ℝ => ‖empAvg N f x - empLim f x‖) ν :=
      Integrable.mono' (integrable_const (2 * B))
        (((measurable_empAvg hf_meas).sub (measurable_empLim hf_meas)).norm).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [𝒦               , abs_of_nonneg (norm_nonneg _)]
          calc ‖empAvg N f x - empLim f x‖
              ≤ ‖empAvg N f x‖ + ‖empLim f x‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (empAvg_norm_le hB hfB x) (empLim_norm_le hB hfB x)
            _ = 2 * B := by ring)
    have h_int_L2 : Integrable (fun x : ℕ → ℝ => ‖empAvg N f x - empLim f x‖ ^ 2) ν :=
      Integrable.mono' (integrable_const ((2 * B) ^ 2))
        ((((measurable_empAvg hf_meas).sub (measurable_empLim hf_meas)).norm).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [𝒦               , abs_of_nonneg (by positivity)]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖empAvg N f x - empLim f x‖
              ≤ ‖empAvg N f x‖ + ‖empLim f x‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (empAvg_norm_le hB hfB x) (empLim_norm_le hB hfB x)
            _ = 2 * B := by ring)
    rw [𝒦               , abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hcs := sq_integral_le_integral_sq h_int_L1 h_int_L2
    have hsq := hcs.trans (hC hN)
    rw [← 𝓘            (div_nonneg hC0 (𝓖               N))] at hsq
    exact le_of_sq_le_sq hsq (𝓵                _)
  · have hdiv : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsqrt := 𝖃.continuousAt.tendsto.comp                    hdiv
    rwa [𝕷             ] at hsqrt

private lemma norm_prod_sub_prod_le {k : ℕ} {a b : Fin k → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ r, ‖a r‖ ≤ B) (hb : ∀ r, ‖b r‖ ≤ B) :
    ‖(∏ r : Fin k, a r) - (∏ r : Fin k, b r)‖ ≤
      B ^ (k - 1) * ∑ r : Fin k, ‖a r - b r‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit : a 0 * ∏ i : Fin k, a i.succ - b 0 * ∏ i : Fin k, b i.succ =
        (a 0 - b 0) * (∏ i : Fin k, a i.succ) +
          b 0 * ((∏ i : Fin k, a i.succ) - (∏ i : Fin k, b i.succ)) := by ring
    rw [hsplit]
    have hprod_a : ‖∏ i : Fin k, a i.succ‖ ≤ B ^ k := by
      calc ‖∏ i : Fin k, a i.succ‖ = ∏ i : Fin k, ‖a i.succ‖ := norm_prod _ _
        _ ≤ ∏ _i : Fin k, B := 𝕯                   (fun _ _ => norm_nonneg _) (fun i _ => ha i.succ)
        _ = B ^ k := by simp
    have hih := ih (fun i => ha i.succ) (fun i => hb i.succ)
    calc ‖(a 0 - b 0) * (∏ i : Fin k, a i.succ) +
            b 0 * ((∏ i : Fin k, a i.succ) - (∏ i : Fin k, b i.succ))‖
        ≤ ‖(a 0 - b 0) * (∏ i : Fin k, a i.succ)‖ +
            ‖b 0 * ((∏ i : Fin k, a i.succ) - (∏ i : Fin k, b i.succ))‖ := norm_add_le _ _
      _ = ‖a 0 - b 0‖ * ‖∏ i : Fin k, a i.succ‖ +
            ‖b 0‖ * ‖(∏ i : Fin k, a i.succ) - (∏ i : Fin k, b i.succ)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖a 0 - b 0‖ * B ^ k + B * (B ^ (k - 1) * ∑ i : Fin k, ‖a i.succ - b i.succ‖) := by
          gcongr; exact hb 0
      _ = B ^ k * (‖a 0 - b 0‖ + ∑ i : Fin k, ‖a i.succ - b i.succ‖) := by
          cases k with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, pow_succ]
            ring

private lemma tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun N : ℕ => ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k)) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hev : ∀ᶠ N : ℕ in atTop,
        ((𝒪                 N (k + 1) : ℕ) : ℝ) / ((N : ℝ) ^ (k + 1)) =
          (((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k)) * (1 - (k : ℝ) / (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := 𝓇.mpr                (by omega)
      have hkN : k ≤ N := by omega
      rw [Nat.descFactorial_succ, Nat.cast_mul, 𝔍            hkN, pow_succ]
      field_simp [hN0]
    rw [tendsto_congr' hev]
    have h2 : Tendsto (fun N : ℕ => 1 - (k : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using ih.mul h2

private lemma integral_invariant_weight_prod_eq_empLim
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    (hperm : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → MeasurePreserving (permMeasEquiv τ) ν ν)
    {W : (ℕ → ℝ) → ℂ} {BW : ℝ} (hBW : 0 ≤ BW)
    (hW_meas : Measurable W) (hW_bound : ∀ x, ‖W x‖ ≤ BW)
    (hW_inv : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → ∀ x, W (x ∘ τ) = W x)
    {k : ℕ} (f : Fin k → ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : ∀ r, Measurable (f r)) (hf_bound : ∀ r y, ‖f r y‖ ≤ B) :
    ∫ x, W x * ∏ r : Fin k, f r (x r.1) ∂ν =
      ∫ x, W x * ∏ r : Fin k, empLim (f r) x ∂ν := by
  let I_target : ℂ := ∫ x, W x * ∏ r : Fin k, f r (x r.1) ∂ν
  let I_lim : ℂ := ∫ x, W x * ∏ r : Fin k, empLim (f r) x ∂ν
  let seq : ℕ → ℂ := fun N => ∫ x, W x * ∏ r : Fin k, empAvg N (f r) x ∂ν
  have h_int_empProd : ∀ N : ℕ,
      Integrable (fun x : ℕ → ℝ => W x * ∏ r : Fin k, empAvg N (f r) x) ν := by
    intro N
    refine Integrable.mono' (integrable_const (BW * B ^ k)) ?_ (ae_of_all _ fun x => ?_)
    · exact (hW_meas.mul (𝓢                      _ fun r _ => measurable_empAvg (hf_meas r))).aestronglyMeasurable
    · rw [norm_mul, norm_prod]
      calc ‖W x‖ * ∏ r : Fin k, ‖empAvg N (f r) x‖
          ≤ BW * ∏ _r : Fin k, B := by
            gcongr
            · exact hW_bound x
            · exact empAvg_norm_le hB (hf_bound _) x
        _ = BW * B ^ k := by simp
  have h_int_limProd : Integrable (fun x : ℕ → ℝ => W x * ∏ r : Fin k, empLim (f r) x) ν := by
    refine Integrable.mono' (integrable_const (BW * B ^ k)) ?_ (ae_of_all _ fun x => ?_)
    · exact (hW_meas.mul (𝓢                      _ fun r _ => measurable_empLim (hf_meas r))).aestronglyMeasurable
    · rw [norm_mul, norm_prod]
      calc ‖W x‖ * ∏ r : Fin k, ‖empLim (f r) x‖
          ≤ BW * ∏ _r : Fin k, B := by
            gcongr
            · exact hW_bound x
            · exact empLim_norm_le hB (hf_bound _) x
        _ = BW * B ^ k := by simp
  have h_tendsto_lim : Tendsto seq atTop (𝓝 I_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_sum_zero : Tendsto (fun N : ℕ =>
        BW * B ^ (k - 1) * ∑ r : Fin k, ∫ x, ‖empAvg N (f r) x - empLim (f r) x‖ ∂ν)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ∑ r : Fin k, ∫ x, ‖empAvg N (f r) x - empLim (f r) x‖ ∂ν)
          atTop (𝓝 (∑ _r : Fin k, (0 : ℝ))) :=
        tendsto_finsetSum _ (fun r _ => empAvg_tendsto_L1_of_bounded hperm hB (hf_meas r) (hf_bound r))
      simpa using tendsto_const_nhds.mul h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h_sum_zero
    have hsub : seq N - I_lim =
        ∫ x, W x * ((∏ r : Fin k, empAvg N (f r) x) - (∏ r : Fin k, empLim (f r) x)) ∂ν := by
      simp only [seq, I_lim, ← integral_sub (h_int_empProd N) h_int_limProd]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [hsub]
    have h_int_diff : ∀ r : Fin k, Integrable (fun x : ℕ → ℝ => ‖empAvg N (f r) x - empLim (f r) x‖) ν :=
      fun r => Integrable.mono' (integrable_const (2 * B))
        (((measurable_empAvg (hf_meas r)).sub (measurable_empLim (hf_meas r))).norm).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [𝒦               , abs_of_nonneg (norm_nonneg _)]
          calc ‖empAvg N (f r) x - empLim (f r) x‖
              ≤ ‖empAvg N (f r) x‖ + ‖empLim (f r) x‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (empAvg_norm_le hB (hf_bound r) x) (empLim_norm_le hB (hf_bound r) x)
            _ = 2 * B := by ring)
    calc ‖∫ x, W x * ((∏ r : Fin k, empAvg N (f r) x) - (∏ r : Fin k, empLim (f r) x)) ∂ν‖
        ≤ ∫ x, ‖W x * ((∏ r : Fin k, empAvg N (f r) x) - (∏ r : Fin k, empLim (f r) x))‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, BW * B ^ (k - 1) * ∑ r : Fin k, ‖empAvg N (f r) x - empLim (f r) x‖ ∂ν := by
          refine integral_mono ?_ ((integrable_finsetSum _ fun r _ => h_int_diff r).const_mul _) (fun x => ?_)
          · exact ((h_int_empProd N).sub h_int_limProd).norm.congr (ae_of_all _ fun x => by
              simp only [Pi.sub_apply]; congr 1; ring)
          · rw [norm_mul, mul_assoc]
            exact mul_le_mul (hW_bound x)
              (norm_prod_sub_prod_le hB (fun r => empAvg_norm_le hB (hf_bound r) x)
                (fun r => empLim_norm_le hB (hf_bound r) x))
              (norm_nonneg _) hBW
      _ = BW * B ^ (k - 1) * ∑ r : Fin k, ∫ x, ‖empAvg N (f r) x - empLim (f r) x‖ ∂ν := by
          rw [integral_const_mul, integral_finsetSum _ fun r _ => h_int_diff r]
  have h_tendsto_target : Tendsto seq atTop (𝓝 I_target) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_bound_zero : Tendsto (fun N : ℕ =>
        (1 - ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k)) * (‖I_target‖ + BW * B ^ k))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => 1 - ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k))
          atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub (tendsto_descFactorial_div_pow k)
      simpa using h1.mul tendsto_const_nhds
    refine squeeze_zero_norm' (a := fun N : ℕ =>
        (1 - ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k)) * (‖I_target‖ + BW * B ^ k)) ?_ h_bound_zero
    filter_upwards [eventually_ge_atTop (max 1 k)] with N hN
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 k) hN)
    have hN_cast_pos : (0 : ℝ) < (N : ℝ) := 𝔱.mpr            hN_pos
    rw [𝒦               , abs_of_nonneg (norm_nonneg _)]
    have h_int_tuple : ∀ j : Fin k → Fin N,
        Integrable (fun x : ℕ → ℝ => W x * ∏ r : Fin k, f r (x (j r).1)) ν := by
      intro j
      refine Integrable.mono' (integrable_const (BW * B ^ k)) ?_ (ae_of_all _ fun x => ?_)
      · exact (hW_meas.mul (𝓢                      _ fun r _ =>
          (hf_meas r).comp (measurable_pi_apply (j r).1))).aestronglyMeasurable
      · rw [norm_mul, norm_prod]
        calc ‖W x‖ * ∏ r : Fin k, ‖f r (x (j r).1)‖
            ≤ BW * ∏ _r : Fin k, B := by
              gcongr
              · exact hW_bound x
              · exact hf_bound _ _
          _ = BW * B ^ k := by simp
    have h_seq_expand : seq N = (((N : ℝ) : ℂ) ^ k)⁻¹ *
        ∑ j : Fin k → Fin N, ∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν := by
      have hexp : ∀ x : ℕ → ℝ, W x * ∏ r : Fin k, empAvg N (f r) x =
          (((N : ℝ) : ℂ) ^ k)⁻¹ * ∑ j : Fin k → Fin N, W x * ∏ r : Fin k, f r (x (j r).1) := by
        intro x
        simp only [empAvg, 𝕮                      , 𝔟                , 𝔥               ,
          𝓜               , inv_pow]
        have hsum_fin : ∀ r : Fin k, ∑ j ∈ 𝒥            N, f r (x j) = ∑ j : Fin N, f r (x j.1) :=
          fun r => (Fin.sum_univ_eq_sum_range (fun j => f r (x j)) N).symm
        simp_rw [hsum_fin]
        rw [𝔵               , ← 𝒽             ]
        ring
      simp only [seq]
      simp_rw [hexp]
      rw [integral_const_mul, integral_finsetSum _ fun j _ => h_int_tuple j]
    let injSet : Finset (Fin k → Fin N) := 𝓳.filter           (fun j : Fin k → Fin N => 𝒶                  j)
    let nonInjSet : Finset (Fin k → Fin N) := 𝓳.filter           (fun j : Fin k → Fin N => ¬ 𝒶                  j)
    have hcard_inj : injSet.card = 𝒪                 N k := by
      have heq : injSet.card = 𝔾            (Fin k ↪ Fin N) := by
        rw [← 𝔹                injSet]
        exact 𝔸                 
          { toFun := fun ⟨j, hj⟩ => ⟨j, (𝓱.mp                 hj).2⟩
            invFun := fun e => ⟨e.1, 𝓱.mpr                 ⟨𝕱               _, e.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, 𝔷                        , 𝓜               , 𝓜               ]
    have hcard_total : injSet.card + nonInjSet.card = N ^ k := by
      have h1 := 𝓬                                    𝓳          
        (fun j : Fin k → Fin N => 𝒶                  j) (fun _ => (1 : ℕ))
      simp only [𝓀               , smul_eq_mul, mul_one, 𝔥               , 𝔶              ,
        𝔟                , 𝓜               ] at h1
      exact h1
    have hdesc_le : 𝒪                 N k ≤ N ^ k := by
      rw [← hcard_inj]; omega
    have h_inj_eq : ∀ j ∈ injSet, ∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν = I_target := by
      intro j hj
      have hj_inj : 𝒶                  (fun r : Fin k => (j r).1) :=
        fun a b hab => (𝓱.mp                 hj).2 (Fin.ext hab)
      obtain ⟨τ, hτ, hτeq⟩ := exists_finitePerm_of_injective k (fun r => (j r).1) hj_inj
      have hmp := hperm τ hτ
      have hW_τ : ∀ x : ℕ → ℝ, W (fun n => x (τ n)) = W x := hW_inv τ hτ
      have := hmp.integral_comp' (g := fun x : ℕ → ℝ => W x * ∏ r : Fin k, f r (x r.1))
      simpa [I_target, permMeasEquiv, 𝒬                , hW_τ, hτeq] using this
    have h_nonInj_bound : ∀ j ∈ nonInjSet,
        ‖∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν‖ ≤ BW * B ^ k := by
      intro j _
      calc ‖∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν‖
          ≤ ∫ x, ‖W x * ∏ r : Fin k, f r (x (j r).1)‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, BW * B ^ k ∂ν := by
            refine integral_mono (h_int_tuple j).norm (integrable_const _) (fun x => ?_)
            rw [norm_mul, norm_prod]
            calc ‖W x‖ * ∏ r : Fin k, ‖f r (x (j r).1)‖
                ≤ BW * ∏ _r : Fin k, B := by
                  gcongr
                  · exact hW_bound x
                  · exact hf_bound _ _
              _ = BW * B ^ k := by simp
        _ = BW * B ^ k := by simp
    have hsplit_sum : ∑ j : Fin k → Fin N, ∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν =
        ((injSet.card : ℝ) : ℂ) * I_target +
          ∑ j ∈ nonInjSet, ∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν := by
      rw [← 𝓬                                    𝓳           (fun j : Fin k → Fin N => 𝒶                  j)]
      congr 1
      rw [𝒱                rfl h_inj_eq, 𝓀               , nsmul_eq_mul]
      push_cast; rfl
    have hsub_eq : seq N - I_target =
        ((((injSet.card : ℝ) / ((N : ℝ) ^ k) - 1 : ℝ) : ℂ) * I_target) +
          (((N : ℝ) : ℂ) ^ k)⁻¹ * ∑ j ∈ nonInjSet, ∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν := by
      rw [h_seq_expand, hsplit_sum, mul_add]
      push_cast
      have hNk0 : ((N : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hN_cast_pos.ne')
      field_simp [hNk0]
      ring
    rw [hsub_eq]
    have hfrac_le : ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k) ≤ 1 := by
      rw [div_le_one (pow_pos hN_cast_pos k)]
      exact_mod_cast hdesc_le
    have hnonInj_card_real : (nonInjSet.card : ℝ) / ((N : ℝ) ^ k) =
        1 - ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k) := by
      have h1 : (nonInjSet.card : ℝ) = (N : ℝ) ^ k - ((𝒪                 N k : ℕ) : ℝ) := by
        have : nonInjSet.card + 𝒪                 N k = N ^ k := by omega
        have hcast : (nonInjSet.card : ℝ) + ((𝒪                 N k : ℕ) : ℝ) = (N : ℝ) ^ k := by
          exact_mod_cast this
        linarith
      rw [h1, sub_div, div_self (pow_pos hN_cast_pos k).ne']
    calc ‖((((injSet.card : ℝ) / ((N : ℝ) ^ k) - 1 : ℝ) : ℂ) * I_target) +
            (((N : ℝ) : ℂ) ^ k)⁻¹ * ∑ j ∈ nonInjSet, ∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν‖
        ≤ ‖(((injSet.card : ℝ) / ((N : ℝ) ^ k) - 1 : ℝ) : ℂ) * I_target‖ +
            ‖(((N : ℝ) : ℂ) ^ k)⁻¹ * ∑ j ∈ nonInjSet, ∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν‖ :=
          norm_add_le _ _
      _ = (1 - ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k)) * ‖I_target‖ +
            ((N : ℝ) ^ k)⁻¹ * ‖∑ j ∈ nonInjSet, ∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν‖ := by
          rw [norm_mul, norm_mul, 𝒯                , 𝒦               , hcard_inj,
            abs_of_nonpos (by linarith), neg_sub, norm_inv, norm_pow, 𝒯                ,
            𝒦               , abs_of_pos hN_cast_pos]
      _ ≤ (1 - ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k)) * ‖I_target‖ +
            ((N : ℝ) ^ k)⁻¹ * ∑ j ∈ nonInjSet, ‖∫ x, W x * ∏ r : Fin k, f r (x (j r).1) ∂ν‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (1 - ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k)) * ‖I_target‖ +
            ((N : ℝ) ^ k)⁻¹ * ∑ _j ∈ nonInjSet, (BW * B ^ k) := by
          gcongr with j hj; exact h_nonInj_bound j hj
      _ = (1 - ((𝒪                 N k : ℕ) : ℝ) / ((N : ℝ) ^ k)) * (‖I_target‖ + BW * B ^ k) := by
          rw [𝓀               , nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul, hnonInj_card_real]
          ring
  exact tendsto_nhds_unique h_tendsto_target h_tendsto_lim

/-! ### Section 4: Hardy localization gives |Phi_t|^2 = exp(-a t^2 / 2) a.s. -/

private noncomputable def expChar (t : ℝ) (y : ℝ) : ℂ :=
  𝒜           (I * (t : ℂ) * (y : ℂ))

private noncomputable def phiLim (t : ℝ) (x : ℕ → ℝ) : ℂ :=
  empLim (expChar t) x

private lemma measurable_expChar (t : ℝ) : Measurable (expChar t) := by
  unfold expChar; fun_prop

private lemma norm_expChar (t y : ℝ) : ‖expChar t y‖ = 1 := by
  unfold expChar
  rw [𝒰               ]
  have hre : (I * (t : ℂ) * (y : ℂ)).re = 0 := by simp [𝒴             ]
  rw [hre, 𝓯            ]

private lemma empAvg_expChar_neg (N : ℕ) (t : ℝ) (x : ℕ → ℝ) :
    empAvg N (expChar (-t)) x = starRingEnd ℂ (empAvg N (expChar t) x) := by
  simp only [empAvg, expChar, map_mul, map_inv₀, 𝓏                  , map_sum, ← 𝓲               ,
    𝔪             , 𝔔                 ]
  congr 1
  refine 𝒱                rfl fun j _ => ?_
  congr 1; ring

private lemma phiLim_neg (t : ℝ) (x : ℕ → ℝ) :
    phiLim (-t) x = starRingEnd ℂ (phiLim t x) := by
  classical
  have hc_iff : x ∈ empCauchySet (expChar (-t)) ↔ x ∈ empCauchySet (expChar t) := by
    simp only [empCauchySet, mem_iInter, mem_iUnion, mem_ofPred_eq]
    have hnorm : ∀ m n, ‖empAvg (2 ^ m) (expChar (-t)) x - empAvg (2 ^ n) (expChar (-t)) x‖ =
        ‖empAvg (2 ^ m) (expChar t) x - empAvg (2 ^ n) (expChar t) x‖ := fun m n => by
      rw [empAvg_expChar_neg, empAvg_expChar_neg, ← map_sub, 𝓚                ]
    simp_rw [hnorm]
  by_cases hx : x ∈ empCauchySet (expChar t)
  · have hx' : x ∈ empCauchySet (expChar (-t)) := hc_iff.mpr hx
    simp only [phiLim, empLim, if_pos hx, if_pos hx']
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (mem_empCauchySet_iff.mp hx)
    have hl_conj : Tendsto (fun m => empAvg (2 ^ m) (expChar (-t)) x) atTop (𝓝 (starRingEnd ℂ l)) := by
      simp_rw [empAvg_expChar_neg]
      exact 𝓾.continuousAt.tendsto.comp                       hl
    rw [hl.limUnder_eq, hl_conj.limUnder_eq]
  · have hx' : x ∉ empCauchySet (expChar (-t)) := fun h => hx (hc_iff.mp h)
    simp only [phiLim, empLim, if_neg hx, if_neg hx', map_zero]

private lemma ae_norm_sq_phiLim_eq
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    (hperm : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → MeasurePreserving (permMeasEquiv τ) ν ν)
    {a : ℝ} (ha : 0 < a)
    (hdiff : ν.map (fun x : ℕ → ℝ => x 0 - x 1) = gaussianReal 0 (𝓅         a ha.le)) :
    ∀ t : ℝ, ∀ᵐ x ∂ν, ‖phiLim t x‖ ^ 2 = 𝒞        (-a * t ^ 2 / 2) := by
  have hdiff_meas : Measurable (fun x : ℕ → ℝ => x 0 - x 1) :=
    (measurable_pi_apply 0).sub (measurable_pi_apply 1)
  have h_set_int : ∀ (E : Set (ℕ → ℝ)), MeasurableSet E →
      (∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → ∀ x, x ∘ τ ∈ E ↔ x ∈ E) →
      ∀ t : ℝ, ∫ x in E, ‖phiLim t x‖ ^ 2 ∂ν = ν.real E * 𝒞        (-a * t ^ 2 / 2) := by
    intro E hEm hEinv
    let νE : Measure ℝ := (ν.restrict E).map (fun x : ℕ → ℝ => x 0 - x 1)
    have hfinE : IsFiniteMeasure (ν.restrict E) := inferInstance
    have hfinνE : IsFiniteMeasure νE := Measure.isFiniteMeasure_map (ν.restrict E) _
    have hle : νE ≤ gaussianReal 0 (𝓅         a ha.le) := by
      rw [← hdiff]
      exact Measure.map_mono Measure.restrict_le_self hdiff_meas
    have hcharE : ∀ t : ℝ, charFun νE t = ((∫ x in E, ‖phiLim t x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      intro t
      have h_prod := integral_invariant_weight_prod_eq_empLim hperm
        (W := E.indicator (fun _ => (1 : ℂ))) (BW := 1) zero_le_one
        (measurable_const.indicator hEm)
        (fun x => by by_cases hx : x ∈ E <;> simp [hx])
        (fun τ hτ x => by
          by_cases hx : x ∈ E
          · simp [hx, (hEinv τ hτ x).mpr hx]
          · simp [hx, mt (hEinv τ hτ x).mp hx])
        (![expChar t, expChar (-t)] : Fin 2 → ℝ → ℂ) zero_le_one
        (fun r => by fin_cases r <;> [exact measurable_expChar t; exact measurable_expChar (-t)])
        (fun r y => by fin_cases r <;> [exact (norm_expChar t y).le; exact (norm_expChar (-t) y).le])
      have h1 : charFun νE t = ∫ x, E.indicator (fun _ => (1 : ℂ)) x *
          ∏ r : Fin 2, (![expChar t, expChar (-t)] : Fin 2 → ℝ → ℂ) r (x r.1) ∂ν := by
        rw [charFun_apply_real, integral_map hdiff_meas.aemeasurable (by fun_prop)]
        rw [← integral_indicator hEm]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ E
        · simp only [𝓒                    hx, one_mul, Fin.prod_univ_two, 𝓍                   ,
            𝓓                  , Fin.val_zero, Fin.val_one, expChar, ← 𝒲              ]
          congr 1; push_cast; ring
        · simp [hx]
      rw [h1, h_prod]
      have h2 : (fun x : ℕ → ℝ => E.indicator (fun _ => (1 : ℂ)) x *
          ∏ r : Fin 2, empLim ((![expChar t, expChar (-t)] : Fin 2 → ℝ → ℂ) r) x) =
          E.indicator (fun x => ((‖phiLim t x‖ ^ 2 : ℝ) : ℂ)) := by
        ext x
        by_cases hx : x ∈ E
        · simp only [𝓒                    hx, one_mul, Fin.prod_univ_two, 𝓍                   ,
            𝓓                  ]
          change phiLim t x * phiLim (-t) x = ((‖phiLim t x‖ ^ 2 : ℝ) : ℂ)
          rw [phiLim_neg, 𝓆                , 𝒷                 ]
        · simp [hx]
      rw [h2, integral_indicator hEm, integral_complex_ofReal]
    have h_univ_int : ∀ t : ℝ, ∫ x, ‖phiLim t x‖ ^ 2 ∂ν = 𝒞        (-a * t ^ 2 / 2) := by
      intro t
      have h1 : charFun (ν.map (fun x : ℕ → ℝ => x 0 - x 1)) t =
          ((∫ x, ‖phiLim t x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
        have h_prod := integral_invariant_weight_prod_eq_empLim hperm
          (W := fun _ => (1 : ℂ)) (BW := 1) zero_le_one
          measurable_const (fun _ => by simp) (fun _ _ _ => rfl)
          (![expChar t, expChar (-t)] : Fin 2 → ℝ → ℂ) zero_le_one
          (fun r => by fin_cases r <;> [exact measurable_expChar t; exact measurable_expChar (-t)])
          (fun r y => by fin_cases r <;> [exact (norm_expChar t y).le; exact (norm_expChar (-t) y).le])
        rw [charFun_apply_real, integral_map hdiff_meas.aemeasurable (by fun_prop)]
        have hrew : (fun x : ℕ → ℝ => 𝒜           ((t : ℂ) * ((x 0 - x 1 : ℝ) : ℂ) * I)) =
            fun x => (1 : ℂ) * ∏ r : Fin 2, (![expChar t, expChar (-t)] : Fin 2 → ℝ → ℂ) r (x r.1) := by
          ext x
          simp only [one_mul, Fin.prod_univ_two, 𝓍                   , 𝓓                  ,
            Fin.val_zero, Fin.val_one, expChar, ← 𝒲              ]
          congr 1; push_cast; ring
        rw [hrew, h_prod]
        have hrew2 : (fun x : ℕ → ℝ => (1 : ℂ) *
            ∏ r : Fin 2, empLim ((![expChar t, expChar (-t)] : Fin 2 → ℝ → ℂ) r) x) =
            fun x => ((‖phiLim t x‖ ^ 2 : ℝ) : ℂ) := by
          ext x
          simp only [one_mul, Fin.prod_univ_two, 𝓍                   , 𝓓                  ]
          change phiLim t x * phiLim (-t) x = ((‖phiLim t x‖ ^ 2 : ℝ) : ℂ)
          rw [phiLim_neg, 𝓆                , 𝒷                 ]
        rw [hrew2, integral_complex_ofReal]
      rw [hdiff, charFun_gaussianReal] at h1
      have hv : ((𝓅         a ha.le : ℝ≥0) : ℝ) = a := rfl
      have h1' : (𝒞        (-a * t ^ 2 / 2) : ℂ) = ((∫ x, ‖phiLim t x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
        rw [𝒹                 , ← h1]
        simp only [𝒾                  , mul_zero, zero_mul, zero_sub, hv]
        congr 1; push_cast; ring
      exact (𝓻                        h1').symm
    have h_hardy := hardy_measure_charFun ha hle
      (fun t => by
        rw [hcharE t, 𝒯                , 𝒦               ,
          abs_of_nonneg (setIntegral_nonneg hEm fun _ _ => sq_nonneg _), ← h_univ_int t]
        have hint : Integrable (fun x : ℕ → ℝ => ‖phiLim t x‖ ^ 2) ν :=
          Integrable.mono' (integrable_const (1 : ℝ))
            ((measurable_empLim (measurable_expChar t)).norm.pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [𝒦               , abs_of_nonneg (by positivity)]
              have hle1 : ‖phiLim t x‖ ≤ 1 := empLim_norm_le zero_le_one (fun y => (norm_expChar t y).le) x
              nlinarith [norm_nonneg (phiLim t x)])
        exact setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _))
      (fun t => by
        rw [hcharE (-t), hcharE t]
        congr 1
        refine setIntegral_congr_fun hEm fun x _ => ?_
        rw [phiLim_neg, 𝓚                ])
    intro t
    have ht := h_hardy t
    rw [hcharE t] at ht
    have hmeasE : νE.real 𝓣        = ν.real E := by
      simp only [νE, Measure.real, Measure.map_apply hdiff_meas MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [hmeasE] at ht
    have hrhs : (ν.real E : ℂ) * 𝒜           (-(a : ℂ) * (t : ℂ) ^ 2 / 2) =
        ((ν.real E * 𝒞        (-a * t ^ 2 / 2) : ℝ) : ℂ) := by
      rw [𝓃                 , 𝒹                 ]; congr 2; push_cast; ring
    rw [hrhs] at ht
    exact 𝓻                        ht
  intro t
  let c₀ : ℝ := 𝒞        (-a * t ^ 2 / 2)
  have hphi_meas : Measurable (fun x : ℕ → ℝ => ‖phiLim t x‖ ^ 2) :=
    (measurable_empLim (measurable_expChar t)).norm.pow_const 2
  have hphi_int : Integrable (fun x : ℕ → ℝ => ‖phiLim t x‖ ^ 2) ν :=
    Integrable.mono' (integrable_const (1 : ℝ)) hphi_meas.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [𝒦               , abs_of_nonneg (by positivity)]
        have hle1 : ‖phiLim t x‖ ≤ 1 := empLim_norm_le zero_le_one (fun y => (norm_expChar t y).le) x
        nlinarith [norm_nonneg (phiLim t x)])
  let E_pos : Set (ℕ → ℝ) := {x | c₀ < ‖phiLim t x‖ ^ 2}
  let E_neg : Set (ℕ → ℝ) := {x | ‖phiLim t x‖ ^ 2 < c₀}
  have hE_pos_m : MeasurableSet E_pos := measurableSet_lt measurable_const hphi_meas
  have hE_neg_m : MeasurableSet E_neg := measurableSet_lt hphi_meas measurable_const
  have hE_pos_zero : ν E_pos = 0 := by
    have hzero : ∫ x in E_pos, (‖phiLim t x‖ ^ 2 - c₀) ∂ν = 0 := by
      rw [integral_sub hphi_int.integrableOn (integrable_const c₀).integrableOn,
        h_set_int E_pos hE_pos_m (fun τ hτ x => by simp [E_pos, phiLim, empLim_perm_eq hτ]) t,
        setIntegral_const, smul_eq_mul, sub_self]
    have hae : (fun x => ‖phiLim t x‖ ^ 2 - c₀) =ᵐ[ν.restrict E_pos] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hE_pos_m] with x hx; exact le_of_lt (sub_pos.mpr hx))
        (hphi_int.integrableOn.sub (integrable_const c₀).integrableOn)).mp hzero
    have hfalse : ∀ᵐ x ∂(ν.restrict E_pos), False := by
      filter_upwards [hae, ae_restrict_mem hE_pos_m] with x h0 hlt
      exact (sub_pos.mpr hlt).ne' h0
    rw [ae_iff] at hfalse
    have hEq : {a : ℕ → ℝ | ¬ False} = 𝓣        := by ext; simp
    rw [hEq, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hfalse
    exact hfalse
  have hE_neg_zero : ν E_neg = 0 := by
    have hzero : ∫ x in E_neg, (c₀ - ‖phiLim t x‖ ^ 2) ∂ν = 0 := by
      rw [integral_sub (integrable_const c₀).integrableOn hphi_int.integrableOn,
        h_set_int E_neg hE_neg_m (fun τ hτ x => by simp [E_neg, phiLim, empLim_perm_eq hτ]) t,
        setIntegral_const, smul_eq_mul, sub_self]
    have hae : (fun x => c₀ - ‖phiLim t x‖ ^ 2) =ᵐ[ν.restrict E_neg] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hE_neg_m] with x hx; exact le_of_lt (sub_pos.mpr hx))
        ((integrable_const c₀).integrableOn.sub hphi_int.integrableOn)).mp hzero
    have hfalse : ∀ᵐ x ∂(ν.restrict E_neg), False := by
      filter_upwards [hae, ae_restrict_mem hE_neg_m] with x h0 hlt
      exact (sub_pos.mpr hlt).ne' h0
    rw [ae_iff] at hfalse
    have hEq : {a : ℕ → ℝ | ¬ False} = 𝓣        := by ext; simp
    rw [hEq, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hfalse
    exact hfalse
  have hpos_ae : ∀ᵐ x ∂ν, ¬ (c₀ < ‖phiLim t x‖ ^ 2) := by
    rw [ae_iff]; simpa [E_pos] using hE_pos_zero
  have hneg_ae : ∀ᵐ x ∂ν, ¬ (‖phiLim t x‖ ^ 2 < c₀) := by
    rw [ae_iff]; simpa [E_neg] using hE_neg_zero
  filter_upwards [hpos_ae, hneg_ae] with x h1 h2
  linarith

/-! ### Section 5: Empirical CDF limit via integration by parts and Cramer -/

private lemma charFun_Ioc_eq_ibp (ρ : Measure ℝ) [IsFiniteMeasure ρ] (t R : ℝ) (_hR : 0 < R) :
    ∫ y in Ioc (-R) R, 𝒜           (I * (t : ℂ) * (y : ℂ)) ∂ρ =
      𝒜           (I * (t : ℂ) * (R : ℂ)) * (ρ.real (Ioc (-R) R) : ℂ) -
        I * (t : ℂ) * ∫ u in Ioc (-R) R,
          𝒜           (I * (t : ℂ) * (u : ℂ)) * (ρ.real (Ioc (-R) u) : ℂ) := by
  let μ₁ : Measure ℝ := ρ.restrict (Ioc (-R) R)
  let μ₂ : Measure ℝ := volume.restrict (Ioc (-R) R)
  have hfin1 : IsFiniteMeasure μ₁ := inferInstance
  have hfin2 : IsFiniteMeasure μ₂ := ⟨by simp [μ₂, 𝔭              ]⟩
  let K : ℝ → ℝ → ℂ := fun y u => if y ≤ u then 𝒜           (I * (t : ℂ) * (u : ℂ)) else 0
  have hK_int : Integrable (𝓰                K) (μ₁.prod μ₂) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun p => ?_)
    · have hmeasK : Measurable (𝓰                K) :=
        Measurable.ite (measurableSet_le measurable_fst measurable_snd)
          (by fun_prop) measurable_const
      exact hmeasK.aestronglyMeasurable
    · simp only [𝓰               , K]
      split_ifs
      · rw [𝒰               ]
        have hre : (I * (t : ℂ) * (p.2 : ℂ)).re = 0 := by simp [𝒴             ]
        rw [hre, 𝓯            ]
      · simp
  have hswap := integral_integral_swap hK_int
  -- Evaluate LHS of hswap: for y ∈ Ioc (-R) R, ∫ u in Ioc (-R) R, K y u = ∫ u in y..R, exp(I*t*u)
  have hftc : ∀ y ∈ Ioc (-R) R,
      𝒜           (I * (t : ℂ) * (y : ℂ)) =
        𝒜           (I * (t : ℂ) * (R : ℂ)) - I * (t : ℂ) * ∫ u, K y u ∂μ₂ := by
    intro y hy
    have h_deriv : ∀ u ∈ Set.uIcc y R,
        HasDerivAt (fun w : ℝ => 𝒜           (I * (t : ℂ) * (w : ℂ)))
          (I * (t : ℂ) * 𝒜           (I * (t : ℂ) * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun w : ℝ => I * (t : ℂ) * (w : ℂ)) (I * (t : ℂ)) u := by
        simpa using (𝕙.hasDerivAt                 (x := u)).const_mul (I * (t : ℂ))
      simpa [mul_comm] using h1.cexp
    have h_int_u : IntervalIntegrable (fun u : ℝ => I * (t : ℂ) * 𝒜           (I * (t : ℂ) * (u : ℂ)))
        volume y R := (by fun_prop : Continuous _).intervalIntegrable y R
    have h_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int_u
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hy.2] at h_eval
    have h_K_eq : ∫ u, K y u ∂μ₂ = ∫ u in Ioc y R, 𝒜           (I * (t : ℂ) * (u : ℂ)) := by
      have h_sub : Ioc y R ⊆ Ioc (-R) R := Ioc_subset_Ioc hy.1.le le_rfl
      have h_ae : ∀ᵐ u ∂μ₂, K y u = (Ioc y R).indicator (fun w => 𝒜           (I * (t : ℂ) * (w : ℂ))) u := by
        have h_sing : μ₂ {y} = 0 := by
          simp only [μ₂, Measure.restrict_apply (MeasurableSet.singleton y)]
          exact measure_mono_null inter_subset_left 𝕳                    
        have h_ne : ∀ᵐ u ∂μ₂, u ≠ y := by
          rw [ae_iff]; simp [h_sing]
        filter_upwards [h_ne, ae_restrict_mem measurableSet_Ioc] with u hne hu
        by_cases hlt : y < u
        · simp [K, hlt.le, 𝓒                    (show u ∈ Ioc y R from ⟨hlt, hu.2⟩)]
        · have hnotle : ¬ (y ≤ u) := fun h => hlt (lt_of_le_of_ne h hne.symm)
          have hnotmem : u ∉ Ioc y R := fun h => hlt h.1
          simp [K, hnotle, 𝔇                       hnotmem]
      rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioc]
      simp only [μ₂, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr h_sub]
    rw [h_K_eq]
    linear_combination h_eval
  have h_lhs : ∫ y : ℝ, 𝒜           (I * (t : ℂ) * (y : ℂ)) ∂μ₁ =
      𝒜           (I * (t : ℂ) * (R : ℂ)) * (ρ.real (Ioc (-R) R) : ℂ) -
        I * (t : ℂ) * ∫ y : ℝ, ∫ u : ℝ, K y u ∂μ₂ ∂μ₁ := by
    have h_ae : ∀ᵐ (y : ℝ) ∂μ₁, 𝒜           (I * (t : ℂ) * (y : ℂ)) =
        𝒜           (I * (t : ℂ) * (R : ℂ)) - I * (t : ℂ) * ∫ u : ℝ, K y u ∂μ₂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hftc y hy
    have hK_int_l : Integrable (fun y : ℝ => ∫ u : ℝ, K y u ∂μ₂) μ₁ :=
      hK_int.integral_prod_left
    rw [integral_congr_ae h_ae,
      integral_sub (integrable_const _) (hK_int_l.const_mul _),
      integral_const, integral_const_mul, 𝓈                ]
    simp only [μ₁, Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]
  -- Evaluate RHS of hswap: for u ∈ Ioc (-R) R, ∫ y ∂μ₁, K y u = exp(I*t*u) * ρ.real (Ioc (-R) u)
  have h_rhs : ∫ u : ℝ, ∫ y : ℝ, K y u ∂μ₁ ∂μ₂ =
      ∫ u in Ioc (-R) R, 𝒜           (I * (t : ℂ) * (u : ℂ)) * (ρ.real (Ioc (-R) u) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have h_ind : (fun y : ℝ => K y u) = (Iic u).indicator (fun _ => 𝒜           (I * (t : ℂ) * (u : ℂ))) := by
      ext y; by_cases h : y ≤ u <;> simp [K, h]
    rw [h_ind, integral_indicator measurableSet_Iic, integral_const, 𝓈                ]
    have h_inter : Iic u ∩ Ioc (-R) R = Ioc (-R) u := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hu.2⟩
    simp only [μ₁, Measure.real, Measure.restrict_restrict measurableSet_Iic, h_inter,
      Measure.restrict_apply_univ, mul_comm]
  rw [h_lhs, hswap, h_rhs]

private noncomputable def indIic (q : ℝ) (y : ℝ) : ℂ :=
  if y ≤ q then 1 else 0

private lemma measurable_indIic (q : ℝ) : Measurable (indIic q) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

private lemma exists_emp_measure_charFun_eq
    (x : ℕ → ℝ) (F : ℚ → ℂ) (L : ℚ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ q : ℚ, Tendsto (fun m => empAvg (2 ^ m) (indIic (q : ℝ)) x) atTop (𝓝 (F q)))
    (hM2 : ∀ m : ℕ, ((2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2) ≤ C)
    (hL : ∀ t : ℚ, Tendsto (fun m => empAvg (2 ^ m) (expChar (t : ℝ)) x) atTop (𝓝 (L t))) :
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ ∀ t : ℚ, charFun η (t : ℝ) = L t := by
  classical
  let ρ : ℕ → Measure ℝ := fun m =>
    ((2 ^ m : ℝ≥0∞)⁻¹) • ∑ j ∈ 𝒥            (2 ^ m), Measure.dirac (x j)
  have hρ_prob : ∀ m : ℕ, IsProbabilityMeasure (ρ m) := by
    intro m
    constructor
    simp only [ρ, Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, 𝓀               , 𝓊                , smul_eq_mul, nsmul_eq_mul,
      mul_one]
    have hne0 : ((2 ^ m : ℕ) : ℝ≥0∞) ≠ 0 := 𝓇.mpr                (pow_ne_zero m two_ne_zero)
    have hnetop : ((2 ^ m : ℕ) : ℝ≥0∞) ≠ ∞ := 𝕐                      _
    rw [show (2 ^ m : ℝ≥0∞) = ((2 ^ m : ℕ) : ℝ≥0∞) by push_cast; rfl]
    exact 𝕓                      hne0 hnetop
  have hρ_real_apply : ∀ (m : ℕ) (S : Set ℝ), MeasurableSet S →
      (ρ m).real S = ((2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), if x j ∈ S then (1 : ℝ) else 0) := by
    intro m S hS
    simp only [Measure.real, ρ, Measure.smul_apply, Measure.finsetSum_apply,
      Measure.dirac_apply' _ hS, smul_eq_mul]
    rw [𝕃                 , 𝔐                 , 𝔏                 , 𝓨                   ]
    congr 1
    rw [𝕂                  (fun j _ => by by_cases hx : x j ∈ S <;> simp [hx])]
    refine 𝒱                rfl fun j _ => ?_
    by_cases hx : x j ∈ S <;> simp [hx]
  have hρ_Iic_eq : ∀ (m : ℕ) (u : ℝ),
      (ρ m).real (Iic u) = (empAvg (2 ^ m) (indIic u) x).re := by
    intro m u
    rw [hρ_real_apply m (Iic u) measurableSet_Iic]
    unfold empAvg
    rw [← 𝓗                 , 𝒴             , 𝒳                , 𝒸                ,
      zero_mul, sub_zero, 𝔩             ]
    simp only [𝔎           , 𝓿             ]
    congr 1
    refine 𝒱                rfl fun j _ => ?_
    simp only [indIic, mem_Iic]
    by_cases h : x j ≤ u <;> simp [h]
  have hρ_char_eq : ∀ (m : ℕ) (t : ℝ),
      ∫ y, 𝒜           (I * (t : ℂ) * (y : ℂ)) ∂(ρ m) = empAvg (2 ^ m) (expChar t) x := by
    intro m t
    have h_int_dirac : ∀ j ∈ 𝒥            (2 ^ m),
        Integrable (fun y : ℝ => 𝒜           (I * (t : ℂ) * (y : ℂ))) (Measure.dirac (x j)) :=
      fun j _ => integrable_dirac (by simp)
    have hsm : StronglyMeasurable (fun y : ℝ => 𝒜           (I * (t : ℂ) * (y : ℂ))) := by fun_prop
    simp only [ρ, integral_smul_measure, integral_finsetSum_measure h_int_dirac]
    rw [𝒱                rfl (fun j _ => integral_dirac' _ (x j) hsm)]
    rw [𝔐                 , 𝔏                 , 𝓨                   , 𝓈                ]
    simp only [empAvg, expChar, 𝓗                 , 𝒷                 , 𝕖                   ]
    push_cast; rfl
  have hρ_tail_Iic : ∀ (m : ℕ) (u : ℝ), u < 0 → (ρ m).real (Iic u) ≤ C / u ^ 2 := by
    intro m u hu
    rw [hρ_real_apply m (Iic u) measurableSet_Iic]
    have hstep : ∑ j ∈ 𝒥            (2 ^ m), (if x j ∈ Iic u then (1 : ℝ) else 0) ≤
        ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2 / u ^ 2 := by
      refine 𝔞                 fun j _ => ?_
      split_ifs with h
      · rw [one_le_div (sq_pos_of_neg hu)]
        have : x j ≤ u := h
        nlinarith
      · positivity
    calc (2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (if x j ∈ Iic u then (1 : ℝ) else 0)
        ≤ (2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2 / u ^ 2 := by gcongr
      _ = ((2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2) / u ^ 2 := by
          rw [← 𝓩             ]; ring
      _ ≤ C / u ^ 2 := by gcongr; exact hM2 m
  have hρ_tail_Ioi : ∀ (m : ℕ) (u : ℝ), 0 < u → 1 - (ρ m).real (Iic u) ≤ C / u ^ 2 := by
    intro m u hu
    have hcomp : 1 - (ρ m).real (Iic u) = (ρ m).real (Ioi u) := by
      have := hρ_prob m
      rw [show Ioi u = (Iic u)ᶜ from Set.compl_Iic.symm, probReal_compl_eq_one_sub measurableSet_Iic]
    rw [hcomp, hρ_real_apply m (Ioi u) measurableSet_Ioi]
    have hstep : ∑ j ∈ 𝒥            (2 ^ m), (if x j ∈ Ioi u then (1 : ℝ) else 0) ≤
        ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2 / u ^ 2 := by
      refine 𝔞                 fun j _ => ?_
      split_ifs with h
      · rw [one_le_div (sq_pos_of_pos hu)]
        have : u < x j := h
        nlinarith
      · positivity
    calc (2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (if x j ∈ Ioi u then (1 : ℝ) else 0)
        ≤ (2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2 / u ^ 2 := by gcongr
      _ = ((2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2) / u ^ 2 := by
          rw [← 𝓩             ]; ring
      _ ≤ C / u ^ 2 := by gcongr; exact hM2 m
  have hρ_tail_compl : ∀ (m : ℕ) (R : ℝ), 0 < R → (ρ m).real (Ioc (-R) R)ᶜ ≤ C / R ^ 2 := by
    intro m R hR
    rw [hρ_real_apply m (Ioc (-R) R)ᶜ measurableSet_Ioc.compl]
    calc _ ≤ (2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2 / R ^ 2 := by
          gcongr with j _
          split_ifs with h
          · rw [one_le_div (sq_pos_of_pos hR)]
            simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at h
            rcases h with h1 | h2 <;> nlinarith
          · positivity
      _ = ((2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2) / R ^ 2 := by
          rw [← 𝓩             ]; ring
      _ ≤ C / R ^ 2 := by gcongr; exact hM2 m
  -- Build the limit CDF from F on ℚ
  let f_rat : ℚ → ℝ := fun q => (F q).re
  have hf_rat_tendsto : ∀ q : ℚ, Tendsto (fun m => (ρ m).real (Iic (q : ℝ))) atTop (𝓝 (f_rat q)) := by
    intro q
    simp_rw [hρ_Iic_eq]
    exact 𝔂.continuousAt.tendsto.comp                     (hF q)
  have hf_rat_nonneg : ∀ q : ℚ, 0 ≤ f_rat q := fun q =>
    ge_of_tendsto (hf_rat_tendsto q) (Eventually.of_forall fun m => measureReal_nonneg)
  have hf_rat_le_one : ∀ q : ℚ, f_rat q ≤ 1 := fun q =>
    le_of_tendsto (hf_rat_tendsto q) (Eventually.of_forall fun m => by
      have := hρ_prob m
      rw [← probReal_univ (μ := ρ m)]
      exact measureReal_mono (subset_univ _))
  have hf_rat_mono : Monotone f_rat := by
    intro q₁ q₂ hq
    exact le_of_tendsto_of_tendsto (hf_rat_tendsto q₁) (hf_rat_tendsto q₂)
      (Eventually.of_forall fun m => by
        have := hρ_prob m
        exact measureReal_mono (Iic_subset_Iic.mpr (𝔳.mpr           hq)))
  have hf_rat_neg : ∀ q : ℚ, (q : ℝ) < 0 → f_rat q ≤ C / (q : ℝ) ^ 2 := fun q hq =>
    le_of_tendsto (hf_rat_tendsto q) (Eventually.of_forall fun m => hρ_tail_Iic m q hq)
  have hf_rat_pos : ∀ q : ℚ, 0 < (q : ℝ) → 1 - C / (q : ℝ) ^ 2 ≤ f_rat q := fun q hq =>
    ge_of_tendsto (hf_rat_tendsto q) (Eventually.of_forall fun m => by linarith [hρ_tail_Ioi m q hq])
  let Ftilde : ℝ → ℝ := fun u => sSup (f_rat '' {q : ℚ | (q : ℝ) ≤ u})
  have hFtilde_ne : ∀ u : ℝ, (f_rat '' {q : ℚ | (q : ℝ) ≤ u}).Nonempty := by
    intro u; obtain ⟨q, hq⟩ := exists_rat_lt u; exact ⟨f_rat q, q, hq.le, rfl⟩
  have hFtilde_bdd : ∀ u : ℝ, BddAbove (f_rat '' {q : ℚ | (q : ℝ) ≤ u}) := by
    intro u; refine ⟨1, ?_⟩; rintro _ ⟨q, _, rfl⟩; exact hf_rat_le_one q
  have hFtilde_mono : Monotone Ftilde := by
    intro u v huv
    exact csSup_le_csSup (hFtilde_bdd v) (hFtilde_ne u)
      (Set.image_mono fun q hq => le_trans hq huv)
  have hFtilde_rat : ∀ q : ℚ, Ftilde (q : ℝ) = f_rat q := by
    intro q
    apply le_antisymm
    · refine csSup_le (hFtilde_ne q) ?_
      rintro _ ⟨q', hq', rfl⟩
      exact hf_rat_mono (𝔳.mp           (mem_ofPred_eq.mp hq'))
    · exact le_csSup (hFtilde_bdd q) ⟨q, mem_ofPred_eq.mpr le_rfl, rfl⟩
  have hFtilde_nonneg : ∀ u : ℝ, 0 ≤ Ftilde u := by
    intro u; obtain ⟨q, hq⟩ := exists_rat_lt u
    exact (hf_rat_nonneg q).trans (le_csSup (hFtilde_bdd u) ⟨q, hq.le, rfl⟩)
  have hFtilde_le_one : ∀ u : ℝ, Ftilde u ≤ 1 := by
    intro u; refine csSup_le (hFtilde_ne u) ?_; rintro _ ⟨q, _, rfl⟩; exact hf_rat_le_one q
  have hFtilde_neg : ∀ u : ℝ, u < 0 → Ftilde u ≤ C / u ^ 2 := by
    intro u hu
    refine csSup_le (hFtilde_ne u) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq_le : (q : ℝ) ≤ u := mem_ofPred_eq.mp hq
    have hq_neg : (q : ℝ) < 0 := lt_of_le_of_lt hq_le hu
    have hsq : u ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
    exact (hf_rat_neg q hq_neg).trans (div_le_div_of_nonneg_left hC (sq_pos_of_neg hu) hsq)
  have hFtilde_pos : ∀ u : ℝ, 0 < u → 1 - 4 * C / u ^ 2 ≤ Ftilde u := by
    intro u hu
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u / 2 < u by linarith)
    have hq_pos : 0 < (q : ℝ) := by linarith
    have hle : f_rat q ≤ Ftilde u := le_csSup (hFtilde_bdd u) ⟨q, hq2.le, rfl⟩
    have hC_le : C / (q : ℝ) ^ 2 ≤ 4 * C / u ^ 2 := by
      have hsq : u ^ 2 / 4 ≤ (q : ℝ) ^ 2 := by nlinarith
      calc C / (q : ℝ) ^ 2 ≤ C / (u ^ 2 / 4) := div_le_div_of_nonneg_left hC (by positivity) hsq
        _ = 4 * C / u ^ 2 := by ring
    linarith [hf_rat_pos q hq_pos]
  let G : StieltjesFunction ℝ := hFtilde_mono.stieltjesFunction
  have hG_nonneg : ∀ u : ℝ, 0 ≤ G u := fun u => (hFtilde_nonneg u).trans (hFtilde_mono.le_rightLim le_rfl)
  have hG_le_one : ∀ u : ℝ, G u ≤ 1 := fun u =>
    (hFtilde_mono.rightLim_le (lt_add_one u)).trans (hFtilde_le_one (u + 1))
  have hG_neg : ∀ u : ℝ, u < 0 → G u ≤ 4 * C / u ^ 2 := by
    intro u hu
    calc G u ≤ Ftilde (u / 2) := hFtilde_mono.rightLim_le (by linarith)
      _ ≤ C / (u / 2) ^ 2 := hFtilde_neg (u / 2) (by linarith)
      _ = 4 * C / u ^ 2 := by ring
  have hG_pos : ∀ u : ℝ, 0 < u → 1 - 4 * C / u ^ 2 ≤ G u := fun u hu =>
    (hFtilde_pos u hu).trans (hFtilde_mono.le_rightLim le_rfl)
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have hbound : Tendsto (fun u : ℝ => 4 * C / u ^ 2) atBot (𝓝 0) := by
      have hsq : Tendsto (fun u : ℝ => u ^ 2) atBot atTop := by
        have h1 : Tendsto (fun u : ℝ => (-u) ^ 2) atBot atTop :=
          (tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop
        simpa [neg_sq] using h1
      exact tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero' (Eventually.of_forall hG_nonneg) ?_ hbound
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with u hu
    exact hG_neg u hu
  have hG_top : Tendsto G atTop (𝓝 1) := by
    have hbound : Tendsto (fun u : ℝ => 1 - 4 * C / u ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun u : ℝ => 4 * C / u ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      simpa using tendsto_const_nhds.sub h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound tendsto_const_nhds ?_
      (Eventually.of_forall hG_le_one)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact hG_pos u hu
  let η : Measure ℝ := G.measure
  have hη_prob : IsProbabilityMeasure η := G.isProbabilityMeasure hG_bot hG_top
  have hη_Iic : ∀ u : ℝ, η.real (Iic u) = G u := by
    intro u
    rw [Measure.real, G.measure_Iic hG_bot, sub_zero, 𝓥                     (hG_nonneg u)]
  have hη_tail : ∀ R : ℝ, 0 < R → η.real (Ioc (-R) R)ᶜ ≤ 8 * C / R ^ 2 := by
    intro R hR
    rw [probReal_compl_eq_one_sub measurableSet_Ioc, Measure.real, G.measure_Ioc,
      𝓥                     (sub_nonneg.mpr (G.mono (by linarith)))]
    have h1 := hG_pos R hR
    have h2 := hG_neg (-R) (by linarith)
    rw [neg_sq] at h2
    have hsum : 4 * C / R ^ 2 + 4 * C / R ^ 2 = 8 * C / R ^ 2 := by ring
    linarith
  -- Pointwise convergence of ρ_m.real (Iic u) → G u at every continuity point u of G
  have h_conv_cont : ∀ u : ℝ, ContinuousAt G u →
      Tendsto (fun m => (ρ m).real (Iic u)) atTop (𝓝 (G u)) := by
    intro u hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show u - δ / 2 < u by linarith)
    obtain ⟨q₁', hq₁'_lo, hq₁'_hi⟩ := exists_rat_btwn (show u - δ < (q₁ : ℝ) by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show u < u + δ / 2 by linarith)
    have hGq₁' : G u - ε < G (q₁' : ℝ) := by
      have hd : dist (q₁' : ℝ) u < δ := by
        rw [𝓦           , abs_lt]; constructor <;> linarith
      have := hGδ hd
      rw [𝓦           , abs_lt] at this; linarith
    have hGq₂ : G (q₂ : ℝ) < G u + ε := by
      have hd : dist (q₂ : ℝ) u < δ := by
        rw [𝓦           , abs_lt]; constructor <;> linarith
      have := hGδ hd
      rw [𝓦           , abs_lt] at this; linarith
    have h_lo_rat : G u - ε < f_rat q₁ := by
      have h1 : G (q₁' : ℝ) ≤ Ftilde (q₁ : ℝ) := hFtilde_mono.rightLim_le hq₁'_hi
      rw [hFtilde_rat q₁] at h1
      linarith
    have h_hi_rat : f_rat q₂ < G u + ε := by
      have h1 : Ftilde (q₂ : ℝ) ≤ G (q₂ : ℝ) := hFtilde_mono.le_rightLim le_rfl
      rw [hFtilde_rat q₂] at h1
      linarith
    have hev₁ : ∀ᶠ m in atTop, G u - ε < (ρ m).real (Iic (q₁ : ℝ)) :=
      (hf_rat_tendsto q₁).eventually (lt_mem_nhds h_lo_rat)
    have hev₂ : ∀ᶠ m in atTop, (ρ m).real (Iic (q₂ : ℝ)) < G u + ε :=
      (hf_rat_tendsto q₂).eventually (gt_mem_nhds h_hi_rat)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev₁.and hev₂)
    refine ⟨N, fun m hm => ?_⟩
    have := hρ_prob m
    have hle1 : (ρ m).real (Iic (q₁ : ℝ)) ≤ (ρ m).real (Iic u) :=
      measureReal_mono (Iic_subset_Iic.mpr hq₁_hi.le)
    have hle2 : (ρ m).real (Iic u) ≤ (ρ m).real (Iic (q₂ : ℝ)) :=
      measureReal_mono (Iic_subset_Iic.mpr hq₂_lo.le)
    rw [𝓦           , abs_lt]
    exact ⟨by linarith [(hN m hm).1], by linarith [(hN m hm).2]⟩
  -- Now prove charFun η t = L t for every t : ℚ
  refine ⟨η, hη_prob, fun t => ?_⟩
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let bad : Set ℝ := {u | ¬ ContinuousAt G u} ∪ (fun u => -u) ⁻¹' {u | ¬ ContinuousAt G u}
  have hbad_count : bad.Countable :=
    G.mono.countable_not_continuousAt.union
      (G.mono.countable_not_continuousAt.preimage neg_injective)
  let M : ℝ := max 1 (√(9 * C / ε) + 1)
  have hIoo_pos : volume (Ioo M (M + 1) \ bad) ≠ 0 := by
    rw [measure_sdiff_null (hbad_count.measure_zero volume), 𝕴              ]
    simp
  have hne : (Ioo M (M + 1) \ bad).Nonempty := nonempty_of_measure_ne_zero hIoo_pos
  obtain ⟨R, hR_Ioo, hR_good⟩ := hne
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hR_Ioo.1.le)
  have hR_cont : ContinuousAt G R := by
    by_contra hc; exact hR_good (Or.inl hc)
  have hnegR_cont : ContinuousAt G (-R) := by
    by_contra hc; exact hR_good (Or.inr hc)
  have h_eps_bound : 9 * C / R ^ 2 ≤ ε := by
    have hR_ge : √(9 * C / ε) + 1 ≤ R := (le_max_right 1 _).trans hR_Ioo.1.le
    have hsq : 9 * C / ε ≤ R ^ 2 := by
      have h1 : √(9 * C / ε) ≤ R := by linarith
      have h2 := pow_le_pow_left₀ (𝓵                _) h1 2
      rwa [𝓘            (by positivity)] at h2
    rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
    have := (div_le_iff₀ hε).mp hsq
    linarith
  have h_Ioc_tendsto :
      Tendsto (fun m => ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂(ρ m))
        atTop (𝓝 (∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η)) := by
    simp_rw [fun m => charFun_Ioc_eq_ibp (ρ m) t R hR_pos]
    rw [charFun_Ioc_eq_ibp η t R hR_pos]
    have h_Ioc_real : ∀ (μ' : Measure ℝ) [IsProbabilityMeasure μ'] (u : ℝ), -R ≤ u →
        μ'.real (Ioc (-R) u) = μ'.real (Iic u) - μ'.real (Iic (-R)) := by
      intro μ' _ u hu
      have h1 : Ioc (-R) u = Iic u \ Iic (-R) := by
        ext y; simp
      rw [h1, measureReal_sdiff (Iic_subset_Iic.mpr hu) measurableSet_Iic]
    have h_end : Tendsto (fun m => ((ρ m).real (Ioc (-R) R) : ℂ)) atTop (𝓝 ((η.real (Ioc (-R) R) : ℂ))) := by
      have h1 : Tendsto (fun m => (ρ m).real (Iic R) - (ρ m).real (Iic (-R))) atTop
          (𝓝 (G R - G (-R))) := (h_conv_cont R hR_cont).sub (h_conv_cont (-R) hnegR_cont)
      have h2 : ∀ m, (ρ m).real (Ioc (-R) R) = (ρ m).real (Iic R) - (ρ m).real (Iic (-R)) := fun m => by
        have := hρ_prob m; exact h_Ioc_real (ρ m) R (by linarith)
      have h3 : η.real (Ioc (-R) R) = G R - G (-R) := by
        rw [h_Ioc_real η R (by linarith), hη_Iic R, hη_Iic (-R)]
      simp_rw [h2]; rw [h3]
      exact 𝒩.continuousAt.tendsto.comp                         h1
    have h_dom : Tendsto (fun m => ∫ u in Ioc (-R) R,
          𝒜           (I * ((t : ℝ) : ℂ) * (u : ℂ)) * ((ρ m).real (Ioc (-R) u) : ℂ))
        atTop (𝓝 (∫ u in Ioc (-R) R,
          𝒜           (I * ((t : ℝ) : ℂ) * (u : ℂ)) * (η.real (Ioc (-R) u) : ℂ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro m
        have := hρ_prob m
        have h_mono : Monotone (fun u : ℝ => (ρ m).real (Ioc (-R) u)) :=
          fun u v huv => measureReal_mono (Ioc_subset_Ioc_right huv)
        exact ((𝒵.comp                     
          (continuous_const.mul 𝒩                        )).measurable.mul
          (𝒩.measurable.comp                         h_mono.measurable)).aestronglyMeasurable
      · exact integrableOn_const (by simp [𝔭              ])
      · intro m
        exact ae_of_all _ fun u => by
          rw [norm_mul, 𝒯                , 𝒦               , abs_of_nonneg measureReal_nonneg]
          have h1 : ‖𝒜           (I * ((t : ℝ) : ℂ) * (u : ℂ))‖ = 1 := norm_expChar t u
          rw [h1, one_mul]
          have := hρ_prob m
          rw [← probReal_univ (μ := ρ m)]
          exact measureReal_mono (subset_univ _)
      · have h_ae_cont : ∀ᵐ u ∂(volume.restrict (Ioc (-R) R)), ContinuousAt G u := by
          rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
          exact measure_mono_null inter_subset_left (G.mono.countable_not_continuousAt.measure_zero volume)
        filter_upwards [h_ae_cont, ae_restrict_mem measurableSet_Ioc] with u hu_cont hu_Ioc
        have h1 : Tendsto (fun m => (ρ m).real (Ioc (-R) u)) atTop (𝓝 (η.real (Ioc (-R) u))) := by
          have h2 : ∀ m, (ρ m).real (Ioc (-R) u) = (ρ m).real (Iic u) - (ρ m).real (Iic (-R)) := fun m => by
            have := hρ_prob m; exact h_Ioc_real (ρ m) u hu_Ioc.1.le
          have h3 : η.real (Ioc (-R) u) = G u - G (-R) := by
            rw [h_Ioc_real η u hu_Ioc.1.le, hη_Iic u, hη_Iic (-R)]
          simp_rw [h2]; rw [h3]
          exact (h_conv_cont u hu_cont).sub (h_conv_cont (-R) hnegR_cont)
        exact tendsto_const_nhds.mul (𝒩.continuousAt.tendsto.comp                         h1)
    exact (tendsto_const_nhds.mul h_end).sub (tendsto_const_nhds.mul h_dom)
  have h_trunc_diff : ∀ (μ' : Measure ℝ) [IsProbabilityMeasure μ'],
      ‖(∫ y, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂μ') -
        (∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂μ')‖ ≤
        μ'.real (Ioc (-R) R)ᶜ := by
    intro μ' _
    have hint : Integrable (fun y : ℝ => 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ))) μ' :=
      Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
        (ae_of_all _ fun y => (norm_expChar (t : ℝ) y).le)
    have hsplit := integral_add_compl (s := Ioc (-R) R) measurableSet_Ioc hint
    have hsub : (∫ y, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂μ') -
        (∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂μ') =
        ∫ y in (Ioc (-R) R)ᶜ, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂μ' := by
      linear_combination -hsplit
    rw [hsub]
    calc ‖∫ y in (Ioc (-R) R)ᶜ, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂μ'‖
        ≤ ∫ y in (Ioc (-R) R)ᶜ, ‖𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ))‖ ∂μ' :=
          norm_integral_le_integral_norm _
      _ = ∫ _y in (Ioc (-R) R)ᶜ, (1 : ℝ) ∂μ' := by
          refine setIntegral_congr_fun measurableSet_Ioc.compl fun y _ => norm_expChar t y
      _ = μ'.real (Ioc (-R) R)ᶜ := by simp
  have hη_char_eq : charFun η (t : ℝ) = ∫ y, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η := by
    rw [charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only; congr 1; ring
  have h_lim_norm : Tendsto (fun m =>
      ‖empAvg (2 ^ m) (expChar (t : ℝ)) x -
        ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂(ρ m)‖)
      atTop (𝓝 ‖L t - ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η‖) :=
    continuous_norm.continuousAt.tendsto.comp ((hL t).sub h_Ioc_tendsto)
  have h_mid : ‖L t - ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η‖ ≤ C / R ^ 2 := by
    refine le_of_tendsto h_lim_norm (Eventually.of_forall fun m => ?_)
    have := hρ_prob m
    rw [← hρ_char_eq m (t : ℝ)]
    exact (h_trunc_diff (ρ m)).trans (hρ_tail_compl m R hR_pos)
  have h_η_diff : ‖charFun η (t : ℝ) -
      ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η‖ ≤ 8 * C / R ^ 2 := by
    rw [hη_char_eq]
    exact (h_trunc_diff η).trans (hη_tail R hR_pos)
  calc ‖charFun η (t : ℝ) - L t‖
      = ‖(charFun η (t : ℝ) - ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η) -
          (L t - ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η)‖ := by ring_nf
    _ ≤ ‖charFun η (t : ℝ) - ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η‖ +
        ‖L t - ∫ y in Ioc (-R) R, 𝒜           (I * ((t : ℝ) : ℂ) * (y : ℂ)) ∂η‖ := norm_sub_le _ _
    _ ≤ 8 * C / R ^ 2 + C / R ^ 2 := add_le_add h_η_diff h_mid
    _ = 9 * C / R ^ 2 := by ring
    _ ≤ ε := h_eps_bound

/-! ### Section 6: Completing the proof on canonical path space and lifting to Ω -/

private lemma continuous_charFun_real (η : Measure ℝ) [IsFiniteMeasure η] :
    Continuous (fun t : ℝ => charFun η t) := by
  have hrew : (fun t : ℝ => charFun η t) = fun t : ℝ => ∫ y : ℝ, 𝒜           (I * (t : ℂ) * (y : ℂ)) ∂η := by
    ext t
    rw [charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only; congr 1; ring
  rw [hrew]
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun t => by fun_prop)
    (fun t => ae_of_all _ fun y => (norm_expChar t y).le)
    (integrable_const _)
    (ae_of_all _ fun y => by fun_prop)

private lemma tendsto_mul_im_exp_gaussian (m a : ℝ) :
    Tendsto (fun k : ℕ =>
      ((k + 1 : ℝ) * (𝒜           (I * (m : ℂ) * ((1 / (k + 1 : ℝ) : ℝ) : ℂ) -
        (a : ℂ) * ((1 / (k + 1 : ℝ) : ℝ) : ℂ) ^ 2 / 4)).im)) atTop (𝓝 m) := by
  have hε : Tendsto (fun k : ℕ => (1 / (k + 1 : ℝ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun k : ℕ => 𝒞        (-a * (1 / (k + 1 : ℝ)) ^ 2 / 4)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => -a * (1 / (k + 1 : ℝ)) ^ 2 / 4) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := -a)).mul (hε.pow 2) |>.div_const 4
      simpa using this
    have hexp := 𝖄.continuousAt.tendsto.comp                   h0
    rwa [𝓯            ] at hexp
  have h2 : Tendsto (fun k : ℕ => (k + 1 : ℝ) * 𝔗        (m * (1 / (k + 1 : ℝ)))) atTop (𝓝 m) := by
    have hderiv : HasDerivAt (fun x : ℝ => 𝔗        (m * x)) m 0 := by
      have hmul : HasDerivAt (fun x : ℝ => m * x) m 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul m
      have hcomp := (𝕾                   (m * 0)).comp 0 hmul
      have hval : 𝓼        (m * 0) * m = m := by simp [𝔯            ]
      rwa [hval] at hcomp
    rw [hasDerivAt_iff_tendsto_slope] at hderiv
    have hε_ne : ∀ k : ℕ, (1 / (k + 1 : ℝ) : ℝ) ≠ 0 := fun k => by positivity
    have hε_within : Tendsto (fun k : ℕ => (1 / (k + 1 : ℝ) : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε
        (Eventually.of_forall fun k => hε_ne k)
    have hcomp := hderiv.comp hε_within
    refine hcomp.congr fun k => ?_
    simp only [𝒬                , slope_def_field, sub_zero, mul_zero, 𝕹            ,
      one_div, div_inv_eq_mul]
    ring
  have hprod := h1.mul h2
  rw [one_mul] at hprod
  refine hprod.congr fun k => ?_
  set ε : ℝ := 1 / (k + 1 : ℝ)
  have hsplit : I * (m : ℂ) * (ε : ℂ) - (a : ℂ) * (ε : ℂ) ^ 2 / 4 =
      ((-a * ε ^ 2 / 4 : ℝ) : ℂ) + ((m * ε : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hsplit, 𝒲              , ← 𝒹                 , 𝔛                ,
    ← 𝔖                 , ← 𝔒                 ]
  simp only [𝓁             , 𝓷             , 𝒳                , 𝒸                ,
    𝓐           , 𝓑           , mul_zero, zero_mul, mul_one, add_zero, zero_add]
  ring

private lemma canonical_gaussian_rigidity
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν]
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ν.map (fun x (i : Fin n) => x (σ i)) = ν.map (fun x (i : Fin n) => x i))
    (hG01 : IsGaussian (ν.map fun x : ℕ → ℝ => (x 0, x 1)))
    (hm0 : ∫ x, x 0 ∂ν = 0) (hm1 : ∫ x, x 1 ∂ν = 0) :
    ∀ n : ℕ, IsGaussian (ν.map fun x (i : Fin n) => x i) := by
  have hperm : ∀ τ : Equiv.Perm ℕ, IsFinitePerm τ → MeasurePreserving (permMeasEquiv τ) ν ν :=
    fun τ hτ => measurePreserving_perm_of_exchangeable hexch hτ
  have h01_meas : Measurable (fun x : ℕ → ℝ => (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  -- Gaussian laws and moments of x 0, x 1, x 0 - x 1
  have h_law_linear : ∀ (L : ℝ × ℝ →L[ℝ] ℝ),
      ν.map (fun x : ℕ → ℝ => L (x 0, x 1)) =
        gaussianReal (∫ x, L (x 0, x 1) ∂ν) (Var[fun x : ℕ → ℝ => L (x 0, x 1); ν]).toNNReal := by
    intro L
    have hmap := hG01.map_eq_gaussianReal L
    rw [Measure.map_map L.continuous.measurable h01_meas] at hmap
    rw [integral_map h01_meas.aemeasurable L.continuous.aestronglyMeasurable,
      variance_map L.continuous.aemeasurable h01_meas.aemeasurable] at hmap
    exact hmap
  have h_memLp_0 : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun x : ℕ → ℝ => x 0) p ν := by
    intro p hp
    have h1 := IsGaussian.memLp_dual (ν.map fun x : ℕ → ℝ => (x 0, x 1))
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p hp
    rw [memLp_map_measure_iff (by fun_prop) h01_meas.aemeasurable] at h1
    exact h1
  have h_memLp_1 : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun x : ℕ → ℝ => x 1) p ν := by
    intro p hp
    have h1 := IsGaussian.memLp_dual (ν.map fun x : ℕ → ℝ => (x 0, x 1))
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p hp
    rw [memLp_map_measure_iff (by fun_prop) h01_meas.aemeasurable] at h1
    exact h1
  have h_int_sq0 : Integrable (fun x : ℕ → ℝ => (x 0) ^ 2) ν :=
    (h_memLp_0 2 (by simp)).integrable_sq
  have h_int_sq1 : Integrable (fun x : ℕ → ℝ => (x 1) ^ 2) ν :=
    (h_memLp_1 2 (by simp)).integrable_sq
  have h_int_01 : Integrable (fun x : ℕ → ℝ => x 0 * x 1) ν :=
    (h_memLp_0 2 (by simp)).integrable_mul (h_memLp_1 2 (by simp))
  have h_int_pow4 : Integrable (fun x : ℕ → ℝ => ‖((x 0 ^ 2 : ℝ) : ℂ)‖ ^ 2) ν := by
    have h4 := (h_memLp_0 4 (by simp)).integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp)
    refine h4.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [𝓨                   , 𝒯                , 𝒦               , 𝒦               ,
      abs_of_nonneg (sq_nonneg (x 0)), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      𝕻                ]
    calc |x 0| ^ 4 = (|x 0| ^ 2) ^ 2 := by ring
      _ = (x 0 ^ 2) ^ 2 := by rw [sq_abs]
  let σ2 : ℝ := ∫ x, (x 0) ^ 2 ∂ν
  let c : ℝ := ∫ x, x 0 * x 1 ∂ν
  let a : ℝ := ∫ x, (x 0 - x 1) ^ 2 ∂ν
  have hσ2_nonneg : 0 ≤ σ2 := integral_nonneg fun _ => sq_nonneg _
  have ha_nonneg : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have h_sq1_eq : ∫ x, (x 1) ^ 2 ∂ν = σ2 := by
    have hmp := hperm (Equiv.swap 0 1) (isFinitePerm_swap 0 1)
    have := hmp.integral_comp' (g := fun x : ℕ → ℝ => (x 0) ^ 2)
    simpa [σ2, permMeasEquiv, 𝒬                ] using this
  have ha_eq : a = 2 * (σ2 - c) := by
    have hexp : (fun x : ℕ → ℝ => (x 0 - x 1) ^ 2) =
        fun x => ((x 0) ^ 2 + (x 1) ^ 2) - 2 * (x 0 * x 1) := by ext x; ring
    have h1 : Integrable (fun x : ℕ → ℝ => (x 0) ^ 2 + (x 1) ^ 2) ν := h_int_sq0.add h_int_sq1
    simp only [a, hexp]
    rw [integral_sub h1 (h_int_01.const_mul 2), integral_add h_int_sq0 h_int_sq1,
      integral_const_mul, h_sq1_eq]
    ring
  have hc_le_σ2 : c ≤ σ2 := by linarith
  have hc_nonneg : 0 ≤ c := by
    -- 0 ≤ ∫ (N⁻¹ ∑_{j < N} x j)^2 = σ2 / N + (1 - 1/N) * c → c
    have h_avg_sq_eq : ∀ N : ℕ, 0 < N →
        0 ≤ σ2 / (N : ℝ) + (1 - 1 / (N : ℝ)) * c := by
      intro N hN
      have h_pair : ∀ j k : ℕ, Integrable (fun x : ℕ → ℝ => x j * x k) ν := by
        intro j k
        have hsq_j : Integrable (fun x : ℕ → ℝ => (x j) ^ 2) ν := by
          have hmp := hperm (Equiv.swap 0 j) (isFinitePerm_swap 0 j)
          simpa [permMeasEquiv, 𝒬                ] using hmp.integrable_comp_of_integrable h_int_sq0
        have hsq_k : Integrable (fun x : ℕ → ℝ => (x k) ^ 2) ν := by
          have hmp := hperm (Equiv.swap 0 k) (isFinitePerm_swap 0 k)
          simpa [permMeasEquiv, 𝒬                ] using hmp.integrable_comp_of_integrable h_int_sq0
        refine Integrable.mono' (hsq_j.add hsq_k)
          (((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        simp only [Pi.add_apply, 𝒦               , abs_mul]
        nlinarith [sq_nonneg (|x j| - |x k|), sq_abs (x j), sq_abs (x k)]
      have h_diag : ∀ j : ℕ, ∫ x, x j * x j ∂ν = σ2 := by
        intro j
        have hmp := hperm (Equiv.swap 0 j) (isFinitePerm_swap 0 j)
        have := hmp.integral_comp' (g := fun x : ℕ → ℝ => x 0 * x 0)
        simpa [σ2, sq, permMeasEquiv, 𝒬                ] using this
      have h_off : ∀ j k : ℕ, j ≠ k → ∫ x, x j * x k ∂ν = c := by
        intro j k hjk
        have hinj : 𝒶                  (![j, k] : Fin 2 → ℕ) := by
          intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all
        obtain ⟨τ, hτ, hτeq⟩ := exists_finitePerm_of_injective 2 ![j, k] hinj
        have hmp := hperm τ hτ
        have h0 : τ 0 = j := by simpa using hτeq 0
        have h1 : τ 1 = k := by simpa using hτeq 1
        have := hmp.integral_comp' (g := fun x : ℕ → ℝ => x 0 * x 1)
        simpa [c, permMeasEquiv, 𝒬                , h0, h1] using this
      have h0 : 0 ≤ ∫ x, ((N : ℝ)⁻¹ * ∑ j ∈ 𝒥            N, x j) ^ 2 ∂ν :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun x : ℕ → ℝ => ((N : ℝ)⁻¹ * ∑ j ∈ 𝒥            N, x j) ^ 2) =
          fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ 𝒥            N, ∑ k ∈ 𝒥            N, x j * x k := by
        ext x
        rw [mul_pow, inv_pow, sq (∑ j ∈ 𝒥            N, x j), 𝓸             ]
        congr 1
        exact 𝒱                rfl fun j _ => 𝒽              _ _ _
      rw [hexp, integral_const_mul, integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun k _ => h_pair j k))] at h0
      have hsum : ∑ j ∈ 𝒥            N, ∫ x, ∑ k ∈ 𝒥            N, x j * x k ∂ν =
          (N : ℝ) * (σ2 + ((N : ℝ) - 1) * c) := by
        have hterm : ∀ j ∈ 𝒥            N,
            ∫ x, ∑ k ∈ 𝒥            N, x j * x k ∂ν = σ2 + ((N : ℝ) - 1) * c := by
          intro j hj
          rw [integral_finsetSum _ (fun k _ => h_pair j k), ← 𝔉                    _ _ hj, h_diag j]
          have herase : ∑ k ∈ (𝒥            N).erase j, ∫ x, x j * x k ∂ν = ((N : ℝ) - 1) * c := by
            rw [𝒱                rfl (fun k hk => h_off j k (𝔀                      hk).symm),
              𝓀               , 𝓽                        hj, 𝓊                , nsmul_eq_mul,
              𝔍            hN, 𝔲           ]
          rw [herase]
        rw [𝒱                rfl hterm, 𝓀               , 𝓊                , nsmul_eq_mul]
      rw [hsum] at h0
      have hN0 : (N : ℝ) ≠ 0 := 𝓇.mpr                hN.ne'
      have heq : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (σ2 + ((N : ℝ) - 1) * c)) =
          σ2 / (N : ℝ) + (1 - 1 / (N : ℝ)) * c := by field_simp [hN0]
      rwa [heq] at h0
    have htend : Tendsto (fun N : ℕ => σ2 / (N : ℝ) + (1 - 1 / (N : ℝ)) * c) atTop (𝓝 c) := by
      have h1 : Tendsto (fun N : ℕ => σ2 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) * c) atTop (𝓝 ((1 - 0) * c)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul
          tendsto_const_nhds
      simpa using h1.add h2
    exact ge_of_tendsto htend (eventually_gt_atTop 0 |>.mono fun N hN => h_avg_sq_eq N hN)
  have hlaw0 : ν.map (fun x : ℕ → ℝ => x 0) = gaussianReal 0 (𝓅         σ2 hσ2_nonneg) := by
    have h1 := h_law_linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hvar : Var[fun x : ℕ → ℝ => x 0; ν] = σ2 := by
      rw [variance_eq_integral (h_memLp_0 2 (by simp)).aemeasurable]
      simp [hm0, σ2]
    simpa [hm0, hvar, 𝔄                       hσ2_nonneg] using h1
  have hlaw_diff : ν.map (fun x : ℕ → ℝ => x 0 - x 1) = gaussianReal 0 (𝓅         a ha_nonneg) := by
    have h1 := h_law_linear (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hmean : ∫ x, (x 0 - x 1) ∂ν = 0 := by
      rw [integral_sub ((h_memLp_0 1 (by simp)).integrable le_rfl)
        ((h_memLp_1 1 (by simp)).integrable le_rfl), hm0, hm1, sub_self]
    have hvar : Var[fun x : ℕ → ℝ => x 0 - x 1; ν] = a := by
      have hdiff_aem : AEMeasurable (fun x : ℕ → ℝ => x 0 - x 1) ν :=
        ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).aemeasurable
      rw [variance_eq_integral hdiff_aem]
      simp [hmean, a]
    simpa [hmean, hvar, 𝔄                       ha_nonneg] using h1
  -- Case split: a = 0 vs 0 < a
  rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
  · -- Case 1: a = 0 => all coordinates equal x 0 a.s.
    have hdiff_zero : ν.map (fun x : ℕ → ℝ => x 0 - x 1) = Measure.dirac 0 := by
      rw [hlaw_diff]
      have hv0 : 𝓅         a ha_nonneg = 0 := by ext; exact ha0.symm
      rw [hv0, gaussianReal_zero_var]
    have h01_ae : ∀ᵐ x ∂ν, x 0 = x 1 := by
      have hnull : ν {x : ℕ → ℝ | x 0 - x 1 ≠ 0} = 0 := by
        have h1 : (ν.map (fun x : ℕ → ℝ => x 0 - x 1)) ({0}ᶜ) = 0 := by
          rw [hdiff_zero, Measure.dirac_apply' _ (MeasurableSet.singleton (0 : ℝ)).compl]
          simp
        have hmeas_sub : Measurable (fun x : ℕ → ℝ => x 0 - x 1) :=
          (measurable_pi_apply (0 : ℕ)).sub (measurable_pi_apply (1 : ℕ))
        rwa [Measure.map_apply hmeas_sub (MeasurableSet.singleton (0 : ℝ)).compl] at h1
      rw [ae_iff]
      convert hnull using 2
      ext x; simp [sub_eq_zero]
    have hi_ae : ∀ i : ℕ, ∀ᵐ x ∂ν, x i = x 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi; exact ae_of_all _ fun _ => rfl
      · have hmp := hperm (Equiv.swap 1 i) (isFinitePerm_swap 1 i)
        have h1 := hmp.quasiMeasurePreserving.ae h01_ae
        filter_upwards [h1] with x hx
        have hswap0 : Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (Ne.symm hi)
        have hswap1 : Equiv.swap 1 i 1 = i := Equiv.swap_apply_left 1 i
        change x (Equiv.swap 1 i 0) = x (Equiv.swap 1 i 1) at hx
        rw [hswap0, hswap1] at hx
        exact hx.symm
    intro n
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    let w : Fin n → ℝ := fun r => L (Pi.single r 1)
    let W : ℝ := ∑ r : Fin n, w r
    refine ⟨0, 𝓅         (W ^ 2 * σ2) (by positivity), ?_⟩
    have h_fn_meas : Measurable (fun x : ℕ → ℝ => fun i : Fin n => x i.1) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply i.1)
    rw [Measure.map_map L.continuous.measurable h_fn_meas]
    have h_ae_eq : (fun x : ℕ → ℝ => L (fun i : Fin n => x i.1)) =ᵐ[ν]
        fun x => W * x 0 := by
      have hall : ∀ᵐ x ∂ν, ∀ i : Fin n, x i.1 = x 0 := ae_all_iff.mpr fun i => hi_ae i.1
      filter_upwards [hall] with x hx
      have hvec : (fun i : Fin n => x i.1) = ∑ r : Fin n, x r.1 • Pi.single r (1 : ℝ) := by
        ext j
        simp [𝔤               , Pi.single_apply]
      conv_lhs => rw [hvec]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul, hx, ← 𝒽             ]
      simp only [W, w, mul_comm]
    change Measure.map (fun x : ℕ → ℝ => L (fun i : Fin n => x i.1)) ν = _
    have hcomp : (fun x : ℕ → ℝ => W * x 0) =
        (fun y : ℝ => W * y) ∘ (fun x : ℕ → ℝ => x 0) := rfl
    rw [Measure.map_congr h_ae_eq, hcomp,
      ← Measure.map_map (by fun_prop : Measurable (fun y : ℝ => W * y)) (measurable_pi_apply 0),
      hlaw0, gaussianReal_map_const_mul W]
    congr 1
    ring
  · -- Case 2: 0 < a => Hardy + empirical CDF + Cramer
    have h_ae_norm : ∀ t : ℝ, ∀ᵐ x ∂ν, ‖phiLim t x‖ ^ 2 = 𝒞        (-a * t ^ 2 / 2) :=
      ae_norm_sq_phiLim_eq hperm ha_pos hlaw_diff
    have h_ae_rat_F : ∀ᵐ x ∂ν, ∀ q : ℚ,
        Tendsto (fun m => empAvg (2 ^ m) (indIic (q : ℝ)) x) atTop (𝓝 (empLim (indIic (q : ℝ)) x)) := by
      rw [ae_all_iff]
      intro q
      have hL2 : Integrable (fun x : ℕ → ℝ => ‖indIic (q : ℝ) (x 0)‖ ^ 2) ν :=
        Integrable.mono' (integrable_const (1 : ℝ))
          ((((measurable_indIic q).comp (measurable_pi_apply (0 : ℕ))).norm.pow_const 2).aestronglyMeasurable)
          (ae_of_all _ fun x => by
            rw [𝒦               , abs_of_nonneg (by positivity)]
            unfold indIic; split_ifs <;> simp)
      exact (empAvg_ae_tendsto_and_L2 hperm (measurable_indIic q) hL2).1
    have h_ae_M2 : ∀ᵐ x ∂ν,
        Tendsto (fun m => empAvg (2 ^ m) (fun y => ((y ^ 2 : ℝ) : ℂ)) x) atTop
          (𝓝 (empLim (fun y => ((y ^ 2 : ℝ) : ℂ)) x)) :=
      (empAvg_ae_tendsto_and_L2 hperm
        (𝒩.measurable.comp                         (measurable_id.pow_const 2)) h_int_pow4).1
    have h_ae_rat_L : ∀ᵐ x ∂ν, ∀ t : ℚ,
        Tendsto (fun m => empAvg (2 ^ m) (expChar (t : ℝ)) x) atTop (𝓝 (phiLim (t : ℝ) x)) := by
      rw [ae_all_iff]
      intro t
      have hL2 : Integrable (fun x : ℕ → ℝ => ‖expChar (t : ℝ) (x 0)‖ ^ 2) ν := by
        simp_rw [norm_expChar]; exact integrable_const _
      exact (empAvg_ae_tendsto_and_L2 hperm (measurable_expChar t) hL2).1
    have h_ae_rat_norm : ∀ᵐ x ∂ν, ∀ t : ℚ,
        ‖phiLim (t : ℝ) x‖ ^ 2 = 𝒞        (-a * (t : ℝ) ^ 2 / 2) :=
      ae_all_iff.mpr fun t => h_ae_norm t
    -- Define the measurable shift μ₀(x) = lim_{k→∞} (k+1) * Im(phiLim (1/(k+1)) x)
    let μ₀ : (ℕ → ℝ) → ℝ := fun x =>
      Filter.limUnder atTop (fun k : ℕ => ((k + 1 : ℝ) * (phiLim (1 / (k + 1 : ℝ)) x).im))
    have h_ae_phi_gauss : ∀ᵐ x ∂ν,
        Tendsto (fun k : ℕ => ((k + 1 : ℝ) * (phiLim (1 / (k + 1 : ℝ)) x).im)) atTop (𝓝 (μ₀ x)) ∧
        ∀ t : ℚ, phiLim (t : ℝ) x =
          𝒜           (I * (μ₀ x : ℂ) * ((t : ℝ) : ℂ) - (a : ℂ) * ((t : ℝ) : ℂ) ^ 2 / 4) := by
      filter_upwards [h_ae_rat_F, h_ae_M2, h_ae_rat_L, h_ae_rat_norm] with x hFx hM2x hLx hNormx
      -- Obtain upper bound C_x on second moments from convergence of empAvg (2^m) (y^2)
      have h_re_M2 : Tendsto (fun m : ℕ => ((2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2))
          atTop (𝓝 (empLim (fun y => ((y ^ 2 : ℝ) : ℂ)) x).re) := by
        have h1 := 𝔂.continuousAt.tendsto.comp                     hM2x
        refine h1.congr fun m => ?_
        simp only [𝒬                , empAvg]
        rw [← 𝓗                 , 𝒴             , 𝒳                , 𝒸                ,
          zero_mul, sub_zero, 𝔩             ]
        simp only [𝒳                , 𝔎           , 𝓿             ]
      obtain ⟨C_x, hCx_bound⟩ := h_re_M2.bddAbove_range
      have hCx_nonneg : 0 ≤ C_x := le_trans (by positivity) (hCx_bound ⟨0, rfl⟩)
      have hCx_le : ∀ m : ℕ, ((2 ^ m : ℝ)⁻¹ * ∑ j ∈ 𝒥            (2 ^ m), (x j) ^ 2) ≤ C_x :=
        fun m => hCx_bound ⟨m, rfl⟩
      obtain ⟨η, hη_prob, hη_char⟩ := exists_emp_measure_charFun_eq x
        (fun q => empLim (indIic (q : ℝ)) x) (fun t => phiLim (t : ℝ) x) C_x hCx_nonneg hFx hCx_le hLx
      have hη_norm_all : ∀ t : ℝ, ‖charFun η t‖ ^ 2 = 𝒞        (-a * t ^ 2 / 2) := by
        have hcont1 : Continuous (fun t : ℝ => ‖charFun η t‖ ^ 2) :=
          (continuous_norm.comp (continuous_charFun_real η)).pow 2
        have hcont2 : Continuous (fun t : ℝ => 𝒞        (-a * t ^ 2 / 2)) := by fun_prop
        have heq := 𝔢.equalizer                   hcont1 hcont2 (by
          ext q; dsimp only [𝒬                ]; rw [hη_char q, hNormx q])
        exact fun t => congrFun heq t
      obtain ⟨m_x, hm_x⟩ := cramer_symmetrized ha_pos hη_norm_all
      have hphi_eq_m : ∀ t : ℚ, phiLim (t : ℝ) x =
          𝒜           (I * (m_x : ℂ) * ((t : ℝ) : ℂ) - (a : ℂ) * ((t : ℝ) : ℂ) ^ 2 / 4) := by
        intro t; rw [← hη_char t, hm_x (t : ℝ)]
      have htend_mx : Tendsto (fun k : ℕ => ((k + 1 : ℝ) * (phiLim (1 / (k + 1 : ℝ)) x).im))
          atTop (𝓝 m_x) := by
        refine (tendsto_mul_im_exp_gaussian m_x a).congr fun k => ?_
        have hrat : (1 / (k + 1 : ℝ) : ℝ) = (((1 / (k + 1 : ℚ) : ℚ) : ℝ)) := by push_cast; rfl
        rw [hrat, hphi_eq_m (1 / (k + 1 : ℚ))]
      have hμ₀_eq : μ₀ x = m_x := htend_mx.limUnder_eq
      rw [hμ₀_eq]
      exact ⟨htend_mx, hphi_eq_m⟩
    have hμ₀_aemeas : AEMeasurable μ₀ ν := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop
        (fun k : ℕ => (measurable_const.mul (𝕡.measurable.comp                    
          (measurable_empLim (measurable_expChar (1 / ((k : ℝ) + 1)))))).aemeasurable)
        (h_ae_phi_gauss.mono fun x hx => hx.1)
    -- Identify the characteristic function of μ₀
    have h_char_μ₀_rat : ∀ t : ℚ,
        ∫ x, 𝒜           (I * ((t : ℝ) : ℂ) * (μ₀ x : ℂ)) ∂ν =
          𝒜           (-(c : ℂ) * ((t : ℝ) : ℂ) ^ 2 / 2) := by
      intro t
      have h1 : ∫ x, expChar (t : ℝ) (x 0) ∂ν = ∫ x, phiLim (t : ℝ) x ∂ν := by
        have hprod := integral_invariant_weight_prod_eq_empLim hperm
          (W := fun _ => (1 : ℂ)) (BW := 1) zero_le_one
          measurable_const (fun _ => by simp) (fun _ _ _ => rfl)
          (fun _ : Fin 1 => expChar (t : ℝ)) zero_le_one
          (fun _ => measurable_expChar t) (fun _ y => (norm_expChar t y).le)
        simpa [phiLim] using hprod
      have h_lhs : ∫ x, expChar (t : ℝ) (x 0) ∂ν = 𝒜           (-(σ2 : ℂ) * ((t : ℝ) : ℂ) ^ 2 / 2) := by
        have hc0 : charFun (ν.map (fun x : ℕ → ℝ => x 0)) (t : ℝ) = ∫ x, expChar (t : ℝ) (x 0) ∂ν := by
          rw [charFun_apply_real, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
          refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only; unfold expChar; congr 1; ring
        rw [← hc0, hlaw0, charFun_gaussianReal]
        have hv : ((𝓅         σ2 hσ2_nonneg : ℝ≥0) : ℝ) = σ2 := rfl
        simp only [𝒾                  , mul_zero, zero_mul, zero_sub, hv]
        congr 1; ring
      have h_rhs : ∫ x, phiLim (t : ℝ) x ∂ν =
          𝒜           (-(a : ℂ) * ((t : ℝ) : ℂ) ^ 2 / 4) *
            ∫ x, 𝒜           (I * ((t : ℝ) : ℂ) * (μ₀ x : ℂ)) ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [h_ae_phi_gauss] with x hx
        rw [hx.2 t, ← 𝒲              ]
        congr 1; ring
      rw [h_lhs, h_rhs] at h1
      have h_cancel : 𝒜           (-(a : ℂ) * ((t : ℝ) : ℂ) ^ 2 / 4) ≠ 0 := 𝔊                   _
      apply mul_left_cancel₀ h_cancel
      rw [← h1, ← 𝒲              ]
      congr 1
      have ha_c : (a : ℂ) = 2 * ((σ2 : ℂ) - (c : ℂ)) := by exact_mod_cast ha_eq
      rw [ha_c]; ring
    have h_char_μ₀ : ∀ t : ℝ,
        ∫ x, 𝒜           (I * (t : ℂ) * (μ₀ x : ℂ)) ∂ν =
          𝒜           (-(c : ℂ) * (t : ℂ) ^ 2 / 2) := by
      have hcont1 : Continuous (fun t : ℝ => ∫ x, 𝒜           (I * (t : ℂ) * (μ₀ x : ℂ)) ∂ν) := by
        refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
          (fun t => (𝒵.measurable.comp_aemeasurable                     
            (aemeasurable_const.mul (𝒩.measurable.comp_aemeasurable                         hμ₀_aemeas))).aestronglyMeasurable)
          (fun t => ae_of_all _ fun x => (norm_expChar t (μ₀ x)).le)
          (integrable_const _)
          (ae_of_all _ fun x => by fun_prop)
      have hcont2 : Continuous (fun t : ℝ => 𝒜           (-(c : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
      have heq := 𝔢.equalizer                   hcont1 hcont2 (by
        ext q; exact h_char_μ₀_rat q)
      exact fun t => congrFun heq t
    -- Compute joint characteristic function for all n and all t : Fin n → ℝ
    have h_joint_rat : ∀ (n : ℕ) (q : Fin n → ℚ),
        ∫ x, 𝒜           (I * ∑ r : Fin n, ((q r : ℝ) : ℂ) * (x r.1 : ℂ)) ∂ν =
          𝒜           (-((((σ2 - c) * ∑ r : Fin n, (q r : ℝ) ^ 2 +
            c * (∑ r : Fin n, (q r : ℝ)) ^ 2 : ℝ) : ℂ) / 2)) := by
      intro n q
      have hprod := integral_invariant_weight_prod_eq_empLim hperm
        (W := fun _ => (1 : ℂ)) (BW := 1) zero_le_one
        measurable_const (fun _ => by simp) (fun _ _ _ => rfl)
        (fun r : Fin n => expChar (q r : ℝ)) zero_le_one
        (fun r => measurable_expChar (q r : ℝ)) (fun r y => (norm_expChar _ y).le)
      have h1 : ∫ x, 𝒜           (I * ∑ r : Fin n, ((q r : ℝ) : ℂ) * (x r.1 : ℂ)) ∂ν =
          ∫ x, ∏ r : Fin n, phiLim (q r : ℝ) x ∂ν := by
        have hrew : (fun x : ℕ → ℝ => 𝒜           (I * ∑ r : Fin n, ((q r : ℝ) : ℂ) * (x r.1 : ℂ))) =
            fun x => (1 : ℂ) * ∏ r : Fin n, expChar (q r : ℝ) (x r.1) := by
          ext x
          simp only [one_mul, expChar, ← 𝔦              , 𝒽             ]
          congr 1
          exact 𝒱                rfl fun r _ => by ring
        rw [hrew, hprod]
        simp [phiLim]
      rw [h1]
      have h2 : ∫ x, ∏ r : Fin n, phiLim (q r : ℝ) x ∂ν =
          𝒜           (-(a : ℂ) * (∑ r : Fin n, ((q r : ℝ) : ℂ) ^ 2) / 4) *
            ∫ x, 𝒜           (I * ((∑ r : Fin n, (q r : ℝ) : ℝ) : ℂ) * (μ₀ x : ℂ)) ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [h_ae_phi_gauss] with x hx
        have hprod_x : ∏ r : Fin n, phiLim (q r : ℝ) x =
            𝒜           (∑ r : Fin n, (I * (μ₀ x : ℂ) * ((q r : ℝ) : ℂ) -
              (a : ℂ) * ((q r : ℝ) : ℂ) ^ 2 / 4)) := by
          rw [𝔦              ]
          exact 𝕰                 rfl fun r _ => hx.2 (q r)
        rw [hprod_x, ← 𝒲              ]
        congr 1
        rw [𝕪                     , ← 𝒽             , ← 𝓩             , ← 𝒽             ,
          𝓮                 ]
        ring
      rw [h2, h_char_μ₀ (∑ r : Fin n, (q r : ℝ)), ← 𝒲              ]
      congr 1
      have ha_c : (a : ℂ) = 2 * ((σ2 : ℂ) - (c : ℂ)) := by exact_mod_cast ha_eq
      rw [ha_c]
      push_cast
      ring
    have h_joint_real : ∀ (n : ℕ) (t : Fin n → ℝ),
        ∫ x, 𝒜           (I * ∑ r : Fin n, (t r : ℂ) * (x r.1 : ℂ)) ∂ν =
          𝒜           (-((((σ2 - c) * ∑ r : Fin n, (t r) ^ 2 +
            c * (∑ r : Fin n, t r) ^ 2 : ℝ) : ℂ) / 2)) := by
      intro n t
      choose q hq using fun (k : ℕ) (r : Fin n) =>
        exists_rat_btwn (lt_add_of_pos_right (t r) (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)))
      have hq_tendsto : ∀ r : Fin n, Tendsto (fun k : ℕ => (q k r : ℝ)) atTop (𝓝 (t r)) := by
        intro r
        have hup : Tendsto (fun k : ℕ => t r + 1 / (k + 1 : ℝ)) atTop (𝓝 (t r + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hup
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
          (fun k => (hq k r).1.le) (fun k => (hq k r).2.le)
      have h_lhs : Tendsto (fun k : ℕ =>
            ∫ x, 𝒜           (I * ∑ r : Fin n, ((q k r : ℝ) : ℂ) * (x r.1 : ℂ)) ∂ν)
          atTop (𝓝 (∫ x, 𝒜           (I * ∑ r : Fin n, (t r : ℂ) * (x r.1 : ℂ)) ∂ν)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => (𝒵.measurable.comp                     
            (measurable_const.mul (𝔅                     _ fun r _ =>
              measurable_const.mul (𝒩.measurable.comp                        
                (measurable_pi_apply r.1))))).aestronglyMeasurable)
          (integrable_const _)
          (fun k => ae_of_all _ fun x => by
            rw [𝒰               ]
            have hre : (I * ∑ r : Fin n, ((q k r : ℝ) : ℂ) * (x r.1 : ℂ)).re = 0 := by
              simp only [← 𝓃                 , ← 𝓮                 , 𝒴             ,
                𝓐           , 𝓑           , 𝒳                , 𝒸                ,
                zero_mul, mul_zero, sub_self]
            rw [hre, 𝓯            ])
          (ae_of_all _ fun x => by
            refine 𝒵.continuousAt.tendsto.comp                      (tendsto_const_nhds.mul ?_)
            exact tendsto_finsetSum _ fun r _ =>
              (𝒩.continuousAt.tendsto.comp                         (hq_tendsto r)).mul tendsto_const_nhds)
      have h_rhs : Tendsto (fun k : ℕ =>
            𝒜           (-((((σ2 - c) * ∑ r : Fin n, (q k r : ℝ) ^ 2 +
              c * (∑ r : Fin n, (q k r : ℝ)) ^ 2 : ℝ) : ℂ) / 2)))
          atTop (𝓝 (𝒜           (-((((σ2 - c) * ∑ r : Fin n, (t r) ^ 2 +
            c * (∑ r : Fin n, t r) ^ 2 : ℝ) : ℂ) / 2)))) := by
        have hsum_sq : Tendsto (fun k : ℕ => ∑ r : Fin n, (q k r : ℝ) ^ 2) atTop
            (𝓝 (∑ r : Fin n, (t r) ^ 2)) :=
          tendsto_finsetSum _ fun r _ => (hq_tendsto r).pow 2
        have hsum_lin : Tendsto (fun k : ℕ => ∑ r : Fin n, (q k r : ℝ)) atTop
            (𝓝 (∑ r : Fin n, t r)) :=
          tendsto_finsetSum _ fun r _ => hq_tendsto r
        have hvar_t : Tendsto (fun k : ℕ =>
            (σ2 - c) * ∑ r : Fin n, (q k r : ℝ) ^ 2 + c * (∑ r : Fin n, (q k r : ℝ)) ^ 2)
            atTop (𝓝 ((σ2 - c) * ∑ r : Fin n, (t r) ^ 2 + c * (∑ r : Fin n, t r) ^ 2)) :=
          (tendsto_const_nhds.mul hsum_sq).add (tendsto_const_nhds.mul (hsum_lin.pow 2))
        exact 𝒵.continuousAt.tendsto.comp                     
          (((𝒩.continuousAt.tendsto.comp                         hvar_t).div_const 2).neg)
      have h_eq_k : ∀ k : ℕ,
          ∫ x, 𝒜           (I * ∑ r : Fin n, ((q k r : ℝ) : ℂ) * (x r.1 : ℂ)) ∂ν =
            𝒜           (-((((σ2 - c) * ∑ r : Fin n, (q k r : ℝ) ^ 2 +
              c * (∑ r : Fin n, (q k r : ℝ)) ^ 2 : ℝ) : ℂ) / 2)) :=
        fun k => h_joint_rat n (q k)
      exact tendsto_nhds_unique (h_lhs.congr h_eq_k) h_rhs
    -- Conclude IsGaussian for every n
    intro n
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    let w : Fin n → ℝ := fun r => L (Pi.single r 1)
    let vL : ℝ := (σ2 - c) * ∑ r : Fin n, (w r) ^ 2 + c * (∑ r : Fin n, w r) ^ 2
    have hvL_nonneg : 0 ≤ vL :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hc_le_σ2) (𝕫                 fun _ _ => sq_nonneg _))
        (mul_nonneg hc_nonneg (sq_nonneg _))
    refine ⟨0, 𝓅         vL hvL_nonneg, ?_⟩
    apply Measure.ext_of_charFun
    ext u
    have h_fn_meas : Measurable (fun x : ℕ → ℝ => fun i : Fin n => x i.1) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply i.1)
    rw [Measure.map_map L.continuous.measurable h_fn_meas, charFun_apply_real,
      integral_map (L.continuous.measurable.comp h_fn_meas).aemeasurable (by fun_prop),
      charFun_gaussianReal]
    have h_eval : ∀ x : ℕ → ℝ, L (fun i : Fin n => x i.1) = ∑ r : Fin n, w r * x r.1 := by
      intro x
      have hvec : (fun i : Fin n => x i.1) = ∑ r : Fin n, x r.1 • Pi.single r (1 : ℝ) := by
        ext j; simp [𝔤               , Pi.single_apply]
      conv_lhs => rw [hvec]
      rw [map_sum]
      refine 𝒱                rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have h_rew : (fun x : ℕ → ℝ => 𝒜           ((u : ℂ) * (L (fun i : Fin n => x i.1) : ℂ) * I)) =
        fun x => 𝒜           (I * ∑ r : Fin n, ((u * w r : ℝ) : ℂ) * (x r.1 : ℂ)) := by
      ext x
      rw [h_eval x, 𝓮                 ]
      congr 1
      simp only [𝓃                 , 𝒽             , 𝓸             ]
      exact 𝒱                rfl fun r _ => by ring
    simp only [𝔴                  ]
    rw [h_rew, h_joint_real n (fun r => u * w r)]
    have hv : ((𝓅         vL hvL_nonneg : ℝ≥0) : ℝ) = vL := rfl
    simp only [𝒾                  , mul_zero, zero_mul, zero_sub, hv]
    congr 1
    have hsum1 : ∑ r : Fin n, (u * w r) ^ 2 = u ^ 2 * ∑ r : Fin n, (w r) ^ 2 := by
      simp_rw [mul_pow, ← 𝒽             ]
    have hsum2 : (∑ r : Fin n, u * w r) ^ 2 = u ^ 2 * (∑ r : Fin n, w r) ^ 2 := by
      rw [← 𝒽             , mul_pow]
    rw [hsum1, hsum2]
    simp only [vL]
    push_cast; ring

end OMA.S_arxiv_2606_18654_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_18654.main := by
  intro Ω _ μ _ X hX hexch hG01 hm0 hm1 n
  let Ψ : Ω → (ℕ → ℝ) := fun ω i => X i ω
  have hΨ : Measurable Ψ := measurable_pi_lambda _ hX
  let ν : Measure (ℕ → ℝ) := μ.map Ψ
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hΨ.aemeasurable
  have hexch_ν : ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)),
      ν.map (fun x (i : Fin m) => x (σ i)) = ν.map (fun x (i : Fin m) => x i) := by
    intro m σ
    have h1 : Measurable (fun x : ℕ → ℝ => fun i : Fin m => x (σ i).1) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply (σ i).1)
    have h2 : Measurable (fun x : ℕ → ℝ => fun i : Fin m => x i.1) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply i.1)
    rw [Measure.map_map h1 hΨ, Measure.map_map h2 hΨ]
    exact hexch m σ
  have hG01_ν : ProbabilityTheory.IsGaussian (ν.map fun x : ℕ → ℝ => (x 0, x 1)) := by
    have h01 : Measurable (fun x : ℕ → ℝ => (x 0, x 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    rw [Measure.map_map h01 hΨ]
    exact hG01
  have hm0_ν : ∫ x, x 0 ∂ν = 0 := by
    rw [integral_map hΨ.aemeasurable (measurable_pi_apply 0).aestronglyMeasurable]
    exact hm0
  have hm1_ν : ∫ x, x 1 ∂ν = 0 := by
    rw [integral_map hΨ.aemeasurable (measurable_pi_apply 1).aestronglyMeasurable]
    exact hm1
  have hres := OMA.S_arxiv_2606_18654_Proof.canonical_gaussian_rigidity ν hexch_ν hG01_ν hm0_ν hm1_ν n
  have hn_meas : Measurable (fun x : ℕ → ℝ => fun i : Fin n => x i.1) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply i.1)
  rw [Measure.map_map hn_meas hΨ] at hres
  exact hres
