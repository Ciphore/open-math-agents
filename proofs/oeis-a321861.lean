import OMAStatements.S_oeis_a321861
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒬,vonMangoldt_nonneg → 𝓑,vonMangoldt_le_log → 𝔏,vonMangoldt_eq_zero_iff → 𝖅,vonMangoldt_apply_prime → 𝖆,vonMangoldt_apply_pow → 𝖇
open Complex renaming exp → 𝒞,norm_real → 𝒡,continuous_ofReal → 𝒤,norm_cpow_eq_rpow_re_of_pos → 𝒥,Gamma → 𝒰,log → 𝒱,norm_exp_ofReal_mul_I → 𝒼,normSq_eq_norm_sq → 𝒽,exp_add → 𝒾,re → 𝓁,continuousAt_ofReal_cpow_const → 𝓆,cpow_ne_zero_iff → 𝓊,ofReal_log → 𝓋,abs_re_le_norm → 𝓐,ofReal_re → 𝓖,ofReal_zero → 𝓢,canonicalFactor → 𝓣,ext → 𝓦,continuous_re → 𝓬,slitPlane → 𝓭,ofReal_im → 𝓮,cpow_def_of_ne_zero → 𝓯,ofReal → 𝓳,exp_ne_zero → 𝓴,hasSum_taylorSeries_on_ball → 𝓺,continuous_conj → 𝓼,exp_sub → 𝔇,ofReal_mul → 𝔋,ofRealCLM → 𝔑,conj_conj → 𝔒,reCLM → 𝔔,continuous_exp → 𝔚,sub_re → 𝔢,mul_re → 𝔣,ofReal_cpow → 𝔩,im → 𝔬,re_le_norm → 𝔭,ofReal_neg → 𝔮,I_sq → 𝔱,real_smul → 𝔲,canonicalFactor_apply → 𝔹,ofReal_natCast → 𝕉,hasDerivAt_exp → 𝕊,abs_im_le_norm → 𝕌,normSq_apply → 𝕖,div_ofNat_im → 𝕗,reCLM_apply → 𝕝,exp_nat_mul → 𝕞,ofReal_exp → 𝕟,normSq_sub → 𝕠,exp_mul_I → 𝕥,norm_exp → 𝕭,exp_zero → 𝕮,cpow_add → 𝕯,conj_re → 𝕷,sub_im → 𝕼,re_sum → 𝕽,one_re → 𝕾,one_im → 𝕿,norm_I → 𝖀,neg_re → 𝖁,mul_im → 𝖂,add_re → 𝖃,I_re → 𝖊,I_im → 𝖋,arg → 𝖑,zero_re → Ē,sin_neg → ē,re_ofReal_mul → Ĕ,one_mem_slitPlane → ĕ,ofReal_pow → Ė,ofReal_one → ė,ofReal_div → Ę,ofReal_cos → ę,norm_le_abs_re_add_abs_im → Ě,norm_conj → ě,norm_canonicalFactor_eval_circle_eq_one → Ĝ,normSq_ofReal → ĝ,normSq_mul → Ğ,normSq_conj → ğ,normSq → Ġ,log_re → ġ,log_im → Ģ,log_exp → ģ,exp_sum → Ĥ,exp_ofReal_mul_I_re → ĥ,exp_ofReal_mul_I_im → Ħ,exp_log → ħ,exp_conj → Ĩ,exists_continuousOn_eqOn_exp_comp → ĩ,div_re → Ī,div_ofNat_re → ī,differentiable_exp → Ĭ,differentiableAt_Gamma → ĭ,cpow_conj → Į,cos_neg → į,conj_tsum → İ,conj_ofReal → ı,conj_natCast → Ĳ,conj_I → ĳ,arg_ofReal_of_nonneg → Ĵ,add_im → ĵ,abs_arg_le_pi → Ķ,Gamma_ofReal → ķ,Gamma_eq_integral → ĸ
open ENNReal renaming ofReal_lt_top → 𝓫,ofReal → 𝓲,ofReal_tsum_of_nonneg → 𝔸
open Filter renaming Tendsto → 𝒪,atTop → 𝒸,eventually_atTop → 𝓾,eventually_ge_atTop → 𝕃,mem_of_superset → 𝕏,tendsto_congr' → 𝕕,cocompact → 𝕶,atBot → 𝖐,tendsto_neg_atTop_atBot → ŉ
open Filter.Eventually renaming of_forall → 𝒶,mono → 𝖌
open Finset renaming mem_filter → 𝒦,range → 𝒭,sum_le_sum_of_subset_of_nonneg → 𝒵,sum_congr → 𝒿,sum_le_sum → 𝓃,mem_range → 𝓍,mul_sum → 𝓔,sum_range_succ → 𝓙,Icc → 𝓚,sum_sub_distrib → 𝓧,sum_filter_add_sum_filter_not → 𝓸,sum_div → 𝔀,mem_Icc → 𝔍,sum_boole → 𝔘,mem_image → 𝔙,sum_mul → 𝔧,disjoint_left → 𝔨,mem_biUnion → 𝔯,mem_sigma → 𝔷,abs_sum_le_sum_abs → 𝕆,sum_add_distrib → 𝕎,sum_range_add → 𝕛,sum_eq_zero → 𝕣,sum_biUnion → 𝕤,sum_nonneg → 𝕫,prod_congr → 𝕬,sum_image → 𝕴,sum_apply → 𝕵,sum_bij → 𝖄,sum_union → Ĺ,sum_sigma → ĺ,sum_insert → Ļ,sum_filter_of_ne → ļ,sum_empty → Ľ,sum_Icc_succ_top → ľ,range_add_one → Ŀ,not_nonempty_iff_eq_empty → ŀ,mem_union → Ł,mem_coe → ł,le_sup' → Ń,filter_subset → ń,filter_insert → Ņ,filter_filter → ņ,card_le_card → Ň,card_filter_le → ň
open Function renaming mem_support → 𝓒,uncurry → 𝔖,mem_mulSupport → 𝕅,mulSupport → 𝕓,comp_apply → 𝕔,comp_def → đ
open Function.locallyFinsuppWithin renaming apply_eq_zero_of_notMem → 𝓎,coe_zero → 𝔃
open Int renaming cast_zero → 𝕑,castRingHom → 𝖏
open MeasureTheory renaming setIntegral_congr_fun → 𝒨,integral_const_mul → 𝒯,setIntegral_union → 𝓂,setIntegral_mono_on → 𝓵,integral_image_eq_integral_abs_deriv_smul → 𝔂,integral_integral_swap → 𝔛,integral_mul_const → 𝔥,integral_indicator → 𝔦,tendsto_integral_filter_of_dominated_convergence → 𝖞,setIntegral_univ → 𝖟,setIntegral_le_integral → Ā,setIntegral_const → ā,ofReal_integral_eq_lintegral_ofReal → Ă,norm_integral_le_integral_norm → ă,lintegral_tsum → Ą,lintegral_congr_ae → ą,integral_sub_right_eq_self → Ć,integral_sub_left_eq_self → ć,integral_neg → Ĉ,integral_add_right_eq_self → ĉ,integral_add → Ċ,integral_Ici_eq_integral_Ioi → ċ,integrableOn_image_iff_integrableOn_abs_deriv_smul → Č,ae_iff → č
open MeasureTheory.Measure renaming quasiMeasurePreserving_fst → 𝓿
open Nat renaming cast_nonneg → 𝓈,mem_primesLE → 𝓏,measurable_floor → 𝓗,primesLE → 𝓛,floor_le → 𝓜,pow_le_pow_right → 𝓠,Prime → 𝓱,le_floor → 𝔅,lt_floor_add_one → 𝔉,succ_ne_zero → 𝔞,count → 𝔿,lt_pow_succ_log_self → 𝕒,le_ceil → 𝕦,le_log_of_pow_le → 𝕪,pow_log_le_self → 𝕲,pow_le_pow_left → 𝕳,log_mono_right → 𝕺,floor_le_of_le → 𝕻,lt_succ_iff → 𝖎,count_succ → 𝖕,factorial → 𝖚,le_sqrt' → 𝖛,cast_sub → 𝖜,cast_pow → 𝖝
open Real renaming log → 𝒜,exp → 𝒠,norm_of_nonneg → 𝒢,sqrt → 𝒣,log_nonneg → 𝒧,rpow_nonneg → 𝒩,exp_pos → 𝒲,norm_eq_abs → 𝒳,rpow_le_rpow_of_exponent_le → 𝒴,sin → 𝒹,log_le_log → 𝒺,cos → 𝒻,sqrt_nonneg → 𝓀,log_le_sub_one_of_pos → 𝓇,measurable_log → 𝓉,continuousAt_rpow_const → 𝓌,pi_pos → 𝓘,sqrt_pos → 𝓡,exp_le_one_iff → 𝓥,GammaIntegral_convergent → 𝓨,log_exp → 𝓩,Gamma_eq_integral → 𝓪,rpow_add → 𝓰,log_pow → 𝓶,log_pos → 𝓷,continuous_exp → 𝓻,exp_le_exp → 𝓽,sqrt_le_sqrt → 𝔄,log_div → 𝔌,rpow_le_rpow_of_nonpos → 𝔎,Gamma → 𝔐,rpow_le_rpow → 𝔗,pi_gt_three → 𝔜,sq_sqrt → 𝔟,log_mul → 𝔡,continuous_sqrt → 𝔪,fourier_real_eq_integral_exp_smul → 𝔫,rpow_le_one_of_one_le_of_nonpos → 𝔰,log_two_lt_d9 → 𝔳,rpow_lt_one_of_one_lt_of_neg → 𝔴,exp_add → 𝔵,sqrt_eq_rpow → 𝔶,volume_Ioo → 𝕂,Gamma_nat_eq_factorial → 𝕄,log_sqrt → 𝕍,sqrt_sq → 𝕘,exp_log → 𝕙,rpow_def_of_pos → 𝕢,hasDerivAt_exp → 𝕨,add_one_le_exp → 𝕩,exp_one_lt_d9 → 𝕰,exp_injective → 𝕱,sqrt_le_left → 𝕸,rpow_natCast → 𝕹,pi_lt_four → 𝖈,one_le_exp → 𝖉,rpow_zero → 𝖍,rpow_one → 𝖒,log_rpow → 𝖓,cos_zero → 𝖔,log_one → 𝖗,le_sqrt → 𝖘,cos_neg → 𝖙
open Set renaming mem_univ → 𝓅,indicator_of_notMem → 𝔁,uIcc_of_le → 𝔆,indicator_of_mem → 𝔈,subset_univ → 𝔊,uIoc_of_le → 𝔓,Ioi_subset_Ioi → 𝔕,EqOn → 𝔝,inter_subset_right → 𝔤,disjoint_left → 𝔺,mem_Ioi → 𝕀,mem_Ici → 𝕁,uIcc → 𝕇,mem_union → 𝕐,Ioc_subset_Ioi_self → 𝕚,inter_subset_left → 𝕡,PairwiseDisjoint → 𝕧,mem_image → 𝖖,mem_Ioc → Ď,InjOn → ď,uIoc → Đ
open Set.Finite renaming mem_toFinset → 𝓹


/-! Direct analytic proof of Littlewood sign changes for Chebyshev bias mod 3 (port of the mod 4 proof to the even character (8/n)). -/

open Complex Real Filter Finset MeasureTheory Topology
open scoped ComplexConjugate

namespace StrategyA

def χ₃ : MulChar (ZMod 8) ℤ where
  toFun x := if x = 1 ∨ x = 7 then 1 else if x = 3 ∨ x = 5 then -1 else 0
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

noncomputable abbrev χ₄c : DirichletCharacter ℂ 8 := χ₃.ringHomComp (𝖏               ℂ)

lemma χ₃_nat_eq_if_mod_three (n : ℕ) :
    χ₃ (n : ZMod 8) = if n % 8 = 1 ∨ n % 8 = 7 then 1
      else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0 := by
  have h : (n : ZMod 8) = ((n % 8 : ℕ) : ZMod 8) := by simp
  rw [h]
  have : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases (n % 8) <;> rfl

lemma χ₄c_even : χ₄c.Even := by
  change χ₄c (-1 : ZMod 8) = 1
  have : χ₃ (-1 : ZMod 8) = 1 := by decide
  simp [χ₄c, this]

lemma χ₄c_isPrimitive : χ₄c.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive]
  have hdvd : χ₄c.conductor ∣ 8 := DirichletCharacter.conductor_dvd_level χ₄c
  have hne1 : χ₄c.conductor ≠ 1 := by
    intro h1
    have h := (DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1
    have h2 : χ₄c (3 : ZMod 8) = (1 : DirichletCharacter ℂ 8) (3 : ZMod 8) := by rw [h]
    have hu : IsUnit (3 : ZMod 8) := by decide
    rw [MulChar.one_apply hu] at h2
    have : χ₃ (3 : ZMod 8) = -1 := by decide
    simp [χ₄c, this] at h2
    norm_num at h2
  have key : ∀ c : ℕ, c = 2 ∨ c = 4 → χ₄c.conductor ≠ c := by
    rintro c hc h
    have hfac := DirichletCharacter.factorsThrough_conductor χ₄c
    rw [h] at hfac
    obtain ⟨hd, ψ, hψ⟩ := hfac
    have h51 : χ₄c (5 : ZMod 8) = χ₄c (1 : ZMod 8) := by
      have hu5 : IsUnit (5 : ZMod 8) := by decide
      have hu1 : IsUnit (1 : ZMod 8) := by decide
      rw [hψ, ← hu5.unit_spec, ← hu1.unit_spec,
          DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd hu5.unit,
          DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd hu1.unit]
      congr 1
      rw [hu5.unit_spec, hu1.unit_spec]
      rcases hc with rfl | rfl <;> decide
    have h5 : χ₃ (5 : ZMod 8) = -1 := by decide
    have h1' : χ₃ (1 : ZMod 8) = 1 := by decide
    simp [χ₄c, h5, h1'] at h51
    norm_num at h51
  have hne2 := key 2 (Or.inl rfl)
  have hne4 := key 4 (Or.inr rfl)
  have hle : χ₄c.conductor ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : χ₄c.conductor <;> omega

noncomputable abbrev L₄ : ℂ → ℂ := DirichletCharacter.LFunction χ₄c

lemma χ₄c_apply_nat (n : ℕ) : χ₄c n = (χ₃ (n : ZMod 8) : ℂ) := by
  simp [χ₄c]

lemma χ₄c_ne_one : χ₄c ≠ 1 := by
  intro h
  have h2 : χ₄c (3 : ZMod 8) = (1 : DirichletCharacter ℂ 8) (3 : ZMod 8) := by rw [h]
  have hu : IsUnit (3 : ZMod 8) := by decide
  rw [MulChar.one_apply hu] at h2
  have : χ₃ (3 : ZMod 8) = -1 := by decide
  simp [χ₄c, this] at h2
  norm_num at h2

lemma χ₄c_inv : χ₄c⁻¹ = χ₄c := by
  ext x
  have hinv : χ₄c⁻¹ (x : ZMod 8) = (χ₄c (x : ZMod 8))⁻¹ := by
    simp [MulChar.inv_apply_eq_inv]
  rw [hinv]
  have hq : χ₃ (x : ZMod 8) = 0 ∨ χ₃ (x : ZMod 8) = 1 ∨ χ₃ (x : ZMod 8) = -1 := by
    fin_cases x <;> decide
  rcases hq with h | h | h <;> simp [χ₄c, h]

noncomputable def c3 : ℂ := ((𝒣         8 : ℝ) : ℂ)

@[simp] lemma c3_ne_zero : c3 ≠ 0 := by
  unfold c3
  exact_mod_cast (𝓡.mpr             (by norm_num : (0 : ℝ) < 8)).ne'

lemma log_sqrt_three_le : 𝒜        (𝒣         8) ≤ 11 / 10 := by
  rw [𝕍             (by norm_num)]
  have h8 : 𝒜        8 = 3 * 𝒜        2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, 𝓶           ]; norm_num
  have := 𝔳                 
  rw [h8]; linarith

lemma one_le_sqrt_three : (1 : ℝ) ≤ 𝒣         8 := by
  rw [𝖘            (by norm_num) (by norm_num)]; norm_num

lemma three_cpow_eq_c3 (z : ℂ) : (8 : ℂ) ^ (z - 1 / 2) = c3 ^ (2 * z - 1) := by
  rw [𝓯                           (by norm_num : (8 : ℂ) ≠ 0),
    𝓯                           c3_ne_zero]
  have hlog : 𝒱           (8 : ℂ) = 2 * 𝒱           c3 := by
    unfold c3
    rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, ← 𝓋                  (by norm_num),
      ← 𝓋                  (𝓀                8), 𝕍             (by norm_num)]
    push_cast; ring
  rw [hlog]; congr 1; ring

lemma differentiable_L₄ : Differentiable ℂ L₄ :=
  DirichletCharacter.differentiable_LFunction χ₄c_ne_one

def Sχ₄ (n : ℕ) : ℝ :=
  if n % 8 = 1 ∨ n % 8 = 2 then 1 else if n % 8 = 5 ∨ n % 8 = 6 then -1 else 0

lemma sum_χ₄_eq_Sχ₄ (n : ℕ) :
    (∑ k ∈ 𝓚          1 n, (χ₄c k : ℂ)) = (Sχ₄ n : ℂ) := by
  induction n with
  | zero => simp [Sχ₄]
  | succ n ih =>
    rw [ľ                       (by omega), ih, χ₄c_apply_nat, χ₃_nat_eq_if_mod_three]
    unfold Sχ₄
    have h3 : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨
        n % 8 = 6 ∨ n % 8 = 7 := by
      omega
    rcases h3 with h | h | h | h | h | h | h | h <;>
      simp [h, show (n + 1) % 8 = (n % 8 + 1) % 8 by omega] <;> norm_num

lemma Sχ₄_le_one (n : ℕ) : |Sχ₄ n| ≤ 2 := by
  unfold Sχ₄; split_ifs <;> norm_num

lemma aestronglyMeasurable_ofReal_cpow_Ioi (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  exact (𝓆                                      t w (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt

lemma measurable_Sχ₄_floor : Measurable (fun t : ℝ ↦ (Sχ₄ ⌊t⌋₊ : ℂ)) :=
  (measurable_of_countable (fun n : ℕ ↦ (Sχ₄ n : ℂ))).comp 𝓗                   

lemma L₄_eq_mul_integral {s : ℂ} (hs : 0 < s.re) :
    L₄ s = s * ∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let I : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hI_diff : DifferentiableOn ℂ I U := by
    intro z hz
    have hzre : 0 < z.re := hz
    let δ : ℝ := z.re / 2
    have hδ : 0 < δ := half_pos hzre
    have hbound_int : IntegrableOn (fun t : ℝ ↦ 𝒜        t * t ^ (-(δ + 1))) (Set.Ioi (1 : ℝ)) := by
      have h1 : LocallyIntegrableOn (fun t : ℝ ↦ 𝒜        t * t ^ (-(δ + 1))) (Set.Ici (1 : ℝ)) := by
        refine ContinuousOn.locallyIntegrableOn (fun t ht ↦ ?_) measurableSet_Ici
        have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
        exact (Real.continuousAt_log ht0).continuousWithinAt.mul
          (𝓌                            t _ (Or.inl ht0)).continuousWithinAt
      rw [← integrableOn_Ici_iff_integrableOn_Ioi]
      refine h1.integrableOn_of_isBigO_atTop (g := fun t : ℝ ↦ t ^ (-(δ / 2 + 1))) ?_ ?_
      · have hlog := (isLittleO_log_rpow_atTop (half_pos hδ)).isBigO
        refine (hlog.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ (-(δ + 1))) atTop)).trans ?_
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [one_mul, ← 𝓰             ht]
        have heq : δ / 2 + -(δ + 1) = -(δ / 2 + 1) := by ring
        rw [heq]
      · rw [integrableAtFilter_rpow_atTop_iff]
        linarith
    have hderiv : HasDerivAt I
        (∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (-(𝒜        t : ℂ) * (t : ℂ) ^ (-(z + 1)))) z := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
        (F := fun w t ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)))
        (F' := fun w t ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (-(𝒜        t : ℂ) * (t : ℂ) ^ (-(w + 1))))
        (bound := fun t ↦ 2 * (𝒜        t * t ^ (-(δ + 1))))
        (Metric.ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ (hbound_int.const_mul 2) ?_).2
      · refine Eventually.of_forall fun w ↦ ?_
        exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(w + 1)))
      · refine Integrable.mono'
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) zero_lt_one).const_mul 2) ?_ ?_
        · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
            (aestronglyMeasurable_ofReal_cpow_Ioi (-(z + 1)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, 𝒡                , 𝒳               ,
            𝒥                                   ht0]
          simpa using mul_le_mul_of_nonneg_right (Sχ₄_le_one ⌊t⌋₊) (𝒩                ht0.le _)
      · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (((𝒤.measurable.comp                         𝓉                  ).neg.aestronglyMeasurable).mul
            (aestronglyMeasurable_ofReal_cpow_Ioi (-(z + 1))))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hlog0 : 0 ≤ 𝒜        t := 𝒧               ht.le
        have hwre : δ < w.re := by
          have habs := 𝓐                      (w - z)
          rw [Metric.mem_ball, dist_eq_norm] at hw
          simp only [sub_re] at habs
          have h1 := (abs_lt.mp (habs.trans_lt hw)).1
          dsimp only [δ] at h1 ⊢
          linarith
        rw [norm_mul, norm_mul, norm_neg, 𝒡                , 𝒡                ,
          𝒳               , 𝒢                   hlog0,
          𝒥                                   ht0]
        calc |Sχ₄ ⌊t⌋₊| * (𝒜        t * t ^ (-(w + 1)).re)
            ≤ 2 * (𝒜        t * t ^ (-(w + 1)).re) := by
              gcongr; exact Sχ₄_le_one _
          _ = 2 * (𝒜        t * t ^ (-(w.re + 1))) := by simp
          _ ≤ 2 * (𝒜        t * t ^ (-(δ + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (𝒴                                ht.le (by linarith)) hlog0) (by norm_num)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
        have hcpow : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (-(u + 1)))
            ((t : ℂ) ^ (-(w + 1)) * 𝒱           (t : ℂ) * (-1)) w := by
          have h1 : HasDerivAt (fun u : ℂ ↦ -(u + 1)) (-1) w :=
            ((hasDerivAt_id w).add_const (1 : ℂ)).neg
          simpa [mul_assoc] using h1.const_cpow (Or.inl ht0)
        have hlogt : 𝒱           (t : ℂ) = (𝒜        t : ℂ) :=
          (𝓋                  (zero_lt_one.trans ht).le).symm
        have hmul := hcpow.const_mul (Sχ₄ ⌊t⌋₊ : ℂ)
        simpa only [hlogt, neg_mul, mul_neg, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
    exact hderiv.differentiableAt.differentiableWithinAt
  have hEq : 𝔝        L₄ (fun z ↦ z * I z) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_L₄.differentiableOn.analyticOnNhd hU_open)
      ((differentiableOn_id.mul hI_diff).analyticOnNhd hU_open)
      hU_conn (show (2 : ℂ) ∈ U by simp [U]) ?_
    have hnbhd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hnbhd] with z hz
    rw [L₄, DirichletCharacter.LFunction_eq_LSeries χ₄c hz]
    have hO : (fun n : ℕ ↦ ∑ k ∈ 𝓚          1 n, (χ₄c k : ℂ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨2, Eventually.of_forall fun n ↦ ?_⟩
      rw [sum_χ₄_eq_Sχ₄, 𝒡                , 𝒳               , 𝖍             ]
      simpa using Sχ₄_le_one n
    have hrep := LSeries_eq_mul_integral (fun n ↦ (χ₄c n : ℂ)) le_rfl (by linarith : (0 : ℝ) < z.re)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ₄c hz) hO
    rw [hrep]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sum_χ₄_eq_Sχ₄]
  exact hEq hs

lemma integrableOn_Sχ₄_rpow {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul 2) ?_ ?_
  · refine ((measurable_of_countable Sχ₄).comp 𝓗                   ).aestronglyMeasurable.mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact (𝓌                            t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [𝒳               , abs_mul, abs_of_nonneg (𝒩                (zero_lt_one.trans ht).le _)]
    exact mul_le_mul_of_nonneg_right (Sχ₄_le_one _) (𝒩                (zero_lt_one.trans ht).le _)

lemma L₄_ofReal_eq_integral {σ : ℝ} (hσ : 0 < σ) :
    L₄ (σ : ℂ) = 𝓳              (σ * ∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) := by
  have hrep := L₄_eq_mul_integral (s := (σ : ℂ)) (by simpa using hσ)
  have hcast : ∀ t ∈ Set.Ioi (1 : ℝ),
      (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
    intro t ht
    rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
      ← 𝔩                   (zero_lt_one.trans ht).le, 𝔋                 ]
  have hint : ∫ t in Set.Ioi (1 : ℝ), 𝓳              (Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) =
      𝓳              (∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) :=
    𝔑.integral_comp_comm                 (integrableOn_Sχ₄_rpow hσ)
  rw [setIntegral_congr_fun measurableSet_Ioi hcast] at hrep
  change L₄ ↑σ = ↑σ * ∫ t in Set.Ioi (1 : ℝ), 𝓳              (Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) at hrep
  rw [hint, ← 𝔋                 ] at hrep
  exact hrep

/-- Indicator of the residue class `1 (mod 5)` of `⌊t⌋`. -/
noncomputable def P5 (t : ℝ) : ℝ := if ⌊t⌋₊ % 8 = 1 ∨ ⌊t⌋₊ % 8 = 2 then 1 else 0

lemma measurable_P5 : Measurable P5 :=
  (measurable_of_countable (fun n : ℕ ↦ if n % 8 = 1 ∨ n % 8 = 2 then (1 : ℝ) else 0)).comp 𝓗                   

lemma P5_nonneg (t : ℝ) : 0 ≤ P5 t := by unfold P5; split_ifs <;> norm_num

lemma P5_le_one (t : ℝ) : P5 t ≤ 1 := by unfold P5; split_ifs <;> norm_num

lemma Sχ₄_floor_eq {t : ℝ} (ht : 1 < t) : Sχ₄ ⌊t⌋₊ = P5 t - P5 (t - 4) := by
  have hm : 1 ≤ ⌊t⌋₊ := 𝔅            (by simpa using ht.le)
  have hf : ⌊t - 4⌋₊ = ⌊t⌋₊ - 4 := by
    have := Nat.floor_sub_natCast t 4
    simpa using this
  unfold Sχ₄ P5
  rw [hf]
  have h8 : ⌊t⌋₊ % 8 = 0 ∨ ⌊t⌋₊ % 8 = 1 ∨ ⌊t⌋₊ % 8 = 2 ∨ ⌊t⌋₊ % 8 = 3 ∨ ⌊t⌋₊ % 8 = 4 ∨
      ⌊t⌋₊ % 8 = 5 ∨ ⌊t⌋₊ % 8 = 6 ∨ ⌊t⌋₊ % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · have : ¬((⌊t⌋₊ - 4) % 8 = 1 ∨ (⌊t⌋₊ - 4) % 8 = 2) := by omega
    simp [h, this]
  · have : ¬((⌊t⌋₊ - 4) % 8 = 1 ∨ (⌊t⌋₊ - 4) % 8 = 2) := by omega
    simp [h, this]
  · have : ¬((⌊t⌋₊ - 4) % 8 = 1 ∨ (⌊t⌋₊ - 4) % 8 = 2) := by omega
    simp [h, this]
  · have : ¬((⌊t⌋₊ - 4) % 8 = 1 ∨ (⌊t⌋₊ - 4) % 8 = 2) := by omega
    simp [h, this]
  · have : ¬((⌊t⌋₊ - 4) % 8 = 1 ∨ (⌊t⌋₊ - 4) % 8 = 2) := by omega
    simp [h, this]
  · have : (⌊t⌋₊ - 4) % 8 = 1 := by omega
    simp [h, this]
  · have : (⌊t⌋₊ - 4) % 8 = 2 := by omega
    simp [h, this]
  · have : ¬((⌊t⌋₊ - 4) % 8 = 1 ∨ (⌊t⌋₊ - 4) % 8 = 2) := by omega
    simp [h, this]

lemma P5_sub_two_eq_zero {t : ℝ} (ht : t < 5) : P5 (t - 4) = 0 := by
  unfold P5
  have : ⌊t - 4⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]; linarith
  simp [this]

lemma P5_eq_one_of_mem {t : ℝ} (ht : t ∈ Set.Ioo (1 : ℝ) 2) : P5 t = 1 := by
  unfold P5
  have : ⌊t⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith [ht.1])]; norm_num; exact ⟨ht.1.le, ht.2⟩
  simp [this]

lemma integrableOn_P5_rpow {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (hc : 0 ≤ c) (g : ℝ → ℝ)
    (hg : Measurable g) (hg_le : ∀ t, 1 < t → |g t| ≤ 1) :
    IntegrableOn (fun t : ℝ ↦ g t * (t + c) ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) zero_lt_one) ?_ ?_
  · refine (hg.mul ?_).aestronglyMeasurable
    exact (measurable_id.add_const c).pow_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [𝒳               , abs_mul, abs_of_nonneg (𝒩                (by linarith) _)]
    calc |g t| * (t + c) ^ (-(σ + 1)) ≤ 1 * (t + c) ^ (-(σ + 1)) :=
          mul_le_mul_of_nonneg_right (hg_le t ht) (𝒩                (by linarith) _)
      _ ≤ t ^ (-(σ + 1)) := by
          rw [one_mul]
          exact 𝔎                           ht0 (by linarith) (by linarith)

lemma shift_integral_P5 {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Set.Ioi (1 : ℝ), P5 (t - 4) * t ^ (-(σ + 1)) =
      ∫ u in Set.Ioi (1 : ℝ), P5 u * (u + 4) ^ (-(σ + 1)) := by
  have h1 : ∫ t in Set.Ioi (1 : ℝ), P5 (t - 4) * t ^ (-(σ + 1)) =
      ∫ t in Set.Ici (5 : ℝ), P5 (t - 4) * t ^ (-(σ + 1)) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx ↦ show (1 : ℝ) < x by simp at hx; linarith) ?_
    intro t ht
    have : t < 5 := by simpa using ht.2
    simp [P5_sub_two_eq_zero this]
  rw [h1, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici,
    ← integral_indicator measurableSet_Ici,
    ← ĉ                                        _ (4 : ℝ)]
  congr 1
  funext u
  by_cases hu : 1 ≤ u
  · rw [𝔈                    (show u + 4 ∈ Set.Ici (5 : ℝ) by simp; linarith),
      𝔈                    (show u ∈ Set.Ici (1 : ℝ) from hu)]
    simp
  · rw [𝔁                       (show u + 4 ∉ Set.Ici (5 : ℝ) by simp; linarith),
      𝔁                       (show u ∉ Set.Ici (1 : ℝ) from hu)]

lemma key_lower {σ : ℝ} (hσ : 0 < σ) :
    (1 - (2 : ℝ) ^ (-(σ + 1))) * (1 - (2 : ℝ) ^ (-σ)) ≤
      σ * ∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) := by
  have hP1 : IntegrableOn (fun t : ℝ ↦ P5 t * (t + 0) ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_P5_rpow hσ 0 le_rfl P5 measurable_P5 fun t _ ↦ by
      rw [abs_of_nonneg (P5_nonneg t)]; exact P5_le_one t
  have hP1' : IntegrableOn (fun t : ℝ ↦ P5 t * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
    simpa using hP1
  have hP2 : IntegrableOn (fun t : ℝ ↦ P5 (t - 4) * (t + 0) ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_P5_rpow hσ 0 le_rfl (fun t ↦ P5 (t - 4)) (measurable_P5.comp (measurable_id.sub_const 4))
      fun t _ ↦ by rw [abs_of_nonneg (P5_nonneg _)]; exact P5_le_one _
  have hP2' : IntegrableOn (fun t : ℝ ↦ P5 (t - 4) * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
    simpa using hP2
  have hP3 : IntegrableOn (fun t : ℝ ↦ P5 t * (t + 4) ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_P5_rpow hσ 4 (by norm_num) P5 measurable_P5 fun t _ ↦ by
      rw [abs_of_nonneg (P5_nonneg t)]; exact P5_le_one t
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) =
      ∫ t in Set.Ioi (1 : ℝ), P5 t * (t ^ (-(σ + 1)) - (t + 4) ^ (-(σ + 1))) := by
    have e1 : ∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (P5 t * t ^ (-(σ + 1)) - P5 (t - 4) * t ^ (-(σ + 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Sχ₄_floor_eq ht]; ring
    have e2 : ∫ t in Set.Ioi (1 : ℝ), P5 t * (t ^ (-(σ + 1)) - (t + 4) ^ (-(σ + 1))) =
        ∫ t in Set.Ioi (1 : ℝ), (P5 t * t ^ (-(σ + 1)) - P5 t * (t + 4) ^ (-(σ + 1))) := by
      congr 1; funext t; ring
    rw [e1, e2, integral_sub hP1' hP2', integral_sub hP1' hP3, shift_integral_P5 hσ]
  have hφ_nonneg : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ P5 t * (t ^ (-(σ + 1)) - (t + 4) ^ (-(σ + 1))) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    refine mul_nonneg (P5_nonneg t) (sub_nonneg.mpr ?_)
    exact 𝔎                           ht0 (by linarith) (by linarith)
  have hφ_int : IntegrableOn (fun t : ℝ ↦ P5 t * (t ^ (-(σ + 1)) - (t + 4) ^ (-(σ + 1))))
      (Set.Ioi (1 : ℝ)) := by
    have := hP1'.sub hP3
    refine this.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; ring
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi (1 : ℝ) := fun _ ht ↦ ht.1
  have hmono : ∫ t in Set.Ioo (1 : ℝ) 2, P5 t * (t ^ (-(σ + 1)) - (t + 4) ^ (-(σ + 1))) ≤
      ∫ t in Set.Ioi (1 : ℝ), P5 t * (t ^ (-(σ + 1)) - (t + 4) ^ (-(σ + 1))) := by
    refine setIntegral_mono_set hφ_int ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hφ_nonneg t ht
  have hlow : ∫ t in Set.Ioo (1 : ℝ) 2, (1 - (2 : ℝ) ^ (-(σ + 1))) * t ^ (-(σ + 1)) ≤
      ∫ t in Set.Ioo (1 : ℝ) 2, P5 t * (t ^ (-(σ + 1)) - (t + 4) ^ (-(σ + 1))) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun t ht ↦ ?_
    · exact ((integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) zero_lt_one).mono_set
        hsub).const_mul _
    · exact hφ_int.mono_set hsub
    · have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [P5_eq_one_of_mem ht, one_mul]
      have h2t : 2 * t ≤ t + 4 := by linarith [ht.2]
      have hle : (t + 4) ^ (-(σ + 1)) ≤ (2 * t) ^ (-(σ + 1)) :=
        𝔎                           (by positivity) h2t (by linarith)
      rw [Real.mul_rpow (by norm_num) ht0.le] at hle
      nlinarith [𝒩                ht0.le (-(σ + 1)), 𝒩                (show (0:ℝ) ≤ 2 by norm_num) (-(σ + 1))]
  have hval : ∫ t in Set.Ioo (1 : ℝ) 2, (1 - (2 : ℝ) ^ (-(σ + 1))) * t ^ (-(σ + 1)) =
      (1 - (2 : ℝ) ^ (-(σ + 1))) * ((1 - (2 : ℝ) ^ (-σ)) / σ) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    congr 1
    rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
      rw [𝔆              (by norm_num : (1 : ℝ) ≤ 2)] at h; linarith [h.1]⟩)]
    have h1 : -(σ + 1) + 1 = -σ := by ring
    rw [h1, Real.one_rpow]
    field_simp
    ring
  rw [hsplit]
  have := hlow.trans hmono
  rw [hval] at this
  have hσ' : σ * ((1 - (2 : ℝ) ^ (-(σ + 1))) * ((1 - (2 : ℝ) ^ (-σ)) / σ)) =
      (1 - (2 : ℝ) ^ (-(σ + 1))) * (1 - (2 : ℝ) ^ (-σ)) := by field_simp
  rw [← hσ']
  exact mul_le_mul_of_nonneg_left this hσ.le

lemma L₄_real_pos {σ : ℝ} (hσ : 0 < σ) : 0 < (L₄ (σ : ℂ)).re ∧ (L₄ (σ : ℂ)).im = 0 := by
  rw [L₄_ofReal_eq_integral hσ]
  refine ⟨?_, 𝓮                 _⟩
  rw [𝓖                ]
  refine lt_of_lt_of_le ?_ (key_lower hσ)
  have h1 : (2 : ℝ) ^ (-(σ + 1)) < 1 := 𝔴                                 (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-σ) < 1 := 𝔴                                 (by norm_num) (by linarith)
  exact mul_pos (by linarith) (by linarith)

lemma L₄_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : L₄ (σ : ℂ) ≠ 0 := by
  intro h
  have := (L₄_real_pos hσ).1
  rw [h, zero_re] at this
  linarith

lemma norm_L₄_le {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖L₄ s‖ ≤ 4 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  rw [L₄_eq_mul_integral hs0, norm_mul]
  have hint_le : ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 4 := by
    have hint_f : IntegrableOn (fun t : ℝ ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
      refine Integrable.mono'
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).const_mul 2) ?_ ?_
      · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, 𝒡                , 𝒳               ,
          𝒥                                   ht0]
        simpa using mul_le_mul_of_nonneg_right (Sχ₄_le_one _) (𝒩                ht0.le _)
    calc ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), ‖(Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), 2 * t ^ (-(s.re + 1)) := by
          refine setIntegral_mono_on hint_f.integrable.norm
            ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2)
            measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, 𝒡                , 𝒳               ,
            𝒥                                   ht0]
          simpa using mul_le_mul_of_nonneg_right (Sχ₄_le_one _) (𝒩                ht0.le _)
      _ = 2 * (1 / s.re) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one]
          simp [neg_div, one_div]
      _ ≤ 4 := by
          rw [mul_one_div, div_le_iff₀ hs0]; linarith
  calc ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * 4 := mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = 4 * ‖s‖ := mul_comm _ _

lemma L₄_real_ge_half {σ : ℝ} (hσ : 2 ≤ σ) : (1 : ℝ) / 2 ≤ (L₄ (σ : ℂ)).re := by
  have hσ0 : 0 < σ := by linarith
  rw [L₄_ofReal_eq_integral hσ0, 𝓖                ]
  refine le_trans ?_ (key_lower hσ0)
  have h1 : (2 : ℝ) ^ (-(σ + 1)) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (-(σ + 1)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
          𝒴                                (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have h2 : (2 : ℝ) ^ (-σ) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
          𝒴                                (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have h1' : 0 ≤ (2 : ℝ) ^ (-(σ + 1)) := by positivity
  have h2' : 0 ≤ (2 : ℝ) ^ (-σ) := by positivity
  nlinarith

lemma L₄_conj (s : ℂ) : L₄ (conj s) = conj (L₄ s) := by
  let g : ℂ → ℂ := fun z ↦ conj (L₄ (conj z))
  have hg_diff : Differentiable ℂ g := by
    intro z
    have hL := (differentiable_L₄ (conj z)).hasDerivAt
    have h1 : HasDerivAt g (conj (deriv L₄ (conj z))) z := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hL' := hasDerivAt_iff_tendsto_slope.mp hL
      have hconj_cont : Continuous (fun w : ℂ ↦ conj w) := 𝓼                      
      have hcomp : Tendsto (fun w : ℂ ↦ slope L₄ (conj z) (conj w)) (𝓝[≠] z) (𝓝 (deriv L₄ (conj z))) := by
        refine hL'.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(hconj_cont.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact fun heq ↦ hw (by simpa using congrArg (fun u : ℂ ↦ conj u) heq)
      have h2 := (hconj_cont.tendsto _).comp hcomp
      refine h2.congr fun w ↦ ?_
      simp [g, slope_def_field, map_div₀, map_sub]
    exact h1.differentiableAt
  have hEq : 𝔝        L₄ g Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ)
      (hg_diff.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (𝓅            (2 : ℂ)) ?_
    have hnbhd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hnbhd] with z hz
    have hzc : 1 < (conj z).re := by simpa using hz
    simp only [g, L₄, DirichletCharacter.LFunction_eq_LSeries χ₄c hz,
      DirichletCharacter.LFunction_eq_LSeries χ₄c hzc, LSeries]
    rw [İ                ]
    congr 1; ext n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, map_div₀, χ₄c_apply_nat, map_intCast]
      congr 1
      have harg : 𝖑           (n : ℂ) ≠ Real.pi := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Ĵ                            (𝓈               n)]
        exact 𝓘.ne          
      have hcp := Į                 (n : ℂ) (conj z) harg
      simpa using hcp
  have := hEq (𝓅            (conj s))
  simpa [g] using this

noncomputable def ξ₄ (s : ℂ) : ℂ :=
  c3 ^ s * DirichletCharacter.completedLFunction χ₄c s

lemma differentiable_ξ₄ : Differentiable ℂ ξ₄ := by
  unfold ξ₄
  exact (Differentiable.const_cpow differentiable_id (by norm_num)).mul
    (DirichletCharacter.differentiable_completedLFunction χ₄c_ne_one)

lemma ξ₄_eq_mul_L₄ (s : ℂ) (hs : ∀ n : ℕ, s ≠ -(2 * (n : ℂ))) :
    ξ₄ s = c3 ^ s * Complex.Gammaℝ s * L₄ s := by
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₄c s (Or.inr (by norm_num))
  rw [χ₄c_even.gammaFactor_def] at hL
  have hG : Complex.Gammaℝ s ≠ 0 := by
    intro h0
    rw [Complex.Gammaℝ_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    exact hs n hn
  unfold ξ₄ L₄
  rw [hL]
  field_simp [hG]

lemma ξ₄_eq_mul_L₄_of_re_gt {s : ℂ} (hs : 0 < s.re) :
    ξ₄ s = c3 ^ s * Complex.Gammaℝ s * L₄ s := by
  refine ξ₄_eq_mul_L₄ s fun n hn ↦ ?_
  have := congrArg 𝓁          hn
  simp at this
  linarith

lemma ξ₄_half_ne_zero : ξ₄ (1 / 2 : ℂ) ≠ 0 := by
  rw [ξ₄_eq_mul_L₄_of_re_gt (by norm_num)]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact 𝓊.mpr                        (Or.inl (by norm_num))
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  · convert L₄_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
    norm_num

lemma ξ₄_one_sub (s : ℂ) : ξ₄ (1 - s) = ξ₄ s := by
  have hfe : ∀ z : ℂ, ξ₄ (1 - z) = DirichletCharacter.rootNumber χ₄c * ξ₄ z := by
    intro z
    unfold ξ₄
    rw [χ₄c_isPrimitive.completedLFunction_one_sub z, χ₄c_inv]
    have h4 : (8 : ℂ) ^ (z - 1 / 2) = c3 ^ (2 * z - 1) := three_cpow_eq_c3 z
    have hpow : c3 ^ (1 - z) * (8 : ℂ) ^ (z - 1 / 2) = c3 ^ z := by
      rw [h4, ← 𝕯                _ _ c3_ne_zero]
      congr 1; ring
    calc c3 ^ (1 - z) * ((8 : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z)
        = (c3 ^ (1 - z) * (8 : ℂ) ^ (z - 1 / 2)) * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z := by ring
      _ = c3 ^ z * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z := by rw [hpow]
      _ = DirichletCharacter.rootNumber χ₄c *
          (c3 ^ z * DirichletCharacter.completedLFunction χ₄c z) := by ring
  have hroot : DirichletCharacter.rootNumber χ₄c = 1 := by
    have h12 := hfe (1 / 2 : ℂ)
    have hsub : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
    rw [hsub] at h12
    have hmul : DirichletCharacter.rootNumber χ₄c * ξ₄ (1 / 2 : ℂ) = 1 * ξ₄ (1 / 2 : ℂ) := by
      rw [one_mul]; exact h12.symm
    exact mul_right_cancel₀ ξ₄_half_ne_zero hmul
  rw [hfe s, hroot, one_mul]

noncomputable def J_sum (n : ℕ) : ℝ :=
  ∑ j ∈ 𝒭            (Nat.log 2 n),
    ∑ p ∈ (𝓛            n).filter (fun p => p ^ (j + 1) ≤ n),
      (χ₃ (p : ZMod 8) : ℝ) ^ (j + 1) / (j + 1 : ℕ)

lemma J_sum_eq_sum_vonMangoldt (n : ℕ) :
    (J_sum n : ℂ) = ∑ k ∈ 𝓚          1 n,
      χ₄c k * (𝒬                              k : ℂ) / (𝒜        k : ℂ) := by
  let f : ℕ → ℂ := fun k ↦ χ₄c k * (𝒬                              k : ℂ) / (𝒜        k : ℂ)
  have hsupp : ∑ k ∈ 𝓚          1 n, f k =
      ∑ k ∈ (𝓚          1 n).filter IsPrimePow, f k := by
    rw [ļ                      ]
    intro k _ hne
    by_contra hnp
    exact hne (by simp [f, 𝖅.mpr                                          hnp])
  rw [hsupp]
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (𝒭            (Nat.log 2 n)).sigma fun j ↦ (𝓛            n).filter (fun p ↦ p ^ (j + 1) ≤ n)
  have hLHS : (J_sum n : ℂ) = ∑ x ∈ S, f (x.2 ^ (x.1 + 1)) := by
    unfold J_sum
    push_cast
    rw [ĺ               ]
    refine 𝒿                rfl fun j _ ↦ 𝒿                rfl fun p hp ↦ ?_
    obtain ⟨hp', _⟩ := 𝒦.mp                 hp
    obtain ⟨_, hprime⟩ := 𝓏.mp                hp'
    have hlogp : 𝒜        p ≠ 0 := (𝓷            (by exact_mod_cast hprime.one_lt)).ne'
    have hlogpC : 𝒱           (p : ℂ) ≠ 0 := by
      rw [← 𝕉                     , ← 𝓋                  (𝓈               p)]
      exact Complex.ofReal_ne_zero.mpr hlogp
    have hΛ : 𝒬                              (p ^ (j + 1)) = 𝒜        p := by
      rw [𝖇                                        (𝔞                j),
        𝖆                                          hprime]
    have hlogpow : 𝒜        ((p ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * 𝒜        p := by
      rw [𝖝           , 𝓶           ]
    dsimp only [f]
    rw [hΛ, hlogpow, 𝖝           , map_pow, χ₄c_apply_nat]
    push_cast
    field_simp [hlogpC]
  rw [hLHS]
  refine 𝖄              (fun x _ ↦ x.2 ^ (x.1 + 1)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S, 𝔷               , 𝓍               , 𝒦                , 𝓏               ] at hx
    obtain ⟨_, ⟨⟨_, hprime⟩, hpow⟩⟩ := hx
    simp only [𝒦                , 𝔍             ]
    refine ⟨⟨Nat.one_le_pow _ _ hprime.pos, hpow⟩, hprime.isPrimePow.pow (𝔞                _)⟩
  · intro x hx y hy hxy
    simp only [S, 𝔷               , 𝓍               , 𝒦                , 𝓏               ] at hx hy
    have hpx : x.2.Prime := hx.2.1.2
    have hpy : y.2.Prime := hy.2.1.2
    have hp_eq : x.2 = y.2 := by
      have hdvd : x.2 ∣ y.2 ^ (y.1 + 1) := by
        rw [← hxy]; exact dvd_pow_self _ (𝔞                _)
      exact (Nat.prime_dvd_prime_iff_eq hpx hpy).mp (hpx.dvd_of_dvd_pow hdvd)
    have hj_eq : x.1 = y.1 := by
      rw [hp_eq] at hxy
      have := Nat.pow_right_injective hpy.two_le hxy
      omega
    cases x; cases y; simp_all
  · intro k hk
    simp only [𝒦                , 𝔍             ] at hk
    obtain ⟨⟨_, hkn⟩, hpp⟩ := hk
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, a, hp, ha, rfl⟩ := hpp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    refine ⟨⟨j, p⟩, ?_, rfl⟩
    simp only [S, 𝔷               , 𝓍               , 𝒦                , 𝓏               ]
    have hjlt : j < Nat.log 2 n := by
      have h2le : 2 ^ (j + 1) ≤ n := (𝕳                   hp.two_le (j + 1)).trans hkn
      have := 𝕪                    (by norm_num : 1 < 2) h2le
      omega
    have hpn : p ≤ n := (Nat.le_self_pow (𝔞                j) p).trans hkn
    exact ⟨hjlt, ⟨⟨hpn, hp⟩, hkn⟩⟩
  · intro _ _; rfl

/- Section 2: Pillar 1 (Landau's theorem and holomorphic logarithm of `L₄` on `Re(s) > 1/2`) -/

lemma exists_holomorphic_log_on_convex {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUne : U.Nonempty) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ U ∧ ∀ z ∈ U, 𝒞           (ℓ z) = f z := by
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U := hUc.contractibleSpace hUne
    exact SimplyConnectedSpace.ofContractible U
  have h0 : (0 : ℂ) ∉ f '' U := by
    rintro ⟨z, hz, hfz⟩
    exact hf0 z hz hfz
  obtain ⟨ℓ, hℓc, hℓexp⟩ := ĩ                                         hsc hUo hf.continuousOn h0
  have hℓexp' : ∀ z ∈ U, 𝒞           (ℓ z) = f z := fun z hz ↦ hℓexp hz
  refine ⟨ℓ, ?_, hℓexp'⟩
  intro z hz
  have hU_nhds : U ∈ 𝓝 z := hUo.mem_nhds hz
  have hcont_at : ContinuousAt ℓ z := hℓc.continuousAt hU_nhds
  have hball : {w : ℂ | ‖ℓ w - ℓ z‖ < Real.pi} ∈ 𝓝 z := by
    have hcont_sub : ContinuousAt (fun w ↦ ℓ w - ℓ z) z := hcont_at.sub continuousAt_const
    have hmem : Metric.ball (0 : ℂ) Real.pi ∈ 𝓝 (ℓ z - ℓ z) := by
      rw [sub_self]; exact Metric.ball_mem_nhds 0 𝓘          
    have hpre := hcont_sub.preimage_mem_nhds hmem
    filter_upwards [hpre] with w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have heq_nhds : ℓ =ᶠ[𝓝 z] fun w ↦ ℓ z + 𝒱           (f w / f z) := by
    filter_upwards [hU_nhds, hball] with w hwU hwb
    have hexp_sub : 𝒞           (ℓ w - ℓ z) = f w / f z := by
      rw [𝔇              , hℓexp' w hwU, hℓexp' z hz]
    have him : |(ℓ w - ℓ z).im| < Real.pi :=
      lt_of_le_of_lt (𝕌                      _) hwb
    have hlog : 𝒱           (𝒞           (ℓ w - ℓ z)) = ℓ w - ℓ z := by
      apply ģ              
      · linarith [(abs_lt.mp him).1]
      · linarith [(abs_lt.mp him).2]
    rw [← hexp_sub, hlog]
    ring
  have hdiff_at : DifferentiableAt ℂ (fun w ↦ ℓ z + 𝒱           (f w / f z)) z := by
    have hfz : f z ≠ 0 := hf0 z hz
    have hdiv : DifferentiableAt ℂ (fun w ↦ f w / f z) z :=
      (hf.differentiableAt hU_nhds).div_const (f z)
    have h1 : f z / f z ∈ 𝓭                 := by
      rw [div_self hfz]; exact ĕ                        
    have hclog : DifferentiableAt ℂ (fun w ↦ 𝒱           (f w / f z)) z :=
      DifferentiableAt.clog hdiv h1
    exact (differentiableAt_const (ℓ z)).add hclog
  exact (hdiff_at.congr_of_eventuallyEq heq_nhds).differentiableWithinAt

lemma eqOn_of_exp_eqOn_convex {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hexp : ∀ z ∈ U, 𝒞           (f z) = 𝒞           (g z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (heq₀ : f z₀ = g z₀) :
    𝔝        f g U := by
  have hsub_diff : DifferentiableOn ℂ (fun w ↦ f w - g w) U := hf.sub hg
  have hfderiv0 : ∀ z ∈ U, fderivWithin ℂ (fun w ↦ f w - g w) U z = 0 := by
    intro z hz
    have hUn : U ∈ 𝓝 z := hUo.mem_nhds hz
    have hfd := (hf.differentiableAt hUn).hasDerivAt
    have hgd := (hg.differentiableAt hUn).hasDerivAt
    have hsubd : HasDerivAt (fun w ↦ f w - g w) (deriv f z - deriv g z) z := hfd.sub hgd
    have hexp_eq : (fun w ↦ 𝒞           (f w - g w)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hUn] with w hw
      rw [𝔇              , hexp w hw, div_self (𝓴                   _)]
    have hd_exp : HasDerivAt (fun w ↦ 𝒞           (f w - g w))
        (𝒞           (f z - g z) * (deriv f z - deriv g z)) z := by
      have hc := (𝕊                      (f z - g z)).comp z hsubd
      exact hc
    have hd_one : HasDerivAt (fun w ↦ 𝒞           (f w - g w)) 0 z :=
      (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq hexp_eq
    have hsub0 : deriv f z - deriv g z = 0 :=
      (mul_eq_zero.mp (hd_exp.unique hd_one)).resolve_left (𝓴                   _)
    rw [hsub0] at hsubd
    rw [fderivWithin_of_isOpen hUo hz, hsubd.hasFDerivAt.fderiv]
    ext
    simp
  have hconst : ∀ z ∈ U, f z - g z = f z₀ - g z₀ := fun z hz ↦
    hUc.is_const_of_fderivWithin_eq_zero hsub_diff hfderiv0 hz hz₀
  intro z hz
  exact sub_eq_zero.mp ((hconst z hz).trans (sub_eq_zero.mpr heq₀))

lemma exists_bound_log_pow_mul_rpow_neg (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t → (𝒜        t) ^ k * t ^ (-δ) ≤ B := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact 𝔰                                    ht (by linarith)
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    refine ⟨((k : ℝ) / δ) ^ k, by positivity, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hlog_nonneg : 0 ≤ 𝒜        t := 𝒧               ht
    have hstep : (δ / k) * 𝒜        t ≤ t ^ (δ / (k : ℝ)) := by
      have h1 := 𝓇                          (Real.rpow_pos_of_pos ht0 (δ / (k : ℝ)))
      rw [𝖓             ht0] at h1
      linarith
    have hpow : ((δ / k) * 𝒜        t) ^ k ≤ (t ^ (δ / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) hstep k
    rw [mul_pow, ← 𝕹                 (t ^ (δ / (k : ℝ))) k, ← Real.rpow_mul ht0.le,
      div_mul_cancel₀ δ hkpos.ne'] at hpow
    have hmul : (𝒜        t) ^ k ≤ ((k : ℝ) / δ) ^ k * t ^ δ := by
      have hinv : ((k : ℝ) / δ) ^ k * ((δ / (k : ℝ)) ^ k * (𝒜        t) ^ k) = (𝒜        t) ^ k := by
        rw [← mul_assoc, ← mul_pow]
        have : ((k : ℝ) / δ) * (δ / (k : ℝ)) = 1 := by field_simp
        rw [this, one_pow, one_mul]
      calc (𝒜        t) ^ k
          = ((k : ℝ) / δ) ^ k * ((δ / (k : ℝ)) ^ k * (𝒜        t) ^ k) := hinv.symm
        _ ≤ ((k : ℝ) / δ) ^ k * t ^ δ := mul_le_mul_of_nonneg_left hpow (by positivity)
    calc (𝒜        t) ^ k * t ^ (-δ)
        ≤ (((k : ℝ) / δ) ^ k * t ^ δ) * t ^ (-δ) :=
          mul_le_mul_of_nonneg_right hmul (𝒩                ht0.le _)
      _ = ((k : ℝ) / δ) ^ k * (t ^ δ * t ^ (-δ)) := by ring
      _ = ((k : ℝ) / δ) ^ k := by rw [← 𝓰             ht0, add_neg_cancel, 𝖍             , mul_one]

lemma integrableOn_mellin_log_pow {A : ℝ → ℝ} (hAm : Measurable A) (hAnn : ∀ t, 1 < t → 0 ≤ A t)
    {σ₀ : ℝ} (hAint : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ₀ + 1))) (Set.Ioi (1 : ℝ)))
    (k : ℕ) {σ : ℝ} (hσ : σ₀ < σ) :
    IntegrableOn (fun t : ℝ ↦ A t * (𝒜        t) ^ k * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
  obtain ⟨B, hBpos, hB⟩ := exists_bound_log_pow_mul_rpow_neg k (sub_pos.mpr hσ)
  refine Integrable.mono' (hAint.const_mul B) ?_ ?_
  · refine ((hAm.mul (𝓉.pow_const                   k)).aestronglyMeasurable).mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact (𝓌                            t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog0 : 0 ≤ 𝒜        t := 𝒧               ht.le
    rw [𝒢                   (by positivity [hAnn t ht])]
    have hsplit : t ^ (-(σ + 1)) = t ^ (-(σ - σ₀)) * t ^ (-(σ₀ + 1)) := by
      rw [← 𝓰             ht0]; congr 1; ring
    rw [hsplit]
    calc A t * 𝒜        t ^ k * (t ^ (-(σ - σ₀)) * t ^ (-(σ₀ + 1)))
        = (𝒜        t ^ k * t ^ (-(σ - σ₀))) * (A t * t ^ (-(σ₀ + 1))) := by ring
      _ ≤ B * (A t * t ^ (-(σ₀ + 1))) :=
          mul_le_mul_of_nonneg_right (hB t ht.le) (mul_nonneg (hAnn t ht) (𝒩                ht0.le _))

lemma iteratedDeriv_mellin_nonneg {A : ℝ → ℝ} (hAm : Measurable A) (hAnn : ∀ t, 1 < t → 0 ≤ A t)
    {σ₀ : ℝ} (hAint : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ₀ + 1))) (Set.Ioi (1 : ℝ))) :
    ∀ k : ℕ, ∀ s : ℂ, σ₀ < s.re →
      HasDerivAt
        (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(𝒜        t : ℂ)) ^ k * (t : ℂ) ^ (-(z + 1)))
        (∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(𝒜        t : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(s + 1))) s ∧
      iteratedDeriv k (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(z + 1))) s =
        ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(𝒜        t : ℂ)) ^ k * (t : ℂ) ^ (-(s + 1)) := by
  have hstep : ∀ k : ℕ, ∀ s : ℂ, σ₀ < s.re →
      HasDerivAt
        (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(𝒜        t : ℂ)) ^ k * (t : ℂ) ^ (-(z + 1)))
        (∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(𝒜        t : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(s + 1))) s := by
    intro k s hs
    let δ : ℝ := (s.re - σ₀) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hs)
    have hσ' : σ₀ < σ₀ + δ := by linarith
    have hbound := integrableOn_mellin_log_pow hAm hAnn hAint (k + 1) hσ'
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := fun w t ↦ (A t : ℂ) * (-(𝒜        t : ℂ)) ^ k * (t : ℂ) ^ (-(w + 1)))
      (F' := fun w t ↦ (A t : ℂ) * (-(𝒜        t : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(w + 1)))
      (bound := fun t ↦ A t * (𝒜        t) ^ (k + 1) * t ^ (-((σ₀ + δ) + 1)))
      (Metric.ball_mem_nhds s hδ) ?_ ?_ ?_ ?_ hbound ?_).2
    · refine Eventually.of_forall fun w ↦ ?_
      have hm1 : Measurable (fun t : ℝ ↦ (A t : ℂ) * (-(𝒜        t : ℂ)) ^ k) :=
        (𝒤.measurable.comp                         hAm).mul
          (((𝒤.measurable.comp                         𝓉                  ).neg).pow_const k)
      exact hm1.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(w + 1)))
    · refine Integrable.mono' (integrableOn_mellin_log_pow hAm hAnn hAint k hs) ?_ ?_
      · have hm1 : Measurable (fun t : ℝ ↦ (A t : ℂ) * (-(𝒜        t : ℂ)) ^ k) :=
          (𝒤.measurable.comp                         hAm).mul
            (((𝒤.measurable.comp                         𝓉                  ).neg).pow_const k)
        exact hm1.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, norm_mul, norm_pow, norm_neg, 𝒡                , 𝒡                ,
          𝒢                   (hAnn t ht), 𝒢                   (𝒧               ht.le),
          𝒥                                   ht0]
        simp
    · have hm1 : Measurable (fun t : ℝ ↦ (A t : ℂ) * (-(𝒜        t : ℂ)) ^ (k + 1)) :=
        (𝒤.measurable.comp                         hAm).mul
          (((𝒤.measurable.comp                         𝓉                  ).neg).pow_const (k + 1))
      exact hm1.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hlog0 : 0 ≤ 𝒜        t := 𝒧               ht.le
      have hwre : σ₀ + δ < w.re := by
        have habs := 𝓐                      (w - s)
        rw [Metric.mem_ball, dist_eq_norm] at hw
        simp only [sub_re] at habs
        have h1 := (abs_lt.mp (habs.trans_lt hw)).1
        dsimp only [δ] at h1 ⊢
        linarith
      rw [norm_mul, norm_mul, norm_pow, norm_neg, 𝒡                , 𝒡                ,
        𝒢                   (hAnn t ht), 𝒢                   hlog0,
        𝒥                                   ht0]
      simp only [neg_re, add_re, one_re]
      exact mul_le_mul_of_nonneg_left
        (𝒴                                ht.le (by linarith))
        (mul_nonneg (hAnn t ht) (pow_nonneg hlog0 _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have hcpow : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (-(u + 1)))
          ((t : ℂ) ^ (-(w + 1)) * 𝒱           (t : ℂ) * (-1)) w := by
        have h1 : HasDerivAt (fun u : ℂ ↦ -(u + 1)) (-1) w :=
          ((hasDerivAt_id w).add_const (1 : ℂ)).neg
        simpa [mul_assoc] using h1.const_cpow (Or.inl ht0)
      have hlogt : 𝒱           (t : ℂ) = (𝒜        t : ℂ) :=
        (𝓋                  (zero_lt_one.trans ht).le).symm
      have hmul := hcpow.const_mul ((A t : ℂ) * (-(𝒜        t : ℂ)) ^ k)
      have heq_val : (A t : ℂ) * (-(𝒜        t : ℂ)) ^ k *
          ((t : ℂ) ^ (-(w + 1)) * 𝒱           (t : ℂ) * (-1)) =
          (A t : ℂ) * (-(𝒜        t : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(w + 1)) := by
        rw [hlogt, pow_succ]; ring
      rwa [heq_val] at hmul
  intro k
  induction k with
  | zero =>
    intro s hs
    exact ⟨hstep 0 s hs, by simp⟩
  | succ k ih =>
    intro s hs
    refine ⟨hstep (k + 1) s hs, ?_⟩
    rw [iteratedDeriv_succ]
    have heq_nbhd : iteratedDeriv k
        (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(z + 1))) =ᶠ[𝓝 s]
        fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(𝒜        t : ℂ)) ^ k * (t : ℂ) ^ (-(z + 1)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
      exact (ih z hz).2
    rw [heq_nbhd.deriv_eq, (hstep k s hs).deriv]

lemma differentiableAt_mellin_nonneg {A : ℝ → ℝ} (hAm : Measurable A) (hAnn : ∀ t, 1 < t → 0 ≤ A t)
    {σ₀ : ℝ} (hAint : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ₀ + 1))) (Set.Ioi (1 : ℝ)))
    {s : ℂ} (hs : σ₀ < s.re) :
    DifferentiableAt ℂ (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(z + 1))) s := by
  have hd := (iteratedDeriv_mellin_nonneg hAm hAnn hAint 0 s hs).1.differentiableAt
  simpa using hd

lemma landau_push_integrable {A : ℝ → ℝ} (hAm : Measurable A) (hAnn : ∀ t, 1 < t → 0 ≤ A t)
    {σ₁ c R r : ℝ} (hAint : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ₁ + 1))) (Set.Ioi (1 : ℝ)))
    (hc : σ₁ < c) (hr0 : 0 < r) (hrR : r < R)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (c : ℂ) R))
    (hGeq : G =ᶠ[𝓝 (c : ℂ)] fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(z + 1))) :
    IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(c - r + 1))) (Set.Ioi (1 : ℝ)) := by
  have hmem : ((c - r : ℝ) : ℂ) ∈ Metric.ball (c : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : ((c - r : ℝ) : ℂ) - (c : ℂ) = ((-r : ℝ) : ℂ) := by push_cast; ring
    rw [this, 𝒡                , 𝒳               , abs_neg, abs_of_pos hr0]
    exact hrR
  have htaylor := 𝓺                                   hG hmem
  let f : ℕ → ℝ → ℝ := fun k t ↦ A t * ((r * 𝒜        t) ^ k / (k.factorial : ℝ)) * t ^ (-(c + 1))
  let termR : ℕ → ℝ := fun k ↦ ∫ t in Set.Ioi (1 : ℝ), f k t
  have hf_int : ∀ k : ℕ, IntegrableOn (f k) (Set.Ioi (1 : ℝ)) := by
    intro k
    have hk : IntegrableOn
        (fun t : ℝ ↦ (r ^ k / (k.factorial : ℝ)) * (A t * (𝒜        t) ^ k * t ^ (-(c + 1))))
        (Set.Ioi (1 : ℝ)) :=
      (integrableOn_mellin_log_pow hAm hAnn hAint k hc).const_mul (r ^ k / (k.factorial : ℝ))
    exact hk.congr_fun (fun t _ ↦ by dsimp only [f]; rw [mul_pow]; ring) measurableSet_Ioi
  have hterm_eq : ∀ k : ℕ,
      (((k.factorial : ℂ)⁻¹ * (((c - r : ℝ) : ℂ) - (c : ℂ)) ^ k) • iteratedDeriv k G (c : ℂ)) =
      (termR k : ℂ) := by
    intro k
    rw [smul_eq_mul, hGeq.iteratedDeriv_eq k,
      (iteratedDeriv_mellin_nonneg hAm hAnn hAint k (c : ℂ) (by simpa using hc)).2]
    have hsub : ((c - r : ℝ) : ℂ) - (c : ℂ) = ((-r : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, ← integral_const_mul]
    have hcast : ∀ t ∈ Set.Ioi (1 : ℝ),
        ((k.factorial : ℂ)⁻¹ * ((-r : ℝ) : ℂ) ^ k) *
          ((A t : ℂ) * (-(𝒜        t : ℂ)) ^ k * (t : ℂ) ^ (-((c : ℂ) + 1))) =
        𝓳              (f k t) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [show -((c : ℂ) + 1) = ((-(c + 1) : ℝ) : ℂ) by push_cast; ring,
        ← 𝔩                   ht0.le]
      dsimp only [f]
      simp only [𝔋                 , Ę                 , Ė                 ,
        𝕉                     , 𝔮                 ]
      have hneg : (-(r : ℂ)) ^ k * (-(𝒜        t : ℂ)) ^ k = ((r : ℂ) * (𝒜        t : ℂ)) ^ k := by
        rw [← mul_pow]; ring_nf
      calc (↑k.factorial)⁻¹ * (-(r : ℂ)) ^ k *
            ((A t : ℂ) * (-(𝒜        t : ℂ)) ^ k * ((t ^ (-(c + 1)) : ℝ) : ℂ))
          = (A t : ℂ) * (((-(r : ℂ)) ^ k * (-(𝒜        t : ℂ)) ^ k) / (k.factorial : ℂ)) *
              ((t ^ (-(c + 1)) : ℝ) : ℂ) := by ring
        _ = (A t : ℂ) * (((r : ℂ) * (𝒜        t : ℂ)) ^ k / (k.factorial : ℂ)) *
              ((t ^ (-(c + 1)) : ℝ) : ℂ) := by rw [hneg]
    rw [setIntegral_congr_fun measurableSet_Ioi hcast]
    exact 𝔑.integral_comp_comm                 (hf_int k)
  have hsumR : Summable termR := by
    have h1 := (𝔔.hasSum             htaylor).summable
    refine h1.congr fun k ↦ ?_
    have hsm : ((k.factorial : ℂ)⁻¹ • ((((c - r : ℝ) : ℂ) - (c : ℂ)) ^ k • iteratedDeriv k G (c : ℂ))) =
        (((k.factorial : ℂ)⁻¹ * (((c - r : ℝ) : ℂ) - (c : ℂ)) ^ k) • iteratedDeriv k G (c : ℂ)) := by
      simp only [smul_eq_mul, mul_assoc]
    show (𝔔             ((k.factorial : ℂ)⁻¹ • ((((c - r : ℝ) : ℂ) - (c : ℂ)) ^ k • iteratedDeriv k G (c : ℂ)))) = termR k
    rw [hsm, hterm_eq k]
    simp
  have htermR_nn : ∀ k : ℕ, 0 ≤ termR k := by
    intro k
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog0 : 0 ≤ 𝒜        t := 𝒧               ht.le
    exact mul_nonneg (mul_nonneg (hAnn t ht) (by positivity)) (𝒩                ht0.le _)
  have hf_meas : ∀ k : ℕ, AEMeasurable (fun t ↦ 𝓲              (f k t)) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro k
    have h1 : Measurable (fun t : ℝ ↦ A t * ((r * 𝒜        t) ^ k / (k.factorial : ℝ))) :=
      hAm.mul (((measurable_const.mul 𝓉                  ).pow_const k).div_const _)
    have h2 : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(c + 1))) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (fun t ht ↦
        (𝓌                            t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt)
        measurableSet_Ioi
    exact (h1.aestronglyMeasurable.mul h2).aemeasurable.ennreal_ofReal
  have hlint_eq : ∀ k : ℕ,
      ∫⁻ t in Set.Ioi (1 : ℝ), 𝓲              (f k t) = 𝓲              (termR k) := by
    intro k
    rw [← Ă                                                 (hf_int k)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog0 : 0 ≤ 𝒜        t := 𝒧               ht.le
    exact mul_nonneg (mul_nonneg (hAnn t ht) (by positivity)) (𝒩                ht0.le _)
  have htonelli : ∫⁻ t in Set.Ioi (1 : ℝ), ∑' k : ℕ, 𝓲              (f k t) < ⊤ := by
    rw [Ą                            hf_meas]
    simp_rw [hlint_eq]
    rw [← 𝔸                             htermR_nn hsumR]
    exact 𝓫                    
  have hpoint : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      𝓲              (A t * t ^ (-(c - r + 1))) = ∑' k : ℕ, 𝓲              (f k t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog0 : 0 ≤ 𝒜        t := 𝒧               ht.le
    have hfk_nn : ∀ k : ℕ, 0 ≤ f k t := fun k ↦
      mul_nonneg (mul_nonneg (hAnn t ht) (by positivity)) (𝒩                ht0.le _)
    have hexp_sum : HasSum (fun k : ℕ ↦ (r * 𝒜        t) ^ k / (k.factorial : ℝ))
        (𝒠        (r * 𝒜        t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (r * 𝒜        t)
    have hfk_sum : HasSum (fun k ↦ f k t) (A t * t ^ (-(c - r + 1))) := by
      have h1 := (hexp_sum.mul_left (A t)).mul_right (t ^ (-(c + 1)))
      have h2 : A t * 𝒠        (r * 𝒜        t) * t ^ (-(c + 1)) = A t * t ^ (-(c - r + 1)) := by
        rw [mul_comm r, ← 𝕢                    ht0, mul_assoc, ← 𝓰             ht0]
        congr 2; ring
      rwa [h2] at h1
    rw [← 𝔸                             hfk_nn hfk_sum.summable, hfk_sum.tsum_eq]
  have hfin : HasFiniteIntegral (fun t : ℝ ↦ A t * t ^ (-(c - r + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    rw [HasFiniteIntegral]
    have h_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ‖A t * t ^ (-(c - r + 1))‖ₑ = ∑' k : ℕ, 𝓲              (f k t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hpoint] with t ht hpt
      have hnn : 0 ≤ A t * t ^ (-(c - r + 1)) :=
        mul_nonneg (hAnn t ht) (𝒩                (zero_lt_one.trans ht).le _)
      rw [Real.enorm_eq_ofReal hnn, hpt]
    rw [ą                                h_ae]
    exact htonelli
  refine ⟨?_, hfin⟩
  refine hAm.aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
  exact (𝓌                            t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt

lemma abs_J_sum_le (n : ℕ) : |J_sum n| ≤ (n : ℝ) := by
  have h := J_sum_eq_sum_vonMangoldt n
  have hnorm : |J_sum n| = ‖(J_sum n : ℂ)‖ := by rw [𝒡                , 𝒳               ]
  rw [hnorm, h]
  calc ‖∑ k ∈ 𝓚          1 n, χ₄c k * (𝒬                              k : ℂ) / (𝒜        k : ℂ)‖
      ≤ ∑ k ∈ 𝓚          1 n, ‖χ₄c k * (𝒬                              k : ℂ) / (𝒜        k : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ 𝓚          1 n, (1 : ℝ) := by
        refine 𝓃                 fun k hk ↦ ?_
        by_cases hk1 : k = 1
        · simp [hk1]
        · have h1k : 1 < k := by have := (𝔍.mp              hk).1; omega
          have hlogpos : 0 < 𝒜        (k : ℝ) := 𝓷            (by exact_mod_cast h1k)
          rw [norm_div, norm_mul, 𝒡                , 𝒡                ,
            𝒢                   𝓑                                    ,
            𝒢                   hlogpos.le, div_le_one hlogpos]
          calc ‖χ₄c k‖ * 𝒬                              k
              ≤ 1 * 𝒬                              k :=
                mul_le_mul_of_nonneg_right (χ₄c.norm_le_one k) 𝓑                                    
            _ = 𝒬                              k := one_mul _
            _ ≤ 𝒜        k := 𝔏                                    
    _ = (n : ℝ) := by simp

noncomputable def logL₄Series (s : ℂ) : ℂ :=
  LSeries (fun n ↦ χ₄c n * (𝒬                              n : ℂ) / (𝒜        n : ℂ)) s

lemma exp_logL₄Series {s : ℂ} (hs : 1 < s.re) : 𝒞           (logL₄Series s) = L₄ s := by
  rw [L₄, DirichletCharacter.LFunction_eq_LSeries χ₄c hs, logL₄Series,
    DirichletCharacter.LSeries_eq_exp_LSeries χ₄c hs]

lemma logL₄Series_eq_mul_integral {s : ℂ} (hs : 1 < s.re) :
    logL₄Series s = s * ∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let f : ℕ → ℂ := fun n ↦ χ₄c n * (𝒬                              n : ℂ) / (𝒜        n : ℂ)
  have hO : (fun n : ℕ ↦ ∑ k ∈ 𝓚          1 n, ‖f k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    rw [𝖒            , one_mul, 𝒢                   (𝕫                 fun _ _ ↦ norm_nonneg _),
      𝒢                   (𝓈               n)]
    calc ∑ k ∈ 𝓚          1 n, ‖f k‖
        ≤ ∑ _k ∈ 𝓚          1 n, (1 : ℝ) := by
          refine 𝓃                 fun k hk ↦ ?_
          by_cases hk1 : k = 1
          · simp [f, hk1]
          · have h1k : 1 < k := by have := (𝔍.mp              hk).1; omega
            have hlogpos : 0 < 𝒜        (k : ℝ) := 𝓷            (by exact_mod_cast h1k)
            simp only [f, norm_div, norm_mul, 𝒡                ,
              𝒢                   𝓑                                    ,
              𝒢                   hlogpos.le]
            rw [div_le_one hlogpos]
            calc ‖χ₄c k‖ * 𝒬                              k
                ≤ 1 * 𝒬                              k :=
                  mul_le_mul_of_nonneg_right (χ₄c.norm_le_one k) 𝓑                                    
              _ = 𝒬                              k := one_mul _
              _ ≤ 𝒜        k := 𝔏                                    
      _ = (n : ℝ) := by simp
  have hrep := LSeries_eq_mul_integral' f zero_le_one hs hO
  rw [logL₄Series, hrep]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [J_sum_eq_sum_vonMangoldt]

lemma differentiable_finite_mellin {B : ℝ → ℝ} (hBm : Measurable B) {M N₀ : ℝ}
    (hN₀ : 1 ≤ N₀) (hB : ∀ t ∈ Set.Ioo (1 : ℝ) N₀, |B t| ≤ M) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ t in Set.Ioo (1 : ℝ) N₀, (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  intro s
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let R : ℝ := |s.re| + 2
  have hbound_int : IntegrableOn (fun _ : ℝ ↦ max M 0 * 𝒜        N₀ * N₀ ^ (R + 1)) (Set.Ioo (1 : ℝ) N₀) :=
    integrableOn_const (by rw [𝕂              ]; exact 𝓫.ne                    )
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun w t ↦ (B t : ℂ) * (t : ℂ) ^ (-(w + 1)))
    (F' := fun w t ↦ (B t : ℂ) * (-(𝒜        t : ℂ) * (t : ℂ) ^ (-(w + 1))))
    (bound := fun _ ↦ max M 0 * 𝒜        N₀ * N₀ ^ (R + 1))
    (Metric.ball_mem_nhds s zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · exact hderiv.differentiableAt
  · refine Eventually.of_forall fun w ↦ ?_
    refine (𝒤.measurable.comp                         hBm).aestronglyMeasurable.mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
    exact (𝓆                                      t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
  · refine Integrable.mono'
      (integrableOn_const (C := max M 0 * N₀ ^ (R + 1)) (s := Set.Ioo (1 : ℝ) N₀)
        (by rw [𝕂              ]; exact 𝓫.ne                    )) ?_ ?_
    · refine (𝒤.measurable.comp                         hBm).aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
      exact (𝓆                                      t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [norm_mul, 𝒡                , 𝒳               ,
        𝒥                                   ht0]
      simp only [neg_re, add_re, one_re]
      have hpow : t ^ (-(s.re + 1)) ≤ N₀ ^ (R + 1) := by
        calc t ^ (-(s.re + 1)) ≤ t ^ (R + 1) :=
              𝒴                                ht.1.le (by dsimp [R]; linarith [neg_abs_le s.re])
          _ ≤ N₀ ^ (R + 1) :=
              𝔗                 ht0.le ht.2.le (by dsimp [R]; positivity)
      exact mul_le_mul ((hB t ht).trans (le_max_left M 0)) hpow (𝒩                ht0.le _) hM0
  · refine (𝒤.measurable.comp                         hBm).aestronglyMeasurable.mul ?_
    refine ((𝒤.measurable.comp                         𝓉                  ).neg.aestronglyMeasurable).mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
    exact (𝓆                                      t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht w hw
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have hlog0 : 0 ≤ 𝒜        t := 𝒧               ht.1.le
    have hlogN : 𝒜        t ≤ 𝒜        N₀ := 𝒺               ht0 ht.2.le
    have hwre : -(w.re + 1) ≤ R + 1 := by
      have habs := 𝓐                      (w - s)
      rw [Metric.mem_ball, dist_eq_norm] at hw
      simp only [sub_re] at habs
      have h1 := (abs_lt.mp (habs.trans_lt hw)).1
      dsimp only [R]
      linarith [neg_abs_le s.re]
    rw [norm_mul, norm_mul, norm_neg, 𝒡                , 𝒡                ,
      𝒳               , 𝒢                   hlog0,
      𝒥                                   ht0]
    simp only [neg_re, add_re, one_re]
    have hpow : t ^ (-(w.re + 1)) ≤ N₀ ^ (R + 1) := by
      calc t ^ (-(w.re + 1)) ≤ t ^ (R + 1) := 𝒴                                ht.1.le hwre
        _ ≤ N₀ ^ (R + 1) := 𝔗                 ht0.le ht.2.le (by dsimp [R]; positivity)
    calc |B t| * (𝒜        t * t ^ (-(w.re + 1)))
        ≤ max M 0 * (𝒜        N₀ * N₀ ^ (R + 1)) :=
          mul_le_mul ((hB t ht).trans (le_max_left M 0))
            (mul_le_mul hlogN hpow (𝒩                ht0.le _) (𝒧               hN₀))
            (mul_nonneg hlog0 (𝒩                ht0.le _)) hM0
      _ = max M 0 * 𝒜        N₀ * N₀ ^ (R + 1) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht w _
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht.1).ne'
    have hcpow : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (-(u + 1)))
        ((t : ℂ) ^ (-(w + 1)) * 𝒱           (t : ℂ) * (-1)) w := by
      have h1 : HasDerivAt (fun u : ℂ ↦ -(u + 1)) (-1) w :=
        ((hasDerivAt_id w).add_const (1 : ℂ)).neg
      simpa [mul_assoc] using h1.const_cpow (Or.inl ht0)
    have hlogt : 𝒱           (t : ℂ) = (𝒜        t : ℂ) :=
      (𝓋                  (zero_lt_one.trans ht.1).le).symm
    have hmul := hcpow.const_mul (B t : ℂ)
    simpa only [hlogt, neg_mul, mul_neg, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using hmul

lemma integral_Ioi_sqrt_cpow {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    ∫ t in Set.Ioi (1 : ℝ), (𝒣         t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1 / 2) := by
  have heq : ∀ t ∈ Set.Ioi (1 : ℝ),
      (𝒣         t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-(s + 1 / 2)) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [𝔶                , 𝔩                   ht0.le,
      ← 𝕯                _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
    congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  have hre : (-(s + (1 : ℂ) / 2)).re < -1 := by
    simp only [neg_re, add_re, one_re, div_ofNat_re]; linarith
  rw [integral_Ioi_cpow_of_lt hre zero_lt_one]
  have h1 : ((1 : ℝ) : ℂ) ^ (-(s + 1 / 2) + 1) = 1 := by simp
  rw [h1]
  have hne : s - 1 / 2 ≠ 0 := by
    intro h0; have := congrArg 𝓁          h0; simp at this; linarith
  have hden : -(s + 1 / 2) + 1 = -(s - 1 / 2) := by ring
  rw [hden]
  field_simp [hne]

lemma integrableOn_sqrt_cpow {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (𝒣         t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1 / 2) < -1)
    (by norm_num : (0 : ℝ) < 1)) ?_ ?_
  · exact ((𝒤.measurable.comp                         𝔪.measurable                   ).aestronglyMeasurable).mul
      (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, 𝒡                , 𝒢                   (𝓀                _),
      𝒥                                   ht0, 𝔶                , ← 𝓰             ht0]
    simp only [neg_re, add_re, one_re]
    exact le_of_eq (by congr 1; ring)

/-- Helper connecting `B = ε_sign * J_sum + C * √t` and its tail `A = if t < N₀ then 0 else B t`. -/
lemma mellin_tail_split {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    {N₀ : ℕ} (hN₀ : 1 < (N₀ : ℝ))
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re)
    (hAint : IntegrableOn (fun t : ℝ ↦ (if t < (N₀ : ℝ) then (0 : ℝ) else
      ε_sign * J_sum ⌊t⌋₊ + C * 𝒣         t) * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)))
    (hAnn : ∀ t : ℝ, 1 < t → 0 ≤ if t < (N₀ : ℝ) then (0 : ℝ) else
      ε_sign * J_sum ⌊t⌋₊ + C * 𝒣         t) :
    IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) ∧
    (∫ t in Set.Ioi (1 : ℝ), 𝓳              (if t < (N₀ : ℝ) then (0 : ℝ) else
      ε_sign * J_sum ⌊t⌋₊ + C * 𝒣         t) * (t : ℂ) ^ (-(s + 1))) =
      (ε_sign : ℂ) * (∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) +
      (C : ℂ) / (s - 1 / 2) -
      ∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), 𝓳              (ε_sign * J_sum ⌊t⌋₊ + C * 𝒣         t) * (t : ℂ) ^ (-(s + 1)) := by
  have hε_sq : ε_sign * ε_sign = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
  let B : ℝ → ℝ := fun t ↦ ε_sign * J_sum ⌊t⌋₊ + C * 𝒣         t
  let A : ℝ → ℝ := fun t ↦ if t < (N₀ : ℝ) then 0 else B t
  have hBm : Measurable B :=
    (measurable_const.mul ((measurable_of_countable J_sum).comp 𝓗                   )).add
      (measurable_const.mul 𝔪.measurable                   )
  have hAm : Measurable A :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hBm
  have hB_bdd : ∀ t ∈ Set.Ioo (1 : ℝ) (N₀ : ℝ), |B t| ≤ (N₀ : ℝ) + C * 𝒣         N₀ := by
    intro t ht
    dsimp only [B]
    have hfl : (⌊t⌋₊ : ℝ) ≤ N₀ := (𝓜            (zero_lt_one.trans ht.1).le).trans ht.2.le
    calc |ε_sign * J_sum ⌊t⌋₊ + C * 𝒣         t|
        ≤ |ε_sign * J_sum ⌊t⌋₊| + |C * 𝒣         t| := abs_add_le _ _
      _ = |ε_sign| * |J_sum ⌊t⌋₊| + C * 𝒣         t := by
          rw [abs_mul, abs_mul, abs_of_pos hC, abs_of_nonneg (𝓀                _)]
      _ ≤ 1 * (⌊t⌋₊ : ℝ) + C * 𝒣         N₀ := by
          rw [hε_abs, one_mul, one_mul]
          exact add_le_add (abs_J_sum_le ⌊t⌋₊) (mul_le_mul_of_nonneg_left (𝔄                 ht.2.le) hC.le)
      _ ≤ (N₀ : ℝ) + C * 𝒣         N₀ := by linarith
  have hMA_int : IntegrableOn (fun t : ℝ ↦ (A t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    refine Integrable.mono' hAint ?_ ?_
    · exact (𝒤.measurable.comp                         hAm).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, 𝒡                , 𝒢                   (hAnn t ht),
        𝒥                                   ht0]
      simp
  have hUnion : Set.Ioi (1 : ℝ) = Set.Ioo (1 : ℝ) (N₀ : ℝ) ∪ Set.Ici (N₀ : ℝ) := by
    ext t; simp only [𝕀          , 𝕐            , Set.mem_Ioo, 𝕁          ]
    constructor
    · intro ht; by_cases h : t < (N₀ : ℝ); exact Or.inl ⟨ht, h⟩; exact Or.inr (le_of_not_gt h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact hN₀.trans_le ht
  have hdisj : Disjoint (Set.Ioo (1 : ℝ) (N₀ : ℝ)) (Set.Ici (N₀ : ℝ)) :=
    𝔺.mpr                 fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hI1 : IntegrableOn (fun t : ℝ ↦ (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioo (1 : ℝ) (N₀ : ℝ)) := by
    refine Integrable.mono' (integrableOn_const (C := ((N₀ : ℝ) + C * 𝒣         N₀) * (N₀ : ℝ) ^ (|s.re| + 2))
      (s := Set.Ioo (1 : ℝ) (N₀ : ℝ)) (by rw [𝕂              ]; exact 𝓫.ne                    )) ?_ ?_
    · refine (𝒤.measurable.comp                         hBm).aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
      exact (𝓆                                      t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [norm_mul, 𝒡                , 𝒳               , 𝒥                                   ht0]
      simp only [neg_re, add_re, one_re]
      have hpow : t ^ (-(s.re + 1)) ≤ (N₀ : ℝ) ^ (|s.re| + 2) := by
        calc t ^ (-(s.re + 1)) ≤ t ^ (|s.re| + 2) :=
              𝒴                                ht.1.le (by linarith [neg_abs_le s.re])
          _ ≤ (N₀ : ℝ) ^ (|s.re| + 2) := 𝔗                 ht0.le ht.2.le (by positivity)
      exact mul_le_mul (hB_bdd t ht) hpow (𝒩                ht0.le _) (by positivity)
  have hI2 : IntegrableOn (fun t : ℝ ↦ (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ici (N₀ : ℝ)) :=
    (hMA_int.mono_set (fun _ ht ↦ hN₀.trans_le ht)).congr_fun
      (fun t ht ↦ by simp [A, not_lt_of_ge (𝕁.mp           ht)]) measurableSet_Ici
  have hint_B : IntegrableOn (fun t : ℝ ↦ (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    rw [hUnion, integrableOn_union]; exact ⟨hI1, hI2⟩
  have hint_sq := integrableOn_sqrt_cpow hs
  have hint_J : IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    have h1 : IntegrableOn
        (fun t : ℝ ↦ (ε_sign : ℂ) * ((B t : ℂ) * (t : ℂ) ^ (-(s + 1)) -
          (C : ℂ) * ((𝒣         t : ℂ) * (t : ℂ) ^ (-(s + 1)))))
        (Set.Ioi (1 : ℝ)) :=
      (hint_B.sub (hint_sq.const_mul (C : ℂ))).const_mul (ε_sign : ℂ)
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    have hεC : (ε_sign : ℂ) * (ε_sign : ℂ) = 1 := by exact_mod_cast hε_sq
    dsimp only [B]; push_cast
    calc (ε_sign : ℂ) * (((ε_sign : ℂ) * (J_sum ⌊t⌋₊ : ℂ) + (C : ℂ) * (𝒣         t : ℂ)) *
          (t : ℂ) ^ (-(s + 1)) - (C : ℂ) * ((𝒣         t : ℂ) * (t : ℂ) ^ (-(s + 1))))
        = ((ε_sign : ℂ) * (ε_sign : ℂ)) * ((J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) := by ring
      _ = (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [hεC, one_mul]
  refine ⟨hint_J, ?_⟩
  have hB_split : ∫ t in Set.Ioi (1 : ℝ), (B t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
      (∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    conv_lhs => rw [hUnion]
    rw [𝓂                               hdisj measurableSet_Ici hI1 hI2]
    congr 1
    have hMA_split : ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (∫ t in Set.Ici (N₀ : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      rw [hUnion, 𝓂                               hdisj measurableSet_Ici
        (hMA_int.mono_set (fun _ ht ↦ ht.1)) (hMA_int.mono_set (fun _ ht ↦ hN₀.trans_le ht))]
    rw [hMA_split]
    have hzero : ∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ (0 : ℂ)) measurableSet_Ioo (fun t ht ↦ by simp [A, ht.2])]
      simp
    rw [hzero, zero_add]
    exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
      simp [A, not_lt_of_ge (𝕁.mp           ht)]
  have hB_decomp : ∫ t in Set.Ioi (1 : ℝ), (B t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (ε_sign : ℂ) * (∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) +
      (C : ℂ) / (s - 1 / 2) := by
    have hfun : ∀ t ∈ Set.Ioi (1 : ℝ),
        (B t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (ε_sign : ℂ) * ((J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (C : ℂ) * ((𝒣         t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      intro t _; dsimp only [B]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun,
      Ċ                          (hint_J.const_mul _) (hint_sq.const_mul _),
      𝒯                               , 𝒯                               ,
      integral_Ioi_sqrt_cpow hs]
    ring
  linear_combination hB_decomp - hB_split

/-- **Pillar 1 (Unified Landau Theorem)**: If `ε_sign * J_sum n ≥ -C √n / log n` eventually,
then `L₄` has no zeros in `{s | 1/2 < s.re}`, and `L₄` has a holomorphic logarithm `ℓ` there
given by the absolutely convergent Mellin integral of `J_sum`. -/
theorem pillar1_landau {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in atTop, -C * (𝒣         n / 𝒜        n) ≤ ε_sign * J_sum n) :
    (∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) ∧
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 / 2 < s.re → 𝒞           (ℓ s) = L₄ s) ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ))) ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        ℓ s / s = ∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  have hε_sq : ε_sign * ε_sign = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : (ε_sign : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨N₀', hN₀'⟩ := 𝓾.mp                       hbound
  let N₀ : ℕ := max N₀' 3
  have hN₀_ge3 : 3 ≤ N₀ := le_max_right _ _
  have hN₀_real : (1 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 1 < N₀ by omega)
  let B : ℝ → ℝ := fun t ↦ ε_sign * J_sum ⌊t⌋₊ + C * 𝒣         t
  let A : ℝ → ℝ := fun t ↦ if t < (N₀ : ℝ) then 0 else B t
  have hBm : Measurable B :=
    (measurable_const.mul ((measurable_of_countable J_sum).comp 𝓗                   )).add
      (measurable_const.mul 𝔪.measurable                   )
  have hAm : Measurable A :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hBm
  have hAnn : ∀ t : ℝ, 1 < t → 0 ≤ A t := by
    intro t _
    dsimp only [A]
    split_ifs with hlt
    · exact le_rfl
    · push Not at hlt
      have hfl : N₀ ≤ ⌊t⌋₊ := 𝔅            hlt
      have h3fl : 3 ≤ ⌊t⌋₊ := hN₀_ge3.trans hfl
      have hge := hN₀' ⌊t⌋₊ ((le_max_left _ _).trans hfl)
      have hlog1 : 1 ≤ 𝒜        (⌊t⌋₊ : ℝ) := by
        have h3 : 𝒠        1 ≤ (3 : ℝ) := by linarith [𝕰                 ]
        have hle3 : (3 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast h3fl
        rw [← 𝓩            1]
        exact 𝒺               (𝒲            1) (h3.trans hle3)
      have hsq : 𝒣         (⌊t⌋₊ : ℝ) / 𝒜        (⌊t⌋₊ : ℝ) ≤ 𝒣         t := by
        calc 𝒣         (⌊t⌋₊ : ℝ) / 𝒜        (⌊t⌋₊ : ℝ)
            ≤ 𝒣         (⌊t⌋₊ : ℝ) / 1 :=
              div_le_div_of_nonneg_left (𝓀                _) zero_lt_one hlog1
          _ = 𝒣         (⌊t⌋₊ : ℝ) := div_one _
          _ ≤ 𝒣         t := 𝔄                 (𝓜            (by linarith))
      dsimp only [B]
      nlinarith
  have hB_bdd : ∀ t ∈ Set.Ioo (1 : ℝ) (N₀ : ℝ), |B t| ≤ (N₀ : ℝ) + C * 𝒣         N₀ := by
    intro t ht
    dsimp only [B]
    have hfl : (⌊t⌋₊ : ℝ) ≤ N₀ := (𝓜            (zero_lt_one.trans ht.1).le).trans ht.2.le
    calc |ε_sign * J_sum ⌊t⌋₊ + C * 𝒣         t|
        ≤ |ε_sign * J_sum ⌊t⌋₊| + |C * 𝒣         t| := abs_add_le _ _
      _ = |ε_sign| * |J_sum ⌊t⌋₊| + C * 𝒣         t := by
          rw [abs_mul, abs_mul, abs_of_pos hC, abs_of_nonneg (𝓀                _)]
      _ ≤ 1 * (⌊t⌋₊ : ℝ) + C * 𝒣         N₀ := by
          rw [hε_abs, one_mul, one_mul]
          exact add_le_add (abs_J_sum_le ⌊t⌋₊) (mul_le_mul_of_nonneg_left (𝔄                 ht.2.le) hC.le)
      _ ≤ (N₀ : ℝ) + C * 𝒣         N₀ := by linarith
  have hAint_gt1 : ∀ {σ : ℝ}, 1 < σ →
      IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
    intro σ hσ
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) (by norm_num : (0 : ℝ) < 1)).const_mul (1 + C))
      ?_ ?_
    · refine hAm.aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      exact (𝓌                            t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [𝒢                   (mul_nonneg (hAnn t ht) (𝒩                ht0.le _))]
      have hAle : A t ≤ (1 + C) * t := by
        dsimp only [A]
        split_ifs
        · positivity
        · dsimp only [B]
          have hsqt : 𝒣         t ≤ t := by
            rw [𝕸                 ht0.le]; nlinarith [ht]
          have hJ : ε_sign * J_sum ⌊t⌋₊ ≤ t := by
            calc ε_sign * J_sum ⌊t⌋₊ ≤ |ε_sign * J_sum ⌊t⌋₊| := le_abs_self _
              _ = |J_sum ⌊t⌋₊| := by rw [abs_mul, hε_abs, one_mul]
              _ ≤ (⌊t⌋₊ : ℝ) := abs_J_sum_le ⌊t⌋₊
              _ ≤ t := 𝓜            ht0.le
          nlinarith
      calc A t * t ^ (-(σ + 1))
          ≤ ((1 + C) * t) * t ^ (-(σ + 1)) :=
            mul_le_mul_of_nonneg_right hAle (𝒩                ht0.le _)
        _ = (1 + C) * (t ^ (1 : ℝ) * t ^ (-(σ + 1))) := by rw [𝖒            ]; ring
        _ = (1 + C) * t ^ (-σ) := by rw [← 𝓰             ht0]; congr 2; ring
  let M_A : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1))
  let H_fin : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), (B t : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hH_diff : Differentiable ℂ H_fin :=
    differentiable_finite_mellin hBm hN₀_real.le hB_bdd
  have hMA_eq_gt1 : ∀ s : ℂ, 1 < s.re →
      M_A s = (ε_sign : ℂ) * (logL₄Series s / s) + (C : ℂ) / (s - 1 / 2) - H_fin s := by
    intro s hs
    have hsne : s ≠ 0 := by intro h0; rw [h0, zero_re] at hs; linarith
    have hsp := (mellin_tail_split hε hC hN₀_real (by linarith) (hAint_gt1 hs) hAnn).2
    rw [logL₄Series_eq_mul_integral hs, mul_div_cancel_left₀ _ hsne]
    exact hsp
  let Zre : Set ℝ := {1 / 2} ∪ {x : ℝ | ∃ s : ℂ, s.re = x ∧ 1 / 2 < s.re ∧ L₄ s = 0}
  have hZre_ne : Zre.Nonempty := ⟨1 / 2, Or.inl rfl⟩
  have hZre_bdd : BddAbove Zre := by
    refine ⟨1, fun x hx ↦ ?_⟩
    rcases hx with rfl | ⟨s, rfl, _, hs0⟩
    · norm_num
    · by_contra hgt
      push Not at hgt
      exact 𝓴                   _ (hs0 ▸ exp_logL₄Series hgt)
  let σ₀ : ℝ := sSup Zre
  have hσ₀_ge : (1 : ℝ) / 2 ≤ σ₀ := le_csSup hZre_bdd (Or.inl rfl)
  have hσ₀_le : σ₀ ≤ 1 := csSup_le hZre_ne (fun x hx ↦ by
    rcases hx with rfl | ⟨s, rfl, _, hs0⟩
    · norm_num
    · by_contra hgt; push Not at hgt
      exact 𝓴                   _ (hs0 ▸ exp_logL₄Series hgt))
  have hL₄_ne_zero_gt : ∀ s : ℂ, σ₀ < s.re → L₄ s ≠ 0 := by
    intro s hs hs0
    exact not_le_of_gt hs (le_csSup hZre_bdd (Or.inr ⟨s, rfl, lt_of_le_of_lt hσ₀_ge hs, hs0⟩))
  let Ω : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_re
  have hΩ_conv : Convex ℝ Ω := convex_halfSpace_re_gt σ₀
  have h2_mem : (2 : ℂ) ∈ Ω := by show σ₀ < (2 : ℂ).re; simp; linarith
  obtain ⟨ℓ₁_raw, hℓ₁_raw_diff, hℓ₁_raw_exp⟩ :=
    exists_holomorphic_log_on_convex hΩ_open hΩ_conv ⟨2, h2_mem⟩
      (differentiable_L₄.differentiableOn.mono (𝔊               _)) hL₄_ne_zero_gt
  let c₁ : ℂ := logL₄Series 2 - ℓ₁_raw 2
  let ℓ₁ : ℂ → ℂ := fun s ↦ ℓ₁_raw s + c₁
  have hℓ₁_diff : DifferentiableOn ℂ ℓ₁ Ω := hℓ₁_raw_diff.add_const c₁
  have hℓ₁_exp : ∀ s ∈ Ω, 𝒞           (ℓ₁ s) = L₄ s := by
    intro s hs
    have hc1_exp : 𝒞           c₁ = 1 := by
      dsimp only [c₁]
      rw [𝔇              , exp_logL₄Series (by simp), hℓ₁_raw_exp 2 h2_mem,
        div_self (hL₄_ne_zero_gt 2 h2_mem)]
    dsimp only [ℓ₁]
    rw [𝒾              , hc1_exp, mul_one, hℓ₁_raw_exp s hs]
  have hℓ₁_eq_series : ∀ s : ℂ, 1 < s.re → ℓ₁ s = logL₄Series s := by
    let Ω₁ : Set ℂ := {s : ℂ | 1 < s.re}
    have hΩ₁_open : IsOpen Ω₁ := isOpen_lt continuous_const continuous_re
    have hΩ₁_conv : Convex ℝ Ω₁ := convex_halfSpace_re_gt 1
    have hΩ₁_sub : Ω₁ ⊆ Ω := fun z hz ↦ lt_of_le_of_lt hσ₀_le hz
    have hlogS_diff : DifferentiableOn ℂ logL₄Series Ω₁ := by
      intro z hz
      have hre : 1 < z.re := hz
      let σm : ℝ := (1 + z.re) / 2
      have hσm1 : 1 < σm := by dsimp only [σm]; linarith
      have hσmz : σm < z.re := by dsimp only [σm]; linarith
      have hMA_d : DifferentiableAt ℂ M_A z :=
        differentiableAt_mellin_nonneg hAm hAnn (hAint_gt1 hσm1) hσmz
      have hneh : z - 1 / 2 ≠ 0 := by intro h0; have := congrArg 𝓁          h0; simp at this; linarith
      have hrhs_d : DifferentiableAt ℂ
          (fun w ↦ (ε_sign : ℂ) * w * (M_A w - (C : ℂ) / (w - 1 / 2) + H_fin w)) z :=
        ((differentiableAt_id.const_mul _).mul
          ((hMA_d.sub ((differentiableAt_const _).div (differentiableAt_id.sub_const _) hneh)).add
            (hH_diff z)))
      have heq_nhds : logL₄Series =ᶠ[𝓝 z]
          fun w ↦ (ε_sign : ℂ) * w * (M_A w - (C : ℂ) / (w - 1 / 2) + H_fin w) := by
        filter_upwards [hΩ₁_open.mem_nhds hz] with w hw
        have hwre : 1 < w.re := hw
        have hwne : w ≠ 0 := by intro h0; rw [h0, zero_re] at hwre; linarith
        have hεC : (ε_sign : ℂ) * (ε_sign : ℂ) = 1 := by exact_mod_cast hε_sq
        rw [hMA_eq_gt1 w hwre]
        calc logL₄Series w = 1 * (w * (logL₄Series w / w)) := by rw [one_mul, mul_div_cancel₀ _ hwne]
          _ = ((ε_sign : ℂ) * (ε_sign : ℂ)) * (w * (logL₄Series w / w)) := by rw [hεC]
          _ = (ε_sign : ℂ) * w * (((ε_sign : ℂ) * (logL₄Series w / w) + (C : ℂ) / (w - 1 / 2) - H_fin w) -
                (C : ℂ) / (w - 1 / 2) + H_fin w) := by ring
      exact (hrhs_d.congr_of_eventuallyEq heq_nhds).differentiableWithinAt
    exact fun s hs ↦ eqOn_of_exp_eqOn_convex hΩ₁_open hΩ₁_conv (hℓ₁_diff.mono hΩ₁_sub) hlogS_diff
      (fun z hz ↦ by rw [hℓ₁_exp z (hΩ₁_sub hz), exp_logL₄Series hz])
      (show (1 : ℝ) < (2 : ℂ).re by simp) (by dsimp [ℓ₁, c₁]; ring) hs
  let G₁ : ℂ → ℂ := fun s ↦ (ε_sign : ℂ) * (ℓ₁ s / s) + (C : ℂ) / (s - 1 / 2) - H_fin s
  have hG₁_diff : DifferentiableOn ℂ G₁ Ω := by
    have hne0 : ∀ s ∈ Ω, s ≠ 0 := fun s hs h0 ↦ by
      have hsre : σ₀ < s.re := hs; rw [h0, zero_re] at hsre; linarith
    have hneh : ∀ s ∈ Ω, s - 1 / 2 ≠ 0 := fun s hs h0 ↦ by
      have hsre : σ₀ < s.re := hs; have := congrArg 𝓁          h0; simp at this; linarith
    exact (((hℓ₁_diff.div differentiableOn_id hne0).const_mul _).add
      ((differentiableOn_const _).div (differentiableOn_id.sub_const _) hneh)).sub
      hH_diff.differentiableOn
  have hG₁_eq_MA : ∀ s : ℂ, 1 < s.re → G₁ s = M_A s := by
    intro s hs; rw [hMA_eq_gt1 s hs]; dsimp only [G₁]; rw [hℓ₁_eq_series s hs]
  -- PUSH 1: Integrability for all σ > σ₀
  have hAint_gt_σ₀ : ∀ {σ : ℝ}, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
    intro σ hσ
    by_cases h1 : 1 < σ
    · exact hAint_gt1 h1
    · push Not at h1
      have hball_sub : Metric.ball (2 : ℂ) (2 - σ₀) ⊆ Ω := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have habs := 𝓐                      (z - 2)
        simp only [sub_re, re_ofNat] at habs
        have hlow := (abs_lt.mp (habs.trans_lt hz)).1
        show σ₀ < z.re; linarith
      have hG₁_nbhd : G₁ =ᶠ[𝓝 (2 : ℂ)] M_A := by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)]
          with z hz
        exact hG₁_eq_MA z hz
      have hpush := landau_push_integrable hAm hAnn (hAint_gt1 (by norm_num : (1 : ℝ) < 3 / 2))
        (by norm_num : (3 : ℝ) / 2 < 2) (by linarith : 0 < 2 - σ) (by linarith : 2 - σ < 2 - σ₀)
        (hG₁_diff.mono hball_sub) hG₁_nbhd
      simpa [show (2 : ℝ) - (2 - σ) = σ by ring] using hpush
  -- Prove σ₀ = 1/2 by contradiction (PUSH 2)
  have hσ₀_eq_half : σ₀ = 1 / 2 := by
    by_contra hne
    have hσ₀_gt : (1 : ℝ) / 2 < σ₀ := lt_of_le_of_ne hσ₀_ge (Ne.symm hne)
    have hopen_ne : IsOpen {z : ℂ | L₄ z ≠ 0} := isOpen_ne.preimage differentiable_L₄.continuous
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp hopen_ne (σ₀ : ℂ) (L₄_real_ne_zero (by linarith))
    let δ : ℝ := min (δ₀ / 3) (min ((σ₀ - 1 / 2) / 4) (1 / 4))
    have hδ_pos : 0 < δ := by positivity
    have h2δ_lt : 2 * δ < δ₀ := by linarith [min_le_left (δ₀ / 3) (min ((σ₀ - 1 / 2) / 4) (1 / 4))]
    have hδ_half : 2 * δ < σ₀ - 1 / 2 := by
      have : δ ≤ (σ₀ - 1 / 2) / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hδ_q : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hball_ne : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), L₄ z ≠ 0 :=
      fun z hz ↦ hδ₀_ball (Metric.ball_subset_ball h2δ_lt.le hz)
    let c : ℝ := σ₀ + δ / 2
    have hc_mem_B : (c : ℂ) ∈ Metric.ball (σ₀ : ℂ) (2 * δ) := by
      rw [Metric.mem_ball, dist_eq_norm,
        show (c : ℂ) - (σ₀ : ℂ) = ((δ / 2 : ℝ) : ℂ) by dsimp [c]; push_cast; ring,
        𝒡                , 𝒢                   (by positivity)]
      linarith
    have hc_mem_Ω : (c : ℂ) ∈ Ω := by show σ₀ < (c : ℂ).re; simp [c]; linarith
    obtain ⟨ℓ₂_raw, hℓ₂_raw_diff, hℓ₂_raw_exp⟩ :=
      exists_holomorphic_log_on_convex Metric.isOpen_ball (convex_ball _ _) ⟨(c : ℂ), hc_mem_B⟩
        (differentiable_L₄.differentiableOn.mono (𝔊               _)) hball_ne
    let c₂ : ℂ := ℓ₁ (c : ℂ) - ℓ₂_raw (c : ℂ)
    let ℓ₂ : ℂ → ℂ := fun z ↦ ℓ₂_raw z + c₂
    have hℓ₂_diff : DifferentiableOn ℂ ℓ₂ (Metric.ball (σ₀ : ℂ) (2 * δ)) :=
      hℓ₂_raw_diff.add_const c₂
    have hℓ₂_exp : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), 𝒞           (ℓ₂ z) = L₄ z := by
      intro z hz
      have hc2_exp : 𝒞           c₂ = 1 := by
        dsimp only [c₂]
        rw [𝔇              , hℓ₁_exp (c : ℂ) hc_mem_Ω, hℓ₂_raw_exp (c : ℂ) hc_mem_B,
          div_self (hball_ne (c : ℂ) hc_mem_B)]
      dsimp only [ℓ₂]
      rw [𝒾              , hc2_exp, mul_one, hℓ₂_raw_exp z hz]
    have hℓ₂_eq_ℓ₁ : 𝔝        ℓ₂ ℓ₁ (Ω ∩ Metric.ball (σ₀ : ℂ) (2 * δ)) :=
      eqOn_of_exp_eqOn_convex (hΩ_open.inter Metric.isOpen_ball) (hΩ_conv.inter (convex_ball _ _))
        (hℓ₂_diff.mono 𝔤                     ) (hℓ₁_diff.mono 𝕡                    )
        (fun z hz ↦ by rw [hℓ₂_exp z hz.2, hℓ₁_exp z hz.1])
        ⟨hc_mem_Ω, hc_mem_B⟩ (by dsimp [ℓ₂, c₂]; ring)
    let G₂ : ℂ → ℂ := fun z ↦ (ε_sign : ℂ) * (ℓ₂ z / z) + (C : ℂ) / (z - 1 / 2) - H_fin z
    have hG₂_diff : DifferentiableOn ℂ G₂ (Metric.ball (σ₀ : ℂ) (2 * δ)) := by
      have hre_gt : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), (1 : ℝ) / 2 < z.re := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have habs := 𝓐                      (z - (σ₀ : ℂ))
        simp only [sub_re, ofReal_re] at habs
        linarith [(abs_lt.mp (habs.trans_lt hz)).1]
      have hne0 : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), z ≠ 0 := fun z hz h0 ↦ by
        have := hre_gt z hz; rw [h0, zero_re] at this; linarith
      have hneh : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), z - 1 / 2 ≠ 0 := fun z hz h0 ↦ by
        have := hre_gt z hz; have h1 := congrArg 𝓁          h0; simp at h1; linarith
      exact (((hℓ₂_diff.div differentiableOn_id hne0).const_mul _).add
        ((differentiableOn_const _).div (differentiableOn_id.sub_const _) hneh)).sub
        hH_diff.differentiableOn
    let σ₁ : ℝ := σ₀ + δ / 4
    have hMA_diff_σ₁ : DifferentiableOn ℂ M_A {z : ℂ | σ₁ < z.re} := fun z hz ↦
      (differentiableAt_mellin_nonneg hAm hAnn (hAint_gt_σ₀ (by dsimp [σ₁]; linarith)) hz).differentiableWithinAt
    have hG₁_eq_MA_σ₁ : 𝔝        G₁ M_A {z : ℂ | σ₁ < z.re} := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        ((hG₁_diff.mono (fun z (hz : σ₁ < z.re) ↦ show σ₀ < z.re by dsimp [σ₁] at hz; linarith)).analyticOnNhd
          (isOpen_lt continuous_const continuous_re))
        (hMA_diff_σ₁.analyticOnNhd (isOpen_lt continuous_const continuous_re))
        (convex_halfSpace_re_gt σ₁).isPreconnected
        (show σ₁ < (2 : ℂ).re by simp [σ₁]; linarith) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)]
        with z hz
      exact hG₁_eq_MA z hz
    have hG₂_eq_MA_nhds : G₂ =ᶠ[𝓝 (c : ℂ)] M_A := by
      have hnbhd : ({z : ℂ | σ₁ < z.re} ∩ Metric.ball (σ₀ : ℂ) (2 * δ)) ∈ 𝓝 (c : ℂ) :=
        Filter.inter_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
          (show σ₁ < (c : ℂ).re by simp [σ₁, c]; linarith))
          (Metric.isOpen_ball.mem_nhds hc_mem_B)
      filter_upwards [hnbhd] with z hz
      have hz1 : σ₁ < z.re := hz.1
      have hzΩ : z ∈ Ω := show σ₀ < z.re by dsimp only [σ₁] at hz1; linarith
      have hG21 : G₂ z = G₁ z := by dsimp only [G₂, G₁]; rw [hℓ₂_eq_ℓ₁ ⟨hzΩ, hz.2⟩]
      rw [hG21, hG₁_eq_MA_σ₁ hz.1]
    have hball_c : Metric.ball (c : ℂ) δ ⊆ Metric.ball (σ₀ : ℂ) (2 * δ) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hcs : ‖(c : ℂ) - (σ₀ : ℂ)‖ = δ / 2 := by
        rw [show (c : ℂ) - (σ₀ : ℂ) = ((δ / 2 : ℝ) : ℂ) by dsimp [c]; push_cast; ring,
          𝒡                , 𝒢                   (by positivity)]
      calc ‖z - (σ₀ : ℂ)‖ = ‖(z - (c : ℂ)) + ((c : ℂ) - (σ₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ) - (σ₀ : ℂ)‖ := norm_add_le _ _
        _ < δ + δ / 2 := by rw [hcs]; linarith
        _ < 2 * δ := by linarith
    have hAint_past : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-((σ₀ - δ / 4) + 1))) (Set.Ioi (1 : ℝ)) := by
      have hpush := landau_push_integrable hAm hAnn (hAint_gt_σ₀ (by dsimp [σ₁]; linarith))
        (show σ₁ < c by dsimp [σ₁, c]; linarith)
        (show 0 < 3 * δ / 4 by linarith) (show 3 * δ / 4 < δ by linarith)
        (hG₂_diff.mono hball_c) hG₂_eq_MA_nhds
      simpa [show c - 3 * δ / 4 = σ₀ - δ / 4 by dsimp [c]; ring] using hpush
    let σ_ext : ℝ := σ₀ - δ / 4
    have hσ_ext_gt : (1 : ℝ) / 2 < σ_ext := by dsimp [σ_ext]; linarith
    let U_ext : Set ℂ := {z : ℂ | σ_ext < z.re}
    have hMA_diff_ext : DifferentiableOn ℂ M_A U_ext := fun z hz ↦
      (differentiableAt_mellin_nonneg hAm hAnn hAint_past hz).differentiableWithinAt
    let ℓ_ext : ℂ → ℂ := fun z ↦ (ε_sign : ℂ) * z * (M_A z - (C : ℂ) / (z - 1 / 2) + H_fin z)
    have hℓ_ext_diff : DifferentiableOn ℂ ℓ_ext U_ext := by
      have hneh : ∀ z ∈ U_ext, z - 1 / 2 ≠ 0 := fun z hz h0 ↦ by
        have := congrArg 𝓁          h0; simp at this; linarith [show σ_ext < z.re from hz]
      exact (differentiableOn_id.const_mul _).mul
        ((hMA_diff_ext.sub ((differentiableOn_const _).div (differentiableOn_id.sub_const _) hneh)).add
          hH_diff.differentiableOn)
    have hexp_ext : 𝔝        (fun z ↦ 𝒞           (ℓ_ext z)) L₄ U_ext := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        ((Ĭ.comp_differentiableOn                          hℓ_ext_diff).analyticOnNhd
          (isOpen_lt continuous_const continuous_re))
        (differentiable_L₄.differentiableOn.analyticOnNhd (isOpen_lt continuous_const continuous_re))
        (convex_halfSpace_re_gt σ_ext).isPreconnected
        (show σ_ext < (2 : ℂ).re by simp [σ_ext]; linarith) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)]
        with z hz
      have hzne : z ≠ 0 := by intro h0; rw [h0, zero_re] at hz; linarith
      have hval : ℓ_ext z = logL₄Series z := by
        dsimp only [ℓ_ext]
        rw [hMA_eq_gt1 z hz]
        have hεC : (ε_sign : ℂ) * (ε_sign : ℂ) = 1 := by exact_mod_cast hε_sq
        calc (ε_sign : ℂ) * z *
              (((ε_sign : ℂ) * (logL₄Series z / z) + (C : ℂ) / (z - 1 / 2) - H_fin z) -
                (C : ℂ) / (z - 1 / 2) + H_fin z)
            = ((ε_sign : ℂ) * (ε_sign : ℂ)) * (z * (logL₄Series z / z)) := by ring
          _ = 1 * logL₄Series z := by rw [hεC, mul_div_cancel₀ _ hzne]
          _ = logL₄Series z := one_mul _
      rw [hval, exp_logL₄Series hz]
    have hub : ∀ x ∈ Zre, x ≤ σ_ext := by
      rintro x (rfl | ⟨s, rfl, _, hs0⟩)
      · exact hσ_ext_gt.le
      · by_contra hgt; push Not at hgt
        exact 𝓴                   _ (hs0 ▸ hexp_ext hgt)
    have hle : σ₀ ≤ σ_ext := csSup_le hZre_ne hub
    dsimp only [σ_ext] at hle
    linarith
  -- Assemble all conclusions now that σ₀ = 1/2
  have hzero_free : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0 := fun s hs ↦
    hL₄_ne_zero_gt s (hσ₀_eq_half.symm ▸ hs)
  have hMA_diff_half : DifferentiableOn ℂ M_A {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    have hzre : (1 : ℝ) / 2 < z.re := hz
    let σm : ℝ := (1 / 2 + z.re) / 2
    have hσm1 : σ₀ < σm := by rw [hσ₀_eq_half]; dsimp only [σm]; linarith
    have hσmz : σm < z.re := by dsimp only [σm]; linarith
    exact (differentiableAt_mellin_nonneg hAm hAnn (hAint_gt_σ₀ hσm1) hσmz).differentiableWithinAt
  have hG₁_diff_half : DifferentiableOn ℂ G₁ {z : ℂ | 1 / 2 < z.re} := by
    simpa [Ω, hσ₀_eq_half] using hG₁_diff
  have hG₁_eq_MA_half : 𝔝        G₁ M_A {z : ℂ | 1 / 2 < z.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hG₁_diff_half.analyticOnNhd (isOpen_lt continuous_const continuous_re))
      (hMA_diff_half.analyticOnNhd (isOpen_lt continuous_const continuous_re))
      (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 : ℝ) / 2 < (2 : ℂ).re by simp; norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)]
      with z hz
    exact hG₁_eq_MA z hz
  refine ⟨hzero_free, ℓ₁, ?_, ?_, ?_, ?_⟩
  · simpa [Ω, hσ₀_eq_half] using hℓ₁_diff
  · intro s hs; exact hℓ₁_exp s (by simpa [Ω, hσ₀_eq_half] using hs)
  · intro s hs
    exact (mellin_tail_split hε hC hN₀_real hs (hAint_gt_σ₀ (hσ₀_eq_half.symm ▸ hs)) hAnn).1
  · intro s hs
    have hsp := (mellin_tail_split hε hC hN₀_real hs (hAint_gt_σ₀ (hσ₀_eq_half.symm ▸ hs)) hAnn).2
    have hGeq : G₁ s = M_A s := hG₁_eq_MA_half hs
    have h_eq1 : (ε_sign : ℂ) * (ℓ₁ s / s) =
        (ε_sign : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      dsimp only [G₁, M_A, A, H_fin, B] at hGeq
      linear_combination hGeq + hsp
    exact mul_left_cancel₀ hε_ne h_eq1


/- Section 3: Pillar 2 (Zero counting and `∑ m(γ)/(1/4 + γ²) < ∞` via even `ξ₄` and Blaschke + Harnack) -/

lemma one_le_norm_canonicalFactor {ρ : ℝ} {u w : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) ρ)
    (hw : w ∈ Metric.closedBall (0 : ℂ) ρ) (hwu : w ≠ u) :
    1 ≤ ‖𝓣                       ρ u w‖ := by
  have hρ : 0 < ρ := Metric.pos_of_mem_ball hu
  rw [mem_ball_zero_iff] at hu
  rw [mem_closedBall_zero_iff] at hw
  have hden : 0 < ‖(ρ : ℂ) * (w - u)‖ := by
    rw [norm_mul, 𝒡                , 𝒢                   hρ.le]
    exact mul_pos hρ (norm_pos_iff.mpr (sub_ne_zero.mpr hwu))
  rw [𝔹                            , norm_div, one_le_div hden]
  have hsq : ‖(ρ : ℂ) * (w - u)‖ ^ 2 ≤ ‖(ρ : ℂ) ^ 2 - conj u * w‖ ^ 2 := by
    have h1 : ‖(ρ : ℂ) ^ 2 - conj u * w‖ ^ 2 =
        ρ ^ 4 - 2 * ρ ^ 2 * (conj u * w).re + ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← 𝒽                        , 𝕠                 , map_pow Ġ             ,
        ĝ                    , Ğ                 , ğ                  ,
        𝒽                        , 𝒽                        ]
      have hre : ((ρ : ℂ) ^ 2 * conj (conj u * w)).re = ρ ^ 2 * (conj u * w).re := by
        rw [show (ρ : ℂ) ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) by push_cast; ring, Ĕ                    ,
          𝕷              ]
      rw [hre]; ring
    have h2 : ‖(ρ : ℂ) * (w - u)‖ ^ 2 =
        ρ ^ 2 * (‖w‖ ^ 2 - 2 * (conj u * w).re + ‖u‖ ^ 2) := by
      rw [norm_mul, mul_pow, 𝒡                , 𝒢                   hρ.le,
        ← 𝒽                        , 𝕠                 ,
        𝒽                        , 𝒽                        ]
      have hre : (w * conj u).re = (conj u * w).re := by rw [mul_comm]
      rw [hre]; ring
    rw [h1, h2]
    have hdiff : (ρ ^ 4 - 2 * ρ ^ 2 * (conj u * w).re + ‖u‖ ^ 2 * ‖w‖ ^ 2) -
        ρ ^ 2 * (‖w‖ ^ 2 - 2 * (conj u * w).re + ‖u‖ ^ 2) =
        (ρ ^ 2 - ‖u‖ ^ 2) * (ρ ^ 2 - ‖w‖ ^ 2) := by ring
    have hnn1 : 0 ≤ ρ ^ 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hnn2 : 0 ≤ ρ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    linarith [mul_nonneg hnn1 hnn2]
  nlinarith [norm_nonneg ((ρ : ℂ) * (w - u)), norm_nonneg ((ρ : ℂ) ^ 2 - conj u * w)]

lemma re_herglotzRieszKernel_ge {ρ : ℝ} {w z : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) ρ)
    (hz : z ∈ Metric.sphere (0 : ℂ) ρ) :
    (ρ - ‖w‖) / (ρ + ‖w‖) ≤ (herglotzRieszKernel 0 w z).re := by
  have hρ : 0 < ρ := Metric.pos_of_mem_ball hw
  rw [mem_ball_zero_iff] at hw
  rw [mem_sphere_zero_iff_norm] at hz
  have hzw : z - w ≠ 0 := by
    intro h0; have : z = w := sub_eq_zero.mp h0; rw [this] at hz; linarith
  have hden_pos : 0 < ‖z - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzw)
  have hre : (herglotzRieszKernel 0 w z).re = (ρ ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 := by
    rw [herglotzRieszKernel_def, sub_zero, sub_zero, Ī             , 𝒽                        ]
    have hnum : (z + w).re * (z - w).re + (z + w).im * (z - w).im = ρ ^ 2 - ‖w‖ ^ 2 := by
      have hz2 : z.re ^ 2 + z.im ^ 2 = ρ ^ 2 := by
        rw [sq, sq, ← 𝕖                   , 𝒽                        , hz]
      have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [sq, sq, ← 𝕖                   , 𝒽                        ]
      simp only [add_re, sub_re, add_im, sub_im]
      linarith
    rw [← add_div, hnum]
  rw [hre]
  have htri : ‖z - w‖ ≤ ρ + ‖w‖ := by
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
      _ = ρ + ‖w‖ := by rw [hz]
  have htri2 : ‖z - w‖ ^ 2 ≤ (ρ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hnum_nn : 0 ≤ ρ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  calc (ρ - ‖w‖) / (ρ + ‖w‖)
      = (ρ ^ 2 - ‖w‖ ^ 2) / (ρ + ‖w‖) ^ 2 := by
        have hpos : 0 < ρ + ‖w‖ := by linarith [norm_nonneg w]
        field_simp; ring
    _ ≤ (ρ ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 := div_le_div_of_nonneg_left hnum_nn hden_pos htri2

lemma harnack_zero_lower_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF0 : F 0 ≠ 0)
    {ρ r M : ℝ} (hr0 : 0 < r) (hrρ : r < ρ) {w : ℂ} (hw_norm : ‖w‖ = r) (hFw : F w ≠ 0)
    (hFsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, F z ≠ 0)
    (_hM1 : 1 ≤ M) (hFM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖F z‖ ≤ M) :
    ((ρ + r) / (ρ - r)) * 𝒜        ‖F w‖ - (2 * r / (ρ - r)) * 𝒜        M ≤
      𝒜        ‖F 0‖ +
        ∑ᶠ u, (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) u : ℝ) * 𝒜        (ρ / ‖u‖) := by
  have hρ : 0 < ρ := hr0.trans hrρ
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) ρ) :=
    (hF.differentiableOn.analyticOnNhd isOpen_univ).mono (𝔊               _)
  have hF_ord_ne_top : ∀ u : Metric.closedBall (0 : ℂ) ρ, meromorphicOrderAt F u ≠ ⊤ := by
    have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := Metric.mem_closedBall_self hρ.le
    have hnot : ∃ u : Metric.closedBall (0 : ℂ) ρ, meromorphicOrderAt F u ≠ ⊤ :=
      ⟨⟨0, h0_mem⟩, by
        rw [(hF_an 0 h0_mem).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hF0]
        exact WithTop.coe_ne_top⟩
    exact (hF_an.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      (Metric.isConnected_closedBall hρ.le)).mp hnot
  obtain ⟨h, D⟩ := hF_an.meromorphicOn.exists_ecanonicalDecomp hF_ord_ne_top
  have hdiv_sph : MeromorphicOn.divisor F (Metric.sphere (0 : ℂ) ρ) = 0 := by
    ext z
    by_cases hz : z ∈ Metric.sphere (0 : ℂ) ρ
    · rw [MeromorphicOn.divisor_apply (hF_an.meromorphicOn.mono_set Metric.sphere_subset_closedBall) hz,
        (hF_an z (Metric.sphere_subset_closedBall hz)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hFsphere z hz)]
      simp
    · simp [𝓎                                                     _ hz]
  have hlog_h_sph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, 𝒜        ‖h z‖ = 𝒜        ‖F z‖ := by
    intro z hz
    have hord : meromorphicOrderAt F z = 0 :=
      (hF_an z (Metric.sphere_subset_closedBall hz)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hFsphere z hz)
    have heq := D.log_norm_eq (Metric.sphere_subset_closedBall hz) hord hρ
    rw [hdiv_sph] at heq
    have hsum0 : ∑ᶠ i, (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i : ℝ) *
        𝒜        ‖𝓣                       ρ i z‖ = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      by_cases hi : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i = 0
      · simp [hi]
      · have hi_mem : i ∈ Metric.ball (0 : ℂ) ρ :=
          (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ)).supportWithinDomain hi
        rw [Ĝ                                               hi_mem hz, 𝖗           , mul_zero]
    rw [hsum0, (hF_an z (Metric.sphere_subset_closedBall hz)).meromorphicTrailingCoeffAt_of_ne_zero
      (hFsphere z hz)] at heq
    simpa using heq
  let u : ℂ → ℝ := fun z ↦ 𝒜        M - 𝒜        ‖h z‖
  have hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall (0 : ℂ) ρ) := by
    intro z hz
    have h1 : InnerProductSpace.HarmonicAt (fun _ : ℂ ↦ 𝒜        M) z :=
      InnerProductSpace.harmonicAt_const (𝒜        M)
    have h2 : InnerProductSpace.HarmonicAt (fun x ↦ 𝒜        ‖h x‖) z :=
      (D.analyticOnNhd z hz).harmonicAt_log_norm (D.ne_zero z hz)
    exact h1.sub h2
  have hu_sph_nn : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, 0 ≤ u z := by
    intro z hz
    dsimp only [u]
    rw [hlog_h_sph z hz]
    exact sub_nonneg.mpr (𝒺               (norm_pos_iff.mpr (hFsphere z hz)) (hFM z hz))
  have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, hw_norm]; exact hrρ
  have hpois := hu_harm.circleAverage_re_herglotzRieszKernel_smul hw_ball
  have hmvp : Real.circleAverage u (0 : ℂ) ρ = u 0 := by
    have hu_harm' : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall (0 : ℂ) |ρ|) := by
      rwa [abs_of_pos hρ]
    exact hu_harm'.circleAverage_eq
  have hu_cont : ContinuousOn u (Metric.sphere (0 : ℂ) |ρ|) := by
    rw [abs_of_pos hρ]
    exact fun z hz ↦ (hu_harm z (Metric.sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  have hkern_cont : ContinuousOn (𝓁          ∘ herglotzRieszKernel 0 w) (Metric.sphere (0 : ℂ) |ρ|) := by
    rw [abs_of_pos hρ]
    intro z hz
    have hzw : z - w ≠ 0 := by
      intro h0
      have : z = w := sub_eq_zero.mp h0
      rw [this, mem_sphere_zero_iff_norm, hw_norm] at hz; linarith
    have hc : ContinuousAt (fun x ↦ ((x + w) / (x - w)).re) z :=
      𝓬.continuousAt.comp                    
        ((continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const) hzw)
    simpa [đ                , herglotzRieszKernel_def] using hc.continuousWithinAt
  have hharnack : ((ρ - r) / (ρ + r)) * u 0 ≤ u w := by
    rw [← hpois, ← hmvp, ← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_mono ((hu_cont.circleIntegrable').smul _)
      ((hkern_cont.smul hu_cont).circleIntegrable') fun z hz ↦ ?_
    rw [abs_of_pos hρ] at hz
    simp only [Pi.smul_apply, smul_eq_mul]
    have hk := re_herglotzRieszKernel_ge hw_ball hz
    rw [hw_norm] at hk
    exact mul_le_mul_of_nonneg_right hk (hu_sph_nn z hz)
  have hrear : ((ρ + r) / (ρ - r)) * 𝒜        ‖h w‖ - (2 * r / (ρ - r)) * 𝒜        M ≤ 𝒜        ‖h 0‖ := by
    have hpos1 : 0 < ρ - r := sub_pos.mpr hrρ
    have hpos2 : 0 < ρ + r := by linarith
    have hmul : u 0 ≤ ((ρ + r) / (ρ - r)) * u w := by
      have h1 := mul_le_mul_of_nonneg_left hharnack (show 0 ≤ (ρ + r) / (ρ - r) by positivity)
      have hcancel : ((ρ + r) / (ρ - r)) * (((ρ - r) / (ρ + r)) * u 0) = u 0 := by field_simp
      rwa [hcancel] at h1
    dsimp only [u] at hmul
    have hcoef : ((ρ + r) / (ρ - r)) - 1 = 2 * r / (ρ - r) := by field_simp; ring
    linarith [show ((ρ + r) / (ρ - r)) * (𝒜        M - 𝒜        ‖h w‖) =
      (1 + 2 * r / (ρ - r)) * 𝒜        M - ((ρ + r) / (ρ - r)) * 𝒜        ‖h w‖ by
      rw [← hcoef]; ring]
  have hhw_ge : 𝒜        ‖F w‖ ≤ 𝒜        ‖h w‖ := by
    have hordw : meromorphicOrderAt F w = 0 :=
      (hF_an w (Metric.ball_subset_closedBall hw_ball)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hFw
    have heq := D.log_norm_eq (Metric.ball_subset_closedBall hw_ball) hordw hρ
    rw [hdiv_sph,
      (hF_an w (Metric.ball_subset_closedBall hw_ball)).meromorphicTrailingCoeffAt_of_ne_zero hFw] at heq
    have hsum_nn : 0 ≤ ∑ᶠ i, (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i : ℝ) *
        𝒜        ‖𝓣                       ρ i w‖ := by
      refine finsum_nonneg fun i ↦ ?_
      by_cases hi : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i = 0
      · simp [hi]
      · have hi_mem : i ∈ Metric.ball (0 : ℂ) ρ :=
          (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ)).supportWithinDomain hi
        have hwi : w ≠ i := by
          rintro rfl
          have : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) w = 0 := by
            rw [MeromorphicOn.divisor_apply (hF_an.meromorphicOn.mono_set Metric.ball_subset_closedBall) hw_ball,
              hordw]; simp
          exact hi this
        have hdiv_nn : (0 : ℤ) ≤ MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i :=
          MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hF_an.mono Metric.ball_subset_closedBall) i
        have hdiv_nnR : (0 : ℝ) ≤ (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i : ℝ) := by
          exact_mod_cast hdiv_nn
        have hlog_nn : 0 ≤ 𝒜        ‖𝓣                       ρ i w‖ :=
          𝒧               (one_le_norm_canonicalFactor hi_mem (Metric.ball_subset_closedBall hw_ball) hwi)
        exact mul_nonneg hdiv_nnR hlog_nn
    simp only [𝔃                                     , Pi.zero_apply, 𝕑            , zero_mul,
      finsum_zero, sub_zero] at heq
    linarith
  have hh0_eq : 𝒜        ‖h 0‖ =
      𝒜        ‖F 0‖ +
        ∑ᶠ i, (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i : ℝ) * 𝒜        (ρ / ‖i‖) := by
    have hord0 : meromorphicOrderAt F 0 = 0 :=
      (hF_an 0 (Metric.mem_closedBall_self hρ.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hF0
    have heq := D.log_norm_eq (Metric.mem_closedBall_self hρ.le) hord0 hρ
    rw [hdiv_sph,
      (hF_an 0 (Metric.mem_closedBall_self hρ.le)).meromorphicTrailingCoeffAt_of_ne_zero hF0] at heq
    simp only [𝔃                                     , Pi.zero_apply, 𝕑            , zero_mul,
      finsum_zero, sub_zero] at heq
    rw [heq, add_comm]
    congr 1
    refine finsum_congr fun i ↦ ?_
    by_cases hi : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i = 0
    · simp [hi]
    · have hi_ne0 : i ≠ 0 := by
        rintro rfl
        have : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) 0 = 0 := by
          rw [MeromorphicOn.divisor_apply (hF_an.meromorphicOn.mono_set Metric.ball_subset_closedBall)
            (Metric.mem_ball_self hρ), hord0]; simp
        exact hi this
      have hcf0 : ‖𝓣                       ρ i 0‖ = ρ / ‖i‖ := by
        rw [𝔹                            , mul_zero, sub_zero, zero_sub, mul_neg, norm_div,
          norm_neg, norm_mul, norm_pow, 𝒡                , 𝒢                   hρ.le]
        have hi0 : ‖i‖ ≠ 0 := norm_ne_zero_iff.mpr hi_ne0
        field_simp [hρ.ne', hi0]
      rw [hcf0]
  have hpos_coef : 0 ≤ (ρ + r) / (ρ - r) := by
    have : 0 < ρ - r := sub_pos.mpr hrρ
    positivity
  linarith [mul_le_mul_of_nonneg_left hhw_ge hpos_coef, hh0_eq]

noncomputable def g₄ (s : ℂ) : ℂ := ξ₄ (1 / 2 + s)

lemma differentiable_g₄ : Differentiable ℂ g₄ :=
  differentiable_ξ₄.comp (differentiable_const _ |>.add differentiable_id)

lemma g₄_neg (s : ℂ) : g₄ (-s) = g₄ s := by
  dsimp only [g₄]
  rw [show (1 : ℂ) / 2 + -s = 1 - (1 / 2 + s) by ring, ξ₄_one_sub]

lemma g₄_zero_ne_zero : g₄ 0 ≠ 0 := by simpa [g₄] using ξ₄_half_ne_zero

lemma iteratedDeriv_g₄_odd (k : ℕ) : iteratedDeriv (2 * k + 1) g₄ 0 = 0 := by
  have hcomp : (fun s ↦ g₄ (-s)) = g₄ := funext g₄_neg
  have h := congrArg (fun f ↦ iteratedDeriv (2 * k + 1) f 0) hcomp
  rw [iteratedDeriv_comp_neg (2 * k + 1) g₄ 0, neg_zero] at h
  have hneg : ((-1 : ℂ) ^ (2 * k + 1)) = -1 := by simp [pow_add, pow_mul]
  rw [smul_eq_mul, hneg, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h.symm

noncomputable def F_half (z : ℂ) : ℂ :=
  ∑' n : ℕ, (((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0) * z ^ n

lemma F_half_sq (s : ℂ) : F_half (s ^ 2) = g₄ s := by
  have htsum := 𝓺                                   (c := (0 : ℂ)) (r := ‖s‖ + 1)
    differentiable_g₄.differentiableOn (by rw [mem_ball_zero_iff]; linarith)
  let a : ℕ → ℂ := fun m ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s ^ m
  have hsum : HasSum a (g₄ s) := by
    refine htsum.congr_fun fun m ↦ ?_
    simp only [a, sub_zero, smul_eq_mul]; ring
  have heven : Summable (fun n : ℕ ↦ a (2 * n)) :=
    hsum.summable.comp_injective (fun _ _ h ↦ by omega)
  have hpartial : ∀ N : ℕ, ∑ m ∈ 𝒭            (2 * N), a m = ∑ n ∈ 𝒭            N, a (2 * n) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, 𝓙                    , 𝓙                    ,
        ih, 𝓙                    ]
      have hodd0 : a (2 * N + 1) = 0 := by simp [a, iteratedDeriv_g₄_odd]
      rw [hodd0, add_zero]
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ 𝒭            (2 * N), a m) atTop (𝓝 (g₄ s)) :=
    hsum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ 𝒭            N, a (2 * n)) atTop (𝓝 (∑' n : ℕ, a (2 * n))) :=
    heven.hasSum.tendsto_sum_nat
  have heq : ∑' n : ℕ, a (2 * n) = g₄ s := tendsto_nhds_unique hlim2 (hlim1.congr hpartial)
  unfold F_half
  simpa [a, pow_mul] using heq

lemma differentiable_F_half : Differentiable ℂ F_half := by
  intro z
  let R : ℝ := ‖z‖ + 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let s₀ : ℂ := ((𝒣         (2 * R) : ℝ) : ℂ)
  have htsum := 𝓺                                   (c := (0 : ℂ)) (r := ‖s₀‖ + 1)
    differentiable_g₄.differentiableOn (by rw [mem_ball_zero_iff]; linarith)
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖ ≤ M := by
    have hsum : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m) (g₄ s₀) := by
      refine htsum.congr_fun fun m ↦ ?_
      simp only [sub_zero, smul_eq_mul]; ring
    have hnorm : Tendsto (fun m : ℕ ↦ ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖) atTop (𝓝 0) := by
      simpa using hsum.summable.tendsto_atTop_zero.norm
    obtain ⟨N, hN⟩ := 𝓾.mp                       (hnorm.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let a : ℕ → ℝ := fun m ↦ ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖
    let M₀ : ℝ := (𝒭            (N + 1)).sup' ⟨0, 𝓍.mpr                (Nat.succ_pos N)⟩ a
    refine ⟨max 1 M₀, by positivity, fun m ↦ ?_⟩
    by_cases hm : m ≤ N
    · exact (Ń              a (𝓍.mpr                (Nat.lt_succ_of_le hm))).trans (le_max_right 1 M₀)
    · have hlt := hN m (by omega)
      rw [dist_zero_right, 𝒢                   (norm_nonneg _)] at hlt
      exact hlt.le.trans (le_max_left 1 M₀)
  obtain ⟨M, hM0, hM⟩ := hbdd
  have hdiff_ball : DifferentiableOn ℂ F_half (Metric.ball (0 : ℂ) R) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_two).mul_left M) (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · exact ((differentiable_pow n).const_mul _).differentiableOn
    · rw [mem_ball_zero_iff] at hw
      have hs0_sq : ‖s₀‖ ^ 2 = 2 * R := by
        dsimp only [s₀]
        rw [𝒡                , 𝒢                   (𝓀                _), 𝔟            (by positivity)]
      have hpow_eq : ‖s₀ ^ (2 * n)‖ = (2 * R) ^ n := by rw [norm_pow, pow_mul, hs0_sq]
      have h2R_pos : 0 < (2 * R) ^ n := by positivity
      have hMn := hM (2 * n)
      rw [norm_mul, hpow_eq] at hMn
      rw [norm_mul, norm_pow]
      have hcoef : ‖((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0‖ ≤ M / (2 * R) ^ n :=
        (le_div_iff₀ h2R_pos).mpr hMn
      calc ‖((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0‖ * ‖w‖ ^ n
          ≤ (M / (2 * R) ^ n) * R ^ n :=
            mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (pow_nonneg (norm_nonneg _) n) (by positivity)
        _ = M * (R / (2 * R)) ^ n := by rw [div_pow]; ring
        _ = M * (1 / 2 : ℝ) ^ n := by congr 2; field_simp [hR_pos.ne']
  exact hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith))

lemma F_half_zero_ne_zero : F_half 0 ≠ 0 := by
  have := F_half_sq 0
  rw [zero_pow two_ne_zero] at this
  rw [this]; exact g₄_zero_ne_zero

lemma norm_complex_Gamma_le_real_Gamma {z : ℂ} (hz : 0 < z.re) :
    ‖𝒰             z‖ ≤ 𝔐          z.re := by
  rw [ĸ                         hz, 𝓪                      hz]
  calc ‖∫ x in Set.Ioi (0 : ℝ), 𝒠        (-x) • (x : ℂ) ^ (z - 1)‖
      ≤ ∫ x in Set.Ioi (0 : ℝ), ‖𝒠        (-x) • (x : ℂ) ^ (z - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0 : ℝ), 𝒠        (-x) * x ^ (z.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := hx
        rw [norm_smul, 𝒢                   (𝒲            _).le,
          𝒥                                   hx0]
        simp

lemma real_Gamma_le_four_add_factorial {x : ℝ} {N : ℕ} (hx1 : (1 : ℝ) / 4 ≤ x) (hx2 : x ≤ (N : ℝ) + 1) :
    𝔐          x ≤ 4 + (N.factorial : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [𝓪                      hx0]
  have hint := 𝓨                             hx0
  have hsub1 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hsub2 : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := 𝔕                  zero_le_one
  have hUnion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [𝕀          , 𝕐            , Ď          ]
    constructor
    · intro ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact zero_lt_one.trans ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    𝔺.mpr                 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [hUnion, 𝓂                               hdisj measurableSet_Ioi
    (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have hI1 : ∫ t in Set.Ioc (0 : ℝ) 1, 𝒠        (-t) * t ^ (x - 1) ≤ 4 := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 4)) (Set.Ioc (0 : ℝ) 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    calc ∫ t in Set.Ioc (0 : ℝ) 1, 𝒠        (-t) * t ^ (x - 1)
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(3 : ℝ) / 4) := by
          refine setIntegral_mono_on (hint.mono_set hsub1) hdom measurableSet_Ioc fun t ht ↦ ?_
          have hexp : 𝒠        (-t) ≤ 1 := 𝓥.mpr                   (by linarith [ht.1])
          have hrpow : t ^ (x - 1) ≤ t ^ (-(3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
          calc 𝒠        (-t) * t ^ (x - 1) ≤ 1 * t ^ (x - 1) :=
                mul_le_mul_of_nonneg_right hexp (𝒩                ht.1.le _)
            _ = t ^ (x - 1) := one_mul _
            _ ≤ t ^ (-(3 : ℝ) / 4) := hrpow
      _ = ∫ t in (0 : ℝ)..1, t ^ (-(3 : ℝ) / 4) := (intervalIntegral.integral_of_le zero_le_one).symm
      _ = 4 := by rw [integral_rpow (Or.inl (by norm_num))]; norm_num
  have hI2 : ∫ t in Set.Ioi (1 : ℝ), 𝒠        (-t) * t ^ (x - 1) ≤ (N.factorial : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hintN := 𝓨                             hNpos
    have hGe : 𝔐          ((N : ℝ) + 1) = (N.factorial : ℝ) := 𝕄                           N
    rw [← hGe, 𝓪                      hNpos]
    calc ∫ t in Set.Ioi (1 : ℝ), 𝒠        (-t) * t ^ (x - 1)
        ≤ ∫ t in Set.Ioi (1 : ℝ), 𝒠        (-t) * t ^ (((N : ℝ) + 1) - 1) := by
          refine setIntegral_mono_on (hint.mono_set hsub2)
            (hintN.mono_set hsub2) measurableSet_Ioi fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (𝒴                                ht.le (by linarith)) (𝒲            _).le
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), 𝒠        (-t) * t ^ (((N : ℝ) + 1) - 1) := by
          refine setIntegral_mono_set hintN ?_ hsub2.eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (𝒲            _).le (𝒩                ht.le _)
  linarith

lemma real_Gamma_ge_half_factorial {x : ℝ} {k : ℕ} (hk : 2 ≤ k) (hx : (k : ℝ) + 1 ≤ x) :
    (k.factorial : ℝ) / 2 ≤ 𝔐          x := by
  have hx0 : 0 < x := by linarith [𝓈               (α := ℝ) k]
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hint_x := 𝓨                             hx0
  have hint_k := 𝓨                             hk0
  have hsub1 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hsub2 : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := 𝔕                  zero_le_one
  have hUnion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [𝕀          , 𝕐            , Ď          ]
    constructor
    · intro ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact zero_lt_one.trans ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    𝔺.mpr                 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hsplit_k : (k.factorial : ℝ) =
      (∫ t in Set.Ioc (0 : ℝ) 1, 𝒠        (-t) * t ^ (((k : ℝ) + 1) - 1)) +
      (∫ t in Set.Ioi (1 : ℝ), 𝒠        (-t) * t ^ (((k : ℝ) + 1) - 1)) := by
    rw [← 𝕄                           k, 𝓪                      hk0, hUnion,
      𝓂                               hdisj measurableSet_Ioi
        (hint_k.mono_set hsub1) (hint_k.mono_set hsub2)]
  have hI1_le : ∫ t in Set.Ioc (0 : ℝ) 1, 𝒠        (-t) * t ^ (((k : ℝ) + 1) - 1) ≤ 1 := by
    calc ∫ t in Set.Ioc (0 : ℝ) 1, 𝒠        (-t) * t ^ (((k : ℝ) + 1) - 1)
        ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (hint_k.mono_set hsub1)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact 𝓫.ne                    ))
            measurableSet_Ioc fun t ht ↦ ?_
          have h1 : 𝒠        (-t) ≤ 1 := 𝓥.mpr                   (by linarith [ht.1])
          have h2 : t ^ (((k : ℝ) + 1) - 1) ≤ 1 :=
            Real.rpow_le_one ht.1.le ht.2 (by linarith [𝓈               (α := ℝ) k])
          nlinarith [𝒲            (-t), 𝒩                ht.1.le (((k : ℝ) + 1) - 1)]
      _ = 1 := by simp
  have hI2_le : ∫ t in Set.Ioi (1 : ℝ), 𝒠        (-t) * t ^ (((k : ℝ) + 1) - 1) ≤ 𝔐          x := by
    rw [𝓪                      hx0]
    calc ∫ t in Set.Ioi (1 : ℝ), 𝒠        (-t) * t ^ (((k : ℝ) + 1) - 1)
        ≤ ∫ t in Set.Ioi (1 : ℝ), 𝒠        (-t) * t ^ (x - 1) := by
          refine setIntegral_mono_on (hint_k.mono_set hsub2)
            (hint_x.mono_set hsub2) measurableSet_Ioi fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (𝒴                                ht.le (by linarith)) (𝒲            _).le
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), 𝒠        (-t) * t ^ (x - 1) := by
          refine setIntegral_mono_set hint_x ?_ hsub2.eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (𝒲            _).le (𝒩                ht.le _)
  have hfac2 : (2 : ℝ) ≤ (k.factorial : ℝ) := by
    have : 2 ≤ k.factorial := (show 2 = 𝖚             2 by decide) ▸ Nat.factorial_le hk
    exact_mod_cast this
  linarith

lemma norm_F_half_upper :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ ρ : ℝ, 16 ≤ ρ → ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖F_half z‖ ≤ 𝒠        ((𝒣         ρ / 2) * 𝒜        (𝒣         ρ) + C_up * 𝒣         ρ) := by
  refine ⟨10, by norm_num, fun ρ hρ z hz ↦ ?_⟩
  have hρ_pos : 0 < ρ := by linarith
  let r₀ : ℝ := 𝒣         ρ
  have hr₀_ge4 : 4 ≤ r₀ := by
    have : (4 : ℝ) = 𝒣         16 := by norm_num
    rw [this]; exact 𝔄                 hρ
  have hr₀_pos : 0 < r₀ := by linarith
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_eq_mul_self z
  let s : ℂ := if 0 ≤ s₀.re then s₀ else -s₀
  have hs_sq : s ^ 2 = z := by
    dsimp only [s]; split_ifs <;> [simpa [sq] using hs₀.symm; simpa [sq] using hs₀.symm]
  have hs_re_nn : 0 ≤ s.re := by dsimp only [s]; split_ifs with h; exact h; simp; linarith
  have hs_norm : ‖s‖ ≤ r₀ := by
    rw [mem_closedBall_zero_iff] at hz
    have hsq : ‖s‖ ^ 2 ≤ r₀ ^ 2 := by rw [← norm_pow, hs_sq, 𝔟            hρ_pos.le]; exact hz
    nlinarith [norm_nonneg s, hr₀_pos]
  have hs_re_le : s.re ≤ r₀ := (𝔭                  s).trans hs_norm
  rw [← hs_sq, F_half_sq, g₄, ξ₄_eq_mul_L₄_of_re_gt (by simp; linarith), Complex.Gammaℝ_def]
  have h2_bd : ‖c3 ^ ((1 : ℂ) / 2 + s)‖ ≤ 𝒠        (2 * r₀) := by
    have h2eq : c3 ^ ((1 : ℂ) / 2 + s) = ((𝒣         8 : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s) := rfl
    have hs3 : (0 : ℝ) < 𝒣         8 := 𝓡.mpr             (by norm_num)
    rw [h2eq, 𝒥                                   hs3]
    simp only [add_re, div_ofNat_re, one_re]
    rw [𝕢                    hs3]
    apply 𝓽.mpr              
    have hlog2 := log_sqrt_three_le
    have hlog0 : 0 ≤ 𝒜        (𝒣         8) := 𝒧               one_le_sqrt_three
    nlinarith
  have hpi_bd : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s) / 2)‖ ≤ 1 := by
    rw [𝒥                                   𝓘          ]
    have hexp_le : (-((1 : ℂ) / 2 + s) / 2).re ≤ 0 := by
      simp only [div_ofNat_re, neg_re, add_re, one_re]; linarith
    exact 𝔰                                    (by linarith [𝔜               ]) hexp_le
  have hL_bd : ‖L₄ (1 / 2 + s)‖ ≤ 6 * r₀ := by
    have h1 := norm_L₄_le (s := 1 / 2 + s) (by simp; linarith)
    have hnorm : ‖(1 : ℂ) / 2 + s‖ ≤ 1 / 2 + r₀ := by
      calc ‖(1 : ℂ) / 2 + s‖ ≤ ‖(1 : ℂ) / 2‖ + ‖s‖ := norm_add_le _ _
        _ ≤ 1 / 2 + r₀ := by norm_num; linarith
    linarith
  let N : ℕ := ⌈r₀ / 2 + 3 / 4⌉₊
  have hN_ge : r₀ / 2 + 3 / 4 ≤ (N : ℝ) := 𝕦           _
  have hN_le : (N : ℝ) ≤ r₀ / 2 + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r₀ / 2 + 3 / 4 by positivity)
    linarith
  have hN_pos : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have hG_re : ((1 / 2 + s) / 2 : ℂ).re = (1 / 2 + s.re) / 2 := by
    simp only [div_ofNat_re, add_re, one_re]; try ring
  have hG_bd : ‖𝒰             (((1 : ℂ) / 2 + s) / 2)‖ ≤ 5 * (N : ℝ) ^ N := by
    have hre1 : (1 : ℝ) / 4 ≤ (((1 : ℂ) / 2 + s) / 2).re := by rw [hG_re]; linarith
    have hre2 : (((1 : ℂ) / 2 + s) / 2).re ≤ (N : ℝ) + 1 := by rw [hG_re]; linarith
    calc ‖𝒰             (((1 : ℂ) / 2 + s) / 2)‖
        ≤ 𝔐          (((1 : ℂ) / 2 + s) / 2).re := norm_complex_Gamma_le_real_Gamma (by linarith)
      _ ≤ 4 + (N.factorial : ℝ) := real_Gamma_le_four_add_factorial hre1 hre2
      _ ≤ 4 + (N : ℝ) ^ N := by
          have : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
          linarith [show (N.factorial : ℝ) ≤ (N : ℝ) ^ N by exact_mod_cast this]
      _ ≤ 5 * (N : ℝ) ^ N := by
          have h1 : (1 : ℝ) ≤ (N : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast hN_pos)
          linarith
  have hprod : ‖c3 ^ ((1 : ℂ) / 2 + s) *
      ((Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s) / 2) * 𝒰             (((1 : ℂ) / 2 + s) / 2)) *
      L₄ (1 / 2 + s)‖ ≤ 𝒠        (2 * r₀) * (5 * (N : ℝ) ^ N) * (6 * r₀) := by
    rw [norm_mul, norm_mul, norm_mul]
    have hmid : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s) / 2)‖ *
        ‖𝒰             (((1 : ℂ) / 2 + s) / 2)‖ ≤ 5 * (N : ℝ) ^ N := by
      calc _ ≤ 1 * (5 * (N : ℝ) ^ N) := mul_le_mul hpi_bd hG_bd (norm_nonneg _) zero_le_one
        _ = 5 * (N : ℝ) ^ N := one_mul _
    exact mul_le_mul (mul_le_mul h2_bd hmid (by positivity) (𝒲            _).le) hL_bd
      (norm_nonneg _) (by positivity)
  refine hprod.trans ?_
  have hlogN : 𝒜        (N : ℝ) ≤ 𝒜        r₀ := 𝒺               (by positivity) (by linarith)
  have hlog_r₀_le : 𝒜        r₀ ≤ r₀ := by linarith [𝓇                          hr₀_pos]
  have h15 : 30 * r₀ ≤ 𝒠        (4 * r₀) := by
    have h2 : (4 * r₀) ^ 2 / 2 ≤ 𝒠        (4 * r₀) := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ 4 * r₀ by positivity) 3
      simp [𝓙                    , 𝖚            ] at this
      linarith
    nlinarith
  have hpowN : (N : ℝ) ^ N ≤ 𝒠        ((r₀ / 2) * 𝒜        r₀ + 2 * r₀) := by
    rw [← 𝕙            (show 0 < (N : ℝ) ^ N by positivity), 𝓶           ]
    apply 𝓽.mpr              
    calc (N : ℝ) * 𝒜        (N : ℝ)
        ≤ (r₀ / 2 + 2) * 𝒜        r₀ :=
          mul_le_mul hN_le hlogN (𝒧               (by exact_mod_cast hN_pos)) (by positivity)
      _ = (r₀ / 2) * 𝒜        r₀ + 2 * 𝒜        r₀ := by ring
      _ ≤ (r₀ / 2) * 𝒜        r₀ + 2 * r₀ := by linarith
  calc 𝒠        (2 * r₀) * (5 * (N : ℝ) ^ N) * (6 * r₀)
      = 𝒠        (2 * r₀) * (30 * r₀) * (N : ℝ) ^ N := by ring
    _ ≤ 𝒠        (2 * r₀) * 𝒠        (4 * r₀) * 𝒠        ((r₀ / 2) * 𝒜        r₀ + 2 * r₀) := by gcongr
    _ = 𝒠        ((r₀ / 2) * 𝒜        r₀ + 8 * r₀) := by
        rw [← 𝔵           , ← 𝔵           ]; congr 1; ring
    _ ≤ 𝒠        ((r₀ / 2) * 𝒜        r₀ + 10 * r₀) := by apply 𝓽.mpr              ; linarith

lemma log_norm_F_half_lower :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ R : ℝ, 10 ≤ R →
      F_half ((R ^ 2 : ℝ) : ℂ) ≠ 0 ∧
      (R / 2) * 𝒜        R - C_lo * R ≤ 𝒜        ‖F_half ((R ^ 2 : ℝ) : ℂ)‖ := by
  refine ⟨10, by norm_num, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hsq : ((R ^ 2 : ℝ) : ℂ) = (R : ℂ) ^ 2 := by push_cast; rfl
  rw [hsq, F_half_sq, g₄, ξ₄_eq_mul_L₄_of_re_gt (by simp; linarith), Complex.Gammaℝ_def]
  have hL_ge : (1 : ℝ) / 2 ≤ ‖L₄ (1 / 2 + (R : ℂ))‖ := by
    have h1 := L₄_real_ge_half (σ := 1 / 2 + R) (by linarith)
    have hcast : ((1 / 2 + R : ℝ) : ℂ) = 1 / 2 + (R : ℂ) := by push_cast; rfl
    rw [hcast] at h1
    exact h1.trans (𝔭                  _)
  have hL_ne : L₄ (1 / 2 + (R : ℂ)) ≠ 0 := by intro h0; rw [h0, norm_zero] at hL_ge; linarith
  have h2_ge : (1 : ℝ) ≤ ‖c3 ^ ((1 : ℂ) / 2 + (R : ℂ))‖ := by
    have h2eq : c3 ^ ((1 : ℂ) / 2 + (R : ℂ)) = ((𝒣         8 : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ)) := rfl
    rw [h2eq, 𝒥                                   (𝓡.mpr             (by norm_num))]
    simp only [add_re, div_ofNat_re, one_re, ofReal_re]
    exact Real.one_le_rpow one_le_sqrt_three (by linarith)
  have hpi_eq : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + (R : ℂ)) / 2)‖ =
      Real.pi ^ (-(1 / 2 + R) / 2) := by
    rw [𝒥                                   𝓘          ]
    congr 1; simp only [div_ofNat_re, neg_re, add_re, one_re, ofReal_re]; try ring
  have hG_real : ‖𝒰             (((1 : ℂ) / 2 + (R : ℂ)) / 2)‖ =
      𝔐          ((1 / 2 + R) / 2) := by
    have hcast : (((1 : ℂ) / 2 + (R : ℂ)) / 2) = (((1 / 2 + R) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ķ                   , 𝒡                ,
      𝒢                   (Real.Gamma_pos_of_pos (by linarith)).le]
  let k : ℕ := ⌊R / 2⌋₊ - 1
  have hk_ge2 : 2 ≤ k := by
    have h5 : 5 ≤ ⌊R / 2⌋₊ := 𝔅            (by norm_num; linarith)
    omega
  have hk_ge_R : R / 2 - 2 ≤ (k : ℝ) := by
    have hfl : R / 2 - 1 < (⌊R / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor (R / 2)
    have h1 : 1 ≤ ⌊R / 2⌋₊ := by have : 5 ≤ ⌊R / 2⌋₊ := 𝔅            (by norm_num; linarith); omega
    have hsub : (k : ℝ) = (⌊R / 2⌋₊ : ℝ) - 1 := by dsimp [k]; rw [𝖜            h1]; simp
    linarith
  have hk_le_R : (k : ℝ) + 1 ≤ (1 / 2 + R) / 2 := by
    have hfl : (⌊R / 2⌋₊ : ℝ) ≤ R / 2 := 𝓜            (by positivity)
    have h1 : 1 ≤ ⌊R / 2⌋₊ := by have : 5 ≤ ⌊R / 2⌋₊ := 𝔅            (by norm_num; linarith); omega
    have hsub : (k : ℝ) = (⌊R / 2⌋₊ : ℝ) - 1 := by dsimp [k]; rw [𝖜            h1]; simp
    linarith
  have hG_ge : (k.factorial : ℝ) / 2 ≤ ‖𝒰             (((1 : ℂ) / 2 + (R : ℂ)) / 2)‖ := by
    rw [hG_real]; exact real_Gamma_ge_half_factorial hk_ge2 hk_le_R
  have hG_ne : 𝒰             (((1 : ℂ) / 2 + (R : ℂ)) / 2) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hG_ge
    have : (0 : ℝ) < (k.factorial : ℝ) / 2 := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ hG_ne)) hL_ne
    · exact 𝓊.mpr                        (Or.inl (by norm_num))
    · exact 𝓊.mpr                        (Or.inl (Complex.ofReal_ne_zero.mpr 𝓘.ne'          ))
  · have hnorm_ge : Real.pi ^ (-(1 / 2 + R) / 2) * ((k.factorial : ℝ) / 2) * (1 / 2) ≤
        ‖c3 ^ ((1 : ℂ) / 2 + (R : ℂ)) *
          ((Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + (R : ℂ)) / 2) *
            𝒰             (((1 : ℂ) / 2 + (R : ℂ)) / 2)) *
          L₄ (1 / 2 + (R : ℂ))‖ := by
      rw [norm_mul, norm_mul, norm_mul, hpi_eq]
      have hmid : Real.pi ^ (-(1 / 2 + R) / 2) * ((k.factorial : ℝ) / 2) ≤
          ‖c3 ^ ((1 : ℂ) / 2 + (R : ℂ))‖ *
            (Real.pi ^ (-(1 / 2 + R) / 2) * ‖𝒰             (((1 : ℂ) / 2 + (R : ℂ)) / 2)‖) := by
        calc Real.pi ^ (-(1 / 2 + R) / 2) * ((k.factorial : ℝ) / 2)
            = 1 * (Real.pi ^ (-(1 / 2 + R) / 2) * ((k.factorial : ℝ) / 2)) := (one_mul _).symm
          _ ≤ ‖c3 ^ ((1 : ℂ) / 2 + (R : ℂ))‖ *
                (Real.pi ^ (-(1 / 2 + R) / 2) * ‖𝒰             (((1 : ℂ) / 2 + (R : ℂ)) / 2)‖) :=
              mul_le_mul h2_ge (mul_le_mul_of_nonneg_left hG_ge (𝒩                𝓘.le           _))
                (by positivity) (by positivity)
      exact mul_le_mul hmid hL_ge (by positivity) (by positivity)
    have hlog_ge := 𝒺               (by positivity) hnorm_ge
    refine le_trans ?_ hlog_ge
    rw [𝔡            (by positivity) (by positivity),
      𝔡            (by positivity) (by positivity),
      𝖓             𝓘          , 𝔌            (by positivity) (by norm_num),
      𝔌            (by norm_num) (by norm_num), 𝖗           ]
    have hstirl := Stirling.le_log_factorial_stirling (n := k) (by omega)
    have hlog_k_nn : 0 ≤ 𝒜        (k : ℝ) := 𝒧               (by exact_mod_cast (by omega : 1 ≤ k))
    have hlog_2pi_nn : 0 ≤ 𝒜        (2 * Real.pi) := 𝒧               (by linarith [𝔜               ])
    have hk_stirl : (k : ℝ) * 𝒜        (k : ℝ) - (k : ℝ) ≤ 𝒜        (k.factorial : ℝ) := by linarith
    have hk_ge_quarter : R / 4 ≤ (k : ℝ) := by linarith
    have hlogk_ge : 𝒜        R - 𝒜        4 ≤ 𝒜        (k : ℝ) := by
      have h1 := 𝒺               (by positivity) hk_ge_quarter
      rw [𝔌            hR_pos.ne' (by norm_num)] at h1
      exact h1
    have hlogR_le : 𝒜        R ≤ R := by linarith [𝓇                          hR_pos]
    have hlogR_nn : 0 ≤ 𝒜        R := 𝒧               (by linarith)
    have hlog2_le : 𝒜        2 ≤ 1 := by linarith [𝔳                 ]
    have hlog4_le : 𝒜        4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓶           ]; push_cast; linarith
    have hlogpi_le : 𝒜        Real.pi ≤ 2 :=
      (𝒺               𝓘           𝖈.le              ).trans hlog4_le
    have hlogpi_nn : 0 ≤ 𝒜        Real.pi := 𝒧               (by linarith [𝔜               ])
    have hklogk : (R / 2) * 𝒜        R - 4 * R ≤ (k : ℝ) * 𝒜        (k : ℝ) := by
      have h1 : (R / 2 - 2) * (𝒜        R - 𝒜        4) ≤ (k : ℝ) * 𝒜        (k : ℝ) := by
        by_cases hneg : 𝒜        R - 𝒜        4 ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg).trans (mul_nonneg (by positivity) hlog_k_nn)
        · push Not at hneg
          exact mul_le_mul hk_ge_R hlogk_ge hneg.le (by positivity)
      nlinarith
    have hk_le : (k : ℝ) ≤ R / 2 := by linarith
    nlinarith

lemma F_half_zeros_equiv (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) :
    (∀ u : ℂ, F_half u = 0 ↔ ∃ γ : ℝ, 0 < γ ∧ u = -((γ ^ 2 : ℝ) : ℂ) ∧ L₄ (1 / 2 + (γ : ℂ) * Complex.I) = 0) ∧
    (∀ γ : ℝ, 0 < γ →
      analyticOrderAt F_half (-((γ ^ 2 : ℝ) : ℂ)) = analyticOrderAt L₄ (1 / 2 + (γ : ℂ) * Complex.I)) := by
  have hξ_zero_iff : ∀ s : ℂ, ξ₄ s = 0 ↔ s.re = 1 / 2 ∧ L₄ s = 0 := by
    intro s
    constructor
    · intro h0
      have hre : s.re = 1 / 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1s : 1 / 2 < (1 - s).re := by simp; linarith
          have hξ1 : ξ₄ (1 - s) = 0 := by rw [ξ₄_one_sub, h0]
          rw [ξ₄_eq_mul_L₄_of_re_gt (by linarith)] at hξ1
          have h2 : c3 ^ (1 - s) ≠ 0 := 𝓊.mpr                        (Or.inl (by norm_num))
          have hG : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
          exact hzf (1 - s) h1s ((mul_eq_zero.mp hξ1).resolve_left (mul_ne_zero h2 hG))
        · rw [ξ₄_eq_mul_L₄_of_re_gt (by linarith)] at h0
          have h2 : c3 ^ s ≠ 0 := 𝓊.mpr                        (Or.inl (by norm_num))
          have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
          exact hzf s hgt ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 hG))
      refine ⟨hre, ?_⟩
      rw [ξ₄_eq_mul_L₄_of_re_gt (by linarith)] at h0
      have h2 : c3 ^ s ≠ 0 := 𝓊.mpr                        (Or.inl (by norm_num))
      have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 hG)
    · rintro ⟨hre, hL0⟩
      rw [ξ₄_eq_mul_L₄_of_re_gt (by linarith), hL0, mul_zero]
  constructor
  · intro u
    constructor
    · intro hu0
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self u
      have hs2 : s ^ 2 = u := by simpa [sq] using hs.symm
      rw [← hs2, F_half_sq, g₄, hξ_zero_iff] at hu0
      have hsre : s.re = 0 := by have := hu0.1; simp at this; linarith
      have hs_eq : s = (s.im : ℂ) * Complex.I := by apply 𝓦           <;> simp [hsre]
      have hsim_ne : s.im ≠ 0 := by
        intro him0
        have hs0 : s = 0 := by rw [hs_eq, him0, 𝓢                  , zero_mul]
        rw [hs0, add_zero] at hu0
        exact ξ₄_half_ne_zero ((hξ_zero_iff _).mpr hu0)
      refine ⟨|s.im|, abs_pos.mpr hsim_ne, ?_, ?_⟩
      · have hsq1 : s ^ 2 = -((s.im ^ 2 : ℝ) : ℂ) := by
          conv_lhs => rw [hs_eq]
          rw [mul_pow, 𝔱           ]; push_cast; ring
        rw [← hs2, hsq1, sq_abs]
      · rcases le_or_gt 0 s.im with hge | hlt
        · rw [abs_of_nonneg hge, ← hs_eq]; exact hu0.2
        · rw [abs_of_neg hlt]
          have hconj : (1 : ℂ) / 2 + ((-s.im : ℝ) : ℂ) * Complex.I = conj (1 / 2 + s) := by
            apply 𝓦           <;> simp [hsre]
          rw [hconj, L₄_conj, hu0.2, map_zero]
    · rintro ⟨γ, _, rfl, hL0⟩
      have hsq : ((γ : ℂ) * Complex.I) ^ 2 = -((γ ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, 𝔱           ]; push_cast; ring
      rw [← hsq, F_half_sq, g₄, hξ_zero_iff]
      exact ⟨by simp, hL0⟩
  · intro γ hγ
    let u₀ : ℂ := -((γ ^ 2 : ℝ) : ℂ)
    let s₀ : ℂ := (γ : ℂ) * Complex.I
    have hs₀_sq : s₀ ^ 2 = u₀ := by dsimp [s₀, u₀]; rw [mul_pow, 𝔱           ]; push_cast; ring
    have h1 : analyticOrderAt g₄ s₀ = analyticOrderAt L₄ (1 / 2 + s₀) := by
      let W : ℂ → ℂ := fun s ↦ c3 ^ (1 / 2 + s) * Complex.Gammaℝ (1 / 2 + s)
      have hW_an : AnalyticAt ℂ W s₀ := by
        have hdiff : DifferentiableOn ℂ W {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
          intro z hz
          have hre : -(1 / 2 : ℝ) < z.re := hz
          have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ c3 ^ (1 / 2 + w)) z :=
            (differentiableAt_const _ |>.add differentiableAt_id).const_cpow (Or.inl (by norm_num))
          have hG_re : 0 < ((1 / 2 + z) / 2 : ℂ).re := by
            simp only [div_ofNat_re, add_re, one_re]; linarith
          have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (1 / 2 + w)) z := by
            have hGamma : DifferentiableAt ℂ 𝒰             ((1 / 2 + z) / 2) :=
              ĭ                              _ (fun m hm ↦ by
                have := congrArg 𝓁          hm; simp at this; linarith)
            have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 + w) / 2) z := by fun_prop
            have hpi : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-(1 / 2 + w) / 2)) z :=
              (((differentiableAt_const _ |>.add differentiableAt_id).neg.div_const _).const_cpow
                (Or.inl (Complex.ofReal_ne_zero.mpr 𝓘.ne'          )))
            have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ 𝒰             ((1 / 2 + w) / 2)) z :=
              DifferentiableAt.comp z hGamma hlin
            have hmul := hpi.mul hcomp
            exact hmul
          exact (hd1.mul hd2).differentiableWithinAt
        exact (hdiff.analyticOnNhd (isOpen_lt continuous_const continuous_re)) s₀ (by simp [s₀])
      have hW_ne : W s₀ ≠ 0 :=
        mul_ne_zero (𝓊.mpr                        (Or.inl (by norm_num)))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₀]))
      have hge : g₄ =ᶠ[𝓝 s₀] fun s ↦ W s * L₄ (1 / 2 + s) := by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
          (by simp [s₀] : (-(1 / 2 : ℝ)) < s₀.re)]
          with s hs
        dsimp only [g₄, W]
        exact ξ₄_eq_mul_L₄_of_re_gt (by simp; linarith)
      have hLshift_an : AnalyticAt ℂ (fun s ↦ L₄ (1 / 2 + s)) s₀ :=
        ((differentiable_L₄.comp (differentiable_const _ |>.add differentiable_id)).differentiableOn.analyticOnNhd
          isOpen_univ) s₀ (𝓅            _)
      have hmul_ord : analyticOrderAt (fun s ↦ W s * L₄ (1 / 2 + s)) s₀ =
          analyticOrderAt W s₀ + analyticOrderAt (fun s ↦ L₄ (1 / 2 + s)) s₀ :=
        analyticOrderAt_mul hW_an hLshift_an
      rw [analyticOrderAt_congr hge, hmul_ord, hW_an.analyticOrderAt_eq_zero.mpr hW_ne, zero_add]
      have hL_an : AnalyticAt ℂ L₄ (1 / 2 + s₀) :=
        (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ) _ (𝓅            _)
      have hL_ne_top : analyticOrderAt L₄ (1 / 2 + s₀) ≠ ⊤ := by
        intro htop
        have h0 := (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (𝓅            _) (analyticOrderAt_eq_top.mp htop)
        exact L₄_real_ne_zero zero_lt_one (h0 (𝓅            1))
      lift analyticOrderAt L₄ (1 / 2 + s₀) to ℕ using hL_ne_top with m hm
      rw [hLshift_an.analyticOrderAt_eq_natCast]
      have hm' := hL_an.analyticOrderAt_eq_natCast.mp hm.symm
      obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := hm'
      refine ⟨fun s ↦ q (1 / 2 + s), hq_an.comp (by fun_prop), hq_ne, ?_⟩
      have hcont : ContinuousAt (fun s : ℂ ↦ 1 / 2 + s) s₀ := by fun_prop
      filter_upwards [hcont.tendsto.eventually hq_eq] with s hs
      simpa [add_sub_add_left_eq_sub] using hs
    have hF_an : AnalyticAt ℂ F_half u₀ :=
      (differentiable_F_half.differentiableOn.analyticOnNhd isOpen_univ) u₀ (𝓅            _)
    have hF_ne_top : analyticOrderAt F_half u₀ ≠ ⊤ := by
      intro htop
      have h0 := (differentiable_F_half.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (𝓅            _) (analyticOrderAt_eq_top.mp htop)
      exact F_half_zero_ne_zero (h0 (𝓅            0))
    lift analyticOrderAt F_half u₀ to ℕ using hF_ne_top with m hm
    have h2 : analyticOrderAt g₄ s₀ = (m : ℕ∞) := by
      obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := hF_an.analyticOrderAt_eq_natCast.mp hm.symm
      have hg_an : AnalyticAt ℂ g₄ s₀ :=
        (differentiable_g₄.differentiableOn.analyticOnNhd isOpen_univ) s₀ (𝓅            _)
      rw [hg_an.analyticOrderAt_eq_natCast]
      refine ⟨fun s ↦ (s + s₀) ^ m * q (s ^ 2), ?_, ?_, ?_⟩
      · have hsq_an : AnalyticAt ℂ (fun s : ℂ ↦ s ^ 2) s₀ := by fun_prop
        have hq_comp : AnalyticAt ℂ (fun s : ℂ ↦ q (s ^ 2)) s₀ := by
          rw [← hs₀_sq] at hq_an
          exact AnalyticAt.comp (g := q) (f := fun s : ℂ ↦ s ^ 2) hq_an hsq_an
        exact ((by fun_prop : AnalyticAt ℂ (fun s : ℂ ↦ (s + s₀) ^ m) s₀).mul hq_comp)
      · refine mul_ne_zero (pow_ne_zero m ?_) (by rw [hs₀_sq]; exact hq_ne)
        dsimp only [s₀]; intro h0; have := congrArg 𝔬          h0; simp at this; linarith
      · have hcont : ContinuousAt (fun s : ℂ ↦ s ^ 2) s₀ := by fun_prop
        rw [← hs₀_sq] at hq_eq
        filter_upwards [hcont.tendsto.eventually hq_eq] with s hs
        rw [← F_half_sq s, hs]
        have hfact : s ^ 2 - s₀ ^ 2 = (s - s₀) * (s + s₀) := by ring
        rw [hfact, mul_pow, smul_eq_mul, smul_eq_mul]; ring
    rw [← hm, ← h1, h2]

/- Helper lemmas for Pillar 2 (kept modular so compilation stays fast) -/

lemma F_half_an_closedBall (R : ℝ) : AnalyticOnNhd ℂ F_half (Metric.closedBall (0 : ℂ) R) :=
  (differentiable_F_half.differentiableOn.analyticOnNhd isOpen_univ).mono (𝔊               _)

lemma F_half_analyticOrderAt_ne_top (u : ℂ) : analyticOrderAt F_half u ≠ ⊤ := by
  intro htop
  have h0 := (differentiable_F_half.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (𝓅            _) (analyticOrderAt_eq_top.mp htop)
  exact F_half_zero_ne_zero (h0 (𝓅            0))

lemma enat_map_cast_untop₀ (n : ℕ) : (ENat.map Nat.cast (n : ℕ∞)).untop₀ = (n : ℤ) := by
  simp

lemma exists_zero_finset (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∃ Z : Finset ℝ, ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0 := by
  classical
  obtain ⟨hz_iff, _⟩ := F_half_zeros_equiv hzf
  have hfin := (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (T ^ 2))).finiteSupport
    (isCompact_closedBall (0 : ℂ) (T ^ 2))
  refine ⟨hfin.toFinset.image (fun u ↦ 𝒣         ‖u‖) |>.filter
    (fun g ↦ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0), fun g ↦ ?_⟩
  simp only [𝒦                , 𝔙               , 𝓹                      , 𝓒                   ]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨hg0, hgT, hL0⟩
    refine ⟨⟨-((g ^ 2 : ℝ) : ℂ), ?_, ?_⟩, hg0, hgT, hL0⟩
    · have hmem : -((g ^ 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (T ^ 2) := by
        rw [mem_closedBall_zero_iff, norm_neg, 𝒡                , 𝒢                   (sq_nonneg g)]
        nlinarith
      have hF0 : F_half (-((g ^ 2 : ℝ) : ℂ)) = 0 := (hz_iff _).mpr ⟨g, hg0, rfl, hL0⟩
      have hne0 : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        fun h0 ↦ ((F_half_an_closedBall (T ^ 2) _ hmem).analyticOrderAt_eq_zero.mp h0) hF0
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (T ^ 2)) hmem]
      cases h : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) with
      | top => exact absurd h (F_half_analyticOrderAt_ne_top _)
      | coe n =>
        rw [enat_map_cast_untop₀]
        exact_mod_cast (fun hn : n = 0 ↦ hne0 (by rw [h, hn]; rfl))
    · rw [norm_neg, 𝒡                , 𝒢                   (sq_nonneg g), 𝕘            hg0.le]

lemma F_half_divisor_weighted_sum (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    {t : ℝ} (ht : 0 < t) {Z : Finset ℝ}
    (hZ : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ t ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0)
    (φ : ℝ → ℝ) :
    (∑ᶠ u, (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2)) u : ℝ) * φ ‖u‖) =
      ∑ g ∈ Z, ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) * φ (g ^ 2) := by
  classical
  obtain ⟨hz_iff, hord_eq⟩ := F_half_zeros_equiv hzf
  have hfin := (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2))).finiteSupport
    (isCompact_closedBall (0 : ℂ) (t ^ 2))
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (fun u hu ↦ by
    rw [ł             , 𝓹                      , 𝓒                   ]
    intro h0
    rw [𝓒                   , h0, 𝕑            , zero_mul] at hu
    exact hu rfl)]
  symm
  refine 𝖄              (fun g _ ↦ -((g ^ 2 : ℝ) : ℂ)) ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨hg0, hgt, hL0⟩ := (hZ g).mp hg
    simp only [𝓹                      , 𝓒                   ]
    have hmem : -((g ^ 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (t ^ 2) := by
      rw [mem_closedBall_zero_iff, norm_neg, 𝒡                , 𝒢                   (sq_nonneg g)]
      nlinarith
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (t ^ 2)) hmem]
    have hF0 : F_half (-((g ^ 2 : ℝ) : ℂ)) = 0 := (hz_iff _).mpr ⟨g, hg0, rfl, hL0⟩
    have hne0 : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) ≠ 0 :=
      fun h0 ↦ ((F_half_an_closedBall (t ^ 2) _ hmem).analyticOrderAt_eq_zero.mp h0) hF0
    cases h : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) with
    | top => exact absurd h (F_half_analyticOrderAt_ne_top _)
    | coe n =>
      rw [enat_map_cast_untop₀]
      exact_mod_cast (fun hn : n = 0 ↦ hne0 (by rw [h, hn]; rfl))
  · intro g₁ hg₁ g₂ hg₂ heq
    have h1 := ((hZ g₁).mp hg₁).1
    have h2 := ((hZ g₂).mp hg₂).1
    have hre := congrArg 𝓁          heq
    simp only [neg_re, ofReal_re, neg_inj] at hre
    nlinarith
  · intro u hu
    simp only [𝓹                      , 𝓒                   ] at hu
    have hu_mem : u ∈ Metric.closedBall (0 : ℂ) (t ^ 2) :=
      (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2))).supportWithinDomain hu
    have hFu0 : F_half u = 0 := by
      by_contra hne
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (t ^ 2)) hu_mem,
        (F_half_an_closedBall (t ^ 2) u hu_mem).analyticOrderAt_eq_zero.mpr hne] at hu
      simp at hu
    obtain ⟨g, hg0, rfl, hL0⟩ := (hz_iff u).mp hFu0
    refine ⟨g, (hZ g).mpr ⟨hg0, ?_, hL0⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_neg, 𝒡                , 𝒢                   (sq_nonneg g)] at hu_mem
    nlinarith
  · intro g hg
    obtain ⟨hg0, hgt, _⟩ := (hZ g).mp hg
    have hmem : -((g ^ 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (t ^ 2) := by
      rw [mem_closedBall_zero_iff, norm_neg, 𝒡                , 𝒢                   (sq_nonneg g)]
      nlinarith
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (t ^ 2)) hmem,
      norm_neg, 𝒡                , 𝒢                   (sq_nonneg g)]
    cases h : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) with
    | top => exact absurd h (F_half_analyticOrderAt_ne_top _)
    | coe n =>
      rw [enat_map_cast_untop₀, ← hord_eq g hg0, h]
      simp

lemma summable_succ_mul_half_pow : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left 2)
  have h1 : (1 : ℝ) + (j : ℝ) * (1 / 2 : ℝ) ≤ (1 + (1 / 2 : ℝ)) ^ j :=
    one_add_mul_le_pow (by norm_num) j
  have h2 : ((j + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j := by
    push_cast; norm_num at h1; linarith
  calc ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j
      ≤ (2 * (3 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ j := by rw [mul_pow]; ring
    _ = 2 * (3 / 4 : ℝ) ^ j := by norm_num

lemma pillar2_zero_sum_bound (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) :
    ∃ C_sum : ℝ, ∀ (T : ℝ) (Z : Finset ℝ), 2 ≤ T →
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0) →
      ∑ g ∈ Z, ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) / (1 / 4 + g ^ 2) ≤ C_sum := by
  classical
  obtain ⟨C_up, hCup_pos, hF_upper⟩ := norm_F_half_upper
  let c₀ : ℝ := max 0 (-𝒜        ‖F_half 0‖)
  let C₁ : ℝ := (2 + 4 * C_up + 2 * c₀ + 10) / 𝒜        4
  have hc0_nn : 0 ≤ c₀ := le_max_left _ _
  have hlog4_pos : 0 < 𝒜        4 := 𝓷            (by norm_num)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hN_up : ∀ (t : ℝ) (Z : Finset ℝ), 2 ≤ t →
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ t ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0) →
      (∑ g ∈ Z, ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)) ≤ C₁ * t * 𝒜        t := by
    intro t Z ht hZ
    have ht0 : 0 < t := by linarith
    have h4t2 : 16 ≤ 4 * t ^ 2 := by nlinarith
    have hsqrt4 : 𝒣         (4 * t ^ 2) = 2 * t := by
      rw [show 4 * t ^ 2 = (2 * t) ^ 2 by ring, 𝕘            (by positivity)]
    let M : ℝ := 𝒠        (t * 𝒜        (2 * t) + C_up * (2 * t))
    have hM1 : 1 ≤ M := 𝖉               (by
      have : 0 ≤ 𝒜        (2 * t) := 𝒧               (by linarith); positivity)
    have hFM : ∀ z ∈ Metric.sphere (0 : ℂ) |4 * t ^ 2|, ‖F_half z‖ ≤ M := by
      intro z hz
      rw [abs_of_pos (by positivity)] at hz
      have hle := hF_upper (4 * t ^ 2) h4t2 z (Metric.sphere_subset_closedBall hz)
      rw [hsqrt4] at hle
      simpa [M, show 2 * t / 2 = t by ring] using hle
    have hjens := (F_half_an_closedBall |4 * t ^ 2|).sum_divisor_le (c := 0) (r := t ^ 2) (R := 4 * t ^ 2) (M := M)
      (by rw [abs_of_pos (by positivity)]; positivity)
      (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; nlinarith)
      hM1 F_half_zero_ne_zero hFM
    rw [abs_of_pos (by positivity)] at hjens
    have hdiv_cast : ((∑ᶠ u, MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2)) u : ℤ) : ℝ) =
        ∑ᶠ u, (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2)) u : ℝ) :=
      map_finsum (𝖏               ℝ)
        ((MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2))).finiteSupport
          (isCompact_closedBall _ _))
    have hsum_eq := F_half_divisor_weighted_sum hzf ht0 hZ (fun _ ↦ 1)
    simp only [mul_one] at hsum_eq
    rw [← hsum_eq, ← hdiv_cast]
    refine hjens.trans ?_
    have h4rat : 4 * t ^ 2 / t ^ 2 = 4 := by field_simp
    rw [h4rat, 𝔌            (by positivity) (norm_pos_iff.mpr F_half_zero_ne_zero).ne', 𝓩           ]
    dsimp only [C₁]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hlog4_pos.le
    have hlog2t : 𝒜        (2 * t) ≤ 2 * 𝒜        t := by
      rw [𝔡            (by norm_num) ht0.ne']
      linarith [𝒺               (by norm_num) ht]
    have hlogt_ge : (1 : ℝ) / 2 ≤ 𝒜        t := by
      linarith [𝒺               (by norm_num) ht, Real.log_two_gt_d9]
    have hc0_ge : -𝒜        ‖F_half 0‖ ≤ c₀ := le_max_right _ _
    have htlog_ge1 : 1 ≤ t * 𝒜        t := by nlinarith
    have hbd1 : t * 𝒜        (2 * t) ≤ 2 * t * 𝒜        t := by nlinarith
    have hbd2 : C_up * (2 * t) ≤ 4 * C_up * t * 𝒜        t := by
      have : 2 * t ≤ 4 * t * 𝒜        t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hCup_pos.le]
    have hbd3 : c₀ ≤ 2 * c₀ * t * 𝒜        t := by
      nlinarith [mul_le_mul_of_nonneg_left htlog_ge1 hc0_nn]
    nlinarith
  obtain ⟨Z₁, hZ₁⟩ := exists_zero_finset hzf (by norm_num : (0 : ℝ) < 2)
  let C_small : ℝ := ∑ g ∈ Z₁, ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) / (1 / 4 + g ^ 2)
  have hsum_dyad : Summable (fun j : ℕ ↦ (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * 𝒜        2)) / (2 ^ j : ℝ) ^ 2) := by
    refine (summable_succ_mul_half_pow.mul_left (2 * C₁ * 𝒜        2)).congr fun j ↦ ?_
    have hpow : (2 ^ (j + 1) : ℝ) / (2 ^ j : ℝ) ^ 2 = 2 * (1 / 2 : ℝ) ^ j := by
      rw [pow_succ, sq, one_div, inv_pow]; field_simp
    calc (2 * C₁ * 𝒜        2) * (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j)
        = C₁ * (2 * (1 / 2 : ℝ) ^ j) * (((j + 1 : ℕ) : ℝ) * 𝒜        2) := by ring
      _ = C₁ * ((2 ^ (j + 1) : ℝ) / (2 ^ j : ℝ) ^ 2) * (((j + 1 : ℕ) : ℝ) * 𝒜        2) := by rw [← hpow]
      _ = (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * 𝒜        2)) / (2 ^ j : ℝ) ^ 2 := by ring
  refine ⟨C_small + ∑' j : ℕ, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * 𝒜        2)) / (2 ^ j : ℝ) ^ 2,
    fun T Z hT hZ ↦ ?_⟩
  let w (g : ℝ) : ℝ := ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)
  have hw_nn : ∀ g, 0 ≤ w g := fun _ ↦ 𝓈               _
  rw [← 𝓸                                    Z (fun g ↦ g ≤ 2)]
  have hpart1 : ∑ g ∈ Z.filter (fun g ↦ g ≤ 2), w g / (1 / 4 + g ^ 2) ≤ C_small := by
    refine 𝒵                                     ?_ (fun g _ _ ↦ div_nonneg (hw_nn g) (by positivity))
    intro g hg
    obtain ⟨hgZ, hg2⟩ := 𝒦.mp                 hg
    exact (hZ₁ g).mpr ⟨((hZ g).mp hgZ).1, hg2, ((hZ g).mp hgZ).2.2⟩
  let K : ℕ := Nat.log 2 ⌈T⌉₊ + 2
  have hpart2 : ∑ g ∈ Z.filter (fun g ↦ ¬ g ≤ 2), w g / (1 / 4 + g ^ 2) ≤
      ∑ j ∈ 𝒭            K, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * 𝒜        2)) / (2 ^ j : ℝ) ^ 2 := by
    have hcover : Z.filter (fun g ↦ ¬ g ≤ 2) ⊆
        (𝒭            K).biUnion (fun j ↦ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ))) := by
      intro g hg
      obtain ⟨hgZ, hng2⟩ := 𝒦.mp                 hg
      push Not at hng2
      obtain ⟨_, hgT, _⟩ := (hZ g).mp hgZ
      rw [𝔯                 ]
      let j : ℕ := Nat.log 2 ⌊g⌋₊
      have hfl_ge2 : 2 ≤ ⌊g⌋₊ := 𝔅            (by norm_num; linarith)
      have hj_lt : j < K := by
        have hfl_le : ⌊g⌋₊ ≤ ⌈T⌉₊ := 𝕻                  (hgT.trans (𝕦           T))
        have := 𝕺                  (b := 2) hfl_le
        dsimp [j, K]; omega
      have hpow1 : (2 ^ j : ℝ) ≤ (⌊g⌋₊ : ℝ) := by exact_mod_cast 𝕲                   2 (by omega : ⌊g⌋₊ ≠ 0)
      have hpow2 : (⌊g⌋₊ : ℝ) + 1 ≤ (2 ^ (j + 1) : ℝ) := by
        have : ⌊g⌋₊ < 2 ^ (j + 1) := 𝕒                        (by norm_num) ⌊g⌋₊
        exact_mod_cast this
      by_cases heq : (2 ^ j : ℝ) = g
      · have hj1 : 1 ≤ j := by
          by_contra h0; push Not at h0
          have : j = 0 := by omega
          rw [this, pow_zero] at heq; linarith
        refine ⟨j - 1, 𝓍.mpr                (by omega), 𝒦.mpr                 ⟨hgZ, ?_, ?_⟩⟩
        · rw [← heq]
          exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega : j - 1 < j)
        · rw [show j - 1 + 1 = j by omega, heq]
      · refine ⟨j, 𝓍.mpr                hj_lt, 𝒦.mpr                 ⟨hgZ, ?_, ?_⟩⟩
        · exact lt_of_le_of_ne (hpow1.trans (𝓜            (by linarith))) heq
        · linarith [𝔉                    g]
    have hdisj_shells : 𝕧                    (𝒭            K : Set ℕ)
        (fun j ↦ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ))) := by
      intro j₁ _ j₂ _ hne
      show Disjoint _ _
      rw [𝔨                   ]
      intro g h1 h2
      have ha := (𝒦.mp                 h1).2
      have hb := (𝒦.mp                 h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (2 ^ (j₁ + 1) : ℝ) ≤ (2 ^ j₂ : ℝ) := by
          exact_mod_cast 𝓠                    (by norm_num) (by omega)
        linarith
      · have : (2 ^ (j₂ + 1) : ℝ) ≤ (2 ^ j₁ : ℝ) := by
          exact_mod_cast 𝓠                    (by norm_num) (by omega)
        linarith
    calc ∑ g ∈ Z.filter (fun g ↦ ¬ g ≤ 2), w g / (1 / 4 + g ^ 2)
        ≤ ∑ g ∈ (𝒭            K).biUnion (fun j ↦ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ))),
            w g / (1 / 4 + g ^ 2) :=
          𝒵                                     hcover (fun g _ _ ↦ div_nonneg (hw_nn g) (by positivity))
      _ = ∑ j ∈ 𝒭            K, ∑ g ∈ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ)),
            w g / (1 / 4 + g ^ 2) := 𝕤                  hdisj_shells
      _ ≤ ∑ j ∈ 𝒭            K, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * 𝒜        2)) / (2 ^ j : ℝ) ^ 2 := by
          refine 𝓃                 fun j _ ↦ ?_
          obtain ⟨Zj, hZj⟩ := exists_zero_finset hzf (show (0 : ℝ) < (2 ^ (j + 1) : ℝ) by positivity)
          have hsub_Zj : Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ)) ⊆ Zj := by
            intro g hg
            obtain ⟨hgZ, _, hgle⟩ := 𝒦.mp                 hg
            exact (hZj g).mpr ⟨((hZ g).mp hgZ).1, hgle, ((hZ g).mp hgZ).2.2⟩
          have hstep1 : ∑ g ∈ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ)),
              w g / (1 / 4 + g ^ 2) ≤ (∑ g ∈ Zj, w g) / (2 ^ j : ℝ) ^ 2 := by
            rw [𝔀             ]
            calc _ ≤ ∑ g ∈ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ)),
                  w g / (2 ^ j : ℝ) ^ 2 := by
                  refine 𝓃                 fun g hg ↦ ?_
                  have hgt := (𝒦.mp                 hg).2.1
                  refine div_le_div_of_nonneg_left (hw_nn g) (by positivity) ?_
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
              _ ≤ ∑ g ∈ Zj, w g / (2 ^ j : ℝ) ^ 2 :=
                  𝒵                                     hsub_Zj (fun g _ _ ↦ div_nonneg (hw_nn g) (by positivity))
          have h2j1 : (2 : ℝ) ≤ (2 ^ (j + 1) : ℝ) := by
            have : 2 ≤ 2 ^ (j + 1) := (show 2 = 2 ^ 1 by norm_num) ▸ 𝓠                    (by norm_num) (by omega)
            exact_mod_cast this
          have hup := hN_up (2 ^ (j + 1) : ℝ) Zj h2j1 hZj
          rw [𝓶           ] at hup
          exact hstep1.trans (div_le_div_of_nonneg_right hup (by positivity))
  have htail : ∑ j ∈ 𝒭            K, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * 𝒜        2)) / (2 ^ j : ℝ) ^ 2 ≤
      ∑' j : ℕ, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * 𝒜        2)) / (2 ^ j : ℝ) ^ 2 :=
    hsum_dyad.sum_le_tsum (𝒭            K) (fun j _ ↦ by
      have : 0 ≤ 𝒜        2 := 𝒧               (by norm_num); positivity)
  linarith

lemma pillar2_zero_count_lower (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) (A : ℝ) :
    ∃ (T : ℝ) (Z : Finset ℝ), 2 ≤ T ∧
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0) ∧
      A * T < ∑ g ∈ Z.filter (fun g ↦ 1 ≤ g ∧ g ≤ T / 2),
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) := by
  classical
  obtain ⟨C_up, hCup_pos, hF_upper⟩ := norm_F_half_upper
  obtain ⟨C_lo, hClo_pos, hF_lower⟩ := log_norm_F_half_lower
  by_contra hno
  push Not at hno
  let A' : ℝ := max A 1
  have hA'_pos : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hN_lin : ∀ (t : ℝ) (Z : Finset ℝ), 1 ≤ t →
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ t ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0) →
      ∑ g ∈ Z.filter (fun g ↦ 1 ≤ g), ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) ≤
        2 * A' * t := by
    intro t Z ht hZ
    obtain ⟨Z2, hZ2⟩ := exists_zero_finset hzf (by linarith : (0 : ℝ) < 2 * t)
    have hle := hno (2 * t) Z2 (by linarith) hZ2
    have hsub : Z.filter (fun g ↦ 1 ≤ g) ⊆ Z2.filter (fun g ↦ 1 ≤ g ∧ g ≤ 2 * t / 2) := by
      intro g hg
      obtain ⟨hgZ, hg1⟩ := 𝒦.mp                 hg
      obtain ⟨hg0, hgt, hL0⟩ := (hZ g).mp hgZ
      exact 𝒦.mpr                 ⟨(hZ2 g).mpr ⟨hg0, by linarith, hL0⟩, hg1, by linarith⟩
    calc _ ≤ ∑ g ∈ Z2.filter (fun g ↦ 1 ≤ g ∧ g ≤ 2 * t / 2),
            ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) :=
          𝒵                                     hsub (fun _ _ _ ↦ 𝓈               _)
      _ ≤ A * (2 * t) := hle
      _ ≤ A' * (2 * t) := mul_le_mul_of_nonneg_right (le_max_left A 1) (by linarith)
      _ = 2 * A' * t := by ring
  obtain ⟨Z_small, hZ_small⟩ := exists_zero_finset hzf zero_lt_one
  let w (g : ℝ) : ℝ := ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)
  have hw_nn : ∀ g, 0 ≤ w g := fun _ ↦ 𝓈               _
  let N_small : ℝ := ∑ g ∈ Z_small, w g
  let L_small : ℝ := ∑ g ∈ Z_small, w g * |𝒜        g|
  have hsum_k : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by
    refine summable_succ_mul_half_pow.congr fun k ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  let S_dyad : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)
  have hcontra : ∀ R : ℝ, 10 ≤ R →
      (1 / 5) * R * 𝒜        R ≤
        (2 * C_lo + C_up + 1 + 12 * A' * 𝒜        2 * S_dyad) * R +
        (2 * N_small) * 𝒜        (3 * R) + (𝒜        ‖F_half 0‖ + 2 * L_small) := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hfin_supp := (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (9 * R ^ 2))).finiteSupport
      (isCompact_closedBall (0 : ℂ) (9 * R ^ 2))
    have hinf_Ioo : (Set.Ioo (89 / 10 * R ^ 2) (9 * R ^ 2)).Infinite := Set.Ioo_infinite (by nlinarith)
    have hfin_norms : ((fun u : ℂ ↦ ‖u‖) '' (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (9 * R ^ 2))).support).Finite :=
      hfin_supp.image _
    obtain ⟨ρ, hρ_mem, hρ_avoid⟩ := (hinf_Ioo.sdiff hfin_norms).nonempty
    have hρ_gt : 89 / 10 * R ^ 2 < ρ := hρ_mem.1
    have hρ_lt : ρ < 9 * R ^ 2 := hρ_mem.2
    have hρ_pos : 0 < ρ := by nlinarith
    have hρ_ge16 : 16 ≤ ρ := by nlinarith
    have hsqrt_le : 𝒣         ρ ≤ 3 * R := by rw [𝕸                 (by positivity)]; nlinarith
    have hFsph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, F_half z ≠ 0 := by
      intro z hz hFz0
      rw [mem_sphere_zero_iff_norm] at hz
      have hmem_cb : z ∈ Metric.closedBall (0 : ℂ) (9 * R ^ 2) := by
        rw [mem_closedBall_zero_iff, hz]; linarith
      have hne0 : analyticOrderAt F_half z ≠ 0 :=
        fun h0 ↦ ((F_half_an_closedBall (9 * R ^ 2) z hmem_cb).analyticOrderAt_eq_zero.mp h0) hFz0
      have hsupp : z ∈ (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (9 * R ^ 2))).support := by
        rw [𝓒                   , MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (9 * R ^ 2)) hmem_cb]
        cases h : analyticOrderAt F_half z with
        | top => exact absurd h (F_half_analyticOrderAt_ne_top _)
        | coe n =>
          rw [enat_map_cast_untop₀]
          exact_mod_cast (fun hn : n = 0 ↦ hne0 (by rw [h, hn]; rfl))
      exact hρ_avoid ⟨z, hsupp, hz⟩
    let M : ℝ := 𝒠        ((3 * R / 2) * 𝒜        (3 * R) + C_up * (3 * R))
    have hM1 : 1 ≤ M := 𝖉               (by
      have : 0 ≤ 𝒜        (3 * R) := 𝒧               (by linarith); positivity)
    have hFM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖F_half z‖ ≤ M := by
      intro z hz
      have hle := hF_upper ρ hρ_ge16 z (Metric.sphere_subset_closedBall hz)
      refine hle.trans (𝓽.mpr               ?_)
      have h1 : 𝒜        (𝒣         ρ) ≤ 𝒜        (3 * R) :=
        𝒺               (𝓡.mpr             hρ_pos) hsqrt_le
      have hnn : 0 ≤ 𝒜        (𝒣         ρ) := 𝒧               (by
        rw [𝖘            zero_le_one hρ_pos.le]; nlinarith)
      nlinarith [mul_le_mul hsqrt_le h1 hnn (by positivity)]
    obtain ⟨hFR_ne, hFR_lo⟩ := hF_lower R hR
    have hharn := harnack_zero_lower_bound differentiable_F_half F_half_zero_ne_zero
      (r := R ^ 2) (ρ := ρ) (M := M) (by positivity) (by nlinarith)
      (w := ((R ^ 2 : ℝ) : ℂ)) (by rw [𝒡                , 𝒢                   (sq_nonneg R)])
      hFR_ne hFsph hM1 hFM
    have hLHS : (1 / 5) * R * 𝒜        R - (2 * C_lo + C_up + 1) * R ≤
        ((ρ + R ^ 2) / (ρ - R ^ 2)) * 𝒜        ‖F_half ((R ^ 2 : ℝ) : ℂ)‖ -
          (2 * R ^ 2 / (ρ - R ^ 2)) * 𝒜        M := by
      have hden_pos : 0 < ρ - R ^ 2 := by nlinarith
      have hcoef1_ge : (5 : ℝ) / 4 ≤ (ρ + R ^ 2) / (ρ - R ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith
      have hcoef1_le : (ρ + R ^ 2) / (ρ - R ^ 2) ≤ 2 := by rw [div_le_iff₀ hden_pos]; nlinarith
      have hcoef2_le : 2 * R ^ 2 / (ρ - R ^ 2) ≤ 26 / 100 := by rw [div_le_iff₀ hden_pos]; nlinarith
      have hlogM_eq : 𝒜        M = (3 * R / 2) * 𝒜        (3 * R) + C_up * (3 * R) := 𝓩            _
      have hlog3R : 𝒜        (3 * R) ≤ 𝒜        R + 2 := by
        rw [𝔡            (by norm_num) hR_pos.ne']
        linarith [𝓇                          (by norm_num : (0 : ℝ) < 3)]
      have hlogM_le : 𝒜        M ≤ (3 / 2) * R * 𝒜        R + (3 + 3 * C_up) * R := by
        rw [hlogM_eq]; nlinarith
      have hlogM_nn : 0 ≤ 𝒜        M := 𝒧               hM1
      have hlogR_nn : 0 ≤ 𝒜        R := 𝒧               (by linarith)
      have hterm1 : (5 / 4) * ((R / 2) * 𝒜        R) - 2 * C_lo * R ≤
          ((ρ + R ^ 2) / (ρ - R ^ 2)) * 𝒜        ‖F_half ((R ^ 2 : ℝ) : ℂ)‖ := by
        have h1 := mul_le_mul_of_nonneg_left hFR_lo (show 0 ≤ (ρ + R ^ 2) / (ρ - R ^ 2) by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hcoef1_ge (show 0 ≤ (R / 2) * 𝒜        R by positivity),
          mul_le_mul_of_nonneg_right hcoef1_le (show 0 ≤ C_lo * R by positivity)]
      have hterm2 : (2 * R ^ 2 / (ρ - R ^ 2)) * 𝒜        M ≤
          (26 / 100) * ((3 / 2) * R * 𝒜        R + (3 + 3 * C_up) * R) :=
        mul_le_mul hcoef2_le hlogM_le hlogM_nn (by norm_num)
      nlinarith
    obtain ⟨Zρ, hZρ⟩ := exists_zero_finset hzf (𝓡.mpr             hρ_pos)
    have hzero_sum_eq : ∑ᶠ u, (MeromorphicOn.divisor F_half (Metric.ball (0 : ℂ) ρ) u : ℝ) * 𝒜        (ρ / ‖u‖) =
        2 * ∑ g ∈ Zρ, w g * 𝒜        (𝒣         ρ / g) := by
      have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor F_half (Metric.ball (0 : ℂ) ρ) u =
          MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (𝒣         ρ ^ 2)) u := by
        intro u
        rw [𝔟            hρ_pos.le]
        by_cases hub : u ∈ Metric.ball (0 : ℂ) ρ
        · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ((F_half_an_closedBall ρ).mono Metric.ball_subset_closedBall) hub,
            MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall ρ) (Metric.ball_subset_closedBall hub)]
        · rw [𝓎                                                     _ hub]
          by_cases hucb : u ∈ Metric.closedBall (0 : ℂ) ρ
          · have husph : u ∈ Metric.sphere (0 : ℂ) ρ := by
              rw [mem_ball_zero_iff, not_lt] at hub
              rw [mem_closedBall_zero_iff] at hucb
              rw [mem_sphere_zero_iff_norm]; linarith
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall ρ) hucb,
              (F_half_an_closedBall ρ u hucb).analyticOrderAt_eq_zero.mpr (hFsph u husph)]
            simp
          · rw [𝓎                                                     _ hucb]
      simp_rw [hdiv_eq]
      rw [F_half_divisor_weighted_sum hzf (𝓡.mpr             hρ_pos) hZρ (fun x ↦ 𝒜        (ρ / x)),
        𝓔             ]
      refine 𝒿                rfl fun g hg ↦ ?_
      have hg0 := ((hZρ g).mp hg).1
      have hlog2 : 𝒜        (ρ / g ^ 2) = 2 * 𝒜        (𝒣         ρ / g) := by
        rw [show ρ / g ^ 2 = (𝒣         ρ / g) ^ 2 by rw [div_pow, 𝔟            hρ_pos.le], 𝓶           ]
        norm_num
      rw [hlog2]; ring
    have hRHS : ∑ᶠ u, (MeromorphicOn.divisor F_half (Metric.ball (0 : ℂ) ρ) u : ℝ) * 𝒜        (ρ / ‖u‖) ≤
        2 * (N_small * 𝒜        (3 * R) + L_small) + 12 * A' * 𝒜        2 * S_dyad * R := by
      rw [hzero_sum_eq, ← 𝓸                                    Zρ (fun g ↦ 1 ≤ g)]
      have hsmall_bd : ∑ g ∈ Zρ.filter (fun g ↦ ¬ 1 ≤ g), w g * 𝒜        (𝒣         ρ / g) ≤
          N_small * 𝒜        (3 * R) + L_small := by
        have hsub_sm : Zρ.filter (fun g ↦ ¬ 1 ≤ g) ⊆ Z_small := by
          intro g hg
          obtain ⟨hgZ, hng1⟩ := 𝒦.mp                 hg
          push Not at hng1
          exact (hZ_small g).mpr ⟨((hZρ g).mp hgZ).1, hng1.le, ((hZρ g).mp hgZ).2.2⟩
        have hlog3R_nn : 0 ≤ 𝒜        (3 * R) := 𝒧               (by linarith)
        calc ∑ g ∈ Zρ.filter (fun g ↦ ¬ 1 ≤ g), w g * 𝒜        (𝒣         ρ / g)
            ≤ ∑ g ∈ Zρ.filter (fun g ↦ ¬ 1 ≤ g), (w g * 𝒜        (3 * R) + w g * |𝒜        g|) := by
              refine 𝓃                 fun g hg ↦ ?_
              have hg0 := ((hZρ g).mp (𝒦.mp                 hg).1).1
              rw [𝔌            (𝓡.mpr             hρ_pos).ne' hg0.ne']
              have h1 := 𝒺               (𝓡.mpr             hρ_pos) hsqrt_le
              have h2 : -𝒜        g ≤ |𝒜        g| := neg_le_abs _
              nlinarith [hw_nn g]
          _ ≤ ∑ g ∈ Z_small, (w g * 𝒜        (3 * R) + w g * |𝒜        g|) :=
              𝒵                                     hsub_sm (fun g _ _ ↦ by positivity [hw_nn g])
          _ = N_small * 𝒜        (3 * R) + L_small := by rw [𝕎                     , ← 𝔧             ]
      let K : ℕ := Nat.log 2 ⌈𝒣         ρ⌉₊ + 2
      have hbig_bd : ∑ g ∈ Zρ.filter (fun g ↦ 1 ≤ g), w g * 𝒜        (𝒣         ρ / g) ≤
          6 * A' * 𝒜        2 * S_dyad * R := by
        let shell (k : ℕ) := Zρ.filter (fun g ↦ 1 ≤ g ∧ 𝒣         ρ / (2 ^ (k + 1) : ℝ) < g ∧ g ≤ 𝒣         ρ / (2 ^ k : ℝ))
        have hcover : Zρ.filter (fun g ↦ 1 ≤ g) ⊆ (𝒭            K).biUnion shell := by
          intro g hg
          obtain ⟨hgZ, hg1⟩ := 𝒦.mp                 hg
          obtain ⟨hg0, hg_le, _⟩ := (hZρ g).mp hgZ
          rw [𝔯                 ]
          let q : ℝ := 𝒣         ρ / g
          have hq1 : 1 ≤ q := (one_le_div hg0).mpr hg_le
          let k : ℕ := Nat.log 2 ⌊q⌋₊
          have hfl_ge1 : 1 ≤ ⌊q⌋₊ := 𝔅            (by simpa using hq1)
          have hk_lt : k < K := by
            have hq_le : q ≤ 𝒣         ρ := div_le_self (𝓀                _) hg1
            have hfl_le : ⌊q⌋₊ ≤ ⌈𝒣         ρ⌉₊ := 𝕻                  (hq_le.trans (𝕦           _))
            have := 𝕺                  (b := 2) hfl_le
            dsimp [k, K]; omega
          have hpow1 : (2 ^ k : ℝ) ≤ q :=
            (show (2 ^ k : ℝ) ≤ (⌊q⌋₊ : ℝ) by exact_mod_cast 𝕲                   2 (by omega)).trans
              (𝓜            (by linarith))
          have hpow2 : q < (2 ^ (k + 1) : ℝ) := by
            have h1 : ⌊q⌋₊ < 2 ^ (k + 1) := 𝕒                        (by norm_num) ⌊q⌋₊
            have h2 : (⌊q⌋₊ : ℝ) + 1 ≤ (2 ^ (k + 1) : ℝ) := by exact_mod_cast h1
            linarith [𝔉                    q]
          refine ⟨k, 𝓍.mpr                hk_lt, 𝒦.mpr                 ⟨hgZ, hg1, ?_, ?_⟩⟩
          · rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hg0).mp hpow2
            linarith
          · rw [le_div_iff₀ (by positivity)]
            have := (le_div_iff₀ hg0).mp hpow1
            linarith
        have hdisj : 𝕧                    (𝒭            K : Set ℕ) shell := by
          intro k₁ _ k₂ _ hne
          show Disjoint _ _
          rw [𝔨                   ]
          intro g hg1 hg2
          have h1 := (𝒦.mp                 hg1).2
          have h2 := (𝒦.mp                 hg2).2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hpow : (2 ^ (k₁ + 1) : ℝ) ≤ (2 ^ k₂ : ℝ) := by
              exact_mod_cast 𝓠                    (by norm_num) (by omega)
            have hdiv : 𝒣         ρ / (2 ^ k₂ : ℝ) ≤ 𝒣         ρ / (2 ^ (k₁ + 1) : ℝ) :=
              div_le_div_of_nonneg_left (𝓀                _) (by positivity) hpow
            linarith
          · have hpow : (2 ^ (k₂ + 1) : ℝ) ≤ (2 ^ k₁ : ℝ) := by
              exact_mod_cast 𝓠                    (by norm_num) (by omega)
            have hdiv : 𝒣         ρ / (2 ^ k₁ : ℝ) ≤ 𝒣         ρ / (2 ^ (k₂ + 1) : ℝ) :=
              div_le_div_of_nonneg_left (𝓀                _) (by positivity) hpow
            linarith
        calc ∑ g ∈ Zρ.filter (fun g ↦ 1 ≤ g), w g * 𝒜        (𝒣         ρ / g)
            ≤ ∑ g ∈ (𝒭            K).biUnion shell, w g * 𝒜        (𝒣         ρ / g) :=
              𝒵                                     hcover (fun g hg _ ↦ by
                obtain ⟨k, _, hgk⟩ := 𝔯.mp                  hg
                have ⟨hg0, hgle, _⟩ := (hZρ g).mp (𝒦.mp                 hgk).1
                exact mul_nonneg (hw_nn g) (𝒧               ((one_le_div hg0).mpr hgle)))
          _ = ∑ k ∈ 𝒭            K, ∑ g ∈ shell k, w g * 𝒜        (𝒣         ρ / g) :=
              𝕤                  hdisj
          _ ≤ ∑ k ∈ 𝒭            K, (6 * A' * 𝒜        2 * R) * (((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by
              refine 𝓃                 fun k _ ↦ ?_
              by_cases hk_ne : (shell k).Nonempty
              · obtain ⟨g₀, hg₀⟩ := hk_ne
                have ht1 : 1 ≤ 𝒣         ρ / (2 ^ k : ℝ) := by
                  have h := (𝒦.mp                 hg₀).2; linarith
                obtain ⟨Zk, hZk⟩ := exists_zero_finset hzf (by linarith : (0 : ℝ) < 𝒣         ρ / (2 ^ k : ℝ))
                have hsub_Zk : shell k ⊆ Zk.filter (fun g ↦ 1 ≤ g) := by
                  intro g hg
                  obtain ⟨hgZ, hg1, _, hgle⟩ := 𝒦.mp                 hg
                  exact 𝒦.mpr                 ⟨(hZk g).mpr ⟨((hZρ g).mp hgZ).1, hgle, ((hZρ g).mp hgZ).2.2⟩, hg1⟩
                have hlog_bd : ∀ g ∈ shell k, 𝒜        (𝒣         ρ / g) ≤ ((k + 1 : ℕ) : ℝ) * 𝒜        2 := by
                  intro g hg
                  obtain ⟨hgZ, _, hglt, _⟩ := 𝒦.mp                 hg
                  have hg0 := ((hZρ g).mp hgZ).1
                  have hrat : 𝒣         ρ / g ≤ (2 ^ (k + 1) : ℝ) := by
                    rw [div_le_iff₀ hg0]
                    have := (div_lt_iff₀ (show (0 : ℝ) < 2 ^ (k + 1) by positivity)).mp hglt
                    linarith
                  calc 𝒜        (𝒣         ρ / g) ≤ 𝒜        ((2 ^ (k + 1) : ℝ)) :=
                        𝒺               (div_pos (𝓡.mpr             hρ_pos) hg0) hrat
                    _ = ((k + 1 : ℕ) : ℝ) * 𝒜        2 := 𝓶            2 (k + 1)
                have hlog2_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * 𝒜        2 :=
                  mul_nonneg (𝓈               _) (𝒧               (by norm_num))
                calc ∑ g ∈ shell k, w g * 𝒜        (𝒣         ρ / g)
                    ≤ ∑ g ∈ shell k, w g * (((k + 1 : ℕ) : ℝ) * 𝒜        2) :=
                      𝓃                 fun g hg ↦ mul_le_mul_of_nonneg_left (hlog_bd g hg) (hw_nn g)
                  _ ≤ ∑ g ∈ Zk.filter (fun g ↦ 1 ≤ g), w g * (((k + 1 : ℕ) : ℝ) * 𝒜        2) :=
                      𝒵                                     hsub_Zk (fun g _ _ ↦ mul_nonneg (hw_nn g) hlog2_nn)
                  _ = (∑ g ∈ Zk.filter (fun g ↦ 1 ≤ g), w g) * (((k + 1 : ℕ) : ℝ) * 𝒜        2) :=
                      (𝔧              ..).symm
                  _ ≤ (2 * A' * (𝒣         ρ / (2 ^ k : ℝ))) * (((k + 1 : ℕ) : ℝ) * 𝒜        2) :=
                      mul_le_mul_of_nonneg_right (hN_lin _ Zk ht1 hZk) hlog2_nn
                  _ ≤ (2 * A' * (3 * R / (2 ^ k : ℝ))) * (((k + 1 : ℕ) : ℝ) * 𝒜        2) := by gcongr
                  _ = (6 * A' * 𝒜        2 * R) * (((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by ring
              · rw [ŀ.mp                                hk_ne, Ľ               ]
                have : 0 ≤ 𝒜        2 := 𝒧               (by norm_num); positivity
          _ = (6 * A' * 𝒜        2 * R) * ∑ k ∈ 𝒭            K, ((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) :=
              (𝓔              ..).symm
          _ ≤ (6 * A' * 𝒜        2 * R) * S_dyad :=
              mul_le_mul_of_nonneg_left (hsum_k.sum_le_tsum (𝒭            K) (fun k _ ↦ by positivity))
                (by have : 0 ≤ 𝒜        2 := 𝒧               (by norm_num); positivity)
          _ = 6 * A' * 𝒜        2 * S_dyad * R := by ring
      linarith
    linarith
  let K₁ : ℝ := 2 * C_lo + C_up + 1 + 12 * A' * 𝒜        2 * S_dyad
  let K₂ : ℝ := 2 * N_small
  let K₃ : ℝ := 𝒜        ‖F_half 0‖ + 2 * L_small
  let R : ℝ := max 10 (𝒠        (5 * (|K₁| + |K₂| + |K₃| + 10)))
  have hR10 : 10 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hlogR_ge : 5 * (|K₁| + |K₂| + |K₃| + 10) ≤ 𝒜        R := by
    rw [← 𝓩            (5 * (|K₁| + |K₂| + |K₃| + 10))]
    exact 𝒺               (𝒲            _) (le_max_right _ _)
  have hhc := hcontra R hR10
  have hlog3R_le : 𝒜        (3 * R) ≤ R := by
    have h1 : 𝒜        (3 * R) = 𝒜        3 + 𝒜        R := 𝔡            (by norm_num) hR_pos.ne'
    have h2 : 𝒜        3 ≤ 2 := by linarith [𝓇                          (by norm_num : (0 : ℝ) < 3)]
    have h4 : 𝒜        R ≤ R / 2 := by
      have := 𝓇                          (show 0 < R / 2 by positivity)
      rw [𝔌            hR_pos.ne' (by norm_num)] at this
      linarith [𝔳                 ]
    linarith
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂, N_small]; exact mul_nonneg (by norm_num) (𝕫                 fun g _ ↦ hw_nn g)
  have hK₁_le : K₁ * R ≤ |K₁| * R := mul_le_mul_of_nonneg_right (le_abs_self K₁) hR_pos.le
  have hK₂_le : K₂ * 𝒜        (3 * R) ≤ |K₂| * R :=
    (mul_le_mul_of_nonneg_left hlog3R_le hK₂_nn).trans (mul_le_mul_of_nonneg_right (le_abs_self K₂) hR_pos.le)
  have hK₃_le : K₃ ≤ |K₃| * R := (le_abs_self K₃).trans (le_mul_of_one_le_right (abs_nonneg K₃) (by linarith))
  nlinarith


/- Section 4: Pillar 3 (Fejér explicit-formula bound) -/

open scoped FourierTransform

/- Part 4A: Fejér kernel and Fourier inversion -/

noncomputable def fejerKernel (T v : ℝ) : ℝ :=
  if v = 0 then T / (2 * Real.pi) else (1 - 𝒻        (T * v)) / (Real.pi * T * v ^ 2)

lemma fejerKernel_nonneg {T : ℝ} (hT : 0 < T) (v : ℝ) : 0 ≤ fejerKernel T v := by
  unfold fejerKernel
  split_ifs with hv
  · positivity
  · exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

lemma fejerKernel_even (T v : ℝ) : fejerKernel T (-v) = fejerKernel T v := by
  unfold fejerKernel
  by_cases hv : v = 0
  · simp [hv]
  · simp [hv, 𝖙           ]

lemma fejerKernel_le_const {T : ℝ} (hT : 0 < T) (v : ℝ) :
    fejerKernel T v ≤ T / (2 * Real.pi) := by
  unfold fejerKernel
  split_ifs with hv
  · exact le_rfl
  · have hsin_sq : 1 - 𝒻        (T * v) = 2 * (𝒹        (T * v / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul' (T * v / 2)
      have h2 := Real.sin_sq_add_cos_sq (T * v / 2)
      have h3 : 2 * (T * v / 2) = T * v := by ring
      rw [h3] at h1
      linarith
    have hsin_le : (𝒹        (T * v / 2)) ^ 2 ≤ (T * v / 2) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := T * v / 2)
      nlinarith [sq_abs (𝒹        (T * v / 2)), sq_abs (T * v / 2), abs_nonneg (𝒹        (T * v / 2))]
    have hnum : 1 - 𝒻        (T * v) ≤ T ^ 2 * v ^ 2 / 2 := by
      rw [hsin_sq]; nlinarith
    have hden : 0 < Real.pi * T * v ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [𝓘          ]

lemma fejerKernel_le_inv_sq {T : ℝ} (hT : 0 < T) {v : ℝ} (hv : v ≠ 0) :
    fejerKernel T v ≤ 2 / (Real.pi * T * v ^ 2) := by
  unfold fejerKernel
  rw [if_neg hv]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (T * v)]) (by positivity)

lemma measurable_fejerKernel (T : ℝ) : Measurable (fejerKernel T) := by
  unfold fejerKernel
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id))).div
      (measurable_const.mul (measurable_id.pow_const 2)))

lemma integrable_fejerKernel {T : ℝ} (hT : 0 < T) : Integrable (fejerKernel T) := by
  let Ck : ℝ := T / Real.pi + 4 / (Real.pi * T)
  have hdom : Integrable (fun v : ℝ ↦ Ck * (1 + v ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul Ck
  refine hdom.mono' (measurable_fejerKernel T).aestronglyMeasurable (𝒶                           fun v ↦ ?_)
  rw [𝒢                   (fejerKernel_nonneg hT v)]
  have h1v : 0 < 1 + v ^ 2 := by positivity
  by_cases hv : |v| ≤ 1
  · have hv2 : 1 + v ^ 2 ≤ 2 := by
      have : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
      linarith
    have hinv : (1 : ℝ) / 2 ≤ (1 + v ^ 2)⁻¹ := by
      rw [one_div]; exact (inv_le_inv₀ zero_lt_two h1v).mpr hv2
    calc fejerKernel T v
        ≤ T / (2 * Real.pi) := fejerKernel_le_const hT v
      _ = (T / Real.pi) * (1 / 2) := by ring
      _ ≤ (T / Real.pi) * (1 + v ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ Ck * (1 + v ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [Ck]; linarith [show (0 : ℝ) ≤ 4 / (Real.pi * T) by positivity]
  · push Not at hv
    have hvne : v ≠ 0 := by intro h; simp [h] at hv; linarith
    have hv2 : 1 + v ^ 2 ≤ 2 * v ^ 2 := by nlinarith [sq_abs v]
    have hinv : (2 * v ^ 2)⁻¹ ≤ (1 + v ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) h1v).mpr hv2
    calc fejerKernel T v
        ≤ 2 / (Real.pi * T * v ^ 2) := fejerKernel_le_inv_sq hT hvne
      _ = (4 / (Real.pi * T)) * (2 * v ^ 2)⁻¹ := by field_simp; ring
      _ ≤ (4 / (Real.pi * T)) * (1 + v ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ Ck * (1 + v ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [Ck]; linarith [show (0 : ℝ) ≤ T / Real.pi by positivity]

lemma integral_tent_cos_eq {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ∫ t in (0 : ℝ)..T, (1 - t / T) * 𝒻        (t * v) = Real.pi * fejerKernel T v := by
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, 𝖔            , mul_one, fejerKernel, ↓reduceIte]
    have hder : ∀ t ∈ 𝕇        (0 : ℝ) T,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / (2 * T)) (1 - t / T) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * T)) (2 * t / (2 * T)) t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 * T)
      have hsub := h1.fun_sub h2
      have hTne : T ≠ 0 := hT.ne'
      have heq : (1 : ℝ) - 2 * t / (2 * T) = 1 - t / T := by field_simp
      rwa [heq] at hsub
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    have hTne : T ≠ 0 := hT.ne'
    field_simp
    ring
  · unfold fejerKernel
    rw [if_neg hv]
    let G : ℝ → ℝ := fun x ↦ (1 - x / T) * 𝒹        (x * v) / v - 𝒻        (x * v) / (T * v ^ 2)
    have hder : ∀ t ∈ 𝕇        (0 : ℝ) T, HasDerivAt G ((1 - t / T) * 𝒻        (t * v)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x / T) (-(1 / T)) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const T)
        simpa using h
      have h2 : HasDerivAt (fun x : ℝ ↦ 𝒹        (x * v)) (𝒻        (t * v) * v) t := by
        have hm : HasDerivAt (fun x : ℝ ↦ x * v) v t := by simpa using (hasDerivAt_id t).mul_const v
        exact (Real.hasDerivAt_sin (t * v)).comp t hm
      have h3 : HasDerivAt (fun x : ℝ ↦ 𝒻        (x * v)) (-𝒹        (t * v) * v) t := by
        have hm : HasDerivAt (fun x : ℝ ↦ x * v) v t := by simpa using (hasDerivAt_id t).mul_const v
        exact (Real.hasDerivAt_cos (t * v)).comp t hm
      have hprod := ((h1.fun_mul h2).div_const v).fun_sub (h3.div_const (T * v ^ 2))
      have hTne : T ≠ 0 := hT.ne'
      have heq : (-(1 / T) * 𝒹        (t * v) + (1 - t / T) * (𝒻        (t * v) * v)) / v -
          -𝒹        (t * v) * v / (T * v ^ 2) = (1 - t / T) * 𝒻        (t * v) := by
        field_simp
        ring
      rwa [heq] at hprod
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    dsimp [G]
    have hTT : 1 - T / T = 0 := by rw [div_self hT.ne', sub_self]
    rw [hTT]
    simp only [zero_mul, zero_div, zero_sub, Real.sin_zero, 𝖔            ]
    have hTne : T ≠ 0 := hT.ne'
    field_simp
    ring

lemma integral_tent_exp_eq_fejerKernel {T : ℝ} (hT : 0 < T) (v : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * (v : ℂ) * Complex.I) =
      (fejerKernel T v : ℂ) := by
  have hint_neg : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * (v : ℂ) * Complex.I))
      volume (-T) 0 := Continuous.intervalIntegrable (by fun_prop) (-T) 0
  have hint_pos : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * (v : ℂ) * Complex.I))
      volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hneg_eq :
      ∫ t in (-T)..0, ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * (v : ℂ) * Complex.I) =
        ∫ t in (0 : ℝ)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒞           (-(t : ℂ) * (v : ℂ) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * (v : ℂ) * Complex.I))
    simp only [neg_zero, abs_neg, 𝔮                 , neg_mul] at hcomp
    convert hcomp.symm using 2
    ext t
    ring_nf
  rw [hneg_eq, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 T) hint_pos]
  have hcongr :
      ∫ t in (0 : ℝ)..T,
        (((1 - |t| / T : ℝ) : ℂ) * 𝒞           (-(t : ℂ) * (v : ℂ) * Complex.I) +
          ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * (v : ℂ) * Complex.I)) =
      (2 : ℂ) * (((∫ t in (0 : ℝ)..T, (1 - t / T) * 𝒻        (t * v)) : ℝ) : ℂ) := by
    have h1 : ∀ t ∈ 𝕇        (0 : ℝ) T,
        ((1 - |t| / T : ℝ) : ℂ) * 𝒞           (-(t : ℂ) * (v : ℂ) * Complex.I) +
          ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * (v : ℂ) * Complex.I) =
        (2 : ℂ) * (((1 - t / T) * 𝒻        (t * v) : ℝ) : ℂ) := by
      intro t ht
      rw [𝔆              hT.le] at ht
      rw [abs_of_nonneg ht.1]
      have hcos : 𝒞           (-(t : ℂ) * (v : ℂ) * Complex.I) +
          𝒞           ((t : ℂ) * (v : ℂ) * Complex.I) = 2 * (𝒻        (t * v) : ℂ) := by
        have ha : (t : ℂ) * (v : ℂ) * Complex.I = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have hb : -(t : ℂ) * (v : ℂ) * Complex.I = ((-(t * v) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [ha, hb, 𝕥                , 𝕥                , 𝔮                 ,
          į              , ē              , ę                 ]
        ring
      rw [𝔋                 ]
      linear_combination ((1 - t / T : ℝ) : ℂ) * hcos
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  rw [hcongr, integral_tent_cos_eq hT v]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

lemma integral_fejerKernel_exp_eq_tent {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    ∫ v : ℝ, 𝒞           ((γ : ℂ) * (v : ℂ) * Complex.I) * (fejerKernel T v : ℂ) =
      ((max (1 - |γ| / T) 0 : ℝ) : ℂ) := by
  let tentFn : ℝ → ℂ := fun w ↦ ((max (1 - |2 * Real.pi * w| / T) 0 : ℝ) : ℂ)
  have htent_cont : Continuous tentFn := by dsimp [tentFn]; fun_prop
  have htent_supp : HasCompactSupport tentFn := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T / (2 * Real.pi)) (b := T / (2 * Real.pi)))
    intro w hw
    rw [𝓒                   ] at hw
    have hpos : 0 < 1 - |2 * Real.pi * w| / T := by
      by_contra hle
      push Not at hle
      apply hw
      dsimp [tentFn]
      rw [max_eq_right hle, 𝓢                  ]
    have habs : |2 * Real.pi * w| < T := by
      have : |2 * Real.pi * w| / T < 1 := by linarith
      exact (div_lt_one hT).mp this
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
    have hw_abs : |w| < T / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
      linarith
    rw [neg_div]
    exact ⟨by linarith [(abs_lt.mp hw_abs).1], by linarith [(abs_lt.mp hw_abs).2]⟩
  have htent_int : Integrable tentFn := htent_cont.integrable_of_hasCompactSupport htent_supp
  have hF_eq : 𝓕 tentFn = fun v : ℝ ↦ (fejerKernel T v : ℂ) := by
    ext v
    rw [𝔫                                     ]
    simp only [smul_eq_mul]
    have hscale :
        ∫ w : ℝ, 𝒞           (↑(-2 * Real.pi * w * v) * Complex.I) * tentFn w =
          (2 * Real.pi)⁻¹ •
            ∫ t : ℝ, 𝒞           (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) := by
      have h := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ 𝒞           (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ))
        (2 * Real.pi)
      rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))] at h
      convert h using 2
      ext w
      dsimp [tentFn]
      congr 1
      push_cast
      ring_nf
    rw [hscale, 𝔲                ]
    have hzero : ∀ t : ℝ, t ∉ Set.Ioc (-T) T →
        𝒞           (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) = 0 := by
      intro t ht
      have habs : T ≤ |t| := by
        by_contra hlt
        push Not at hlt
        exact ht ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
      have hle : 1 - |t| / T ≤ 0 := by
        have : 1 ≤ |t| / T := (one_le_div hT).mpr habs
        linarith
      rw [max_eq_right hle, 𝓢                  , mul_zero]
    have hind : ∫ t : ℝ, 𝒞           (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) =
        ∫ t in Set.Ioc (-T) T,
          𝒞           (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) := by
      rw [← 𝔦                                measurableSet_Ioc]
      congr 1
      ext t
      by_cases ht : t ∈ Set.Ioc (-T) T
      · simp only [𝔈                    ht]
      · simp only [𝔁                       ht]
        exact hzero t ht
    rw [hind, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hcongr :
        ∫ t in (-T)..T, 𝒞           (↑(-t * v) * Complex.I) * ((max (1 - |t| / T) 0 : ℝ) : ℂ) =
        ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * ((-v : ℝ) : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [𝔆              (by linarith : -T ≤ T)] at ht
      have habs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
      have hnn : 0 ≤ 1 - |t| / T := sub_nonneg.mpr ((div_le_one hT).mpr habs)
      dsimp only
      rw [max_eq_left hnn, mul_comm]
      congr 1
      push_cast
      ring_nf
    rw [hcongr]
    have hfe := integral_tent_exp_eq_fejerKernel hT (-v)
    rw [fejerKernel_even] at hfe
    convert hfe using 1
    push_cast
    ring
  have hF_int : Integrable (𝓕 tentFn) := by
    rw [hF_eq]
    exact (integrable_fejerKernel hT).ofReal
  have hinv := congr_fun (htent_cont.fourierInv_fourier_eq htent_int hF_int) (γ / (2 * Real.pi))
  rw [hF_eq, Real.fourierInv_eq'] at hinv
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * (γ / (2 * Real.pi)) = γ := mul_div_cancel₀ γ hpi
  convert hinv using 1
  · congr 1
    ext v
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    have hmul : 2 * Real.pi * (γ / (2 * Real.pi) * v) = γ * v := by field_simp
    rw [hmul]
    push_cast
    ring
  · dsimp [tentFn]
    rw [harg]

lemma integral_fejerKernel_eq_one {T : ℝ} (hT : 0 < T) :
    ∫ v : ℝ, fejerKernel T v = 1 := by
  have h := integral_fejerKernel_exp_eq_tent hT 0
  simp only [𝓢                  , zero_mul, 𝕮               , one_mul, abs_zero, zero_div,
    sub_zero, max_eq_left zero_le_one, ė                 ] at h
  have hre := congr_arg 𝓁          h
  have hc := 𝔑.integral_comp_comm                 (integrable_fejerKernel hT)
  change (∫ v : ℝ, 𝔑                 (fejerKernel T v)).re = (1 : ℂ).re at hre
  rw [hc] at hre
  simpa using hre

lemma fejerKernel_tail_le {T : ℝ} (hT : 0 < T) {x : ℝ} (hx : 0 < x) :
    ∫ v in Set.Ici x, fejerKernel T v ≤ 2 / (Real.pi * T * x) := by
  rw [ċ                                         ]
  have hint_rpow : IntegrableOn (fun v : ℝ ↦ (2 / (Real.pi * T)) * v ^ (-2 : ℝ)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx).const_mul (2 / (Real.pi * T))
  have hle : ∫ v in Set.Ioi x, fejerKernel T v ≤
      ∫ v in Set.Ioi x, (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
    apply 𝓵                                 (integrable_fejerKernel hT).integrableOn hint_rpow
      measurableSet_Ioi
    intro v hv
    have hvpos : 0 < v := hx.trans hv
    calc fejerKernel T v
        ≤ 2 / (Real.pi * T * v ^ 2) := fejerKernel_le_inv_sq hT hvpos.ne'
      _ = (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hvpos.le,
            𝕹                ]
          ring
  refine hle.trans (le_of_eq ?_)
  rw [𝒯                               , integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx]
  have hx1 : x ^ ((-2 : ℝ) + 1) = x⁻¹ := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  rw [hx1]
  field_simp
  ring

/- Part 4B: Mellin differentiation & Laplace transform in `u` -/

noncomputable def g_u (u : ℝ) : ℝ :=
  u * J_sum ⌊𝒠        u⌋₊ * 𝒠        (-u / 2)

lemma measurable_g_u : Measurable g_u := by
  unfold g_u
  have hJ : Measurable (fun u : ℝ ↦ J_sum ⌊𝒠        u⌋₊) :=
    (Measurable.of_discrete (f := J_sum)).comp
      (𝓗.comp                    𝓻.measurable                  )
  exact (measurable_id.mul hJ).mul
    (𝓻.measurable.comp                   (measurable_id.neg.div_const 2))

lemma measurable_J_sum_floor : Measurable (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ)) :=
  𝒤.measurable.comp                        
    ((Measurable.of_discrete (f := J_sum)).comp 𝓗                   )

lemma integrableOn_mellin_log_J
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) := by
  let δ : ℝ := (s.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ' : ℝ := s.re - δ
  have hσ' : 1 / 2 < σ' := by dsimp [σ', δ]; linarith
  obtain ⟨B, hBpos, hB⟩ := exists_bound_log_pow_mul_rpow_neg 1 hδ
  have hint' := (hℓ_int (σ' : ℂ) (by simpa using hσ')).norm.const_mul B
  refine hint'.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ))
        (volume.restrict (Set.Ioi 1)) :=
      ((𝒤.measurable.comp                         𝓉                  ).mul
        measurable_J_sum_floor).aestronglyMeasurable
    exact hm1.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog_nn : 0 ≤ 𝒜        t := 𝒧               ht.le
    have hnorm_s : ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
      rw [𝒥                                   ht0]; simp
    have hnorm_σ' : ‖(t : ℂ) ^ (-((σ' : ℂ) + 1))‖ = t ^ (-(σ' + 1)) := by
      rw [𝒥                                   ht0]; simp
    have hlogB : 𝒜        t * t ^ (-δ) ≤ B := by
      simpa [pow_one] using hB t ht.le
    rw [norm_mul, norm_mul, norm_mul, 𝒡                , 𝒢                   hlog_nn,
      hnorm_s, hnorm_σ']
    have hrpow : t ^ (-(s.re + 1)) = t ^ (-δ) * t ^ (-(σ' + 1)) := by
      rw [← 𝓰             ht0]
      congr 1; dsimp [σ']; ring
    rw [hrpow]
    have : 𝒜        t * ‖(J_sum ⌊t⌋₊ : ℂ)‖ * (t ^ (-δ) * t ^ (-(σ' + 1))) =
        (𝒜        t * t ^ (-δ)) * (‖(J_sum ⌊t⌋₊ : ℂ)‖ * t ^ (-(σ' + 1))) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hlogB (by positivity)

lemma deriv_ℓ_eq
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → 𝒞           (ℓ s) = L₄ s)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    deriv ℓ s = deriv L₄ s / L₄ s := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} :=
    isOpen_lt continuous_const 𝓬                    
  have hnhds : {z : ℂ | 1 / 2 < z.re} ∈ 𝓝 s := hopen.mem_nhds hs
  have hdℓ : HasDerivAt ℓ (deriv ℓ s) s := (hℓ_diff.differentiableAt hnhds).hasDerivAt
  have hdexp : HasDerivAt (fun z ↦ 𝒞           (ℓ z)) (𝒞           (ℓ s) * deriv ℓ s) s :=
    (𝕊                      (ℓ s)).comp s hdℓ
  have heq : (fun z ↦ 𝒞           (ℓ z)) =ᶠ[𝓝 s] L₄ := by
    filter_upwards [hnhds] with z hz
    exact hℓ_exp z hz
  have hdL : HasDerivAt (fun z ↦ 𝒞           (ℓ z)) (deriv L₄ s) s :=
    (differentiable_L₄ s).hasDerivAt.congr_of_eventuallyEq heq
  have huniq : 𝒞           (ℓ s) * deriv ℓ s = deriv L₄ s := hdexp.unique hdL
  rw [hℓ_exp s hs] at huniq
  exact eq_div_of_mul_eq (hzf s hs) (by rw [mul_comm]; exact huniq)

lemma phi_eq_mellin_log
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → 𝒞           (ℓ s) = L₄ s)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    (hℓ_eq : ∀ s : ℂ, 1 / 2 < s.re →
      ℓ s / s = ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    -(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2 =
      ∫ t : ℝ in Set.Ioi (1 : ℝ), (𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} :=
    isOpen_lt continuous_const 𝓬                    
  have hnhds : {z : ℂ | 1 / 2 < z.re} ∈ 𝓝 s := hopen.mem_nhds hs
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  -- Derivative of LHS `z ↦ ℓ z / z` at `s`
  have hd_lhs : HasDerivAt (fun z ↦ ℓ z / z) ((deriv ℓ s) / s - ℓ s / s ^ 2) s := by
    have hdℓ := (hℓ_diff.differentiableAt hnhds).hasDerivAt
    have hdiv := hdℓ.fun_div (hasDerivAt_id s) hs0
    simp only [id_eq] at hdiv
    have heq : (deriv ℓ s * s - ℓ s * 1) / s ^ 2 = deriv ℓ s / s - ℓ s / s ^ 2 := by
      field_simp
    rwa [heq] at hdiv
  -- Derivative of RHS `z ↦ ∫ t in Ioi 1, J_sum ⌊t⌋₊ * t ^ (-(z + 1))` at `s`
  let r : ℝ := (s.re - 1 / 2) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let σ₀ : ℝ := s.re - r
  have hσ₀ : 1 / 2 < σ₀ := by dsimp [σ₀, r]; linarith
  have hd_rhs :
      HasDerivAt
        (fun z : ℂ ↦ ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
        (∫ t : ℝ in Set.Ioi (1 : ℝ), -((𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))) s := by
    have hball_mem : Metric.ball s r ∈ 𝓝 s := Metric.ball_mem_nhds s hr
    have hF_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable
        (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) (volume.restrict (Set.Ioi 1)) :=
      𝒶                           fun z ↦
        measurable_J_sum_floor.aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(z + 1)))
    have hF_int : IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) :=
      hℓ_int s hs
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ -((𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))))
        (volume.restrict (Set.Ioi 1)) :=
      (((𝒤.measurable.comp                         𝓉                  ).mul
        measurable_J_sum_floor).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))).neg
    have hbound_int : IntegrableOn
        (fun t : ℝ ↦ ‖(𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ₀ : ℂ) + 1))‖)
        (Set.Ioi 1) := (integrableOn_mellin_log_J hℓ_int (by simpa using hσ₀)).norm
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s r,
        ‖-((𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))‖ ≤
          ‖(𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ₀ : ℂ) + 1))‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hre_ge : σ₀ ≤ z.re := by
        have hdist : |z.re - s.re| < r :=
          lt_of_le_of_lt (𝓐                      (z - s)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
        dsimp [σ₀]; linarith [(abs_lt.mp hdist).1]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
        𝒥                                   ht0, 𝒥                                   ht0]
      simp only [𝖁             , 𝖃             , 𝕾             , 𝓖                ]
      exact mul_le_mul_of_nonneg_left
        (𝒴                                ht.le (by linarith)) (by positivity)
    have hdiff : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s r,
        HasDerivAt (fun w : ℂ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)))
          (-((𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have ht0 : 0 < t := zero_lt_one.trans ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (-(w + 1)))
          ((t : ℂ) ^ (-(z + 1)) * 𝒱           (t : ℂ) * (-1)) z := by
        have h1 : HasDerivAt (fun w : ℂ ↦ -(w + 1)) (-1 : ℂ) z := by
          simpa using ((hasDerivAt_id z).fun_add (hasDerivAt_const z (1 : ℂ))).fun_neg
        exact h1.const_cpow (Or.inl ht_ne)
      have hmul := hpow.const_mul (J_sum ⌊t⌋₊ : ℂ)
      have heq : (J_sum ⌊t⌋₊ : ℂ) * ((t : ℂ) ^ (-(z + 1)) * 𝒱           (t : ℂ) * (-1)) =
          -((𝒜        t : ℂ) * (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
        rw [← 𝓋                  ht0.le]
        ring
      rwa [heq] at hmul
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) hball_mem hF_meas hF_int
      hF'_meas hbound hbound_int hdiff).2
  have heq_nhds : (fun z : ℂ ↦ ℓ z / z) =ᶠ[𝓝 s]
      fun z : ℂ ↦ ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
    filter_upwards [hnhds] with z hz
    exact hℓ_eq z hz
  have huniq := (hd_lhs.congr_of_eventuallyEq heq_nhds.symm).unique hd_rhs
  rw [Ĉ                         , deriv_ℓ_eq hzf ℓ hℓ_diff hℓ_exp hs] at huniq
  have hneg := congr_arg Neg.neg huniq
  simpa [sub_eq_add_neg, neg_add, neg_neg, add_comm, neg_div] using hneg

lemma real_exp_image_Ioi_zero : 𝒠        '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
  ext t
  simp only [𝖖            , 𝕀          ]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.one_lt_exp_iff.mpr hu
  · intro ht
    exact ⟨𝒜        t, 𝓷            ht, 𝕙            (zero_lt_one.trans ht)⟩

lemma integrableOn_g_u_exp
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    IntegrableOn
      (fun u : ℝ ↦ (g_u u : ℂ) * 𝒞           (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))
      (Set.Ioi 0) := by
  let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 / 2 < s.re := by simp [s]; linarith
  have hint_t := integrableOn_mellin_log_J hℓ_int hs
  rw [← real_exp_image_Ioi_zero] at hint_t
  rw [Č                                                                measurableSet_Ioi
    (fun u _ ↦ (𝕨                   u).hasDerivWithinAt) 𝕱.injOn                 ] at hint_t
  refine hint_t.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos (𝒲            u), 𝔲                , 𝓩           ]
  have hexp_cpow : ((𝒠        u : ℝ) : ℂ) ^ (-(s + 1)) = 𝒞           (-(s + 1) * (u : ℂ)) := by
    rw [𝓯                           (Complex.ofReal_ne_zero.mpr (𝒲            u).ne'),
      ← 𝓋                  (𝒲            u).le, 𝓩           ]
    ring_nf
  rw [hexp_cpow]
  dsimp [g_u, s]
  push_cast
  have hcomb : 𝒞           (u : ℂ) * 𝒞           (-(1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I + 1) * (u : ℂ)) =
      𝒞           (-(u : ℂ) / 2) * 𝒞           (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) := by
    rw [← 𝒾              , ← 𝒾              ]
    congr 1
    ring
  linear_combination (u : ℂ) * (J_sum ⌊𝒠        u⌋₊ : ℂ) * hcomb

lemma phi_eq_laplace_g_u
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → 𝒞           (ℓ s) = L₄ s)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    (hℓ_eq : ∀ s : ℂ, 1 / 2 < s.re →
      ℓ s / s = ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I;
    -(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2 =
      ∫ u in Set.Ioi 0, (g_u u : ℂ) * 𝒞           (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) := by
  intro s
  have hs : 1 / 2 < s.re := by simp [s]; linarith
  rw [phi_eq_mellin_log hzf ℓ hℓ_diff hℓ_exp hℓ_int hℓ_eq hs, ← real_exp_image_Ioi_zero,
    𝔂                                                       measurableSet_Ioi
      (fun u _ ↦ (𝕨                   u).hasDerivWithinAt) 𝕱.injOn                 ]
  refine 𝒨                                   measurableSet_Ioi fun u _ ↦ ?_
  rw [abs_of_pos (𝒲            u), 𝔲                , 𝓩           ]
  have hexp_cpow : ((𝒠        u : ℝ) : ℂ) ^ (-(s + 1)) = 𝒞           (-(s + 1) * (u : ℂ)) := by
    rw [𝓯                           (Complex.ofReal_ne_zero.mpr (𝒲            u).ne'),
      ← 𝓋                  (𝒲            u).le, 𝓩           ]
    ring_nf
  rw [hexp_cpow]
  dsimp [g_u, s]
  push_cast
  have hcomb : 𝒞           (u : ℂ) * 𝒞           (-(1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I + 1) * (u : ℂ)) =
      𝒞           (-(u : ℂ) / 2) * 𝒞           (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) := by
    rw [← 𝒾              , ← 𝒾              ]
    congr 1
    ring
  linear_combination (u : ℂ) * (J_sum ⌊𝒠        u⌋₊ : ℂ) * hcomb

/- Part 4C: Fubini identity and uniform time-side lower bound -/

lemma fubini_fejer_phi
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → 𝒞           (ℓ s) = L₄ s)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    (hℓ_eq : ∀ s : ℂ, 1 / 2 < s.re →
      ℓ s / s = ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T,
        (let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I;
        ((1 - |t| / T : ℝ) : ℂ) * (-(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2) *
          𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) =
      ∫ u in Set.Ioi 0,
        (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ) := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  -- Replace Φ(s) with Laplace integral of g_u
  have hsub :
      ∫ t in Set.Ioc (-T) T,
        (let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I;
        ((1 - |t| / T : ℝ) : ℂ) * (-(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2) *
          𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) =
      ∫ t in Set.Ioc (-T) T, ∫ u in Set.Ioi 0,
        ((1 - |t| / T : ℝ) : ℂ) * (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) *
          𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
    refine 𝒨                                   measurableSet_Ioc fun t _ ↦ ?_
    dsimp only
    rw [phi_eq_laplace_g_u hzf ℓ hℓ_diff hℓ_exp hℓ_int hℓ_eq hε t]
    rw [← 𝒯                               , ← 𝔥                               ]
    refine 𝒨                                   measurableSet_Ioi fun u _ ↦ ?_
    have hexp : 𝒞           (-((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) *
        𝒞           ((t : ℂ) * (x : ℂ) * Complex.I) =
        (𝒠        (-ε * u) : ℂ) * 𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
      rw [show (𝒠        (-ε * u) : ℂ) = 𝒞           (-(ε : ℂ) * (u : ℂ)) by
        rw [𝕟                 ]; congr 1; push_cast; ring]
      rw [← 𝒾              , ← 𝒾              ]
      congr 1; push_cast; ring
    linear_combination ((1 - |t| / T : ℝ) : ℂ) * (g_u u : ℂ) * hexp
  rw [hsub]
  -- Check joint integrability on Ioc (-T) T ×ˢ Ioi 0
  have hint_u : IntegrableOn (fun u : ℝ ↦ |g_u u| * 𝒠        (-ε * u)) (Set.Ioi (0 : ℝ)) := by
    have h : IntegrableOn
        (fun u : ℝ ↦ ‖(g_u u : ℂ) * 𝒞           (-((ε : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (u : ℂ))‖)
        (Set.Ioi (0 : ℝ)) := (integrableOn_g_u_exp hℓ_int hε 0).norm
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [norm_mul, 𝒡                , 𝒳               , 𝕭               ]
    simp [mul_comm]
  have hint_t : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (-T) T) :=
    integrableOn_const (by simp)
  have hprod_bound : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (|g_u p.2| * 𝒠        (-ε * p.2)))
      ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Integrable.mul_prod hint_t hint_u
  have hjoint_meas : Measurable (fun p : ℝ × ℝ ↦
      ((1 - |p.1| / T : ℝ) : ℂ) * (g_u p.2 : ℂ) * (𝒠        (-ε * p.2) : ℂ) *
        𝒞           ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ ((1 - |p.1| / T : ℝ) : ℂ)) :=
      𝒤.measurable.comp                        
        (measurable_const.sub ((continuous_abs.measurable.comp measurable_fst).div_const T))
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ (g_u p.2 : ℂ)) :=
      𝒤.measurable.comp                         (measurable_g_u.comp measurable_snd)
    have hm3 : Measurable (fun p : ℝ × ℝ ↦ (𝒠        (-ε * p.2) : ℂ)) :=
      𝒤.measurable.comp                        
        (𝓻.measurable.comp                   (measurable_const.mul measurable_snd))
    have hm4 : Measurable (fun p : ℝ × ℝ ↦ 𝒞           ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)) := by
      have : Measurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I) :=
        ((𝒤.measurable.comp                         measurable_fst).mul
          (𝒤.measurable.comp                         (measurable_const.sub measurable_snd))).mul
          measurable_const
      exact 𝔚.measurable.comp                      this
    exact ((hm1.mul hm2).mul hm3).mul hm4
  have hjoint_int : Integrable (𝔖                fun t u : ℝ ↦
      ((1 - |t| / T : ℝ) : ℂ) * (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) *
        𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I))
      ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine hprod_bound.mono' hjoint_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
        p.1 ∈ Set.Ioc (-T) T :=
      𝓿.ae                                                (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    dsimp [𝔖               ]
    have habs_t : |p.1| ≤ T := abs_le.mpr ⟨hp.1.le, hp.2⟩
    have htent_le : |1 - |p.1| / T| ≤ 1 := by
      have h1 : 0 ≤ |p.1| / T := by positivity
      have h2 : |p.1| / T ≤ 1 := (div_le_one hT).mpr habs_t
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hexp_norm : ‖𝒞           ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I =
        ((p.1 * (x - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝒼                            ]
    rw [norm_mul, norm_mul, norm_mul, hexp_norm, mul_one, 𝒡                , 𝒡                ,
      𝒡                , 𝒳               , 𝒳               ,
      𝒢                   (𝒲            _).le, one_mul, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) htent_le
  rw [𝔛                                    hjoint_int, ← 𝒯                               ]
  refine 𝒨                                   measurableSet_Ioi fun u _ ↦ ?_
  have hpull :
      ∫ t in Set.Ioc (-T) T,
        ((1 - |t| / T : ℝ) : ℂ) * (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) *
          𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) =
      (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) *
        ∫ t in (-T)..T,
          ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← 𝒯                               ]
    refine 𝒨                                   measurableSet_Ioc fun t _ ↦ ?_
    ring
  rw [hpull]
  have hfe := integral_tent_exp_eq_fejerKernel hT (x - u)
  linear_combination (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * hfe

lemma time_side_lower_bound
    {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in 𝒸           , -C * (𝒣         n / 𝒜        n) ≤ ε_sign * J_sum n)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    {T : ℝ} (hT : 0 < T) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ ε : ℝ, 0 < ε →
      -(C + 1 / 5) ≤
        ε_sign * (∫ u in Set.Ioi 0,
          (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)).re := by
  obtain ⟨N₀, hN₀⟩ := 𝓾.mp                       hbound
  let u₀ : ℝ := max (𝒜        ((N₀ : ℝ) + 2)) (max 3 (10 * C + 2))
  have hu₀_ge3 : 3 ≤ u₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu₀_pos : 0 < u₀ := by linarith
  -- For u ≥ u₀, ε_sign * g_u u ≥ -(C + 1/10)
  have htail_ge : ∀ u : ℝ, u₀ ≤ u → -(C + 1 / 10) ≤ ε_sign * g_u u := by
    intro u hu
    have hu3 : 3 ≤ u := hu₀_ge3.trans hu
    have huC : 10 * C + 2 ≤ u := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hu
    have huN : 𝒜        ((N₀ : ℝ) + 2) ≤ u := (le_max_left _ _).trans hu
    have hexp_geN : (N₀ : ℝ) + 2 ≤ 𝒠        u := by
      have h1 := 𝓽.mpr               huN
      rwa [𝕙            (by positivity : (0 : ℝ) < (N₀ : ℝ) + 2)] at h1
    let n : ℕ := ⌊𝒠        u⌋₊
    have hn_ge : N₀ ≤ n := by
      have h1 : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by
        have hlt := 𝔉                    (𝒠        u)
        linarith
      exact_mod_cast (show (N₀ : ℝ) ≤ (n : ℝ) by linarith)
    have hn_le : (n : ℝ) ≤ 𝒠        u := 𝓜            (𝒲            u).le
    have hn_gt_sub : 𝒠        u - 1 < (n : ℝ) := by
      have hlt := 𝔉                    (𝒠        u)
      linarith
    have hexp_sub : 𝒠        (u - 1) ≤ 𝒠        u - 1 := by
      have he1 : 𝒠        1 ≤ 3 := by linarith [𝕰                 ]
      have h2 : 𝒠        (u - 1) ≥ 2 := by
        have h1 : (u - 1) + 1 ≤ 𝒠        (u - 1) := 𝕩                   (u - 1)
        linarith
      have h3 : 2 * 𝒠        (u - 1) ≤ 𝒠        u := by
        rw [show 𝒠        u = 𝒠        1 * 𝒠        (u - 1) by
          rw [← 𝔵           ]; congr 1; ring]
        have he2 : (2 : ℝ) ≤ 𝒠        1 := by linarith [𝕩                   (1 : ℝ)]
        nlinarith [𝒲            (u - 1)]
      linarith
    have hn_ge_exp : 𝒠        (u - 1) ≤ (n : ℝ) := hexp_sub.trans hn_gt_sub.le
    have hlog_ge : u - 1 ≤ 𝒜        (n : ℝ) := by
      have h1 := 𝒺               (𝒲            (u - 1)) hn_ge_exp
      rwa [𝓩           ] at h1
    have hlog_pos : 0 < 𝒜        (n : ℝ) := by linarith
    have hsqrt_le : 𝒣         (n : ℝ) ≤ 𝒠        (u / 2) := by
      rw [← 𝕘            (𝒲            (u / 2)).le]
      apply 𝔄                
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by ring]
      exact hn_le
    have hJ : -C * (𝒣         n / 𝒜        n) ≤ ε_sign * J_sum n := hN₀ n hn_ge
    have hg_eq : ε_sign * g_u u = u * 𝒠        (-u / 2) * (ε_sign * J_sum n) := by
      dsimp [g_u, n]; ring
    rw [hg_eq]
    have hmul := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ u * 𝒠        (-u / 2))
    have hprod_le : u * 𝒠        (-u / 2) * (𝒣         n / 𝒜        n) ≤ 1 + 1 / (10 * C) := by
      have h1 : 𝒠        (-u / 2) * 𝒣         n ≤ 1 := by
        calc 𝒠        (-u / 2) * 𝒣         n
            ≤ 𝒠        (-u / 2) * 𝒠        (u / 2) :=
              mul_le_mul_of_nonneg_left hsqrt_le (𝒲            _).le
          _ = 1 := by rw [← 𝔵           , show -u / 2 + u / 2 = 0 by ring, Real.exp_zero]
      have h2 : u / 𝒜        n ≤ u / (u - 1) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hlog_ge
      have h3 : u / (u - 1) ≤ 1 + 1 / (10 * C) := by
        rw [div_le_iff₀ (by linarith : 0 < u - 1)]
        have : (1 + 1 / (10 * C)) * (u - 1) = u - 1 + (u - 1) / (10 * C) := by ring
        rw [this]
        have : 1 ≤ (u - 1) / (10 * C) := (one_le_div (by positivity)).mpr (by linarith)
        linarith
      calc u * 𝒠        (-u / 2) * (𝒣         n / 𝒜        n)
          = (u / 𝒜        n) * (𝒠        (-u / 2) * 𝒣         n) := by ring
        _ ≤ (u / 𝒜        n) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = u / 𝒜        n := mul_one _
        _ ≤ 1 + 1 / (10 * C) := h2.trans h3
    calc -(C + 1 / 10)
        = -C * (1 + 1 / (10 * C)) := by field_simp
      _ ≤ -C * (u * 𝒠        (-u / 2) * (𝒣         n / 𝒜        n)) := by nlinarith
      _ = u * 𝒠        (-u / 2) * (-C * (𝒣         n / 𝒜        n)) := by ring
      _ ≤ u * 𝒠        (-u / 2) * (ε_sign * J_sum n) := hmul
  -- On (0, u₀), |g_u u| ≤ M₀
  let M₀ : ℝ := u₀ * 𝒠        u₀
  have hM₀_pos : 0 < M₀ := by positivity
  have hhead_le : ∀ u : ℝ, u ∈ Set.Ioc 0 u₀ → |g_u u| ≤ M₀ := by
    intro u hu
    dsimp [g_u]
    rw [abs_mul, abs_mul, abs_of_pos hu.1, abs_of_pos (𝒲            _)]
    have h1 : |J_sum ⌊𝒠        u⌋₊| ≤ 𝒠        u :=
      (abs_J_sum_le _).trans (𝓜            (𝒲            u).le)
    have h2 : 𝒠        u ≤ 𝒠        u₀ := 𝓽.mpr               hu.2
    have h3 : 𝒠        (-u / 2) ≤ 1 := 𝓥.mpr                   (by linarith [hu.1])
    calc u * |J_sum ⌊𝒠        u⌋₊| * 𝒠        (-u / 2)
        ≤ u₀ * 𝒠        u₀ * 1 := by
          apply mul_le_mul _ h3 (𝒲            _).le (by positivity)
          exact mul_le_mul hu.2 (h1.trans h2) (abs_nonneg _) hu₀_pos.le
      _ = M₀ := mul_one _
  -- Choose X₀ large enough that head error ≤ 1/10
  let X₀ : ℝ := u₀ + 𝒣         (20 * u₀ * M₀ / (Real.pi * T)) + 1
  refine ⟨X₀, fun x hx ε hε_pos ↦ ?_⟩
  -- Real part equals real integral
  have hint_c : IntegrableOn
      (fun u : ℝ ↦ (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ))
      (Set.Ioi 0) := by
    have hbase := (integrableOn_g_u_exp hℓ_int hε_pos 0).norm.const_mul (T / (2 * Real.pi))
    refine hbase.mono' ?_ ?_
    · exact (((𝒤.measurable.comp                         measurable_g_u).mul
        (𝒤.measurable.comp                        
          (𝓻.measurable.comp                   (measurable_const.mul measurable_id)))).mul
        (𝒤.measurable.comp                        
          ((measurable_fejerKernel T).comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      simp only [norm_mul, 𝒡                , 𝒳               ,
        abs_of_pos (𝒲            _), abs_of_nonneg (fejerKernel_nonneg hT _), 𝕭               ,
        𝓢                  , zero_mul, add_zero, neg_mul, 𝖁             , 𝔣             ,
        𝓖                , 𝓮                , mul_zero, sub_zero]
      have hfk := fejerKernel_le_const hT (x - u)
      calc |g_u u| * 𝒠        (-(ε * u)) * fejerKernel T (x - u)
          ≤ |g_u u| * 𝒠        (-(ε * u)) * (T / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hfk (by positivity)
        _ = T / (2 * Real.pi) * (|g_u u| * 𝒠        (-(ε * u))) := by ring
  have hint_r : IntegrableOn
      (fun u : ℝ ↦ g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u)) (Set.Ioi 0) := by
    have hre : IntegrableOn
        (fun u : ℝ ↦ 𝔔             ((g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)))
        (Set.Ioi 0) := 𝔔.integrable_comp             hint_c
    refine hre.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [𝕝                  , 𝔣             , 𝓖                , 𝓮                ,
      mul_zero, sub_zero]
  have hre_eq :
      (∫ u in Set.Ioi 0, (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)).re =
        ∫ u in Set.Ioi 0, g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u) := by
    have h := (𝔔.integral_comp_comm             hint_c).symm
    refine h.trans (𝒨                                   measurableSet_Ioi fun u _ ↦ ?_)
    simp only [𝕝                  , 𝔣             , 𝓖                , 𝓮                ,
      mul_zero, sub_zero]
  rw [hre_eq, ← 𝒯                               ]
  -- Split Ioi 0 = Ioc 0 u₀ ∪ Ioi u₀
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 u₀ ∪ Set.Ioi u₀ :=
    (Set.Ioc_union_Ioi_eq_Ioi hu₀_pos.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) u₀) (Set.Ioi u₀) := Set.Ioc_disjoint_Ioi_same
  have hint_s : IntegrableOn (fun u : ℝ ↦ ε_sign * (g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u)))
      (Set.Ioi 0) := hint_r.const_mul ε_sign
  rw [hunion, 𝓂                               hdisj measurableSet_Ioi
    (hint_s.mono_set (𝕚                      ))
    (hint_s.mono_set (𝔕                  hu₀_pos.le))]
  -- Bound head integral ≥ -1/10
  have hhead_bound : -(1 / 10 : ℝ) ≤
      ∫ u in Set.Ioc 0 u₀, ε_sign * (g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u)) := by
    have hxu : 𝒣         (20 * u₀ * M₀ / (Real.pi * T)) + 1 ≤ x - u₀ := by dsimp [X₀] at hx; linarith
    have hxu_pos : 0 < x - u₀ := by linarith [𝓀                (20 * u₀ * M₀ / (Real.pi * T))]
    have hfk_bd : ∀ u ∈ Set.Ioc 0 u₀, fejerKernel T (x - u) ≤ 2 / (Real.pi * T * (x - u₀) ^ 2) := by
      intro u hu
      have hge : x - u₀ ≤ x - u := by linarith [hu.2]
      have hpos : 0 < x - u := hxu_pos.trans_le hge
      calc fejerKernel T (x - u)
          ≤ 2 / (Real.pi * T * (x - u) ^ 2) := fejerKernel_le_inv_sq hT hpos.ne'
        _ ≤ 2 / (Real.pi * T * (x - u₀) ^ 2) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxu_pos.le hge 2) (by positivity)
    have hpt : ∀ u ∈ Set.Ioc 0 u₀,
        -(M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2))) ≤
          ε_sign * (g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u)) := by
      intro u hu
      have hε1 : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
      have habs : |ε_sign * (g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u))| ≤
          M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2)) := by
        rw [abs_mul, hε1, one_mul, abs_mul, abs_mul, abs_of_pos (𝒲            _),
          abs_of_nonneg (fejerKernel_nonneg hT _)]
        have hexp1 : 𝒠        (-ε * u) ≤ 1 := 𝓥.mpr                   (by nlinarith [hu.1])
        calc |g_u u| * 𝒠        (-ε * u) * fejerKernel T (x - u)
            ≤ M₀ * 1 * (2 / (Real.pi * T * (x - u₀) ^ 2)) := by
              apply mul_le_mul _ (hfk_bd u hu) (fejerKernel_nonneg hT _) (by positivity)
              exact mul_le_mul (hhead_le u hu) hexp1 (𝒲            _).le hM₀_pos.le
          _ = M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2)) := by ring
      linarith [(abs_le.mp habs).1]
    have hmono := 𝓵                                
      (integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) u₀) ≠ ⊤))
      (hint_s.mono_set 𝕚                      ) measurableSet_Ioc hpt
    rw [ā                              , Real.volume_real_Ioc_of_le hu₀_pos.le, sub_zero,
      smul_eq_mul] at hmono
    have hsq : 20 * u₀ * M₀ / (Real.pi * T) ≤ (x - u₀) ^ 2 := by
      have h1 : 𝒣         (20 * u₀ * M₀ / (Real.pi * T)) ≤ x - u₀ := by linarith
      calc 20 * u₀ * M₀ / (Real.pi * T)
          = (𝒣         (20 * u₀ * M₀ / (Real.pi * T))) ^ 2 :=
            (𝔟            (by positivity)).symm
        _ ≤ (x - u₀) ^ 2 := pow_le_pow_left₀ (𝓀                _) h1 2
    have hsmall : u₀ * (M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2))) ≤ 1 / 10 := by
      have : u₀ * (M₀ * (2 / (Real.pi * T * (x - u₀) ^ 2))) =
          (2 * u₀ * M₀) / (Real.pi * T * (x - u₀) ^ 2) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi * T)
      rw [mul_div_cancel₀ _ (by positivity : Real.pi * T ≠ 0)] at hmul
      linarith
    linarith
  -- Bound tail integral ≥ -(C + 1/10)
  have htail_bound : -(C + 1 / 10) ≤
      ∫ u in Set.Ioi u₀, ε_sign * (g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u)) := by
    have hshift : Integrable (fun u : ℝ ↦ fejerKernel T (x - u)) := by
      have h1 : Integrable (fun u : ℝ ↦ fejerKernel T (u - x)) :=
        (integrable_fejerKernel hT).comp_sub_right x
      refine h1.congr (𝒶                           fun u ↦ ?_)
      dsimp only
      rw [← fejerKernel_even T (u - x)]
      congr 1; ring
    have hfk_int : IntegrableOn (fun u : ℝ ↦ -(C + 1 / 10) * fejerKernel T (x - u)) (Set.Ioi u₀) :=
      (hshift.const_mul (-(C + 1 / 10))).integrableOn
    have hpt : ∀ u ∈ Set.Ioi u₀,
        -(C + 1 / 10) * fejerKernel T (x - u) ≤
          ε_sign * (g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u)) := by
      intro u hu
      have hu_gt : u₀ < u := hu
      have hg := htail_ge u hu_gt.le
      have hexp_pos : 0 < 𝒠        (-ε * u) := 𝒲            _
      have hexp_le1 : 𝒠        (-ε * u) ≤ 1 := 𝓥.mpr                   (by nlinarith)
      have hprod : -(C + 1 / 10) ≤ (ε_sign * g_u u) * 𝒠        (-ε * u) := by
        calc -(C + 1 / 10)
            ≤ -(C + 1 / 10) * 𝒠        (-ε * u) := by nlinarith
          _ ≤ (ε_sign * g_u u) * 𝒠        (-ε * u) :=
              mul_le_mul_of_nonneg_right hg hexp_pos.le
      calc -(C + 1 / 10) * fejerKernel T (x - u)
          ≤ ((ε_sign * g_u u) * 𝒠        (-ε * u)) * fejerKernel T (x - u) :=
            mul_le_mul_of_nonneg_right hprod (fejerKernel_nonneg hT _)
        _ = ε_sign * (g_u u * 𝒠        (-ε * u) * fejerKernel T (x - u)) := by ring
    have hmono := 𝓵                                 hfk_int
      (hint_s.mono_set (𝔕                  hu₀_pos.le)) measurableSet_Ioi hpt
    rw [𝒯                               ] at hmono
    have hfk_le1 : ∫ u in Set.Ioi u₀, fejerKernel T (x - u) ≤ 1 := by
      have hle_all : ∫ u in Set.Ioi u₀, fejerKernel T (x - u) ≤
          ∫ u : ℝ, fejerKernel T (x - u) :=
        Ā                                     hshift
          (𝒶                           fun u ↦ fejerKernel_nonneg hT _)
      have heq_one : ∫ u : ℝ, fejerKernel T (x - u) = 1 := by
        have h1 : ∫ u : ℝ, fejerKernel T (x - u) = ∫ u : ℝ, fejerKernel T (u - x) := by
          congr 1; ext u; rw [← fejerKernel_even T (u - x)]; congr 1; ring
        rw [h1, Ć                                        (fejerKernel T) x,
          integral_fejerKernel_eq_one hT]
      exact hle_all.trans_eq heq_one
    nlinarith
  linarith

/- Part 4D: Local factorization of `L₄` and `ℓ` on `ball (1/2) (T + 1)` -/

lemma analyticOrderAt_L₄_ne_top (z : ℂ) : analyticOrderAt L₄ z ≠ ⊤ := by
  intro htop
  have h0 := (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (𝓅            z) (analyticOrderAt_eq_top.mp htop)
  exact L₄_real_ne_zero zero_lt_one (by simpa using h0 (𝓅            (1 : ℂ)))

lemma hasDerivAt_conj_comp_conj {g : ℂ → ℂ} {w g' : ℂ} (hg : HasDerivAt g g' (conj w)) :
    HasDerivAt (fun z : ℂ ↦ conj (g (conj z))) (conj g') w := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hconj_nhds : 𝒪              (fun h : ℂ ↦ conj h) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : 𝒪              (fun h : ℂ ↦ conj h) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa using (𝓼.tendsto                       (0 : ℂ))
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
  have hcomp := (𝓼.tendsto                       g').comp (hg.comp hconj_nhds)
  refine hcomp.congr fun h ↦ ?_
  simp only [𝕔                  , smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    𝔒                ]

lemma analyticAt_conj_comp_conj {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun w : ℂ ↦ conj (g (conj w))) (conj z₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ conj (g (conj w))) (Metric.ball (conj z₀) r) := by
    intro w hw
    have hcw : conj w ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have heq : conj w - z₀ = conj (w - conj z₀) := by simp [map_sub]
      rw [heq, ě                ]
      exact hw
    have hd : DifferentiableAt ℂ g (conj w) := (hball hcw).differentiableAt
    exact (hasDerivAt_conj_comp_conj hd.hasDerivAt).differentiableAt.differentiableWithinAt
  exact (hdiff.analyticOnNhd Metric.isOpen_ball) (conj z₀) (Metric.mem_ball_self hr)

lemma analyticOrderAt_L₄_conj (z : ℂ) : analyticOrderAt L₄ (conj z) = analyticOrderAt L₄ z := by
  have hne : analyticOrderAt L₄ z ≠ ⊤ := analyticOrderAt_L₄_ne_top z
  set m : ℕ := (analyticOrderAt L₄ z).toNat
  have hm : analyticOrderAt L₄ z = (m : ℕ∞) := (ENat.natCast_toNat hne).symm
  have hL_an : AnalyticAt ℂ L₄ z :=
    (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ) z (𝓅            z)
  obtain ⟨g, hg_an, hgz, hfeq⟩ := (hL_an.analyticOrderAt_eq_natCast.mp hm)
  have hL_an_c : AnalyticAt ℂ L₄ (conj z) :=
    (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ) (conj z) (𝓅            _)
  rw [hm, hL_an_c.analyticOrderAt_eq_natCast]
  refine ⟨fun w ↦ conj (g (conj w)), analyticAt_conj_comp_conj hg_an, ?_, ?_⟩
  · simpa [𝔒                ] using hgz
  · have hcont : 𝒪              (fun w : ℂ ↦ conj w) (𝓝 (conj z)) (𝓝 z) := by
      simpa [𝔒                ] using 𝓼.tendsto                       (conj z)
    filter_upwards [hcont.eventually hfeq] with w hw
    have hLw : L₄ w = conj (L₄ (conj w)) := by
      rw [L₄_conj, 𝔒                ]
    rw [hLw, hw]
    simp [smul_eq_mul, map_mul, map_pow, map_sub]

lemma extract_L₄_zeros
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → 𝒞           (ℓ s) = L₄ s)
    {T : ℝ} (hT : 2 ≤ T) :
    ∃ (S_all : Finset ℂ) (ℓ_H : ℂ → ℂ) (c₀ : ℂ),
      (∀ ρ ∈ S_all, ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1) ∧ ρ.re ≤ 1 / 2 ∧ L₄ ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1), L₄ ρ = 0 → ρ ∈ S_all) ∧
      DifferentiableOn ℂ ℓ_H (Metric.ball (1 / 2 : ℂ) (T + 1)) ∧
      (∀ s ∈ Metric.ball (1 / 2 : ℂ) (T + 1), 1 / 2 < s.re →
        ℓ s = c₀ + ℓ_H s +
          ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * 𝒱           (s - ρ)) ∧
      (∀ s ∈ Metric.ball (1 / 2 : ℂ) (T + 1), 1 / 2 < s.re →
        deriv L₄ s / L₄ s = deriv ℓ_H s +
          ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) := by
  classical
  let U : Set ℂ := Metric.closedBall (1 / 2 : ℂ) (T + 1)
  let B : Set ℂ := Metric.ball (1 / 2 : ℂ) (T + 1)
  have hL_an : AnalyticOnNhd ℂ L₄ U :=
    (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ).mono (𝔊               _)
  have hL_mer : MeromorphicOn L₄ U := hL_an.meromorphicOn
  let D := MeromorphicOn.divisor L₄ U
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall (1 / 2 : ℂ) (T + 1))
  let S_all : Finset ℂ := hD_fin.toFinset
  have hD_eq_nat : ∀ ρ ∈ U, D ρ = ((analyticOrderAt L₄ ρ).toNat : ℤ) := by
    intro ρ hρ
    have h1 := MeromorphicOn.AnalyticOnNhd.divisor_apply hL_an hρ
    have hne : analyticOrderAt L₄ ρ ≠ ⊤ := analyticOrderAt_L₄_ne_top ρ
    have hm : analyticOrderAt L₄ ρ = ((analyticOrderAt L₄ ρ).toNat : ℕ∞) := (ENat.natCast_toNat hne).symm
    change D ρ = _
    dsimp [D]
    rw [h1, hm]
    simp
  have hS_mem : ∀ ρ ∈ S_all, ρ ∈ U ∧ ρ.re ≤ 1 / 2 ∧ L₄ ρ = 0 := by
    intro ρ hρ
    have hsupp : D ρ ≠ 0 := by simpa [S_all] using hρ
    have hρU : ρ ∈ U := by
      by_contra hnot
      exact hsupp (D.apply_eq_zero_of_notMem hnot)
    have hpos : (0 : ℕ) < (analyticOrderAt L₄ ρ).toNat := by
      rw [hD_eq_nat ρ hρU] at hsupp
      omega
    have hord_ne : analyticOrderAt L₄ ρ ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have hL0 : L₄ ρ = 0 := by
      by_contra hne0
      exact hord_ne ((hL_an ρ hρU).analyticOrderAt_eq_zero.mpr hne0)
    have hre : ρ.re ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      exact hzf ρ hgt hL0
    exact ⟨hρU, hre, hL0⟩
  have hS_complete : ∀ ρ ∈ U, L₄ ρ = 0 → ρ ∈ S_all := by
    intro ρ hρU hL0
    have hne : analyticOrderAt L₄ ρ ≠ ⊤ := analyticOrderAt_L₄_ne_top ρ
    have hord_ne : analyticOrderAt L₄ ρ ≠ 0 := by
      intro h0
      exact ((hL_an ρ hρU).analyticOrderAt_eq_zero.mp h0) hL0
    have hpos : (0 : ℕ) < (analyticOrderAt L₄ ρ).toNat := by
      have hm : ((analyticOrderAt L₄ ρ).toNat : ℕ∞) = analyticOrderAt L₄ ρ := ENat.natCast_toNat hne
      by_contra h0
      have h0' : (analyticOrderAt L₄ ρ).toNat = 0 := by omega
      rw [h0', Nat.cast_zero] at hm
      exact hord_ne hm.symm
    have hsupp : D ρ ≠ 0 := by
      rw [hD_eq_nat ρ hρU]
      exact_mod_cast hpos.ne'
    simpa [S_all] using hsupp
  -- Extract zeros via MeromorphicOn.extract_zeros_poles
  have hmer_ne_top : ∀ u : U, meromorphicOrderAt L₄ u ≠ ⊤ := fun u ↦ by
    rw [(hL_an u.1 u.2).meromorphicOrderAt_eq]
    intro htop
    have hne := analyticOrderAt_L₄_ne_top u.1
    rw [← ENat.natCast_toNat hne] at htop
    simp at htop
  obtain ⟨H, hH_an, hH_ne, hL_codisc⟩ :=
    MeromorphicOn.extract_zeros_poles hL_mer hmer_ne_top hD_fin
  -- Upgrade codiscrete equality to every point of open ball B
  let P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S_all, (z - ρ) ^ (analyticOrderAt L₄ ρ).toNat
  have hfinprod_eq : ∀ z : ℂ, (∏ᶠ u : ℂ, (fun w : ℂ ↦ w - u) ^ D u) z = P z := by
    intro z
    have hfin_fn : (𝕓                   fun u : ℂ ↦ (fun w : ℂ ↦ w - u) ^ D u) ⊆ (S_all : Set ℂ) := by
      intro u hu
      simp only [𝕅                      ] at hu
      have hDu : D u ≠ 0 := by
        intro h0; apply hu; ext w; simp [h0]
      simpa [S_all] using hDu
    have hsub : (𝕓                   fun u : ℂ ↦ (z - u) ^ D u) ⊆ (S_all : Set ℂ) := by
      intro u hu
      simp only [𝕅                      ] at hu
      have hDu : D u ≠ 0 := by intro h0; rw [h0, zpow_zero] at hu; exact hu rfl
      simpa [S_all] using hDu
    rw [finprod_apply (S_all.finite_toSet.subset hfin_fn)]
    change (∏ᶠ i : ℂ, (z - i) ^ D i) = P z
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    refine 𝕬                 rfl fun ρ hρ ↦ ?_
    rw [hD_eq_nat ρ (hS_mem ρ hρ).1, zpow_natCast]
  have hL_eq_B : ∀ z ∈ B, L₄ z = P z * H z := by
    intro z hzB
    have hzU : z ∈ U := Metric.ball_subset_closedBall hzB
    have hS_cod : {w : ℂ | L₄ w = P w * H w} ∈ Filter.codiscreteWithin U := by
      filter_upwards [hL_codisc] with w hw
      have hw' : L₄ w = (∏ᶠ u : ℂ, (fun x : ℂ ↦ x - u) ^ D u) w * H w := by
        simpa [D, Pi.smul_apply', smul_eq_mul] using hw
      rwa [hfinprod_eq w] at hw'
    have hmem_nhdsNE : {w : ℂ | L₄ w = P w * H w} ∈ 𝓝[≠] z := by
      have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hS_cod z hzU
      have hU_nhds : U ∈ 𝓝[≠] z :=
        nhdsWithin_le_nhds (𝕏                      (Metric.isOpen_ball.mem_nhds hzB)
          Metric.ball_subset_closedBall)
      filter_upwards [h1, hU_nhds] with w hw1 hwU
      rcases hw1 with h | h
      · exact h
      · exact absurd hwU h
    have hc1 : ContinuousAt L₄ z := differentiable_L₄.continuous.continuousAt
    have hc2 : ContinuousAt (fun w ↦ P w * H w) z := by
      have hPc : Continuous P := by dsimp [P]; fun_prop
      exact hPc.continuousAt.mul (hH_an z hzU).continuousAt
    have hneBot : (𝓝[≠] z).NeBot := inferInstance
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (𝖌                      hmem_nhdsNE fun w hw ↦ hw.symm))
  -- Holomorphic logarithm ℓ_H of H on open convex ball B
  have hH_diff_B : DifferentiableOn ℂ H B :=
    (hH_an.mono Metric.ball_subset_closedBall).differentiableOn
  have hH_ne_B : ∀ z ∈ B, H z ≠ 0 := fun z hz ↦ hH_ne ⟨z, Metric.ball_subset_closedBall hz⟩
  obtain ⟨ℓ_H, hℓH_diff, hℓH_exp⟩ := exists_holomorphic_log_on_convex Metric.isOpen_ball
    (convex_ball (1 / 2 : ℂ) (T + 1)) ⟨1 / 2, Metric.mem_ball_self (by linarith)⟩
    hH_diff_B hH_ne_B
  -- Compare ℓ and ℓ_H + ∑ m(ρ) log(s - ρ) on open convex W = B ∩ {1/2 < re}
  let W : Set ℂ := B ∩ {s : ℂ | 1 / 2 < s.re}
  have hWo : IsOpen W := Metric.isOpen_ball.inter (isOpen_lt continuous_const 𝓬                    )
  have hWc : Convex ℝ W := (convex_ball _ _).inter (convex_halfSpace_re_gt (1 / 2 : ℝ))
  let z₀ : ℂ := 3 / 4
  have hz₀W : z₀ ∈ W := by
    refine ⟨?_, by simp [z₀]; norm_num⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have : z₀ - (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by dsimp [z₀]; norm_num
    rw [this, 𝒡                , 𝒢                   (by norm_num)]
    linarith
  let logSum : ℂ → ℂ := fun s ↦
    ℓ_H s + ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * 𝒱           (s - ρ)
  have hlogSum_diff : DifferentiableOn ℂ logSum W := by
    refine (hℓH_diff.mono 𝕡                    ).add ?_
    refine DifferentiableOn.fun_sum fun ρ hρ ↦ ?_
    refine DifferentiableOn.const_mul ?_ _
    intro s hsW
    have hsre : (1 : ℝ) / 2 < s.re := hsW.2
    have hslit : s - ρ ∈ 𝓭                 := by
      left
      simp only [𝔢             ]
      linarith [(hS_mem ρ hρ).2.1]
    exact (DifferentiableAt.clog ((differentiableAt_id).sub (differentiableAt_const ρ)) hslit).differentiableWithinAt
  have hlogSum_exp : ∀ s ∈ W, 𝒞           (logSum s) = L₄ s := by
    intro s hsW
    have hsre : (1 : ℝ) / 2 < s.re := hsW.2
    dsimp [logSum]
    rw [𝒾              , hℓH_exp s hsW.1, Ĥ              , hL_eq_B s hsW.1, mul_comm]
    congr 1
    refine 𝕬                 rfl fun ρ hρ ↦ ?_
    have hne : s - ρ ≠ 0 := by
      intro h0
      have hre := congr_arg 𝓁          h0
      simp only [𝔢             , Ē              ] at hre
      linarith [(hS_mem ρ hρ).2.1]
    rw [𝕞                  , ħ               hne]
  let c₀ : ℂ := ℓ z₀ - logSum z₀
  have hc₀_exp : 𝒞           c₀ = 1 := by
    dsimp [c₀]
    rw [𝔇              , hℓ_exp z₀ hz₀W.2, hlogSum_exp z₀ hz₀W, div_self (hzf z₀ hz₀W.2)]
  have hEqW : 𝔝        ℓ (fun s ↦ c₀ + logSum s) W := by
    refine eqOn_of_exp_eqOn_convex hWo hWc (hℓ_diff.mono 𝔤                     )
      ((differentiableOn_const c₀).add hlogSum_diff) (fun s hsW ↦ ?_) hz₀W (by dsimp [c₀]; ring)
    rw [hℓ_exp s hsW.2, 𝒾              , hc₀_exp, one_mul, hlogSum_exp s hsW]
  refine ⟨S_all, ℓ_H, c₀, hS_mem, hS_complete, hℓH_diff, ?_, ?_⟩
  · intro s hsB hsre
    have h := hEqW ⟨hsB, hsre⟩
    dsimp [logSum] at h
    rw [h]; ring
  · intro s hsB hsre
    have hsW : s ∈ W := ⟨hsB, hsre⟩
    have hW_nhds : W ∈ 𝓝 s := hWo.mem_nhds hsW
    have hd1 : HasDerivAt ℓ (deriv L₄ s / L₄ s) s := by
      rw [← deriv_ℓ_eq hzf ℓ hℓ_diff hℓ_exp hsre]
      exact (hℓ_diff.differentiableAt (𝕏                      hW_nhds 𝔤                     )).hasDerivAt
    have hd2 : HasDerivAt (fun z ↦ c₀ + logSum z)
        (deriv ℓ_H s + ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) s := by
      have hd_H : HasDerivAt ℓ_H (deriv ℓ_H s) s :=
        (hℓH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsB)).hasDerivAt
      have hd_sum : HasDerivAt
          (fun z ↦ ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * 𝒱           (z - ρ))
          (∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) s := by
        have hterm : ∀ ρ ∈ S_all,
            HasDerivAt (fun z : ℂ ↦ ((analyticOrderAt L₄ ρ).toNat : ℂ) * 𝒱           (z - ρ))
              (((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) s := by
          intro ρ hρ
          have hslit : s - ρ ∈ 𝓭                 := by
            left; simp only [𝔢             ]; linarith [hsre, (hS_mem ρ hρ).2.1]
          have hsub : HasDerivAt (fun z : ℂ ↦ z - ρ) 1 s := by
            simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_const s ρ)
          have hlog : HasDerivAt (fun z : ℂ ↦ 𝒱           (z - ρ)) (1 / (s - ρ)) s := by
            simpa using hsub.clog hslit
          have hmul := hlog.const_mul ((analyticOrderAt L₄ ρ).toNat : ℂ)
          have heq : ((analyticOrderAt L₄ ρ).toNat : ℂ) * (1 / (s - ρ)) =
              ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ) := mul_one_div _ _
          rwa [heq] at hmul
        exact HasDerivAt.fun_sum hterm
      have htot := (hasDerivAt_const s c₀).fun_add (hd_H.fun_add hd_sum)
      simpa using htot
    have heq_nhds : ℓ =ᶠ[𝓝 s] fun z ↦ c₀ + logSum z := by
      filter_upwards [hW_nhds] with z hz
      exact hEqW hz
    exact (hd1.congr_of_eventuallyEq heq_nhds.symm).unique hd2

/- Part 4E: Limits as ε → 0⁺ and x → ∞, and Pillar 3 -/

lemma pole_integral_eq_fejer {T : ℝ} (hT : 0 < T) (γ x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T,
        ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
          𝒞           ((t : ℂ) * (x : ℂ) * Complex.I) =
      ∫ u in Set.Ioi (0 : ℝ),
        (𝒠        (-ε * u) : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
          (fejerKernel T (x - u) : ℂ) := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hsub :
      ∫ t in Set.Ioc (-T) T,
        ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
          𝒞           ((t : ℂ) * (x : ℂ) * Complex.I) =
      ∫ t in Set.Ioc (-T) T, ∫ u in Set.Ioi (0 : ℝ),
        ((1 - |t| / T : ℝ) : ℂ) * (𝒠        (-ε * u) : ℂ) *
          𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
          𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
    refine 𝒨                                   measurableSet_Ioc fun t _ ↦ ?_
    let a : ℂ := -((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)
    have ha_re : a.re < 0 := by simp [a]; linarith
    have hint_a := integral_exp_mul_complex_Ioi ha_re 0
    simp only [𝓢                  , mul_zero, 𝕮               ] at hint_a
    have hinv : (1 : ℂ) / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I) =
        ∫ u in Set.Ioi (0 : ℝ), 𝒞           (a * (u : ℂ)) := by
      rw [hint_a]
      dsimp [a]
      rw [div_neg, neg_div, neg_neg]
    rw [hinv, ← 𝒯                               , ← 𝔥                               ]
    refine 𝒨                                   measurableSet_Ioi fun u _ ↦ ?_
    have hexp : 𝒞           (a * (u : ℂ)) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I) =
        (𝒠        (-ε * u) : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
          𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
      rw [show (𝒠        (-ε * u) : ℂ) = 𝒞           (-(ε : ℂ) * (u : ℂ)) by
        rw [𝕟                 ]; congr 1; push_cast; ring]
      rw [← 𝒾              , ← 𝒾              , ← 𝒾              ]
      congr 1
      dsimp [a]
      push_cast
      ring
    linear_combination ((1 - |t| / T : ℝ) : ℂ) * hexp
  rw [hsub]
  have hint_t : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (-T) T) :=
    integrableOn_const (by simp)
  have hint_u : IntegrableOn (fun u : ℝ ↦ 𝒠        (-ε * u)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0
  have hprod_bound : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * 𝒠        (-ε * p.2))
      ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Integrable.mul_prod hint_t hint_u
  have hjoint_cont : Continuous (fun p : ℝ × ℝ ↦
      ((1 - |p.1| / T : ℝ) : ℂ) * (𝒠        (-ε * p.2) : ℂ) *
        𝒞           ((γ : ℂ) * (p.2 : ℂ) * Complex.I) *
        𝒞           ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hjoint_int : Integrable (𝔖                fun t u : ℝ ↦
      ((1 - |t| / T : ℝ) : ℂ) * (𝒠        (-ε * u) : ℂ) *
        𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
        𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I))
      ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine hprod_bound.mono' hjoint_cont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
        p.1 ∈ Set.Ioc (-T) T :=
      𝓿.ae                                                (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    dsimp [𝔖               ]
    have habs_t : |p.1| ≤ T := abs_le.mpr ⟨hp.1.le, hp.2⟩
    have htent_le : |1 - |p.1| / T| ≤ 1 := by
      have h1 : 0 ≤ |p.1| / T := by positivity
      have h2 : |p.1| / T ≤ 1 := (div_le_one hT).mpr habs_t
      rw [abs_of_nonneg (by linarith)]; linarith
    have he1 : ‖𝒞           ((γ : ℂ) * (p.2 : ℂ) * Complex.I)‖ = 1 := by
      rw [show (γ : ℂ) * (p.2 : ℂ) * Complex.I = ((γ * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝒼                            ]
    have he2 : ‖𝒞           ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I =
        ((p.1 * (x - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝒼                            ]
    rw [norm_mul, norm_mul, norm_mul, he1, he2, mul_one, mul_one, 𝒡                ,
      𝒡                , 𝒳               , 𝒢                   (𝒲            _).le, one_mul]
    exact mul_le_of_le_one_left (𝒲            _).le htent_le
  rw [𝔛                                    hjoint_int, ← 𝒯                               ]
  refine 𝒨                                   measurableSet_Ioi fun u _ ↦ ?_
  have hpull :
      ∫ t in Set.Ioc (-T) T,
        ((1 - |t| / T : ℝ) : ℂ) * (𝒠        (-ε * u) : ℂ) *
          𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
          𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) =
      (𝒠        (-ε * u) : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
        ∫ t in (-T)..T,
          ((1 - |t| / T : ℝ) : ℂ) * 𝒞           ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← 𝒯                               ]
    refine 𝒨                                   measurableSet_Ioc fun t _ ↦ ?_
    ring
  rw [hpull]
  have hfe := integral_tent_exp_eq_fejerKernel hT (x - u)
  linear_combination (𝒠        (-ε * u) : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * hfe

lemma integrable_fejerKernel_sub {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Integrable (fun u : ℝ ↦ fejerKernel T (x - u)) := by
  have h1 : Integrable (fun u : ℝ ↦ fejerKernel T (u - x)) :=
    (integrable_fejerKernel hT).comp_sub_right x
  refine h1.congr (𝒶                           fun u ↦ ?_)
  dsimp only
  rw [← fejerKernel_even T (u - x)]
  congr 1; ring

lemma pole_integral_tendsto {T : ℝ} (hT : 0 < T) {γ : ℝ} (hγ : |γ| ≤ T) (x : ℝ) :
    𝒪             
      (fun ε : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T,
            ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
              𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (nhds
        (𝒞           ((γ : ℂ) * (x : ℂ) * Complex.I) * ((1 - |γ| / T : ℝ) : ℂ) -
          ∫ u in Set.Iic (0 : ℝ),
            𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ))) := by
  have heq_ev :
      (fun ε : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T,
            ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
              𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦
        ∫ u in Set.Ioi (0 : ℝ),
          (𝒠        (-ε * u) : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
            (fejerKernel T (x - u) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pole_integral_eq_fejer hT γ x hε
  rw [𝕕                     heq_ev]
  have hdct :
      𝒪             
        (fun ε : ℝ ↦
          ∫ u in Set.Ioi (0 : ℝ),
            (𝒠        (-ε * u) : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
              (fejerKernel T (x - u) : ℂ))
        (𝓝[>] (0 : ℝ))
        (nhds
          (∫ u in Set.Ioi (0 : ℝ),
            𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ))) := by
    refine 𝖞                                                             
      (fun u : ℝ ↦ fejerKernel T (x - u)) ?_ ?_ (integrable_fejerKernel_sub hT x).integrableOn ?_
    · refine 𝒶                           fun ε ↦ ?_
      have hm : Measurable (fun u : ℝ ↦
          (𝒠        (-ε * u) : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
            (fejerKernel T (x - u) : ℂ)) :=
        (((𝒤.measurable.comp                        
          (𝓻.measurable.comp                   (measurable_const.mul measurable_id))).mul
          (𝔚.measurable.comp                     
            ((measurable_const.mul 𝒤.measurable                        ).mul measurable_const))).mul
          (𝒤.measurable.comp                        
            ((measurable_fejerKernel T).comp (measurable_const.sub measurable_id))))
      exact hm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hεpos : 0 < ε := hε
      have hupos : 0 < u := hu
      have he1 : ‖𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
        rw [show (γ : ℂ) * (u : ℂ) * Complex.I = ((γ * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝒼                            ]
      rw [norm_mul, norm_mul, he1, mul_one, 𝒡                , 𝒡                ,
        𝒢                   (𝒲            _).le, 𝒢                   (fejerKernel_nonneg hT _)]
      have hexp1 : 𝒠        (-ε * u) ≤ 1 := 𝓥.mpr                   (by nlinarith)
      exact mul_le_of_le_one_left (fejerKernel_nonneg hT _) hexp1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have ht1 : 𝒪              (fun ε : ℝ ↦ (𝒠        (-ε * u) : ℂ)) (𝓝[>] (0 : ℝ)) (nhds (1 : ℂ)) := by
        have hc : Continuous (fun ε : ℝ ↦ (𝒠        (-ε * u) : ℂ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmul : 𝒪             
          (fun ε : ℝ ↦ (𝒠        (-ε * u) : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
            (fejerKernel T (x - u) : ℂ))
          (𝓝[>] (0 : ℝ))
          (nhds ((1 : ℂ) * 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) *
            (fejerKernel T (x - u) : ℂ))) :=
        (ht1.mul tendsto_const_nhds).mul tendsto_const_nhds
      simpa using hmul
  -- Evaluate ∫ u in Ioi 0 = (∫ u : ℝ) - (∫ u in Iic 0)
  have hint_full : Integrable
      (fun u : ℝ ↦ 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) := by
    refine (integrable_fejerKernel_sub hT x).mono' ?_ (𝒶                           fun u ↦ ?_)
    · exact ((𝔚.measurable.comp                     
        ((measurable_const.mul 𝒤.measurable                        ).mul measurable_const)).mul
        (𝒤.measurable.comp                        
          ((measurable_fejerKernel T).comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    · have he1 : ‖𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
        rw [show (γ : ℂ) * (u : ℂ) * Complex.I = ((γ * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝒼                            ]
      rw [norm_mul, he1, one_mul, 𝒡                , 𝒢                   (fejerKernel_nonneg hT _)]
  have hsplit :
      ∫ u in Set.Ioi (0 : ℝ),
        𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) =
      (∫ u : ℝ, 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) -
        ∫ u in Set.Iic (0 : ℝ),
          𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) := by
    have hunion :
        (∫ u in Set.Iic (0 : ℝ),
          𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) +
        (∫ u in Set.Ioi (0 : ℝ),
          𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) =
        ∫ u : ℝ, 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) := by
      rw [← 𝓂                               (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_full.integrableOn hint_full.integrableOn, Set.Iic_union_Ioi, 𝖟                             ]
    exact eq_sub_of_add_eq' hunion
  have hfull_eq :
      ∫ u : ℝ, 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) =
        𝒞           ((γ : ℂ) * (x : ℂ) * Complex.I) * ((1 - |γ| / T : ℝ) : ℂ) := by
    have hshift := ć                                      
      (fun v : ℝ ↦ 𝒞           ((γ : ℂ) * ((x - v : ℝ) : ℂ) * Complex.I) * (fejerKernel T v : ℂ))
      volume x
    have hsimp :
        ∫ u : ℝ, 𝒞           ((γ : ℂ) * ((x - (x - u) : ℝ) : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) =
        ∫ u : ℝ, 𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) := by
      congr 1; ext u; simp
    rw [← hsimp, hshift]
    have hpull :
        ∫ v : ℝ, 𝒞           ((γ : ℂ) * ((x - v : ℝ) : ℂ) * Complex.I) * (fejerKernel T v : ℂ) =
        𝒞           ((γ : ℂ) * (x : ℂ) * Complex.I) *
          ∫ v : ℝ, 𝒞           (((-γ : ℝ) : ℂ) * (v : ℂ) * Complex.I) * (fejerKernel T v : ℂ) := by
      rw [← 𝒯                               ]
      congr 1; ext v
      rw [← mul_assoc, ← 𝒾              ]
      congr 2; push_cast; ring
    rw [hpull, integral_fejerKernel_exp_eq_tent hT (-γ), abs_neg]
    have hnn : 0 ≤ 1 - |γ| / T := sub_nonneg.mpr ((div_le_one hT).mpr hγ)
    rw [max_eq_left hnn]
  rwa [hsplit, hfull_eq] at hdct

lemma tendsto_pole_tail_zero {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    𝒪             
      (fun x : ℝ ↦
        ∫ u in Set.Iic (0 : ℝ),
          𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ))
      𝒸            (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  refine ⟨max 1 (4 / (Real.pi * T * δ)), fun x hx ↦ ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  have hxbd : 4 / (Real.pi * T * δ) ≤ x := (le_max_right _ _).trans hx
  rw [dist_zero_right]
  have hnorm_le :
      ‖∫ u in Set.Iic (0 : ℝ),
          𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)‖ ≤
        ∫ u in Set.Iic (0 : ℝ), fejerKernel T (x - u) := by
    refine (ă                                            _).trans (le_of_eq ?_)
    refine 𝒨                                   measurableSet_Iic fun u _ ↦ ?_
    have he1 : ‖𝒞           ((γ : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
      rw [show (γ : ℂ) * (u : ℂ) * Complex.I = ((γ * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝒼                            ]
    rw [norm_mul, he1, one_mul, 𝒡                , 𝒢                   (fejerKernel_nonneg hT _)]
  have hchg : ∫ u in Set.Iic (0 : ℝ), fejerKernel T (x - u) = ∫ v in Set.Ici x, fejerKernel T v := by
    have himg : (fun u : ℝ ↦ x - u) '' Set.Iic (0 : ℝ) = Set.Ici x := by
      ext v
      simp only [𝖖            , Set.mem_Iic, 𝕁          ]
      constructor
      · rintro ⟨u, hu, rfl⟩; linarith
      · intro hv; exact ⟨x - v, by linarith, by ring⟩
    have hderiv_sub : ∀ u ∈ Set.Iic (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ x - u) (-1) (Set.Iic 0) u := by
      intro u _
      have h : HasDerivAt (fun u : ℝ ↦ x - u) (-1) u := by
        simpa using (hasDerivAt_const u x).fun_sub (hasDerivAt_id u)
      exact h.hasDerivWithinAt
    rw [← himg, 𝔂                                                       measurableSet_Iic
      hderiv_sub (fun u₁ _ u₂ _ h ↦ by linarith)]
    refine 𝒨                                   measurableSet_Iic fun u _ ↦ ?_
    simp
  have htail := fejerKernel_tail_le hT hxpos
  have hlt : 2 / (Real.pi * T * x) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hxbd (by positivity : 0 ≤ Real.pi * T * δ)
    rw [mul_div_cancel₀ _ (by positivity : Real.pi * T * δ ≠ 0)] at hmul
    linarith
  exact lt_of_le_of_lt (hnorm_le.trans (hchg ▸ htail)) hlt

lemma smooth_integral_tendsto {T : ℝ} (hT : 0 < T) {F : ℝ × ℝ → ℂ}
    (hFc : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T)) :
    IntervalIntegrable (fun t : ℝ ↦ F (0, t)) volume (-T) T ∧
    ∀ x : ℝ, 𝒪             
      (fun ε : ℝ ↦ ∫ t in (-T)..T, F (ε, t) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (nhds (∫ t in (-T)..T, F (0, t) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) := by
  have hK : IsCompact (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFc
  have hF0_cont : ContinuousOn (fun t : ℝ ↦ F (0, t)) (𝕇        (-T) T) := by
    rw [𝔆              (by linarith : -T ≤ T)]
    refine hFc.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro t ht
    exact ⟨⟨le_rfl, by norm_num⟩, ht⟩
  refine ⟨hF0_cont.intervalIntegrable, fun x ↦ ?_⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_
  · have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with ε hε
    have hc : ContinuousOn (fun t : ℝ ↦ F (ε, t) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
        (Set.Icc (-T) T) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ F (ε, t)) (Set.Icc (-T) T) :=
        hFc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
          ⟨⟨hε.1.le, hε.2.le⟩, ht⟩
      exact h1.mul (by fun_prop : Continuous (fun t : ℝ ↦ 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))).continuousOn
    have hu : Đ        (-T) T ⊆ Set.Icc (-T) T := by
      rw [𝔓              (by linarith : -T ≤ T)]
      exact Set.Ioc_subset_Icc_self
    exact (hc.mono hu).aestronglyMeasurable measurableSet_uIoc
  · have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with ε hε
    refine 𝒶                           fun t ht ↦ ?_
    rw [𝔓              (by linarith : -T ≤ T)] at ht
    have he1 : ‖𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝒼                            ]
    rw [norm_mul, he1, mul_one]
    exact (hM (ε, t) ⟨⟨hε.1.le, hε.2.le⟩, ⟨ht.1.le, ht.2⟩⟩).trans (le_max_left M 0)
  · refine 𝒶                           fun t ht ↦ ?_
    rw [𝔓              (by linarith : -T ≤ T)] at ht
    have htIcc : t ∈ Set.Icc (-T) T := ⟨ht.1.le, ht.2⟩
    have hmap : 𝒪              (fun ε : ℝ ↦ (ε, t)) (𝓝[>] (0 : ℝ))
        (𝓝[Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T] (0, t)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk (continuous_const (y := t))).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        exact ⟨⟨hε.1.le, hε.2.le⟩, htIcc⟩
    have hF_lim : 𝒪              (fun ε : ℝ ↦ F (ε, t)) (𝓝[>] (0 : ℝ)) (nhds (F (0, t))) :=
      (hFc (0, t) ⟨⟨le_rfl, by norm_num⟩, htIcc⟩).tendsto.comp hmap
    exact hF_lim.mul tendsto_const_nhds

lemma log_integral_tendsto {T : ℝ} (hT : 2 ≤ T) {ρ : ℂ}
    (hρB : ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1)) (hρre : ρ.re ≤ 1 / 2) :
    let Lterm : ℝ → ℝ → ℂ := fun ε t ↦
      ((1 - |t| / T : ℝ) : ℂ) *
        (𝒱           ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ) /
          ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I) ^ 2)
    IntervalIntegrable (fun t : ℝ ↦ Lterm 0 t) volume (-T) T ∧
    ∀ x : ℝ, 𝒪             
      (fun ε : ℝ ↦ ∫ t in (-T)..T, Lterm ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (nhds (∫ t in (-T)..T, Lterm 0 t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) := by
  intro Lterm
  have hTpos : 0 < T := by linarith
  let bound : ℝ → ℝ := fun t ↦ 4 * (|𝒜        (t - ρ.im)| + 𝒜        (2 * T + 2) + Real.pi)
  have hbound_int : IntervalIntegrable bound volume (-T) T := by
    have hlog_int : IntervalIntegrable (fun t : ℝ ↦ |𝒜        (t - ρ.im)|) volume (-T) T := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ 𝒜        u) volume (-T - ρ.im) (T - ρ.im) :=
        intervalIntegral.intervalIntegrable_log'
      simpa [𝒳               ] using (h1.comp_sub_right ρ.im).norm
    exact ((hlog_int.add intervalIntegrable_const).add intervalIntegrable_const).const_mul 4
  have hLterm_bd : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ t ∈ Set.Icc (-T) T, t ≠ ρ.im →
      ‖Lterm ε t‖ ≤ bound t := by
    intro ε hε t ht hne
    dsimp [Lterm, bound]
    have habs_t : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have htent_le : |1 - |t| / T| ≤ 1 := by
      have h1 : 0 ≤ |t| / T := by positivity
      have h2 : |t| / T ≤ 1 := (div_le_one hTpos).mpr habs_t
      rw [abs_of_nonneg (by linarith)]; linarith
    let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I
    let z : ℂ := s - ρ
    have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have hre : (1 / 2 : ℝ) ≤ s.re := by simp [s]; linarith [hε.1]
      exact hre.trans (𝔭                  s)
    have hs2_ge : (1 / 4 : ℝ) ≤ ‖s ^ 2‖ := by
      rw [norm_pow]; nlinarith
    have hz_upper : ‖z‖ ≤ 2 * T + 2 := by
      have h1 : z = ((ε : ℂ) + (t : ℂ) * Complex.I) + ((1 / 2 : ℂ) - ρ) := by dsimp [z, s]; ring
      rw [h1]
      have h2 : ‖(1 / 2 : ℂ) - ρ‖ ≤ T + 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hρB
        exact hρB
      have h3 : ‖(ε : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 / 2 + T := by
        calc ‖(ε : ℂ) + (t : ℂ) * Complex.I‖
            ≤ ‖(ε : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ε| + |t| := by simp [𝒡                , 𝒳               ]
          _ ≤ 1 / 2 + T := by linarith [abs_of_nonneg hε.1, hε.2, habs_t]
      linarith [norm_add_le ((ε : ℂ) + (t : ℂ) * Complex.I) ((1 / 2 : ℂ) - ρ)]
    have hz_lower : |t - ρ.im| ≤ ‖z‖ := by
      have him : z.im = t - ρ.im := by simp [z, s]
      rw [← him]; exact 𝕌                      z
    have htim_pos : 0 < |t - ρ.im| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hz_pos : 0 < ‖z‖ := htim_pos.trans_le hz_lower
    have hlog_norm : ‖𝒱           z‖ ≤ |𝒜        (t - ρ.im)| + 𝒜        (2 * T + 2) + Real.pi := by
      have h1 : ‖𝒱           z‖ ≤ |(𝒱           z).re| + |(𝒱           z).im| :=
        Ě                                 (𝒱           z)
      rw [ġ             , Ģ             ] at h1
      have harg : |𝖑           z| ≤ Real.pi := Ķ                     z
      have hlog_bd : |𝒜        ‖z‖| ≤ |𝒜        (t - ρ.im)| + 𝒜        (2 * T + 2) := by
        have hlog2T : 0 ≤ 𝒜        (2 * T + 2) := 𝒧               (by linarith)
        by_cases hge1 : 1 ≤ ‖z‖
        · rw [abs_of_nonneg (𝒧               hge1)]
          have : 𝒜        ‖z‖ ≤ 𝒜        (2 * T + 2) := 𝒺               hz_pos hz_upper
          linarith [abs_nonneg (𝒜        (t - ρ.im))]
        · push Not at hge1
          have hneg : 𝒜        ‖z‖ ≤ 0 := Real.log_nonpos hz_pos.le hge1.le
          rw [abs_of_nonpos hneg]
          have hle1 : 𝒜        |t - ρ.im| ≤ 𝒜        ‖z‖ := 𝒺               htim_pos hz_lower
          rw [Real.log_abs] at hle1
          have hle2 : -𝒜        (t - ρ.im) ≤ |𝒜        (t - ρ.im)| := neg_le_abs _
          linarith
      linarith
    rw [norm_mul, norm_div, 𝒡                , 𝒳               ]
    have hdiv_le : ‖𝒱           z‖ / ‖s ^ 2‖ ≤ 4 * (|𝒜        (t - ρ.im)| + 𝒜        (2 * T + 2) + Real.pi) := by
      rw [div_le_iff₀ (by linarith : 0 < ‖s ^ 2‖)]
      have hnn : 0 ≤ |𝒜        (t - ρ.im)| + 𝒜        (2 * T + 2) + Real.pi := by
        linarith [abs_nonneg (𝒜        (t - ρ.im)), 𝒧               (by linarith : (1 : ℝ) ≤ 2 * T + 2),
          𝓘          ]
      nlinarith
    exact (mul_le_of_le_one_left (by positivity) htent_le).trans hdiv_le
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ ρ.im := by
    rw [č                   ]
    simp
  have hlim_pt : ∀ t : ℝ, t ≠ ρ.im →
      𝒪              (fun ε : ℝ ↦ Lterm ε t) (𝓝[>] (0 : ℝ)) (nhds (Lterm 0 t)) := by
    intro t hne
    have hslit : (1 / 2 : ℂ) + (t : ℂ) * Complex.I - ρ ∈ 𝓭                 := by
      right
      simp only [𝕼             , ĵ             , 𝕗                   , 𝕿             , zero_div,
        𝖂             , 𝓖                , 𝖋           , mul_one, 𝓮                , 𝖊           ,
        mul_zero, add_zero, zero_add]
      exact sub_ne_zero.mpr hne
    have hcont_log : ContinuousAt
        (fun ε : ℝ ↦ 𝒱           ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ)) 0 := by
      have h1 : Continuous (fun ε : ℝ ↦ (1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ) := by fun_prop
      exact (continuousAt_clog (by simpa using hslit)).comp h1.continuousAt
    have hs0_ne : ((1 / 2 + ((0 : ℝ) : ℂ)) + (t : ℂ) * Complex.I) ^ 2 ≠ 0 := by
      apply pow_ne_zero 2
      intro h0
      have hre := congr_arg 𝓁          h0
      simp at hre
    have hcont_den : ContinuousAt
        (fun ε : ℝ ↦ ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I) ^ 2) 0 := by fun_prop
    have hcont_all : ContinuousAt (fun ε : ℝ ↦ Lterm ε t) 0 :=
      continuousAt_const.mul (hcont_log.div hcont_den hs0_ne)
    exact hcont_all.tendsto.mono_left nhdsWithin_le_nhds
  have hLterm_meas : ∀ ε : ℝ, 0 < ε → AEStronglyMeasurable (Lterm ε) (volume.restrict (Đ        (-T) T)) := by
    intro ε hε
    have hc : Continuous (Lterm ε) := by
      refine Continuous.mul (by fun_prop) (Continuous.div ?_ (by fun_prop) ?_)
      · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
        have hslit : (1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ ∈ 𝓭                 := by
          left; simp; linarith
        have hlin : Continuous (fun u : ℝ ↦ (1 / 2 + (ε : ℂ)) + (u : ℂ) * Complex.I - ρ) := by fun_prop
        exact ContinuousAt.comp (g := 𝒱          )
          (f := fun u : ℝ ↦ (1 / 2 + (ε : ℂ)) + (u : ℂ) * Complex.I - ρ)
          (continuousAt_clog hslit) hlin.continuousAt
      · intro t
        apply pow_ne_zero 2
        intro h0
        have hre := congr_arg 𝓁          h0
        simp at hre; linarith
    exact hc.aestronglyMeasurable
  have hL0_int : IntervalIntegrable (fun t : ℝ ↦ Lterm 0 t) volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)]
    have hbound_Ioc : IntegrableOn bound (Set.Ioc (-T) T) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)).mp hbound_int
    have hmeas0 : AEStronglyMeasurable (fun t : ℝ ↦ Lterm 0 t) (volume.restrict (Set.Ioc (-T) T)) := by
      have hseq : ∀ n : ℕ, AEStronglyMeasurable (fun t : ℝ ↦ Lterm (1 / ((n : ℝ) + 1)) t)
          (volume.restrict (Set.Ioc (-T) T)) := fun n ↦ by
        have h := hLterm_meas (1 / ((n : ℝ) + 1)) (by positivity)
        rwa [𝔓              (by linarith : -T ≤ T)] at h
      refine aestronglyMeasurable_of_tendsto_ae 𝒸            hseq ?_
      filter_upwards [ae_restrict_of_ae hae_ne] with t hne
      have hinv : 𝒪              (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 𝒸            (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          𝒶                           fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
      exact (hlim_pt t hne).comp hinv
    refine hbound_Ioc.mono' hmeas0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with t ht hne
    exact hLterm_bd 0 ⟨le_rfl, by norm_num⟩ t ⟨ht.1.le, ht.2⟩ hne
  refine ⟨hL0_int, fun x ↦ ?_⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (hLterm_meas ε hε.1).mul
      (by fun_prop : Continuous (fun t : ℝ ↦ 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    filter_upwards [hae_ne] with t hne ht
    rw [𝔓              (by linarith : -T ≤ T)] at ht
    have he1 : ‖𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝒼                            ]
    rw [norm_mul, he1, mul_one]
    exact hLterm_bd ε ⟨hε.1.le, hε.2.le⟩ t ⟨ht.1.le, ht.2⟩ hne
  · filter_upwards [hae_ne] with t hne _
    exact (hlim_pt t hne).mul tendsto_const_nhds

lemma tendsto_fourier_interval_zero {T : ℝ} (hT : 0 < T) {F : ℝ → ℂ}
    (_hF : IntervalIntegrable F volume (-T) T) :
    𝒪             
      (fun x : ℝ ↦ ∫ t in (-T)..T, F t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
      𝒸            (nhds 0) := by
  let g : ℝ → ℂ := Set.indicator (Set.Ioc (-T) T) F
  have hrl : 𝒪              (𝓕 g) (𝕶                ℝ) (nhds 0) :=
    Real.zero_at_infty_fourier g
  have hscale : 𝒪              (fun x : ℝ ↦ -x / (2 * Real.pi)) 𝒸            (𝕶                ℝ) := by
    have hneg : 𝒪              (fun x : ℝ ↦ -x / (2 * Real.pi)) 𝒸            𝖐            := by
      have h1 : 𝒪              (fun x : ℝ ↦ -x) 𝒸            𝖐            :=
        ŉ                             
      exact h1.atBot_div_const (by positivity : 0 < 2 * Real.pi)
    exact hneg.mono_right _root_.atBot_le_cocompact
  refine (hrl.comp hscale).congr fun x ↦ ?_
  simp only [𝕔                  , 𝔫                                     , smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← 𝔦                                measurableSet_Ioc]
  congr 1
  ext t
  dsimp [g]
  by_cases ht : t ∈ Set.Ioc (-T) T
  · simp only [𝔈                    ht]
    rw [mul_comm]
    congr 2
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : -2 * Real.pi * t * (-x / (2 * Real.pi)) = t * x := by field_simp
    rw [h1]
    push_cast
    ring
  · simp [𝔁                       ht]

lemma sum_S_seg_re
    {T : ℝ} (_hT : 2 ≤ T) (S_all : Finset ℂ) (Z : Finset ℝ)
    (hS_mem : ∀ ρ ∈ S_all, ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1) ∧ ρ.re ≤ 1 / 2 ∧ L₄ ρ = 0)
    (hS_complete : ∀ ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1), L₄ ρ = 0 → ρ ∈ S_all)
    (hZ : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0)
    (x : ℝ) :
    let S_seg := S_all.filter (fun ρ ↦ ρ.re = 1 / 2 ∧ |ρ.im| ≤ T)
    (∑ ρ ∈ S_seg,
      ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
        (𝒞           ((ρ.im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |ρ.im| / T : ℝ) : ℂ))).re =
      2 * ∑ g ∈ Z,
        let v : ℂ := 𝒞           ((g : ℂ) * (x : ℂ) * Complex.I)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2)) := by
  classical
  intro S_seg
  let fpos : ℝ → ℂ := fun g ↦ (1 / 2 : ℂ) + (g : ℂ) * Complex.I
  let fneg : ℝ → ℂ := fun g ↦ (1 / 2 : ℂ) - (g : ℂ) * Complex.I
  have hS_eq : S_seg = Z.image fpos ∪ Z.image fneg := by
    ext ρ
    simp only [S_seg, 𝒦                , Ł               , 𝔙               ]
    constructor
    · rintro ⟨hρS, hre, him⟩
      have hL0 : L₄ ρ = 0 := (hS_mem ρ hρS).2.2
      have him_ne : ρ.im ≠ 0 := by
        intro h0
        have hρ_eq : ρ = ((1 / 2 : ℝ) : ℂ) := 𝓦           (by simpa using hre) (by simpa using h0)
        rw [hρ_eq] at hL0
        exact L₄_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2) hL0
      rcases lt_or_gt_of_ne him_ne with hlt | hgt
      · right
        refine ⟨-ρ.im, (hZ (-ρ.im)).mpr ⟨by linarith, by linarith [(abs_le.mp him).1], ?_⟩, ?_⟩
        · have hconj : (1 / 2 : ℂ) + ((-ρ.im : ℝ) : ℂ) * Complex.I = conj ρ :=
            𝓦           (by simp [hre]) (by simp)
          rw [hconj, L₄_conj, hL0, map_zero]
        · exact 𝓦           (by simp [fneg, hre]) (by simp [fneg])
      · left
        refine ⟨ρ.im, (hZ ρ.im).mpr ⟨hgt, (abs_le.mp him).2, ?_⟩, ?_⟩
        · have heq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ :=
            𝓦           (by simp [hre]) (by simp)
          rw [heq]; exact hL0
        · exact 𝓦           (by simp [fpos, hre]) (by simp [fpos])
    · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · obtain ⟨hg0, hgT, hL0⟩ := (hZ g).mp hg
        have hmemU : fpos g ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have : fpos g - 1 / 2 = (g : ℂ) * Complex.I := by dsimp [fpos]; ring
          rw [this, norm_mul, 𝒡                , 𝖀             , mul_one, 𝒢                   hg0.le]
          linarith
        refine ⟨hS_complete _ hmemU hL0, by simp [fpos], ?_⟩
        simp [fpos, abs_of_pos hg0, hgT]
      · obtain ⟨hg0, hgT, hL0⟩ := (hZ g).mp hg
        have hL0c : L₄ (fneg g) = 0 := by
          have : fneg g = conj (fpos g) := 𝓦           (by simp [fneg, fpos]) (by simp [fneg, fpos])
          rw [this, L₄_conj, hL0, map_zero]
        have hmemU : fneg g ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have : fneg g - 1 / 2 = -((g : ℂ) * Complex.I) := by dsimp [fneg]; ring
          rw [this, norm_neg, norm_mul, 𝒡                , 𝖀             , mul_one,
            𝒢                   hg0.le]
          linarith
        refine ⟨hS_complete _ hmemU hL0c, by simp [fneg], ?_⟩
        simp [fneg, abs_of_pos hg0, hgT]
  have hdisj : Disjoint (Z.image fpos) (Z.image fneg) := by
    rw [𝔨                   ]
    intro ρ h1 h2
    obtain ⟨g1, hg1, rfl⟩ := 𝔙.mp                h1
    obtain ⟨g2, hg2, hEq⟩ := 𝔙.mp                h2
    have him := congr_arg 𝔬          hEq
    simp [fpos, fneg] at him
    linarith [((hZ g1).mp hg1).1, ((hZ g2).mp hg2).1]
  have hinj_pos : ď         fpos (Z : Set ℝ) := fun a _ b _ h ↦ by
    have := congr_arg 𝔬          h; simpa [fpos] using this
  have hinj_neg : ď         fneg (Z : Set ℝ) := fun a _ b _ h ↦ by
    have := congr_arg 𝔬          h; simpa [fneg] using this
  rw [hS_eq, Ĺ                hdisj, 𝕴                hinj_pos, 𝕴                hinj_neg,
    𝖃             , 𝕽             , 𝕽             , ← 𝕎                     , 𝓔             ]
  refine 𝒿                rfl fun g hg ↦ ?_
  obtain ⟨hg0, _, _⟩ := (hZ g).mp hg
  have hconj_eq : fneg g = conj (fpos g) :=
    𝓦           (by simp [fneg, fpos]) (by simp [fneg, fpos])
  have hord_eq : (analyticOrderAt L₄ (fneg g)).toNat = (analyticOrderAt L₄ (fpos g)).toNat := by
    rw [hconj_eq, analyticOrderAt_L₄_conj]
  have hterm_conj :
      ((analyticOrderAt L₄ (fneg g)).toNat : ℂ) / fneg g *
          (𝒞           (((fneg g).im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |(fneg g).im| / T : ℝ) : ℂ)) =
      conj (((analyticOrderAt L₄ (fpos g)).toNat : ℂ) / fpos g *
          (𝒞           (((fpos g).im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |(fpos g).im| / T : ℝ) : ℂ))) := by
    rw [hord_eq, hconj_eq]
    have him1 : (fpos g).im = g := by simp [fpos]
    have him2 : (conj (fpos g)).im = -g := by simp [fpos]
    rw [him1, him2, abs_neg]
    simp only [map_mul, map_div₀, ı                  , Ĳ                   , ← Ĩ               ]
    congr 2
    simp only [ĳ             ]
    push_cast
    ring
  rw [hterm_conj, 𝕷              , ← two_mul]
  congr 1
  -- Compute real part of m / (1/2 + i g) * (v * (1 - g/T))
  have him1 : (fpos g).im = g := by simp [fpos]
  rw [him1, abs_of_pos hg0]
  let v : ℂ := 𝒞           ((g : ℂ) * (x : ℂ) * Complex.I)
  have hden_pos : (0 : ℝ) < 1 / 4 + g ^ 2 := by positivity
  have hinv_eq : (1 : ℂ) / fpos g = ((1 / 2 : ℂ) - (g : ℂ) * Complex.I) / ((1 / 4 + g ^ 2 : ℝ) : ℂ) := by
    have hne1 : fpos g ≠ 0 := by intro h0; have := congr_arg 𝓁          h0; simp [fpos] at this
    have hne2 : ((1 / 4 + g ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    rw [div_eq_div_iff hne1 hne2]
    dsimp [fpos]
    push_cast
    ring_nf
    rw [𝔱           ]
    ring
  have hprod_eq :
      ((analyticOrderAt L₄ (fpos g)).toNat : ℂ) / fpos g * (v * ((1 - g / T : ℝ) : ℂ)) =
      (((analyticOrderAt L₄ (fpos g)).toNat : ℝ) * (1 - g / T) / (1 / 4 + g ^ 2) : ℝ) *
        (v * ((1 / 2 : ℂ) - (g : ℂ) * Complex.I)) := by
    rw [div_eq_mul_one_div, hinv_eq]
    push_cast
    ring
  rw [hprod_eq]
  simp only [𝔣             , 𝖂             , 𝓖                , 𝓮                , zero_mul, sub_zero,
    𝔢             , 𝕼             , ī                   , 𝕾             ,
    𝕗                   , 𝕿             , zero_div, 𝖊           , 𝖋           , mul_zero,
    mul_one]
  dsimp only [fpos, v]
  ring

theorem pillar3_fejer_bound
    {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in 𝒸           , -C * (𝒣         n / 𝒜        n) ≤ ε_sign * J_sum n)
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → 𝒞           (ℓ s) = L₄ s)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    (hℓ_eq : ∀ s : ℂ, 1 / 2 < s.re →
      ℓ s / s = ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
    {T : ℝ} (hT : 2 ≤ T) (Z : Finset ℝ)
    (hZ : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0)
    (δ_shift : ℝ) :
    ∀ᶠ k : ℕ in 𝒸           ,
      ε_sign * (∑ g ∈ Z,
        let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2))) ≤ C + 1 := by
  classical
  have hTpos : 0 < T := by linarith
  -- Step 1: Time-side uniform lower bound
  obtain ⟨X₀, hX₀⟩ := time_side_lower_bound hε hC hbound hℓ_int hTpos
  -- Step 2: Local zero extraction on ball (1/2) (T + 1)
  obtain ⟨S_all, ℓ_H, c₀, hS_mem, hS_complete, hℓH_diff, hℓ_decomp, hderiv_decomp⟩ :=
    extract_L₄_zeros hzf ℓ hℓ_diff hℓ_exp hT
  let S_seg : Finset ℂ := S_all.filter (fun ρ ↦ ρ.re = 1 / 2 ∧ |ρ.im| ≤ T)
  let S_off : Finset ℂ := S_all.filter (fun ρ ↦ ¬(ρ.re = 1 / 2 ∧ |ρ.im| ≤ T))
  -- Step 3: Smooth part F_sm(ε, t)
  let F_sm : ℝ × ℝ → ℂ := fun p ↦
    let s : ℂ := 1 / 2 + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    (1 / (2 * (Real.pi : ℂ))) * ((1 - |p.2| / T : ℝ) : ℂ) *
      ((-deriv ℓ_H s - ∑ ρ ∈ S_off, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ) +
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ) / s +
        (c₀ + ℓ_H s) / s ^ 2)
  have hFsm_cont : ContinuousOn F_sm (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) := by
    let smap : ℝ × ℝ → ℂ := fun p ↦ 1 / 2 + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hsmap_cont : Continuous smap := by dsimp [smap]; fun_prop
    have hsmap_ball : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T,
        smap p ∈ Metric.ball (1 / 2 : ℂ) (T + 1) := by
      intro p hp
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : smap p - 1 / 2 = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by dsimp [smap]; ring
      rw [hsub]
      calc ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖
          ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |p.1| + |p.2| := by simp [𝒡                , 𝒳               ]
        _ ≤ 1 / 2 + T := by
            have h1 : |p.1| ≤ 1 / 2 := by rw [abs_of_nonneg hp.1.1]; exact hp.1.2
            have h2 : |p.2| ≤ T := abs_le.mpr hp.2
            linarith
        _ < T + 1 := by linarith
    have hsmap_ne0 : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T, smap p ≠ 0 := by
      intro p hp h0
      have hre := congr_arg 𝓁          h0
      simp [smap] at hre
      linarith [hp.1.1]
    have hℓH_cont : ContinuousOn (fun p ↦ ℓ_H (smap p)) (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) :=
      hℓH_diff.continuousOn.comp hsmap_cont.continuousOn hsmap_ball
    have hdℓH_cont : ContinuousOn (fun p ↦ deriv ℓ_H (smap p))
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) :=
      (hℓH_diff.deriv Metric.isOpen_ball).continuousOn.comp hsmap_cont.continuousOn hsmap_ball
    have hoff_cont : ContinuousOn
        (fun p ↦ ∑ ρ ∈ S_off, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (smap p - ρ))
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) := by
      refine continuousOn_finsetSum _ fun ρ hρ ↦ continuousOn_const.div
        (hsmap_cont.continuousOn.sub continuousOn_const) fun p hp h0 ↦ ?_
      have hρ_mem := 𝒦.mp                 hρ
      have hρre : ρ.re ≤ 1 / 2 := (hS_mem ρ hρ_mem.1).2.1
      have heq_re := congr_arg 𝓁          (sub_eq_zero.mp h0)
      have heq_im := congr_arg 𝔬          (sub_eq_zero.mp h0)
      simp [smap] at heq_re heq_im
      have hre_eq : ρ.re = 1 / 2 := by linarith [hp.1.1]
      have him_le : |ρ.im| ≤ T := by rw [← heq_im]; exact abs_le.mpr hp.2
      exact hρ_mem.2 ⟨hre_eq, him_le⟩
    dsimp only [F_sm]
    refine ((continuousOn_const.mul (by fun_prop : Continuous _).continuousOn).mul ?_)
    refine (((hdℓH_cont.neg.sub hoff_cont).add continuousOn_const).div
      hsmap_cont.continuousOn hsmap_ne0).add ?_
    exact (continuousOn_const.add hℓH_cont).div (hsmap_cont.continuousOn.pow 2)
      (fun p hp ↦ pow_ne_zero 2 (hsmap_ne0 p hp))
  obtain ⟨hFsm_int0, hFsm_lim⟩ := smooth_integral_tendsto hTpos hFsm_cont
  -- Step 4: Log part L_term(ρ, ε, t)
  let Lterm : ℂ → ℝ → ℝ → ℂ := fun ρ ε t ↦
    ((1 - |t| / T : ℝ) : ℂ) *
      (𝒱           ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ) /
        ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I) ^ 2)
  have hLog_int0 : ∀ ρ ∈ S_all, IntervalIntegrable (fun t : ℝ ↦ Lterm ρ 0 t) volume (-T) T :=
    fun ρ hρ ↦ (log_integral_tendsto hT (hS_mem ρ hρ).1 (hS_mem ρ hρ).2.1).1
  have hLog_lim : ∀ ρ ∈ S_all, ∀ x : ℝ,
      𝒪             
        (fun ε : ℝ ↦ ∫ t in (-T)..T, Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ))
        (nhds (∫ t in (-T)..T, Lterm ρ 0 t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) :=
    fun ρ hρ x ↦ (log_integral_tendsto hT (hS_mem ρ hρ).1 (hS_mem ρ hρ).2.1).2 x
  -- Step 5: Spectral limit as ε → 0⁺ for fixed x ≥ X₀
  let E_FT : ℝ → ℂ := fun x ↦
    (∫ t in (-T)..T, F_sm (0, t) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) +
      (1 / (2 * (Real.pi : ℂ))) *
        ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
          ∫ t in (-T)..T, Lterm ρ 0 t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)
  let E_tail : ℝ → ℂ := fun x ↦
    ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
      ∫ u in Set.Iic (0 : ℝ),
        𝒞           ((ρ.im : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)
  let MainSum : ℝ → ℂ := fun x ↦
    ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
      (𝒞           ((ρ.im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |ρ.im| / T : ℝ) : ℂ))
  have hspectral_lim : ∀ x : ℝ,
      𝒪             
        (fun ε : ℝ ↦
          ∫ u in Set.Ioi (0 : ℝ),
            (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ))
        (𝓝[>] (0 : ℝ))
        (nhds (E_FT x - MainSum x + E_tail x)) := by
    intro x
    -- Algebraic split for ε ∈ (0, 1/2)
    have hsplit_ev :
        (fun ε : ℝ ↦
          ∫ u in Set.Ioi (0 : ℝ),
            (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦
          (∫ t in (-T)..T, F_sm (ε, t) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) +
          ((1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) -
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t in (-T)..T,
                ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                  𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε_ioo
      rw [← fubini_fejer_phi hzf ℓ hℓ_diff hℓ_exp hℓ_int hℓ_eq hTpos hε_ioo.1 x]
      -- Integrability of each piece on (-T)..T for fixed ε ∈ (0, 1/2)
      have hint_sm : IntervalIntegrable
          (fun t : ℝ ↦ F_sm (ε, t) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) volume (-T) T := by
        have hc : ContinuousOn (fun t : ℝ ↦ F_sm (ε, t) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
            (𝕇        (-T) T) := by
          rw [𝔆              (by linarith : -T ≤ T)]
          exact (hFsm_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
            ⟨⟨hε_ioo.1.le, hε_ioo.2.le⟩, ht⟩).mul
            (by fun_prop : Continuous _).continuousOn
        exact hc.intervalIntegrable
      have hint_log : ∀ ρ ∈ S_all, IntervalIntegrable
          (fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * (((analyticOrderAt L₄ ρ).toNat : ℂ) *
            (Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)))) volume (-T) T := by
        intro ρ hρ
        have hc : Continuous (fun t : ℝ ↦ Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) := by
          refine (Continuous.mul (by fun_prop) (Continuous.div ?_ (by fun_prop) ?_)).mul (by fun_prop)
          · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
            have hslit : (1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ ∈ 𝓭                 := by
              left; simp; linarith [(hS_mem ρ hρ).2.1, hε_ioo.1]
            have hlin : Continuous (fun u : ℝ ↦ (1 / 2 + (ε : ℂ)) + (u : ℂ) * Complex.I - ρ) := by fun_prop
            exact ContinuousAt.comp (g := 𝒱          )
              (f := fun u : ℝ ↦ (1 / 2 + (ε : ℂ)) + (u : ℂ) * Complex.I - ρ)
              (continuousAt_clog hslit) hlin.continuousAt
          · intro t; apply pow_ne_zero 2; intro h0
            have hre := congr_arg 𝓁          h0; simp at hre; linarith [hε_ioo.1]
        exact ((hc.intervalIntegrable (-T) T).const_mul _).const_mul _
      have hint_pole : ∀ ρ ∈ S_seg, IntervalIntegrable
          (fun t : ℝ ↦ ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)))) volume (-T) T := by
        intro ρ _
        have hc : Continuous (fun t : ℝ ↦
            ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
              𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) := by
          refine (Continuous.mul (by fun_prop) (continuous_const.div (by fun_prop) ?_)).mul (by fun_prop)
          intro t h0; have hre := congr_arg 𝓁          h0; simp at hre; linarith [hε_ioo.1]
        exact ((hc.intervalIntegrable (-T) T).const_mul _).const_mul _
      -- Combine RHS integrals into a single intervalIntegral
      have hint_log_sum : IntervalIntegrable
          (fun t : ℝ ↦ ∑ ρ ∈ S_all, (1 / (2 * (Real.pi : ℂ))) * (((analyticOrderAt L₄ ρ).toNat : ℂ) *
            (Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)))) volume (-T) T := by
        have heq : (fun t : ℝ ↦ ∑ ρ ∈ S_all, (1 / (2 * (Real.pi : ℂ))) *
            (((analyticOrderAt L₄ ρ).toNat : ℂ) *
              (Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)))) =
            ∑ ρ ∈ S_all, fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
              (((analyticOrderAt L₄ ρ).toNat : ℂ) *
                (Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) := by
          ext t; simp [𝕵               ]
        rw [heq]
        exact IntervalIntegrable.sum S_all hint_log
      have hint_pole_sum : IntervalIntegrable
          (fun t : ℝ ↦ ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)))) volume (-T) T := by
        have heq : (fun t : ℝ ↦ ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)))) =
            ∑ ρ ∈ S_seg, fun t : ℝ ↦ ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              ((1 / (2 * (Real.pi : ℂ))) *
                (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                  𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) := by
          ext t; simp [𝕵               ]
        rw [heq]
        exact IntervalIntegrable.sum S_seg hint_pole
      have hlog_comb :
          (1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I) =
          ∫ t in (-T)..T,
            ∑ ρ ∈ S_all, (1 / (2 * (Real.pi : ℂ))) * (((analyticOrderAt L₄ ρ).toNat : ℂ) *
              (Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) := by
        rw [intervalIntegral.integral_finsetSum hint_log, 𝓔             ]
        refine 𝒿                rfl fun ρ _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hpole_comb :
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t in (-T)..T,
                ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                  𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) =
          ∫ t in (-T)..T,
            ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              ((1 / (2 * (Real.pi : ℂ))) *
                (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                  𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) := by
        rw [intervalIntegral.integral_finsetSum hint_pole]
        refine 𝒿                rfl fun ρ _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hlog_comb, hpole_comb, ← intervalIntegral.integral_add hint_sm hint_log_sum,
        ← intervalIntegral.integral_sub (hint_sm.add hint_log_sum) hint_pole_sum,
        ← intervalIntegral.integral_const_mul]
      -- Now match integrands pointwise on [-T, T]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [𝔆              (by linarith : -T ≤ T)] at ht
      let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I
      have hsB : s ∈ Metric.ball (1 / 2 : ℂ) (T + 1) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : s - 1 / 2 = (ε : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
        rw [hsub]
        calc ‖(ε : ℂ) + (t : ℂ) * Complex.I‖
            ≤ ‖(ε : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ε| + |t| := by simp [𝒡                , 𝒳               ]
          _ ≤ 1 / 2 + T := by
              rw [abs_of_pos hε_ioo.1]
              linarith [hε_ioo.2, abs_le.mpr ht]
          _ < T + 1 := by linarith
      have hsre : 1 / 2 < s.re := by simp [s]; linarith [hε_ioo.1]
      have hs0 : s ≠ 0 := by intro h0; have := congr_arg 𝓁          h0; simp [s] at this; linarith [hε_ioo.1]
      have hℓs := hℓ_decomp s hsB hsre
      have hds := hderiv_decomp s hsB hsre
      -- Split ∑_{S_all} = ∑_{S_seg} + ∑_{S_off}
      have hsum_split :
          ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ) =
          (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) +
          (∑ ρ ∈ S_off, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) := by
        simpa [S_seg, S_off] using (𝓸                                    S_all
          (fun ρ ↦ ρ.re = 1 / 2 ∧ |ρ.im| ≤ T)
          (fun ρ ↦ ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ))).symm
      -- Partial fractions for each ρ ∈ S_seg
      have hpf :
          (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) / s =
          (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I))) -
          (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ) / s := by
        rw [𝔀             , 𝔀             , ← 𝓧                     ]
        refine 𝒿                rfl fun ρ hρ ↦ ?_
        have hρ_re : ρ.re = 1 / 2 := (𝒦.mp                 hρ).2.1
        have hρ0 : ρ ≠ 0 := by intro h0; rw [h0] at hρ_re; simp at hρ_re
        have hsρ_eq : s - ρ = (ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I := by
          apply 𝓦           <;> simp [s, hρ_re]
        have hsρ0 : s - ρ ≠ 0 := by
          intro h0; have := congr_arg 𝓁          h0; rw [hsρ_eq] at this; simp at this; linarith [hε_ioo.1]
        rw [← hsρ_eq]
        field_simp
        ring
      -- Assemble algebra
      have hphi_eq :
          -(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2 =
          ((-deriv ℓ_H s - ∑ ρ ∈ S_off, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ) +
              ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ) / s +
            (c₀ + ℓ_H s) / s ^ 2) +
          (∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * 𝒱           (s - ρ)) / s ^ 2 -
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) := by
        rw [hds, hℓs, hsum_split]
        linear_combination -hpf
      dsimp only [F_sm, Lterm]
      change (1 / (2 * (Real.pi : ℂ))) *
          (((1 - |t| / T : ℝ) : ℂ) * (-(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2) *
            𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) = _
      rw [hphi_eq]
      have hlog_alg :
          ∑ ρ ∈ S_all, (1 / (2 * (Real.pi : ℂ))) * (((analyticOrderAt L₄ ρ).toNat : ℂ) *
            (((1 - |t| / T : ℝ) : ℂ) * (𝒱           (s - ρ) / s ^ 2) *
              𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) =
          (1 / (2 * (Real.pi : ℂ))) * (((1 - |t| / T : ℝ) : ℂ) *
            ((∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * 𝒱           (s - ρ)) / s ^ 2) *
            𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [𝔀             , 𝓔             , 𝔧             , 𝓔             ]
        refine 𝒿                rfl fun ρ _ ↦ ?_
        ring
      have hpole_alg :
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) =
          (1 / (2 * (Real.pi : ℂ))) * (((1 - |t| / T : ℝ) : ℂ) *
            (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I))) *
            𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [𝓔             , 𝔧             , 𝓔             ]
        refine 𝒿                rfl fun ρ _ ↦ ?_
        ring
      rw [hlog_alg, hpole_alg]
      ring
    rw [𝕕                     hsplit_ev]
    -- Take limit as ε → 0⁺ of each of the 3 pieces
    have hlim1 := hFsm_lim x
    have hlim2 :
        𝒪             
          (fun ε : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ ε t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ))
          (nhds ((1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ 0 t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun ρ hρ ↦ tendsto_const_nhds.mul ?_)
      exact hLog_lim ρ hρ x
    have hlim3 :
        𝒪             
          (fun ε : ℝ ↦
            ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              ((1 / (2 * (Real.pi : ℂ))) *
                ∫ t in (-T)..T,
                  ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                    𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)))
          (𝓝[>] (0 : ℝ))
          (nhds (MainSum x - E_tail x)) := by
      have heq_sub : MainSum x - E_tail x =
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            (𝒞           ((ρ.im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |ρ.im| / T : ℝ) : ℂ) -
              ∫ u in Set.Iic (0 : ℝ),
                𝒞           ((ρ.im : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) := by
        dsimp [MainSum, E_tail]
        rw [← 𝓧                     ]
        refine 𝒿                rfl fun ρ _ ↦ by ring
      rw [heq_sub]
      refine tendsto_finsetSum _ fun ρ hρ ↦ tendsto_const_nhds.mul ?_
      exact pole_integral_tendsto hTpos (𝒦.mp                 hρ).2.2 x
    have htot := (hlim1.add hlim2).sub hlim3
    have hlim_eq :
        ((∫ t in (-T)..T, F_sm (0, t) * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) +
          (1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ 0 t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I)) -
          (MainSum x - E_tail x) = E_FT x - MainSum x + E_tail x := by
      dsimp [E_FT]
      ring
    rwa [hlim_eq] at htot
  -- Step 6: Pass ε → 0⁺ into the uniform lower bound for all x ≥ X₀
  have hineq_x : ∀ x : ℝ, X₀ ≤ x →
      -(C + 1 / 5) ≤ ε_sign * (E_FT x - MainSum x + E_tail x).re := by
    intro x hx
    have hlim_re :
        𝒪             
          (fun ε : ℝ ↦
            ε_sign * (∫ u in Set.Ioi (0 : ℝ),
              (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)).re)
          (𝓝[>] (0 : ℝ))
          (nhds (ε_sign * (E_FT x - MainSum x + E_tail x).re)) :=
      tendsto_const_nhds.mul ((𝓬.tendsto                     _).comp (hspectral_lim x))
    have hge_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        -(C + 1 / 5) ≤
          ε_sign * (∫ u in Set.Ioi (0 : ℝ),
            (g_u u : ℂ) * (𝒠        (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)).re := by
      filter_upwards [self_mem_nhdsWithin] with ε hε_pos
      exact hX₀ x hx ε hε_pos
    exact ge_of_tendsto hlim_re hge_ev
  -- Step 7: Show E_FT x + E_tail x → 0 as x → ∞
  have hEFT_lim : 𝒪              E_FT 𝒸            (nhds 0) := by
    have h1 := tendsto_fourier_interval_zero hTpos hFsm_int0
    have h2 : 𝒪             
        (fun x : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
          ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
            ∫ t in (-T)..T, Lterm ρ 0 t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
        𝒸            (nhds 0) := by
      have hs : 𝒪             
          (fun x : ℝ ↦ ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
            ∫ t in (-T)..T, Lterm ρ 0 t * 𝒞           ((t : ℂ) * (x : ℂ) * Complex.I))
          𝒸            (nhds 0) := by
        have hsum0 : (0 : ℂ) = ∑ _ρ ∈ S_all, (0 : ℂ) := by simp
        rw [hsum0]
        refine tendsto_finsetSum S_all fun ρ hρ ↦ ?_
        have hterm := (tendsto_const_nhds (x := ((analyticOrderAt L₄ ρ).toNat : ℂ))).mul
          (tendsto_fourier_interval_zero hTpos (hLog_int0 ρ hρ))
        simpa using hterm
      have hmul := (tendsto_const_nhds (x := (1 / (2 * (Real.pi : ℂ))))).mul hs
      simpa using hmul
    simpa [E_FT] using h1.add h2
  have hEtail_lim : 𝒪              E_tail 𝒸            (nhds 0) := by
    have hsum0 : (0 : ℂ) = ∑ _ρ ∈ S_seg, (0 : ℂ) := by simp
    dsimp [E_tail]
    rw [hsum0]
    refine tendsto_finsetSum S_seg fun ρ _ ↦ ?_
    have hterm := (tendsto_const_nhds (x := ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ)).mul
      (tendsto_pole_tail_zero hTpos ρ.im)
    simpa using hterm
  have herr_lim : 𝒪              (fun x : ℝ ↦ E_FT x + E_tail x) 𝒸            (nhds 0) := by
    simpa using hEFT_lim.add hEtail_lim
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp herr_lim) (1 / 5) (by norm_num)
  -- Step 8: Specialize to x = k + δ_shift for sufficiently large k : ℕ
  have hev_k : ∀ᶠ k : ℕ in 𝒸           , max X₀ X₁ ≤ (k : ℝ) + δ_shift := by
    have hten : 𝒪              (fun k : ℕ ↦ (k : ℝ) + δ_shift) 𝒸            𝒸            :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact hten.eventually (𝕃                          (max X₀ X₁))
  filter_upwards [hev_k] with k hk
  let x : ℝ := (k : ℝ) + δ_shift
  have hx0 : X₀ ≤ x := (le_max_left _ _).trans hk
  have hx1 : X₁ ≤ x := (le_max_right _ _).trans hk
  have hin := hineq_x x hx0
  have herr_small : ‖E_FT x + E_tail x‖ < 1 / 5 := by
    simpa [dist_zero_right] using hX₁ x hx1
  have herr_re : |ε_sign * (E_FT x + E_tail x).re| < 1 / 5 := by
    have hε1 : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [abs_mul, hε1, one_mul]
    exact lt_of_le_of_lt (𝓐                      _) herr_small
  have hre_split : (E_FT x - MainSum x + E_tail x).re = (E_FT x + E_tail x).re - (MainSum x).re := by
    simp; ring
  rw [hre_split] at hin
  have hmain_eq := sum_S_seg_re hT S_all Z hS_mem hS_complete hZ x
  have hv_eq : ∀ g : ℝ,
      (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ) =
        𝒞           ((g : ℂ) * (x : ℂ) * Complex.I) := by
    intro g
    rw [Circle.coe_pow, Circle.coe_exp, Circle.coe_exp, ← 𝕞                  , ← 𝒾              ]
    congr 1
    dsimp [x]
    push_cast
    ring
  have hS_eq :
      (∑ g ∈ Z,
        let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2))) =
      (MainSum x).re / 2 := by
    have h1 : (MainSum x).re = 2 * ∑ g ∈ Z,
        let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2)) := by
      rw [hmain_eq]
      congr 1
      refine 𝒿                rfl fun g _ ↦ ?_
      dsimp only
      rw [hv_eq g]
    linarith
  rw [hS_eq]
  have herr_ub : ε_sign * (E_FT x + E_tail x).re < 1 / 5 := (abs_lt.mp herr_re).2
  linarith


/- Section 5: Unified contradiction (both signs) + prime-power reduction + final theorem -/

lemma trig_sin_bound {g T : ℝ} (hg : 0 < g) (hT : 0 < T) (hle : g ≤ T) :
    0 ≤ (1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2) ∧
    (1 ≤ g → g ≤ T / 2 →
      1 / (8 * T) ≤ (1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2)) := by
  have h0 : 0 ≤ g / T := div_nonneg hg.le hT.le
  have h1 : g / T ≤ 1 := (div_le_one hT).mpr hle
  have hp : g / T ≤ Real.pi / 2 := by linarith [𝔜               ]
  have hsin : (g / T) / 2 ≤ 𝒹        (g / T) := by
    have hcoef : (1 : ℝ) / 2 ≤ 2 / Real.pi :=
      (le_div_iff₀ 𝓘          ).mpr (by linarith [𝖈              ])
    exact (show (g / T) / 2 ≤ 2 / Real.pi * (g / T) by
      nlinarith [mul_le_mul_of_nonneg_right hcoef h0]).trans (Real.mul_le_sin h0 hp)
  have hden : 0 < (1 : ℝ) / 4 + g ^ 2 := by positivity
  have hsin_nn : 0 ≤ 𝒹        (g / T) := by linarith
  refine ⟨div_nonneg (mul_nonneg (by linarith) (mul_nonneg hg.le hsin_nn)) hden.le, ?_⟩
  intro hg1 hhalf
  apply (le_div_iff₀ hden).mpr
  calc 1 / (8 * T) * (1 / 4 + g ^ 2)
      ≤ (1 / 2) * (g * ((g / T) / 2)) := by
        field_simp
        nlinarith [sq_nonneg (g - 1)]
    _ ≤ (1 - g / T) * (g * 𝒹        (g / T)) := by
        apply mul_le_mul _ _ (by positivity) (by linarith)
        · have ht : g / T ≤ 1 / 2 := (div_le_iff₀ hT).mpr (by linarith)
          linarith
        · exact mul_le_mul_of_nonneg_left hsin hg.le

theorem unified_contradiction {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in 𝒸           , -C * (𝒣         n / 𝒜        n) ≤ ε_sign * J_sum n) :
    False := by
  classical
  have hε_sq : ε_sign * ε_sign = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hzf, ℓ, hℓ_diff, hℓ_exp, hℓ_int, hℓ_eq⟩ := pillar1_landau hε hC hbound
  obtain ⟨C_sum, hCsum⟩ := pillar2_zero_sum_bound hzf
  let C_sum' : ℝ := max C_sum 0
  let A : ℝ := 8 * (C + 2 + C_sum' / 2)
  obtain ⟨T, Z, hT, hZ, hmass⟩ := pillar2_zero_count_lower hzf A
  have hTpos : 0 < T := by linarith
  let δ_shift : ℝ := ε_sign / T
  let w : ℝ → ℝ := fun g ↦ ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)
  let phase : (ℝ → Circle) → ℝ := fun z ↦
    ε_sign * ∑ g ∈ Z,
      let v := (z g : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
      w g * ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2))
  have hc : Continuous phase := by dsimp only [phase]; fun_prop
  have hatOne : C + 1 < phase 1 := by
    have hr (r : ℝ) : (Circle.exp r : ℂ).re = 𝒻        r := ĥ                           r
    have hi (r : ℝ) : (Circle.exp r : ℂ).im = 𝒹        r := Ħ                           r
    have hphase1 : phase 1 = ∑ g ∈ Z,
        w g * ((1 - g / T) * (g * 𝒹        (g / T) + ε_sign * 𝒻        (g / T) / 2) /
          (1 / 4 + g ^ 2)) := by
      dsimp only [phase]
      rw [𝓔             ]
      refine 𝒿                rfl fun g _ ↦ ?_
      simp only [Pi.one_apply, Circle.coe_one, one_mul, hr, hi]
      have hcos : 𝒻        (g * δ_shift) = 𝒻        (g / T) := by
        dsimp [δ_shift]
        rcases hε with rfl | rfl
        · congr 1; ring
        · rw [show g * (-1 / T) = -(g / T) by ring, 𝖙           ]
      have hsin : 𝒹        (g * δ_shift) = ε_sign * 𝒹        (g / T) := by
        dsimp [δ_shift]
        rcases hε with rfl | rfl
        · rw [one_mul]; congr 1; ring
        · rw [show g * (-1 / T) = -(g / T) by ring, Real.sin_neg]; ring
      rw [hcos, hsin]
      have hlin : ε_sign * (𝒻        (g / T) / 2 + g * (ε_sign * 𝒹        (g / T))) =
          g * 𝒹        (g / T) + ε_sign * 𝒻        (g / T) / 2 := by
        calc ε_sign * (𝒻        (g / T) / 2 + g * (ε_sign * 𝒹        (g / T)))
            = (ε_sign * ε_sign) * (g * 𝒹        (g / T)) + ε_sign * 𝒻        (g / T) / 2 := by ring
          _ = g * 𝒹        (g / T) + ε_sign * 𝒻        (g / T) / 2 := by rw [hε_sq, one_mul]
      calc ε_sign * (w g * ((1 - g / T) * (𝒻        (g / T) / 2 + g * (ε_sign * 𝒹        (g / T))) /
              (1 / 4 + g ^ 2)))
          = w g * ((1 - g / T) * (ε_sign * (𝒻        (g / T) / 2 + g * (ε_sign * 𝒹        (g / T)))) /
              (1 / 4 + g ^ 2)) := by ring
        _ = w g * ((1 - g / T) * (g * 𝒹        (g / T) + ε_sign * 𝒻        (g / T) / 2) /
              (1 / 4 + g ^ 2)) := by rw [hlin]
    rw [hphase1]
    have hpt : ∀ g ∈ Z,
        w g * ((1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2)) -
          (1 / 2) * (w g / (1 / 4 + g ^ 2)) ≤
        w g * ((1 - g / T) * (g * 𝒹        (g / T) + ε_sign * 𝒻        (g / T) / 2) /
          (1 / 4 + g ^ 2)) := by
      intro g hg
      obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hg
      have hw_nn : 0 ≤ w g := by dsimp [w]; positivity
      have hden_pos : 0 < (1 : ℝ) / 4 + g ^ 2 := by positivity
      have h1_nn : 0 ≤ 1 - g / T := sub_nonneg.mpr ((div_le_one hTpos).mpr hgle)
      have h1_le : 1 - g / T ≤ 1 := by linarith [div_nonneg hg0.le hTpos.le]
      have hcos_ge : -1 / 2 ≤ ε_sign * 𝒻        (g / T) / 2 := by
        have h1 : |ε_sign * 𝒻        (g / T)| ≤ 1 := by
          rw [abs_mul, hε_abs, one_mul]; exact Real.abs_cos_le_one _
        linarith [(abs_le.mp h1).1]
      have hterm_ge : -(1 / 2 : ℝ) ≤ (1 - g / T) * (ε_sign * 𝒻        (g / T) / 2) := by
        calc -(1 / 2 : ℝ)
            ≤ (1 - g / T) * (-1 / 2) := by nlinarith
          _ ≤ (1 - g / T) * (ε_sign * 𝒻        (g / T) / 2) :=
              mul_le_mul_of_nonneg_left hcos_ge h1_nn
      have hdiv_ge := div_le_div_of_nonneg_right hterm_ge hden_pos.le
      have hmul_ge := mul_le_mul_of_nonneg_left hdiv_ge hw_nn
      have halg :
          w g * ((1 - g / T) * (g * 𝒹        (g / T) + ε_sign * 𝒻        (g / T) / 2) /
            (1 / 4 + g ^ 2)) =
          w g * ((1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2)) +
          w g * ((1 - g / T) * (ε_sign * 𝒻        (g / T) / 2) / (1 / 4 + g ^ 2)) := by ring
      rw [halg]
      have hneg_alg : -(1 / 2) * (w g / (1 / 4 + g ^ 2)) = w g * (-(1 / 2) / (1 / 4 + g ^ 2)) := by ring
      linarith
    have hsum_ge :
        (∑ g ∈ Z, w g * ((1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2))) -
          (1 / 2) * (∑ g ∈ Z, w g / (1 / 4 + g ^ 2)) ≤
        ∑ g ∈ Z, w g * ((1 - g / T) * (g * 𝒹        (g / T) + ε_sign * 𝒻        (g / T) / 2) /
          (1 / 4 + g ^ 2)) := by
      have h1 := 𝓃                 hpt
      rw [𝓧                     , ← 𝓔             ] at h1
      exact h1
    let Z_mid : Finset ℝ := Z.filter (fun g ↦ 1 ≤ g ∧ g ≤ T / 2)
    have hpos_ge : (∑ g ∈ Z_mid, w g) / (8 * T) ≤
        ∑ g ∈ Z, w g * ((1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2)) := by
      have h1 : (∑ g ∈ Z_mid, w g) / (8 * T) ≤
          ∑ g ∈ Z_mid, w g * ((1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2)) := by
        rw [𝔀             ]
        refine 𝓃                 fun g hg ↦ ?_
        obtain ⟨hgZ, hg1, hg2⟩ := 𝒦.mp                 hg
        obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hgZ
        have hh := (trig_sin_bound hg0 hTpos hgle).2 hg1 hg2
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_left hh (by dsimp [w]; positivity : 0 ≤ w g)
      have h2 : ∑ g ∈ Z_mid, w g * ((1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2)) ≤
          ∑ g ∈ Z, w g * ((1 - g / T) * (g * 𝒹        (g / T)) / (1 / 4 + g ^ 2)) := by
        apply 𝒵                                     (ń                    _ _)
        intro g hg _
        obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hg
        exact mul_nonneg (by dsimp [w]; positivity) (trig_sin_bound hg0 hTpos hgle).1
      exact h1.trans h2
    have hneg_le : ∑ g ∈ Z, w g / (1 / 4 + g ^ 2) ≤ C_sum' :=
      (hCsum T Z hT hZ).trans (le_max_left _ _)
    have hmass_div : C + 2 + C_sum' / 2 < (∑ g ∈ Z_mid, w g) / (8 * T) := by
      rw [lt_div_iff₀ (by positivity : 0 < 8 * T)]
      dsimp [A, Z_mid, w] at hmass ⊢
      linarith
    linarith
  let a : ℝ → Circle := fun g ↦ Circle.exp g
  have hrec := mapClusterPt_one_atTop_pow a
  have hnear : {z : ℝ → Circle | C + 1 < phase z} ∈ 𝓝 (1 : ℝ → Circle) :=
    hc.continuousAt.eventually (lt_mem_nhds hatOne)
  have hoften := (mapClusterPt_iff_frequently.mp hrec) _ hnear
  have htail := pillar3_fejer_bound hε hC hbound hzf ℓ hℓ_diff hℓ_exp hℓ_int hℓ_eq hT Z hZ δ_shift
  obtain ⟨k, hlo, hhi⟩ := (hoften.and_eventually htail).exists
  have hphase_eq : phase (a ^ k) =
      ε_sign * ∑ g ∈ Z,
        let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2)) := by
    dsimp only [phase, a, w]
    simp only [Pi.pow_apply]
  change C + 1 < phase (a ^ k) at hlo
  rw [hphase_eq] at hlo
  exact not_lt_of_ge hhi hlo

/-- The number of primes `p ≤ n` that are primes with `(2/p) = 1`. -/
def cntR (n : ℕ) : ℕ :=
  ((𝒭            (n + 1)).filter (fun p => p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7))).card

/-- The number of primes `p ≤ n` that are primes with `(2/p) = -1`. -/
def cntN (n : ℕ) : ℕ :=
  ((𝒭            (n + 1)).filter (fun p => p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5))).card

lemma weighted_prime_power_race (n : ℕ) :
    let oddSquares := (𝓛            n.sqrt).filter (fun p ↦ p % 2 = 1)
    |J_sum n - ((cntR n : ℝ) - cntN n) - (oddSquares.card : ℝ) / 2|
      ≤ (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ) := by
  let S (a : ℕ) := (𝓛            n).filter fun p ↦ p ^ a ≤ n
  let w (a : ℕ) := ∑ p ∈ S a, (χ₃ (p : ZMod 8) : ℝ) ^ a / a
  let L := Nat.log 2 n
  let U := (𝓛            n.sqrt).filter fun p ↦ p % 2 = 1
  let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  change |(∑ j ∈ 𝒭            L, w (j + 1)) -
    ((cntR n : ℝ) - cntN n) - (U.card : ℝ) / 2| ≤ (R : ℝ) * L
  have hχ (p : ℕ) : (χ₃ (p : ZMod 8) : ℝ) =
      (if p % 8 = 1 ∨ p % 8 = 7 then 1 else 0) - (if p % 8 = 3 ∨ p % 8 = 5 then 1 else 0) := by
    rw [χ₃_nat_eq_if_mod_three]
    split_ifs <;> norm_num <;> omega
  have hcountR : (cntR n : ℝ) =
      ∑ p ∈ 𝓛            n, if p % 8 = 1 ∨ p % 8 = 7 then 1 else 0 := by
    rw [𝔘               ]
    unfold cntR
    congr 2
    ext p
    simp only [𝒦                , 𝓍               , 𝓏               , 𝖎              ]
    tauto
  have hcountN : (cntN n : ℝ) =
      ∑ p ∈ 𝓛            n, if p % 8 = 3 ∨ p % 8 = 5 then 1 else 0 := by
    rw [𝔘               ]
    unfold cntN
    congr 2
    ext p
    simp only [𝒦                , 𝓍               , 𝓏               , 𝖎              ]
    tauto
  have h₁ : w 1 = (cntR n : ℝ) - cntN n := by
    have hs : S 1 = 𝓛            n := by
      ext p
      simp [S, 𝓏               ]
      tauto
    simp only [w, hs, pow_one, Nat.cast_one, div_one, hχ, 𝓧                     ]
    rw [hcountR, hcountN]
  have h₂ : w 2 = (U.card : ℝ) / 2 := by
    have hs : S 2 = 𝓛            n.sqrt := by
      ext p
      simp only [S, 𝒦                , 𝓏               , 𝖛           ]
      constructor
      · rintro ⟨⟨_, hprime⟩, hpow⟩
        exact ⟨hpow, hprime⟩
      · rintro ⟨hpow, hprime⟩
        exact ⟨⟨(𝖛.mpr            hpow).trans (Nat.sqrt_le_self n), hprime⟩, hpow⟩
    dsimp only [w, U]
    rw [hs, ← 𝔀             ]
    congr 1
    rw [← 𝔘                (R := ℝ)]
    refine 𝒿                rfl fun p _ ↦ ?_
    rw [hχ]
    split_ifs <;> norm_num <;> omega
  have vanish (a : ℕ) (ha : L < a) : w a = 0 := by
    apply 𝕣                 
    intro p hp
    obtain ⟨hp, hpow⟩ := 𝒦.mp                 hp
    obtain ⟨_, hprime⟩ := 𝓏.mp                hp
    have hh := 𝕪                    (by decide : 1 < 2)
      ((𝕳                   hprime.two_le a).trans hpow)
    exact (not_lt_of_ge hh ha).elim
  have splitSum : (∑ j ∈ 𝒭            L, w (j + 1)) =
      w 1 + w 2 + ∑ j ∈ 𝒭            L, w (2 + j + 1) := by
    calc _ = ∑ j ∈ 𝒭            (L + 2), w (j + 1) := by
          rw [𝕛                   ]
          have hz : ∑ j ∈ 𝒭            2, w (L + j + 1) = 0 :=
            𝕣                  fun j _ ↦ vanish _ (by omega)
          rw [hz, add_zero]
      _ = _ := by
          rw [Nat.add_comm L 2, 𝕛                   ]
          simp [𝓙                    ]
  have tail (a : ℕ) (ha : 3 ≤ a) : |w a| ≤ (R : ℝ) := by
    have hsize : (S a).card ≤ R := by
      calc (S a).card ≤ (𝓚          1 R).card := by
            apply Ň                  
            intro p hp
            obtain ⟨hp, hpow⟩ := 𝒦.mp                 hp
            obtain ⟨_, prime⟩ := 𝓏.mp                hp
            have cube : p ^ 3 ≤ n := (𝓠                    prime.pos ha).trans hpow
            have hc : (p : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast cube
            have hc' := 𝔗                 (by positivity) hc (by norm_num : 0 ≤ (1 / 3 : ℝ))
            rw [← Real.rpow_natCast_mul (by positivity)] at hc'
            norm_num at hc'
            exact 𝔍.mpr              ⟨prime.one_le, (Nat.le_floor_iff (by positivity)).2 hc'⟩
        _ = R := by simp
    calc |w a| ≤ ∑ p ∈ S a, |(χ₃ (p : ZMod 8) : ℝ) ^ a / a| := 𝕆                         _ _
      _ ≤ ∑ _p ∈ S a, (1 : ℝ) := by
          refine 𝓃                 fun p _ ↦ ?_
          have hz : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
          rw [abs_div, abs_pow, abs_of_pos hz, div_le_iff₀ hz, one_mul]
          have hh : |(χ₃ (p : ZMod 8) : ℝ)| ≤ 1 := by
            rw [hχ]
            split_ifs <;> norm_num
          have ht := pow_le_pow_left₀ (abs_nonneg _) hh a
          simpa using ht.trans (by simpa using (show (1 : ℝ) ≤ a by exact_mod_cast (show 1 ≤ a by omega)))
      _ ≤ (R : ℝ) := by simpa using (show ((S a).card : ℝ) ≤ R by exact_mod_cast hsize)
  rw [splitSum, ← h₁, ← h₂]
  have he : w 1 + w 2 + ∑ j ∈ 𝒭            L, w (2 + j + 1) - w 1 - w 2 =
      ∑ j ∈ 𝒭            L, w (2 + j + 1) := by abel
  rw [he]
  calc _ ≤ ∑ j ∈ 𝒭            L, |w (2 + j + 1)| := 𝕆                         _ _
    _ ≤ ∑ _j ∈ 𝒭            L, (R : ℝ) := 𝓃                 fun j _ ↦ tail _ (by omega)
    _ = (R : ℝ) * L := by simp [mul_comm]

lemma prime_race_budget :
    ∀ᶠ n : ℕ in 𝒸           , 1 < n ∧
      (n.sqrt.primeCounting : ℝ) / 2 ≤ 3 * (𝒣         n / 𝒜        n) ∧
      (n : ℝ) ^ (1 / 3 : ℝ) * (Nat.log 2 n : ℝ) ≤ 𝒣         n / 𝒜        n := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := (Real.tendsto_sqrt_atTop.comp hn).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have ht := hn.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 6)).bound
       (𝓷            (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [hp, ht, eventually_gt_atTop 1] with n hp ht hn'
  have n0 : (0 : ℝ) ≤ n := by positivity
  have hl : 0 < 𝒜        n := 𝓷            (by exact_mod_cast hn')
  have hl2 : 0 < 𝒜        2 := 𝓷            (by norm_num)
  have hs := 𝓀                (n : ℝ)
  have h4 : 𝒜        4 ≤ 2 := by
    have h := 𝓇                          (by norm_num : (0 : ℝ) < 2)
    have hr : 𝒜        (4 : ℝ) = 2 * 𝒜        2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓶           ]; norm_num
    linarith
  refine ⟨hn', ?_, ?_⟩
  · change (Nat.primeCounting ⌊𝒣         (n : ℝ)⌋₊ : ℝ) ≤
      (𝒜        4 + 1) * 𝒣         n / 𝒜        (𝒣         n) at hp
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, 𝕍             n0] at hp
    have hh := (le_div_iff₀ (half_pos hl)).mp hp
    rw [← mul_div_assoc, le_div_iff₀ hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) hs]
  · have hp3 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h16 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
    change ‖𝒜        (n : ℝ) ^ (2 : ℝ)‖ ≤ 𝒜        2 * ‖(n : ℝ) ^ (1 / 6 : ℝ)‖ at ht
    rw [Real.rpow_two, 𝒢                   (sq_nonneg _), 𝒢                   h16] at ht
    have hlog := Real.natLog_le_logb n 2
    rw [Real.logb] at hlog
    push_cast at hlog
    rw [le_div_iff₀ hl2] at hlog
    have hprod : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = 𝒣         n := by
      rw [← 𝓰             (by positivity : (0 : ℝ) < n), show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num,
        ← 𝔶                ]
    apply (le_div_iff₀ hl).mpr
    apply (mul_le_mul_iff_left₀ hl2).mp
    nlinarith only [mul_le_mul_of_nonneg_right ht hp3,
      mul_le_mul_of_nonneg_right hlog (mul_nonneg hp3 hl.le), hprod,
      congrArg (fun x : ℝ ↦ x * 𝒜        2) hprod]

lemma prime_race_correction :
    ∀ᶠ n : ℕ in 𝒸           ,
      let D := (cntR n : ℝ) - cntN n
      let s := 𝒣         n / 𝒜        n;
      -s ≤ J_sum n - D ∧ J_sum n - D ≤ 4 * s := by
  filter_upwards [prime_race_budget] with n hn
  obtain ⟨_, hs, ht⟩ := hn
  let D := (cntR n : ℝ) - cntN n
  let s := 𝒣         n / 𝒜        n
  let Q := (𝓛            n.sqrt).filter (fun p ↦ p % 2 = 1)
  change -s ≤ J_sum n - D ∧ J_sum n - D ≤ 4 * s
  change (_ : ℝ) ≤ 3 * s at hs
  change _ ≤ s at ht
  have hb := weighted_prime_power_race n
  change |J_sum n - D - (Q.card : ℝ) / 2| ≤ (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * Nat.log 2 n at hb
  have hf := 𝓜            (𝒩                (𝓈               n) (1 / 3 : ℝ))
  have he := hb.trans ((mul_le_mul_of_nonneg_right hf (𝓈               (Nat.log 2 n))).trans ht)
  have hq : (Q.card : ℝ) ≤ n.sqrt.primeCounting := by
    exact_mod_cast (ň                     _ _).trans (Nat.primesLE_card_eq_primeCounting n.sqrt).le
  have ⟨hlo, hhi⟩ := abs_le.mp he
  constructor <;> linarith [𝓈               (α := ℝ) Q.card]

lemma J_sum_pos_frequently :
    ∀ N : ℕ, ∃ n ≥ N, 4 * (𝒣         n / 𝒜        n) < J_sum n := by
  intro N
  by_contra h
  have hbound : ∀ᶠ n : ℕ in 𝒸           ,
      -(4 : ℝ) * (𝒣         n / 𝒜        n) ≤ (-1 : ℝ) * J_sum n := by
    filter_upwards [𝕃                          N] with n hn
    have hle : J_sum n ≤ 4 * (𝒣         n / 𝒜        n) := le_of_not_gt fun hgt ↦ h ⟨n, hn, hgt⟩
    linarith
  exact unified_contradiction (Or.inr rfl) (by norm_num) hbound


lemma sum_nth_prime_eq (g : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ 𝒭            (𝔿         𝓱         m), g (Nat.nth 𝓱         i) =
      ∑ p ∈ (𝒭            m).filter 𝓱        , g p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [𝖕             , Ŀ                   , Ņ                   ]
    by_cases hm : 𝓱         m
    · rw [if_pos hm, if_pos hm, 𝓙                    , ih, Nat.nth_count hm,
        Ļ                 (by simp), add_comm]
    · rw [if_neg hm, if_neg hm, add_zero, ih]

lemma a61_eq (x : ℕ) :
    OMA.S_oeis_a321861.a (𝔿         𝓱         (x + 1)) = (cntN x : ℤ) - cntR x := by
  unfold OMA.S_oeis_a321861.a
  rw [sum_nth_prime_eq]
  have hsplit : ∀ p : ℕ, OMA.S_oeis_a321861.chi8Neg p =
      (if p % 8 = 3 ∨ p % 8 = 5 then 1 else 0) - (if p % 8 = 1 ∨ p % 8 = 7 then 1 else 0) := by
    intro p
    unfold OMA.S_oeis_a321861.chi8Neg
    split_ifs <;> omega
  simp only [hsplit, 𝓧                     , 𝔘               , ņ                   ]
  unfold cntN cntR
  push_cast
  rfl

end StrategyA

theorem OMA.solution : type_of% @OMA.S_oeis_a321861.main := by
  obtain ⟨K, hK⟩ := 𝓾.mp                       StrategyA.prime_race_correction
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨x, hx, h⟩ := StrategyA.J_sum_pos_frequently (max K (Nat.nth 𝓱         m))
  have hc := (hK x (le_trans (le_max_left ..) hx)).2
  have hs : 0 ≤ 𝒣         x / 𝒜        x :=
    div_nonneg (𝓀                _) (Real.log_natCast_nonneg x)
  have hD : (StrategyA.cntN x : ℝ) < StrategyA.cntR x := by linarith
  have hcount : m < 𝔿         𝓱         (x + 1) := by
    have hle : Nat.nth 𝓱         m + 1 ≤ x + 1 := by
      have := le_trans (le_max_right ..) hx; omega
    have h1 : 𝔿         𝓱         (Nat.nth 𝓱         m + 1) = m + 1 := by
      rw [𝖕             , Nat.count_nth_of_infinite Nat.infinite_setOf_prime,
        if_pos (Nat.prime_nth_prime m)]
    have h2 := Nat.count_monotone 𝓱         hle
    omega
  refine ⟨𝔿         𝓱         (x + 1), ⟨by omega, ?_⟩, hcount⟩
  rw [StrategyA.a61_eq]
  have : (StrategyA.cntN x : ℤ) < StrategyA.cntR x := by exact_mod_cast hD
  linarith
