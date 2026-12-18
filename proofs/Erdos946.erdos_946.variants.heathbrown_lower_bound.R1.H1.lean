import OMAReductions.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1
import Mathlib
open Complex renaming ofReal_re → 𝕊,log → 𝕓,continuous_re → 𝕬,ofReal_mul → 𝕼,Gamma → ă,ofReal_tsum → ĩ,ofReal_sub → Ī,ofReal_log → ī,ofReal_im → Ĭ,ofReal_cpow → ĭ,log_ofReal_re → Į,log_exp → į,hasDerivAt_GammaIntegral → İ,ext → ı,cpow_zero → Ĳ,continuous_ofReal → ĳ,Gamma_ofReal → Ĵ,Gamma_eq_integral → ĵ
open Filter renaming Tendsto → 𝓌,tendsto_atTop_atTop → Ŋ,eventually_atTop → ŋ
open Finset renaming sum_congr → 𝒥,mul_sum → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒯,sum_le_sum → 𝒲,sum_range_succ → 𝒳,mem_powerset → 𝒻,sum_sub_distrib → 𝒿,prod_insert → 𝓉,induction_on → 𝓍,prod_pos → 𝓑,sum_insert → 𝓘,mem_filter → 𝓙,dvd_prod_of_mem → 𝓚,prod_one_add → 𝓜,card_le_card → 𝓧,sum_empty → 𝓩,sum_filter → 𝓰,prod_const → 𝓱,prod_div_distrib → 𝓹,card_union_of_disjoint → 𝓿,sum_add_distrib → 𝔀,sum_comm → 𝔅,prod_congr → 𝔉,Icc → 𝔍,sum_const → 𝔎,sum_bij → 𝔓,mem_Ioc → 𝔔,Ioc → 𝔗,univ → 𝔙,filter_subset → 𝔛,filter_insert → 𝔜,disjoint_left → 𝔞,prod_nonneg → 𝔥,card_image_of_injOn → 𝔦,abs_sum_le_sum_abs → 𝔨,sum_mul → 𝔶,prod_eq_zero → 𝔾,sum_filter_add_sum_filter_not → 𝕀,sum_nonneg → 𝕎,sum_image → 𝕕,mem_sdiff → 𝕖,prod_dvd_prod_of_subset → 𝕗,card_image_of_injective → 𝕘,sum_div → 𝕝,mem_Icc → 𝕞,le_sup → 𝕢,prod_mul_distrib → 𝕥,prod_inv_distrib → 𝕦,range → 𝕫,sum_singleton → 𝕴,single_le_sum → 𝕵,prod_le_prod → 𝕺,card_biUnion → 𝕻,sum_mul_sum → 𝖀,sum_sigma' → 𝖎,sum_nonpos → 𝖏,prod_empty → 𝖐,card_range → 𝖑,sum_union → 𝖔,sum_sdiff → 𝖕,sum_boole → 𝖖,mem_range → 𝖗,card_univ → 𝖘,card_pos → 𝖝,sum_range_sub' → Ķ,sum_product' → ķ,sum_map → ĸ,sum_eq_single → Ĺ,sum_Ico_add' → ĺ,prod_union → Ļ,prod_sdiff → ļ,prod_le_prod' → Ľ,prod_eq_one → ľ,mem_map → Ŀ,mem_coe → ŀ,mem_biUnion → Ł,filter_comm → ł,disjoint_filter → Ń,card_union_le → ń,card_product → Ņ,card_le_card_of_injOn → ņ,card_insert_of_notMem → Ň,card_bij → ň,card_biUnion_le → ŉ
open Function renaming Injective → 𝔑,comp_apply → 𝔷,comp → 𝖜,support → Ħ,mem_support → ħ
open MeasureTheory renaming IntegrableOn → 𝒬,Integrable → 𝓡,setIntegral_congr_fun → 𝓦,setIntegral_mono_on → 𝓨,ae_restrict_mem → 𝓴,volume → 𝔁,integral_Ioi_of_hasDerivAt_of_nonneg' → 𝔘,integrableOn_Ioi_deriv_of_nonneg' → 𝔟,integral_const_mul → 𝔵,Ioi_ae_eq_Ici → 𝕄,integral_add → 𝕌,setIntegral_indicator → Ĕ,setIntegral_congr_set → ĕ,integral_tsum_of_summable_integral_norm → Ė,integral_neg → ė,integral_Ioi_of_hasDerivAt_of_tendsto' → Ę,integrableOn_indicator_iff → ę,ae_eq_set_inter → Ě
open MeasureTheory.Integrable renaming const_mul → 𝔢,mono → 𝔫,mono' → 𝕶
open MeasureTheory.IntegrableOn renaming union → 𝔡,mono_set → 𝕭
open Nat renaming Prime → 𝒢,dvd_of_mem_divisors → 𝒩,prime_of_mem_primeFactors → 𝒱,prod_primeFactors_of_squarefree → 𝒴,mul_div_cancel' → 𝒹,dvd_of_mem_primeFactors → 𝒽,cast_nonneg → 𝓁,lt_floor_add_one → 𝓆,factorial → 𝓇,squarefree_iff_prime_squarefree → 𝓈,primeFactors_mul → 𝓊,modEq_zero_iff_dvd → 𝓋,le_of_dvd → 𝓎,Primes → 𝓏,div_dvd_of_dvd → 𝓒,mem_primeFactors → 𝓓,coprime_primes → 𝓢,le_floor → 𝓥,cast_one → 𝓫,mem_divisors → 𝓯,eq_of_mul_eq_mul_left → 𝓲,floor_le → 𝓵,floor_natCast → 𝓶,mod_eq_of_lt → 𝓽,le_induction → 𝓾,squarefree_mul → 𝔇,le_ceil → 𝔏,eq_of_mul_eq_mul_right → 𝔐,ceil_lt_add_one → 𝔒,cast_ofNat → 𝔩,eq_zero_or_pos → 𝔪,nonempty_primeFactors → 𝔭,mul_pos → 𝔮,ceil_mono → 𝔯,mul_div_cancel_left → 𝔱,le_mul_of_pos_right → 𝔲,primeFactors_mono → 𝔸,pos_of_dvd_of_pos → 𝔹,div_le_div_right → 𝕁,div_mul_le_self → 𝕆,mod_lt → 𝕏,add_sub_cancel → 𝕐,sqrt → 𝕙,sub_self → 𝕚,cast_add → 𝕛,range_eq_Icc_zero_sub_one → 𝕟,div_add_mod → 𝕡,prime_dvd_prime_iff_eq → 𝕤,cast_prod → 𝕮,gcd_pos_of_pos_left → 𝕳,cast_sub → 𝕷,dvd_add_iff_right → 𝕿,zero_le → 𝖂,lt_ceil → 𝖃,div_pos → 𝖄,primeFactors_one → 𝖉,mul_le_mul_right → 𝖊,chineseRemainder → 𝖋,add_right_cancel → 𝖌,mul_le_mul_left → 𝖓,coprime_of_dvd → 𝖛,lt_succ_of_lt → Ā,lt_succ_of_le → ā,gcd_dvd_right → Ă,mul_mod_left → Ą,le_floor_iff → ą,gcd_dvd_left → Ć,floor_eq_iff → ć,mod_add_div → Ĉ,mul_div_le → Ċ,prime_two → Ď,cast_pow → Ē,cast_mul → ē,mul_add → ĝ,lcm_dvd → Ğ,dvd_gcd → ğ
open Nat.Coprime renaming prod_right → 𝓐,pow_right → 𝕠
open Real renaming log → 𝒜,exp → 𝒞,log_le_log → 𝒦,log_nonneg → 𝒰,sqrt → 𝒵,rpow_pos_of_pos → 𝒶,log_le_sub_one_of_pos → 𝒷,add_one_le_exp → 𝒸,log_pos → 𝒾,eulerMascheroniConstant → 𝓀,exp_pos → 𝓂,log_le_iff_le_exp → 𝓃,rpow_le_rpow_of_exponent_le → 𝓅,norm_eq_abs → 𝓔,exp_le_exp → 𝓗,log_rpow → 𝓛,rpow_natCast → 𝓠,log_div → 𝓣,tendsto_log_atTop → 𝓪,rpow_neg → 𝓬,rpow_nonneg → 𝓭,exp_nat_mul → 𝓮,rpow_def_of_pos → 𝓳,rpow_add → 𝓷,norm_of_nonneg → 𝓺,hasDerivAt_exp → 𝓻,exp_add → 𝔄,rpow_one → 𝔈,sqrt_le_sqrt → 𝔊,log_mul → 𝔖,one_le_rpow → 𝔚,measurable_log → 𝔣,log_pow → 𝔤,exp_one_lt_d9 → 𝔧,sum_le_exp_of_nonneg → 𝔬,le_log_iff_exp_le → 𝔳,log_lt_log → 𝔴,rpow_le_one_of_one_le_of_nonpos → 𝕃,Gamma → 𝕍,exp_log → 𝕒,sqrt_eq_rpow → 𝕔,sqrt_pos → 𝕧,rpow_sub → 𝕨,log_sqrt → 𝕩,log_prod → 𝕪,sq_sqrt → 𝕯,exp_sub → 𝕰,exp_neg → 𝕱,continuousOn_log → 𝕹,log_le_rpow_div → 𝕾,measurable_exp → 𝖆,hasDerivAt_log → 𝖇,continuous_exp → 𝖈,mul_self_sqrt → 𝖒,sqrt_le_left → 𝖙,rpow_le_rpow → 𝖚,sqrt_nonneg → 𝖟,rpow_mul → ĉ,log_exp → Č,dist_eq → č,pi_pos → đ,zero_rpow → Œ,volume_Icc → œ,tendsto_pow_log_div_mul_add_atTop → Ŕ,summable_one_div_nat_rpow → ŕ,summable_nat_rpow_inv → Ŗ,summable_nat_rpow → ŗ,summable_log_one_add_of_summable → Ř,sqrt_mul → ř,rpow_zero → Ś,rpow_neg_one → ś,rpow_le_rpow_of_nonpos → Ŝ,one_rpow → ŝ,one_lt_rpow_iff_of_pos → Ş,one_lt_exp_iff → ş,one_le_exp_iff → Š
open Set renaming mem_Ioi → 𝓖,uIcc_of_le → 𝓼,mem_Icc → 𝔂,Ioc_union_Ioi_eq_Ioi → 𝔰,InjOn → 𝕂,uIoc_of_le → 𝕣,indicator_of_notMem → 𝕲,mem_singleton_iff → 𝕽,mem_Ici → 𝖁,indicator_of_mem → 𝖅,mem_compl_iff → 𝖞,mem_image → ċ,mem_Ioo → ě,mem_Ioc → Ĝ
open ZMod renaming natCast_eq_zero_iff → 𝓸,natCast_zmod_val → 𝕸,val_natCast_of_lt → ō,val_lt → Ŏ,val → ŏ,natCast_eq_natCast_iff' → Ő,coe_mul_inv_eq_one → ő


-- Proof of Erdos946.erdos_946.variants.heathbrown_lower_bound.R1.H1
-- Seven-dimensional Richert weighted sieve with Selberg upper bound + Rankin trick,
-- exact CRT inclusion-exclusion + Buchstab telescoping, and 8 rational bins,
-- combined with the CRT progression and large-prime-square removal from upstream children.
-- Mertens block ported from PrimeNumberTheoremAnd (Apache-2.0, @marcusbuffett / Erdos694).
-- Upstream child reductions/proofs credited to their authors (@justusklocke-cloud et al.).

-- Port of the PrimeNumberTheoremAnd project contributors,
-- AlexKontorovich/PrimeNumberTheoremAnd at 55270df80721, Apache-2.0.
-- Mertens contributions include Terence Tao, A. J. Irving, Giuseppe Sorge,
-- Robby Sneiderman and Yan Yablonovskiy. The comparison uses the reciprocal product.
-- The last step inverts the standard prime product to match the target.
-- Credit: @marcusbuffett

section
open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

end

section
theorem Filter.EventuallyEq.iff_eventually {α : Type _} {β : Type _} {l : Filter α} {f g : α → β} : f =ᶠ[l] g ↔ ∀ᶠ (x : α) in l, f x = g x := by rfl

namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

end Real

section Issue1584
open MeasureTheory Set Filter Topology

private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => 𝒜        v * 𝒞        (-v)) (Ioi 0) := by
  rw [← 𝔰                        (zero_le_one' ℝ), integrableOn_union]
  constructor
  · 
    have hlog : IntegrableOn (fun v : ℝ => 𝒜        v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (𝔣.mul                   (𝖆.comp                   measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, 𝓔               , 𝓔               ]
      have h1 : |𝒞        (-v)| = 𝒞        (-v) := abs_of_pos (𝓂            _)
      have h2 : 𝒞        (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (𝒜        v), 𝓂            (-v)]
  · 
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * 𝒞        ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (𝔣.mul                   (𝖆.comp                   measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, 𝓔               , 𝓔               ]
      have hlogabs : |𝒜        v| = 𝒜        v :=
        abs_of_nonneg (𝒰               hv1)
      have hexpabs : |𝒞        (-v)| = 𝒞        (-v) := abs_of_pos (𝓂            _)
      rw [hlogabs, hexpabs]
      
      have hlogv : 𝒜        v ≤ v := (𝒷                          hvpos).trans (by linarith)
      
      have hvexp : v ≤ 2 * 𝒞        (v/2) := by
        have := 𝒸                   (v/2)
        nlinarith [𝓂            (v/2)]
      
      have hstep : 𝒜        v * 𝒞        (-v) ≤ 2 * 𝒞        (v/2) * 𝒞        (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (𝓂            _))
      have heq : 2 * 𝒞        (v/2) * 𝒞        (-v) = 2 * 𝒞        ((-1/2) * v) := by
        rw [mul_assoc, ← 𝔄           ]
        ring_nf
      rw [heq] at hstep
      exact hstep

private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), 𝒜        t * 𝒞        (-t) = deriv 𝕍          1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), 𝒜        t * 𝒞        (-t) with hI
  
  have h1 := İ                                (s := (1 : ℂ)) (by norm_num)
  
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(𝒜        t) * ↑(𝒞        (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(𝒜        t) * ↑(𝒞        (-t)))
        = ((𝒜        t * 𝒞        (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Ĳ                , one_mul, 𝕼                 ]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  
  have h2 : HasDerivAt ă             (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const 𝕬                    ).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact ĵ                         hz
  
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt 𝕍          I 1 := by
    have hcongr : (fun x : ℝ => (ă             ↑x).re) = 𝕍          := by
      funext x
      rw [Ĵ                   , 𝕊                ]
    rw [hcongr, 𝕊                ] at h3
    exact h3
  rw [← h4.deriv]

private theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), 𝒜        (𝒜        x) * x ^ (-s) =
      - 𝒜        (s - 1) + deriv 𝕍          1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * 𝒜        x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (𝒜        u - 𝒜        (s - 1)) * 𝒞        (-u) with hg_def
  
  have hf1 : f 1 = 0 := by simp [hf_def]
  
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply 𝕹.mono                    
    intro x hx
    simp only [mem_Ici] at hx
    simp only [𝖞                , 𝕽                    ]
    linarith
  
  have hft : Tendsto f atTop atTop := by
    apply 𝓌.const_mul_atTop              hs0
    exact 𝓪                     
  
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (𝖇                   hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact 𝔴               (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [ċ            , mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < 𝒜        x := 𝒾            hx
      positivity
    · intro hy
      refine ⟨𝒞        (y / (s - 1)), ?_, ?_⟩
      · exact ş.mpr                   (div_pos hy hs0)
      · rw [hf_def]
        simp only [Č           ]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [ċ            , mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ 𝒜        x := 𝒰               hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨𝒞        (y / (s - 1)), ?_, ?_⟩
      · exact Š.mpr                   (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Č           ]
        field_simp
  
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply 𝕹.mono                    
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [𝖞                , 𝕽                    ]
      linarith
    · exact (𝖈.comp                   continuous_neg).continuousOn
  
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => 𝒜        u * 𝒞        (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => 𝒜        (s - 1) * 𝒞        (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => 𝒜        u * 𝒞        (-u) - 𝒜        (s - 1) * 𝒞        (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (𝖇                   hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    
    have hinj : InjOn f (Ici 1) := hmono.injOn
    
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, 𝖜            , abs_of_pos hf'pos]
    ring
  
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv 𝕍          1 - 𝒜        (s - 1) := by
    have e1 : IntegrableOn (fun u => 𝒜        u * 𝒞        (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => 𝒜        (s - 1) * 𝒞        (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => 𝒜        u * 𝒞        (-u) - 𝒜        (s - 1) * 𝒞        (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (𝒜        u * 𝒞        (-u) - 𝒜        (s - 1) * 𝒞        (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), 𝒜        (𝒜        x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (𝒜        (𝒜        x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < 𝒜        x := 𝒾            hx
      have hlogne : 𝒜        x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [𝖜            , hf_def, hg_def, hf'_def]
      
      rw [𝔖            hs1ne hlogne]
      
      have hexp : 𝒞        (-((s - 1) * 𝒜        x)) = x ^ (-(s - 1)) := by
        rw [𝓳                    hxpos]
        ring_nf
      rw [hexp]
      
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← ś                 x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← 𝓷             hxpos]
        ring_nf
      rw [show (𝒜        (s - 1) + 𝒜        (𝒜        x) - 𝒜        (s - 1))
          = 𝒜        (𝒜        x) by ring]
      linear_combination 𝒜        (𝒜        x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring

end Issue1584

namespace Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (ą                (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact 𝓵            (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [𝕣              hab, Ĝ          ] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← ĺ                  ]
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (𝓵            (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [𝓆                    x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [𝒪             ]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact 𝓵            <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [𝒪             ]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact 𝓆                    _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [𝔀                     , sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩

theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (𝓁               _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (ŕ.mpr                              (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [𝕾                    (𝓁               _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← 𝓠                ]
        field_simp
        rw [mul_div_assoc, ← 𝕨             (mod_cast h.pos)]
        norm_num
        rw [𝓬             (𝓁               _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (𝓁               _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Ŕ                                      1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    𝒬                          (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact 𝔟                                               log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [𝔘                                                   log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Ď            ]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with 𝒢         p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with 𝒢         p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [𝒢.pow_minFac         (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with 𝒢         p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with 𝒢         p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with 𝒢         p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with 𝒢         p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Ē           , ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with 𝒢         p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]

theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←𝓛             (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩

noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (𝓥            (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (𝓥            (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← ė                         ]
      refine  𝓦                                   (by measurability) fun t ht ↦ ?_
      simp only [Ĝ          ] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (𝓥            (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [𝔂          ] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [𝔂          ] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    𝒬                          (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) 𝔁                    := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply 𝔢                                 
  refine 𝔟                                               ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [𝖁          ] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [𝓖          ] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)


private theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    𝒬                          (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) 𝔁                    := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply 𝔫                             (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [𝓴                             (by measurability)] with t ht
    simp only [𝓖          ] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    𝒬                          (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) 𝔁                    := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply 𝔫                             (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [𝓴                             (by measurability)] with t ht
    simp only [𝓖          ] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [𝓼              hx, 𝔂          ] at ht
    linarith
  · intro t ht
    rw [𝓼              hx, 𝔂          ] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [𝓼              hx, 𝔂          ] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [𝓼              hx, 𝔂          ] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) 𝔁                    2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [𝓼              hx, 𝔂          ] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (𝓥            (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (𝓥            (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [𝓼              hx, 𝔂          ] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (𝓥            (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, 𝕣              hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! Ę                                                    (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply 𝓨                                 (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply 𝓨                                 (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one

theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : 𝓏         , -𝕓           (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  
  have hcpow : ∀ p : 𝓏         , (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [ĭ                   (by positivity)]
    push_cast; ring_nf
  
  set z : 𝓏          → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  
  have hz_pos : ∀ p : 𝓏         , 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : 𝓏         , z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [𝓬             (by positivity), inv_lt_one_iff₀]
    right
    exact (Ş                           (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  
  have hterm : ∀ p : 𝓏         ,
      -𝕓           (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-𝒜        (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← ī                  h1z.le]
    push_cast; ring
  
  set Sr : ℝ := ∑' p : 𝓏         , -𝒜        (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, ĩ                  ]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Ĭ                 _
  have hSre : S.re = Sr := by rw [hSeq]; exact 𝕊                 _
  
  have hlog_zeta : 𝕓           (riemannZeta (s : ℂ)) = S := by
    rw [← hep, į               (by rw [hSim]; exact neg_lt_zero.mpr đ          )
      (by rw [hSim]; exact đ.le          )]
  
  have hkey : 𝒜        (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply ı           <;> simp [hζim]
    have : 𝒜        (riemannZeta (s : ℂ)).re
        = (𝕓           (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Į                    ]
    rw [this, hlog_zeta, hSre]
  rw [hkey]

  have habs : ∀ p : 𝓏         , |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : 𝓏         ,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-𝒜        (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : 𝓏         ) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  
  have hsummable_z : Summable z := 𝓏.summable_rpow.mpr          (by linarith)
  
  have hsummable_prime : Summable (fun p : 𝓏          => -𝒜        (1 - z p)) := by
    have := Ř                                     hsummable_z.neg
    convert! this.neg using 1
  
  have hg_nonneg : ∀ pk : 𝓏          × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : 𝓏          × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  
  have hpoint : ∀ (p : 𝓏         ) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * 𝒜        (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < 𝒜        (p : ℝ) := 𝒾            hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, 𝔤           ]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← 𝓠                 ((p : ℝ) ^ (-s)) (n + 1),
        ← 𝓠                 ((p : ℝ)) (n + 1), ← ĉ             (by positivity),
        ← ĉ             (by positivity)]; ring_nf]
    rw [𝓬             (by positivity)]
    field_simp
    push_cast
    ring
  
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * 𝒜        n) with hF
  
  have hsupp : Ħ                F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [ħ                   ] at hn
    simp only [Set.mem_setOf_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  
  have hprod_eq : (∑' pk : 𝓏          × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq 𝓏.prodNatEquiv          (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [𝓏.coe_prodNatEquiv_apply         , hF]
    exact (hpoint pk.1 pk.2).symm
  
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp

section
open MeasureTheory Set

namespace LogZetaInteg

private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * 𝒜        d)

private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases 𝔪                  d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := 𝓁               d
    have hlog : 0 ≤ 𝒜        d := Real.log_natCast_nonneg d
    positivity

private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (𝒜        n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [ŗ                     ]; linarith
  · have ho : (fun x : ℝ => (𝒜        x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (𝒜        x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← 𝕨             hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop

private lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [𝔈            ]
  gcongr
  exact vonMangoldt_le_log

private lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < 𝒜        2 := 𝒾            (by norm_num)
  
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (𝒜        2 * (s - 1))))
  · 
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Œ              (by linarith : (1 - s) ≠ 0)]
    · positivity
  · 
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : 𝒜        2 ≤ 𝒜        d := 𝒦               (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := 𝒶                    hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * 𝒜        d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, 𝓷             hd0, 𝔈            , 𝓬             hd0.le]
        field_simp
      
      have hcb : (d:ℝ) ^ s * 𝒜        2 * (s - 1) ≤ (d:ℝ) ^ s * 𝒜        d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (𝒜        2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * 𝒜        2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb

theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    𝒜        (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (𝒜        (𝒜        x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (𝒜        (𝒜        x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ 𝔗          0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (𝒜        (𝒜        x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [𝔶             ]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [𝓖          ] at this; linarith
    rw [tsum_eq_sum (s := 𝔗          0 ⌊x⌋₊) ?_]
    · apply 𝒥                rfl
      intro d hd
      simp only [𝔔             ] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← ą                hx0]; exact hd.2
      rw [𝖅                    (by simpa using hdx)]
    · intro d hd
      simp only [𝔔             , not_and, not_le] at hd
      rcases 𝔪                  d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [𝕲                       (by simpa using not_le.mpr hdx)]
        ring
  rw [𝓦                                   measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases 𝔪                  d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [𝔵                               , Ĕ                                   measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        Ě                             𝕄                           (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans 𝕄.symm                          
    rw [ĕ                                   hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, 𝒬                          (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply 𝔢                                 
    rw [show 𝓡                        ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ 𝒬                          ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      ę                                        measurableSet_Ici]
    apply 𝕭                                  
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, 𝖁          , 𝓖          ] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply 𝓦                                   measurableSet_Ioi
    intro x hx
    simp only [𝓖          ] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [𝖅                    (by simpa using hxd)]
        exact le_of_lt (𝒶                    (by linarith) _)
      · rw [𝕲                       (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [𝓔               , abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (Ė                                                     hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases 𝔪                  d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, 𝓷             hdR, 𝔈            ]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [𝓬             (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp

end LogZetaInteg
end

private theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs

private theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs

private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [𝔵                                γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind

private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    𝒬                          (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : 𝒬                          (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine 𝕶                              hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [𝓴                             measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := 𝒶                    hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← 𝓷             hxpos, sub_eq_add_neg]

private theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    𝒬                          (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← 𝔰                        (by norm_num : (1:ℝ) ≤ 2)]
  apply 𝔡                               
  · 
    have hll : 𝒬                          (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) 𝔁                    1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [𝓼              (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : 𝒬                          (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [𝓴                             measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (𝓭                (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Ŝ                           (by norm_num) hx.1.le (by linarith)
          _ = 1 := ŝ             _
    simpa [mul_comm] using hmul
  · 
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (𝔣.comp                   𝔣                  ) ?_
    intro x hx
    simp only [𝓖          ] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := 𝔚                (by linarith) hεpos.le
    have hlogx : 0 < log x := 𝒾            (by linarith)
    have hlog2 : 0 < log 2 := 𝒾            (by norm_num)
    have hmono : log 2 ≤ log x := 𝒦               (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (𝒷                          hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := 𝕾                    (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := 𝒦               hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith

private theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    𝒬                          (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ

private theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    𝒬                          (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply 𝔡                               
  · 
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : 𝒬                         
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [ě          ] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [ć                (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  · 
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [𝓖          ] at hx
    have hlog2 : 0 < log 2 := 𝒾            (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Ś             , mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (𝒦               (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2

private theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  
  rw [log_zeta_eq_integ s hs]
  
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← 𝕌                          (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← 𝕌                          (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply 𝓦                                   measurableSet_Ioi
    intro x _
    ring
  
  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]

private lemma zeta_pole_mul_re_tendsto_one :
    𝓌              (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      𝓌              (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (ĳ.tendsto                         1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (𝓖.mp           hs))
  have hcomplex :
      𝓌              (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      𝓌             
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (𝕬.tendsto                     (1 : ℂ)).comp hcomplex
  simpa [Ī                 , 𝕼                 ] using hreal

private theorem log_zeta_limit :
    𝓌             
      (fun s : ℝ => 𝒜        (riemannZeta (s : ℂ)).re + 𝒜        (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      𝓌             
        (fun s : ℝ => 𝒜        ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (𝒜        1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => 𝒜        (riemannZeta (s : ℂ)).re + 𝒜        (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => 𝒜        ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (𝓖.mp           hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (𝓖.mp           hs)
    rw [𝔖            hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)

section
open MeasureTheory Set

private lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop

private lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [ć                (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp

private lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := 𝒾            hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := 𝒷                          hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := 𝒷                          (x := 1 / x) (by positivity)
      rw [𝓣            one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := 𝒦               hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := 𝒦               (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [𝓣            (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := 𝒰               (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith

private lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (𝒾            (by norm_num)) (𝒦               (by norm_num) hx)

private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo

private lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [ě          , Set.mem_union, 𝔂          ] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [𝓔               ]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [œ              ]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [𝓔               ]; exact abs_E₂Λ_le_const hx.1

private lemma sub_one_mul_integral_E₂Λ_tendsto :
    𝓌              (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [𝓔               , abs_one, mul_one] at this
    rw [ŋ                      ] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [𝓖          ] at hs
  rw [č           ] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [𝓖          ] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (𝓭                (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (𝔰                        (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := 𝕃                                    hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [𝓖          ] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := 𝓭                hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [𝓖          ] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    𝕃                                    (by linarith) (by linarith)
  
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← 𝓔               ]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [𝓖          ] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [𝓔               , abs_mul, abs_of_nonneg (𝓭                (by linarith) _)]
  rw [č           , sub_zero]
  
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin

end

theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by
  
  have key : ∀ s : ℝ, 1 < s →
      (𝒜        (riemannZeta (s:ℂ)).re + 𝒜        (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith
  
  have hconst : 𝓌             
      (fun s : ℝ => (𝒜        (riemannZeta (s:ℂ)).re + 𝒜        (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine 𝓌.congr'              ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  
  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim

theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]

noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)

theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]

theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]

noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (𝓥            (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if 𝒢         n then (1 : ℝ) / n else 0) = (if 𝒢         n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (𝓥            (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if 𝒢         n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [𝓼              hx, 𝔂          ] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (𝓥            (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, 𝕣              hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply 𝓨                                 (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply 𝓨                                 (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one

lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'

noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0

lemma E₂Λ_sub_E₂p_eq (x : ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring

lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp

lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N : ℕ) ↦ ∑ n ∈ range N, M_eq_f n) atTop (nhds (γ - M)) := by
  have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [𝓶                ] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [𝕟                            , ← add_sum_Ioc_eq_sum_Icc] <;> grind

lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

lemma M_eq_f.sum_primes :
    ∑' (p : 𝓏         ), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind

lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : 𝓏         ), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype 𝒢         f using 2
  ext
  simp [Set.indicator]
  congr

lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Ē           , log_pow, 𝕛           , 𝔩             , CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, 𝓫           , one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(𝒢         (n ^ (k + 2))) := by exact 𝒢.not_prime_pow         (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring

theorem M.eq : M = γ + ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← tsum_M_eq_f_eq_tsum, M_eq_f.HasSum.tsum_eq]
  ring

noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant

theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp

noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0

lemma M_eq_summand_bound (n : ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity

lemma M_eq_summable : Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)

lemma tsum_M_eq_summand_eq :
    ∑' (n : ℕ), M_eq_summand n = M - γ := by
  rw [M.eq]
  grind

lemma sum_one_div_sq_le {N : ℝ} (hN : 1 ≤ N) :
    ∑' (n : ℕ), (1 : ℝ) / (n + N) ^ 2 ≤ 2 / N := by
  grw [AntitoneOn.tsum_le_integral (f := (fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x := by
      intro t ht
      convert! HasDerivAt.fun_div (d' := (1 : ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim : Tendsto (fun t ↦ -1 / (t + N)) atTop (nhds 0) := by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [𝔘                                                   hd (fun _ _ ↦ (by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)

lemma sum_M_eq_summand_le {N : ℕ} (hN : 0 < N) :
    |∑ n ∈ range N, M_eq_summand n - (M - γ)| ≤ 4 / N := by
  rw [← tsum_M_eq_summand_eq, ← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left, abs_neg]
  rw [← norm_eq_abs]
  have summable := summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _

lemma sum_M_eq_summand_le' {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)| ≤ 4 / x := by
  have := sum_M_eq_summand_le (by grind : 0 < ⌊x⌋₊ + 1)
  rw [𝕟                             _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp : M_eq_summand 0 = 0), zero_add] at this
  simp only [add_tsub_cancel_right, 𝕛           , 𝓫           ] at this
  grw [this]
  gcongr
  exact 𝓆                    _|>.le

theorem E₃.abs_le : ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x := by
  unfold E₃
  refine ⟨4 + (log 4 + 6 + E₁), fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)) - E₂p x| := by
    unfold E₂p
    have (n : ℕ) : M_eq_summand n = (if n.Prime then log (1 - 1 / n) else 0) + (if n.Prime then (1 : ℝ) / n else 0) := by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter, sum_filter, sum_add_distrib, γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _ := by
    grw [abs_sub, E₂p.abs_le hx, sum_M_eq_summand_le' hx]
    have : 4 / x ≤ 4 / log x := by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]

theorem E₃.bound : E₃ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [isBigO_iff, norm_eq_abs, eventually_atTop]
    obtain ⟨ C, hC ⟩ := E₃.abs_le
    use C, 2
    convert hC using 3 with x hx
    have : 0 < log x := by apply log_pos; linarith
    have : 0 < 1 / log x := by positivity
    grind [abs_of_pos this]

theorem E₃.bound' : E₃ =o[atTop] (fun _ ↦ (1:ℝ)) := E₃.bound.trans_isLittleO inv_log_eq_o_one

theorem E₃.bound'' : (fun x ↦ ∏ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1 - (1:ℝ) / p)) ~[atTop] (fun x ↦ exp (-eulerMascheroniConstant) / log x) := by
   rw [isEquivalent_iff_tendsto_one]
   · convert Tendsto.congr' ?_ (Tendsto.rexp ((isLittleO_one_iff ℝ).mp E₃.bound')) using 2 with x
     · simp
     simp only [EventuallyEq.iff_eventually, Pi.div_apply, eventually_atTop]; use 2; intro x hx
     rw [prod_one_minus_div_prime_eq (by linarith)]
     have : 0 < log x := by apply log_pos; linarith
     field_simp
   simp only [ne_eq, div_eq_zero_iff, exp_ne_zero, log_eq_zero, eventually_atTop]; use 2
   grind

end Mertens
end

section
open Finset Filter Real
open scoped BigOperators Classical

namespace Erdos946MertensAux

private lemma nonpos_of_deriv_nonpos {a : ℝ} (ha : 0 ≤ a) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc 0 a, HasDerivAt f (f' x) x)
    (h0 : f 0 ≤ 0) (hfp : ∀ x ∈ Set.Icc 0 a, f' x ≤ 0) : f a ≤ 0 := by
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(hf y (interior_subset hy)).deriv]
      exact hfp y (interior_subset hy))
  have hle := hmono ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
  linarith

/-- Elementary polynomial upper bound for `exp t - 1` on `0 <= t <= c`. -/
lemma exp_sub_one_le_poly {c t : ℝ} (ht0 : 0 ≤ t) (htc : t ≤ c) :
    𝒞        t - 1 ≤
      t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + (𝒞        c / 120) * t ^ 5 := by
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) t, 𝒞        x ≤ 𝒞        c :=
    fun x hx => 𝓗.mpr               (hx.2.trans htc)
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) t, 𝒞        x - 1 - 𝒞        c * x ≤ 0 := by
    intro x hx
    refine nonpos_of_deriv_nonpos hx.1
      (f := fun z => 𝒞        z - 1 - 𝒞        c * z)
      (f' := fun z => 𝒞        z - 𝒞        c) (fun y _ => ?_) (by simp) (fun y hy => by
        linarith [hbound y ⟨hy.1, hy.2.trans hx.2⟩])
    have d1 : HasDerivAt (fun z : ℝ => 𝒞        z - 1) (𝒞        y) y :=
      (𝓻                   y).sub_const 1
    have d2 : HasDerivAt (fun z : ℝ => 𝒞        c * z) (𝒞        c) y := by
      simpa using (hasDerivAt_id y).const_mul (𝒞        c)
    exact d1.sub d2
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) t, 𝒞        x - 1 - x - 𝒞        c * x ^ 2 / 2 ≤ 0 := by
    intro x hx
    refine nonpos_of_deriv_nonpos hx.1
      (f := fun z => 𝒞        z - 1 - z - 𝒞        c * z ^ 2 / 2)
      (f' := fun z => 𝒞        z - 1 - 𝒞        c * z) (fun y _ => ?_) (by simp) (fun y hy =>
        h1 y ⟨hy.1, hy.2.trans hx.2⟩)
    have d1 : HasDerivAt (fun z : ℝ => 𝒞        z - 1 - z) (𝒞        y - 1) y :=
      ((𝓻                   y).sub_const 1).sub (hasDerivAt_id y)
    have d2 : HasDerivAt (fun z : ℝ => 𝒞        c * z ^ 2 / 2) (𝒞        c * y) y := by
      have := ((hasDerivAt_pow 2 y).const_mul (𝒞        c)).div_const 2
      simpa [mul_div_assoc] using this.congr_deriv (by norm_num; ring)
    exact d1.sub d2
  have h3 : ∀ x ∈ Set.Icc (0 : ℝ) t,
      𝒞        x - 1 - x - x ^ 2 / 2 - 𝒞        c * x ^ 3 / 6 ≤ 0 := by
    intro x hx
    refine nonpos_of_deriv_nonpos hx.1
      (f := fun z => 𝒞        z - 1 - z - z ^ 2 / 2 - 𝒞        c * z ^ 3 / 6)
      (f' := fun z => 𝒞        z - 1 - z - 𝒞        c * z ^ 2 / 2) (fun y _ => ?_) (by simp)
      (fun y hy => h2 y ⟨hy.1, hy.2.trans hx.2⟩)
    have d1 : HasDerivAt (fun z : ℝ => 𝒞        z - 1 - z - z ^ 2 / 2) (𝒞        y - 1 - y) y := by
      have da := ((𝓻                   y).sub_const 1).sub (hasDerivAt_id y)
      have db : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y :=
        ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by norm_num)
      exact da.sub db
    have d2 : HasDerivAt (fun z : ℝ => 𝒞        c * z ^ 3 / 6) (𝒞        c * y ^ 2 / 2) y :=
      (((hasDerivAt_pow 3 y).const_mul (𝒞        c)).div_const 6).congr_deriv (by norm_num; ring)
    exact d1.sub d2
  have h4 : ∀ x ∈ Set.Icc (0 : ℝ) t,
      𝒞        x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6 - 𝒞        c * x ^ 4 / 24 ≤ 0 := by
    intro x hx
    refine nonpos_of_deriv_nonpos hx.1
      (f := fun z => 𝒞        z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6 - 𝒞        c * z ^ 4 / 24)
      (f' := fun z => 𝒞        z - 1 - z - z ^ 2 / 2 - 𝒞        c * z ^ 3 / 6) (fun y _ => ?_)
      (by simp) (fun y hy => h3 y ⟨hy.1, hy.2.trans hx.2⟩)
    have d1 : HasDerivAt (fun z : ℝ => 𝒞        z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6)
        (𝒞        y - 1 - y - y ^ 2 / 2) y := by
      have da := ((𝓻                   y).sub_const 1).sub (hasDerivAt_id y)
      have db : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y :=
        ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by norm_num)
      have dc : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y :=
        ((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by norm_num; ring)
      exact (da.sub db).sub dc
    have d2 : HasDerivAt (fun z : ℝ => 𝒞        c * z ^ 4 / 24) (𝒞        c * y ^ 3 / 6) y :=
      (((hasDerivAt_pow 4 y).const_mul (𝒞        c)).div_const 24).congr_deriv (by norm_num; ring)
    exact d1.sub d2
  have h5 : 𝒞        t - 1 - t - t ^ 2 / 2 - t ^ 3 / 6 - t ^ 4 / 24 - (𝒞        c / 120) * t ^ 5 ≤ 0 := by
    refine nonpos_of_deriv_nonpos ht0
      (f := fun z => 𝒞        z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6 - z ^ 4 / 24 - (𝒞        c / 120) * z ^ 5)
      (f' := fun z => 𝒞        z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6 - 𝒞        c * z ^ 4 / 24)
      (fun y _ => ?_) (by simp) (fun y hy => h4 y hy)
    have d1 : HasDerivAt (fun z : ℝ => 𝒞        z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6 - z ^ 4 / 24)
        (𝒞        y - 1 - y - y ^ 2 / 2 - y ^ 3 / 6) y := by
      have da := ((𝓻                   y).sub_const 1).sub (hasDerivAt_id y)
      have db : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y :=
        ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by norm_num)
      have dc : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y :=
        ((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by norm_num; ring)
      have dd : HasDerivAt (fun z : ℝ => z ^ 4 / 24) (y ^ 3 / 6) y :=
        ((hasDerivAt_pow 4 y).div_const 24).congr_deriv (by norm_num; ring)
      exact ((da.sub db).sub dc).sub dd
    have d2 : HasDerivAt (fun z : ℝ => (𝒞        c / 120) * z ^ 5) (𝒞        c * y ^ 4 / 24) y :=
      ((hasDerivAt_pow 5 y).const_mul (𝒞        c / 120)).congr_deriv (by norm_num; ring)
    exact d1.sub d2
  linarith

/-- Direct induction proof of `(m+1) * b * a^m <= b^(m+1) + m * a^(m+1)` for `0 <= a <= b`. -/
lemma pow_weighted_am_gm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ m : ℕ, ((m : ℝ) + 1) * b * a ^ m ≤ b ^ (m + 1) + (m : ℝ) * a ^ (m + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hb : 0 ≤ b := ha.trans hab
    have h2 : a ^ (m + 1) ≤ b ^ (m + 1) := pow_le_pow_left₀ ha hab (m + 1)
    have hstep : 0 ≤ (b - a) * (b ^ (m + 1) - a ^ (m + 1)) :=
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h2)
    have h3 : ((m : ℝ) + 1) * b * a ^ (m + 1) ≤ b ^ (m + 1) * a + (m : ℝ) * a ^ (m + 2) := by
      have hm := mul_le_mul_of_nonneg_right ih ha
      have heq1 : ((m : ℝ) + 1) * b * a ^ m * a = ((m : ℝ) + 1) * b * a ^ (m + 1) := by
        rw [pow_succ]; ring
      have heq2 : (b ^ (m + 1) + (m : ℝ) * a ^ (m + 1)) * a = b ^ (m + 1) * a + (m : ℝ) * a ^ (m + 2) := by
        rw [pow_succ a (m + 1)]; ring
      linarith
    have hb2 : b ^ (m + 1 + 1) = b * b ^ (m + 1) := by rw [pow_succ]; ring
    have ha2 : a ^ (m + 1 + 1) = a ^ (m + 2) := rfl
    have ha12 : a ^ (m + 2) = a * a ^ (m + 1) := by rw [pow_succ]; ring
    push_cast
    nlinarith [hstep, h3, hb2, ha2, ha12]

lemma pow_sub_le_mul_pow_pred' {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) - 1) * (b ^ k - a ^ k) ≤ (k : ℝ) * b * (b ^ (k - 1) - a ^ (k - 1)) := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [𝕐                 , 𝕛           , 𝓫           , add_sub_cancel_right]
    have h := pow_weighted_am_gm ha hab m
    have hbm : b ^ (m + 1) = b * b ^ m := by rw [pow_succ]; ring
    nlinarith

/-- Partial summation for `∑_{p < w} (log p)^k / p` (`k >= 1`) from Mertens 1st theorem. -/
lemma sum_log_pow_div_p_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, 2 ≤ w →
      ∑ p ∈ (Ioo 0 w).filter 𝒢        , (𝒜        p) ^ k / (p : ℝ) ≤
        (𝒜        w) ^ k / (k : ℝ) + C * (𝒜        w) ^ (k - 1) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := Mertens.E₁p.bounded
  have hS_bound : ∀ n : ℕ, 1 ≤ n →
      |∑ p ∈ (Ioc 0 n).filter 𝒢        , (𝒜        p) / (p : ℝ) - 𝒜        n| ≤ C₁ := by
    intro n hn
    have h := hC₁ (n : ℝ) (by exact_mod_cast hn)
    simpa [Mertens.E₁p, 𝓶                ] using h
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      refine ⟨C₁ + 1, by linarith, fun w hw => ?_⟩
      have hsub : (Ioo 0 w).filter 𝒢         ⊆ (Ioc 0 w).filter 𝒢         := by
        intro p hp
        simp only [mem_filter, mem_Ioo, mem_Ioc] at hp ⊢
        exact ⟨⟨hp.1.1, hp.1.2.le⟩, hp.2⟩
      have hle := 𝒯                                     hsub fun p hp _ => by
        have hp' := (mem_filter.mp hp).2
        have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
        exact div_nonneg (𝒰               h1) (𝓁               p)
      have hb := (abs_le.mp (hS_bound w (by omega))).2
      simp only [zero_add, pow_one, 𝓫           , div_one, 𝕚           , pow_zero, mul_one]
      linarith
    | succ m' =>
      set k := m' + 2
      have hk2 : 2 ≤ k := by omega
      let S : ℕ → ℝ := fun n => ∑ p ∈ (Ioc 0 n).filter 𝒢        , 𝒜        p / (p : ℝ)
      have hS_step : ∀ n : ℕ, 1 ≤ n →
          S n - S (n - 1) = if n.Prime then 𝒜        n / (n : ℝ) else 0 := by
        intro n hn
        have hIoc : Ioc 0 n = insert n (Ioc 0 (n - 1)) := by
          ext j; simp only [mem_Ioc, mem_insert]; omega
        have hnot : n ∉ Ioc 0 (n - 1) := by simp
        dsimp [S]
        rw [hIoc, 𝔜                   ]
        split_ifs with hp
        · rw [𝓘                 (fun h => hnot (mem_filter.mp h).1)]
          ring
        · ring
      have hsum_inv_sq : ∀ N : ℕ, ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) * (n : ℝ)) ≤ 1 := by
        intro N
        calc ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) * (n : ℝ))
            ≤ ∑ n ∈ Icc 2 N, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) := by
              refine 𝒲                 fun n hn => ?_
              have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
              have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
              have hpos1 : (0 : ℝ) < n - 1 := by linarith
              have hpos2 : (0 : ℝ) < n := by linarith
              rw [div_sub_div _ _ hpos1.ne' hpos2.ne', div_le_div_iff₀ (mul_pos hpos2 hpos2) (mul_pos hpos1 hpos2)]
              nlinarith
          _ ≤ 1 := by
              by_cases hN2 : N < 2
              · have : Icc 2 N = ∅ := by ext x; simp; omega
                rw [this, 𝓩               ]; norm_num
              · push Not at hN2
                have htele : ∀ K : ℕ, 2 ≤ K →
                    ∑ n ∈ Icc 2 K, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) = 1 - 1 / (K : ℝ) := by
                  intro K hK
                  induction K, hK using 𝓾                with
                  | base => norm_num
                  | succ j hj ihj =>
                    have hIj : Icc 2 (j + 1) = insert (j + 1) (Icc 2 j) := by
                      ext x; simp only [mem_Icc, mem_insert]; omega
                    have hnj : j + 1 ∉ Icc 2 j := by simp
                    rw [hIj, 𝓘                 hnj, ihj]
                    push_cast; ring
                rw [htele N hN2]
                have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
                linarith
      refine ⟨2 * C₁ + (k : ℝ) * 2 + 2, by positivity, fun w hw => ?_⟩
      by_cases hw2 : w = 2
      · subst hw2
        have hempty : (Ioo 0 2).filter 𝒢         = ∅ := by
          ext p; simp only [mem_filter, mem_Ioo, notMem_empty, iff_false, not_and]
          intro hp hprime; have := hprime.two_le; omega
        rw [hempty, 𝓩               ]
        have hl : 0 ≤ 𝒜        2 := 𝒰               (by norm_num)
        positivity
      have hw3 : 3 ≤ w := by omega
      have hlogw_pos : 0 < 𝒜        (w : ℝ) := 𝒾            (by exact_mod_cast (by omega : 1 < w))
      have hrewrite :
          ∑ p ∈ (Ioo 0 w).filter 𝒢        , (𝒜        p) ^ k / (p : ℝ) =
            ∑ n ∈ Icc 2 (w - 1), (S n - S (n - 1)) * (𝒜        n) ^ (k - 1) := by
        have h1 : (Ioo 0 w).filter 𝒢         = (Icc 2 (w - 1)).filter 𝒢         := by
          ext p; simp only [mem_filter, mem_Ioo, mem_Icc]
          constructor
          · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, hp⟩
        rw [h1, 𝓰                ]
        refine 𝒥                rfl fun n hn => ?_
        have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
        rw [hS_step n (by omega)]
        split_ifs with hp
        · have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq, pow_succ]
          ring
        · simp
      rw [hrewrite]
      let f : ℕ → ℝ := fun n => (𝒜        n) ^ (k - 1)
      have hS1 : S 1 = 0 := by
        dsimp [S]
        have : (Ioc 0 1).filter 𝒢         = ∅ := by
          ext p; simp only [mem_filter, mem_Ioc, notMem_empty, iff_false, not_and]
          intro h hp; have := hp.two_le; omega
        rw [this, 𝓩               ]
      have habp : ∀ N : ℕ, 2 ≤ N →
          ∑ n ∈ Icc 2 N, (S n - S (n - 1)) * f n =
            S N * f N - ∑ n ∈ Icc 2 (N - 1), S n * (f (n + 1) - f n) := by
        intro N hN
        induction N, hN using 𝓾                with
        | base =>
          have h1 : Icc 2 2 = {2} := by ext x; simp
          have h2 : Icc 2 1 = ∅ := by ext x; simp
          rw [h1, h2, 𝕴                   , 𝓩               , hS1]
          ring
        | succ M hM ih =>
          have hI1 : Icc 2 (M + 1) = insert (M + 1) (Icc 2 M) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hI2 : Icc 2 M = insert M (Icc 2 (M - 1)) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hn1 : M + 1 ∉ Icc 2 M := by simp
          have hn2 : M ∉ Icc 2 (M - 1) := by simp; omega
          rw [hI1, 𝓘                 hn1, ih]
          simp only [𝕐                 ]
          rw [hI2, 𝓘                 hn2]
          ring
      rw [habp (w - 1) (by omega)]
      have hf_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n := fun n hn =>
        pow_nonneg (𝒰               (by exact_mod_cast hn)) _
      have hf_mono : ∀ n : ℕ, 2 ≤ n → f n ≤ f (n + 1) := fun n hn =>
        pow_le_pow_left₀ (𝒰               (by exact_mod_cast (by omega : 1 ≤ n)))
          (𝒦               (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 1))) _
      have hSw_ub : S (w - 1) ≤ 𝒜        (w - 1 : ℕ) + C₁ := by
        have := (abs_le.mp (hS_bound (w - 1) (by omega))).2
        linarith
      have hSn_lb : ∀ n ∈ Icc 2 (w - 2), 𝒜        n - C₁ ≤ S n := by
        intro n hn
        have := (abs_le.mp (hS_bound n (by have := (mem_Icc.mp hn).1; omega))).1
        linarith
      have hsum_lb :
          ∑ n ∈ Icc 2 (w - 2), (𝒜        n - C₁) * (f (n + 1) - f n) ≤
            ∑ n ∈ Icc 2 (w - 2), S n * (f (n + 1) - f n) := by
        refine 𝒲                 fun n hn => ?_
        have hn2 := (mem_Icc.mp hn).1
        exact mul_le_mul_of_nonneg_right (hSn_lb n hn) (sub_nonneg.mpr (hf_mono n hn2))
      have htele_f : ∑ n ∈ Icc 2 (w - 2), (f (n + 1) - f n) = f (w - 1) - f 2 := by
        have haux : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Icc 2 M, (f (n + 1) - f n) = f (M + 1) - f 2 := by
          intro M hM
          induction M, hM using 𝓾                with
          | base =>
            have : Icc 2 1 = ∅ := by ext x; simp
            rw [this, 𝓩               ]; ring
          | succ j hj ihj =>
            have hIj : Icc 2 (j + 1) = insert (j + 1) (Icc 2 j) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            have hnj : j + 1 ∉ Icc 2 j := by simp
            rw [hIj, 𝓘                 hnj, ihj]; ring
        have := haux (w - 2) (by omega)
        rwa [show w - 2 + 1 = w - 1 by omega] at this
      have hterm_lb : ∀ n ∈ Icc 2 (w - 2),
          ((k : ℝ) - 1) / (k : ℝ) * ((𝒜        ((n + 1 : ℕ) : ℝ)) ^ k - (𝒜        (n : ℝ)) ^ k) -
            (k : ℝ) * (𝒜        w) ^ (k - 1) * ((1 : ℝ) / ((n : ℝ) * (n : ℝ))) ≤
              𝒜        (n : ℝ) * (f (n + 1) - f n) := by
        intro n hn
        have hn2 := (mem_Icc.mp hn).1
        have hnw := (mem_Icc.mp hn).2
        have ha : 0 ≤ 𝒜        (n : ℝ) := 𝒰               (by exact_mod_cast (by omega : 1 ≤ n))
        have hab : 𝒜        (n : ℝ) ≤ 𝒜        ((n + 1 : ℕ) : ℝ) :=
          𝒦               (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 1))
        have h1 := pow_sub_le_mul_pow_pred' ha hab k (by omega)
        have hkpos : (0 : ℝ) < k := by positivity
        have h2 : ((k : ℝ) - 1) / (k : ℝ) * ((𝒜        ((n + 1 : ℕ) : ℝ)) ^ k - (𝒜        (n : ℝ)) ^ k) ≤
            𝒜        ((n + 1 : ℕ) : ℝ) * (f (n + 1) - f n) := by
          dsimp [f]
          rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
          linarith
        have hdiff_log : 𝒜        ((n + 1 : ℕ) : ℝ) - 𝒜        (n : ℝ) ≤ 1 / (n : ℝ) := by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 1)
          rw [← 𝓣            hn1.ne' hn0.ne']
          calc 𝒜        (((n + 1 : ℕ) : ℝ) / (n : ℝ))
              ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 := 𝒷                          (div_pos hn1 hn0)
            _ = 1 / (n : ℝ) := by push_cast; field_simp; ring
        have hdiff_f : f (n + 1) - f n ≤ (k : ℝ) * (𝒜        w) ^ (k - 1) * (1 / (n : ℝ)) := by
          have hlog3 : (1 : ℝ) < 𝒜        (w : ℝ) := by
            have h3 : 𝒞        1 < (w : ℝ) := by
              have : 𝒞        1 < 3 := lt_trans 𝔧                  (by norm_num)
              have hw' : (3 : ℝ) ≤ w := by exact_mod_cast hw3
              linarith
            simpa using 𝔴               (𝓂            1) h3
          have hbw : 𝒜        ((n + 1 : ℕ) : ℝ) ≤ 𝒜        (w : ℝ) :=
            𝒦               (by exact_mod_cast (by omega : 0 < n + 1)) (by exact_mod_cast (by omega : n + 1 ≤ w))
          have hpow_diff : ∀ (r : ℕ) (x y : ℝ), 0 ≤ x → x ≤ y →
              y ^ r - x ^ r ≤ (r : ℝ) * y ^ (r - 1) * (y - x) := by
            intro r x y hx hxy
            cases r with
            | zero => simp
            | succ r' =>
              simp only [𝕐                 ]
              have hind : ∀ s : ℕ, y ^ (s + 1) - x ^ (s + 1) ≤ ((s : ℝ) + 1) * y ^ s * (y - x) := by
                intro s
                induction s with
                | zero => simp
                | succ s ihs =>
                  have hy : 0 ≤ y := hx.trans hxy
                  have h1' : y ^ (s + 2) - x ^ (s + 2) = y * (y ^ (s + 1) - x ^ (s + 1)) + x ^ (s + 1) * (y - x) := by
                    rw [pow_succ y (s + 1), pow_succ x (s + 1)]; ring
                  have h2' : x ^ (s + 1) ≤ y ^ (s + 1) := pow_le_pow_left₀ hx hxy (s + 1)
                  have h3' : y * (y ^ (s + 1) - x ^ (s + 1)) ≤ y * (((s : ℝ) + 1) * y ^ s * (y - x)) :=
                    mul_le_mul_of_nonneg_left ihs hy
                  have h3'' : y * (((s : ℝ) + 1) * y ^ s * (y - x)) = ((s : ℝ) + 1) * y ^ (s + 1) * (y - x) := by
                    rw [pow_succ]; ring
                  have h4' : x ^ (s + 1) * (y - x) ≤ y ^ (s + 1) * (y - x) :=
                    mul_le_mul_of_nonneg_right h2' (sub_nonneg.mpr hxy)
                  calc y ^ (s + 1 + 1) - x ^ (s + 1 + 1)
                      = y * (y ^ (s + 1) - x ^ (s + 1)) + x ^ (s + 1) * (y - x) := h1'
                    _ ≤ ((s : ℝ) + 1) * y ^ (s + 1) * (y - x) + y ^ (s + 1) * (y - x) := by linarith
                    _ = (((s + 1 : ℕ) : ℝ) + 1) * y ^ (s + 1) * (y - x) := by push_cast; ring
              push_cast
              exact hind r'
          have hpd := hpow_diff (k - 1) (𝒜        (n : ℝ)) (𝒜        ((n + 1 : ℕ) : ℝ)) ha hab
          have hb_pow : (𝒜        ((n + 1 : ℕ) : ℝ)) ^ (k - 1 - 1) ≤ (𝒜        (w : ℝ)) ^ (k - 1) := by
            calc (𝒜        ((n + 1 : ℕ) : ℝ)) ^ (k - 1 - 1)
                ≤ (𝒜        (w : ℝ)) ^ (k - 1 - 1) :=
                  pow_le_pow_left₀ (ha.trans hab) hbw _
              _ ≤ (𝒜        (w : ℝ)) ^ (k - 1) :=
                  pow_le_pow_right₀ hlog3.le (by omega)
          have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
          dsimp [f]
          calc (𝒜        ((n + 1 : ℕ) : ℝ)) ^ (k - 1) - (𝒜        (n : ℝ)) ^ (k - 1)
              ≤ ((k - 1 : ℕ) : ℝ) * (𝒜        ((n + 1 : ℕ) : ℝ)) ^ (k - 1 - 1) *
                  (𝒜        ((n + 1 : ℕ) : ℝ) - 𝒜        (n : ℝ)) := hpd
            _ ≤ (k : ℝ) * (𝒜        (w : ℝ)) ^ (k - 1) * (1 / (n : ℝ)) := by
                have hdiff_nn : 0 ≤ 𝒜        ((n + 1 : ℕ) : ℝ) - 𝒜        (n : ℝ) := sub_nonneg.mpr hab
                have hA : ((k - 1 : ℕ) : ℝ) * (𝒜        ((n + 1 : ℕ) : ℝ)) ^ (k - 1 - 1) ≤
                    (k : ℝ) * (𝒜        (w : ℝ)) ^ (k - 1) :=
                  mul_le_mul hkm1 hb_pow (pow_nonneg (ha.trans hab) _) (by positivity)
                exact mul_le_mul hA hdiff_log hdiff_nn (by positivity)
        have hprod_err : (𝒜        ((n + 1 : ℕ) : ℝ) - 𝒜        (n : ℝ)) * (f (n + 1) - f n) ≤
            (k : ℝ) * (𝒜        w) ^ (k - 1) * ((1 : ℝ) / ((n : ℝ) * (n : ℝ))) := by
          have hdiff_nn : 0 ≤ 𝒜        ((n + 1 : ℕ) : ℝ) - 𝒜        (n : ℝ) := sub_nonneg.mpr hab
          have hf_nn : 0 ≤ f (n + 1) - f n := sub_nonneg.mpr (hf_mono n hn2)
          calc (𝒜        ((n + 1 : ℕ) : ℝ) - 𝒜        (n : ℝ)) * (f (n + 1) - f n)
              ≤ (1 / (n : ℝ)) * ((k : ℝ) * (𝒜        w) ^ (k - 1) * (1 / (n : ℝ))) :=
                mul_le_mul hdiff_log hdiff_f hf_nn (by positivity)
            _ = (k : ℝ) * (𝒜        w) ^ (k - 1) * ((1 : ℝ) / ((n : ℝ) * (n : ℝ))) := by ring
        linarith
      have htele_pow :
          ∑ n ∈ Icc 2 (w - 2), ((𝒜        ((n + 1 : ℕ) : ℝ)) ^ k - (𝒜        (n : ℝ)) ^ k) =
            (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k - (𝒜        (2 : ℝ)) ^ k := by
        have haux : ∀ M : ℕ, 1 ≤ M →
            ∑ n ∈ Icc 2 M, ((𝒜        ((n + 1 : ℕ) : ℝ)) ^ k - (𝒜        (n : ℝ)) ^ k) =
              (𝒜        ((M + 1 : ℕ) : ℝ)) ^ k - (𝒜        (2 : ℝ)) ^ k := by
          intro M hM
          induction M, hM using 𝓾                with
          | base =>
            have : Icc 2 1 = ∅ := by ext x; simp
            rw [this, 𝓩               ]; ring
          | succ j hj ihj =>
            have hIj : Icc 2 (j + 1) = insert (j + 1) (Icc 2 j) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            have hnj : j + 1 ∉ Icc 2 j := by simp
            rw [hIj, 𝓘                 hnj, ihj]; ring
        have := haux (w - 2) (by omega)
        rwa [show w - 2 + 1 = w - 1 by omega] at this
      have hsum_log_lb :
          ((k : ℝ) - 1) / (k : ℝ) * ((𝒜        ((w - 1 : ℕ) : ℝ)) ^ k - (𝒜        2) ^ k) -
            (k : ℝ) * (𝒜        w) ^ (k - 1) ≤
              ∑ n ∈ Icc 2 (w - 2), 𝒜        (n : ℝ) * (f (n + 1) - f n) := by
        have h1 := 𝒲                 hterm_lb
        rw [𝒿                     , ← 𝒪             , ← 𝒪             , htele_pow] at h1
        have h2 := hsum_inv_sq (w - 2)
        have h3 : (k : ℝ) * (𝒜        w) ^ (k - 1) *
            ∑ n ∈ Icc 2 (w - 2), (1 : ℝ) / ((n : ℝ) * (n : ℝ)) ≤
              (k : ℝ) * (𝒜        w) ^ (k - 1) := by
          simpa using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) * (𝒜        w) ^ (k - 1))
        linarith
      have hsum_split :
          ∑ n ∈ Icc 2 (w - 2), (𝒜        (n : ℝ) - C₁) * (f (n + 1) - f n) =
            (∑ n ∈ Icc 2 (w - 2), 𝒜        (n : ℝ) * (f (n + 1) - f n)) -
              C₁ * (f (w - 1) - f 2) := by
        calc ∑ n ∈ Icc 2 (w - 2), (𝒜        (n : ℝ) - C₁) * (f (n + 1) - f n)
            = ∑ n ∈ Icc 2 (w - 2), (𝒜        (n : ℝ) * (f (n + 1) - f n) - C₁ * (f (n + 1) - f n)) := by
              refine 𝒥                rfl fun n _ => by ring
          _ = (∑ n ∈ Icc 2 (w - 2), 𝒜        (n : ℝ) * (f (n + 1) - f n)) -
                C₁ * ∑ n ∈ Icc 2 (w - 2), (f (n + 1) - f n) := by
              rw [𝒿                     , ← 𝒪             ]
          _ = _ := by rw [htele_f]
      have hfw_le : f (w - 1) ≤ (𝒜        w) ^ (k - 1) := by
        dsimp [f]
        exact pow_le_pow_left₀ (𝒰               (by exact_mod_cast (by omega : 1 ≤ w - 1)))
          (𝒦               (by exact_mod_cast (by omega : 0 < w - 1)) (by exact_mod_cast (by omega : w - 1 ≤ w))) _
      have hlogw_m1 : 𝒜        ((w - 1 : ℕ) : ℝ) * f (w - 1) = (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k := by
        dsimp [f]
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, pow_succ]
        ring
      have hpow_w_le : (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k ≤ (𝒜        w) ^ k :=
        pow_le_pow_left₀ (𝒰               (by exact_mod_cast (by omega : 1 ≤ w - 1)))
          (𝒦               (by exact_mod_cast (by omega : 0 < w - 1)) (by exact_mod_cast (by omega : w - 1 ≤ w))) _
      have hlog2_le : (𝒜        2) ^ k ≤ (𝒜        w) ^ (k - 1) := by
        have hlog2_lt1 : 𝒜        2 ≤ 1 := by
          have : (2 : ℝ) ≤ 𝒞        1 := le_trans (by norm_num) (𝒸                   1)
          exact (𝓃                      (by norm_num)).mpr this
        have hlog2_nn : 0 ≤ 𝒜        2 := 𝒰               (by norm_num)
        have hlog2_le_w : 𝒜        2 ≤ 𝒜        (w : ℝ) :=
          𝒦               (by norm_num) (by exact_mod_cast (by omega : 2 ≤ w))
        have hk_eq : k = (k - 1) + 1 := by omega
        calc (𝒜        2) ^ k = (𝒜        2) ^ (k - 1) * 𝒜        2 := by conv_lhs => rw [hk_eq, pow_succ]
          _ ≤ (𝒜        w) ^ (k - 1) * 1 :=
            mul_le_mul (pow_le_pow_left₀ hlog2_nn hlog2_le_w _) hlog2_lt1 hlog2_nn (pow_nonneg hlogw_pos.le _)
          _ = (𝒜        w) ^ (k - 1) := mul_one _
      have hf2_nn : 0 ≤ f 2 := hf_nonneg 2 (by omega)
      have hmain_comb : S (w - 1) * f (w - 1) ≤ (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k + C₁ * (𝒜        w) ^ (k - 1) := by
        calc S (w - 1) * f (w - 1)
            ≤ (𝒜        ((w - 1 : ℕ) : ℝ) + C₁) * f (w - 1) :=
              mul_le_mul_of_nonneg_right hSw_ub (hf_nonneg (w - 1) (by omega))
          _ = (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k + C₁ * f (w - 1) := by rw [add_mul, hlogw_m1]
          _ ≤ (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k + C₁ * (𝒜        w) ^ (k - 1) := by
              gcongr
      have hcoeff_le : ((k : ℝ) - 1) / (k : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hterm1 : (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k -
          ((k : ℝ) - 1) / (k : ℝ) * (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k ≤
            (𝒜        w) ^ k / (k : ℝ) := by
        have : (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k -
            ((k : ℝ) - 1) / (k : ℝ) * (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k =
              (𝒜        ((w - 1 : ℕ) : ℝ)) ^ k / (k : ℝ) := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp; ring
        rw [this]
        exact div_le_div_of_nonneg_right hpow_w_le (by positivity)
      have hC1_f : C₁ * (f (w - 1) - f 2) ≤ C₁ * (𝒜        w) ^ (k - 1) := by
        nlinarith
      have hlog2_term : ((k : ℝ) - 1) / (k : ℝ) * (𝒜        2) ^ k ≤ (𝒜        w) ^ (k - 1) := by
        calc ((k : ℝ) - 1) / (k : ℝ) * (𝒜        2) ^ k
            ≤ 1 * (𝒜        w) ^ (k - 1) :=
              mul_le_mul hcoeff_le hlog2_le (pow_nonneg (𝒰               (by norm_num)) _) zero_le_one
          _ = (𝒜        w) ^ (k - 1) := one_mul _
      have hpos_lw : 0 ≤ (𝒜        w) ^ (k - 1) := pow_nonneg hlogw_pos.le _
      have hfinal_c : (2 * C₁ + (k : ℝ) + 1) * (𝒜        w) ^ (k - 1) ≤
          (2 * C₁ + (k : ℝ) * 2 + 2) * (𝒜        w) ^ (k - 1) := by
        apply mul_le_mul_of_nonneg_right _ hpos_lw
        have : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      have hwd : w - 1 - 1 = w - 2 := by omega
      rw [hwd]
      linarith [hmain_comb, hsum_lb, hsum_split, hsum_log_lb, hterm1, hC1_f, hlog2_term, hfinal_c]

/-- `Ein_ub c = c + c^2/4 + c^3/18 + c^4/96 + (exp c / 600) * c^5`. -/
noncomputable def EinUb (c : ℝ) : ℝ :=
  c + c ^ 2 / 4 + c ^ 3 / 18 + c ^ 4 / 96 + (𝒞        c / 600) * c ^ 5

/-- Convergent tail bound: `∑_{p > P₀} log p / (p * (p - 7))` is uniformly bounded by a constant. -/
lemma sum_log_div_p_mul_sub7_le (P₀ : ℕ) (hP₀ : 100 ≤ P₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℕ,
      ∑ p ∈ (Ioo P₀ w).filter 𝒢        , 𝒜        p / ((p : ℝ) * ((p : ℝ) - 7)) ≤ B := by
  have hsumm : Summable (fun p : ℕ => (4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2))) := by
    simpa [div_eq_mul_inv] using (Ŗ.mpr                          (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
  refine ⟨(∑' p : ℕ, (4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2))) + 1, by
    have hnn : 0 ≤ ∑' p : ℕ, (4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)) :=
      tsum_nonneg fun p => by positivity
    linarith, fun w => ?_⟩
  calc ∑ p ∈ (Ioo P₀ w).filter 𝒢        , 𝒜        p / ((p : ℝ) * ((p : ℝ) - 7))
      ≤ ∑ p ∈ (Ioo P₀ w).filter 𝒢        , (4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
        refine 𝒲                 fun p hp => ?_
        have hp100 : 100 < p := lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
        have hpr : (100 : ℝ) < p := by exact_mod_cast hp100
        have hp0 : (0 : ℝ) < p := by linarith
        have hs : 0 < 𝒵         p := 𝕧.mpr             hp0
        have hlog : 𝒜        p ≤ 2 * 𝒵         p := by
          have := 𝒷                          hs
          rw [𝕩             hp0.le] at this
          linarith
        have hsub : (p : ℝ) / 2 ≤ (p : ℝ) - 7 := by linarith
        have h32 : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * 𝒵         p := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, 𝓷             hp0, 𝔈            , 𝕔                ]
        have hden1 : 0 < (p : ℝ) * ((p : ℝ) - 7) := mul_pos hp0 (by linarith)
        have hden2 : 0 < (p : ℝ) * 𝒵         p := mul_pos hp0 hs
        rw [h32, div_le_div_iff₀ hden1 hden2]
        have hmul_sq : 𝒵         p * 𝒵         p = p := 𝖒                  hp0.le
        nlinarith [mul_le_mul_of_nonneg_right hlog hden2.le]
    _ ≤ ∑' p : ℕ, (4 : ℝ) / ((p : ℝ) ^ ((3 : ℝ) / 2)) :=
        hsumm.sum_le_tsum _ (fun p _ => by positivity)
    _ ≤ _ := by linarith

/-- Key Rankin exponential sum bound:
`∑_{P₀ < p < w} (7 / (p - 7)) * (p^(c / log w) - 1) <= 7 * EinUb c + C / log w`. -/
lemma sum_h_rpow_sub_one_le (P₀ : ℕ) (hP₀ : 100 ≤ P₀) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, P₀ < w →
      ∑ p ∈ (Ioo P₀ w).filter 𝒢        ,
        (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ (c / 𝒜        w) - 1) ≤
          7 * EinUb c + C / 𝒜        w := by
  obtain ⟨C1, hC1p, h1⟩ := sum_log_pow_div_p_le 1 (by norm_num)
  obtain ⟨C2, hC2p, h2⟩ := sum_log_pow_div_p_le 2 (by norm_num)
  obtain ⟨C3, hC3p, h3⟩ := sum_log_pow_div_p_le 3 (by norm_num)
  obtain ⟨C4, hC4p, h4⟩ := sum_log_pow_div_p_le 4 (by norm_num)
  obtain ⟨C5, hC5p, h5⟩ := sum_log_pow_div_p_le 5 (by norm_num)
  obtain ⟨B, hBp, hB⟩ := sum_log_div_p_mul_sub7_le P₀ hP₀
  refine ⟨7 * (c * C1 + c ^ 2 / 2 * C2 + c ^ 3 / 6 * C3 + c ^ 4 / 24 * C4 +
      (𝒞        c / 120) * c ^ 5 * C5) + 49 * c * 𝒞        c * B + 1, by positivity, fun w hw => ?_⟩
  have hw2 : 2 ≤ w := by omega
  have hlw : 0 < 𝒜        (w : ℝ) := 𝒾            (by exact_mod_cast (by omega : 1 < w))
  have hsub_oo : (Ioo P₀ w).filter 𝒢         ⊆ (Ioo 0 w).filter 𝒢         := by
    intro p hp
    simp only [mem_filter, mem_Ioo] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hterm : ∀ p ∈ (Ioo P₀ w).filter 𝒢        ,
      (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ (c / 𝒜        w) - 1) ≤
        7 * (c / 𝒜        w * (𝒜        p / p) +
             (c ^ 2 / (2 * (𝒜        w) ^ 2)) * ((𝒜        p) ^ 2 / p) +
             (c ^ 3 / (6 * (𝒜        w) ^ 3)) * ((𝒜        p) ^ 3 / p) +
             (c ^ 4 / (24 * (𝒜        w) ^ 4)) * ((𝒜        p) ^ 4 / p) +
             ((𝒞        c / 120) * c ^ 5 / (𝒜        w) ^ 5) * ((𝒜        p) ^ 5 / p)) +
        49 * c * 𝒞        c / 𝒜        w * (𝒜        p / ((p : ℝ) * ((p : ℝ) - 7))) := by
    intro p hp
    have hp_lo := (mem_Ioo.mp (mem_filter.mp hp).1).1
    have hp_hi := (mem_Ioo.mp (mem_filter.mp hp).1).2
    have hpr : (100 : ℝ) < p := by exact_mod_cast (lt_of_le_of_lt hP₀ hp_lo)
    have hp0 : (0 : ℝ) < p := by linarith
    have hp7 : (0 : ℝ) < (p : ℝ) - 7 := by linarith
    set t := c * 𝒜        p / 𝒜        w
    have hlp_nn : 0 ≤ 𝒜        (p : ℝ) := 𝒰               (by linarith)
    have hlp_le : 𝒜        (p : ℝ) ≤ 𝒜        (w : ℝ) :=
      𝒦               hp0 (by exact_mod_cast hp_hi.le)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have htc : t ≤ c := by
      dsimp [t]
      rw [div_le_iff₀ hlw]
      exact mul_le_mul_of_nonneg_left hlp_le hc.le
    have hrpow : (p : ℝ) ^ (c / 𝒜        w) = 𝒞        t := by
      rw [𝓳                    hp0]
      dsimp [t]
      ring_nf
    rw [hrpow]
    have hsplit : (7 : ℝ) / ((p : ℝ) - 7) = 7 / (p : ℝ) + 49 / ((p : ℝ) * ((p : ℝ) - 7)) := by
      field_simp; ring
    rw [hsplit, add_mul]
    have hpoly := exp_sub_one_le_poly ht0 htc
    have hlin : 𝒞        t - 1 ≤ 𝒞        c * t := by
      have hexp_mv : 𝒞        t - 1 ≤ t * 𝒞        t := by
        have := 𝒸                   (-t)
        have hmul := mul_le_mul_of_nonneg_right this (𝓂            t).le
        rw [add_mul, one_mul, ← 𝔄           , neg_add_cancel, Real.exp_zero] at hmul
        linarith
      calc 𝒞        t - 1 ≤ t * 𝒞        t := hexp_mv
        _ ≤ t * 𝒞        c := mul_le_mul_of_nonneg_left (𝓗.mpr               htc) ht0
        _ = 𝒞        c * t := mul_comm _ _
    have hpart1 : 7 / (p : ℝ) * (𝒞        t - 1) ≤
        7 * (c / 𝒜        w * (𝒜        p / p) +
             (c ^ 2 / (2 * (𝒜        w) ^ 2)) * ((𝒜        p) ^ 2 / p) +
             (c ^ 3 / (6 * (𝒜        w) ^ 3)) * ((𝒜        p) ^ 3 / p) +
             (c ^ 4 / (24 * (𝒜        w) ^ 4)) * ((𝒜        p) ^ 4 / p) +
             ((𝒞        c / 120) * c ^ 5 / (𝒜        w) ^ 5) * ((𝒜        p) ^ 5 / p)) := by
      calc 7 / (p : ℝ) * (𝒞        t - 1)
          ≤ 7 / (p : ℝ) * (t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + (𝒞        c / 120) * t ^ 5) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = _ := by dsimp [t]; field_simp
    have hpart2 : 49 / ((p : ℝ) * ((p : ℝ) - 7)) * (𝒞        t - 1) ≤
        49 * c * 𝒞        c / 𝒜        w * (𝒜        p / ((p : ℝ) * ((p : ℝ) - 7))) := by
      calc 49 / ((p : ℝ) * ((p : ℝ) - 7)) * (𝒞        t - 1)
          ≤ 49 / ((p : ℝ) * ((p : ℝ) - 7)) * (𝒞        c * t) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
        _ = _ := by dsimp [t]; ring
    exact add_le_add hpart1 hpart2
  have hsum_k : ∀ (k : ℕ) (Ck : ℝ),
      ∑ p ∈ (Ioo 0 w).filter 𝒢        , (𝒜        p) ^ k / (p : ℝ) ≤
        (𝒜        w) ^ k / (k : ℝ) + Ck * (𝒜        w) ^ (k - 1) →
      ∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ k / (p : ℝ) ≤
        (𝒜        w) ^ k / (k : ℝ) + Ck * (𝒜        w) ^ (k - 1) := by
    intro k Ck hk
    refine le_trans (𝒯                                     hsub_oo fun p hp _ => ?_) hk
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    exact div_nonneg (pow_nonneg (𝒰               hp1) k) (𝓁               p)
  have hs1 : ∑ p ∈ (Ioo P₀ w).filter 𝒢        , 𝒜        p / (p : ℝ) ≤ 𝒜        w + C1 := by
    have := hsum_k 1 C1 (h1 w hw2)
    simpa only [pow_one, 𝓫           , div_one, 𝕚           , pow_zero, mul_one] using this
  have hs2 : ∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ 2 / (p : ℝ) ≤ (𝒜        w) ^ 2 / 2 + C2 * 𝒜        w := by
    have := hsum_k 2 C2 (h2 w hw2)
    simpa only [𝔩             , Nat.reduceSub, pow_one] using this
  have hs3 : ∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ 3 / (p : ℝ) ≤ (𝒜        w) ^ 3 / 3 + C3 * (𝒜        w) ^ 2 := by
    have := hsum_k 3 C3 (h3 w hw2)
    simpa only [𝔩             ] using this
  have hs4 : ∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ 4 / (p : ℝ) ≤ (𝒜        w) ^ 4 / 4 + C4 * (𝒜        w) ^ 3 := by
    have := hsum_k 4 C4 (h4 w hw2)
    simpa only [𝔩             ] using this
  have hs5 : ∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ 5 / (p : ℝ) ≤ (𝒜        w) ^ 5 / 5 + C5 * (𝒜        w) ^ 4 := by
    have := hsum_k 5 C5 (h5 w hw2)
    simpa only [𝔩             ] using this
  have hsB := hB w
  calc ∑ p ∈ (Ioo P₀ w).filter 𝒢        , (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ (c / 𝒜        w) - 1)
      ≤ ∑ p ∈ (Ioo P₀ w).filter 𝒢        ,
          (7 * (c / 𝒜        w * (𝒜        p / p) +
               (c ^ 2 / (2 * (𝒜        w) ^ 2)) * ((𝒜        p) ^ 2 / p) +
               (c ^ 3 / (6 * (𝒜        w) ^ 3)) * ((𝒜        p) ^ 3 / p) +
               (c ^ 4 / (24 * (𝒜        w) ^ 4)) * ((𝒜        p) ^ 4 / p) +
               ((𝒞        c / 120) * c ^ 5 / (𝒜        w) ^ 5) * ((𝒜        p) ^ 5 / p)) +
           49 * c * 𝒞        c / 𝒜        w * (𝒜        p / ((p : ℝ) * ((p : ℝ) - 7)))) :=
        𝒲                 hterm
    _ = 7 * (c / 𝒜        w * (∑ p ∈ (Ioo P₀ w).filter 𝒢        , 𝒜        p / p) +
             (c ^ 2 / (2 * (𝒜        w) ^ 2)) * (∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ 2 / p) +
             (c ^ 3 / (6 * (𝒜        w) ^ 3)) * (∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ 3 / p) +
             (c ^ 4 / (24 * (𝒜        w) ^ 4)) * (∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ 4 / p) +
             ((𝒞        c / 120) * c ^ 5 / (𝒜        w) ^ 5) * (∑ p ∈ (Ioo P₀ w).filter 𝒢        , (𝒜        p) ^ 5 / p)) +
        49 * c * 𝒞        c / 𝒜        w *
          (∑ p ∈ (Ioo P₀ w).filter 𝒢        , 𝒜        p / ((p : ℝ) * ((p : ℝ) - 7))) := by
        simp only [𝔀                     , ← 𝒪             ]
    _ ≤ 7 * (c / 𝒜        w * (𝒜        w + C1) +
             (c ^ 2 / (2 * (𝒜        w) ^ 2)) * ((𝒜        w) ^ 2 / 2 + C2 * 𝒜        w) +
             (c ^ 3 / (6 * (𝒜        w) ^ 3)) * ((𝒜        w) ^ 3 / 3 + C3 * (𝒜        w) ^ 2) +
             (c ^ 4 / (24 * (𝒜        w) ^ 4)) * ((𝒜        w) ^ 4 / 4 + C4 * (𝒜        w) ^ 3) +
             ((𝒞        c / 120) * c ^ 5 / (𝒜        w) ^ 5) * ((𝒜        w) ^ 5 / 5 + C5 * (𝒜        w) ^ 4)) +
        49 * c * 𝒞        c / 𝒜        w * B := by
        gcongr
    _ ≤ 7 * EinUb c +
        (7 * (c * C1 + c ^ 2 / 2 * C2 + c ^ 3 / 6 * C3 + c ^ 4 / 24 * C4 +
          (𝒞        c / 120) * c ^ 5 * C5) + 49 * c * 𝒞        c * B + 1) / 𝒜        w := by
        unfold EinUb
        have hlw0 : 𝒜        (w : ℝ) ≠ 0 := hlw.ne'
        have hpos : (0 : ℝ) < 1 / 𝒜        w := by positivity
        have heq : 7 * (c / 𝒜        w * (𝒜        w + C1) +
             (c ^ 2 / (2 * (𝒜        w) ^ 2)) * ((𝒜        w) ^ 2 / 2 + C2 * 𝒜        w) +
             (c ^ 3 / (6 * (𝒜        w) ^ 3)) * ((𝒜        w) ^ 3 / 3 + C3 * (𝒜        w) ^ 2) +
             (c ^ 4 / (24 * (𝒜        w) ^ 4)) * ((𝒜        w) ^ 4 / 4 + C4 * (𝒜        w) ^ 3) +
             ((𝒞        c / 120) * c ^ 5 / (𝒜        w) ^ 5) * ((𝒜        w) ^ 5 / 5 + C5 * (𝒜        w) ^ 4)) +
            49 * c * 𝒞        c / 𝒜        w * B =
            7 * (c + c ^ 2 / 4 + c ^ 3 / 18 + c ^ 4 / 96 + (𝒞        c / 600) * c ^ 5) +
            (7 * (c * C1 + c ^ 2 / 2 * C2 + c ^ 3 / 6 * C3 + c ^ 4 / 24 * C4 +
              (𝒞        c / 120) * c ^ 5 * C5) + 49 * c * 𝒞        c * B) / 𝒜        w := by
          field_simp; ring
        rw [heq]
        apply add_le_add_right
        exact div_le_div_of_nonneg_right (by linarith) hlw.le

/-- The 7-dimensional sieve product `V7 P₀ w = ∏_{P₀ < p < w, p prime} (1 - 7/p)`. -/
noncomputable def V7 (P₀ w : ℕ) : ℝ :=
  ∏ p ∈ (Ioo P₀ w).filter 𝒢        , (1 - 7 / (p : ℝ))

lemma V7_pos {P₀ w : ℕ} (hP₀ : 100 ≤ P₀) : 0 < V7 P₀ w := by
  unfold V7
  refine 𝓑               fun p hp => ?_
  have hp100 : 100 < p := lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
  have hpr : (100 : ℝ) < p := by exact_mod_cast hp100
  have : 7 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Comparison between `log (1 - 7/p)` and `7 * log (1 - 1/p)` for `p > 100`. -/
lemma abs_log_one_sub_seven_sub_seven_log_one_sub_one {p : ℕ} (hp : 100 < p) :
    |𝒜        (1 - 7 / (p : ℝ)) - 7 * 𝒜        (1 - 1 / (p : ℝ))| ≤ 100 / ((p : ℝ) ^ 2) := by
  have hpr : (100 : ℝ) < p := by exact_mod_cast hp
  have hlog2 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → -u - 2 * u ^ 2 ≤ 𝒜        (1 - u) ∧ 𝒜        (1 - u) ≤ -u := by
    intro u hu0 hu2
    have h1u : 0 < 1 - u := by linarith
    constructor
    · have h1 : -𝒜        (1 - u) ≤ u / (1 - u) := by
        rw [← Real.log_inv]
        calc 𝒜        (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := 𝒷                          (inv_pos.mpr h1u)
          _ = u / (1 - u) := by field_simp; ring
      have h2 : u / (1 - u) ≤ u + 2 * u ^ 2 := by
        rw [div_le_iff₀ h1u]
        nlinarith
      linarith
    · linarith [𝒷                          h1u]
  have hu7 := hlog2 (7 / (p : ℝ)) (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hu1 := hlog2 (1 / (p : ℝ)) (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hsq7 : 2 * (7 / (p : ℝ)) ^ 2 = 98 / (p : ℝ) ^ 2 := by ring
  have hsq1 : 7 * (2 * (1 / (p : ℝ)) ^ 2) = 14 / (p : ℝ) ^ 2 := by ring
  have hnn : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
  have hzero : -(7 / (p : ℝ)) - 7 * (-(1 / (p : ℝ))) = 0 := by ring
  rw [abs_le]
  constructor
  · have : 98 / (p : ℝ) ^ 2 ≤ 100 / (p : ℝ) ^ 2 := by linarith [show 100 / (p : ℝ) ^ 2 - 98 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) by ring]
    linarith [hu7.1, hu1.2, hsq7, this, hzero]
  · have : 14 / (p : ℝ) ^ 2 ≤ 100 / (p : ℝ) ^ 2 := by linarith [show 100 / (p : ℝ) ^ 2 - 14 / (p : ℝ) ^ 2 = 86 * (1 / (p : ℝ) ^ 2) by ring]
    linarith [hu7.2, hu1.1, hsq1, this, hzero]

/-- Mertens 3rd theorem for `V7`: both order `Θ((log w)^{-7})` and sharp ratio `V7(p)/V7(w)`. -/
lemma V7_asymptotics (P₀ : ℕ) (hP₀ : 100 ≤ P₀) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ w : ℕ, P₀ < w →
      c₁ / (𝒜        w) ^ 7 ≤ V7 P₀ w ∧ V7 P₀ w ≤ c₂ / (𝒜        w) ^ 7) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ p w : ℕ, P₀ < p → p ≤ w →
      V7 P₀ p / V7 P₀ w ≤ 𝒞        (C / 𝒜        p) * (𝒜        w / 𝒜        p) ^ 7) := by
  obtain ⟨C₃, hC₃⟩ := Mertens.E₃.abs_le
  set C₃' := max C₃ 1
  have hC₃'p : 0 < C₃' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let Ldiff (n : ℕ) : ℝ :=
    ∑ p ∈ (Ioo P₀ n).filter 𝒢        , (𝒜        (1 - 7 / (p : ℝ)) - 7 * 𝒜        (1 - 1 / (p : ℝ)))
  have hLdiff_bound : ∀ m n : ℕ, P₀ ≤ m → m ≤ n →
      |Ldiff n - Ldiff m| ≤ 200 / (m : ℝ) := by
    intro m n hm hmn
    have hm100 : 100 ≤ m := hP₀.trans hm
    have hsub : (Ioo P₀ m).filter 𝒢         ⊆ (Ioo P₀ n).filter 𝒢         := by
      intro p hp; simp only [mem_filter, mem_Ioo] at hp ⊢; exact ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hmn⟩, hp.2⟩
    have hsdiff : (Ioo P₀ n).filter 𝒢         \ (Ioo P₀ m).filter 𝒢         =
        (Ico (max (P₀ + 1) m) n).filter 𝒢         := by
      ext p; simp only [𝕖               , mem_filter, mem_Ioo, mem_Ico, max_le_iff]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩
        refine ⟨⟨⟨by omega, ?_⟩, h2⟩, hp⟩
        by_contra hlt; push Not at hlt; exact hnot ⟨⟨h1, hlt⟩, hp⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hp⟩
        exact ⟨⟨⟨by omega, h3⟩, hp⟩, fun h => by omega⟩
    dsimp [Ldiff]
    rw [← 𝖕                hsub, add_sub_cancel_right, hsdiff]
    set m' := max (P₀ + 1) m
    have hm_le_m' : m ≤ m' := le_max_right _ _
    have htele : ∀ K : ℕ, m' ≤ K →
        ∑ p ∈ Ico m' K, ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) + 1)) = 1 / (m' : ℝ) - 1 / (K : ℝ) := by
      intro K hK
      induction K, hK using 𝓾                with
      | base => simp
      | succ t ht iht =>
        have hIt : Ico m' (t + 1) = insert t (Ico m' t) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have hnt : t ∉ Ico m' t := by simp
        rw [hIt, 𝓘                 hnt, iht]
        push_cast; ring
    by_cases hmn' : n < m'
    · have hempty : (Ico m' n).filter 𝒢         = ∅ := by ext p; simp; omega
      rw [hempty, 𝓩               , abs_zero]
      positivity
    · push Not at hmn'
      calc |∑ p ∈ (Ico m' n).filter 𝒢        , (𝒜        (1 - 7 / (p : ℝ)) - 7 * 𝒜        (1 - 1 / (p : ℝ)))|
          ≤ ∑ p ∈ (Ico m' n).filter 𝒢        , |𝒜        (1 - 7 / (p : ℝ)) - 7 * 𝒜        (1 - 1 / (p : ℝ))| :=
            𝔨                         _ _
        _ ≤ ∑ p ∈ (Ico m' n).filter 𝒢        , 100 / ((p : ℝ) ^ 2) := by
            refine 𝒲                 fun p hp => ?_
            have hp_lo : P₀ + 1 ≤ p := (le_max_left _ _).trans (mem_Ico.mp (mem_filter.mp hp).1).1
            exact abs_log_one_sub_seven_sub_seven_log_one_sub_one (by omega)
        _ ≤ ∑ p ∈ Ico m' n, 200 * ((1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) + 1)) := by
            refine le_trans (𝒯                                     (𝔛                    _ _)
              (fun _ _ _ => by positivity)) (𝒲                 fun p hp => ?_)
            have hp_lo : 100 ≤ p := hm100.trans (hm_le_m'.trans (mem_Ico.mp hp).1)
            have hpr : (100 : ℝ) ≤ p := by exact_mod_cast hp_lo
            have hp0 : (0 : ℝ) < p := by linarith
            have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by linarith
            rw [div_sub_div _ _ hp0.ne' hp1.ne', mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hp0) (mul_pos hp0 hp1)]
            nlinarith
        _ = 200 * (1 / (m' : ℝ) - 1 / (n : ℝ)) := by rw [← 𝒪             , htele n hmn']
        _ ≤ 200 / (m' : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
            linarith [show 200 * (1 / (m' : ℝ)) = 200 / (m' : ℝ) by ring]
        _ ≤ 200 / (m : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm_le_m')
  let Q1 (n : ℕ) : ℝ := ∏ p ∈ (Ioc 0 n).filter 𝒢        , (1 - 1 / (p : ℝ))
  have hQ1_pos : ∀ n : ℕ, 0 < Q1 n := fun n => 𝓑               fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hV7_eq : ∀ n : ℕ, P₀ < n →
      V7 P₀ n = (Q1 (n - 1) / Q1 P₀) ^ 7 * 𝒞        (Ldiff n) := by
    intro n hn
    have hlogV : 𝒜        (V7 P₀ n) = ∑ p ∈ (Ioo P₀ n).filter 𝒢        , 𝒜        (1 - 7 / (p : ℝ)) := by
      unfold V7
      rw [𝕪            ]
      intro p hp
      have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
      have : 7 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hQ_ratio : Q1 (n - 1) / Q1 P₀ = ∏ p ∈ (Ioo P₀ n).filter 𝒢        , (1 - 1 / (p : ℝ)) := by
      unfold Q1
      have hsub : (Ioc 0 P₀).filter 𝒢         ⊆ (Ioc 0 (n - 1)).filter 𝒢         := by
        intro p hp; simp only [mem_filter, mem_Ioc] at hp ⊢; exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
      have hsdiff : (Ioc 0 (n - 1)).filter 𝒢         \ (Ioc 0 P₀).filter 𝒢         =
          (Ioo P₀ n).filter 𝒢         := by
        ext p; simp only [𝕖               , mem_filter, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩
          refine ⟨⟨?_, by omega⟩, hp⟩
          by_contra hle; push Not at hle; exact hnot ⟨⟨h1, hle⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          exact ⟨⟨⟨by omega, by omega⟩, hp⟩, fun h => by omega⟩
      rw [← ļ                 hsub, hsdiff, mul_div_cancel_right₀ _ (hQ1_pos P₀).ne']
    have hlogQ : 𝒜        ((Q1 (n - 1) / Q1 P₀) ^ 7) =
        ∑ p ∈ (Ioo P₀ n).filter 𝒢        , 7 * 𝒜        (1 - 1 / (p : ℝ)) := by
      rw [𝔤           , hQ_ratio, 𝕪            , 𝒪             ]
      · refine 𝒥                rfl fun p _ => by norm_num
      · intro p hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
        have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
    have hVpos := V7_pos (w := n) hP₀
    have hQpos : 0 < (Q1 (n - 1) / Q1 P₀) ^ 7 := pow_pos (div_pos (hQ1_pos (n - 1)) (hQ1_pos P₀)) 7
    rw [← 𝕒            hVpos, ← 𝕒            hQpos, ← 𝔄           ]
    congr 1
    rw [hlogV, hlogQ]
    dsimp [Ldiff]
    rw [𝒿                     ]
    ring
  have hQ1_mert : ∀ n : ℕ, 2 ≤ n →
      Q1 n = 𝒞        (-𝓀                           ) * 𝒞        (Mertens.E₃ (n : ℝ)) / 𝒜        (n : ℝ) := by
    intro n hn
    have h := Mertens.prod_one_minus_div_prime_eq (x := (n : ℝ)) (by exact_mod_cast (by omega : 1 < n))
    simpa [Q1, 𝓶                ] using h
  have hlog_pred : ∀ n : ℕ, 100 < n →
      𝒜        ((n - 1 : ℕ) : ℝ) ≤ 𝒜        (n : ℝ) ∧
      𝒜        (n : ℝ) ≤ 𝒜        ((n - 1 : ℕ) : ℝ) + 2 / (n : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    constructor
    · exact 𝒦               hn1 (by exact_mod_cast (by omega : n - 1 ≤ n))
    · have hdiv : 𝒜        (n : ℝ) - 𝒜        ((n - 1 : ℕ) : ℝ) = 𝒜        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) :=
        (𝓣            hn0.ne' hn1.ne').symm
      have h1 : 𝒜        ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 :=
        𝒷                          (div_pos hn0 hn1)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [𝕷            (by omega : 1 ≤ n), 𝓫           ]
      have hnr : (100 : ℝ) < n := by exact_mod_cast hn
      have h2 : (n : ℝ) / ((n : ℝ) - 1) - 1 ≤ 2 / (n : ℝ) := by
        have hsub0 : (n : ℝ) - 1 ≠ 0 := by linarith
        have : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by field_simp; ring
        rw [this, div_le_div_iff₀ (by linarith) hn0]
        linarith
      rw [hcast] at h1
      conv_rhs at hdiv => rw [hcast]
      linarith [hdiv, h1, h2]
  have hlog_ge2 : ∀ n : ℕ, 100 ≤ n → 2 ≤ 𝒜        (n : ℝ) := by
    intro n hn
    have hexp2 : 𝒞        2 ≤ (n : ℝ) := by
      have h1 : 𝒞        1 < 3 := lt_trans 𝔧                  (by norm_num)
      have h2 : 𝒞        2 = 𝒞        1 * 𝒞        1 := by rw [← 𝔄           ]; norm_num
      have hnr : (100 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [𝓂            1]
    exact (𝔳                      (by exact_mod_cast (by omega : 0 < n))).mpr hexp2
  constructor
  · let K := 𝒞        (-7 * 𝓀                           ) / (Q1 P₀) ^ 7
    have hKpos : 0 < K := div_pos (𝓂            _) (pow_pos (hQ1_pos P₀) 7)
    refine ⟨K * 𝒞        (-7 * C₃' - 2) / 2 ^ 7, K * 𝒞        (7 * C₃' + 2) * 2 ^ 7,
      by positivity, by positivity, fun w hw => ?_⟩
    have hw100 : 100 < w := lt_of_le_of_lt hP₀ hw
    have hl1 := hlog_ge2 (w - 1) (by omega)
    have hl2 := hlog_ge2 w (by omega)
    have hlp := hlog_pred w hw100
    have hlog_ratio_ub : 𝒜        (w : ℝ) / 𝒜        ((w - 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 2 / (w : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < w))]; exact_mod_cast (by omega : 2 ≤ w)
      linarith
    have hlog_ratio_lb : 1 ≤ 𝒜        (w : ℝ) / 𝒜        ((w - 1 : ℕ) : ℝ) :=
      (one_le_div (by linarith)).mpr hlp.1
    have hE3 := hC₃ ((w - 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 2 ≤ w - 1))
    have hE3' : |Mertens.E₃ ((w - 1 : ℕ) : ℝ)| ≤ C₃' := by
      have h1 : C₃ / 𝒜        ((w - 1 : ℕ) : ℝ) ≤ C₃' / 1 := by
        calc C₃ / 𝒜        ((w - 1 : ℕ) : ℝ)
            ≤ C₃' / 𝒜        ((w - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
          _ ≤ C₃' / 1 := div_le_div_of_nonneg_left hC₃'p.le zero_lt_one (by linarith)
      linarith [div_one C₃']
    have hLd := hLdiff_bound P₀ w le_rfl hw.le
    have hLd0 : Ldiff P₀ = 0 := by
      dsimp [Ldiff]
      have : (Ioo P₀ P₀).filter 𝒢         = ∅ := by ext x; simp
      rw [this, 𝓩               ]
    rw [hLd0, sub_zero] at hLd
    have hLd2 : |Ldiff w| ≤ 2 := by
      have : 200 / (P₀ : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < P₀))]
        have : (100 : ℝ) ≤ P₀ := by exact_mod_cast hP₀
        linarith
      exact hLd.trans this
    rw [hV7_eq w hw, hQ1_mert (w - 1) (by omega)]
    have hrew : (𝒞        (-𝓀                           ) * 𝒞        (Mertens.E₃ ((w - 1 : ℕ) : ℝ)) /
        𝒜        ((w - 1 : ℕ) : ℝ) / Q1 P₀) ^ 7 * 𝒞        (Ldiff w) =
        K * 𝒞        (7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) + Ldiff w) *
          (𝒜        (w : ℝ) / 𝒜        ((w - 1 : ℕ) : ℝ)) ^ 7 / (𝒜        (w : ℝ)) ^ 7 := by
      dsimp [K]
      simp only [div_pow, mul_pow, ← 𝓮               ]
      rw [𝔄           ]
      have hQ0 := (hQ1_pos P₀).ne'
      have hlw0 : 𝒜        (w : ℝ) ≠ 0 := by linarith
      have hlwm0 : 𝒜        ((w - 1 : ℕ) : ℝ) ≠ 0 := by linarith
      have he1 : ((7 : ℕ) : ℝ) * (-𝓀                           ) = -7 * 𝓀                            := by push_cast; ring
      have he2 : ((7 : ℕ) : ℝ) * Mertens.E₃ ((w - 1 : ℕ) : ℝ) = 7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) := by norm_num
      rw [he1, he2]
      field_simp
    rw [hrew]
    have hE_abs := abs_le.mp hE3'
    have hL_abs := abs_le.mp hLd2
    constructor
    · apply div_le_div_of_nonneg_right _ (pow_nonneg (by linarith) 7)
      have hexp : 𝒞        (-7 * C₃' - 2) ≤ 𝒞        (7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) + Ldiff w) :=
        𝓗.mpr               (by linarith)
      have hrat : (1 : ℝ) ≤ (𝒜        (w : ℝ) / 𝒜        ((w - 1 : ℕ) : ℝ)) ^ 7 :=
        one_le_pow₀ hlog_ratio_lb
      have hdiv2 : K * 𝒞        (-7 * C₃' - 2) / 2 ^ 7 ≤ K * 𝒞        (-7 * C₃' - 2) := by
        apply div_le_self (by positivity); norm_num
      calc K * 𝒞        (-7 * C₃' - 2) / 2 ^ 7
          ≤ K * 𝒞        (-7 * C₃' - 2) := hdiv2
        _ ≤ K * 𝒞        (7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) + Ldiff w) :=
            mul_le_mul_of_nonneg_left hexp hKpos.le
        _ ≤ K * 𝒞        (7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) + Ldiff w) *
              (𝒜        (w : ℝ) / 𝒜        ((w - 1 : ℕ) : ℝ)) ^ 7 :=
            le_mul_of_one_le_right (by positivity) hrat
    · apply div_le_div_of_nonneg_right _ (pow_nonneg (by linarith) 7)
      have hexp : 𝒞        (7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) + Ldiff w) ≤ 𝒞        (7 * C₃' + 2) :=
        𝓗.mpr               (by linarith)
      have hrat : (𝒜        (w : ℝ) / 𝒜        ((w - 1 : ℕ) : ℝ)) ^ 7 ≤ 2 ^ 7 :=
        pow_le_pow_left₀ (by linarith) hlog_ratio_ub 7
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hKpos.le) hrat (by positivity) (by positivity)
  · refine ⟨28 * C₃' + 220, by positivity, fun p w hp hpw => ?_⟩
    have hp100 : 100 < p := lt_of_le_of_lt hP₀ hp
    have hw100 : 100 < w := lt_of_lt_of_le hp100 hpw
    have hwP₀ : P₀ < w := lt_of_lt_of_le hp hpw
    rw [hV7_eq p hp, hV7_eq w hwP₀, hQ1_mert (p - 1) (by omega), hQ1_mert (w - 1) (by omega)]
    have hlp_ge : 2 ≤ 𝒜        ((p - 1 : ℕ) : ℝ) := hlog_ge2 (p - 1) (by omega)
    have hlw_ge : 2 ≤ 𝒜        ((w - 1 : ℕ) : ℝ) := hlog_ge2 (w - 1) (by omega)
    have hlp0 : 0 < 𝒜        (p : ℝ) := by linarith [hlog_ge2 p (by omega)]
    have hlw0 : 0 < 𝒜        (w : ℝ) := by linarith [hlog_ge2 w (by omega)]
    have hsimp :
        ((𝒞        (-𝓀                           ) * 𝒞        (Mertens.E₃ ((p - 1 : ℕ) : ℝ)) /
            𝒜        ((p - 1 : ℕ) : ℝ) / Q1 P₀) ^ 7 * 𝒞        (Ldiff p)) /
        ((𝒞        (-𝓀                           ) * 𝒞        (Mertens.E₃ ((w - 1 : ℕ) : ℝ)) /
            𝒜        ((w - 1 : ℕ) : ℝ) / Q1 P₀) ^ 7 * 𝒞        (Ldiff w)) =
        𝒞        (7 * Mertens.E₃ ((p - 1 : ℕ) : ℝ) - 7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) - (Ldiff w - Ldiff p)) *
          (𝒜        ((w - 1 : ℕ) : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ)) ^ 7 := by
      have hQ0 := (hQ1_pos P₀).ne'
      have h1 : 𝒜        ((p - 1 : ℕ) : ℝ) ≠ 0 := by linarith
      have h2 : 𝒜        ((w - 1 : ℕ) : ℝ) ≠ 0 := by linarith
      have h3 : 𝒞        (-𝓀                           ) ≠ 0 := (𝓂            _).ne'
      have h4 : 𝒞        (Mertens.E₃ ((w - 1 : ℕ) : ℝ)) ≠ 0 := (𝓂            _).ne'
      have h5 : 𝒞        (Ldiff w) ≠ 0 := (𝓂            _).ne'
      simp only [div_pow, mul_pow, ← 𝓮               ]
      rw [𝕰           , 𝕰           , 𝕰           ]
      have he1 : ((7 : ℕ) : ℝ) * Mertens.E₃ ((p - 1 : ℕ) : ℝ) = 7 * Mertens.E₃ ((p - 1 : ℕ) : ℝ) := by norm_num
      have he2 : ((7 : ℕ) : ℝ) * Mertens.E₃ ((w - 1 : ℕ) : ℝ) = 7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) := by norm_num
      rw [he1, he2]
      field_simp
    rw [hsimp]
    have hlogp_pred := hlog_pred p hp100
    have hlogw_pred := hlog_pred w hw100
    have hratio_p : 𝒜        (p : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ) ≤ 𝒞        (2 / 𝒜        (p : ℝ)) := by
      have h1 : 𝒜        (p : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ) ≤ 1 + 2 / ((p : ℝ) * 𝒜        ((p - 1 : ℕ) : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        have hmul : (1 + 2 / ((p : ℝ) * 𝒜        ((p - 1 : ℕ) : ℝ))) * 𝒜        ((p - 1 : ℕ) : ℝ) =
            𝒜        ((p - 1 : ℕ) : ℝ) + 2 / (p : ℝ) := by
          have : 𝒜        ((p - 1 : ℕ) : ℝ) ≠ 0 := by linarith
          field_simp
        linarith [hlogp_pred.2]
      have h2 : 2 / ((p : ℝ) * 𝒜        ((p - 1 : ℕ) : ℝ)) ≤ 2 / 𝒜        (p : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) hlp0
        have hp_log : 𝒜        (p : ℝ) ≤ (p : ℝ) := (𝒷                          (by exact_mod_cast (by omega : 0 < p))).trans (by linarith)
        nlinarith [hlp_ge]
      calc 𝒜        (p : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ)
          ≤ 1 + 2 / ((p : ℝ) * 𝒜        ((p - 1 : ℕ) : ℝ)) := h1
        _ ≤ 1 + 2 / 𝒜        (p : ℝ) := by linarith
        _ ≤ 𝒞        (2 / 𝒜        (p : ℝ)) := by linarith [𝒸                   (2 / 𝒜        (p : ℝ))]
    have hpow_ratio : (𝒜        ((w - 1 : ℕ) : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ)) ^ 7 ≤
        𝒞        (14 / 𝒜        (p : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ)) ^ 7 := by
      have h1 : 𝒜        ((w - 1 : ℕ) : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ) ≤
          𝒞        (2 / 𝒜        (p : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ)) := by
        calc 𝒜        ((w - 1 : ℕ) : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ)
            ≤ 𝒜        (w : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hlogw_pred.1 (by linarith)
          _ = (𝒜        (p : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ)) := by
              have : 𝒜        (p : ℝ) ≠ 0 := hlp0.ne'
              field_simp
          _ ≤ 𝒞        (2 / 𝒜        (p : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hratio_p (by positivity)
      calc (𝒜        ((w - 1 : ℕ) : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ)) ^ 7
          ≤ (𝒞        (2 / 𝒜        (p : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ))) ^ 7 :=
            pow_le_pow_left₀ (by positivity) h1 7
        _ = 𝒞        (14 / 𝒜        (p : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ)) ^ 7 := by
            rw [mul_pow, ← 𝓮               ]
            congr 2; norm_num; ring
    have hlp_half : 𝒜        (p : ℝ) / 2 ≤ 𝒜        ((p - 1 : ℕ) : ℝ) := by
      have : 2 / (p : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < p))]; exact_mod_cast (by omega : 2 ≤ p)
      linarith [hlogp_pred.2, hlp_ge]
    have hE3p : |Mertens.E₃ ((p - 1 : ℕ) : ℝ)| ≤ 2 * C₃' / 𝒜        (p : ℝ) := by
      have h1 := hC₃ ((p - 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 2 ≤ p - 1))
      calc |Mertens.E₃ ((p - 1 : ℕ) : ℝ)|
          ≤ C₃ / 𝒜        ((p - 1 : ℕ) : ℝ) := h1
        _ ≤ C₃' / 𝒜        ((p - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ C₃' / (𝒜        (p : ℝ) / 2) := div_le_div_of_nonneg_left hC₃'p.le (by positivity) hlp_half
        _ = 2 * C₃' / 𝒜        (p : ℝ) := by ring
    have hE3w : |Mertens.E₃ ((w - 1 : ℕ) : ℝ)| ≤ 2 * C₃' / 𝒜        (p : ℝ) := by
      have h1 := hC₃ ((w - 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 2 ≤ w - 1))
      have hpw_log : 𝒜        ((p - 1 : ℕ) : ℝ) ≤ 𝒜        ((w - 1 : ℕ) : ℝ) :=
        𝒦               (by exact_mod_cast (by omega : 0 < p - 1)) (by exact_mod_cast (by omega : p - 1 ≤ w - 1))
      calc |Mertens.E₃ ((w - 1 : ℕ) : ℝ)|
          ≤ C₃ / 𝒜        ((w - 1 : ℕ) : ℝ) := h1
        _ ≤ C₃' / 𝒜        ((w - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ C₃' / (𝒜        (p : ℝ) / 2) := div_le_div_of_nonneg_left hC₃'p.le (by positivity) (hlp_half.trans hpw_log)
        _ = 2 * C₃' / 𝒜        (p : ℝ) := by ring
    have hLdpw : |Ldiff w - Ldiff p| ≤ 200 / 𝒜        (p : ℝ) := by
      have h1 := hLdiff_bound p w hp.le hpw
      have hp_log : 𝒜        (p : ℝ) ≤ (p : ℝ) :=
        (𝒷                          (by exact_mod_cast (by omega : 0 < p))).trans (by linarith)
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hlp0 hp_log)
    have hexp_bound :
        7 * Mertens.E₃ ((p - 1 : ℕ) : ℝ) - 7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) - (Ldiff w - Ldiff p) +
          14 / 𝒜        (p : ℝ) ≤ (28 * C₃' + 220) / 𝒜        (p : ℝ) := by
      have h1 := (abs_le.mp hE3p).2
      have h2 := (abs_le.mp hE3w).1
      have h3 := (abs_le.mp hLdpw).1
      have hpos : (0 : ℝ) < 6 / 𝒜        (p : ℝ) := by positivity
      linarith [show (28 * C₃' + 220) / 𝒜        (p : ℝ) =
        7 * (2 * C₃' / 𝒜        (p : ℝ)) + 7 * (2 * C₃' / 𝒜        (p : ℝ)) +
        200 / 𝒜        (p : ℝ) + 14 / 𝒜        (p : ℝ) + 6 / 𝒜        (p : ℝ) by ring]
    calc 𝒞        (7 * Mertens.E₃ ((p - 1 : ℕ) : ℝ) - 7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) - (Ldiff w - Ldiff p)) *
            (𝒜        ((w - 1 : ℕ) : ℝ) / 𝒜        ((p - 1 : ℕ) : ℝ)) ^ 7
        ≤ 𝒞        (7 * Mertens.E₃ ((p - 1 : ℕ) : ℝ) - 7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) - (Ldiff w - Ldiff p)) *
            (𝒞        (14 / 𝒜        (p : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ)) ^ 7) :=
          mul_le_mul_of_nonneg_left hpow_ratio (𝓂            _).le
      _ = 𝒞        (7 * Mertens.E₃ ((p - 1 : ℕ) : ℝ) - 7 * Mertens.E₃ ((w - 1 : ℕ) : ℝ) - (Ldiff w - Ldiff p) +
            14 / 𝒜        (p : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ)) ^ 7 := by
          rw [𝔄           , mul_assoc]
      _ ≤ 𝒞        ((28 * C₃' + 220) / 𝒜        (p : ℝ)) * (𝒜        (w : ℝ) / 𝒜        (p : ℝ)) ^ 7 :=
          mul_le_mul_of_nonneg_right (𝓗.mpr               hexp_bound) (by positivity)

/-- Upper bound for `∏_{P₀ < p <= R} (1 + 7/p) <= C * (log R)^7`. -/
lemma prod_one_add_seven_div_p_le (P₀ : ℕ) (hP₀ : 100 ≤ P₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 2 ≤ R →
      ∏ p ∈ (Ioc P₀ R).filter 𝒢        , (1 + 7 / (p : ℝ)) ≤ C * (𝒜        R) ^ 7 := by
  obtain ⟨c₁, _, hc₁p, _, hV⟩ := (V7_asymptotics P₀ hP₀).1
  refine ⟨max (1 / c₁) 1 * 𝒞        10, by positivity, fun R hR => ?_⟩
  by_cases hRP : R ≤ P₀
  · have hempty : (Ioc P₀ R).filter 𝒢         = ∅ := by ext x; simp; omega
    rw [hempty, 𝖐                ]
    have hlog2 : (1 / 2 : ℝ) ≤ 𝒜        (R : ℝ) := by
      have := Real.log_two_gt_d9
      have hle : 𝒜        2 ≤ 𝒜        (R : ℝ) := 𝒦               (by norm_num) (by exact_mod_cast hR)
      linarith
    have hpow : (1 / 128 : ℝ) ≤ (𝒜        (R : ℝ)) ^ 7 := by
      calc (1 / 128 : ℝ) = (1 / 2 : ℝ) ^ 7 := by norm_num
        _ ≤ (𝒜        (R : ℝ)) ^ 7 := pow_le_pow_left₀ (by norm_num) hlog2 7
    have hexp10 : (128 : ℝ) ≤ 𝒞        10 := by
      have h1 : (2 : ℝ) ≤ 𝒞        1 := le_trans (by norm_num) (𝒸                   1)
      have h10 : (2 : ℝ) ^ 10 ≤ 𝒞        10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, 𝓮               ]
        exact pow_le_pow_left₀ (by norm_num) h1 10
      linarith [show (2 : ℝ) ^ 10 = 1024 by norm_num]
    have hm1 : (1 : ℝ) ≤ max (1 / c₁) 1 := le_max_right _ _
    have h12 : (128 : ℝ) ≤ max (1 / c₁) 1 * 𝒞        10 := by
      calc (128 : ℝ) = 1 * 128 := by norm_num
        _ ≤ max (1 / c₁) 1 * 𝒞        10 := mul_le_mul hm1 hexp10 (by norm_num) (by positivity)
    calc (1 : ℝ) = 128 * (1 / 128) := by norm_num
      _ ≤ (max (1 / c₁) 1 * 𝒞        10) * (𝒜        (R : ℝ)) ^ 7 :=
          mul_le_mul h12 hpow (by norm_num) (by positivity)
  · push Not at hRP
    have hprod_le : ∏ p ∈ (Ioc P₀ R).filter 𝒢        , (1 + 7 / (p : ℝ)) ≤ (V7 P₀ (R + 1))⁻¹ := by
      unfold V7
      have hset : (Ioc P₀ R).filter 𝒢         = (Ioo P₀ (R + 1)).filter 𝒢         := by
        ext p; simp only [mem_filter, mem_Ioc, mem_Ioo]
        constructor <;> rintro ⟨⟨_, _⟩, hp⟩ <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      rw [hset, ← 𝕦                      ]
      refine 𝕺                   (fun _ _ => by positivity) fun p hp => ?_
      have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
      have hpos : 0 < 1 - 7 / (p : ℝ) := by
        have : 7 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      rw [inv_eq_one_div, le_div_iff₀ hpos]
      have : (1 + 7 / (p : ℝ)) * (1 - 7 / (p : ℝ)) = 1 - 49 / (p : ℝ) ^ 2 := by ring
      rw [this]
      linarith [show (0 : ℝ) ≤ 49 / (p : ℝ) ^ 2 by positivity]
    have hVR := (hV (R + 1) (by omega)).1
    have hVpos := V7_pos (w := R + 1) hP₀
    have hlogR1_pos : 0 < 𝒜        ((R + 1 : ℕ) : ℝ) := 𝒾            (by exact_mod_cast (by omega : 1 < R + 1))
    have hinv_le : (V7 P₀ (R + 1))⁻¹ ≤ (1 / c₁) * (𝒜        ((R + 1 : ℕ) : ℝ)) ^ 7 := by
      rw [inv_le_comm₀ hVpos (by positivity)]
      have : ((1 / c₁) * (𝒜        ((R + 1 : ℕ) : ℝ)) ^ 7)⁻¹ = c₁ / (𝒜        ((R + 1 : ℕ) : ℝ)) ^ 7 := by
        field_simp
      rw [this]; exact hVR
    have hlog_R1 : 𝒜        ((R + 1 : ℕ) : ℝ) ≤ 2 * 𝒜        (R : ℝ) := by
      have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
      have hsq : ((R + 1 : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by push_cast; nlinarith
      calc 𝒜        ((R + 1 : ℕ) : ℝ)
          ≤ 𝒜        ((R : ℝ) ^ 2) := 𝒦               (by positivity) hsq
        _ = 2 * 𝒜        (R : ℝ) := by rw [𝔤           ]; norm_num
    have hexp10 : (2 : ℝ) ^ 7 ≤ 𝒞        10 := by
      have h1 : (2 : ℝ) ≤ 𝒞        1 := le_trans (by norm_num) (𝒸                   1)
      have h10 : (2 : ℝ) ^ 10 ≤ 𝒞        10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, 𝓮               ]
        exact pow_le_pow_left₀ (by norm_num) h1 10
      linarith [show (2 : ℝ) ^ 10 = 1024 by norm_num, show (2 : ℝ) ^ 7 = 128 by norm_num]
    calc ∏ p ∈ (Ioc P₀ R).filter 𝒢        , (1 + 7 / (p : ℝ))
        ≤ (1 / c₁) * (𝒜        ((R + 1 : ℕ) : ℝ)) ^ 7 := hprod_le.trans hinv_le
      _ ≤ (1 / c₁) * (2 * 𝒜        (R : ℝ)) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogR1_pos.le hlog_R1 7) (by positivity)
      _ = (1 / c₁) * (2 : ℝ) ^ 7 * (𝒜        (R : ℝ)) ^ 7 := by ring
      _ ≤ max (1 / c₁) 1 * 𝒞        10 * (𝒜        (R : ℝ)) ^ 7 := by
          have h1 : 1 / c₁ ≤ max (1 / c₁) 1 := le_max_left _ _
          have h2 : (1 / c₁) * (2 : ℝ) ^ 7 ≤ max (1 / c₁) 1 * 𝒞        10 :=
            mul_le_mul h1 hexp10 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (𝒰               (by exact_mod_cast (by omega : 1 ≤ R))) 7)

/-- Richert bin sum bound from Mertens 1st and 2nd theorems! -/
lemma sum_richert_bin_le {t₀ t₁ u : ℝ} (ht₀ : 0 < t₀) (ht01 : t₀ < t₁) (ht₁ : t₁ < 1) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        ,
        (1 - u * 𝒜        p / 𝒜        X) * (7 / (p : ℝ)) ≤
          7 * (𝒜        (t₁ / t₀) - u * (t₁ - t₀)) + C / 𝒜        X := by
  obtain ⟨C₁, hC₁p, hE₁⟩ := Mertens.E₁p.bounded
  set C₂ := 𝒜        4 + 6 + Mertens.E₁
  have hC₂p : 0 < C₂ := by
    have hE1nn : 0 ≤ Mertens.E₁ := tsum_nonneg fun p => Mertens.E₁.summand_nonneg p
    have hl4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
    dsimp [C₂]; linarith
  refine ⟨7 * (4 * C₂ / t₀ + 2 * u * C₁ + 2 / t₀ + 2 * u + 10), by positivity, ?_⟩
  have hev0 : ∀ᶠ X : ℕ in atTop, (4 : ℝ) ≤ (X : ℝ) ^ t₀ :=
    (tendsto_rpow_atTop ht₀).comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 4
  have hev_log : ∀ᶠ X : ℕ in atTop, (2 / t₀ : ℝ) ≤ 𝒜        (X : ℝ) :=
    (𝓪.comp                      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 / t₀)
  filter_upwards [hev0, hev_log, eventually_ge_atTop 100] with X hX0 hXlog hX100
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hlX : 0 < 𝒜        (X : ℝ) := 𝒾            hX1
  set a := ⌈(X : ℝ) ^ t₀⌉₊ - 1
  set b := ⌈(X : ℝ) ^ t₁⌉₊ - 1
  have hXt0_le_Xt1 : (X : ℝ) ^ t₀ ≤ (X : ℝ) ^ t₁ :=
    𝓅                                hX1.le ht01.le
  have hceil0_ge : 4 ≤ ⌈(X : ℝ) ^ t₀⌉₊ := by
    have : (4 : ℝ) ≤ (⌈(X : ℝ) ^ t₀⌉₊ : ℝ) := hX0.trans (𝔏           _)
    exact_mod_cast this
  have ha_ge : 3 ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by
    dsimp [a, b]
    have : ⌈(X : ℝ) ^ t₀⌉₊ ≤ ⌈(X : ℝ) ^ t₁⌉₊ := 𝔯             hXt0_le_Xt1
    omega
  have hset : (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢         =
      (Ioc 0 b).filter 𝒢         \ (Ioc 0 a).filter 𝒢         := by
    ext p; simp only [mem_filter, mem_Ico, 𝕖               , mem_Ioc]
    dsimp [a, b]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨⟨hp.pos, by omega⟩, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, by omega⟩, hp⟩
      by_contra hlt; push Not at hlt
      exact hnot ⟨⟨hp.pos, by omega⟩, hp⟩
  have hsub : (Ioc 0 a).filter 𝒢         ⊆ (Ioc 0 b).filter 𝒢         := by
    intro p hp; simp only [mem_filter, mem_Ioc] at hp ⊢; exact ⟨⟨hp.1.1, hp.1.2.trans hab⟩, hp.2⟩
  have hrew :
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        ,
        (1 - u * 𝒜        p / 𝒜        X) * (7 / (p : ℝ)) =
      7 * ((∑ p ∈ (Ioc 0 b).filter 𝒢        , (1 : ℝ) / p) -
           (∑ p ∈ (Ioc 0 a).filter 𝒢        , (1 : ℝ) / p)) -
      (7 * u / 𝒜        X) * ((∑ p ∈ (Ioc 0 b).filter 𝒢        , 𝒜        p / p) -
           (∑ p ∈ (Ioc 0 a).filter 𝒢        , 𝒜        p / p)) := by
    rw [hset]
    have hsplit : ∀ f : ℕ → ℝ,
        ∑ p ∈ (Ioc 0 b).filter 𝒢         \ (Ioc 0 a).filter 𝒢        , f p =
          (∑ p ∈ (Ioc 0 b).filter 𝒢        , f p) - (∑ p ∈ (Ioc 0 a).filter 𝒢        , f p) := by
      intro f
      have := 𝖕                hsub (f := f)
      linarith
    calc ∑ p ∈ (Ioc 0 b).filter 𝒢         \ (Ioc 0 a).filter 𝒢        ,
            (1 - u * 𝒜        p / 𝒜        X) * (7 / (p : ℝ))
        = ∑ p ∈ (Ioc 0 b).filter 𝒢         \ (Ioc 0 a).filter 𝒢        ,
            (7 * ((1 : ℝ) / p) - (7 * u / 𝒜        X) * (𝒜        p / p)) := by
          refine 𝒥                rfl fun p _ => by ring
      _ = 7 * (∑ p ∈ (Ioc 0 b).filter 𝒢         \ (Ioc 0 a).filter 𝒢        , (1 : ℝ) / p) -
          (7 * u / 𝒜        X) * (∑ p ∈ (Ioc 0 b).filter 𝒢         \ (Ioc 0 a).filter 𝒢        , 𝒜        p / p) := by
          rw [𝒿                     , ← 𝒪             , ← 𝒪             ]
      _ = _ := by rw [hsplit, hsplit]
  rw [hrew]
  have ha_bounds : (X : ℝ) ^ t₀ - 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ) ^ t₀ := by
    dsimp [a]
    have h1 : 1 ≤ ⌈(X : ℝ) ^ t₀⌉₊ := by omega
    rw [𝕷            h1, 𝓫           ]
    constructor
    · linarith [𝔏           ((X : ℝ) ^ t₀)]
    · linarith [𝔒                   (show (0 : ℝ) ≤ (X : ℝ) ^ t₀ by positivity)]
  have hb_bounds : (X : ℝ) ^ t₁ - 1 ≤ (b : ℝ) ∧ (b : ℝ) ≤ (X : ℝ) ^ t₁ := by
    dsimp [b]
    have h1 : 1 ≤ ⌈(X : ℝ) ^ t₁⌉₊ := by
      have : ⌈(X : ℝ) ^ t₀⌉₊ ≤ ⌈(X : ℝ) ^ t₁⌉₊ := 𝔯             hXt0_le_Xt1
      omega
    rw [𝕷            h1, 𝓫           ]
    constructor
    · linarith [𝔏           ((X : ℝ) ^ t₁)]
    · linarith [𝔒                   (show (0 : ℝ) ≤ (X : ℝ) ^ t₁ by positivity)]
  have hloga_ub : 𝒜        (a : ℝ) ≤ t₀ * 𝒜        (X : ℝ) := by
    calc 𝒜        (a : ℝ) ≤ 𝒜        ((X : ℝ) ^ t₀) :=
          𝒦               (by exact_mod_cast (by omega : 0 < a)) ha_bounds.2
      _ = t₀ * 𝒜        (X : ℝ) := by rw [𝓛             hXp]
  have hloga_lb : t₀ * 𝒜        (X : ℝ) - 1 ≤ 𝒜        (a : ℝ) := by
    have hhalf : (X : ℝ) ^ t₀ / 2 ≤ (a : ℝ) := by linarith [ha_bounds.1, hX0]
    have h1 : 𝒜        ((X : ℝ) ^ t₀ / 2) ≤ 𝒜        (a : ℝ) :=
      𝒦               (by positivity) hhalf
    rw [𝓣            (by positivity) (by norm_num), 𝓛             hXp] at h1
    have hlog2 : 𝒜        2 ≤ 1 := by
      exact (𝓃                      (by norm_num)).mpr (le_trans (by norm_num) (𝒸                   1))
    linarith
  have hlogb_ub : 𝒜        (b : ℝ) ≤ t₁ * 𝒜        (X : ℝ) := by
    calc 𝒜        (b : ℝ) ≤ 𝒜        ((X : ℝ) ^ t₁) :=
          𝒦               (by exact_mod_cast (by omega : 0 < b)) hb_bounds.2
      _ = t₁ * 𝒜        (X : ℝ) := by rw [𝓛             hXp]
  have hlogb_lb : t₁ * 𝒜        (X : ℝ) - 1 ≤ 𝒜        (b : ℝ) := by
    have hhalf : (X : ℝ) ^ t₁ / 2 ≤ (b : ℝ) := by linarith [hb_bounds.1, hX0, hXt0_le_Xt1]
    have h1 : 𝒜        ((X : ℝ) ^ t₁ / 2) ≤ 𝒜        (b : ℝ) :=
      𝒦               (by positivity) hhalf
    rw [𝓣            (by positivity) (by norm_num), 𝓛             hXp] at h1
    have hlog2 : 𝒜        2 ≤ 1 := by
      exact (𝓃                      (by norm_num)).mpr (le_trans (by norm_num) (𝒸                   1))
    linarith
  have hloga_ge_half : t₀ * 𝒜        (X : ℝ) / 2 ≤ 𝒜        (a : ℝ) := by
    have : 2 ≤ t₀ * 𝒜        (X : ℝ) := by
      have := mul_le_mul_of_nonneg_left hXlog ht₀.le
      rwa [mul_div_cancel₀ _ ht₀.ne'] at this
    linarith
  have hloga_pos : 0 < 𝒜        (a : ℝ) := by linarith [mul_pos ht₀ hlX]
  have hlogb_ge_half : t₀ * 𝒜        (X : ℝ) / 2 ≤ 𝒜        (b : ℝ) :=
    hloga_ge_half.trans (𝒦               (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab))
  have hE2a := abs_le.mp (Mertens.E₂p.abs_le (x := (a : ℝ)) (by exact_mod_cast (by omega : 2 ≤ a)))
  have hE2b := abs_le.mp (Mertens.E₂p.abs_le (x := (b : ℝ)) (by exact_mod_cast (by omega : 2 ≤ b)))
  have hS2_diff :
      (∑ p ∈ (Ioc 0 b).filter 𝒢        , (1 : ℝ) / p) -
      (∑ p ∈ (Ioc 0 a).filter 𝒢        , (1 : ℝ) / p) ≤
        𝒜        (t₁ / t₀) + (4 * C₂ / t₀ + 2 / t₀) / 𝒜        (X : ℝ) := by
    have ha_eq : Mertens.E₂p (a : ℝ) = (∑ p ∈ (Ioc 0 a).filter 𝒢        , (1 : ℝ) / p) - 𝒜        (𝒜        (a : ℝ)) - Mertens.M := by
      simp [Mertens.E₂p, 𝓶                ]
    have hb_eq : Mertens.E₂p (b : ℝ) = (∑ p ∈ (Ioc 0 b).filter 𝒢        , (1 : ℝ) / p) - 𝒜        (𝒜        (b : ℝ)) - Mertens.M := by
      simp [Mertens.E₂p, 𝓶                ]
    have hloglog : 𝒜        (𝒜        (b : ℝ)) - 𝒜        (𝒜        (a : ℝ)) ≤
        𝒜        (t₁ / t₀) + (2 / t₀) / 𝒜        (X : ℝ) := by
      have h1 : 𝒜        (𝒜        (b : ℝ)) ≤ 𝒜        (t₁ * 𝒜        (X : ℝ)) :=
        𝒦               (by linarith) hlogb_ub
      have h2 : 𝒜        (t₀ * 𝒜        (X : ℝ)) - 𝒜        (𝒜        (a : ℝ)) ≤ (2 / t₀) / 𝒜        (X : ℝ) := by
        rw [← 𝓣            (by positivity) hloga_pos.ne']
        calc 𝒜        (t₀ * 𝒜        (X : ℝ) / 𝒜        (a : ℝ))
            ≤ t₀ * 𝒜        (X : ℝ) / 𝒜        (a : ℝ) - 1 := 𝒷                          (by positivity)
          _ = (t₀ * 𝒜        (X : ℝ) - 𝒜        (a : ℝ)) / 𝒜        (a : ℝ) := by field_simp
          _ ≤ 1 / (t₀ * 𝒜        (X : ℝ) / 2) :=
              div_le_div₀ zero_le_one (by linarith) (by positivity) hloga_ge_half
          _ = (2 / t₀) / 𝒜        (X : ℝ) := by field_simp
      have h3 : 𝒜        (t₁ * 𝒜        (X : ℝ)) - 𝒜        (t₀ * 𝒜        (X : ℝ)) = 𝒜        (t₁ / t₀) := by
        have ht1p : 0 < t₁ := ht₀.trans ht01
        rw [← 𝓣            (mul_pos ht1p hlX).ne' (mul_pos ht₀ hlX).ne']
        congr 1; field_simp
      linarith
    have hCa : C₂ / 𝒜        (a : ℝ) ≤ (2 * C₂ / t₀) / 𝒜        (X : ℝ) := by
      calc C₂ / 𝒜        (a : ℝ)
          ≤ C₂ / (t₀ * 𝒜        (X : ℝ) / 2) := div_le_div_of_nonneg_left hC₂p.le (by positivity) hloga_ge_half
        _ = (2 * C₂ / t₀) / 𝒜        (X : ℝ) := by field_simp
    have hCb : C₂ / 𝒜        (b : ℝ) ≤ (2 * C₂ / t₀) / 𝒜        (X : ℝ) := by
      calc C₂ / 𝒜        (b : ℝ)
          ≤ C₂ / (t₀ * 𝒜        (X : ℝ) / 2) := div_le_div_of_nonneg_left hC₂p.le (by positivity) hlogb_ge_half
        _ = (2 * C₂ / t₀) / 𝒜        (X : ℝ) := by field_simp
    have hsum_eq : (4 * C₂ / t₀ + 2 / t₀) / 𝒜        (X : ℝ) =
        (2 * C₂ / t₀) / 𝒜        (X : ℝ) + (2 * C₂ / t₀) / 𝒜        (X : ℝ) + (2 / t₀) / 𝒜        (X : ℝ) := by ring
    linarith [hE2a.1, hE2b.2, ha_eq, hb_eq, hloglog, hCa, hCb, hsum_eq]
  have hE1a := abs_le.mp (hE₁ (a : ℝ) (by exact_mod_cast (by omega : 1 ≤ a)))
  have hE1b := abs_le.mp (hE₁ (b : ℝ) (by exact_mod_cast (by omega : 1 ≤ b)))
  have hS1_diff :
      (t₁ - t₀) * 𝒜        (X : ℝ) - (2 * C₁ + 1) ≤
      (∑ p ∈ (Ioc 0 b).filter 𝒢        , 𝒜        p / p) -
      (∑ p ∈ (Ioc 0 a).filter 𝒢        , 𝒜        p / p) := by
    have ha_eq : Mertens.E₁p (a : ℝ) = (∑ p ∈ (Ioc 0 a).filter 𝒢        , 𝒜        p / p) - 𝒜        (a : ℝ) := by
      simp [Mertens.E₁p, 𝓶                ]
    have hb_eq : Mertens.E₁p (b : ℝ) = (∑ p ∈ (Ioc 0 b).filter 𝒢        , 𝒜        p / p) - 𝒜        (b : ℝ) := by
      simp [Mertens.E₁p, 𝓶                ]
    linarith [hE1a.2, hE1b.1, ha_eq, hb_eq, hloga_ub, hlogb_lb]
  have hpart2 :
      (7 * u / 𝒜        X) * ((t₁ - t₀) * 𝒜        (X : ℝ) - (2 * C₁ + 1)) ≤
      (7 * u / 𝒜        X) * ((∑ p ∈ (Ioc 0 b).filter 𝒢        , 𝒜        p / p) -
        (∑ p ∈ (Ioc 0 a).filter 𝒢        , 𝒜        p / p)) :=
    mul_le_mul_of_nonneg_left hS1_diff (by positivity)
  have hpart2_simp :
      (7 * u / 𝒜        X) * ((t₁ - t₀) * 𝒜        (X : ℝ) - (2 * C₁ + 1)) =
      7 * u * (t₁ - t₀) - (7 * u * (2 * C₁ + 1)) / 𝒜        X := by
    have hlX0 := hlX.ne'
    field_simp
  have hfinal_err :
      7 * ((4 * C₂ / t₀ + 2 / t₀) / 𝒜        (X : ℝ)) + (7 * u * (2 * C₁ + 1)) / 𝒜        (X : ℝ) ≤
      7 * (4 * C₂ / t₀ + 2 * u * C₁ + 2 / t₀ + 2 * u + 10) / 𝒜        (X : ℝ) := by
    have hpos : (0 : ℝ) < (7 * u + 70) / 𝒜        (X : ℝ) := by positivity
    linarith [show 7 * (4 * C₂ / t₀ + 2 * u * C₁ + 2 / t₀ + 2 * u + 10) / 𝒜        (X : ℝ) =
      7 * ((4 * C₂ / t₀ + 2 / t₀) / 𝒜        (X : ℝ)) + (7 * u * (2 * C₁ + 1)) / 𝒜        (X : ℝ) +
      (7 * u + 70) / 𝒜        (X : ℝ) by ring]
  linarith [hS2_diff, hpart2, hpart2_simp, hfinal_err]

end Erdos946MertensAux
end

section
open Finset Filter Real
open scoped BigOperators Classical

namespace Erdos946Selberg

private lemma coprime_of_squarefree_mul {a b : ℕ} (h : Squarefree (a * b)) : a.Coprime b := by
  refine 𝖛                  fun p hp ha hb => ?_
  exact (𝓈.mp                                   h p hp) (mul_dvd_mul ha hb)

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using 𝓍                   with
  | empty => simp
  | insert p T hpT ih =>
    have hpp : p.Prime := hS p (mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hTpos : 0 < ∏ q ∈ T, q := 𝓑               fun q hq => (hT q hq).pos
    rw [𝓉                  hpT, 𝓊                    hpp.ne_zero hTpos.ne', hpp.primeFactors, ih hT]
    ext q; simp

/-- Multiplicative root-count function: `ρ(p) = 7` for primes `p > P₀`, `0` for `p <= P₀`. -/
noncomputable def rho (P₀ d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p then (7 : ℝ) ^ d.primeFactors.card else 0

/-- `g(d) = ρ(d) / d`. -/
noncomputable def gFunc (P₀ d : ℕ) : ℝ := rho P₀ d / (d : ℝ)

/-- `h(d) = ∏_{p | d} (7 / (p - 7))` for squarefree `d` with all prime factors `> P₀`. -/
noncomputable def hFunc (P₀ d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p then
    ∏ p ∈ d.primeFactors, (7 / ((p : ℝ) - 7))
  else 0

/-- Support predicate: squarefree `d` with all prime factors in `(P₀, w)`. -/
def ValidDiv (P₀ w d : ℕ) : Prop :=
  0 < d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p ∧ p < w

lemma validDiv_one (P₀ w : ℕ) : ValidDiv P₀ w 1 := by
  refine ⟨by norm_num, squarefree_one, ?_⟩
  simp

lemma validDiv_of_dvd {P₀ w d e : ℕ} (hd : ValidDiv P₀ w d) (hed : e ∣ d) : ValidDiv P₀ w e := by
  have he0 : 0 < e := 𝔹                     hed hd.1
  refine ⟨he0, hd.2.1.squarefree_of_dvd hed, fun p hp => hd.2.2 p ?_⟩
  exact 𝓓.mpr                   
    ⟨𝒱                             hp, (𝒽                           hp).trans hed, hd.1.ne'⟩

lemma validDiv_mul_of_coprime {P₀ w a b : ℕ} (ha : ValidDiv P₀ w a) (hb : ValidDiv P₀ w b)
    (hcop : a.Coprime b) : ValidDiv P₀ w (a * b) := by
  refine ⟨𝔮           ha.1 hb.1, (𝔇                  hcop).mpr ⟨ha.2.1, hb.2.1⟩, fun p hp => ?_⟩
  rw [𝓊                    ha.1.ne' hb.1.ne', mem_union] at hp
  rcases hp with h | h
  · exact ha.2.2 p h
  · exact hb.2.2 p h

lemma validDiv_lcm {P₀ w a b : ℕ} (ha : ValidDiv P₀ w a) (hb : ValidDiv P₀ w b) :
    ValidDiv P₀ w (Nat.lcm a b) := by
  have hpos : 0 < Nat.lcm a b := Nat.lcm_pos ha.1 hb.1
  have hsf : Squarefree (Nat.lcm a b) := by
    rw [𝓈                                  ]
    intro p hp hpp
    -- p^2 | lcm a b -> p^2 | a or p^2 | b (by prime power factorization)
    have hdvd : p ^ 2 ∣ Nat.lcm a b := by simpa [pow_two] using hpp
    have hfac := Nat.factorization_lcm ha.1.ne' hb.1.ne'
    have hle := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hdvd
    rw [hfac, Finsupp.sup_apply] at hle
    rcases le_sup_iff.mp hle with h | h
    · have := (hp.pow_dvd_iff_le_factorization ha.1.ne').mpr h
      exact (𝓈.mp                                   ha.2.1 p hp) (by simpa [pow_two] using this)
    · have := (hp.pow_dvd_iff_le_factorization hb.1.ne').mpr h
      exact (𝓈.mp                                   hb.2.1 p hp) (by simpa [pow_two] using this)
  refine ⟨hpos, hsf, fun p hp => ?_⟩
  have hpr := 𝒱                             hp
  have hdvd := 𝒽                           hp
  have hdivmul : p ∣ a * b := hdvd.trans (Ğ           (dvd_mul_right a b) (dvd_mul_left b a))
  rcases hpr.dvd_mul.mp hdivmul with h | h
  · exact ha.2.2 p (𝓓.mpr                    ⟨hpr, h, ha.1.ne'⟩)
  · exact hb.2.2 p (𝓓.mpr                    ⟨hpr, h, hb.1.ne'⟩)

lemma gFunc_pos {P₀ w d : ℕ} (hd : ValidDiv P₀ w d) : 0 < gFunc P₀ d := by
  unfold gFunc rho
  rw [if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  positivity

lemma hFunc_pos {P₀ w d : ℕ} (hP₀ : 100 ≤ P₀) (hd : ValidDiv P₀ w d) : 0 < hFunc P₀ d := by
  unfold hFunc
  rw [if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩]
  refine 𝓑               fun p hp => ?_
  have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (hd.2.2 p hp).1
  exact div_pos (by norm_num) (by linarith)

lemma hFunc_nonneg {P₀ d : ℕ} (hP₀ : 100 ≤ P₀) : 0 ≤ hFunc P₀ d := by
  unfold hFunc
  split_ifs with h
  · refine 𝔥                  fun p hp => ?_
    have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (h.2 p hp)
    exact div_nonneg (by norm_num) (by linarith)
  · exact le_rfl

lemma gFunc_mul_of_coprime {P₀ w a b : ℕ} (ha : ValidDiv P₀ w a) (hb : ValidDiv P₀ w b)
    (hcop : a.Coprime b) : gFunc P₀ (a * b) = gFunc P₀ a * gFunc P₀ b := by
  have hab := validDiv_mul_of_coprime ha hb hcop
  unfold gFunc rho
  rw [if_pos ⟨hab.2.1, fun p hp => (hab.2.2 p hp).1⟩,
      if_pos ⟨ha.2.1, fun p hp => (ha.2.2 p hp).1⟩,
      if_pos ⟨hb.2.1, fun p hp => (hb.2.2 p hp).1⟩]
  rw [𝓊                    ha.1.ne' hb.1.ne', 𝓿                             hcop.disjoint_primeFactors,
      pow_add, ē           ]
  ring

lemma hFunc_mul_of_coprime {P₀ w a b : ℕ} (ha : ValidDiv P₀ w a) (hb : ValidDiv P₀ w b)
    (hcop : a.Coprime b) : hFunc P₀ (a * b) = hFunc P₀ a * hFunc P₀ b := by
  have hab := validDiv_mul_of_coprime ha hb hcop
  unfold hFunc
  rw [if_pos ⟨hab.2.1, fun p hp => (hab.2.2 p hp).1⟩,
      if_pos ⟨ha.2.1, fun p hp => (ha.2.2 p hp).1⟩,
      if_pos ⟨hb.2.1, fun p hp => (hb.2.2 p hp).1⟩]
  rw [𝓊                    ha.1.ne' hb.1.ne', Ļ                 hcop.disjoint_primeFactors]

/-- Fundamental Selberg divisor identity: for valid `d`, `1 / g(d) = ∑_{r | d} 1 / h(r)` —
equivalently, `∑_{r | d} h(r) = h(d) / g(d)`! -/
lemma sum_divisors_hFunc {P₀ w d : ℕ} (hP₀ : 100 ≤ P₀) (hd : ValidDiv P₀ w d) :
    ∑ r ∈ d.divisors, hFunc P₀ r = hFunc P₀ d / gFunc P₀ d := by
  -- For squarefree d, divisors biject with subsets of d.primeFactors via ∏_{p ∈ S} p!
  have h1 : ∑ r ∈ d.divisors, hFunc P₀ r = ∏ p ∈ d.primeFactors, (1 + 7 / ((p : ℝ) - 7)) := by
    rw [𝓜                  ]
    refine 𝔓              (fun r _ => r.primeFactors) ?_ ?_ ?_ ?_
    · intro r hr
      have hrd : r ∣ d := 𝒩                       hr
      exact 𝒻.mpr                   (𝔸                     hrd hd.1.ne')
    · intro r1 hr1 r2 hr2 heq
      have hsf1 : Squarefree r1 := hd.2.1.squarefree_of_dvd (𝒩                       hr1)
      have hsf2 : Squarefree r2 := hd.2.1.squarefree_of_dvd (𝒩                       hr2)
      rw [← 𝒴                                   hsf1, ← 𝒴                                   hsf2, heq]
    · intro S hS
      refine ⟨∏ p ∈ S, p, ?_, ?_⟩
      · have hSsub : S ⊆ d.primeFactors := 𝒻.mp                   hS
        have hprod_dvd : (∏ p ∈ S, p) ∣ d := by
          rw [← 𝒴                                   hd.2.1]
          exact 𝕗                              _ _ _ hSsub
        exact 𝓯.mpr                ⟨hprod_dvd, hd.1.ne'⟩
      · have hSsub : S ⊆ d.primeFactors := 𝒻.mp                   hS
        have hprime : ∀ p ∈ S, p.Prime := fun p hp => 𝒱                             (hSsub hp)
        exact primeFactors_prod_primes hprime
    · intro r hr
      have hrvalid := validDiv_of_dvd hd (𝒩                       hr)
      unfold hFunc
      rw [if_pos ⟨hrvalid.2.1, fun p hp => (hrvalid.2.2 p hp).1⟩]
  rw [h1]
  unfold hFunc gFunc rho
  rw [if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩,
      if_pos ⟨hd.2.1, fun p hp => (hd.2.2 p hp).1⟩]
  have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    have := 𝒴                                   hd.2.1
    conv_lhs => rw [← this]
    push_cast; rfl
  have hpow : (7 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (7 : ℝ) := by
    simp
  rw [hd_eq, hpow, ← 𝓹                      , ← 𝓹                      ]
  refine 𝔉                 rfl fun p hp => ?_
  have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (hd.2.2 p hp).1
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp7 : (p : ℝ) - 7 ≠ 0 := by linarith
  field_simp; ring

/-- Key Selberg diagonalization identity:
`g([d1, d2]) = g(d1) * g(d2) * ∑_{r | gcd d1 d2} 1 / h(r)`! -/
lemma gFunc_lcm_eq {P₀ w d1 d2 : ℕ} (hP₀ : 100 ≤ P₀)
    (h1 : ValidDiv P₀ w d1) (h2 : ValidDiv P₀ w d2) :
    gFunc P₀ (Nat.lcm d1 d2) =
      gFunc P₀ d1 * gFunc P₀ d2 * ∑ r ∈ (Nat.gcd d1 d2).divisors, (hFunc P₀ r)⁻¹ := by
  set g := Nat.gcd d1 d2
  have hg_dvd1 : g ∣ d1 := Ć                d1 d2
  have hg_dvd2 : g ∣ d2 := Ă                 d1 d2
  have hg_valid : ValidDiv P₀ w g := validDiv_of_dvd h1 hg_dvd1
  -- Since d1, d2 are squarefree: lcm d1 d2 * g = d1 * d2, and g.Coprime (d1/g), g.Coprime (d2/g)
  have hlcm_eq : gFunc P₀ (Nat.lcm d1 d2) * gFunc P₀ g = gFunc P₀ d1 * gFunc P₀ d2 := by
    -- Write d1 = g * a, d2 = g * b with a, b, g pairwise coprime
    set a := d1 / g
    set b := d2 / g
    have hga : g * a = d1 := 𝒹                   hg_dvd1
    have hgb : g * b = d2 := 𝒹                   hg_dvd2
    have ha_valid : ValidDiv P₀ w a := validDiv_of_dvd h1 ⟨g, by rw [mul_comm]; exact hga.symm⟩
    have hb_valid : ValidDiv P₀ w b := validDiv_of_dvd h2 ⟨g, by rw [mul_comm]; exact hgb.symm⟩
    have hcop_ga : g.Coprime a := by
      have hsf := h1.2.1; rw [← hga] at hsf; exact coprime_of_squarefree_mul hsf
    have hcop_gb : g.Coprime b := by
      have hsf := h2.2.1; rw [← hgb] at hsf; exact coprime_of_squarefree_mul hsf
    have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd (𝕳                       d2 h1.1)
    have hlcm_gab : Nat.lcm d1 d2 = g * (a * b) := by
      have hmul := Nat.gcd_mul_lcm d1 d2
      have : g * (g * (a * b)) = g * Nat.lcm d1 d2 := by
        calc g * (g * (a * b)) = (g * a) * (g * b) := by ring
          _ = d1 * d2 := by rw [hga, hgb]
          _ = g * Nat.lcm d1 d2 := hmul.symm
      exact (𝓲                         hg_valid.1 this).symm
    have hcop_g_ab : g.Coprime (a * b) := hcop_ga.mul_right hcop_gb
    rw [hlcm_gab, gFunc_mul_of_coprime hg_valid (validDiv_mul_of_coprime ha_valid hb_valid hcop_ab) hcop_g_ab,
        gFunc_mul_of_coprime ha_valid hb_valid hcop_ab,
        ← hga, ← hgb,
        gFunc_mul_of_coprime hg_valid ha_valid hcop_ga,
        gFunc_mul_of_coprime hg_valid hb_valid hcop_gb]
    ring
  -- Now show 1 / g(g) = ∑_{r | g} 1 / h(r):
  have hinv_g : (gFunc P₀ g)⁻¹ = ∑ r ∈ g.divisors, (hFunc P₀ r)⁻¹ := by
    -- By sum_divisors_hFunc: ∑_{r | g} h(r) = h(g) / g(g).
    -- Divide both sides by h(g), and substitute s = g / r: h(g / s) / h(g) = (h(s))⁻¹!
    have hsd := sum_divisors_hFunc hP₀ hg_valid
    have hhg : 0 < hFunc P₀ g := hFunc_pos hP₀ hg_valid
    have hgg : 0 < gFunc P₀ g := gFunc_pos hg_valid
    have hbij : ∑ r ∈ g.divisors, (hFunc P₀ r)⁻¹ = (∑ r ∈ g.divisors, hFunc P₀ r) / hFunc P₀ g := by
      rw [𝕝             ]
      refine 𝔓              (fun r _ => g / r) ?_ ?_ ?_ ?_
      · intro r hr
        exact 𝓯.mpr                ⟨𝓒                  (𝒩                       hr), hg_valid.1.ne'⟩
      · intro r1 hr1 r2 hr2 heq
        have h1' := 𝒹                   (𝒩                       hr1)
        have h2' := 𝒹                   (𝒩                       hr2)
        have hd_pos : 0 < g / r1 := 𝖄           (𝓎             hg_valid.1 (𝒩                       hr1))
          (𝔹                     (𝒩                       hr1) hg_valid.1)
        rw [← heq] at h2'
        exact 𝔐                          hd_pos (h1'.trans h2'.symm)
      · intro s hs
        refine ⟨g / s, 𝓯.mpr                ⟨𝓒                  (𝒩                       hs), hg_valid.1.ne'⟩, ?_⟩
        exact Nat.div_div_self (𝒩                       hs) hg_valid.1.ne'
      · intro r hr
        have hrd := 𝒩                       hr
        have hr_valid := validDiv_of_dvd hg_valid hrd
        have hgr_valid := validDiv_of_dvd hg_valid (𝓒                  hrd)
        have hmul_eq : r * (g / r) = g := 𝒹                   hrd
        have hcop : r.Coprime (g / r) := by
          have hsf := hg_valid.2.1; rw [← hmul_eq] at hsf; exact coprime_of_squarefree_mul hsf
        have hhmul : hFunc P₀ g = hFunc P₀ r * hFunc P₀ (g / r) := by
          conv_lhs => rw [← hmul_eq]
          exact hFunc_mul_of_coprime hr_valid hgr_valid hcop
        have hrp := (hFunc_pos hP₀ hr_valid).ne'
        have hgrp := (hFunc_pos hP₀ hgr_valid).ne'
        rw [hhmul]
        field_simp
    rw [hbij, hsd]
    field_simp
  have hgg : gFunc P₀ g ≠ 0 := (gFunc_pos hg_valid).ne'
  rw [← hinv_g]
  calc gFunc P₀ (Nat.lcm d1 d2)
      = (gFunc P₀ (Nat.lcm d1 d2) * gFunc P₀ g) * (gFunc P₀ g)⁻¹ := by field_simp
    _ = gFunc P₀ d1 * gFunc P₀ d2 * (gFunc P₀ g)⁻¹ := by rw [hlcm_eq]

/-- The Selberg denominator `G_w(R) = ∑_{r <= R, ValidDiv P₀ w r} h(r)`. -/
noncomputable def GSum (P₀ w R : ℕ) : ℝ :=
  ∑ r ∈ (Icc 1 R).filter (fun r => ValidDiv P₀ w r), hFunc P₀ r

lemma GSum_pos {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) : 0 < GSum P₀ w R := by
  unfold GSum
  have h1mem : 1 ∈ (Icc 1 R).filter (fun r => ValidDiv P₀ w r) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hR⟩, validDiv_one P₀ w⟩
  have h1val : hFunc P₀ 1 = 1 := by
    unfold hFunc
    rw [if_pos ⟨squarefree_one, by simp⟩]
    simp
  have hle := 𝕵                    (f := hFunc P₀) (fun r _ => hFunc_nonneg hP₀) h1mem
  linarith

/-- Optimal Selberg weights `λ_d`: supported on `ValidDiv P₀ w d ∧ d <= R`, with `λ_1 = 1` and `|λ_d| <= 1`. -/
noncomputable def selbergLambda (P₀ w R d : ℕ) : ℝ :=
  if ValidDiv P₀ w d ∧ d ≤ R then
    ((-1 : ℝ) ^ d.primeFactors.card / (gFunc P₀ d * GSum P₀ w R)) *
      ∑ r ∈ ((Icc 1 R).filter (fun r => ValidDiv P₀ w r)).filter (fun r => d ∣ r), hFunc P₀ r
  else 0

lemma selbergLambda_one {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) :
    selbergLambda P₀ w R 1 = 1 := by
  unfold selbergLambda
  rw [if_pos ⟨validDiv_one P₀ w, hR⟩]
  have hg1 : gFunc P₀ 1 = 1 := by
    unfold gFunc rho
    rw [if_pos ⟨squarefree_one, by simp⟩]
    simp
  have hfilt : ((Icc 1 R).filter (fun r => ValidDiv P₀ w r)).filter (fun r => 1 ∣ r) =
      (Icc 1 R).filter (fun r => ValidDiv P₀ w r) := by
    ext r; simp
  rw [hfilt, 𝖉                   , card_empty, pow_zero, hg1, one_mul]
  change 1 / GSum P₀ w R * GSum P₀ w R = 1
  have hG := (GSum_pos (w := w) hP₀ hR).ne'
  field_simp

lemma abs_selbergLambda_le_one {P₀ w R d : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) :
    |selbergLambda P₀ w R d| ≤ 1 := by
  unfold selbergLambda
  split_ifs with hd
  · have hG := GSum_pos (w := w) hP₀ hR
    have hgd := gFunc_pos hd.1
    have hsum_nn : 0 ≤ ∑ r ∈ ((Icc 1 R).filter (fun r => ValidDiv P₀ w r)).filter (fun r => d ∣ r), hFunc P₀ r :=
      𝕎                 fun r _ => hFunc_nonneg hP₀
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hgd hG),
        abs_of_nonneg hsum_nn, one_div, inv_mul_le_iff₀ (mul_pos hgd hG), mul_one]
    -- Show ∑_{d | r <= R, valid} h(r) <= g(d) * GSum P₀ w R!
    -- Write r = d * u (with u <= R/d, valid, coprime to d). Then h(r) = h(d) * h(u).
    -- Multiply by ∑_{a | d} h(a) = h(d) / g(d):
    -- (h(d) / g(d)) * ∑_{u <= R/d, valid, cop d} h(u) = ∑_{a | d} ∑_{u} h(a * u) <= GSum P₀ w R!
    let U := ((Icc 1 (R / d)).filter (fun u => ValidDiv P₀ w u)).filter (fun u => u.Coprime d)
    have hsum_eq :
        ∑ r ∈ ((Icc 1 R).filter (fun r => ValidDiv P₀ w r)).filter (fun r => d ∣ r), hFunc P₀ r =
          hFunc P₀ d * ∑ u ∈ U, hFunc P₀ u := by
      rw [𝒪             ]
      refine 𝔓              (fun r _ => r / d) ?_ ?_ ?_ ?_
      · intro r hr
        have hr1 := (mem_filter.mp (mem_filter.mp hr).1).1
        have hrv := (mem_filter.mp (mem_filter.mp hr).1).2
        have hrd := (mem_filter.mp hr).2
        have hu_pos : 0 < r / d := 𝖄           (𝓎             hrv.1 hrd) hd.1.1
        have hu_le : r / d ≤ R / d := 𝕁                    (mem_Icc.mp hr1).2
        have hu_valid := validDiv_of_dvd hrv (𝓒                  hrd)
        have hmul : d * (r / d) = r := 𝒹                   hrd
        have hcop : (r / d).Coprime d := by
          have hsf := hrv.2.1; rw [← hmul] at hsf; exact (coprime_of_squarefree_mul hsf).symm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, hu_le⟩, hu_valid⟩, hcop⟩
      · intro r1 hr1 r2 hr2 heq
        have h1' := 𝒹                   (mem_filter.mp hr1).2
        have h2' := 𝒹                   (mem_filter.mp hr2).2
        rw [← h1', ← h2', heq]
      · intro u hu
        have hu1 := (mem_filter.mp (mem_filter.mp hu).1).1
        have huv := (mem_filter.mp (mem_filter.mp hu).1).2
        have hcop := (mem_filter.mp hu).2
        refine ⟨d * u, ?_, 𝔱                       u hd.1.1⟩
        have hdu_pos : 1 ≤ d * u := 𝔮           hd.1.1 huv.1
        have hdu_le : d * u ≤ R :=
          (𝖓                   d (mem_Icc.mp hu1).2).trans (Ċ              R d)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hdu_pos, hdu_le⟩,
          validDiv_mul_of_coprime hd.1 huv hcop.symm⟩, dvd_mul_right d u⟩
      · intro r hr
        have hrv := (mem_filter.mp (mem_filter.mp hr).1).2
        have hrd := (mem_filter.mp hr).2
        have hu_valid := validDiv_of_dvd hrv (𝓒                  hrd)
        have hmul : d * (r / d) = r := 𝒹                   hrd
        have hcop : d.Coprime (r / d) := by
          have hsf := hrv.2.1; rw [← hmul] at hsf; exact coprime_of_squarefree_mul hsf
        conv_lhs => rw [← hmul]
        exact hFunc_mul_of_coprime hd.1 hu_valid hcop
    rw [hsum_eq]
    have hprod_le : (hFunc P₀ d / gFunc P₀ d) * ∑ u ∈ U, hFunc P₀ u ≤ GSum P₀ w R := by
      rw [← sum_divisors_hFunc hP₀ hd.1, 𝖀                 , ← ķ                  ]
      unfold GSum
      have hinj : 𝕂         (fun p : ℕ × ℕ => p.1 * p.2) ↑(d.divisors ×ˢ U) := by
        intro p1 hp1 p2 hp2 heq
        rw [ŀ             , mem_product] at hp1 hp2
        dsimp only at heq
        have ha1 : p1.1 ∣ d := 𝒩                       hp1.1
        have ha2 : p2.1 ∣ d := 𝒩                       hp2.1
        have hu1_cop : p1.2.Coprime d := (mem_filter.mp hp1.2).2
        have hu2_cop : p2.2.Coprime d := (mem_filter.mp hp2.2).2
        have ha1_dvd : p1.1 ∣ p2.1 :=
          (hu2_cop.coprime_dvd_right ha1).symm.dvd_of_dvd_mul_right ⟨p1.2, by rw [← heq]⟩
        have ha2_dvd : p2.1 ∣ p1.1 :=
          (hu1_cop.coprime_dvd_right ha2).symm.dvd_of_dvd_mul_right ⟨p2.2, by rw [heq]⟩
        have ha_eq : p1.1 = p2.1 := Nat.dvd_antisymm ha1_dvd ha2_dvd
        have ha1_pos : 0 < p1.1 := 𝔹                     ha1 hd.1.1
        have hu_eq : p1.2 = p2.2 := 𝓲                         ha1_pos (by rw [← ha_eq] at heq; exact heq)
        exact Prod.ext ha_eq hu_eq
      have hsub : (d.divisors ×ˢ U).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆
          (Icc 1 R).filter (fun r => ValidDiv P₀ w r) := by
        intro r hr
        obtain ⟨⟨a, u⟩, hau, rfl⟩ := mem_image.mp hr
        obtain ⟨ha, hu⟩ := mem_product.mp hau
        have had : a ∣ d := 𝒩                       ha
        have hav := validDiv_of_dvd hd.1 had
        have hu1 := (mem_filter.mp (mem_filter.mp hu).1).1
        have huv := (mem_filter.mp (mem_filter.mp hu).1).2
        have hcop := (mem_filter.mp hu).2
        have ha_le : a ≤ d := 𝓎             hd.1.1 had
        have hau_le : a * u ≤ R :=
          (Nat.mul_le_mul ha_le (mem_Icc.mp hu1).2).trans (Ċ              R d)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨𝔮           hav.1 huv.1, hau_le⟩,
          validDiv_mul_of_coprime hav huv (hcop.coprime_dvd_right had).symm⟩
      calc ∑ x ∈ d.divisors ×ˢ U, hFunc P₀ x.1 * hFunc P₀ x.2
          = ∑ x ∈ d.divisors ×ˢ U, hFunc P₀ (x.1 * x.2) := by
            refine 𝒥                rfl fun ⟨a, u⟩ hau => ?_
            obtain ⟨ha, hu⟩ := mem_product.mp hau
            have had := 𝒩                       ha
            have hav := validDiv_of_dvd hd.1 had
            have huv := (mem_filter.mp (mem_filter.mp hu).1).2
            have hcop := (mem_filter.mp hu).2
            exact (hFunc_mul_of_coprime hav huv (hcop.coprime_dvd_right had).symm).symm
        _ = ∑ r ∈ (d.divisors ×ˢ U).image (fun p : ℕ × ℕ => p.1 * p.2), hFunc P₀ r :=
            (𝕕                hinj).symm
        _ ≤ ∑ r ∈ (Icc 1 R).filter (fun r => ValidDiv P₀ w r), hFunc P₀ r :=
            𝒯                                     hsub fun r _ _ => hFunc_nonneg hP₀
    have := mul_le_mul_of_nonneg_left hprod_le hgd.le
    rw [← mul_assoc, mul_div_cancel₀ _ hgd.ne'] at this
    exact this
  · simp

/-- Exact Selberg quadratic form evaluation:
`∑_{d1, d2} λ_{d1} * λ_{d2} * g([d1, d2]) = 1 / G_w(R)`! -/
lemma selberg_quad_eq {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) :
    let D := (Icc 1 R).filter (fun d => ValidDiv P₀ w d)
    ∑ d1 ∈ D, ∑ d2 ∈ D,
      selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2) =
        1 / GSum P₀ w R := by
  intro D
  have hG := GSum_pos (w := w) hP₀ hR
  -- First compute the diagonalized coordinate z_r = ∑_{d ∈ D, r | d} λ_d * g(d) = (-1)^{ω(r)} * h(r) / G!
  have hz : ∀ r ∈ D,
      ∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d =
        (-1 : ℝ) ^ r.primeFactors.card * hFunc P₀ r / GSum P₀ w R := by
    intro r hr
    have hrv : ValidDiv P₀ w r := (mem_filter.mp hr).2
    -- Plug in selbergLambda:
    have h1 : ∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d =
        (1 / GSum P₀ w R) * ∑ d ∈ D.filter (fun d => r ∣ d),
          (-1 : ℝ) ^ d.primeFactors.card * ∑ s ∈ D.filter (fun s => d ∣ s), hFunc P₀ s := by
      rw [𝒪             ]
      refine 𝒥                rfl fun d hd => ?_
      have hdD := (mem_filter.mp hd).1
      have hdv := (mem_filter.mp hdD).2
      have hdR := (mem_Icc.mp (mem_filter.mp hdD).1).2
      unfold selbergLambda
      rw [if_pos ⟨hdv, hdR⟩]
      have hgd := (gFunc_pos hdv).ne'
      have hG0 := hG.ne'
      field_simp; rfl
    rw [h1]
    -- Swap sums over d and s: for each s ∈ D with r | s, the inner sum over r | d | s is
    -- ∑_{r | d | s} (-1)^{ω(d)} = (-1)^{ω(r)} * ∑_{u | (s/r)} (-1)^{ω(u)} = (-1)^{ω(r)} * [s = r]!
    have hswap :
        ∑ d ∈ D.filter (fun d => r ∣ d),
          (-1 : ℝ) ^ d.primeFactors.card * ∑ s ∈ D.filter (fun s => d ∣ s), hFunc P₀ s =
        ∑ s ∈ D.filter (fun s => r ∣ s),
          hFunc P₀ s * ∑ d ∈ s.divisors.filter (fun d => r ∣ d), (-1 : ℝ) ^ d.primeFactors.card := by
      simp_rw [𝒪             ]
      rw [𝖎                , 𝖎                ]
      refine 𝔓              (fun x _ => Sigma.mk x.2 x.1) ?_ ?_ ?_ ?_
      · intro ⟨d, s⟩ hds
        simp only [mem_sigma, mem_filter] at hds ⊢
        refine ⟨⟨hds.2.1, hds.1.2.trans hds.2.2⟩, ⟨𝓯.mpr                ⟨hds.2.2, (mem_filter.mp hds.2.1).2.1.ne'⟩, hds.1.2⟩⟩
      · intro ⟨d1, s1⟩ _ ⟨d2, s2⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Sigma.ext heq.2 (heq_of_eq heq.1)
      · intro ⟨s, d⟩ hsd
        simp only [mem_sigma, mem_filter] at hsd ⊢
        have hds : d ∣ s := 𝒩                       hsd.2.1
        have hsD := hsd.1.1
        have hsv := (mem_filter.mp hsD).2
        have hsR := (mem_Icc.mp (mem_filter.mp hsD).1).2
        have hdv := validDiv_of_dvd hsv hds
        have hdD : d ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨hdv.1, (𝓎             hsv.1 hds).trans hsR⟩, hdv⟩
        exact ⟨⟨d, s⟩, ⟨⟨hdD, hsd.2.2⟩, ⟨hsD, hds⟩⟩, rfl⟩
      · intro ⟨d, s⟩ _
        ring
    rw [hswap]
    have hmob : ∀ s ∈ D.filter (fun s => r ∣ s),
        ∑ d ∈ s.divisors.filter (fun d => r ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
          if s = r then (-1 : ℝ) ^ r.primeFactors.card else 0 := by
      intro s hs
      have hsv := (mem_filter.mp (mem_filter.mp hs).1).2
      have hrs := (mem_filter.mp hs).2
      set q := s / r
      have hmul : r * q = s := 𝒹                   hrs
      have hq_valid := validDiv_of_dvd hsv (𝓒                  hrs)
      have hcop : r.Coprime q := by
        have hsf := hsv.2.1; rw [← hmul] at hsf; exact coprime_of_squarefree_mul hsf
      -- Biject d ∈ s.divisors with r | d to u ∈ q.divisors via d = r * u
      have hbij : ∑ d ∈ s.divisors.filter (fun d => r ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
          (-1 : ℝ) ^ r.primeFactors.card * ∑ u ∈ q.divisors, (-1 : ℝ) ^ u.primeFactors.card := by
        rw [𝒪             ]
        refine 𝔓              (fun d _ => d / r) ?_ ?_ ?_ ?_
        · intro d hd
          have hds := 𝒩                       (mem_filter.mp hd).1
          have hrd := (mem_filter.mp hd).2
          have huq : d / r ∣ q := by
            obtain ⟨t, ht⟩ := hds
            refine ⟨t, ?_⟩
            apply 𝓲                         hrv.1
            calc r * q = s := hmul
              _ = d * t := ht
              _ = (r * (d / r)) * t := by rw [𝒹                   hrd]
              _ = r * ((d / r) * t) := by ring
          exact 𝓯.mpr                ⟨huq, hq_valid.1.ne'⟩
        · intro d1 hd1 d2 hd2 heq
          rw [← 𝒹                   (mem_filter.mp hd1).2,
              ← 𝒹                   (mem_filter.mp hd2).2, heq]
        · intro u hu
          have huq := 𝒩                       hu
          refine ⟨r * u, ?_, 𝔱                       u hrv.1⟩
          exact mem_filter.mpr ⟨𝓯.mpr                ⟨hmul ▸ Nat.mul_dvd_mul_left r huq, hsv.1.ne'⟩,
            dvd_mul_right r u⟩
        · intro d hd
          have hrd := (mem_filter.mp hd).2
          have hu_valid := validDiv_of_dvd (validDiv_of_dvd hsv (𝒩                       (mem_filter.mp hd).1))
            (𝓒                  hrd)
          have hdm : r * (d / r) = d := 𝒹                   hrd
          have hcop_ru : r.Coprime (d / r) := by
            have hsf := (validDiv_of_dvd hsv (𝒩                       (mem_filter.mp hd).1)).2.1
            rw [← hdm] at hsf; exact coprime_of_squarefree_mul hsf
          conv_lhs => rw [← hdm]
          rw [𝓊                    hrv.1.ne' hu_valid.1.ne',
              𝓿                             hcop_ru.disjoint_primeFactors, pow_add]
      rw [hbij]
      change ValidDiv P₀ w q at hq_valid
      -- ∑_{u | q} (-1)^{ω(u)} = ∏_{p | q} (1 + (-1)) = if q = 1 then 1 else 0
      have hprod_mob : ∑ u ∈ q.divisors, (-1 : ℝ) ^ u.primeFactors.card =
          ∏ _p ∈ q.primeFactors, (1 + (-1 : ℝ)) := by
        rw [𝓜                  ]
        refine 𝔓              (fun u _ => u.primeFactors) ?_ ?_ ?_ ?_
        · intro u hu
          exact 𝒻.mpr                   (𝔸                     (𝒩                       hu) hq_valid.1.ne')
        · intro u1 hu1 u2 hu2 heq
          have hs1 := hq_valid.2.1.squarefree_of_dvd (𝒩                       hu1)
          have hs2 := hq_valid.2.1.squarefree_of_dvd (𝒩                       hu2)
          rw [← 𝒴                                   hs1, ← 𝒴                                   hs2, heq]
        · intro S hS
          have hSsub := 𝒻.mp                   hS
          refine ⟨∏ p ∈ S, p, ?_, primeFactors_prod_primes (fun p hp => 𝒱                             (hSsub hp))⟩
          have hdvd : (∏ p ∈ S, p) ∣ q := by
            rw [← 𝒴                                   hq_valid.2.1]
            exact 𝕗                              _ _ _ hSsub
          exact 𝓯.mpr                ⟨hdvd, hq_valid.1.ne'⟩
        · intro u _; simp
      rw [hprod_mob]
      by_cases hsr : s = r
      · subst hsr
        have hq1 : q = 1 := Nat.div_self hrv.1
        rw [if_pos rfl, hq1, 𝖉                   , 𝖐                , mul_one]
      · rw [if_neg hsr]
        have hqne1 : q ≠ 1 := fun h1 => hsr (by rw [← hmul, h1, mul_one])
        have hne : q.primeFactors.Nonempty := 𝔭.mpr                         (by have := hq_valid.1; omega)
        obtain ⟨p, hp⟩ := hne
        rw [𝔾                   hp (by norm_num), mul_zero]
    rw [𝒥                rfl (fun s hs => by rw [hmob s hs])]
    have hrmem : r ∈ D.filter (fun s => r ∣ s) := mem_filter.mpr ⟨hr, dvd_refl r⟩
    rw [Ĺ                    r (fun s _ hne => by rw [if_neg hne, mul_zero]) (fun h => absurd hrmem h),
        if_pos rfl]
    ring
  -- Now expand the quadratic form using gFunc_lcm_eq!
  calc ∑ d1 ∈ D, ∑ d2 ∈ D,
        selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2)
      = ∑ d1 ∈ D, ∑ d2 ∈ D,
          (selbergLambda P₀ w R d1 * gFunc P₀ d1) * (selbergLambda P₀ w R d2 * gFunc P₀ d2) *
            ∑ r ∈ (Nat.gcd d1 d2).divisors, (hFunc P₀ r)⁻¹ := by
        refine 𝒥                rfl fun d1 hd1 => 𝒥                rfl fun d2 hd2 => ?_
        rw [gFunc_lcm_eq hP₀ (mem_filter.mp hd1).2 (mem_filter.mp hd2).2]
        ring
    _ = ∑ r ∈ D, (hFunc P₀ r)⁻¹ *
          (∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d) ^ 2 := by
        -- Swap sum over (d1, d2) with sum over r ∈ D dividing both d1 and d2
        have hinner : ∀ d1 ∈ D, ∀ d2 ∈ D,
            ∑ r ∈ (Nat.gcd d1 d2).divisors, (hFunc P₀ r)⁻¹ =
              ∑ r ∈ D, if r ∣ d1 ∧ r ∣ d2 then (hFunc P₀ r)⁻¹ else 0 := by
          intro d1 hd1 d2 hd2
          rw [← 𝓰                ]
          refine 𝒥                ?_ (fun _ _ => rfl)
          ext r
          simp only [𝓯               , mem_filter, mem_Icc, D]
          have hd1v := (mem_filter.mp hd1).2
          have hd1R := (mem_Icc.mp (mem_filter.mp hd1).1).2
          have hd2v := (mem_filter.mp hd2).2
          constructor
          · rintro ⟨hrg, _⟩
            have hr1 := hrg.trans (Ć                d1 d2)
            have hr2 := hrg.trans (Ă                 d1 d2)
            have hrv := validDiv_of_dvd hd1v hr1
            exact ⟨⟨⟨hrv.1, (𝓎             hd1v.1 hr1).trans hd1R⟩, hrv⟩, hr1, hr2⟩
          · rintro ⟨_, hr1, hr2⟩
            exact ⟨ğ           hr1 hr2, (𝕳                       d2 hd1v.1).ne'⟩
        simp_rw [𝒪             ]
        calc ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ r ∈ (Nat.gcd d1 d2).divisors,
              (selbergLambda P₀ w R d1 * gFunc P₀ d1) * (selbergLambda P₀ w R d2 * gFunc P₀ d2) *
                (hFunc P₀ r)⁻¹
            = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ r ∈ D,
                if r ∣ d1 ∧ r ∣ d2 then
                  (hFunc P₀ r)⁻¹ * ((selbergLambda P₀ w R d1 * gFunc P₀ d1) *
                    (selbergLambda P₀ w R d2 * gFunc P₀ d2))
                else 0 := by
              refine 𝒥                rfl fun d1 hd1 => 𝒥                rfl fun d2 hd2 => ?_
              rw [← 𝒪             , hinner d1 hd1 d2 hd2, 𝒪             ]
              refine 𝒥                rfl fun r _ => ?_
              split_ifs <;> ring
          _ = ∑ r ∈ D, (hFunc P₀ r)⁻¹ *
                (∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d) ^ 2 := by
              rw [𝔅              ]
              conv_lhs =>
                arg 2; ext d1; rw [𝔅              ]
              rw [𝔅              ]
              refine 𝒥                rfl fun r _ => ?_
              have hsf_r : ∑ d ∈ D.filter (fun d => r ∣ d), selbergLambda P₀ w R d * gFunc P₀ d =
                  ∑ d ∈ D, if r ∣ d then selbergLambda P₀ w R d * gFunc P₀ d else 0 := 𝓰                 _ _
              rw [hsf_r, sq, 𝔶             , 𝒪             ]
              refine 𝒥                rfl fun d1 _ => ?_
              rw [𝒪             , 𝒪             ]
              refine 𝒥                rfl fun d2 _ => ?_
              by_cases h1' : r ∣ d1 <;> by_cases h2' : r ∣ d2 <;> simp [h1', h2']
              left; ring
    _ = ∑ r ∈ D, hFunc P₀ r / (GSum P₀ w R) ^ 2 := by
        refine 𝒥                rfl fun r hr => ?_
        rw [hz r hr]
        have hhr := (hFunc_pos hP₀ (mem_filter.mp hr).2).ne'
        have hsq : ((-1 : ℝ) ^ r.primeFactors.card) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        field_simp
        exact hsq
    _ = 1 / GSum P₀ w R := by
        rw [← 𝕝             ]
        change GSum P₀ w R / (GSum P₀ w R) ^ 2 = 1 / GSum P₀ w R
        have hG0 := hG.ne'
        field_simp

/-- General Selberg upper bound sieve on any finite set `I` with integer sequence `F : ℕ → ℕ`. -/
theorem selberg_upper {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R)
    (I : Finset ℕ) (F : ℕ → ℕ) (X K_err : ℝ) (hK : 0 ≤ K_err)
    (happrox : ∀ d : ℕ, ValidDiv P₀ w d →
      |((I.filter (fun m => d ∣ F m)).card : ℝ) - gFunc P₀ d * X| ≤ K_err * rho P₀ d) :
    ((I.filter (fun m => ∀ p : ℕ, p.Prime → P₀ < p → p < w → ¬ p ∣ F m)).card : ℝ) ≤
      X / GSum P₀ w R + K_err * (∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv P₀ w d), rho P₀ d) ^ 2 := by
  let D := (Icc 1 R).filter (fun d => ValidDiv P₀ w d)
  let S := I.filter (fun m => ∀ p : ℕ, p.Prime → P₀ < p → p < w → ¬ p ∣ F m)
  -- For every m ∈ S, the only d ∈ D dividing F m is d = 1!
  have hS_weight : ∀ m ∈ S, (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 = 1 := by
    intro m hm
    have hm_rough := (mem_filter.mp hm).2
    have hfilt : D.filter (fun d => d ∣ F m) = {1} := by
      ext d
      simp only [mem_filter, mem_singleton, D, mem_Icc]
      constructor
      · rintro ⟨⟨⟨hd1le, _⟩, hdv⟩, hdm⟩
        by_contra hd1
        have hdgt1 : 1 < d := by omega
        obtain ⟨p, hp⟩ := 𝔭.mpr                         hdgt1
        have hpr := 𝒱                             hp
        have hpd := (𝒽                           hp).trans hdm
        have hbounds := hdv.2.2 p hp
        exact hm_rough p hpr hbounds.1 hbounds.2 hpd
      · rintro rfl
        exact ⟨⟨⟨le_rfl, hR⟩, validDiv_one P₀ w⟩, one_dvd _⟩
    rw [hfilt, 𝕴                   , selbergLambda_one hP₀ hR, one_pow]
  -- Step 1: |S| <= ∑_{m ∈ I} (∑_{d ∈ D, d | F m} λ_d)^2
  have hstep1 : (S.card : ℝ) ≤ ∑ m ∈ I, (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 := by
    have h1 : (S.card : ℝ) = ∑ m ∈ S, (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 := by
      rw [𝒥                rfl hS_weight, 𝔎               , nsmul_eq_mul, mul_one]
    rw [h1]
    exact 𝒯                                     (𝔛                    _ _) fun m _ _ => sq_nonneg _
  -- Step 2: Expand the square and swap sums
  have hstep2 :
      ∑ m ∈ I, (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            ((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) := by
    have hsq : ∀ m ∈ I,
        (∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d) ^ 2 =
          ∑ d1 ∈ D, ∑ d2 ∈ D,
            if Nat.lcm d1 d2 ∣ F m then selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 else 0 := by
      intro m _
      have hsf_m : ∑ d ∈ D.filter (fun d => d ∣ F m), selbergLambda P₀ w R d =
          ∑ d ∈ D, if d ∣ F m then selbergLambda P₀ w R d else 0 := 𝓰                 _ _
      rw [hsf_m, sq, 𝔶             ]
      refine 𝒥                rfl fun d1 _ => ?_
      rw [𝒪             ]
      refine 𝒥                rfl fun d2 _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases h1 : d1 ∣ F m <;> by_cases h2 : d2 ∣ F m <;> simp [h1, h2]
    rw [𝒥                rfl hsq]
    rw [𝔅              ]
    refine 𝒥                rfl fun d1 _ => ?_
    rw [𝔅              ]
    refine 𝒥                rfl fun d2 _ => ?_
    rw [← 𝓰                , 𝔎               , nsmul_eq_mul, mul_comm]
  -- Step 3: Split card into main term g([d1,d2]) * X + error term
  have hstep3 :
      ∑ d1 ∈ D, ∑ d2 ∈ D,
        selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
          ((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) ≤
      (∑ d1 ∈ D, ∑ d2 ∈ D,
        selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2)) * X +
      K_err * ∑ d1 ∈ D, ∑ d2 ∈ D, rho P₀ d1 * rho P₀ d2 := by
    have hsplit :
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            ((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) -
        (∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2)) * X =
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            (((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X) := by
      simp_rw [𝔶             , ← 𝒿                     ]
      refine 𝒥                rfl fun d1 _ => 𝒥                rfl fun d2 _ => by ring
    suffices h :
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            (((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X) ≤
        ∑ d1 ∈ D, ∑ d2 ∈ D, K_err * (rho P₀ d1 * rho P₀ d2) by
      have hmul_pull : ∑ d1 ∈ D, ∑ d2 ∈ D, K_err * (rho P₀ d1 * rho P₀ d2) =
          K_err * ∑ d1 ∈ D, ∑ d2 ∈ D, rho P₀ d1 * rho P₀ d2 := by
        rw [𝒪             ]
        refine 𝒥                rfl fun d1 _ => (𝒪              _ _ _).symm
      linarith
    refine 𝒲                 fun d1 hd1 => 𝒲                 fun d2 hd2 => ?_
    have h1v := (mem_filter.mp hd1).2
    have h2v := (mem_filter.mp hd2).2
    have hlcmv := validDiv_lcm h1v h2v
    have hrem := happrox (Nat.lcm d1 d2) hlcmv
    have hlam1 := abs_selbergLambda_le_one (P₀ := P₀) (w := w) (R := R) (d := d1) hP₀ hR
    have hlam2 := abs_selbergLambda_le_one (P₀ := P₀) (w := w) (R := R) (d := d2) hP₀ hR
    have hrho_lcm : rho P₀ (Nat.lcm d1 d2) ≤ rho P₀ d1 * rho P₀ d2 := by
      unfold rho
      rw [if_pos ⟨hlcmv.2.1, fun p hp => (hlcmv.2.2 p hp).1⟩,
          if_pos ⟨h1v.2.1, fun p hp => (h1v.2.2 p hp).1⟩,
          if_pos ⟨h2v.2.1, fun p hp => (h2v.2.2 p hp).1⟩, ← pow_add]
      have hcard : (Nat.lcm d1 d2).primeFactors.card ≤ d1.primeFactors.card + d2.primeFactors.card := by
        have hsub : (Nat.lcm d1 d2).primeFactors ⊆ d1.primeFactors ∪ d2.primeFactors := by
          intro p hp
          have hpr := 𝒱                             hp
          have hdvd := (𝒽                           hp).trans (Ğ           (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
          rw [mem_union]
          rcases hpr.dvd_mul.mp hdvd with h | h
          · exact Or.inl (𝓓.mpr                    ⟨hpr, h, h1v.1.ne'⟩)
          · exact Or.inr (𝓓.mpr                    ⟨hpr, h, h2v.1.ne'⟩)
        exact (𝓧                   hsub).trans (ń                    _ _)
      exact pow_le_pow_right₀ (by norm_num) hcard
    calc selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            (((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X)
        ≤ |selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 *
            (((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X)| :=
          le_abs_self _
      _ = |selbergLambda P₀ w R d1| * |selbergLambda P₀ w R d2| *
            |((I.filter (fun m => Nat.lcm d1 d2 ∣ F m)).card : ℝ) - gFunc P₀ (Nat.lcm d1 d2) * X| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * (K_err * rho P₀ (Nat.lcm d1 d2)) := by
          have h12 : |selbergLambda P₀ w R d1| * |selbergLambda P₀ w R d2| ≤ 1 * 1 :=
            mul_le_mul hlam1 hlam2 (abs_nonneg _) zero_le_one
          exact mul_le_mul h12 hrem (abs_nonneg _) (by positivity)
      _ ≤ K_err * (rho P₀ d1 * rho P₀ d2) := by
          rw [one_mul, one_mul]
          exact mul_le_mul_of_nonneg_left hrho_lcm hK
  have hquad := selberg_quad_eq (P₀ := P₀) (w := w) (R := R) hP₀ hR
  have hsq_rho : ∑ d1 ∈ D, ∑ d2 ∈ D, rho P₀ d1 * rho P₀ d2 = (∑ d ∈ D, rho P₀ d) ^ 2 := by
    rw [sq, 𝖀                 ]
  calc (S.card : ℝ)
      ≤ (∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLambda P₀ w R d1 * selbergLambda P₀ w R d2 * gFunc P₀ (Nat.lcm d1 d2)) * X +
        K_err * ∑ d1 ∈ D, ∑ d2 ∈ D, rho P₀ d1 * rho P₀ d2 := (hstep1.trans_eq hstep2).trans hstep3
    _ = 1 / GSum P₀ w R * X + K_err * (∑ d ∈ D, rho P₀ d) ^ 2 := by rw [hquad, hsq_rho]
    _ = X / GSum P₀ w R + K_err * (∑ d ∈ D, rho P₀ d) ^ 2 := by ring

/-- 5-Line Rankin Trick lower bound on `GSum P₀ w R * V7 P₀ w`! -/
theorem rankin_GSum_lower {P₀ w R : ℕ} (hP₀ : 100 ≤ P₀) (hR : 1 ≤ R) (α : ℝ) (hα : 0 < α) :
    1 - (R : ℝ) ^ (-α) * 𝒞       
      (∑ p ∈ (Ioo P₀ w).filter 𝒢        , (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) ≤
    GSum P₀ w R * Erdos946MertensAux.V7 P₀ w := by
  let Pset := (Ioo P₀ w).filter 𝒢        
  let AllValid := Pset.powerset.image (fun S => ∏ p ∈ S, p)
  -- Step 1: ∏_{p ∈ Pset} (1 + h(p)) = (V7 P₀ w)⁻¹
  have hV_inv : ∏ p ∈ Pset, (1 + 7 / ((p : ℝ) - 7)) = (Erdos946MertensAux.V7 P₀ w)⁻¹ := by
    unfold Erdos946MertensAux.V7
    rw [← 𝕦                      ]
    refine 𝔉                 rfl fun p hp => ?_
    have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp7 : (p : ℝ) - 7 ≠ 0 := by linarith
    field_simp; ring
  -- Step 2: ∑_{S ⊆ Pset} ∏_{p ∈ S} h(p) = ∏_{p ∈ Pset} (1 + h(p))
  have hsum_all : ∑ S ∈ Pset.powerset, ∏ p ∈ S, (7 / ((p : ℝ) - 7)) = (Erdos946MertensAux.V7 P₀ w)⁻¹ := by
    rw [← 𝓜                  , hV_inv]
  -- Step 3: Split powerset into {S | ∏ S <= R} (which maps injectively into GSum!) and {S | R < ∏ S}
  let Good := Pset.powerset.filter (fun S => (∏ p ∈ S, p) ≤ R)
  let Bad := Pset.powerset.filter (fun S => R < ∏ p ∈ S, p)
  have hsplit :
      ∑ S ∈ Good, (∏ p ∈ S, (7 / ((p : ℝ) - 7))) + ∑ S ∈ Bad, (∏ p ∈ S, (7 / ((p : ℝ) - 7))) =
        (Erdos946MertensAux.V7 P₀ w)⁻¹ := by
    rw [← hsum_all]
    have hdisj : Disjoint Good Bad := by
      rw [Ń                     ]
      intro S _ h1 h2; omega
    have hunion : Good ∪ Bad = Pset.powerset := by
      ext S; simp only [mem_union, mem_filter, Good, Bad]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : (∏ p ∈ S, p) ≤ R
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← 𝖔                hdisj, hunion]
  -- Step 4: ∑_{S ∈ Good} ∏ h(p) <= GSum P₀ w R (in fact equal!)
  have hgood_le : ∑ S ∈ Good, (∏ p ∈ S, (7 / ((p : ℝ) - 7))) ≤ GSum P₀ w R := by
    unfold GSum
    have hinj : 𝕂         (fun S : Finset ℕ => ∏ p ∈ S, p) (Good : Set (Finset ℕ)) := by
      intro S1 hS1 S2 hS2 heq
      have h1sub : S1 ⊆ Pset := 𝒻.mp                   (mem_filter.mp hS1).1
      have h2sub : S2 ⊆ Pset := 𝒻.mp                   (mem_filter.mp hS2).1
      have hp1 : ∀ p ∈ S1, p.Prime := fun p hp => (mem_filter.mp (h1sub hp)).2
      have hp2 : ∀ p ∈ S2, p.Prime := fun p hp => (mem_filter.mp (h2sub hp)).2
      dsimp only at heq
      rw [← primeFactors_prod_primes hp1, ← primeFactors_prod_primes hp2, heq]
    have hsub : Good.image (fun S => ∏ p ∈ S, p) ⊆ (Icc 1 R).filter (fun r => ValidDiv P₀ w r) := by
      intro r hr
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hr
      have hSsub : S ⊆ Pset := 𝒻.mp                   (mem_filter.mp hS).1
      have hS_le : (∏ p ∈ S, p) ≤ R := (mem_filter.mp hS).2
      have hpS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp (hSsub hp)).2
      have hpos : 0 < ∏ p ∈ S, p := 𝓑               fun p hp => (hpS p hp).pos
      have hsf : Squarefree (∏ p ∈ S, p) := by
        clear hpos hr hS_le hS hSsub hinj
        induction S using 𝓍                   with
        | empty => simp
        | insert p T hpT ih =>
          rw [𝓉                  hpT]
          have hpp : p.Prime := hpS p (mem_insert_self p T)
          have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
          have hcop : p.Coprime (∏ q ∈ T, q) :=
            𝓐                      fun q hq =>
              (𝓢                  hpp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))
          exact (𝔇                  hcop).mpr ⟨hpp.squarefree, ih hT⟩
      have hval : ValidDiv P₀ w (∏ p ∈ S, p) := by
        refine ⟨hpos, hsf, fun p hp => ?_⟩
        rw [primeFactors_prod_primes hpS] at hp
        exact mem_Ioo.mp (mem_filter.mp (hSsub hp)).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hS_le⟩, hval⟩
    calc ∑ S ∈ Good, ∏ p ∈ S, (7 / ((p : ℝ) - 7))
        = ∑ S ∈ Good, hFunc P₀ (∏ p ∈ S, p) := by
          refine 𝒥                rfl fun S hS => ?_
          have hSsub : S ⊆ Pset := 𝒻.mp                   (mem_filter.mp hS).1
          have hpS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp (hSsub hp)).2
          have hsf : Squarefree (∏ p ∈ S, p) := by
            clear hS hSsub
            induction S using 𝓍                   with
            | empty => simp
            | insert p T hpT ih =>
              rw [𝓉                  hpT]
              have hpp : p.Prime := hpS p (mem_insert_self p T)
              have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
              have hcop : p.Coprime (∏ q ∈ T, q) :=
                𝓐                      fun q hq =>
                  (𝓢                  hpp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))
              exact (𝔇                  hcop).mpr ⟨hpp.squarefree, ih hT⟩
          unfold hFunc
          rw [if_pos ⟨hsf, fun p hp => by
            rw [primeFactors_prod_primes hpS] at hp
            exact (mem_Ioo.mp (mem_filter.mp (hSsub hp)).1).1⟩,
            primeFactors_prod_primes hpS]
      _ = ∑ r ∈ Good.image (fun S => ∏ p ∈ S, p), hFunc P₀ r := (𝕕                hinj).symm
      _ ≤ ∑ r ∈ (Icc 1 R).filter (fun r => ValidDiv P₀ w r), hFunc P₀ r :=
          𝒯                                     hsub fun r _ _ => hFunc_nonneg hP₀
  -- Step 5: Rankin trick on Bad!
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hbad_le :
      ∑ S ∈ Bad, (∏ p ∈ S, (7 / ((p : ℝ) - 7))) ≤
        (R : ℝ) ^ (-α) * (Erdos946MertensAux.V7 P₀ w)⁻¹ *
          𝒞        (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) := by
    calc ∑ S ∈ Bad, (∏ p ∈ S, (7 / ((p : ℝ) - 7)))
        ≤ ∑ S ∈ Bad, (R : ℝ) ^ (-α) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ α * (∏ p ∈ S, (7 / ((p : ℝ) - 7))) := by
          refine 𝒲                 fun S hS => ?_
          have hSsub : S ⊆ Pset := 𝒻.mp                   (mem_filter.mp hS).1
          have hgt : (R : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast (mem_filter.mp hS).2
          have h1le : 1 ≤ (R : ℝ) ^ (-α) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ α := by
            rw [𝓬             hRpos.le, inv_mul_eq_div, one_le_div (𝒶                    hRpos α)]
            exact 𝖚                 hRpos.le hgt.le hα.le
          have hprod_nn : 0 ≤ ∏ p ∈ S, (7 / ((p : ℝ) - 7)) := 𝔥                  fun p hp => by
            have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp (hSsub hp)).1).1
            exact div_nonneg (by norm_num) (by linarith)
          simpa using mul_le_mul_of_nonneg_right h1le hprod_nn
      _ ≤ ∑ S ∈ Pset.powerset, (R : ℝ) ^ (-α) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ α * (∏ p ∈ S, (7 / ((p : ℝ) - 7))) :=
          𝒯                                     (𝔛                    _ _) fun S hS _ => by
            have hSsub : S ⊆ Pset := 𝒻.mp                   hS
            have hprod_nn : 0 ≤ ∏ p ∈ S, (7 / ((p : ℝ) - 7)) := 𝔥                  fun p hp => by
              have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp (hSsub hp)).1).1
              exact div_nonneg (by norm_num) (by linarith)
            positivity
      _ = (R : ℝ) ^ (-α) * ∏ p ∈ Pset, (1 + (7 / ((p : ℝ) - 7)) * (p : ℝ) ^ α) := by
          simp_rw [mul_assoc]
          rw [← 𝒪             , 𝓜                  ]
          congr 1
          refine 𝒥                rfl fun S hS => ?_
          rw [𝕮            , ← Real.finsetProd_rpow S (fun p => (p : ℝ)) (fun p _ => 𝓁               p),
              ← 𝕥                      ]
          refine 𝔉                 rfl fun p _ => by ring
      _ = (R : ℝ) ^ (-α) * (Erdos946MertensAux.V7 P₀ w)⁻¹ *
            ∏ p ∈ Pset, ((1 + (7 / ((p : ℝ) - 7)) * (p : ℝ) ^ α) / (1 + 7 / ((p : ℝ) - 7))) := by
          rw [← hV_inv, mul_assoc]
          congr 1
          rw [𝓹                      , mul_div_cancel₀]
          exact (𝓑               fun p hp => by
            have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
            have : 0 < 7 / ((p : ℝ) - 7) := div_pos (by norm_num) (by linarith)
            linarith).ne'
      _ ≤ (R : ℝ) ^ (-α) * (Erdos946MertensAux.V7 P₀ w)⁻¹ *
            𝒞        (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) := by
          have hVpos := Erdos946MertensAux.V7_pos (w := w) hP₀
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.exp_sum]
          refine 𝕺                   (fun p hp => ?_) (fun p hp => ?_)
          · have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
            have hhp : 0 < 7 / ((p : ℝ) - 7) := div_pos (by norm_num) (by linarith)
            have h1 : 0 ≤ (7 / ((p : ℝ) - 7)) * (p : ℝ) ^ α := mul_nonneg hhp.le (𝓭                (by linarith) _)
            have h2 : 0 < 1 + 7 / ((p : ℝ) - 7) := by linarith
            exact div_nonneg (by linarith) h2.le
          · have hp100 : (100 : ℝ) < p := by exact_mod_cast lt_of_le_of_lt hP₀ (mem_Ioo.mp (mem_filter.mp hp).1).1
            have hhp : 0 < 7 / ((p : ℝ) - 7) := div_pos (by norm_num) (by linarith)
            have hden : 1 ≤ 1 + 7 / ((p : ℝ) - 7) := by linarith
            have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ α := 𝔚                (by linarith) hα.le
            have hfrac : (1 + (7 / ((p : ℝ) - 7)) * (p : ℝ) ^ α) / (1 + 7 / ((p : ℝ) - 7)) ≤
                1 + (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1) := by
              rw [div_le_iff₀ (by linarith)]
              nlinarith [mul_nonneg hhp.le (sub_nonneg.mpr hp1)]
            exact hfrac.trans (by linarith [𝒸                   ((7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1))])
  -- Multiply by V7 P₀ w > 0!
  have hVpos := Erdos946MertensAux.V7_pos (w := w) hP₀
  have hG_ge : (Erdos946MertensAux.V7 P₀ w)⁻¹ -
      (R : ℝ) ^ (-α) * (Erdos946MertensAux.V7 P₀ w)⁻¹ *
        𝒞        (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) ≤ GSum P₀ w R := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hG_ge hVpos.le
  have hsimp : ((Erdos946MertensAux.V7 P₀ w)⁻¹ -
      (R : ℝ) ^ (-α) * (Erdos946MertensAux.V7 P₀ w)⁻¹ *
        𝒞        (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1))) *
      Erdos946MertensAux.V7 P₀ w =
    1 - (R : ℝ) ^ (-α) * 𝒞        (∑ p ∈ Pset, (7 / ((p : ℝ) - 7)) * ((p : ℝ) ^ α - 1)) := by
    have hV0 := hVpos.ne'
    field_simp
  linarith

/-- Elementary upper bound on the Selberg error sum:
`∑_{d <= R, valid} ρ(d) <= R * ∏_{P₀ < p <= R} (1 + 7/p)`. -/
lemma sum_rho_le_mul_prod {P₀ w R : ℕ} (_hP₀ : 100 ≤ P₀) :
    ∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv P₀ w d), rho P₀ d ≤
      (R : ℝ) * ∏ p ∈ (Ioc P₀ R).filter 𝒢        , (1 + 7 / (p : ℝ)) := by
  let D := (Icc 1 R).filter (fun d => ValidDiv P₀ w d)
  let Pset := (Ioc P₀ R).filter 𝒢        
  calc ∑ d ∈ D, rho P₀ d
      ≤ ∑ d ∈ D, (R : ℝ) * (rho P₀ d / (d : ℝ)) := by
        refine 𝒲                 fun d hd => ?_
        have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hdR : (d : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).2
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hdv := (mem_filter.mp hd).2
        have hrnn : 0 ≤ rho P₀ d := by
          unfold rho; split_ifs <;> positivity
        rw [mul_div_assoc', le_div_iff₀ hd0, mul_comm (R : ℝ)]
        exact mul_le_mul_of_nonneg_left hdR hrnn
    _ = (R : ℝ) * ∑ d ∈ D, rho P₀ d / (d : ℝ) := (𝒪              _ _ _).symm
    _ ≤ (R : ℝ) * ∏ p ∈ Pset, (1 + 7 / (p : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (𝓁               R)
        rw [𝓜                  ]
        have hinj : 𝕂         (fun d : ℕ => d.primeFactors) (D : Set ℕ) := by
          intro d1 hd1 d2 hd2 heq
          dsimp only at heq
          have hs1 := (mem_filter.mp hd1).2.2.1
          have hs2 := (mem_filter.mp hd2).2.2.1
          rw [← 𝒴                                   hs1, ← 𝒴                                   hs2, heq]
        have hsub : D.image (fun d => d.primeFactors) ⊆ Pset.powerset := by
          intro S hS
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hS
          rw [𝒻                  ]
          intro p hp
          have hdv := (mem_filter.mp hd).2
          have hdR := (mem_Icc.mp (mem_filter.mp hd).1).2
          have hp_le : p ≤ R := (𝓎             hdv.1 (𝒽                           hp)).trans hdR
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hdv.2.2 p hp).1, hp_le⟩, 𝒱                             hp⟩
        calc ∑ d ∈ D, rho P₀ d / (d : ℝ)
            = ∑ d ∈ D, ∏ p ∈ d.primeFactors, (7 / (p : ℝ)) := by
              refine 𝒥                rfl fun d hd => ?_
              have hdv := (mem_filter.mp hd).2
              unfold rho
              rw [if_pos ⟨hdv.2.1, fun p hp => (hdv.2.2 p hp).1⟩]
              have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
                conv_lhs => rw [← 𝒴                                   hdv.2.1]
                push_cast; rfl
              rw [hd_eq, 𝓹                      , 𝓱                ]
          _ = ∑ S ∈ D.image (fun d : ℕ => d.primeFactors), ∏ p ∈ S, (7 / (p : ℝ)) :=
              (𝕕                (f := fun S : Finset ℕ => ∏ p ∈ S, (7 / (p : ℝ))) hinj).symm
          _ ≤ ∑ S ∈ Pset.powerset, ∏ p ∈ S, (7 / (p : ℝ)) :=
              𝒯                                     (f := fun S : Finset ℕ => ∏ p ∈ S, (7 / (p : ℝ))) hsub fun S _ _ =>
                𝔥                  fun p _ => by positivity

end Erdos946Selberg
end

section
open Finset Filter Real
open scoped BigOperators Classical

namespace Erdos946Sieve1

open Erdos946MertensAux Erdos946Selberg

/-- Simultaneous CRT over a finite set of distinct primes. -/
lemma exists_crt_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (t : ℕ → ℕ) :
    ∃ n₀ : ℕ, ∀ p ∈ P, n₀ ≡ t p [MOD p] := by
  induction P using 𝓍                   with
  | empty => exact ⟨0, by simp⟩
  | insert p T hpT ih =>
    have hpp : p.Prime := hP p (mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨nT, hnT⟩ := ih hT
    set M := ∏ q ∈ T, q
    have hcop : p.Coprime M :=
      𝓐                      fun q hq =>
        (𝓢                  hpp (hT q hq)).mpr (fun h => hpT (h ▸ hq))
    let c := 𝖋                    hcop (t p) nT
    refine ⟨c.val, fun q hq => ?_⟩
    rw [mem_insert] at hq
    rcases hq with rfl | hqT
    · exact c.property.1
    · have hqM : q ∣ M := 𝓚                      _ hqT
      exact (c.property.2.of_dvd hqM).trans (hnT q hqT)

/-- Exact count of integers in `Icc 1 X` congruent to `r` mod `d` is within `1` of `X / d`. -/
lemma card_mod_Icc_bound (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Icc 1 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  -- Show X / d ≤ card ≤ X / d + 1? Careful: for r = 0, multiples of d in [1, X] has card = X / d;
  -- for 1 <= r < d, card = (X + d - r) / d, which is X / d or X / d + 1!
  -- Actually in ALL cases: X / d ≤ card ∧ card ≤ X / d + 1 (Wait: if r > X % d, card = X / d; if 1 <= r <= X % d, card = X / d + 1; if r = 0, card = X / d!).
  -- Let's prove: X / d ≤ card ∧ card ≤ X / d + 1!
  set S := (Icc 1 X).filter (fun m => m % d = r)
  have hlo : X / d ≤ S.card := by
    by_cases hr0 : r = 0
    · subst hr0
      -- Map k ∈ Icc 1 (X / d) to k * d ∈ S
      have hinj : 𝕂         (fun k : ℕ => k * d) ↑(Icc 1 (X / d)) := by
        intro a _ b _ heq; exact 𝔐                          hd heq
      have hsub : (Icc 1 (X / d)).image (fun k => k * d) ⊆ S := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hk1 := (mem_Icc.mp hk).1
        have hk2 := (mem_Icc.mp hk).2
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨𝔮           hk1 hd, ?_⟩, Ą                k d⟩
        exact (𝖊                    d hk2).trans (𝕆                   X d)
      calc X / d = (Icc 1 (X / d)).card := by simp
        _ = ((Icc 1 (X / d)).image (fun k => k * d)).card := (𝔦                          hinj).symm
        _ ≤ S.card := 𝓧                   hsub
    · -- 1 <= r < d: map k ∈ range (X / d) to k * d + r ∈ S!
      have hinj : 𝕂         (fun k : ℕ => k * d + r) ↑(range (X / d)) := by
        intro a _ b _ heq
        exact 𝔐                          hd (𝖌                    heq)
      have hsub : (range (X / d)).image (fun k => k * d + r) ⊆ S := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hk2 : k < X / d := mem_range.mp hk
        have hle : k * d + r ≤ X := by
          have h1 : (k + 1) * d ≤ (X / d) * d := 𝖊                    d hk2
          have h2 : (X / d) * d ≤ X := 𝕆                   X d
          nlinarith
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
        rw [Nat.add_mod, Ą               , zero_add, Nat.mod_mod, 𝓽                hr]
      calc X / d = (range (X / d)).card := by simp
        _ = ((range (X / d)).image (fun k => k * d + r)).card := (𝔦                          hinj).symm
        _ ≤ S.card := 𝓧                   hsub
  have hhi : S.card ≤ X / d + 1 := by
    -- Map m ∈ S injectively to m / d ∈ range (X / d + 1)
    have hinj : 𝕂         (fun m : ℕ => m / d) ↑S := by
      intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      have h1 := (mem_filter.mp hm1).2
      have h2 := (mem_filter.mp hm2).2
      have hd1 := 𝕡               m1 d
      have hd2 := 𝕡               m2 d
      rw [heq] at hd1
      omega
    have hsub : S.image (fun m => m / d) ⊆ range (X / d + 1) := by
      intro q hq
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
      have hmX := (mem_Icc.mp (mem_filter.mp hm).1).2
      exact mem_range.mpr (ā                 (𝕁                    hmX))
    calc S.card = (S.image (fun m => m / d)).card := (𝔦                          hinj).symm
      _ ≤ (range (X / d + 1)).card := 𝓧                   hsub
      _ = X / d + 1 := by simp
  -- Since (X / d : ℝ) <= X / d (in ℝ) < (X / d : ℝ) + 1:
  have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast 𝕆                   X d
  have hdiv_lt : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hd)]
    have hlt : X < (X / d + 1) * d := by
      have := 𝕡               X d
      have := 𝕏          X hd
      nlinarith
    have hlt' : (X : ℝ) < (((X / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hlt'
    linarith
  have hlo' : ((X / d : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlo
  have hhi' : (S.card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

/-- Setup structure for 7 shifted admissible linear forms `L i m = s i * (M₀ * m + n₀) + c i`. -/
structure ShiftedForms where
  s : Fin 7 → ℕ
  c : Fin 7 → ℕ
  P₀ : ℕ
  hP₀ : 100 ≤ P₀
  M₀ : ℕ
  hM₀_pos : 0 < M₀
  n₀ : ℕ
  L : Fin 7 → ℕ → ℕ
  F : ℕ → ℕ
  hL_def : ∀ i m, L i m = s i * (M₀ * m + n₀) + c i
  hF_def : ∀ m, F m = ∏ i : Fin 7, L i m
  hs_pos : ∀ i, 0 < s i
  hF_pos : ∀ m, 1 ≤ m → 0 < F m
  hL_gt1 : ∀ i m, 1 ≤ m → 1 < L i m
  hsmall : ∀ p : ℕ, p.Prime → p ≤ P₀ → ∀ m : ℕ, ¬ p ∣ F m
  hcop_forms : ∀ p : ℕ, p.Prime → P₀ < p → ∀ m : ℕ, ∀ i j : Fin 7, i ≠ j → ¬ (p ∣ L i m ∧ p ∣ L j m)
  hroots_prime : ∀ p : ℕ, p.Prime → P₀ < p →
    ((range p).filter (fun r => p ∣ F r)).card = 7

/-- Construct `ShiftedForms` from any admissible 7-tuple `(s, c)`. -/
lemma build_shifted_forms (s c : Fin 7 → ℕ) (hs : ∀ i, 0 < s i)
    (hdistinct : ∀ i j, i ≠ j → s i * c j ≠ s j * c i)
    (hadm : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ s i * t + c i) :
    Nonempty (ShiftedForms) ∧
      ∃ sf : ShiftedForms, sf.s = s ∧ sf.c = c := by
  let Smax := 𝔙.sup           s
  let Cmax := 𝔙.sup           c
  let Dmax := 𝔙.sup           (fun ij : Fin 7 × Fin 7 => s ij.1 * c ij.2 + s ij.2 * c ij.1)
  let P₀ := max 100 (max Smax (max Cmax Dmax))
  have hP₀ : 100 ≤ P₀ := le_max_left _ _
  have hS_le : ∀ i, s i ≤ P₀ := fun i =>
    (𝕢             (f := s) (mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC_le : ∀ i, c i ≤ P₀ := fun i =>
    (𝕢             (f := c) (mem_univ i)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hD_le : ∀ i j, s i * c j + s j * c i ≤ P₀ := fun i j =>
    (𝕢             (f := fun ij : Fin 7 × Fin 7 => s ij.1 * c ij.2 + s ij.2 * c ij.1) (mem_univ (i, j))).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let Psmall := (Icc 1 P₀).filter 𝒢        
  let M₀ := ∏ p ∈ Psmall, p
  have hM₀_pos : 0 < M₀ := 𝓑               fun p hp => (mem_filter.mp hp).2.pos
  have hM₀_ge2 : 2 ≤ M₀ := by
    have h2mem : 2 ∈ Psmall := mem_filter.mpr ⟨mem_Icc.mpr ⟨by norm_num, by omega⟩, Ď            ⟩
    exact 𝓎             hM₀_pos (𝓚                      _ h2mem)
  -- Pick t_p for each prime p <= P₀
  let t : ℕ → ℕ := fun p => if hp : p.Prime then Classical.choose (hadm p hp) else 0
  have ht : ∀ p ∈ Psmall, ∀ i, ¬ p ∣ s i * t p + c i := by
    intro p hp i
    have hpr := (mem_filter.mp hp).2
    dsimp [t]; rw [dif_pos hpr]
    exact Classical.choose_spec (hadm p hpr) i
  obtain ⟨n₀, hn₀⟩ := exists_crt_primes Psmall (fun p hp => (mem_filter.mp hp).2) t
  let L : Fin 7 → ℕ → ℕ := fun i m => s i * (M₀ * m + n₀) + c i
  let F : ℕ → ℕ := fun m => ∏ i : Fin 7, L i m
  have hL_gt1 : ∀ i m, 1 ≤ m → 1 < L i m := by
    intro i m hm
    dsimp [L]
    have hsi := hs i
    have hm2 : 2 ≤ M₀ * m := by nlinarith
    have hsm2 : 2 ≤ s i * (M₀ * m + n₀) := by nlinarith
    omega
  have hF_pos : ∀ m, 1 ≤ m → 0 < F m := fun m hm =>
    𝓑               fun i _ => lt_trans zero_lt_one (hL_gt1 i m hm)
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ P₀ → ∀ m : ℕ, ¬ p ∣ F m := by
    intro p hp hpP m hdvd
    have hpmem : p ∈ Psmall := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, hpP⟩, hp⟩
    have hpM : p ∣ M₀ := 𝓚                      _ hpmem
    obtain ⟨i, _, hi⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
    have hcong : L i m ≡ s i * t p + c i [MOD p] := by
      dsimp [L]
      have hm0 : M₀ * m ≡ 0 [MOD p] := 𝓋.mpr                      (dvd_mul_of_dvd_left hpM m)
      have h1 : M₀ * m + n₀ ≡ 0 + t p [MOD p] := hm0.add (hn₀ p hpmem)
      rw [zero_add] at h1
      exact (h1.mul_left (s i)).add_right (c i)
    have hdiv_t : p ∣ s i * t p + c i :=
      𝓋.mp                      (hcong.symm.trans (𝓋.mpr                      hi))
    exact ht p hpmem i hdiv_t
  have hcop_forms : ∀ p : ℕ, p.Prime → P₀ < p → ∀ m : ℕ, ∀ i j : Fin 7, i ≠ j → ¬ (p ∣ L i m ∧ p ∣ L j m) := by
    intro p hp hpP m i j hij ⟨hi, hj⟩
    have hne := hdistinct i j hij
    -- p | s j * L i m - s i * L j m = s j * c i - s i * c j (in ℤ)
    have h1 : (p : ℤ) ∣ (s j : ℤ) * (L i m : ℤ) := by exact_mod_cast dvd_mul_of_dvd_right hi (s j)
    have h2 : (p : ℤ) ∣ (s i : ℤ) * (L j m : ℤ) := by exact_mod_cast dvd_mul_of_dvd_right hj (s i)
    have hsub : (p : ℤ) ∣ (s j : ℤ) * (L i m : ℤ) - (s i : ℤ) * (L j m : ℤ) := dvd_sub h1 h2
    have heq : (s j : ℤ) * (L i m : ℤ) - (s i : ℤ) * (L j m : ℤ) = (s j : ℤ) * (c i : ℤ) - (s i : ℤ) * (c j : ℤ) := by
      dsimp [L]; push_cast; ring
    rw [heq] at hsub
    have hneZ : (s j : ℤ) * (c i : ℤ) - (s i : ℤ) * (c j : ℤ) ≠ 0 := by
      intro h0
      apply hne
      have : (s i : ℤ) * (c j : ℤ) = (s j : ℤ) * (c i : ℤ) := by linarith
      exact_mod_cast this
    have hsub_abs : (p : ℤ) ∣ |(s j : ℤ) * (c i : ℤ) - (s i : ℤ) * (c j : ℤ)| := by
      rcases abs_choice ((s j : ℤ) * (c i : ℤ) - (s i : ℤ) * (c j : ℤ)) with h | h <;> rw [h]
      · exact hsub
      · exact dvd_neg.mpr hsub
    have hle := Int.le_of_dvd (abs_pos.mpr hneZ) hsub_abs
    have habs_le : |(s j : ℤ) * (c i : ℤ) - (s i : ℤ) * (c j : ℤ)| ≤ (P₀ : ℤ) := by
      have hD : (s i * c j + s j * c i : ℤ) ≤ P₀ := by exact_mod_cast hD_le i j
      rw [abs_le]
      constructor <;> nlinarith [𝖂           (s i * c j), 𝖂           (s j * c i)]
    have : (p : ℤ) ≤ P₀ := hle.trans habs_le
    omega
  have hroots_prime : ∀ p : ℕ, p.Prime → P₀ < p → ((range p).filter (fun r => p ∣ F r)).card = 7 := by
    intro p hp hpP
    have : Fact p.Prime := ⟨hp⟩
    have hM₀_cop : ¬ p ∣ M₀ := by
      intro hdvd
      obtain ⟨q, hq, hqp⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
      have hqpr := (mem_filter.mp hq).2
      have hqP := (mem_Icc.mp (mem_filter.mp hq).1).2
      have heq := (𝕤                          hp hqpr).mp hqp
      omega
    have hcoef_ne : ∀ i : Fin 7, ((s i * M₀ : ℕ) : ZMod p) ≠ 0 := by
      intro i h0
      have hdvd : p ∣ s i * M₀ := (𝓸                        _ _).mp h0
      rcases hp.dvd_mul.mp hdvd with hsi | hM
      · have := 𝓎             (hs i) hsi
        have := hS_le i
        omega
      · exact hM₀_cop hM
    let root : Fin 7 → ℕ := fun i =>
      (-(((s i * n₀ + c i : ℕ) : ZMod p)) * (((s i * M₀ : ℕ) : ZMod p))⁻¹).val
    have hroot_lt : ∀ i, root i < p := fun i => Ŏ           _
    have hroot_iff : ∀ i r, r < p → (p ∣ L i r ↔ r = root i) := by
      intro i r hr
      rw [← 𝓸                       ]
      have hLcast : (L i r : ZMod p) = ((s i * M₀ : ℕ) : ZMod p) * (r : ZMod p) + ((s i * n₀ + c i : ℕ) : ZMod p) := by
        dsimp [L]; push_cast; ring
      rw [hLcast]
      have hc0 := hcoef_ne i
      constructor
      · intro h0
        have hrZ : (r : ZMod p) = -(((s i * n₀ + c i : ℕ) : ZMod p)) * (((s i * M₀ : ℕ) : ZMod p))⁻¹ := by
          have : ((s i * M₀ : ℕ) : ZMod p) * (r : ZMod p) = -((s i * n₀ + c i : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left h0
          calc (r : ZMod p) = ((s i * M₀ : ℕ) : ZMod p) * (r : ZMod p) * (((s i * M₀ : ℕ) : ZMod p))⁻¹ := by
                rw [mul_comm (((s i * M₀ : ℕ) : ZMod p)), mul_assoc, mul_inv_cancel₀ hc0, mul_one]
            _ = _ := by rw [this]
        have := congrArg ŏ        hrZ
        rwa [ō                      hr] at this
      · intro heq
        subst heq
        dsimp [root]
        rw [𝕸                    , mul_comm (((s i * M₀ : ℕ) : ZMod p)), mul_assoc,
            inv_mul_cancel₀ hc0, mul_one, neg_add_cancel]
    have hroot_inj : 𝔑                  root := by
      intro i j heq
      by_contra hij
      have hi : p ∣ L i (root i) := (hroot_iff i (root i) (hroot_lt i)).mpr rfl
      have hj : p ∣ L j (root i) := (hroot_iff j (root i) (hroot_lt i)).mpr heq
      exact hcop_forms p hp hpP (root i) i j hij ⟨hi, hj⟩
    have hset_eq : (range p).filter (fun r => p ∣ F r) = 𝔙.image           root := by
      ext r
      simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hr, hdvd⟩
        obtain ⟨i, _, hi⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
        exact ⟨i, ((hroot_iff i r hr).mp hi).symm⟩
      · rintro ⟨i, rfl⟩
        refine ⟨hroot_lt i, 𝓚                      (fun j => L j (root i)) (mem_univ i) |> dvd_trans ?_⟩
        exact (hroot_iff i (root i) (hroot_lt i)).mpr rfl
    rw [hset_eq, 𝕘                              _ hroot_inj, 𝖘               , Fintype.card_fin]
  let sf : ShiftedForms :=
    { s := s, c := c, P₀ := P₀, hP₀ := hP₀, M₀ := M₀, hM₀_pos := hM₀_pos, n₀ := n₀,
      L := L, F := F, hL_def := fun _ _ => rfl, hF_def := fun _ => rfl, hs_pos := hs,
      hF_pos := hF_pos, hL_gt1 := hL_gt1, hsmall := hsmall, hcop_forms := hcop_forms,
      hroots_prime := hroots_prime }
  exact ⟨⟨sf⟩, sf, rfl, rfl⟩

/-- Divisibility of `sf.F m` depends only on `m % d`. -/
lemma F_dvd_mod_iff (sf : ShiftedForms) {d m : ℕ} (_hd : 0 < d) :
    d ∣ sf.F m ↔ d ∣ sf.F (m % d) := by
  have hmod : m ≡ m % d [MOD d] := (Nat.mod_modEq m d).symm
  have hFmod : sf.F m ≡ sf.F (m % d) [MOD d] := by
    rw [sf.hF_def, sf.hF_def]
    -- Product of congruent terms
    have hL : ∀ i : Fin 7, sf.L i m ≡ sf.L i (m % d) [MOD d] := fun i => by
      rw [sf.hL_def, sf.hL_def]
      exact (((hmod.mul_left sf.M₀).add_right sf.n₀).mul_left (sf.s i)).add_right (sf.c i)
    -- Induction on Finset.univ
    have hprod : ∀ S : Finset (Fin 7), (∏ i ∈ S, sf.L i m) ≡ (∏ i ∈ S, sf.L i (m % d)) [MOD d] := by
      intro S
      induction S using 𝓍                   with
      | empty => simp [Nat.ModEq.refl]
      | insert a T haT ih =>
        rw [𝓉                  haT, 𝓉                  haT]
        exact (hL a).mul ih
    exact hprod 𝔙          
  exact ⟨fun h => 𝓋.mp                      (hFmod.symm.trans (𝓋.mpr                      h)),
         fun h => 𝓋.mp                      (hFmod.trans (𝓋.mpr                      h))⟩

/-- Exact root count modulo any squarefree `d` with all prime factors `> sf.P₀` is `7 ^ d.primeFactors.card`! -/
lemma card_roots_squarefree (sf : ShiftedForms) {d : ℕ}
    (hd0 : 0 < d) (hsf : Squarefree d) (hgt : ∀ p ∈ d.primeFactors, sf.P₀ < p) :
    ((range d).filter (fun r => d ∣ sf.F r)).card = 7 ^ d.primeFactors.card := by
  -- Induction on d.primeFactors.card (or strong induction on d)
  induction hd_card : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      by_contra hne
      have hne' := 𝔭.mpr                         (by omega : 1 < d)
      have := 𝖝.mpr               hne'
      omega
    subst hd1
    simp
  | succ k ih =>
    have hne : d.primeFactors.Nonempty := 𝖝.mp               (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpr : p.Prime := 𝒱                             hp
    have hpd : p ∣ d := 𝒽                           hp
    have hpP : sf.P₀ < p := hgt p hp
    set q := d / p
    have hmul : p * q = d := 𝒹                   hpd
    have hq0 : 0 < q := 𝖄           (𝓎             hd0 hpd) hpr.pos
    have hqsf : Squarefree q := hsf.squarefree_of_dvd (𝓒                  hpd)
    have hcop : p.Coprime q := by
      refine 𝖛                  fun l hl hlp hlq => ?_
      have : l * l ∣ d := by rw [← hmul]; exact mul_dvd_mul hlp hlq
      exact (𝓈.mp                                   hsf l hl) this
    have hqgt : ∀ l ∈ q.primeFactors, sf.P₀ < l := fun l hl =>
      hgt l (𝔸                     (𝓒                  hpd) hd0.ne' hl)
    have hpf_eq : d.primeFactors = insert p q.primeFactors := by
      rw [← hmul, 𝓊                    hpr.ne_zero hq0.ne', hpr.primeFactors]
      ext l; simp
    have hp_not_q : p ∉ q.primeFactors := by
      intro hmem
      have : p ∣ q := 𝒽                           hmem
      exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ ğ           (dvd_refl p) this)
    have hqcard : q.primeFactors.card = k := by
      rw [hpf_eq, Ň                            hp_not_q] at hd_card
      omega
    have ihq := ih hq0 hqsf hqgt hqcard
    have ihp := sf.hroots_prime p hpr hpP
    -- Biject roots mod d = p * q with (roots mod p) ×ˢ (roots mod q) via r ↦ (r % p, r % q)!
    set Rd := (range d).filter (fun r => d ∣ sf.F r)
    set Rp := (range p).filter (fun r => p ∣ sf.F r)
    set Rq := (range q).filter (fun r => q ∣ sf.F r)
    have hbij : Rd.card = (Rp ×ˢ Rq).card := by
      refine ň               (fun r _ => (r % p, r % q)) ?_ ?_ ?_
      · intro r hr
        have hdr := (mem_filter.mp hr).2
        have hpr' : p ∣ sf.F (r % p) := (F_dvd_mod_iff sf hpr.pos).mp (hpd.trans hdr)
        have hqr' : q ∣ sf.F (r % q) := (F_dvd_mod_iff sf hq0).mp ((𝓒                  hpd).trans hdr)
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (𝕏          r hpr.pos), hpr'⟩,
          mem_filter.mpr ⟨mem_range.mpr (𝕏          r hq0), hqr'⟩⟩
      · intro r1 hr1 r2 hr2 heq
        have h1lt : r1 < p * q := hmul ▸ mem_range.mp (mem_filter.mp hr1).1
        have h2lt : r2 < p * q := hmul ▸ mem_range.mp (mem_filter.mp hr2).1
        have hp_eq : r1 ≡ r2 [MOD p] := congrArg Prod.fst heq
        have hq_eq : r1 ≡ r2 [MOD q] := congrArg Prod.snd heq
        have hpq_eq : r1 ≡ r2 [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, hq_eq⟩
        change r1 % (p * q) = r2 % (p * q) at hpq_eq
        rwa [𝓽                h1lt, 𝓽                h2lt] at hpq_eq
      · intro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        let c := 𝖋                    hcop a b
        have hc_lt : c.val < d := by rw [← hmul]; exact Nat.chineseRemainder_lt_mul hcop a b hpr.ne_zero hq0.ne'
        have hca : c.val % p = a := by
          have := c.property.1; change c.val % p = a % p at this
          rwa [𝓽                (mem_range.mp (mem_filter.mp ha).1)] at this
        have hcb : c.val % q = b := by
          have := c.property.2; change c.val % q = b % q at this
          rwa [𝓽                (mem_range.mp (mem_filter.mp hb).1)] at this
        have hpc : p ∣ sf.F c.val := (F_dvd_mod_iff sf hpr.pos).mpr (by rw [hca]; exact (mem_filter.mp ha).2)
        have hqc : q ∣ sf.F c.val := (F_dvd_mod_iff sf hq0).mpr (by rw [hcb]; exact (mem_filter.mp hb).2)
        have hdc : d ∣ sf.F c.val := hmul ▸ hcop.mul_dvd_of_dvd_of_dvd hpc hqc
        exact ⟨c.val, mem_filter.mpr ⟨mem_range.mpr hc_lt, hdc⟩, Prod.ext hca hcb⟩
    rw [hbij, Ņ                  , ihp, ihq, pow_succ']

/-- Master counting approximation: for any valid `d`, `|#{m ∈ Icc 1 X | d | F m} - g(d) * X| <= rho(d)`. -/
lemma count_dvd_approx (sf : ShiftedForms) (X d : ℕ)
    (hd0 : 0 < d) (hsf : Squarefree d) (hgt : ∀ p ∈ d.primeFactors, sf.P₀ < p) :
    |(((Icc 1 X).filter (fun m => d ∣ sf.F m)).card : ℝ) - gFunc sf.P₀ d * (X : ℝ)| ≤ rho sf.P₀ d := by
  set R := (range d).filter (fun r => d ∣ sf.F r)
  have hRcard : R.card = 7 ^ d.primeFactors.card := card_roots_squarefree sf hd0 hsf hgt
  -- Partition (Icc 1 X).filter (d | F m) by m % d ∈ R!
  have hpart : ((Icc 1 X).filter (fun m => d ∣ sf.F m)).card =
      ∑ r ∈ R, ((Icc 1 X).filter (fun m => m % d = r)).card := by
    have hbij : (Icc 1 X).filter (fun m => d ∣ sf.F m) =
        R.biUnion (fun r => (Icc 1 X).filter (fun m => m % d = r)) := by
      ext m
      simp only [mem_filter, mem_biUnion, R, mem_range]
      constructor
      · rintro ⟨hm, hdvd⟩
        exact ⟨m % d, ⟨𝕏          m hd0, (F_dvd_mod_iff sf hd0).mp hdvd⟩, hm, rfl⟩
      · rintro ⟨r, ⟨_, hr⟩, hm, rfl⟩
        exact ⟨hm, (F_dvd_mod_iff sf hd0).mpr hr⟩
    rw [hbij, 𝕻                  ]
    intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [𝔞                   ]
    intro m hm1 hm2
    exact hne ((mem_filter.mp hm1).2.symm.trans (mem_filter.mp hm2).2)
  have hrho : rho sf.P₀ d = (R.card : ℝ) := by
    unfold rho
    rw [if_pos ⟨hsf, hgt⟩, hRcard]
    push_cast; rfl
  have hg : gFunc sf.P₀ d * (X : ℝ) = ∑ _r ∈ R, ((X : ℝ) / (d : ℝ)) := by
    unfold gFunc
    rw [hrho, 𝔎               , nsmul_eq_mul]
    ring
  rw [hpart, Nat.cast_sum, hg, ← 𝒿                     , hrho]
  calc |∑ r ∈ R, ((((Icc 1 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ R, |(((Icc 1 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| :=
        𝔨                         _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
        refine 𝒲                 fun r hr => card_mod_Icc_bound X d r hd0 (mem_range.mp (mem_filter.mp hr).1)
    _ = (R.card : ℝ) := by simp

/-- Corollary for `I_p = (Icc 1 X).filter (p | F m)` when `p.Prime`, `sf.P₀ < p`, and `w <= p`:
ready to feed directly into `selberg_upper` with `K_err = 7`! -/
lemma count_dvd_approx_Ap (sf : ShiftedForms) {w p : ℕ} (X : ℕ)
    (hp : p.Prime) (hpP : sf.P₀ < p) (hwp : w ≤ p) :
    ∀ d : ℕ, ValidDiv sf.P₀ w d →
      |((((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter (fun m => d ∣ sf.F m)).card : ℝ) -
        gFunc sf.P₀ d * ((7 / (p : ℝ)) * (X : ℝ))| ≤ 7 * rho sf.P₀ d := by
  intro d hd
  have hcop : p.Coprime d := by
    refine hp.coprime_iff_not_dvd.mpr fun hpd => ?_
    have hmem : p ∈ d.primeFactors := 𝓓.mpr                    ⟨hp, hpd, hd.1.ne'⟩
    have := (hd.2.2 p hmem).2
    omega
  have hfilt : ((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter (fun m => d ∣ sf.F m) =
      (Icc 1 X).filter (fun m => (p * d) ∣ sf.F m) := by
    ext m; simp only [mem_filter]
    constructor
    · rintro ⟨⟨hm, hpm⟩, hdm⟩; exact ⟨hm, hcop.mul_dvd_of_dvd_of_dvd hpm hdm⟩
    · rintro ⟨hm, hpdm⟩; exact ⟨⟨hm, (dvd_mul_right p d).trans hpdm⟩, (dvd_mul_left d p).trans hpdm⟩
  have hpd_pos : 0 < p * d := 𝔮           hp.pos hd.1
  have hpd_sf : Squarefree (p * d) := (𝔇                  hcop).mpr ⟨hp.squarefree, hd.2.1⟩
  have hpd_gt : ∀ q ∈ (p * d).primeFactors, sf.P₀ < q := by
    intro q hq
    rw [𝓊                    hp.ne_zero hd.1.ne', mem_union] at hq
    rcases hq with hqp | hqd
    · rw [hp.primeFactors, mem_singleton] at hqp; subst hqp; exact hpP
    · exact (hd.2.2 q hqd).1
  have happrox := count_dvd_approx sf X (p * d) hpd_pos hpd_sf hpd_gt
  have hrho_pd : rho sf.P₀ (p * d) = 7 * rho sf.P₀ d := by
    unfold rho
    rw [if_pos ⟨hpd_sf, hpd_gt⟩, if_pos ⟨hd.2.1, fun q hq => (hd.2.2 q hq).1⟩,
        𝓊                    hp.ne_zero hd.1.ne',
        𝓿                             hcop.disjoint_primeFactors, hp.primeFactors, card_singleton,
        pow_add, pow_one]
  have hg_pd : gFunc sf.P₀ (p * d) * (X : ℝ) = gFunc sf.P₀ d * ((7 / (p : ℝ)) * (X : ℝ)) := by
    unfold gFunc
    rw [hrho_pd, ē           ]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    field_simp
  rwa [hfilt, ← hg_pd, ← hrho_pd]

/-- Sifted count `SCount sf X w = #{m ∈ Icc 1 X | ∀ p < w, p.Prime → sf.P₀ < p → ¬ p | F m}`. -/
noncomputable def SSet (sf : ShiftedForms) (X w : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun m => ∀ p : ℕ, p.Prime → sf.P₀ < p → p < w → ¬ p ∣ sf.F m)

/-- Exact inclusion-exclusion lower bound at small cutoff `z₀`:
`|(SSet sf X z₀).card - X * V7 sf.P₀ z₀| <= 8 ^ z₀`! -/
lemma exact_crt_ie (sf : ShiftedForms) (X z₀ : ℕ) :
    (X : ℝ) * V7 sf.P₀ z₀ - (8 : ℝ) ^ z₀ ≤ ((SSet sf X z₀).card : ℝ) := by
  let Pset := (Ioo sf.P₀ z₀).filter 𝒢        
  -- Indicator identity for every m ∈ Icc 1 X:
  -- 1_{m ∈ SSet} = ∏_{p ∈ Pset} (1 - 1_{p | F m}) = ∑_{S ⊆ Pset} (-1)^|S| * 1_{(∏ S) | F m}
  have hind : ∀ m ∈ Icc 1 X,
      (if ∀ p : ℕ, p.Prime → sf.P₀ < p → p < z₀ → ¬ p ∣ sf.F m then (1 : ℝ) else 0) =
        ∑ S ∈ Pset.powerset, (-1 : ℝ) ^ S.card * (if (∏ p ∈ S, p) ∣ sf.F m then (1 : ℝ) else 0) := by
    intro m _
    have hprod_ind :
        (if ∀ p : ℕ, p.Prime → sf.P₀ < p → p < z₀ → ¬ p ∣ sf.F m then (1 : ℝ) else 0) =
          ∏ p ∈ Pset, (1 + (if p ∣ sf.F m then (-1 : ℝ) else 0)) := by
      by_cases h : ∀ p : ℕ, p.Prime → sf.P₀ < p → p < z₀ → ¬ p ∣ sf.F m
      · rw [if_pos h]
        symm
        refine ľ                  fun p hp => ?_
        have h1 := mem_Ioo.mp (mem_filter.mp hp).1
        have h2 := (mem_filter.mp hp).2
        rw [if_neg (h p h2 h1.1 h1.2), add_zero]
      · rw [if_neg h]
        push Not at h
        obtain ⟨p, hp, hlo, hhi, hdvd⟩ := h
        symm
        refine 𝔾                   (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hlo, hhi⟩, hp⟩) ?_
        rw [if_pos hdvd]; norm_num
    rw [hprod_ind, 𝓜                  ]
    refine 𝒥                rfl fun S hS => ?_
    have hSsub := 𝒻.mp                   hS
    have hS_dvd : (∏ p ∈ S, p) ∣ sf.F m ↔ ∀ p ∈ S, p ∣ sf.F m := by
      have hpS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp (hSsub hp)).2
      clear hprod_ind hS hSsub
      induction S using 𝓍                   with
      | empty => simp
      | insert p T hpT ih =>
        have hpp : p.Prime := hpS p (mem_insert_self p T)
        have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
        have hcop : p.Coprime (∏ q ∈ T, q) :=
          𝓐                      fun q hq =>
            (𝓢                  hpp (hT q hq)).mpr (fun h => hpT (h ▸ hq))
        rw [𝓉                  hpT]
        constructor
        · intro h q hq
          rw [mem_insert] at hq
          rcases hq with rfl | hqT
          · exact (dvd_mul_right q _).trans h
          · exact (ih hT).mp ((dvd_mul_left _ p).trans h) q hqT
        · intro h
          exact hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self p T))
            ((ih hT).mpr fun q hq => h q (mem_insert_of_mem hq))
    by_cases hall : ∀ p ∈ S, p ∣ sf.F m
    · rw [if_pos (hS_dvd.mpr hall), mul_one]
      have : ∀ p ∈ S, (if p ∣ sf.F m then (-1 : ℝ) else 0) = -1 := fun p hp => if_pos (hall p hp)
      rw [𝔉                 rfl this, 𝓱                ]
    · rw [if_neg (fun h => hall (hS_dvd.mp h)), mul_zero]
      push Not at hall
      obtain ⟨p, hpS, hnd⟩ := hall
      exact 𝔾                   hpS (if_neg hnd)
  -- Sum over m ∈ Icc 1 X and swap sums!
  have hsum_eq : ((SSet sf X z₀).card : ℝ) =
      ∑ S ∈ Pset.powerset, (-1 : ℝ) ^ S.card * (((Icc 1 X).filter (fun m => (∏ p ∈ S, p) ∣ sf.F m)).card : ℝ) := by
    have h1 : ((SSet sf X z₀).card : ℝ) =
        ∑ m ∈ Icc 1 X, if ∀ p : ℕ, p.Prime → sf.P₀ < p → p < z₀ → ¬ p ∣ sf.F m then (1 : ℝ) else 0 := by
      unfold SSet; rw [𝖖               ]
    rw [h1, 𝒥                rfl hind, 𝔅              ]
    refine 𝒥                rfl fun S _ => ?_
    rw [← 𝒪             , 𝖖               ]
  -- Main term: ∑_{S ⊆ Pset} (-1)^|S| * g(∏ S) * X = X * ∏_{p ∈ Pset} (1 - 7/p) = X * V7 sf.P₀ z₀!
  have hmain_eq :
      ∑ S ∈ Pset.powerset, (-1 : ℝ) ^ S.card * (gFunc sf.P₀ (∏ p ∈ S, p) * (X : ℝ)) =
        (X : ℝ) * V7 sf.P₀ z₀ := by
    unfold V7
    have hprod_rew : ∏ p ∈ Pset, (1 - 7 / (p : ℝ)) = ∏ p ∈ Pset, (1 + (-(7 / (p : ℝ)))) := by
      refine 𝔉                 rfl fun p _ => by ring
    rw [hprod_rew, 𝓜                  , 𝒪             ]
    refine 𝒥                rfl fun S hS => ?_
    have hSsub := 𝒻.mp                   hS
    have hpS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp (hSsub hp)).2
    have hsfS : Squarefree (∏ p ∈ S, p) := by
      clear hS hSsub hprod_rew hsum_eq hind
      induction S using 𝓍                   with
      | empty => simp
      | insert p T hpT ih =>
        rw [𝓉                  hpT]
        have hpp := hpS p (mem_insert_self p T)
        have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
        have hcop : p.Coprime (∏ q ∈ T, q) :=
          𝓐                      fun q hq =>
            (𝓢                  hpp (hT q hq)).mpr (fun h => hpT (h ▸ hq))
        exact (𝔇                  hcop).mpr ⟨hpp.squarefree, ih hT⟩
    have hpfS : (∏ p ∈ S, p).primeFactors = S := by
      clear hsfS hS hSsub hprod_rew hsum_eq hind
      induction S using 𝓍                   with
      | empty => simp
      | insert p T hpT ih =>
        have hpp := hpS p (mem_insert_self p T)
        have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
        have hTpos : 0 < ∏ q ∈ T, q := 𝓑               fun q hq => (hT q hq).pos
        rw [𝓉                  hpT, 𝓊                    hpp.ne_zero hTpos.ne', hpp.primeFactors, ih hT]
        ext q; simp
    have hgtS : ∀ p ∈ (∏ q ∈ S, q).primeFactors, sf.P₀ < p := by
      intro p hp; rw [hpfS] at hp; exact (mem_Ioo.mp (mem_filter.mp (hSsub hp)).1).1
    unfold gFunc rho
    rw [if_pos ⟨hsfS, hgtS⟩, hpfS, 𝕮            ]
    have hprod_neg : ∏ p ∈ S, (-(7 / (p : ℝ))) = (-1 : ℝ) ^ S.card * ((7 : ℝ) ^ S.card / ∏ p ∈ S, (p : ℝ)) := by
      have : ∏ p ∈ S, (-(7 / (p : ℝ))) = ∏ p ∈ S, ((-1 : ℝ) * (7 / (p : ℝ))) :=
        𝔉                 rfl fun p _ => by ring
      rw [this, 𝕥                      , 𝓱                , 𝓹                      , 𝓱                ]
    rw [hprod_neg]
    ring
  -- Error bound: ≤ ∑_{S ⊆ Pset} 7^|S| = 8^Pset.card ≤ 8^z₀!
  have herr_le : |((SSet sf X z₀).card : ℝ) - (X : ℝ) * V7 sf.P₀ z₀| ≤ (8 : ℝ) ^ z₀ := by
    rw [hsum_eq, ← hmain_eq, ← 𝒿                     ]
    calc |∑ S ∈ Pset.powerset,
            ((-1 : ℝ) ^ S.card * (((Icc 1 X).filter (fun m => (∏ p ∈ S, p) ∣ sf.F m)).card : ℝ) -
             (-1 : ℝ) ^ S.card * (gFunc sf.P₀ (∏ p ∈ S, p) * (X : ℝ)))|
        ≤ ∑ S ∈ Pset.powerset,
            |(-1 : ℝ) ^ S.card * ((((Icc 1 X).filter (fun m => (∏ p ∈ S, p) ∣ sf.F m)).card : ℝ) -
              gFunc sf.P₀ (∏ p ∈ S, p) * (X : ℝ))| := by
          refine le_trans (𝔨                         _ _) (le_of_eq ?_)
          refine 𝒥                rfl fun S _ => by ring_nf
      _ ≤ ∑ S ∈ Pset.powerset, (7 : ℝ) ^ S.card := by
          refine 𝒲                 fun S hS => ?_
          have hSsub := 𝒻.mp                   hS
          have hpS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp (hSsub hp)).2
          have hposS : 0 < ∏ p ∈ S, p := 𝓑               fun p hp => (hpS p hp).pos
          have hsfS : Squarefree (∏ p ∈ S, p) := by
            clear hposS hS hSsub hmain_eq hsum_eq hind
            induction S using 𝓍                   with
            | empty => simp
            | insert p T hpT ih =>
              rw [𝓉                  hpT]
              have hpp := hpS p (mem_insert_self p T)
              have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
              have hcop : p.Coprime (∏ q ∈ T, q) :=
                𝓐                      fun q hq =>
                  (𝓢                  hpp (hT q hq)).mpr (fun h => hpT (h ▸ hq))
              exact (𝔇                  hcop).mpr ⟨hpp.squarefree, ih hT⟩
          have hpfS : (∏ p ∈ S, p).primeFactors = S := by
            clear hposS hsfS hS hSsub hmain_eq hsum_eq hind
            induction S using 𝓍                   with
            | empty => simp
            | insert p T hpT ih =>
              have hpp := hpS p (mem_insert_self p T)
              have hT : ∀ q ∈ T, q.Prime := fun q hq => hpS q (mem_insert_of_mem hq)
              have hTpos : 0 < ∏ q ∈ T, q := 𝓑               fun q hq => (hT q hq).pos
              rw [𝓉                  hpT, 𝓊                    hpp.ne_zero hTpos.ne', hpp.primeFactors, ih hT]
              ext q; simp
          have hgtS : ∀ p ∈ (∏ q ∈ S, q).primeFactors, sf.P₀ < p := by
            intro p hp; rw [hpfS] at hp; exact (mem_Ioo.mp (mem_filter.mp (hSsub hp)).1).1
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hbound := count_dvd_approx sf X (∏ p ∈ S, p) hposS hsfS hgtS
          unfold rho at hbound
          rw [if_pos ⟨hsfS, hgtS⟩, hpfS] at hbound
          exact hbound
      _ = (8 : ℝ) ^ Pset.card := by
          have : (8 : ℝ) ^ Pset.card = ∏ _p ∈ Pset, (1 + (7 : ℝ)) := by
            rw [𝓱                ]; norm_num
          rw [this, 𝓜                  ]
          refine 𝒥                rfl fun S _ => by rw [𝓱                ]
      _ ≤ (8 : ℝ) ^ z₀ := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have hsub : Pset ⊆ range z₀ := fun p hp => mem_range.mpr (mem_Ioo.mp (mem_filter.mp hp).1).2
          exact (𝓧                   hsub).trans_eq (𝖑                 z₀)
  linarith [(abs_le.mp herr_le).1]

/-- Exact finite telescoping identity for `V7`:
`V7 P₀ z₀ - ∑_{z₀ <= p < z, p.Prime} (7/p) * V7 P₀ p = V7 P₀ z` whenever `P₀ < z₀ <= z`. -/
lemma V7_telescope {P₀ z₀ z : ℕ} (hP₀ : P₀ < z₀) (hz : z₀ ≤ z) :
    V7 P₀ z₀ - ∑ p ∈ (Ico z₀ z).filter 𝒢        , (7 / (p : ℝ)) * V7 P₀ p = V7 P₀ z := by
  induction z, hz using 𝓾                with
  | base => simp
  | succ w hw ih =>
    have hIco : (Ico z₀ (w + 1)).filter 𝒢         =
        if w.Prime then insert w ((Ico z₀ w).filter 𝒢        ) else (Ico z₀ w).filter 𝒢         := by
      have h1 : Ico z₀ (w + 1) = insert w (Ico z₀ w) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [h1, 𝔜                   ]
    have hVstep : V7 P₀ (w + 1) =
        if w.Prime then (1 - 7 / (w : ℝ)) * V7 P₀ w else V7 P₀ w := by
      unfold V7
      have h1 : Ioo P₀ (w + 1) = insert w (Ioo P₀ w) := by
        ext x; simp only [mem_Ioo, mem_insert]; omega
      have hnot : w ∉ (Ioo P₀ w).filter 𝒢         := by simp
      rw [h1, 𝔜                   ]
      split_ifs with hp
      · rw [𝓉                  hnot]
      · rfl
    rw [hIco, hVstep]
    split_ifs with hp
    · have hnot : w ∉ (Ico z₀ w).filter 𝒢         := by simp
      rw [𝓘                 hnot]
      linarith
    · exact ih

/-- Exact finite Buchstab identity:
`SSet sf X z = SSet sf X z₀ \ ⋃_{z₀ <= p < z} S_p(p)` (disjoint union by least prime factor `>= z₀`),
hence `(SSet sf X z).card = (SSet sf X z₀).card - ∑_{z₀ <= p < z, p.Prime} (SSet_p sf X p).card`! -/
lemma buchstab_card_eq (sf : ShiftedForms) {X z₀ z : ℕ} (hP₀ : sf.P₀ < z₀) (hz : z₀ ≤ z) :
    ((SSet sf X z).card : ℝ) =
      ((SSet sf X z₀).card : ℝ) -
        ∑ p ∈ (Ico z₀ z).filter 𝒢        ,
          ((((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter
            (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < p → ¬ q ∣ sf.F m)).card : ℝ) := by
  induction z, hz using 𝓾                with
  | base => simp
  | succ w hw ih =>
    have hIco : (Ico z₀ (w + 1)).filter 𝒢         =
        if w.Prime then insert w ((Ico z₀ w).filter 𝒢        ) else (Ico z₀ w).filter 𝒢         := by
      have h1 : Ico z₀ (w + 1) = insert w (Ico z₀ w) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [h1, 𝔜                   ]
    rw [hIco]
    split_ifs with hp
    · have hnot : w ∉ (Ico z₀ w).filter 𝒢         := by simp
      rw [𝓘                 hnot]
      -- Show SSet sf X w = SSet sf X (w + 1) ⊔ ((Icc 1 X).filter (w | F m)).filter (rough < w)
      have hdisj : Disjoint (SSet sf X (w + 1))
          (((Icc 1 X).filter (fun m => w ∣ sf.F m)).filter
            (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < w → ¬ q ∣ sf.F m)) := by
        rw [𝔞                   ]
        intro m hm1 hm2
        have hrough := (mem_filter.mp hm1).2
        have hwdvd := (mem_filter.mp (mem_filter.mp hm2).1).2
        exact hrough w hp (lt_of_lt_of_le hP₀ hw) (Nat.lt_succ_self w) hwdvd
      have hunion : SSet sf X (w + 1) ∪
          (((Icc 1 X).filter (fun m => w ∣ sf.F m)).filter
            (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < w → ¬ q ∣ sf.F m)) = SSet sf X w := by
        ext m; simp only [mem_union, SSet, mem_filter]
        constructor
        · rintro (⟨hm, h⟩ | ⟨⟨hm, _⟩, h⟩)
          · exact ⟨hm, fun q hq hlo hhi => h q hq hlo (Ā                 hhi)⟩
          · exact ⟨hm, h⟩
        · rintro ⟨hm, h⟩
          by_cases hwdvd : w ∣ sf.F m
          · exact Or.inr ⟨⟨hm, hwdvd⟩, h⟩
          · refine Or.inl ⟨hm, fun q hq hlo hhi => ?_⟩
            by_cases hqw : q = w
            · subst hqw; exact hwdvd
            · exact h q hq hlo (by omega)
      have hcard : (SSet sf X (w + 1)).card +
          (((Icc 1 X).filter (fun m => w ∣ sf.F m)).filter
            (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < w → ¬ q ∣ sf.F m)).card =
          (SSet sf X w).card := by
        rw [← 𝓿                             hdisj, hunion]
      have hcardR : ((SSet sf X (w + 1)).card : ℝ) +
          ((((Icc 1 X).filter (fun m => w ∣ sf.F m)).filter
            (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < w → ¬ q ∣ sf.F m)).card : ℝ) =
          ((SSet sf X w).card : ℝ) := by exact_mod_cast hcard
      linarith
    · have hsame : SSet sf X (w + 1) = SSet sf X w := by
        ext m; simp only [SSet, mem_filter]
        constructor
        · rintro ⟨hm, h⟩; exact ⟨hm, fun q hq hlo hhi => h q hq hlo (Ā                 hhi)⟩
        · rintro ⟨hm, h⟩; refine ⟨hm, fun q hq hlo hhi => ?_⟩
          have hne : q ≠ w := fun heq => hp (heq ▸ hq)
          exact h q hq hlo (by omega)
      rw [hsame]; exact ih

end Erdos946Sieve1
end

section
open Finset Filter Real
open scoped BigOperators Classical

namespace Erdos946Sieve2

open Erdos946MertensAux Erdos946Selberg Erdos946Sieve1

/-! ### Part 1: Elementary numerical certificates for `exp` and `log` -/

lemma exp_le_inv_one_sub_div16 {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 16) :
    𝒞        c ≤ ((1 - c / 16) ^ 16)⁻¹ := by
  have h1 : 0 < 1 - c / 16 := by linarith
  have h2 : 1 - c / 16 ≤ 𝒞        (-(c / 16)) := by
    linarith [𝒸                   (-(c / 16))]
  have h3 : (1 - c / 16) ^ 16 ≤ 𝒞        (-c) := by
    calc (1 - c / 16) ^ 16
        ≤ (𝒞        (-(c / 16))) ^ 16 := pow_le_pow_left₀ h1.le h2 16
      _ = 𝒞        (((16 : ℕ) : ℝ) * (-(c / 16))) := (𝓮                _ 16).symm
      _ = 𝒞        (-c) := by congr 1; push_cast; ring
  rw [𝕱           ] at h3
  calc 𝒞        c = ((𝒞        c)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ ((1 - c / 16) ^ 16)⁻¹ := inv_anti₀ (pow_pos h1 16) h3

lemma exp_neg_le_of_taylor12 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : 1 / b ≤ ∑ i ∈ range 13, a ^ i / (i.factorial : ℝ)) :
    𝒞        (-a) ≤ b := by
  rw [𝕱           , inv_le_comm₀ (𝓂            a) hb]
  rw [one_div] at h
  exact h.trans (𝔬                         ha 13)

lemma log_le_of_taylor10 {x L : ℝ} (hx : 0 < x) (hL : 0 ≤ L)
    (h : x ≤ ∑ i ∈ range 11, L ^ i / (i.factorial : ℝ)) :
    𝒜        x ≤ L :=
  (𝓃                      hx).mpr (h.trans (𝔬                         hL 11))

/-- Buchstab tail kernel bound: for all `t >= 69/2`, `(t / 34)^7 * t^2 * exp(27/2 - (13/20) * t) <= 9/50`. -/
lemma buchstab_kernel_bound {t : ℝ} (ht : (69 / 2 : ℝ) ≤ t) :
    (t / 34) ^ 7 * t ^ 2 * 𝒞        ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t) ≤ 9 / 50 := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ 9 * 𝒞        (-(13 / 20 : ℝ) * x)) (Set.Ici (69 / 2 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (69 / 2 : ℝ)) ?_ ?_ ?_
    · exact (continuous_pow 9 |>.mul (𝖈.comp                   (continuous_const.mul continuous_id))).continuousOn
    · exact ((differentiable_pow 9).mul (Real.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))).differentiableOn
    · intro x hx
      have hx' : (69 / 2 : ℝ) < x := by simpa [interior_Ici] using hx
      have hd : HasDerivAt (fun z : ℝ => z ^ 9 * 𝒞        (-(13 / 20 : ℝ) * z))
          ((9 - (13 / 20 : ℝ) * x) * x ^ 8 * 𝒞        (-(13 / 20 : ℝ) * x)) x := by
        have d1 : HasDerivAt (fun z : ℝ => z ^ 9) (9 * x ^ 8) x := by
          simpa using hasDerivAt_pow 9 x
        have dlin : HasDerivAt (fun z : ℝ => -(13 / 20 : ℝ) * z) (-(13 / 20 : ℝ)) x := by
          simpa using (hasDerivAt_id x).const_mul (-(13 / 20 : ℝ))
        have d2 : HasDerivAt (fun z : ℝ => 𝒞        (-(13 / 20 : ℝ) * z))
            (𝒞        (-(13 / 20 : ℝ) * x) * (-(13 / 20 : ℝ))) x :=
          (𝓻                   (-(13 / 20 : ℝ) * x)).comp x dlin
        have dm := d1.mul d2
        have hdeq : 9 * x ^ 8 * 𝒞        (-(13 / 20 : ℝ) * x) +
            x ^ 9 * (𝒞        (-(13 / 20 : ℝ) * x) * (-(13 / 20 : ℝ))) =
            (9 - (13 / 20 : ℝ) * x) * x ^ 8 * 𝒞        (-(13 / 20 : ℝ) * x) := by ring
        rwa [hdeq] at dm
      rw [hd.deriv]
      have h1 : 9 - (13 / 20 : ℝ) * x ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h1 (pow_nonneg (by linarith) 8))
        (𝓂            _).le
  have hle_at : t ^ 9 * 𝒞        (-(13 / 20 : ℝ) * t) ≤
      (69 / 2 : ℝ) ^ 9 * 𝒞        (-(13 / 20 : ℝ) * (69 / 2)) :=
    hanti (𝖁.mpr           le_rfl) ht ht
  have hrew : (t / 34) ^ 7 * t ^ 2 * 𝒞        ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t) =
      (1 / 34 ^ 7) * (t ^ 9 * 𝒞        (-(13 / 20 : ℝ) * t)) * 𝒞        (27 / 2 : ℝ) := by
    rw [show (27 / 2 : ℝ) - (13 / 20 : ℝ) * t = (27 / 2 : ℝ) + (-(13 / 20 : ℝ) * t) by ring, 𝔄           ]
    ring
  have hval : (1 / 34 ^ 7 : ℝ) * ((69 / 2 : ℝ) ^ 9 * 𝒞        (-(13 / 20 : ℝ) * (69 / 2))) * 𝒞        (27 / 2 : ℝ) =
      ((69 / 2 / 34) ^ 7 * (69 / 2 : ℝ) ^ 2) * 𝒞        (-(357 / 40 : ℝ)) := by
    rw [show (1 / 34 ^ 7 : ℝ) * ((69 / 2 : ℝ) ^ 9 * 𝒞        (-(13 / 20 : ℝ) * (69 / 2))) * 𝒞        (27 / 2 : ℝ) =
        ((69 / 2 / 34) ^ 7 * (69 / 2 : ℝ) ^ 2) * (𝒞        (-(13 / 20 : ℝ) * (69 / 2)) * 𝒞        (27 / 2 : ℝ)) by ring,
        ← 𝔄           ]
    congr 2; norm_num
  have hexp_b : 𝒞        (-(357 / 40 : ℝ)) ≤ 135 / 1000000 := by
    have h4 : (93 / 10 : ℝ) ≤ 𝒞        ((357 / 40 : ℝ) / 4) := by
      have h1 := 𝔬                         (by norm_num : (0 : ℝ) ≤ (357 / 40 : ℝ) / 4) 11
      have h2 : (93 / 10 : ℝ) ≤ ∑ i ∈ range 11, ((357 / 40 : ℝ) / 4) ^ i / (i.factorial : ℝ) := by
        norm_num [𝒳                    , 𝓇            ]
      exact h2.trans h1
    have hpow : (93 / 10 : ℝ) ^ 4 ≤ 𝒞        (357 / 40 : ℝ) := by
      calc (93 / 10 : ℝ) ^ 4 ≤ (𝒞        ((357 / 40 : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
        _ = 𝒞        (((4 : ℕ) : ℝ) * ((357 / 40 : ℝ) / 4)) := (𝓮                _ 4).symm
        _ = 𝒞        (357 / 40 : ℝ) := by congr 1; norm_num
    rw [𝕱           , inv_le_comm₀ (𝓂            _) (by norm_num)]
    have hnum : ((135 / 1000000 : ℝ))⁻¹ ≤ (93 / 10 : ℝ) ^ 4 := by norm_num
    exact hnum.trans hpow
  rw [hrew]
  calc (1 / 34 ^ 7 : ℝ) * (t ^ 9 * 𝒞        (-(13 / 20 : ℝ) * t)) * 𝒞        (27 / 2 : ℝ)
      ≤ (1 / 34 ^ 7 : ℝ) * ((69 / 2 : ℝ) ^ 9 * 𝒞        (-(13 / 20 : ℝ) * (69 / 2))) * 𝒞        (27 / 2 : ℝ) := by
        gcongr
    _ = ((69 / 2 / 34) ^ 7 * (69 / 2 : ℝ) ^ 2) * 𝒞        (-(357 / 40 : ℝ)) := hval
    _ ≤ ((69 / 2 / 34) ^ 7 * (69 / 2 : ℝ) ^ 2) * (135 / 1000000) := by gcongr
    _ ≤ 9 / 50 := by norm_num

/-! ### Part 2: Reusable Selberg+Rankin upper bound for `S_p(w)` -/

/-- Master reusable upper bound for `S_p(w)` using `selberg_upper` + `rankin_GSum_lower`. -/
lemma selberg_Ap_upper (sf : ShiftedForms) (c : ℝ) (hc : 0 < c) :
    ∃ C_rk C_err : ℝ, 0 < C_rk ∧ 0 < C_err ∧
      ∀ (X w p R : ℕ), sf.P₀ < w → w ≤ p → p.Prime → 2 ≤ R →
        let err := 𝒞        (7 * EinUb c + C_rk / 𝒜        w - c * 𝒜        R / 𝒜        w)
        err < 1 →
        ((((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter
          (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < w → ¬ q ∣ sf.F m)).card : ℝ) ≤
        ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ w) / (1 - err) +
          C_err * (R : ℝ) ^ 2 * (𝒜        R) ^ 14 := by
  obtain ⟨C_rk, hCrk_p, hCrk⟩ := sum_h_rpow_sub_one_le sf.P₀ sf.hP₀ c hc
  obtain ⟨C_pr, hCpr_p, hCpr⟩ := prod_one_add_seven_div_p_le sf.P₀ sf.hP₀
  refine ⟨C_rk, 7 * C_pr ^ 2, hCrk_p, by positivity, fun X w p R hw hwp hp hR herr => ?_⟩
  set err := 𝒞        (7 * EinUb c + C_rk / 𝒜        w - c * 𝒜        R / 𝒜        w)
  have hpP : sf.P₀ < p := lt_of_lt_of_le hw hwp
  have hsel := selberg_upper sf.hP₀ (by omega : 1 ≤ R)
    ((Icc 1 X).filter (fun m => p ∣ sf.F m)) sf.F ((7 / (p : ℝ)) * (X : ℝ)) 7 (by norm_num)
    (count_dvd_approx_Ap sf X hp hpP hwp)
  have hlw : 0 < 𝒜        (w : ℝ) := 𝒾            (by exact_mod_cast (by have := sf.hP₀; omega : 1 < w))
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hrk := rankin_GSum_lower (P₀ := sf.P₀) (w := w) (R := R) sf.hP₀ (by omega : 1 ≤ R)
    (c / 𝒜        w) (div_pos hc hlw)
  -- Show (R : ℝ)^(-(c/log w)) * exp(∑ h(p)(p^(c/log w) - 1)) <= err
  have hsum_ub := hCrk w hw
  have herr_ge : (R : ℝ) ^ (-(c / 𝒜        w)) *
      𝒞        (∑ q ∈ (Ioo sf.P₀ w).filter 𝒢        , (7 / ((q : ℝ) - 7)) * ((q : ℝ) ^ (c / 𝒜        w) - 1)) ≤ err := by
    rw [𝓳                    hRpos, ← 𝔄           ]
    dsimp [err]
    apply 𝓗.mpr              
    linarith [show 𝒜        (R : ℝ) * -(c / 𝒜        (w : ℝ)) = -(c * 𝒜        (R : ℝ) / 𝒜        (w : ℝ)) by ring]
  have hGV_lb : 1 - err ≤ GSum sf.P₀ w R * V7 sf.P₀ w := by linarith
  have hGpos := GSum_pos (w := w) sf.hP₀ (by omega : 1 ≤ R)
  have hVpos := V7_pos (w := w) sf.hP₀
  have h1merr_pos : 0 < 1 - err := by linarith
  have hmain_ub : ((7 / (p : ℝ)) * (X : ℝ)) / GSum sf.P₀ w R ≤
      ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ w) / (1 - err) := by
    rw [div_le_div_iff₀ hGpos h1merr_pos]
    have hXnn : 0 ≤ (7 / (p : ℝ)) * (X : ℝ) := by positivity
    calc (7 / (p : ℝ)) * (X : ℝ) * (1 - err)
        ≤ (7 / (p : ℝ)) * (X : ℝ) * (GSum sf.P₀ w R * V7 sf.P₀ w) :=
          mul_le_mul_of_nonneg_left hGV_lb hXnn
      _ = (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ w * GSum sf.P₀ w R := by ring
  have herr_sum : (∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv sf.P₀ w d), rho sf.P₀ d) ^ 2 ≤
      C_pr ^ 2 * (R : ℝ) ^ 2 * (𝒜        R) ^ 14 := by
    have h1 := sum_rho_le_mul_prod (P₀ := sf.P₀) (w := w) (R := R) sf.hP₀
    have h2 := hCpr R hR
    have hnn : 0 ≤ ∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv sf.P₀ w d), rho sf.P₀ d :=
      𝕎                 fun d _ => by unfold rho; split_ifs <;> positivity
    have h3 : ∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv sf.P₀ w d), rho sf.P₀ d ≤
        (R : ℝ) * (C_pr * (𝒜        R) ^ 7) := h1.trans (mul_le_mul_of_nonneg_left h2 hRpos.le)
    calc (∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv sf.P₀ w d), rho sf.P₀ d) ^ 2
        ≤ ((R : ℝ) * (C_pr * (𝒜        R) ^ 7)) ^ 2 := pow_le_pow_left₀ hnn h3 2
      _ = C_pr ^ 2 * (R : ℝ) ^ 2 * (𝒜        R) ^ 14 := by ring
  calc ((((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter
          (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < w → ¬ q ∣ sf.F m)).card : ℝ)
      ≤ ((7 / (p : ℝ)) * (X : ℝ)) / GSum sf.P₀ w R +
          7 * (∑ d ∈ (Icc 1 R).filter (fun d => ValidDiv sf.P₀ w d), rho sf.P₀ d) ^ 2 := hsel
    _ ≤ ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ w) / (1 - err) +
          7 * (C_pr ^ 2 * (R : ℝ) ^ 2 * (𝒜        R) ^ 14) := by gcongr
    _ = ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ w) / (1 - err) +
          7 * C_pr ^ 2 * (R : ℝ) ^ 2 * (𝒜        R) ^ 14 := by ring

/-! ### Part 3: Buchstab lower bound `S(z) >= 0.995 * X * V7(z)` at `z = ⌈X^(1/36)⌉₊` -/

set_option maxHeartbeats 800000 in
lemma buchstab_lower_bound (sf : ShiftedForms) :
    ∀ᶠ X : ℕ in atTop,
      let z := ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊
      (995 / 1000 : ℝ) * (X : ℝ) * V7 sf.P₀ z ≤ ((SSet sf X z).card : ℝ) := by
  obtain ⟨C_rk, C_err, hCrk_p, hCerr_p, hAp⟩ := selberg_Ap_upper sf (13 / 10 : ℝ) (by norm_num)
  obtain ⟨cV1, cV2, hcV1p, hcV2p, hV_ord⟩ := (V7_asymptotics sf.P₀ sf.hP₀).1
  obtain ⟨CV_rat, hCVrat_p, hV_rat⟩ := (V7_asymptotics sf.P₀ sf.hP₀).2
  obtain ⟨C_m1, hCm1p, hM1⟩ := sum_log_pow_div_p_le 1 (by norm_num)
  have hEin13 : 7 * EinUb (13 / 10 : ℝ) + 1 / 5 ≤ 27 / 2 := by
    have he13 : 𝒞        (13 / 10 : ℝ) ≤ 3881 / 1000 := by
      have h1 := exp_le_inv_one_sub_div16 (c := 13 / 10) (by norm_num) (by norm_num)
      refine h1.trans ?_
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
    unfold EinUb
    nlinarith [show (0 : ℝ) ≤ (13 / 10 : ℝ) ^ 5 / 600 by positivity]
  have hlogX : 𝓌              (fun X : ℕ => 𝒜        (X : ℝ)) atTop atTop :=
    𝓪.comp                      tendsto_natCast_atTop_atTop
  have hev_z0 : ∀ᶠ X : ℕ in atTop,
      (sf.P₀ : ℝ) + 100 ≤ 𝒜        (X : ℝ) / 20 ∧
      max (C_rk / (1 / 5)) (CV_rat / 𝒜        (3 / 2)) ≤ 𝒜        (𝒜        (X : ℝ) / 40) := by
    have h1 := hlogX.atTop_div_const (by norm_num : (0 : ℝ) < 20) |>.eventually_ge_atTop ((sf.P₀ : ℝ) + 100)
    have h2 := (𝓪.comp                      (hlogX.atTop_div_const (by norm_num : (0 : ℝ) < 40))).eventually_ge_atTop
      (max (C_rk / (1 / 5)) (CV_rat / 𝒜        (3 / 2)))
    exact h1.and h2
  have hev_log_ratio : ∀ᶠ X : ℕ in atTop,
      26 * 𝒜        (𝒜        (X : ℝ)) + 10 ≤ (1 / 1000 : ℝ) * 𝒜        (X : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound (by norm_num : (0 : ℝ) < 1 / 52000)
    have h1 := hlogX.eventually hlo
    filter_upwards [h1, hlogX.eventually_ge_atTop 20000] with X hX hXbig
    have hlX : 0 < 𝒜        (X : ℝ) := by linarith
    have hllX : 0 ≤ 𝒜        (𝒜        (X : ℝ)) := 𝒰               (by linarith)
    change ‖𝒜        (𝒜        (X : ℝ))‖ ≤ (1 / 52000) * ‖(𝒜        (X : ℝ)) ^ (1 : ℝ)‖ at hX
    rw [𝔈            , 𝓺                   hllX, 𝓺                   hlX.le] at hX
    linarith
  have hev_err_pow : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (-(1 / 2 : ℝ)) * (𝒜        (X : ℝ)) ^ 7 ≤ cV1 / (10000 * 36 ^ 7) ∧
      C_err * (𝒜        (X : ℝ)) ^ (-3 : ℝ) ≤ cV1 / (10000 * 36 ^ 7) ∧
      (1 / 100 : ℝ) * 𝒜        (X : ℝ) ≥ C_m1 ∧
      (20000 : ℝ) ≤ 𝒜        (X : ℝ) := by
    have h1 : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1 / 2 : ℝ)) * (𝒜        (X : ℝ)) ^ 7) atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_rpow_atTop (7 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine (hlo.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with X hX
      have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      rw [𝓬             hXp.le, ← div_eq_inv_mul]
      simp
    have h2 : Tendsto (fun X : ℕ => C_err * (𝒜        (X : ℝ)) ^ (-3 : ℝ)) atTop (nhds 0) := by
      have h3 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hlogX
      simpa using h3.const_mul C_err
    exact ((h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cV1 / (10000 * 36 ^ 7)))).and
      (h2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cV1 / (10000 * 36 ^ 7))))).and
      ((hlogX.eventually_ge_atTop (100 * C_m1)).and (hlogX.eventually_ge_atTop 20000)) |>.mono
        fun X ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨a.le, b.le, by linarith, d⟩
  have hev_z_gt : ∀ᶠ X : ℕ in atTop,
      𝒜        (X : ℝ) / 20 + 10 ≤ (X : ℝ) ^ ((1 : ℝ) / 36) ∧
      (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (𝒜        (X : ℝ)) ^ 25 := by
    have h1 := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 36)).bound (by norm_num : (0 : ℝ) < 1 / 40))
    have h2 := ((isLittleO_log_rpow_rpow_atTop (25 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    filter_upwards [h1, h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 36)).comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 100,
      eventually_ge_atTop 100] with X hX1 hX2 hX3 hX100
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlX : 0 < 𝒜        (X : ℝ) := 𝒾            (by exact_mod_cast (by omega : 1 < X))
    dsimp only [𝔷                  ] at hX2 hX3
    change ‖𝒜        (X : ℝ)‖ ≤ (1 / 40) * ‖(X : ℝ) ^ ((1 : ℝ) / 36)‖ at hX1
    rw [𝓺                   hlX.le, 𝓺                   (𝓭                hXp.le _)] at hX1
    have hX2' : (𝒜        (X : ℝ)) ^ (25 : ℕ) / (X : ℝ) ^ ((1 : ℝ) / 4) < 1 / 100 := by
      simpa only [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, 𝓠                ] using hX2
    have hdiv : (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (𝒜        (X : ℝ)) ^ 25 := by
      have hpos1 : 0 < (X : ℝ) ^ ((1 : ℝ) / 4) := 𝒶                    hXp _
      have hpos2 : 0 < (𝒜        (X : ℝ)) ^ 25 := pow_pos hlX 25
      rw [div_lt_iff₀ hpos1] at hX2'
      rw [le_div_iff₀ hpos2]
      linarith only [hX2']
    exact ⟨by linarith only [hX1, hX3], hdiv⟩
  filter_upwards [hev_z0, hev_log_ratio, hev_err_pow, hev_z_gt, eventually_ge_atTop 1000]
    with X ⟨hz0_big, hz0_log⟩ hlog_rat ⟨herr_ie, herr_sel, hCm1_le, hlX_big⟩ ⟨hz_gt_z0, hR_big⟩ hX1000
  intro z
  set z₀ := ⌊𝒜        (X : ℝ) / 20⌋₊
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hlX : 0 < 𝒜        (X : ℝ) := by linarith
  have hz0_ge : sf.P₀ < z₀ := by
    have h1 : (sf.P₀ : ℝ) + 99 ≤ (z₀ : ℝ) := by
      have := 𝓆                    (𝒜        (X : ℝ) / 20)
      linarith
    have : sf.P₀ + 99 ≤ z₀ := by exact_mod_cast h1
    omega
  have hz0_lb : 𝒜        (X : ℝ) / 40 ≤ (z₀ : ℝ) := by
    have := 𝓆                    (𝒜        (X : ℝ) / 20)
    linarith
  have hz0_ub : (z₀ : ℝ) ≤ 𝒜        (X : ℝ) / 20 := 𝓵            (by positivity)
  have hz_ge_r : (X : ℝ) ^ ((1 : ℝ) / 36) ≤ (z : ℝ) := 𝔏           _
  have hz_le_r : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 36) + 1 := (𝔒                   (by positivity)).le
  have hz0_le_z : z₀ ≤ z := by
    have : (z₀ : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  have hlogz_ub : 𝒜        (z : ℝ) ≤ 𝒜        (X : ℝ) / (359 / 10 : ℝ) := by
    have hz_le2 : (z : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 36) := by
      have : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 36) := 𝔚                hX1 (by norm_num)
      linarith
    calc 𝒜        (z : ℝ) ≤ 𝒜        (2 * (X : ℝ) ^ ((1 : ℝ) / 36)) :=
          𝒦               (by exact_mod_cast (by have := sf.hP₀; omega : 0 < z)) hz_le2
      _ = 𝒜        2 + (1 / 36 : ℝ) * 𝒜        (X : ℝ) := by
          rw [𝔖            (by norm_num) (𝒶                    hXp _).ne', 𝓛             hXp]
      _ ≤ 𝒜        (X : ℝ) / (359 / 10 : ℝ) := by
          have hlog2 : 𝒜        2 ≤ 1 :=
            (𝓃                      (by norm_num)).mpr (le_trans (by norm_num) (𝒸                   1))
          linarith only [hlog2, hlX_big]
  have hlogz_lb : 𝒜        (X : ℝ) / 36 ≤ 𝒜        (z : ℝ) := by
    calc 𝒜        (X : ℝ) / 36 = 𝒜        ((X : ℝ) ^ ((1 : ℝ) / 36)) := by rw [𝓛             hXp]; ring
      _ ≤ 𝒜        (z : ℝ) := 𝒦               (𝒶                    hXp _) hz_ge_r
  have hVz_lb : cV1 / (𝒜        (X : ℝ)) ^ 7 ≤ V7 sf.P₀ z := by
    have h1 := (hV_ord z (lt_of_lt_of_le hz0_ge hz0_le_z)).1
    have hlogz_le_X : 𝒜        (z : ℝ) ≤ 𝒜        (X : ℝ) := by linarith only [hlogz_ub, hlX]
    have hlogz_pos : 0 < 𝒜        (z : ℝ) := by linarith only [hlogz_lb, hlX]
    have hpow : (𝒜        (z : ℝ)) ^ 7 ≤ (𝒜        (X : ℝ)) ^ 7 :=
      pow_le_pow_left₀ hlogz_pos.le hlogz_le_X 7
    exact (div_le_div_of_nonneg_left hcV1p.le (pow_pos hlogz_pos 7) hpow).trans h1
  -- Step 1: Exact Buchstab + Exact V7 telescoping + Exact CRT IE at z₀:
  have hbuch := buchstab_card_eq sf (X := X) hz0_ge hz0_le_z
  have htele := V7_telescope hz0_ge hz0_le_z
  have hie := exact_crt_ie sf X z₀
  -- Step 2: Bound 8^z₀ <= (1/10000) * X * V7 sf.P₀ z
  have h8z0_le : (8 : ℝ) ^ z₀ ≤ (1 / 10000 : ℝ) * (X : ℝ) * V7 sf.P₀ z := by
    have h8pow : (8 : ℝ) ^ z₀ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have hlog8 : 𝒜        8 ≤ 3 := by
        have : (8 : ℝ) ≤ 𝒞        3 := by
          have h1 : (2 : ℝ) ≤ 𝒞        1 := le_trans (by norm_num) (𝒸                   1)
          have h3 : (2 : ℝ) ^ 3 ≤ 𝒞        3 := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, 𝓮               ]
            exact pow_le_pow_left₀ (by norm_num) h1 3
          linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
        exact (𝓃                      (by norm_num)).mpr this
      rw [← 𝓠                , 𝓳                    (by norm_num), 𝓳                    hXp]
      apply 𝓗.mpr              
      nlinarith
    have hstep : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / 10000 : ℝ) * (X : ℝ) * (cV1 / (𝒜        (X : ℝ)) ^ 7) := by
      have hmul : (X : ℝ) ^ (-(1 / 2 : ℝ)) * (𝒜        (X : ℝ)) ^ 7 ≤ cV1 / 10000 :=
        herr_ie.trans (div_le_div_of_nonneg_left hcV1p.le (by norm_num) (by norm_num))
      rw [𝓬             hXp.le, inv_mul_eq_div, div_le_iff₀ (𝒶                    hXp _)] at hmul
      have hXeq : (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← 𝓷             hXp]; norm_num
      have hpos7 : 0 < (𝒜        (X : ℝ)) ^ 7 := pow_pos hlX 7
      have : (X : ℝ) ^ ((1 : ℝ) / 2) * (𝒜        (X : ℝ)) ^ 7 ≤ (1 / 10000 : ℝ) * (X : ℝ) * cV1 := by
        calc (X : ℝ) ^ ((1 : ℝ) / 2) * (𝒜        (X : ℝ)) ^ 7
            ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * ((cV1 / 10000) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
          _ = (1 / 10000 : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2)) * cV1 := by ring
          _ = (1 / 10000 : ℝ) * (X : ℝ) * cV1 := by rw [← hXeq]
      rw [mul_div_assoc', le_div_iff₀ hpos7]
      exact this
    exact h8pow.trans (hstep.trans (mul_le_mul_of_nonneg_left hVz_lb (by positivity)))
  -- Step 3: For each prime p ∈ [z₀, z), apply hAp with R_p = ⌊sqrt(X / (p * (log X)^25))⌋₊!
  have hterm_ub : ∀ p ∈ (Ico z₀ z).filter 𝒢        ,
      ((((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter
        (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < p → ¬ q ∣ sf.F m)).card : ℝ) -
      (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ p ≤
        (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z * ((3 / 5 : ℝ) * (𝒜        p / 𝒜        X) ^ 2) +
        C_err * (X : ℝ) / ((p : ℝ) * (𝒜        X) ^ 11) := by
    intro p hp
    have hp_lo := (mem_Ico.mp (mem_filter.mp hp).1).1
    have hp_hi := (mem_Ico.mp (mem_filter.mp hp).1).2
    have hpr := (mem_filter.mp hp).2
    have hpP : sf.P₀ < p := lt_of_lt_of_le hz0_ge hp_lo
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hlogp_ge : 𝒜        (𝒜        (X : ℝ) / 40) ≤ 𝒜        (p : ℝ) :=
      𝒦               (by positivity) (hz0_lb.trans (by exact_mod_cast hp_lo))
    have hlogp_pos : 0 < 𝒜        (p : ℝ) := 𝒾            (by exact_mod_cast hpr.one_lt)
    have hlogp_le_z : 𝒜        (p : ℝ) ≤ 𝒜        (z : ℝ) :=
      𝒦               hp_pos (by exact_mod_cast hp_hi.le)
    set D_p : ℝ := (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 25)
    set R_p : ℕ := ⌊𝒵         D_p⌋₊
    have hp_le_X14 : (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (p : ℝ) ≤ (z : ℝ) := by exact_mod_cast hp_hi.le
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 36) + 1 := hz_le_r
        _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 36) := by
            have : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 36) := 𝔚                hX1 (by norm_num)
            linarith
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
            have hX2 : (2 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 9) := by
              have h2 : 𝒜        2 ≤ (2 / 9 : ℝ) * 𝒜        (X : ℝ) := by
                have hlog2 : 𝒜        2 ≤ 1 :=
                  (𝓃                      (by norm_num)).mpr (le_trans (by norm_num) (𝒸                   1))
                linarith only [hlog2, hlX_big]
              rw [𝓳                    hXp]
              calc (2 : ℝ) = 𝒞        (𝒜        2) := (𝕒            (by norm_num)).symm
                _ ≤ 𝒞        (𝒜        (X : ℝ) * (2 / 9)) := 𝓗.mpr               (by linarith only [h2])
            calc 2 * (X : ℝ) ^ ((1 : ℝ) / 36)
                ≤ (X : ℝ) ^ ((2 : ℝ) / 9) * (X : ℝ) ^ ((1 : ℝ) / 36) :=
                  mul_le_mul_of_nonneg_right hX2 (𝓭                hXp.le _)
              _ = (X : ℝ) ^ ((2 : ℝ) / 9 + 1 / 36) := (𝓷             hXp _ _).symm
              _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by congr 1; norm_num
    have hDp_ge : (100 : ℝ) ≤ D_p := by
      dsimp [D_p]
      calc (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (𝒜        (X : ℝ)) ^ 25 := hR_big
        _ ≤ ((X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4)) / (𝒜        (X : ℝ)) ^ 25 := by
            gcongr
            rw [le_div_iff₀ (𝒶                    hXp _), ← 𝓷             hXp]
            have : (X : ℝ) ^ ((1 : ℝ) / 4 + 1 / 4) ≤ (X : ℝ) ^ (1 : ℝ) :=
              𝓅                                hX1 (by norm_num)
            simpa using this
        _ = (X : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 4) * (𝒜        (X : ℝ)) ^ 25) := by rw [div_div]
        _ ≤ (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 25) := by gcongr
    have hsqrt_ge : (10 : ℝ) ≤ 𝒵         D_p := by
      rw [show (10 : ℝ) = 𝒵         100 by norm_num]
      exact 𝔊                 hDp_ge
    have hRp_ge2 : 2 ≤ R_p := by
      have : (9 : ℝ) ≤ (R_p : ℝ) := by linarith [𝓆                    (𝒵         D_p)]
      have : 9 ≤ R_p := by exact_mod_cast this
      omega
    have hRp_ub : (R_p : ℝ) ≤ 𝒵         D_p := 𝓵            (𝖟                D_p)
    have hRp_lb : 𝒵         D_p / 2 ≤ (R_p : ℝ) := by linarith [𝓆                    (𝒵         D_p)]
    have hRp_le_X : (R_p : ℝ) ≤ (X : ℝ) := by
      have hDp_le : D_p ≤ (X : ℝ) := by
        dsimp [D_p]
        refine div_le_self hXp.le ?_
        have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
        have h2 : (1 : ℝ) ≤ (𝒜        (X : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [hlX_big])
        nlinarith only [h1, h2]
      calc (R_p : ℝ) ≤ 𝒵         D_p := hRp_ub
        _ ≤ 𝒵         (X : ℝ) := 𝔊                 hDp_le
        _ ≤ (X : ℝ) := by rw [𝖙                 hXp.le]; nlinarith only [hX1]
    set t : ℝ := 2 * 𝒜        (R_p : ℝ) / 𝒜        (p : ℝ)
    have h2logRp_lb : (998 / 1000 : ℝ) * 𝒜        (X : ℝ) - 𝒜        (p : ℝ) ≤ 2 * 𝒜        (R_p : ℝ) := by
      have h1 : 𝒜        (𝒵         D_p / 2) ≤ 𝒜        (R_p : ℝ) :=
        𝒦               (by positivity) hRp_lb
      rw [𝓣            (𝕧.mpr             (by linarith only [hDp_ge])).ne' (by norm_num),
          𝕩             (by linarith only [hDp_ge])] at h1
      have hlogDp : 𝒜        D_p = 𝒜        (X : ℝ) - 𝒜        (p : ℝ) - 25 * 𝒜        (𝒜        (X : ℝ)) := by
        dsimp [D_p]
        rw [𝓣            hXp.ne' (by positivity), 𝔖            hp_pos.ne' (pow_pos hlX 25).ne', 𝔤           ]
        ring
      have hlog2 : 𝒜        2 ≤ 1 :=
        (𝓃                      (by norm_num)).mpr (le_trans (by norm_num) (𝒸                   1))
      have hll_nn : 0 ≤ 𝒜        (𝒜        (X : ℝ)) := 𝒰               (by linarith only [hlX_big])
      linarith only [h1, hlog_rat, hlogDp, hlog2, hll_nn]
    have ht_ge : (69 / 2 : ℝ) ≤ t := by
      dsimp [t]
      rw [le_div_iff₀ hlogp_pos]
      have h1 : 𝒜        (p : ℝ) ≤ 𝒜        (X : ℝ) / (359 / 10 : ℝ) := hlogp_le_z.trans hlogz_ub
      linarith only [h2logRp_lb, h1, hlX]
    set err := 𝒞        (7 * EinUb (13 / 10) + C_rk / 𝒜        (p : ℝ) - (13 / 10) * 𝒜        (R_p : ℝ) / 𝒜        (p : ℝ))
    have hCrk_small : C_rk / 𝒜        (p : ℝ) ≤ 1 / 5 := by
      rw [div_le_iff₀ hlogp_pos]
      have h1 : C_rk / (1 / 5 : ℝ) ≤ 𝒜        (p : ℝ) := (le_max_left _ _).trans (hz0_log.trans hlogp_ge)
      linarith only [h1]
    have herr_ub : err ≤ 𝒞        ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t) := by
      dsimp [err, t]
      apply 𝓗.mpr              
      have hrew : (13 / 10 : ℝ) * 𝒜        (R_p : ℝ) / 𝒜        (p : ℝ) =
          (13 / 20 : ℝ) * (2 * 𝒜        (R_p : ℝ) / 𝒜        (p : ℝ)) := by ring
      linarith only [hEin13, hCrk_small, hrew]
    have herr_lt_half : err ≤ 1 / 2 := by
      have hk := buchstab_kernel_bound ht_ge
      have h1 : (1 : ℝ) ≤ (t / 34) ^ 7 * t ^ 2 := by
        have h34 : (69 / 2 / 34 : ℝ) ^ 7 * (69 / 2 : ℝ) ^ 2 ≥ 1000 := by norm_num
        have hmono1 : (69 / 2 / 34 : ℝ) ^ 7 ≤ (t / 34) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith only [ht_ge]) 7
        have hmono2 : (69 / 2 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht_ge 2
        nlinarith only [h34, mul_le_mul hmono1 hmono2 (by norm_num) (by positivity)]
      have hexp_le : 𝒞        ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t) ≤ 9 / 50 := by
        nlinarith only [hk, h1, 𝓂            ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t)]
      linarith only [herr_ub, hexp_le]
    have hsel_p := hAp X p p R_p hpP le_rfl hpr hRp_ge2 (by linarith only [herr_lt_half])
    have hVrat_p : V7 sf.P₀ p / V7 sf.P₀ z ≤ (3 / 2 : ℝ) * (t / 34) ^ 7 := by
      have hr := hV_rat p z hpP hp_hi.le
      have hexp_15 : 𝒞        (CV_rat / 𝒜        (p : ℝ)) ≤ 3 / 2 := by
        have h1 : CV_rat / 𝒜        (3 / 2 : ℝ) ≤ 𝒜        (p : ℝ) :=
          (le_max_right _ _).trans (hz0_log.trans hlogp_ge)
        have h2 : CV_rat / 𝒜        (p : ℝ) ≤ 𝒜        (3 / 2 : ℝ) := by
          rw [div_le_iff₀ hlogp_pos]
          have hlog15 : 0 < 𝒜        (3 / 2 : ℝ) := 𝒾            (by norm_num)
          have := mul_le_mul_of_nonneg_left h1 hlog15.le
          rwa [mul_div_cancel₀ _ hlog15.ne'] at this
        calc 𝒞        (CV_rat / 𝒜        (p : ℝ))
            ≤ 𝒞        (𝒜        (3 / 2 : ℝ)) := 𝓗.mpr               h2
          _ = 3 / 2 := 𝕒            (by norm_num)
      have hlogz_div : 𝒜        (z : ℝ) / 𝒜        (p : ℝ) ≤ t / 34 := by
        dsimp [t]
        rw [div_div, div_le_div_iff₀ hlogp_pos (by positivity)]
        have h1 : 𝒜        (p : ℝ) ≤ 𝒜        (X : ℝ) / (359 / 10 : ℝ) := hlogp_le_z.trans hlogz_ub
        have h3 : 34 * 𝒜        (z : ℝ) ≤ 2 * 𝒜        (R_p : ℝ) := by linarith only [hlogz_ub, h1, h2logRp_lb, hlX]
        have h4 := mul_le_mul_of_nonneg_right h3 hlogp_pos.le
        linarith only [h4]
      calc V7 sf.P₀ p / V7 sf.P₀ z
          ≤ 𝒞        (CV_rat / 𝒜        (p : ℝ)) * (𝒜        (z : ℝ) / 𝒜        (p : ℝ)) ^ 7 := hr
        _ ≤ (3 / 2 : ℝ) * (t / 34) ^ 7 :=
            mul_le_mul hexp_15 (pow_le_pow_left₀ (by positivity) hlogz_div 7) (by positivity) (by norm_num)
    have hVpos_z := V7_pos (w := z) sf.hP₀
    have hexcess :
        ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ p) / (1 - err) - (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ p ≤
          (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z * ((3 / 5 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2) := by
      have h1 : ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ p) / (1 - err) - (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ p =
          (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z * ((V7 sf.P₀ p / V7 sf.P₀ z) * (err / (1 - err))) := by
        have h1m : 1 - err ≠ 0 := by linarith only [herr_lt_half]
        have hVz0 := hVpos_z.ne'
        field_simp; ring
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have herr_frac : err / (1 - err) ≤ 2 * 𝒞        ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t) := by
        rw [div_le_iff₀ (by linarith only [herr_lt_half])]
        nlinarith only [herr_ub, herr_lt_half, 𝓂            ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t)]
      have ht_inv_ub : (1 / t) ^ 2 ≤ (107 / 100 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2 := by
        have h2logRp_ge : (97 / 100 : ℝ) * 𝒜        (X : ℝ) ≤ 2 * 𝒜        (R_p : ℝ) := by
          have : 𝒜        (p : ℝ) ≤ 𝒜        (X : ℝ) / (359 / 10 : ℝ) := hlogp_le_z.trans hlogz_ub
          linarith only [h2logRp_lb, this, hlX]
        have ht_ge_ratio : (97 / 100 : ℝ) * (𝒜        (X : ℝ) / 𝒜        (p : ℝ)) ≤ t := by
          dsimp [t]
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hlogp_pos]
          exact h2logRp_ge
        have hle1 : 1 / t ≤ (100 / 97 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) := by
          have hpos_rhs : 0 < (97 / 100 : ℝ) * (𝒜        (X : ℝ) / 𝒜        (p : ℝ)) := by positivity
          have hinv := one_div_le_one_div_of_le hpos_rhs ht_ge_ratio
          calc 1 / t ≤ 1 / ((97 / 100 : ℝ) * (𝒜        (X : ℝ) / 𝒜        (p : ℝ))) := hinv
            _ = (100 / 97 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) := by
                have hlX0 := hlX.ne'
                have hlp0 := hlogp_pos.ne'
                field_simp
        have hsq : (1 / t) ^ 2 ≤ ((100 / 97 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle1 2
        calc (1 / t) ^ 2 ≤ (100 / 97 : ℝ) ^ 2 * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2 := by
              simpa [mul_pow] using hsq
          _ ≤ (107 / 100 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2 := by
              nlinarith only [sq_nonneg (𝒜        (p : ℝ) / 𝒜        (X : ℝ))]
      have hk := buchstab_kernel_bound ht_ge
      calc (V7 sf.P₀ p / V7 sf.P₀ z) * (err / (1 - err))
          ≤ ((3 / 2 : ℝ) * (t / 34) ^ 7) * (2 * 𝒞        ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t)) :=
            mul_le_mul hVrat_p herr_frac (div_nonneg (𝓂            _).le (by linarith only [herr_lt_half])) (by positivity)
        _ = 3 * ((t / 34) ^ 7 * t ^ 2 * 𝒞        ((27 / 2 : ℝ) - (13 / 20 : ℝ) * t)) * (1 / t) ^ 2 := by
            have ht0 : t ≠ 0 := by linarith only [ht_ge]
            field_simp
        _ ≤ 3 * (9 / 50 : ℝ) * (1 / t) ^ 2 := by
            nlinarith only [hk, sq_nonneg (1 / t)]
        _ = (27 / 50 : ℝ) * (1 / t) ^ 2 := by norm_num
        _ ≤ (27 / 50 : ℝ) * ((107 / 100 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2) := by
            nlinarith only [ht_inv_ub]
        _ ≤ (3 / 5 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2 := by
            nlinarith only [sq_nonneg (𝒜        (p : ℝ) / 𝒜        (X : ℝ))]
    have herr_Rp : C_err * (R_p : ℝ) ^ 2 * (𝒜        (R_p : ℝ)) ^ 14 ≤
        C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) := by
      have hRp2 : (R_p : ℝ) ^ 2 ≤ D_p := by
        calc (R_p : ℝ) ^ 2 ≤ (𝒵         D_p) ^ 2 := pow_le_pow_left₀ (𝓁               _) hRp_ub 2
          _ = D_p := 𝕯            (by linarith only [hDp_ge])
      have hlogRp_le : 𝒜        (R_p : ℝ) ≤ 𝒜        (X : ℝ) :=
        𝒦               (by exact_mod_cast (by omega : 0 < R_p)) hRp_le_X
      calc C_err * (R_p : ℝ) ^ 2 * (𝒜        (R_p : ℝ)) ^ 14
          ≤ C_err * D_p * (𝒜        (X : ℝ)) ^ 14 := by
            have h1 : (𝒜        (R_p : ℝ)) ^ 14 ≤ (𝒜        (X : ℝ)) ^ 14 :=
              pow_le_pow_left₀ (𝒰               (by exact_mod_cast (by omega : 1 ≤ R_p))) hlogRp_le 14
            have h2 := mul_le_mul hRp2 h1 (by positivity) (by linarith only [hDp_ge])
            have := mul_le_mul_of_nonneg_left h2 hCerr_p.le
            linarith only [this]
        _ = C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) := by
            dsimp [D_p]; have := hlX.ne'; have := hp_pos.ne'; field_simp
    linarith only [hsel_p, hexcess, herr_Rp]
  have hsum_excess := 𝒲                 hterm_ub
  rw [𝒿                     , 𝔀                     ] at hsum_excess
  have hz2 : 2 ≤ z := by have := sf.hP₀; omega
  have hM1_z : ∑ p ∈ (Ioo 0 z).filter 𝒢        , 𝒜        (p : ℝ) / (p : ℝ) ≤ 𝒜        (z : ℝ) + C_m1 := by
    have h := hM1 z hz2
    simpa only [pow_one, 𝓫           , div_one, 𝕚           , pow_zero, mul_one] using h
  have hsub_z : (Ico z₀ z).filter 𝒢         ⊆ (Ioo 0 z).filter 𝒢         := by
    intro p hp; simp only [mem_filter, mem_Ico, mem_Ioo] at hp ⊢
    exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
  have hsum_logp_div : ∑ p ∈ (Ico z₀ z).filter 𝒢        , 𝒜        (p : ℝ) / (p : ℝ) ≤
      𝒜        (z : ℝ) + C_m1 := by
    refine le_trans (𝒯                                     hsub_z ?_) hM1_z
    intro p hp _
    have hpr := (mem_filter.mp hp).2
    exact div_nonneg (𝒰               (by exact_mod_cast hpr.one_lt.le)) (𝓁               p)
  have hsum_term1 :
      ∑ p ∈ (Ico z₀ z).filter 𝒢        ,
        (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z * ((3 / 5 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2) ≤
      (45 / 10000 : ℝ) * (X : ℝ) * V7 sf.P₀ z := by
    have hVpos_z := V7_pos (w := z) sf.hP₀
    have hlogz_pos : 0 < 𝒜        (z : ℝ) := by linarith only [hlogz_lb, hlX]
    have h1 :
        ∑ p ∈ (Ico z₀ z).filter 𝒢        ,
          (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z * ((3 / 5 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2) ≤
        ∑ p ∈ (Ico z₀ z).filter 𝒢        ,
          (((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z * 𝒜        (z : ℝ)) / (𝒜        (X : ℝ)) ^ 2) *
            (𝒜        (p : ℝ) / (p : ℝ)) := by
      refine 𝒲                 fun p hp => ?_
      have hp_hi := (mem_Ico.mp (mem_filter.mp hp).1).2
      have hpr := (mem_filter.mp hp).2
      have hlp_nn : 0 ≤ 𝒜        (p : ℝ) := 𝒰               (by exact_mod_cast hpr.one_lt.le)
      have hlp_le : 𝒜        (p : ℝ) ≤ 𝒜        (z : ℝ) :=
        𝒦               (by exact_mod_cast hpr.pos) (by exact_mod_cast hp_hi.le)
      have hsq_le : (𝒜        (p : ℝ)) ^ 2 ≤ 𝒜        (z : ℝ) * 𝒜        (p : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlp_le hlp_nn
      have heq1 : (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z * ((3 / 5 : ℝ) * (𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ^ 2) =
          ((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 2)) * (𝒜        (p : ℝ)) ^ 2 := by
        ring
      have heq2 : (((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z * 𝒜        (z : ℝ)) / (𝒜        (X : ℝ)) ^ 2) *
            (𝒜        (p : ℝ) / (p : ℝ)) =
          ((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 2)) * (𝒜        (z : ℝ) * 𝒜        (p : ℝ)) := by
        ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    rw [← 𝒪             ] at h1
    have hcoeff_nn : 0 ≤ ((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z * 𝒜        (z : ℝ)) / (𝒜        (X : ℝ)) ^ 2 := by
      positivity
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hsum_logp_div hcoeff_nn)
    have hprod_le : 𝒜        (z : ℝ) * (𝒜        (z : ℝ) + C_m1) ≤
        ((45 / 10000 : ℝ) / (21 / 5 : ℝ)) * (𝒜        (X : ℝ)) ^ 2 := by
      have h1' : 𝒜        (z : ℝ) ≤ (10 / 359 : ℝ) * 𝒜        (X : ℝ) := by linarith only [hlogz_ub]
      have h2' : 𝒜        (z : ℝ) + C_m1 ≤ (10 / 359 + 1 / 100 : ℝ) * 𝒜        (X : ℝ) := by
        linarith only [h1', hCm1_le]
      have hmul := mul_le_mul h1' h2' (by linarith only [hlogz_pos, hCm1p]) (by positivity)
      have hconst : (10 / 359 : ℝ) * (10 / 359 + 1 / 100) ≤ (45 / 10000 : ℝ) / (21 / 5 : ℝ) := by norm_num
      calc 𝒜        (z : ℝ) * (𝒜        (z : ℝ) + C_m1)
          ≤ ((10 / 359 : ℝ) * 𝒜        (X : ℝ)) * ((10 / 359 + 1 / 100 : ℝ) * 𝒜        (X : ℝ)) := hmul
        _ = ((10 / 359 : ℝ) * (10 / 359 + 1 / 100)) * (𝒜        (X : ℝ)) ^ 2 := by ring
        _ ≤ ((45 / 10000 : ℝ) / (21 / 5 : ℝ)) * (𝒜        (X : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
    have h3 : (((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z * 𝒜        (z : ℝ)) / (𝒜        (X : ℝ)) ^ 2) *
          (𝒜        (z : ℝ) + C_m1) ≤ (45 / 10000 : ℝ) * (X : ℝ) * V7 sf.P₀ z := by
      have hlX2 : 0 < (𝒜        (X : ℝ)) ^ 2 := sq_pos_of_pos hlX
      rw [show (((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z * 𝒜        (z : ℝ)) / (𝒜        (X : ℝ)) ^ 2) *
            (𝒜        (z : ℝ) + C_m1) =
          ((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z / (𝒜        (X : ℝ)) ^ 2) *
            (𝒜        (z : ℝ) * (𝒜        (z : ℝ) + C_m1)) by ring]
      calc ((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z / (𝒜        (X : ℝ)) ^ 2) *
              (𝒜        (z : ℝ) * (𝒜        (z : ℝ) + C_m1))
          ≤ ((21 / 5 : ℝ) * (X : ℝ) * V7 sf.P₀ z / (𝒜        (X : ℝ)) ^ 2) *
              (((45 / 10000 : ℝ) / (21 / 5 : ℝ)) * (𝒜        (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (45 / 10000 : ℝ) * (X : ℝ) * V7 sf.P₀ z := by
            have := hlX2.ne'; field_simp
    exact h2.trans h3
  have hsum_term2 :
      ∑ p ∈ (Ico z₀ z).filter 𝒢        , C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) ≤
      (1 / 10000 : ℝ) * (X : ℝ) * V7 sf.P₀ z := by
    have hsum_inv_p : ∑ p ∈ (Ico z₀ z).filter 𝒢        , (1 : ℝ) / (p : ℝ) ≤ 𝒜        (X : ℝ) := by
      have hle1 : ∑ p ∈ (Ico z₀ z).filter 𝒢        , (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ (Ico z₀ z).filter 𝒢        , 𝒜        (p : ℝ) / (p : ℝ) := by
        refine 𝒲                 fun p hp => ?_
        have hp_lo := (mem_Ico.mp (mem_filter.mp hp).1).1
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have := sf.hP₀
          exact_mod_cast (by omega : 3 ≤ p)
        have h1_le_logp : (1 : ℝ) ≤ 𝒜        (p : ℝ) := by
          rw [𝔳                      (by linarith only [hp3])]
          exact le_trans (by linarith [𝔧                 ]) hp3
        exact div_le_div_of_nonneg_right h1_le_logp (by linarith only [hp3])
      linarith only [hle1, hsum_logp_div, hlogz_ub, hCm1_le, hlX]
    have hrew : ∑ p ∈ (Ico z₀ z).filter 𝒢        , C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) =
        (C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 11) * ∑ p ∈ (Ico z₀ z).filter 𝒢        , (1 : ℝ) / (p : ℝ) := by
      rw [𝒪             ]; refine 𝒥                rfl fun p _ => by ring
    rw [hrew]
    have hstep1 : (C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 11) *
          (∑ p ∈ (Ico z₀ z).filter 𝒢        , (1 : ℝ) / (p : ℝ)) ≤
        C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 10 := by
      calc (C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 11) *
              (∑ p ∈ (Ico z₀ z).filter 𝒢        , (1 : ℝ) / (p : ℝ))
          ≤ (C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 11) * 𝒜        (X : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_inv_p (by positivity)
        _ = C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 10 := by
            have := hlX.ne'; field_simp
    have hstep2 : C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 10 ≤
        (1 / 10000 : ℝ) * (X : ℝ) * (cV1 / (𝒜        (X : ℝ)) ^ 7) := by
      have herr_sel' : C_err * (𝒜        (X : ℝ)) ^ (-3 : ℝ) ≤ cV1 / 10000 :=
        herr_sel.trans (div_le_div_of_nonneg_left hcV1p.le (by norm_num) (by norm_num))
      have hpow_neg3 : (𝒜        (X : ℝ)) ^ (-3 : ℝ) = ((𝒜        (X : ℝ)) ^ 3)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, 𝓬             hlX.le, 𝓠                ]
      rw [hpow_neg3] at herr_sel'
      have heq_lhs : C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 10 =
          (C_err * ((𝒜        (X : ℝ)) ^ 3)⁻¹) * ((X : ℝ) / (𝒜        (X : ℝ)) ^ 7) := by
        have := hlX.ne'; field_simp
      rw [heq_lhs]
      calc (C_err * ((𝒜        (X : ℝ)) ^ 3)⁻¹) * ((X : ℝ) / (𝒜        (X : ℝ)) ^ 7)
          ≤ (cV1 / 10000) * ((X : ℝ) / (𝒜        (X : ℝ)) ^ 7) :=
            mul_le_mul_of_nonneg_right herr_sel' (by positivity)
        _ = (1 / 10000 : ℝ) * (X : ℝ) * (cV1 / (𝒜        (X : ℝ)) ^ 7) := by ring
    exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hVz_lb (by positivity)))
  have htele_mul :
      (X : ℝ) * V7 sf.P₀ z₀ - ∑ p ∈ (Ico z₀ z).filter 𝒢        , (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ p =
      (X : ℝ) * V7 sf.P₀ z := by
    have h1 : ∑ p ∈ (Ico z₀ z).filter 𝒢        , (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ p =
        (X : ℝ) * ∑ p ∈ (Ico z₀ z).filter 𝒢        , (7 / (p : ℝ)) * V7 sf.P₀ p := by
      rw [𝒪             ]; refine 𝒥                rfl fun p _ => by ring
    rw [h1, ← mul_sub, htele]
  have hVpos_z := V7_pos (w := z) sf.hP₀
  linarith only [hbuch, hie, htele_mul, hsum_excess, hsum_term1, hsum_term2, h8z0_le, mul_pos hXp hVpos_z]

/-! ### Part 4: Reusable Richert bin upper bound + 8 verified rational bins -/

set_option maxHeartbeats 800000 in
lemma richert_bin_bound (sf : ShiftedForms)
    {t₀ t₁ c gap_r err_r F_r L_r : ℝ}
    (ht₀ : 1 / 36 ≤ t₀) (ht01 : t₀ < t₁) (ht₁ : t₁ ≤ 20 / 37)
    (hc : 0 < c) (hc16 : c < 16)
    (hgap : 0 < gap_r)
    (hEin_gap : 7 * (c + c ^ 2 / 4 + c ^ 3 / 18 + c ^ 4 / 96 + ((1 - c / 16) ^ 16)⁻¹ * c ^ 5 / 600) +
        1 / 50 - (c / 2) * (36 * (1 - t₁) - 1 / 20) ≤ -gap_r)
    (herr_pos : 0 < err_r) (herr_lt1 : err_r < 1)
    (herr_cert : 1 / err_r ≤ ∑ i ∈ range 13, gap_r ^ i / (i.factorial : ℝ))
    (hF : (1 - err_r)⁻¹ ≤ F_r)
    (hL_nn : 0 ≤ L_r)
    (hL_cert : t₁ / t₀ ≤ ∑ i ∈ range 11, L_r ^ i / (i.factorial : ℝ)) :
    ∀ᶠ X : ℕ in atTop,
      let z := ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        ,
        (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) *
          (((SSet sf X z).filter (fun m => p ∣ sf.F m)).card : ℝ) ≤
      (7 * F_r * (L_r - (37 / 20 : ℝ) * (t₁ - t₀)) + 1 / 1000) * (X : ℝ) * V7 sf.P₀ z := by
  obtain ⟨C_rk, C_err, hCrk_p, hCerr_p, hAp⟩ := selberg_Ap_upper sf c hc
  obtain ⟨C_bin, hCbin_p, hBin⟩ := sum_richert_bin_le (by linarith : (0 : ℝ) < t₀) ht01 (by linarith : t₁ < 1) (by norm_num : (0 : ℝ) < 37 / 20)
  obtain ⟨cV1, _, hcV1p, _, hV_ord⟩ := (V7_asymptotics sf.P₀ sf.hP₀).1
  obtain ⟨C_m1, hCm1p, hM1⟩ := sum_log_pow_div_p_le 1 (by norm_num)
  have hF_pos : 0 < F_r := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hF
  have hEin_c : 7 * EinUb c + 1 / 50 - (c / 2) * (36 * (1 - t₁) - 1 / 20) ≤ -gap_r := by
    have hexp_c := exp_le_inv_one_sub_div16 hc.le hc16
    unfold EinUb
    have hc5 : 0 ≤ c ^ 5 / 600 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hexp_c hc5]
  have hexp_gap : 𝒞        (-gap_r) ≤ err_r := exp_neg_le_of_taylor12 hgap.le herr_pos herr_cert
  have hlog_ratio : 𝒜        (t₁ / t₀) ≤ L_r := log_le_of_taylor10 (div_pos (by linarith) (by linarith)) hL_nn hL_cert
  have hlogX : 𝓌              (fun X : ℕ => 𝒜        (X : ℝ)) atTop atTop :=
    𝓪.comp                      tendsto_natCast_atTop_atTop
  have hev_log_rat : ∀ᶠ X : ℕ in atTop,
      26 * 𝒜        (𝒜        (X : ℝ)) + 50 ≤ (1 / 1000 : ℝ) * 𝒜        (X : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound (by norm_num : (0 : ℝ) < 1 / 52000)
    filter_upwards [hlogX.eventually hlo, hlogX.eventually_ge_atTop 100000] with X hX hXbig
    have hlX : 0 < 𝒜        (X : ℝ) := by linarith
    have hllX : 0 ≤ 𝒜        (𝒜        (X : ℝ)) := 𝒰               (by linarith)
    change ‖𝒜        (𝒜        (X : ℝ))‖ ≤ (1 / 52000) * ‖(𝒜        (X : ℝ)) ^ (1 : ℝ)‖ at hX
    rw [𝔈            , 𝓺                   hllX, 𝓺                   hlX.le] at hX
    linarith
  have hev_big : ∀ᶠ X : ℕ in atTop,
      (sf.P₀ : ℝ) + 10 ≤ (X : ℝ) ^ ((1 : ℝ) / 36) ∧
      (100 : ℝ) ≤ (X : ℝ) ^ (1 - t₁) / (𝒜        (X : ℝ)) ^ 25 ∧
      C_rk / (1 / 50 : ℝ) ≤ (1 / 36 : ℝ) * 𝒜        (X : ℝ) ∧
      F_r * C_bin / 𝒜        (X : ℝ) ≤ 1 / 2000 ∧
      2 * C_err * (𝒜        (X : ℝ)) ^ (-3 : ℝ) ≤ cV1 / 2000 ∧
      C_m1 ≤ 𝒜        (X : ℝ) ∧
      (10000 : ℝ) ≤ 𝒜        (X : ℝ) := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 36)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((sf.P₀ : ℝ) + 10)
    have h2 : ∀ᶠ X : ℕ in atTop, (100 : ℝ) ≤ (X : ℝ) ^ (1 - t₁) / (𝒜        (X : ℝ)) ^ 25 := by
      have hlo := ((isLittleO_log_rpow_rpow_atTop (25 : ℝ) (by linarith : (0 : ℝ) < 1 - t₁)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      filter_upwards [hlo.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)), eventually_ge_atTop 100] with X hX hX100
      have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlX : 0 < 𝒜        (X : ℝ) := 𝒾            (by exact_mod_cast (by omega : 1 < X))
      have hX' : (𝒜        (X : ℝ)) ^ (25 : ℕ) / (X : ℝ) ^ (1 - t₁) < 1 / 100 := by
        dsimp only [𝔷                  ] at hX
        simpa only [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, 𝓠                ] using hX
      have hpos1 : 0 < (X : ℝ) ^ (1 - t₁) := 𝒶                    hXp _
      have hpos2 : 0 < (𝒜        (X : ℝ)) ^ 25 := pow_pos hlX 25
      rw [div_lt_iff₀ hpos1] at hX'
      rw [le_div_iff₀ hpos2]
      linarith
    have h3 := hlogX.eventually_ge_atTop (36 * (C_rk / (1 / 50)))
    have h4 := hlogX.eventually_ge_atTop (2000 * F_r * C_bin)
    have h5 : ∀ᶠ X : ℕ in atTop, 2 * C_err * (𝒜        (X : ℝ)) ^ (-3 : ℝ) ≤ cV1 / 2000 := by
      have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hlogX).const_mul (2 * C_err)
      have ht' : Tendsto (fun X : ℕ => 2 * C_err * (𝒜        (X : ℝ)) ^ (-3 : ℝ)) atTop (nhds 0) := by
        simpa using ht
      exact (ht'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cV1 / 2000))).mono fun _ h => h.le
    have h6 := hlogX.eventually_ge_atTop C_m1
    have h7 := hlogX.eventually_ge_atTop 10000
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with X a b c' d e f g
    refine ⟨a, b, by linarith, ?_, e, f, g⟩
    rw [div_le_iff₀ (by linarith)]
    linarith
  filter_upwards [hBin, hev_log_rat, hev_big, eventually_ge_atTop 1000] with X hBinX hlog_rat ⟨hz_gtP, hDp_big, hCrk_big, hCbin_sm, hCerr_sm, hCm1_le, hlX_big⟩ hX1000
  intro z
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hlX : 0 < 𝒜        (X : ℝ) := by linarith
  have hzP : sf.P₀ < z := by
    have : (sf.P₀ : ℝ) + 10 ≤ (z : ℝ) := hz_gtP.trans (𝔏           _)
    have : sf.P₀ + 10 ≤ z := by exact_mod_cast this
    omega
  have hz_ge_r : (X : ℝ) ^ ((1 : ℝ) / 36) ≤ (z : ℝ) := 𝔏           _
  have hz_le_r : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 36) + 1 := (𝔒                   (by positivity)).le
  have hlogz_lb : (1 / 36 : ℝ) * 𝒜        (X : ℝ) ≤ 𝒜        (z : ℝ) := by
    calc (1 / 36 : ℝ) * 𝒜        (X : ℝ) = 𝒜        ((X : ℝ) ^ ((1 : ℝ) / 36)) := by rw [𝓛             hXp]
      _ ≤ 𝒜        (z : ℝ) := 𝒦               (𝒶                    hXp _) hz_ge_r
  have hlogz_ub : 𝒜        (z : ℝ) ≤ (1 / 36 : ℝ) * 𝒜        (X : ℝ) + 1 := by
    have hz_le2 : (z : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 36) := by
      have : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 36) := 𝔚                hX1.le (by norm_num)
      linarith
    have hlog2 : 𝒜        2 ≤ 1 :=
      (𝓃                      (by norm_num)).mpr (le_trans (by norm_num) (𝒸                   1))
    calc 𝒜        (z : ℝ) ≤ 𝒜        (2 * (X : ℝ) ^ ((1 : ℝ) / 36)) :=
          𝒦               (by exact_mod_cast (by have := sf.hP₀; omega : 0 < z)) hz_le2
      _ = 𝒜        2 + (1 / 36 : ℝ) * 𝒜        (X : ℝ) := by
          rw [𝔖            (by norm_num) (𝒶                    hXp _).ne', 𝓛             hXp]
      _ ≤ (1 / 36 : ℝ) * 𝒜        (X : ℝ) + 1 := by linarith
  have hlogz_pos : 0 < 𝒜        (z : ℝ) := by linarith
  have hVpos_z := V7_pos (w := z) sf.hP₀
  have hVz_lb : cV1 / (𝒜        (X : ℝ)) ^ 7 ≤ V7 sf.P₀ z := by
    have h1 := (hV_ord z hzP).1
    have hlogz_le_X : 𝒜        (z : ℝ) ≤ 𝒜        (X : ℝ) := by linarith only [hlogz_ub, hlX_big]
    have hpow : (𝒜        (z : ℝ)) ^ 7 ≤ (𝒜        (X : ℝ)) ^ 7 :=
      pow_le_pow_left₀ hlogz_pos.le hlogz_le_X 7
    exact (div_le_div_of_nonneg_left hcV1p.le (pow_pos hlogz_pos 7) hpow).trans h1
  -- For every prime p ∈ [⌈X^t₀⌉₊, ⌈X^t₁⌉₊), bound S_p(z) using hAp!
  have hSp_ub : ∀ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        ,
      (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) *
        (((SSet sf X z).filter (fun m => p ∣ sf.F m)).card : ℝ) ≤
      F_r * (X : ℝ) * V7 sf.P₀ z * ((1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) * (7 / (p : ℝ))) +
      C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) := by
    intro p hp
    have hp_lo := (mem_Ico.mp (mem_filter.mp hp).1).1
    have hp_hi := (mem_Ico.mp (mem_filter.mp hp).1).2
    have hpr := (mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hz_le_p : z ≤ p := by
      have h1 : ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊ ≤ ⌈(X : ℝ) ^ t₀⌉₊ :=
        𝔯             (𝓅                                hX1.le ht₀)
      exact h1.trans hp_lo
    have hp_lt_Xt1 : (p : ℝ) < (X : ℝ) ^ t₁ := 𝖃.mp           hp_hi
    have hlogp_lt : 𝒜        (p : ℝ) < t₁ * 𝒜        (X : ℝ) := by
      calc 𝒜        (p : ℝ) < 𝒜        ((X : ℝ) ^ t₁) := 𝔴               hp_pos hp_lt_Xt1
        _ = t₁ * 𝒜        (X : ℝ) := 𝓛             hXp t₁
    have hwt_nn : 0 ≤ 1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ) := by
      have h1 : (37 / 20 : ℝ) * 𝒜        (p : ℝ) ≤ (37 / 20 : ℝ) * (t₁ * 𝒜        (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogp_lt.le (by norm_num)
      have h2 : (37 / 20 : ℝ) * t₁ ≤ 1 := by linarith
      have h3 : (37 / 20 : ℝ) * 𝒜        (p : ℝ) ≤ 𝒜        (X : ℝ) := by nlinarith
      have h4 : (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ) ≤ 1 :=
        (div_le_one hlX).mpr h3
      linarith
    have hwt_le1 : 1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ) ≤ 1 := by
      have hlp_nn : 0 ≤ 𝒜        (p : ℝ) := 𝒰               (by exact_mod_cast hpr.one_lt.le)
      have : 0 ≤ (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ) := by positivity
      linarith
    set D_p : ℝ := (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 25)
    set R_p : ℕ := ⌊𝒵         D_p⌋₊
    have hDp_ge : (100 : ℝ) ≤ D_p := by
      dsimp [D_p]
      calc (100 : ℝ) ≤ (X : ℝ) ^ (1 - t₁) / (𝒜        (X : ℝ)) ^ 25 := hDp_big
        _ = (X : ℝ) / ((X : ℝ) ^ t₁ * (𝒜        (X : ℝ)) ^ 25) := by
            rw [𝕨             hXp, 𝔈            , div_div]
        _ ≤ (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 25) := by gcongr
    have hsqrt_ge : (10 : ℝ) ≤ 𝒵         D_p := by
      rw [show (10 : ℝ) = 𝒵         100 by norm_num]
      exact 𝔊                 hDp_ge
    have hRp_ge2 : 2 ≤ R_p := by
      have : (9 : ℝ) ≤ (R_p : ℝ) := by linarith [𝓆                    (𝒵         D_p)]
      have : 9 ≤ R_p := by exact_mod_cast this
      omega
    have hRp_ub : (R_p : ℝ) ≤ 𝒵         D_p := 𝓵            (𝖟                D_p)
    have hRp_lb : 𝒵         D_p / 2 ≤ (R_p : ℝ) := by linarith [𝓆                    (𝒵         D_p)]
    have hRp_le_X : (R_p : ℝ) ≤ (X : ℝ) := by
      have hDp_le : D_p ≤ (X : ℝ) := by
        dsimp [D_p]
        refine div_le_self hXp.le ?_
        have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
        have h2 : (1 : ℝ) ≤ (𝒜        (X : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [hlX_big])
        nlinarith only [h1, h2]
      calc (R_p : ℝ) ≤ 𝒵         D_p := hRp_ub
        _ ≤ 𝒵         (X : ℝ) := 𝔊                 hDp_le
        _ ≤ (X : ℝ) := by rw [𝖙                 hXp.le]; nlinarith only [hX1]
    -- Lower bound 2 * log R_p / log z >= 36 * (1 - t₁) - 1/20
    have h2logRp_lb : (1 - t₁) * 𝒜        (X : ℝ) - 25 * 𝒜        (𝒜        (X : ℝ)) - 2 ≤ 2 * 𝒜        (R_p : ℝ) := by
      have h1 : 𝒜        (𝒵         D_p / 2) ≤ 𝒜        (R_p : ℝ) :=
        𝒦               (by positivity) hRp_lb
      rw [𝓣            (𝕧.mpr             (by linarith only [hDp_ge])).ne' (by norm_num),
          𝕩             (by linarith only [hDp_ge])] at h1
      have hlogDp : 𝒜        D_p = 𝒜        (X : ℝ) - 𝒜        (p : ℝ) - 25 * 𝒜        (𝒜        (X : ℝ)) := by
        dsimp [D_p]
        rw [𝓣            hXp.ne' (by positivity), 𝔖            hp_pos.ne' (pow_pos hlX 25).ne', 𝔤           ]
        ring
      have hlog2 : 𝒜        2 ≤ 1 :=
        (𝓃                      (by norm_num)).mpr (le_trans (by norm_num) (𝒸                   1))
      linarith only [h1, hlogp_lt, hlogDp, hlog2]
    have hratio_lb : 36 * (1 - t₁) - 1 / 20 ≤ 2 * 𝒜        (R_p : ℝ) / 𝒜        (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos]
      have h36_nn : 0 ≤ 36 * (1 - t₁) - 1 / 20 := by linarith only [ht₁]
      have h1 : (36 * (1 - t₁) - 1 / 20) * 𝒜        (z : ℝ) ≤
          (36 * (1 - t₁) - 1 / 20) * ((1 / 36 : ℝ) * 𝒜        (X : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlogz_ub h36_nn
      have h2 : (36 * (1 - t₁) - 1 / 20) * ((1 / 36 : ℝ) * 𝒜        (X : ℝ) + 1) ≤
          (1 - t₁) * 𝒜        (X : ℝ) - (1 / 1000 : ℝ) * 𝒜        (X : ℝ) + 36 := by
        nlinarith only [hlX, ht₁, ht₀, ht01]
      have hll_nn : 0 ≤ 𝒜        (𝒜        (X : ℝ)) := 𝒰               (by linarith only [hlX_big])
      linarith only [h1, h2, h2logRp_lb, hlog_rat, hll_nn]
    have hCrk_sm : C_rk / 𝒜        (z : ℝ) ≤ 1 / 50 := by
      rw [div_le_iff₀ hlogz_pos]
      have h1 : C_rk / (1 / 50 : ℝ) ≤ 𝒜        (z : ℝ) := hCrk_big.trans hlogz_lb
      linarith only [h1]
    set err := 𝒞        (7 * EinUb c + C_rk / 𝒜        (z : ℝ) - c * 𝒜        (R_p : ℝ) / 𝒜        (z : ℝ))
    have herr_le : err ≤ err_r := by
      have hexp_le : err ≤ 𝒞        (-gap_r) := by
        dsimp [err]
        apply 𝓗.mpr              
        have h3 : (c / 2) * (36 * (1 - t₁) - 1 / 20) ≤ c * 𝒜        (R_p : ℝ) / 𝒜        (z : ℝ) := by
          have := mul_le_mul_of_nonneg_left hratio_lb (by positivity : (0 : ℝ) ≤ c / 2)
          have heq : (c / 2) * (2 * 𝒜        (R_p : ℝ) / 𝒜        (z : ℝ)) =
              c * 𝒜        (R_p : ℝ) / 𝒜        (z : ℝ) := by ring
          linarith only [this, heq]
        linarith only [hEin_c, hCrk_sm, h3]
      exact hexp_le.trans hexp_gap
    have hsel_p := hAp X z p R_p hzP hz_le_p hpr hRp_ge2 (lt_of_le_of_lt herr_le herr_lt1)
    have hcomm : ((SSet sf X z).filter (fun m => p ∣ sf.F m)).card =
        (((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter
          (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < z → ¬ q ∣ sf.F m)).card := by
      unfold Erdos946Sieve1.SSet; rw [ł                 ]
    rw [hcomm]
    have hmain_ub : ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z) / (1 - err) ≤
        F_r * (X : ℝ) * V7 sf.P₀ z * (7 / (p : ℝ)) := by
      have h1 : (1 - err)⁻¹ ≤ F_r :=
        (inv_le_inv₀ (by linarith only [herr_le, herr_lt1]) (by linarith only [herr_lt1])).mpr (by linarith only [herr_le]) |>.trans hF
      rw [div_eq_mul_inv]
      have hnn : 0 ≤ (7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z := by positivity
      calc ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z) * (1 - err)⁻¹
          ≤ ((7 / (p : ℝ)) * (X : ℝ) * V7 sf.P₀ z) * F_r := mul_le_mul_of_nonneg_left h1 hnn
        _ = F_r * (X : ℝ) * V7 sf.P₀ z * (7 / (p : ℝ)) := by ring
    have herr_Rp : C_err * (R_p : ℝ) ^ 2 * (𝒜        (R_p : ℝ)) ^ 14 ≤
        C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) := by
      have hRp2 : (R_p : ℝ) ^ 2 ≤ D_p := by
        calc (R_p : ℝ) ^ 2 ≤ (𝒵         D_p) ^ 2 := pow_le_pow_left₀ (𝓁               _) hRp_ub 2
          _ = D_p := 𝕯            (by linarith only [hDp_ge])
      have hlogRp_le : 𝒜        (R_p : ℝ) ≤ 𝒜        (X : ℝ) :=
        𝒦               (by exact_mod_cast (by omega : 0 < R_p)) hRp_le_X
      calc C_err * (R_p : ℝ) ^ 2 * (𝒜        (R_p : ℝ)) ^ 14
          ≤ C_err * D_p * (𝒜        (X : ℝ)) ^ 14 := by
            have h1 : (𝒜        (R_p : ℝ)) ^ 14 ≤ (𝒜        (X : ℝ)) ^ 14 :=
              pow_le_pow_left₀ (𝒰               (by exact_mod_cast (by omega : 1 ≤ R_p))) hlogRp_le 14
            have h2 := mul_le_mul hRp2 h1 (by positivity) (by linarith only [hDp_ge])
            have := mul_le_mul_of_nonneg_left h2 hCerr_p.le
            linarith only [this]
        _ = C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) := by
            dsimp [D_p]; have := hlX.ne'; have := hp_pos.ne'; field_simp
    have hcard_ub : ((((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter
          (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < z → ¬ q ∣ sf.F m)).card : ℝ) ≤
        F_r * (X : ℝ) * V7 sf.P₀ z * (7 / (p : ℝ)) + C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) :=
      hsel_p.trans (add_le_add hmain_ub herr_Rp)
    calc (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) *
          ((((Icc 1 X).filter (fun m => p ∣ sf.F m)).filter
            (fun m => ∀ q : ℕ, q.Prime → sf.P₀ < q → q < z → ¬ q ∣ sf.F m)).card : ℝ)
        ≤ (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) *
            (F_r * (X : ℝ) * V7 sf.P₀ z * (7 / (p : ℝ)) + C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11)) :=
          mul_le_mul_of_nonneg_left hcard_ub hwt_nn
      _ = F_r * (X : ℝ) * V7 sf.P₀ z * ((1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) * (7 / (p : ℝ))) +
          (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) * (C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11)) := by
          ring
      _ ≤ F_r * (X : ℝ) * V7 sf.P₀ z * ((1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) * (7 / (p : ℝ))) +
          C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) := by
          have hnn : 0 ≤ C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) := by positivity
          nlinarith only [hwt_le1, hnn]
  -- Sum hSp_ub over the bin!
  have hsum_all := 𝒲                 hSp_ub
  rw [𝔀                     , ← 𝒪             ] at hsum_all
  have hmain_sum :
      F_r * (X : ℝ) * V7 sf.P₀ z *
        (∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        ,
          (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) * (7 / (p : ℝ))) ≤
      (7 * F_r * (L_r - (37 / 20 : ℝ) * (t₁ - t₀)) + 1 / 2000) * (X : ℝ) * V7 sf.P₀ z := by
    have h1 := mul_le_mul_of_nonneg_left hBinX (by positivity : 0 ≤ F_r * (X : ℝ) * V7 sf.P₀ z)
    have h2 : F_r * (7 * (𝒜        (t₁ / t₀) - (37 / 20 : ℝ) * (t₁ - t₀)) + C_bin / 𝒜        (X : ℝ)) ≤
        7 * F_r * (L_r - (37 / 20 : ℝ) * (t₁ - t₀)) + 1 / 2000 := by
      have hF_log : 7 * F_r * 𝒜        (t₁ / t₀) ≤ 7 * F_r * L_r := by nlinarith only [hF_pos, hlog_ratio]
      have hF_bin : F_r * (C_bin / 𝒜        (X : ℝ)) = F_r * C_bin / 𝒜        (X : ℝ) := by ring
      linarith only [hCbin_sm, hF_log, hF_bin]
    calc F_r * (X : ℝ) * V7 sf.P₀ z *
            (∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        ,
              (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) * (7 / (p : ℝ)))
        ≤ F_r * (X : ℝ) * V7 sf.P₀ z *
            (7 * (𝒜        (t₁ / t₀) - (37 / 20 : ℝ) * (t₁ - t₀)) + C_bin / 𝒜        (X : ℝ)) := h1
      _ = (F_r * (7 * (𝒜        (t₁ / t₀) - (37 / 20 : ℝ) * (t₁ - t₀)) + C_bin / 𝒜        (X : ℝ))) *
            ((X : ℝ) * V7 sf.P₀ z) := by ring
      _ ≤ (7 * F_r * (L_r - (37 / 20 : ℝ) * (t₁ - t₀)) + 1 / 2000) * ((X : ℝ) * V7 sf.P₀ z) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (7 * F_r * (L_r - (37 / 20 : ℝ) * (t₁ - t₀)) + 1 / 2000) * (X : ℝ) * V7 sf.P₀ z := by ring
  have herr_sum :
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        ,
        C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) ≤
      (1 / 2000 : ℝ) * (X : ℝ) * V7 sf.P₀ z := by
    have hsubX : (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢         ⊆ (Ioo 0 X).filter 𝒢         := by
      intro p hp
      simp only [mem_filter, mem_Ico, mem_Ioo] at hp ⊢
      refine ⟨⟨hp.2.pos, ?_⟩, hp.2⟩
      have h1 : (p : ℝ) < (X : ℝ) ^ t₁ := 𝖃.mp           hp.1.2
      have h2 : (X : ℝ) ^ t₁ ≤ (X : ℝ) ^ (1 : ℝ) := 𝓅                                hX1.le (by linarith only [ht₁])
      rw [𝔈            ] at h2
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hsum_inv_p : ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        , (1 : ℝ) / (p : ℝ) ≤
        2 * 𝒜        (X : ℝ) := by
      have hle1 : ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        , (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        , 𝒜        (p : ℝ) / (p : ℝ) := by
        refine 𝒲                 fun p hp => ?_
        have hp_lo := (mem_Ico.mp (mem_filter.mp hp).1).1
        have hz_le_p : z ≤ p :=
          (𝔯             (𝓅                                hX1.le ht₀)).trans hp_lo
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := sf.hP₀; exact_mod_cast (by omega : 3 ≤ p)
        have h1_le_logp : (1 : ℝ) ≤ 𝒜        (p : ℝ) := by
          rw [𝔳                      (by linarith only [hp3])]
          exact le_trans (by linarith [𝔧                 ]) hp3
        exact div_le_div_of_nonneg_right h1_le_logp (by linarith only [hp3])
      have hle2 : ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        , 𝒜        (p : ℝ) / (p : ℝ) ≤
          ∑ p ∈ (Ioo 0 X).filter 𝒢        , 𝒜        (p : ℝ) / (p : ℝ) := by
        refine 𝒯                                     hsubX fun p hp _ => ?_
        have hpr := (mem_filter.mp hp).2
        exact div_nonneg (𝒰               (by exact_mod_cast hpr.one_lt.le)) (𝓁               p)
      have hM1_X : ∑ p ∈ (Ioo 0 X).filter 𝒢        , 𝒜        (p : ℝ) / (p : ℝ) ≤ 𝒜        (X : ℝ) + C_m1 := by
        have h := hM1 X (by omega)
        simpa only [pow_one, 𝓫           , div_one, 𝕚           , pow_zero, mul_one] using h
      linarith only [hle1, hle2, hM1_X, hCm1_le]
    have hrew : ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        ,
          C_err * (X : ℝ) / ((p : ℝ) * (𝒜        (X : ℝ)) ^ 11) =
        (C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 11) *
          ∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        , (1 : ℝ) / (p : ℝ) := by
      rw [𝒪             ]; refine 𝒥                rfl fun p _ => by ring
    rw [hrew]
    have hstep1 : (C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 11) *
          (∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        , (1 : ℝ) / (p : ℝ)) ≤
        2 * C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 10 := by
      calc (C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 11) *
              (∑ p ∈ (Ico ⌈(X : ℝ) ^ t₀⌉₊ ⌈(X : ℝ) ^ t₁⌉₊).filter 𝒢        , (1 : ℝ) / (p : ℝ))
          ≤ (C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 11) * (2 * 𝒜        (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_inv_p (by positivity)
        _ = 2 * C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 10 := by
            have := hlX.ne'; field_simp
    have hstep2 : 2 * C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 10 ≤
        (1 / 2000 : ℝ) * (X : ℝ) * (cV1 / (𝒜        (X : ℝ)) ^ 7) := by
      have hpow_neg3 : (𝒜        (X : ℝ)) ^ (-3 : ℝ) = ((𝒜        (X : ℝ)) ^ 3)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, 𝓬             hlX.le, 𝓠                ]
      rw [hpow_neg3] at hCerr_sm
      have heq_lhs : 2 * C_err * (X : ℝ) / (𝒜        (X : ℝ)) ^ 10 =
          (2 * C_err * ((𝒜        (X : ℝ)) ^ 3)⁻¹) * ((X : ℝ) / (𝒜        (X : ℝ)) ^ 7) := by
        have := hlX.ne'; field_simp
      rw [heq_lhs]
      calc (2 * C_err * ((𝒜        (X : ℝ)) ^ 3)⁻¹) * ((X : ℝ) / (𝒜        (X : ℝ)) ^ 7)
          ≤ (cV1 / 2000) * ((X : ℝ) / (𝒜        (X : ℝ)) ^ 7) :=
            mul_le_mul_of_nonneg_right hCerr_sm (by positivity)
        _ = (1 / 2000 : ℝ) * (X : ℝ) * (cV1 / (𝒜        (X : ℝ)) ^ 7) := by ring
    exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hVz_lb (by positivity)))
  linarith only [hsum_all, hmain_sum, herr_sum]

lemma sum_Ico_prime_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ p ∈ (Ico a c).filter 𝒢        , f p =
      (∑ p ∈ (Ico a b).filter 𝒢        , f p) + (∑ p ∈ (Ico b c).filter 𝒢        , f p) := by
  have hdisj : Disjoint ((Ico a b).filter 𝒢        ) ((Ico b c).filter 𝒢        ) := by
    rw [𝔞                   ]
    intro p hp1 hp2
    have h1 := (mem_Ico.mp (mem_filter.mp hp1).1).2
    have h2 := (mem_Ico.mp (mem_filter.mp hp2).1).1
    omega
  have hunion : (Ico a b).filter 𝒢         ∪ (Ico b c).filter 𝒢         = (Ico a c).filter 𝒢         := by
    ext p; simp only [mem_union, mem_filter, mem_Ico]
    constructor
    · rintro (⟨⟨_, _⟩, hp⟩ | ⟨⟨_, _⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨_, _⟩, hp⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨⟨by omega, hpb⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
  rw [← hunion, 𝖔                hdisj]

/-- Combining all 8 verified rational bins:
`∑_{z <= p < y} (1 - 37/20 * log p / log X) * S_p(z) <= 14.84 * X * V7 sf.P₀ z`! -/
lemma richert_eight_bins (sf : ShiftedForms) :
    ∀ᶠ X : ℕ in atTop,
      let z := ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊
      let y := ⌈(X : ℝ) ^ ((20 : ℝ) / 37)⌉₊
      ∑ p ∈ (Ico z y).filter 𝒢        ,
        (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) *
          (((SSet sf X z).filter (fun m => p ∣ sf.F m)).card : ℝ) ≤
      (1484 / 100 : ℝ) * (X : ℝ) * V7 sf.P₀ z := by
  have hb0 := richert_bin_bound sf (t₀ := 1 / 36) (t₁ := 9 / 50) (c := 13 / 10)
    (gap_r := 5847 / 1000) (err_r := 30 / 10000) (F_r := 10031 / 10000) (L_r := 18693 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ]) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ])
  have hb1 := richert_bin_bound sf (t₀ := 9 / 50) (t₁ := 13 / 50) (c := 11 / 10)
    (gap_r := 4103 / 1000) (err_r := 166 / 10000) (F_r := 10169 / 10000) (L_r := 3683 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ]) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ])
  have hb2 := richert_bin_bound sf (t₀ := 13 / 50) (t₁ := 33 / 100) (c := 9 / 10)
    (gap_r := 2745 / 1000) (err_r := 643 / 10000) (F_r := 10688 / 10000) (L_r := 2390 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ]) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ])
  have hb3 := richert_bin_bound sf (t₀ := 33 / 100) (t₁ := 39 / 100) (c := 7 / 10)
    (gap_r := 1736 / 1000) (err_r := 1763 / 10000) (F_r := 12141 / 10000) (L_r := 1676 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ]) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ])
  have hb4 := richert_bin_bound sf (t₀ := 39 / 100) (t₁ := 11 / 25) (c := 1 / 2)
    (gap_r := 1016 / 1000) (err_r := 3621 / 10000) (F_r := 15677 / 10000) (L_r := 1212 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ]) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ])
  have hb5 := richert_bin_bound sf (t₀ := 11 / 25) (t₁ := 12 / 25) (c := 7 / 20)
    (gap_r := 565 / 1000) (err_r := 5684 / 10000) (F_r := 23170 / 10000) (L_r := 876 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ]) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ])
  have hb6 := richert_bin_bound sf (t₀ := 12 / 25) (t₁ := 51 / 100) (c := 1 / 4)
    (gap_r := 312 / 1000) (err_r := 7320 / 10000) (F_r := 37314 / 10000) (L_r := 612 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ]) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ])
  have hb7 := richert_bin_bound sf (t₀ := 51 / 100) (t₁ := 20 / 37) (c := 3 / 20)
    (gap_r := 126 / 1000) (err_r := 8817 / 10000) (F_r := 84531 / 10000) (L_r := 587 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ]) (by norm_num) (by norm_num)
    (by norm_num [𝒳                    , 𝓇            ])
  filter_upwards [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, eventually_ge_atTop 2]
    with X h0 h1 h2 h3 h4 h5 h6 h7 hX2
  intro z y
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hle : ∀ {a b : ℝ}, a ≤ b → ⌈(X : ℝ) ^ a⌉₊ ≤ ⌈(X : ℝ) ^ b⌉₊ := fun hab =>
    𝔯             (𝓅                                hX1 hab)
  let g : ℕ → ℝ := fun p =>
    (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) *
      (((SSet sf X z).filter (fun m => p ∣ sf.F m)).card : ℝ)
  have hsplit : ∑ p ∈ (Ico z y).filter 𝒢        , g p =
      (∑ p ∈ (Ico ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊ ⌈(X : ℝ) ^ ((9 : ℝ) / 50)⌉₊).filter 𝒢        , g p) +
      (∑ p ∈ (Ico ⌈(X : ℝ) ^ ((9 : ℝ) / 50)⌉₊ ⌈(X : ℝ) ^ ((13 : ℝ) / 50)⌉₊).filter 𝒢        , g p) +
      (∑ p ∈ (Ico ⌈(X : ℝ) ^ ((13 : ℝ) / 50)⌉₊ ⌈(X : ℝ) ^ ((33 : ℝ) / 100)⌉₊).filter 𝒢        , g p) +
      (∑ p ∈ (Ico ⌈(X : ℝ) ^ ((33 : ℝ) / 100)⌉₊ ⌈(X : ℝ) ^ ((39 : ℝ) / 100)⌉₊).filter 𝒢        , g p) +
      (∑ p ∈ (Ico ⌈(X : ℝ) ^ ((39 : ℝ) / 100)⌉₊ ⌈(X : ℝ) ^ ((11 : ℝ) / 25)⌉₊).filter 𝒢        , g p) +
      (∑ p ∈ (Ico ⌈(X : ℝ) ^ ((11 : ℝ) / 25)⌉₊ ⌈(X : ℝ) ^ ((12 : ℝ) / 25)⌉₊).filter 𝒢        , g p) +
      (∑ p ∈ (Ico ⌈(X : ℝ) ^ ((12 : ℝ) / 25)⌉₊ ⌈(X : ℝ) ^ ((51 : ℝ) / 100)⌉₊).filter 𝒢        , g p) +
      (∑ p ∈ (Ico ⌈(X : ℝ) ^ ((51 : ℝ) / 100)⌉₊ ⌈(X : ℝ) ^ ((20 : ℝ) / 37)⌉₊).filter 𝒢        , g p) := by
    rw [sum_Ico_prime_split (hle (by norm_num : (1 : ℝ) / 36 ≤ 51 / 100)) (hle (by norm_num : (51 : ℝ) / 100 ≤ 20 / 37))]
    rw [sum_Ico_prime_split (hle (by norm_num : (1 : ℝ) / 36 ≤ 12 / 25)) (hle (by norm_num : (12 : ℝ) / 25 ≤ 51 / 100))]
    rw [sum_Ico_prime_split (hle (by norm_num : (1 : ℝ) / 36 ≤ 11 / 25)) (hle (by norm_num : (11 : ℝ) / 25 ≤ 12 / 25))]
    rw [sum_Ico_prime_split (hle (by norm_num : (1 : ℝ) / 36 ≤ 39 / 100)) (hle (by norm_num : (39 : ℝ) / 100 ≤ 11 / 25))]
    rw [sum_Ico_prime_split (hle (by norm_num : (1 : ℝ) / 36 ≤ 33 / 100)) (hle (by norm_num : (33 : ℝ) / 100 ≤ 39 / 100))]
    rw [sum_Ico_prime_split (hle (by norm_num : (1 : ℝ) / 36 ≤ 13 / 50)) (hle (by norm_num : (13 : ℝ) / 50 ≤ 33 / 100))]
    rw [sum_Ico_prime_split (hle (by norm_num : (1 : ℝ) / 36 ≤ 9 / 50)) (hle (by norm_num : (9 : ℝ) / 50 ≤ 13 / 50))]
  have hXV_nn : 0 ≤ (X : ℝ) * V7 sf.P₀ z := mul_nonneg (𝓁               X) (V7_pos (w := z) sf.hP₀).le
  change ∑ p ∈ (Ico z y).filter 𝒢        , g p ≤ _
  rw [hsplit]
  have hsum_le : ∑ p ∈ (Ico ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊ ⌈(X : ℝ) ^ ((9 : ℝ) / 50)⌉₊).filter 𝒢        , g p +
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ ((9 : ℝ) / 50)⌉₊ ⌈(X : ℝ) ^ ((13 : ℝ) / 50)⌉₊).filter 𝒢        , g p +
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ ((13 : ℝ) / 50)⌉₊ ⌈(X : ℝ) ^ ((33 : ℝ) / 100)⌉₊).filter 𝒢        , g p +
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ ((33 : ℝ) / 100)⌉₊ ⌈(X : ℝ) ^ ((39 : ℝ) / 100)⌉₊).filter 𝒢        , g p +
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ ((39 : ℝ) / 100)⌉₊ ⌈(X : ℝ) ^ ((11 : ℝ) / 25)⌉₊).filter 𝒢        , g p +
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ ((11 : ℝ) / 25)⌉₊ ⌈(X : ℝ) ^ ((12 : ℝ) / 25)⌉₊).filter 𝒢        , g p +
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ ((12 : ℝ) / 25)⌉₊ ⌈(X : ℝ) ^ ((51 : ℝ) / 100)⌉₊).filter 𝒢        , g p +
      ∑ p ∈ (Ico ⌈(X : ℝ) ^ ((51 : ℝ) / 100)⌉₊ ⌈(X : ℝ) ^ ((20 : ℝ) / 37)⌉₊).filter 𝒢        , g p ≤
      ((7 * (10031 / 10000 : ℝ) * (18693 / 10000 - (37 / 20) * (9 / 50 - 1 / 36)) + 1 / 1000) +
       (7 * (10169 / 10000 : ℝ) * (3683 / 10000 - (37 / 20) * (13 / 50 - 9 / 50)) + 1 / 1000) +
       (7 * (10688 / 10000 : ℝ) * (2390 / 10000 - (37 / 20) * (33 / 100 - 13 / 50)) + 1 / 1000) +
       (7 * (12141 / 10000 : ℝ) * (1676 / 10000 - (37 / 20) * (39 / 100 - 33 / 100)) + 1 / 1000) +
       (7 * (15677 / 10000 : ℝ) * (1212 / 10000 - (37 / 20) * (11 / 25 - 39 / 100)) + 1 / 1000) +
       (7 * (23170 / 10000 : ℝ) * (876 / 10000 - (37 / 20) * (12 / 25 - 11 / 25)) + 1 / 1000) +
       (7 * (37314 / 10000 : ℝ) * (612 / 10000 - (37 / 20) * (51 / 100 - 12 / 25)) + 1 / 1000) +
       (7 * (84531 / 10000 : ℝ) * (587 / 10000 - (37 / 20) * (20 / 37 - 51 / 100)) + 1 / 1000)) *
      ((X : ℝ) * V7 sf.P₀ z) := by
    linarith [h0, h1, h2, h3, h4, h5, h6, h7]
  have hconst_le :
      ((7 * (10031 / 10000 : ℝ) * (18693 / 10000 - (37 / 20) * (9 / 50 - 1 / 36)) + 1 / 1000) +
       (7 * (10169 / 10000 : ℝ) * (3683 / 10000 - (37 / 20) * (13 / 50 - 9 / 50)) + 1 / 1000) +
       (7 * (10688 / 10000 : ℝ) * (2390 / 10000 - (37 / 20) * (33 / 100 - 13 / 50)) + 1 / 1000) +
       (7 * (12141 / 10000 : ℝ) * (1676 / 10000 - (37 / 20) * (39 / 100 - 33 / 100)) + 1 / 1000) +
       (7 * (15677 / 10000 : ℝ) * (1212 / 10000 - (37 / 20) * (11 / 25 - 39 / 100)) + 1 / 1000) +
       (7 * (23170 / 10000 : ℝ) * (876 / 10000 - (37 / 20) * (12 / 25 - 11 / 25)) + 1 / 1000) +
       (7 * (37314 / 10000 : ℝ) * (612 / 10000 - (37 / 20) * (51 / 100 - 12 / 25)) + 1 / 1000) +
       (7 * (84531 / 10000 : ℝ) * (587 / 10000 - (37 / 20) * (20 / 37 - 51 / 100)) + 1 / 1000)) ≤
      1484 / 100 := by norm_num
  calc _ ≤ _ := hsum_le
    _ ≤ (1484 / 100 : ℝ) * ((X : ℝ) * V7 sf.P₀ z) := mul_le_mul_of_nonneg_right hconst_le hXV_nn
    _ = (1484 / 100 : ℝ) * (X : ℝ) * V7 sf.P₀ z := by ring

/-! ### Part 5: Main rough almost-prime supply theorem (Hildebrand Lemma 2 supply) -/

set_option maxHeartbeats 800000 in
theorem rough_almost_prime_supply :
    ∀ s c : Fin 7 → ℕ, (∀ i, 0 < s i) →
      (∀ i j, i ≠ j → s i * c j ≠ s j * c i) →
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ s i * t + c i) →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
        ∃ V : Finset ℕ, x / (𝒜        x) ^ 7 ≤ C * V.card ∧ ∀ n ∈ V, 0 < n ∧ (n : ℝ) ≤ x ∧
          let v := fun i => s i * n + c i
          (∀ i, 1 < v i ∧ ∀ p ∈ (v i).primeFactors, x ^ δ < (p : ℝ)) ∧
          (∑ i, (v i).primeFactors.card) ≤ 27 := by
  intro s c hs hdistinct hadm
  obtain ⟨_, sf, hs_eq, hc_eq⟩ := build_shifted_forms s c hs hdistinct hadm
  obtain ⟨cV1, _, hcV1p, _, hV_ord⟩ := (V7_asymptotics sf.P₀ sf.hP₀).1
  set K : ℕ := sf.M₀ + sf.n₀ + 1
  have hK_pos : 0 < K := by dsimp [K]; have := sf.hM₀_pos; omega
  set C_F : ℕ := (∑ i : Fin 7, (s i * K + c i)) + 2
  have hCF_ge2 : 2 ≤ C_F := by dsimp [C_F]; omega
  refine ⟨1000 * (K : ℝ) / cV1, (1 : ℝ) / 37, by positivity, by norm_num, ?_⟩
  -- Pull back asymptotic properties from X = ⌊x / K⌋₊ to x ∈ atTop!
  have hX_tend : 𝓌              (fun x : ℝ => ⌊x / (K : ℝ)⌋₊) atTop atTop := by
    rw [Ŋ                         ]
    intro N
    refine ⟨(N : ℝ) * (K : ℝ), fun x hx => ?_⟩
    exact 𝓥            ((le_div_iff₀ (by positivity)).mpr hx)
  have hev_buch := hX_tend.eventually (buchstab_lower_bound sf)
  have hev_bins := hX_tend.eventually (richert_eight_bins sf)
  have hev_Xbig : ∀ᶠ X : ℕ in atTop,
      sf.P₀ < ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊ ∧
      (37 / 20 : ℝ) * 7 * 𝒜        (C_F : ℝ) ≤ (1 / 20 : ℝ) * 𝒜        (X : ℝ) ∧
      1000 ≤ X := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 36)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((sf.P₀ : ℝ) + 2)
    have h2 := (𝓪.comp                      tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (20 * ((37 / 20 : ℝ) * 7 * 𝒜        (C_F : ℝ)))
    filter_upwards [h1, h2, eventually_ge_atTop 1000] with X h1' h2' h3'
    dsimp only [𝔷                  ] at h1' h2'
    refine ⟨?_, by linarith only [h2'], h3'⟩
    have : (sf.P₀ : ℝ) + 2 ≤ (⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊ : ℝ) := h1'.trans (𝔏           _)
    have : sf.P₀ + 2 ≤ ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊ := by exact_mod_cast this
    omega
  have hev_z_gt_x : ∀ᶠ x : ℝ in atTop,
      x ^ ((1 : ℝ) / 37) < (x / (2 * (K : ℝ))) ^ ((1 : ℝ) / 36) ∧
      (2 * (K : ℝ) : ℝ) ≤ x := by
    have h1 : 𝓌              (fun x : ℝ => x ^ ((1 : ℝ) / 36 - 1 / 37)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [h1.eventually_gt_atTop ((2 * (K : ℝ)) ^ ((1 : ℝ) / 36)),
      eventually_ge_atTop (max (2 * (K : ℝ)) 100)] with x hx1 hx2
    have hx_pos : 0 < x := by linarith [le_max_right (2 * (K : ℝ)) 100]
    have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
    refine ⟨?_, le_trans (le_max_left _ _) hx2⟩
    rw [Real.div_rpow hx_pos.le h2K_pos.le, lt_div_iff₀ (𝒶                    h2K_pos _)]
    have hmul : x ^ ((1 : ℝ) / 37) * (2 * (K : ℝ)) ^ ((1 : ℝ) / 36) <
        x ^ ((1 : ℝ) / 37) * x ^ ((1 : ℝ) / 36 - 1 / 37) :=
      mul_lt_mul_of_pos_left hx1 (𝒶                    hx_pos _)
    rw [← 𝓷             hx_pos, show (1 : ℝ) / 37 + (1 / 36 - 1 / 37) = 1 / 36 by ring] at hmul
    exact hmul
  filter_upwards [hev_buch, hev_bins, hX_tend.eventually hev_Xbig, hev_z_gt_x]
    with x hbuch hbins ⟨hzP, hCF_log, hX1000⟩ ⟨hz_gt_x, hx_ge_2K⟩
  set X : ℕ := ⌊x / (K : ℝ)⌋₊
  set z : ℕ := ⌈(X : ℝ) ^ ((1 : ℝ) / 36)⌉₊
  set y : ℕ := ⌈(X : ℝ) ^ ((20 : ℝ) / 37)⌉₊
  have hx_pos : 0 < x := by linarith [show (0 : ℝ) < 2 * (K : ℝ) by positivity]
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hlX : 0 < 𝒜        (X : ℝ) := 𝒾            hX1
  have hX_lb : x / (2 * (K : ℝ)) ≤ (X : ℝ) := by
    have h1 : x / (K : ℝ) - 1 ≤ (X : ℝ) := by linarith [𝓆                    (x / (K : ℝ))]
    have h2 : (1 : ℝ) ≤ x / (2 * (K : ℝ)) := by
      rw [one_le_div (by positivity)]; exact hx_ge_2K
    have h3 : x / (K : ℝ) = 2 * (x / (2 * (K : ℝ))) := by ring
    linarith
  have hX_le_x : (X : ℝ) ≤ x := by
    have h1 : (X : ℝ) ≤ x / (K : ℝ) := 𝓵            (by positivity)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    exact h1.trans (div_le_self hx_pos.le hK1)
  have hz_gt_xd : x ^ ((1 : ℝ) / 37) < (z : ℝ) :=
    hz_gt_x.trans_le ((𝖚                 (by positivity) hX_lb (by norm_num)).trans (𝔏           _))
  -- Define Richert weight W m for m ∈ SSet sf X z
  let W : ℕ → ℝ := fun m =>
    1 - (100 / 1495 : ℝ) *
      ∑ p ∈ (Ico z y).filter (fun p => p.Prime ∧ p ∣ sf.F m),
        (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ))
  -- Double counting identity for ∑ m ∈ SSet sf X z, W m!
  have hW_sum :
      ∑ m ∈ SSet sf X z, W m =
        ((SSet sf X z).card : ℝ) -
        (100 / 1495 : ℝ) *
          ∑ p ∈ (Ico z y).filter 𝒢        ,
            (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) *
              (((SSet sf X z).filter (fun m => p ∣ sf.F m)).card : ℝ) := by
    dsimp [W]
    rw [𝒿                     , 𝔎               , nsmul_eq_mul, mul_one, ← 𝒪             ]
    congr 2
    have hinner : ∀ m ∈ SSet sf X z,
        ∑ p ∈ (Ico z y).filter (fun p => p.Prime ∧ p ∣ sf.F m),
          (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) =
        ∑ p ∈ (Ico z y).filter 𝒢        ,
          if p ∣ sf.F m then (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) else 0 := by
      intro m _
      rw [← 𝓰                ]
      congr 1; ext p; simp only [mem_filter, and_assoc]
    rw [𝒥                rfl hinner, 𝔅              ]
    refine 𝒥                rfl fun p _ => ?_
    rw [← 𝓰                , 𝔎               , nsmul_eq_mul, mul_comm]
  have hW_lb : (2 / 1000 : ℝ) * (X : ℝ) * V7 sf.P₀ z ≤ ∑ m ∈ SSet sf X z, W m := by
    have hVpos_z := V7_pos (w := z) sf.hP₀
    have hXV_nn : 0 ≤ (X : ℝ) * V7 sf.P₀ z := by positivity
    rw [hW_sum]
    have hcoeff : (2 / 1000 : ℝ) ≤ 995 / 1000 - (100 / 1495) * (1484 / 100) := by norm_num
    nlinarith [hbuch, hbins, hcoeff, hXV_nn]
  -- Every m ∈ SSet sf X z has W m <= 1!
  have hW_le1 : ∀ m, W m ≤ 1 := by
    intro m
    dsimp [W]
    have hsum_nn : 0 ≤ ∑ p ∈ (Ico z y).filter (fun p => p.Prime ∧ p ∣ sf.F m),
        (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) := by
      refine 𝕎                 fun p hp => ?_
      have hp_hi := (mem_Ico.mp (mem_filter.mp hp).1).2
      have hpr := (mem_filter.mp hp).2.1
      have hp_lt : (p : ℝ) < (X : ℝ) ^ ((20 : ℝ) / 37) := 𝖃.mp           hp_hi
      have hlogp_lt : 𝒜        (p : ℝ) < (20 / 37 : ℝ) * 𝒜        (X : ℝ) := by
        calc 𝒜        (p : ℝ) < 𝒜        ((X : ℝ) ^ ((20 : ℝ) / 37)) :=
              𝔴               (by exact_mod_cast hpr.pos) hp_lt
          _ = (20 / 37 : ℝ) * 𝒜        (X : ℝ) := 𝓛             hXp _
      have h3 : (37 / 20 : ℝ) * 𝒜        (p : ℝ) ≤ 𝒜        (X : ℝ) := by linarith
      have h4 : (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ) ≤ 1 := (div_le_one hlX).mpr h3
      linarith
    nlinarith
  set Good := (SSet sf X z).filter (fun m => 0 < W m)
  have hGood_lb : (2 / 1000 : ℝ) * (X : ℝ) * V7 sf.P₀ z ≤ (Good.card : ℝ) := by
    have hsplit : ∑ m ∈ SSet sf X z, W m =
        (∑ m ∈ Good, W m) + (∑ m ∈ (SSet sf X z).filter (fun m => ¬ 0 < W m), W m) :=
      (𝕀                                    (SSet sf X z) (fun m => 0 < W m) W).symm
    have hneg : ∑ m ∈ (SSet sf X z).filter (fun m => ¬ 0 < W m), W m ≤ 0 :=
      𝖏                 fun m hm => by linarith [(mem_filter.mp hm).2]
    have hpos_ub : ∑ m ∈ Good, W m ≤ (Good.card : ℝ) := by
      calc ∑ m ∈ Good, W m ≤ ∑ _m ∈ Good, (1 : ℝ) := 𝒲                 fun m _ => hW_le1 m
        _ = (Good.card : ℝ) := by simp
    linarith [hW_lb, hsplit, hneg, hpos_ub]
  -- Define V = Good.image (fun m => sf.M₀ * m + sf.n₀)!
  let phi : ℕ → ℕ := fun m => sf.M₀ * m + sf.n₀
  have hphi_inj : 𝔑                  phi := fun m₁ m₂ h => by
    dsimp [phi] at h
    exact 𝓲                         sf.hM₀_pos (𝖌                    h)
  refine ⟨Good.image phi, ?_, ?_⟩
  · rw [𝕘                              _ hphi_inj]
    have hVz_lb : cV1 / (𝒜        x) ^ 7 ≤ V7 sf.P₀ z := by
      have h1 := (hV_ord z hzP).1
      have hz_le_x : (z : ℝ) ≤ x := by
        have h1' : (X : ℝ) ^ ((1 : ℝ) / 36) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
          𝓅                                hX1.le (by norm_num)
        have h2' : (X : ℝ) ^ ((1 : ℝ) / 2) + 1 ≤ (X : ℝ) := by
          have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) = 𝒵         (X : ℝ) := (𝕔                 (X : ℝ)).symm
          rw [hsq]
          have h3 : (4 : ℝ) ≤ 𝒵         (X : ℝ) := by
            rw [show (4 : ℝ) = 𝒵         16 by norm_num]
            exact 𝔊                 (by exact_mod_cast (by omega : 16 ≤ X))
          have h4 := 𝕯            hXp.le
          nlinarith
        linarith [𝔒                   (show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 36) by positivity)]
      have hlogz_le_x : 𝒜        (z : ℝ) ≤ 𝒜        x :=
        𝒦               (by exact_mod_cast (by have := sf.hP₀; omega : 0 < z)) hz_le_x
      have hlogz_pos : 0 < 𝒜        (z : ℝ) := 𝒾            (by exact_mod_cast (by have := sf.hP₀; omega : 1 < z))
      have hpow : (𝒜        (z : ℝ)) ^ 7 ≤ (𝒜        x) ^ 7 := pow_le_pow_left₀ hlogz_pos.le hlogz_le_x 7
      exact (div_le_div_of_nonneg_left hcV1p.le (pow_pos hlogz_pos 7) hpow).trans h1
    have hlogx_pos : 0 < 𝒜        x := 𝒾            (by linarith only [hX1, hX_le_x])
    have h1 : (2 / 1000 : ℝ) * (x / (2 * (K : ℝ))) * (cV1 / (𝒜        x) ^ 7) ≤ (Good.card : ℝ) := by
      have hA : (2 / 1000 : ℝ) * (x / (2 * (K : ℝ))) ≤ (2 / 1000 : ℝ) * (X : ℝ) := by linarith only [hX_lb]
      have hmul := mul_le_mul hA hVz_lb (by positivity) (by positivity)
      exact hmul.trans hGood_lb
    have heq : (1000 * (K : ℝ) / cV1) * ((2 / 1000 : ℝ) * (x / (2 * (K : ℝ))) * (cV1 / (𝒜        x) ^ 7)) =
        x / (𝒜        x) ^ 7 := by
      have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
      have hc0 : cV1 ≠ 0 := hcV1p.ne'
      have hlx0 : 𝒜        x ≠ 0 := hlogx_pos.ne'
      field_simp
    have hmul2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1000 * (K : ℝ) / cV1)
    linarith only [heq, hmul2]
  · intro n hn
    obtain ⟨m, hmG, rfl⟩ := mem_image.mp hn
    have hmS := (mem_filter.mp hmG).1
    have hWm_pos := (mem_filter.mp hmG).2
    have hm_Icc := (mem_filter.mp hmS).1
    have hm_rough := (mem_filter.mp hmS).2
    have hm1 : 1 ≤ m := (mem_Icc.mp hm_Icc).1
    have hmX : m ≤ X := (mem_Icc.mp hm_Icc).2
    have hn_pos : 0 < phi m := by dsimp [phi]; have := sf.hM₀_pos; nlinarith
    have hn_le_x : (phi m : ℝ) ≤ x := by
      have h1 : phi m ≤ K * X := by
        dsimp [phi, K]
        have : sf.n₀ ≤ sf.n₀ * m := 𝔲                       sf.n₀ (by omega)
        nlinarith
      have h2 : (K : ℝ) * (X : ℝ) ≤ x := by
        have := 𝓵            (show (0 : ℝ) ≤ x / (K : ℝ) by positivity)
        have h3 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ K)
        have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
        rwa [mul_div_cancel₀ _ hK0] at h3
      exact (by exact_mod_cast h1 : (phi m : ℝ) ≤ (K : ℝ) * (X : ℝ)).trans h2
    have hv_eq : ∀ i : Fin 7, s i * phi m + c i = sf.L i m := fun i => by
      rw [sf.hL_def, hs_eq, hc_eq]
    refine ⟨hn_pos, hn_le_x, ?_, ?_⟩
    · intro i
      dsimp only
      rw [hv_eq i]
      refine ⟨sf.hL_gt1 i m hm1, fun p hp => ?_⟩
      have hpr := 𝒱                             hp
      have hpL := 𝒽                           hp
      have hpF : p ∣ sf.F m := by
        rw [sf.hF_def]
        exact hpL.trans (𝓚                      (fun j => sf.L j m) (mem_univ i))
      have hpP : sf.P₀ < p := by
        by_contra hle; push Not at hle
        exact sf.hsmall p hpr hle m hpF
      have hp_ge_z : z ≤ p := by
        by_contra hlt; push Not at hlt
        exact hm_rough p hpr hpP hlt hpF
      exact hz_gt_xd.trans_le (by exact_mod_cast hp_ge_z)
    · -- Prove ∑ i : Fin 7, (s i * phi m + c i).primeFactors.card ≤ 27!
      dsimp only
      have hsum_eq_F : ∑ i : Fin 7, (s i * phi m + c i).primeFactors.card = (sf.F m).primeFactors.card := by
        have h1 : ∀ i : Fin 7, (s i * phi m + c i).primeFactors = (sf.L i m).primeFactors := fun i => by
          rw [hv_eq i]
        simp_rw [h1]
        have hdisj : Set.PairwiseDisjoint (↑(𝔙           : Finset (Fin 7)) : Set (Fin 7))
            (fun i => (sf.L i m).primeFactors) := by
          intro i _ j _ hij
          change Disjoint (sf.L i m).primeFactors (sf.L j m).primeFactors
          rw [𝔞                   ]
          intro p hpi hpj
          have hpr := 𝒱                             hpi
          have hdi := 𝒽                           hpi
          have hdj := 𝒽                           hpj
          have hpF : p ∣ sf.F m := by
            rw [sf.hF_def]
            exact hdi.trans (𝓚                      (fun k => sf.L k m) (mem_univ i))
          have hpP : sf.P₀ < p := by
            by_contra hle; push Not at hle
            exact sf.hsmall p hpr hle m hpF
          exact sf.hcop_forms p hpr hpP m i j hij ⟨hdi, hdj⟩
        have hunion : (𝔙           : Finset (Fin 7)).biUnion (fun i => (sf.L i m).primeFactors) =
            (sf.F m).primeFactors := by
          ext p
          simp only [mem_biUnion, mem_univ, true_and, 𝓓                   ]
          constructor
          · rintro ⟨i, hpr, hdi, _⟩
            refine ⟨hpr, ?_, (sf.hF_pos m hm1).ne'⟩
            rw [sf.hF_def]
            exact hdi.trans (𝓚                      (fun k => sf.L k m) (mem_univ i))
          · rintro ⟨hpr, hdF, _⟩
            rw [sf.hF_def] at hdF
            obtain ⟨i, _, hdi⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hdF
            exact ⟨i, hpr, hdi, (by have := sf.hL_gt1 i m hm1; omega)⟩
        rw [← hunion, 𝕻                   hdisj]
      rw [hsum_eq_F]
      set Sall := (sf.F m).primeFactors
      have hSall_sum_lt :
          ∑ p ∈ Sall, (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) < 1495 / 100 := by
        have hlt_good :
            ∑ p ∈ (Ico z y).filter (fun p => p.Prime ∧ p ∣ sf.F m),
              (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) < 1495 / 100 := by
          dsimp [W] at hWm_pos
          linarith only [hWm_pos]
        have hsub_part : (Ico z y).filter (fun p => p.Prime ∧ p ∣ sf.F m) = Sall.filter (fun p => p < y) := by
          ext p; simp only [Sall, mem_filter, mem_Ico, 𝓓                   ]
          constructor
          · rintro ⟨⟨_, hpy⟩, hpr, hdvd⟩
            exact ⟨⟨hpr, hdvd, (sf.hF_pos m hm1).ne'⟩, hpy⟩
          · rintro ⟨⟨hpr, hdvd, _⟩, hpy⟩
            have hpP : sf.P₀ < p := by
              by_contra hle; push Not at hle; exact sf.hsmall p hpr hle m hdvd
            have hp_ge_z : z ≤ p := by
              by_contra hlt; push Not at hlt; exact hm_rough p hpr hpP hlt hdvd
            exact ⟨⟨hp_ge_z, hpy⟩, hpr, hdvd⟩
        have hsplit := (𝕀                                    Sall (fun p => p < y)
          (fun p => 1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ))).symm
        have hge_y_nonpos :
            ∑ p ∈ Sall.filter (fun p => ¬ p < y),
              (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) ≤ 0 := by
          refine 𝖏                 fun p hp => ?_
          have hp_ge_y : y ≤ p := by have := (mem_filter.mp hp).2; omega
          have h1 : (X : ℝ) ^ ((20 : ℝ) / 37) ≤ (p : ℝ) := (𝔏           _).trans (by exact_mod_cast hp_ge_y)
          have h2 : (20 / 37 : ℝ) * 𝒜        (X : ℝ) ≤ 𝒜        (p : ℝ) := by
            calc (20 / 37 : ℝ) * 𝒜        (X : ℝ) = 𝒜        ((X : ℝ) ^ ((20 : ℝ) / 37)) :=
                  (𝓛             hXp _).symm
              _ ≤ 𝒜        (p : ℝ) := 𝒦               (𝒶                    hXp _) h1
          have h3 : 1 ≤ (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ) := by
            rw [one_le_div hlX]; linarith only [h2]
          linarith only [h3]
        rw [hsub_part] at hlt_good
        linarith only [hlt_good, hsplit, hge_y_nonpos]
      have hsum_logp_ub :
          ∑ p ∈ Sall, 𝒜        (p : ℝ) ≤ 7 * 𝒜        (X : ℝ) + 7 * 𝒜        (C_F : ℝ) := by
        have hprod_dvd : ∏ p ∈ Sall, p ∣ sf.F m := Nat.prod_primeFactors_dvd (sf.F m)
        have hprod_le_F : ∏ p ∈ Sall, p ≤ sf.F m := 𝓎             (sf.hF_pos m hm1) hprod_dvd
        have hF_le : sf.F m ≤ (C_F * X) ^ 7 := by
          rw [sf.hF_def]
          calc ∏ i : Fin 7, sf.L i m
              ≤ ∏ _i : Fin 7, (C_F * X) := by
                refine Ľ                    fun i _ => ?_
                rw [← hv_eq i]
                have h1 : phi m ≤ K * X := by
                  dsimp [phi, K]
                  have : sf.n₀ ≤ sf.n₀ * m := 𝔲                       sf.n₀ (by omega)
                  nlinarith only [this, hmX]
                have h2 : s i * K + c i ≤ C_F := by
                  have hmem : s i * K + c i ≤ ∑ j : Fin 7, (s j * K + c j) :=
                    𝕵                    (f := fun j : Fin 7 => s j * K + c j) (fun _ _ => 𝖂           _) (mem_univ i)
                  dsimp [C_F]; omega
                have hX1' : 1 ≤ X := by omega
                nlinarith only [h1, h2, 𝔲                       (c i) (by omega : 0 < X), hX1']
            _ = (C_F * X) ^ 7 := by rw [𝓱                , 𝖘               , Fintype.card_fin]
        have hprod_pos : (0 : ℝ) < ∏ p ∈ Sall, (p : ℝ) :=
          𝓑               fun p hp => by exact_mod_cast (𝒱                             hp).pos
        have hlog_eq : ∑ p ∈ Sall, 𝒜        (p : ℝ) = 𝒜        (∏ p ∈ Sall, (p : ℝ)) := by
          rw [𝕪             fun p hp => by exact_mod_cast (𝒱                             hp).ne_zero]
        rw [hlog_eq]
        calc 𝒜        (∏ p ∈ Sall, (p : ℝ))
            ≤ 𝒜        (((C_F * X) ^ 7 : ℕ) : ℝ) := by
              apply 𝒦               hprod_pos
              rw [← 𝕮            ]
              exact_mod_cast hprod_le_F.trans hF_le
          _ = 7 * 𝒜        (X : ℝ) + 7 * 𝒜        (C_F : ℝ) := by
              push_cast
              rw [𝔤           , 𝔖            (by positivity) hXp.ne']
              ring
      have hsum_rew :
          ∑ p ∈ Sall, (1 - (37 / 20 : ℝ) * 𝒜        (p : ℝ) / 𝒜        (X : ℝ)) =
            (Sall.card : ℝ) - (37 / 20 : ℝ) * (∑ p ∈ Sall, 𝒜        (p : ℝ)) / 𝒜        (X : ℝ) := by
        rw [𝒿                     , 𝔎               , nsmul_eq_mul, mul_one, ← 𝕝             , ← 𝒪             ]
      have hterm_ub2 :
          (37 / 20 : ℝ) * (∑ p ∈ Sall, 𝒜        (p : ℝ)) / 𝒜        (X : ℝ) ≤ 7 * (37 / 20 : ℝ) + 1 / 20 := by
        rw [div_le_iff₀ hlX]
        nlinarith only [hsum_logp_ub, hCF_log]
      have hcard_lt28 : (Sall.card : ℝ) < 28 := by
        rw [hsum_rew] at hSall_sum_lt
        linarith only [hSall_sum_lt, hterm_ub2]
      have hcard_lt28N : Sall.card < 28 := by exact_mod_cast hcard_lt28
      omega

end Erdos946Sieve2
end

section
/-! Remove the additional prescribed valuations from the sieve. The second input
constructs a single CRT progression on which the divided forms are admissible.
The remaining analytic input is the fixed-coefficient seven-dimensional
lower-bound sieve in Hildebrand, Pacific J. Math. 129 (1987), Lemma 2. -/

namespace OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1_H1_R1
open Finset Filter Real
open scoped Classical

/-- Seven-dimensional lower-bound sieve for seven nonproportional affine
forms with no fixed prime divisor, in the squarefree 27-factor range. -/
def H1 : Prop := ∀ s c : Fin 7 → ℕ, (∀ i, 0 < s i) →
    (∀ i j, i ≠ j → s i*c j ≠ s j*c i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬p ∣ s i*t+c i) →
    ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∃ U : Finset ℕ, x / (log x)^7 ≤ C * U.card ∧ ∀ n ∈ U, 0 < n ∧ (n:ℝ) ≤ x ∧
        let v := fun i => s i*n+c i
        (∀ i, 1 < v i ∧ Squarefree (v i) ∧ ∀ p ∈ (v i).primeFactors, B < p) ∧
        (∑ i, (v i).primeFactors.card) ≤ 27

/-- The Chinese remainder progression and the admissibility of the divided forms. -/
def H2 : Prop := ∀ a q e : Fin 7 → ℕ, StrictMono a → (∀ i, 0 < a i) →
    𝔑                  q → (∀ i, (q i).Prime) → (∀ i j, a i < q j) →
    ∃ h M : ℕ, ∃ s c : Fin 7 → ℕ, 0<M ∧ (∀ i, 0<s i) ∧
      (∀ i t, q i^e i * (s i*t+c i) = a i*(h+M*t)+1) ∧
      (∀ i j, i≠j → s i*c j ≠ s j*c i) ∧
      ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬p∣s i*t+c i

theorem main : H1 → H2 → OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1.H1 := by
  classical
  intro sieve forms a q e mono ap qi qp aq B
  obtain ⟨h,M,s,c,mp,sp,formula,cross,localGood⟩ := forms a q e mono ap qi qp aq
  obtain ⟨C,Cp,many⟩ := sieve s c sp cross localGood B
  let K := h+M
  have kp : 0<K := by dsimp [K]; omega
  have K1 : (1:ℝ)≤K := by exact_mod_cast kp
  refine ⟨(K:ℝ)*C,by positivity,?_⟩
  have kt : Tendsto (fun x : ℝ => x/(K:ℝ)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  filter_upwards [kt.eventually many,kt.eventually (eventually_gt_atTop (1:ℝ))] with x many large
  obtain ⟨U,rate,rows⟩ := many
  let f (t : ℕ) := h+M*t
  have inj : 𝔑                  f := by
    intro t u eq
    exact 𝓲                         mp (Nat.add_left_cancel eq)
  refine ⟨U.image f,?_,?_⟩
  · rw [card_image_of_injective _ inj]
    have xp : 0<x := by have := (lt_div_iff₀ (by positivity : (0:ℝ)<K)).mp large; linarith
    have logpos := 𝒾            large
    have logle : log (x/K)≤log x := 𝒦               (by positivity) (div_le_self xp.le K1)
    calc
      _ ≤ x/(log (x/K))^7 := div_le_div_of_nonneg_left xp.le (by positivity)
        (pow_le_pow_left₀ logpos.le logle _)
      _ = (K:ℝ)*(x/K/(log (x/K))^7) := by field_simp
      _ ≤ (K:ℝ)*(C*U.card) := by gcongr
      _ = _ := by ring
  · intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨tp,tx,parts,total⟩ := rows t ht
    have bp (i) : 0<q i^e i := pow_pos (qp i).pos _
    have val (i) : (a i*f t+1)/(q i^e i)=s i*t+c i := by
      change (a i*(h+M*t)+1)/(q i^e i)=_
      rw [←formula i t,𝔱                       _ (bp i)]
    have dp (i) : q i^e i ∣ a i*f t+1 := ⟨_,(formula i t).symm⟩
    have limit : f t≤K*t := by
      dsimp [f,K]
      nlinarith only [𝖓                   h (show 1≤t from tp)]
    have ft : 0 < f t := by dsimp [f]; positivity
    refine ⟨ft,?_,?_,?_⟩
    · calc
        _ ≤ (K:ℝ)*t := by exact_mod_cast limit
        _ ≤ x := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp tx
    · intro i
      exact ⟨dp i,by simpa only [val] using parts i⟩
    · simpa only [val] using total

end OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1_H1_R1
end

section
/-! Heath-Brown's sieve in prescribed prime-power progressions. -/
namespace OMA.HeathCRT946
open Finset

private theorem affine_zero {h k m : ℕ} (mp : 0 < m) (cop : k.Coprime m) :
    ∃ t : ℕ, m ∣ k*t+h := by
  let _ : NeZero m := ⟨mp.ne'⟩
  refine ⟨(-(k:ZMod m)⁻¹ * (h:ZMod m)).val, (𝓸                        _ _).mp ?_⟩
  push_cast
  rw [𝕸                    ]
  rw [neg_mul, mul_neg, ←mul_assoc,ő                       _ cop]
  ring

/-- Divide the seven linear forms by prescribed, mutually coprime prime powers
on a single common arithmetic progression. The resulting forms are pairwise
nonproportional and have no fixed prime divisor in their product. -/
theorem forms (a q e : Fin 7 → ℕ) (mono : StrictMono a) (ap : ∀ i, 0<a i)
    (qi : 𝔑                  q) (qp : ∀ i, (q i).Prime) (aq : ∀ i j, a i<q j) :
    ∃ h M : ℕ, ∃ s c : Fin 7 → ℕ, 0<M ∧ (∀ i, 0<s i) ∧
      (∀ i t, q i^e i * (s i*t+c i) = a i*(h+M*t)+1) ∧
      (∀ i j, i≠j → s i*c j ≠ s j*c i) ∧
      ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬p∣s i*t+c i := by
  classical
  let b (i : Fin 7) := q i ^ e i
  have bp (i) : 0<b i := pow_pos (qp i).pos _
  have cop (i j) : (a i).Coprime (b j) := by
    apply 𝕠                    
    exact ((qp j).coprime_iff_not_dvd.mpr (fun dv =>
      (aq i j).not_ge (𝓎             (ap i) dv))).symm
  have pair (i j) (ne:i≠j) : (b i).Coprime (b j) := by
    exact (((𝓢                  (qp i) (qp j)).mpr (fun eq => ne (qi eq))).pow_left _).pow_right _
  choose res resprop using (fun i => affine_zero (h:=1) (bp i) (cop i i))
  let h := Nat.chineseRemainderOfFinset res b univ (fun i _ => (bp i).ne')
    (fun i _ j _ ne => pair i j ne)
  have dv (i) : b i∣a i*h.val+1 := by
    have u := ((h.property i (mem_univ _)).mul_left (a i)).add_right 1
    exact (𝓋.mp                      (u.trans (𝓋.mpr                      (resprop i))))
  let M := ∏ i, b i
  let rem (i : Fin 7) := ∏ j∈univ.erase i,b j
  have prod (i) : b i*rem i=M := mul_prod_erase _ _ (mem_univ _)
  have mp : 0<M := prod_pos fun i _ => bp i
  let s (i : Fin 7) := a i*rem i
  let c (i : Fin 7) := (a i*h.val+1)/b i
  have sp (i) : 0<s i := 𝔮           (ap i) (prod_pos fun j _ => bp j)
  have sc (i) : b i*s i=a i*M := by
    change b i*(a i*rem i)=a i*M
    rw [←prod i]; ring
  have cc (i) : b i*c i=a i*h.val+1 := 𝒹                   (dv i)
  have form (i t) : b i*(s i*t+c i)=a i*(h.val+M*t)+1 := by
    rw [ĝ          ,←Nat.mul_assoc,sc,cc]; ring
  refine ⟨h.val,M,s,c,mp,sp,form,?_,?_⟩
  · intro i j ne eq
    have he : (b i*s i)*(b j*c j)=(b j*s j)*(b i*c i) := by
      calc
        _ = (b i*b j)*(s i*c j) := by ring
        _ = (b i*b j)*(s j*c i) := by rw [eq]
        _ = _ := by ring
    rw [sc,sc,cc,cc] at he
    have hmul : a i*M=a j*M := by nlinarith only [he]
    exact ne (mono.injective (𝔐                          mp hmul))
  · intro p pp
    by_cases ∃ j, p∣b j
    · obtain ⟨j,pj⟩ := ‹∃ j, p∣b j›
      have eqp : p=q j := (𝕤                          pp (qp j)).mp (pp.dvd_of_dvd_pow pj)
      have others (i) (ne:i≠j) (t) : ¬p∣s i*t+c i := by
        intro divides
        have pi : p∣a i*(h.val+M*t)+1 := form i t ▸ dvd_mul_of_dvd_right divides _
        have pj' : p∣a j*(h.val+M*t)+1 := form j t ▸ dvd_mul_of_dvd_left pj _
        have ei : (a i:ZMod p)*(h.val+M*t)+1 = 0 := by
          exact_mod_cast (𝓸                        _ _).mpr pi
        have ej : (a j:ZMod p)*(h.val+M*t)+1 = 0 := by
          exact_mod_cast (𝓸                        _ _).mpr pj'
        have eq : (a i : ZMod p) = a j := by
          linear_combination (a i:ZMod p)*ej-(a j:ZMod p)*ei
        have small (k) : a k < p := eqp ▸ aq k j
        have eql := (Ő                            _ _ _).mp eq
        rw [𝓽                (small i),𝓽                (small j)] at eql
        exact ne (mono.injective eql)
      have slope : ¬p∣s j := by
        have ar : p.Coprime (a j) := pp.coprime_iff_not_dvd.mpr (fun dvd =>
          (aq j j).not_ge (eqp ▸ 𝓎             (ap j) dvd))
        have pr : p.Coprime (rem j) := by
          apply 𝓐                     
          intro k hk
          apply 𝕠                    
          rw [eqp]
          apply (𝓢                  (qp j) (qp k)).mpr
          exact fun e => (ne_of_mem_erase hk) (qi e).symm
        exact (pp.coprime_iff_not_dvd).mp (ar.mul_right pr)
      by_cases hit : p∣c j
      · refine ⟨1,fun i => ?_⟩
        by_cases ij:i=j
        · subst i
          simpa only [Nat.mul_one] using (fun v : p∣s j+c j => slope ((Nat.dvd_add_iff_left hit).mpr v))
        · exact others _ ij _
      · refine ⟨0,fun i => ?_⟩
        by_cases ij:i=j
        · simpa only [ij,Nat.mul_zero,Nat.zero_add] using hit
        · exact others _ ij _
    · rename_i none
      have pm : p.Coprime M := 𝓐                      fun i _ =>
        pp.coprime_iff_not_dvd.mpr (fun dv => none ⟨i,dv⟩)
      obtain ⟨t,tgood⟩ := affine_zero (h:=h.val) pp.pos pm.symm
      refine ⟨t,fun i bad => ?_⟩
      have pt : p∣a i*(h.val+M*t) := dvd_mul_of_dvd_right (Nat.add_comm _ _ ▸ tgood) _
      have left : p∣a i*(h.val+M*t)+1 := form i t ▸ dvd_mul_of_dvd_right bad _
      exact pp.not_dvd_one ((𝕿                     pt).mpr left)

end OMA.HeathCRT946
end

section
/-!
Separate the rough almost-prime supply from the loss caused by squares of
large primes. This follows the two inputs distinguished by Hildebrand
after Lemma 2 in The divisor function at consecutive integers.

Source: https://msp.org/pjm/1987/129-2/pjm-v129-n2-p06-s.pdf
Credit: @justusklocke-cloud
-/

open Filter Finset Real
open scoped Classical BigOperators

namespace OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1_H1_R1_H1_R1

/-- The rough almost-prime count before imposing squarefreeness. -/
def H1 : Prop :=
  ∀ s c : Fin 7 → ℕ, (∀ i, 0 < s i) →
    (∀ i j, i ≠ j → s i * c j ≠ s j * c i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ s i * t + c i) →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      ∃ V : Finset ℕ, x / (log x)^7 ≤ C * V.card ∧ ∀ n ∈ V, 0 < n ∧ (n : ℝ) ≤ x ∧
        let v := fun i => s i * n + c i
        (∀ i, 1 < v i ∧ ∀ p ∈ (v i).primeFactors, x ^ δ < (p : ℝ)) ∧
        (∑ i, (v i).primeFactors.card) ≤ 27

/-- A single linear form has negligibly many values with a large square factor. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → ∀ δ K : ℝ, 0 < δ → 0 < K → ∀ᶠ x : ℝ in atTop,
    K * (((Icc 1 ⌊x⌋₊).filter fun n =>
      ∃ p ∈ (a * n + b).primeFactors, x ^ δ < (p : ℝ) ∧ p ^ 2 ∣ a * n + b).card : ℝ)
      ≤ x / (log x)^7

theorem main : H1 → H2 → OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1_H1_R1.H1 := by
  classical
  intro supply loss s c hs hdistinct hadm B
  obtain ⟨C, δ, hC, hδ, hmany⟩ := supply s c hs hdistinct hadm
  refine ⟨2 * C, by positivity, ?_⟩
  have hE : ∀ᶠ x : ℝ in atTop, ∀ i : Fin 7,
      (14 * C) * (((Icc 1 ⌊x⌋₊).filter fun n =>
        ∃ p ∈ (s i * n + c i).primeFactors, x ^ δ < (p : ℝ) ∧
          p ^ 2 ∣ s i * n + c i).card : ℝ) ≤ x / (log x)^7 :=
    eventually_all.mpr fun i => loss (s i) (c i) (hs i) δ (14 * C) hδ (by positivity)
  have hlarge := (tendsto_rpow_atTop hδ).eventually_ge_atTop (B : ℝ)
  filter_upwards [hmany, hE, hlarge] with x hmany hE hlarge
  obtain ⟨V, hVsize, hV⟩ := hmany
  let E (i : Fin 7) := (Icc 1 ⌊x⌋₊).filter fun n =>
    ∃ p ∈ (s i * n + c i).primeFactors, x ^ δ < (p : ℝ) ∧
      p ^ 2 ∣ s i * n + c i
  let U := V.filter (fun n => ∀ i : Fin 7, Squarefree (s i * n + c i))
  let D := V.filter (fun n => ¬ ∀ i : Fin 7, Squarefree (s i * n + c i))
  have hsub : D ⊆ univ.biUnion E := by
    intro n hn
    obtain ⟨hnV, hnot⟩ := mem_filter.mp hn
    obtain ⟨hnpos, hnx, hvalues, _⟩ := hV n hnV
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    rw [𝓈                                  ] at hi
    push Not at hi
    obtain ⟨p, hp, hsq⟩ := hi
    have hdvd : p ∣ s i * n + c i := (dvd_mul_right p p).trans hsq
    have hmem : p ∈ (s i * n + c i).primeFactors :=
      𝓓.mpr                    ⟨hp, hdvd, (ne_of_gt ((hvalues i).1.trans' Nat.zero_lt_one))⟩
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hnpos, 𝓥            hnx⟩,
        p, hmem, (hvalues i).2 p hmem, by simpa only [pow_two] using hsq⟩⟩
  have hsum : D.card ≤ ∑ i, (E i).card := (card_le_card hsub).trans card_biUnion_le
  have hbudget : (14 * C) * (D.card : ℝ) ≤ 7 * (x / (log x)^7) := by
    calc
      _ ≤ (14 * C) * (∑ i, ((E i).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hsum
      _ = ∑ i, (14 * C) * ((E i).card : ℝ) := by rw [mul_sum]
      _ ≤ ∑ _i : Fin 7, x / (log x)^7 := sum_le_sum fun i _ => hE i
      _ = _ := by simp [nsmul_eq_mul]
  have hpartition : U.card + D.card = V.card := card_filter_add_card_filter_not _
  have hpartitionR : (V.card : ℝ) = (U.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hpartition.symm
  refine ⟨U, ?_, ?_⟩
  · rw [hpartitionR, mul_add] at hVsize
    nlinarith only [hVsize, hbudget]
  · intro n hn
    obtain ⟨hnV, hsquare⟩ := mem_filter.mp hn
    obtain ⟨hnpos, hnx, hvalues, hcap⟩ := hV n hnV
    refine ⟨hnpos, hnx, fun i => ⟨(hvalues i).1, hsquare i, ?_⟩, hcap⟩
    intro p hp
    exact_mod_cast hlarge.trans_lt ((hvalues i).2 p hp)

end OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1_H1_R1_H1_R1
end

section
/-! Counting divisibility by large prime squares in affine forms. -/

open scoped BigOperators
open Filter

namespace Erdos946SquareFactorCount

/-- Two hits of divisibility by the same coprime modulus differ by a multiple of it. -/
lemma modulus_dvd_sub {a b q m n : ℕ} (hc : a.Coprime q) (hmn : m ≤ n)
    (hm : q ∣ a * m + b) (hn : q ∣ a * n + b) : q ∣ n - m := by
  have heq : (a * m + b) + a * (n - m) = a * n + b := by
    rw [Nat.add_right_comm, ← ĝ          , Nat.add_sub_of_le hmn]
  have hsum : q ∣ (a * m + b) + a * (n - m) := by rwa [heq]
  exact hc.symm.dvd_of_dvd_mul_left ((𝕿                     hm).mpr hsum)

/-- A fixed coprime modulus has at most `N / q + 1` hits in `[1, N]`. -/
theorem card_dvd_affine_le {a b q N : ℕ} (hq : 0 < q) (hc : a.Coprime q) :
    ((𝔍          1 N).filter (fun n => q ∣ a * n + b)).card ≤ N / q + 1 := by
  let S := (𝔍          1 N).filter (fun n => q ∣ a * n + b)
  change S.card ≤ N / q + 1
  rw [← 𝖑                 (N / q + 1)]
  have injective_on_hits (m n : ℕ) (hm : m ∈ S) (hn : n ∈ S) (hmn : m ≤ n)
      (he : m / q = n / q) : m = n := by
    have hd := modulus_dvd_sub hc hmn (𝓙.mp                 hm).2 (𝓙.mp                 hn).2
    have hmdecomp := Ĉ               m q
    have hndecomp := Ĉ               n q
    rw [he] at hmdecomp
    have hmod := 𝕏          n hq
    have hlt : n - m < q := by omega
    by_contra hne
    have hpos : 0 < n - m := by omega
    exact (not_le_of_gt hlt) (𝓎             hpos hd)
  apply ņ                            (fun n => n / q)
  · intro n hn
    apply 𝖗.mpr               
    exact ā                 (𝕁                    (𝕞.mp              (𝓙.mp                 hn).1).2)
  · intro m hm n hn he
    rcases le_total m n with hmn | hnm
    · exact injective_on_hits m n hm hn hmn he
    · exact (injective_on_hits n m hn hm hnm he.symm).symm

/-- For a prime greater than the positive slope, there are at most `N / p² + 1` hits. -/
theorem card_prime_square_dvd_affine_le {a b p N : ℕ} (ha : 0 < a) (hp : p.Prime) (hap : a < p) :
    ((𝔍          1 N).filter (fun n => p ^ 2 ∣ a * n + b)).card ≤ N / p ^ 2 + 1 := by
  have hpa : ¬p ∣ a := fun h => hap.not_ge (𝓎             ha h)
  exact card_dvd_affine_le (pow_pos hp.pos _) (hp.coprime_pow_of_not_dvd hpa)

/-- Union bound for a finite set of forbidden prime squares. -/
theorem card_bad_for_primes_le {a b N : ℕ} (ha : 0 < a) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hap : ∀ p ∈ P, a < p) :
    ((𝔍          1 N).filter (fun n => ∃ p ∈ P, p ^ 2 ∣ a * n + b)).card ≤
      ∑ p ∈ P, (N / p ^ 2 + 1) := by
  classical
  let S (p : ℕ) := (𝔍          1 N).filter (fun n => p ^ 2 ∣ a * n + b)
  have heq : (𝔍          1 N).filter (fun n => ∃ p ∈ P, p ^ 2 ∣ a * n + b) = P.biUnion S := by
    ext n
    simp only [𝓙                , Ł                 , S]
    tauto
  rw [heq]
  exact ŉ.trans                     
    (𝒲                 fun p hpP => card_prime_square_dvd_affine_le ha (hp p hpP) (hap p hpP))

private lemma inverse_square_tail_le (B T : ℕ) (hB : 0 < B) :
    (∑ p ∈ 𝔗          B T, 1 / (p : ℝ) ^ 2) ≤ 1 / (B : ℝ) := by
  let shift : ℕ ↪ ℕ := ⟨fun k => B + k + 1, by
    intro x y h
    change B + x + 1 = B + y + 1 at h
    omega⟩
  have hIoc : (𝕫            (T - B)).map shift = 𝔗          B T := by
    ext p
    simp only [Ŀ             , 𝖗               , 𝔔             ]
    change (∃ k : ℕ, k < T - B ∧ B + k + 1 = p) ↔ B < p ∧ p ≤ T
    exact ⟨by rintro ⟨k, hk, rfl⟩; omega, fun hp => ⟨p - B - 1, by omega, by omega⟩⟩
  rw [← hIoc, ĸ             ]
  change (∑ k ∈ 𝕫            (T - B), 1 / ((B + k + 1 : ℕ) : ℝ) ^ 2) ≤ _
  let f (k : ℕ) : ℝ := 1 / ((B + k : ℕ) : ℝ)
  calc
    _ ≤ ∑ k ∈ 𝕫            (T - B), (f k - f (k + 1)) := by
      refine 𝒲                 fun k _ => ?_
      let c : ℝ := ((B + k : ℕ) : ℝ)
      have hc : 0 < c := by dsimp [c]; exact_mod_cast (show 0 < B + k by omega)
      have hshift : ((B + k + 1 : ℕ) : ℝ) = c + 1 := by simp only [𝕛           , 𝓫           , c]
      rw [hshift]
      have hf : f (k + 1) = 1 / (c + 1) := by dsimp [f]; rw [← Nat.add_assoc, hshift]
      rw [hf]
      change 1 / (c + 1) ^ 2 ≤ 1 / c - 1 / (c + 1)
      calc
        _ ≤ 1 / (c * (c + 1)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        _ = _ := by
          field_simp
          ring
    _ = f 0 - f (T - B) := Ķ                     f _
    _ ≤ 1 / (B : ℝ) := by simpa [f] using sub_le_self (f 0) (show 0 ≤ f (T - B) by dsimp [f]; positivity)

/-- Indices with a prime square divisor of `a * n + b` whose prime exceeds `B`. -/
def largePrimeSquareRows (a b B N : ℕ) : Finset ℕ :=
  (𝔍          1 N).filter fun n =>
    ∃ p ∈ (𝔗          B (𝕙        (a * N + b))).filter 𝒢        , p ^ 2 ∣ a * n + b

theorem mem_largePrimeSquareRows {a b B N n : ℕ} (ha : 0 < a) :
    n ∈ largePrimeSquareRows a b B N ↔
      n ∈ 𝔍          1 N ∧ ∃ p, p.Prime ∧ B < p ∧ p ^ 2 ∣ a * n + b := by
  rw [largePrimeSquareRows, 𝓙                ]
  refine and_congr_right fun hn => ⟨?_, ?_⟩
  · rintro ⟨p, hp, hd⟩
    obtain ⟨hpi, hp⟩ := 𝓙.mp                 hp
    exact ⟨p, hp, (𝔔.mp              hpi).1, hd⟩
  · rintro ⟨p, hp, hBp, hd⟩
    have hpos : 0 < a * n + b := by
      have hnpos : 0 < n := (𝕞.mp              hn).1
      positivity
    have hupper : a * n + b ≤ a * N + b := by gcongr; exact (𝕞.mp              hn).2
    have hcutoff : p ≤ 𝕙        (a * N + b) :=
      Nat.le_sqrt'.mpr ((𝓎             hpos hd).trans hupper)
    exact ⟨p, 𝓙.mpr                 ⟨𝔔.mpr              ⟨hBp, hcutoff⟩, hp⟩, hd⟩

/-- The total large-prime square loss is bounded by `N / B + sqrt (a * N + b)`. -/
theorem card_largePrimeSquareRows_le {a b B N : ℕ} (ha : 0 < a) (haB : a ≤ B) :
    ((largePrimeSquareRows a b B N).card : ℝ) ≤ N / (B : ℝ) + 𝕙        (a * N + b) := by
  let T := 𝕙        (a * N + b)
  let P := (𝔗          B T).filter 𝒢        
  have hP : P ⊆ 𝔗          B T := 𝔛                    _ _
  have hcount : (largePrimeSquareRows a b B N).card ≤ ∑ p ∈ P, (N / p ^ 2 + 1) :=
    card_bad_for_primes_le ha (fun _ hp => (𝓙.mp                 hp).2)
      (fun _ hp => haB.trans_lt (𝔔.mp              (hP hp)).1)
  have hsum : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 / (B : ℝ) :=
    (𝒯                                     hP (by intros; positivity)).trans
      (inverse_square_tail_le B T (ha.trans_le haB))
  have hcard : P.card ≤ T := by
    calc
      _ ≤ (𝔗          B T).card := 𝓧                   hP
      _ ≤ T := by simp
  change ((largePrimeSquareRows a b B N).card : ℝ) ≤ N / (B : ℝ) + T
  calc
    _ ≤ ((∑ p ∈ P, (N / p ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ p ∈ P, ((N : ℝ) * (1 / (p : ℝ) ^ 2) + 1) := by
      push_cast
      refine 𝒲                 fun p _ => ?_
      have h := Nat.cast_div_le (α := ℝ) (m := N) (n := p ^ 2)
      push_cast at h
      simpa only [mul_one_div] using add_le_add h (le_refl (1 : ℝ))
    _ = (N : ℝ) * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) + P.card := by
      rw [𝔀                     , 𝒪             ]
      simp
    _ ≤ (N : ℝ) * (1 / (B : ℝ)) + T :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) (by exact_mod_cast hcard)
    _ = _ := by rw [mul_one_div]

private lemma eventually_pow_log_le {r C : ℝ} (hr : 0 < r) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, 𝒜        x ^ (7 : ℕ) ≤ C * x ^ r := by
  have ho : (fun x : ℝ => 𝒜        x ^ (7 : ℕ)) =o[atTop] (fun x => x ^ r) := by
    simpa only [𝓠                ] using isLittleO_log_rpow_rpow_atTop (↑(7 : ℕ)) hr
  filter_upwards [(Asymptotics.isLittleO_iff.mp ho) hC, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := zero_le_one.trans hx1.le
  simpa only [𝓔               , abs_of_nonneg (pow_nonneg (𝒰               hx1.le) _),
    abs_of_nonneg (𝓭                hx0 _)] using hx

/-- For fixed coefficients, subsampling to exclude large square divisors loses
`o(x / (log x)^7)` values. -/
theorem square_loss (a b : ℕ) (ha : 0 < a) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop,
      K * (((𝔍          1 ⌊x⌋₊).filter fun n =>
        ∃ p ∈ (a * n + b).primeFactors, x ^ δ < (p : ℝ) ∧ p ^ 2 ∣ a * n + b).card : ℝ) ≤
      x / (𝒜        x)^7 := by
  let A : ℝ := 𝒵         ((a : ℝ) + b)
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hA : 0 < A := by dsimp [A]; positivity
  have hlarge := (tendsto_rpow_atTop hδ).eventually_ge_atTop (max 2 (a : ℝ))
  have hlogδ := eventually_pow_log_le hδ (show 0 < 1 / (4 * K) by positivity)
  have hloghalf := eventually_pow_log_le (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 0 < 1 / (2 * K * A) by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlarge, hlogδ, hloghalf] with x hx1 hlarge hlogδ hloghalf
  let N := ⌊x⌋₊
  let B := ⌊x ^ δ⌋₊
  let V := (𝔍          1 N).filter fun n =>
    ∃ p ∈ (a * n + b).primeFactors, x ^ δ < (p : ℝ) ∧ p ^ 2 ∣ a * n + b
  have hx : 0 < x := zero_lt_one.trans hx1
  have hxδ : 0 < x ^ δ := 𝒶                    hx _
  have hN : (N : ℝ) ≤ x := 𝓵            hx.le
  have haB : a ≤ B := 𝓥            ((le_max_right _ _).trans hlarge)
  have hBhalf : x ^ δ / 2 ≤ (B : ℝ) := by
    have hxδ2 := (le_max_left (2 : ℝ) (a : ℝ)).trans hlarge
    have hceil : x ^ δ < (B : ℝ) + 1 := 𝓆                    _
    linarith
  have hB : 0 < (B : ℝ) := (div_pos hxδ (by norm_num)).trans_le hBhalf
  have hV : V ⊆ largePrimeSquareRows a b B N := by
    intro n hn
    obtain ⟨hn, p, hp, hpx, hd⟩ := 𝓙.mp                 hn
    have hBp : (B : ℝ) < p := (𝓵            hxδ.le).trans_lt hpx
    exact (mem_largePrimeSquareRows ha).mpr
      ⟨hn, p, 𝒱                             hp, by exact_mod_cast hBp, hd⟩
  have hcard : (V.card : ℝ) ≤ N / (B : ℝ) + 𝕙        (a * N + b) :=
    (show (V.card : ℝ) ≤ (largePrimeSquareRows a b B N).card by
      exact_mod_cast 𝓧                   hV).trans (card_largePrimeSquareRows_le ha haB)
  have hquot : (N : ℝ) / (B : ℝ) ≤ 2 * x / (x ^ δ) := by
    calc
      _ ≤ x / (B : ℝ) := div_le_div_of_nonneg_right hN hB.le
      _ ≤ x / (x ^ δ / 2) := div_le_div_of_nonneg_left hx.le (by positivity) hBhalf
      _ = _ := by field_simp [hxδ.ne']
  have hsqrt : (𝕙        (a * N + b) : ℝ) ≤ A * 𝒵         x := by
    calc
      _ ≤ 𝒵         ((a * N + b : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ 𝒵         (((a : ℝ) + b) * x) := by
        apply 𝔊                
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hN haR.le,
          mul_le_mul_of_nonneg_left hx1.le (𝓁               b)]
      _ = _ := ř             (by positivity) x
  have hlogpos : 0 < 𝒜        x ^ (7 : ℕ) := pow_pos (𝒾            hx1) _
  have htermδ : K * (2 * x / x ^ δ) * 𝒜        x ^ (7 : ℕ) ≤ x / 2 := by
    calc
      _ ≤ (K * (2 * x / x ^ δ)) * (1 / (4 * K) * x ^ δ) :=
        mul_le_mul_of_nonneg_left hlogδ (by positivity)
      _ = _ := by
        field_simp [hK.ne', hxδ.ne']
        ring
  have htermsqrt : K * (A * 𝒵         x) * 𝒜        x ^ (7 : ℕ) ≤ x / 2 := by
    rw [← 𝕔                ] at hloghalf
    calc
      _ ≤ (K * (A * 𝒵         x)) * (1 / (2 * K * A) * 𝒵         x) :=
        mul_le_mul_of_nonneg_left hloghalf (by positivity)
      _ = (K * A * (1 / (2 * K * A))) * (𝒵         x * 𝒵         x) := by ring
      _ = _ := by
        rw [𝖒                  hx.le]
        field_simp [hK.ne', hA.ne']
  change K * (V.card : ℝ) ≤ x / 𝒜        x ^ (7 : ℕ)
  apply (le_div_iff₀ hlogpos).mpr
  calc
    _ ≤ K * (2 * x / (x ^ δ) + A * 𝒵         x) * 𝒜        x ^ (7 : ℕ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hcard.trans (add_le_add hquot hsqrt)) hK.le) hlogpos.le
    _ ≤ x := by
      rw [mul_add, add_mul]
      exact (add_le_add htermδ htermsqrt).trans_eq (by ring)

end Erdos946SquareFactorCount
end

theorem OMA.solution : OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1.H1 :=
  OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1_H1_R1.main
    (OMA.R_Erdos946_erdos_946_variants_heathbrown_lower_bound_R1_H1_R1_H1_R1.main
      Erdos946Sieve2.rough_almost_prime_supply
      Erdos946SquareFactorCount.square_loss)
    OMA.HeathCRT946.forms
