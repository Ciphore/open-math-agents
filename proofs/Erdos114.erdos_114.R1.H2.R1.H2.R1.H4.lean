import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1
open Complex renaming exp → 𝒞,ofReal_injective → 𝓀,norm_real → 𝓂,norm_exp_ofReal_mul_I → 𝓃,star_def → 𝓠,ofRealCLM → 𝓦,conj_ofReal → 𝓩,exp_add → 𝓯,ofReal_im → 𝓴,exp_mul_I → 𝓵,mul_im → 𝓸,exp_nat_mul → 𝓿,ofReal_sin → 𝔂,ofReal_cos → 𝔃,norm_I → 𝔊,conj_I → 𝔍,ofReal_re → 𝔏,ext → 𝔙,contDiff_exp → 𝔛,ofReal_zero → 𝕁,norm_ofNat → 𝕌,I_re → 𝕏,I_im → 𝕐,sub_conj → 𝕖,continuous_ofReal → 𝕩,abs_im_le_norm → 𝕲,norm_natCast → 𝕷,ofReal_prod → 𝕾,im → 𝖀,exp_zero → 𝖈,conj_im → 𝖍,mul_re → 𝖑,im_sum → 𝖒,add_re → 𝖓,add_im → 𝖔,sub_im → Ĳ,ofReal_mul → Ĵ,exp_sum → ĵ,exp_ofReal_mul_I_im → Ķ,exp_conj → ķ,continuous_im → ĸ,abs_re_le_norm → Ĺ
open ENNReal renaming ofReal → 𝒶,ofReal_ne_top → 𝔷,ofReal_pos → 𝕆,ofReal_add → 𝕊,ofReal_le_ofReal → 𝕫,toReal_ofReal → 𝕵,toReal_mono → 𝕽,toReal_sum → Ī,toReal_strict_mono → ī,sum_ne_top → Ĭ,ofReal_toReal → ĭ,ofReal_lt_top → Į,ofReal_le_ofReal_iff → į,le_of_add_le_add_right → İ,add_lt_add → ı
open Finset renaming range → 𝒢,mem_range → 𝒪,sum_congr → 𝒬,Icc → 𝒰,mem_filter → 𝒱,mem_univ → 𝒸,mem_Icc → 𝒹,sum_le_sum → 𝓒,sum_eq_zero → 𝓢,sum_mul → 𝓫,mul_sum → 𝓬,sum_sub_distrib → 𝓮,sum_range_succ → 𝓶,sum_bij → 𝔑,prod_congr → 𝔒,univ → 𝔜,sum_eq_single → 𝔞,card_le_card → 𝔢,mem_coe → 𝔨,sum_nonneg → 𝔮,prod_mul_distrib → 𝔲,sum_add_distrib → 𝔵,mem_image → 𝕛,card_image_of_injective → 𝕝,sum_filter_of_ne → 𝕱,sum_range_succ' → 𝕴,single_le_sum → 𝕼,finite_toSet → 𝖁,sum_const → 𝖋,card_univ → 𝖌,sum_comm → 𝖏,card_bij → 𝖐,min'_le → 𝖙,sum_neg_distrib → Ľ,sum_lt_sum_of_nonempty → ľ,sum_ite_eq' → Ŀ,sum_filter_add_sum_filter_not → ŀ,sum_filter → Ł,prod_const → ł,prod_compl_mul_prod → Ń,orderEmbOfFin_mem → ń,min'_mem → Ņ,mem_of_mem_erase → ņ,measurable_sum → Ň,max'_mem → ň,le_max' → ŉ,exists_subset_card_eq → Ŋ,exists_min_image → ŋ,card_pos → Ō,card_erase_of_mem → ō,add_sum_erase → Ŏ,abs_sum_le_sum_abs → ŏ
open Function renaming Injective → 𝔁,iterate_succ_apply' → 𝔡,uncurry → 𝖃,support → Ĩ,comp_apply → ĩ
open Int renaming lt_floor_add_one → 𝖆,floor_le → ă,floor → ą
open Matrix renaming exists_mulVec_eq_zero_iff → 𝕕,map_apply → 𝖊,mulVec → 𝖛,transpose_apply → ĺ,transpose → Ļ,det_transpose → ļ
open Multiset renaming map_cons → 𝒵,mem_toFinset → 𝒻,induction_on → 𝓁,mem_cons_of_mem → 𝓅,prod_cons → 𝓇,mem_map → 𝓛,sum_cons → 𝓲,mem_cons_self → 𝔉,prod_pos → 𝔫,map_map → 𝔯,mem_filter → 𝔾,toFinset_card_le → 𝕥,filter_add_not → 𝕪,filter_filter → 𝕯,prod_nonneg → 𝕳,count_pos → 𝕺,card_cons → 𝕻,card → 𝖎,toFinset_sum_count_eq → ė,toFinset_card_of_nodup → Ę,sum_zero → ę,prod_eq_zero_iff → Ě,nodup_iff_count_le_one → ě,map_zero → Ĝ,map_coe → ĝ,filter_zero → Ğ,filter_map → ğ,filter_le → Ġ,filter_cons → ġ,count_filter_of_pos → Ģ,count_filter_of_neg → ģ,card_zero → Ĥ,card_map → ĥ,card_le_card → Ħ,card_add → ħ
open Nat renaming cast_nonneg → 𝓚,cast_ne_zero → 𝓣,descFactorial_pos → 𝓹,mul_le_mul_left → 𝔩,cast_pos → 𝔪,sub_add_cancel → 𝔭,mul_one → 𝕃,mul_le_mul → 𝕄,cast_sub → 𝕞,cast_one → 𝕟,card_fin → 𝕠,lt_succ_of_le → 𝕡,cast_zero → 𝕶,floor → 𝕸,choose_zero_right → 𝖂,le_of_lt_succ → 𝖘,choose_self → 𝖝,cast_add → Ă,cast_le → Ą
open Polynomial renaming derivative → 𝒩,coeff_eq_zero_of_natDegree_lt → 𝒲,coeff_zero → 𝒳,mem_roots → 𝒴,finsetSum_coeff → 𝒽,coeff_C_mul_X_pow → 𝒿,natDegree_comp_le → 𝓆,derivative_X → 𝓈,evalRingHom → 𝓋,leadingCoeff_ne_zero → 𝓌,derivative_sub → 𝓍,natDegree_sum_le_of_forall_le → 𝓎,natDegree_C_mul_le → 𝓐,derivative_C → 𝓑,coeff_C_mul → 𝓓,natDegree_C_mul_X_pow_le → 𝓖,coeff_iterate_derivative → 𝓗,derivative_comp → 𝓜,natDegree_eq_of_le_of_coeff_ne_zero → 𝓥,leadingCoeff → 𝓨,eval_multiset_prod → 𝓪,natDegree_add_le → 𝓰,derivative_C_mul → 𝓱,pow_comp → 𝓺,eval_map → 𝓻,eval → 𝓽,natDegree_derivative_le → 𝔀,X_comp → 𝔄,map_ne_zero → 𝔅,card_roots' → 𝔇,coeff_map → 𝔔,eval_eq_sum_range → 𝔘,mul_comp → 𝔚,coeff_derivative → 𝔟,derivative_mul → 𝔣,derivative_map → 𝔤,funext → 𝔥,C_comp → 𝔦,natDegree_map_eq_of_injective → 𝔳,natDegree_iterate_derivative → 𝔴,as_sum_range_C_mul_X_pow → 𝔹,le_rootMultiplicity_iff → 𝕀,eval_eq_sum_range' → 𝕒,natDegree_X_sub_C → 𝕓,natDegree_X_add_C → 𝕔,natDegree_pow_le → 𝕗,natDegree_mul_le → 𝕘,coeff_X_pow_mul' → 𝕙,coe_evalRingHom → 𝕜,dvd_iff_isRoot → 𝕢,derivative_add → 𝕣,map_injective → 𝕤,count_roots → 𝕨,coeff_sub → 𝕭,coeff_add → 𝕮,sum_comp → 𝕰,C_pow → 𝕹,roots_map_of_injective_of_card_eq_natDegree → Ć,natDegree_sub_le → ć,natDegree_map_le → Ĉ,monic_X_add_C → ĉ,map_map → Ċ,induction_on' → ċ,eval_prod → Č,eval_finsetSum → č,derivative_pow → Ď,deriv → ď,coeff_zero_eq_eval_zero → Đ,as_sum_range' → đ,add_comp → Ē,IsRoot → Ĕ,C_mul_X_pow_eq_monomial → ĕ
open Real renaming log → 𝒥,arctan → 𝒦,sin → 𝒯,pi_pos → 𝓉,norm_eq_abs → 𝓊,exp → 𝓏,sqrt → 𝓔,sin_pos_of_pos_of_lt_pi → 𝓙,log_le_log → 𝓧,arctan_mono → 𝓭,volume_Icc → 𝓳,arctan_neg → 𝔈,hasDerivAt_arctan → 𝔓,log_div → 𝔧,arctan_lt_pi_div_two → 𝔰,continuous_arctan → 𝔸,cos → 𝕂,sin_int_mul_pi → 𝕍,log_neg_eq_log → 𝕎,exp_pos → 𝕚,volume_Ioo → 𝕦,arctan_pos → 𝕧,log_le_sub_one_of_pos → 𝕬,exp_one_lt_d9 → 𝖉,exp_nat_mul → 𝖖,arctan_zero → 𝖗,volume_Ioc → 𝖚,pi_gt_d2 → 𝖟,log_abs → Ā,exp_log → ā,volume_real_Ioo_of_le → Ő,volume_real_Ioc_of_le → ő,volume_real_Icc_of_le → Œ,sqrt_sq_eq_abs → œ,sqrt_pos → Ŕ,sqrt_div → ŕ,sin_sub → Ŗ,sin_neg → ŗ,sin_le_one → Ř,sin_eq_zero_iff → ř,sin_arctan → Ś,sin_add_pi_div_two → ś,sin_add_int_mul_pi → Ŝ,pi_lt_d2 → ŝ,neg_pi_div_two_lt_arctan → Ş,log_pow → ş,log_mul → Š
open Set renaming ncard_eq_toFinset_card → 𝒾,indicator_of_notMem → 𝓘,ncard_range_of_injective → 𝓷,indicator_of_mem → 𝓾,ncard_le_ncard → 𝔎,mem_ofPred_eq → 𝔖,inter_subset_right → 𝔗,range → 𝔬,right_mem_Icc → 𝔱,left_mem_Icc → 𝔶,mem_univ → 𝕿,univ → 𝖄,mem_Icc → 𝖅,ofPred_forall → 𝖕,mem_iUnion → 𝖞
open Set.Finite renaming mem_toFinset → 𝒷


/-!
# Proof of Erdos114.erdos_114.R1.H2.R1.H2.R1.H4 (Two-Height Parallel-Slice Recovery Bound)

We prove `OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.H4` (`LargeLowPartDerivative`, Zhang Section 7):
for `n ≥ 256`, `2 ≤ k`, `256 * k ≤ 33 * n`, a centered monic polynomial `G` of degree `n` with
real-axis slice deficit `≤ 4/5`, `k`-th derivative roots `ξ` with `∑ ‖ξ_i‖ < 229/100`, and high
part `T` satisfying `‖T(w)‖ ≤ 500 * (23/48)^n` on `‖w‖ ≤ 23/48`, the low-degree remainder
`Q = G - T` satisfies `‖Q'(z)‖ ≤ n * (19/20)^(n - 1) * exp(-46/5) / 4` on `‖z‖ ≤ 19/20`.

The proof proceeds in seven self-contained steps:
1. Complexified slice polynomials `slicePolyC`, `slicePolyR`, and iterated-derivative identity.
2. Uniform compact support of the slice deficit in `h`, Borel measurability of root counts via
   compact projections, Sylvester-matrix finiteness of repeated-root heights (`D = 1`), and
   averaging + pigeonhole selection of an angle `θ` and two zero-deficit heights `h₁, h₂` in
   `[3/100, 33/200]` (or `[-33/200, -3/100]`) with `1/(900k) ≤ h₁ - h₂ ≤ 9/(200k)`.
3. Real-rooted Rolle interlacing (`#{roots of p in (-r₁, r₁)} ≥ #{roots of p^(k) in (-r₁, r₁)} - k`).
4. Explicit AM-GM phase-variation lower bound via IVT on the continuous `arctan` phase lift of
   `p^(k)`, showing `p` has at least `k` distinct real roots in `(-7/50, 7/50)`.
5. Polynomial Rouche theorem (via logarithmic-derivative circle integrals) and Cartan log-average
   over `[7/50, 377/1200]`, bounding `‖P_{Q, h}(w)‖ ≤ 500 * (23/48)^n * 53^(k - 1)` on `‖w‖ ≤ 61/50`.
6. Exact polynomial finite-difference derivative inversion via `f'(u) = 1 - (1 - e^u)^d`.
7. Central-difference cancellation between `h₁` and `h₂` and elementary exponential closing.
-/

namespace OMA.Erdos114H4

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal Real

/- ## Section 1: Conjugated and Complexified Slice Polynomials -/

noncomputable def polyConj (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

lemma polyConj_eval (p : ℂ[X]) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  unfold polyConj
  rw [𝓻                  ]
  have h1 : Polynomial.eval₂ (starRingEnd ℂ) z p =
      (starRingEnd ℂ) (p.eval ((starRingEnd ℂ) z)) := by
    induction p using ċ                        with
    | add p q hp hq => simp [eval₂_add, eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [eval₂_monomial, eval_monomial, map_mul, map_pow, RingHomCompTriple.comp_apply]
      congr 1
  simpa using h1

lemma polyConj_natDegree_le (p : ℂ[X]) : (polyConj p).natDegree ≤ p.natDegree :=
  Ĉ                          

lemma polyConj_derivative (p : ℂ[X]) :
    (polyConj p).derivative = polyConj p.derivative := by
  unfold polyConj
  exact 𝔤                         p (starRingEnd ℂ)

noncomputable def rotPoly (G : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  G.comp (C (𝒞           ((θ : ℂ) * Complex.I)) * X)

lemma rotPoly_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).eval z = G.eval (𝒞           ((θ : ℂ) * Complex.I) * z) := by
  simp [rotPoly, eval_comp]

lemma rotPoly_natDegree_le (G : ℂ[X]) (θ : ℝ) : (rotPoly G θ).natDegree ≤ G.natDegree := by
  unfold rotPoly
  calc (G.comp (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).natDegree
      ≤ G.natDegree * (C (𝒞           ((θ : ℂ) * Complex.I)) * X).natDegree :=
        𝓆                           
    _ ≤ G.natDegree * 1 := by
        apply 𝔩                  
        exact (𝓐                             _ _).trans (by simp)
    _ = G.natDegree := 𝕃           _

lemma rotPoly_derivative_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).derivative.eval z =
      𝒞           ((θ : ℂ) * Complex.I) * G.derivative.eval (𝒞           ((θ : ℂ) * Complex.I) * z) := by
  unfold rotPoly
  rw [𝓜                         , eval_mul, eval_comp]
  simp only [𝓱                          , 𝓈                      , mul_one, eval_C, eval_mul, eval_X]

noncomputable def slicePolyC (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  C ((2 * Complex.I)⁻¹) *
    ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I)) -
      (polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I)))

lemma slicePolyC_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (slicePolyC G θ h).eval w =
      (G.eval (𝒞           ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) -
        star (G.eval (𝒞           ((θ : ℂ) * Complex.I) * (star w + (h : ℂ) * Complex.I)))) /
        (2 * Complex.I) := by
  unfold slicePolyC
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, rotPoly_eval, polyConj_eval,
    div_eq_inv_mul]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  simp [star_sub, star_mul, 𝓩                  , 𝔍             ]
  ring

lemma slicePolyC_eval_real (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyC G θ h).eval (x : ℂ) =
      ((G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℂ) := by
  rw [slicePolyC_eval]
  have hstar : star (x : ℂ) = (x : ℂ) := 𝓩                   x
  rw [hstar]
  set z := G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have him : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    rw [𝓠               , 𝕖               ]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2I]
    push_cast; ring
  exact him.symm

lemma slicePolyC_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).natDegree ≤ G.natDegree := by
  unfold slicePolyC
  refine (𝓐                             _ _).trans ?_
  refine (ć                           _ _).trans ?_
  apply max_le
  · calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
        ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
          𝓆                           
      _ ≤ G.natDegree * 1 := by
          apply 𝕄              (rotPoly_natDegree_le G θ)
          rw [𝕔                           ]
      _ = G.natDegree := 𝕃           _
  · calc ((polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I))).natDegree
        ≤ (polyConj (rotPoly G θ)).natDegree * (X - C ((h : ℂ) * Complex.I)).natDegree :=
          𝓆                           
      _ ≤ G.natDegree * 1 := by
          apply 𝕄              ((polyConj_natDegree_le _).trans (rotPoly_natDegree_le G θ))
          rw [𝕓                           ]
      _ = G.natDegree := 𝕃           _

lemma slicePolyC_add (G₁ G₂ : ℂ[X]) (θ h : ℝ) :
    slicePolyC (G₁ + G₂) θ h = slicePolyC G₁ θ h + slicePolyC G₂ θ h := by
  apply 𝔥                
  intro w
  simp only [eval_add, slicePolyC_eval, star_add]
  ring

noncomputable def slicePolyR (G : ℂ[X]) (θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ 𝒢            (G.natDegree + 1),
    C (((slicePolyC G θ h).coeff j).re) * X ^ j

lemma slicePolyC_coeff_im_zero (G : ℂ[X]) (θ h : ℝ) (j : ℕ) :
    ((slicePolyC G θ h).coeff j).im = 0 := by
  have hconj : polyConj (slicePolyC G θ h) = slicePolyC G θ h := by
    apply 𝔥                
    intro w
    rw [polyConj_eval, slicePolyC_eval, slicePolyC_eval]
    simp only [star_div₀, star_sub, star_mul, star_star]
    simp only [𝓠               , map_ofNat, 𝔍             ]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, 𝔔                   ] at hc
  have him := congrArg 𝖀          hc
  simp only [𝖍              ] at him
  linarith

lemma slicePolyR_map (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).map (algebraMap ℝ ℂ) = slicePolyC G θ h := by
  ext j
  rw [𝔔                   ]
  unfold slicePolyR
  rw [𝒽                         ]
  simp only [𝒿                           ]
  by_cases hj : j < G.natDegree + 1
  · rw [𝔞                    j]
    · simp only [↓reduceIte]
      apply 𝔙          
      · simp
      · simp [slicePolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (𝒪.mpr                hj) hnot
  · rw [𝓢                 ]
    · simp only [map_zero]
      symm
      exact 𝒲                                       
        (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
    · intro b hb
      have hb' : b < G.natDegree + 1 := 𝒪.mp                hb
      simp [show j ≠ b by omega]

lemma slicePolyR_eval (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyR G θ h).eval x =
      (G.eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((slicePolyR G θ h).eval x : ℝ) : ℂ) = (slicePolyC G θ h).eval (x : ℂ) := by
    rw [← slicePolyR_map G θ h, 𝓻                  ]
    simpa using (Polynomial.hom_eval₂ (slicePolyR G θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [slicePolyC_eval_real] at h1
  exact 𝓀                        h1

lemma slicePolyR_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).natDegree ≤ G.natDegree := by
  have h1 := slicePolyR_map G θ h
  rw [← 𝔳                                        (algebraMap ℝ ℂ).injective, h1]
  exact slicePolyC_natDegree_le G θ h

lemma slicePolyR_leading_coeff {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (θ h : ℝ) :
    (slicePolyR G θ h).coeff n = 𝒯        ((n : ℝ) * θ) := by
  have hmap := congrArg (fun p : ℂ[X] => p.coeff n) (slicePolyR_map G θ h)
  rw [𝔔                   ] at hmap
  have h1 : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (slicePolyC G θ h).coeff n := by
    simpa using hmap
  -- Compute coeff n of rotPoly G θ
  have hrot_coeff : (rotPoly G θ).coeff n = 𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    unfold rotPoly
    have hG_split : G = X ^ n + ∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j := by
      conv_lhs => rw [𝔹                                   G]
      rw [hdG, 𝓶                    , ← hdG, hG.coeff_natDegree, map_one, one_mul, add_comm]
    rw [hG_split, Ē                  , 𝓺                  , 𝔄                ,
      𝕮                   , mul_pow, ← 𝕹               , 𝒿                           ]
    simp only [↓reduceIte]
    have hlow : ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
        (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).natDegree < n ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · left
        have hsum_deg : (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree < n := by
          have hle_nm1 : (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree ≤ n - 1 :=
            𝓎                                        _ _ fun j hj =>
              (𝓖                                   _ _).trans (by have := 𝒪.mp                hj; omega)
          omega
        calc ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
              (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).natDegree
            ≤ (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree *
                (C (𝒞           ((θ : ℂ) * Complex.I)) * X).natDegree :=
              𝓆                           
          _ ≤ (∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).natDegree * 1 := by
              apply 𝔩                  
              exact (𝓐                             _ _).trans (by simp)
          _ < n := by simpa using hsum_deg
    have hzero : ((∑ j ∈ 𝒢            n, C (G.coeff j) * X ^ j).comp
        (C (𝒞           ((θ : ℂ) * Complex.I)) * X)).coeff n = 0 := by
      rcases hlow with hlt | rfl
      · exact 𝒲                                        hlt
      · simp
    rw [hzero, add_zero, ← 𝓿                  ]
    congr 1; ring
  -- Shift by ± C (h * I) preserves the top coeff n for a polynomial of degree ≤ n
  have hshift_coeff : ∀ (P : ℂ[X]) (a : ℂ), P.natDegree ≤ n →
      (P.comp (X + C a)).coeff n = P.coeff n := by
    intro P a hPn
    conv_lhs => rw [𝔹                                   P]
    rw [𝕰                  , 𝒽                         ]
    have hle : P.natDegree + 1 ≤ n + 1 := Nat.add_le_add_right hPn 1
    by_cases hlt : P.natDegree < n
    · rw [𝓢                 , 𝒲                                        hlt]
      intro j hj
      have hjlt : j < n := lt_of_lt_of_le (𝒪.mp                hj) (𝖘                 (by omega))
      rw [𝔚                  , 𝔦                , 𝓺                  , 𝔄                ]
      apply 𝒲                                       
      calc (C (P.coeff j) * (X + C a) ^ j).natDegree
          ≤ ((X + C a) ^ j).natDegree := 𝓐                             _ _
        _ ≤ j * (X + C a).natDegree := 𝕗                          
        _ ≤ j * 1 := 𝔩                   j ((𝓰                           _ _).trans (by simp))
        _ < n := by omega
    · have heq : P.natDegree = n := by omega
      rw [heq, 𝓶                    ]
      have hsum0 : ∑ x ∈ 𝒢            n, ((C (P.coeff x) * X ^ x).comp (X + C a)).coeff n = 0 := by
        apply 𝓢                 
        intro j hj
        have hjlt : j < n := 𝒪.mp                hj
        rw [𝔚                  , 𝔦                , 𝓺                  , 𝔄                ]
        apply 𝒲                                       
        calc (C (P.coeff j) * (X + C a) ^ j).natDegree
            ≤ ((X + C a) ^ j).natDegree := 𝓐                             _ _
          _ ≤ j * (X + C a).natDegree := 𝕗                          
          _ ≤ j * 1 := 𝔩                   j ((𝓰                           _ _).trans (by simp))
          _ < n := by omega
      rw [hsum0, zero_add, 𝔚                  , 𝔦                , 𝓺                  ,
        𝔄                , 𝓓                     ]
      have hmon : (X + C a).Monic := ĉ                        a
      have hpow_mon : ((X + C a) ^ n).Monic := hmon.pow n
      have hpow_deg : ((X + C a) ^ n).natDegree = n := by
        rw [hmon.natDegree_pow, 𝕔                           , mul_one]
      have hcn : ((X + C a) ^ n).coeff n = 1 := by
        simpa [hpow_deg] using hpow_mon.coeff_natDegree
      rw [hcn, mul_one]
  have hrot_deg : (rotPoly G θ).natDegree ≤ n := (rotPoly_natDegree_le G θ).trans hdG.le
  have hc1 := hshift_coeff (rotPoly G θ) ((h : ℂ) * Complex.I) hrot_deg
  have hc2 := hshift_coeff (polyConj (rotPoly G θ)) (-((h : ℂ) * Complex.I))
    ((polyConj_natDegree_le _).trans hrot_deg)
  have hsub_eq : X - C ((h : ℂ) * Complex.I) = X + C (-((h : ℂ) * Complex.I)) := by
    simp [sub_eq_add_neg]
  rw [slicePolyC, 𝓓                     , 𝕭                   , hsub_eq, hc1, hc2] at h1
  have hpc : (polyConj (rotPoly G θ)).coeff n = star ((rotPoly G θ).coeff n) := by
    simp [polyConj]
  rw [hpc, hrot_coeff] at h1
  have hsin : (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) -
      star (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I))) =
      2 * Complex.I * (𝒯        ((n : ℝ) * θ) : ℂ) := by
    rw [𝓠               , 𝕖               ]
    have him : (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I)).im = 𝒯        ((n : ℝ) * θ) := by
      have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Ķ                          ]
    rw [him]
    push_cast; ring
  rw [hsin] at h1
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have h1' : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (𝒯        ((n : ℝ) * θ) : ℂ) := by
    rw [h1]
    field_simp [h2I]
  exact 𝓀                        h1'

lemma slicePolyR_natDegree_eq {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    {θ : ℝ} (hsin : 𝒯        ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    (slicePolyR G θ h).natDegree = n := by
  apply 𝓥                                             
  · exact (slicePolyR_natDegree_le G θ h).trans hdG.le
  · rw [slicePolyR_leading_coeff G hG hdG θ h]; exact hsin

lemma slicePolyC_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).derivative =
      slicePolyC (C (𝒞           ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply 𝔥                
  intro w
  unfold slicePolyC
  rw [𝓱                          , 𝓍                        ,
    𝓜                         , 𝓜                         ]
  have hst : star (w - (h : ℂ) * Complex.I) = star w + (h : ℂ) * Complex.I := by
    simp [star_sub, star_mul, 𝓩                  , 𝔍             ]; ring
  simp only [𝕣                        , 𝓍                        , 𝓈                      ,
    𝓑                      , add_zero, sub_zero, eval_mul, eval_C, eval_sub, eval_comp,
    eval_add, eval_X, one_mul, polyConj_derivative, rotPoly_derivative_eval,
    polyConj_eval, rotPoly_eval, hst]

lemma slicePolyR_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).derivative =
      slicePolyR (C (𝒞           ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply 𝕤                        (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [← 𝔤                        , slicePolyR_map, slicePolyC_derivative, ← slicePolyR_map]

lemma slicePolyR_iterate_derivative (G : ℂ[X]) (θ h : ℝ) :
    ∀ k : ℕ, (𝒩                    ^[k] (slicePolyR G θ h)) =
      slicePolyR (C (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I)) * (𝒩                    ^[k] G)) θ h := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝔡                           , ih, slicePolyR_derivative]
    congr 1
    rw [𝓱                          , ← mul_assoc, ← C_mul, ← 𝓯              ,
      𝔡                           ]
    congr 2
    push_cast; ring

lemma slicePolyR_iterate_derivative_eval (G : ℂ[X]) (θ h : ℝ) (k : ℕ) (x : ℝ) :
    ((𝒩                    ^[k] (slicePolyR G θ h))).eval x =
      (𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) *
        (𝒩                    ^[k] G).eval (𝒞           ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [slicePolyR_iterate_derivative, slicePolyR_eval]
  simp [eval_mul, eval_C]

/- ## Section 2: Uniform Compact Support, Measurability, Sylvester Finiteness, and Height Selection -/

lemma real_poly_roots_card_le (p : ℝ[X]) (hp : p ≠ 0) :
    ({x : ℝ | p.eval x = 0}).Finite ∧ ({x : ℝ | p.eval x = 0}).ncard ≤ p.natDegree := by
  have hfin : ({x : ℝ | p.eval x = 0}).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [𝔨             , 𝒻                    , 𝒴                    hp]
    exact hx
  refine ⟨hfin, ?_⟩
  rw [𝒾                          _ hfin]
  calc (hfin.toFinset).card ≤ p.roots.toFinset.card := by
        apply 𝔢                  
        intro x hx
        rw [𝒷                      ] at hx
        rw [𝒻                    , 𝒴                    hp]
        exact hx
    _ ≤ p.roots.card := 𝕥                         _
    _ ≤ p.natDegree := 𝔇                      p

lemma setIntegral_lt_of_ae_lt {s : Set ℝ} (hs_pos : 0 < volume s)
    {f g : ℝ → ℝ} (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hlt : ∀ᵐ x ∂volume.restrict s, f x < g x) :
    (∫ x in s, f x) < ∫ x in s, g x := by
  have hsub : 0 < ∫ x in s, (g x - f x) := by
    have hnn : 0 ≤ᵐ[volume.restrict s] fun x => g x - f x := hlt.mono fun _ hx => sub_nonneg.mpr hx.le
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hg.sub hf)]
    have hsupp : Ĩ                (fun x => g x - f x) =ᵐ[volume.restrict s] 𝖄        := by
      filter_upwards [hlt] with x hx
      exact propext (iff_true_intro (sub_ne_zero.mpr hx.ne'))
    rw [measure_congr hsupp, Measure.restrict_apply_univ]
    exact hs_pos
  rw [integral_sub hg hf] at hsub
  linarith

/-- If a real polynomial `p` of degree `n ≥ 1` has `n` sign-alternating points `t_0 < ... < t_{n-1}`
plus matching leading sign, or simply `n + 1` strictly increasing points where `p` alternates signs,
then `p` has `n` distinct real roots. -/
lemma real_poly_n_roots_of_sign_changes {n : ℕ} (hn : 1 ≤ n) (p : ℝ[X]) (hdeg : p.natDegree = n)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hsign : ∀ i : Fin n, p.eval (t i.castSucc) * p.eval (t i.succ) < 0) :
    ({x : ℝ | p.eval x = 0}).ncard = n := by
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hroot : ∀ i : Fin n, ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), p.eval x = 0 := by
    intro i
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (t i.castSucc) (t i.succ)) :=
      p.continuous.continuousOn
    have hprod := hsign i
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hprod)) with h1 | h1
    · have h2 : 0 < p.eval (t i.succ) := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.castSucc)) (p.eval (t i.succ)) := ⟨h1.le, h2.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
    · have h2 : p.eval (t i.succ) < 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.succ)) (p.eval (t i.castSucc)) := ⟨h2.le, h1.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
  choose r hrIoo hr0 using hroot
  have hinj : 𝔁                  r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t i.succ ≤ t j.castSucc := ht.monotone (by
        change i.val + 1 ≤ j.val; exact hlt)
      linarith [(hrIoo i).2, (hrIoo j).1]
    · have hle : t j.succ ≤ t i.castSucc := ht.monotone (by
        change j.val + 1 ≤ i.val; exact hgt)
      linarith [(hrIoo j).2, (hrIoo i).1]
  have hle : ({x : ℝ | p.eval x = 0}).ncard ≤ n := by
    rw [← hdeg]; exact (real_poly_roots_card_le p hp0).2
  have hge : n ≤ ({x : ℝ | p.eval x = 0}).ncard := by
    have hsub : 𝔬         r ⊆ {x : ℝ | p.eval x = 0} := by
      rintro _ ⟨i, rfl⟩; exact hr0 i
    have hcard_range : (𝔬         r).ncard = n := by
      rw [𝓷                            hinj, 𝕠           ]
    rw [← hcard_range]
    exact 𝔎                  hsub (real_poly_roots_card_le p hp0).1
  exact le_antisymm hle hge

/-- Uniform compact support in `h`: for monic `G` of degree `n ≥ 1`, let
`R₀ = 2 + ∑ j < n, ‖G.coeff j‖`. Whenever `sin (n * θ) ≠ 0` and `|h| ≥ R₀`,
`slicePolyR G θ h` has `n` distinct real roots. -/
lemma slicePolyR_uniform_full_roots {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {θ : ℝ} (hsin : 𝒯        ((n : ℝ) * θ) ≠ 0) {h : ℝ}
    (hh : 2 + ∑ j ∈ 𝒢            n, ‖G.coeff j‖ ≤ |h|) :
    ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard = n := by
  -- Use n+1 angles α_k in (0, π) where sin(nθ + nα) alternates sign!
  -- Wait: if sin(nθ) ≠ 0, choose an offset φ ∈ (0, π) with n*θ ≡ φ (mod π) or directly find
  -- k₀ ∈ ℤ such that k₀ * π < n * θ < (k₀ + 1) * π.
  -- For j = 0..n-1, let β_j = ((k₀ + j) * π + π / 2 - n * θ) / n!
  -- Check: for j = 0..n-1, β_j ∈ (0, π)?Wait:
  --   k₀*π + π/2 - n*θ could be negative if n*θ > k₀*π + π/2!
  -- Instead, let m₀ = ⌊(n*θ - π/2) / π⌋ + 1 = ⌈(n*θ - π/2) / π⌉ (or strictly > n*θ - π/2):
  -- Actually: let m₀ = Int.floor ((n * θ) / π)!
  -- Then m₀ * π < n * θ < (m₀ + 1) * π (strict since sin(n*θ) ≠ 0!).
  -- Set γ_j = (m₀ + 1 + j) * π - π / 2? Check:
  --   For j = 0: γ_0 = m₀*π + π/2. Could be < n*θ!
  -- Set m₁ = Int.floor ((n * θ) / π - 1 / 2) + 1:
  --   Then n*θ - π/2 < m₁*π ≤ n*θ + π/2, i.e., n*θ < (m₁ + 1/2)*π ≤ n*θ + π!
  -- Better: let m₁ = Int.floor ((n * θ) / π + 1 / 2):
  --   Then m₁*π - π/2 ≤ n*θ < m₁*π + π/2.
  --   So for j = 0..n-1, ψ_j := (m₁ + j) * π + π/2 satisfies:
  --     0 < ψ_0 - n*θ ≤ π, and for j = n - 1: ψ_{n-1} - n*θ = (ψ_0 - n*θ) + (n - 1)*π ≤ n*π!
  --   If ψ_0 - n*θ < π, ALL n angles α_j = (ψ_j - n*θ) / n lie STRICTLY in (0, π)!
  --   If ψ_0 - n*θ = π, then n*θ = (m₁ - 1/2)*π, so sin(n*θ) = ±1, and the n-1 angles
  --     α_j = (j + 1) * π / n (j = 0..n-2) give sin(n*θ + n*α_j) = (-1)^{j+1} * sin(n*θ)
  --     AND we take two extreme points ±X_big for the two ends!
  -- EVEN SIMPLER: ALWAYS take the n-1 interior rays + two extreme points ±X_big?!
  -- Wait: if sin(nθ + nα_j) = (-1)^j * s for j = 0..n-1, AND we add ONE extra extreme point
  -- (either -X_big or +X_big), let's check both cases in one uniform way:
  -- For ANY real polynomial p of degree n with leading coeff L = sin(nθ) ≠ 0:
  --   for X_big huge, sign(p(X_big)) = sign(L) and sign(p(-X_big)) = (-1)^n * sign(L)!
  -- And on (0, π), as α increases from 0 to π, x(α) = h * cot(α) runs from +∞ to -∞ (if h > 0)
  -- or -∞ to +∞ (if h < 0)!
  -- Specifically, pick ANY n - 1 or n angles in (0, π):
  -- Let m₀ := Int.floor ((n : ℝ) * θ / Real.pi).
  -- Since sin(n*θ) ≠ 0, m₀ * π < n * θ < (m₀ + 1) * π!
  -- Look at the n-1 points α_j := ((m₀ + 1 + j) * π - n * θ) / n? No, sin = 0 there!
  -- Look at the n-1 midpoints where sin = ±1:
  --   At α = 0+: n*θ ∈ (m₀*π, (m₀+1)*π), so sign(sin(n*θ)) = (-1)^{m₀}!
  --   At α_j := ((m₀ + 1 + j) * π + π / 2 - n * θ) / n for j = 0, ..., n - 2:
  --     Check 0 < α_j < π:
  --       Numerator for j = 0: (m₀ + 1)*π + π/2 - n*θ > π/2 > 0!
  --       Numerator for j = n - 2: (m₀ + n - 1)*π + π/2 - n*θ < (n - 1)*π + π/2 < n*π!
  --     AND sin(n*θ + n*α_j) = sin((m₀ + 1 + j)*π + π/2) = (-1)^{m₀ + 1 + j}!
  --   At α = π-: n*θ + n*π ∈ ((m₀ + n)*π, (m₀ + n + 1)*π), sign = (-1)^{m₀ + n}!
  -- CHECK ALL n + 1 SIGNS FROM α = 0+ THROUGH α_0, ..., α_{n-2} TO α = π-!!
  --   α = 0+   : (-1)^{m₀}
  --   α_0      : (-1)^{m₀ + 1}
  --   α_1      : (-1)^{m₀ + 2}
  --   ...
  --   α_{n-2}  : (-1)^{m₀ + n - 1}
  --   α = π-   : (-1)^{m₀ + n}
  -- EVERY SINGLE CONSECUTIVE PAIR HAS OPPOSITE SIGN, FOR EVERY SINGLE θ WITH sin(n*θ) ≠ 0, ZERO CASE SPLIT!!
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝔪.mpr            (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := 𝓉          
  have hh_pos : 0 < |h| := by
    have : 0 ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j‖ := 𝔮                 fun _ _ => norm_nonneg _
    linarith
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  -- Core estimate: for any z = e^{iθ}(x + ih) with |z| ≥ R₀, |G(z) - z^n| < |z|^n
  have htail : ∀ z : ℂ, 2 + ∑ j ∈ 𝒢            n, ‖G.coeff j‖ ≤ ‖z‖ →
      ‖G.eval z - z ^ n‖ < ‖z‖ ^ n := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := by
      have : 0 ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j‖ := 𝔮                 fun _ _ => norm_nonneg _
      linarith
    have hsplit : G.eval z - z ^ n = ∑ j ∈ 𝒢            n, G.coeff j * z ^ j := by
      conv_lhs => rw [𝔘                           ]
      rw [hdG, 𝓶                    , ← hdG, hG.coeff_natDegree, one_mul, add_sub_cancel_right]
    rw [hsplit]
    calc ‖∑ j ∈ 𝒢            n, G.coeff j * z ^ j‖
        ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ 𝒢            n, ‖G.coeff j‖ * ‖z‖ ^ j := by
          apply 𝒬                rfl; intro j _; rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j‖ * ‖z‖ ^ (n - 1) := by
          apply 𝓒                ; intro j hj
          have hjle : j ≤ n - 1 := by have := 𝒪.mp                hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hjle) (norm_nonneg _)
      _ = (∑ j ∈ 𝒢            n, ‖G.coeff j‖) * ‖z‖ ^ (n - 1) := (𝓫              _ _ _).symm
      _ < ‖z‖ * ‖z‖ ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = ‖z‖ ^ n := by rw [← pow_succ', show n - 1 + 1 = n by omega]
  -- Define m₀ = floor(n*θ / π)
  let m₀ : ℤ := ą         ((n : ℝ) * θ / Real.pi)
  have hm₀_le : (m₀ : ℝ) * Real.pi ≤ (n : ℝ) * θ := by
    have := ă            ((n : ℝ) * θ / Real.pi)
    exact (le_div_iff₀ hpi_pos).mp this
  have hm₀_lt : (m₀ : ℝ) * Real.pi < (n : ℝ) * θ := by
    refine lt_of_le_of_ne hm₀_le ?_
    intro heq
    apply hsin
    rw [← heq, 𝕍                  ]
  have hm₀_hi : (n : ℝ) * θ < ((m₀ : ℝ) + 1) * Real.pi := by
    have := 𝖆                    ((n : ℝ) * θ / Real.pi)
    exact (div_lt_iff₀ hpi_pos).mp this
  -- Define the n-1 interior angles α_j ∈ (0, π)
  let α : Fin (n - 1) → ℝ := fun j =>
    (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 - (n : ℝ) * θ) / (n : ℝ)
  have hα_pos : ∀ j : Fin (n - 1), 0 < α j := by
    intro j
    apply div_pos _ hn_pos
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := 𝓚               _
    push_cast
    nlinarith
  have hα_lt_pi : ∀ j : Fin (n - 1), α j < Real.pi := by
    intro j
    rw [div_lt_iff₀ hn_pos]
    have hjle : (j : ℝ) ≤ (n : ℝ) - 2 := by
      have : j.val + 1 ≤ n - 1 := j.isLt
      have : (j.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show j.val + 2 ≤ n by omega)
      linarith
    push_cast
    nlinarith
  have hα_mono : StrictMono α := by
    intro i j hij
    apply div_lt_div_of_pos_right _ hn_pos
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    push_cast
    nlinarith
  -- At x_j = |h| * cot(α_j) (if h > 0) or -|h| * cot(α_j) (if h < 0), check sign of slicePolyR!
  -- Wait: for h > 0, x + i*h = (h / sin α) * e^{i α} when x = h * cos α / sin α!
  -- For h < 0, x + i*h = (-h / sin α) * e^{-i α} when x = (-h) * cos α / sin α?
  -- Wait: better! If h < 0, set x = h * cos α / sin α = -|h| * cot α:
  --   x + i*h = (|h| / sin α) * (-cos α - i sin α) = (|h| / sin α) * e^{i(α + π)}!
  --   So (x + i*h)^n = (|h| / sin α)^n * e^{i n α} * (-1)^n!
  --   That multiplies ALL signs by (-1)^n — which STILL alternates!
  --   AND as α increases in (0, π), cot(α) strictly decreases!
  --   So if h > 0, h * cot(α) strictly decreases; if h < 0, h * cot(α) strictly increases!
  let xpt : Fin (n - 1) → ℝ := fun j => h * (𝕂        (α j) / 𝒯        (α j))
  have hxpt_sign : ∀ j : Fin (n - 1),
      0 < (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) *
        (slicePolyR G θ h).eval (xpt j) := by
    intro j
    have hsinα : 0 < 𝒯        (α j) := 𝓙                            (hα_pos j) (hα_lt_pi j)
    let r : ℝ := |h| / 𝒯        (α j)
    have hr_pos : 0 < r := div_pos hh_pos hsinα
    have hr_ge : 2 + ∑ k ∈ 𝒢            n, ‖G.coeff k‖ ≤ r := by
      have hs1 : 𝒯        (α j) ≤ 1 := Ř               _
      exact hh.trans (le_div_iff₀ hsinα |>.mpr (mul_le_of_le_one_right hh_pos.le hs1))
    set z : ℂ := 𝒞           ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)
    have hz_eq : z = (if h < 0 then (-1 : ℂ) else 1) * (r : ℂ) *
        𝒞           (((θ + α j : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z, xpt, r]
      have hfactor : ((h * (𝕂        (α j) / 𝒯        (α j)) : ℝ) : ℂ) + (h : ℂ) * Complex.I =
          (if h < 0 then (-1 : ℂ) else 1) * ((|h| / 𝒯        (α j) : ℝ) : ℂ) *
            𝒞           ((α j : ℂ) * Complex.I) := by
        have hsne : (𝒯        (α j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinα.ne'
        split_ifs with hneg
        · rw [abs_of_neg hneg]; push_cast
          rw [𝓵                , ← 𝔃                 , ← 𝔂                 ]
          field_simp [hsne]
        · rw [abs_of_nonneg (not_lt.mp hneg)]; push_cast
          rw [𝓵                , ← 𝔃                 , ← 𝔂                 ]
          field_simp [hsne]
      rw [hfactor]
      have hexp : 𝒞           ((θ : ℂ) * Complex.I) * 𝒞           ((α j : ℂ) * Complex.I) =
          𝒞           (((θ + α j : ℝ) : ℂ) * Complex.I) := by
        rw [← 𝓯              ]; congr 1; push_cast; ring
      linear_combination ((if h < 0 then (-1 : ℂ) else 1) * ((|h| / 𝒯        (α j) : ℝ) : ℂ)) * hexp
    have hz_norm : ‖z‖ = r := by
      rw [hz_eq, norm_mul, norm_mul, 𝓃                            , mul_one,
        𝓂                , 𝓊               , abs_of_pos hr_pos]
      split_ifs <;> simp
    have hzn_im : (z ^ n).im =
        (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) * r ^ n := by
      rw [hz_eq, mul_pow, mul_pow, ← 𝓿                  ]
      have hang : (n : ℂ) * (((θ + α j : ℝ) : ℂ) * Complex.I) =
          ((((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]
        push_cast
        have hne : (n : ℂ) ≠ 0 := 𝓣.mpr                (by omega)
        field_simp [hne]
        ring
      rw [hang, 𝓵                , ← 𝔃                 , ← 𝔂                 ]
      have hsin_val : 𝒯        (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) =
          (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
        rw [ś                      , Real.cos_int_mul_pi]
      have hcos_val : 𝕂        (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two, 𝕍                  , neg_zero]
      rw [hcos_val, hsin_val, 𝕁                  , zero_add]
      split_ifs with hneg
      · have heq : ((-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            (-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              ((((-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, 𝓸             , 𝔏                , 𝓴                , 𝕏           , 𝕐           ]
          ring
        rw [heq]; ring
      · simp only [one_pow, one_mul, pow_zero]
        have heq : ((r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              (((r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, 𝓸             , 𝔏                , 𝓴                , 𝕏           , 𝕐           ]
          ring
        rw [heq]; ring
    have hdiff : |(slicePolyR G θ h).eval (xpt j) - (z ^ n).im| < r ^ n := by
      rw [slicePolyR_eval]
      change |(G.eval z).im - (z ^ n).im| < r ^ n
      rw [← Ĳ             ]
      calc |(G.eval z - z ^ n).im| ≤ ‖G.eval z - z ^ n‖ := 𝕲                      _
        _ < ‖z‖ ^ n := htail z (by rw [hz_norm]; exact hr_ge)
        _ = r ^ n := by rw [hz_norm]
    set sg : ℝ := (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))
    have hsg_sq : sg * sg = 1 := by
      dsimp only [sg]
      have h1 : ((-1 : ℝ) ^ (if h < 0 then n else 0)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h2 : ((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      nlinarith
    have hsg_abs : |sg| = 1 := by
      have : |sg| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg sg]
    have hprod_diff : |sg * (slicePolyR G θ h).eval (xpt j) - r ^ n| < r ^ n := by
      have heq : sg * (slicePolyR G θ h).eval (xpt j) - r ^ n =
          sg * ((slicePolyR G θ h).eval (xpt j) - (z ^ n).im) := by
        have hzn' : (z ^ n).im = sg * r ^ n := hzn_im
        rw [hzn']
        calc sg * (slicePolyR G θ h).eval (xpt j) - r ^ n
            = sg * (slicePolyR G θ h).eval (xpt j) - (sg * sg) * r ^ n := by rw [hsg_sq, one_mul]
          _ = sg * ((slicePolyR G θ h).eval (xpt j) - sg * r ^ n) := by ring
      rw [heq, abs_mul, hsg_abs, one_mul]
      exact hdiff
    linarith [(abs_lt.mp hprod_diff).1]
  -- Also find a huge X > max |xpt j| where slicePolyR(±X) has the leading-term sign!
  let p := slicePolyR G θ h
  have hp_deg : p.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h
  have hp_lead : p.leadingCoeff = 𝒯        ((n : ℝ) * θ) := by
    rw [𝓨                      , hp_deg, slicePolyR_leading_coeff G hG hdG θ h]
  have hlead_sign : 0 < (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) := by
    have h1 : 𝒯        ((n : ℝ) * θ) = (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) := by
      have : (n : ℝ) * θ = ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) + (m₀ : ℝ) * Real.pi := by ring
      conv_lhs => rw [this]
      rw [Ŝ                      , mul_comm]
    rw [h1, ← mul_assoc]
    have hsq : ((-1 : ℝ) ^ m₀) * ((-1 : ℝ) ^ m₀) = 1 := by
      have : ((-1 : ℝ) ^ m₀) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      nlinarith
    rw [hsq, one_mul]
    exact 𝓙                            (by linarith) (by linarith)
  -- Pick X large enough that X > |xpt j| for all j, and leading term dominates at ±X!
  let M_pts : ℝ := 1 + ∑ j : Fin (n - 1), |xpt j|
  have hM_pts : ∀ j : Fin (n - 1), |xpt j| < M_pts := by
    intro j
    have hle : |xpt j| ≤ ∑ i : Fin (n - 1), |xpt i| :=
      𝕼                    (f := fun i => |xpt i|) (fun _ _ => abs_nonneg _) (𝒸               j)
    linarith
  let X : ℝ := max M_pts (1 + (1 + ∑ j ∈ 𝒢            n, |p.coeff j|) / |𝒯        ((n : ℝ) * θ)|)
  have hX_gt : ∀ j : Fin (n - 1), |xpt j| < X := fun j => lt_of_lt_of_le (hM_pts j) (le_max_left _ _)
  have hX_pos : 1 ≤ X := le_trans (by
    have : 0 ≤ ∑ j : Fin (n - 1), |xpt j| := 𝔮                 fun _ _ => abs_nonneg _
    linarith) (le_max_left _ _)
  have hX_dom : ∀ u : ℝ, |u| = X → |p.eval u - 𝒯        ((n : ℝ) * θ) * u ^ n| <
      |𝒯        ((n : ℝ) * θ)| * X ^ n := by
    intro u hu
    have hsplit : p.eval u - 𝒯        ((n : ℝ) * θ) * u ^ n =
        ∑ j ∈ 𝒢            n, p.coeff j * u ^ j := by
      conv_lhs =>
        arg 1
        rw [𝔘                           , hp_deg, 𝓶                    ,
          ← hp_deg, ← 𝓨                      , hp_lead, hp_deg]
      ring
    rw [hsplit]
    have hX_bd : (1 + ∑ j ∈ 𝒢            n, |p.coeff j|) / |𝒯        ((n : ℝ) * θ)| < X := by
      have := le_max_right M_pts
        (1 + (1 + ∑ j ∈ 𝒢            n, |p.coeff j|) / |𝒯        ((n : ℝ) * θ)|)
      linarith
    have hsin_pos : 0 < |𝒯        ((n : ℝ) * θ)| := abs_pos.mpr hsin
    have hmul : 1 + ∑ j ∈ 𝒢            n, |p.coeff j| < |𝒯        ((n : ℝ) * θ)| * X := by
      rw [div_lt_iff₀ hsin_pos] at hX_bd; linarith
    calc |∑ j ∈ 𝒢            n, p.coeff j * u ^ j|
        ≤ ∑ j ∈ 𝒢            n, |p.coeff j * u ^ j| := ŏ                         _ _
      _ = ∑ j ∈ 𝒢            n, |p.coeff j| * X ^ j := by
          apply 𝒬                rfl; intro j _; rw [abs_mul, abs_pow, hu]
      _ ≤ ∑ j ∈ 𝒢            n, |p.coeff j| * X ^ (n - 1) := by
          apply 𝓒                ; intro j hj
          have hjle : j ≤ n - 1 := by have := 𝒪.mp                hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX_pos hjle) (abs_nonneg _)
      _ = (∑ j ∈ 𝒢            n, |p.coeff j|) * X ^ (n - 1) := (𝓫              _ _ _).symm
      _ < (|𝒯        ((n : ℝ) * θ)| * X) * X ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = |𝒯        ((n : ℝ) * θ)| * X ^ n := by
          rw [mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  have hp_posX : 0 < (-1 : ℝ) ^ m₀ * p.eval X := by
    have hd := hX_dom X (abs_of_pos (by linarith))
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have h1 : |(-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (p.eval X - 𝒯        ((n : ℝ) * θ) * X ^ n) := by ring
      rw [heq, abs_mul, hsm, one_mul]
      have habs : |𝒯        ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith [(abs_lt.mp h1).1]
  have hp_negX : 0 < (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) := by
    have hd := hX_dom (-X) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have hsn : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have hneg_pow : (-X) ^ n = (-1 : ℝ) ^ n * X ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
    have hsqn : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : |(-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
        (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
          (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * (p.eval (-X) - 𝒯        ((n : ℝ) * θ) * (-X) ^ n) := by
        rw [hneg_pow]; linear_combination (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) * X ^ n * hsqn
      rw [heq, abs_mul, abs_mul, hsm, hsn, one_mul, one_mul]
      have habs : |𝒯        ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * 𝒯        ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith only [(abs_lt.mp h1).1]
  -- Assemble the n + 1 strictly increasing points t : Fin (n + 1) → ℝ!
  have hcot_anti : StrictAnti (fun j : Fin (n - 1) => 𝕂        (α j) / 𝒯        (α j)) := by
    intro i j hij
    have hlt := hα_mono hij
    have hi_pos := 𝓙                            (hα_pos i) (hα_lt_pi i)
    have hj_pos := 𝓙                            (hα_pos j) (hα_lt_pi j)
    rw [div_lt_div_iff₀ hj_pos hi_pos]
    have hsub : 𝕂        (α j) * 𝒯        (α i) - 𝕂        (α i) * 𝒯        (α j) =
        -𝒯        (α j - α i) := by
      rw [Ŗ           ]; ring
    have hdiff_pos : 0 < 𝒯        (α j - α i) :=
      𝓙                            (by linarith) (by linarith [hα_pos i, hα_lt_pi j])
    linarith
  rcases lt_or_gt_of_ne hh_ne with hneg | hpos
  · -- h < 0: xpt is strictly INCREASING! Order: -X < xpt 0 < ... < xpt (n-2) < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨i.val - 1, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨j.val - 1, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨i.val - 1, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_neg_left (hcot_anti (show (⟨i.val - 1, by omega⟩ : Fin (n - 1)) <
          ⟨j.val - 1, by omega⟩ by change i.val - 1 < j.val - 1; omega)) hneg
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    -- Sign at t i is (-1)^(m₀ + n + i)!!
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [𝕶            , add_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]
        have heven : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (n : ℤ)) = (-1 : ℝ) ^ m₀ := by
          rw [show m₀ + (n : ℤ) + (n : ℤ) = m₀ + (2 : ℤ) * (n : ℤ) by ring,
            zpow_add₀ (by norm_num), zpow_mul]
          norm_num
        rw [heven]; exact hp_posX
      · have hx := hxpt_sign ⟨r.val - 1, by omega⟩
        rw [if_pos hneg] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) =
            (-1 : ℝ) ^ n * (-1 : ℝ) ^ (m₀ + 1 + ((r.val - 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast (-1 : ℝ) n, ← zpow_add₀ (by norm_num)]
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) + (i.succ : ℤ)) = (m₀ + (n : ℤ) + (i.castSucc : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith
  · -- h > 0: xpt is strictly DECREASING! Order: -X < xpt (n-2) < ... < xpt 0 < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨n - 1 - i.val, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨n - 1 - j.val, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨n - 1 - i.val, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_pos_left (hcot_anti (show (⟨n - 1 - j.val, by omega⟩ : Fin (n - 1)) <
          ⟨n - 1 - i.val, by omega⟩ by change n - 1 - j.val < n - 1 - i.val; omega)) hpos
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [𝕶            , sub_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]; simp only [add_sub_cancel_right]
        exact hp_posX
      · have hx := hxpt_sign ⟨n - 1 - r.val, by omega⟩
        rw [if_neg (not_lt.mpr hpos.le), pow_zero, one_mul] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) =
            (-1 : ℝ) ^ (m₀ + 1 + ((n - 1 - r.val : ℕ) : ℤ)) := by
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) - (i.castSucc : ℤ)) = (m₀ + (n : ℤ) - (i.succ : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith

/-- Borel measurability of root count `y ↦ ({x : ℝ | F y x = 0}).ncard` for continuous `F`
whose zero sets are finite of size `≤ n` (away from a null set, or everywhere on `U`). -/
lemma measurableSet_ncard_ge {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Y → ℝ → ℝ} (hF : Continuous (𝖃                F)) (m : ℕ) :
    MeasurableSet {y : Y | ∃ x : Fin m → ℝ, 𝔁                  x ∧ ∀ i, F y (x i) = 0} := by
  have heq : {y : Y | ∃ x : Fin m → ℝ, 𝔁                  x ∧ ∀ i, F y (x i) = 0} =
      ⋃ (M : ℕ) (q : ℕ), {y : Y | ∃ x : Fin m → ℝ,
        (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
        (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
        ∀ i, F y (x i) = 0} := by
    ext y
    simp only [𝔖                , 𝖞             ]
    constructor
    · rintro ⟨x, hinj, hx0⟩
      -- Choose M ≥ max |x i| and q large enough that 1/(q+1) ≤ min_{i≠j} |x i - x j|
      obtain ⟨M, hM⟩ := exists_nat_gt (∑ i : Fin m, |x i|)
      have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m, i ≠ j → δ ≤ |x i - x j| := by
        by_cases hemp : (𝔜.filter           (fun p : Fin m × Fin m => p.1 ≠ p.2)).Nonempty
        · obtain ⟨p₀, hp₀, hminp⟩ := ŋ                       _ (fun p : Fin m × Fin m => |x p.1 - x p.2|) hemp
          have hpne : p₀.1 ≠ p₀.2 := (𝒱.mp                 hp₀).2
          refine ⟨|x p₀.1 - x p₀.2|, abs_pos.mpr (sub_ne_zero.mpr fun h => hpne (hinj h)), ?_⟩
          intro i j hij
          exact hminp (i, j) (𝒱.mpr                 ⟨𝒸               _, hij⟩)
        · refine ⟨1, zero_lt_one, fun i j hij => absurd ⟨(i, j), 𝒱.mpr                 ⟨𝒸               _, hij⟩⟩ hemp⟩
      obtain ⟨δ, hδpos, hδ⟩ := hmin
      obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
      refine ⟨M, q, x, fun i => ?_, fun i j hij => ?_, hx0⟩
      · have hle : |x i| ≤ ∑ k : Fin m, |x k| :=
          𝕼                    (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (𝒸               i)
        have habs : |x i| ≤ (M : ℝ) := le_trans hle hM.le
        exact abs_le.mp habs
      · have h1 : 1 / ((q : ℝ) + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (q : ℝ) * δ := (div_lt_iff₀ hδpos).mp hq
          nlinarith
        exact h1.trans (hδ i j hij)
    · rintro ⟨M, q, x, _, hsep, hx0⟩
      refine ⟨x, fun i j hij => ?_, hx0⟩
      by_contra hne
      have h1 := hsep i j hne
      rw [hij, sub_self, abs_zero] at h1
      have h2 : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q => ?_
  apply IsClosed.measurableSet
  -- Projection of a closed subset of Y × K onto Y where K = (Icc (-M) M)^m is compact!
  let K : Set (Fin m → ℝ) := Set.pi 𝖄        fun _ => Set.Icc (-(M : ℝ)) (M : ℝ)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let Cset : Set (Y × (Fin m → ℝ)) :=
    {p | p.2 ∈ K ∧ (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|) ∧
      ∀ i : Fin m, F p.1 (p.2 i) = 0}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {p : Y × (Fin m → ℝ) | p.2 ∈ K} :=
      hK.isClosed.preimage continuous_snd
    have h2 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i j : Fin m, i ≠ j →
        (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} := by
      simp only [𝖕                ]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const
        (((continuous_apply i).comp continuous_snd).sub ((continuous_apply j).comp continuous_snd)).abs
    have h3 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i : Fin m, F p.1 (p.2 i) = 0} := by
      simp only [𝖕                ]
      refine isClosed_iInter fun i => ?_
      exact isClosed_eq (hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
        continuous_const
    exact h1.inter (h2.inter h3)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let emb : Y × K → Y × (Fin m → ℝ) := fun p => (p.1, p.2.1)
  have hemb_cont : Continuous emb :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hS_closed : IsClosed (emb ⁻¹' Cset) := hC_closed.preimage hemb_cont
  have hproj : {y : Y | ∃ x : Fin m → ℝ,
      (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
      (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
      ∀ i, F y (x i) = 0} = Prod.fst '' (emb ⁻¹' Cset) := by
    ext y
    constructor
    · rintro ⟨x, h1, h2, h3⟩
      have hxK : x ∈ K := fun i _ => h1 i
      exact ⟨(y, ⟨x, hxK⟩), ⟨hxK, h2, h3⟩, rfl⟩
    · rintro ⟨⟨y', ⟨x, hxK⟩⟩, ⟨_, h2, h3⟩, hfst⟩
      dsimp at hfst; subst hfst
      exact ⟨x, fun i => hxK i (𝕿            i), h2, h3⟩
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ hS_closed

/-- Sylvester-matrix finiteness: for fixed `θ` with `sin(n*θ) ≠ 0`, only finitely many `h ∈ ℝ`
have `slicePolyR G θ h` sharing a root with its derivative (in particular, `D(θ, h) = 1` holds for
only finitely many `h`). -/
lemma slicePolyR_repeated_root_finite {n : ℕ} (hn : 2 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {θ : ℝ} (hsin : 𝒯        ((n : ℝ) * θ) ≠ 0) :
    ({h : ℝ | ∃ x : ℝ, (slicePolyR G θ h).eval x = 0 ∧
      (slicePolyR G θ h).derivative.eval x = 0}).Finite := by
  -- Express coeff j of slicePolyR G θ h as a polynomial c_j(h) ∈ ℝ[X]!
  -- Notice (rotPoly G θ).comp (X + C (h * I)) has coeff j equal to
  --   ∑ r ∈ range (n + 1), (rotPoly G θ).coeff r * (r.choose j) * (h * I)^(r - j).
  -- Its imaginary part is a polynomial in h ∈ ℝ[X]!
  let P : ℂ[X] := rotPoly G θ
  let a : ℕ → ℝ[X] := fun j =>
    ∑ r ∈ 𝒢            (n + 1),
      if j ≤ r then
        C (((P.coeff r * (r.choose j : ℂ) * Complex.I ^ (r - j)).im)) * X ^ (r - j)
      else 0
  have hcoeff_eq : ∀ (h : ℝ) (j : ℕ), (slicePolyR G θ h).coeff j = (a j).eval h := by
    intro h j
    -- Compute both via complex evaluation of (P.comp (X + C (h * I))).coeff j
    have hcomp_coeff : ∀ (Q : ℂ[X]) (u : ℂ), Q.natDegree ≤ n →
        (Q.comp (X + C u)).coeff j =
          ∑ r ∈ 𝒢            (n + 1),
            if j ≤ r then Q.coeff r * (r.choose j : ℂ) * u ^ (r - j) else 0 := by
      intro Q u hQn
      have hQ : Q = ∑ r ∈ 𝒢            (n + 1), C (Q.coeff r) * X ^ r := by
        simpa [ĕ                                 ] using
          đ                        Q (n + 1) (𝕡                 hQn)
      conv_lhs => rw [hQ]
      rw [𝕰                  , 𝒽                         ]
      apply 𝒬                rfl
      intro r _
      rw [𝔚                  , 𝔦                , 𝓺                  , 𝔄                ,
        𝓓                     , add_pow, 𝒽                         ]
      have hterm_coeff : ∀ b : ℕ,
          (X ^ b * C u ^ (r - b) * (r.choose b : ℂ[X])).coeff j =
            if j = b then (r.choose b : ℂ) * u ^ (r - b) else 0 := by
        intro b
        rw [← 𝕹               , show (r.choose b : ℂ[X]) = C (r.choose b : ℂ) by simp,
          mul_assoc, ← C_mul, mul_comm (X ^ b), 𝒿                           ]
        split_ifs <;> ring
      simp_rw [hterm_coeff]
      by_cases hjr : j ≤ r
      · rw [if_pos hjr, 𝔞                    j]
        · rw [if_pos rfl]; ring
        · intro b _ hbj; rw [if_neg (Ne.symm hbj)]
        · intro hnot; exact absurd (𝒪.mpr                (𝕡                 hjr)) hnot
      · rw [if_neg hjr, 𝓢                 , mul_zero]
        intro b hb
        have hbj : j ≠ b := by have := 𝒪.mp                hb; omega
        rw [if_neg hbj]
    have hP_deg : P.natDegree ≤ n := (rotPoly_natDegree_le G θ).trans hdG.le
    have hmap := congrArg (fun q : ℂ[X] => q.coeff j) (slicePolyR_map G θ h)
    rw [𝔔                   ] at hmap
    have hc_im : (slicePolyR G θ h).coeff j = ((P.comp (X + C ((h : ℂ) * Complex.I))).coeff j).im := by
      have hsc : (slicePolyC G θ h).coeff j =
          ((P.comp (X + C ((h : ℂ) * Complex.I))).coeff j -
            star ((P.comp (X + C ((h : ℂ) * Complex.I))).coeff j)) / (2 * Complex.I) := by
        unfold slicePolyC
        rw [𝓓                     , 𝕭                   , div_eq_inv_mul]
        congr 1; congr 1
        -- polyConj P comp (X - C (h*I)) = polyConj (P comp (X + C (h*I)))
        have hcj : (polyConj P).comp (X - C ((h : ℂ) * Complex.I)) =
            polyConj (P.comp (X + C ((h : ℂ) * Complex.I))) := by
          apply 𝔥                ; intro w
          simp only [eval_comp, eval_sub, eval_X, eval_C, polyConj_eval, eval_add,
            star_sub, star_mul, 𝓠               , 𝓩                  , 𝔍             ]
          congr 1; ring
        rw [hcj]; simp [polyConj]
      have h2 : (((slicePolyR G θ h).coeff j : ℝ) : ℂ) =
          (((P.comp (X + C ((h : ℂ) * Complex.I))).coeff j).im : ℂ) := by
        rw [show (((slicePolyR G θ h).coeff j : ℝ) : ℂ) = (slicePolyC G θ h).coeff j by simpa using hmap,
          hsc]
        set z := (P.comp (X + C ((h : ℂ) * Complex.I))).coeff j
        rw [𝓠               , 𝕖               ]
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
        field_simp [h2I]; push_cast; ring
      exact 𝓀                        h2
    rw [hc_im, hcomp_coeff P ((h : ℂ) * Complex.I) hP_deg]
    dsimp only [a]
    rw [č                        , 𝖒             ]
    apply 𝒬                rfl
    intro r _
    split_ifs with hjr
    · rw [mul_pow, eval_mul, eval_C, eval_pow, eval_X]
      have : (P.coeff r * (r.choose j : ℂ) * ((h : ℂ) ^ (r - j) * Complex.I ^ (r - j))).im =
          (P.coeff r * (r.choose j : ℂ) * Complex.I ^ (r - j)).im * h ^ (r - j) := by
        have hre : ((h : ℂ) ^ (r - j)) = ((h ^ (r - j) : ℝ) : ℂ) := by push_cast; rfl
        rw [show P.coeff r * (r.choose j : ℂ) * ((h : ℂ) ^ (r - j) * Complex.I ^ (r - j)) =
            (P.coeff r * (r.choose j : ℂ) * Complex.I ^ (r - j)) * ((h ^ (r - j) : ℝ) : ℂ) by
          rw [← hre]; ring]
        rw [𝓸             , 𝔏                , 𝓴                , mul_zero, zero_add]
      exact this
    · simp
  -- Build the (2n - 1) × (2n - 1) Sylvester matrix M over ℝ[X]
  let m := 2 * n - 1
  have hm_eq : m = 2 * n - 1 := rfl
  let M : Matrix (Fin m) (Fin m) ℝ[X] := fun i j =>
    if i.val < n - 1 then
      -- Row i represents x^{n - 2 - i} * p(x), coeff of x^{2n - 2 - j} is a(n + i - j)
      if j.val ≤ n + i.val ∧ i.val ≤ j.val then a (n + i.val - j.val) else 0
    else
      -- Row (n - 1 + r) represents x^{n - 1 - r} * p'(x), coeff of x^{2n - 2 - j} is (n + r - j) * a(n + r - j)
      let r := i.val - (n - 1)
      if j.val ≤ n - 1 + r ∧ r ≤ j.val then C ((n + r - j.val : ℕ) : ℝ) * a (n + r - j.val) else 0
  let R : ℝ[X] := M.det
  -- Step A: If slicePolyR G θ h and its derivative share a root x, then R.eval h = 0
  have hroot_det : ∀ h : ℝ, (∃ x : ℝ, (slicePolyR G θ h).eval x = 0 ∧
      (slicePolyR G θ h).derivative.eval x = 0) → R.eval h = 0 := by
    rintro h ⟨x, hx0, hxd0⟩
    have hdet_eq : R.eval h = (M.map (𝓋                      h)).det := by
      dsimp only [R]
      exact (RingHom.map_det (𝓋                      h) M)
    rw [hdet_eq]
    -- Right kernel vector v j = x ^ (2*n - 2 - j)
    let v : Fin m → ℝ := fun j => x ^ (2 * n - 2 - j.val)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := congrFun hv0 ⟨2 * n - 2, by omega⟩
      simp [v] at this
    have hMv : (M.map (𝓋                      h)).mulVec v = 0 := by
      ext i
      simp only [𝖛            , dotProduct, 𝖊               , 𝕜                         ,
        Pi.zero_apply, v]
      by_cases hi : i.val < n - 1
      · have hrow : ∀ j : Fin m, M i j =
            if j.val ≤ n + i.val ∧ i.val ≤ j.val then a (n + i.val - j.val) else 0 := fun j => by
          dsimp only [M]; exact if_pos hi
        simp_rw [hrow]
        -- Row i < n - 1: sum over j ∈ [i, i + n] of a(n + i - j)(h) * x^(2n - 2 - j) = x^(n - 2 - i) * p(x)
        have hsum2 : ∑ j : Fin m, (if j.val ≤ n + i.val ∧ i.val ≤ j.val then a (n + i.val - j.val) else 0).eval h *
            x ^ (2 * n - 2 - j.val) = x ^ (n - 2 - i.val) * (slicePolyR G θ h).eval x := by
          rw [← 𝕱                       (p := fun j : Fin m => j.val ≤ n + i.val ∧ i.val ≤ j.val)]
          · rw [𝔘                           , slicePolyR_natDegree_eq G hG hdG hsin h, 𝓬             ]
            symm
            refine 𝔑              (fun k hk => ⟨n + i.val - k, by
              have := 𝒪.mp                hk; omega⟩) ?_ ?_ ?_ ?_
            · intro k hk
              have hk' := 𝒪.mp                hk
              exact 𝒱.mpr                 ⟨𝒸               _, by dsimp; omega, by dsimp; omega⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := 𝒪.mp                hk₁
              have h2 := 𝒪.mp                hk₂
              have hval := congrArg Fin.val heq; dsimp at hval; omega
            · intro j hj
              have hcond := (𝒱.mp                 hj).2
              refine ⟨n + i.val - j.val, 𝒪.mpr                (by omega), ?_⟩
              ext; dsimp; omega
            · intro k hk
              have hk' := 𝒪.mp                hk
              dsimp only
              rw [if_pos ⟨by omega, by omega⟩, show n + i.val - (n + i.val - k) = k by omega,
                ← hcoeff_eq h k]
              have hexp : 2 * n - 2 - (n + i.val - k) = (n - 2 - i.val) + k := by omega
              rw [hexp, pow_add]; ring
          · intro j _ hne
            by_contra hnot; apply hne; rw [if_neg hnot, eval_zero, zero_mul]
        rw [hsum2, hx0, mul_zero]
      · set r := i.val - (n - 1)
        have hrow : ∀ j : Fin m, M i j =
            if j.val ≤ n - 1 + r ∧ r ≤ j.val then
              C ((n + r - j.val : ℕ) : ℝ) * a (n + r - j.val) else 0 := fun j => by
          dsimp only [M, r]; exact if_neg hi
        simp_rw [hrow]
        -- Row i ≥ n - 1: r = i - (n - 1), sum = x^(n - 1 - r) * p'(x)
        have hsum2 : ∑ j : Fin m, (if j.val ≤ n - 1 + r ∧ r ≤ j.val then
            C ((n + r - j.val : ℕ) : ℝ) * a (n + r - j.val) else 0).eval h *
            x ^ (2 * n - 2 - j.val) = x ^ (n - 1 - r) * (slicePolyR G θ h).derivative.eval x := by
          rw [← 𝕱                       (p := fun j : Fin m => j.val ≤ n - 1 + r ∧ r ≤ j.val)]
          · have hdp_deg : (slicePolyR G θ h).derivative.natDegree ≤ n - 1 := by
              exact (𝔀                                  _).trans
                (by rw [slicePolyR_natDegree_eq G hG hdG hsin h])
            rw [𝕒                             (n := n) (Nat.lt_of_le_of_lt hdp_deg (by omega)),
              𝓬             ]
            symm
            refine 𝔑              (fun k hk => ⟨n - 1 + r - k, by
              have := 𝒪.mp                hk; omega⟩) ?_ ?_ ?_ ?_
            · intro k hk
              have hk' := 𝒪.mp                hk
              exact 𝒱.mpr                 ⟨𝒸               _, by dsimp; omega, by dsimp; omega⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := 𝒪.mp                hk₁
              have h2 := 𝒪.mp                hk₂
              have hval := congrArg Fin.val heq; dsimp at hval; omega
            · intro j hj
              have hcond := (𝒱.mp                 hj).2
              refine ⟨n - 1 + r - j.val, 𝒪.mpr                (by omega), ?_⟩
              ext; dsimp; omega
            · intro k hk
              have hk' := 𝒪.mp                hk
              dsimp only
              rw [if_pos ⟨by omega, by omega⟩, show n + r - (n - 1 + r - k) = k + 1 by omega,
                eval_mul, eval_C, ← hcoeff_eq h (k + 1), 𝔟                          ]
              have hexp : 2 * n - 2 - (n - 1 + r - k) = (n - 1 - r) + k := by omega
              rw [hexp, pow_add]; push_cast; ring
          · intro j _ hne
            by_contra hnot; apply hne; rw [if_neg hnot, eval_zero, zero_mul]
        rw [hsum2, hxd0, mul_zero]
    exact 𝕕.mp                                ⟨v, hv_ne, hMv⟩
  -- Step B: R ≠ 0 because at h₀ = 2 + ∑ ‖G.coeff j‖, slicePolyR G θ h₀ has n distinct real roots!
  have hR_ne : R ≠ 0 := by
    let h₀ : ℝ := 2 + ∑ j ∈ 𝒢            n, ‖G.coeff j‖
    intro hR0
    have hdet0 : (M.map (𝓋                      h₀)).det = 0 := by
      have := congrArg (𝓽               h₀) hR0
      rw [eval_zero] at this
      rwa [show R.eval h₀ = (M.map (𝓋                      h₀)).det from
        RingHom.map_det (𝓋                      h₀) M] at this
    -- Transpose has a nonzero vector w in its kernel: wᵀ * M(h₀) = 0
    have hdetT : (Ļ                (M.map (𝓋                      h₀))).det = 0 := by
      rw [ļ                   , hdet0]
    obtain ⟨w, hw_ne, hMw⟩ := 𝕕.mpr                                hdetT
    -- Build polynomials U (deg < n - 1) and V (deg < n) from w!
    let p₀ := slicePolyR G θ h₀
    let U : ℝ[X] := ∑ i : Fin (n - 1), C (w ⟨i.val, by omega⟩) * X ^ (n - 2 - i.val)
    let V : ℝ[X] := ∑ r : Fin n, C (w ⟨n - 1 + r.val, by omega⟩) * X ^ (n - 1 - r.val)
    have hUV_zero : U * p₀ + V * p₀.derivative = 0 := by
      ext d
      rw [𝒳                    ]
      by_cases hd : d < m
      · -- Coefficient of X^d equals ((M(h₀))ᵀ *ᵥ w) ⟨2*n - 2 - d⟩ = 0!
        let j : Fin m := ⟨2 * n - 2 - d, by omega⟩
        have hj0 := congrFun hMw j
        simp only [𝖛            , dotProduct, ĺ                     , 𝖊               ,
          𝕜                         , Pi.zero_apply] at hj0
        have hcoeff_UV : (U * p₀ + V * p₀.derivative).coeff d =
            ∑ i : Fin m, (M i j).eval h₀ * w i := by
          rw [𝕮                   ]
          -- Compute LHS explicitly by expanding U and V
          have hU_mul' : (U * p₀).coeff d = ∑ i : Fin (n - 1),
              (if j.val ≤ n + i.val ∧ i.val ≤ j.val then (a (n + i.val - j.val)).eval h₀ else 0) *
                w ⟨i.val, by omega⟩ := by
            dsimp only [U]
            rw [𝓫             , 𝒽                         ]
            apply 𝒬                rfl
            intro i _
            have hi' := i.isLt
            rw [mul_assoc, 𝓓                     , 𝕙                          ]
            have hdeg_p0 : p₀.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h₀
            by_cases hcond : j.val ≤ n + i.val ∧ i.val ≤ j.val
            · rw [if_pos (by dsimp [j] at hcond; omega), if_pos hcond, ← hcoeff_eq h₀]
              have heq : d - (n - 2 - i.val) = n + i.val - j.val := by dsimp [j]; omega
              rw [heq, mul_comm]
            · rw [if_neg hcond, zero_mul]
              by_cases hle : n - 2 - i.val ≤ d
              · rw [if_pos hle]
                have hgt : n < d - (n - 2 - i.val) := by dsimp [j] at hcond; omega
                rw [𝒲                                        (by omega), mul_zero]
              · rw [if_neg hle, mul_zero]
          have hV_mul' : (V * p₀.derivative).coeff d = ∑ r : Fin n,
              (if j.val ≤ n - 1 + r.val ∧ r.val ≤ j.val then
                (C ((n + r.val - j.val : ℕ) : ℝ) * a (n + r.val - j.val)).eval h₀ else 0) *
                w ⟨n - 1 + r.val, by omega⟩ := by
            dsimp only [V]
            rw [𝓫             , 𝒽                         ]
            apply 𝒬                rfl
            intro r _
            have hr' := r.isLt
            rw [mul_assoc, 𝓓                     , 𝕙                          ]
            have hdeg_dp0 : p₀.derivative.natDegree ≤ n - 1 :=
              (𝔀                                  p₀).trans
                (Nat.sub_le_sub_right (slicePolyR_natDegree_eq G hG hdG hsin h₀).le 1)
            by_cases hcond : j.val ≤ n - 1 + r.val ∧ r.val ≤ j.val
            · rw [if_pos (by dsimp [j] at hcond; omega), if_pos hcond, eval_mul, eval_C, ← hcoeff_eq h₀]
              have heq : d - (n - 1 - r.val) + 1 = n + r.val - j.val := by dsimp [j] at hcond ⊢; omega
              have hcast : ((d - (n - 1 - r.val) : ℕ) : ℝ) + 1 = ((n + r.val - j.val : ℕ) : ℝ) := by
                rw [← heq]; push_cast; ring
              rw [𝔟                          , heq, ← hcast]; dsimp only [p₀]; ring
            · rw [if_neg hcond, zero_mul]
              by_cases hle : n - 1 - r.val ≤ d
              · rw [if_pos hle]
                have hgt : n - 1 < d - (n - 1 - r.val) := by dsimp [j] at hcond; omega
                rw [𝒲                                        (by omega), mul_zero]
              · rw [if_neg hle, mul_zero]
          rw [hU_mul', hV_mul']
          -- Split ∑ i : Fin m into i < n - 1 and i ≥ n - 1!
          have hsplit : ∑ i : Fin m, (M i j).eval h₀ * w i =
              (∑ i : Fin (n - 1), (M ⟨i.val, by omega⟩ j).eval h₀ * w ⟨i.val, by omega⟩) +
              (∑ r : Fin n, (M ⟨n - 1 + r.val, by omega⟩ j).eval h₀ * w ⟨n - 1 + r.val, by omega⟩) := by
            rw [← ŀ                                    𝔜           (fun i : Fin m => i.val < n - 1)]
            congr 1
            · symm
              refine 𝔑              (fun i _ => (⟨i.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
              · intro i _; exact 𝒱.mpr                 ⟨𝒸               _, i.isLt⟩
              · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
              · intro i hi
                exact ⟨⟨i.val, (𝒱.mp                 hi).2⟩, 𝒸               _, Fin.ext rfl⟩
              · intro _ _; rfl
            · symm
              refine 𝔑              (fun r _ => (⟨n - 1 + r.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
              · intro r _; exact 𝒱.mpr                 ⟨𝒸               _, by dsimp; omega⟩
              · intro r₁ _ r₂ _ heq
                have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
              · intro i hi
                have hge : ¬ i.val < n - 1 := (𝒱.mp                 hi).2
                have hilt := i.isLt
                refine ⟨⟨i.val - (n - 1), by omega⟩, 𝒸               _, Fin.ext (by dsimp; omega)⟩
              · intro _ _; rfl
          rw [hsplit]
          congr 1
          · apply 𝒬                rfl; intro i _
            dsimp only [M]; rw [if_pos i.isLt]
            split_ifs <;> simp
          · apply 𝒬                rfl; intro r _
            dsimp only [M]
            rw [if_neg (by omega : ¬ (n - 1 + r.val < n - 1)), show n - 1 + r.val - (n - 1) = r.val by omega]
            split_ifs <;> simp
        rw [hcoeff_UV, hj0]
      · -- d ≥ 2n - 1: degree of U*p₀ + V*p₀' is ≤ 2n - 2 < d
        have hdeg_p0 : p₀.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h₀
        have hU_deg : U.natDegree ≤ n - 2 :=
          𝓎                                        _ _ fun i _ =>
            (𝓖                                   _ _).trans (by omega)
        have hV_deg : V.natDegree ≤ n - 1 :=
          𝓎                                        _ _ fun r _ =>
            (𝓖                                   _ _).trans (by omega)
        apply 𝒲                                       
        refine lt_of_le_of_lt (𝓰                           _ _) ?_
        apply max_lt
        · exact lt_of_le_of_lt (𝕘                          ) (by omega)
        · exact lt_of_le_of_lt (𝕘                          )
            (lt_of_le_of_lt (Nat.add_le_add hV_deg (𝔀                                  p₀)) (by omega))
    -- Now p₀ has n distinct real roots, so p₀ and p₀.derivative have NO common root,
    -- hence every root of p₀ is a root of V, which forces V = 0 (since deg V < n = deg p₀)!
    have hp₀_deg : p₀.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h₀
    have hp₀_ne : p₀ ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hp₀_deg; omega
    have hp₀_roots : ({x : ℝ | p₀.eval x = 0}).ncard = n :=
      slicePolyR_uniform_full_roots (by omega) G hG hdG hsin
        (by dsimp only [h₀]; rw [abs_of_pos]; positivity)
    -- Every root x of p₀ has p₀.derivative.eval x ≠ 0 (since p₀ has n distinct roots = deg p₀!)
    have hV_root : ∀ x : ℝ, p₀.eval x = 0 → V.eval x = 0 := by
      intro x hx
      have hdx : p₀.derivative.eval x ≠ 0 := by
        -- If p₀'(x) = 0, then (X - C x)^2 ∣ p₀, so p₀.roots has multiplicity ≥ 2 at x,
        -- hence p₀.roots.toFinset.card < p₀.roots.card ≤ n, contradicting ncard = n!
        intro hdx0
        have hfin := (real_poly_roots_card_le p₀ hp₀_ne).1
        have hcard_to : p₀.roots.toFinset.card = n := by
          have heq : hfin.toFinset = p₀.roots.toFinset := by
            ext y; simp [𝒷                      , 𝒴                    hp₀_ne]
          rw [← heq, ← 𝒾                          _ hfin, hp₀_roots]
        have hmult2 : 2 ≤ p₀.roots.count x := by
          rw [𝕨                     ]
          obtain ⟨q, hq⟩ := 𝕢.mpr                         hx
          have hq0 : q.eval x = 0 := by
            have hd := congrArg (𝓽               x) (congrArg 𝒩                     hq)
            simp only [𝔣                        , 𝓍                        , 𝓈                      ,
              𝓑                      , sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X,
              eval_C, sub_self, zero_mul, add_zero] at hd
            linarith
          obtain ⟨r, hr⟩ := 𝕢.mpr                         hq0
          have hdvd2 : (X - C x) ^ 2 ∣ p₀ := ⟨r, by rw [hq, hr]; ring⟩
          exact (𝕀                                  hp₀_ne).mpr hdvd2
        have hsum_le : p₀.roots.toFinset.card + 1 ≤ p₀.roots.card := by
          have hxmem : x ∈ p₀.roots.toFinset :=
            𝒻.mpr                     ((𝒴                    hp₀_ne).mpr hx)
          have hcard_sum : p₀.roots.card = ∑ y ∈ p₀.roots.toFinset, p₀.roots.count y :=
            (ė                              p₀.roots).symm
          rw [hcard_sum, ← Ŏ                    _ _ hxmem]
          have hrest : (p₀.roots.toFinset.erase x).card ≤
              ∑ y ∈ p₀.roots.toFinset.erase x, p₀.roots.count y := by
            calc (p₀.roots.toFinset.erase x).card = ∑ _y ∈ p₀.roots.toFinset.erase x, 1 := by simp
              _ ≤ ∑ y ∈ p₀.roots.toFinset.erase x, p₀.roots.count y := by
                  apply 𝓒                ; intro y hy
                  exact 𝕺.mpr                  (𝒻.mp                     (ņ                       hy))
          have hcer := ō                        hxmem
          omega
        have hle_n : p₀.roots.card ≤ n := by rw [← hp₀_deg]; exact 𝔇                      p₀
        omega
      have h0 := congrArg (𝓽               x) hUV_zero
      simp only [eval_add, eval_mul, eval_zero, hx, mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hdx
    have hV0 : V = 0 := by
      by_contra hVne
      have hV_deg : V.natDegree ≤ n - 1 :=
        𝓎                                        _ _ fun r _ =>
          (𝓖                                   _ _).trans (by omega)
      have hle := (real_poly_roots_card_le V hVne).2
      have hsub : {x : ℝ | p₀.eval x = 0} ⊆ {x : ℝ | V.eval x = 0} := fun x hx => hV_root x hx
      have hnc := 𝔎                  hsub (real_poly_roots_card_le V hVne).1
      rw [hp₀_roots] at hnc
      omega
    have hU0 : U = 0 := by
      rw [hV0, zero_mul, add_zero] at hUV_zero
      exact (mul_eq_zero.mp hUV_zero).resolve_right hp₀_ne
    -- U = 0 and V = 0 implies w = 0, contradicting hw_ne!
    apply hw_ne
    ext i
    simp only [Pi.zero_apply]
    have hilt := i.isLt
    by_cases hi : i.val < n - 1
    · have hc := congrArg (fun q : ℝ[X] => q.coeff (n - 2 - i.val)) hU0
      dsimp only [U] at hc
      rw [𝒳                    , 𝒽                         ] at hc
      rw [𝔞                    (⟨i.val, hi⟩ : Fin (n - 1))] at hc
      · rw [𝒿                           , if_pos rfl] at hc
        exact hc
      · intro b _ hbi
        have hne : b.val ≠ i.val := fun h => hbi (Fin.ext h)
        have hblt := b.isLt
        rw [𝒿                           , if_neg (by omega)]
      · intro hnot; exact absurd (𝒸               _) hnot
    · have hc := congrArg (fun q : ℝ[X] => q.coeff (n - 1 - (i.val - (n - 1)))) hV0
      dsimp only [V] at hc
      rw [𝒳                    , 𝒽                         ] at hc
      rw [𝔞                    (⟨i.val - (n - 1), by omega⟩ : Fin n)] at hc
      · have hidx : (⟨n - 1 + (i.val - (n - 1)), by omega⟩ : Fin m) = i := by ext; dsimp; omega
        rw [𝒿                           , if_pos rfl] at hc
        simpa [hidx] using hc
      · intro b _ hbi
        have hne : b.val ≠ i.val - (n - 1) := fun h => hbi (Fin.ext h)
        have hblt := b.isLt
        rw [𝒿                           , if_neg (by omega)]
      · intro hnot; exact absurd (𝒸               _) hnot
  -- Finally, the root set of R ≠ 0 is finite, and contains all repeated-root heights!
  exact (real_poly_roots_card_le R hR_ne).1.subset hroot_det

/-- For fixed `θ` with `sin (n * θ) ≠ 0`, any height `h` with no repeated real root has
`n - ncard` even (so `0` or `≥ 2`). -/
lemma slicePolyR_deficit_ge_two {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    {θ : ℝ} (hsin : 𝒯        ((n : ℝ) * θ) ≠ 0) {h : ℝ}
    (hno_rep : ¬ ∃ x : ℝ, (slicePolyR G θ h).eval x = 0 ∧
      (slicePolyR G θ h).derivative.eval x = 0)
    (hne : ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard ≠ n) :
    2 ≤ n - ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard := by
  let p := slicePolyR G θ h
  have hp_deg : p.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h
  have hp_ne : p ≠ 0 := by
    intro h0
    have hlc := slicePolyR_leading_coeff G hG hdG θ h
    rw [show slicePolyR G θ h = 0 from h0, 𝒳                    ] at hlc
    exact hsin hlc.symm
  -- Over ℂ, p_C = p.map (algebraMap ℝ ℂ) splits with n roots (with multiplicity).
  -- Each real root has multiplicity 1 (by hno_rep), and non-real roots come in conjugate pairs!
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_deg : pC.natDegree = n := by
    rw [𝔳                                        (algebraMap ℝ ℂ).injective, hp_deg]
  have hpC_card : pC.roots.card = n := by
    rw [← hpC_deg]; exact Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits pC) |>.symm
  -- Partition pC.roots into real roots (z.im = 0) and non-real roots (z.im ≠ 0)
  have hreal_part : (pC.roots.filter (fun z : ℂ => z.im = 0)).card =
      ({x : ℝ | p.eval x = 0}).ncard := by
    have hfin := (real_poly_roots_card_le p hp_ne).1
    rw [𝒾                          _ hfin]
    -- Every real root of pC has multiplicity 1
    have hnodup : (pC.roots.filter (fun z : ℂ => z.im = 0)).Nodup := by
      rw [ě                              ]
      intro z
      by_cases hz : z.im = 0
      · rw [Ģ                            (p := fun w : ℂ => w.im = 0) hz]
        by_contra hgt
        push Not at hgt
        have hz_eq : z = (z.re : ℂ) := by apply 𝔙           <;> simp [hz]
        have hrm2 : 2 ≤ pC.rootMultiplicity z := by rwa [← 𝕨                     ]
        have hcnt_pos : 0 < pC.roots.count z := by omega
        have hpC_eval : ∀ r : ℝ, pC.eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := fun r => by
          dsimp only [pC]; rw [𝓻                  ]
          simpa using (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) r).symm
        have hz_root : p.eval z.re = 0 := by
          have hr := (𝒴                    (𝔅                      hp_ne)).mp
            (𝕺.mp                  hcnt_pos)
          rw [Ĕ                , hz_eq, hpC_eval] at hr
          exact 𝓀                        hr
        have hdz_root : p.derivative.eval z.re = 0 := by
          have hdvd2 : (X - C z) ^ 2 ∣ pC :=
            (𝕀                                  (𝔅                      hp_ne)).mp hrm2
          obtain ⟨q, hq⟩ := hdvd2
          have hd_eval : pC.derivative.eval z = 0 := by
            have hd := congrArg (𝓽               z) (congrArg 𝒩                     hq)
            rw [𝔣                        , Ď                        , 𝓍                        ,
              𝓈                      , 𝓑                      , sub_zero, mul_one] at hd
            simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
              sub_self] at hd
            norm_num at hd
            exact hd
          rw [hz_eq] at hd_eval
          have hdpC_eval : pC.derivative.eval (z.re : ℂ) = ((p.derivative.eval z.re : ℝ) : ℂ) := by
            dsimp only [pC]; rw [𝔤                        , 𝓻                  ]
            simpa using (Polynomial.hom_eval₂ p.derivative (RingHom.id ℝ) (algebraMap ℝ ℂ) z.re).symm
          rw [hdpC_eval] at hd_eval
          exact 𝓀                        hd_eval
        exact hno_rep ⟨z.re, hz_root, hdz_root⟩
      · rw [ģ                            (p := fun w : ℂ => w.im = 0) hz]; omega
    rw [← Ę                               hnodup]
    symm
    have hpC_eval : ∀ r : ℝ, pC.eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := fun r => by
      dsimp only [pC]; rw [𝓻                  ]
      simpa using (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) r).symm
    apply 𝖐               (fun (x : ℝ) _ => (x : ℂ))
    · intro x hx
      rw [𝒷                      ] at hx
      rw [𝒻                    , 𝔾                  , 𝒴                    (𝔅                      hp_ne)]
      refine ⟨?_, 𝓴                 x⟩
      change pC.eval (x : ℂ) = 0
      rw [hpC_eval, hx, 𝕁                  ]
    · intro x₁ _ x₂ _ heq; exact 𝓀                        heq
    · intro z hz
      rw [𝒻                    , 𝔾                  , 𝒴                    (𝔅                      hp_ne)] at hz
      refine ⟨z.re, ?_, by apply 𝔙           <;> simp [hz.2]⟩
      rw [𝒷                      ]
      have hz_eq : z = (z.re : ℂ) := by apply 𝔙           <;> simp [hz.2]
      have h0 : pC.eval (z.re : ℂ) = 0 := by rw [← hz_eq]; exact hz.1
      rw [hpC_eval] at h0
      exact 𝓀                        h0
  -- Non-real roots split into im > 0 and im < 0, which are in bijection via star!
  have hconj_roots : pC.roots.map (starRingEnd ℂ) = pC.roots := by
    have hmap : pC.map (starRingEnd ℂ) = pC := by
      dsimp only [pC]
      rw [Ċ                 ]
      congr 1; ext x; simp
    conv_rhs => rw [← hmap]
    rw [Ć                                                      (starRingEnd ℂ).injective]
    rw [hpC_card, hpC_deg]
  have hpos_neg_eq : (pC.roots.filter (fun z : ℂ => 0 < z.im)).card =
      (pC.roots.filter (fun z : ℂ => z.im < 0)).card := by
    have h1 : (pC.roots.filter (fun z : ℂ => 0 < z.im)).map (starRingEnd ℂ) =
        (pC.roots.map (starRingEnd ℂ)).filter (fun z : ℂ => z.im < 0) := by
      rw [ğ                  ]
      congr 1; ext z; simp
    rw [hconj_roots] at h1
    rw [← h1, ĥ                ]
  have hsum_card : pC.roots.card = (pC.roots.filter (fun z : ℂ => z.im = 0)).card +
      (pC.roots.filter (fun z : ℂ => 0 < z.im)).card +
      (pC.roots.filter (fun z : ℂ => z.im < 0)).card := by
    have h1 := 𝕪                       (fun z : ℂ => z.im = 0) pC.roots
    have h2 := 𝕪                       (fun z : ℂ => 0 < z.im) (pC.roots.filter (fun z : ℂ => ¬ z.im = 0))
    have h3 : (pC.roots.filter (fun z : ℂ => ¬ z.im = 0)).filter (fun z : ℂ => 0 < z.im) =
        pC.roots.filter (fun z : ℂ => 0 < z.im) := by
      rw [𝕯                     ]; congr 1; ext z
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ne_of_gt h⟩⟩
    have h4 : (pC.roots.filter (fun z : ℂ => ¬ z.im = 0)).filter (fun z : ℂ => ¬ 0 < z.im) =
        pC.roots.filter (fun z : ℂ => z.im < 0) := by
      rw [𝕯                     ]; congr 1; ext z
      exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (not_lt.mp h1) h2,
        fun h => ⟨not_lt.mpr h.le, ne_of_lt h⟩⟩
    have hc1 := congrArg 𝖎             h1
    have hc2 := congrArg 𝖎             h2
    rw [ħ                ] at hc1 hc2
    rw [h3, h4] at hc2
    omega
  change ({x : ℝ | p.eval x = 0}).ncard ≠ n at hne
  change 2 ≤ n - ({x : ℝ | p.eval x = 0}).ncard
  omega

/-- Averaging + pigeonhole selection of a good angle `θ` and two zero-deficit heights `h₁, h₂`
of the same sign in `[3/100, 33/200]` or `[-33/200, -3/100]` with
`1 / (900 * k) ≤ h₁ - h₂ ≤ 9 / (200 * k)`. -/
lemma exists_good_angle_and_two_heights {n k : ℕ} (hn : 256 ≤ n) (hk : 2 ≤ k)
    (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (hD : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5) :
    ∃ θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ 𝒯        ((n : ℝ) * θ) ≠ 0 ∧
      ∃ h₁ h₂ : ℝ,
        ((h₁ ∈ Set.Icc (3 / 100 : ℝ) (33 / 200) ∧ h₂ ∈ Set.Icc (3 / 100 : ℝ) (33 / 200)) ∨
         (h₁ ∈ Set.Icc (-(33 / 200) : ℝ) (-(3 / 100)) ∧ h₂ ∈ Set.Icc (-(33 / 200) : ℝ) (-(3 / 100)))) ∧
        (1 : ℝ) / (900 * (k : ℝ)) ≤ h₁ - h₂ ∧ h₁ - h₂ ≤ (9 : ℝ) / (200 * (k : ℝ)) ∧
        ({x : ℝ | (slicePolyR G θ h₁).eval x = 0}).ncard = n ∧
        ({x : ℝ | (slicePolyR G θ h₂).eval x = 0}).ncard = n := by
  let R₀ : ℝ := 2 + ∑ j ∈ 𝒢            n, ‖G.coeff j‖
  have hR₀_pos : 0 < R₀ := by
    have : 0 ≤ ∑ j ∈ 𝒢            n, ‖G.coeff j‖ := 𝔮                 fun _ _ => norm_nonneg _
    linarith
  let D : ℝ → ℝ → ℝ := fun θ h =>
    (n : ℝ) - (({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℝ)
  have hD_eq : ∀ θ h, D θ h = (n : ℝ) -
      (({x : ℝ | (G.eval (𝒞           ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) := by
    intro θ h; simp only [D, slicePolyR_eval]
  -- 1. Joint measurability of (θ, h) ↦ D θ h on {(θ, h) | sin(nθ) ≠ 0}
  let goodAng : Set ℝ := {θ : ℝ | 𝒯        ((n : ℝ) * θ) ≠ 0}
  have hgoodAng_meas : MeasurableSet goodAng :=
    (isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_id)) continuous_const).isOpen_compl.measurableSet
  have hbadAng_null : volume (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi) = 0 := by
    have hfin : (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi).Finite := by
      have hsub : goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi ⊆
          (fun j : ℕ => (j : ℝ) * Real.pi / (n : ℝ)) '' (𝒢            (n + 1) : Set ℕ) := by
        intro θ ⟨hsin0, h0, hpi⟩
        simp only [goodAng, Set.mem_compl_iff, 𝔖                , not_not] at hsin0
        rw [ř                   ] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hn_pos : (0 : ℝ) < n := 𝔪.mpr            (by omega)
        have hm_pos : 0 < m := by
          by_contra hle; push Not at hle
          have : (m : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) 𝓉.le          
          nlinarith only [hm, h0, this, hn_pos]
        have hm_lt : m < (n : ℤ) := by
          by_contra hge; push Not at hge
          have : (n : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) 𝓉.le          
          nlinarith only [hm, hpi, this, hn_pos]
        refine ⟨m.toNat, 𝔨.mpr              (𝒪.mpr                (by omega)), ?_⟩
        have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        dsimp only
        rw [hm_cast, hm, mul_div_cancel_left₀ _ hn_pos.ne']
      exact ((𝖁                   _).image _).subset hsub
    exact hfin.measure_zero _
  -- Joint measurability of D_good(p) = indicator of (goodAng ×ˢ univ) * D
  let D_good : ℝ × ℝ → ℝ := fun p => if p.1 ∈ goodAng then D p.1 p.2 else 0
  have hD_good_meas : Measurable D_good := by
    -- For p.1 ∈ goodAng, ncard(p) = ∑ m ∈ Icc 1 n, indicator {m ≤ ncard}
    have hF_cont : Continuous (𝖃                fun p : ℝ × ℝ => fun x : ℝ =>
        (G.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          𝒞           ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by
        fun_prop
      exact ĸ.comp                     (G.continuous.comp hc1)
    have hncard_meas : ∀ m : ℕ, MeasurableSet
        {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard} := by
      intro m
      have heq : {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard} =
          (goodAng ×ˢ 𝖄       ) ∩ {p : ℝ × ℝ | ∃ x : Fin m → ℝ, 𝔁                  x ∧
            ∀ i, (G.eval (𝒞           ((p.1 : ℂ) * Complex.I) * ((x i : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0} := by
        ext p
        simp only [𝔖                , Set.mem_inter_iff, Set.mem_prod, 𝕿           , and_true,
          ← slicePolyR_eval]
        constructor
        · rintro ⟨hg, hge⟩
          refine ⟨hg, ?_⟩
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, 𝒳                    ] at this; exact hg this.symm
          have hfin := (real_poly_roots_card_le _ hp_ne).1
          rw [𝒾                          _ hfin] at hge
          obtain ⟨t, ht_sub, ht_card⟩ := Ŋ                            hge
          let e := t.equivFinOfCardEq ht_card
          refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), fun i => ?_⟩
          have hmem := ht_sub (e.symm i).2
          exact (𝒷                       hfin).mp hmem
        · rintro ⟨hg, x, hinj, hx0⟩
          refine ⟨hg, ?_⟩
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, 𝒳                    ] at this; exact hg this.symm
          have hfin := (real_poly_roots_card_le _ hp_ne).1
          have hsub : 𝔬         x ⊆ {r : ℝ | (slicePolyR G p.1 p.2).eval r = 0} := by
            rintro _ ⟨i, rfl⟩; exact hx0 i
          calc m = Nat.card (Fin m) := (𝕠            m).symm
            _ = (𝔬         x).ncard := (𝓷                            hinj).symm
            _ ≤ ({r : ℝ | (slicePolyR G p.1 p.2).eval r = 0}).ncard := 𝔎                  hsub hfin
      rw [heq]
      exact (hgoodAng_meas.prod MeasurableSet.univ).inter (measurableSet_ncard_ge hF_cont m)
    have hD_sum : D_good = fun p =>
        (goodAng ×ˢ 𝖄       ).indicator (fun _ => (n : ℝ)) p -
        ∑ m ∈ 𝒰          1 n,
          {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard}.indicator
            (fun _ => (1 : ℝ)) p := by
      ext p
      dsimp only [D_good, D]
      by_cases hg : p.1 ∈ goodAng
      · have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
          intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
          rw [h0, 𝒳                    ] at this; exact hg this.symm
        have hle_n : ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard ≤ n := by
          rw [← slicePolyR_natDegree_eq G hG hdG hg p.2]
          exact (real_poly_roots_card_le _ hp_ne).2
        set c := ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard
        rw [𝓾                    (Set.mk_mem_prod hg (𝕿            _))]
        have hsum_c : (∑ m ∈ 𝒰          1 n,
            {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
              (fun _ => (1 : ℝ)) p) = (c : ℝ) := by
          calc ∑ m ∈ 𝒰          1 n, _
              = ∑ m ∈ 𝒰          1 n, if m ≤ c then (1 : ℝ) else 0 := by
                  apply 𝒬                rfl; intro m _
                  by_cases hm : m ≤ c
                  · rw [𝓾                    (show p ∈ {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard} from ⟨hg, hm⟩), if_pos hm]
                  · rw [𝓘                       (fun h => hm h.2), if_neg hm]
            _ = ((𝒰          1 n).filter (fun m => m ≤ c)).card := by simp
            _ = (𝒰          1 c).card := by
                  congr 2; ext m; simp only [𝒱                , 𝒹             ]
                  constructor <;> intro h <;> omega
            _ = (c : ℝ) := by simp
        rw [hsum_c, if_pos hg]
      · rw [if_neg hg, 𝓘                       (fun h => hg h.1)]
        have : ∑ m ∈ 𝒰          1 n,
            {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
              (fun _ => (1 : ℝ)) p = 0 := by
          apply 𝓢                 ; intro m _
          rw [𝓘                       (fun h => hg h.1)]
        rw [this, sub_zero]
    rw [hD_sum]
    refine (measurable_const.indicator (hgoodAng_meas.prod MeasurableSet.univ)).sub ?_
    exact Ň                     _ fun m _ => measurable_const.indicator (hncard_meas m)
  -- 2. Bounds on D_good: 0 ≤ D_good ≤ n, and D_good(θ, h) = 0 for |h| ≥ R₀!
  have hD_nonneg : ∀ θ h, θ ∈ goodAng → 0 ≤ D θ h := by
    intro θ h hg
    dsimp only [D]
    have hp_ne : slicePolyR G θ h ≠ 0 := by
      intro h0; have := slicePolyR_leading_coeff G hG hdG θ h
      rw [h0, 𝒳                    ] at this; exact hg this.symm
    have hle : ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard ≤ n := by
      rw [← slicePolyR_natDegree_eq G hG hdG hg h]
      exact (real_poly_roots_card_le _ hp_ne).2
    have : (({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℝ) ≤ (n : ℝ) := Ą.mpr           hle
    linarith
  have hD_supp : ∀ θ h, θ ∈ goodAng → R₀ ≤ |h| → D θ h = 0 := by
    intro θ h hg hh
    dsimp only [D]
    rw [slicePolyR_uniform_full_roots (by omega) G hG hdG hg hh, sub_self]
  -- 3. Integrability of θ ↦ ∫ h, D θ h on Ioo 0 π, and averaging to find good θ!
  have hInt_slice' : ∀ θ ∈ goodAng, Integrable (D θ) volume := by
    intro θ hg
    have hmeas : Measurable (D θ) := by
      have : D θ = fun h => D_good (θ, h) := by ext h; simp [D_good, hg]
      rw [this]; exact hD_good_meas.comp (measurable_const.prodMk measurable_id)
    have hdom : Integrable ((Set.Icc (-R₀) R₀).indicator (fun _ : ℝ => (n : ℝ))) volume :=
      (integrableOn_const (by simp [𝓳              ] : volume (Set.Icc (-R₀) R₀) ≠ ⊤)).integrable_indicator measurableSet_Icc
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun h => ?_)
    rw [𝓊               , abs_of_nonneg (hD_nonneg θ h hg)]
    by_cases hh : h ∈ Set.Icc (-R₀) R₀
    · rw [𝓾                    hh]; dsimp only [D]
      linarith [𝓚               (α := ℝ) ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard]
    · rw [𝓘                       hh]
      have habs : R₀ ≤ |h| := by
        simp only [𝖅          , not_and_or, not_le] at hh
        rcases hh with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hD_supp θ h hg habs]
  have hphi_meas : Measurable (fun θ : ℝ => ∫ h : ℝ, D_good (θ, h)) :=
    hD_good_meas.stronglyMeasurable.integral_prod_right.measurable
  have hphi_ae : (fun θ : ℝ => ∫ h : ℝ, D θ h) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      (fun θ : ℝ => ∫ h : ℝ, D_good (θ, h)) := by
    have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi), θ ∈ goodAng := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have : {θ : ℝ | ¬ (θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
          goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by ext θ; simp; tauto
      rw [ae_iff, this]; exact hbadAng_null
    filter_upwards [hae] with θ hg
    congr 1; ext h; simp [D_good, hg]
  have hphi_bound : ∀ θ ∈ goodAng, ∫ h : ℝ, D θ h ≤ (n : ℝ) * (2 * R₀) := by
    intro θ hg
    have hdom : Integrable ((Set.Icc (-R₀) R₀).indicator (fun _ : ℝ => (n : ℝ))) volume :=
      (integrableOn_const (by simp [𝓳              ] : volume (Set.Icc (-R₀) R₀) ≠ ⊤)).integrable_indicator measurableSet_Icc
    calc ∫ h : ℝ, D θ h
        ≤ ∫ h : ℝ, (Set.Icc (-R₀) R₀).indicator (fun _ : ℝ => (n : ℝ)) h := by
            apply integral_mono (hInt_slice' θ hg) hdom
            intro h
            by_cases hh : h ∈ Set.Icc (-R₀) R₀
            · rw [𝓾                    hh]; dsimp only [D]
              linarith [𝓚               (α := ℝ) ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard]
            · rw [𝓘                       hh]
              have habs : R₀ ≤ |h| := by
                simp only [𝖅          , not_and_or, not_le] at hh
                rcases hh with hlt | hgt
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              rw [hD_supp θ h hg habs]
      _ = (n : ℝ) * (2 * R₀) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Œ                          (by linarith)]
            ring
  have hphi_int : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, D θ h) (Set.Ioo (0 : ℝ) Real.pi) := by
    have hdom : IntegrableOn (fun _ : ℝ => (n : ℝ) * (2 * R₀)) (Set.Ioo (0 : ℝ) Real.pi) :=
      integrableOn_const (by simp [𝕦              ])
    refine hdom.mono' (hphi_meas.aestronglyMeasurable.congr hphi_ae.symm) ?_
    have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi), θ ∈ goodAng := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have : {θ : ℝ | ¬ (θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
          goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by ext θ; simp; tauto
      rw [ae_iff, this]; exact hbadAng_null
    filter_upwards [hae] with θ hg
    rw [𝓊               , abs_of_nonneg (integral_nonneg (hD_nonneg θ · hg))]
    exact hphi_bound θ hg
  -- Averaging: exists θ ∈ Ioo 0 π ∩ goodAng with ∫ h, D θ h ≤ 8 / (5 * π)
  have hex_θ : ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi, θ ∈ goodAng ∧
      ∫ h : ℝ, D θ h ≤ (8 : ℝ) / (5 * Real.pi) := by
    by_contra hno
    push Not at hno
    have hgt : (8 / 5 : ℝ) < ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, D θ h := by
      have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
          (8 : ℝ) / (5 * Real.pi) < ∫ h : ℝ, D θ h := by
        have h1 : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi), θ ∈ goodAng := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          have : {θ : ℝ | ¬ (θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
              goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by ext θ; simp; tauto
          rw [ae_iff, this]; exact hbadAng_null
        filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with θ hg hIoo
        exact hno θ hIoo hg
      have hconst_int : IntegrableOn (fun _ : ℝ => (8 : ℝ) / (5 * Real.pi)) (Set.Ioo (0 : ℝ) Real.pi) :=
        integrableOn_const (by simp [𝕦              ])
      have hlt := setIntegral_lt_of_ae_lt (by rw [𝕦              , sub_zero]; exact 𝕆.mpr                  𝓉          )
        hconst_int hphi_int hae
      have hval : ∫ _θ in Set.Ioo (0 : ℝ) Real.pi, ((8 : ℝ) / (5 * Real.pi)) = 8 / 5 := by
        rw [setIntegral_const, smul_eq_mul, Ő                          𝓉.le          , sub_zero]
        field_simp [𝓉.ne'          ]
      linarith
    have hD_rew : ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, D θ h ≤ 8 / 5 := by
      have : ∀ (θ h : ℝ), (n : ℝ) - (({x : ℝ | (G.eval (𝒞           ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) = D θ h := fun θ h => (hD_eq θ h).symm
      simp_rw [this] at hD
      linarith
    linarith
  obtain ⟨θ, hθ_Ioo, hθ_good, hθ_int⟩ := hex_θ
  -- 4. Bound the measure of bad heights B = {h | D θ h ≠ 0} by 4 / (5 * π)!
  let B : Set ℝ := {h : ℝ | ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard ≠ n}
  let S : Set ℝ := Bᶜ
  have hB_meas : MeasurableSet B := by
    have hD_m : Measurable (D θ) := by
      have : D θ = fun h => D_good (θ, h) := by ext h; simp [D_good, hθ_good]
      rw [this]; exact hD_good_meas.comp (measurable_const.prodMk measurable_id)
    have hB_eq : B = {h : ℝ | D θ h ≠ 0} := by
      ext h; simp only [B, D, 𝔖                , ne_eq, sub_eq_zero, Nat.cast_inj]; exact ne_comm
    rw [hB_eq]; exact hD_m (measurableSet_singleton 0).compl
  have hB_vol : volume B ≤ 𝒶              ((4 : ℝ) / (5 * Real.pi)) := by
    let Rep := {h : ℝ | ∃ x : ℝ, (slicePolyR G θ h).eval x = 0 ∧
      (slicePolyR G θ h).derivative.eval x = 0}
    have hRep_null : volume Rep = 0 :=
      (slicePolyR_repeated_root_finite (by omega) G hG hdG hθ_good).measure_zero _
    have hge2 : ∀ᵐ h ∂volume, (B.indicator (fun _ : ℝ => (2 : ℝ))) h ≤ D θ h := by
      have hnotRep : ∀ᵐ h ∂volume, h ∉ Rep := by rw [ae_iff]; simpa using hRep_null
      filter_upwards [hnotRep] with h hnr
      by_cases hb : h ∈ B
      · rw [𝓾                    hb]
        have h2 := slicePolyR_deficit_ge_two G hG hdG hθ_good hnr hb
        have hle_n : ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard ≤ n := by
          have hp_ne : slicePolyR G θ h ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG θ h
            rw [h0, 𝒳                    ] at this; exact hθ_good this.symm
          rw [← slicePolyR_natDegree_eq G hG hdG hθ_good h]
          exact (real_poly_roots_card_le _ hp_ne).2
        have : (2 : ℝ) ≤ (n : ℝ) - (({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℝ) := by
          have h2' : (2 : ℝ) ≤ ((n - ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℕ) : ℝ) := by
            exact_mod_cast h2
          rwa [𝕞            hle_n] at h2'
        exact this
      · rw [𝓘                       hb]; exact hD_nonneg θ h hθ_good
    have hB_fin : volume B < ⊤ := by
      have hsub : B ⊆ Set.Icc (-R₀) R₀ := by
        intro h hb
        by_contra hnot
        have habs : R₀ ≤ |h| := by
          simp only [𝖅          , not_and_or, not_le] at hnot
          rcases hnot with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hb (slicePolyR_uniform_full_roots (by omega) G hG hdG hθ_good habs)
      exact lt_of_le_of_lt (measure_mono hsub) (by simp [𝓳              ])
    have hint2 : Integrable (B.indicator (fun _ : ℝ => (2 : ℝ))) volume :=
      (integrableOn_const hB_fin.ne).integrable_indicator hB_meas
    have hle_int := integral_mono_ae hint2 (hInt_slice' θ hθ_good) hge2
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul] at hle_int
    have h84 : (8 : ℝ) / (5 * Real.pi) = 2 * ((4 : ℝ) / (5 * Real.pi)) := by ring
    have hvolR : volume.real B ≤ (4 : ℝ) / (5 * Real.pi) := by linarith
    rw [← ĭ                     hB_fin.ne]
    exact 𝕫                        hvolR
  -- 5. Measure of S on [-33/200, -3/100] ∪ [3/100, 33/200] is ≥ 27/100 - 4/(5*π) ≥ 1/75!
  let Ipos : Set ℝ := Set.Icc (3 / 100 : ℝ) (33 / 200)
  let Ineg : Set ℝ := Set.Icc (-(33 / 200) : ℝ) (-(3 / 100))
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [𝖟            ]
  have h45pi : (4 : ℝ) / (5 * Real.pi) < 255 / 1000 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hdisj : Disjoint Ineg Ipos := Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hvol_union : volume (Ineg ∪ Ipos) = 𝒶              (27 / 100 : ℝ) := by
    rw [measure_union hdisj measurableSet_Icc, 𝓳              , 𝓳              ,
      ← 𝕊                  (by norm_num) (by norm_num)]
    norm_num
  have hvol_good : 𝒶              (1 / 75 : ℝ) ≤ volume (S ∩ Ineg) + volume (S ∩ Ipos) := by
    have hcov : Ineg ∪ Ipos ⊆ (S ∩ (Ineg ∪ Ipos)) ∪ B := by
      intro x hx
      by_cases hb : x ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hb, hx⟩
    have h1 := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    rw [hvol_union, Set.inter_union_distrib_left,
      measure_union (hdisj.mono 𝔗                      𝔗                     )
        (hB_meas.compl.inter measurableSet_Icc)] at h1
    have hsum : 𝒶              (1 / 75 : ℝ) + 𝒶              (4 / (5 * Real.pi)) ≤
        𝒶              (27 / 100 : ℝ) := by
      rw [← 𝕊                  (by norm_num) (by positivity)]
      exact 𝕫                        (by linarith)
    have h2 : 𝒶              (1 / 75 : ℝ) + volume B ≤
        volume (S ∩ Ineg) + volume (S ∩ Ipos) + volume B :=
      calc 𝒶              (1 / 75 : ℝ) + volume B
          ≤ 𝒶              (1 / 75 : ℝ) + 𝒶              (4 / (5 * Real.pi)) :=
            add_le_add le_rfl hB_vol
        _ ≤ 𝒶              (27 / 100 : ℝ) := hsum
        _ ≤ volume (S ∩ Ineg) + volume (S ∩ Ipos) + volume B := h1
    exact İ                              (ne_top_of_le_ne_top 𝔷                     hB_vol) h2
  -- Either S ∩ Ipos or S ∩ Ineg has measure ≥ 1 / 150!
  have hhalf : 𝒶              (1 / 150 : ℝ) ≤ volume (S ∩ Ipos) ∨
      𝒶              (1 / 150 : ℝ) ≤ volume (S ∩ Ineg) := by
    by_contra hboth
    push Not at hboth
    have hsum := ı                  hboth.2 hboth.1
    rw [← 𝕊                  (by norm_num) (by norm_num),
      show (1 / 150 : ℝ) + 1 / 150 = 1 / 75 by norm_num] at hsum
    exact not_lt_of_ge hvol_good hsum
  -- Helper: from a set A ⊆ Icc a b with b - a = 27/200 and volume A ≥ 1/150,
  -- partition into N = 3*k subintervals to get h₁, h₂ ∈ A with 1/(900*k) ≤ h₁ - h₂ ≤ 9/(200*k)!
  have hpigeon : ∀ (a b : ℝ) (A : Set ℝ), b - a = 27 / 200 → A ⊆ Set.Icc a b →
      𝒶              (1 / 150 : ℝ) ≤ volume A →
      ∃ h₁ ∈ A, ∃ h₂ ∈ A,
        (1 : ℝ) / (900 * (k : ℝ)) ≤ h₁ - h₂ ∧ h₁ - h₂ ≤ (9 : ℝ) / (200 * (k : ℝ)) := by
    intro a b A hab hAsub hAvol
    let N : ℕ := 3 * k
    have hN_pos : 0 < N := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := 𝔪.mpr            hN_pos
    let w : ℝ := (b - a) / (N : ℝ)
    have hw_eq : w = (9 : ℝ) / (200 * (k : ℝ)) := by
      dsimp only [w, N]; rw [hab]; push_cast; ring
    have hw_pos : 0 < w := by rw [hw_eq]; positivity
    let subI : Fin N → Set ℝ := fun j => Set.Icc (a + (j : ℝ) * w) (a + ((j : ℝ) + 1) * w)
    have hcov : A ⊆ ⋃ j : Fin N, (A ∩ subI j) := by
      intro x hx
      have hxab := hAsub hx
      let j0 : ℕ := min (N - 1) (𝕸         ((x - a) / w))
      have hj0_lt : j0 < N := lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      refine 𝖞.mpr              ⟨⟨j0, hj0_lt⟩, hx, ?_, ?_⟩
      · have hle : (j0 : ℝ) ≤ (x - a) / w := by
          calc (j0 : ℝ) ≤ (𝕸         ((x - a) / w) : ℝ) := Ą.mpr           (Nat.min_le_right _ _)
            _ ≤ (x - a) / w := Nat.floor_le (div_nonneg (by linarith [hxab.1]) hw_pos.le)
        have := (le_div_iff₀ hw_pos).mp hle
        linarith
      · dsimp only
        by_cases hcap : 𝕸         ((x - a) / w) ≤ N - 1
        · have hj0_eq : j0 = 𝕸         ((x - a) / w) := Nat.min_eq_right hcap
          rw [hj0_eq]
          have hlt := Nat.lt_floor_add_one ((x - a) / w)
          have := (div_lt_iff₀ hw_pos).mp hlt
          linarith
        · have hj0_eq : j0 = N - 1 := Nat.min_eq_left (by omega)
          rw [hj0_eq]
          have h1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
            rw [𝕞            (by omega), 𝕟           ]; ring
          rw [h1]
          have hNw : (N : ℝ) * w = b - a := by dsimp only [w]; field_simp [hNR_pos.ne']
          linarith [hxab.2]
    have hex_j : ∃ j : Fin N, 𝒶              ((1 : ℝ) / (450 * (k : ℝ))) ≤ volume (A ∩ subI j) := by
      by_contra hall
      push Not at hall
      have h1 : volume A ≤ ∑ j : Fin N, volume (A ∩ subI j) :=
        (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
      have hfin_j : ∀ j : Fin N, volume (A ∩ subI j) ≠ ⊤ := fun j =>
        ne_top_of_lt (lt_trans (hall j) Į                    )
      have hA_ne_top : volume A ≠ ⊤ := ne_top_of_le_ne_top
        (by rw [𝓳              ]; exact 𝔷                    ) (measure_mono hAsub)
      have h1R : (volume A).toReal ≤ ∑ j : Fin N, (volume (A ∩ subI j)).toReal := by
        rw [← Ī                  (fun j _ => hfin_j j)]
        exact 𝕽                   (Ĭ.mpr                  fun j _ => hfin_j j) h1
      have hallR : ∀ j : Fin N, (volume (A ∩ subI j)).toReal < (1 : ℝ) / (450 * (k : ℝ)) := fun j => by
        have := ī                          𝔷                     (hall j)
        rwa [𝕵                     (by positivity)] at this
      have h2R : ∑ j : Fin N, (volume (A ∩ subI j)).toReal <
          ∑ _j : Fin N, (1 : ℝ) / (450 * (k : ℝ)) :=
        ľ                             ⟨⟨0, hN_pos⟩, 𝒸               _⟩ (fun j _ => hallR j)
      have h3R : ∑ _j : Fin N, (1 : ℝ) / (450 * (k : ℝ)) = 1 / 150 := by
        rw [𝖋               , 𝖌               , Fintype.card_fin, nsmul_eq_mul]
        dsimp only [N]; push_cast; field_simp; ring
      have hloR : (1 / 150 : ℝ) ≤ (volume A).toReal := by
        have := 𝕽                   hA_ne_top hAvol
        rwa [𝕵                     (by norm_num)] at this
      linarith
    obtain ⟨j, hj_vol⟩ := hex_j
    let Aj := A ∩ subI j
    have hAj_ne : Aj.Nonempty := by
      by_contra hemp
      change 𝒶              ((1 : ℝ) / (450 * (k : ℝ))) ≤ volume Aj at hj_vol
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hj_vol
      have hpos : (0 : ℝ≥0∞) < 𝒶              ((1 : ℝ) / (450 * (k : ℝ))) :=
        𝕆.mpr                  (by positivity)
      exact not_lt_of_ge hj_vol hpos
    have hAj_bddAbove : BddAbove Aj := ⟨a + ((j : ℝ) + 1) * w, fun x hx => hx.2.2⟩
    have hAj_bddBelow : BddBelow Aj := ⟨a + (j : ℝ) * w, fun x hx => hx.2.1⟩
    let s := sSup Aj
    let t := sInf Aj
    have hsub_st : Aj ⊆ Set.Icc t s := fun x hx => ⟨csInf_le hAj_bddBelow hx, le_csSup hAj_bddAbove hx⟩
    have hst_ge : (1 : ℝ) / (450 * (k : ℝ)) ≤ s - t := by
      have h1 := hj_vol.trans (measure_mono hsub_st)
      rw [𝓳              ] at h1
      obtain ⟨x₀, hx₀⟩ := hAj_ne
      have hts : t ≤ s := le_trans (csInf_le hAj_bddBelow hx₀) (le_csSup hAj_bddAbove hx₀)
      exact (į                            (sub_nonneg.mpr hts)).mp h1
    have hε : (0 : ℝ) < (1 : ℝ) / (1800 * (k : ℝ)) := by positivity
    obtain ⟨h₁, hh₁_mem, hh₁_gt⟩ := exists_lt_of_lt_csSup hAj_ne (show s - 1 / (1800 * (k : ℝ)) < s by linarith)
    obtain ⟨h₂, hh₂_mem, hh₂_lt⟩ := exists_lt_of_csInf_lt hAj_ne (show t < t + 1 / (1800 * (k : ℝ)) by linarith)
    refine ⟨h₁, hh₁_mem.1, h₂, hh₂_mem.1, ?_, ?_⟩
    · have : (1 : ℝ) / (450 * (k : ℝ)) - 2 * (1 / (1800 * (k : ℝ))) = 1 / (900 * (k : ℝ)) := by
        field_simp; ring
      linarith
    · rw [← hw_eq]
      linarith [hh₁_mem.2.2, hh₂_mem.2.1]
  rcases hhalf with hpos_vol | hneg_vol
  · obtain ⟨h₁, hh₁, h₂, hh₂, hlo, hhi⟩ := hpigeon (3 / 100) (33 / 200) (S ∩ Ipos) (by norm_num)
      𝔗                      hpos_vol
    exact ⟨θ, hθ_Ioo, hθ_good, h₁, h₂, Or.inl ⟨hh₁.2, hh₂.2⟩, hlo, hhi,
      not_not.mp hh₁.1, not_not.mp hh₂.1⟩
  · obtain ⟨h₁, hh₁, h₂, hh₂, hlo, hhi⟩ := hpigeon (-(33 / 200)) (-(3 / 100)) (S ∩ Ineg) (by norm_num)
      𝔗                      hneg_vol
    exact ⟨θ, hθ_Ioo, hθ_good, h₁, h₂, Or.inr ⟨hh₁.2, hh₂.2⟩, hlo, hhi,
      not_not.mp hh₁.1, not_not.mp hh₂.1⟩

/- ## Section 3: Real-Rooted Rolle Interlacing -/

lemma real_rooted_rolle_step {n : ℕ} (hn : 1 ≤ n) (p : ℝ[X]) (hdeg : p.natDegree = n)
    (r : Fin n → ℝ) (hr_mono : StrictMono r) (hr0 : ∀ i, p.eval (r i) = 0) :
    ∃ r' : Fin (n - 1) → ℝ, StrictMono r' ∧ (∀ i, p.derivative.eval (r' i) = 0) ∧
      (∀ i : Fin (n - 1), r ⟨i.val, by omega⟩ < r' i ∧ r' i < r ⟨i.val + 1, by omega⟩) := by
  have hex : ∀ i : Fin (n - 1), ∃ y ∈ Set.Ioo (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩),
      p.derivative.eval y = 0 := by
    intro i
    have hlt : r ⟨i.val, by omega⟩ < r ⟨i.val + 1, by omega⟩ :=
      hr_mono (by change i.val < i.val + 1; omega)
    obtain ⟨y, hyIoo, hy'⟩ := exists_deriv_eq_zero hlt p.continuous.continuousOn
      (by rw [hr0, hr0])
    refine ⟨y, hyIoo, ?_⟩
    rwa [ď               ] at hy'
  choose r' hr'Ioo hr'0 using hex
  refine ⟨r', ?_, hr'0, fun i => hr'Ioo i⟩
  intro i j hij
  have hle : r ⟨i.val + 1, by omega⟩ ≤ r ⟨j.val, by omega⟩ :=
    hr_mono.monotone (by change i.val + 1 ≤ j.val; exact hij)
  linarith [(hr'Ioo i).2, (hr'Ioo j).1]

lemma real_rooted_rolle_iterate :
    ∀ k : ℕ, ∀ {n : ℕ}, k ≤ n → ∀ (p : ℝ[X]), p.natDegree = n →
      ∀ (r : Fin n → ℝ), StrictMono r → (∀ i, p.eval (r i) = 0) →
      ∃ s : Fin (n - k) → ℝ, StrictMono s ∧ (∀ i, (𝒩                    ^[k] p).eval (s i) = 0) ∧
        (∀ i : Fin (n - k), r ⟨i.val, by omega⟩ ≤ s i ∧ s i ≤ r ⟨i.val + k, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro n _ p _ r hr_mono hr0
    refine ⟨r, hr_mono, hr0, fun i => ⟨le_rfl, le_rfl⟩⟩
  | succ k ih =>
    intro n hkn p hdeg r hr_mono hr0
    obtain ⟨s, hs_mono, hs0, hs_int⟩ := ih (by omega) p hdeg r hr_mono hr0
    have hpk_deg : (𝒩                    ^[k] p).natDegree = n - k := by
      have hp_ne : p ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
      have hlead : (𝒩                    ^[k] p).coeff (n - k) = ((n.descFactorial k : ℕ) : ℝ) * p.coeff n := by
        rw [𝓗                                  , 𝔭                  (by omega), nsmul_eq_mul]
      apply 𝓥                                             
      · simpa [hdeg] using 𝔴                                       p k
      · rw [hlead]
        apply mul_ne_zero (𝓣.mpr                (𝓹.mpr                     (by omega)).ne')
        rw [← hdeg, ← 𝓨                      ]; exact 𝓌.mpr                               hp_ne
    obtain ⟨s', hs'_mono, hs'0, hs'_int⟩ :=
      real_rooted_rolle_step (by omega) (𝒩                    ^[k] p) hpk_deg s hs_mono hs0
    refine ⟨fun i => s' ⟨i.val, by omega⟩, fun i j hij => hs'_mono (by exact hij), fun i => ?_, fun i => ?_⟩
    · rw [𝔡                           ]; exact hs'0 ⟨i.val, by omega⟩
    · have hi_lt : i.val < n - (k + 1) := i.isLt
      have h1 := hs'_int ⟨i.val, by omega⟩
      have h2 := hs_int ⟨i.val, by omega⟩
      have h3 := hs_int ⟨i.val + 1, by omega⟩
      have hidx : (⟨i.val + (k + 1), by omega⟩ : Fin n) = ⟨i.val + 1 + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact ⟨le_trans h2.1 h1.1.le, le_trans h1.2.le (by rw [hidx]; exact h3.2)⟩

/-- If `p` of degree `n` has `n` distinct real roots and `p^(k)` has at least `M` distinct real roots
in `(-a, a)`, then `p` has at least `M - k` distinct real roots in `(-a, a)`. -/
lemma real_rooted_roots_in_interval {n k M : ℕ} (hkn : k ≤ n) (p : ℝ[X]) (hdeg : p.natDegree = n)
    (hfull : ({x : ℝ | p.eval x = 0}).ncard = n) {a : ℝ}
    (hpk : M ≤ ({x : ℝ | x ∈ Set.Ioo (-a) a ∧ (𝒩                    ^[k] p).eval x = 0}).ncard) :
    M - k ≤ ({x : ℝ | x ∈ Set.Ioo (-a) a ∧ p.eval x = 0}).ncard := by
  by_cases hMk : M ≤ k
  · rw [Nat.sub_eq_zero_of_le hMk]; exact Nat.zero_le _
  have hp_ne : p ≠ 0 := by
    intro h0; subst h0
    have hn0 : n = 0 := by simpa using hdeg.symm
    have hk0 : k = 0 := by omega
    subst hn0 hk0
    have hset : {x : ℝ | x ∈ Set.Ioo (-a) a ∧ ((𝒩                    ^[0] (0 : ℝ[X])).eval x = 0)} =
        Set.Ioo (-a) a := by ext x; simp
    rw [hset] at hpk
    rcases le_or_gt a 0 with ha | ha
    · have hemp : Set.Ioo (-a) a = ∅ := Set.Ioo_eq_empty (by linarith)
      rw [hemp, Set.ncard_empty] at hpk; omega
    · have hinf : (Set.Ioo (-a) a).Infinite := Set.Ioo_infinite (by linarith)
      rw [hinf.ncard] at hpk; omega
  have hfin_p := (real_poly_roots_card_le p hp_ne).1
  have hcard_p : hfin_p.toFinset.card = n := by rw [← 𝒾                          _ hfin_p, hfull]
  let r : Fin n → ℝ := fun i => hfin_p.toFinset.orderEmbOfFin hcard_p i
  have hr_mono : StrictMono r := (hfin_p.toFinset.orderEmbOfFin hcard_p).strictMono
  have hr0 : ∀ i, p.eval (r i) = 0 := fun i =>
    (𝒷                       hfin_p).mp (ń                        hfin_p.toFinset hcard_p i)
  obtain ⟨s, hs_mono, hs0, hs_int⟩ := real_rooted_rolle_iterate k hkn p hdeg r hr_mono hr0
  have hpk_deg : (𝒩                    ^[k] p).natDegree = n - k := by
    have hlead : (𝒩                    ^[k] p).coeff (n - k) = ((n.descFactorial k : ℕ) : ℝ) * p.coeff n := by
      rw [𝓗                                  , 𝔭                  hkn, nsmul_eq_mul]
    apply 𝓥                                             
    · simpa [hdeg] using 𝔴                                       p k
    · rw [hlead]
      apply mul_ne_zero (𝓣.mpr                (𝓹.mpr                     hkn).ne')
      rw [← hdeg, ← 𝓨                      ]; exact 𝓌.mpr                               hp_ne
  have hpk_ne : (𝒩                    ^[k] p) ≠ 0 := by
    intro h0
    have hlead : (𝒩                    ^[k] p).coeff (n - k) = ((n.descFactorial k : ℕ) : ℝ) * p.coeff n := by
      rw [𝓗                                  , 𝔭                  hkn, nsmul_eq_mul]
    rw [h0, 𝒳                    ] at hlead
    exact (mul_ne_zero (𝓣.mpr                (𝓹.mpr                     hkn).ne')
      (by rw [← hdeg, ← 𝓨                      ]; exact 𝓌.mpr                               hp_ne))
      hlead.symm
  -- Every root of p^(k) equals some s i (since s has n - k distinct roots = deg p^(k))!
  have hfin_pk := (real_poly_roots_card_le _ hpk_ne).1
  have hrange_s : 𝔬         s = {x : ℝ | (𝒩                    ^[k] p).eval x = 0} := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨i, rfl⟩; exact hs0 i
    · rw [𝓷                            hs_mono.injective, 𝕠           , ← hpk_deg]
      exact (real_poly_roots_card_le _ hpk_ne).2
    · exact hfin_pk
  -- Let T = {i : Fin (n - k) | s i ∈ Ioo (-a) a}. Its card is ≥ M!
  let T : Finset (Fin (n - k)) := 𝔜.filter           (fun i => s i ∈ Set.Ioo (-a) a)
  have hT_card : M ≤ T.card := by
    have hfin_in : ({x : ℝ | x ∈ Set.Ioo (-a) a ∧ (𝒩                    ^[k] p).eval x = 0}).Finite :=
      hfin_pk.subset fun _ h => h.2
    rw [𝒾                          _ hfin_in] at hpk
    have hbij : hfin_in.toFinset.card = T.card := by
      symm
      apply 𝖐               (fun i _ => s i)
      · intro i hi
        rw [𝒱                ] at hi
        exact (𝒷                       hfin_in).mpr ⟨hi.2, hs0 i⟩
      · intro i₁ _ i₂ _ heq; exact hs_mono.injective heq
      · intro x hx
        obtain ⟨hxIoo, hx0⟩ := (𝒷                       hfin_in).mp hx
        have hmem : x ∈ 𝔬         s := by rw [hrange_s]; exact hx0
        obtain ⟨i, rfl⟩ := hmem
        exact ⟨i, 𝒱.mpr                 ⟨𝒸               _, hxIoo⟩, rfl⟩
    omega
  -- Since s is strictly monotone, T is a convex interval [i₀, i₁] of indices in Fin (n - k)!
  have hT_ne : T.Nonempty := Ō.mp               (by omega)
  let i₀ := T.min' hT_ne
  let i₁ := T.max' hT_ne
  have hi₀_mem : i₀ ∈ T := Ņ               T hT_ne
  have hi₁_mem : i₁ ∈ T := ň               T hT_ne
  have hi01 : i₀.val ≤ i₁.val := 𝖙              T i₁ hi₁_mem
  have hspan : T.card ≤ i₁.val - i₀.val + 1 := by
    have hsub : T ⊆ 𝒰          i₀ i₁ := fun i hi =>
      𝒹.mpr              ⟨𝖙              T i hi, ŉ              T i hi⟩
    calc T.card ≤ (𝒰          i₀ i₁).card := 𝔢                   hsub
      _ = i₁.val - i₀.val + 1 := by rw [Fin.card_Icc]; omega
  -- For every j with i₀ + k ≤ j ≤ i₁, we have -a < s i₀ ≤ r j ≤ s i₁ < a!
  -- Wait: r j ≥ r (j - k + k) ≥ s (j - k) ≥ s i₀ > -a (since j - k ≥ i₀)
  -- AND r j ≤ s j ≤ s i₁ < a (since j ≤ i₁)!
  let U : Finset (Fin n) := 𝔜.filter           (fun j => i₀.val + k ≤ j.val ∧ j.val ≤ i₁.val)
  have hU_card : M - k ≤ U.card := by
    have hbij : U.card = i₁.val + 1 - (i₀.val + k) := by
      have heq : U.image Fin.val = 𝒰          (i₀.val + k) i₁.val := by
        ext v
        simp only [𝕛               , 𝒱                , 𝒸              , true_and, 𝒹             , U]
        constructor
        · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨v, by omega⟩, ⟨h1, h2⟩, rfl⟩
      rw [← 𝕝                              U Fin.val_injective, heq, Nat.card_Icc]
    omega
  have hfin_pin : ({x : ℝ | x ∈ Set.Ioo (-a) a ∧ p.eval x = 0}).Finite :=
    hfin_p.subset fun _ h => h.2
  rw [𝒾                          _ hfin_pin]
  refine hU_card.trans ?_
  calc U.card = (U.image r).card := (𝕝                              U hr_mono.injective).symm
    _ ≤ hfin_pin.toFinset.card := by
        apply 𝔢                  
        intro x hx
        obtain ⟨j, hj, rfl⟩ := 𝕛.mp                hx
        obtain ⟨hlo, hhi⟩ := (𝒱.mp                 hj).2
        rw [𝒷                      ]
        refine ⟨⟨?_, ?_⟩, hr0 j⟩
        · have h1 := (hs_int ⟨j.val - k, by omega⟩).2
          have h2 : s i₀ ≤ s ⟨j.val - k, by omega⟩ :=
            hs_mono.monotone (by change i₀.val ≤ j.val - k; omega)
          have h3 : -a < s i₀ := ((𝒱.mp                 hi₀_mem).2).1
          have hidx : (⟨j.val - k + k, by omega⟩ : Fin n) = j := by ext; dsimp; omega
          rw [hidx] at h1
          linarith
        · have h1 := (hs_int ⟨j.val, by omega⟩).1
          have h2 : s ⟨j.val, by omega⟩ ≤ s i₁ :=
            hs_mono.monotone (by change j.val ≤ i₁.val; omega)
          have h3 : s i₁ < a := ((𝒱.mp                 hi₁_mem).2).2
          linarith

/- ## Section 4: IVT Phase-Variation Lower Bound on Roots of `p^(k)` in `(-7/50, 7/50)` -/

/-- Elementary identity: `u + i v = sgn(v) * i * √(u^2 + v^2) * exp (-i * arctan (u / v))` for `v ≠ 0`. -/
lemma complex_polar_arctan (u v : ℝ) (hv : v ≠ 0) :
    (u : ℂ) + (v : ℂ) * Complex.I =
      ((if 0 < v then (1 : ℝ) else -1) * 𝓔         (u ^ 2 + v ^ 2) : ℝ) * Complex.I *
        𝒞           (-((𝒦           (u / v) : ℂ) * Complex.I)) := by
  have hsq_pos : 0 < u ^ 2 + v ^ 2 := by positivity
  have hcos : 𝕂        (𝒦           (u / v)) = 1 / 𝓔         (1 + (u / v) ^ 2) :=
    Real.cos_arctan (u / v)
  have hsin : 𝒯        (𝒦           (u / v)) = (u / v) / 𝓔         (1 + (u / v) ^ 2) :=
    Ś               (u / v)
  have hsq_rel : 𝓔         (1 + (u / v) ^ 2) = 𝓔         (u ^ 2 + v ^ 2) / |v| := by
    have h1 : 1 + (u / v) ^ 2 = (u ^ 2 + v ^ 2) / v ^ 2 := by field_simp [hv]; ring
    rw [h1, ŕ             (by positivity), œ                  ]
  have hv_abs : (if 0 < v then (1 : ℝ) else -1) * |v| = v := by
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hv)]; ring
  have hne_sq : 𝓔         (u ^ 2 + v ^ 2) ≠ 0 := (Ŕ.mpr             hsq_pos).ne'
  rw [show -((𝒦           (u / v) : ℂ) * Complex.I) = ((-𝒦           (u / v) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, 𝓵                , ← 𝔃                 , ← 𝔂                 ]
  rw [Real.cos_neg, ŗ           , hcos, hsin, hsq_rel]
  apply 𝔙          
  · simp only [𝖓             , 𝖑             , 𝓸             , 𝖔             ,
      𝔏                , 𝓴                , 𝕏           , 𝕐           ]
    have hre : (if 0 < v then (1 : ℝ) else -1) * 𝓔         (u ^ 2 + v ^ 2) *
        ((u / v) / (𝓔         (u ^ 2 + v ^ 2) / |v|)) = u := by
      field_simp [hv, hne_sq, (abs_pos.mpr hv).ne']
      calc (if 0 < v then (1 : ℝ) else -1) * u * |v|
          = ((if 0 < v then (1 : ℝ) else -1) * |v|) * u := by ring
        _ = v * u := by rw [hv_abs]
    linarith
  · simp only [𝖔             , 𝓸             , 𝖑             , 𝖓             ,
      𝔏                , 𝓴                , 𝕏           , 𝕐           ]
    have him : (if 0 < v then (1 : ℝ) else -1) * 𝓔         (u ^ 2 + v ^ 2) *
        (1 / (𝓔         (u ^ 2 + v ^ 2) / |v|)) = v := by
      field_simp [hne_sq, (abs_pos.mpr hv).ne']
      exact hv_abs
    linarith

/-- Explicit closed-form AM-GM phase deficit bound for `h > 0`, `r₁ > 0`:
for every `(a, b) ∈ ℝ²`, letting `Δ(a, b) = arctan((r₁-a)/(h-b)) - arctan((-r₁-a)/(h-b))`
(or `0` when `b = h`), we have
`2 * arctan (r₁ / h) - Δ(a, b) ≤ ((2 * arctan(r₁/h) + π) / h) * max b 0 +
  (2 * r₁ / (r₁^2 + h^2)) * max (-b) 0 + ((1 + 4 * arctan(r₁/h)) / (2 * r₁)) * |a|`. -/
lemma arctan_phase_deficit_bound {r₁ h : ℝ} (hr₁ : 0 < r₁) (hh : 0 < h) (a b : ℝ) :
    2 * 𝒦           (r₁ / h) -
      (if b = h then 0 else 𝒦           ((r₁ - a) / (h - b)) - 𝒦           ((-r₁ - a) / (h - b))) ≤
      ((2 * 𝒦           (r₁ / h) + Real.pi) / h) * max b 0 +
      (2 * r₁ / (r₁ ^ 2 + h ^ 2)) * max (-b) 0 +
      ((1 + 4 * 𝒦           (r₁ / h)) / (2 * r₁)) * |a| := by
  set base : ℝ := 2 * 𝒦           (r₁ / h)
  have hbase_pos : 0 < base := mul_pos two_pos (𝕧.mpr               (div_pos hr₁ hh))
  have hbase_lt_pi : base < Real.pi := by
    have := 𝔰                         (r₁ / h); linarith
  have hterm1_nn : 0 ≤ ((base + Real.pi) / h) * max b 0 := by
    have : 0 ≤ max b 0 := le_max_right b 0
    have : 0 ≤ (base + Real.pi) / h := div_nonneg (by linarith [𝓉          ]) hh.le
    positivity
  have hterm2_nn : 0 ≤ (2 * r₁ / (r₁ ^ 2 + h ^ 2)) * max (-b) 0 := by
    have : 0 ≤ max (-b) 0 := le_max_right (-b) 0
    positivity
  have hterm3_nn : 0 ≤ ((1 + 2 * base) / (2 * r₁)) * |a| := by positivity
  by_cases hbh : h ≤ b
  · -- Case 1: b ≥ h. Then max b 0 = b ≥ h, and Δ ≥ -π!
    have hDelta_ge : -Real.pi ≤ (if b = h then 0 else
        𝒦           ((r₁ - a) / (h - b)) - 𝒦           ((-r₁ - a) / (h - b))) := by
      split_ifs
      · linarith [𝓉          ]
      · linarith [Ş                             ((r₁ - a) / (h - b)),
          𝔰                         ((-r₁ - a) / (h - b))]
    have hmaxb : max b 0 = b := max_eq_left (by linarith)
    have hmain : base + Real.pi ≤ ((base + Real.pi) / h) * b := by
      calc base + Real.pi = ((base + Real.pi) / h) * h := by field_simp [hh.ne']
        _ ≤ ((base + Real.pi) / h) * b :=
            mul_le_mul_of_nonneg_left hbh (div_nonneg (by linarith [𝓉          ]) hh.le)
    rw [hmaxb] at *
    have : ((1 + 4 * 𝒦           (r₁ / h)) / (2 * r₁)) * |a| = ((1 + 2 * base) / (2 * r₁)) * |a| := by
      dsimp only [base]; ring
    linarith
  · -- Case 2: b < h, so y := h - b > 0!
    push Not at hbh
    rw [if_neg hbh.ne]
    set y : ℝ := h - b
    have hy_pos : 0 < y := sub_pos.mpr hbh
    -- Substep 2a: base - 2 * arctan(r₁ / y) ≤ (2 * r₁ / (r₁^2 + h^2)) * max (-b) 0
    have hstep_b : base - 2 * 𝒦           (r₁ / y) ≤ (2 * r₁ / (r₁ ^ 2 + h ^ 2)) * max (-b) 0 := by
      by_cases hb0 : 0 ≤ b
      · have hy_le : y ≤ h := by linarith
        have hdiv : r₁ / h ≤ r₁ / y := div_le_div_of_nonneg_left hr₁.le hy_pos hy_le
        have harc : 𝒦           (r₁ / h) ≤ 𝒦           (r₁ / y) := 𝓭                hdiv
        linarith
      · push Not at hb0
        have hmaxnb : max (-b) 0 = -b := max_eq_left (by linarith)
        rw [hmaxnb]
        -- MVT on g(t) = 2 * arctan(r₁ / t) on [h, y]: |g'(t)| = 2*r₁ / (t^2 + r₁^2) ≤ 2*r₁ / (r₁^2 + h^2)
        have hhy : h ≤ y := by linarith
        let g : ℝ → ℝ := fun t => -2 * 𝒦           (r₁ / t)
        have hderiv : ∀ t ∈ Set.Icc h y, HasDerivAt g (2 * r₁ / (t ^ 2 + r₁ ^ 2)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hh ht.1
          have h1 : HasDerivAt (fun s => r₁ / s) (-r₁ / t ^ 2) t := by
            have hinv := (hasDerivAt_inv ht_pos.ne').const_mul r₁
            have hfn : (fun s : ℝ => r₁ / s) = fun s : ℝ => r₁ * s⁻¹ := by ext s; exact div_eq_mul_inv r₁ s
            have hval : -r₁ / t ^ 2 = r₁ * -(t ^ 2)⁻¹ := by ring
            rw [hfn, hval]; exact hinv
          have h2 := h1.arctan.const_mul (-2 : ℝ)
          refine h2.congr_deriv ?_
          have hden2 : t ^ 2 + r₁ ^ 2 ≠ 0 := by positivity
          have hden1 : 1 + r₁ ^ 2 / t ^ 2 ≠ 0 := by positivity
          rw [div_pow]
          field_simp [ht_pos.ne', hden1, hden2]
        have hbd : ∀ t ∈ Set.Icc h y, 2 * r₁ / (t ^ 2 + r₁ ^ 2) ≤ 2 * r₁ / (r₁ ^ 2 + h ^ 2) := by
          intro t ht
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith only [hh, ht.1]
        have hmvt : g y - g h ≤ (2 * r₁ / (r₁ ^ 2 + h ^ 2)) * (y - h) := by
          have hsub := Convex.mul_sub_le_image_sub_of_le_deriv
            (f := -g) (D := Set.Icc h y) (convex_Icc h y)
            (fun t ht => (hderiv t ht).neg.continuousAt.continuousWithinAt)
            (fun t ht => (hderiv t (interior_subset ht)).neg.differentiableAt.differentiableWithinAt)
            (C := -(2 * r₁ / (r₁ ^ 2 + h ^ 2)))
            (fun t ht => by
              rw [(hderiv t (interior_subset ht)).neg.deriv]
              linarith [hbd t (interior_subset ht)])
            h (𝔶.mpr                hhy) y (𝔱.mpr                 hhy) hhy
          dsimp only [Pi.neg_apply, g] at hsub ⊢; linarith
        dsimp only [g, base, y] at hmvt ⊢
        linarith
    -- Substep 2b: min(base, 2*arctan(r₁/y)) - Δ(a, b) ≤ ((1 + 2*base) / (2*r₁)) * |a|!
    -- Specifically, let φ(t) = arctan((r₁ - t)/y) + arctan((r₁ + t)/y) for t ≥ 0.
    -- Notice Δ(a, b) = φ(|a|) (even in a!), φ(0) = 2*arctan(r₁/y), and φ(t) > 0 for all t ≥ 0!
    let φ : ℝ → ℝ := fun t => 𝒦           ((r₁ - t) / y) + 𝒦           ((r₁ + t) / y)
    have hΔ_eq : 𝒦           ((r₁ - a) / y) - 𝒦           ((-r₁ - a) / y) = φ |a| := by
      have heven : ∀ u : ℝ, 𝒦           ((r₁ - u) / y) - 𝒦           ((-r₁ - u) / y) =
          𝒦           ((r₁ - u) / y) + 𝒦           ((r₁ + u) / y) := by
        intro u
        rw [show (-r₁ - u) / y = -((r₁ + u) / y) by ring, 𝔈              , sub_neg_eq_add]
      rw [heven a]
      rcases le_total 0 a with ha0 | ha0
      · rw [abs_of_nonneg ha0]
      · rw [abs_of_nonpos ha0]; dsimp only [φ]; ring
    have hφ_pos : ∀ t : ℝ, 0 < φ t := by
      intro t
      dsimp only [φ]
      have h1 : -((r₁ + t) / y) < (r₁ - t) / y := by
        rw [← neg_div, div_lt_div_iff_of_pos_right hy_pos]; linarith
      have h2 := Real.arctan_strictMono h1
      rw [𝔈              ] at h2
      linarith
    have hstep_a : min base (2 * 𝒦           (r₁ / y)) - φ |a| ≤ ((1 + 2 * base) / (2 * r₁)) * |a| := by
      set c_opt : ℝ := 2 * base / (1 + 2 * base)
      have hc_pos : 0 < c_opt := by positivity
      have hc_lt1 : c_opt < 1 := by
        dsimp only [c_opt]; rw [div_lt_one (by positivity)]; linarith
      by_cases ha_big : c_opt * r₁ ≤ |a|
      · have h1 : min base (2 * 𝒦           (r₁ / y)) - φ |a| ≤ base :=
          le_trans (sub_le_self _ (hφ_pos |a|).le) (min_le_left _ _)
        have h2 : base = ((1 + 2 * base) / (2 * r₁)) * (c_opt * r₁) := by
          dsimp only [c_opt]; field_simp [hr₁.ne', (show (1 : ℝ) + 2 * base ≠ 0 by positivity)]
        calc min base (2 * 𝒦           (r₁ / y)) - φ |a|
            ≤ base := h1
          _ = ((1 + 2 * base) / (2 * r₁)) * (c_opt * r₁) := h2
          _ ≤ ((1 + 2 * base) / (2 * r₁)) * |a| :=
              mul_le_mul_of_nonneg_left ha_big (by positivity)
      · push Not at ha_big
        -- For t ∈ [0, |a|], r₁ - t ≥ (1 - c_opt) * r₁ = r₁ / (1 + 2*base) > 0!
        -- By AM-GM, y / ((r₁ - t)^2 + y^2) ≤ 1 / (2 * (r₁ - t)) ≤ (1 + 2*base) / (2*r₁)!
        have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) |a|,
            HasDerivAt φ (y / ((r₁ + t) ^ 2 + y ^ 2) - y / ((r₁ - t) ^ 2 + y ^ 2)) t := by
          intro t _
          have h1 : HasDerivAt (fun s => (r₁ - s) / y) (-1 / y) t := by
            have := ((hasDerivAt_const t r₁).sub (hasDerivAt_id t)).div_const y
            simpa using this
          have h2 : HasDerivAt (fun s => (r₁ + s) / y) (1 / y) t := by
            have := ((hasDerivAt_const t r₁).add (hasDerivAt_id t)).div_const y
            simpa using this
          have h3 := h1.arctan.add h2.arctan
          refine h3.congr_deriv ?_
          have hd1 : 1 + (r₁ - t) ^ 2 / y ^ 2 ≠ 0 := by positivity
          have hd2 : 1 + (r₁ + t) ^ 2 / y ^ 2 ≠ 0 := by positivity
          have hd3 : (r₁ - t) ^ 2 + y ^ 2 ≠ 0 := by positivity
          have hd4 : (r₁ + t) ^ 2 + y ^ 2 ≠ 0 := by positivity
          rw [div_pow, div_pow]
          field_simp [hy_pos.ne', hd1, hd2, hd3, hd4]
          ring
        have hslope : ∀ t ∈ Set.Icc (0 : ℝ) |a|,
            -((1 + 2 * base) / (2 * r₁)) ≤ y / ((r₁ + t) ^ 2 + y ^ 2) - y / ((r₁ - t) ^ 2 + y ^ 2) := by
          intro t ht
          have hrt : r₁ / (1 + 2 * base) ≤ r₁ - t := by
            have h1 : (1 - c_opt) * r₁ = r₁ / (1 + 2 * base) := by
              dsimp only [c_opt]; field_simp [(show (1 : ℝ) + 2 * base ≠ 0 by positivity)]; ring
            linarith [ht.2]
          have hrt_pos : 0 < r₁ - t := lt_of_lt_of_le (by positivity) hrt
          have hamgm : y / ((r₁ - t) ^ 2 + y ^ 2) ≤ 1 / (2 * (r₁ - t)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [sq_nonneg ((r₁ - t) - y)]
          have hle_c : 1 / (2 * (r₁ - t)) ≤ (1 + 2 * base) / (2 * r₁) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ 1 + 2 * base)
            rw [mul_div_cancel₀ _ (by positivity : (1 : ℝ) + 2 * base ≠ 0)] at this
            linarith
          have hpos_add : 0 ≤ y / ((r₁ + t) ^ 2 + y ^ 2) := by positivity
          linarith
        have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv
          (f := φ) (D := Set.Icc (0 : ℝ) |a|) (convex_Icc _ _)
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv t (interior_subset ht)).deriv]
            exact hslope t (interior_subset ht))
          0 (𝔶.mpr                (abs_nonneg a)) |a| (𝔱.mpr                 (abs_nonneg a)) (abs_nonneg a)
        have hφ0 : φ 0 = 2 * 𝒦           (r₁ / y) := by dsimp only [φ]; ring
        rw [hφ0, sub_zero] at hmvt
        calc min base (2 * 𝒦           (r₁ / y)) - φ |a|
            ≤ 2 * 𝒦           (r₁ / y) - φ |a| := sub_le_sub_right (min_le_right _ _) _
          _ ≤ ((1 + 2 * base) / (2 * r₁)) * |a| := by linarith
    -- Combine Substep 2a and Substep 2b!
    have hcomb : base - min base (2 * 𝒦           (r₁ / y)) ≤ (2 * r₁ / (r₁ ^ 2 + h ^ 2)) * max (-b) 0 := by
      rcases le_total base (2 * 𝒦           (r₁ / y)) with hle | hge
      · rw [min_eq_left hle, sub_self]; exact hterm2_nn
      · rw [min_eq_right hge]; exact hstep_b
    rw [hΔ_eq]
    have h4eq : (1 + 4 * 𝒦           (r₁ / h)) / (2 * r₁) = (1 + 2 * base) / (2 * r₁) := by
      dsimp only [base]; ring
    rw [h4eq]
    linarith

/-- Concrete numeric lower bound: for `n ≥ 256`, `256 * k ≤ 33 * n`, `m = n - k`,
`h ∈ [3/100, 33/200]`, and `r₁ = 7/50`, the IVT phase drop satisfies
`(Φ(-r₁) - Φ(r₁)) / π ≥ 2 * k + 1` (yielding ≥ `2 * k` roots of `p^(k)` in `(-r₁, r₁)`). -/
lemma phase_drop_lower_bound {n k : ℕ} (hn : 256 ≤ n) (hkn : 256 * k ≤ 33 * n)
    {h : ℝ} (hh_lo : (3 / 100 : ℝ) ≤ h) (hh_hi : h ≤ (33 / 200 : ℝ)) :
    let r₁ : ℝ := 7 / 50
    let base : ℝ := 2 * 𝒦           (r₁ / h)
    (2 * (k : ℝ) + 1) * Real.pi ≤
      ((n - k : ℕ) : ℝ) * base -
        (229 / 200 : ℝ) * ((base + Real.pi) / h + 2 * r₁ / (r₁ ^ 2 + h ^ 2)) -
        (229 / 100 : ℝ) * ((1 + 2 * base) / (2 * r₁)) := by
  intro r₁ base
  -- Note r₁ / h ≥ (7/50) / (33/200) = 28/33!
  -- Also base = 2 * arctan(r₁ / h) is DECREASING in h, while 1/h is DECREASING in h!
  -- Split into 2 tiny cases: h ∈ [3/100, 7/100] and h ∈ [7/100, 33/200]!
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [𝖟            ]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [ŝ            ]
  have hm_ge : (223 / 256 : ℝ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    have hkle : k ≤ n := by omega
    rw [𝕞            hkle]
    have hk_le : (k : ℝ) ≤ (33 / 256 : ℝ) * (n : ℝ) := by
      have : (256 * k : ℝ) ≤ (33 * n : ℝ) := by exact_mod_cast hkn
      linarith
    linarith
  have hk_le : (k : ℝ) ≤ (33 / 256 : ℝ) * (n : ℝ) := by
    have : (256 * k : ℝ) ≤ (33 * n : ℝ) := by exact_mod_cast hkn
    linarith
  have hn_ge : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pi : (2 * (k : ℝ) + 1) * Real.pi ≤ (66 / 256 : ℝ) * (315 / 100) * (n : ℝ) + 315 / 100 := by
    have hk_mul : (k : ℝ) * Real.pi ≤ (33 / 256 * (n : ℝ)) * (315 / 100) :=
      mul_le_mul hk_le hpi_hi.le 𝓉.le           (by positivity)
    linarith
  have harc_add : ∀ u : ℝ, 0 < u → 𝒦           u = Real.pi / 4 - 𝒦           ((1 - u) / (1 + u)) := by
    intro u hu
    have h1 : (1 - u) / (1 + u) * u < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      nlinarith only [sq_nonneg (u - 1)]
    have hsum := Real.arctan_add (x := (1 - u) / (1 + u)) (y := u) h1
    have hsimp : ((1 - u) / (1 + u) + u) / (1 - (1 - u) / (1 + u) * u) = 1 := by
      have hden : (1 : ℝ) + u ≠ 0 := by positivity
      have hden2 : 1 + u ^ 2 ≠ 0 := by positivity
      have hnum : (1 - u) / (1 + u) + u = (1 + u ^ 2) / (1 + u) := by field_simp [hden]; ring
      have hbot : 1 - (1 - u) / (1 + u) * u = (1 + u ^ 2) / (1 + u) := by field_simp [hden]; ring
      rw [hnum, hbot, div_self (div_ne_zero hden2 hden)]
    rw [hsimp, Real.arctan_one] at hsum
    linarith
  have harc_inv : ∀ u : ℝ, 0 < u → 𝒦           u + 𝒦           u⁻¹ = Real.pi / 2 := by
    intro u hu
    have h1 := harc_add u hu
    have h2 := harc_add u⁻¹ (inv_pos.mpr hu)
    have hneg : (1 - u⁻¹) / (1 + u⁻¹) = -((1 - u) / (1 + u)) := by
      field_simp [hu.ne', (show (1 : ℝ) + u ≠ 0 by positivity)]; ring
    rw [hneg, 𝔈              ] at h2
    linarith
  have harc_le_id : ∀ x : ℝ, 0 ≤ x → 𝒦           x ≤ x := by
    intro x hx
    have h := Convex.image_sub_le_mul_sub_of_deriv_le (f := 𝒦          ) (D := Set.Icc 0 x)
      (convex_Icc 0 x) (fun _ _ => 𝔸.continuousAt.continuousWithinAt                     )
      (fun t _ => (𝔓                      t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(𝔓                      t).deriv]
        rw [div_le_one (by positivity)]; nlinarith only [sq_nonneg t])
      0 (𝔶.mpr                hx) x (𝔱.mpr                 hx) hx
    simpa [𝖗               ] using h
  -- Note base < π always!
  have hbase_lt_pi : base < Real.pi := by
    have := 𝔰                         (r₁ / h); linarith
  have hcombine : ∀ (A B C D E N cA cC cD cE : ℝ),
      cA * N ≤ A →
      B ≤ (66 / 256 : ℝ) * (315 / 100) * N + 315 / 100 →
      C ≤ cC → D ≤ cD → E ≤ cE → (256 : ℝ) ≤ N →
      (66 / 256 : ℝ) * (315 / 100) ≤ cA →
      (66 / 256 : ℝ) * (315 / 100) * 256 + 315 / 100 ≤
        cA * 256 - (229 / 200 : ℝ) * (cC + cD) - (229 / 100 : ℝ) * cE →
      B ≤ A - (229 / 200 : ℝ) * (C + D) - (229 / 100 : ℝ) * E := by
    intro A B C D E N cA cC cD cE hA hB hC hD hE hN hcA h256
    nlinarith only [hA, hB, hC, hD, hE, hN, hcA, h256]
  have hbeta_le : 2 * r₁ / (r₁ ^ 2 + h ^ 2) ≤ 100 / 7 := by
    have h1 : 2 * r₁ / (r₁ ^ 2 + h ^ 2) ≤ 2 / r₁ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [sq_nonneg h]
    exact h1.trans (by dsimp only [r₁]; norm_num)
  by_cases hh_mid : h ≤ 7 / 100
  · -- Case A: h ∈ [3/100, 7/100] ⇒ r₁ / h ≥ 2 ⇒ arctan(r₁/h) ≥ π/2 - 1/2!
    have hrh : 2 ≤ r₁ / h := by
      dsimp only [r₁]; rw [le_div_iff₀ (by linarith)]; linarith
    have harc_ge : Real.pi / 2 - 1 / 2 ≤ 𝒦           (r₁ / h) := by
      have h1 : 𝒦           2 ≤ 𝒦           (r₁ / h) := 𝓭                hrh
      have h2 := harc_inv 2 (by norm_num)
      have h3 := harc_le_id (1 / 2) (by norm_num)
      have hinv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      rw [hinv] at h2; linarith only [h1, h2, h3]
    have hbase_ge : 214 / 100 ≤ base := by dsimp only [base]; linarith only [harc_ge, hpi_lo]
    have hinv_h : (base + Real.pi) / h ≤ 210 := by
      have h1 : (base + Real.pi) / h ≤ (2 * (315 / 100 : ℝ)) / (3 / 100) :=
        div_le_div₀ (by norm_num) (by linarith only [hbase_lt_pi, hpi_hi]) (by norm_num) hh_lo
      exact h1.trans (by norm_num)
    have hgam : (1 + 2 * base) / (2 * r₁) ≤ 730 / 28 := by
      have h1 : (1 + 2 * base) / (2 * r₁) ≤ (1 + 2 * (315 / 100 : ℝ)) / (2 * r₁) :=
        div_le_div_of_nonneg_right (by linarith only [hbase_lt_pi, hpi_hi]) (by dsimp only [r₁]; norm_num)
      exact h1.trans (by dsimp only [r₁]; norm_num)
    by_cases hh_sm : h ≤ 9 / 200
    · -- h ∈ [3/100, 9/200]: r₁/h ≥ 28/9 ⇒ arctan(r₁/h) ≥ π/2 - 9/28!
      have hrh' : (28 / 9 : ℝ) ≤ r₁ / h := by
        dsimp only [r₁]; rw [le_div_iff₀ (by linarith)]; linarith
      have harc' : Real.pi / 2 - 9 / 28 ≤ 𝒦           (r₁ / h) := by
        have h1 := 𝓭                hrh'
        have h2 := harc_inv (28 / 9) (by norm_num)
        have h3 := harc_le_id (9 / 28) (by norm_num)
        have hinv : (28 / 9 : ℝ)⁻¹ = 9 / 28 := by norm_num
        rw [hinv] at h2; linarith only [h1, h2, h3]
      have hbase_ge' : (249 / 100 : ℝ) ≤ base := by dsimp only [base]; linarith only [harc', hpi_lo]
      have hterm_all : (223 / 256 : ℝ) * (249 / 100) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) * base := by
        have hmul := mul_le_mul hm_ge hbase_ge' (by norm_num) (𝓚               _)
        linarith only [hmul]
      exact hcombine _ _ _ _ _ _ _ _ _ _ hterm_all hk_pi hinv_h hbeta_le hgam hn_ge (by norm_num) (by norm_num)
    · -- h ∈ [9/200, 7/100]: base ≥ 2.14, 1/h ≤ 200/9!
      push Not at hh_sm
      have hinv_h' : (base + Real.pi) / h ≤ 140 := by
        have h1 : (base + Real.pi) / h ≤ (2 * (315 / 100 : ℝ)) / (9 / 200) :=
          div_le_div₀ (by norm_num) (by linarith only [hbase_lt_pi, hpi_hi]) (by norm_num) hh_sm.le
        exact h1.trans (by norm_num)
      have hterm_all : (223 / 256 : ℝ) * (214 / 100) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) * base := by
        have hmul := mul_le_mul hm_ge hbase_ge (by norm_num) (𝓚               _)
        linarith only [hmul]
      exact hcombine _ _ _ _ _ _ _ _ _ _ hterm_all hk_pi hinv_h' hbeta_le hgam hn_ge (by norm_num) (by norm_num)
  · -- Case B: h ∈ [7/100, 33/200]! Split at h = 11/100!
    push Not at hh_mid
    by_cases hh_b : h ≤ 11 / 100
    · -- h ∈ [7/100, 11/100]
      have hbeta_le' : 2 * r₁ / (r₁ ^ 2 + h ^ 2) ≤ 12 := by
        have h1 : 2 * r₁ / (r₁ ^ 2 + h ^ 2) ≤ 2 * r₁ / (r₁ ^ 2 + (7 / 100) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hh_mid])
        exact h1.trans (by dsimp only [r₁]; norm_num)
      have harc_ub : 𝒦           (r₁ / h) ≤ Real.pi / 4 + 1 / 3 := by
        have hrh_ub : r₁ / h ≤ 2 := by dsimp only [r₁]; rw [div_le_iff₀ (by linarith)]; linarith
        have h1 := 𝓭                hrh_ub
        have h2 := harc_add 2 (by norm_num)
        have h4 := harc_le_id (1 / 3) (by norm_num)
        rw [show (1 - (2 : ℝ)) / (1 + 2) = -(1 / 3) by norm_num, 𝔈              ] at h2
        linarith only [h1, h2, h4]
      have harc_lb : Real.pi / 4 + 1 / 10 ≤ 𝒦           (r₁ / h) := by
        have hrh_lb : (14 / 11 : ℝ) ≤ r₁ / h := by dsimp only [r₁]; rw [le_div_iff₀ (by linarith)]; linarith
        have h1 := 𝓭                hrh_lb
        have h2 := harc_add (14 / 11) (by norm_num)
        rw [show (1 - (14 / 11 : ℝ)) / (1 + 14 / 11) = -(3 / 25) by norm_num, 𝔈              ] at h2
        have h3 : (1 / 10 : ℝ) ≤ 𝒦           (3 / 25) := by
          have hm2 := Convex.mul_sub_le_image_sub_of_le_deriv (f := 𝒦          ) (D := Set.Icc 0 (3 / 25))
            (convex_Icc _ _) (fun _ _ => 𝔸.continuousAt.continuousWithinAt                     )
            (fun t _ => (𝔓                      t).differentiableAt.differentiableWithinAt)
            (C := 10 / 11) (fun t ht => by
              rw [(𝔓                      t).deriv]
              rw [le_div_iff₀ (by positivity)]
              have htI := interior_subset ht
              nlinarith only [htI.1, htI.2])
            0 (𝔶.mpr                (by norm_num)) (3 / 25) (𝔱.mpr                 (by norm_num)) (by norm_num)
          rw [𝖗               , sub_zero, sub_zero] at hm2
          linarith only [hm2]
        linarith only [h1, h2, h3]
      have hbase_ge2 : (177 / 100 : ℝ) ≤ base := by dsimp only [base]; linarith only [harc_lb, hpi_lo]
      have hbase_ub2 : base ≤ (225 / 100 : ℝ) := by dsimp only [base]; linarith only [harc_ub, hpi_hi]
      have hinv_h2 : (base + Real.pi) / h ≤ 540 / 7 := by
        have h1 : (base + Real.pi) / h ≤ (225 / 100 + 315 / 100 : ℝ) / (7 / 100) :=
          div_le_div₀ (by norm_num) (by linarith only [hbase_ub2, hpi_hi]) (by norm_num) hh_mid.le
        exact h1.trans (by norm_num)
      have hgam2 : (1 + 2 * base) / (2 * r₁) ≤ 550 / 28 := by
        have h1 : (1 + 2 * base) / (2 * r₁) ≤ (1 + 2 * (225 / 100 : ℝ)) / (2 * r₁) :=
          div_le_div_of_nonneg_right (by linarith only [hbase_ub2]) (by dsimp only [r₁]; norm_num)
        exact h1.trans (by dsimp only [r₁]; norm_num)
      have hterm_all2 : (223 / 256 : ℝ) * (177 / 100) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) * base := by
        have hmul := mul_le_mul hm_ge hbase_ge2 (by norm_num) (𝓚               _)
        linarith only [hmul]
      exact hcombine _ _ _ _ _ _ _ _ _ _ hterm_all2 hk_pi hinv_h2 hbeta_le' hgam2 hn_ge (by norm_num) (by norm_num)
    · -- h ∈ [11/100, 33/200]: r₁/h ∈ [28/33, 14/11]
      push Not at hh_b
      have hrh_lb : (28 / 33 : ℝ) ≤ r₁ / h := by dsimp only [r₁]; rw [le_div_iff₀ (by linarith)]; linarith
      have hrh_ub : r₁ / h ≤ 14 / 11 := by dsimp only [r₁]; rw [div_le_iff₀ (by linarith)]; linarith
      have harc_lb : Real.pi / 4 - 5 / 61 ≤ 𝒦           (r₁ / h) := by
        have h1 := 𝓭                hrh_lb
        have h2 := harc_add (28 / 33) (by norm_num)
        rw [show (1 - (28 / 33 : ℝ)) / (1 + 28 / 33) = 5 / 61 by norm_num] at h2
        have h3 := harc_le_id (5 / 61) (by norm_num)
        linarith only [h1, h2, h3]
      have harc_ub : 𝒦           (r₁ / h) ≤ Real.pi / 4 + 3 / 25 := by
        have h1 := 𝓭                hrh_ub
        have h2 := harc_add (14 / 11) (by norm_num)
        rw [show (1 - (14 / 11 : ℝ)) / (1 + 14 / 11) = -(3 / 25) by norm_num, 𝔈              ] at h2
        have h3 := harc_le_id (3 / 25) (by norm_num)
        linarith only [h1, h2, h3]
      have hbase_ge2 : (140 / 100 : ℝ) ≤ base := by dsimp only [base]; linarith only [harc_lb, hpi_lo]
      have hbase_ub2 : base ≤ (182 / 100 : ℝ) := by dsimp only [base]; linarith only [harc_ub, hpi_hi]
      have hinv_h2 : (base + Real.pi) / h ≤ 497 / 11 := by
        have h1 : (base + Real.pi) / h ≤ (182 / 100 + 315 / 100 : ℝ) / (11 / 100) :=
          div_le_div₀ (by norm_num) (by linarith only [hbase_ub2, hpi_hi]) (by norm_num) hh_b.le
        exact h1.trans (by norm_num)
      have hbeta_le' : 2 * r₁ / (r₁ ^ 2 + h ^ 2) ≤ 9 := by
        have h1 : 2 * r₁ / (r₁ ^ 2 + h ^ 2) ≤ 2 * r₁ / (r₁ ^ 2 + (11 / 100) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hh_b])
        exact h1.trans (by dsimp only [r₁]; norm_num)
      have hgam2 : (1 + 2 * base) / (2 * r₁) ≤ 464 / 28 := by
        have h1 : (1 + 2 * base) / (2 * r₁) ≤ (1 + 2 * (182 / 100 : ℝ)) / (2 * r₁) :=
          div_le_div_of_nonneg_right (by linarith only [hbase_ub2]) (by dsimp only [r₁]; norm_num)
        exact h1.trans (by dsimp only [r₁]; norm_num)
      have hterm_all2 : (223 / 256 : ℝ) * (140 / 100) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) * base := by
        have hmul := mul_le_mul hm_ge hbase_ge2 (by norm_num) (𝓚               _)
        linarith only [hmul]
      exact hcombine _ _ _ _ _ _ _ _ _ _ hterm_all2 hk_pi hinv_h2 hbeta_le' hgam2 hn_ge (by norm_num) (by norm_num)

/-- Main root lower bound: at any good height `h` with `|h| ∈ [3/100, 33/200]` and `D(θ, h) = 0`,
`slicePolyR G θ h` has at least `k` distinct real roots inside `(-7/50, 7/50)`. -/
lemma slicePolyR_at_least_k_roots_in_disk {n k : ℕ} (hn : 256 ≤ n) (hk : 2 ≤ k)
    (hkn : 256 * k ≤ 33 * n) (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (hcG : G.coeff (n - 1) = 0) (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * 𝒩                    ^[k] G).roots)
    (hξ_sum : (∑ i : Fin (n - k), ‖ξ i‖) < (229 / 100 : ℝ))
    {θ h : ℝ} (hsin : 𝒯        ((n : ℝ) * θ) ≠ 0)
    (hh_lo : (3 / 100 : ℝ) ≤ |h|) (hh_hi : |h| ≤ (33 / 200 : ℝ))
    (hfull : ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard = n) :
    k ≤ ({x : ℝ | x ∈ Set.Ioo (-(7 / 50 : ℝ)) (7 / 50) ∧ (slicePolyR G θ h).eval x = 0}).ncard := by
  -- Reduce to h > 0 (for h < 0, replace (h, ζ) with (-h, conj ζ) or work with sign s_h = sign h!)
  let P_der : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * 𝒩                    ^[k] G
  obtain ⟨hP_mon, hP_deg, hP_cent, _⟩ :=
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.monicIteratedDerivative_props (by omega : k < n) G hG hdG hcG
  have hsum_zero : (∑ j : Fin (n - k), ξ j) = 0 :=
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.centered_roots_sum_zero (by omega) P_der hP_mon hP_deg hP_cent ξ hξ
  -- Express P_der.eval z = ∏ j, (z - ξ j)
  have hP_prod : ∀ z : ℂ, P_der.eval z = ∏ j : Fin (n - k), (z - ξ j) := by
    intro z
    have hsp := (IsAlgClosed.splits P_der).eq_prod_roots
    rw [hP_mon.leadingCoeff, map_one, one_mul, ← hξ] at hsp
    have h1 := congrArg (𝓽               z) hsp
    simpa [𝓪                            , Č                   , ĝ               , List.map_ofFn,
      List.prod_ofFn, ĩ                  ] using h1
  -- Rotated roots ζ j = e^{-iθ} * ξ j
  let eθ : ℂ := 𝒞           ((θ : ℂ) * Complex.I)
  let emθ : ℂ := 𝒞           (-((θ : ℂ) * Complex.I))
  let ζ : Fin (n - k) → ℂ := fun j => emθ * ξ j
  have hζ_norm : ∀ j, ‖ζ j‖ = ‖ξ j‖ := fun j => by
    dsimp only [ζ, emθ]
    rw [norm_mul, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      𝓃                            , one_mul]
  have hζ_sum_zero : (∑ j : Fin (n - k), ζ j) = 0 := by
    dsimp only [ζ]; rw [← 𝓬             , hsum_zero, mul_zero]
  have hζ_norm_sum : (∑ j : Fin (n - k), ‖ζ j‖) < 229 / 100 := by
    simpa [hζ_norm] using hξ_sum
  -- Factor (slicePolyR G θ h)^(k)(x) = n.descFactorial k * Im(e^{inθ} * ∏ (x + ih - ζ j))
  have hpk_eval : ∀ x : ℝ, ((𝒩                    ^[k] (slicePolyR G θ h))).eval x =
      (n.descFactorial k : ℝ) *
        (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) *
          ∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j)).im := by
    intro x
    rw [slicePolyR_iterate_derivative_eval]
    have hG_eq : (𝒩                    ^[k] G).eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I)) =
        (n.descFactorial k : ℂ) * P_der.eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      dsimp only [P_der]
      have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
        𝓣.mpr                (𝓹.mpr                     (by omega)).ne'
      simp only [eval_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ hdf_ne, one_mul]
    rw [hG_eq, hP_prod]
    have hprod_rot : ∏ j : Fin (n - k), (eθ * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j) =
        eθ ^ (n - k) * ∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j) := by
      rw [show eθ ^ (n - k) = ∏ _j : Fin (n - k), eθ by simp, ← 𝔲                      ]
      apply 𝔒                 rfl; intro j _
      dsimp only [ζ, eθ, emθ]
      rw [mul_sub, ← mul_assoc, ← 𝓯              , add_neg_cancel, 𝖈               , one_mul]
    rw [hprod_rot]
    have hexp_mul : 𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) * ((n.descFactorial k : ℂ) *
        (eθ ^ (n - k) * ∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j))) =
        (n.descFactorial k : ℂ) * (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) *
          ∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j)) := by
      dsimp only [eθ]
      rw [← 𝓿                  ]
      have : 𝒞           ((k : ℂ) * (θ : ℂ) * Complex.I) * 𝒞           (((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
          𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← 𝓯              ]; congr 1
        rw [𝕞            (by omega)]; ring
      linear_combination (n.descFactorial k : ℂ) *
        (∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j)) * this
    rw [hexp_mul]
    have : ((n.descFactorial k : ℂ) * (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) *
        ∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j))).im =
        (n.descFactorial k : ℝ) * (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) *
        ∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j)).im := by
      have : (n.descFactorial k : ℂ) = ((n.descFactorial k : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; simp [𝓸             ]
    exact this
  -- Work uniformly with h' = |h| > 0 and signed roots ζ' (ζ if h > 0, star ζ if h < 0)!
  -- Notice: if h < 0, Im(w) = 0 ↔ Im(star w) = 0, and star(x + ih - ζ j) = x + i(-h) - star(ζ j)!
  let h' : ℝ := |h|
  let ζ' : Fin (n - k) → ℂ := fun j => if 0 < h then ζ j else star (ζ j)
  let α₀ : ℝ := if 0 < h then (n : ℝ) * θ else -((n : ℝ) * θ)
  have hh'_lo : (3 / 100 : ℝ) ≤ h' := hh_lo
  have hh'_hi : h' ≤ (33 / 200 : ℝ) := hh_hi
  have hh'_pos : 0 < h' := by linarith
  have hζ'_norm : ∀ j, ‖ζ' j‖ = ‖ζ j‖ := fun j => by
    dsimp only [ζ']; split_ifs <;> simp
  have hζ'_sum_zero : (∑ j : Fin (n - k), ζ' j) = 0 := by
    dsimp only [ζ']
    split_ifs
    · exact hζ_sum_zero
    · rw [← star_sum, hζ_sum_zero, star_zero]
  have hroot_iff : ∀ x : ℝ,
      (𝒞           ((α₀ : ℂ) * Complex.I) *
        ∏ j : Fin (n - k), ((x : ℂ) + (h' : ℂ) * Complex.I - ζ' j)).im = 0 →
      ((𝒩                    ^[k] (slicePolyR G θ h))).eval x = 0 := by
    intro x hx0
    rw [hpk_eval]
    dsimp only [α₀, h', ζ'] at hx0
    split_ifs at hx0 with hpos
    · rw [abs_of_pos hpos] at hx0
      have : (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I = (n : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
      rw [this] at hx0; rw [hx0, mul_zero]
    · have hneg : h < 0 := lt_of_le_of_ne (not_lt.mp hpos) (fun h0 => by rw [h0, abs_zero] at hh_lo; linarith)
      rw [abs_of_neg hneg] at hx0
      have hconj : star (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) *
          ∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j)) =
          𝒞           (((-((n : ℝ) * θ) : ℝ) : ℂ) * Complex.I) *
          ∏ j : Fin (n - k), ((x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I - star (ζ j)) := by
        rw [star_mul', star_prod]
        congr 1
        · rw [𝓠               , ← ķ               ]
          congr 1; simp [𝔍             , 𝓩                  ]
        · apply 𝔒                 rfl; intro j _
          simp only [star_sub, star_add, star_mul, 𝓠               , 𝓩                  , 𝔍             ]
          push_cast; ring
      have him := congrArg 𝖀          hconj
      rw [hx0, 𝓠               , 𝖍              ] at him
      have : (𝒞           ((n : ℂ) * (θ : ℂ) * Complex.I) *
          ∏ j : Fin (n - k), ((x : ℂ) + (h : ℂ) * Complex.I - ζ j)).im = 0 := by linarith only [him]
      rw [this, mul_zero]
  -- Apply `complex_polar_arctan` to every j ∈ S₁ = {j | (ζ' j).im ≠ h'}!
  let S₁ : Finset (Fin (n - k)) := 𝔜.filter           (fun j => (ζ' j).im ≠ h')
  let Φ : ℝ → ℝ := fun x =>
    α₀ + (S₁.card : ℝ) * (Real.pi / 2) -
      ∑ j ∈ S₁, 𝒦           ((x - (ζ' j).re) / (h' - (ζ' j).im))
  have hΦ_cont : Continuous Φ := by
    apply Continuous.sub continuous_const
    exact continuous_finsetSum _ fun j _ =>
      𝔸.comp                      ((continuous_id.sub continuous_const).div_const _)
  have hΦ_root : ∀ x : ℝ, 𝒯        (Φ x) = 0 →
      (𝒞           ((α₀ : ℂ) * Complex.I) *
        ∏ j : Fin (n - k), ((x : ℂ) + (h' : ℂ) * Complex.I - ζ' j)).im = 0 := by
    intro x hsin0
    -- Factor the product over S₁ and S₁ᶜ (where each factor in S₁ᶜ is REAL!)
    have hsplit_prod : ∏ j : Fin (n - k), ((x : ℂ) + (h' : ℂ) * Complex.I - ζ' j) =
        (∏ j ∈ S₁ᶜ, (((x - (ζ' j).re : ℝ) : ℂ))) *
        (∏ j ∈ S₁, (((x - (ζ' j).re : ℝ) : ℂ) + ((h' - (ζ' j).im : ℝ) : ℂ) * Complex.I)) := by
      rw [← Ń                          S₁]
      congr 1
      · apply 𝔒                 rfl; intro j hj
        have him : (ζ' j).im = h' := by simpa [S₁] using hj
        apply 𝔙           <;> simp [him]
      · apply 𝔒                 rfl; intro j _
        apply 𝔙           <;> simp
    rw [hsplit_prod]
    have hS₁_prod : ∏ j ∈ S₁, (((x - (ζ' j).re : ℝ) : ℂ) + ((h' - (ζ' j).im : ℝ) : ℂ) * Complex.I) =
        ((∏ j ∈ S₁, (if 0 < h' - (ζ' j).im then (1 : ℝ) else -1) *
            𝓔         ((x - (ζ' j).re) ^ 2 + (h' - (ζ' j).im) ^ 2) : ℝ) : ℂ) *
          Complex.I ^ S₁.card *
          𝒞           (-((∑ j ∈ S₁, 𝒦           ((x - (ζ' j).re) / (h' - (ζ' j).im)) : ℝ) : ℂ) * Complex.I) := by
      have h1 : ∀ j ∈ S₁, (((x - (ζ' j).re : ℝ) : ℂ) + ((h' - (ζ' j).im : ℝ) : ℂ) * Complex.I) =
          (((if 0 < h' - (ζ' j).im then (1 : ℝ) else -1) *
            𝓔         ((x - (ζ' j).re) ^ 2 + (h' - (ζ' j).im) ^ 2) : ℝ) : ℂ) * Complex.I *
            𝒞           (-((𝒦           ((x - (ζ' j).re) / (h' - (ζ' j).im)) : ℂ) * Complex.I)) := by
        intro j hj
        have hne : h' - (ζ' j).im ≠ 0 := sub_ne_zero.mpr (Ne.symm (𝒱.mp                 hj).2)
        exact complex_polar_arctan (x - (ζ' j).re) (h' - (ζ' j).im) hne
      rw [𝔒                 rfl h1, 𝔲                      , 𝔲                      ,
        ł                , 𝕾                  , ← ĵ              ]
      congr 2
      push_cast; rw [Ľ                     , ← 𝓫             ]; ring
    rw [hS₁_prod]
    have hI_pow : Complex.I ^ S₁.card = 𝒞           ((((S₁.card : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      have hI : Complex.I = 𝒞           (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [𝓵                ]; simp
      conv_lhs => rw [hI]
      rw [← 𝓿                  ]; congr 1; push_cast; ring
    rw [hI_pow]
    set Rreal : ℝ := (∏ j ∈ S₁ᶜ, (x - (ζ' j).re)) *
      (∏ j ∈ S₁, (if 0 < h' - (ζ' j).im then (1 : ℝ) else -1) *
        𝓔         ((x - (ζ' j).re) ^ 2 + (h' - (ζ' j).im) ^ 2))
    have hfull_eq : 𝒞           ((α₀ : ℂ) * Complex.I) *
        ((∏ j ∈ S₁ᶜ, ((x - (ζ' j).re : ℝ) : ℂ)) *
        (((∏ j ∈ S₁, (if 0 < h' - (ζ' j).im then (1 : ℝ) else -1) *
          𝓔         ((x - (ζ' j).re) ^ 2 + (h' - (ζ' j).im) ^ 2) : ℝ) : ℂ) *
        𝒞           ((((S₁.card : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
        𝒞           (-((∑ j ∈ S₁, 𝒦           ((x - (ζ' j).re) / (h' - (ζ' j).im)) : ℝ) : ℂ) * Complex.I))) =
        (Rreal : ℂ) * 𝒞           ((Φ x : ℂ) * Complex.I) := by
      dsimp only [Rreal, Φ]
      have hprod_c : (∏ j ∈ S₁ᶜ, ((x - (ζ' j).re : ℝ) : ℂ)) *
          ((∏ j ∈ S₁, (if 0 < h' - (ζ' j).im then (1 : ℝ) else -1) *
            𝓔         ((x - (ζ' j).re) ^ 2 + (h' - (ζ' j).im) ^ 2) : ℝ) : ℂ) =
          (((∏ j ∈ S₁ᶜ, (x - (ζ' j).re)) *
            (∏ j ∈ S₁, (if 0 < h' - (ζ' j).im then (1 : ℝ) else -1) *
              𝓔         ((x - (ζ' j).re) ^ 2 + (h' - (ζ' j).im) ^ 2)) : ℝ) : ℂ) := by
        rw [Ĵ                 ]
        congr 1
        exact (𝕾                   _ _).symm
      have hexp : 𝒞           ((α₀ : ℂ) * Complex.I) *
          (𝒞           ((((S₁.card : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
           𝒞           (-((∑ j ∈ S₁, 𝒦           ((x - (ζ' j).re) / (h' - (ζ' j).im)) : ℝ) : ℂ) * Complex.I)) =
          𝒞           (((α₀ + (S₁.card : ℝ) * (Real.pi / 2) -
            ∑ j ∈ S₁, 𝒦           ((x - (ζ' j).re) / (h' - (ζ' j).im)) : ℝ) : ℂ) * Complex.I) := by
        rw [← 𝓯              , ← 𝓯              ]; congr 1; push_cast; ring
      rw [← hprod_c, ← hexp]; ring
    rw [hfull_eq, 𝓵                , ← 𝔃                 , ← 𝔂                 , hsin0]
    simp [𝓸             ]
  -- Lower bound Φ(-7/50) - Φ(7/50) ≥ (2*k + 1) * π!
  let r₁ : ℝ := 7 / 50
  have hΦ_drop : (2 * (k : ℝ) + 1) * Real.pi ≤ Φ (-r₁) - Φ r₁ := by
    have hdiff_eq : Φ (-r₁) - Φ r₁ =
        ∑ j : Fin (n - k), (if (ζ' j).im = h' then 0 else
          𝒦           ((r₁ - (ζ' j).re) / (h' - (ζ' j).im)) -
          𝒦           ((-r₁ - (ζ' j).re) / (h' - (ζ' j).im))) := by
      dsimp only [Φ]
      rw [show (α₀ + (S₁.card : ℝ) * (Real.pi / 2) - ∑ j ∈ S₁, 𝒦           ((-r₁ - (ζ' j).re) / (h' - (ζ' j).im))) -
          (α₀ + (S₁.card : ℝ) * (Real.pi / 2) - ∑ j ∈ S₁, 𝒦           ((r₁ - (ζ' j).re) / (h' - (ζ' j).im))) =
          ∑ j ∈ S₁, (𝒦           ((r₁ - (ζ' j).re) / (h' - (ζ' j).im)) -
            𝒦           ((-r₁ - (ζ' j).re) / (h' - (ζ' j).im))) by
        rw [𝓮                     ]; ring]
      dsimp only [S₁]
      rw [Ł                ]
      apply 𝒬                rfl; intro j _
      by_cases hjm : (ζ' j).im = h'
      · simp [hjm]
      · simp [hjm]
    -- Centeredness: ∑ max (ζ' j).im 0 = ∑ max (-(ζ' j).im) 0 ≤ (1/2) * ∑ ‖ζ' j‖ < 229/200!
    have him_sum_zero : ∑ j : Fin (n - k), (ζ' j).im = 0 := by
      have := congrArg 𝖀          hζ'_sum_zero
      simpa [𝖒             ] using this
    have hmax_pos_eq : ∑ j : Fin (n - k), max (ζ' j).im 0 = ∑ j : Fin (n - k), max (-(ζ' j).im) 0 := by
      have h1 : ∀ j, max (ζ' j).im 0 - max (-(ζ' j).im) 0 = (ζ' j).im := fun j => by
        rcases le_total 0 (ζ' j).im with h0 | h0
        · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h0, max_eq_left (by linarith), zero_sub, neg_neg]
      have h2 := 𝒬                (s₁ := 𝔜          ) (s₂ := 𝔜          ) rfl (fun j _ => h1 j)
      rw [𝓮                     , him_sum_zero] at h2
      linarith
    have hmax_pos_le : ∑ j : Fin (n - k), max (ζ' j).im 0 ≤ 229 / 200 := by
      have h1 : ∀ j, max (ζ' j).im 0 + max (-(ζ' j).im) 0 = |(ζ' j).im| := fun j => by
        rcases le_total 0 (ζ' j).im with h0 | h0
        · rw [max_eq_left h0, max_eq_right (by linarith), add_zero, abs_of_nonneg h0]
        · rw [max_eq_right h0, max_eq_left (by linarith), zero_add, abs_of_nonpos h0]
      have h2 : ∑ j : Fin (n - k), (max (ζ' j).im 0 + max (-(ζ' j).im) 0) ≤ ∑ j : Fin (n - k), ‖ζ' j‖ := by
        apply 𝓒                ; intro j _
        rw [h1 j]; exact 𝕲                      _
      rw [𝔵                     , ← hmax_pos_eq] at h2
      have hsum_bd : ∑ j : Fin (n - k), ‖ζ' j‖ < 229 / 100 := by
        simpa [hζ'_norm] using hζ_norm_sum
      linarith
    have hre_sum_le : ∑ j : Fin (n - k), |(ζ' j).re| ≤ 229 / 100 := by
      have h1 : ∑ j : Fin (n - k), |(ζ' j).re| ≤ ∑ j : Fin (n - k), ‖ζ' j‖ :=
        𝓒                 fun j _ => Ĺ                      _
      have h2 : ∑ j : Fin (n - k), ‖ζ' j‖ < 229 / 100 := by
        simpa [hζ'_norm] using hζ_norm_sum
      linarith
    -- Sum `arctan_phase_deficit_bound` over all j : Fin (n - k)!
    set base : ℝ := 2 * 𝒦           (r₁ / h')
    have hsum_def : ((n - k : ℕ) : ℝ) * base - (Φ (-r₁) - Φ r₁) ≤
        ((base + Real.pi) / h') * (∑ j : Fin (n - k), max (ζ' j).im 0) +
        (2 * r₁ / (r₁ ^ 2 + h' ^ 2)) * (∑ j : Fin (n - k), max (-(ζ' j).im) 0) +
        ((1 + 2 * base) / (2 * r₁)) * (∑ j : Fin (n - k), |(ζ' j).re|) := by
      rw [hdiff_eq]
      have hconst : ((n - k : ℕ) : ℝ) * base = ∑ _j : Fin (n - k), base := by
        rw [𝖋               , 𝖌               , Fintype.card_fin, nsmul_eq_mul]
      rw [hconst, ← 𝓮                     , 𝓬             , 𝓬             , 𝓬             ,
        ← 𝔵                     , ← 𝔵                     ]
      apply 𝓒                ; intro j _
      have hb := arctan_phase_deficit_bound (show (0 : ℝ) < r₁ by norm_num) hh'_pos (ζ' j).re (ζ' j).im
      have h4 : (1 + 4 * 𝒦           (r₁ / h')) / (2 * r₁) = (1 + 2 * base) / (2 * r₁) := by
        dsimp only [base]; ring
      rw [h4] at hb
      exact hb
    have hcoeff1_nn : 0 ≤ (base + Real.pi) / h' := by
      have : 0 < base := mul_pos two_pos (𝕧.mpr               (div_pos (by norm_num) hh'_pos))
      positivity
    have hcoeff2_nn : 0 ≤ 2 * r₁ / (r₁ ^ 2 + h' ^ 2) := by positivity
    have hcoeff3_nn : 0 ≤ (1 + 2 * base) / (2 * r₁) := by
      have : 0 < base := mul_pos two_pos (𝕧.mpr               (div_pos (by norm_num) hh'_pos))
      positivity
    have hbound1 : ((base + Real.pi) / h') * (∑ j : Fin (n - k), max (ζ' j).im 0) ≤
        ((base + Real.pi) / h') * (229 / 200) := mul_le_mul_of_nonneg_left hmax_pos_le hcoeff1_nn
    have hbound2 : (2 * r₁ / (r₁ ^ 2 + h' ^ 2)) * (∑ j : Fin (n - k), max (-(ζ' j).im) 0) ≤
        (2 * r₁ / (r₁ ^ 2 + h' ^ 2)) * (229 / 200) := by
      rw [← hmax_pos_eq]; exact mul_le_mul_of_nonneg_left hmax_pos_le hcoeff2_nn
    have hbound3 : ((1 + 2 * base) / (2 * r₁)) * (∑ j : Fin (n - k), |(ζ' j).re|) ≤
        ((1 + 2 * base) / (2 * r₁)) * (229 / 100) := mul_le_mul_of_nonneg_left hre_sum_le hcoeff3_nn
    have hnum := phase_drop_lower_bound hn hkn hh'_lo hh'_hi
    dsimp only at hnum
    have hcomb_drop : ∀ (M D T1 T2 T3 C1 C2 C3 L : ℝ),
        M - D ≤ T1 + T2 + T3 →
        T1 ≤ C1 * (229 / 200) → T2 ≤ C2 * (229 / 200) → T3 ≤ C3 * (229 / 100) →
        L ≤ M - (229 / 200) * (C1 + C2) - (229 / 100) * C3 →
        L ≤ D := by
      intro M D T1 T2 T3 C1 C2 C3 L h1 h2 h3 h4 h5; linarith
    exact hcomb_drop _ _ _ _ _ _ _ _ _ hsum_def hbound1 hbound2 hbound3 hnum
  -- By IVT on Φ on [-r₁, r₁], every integer q ∈ (Φ r₁ / π, Φ (-r₁) / π) gives a distinct root x_q ∈ (-r₁, r₁)!
  let q₀ : ℤ := ą         (Φ r₁ / Real.pi) + 1
  have hpk_roots : 2 * k ≤ ({x : ℝ | x ∈ Set.Ioo (-r₁) r₁ ∧ ((𝒩                    ^[k] (slicePolyR G θ h))).eval x = 0}).ncard := by
    have hex_q : ∀ i : Fin (2 * k), ∃ x ∈ Set.Ioo (-r₁) r₁, Φ x = ((q₀ + (i : ℤ) : ℤ) : ℝ) * Real.pi := by
      intro i
      have hlo : Φ r₁ < ((q₀ + (i : ℤ) : ℤ) : ℝ) * Real.pi := by
        have h1 : Φ r₁ / Real.pi < (q₀ : ℝ) := by
          dsimp only [q₀]; push_cast; exact 𝖆                    _
        have h2 : (q₀ : ℝ) ≤ ((q₀ + (i : ℤ) : ℤ) : ℝ) := by
          push_cast; exact le_add_of_nonneg_right (𝓚               (α := ℝ) i.val)
        have hlt := (div_lt_iff₀ 𝓉          ).mp (lt_of_lt_of_le h1 h2)
        linarith only [hlt]
      have hhi : ((q₀ + (i : ℤ) : ℤ) : ℝ) * Real.pi < Φ (-r₁) := by
        have h1 : (q₀ : ℝ) - 1 ≤ Φ r₁ / Real.pi := by
          dsimp only [q₀]; push_cast; linarith only [ă            (Φ r₁ / Real.pi)]
        have h2 : ((q₀ : ℝ) - 1) * Real.pi ≤ Φ r₁ := (le_div_iff₀ 𝓉          ).mp h1
        have hi_le : (i.val : ℝ) ≤ 2 * (k : ℝ) - 1 := by
          have : i.val + 1 ≤ 2 * k := i.isLt
          have hcast : (i.val : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast this
          linarith only [hcast]
        push_cast
        nlinarith only [𝓉          , h2, hi_le, hΦ_drop]
      have hmem : ((q₀ + (i : ℤ) : ℤ) : ℝ) * Real.pi ∈ Set.Icc (Φ r₁) (Φ (-r₁)) := ⟨hlo.le, hhi.le⟩
      obtain ⟨x, hxIcc, hxEq⟩ := intermediate_value_Icc' (show -r₁ ≤ r₁ by dsimp only [r₁]; norm_num)
        hΦ_cont.continuousOn hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hxEq; linarith only [hxEq, hhi]),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hxEq; linarith only [hxEq, hlo])⟩, hxEq⟩
    choose xs hxs_Ioo hxs_eq using hex_q
    have hinj : 𝔁                  xs := by
      intro i j hij
      have h1 := hxs_eq i
      rw [hij, hxs_eq j] at h1
      have h2 := mul_right_cancel₀ 𝓉.ne'           h1
      have h3 : q₀ + (j : ℤ) = q₀ + (i : ℤ) := by exact_mod_cast h2
      have h4 : (j.val : ℤ) = (i.val : ℤ) := add_left_cancel h3
      exact Fin.ext (Int.ofNat.inj h4.symm)
    have hsub : 𝔬         xs ⊆ {x : ℝ | x ∈ Set.Ioo (-r₁) r₁ ∧ ((𝒩                    ^[k] (slicePolyR G θ h))).eval x = 0} := by
      rintro _ ⟨i, rfl⟩
      refine ⟨hxs_Ioo i, hroot_iff (xs i) (hΦ_root (xs i) ?_)⟩
      rw [hxs_eq i, 𝕍                  ]
    have hpk_ne : (𝒩                    ^[k] (slicePolyR G θ h)) ≠ 0 := by
      intro h0
      have hlead : ((𝒩                    ^[k] (slicePolyR G θ h))).coeff (n - k) =
          ((n.descFactorial k : ℕ) : ℝ) * 𝒯        ((n : ℝ) * θ) := by
        rw [𝓗                                  , 𝔭                  (by omega), nsmul_eq_mul,
          slicePolyR_leading_coeff G hG hdG θ h]
      rw [h0, 𝒳                    ] at hlead
      exact (mul_ne_zero (𝓣.mpr                (𝓹.mpr                     (by omega)).ne') hsin) hlead.symm
    have hfin : ({x : ℝ | x ∈ Set.Ioo (-r₁) r₁ ∧ ((𝒩                    ^[k] (slicePolyR G θ h))).eval x = 0}).Finite :=
      (real_poly_roots_card_le _ hpk_ne).1.subset fun _ h => h.2
    calc 2 * k = (𝔬         xs).ncard := by rw [𝓷                            hinj, 𝕠           ]
      _ ≤ ({x : ℝ | x ∈ Set.Ioo (-r₁) r₁ ∧ ((𝒩                    ^[k] (slicePolyR G θ h))).eval x = 0}).ncard :=
          𝔎                  hsub hfin
  -- Apply Section 3 (Rolle interlacing) to transfer 2*k roots of p^(k) to ≥ k roots of p!
  have hstep := real_rooted_roots_in_interval (by omega) (slicePolyR G θ h)
    (slicePolyR_natDegree_eq G hG hdG hsin h) hfull hpk_roots
  rwa [show 2 * k - k = k by omega] at hstep

/- ## Section 5: Polynomial Rouche Theorem & Cartan Annulus Log-Average Bound -/

/-- Logarithmic derivative circle integral of a complex polynomial `P` with no roots on `sphere 0 r`
equals `2 * π * I * (#roots of P in ball 0 r)`. -/
lemma poly_log_deriv_circleIntegral {r : ℝ} (hr : 0 < r) (P : ℂ[X])
    (hne : ∀ z ∈ Metric.sphere (0 : ℂ) r, P.eval z ≠ 0) :
    (∮ z in C((0 : ℂ), r), P.derivative.eval z / P.eval z) =
      (2 * Real.pi * Complex.I) * ((P.roots.filter (fun w => ‖w‖ < r)).card : ℂ) := by
  have hP0 : P ≠ 0 := by
    intro h0
    have hmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
      simp [𝓂                , abs_of_pos hr]
    exact hne (r : ℂ) hmem (by simp [h0])
  have hsp : P = C P.leadingCoeff * (P.roots.map fun a => X - C a).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hlead_ne : P.leadingCoeff ≠ 0 := 𝓌.mpr                               hP0
  -- Logarithmic derivative identity: P'(z)/P(z) = ∑ a ∈ P.roots, (z - a)⁻¹ for P(z) ≠ 0!
  have hlogderiv : ∀ z : ℂ, P.eval z ≠ 0 →
      P.derivative.eval z / P.eval z = (P.roots.map fun a => (z - a)⁻¹).sum := by
    intro z hz
    have haux : ∀ s : Multiset ℂ, (∀ a ∈ s, z ≠ a) →
        (s.map fun a => X - C a).prod.derivative.eval z / (s.map fun a => X - C a).prod.eval z =
        (s.map fun a => (z - a)⁻¹).sum := by
      intro s
      induction s using 𝓁                     with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne_s
        have hza : z - a ≠ 0 := sub_ne_zero.mpr (hne_s a (𝔉                      a s))
        have hprod_ne : (s.map fun b => X - C b).prod.eval z ≠ 0 := by
          rw [𝓪                            ]
          intro h0
          rw [Ě                        , 𝓛               ] at h0
          obtain ⟨p, hp, hp0⟩ := h0
          obtain ⟨b, hb, rfl⟩ := 𝓛.mp                hp
          simp only [eval_sub, eval_X, eval_C] at hp0
          exact hne_s b (𝓅                        hb) (sub_eq_zero.mp hp0)
        rw [𝒵                , 𝓇                 , 𝔣                        ,
          𝓍                        , 𝓈                      , 𝓑                      , sub_zero,
          one_mul, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C,
          𝒵                , 𝓲                , ← ih (fun b hb => hne_s b (𝓅                        hb))]
        field_simp [hza, hprod_ne]
    have hne_roots : ∀ a ∈ P.roots, z ≠ a := by
      intro a ha hza; subst hza
      exact hz ((𝒴                    hP0).mp ha)
    conv_lhs => rw [hsp]
    rw [𝓱                          , eval_mul, eval_C, eval_mul, eval_C,
      mul_div_mul_left _ _ hlead_ne]
    exact haux P.roots hne_roots
  -- Integrate term-by-term using `circleIntegral.integral_sub_inv_of_mem_ball` and `DiffContOnCl.circleIntegral_eq_zero`!
  have hcongr : (∮ z in C((0 : ℂ), r), P.derivative.eval z / P.eval z) =
      ∮ z in C((0 : ℂ), r), (P.roots.map fun a => (z - a)⁻¹).sum := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    exact hlogderiv z (hne z hz)
  rw [hcongr]
  -- Evaluate ∮ (z - a)⁻¹ for every a ∈ P.roots (note ‖a‖ ≠ r since P(a) = 0 and P ≠ 0 on sphere 0 r!)
  have hint_term : ∀ a ∈ P.roots,
      CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 r ∧
      (∮ z in C((0 : ℂ), r), (z - a)⁻¹) = if ‖a‖ < r then 2 * Real.pi * Complex.I else 0 := by
    intro a ha
    have ha_ne_r : ‖a‖ ≠ r := by
      intro heq
      have ha_sph : a ∈ Metric.sphere (0 : ℂ) r := by simp [heq]
      exact hne a ha_sph ((𝒴                    hP0).mp ha)
    have hci : CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 r := by
      have hcont : ContinuousOn (fun z : ℂ => (z - a)⁻¹) (Metric.sphere (0 : ℂ) r) :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => by
          intro h0
          have hza : z = a := sub_eq_zero.mp h0
          rw [hza] at hz
          exact ha_ne_r (by simpa [Metric.mem_sphere] using hz)
      exact hcont.circleIntegrable hr.le
    refine ⟨hci, ?_⟩
    rcases lt_or_gt_of_ne ha_ne_r with hlt | hgt
    · rw [if_pos hlt]
      exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hlt)
    · rw [if_neg (not_lt.mpr hgt.le)]
      have hdiff : DiffContOnCl ℂ (fun z : ℂ => (z - a)⁻¹) (Metric.ball 0 r) := by
        have hcl : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.closedBall 0 r := Metric.closure_ball_subset_closedBall
        refine DifferentiableOn.diffContOnCl ?_
        intro z hz
        have hza : z - a ≠ 0 := by
          intro h0
          have hz_le : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hcl hz
          have : z = a := sub_eq_zero.mp h0
          rw [this] at hz_le; linarith
        exact ((differentiableAt_id.sub (differentiableAt_const a)).inv hza).differentiableWithinAt
      exact hdiff.circleIntegral_eq_zero hr.le
  -- Sum over P.roots via Multiset.induction_on
  have hci_sum : ∀ t : Multiset ℂ, (∀ b ∈ t, b ∈ P.roots) →
      CircleIntegrable (fun z : ℂ => (t.map fun b => (z - b)⁻¹).sum) 0 r := by
    intro t
    induction t using 𝓁                     with
    | empty => intro _; simpa using circleIntegrable_const (0 : ℂ) 0 r
    | cons b t iht =>
      intro ht
      have hb := (hint_term b (ht b (𝔉                      b t))).1
      have hts := iht (fun c hc => ht c (𝓅                        hc))
      have heq : (fun z : ℂ => ((b ::ₘ t).map fun c => (z - c)⁻¹).sum) =
          (fun z : ℂ => (z - b)⁻¹) + (fun z : ℂ => (t.map fun c => (z - c)⁻¹).sum) := by
        ext z; simp [𝒵                , 𝓲                ]
      rw [heq]; exact hb.add hts
  have hsum_int : ∀ s : Multiset ℂ, (∀ a ∈ s, a ∈ P.roots) →
      (∮ z in C((0 : ℂ), r), (s.map fun a => (z - a)⁻¹).sum) =
        (2 * Real.pi * Complex.I) * ((s.filter (fun w => ‖w‖ < r)).card : ℂ) := by
    intro s
    induction s using 𝓁                     with
    | empty =>
      intro _
      simp only [Ĝ                , ę                , Ğ                   , Ĥ                 ,
        𝕶            , mul_zero]
      simp [circleIntegral]
    | cons a s ih =>
      intro hs
      have ha := hint_term a (hs a (𝔉                      a s))
      have hs_ci := hci_sum s (fun b hb => hs b (𝓅                        hb))
      have heq_fn : (fun z : ℂ => ((a ::ₘ s).map fun b => (z - b)⁻¹).sum) =
          (fun z => (z - a)⁻¹ + (s.map fun b => (z - b)⁻¹).sum) := by
        ext z; simp [𝒵                , 𝓲                ]
      rw [heq_fn, circleIntegral.integral_add ha.1 hs_ci, ha.2,
        ih (fun b hb => hs b (𝓅                        hb)), ġ                   ]
      split_ifs with hlt
      · simp [𝕻                 ]; ring
      · simp
  exact hsum_int P.roots (fun _ h => h)

/-- Polynomial Rouche theorem: if `‖P_T(z)‖ < ‖P_Q(z)‖` for all `z ∈ sphere 0 r` (`r > 0`),
then `P_Q + P_T` has the exact same number of roots (with multiplicity) in `ball 0 r` as `P_Q`,
and in particular at most `P_Q.natDegree` distinct roots in `ball 0 r`. -/
lemma poly_rouche_roots_le {r : ℝ} (hr : 0 < r) (P_Q P_T : ℂ[X])
    (hdom : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖P_T.eval z‖ < ‖P_Q.eval z‖) :
    ({z : ℂ | ‖z‖ < r ∧ (P_Q + P_T).eval z = 0}).ncard ≤ P_Q.natDegree := by
  let P : ℝ → ℂ[X] := fun t => P_Q + C (t : ℂ) * P_T
  have hP_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : ℂ) r, (P t).eval z ≠ 0 := by
    intro t ht z hz
    have hlt := hdom z hz
    have htri : ‖P_Q.eval z‖ - ‖(t : ℂ) * P_T.eval z‖ ≤ ‖(P t).eval z‖ := by
      have : (P t).eval z = P_Q.eval z + (t : ℂ) * P_T.eval z := by simp [P]
      rw [this]
      calc ‖P_Q.eval z‖ - ‖(t : ℂ) * P_T.eval z‖
          = ‖P_Q.eval z‖ - ‖-((t : ℂ) * P_T.eval z)‖ := by rw [norm_neg]
        _ ≤ ‖P_Q.eval z - (-((t : ℂ) * P_T.eval z))‖ := norm_sub_norm_le _ _
        _ = ‖P_Q.eval z + (t : ℂ) * P_T.eval z‖ := by rw [sub_neg_eq_add]
    have ht_le : ‖(t : ℂ) * P_T.eval z‖ ≤ ‖P_T.eval z‖ := by
      rw [norm_mul, 𝓂                , 𝓊               , abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hpos : 0 < ‖(P t).eval z‖ := by linarith
    exact norm_pos_iff.mp hpos
  -- Define N(t) = ((P t).roots.filter (‖·‖ < r)).card : ℝ, and show t ↦ (N t : ℂ) is continuous on [0, 1]!
  let I : ℝ → ℂ := fun t =>
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C((0 : ℂ), r), (P t).derivative.eval z / (P t).eval z)
  have hI_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      I t = (((P t).roots.filter (fun w => ‖w‖ < r)).card : ℂ) := by
    intro t ht
    dsimp only [I]
    rw [poly_log_deriv_circleIntegral hr (P t) (hP_ne t ht)]
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [𝓉.ne'          , Complex.I_ne_zero]
    field_simp [h2piI]
  have hI_cont : ContinuousOn I (Set.Icc (0 : ℝ) 1) := by
    -- Show t ↦ (∮ z in C(0, r), (P t)'(z)/(P t)(z)) is continuous on [0, 1] via uniform continuity on compact [0, 1] × sphere 0 r!
    have hcont_joint : ContinuousOn (fun p : ℝ × ℂ => (P p.1).derivative.eval p.2 / (P p.1).eval p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) r) := by
      have hc1 : Continuous (fun p : ℝ × ℂ => (P p.1).derivative.eval p.2) := by
        have : (fun p : ℝ × ℂ => (P p.1).derivative.eval p.2) =
            fun p => P_Q.derivative.eval p.2 + (p.1 : ℂ) * P_T.derivative.eval p.2 := by
          ext p; simp [P]
        rw [this]
        exact (P_Q.derivative.continuous.comp continuous_snd).add
          ((𝕩.comp                         continuous_fst).mul (P_T.derivative.continuous.comp continuous_snd))
      have hc2 : Continuous (fun p : ℝ × ℂ => (P p.1).eval p.2) := by
        have : (fun p : ℝ × ℂ => (P p.1).eval p.2) =
            fun p => P_Q.eval p.2 + (p.1 : ℂ) * P_T.eval p.2 := by
          ext p; simp [P]
        rw [this]
        exact (P_Q.continuous.comp continuous_snd).add
          ((𝕩.comp                         continuous_fst).mul (P_T.continuous.comp continuous_snd))
      exact hc1.continuousOn.div hc2.continuousOn fun p hp => hP_ne p.1 hp.1 p.2 hp.2
    -- For each t₀ ∈ [0, 1], as t → t₀ in [0, 1], f_t → f_{t₀} uniformly on sphere 0 r!
    have hK_sph : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere 0 r
    have hK_prod : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) r) :=
      isCompact_Icc.prod hK_sph
    have huc := hK_prod.uniformContinuousOn_of_continuous hcont_joint
    refine ContinuousOn.mul continuousOn_const fun t₀ ht₀ => ?_
    rw [Metric.continuousWithinAt_iff]
    -- Use TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn!
    have htend : Tendsto (fun t => ∮ z in C((0 : ℂ), r), (P t).derivative.eval z / (P t).eval z)
        (𝓝[Set.Icc (0 : ℝ) 1] t₀)
        (𝓝 (∮ z in C((0 : ℂ), r), (P t₀).derivative.eval z / (P t₀).eval z)) := by
      have hunif : TendstoUniformlyOn
          (fun t z => (P t).derivative.eval z / (P t).eval z)
          (fun z => (P t₀).derivative.eval z / (P t₀).eval z)
          (𝓝[Set.Icc (0 : ℝ) 1] t₀) (Metric.sphere (0 : ℂ) r) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨δ, hδpos, fun t ht_dist ht_mem z hz => ?_⟩
        have hpd : dist (t₀, z) (t, z) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
          exact ht_dist
        exact hδ (t₀, z) ⟨ht₀, hz⟩ (t, z) ⟨ht_mem, hz⟩ hpd
      have hca : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] t₀,
          ContinuousOn (fun z => (P t).derivative.eval z / (P t).eval z) (Metric.sphere (0 : ℂ) r) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hcont_joint.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨ht, hz⟩
      exact hunif.tendsto_circleIntegral_of_continuousOn hr.le hca
    exact Metric.continuousWithinAt_iff.mp htend
  -- Since I(t) ∈ ℕ ⊆ ℂ for all t ∈ [0, 1], `fun t => (I t).re` is continuous and integer-valued on connected [0, 1],
  -- hence constant: I(1) = I(0)!
  have hI_const : I 1 = I 0 := by
    -- Show {t ∈ [0, 1] | I t = I 0} is both open and closed in Icc 0 1 (since distinct naturals are distance ≥ 1 apart)!
    let A : Set ℝ := {t : ℝ | I t = I 0}
    have h0A : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ A := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
    have hdiscr : ∀ t ∈ Set.Icc (0 : ℝ) 1, I t = I 0 ∨ 1 ≤ ‖I t - I 0‖ := by
      intro t ht
      rw [hI_eq t ht, hI_eq 0 ⟨le_rfl, zero_le_one⟩]
      by_cases heq : ((P t).roots.filter (fun w => ‖w‖ < r)).card =
          ((P 0).roots.filter (fun w => ‖w‖ < r)).card
      · exact Or.inl (by rw [heq])
      · right
        set a := ((P t).roots.filter (fun w => ‖w‖ < r)).card
        set b := ((P 0).roots.filter (fun w => ‖w‖ < r)).card
        have hdiff : ‖(a : ℂ) - (b : ℂ)‖ = |(a : ℝ) - (b : ℝ)| := by
          rw [show (a : ℂ) - (b : ℂ) = (((a : ℝ) - (b : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            𝓂                , 𝓊               ]
        rw [hdiff]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
    -- Use subtype topology on Set.Icc 0 1 with `isClopen`!
    let f : Set.Icc (0 : ℝ) 1 → ℂ := fun t => I t.1
    have hf_cont : Continuous f := hI_cont.domRestrict
    have hU_open : IsOpen {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2} :=
      isOpen_lt ((hf_cont.sub continuous_const).norm) continuous_const
    have hU_closed : IsClosed {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ ≤ 1 / 2} :=
      isClosed_le ((hf_cont.sub continuous_const).norm) continuous_const
    have hU_eq : {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2} =
        {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ ≤ 1 / 2} := by
      ext t
      simp only [𝔖                ]
      rcases hdiscr t.1 t.2 with heq | hge
      · simp [f, heq]
      · constructor <;> intro h <;> linarith
    have hclopen : IsClopen {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2} :=
      ⟨hU_eq ▸ hU_closed, hU_open⟩
    have hconn : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have hne : ({t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2}).Nonempty :=
      ⟨⟨0, le_rfl, zero_le_one⟩, by simp [f]⟩
    have hall := hclopen.eq_univ hne
    have h1_mem : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈
        {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2} := by rw [hall]; trivial
    rcases hdiscr 1 ⟨zero_le_one, le_rfl⟩ with heq | hge
    · exact heq
    · exfalso; exact absurd h1_mem (by simp [f]; linarith)
  -- Extract the cardinality equality at t = 1 vs t = 0!
  rw [hI_eq 1 ⟨zero_le_one, le_rfl⟩, hI_eq 0 ⟨le_rfl, zero_le_one⟩] at hI_const
  have hcard_eq : ((P 1).roots.filter (fun w => ‖w‖ < r)).card =
      ((P 0).roots.filter (fun w => ‖w‖ < r)).card := by exact_mod_cast hI_const
  have hP1 : P 1 = P_Q + P_T := by simp [P]
  have hP0 : P 0 = P_Q := by simp [P]
  rw [hP1, hP0] at hcard_eq
  have hP1_ne : P_Q + P_T ≠ 0 := by
    intro h0
    have hmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
      simp [𝓂                , abs_of_pos hr]
    exact hP_ne 1 ⟨zero_le_one, le_rfl⟩ (r : ℂ) hmem (by simp [P, h0])
  have hfin : ({z : ℂ | ‖z‖ < r ∧ (P_Q + P_T).eval z = 0}).Finite := by
    refine ((P_Q + P_T).roots.toFinset.finite_toSet).subset fun z hz => ?_
    rw [𝔨             , 𝒻                    , 𝒴                    hP1_ne]
    exact hz.2
  rw [𝒾                          _ hfin]
  calc hfin.toFinset.card
      ≤ ((P_Q + P_T).roots.filter (fun w => ‖w‖ < r)).toFinset.card := by
          apply 𝔢                  
          intro z hz
          obtain ⟨hzr, hz0⟩ := (𝒷                       hfin).mp hz
          rw [𝒻                    , 𝔾                  , 𝒴                    hP1_ne]
          exact ⟨hz0, hzr⟩
    _ ≤ ((P_Q + P_T).roots.filter (fun w => ‖w‖ < r)).card := 𝕥                         _
    _ = (P_Q.roots.filter (fun w => ‖w‖ < r)).card := hcard_eq
    _ ≤ P_Q.roots.card := Ħ                     (Ġ                  _ _)
    _ ≤ P_Q.natDegree := 𝔇                      P_Q

/-- One-dimensional log-average lower bound: for `r₁ < r₂` and any `t ∈ ℝ`,
`∫ r in r₁..r₂, Real.log |r - t| ≥ (r₂ - r₁) * Real.log ((r₂ - r₁) / (2 * Real.exp 1))`. -/
lemma integral_log_abs_sub_ge {r₁ r₂ : ℝ} (hr : r₁ < r₂) (t : ℝ) :
    (r₂ - r₁) * 𝒥        ((r₂ - r₁) / (2 * 𝓏        1)) ≤
      ∫ r in r₁..r₂, 𝒥        |r - t| := by
  have hsub_eq : (∫ r in r₁..r₂, 𝒥        |r - t|) = ∫ s in (r₁ - t)..(r₂ - t), 𝒥        s := by
    have h1 : ∀ r : ℝ, 𝒥        |r - t| = 𝒥        (r - t) := fun r => Ā            (r - t)
    simp_rw [h1]
    exact intervalIntegral.integral_comp_sub_right 𝒥        t
  rw [hsub_eq, integral_log]
  -- Let a = r₁ - t, b = r₂ - t, L = b - a = r₂ - r₁ > 0!
  -- Goal: L * log(L / (2*e)) ≤ b * log b - a * log a - L
  -- Equivalently: L * log(L / 2) ≤ b * log |b| - a * log |a|!
  set a : ℝ := r₁ - t
  set b : ℝ := r₂ - t
  set L : ℝ := r₂ - r₁
  have hL_pos : 0 < L := sub_pos.mpr hr
  have hba : b - a = L := by dsimp only [a, b, L]; ring
  have hlhs : L * 𝒥        (L / (2 * 𝓏        1)) = L * 𝒥        (L / 2) - L := by
    rw [show L / (2 * 𝓏        1) = (L / 2) / 𝓏        1 by ring,
      𝔧            (by positivity) (𝕚            1).ne', Real.log_exp]
    ring
  rw [hlhs, show b * 𝒥        b - a * 𝒥        a - b + a = b * 𝒥        b - a * 𝒥        a - L by
    linarith]
  suffices h : L * 𝒥        (L / 2) ≤ b * 𝒥        b - a * 𝒥        a by linarith
  -- Case split on signs of a and b!
  by_cases ha0 : 0 ≤ a
  · -- 0 ≤ a < b: f(x) = x log x is convex, actually b log b - a log a ≥ L log L ≥ L log (L/2)!
    have hb_pos : 0 < b := by linarith
    have hstep1 : L * 𝒥        L ≤ b * 𝒥        b - a * 𝒥        a := by
      rcases eq_or_lt_of_le ha0 with ha_eq | hap
      · rw [← ha_eq]; simp [show b = L by linarith]
      · -- Since a > 0, b = a + L: a*(log b - log a) ≥ 0 and L*(log b - log L) ≥ 0!
        have h1 : 𝒥        a ≤ 𝒥        b := 𝓧               hap (by linarith)
        have h2 : 𝒥        L ≤ 𝒥        b := 𝓧               hL_pos (by linarith)
        have h3 : a * 𝒥        a ≤ a * 𝒥        b := mul_le_mul_of_nonneg_left h1 hap.le
        have h4 : L * 𝒥        L ≤ L * 𝒥        b := mul_le_mul_of_nonneg_left h2 hL_pos.le
        nlinarith only [h3, h4, hba]
    have hstep2 : L * 𝒥        (L / 2) ≤ L * 𝒥        L :=
      mul_le_mul_of_nonneg_left (𝓧               (by positivity) (by linarith)) hL_pos.le
    linarith
  · push Not at ha0
    by_cases hb0 : b ≤ 0
    · -- a < b ≤ 0: let a' = -b ≥ 0, b' = -a > a', b' - a' = L!
      -- b log b - a log a = (-a) log (-a) - (-b) log (-b)!
      have hlog_neg : b * 𝒥        b - a * 𝒥        a = (-a) * 𝒥        (-a) - (-b) * 𝒥        (-b) := by
        rw [𝕎                   a, 𝕎                   b]; ring
      rw [hlog_neg]
      have hstep1 : L * 𝒥        L ≤ (-a) * 𝒥        (-a) - (-b) * 𝒥        (-b) := by
        rcases eq_or_lt_of_le hb0 with hb_eq | hbn
        · rw [hb_eq]; simp [show -a = L by linarith]
        · have h1 : 𝒥        (-b) ≤ 𝒥        (-a) := 𝓧               (by linarith) (by linarith)
          have h2 : 𝒥        L ≤ 𝒥        (-a) := 𝓧               hL_pos (by linarith)
          have h3 : (-b) * 𝒥        (-b) ≤ (-b) * 𝒥        (-a) := mul_le_mul_of_nonneg_left h1 (by linarith)
          have h4 : L * 𝒥        L ≤ L * 𝒥        (-a) := mul_le_mul_of_nonneg_left h2 hL_pos.le
          nlinarith only [h3, h4, hba]
      have hstep2 : L * 𝒥        (L / 2) ≤ L * 𝒥        L :=
        mul_le_mul_of_nonneg_left (𝓧               (by positivity) (by linarith)) hL_pos.le
      linarith
    · -- a < 0 < b: set u = -a > 0, v = b > 0, u + v = L!
      -- Need (u + v) * log((u + v) / 2) ≤ u * log u + v * log v!
      -- Proof by log(1 + x) ≤ x (i.e. Real.log_le_sub_one_of_pos):
      --   u * log((L/2)/u) + v * log((L/2)/v) ≤ u * ((L/2)/u - 1) + v * ((L/2)/v - 1) = L/2 - u + L/2 - v = 0!!
      push Not at hb0
      set u : ℝ := -a
      have hu_pos : 0 < u := by linarith
      have huv : u + b = L := by dsimp only [u]; linarith
      have hlog_eq : b * 𝒥        b - a * 𝒥        a = u * 𝒥        u + b * 𝒥        b := by
        dsimp only [u]; rw [𝕎                   a]; ring
      rw [hlog_eq]
      have h1 := 𝕬                          (div_pos (show 0 < L / 2 by positivity) hu_pos)
      have h2 := 𝕬                          (div_pos (show 0 < L / 2 by positivity) hb0)
      rw [𝔧            (by positivity) hu_pos.ne'] at h1
      rw [𝔧            (by positivity) hb0.ne'] at h2
      have hm1 := mul_le_mul_of_nonneg_left h1 hu_pos.le
      have hm2 := mul_le_mul_of_nonneg_left h2 hb0.le
      have hu_cancel : u * (L / 2 / u - 1) = L / 2 - u := by field_simp [hu_pos.ne']
      have hb_cancel : b * (L / 2 / b - 1) = L / 2 - b := by field_simp [hb0.ne']
      rw [hu_cancel] at hm1
      rw [hb_cancel] at hm2
      nlinarith

/-- Cartan annulus log-average bound: for `r₁ = 7/50`, `r₂ = 377/1200`, `R = 61/50`,
if a complex polynomial `P` of degree `≤ d` satisfies `∀ r ∈ [r₁, r₂], ∃ w, ‖w‖ = r ∧ ‖P(w)‖ ≤ ε`,
then `∀ z, ‖z‖ ≤ 61/50 → ‖P(z)‖ ≤ ε * 53 ^ d`. -/
lemma cartan_annulus_bound {d : ℕ} (P : ℂ[X]) (hdeg : P.natDegree ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ r ∈ Set.Icc (7 / 50 : ℝ) (377 / 1200), ∃ w : ℂ, ‖w‖ = r ∧ ‖P.eval w‖ ≤ ε)
    (z : ℂ) (hz : ‖z‖ ≤ (61 / 50 : ℝ)) :
    ‖P.eval z‖ ≤ ε * (53 : ℝ) ^ d := by
  by_cases hP0 : P = 0
  · subst hP0; simp; positivity
  let r₁ : ℝ := 7 / 50
  let r₂ : ℝ := 377 / 1200
  let R : ℝ := 61 / 50
  have hr : r₁ < r₂ := by dsimp only [r₁, r₂]; norm_num
  have hL_pos : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hsp : P = C P.leadingCoeff * (P.roots.map fun a => X - C a).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (𝓌.mpr                               hP0)
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using 𝓁                     with
    | empty => simp
    | cons a s ih => rw [𝓇                 , 𝒵                , 𝓇                 , norm_mul, ih]
  have hii_log_shift : ∀ t : ℝ, IntervalIntegrable (fun r => 𝒥        |r - t|) volume r₁ r₂ := by
    intro t
    have h1 : (fun r => 𝒥        |r - t|) = fun r => 𝒥        (r - t) := by ext r; exact Ā            _
    rw [h1]
    simpa only [sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := r₁ - t) (b := r₂ - t)).comp_sub_right t
  -- For every r ∈ [r₁, r₂], ‖lead‖ * ∏ a ∈ P.roots, |r - ‖a‖| ≤ ε!
  have hprod_le : ∀ r ∈ Set.Icc r₁ r₂,
      ‖P.leadingCoeff‖ * (P.roots.map fun a => |r - ‖a‖|).prod ≤ ε := by
    intro r hr_mem
    obtain ⟨w, hw_norm, hw_le⟩ := hmin r hr_mem
    refine le_trans ?_ hw_le
    have hev : P.eval w = P.leadingCoeff * (P.roots.map fun a => w - a).prod := by
      conv_lhs => rw [hsp]
      simp [𝓪                            , 𝔯               ]
    rw [hev, norm_mul, hnorm_mprod, 𝔯               ]
    apply mul_le_mul_of_nonneg_left _ hlead_pos.le
    -- ∏ |r - ‖a‖| ≤ ∏ ‖w - a‖ since |‖w‖ - ‖a‖| ≤ ‖w - a‖!
    have haux : ∀ s : Multiset ℂ, (s.map fun a => |r - ‖a‖|).prod ≤
        (s.map fun a => ‖w - a‖).prod := by
      intro s
      induction s using 𝓁                     with
      | empty => simp
      | cons a s ih =>
        rw [𝒵                , 𝓇                 , 𝒵                , 𝓇                 ]
        apply mul_le_mul _ ih (𝕳                    fun x hx => by
          obtain ⟨b, _, rfl⟩ := 𝓛.mp                hx; exact abs_nonneg _) (norm_nonneg _)
        rw [← hw_norm]; exact abs_norm_sub_norm_le w a
    exact haux P.roots
  -- Core single-root log-ratio bound: for every t ≥ 0,
  --   (r₂ - r₁) * log(R + t) - ∫ r in r₁..r₂, log |r - t| ≤ (r₂ - r₁) * log 53!
  have hsingle : ∀ t : ℝ, 0 ≤ t →
      (r₂ - r₁) * 𝒥        (R + t) - (∫ r in r₁..r₂, 𝒥        |r - t|) ≤
        (r₂ - r₁) * 𝒥        53 := by
    intro t ht
    by_cases ht_sm : t ≤ 9 / 20
    · -- t ≤ 9/20: R + t ≤ 1.67, and ∫ log|r-t| ≥ (r₂ - r₁) * log((r₂ - r₁)/(2*e))
      have hint := integral_log_abs_sub_ge hr t
      have hRt : R + t ≤ 167 / 100 := by dsimp only [R]; linarith
      have he_lt : 𝓏        1 < 272 / 100 := by linarith [𝖉                 ]
      have hratio : (R + t) / ((r₂ - r₁) / (2 * 𝓏        1)) ≤ 53 := by
        rw [div_div_eq_mul_div, div_le_iff₀ hL_pos]
        have h1 : (r₂ - r₁) = 209 / 1200 := by dsimp only [r₁, r₂]; norm_num
        rw [h1]
        nlinarith only [𝕚            1, he_lt, hRt]
      have hlog_le : 𝒥        (R + t) - 𝒥        ((r₂ - r₁) / (2 * 𝓏        1)) ≤ 𝒥        53 := by
        rw [← 𝔧            (by positivity) (by positivity)]
        exact 𝓧               (by positivity) hratio
      have hmul := mul_le_mul_of_nonneg_left hlog_le hL_pos.le
      calc (r₂ - r₁) * 𝒥        (R + t) - ∫ r in r₁..r₂, 𝒥        |r - t|
          ≤ (r₂ - r₁) * 𝒥        (R + t) - (r₂ - r₁) * 𝒥        ((r₂ - r₁) / (2 * 𝓏        1)) :=
            sub_le_sub_left hint _
        _ = (r₂ - r₁) * (𝒥        (R + t) - 𝒥        ((r₂ - r₁) / (2 * 𝓏        1))) := (mul_sub _ _ _).symm
        _ ≤ (r₂ - r₁) * 𝒥        53 := hmul
    · -- t > 9/20: for every r ∈ [r₁, r₂], t - r ≥ t - r₂ > 0 and (R + t)/(t - r) ≤ 53!
      push Not at ht_sm
      have hpt : ∀ r ∈ Set.Icc r₁ r₂, 𝒥        (R + t) - 𝒥        |r - t| ≤ 𝒥        53 := by
        intro r hr_mem
        have htr_pos : 0 < t - r := by dsimp only [r₂] at hr_mem; linarith [hr_mem.2]
        rw [abs_of_neg (by linarith), neg_sub, ← 𝔧            (by positivity) htr_pos.ne']
        apply 𝓧               (by positivity)
        rw [div_le_iff₀ htr_pos]
        dsimp only [R, r₂] at hr_mem ⊢
        linarith [hr_mem.2]
      have hint_ge : (r₂ - r₁) * (𝒥        (R + t) - 𝒥        53) ≤ ∫ r in r₁..r₂, 𝒥        |r - t| := by
        have h1 : ∀ r ∈ Set.Icc r₁ r₂, 𝒥        (R + t) - 𝒥        53 ≤ 𝒥        |r - t| :=
          fun r hr_mem => by linarith [hpt r hr_mem]
        have hmono := intervalIntegral.integral_mono_on hr.le intervalIntegrable_const (hii_log_shift t) h1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        exact hmono
      linarith
  -- Sum over all a ∈ P.roots to find a single radius r* ∈ [r₁, r₂] where
  --   ∑ a ∈ P.roots, (log(R + ‖a‖) - log|r* - ‖a‖|) ≤ P.roots.card * log 53!
  have hsum_int :
      (∫ r in r₁..r₂, (P.roots.map fun a => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|).sum) ≤
        (r₂ - r₁) * ((P.roots.card : ℝ) * 𝒥        53) := by
    have haux : ∀ s : Multiset ℂ,
        IntervalIntegrable (fun r => (s.map fun a => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|).sum) volume r₁ r₂ ∧
        (∫ r in r₁..r₂, (s.map fun a => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|).sum) ≤
          (r₂ - r₁) * ((s.card : ℝ) * 𝒥        53) := by
      intro s
      induction s using 𝓁                     with
      | empty => simp
      | cons a s ih =>
        have ha_ii : IntervalIntegrable (fun r => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|) volume r₁ r₂ :=
          intervalIntegrable_const.sub (hii_log_shift ‖a‖)
        have ha_le : (∫ r in r₁..r₂, (𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|)) ≤ (r₂ - r₁) * 𝒥        53 := by
          rw [intervalIntegral.integral_sub intervalIntegrable_const (hii_log_shift ‖a‖),
            intervalIntegral.integral_const, smul_eq_mul]
          exact hsingle ‖a‖ (norm_nonneg a)
        have heq_fn : (fun r => ((a ::ₘ s).map fun b => 𝒥        (R + ‖b‖) - 𝒥        |r - ‖b‖|).sum) =
            (fun r => (𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|) +
              (s.map fun b => 𝒥        (R + ‖b‖) - 𝒥        |r - ‖b‖|).sum) := by
          ext r; simp [𝒵                , 𝓲                ]
        refine ⟨by rw [heq_fn]; exact ha_ii.add ih.1, ?_⟩
        rw [heq_fn, intervalIntegral.integral_add ha_ii ih.1, 𝕻                 , Ă           , 𝕟           ]
        linarith [ih.2]
    exact (haux P.roots).2
  -- Therefore there exists r* ∈ [r₁, r₂] avoiding all ‖a‖ (a finite set of measure 0) where the integrand ≤ P.roots.card * log 53!
  have hex_r : ∃ r ∈ Set.Icc r₁ r₂, (∀ a ∈ P.roots, r ≠ ‖a‖) ∧
      (P.roots.map fun a => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|).sum ≤
        (P.roots.card : ℝ) * 𝒥        53 := by
    by_contra hno
    push Not at hno
    let g : ℝ → ℝ := fun r => (P.roots.map fun a => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|).sum
    let bad : Set ℝ := (P.roots.toFinset.image fun a => ‖a‖ : Set ℝ)
    have hbad_null : volume bad = 0 := (𝖁                   _).measure_zero _
    have hae : ∀ᵐ r ∂volume.restrict (Set.Ioc r₁ r₂), (P.roots.card : ℝ) * 𝒥        53 < g r := by
      have hnb : ∀ᵐ r ∂volume.restrict (Set.Ioc r₁ r₂), r ∉ bad := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have : ∀ᵐ r ∂volume, r ∉ bad := by rw [ae_iff]; simpa using hbad_null
        filter_upwards [this] with r hr _; exact hr
      filter_upwards [hnb, ae_restrict_mem measurableSet_Ioc] with r hrnb hrIoc
      refine hno r ⟨hrIoc.1.le, hrIoc.2⟩ fun a ha heq => hrnb ?_
      exact 𝔨.mpr              (𝕛.mpr                ⟨a, 𝒻.mpr                     ha, heq.symm⟩)
    have hg_int : IntegrableOn g (Set.Ioc r₁ r₂) := by
      have haux : ∀ s : Multiset ℂ,
          IntervalIntegrable (fun r => (s.map fun a => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|).sum) volume r₁ r₂ := by
        intro s
        induction s using 𝓁                     with
        | empty => simp
        | cons a s ih =>
          have ha_ii : IntervalIntegrable (fun r => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|) volume r₁ r₂ :=
            intervalIntegrable_const.sub (hii_log_shift ‖a‖)
          have heq_fn : (fun r => ((a ::ₘ s).map fun b => 𝒥        (R + ‖b‖) - 𝒥        |r - ‖b‖|).sum) =
              (fun r => (𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|) +
                (s.map fun b => 𝒥        (R + ‖b‖) - 𝒥        |r - ‖b‖|).sum) := by
            ext r; simp [𝒵                , 𝓲                ]
          rw [heq_fn]; exact ha_ii.add ih
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp (haux P.roots)
    have hlt := setIntegral_lt_of_ae_lt (by rw [𝖚              ]; exact 𝕆.mpr                  hL_pos)
      (integrableOn_const (by simp [𝖚              ] : volume (Set.Ioc r₁ r₂) ≠ ⊤)) hg_int hae
    rw [setIntegral_const, smul_eq_mul, ő                          hr.le,
      ← intervalIntegral.integral_of_le hr.le] at hlt
    exact not_lt_of_ge hsum_int hlt
  obtain ⟨r, hr_mem, hr_ne, hr_sum⟩ := hex_r
  -- Exponentiate hr_sum: ∏ (R + ‖a‖) / ∏ |r - ‖a‖| ≤ 53 ^ P.roots.card ≤ 53 ^ d!
  have hprod_pos : 0 < (P.roots.map fun a => |r - ‖a‖|).prod := by
    apply 𝔫                ; intro x hx
    obtain ⟨a, ha, rfl⟩ := 𝓛.mp                hx
    exact abs_pos.mpr (sub_ne_zero.mpr (hr_ne a ha))
  have hprod_num_pos : 0 < (P.roots.map fun a => R + ‖a‖).prod := by
    apply 𝔫                ; intro x hx
    obtain ⟨a, _, rfl⟩ := 𝓛.mp                hx; positivity
  have hexp_prod : (P.roots.map fun a => R + ‖a‖).prod / (P.roots.map fun a => |r - ‖a‖|).prod ≤
      (53 : ℝ) ^ P.roots.card := by
    have hlog_eq : 𝒥        ((P.roots.map fun a => R + ‖a‖).prod / (P.roots.map fun a => |r - ‖a‖|).prod) =
        (P.roots.map fun a => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|).sum := by
      have haux : ∀ s : Multiset ℂ, (∀ a ∈ s, r ≠ ‖a‖) →
          𝒥        ((s.map fun a => R + ‖a‖).prod / (s.map fun a => |r - ‖a‖|).prod) =
            (s.map fun a => 𝒥        (R + ‖a‖) - 𝒥        |r - ‖a‖|).sum := by
        intro s
        induction s using 𝓁                     with
        | empty => intro _; simp
        | cons a s ih =>
          intro hne_s
          have ha_pos : 0 < |r - ‖a‖| := abs_pos.mpr (sub_ne_zero.mpr (hne_s a (𝔉                      a s)))
          have hs_p1 : (s.map fun b => R + ‖b‖).prod ≠ 0 :=
            (𝔫                 fun x hx => by obtain ⟨b, _, rfl⟩ := 𝓛.mp                hx; positivity).ne'
          have hs_p2 : (s.map fun b => |r - ‖b‖|).prod ≠ 0 :=
            (𝔫                 fun x hx => by
              obtain ⟨b, hb, rfl⟩ := 𝓛.mp                hx
              exact abs_pos.mpr (sub_ne_zero.mpr (hne_s b (𝓅                        hb)))).ne'
          rw [𝒵                , 𝓇                 , 𝒵                , 𝓇                 ,
            𝒵                , 𝓲                , mul_div_mul_comm,
            Š            (div_ne_zero (by positivity) ha_pos.ne') (div_ne_zero hs_p1 hs_p2),
            𝔧            (by positivity) ha_pos.ne',
            ih (fun b hb => hne_s b (𝓅                        hb))]
      exact haux P.roots hr_ne
    rw [← ā            (div_pos hprod_num_pos hprod_pos), hlog_eq,
      ← ā            (by positivity : (0 : ℝ) < (53 : ℝ) ^ P.roots.card), ş           ]
    exact Real.exp_le_exp.mpr hr_sum
  -- Combine with ‖P(z)‖ ≤ ‖lead‖ * ∏ (R + ‖a‖) and ‖lead‖ * ∏ |r - ‖a‖| ≤ ε!
  have hPz_le : ‖P.eval z‖ ≤ ‖P.leadingCoeff‖ * (P.roots.map fun a => R + ‖a‖).prod := by
    have hev : P.eval z = P.leadingCoeff * (P.roots.map fun a => z - a).prod := by
      conv_lhs => rw [hsp]; simp [𝓪                            , 𝔯               ]
    rw [hev, norm_mul, hnorm_mprod, 𝔯               ]
    apply mul_le_mul_of_nonneg_left _ hlead_pos.le
    have haux : ∀ s : Multiset ℂ, (s.map fun a => ‖z - a‖).prod ≤ (s.map fun a => R + ‖a‖).prod := by
      intro s
      induction s using 𝓁                     with
      | empty => simp
      | cons a s ih =>
        rw [𝒵                , 𝓇                 , 𝒵                , 𝓇                 ]
        apply mul_le_mul _ ih (𝕳                    fun x hx => by
          obtain ⟨b, _, rfl⟩ := 𝓛.mp                hx; exact norm_nonneg _) (by positivity)
        calc ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
          _ ≤ R + ‖a‖ := add_le_add hz le_rfl
    exact haux P.roots
  have h53_le : (53 : ℝ) ^ P.roots.card ≤ (53 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) ((𝔇                      P).trans hdeg)
  have h1 : (P.roots.map fun a => R + ‖a‖).prod ≤ (53 : ℝ) ^ d * (P.roots.map fun a => |r - ‖a‖|).prod :=
    (div_le_iff₀ hprod_pos).mp (hexp_prod.trans h53_le)
  calc ‖P.eval z‖
      ≤ ‖P.leadingCoeff‖ * (P.roots.map fun a => R + ‖a‖).prod := hPz_le
    _ ≤ ‖P.leadingCoeff‖ * ((53 : ℝ) ^ d * (P.roots.map fun a => |r - ‖a‖|).prod) :=
        mul_le_mul_of_nonneg_left h1 hlead_pos.le
    _ = (‖P.leadingCoeff‖ * (P.roots.map fun a => |r - ‖a‖|).prod) * (53 : ℝ) ^ d := by ring
    _ ≤ ε * (53 : ℝ) ^ d := mul_le_mul_of_nonneg_right (hprod_le r hr_mem) (by positivity)

/- ## Section 6: Exact Polynomial Finite-Difference Derivative Inversion -/

/-- Exact binomial identity via `f'(u) = 1 - (1 - e^u)^d`:
for `1 ≤ j ≤ d`, `∑_{m=1}^d ((-1)^(m-1)/m) * ∑_{r=0}^m (-1)^(m-r) * choose(m, r) * r^j = [j = 1]`. -/
lemma finite_diff_log_identity {d : ℕ} (hd : 1 ≤ d) :
    ∀ j : ℕ, 1 ≤ j → j ≤ d →
      (∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
        ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * (r : ℂ) ^ j) =
      if j = 1 then 1 else 0 := by
  let f : ℝ → ℂ := fun u =>
    ∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) * (𝒞           (u : ℂ) - 1) ^ m
  -- 1. Compute f'(u) = 1 - (1 - e^u)^d
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (1 - (1 - 𝒞           (u : ℂ)) ^ d) u := by
    intro u
    have hexp_d : HasDerivAt (fun x : ℝ => 𝒞           (x : ℂ) - 1) (𝒞           (u : ℂ)) u := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := 𝓦.hasDerivAt                
      simpa using (h1.cexp.sub_const 1)
    have hterm : ∀ m ∈ 𝒰          1 d,
        HasDerivAt (fun x : ℝ => (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) * (𝒞           (x : ℂ) - 1) ^ m)
          (((-1 : ℂ) ^ (m - 1)) * (𝒞           (u : ℂ) - 1) ^ (m - 1) * 𝒞           (u : ℂ)) u := by
      intro m hm
      have hm1 : 1 ≤ m := (𝒹.mp              hm).1
      have hm_ne : (m : ℂ) ≠ 0 := 𝓣.mpr                (by omega)
      have hp := (hexp_d.pow m).const_mul (((-1 : ℂ) ^ (m - 1)) / (m : ℂ))
      refine hp.congr_deriv ?_
      field_simp [hm_ne]
    have hsum_d := HasDerivAt.fun_sum (u := 𝒰          1 d) hterm
    -- Geometric sum: ∑_{m=1}^d (1 - e^u)^(m-1) * e^u = 1 - (1 - e^u)^d
    have hgeom : (∑ m ∈ 𝒰          1 d, (-1 : ℂ) ^ (m - 1) * (𝒞           (u : ℂ) - 1) ^ (m - 1) *
        𝒞           (u : ℂ)) = 1 - (1 - 𝒞           (u : ℂ)) ^ d := by
      have hrew : ∀ m ∈ 𝒰          1 d,
          (-1 : ℂ) ^ (m - 1) * (𝒞           (u : ℂ) - 1) ^ (m - 1) * 𝒞           (u : ℂ) =
          (1 - 𝒞           (u : ℂ)) ^ (m - 1) * 𝒞           (u : ℂ) := by
        intro m _
        rw [← mul_pow]; congr 2; ring
      rw [𝒬                rfl hrew, ← 𝓫             ]
      have hshift : (∑ m ∈ 𝒰          1 d, (1 - 𝒞           (u : ℂ)) ^ (m - 1)) =
          ∑ r ∈ 𝒢            d, (1 - 𝒞           (u : ℂ)) ^ r := by
        refine 𝔑              (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; exact 𝒪.mpr                (by have := 𝒹.mp              hm; omega)
        · intro m₁ hm₁ m₂ hm₂ heq; have := 𝒹.mp              hm₁; have := 𝒹.mp              hm₂; omega
        · intro r hr; refine ⟨r + 1, 𝒹.mpr              ⟨by omega, by have := 𝒪.mp                hr; omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift]
      have hg := geom_sum_mul (1 - 𝒞           (u : ℂ)) d
      have hsub : (1 - 𝒞           (u : ℂ)) - 1 = -𝒞           (u : ℂ) := by ring
      rw [hsub] at hg
      linear_combination -hg
    simpa [f, hgeom] using hsum_d
  -- 2. Compute iteratedDeriv j f 0 by binomial expansion of (e^u - 1)^m!
  have hf_expand : f = fun u : ℝ =>
      ∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
        ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * 𝒞           ((r : ℂ) * (u : ℂ)) := by
    ext u
    dsimp only [f]
    apply 𝒬                rfl; intro m _
    congr 1
    rw [sub_eq_add_neg, add_pow]
    apply 𝒬                rfl; intro r _
    rw [← 𝓿                  ]; ring
  have hiter_exp : ∀ (r j : ℕ), iteratedDeriv j (fun u : ℝ => 𝒞           ((r : ℂ) * (u : ℂ))) 0 = (r : ℂ) ^ j := by
    intro r j
    have hfun : ∀ k : ℕ, iteratedDeriv k (fun u : ℝ => 𝒞           ((r : ℂ) * (u : ℂ))) =
        fun u : ℝ => (r : ℂ) ^ k * 𝒞           ((r : ℂ) * (u : ℂ)) := by
      intro k
      induction k with
      | zero => ext u; simp
      | succ k ih =>
        rw [iteratedDeriv_succ, ih]
        ext u
        have hd1 : HasDerivAt (fun x : ℝ => (r : ℂ) ^ k * 𝒞           ((r : ℂ) * (x : ℂ)))
            ((r : ℂ) ^ k * ((r : ℂ) * 𝒞           ((r : ℂ) * (u : ℂ)))) u := by
          have h0 : HasDerivAt (fun x : ℝ => (r : ℂ) * (x : ℂ)) (r : ℂ) u := by
            simpa using (𝓦.hasDerivAt                 (x := u)).const_mul (r : ℂ)
          exact ((h0.cexp).const_mul ((r : ℂ) ^ k)).congr_deriv (by ring)
        rw [hd1.deriv, pow_succ]; ring
    rw [hfun j]; simp
  have hiter_f : ∀ j : ℕ, iteratedDeriv j f 0 =
      ∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
        ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * (r : ℂ) ^ j := by
    intro j
    rw [hf_expand]
    -- Use iteratedDeriv_sum and iteratedDeriv_const_mul!
    have hsmooth_exp : ∀ r : ℕ, ContDiff ℝ ⊤ (fun u : ℝ => 𝒞           ((r : ℂ) * (u : ℂ))) := fun r =>
      𝔛.comp                    (contDiff_const.mul 𝓦.contDiff                )
    have hsmooth_inner : ∀ m : ℕ, ContDiff ℝ ⊤ (fun u : ℝ =>
        ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * 𝒞           ((r : ℂ) * (u : ℂ))) :=
      fun m => ContDiff.sum fun r _ => contDiff_const.mul (hsmooth_exp r)
    have h1 : iteratedDeriv j (fun u : ℝ => ∑ m ∈ 𝒰          1 d,
        (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
          ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * 𝒞           ((r : ℂ) * (u : ℂ))) 0 =
        ∑ m ∈ 𝒰          1 d, iteratedDeriv j (fun u : ℝ =>
          (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
            ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * 𝒞           ((r : ℂ) * (u : ℂ))) 0 := by
      have hcd : ∀ m ∈ 𝒰          1 d, ContDiffAt ℝ j (fun u : ℝ =>
          (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
            ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * 𝒞           ((r : ℂ) * (u : ℂ))) 0 :=
        fun m _ => (contDiff_const.mul (hsmooth_inner m)).contDiffAt.of_le le_top
      exact iteratedDeriv_fun_sum hcd
    rw [h1]
    apply 𝒬                rfl; intro m _
    rw [iteratedDeriv_const_mul _ ((hsmooth_inner m).contDiffAt.of_le le_top)]
    congr 1
    have hcd2 : ∀ r ∈ 𝒢            (m + 1), ContDiffAt ℝ j (fun u : ℝ =>
        (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * 𝒞           ((r : ℂ) * (u : ℂ))) 0 :=
      fun r _ => (contDiff_const.mul (hsmooth_exp r)).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_sum hcd2]
    apply 𝒬                rfl; intro r _
    rw [iteratedDeriv_const_mul _ ((hsmooth_exp r).contDiffAt.of_le le_top), hiter_exp r j]
  -- 3. Also show iteratedDeriv j f 0 = if j = 1 then 1 else 0 for 1 ≤ j ≤ d!
  -- Because deriv f = fun u => 1 - (1 - e^u)^d, and iteratedDeriv r (fun u => (1 - e^u)^m) 0 = 0 whenever r < m!
  have hvanish : ∀ (m r : ℕ), r < m →
      iteratedDeriv r (fun u : ℝ => (1 - 𝒞           (u : ℂ)) ^ m) 0 = 0 := by
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      cases r with
      | zero => simp [iteratedDeriv_zero]
      | succ r =>
        rw [iteratedDeriv_succ']
        have hd_pow : deriv (fun u : ℝ => (1 - 𝒞           (u : ℂ)) ^ (m + 1)) =
            fun u : ℝ => -((m + 1 : ℂ) * (𝒞           (u : ℂ) * (1 - 𝒞           (u : ℂ)) ^ m)) := by
          ext u
          have h1 : HasDerivAt (fun x : ℝ => 1 - 𝒞           (x : ℂ)) (-𝒞           (u : ℂ)) u := by
            have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := 𝓦.hasDerivAt                
            simpa using h0.cexp.const_sub (1 : ℂ)
          have h2 := h1.pow (m + 1)
          change HasDerivAt (fun x : ℝ => (1 - 𝒞           (x : ℂ)) ^ (m + 1)) _ u at h2
          rw [h2.deriv]; push_cast; ring
        rw [hd_pow]
        have hsmooth_g : ContDiff ℝ ⊤ (fun u : ℝ => (1 - 𝒞           (u : ℂ)) ^ m) :=
          (contDiff_const.sub (𝔛.comp                    𝓦.contDiff                )).pow m
        have hsmooth_e : ContDiff ℝ ⊤ (fun u : ℝ => 𝒞           (u : ℂ)) :=
          𝔛.comp                    𝓦.contDiff                
        have hneg : iteratedDeriv r (fun u : ℝ => -((m + 1 : ℂ) * (𝒞           (u : ℂ) * (1 - 𝒞           (u : ℂ)) ^ m))) 0 =
            -((m + 1 : ℂ) * iteratedDeriv r (fun u : ℝ => 𝒞           (u : ℂ) * (1 - 𝒞           (u : ℂ)) ^ m) 0) := by
          rw [iteratedDeriv_fun_neg, iteratedDeriv_const_mul _ ((hsmooth_e.mul hsmooth_g).contDiffAt.of_le le_top)]
        rw [hneg]
        -- Apply Leibniz rule (`iteratedDeriv_mul`) to e^u * (1 - e^u)^m!
        rw [show (fun u : ℝ => 𝒞           (u : ℂ) * (1 - 𝒞           (u : ℂ)) ^ m) =
            (fun u : ℝ => 𝒞           (u : ℂ)) * (fun u : ℝ => (1 - 𝒞           (u : ℂ)) ^ m) from rfl,
          iteratedDeriv_mul (hsmooth_e.contDiffAt.of_le le_top) (hsmooth_g.contDiffAt.of_le le_top)]
        have hsum0' : ∑ i ∈ 𝒢            (r + 1),
            (r.choose i : ℂ) * iteratedDeriv i (fun u : ℝ => 𝒞           (u : ℂ)) 0 *
             iteratedDeriv (r - i) (fun u : ℝ => (1 - 𝒞           (u : ℂ)) ^ m) 0 = 0 := by
          apply 𝓢                 ; intro i hi
          have hlt : r - i < m := by have := 𝒪.mp                hi; omega
          rw [ih (r - i) hlt, mul_zero]
        rw [hsum0', mul_zero, neg_zero]
  intro j hj1 hjd
  rw [← hiter_f j]
  have hderiv_eq : deriv f = fun u : ℝ => 1 - (1 - 𝒞           (u : ℂ)) ^ d := by
    ext u; exact (hf_deriv u).deriv
  have hj_eq : j = (j - 1) + 1 := by omega
  rw [hj_eq, iteratedDeriv_succ', hderiv_eq]
  rcases eq_or_lt_of_le hj1 with rfl | hgt1
  · simp [iteratedDeriv_zero, zero_pow (show d ≠ 0 by omega)]
  · rw [if_neg (by omega)]
    have hsmooth_g : ContDiff ℝ ⊤ (fun u : ℝ => (1 - 𝒞           (u : ℂ)) ^ d) :=
      (contDiff_const.sub (𝔛.comp                    𝓦.contDiff                )).pow d
    rw [iteratedDeriv_fun_sub (contDiff_const.contDiffAt.of_le le_top) (hsmooth_g.contDiffAt.of_le le_top)]
    have hc0 : iteratedDeriv (j - 1) (fun _ : ℝ => (1 : ℂ)) 0 = 0 := by
      have : j - 1 = (j - 2) + 1 := by omega
      rw [this, iteratedDeriv_succ', deriv_const']
      simp
    rw [hc0, hvanish d (j - 1) (by omega), sub_zero]

/-- Exact finite-difference derivative formula for any polynomial `P` of degree `≤ d` (`d ≥ 1`):
`s * P'(w) = ∑_{m=1}^d ((-1)^(m-1)/m) * ∑_{r=0}^{m-1} (-1)^(m-1-r) * choose(m-1, r) * (P(w + (r+1)s) - P(w + rs))`. -/
lemma poly_finite_diff_deriv {d : ℕ} (hd : 1 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree ≤ d)
    (w s : ℂ) :
    s * P.derivative.eval w =
      ∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
        ∑ j ∈ 𝒢            m, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) *
          (P.eval (w + ((j : ℂ) + 1) * s) - P.eval (w + (j : ℂ) * s)) := by
  -- First telescope the inner sum over j ∈ range m to ∑_{r=0}^m (-1)^(m-r) choose(m, r) P(w + r s)!
  have htelescope : ∀ (m : ℕ) (hm : 1 ≤ m) (g : ℕ → ℂ),
      (∑ j ∈ 𝒢            m, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) * (g (j + 1) - g j)) =
      ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * g r := by
    intro m hm g
    have hsplit : ∀ j, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) * (g (j + 1) - g j) =
        (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) * g (j + 1) -
        (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) * g j := fun j => by ring
    simp_rw [hsplit]
    rw [𝓮                     ]
    -- Re-index first sum by r = j + 1 ∈ [1, m], second sum stays r ∈ [0, m-1]!
    have hsum1 : ∑ j ∈ 𝒢            m, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) * g (j + 1) =
        ∑ r ∈ 𝒢            (m + 1),
          (if r = 0 then 0 else (-1 : ℂ) ^ (m - r) * ((m - 1).choose (r - 1) : ℂ) * g r) := by
      rw [𝕴                     ]
      simp only [↓reduceIte, add_zero]
      apply 𝒬                rfl; intro j _
      rw [if_neg (Nat.succ_ne_zero j)]
      simp [show m - (j + 1) = m - 1 - j by omega]
    have hsum2 : ∑ j ∈ 𝒢            m, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) * g j =
        ∑ r ∈ 𝒢            (m + 1),
          (if r = m then 0 else (-1 : ℂ) ^ (m - 1 - r) * ((m - 1).choose r : ℂ) * g r) := by
      rw [𝓶                    ]
      simp only [↓reduceIte, add_zero]
      apply 𝒬                rfl; intro j hj
      rw [if_neg (ne_of_lt (𝒪.mp                hj))]
    rw [hsum1, hsum2, ← 𝓮                     ]
    apply 𝒬                rfl; intro r hr
    have hrle : r ≤ m := 𝖘                 (𝒪.mp                hr)
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_pos rfl, if_neg (by omega), zero_sub, 𝖂                    , 𝖂                    ]
      have hsign : -((-1 : ℂ) ^ (m - 1)) = (-1 : ℂ) ^ m := by
        have hm' : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hm', pow_succ]
        ring
      simp only [Nat.sub_zero, 𝕟           , mul_one, ← neg_mul, hsign]
    · by_cases hrm : r = m
      · subst hrm
        rw [if_neg hr0, if_pos rfl, sub_zero, Nat.sub_self, pow_zero, 𝖝              ,
          𝖝              ]
      · rw [if_neg hr0, if_neg hrm]
        have hch : (m.choose r : ℂ) = ((m - 1).choose (r - 1) : ℂ) + ((m - 1).choose r : ℂ) := by
          have h1 : m = (m - 1) + 1 := by omega
          have h2 : r = (r - 1) + 1 := by omega
          have hnat : m.choose r = (m - 1).choose (r - 1) + (m - 1).choose r := by
            conv_lhs => rw [h1, h2, Nat.choose_succ_succ]
            rw [Nat.succ_eq_add_one, ← h2]
          exact_mod_cast hnat
        have hsign : (-1 : ℂ) ^ (m - r) = -((-1 : ℂ) ^ (m - 1 - r)) := by
          have : m - r = (m - 1 - r) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hch, hsign]; ring
  have hrhs : (∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
        ∑ j ∈ 𝒢            m, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) *
          (P.eval (w + ((j : ℂ) + 1) * s) - P.eval (w + (j : ℂ) * s))) =
      ∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
        ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * P.eval (w + (r : ℂ) * s) := by
    apply 𝒬                rfl; intro m hm
    congr 1
    simpa [Ă           , 𝕟           ] using
      htelescope m (𝒹.mp              hm).1 (fun r => P.eval (w + (r : ℂ) * s))
  rw [hrhs]
  -- Expand P(w + u) = ∑_{j=0}^d c_j u^j where c_j = (P.comp (X + C w)).coeff j!
  let Q : ℂ[X] := P.comp (X + C w)
  have hQ_deg : Q.natDegree ≤ d := by
    calc Q.natDegree ≤ P.natDegree * (X + C w).natDegree := 𝓆                           
      _ ≤ d * 1 := 𝕄              hdeg ((𝓰                           _ _).trans (by simp))
      _ = d := 𝕃           d
  have hQ_eval : ∀ u : ℂ, P.eval (w + u) = ∑ j ∈ 𝒢            (d + 1), Q.coeff j * u ^ j := by
    intro u
    have h1 : Q.eval u = P.eval (w + u) := by simp only [Q, eval_comp, eval_add, eval_X, eval_C]; rw [add_comm]
    rw [← h1, 𝕒                             (𝕡                 hQ_deg)]
  have hQ_d1 : P.derivative.eval w = Q.coeff 1 := by
    have h1 : Q.derivative.eval 0 = P.derivative.eval w := by
      dsimp only [Q]
      rw [𝓜                         , eval_mul, eval_comp, 𝕣                        ,
        𝓈                      , 𝓑                      , add_zero, eval_one, one_mul,
        eval_add, eval_X, eval_C, zero_add]
    rw [← h1, ← Đ                                 , 𝔟                          ]
    simp
  simp_rw [hQ_eval]
  -- Swap sums: outer sum over j ∈ range (d + 1)!
  have hswap : (∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
      ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) *
        ∑ j ∈ 𝒢            (d + 1), Q.coeff j * ((r : ℂ) * s) ^ j) =
      ∑ j ∈ 𝒢            (d + 1), Q.coeff j * s ^ j *
        (∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
          ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * (r : ℂ) ^ j) := by
    have h1 : ∀ m : ℕ, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
        ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) *
          ∑ j ∈ 𝒢            (d + 1), Q.coeff j * ((r : ℂ) * s) ^ j =
        ∑ j ∈ 𝒢            (d + 1), Q.coeff j * s ^ j *
          ((((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
            ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * (r : ℂ) ^ j) := by
      intro m
      simp_rw [𝓬             ]
      rw [𝖏              ]
      apply 𝒬                rfl; intro j _
      apply 𝒬                rfl; intro r _
      rw [mul_pow]; ring
    simp_rw [h1]
    rw [𝖏              ]
    apply 𝒬                rfl; intro j _
    rw [← 𝓬             ]
  rw [hswap, 𝕴                     ]
  -- j = 0 term vanishes because ∑_{r=0}^m (-1)^(m-r) choose(m, r) = (1 - 1)^m = 0 for m ≥ 1!
  have hj0 : (∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
      ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * (r : ℂ) ^ 0) = 0 := by
    apply 𝓢                 ; intro m hm
    have hm1 : 1 ≤ m := (𝒹.mp              hm).1
    have hbin : ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * (r : ℂ) ^ 0 = 0 := by
      have h := add_pow (1 : ℂ) (-1 : ℂ) m
      rw [add_neg_cancel, zero_pow (by omega)] at h
      rw [h]
      apply 𝒬                rfl; intro r _
      simp only [one_pow, pow_zero, one_mul, mul_one]
    rw [hbin, mul_zero]
  rw [hj0, mul_zero, add_zero]
  -- For 1 ≤ j + 1 ≤ d, apply `finite_diff_log_identity`!
  have hrest : (∑ j ∈ 𝒢            d, Q.coeff (j + 1) * s ^ (j + 1) *
      (∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
        ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * (r : ℂ) ^ (j + 1))) =
      s * Q.coeff 1 := by
    have hterm : ∀ j ∈ 𝒢            d,
        Q.coeff (j + 1) * s ^ (j + 1) *
          (∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
            ∑ r ∈ 𝒢            (m + 1), (-1 : ℂ) ^ (m - r) * (m.choose r : ℂ) * (r : ℂ) ^ (j + 1)) =
        if j = 0 then s * Q.coeff 1 else 0 := by
      intro j hj
      have hjle : j + 1 ≤ d := 𝒪.mp                hj
      rw [finite_diff_log_identity hd (j + 1) (by omega) hjle]
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte, zero_add, pow_one, mul_one]; ring
      · rw [if_neg (by omega), if_neg h0, mul_zero]
    rw [𝒬                rfl hterm, Ŀ                 ]
    simp [show 0 ∈ 𝒢            d from 𝒪.mpr                (by omega)]
  rw [hrest, hQ_d1]

lemma poly_finite_diff_deriv_bound {d : ℕ} (hd : 1 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree ≤ d)
    (w s : ℂ) {M_F : ℝ} (hM : 0 ≤ M_F)
    (hF : ∀ j < d, ‖P.eval (w + ((j : ℂ) + 1) * s) - P.eval (w + (j : ℂ) * s)‖ ≤ M_F) :
    ‖s‖ * ‖P.derivative.eval w‖ ≤ (2 : ℝ) ^ d * M_F := by
  rw [← norm_mul, poly_finite_diff_deriv hd P hdeg w s]
  calc ‖∑ m ∈ 𝒰          1 d, (((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
          ∑ j ∈ 𝒢            m, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) *
            (P.eval (w + ((j : ℂ) + 1) * s) - P.eval (w + (j : ℂ) * s))‖
      ≤ ∑ m ∈ 𝒰          1 d, ‖(((-1 : ℂ) ^ (m - 1)) / (m : ℂ)) *
          ∑ j ∈ 𝒢            m, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) *
            (P.eval (w + ((j : ℂ) + 1) * s) - P.eval (w + (j : ℂ) * s))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ 𝒰          1 d, (2 : ℝ) ^ (m - 1) * M_F := by
        apply 𝓒                ; intro m hm
        have hm1 : 1 ≤ m := (𝒹.mp              hm).1
        have hmd : m ≤ d := (𝒹.mp              hm).2
        rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, 𝕷                   ]
        have hinv : (1 : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one (𝔪.mpr            (by omega))]; exact_mod_cast hm1
        have hinner : ‖∑ j ∈ 𝒢            m, (-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) *
            (P.eval (w + ((j : ℂ) + 1) * s) - P.eval (w + (j : ℂ) * s))‖ ≤ (2 : ℝ) ^ (m - 1) * M_F := by
          calc ‖∑ j ∈ 𝒢            m, _‖
              ≤ ∑ j ∈ 𝒢            m, ‖(-1 : ℂ) ^ (m - 1 - j) * ((m - 1).choose j : ℂ) *
                  (P.eval (w + ((j : ℂ) + 1) * s) - P.eval (w + (j : ℂ) * s))‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ 𝒢            m, ((m - 1).choose j : ℝ) * M_F := by
                apply 𝓒                ; intro j hj
                rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                  𝕷                   ]
                exact mul_le_mul_of_nonneg_left (hF j (lt_of_lt_of_le (𝒪.mp                hj) hmd))
                  (𝓚               _)
            _ = (∑ j ∈ 𝒢            m, ((m - 1).choose j : ℝ)) * M_F := (𝓫              _ _ _).symm
            _ = (2 : ℝ) ^ (m - 1) * M_F := by
                have hsum_ch : ∑ j ∈ 𝒢            m, ((m - 1).choose j : ℝ) = (2 : ℝ) ^ (m - 1) := by
                  have hm' : m = (m - 1) + 1 := by omega
                  conv_lhs => rw [hm']
                  exact_mod_cast Nat.sum_range_choose (m - 1)
                rw [hsum_ch]
        calc (1 : ℝ) / (m : ℝ) * ‖∑ j ∈ 𝒢            m, _‖
            ≤ 1 * ((2 : ℝ) ^ (m - 1) * M_F) := mul_le_mul hinv hinner (norm_nonneg _) zero_le_one
          _ = (2 : ℝ) ^ (m - 1) * M_F := one_mul _
    _ = (∑ m ∈ 𝒰          1 d, (2 : ℝ) ^ (m - 1)) * M_F := (𝓫              _ _ _).symm
    _ ≤ (2 : ℝ) ^ d * M_F := by
        apply mul_le_mul_of_nonneg_right _ hM
        have hshift : ∑ m ∈ 𝒰          1 d, (2 : ℝ) ^ (m - 1) = ∑ r ∈ 𝒢            d, (2 : ℝ) ^ r := by
          refine 𝔑              (fun m _ => m - 1) ?_ ?_ ?_ ?_
          · intro m hm; exact 𝒪.mpr                (by have := 𝒹.mp              hm; omega)
          · intro m₁ hm₁ m₂ hm₂ heq; have := 𝒹.mp              hm₁; have := 𝒹.mp              hm₂; omega
          · intro r hr; refine ⟨r + 1, 𝒹.mpr              ⟨by omega, by have := 𝒪.mp                hr; omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hshift]
        have hg := geom_sum_mul (2 : ℝ) d
        linarith

/- ## Section 7: Final Numerical Closing and Assembly of `H4` -/

lemma final_exponential_closing {n k : ℕ} (hn : 256 ≤ n) (hk : 2 ≤ k) (hkn : 256 * k ≤ 33 * n) :
    (1800000 : ℝ) * (k : ℝ) * (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1) ≤
      (n : ℝ) * (19 / 20 : ℝ) ^ (n - 1) * 𝓏        (-(46 / 5 : ℝ)) / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := 𝔪.mpr            (by omega)
  have hk_le : (k : ℝ) ≤ (33 / 256 : ℝ) * (n : ℝ) := by
    have : (256 * k : ℝ) ≤ (33 * n : ℝ) := by exact_mod_cast hkn
    linarith
  -- Step 1: exp(46/5) < 10000 (since e < 272/100 and (272/100)^46 < 10000^5)
  have hexp_bd : 𝓏        (46 / 5 : ℝ) < 10000 := by
    have h1 : 𝓏        1 < 272 / 100 := by linarith [𝖉                 ]
    have hpow5 : (𝓏        (46 / 5 : ℝ)) ^ 5 = (𝓏        1) ^ 46 := by
      rw [← 𝖖               , ← 𝖖               ]; congr 1; norm_num
    have hlt5 : (𝓏        (46 / 5 : ℝ)) ^ 5 < (10000 : ℝ) ^ 5 := by
      rw [hpow5]
      have h5 : (272 / 100 : ℝ) ^ 5 ≤ 149 := by norm_num
      have h45 : (272 / 100 : ℝ) ^ 45 ≤ (149 : ℝ) ^ 9 := by
        rw [show (45 : ℕ) = 5 * 9 by rfl, pow_mul]
        exact pow_le_pow_left₀ (by positivity) h5 9
      calc (𝓏        1) ^ 46 < (272 / 100 : ℝ) ^ 46 :=
            pow_lt_pow_left₀ h1 (𝕚            1).le (by norm_num)
        _ = (272 / 100 : ℝ) ^ 45 * (272 / 100 : ℝ) := by rw [pow_succ]
        _ ≤ (149 : ℝ) ^ 9 * (272 / 100 : ℝ) := mul_le_mul_of_nonneg_right h45 (by positivity)
        _ < (10000 : ℝ) ^ 5 := by norm_num
    by_contra hge
    push Not at hge
    have : (10000 : ℝ) ^ 5 ≤ (𝓏        (46 / 5 : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
    linarith
  have hexp_neg_ge : (1 / 10000 : ℝ) ≤ 𝓏        (-(46 / 5 : ℝ)) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (𝕚            _) hexp_bd.le
  -- Step 2: ((23/48) / (19/20))^n * 106^k ≤ ((115/228)^256 * 106^33) < 10^{-9}!
  have hbase_256 : ((115 / 228 : ℝ) ^ 256 * (106 : ℝ) ^ 33) ≤ (1 / 10 ^ 9 : ℝ) := by
    have ha1 : (115 / 228 : ℝ) ^ 8 ≤ 42 / 10000 := by norm_num
    have ha2 : (115 / 228 : ℝ) ^ 32 ≤ 312 / (10 : ℝ) ^ 12 := by
      calc (115 / 228 : ℝ) ^ 32 = ((115 / 228 : ℝ) ^ 8) ^ 4 := by rw [← pow_mul]
        _ ≤ (42 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) ha1 4
        _ ≤ 312 / (10 : ℝ) ^ 12 := by norm_num
    have ha3 : (115 / 228 : ℝ) ^ 128 ≤ 95 / (10 : ℝ) ^ 40 := by
      calc (115 / 228 : ℝ) ^ 128 = ((115 / 228 : ℝ) ^ 32) ^ 4 := by rw [← pow_mul]
        _ ≤ (312 / (10 : ℝ) ^ 12) ^ 4 := pow_le_pow_left₀ (by positivity) ha2 4
        _ ≤ 95 / (10 : ℝ) ^ 40 := by norm_num
    have ha4 : (115 / 228 : ℝ) ^ 256 ≤ 1 / (10 : ℝ) ^ 76 := by
      calc (115 / 228 : ℝ) ^ 256 = ((115 / 228 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]
        _ ≤ (95 / (10 : ℝ) ^ 40) ^ 2 := pow_le_pow_left₀ (by positivity) ha3 2
        _ ≤ 1 / (10 : ℝ) ^ 76 := by norm_num
    have hb1 : (106 : ℝ) ^ 3 ≤ 12 * (10 : ℝ) ^ 5 := by norm_num
    have hb2 : (106 : ℝ) ^ 33 ≤ 75 * (10 : ℝ) ^ 65 := by
      calc (106 : ℝ) ^ 33 = ((106 : ℝ) ^ 3) ^ 11 := by rw [← pow_mul]
        _ ≤ (12 * (10 : ℝ) ^ 5) ^ 11 := pow_le_pow_left₀ (by positivity) hb1 11
        _ = (12 : ℝ) ^ 11 * ((10 : ℝ) ^ 5) ^ 11 := by rw [mul_pow]
        _ ≤ (75 * (10 : ℝ) ^ 10) * (10 : ℝ) ^ 55 := by
            rw [← pow_mul]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 75 * (10 : ℝ) ^ 65 := by
            rw [mul_assoc, ← pow_add]
    calc (115 / 228 : ℝ) ^ 256 * (106 : ℝ) ^ 33
        ≤ (1 / (10 : ℝ) ^ 76) * (75 * (10 : ℝ) ^ 65) :=
            mul_le_mul ha4 hb2 (by positivity) (by positivity)
      _ = 75 / (10 : ℝ) ^ 11 := by
            have h76 : (10 : ℝ) ^ 76 = (10 : ℝ) ^ 65 * (10 : ℝ) ^ 11 := by rw [← pow_add]
            rw [h76]
            have h65 : (10 : ℝ) ^ 65 ≠ 0 := by positivity
            field_simp [h65]
      _ ≤ 1 / 10 ^ 9 := by norm_num
  have hpow_256 : (((23 / 48 : ℝ) / (19 / 20 : ℝ)) ^ n * (106 : ℝ) ^ k) ^ 256 ≤
      ((1 / 10 ^ 9 : ℝ)) ^ n := by
    have hrat : (23 / 48 : ℝ) / (19 / 20 : ℝ) = 115 / 228 := by norm_num
    rw [hrat, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 256, pow_mul]
    have hk_pow : (106 : ℝ) ^ (k * 256) ≤ ((106 : ℝ) ^ 33) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((115 / 228 : ℝ) ^ 256) ^ n * (106 : ℝ) ^ (k * 256)
        ≤ ((115 / 228 : ℝ) ^ 256) ^ n * ((106 : ℝ) ^ 33) ^ n :=
          mul_le_mul_of_nonneg_left hk_pow (by positivity)
      _ = ((115 / 228 : ℝ) ^ 256 * (106 : ℝ) ^ 33) ^ n := (mul_pow _ _ n).symm
      _ ≤ (1 / 10 ^ 9 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase_256 n
  have hpow_le : ((23 / 48 : ℝ) / (19 / 20 : ℝ)) ^ n * (106 : ℝ) ^ k ≤ (1 / 10 ^ 9 : ℝ) := by
    have hle1 : (1 / 10 ^ 9 : ℝ) ^ n ≤ (1 / 10 ^ 9 : ℝ) ^ 256 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    have hcomb := hpow_256.trans hle1
    by_contra hgt
    push Not at hgt
    have : (1 / 10 ^ 9 : ℝ) ^ 256 < (((23 / 48 : ℝ) / (19 / 20 : ℝ)) ^ n * (106 : ℝ) ^ k) ^ 256 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
  -- Step 3: Multiply out cleanly!
  have h19_eq : (19 / 20 : ℝ) ^ n = (19 / 20 : ℝ) * (19 / 20 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have h106_eq : (106 : ℝ) ^ k = 106 * (106 : ℝ) ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have h23_bd : (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1) ≤
      (19 / 20 : ℝ) ^ (n - 1) * ((19 / 20 : ℝ) / (106 * 10 ^ 9)) := by
    have h1 : (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ k ≤ (1 / 10 ^ 9 : ℝ) * (19 / 20 : ℝ) ^ n := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hpow_le
      exact hpow_le
    rw [h19_eq, h106_eq] at h1
    have : (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1) =
        ((23 / 48 : ℝ) ^ n * (106 * (106 : ℝ) ^ (k - 1))) / 106 := by ring
    rw [this, div_le_iff₀ (by norm_num)]
    linarith
  calc (1800000 : ℝ) * (k : ℝ) * (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1)
      = (1800000 * (k : ℝ)) * ((23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1)) := by ring
    _ ≤ (1800000 * ((33 / 256 : ℝ) * (n : ℝ))) *
          ((19 / 20 : ℝ) ^ (n - 1) * ((19 / 20 : ℝ) / (106 * 10 ^ 9))) := by
        apply mul_le_mul (by linarith) h23_bd (by positivity) (by positivity)
    _ = (n : ℝ) * (19 / 20 : ℝ) ^ (n - 1) * (1800000 * (33 / 256) * (19 / 20) / (106 * 10 ^ 9)) := by ring
    _ ≤ (n : ℝ) * (19 / 20 : ℝ) ^ (n - 1) * ((1 / 10000 : ℝ) / 4) := by
        apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ ≤ (n : ℝ) * (19 / 20 : ℝ) ^ (n - 1) * (𝓏        (-(46 / 5 : ℝ)) / 4) := by
        apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_neg_ge (by norm_num)) (by positivity)
    _ = (n : ℝ) * (19 / 20 : ℝ) ^ (n - 1) * 𝓏        (-(46 / 5 : ℝ)) / 4 := by ring

end OMA.Erdos114H4

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.H4 := by
  open Polynomial Complex MeasureTheory Filter Set Metric OMA.Erdos114H4 in
  intro n k hn hk hkn G hG hdG hcG hD ξ hξ hξ_sum hT z hz
  let T : ℂ[X] := ∑ j ∈ 𝒢            (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)
  let Q : ℂ[X] := G - T
  have hQ_deg : Q.natDegree ≤ k - 1 :=
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.remainder_natDegree_le (by omega) (by omega) G hdG
  -- 1. Select a good angle θ and two zero-deficit heights h₁, h₂ with 1/(900k) ≤ h₁ - h₂ ≤ 9/(200k)!
  obtain ⟨θ, _, hsin, h₁, h₂, h_sign, hδ_lo, hδ_hi, hfull₁, hfull₂⟩ :=
    exists_good_angle_and_two_heights hn hk G hG hdG hD
  have hh₁_abs : (3 / 100 : ℝ) ≤ |h₁| ∧ |h₁| ≤ 33 / 200 := by
    rcases h_sign with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [abs_of_pos (by linarith [h1.1])]; exact h1
    · rw [abs_of_neg (by linarith [h1.2])]; constructor <;> linarith [h1.1, h1.2]
  have hh₂_abs : (3 / 100 : ℝ) ≤ |h₂| ∧ |h₂| ≤ 33 / 200 := by
    rcases h_sign with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [abs_of_pos (by linarith [h2.1])]; exact h2
    · rw [abs_of_neg (by linarith [h2.2])]; constructor <;> linarith [h2.1, h2.2]
  -- 2. At both h₁ and h₂, bound ‖(slicePolyC Q θ h).eval w‖ ≤ 500 * (23/48)^n * 53^(k-1) on ‖w‖ ≤ 61/50!
  let ε : ℝ := 500 * (23 / 48 : ℝ) ^ n
  have hε_pos : 0 < ε := by positivity
  have hPQ_bound : ∀ h : ℝ, (3 / 100 : ℝ) ≤ |h| → |h| ≤ 33 / 200 →
      ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard = n →
      ∀ w : ℂ, ‖w‖ ≤ 61 / 50 → ‖(slicePolyC Q θ h).eval w‖ ≤ ε * (53 : ℝ) ^ (k - 1) := by
    intro h hh_lo hh_hi hfull w hw
    have hk_roots := slicePolyR_at_least_k_roots_in_disk hn hk hkn G hG hdG hcG ξ hξ hξ_sum
      hsin hh_lo hh_hi hfull
    -- Verify the Rouche hypothesis on every circle r ∈ [7/50, 377/1200]:
    --   ∃ u with ‖u‖ = r and ‖(slicePolyC Q θ h).eval u‖ ≤ ε!
    have hmin_ann : ∀ r ∈ Set.Icc (7 / 50 : ℝ) (377 / 1200),
        ∃ u : ℂ, ‖u‖ = r ∧ ‖(slicePolyC Q θ h).eval u‖ ≤ ε := by
      intro r hr_mem
      by_contra hno
      push Not at hno
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_mem.1
      -- On sphere 0 r, ‖(slicePolyC T θ h).eval u‖ ≤ ε < ‖(slicePolyC Q θ h).eval u‖!
      have hdom : ∀ u ∈ Metric.sphere (0 : ℂ) r,
          ‖(slicePolyC T θ h).eval u‖ < ‖(slicePolyC Q θ h).eval u‖ := by
        intro u hu
        have hu_norm : ‖u‖ = r := by simpa [Metric.mem_sphere] using hu
        have hT_le : ‖(slicePolyC T θ h).eval u‖ ≤ ε := by
          rw [slicePolyC_eval]
          have harg1 : ‖𝒞           ((θ : ℂ) * Complex.I) * (u + (h : ℂ) * Complex.I)‖ ≤ 23 / 48 := by
            rw [norm_mul, 𝓃                            , one_mul]
            calc ‖u + (h : ℂ) * Complex.I‖ ≤ ‖u‖ + ‖(h : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = r + |h| := by rw [hu_norm, norm_mul, 𝓂                , 𝓊               , 𝔊             , mul_one]
              _ ≤ 377 / 1200 + 33 / 200 := add_le_add hr_mem.2 hh_hi
              _ = 23 / 48 := by norm_num
          have harg2 : ‖𝒞           ((θ : ℂ) * Complex.I) * (star u + (h : ℂ) * Complex.I)‖ ≤ 23 / 48 := by
            rw [norm_mul, 𝓃                            , one_mul]
            calc ‖star u + (h : ℂ) * Complex.I‖ ≤ ‖star u‖ + ‖(h : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = r + |h| := by rw [norm_star, hu_norm, norm_mul, 𝓂                , 𝓊               , 𝔊             , mul_one]
              _ ≤ 377 / 1200 + 33 / 200 := add_le_add hr_mem.2 hh_hi
              _ = 23 / 48 := by norm_num
          rw [norm_div, norm_mul, 𝕌                 , 𝔊             , mul_one]
          have h1 := hT _ harg1
          have h2 := hT _ harg2
          have htri : ‖T.eval (𝒞           ((θ : ℂ) * Complex.I) * (u + (h : ℂ) * Complex.I)) -
              star (T.eval (𝒞           ((θ : ℂ) * Complex.I) * (star u + (h : ℂ) * Complex.I)))‖ ≤
              ε + ε := by
            calc ‖_ - star _‖ ≤ ‖T.eval _‖ + ‖star (T.eval _)‖ := norm_sub_le _ _
              _ = ‖T.eval _‖ + ‖T.eval _‖ := by rw [norm_star]
              _ ≤ ε + ε := add_le_add h1 h2
          linarith only [htri]
        exact lt_of_le_of_lt hT_le (hno u hu_norm)
      -- By Polynomial Rouche, slicePolyC G θ h = slicePolyC Q θ h + slicePolyC T θ h has ≤ k - 1 roots in ball 0 r!
      have hG_add : slicePolyC G θ h = slicePolyC Q θ h + slicePolyC T θ h := by
        rw [← slicePolyC_add]; congr 1; simp [Q]
      have hrouche := poly_rouche_roots_le hr_pos (slicePolyC Q θ h) (slicePolyC T θ h) hdom
      rw [← hG_add] at hrouche
      have hdeg_PQ : (slicePolyC Q θ h).natDegree ≤ k - 1 :=
        (slicePolyC_natDegree_le Q θ h).trans hQ_deg
      -- Every real root x ∈ (-7/50, 7/50) of slicePolyR G θ h gives a complex root (x : ℂ) in ball 0 r!
      have hPG_ne : slicePolyC G θ h ≠ 0 := by
        intro h0
        have h1 := slicePolyR_map G θ h
        rw [h0] at h1
        have h2 : slicePolyR G θ h = 0 :=
          𝕤                        (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (by simpa using h1)
        have h3 := slicePolyR_leading_coeff G hG hdG θ h
        rw [h2, 𝒳                    ] at h3
        exact hsin h3.symm
      have hfinC : ({u : ℂ | ‖u‖ < r ∧ (slicePolyC G θ h).eval u = 0}).Finite :=
        ((slicePolyC G θ h).roots.toFinset.finite_toSet).subset fun u hu => by
          rw [𝔨             , 𝒻                    , 𝒴                    hPG_ne]; exact hu.2
      have hsub_img : (fun x : ℝ => (x : ℂ)) '' {x : ℝ | x ∈ Set.Ioo (-(7 / 50 : ℝ)) (7 / 50) ∧
          (slicePolyR G θ h).eval x = 0} ⊆ {u : ℂ | ‖u‖ < r ∧ (slicePolyC G θ h).eval u = 0} := by
        rintro _ ⟨x, ⟨hxIoo, hx0⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [𝓂                , 𝓊               , abs_lt]
          exact ⟨by linarith [hxIoo.1, hr_mem.1], by linarith [hxIoo.2, hr_mem.1]⟩
        · rw [slicePolyC_eval_real, ← slicePolyR_eval, hx0, 𝕁                  ]
      have hge_k : k ≤ ({u : ℂ | ‖u‖ < r ∧ (slicePolyC G θ h).eval u = 0}).ncard := by
        calc k ≤ ({x : ℝ | x ∈ Set.Ioo (-(7 / 50 : ℝ)) (7 / 50) ∧ (slicePolyR G θ h).eval x = 0}).ncard := hk_roots
          _ = ((fun x : ℝ => (x : ℂ)) '' {x : ℝ | x ∈ Set.Ioo (-(7 / 50 : ℝ)) (7 / 50) ∧
                (slicePolyR G θ h).eval x = 0}).ncard :=
              (Set.ncard_image_of_injective _ 𝓀                       ).symm
          _ ≤ ({u : ℂ | ‖u‖ < r ∧ (slicePolyC G θ h).eval u = 0}).ncard :=
              𝔎                  hsub_img hfinC
      omega
    exact cartan_annulus_bound (slicePolyC Q θ h) ((slicePolyC_natDegree_le Q θ h).trans hQ_deg)
      hε_pos hmin_ann w hw
  have hPQ₁ := hPQ_bound h₁ hh₁_abs.1 hh₁_abs.2 hfull₁
  have hPQ₂ := hPQ_bound h₂ hh₂_abs.1 hh₂_abs.2 hfull₂
  -- 3. Central-difference cancellation between h₁ and h₂!
  -- Let P := polyConj (rotPoly Q θ), δ := h₁ - h₂, P₁ := P.comp (X - C (δ * I)), s := 2 * δ * I.
  let P : ℂ[X] := polyConj (rotPoly Q θ)
  let δ : ℝ := h₁ - h₂
  let s : ℂ := 2 * (δ : ℂ) * Complex.I
  let P₁ : ℂ[X] := P.comp (X - C ((δ : ℂ) * Complex.I))
  have hP₁_deg : P₁.natDegree ≤ k - 1 := by
    calc P₁.natDegree ≤ P.natDegree * (X - C ((δ : ℂ) * Complex.I)).natDegree := 𝓆                           
      _ ≤ (k - 1) * 1 := 𝕄             
            ((polyConj_natDegree_le _).trans ((rotPoly_natDegree_le _ _).trans hQ_deg))
            (by rw [𝕓                           ])
      _ = k - 1 := 𝕃           _
  -- Check exact central-difference identity:
  --   P₁(u + s) - P₁(u) = 2 * I * (slicePolyC Q θ h₁ (u + i*h₂) - slicePolyC Q θ h₂ (u + i*h₁))!
  have hdiff_id : ∀ u : ℂ, P₁.eval (u + s) - P₁.eval u =
      2 * Complex.I * ((slicePolyC Q θ h₁).eval (u + (h₂ : ℂ) * Complex.I) -
        (slicePolyC Q θ h₂).eval (u + (h₁ : ℂ) * Complex.I)) := by
    intro u
    have h1 : P₁.eval (u + s) = P.eval (u + (δ : ℂ) * Complex.I) := by
      simp only [P₁, eval_comp, eval_sub, eval_X, eval_C, s]; congr 1; ring
    have h2 : P₁.eval u = P.eval (u - (δ : ℂ) * Complex.I) := by
      simp only [P₁, eval_comp, eval_sub, eval_X, eval_C]
    rw [h1, h2]
    have hslice_rew : ∀ (h a : ℝ), 2 * Complex.I * (slicePolyC Q θ h).eval (u + (a : ℂ) * Complex.I) =
        (rotPoly Q θ).eval (u + ((a + h : ℝ) : ℂ) * Complex.I) -
          P.eval (u + ((a - h : ℝ) : ℂ) * Complex.I) := by
      intro h a
      unfold slicePolyC
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
      simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, ← mul_assoc,
        mul_inv_cancel₀ h2I, one_mul, P]
      congr 1 <;> (congr 1; push_cast; ring)
    rw [mul_sub, hslice_rew h₁ h₂, hslice_rew h₂ h₁]
    have h12 : (h₂ + h₁ : ℝ) = h₁ + h₂ := add_comm h₂ h₁
    have hd1 : ((h₁ - h₂ : ℝ) : ℂ) * Complex.I = (δ : ℂ) * Complex.I := rfl
    have hd2 : u + ((h₂ - h₁ : ℝ) : ℂ) * Complex.I = u - (δ : ℂ) * Complex.I := by
      dsimp only [δ]; push_cast; ring
    rw [h12, hd1, hd2]
    ring
  -- Evaluate at w₀ := star (e^{-iθ} * z) + i * δ so ‖P₁'(w₀)‖ = ‖Q'(z)‖!
  let w₀ : ℂ := star (𝒞           (-((θ : ℂ) * Complex.I)) * z) + (δ : ℂ) * Complex.I
  have hnorm_P₁' : ‖P₁.derivative.eval w₀‖ = ‖Q.derivative.eval z‖ := by
    have h1 : P₁.derivative.eval w₀ = P.derivative.eval (star (𝒞           (-((θ : ℂ) * Complex.I)) * z)) := by
      dsimp only [P₁, w₀]
      rw [𝓜                         , 𝓍                        , 𝓈                      ,
        𝓑                      , sub_zero, eval_mul, eval_one, one_mul, eval_comp, eval_sub,
        eval_X, eval_C, add_sub_cancel_right]
    rw [h1]
    dsimp only [P]
    rw [polyConj_derivative, polyConj_eval, star_star, norm_star, rotPoly_derivative_eval,
      norm_mul, 𝓃                            , one_mul]
    congr 2
    rw [← mul_assoc, ← 𝓯              , add_neg_cancel, 𝖈               , one_mul]
  -- Check norm of arguments w₀ + j*s + i*h₁ and w₀ + j*s + i*h₂ for all j < k - 1!
  have hF_bd : ∀ j < k - 1, ‖P₁.eval (w₀ + ((j : ℂ) + 1) * s) - P₁.eval (w₀ + (j : ℂ) * s)‖ ≤
      4 * ε * (53 : ℝ) ^ (k - 1) := by
    intro j hj
    rw [show w₀ + ((j : ℂ) + 1) * s = (w₀ + (j : ℂ) * s) + s by ring,
      hdiff_id, norm_mul, norm_mul, 𝕌                 , 𝔊             , mul_one]
    have harg : ∀ h' : ℝ, |h'| ≤ 33 / 200 →
        ‖w₀ + (j : ℂ) * s + (h' : ℂ) * Complex.I‖ ≤ 61 / 50 := by
      intro h' hh'
      have hrew : w₀ + (j : ℂ) * s + (h' : ℂ) * Complex.I =
          star (𝒞           (-((θ : ℂ) * Complex.I)) * z) +
            (((2 * (j : ℝ) + 1) * δ + h' : ℝ) : ℂ) * Complex.I := by
        dsimp only [w₀, s]; push_cast; ring
      rw [hrew]
      have hterm1 : ‖star (𝒞           (-((θ : ℂ) * Complex.I)) * z)‖ = ‖z‖ := by
        rw [norm_star, norm_mul,
          show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝓃                            , one_mul]
      have hj_le : 2 * (j : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have : 2 * j + 1 ≤ 2 * k := by omega
        exact_mod_cast this
      have hδ_pos : 0 ≤ δ := le_trans (by positivity) hδ_lo
      have hterm2 : |(2 * (j : ℝ) + 1) * δ + h'| ≤ 9 / 100 + 33 / 200 := by
        calc |(2 * (j : ℝ) + 1) * δ + h'|
            ≤ |(2 * (j : ℝ) + 1) * δ| + |h'| := abs_add_le _ _
          _ = (2 * (j : ℝ) + 1) * δ + |h'| := by rw [abs_of_nonneg (by positivity)]
          _ ≤ (2 * (k : ℝ)) * ((9 : ℝ) / (200 * (k : ℝ))) + 33 / 200 :=
              add_le_add (mul_le_mul hj_le hδ_hi hδ_pos (by positivity)) hh'
          _ = 9 / 100 + 33 / 200 := by
              have hk0 : (k : ℝ) ≠ 0 := 𝓣.mpr                (by omega)
              field_simp [hk0]; ring
      calc ‖star (𝒞           (-((θ : ℂ) * Complex.I)) * z) +
              (((2 * (j : ℝ) + 1) * δ + h' : ℝ) : ℂ) * Complex.I‖
          ≤ ‖star (𝒞           (-((θ : ℂ) * Complex.I)) * z)‖ +
              ‖(((2 * (j : ℝ) + 1) * δ + h' : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖z‖ + |(2 * (j : ℝ) + 1) * δ + h'| := by
            rw [hterm1, norm_mul, 𝓂                , 𝓊               , 𝔊             , mul_one]
        _ ≤ 19 / 20 + (9 / 100 + 33 / 200) := add_le_add hz hterm2
        _ ≤ 61 / 50 := by norm_num
    have hb1 := hPQ₁ _ (harg h₂ hh₂_abs.2)
    have hb2 := hPQ₂ _ (harg h₁ hh₁_abs.2)
    have htri : ‖(slicePolyC Q θ h₁).eval (w₀ + (j : ℂ) * s + (h₂ : ℂ) * Complex.I) -
        (slicePolyC Q θ h₂).eval (w₀ + (j : ℂ) * s + (h₁ : ℂ) * Complex.I)‖ ≤
        ε * (53 : ℝ) ^ (k - 1) + ε * (53 : ℝ) ^ (k - 1) :=
      (norm_sub_le _ _).trans (add_le_add hb1 hb2)
    linarith only [htri]
  -- 4. Apply Section 6 (finite-difference derivative bound) and Section 7 (exponential closing)!
  have hfd := poly_finite_diff_deriv_bound (by omega : 1 ≤ k - 1) P₁ hP₁_deg w₀ s (by positivity) hF_bd
  rw [hnorm_P₁'] at hfd
  have hns : (2 : ℝ) / (900 * (k : ℝ)) ≤ ‖s‖ := by
    have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
    dsimp only [s]
    rw [norm_mul, norm_mul, 𝕌                 , 𝓂                , 𝓊               ,
      abs_of_pos hδ_pos, 𝔊             , mul_one]
    have h2eq : (2 : ℝ) / (900 * (k : ℝ)) = 2 * ((1 : ℝ) / (900 * (k : ℝ))) := by ring
    dsimp only [δ]
    linarith only [h2eq, hδ_lo]
  have hns_pos : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) hns
  have hQ'_bd : ‖Q.derivative.eval z‖ ≤ (1800000 : ℝ) * (k : ℝ) * (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1) := by
    have hmul : (2 : ℝ) / (900 * (k : ℝ)) * ‖Q.derivative.eval z‖ ≤
        (2 : ℝ) ^ (k - 1) * (4 * ε * (53 : ℝ) ^ (k - 1)) :=
      (mul_le_mul_of_nonneg_right hns (norm_nonneg _)).trans hfd
    have h106 : (2 : ℝ) ^ (k - 1) * (53 : ℝ) ^ (k - 1) = (106 : ℝ) ^ (k - 1) := by
      rw [← mul_pow]; norm_num
    have hsimp : (2 : ℝ) ^ (k - 1) * (4 * ε * (53 : ℝ) ^ (k - 1)) =
        2000 * (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1) := by
      dsimp only [ε]; linear_combination 4 * (500 * (23 / 48 : ℝ) ^ n) * h106
    rw [hsimp] at hmul
    have hk_pos : (0 : ℝ) < (k : ℝ) := 𝔪.mpr            (by omega)
    have hdiv := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 450 * (k : ℝ) by positivity)
    have hlhs : 450 * (k : ℝ) * (2 / (900 * (k : ℝ)) * ‖Q.derivative.eval z‖) = ‖Q.derivative.eval z‖ := by
      field_simp [hk_pos.ne']; ring
    rw [hlhs] at hdiv
    have hrhs_eq : 450 * (k : ℝ) * (2000 * (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1)) =
        900000 * (k : ℝ) * (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1) := by ring
    have hnn : (0 : ℝ) ≤ (k : ℝ) * (23 / 48 : ℝ) ^ n * (106 : ℝ) ^ (k - 1) := by positivity
    linarith only [hdiv, hrhs_eq, hnn]
  exact hQ'_bd.trans (final_exponential_closing hn hk hkn)

-- checker infrastructure retry marker; removed in the next commit
