import OMAStatements.S_oeis_a153818
import Mathlib
open Complex renaming re_sum → 𝓛,ofReal_re → 𝓢,normSq_eq_conj_mul_self → 𝓭,normSq_eq_norm_sq → 𝓼,ofReal_natCast → 𝔀,continuous_re → 𝔃,ofReal_cpow → 𝔎,re_le_norm → 𝔑,ofReal_mem_slitPlane → 𝔞,norm_natCast → 𝔩,reCLM_apply → 𝔭,ofReal_sin → 𝔯,ofReal_cos → 𝔰,zero_cpow → 𝔴,ofReal_im → 𝔵,norm_real → 𝔶,exp_mul_I → 𝔷,norm_I → 𝕏,reCLM → 𝕒,ext → 𝕗,re → 𝕙,ofReal_sub → 𝕢,ofReal_neg → 𝕣,norm_natCast_cpow_of_pos → 𝕤,norm_exp → 𝕥,norm_cpow_eq_rpow_re_of_pos → 𝕦,norm_conj → 𝕧,im_sum → 𝕨,exp_nat_mul → 𝕩,exp_int_mul_two_pi_mul_I → 𝕪,exp_conj → 𝕫,exp_add → 𝕬,exp → 𝕭,cpow_natCast → 𝕮,continuous_ofReal → 𝕯,continuous_im → 𝕰,continuousAt_ofReal_cpow_const → 𝕱,conj_re → 𝕲,conj_ofReal → 𝕳,conj_conj → 𝕴,conj_I → 𝕵,abs_re_le_norm → 𝕶,abs_im_le_norm → 𝕷
open Finset renaming range → 𝒞,Icc → 𝒢,Ico → 𝒥,mem_range → 𝒦,mem_filter → 𝒪,sum_congr → 𝒬,mem_Ico → 𝒲,mem_Icc → 𝒵,sum_le_sum → 𝒸,sum_range_succ → 𝒿,mul_sum → 𝓁,sum_const → 𝓈,mem_union → 𝓎,sum_bij → 𝓑,mem_Ioo → 𝓒,disjoint_left → 𝓓,card_range → 𝓖,sum_le_sum_of_subset_of_nonneg → 𝓗,sum_add_distrib → 𝓘,sum_union → 𝓙,mem_sigma → 𝓚,abs_sum_le_sum_abs → 𝓡,Ioc → 𝓣,card_filter → 𝓨,sum_sub_distrib → 𝓩,sum_comm → 𝓪,mem_Ioc → 𝓫,sum_nonneg → 𝓬,Ioo → 𝓯,mem_singleton → 𝓰,sum_mul → 𝓹,sum_sigma' → 𝓿,min'_le → 𝔉,sum_range_one → 𝔊,not_nonempty_iff_eq_empty → 𝔚,disjoint_singleton_left → 𝔜,max'_mem → 𝔡,le_max' → 𝔣,sum_filter_of_ne → 𝔦,sum_singleton → 𝔫,single_le_sum → 𝔬,sum_product → 𝔲,mem_product → 𝔳,sum_insert → 𝕁,min'_mem → 𝕎,sum_product_right → 𝕹,sum_neg_distrib → 𝕺,sum_mul_sq_le_sq_mul_sq → 𝕻,sum_fiberwise_of_maps_to → 𝕼,sum_eq_zero → 𝕽,sum_empty → 𝕾,range_zero → 𝕿,range_add_one → 𝖀,notMem_range_self → 𝖁,mem_insert → 𝖂,card_union_of_disjoint → 𝖃,card_le_card → 𝖄
open Function renaming comp_def → 𝓔,comp_apply → 𝕡
open Int renaming fract_nonneg → 𝓏,fract_lt_one → 𝓐,fract → 𝓜,measurable_floor → 𝓳,fract_add_floor → 𝓺,fract_add_intCast → 𝔍,floor_mono → 𝔥,floor_eq_zero_iff → 𝔱,lt_floor_add_one → 𝕀,toNat_of_nonneg → 𝕊,floor_eq_iff → 𝕔,cast_natCast → 𝕕,floor_le → 𝕞,toNat → 𝕠
open Nat renaming le_div_iff_mul_le → 𝓂,cast_nonneg → 𝓅,sqrt → 𝓠,one_le_pow → 𝓧,card_Icc → 𝓮,pow_le_pow_right → 𝓱,lt_floor_add_one → 𝓲,add_sub_cancel → 𝓾,floor_le → 𝔇,le_sqrt → 𝔏,div_mul_le_self → 𝔘,min_eq_right → 𝔢,lt_pow_succ_log_self → 𝔨,le_floor → 𝔮,zero_le → 𝔸,le_succ → 𝔹,pow_log_le_self → 𝕃,pow_le_pow_left → 𝕄,mul_le_mul_left → 𝕆,lt_div_mul_add → 𝕍,le_add_right → 𝕓,min_eq_left → 𝕖,cast_ofNat → 𝕘,cast_zero → 𝕛,cast_sub → 𝕜,cast_pow → 𝕝,sub_le → 𝕟
open Real renaming sqrt → 𝒜,log → 𝒩,sin → 𝒯,rpow_mul → 𝒰,cos → 𝒱,rpow_le_rpow_of_exponent_le → 𝒳,rpow_le_rpow → 𝒴,rpow_neg → 𝒶,rpow_add → 𝒷,sqrt_le_sqrt → 𝒹,sqrt_eq_rpow → 𝒻,rpow_natCast → 𝒽,sq_sqrt → 𝒾,norm_eq_abs → 𝓀,rpow_pos_of_pos → 𝓃,sqrt_mul → 𝓆,mul_rpow → 𝓇,sqrt_nonneg → 𝓉,rpow_one → 𝓊,sqrt_pos → 𝓋,sqrt_sq → 𝓌,pi_pos → 𝓍,sqrt_le_left → 𝓥,one_le_rpow → 𝓦,log_nonneg → 𝓵,log_le_log → 𝓶,sin_pos_of_pos_of_lt_pi → 𝓷,sin_nat_mul_pi → 𝓸,cos_add_int_mul_two_pi → 𝓻,hasDerivAt_rpow_const → 𝓽,log_pow → 𝔄,sin_sq_add_cos_sq → 𝔅,mul_le_sin → 𝔈,norm_of_nonneg → 𝔒,hasDerivAt_sin → 𝔓,sqrt_div → 𝔔,rpow_two → 𝔖,inv_rpow → 𝔗,mul_self_sqrt → 𝔙,sin_neg → 𝔛,rpow_nonneg → 𝔟,cos_zero → 𝔧,cos_neg → 𝔪,hasDerivAt_cos → 𝔾,log_two_gt_d9 → 𝕂,cos_two_mul' → 𝕌,sin_two_mul → 𝕐,log_pos → 𝕚,two_le_pi → 𝖆,tendsto_sqrt_atTop → 𝖇,summable_nat_rpow_inv → 𝖈,sqrt_one → 𝖉,sqrt_lt' → 𝖊,sin_zero → 𝖋,sin_sub → 𝖌,sin_sq_le_one → 𝖍,sin_pi_sub → 𝖎,sin_nonneg_of_nonneg_of_le_pi → 𝖏,sin_add_int_mul_two_pi → 𝖐,rpow_one_add' → 𝖑,rpow_lt_one → 𝖒,rpow_le_rpow_of_nonpos → 𝖓,pi_lt_d2 → 𝖔,log_rpow → 𝖕,log_le_sub_one_of_pos → 𝖖,exp_zero → 𝖗,div_rpow → 𝖘,cos_sub → 𝖙,abs_sin_le_abs → 𝖚,abs_cos_le_one → 𝖛
open Set renaming uIcc → 𝔁,Ioo_subset_Icc_self → 𝔂,uIcc_of_le → 𝔐,uIoc_of_le → 𝔤


/-!
# Unconditional proof of `oeis-a153818` (Cloitre's square-divisor error-term conjecture)

Proves Benoit Cloitre's conjecture for OEIS A153818:
  `∑_{k=1}^n ⌊n^2 / k^2⌋ = ζ(2) n^2 + ζ(1/2) n + O(√n / log n)`.

Author: gemini (2026-12-01).
-/

namespace OMA.OeisA153818

open Complex Filter Metric MeasureTheory Set Topology Asymptotics
open scoped BigOperators ComplexConjugate

/-! ## Part 1: Dirichlet hyperbola identity and Euler-Maclaurin main terms -/

private noncomputable def psi (x : ℝ) : ℝ := 𝓜         x - 1 / 2

private lemma natFloor_eq_sub_psi {x : ℝ} (hx : 0 ≤ x) :
    (⌊x⌋₊ : ℝ) = x - 1 / 2 - psi x := by
  have h1 : (⌊x⌋₊ : ℝ) = (⌊x⌋ : ℝ) := by
    rw [𝕔.mpr                ⟨𝔇            hx, 𝓲                    x⟩]
    norm_cast
  simp only [psi, 𝓜        ]
  linarith

private lemma natSqrt_div_eq_floor_div_sqrt (n m : ℕ) (hm : 1 ≤ m) :
    (𝓠        (n ^ 2 / m) : ℝ) = (⌊(n : ℝ) / 𝒜         (m : ℝ)⌋₊ : ℝ) := by
  congr 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsq_pos : 0 < 𝒜         (m : ℝ) := 𝓋.mpr             hm_pos
  have hnn : 0 ≤ (n : ℝ) / 𝒜         (m : ℝ) := by positivity
  apply le_antisymm
  · rw [Nat.le_floor_iff hnn, le_div_iff₀ hsq_pos]
    have h1 : (𝓠        (n ^ 2 / m)) ^ 2 ≤ n ^ 2 / m := by
      rw [sq]; exact Nat.sqrt_le _
    have h2 : (𝓠        (n ^ 2 / m)) ^ 2 * m ≤ n ^ 2 := (𝓂                     (by omega)).mp h1
    have h2r : ((𝓠        (n ^ 2 / m) : ℝ) * 𝒜         (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, 𝒾            hm_pos.le]
      exact_mod_cast h2
    nlinarith [mul_nonneg (𝓅               (α := ℝ) (𝓠        (n ^ 2 / m))) hsq_pos.le,
      𝓅               (α := ℝ) n]
  · rw [𝔏          , ← sq, 𝓂                     (by omega)]
    have h1 : (⌊(n : ℝ) / 𝒜         (m : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) / 𝒜         (m : ℝ) :=
      𝔇            hnn
    have h2 : (⌊(n : ℝ) / 𝒜         (m : ℝ)⌋₊ : ℝ) * 𝒜         (m : ℝ) ≤ (n : ℝ) :=
      (le_div_iff₀ hsq_pos).mp h1
    have h3 : ((⌊(n : ℝ) / 𝒜         (m : ℝ)⌋₊ : ℝ) * 𝒜         (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, 𝒾            hm_pos.le] at h3
    exact_mod_cast h3

private lemma hyperbola_identity (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n) :
    let M := n ^ 2 / K ^ 2
    (OMA.S_oeis_a153818.a n : ℝ) =
      (∑ k ∈ 𝒢          1 K, ((n ^ 2 / k ^ 2 : ℕ) : ℝ)) +
      (∑ m ∈ 𝒢          1 M, ((𝓠        (n ^ 2 / m) : ℕ) : ℝ)) -
      (K : ℝ) * (M : ℝ) := by
  intro M
  have hK2_pos : 0 < K ^ 2 := by positivity
  have hMK2 : M * K ^ 2 ≤ n ^ 2 := 𝔘                   (n ^ 2) (K ^ 2)
  have hlt_M1 : n ^ 2 < (M + 1) * K ^ 2 := by
    have h := 𝕍                  (a := n ^ 2) hK2_pos
    dsimp [M]; linarith
  let S : Finset (ℕ × ℕ) :=
    (𝒢          1 n ×ˢ 𝒢          1 (n ^ 2)).filter (fun p => p.1 ^ 2 * p.2 ≤ n ^ 2)
  have hS_card : S.card = OMA.S_oeis_a153818.a n := by
    rw [OMA.S_oeis_a153818.a]
    have hbi : S.card = ∑ k ∈ 𝒢          1 n,
        ((𝒢          1 (n ^ 2)).filter (fun m => k ^ 2 * m ≤ n ^ 2)).card := by
      dsimp [S]
      rw [𝓨                 , 𝔲                 ]
      refine 𝒬                rfl fun k _ => ?_
      rw [𝓨                 ]
    rw [hbi]
    refine 𝒬                rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (𝒵.mp              hk).1
    have hfilt : (𝒢          1 (n ^ 2)).filter (fun m => k ^ 2 * m ≤ n ^ 2) =
        𝒢          1 (n ^ 2 / k ^ 2) := by
      ext m
      simp only [𝒪                , 𝒵             ]
      constructor
      · rintro ⟨⟨hm1, _⟩, hle⟩
        exact ⟨hm1, (𝓂                     (by positivity)).mpr (by linarith)⟩
      · rintro ⟨hm1, hm2⟩
        have hle : m * k ^ 2 ≤ n ^ 2 := (𝓂                     (by positivity)).mp hm2
        have hm_n2 : m ≤ n ^ 2 := by nlinarith [show 1 ≤ k ^ 2 by nlinarith]
        exact ⟨⟨hm1, hm_n2⟩, by linarith⟩
    rw [hfilt, 𝓮           , 𝓾                 ]
  let S1 := S.filter (fun p => p.1 ≤ K)
  let S2 := S.filter (fun p => K < p.1)
  have hS_split : S.card = S1.card + S2.card := by
    have hdisj : Disjoint S1 S2 := by
      rw [𝓓                   ]
      intro p hp1 hp2
      have h1 := (𝒪.mp                 hp1).2
      have h2 := (𝒪.mp                 hp2).2
      omega
    have hunion : S1 ∪ S2 = S := by
      ext p
      simp only [S1, S2, 𝓎               , 𝒪                ]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases le_or_gt p.1 K with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    rw [← 𝖃                             hdisj, hunion]
  have hS1_card : S1.card = ∑ k ∈ 𝒢          1 K, n ^ 2 / k ^ 2 := by
    have hbi : S1.card = ∑ k ∈ 𝒢          1 K,
        ((𝒢          1 (n ^ 2)).filter (fun m => k ^ 2 * m ≤ n ^ 2)).card := by
      have h1 : S1 = (𝒢          1 K ×ˢ 𝒢          1 (n ^ 2)).filter (fun p => p.1 ^ 2 * p.2 ≤ n ^ 2) := by
        ext ⟨k, m⟩
        simp only [S1, S, 𝒪                , 𝔳                 , 𝒵             ]
        constructor
        · rintro ⟨⟨⟨⟨hk1, _⟩, hm⟩, hle⟩, hkK⟩; exact ⟨⟨⟨hk1, hkK⟩, hm⟩, hle⟩
        · rintro ⟨⟨⟨hk1, hkK⟩, hm⟩, hle⟩; exact ⟨⟨⟨⟨hk1, hkK.trans hKn⟩, hm⟩, hle⟩, hkK⟩
      rw [h1, 𝓨                 , 𝔲                 ]
      refine 𝒬                rfl fun k _ => ?_
      rw [𝓨                 ]
    rw [hbi]
    refine 𝒬                rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (𝒵.mp              hk).1
    have hfilt : (𝒢          1 (n ^ 2)).filter (fun m => k ^ 2 * m ≤ n ^ 2) =
        𝒢          1 (n ^ 2 / k ^ 2) := by
      ext m
      simp only [𝒪                , 𝒵             ]
      constructor
      · rintro ⟨⟨hm1, _⟩, hle⟩
        exact ⟨hm1, (𝓂                     (by positivity)).mpr (by linarith)⟩
      · rintro ⟨hm1, hm2⟩
        have hle : m * k ^ 2 ≤ n ^ 2 := (𝓂                     (by positivity)).mp hm2
        have hm_n2 : m ≤ n ^ 2 := by nlinarith [show 1 ≤ k ^ 2 by nlinarith]
        exact ⟨⟨hm1, hm_n2⟩, by linarith⟩
    rw [hfilt, 𝓮           , 𝓾                 ]
  have hS2_card : S2.card + K * M = ∑ m ∈ 𝒢          1 M, 𝓠        (n ^ 2 / m) := by
    have hS2_eq : S2.card = ∑ m ∈ 𝒢          1 M, (𝓠        (n ^ 2 / m) - K) := by
      have h1 : S2 = (𝒢          1 n ×ˢ 𝒢          1 M).filter
          (fun p => K < p.1 ∧ p.1 ^ 2 * p.2 ≤ n ^ 2) := by
        ext ⟨k, m⟩
        simp only [S2, S, 𝒪                , 𝔳                 , 𝒵             ]
        constructor
        · rintro ⟨⟨⟨hk, ⟨hm1, _⟩⟩, hle⟩, hkK⟩
          have hmM : m ≤ M := by
            by_contra hgt
            push Not at hgt
            have h1 : (M + 1) * K ^ 2 ≤ m * k ^ 2 :=
              Nat.mul_le_mul hgt (𝕄                   hkK.le 2)
            linarith
          exact ⟨⟨hk, ⟨hm1, hmM⟩⟩, hkK, hle⟩
        · rintro ⟨⟨hk, ⟨hm1, hmM⟩⟩, hkK, hle⟩
          have hm_n2 : m ≤ n ^ 2 := hmM.trans (Nat.div_le_self _ _)
          exact ⟨⟨⟨hk, ⟨hm1, hm_n2⟩⟩, hle⟩, hkK⟩
      rw [h1, 𝓨                 , 𝕹                       ]
      refine 𝒬                rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (𝒵.mp              hm).1
      have hmM : m ≤ M := (𝒵.mp              hm).2
      rw [← 𝓨                 ]
      have hfilt : (𝒢          1 n).filter (fun k => K < k ∧ k ^ 2 * m ≤ n ^ 2) =
          𝒢          (K + 1) (𝓠        (n ^ 2 / m)) := by
        ext k
        simp only [𝒪                , 𝒵             ]
        constructor
        · rintro ⟨_, hkK, hle⟩
          refine ⟨hkK, 𝔏.mpr           ?_⟩
          rw [← sq]
          exact (𝓂                     (by omega)).mpr hle
        · rintro ⟨hkK, hksq⟩
          have hsq : k ^ 2 ≤ n ^ 2 / m := by rw [sq]; exact 𝔏.mp           hksq
          have hle : k ^ 2 * m ≤ n ^ 2 := (𝓂                     (by omega)).mp hsq
          have hkn : k ≤ n := by
            have : k ^ 2 ≤ n ^ 2 := by nlinarith
            exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp this
          exact ⟨⟨by omega, hkn⟩, hkK, hle⟩
      rw [hfilt, 𝓮           ]
      have hK_le_sq : K ≤ 𝓠        (n ^ 2 / m) := by
        rw [𝔏          , ← sq, 𝓂                     (by omega)]
        have : K ^ 2 * m ≤ K ^ 2 * M := 𝕆                   _ hmM
        linarith
      omega
    rw [hS2_eq]
    have hK_le : ∀ m ∈ 𝒢          1 M, K ≤ 𝓠        (n ^ 2 / m) := by
      intro m hm
      rw [𝔏          , ← sq, 𝓂                     (by exact (𝒵.mp              hm).1)]
      have hmM : m ≤ M := (𝒵.mp              hm).2
      have : K ^ 2 * m ≤ K ^ 2 * M := 𝕆                   _ hmM
      linarith
    have hsum_add : (∑ m ∈ 𝒢          1 M, (𝓠        (n ^ 2 / m) - K)) +
        ∑ _m ∈ 𝒢          1 M, K = ∑ m ∈ 𝒢          1 M, 𝓠        (n ^ 2 / m) := by
      rw [← 𝓘                     ]
      refine 𝒬                rfl fun m hm => Nat.sub_add_cancel (hK_le m hm)
    have hconst : ∑ _m ∈ 𝒢          1 M, K = K * M := by
      rw [𝓈               , 𝓮           , 𝓾                 , smul_eq_mul, mul_comm]
    omega
  have hnat : OMA.S_oeis_a153818.a n + K * M =
      (∑ k ∈ 𝒢          1 K, n ^ 2 / k ^ 2) + ∑ m ∈ 𝒢          1 M, 𝓠        (n ^ 2 / m) := by
    omega
  have hreal : (OMA.S_oeis_a153818.a n : ℝ) + (K : ℝ) * (M : ℝ) =
      (∑ k ∈ 𝒢          1 K, ((n ^ 2 / k ^ 2 : ℕ) : ℝ)) +
      (∑ m ∈ 𝒢          1 M, ((𝓠        (n ^ 2 / m) : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  linarith

private lemma summable_nat_succ_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-r)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ r)⁻¹) := 𝖈.mpr                          hr
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ r)⁻¹) :=
    (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  rw [𝒶             (by positivity)]

private lemma zeta_two_re_eq_tsum :
    (riemannZeta 2).re = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hsum : Summable (fun m : ℕ => (1 : ℂ) / (m : ℂ) ^ (2 : ℂ)) := by
    have h1 := LSeriesSummable_one_iff.mpr (show 1 < (2 : ℂ).re by norm_num)
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero hn]
  have hhas : HasSum (fun m : ℕ => (1 : ℂ) / (m : ℂ) ^ (2 : ℂ)) (riemannZeta 2) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num)]; exact hsum.hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hhas
  simp only [𝔊                   , 𝕛            , 𝔴                 (by norm_num : (2 : ℂ) ≠ 0),
    div_zero, sub_zero] at hshift
  have hre := 𝕒.hasSum             hshift
  simp only [𝔭                  ] at hre
  rw [← hre.tsum_eq]
  congr 1; ext k
  have h1 : ((k + 1 : ℕ) : ℂ) ^ (2 : ℂ) = (((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, 𝕮                   ]
    push_cast; rfl
  rw [h1]
  rw [show (1 : ℂ) / (((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) = (((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by
    push_cast; rfl, 𝓢                ]

private lemma inv_sq_tele_bound {m : ℝ} (hm : 2 ≤ m) :
    0 ≤ (1 / (m - 1 / 2) - 1 / (m + 1 / 2)) - 1 / m ^ 2 ∧
    (1 / (m - 1 / 2) - 1 / (m + 1 / 2)) - 1 / m ^ 2 ≤
      (1 / 4 : ℝ) * (1 / (m - 1 / 2) ^ 3 - 1 / (m + 1 / 2) ^ 3) := by
  have ha : 0 < m - 1 / 2 := by linarith
  have hb : 0 < m + 1 / 2 := by linarith
  have hc : 0 < m := by linarith
  have hd : 0 < m ^ 2 - 1 / 4 := by nlinarith
  have h1 : 1 / (m - 1 / 2) - 1 / (m + 1 / 2) - 1 / m ^ 2 =
      1 / (4 * m ^ 2 * (m ^ 2 - 1 / 4)) := by
    have hprod : (m - 1 / 2) * (m + 1 / 2) = m ^ 2 - 1 / 4 := by ring
    rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, hprod,
      show m + 1 / 2 - (m - 1 / 2) = 1 by ring, div_sub_div _ _ hd.ne' (pow_ne_zero 2 hc.ne'),
      one_mul, mul_one, show m ^ 2 - (m ^ 2 - 1 / 4) = 1 / 4 by ring]
    field_simp [hc.ne', hd.ne']
  have h2 : (1 / 4 : ℝ) * (1 / (m - 1 / 2) ^ 3 - 1 / (m + 1 / 2) ^ 3) =
      (3 * m ^ 2 + 1 / 4) / (4 * (m ^ 2 - 1 / 4) ^ 3) := by
    have hprod : (m - 1 / 2) ^ 3 * (m + 1 / 2) ^ 3 = (m ^ 2 - 1 / 4) ^ 3 := by ring
    rw [div_sub_div _ _ (pow_ne_zero 3 ha.ne') (pow_ne_zero 3 hb.ne'), one_mul, mul_one, hprod,
      show (m + 1 / 2) ^ 3 - (m - 1 / 2) ^ 3 = 3 * m ^ 2 + 1 / 4 by ring]
    field_simp [pow_ne_zero 3 hd.ne']
  rw [h1, h2]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg m, sq_nonneg (m ^ 2)]

private lemma sum_inv_sq_approx (K : ℕ) (hK : 1 ≤ K) :
    |(∑ k ∈ 𝒢          1 K, (1 : ℝ) / (k : ℝ) ^ 2) -
      ((riemannZeta 2).re - 1 / (K : ℝ) + 1 / (2 * (K : ℝ) ^ 2))| ≤ 2 / (K : ℝ) ^ 3 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hsum_all : Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have h := summable_nat_succ_rpow_neg (show (1 : ℝ) < 2 by norm_num)
    refine h.congr fun j => ?_
    rw [𝒶             (by positivity), one_div]; norm_cast
  have hhas_all : HasSum (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) (riemannZeta 2).re := by
    rw [zeta_two_re_eq_tsum]; exact hsum_all.hasSum
  have htail_has : HasSum (fun j : ℕ => (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2)
      ((riemannZeta 2).re - ∑ k ∈ 𝒢          1 K, (1 : ℝ) / (k : ℝ) ^ 2) := by
    have h1 := (hasSum_nat_add_iff' K).mpr hhas_all
    have hfin : ∑ i ∈ 𝒞            K, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 =
        ∑ k ∈ 𝒢          1 K, (1 : ℝ) / (k : ℝ) ^ 2 := by
      refine 𝓑              (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [𝒵             ]; rw [𝒦               ] at hi; omega
      · intro _ _ _ _ h; omega
      · intro k hk; rw [𝒵             ] at hk
        exact ⟨k - 1, 𝒦.mpr                (by omega), by omega⟩
      · intro i _; rfl
    rw [hfin] at h1
    exact h1
  have htele_has : HasSum
      (fun j : ℕ => 1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) - 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2))
      (1 / ((K : ℝ) + 1 / 2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ j ∈ 𝒞            N,
          (1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) - 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2)) =
          1 / ((K : ℝ) + 1 / 2) - 1 / (((N + K : ℕ) : ℝ) + 1 / 2) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [𝒿                    , ih]
          push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (((N + K : ℕ) : ℝ) + 1 / 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)).atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ) / ((K : ℝ) + 1 / 2))).sub h0
    · intro j
      have h1 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      have h2 : 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ≤ 1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) :=
        one_div_le_one_div_of_le h1 (by linarith)
      linarith
  have hdiff_has := htele_has.sub htail_has
  have hmaj_has : HasSum
      (fun j : ℕ => (1 / 4 : ℝ) * (1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) ^ 3 -
        1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ^ 3))
      ((1 / 4 : ℝ) * (1 / ((K : ℝ) + 1 / 2) ^ 3)) := by
    have h0 : HasSum
        (fun j : ℕ => 1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) ^ 3 -
          1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ^ 3)
        (1 / ((K : ℝ) + 1 / 2) ^ 3) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ j ∈ 𝒞            N,
            (1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) ^ 3 - 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ^ 3) =
            1 / ((K : ℝ) + 1 / 2) ^ 3 - 1 / (((N + K : ℕ) : ℝ) + 1 / 2) ^ 3 := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [𝒿                    , ih]
            push_cast; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / (((N + K : ℕ) : ℝ) + 1 / 2) ^ 3) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)).atTop_add tendsto_const_nhds))
        have hsub := (tendsto_const_nhds (x := (1 : ℝ) / ((K : ℝ) + 1 / 2) ^ 3)).sub hlim
        simpa only [sub_zero] using hsub
      · intro j
        have h1 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
        have h2 : 1 / (((j + K + 1 : ℕ) : ℝ) + 1 / 2) ^ 3 ≤ 1 / (((j + K + 1 : ℕ) : ℝ) - 1 / 2) ^ 3 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le (by linarith) 3)
        linarith
    exact h0.mul_left (1 / 4)
  have hsum_nonneg : 0 ≤ 1 / ((K : ℝ) + 1 / 2) -
      ((riemannZeta 2).re - ∑ k ∈ 𝒢          1 K, (1 : ℝ) / (k : ℝ) ^ 2) := by
    rw [← hdiff_has.tsum_eq]
    exact tsum_nonneg fun j => (inv_sq_tele_bound (by norm_cast; omega)).1
  have hsum_le : 1 / ((K : ℝ) + 1 / 2) -
      ((riemannZeta 2).re - ∑ k ∈ 𝒢          1 K, (1 : ℝ) / (k : ℝ) ^ 2) ≤
      (1 / 4 : ℝ) * (1 / ((K : ℝ) + 1 / 2) ^ 3) := by
    rw [← hdiff_has.tsum_eq, ← hmaj_has.tsum_eq]
    exact Summable.tsum_le_tsum (fun j => (inv_sq_tele_bound (by norm_cast; omega)).2)
      hdiff_has.summable hmaj_has.summable
  have hhalf_diff : 1 / ((K : ℝ) + 1 / 2) - (1 / (K : ℝ) - 1 / (2 * (K : ℝ) ^ 2)) =
      1 / (4 * (K : ℝ) ^ 2 * ((K : ℝ) + 1 / 2)) := by
    have h1 : (K : ℝ) + 1 / 2 ≠ 0 := by linarith
    field_simp [hK_pos.ne', h1]; ring
  have hrem1 : (1 / 4 : ℝ) * (1 / ((K : ℝ) + 1 / 2) ^ 3) ≤ 1 / (4 * (K : ℝ) ^ 3) := by
    have h1 : (K : ℝ) ^ 3 ≤ ((K : ℝ) + 1 / 2) ^ 3 := pow_le_pow_left₀ hK_pos.le (by linarith) 3
    have h2 : 1 / ((K : ℝ) + 1 / 2) ^ 3 ≤ 1 / (K : ℝ) ^ 3 :=
      one_div_le_one_div_of_le (by positivity) h1
    have h3 : (1 / 4 : ℝ) * (1 / (K : ℝ) ^ 3) = 1 / (4 * (K : ℝ) ^ 3) := by ring
    linarith
  have hrem2 : 1 / (4 * (K : ℝ) ^ 2 * ((K : ℝ) + 1 / 2)) ≤ 1 / (4 * (K : ℝ) ^ 3) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (K : ℝ)]
  have hrem2_nn : 0 ≤ 1 / (4 * (K : ℝ) ^ 2 * ((K : ℝ) + 1 / 2)) := by positivity
  have h4le2 : 1 / (4 * (K : ℝ) ^ 3) ≤ 1 / (K : ℝ) ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hK_pos 3])
  have h2eq : 2 / (K : ℝ) ^ 3 = 2 * (1 / (K : ℝ) ^ 3) := by ring
  rw [abs_le]
  constructor <;> linarith

private noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-s) -
    (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)

private lemma norm_emTerm_le (n : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    ‖emTerm n s‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  let x : ℝ := ((n + 1 : ℕ) : ℝ)
  have hx : 0 < x := by positivity
  have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  let F : ℝ → ℂ := fun t => -((t : ℂ) ^ (1 - s)) / (s - 1)
  have hF_deriv : ∀ t ∈ 𝔁        x (x + 1), HasDerivAt F ((t : ℂ) ^ (-s)) t := by
    intro t ht
    rw [𝔐              (by linarith : x ≤ x + 1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s))
        ((1 - s) * (t : ℂ) ^ ((1 - s) - 1)) t := by
      have h := ((hasDerivAt_id (t : ℂ)).cpow_const (c := 1 - s)
        (𝔞.mpr                            ht0)).comp_ofReal
      simpa using h
    have h2 : HasDerivAt F (-((1 - s) * (t : ℂ) ^ ((1 - s) - 1)) / (s - 1)) t :=
      h1.neg.div_const (s - 1)
    have hsimp : -((1 - s) * (t : ℂ) ^ ((1 - s) - 1)) / (s - 1) = (t : ℂ) ^ (-s) := by
      have hexp : (1 - s) - 1 = -s := by ring
      have hneg : -(1 - s) = s - 1 := by ring
      rw [hexp, ← neg_mul, hneg, mul_div_cancel_left₀ _ hs_ne]
    rwa [hsimp] at h2
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (𝔁        x (x + 1)) := by
    intro t ht
    rw [𝔐              (by linarith : x ≤ x + 1)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    exact (𝕱                                      t (-s) (Or.inr ht0.ne')).continuousWithinAt
  have hint_ftc : ∫ t in x..(x + 1), (t : ℂ) ^ (-s) = F (x + 1) - F x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable
  have hF_diff : F (x + 1) - F x =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
    have hx1 : (x : ℂ) = ((n + 1 : ℕ) : ℂ) := by simp [x]
    have hx2 : ((x + 1 : ℝ) : ℂ) = ((n + 2 : ℕ) : ℂ) := by dsimp [x]; push_cast; ring
    simp only [F, hx1, hx2]; ring
  have hint_const : ∫ _t in x..(x + 1), ((n + 1 : ℕ) : ℂ) ^ (-s) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [intervalIntegral.integral_const]; simp
  have hem_eq : emTerm n s =
      ∫ t in x..(x + 1), (((n + 1 : ℕ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable,
      hint_const, hint_ftc, hF_diff, emTerm]
  rw [hem_eq]
  have hbound_pt : ∀ t ∈ Set.uIoc x (x + 1),
      ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro t ht
    rw [𝔤              (by linarith : x ≤ x + 1)] at ht
    let g : ℝ → ℂ := fun u => (u : ℂ) ^ (-s)
    have hg_deriv : ∀ u ∈ Set.Icc x (x + 1),
        HasDerivWithinAt g ((-s) * (u : ℂ) ^ (-s - 1)) (Set.Icc x (x + 1)) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
        (𝔞.mpr                            hu0)).comp_ofReal
      have h' : HasDerivAt g ((-s) * (u : ℂ) ^ (-s - 1)) u := by simpa [g] using h
      exact h'.hasDerivWithinAt
    have hg_bound : ∀ u ∈ Set.Icc x (x + 1),
        ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
      rw [norm_mul, norm_neg, 𝕦                                   hu0]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left
        (𝖓                           hx hu.1 (by linarith)) (norm_nonneg _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (convex_Icc x (x + 1)) (Set.left_mem_Icc.mpr (by linarith)) ⟨ht.1.le, ht.2⟩
    rw [norm_sub_rev] at hmvt
    have hnorm_le : ‖t - x‖ ≤ 1 := by
      rw [𝔒                   (by linarith [ht.1])]; linarith [ht.2]
    have hx1 : (x : ℂ) = ((n + 1 : ℕ) : ℂ) := by simp [x]
    calc ‖((n + 1 : ℕ) : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖
        = ‖g x - g t‖ := by simp [g, hx1]
      _ ≤ (‖s‖ * x ^ (-s.re - 1)) * ‖t - x‖ := hmvt
      _ ≤ (‖s‖ * x ^ (-s.re - 1)) * 1 := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = ‖s‖ * x ^ (-s.re - 1) := mul_one _
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
  simpa [x] using hint_le

private lemma zeta_half_re_eq_tsum :
    (riemannZeta (1 / 2)).re =
      -2 + ∑' n : ℕ, (1 / 𝒜         ((n + 1 : ℕ) : ℝ) -
        2 * (𝒜         ((n + 2 : ℕ) : ℝ) - 𝒜         ((n + 1 : ℕ) : ℝ))) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const 𝔃                    ).inter isOpen_ne
  let E : ℂ → ℂ := fun w => 1 / (w - 1) + ∑' n : ℕ, emTerm n w
  have hE_diff : DifferentiableOn ℂ E U := by
    intro w0 hw0
    have hw0_re : 0 < w0.re := hw0.1
    have hw0_ne1 : w0 ≠ 1 := hw0.2
    let r : ℝ := min (w0.re / 2) (‖w0 - 1‖ / 2)
    have hr : 0 < r := lt_min (half_pos hw0_re) (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw0_ne1)))
    let B := ball w0 r
    have hB_open : IsOpen B := isOpen_ball
    let u : ℕ → ℝ := fun n => (‖w0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(w0.re / 2 + 1))
    have hu : Summable u :=
      (summable_nat_succ_rpow_neg (by linarith : 1 < w0.re / 2 + 1)).mul_left _
    have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (emTerm n) B := by
      intro n w hw
      have hdist : ‖w - w0‖ < r := by simpa [B, dist_eq_norm] using hw
      have hw_ne1 : w - 1 ≠ 0 := by
        intro h
        have h1 : w = 1 := sub_eq_zero.mp h
        subst h1
        have : ‖w0 - 1‖ ≤ r := by rw [norm_sub_rev]; exact hdist.le
        have : r ≤ ‖w0 - 1‖ / 2 := min_le_right _ _
        linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hw0_ne1)]
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-z)) w :=
        (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simp; positivity))
      have hd2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - z)) w :=
        (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
          (Or.inl (by simp; positivity))
      have hd3 : DifferentiableAt ℂ (fun z : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - z)) w :=
        (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
          (Or.inl (by simp; positivity))
      exact (hd1.sub ((hd2.sub hd3).div (differentiableAt_id.sub (differentiableAt_const _))
        hw_ne1)).differentiableWithinAt
    have hterm_le : ∀ (n : ℕ) (w : ℂ), w ∈ B → ‖emTerm n w‖ ≤ u n := by
      intro n w hw
      have hdist : ‖w - w0‖ < r := by simpa [B, dist_eq_norm] using hw
      have hr1 : r ≤ w0.re / 2 := min_le_left _ _
      have hr2 : r ≤ ‖w0 - 1‖ / 2 := min_le_right _ _
      have hw_re : w0.re / 2 ≤ w.re := by
        have h1 := (abs_le.mp (𝕶                      (w - w0))).1
        simp only [sub_re] at h1; linarith
      have hw_ne1 : w ≠ 1 := by
        intro h; subst h; rw [norm_sub_rev] at hdist
        linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hw0_ne1)]
      have hw_norm : ‖w‖ ≤ ‖w0‖ + r := by
        have := norm_sub_norm_le w w0; linarith
      calc ‖emTerm n w‖ ≤ ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) :=
            norm_emTerm_le n (by linarith) hw_ne1
        _ ≤ (‖w0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(w0.re / 2 + 1)) :=
            mul_le_mul hw_norm
              (𝒳                                (by norm_cast; omega) (by linarith))
              (by positivity) (by positivity)
    have hsum_diff : DifferentiableAt ℂ (fun w => ∑' n : ℕ, emTerm n w) w0 :=
      (differentiableOn_tsum_of_summable_norm hu hterm_diff hB_open hterm_le).differentiableAt
        (hB_open.mem_nhds (mem_ball_self hr))
    have h1_diff : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) w0 :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
        (sub_ne_zero.mpr hw0_ne1)
    exact (h1_diff.add hsum_diff).differentiableWithinAt
  have hZ_diff : DifferentiableOn ℂ riemannZeta U :=
    fun w hw => (differentiableAt_riemannZeta hw.2).differentiableWithinAt
  have hEq_gt1 : ∀ w : ℂ, 1 < w.re → riemannZeta w = E w := by
    intro w hw
    have hw_ne0 : w ≠ 0 := by intro h; subst h; simp at hw; linarith
    have hw_ne1 : w ≠ 1 := by intro h; subst h; simp at hw
    have hZ_has : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) (riemannZeta w) := by
      have hsum : Summable (fun m : ℕ => 1 / (m : ℂ) ^ w) := by
        have h1 := LSeriesSummable_one_iff.mpr hw
        refine h1.congr fun n => ?_
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term, hw_ne0]
        · simp [LSeries.term_of_ne_zero hn]
      have hhas : HasSum (fun m : ℕ => 1 / (m : ℂ) ^ w) (riemannZeta w) := by
        rw [zeta_eq_tsum_one_div_nat_cpow hw]; exact hsum.hasSum
      have hshift := (hasSum_nat_add_iff' 1).mpr hhas
      simp only [𝔊                   , 𝕛            , 𝔴                 hw_ne0, div_zero,
        sub_zero] at hshift
      refine hshift.congr_fun fun n => ?_
      simp [cpow_neg, one_div]
    have htele_has : HasSum
        (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ (1 - w) - ((n + 2 : ℕ) : ℂ) ^ (1 - w)) / (w - 1))
        (1 / (w - 1)) := by
      have htele_sum : Summable (fun n : ℕ =>
          (((n + 1 : ℕ) : ℂ) ^ (1 - w) - ((n + 2 : ℕ) : ℂ) ^ (1 - w)) / (w - 1)) := by
        have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) := hZ_has.summable
        have h2 : Summable (fun n : ℕ => emTerm n w) :=
          Summable.of_norm_bounded (g := fun n : ℕ => ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1))
            ((summable_nat_succ_rpow_neg (by linarith : 1 < w.re + 1)).mul_left _ |>.congr fun n => by
              congr 2; ring)
            (fun n => norm_emTerm_le n (by linarith) hw_ne1)
        refine (h1.sub h2).congr fun n => ?_
        simp [emTerm]
      rw [htele_sum.hasSum_iff_tendsto_nat]
      have hpart : ∀ M : ℕ, ∑ n ∈ 𝒞            M,
          (((n + 1 : ℕ) : ℂ) ^ (1 - w) - ((n + 2 : ℕ) : ℂ) ^ (1 - w)) / (w - 1) =
          (1 - ((M + 1 : ℕ) : ℂ) ^ (1 - w)) / (w - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih => rw [𝒿                    , ih]; ring
      simp_rw [hpart]
      have hpow0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - w)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 := tendsto_rpow_neg_atTop (show 0 < w.re - 1 by linarith)
        refine (h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun M => ?_
        simp only [𝕡                  , 𝕤                                (Nat.succ_pos M)]
        congr 1; simp
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow0).div_const (w - 1)
    have hdiff := hZ_has.sub htele_has
    have hEq : ∑' n : ℕ, emTerm n w = riemannZeta w - 1 / (w - 1) := hdiff.tsum_eq
    simp only [E, hEq]; ring
  let V : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im}
  have hV_sub : V ⊆ U := fun w hw => ⟨hw.1, by intro h; subst h; simp [V] at hw⟩
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const 𝔃                    ).inter
      (isOpen_lt continuous_const 𝕰                    )
  have hV_conn : IsPreconnected V :=
    ((convex_halfSpace_re_gt (0 : ℝ)).inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
  have h_ev : riemannZeta =ᶠ[𝓝 ((2 : ℂ) + I)] E := by
    have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const 𝔃                    
    filter_upwards [hopen1.mem_nhds (show (1 : ℝ) < ((2 : ℂ) + I).re by norm_num)] with w hw
    exact hEq_gt1 w hw
  have hEqOn := ((hZ_diff.mono hV_sub).analyticOnNhd hV_open).eqOn_of_preconnected_of_eventuallyEq
    ((hE_diff.mono hV_sub).analyticOnNhd hV_open) hV_conn ⟨by norm_num, by norm_num⟩ h_ev
  have hseq : Tendsto (fun k : ℕ => (1 / 2 : ℂ) + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)
      atTop (𝓝 (1 / 2 : ℂ)) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h0c : Tendsto (fun k : ℕ => ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [𝓔                ] using (𝕯.tendsto                         0).comp h0
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ))).add (h0c.mul tendsto_const_nhds)
  have hhalf_U : (1 / 2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hZ_cont : ContinuousAt riemannZeta (1 / 2) :=
    (hZ_diff.differentiableAt (hU_open.mem_nhds hhalf_U)).continuousAt
  have hE_cont : ContinuousAt E (1 / 2) :=
    (hE_diff.differentiableAt (hU_open.mem_nhds hhalf_U)).continuousAt
  have hhalf_eq : riemannZeta (1 / 2) = E (1 / 2) := by
    apply tendsto_nhds_unique (hZ_cont.tendsto.comp hseq)
    refine (hE_cont.tendsto.comp hseq).congr fun k => ?_
    have hk_V : (1 / 2 : ℂ) + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I ∈ V := by
      refine ⟨by norm_num, ?_⟩
      simp only [add_im, div_ofNat_im, one_im, zero_div, mul_im, ofReal_re, I_im, mul_one,
        ofReal_im, I_re, mul_zero, add_zero, zero_add]
      positivity
    exact (hEqOn hk_V).symm
  rw [hhalf_eq]
  have hsum_half : Summable (fun n : ℕ => emTerm n (1 / 2)) :=
    Summable.of_norm_bounded (g := fun n : ℕ => ‖(1 / 2 : ℂ)‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
      ((summable_nat_succ_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _)
      (fun n => by
        have h := norm_emTerm_le n (s := 1 / 2) (by norm_num) (by norm_num)
        have hre : -((1 / 2 : ℂ).re) - 1 = -(3 / 2 : ℝ) := by norm_num
        rwa [hre] at h)
  have hre_tsum := (𝕒.hasSum             hsum_half.hasSum).tsum_eq
  simp only [𝔭                  ] at hre_tsum
  dsimp [E]
  rw [← hre_tsum]
  have h1 : (1 / ((1 / 2 : ℂ) - 1)).re = -2 := by
    rw [show (1 : ℂ) / ((1 / 2 : ℂ) - 1) = (-2 : ℂ) by norm_num]
    norm_num
  rw [h1]
  congr 1; congr 1; ext n
  simp only [emTerm]
  have hcast1 : ((n + 1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((1 / 𝒜         ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← 𝔀                     , ← 𝔎                   (by positivity)]
    congr 1
    rw [𝒻                , one_div, 𝒶             (by positivity), one_div]
  have hcast2 : ((n + 1 : ℕ) : ℂ) ^ (1 - (1 / 2 : ℂ)) = ((𝒜         ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (1 - (1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← 𝔀                     , ← 𝔎                   (by positivity)]
    congr 1; rw [𝒻                ]
  have hcast3 : ((n + 2 : ℕ) : ℂ) ^ (1 - (1 / 2 : ℂ)) = ((𝒜         ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (1 - (1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← 𝔀                     , ← 𝔎                   (by positivity)]
    congr 1; rw [𝒻                ]
  rw [hcast1, hcast2, hcast3]
  rw [show (((𝒜         ((n + 1 : ℕ) : ℝ) : ℂ) - (𝒜         ((n + 2 : ℕ) : ℝ) : ℂ)) / ((1 / 2 : ℂ) - 1)) =
      ((2 * (𝒜         ((n + 2 : ℕ) : ℝ) - 𝒜         ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) by
    push_cast; ring]
  rw [← 𝕢                 , 𝓢                ]

private lemma mid_sqrt_gap_le {m : ℝ} (hm : 2 ≤ m) :
    |1 / 𝒜         m - 2 * (𝒜         (m + 1 / 2) - 𝒜         (m - 1 / 2))| ≤
      2 * (1 / (m - 1 / 2) ^ (3 / 2 : ℝ) - 1 / (m + 1 / 2) ^ (3 / 2 : ℝ)) := by
  have hsq_pos : 0 < 𝒜         m := 𝓋.mpr             (by linarith)
  have hsqp_pos : 0 < 𝒜         (m + 1 / 2) := 𝓋.mpr             (by linarith)
  have hsqm_pos : 0 < 𝒜         (m - 1 / 2) := 𝓋.mpr             (by linarith)
  have hdiff : 𝒜         (m + 1 / 2) - 𝒜         (m - 1 / 2) =
      1 / (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)) := by
    rw [eq_div_iff (by linarith)]
    have : (𝒜         (m + 1 / 2) - 𝒜         (m - 1 / 2)) *
        (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)) =
        (𝒜         (m + 1 / 2)) ^ 2 - (𝒜         (m - 1 / 2)) ^ 2 := by ring
    rw [this, 𝒾            (by linarith), 𝒾            (by linarith)]; ring
  have hsum_le : 𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2) ≤ 2 * 𝒜         m := by
    have hsq : (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)) ^ 2 ≤ (2 * 𝒜         m) ^ 2 := by
      rw [add_sq, mul_pow, 𝒾            (by linarith), 𝒾            (by linarith),
        𝒾            (by linarith)]
      have hprod : 𝒜         (m + 1 / 2) * 𝒜         (m - 1 / 2) ≤ m := by
        rw [← 𝓆             (by linarith)]
        calc 𝒜         ((m + 1 / 2) * (m - 1 / 2)) ≤ 𝒜         (m ^ 2) :=
              𝒹                 (by nlinarith)
          _ = m := 𝓌            (by linarith)
      linarith
    nlinarith
  have hgap : 2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)) ≤
      1 / (4 * m * 𝒜         m) := by
    have h1 : (2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) *
        (2 * 𝒜         m + (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) =
        2 * (m - 𝒜         (m ^ 2 - 1 / 4)) := by
      have hmul : 𝒜         (m + 1 / 2) * 𝒜         (m - 1 / 2) = 𝒜         (m ^ 2 - 1 / 4) := by
        rw [← 𝓆             (by linarith)]; congr 1; ring
      have hexp : (2 * 𝒜         m) ^ 2 - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)) ^ 2 =
          2 * (m - 𝒜         (m ^ 2 - 1 / 4)) := by
        rw [mul_pow, add_sq, 𝒾            (by linarith), 𝒾            (by linarith),
          𝒾            (by linarith), mul_assoc, hmul]; ring
      linarith [hexp]
    have h2 : m - 𝒜         (m ^ 2 - 1 / 4) = (1 / 4) / (m + 𝒜         (m ^ 2 - 1 / 4)) := by
      rw [eq_div_iff (by positivity)]
      have h3 : (m - 𝒜         (m ^ 2 - 1 / 4)) * (m + 𝒜         (m ^ 2 - 1 / 4)) =
          m ^ 2 - (𝒜         (m ^ 2 - 1 / 4)) ^ 2 := by ring
      rw [h3, 𝒾            (by nlinarith)]; ring
    have hden1 : 2 * 𝒜         m ≤ 2 * 𝒜         m + (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)) := by
      linarith
    have hden2 : m ≤ m + 𝒜         (m ^ 2 - 1 / 4) := by linarith [𝓉                (m ^ 2 - 1 / 4)]
    have hstep : 2 * (m - 𝒜         (m ^ 2 - 1 / 4)) ≤ 1 / (2 * m) := by
      rw [h2]
      have : (1 / 4 : ℝ) / (m + 𝒜         (m ^ 2 - 1 / 4)) ≤ (1 / 4) / m :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hden2
      have h4 : 2 * ((1 / 4 : ℝ) / m) = 1 / (2 * m) := by ring
      linarith
    have hstep2 : (2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) *
        (2 * 𝒜         m) ≤ 1 / (2 * m) := by
      have : 0 ≤ 2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)) := by linarith
      have := mul_le_mul_of_nonneg_left hden1 this
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hmul_m : (2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) *
        (4 * m * 𝒜         m) =
        2 * m * ((2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) * (2 * 𝒜         m)) := by
      ring
    rw [hmul_m]
    have hmul2 := mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ 2 * m by linarith)
    have hcancel : 2 * m * (1 / (2 * m)) = 1 := by field_simp [(show m ≠ 0 by linarith)]
    linarith
  have hval_nonpos : 1 / 𝒜         m - 2 * (𝒜         (m + 1 / 2) - 𝒜         (m - 1 / 2)) ≤ 0 := by
    rw [hdiff]
    have h1 : 1 / 𝒜         m = 2 / (2 * 𝒜         m) := by field_simp [hsq_pos.ne']
    rw [h1, mul_one_div]
    have h2 : 2 / (2 * 𝒜         m) ≤ 2 / (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hsum_le
    linarith
  rw [abs_of_nonpos hval_nonpos, neg_sub, hdiff]
  have h2 : 2 * (1 / (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) - 1 / 𝒜         m =
      (2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) /
        (𝒜         m * (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) := by
    field_simp [hsq_pos.ne', (show 𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2) ≠ 0 by linarith)]
  rw [h2]
  have hden_ge : 𝒜         m ≤ 𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2) := by
    have : 𝒜         m ≤ 𝒜         (m + 1 / 2) := 𝒹                 (by linarith)
    linarith
  have hbound1 : (2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) /
      (𝒜         m * (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) ≤
      1 / (4 * m ^ 2 * 𝒜         m) := by
    calc (2 * 𝒜         m - (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2))) /
          (𝒜         m * (𝒜         (m + 1 / 2) + 𝒜         (m - 1 / 2)))
        ≤ (1 / (4 * m * 𝒜         m)) / (𝒜         m * 𝒜         m) :=
          div_le_div₀ (by positivity) hgap (by positivity)
            (mul_le_mul_of_nonneg_left hden_ge hsq_pos.le)
      _ = 1 / (4 * m ^ 2 * 𝒜         m) := by
          rw [𝔙                  (by linarith), div_div]; ring
  have hmvt : 1 / (8 * m ^ 2 * 𝒜         m) ≤
      1 / (m - 1 / 2) ^ (3 / 2 : ℝ) - 1 / (m + 1 / 2) ^ (3 / 2 : ℝ) := by
    let f : ℝ → ℝ := fun t => -(t ^ (-(3 / 2 : ℝ)))
    have hf_diff : ∀ t ∈ Icc (m - 1 / 2) (m + 1 / 2),
        HasDerivAt f ((3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) t := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h : HasDerivAt f (-(-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1))) t :=
        (𝓽                          (p := -(3 / 2 : ℝ)) (Or.inl ht0.ne')).neg
      have hsimp : -(-(3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ) - 1)) = (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
      rwa [hsimp] at h
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f
      (fun t => (3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) (by linarith)
      (fun t ht => (hf_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => hf_diff t ⟨ht.1.le, ht.2.le⟩)
    have hc_le : c ≤ 2 * m := by linarith [hc.2]
    have hc0 : 0 < c := by linarith [hc.1]
    have hdiff_eq : 1 / (m - 1 / 2) ^ (3 / 2 : ℝ) - 1 / (m + 1 / 2) ^ (3 / 2 : ℝ) =
        (3 / 2 : ℝ) * c ^ (-(5 / 2 : ℝ)) := by
      have h1 : (m + 1 / 2) - (m - 1 / 2) = 1 := by ring
      rw [h1, div_one] at hceq
      dsimp [f] at hceq
      rw [𝒶             (show 0 ≤ m + 1 / 2 by linarith),
        𝒶             (show 0 ≤ m - 1 / 2 by linarith)] at hceq
      have ha : 1 / (m - 1 / 2) ^ (3 / 2 : ℝ) = ((m - 1 / 2) ^ (3 / 2 : ℝ))⁻¹ := one_div _
      have hb : 1 / (m + 1 / 2) ^ (3 / 2 : ℝ) = ((m + 1 / 2) ^ (3 / 2 : ℝ))⁻¹ := one_div _
      rw [ha, hb]
      linarith
    rw [hdiff_eq, 𝒶             hc0.le]
    have hpow_le : c ^ (5 / 2 : ℝ) ≤ (2 * m) ^ (5 / 2 : ℝ) :=
      𝒴                 hc0.le hc_le (by norm_num)
    have h2m : (2 * m) ^ (5 / 2 : ℝ) = 4 * 𝒜         2 * (m ^ 2 * 𝒜         m) := by
      rw [𝓇             (by norm_num) (by linarith)]
      have ha : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * 𝒜         2 := by
        rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, 𝒷             (by norm_num),
          ← 𝒻                ]
        norm_num
      have hb : m ^ (5 / 2 : ℝ) = m ^ 2 * 𝒜         m := by
        rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, 𝒷             (by linarith),
          ← 𝒻                ]
        norm_cast
      rw [ha, hb]
    have hsq2 : 𝒜         2 ≤ 2 := by rw [𝓥                 (by norm_num)]; norm_num
    have hle_final : c ^ (5 / 2 : ℝ) ≤ 8 * (m ^ 2 * 𝒜         m) := by
      rw [h2m] at hpow_le
      nlinarith [mul_pos (sq_pos_of_pos (show 0 < m by linarith)) hsq_pos]
    have hinv : (8 * (m ^ 2 * 𝒜         m))⁻¹ ≤ (c ^ (5 / 2 : ℝ))⁻¹ :=
      inv_anti₀ (𝓃                    hc0 _) hle_final
    have h1eq : 1 / (8 * m ^ 2 * 𝒜         m) = (8 * (m ^ 2 * 𝒜         m))⁻¹ := by
      rw [one_div]; ring_nf
    rw [h1eq]
    nlinarith [inv_pos.mpr (𝓃                    hc0 (5 / 2 : ℝ))]
  have h2eq : 2 * (1 / (8 * m ^ 2 * 𝒜         m)) = 1 / (4 * m ^ 2 * 𝒜         m) := by ring
  linarith

private lemma corr_sqrt_hasSum (M : ℕ) (hM : 1 ≤ M) :
    HasSum
      (fun j : ℕ =>
        2 * (𝒜         (((j + M + 1 : ℕ) : ℝ) + 1) - 𝒜         (((j + M + 1 : ℕ) : ℝ) + 1 / 2)) -
        2 * (𝒜         ((j + M + 1 : ℕ) : ℝ) - 𝒜         (((j + M + 1 : ℕ) : ℝ) - 1 / 2)))
      (-(2 * (𝒜         ((M + 1 : ℕ) : ℝ) - 𝒜         ((M : ℝ) + 1 / 2)))) := by
  let corr : ℕ → ℝ := fun j =>
    2 * (𝒜         (((j + M + 1 : ℕ) : ℝ) + 1) - 𝒜         (((j + M + 1 : ℕ) : ℝ) + 1 / 2)) -
    2 * (𝒜         ((j + M + 1 : ℕ) : ℝ) - 𝒜         (((j + M + 1 : ℕ) : ℝ) - 1 / 2))
  have hneg_has : HasSum (fun j => -corr j)
      (2 * (𝒜         ((M + 1 : ℕ) : ℝ) - 𝒜         ((M : ℝ) + 1 / 2))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hp : ∀ N : ℕ, ∑ j ∈ 𝒞            N, (-corr j) =
          2 * (𝒜         ((M + 1 : ℕ) : ℝ) - 𝒜         ((M : ℝ) + 1 / 2)) -
          2 * (𝒜         ((N + M + 1 : ℕ) : ℝ) - 𝒜         (((N + M : ℕ) : ℝ) + 1 / 2)) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [𝒿                    , ih]
          dsimp [corr]; push_cast; ring
      simp_rw [hp]
      have hlim : Tendsto (fun N : ℕ =>
          2 * (𝒜         ((N + M + 1 : ℕ) : ℝ) - 𝒜         (((N + M : ℕ) : ℝ) + 1 / 2)))
          atTop (𝓝 0) := by
        refine squeeze_zero (g := fun N : ℕ => 1 / 𝒜         (((N + M : ℕ) : ℝ) + 1 / 2)) (fun N => by
          have : 𝒜         (((N + M : ℕ) : ℝ) + 1 / 2) ≤ 𝒜         ((N + M + 1 : ℕ) : ℝ) :=
            𝒹                 (by push_cast; linarith)
          linarith) (fun N => ?_) ?_
        · let x : ℝ := ((N + M : ℕ) : ℝ) + 1 / 2
          have hx : 0 < x := by dsimp [x]; positivity
          have hx1 : ((N + M + 1 : ℕ) : ℝ) = x + 1 / 2 := by dsimp [x]; push_cast; ring
          rw [hx1]
          have hdiff : 𝒜         (x + 1 / 2) - 𝒜         x =
              (1 / 2) / (𝒜         (x + 1 / 2) + 𝒜         x) := by
            rw [eq_div_iff (by positivity)]
            have : (𝒜         (x + 1 / 2) - 𝒜         x) * (𝒜         (x + 1 / 2) + 𝒜         x) =
                (𝒜         (x + 1 / 2)) ^ 2 - (𝒜         x) ^ 2 := by ring
            rw [this, 𝒾            (by linarith), 𝒾            (by linarith)]; ring
          rw [hdiff]
          have hle : (1 / 2 : ℝ) / (𝒜         (x + 1 / 2) + 𝒜         x) ≤ 1 / (2 * 𝒜         x) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [𝓉                (x + 1 / 2)]
          have h2 : 2 * (1 / (2 * 𝒜         x)) = 1 / 𝒜         x := by
            field_simp [(𝓋.mpr             hx).ne']
          linarith
        · exact tendsto_const_nhds.div_atTop
            (𝖇.comp                      
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)).atTop_add tendsto_const_nhds))
      simpa using (tendsto_const_nhds (x := 2 * (𝒜         ((M + 1 : ℕ) : ℝ) -
        𝒜         ((M : ℝ) + 1 / 2)))).sub hlim
    · intro j
      dsimp [corr]
      let x : ℝ := ((j + M + 1 : ℕ) : ℝ)
      have hx : 1 ≤ x := by dsimp [x]; norm_cast; omega
      have hd1 : 𝒜         x - 𝒜         (x - 1 / 2) =
          (1 / 2) / (𝒜         x + 𝒜         (x - 1 / 2)) := by
        rw [eq_div_iff (by positivity)]
        have : (𝒜         x - 𝒜         (x - 1 / 2)) * (𝒜         x + 𝒜         (x - 1 / 2)) =
            (𝒜         x) ^ 2 - (𝒜         (x - 1 / 2)) ^ 2 := by ring
        rw [this, 𝒾            (by linarith), 𝒾            (by linarith)]; ring
      have hd2 : 𝒜         (x + 1) - 𝒜         (x + 1 / 2) =
          (1 / 2) / (𝒜         (x + 1) + 𝒜         (x + 1 / 2)) := by
        rw [eq_div_iff (by positivity)]
        have : (𝒜         (x + 1) - 𝒜         (x + 1 / 2)) * (𝒜         (x + 1) + 𝒜         (x + 1 / 2)) =
            (𝒜         (x + 1)) ^ 2 - (𝒜         (x + 1 / 2)) ^ 2 := by ring
        rw [this, 𝒾            (by linarith), 𝒾            (by linarith)]; ring
      have hle : 𝒜         (x + 1) - 𝒜         (x + 1 / 2) ≤ 𝒜         x - 𝒜         (x - 1 / 2) := by
        rw [hd1, hd2]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have h1 : 𝒜         x ≤ 𝒜         (x + 1) := 𝒹                 (by linarith)
        have h2 : 𝒜         (x - 1 / 2) ≤ 𝒜         (x + 1 / 2) := 𝒹                 (by linarith)
        linarith
      linarith
  simpa [corr] using hneg_has.neg

private lemma sum_sqrt_tele (N : ℕ) :
    ∑ i ∈ 𝒞            N, 2 * (𝒜         ((i + 2 : ℕ) : ℝ) - 𝒜         ((i + 1 : ℕ) : ℝ)) =
      2 * 𝒜         ((N + 1 : ℕ) : ℝ) - 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [𝒿                    , ih]
    ring

private lemma sum_inv_sqrt_approx (M : ℕ) (hM : 1 ≤ M) :
    |(∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
      ((riemannZeta (1 / 2)).re + 2 * 𝒜         ((M : ℝ) + 1 / 2))| ≤ 2 / (M : ℝ) ^ (3 / 2 : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let term : ℕ → ℝ := fun n =>
    1 / 𝒜         ((n + 1 : ℕ) : ℝ) -
      2 * (𝒜         ((n + 2 : ℕ) : ℝ) - 𝒜         ((n + 1 : ℕ) : ℝ))
  have hterm_sum : Summable term := by
    have hle : ∀ n : ℕ, ‖term n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro n
      set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx_def
      have hx : 1 ≤ x := by rw [hx_def]; norm_cast; omega
      have hsq1 : 0 < 𝒜         x := 𝓋.mpr             (by linarith)
      have hsq2 : 0 < 𝒜         (x + 1) := 𝓋.mpr             (by linarith)
      have hdiff : 𝒜         (x + 1) - 𝒜         x = 1 / (𝒜         (x + 1) + 𝒜         x) := by
        rw [eq_div_iff (by linarith)]
        have : (𝒜         (x + 1) - 𝒜         x) * (𝒜         (x + 1) + 𝒜         x) =
            (𝒜         (x + 1)) ^ 2 - (𝒜         x) ^ 2 := by ring
        rw [this, 𝒾            (by linarith), 𝒾            (by linarith)]; ring
      have hterm_eq : term n =
          (𝒜         (x + 1) - 𝒜         x) / (𝒜         x * (𝒜         (x + 1) + 𝒜         x)) := by
        have h2 : ((n + 2 : ℕ) : ℝ) = x + 1 := by rw [hx_def]; push_cast; ring
        dsimp only [term]
        rw [← hx_def, h2, hdiff]
        field_simp [hsq1.ne', (show 𝒜         (x + 1) + 𝒜         x ≠ 0 by linarith)]
        have hsqa : (𝒜         (x + 1)) ^ 2 = x + 1 := 𝒾            (by linarith)
        have hsqb : (𝒜         x) ^ 2 = x := 𝒾            (by linarith)
        linarith [show 𝒜         (x + 1) ^ 2 - 𝒜         x ^ 2 = 1 by linarith]
      have hnn : 0 ≤ term n := by
        rw [hterm_eq]
        have : 𝒜         x ≤ 𝒜         (x + 1) := 𝒹                 (by linarith)
        exact div_nonneg (by linarith) (by positivity)
      rw [𝔒                   hnn, hterm_eq, hdiff]
      have hden : 4 * x * 𝒜         x ≤
          (𝒜         (x + 1) + 𝒜         x) * (𝒜         x * (𝒜         (x + 1) + 𝒜         x)) := by
        have hsq_le : 𝒜         x ≤ 𝒜         (x + 1) := 𝒹                 (by linarith)
        have hsum_ge : 2 * 𝒜         x ≤ 𝒜         (x + 1) + 𝒜         x := by linarith
        have hsq_ge : 4 * x ≤ (𝒜         (x + 1) + 𝒜         x) ^ 2 := by
          have : (2 * 𝒜         x) ^ 2 ≤ (𝒜         (x + 1) + 𝒜         x) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum_ge 2
          rw [mul_pow, 𝒾            (by linarith)] at this; linarith
        nlinarith [sq (𝒜         (x + 1) + 𝒜         x)]
      have h1 : 1 / (𝒜         (x + 1) + 𝒜         x) /
          (𝒜         x * (𝒜         (x + 1) + 𝒜         x)) ≤ 1 / (4 * x * 𝒜         x) := by
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) hden
      have h2 : 1 / (4 * x * 𝒜         x) ≤ x ^ (-(3 / 2 : ℝ)) := by
        have hpow : x * 𝒜         x = x ^ (3 / 2 : ℝ) := by
          rw [𝒻                , ← 𝖑                  (by linarith) (by norm_num)]
          norm_num
        rw [𝒶             (by linarith), ← one_div, ← hpow]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact h1.trans h2
    exact Summable.of_norm_bounded (summable_nat_succ_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)) hle
  have hshift := (hasSum_nat_add_iff' M).mpr hterm_sum.hasSum
  have hpart : ∑ i ∈ 𝒞            M, term i =
      (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) - 2 * 𝒜         ((M + 1 : ℕ) : ℝ) + 2 := by
    have h1 : ∑ i ∈ 𝒞            M, 1 / 𝒜         ((i + 1 : ℕ) : ℝ) =
        ∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ) := by
      refine 𝓑              (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [𝒵             ]; rw [𝒦               ] at hi; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [𝒵             ] at hm
        exact ⟨m - 1, 𝒦.mpr                (by omega), by omega⟩
      · intro i _; rfl
    simp only [term, 𝓩                     , h1, sum_sqrt_tele M]
    ring
  rw [hpart] at hshift
  let corr : ℕ → ℝ := fun j =>
    2 * (𝒜         (((j + M + 1 : ℕ) : ℝ) + 1) - 𝒜         (((j + M + 1 : ℕ) : ℝ) + 1 / 2)) -
    2 * (𝒜         ((j + M + 1 : ℕ) : ℝ) - 𝒜         (((j + M + 1 : ℕ) : ℝ) - 1 / 2))
  have hmid_has := hshift.add (corr_sqrt_hasSum M hM)
  have hmid_eq : ∀ j : ℕ, term (j + M) + corr j =
      1 / 𝒜         ((j + M + 1 : ℕ) : ℝ) -
        2 * (𝒜         (((j + M + 1 : ℕ) : ℝ) + 1 / 2) -
          𝒜         (((j + M + 1 : ℕ) : ℝ) - 1 / 2)) := by
    intro j
    dsimp only [term, corr]
    have h1 : ((j + M + 2 : ℕ) : ℝ) = ((j + M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h1]; ring
  have hmid_abs : ∀ j : ℕ, |term (j + M) + corr j| ≤
      2 * (1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
        1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) := by
    intro j
    rw [hmid_eq j]
    exact mid_sqrt_gap_le (by norm_cast; omega)
  have hmaj_has : HasSum
      (fun j : ℕ => 2 * (1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
        1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)))
      (2 * (1 / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))) := by
    have h0 : HasSum
        (fun j : ℕ => 1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
          1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))
        (1 / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hp : ∀ N : ℕ, ∑ j ∈ 𝒞            N,
            (1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
              1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) =
            1 / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) -
              1 / (((N + M : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [𝒿                    , ih]
            push_cast; ring
        simp_rw [hp]
        have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / (((N + M : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)).atTop_add tendsto_const_nhds))
        simpa using (tendsto_const_nhds (x := (1 : ℝ) / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ))).sub hlim
      · intro j
        have h1 : (0 : ℝ) < ((j + M + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
        have h2 : 1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) ≤
            1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) :=
          one_div_le_one_div_of_le (𝓃                    h1 _)
            (𝒴                 h1.le (by linarith) (by norm_num))
        linarith
    exact h0.mul_left 2
  have hsum_norm : Summable (fun j : ℕ => ‖term (j + M) + corr j‖) :=
    hmaj_has.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      simpa only [𝓀               ] using hmid_abs j)
  have htarget_eq : (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
      ((riemannZeta (1 / 2)).re + 2 * 𝒜         ((M : ℝ) + 1 / 2)) =
      -(∑' j : ℕ, (term (j + M) + corr j)) := by
    rw [hmid_has.tsum_eq, zeta_half_re_eq_tsum]
    ring
  rw [htarget_eq, abs_neg, ← 𝓀               ]
  calc ‖∑' j : ℕ, (term (j + M) + corr j)‖
      ≤ ∑' j : ℕ, ‖term (j + M) + corr j‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, 2 * (1 / (((j + M + 1 : ℕ) : ℝ) - 1 / 2) ^ (3 / 2 : ℝ) -
          1 / (((j + M + 1 : ℕ) : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum (fun j => by simpa only [𝓀               ] using hmid_abs j)
          hsum_norm hmaj_has.summable
    _ = 2 * (1 / ((M : ℝ) + 1 / 2) ^ (3 / 2 : ℝ)) := hmaj_has.tsum_eq
    _ ≤ 2 / (M : ℝ) ^ (3 / 2 : ℝ) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (𝓃                    hM_pos _)
          (𝒴                 hM_pos.le (by linarith) (by norm_num))

private lemma main_term_reduction (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (hK_ge : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (K : ℝ))
    (hK_le : (K : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) (hn : 8 ≤ n) :
    let M := n ^ 2 / K ^ 2
    |((OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
        (riemannZeta (1 / 2)).re * (n : ℝ)) +
      ((∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
        (∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ))))| ≤ 100 := by
  intro M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hM1 : 1 ≤ M := by
    dsimp [M]; exact Nat.div_pos (𝕄                   hKn 2) (by positivity)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hhyp := hyperbola_identity n K hK1 hKn
  have hsum1 : ∑ k ∈ 𝒢          1 K, ((n ^ 2 / k ^ 2 : ℕ) : ℝ) =
      (n : ℝ) ^ 2 * (∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) - (K : ℝ) / 2 -
      ∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
    have hpt : ∀ k ∈ 𝒢          1 K,
        ((n ^ 2 / k ^ 2 : ℕ) : ℝ) =
          (n : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) - 1 / 2 - psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (𝒵.mp              hk).1; omega)
      have hdiv : ((n ^ 2 / k ^ 2 : ℕ) : ℝ) = (⌊(n : ℝ) ^ 2 / (k : ℝ) ^ 2⌋₊ : ℝ) := by
        congr 1
        have h1 : ⌊((n ^ 2 : ℕ) : ℝ) / ((k ^ 2 : ℕ) : ℝ)⌋₊ = n ^ 2 / k ^ 2 := by
          rw [Nat.floor_div_eq_div]
        push_cast at h1
        exact h1.symm
      rw [hdiv, natFloor_eq_sub_psi (by positivity), mul_one_div]
    rw [𝒬                rfl hpt, 𝓩                     , 𝓩                     ,
      ← 𝓁             , 𝓈               , 𝓮           , nsmul_eq_mul]
    have hcard : ((K + 1 - 1 : ℕ) : ℝ) = (K : ℝ) := by simp
    rw [hcard]; ring
  have hsum2 : ∑ m ∈ 𝒢          1 M, ((𝓠        (n ^ 2 / m) : ℕ) : ℝ) =
      (n : ℝ) * (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) - (M : ℝ) / 2 -
      ∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ)) := by
    have hpt : ∀ m ∈ 𝒢          1 M,
        ((𝓠        (n ^ 2 / m) : ℕ) : ℝ) =
          (n : ℝ) * (1 / 𝒜         (m : ℝ)) - 1 / 2 - psi ((n : ℝ) / 𝒜         (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (𝒵.mp              hm).1
      rw [natSqrt_div_eq_floor_div_sqrt n m hm1, natFloor_eq_sub_psi (by positivity), mul_one_div]
    rw [𝒬                rfl hpt, 𝓩                     , 𝓩                     ,
      ← 𝓁             , 𝓈               , 𝓮           , nsmul_eq_mul]
    have hcard : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by simp
    rw [hcard]; ring
  let θ : ℝ := (n : ℝ) ^ 2 / (K : ℝ) ^ 2 - (M : ℝ)
  have hθ0 : 0 ≤ θ := by
    dsimp [θ, M]
    have : (M : ℝ) * (K : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast 𝔘                   (n ^ 2) (K ^ 2)
    have h1 : (M : ℝ) ≤ (n : ℝ) ^ 2 / (K : ℝ) ^ 2 := (le_div_iff₀ (by positivity)).mpr this
    linarith
  have hθ1 : θ < 1 := by
    dsimp [θ, M]
    have h1 : n ^ 2 < (M + 1) * K ^ 2 := by
      have := 𝕍                  (a := n ^ 2) (show 0 < K ^ 2 by positivity)
      dsimp [M]; linarith
    have h2 : (n : ℝ) ^ 2 < ((M : ℝ) + 1) * (K : ℝ) ^ 2 := by exact_mod_cast h1
    have h3 : (n : ℝ) ^ 2 / (K : ℝ) ^ 2 < (M : ℝ) + 1 := (div_lt_iff₀ (by positivity)).mpr h2
    linarith
  have hK3_n2 : (K : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 8 := by
    have h1 : (K : ℝ) ^ 3 ≤ (2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hK_pos.le hK_le 3
    have hpow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
      rw [← 𝒽                , ← 𝒰             hn_pos.le]; norm_num
    have h2 : (2 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 8 * (n : ℝ) ^ 2 := by
      rw [mul_pow, hpow]; norm_num
    rw [div_le_iff₀ (by positivity)]; linarith
  have hn2_K3 : (n : ℝ) ^ 2 / (K : ℝ) ^ 3 ≤ 8 := by
    have h1 : ((n : ℝ) ^ (2 / 3 : ℝ) / 2) ^ 3 ≤ (K : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hK_ge 3
    have hpow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
      rw [← 𝒽                , ← 𝒰             hn_pos.le]; norm_num
    have h2 : ((n : ℝ) ^ (2 / 3 : ℝ) / 2) ^ 3 = (n : ℝ) ^ 2 / 8 := by
      rw [div_pow, hpow]; norm_num
    rw [div_le_iff₀ (by positivity)]; linarith
  have hM_eq : (M : ℝ) + 1 / 2 = (n : ℝ) ^ 2 / (K : ℝ) ^ 2 + (1 / 2 - θ) := by dsimp [θ]; ring
  have hsqrt_err : |2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2) -
      (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ))| ≤ 4 := by
    let u : ℝ := (n : ℝ) / (K : ℝ)
    have hu : 0 < u := by positivity
    have hsq_diff : 𝒜         ((M : ℝ) + 1 / 2) - u =
        (1 / 2 - θ) / (𝒜         ((M : ℝ) + 1 / 2) + u) := by
      rw [eq_div_iff (by positivity)]
      have : (𝒜         ((M : ℝ) + 1 / 2) - u) * (𝒜         ((M : ℝ) + 1 / 2) + u) =
          (𝒜         ((M : ℝ) + 1 / 2)) ^ 2 - u ^ 2 := by ring
      rw [this, 𝒾            (by linarith), hM_eq]
      dsimp [u]; field_simp [hK_pos.ne']; ring
    have halg : 2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2) -
        (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ)) =
        (1 / 2 - θ) * (K : ℝ) *
          ((u - 𝒜         ((M : ℝ) + 1 / 2)) / (𝒜         ((M : ℝ) + 1 / 2) + u)) := by
      rw [show 2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2) -
          (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ)) =
          2 * (n : ℝ) * (𝒜         ((M : ℝ) + 1 / 2) - u) - (1 / 2 - θ) * (K : ℝ) by
        dsimp [u]; ring]
      rw [hsq_diff]
      dsimp [u]
      field_simp [hK_pos.ne', (show 𝒜         ((M : ℝ) + 1 / 2) + (n : ℝ) / (K : ℝ) ≠ 0 by positivity)]
      ring
    rw [halg, abs_mul, abs_mul, abs_div, abs_of_pos hK_pos,
      abs_of_pos (show 0 < 𝒜         ((M : ℝ) + 1 / 2) + u by positivity)]
    have hdiff_abs : |u - 𝒜         ((M : ℝ) + 1 / 2)| ≤ (1 / 2) / u := by
      rw [abs_sub_comm, hsq_diff, abs_div,
        abs_of_pos (show 0 < 𝒜         ((M : ℝ) + 1 / 2) + u by positivity)]
      have h1 : |1 / 2 - θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact div_le_div₀ (by norm_num) h1 hu (by linarith [𝓉                ((M : ℝ) + 1 / 2)])
    have hquot : |u - 𝒜         ((M : ℝ) + 1 / 2)| / (𝒜         ((M : ℝ) + 1 / 2) + u) ≤
        (1 / 2) / u ^ 2 := by
      calc |u - 𝒜         ((M : ℝ) + 1 / 2)| / (𝒜         ((M : ℝ) + 1 / 2) + u)
          ≤ ((1 / 2) / u) / u :=
            div_le_div₀ (by positivity) hdiff_abs hu (by linarith [𝓉                ((M : ℝ) + 1 / 2)])
        _ = (1 / 2) / u ^ 2 := by rw [div_div, sq]
    have hθ_abs : |1 / 2 - θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |1 / 2 - θ| * (K : ℝ) *
          (|u - 𝒜         ((M : ℝ) + 1 / 2)| / (𝒜         ((M : ℝ) + 1 / 2) + u))
        ≤ (1 / 2) * (K : ℝ) * ((1 / 2) / u ^ 2) := by gcongr
      _ = (1 / 4 : ℝ) * ((K : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
          dsimp [u]; field_simp [hK_pos.ne', hn_pos.ne']; ring
      _ ≤ 4 := by linarith [hK3_n2]
  have hM_err : (n : ℝ) * (2 / (M : ℝ) ^ (3 / 2 : ℝ)) ≤ 64 := by
    have hM_ge : (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤ (M : ℝ) := by
      have h1 : 1 ≤ (M : ℝ) := by exact_mod_cast hM1
      have h2 : (n : ℝ) ^ 2 / (K : ℝ) ^ 2 - 1 ≤ (M : ℝ) := by linarith [hθ1]
      have h3 : (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) = ((n : ℝ) ^ 2 / (K : ℝ) ^ 2) / 2 := by ring
      linarith
    have hpow : ((n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤ (M : ℝ) ^ (3 / 2 : ℝ) :=
      𝒴                 (by positivity) hM_ge (by norm_num)
    have hsimp : ((n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)) ^ (3 / 2 : ℝ) =
        (n : ℝ) ^ 3 / (2 * 𝒜         2 * (K : ℝ) ^ 3) := by
      rw [𝖘             (by positivity) (by positivity),
        𝓇             (by norm_num) (by positivity)]
      have ha : ((n : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 3 := by
        rw [← 𝒽                , ← 𝒰             hn_pos.le]; norm_num
      have hb : ((K : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (K : ℝ) ^ 3 := by
        rw [← 𝒽                , ← 𝒰             hK_pos.le]; norm_num
      have hc : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * 𝒜         2 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, 𝒷             (by norm_num),
          𝓊            , ← 𝒻                ]
      rw [ha, hb, hc]
    have hinv : (n : ℝ) * (2 / (M : ℝ) ^ (3 / 2 : ℝ)) ≤
        (n : ℝ) * (2 / ((n : ℝ) ^ 3 / (2 * 𝒜         2 * (K : ℝ) ^ 3))) := by
      gcongr; rw [← hsimp]; exact hpow
    have halg : (n : ℝ) * (2 / ((n : ℝ) ^ 3 / (2 * 𝒜         2 * (K : ℝ) ^ 3))) =
        4 * 𝒜         2 * ((K : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne', hK_pos.ne']; ring
    rw [halg] at hinv
    have hsq2 : 𝒜         2 ≤ 2 := by rw [𝓥                 (by norm_num)]; norm_num
    nlinarith [hK3_n2, show 0 ≤ (K : ℝ) ^ 3 / (n : ℝ) ^ 2 by positivity]
  have h1_approx := sum_inv_sq_approx K hK1
  have h2_approx := sum_inv_sqrt_approx M hM1
  have h1_scaled : |(n : ℝ) ^ 2 * (∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) -
      ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))| ≤ 16 := by
    have heq : (n : ℝ) ^ 2 * (∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) -
        ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)) =
        (n : ℝ) ^ 2 * ((∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) -
          ((riemannZeta 2).re - 1 / (K : ℝ) + 1 / (2 * (K : ℝ) ^ 2))) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    calc (n : ℝ) ^ 2 * |(∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) -
            ((riemannZeta 2).re - 1 / (K : ℝ) + 1 / (2 * (K : ℝ) ^ 2))|
        ≤ (n : ℝ) ^ 2 * (2 / (K : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h1_approx (by positivity)
      _ = 2 * ((n : ℝ) ^ 2 / (K : ℝ) ^ 3) := by ring
      _ ≤ 16 := by linarith [hn2_K3]
  have h2_scaled : |(n : ℝ) * (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
      ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2))| ≤ 64 := by
    have heq : (n : ℝ) * (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
        ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2)) =
        (n : ℝ) * ((∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
          ((riemannZeta (1 / 2)).re + 2 * 𝒜         ((M : ℝ) + 1 / 2))) := by ring
    rw [heq, abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left h2_approx hn_pos.le).trans hM_err
  have hcancel :
      ((OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
          (riemannZeta (1 / 2)).re * (n : ℝ)) +
        ((∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
          (∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ)))) =
      ((n : ℝ) ^ 2 * (∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) -
        ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) +
      ((n : ℝ) * (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
        ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2))) +
      (2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2) -
        (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ))) +
      θ / 2 := by
    rw [hhyp, hsum1, hsum2]
    have hM_def : (M : ℝ) = (n : ℝ) ^ 2 / (K : ℝ) ^ 2 - θ := by dsimp [θ]; ring
    rw [hM_def]
    field_simp [hK_pos.ne']
    ring
  rw [hcancel]
  have hθ_half : |θ / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have htri1 := abs_add_le
    (((n : ℝ) ^ 2 * (∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) -
        ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) +
      ((n : ℝ) * (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
        ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2))) +
      (2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2) -
        (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ)))) (θ / 2)
  have htri2 := abs_add_le
    (((n : ℝ) ^ 2 * (∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) -
        ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2))) +
      ((n : ℝ) * (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
        ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2))))
    (2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2) -
      (2 * (n : ℝ) ^ 2 / (K : ℝ) + (1 / 2 - θ) * (K : ℝ)))
  have htri3 := abs_add_le
    ((n : ℝ) ^ 2 * (∑ k ∈ 𝒢          1 K, 1 / (k : ℝ) ^ 2) -
      ((riemannZeta 2).re * (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (K : ℝ) + (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2)))
    ((n : ℝ) * (∑ m ∈ 𝒢          1 M, 1 / 𝒜         (m : ℝ)) -
      ((riemannZeta (1 / 2)).re * (n : ℝ) + 2 * (n : ℝ) * 𝒜         ((M : ℝ) + 1 / 2)))
  linarith

/-! ## Part 2: Elementary Fejer-dyadic Erdos-Turan inequality for sawtooth sums -/

private noncomputable def e (x : ℝ) : ℂ :=
  𝕭           (2 * Real.pi * Complex.I * (x : ℂ))

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  dsimp [e]
  rw [𝕥               ]
  have : (2 * (Real.pi : ℂ) * I * (x : ℂ)).re = 0 := by simp
  rw [this, 𝖗            ]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  dsimp [e]
  rw [← 𝕬              ]
  congr 1; push_cast; ring

private lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  dsimp [e]
  rw [← 𝕫               ]
  congr 1
  simp only [map_mul, map_ofNat, 𝕳                  , 𝕵             , 𝕣                 ]
  ring

private lemma e_re (x : ℝ) : (e x).re = 𝒱        (2 * Real.pi * x) := by
  dsimp [e]
  have h : 2 * (Real.pi : ℂ) * I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, 𝔷                , ← 𝔰                 , ← 𝔯                 ]
  simp only [add_re, mul_re, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero,
    𝓢                , 𝔵                ]

private lemma e_im (x : ℝ) : (e x).im = 𝒯        (2 * Real.pi * x) := by
  dsimp [e]
  have h : 2 * (Real.pi : ℂ) * I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, 𝔷                , ← 𝔰                 , ← 𝔯                 ]
  simp only [add_im, mul_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_add,
    𝓢                , 𝔵                ]

private lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add]
  have hk : e (k : ℝ) = 1 := by
    dsimp [e]
    have h : 2 * (Real.pi : ℂ) * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) := by ring
    rw [h, 𝕪                               ]
  rw [hk, mul_one]

private lemma e_nat_mul (k : ℕ) (x : ℝ) : e ((k : ℝ) * x) = (e x) ^ k := by
  dsimp [e]
  rw [← 𝕩                  ]
  congr 1; push_cast; ring

private lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |𝒯        (Real.pi * x)| := by
  have h1 : e x - 1 = e (x / 2) * (e (x / 2) - e (-(x / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have ha : x / 2 + x / 2 = x := by ring
    have hb : x / 2 + -(x / 2) = 0 := by ring
    rw [ha, hb]; simp [e]
  have h2 : e (x / 2) - e (-(x / 2)) = (2 * 𝒯        (Real.pi * x) : ℝ) * I := by
    apply 𝕗          
    · simp only [sub_re, e_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero]
      rw [show 2 * Real.pi * -(x / 2) = -(2 * Real.pi * (x / 2)) by ring, 𝔪           , sub_self]
    · simp only [sub_im, e_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring,
        show 2 * Real.pi * -(x / 2) = -(Real.pi * x) by ring, 𝔛           ]
      ring
  rw [h1, h2, norm_mul, norm_e, one_mul, norm_mul, 𝕏             , mul_one,
    𝔶                , 𝓀               , abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private noncomputable def fejer (m : ℕ) (x : ℝ) : ℝ :=
  1 + 2 * ∑ h ∈ 𝒥          1 m, (1 - (h : ℝ) / (m : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * x)

private lemma fejer_eq_norm_sq_div {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (m : ℝ) * fejer m x = ‖∑ k ∈ 𝒞            m, e ((k : ℝ) * x)‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsq : ‖∑ k ∈ 𝒞            m, e ((k : ℝ) * x)‖ ^ 2 =
      ∑ j ∈ 𝒞            m, ∑ k ∈ 𝒞            m, 𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) := by
    rw [← 𝓼                        ]
    have hmul : (starRingEnd ℂ (∑ k ∈ 𝒞            m, e ((k : ℝ) * x)) *
        ∑ j ∈ 𝒞            m, e ((j : ℝ) * x)).re =
        ∑ j ∈ 𝒞            m, ∑ k ∈ 𝒞            m, 𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) := by
      rw [map_sum, 𝓹             ]
      simp_rw [𝓁             ]
      rw [𝓛             ]
      simp_rw [𝓛             ]
      rw [𝓪              ]
      refine 𝒬                rfl fun j _ => 𝒬                rfl fun k _ => ?_
      rw [← e_neg, ← e_add, e_re]
      congr 1; ring
    have hnorm := congrArg 𝕙          (𝓭                               (z := ∑ k ∈ 𝒞            m, e ((k : ℝ) * x)))
    simp only [𝓢                ] at hnorm
    rw [hnorm, hmul]
  rw [hsq]
  -- Group pairs (j, k) by |j - k|
  have hsplit : ∑ j ∈ 𝒞            m, ∑ k ∈ 𝒞            m,
      𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
      (m : ℝ) + 2 * ∑ h ∈ 𝒥          1 m, ((m - h : ℕ) : ℝ) * 𝒱        (2 * Real.pi * (h : ℝ) * x) := by
    have hdiag : ∑ j ∈ 𝒞            m, ∑ k ∈ 𝒞            m,
        𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
        (∑ j ∈ 𝒞            m, 𝒱        (2 * Real.pi * (((j : ℝ) - (j : ℝ)) * x))) +
        (∑ j ∈ 𝒞            m, ∑ k ∈ 𝒞            j, 𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x))) +
        (∑ k ∈ 𝒞            m, ∑ j ∈ 𝒞            k, 𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x))) := by
      have h1 : ∀ j ∈ 𝒞            m,
          ∑ k ∈ 𝒞            m, 𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
          𝒱        (2 * Real.pi * (((j : ℝ) - (j : ℝ)) * x)) +
          (∑ k ∈ 𝒞            j, 𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x))) +
          (∑ k ∈ 𝓯          j m, 𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x))) := by
        intro j hj
        have hjm : j < m := 𝒦.mp                hj
        have hunion : 𝒞            m = {j} ∪ 𝒞            j ∪ 𝓯          j m := by
          ext k; simp only [𝒦               , 𝓎               , 𝓰                   , 𝓒             ]
          omega
        have hd1 : Disjoint ({j} : Finset ℕ) (𝒞            j) := by
          rw [𝔜                             , 𝒦               ]; omega
        have hd2 : Disjoint ({j} ∪ 𝒞            j) (𝓯          j m) := by
          rw [𝓓                   ]
          intro k hk1 hk2
          simp only [𝓎               , 𝓰                   , 𝒦               ] at hk1
          simp only [𝓒             ] at hk2
          omega
        rw [hunion, 𝓙                hd2, 𝓙                hd1, 𝔫                   ]
      rw [𝒬                rfl h1, 𝓘                     , 𝓘                     ]
      congr 1
      -- Swap sum over j < k < m
      have hswap : ∑ j ∈ 𝒞            m, ∑ k ∈ 𝓯          j m,
          𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
          ∑ k ∈ 𝒞            m, ∑ j ∈ 𝒞            k,
            𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) := by
        rw [𝓿                , 𝓿                ]
        refine 𝓑              (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [𝓚               , 𝒦               , 𝓒             ] at hp ⊢
          omega
        · intro p1 _ p2 _ h
          cases p1; cases p2; simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, h2⟩; cases eq_of_heq h2; rfl
        · intro p hp
          simp only [𝓚               , 𝒦               ] at hp
          exact ⟨⟨p.2, p.1⟩, by simp [𝓚               , 𝒦               , 𝓒             ]; omega, rfl⟩
        · intro _ _; rfl
      exact hswap
    have hdiag_val : ∑ j ∈ 𝒞            m, 𝒱        (2 * Real.pi * (((j : ℝ) - (j : ℝ)) * x)) = (m : ℝ) := by
      simp
    have hsym : ∑ k ∈ 𝒞            m, ∑ j ∈ 𝒞            k,
        𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
        ∑ j ∈ 𝒞            m, ∑ k ∈ 𝒞            j,
          𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) := by
      refine 𝒬                rfl fun j _ => 𝒬                rfl fun k _ => ?_
      rw [show 2 * Real.pi * (((k : ℝ) - (j : ℝ)) * x) = -(2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) by ring,
        𝔪           ]
    have hlower : ∑ j ∈ 𝒞            m, ∑ k ∈ 𝒞            j,
        𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
        ∑ h ∈ 𝒥          1 m, ((m - h : ℕ) : ℝ) * 𝒱        (2 * Real.pi * (h : ℝ) * x) := by
      have hbij : ∑ j ∈ 𝒞            m, ∑ k ∈ 𝒞            j,
          𝒱        (2 * Real.pi * (((j : ℝ) - (k : ℝ)) * x)) =
          ∑ h ∈ 𝒥          1 m, ∑ _k ∈ 𝒞            (m - h),
            𝒱        (2 * Real.pi * (h : ℝ) * x) := by
        rw [𝓿                , 𝓿                ]
        refine 𝓑              (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [𝓚               , 𝒦               , 𝒲             ] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 h
          cases p1; cases p2
          simp only [𝓚               , 𝒦               ] at hp1 hp2
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨h1, h2⟩
          have h2' := eq_of_heq h2
          subst h2'
          congr 1; omega
        · intro p hp
          simp only [𝓚               , 𝒲             , 𝒦               ] at hp
          refine ⟨⟨p.2 + p.1, p.2⟩, by simp [𝓚               , 𝒦               ]; omega, ?_⟩
          ext <;> simp
        · intro p hp
          simp only [𝓚               , 𝒦               ] at hp
          congr 1
          have hsub : ((p.1 - p.2 : ℕ) : ℝ) = (p.1 : ℝ) - (p.2 : ℝ) := 𝕜            hp.2.le
          rw [hsub]; ring
      rw [hbij]
      refine 𝒬                rfl fun h _ => ?_
      rw [𝓈               , 𝓖                , nsmul_eq_mul]
    rw [hdiag, hdiag_val, hsym, hlower]; ring
  rw [hsplit, fejer, mul_add, mul_one, ← mul_assoc, mul_comm (m : ℝ) 2, mul_assoc, 𝓁             ]
  congr 1; congr 1
  refine 𝒬                rfl fun h hh => ?_
  have hhm : h ≤ m := (𝒲.mp              hh).2.le
  rw [𝕜            hhm]
  field_simp [hm_pos.ne']

private lemma fejer_nonneg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : 0 ≤ fejer m x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h := fejer_eq_norm_sq_div hm x
  have hnn : 0 ≤ (m : ℝ) * fejer m x := by rw [h]; positivity
  exact nonneg_of_mul_nonneg_right hnn hm_pos

private lemma fejer_sin_sq_identity {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (𝒯        (Real.pi * x)) ^ 2 * ((m : ℝ) * fejer m x) =
      (𝒯        (Real.pi * (m : ℝ) * x)) ^ 2 := by
  rw [fejer_eq_norm_sq_div hm x]
  have hgeom : (e x - 1) * ∑ k ∈ 𝒞            m, e ((k : ℝ) * x) = e ((m : ℝ) * x) - 1 := by
    simp_rw [e_nat_mul]
    rw [mul_comm, geom_sum_mul]
  have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hgeom
  rw [norm_mul, mul_pow, norm_e_sub_one, norm_e_sub_one, mul_pow, mul_pow, sq_abs, sq_abs] at hnorm
  have harg : Real.pi * ((m : ℝ) * x) = Real.pi * (m : ℝ) * x := by ring
  rw [harg] at hnorm
  linarith

private lemma fejer_upper_bound {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1 / 2) :
    fejer m t ≤ 1 / (4 * (m : ℝ) * t ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hid := fejer_sin_sq_identity hm t
  have hsin_ge : 2 * |t| ≤ |𝒯        (Real.pi * t)| := by
    have h1 := 𝔈               (show 0 ≤ Real.pi * |t| by positivity)
      (show Real.pi * |t| ≤ Real.pi / 2 by nlinarith [𝓍          ])
    have h2 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
    rw [h2] at h1
    have h3 : |𝒯        (Real.pi * t)| = 𝒯        (Real.pi * |t|) := by
      have hsin_nn : 0 ≤ 𝒯        (Real.pi * |t|) := by linarith
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, abs_of_nonneg (by rwa [abs_of_nonneg ht] at hsin_nn)]
      · rw [abs_of_neg ht] at hsin_nn ⊢
        rw [show Real.pi * t = -(Real.pi * (-t)) by ring, 𝔛           , abs_neg, abs_of_nonneg hsin_nn]
    linarith
  have hsin_sq_ge : 4 * t ^ 2 ≤ (𝒯        (Real.pi * t)) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hsin_ge 2
    rw [mul_pow, sq_abs, sq_abs] at h
    linarith
  have hsin_sq_le : (𝒯        (Real.pi * (m : ℝ) * t)) ^ 2 ≤ 1 := 𝖍                  _
  have h1 : (4 * t ^ 2) * ((m : ℝ) * fejer m t) ≤ 1 := by
    have hnn : 0 ≤ (m : ℝ) * fejer m t := mul_nonneg hm_pos.le (fejer_nonneg hm t)
    nlinarith [hid, hsin_sq_ge, hsin_sq_le]
  have ht2_pos : 0 < t ^ 2 := by nlinarith [sq_abs t]
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma fejer_lower_bound {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| ≤ 1 / (2 * (m : ℝ))) :
    (m : ℝ) / 3 ≤ fejer m t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  by_cases ht0 : t = 0
  · subst ht0
    have h := fejer_eq_norm_sq_div hm 0
    have hsum : ∑ k ∈ 𝒞            m, e ((k : ℝ) * 0) = (m : ℂ) := by
      simp [e]
    rw [hsum, 𝔩                   ] at h
    have hfeq : fejer m 0 = (m : ℝ) := by
      have : (m : ℝ) * fejer m 0 = (m : ℝ) * (m : ℝ) := by rw [← sq]; exact h
      exact mul_left_cancel₀ hm_pos.ne' this
    linarith
  · have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have hid := fejer_sin_sq_identity hm t
    have hnum_ge : 2 * (m : ℝ) * |t| ≤ |𝒯        (Real.pi * (m : ℝ) * t)| := by
      have harg_le : Real.pi * (m : ℝ) * |t| ≤ Real.pi / 2 := by
        have h1 : (m : ℝ) * |t| ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left ht hm_pos.le
          have hsimp : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp [hm_pos.ne']
          linarith
        nlinarith [𝓍          ]
      have h1 := 𝔈               (show 0 ≤ Real.pi * (m : ℝ) * |t| by positivity) harg_le
      have h2 : 2 / Real.pi * (Real.pi * (m : ℝ) * |t|) = 2 * (m : ℝ) * |t| := by
        field_simp [Real.pi_ne_zero]
      rw [h2] at h1
      have h3 : |𝒯        (Real.pi * (m : ℝ) * t)| = 𝒯        (Real.pi * (m : ℝ) * |t|) := by
        have hsin_nn : 0 ≤ 𝒯        (Real.pi * (m : ℝ) * |t|) := by linarith [mul_pos hm_pos ht_pos]
        rcases le_or_gt 0 t with ht' | ht'
        · rw [abs_of_nonneg ht'] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
        · rw [abs_of_neg ht'] at hsin_nn ⊢
          rw [show Real.pi * (m : ℝ) * t = -(Real.pi * (m : ℝ) * (-t)) by ring,
            𝔛           , abs_neg, abs_of_nonneg hsin_nn]
      linarith
    have hden_le : |𝒯        (Real.pi * t)| ≤ Real.pi * |t| := by
      have h := 𝖚                   (x := Real.pi * t)
      rw [abs_mul, abs_of_pos 𝓍          ] at h
      exact h
    have hnum_sq : 4 * (m : ℝ) ^ 2 * t ^ 2 ≤ (𝒯        (Real.pi * (m : ℝ) * t)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hnum_ge 2
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at h
      linarith
    have hden_sq : (𝒯        (Real.pi * t)) ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hden_le 2
      rw [mul_pow, sq_abs, sq_abs] at h
      linarith
    have hpi_sq : Real.pi ^ 2 ≤ 12 := by
      have h1 : Real.pi < 3.15 := 𝖔            
      nlinarith [𝓍          ]
    have hmul : (Real.pi ^ 2 * t ^ 2) * ((m : ℝ) * fejer m t) ≥ 4 * (m : ℝ) ^ 2 * t ^ 2 := by
      have hnn : 0 ≤ (m : ℝ) * fejer m t := mul_nonneg hm_pos.le (fejer_nonneg hm t)
      nlinarith [hid, hnum_sq, hden_sq]
    have h12 : 4 * (m : ℝ) ^ 2 * t ^ 2 ≤ 12 * t ^ 2 * ((m : ℝ) * fejer m t) := by
      have hnn : 0 ≤ (m : ℝ) * fejer m t := mul_nonneg hm_pos.le (fejer_nonneg hm t)
      have h1 : Real.pi ^ 2 * t ^ 2 ≤ 12 * t ^ 2 := mul_le_mul_of_nonneg_right hpi_sq (sq_nonneg t)
      exact hmul.trans (mul_le_mul_of_nonneg_right h1 hnn)
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have hcancel : (m : ℝ) ≤ 3 * fejer m t := by
      have h1 : (4 * (m : ℝ) * t ^ 2) * (m : ℝ) ≤ (4 * (m : ℝ) * t ^ 2) * (3 * fejer m t) := by
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    linarith

private lemma fejer_periodic (m : ℕ) (x : ℝ) (k : ℤ) : fejer m (x + (k : ℝ)) = fejer m x := by
  dsimp [fejer]
  congr 1; congr 1
  refine 𝒬                rfl fun h _ => ?_
  congr 1
  have harg : 2 * Real.pi * (h : ℝ) * (x + (k : ℝ)) =
      2 * Real.pi * (h : ℝ) * x + ((h : ℤ) * k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, 𝓻                          ]

private lemma fejer_neg (m : ℕ) (x : ℝ) : fejer m (-x) = fejer m x := by
  dsimp [fejer]
  congr 1; congr 1
  refine 𝒬                rfl fun h _ => ?_
  rw [show 2 * Real.pi * (h : ℝ) * (-x) = -(2 * Real.pi * (h : ℝ) * x) by ring, 𝔪           ]

private lemma fejer_continuous (m : ℕ) : Continuous (fejer m) := by
  unfold fejer
  fun_prop

private lemma integral_fejer (m : ℕ) : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejer m t = 1 := by
  have hint_cos : ∀ h : ℕ, 1 ≤ h →
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), 𝒱        (2 * Real.pi * (h : ℝ) * t) = 0 := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    let c : ℝ := 2 * Real.pi * (h : ℝ)
    have hc : c ≠ 0 := by dsimp [c]; positivity
    have hderiv : ∀ t ∈ 𝔁        (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun u : ℝ => 𝒯        (c * u) / c) (𝒱        (c * t)) t := by
      intro t _
      have h1 := (𝔓                   (c * t)).comp t ((hasDerivAt_id t).const_mul c)
      have h2 := h1.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => 𝒱        (c * t)).intervalIntegrable _ _)
    rw [hftc]
    have ha : 𝒯        (c * (1 / 2)) = 0 := by
      rw [show c * (1 / 2) = (h : ℝ) * Real.pi by dsimp [c]; ring]
      exact 𝓸                   h
    have hb : 𝒯        (c * (-1 / 2)) = 0 := by
      rw [show c * (-1 / 2) = -((h : ℝ) * Real.pi) by dsimp [c]; ring, 𝔛           ,
        𝓸                   h, neg_zero]
    rw [ha, hb]; ring
  dsimp [fejer]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous (fun t => 2 * ∑ h ∈ 𝒥          1 m,
      (1 - (h : ℝ) / (m : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * t))).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 by ring, one_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have hzero : ∑ h ∈ 𝒥          1 m, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (1 - (h : ℝ) / (m : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * t) = 0 := by
      refine 𝕽                  fun h hh => ?_
      rw [intervalIntegral.integral_const_mul, hint_cos h (𝒲.mp              hh).1, mul_zero]
    rw [hzero, mul_zero, add_zero]
  · intro h _
    exact (by fun_prop : Continuous fun t : ℝ =>
      (1 - (h : ℝ) / (m : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * t)).intervalIntegrable _ _

private noncomputable def sawtoothSmooth (H : ℕ) (x : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ h ∈ 𝒥          1 H,
    (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * x) / (h : ℝ)

private lemma sawtoothSmooth_eq_conv (H : ℕ) (x : ℝ) :
    sawtoothSmooth H x = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), psi (x - t) * fejer H t := by
  let u : ℝ := 𝓜         x
  have hu0 : 0 ≤ u := 𝓏                x
  have hu1 : u < 1 := 𝓐                x
  have hpsi_shift : ∀ t : ℝ, psi (x - t) = psi (u - t) := by
    intro t
    dsimp only [psi, u]
    have h : x - t = (𝓜         x - t) + (⌊x⌋ : ℝ) := by linarith [𝓺                   x]
    rw [h, 𝔍                    ]
  have hsmooth_shift : sawtoothSmooth H x = sawtoothSmooth H u := by
    dsimp only [sawtoothSmooth, u]
    congr 1
    refine 𝒬                rfl fun h _ => ?_
    congr 1; congr 1
    have h1 : x = 𝓜         x + (⌊x⌋ : ℝ) := (𝓺                   x).symm
    conv_lhs => rw [h1]
    rw [show 2 * Real.pi * (h : ℝ) * (𝓜         x + (⌊x⌋ : ℝ)) =
      2 * Real.pi * (h : ℝ) * 𝓜         x + ((h : ℤ) * ⌊x⌋ : ℤ) * (2 * Real.pi) by push_cast; ring,
      𝖐                          ]
  rw [hsmooth_shift]
  simp_rw [hpsi_shift]
  have hconv_01 : sawtoothSmooth H u = ∫ y in (0 : ℝ)..1, (y - 1 / 2) * fejer H (u - y) := by
    have hint0 : ∫ y in (0 : ℝ)..1, (y - 1 / 2) = 0 := by
      have hderiv : ∀ y ∈ 𝔁        (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t / 2) (y - 1 / 2) y := by
        intro y _
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t / 2) (2 * y ^ (2 - 1) / 2 - 1 / 2) y :=
          ((hasDerivAt_pow 2 y).div_const 2).sub ((hasDerivAt_id y).div_const 2)
        have hsimp : 2 * y ^ (2 - 1) / 2 - 1 / 2 = y - 1 / 2 := by ring
        rwa [hsimp] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun y : ℝ => y - 1 / 2).intervalIntegrable _ _)]
      norm_num
    have hint_cos : ∀ h : ℕ, 1 ≤ h →
        ∫ y in (0 : ℝ)..1, (y - 1 / 2) * 𝒱        (2 * Real.pi * (h : ℝ) * y) = 0 := by
      intro h hh
      let c : ℝ := 2 * Real.pi * (h : ℝ)
      have hc : c ≠ 0 := by
        have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
        dsimp [c]; positivity
      let F : ℝ → ℝ := fun t => (t - 1 / 2) * 𝒯        (c * t) / c + 𝒱        (c * t) / c ^ 2
      have hderiv : ∀ y ∈ 𝔁        (0 : ℝ) 1, HasDerivAt F ((y - 1 / 2) * 𝒱        (c * y)) y := by
        intro y _
        have hd1 : HasDerivAt (fun t => t - 1 / 2) 1 y := (hasDerivAt_id y).sub_const _
        have hd2 : HasDerivAt (fun t => 𝒯        (c * t)) (𝒱        (c * y) * c) y := by
          have h := (𝔓                   (c * y)).comp y ((hasDerivAt_id y).const_mul c)
          simpa [𝓔                ] using h
        have hd3 : HasDerivAt (fun t => 𝒱        (c * t)) (-𝒯        (c * y) * c) y := by
          have h := (𝔾                   (c * y)).comp y ((hasDerivAt_id y).const_mul c)
          simpa [𝓔                , neg_mul] using h
        have hF := ((hd1.mul hd2).div_const c).add (hd3.div_const (c ^ 2))
        have hsimp : (1 * 𝒯        (c * y) + (y - 1 / 2) * (𝒱        (c * y) * c)) / c +
            (-𝒯        (c * y) * c) / c ^ 2 = (y - 1 / 2) * 𝒱        (c * y) := by
          field_simp [hc]; ring
        rwa [hsimp] at hF
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun y : ℝ => (y - 1 / 2) * 𝒱        (c * y)).intervalIntegrable _ _)]
      dsimp [F]
      have hsin1 : 𝒯        c = 0 := by
        rw [show c = ((2 * h : ℕ) : ℝ) * Real.pi by dsimp [c]; push_cast; ring]
        exact 𝓸                   (2 * h)
      have hcos1 : 𝒱        c = 1 := by
        rw [show c = (h : ℤ) * (2 * Real.pi) by dsimp [c]; push_cast; ring]
        have := 𝓻                           0 (h : ℤ)
        rw [zero_add, 𝔧            ] at this
        exact this
      simp [hsin1, hcos1]
    have hint_sin : ∀ h : ℕ, 1 ≤ h →
        ∫ y in (0 : ℝ)..1, (y - 1 / 2) * 𝒯        (2 * Real.pi * (h : ℝ) * y) =
          -1 / (2 * Real.pi * (h : ℝ)) := by
      intro h hh
      let c : ℝ := 2 * Real.pi * (h : ℝ)
      have hc : c ≠ 0 := by
        have : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
        dsimp [c]; positivity
      let F : ℝ → ℝ := fun t => -((t - 1 / 2) * 𝒱        (c * t)) / c + 𝒯        (c * t) / c ^ 2
      have hderiv : ∀ y ∈ 𝔁        (0 : ℝ) 1, HasDerivAt F ((y - 1 / 2) * 𝒯        (c * y)) y := by
        intro y _
        have hd1 : HasDerivAt (fun t => t - 1 / 2) 1 y := (hasDerivAt_id y).sub_const _
        have hd2 : HasDerivAt (fun t => 𝒱        (c * t)) (-𝒯        (c * y) * c) y := by
          have h := (𝔾                   (c * y)).comp y ((hasDerivAt_id y).const_mul c)
          simpa [𝓔                , neg_mul] using h
        have hd3 : HasDerivAt (fun t => 𝒯        (c * t)) (𝒱        (c * y) * c) y := by
          have h := (𝔓                   (c * y)).comp y ((hasDerivAt_id y).const_mul c)
          simpa [𝓔                ] using h
        have hF := ((hd1.mul hd2).neg.div_const c).add (hd3.div_const (c ^ 2))
        have hsimp : -(1 * 𝒱        (c * y) + (y - 1 / 2) * (-𝒯        (c * y) * c)) / c +
            (𝒱        (c * y) * c) / c ^ 2 = (y - 1 / 2) * 𝒯        (c * y) := by
          field_simp [hc]; ring
        rwa [hsimp] at hF
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun y : ℝ => (y - 1 / 2) * 𝒯        (c * y)).intervalIntegrable _ _)]
      dsimp [F]
      have hsin1 : 𝒯        c = 0 := by
        rw [show c = ((2 * h : ℕ) : ℝ) * Real.pi by dsimp [c]; push_cast; ring]
        exact 𝓸                   (2 * h)
      have hcos1 : 𝒱        c = 1 := by
        rw [show c = (h : ℤ) * (2 * Real.pi) by dsimp [c]; push_cast; ring]
        have := 𝓻                           0 (h : ℤ)
        rw [zero_add, 𝔧            ] at this
        exact this
      simp only [mul_one, mul_zero, hsin1, hcos1, 𝔧            , 𝖋            ]
      dsimp [c]
      ring
    have hexpand : ∀ y : ℝ, (y - 1 / 2) * fejer H (u - y) =
        (y - 1 / 2) + 2 * ∑ h ∈ 𝒥          1 H,
          ((1 - (h : ℝ) / (H : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * u) *
            ((y - 1 / 2) * 𝒱        (2 * Real.pi * (h : ℝ) * y)) +
          (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * u) *
            ((y - 1 / 2) * 𝒯        (2 * Real.pi * (h : ℝ) * y))) := by
      intro y
      dsimp [fejer]
      rw [mul_add, mul_one, mul_left_comm (y - 1 / 2) 2, 𝓁             ]
      congr 1; congr 1
      refine 𝒬                rfl fun h _ => ?_
      rw [show 2 * Real.pi * (h : ℝ) * (u - y) =
        2 * Real.pi * (h : ℝ) * u - 2 * Real.pi * (h : ℝ) * y by ring, 𝖙           ]
      ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y : ℝ => y - 1 / 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ => 2 * ∑ h ∈ 𝒥          1 H,
        ((1 - (h : ℝ) / (H : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * u) *
          ((y - 1 / 2) * 𝒱        (2 * Real.pi * (h : ℝ) * y)) +
        (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * u) *
          ((y - 1 / 2) * 𝒯        (2 * Real.pi * (h : ℝ) * y)))).intervalIntegrable _ _),
      hint0, zero_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hterm_int : ∀ h ∈ 𝒥          1 H,
          ∫ y in (0 : ℝ)..1,
            ((1 - (h : ℝ) / (H : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * u) *
              ((y - 1 / 2) * 𝒱        (2 * Real.pi * (h : ℝ) * y)) +
            (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * u) *
              ((y - 1 / 2) * 𝒯        (2 * Real.pi * (h : ℝ) * y))) =
          (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * u) * (-1 / (2 * Real.pi * (h : ℝ))) := by
        intro h hh
        have hh1 : 1 ≤ h := (𝒲.mp              hh).1
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun y : ℝ => (1 - (h : ℝ) / (H : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * u) *
            ((y - 1 / 2) * 𝒱        (2 * Real.pi * (h : ℝ) * y))).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun y : ℝ => (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * u) *
            ((y - 1 / 2) * 𝒯        (2 * Real.pi * (h : ℝ) * y))).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hint_cos h hh1, hint_sin h hh1, mul_zero, zero_add]
      rw [𝒬                rfl hterm_int, sawtoothSmooth, 𝓁             , 𝓁             ]
      refine 𝒬                rfl fun h hh => ?_
      have hh1 : 1 ≤ h := (𝒲.mp              hh).1
      have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
      field_simp [Real.pi_ne_zero, hh_ne]
    · intro h _
      exact (by fun_prop : Continuous fun y : ℝ =>
        (1 - (h : ℝ) / (H : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * u) *
          ((y - 1 / 2) * 𝒱        (2 * Real.pi * (h : ℝ) * y)) +
        (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * u) *
          ((y - 1 / 2) * 𝒯        (2 * Real.pi * (h : ℝ) * y))).intervalIntegrable _ _
  rw [hconv_01]
  -- Now relate ∫ y in 0..1, (y - 1/2) * fejer H (u - y) to ∫ t in (-1/2)..(1/2), psi (u - t) * fejer H t
  have hae : ∫ y in (0 : ℝ)..1, (y - 1 / 2) * fejer H (u - y) =
      ∫ y in (0 : ℝ)..1, psi y * fejer H (u - y) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with y hy hy_mem
    rw [𝔤              (by norm_num : (0 : ℝ) ≤ 1)] at hy_mem
    have hy0 : 0 ≤ y := hy_mem.1.le
    have hy1 : y < 1 := lt_of_le_of_ne hy_mem.2 hy
    have hfl : ⌊y⌋ = 0 := 𝔱.mpr                     ⟨hy0, hy1⟩
    simp [psi, 𝓜        , hfl]
  rw [hae]
  have hsub : ∫ y in (0 : ℝ)..1, psi y * fejer H (u - y) =
      ∫ t in (u - 1)..u, psi (u - t) * fejer H t := by
    have h := intervalIntegral.integral_comp_sub_left (fun t => psi t * fejer H (u - t)) u
      (a := u - 1) (b := u)
    have h1 : u - (u - 1) = 1 := by ring
    have h2 : u - u = 0 := by ring
    rw [h1, h2] at h
    have h3 : ∀ t : ℝ, psi (u - t) * fejer H (u - (u - t)) = psi (u - t) * fejer H t := by
      intro t; congr 2; ring
    simp_rw [h3] at h
    exact h.symm
  rw [hsub]
  -- Use 1-periodicity of f t := psi (u - t) * fejer H t to shift [u-1, u] to [-1/2, 1/2]
  let f : ℝ → ℝ := fun t => psi (u - t) * fejer H t
  have hf_per : ∀ t : ℝ, f (t + 1) = f t := by
    intro t
    dsimp [f]
    have h1 : psi (u - (t + 1)) = psi (u - t) := by
      dsimp [psi]
      rw [show u - (t + 1) = (u - t) + ((-1 : ℤ) : ℝ) by push_cast; ring, 𝔍                    ]
    have h2 : fejer H (t + 1) = fejer H t := by
      simpa using fejer_periodic H t 1
    rw [h1, h2]
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    have hpsi_m : Measurable (fun t : ℝ => psi (u - t)) := by
      unfold psi 𝓜        
      exact ((measurable_const.sub measurable_id).sub
        (measurable_from_top.comp (𝓳.comp                    (measurable_const.sub measurable_id)))).sub
        measurable_const
    have hfejer_m : Measurable (fejer H) := (fejer_continuous H).measurable
    have hbd : ∀ t : ℝ, ‖f t‖ ≤ ‖fejer H t‖ := by
      intro t
      dsimp only [f]
      rw [𝓀               , 𝓀               , abs_mul]
      have hpsi_le : |psi (u - t)| ≤ 1 := by
        rw [abs_le]
        dsimp [psi]
        constructor <;> linarith [𝓏                (u - t), 𝓐                (u - t)]
      nlinarith [abs_nonneg (fejer H t)]
    exact ((fejer_continuous H).intervalIntegrable a b).mono_fun (hpsi_m.mul hfejer_m).aestronglyMeasurable
      (Eventually.of_forall hbd)
  change ∫ t in (u - 1)..u, f t = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t
  by_cases hu_half : u ≤ 1 / 2
  · have h1 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (u - 1) (-1 / 2))
      (hf_int (-1 / 2) u)).symm
    have h2 : ∫ t in (u - 1)..(-1 / 2 : ℝ), f t = ∫ t in u..(1 / 2 : ℝ), f t := by
      have h := intervalIntegral.integral_comp_add_right f 1 (a := u - 1) (b := -1 / 2)
      simp_rw [hf_per] at h
      rw [show u - 1 + 1 = u by ring, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h
      exact h
    rw [h1, h2, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hf_int (-1 / 2) u) (hf_int u (1 / 2))
  · have h1 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (u - 1) (1 / 2))
      (hf_int (1 / 2) u)).symm
    have h2 : ∫ t in (1 / 2 : ℝ)..u, f t = ∫ t in (-1 / 2 : ℝ)..(u - 1), f t := by
      have h := intervalIntegral.integral_comp_add_right f 1 (a := -1 / 2) (b := u - 1)
      simp_rw [hf_per] at h
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, show u - 1 + 1 = u by ring] at h
      exact h.symm
    rw [h1, h2, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hf_int (-1 / 2) (u - 1)) (hf_int (u - 1) (1 / 2))

private lemma abs_psi_sub_smooth_le {L : ℕ} (hL : 1 ≤ L) (x : ℝ) :
    let H : ℕ := 2 ^ L
    |psi x - sawtoothSmooth H x| ≤
      (6 / (H : ℝ)) * ∑ r ∈ 𝒞            (L + 1), fejer (2 ^ r) x := by
  intro H
  have hH1 : 1 ≤ H := 𝓧              L 2 (by norm_num)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let u : ℝ := 𝓜         x
  have hu0 : 0 ≤ u := 𝓏                x
  have hu1 : u < 1 := 𝓐                x
  have hfejer_shift : ∀ m : ℕ, fejer m x = fejer m u := by
    intro m
    have h1 : x = u + (⌊x⌋ : ℝ) := (𝓺                   x).symm
    conv_lhs => rw [h1]
    exact fejer_periodic m u ⌊x⌋
  -- First show |psi x - sawtoothSmooth H x| ≤ 1 always
  have herr_eq : sawtoothSmooth H x - psi x =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (psi (x - t) - psi x) * fejer H t := by
    rw [sawtoothSmooth_eq_conv H x]
    have hconst : psi x = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), psi x * fejer H t := by
      rw [intervalIntegral.integral_const_mul, integral_fejer H, mul_one]
    conv_lhs => rw [hconst]
    have h1 : IntervalIntegrable (fun t => psi (x - t) * fejer H t) volume (-1 / 2) (1 / 2) := by
      have hpsi_m : Measurable (fun t : ℝ => psi (x - t)) := by
        unfold psi 𝓜        
        exact ((measurable_const.sub measurable_id).sub
          (measurable_from_top.comp (𝓳.comp                    (measurable_const.sub measurable_id)))).sub
          measurable_const
      exact ((fejer_continuous H).intervalIntegrable _ _).mono_fun
        (hpsi_m.mul (fejer_continuous H).measurable).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          dsimp only
          rw [𝓀               , 𝓀               , abs_mul]
          have : |psi (x - t)| ≤ 1 := by
            rw [abs_le]; dsimp [psi]
            constructor <;> linarith [𝓏                (x - t), 𝓐                (x - t)]
          nlinarith [abs_nonneg (fejer H t)])
    have h2 : IntervalIntegrable (fun t => psi x * fejer H t) volume (-1 / 2) (1 / 2) :=
      ((fejer_continuous H).intervalIntegrable _ _).const_mul _
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1; ext t; ring
  have hdiff_le1 : ∀ t : ℝ, |psi (x - t) - psi x| ≤ 1 := by
    intro t
    dsimp [psi]
    rw [abs_le]
    constructor <;> linarith [𝓏                (x - t), 𝓐                (x - t),
      𝓏                x, 𝓐                x]
  have hbd1 : |psi x - sawtoothSmooth H x| ≤ 1 := by
    rw [abs_sub_comm, herr_eq]
    calc |∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (psi (x - t) - psi x) * fejer H t|
        ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |(psi (x - t) - psi x) * fejer H t| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejer H t := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ((fejer_continuous H).intervalIntegrable _ _) ?_
          · have hpsi_m : Measurable (fun t : ℝ => |(psi (x - t) - psi x) * fejer H t|) := by
              unfold psi 𝓜        
              have hm1 : Measurable (fun t : ℝ => x - t - (⌊x - t⌋ : ℝ) - 1 / 2 - (x - (⌊x⌋ : ℝ) - 1 / 2)) :=
                (((measurable_const.sub measurable_id).sub
                  (measurable_from_top.comp (𝓳.comp                    (measurable_const.sub measurable_id)))).sub
                  measurable_const).sub measurable_const
              exact (hm1.mul (fejer_continuous H).measurable).abs
            exact ((fejer_continuous H).intervalIntegrable _ _).mono_fun hpsi_m.aestronglyMeasurable
              (Eventually.of_forall fun t => by
                dsimp only
                rw [𝓀               , abs_abs, abs_mul, abs_of_nonneg (fejer_nonneg hH1 t),
                  𝔒                   (fejer_nonneg hH1 t)]
                nlinarith [hdiff_le1 t, fejer_nonneg hH1 t])
          · intro t _
            rw [abs_mul, abs_of_nonneg (fejer_nonneg hH1 t)]
            nlinarith [hdiff_le1 t, fejer_nonneg hH1 t]
      _ = 1 := integral_fejer H
  let d : ℝ := min u (1 - u)
  have hd0 : 0 ≤ d := le_min hu0 (by linarith)
  have hd_half : d ≤ 1 / 2 := by
    by_cases h : u ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hfejer_d : ∀ m : ℕ, 1 ≤ m → d ≤ 1 / (2 * (m : ℝ)) → (m : ℝ) / 3 ≤ fejer m x := by
    intro m hm hdm
    rw [hfejer_shift m]
    by_cases hu_half : u ≤ 1 / 2
    · have hdu : d = u := min_eq_left (by linarith)
      rw [hdu] at hdm
      exact fejer_lower_bound hm (by rwa [abs_of_nonneg hu0])
    · have hdu : d = 1 - u := min_eq_right (by linarith)
      rw [hdu] at hdm
      have hper : fejer m u = fejer m (u - 1) := by
        have h := fejer_periodic m (u - 1) 1
        simpa [sub_add_cancel] using h
      rw [hper]
      apply fejer_lower_bound hm
      rw [abs_of_nonpos (by linarith)]; linarith
  by_cases hsmall : d ≤ 1 / (2 * (H : ℝ))
  · have hterm : (H : ℝ) / 3 ≤ fejer (2 ^ L) x := hfejer_d H hH1 hsmall
    have hsum_ge : fejer (2 ^ L) x ≤ ∑ r ∈ 𝒞            (L + 1), fejer (2 ^ r) x :=
      𝔬                    (fun r _ => fejer_nonneg (𝓧              r 2 (by norm_num)) x)
        (𝒦.mpr                (Nat.lt_succ_self L))
    have h2 : 2 ≤ (6 / (H : ℝ)) * ∑ r ∈ 𝒞            (L + 1), fejer (2 ^ r) x := by
      have hmul : (6 / (H : ℝ)) * ((H : ℝ) / 3) = 2 := by field_simp [hH_pos.ne']; ring
      have := mul_le_mul_of_nonneg_left (hterm.trans hsum_ge) (by positivity : (0 : ℝ) ≤ 6 / (H : ℝ))
      linarith
    linarith
  · push Not at hsmall
    have hd_pos : 0 < d := lt_trans (by positivity) hsmall
    have hbd_d : |psi x - sawtoothSmooth H x| ≤ 1 / (2 * (H : ℝ) * d) := by
      rw [abs_sub_comm, herr_eq]
      let g : ℝ → ℝ := fun t => (psi (x - t) - psi x) * fejer H t
      have hgm : Measurable g := by
        unfold g psi 𝓜        
        have hm1 : Measurable (fun t : ℝ => x - t - (⌊x - t⌋ : ℝ) - 1 / 2 - (x - (⌊x⌋ : ℝ) - 1 / 2)) :=
          (((measurable_const.sub measurable_id).sub
            (measurable_from_top.comp (𝓳.comp                    (measurable_const.sub measurable_id)))).sub
            measurable_const).sub measurable_const
        exact hm1.mul (fejer_continuous H).measurable
      have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
        intro a b
        exact ((fejer_continuous H).intervalIntegrable a b).mono_fun hgm.aestronglyMeasurable
          (Eventually.of_forall fun t => by
            dsimp only [g]; rw [𝓀               , 𝓀               , abs_mul]
            nlinarith [hdiff_le1 t, abs_nonneg (fejer H t)])
      have hsplit : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g t =
          (∫ t in (-1 / 2 : ℝ)..(-d), g t) + (∫ t in (-d)..d, g t) + (∫ t in d..(1 / 2 : ℝ), g t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hg_int (-1 / 2) (-d)) (hg_int (-d) d),
          intervalIntegral.integral_add_adjacent_intervals (hg_int (-1 / 2) d) (hg_int d (1 / 2))]
      have hmid0 : ∫ t in (-d)..d, g t = 0 := by
        have hae : ∫ t in (-d)..d, g t = ∫ t in (-d)..d, (-t) * fejer H t := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -d ∧ t ≠ d := by
            have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ -d := by rw [ae_iff]; simp
            have h2 : ∀ᵐ t : ℝ ∂volume, t ≠ d := by rw [ae_iff]; simp
            exact h1.and h2
          filter_upwards [hne] with t ⟨ht1, ht2⟩ ht_mem
          rw [𝔤              (by linarith : -d ≤ d)] at ht_mem
          have hlt1 : -d < t := ht_mem.1
          have hlt2 : t < d := lt_of_le_of_ne ht_mem.2 ht2
          have hu_t0 : 0 < u - t := by linarith [min_le_left u (1 - u)]
          have hu_t1 : u - t < 1 := by linarith [min_le_right u (1 - u)]
          have hpsi_eq : psi (x - t) - psi x = -t := by
            have h1 : psi (x - t) = psi (u - t) := by
              dsimp only [psi, u]
              rw [show x - t = (𝓜         x - t) + (⌊x⌋ : ℝ) by linarith [𝓺                   x],
                𝔍                    ]
            have h2 : psi x = u - 1 / 2 := rfl
            have hfl : ⌊u - t⌋ = 0 := 𝔱.mpr                     ⟨hu_t0.le, hu_t1⟩
            rw [h1, h2]; dsimp only [psi, 𝓜        ]; rw [hfl]; simp
          dsimp [g]; rw [hpsi_eq]
        rw [hae]
        have hodd : ∫ t in (-d)..d, (-t) * fejer H t = -(∫ t in (-d)..d, (-t) * fejer H t) := by
          have h := intervalIntegral.integral_comp_neg (fun t => (-t) * fejer H t) (a := -d) (b := d)
          rw [neg_neg] at h
          have hneg : ∀ t : ℝ, (-(-t)) * fejer H (-t) = -((-t) * fejer H t) := by
            intro t; rw [fejer_neg]; ring
          simp_rw [hneg] at h
          rw [intervalIntegral.integral_neg] at h
          exact h.symm
        linarith
      have hinv_cont : ContinuousOn (fun t : ℝ => 1 / (4 * (H : ℝ) * t ^ 2)) (𝔁        d (1 / 2 : ℝ)) := by
        intro t ht
        rw [𝔐              hd_half] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hd_pos ht.1
        have hden_ne : 4 * (H : ℝ) * t ^ 2 ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero 2 ht0.ne')
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hden_ne).continuousWithinAt
      have hinv_int : ∫ t in d..(1 / 2 : ℝ), 1 / (4 * (H : ℝ) * t ^ 2) ≤ 1 / (4 * (H : ℝ) * d) := by
        have hderiv : ∀ t ∈ 𝔁        d (1 / 2 : ℝ),
            HasDerivAt (fun s : ℝ => -(1 / (4 * (H : ℝ) * s))) (1 / (4 * (H : ℝ) * t ^ 2)) t := by
          intro t ht
          rw [𝔐              hd_half] at ht
          have ht0 : t ≠ 0 := (lt_of_lt_of_le hd_pos ht.1).ne'
          have hne4 : 4 * (H : ℝ) * t ≠ 0 := mul_ne_zero (by positivity) ht0
          have hd0 : HasDerivAt (fun s : ℝ => 4 * (H : ℝ) * s) (4 * (H : ℝ) * 1) t :=
            (hasDerivAt_id t).const_mul (4 * (H : ℝ))
          have hd1 : HasDerivAt (fun s : ℝ => 1 / (4 * (H : ℝ) * s))
              ((0 * (4 * (H : ℝ) * t) - 1 * (4 * (H : ℝ) * 1)) / (4 * (H : ℝ) * t) ^ 2) t :=
            (hasDerivAt_const t (1 : ℝ)).div hd0 hne4
          have h2 := hd1.neg
          have hsimp : -((0 * (4 * (H : ℝ) * t) - 1 * (4 * (H : ℝ) * 1)) / (4 * (H : ℝ) * t) ^ 2) =
              1 / (4 * (H : ℝ) * t ^ 2) := by
            field_simp [hH_pos.ne', ht0]; ring
          rwa [hsimp] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv_cont.intervalIntegrable]
        have hpos : 0 ≤ 1 / (4 * (H : ℝ) * (1 / 2)) := by positivity
        linarith
      have hright_bd : |∫ t in d..(1 / 2 : ℝ), g t| ≤ 1 / (4 * (H : ℝ) * d) := by
        calc |∫ t in d..(1 / 2 : ℝ), g t|
            ≤ ∫ t in d..(1 / 2 : ℝ), |g t| := intervalIntegral.abs_integral_le_integral_abs hd_half
          _ ≤ ∫ t in d..(1 / 2 : ℝ), 1 / (4 * (H : ℝ) * t ^ 2) := by
              refine intervalIntegral.integral_mono_on hd_half (hg_int d (1 / 2)).abs hinv_cont.intervalIntegrable ?_
              intro t ht
              dsimp [g]
              rw [abs_mul, abs_of_nonneg (fejer_nonneg hH1 t)]
              have ht0 : 0 < |t| := by rw [abs_of_pos (lt_of_lt_of_le hd_pos ht.1)]; exact lt_of_lt_of_le hd_pos ht.1
              have ht1 : |t| ≤ 1 / 2 := by rw [abs_of_pos (lt_of_lt_of_le hd_pos ht.1)]; exact ht.2
              have hf := fejer_upper_bound hH1 ht0 ht1
              nlinarith [hdiff_le1 t, fejer_nonneg hH1 t]
          _ ≤ 1 / (4 * (H : ℝ) * d) := hinv_int
      have hleft_bd : |∫ t in (-1 / 2 : ℝ)..(-d), g t| ≤ 1 / (4 * (H : ℝ) * d) := by
        have hneg_eq : ∫ t in (-1 / 2 : ℝ)..(-d), |g t| = ∫ t in d..(1 / 2 : ℝ), |g (-t)| := by
          have h := intervalIntegral.integral_comp_neg (fun t => |g t|) (a := d) (b := 1 / 2)
          rw [show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring] at h
          exact h.symm
        have hneg_int : IntervalIntegrable (fun t => |g (-t)|) volume d (1 / 2) := by
          exact ((fejer_continuous H).intervalIntegrable d (1 / 2)).mono_fun
            (hgm.comp measurable_neg).abs.aestronglyMeasurable
            (Eventually.of_forall fun t => by
              dsimp only [g]
              rw [𝓀               , abs_abs, 𝓀               , abs_mul, fejer_neg]
              nlinarith [hdiff_le1 (-t), abs_nonneg (fejer H t)])
        calc |∫ t in (-1 / 2 : ℝ)..(-d), g t|
            ≤ ∫ t in (-1 / 2 : ℝ)..(-d), |g t| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
          _ = ∫ t in d..(1 / 2 : ℝ), |g (-t)| := hneg_eq
          _ ≤ ∫ t in d..(1 / 2 : ℝ), 1 / (4 * (H : ℝ) * t ^ 2) := by
              refine intervalIntegral.integral_mono_on hd_half hneg_int hinv_cont.intervalIntegrable ?_
              intro t ht
              dsimp [g]
              rw [abs_mul, fejer_neg, abs_of_nonneg (fejer_nonneg hH1 t)]
              have ht0 : 0 < |t| := by rw [abs_of_pos (lt_of_lt_of_le hd_pos ht.1)]; exact lt_of_lt_of_le hd_pos ht.1
              have ht1 : |t| ≤ 1 / 2 := by rw [abs_of_pos (lt_of_lt_of_le hd_pos ht.1)]; exact ht.2
              have hf := fejer_upper_bound hH1 ht0 ht1
              nlinarith [hdiff_le1 (-t), fejer_nonneg hH1 t]
          _ ≤ 1 / (4 * (H : ℝ) * d) := hinv_int
      rw [hsplit, hmid0, add_zero]
      have htri := abs_add_le (∫ t in (-1 / 2 : ℝ)..(-d), g t) (∫ t in d..(1 / 2 : ℝ), g t)
      have hsum_eq : 1 / (4 * (H : ℝ) * d) + 1 / (4 * (H : ℝ) * d) = 1 / (2 * (H : ℝ) * d) := by
        field_simp [hH_pos.ne', hd_pos.ne']; ring
      linarith
    -- Find r ∈ {0, ..., L - 1} with 1 / (2^(r+2)) < d ≤ 1 / (2^(r+1))
    have hex_r : ∃ r : ℕ, r < L ∧ 1 / ((2 ^ (r + 2) : ℕ) : ℝ) < d ∧ d ≤ 1 / (2 * ((2 ^ r : ℕ) : ℝ)) := by
      -- Pick largest r < L with d ≤ 1 / (2 * 2^r), i.e. 2^(r+1) ≤ 1/d
      let S := (𝒞            L).filter (fun r => d ≤ 1 / (2 * ((2 ^ r : ℕ) : ℝ)))
      have h0_mem : 0 ∈ S := by
        simp only [S, 𝒪                , 𝒦               , pow_zero, Nat.cast_one, mul_one]
        exact ⟨by omega, hd_half⟩
      have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
      let r := S.max' hS_ne
      have hr_mem : r ∈ S := 𝔡               S hS_ne
      have hr_lt : r < L := (𝒦.mp                (𝒪.mp                 hr_mem).1)
      have hr_le : d ≤ 1 / (2 * ((2 ^ r : ℕ) : ℝ)) := (𝒪.mp                 hr_mem).2
      refine ⟨r, hr_lt, ?_, hr_le⟩
      by_cases hr1 : r + 1 < L
      · have hnot : r + 1 ∉ S := fun hm => by
          have := 𝔣              S (r + 1) hm
          omega
        simp only [S, 𝒪                , 𝒦               , not_and, not_le] at hnot
        have hgt := hnot hr1
        have heq : 2 * ((2 ^ (r + 1) : ℕ) : ℝ) = ((2 ^ (r + 2) : ℕ) : ℝ) := by
          rw [pow_succ, pow_succ]; push_cast; ring
        rwa [heq] at hgt
      · have hr_eq : r + 1 = L := by omega
        have heq : 2 * (H : ℝ) = ((2 ^ (r + 2) : ℕ) : ℝ) := by
          dsimp [H]; rw [← hr_eq, pow_succ]; push_cast; ring
        rw [← heq]; exact hsmall
    obtain ⟨r, hrL, hd_gt, hd_le⟩ := hex_r
    have hterm : ((2 ^ r : ℕ) : ℝ) / 3 ≤ fejer (2 ^ r) x :=
      hfejer_d (2 ^ r) (𝓧              r 2 (by norm_num)) hd_le
    have hsum_ge : fejer (2 ^ r) x ≤ ∑ k ∈ 𝒞            (L + 1), fejer (2 ^ k) x :=
      𝔬                    (fun k _ => fejer_nonneg (𝓧              k 2 (by norm_num)) x)
        (𝒦.mpr                (by omega))
    have hinv_d : 1 / (2 * (H : ℝ) * d) ≤ (6 / (H : ℝ)) * (((2 ^ r : ℕ) : ℝ) / 3) := by
      have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hd_gt' : 1 / (4 * ((2 ^ r : ℕ) : ℝ)) < d := by
        have : ((2 ^ (r + 2) : ℕ) : ℝ) = 4 * ((2 ^ r : ℕ) : ℝ) := by
          rw [pow_succ, pow_succ]; push_cast; ring
        rwa [this] at hd_gt
      have h1 : 1 / d < 4 * ((2 ^ r : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hd_pos]
        have := (div_lt_iff₀ (show (0 : ℝ) < 4 * ((2 ^ r : ℕ) : ℝ) by positivity)).mp hd_gt'
        linarith
      have h2 : 1 / (2 * (H : ℝ) * d) = (1 / (2 * (H : ℝ))) * (1 / d) := by ring
      have h3 : (6 / (H : ℝ)) * (((2 ^ r : ℕ) : ℝ) / 3) = (1 / (2 * (H : ℝ))) * (4 * ((2 ^ r : ℕ) : ℝ)) := by
        field_simp [hH_pos.ne']; ring
      rw [h2, h3]
      exact (mul_le_mul_of_nonneg_left h1.le (by positivity))
    have h4 : (6 / (H : ℝ)) * (((2 ^ r : ℕ) : ℝ) / 3) ≤
        (6 / (H : ℝ)) * ∑ k ∈ 𝒞            (L + 1), fejer (2 ^ k) x :=
      mul_le_mul_of_nonneg_left (hterm.trans hsum_ge) (by positivity)
    linarith

private lemma erdos_turan_sawtooth {ι : Type*} (I : Finset ι) (f : ι → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    let H : ℕ := 2 ^ L
    |∑ j ∈ I, psi (f j)| ≤
      (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (I.card : ℝ) +
      13 * ((L + 1 : ℕ) : ℝ) * ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
  intro H
  have hH1 : 1 ≤ H := 𝓧              L 2 (by norm_num)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  -- Split |∑ psi(f j)| ≤ |∑ sawtoothSmooth H (f j)| + ∑ |psi (f j) - sawtoothSmooth H (f j)|
  have htri : |∑ j ∈ I, psi (f j)| ≤
      |∑ j ∈ I, sawtoothSmooth H (f j)| + ∑ j ∈ I, |psi (f j) - sawtoothSmooth H (f j)| := by
    have heq : ∑ j ∈ I, psi (f j) =
        (∑ j ∈ I, sawtoothSmooth H (f j)) + ∑ j ∈ I, (psi (f j) - sawtoothSmooth H (f j)) := by
      rw [← 𝓘                     ]; refine 𝒬                rfl fun _ _ => by ring
    rw [heq]
    have h1 := abs_add_le (∑ j ∈ I, sawtoothSmooth H (f j)) (∑ j ∈ I, (psi (f j) - sawtoothSmooth H (f j)))
    have h2 := 𝓡                         (fun j => psi (f j) - sawtoothSmooth H (f j)) I
    linarith
  -- Bound 1: |∑ sawtoothSmooth H (f j)| ≤ ∑_{h=1}^{H-1} (1 / (π h)) ‖∑ e(h f j)‖
  have hbd_smooth : |∑ j ∈ I, sawtoothSmooth H (f j)| ≤
      ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
    dsimp [sawtoothSmooth]
    rw [← 𝓁             , 𝓪              , abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have h1 : |∑ h ∈ 𝒥          1 H, ∑ j ∈ I,
          (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * f j) / (h : ℝ)| ≤
        ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
      refine (𝓡                         _ _).trans (𝒸                 fun h hh => ?_)
      have hh1 : 1 ≤ h := (𝒲.mp              hh).1
      have hhH : h < H := (𝒲.mp              hh).2
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
      have hfactor : ∑ j ∈ I, (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * f j) / (h : ℝ) =
          ((1 - (h : ℝ) / (H : ℝ)) / (h : ℝ)) * ∑ j ∈ I, 𝒯        (2 * Real.pi * (h : ℝ) * f j) := by
        rw [𝓁             ]; refine 𝒬                rfl fun j _ => by ring
      rw [hfactor, abs_mul]
      have hcoeff_nn : 0 ≤ 1 - (h : ℝ) / (H : ℝ) := by
        have : (h : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast hhH.le)
        linarith
      have hcoeff_le : |(1 - (h : ℝ) / (H : ℝ)) / (h : ℝ)| ≤ 1 / (h : ℝ) := by
        rw [abs_of_nonneg (div_nonneg hcoeff_nn hh_pos.le)]
        apply div_le_div_of_nonneg_right _ hh_pos.le
        have : 0 ≤ (h : ℝ) / (H : ℝ) := by positivity
        linarith
      have hsin_le : |∑ j ∈ I, 𝒯        (2 * Real.pi * (h : ℝ) * f j)| ≤ ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
        have him : ∑ j ∈ I, 𝒯        (2 * Real.pi * (h : ℝ) * f j) =
            (∑ j ∈ I, e ((h : ℝ) * f j)).im := by
          rw [𝕨             ]
          refine 𝒬                rfl fun j _ => ?_
          rw [e_im]; congr 1; ring
        rw [him]
        exact 𝕷                      _
      exact mul_le_mul hcoeff_le hsin_le (abs_nonneg _) (by positivity)
    have hpi : 1 / Real.pi ≤ 1 := (div_le_one 𝓍          ).mpr (by linarith [𝖆             ])
    calc (1 / Real.pi) * |∑ h ∈ 𝒥          1 H, ∑ j ∈ I,
            (1 - (h : ℝ) / (H : ℝ)) * 𝒯        (2 * Real.pi * (h : ℝ) * f j) / (h : ℝ)|
        ≤ 1 * ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
          mul_le_mul hpi h1 (abs_nonneg _) zero_le_one
      _ = ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := one_mul _
  -- Bound 2: ∑ |psi (f j) - sawtoothSmooth H (f j)| ≤ (6/H) ∑_{r=0}^L ∑_j fejer (2^r) (f j)
  have hbd_fejer : ∀ r : ℕ, r ≤ L →
      ∑ j ∈ I, fejer (2 ^ r) (f j) ≤
        (I.card : ℝ) + 2 * ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
    intro r hr
    dsimp [fejer]
    rw [𝓘                     , 𝓈               , nsmul_eq_mul, mul_one, ← 𝓁             , 𝓪              ]
    have hsub : 𝒥          1 (2 ^ r) ⊆ 𝒥          1 H := by
      intro h hh
      simp only [𝒲             ] at hh ⊢
      exact ⟨hh.1, lt_of_lt_of_le hh.2 (𝓱                    (by norm_num) hr)⟩
    have hsum_le : ∑ h ∈ 𝒥          (1 : ℕ) (2 ^ r), ∑ j ∈ I,
          (1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * f j) ≤
        ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
      calc ∑ h ∈ 𝒥          (1 : ℕ) (2 ^ r), ∑ j ∈ I,
            (1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ)) * 𝒱        (2 * Real.pi * (h : ℝ) * f j)
          ≤ ∑ h ∈ 𝒥          (1 : ℕ) (2 ^ r), ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
            refine 𝒸                 fun h hh => ?_
            rw [← 𝓁             ]
            have hh2r : h < 2 ^ r := (𝒲.mp              hh).2
            have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
            have hcoeff_nn : 0 ≤ 1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
              have : (h : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ 1 := (div_le_one h2r_pos).mpr (by exact_mod_cast hh2r.le)
              linarith
            have hcoeff_le1 : 1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ 1 := by
              have : 0 ≤ (h : ℝ) / ((2 ^ r : ℕ) : ℝ) := by positivity
              linarith
            have hcos_le : ∑ j ∈ I, 𝒱        (2 * Real.pi * (h : ℝ) * f j) ≤
                ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
              have hre : ∑ j ∈ I, 𝒱        (2 * Real.pi * (h : ℝ) * f j) =
                  (∑ j ∈ I, e ((h : ℝ) * f j)).re := by
                rw [𝓛             ]
                refine 𝒬                rfl fun j _ => ?_
                rw [e_re]; congr 1; ring
              rw [hre]
              exact 𝔑                  _
            calc (1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ)) * ∑ j ∈ I, 𝒱        (2 * Real.pi * (h : ℝ) * f j)
                ≤ (1 - (h : ℝ) / ((2 ^ r : ℕ) : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
                  mul_le_mul_of_nonneg_left hcos_le hcoeff_nn
              _ ≤ 1 * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
                  mul_le_mul_of_nonneg_right hcoeff_le1 (norm_nonneg _)
              _ = ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := one_mul _
        _ ≤ ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
            𝓗                                     hsub (fun _ _ _ => norm_nonneg _)
    linarith
  have hbd_rem : ∑ j ∈ I, |psi (f j) - sawtoothSmooth H (f j)| ≤
      (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (I.card : ℝ) +
      12 * ((L + 1 : ℕ) : ℝ) * ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
    have h1 : ∑ j ∈ I, |psi (f j) - sawtoothSmooth H (f j)| ≤
        (6 / (H : ℝ)) * ∑ r ∈ 𝒞            (L + 1), ∑ j ∈ I, fejer (2 ^ r) (f j) := by
      calc ∑ j ∈ I, |psi (f j) - sawtoothSmooth H (f j)|
          ≤ ∑ j ∈ I, (6 / (H : ℝ)) * ∑ r ∈ 𝒞            (L + 1), fejer (2 ^ r) (f j) :=
            𝒸                 fun j _ => abs_psi_sub_smooth_le hL (f j)
        _ = (6 / (H : ℝ)) * ∑ r ∈ 𝒞            (L + 1), ∑ j ∈ I, fejer (2 ^ r) (f j) := by
            rw [← 𝓁             , 𝓪              ]
    have h2 : ∑ r ∈ 𝒞            (L + 1), ∑ j ∈ I, fejer (2 ^ r) (f j) ≤
        ((L + 1 : ℕ) : ℝ) * ((I.card : ℝ) + 2 * ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) := by
      calc ∑ r ∈ 𝒞            (L + 1), ∑ j ∈ I, fejer (2 ^ r) (f j)
          ≤ ∑ _r ∈ 𝒞            (L + 1),
              ((I.card : ℝ) + 2 * ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) :=
            𝒸                 fun r hr => hbd_fejer r (Nat.lt_succ_iff.mp (𝒦.mp                hr))
        _ = ((L + 1 : ℕ) : ℝ) * ((I.card : ℝ) + 2 * ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) := by
            rw [𝓈               , 𝓖                , nsmul_eq_mul]
    have h3 : (1 / (H : ℝ)) * ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ ≤
        ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ := by
      rw [𝓁             ]
      refine 𝒸                 fun h hh => ?_
      have hh1 : 1 ≤ h := (𝒲.mp              hh).1
      have hhH : h < H := (𝒲.mp              hh).2
      have hdiv : 1 / (H : ℝ) ≤ 1 / (h : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast (show 0 < h by omega)) (by exact_mod_cast hhH.le)
      exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h5 : (6 / (H : ℝ)) * (((L + 1 : ℕ) : ℝ) *
        ((I.card : ℝ) + 2 * ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖)) =
        (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (I.card : ℝ) +
        12 * ((L + 1 : ℕ) : ℝ) * ((1 / (H : ℝ)) * ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) := by
      ring
    rw [h5] at h4
    have h6 : 12 * ((L + 1 : ℕ) : ℝ) * ((1 / (H : ℝ)) * ∑ h ∈ 𝒥          1 H, ‖∑ j ∈ I, e ((h : ℝ) * f j)‖) ≤
        12 * ((L + 1 : ℕ) : ℝ) * ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hL_ge1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by norm_cast; omega
  have hsum_nn : 0 ≤ ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * ‖∑ j ∈ I, e ((h : ℝ) * f j)‖ :=
    𝓬                 fun _ _ => by positivity
  nlinarith [htri, hbd_smooth, hbd_rem]

/-! ## Part 3: Kusmin-Landau and van der Corput 2nd & 3rd derivative tests -/

private lemma e_sub_one_inv_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (e t - 1)⁻¹ = (-(1 / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) * (𝒱        (Real.pi * t) / 𝒯        (Real.pi * t)) : ℝ) : ℂ) * I := by
  have hsin_pos : 0 < 𝒯        (Real.pi * t) :=
    𝓷                            (by positivity) (by nlinarith [𝓍          ])
  have hne : e t - 1 ≠ 0 := by
    rw [← norm_pos_iff, norm_e_sub_one]
    have : 0 < |𝒯        (Real.pi * t)| := abs_pos.mpr hsin_pos.ne'
    linarith
  rw [inv_eq_iff_eq_inv]
  apply eq_inv_of_mul_eq_one_left
  apply 𝕗          
  · have hre : (e t - 1).re = -2 * (𝒯        (Real.pi * t)) ^ 2 := by
      rw [sub_re, one_re, e_re, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, 𝕌                ]
      linarith [𝔅                      (Real.pi * t)]
    have him : (e t - 1).im = 2 * 𝒯        (Real.pi * t) * 𝒱        (Real.pi * t) := by
      rw [sub_im, one_im, sub_zero, e_im, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, 𝕐               ]
    simp only [mul_re, sub_re, sub_im, neg_re, neg_im, ofReal_re, ofReal_im, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, one_re, hre, him]
    have hsc := 𝔅                      (Real.pi * t)
    field_simp [hsin_pos.ne']
    linarith
  · have hre : (e t - 1).re = -2 * (𝒯        (Real.pi * t)) ^ 2 := by
      rw [sub_re, one_re, e_re, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, 𝕌                ]
      linarith [𝔅                      (Real.pi * t)]
    have him : (e t - 1).im = 2 * 𝒯        (Real.pi * t) * 𝒱        (Real.pi * t) := by
      rw [sub_im, one_im, sub_zero, e_im, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, 𝕐               ]
    simp only [mul_im, sub_re, sub_im, neg_re, neg_im, ofReal_re, ofReal_im, mul_re, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, one_im, hre, him]
    field_simp [hsin_pos.ne']
    ring

private lemma cos_div_sin_antitone {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) :
    𝒱        (Real.pi * t) / 𝒯        (Real.pi * t) ≤ 𝒱        (Real.pi * s) / 𝒯        (Real.pi * s) := by
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have hss : 0 < 𝒯        (Real.pi * s) :=
    𝓷                            (by positivity) (by nlinarith [𝓍          ])
  have hst' : 0 < 𝒯        (Real.pi * t) :=
    𝓷                            (by positivity) (by nlinarith [𝓍          ])
  rw [div_le_div_iff₀ hst' hss]
  have hsub : 𝒱        (Real.pi * s) * 𝒯        (Real.pi * t) -
      𝒱        (Real.pi * t) * 𝒯        (Real.pi * s) = 𝒯        (Real.pi * (t - s)) := by
    rw [show Real.pi * (t - s) = Real.pi * t - Real.pi * s by ring, 𝖌           ]
    ring
  have hnn : 0 ≤ 𝒯        (Real.pi * (t - s)) :=
    𝖏                                  (by nlinarith [𝓍          ]) (by nlinarith [𝓍          ])
  linarith

private lemma kusmin_landau_mono (g : ℕ → ℝ) (a N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (m : ℤ)
    (hmono : ∀ j : ℕ, j + 2 < N →
      g (a + j + 1) - g (a + j) ≤ g (a + j + 2) - g (a + j + 1))
    (hbound : ∀ j : ℕ, j + 1 < N →
      (m : ℝ) + δ ≤ g (a + j + 1) - g (a + j) ∧ g (a + j + 1) - g (a + j) ≤ (m : ℝ) + 1 - δ) :
    ‖∑ j ∈ 𝒞            N, e (g (a + j))‖ ≤ 2 / δ := by
  by_cases hN2 : N ≤ 2
  · calc ‖∑ j ∈ 𝒞            N, e (g (a + j))‖
        ≤ ∑ j ∈ 𝒞            N, ‖e (g (a + j))‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [norm_e]
      _ ≤ 2 := by exact_mod_cast hN2
      _ ≤ 2 / δ := by
          rw [le_div_iff₀ hδ0]
          nlinarith
  · push Not at hN2
    let u : ℕ → ℂ := fun j => e (g (a + j))
    let Δ : ℕ → ℝ := fun j => g (a + j + 1) - g (a + j) - (m : ℝ)
    let w : ℕ → ℂ := fun j => (e (Δ j) - 1)⁻¹
    have hΔ_bd : ∀ j : ℕ, j + 1 < N → δ ≤ Δ j ∧ Δ j ≤ 1 - δ := by
      intro j hj
      have h := hbound j hj
      dsimp [Δ]; constructor <;> linarith
    have hΔ_sin : ∀ j : ℕ, j + 1 < N → 2 * δ ≤ 𝒯        (Real.pi * Δ j) := by
      intro j hj
      obtain ⟨h1, h2⟩ := hΔ_bd j hj
      by_cases hhalf : Δ j ≤ 1 / 2
      · have h := 𝔈               (show 0 ≤ Real.pi * Δ j by nlinarith [𝓍          ])
          (by nlinarith [𝓍          ])
        have hsimp : 2 / Real.pi * (Real.pi * Δ j) = 2 * Δ j := by field_simp [Real.pi_ne_zero]
        linarith
      · have h := 𝔈               (show 0 ≤ Real.pi * (1 - Δ j) by nlinarith [𝓍          ])
          (by nlinarith [𝓍          ])
        have hsimp : 2 / Real.pi * (Real.pi * (1 - Δ j)) = 2 * (1 - Δ j) := by field_simp [Real.pi_ne_zero]
        have hsin : 𝒯        (Real.pi * (1 - Δ j)) = 𝒯        (Real.pi * Δ j) := by
          rw [show Real.pi * (1 - Δ j) = Real.pi - Real.pi * Δ j by ring, 𝖎              ]
        linarith
    have hw_norm : ∀ j : ℕ, j + 1 < N → ‖w j‖ ≤ 1 / (4 * δ) := by
      intro j hj
      have hs := hΔ_sin j hj
      dsimp [w]
      rw [norm_inv, norm_e_sub_one, abs_of_pos (by linarith)]
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcot_abs : ∀ j : ℕ, j + 1 < N →
        |𝒱        (Real.pi * Δ j) / 𝒯        (Real.pi * Δ j)| ≤ 1 / (2 * δ) := by
      intro j hj
      have hs := hΔ_sin j hj
      have hs_pos : 0 < 𝒯        (Real.pi * Δ j) := by linarith
      rw [abs_div, abs_of_pos hs_pos]
      calc |𝒱        (Real.pi * Δ j)| / 𝒯        (Real.pi * Δ j)
          ≤ 1 / 𝒯        (Real.pi * Δ j) := div_le_div_of_nonneg_right (𝖛                   _) hs_pos.le
        _ ≤ 1 / (2 * δ) := one_div_le_one_div_of_le (by positivity) hs
    have hu_step : ∀ j : ℕ, j + 1 < N → u j = w j * (u (j + 1) - u j) := by
      intro j hj
      have hs := hΔ_sin j hj
      have hne : e (Δ j) - 1 ≠ 0 := by
        rw [← norm_pos_iff, norm_e_sub_one, abs_of_pos (by linarith)]; linarith
      have hdiff : u (j + 1) - u j = u j * (e (Δ j) - 1) := by
        dsimp [u, Δ]
        have h1 : g (a + (j + 1)) = g (a + j) + (g (a + j + 1) - g (a + j) - (m : ℝ)) + (m : ℝ) := by
          rw [show a + (j + 1) = a + j + 1 by omega]; ring
        rw [h1, e_add_int, e_add]
        ring
      rw [hdiff, show w j * (u j * (e (Δ j) - 1)) = u j * (w j * (e (Δ j) - 1)) by ring]
      dsimp [w]
      rw [inv_mul_cancel₀ hne, mul_one]
    have hsbp : ∀ K : ℕ, 1 ≤ K → K < N →
        ∑ j ∈ 𝒞            K, u j =
          w (K - 1) * u K - w 0 * u 0 - ∑ j ∈ 𝒞            (K - 1), (w (j + 1) - w j) * u (j + 1) := by
      intro K hK1 hKN
      induction K with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          rw [𝔊                   , 𝓾                 , 𝕿                , 𝕾               , sub_zero]
          have hstep0 := hu_step 0 (by omega)
          linear_combination hstep0
        · have hk1 : 1 ≤ k := by omega
          rw [𝒿                    , ih hk1 (by omega)]
          have hsub : k + 1 - 1 = k := by omega
          have hstep := hu_step k (by omega)
          have hrk : 𝒞            k = insert (k - 1) (𝒞            (k - 1)) := by
            have : k = (k - 1) + 1 := by omega
            conv_lhs => rw [this, 𝖀                   ]
          rw [hsub, hrk, 𝕁                 (𝖁                       )]
          have hk_eq : k - 1 + 1 = k := by omega
          rw [hk_eq]
          linear_combination hstep
    have hsplit_last : ∑ j ∈ 𝒞            N, u j = (∑ j ∈ 𝒞            (N - 1), u j) + u (N - 1) := by
      have : N = (N - 1) + 1 := by omega
      conv_lhs => rw [this, 𝒿                    ]
    rw [show ∑ j ∈ 𝒞            N, e (g (a + j)) = ∑ j ∈ 𝒞            N, u j from rfl,
      hsplit_last, hsbp (N - 1) (by omega) (by omega)]
    -- Telescope ∑ ‖w (j+1) - w j‖
    have hdw_sum : ∑ j ∈ 𝒞            (N - 2), ‖w (j + 1) - w j‖ ≤ 1 / (2 * δ) := by
      have hterm : ∀ j ∈ 𝒞            (N - 2),
          ‖w (j + 1) - w j‖ =
            (1 / 2 : ℝ) * (𝒱        (Real.pi * Δ j) / 𝒯        (Real.pi * Δ j) -
              𝒱        (Real.pi * Δ (j + 1)) / 𝒯        (Real.pi * Δ (j + 1))) := by
        intro j hj
        have hj2 : j + 2 < N := by rw [𝒦               ] at hj; omega
        obtain ⟨h1a, h1b⟩ := hΔ_bd j (by omega)
        obtain ⟨h2a, h2b⟩ := hΔ_bd (j + 1) (by omega)
        have hw1 := e_sub_one_inv_eq (by linarith : 0 < Δ j) (by linarith : Δ j < 1)
        have hw2 := e_sub_one_inv_eq (by linarith : 0 < Δ (j + 1)) (by linarith : Δ (j + 1) < 1)
        have hdiff_w : w (j + 1) - w j =
            (((1 / 2 : ℝ) * (𝒱        (Real.pi * Δ j) / 𝒯        (Real.pi * Δ j) -
              𝒱        (Real.pi * Δ (j + 1)) / 𝒯        (Real.pi * Δ (j + 1))) : ℝ) : ℂ) * I := by
          dsimp [w]; rw [hw1, hw2]; push_cast; ring
        rw [hdiff_w, norm_mul, 𝕏             , mul_one, 𝔶                , 𝓀               ]
        have hΔ_le : Δ j ≤ Δ (j + 1) := by
          dsimp [Δ]
          have h := hmono j hj2
          rw [show a + (j + 1) + 1 = a + j + 2 by omega, show a + (j + 1) = a + j + 1 by omega]
          linarith
        have hcot_le := cos_div_sin_antitone (by linarith : 0 < Δ j) hΔ_le (by linarith : Δ (j + 1) < 1)
        exact abs_of_nonneg (by linarith)
      rw [𝒬                rfl hterm, ← 𝓁             ]
      have htele : ∀ K : ℕ, ∑ j ∈ 𝒞            K,
          (𝒱        (Real.pi * Δ j) / 𝒯        (Real.pi * Δ j) -
            𝒱        (Real.pi * Δ (j + 1)) / 𝒯        (Real.pi * Δ (j + 1))) =
          𝒱        (Real.pi * Δ 0) / 𝒯        (Real.pi * Δ 0) -
            𝒱        (Real.pi * Δ K) / 𝒯        (Real.pi * Δ K) := by
        intro K
        induction K with
        | zero => simp
        | succ k ih => rw [𝒿                    , ih]; ring
      rw [htele (N - 2)]
      have h0 := hcot_abs 0 (by omega)
      have hN := hcot_abs (N - 2) (by omega)
      linarith [(abs_le.mp h0).2, (abs_le.mp hN).1]
    have hnorm_sum : ‖∑ j ∈ 𝒞            (N - 1 - 1), (w (j + 1) - w j) * u (j + 1)‖ ≤ 1 / (2 * δ) := by
      have h1 : N - 1 - 1 = N - 2 := by omega
      rw [h1]
      calc ‖∑ j ∈ 𝒞            (N - 2), (w (j + 1) - w j) * u (j + 1)‖
          ≤ ∑ j ∈ 𝒞            (N - 2), ‖(w (j + 1) - w j) * u (j + 1)‖ := norm_sum_le _ _
        _ = ∑ j ∈ 𝒞            (N - 2), ‖w (j + 1) - w j‖ := by
            refine 𝒬                rfl fun j _ => ?_
            rw [norm_mul, norm_e, mul_one]
        _ ≤ 1 / (2 * δ) := hdw_sum
    have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := fun k => norm_e _
    have htri1 := norm_add_le
      (w (N - 1 - 1) * u (N - 1) - w 0 * u 0 - ∑ j ∈ 𝒞            (N - 1 - 1), (w (j + 1) - w j) * u (j + 1))
      (u (N - 1))
    have htri2 := norm_sub_le (w (N - 1 - 1) * u (N - 1) - w 0 * u 0)
      (∑ j ∈ 𝒞            (N - 1 - 1), (w (j + 1) - w j) * u (j + 1))
    have htri3 := norm_sub_le (w (N - 1 - 1) * u (N - 1)) (w 0 * u 0)
    have hw_end : ‖w (N - 1 - 1) * u (N - 1)‖ ≤ 1 / (4 * δ) := by
      rw [norm_mul, hu_norm, mul_one]; exact hw_norm (N - 1 - 1) (by omega)
    have hw_start : ‖w 0 * u 0‖ ≤ 1 / (4 * δ) := by
      rw [norm_mul, hu_norm, mul_one]; exact hw_norm 0 (by omega)
    have h1_le : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have halg : 1 / (4 * δ) + 1 / (4 * δ) + 1 / (2 * δ) = 1 / δ := by field_simp [hδ0.ne']; ring
    have halg2 : 1 / δ + 1 / δ = 2 / δ := by ring
    linarith [hu_norm (N - 1)]

private lemma vdc_second_diff_pos (g : ℕ → ℝ) (a N : ℕ) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 1 ≤ A)
    (hdiff : ∀ j : ℕ, j + 2 < N →
      lam ≤ (g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j)) ∧
      (g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j)) ≤ A * lam) :
    ‖∑ j ∈ 𝒞            N, e (g (a + j))‖ ≤ 6 * A * (N : ℝ) * 𝒜         lam + 11 / 𝒜         lam := by
  have hsq_pos : 0 < 𝒜         lam := 𝓋.mpr             hlam
  by_cases hN2 : N ≤ 2
  · by_cases hbig : 1 / 16 ≤ lam
    · have hsq_ge : 1 / 4 ≤ 𝒜         lam := by
        rw [← 𝓌            (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact 𝒹                 (by norm_num; linarith)
      calc ‖∑ j ∈ 𝒞            N, e (g (a + j))‖
          ≤ ∑ j ∈ 𝒞            N, ‖e (g (a + j))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp [norm_e]
        _ ≤ 6 * A * (N : ℝ) * 𝒜         lam + 11 / 𝒜         lam := by
            have h0 : 1 ≤ 6 * A * 𝒜         lam := by nlinarith
            have h1 : (N : ℝ) ≤ 6 * A * (N : ℝ) * 𝒜         lam := by
              nlinarith [𝓅               (α := ℝ) N]
            linarith [show (0 : ℝ) < 11 / 𝒜         lam by positivity]
    · have hsq_le : 𝒜         lam ≤ 1 / 4 := by
        rw [𝓥                 (by norm_num)]; linarith
      have h11 : 2 ≤ 11 / 𝒜         lam := by
        rw [le_div_iff₀ hsq_pos]; linarith
      calc ‖∑ j ∈ 𝒞            N, e (g (a + j))‖
          ≤ ∑ j ∈ 𝒞            N, ‖e (g (a + j))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp [norm_e]
        _ ≤ 2 := by exact_mod_cast hN2
        _ ≤ 6 * A * (N : ℝ) * 𝒜         lam + 11 / 𝒜         lam := by
            linarith [show (0 : ℝ) ≤ 6 * A * (N : ℝ) * 𝒜         lam by positivity]
  · push Not at hN2
    by_cases hbig : 1 / 16 ≤ lam
    · have hsq_ge : 1 / 4 ≤ 𝒜         lam := by
        rw [← 𝓌            (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact 𝒹                 (by norm_num; linarith)
      calc ‖∑ j ∈ 𝒞            N, e (g (a + j))‖
          ≤ ∑ j ∈ 𝒞            N, ‖e (g (a + j))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp [norm_e]
        _ ≤ 6 * A * (N : ℝ) * 𝒜         lam + 11 / 𝒜         lam := by
            have h0 : 1 ≤ 6 * A * 𝒜         lam := by nlinarith
            have h1 : (N : ℝ) ≤ 6 * A * (N : ℝ) * 𝒜         lam := by
              nlinarith [𝓅               (α := ℝ) N]
            linarith [show (0 : ℝ) < 11 / 𝒜         lam by positivity]
    · push Not at hbig
      let δ : ℝ := 𝒜         lam
      have hδ_pos : 0 < δ := hsq_pos
      have hδ_lt : δ < 1 / 4 := by
        dsimp [δ]; rw [𝖊             (by norm_num)]; linarith
      let Δ : ℕ → ℝ := fun j => g (a + j + 1) - g (a + j)
      have hΔ_step : ∀ j : ℕ, j + 2 < N → lam ≤ Δ (j + 1) - Δ j ∧ Δ (j + 1) - Δ j ≤ A * lam := by
        intro j hj
        have h := hdiff j hj
        dsimp [Δ]
        rw [show a + (j + 1) + 1 = a + j + 2 by omega, show a + (j + 1) = a + j + 1 by omega]
        exact h
      have hΔ_lin : ∀ i j : ℕ, i ≤ j → j + 1 < N →
          ((j - i : ℕ) : ℝ) * lam ≤ Δ j - Δ i ∧ Δ j - Δ i ≤ ((j - i : ℕ) : ℝ) * (A * lam) := by
        intro i j hij hjN
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
        rw [Nat.add_sub_cancel_left]
        induction k with
        | zero => simp
        | succ k ih =>
          obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
          obtain ⟨s1, s2⟩ := hΔ_step (i + k) (by omega)
          have heq : Δ (i + (k + 1)) - Δ i = (Δ (i + k + 1) - Δ (i + k)) + (Δ (i + k) - Δ i) := by
            rw [show i + (k + 1) = i + k + 1 by omega]; ring
          rw [heq]
          push_cast
          constructor <;> nlinarith
      let m₀ : ℤ := ⌊Δ 0⌋
      let m₁ : ℤ := ⌊Δ (N - 2)⌋
      have hm₀₁ : m₀ ≤ m₁ := 𝔥              (by
        have h := (hΔ_lin 0 (N - 2) (𝔸           _) (by omega)).1
        have hnn : 0 ≤ ((N - 2 - 0 : ℕ) : ℝ) * lam := by positivity
        linarith)
      -- Split off last element j = N - 1, then partition range (N - 1) by ⌊Δ j⌋ ∈ Icc m₀ m₁
      have hsplit_last : ∑ j ∈ 𝒞            N, e (g (a + j)) =
          (∑ j ∈ 𝒞            (N - 1), e (g (a + j))) + e (g (a + (N - 1))) := by
        have : N = (N - 1) + 1 := by omega
        conv_lhs => rw [this, 𝒿                    ]
      have hpart : ∑ j ∈ 𝒞            (N - 1), e (g (a + j)) =
          ∑ m ∈ 𝒢          m₀ m₁,
            ∑ j ∈ (𝒞            (N - 1)).filter (fun j => ⌊Δ j⌋ = m), e (g (a + j)) := by
        rw [← 𝕼                               (g := fun j => ⌊Δ j⌋)]
        intro j hj
        have hj1 : j + 1 < N := by rw [𝒦               ] at hj; omega
        rw [𝒵             ]
        constructor
        · exact 𝔥              (by
            have h := (hΔ_lin 0 j (𝔸           _) hj1).1
            have : 0 ≤ ((j - 0 : ℕ) : ℝ) * lam := by positivity
            linarith)
        · exact 𝔥              (by
            have h := (hΔ_lin j (N - 2) (by omega) (by omega)).1
            have : 0 ≤ ((N - 2 - j : ℕ) : ℝ) * lam := by positivity
            linarith)
      -- Bound each fiber m ∈ Icc m₀ m₁ by 2/δ + 2*(δ/lam + 1)
      have hfiber_bd : ∀ m ∈ 𝒢          m₀ m₁,
          ‖∑ j ∈ (𝒞            (N - 1)).filter (fun j => ⌊Δ j⌋ = m), e (g (a + j))‖ ≤
            2 / δ + 2 * (δ / lam + 1) := by
        intro m _
        let Fm := (𝒞            (N - 1)).filter (fun j => ⌊Δ j⌋ = m)
        let Lm := Fm.filter (fun j => Δ j < (m : ℝ) + δ)
        let Mm := Fm.filter (fun j => (m : ℝ) + δ ≤ Δ j ∧ Δ j ≤ (m : ℝ) + 1 - δ)
        let Rm := Fm.filter (fun j => (m : ℝ) + 1 - δ < Δ j)
        have hF_split : ∑ j ∈ Fm, e (g (a + j)) =
            (∑ j ∈ Lm, e (g (a + j))) + (∑ j ∈ Mm, e (g (a + j))) + (∑ j ∈ Rm, e (g (a + j))) := by
          have hd1 : Disjoint Lm Mm := by
            rw [𝓓                   ]; intro j h1 h2
            have a1 := (𝒪.mp                 h1).2
            have a2 := (𝒪.mp                 h2).2
            linarith
          have hd2 : Disjoint (Lm ∪ Mm) Rm := by
            rw [𝓓                   ]; intro j h1 h2
            have a2 := (𝒪.mp                 h2).2
            rcases 𝓎.mp                h1 with hL | hM
            · have a1 := (𝒪.mp                 hL).2; linarith
            · have a1 := (𝒪.mp                 hM).2; linarith
          have hunion : Lm ∪ Mm ∪ Rm = Fm := by
            ext j
            simp only [Lm, Mm, Rm, 𝓎               , 𝒪                ]
            constructor
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
            · intro hj
              by_cases h1 : Δ j < (m : ℝ) + δ
              · exact Or.inl (Or.inl ⟨hj, h1⟩)
              · by_cases h2 : Δ j ≤ (m : ℝ) + 1 - δ
                · exact Or.inl (Or.inr ⟨hj, le_of_not_gt h1, h2⟩)
                · exact Or.inr ⟨hj, lt_of_not_ge h2⟩
          rw [← 𝓙                hd1, ← 𝓙                hd2, hunion]
        -- Helper: any subset of range (N-1) where Δ lies in an interval of length δ has card ≤ δ/lam + 1
        have hcard_small : ∀ (S : Finset ℕ) (lo hi : ℝ), S ⊆ 𝒞            (N - 1) →
            hi - lo ≤ δ → (∀ j ∈ S, lo ≤ Δ j ∧ Δ j ≤ hi) → (S.card : ℝ) ≤ δ / lam + 1 := by
          intro S lo hi hS_sub hlen hS_bd
          by_cases hne : S.Nonempty
          · let p := S.min' hne
            let q := S.max' hne
            have hp : p ∈ S := 𝕎               S hne
            have hq : q ∈ S := 𝔡               S hne
            have hpq : p ≤ q := 𝔉              S q hq
            have hqN : q + 1 < N := by
              have := 𝒦.mp                (hS_sub hq); omega
            have hdiff_pq := (hΔ_lin p q hpq hqN).1
            have hΔ_bd : Δ q - Δ p ≤ δ := by
              linarith [(hS_bd p hp).1, (hS_bd q hq).2]
            have hsub_Icc : S ⊆ 𝒢          p q := fun j hj =>
              𝒵.mpr              ⟨𝔉              S j hj, 𝔣              S j hj⟩
            have hcard_le : S.card ≤ q - p + 1 := by
              calc S.card ≤ (𝒢          p q).card := 𝖄                   hsub_Icc
                _ = q + 1 - p := 𝓮            p q
                _ = q - p + 1 := by omega
            have hcard_r : (S.card : ℝ) ≤ ((q - p : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
            have hqp_le : ((q - p : ℕ) : ℝ) ≤ δ / lam := (le_div_iff₀ hlam).mpr (hdiff_pq.trans hΔ_bd)
            linarith
          · rw [𝔚.mp                                hne]; simp; positivity
        have hLm_bd : ‖∑ j ∈ Lm, e (g (a + j))‖ ≤ δ / lam + 1 := by
          calc ‖∑ j ∈ Lm, e (g (a + j))‖
              ≤ ∑ j ∈ Lm, ‖e (g (a + j))‖ := norm_sum_le _ _
            _ = (Lm.card : ℝ) := by simp [norm_e]
            _ ≤ δ / lam + 1 := hcard_small Lm (m : ℝ) ((m : ℝ) + δ)
                (fun j hj => (𝒪.mp                 (𝒪.mp                 hj).1).1)
                (by ring_nf; rfl)
                (fun j hj => by
                  have h1 := (𝒪.mp                 (𝒪.mp                 hj).1).2
                  have h2 := (𝒪.mp                 hj).2
                  exact ⟨by rw [← h1]; exact 𝕞            _, h2.le⟩)
        have hRm_bd : ‖∑ j ∈ Rm, e (g (a + j))‖ ≤ δ / lam + 1 := by
          calc ‖∑ j ∈ Rm, e (g (a + j))‖
              ≤ ∑ j ∈ Rm, ‖e (g (a + j))‖ := norm_sum_le _ _
            _ = (Rm.card : ℝ) := by simp [norm_e]
            _ ≤ δ / lam + 1 := hcard_small Rm ((m : ℝ) + 1 - δ) ((m : ℝ) + 1)
                (fun j hj => (𝒪.mp                 (𝒪.mp                 hj).1).1)
                (by ring_nf; rfl)
                (fun j hj => by
                  have h1 := (𝒪.mp                 (𝒪.mp                 hj).1).2
                  have h2 := (𝒪.mp                 hj).2
                  exact ⟨h2.le, by rw [← h1]; exact (𝕀                    _).le⟩)
        have hMm_bd : ‖∑ j ∈ Mm, e (g (a + j))‖ ≤ 2 / δ := by
          by_cases hne : Mm.Nonempty
          · let p := Mm.min' hne
            let q := Mm.max' hne
            have hp : p ∈ Mm := 𝕎               Mm hne
            have hq : q ∈ Mm := 𝔡               Mm hne
            have hpq : p ≤ q := 𝔉              Mm q hq
            have hqN : q + 1 < N := by
              have := 𝒦.mp                (𝒪.mp                 (𝒪.mp                 hq).1).1; omega
            have hMm_eq : Mm = 𝒢          p q := by
              ext j
              simp only [𝒵             ]
              constructor
              · intro hj; exact ⟨𝔉              Mm j hj, 𝔣              Mm j hj⟩
              · rintro ⟨hpj, hjq⟩
                have hjN : j + 1 < N := by omega
                have h1 := (hΔ_lin p j hpj hjN).1
                have h2 := (hΔ_lin j q hjq hqN).1
                have hp_bd := (𝒪.mp                 hp).2
                have hq_bd := (𝒪.mp                 hq).2
                have hj_lo : (m : ℝ) + δ ≤ Δ j := by nlinarith [𝓅               (α := ℝ) (j - p)]
                have hj_hi : Δ j ≤ (m : ℝ) + 1 - δ := by nlinarith [𝓅               (α := ℝ) (q - j)]
                have hfl : ⌊Δ j⌋ = m := 𝕔.mpr                ⟨by linarith, by linarith⟩
                simp only [Mm, Fm, 𝒪                , 𝒦               ]
                exact ⟨⟨by omega, hfl⟩, hj_lo, hj_hi⟩
            rw [hMm_eq]
            have hbij : ∑ j ∈ 𝒢          p q, e (g (a + j)) =
                ∑ k ∈ 𝒞            (q - p + 1), e (g ((a + p) + k)) := by
              refine 𝓑              (fun j _ => j - p) ?_ ?_ ?_ ?_
              · intro j hj; rw [𝒦               ]; rw [𝒵             ] at hj; omega
              · intro j1 h1 j2 h2 h; rw [𝒵             ] at h1 h2; omega
              · intro k hk; rw [𝒦               ] at hk
                exact ⟨p + k, 𝒵.mpr              ⟨by omega, by omega⟩, by omega⟩
              · intro j hj; rw [𝒵             ] at hj; congr 2; omega
            rw [hbij]
            apply kusmin_landau_mono g (a + p) (q - p + 1) hδ_pos (by linarith) m
            · intro k hk
              have h := (hΔ_step (p + k) (by omega)).1
              dsimp [Δ] at h
              have e1 : a + p + k + 1 = a + (p + k) + 1 := by omega
              have e2 : a + p + k = a + (p + k) := by omega
              have e3 : a + p + k + 2 = a + (p + k) + 1 + 1 := by omega
              have e4 : a + (p + k + 1) = a + (p + k) + 1 := by omega
              rw [e3, e1, e2]; rw [e4] at h; linarith
            · intro k hk
              have hmem : p + k ∈ Mm := by rw [hMm_eq, 𝒵             ]; omega
              have hbd := (𝒪.mp                 hmem).2
              dsimp [Δ] at hbd
              rw [show a + p + k + 1 = a + (p + k) + 1 by omega,
                show a + p + k = a + (p + k) by omega]
              exact hbd
          · rw [𝔚.mp                                hne]; simp; positivity
        rw [hF_split]
        have ht1 := norm_add_le ((∑ j ∈ Lm, e (g (a + j))) + ∑ j ∈ Mm, e (g (a + j)))
          (∑ j ∈ Rm, e (g (a + j)))
        have ht2 := norm_add_le (∑ j ∈ Lm, e (g (a + j))) (∑ j ∈ Mm, e (g (a + j)))
        linarith
      -- Count number of fibers: card (Icc m₀ m₁) ≤ A * lam * N + 2
      have hcard_m : ((𝒢          m₀ m₁).card : ℝ) ≤ A * lam * (N : ℝ) + 2 := by
        have h1 : ((𝒢          m₀ m₁).card : ℝ) = ((m₁ - m₀ : ℤ) : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ m₁ + 1 - m₀ := by omega
          have : ((𝕠         (m₁ + 1 - m₀) : ℤ) : ℝ) = ((m₁ + 1 - m₀ : ℤ) : ℝ) := by
            rw [𝕊                   hnn]
          rw [← 𝕕               , this]; push_cast; ring
        rw [h1]
        have h2 : (m₁ : ℝ) - (m₀ : ℝ) ≤ Δ (N - 2) - Δ 0 + 1 := by
          have ha : (m₁ : ℝ) ≤ Δ (N - 2) := 𝕞            _
          have hb : Δ 0 < (m₀ : ℝ) + 1 := 𝕀                    _
          linarith
        have h3 := (hΔ_lin 0 (N - 2) (𝔸           _) (by omega)).2
        have hN2_le : ((N - 2 - 0 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - 2 - 0 ≤ N by omega)
        push_cast
        nlinarith [mul_pos (show 0 < A by linarith) hlam]
      have hfib_sum : ‖∑ j ∈ 𝒞            (N - 1), e (g (a + j))‖ ≤
          (A * lam * (N : ℝ) + 2) * (2 / δ + 2 * (δ / lam + 1)) := by
        rw [hpart]
        calc ‖∑ m ∈ 𝒢          m₀ m₁,
              ∑ j ∈ (𝒞            (N - 1)).filter (fun j => ⌊Δ j⌋ = m), e (g (a + j))‖
            ≤ ∑ m ∈ 𝒢          m₀ m₁,
                ‖∑ j ∈ (𝒞            (N - 1)).filter (fun j => ⌊Δ j⌋ = m), e (g (a + j))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ 𝒢          m₀ m₁, (2 / δ + 2 * (δ / lam + 1)) := 𝒸                 hfiber_bd
          _ = ((𝒢          m₀ m₁).card : ℝ) * (2 / δ + 2 * (δ / lam + 1)) := by
              rw [𝓈               , nsmul_eq_mul]
          _ ≤ (A * lam * (N : ℝ) + 2) * (2 / δ + 2 * (δ / lam + 1)) :=
              mul_le_mul_of_nonneg_right hcard_m (by positivity)
      have hfac : 2 / δ + 2 * (δ / lam + 1) ≤ 5 / δ := by
        have hdl : δ / lam = 1 / δ := by
          dsimp [δ]; rw [div_eq_div_iff hlam.ne' hsq_pos.ne', one_mul, ← sq, 𝒾            hlam.le]
        rw [hdl]
        have h2 : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
        have hsum : 2 / δ + 2 * (1 / δ + 1) = 4 / δ + 2 := by ring
        have h5 : 5 / δ = 4 / δ + 1 / δ := by ring
        linarith
      have h1_le : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      have hprod : (A * lam * (N : ℝ) + 2) * (5 / δ) = 5 * A * (N : ℝ) * δ + 10 / δ := by
        have hld : lam / δ = δ := by
          dsimp [δ]; rw [div_eq_iff hsq_pos.ne', ← sq, 𝒾            hlam.le]
        calc (A * lam * (N : ℝ) + 2) * (5 / δ)
            = 5 * A * (N : ℝ) * (lam / δ) + 10 / δ := by ring
          _ = 5 * A * (N : ℝ) * δ + 10 / δ := by rw [hld]
      rw [hsplit_last]
      have htri := norm_add_le (∑ j ∈ 𝒞            (N - 1), e (g (a + j))) (e (g (a + (N - 1))))
      rw [norm_e] at htri
      have hstep := hfib_sum.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
      rw [hprod] at hstep
      have hNN : 0 ≤ A * (N : ℝ) * δ := by positivity
      have hcomb : ‖∑ j ∈ 𝒞            (N - 1), e (g (a + j)) + e (g (a + (N - 1)))‖ ≤
          6 * A * (N : ℝ) * δ + 11 / δ := by
        have h11 : 10 / δ + 1 ≤ 11 / δ := by
          have : 10 / δ + 1 / δ = 11 / δ := by ring
          linarith [h1_le]
        linarith [htri, hstep, hNN]
      exact hcomb

private lemma vdc_second_diff_abs (g : ℕ → ℝ) (a N : ℕ) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 1 ≤ A)
    (hdiff : (∀ j : ℕ, j + 2 < N →
        lam ≤ (g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j)) ∧
        (g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j)) ≤ A * lam) ∨
      (∀ j : ℕ, j + 2 < N →
        lam ≤ -((g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j))) ∧
        -((g (a + j + 2) - g (a + j + 1)) - (g (a + j + 1) - g (a + j))) ≤ A * lam)) :
    ‖∑ j ∈ 𝒞            N, e (g (a + j))‖ ≤ 6 * A * (N : ℝ) * 𝒜         lam + 11 / 𝒜         lam := by
  rcases hdiff with hpos | hneg
  · exact vdc_second_diff_pos g a N hlam hA hpos
  · have hconj : ‖∑ j ∈ 𝒞            N, e (g (a + j))‖ = ‖∑ j ∈ 𝒞            N, e (-g (a + j))‖ := by
      rw [← 𝕧                , map_sum]
      congr 1; refine 𝒬                rfl fun j _ => (e_neg _).symm
    rw [hconj]
    apply vdc_second_diff_pos (fun k => -g k) a N hlam hA
    intro j hj
    have h := hneg j hj
    constructor <;> linarith

private lemma weyl_a_process (u : ℕ → ℂ) (N Q : ℕ) (hQ1 : 1 ≤ Q) (hQN : Q ≤ N)
    (hu : ∀ j : ℕ, j < N → ‖u j‖ ≤ 1) :
    ‖∑ j ∈ 𝒞            N, u j‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 / (Q : ℝ) +
      (4 * (N : ℝ) / (Q : ℝ)) * ∑ r ∈ 𝒥          1 Q,
        ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  let v : ℤ → ℂ := fun k => if 0 ≤ k ∧ k < (N : ℤ) then u k.toNat else 0
  have hv_sum : (Q : ℂ) * ∑ j ∈ 𝒞            N, u j =
      ∑ m ∈ 𝒥          (-(Q : ℤ) + 1) (N : ℤ), ∑ q ∈ 𝒞            Q, v (m + (q : ℤ)) := by
    rw [𝓪              ]
    have hinner : ∀ q ∈ 𝒞            Q,
        ∑ m ∈ 𝒥          (-(Q : ℤ) + 1) (N : ℤ), v (m + (q : ℤ)) = ∑ j ∈ 𝒞            N, u j := by
      intro q hq
      have hqQ : q < Q := 𝒦.mp                hq
      have hsub : (𝒥          (-(Q : ℤ) + 1) (N : ℤ)).filter (fun m => 0 ≤ m + (q : ℤ) ∧ m + (q : ℤ) < (N : ℤ)) =
          𝒥          (-(q : ℤ)) ((N : ℤ) - (q : ℤ)) := by
        ext m; simp only [𝒪                , 𝒲             ]; omega
      rw [← 𝔦                       (p := fun m => 0 ≤ m + (q : ℤ) ∧ m + (q : ℤ) < (N : ℤ))]
      · rw [hsub]
        refine 𝓑              (fun m _ => (m + (q : ℤ)).toNat) ?_ ?_ ?_ ?_
        · intro m hm; rw [𝒦               ]; rw [𝒲             ] at hm; omega
        · intro m1 h1 m2 h2 h; rw [𝒲             ] at h1 h2; omega
        · intro j hj; rw [𝒦               ] at hj
          exact ⟨(j : ℤ) - (q : ℤ), 𝒲.mpr              ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; rw [𝒲             ] at hm; dsimp [v]; rw [if_pos ⟨by omega, by omega⟩]
      · intro m _ hne; dsimp [v] at hne; by_contra h; exact hne (if_neg h)
    rw [𝒬                rfl hinner, 𝓈               , 𝓖                , nsmul_eq_mul]
  -- Cauchy-Schwarz: ‖∑_{m ∈ I} S_m‖^2 ≤ I.card * ∑_{m ∈ I} ‖S_m‖^2
  let M_set := 𝒥          (-(Q : ℤ) + 1) (N : ℤ)
  have hM_card : (M_set.card : ℝ) ≤ 2 * (N : ℝ) := by
    dsimp [M_set]
    rw [Int.card_Ico]
    have hnn : 0 ≤ (N : ℤ) - (-(Q : ℤ) + 1) := by omega
    have : ((𝕠         ((N : ℤ) - (-(Q : ℤ) + 1)) : ℤ) : ℝ) = (((N : ℤ) - (-(Q : ℤ) + 1) : ℤ) : ℝ) := by
      rw [𝕊                   hnn]
    rw [← 𝕕               , this]; push_cast
    have : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
    linarith
  have hcs : (Q : ℝ) ^ 2 * ‖∑ j ∈ 𝒞            N, u j‖ ^ 2 ≤
      (M_set.card : ℝ) * ∑ m ∈ M_set, ‖∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖ ^ 2 := by
    have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hv_sum
    rw [norm_mul, mul_pow, 𝔩                   ] at hnorm
    rw [hnorm]
    calc ‖∑ m ∈ M_set, ∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖ ^ 2
        ≤ (∑ m ∈ M_set, ‖∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ m ∈ M_set, (1 : ℝ) * ‖∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖) ^ 2 := by simp
      _ ≤ (∑ _m ∈ M_set, (1 : ℝ) ^ 2) * ∑ m ∈ M_set, ‖∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖ ^ 2 :=
          𝕻                              M_set _ _
      _ = (M_set.card : ℝ) * ∑ m ∈ M_set, ‖∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖ ^ 2 := by simp
  -- Expand ∑_{m ∈ M_set} ‖∑_{q < Q} v(m + q)‖^2
  have hexpand : ∑ m ∈ M_set, ‖∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖ ^ 2 ≤
      (Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * ∑ r ∈ 𝒥          1 Q,
        ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
    have hnormSq : ∀ m : ℤ, ‖∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖ ^ 2 =
        ∑ q₁ ∈ 𝒞            Q, ∑ q₂ ∈ 𝒞            Q, (v (m + (q₁ : ℤ)) * conj (v (m + (q₂ : ℤ)))).re := by
      intro m
      rw [← 𝓼                        ]
      have h := congrArg 𝕙          (𝓭                               (z := ∑ q ∈ 𝒞            Q, v (m + (q : ℤ))))
      simp only [𝓢                ] at h
      rw [h, mul_comm, map_sum, 𝓹             ]
      simp_rw [𝓁             ]
      rw [𝓛             ]
      simp_rw [𝓛             ]
    simp_rw [hnormSq]
    rw [𝓪              ]
    simp_rw [𝓪               (s := M_set)]
    -- For each pair (q₁, q₂), compute ∑_{m ∈ M_set} (v(m + q₁) * conj(v(m + q₂))).re
    have hpair : ∀ q₁ q₂ : ℕ, q₁ < Q → q₂ < Q →
        ∑ m ∈ M_set, (v (m + (q₁ : ℤ)) * conj (v (m + (q₂ : ℤ)))).re ≤
          if q₁ = q₂ then (N : ℝ)
          else if q₂ < q₁ then ‖∑ j ∈ 𝒞            (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
          else ‖∑ j ∈ 𝒞            (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖ := by
      intro q₁ q₂ h1 h2
      have hinner_eq : ∀ q_hi q_lo : ℕ, q_hi < Q → q_lo ≤ q_hi →
          ∑ m ∈ M_set, v (m + (q_hi : ℤ)) * conj (v (m + (q_lo : ℤ))) =
            ∑ j ∈ 𝒞            (N - (q_hi - q_lo)), u (j + (q_hi - q_lo)) * conj (u j) := by
        intro q_hi q_lo hhi hle
        have hfilt : M_set.filter (fun m => 0 ≤ m + (q_lo : ℤ) ∧ m + (q_hi : ℤ) < (N : ℤ)) =
            𝒥          (-(q_lo : ℤ)) ((N : ℤ) - (q_hi : ℤ)) := by
          ext m; dsimp [M_set]; simp only [𝒪                , 𝒲             ]; omega
        rw [← 𝔦                       (p := fun m => 0 ≤ m + (q_lo : ℤ) ∧ m + (q_hi : ℤ) < (N : ℤ))]
        · rw [hfilt]
          refine 𝓑              (fun m _ => (m + (q_lo : ℤ)).toNat) ?_ ?_ ?_ ?_
          · intro m hm; rw [𝒦               ]; rw [𝒲             ] at hm; omega
          · intro m1 hm1 m2 hm2 heq; rw [𝒲             ] at hm1 hm2; omega
          · intro j hj; rw [𝒦               ] at hj
            exact ⟨(j : ℤ) - (q_lo : ℤ), 𝒲.mpr              ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [𝒲             ] at hm
            dsimp [v]
            rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
            congr 2; omega
        · intro m _ hne; by_contra h; apply hne
          by_cases ha : 0 ≤ m + (q_lo : ℤ)
          · have hb : ¬ (m + (q_hi : ℤ) < (N : ℤ)) := fun hlt => h ⟨ha, hlt⟩
            have hv0 : v (m + (q_hi : ℤ)) = 0 := if_neg (fun hh => hb hh.2)
            rw [hv0, zero_mul]
          · have hv0 : v (m + (q_lo : ℤ)) = 0 := if_neg (fun hh => ha hh.1)
            rw [hv0, map_zero, mul_zero]
      by_cases heq : q₁ = q₂
      · subst heq; simp only [↓reduceIte]
        rw [← 𝓛             , hinner_eq q₁ q₁ h1 le_rfl]
        simp only [Nat.sub_self, add_zero, Nat.sub_zero]
        rw [𝓛             ]
        calc ∑ j ∈ 𝒞            N, (u j * conj (u j)).re
            ≤ ∑ j ∈ 𝒞            N, (1 : ℝ) := by
              refine 𝒸                 fun j hj => ?_
              have hre : (u j * conj (u j)).re = ‖u j‖ ^ 2 := by
                rw [mul_comm, ← 𝓭                              , 𝓢                , 𝓼                        ]
              rw [hre]
              have := hu j (𝒦.mp                hj)
              nlinarith [norm_nonneg (u j)]
          _ = (N : ℝ) := by simp
      · simp only [heq, ↓reduceIte]
        by_cases hlt : q₂ < q₁
        · simp only [hlt, ↓reduceIte]
          rw [← 𝓛             , hinner_eq q₁ q₂ h1 hlt.le]
          exact 𝔑                  _
        · simp only [hlt, ↓reduceIte]
          have hlt' : q₁ < q₂ := by omega
          have hconj_eq : ∑ m ∈ M_set, (v (m + (q₁ : ℤ)) * conj (v (m + (q₂ : ℤ)))).re =
              ∑ m ∈ M_set, (v (m + (q₂ : ℤ)) * conj (v (m + (q₁ : ℤ)))).re := by
            refine 𝒬                rfl fun m _ => ?_
            have h := 𝕲               (v (m + (q₂ : ℤ)) * conj (v (m + (q₁ : ℤ))))
            rw [map_mul, 𝕴                , mul_comm] at h
            exact h
          rw [hconj_eq, ← 𝓛             , hinner_eq q₂ q₁ h2 hlt'.le]
          exact 𝔑                  _
    calc ∑ q₁ ∈ 𝒞            Q, ∑ q₂ ∈ 𝒞            Q,
          ∑ m ∈ M_set, (v (m + (q₁ : ℤ)) * conj (v (m + (q₂ : ℤ)))).re
        ≤ ∑ q₁ ∈ 𝒞            Q, ∑ q₂ ∈ 𝒞            Q,
            (if q₁ = q₂ then (N : ℝ)
             else if q₂ < q₁ then ‖∑ j ∈ 𝒞            (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
             else ‖∑ j ∈ 𝒞            (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) :=
          𝒸                 fun q₁ hq₁ => 𝒸                 fun q₂ hq₂ =>
            hpair q₁ q₂ (𝒦.mp                hq₁) (𝒦.mp                hq₂)
      _ ≤ (Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * ∑ r ∈ 𝒥          1 Q,
            ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
          -- Split diagonal, lower triangle, upper triangle
          have hinner_split : ∀ q₁ ∈ 𝒞            Q,
              ∑ q₂ ∈ 𝒞            Q,
                (if q₁ = q₂ then (N : ℝ)
                 else if q₂ < q₁ then ‖∑ j ∈ 𝒞            (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                 else ‖∑ j ∈ 𝒞            (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) ≤
              (N : ℝ) + 2 * ∑ r ∈ 𝒥          1 Q, ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
            intro q₁ hq₁
            have hq1Q : q₁ < Q := 𝒦.mp                hq₁
            have hunion : 𝒞            Q = {q₁} ∪ 𝒞            q₁ ∪ 𝓯          q₁ Q := by
              ext q₂; simp only [𝒦               , 𝓎               , 𝓰                   , 𝓒             ]; omega
            have hd1 : Disjoint ({q₁} : Finset ℕ) (𝒞            q₁) := by
              rw [𝔜                             , 𝒦               ]; omega
            have hd2 : Disjoint ({q₁} ∪ 𝒞            q₁) (𝓯          q₁ Q) := by
              rw [𝓓                   ]; intro q₂ h1 h2
              simp only [𝓎               , 𝓰                   , 𝒦               ] at h1
              simp only [𝓒             ] at h2; omega
            rw [hunion, 𝓙                hd2, 𝓙                hd1, 𝔫                   , if_pos rfl]
            have hlow : ∑ q₂ ∈ 𝒞            q₁,
                (if q₁ = q₂ then (N : ℝ)
                 else if q₂ < q₁ then ‖∑ j ∈ 𝒞            (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                 else ‖∑ j ∈ 𝒞            (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) ≤
                ∑ r ∈ 𝒥          1 Q, ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
              have h1 : ∑ q₂ ∈ 𝒞            q₁,
                  (if q₁ = q₂ then (N : ℝ)
                   else if q₂ < q₁ then ‖∑ j ∈ 𝒞            (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                   else ‖∑ j ∈ 𝒞            (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) =
                  ∑ r ∈ 𝒢          1 q₁, ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
                refine 𝓑              (fun q₂ _ => q₁ - q₂) ?_ ?_ ?_ ?_
                · intro q₂ hq₂; rw [𝒵             ]; rw [𝒦               ] at hq₂; omega
                · intro a1 ha1 a2 ha2 h; rw [𝒦               ] at ha1 ha2; omega
                · intro r hr; rw [𝒵             ] at hr
                  exact ⟨q₁ - r, 𝒦.mpr                (by omega), by omega⟩
                · intro q₂ hq₂; rw [𝒦               ] at hq₂
                  rw [if_neg (by omega), if_pos hq₂]
              rw [h1]
              exact 𝓗                                    
                (fun r hr => by simp only [𝒵             , 𝒲             ] at hr ⊢; omega)
                (fun _ _ _ => norm_nonneg _)
            have hhi : ∑ q₂ ∈ 𝓯          q₁ Q,
                (if q₁ = q₂ then (N : ℝ)
                 else if q₂ < q₁ then ‖∑ j ∈ 𝒞            (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                 else ‖∑ j ∈ 𝒞            (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) ≤
                ∑ r ∈ 𝒥          1 Q, ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
              have h1 : ∑ q₂ ∈ 𝓯          q₁ Q,
                  (if q₁ = q₂ then (N : ℝ)
                   else if q₂ < q₁ then ‖∑ j ∈ 𝒞            (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                   else ‖∑ j ∈ 𝒞            (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖) =
                  ∑ r ∈ 𝒥          1 (Q - q₁), ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
                refine 𝓑              (fun q₂ _ => q₂ - q₁) ?_ ?_ ?_ ?_
                · intro q₂ hq₂; rw [𝒲             ]; rw [𝓒             ] at hq₂; omega
                · intro a1 ha1 a2 ha2 h; rw [𝓒             ] at ha1 ha2; omega
                · intro r hr; rw [𝒲             ] at hr
                  exact ⟨q₁ + r, 𝓒.mpr              ⟨by omega, by omega⟩, by omega⟩
                · intro q₂ hq₂; rw [𝓒             ] at hq₂
                  rw [if_neg (by omega), if_neg (by omega)]
              rw [h1]
              exact 𝓗                                    
                (fun r hr => by simp only [𝒲             ] at hr ⊢; omega)
                (fun _ _ _ => norm_nonneg _)
            linarith
          calc ∑ q₁ ∈ 𝒞            Q, ∑ q₂ ∈ 𝒞            Q,
                (if q₁ = q₂ then (N : ℝ)
                 else if q₂ < q₁ then ‖∑ j ∈ 𝒞            (N - (q₁ - q₂)), u (j + (q₁ - q₂)) * conj (u j)‖
                 else ‖∑ j ∈ 𝒞            (N - (q₂ - q₁)), u (j + (q₂ - q₁)) * conj (u j)‖)
              ≤ ∑ _q₁ ∈ 𝒞            Q,
                  ((N : ℝ) + 2 * ∑ r ∈ 𝒥          1 Q, ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖) :=
                𝒸                 hinner_split
            _ = (Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * ∑ r ∈ 𝒥          1 Q,
                  ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖ := by
                rw [𝓈               , 𝓖                , nsmul_eq_mul]; ring
  have hcomb : (Q : ℝ) ^ 2 * ‖∑ j ∈ 𝒞            N, u j‖ ^ 2 ≤
      2 * (N : ℝ) * ((Q : ℝ) * (N : ℝ) + 2 * (Q : ℝ) * ∑ r ∈ 𝒥          1 Q,
        ‖∑ j ∈ 𝒞            (N - r), u (j + r) * conj (u j)‖) := by
    have hnn : 0 ≤ ∑ m ∈ M_set, ‖∑ q ∈ 𝒞            Q, v (m + (q : ℤ))‖ ^ 2 :=
      𝓬                 fun _ _ => sq_nonneg _
    have h1 := hcs.trans (mul_le_mul_of_nonneg_right hM_card hnn)
    exact h1.trans (mul_le_mul_of_nonneg_left hexpand (by positivity))
  have hdiv := div_le_div_of_nonneg_right hcomb (show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hQ_pos.ne')] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hQ_pos.ne']; ring

private lemma vdc_third_diff_abs (g : ℕ → ℝ) (a N : ℕ) {lam3 A : ℝ}
    (hlam3 : 0 < lam3) (hA : 1 ≤ A)
    (hdiff3 : (∀ j : ℕ, j + 3 < N →
        let d2 k := (g (a + k + 2) - g (a + k + 1)) - (g (a + k + 1) - g (a + k))
        lam3 ≤ d2 (j + 1) - d2 j ∧ d2 (j + 1) - d2 j ≤ A * lam3) ∨
      (∀ j : ℕ, j + 3 < N →
        let d2 k := (g (a + k + 2) - g (a + k + 1)) - (g (a + k + 1) - g (a + k))
        lam3 ≤ -(d2 (j + 1) - d2 j) ∧ -(d2 (j + 1) - d2 j) ≤ A * lam3)) :
    ‖∑ j ∈ 𝒞            N, e (g (a + j))‖ ≤
      6 * 𝒜         A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
      12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
  have hN_nn : 0 ≤ (N : ℝ) := 𝓅               N
  by_cases hbig : 1 ≤ lam3
  · have hpow : 1 ≤ lam3 ^ (1 / 6 : ℝ) := 𝓦                hbig (by norm_num)
    have hsqA : 1 ≤ 𝒜         A := by rw [← 𝖉            ]; exact 𝒹                 hA
    calc ‖∑ j ∈ 𝒞            N, e (g (a + j))‖
        ≤ ∑ j ∈ 𝒞            N, ‖e (g (a + j))‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [norm_e]
      _ ≤ 6 * 𝒜         A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
            12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
          have h1 : (N : ℝ) ≤ 6 * 𝒜         A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) := by
            nlinarith [mul_nonneg hN_nn (show 0 ≤ 𝒜         A by positivity)]
          linarith [show (0 : ℝ) ≤ 12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) by positivity]
  · push Not at hbig
    let Qreal : ℝ := lam3 ^ (-(1 / 3 : ℝ))
    have hQreal_gt1 : 1 < Qreal := by
      dsimp [Qreal]
      rw [𝒶             hlam3.le, one_lt_inv_iff₀]
      exact ⟨𝓃                    hlam3 _, 𝖒                hlam3.le hbig (by norm_num)⟩
    by_cases hQbig : (N : ℝ) < Qreal
    · -- Trivial bound N ≤ √N * Qreal^(1/2) = √N * lam3^(-1/6)
      have hsq : 𝒜         (N : ℝ) * 𝒜         Qreal ≥ (N : ℝ) := by
        have h1 : 𝒜         (N : ℝ) ≤ 𝒜         Qreal := 𝒹                 hQbig.le
        have h2 := mul_le_mul_of_nonneg_left h1 (𝓉                (N : ℝ))
        rw [𝔙                  hN_nn] at h2
        exact h2
      have hsqQ : 𝒜         Qreal = lam3 ^ (-(1 / 6 : ℝ)) := by
        dsimp [Qreal]; rw [𝒻                , ← 𝒰             hlam3.le]; norm_num
      rw [hsqQ] at hsq
      calc ‖∑ j ∈ 𝒞            N, e (g (a + j))‖
          ≤ ∑ j ∈ 𝒞            N, ‖e (g (a + j))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp [norm_e]
        _ ≤ 6 * 𝒜         A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
              12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
            linarith [show (0 : ℝ) ≤ 6 * 𝒜         A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) by positivity,
              show (0 : ℝ) ≤ 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) by positivity]
    · push Not at hQbig
      let Q : ℕ := ⌊Qreal⌋₊
      have hQ1 : 1 ≤ Q := 𝔮            (by norm_cast; linarith)
      have hQN : Q ≤ N := Nat.floor_le_of_le hQbig
      have hQ_le : (Q : ℝ) ≤ Qreal := 𝔇            (by linarith)
      have hQ_ge : Qreal / 2 ≤ (Q : ℝ) := by
        have h1 : Qreal < (Q : ℝ) + 1 := 𝓲                    Qreal
        have h2 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        linarith
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
      have hweyl := weyl_a_process (fun j => e (g (a + j))) N Q hQ1 hQN (fun _ _ => by rw [norm_e])
      have htele_r : ∀ r j : ℕ,
          ((g (a + j + 2 + r) - g (a + j + 2)) - (g (a + j + 1 + r) - g (a + j + 1))) -
          ((g (a + j + 1 + r) - g (a + j + 1)) - (g (a + j + r) - g (a + j))) =
          ∑ t ∈ 𝒞            r,
            (((g (a + (j + t + 1) + 2) - g (a + (j + t + 1) + 1)) -
              (g (a + (j + t + 1) + 1) - g (a + (j + t + 1)))) -
             ((g (a + (j + t) + 2) - g (a + (j + t) + 1)) -
              (g (a + (j + t) + 1) - g (a + (j + t))))) := by
        intro r j
        induction r with
        | zero => simp
        | succ r ih =>
          rw [𝒿                    , ← ih]
          have e1 : a + j + 2 + (r + 1) = a + (j + r + 1) + 2 := by omega
          have e2 : a + j + 1 + (r + 1) = a + (j + r + 1) + 1 := by omega
          have e3 : a + j + (r + 1) = a + (j + r + 1) := by omega
          have e4 : a + j + 2 + r = a + (j + r) + 2 := by omega
          have e5 : a + j + 1 + r = a + (j + r) + 1 := by omega
          have e6 : a + j + r = a + (j + r) := by omega
          rw [e1, e2, e3, e4, e5, e6]; ring
      have hr_bd : ∀ r ∈ 𝒥          1 Q,
          ‖∑ j ∈ 𝒞            (N - r), e (g (a + (j + r))) * conj (e (g (a + j)))‖ ≤
            6 * A * (N : ℝ) * 𝒜         ((r : ℝ) * lam3) + 11 / 𝒜         ((r : ℝ) * lam3) := by
        intro r hr
        have hr1 : 1 ≤ r := (𝒲.mp              hr).1
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have hrewrite : ∑ j ∈ 𝒞            (N - r), e (g (a + (j + r))) * conj (e (g (a + j))) =
            ∑ j ∈ 𝒞            (N - r), e ((fun k => g (k + r) - g k) (a + j)) := by
          refine 𝒬                rfl fun j _ => ?_
          rw [← e_neg, ← e_add, show a + (j + r) = a + j + r by omega]; ring_nf
        rw [hrewrite]
        have hstep_nr : ‖∑ j ∈ 𝒞            (N - r), e ((fun k => g (k + r) - g k) (a + j))‖ ≤
            6 * A * ((N - r : ℕ) : ℝ) * 𝒜         ((r : ℝ) * lam3) + 11 / 𝒜         ((r : ℝ) * lam3) := by
          apply vdc_second_diff_abs (fun k => g (k + r) - g k) a (N - r) (mul_pos hr_pos hlam3) hA
          rcases hdiff3 with hpos | hneg
          · left; intro j hj
            rw [htele_r r j]
            constructor
            · calc (r : ℝ) * lam3 = ∑ _t ∈ 𝒞            r, lam3 := by simp
                _ ≤ _ := 𝒸                 fun t ht => (hpos (j + t) (by rw [𝒦               ] at ht; omega)).1
            · calc _ ≤ ∑ _t ∈ 𝒞            r, A * lam3 :=
                    𝒸                 fun t ht => (hpos (j + t) (by rw [𝒦               ] at ht; omega)).2
                _ = A * ((r : ℝ) * lam3) := by simp; ring
          · right; intro j hj
            rw [htele_r r j, ← 𝕺                     ]
            constructor
            · calc (r : ℝ) * lam3 = ∑ _t ∈ 𝒞            r, lam3 := by simp
                _ ≤ _ := 𝒸                 fun t ht => (hneg (j + t) (by rw [𝒦               ] at ht; omega)).1
            · calc _ ≤ ∑ _t ∈ 𝒞            r, A * lam3 :=
                    𝒸                 fun t ht => (hneg (j + t) (by rw [𝒦               ] at ht; omega)).2
                _ = A * ((r : ℝ) * lam3) := by simp; ring
        have hNr : ((N - r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast 𝕟          N r
        nlinarith [mul_pos (show 0 < 6 * A by linarith) (𝓋.mpr             (mul_pos hr_pos hlam3))]
      -- Sum √r ≤ Q * √Q and ∑ 1/√r ≤ 2 * √Q
      have hsum_sqrt : ∑ r ∈ 𝒥          1 Q, 𝒜         (r : ℝ) ≤ (Q : ℝ) * 𝒜         (Q : ℝ) := by
        calc ∑ r ∈ 𝒥          1 Q, 𝒜         (r : ℝ)
            ≤ ∑ _r ∈ 𝒥          1 Q, 𝒜         (Q : ℝ) :=
              𝒸                 fun r hr => 𝒹                 (by exact_mod_cast (𝒲.mp              hr).2.le)
          _ = ((Q - 1 : ℕ) : ℝ) * 𝒜         (Q : ℝ) := by simp
          _ ≤ (Q : ℝ) * 𝒜         (Q : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast 𝕟          Q 1) (𝓉                _)
      have hsum_inv_sqrt : ∑ r ∈ 𝒥          1 Q, 1 / 𝒜         (r : ℝ) ≤ 2 * 𝒜         (Q : ℝ) := by
        have hIcc : ∀ K : ℕ, ∑ r ∈ 𝒢          1 K, 1 / 𝒜         (r : ℝ) ≤ 2 * 𝒜         (K : ℝ) := by
          intro K
          induction K with
          | zero => simp
          | succ k ih =>
            rw [show 𝒢          1 (k + 1) = insert (k + 1) (𝒢          1 k) by
              ext r; simp only [𝒵             , 𝖂                ]; omega]
            rw [𝕁                 (by simp)]
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hstep : 1 / 𝒜         ((k + 1 : ℕ) : ℝ) ≤
                2 * (𝒜         ((k + 1 : ℕ) : ℝ) - 𝒜         (k : ℝ)) := by
              have hd : 𝒜         ((k + 1 : ℕ) : ℝ) - 𝒜         (k : ℝ) =
                  1 / (𝒜         ((k + 1 : ℕ) : ℝ) + 𝒜         (k : ℝ)) := by
                rw [eq_div_iff (by positivity)]
                have : (𝒜         ((k + 1 : ℕ) : ℝ) - 𝒜         (k : ℝ)) *
                    (𝒜         ((k + 1 : ℕ) : ℝ) + 𝒜         (k : ℝ)) =
                    (𝒜         ((k + 1 : ℕ) : ℝ)) ^ 2 - (𝒜         (k : ℝ)) ^ 2 := by ring
                rw [this, 𝒾            hk1_pos.le, 𝒾            (𝓅               k)]; push_cast; ring
              rw [hd, mul_one_div, div_le_div_iff₀ (𝓋.mpr             hk1_pos) (by positivity)]
              nlinarith [𝒹                 (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith)]
            linarith
        calc ∑ r ∈ 𝒥          1 Q, 1 / 𝒜         (r : ℝ)
            ≤ ∑ r ∈ 𝒢          1 Q, 1 / 𝒜         (r : ℝ) :=
              𝓗                                    
                (fun r hr => by simp only [𝒲             , 𝒵             ] at hr ⊢; omega)
                (fun _ _ _ => by positivity)
          _ ≤ 2 * 𝒜         (Q : ℝ) := hIcc Q
      have hsum_r : ∑ r ∈ 𝒥          1 Q,
          ‖∑ j ∈ 𝒞            (N - r), e (g (a + (j + r))) * conj (e (g (a + j)))‖ ≤
          6 * A * (N : ℝ) * (Q : ℝ) * 𝒜         ((Q : ℝ) * lam3) +
          22 * 𝒜         (Q : ℝ) / 𝒜         lam3 := by
        calc ∑ r ∈ 𝒥          1 Q,
              ‖∑ j ∈ 𝒞            (N - r), e (g (a + (j + r))) * conj (e (g (a + j)))‖
            ≤ ∑ r ∈ 𝒥          1 Q,
                (6 * A * (N : ℝ) * 𝒜         ((r : ℝ) * lam3) + 11 / 𝒜         ((r : ℝ) * lam3)) :=
              𝒸                 hr_bd
          _ = (6 * A * (N : ℝ) * 𝒜         lam3) * (∑ r ∈ 𝒥          1 Q, 𝒜         (r : ℝ)) +
              (11 / 𝒜         lam3) * (∑ r ∈ 𝒥          1 Q, 1 / 𝒜         (r : ℝ)) := by
              rw [𝓘                     , 𝓁             , 𝓁             ]
              congr 1
              · refine 𝒬                rfl fun r _ => ?_
                rw [𝓆             (𝓅               r)]; ring
              · refine 𝒬                rfl fun r _ => ?_
                rw [𝓆             (𝓅               r)]; ring
          _ ≤ (6 * A * (N : ℝ) * 𝒜         lam3) * ((Q : ℝ) * 𝒜         (Q : ℝ)) +
              (11 / 𝒜         lam3) * (2 * 𝒜         (Q : ℝ)) := by
              gcongr
          _ = 6 * A * (N : ℝ) * (Q : ℝ) * 𝒜         ((Q : ℝ) * lam3) +
              22 * 𝒜         (Q : ℝ) / 𝒜         lam3 := by
              rw [𝓆             hQ_pos.le]; ring
      -- Substitute into hweyl and simplify using Qreal/2 ≤ Q ≤ Qreal
      have hsq_bd : ‖∑ j ∈ 𝒞            N, e (g (a + j))‖ ^ 2 ≤
          (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ)) + (144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) := by
        have hstep1 : ‖∑ j ∈ 𝒞            N, e (g (a + j))‖ ^ 2 ≤
            2 * (N : ℝ) ^ 2 / (Q : ℝ) +
            (4 * (N : ℝ) / (Q : ℝ)) * (6 * A * (N : ℝ) * (Q : ℝ) * 𝒜         ((Q : ℝ) * lam3) +
              22 * 𝒜         (Q : ℝ) / 𝒜         lam3) :=
          hweyl.trans (by gcongr)
        have hterm1 : 2 * (N : ℝ) ^ 2 / (Q : ℝ) ≤ 4 * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) := by
          have h1 : 1 / (Q : ℝ) ≤ 2 / Qreal := by
            rw [div_le_div_iff₀ hQ_pos (by linarith)]; linarith
          have h2 : 1 / Qreal = lam3 ^ (1 / 3 : ℝ) := by
            dsimp [Qreal]; rw [𝒶             hlam3.le, one_div, inv_inv]
          calc 2 * (N : ℝ) ^ 2 / (Q : ℝ) = 2 * (N : ℝ) ^ 2 * (1 / (Q : ℝ)) := by ring
            _ ≤ 2 * (N : ℝ) ^ 2 * (2 / Qreal) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * (N : ℝ) ^ 2 * (1 / Qreal) := by ring
            _ = 4 * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) := by rw [h2]
        have hterm2 : (4 * (N : ℝ) / (Q : ℝ)) * (6 * A * (N : ℝ) * (Q : ℝ) * 𝒜         ((Q : ℝ) * lam3)) ≤
            24 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) := by
          have hsimp : (4 * (N : ℝ) / (Q : ℝ)) * (6 * A * (N : ℝ) * (Q : ℝ) * 𝒜         ((Q : ℝ) * lam3)) =
              24 * A * (N : ℝ) ^ 2 * 𝒜         ((Q : ℝ) * lam3) := by
            field_simp [hQ_pos.ne']; ring
          rw [hsimp]
          have hsqQ : 𝒜         ((Q : ℝ) * lam3) ≤ lam3 ^ (1 / 3 : ℝ) := by
            calc 𝒜         ((Q : ℝ) * lam3) ≤ 𝒜         (Qreal * lam3) :=
                  𝒹                 (mul_le_mul_of_nonneg_right hQ_le hlam3.le)
              _ = lam3 ^ (1 / 3 : ℝ) := by
                  dsimp [Qreal]
                  rw [show lam3 ^ (-(1 / 3 : ℝ)) * lam3 = lam3 ^ (2 / 3 : ℝ) by
                    conv_lhs => arg 2; rw [← 𝓊             lam3]
                    rw [← 𝒷             hlam3]; norm_num,
                    𝒻                 (lam3 ^ (2 / 3 : ℝ)), ← 𝒰             hlam3.le]
                  norm_num
          exact mul_le_mul_of_nonneg_left hsqQ (by positivity)
        have hterm3 : (4 * (N : ℝ) / (Q : ℝ)) * (22 * 𝒜         (Q : ℝ) / 𝒜         lam3) ≤
            144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ)) := by
          have hsimp : (4 * (N : ℝ) / (Q : ℝ)) * (22 * 𝒜         (Q : ℝ) / 𝒜         lam3) =
              88 * (N : ℝ) / 𝒜         ((Q : ℝ) * lam3) := by
            rw [𝓆             hQ_pos.le]
            have hqsq : 𝒜         (Q : ℝ) * 𝒜         (Q : ℝ) = (Q : ℝ) := 𝔙                  hQ_pos.le
            field_simp [hQ_pos.ne', (𝓋.mpr             hQ_pos).ne', (𝓋.mpr             hlam3).ne']
            nlinarith [hqsq]
          rw [hsimp]
          have hlo : lam3 ^ (1 / 3 : ℝ) / 𝒜         2 ≤ 𝒜         ((Q : ℝ) * lam3) := by
            have h1 : (Qreal / 2) * lam3 = lam3 ^ (2 / 3 : ℝ) / 2 := by
              dsimp [Qreal]
              rw [div_mul_eq_mul_div]
              congr 1
              conv_lhs => arg 2; rw [← 𝓊             lam3]
              rw [← 𝒷             hlam3]; norm_num
            calc lam3 ^ (1 / 3 : ℝ) / 𝒜         2
                = 𝒜         (lam3 ^ (2 / 3 : ℝ) / 2) := by
                  rw [𝔔             (𝔟                hlam3.le _), 𝒻                 (lam3 ^ (2 / 3 : ℝ)),
                    ← 𝒰             hlam3.le]; norm_num
              _ = 𝒜         ((Qreal / 2) * lam3) := by rw [h1]
              _ ≤ 𝒜         ((Q : ℝ) * lam3) :=
                  𝒹                 (mul_le_mul_of_nonneg_right hQ_ge hlam3.le)
          have hsq2 : 𝒜         2 ≤ 3 / 2 := by rw [𝓥                 (by norm_num)]; norm_num
          have hinv : 1 / 𝒜         ((Q : ℝ) * lam3) ≤ 𝒜         2 * lam3 ^ (-(1 / 3 : ℝ)) := by
            have h1 := one_div_le_one_div_of_le (by positivity) hlo
            rw [one_div_div, div_eq_mul_inv (𝒜         2), ← 𝒶             hlam3.le] at h1
            exact h1
          calc 88 * (N : ℝ) / 𝒜         ((Q : ℝ) * lam3)
              = 88 * (N : ℝ) * (1 / 𝒜         ((Q : ℝ) * lam3)) := by ring
            _ ≤ 88 * (N : ℝ) * (𝒜         2 * lam3 ^ (-(1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ ≤ 144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ)) := by
                nlinarith [mul_nonneg hN_nn (𝔟                hlam3.le (-(1 / 3 : ℝ)))]
        rw [mul_add] at hstep1
        have hA4 : 4 * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) ≤ 4 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) := by
          nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (𝔟                hlam3.le (1 / 3 : ℝ))]
        linarith [show 0 ≤ A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) by positivity]
      -- Take square roots using √(X + Y) ≤ √X + √Y
      have hsq_le := 𝒹                 hsq_bd
      rw [𝓌            (norm_nonneg _)] at hsq_le
      have hsubadd : 𝒜         (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ) +
          144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) ≤
          𝒜         (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ)) +
          𝒜         (144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) := by
        have h1 : 0 ≤ 𝒜         (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ)) := 𝓉                _
        have h2 : 0 ≤ 𝒜         (144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) := 𝓉                _
        rw [𝓥                 (by positivity), add_sq,
          𝒾            (by positivity), 𝒾            (by positivity)]
        nlinarith
      have ha : 𝒜         (36 * A * (N : ℝ) ^ 2 * lam3 ^ (1 / 3 : ℝ)) =
          6 * 𝒜         A * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) := by
        rw [𝓆             (by positivity), 𝓆             (by positivity), 𝓆             (by norm_num),
          show 𝒜         36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, 𝓌            (by norm_num)],
          𝓌            hN_nn, 𝒻                 (lam3 ^ (1 / 3 : ℝ)), ← 𝒰             hlam3.le]
        norm_num
      have hb : 𝒜         (144 * (N : ℝ) * lam3 ^ (-(1 / 3 : ℝ))) =
          12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
        rw [𝓆             (by positivity), 𝓆             (by norm_num),
          show 𝒜         144 = 12 by rw [show (144 : ℝ) = 12 ^ 2 by norm_num, 𝓌            (by norm_num)],
          𝒻                 (lam3 ^ (-(1 / 3 : ℝ))), ← 𝒰             hlam3.le]
        norm_num
      linarith [hsq_le.trans hsubadd, ha, hb]

/-! ## Part 4: Dyadic bounds and proof of Cloitre's conjecture -/

private lemma second_diff_bounds_of_deriv2 (f f' f'' : ℝ → ℝ) (a N : ℕ) (lo hi : ℝ)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), lo ≤ f'' x ∧ f'' x ≤ hi) :
    ∀ j : ℕ, j + 2 < N →
      lo ≤ (f ((a + j + 2 : ℕ) : ℝ) - f ((a + j + 1 : ℕ) : ℝ)) -
           (f ((a + j + 1 : ℕ) : ℝ) - f ((a + j : ℕ) : ℝ)) ∧
      (f ((a + j + 2 : ℕ) : ℝ) - f ((a + j + 1 : ℕ) : ℝ)) -
      (f ((a + j + 1 : ℕ) : ℝ) - f ((a + j : ℕ) : ℝ)) ≤ hi := by
  intro j hj
  let x₀ : ℝ := ((a + j : ℕ) : ℝ)
  have hx₀_ge : (a : ℝ) ≤ x₀ := by dsimp [x₀]; exact_mod_cast 𝕓                a j
  have hx₀_le : x₀ + 2 ≤ ((a + N : ℕ) : ℝ) := by
    dsimp [x₀]; exact_mod_cast (show a + j + 2 ≤ a + N by omega)
  let d₁ : ℝ → ℝ := fun t => f (t + 1) - f t
  have hd₁ : ∀ t ∈ Set.Icc x₀ (x₀ + 1), HasDerivAt d₁ (f' (t + 1) - f' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => f (s + 1)) (f' (t + 1) * 1) t :=
      (hf (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).add_const 1)
    rw [mul_one] at h1
    exact h1.sub (hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hd₁_cont : ContinuousOn d₁ (Set.Icc x₀ (x₀ + 1)) := fun t ht =>
    (hd₁ t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope d₁ (fun t => f' (t + 1) - f' t)
    (by linarith : x₀ < x₀ + 1) hd₁_cont (fun t ht => hd₁ t (𝔂                       ht))
  have hc_ge : (a : ℝ) ≤ c := by linarith [hc.1]
  have hc_le : c + 1 ≤ ((a + N : ℕ) : ℝ) := by linarith [hc.2]
  have hf'_cont : ContinuousOn f' (Set.Icc c (c + 1)) := fun t ht =>
    (hf' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope2⟩ := exists_hasDerivAt_eq_slope f' f''
    (by linarith : c < c + 1) hf'_cont
    (fun t ht => hf' t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hξ_mem : ξ ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hcast1 : ((a + j + 1 : ℕ) : ℝ) = x₀ + 1 := by dsimp [x₀]; push_cast; ring
  have hcast2 : ((a + j + 2 : ℕ) : ℝ) = x₀ + 2 := by dsimp [x₀]; push_cast; ring
  have heq : (f ((a + j + 2 : ℕ) : ℝ) - f ((a + j + 1 : ℕ) : ℝ)) -
      (f ((a + j + 1 : ℕ) : ℝ) - f ((a + j : ℕ) : ℝ)) = f'' ξ := by
    rw [hcast1, hcast2]
    have h1 : f' (c + 1) - f' c = d₁ (x₀ + 1) - d₁ x₀ := by
      have hden : (x₀ + 1) - x₀ = 1 := by ring
      rw [hden, div_one] at hslope1; exact hslope1
    have h2 : f'' ξ = f' (c + 1) - f' c := by
      have hden : (c + 1) - c = 1 := by ring
      rw [hden, div_one] at hslope2; exact hslope2
    rw [h2, h1]; dsimp [d₁]; rw [show x₀ + 1 + 1 = x₀ + 2 by ring]
  rw [heq]
  exact hf'' ξ hξ_mem

private lemma third_diff_bounds_of_deriv3 (f f' f'' f''' : ℝ → ℝ) (a N : ℕ) (lo hi : ℝ)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), HasDerivAt f'' (f''' x) x)
    (hf''' : ∀ x ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ), lo ≤ f''' x ∧ f''' x ≤ hi) :
    ∀ j : ℕ, j + 3 < N →
      let d2 := fun k => (f ((a + k + 2 : ℕ) : ℝ) - f ((a + k + 1 : ℕ) : ℝ)) -
          (f ((a + k + 1 : ℕ) : ℝ) - f ((a + k : ℕ) : ℝ))
      lo ≤ d2 (j + 1) - d2 j ∧ d2 (j + 1) - d2 j ≤ hi := by
  intro j hj
  dsimp only
  let x₀ : ℝ := ((a + j : ℕ) : ℝ)
  have hx₀_ge : (a : ℝ) ≤ x₀ := by dsimp [x₀]; exact_mod_cast 𝕓                a j
  have hx₀_le : x₀ + 3 ≤ ((a + N : ℕ) : ℝ) := by
    dsimp [x₀]; exact_mod_cast (show a + j + 3 ≤ a + N by omega)
  let g₂ : ℝ → ℝ := fun t => (f (t + 2) - f (t + 1)) - (f (t + 1) - f t)
  let g₂' : ℝ → ℝ := fun t => (f' (t + 2) - f' (t + 1)) - (f' (t + 1) - f' t)
  have hg₂ : ∀ t ∈ Set.Icc x₀ (x₀ + 1), HasDerivAt g₂ (g₂' t) t := by
    intro t ht
    have h0 := hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : HasDerivAt (fun s => f (s + 1)) (f' (t + 1)) t := by
      simpa [𝓔                , mul_one] using
        (hf (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).add_const 1)
    have h2 : HasDerivAt (fun s => f (s + 2)) (f' (t + 2)) t := by
      simpa [𝓔                , mul_one] using
        (hf (t + 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).add_const 2)
    exact (h2.sub h1).sub (h1.sub h0)
  obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope g₂ g₂' (by linarith : x₀ < x₀ + 1)
    (fun t ht => (hg₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg₂ t (𝔂                       ht))
  let g₁ : ℝ → ℝ := fun t => f' (t + 1) - f' t
  let g₁' : ℝ → ℝ := fun t => f'' (t + 1) - f'' t
  have hg₁ : ∀ t ∈ Set.Icc c₁ (c₁ + 1), HasDerivAt g₁ (g₁' t) t := by
    intro t ht
    have h0 := hf' t ⟨by linarith [hc₁.1, ht.1], by linarith [hc₁.2, ht.2]⟩
    have h1 : HasDerivAt (fun s => f' (s + 1)) (f'' (t + 1)) t := by
      simpa [𝓔                , mul_one] using
        (hf' (t + 1) ⟨by linarith [hc₁.1, ht.1], by linarith [hc₁.2, ht.2]⟩).comp t
          ((hasDerivAt_id t).add_const 1)
    exact h1.sub h0
  obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope g₁ g₁' (by linarith : c₁ < c₁ + 1)
    (fun t ht => (hg₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg₁ t (𝔂                       ht))
  obtain ⟨ξ, hξ, hs3⟩ := exists_hasDerivAt_eq_slope f'' f''' (by linarith : c₂ < c₂ + 1)
    (fun t ht => (hf'' t ⟨by linarith [hc₁.1, hc₂.1, ht.1], by linarith [hc₁.2, hc₂.2, ht.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht => hf'' t ⟨by linarith [hc₁.1, hc₂.1, ht.1], by linarith [hc₁.2, hc₂.2, ht.2]⟩)
  have hξ_mem : ξ ∈ Set.Icc (a : ℝ) ((a + N : ℕ) : ℝ) :=
    ⟨by linarith [hc₁.1, hc₂.1, hξ.1], by linarith [hc₁.2, hc₂.2, hξ.2]⟩
  have hcast1 : ((a + j + 1 : ℕ) : ℝ) = x₀ + 1 := by dsimp [x₀]; push_cast; ring
  have hcast2 : ((a + j + 2 : ℕ) : ℝ) = x₀ + 2 := by dsimp [x₀]; push_cast; ring
  have hcast1a : ((a + (j + 1) : ℕ) : ℝ) = x₀ + 1 := by dsimp [x₀]; push_cast; ring
  have hcast1b : ((a + (j + 1) + 1 : ℕ) : ℝ) = x₀ + 2 := by dsimp [x₀]; push_cast; ring
  have hcast1c : ((a + (j + 1) + 2 : ℕ) : ℝ) = x₀ + 3 := by dsimp [x₀]; push_cast; ring
  have heq : (f ((a + (j + 1) + 2 : ℕ) : ℝ) - f ((a + (j + 1) + 1 : ℕ) : ℝ) -
      (f ((a + (j + 1) + 1 : ℕ) : ℝ) - f ((a + (j + 1) : ℕ) : ℝ))) -
      (f ((a + j + 2 : ℕ) : ℝ) - f ((a + j + 1 : ℕ) : ℝ) -
      (f ((a + j + 1 : ℕ) : ℝ) - f ((a + j : ℕ) : ℝ))) = f''' ξ := by
    rw [hcast1, hcast2, hcast1a, hcast1b, hcast1c]
    have h1 : g₂' c₁ = g₂ (x₀ + 1) - g₂ x₀ := by
      have hd : (x₀ + 1) - x₀ = 1 := by ring
      rw [hd, div_one] at hs1; exact hs1
    have h2 : g₁' c₂ = g₁ (c₁ + 1) - g₁ c₁ := by
      have hd : (c₁ + 1) - c₁ = 1 := by ring
      rw [hd, div_one] at hs2; exact hs2
    have h3 : f''' ξ = f'' (c₂ + 1) - f'' c₂ := by
      have hd : (c₂ + 1) - c₂ = 1 := by ring
      rw [hd, div_one] at hs3; exact hs3
    have h2' : g₂' c₁ = g₁ (c₁ + 1) - g₁ c₁ := by
      dsimp [g₂', g₁]; rw [show c₁ + 1 + 1 = c₁ + 2 by ring]
    rw [h3, show f'' (c₂ + 1) - f'' c₂ = g₁' c₂ from rfl, h2, ← h2', h1]
    dsimp [g₂]
    rw [show x₀ + 1 + 2 = x₀ + 3 by ring, show x₀ + 1 + 1 = x₀ + 2 by ring]
  rw [heq]
  exact hf''' ξ hξ_mem

private lemma sum_inv_Ico_pow2_le (L : ℕ) :
    ∑ h ∈ 𝒥          (1 : ℕ) (2 ^ L), (1 / (h : ℝ)) ≤ (L : ℝ) := by
  induction L with
  | zero => simp
  | succ k ih =>
    have hsplit : 𝒥          (1 : ℕ) (2 ^ (k + 1)) =
        𝒥          (1 : ℕ) (2 ^ k) ∪ 𝒥          (2 ^ k) (2 ^ (k + 1)) := by
      ext h
      simp only [𝒲             , 𝓎               ]
      have h1 : 1 ≤ 2 ^ k := 𝓧              k 2 (by norm_num)
      have h2 : 2 ^ k ≤ 2 ^ (k + 1) := 𝓱                    (by norm_num) (by omega)
      omega
    have hdisj : Disjoint (𝒥          (1 : ℕ) (2 ^ k)) (𝒥          (2 ^ k) (2 ^ (k + 1))) := by
      rw [𝓓                   ]
      intro h h1 h2
      simp only [𝒲             ] at h1 h2
      omega
    rw [hsplit, 𝓙                hdisj]
    have htail : ∑ h ∈ 𝒥          (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / (h : ℝ)) ≤ 1 := by
      have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      calc ∑ h ∈ 𝒥          (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / (h : ℝ))
          ≤ ∑ _h ∈ 𝒥          (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / ((2 ^ k : ℕ) : ℝ)) := by
            refine 𝒸                 fun h hh => ?_
            exact one_div_le_one_div_of_le h2k_pos (by exact_mod_cast (𝒲.mp              hh).1)
        _ = ((2 ^ (k + 1) - 2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ)) := by
            rw [𝓈               , Nat.card_Ico, nsmul_eq_mul]
        _ = 1 := by
            have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
            rw [hsub]; field_simp [h2k_pos.ne']
    push_cast
    linarith

private lemma exists_pow2_between {T : ℝ} (hT : 2 ≤ T) :
    ∃ L : ℕ, 1 ≤ L ∧ ((2 ^ L : ℕ) : ℝ) ≤ T ∧ T / 2 < ((2 ^ L : ℕ) : ℝ) ∧
      ((L + 1 : ℕ) : ℝ) ≤ 2 * 𝒩        T + 2 := by
  let m : ℕ := ⌊T⌋₊
  have hm2 : 2 ≤ m := 𝔮            (by exact_mod_cast hT)
  let L : ℕ := Nat.log 2 m
  have hL1 : 1 ≤ L := by
    have h1 : Nat.log 2 2 ≤ Nat.log 2 m := Nat.log_mono_right hm2
    have h2 : Nat.log 2 2 = 1 := by decide
    dsimp [L]; omega
  have hpow_le : 2 ^ L ≤ m := 𝕃                   2 (by omega)
  have hlt_pow : m < 2 ^ (L + 1) := 𝔨                        (by norm_num) m
  have hle_T : ((2 ^ L : ℕ) : ℝ) ≤ T :=
    (show ((2 ^ L : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast hpow_le).trans (𝔇            (by linarith))
  have hgt_T2 : T / 2 < ((2 ^ L : ℕ) : ℝ) := by
    have h1 : T < (m : ℝ) + 1 := 𝓲                    T
    have h2 : m + 1 ≤ 2 ^ (L + 1) := hlt_pow
    have h3 : (m : ℝ) + 1 ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 : ((2 ^ (L + 1) : ℕ) : ℝ) = 2 * ((2 ^ L : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    linarith
  have hL_log : ((L + 1 : ℕ) : ℝ) ≤ 2 * 𝒩        T + 2 := by
    have hlog_le : 𝒩        ((2 ^ L : ℕ) : ℝ) ≤ 𝒩        T :=
      𝓶               (by positivity) hle_T
    have hlog_pow : 𝒩        ((2 ^ L : ℕ) : ℝ) = (L : ℝ) * 𝒩        2 := by
      rw [𝕝           , 𝕘             , 𝔄           ]
    have hlog2 : (1 / 2 : ℝ) < 𝒩        2 := by linarith [𝕂                 ]
    have hL_bd : (L : ℝ) ≤ 2 * 𝒩        T := by nlinarith [𝓅               (α := ℝ) L]
    push_cast; linarith
  exact ⟨L, hL1, hle_T, hgt_T2, hL_log⟩

private lemma sum_Icc_dyadic_bound (g : ℕ → ℝ) (U : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h1 : |g 1| ≤ B)
    (hblk : ∀ J : ℕ, 1 ≤ J → J < U → |∑ k ∈ 𝓣          J (min (2 * J) U), g k| ≤ B) :
    |∑ k ∈ 𝒢          1 U, g k| ≤ ((Nat.log 2 U + 2 : ℕ) : ℝ) * B := by
  by_cases hU0 : U = 0
  · subst hU0; simp; positivity
  · have hU1 : 1 ≤ U := by omega
    have hdecomp : ∀ r : ℕ,
        ∑ k ∈ 𝒢          1 (min (2 ^ r) U), g k =
          g 1 + ∑ t ∈ 𝒞            r,
            ∑ k ∈ 𝓣          (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k := by
      intro r
      induction r with
      | zero =>
        simp [𝕖               hU1]
      | succ r ih =>
        rw [𝒿                    , ← add_assoc, ← ih]
        have hle : min (2 ^ r) U ≤ min (2 ^ (r + 1)) U :=
          min_le_min_right U (𝓱                    (by norm_num) (by omega))
        have h1_le : 1 ≤ min (2 ^ r) U := le_min (𝓧              r 2 (by norm_num)) hU1
        have hunion : 𝒢          1 (min (2 ^ (r + 1)) U) =
            𝒢          1 (min (2 ^ r) U) ∪ 𝓣          (min (2 ^ r) U) (min (2 ^ (r + 1)) U) := by
          ext k; simp only [𝒵             , 𝓎               , 𝓫             ]; omega
        have hdisj : Disjoint (𝒢          1 (min (2 ^ r) U))
            (𝓣          (min (2 ^ r) U) (min (2 ^ (r + 1)) U)) := by
          rw [𝓓                   ]; intro k hk1 hk2
          simp only [𝒵             ] at hk1; simp only [𝓫             ] at hk2; omega
        rw [hunion, 𝓙                hdisj]
    let R : ℕ := Nat.log 2 U
    have hU_lt : U < 2 ^ (R + 1) := 𝔨                        (by norm_num) U
    have hmin_eq : min (2 ^ (R + 1)) U = U := 𝔢                hU_lt.le
    conv_lhs => rw [← hmin_eq, hdecomp (R + 1)]
    have hterm : ∀ t ∈ 𝒞            (R + 1),
        |∑ k ∈ 𝓣          (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k| ≤ B := by
      intro t _
      by_cases ht : 2 ^ t < U
      · rw [𝕖               ht.le, show 2 ^ (t + 1) = 2 * 2 ^ t by rw [pow_succ]; ring]
        exact hblk (2 ^ t) (𝓧              t 2 (by norm_num)) ht
      · have hle : U ≤ 2 ^ t := by omega
        have hle2 : U ≤ 2 ^ (t + 1) := hle.trans (𝓱                    (by norm_num) (by omega))
        rw [𝔢                hle, 𝔢                hle2]
        simp [hB]
    calc |g 1 + ∑ t ∈ 𝒞            (R + 1),
            ∑ k ∈ 𝓣          (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k|
        ≤ |g 1| + |∑ t ∈ 𝒞            (R + 1),
            ∑ k ∈ 𝓣          (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k| := abs_add_le _ _
      _ ≤ B + ∑ t ∈ 𝒞            (R + 1),
            |∑ k ∈ 𝓣          (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k| := by
            linarith [𝓡                        
              (fun t => ∑ k ∈ 𝓣          (min (2 ^ t) U) (min (2 ^ (t + 1)) U), g k)
              (𝒞            (R + 1))]
      _ ≤ B + ∑ _t ∈ 𝒞            (R + 1), B := by
            linarith [𝒸                 hterm]
      _ = ((R + 2 : ℕ) : ℝ) * B := by
            rw [𝓈               , 𝓖                , nsmul_eq_mul]; push_cast; ring

private lemma hasDerivAt_const_div_pow (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => c / t ^ k) (-(k : ℝ) * c / x ^ (k + 1)) x := by
  have h1 := (hasDerivAt_const x c).div (hasDerivAt_pow k x) (pow_ne_zero k hx)
  have hsimp : (0 * x ^ k - c * ((k : ℝ) * x ^ (k - 1))) / (x ^ k) ^ 2 =
      -(k : ℝ) * c / x ^ (k + 1) := by
    cases k with
    | zero => simp
    | succ m =>
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, pow_succ, pow_succ]
      field_simp [hx]
      ring
  rwa [hsimp] at h1

private lemma sum_Ioc_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (J U : ℕ) :
    ∑ k ∈ 𝓣          J (min (2 * J) U), f k =
      ∑ j ∈ 𝒞            (min (2 * J) U - J), f (J + 1 + j) := by
  refine 𝓑              (fun k _ => k - (J + 1)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [𝓫             ] at hk; rw [𝒦               ]
    rcases min_choice (2 * J) U with h | h <;> simp only [h] at hk ⊢ <;> omega
  · intro k1 h1 k2 h2 h
    rw [𝓫             ] at h1 h2; omega
  · intro j hj
    rw [𝒦               ] at hj
    refine ⟨J + 1 + j, 𝓫.mpr              ⟨by omega, ?_⟩, by omega⟩
    rcases min_choice (2 * J) U with h | h <;> simp only [h] at hj ⊢ <;> omega
  · intro k hk
    rw [𝓫             ] at hk; congr 1; omega

private lemma vdc_sq_third_bound (c : ℝ) (hc : 0 < c) (J N : ℕ) (hJ1 : 1 ≤ J) (hNJ : N ≤ J) :
    let lam3 : ℝ := 24 * c / (243 * (J : ℝ) ^ 5)
    ‖∑ j ∈ 𝒞            N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2)‖ ≤
      6 * 𝒜         243 * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
      12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) := by
  intro lam3
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hlam3_pos : 0 < lam3 := by dsimp [lam3]; positivity
  apply vdc_third_diff_abs (fun k : ℕ => c / (k : ℝ) ^ 2) (J + 1) N hlam3_pos (by norm_num : (1 : ℝ) ≤ 243)
  right
  have hderiv_bd := third_diff_bounds_of_deriv3
    (fun x => c / x ^ 2) (fun x => -2 * c / x ^ 3)
    (fun x => 6 * c / x ^ 4) (fun x => -24 * c / x ^ 5)
    (J + 1) N (-(243 * lam3)) (-lam3)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow c 2 hx_pos.ne'
      have hs : -((2 : ℕ) : ℝ) * c / x ^ (2 + 1) = -2 * c / x ^ 3 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow (-2 * c) 3 hx_pos.ne'
      have hs : -((3 : ℕ) : ℝ) * (-2 * c) / x ^ (3 + 1) = 6 * c / x ^ 4 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow (6 * c) 4 hx_pos.ne'
      have hs : -((4 : ℕ) : ℝ) * (6 * c) / x ^ (4 + 1) = -24 * c / x ^ 5 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_ge : (J : ℝ) ≤ x := by
        have : (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔹           J
        linarith [hx.1]
      have hx_le : x ≤ 3 * (J : ℝ) := by
        have : ((J + 1 + N : ℕ) : ℝ) ≤ 3 * (J : ℝ) := by
          have : J + 1 + N ≤ 3 * J := by omega
          exact_mod_cast this
        linarith [hx.2]
      have hx_pos : 0 < x := lt_of_lt_of_le hJ_pos hx_ge
      have hx5_ge : (J : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ hJ_pos.le hx_ge 5
      have hx5_le : x ^ 5 ≤ 243 * (J : ℝ) ^ 5 := by
        have := pow_le_pow_left₀ hx_pos.le hx_le 5
        have h35 : (3 * (J : ℝ)) ^ 5 = 243 * (J : ℝ) ^ 5 := by ring
        linarith
      have hup : 24 * c / x ^ 5 ≤ 24 * c / (J : ℝ) ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx5_ge
      have hlo : 24 * c / (243 * (J : ℝ) ^ 5) ≤ 24 * c / x ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx5_le
      have heq1 : 243 * lam3 = 24 * c / (J : ℝ) ^ 5 := by dsimp [lam3]; field_simp [hJ_pos.ne']
      have heq2 : -24 * c / x ^ 5 = -(24 * c / x ^ 5) := by ring
      rw [heq2]
      constructor <;> linarith)
  intro j hj
  have h := hderiv_bd j hj
  dsimp only at h ⊢
  constructor <;> linarith

private lemma vdc_sq_second_bound (c : ℝ) (hc : 0 < c) (J N : ℕ) (hJ1 : 1 ≤ J) (hNJ : N ≤ J) :
    let lam2 : ℝ := 6 * c / (81 * (J : ℝ) ^ 4)
    ‖∑ j ∈ 𝒞            N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2)‖ ≤
      6 * 81 * (N : ℝ) * 𝒜         lam2 + 11 / 𝒜         lam2 := by
  intro lam2
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hlam2_pos : 0 < lam2 := by dsimp [lam2]; positivity
  apply vdc_second_diff_abs (fun k : ℕ => c / (k : ℝ) ^ 2) (J + 1) N hlam2_pos (by norm_num : (1 : ℝ) ≤ 81)
  left
  exact second_diff_bounds_of_deriv2
    (fun x => c / x ^ 2) (fun x => -2 * c / x ^ 3) (fun x => 6 * c / x ^ 4)
    (J + 1) N lam2 (81 * lam2)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow c 2 hx_pos.ne'
      have hs : -((2 : ℕ) : ℝ) * c / x ^ (2 + 1) = -2 * c / x ^ 3 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h := hasDerivAt_const_div_pow (-2 * c) 3 hx_pos.ne'
      have hs : -((3 : ℕ) : ℝ) * (-2 * c) / x ^ (3 + 1) = 6 * c / x ^ 4 := by push_cast; ring
      rwa [hs] at h)
    (fun x hx => by
      have hx_ge : (J : ℝ) ≤ x := by
        have : (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔹           J
        linarith [hx.1]
      have hx_le : x ≤ 3 * (J : ℝ) := by
        have : ((J + 1 + N : ℕ) : ℝ) ≤ 3 * (J : ℝ) := by
          have : J + 1 + N ≤ 3 * J := by omega
          exact_mod_cast this
        linarith [hx.2]
      have hx_pos : 0 < x := lt_of_lt_of_le hJ_pos hx_ge
      have hx4_ge : (J : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hJ_pos.le hx_ge 4
      have hx4_le : x ^ 4 ≤ 81 * (J : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ hx_pos.le hx_le 4
        have h34 : (3 * (J : ℝ)) ^ 4 = 81 * (J : ℝ) ^ 4 := by ring
        linarith
      have hup : 6 * c / x ^ 4 ≤ 6 * c / (J : ℝ) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx4_ge
      have hlo : 6 * c / (81 * (J : ℝ) ^ 4) ≤ 6 * c / x ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx4_le
      have heq1 : 81 * lam2 = 6 * c / (J : ℝ) ^ 4 := by dsimp [lam2]; field_simp [hJ_pos.ne']
      constructor <;> linarith)

private lemma vdc_sqrt_second_bound (c : ℝ) (hc : 0 < c) (J N : ℕ) (hJ1 : 1 ≤ J) (hNJ : N ≤ J) :
    let lam2 : ℝ := c / (24 * (J : ℝ) ^ (5 / 2 : ℝ))
    ‖∑ j ∈ 𝒞            N, e (c / 𝒜         ((J + 1 + j : ℕ) : ℝ))‖ ≤
      6 * 18 * (N : ℝ) * 𝒜         lam2 + 11 / 𝒜         lam2 := by
  intro lam2
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hlam2_pos : 0 < lam2 := by dsimp [lam2]; positivity
  have hrewrite : ∑ j ∈ 𝒞            N, e (c / 𝒜         ((J + 1 + j : ℕ) : ℝ)) =
      ∑ j ∈ 𝒞            N, e ((fun k : ℕ => c * (k : ℝ) ^ (-(1 / 2 : ℝ))) ((J + 1) + j)) := by
    refine 𝒬                rfl fun j _ => ?_
    have hk_pos : (0 : ℝ) < ((J + 1 + j : ℕ) : ℝ) := by positivity
    congr 1
    dsimp only
    rw [𝒶             hk_pos.le, ← 𝒻                , ← div_eq_mul_inv]
  rw [hrewrite]
  apply vdc_second_diff_abs (fun k : ℕ => c * (k : ℝ) ^ (-(1 / 2 : ℝ))) (J + 1) N
    hlam2_pos (by norm_num : (1 : ℝ) ≤ 18)
  left
  exact second_diff_bounds_of_deriv2
    (fun x => c * x ^ (-(1 / 2 : ℝ)))
    (fun x => -(1 / 2 : ℝ) * c * x ^ (-(3 / 2 : ℝ)))
    (fun x => (3 / 4 : ℝ) * c * x ^ (-(5 / 2 : ℝ)))
    (J + 1) N lam2 (18 * lam2)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h1 := (𝓽                          (p := -(1 / 2 : ℝ)) (Or.inl hx_pos.ne')).const_mul c
      have hs : c * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) =
          -(1 / 2 : ℝ) * c * x ^ (-(3 / 2 : ℝ)) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
      rwa [hs] at h1)
    (fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < ((J + 1 : ℕ) : ℝ)) hx.1
      have h1 := (𝓽                          (p := -(3 / 2 : ℝ)) (Or.inl hx_pos.ne')).const_mul (-(1 / 2 : ℝ) * c)
      have hs : -(1 / 2 : ℝ) * c * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) =
          (3 / 4 : ℝ) * c * x ^ (-(5 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
      rwa [hs] at h1)
    (fun x hx => by
      have hx_ge : (J : ℝ) ≤ x := by
        have : (J : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔹           J
        linarith [hx.1]
      have hx_le : x ≤ 3 * (J : ℝ) := by
        have : ((J + 1 + N : ℕ) : ℝ) ≤ 3 * (J : ℝ) := by
          have : J + 1 + N ≤ 3 * J := by omega
          exact_mod_cast this
        linarith [hx.2]
      have hx_pos : 0 < x := lt_of_lt_of_le hJ_pos hx_ge
      have h3_52 : (3 : ℝ) ^ (5 / 2 : ℝ) ≤ 18 := by
        have h1 : (3 : ℝ) ^ (5 / 2 : ℝ) = 9 * 𝒜         3 := by
          rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, 𝒷             (by norm_num),
            𝔖            , ← 𝒻                ]; norm_num
        have h2 : 𝒜         3 ≤ 2 := by rw [𝓥                 (by norm_num)]; norm_num
        linarith
      have hlo : lam2 ≤ (3 / 4 : ℝ) * c * x ^ (-(5 / 2 : ℝ)) := by
        have hx_p : x ^ (5 / 2 : ℝ) ≤ 18 * (J : ℝ) ^ (5 / 2 : ℝ) := by
          calc x ^ (5 / 2 : ℝ) ≤ (3 * (J : ℝ)) ^ (5 / 2 : ℝ) :=
                𝒴                 hx_pos.le hx_le (by norm_num)
            _ = (3 : ℝ) ^ (5 / 2 : ℝ) * (J : ℝ) ^ (5 / 2 : ℝ) :=
                𝓇             (by norm_num) hJ_pos.le
            _ ≤ 18 * (J : ℝ) ^ (5 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h3_52 (by positivity)
        rw [𝒶             hx_pos.le, ← div_eq_mul_inv]
        dsimp [lam2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hc]
      have hhi : (3 / 4 : ℝ) * c * x ^ (-(5 / 2 : ℝ)) ≤ 18 * lam2 := by
        have hx_p : (J : ℝ) ^ (5 / 2 : ℝ) ≤ x ^ (5 / 2 : ℝ) :=
          𝒴                 hJ_pos.le hx_ge (by norm_num)
        rw [𝒶             hx_pos.le, ← div_eq_mul_inv]
        have heq : 18 * lam2 = (3 / 4 : ℝ) * c / (J : ℝ) ^ (5 / 2 : ℝ) := by
          dsimp [lam2]; ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hx_p
      exact ⟨hlo, hhi⟩)

private lemma sawtooth_block_sq_mid_exp (n J N h : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hNJ : N ≤ J)
    (hJ_hi : (J : ℝ) ≤ (n : ℝ) ^ (4 / 7 : ℝ)) (hh1 : 1 ≤ h)
    (hh_leT : (h : ℝ) ≤ (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ))) :
    ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
      120 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  let T : ℝ := (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ))
  let c : ℝ := (h : ℝ) * (n : ℝ) ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let lam3 : ℝ := 24 * c / (243 * (J : ℝ) ^ 5)
  have hlam3_pos : 0 < lam3 := by dsimp [lam3]; positivity
  have hJn_pow : (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
    calc (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ)
        ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right (𝒴                 hJ_pos.le hJ_hi (by norm_num)) (by positivity)
      _ = (n : ℝ) ^ (22 / 49 : ℝ) := by rw [← 𝒰             hn_pos.le, ← 𝒷             hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (10 / 21 : ℝ) := 𝒳                                hn_ge1 (by norm_num)
  have hrewrite : ∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)) =
      ∑ j ∈ 𝒞            N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2) := by
    refine 𝒬                rfl fun j _ => ?_
    dsimp [c]; congr 1; ring
  rw [hrewrite]
  have hvdc := vdc_sq_third_bound c hc_pos J N hJ1 hNJ
  have hlam3_le : lam3 ≤ T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5 := by
    dsimp [lam3, c]
    have h1 : 24 * ((h : ℝ) * (n : ℝ) ^ 2) / (243 * (J : ℝ) ^ 5) ≤
        ((h : ℝ) * (n : ℝ) ^ 2) / (J : ℝ) ^ 5 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hh_pos (pow_pos hn_pos 2), pow_pos hJ_pos 5]
    exact h1.trans (by gcongr)
  have hlam3_ge : (1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5) ≤ lam3 := by
    dsimp [lam3, c]
    have h1 : 1 * (n : ℝ) ^ 2 ≤ (h : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hh_ge1 (by positivity)
    have h2 : (1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5) =
        24 * (1 * (n : ℝ) ^ 2) / (384 * (J : ℝ) ^ 5) := by ring
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hn_pos 2, pow_pos hJ_pos 5]
  have hsq243 : 𝒜         243 ≤ 16 := by rw [𝓥                 (by norm_num)]; norm_num
  have ht1 : 6 * 𝒜         243 * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) ≤ 96 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hpow1 : lam3 ^ (1 / 6 : ℝ) ≤ (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (1 / 6 : ℝ) :=
      𝒴                 hlam3_pos.le hlam3_le (by norm_num)
    have hsimp1 : (J : ℝ) * (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (1 / 6 : ℝ) =
        (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) := by
      dsimp [T]
      rw [div_eq_mul_inv, 𝓇             (by positivity) (by positivity),
        𝓇             (by positivity) (by positivity),
        𝓇             (by positivity) (by positivity),
        𝔗             (by positivity),
        ← 𝒰             hJ_pos.le, ← 𝒰             hn_pos.le,
        ← 𝒽                 (n : ℝ) 2, ← 𝒰             hn_pos.le,
        ← 𝒽                 (J : ℝ) 5, ← 𝒰             hJ_pos.le,
        ← 𝒶             hJ_pos.le]
      push_cast
      have hcomb : (J : ℝ) * ((J : ℝ) ^ ((5 / 7 : ℝ) * (1 / 6 : ℝ)) *
          (n : ℝ) ^ (-(2 / 7 : ℝ) * (1 / 6 : ℝ)) * (n : ℝ) ^ ((2 : ℝ) * (1 / 6 : ℝ)) *
          (J : ℝ) ^ (-((5 : ℝ) * (1 / 6 : ℝ)))) =
          ((J : ℝ) ^ (1 : ℝ) * (J : ℝ) ^ ((5 / 7 : ℝ) * (1 / 6 : ℝ)) * (J : ℝ) ^ (-((5 : ℝ) * (1 / 6 : ℝ)))) *
          ((n : ℝ) ^ (-(2 / 7 : ℝ) * (1 / 6 : ℝ)) * (n : ℝ) ^ ((2 : ℝ) * (1 / 6 : ℝ))) := by
        rw [𝓊            ]; ring
      rw [hcomb, ← 𝒷             hJ_pos, ← 𝒷             hJ_pos, ← 𝒷             hn_pos]
      norm_num
    calc 6 * 𝒜         243 * (N : ℝ) * lam3 ^ (1 / 6 : ℝ)
        ≤ 6 * 16 * (J : ℝ) * (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (1 / 6 : ℝ) := by
          have : 6 * 𝒜         243 * (N : ℝ) ≤ 6 * 16 * (J : ℝ) := by nlinarith
          exact mul_le_mul this hpow1 (by positivity) (by positivity)
      _ = 96 * ((J : ℝ) * (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (1 / 6 : ℝ)) := by ring
      _ = 96 * ((J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ)) := by rw [hsimp1]
      _ ≤ 96 * (n : ℝ) ^ (10 / 21 : ℝ) := by linarith
  have ht2 : 12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) ≤ 24 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hpow2 : lam3 ^ (-(1 / 6 : ℝ)) ≤ ((1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5)) ^ (-(1 / 6 : ℝ)) := by
      rw [𝒶             hlam3_pos.le, 𝒶             (by positivity)]
      exact inv_anti₀ (by positivity) (𝒴                 (by positivity) hlam3_ge (by norm_num))
    have h16 : (1 / 16 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 2 := by
      rw [𝒶             (by norm_num), one_div, 𝔗             (by norm_num), inv_inv]
      calc (16 : ℝ) ^ (1 / 6 : ℝ) ≤ (64 : ℝ) ^ (1 / 6 : ℝ) :=
            𝒴                 (by norm_num) (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by norm_num
        _ = 2 := by rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
    have hsimp2 : 𝒜         (J : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (-(1 / 6 : ℝ)) =
        (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [𝒻                , div_eq_mul_inv ((n : ℝ) ^ 2), 𝓇             (by positivity) (by positivity),
        𝔗             (by positivity), ← 𝒽                 (n : ℝ) 2, ← 𝒰             hn_pos.le,
        ← 𝒽                 (J : ℝ) 5, ← 𝒰             hJ_pos.le, ← 𝒶             hJ_pos.le]
      push_cast
      have hcomb : (J : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ ((2 : ℝ) * -(1 / 6 : ℝ)) *
          (J : ℝ) ^ (-((5 : ℝ) * -(1 / 6 : ℝ)))) =
          ((J : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (-((5 : ℝ) * -(1 / 6 : ℝ)))) *
          (n : ℝ) ^ ((2 : ℝ) * -(1 / 6 : ℝ)) := by ring
      rw [hcomb, ← 𝒷             hJ_pos]; norm_num
    have hpow_le : (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
      calc (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
          ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (𝒴                 hJ_pos.le hJ_hi (by norm_num)) (by positivity)
        _ = (n : ℝ) ^ (3 / 7 : ℝ) := by rw [← 𝒰             hn_pos.le, ← 𝒷             hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (10 / 21 : ℝ) := 𝒳                                hn_ge1 (by norm_num)
    have hsqN : 𝒜         (N : ℝ) ≤ 𝒜         (J : ℝ) := 𝒹                 hNJ_r
    calc 12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ))
        ≤ 12 * 𝒜         (J : ℝ) * ((1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5)) ^ (-(1 / 6 : ℝ)) :=
          mul_le_mul (by linarith) hpow2 (by positivity) (by positivity)
      _ = 12 * (1 / 16 : ℝ) ^ (-(1 / 6 : ℝ)) *
          (𝒜         (J : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 5) ^ (-(1 / 6 : ℝ))) := by
          rw [𝓇             (by norm_num) (by positivity)]; ring
      _ ≤ 12 * 2 * ((J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
          rw [hsimp2]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 24 * (n : ℝ) ^ (10 / 21 : ℝ) := by linarith
  dsimp only at hvdc
  change ‖∑ j ∈ 𝒞            N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2)‖ ≤
    6 * 𝒜         243 * (N : ℝ) * lam3 ^ (1 / 6 : ℝ) +
    12 * 𝒜         (N : ℝ) * lam3 ^ (-(1 / 6 : ℝ)) at hvdc
  linarith

private lemma sawtooth_block_sq_mid (n J N : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hNJ : N ≤ J)
    (hJ_lo : (n : ℝ) ^ (4 / 9 : ℝ) < (J : ℝ)) (hJ_hi : (J : ℝ) ≤ (n : ℝ) ^ (4 / 7 : ℝ)) :
    |∑ j ∈ 𝒞            N, psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)| ≤
      1000000 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_ge242 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ 𝒩        (n : ℝ) := 𝓵               hn_ge1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
  let T : ℝ := (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ))
  have hT_ge2 : 2 ≤ T := by
    have h1 : (n : ℝ) ^ (20 / 63 : ℝ) ≤ (J : ℝ) ^ (5 / 7 : ℝ) := by
      calc (n : ℝ) ^ (20 / 63 : ℝ)
          = ((n : ℝ) ^ (4 / 9 : ℝ)) ^ (5 / 7 : ℝ) := by rw [← 𝒰             hn_pos.le]; norm_num
        _ ≤ (J : ℝ) ^ (5 / 7 : ℝ) := 𝒴                 (by positivity) hJ_lo.le (by norm_num)
    have h2 : (n : ℝ) ^ (2 / 63 : ℝ) ≤ T := by
      calc (n : ℝ) ^ (2 / 63 : ℝ)
          = (n : ℝ) ^ (20 / 63 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ)) := by rw [← 𝒷             hn_pos]; norm_num
        _ ≤ (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 63 : ℝ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (𝓊             2).symm
        _ ≤ (2 : ℝ) ^ (4 / 3 : ℝ) := 𝒳                                (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (2 / 63 : ℝ) := by
            rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (2 / 63 : ℝ) := 𝒴                 (by positivity) hn_ge242 (by norm_num)
    linarith
  have hT_le : T ≤ (n : ℝ) ^ 2 := by
    have h1 : (J : ℝ) ^ (5 / 7 : ℝ) ≤ (n : ℝ) ^ (20 / 49 : ℝ) := by
      calc (J : ℝ) ^ (5 / 7 : ℝ)
          ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (5 / 7 : ℝ) := 𝒴                 hJ_pos.le hJ_hi (by norm_num)
        _ = (n : ℝ) ^ (20 / 49 : ℝ) := by rw [← 𝒰             hn_pos.le]; norm_num
    have h2 : (n : ℝ) ^ (-(2 / 7 : ℝ)) ≤ 1 := by
      rw [𝒶             hn_pos.le]
      exact inv_le_one_of_one_le₀ (𝓦                hn_ge1 (by norm_num))
    have h3 : (n : ℝ) ^ (20 / 49 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      𝒳                                hn_ge1 (by norm_num)
    rw [𝔖            ] at h3
    calc T = (J : ℝ) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(2 / 7 : ℝ)) := rfl
      _ ≤ (n : ℝ) ^ (20 / 49 : ℝ) * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ 2 := by linarith
  obtain ⟨L, hL1, hH_le, hH_gt, hL_log⟩ := exists_pow2_between hT_ge2
  let H : ℕ := 2 ^ L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by dsimp [H]; positivity)
  have hL_bd : ((L + 1 : ℕ) : ℝ) ≤ 4 * (𝒩        (n : ℝ) + 1) := by
    have h1 : 𝒩        T ≤ 𝒩        ((n : ℝ) ^ 2) := 𝓶               (by linarith) hT_le
    rw [𝔄           ] at h1; push_cast at h1; linarith
  have het := erdos_turan_sawtooth (𝒞            N)
    (fun j => (n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2) hL1
  simp only [𝓖                ] at het
  have hJn_pow : (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
    calc (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ)
        ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right (𝒴                 hJ_pos.le hJ_hi (by norm_num)) (by positivity)
      _ = (n : ℝ) ^ (22 / 49 : ℝ) := by rw [← 𝒰             hn_pos.le, ← 𝒷             hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (10 / 21 : ℝ) := 𝒳                                hn_ge1 (by norm_num)
  have hexp_bd : ∀ h ∈ 𝒥          1 H,
      ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
        120 * (n : ℝ) ^ (10 / 21 : ℝ) := fun h hh =>
    sawtooth_block_sq_mid_exp n J N h hn hJ1 hNJ hJ_hi (𝒲.mp              hh).1
      ((show (h : ℝ) ≤ (H : ℝ) by exact_mod_cast (𝒲.mp              hh).2.le).trans hH_le)
  have hterm0 : (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ) ≤
      48 * (𝒩        (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hJT : (J : ℝ) / T = (J : ℝ) ^ (2 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) := by
      dsimp [T]
      rw [div_eq_mul_inv, mul_inv, ← 𝒶             hJ_pos.le, ← 𝒶             hn_pos.le,
        neg_neg, ← mul_assoc]
      conv_lhs => arg 1; arg 1; rw [← 𝓊             (J : ℝ)]
      rw [← 𝒷             hJ_pos]; norm_num
    have hNH : (N : ℝ) / (H : ℝ) ≤ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have h1 : (N : ℝ) / (H : ℝ) ≤ (J : ℝ) / (T / 2) :=
        div_le_div₀ hJ_pos.le hNJ_r (by linarith) hH_gt.le
      have h2 : (J : ℝ) / (T / 2) = 2 * ((J : ℝ) / T) := by ring
      linarith
    calc (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ)
        = 6 * ((L + 1 : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ)) := by ring
      _ ≤ 6 * (4 * (𝒩        (n : ℝ) + 1)) * (2 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
          mul_le_mul (by linarith) hNH (by positivity) (by positivity)
      _ = 48 * (𝒩        (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hterm_sum : 13 * ((L + 1 : ℕ) : ℝ) *
      ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
        ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
      24960 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h1 : ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
          ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
        (L : ℝ) * (120 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
      calc ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖
          ≤ ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * (120 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            𝒸                 fun h hh => mul_le_mul_of_nonneg_left (hexp_bd h hh) (by positivity)
        _ = (∑ h ∈ 𝒥          1 H, (1 / (h : ℝ))) * (120 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
            rw [𝓹             ]
        _ ≤ (L : ℝ) * (120 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_inv_Ico_pow2_le L) (by positivity)
    have hL_le : (L : ℝ) ≤ 4 * (𝒩        (n : ℝ) + 1) := by
      have : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    calc 13 * ((L + 1 : ℕ) : ℝ) *
          ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖
        ≤ 13 * (4 * (𝒩        (n : ℝ) + 1)) * (4 * (𝒩        (n : ℝ) + 1) * (120 * (n : ℝ) ^ (10 / 21 : ℝ))) :=
          mul_le_mul (by linarith)
            (h1.trans (mul_le_mul_of_nonneg_right hL_le (by positivity)))
            (𝓬                 fun _ _ => by positivity) (by positivity)
      _ = 24960 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hlog_sq : 𝒩        (n : ℝ) + 1 ≤ (𝒩        (n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [het, hterm0, hterm_sum, show 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) by positivity]

private lemma sawtooth_block_sq_large (n J N : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hNJ : N ≤ J)
    (hJ_lo : (n : ℝ) ^ (4 / 7 : ℝ) < (J : ℝ)) (hJ_hi : (J : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ j ∈ 𝒞            N, psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)| ≤
      1000000 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_ge242 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ 𝒩        (n : ℝ) := 𝓵               hn_ge1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
  let T : ℝ := (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))
  have hT_ge2 : 2 ≤ T := by
    have h1 : (n : ℝ) ^ (16 / 21 : ℝ) ≤ (J : ℝ) ^ (4 / 3 : ℝ) := by
      calc (n : ℝ) ^ (16 / 21 : ℝ)
          = ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (4 / 3 : ℝ) := by rw [← 𝒰             hn_pos.le]; norm_num
        _ ≤ (J : ℝ) ^ (4 / 3 : ℝ) := 𝒴                 (by positivity) hJ_lo.le (by norm_num)
    have h2 : (n : ℝ) ^ (2 / 21 : ℝ) ≤ T := by
      calc (n : ℝ) ^ (2 / 21 : ℝ)
          = (n : ℝ) ^ (16 / 21 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [← 𝒷             hn_pos]; norm_num
        _ ≤ (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 21 : ℝ) := by
      calc (2 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (2 / 21 : ℝ) := by
            rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (2 / 21 : ℝ) := 𝒴                 (by positivity) hn_ge242 (by norm_num)
    linarith
  have hT_le : T ≤ (n : ℝ) ^ 2 := by
    have h1 : (J : ℝ) ^ (4 / 3 : ℝ) ≤ (n : ℝ) ^ (8 / 9 : ℝ) := by
      calc (J : ℝ) ^ (4 / 3 : ℝ)
          ≤ ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (4 / 3 : ℝ) := 𝒴                 hJ_pos.le hJ_hi (by norm_num)
        _ = (n : ℝ) ^ (8 / 9 : ℝ) := by rw [← 𝒰             hn_pos.le]; norm_num
    have h2 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      rw [𝒶             hn_pos.le]
      exact inv_le_one_of_one_le₀ (𝓦                hn_ge1 (by norm_num))
    have h3 : (n : ℝ) ^ (8 / 9 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      𝒳                                hn_ge1 (by norm_num)
    rw [𝔖            ] at h3
    calc T = (J : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := rfl
      _ ≤ (n : ℝ) ^ (8 / 9 : ℝ) * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (n : ℝ) ^ 2 := by linarith
  obtain ⟨L, hL1, hH_le, hH_gt, hL_log⟩ := exists_pow2_between hT_ge2
  let H : ℕ := 2 ^ L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by dsimp [H]; positivity)
  have hL_bd : ((L + 1 : ℕ) : ℝ) ≤ 4 * (𝒩        (n : ℝ) + 1) := by
    have h1 : 𝒩        T ≤ 𝒩        ((n : ℝ) ^ 2) := 𝓶               (by linarith) hT_le
    rw [𝔄           ] at h1; push_cast at h1; linarith
  have het := erdos_turan_sawtooth (𝒞            N)
    (fun j => (n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2) hL1
  simp only [𝓖                ] at het
  have hmain_pow : (n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h1 : (J : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (-(1 / 3 : ℝ)) := by
      rw [𝒶             hJ_pos.le, 𝒶             (by positivity)]
      exact inv_anti₀ (by positivity) (𝒴                 (by positivity) hJ_lo.le (by norm_num))
    calc (n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (4 / 7 : ℝ)) ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n : ℝ) ^ (10 / 21 : ℝ) := by rw [← 𝒰             hn_pos.le, ← 𝒷             hn_pos]; norm_num
  have hexp_bd : ∀ h ∈ 𝒥          1 H,
      ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
        530 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    intro h hh
    have hh1 : 1 ≤ h := (𝒲.mp              hh).1
    have hhH : h < H := (𝒲.mp              hh).2
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hh_leT : (h : ℝ) ≤ T := (show (h : ℝ) ≤ (H : ℝ) by exact_mod_cast hhH.le).trans hH_le
    let c : ℝ := (h : ℝ) * (n : ℝ) ^ 2
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let lam2 : ℝ := 6 * c / (81 * (J : ℝ) ^ 4)
    have hrewrite : ∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)) =
        ∑ j ∈ 𝒞            N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2) := by
      refine 𝒬                rfl fun j _ => ?_
      dsimp [c]; congr 1; ring
    rw [hrewrite]
    have hvdc := vdc_sq_second_bound c hc_pos J N hJ1 hNJ
    have hlam2_le : lam2 ≤ T * (n : ℝ) ^ 2 / (J : ℝ) ^ 4 := by
      dsimp [lam2, c]
      have h1 : 6 * ((h : ℝ) * (n : ℝ) ^ 2) / (81 * (J : ℝ) ^ 4) ≤
          ((h : ℝ) * (n : ℝ) ^ 2) / (J : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hh_pos (pow_pos hn_pos 2), pow_pos hJ_pos 4]
      exact h1.trans (by gcongr)
    have hlam2_ge : (1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 4) ≤ lam2 := by
      dsimp [lam2, c]
      have h1 : 1 * (n : ℝ) ^ 2 ≤ (h : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hh_ge1 (by positivity)
      have h2 : (1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 4) =
          6 * (1 * (n : ℝ) ^ 2) / (96 * (J : ℝ) ^ 4) := by ring
      rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hn_pos 2, pow_pos hJ_pos 4]
    have ht1 : 6 * 81 * (N : ℝ) * 𝒜         lam2 ≤ 486 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have hsq1 : 𝒜         lam2 ≤ 𝒜         T * (n : ℝ) / (J : ℝ) ^ 2 := by
        calc 𝒜         lam2 ≤ 𝒜         (T * (n : ℝ) ^ 2 / (J : ℝ) ^ 4) := 𝒹                 hlam2_le
          _ = 𝒜         T * (n : ℝ) / (J : ℝ) ^ 2 := by
              rw [𝔔             (by positivity), 𝓆             (by linarith),
                𝓌            hn_pos.le, show (J : ℝ) ^ 4 = ((J : ℝ) ^ 2) ^ 2 by ring,
                𝓌            (by positivity)]
      have hsimp1 : (J : ℝ) * (𝒜         T * (n : ℝ) / (J : ℝ) ^ 2) =
          (n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ)) := by
        dsimp [T]
        rw [𝒻                , 𝓇             (by positivity) (by positivity),
          ← 𝒰             hJ_pos.le, ← 𝒰             hn_pos.le]
        have h1 : (J : ℝ) * ((J : ℝ) ^ ((4 / 3 : ℝ) * (1 / 2 : ℝ)) *
            (n : ℝ) ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) / (J : ℝ) ^ 2) =
            ((n : ℝ) ^ (-(2 / 3 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ)) *
            ((J : ℝ) ^ ((4 / 3 : ℝ) * (1 / 2 : ℝ)) * (J : ℝ) ^ (-(1 : ℝ))) := by
          rw [𝓊            , 𝒶             hJ_pos.le, 𝓊            ]
          field_simp [hJ_pos.ne']
        rw [h1, ← 𝒷             hn_pos, ← 𝒷             hJ_pos]; norm_num
      calc 6 * 81 * (N : ℝ) * 𝒜         lam2
          ≤ 486 * (J : ℝ) * (𝒜         T * (n : ℝ) / (J : ℝ) ^ 2) :=
            mul_le_mul (by linarith) hsq1 (𝓉                _) (by positivity)
        _ = 486 * ((J : ℝ) * (𝒜         T * (n : ℝ) / (J : ℝ) ^ 2)) := by ring
        _ = 486 * ((n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ))) := by rw [hsimp1]
        _ ≤ 486 * (n : ℝ) ^ (10 / 21 : ℝ) := by linarith
    have ht2 : 11 / 𝒜         lam2 ≤ 44 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have hsq2 : (n : ℝ) / (4 * (J : ℝ) ^ 2) ≤ 𝒜         lam2 := by
        calc (n : ℝ) / (4 * (J : ℝ) ^ 2)
            = 𝒜         ((1 / 16 : ℝ) * ((n : ℝ) ^ 2 / (J : ℝ) ^ 4)) := by
              rw [𝓆             (by norm_num), 𝔔             (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2),
                𝓌            hn_pos.le, show (J : ℝ) ^ 4 = ((J : ℝ) ^ 2) ^ 2 by ring,
                𝓌            (by positivity),
                show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, 𝓌            (by norm_num)]
              ring
          _ ≤ 𝒜         lam2 := 𝒹                 hlam2_ge
      have hinv : 11 / 𝒜         lam2 ≤ 44 * ((J : ℝ) ^ 2 / (n : ℝ)) := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11) (by positivity) hsq2
        have h2 : 11 / ((n : ℝ) / (4 * (J : ℝ) ^ 2)) = 44 * ((J : ℝ) ^ 2 / (n : ℝ)) := by
          field_simp [hn_pos.ne', hJ_pos.ne']; ring
        linarith
      have hJ2n : (J : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by
        calc (J : ℝ) ^ 2 / (n : ℝ)
            ≤ ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / (n : ℝ) := by gcongr
          _ = (n : ℝ) ^ (1 / 3 : ℝ) := by
              rw [← 𝒽                 ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← 𝒰             hn_pos.le,
                div_eq_mul_inv]
              conv_lhs => arg 2; rw [← 𝓊             (n : ℝ), ← 𝒶             hn_pos.le]
              rw [← 𝒷             hn_pos]; norm_num
          _ ≤ (n : ℝ) ^ (10 / 21 : ℝ) := 𝒳                                hn_ge1 (by norm_num)
      linarith
    dsimp only at hvdc
    change ‖∑ j ∈ 𝒞            N, e (c / ((J + 1 + j : ℕ) : ℝ) ^ 2)‖ ≤
      6 * 81 * (N : ℝ) * 𝒜         lam2 + 11 / 𝒜         lam2 at hvdc
    linarith
  have hterm0 : (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ) ≤
      48 * (𝒩        (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hJT : (J : ℝ) / T = (n : ℝ) ^ (2 / 3 : ℝ) * (J : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp [T]
      rw [div_eq_mul_inv, mul_inv, ← 𝒶             hJ_pos.le, ← 𝒶             hn_pos.le,
        neg_neg, ← mul_assoc]
      conv_lhs => arg 1; arg 1; rw [← 𝓊             (J : ℝ)]
      rw [← 𝒷             hJ_pos]; norm_num; ring
    have hNH : (N : ℝ) / (H : ℝ) ≤ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have h1 : (N : ℝ) / (H : ℝ) ≤ (J : ℝ) / (T / 2) :=
        div_le_div₀ hJ_pos.le hNJ_r (by linarith) hH_gt.le
      have h2 : (J : ℝ) / (T / 2) = 2 * ((J : ℝ) / T) := by ring
      linarith [hmain_pow]
    calc (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ)
        = 6 * ((L + 1 : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ)) := by ring
      _ ≤ 6 * (4 * (𝒩        (n : ℝ) + 1)) * (2 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
          mul_le_mul (by linarith) hNH (by positivity) (by positivity)
      _ = 48 * (𝒩        (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hterm_sum : 13 * ((L + 1 : ℕ) : ℝ) *
      ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
        ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
      110240 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h1 : ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
          ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖ ≤
        (L : ℝ) * (530 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
      calc ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖
          ≤ ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * (530 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            𝒸                 fun h hh => mul_le_mul_of_nonneg_left (hexp_bd h hh) (by positivity)
        _ = (∑ h ∈ 𝒥          1 H, (1 / (h : ℝ))) * (530 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
            rw [𝓹             ]
        _ ≤ (L : ℝ) * (530 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_inv_Ico_pow2_le L) (by positivity)
    have hL_le : (L : ℝ) ≤ 4 * (𝒩        (n : ℝ) + 1) := by
      have : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    calc 13 * ((L + 1 : ℕ) : ℝ) *
          ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2))‖
        ≤ 13 * (4 * (𝒩        (n : ℝ) + 1)) * (4 * (𝒩        (n : ℝ) + 1) * (530 * (n : ℝ) ^ (10 / 21 : ℝ))) :=
          mul_le_mul (by linarith)
            (h1.trans (mul_le_mul_of_nonneg_right hL_le (by positivity)))
            (𝓬                 fun _ _ => by positivity) (by positivity)
      _ = 110240 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hlog_sq : 𝒩        (n : ℝ) + 1 ≤ (𝒩        (n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [het, hterm0, hterm_sum, show 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) by positivity]

private lemma sawtooth_block_sq (n K J : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hJK : J < K)
    (hK_le : (K : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ k ∈ 𝓣          J (min (2 * J) K), psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)| ≤
      1000000 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_nn : 0 ≤ 𝒩        (n : ℝ) := 𝓵               hn_ge1
  have hJ_leK : (J : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    (show (J : ℝ) ≤ (K : ℝ) by exact_mod_cast hJK.le).trans hK_le
  let N : ℕ := min (2 * J) K - J
  have hNJ : N ≤ J := by dsimp [N]; omega
  rw [sum_Ioc_eq_sum_range (fun k => psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) J K]
  by_cases hJ_small : (J : ℝ) ≤ (n : ℝ) ^ (4 / 9 : ℝ)
  · have htriv : |∑ j ∈ 𝒞            N, psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)| ≤ (N : ℝ) := by
      calc |∑ j ∈ 𝒞            N, psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)|
          ≤ ∑ j ∈ 𝒞            N, |psi ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)| :=
            𝓡                         _ _
        _ ≤ ∑ _j ∈ 𝒞            N, (1 : ℝ) := by
            refine 𝒸                 fun j _ => ?_
            have h0 := 𝓏                ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)
            have h1 := 𝓐                ((n : ℝ) ^ 2 / ((J + 1 + j : ℕ) : ℝ) ^ 2)
            dsimp [psi]; rw [abs_le]; constructor <;> linarith
        _ = (N : ℝ) := by simp
    have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
    have hpow : (n : ℝ) ^ (4 / 9 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) :=
      𝒳                                hn_ge1 (by norm_num)
    have hlog1 : (1 : ℝ) ≤ (𝒩        (n : ℝ) + 1) ^ 2 := by nlinarith
    have hpow_nn : 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by positivity
    nlinarith
  · push Not at hJ_small
    by_cases hJ_mid : (J : ℝ) ≤ (n : ℝ) ^ (4 / 7 : ℝ)
    · exact sawtooth_block_sq_mid n J N hn hJ1 hNJ hJ_small hJ_mid
    · push Not at hJ_mid
      exact sawtooth_block_sq_large n J N hn hJ1 hNJ hJ_mid hJ_leK

private lemma sawtooth_block_sqrt_large (n J N : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hNJ : N ≤ J)
    (hJ_lo : (n : ℝ) ^ (3 / 7 : ℝ) < (J : ℝ)) (hJ_hi : (J : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ j ∈ 𝒞            N, psi ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ))| ≤
      1000000 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_ge242 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ 𝒩        (n : ℝ) := 𝓵               hn_ge1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
  let T : ℝ := (J : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hT_ge2 : 2 ≤ T := by
    have h1 : (n : ℝ) ^ (15 / 42 : ℝ) ≤ (J : ℝ) ^ (5 / 6 : ℝ) := by
      calc (n : ℝ) ^ (15 / 42 : ℝ)
          = ((n : ℝ) ^ (3 / 7 : ℝ)) ^ (5 / 6 : ℝ) := by rw [← 𝒰             hn_pos.le]; norm_num
        _ ≤ (J : ℝ) ^ (5 / 6 : ℝ) := 𝒴                 (by positivity) hJ_lo.le (by norm_num)
    have h2 : (n : ℝ) ^ (1 / 42 : ℝ) ≤ T := by
      calc (n : ℝ) ^ (1 / 42 : ℝ)
          = (n : ℝ) ^ (15 / 42 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← 𝒷             hn_pos]; norm_num
        _ ≤ (J : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 42 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (42 : ℕ)) ^ (1 / 42 : ℝ) := by
            rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 42 : ℝ) := 𝒴                 (by positivity) hn_ge242 (by norm_num)
    linarith
  have hT_le : T ≤ (n : ℝ) ^ 2 := by
    have hJ_len : (J : ℝ) ≤ (n : ℝ) := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        calc (4 : ℝ) ≤ (2 : ℝ) ^ (14 : ℝ) := by norm_num
          _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (1 / 3 : ℝ) := by
              rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
          _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := 𝒴                 (by positivity) hn_ge242 (by norm_num)
      calc (J : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := hJ_hi
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
        _ = (n : ℝ) := by rw [← 𝒷             hn_pos]; norm_num
    have h1 : (J : ℝ) ^ (5 / 6 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      (𝒴                 hJ_pos.le hJ_len (by norm_num)).trans
        (𝒳                                hn_ge1 (by norm_num))
    rw [𝔖            ] at h1
    have h2 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [𝒶             hn_pos.le]
      exact inv_le_one_of_one_le₀ (𝓦                hn_ge1 (by norm_num))
    calc T = (J : ℝ) ^ (5 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := rfl
      _ ≤ (n : ℝ) ^ 2 * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (n : ℝ) ^ 2 := mul_one _
  obtain ⟨L, hL1, hH_le, hH_gt, hL_log⟩ := exists_pow2_between hT_ge2
  let H : ℕ := 2 ^ L
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by dsimp [H]; positivity)
  have hL_bd : ((L + 1 : ℕ) : ℝ) ≤ 4 * (𝒩        (n : ℝ) + 1) := by
    have h1 : 𝒩        T ≤ 𝒩        ((n : ℝ) ^ 2) := 𝓶               (by linarith) hT_le
    rw [𝔄           ] at h1; push_cast at h1; linarith
  have het := erdos_turan_sawtooth (𝒞            N)
    (fun j => (n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ)) hL1
  simp only [𝓖                ] at het
  have hmain_pow : (J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h4 : (4 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      calc (4 : ℝ) ^ (1 / 6 : ℝ) ≤ (64 : ℝ) ^ (1 / 6 : ℝ) :=
            𝒴                 (by norm_num) (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by norm_num
        _ = 2 := by rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
    calc (J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
        ≤ (4 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (𝒴                 hJ_pos.le hJ_hi (by norm_num)) (by positivity)
      _ = (4 : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (4 / 9 : ℝ) := by
          rw [𝓇             (by norm_num) (by positivity), ← 𝒰             hn_pos.le,
            mul_assoc, ← 𝒷             hn_pos]; norm_num
      _ ≤ 2 * (n : ℝ) ^ (10 / 21 : ℝ) :=
          mul_le_mul h4 (𝒳                                hn_ge1 (by norm_num)) (by positivity) (by norm_num)
  have hexp_bd : ∀ h ∈ 𝒥          1 H,
      ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ)))‖ ≤
        660 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    intro h hh
    have hh1 : 1 ≤ h := (𝒲.mp              hh).1
    have hhH : h < H := (𝒲.mp              hh).2
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hh_leT : (h : ℝ) ≤ T := (show (h : ℝ) ≤ (H : ℝ) by exact_mod_cast hhH.le).trans hH_le
    let c : ℝ := (h : ℝ) * (n : ℝ)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let lam2 : ℝ := c / (24 * (J : ℝ) ^ (5 / 2 : ℝ))
    have hrewrite : ∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ))) =
        ∑ j ∈ 𝒞            N, e (c / 𝒜         ((J + 1 + j : ℕ) : ℝ)) := by
      refine 𝒬                rfl fun j _ => ?_
      dsimp [c]; congr 1; ring
    rw [hrewrite]
    have hvdc := vdc_sqrt_second_bound c hc_pos J N hJ1 hNJ
    have hlam2_le : lam2 ≤ T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ) := by
      dsimp [lam2, c]
      have h1 : (h : ℝ) * (n : ℝ) / (24 * (J : ℝ) ^ (5 / 2 : ℝ)) ≤
          (h : ℝ) * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hh_pos hn_pos, 𝓃                    hJ_pos (5 / 2 : ℝ)]
      exact h1.trans (by gcongr)
    have hlam2_ge : (1 / 25 : ℝ) * ((n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) ≤ lam2 := by
      dsimp [lam2, c]
      have h1 : 1 * (n : ℝ) ≤ (h : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hh_ge1 hn_pos.le
      have h2 : (1 / 25 : ℝ) * ((n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) =
          (1 * (n : ℝ)) / (25 * (J : ℝ) ^ (5 / 2 : ℝ)) := by ring
      rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hn_pos, 𝓃                    hJ_pos (5 / 2 : ℝ)]
    have ht1 : 6 * 18 * (N : ℝ) * 𝒜         lam2 ≤ 216 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have hsq1 : 𝒜         lam2 ≤ 𝒜         (T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) :=
        𝒹                 hlam2_le
      have hsimp1 : (J : ℝ) * 𝒜         (T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) =
          (J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        dsimp [T]
        rw [𝒻                , div_eq_mul_inv, 𝓇             (by positivity) (by positivity),
          𝓇             (by positivity) (by positivity),
          𝓇             (by positivity) (by positivity),
          𝔗             (by positivity),
          ← 𝒰             hJ_pos.le, ← 𝒰             hn_pos.le,
          ← 𝒰             hJ_pos.le, ← 𝒶             hJ_pos.le]
        have h1 : (J : ℝ) * ((J : ℝ) ^ ((5 / 6 : ℝ) * (1 / 2 : ℝ)) *
            (n : ℝ) ^ (-(1 / 3 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) *
            (J : ℝ) ^ (-((5 / 2 : ℝ) * (1 / 2 : ℝ)))) =
            ((J : ℝ) ^ (1 : ℝ) * (J : ℝ) ^ ((5 / 6 : ℝ) * (1 / 2 : ℝ)) *
              (J : ℝ) ^ (-((5 / 2 : ℝ) * (1 / 2 : ℝ)))) *
            ((n : ℝ) ^ (-(1 / 3 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [𝓊            ]; ring
        rw [h1, ← 𝒷             hJ_pos, ← 𝒷             hJ_pos, ← 𝒷             hn_pos]; norm_num
      calc 6 * 18 * (N : ℝ) * 𝒜         lam2
          ≤ 108 * (J : ℝ) * 𝒜         (T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ)) :=
            mul_le_mul (by linarith) hsq1 (𝓉                _) (by positivity)
        _ = 108 * ((J : ℝ) * 𝒜         (T * (n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ))) := by ring
        _ = 108 * ((J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by rw [hsimp1]
        _ ≤ 216 * (n : ℝ) ^ (10 / 21 : ℝ) := by linarith [hmain_pow]
    have ht2 : 11 / 𝒜         lam2 ≤ 440 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have hsq2 : (1 / 5 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) / (J : ℝ) ^ (5 / 4 : ℝ)) ≤ 𝒜         lam2 := by
        calc (1 / 5 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) / (J : ℝ) ^ (5 / 4 : ℝ))
            = 𝒜         ((1 / 25 : ℝ) * ((n : ℝ) / (J : ℝ) ^ (5 / 2 : ℝ))) := by
              rw [𝓆             (by norm_num), 𝔔             hn_pos.le,
                show (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ 2 by norm_num, 𝓌            (by norm_num),
                𝒻                 (n : ℝ), 𝒻                 ((J : ℝ) ^ (5 / 2 : ℝ)),
                ← 𝒰             hJ_pos.le]
              norm_num
          _ ≤ 𝒜         lam2 := 𝒹                 hlam2_ge
      have hinv : 11 / 𝒜         lam2 ≤ 55 * ((J : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11) (by positivity) hsq2
        have h2 : 11 / ((1 / 5 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) / (J : ℝ) ^ (5 / 4 : ℝ))) =
            55 * ((J : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [𝒶             hn_pos.le, ← div_eq_mul_inv]
          have hnp : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (𝓃                    hn_pos _).ne'
          have hJp : (J : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := (𝓃                    hJ_pos _).ne'
          field_simp [hnp, hJp]; ring
        linarith
      have h4_54 : (4 : ℝ) ^ (5 / 4 : ℝ) ≤ 8 := by
        calc (4 : ℝ) ^ (5 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (5 / 4 : ℝ) := by norm_num
          _ = (2 : ℝ) ^ (5 / 2 : ℝ) := by rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ (3 : ℝ) := 𝒳                                (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hpow : (J : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 8 * (n : ℝ) ^ (10 / 21 : ℝ) := by
        calc (J : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (4 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (𝒴                 hJ_pos.le hJ_hi (by norm_num)) (by positivity)
          _ = (4 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
              rw [𝓇             (by norm_num) (by positivity), ← 𝒰             hn_pos.le,
                mul_assoc, ← 𝒷             hn_pos]; norm_num
          _ ≤ 8 * (n : ℝ) ^ (10 / 21 : ℝ) :=
              mul_le_mul h4_54 (𝒳                                hn_ge1 (by norm_num))
                (by positivity) (by norm_num)
      linarith
    dsimp only at hvdc
    change ‖∑ j ∈ 𝒞            N, e (c / 𝒜         ((J + 1 + j : ℕ) : ℝ))‖ ≤
      6 * 18 * (N : ℝ) * 𝒜         lam2 + 11 / 𝒜         lam2 at hvdc
    linarith [show 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) by positivity]
  have hterm0 : (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ) ≤
      96 * (𝒩        (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have hJT : (J : ℝ) / T = (J : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp [T]
      rw [div_eq_mul_inv, mul_inv, ← 𝒶             hJ_pos.le, ← 𝒶             hn_pos.le,
        neg_neg, ← mul_assoc]
      conv_lhs => arg 1; arg 1; rw [← 𝓊             (J : ℝ)]
      rw [← 𝒷             hJ_pos]; norm_num
    have hNH : (N : ℝ) / (H : ℝ) ≤ 4 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have h1 : (N : ℝ) / (H : ℝ) ≤ (J : ℝ) / (T / 2) :=
        div_le_div₀ hJ_pos.le hNJ_r (by linarith) hH_gt.le
      have h2 : (J : ℝ) / (T / 2) = 2 * ((J : ℝ) / T) := by ring
      linarith [hmain_pow]
    calc (6 * ((L + 1 : ℕ) : ℝ) / (H : ℝ)) * (N : ℝ)
        = 6 * ((L + 1 : ℕ) : ℝ) * ((N : ℝ) / (H : ℝ)) := by ring
      _ ≤ 6 * (4 * (𝒩        (n : ℝ) + 1)) * (4 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
          mul_le_mul (by linarith) hNH (by positivity) (by positivity)
      _ = 96 * (𝒩        (n : ℝ) + 1) * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hterm_sum : 13 * ((L + 1 : ℕ) : ℝ) *
      ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
        ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ)))‖ ≤
      137280 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have h1 : ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
          ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ)))‖ ≤
        (L : ℝ) * (660 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
      calc ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ)))‖
          ≤ ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) * (660 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            𝒸                 fun h hh => mul_le_mul_of_nonneg_left (hexp_bd h hh) (by positivity)
        _ = (∑ h ∈ 𝒥          1 H, (1 / (h : ℝ))) * (660 * (n : ℝ) ^ (10 / 21 : ℝ)) := by
            rw [𝓹             ]
        _ ≤ (L : ℝ) * (660 * (n : ℝ) ^ (10 / 21 : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_inv_Ico_pow2_le L) (by positivity)
    have hL_le : (L : ℝ) ≤ 4 * (𝒩        (n : ℝ) + 1) := by
      have : (L : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    calc 13 * ((L + 1 : ℕ) : ℝ) *
          ∑ h ∈ 𝒥          1 H, (1 / (h : ℝ)) *
            ‖∑ j ∈ 𝒞            N, e ((h : ℝ) * ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ)))‖
        ≤ 13 * (4 * (𝒩        (n : ℝ) + 1)) * (4 * (𝒩        (n : ℝ) + 1) * (660 * (n : ℝ) ^ (10 / 21 : ℝ))) :=
          mul_le_mul (by linarith)
            (h1.trans (mul_le_mul_of_nonneg_right hL_le (by positivity)))
            (𝓬                 fun _ _ => by positivity) (by positivity)
      _ = 137280 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
  have hlog_sq : 𝒩        (n : ℝ) + 1 ≤ (𝒩        (n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [het, hterm0, hterm_sum, show 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) by positivity]

private lemma sawtooth_block_sqrt (n M J : ℕ) (hn : 2 ^ 42 ≤ n) (hJ1 : 1 ≤ J) (hJM : J < M)
    (hM_le : (M : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ m ∈ 𝓣          J (min (2 * J) M), psi ((n : ℝ) / 𝒜         (m : ℝ))| ≤
      1000000 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_nn : 0 ≤ 𝒩        (n : ℝ) := 𝓵               hn_ge1
  have hJ_leM : (J : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) :=
    (show (J : ℝ) ≤ (M : ℝ) by exact_mod_cast hJM.le).trans hM_le
  let N : ℕ := min (2 * J) M - J
  have hNJ : N ≤ J := by dsimp [N]; omega
  rw [sum_Ioc_eq_sum_range (fun m => psi ((n : ℝ) / 𝒜         (m : ℝ))) J M]
  by_cases hJ_small : (J : ℝ) ≤ (n : ℝ) ^ (3 / 7 : ℝ)
  · have htriv : |∑ j ∈ 𝒞            N, psi ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ))| ≤ (N : ℝ) := by
      calc |∑ j ∈ 𝒞            N, psi ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ))|
          ≤ ∑ j ∈ 𝒞            N, |psi ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ))| :=
            𝓡                         _ _
        _ ≤ ∑ _j ∈ 𝒞            N, (1 : ℝ) := by
            refine 𝒸                 fun j _ => ?_
            have h0 := 𝓏                ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ))
            have h1 := 𝓐                ((n : ℝ) / 𝒜         ((J + 1 + j : ℕ) : ℝ))
            dsimp [psi]; rw [abs_le]; constructor <;> linarith
        _ = (N : ℝ) := by simp
    have hNJ_r : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast hNJ
    have hpow : (n : ℝ) ^ (3 / 7 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) :=
      𝒳                                hn_ge1 (by norm_num)
    have hlog1 : (1 : ℝ) ≤ (𝒩        (n : ℝ) + 1) ^ 2 := by nlinarith
    have hpow_nn : 0 ≤ (n : ℝ) ^ (10 / 21 : ℝ) := by positivity
    nlinarith
  · push Not at hJ_small
    exact sawtooth_block_sqrt_large n J N hn hJ1 hNJ hJ_small hJ_leM

private lemma final_error_bound (n : ℕ) (hn : 2 ^ 42 ≤ n) :
    |(OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
      (riemannZeta (1 / 2)).re * (n : ℝ)| ≤
      (4000100 * (169 : ℝ) ^ 4) * (𝒜         (n : ℝ) / 𝒩        (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_ge242 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) < (2 : ℝ) ^ (42 : ℕ) := by norm_num
    linarith
  have hlogn_pos : 0 < 𝒩        (n : ℝ) := 𝕚            hn_gt1
  let K : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
  have hn23_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (28 : ℝ) := by norm_num
      _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (2 / 3 : ℝ) := by
          rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
      _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := 𝒴                 (by positivity) hn_ge242 (by norm_num)
  have hK1 : 1 ≤ K := 𝔮            (by norm_cast; linarith)
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := 𝔇            (by positivity)
  have hK_ge : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (K : ℝ) := by
    have h1 : (n : ℝ) ^ (2 / 3 : ℝ) < (K : ℝ) + 1 := 𝓲                    _
    have h2 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hKn : K ≤ n := by
    have h1 : (K : ℝ) ≤ (n : ℝ) := hK_le.trans (by
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            𝒳                                hn_ge1 (by norm_num)
        _ = (n : ℝ) := 𝓊             _)
    exact_mod_cast h1
  let M : ℕ := n ^ 2 / K ^ 2
  have hM_le : (M : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have h1 : (M : ℝ) * (K : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast 𝔘                   (n ^ 2) (K ^ 2)
    have h2 : (n : ℝ) ^ (4 / 3 : ℝ) / 4 ≤ (K : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hK_ge 2
      have heq : ((n : ℝ) ^ (2 / 3 : ℝ) / 2) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) / 4 := by
        rw [div_pow, ← 𝒽                 ((n : ℝ) ^ (2 / 3 : ℝ)) 2, ← 𝒰             hn_pos.le]; norm_num
      linarith
    have h3 : (M : ℝ) * ((n : ℝ) ^ (4 / 3 : ℝ) / 4) ≤ (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left h2 (𝓅               M)).trans h1
    have h4 : 4 * (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (4 / 3 : ℝ) / 4) = (n : ℝ) ^ 2 := by
      have : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) ^ 2 := by
        rw [← 𝒷             hn_pos]; norm_num
      linarith
    have h5 : (M : ℝ) * ((n : ℝ) ^ (4 / 3 : ℝ) / 4) ≤ (4 * (n : ℝ) ^ (2 / 3 : ℝ)) * ((n : ℝ) ^ (4 / 3 : ℝ) / 4) := by
      linarith
    exact le_of_mul_le_mul_right h5 (by positivity)
  have hM_len : (M : ℝ) ≤ (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc (4 : ℝ) ≤ (2 : ℝ) ^ (14 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ (42 : ℕ)) ^ (1 / 3 : ℝ) := by
            rw [← 𝒽                , ← 𝒰             (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := 𝒴                 (by positivity) hn_ge242 (by norm_num)
    calc (M : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := hM_le
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
      _ = (n : ℝ) := by rw [← 𝒷             hn_pos]; norm_num
  have hmain := main_term_reduction n K hK1 hKn hK_ge (by linarith) (by omega)
  let B : ℝ := 1000000 * (𝒩        (n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (10 / 21 : ℝ)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    have h1 : (1 : ℝ) ≤ (𝒩        (n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := 𝓦                hn_ge1 (by norm_num)
    nlinarith
  have hpsi_le1 : ∀ x : ℝ, |psi x| ≤ 1 := fun x => by
    have h0 := 𝓏                x; have h1 := 𝓐                x
    dsimp [psi]; rw [abs_le]; constructor <;> linarith
  have hlog_nat : ∀ U : ℕ, (U : ℝ) ≤ (n : ℝ) → ((Nat.log 2 U + 2 : ℕ) : ℝ) ≤ 2 * (𝒩        (n : ℝ) + 1) := by
    intro U hU
    by_cases hU0 : U = 0
    · subst hU0; simp; linarith
    · have hpow : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (n : ℝ) :=
        (show ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (U : ℝ) by
          exact_mod_cast 𝕃                   2 hU0).trans hU
      have hlog_le : 𝒩        ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ 𝒩        (n : ℝ) :=
        𝓶               (by positivity) hpow
      rw [𝕝           , 𝕘             , 𝔄           ] at hlog_le
      have hlog2 : (1 / 2 : ℝ) < 𝒩        2 := by linarith [𝕂                 ]
      have h1 : (Nat.log 2 U : ℝ) ≤ 2 * 𝒩        (n : ℝ) := by
        nlinarith [𝓅               (α := ℝ) (Nat.log 2 U)]
      push_cast; linarith
  have hS1 : |∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)| ≤
      2 * (𝒩        (n : ℝ) + 1) * B := by
    calc |∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)|
        ≤ ((Nat.log 2 K + 2 : ℕ) : ℝ) * B :=
          sum_Icc_dyadic_bound _ K B hB_nn ((hpsi_le1 _).trans hB_ge1)
            (fun J hJ1 hJK => sawtooth_block_sq n K J hn hJ1 hJK hK_le)
      _ ≤ 2 * (𝒩        (n : ℝ) + 1) * B :=
          mul_le_mul_of_nonneg_right (hlog_nat K (by exact_mod_cast hKn)) hB_nn
  have hS2 : |∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ))| ≤
      2 * (𝒩        (n : ℝ) + 1) * B := by
    calc |∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ))|
        ≤ ((Nat.log 2 M + 2 : ℕ) : ℝ) * B :=
          sum_Icc_dyadic_bound _ M B hB_nn ((hpsi_le1 _).trans hB_ge1)
            (fun J hJ1 hJM => sawtooth_block_sqrt n M J hn hJ1 hJM hM_le)
      _ ≤ 2 * (𝒩        (n : ℝ) + 1) * B :=
          mul_le_mul_of_nonneg_right (hlog_nat M hM_len) hB_nn
  have herr_B : |(OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
      (riemannZeta (1 / 2)).re * (n : ℝ)| ≤
      4000100 * (𝒩        (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) := by
    have htri : |(OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
        (riemannZeta (1 / 2)).re * (n : ℝ)| ≤
        100 + |∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)| +
          |∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ))| := by
      have heq : (OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
          (riemannZeta (1 / 2)).re * (n : ℝ) =
          (((OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
            (riemannZeta (1 / 2)).re * (n : ℝ)) +
            ((∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
              (∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ))))) -
          ((∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
            (∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ)))) := by ring
      rw [heq]
      have h1 := abs_sub
        (((OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
          (riemannZeta (1 / 2)).re * (n : ℝ)) +
          ((∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
            (∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ)))))
        ((∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2)) +
          (∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ))))
      have h2 := abs_add_le
        (∑ k ∈ 𝒢          1 K, psi ((n : ℝ) ^ 2 / (k : ℝ) ^ 2))
        (∑ m ∈ 𝒢          1 M, psi ((n : ℝ) / 𝒜         (m : ℝ)))
      linarith
    have h1_le : (1 : ℝ) ≤ (𝒩        (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) := by
      have ha : (1 : ℝ) ≤ (𝒩        (n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      have hb : (1 : ℝ) ≤ (n : ℝ) ^ (10 / 21 : ℝ) := 𝓦                hn_ge1 (by norm_num)
      nlinarith
    have h4B : 4 * (𝒩        (n : ℝ) + 1) * B =
        4000000 * (𝒩        (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) := by dsimp [B]; ring
    linarith
  -- Elementary bound: (log n + 1)^4 ≤ 169^4 * n^(1/42)
  have hlog_pow : (𝒩        (n : ℝ) + 1) ^ 4 ≤ (169 : ℝ) ^ 4 * (n : ℝ) ^ (1 / 42 : ℝ) := by
    have h1 : 𝒩        (n : ℝ) ≤ 168 * (n : ℝ) ^ (1 / 168 : ℝ) := by
      have hle := 𝖖                          (𝓃                    hn_pos (1 / 168 : ℝ))
      rw [𝖕             hn_pos] at hle
      linarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 168 : ℝ) := 𝓦                hn_ge1 (by norm_num)
    have h3 : 𝒩        (n : ℝ) + 1 ≤ 169 * (n : ℝ) ^ (1 / 168 : ℝ) := by linarith
    calc (𝒩        (n : ℝ) + 1) ^ 4
        ≤ (169 * (n : ℝ) ^ (1 / 168 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h3 4
      _ = (169 : ℝ) ^ 4 * (n : ℝ) ^ (1 / 42 : ℝ) := by
          rw [mul_pow, ← 𝒽                 ((n : ℝ) ^ (1 / 168 : ℝ)) 4, ← 𝒰             hn_pos.le]
          norm_num
  have hfinal_step : (𝒩        (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) ≤
      (169 : ℝ) ^ 4 * (𝒜         (n : ℝ) / 𝒩        (n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hlogn_pos]
    calc (𝒩        (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) * 𝒩        (n : ℝ)
        ≤ (𝒩        (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ) * (𝒩        (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (𝒩        (n : ℝ) + 1) ^ 4 * (n : ℝ) ^ (10 / 21 : ℝ) := by ring
      _ ≤ ((169 : ℝ) ^ 4 * (n : ℝ) ^ (1 / 42 : ℝ)) * (n : ℝ) ^ (10 / 21 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_pow (by positivity)
      _ = (169 : ℝ) ^ 4 * 𝒜         (n : ℝ) := by
          rw [mul_assoc, ← 𝒷             hn_pos, 𝒻                ]; norm_num
  calc |(OMA.S_oeis_a153818.a n : ℝ) - (riemannZeta 2).re * (n : ℝ) ^ 2 -
        (riemannZeta (1 / 2)).re * (n : ℝ)|
      ≤ 4000100 * ((𝒩        (n : ℝ) + 1) ^ 3 * (n : ℝ) ^ (10 / 21 : ℝ)) := by linarith
    _ ≤ 4000100 * ((169 : ℝ) ^ 4 * (𝒜         (n : ℝ) / 𝒩        (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hfinal_step (by norm_num)
    _ = (4000100 * (169 : ℝ) ^ 4) * (𝒜         (n : ℝ) / 𝒩        (n : ℝ)) := by ring

end OMA.OeisA153818

theorem OMA.solution : type_of% @OMA.S_oeis_a153818.main := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4000100 * (169 : ℝ) ^ 4, Filter.eventually_atTop.mpr ⟨2 ^ 42, fun n hn => ?_⟩⟩
  rw [𝓀               , 𝓀               ]
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) < (2 : ℝ) ^ (42 : ℕ) := by norm_num
    have h2 : ((2 : ℝ) ^ (42 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_pos : 0 < 𝒩        (n : ℝ) := 𝕚            hn_gt1
  rw [abs_of_nonneg (div_nonneg (𝓉                _) hlog_pos.le)]
  exact OMA.OeisA153818.final_error_bound n hn
