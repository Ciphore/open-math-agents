import OMAStatements.S_oeis_a228456
open Complex renaming exp → 𝒶,ofReal_cos → 𝓱,exp_nat_mul → 𝓾,ofReal_sin → 𝔅,exp_mul_I → 𝔊,exp_add → 𝔙,ofReal_injective → 𝕃,ofReal_pow → 𝕔,exp_zero → 𝕣,real_smul → 𝖔,ofReal_neg → 𝖕,ofRealCLM → 𝖖,exp_int_mul_two_pi_mul_I → 𝖗
open Filter renaming eventually_ge_atTop → 𝓬,eventually_atTop → ĕ
open Finset renaming range → 𝒞,sum_congr → 𝒥,mem_range → 𝒦,mem_filter → 𝒩,univ → 𝒯,mem_univ → 𝒲,sum_eq_zero → 𝓀,mul_sum → 𝓂,sum_filter_add_sum_filter_not → 𝓅,sum_mul → 𝓇,sum_bij → 𝓎,mem_sigma → 𝓗,sum_subset → 𝓙,sum_eq_single → 𝓚,mem_erase → 𝓢,sum_range_succ → 𝓧,mul_prod_erase → 𝓨,range_mono → 𝓩,add_sum_erase → 𝓫,disjoint_left → 𝓻,sum_comm → 𝓽,prod_eq_one → 𝔇,sum_union → 𝔓,mem_union → 𝔔,prod_mul_distrib → 𝔖,prod_range_succ → 𝔚,sum_sigma' → 𝔫,sum_insert → 𝔬,sum_range_id_mul_two → 𝔷,dvd_sum → 𝕀,prod_le_prod → 𝕒,induction_on → 𝕓,sum_ite_eq' → 𝕙,prod_insert → 𝕚,range_zero → 𝕟,prod_const → 𝕠,prod_congr → 𝕡,card_range → 𝕢,sum_empty → 𝕩,sum_pair → ĉ,sum_neg_distrib → Ċ,sum_const_zero → ċ,sum_add_distrib → Č,prod_range_one → č,prod_pos → Ď,mem_singleton → ď,mem_insert_self → Đ,mem_insert_of_mem → đ,mem_insert → Ē,induction → ē,filter_subset → Ĕ
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝔉
open Fintype renaming sum_prod_type → 𝕎,sum_unique → 𝖒,card → 𝖓
open Function renaming comp_apply → 𝔥,uncurry → 𝕘
open Int renaming castRingHom → 𝒳,cast_natCast → 𝔞,cast_ne_zero → 𝕻
open List renaming ofFn → 𝕳,ext_getElem → 𝕸,finRange → 𝖁,sum_cons → Ĥ,replicate → ĥ,prod_replicate → Ħ,prod_cons → ħ,nodup_finRange → Ĩ,nodup_cons → ĩ,mem_finRange → Ī,map_cons → ī
open Matrix renaming of_apply → 𝒪,of → 𝒬,transpose_apply → 𝒱,fromBlocks → 𝒴,submatrix_apply → 𝒵,mul_apply → 𝒹,det_transpose → 𝒿,map_apply → 𝓃,mulVec → 𝓆,smul_apply → 𝓉,mul_assoc → 𝓋,det_mul → 𝓍,mulVec_mulVec → 𝓏,transpose_nonsing_inv → 𝓒,mul_nonsing_inv → 𝓔,det_submatrix_equiv_self → 𝓛,det_of_isLowerTriangular → 𝓜,sub_apply → 𝓭,mul_one → 𝓵,nonsing_inv_mul → 𝓷,trace → 𝔁,fromBlocks_multiply → 𝔈,diag → 𝔍,one_mulVec → 𝔐,one_apply → 𝔒,mul_smul → 𝔜,map_mul → 𝔤,zero_apply → 𝔪,gram → 𝔳,invertibleOfIsUnitDet → 𝔶,one_mul → 𝔹,det_one → 𝔾,transpose_transpose → 𝕂,dotProduct_mulVec → 𝕆,transpose_mul → 𝕐,det → 𝕖,mulVec_zero → 𝕗,det_unique → 𝕞,det_apply → 𝕧,add_apply → 𝕨,smul_mul → 𝕲,mul_add → 𝕶,map_one → 𝕷,vecMul_transpose → 𝖙,trace_neg → 𝖚,reindex → 𝖛,one_apply_eq → 𝖜,mul_sub → 𝖝,mul_neg → 𝖞,mul_inv_rev → 𝖟,mulVec_transpose → Ā,mulVec_neg → ā,gram_eq_conjTranspose_mul → Ă,gram_apply → ă,det_reindex_self → Ą,det_permute → ą,det_fin_one → Ć,det_conjTranspose → ć,IsHermitian → Ĉ
open MeasureTheory renaming volume → 𝒾,integral_integral_swap → 𝖃,IntegrableOn → 𝖄,Integrable → 𝖅
open Nat renaming choose_mul_factorial_mul_factorial → 𝒰,centralBinom_eq_two_mul_choose → 𝒻,choose_pos → 𝓁,succ_pos → 𝓊,factorial_ne_zero → 𝓌,choose_eq_zero_of_lt → 𝓐,choose_le_succ_of_lt_half_left → 𝓘,prime_two → 𝓠,succ_eq_add_one → 𝓥,strong_induction_on → 𝓶,choose_zero_right → 𝓺,Prime → 𝓼,pow_le_pow_right → 𝓿,choose_succ_succ → 𝔀,lt_succ_iff → 𝔄,factorial_succ → 𝔎,add_sub_cancel → 𝔏,cast → 𝔛,add_sub_cancel_left → 𝔟,sub_zero → 𝔣,cast_zero → 𝔩,cast_sum → 𝔱,cast_mul → 𝔲,eq_of_mul_eq_mul_right → 𝕌,succ_dvd_centralBinom → 𝕍,choose_two_right → 𝕝,mul_div_cancel' → 𝕥,add_eq_zero_iff → 𝕦,mul_div_right → 𝕴,add_choose_eq → 𝕵,digits_def' → 𝕼,choose_symm → 𝕽,one_le_pow → 𝖀,choose → 𝖆
open Polynomial renaming C → 𝒸,natDegree_C_mul → 𝒽,coeff_C_mul → 𝓈,natDegree_X → 𝓑,finsetSum_coeff → 𝓖,coeff_X_pow → 𝓣,leadingCoeff_mul → 𝓦,leadingCoeff_C → 𝓪,leadingCoeff → 𝓯,natDegree_C → 𝓳,leadingCoeff_ne_zero → 𝓴,natDegree_add_eq_left_of_natDegree_lt → 𝔃,leadingCoeff_add_of_degree_lt → 𝔗,coeff_eq_zero_of_natDegree_lt → 𝔘,eval_mul → 𝔢,X → 𝔦,eval_C → 𝔧,leadingCoeff_comp → 𝔮,natDegree_sub_le → 𝔯,degree_lt_degree → 𝔰,natDegree_comp → 𝔴,leadingCoeff_X → 𝔵,coeff_sub → 𝕄,eval_add → 𝕊,natDegree_one → 𝖇,natDegree_neg → 𝖈,natDegree_le_iff_coeff_eq_zero → 𝖉,leadingCoeff_one → 𝖊,le_natDegree_of_ne_zero → 𝖋,eval_sub → 𝖌,eval_one → 𝖍,eval_finsetSum → 𝖎,eval_comp → 𝖏,eval_X → 𝖐,degree_neg → 𝖑
open Polynomial.Chebyshev renaming natDegree_T → 𝕪,leadingCoeff_T → 𝕫,U_real_cos → 𝕬,U → 𝕭,T_real_cos → 𝕮,T → 𝕯
open Real renaming cos → 𝒜,sin → 𝒢,continuous_sin → 𝓓,continuous_cos → 𝓰,strictAntiOn_cos → 𝓹,pi_pos → 𝔑,sin_sq_add_cos_sq → 𝔡,abs_cos_le_one → 𝔨,sin_nonneg_of_nonneg_of_le_pi → 𝔭,cos_arccos → 𝔸,continuousAt_const_rpow → 𝕁,arccos → 𝕕,hasDerivAt_cos → 𝕛,rpow_natCast → 𝕰,rpow_le_rpow → 𝕱,sin_le_one → 𝕹,cos_le_one → 𝕺,rpow_mul → 𝕿,cos_neg → 𝖂,sin_int_mul_pi → ė,rpow_zero → Ę,rpow_one → ę,mul_rpow → ě,dist_eq → Ĝ,cos_zero → ĝ,cos_sub → Ğ,cos_pi → ğ,cos_add → Ġ,arccos_pos → ġ,arccos_lt_pi → Ģ,arccos_lt_arccos → ģ
open Set renaming Ioc_subset_Icc_self → 𝕏,uIcc → 𝕾
open ZMod renaming castHom → 𝓮,natCast_eq_zero_iff → 𝓲,intCast_zmod_eq_zero_iff_dvd → 𝓸,natCast_eq_natCast_iff' → 𝔂,natCast_mod → Ė


-- Problem: A228456: Determinant of the (n+1) X (n+1) matrix with (i,j)-entry equal to A086618(i+j) for all i,j = 0,...,n.
-- Upstream: formal-conjectures statements/oeis-a228456.lean:0 (declaration OMA.S_oeis_a228456.main)
-- Credit: Daniel Whorlow (@draonbioetl), original complete proof in PR #18403.
-- This revision retains the construction and bounds, replacing the manual PSD Hadamard
-- argument by Mathlib Gram-Schmidt and PSD factorization, using Mathlib Chebyshev
-- polynomials, and shortening the integral Cauchy-Schwarz argument via discrim_le_zero.

namespace OMA_A228456_Part1

open Finset Matrix
open scoped Classical

private abbrev b_seq := OMA.S_oeis_a228456.b

private abbrev a_seq := OMA.S_oeis_a228456.a

/-! ### Section 1: Binomial transform tb(m) and Hankel congruence -/

private def tb (m : ℕ) : ℕ :=
  ∑ j ∈ 𝒞            (m / 2 + 1), m.choose (2 * j) * (2 * j).choose j * catalan (m - j)

private lemma choose_three_mul (m k j : ℕ) (hjk : j ≤ k) (hkj : k + j ≤ m) :
    m.choose (k + j) * (k + j).choose (2 * j) * (2 * j).choose j =
      m.choose k * (k.choose j * (m - k).choose j) := by
  have h1 := 𝒰                                      (show k + j ≤ m by omega)
  have h2 := 𝒰                                      (show 2 * j ≤ k + j by omega)
  have h3 := 𝒰                                      (show j ≤ 2 * j by omega)
  have h4 := 𝒰                                      (show k ≤ m by omega)
  have h5 := 𝒰                                      (show j ≤ k by omega)
  have h6 := 𝒰                                      (show j ≤ m - k by omega)
  have hpos : 0 < (m - (k + j)).factorial * (k - j).factorial * j.factorial * j.factorial := by
    positivity
  apply 𝕌                          hpos
  rw [show k + j - 2 * j = k - j by omega] at h2
  rw [show 2 * j - j = j by omega] at h3
  rw [show m - k - j = m - (k + j) by omega] at h6
  have hL : m.choose (k + j) * (k + j).choose (2 * j) * (2 * j).choose j *
      ((m - (k + j)).factorial * (k - j).factorial * j.factorial * j.factorial) = m.factorial := by
    calc m.choose (k + j) * (k + j).choose (2 * j) * (2 * j).choose j *
          ((m - (k + j)).factorial * (k - j).factorial * j.factorial * j.factorial)
        = m.choose (k + j) * (m - (k + j)).factorial *
          ((k + j).choose (2 * j) * ((2 * j).choose j * j.factorial * j.factorial) * (k - j).factorial) := by ring
      _ = m.choose (k + j) * (m - (k + j)).factorial *
          ((k + j).choose (2 * j) * (2 * j).factorial * (k - j).factorial) := by rw [h3]
      _ = m.choose (k + j) * (k + j).factorial * (m - (k + j)).factorial := by rw [h2]; ring
      _ = m.factorial := h1
  have hR : m.choose k * (k.choose j * (m - k).choose j) *
      ((m - (k + j)).factorial * (k - j).factorial * j.factorial * j.factorial) = m.factorial := by
    calc m.choose k * (k.choose j * (m - k).choose j) *
          ((m - (k + j)).factorial * (k - j).factorial * j.factorial * j.factorial)
        = m.choose k * (k.choose j * j.factorial * (k - j).factorial) *
          ((m - k).choose j * j.factorial * (m - (k + j)).factorial) := by ring
      _ = m.choose k * k.factorial * (m - k).factorial := by rw [h5, h6]
      _ = m.factorial := h4
  rw [hL, hR]

private lemma b_eq_binom_tb (m : ℕ) :
    (∑ k ∈ 𝒞            (m + 1), m.choose k ^ 2 * catalan k) =
      ∑ r ∈ 𝒞            (m + 1), m.choose r * tb r := by
  have hsum_j : ∀ k ≤ m, m.choose k ^ 2 =
      ∑ j ∈ 𝒞            (min k (m - k) + 1), m.choose k * (k.choose j * (m - k).choose j) := by
    intro k hk
    rw [← 𝓂             , sq]
    congr 1
    have hv := 𝕵                 k (m - k) k
    rw [Nat.add_sub_of_le hk, 𝔉                                             (fun x y => k.choose x * (m - k).choose y)] at hv
    rw [hv]
    have hsplit : ∑ i ∈ 𝒞            (k + 1), k.choose i * (m - k).choose (k - i) =
        ∑ j ∈ 𝒞            (k + 1), k.choose j * (m - k).choose j := by
      refine 𝓎              (fun i _ => k - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [𝒦               ] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 heq; rw [𝒦               ] at hi1 hi2; omega
      · intro j hj; rw [𝒦               ] at hj; exact ⟨k - j, 𝒦.mpr                (by omega), by omega⟩
      · intro i hi; rw [𝒦               ] at hi
        rw [𝕽               (by omega : i ≤ k)]
    rw [hsplit]
    symm
    refine 𝓙                 (𝓩                 (by omega)) fun j hj hnot => ?_
    rw [𝒦               ] at hj hnot
    rw [𝓐                        (by omega : m - k < j), mul_zero]
  have hL : ∑ k ∈ 𝒞            (m + 1), m.choose k ^ 2 * catalan k =
      ∑ k ∈ 𝒞            (m + 1), ∑ j ∈ 𝒞            (min k (m - k) + 1),
        m.choose (k + j) * (k + j).choose (2 * j) * (2 * j).choose j * catalan k := by
    refine 𝒥                rfl fun k hk => ?_
    rw [𝒦               ] at hk
    rw [hsum_j k (by omega), 𝓇             ]
    refine 𝒥                rfl fun j hj => ?_
    rw [𝒦               ] at hj
    rw [choose_three_mul m k j (by omega) (by omega)]
  rw [hL]
  simp only [tb, 𝓂             , 𝔫                ]
  refine 𝓎              (fun x _ => ⟨x.1 + x.2, x.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, j⟩ hkj
    simp only [𝓗               , 𝒦               ] at hkj ⊢
    omega
  · intro ⟨k1, j1⟩ _ ⟨k2, j2⟩ _ heq
    have h1 : k1 + j1 = k2 + j2 := congrArg Sigma.fst heq
    have h2 : j1 = j2 := congrArg Sigma.snd heq
    apply Sigma.ext
    · dsimp only; omega
    · refine heq_of_eq ?_; dsimp only; omega
  · intro ⟨r, j⟩ hrj
    simp only [𝓗               , 𝒦               ] at hrj
    refine ⟨⟨r - j, j⟩, ?_, ?_⟩
    · simp only [𝓗               , 𝒦               ]; omega
    · apply Sigma.ext
      · dsimp only; omega
      · rfl
  · intro ⟨k, j⟩ _
    dsimp only
    rw [𝔏                 ]; ring

private lemma hankel_b_eq_tb_det (n : ℕ) :
    a_seq n = (𝒬         fun i j : Fin (n + 1) => (tb (i + j) : ℤ)).det := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    𝒬         fun i r => ((i : ℕ).choose (r : ℕ) : ℤ)
  let Ht : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    𝒬         fun r s => (tb (r + s) : ℤ)
  have hP_det : P.det = 1 := by
    have htri : P.IsLowerTriangular := by
      intro i j hij
      have hlt : (i : ℕ) < (j : ℕ) := hij
      change ((i : ℕ).choose (j : ℕ) : ℤ) = 0
      rw [𝓐                        hlt, 𝔩            ]
    rw [𝓜                               P htri]
    refine 𝔇                  fun i _ => ?_
    change ((i : ℕ).choose (i : ℕ) : ℤ) = 1
    simp
  have hmat : (𝒬         fun i j : Fin (n + 1) => b_seq (i + j)) = P * Ht * Pᵀ := by
    ext i j
    simp only [𝒹               , 𝒱                     , 𝒪              , P, Ht, b_seq, OMA.S_oeis_a228456.b]
    have hsum_cast : (∑ k ∈ 𝒞            ((i : ℕ) + (j : ℕ) + 1),
        (((i : ℕ) + (j : ℕ)).choose k ^ 2 * catalan k : ℕ) : ℤ) =
        ∑ t ∈ 𝒞            ((i : ℕ) + (j : ℕ) + 1),
          ((((i : ℕ) + (j : ℕ)).choose t : ℤ) * (tb t : ℤ)) := by
      have h := congrArg (𝔛        (R := ℤ)) (b_eq_binom_tb ((i : ℕ) + (j : ℕ)))
      simpa [𝔱           , 𝔲           ] using h
    rw [hsum_cast]
    -- Expand RHS: ∑ s : Fin (n+1), (∑ r : Fin (n+1), C(i,r) * tb(r+s)) * C(j,s)
    have hR : ∑ s : Fin (n + 1), (∑ r : Fin (n + 1), ((i : ℕ).choose r : ℤ) * (tb (r + s) : ℤ)) *
          ((j : ℕ).choose s : ℤ) =
        ∑ r ∈ 𝒞            ((i : ℕ) + 1), ∑ s ∈ 𝒞            ((j : ℕ) + 1),
          ((i : ℕ).choose r : ℤ) * ((j : ℕ).choose s : ℤ) * (tb (r + s) : ℤ) := by
      have h1 : ∀ s : Fin (n + 1),
          (∑ r : Fin (n + 1), ((i : ℕ).choose r : ℤ) * (tb (r + s) : ℤ)) * ((j : ℕ).choose s : ℤ) =
          ∑ r : Fin (n + 1), ((i : ℕ).choose r : ℤ) * ((j : ℕ).choose s : ℤ) * (tb (r + s) : ℤ) := by
        intro s; rw [𝓇             ]; refine 𝒥                rfl fun r _ => by ring
      simp_rw [h1]
      rw [𝓽              ]
      have hfin_i : ∀ f : ℕ → ℤ, (∀ r, (i : ℕ) < r → f r = 0) →
          ∑ r : Fin (n + 1), f r = ∑ r ∈ 𝒞            ((i : ℕ) + 1), f r := by
        intro f hf
        rw [Fin.sum_univ_eq_sum_range]
        symm
        refine 𝓙                 (𝓩                 (by omega)) fun r hr hnot => ?_
        rw [𝒦               ] at hr hnot
        exact hf r (by omega)
      have hfin_j : ∀ f : ℕ → ℤ, (∀ s, (j : ℕ) < s → f s = 0) →
          ∑ s : Fin (n + 1), f s = ∑ s ∈ 𝒞            ((j : ℕ) + 1), f s := by
        intro f hf
        rw [Fin.sum_univ_eq_sum_range]
        symm
        refine 𝓙                 (𝓩                 (by omega)) fun s hs hnot => ?_
        rw [𝒦               ] at hs hnot
        exact hf s (by omega)
      have hfin_i_app := hfin_i
        (fun r => ∑ s : Fin (n + 1), ((i : ℕ).choose r : ℤ) * ((j : ℕ).choose s : ℤ) * (tb (r + s) : ℤ))
        (fun r hr => 𝓀                  fun s _ => by rw [𝓐                        hr]; simp)
      rw [hfin_i_app]
      refine 𝒥                rfl fun r _ => ?_
      exact hfin_j
        (fun s => ((i : ℕ).choose r : ℤ) * ((j : ℕ).choose s : ℤ) * (tb (r + s) : ℤ))
        (fun s hs => by rw [𝓐                        hs]; simp)
    rw [hR]
    -- Group by t = r + s using Vandermonde
    have hV : ∀ t ∈ 𝒞            ((i : ℕ) + (j : ℕ) + 1),
        ((((i : ℕ) + (j : ℕ)).choose t : ℤ) * (tb t : ℤ)) =
        ∑ r ∈ 𝒞            (t + 1),
          ((i : ℕ).choose r : ℤ) * ((j : ℕ).choose (t - r) : ℤ) * (tb t : ℤ) := by
      intro t _
      rw [← 𝓇             ]
      congr 1
      have hv := 𝕵                 (i : ℕ) (j : ℕ) t
      rw [𝔉                                             (fun x y => (i : ℕ).choose x * (j : ℕ).choose y)] at hv
      have hcast := congrArg (𝔛        (R := ℤ)) hv
      simpa [𝔱           , 𝔲           ] using hcast
    rw [𝒥                rfl hV, 𝔫                , 𝔫                ]
    -- Both sides have zero terms when r > i or t - r > j
    have hfiltL : ∑ x ∈ (𝒞            ((i : ℕ) + (j : ℕ) + 1)).sigma (fun t => 𝒞            (t + 1)),
          ((i : ℕ).choose x.2 : ℤ) * ((j : ℕ).choose (x.1 - x.2) : ℤ) * (tb x.1 : ℤ) =
        ∑ x ∈ ((𝒞            ((i : ℕ) + (j : ℕ) + 1)).sigma (fun t => 𝒞            (t + 1))).filter
            (fun x => x.2 ≤ (i : ℕ) ∧ x.1 - x.2 ≤ (j : ℕ)),
          ((i : ℕ).choose x.2 : ℤ) * ((j : ℕ).choose (x.1 - x.2) : ℤ) * (tb x.1 : ℤ) := by
      symm
      refine 𝓙                 (Ĕ                    _ _) fun ⟨t, r⟩ hmem hnot => ?_
      simp only [𝒩                , hmem, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [𝓐                        h1]; simp
      · rw [𝓐                        h2]; simp
    rw [hfiltL]
    refine 𝓎              (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨t, r⟩ hx
      simp only [𝒩                , 𝓗               , 𝒦               ] at hx ⊢
      omega
    · intro ⟨t1, r1⟩ hx1 ⟨t2, r2⟩ hx2 heq
      simp only [𝒩                , 𝓗               , 𝒦               ] at hx1 hx2
      have h1 : r1 = r2 := congrArg Sigma.fst heq
      have h2 : t1 - r1 = t2 - r2 := congrArg Sigma.snd heq
      apply Sigma.ext
      · dsimp only; omega
      · refine heq_of_eq ?_; dsimp only; omega
    · intro ⟨r, s⟩ hrs
      simp only [𝓗               , 𝒦               ] at hrs
      refine ⟨⟨r + s, r⟩, ?_, ?_⟩
      · simp only [𝒩                , 𝓗               , 𝒦               ]; omega
      · apply Sigma.ext
        · rfl
        · refine heq_of_eq ?_; dsimp only; omega
    · intro ⟨t, r⟩ hx
      simp only [𝒩                , 𝓗               , 𝒦               ] at hx
      dsimp only
      rw [show r + (t - r) = t by omega]
  simp only [a_seq, OMA.S_oeis_a228456.a, hmat, 𝓍             , 𝒿                   , hP_det, one_mul, mul_one]
  rfl

/-! ### Section 2: 2-adic valuations via binary digit sum s2(n) -/

private def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private lemma s2_zero : s2 0 = 0 := by simp [s2]

private lemma s2_two_mul {m : ℕ} (hm : 0 < m) : s2 (2 * m) = s2 m := by
  simp only [s2]
  rw [𝕼               (by decide : 1 < 2) (by omega : 0 < 2 * m)]
  simp [𝕴                 m (by decide : 0 < 2)]

private lemma s2_two_mul_add_one (m : ℕ) : s2 (2 * m + 1) = s2 m + 1 := by
  simp only [s2]
  rw [𝕼               (by decide : 1 < 2) (by omega : 0 < 2 * m + 1)]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv, Ĥ            ]
  ring

private lemma s2_succ_add_v2 (n : ℕ) : s2 (n + 1) + padicValNat 2 (n + 1) = s2 n + 1 := by
  have : Fact (𝓼         2) := ⟨𝓠            ⟩
  induction n using 𝓶                       with
  | h n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hnd : ¬ 2 ∣ (2 * m + 1) := by omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, add_zero, s2_two_mul_add_one]
      cases m with
      | zero => simp [s2_zero]
      | succ k => rw [s2_two_mul (by omega)]
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have h2eq : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h2eq, s2_two_mul (by omega), s2_two_mul_add_one,
        padicValNat.mul (by decide) (by omega : m + 1 ≠ 0), padicValNat.self (by decide)]
      have hih := ih m (by omega)
      omega

private lemma v2_factorial_add_s2 (n : ℕ) : padicValNat 2 n.factorial + s2 n = n := by
  have : Fact (𝓼         2) := ⟨𝓠            ⟩
  induction n with
  | zero => simp [s2_zero]
  | succ k ih =>
    rw [𝔎                 , padicValNat.mul (by omega) (𝓌                     k)]
    have hs := s2_succ_add_v2 k
    omega

private lemma v2_choose {n k : ℕ} (hk : k ≤ n) :
    padicValNat 2 (n.choose k) = s2 k + s2 (n - k) - s2 n := by
  have : Fact (𝓼         2) := ⟨𝓠            ⟩
  have h := 𝒰                                      hk
  have hch_ne : n.choose k ≠ 0 := (𝓁              hk).ne'
  have hv := congrArg (padicValNat 2) h
  rw [padicValNat.mul (mul_ne_zero hch_ne (𝓌                     k)) (𝓌                     (n - k)),
    padicValNat.mul hch_ne (𝓌                     k)] at hv
  have hf1 := v2_factorial_add_s2 n
  have hf2 := v2_factorial_add_s2 k
  have hf3 := v2_factorial_add_s2 (n - k)
  omega

private lemma v2_central (j : ℕ) : padicValNat 2 ((2 * j).choose j) = s2 j := by
  rw [v2_choose (by omega : j ≤ 2 * j), show 2 * j - j = j by omega]
  cases j with
  | zero => simp [s2_zero]
  | succ k => rw [s2_two_mul (by omega)]; omega

private lemma catalan_mul_succ (n : ℕ) : (n + 1) * catalan n = (2 * n).choose n := by
  rw [catalan_eq_centralBinom_div, 𝒻                                 ]
  exact 𝕥                   (𝕍                         n)

private lemma catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  have h := catalan_mul_succ n
  intro h0; rw [h0, mul_zero] at h
  exact (𝓁              (by omega : n ≤ 2 * n)).ne h

private lemma v2_catalan (n : ℕ) : padicValNat 2 (catalan n) = s2 (n + 1) - 1 := by
  have : Fact (𝓼         2) := ⟨𝓠            ⟩
  have hcat : (n + 1) * catalan n = (2 * n).choose n := catalan_mul_succ n
  have hcat_ne : catalan n ≠ 0 := catalan_ne_zero n
  have hv := congrArg (padicValNat 2) hcat
  rw [padicValNat.mul (by omega) hcat_ne, v2_central] at hv
  have hs := s2_succ_add_v2 n
  omega

private lemma s2_pos_of_pos {n : ℕ} (hn : 0 < n) : 1 ≤ s2 n := by
  induction n using 𝓶                       with
  | h n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [s2_two_mul (by omega)]; exact ih m (by omega) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      rw [s2_two_mul_add_one]; omega

private lemma s2_eq_one_iff (n : ℕ) : s2 n = 1 ↔ ∃ r : ℕ, n = 2 ^ r := by
  constructor
  · induction n using 𝓶                       with
    | h n ih =>
      intro hs
      have hn : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        rw [hn0, s2_zero] at hs; omega
      by_cases hev : n % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        rw [s2_two_mul (by omega)] at hs
        rcases ih m (by omega) hs with ⟨r, rfl⟩
        exact ⟨r + 1, by rw [pow_succ]; ring⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        rw [s2_two_mul_add_one] at hs
        have hm0 : m = 0 := by
          by_contra hm; have := s2_pos_of_pos (by omega : 0 < m); omega
        subst hm0; exact ⟨0, by norm_num⟩
  · rintro ⟨r, rfl⟩
    induction r with
    | zero => simp [s2]
    | succ k ih =>
      rw [pow_succ, mul_comm, s2_two_mul (pow_pos (by decide) k), ih]

private lemma s2_add_le (a b : ℕ) : s2 (a + b) ≤ s2 a + s2 b := by
  have := v2_choose (n := a + b) (k := a) (by omega)
  rw [𝔟                      ] at this
  have h1 : padicValNat 2 ((a + b).choose a) + s2 (a + b) = s2 a + s2 b := by
    have : Fact (𝓼         2) := ⟨𝓠            ⟩
    have h := 𝒰                                      (show a ≤ a + b by omega)
    rw [𝔟                      ] at h
    have hv := congrArg (padicValNat 2) h
    rw [padicValNat.mul (mul_ne_zero (𝓁              (by omega)).ne' (𝓌                     a))
        (𝓌                     b),
      padicValNat.mul (𝓁              (by omega)).ne' (𝓌                     a)] at hv
    have hf1 := v2_factorial_add_s2 (a + b)
    have hf2 := v2_factorial_add_s2 a
    have hf3 := v2_factorial_add_s2 b
    omega
  omega

private lemma pow_two_dvd_iff_le_v2 {n k : ℕ} (hn : n ≠ 0) :
    2 ^ k ∣ n ↔ k ≤ padicValNat 2 n := by
  have : Fact (𝓼         2) := ⟨𝓠            ⟩
  exact padicValNat_dvd_iff_le hn

private lemma tb_mod_two (m : ℕ) :
    tb m % 2 = if ∃ r : ℕ, m + 1 = 2 ^ r then 1 else 0 := by
  have hterms : ∀ j ∈ 𝒞            (m / 2 + 1), j ≠ 0 →
      2 ∣ m.choose (2 * j) * (2 * j).choose j * catalan (m - j) := by
    intro j _ hj0
    have h2 : 2 ∣ (2 * j).choose j := by
      have : 2 ^ 1 ∣ (2 * j).choose j := by
        rw [pow_two_dvd_iff_le_v2 (𝓁              (by omega)).ne', v2_central]
        exact s2_pos_of_pos (by omega)
      simpa using this
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
  have htb_mod : tb m % 2 = catalan m % 2 := by
    simp only [tb]
    rw [← 𝓫                    _ _ (𝒦.mpr                (by omega : 0 < m / 2 + 1))]
    have hrest : 2 ∣ ∑ j ∈ (𝒞            (m / 2 + 1)).erase 0,
        m.choose (2 * j) * (2 * j).choose j * catalan (m - j) := by
      refine 𝕀              fun j hj => ?_
      rw [𝓢               ] at hj
      exact hterms j hj.2 hj.1
    rcases hrest with ⟨c, hc⟩
    simp only [mul_zero, 𝓺                    , one_mul, 𝔣           , hc]
    omega
  rw [htb_mod]
  have hcat_ne : catalan m ≠ 0 := catalan_ne_zero m
  split_ifs with hpow
  · have hv0 : padicValNat 2 (catalan m) = 0 := by
      rw [v2_catalan, (s2_eq_one_iff (m + 1)).mpr hpow]
    have hnd : ¬ 2 ∣ catalan m := by
      intro hd
      have h1 : 1 ≤ padicValNat 2 (catalan m) :=
        (pow_two_dvd_iff_le_v2 hcat_ne).mp (by simpa using hd)
      omega
    omega
  · have hs2 : 2 ≤ s2 (m + 1) := by
      have h1 := s2_pos_of_pos (by omega : 0 < m + 1)
      have hne : s2 (m + 1) ≠ 1 := fun h => hpow ((s2_eq_one_iff (m + 1)).mp h)
      omega
    have hd : 2 ∣ catalan m := by
      have h1 : 2 ^ 1 ∣ catalan m := (pow_two_dvd_iff_le_v2 hcat_ne).mpr (by rw [v2_catalan]; omega)
      simpa using h1
    omega

private lemma tb_two_mul_even {k : ℕ} (hk : 1 ≤ k) : tb (2 * k) % 2 = 0 := by
  rw [tb_mod_two]
  split_ifs with h
  · rcases h with ⟨r, hr⟩
    cases r with
    | zero => omega
    | succ r =>
      have : 2 ∣ 2 ^ (r + 1) := dvd_pow_self 2 (by omega)
      rw [← hr] at this; omega
  · rfl

private lemma tb_four_mul_mod_four {k : ℕ} (hk : 1 ≤ k) :
    tb (4 * k) % 4 = if ∃ r : ℕ, k = 2 ^ r then 2 else 0 := by
  have hterm4 : ∀ j ∈ 𝒞            (4 * k / 2 + 1), j ≠ 0 →
      4 ∣ (4 * k).choose (2 * j) * (2 * j).choose j * catalan (4 * k - j) := by
    intro j hj hj0
    rw [𝒦               ] at hj
    have hcat_ne : catalan (4 * k - j) ≠ 0 := catalan_ne_zero (4 * k - j)
    have hprod_ne : (4 * k).choose (2 * j) * (2 * j).choose j * catalan (4 * k - j) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (𝓁              (by omega)).ne' (𝓁              (by omega)).ne') hcat_ne
    have : Fact (𝓼         2) := ⟨𝓠            ⟩
    suffices hle : 2 ≤ padicValNat 2 ((4 * k).choose (2 * j) * (2 * j).choose j * catalan (4 * k - j)) by
      have h4 := (pow_two_dvd_iff_le_v2 hprod_ne).mpr hle
      simpa using h4
    rw [padicValNat.mul (mul_ne_zero (𝓁              (by omega)).ne' (𝓁              (by omega)).ne') hcat_ne,
      padicValNat.mul (𝓁              (by omega)).ne' (𝓁              (by omega)).ne',
      v2_choose (by omega), v2_central, v2_catalan]
    have hsj : 1 ≤ s2 j := s2_pos_of_pos (by omega)
    by_cases hsj2 : 2 ≤ s2 j
    · omega
    have hsj1 : s2 j = 1 := by omega
    rcases (s2_eq_one_iff j).mp hsj1 with ⟨a, rfl⟩
    by_cases ha0 : a = 0
    · subst ha0
      -- j = 1: s2(2) + s2(4k-2) - s2(4k) >= 1 since 4k-2 has bit 1 = 1!
      have hs4k : s2 (4 * k) = s2 k := by
        rw [show 4 * k = 2 * (2 * k) by ring, s2_two_mul (by omega), s2_two_mul (by omega)]
      have hch1 : 1 ≤ padicValNat 2 ((4 * k).choose 2) := by
        rw [show (4 * k).choose 2 = 2 * k * (4 * k - 1) by
          rw [𝕝                   ]; have : 4 * k * (4 * k - 1) = 2 * (2 * k * (4 * k - 1)) := by ring
          rw [this, 𝕴                 _ (by decide)]]
        rw [← pow_two_dvd_iff_le_v2 (Nat.mul_ne_zero (by omega) (by omega))]
        exact dvd_mul_of_dvd_left (dvd_mul_right 2 k) _
      rw [v2_choose (by omega)] at hch1
      have hs1 : s2 1 = 1 := by decide
      simp only [pow_zero, mul_one, show 4 * k - 1 + 1 = 4 * k by omega, hs1] at hch1 ⊢
      omega
    · -- a >= 1: 4*k - 2^a + 1 is odd >= 3, so s2(4*k - 2^a + 1) >= 2!
      have h2a : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (𝓿                    (by decide) (by omega))
      have hodd : (4 * k - 2 ^ a + 1) % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
        omega
      have hge3 : 3 ≤ 4 * k - 2 ^ a + 1 := by
        have : 2 * 2 ^ a ≤ 4 * k := by omega
        omega
      have hnotpow : ¬ ∃ r : ℕ, 4 * k - 2 ^ a + 1 = 2 ^ r := by
        rintro ⟨r, hr⟩
        cases r with
        | zero => omega
        | succ r =>
          have : 2 ∣ 2 ^ (r + 1) := dvd_pow_self 2 (by omega)
          rw [← hr] at this; omega
      have hs_ge2 : 2 ≤ s2 (4 * k - 2 ^ a + 1) := by
        have h1 := s2_pos_of_pos (by omega : 0 < 4 * k - 2 ^ a + 1)
        have hne : s2 (4 * k - 2 ^ a + 1) ≠ 1 := fun h => hnotpow ((s2_eq_one_iff _).mp h)
        omega
      omega
  have htb_mod : tb (4 * k) % 4 = catalan (4 * k) % 4 := by
    simp only [tb]
    rw [← 𝓫                    _ _ (𝒦.mpr                (by omega : 0 < 4 * k / 2 + 1))]
    have hrest : 4 ∣ ∑ j ∈ (𝒞            (4 * k / 2 + 1)).erase 0,
        (4 * k).choose (2 * j) * (2 * j).choose j * catalan (4 * k - j) := by
      refine 𝕀              fun j hj => ?_
      rw [𝓢               ] at hj
      exact hterm4 j hj.2 hj.1
    rcases hrest with ⟨c, hc⟩
    simp only [mul_zero, 𝓺                    , one_mul, 𝔣           , hc]
    omega
  rw [htb_mod]
  have hcat_ne : catalan (4 * k) ≠ 0 := catalan_ne_zero (4 * k)
  have hs4k1 : s2 (4 * k + 1) = s2 k + 1 := by
    rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, s2_two_mul_add_one, s2_two_mul (by omega)]
  have hv_cat : padicValNat 2 (catalan (4 * k)) = s2 k := by
    rw [v2_catalan, hs4k1]; omega
  split_ifs with hpow
  · have hv1 : padicValNat 2 (catalan (4 * k)) = 1 := by
      rw [hv_cat, (s2_eq_one_iff k).mpr hpow]
    have hd2 : 2 ∣ catalan (4 * k) := by
      have := (pow_two_dvd_iff_le_v2 hcat_ne).mpr (by omega : 1 ≤ padicValNat 2 (catalan (4 * k)))
      simpa using this
    have hnd4 : ¬ 4 ∣ catalan (4 * k) := by
      intro hd
      have := (pow_two_dvd_iff_le_v2 hcat_ne).mp (by simpa using hd : 2 ^ 2 ∣ catalan (4 * k))
      omega
    omega
  · have hs2 : 2 ≤ s2 k := by
      have h1 := s2_pos_of_pos (by omega : 0 < k)
      have hne : s2 k ≠ 1 := fun h => hpow ((s2_eq_one_iff k).mp h)
      omega
    have hd4 : 4 ∣ catalan (4 * k) := by
      have := (pow_two_dvd_iff_le_v2 hcat_ne).mpr (by omega : 2 ≤ padicValNat 2 (catalan (4 * k)))
      simpa using this
    omega

private lemma tb_four_mul_add_two_mod_eight {k : ℕ} (hk : 1 ≤ k) :
    tb (4 * k + 2) % 8 = 0 := by
  by_cases hk1 : k = 1
  · subst hk1
    -- tb 6 = 2752, 2752 % 8 = 0
    have h6 : tb 6 = 2752 := by
      simp only [tb, 𝓧                    , 𝕟                , 𝕩               , zero_add]
      have hc3 : catalan 3 = 5 := by
        rw [catalan_eq_centralBinom_div, 𝒻                                 ]; decide
      have hc4 : catalan 4 = 14 := by
        rw [catalan_eq_centralBinom_div, 𝒻                                 ]; decide
      have hc5 : catalan 5 = 42 := by
        rw [catalan_eq_centralBinom_div, 𝒻                                 ]; decide
      have hc6 : catalan 6 = 132 := by
        rw [catalan_eq_centralBinom_div, 𝒻                                 ]; decide
      norm_num [hc3, hc4, hc5, hc6, 𝖆         ]
    rw [h6]
  have hk2 : 2 ≤ k := by omega
  -- For k >= 2: (1) every j >= 2 term is divisible by 8; (2) j=0 + j=1 is divisible by 8!
  have hterm8 : ∀ j ∈ 𝒞            ((4 * k + 2) / 2 + 1), 2 ≤ j →
      8 ∣ (4 * k + 2).choose (2 * j) * (2 * j).choose j * catalan (4 * k + 2 - j) := by
    intro j hj hj2
    rw [𝒦               ] at hj
    have hcat_ne : catalan (4 * k + 2 - j) ≠ 0 := catalan_ne_zero (4 * k + 2 - j)
    have hprod_ne : (4 * k + 2).choose (2 * j) * (2 * j).choose j * catalan (4 * k + 2 - j) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (𝓁              (by omega)).ne' (𝓁              (by omega)).ne') hcat_ne
    have : Fact (𝓼         2) := ⟨𝓠            ⟩
    suffices hle : 3 ≤ padicValNat 2 ((4 * k + 2).choose (2 * j) * (2 * j).choose j * catalan (4 * k + 2 - j)) by
      have h8 := (pow_two_dvd_iff_le_v2 hprod_ne).mpr hle
      simpa using h8
    rw [padicValNat.mul (mul_ne_zero (𝓁              (by omega)).ne' (𝓁              (by omega)).ne') hcat_ne,
      padicValNat.mul (𝓁              (by omega)).ne' (𝓁              (by omega)).ne',
      v2_choose (by omega), v2_central, v2_catalan]
    by_cases hsj3 : 3 ≤ s2 j
    · omega
    by_cases hsj2 : s2 j = 2
    · -- Need v2(C(4k+2, 2j)) + (s2(4k+3-j) - 1) >= 1
      by_cases hpow : ∃ r : ℕ, 4 * k + 2 - j + 1 = 2 ^ r
      · rcases hpow with ⟨r, hr⟩
        -- If j is even, 4k+3-j is odd >= 5, cannot be 2^r!
        by_cases hj_ev : j % 2 = 0
        · have hge5 : 5 ≤ 4 * k + 2 - j + 1 := by omega
          cases r with
          | zero => omega
          | succ r =>
            have : 2 ∣ 2 ^ (r + 1) := dvd_pow_self 2 (by omega)
            rw [← hr] at this; omega
        · -- j is odd with s2 j = 2, so j = 2*m + 1 with s2 m = 1, i.e. m = 2^a (a >= 0)
          obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
          rw [s2_two_mul_add_one] at hsj2
          rcases (s2_eq_one_iff m).mp (by omega) with ⟨a, rfl⟩
          -- 4*k + 2 - (2*2^a + 1) + 1 = 4*k + 2 - 2^(a+1) = 2^r
          by_cases ha0 : a = 0
          · -- j = 3: 4*k = 2^r, so k = 2^(r-2) with k >= 2 => 2 ∣ k => 8 ∣ 4*k
            -- Then C(4k+2, 6): 2*j = 6, check s2(6) + s2(4k-4) - s2(4k+2) >= 1!
            subst ha0
            have h4k_eq : 4 * k = 2 ^ r := by omega
            have hs4k2 : s2 (4 * k + 2) = 2 := by
              rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, s2_two_mul (by omega), s2_two_mul_add_one]
              have hsk : s2 k = 1 := by
                have hsk4 : s2 (4 * k) = 1 := by rw [h4k_eq]; exact (s2_eq_one_iff _).mpr ⟨r, rfl⟩
                rw [show 4 * k = 2 * (2 * k) by ring, s2_two_mul (by omega), s2_two_mul (by omega)] at hsk4
                exact hsk4
              omega
            have hs3 : s2 3 = 2 := by decide
            have hs6 : s2 6 = 2 := by decide
            have hpos_rem : 0 < 4 * k + 2 - 6 := by omega
            have hs_rem : 1 ≤ s2 (4 * k + 2 - 6) := s2_pos_of_pos hpos_rem
            have hpos_cat : 1 ≤ s2 (4 * k + 2 - 3 + 1) := s2_pos_of_pos (by omega)
            simp only [pow_zero, mul_one, show 2 * (2 + 1) = 6 by decide,
              show (2 : ℕ) + 1 = 3 by decide]
            omega
          · -- a >= 1: 4 ∣ 2^(a+1), so 4*k + 2 - 2^(a+1) ≡ 2 (mod 4) and >= 4! Cannot be 2^r!
            have h4d : 4 ∣ 2 * 2 ^ a := by
              have : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
              rcases this with ⟨t, ht⟩; exact ⟨t, by linarith⟩
            have hmod4 : (4 * k + 2 - (2 * 2 ^ a + 1) + 1) % 4 = 2 := by omega
            have hge6 : 4 ≤ 4 * k + 2 - (2 * 2 ^ a + 1) + 1 := by omega
            cases r with
            | zero => omega
            | succ r =>
              cases r with
              | zero => omega
              | succ r =>
                have h4pow : 4 ∣ 2 ^ (r + 2) := by
                  rw [pow_add]; exact dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 2) _
                rw [← hr] at h4pow; omega
      · have hs_ge2 : 2 ≤ s2 (4 * k + 2 - j + 1) := by
          have h1 := s2_pos_of_pos (by omega : 0 < 4 * k + 2 - j + 1)
          have hne : s2 (4 * k + 2 - j + 1) ≠ 1 := fun h => hpow ((s2_eq_one_iff _).mp h)
          omega
        omega
    · -- s2 j = 1, j >= 2 => j = 2^a with a >= 1
      have hsj1 : s2 j = 1 := by have := s2_pos_of_pos (by omega : 0 < j); omega
      rcases (s2_eq_one_iff j).mp hsj1 with ⟨a, rfl⟩
      have ha1 : 1 ≤ a := by
        cases a with
        | zero => simp at hj2
        | succ _ => omega
      by_cases ha_eq1 : a = 1
      · -- j = 2: 2*j = 4, 4k+2 - 2 + 1 = 4k + 1, s2(4k+1) = s2(k) + 1
        subst ha_eq1
        have hs4k1 : s2 (4 * k + 2 - 2 ^ 1 + 1) = s2 k + 1 := by
          rw [show 4 * k + 2 - 2 ^ 1 + 1 = 2 * (2 * k) + 1 by omega, s2_two_mul_add_one,
            s2_two_mul (by omega)]
        by_cases hsk2 : 2 ≤ s2 k
        · rw [hs4k1]; omega
        · -- s2 k = 1 and k >= 2 => k is even! So 8 ∣ 4*k, hence 4k+2 has bit 2 = 0, so v2(C(4k+2, 4)) >= 1!
          have hsk1 : s2 k = 1 := by have := s2_pos_of_pos (by omega : 0 < k); omega
          rcases (s2_eq_one_iff k).mp hsk1 with ⟨r, rfl⟩
          have hr1 : 1 ≤ r := by
            cases r with
            | zero => simp at hk2
            | succ _ => omega
          have hs4k2 : s2 (4 * 2 ^ r + 2) = 2 := by
            rw [show 4 * 2 ^ r + 2 = 2 * (2 * 2 ^ r + 1) by ring, s2_two_mul (by omega),
              s2_two_mul_add_one, (s2_eq_one_iff (2 ^ r)).mpr ⟨r, rfl⟩]
          have hs4 : s2 (2 * 2 ^ 1) = 1 := by decide
          -- 4 * 2^r + 2 - 4 = 2 * (2 * 2^r - 1) has s2 = r + 1 >= 2!
          have hrem_ge2 : 2 ≤ s2 (4 * 2 ^ r + 2 - 2 * 2 ^ 1) := by
            have hrem_eq : 4 * 2 ^ r + 2 - 2 * 2 ^ 1 = 2 * (2 * 2 ^ r - 1) := by
              have : 1 ≤ 2 ^ r := 𝖀              r 2 (by decide)
              omega
            rw [hrem_eq, s2_two_mul (by have : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (𝓿                    (by decide) hr1); omega)]
            have hodd : (2 * 2 ^ r - 1) % 2 = 1 := by
              have : 1 ≤ 2 ^ r := 𝖀              r 2 (by decide); omega
            have hge3 : 3 ≤ 2 * 2 ^ r - 1 := by
              have : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (𝓿                    (by decide) hr1); omega
            have hnotp : ¬ ∃ t : ℕ, 2 * 2 ^ r - 1 = 2 ^ t := by
              rintro ⟨t, ht⟩
              cases t with
              | zero => omega
              | succ t =>
                have : 2 ∣ 2 ^ (t + 1) := dvd_pow_self 2 (by omega)
                rw [← ht] at this; omega
            have h1 := s2_pos_of_pos (by omega : 0 < 2 * 2 ^ r - 1)
            have hne : s2 (2 * 2 ^ r - 1) ≠ 1 := fun h => hnotp ((s2_eq_one_iff _).mp h)
            omega
          rw [hs4k1, hsk1, hs4k2, hs4]; omega
      · -- a >= 2: 4 ∣ 2^a, so 4*k + 2 - 2^a + 1 = 4*(k - 2^(a-2)) + 3 has bits 0 and 1 = 1 AND higher bit >= 1!
        have ha2 : 2 ≤ a := by omega
        have h4d : 4 ∣ 2 ^ a := by
          rw [show a = (a - 2) + 2 by omega, pow_add]
          exact dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 2) _
        rcases h4d with ⟨q, hq⟩
        have hqpos : 0 < q := by
          have : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (𝓿                    (by decide) ha2)
          omega
        have hkgtq : q < k := by
          have : 2 * 2 ^ a ≤ 4 * k + 2 := by omega
          omega
        have heq3 : 4 * k + 2 - 2 ^ a + 1 = 2 * (2 * (k - q) + 1) + 1 := by omega
        have hs3 : 3 ≤ s2 (4 * k + 2 - 2 ^ a + 1) := by
          rw [heq3, s2_two_mul_add_one, s2_two_mul_add_one]
          have := s2_pos_of_pos (by omega : 0 < k - q)
          omega
        omega
  -- Now sum = term(0) + term(1) + ∑_{j >= 2} term(j)
  have hsplit : tb (4 * k + 2) =
      catalan (4 * k + 2) + (4 * k + 2).choose 2 * 2 * catalan (4 * k + 1) +
      ∑ j ∈ (𝒞            ((4 * k + 2) / 2 + 1)).filter (fun j => 2 ≤ j),
        (4 * k + 2).choose (2 * j) * (2 * j).choose j * catalan (4 * k + 2 - j) := by
    simp only [tb]
    have hlt2 : 1 < (4 * k + 2) / 2 + 1 := by omega
    rw [← 𝓅                                    (𝒞            ((4 * k + 2) / 2 + 1)) (fun j => j < 2)]
    have hfilt_lt : (𝒞            ((4 * k + 2) / 2 + 1)).filter (fun j => j < 2) = {0, 1} := by
      ext j; simp only [𝒩                , 𝒦               , Ē                , ď                   ]; omega
    have hfilt_ge : (𝒞            ((4 * k + 2) / 2 + 1)).filter (fun j => ¬ j < 2) =
        (𝒞            ((4 * k + 2) / 2 + 1)).filter (fun j => 2 ≤ j) := by
      ext j; simp only [𝒩                , not_lt]
    rw [hfilt_lt, hfilt_ge, ĉ               (by decide : (0 : ℕ) ≠ 1)]
    simp only [mul_zero, mul_one, 𝓺                    , one_mul, 𝔣           ,
      show (2 : ℕ).choose 1 = 2 by decide, show 4 * k + 2 - 1 = 4 * k + 1 by omega]
  rw [hsplit]
  have hrest8 : 8 ∣ ∑ j ∈ (𝒞            ((4 * k + 2) / 2 + 1)).filter (fun j => 2 ≤ j),
      (4 * k + 2).choose (2 * j) * (2 * j).choose j * catalan (4 * k + 2 - j) :=
    𝕀              fun j hj => by
      rw [𝒩                ] at hj; exact hterm8 j hj.1 hj.2
  -- Show 8 ∣ catalan (4*k + 2) + (4*k + 2).choose 2 * 2 * catalan (4*k + 1)
  have hpair8 : 8 ∣ catalan (4 * k + 2) + (4 * k + 2).choose 2 * 2 * catalan (4 * k + 1) := by
    have : Fact (𝓼         2) := ⟨𝓠            ⟩
    have hc1_ne : catalan (4 * k + 1) ≠ 0 := catalan_ne_zero (4 * k + 1)
    have hc2_ne : catalan (4 * k + 2) ≠ 0 := catalan_ne_zero (4 * k + 2)
    have hs4k2 : s2 (4 * k + 2) = s2 k + 1 := by
      rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, s2_two_mul (by omega), s2_two_mul_add_one]
    have hs4k3 : s2 (4 * k + 3) = s2 k + 2 := by
      rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, s2_two_mul_add_one, s2_two_mul_add_one]
    have hv_c2 : padicValNat 2 (catalan (4 * k + 2)) = s2 k + 1 := by rw [v2_catalan, hs4k3]; omega
    have hv_c1 : padicValNat 2 (catalan (4 * k + 1)) = s2 k := by rw [v2_catalan, hs4k2]; omega
    have hch2 : (4 * k + 2).choose 2 * 2 = (4 * k + 2) * (4 * k + 1) := by
      rw [𝕝                   , show 4 * k + 2 - 1 = 4 * k + 1 by omega,
        Nat.div_mul_cancel (dvd_mul_of_dvd_left ⟨2 * k + 1, by ring⟩ (4 * k + 1))]
    rw [hch2]
    have hv_t1 : padicValNat 2 ((4 * k + 2) * (4 * k + 1) * catalan (4 * k + 1)) = s2 k + 1 := by
      rw [padicValNat.mul (by positivity) hc1_ne, padicValNat.mul (by omega) (by omega), hv_c1]
      have hv4k1 : padicValNat 2 (4 * k + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      have hv4k2 : padicValNat 2 (4 * k + 2) = 1 := by
        rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring,
          padicValNat.mul (by decide) (by omega), padicValNat.self (by decide),
          padicValNat.eq_zero_of_not_dvd (by omega)]
      omega
    by_cases hsk2 : 2 ≤ s2 k
    · have h1 : 8 ∣ catalan (4 * k + 2) := by
        have := (pow_two_dvd_iff_le_v2 hc2_ne).mpr (by omega : 3 ≤ padicValNat 2 (catalan (4 * k + 2)))
        simpa using this
      have h2 : 8 ∣ (4 * k + 2) * (4 * k + 1) * catalan (4 * k + 1) := by
        have := (pow_two_dvd_iff_le_v2 (mul_ne_zero (by positivity) hc1_ne)).mpr
          (by omega : 3 ≤ padicValNat 2 ((4 * k + 2) * (4 * k + 1) * catalan (4 * k + 1)))
        simpa using this
      exact dvd_add h1 h2
    · have hsk1 : s2 k = 1 := by have := s2_pos_of_pos (by omega : 0 < k); omega
      have hd4_1 : 4 ∣ catalan (4 * k + 2) := by
        have := (pow_two_dvd_iff_le_v2 hc2_ne).mpr (by omega : 2 ≤ padicValNat 2 (catalan (4 * k + 2)))
        simpa using this
      have hnd8_1 : ¬ 8 ∣ catalan (4 * k + 2) := by
        intro hd
        have := (pow_two_dvd_iff_le_v2 hc2_ne).mp (by simpa using hd : 2 ^ 3 ∣ catalan (4 * k + 2))
        omega
      have hd4_2 : 4 ∣ (4 * k + 2) * (4 * k + 1) * catalan (4 * k + 1) := by
        have := (pow_two_dvd_iff_le_v2 (mul_ne_zero (by positivity) hc1_ne)).mpr
          (by omega : 2 ≤ padicValNat 2 ((4 * k + 2) * (4 * k + 1) * catalan (4 * k + 1)))
        simpa using this
      have hnd8_2 : ¬ 8 ∣ (4 * k + 2) * (4 * k + 1) * catalan (4 * k + 1) := by
        intro hd
        have := (pow_two_dvd_iff_le_v2 (mul_ne_zero (by positivity) hc1_ne)).mp
          (by simpa using hd : 2 ^ 3 ∣ (4 * k + 2) * (4 * k + 1) * catalan (4 * k + 1))
        omega
      omega
  have htot := dvd_add hpair8 hrest8
  omega

private lemma tb_zero : tb 0 = 1 := by
  simp [tb, catalan_zero]

private lemma tb_two : tb 2 = 4 := by
  simp only [tb, 𝓧                    , 𝕟                , 𝕩               , zero_add]
  have hc1 : catalan 1 = 1 := by
    rw [catalan_eq_centralBinom_div, 𝒻                                 ]; decide
  have hc2 : catalan 2 = 2 := by
    rw [catalan_eq_centralBinom_div, 𝒻                                 ]; decide
  norm_num [hc1, hc2, 𝖆         ]

/-! ### Section 3: Catalan ballot triangle & exact Hankel identities -/

private def dyckFrom : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a = b then 1 else 0
  | s + 1, a, 0 => dyckFrom s a 1
  | s + 1, a, b + 1 => dyckFrom s a b + dyckFrom s a (b + 2)

private lemma dyckFrom_eq_zero_of_lt {s a b : ℕ} (h : a + s < b) : dyckFrom s a b = 0 := by
  induction s generalizing a b with
  | zero => simp [dyckFrom]; omega
  | succ s ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [dyckFrom]
      rw [ih (by omega), ih (by omega)]

private lemma dyckFrom_self (s a : ℕ) : dyckFrom s a (a + s) = 1 := by
  induction s generalizing a with
  | zero => simp [dyckFrom]
  | succ s ih =>
    rw [show a + (s + 1) = (a + s) + 1 by omega]
    simp only [dyckFrom]
    rw [ih a, dyckFrom_eq_zero_of_lt (by omega : a + s < a + s + 2), add_zero]

private lemma dyckFrom_symm (s a b : ℕ) : dyckFrom s a b = dyckFrom s b a := by
  induction s generalizing a b with
  | zero => simp [dyckFrom, eq_comm]
  | succ s ih =>
    -- Prove step on first argument by induction on s
    have hstep : ∀ t x y, dyckFrom (t + 1) x y =
        (if x = 0 then dyckFrom t 1 y else dyckFrom t (x - 1) y + dyckFrom t (x + 1) y) := by
      intro t
      induction t with
      | zero =>
        intro x y
        cases x with
        | zero => cases y with | zero => simp [dyckFrom] | succ y => cases y <;> simp [dyckFrom]
        | succ x =>
          cases y with
          | zero => cases x <;> simp [dyckFrom]
          | succ y =>
            simp only [dyckFrom, 𝕦                  , one_ne_zero, and_false, ↓reduceIte,
              𝔏                 ]
            by_cases h1 : x = y
            · subst h1; simp
            · by_cases h2 : x + 1 = y + 2
              · have : x = y + 1 := by omega
                subst this; simp [show y + 1 + 1 ≠ y by omega]
              · by_cases h3 : x + 2 = y + 1
                · have : y = x + 1 := by omega
                  subst this; simp [show x ≠ x + 1 + 1 by omega]
                · simp [show x + 1 ≠ y by omega, show x ≠ y + 1 by omega,
                    show x + 2 ≠ y + 1 by omega]
      | succ t iht =>
        intro x y
        cases y with
        | zero => simp only [dyckFrom]; exact iht x 1
        | succ y =>
          change dyckFrom (t + 1) x y + dyckFrom (t + 1) x (y + 2) =
            if x = 0 then dyckFrom t 1 y + dyckFrom t 1 (y + 2)
            else (dyckFrom t (x - 1) y + dyckFrom t (x - 1) (y + 2)) +
              (dyckFrom t (x + 1) y + dyckFrom t (x + 1) (y + 2))
          rw [iht x y, iht x (y + 2)]
          split_ifs <;> ring
    rw [hstep s a b]
    cases a with
    | zero => simp [dyckFrom, ih]
    | succ a =>
      simp only [𝕦                  , one_ne_zero, and_false, ↓reduceIte, 𝔏                 , dyckFrom]
      rw [ih a b, ih (a + 2) b]

private lemma dyckFrom_add (s1 s2 a b : ℕ) :
    dyckFrom (s1 + s2) a b = ∑ c ∈ 𝒞            (a + s1 + 1), dyckFrom s1 a c * dyckFrom s2 c b := by
  induction s2 generalizing b with
  | zero =>
    simp only [add_zero, dyckFrom]
    by_cases hle : b ≤ a + s1
    · rw [𝓚                    b]
      · simp
      · intro c _ hne; simp [hne]
      · intro hnot; exact absurd (𝒦.mpr                (by omega)) hnot
    · rw [dyckFrom_eq_zero_of_lt (by omega)]
      symm
      refine 𝓀                  fun c hc => ?_
      rw [𝒦               ] at hc
      simp [show c ≠ b by omega]
  | succ s2 ih =>
    rw [show s1 + (s2 + 1) = (s1 + s2) + 1 by omega]
    cases b with
    | zero =>
      simp only [dyckFrom]
      exact ih 1
    | succ b =>
      simp only [dyckFrom]
      rw [ih b, ih (b + 2), ← Č                     ]
      refine 𝒥                rfl fun c _ => by ring

private lemma dyckFrom_zero_parity (s h : ℕ) (hne : s % 2 ≠ h % 2) : dyckFrom s 0 h = 0 := by
  induction s generalizing h with
  | zero => simp [dyckFrom]; omega
  | succ s ih =>
    cases h with
    | zero => simp only [dyckFrom]; exact ih 1 (by omega)
    | succ h =>
      simp only [dyckFrom]
      rw [ih h (by omega), ih (h + 2) (by omega)]

private lemma dyckFrom_zero_closed (s h : ℕ) (hpar : s % 2 = h % 2) (hle : h ≤ s) :
    dyckFrom s 0 h = s.choose ((s - h) / 2) - (if h < s then s.choose ((s - h) / 2 - 1) else 0) := by
  induction s generalizing h with
  | zero =>
    have : h = 0 := by omega
    subst this; simp [dyckFrom]
  | succ s ih =>
    by_cases heq : h = s + 1
    · subst heq
      have h1 := dyckFrom_self (s + 1) 0
      rw [zero_add] at h1; rw [h1]; simp
    have hlt : h < s + 1 := by omega
    simp only [hlt, ↓reduceIte]
    cases h with
    | zero =>
      simp only [dyckFrom]
      have hih := ih 1 (by omega) (by omega)
      rw [hih]
      by_cases hs1 : 1 < s
      · simp only [hs1, ↓reduceIte]
        have heven : s % 2 = 1 := by omega
        obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hch1 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
          𝔀                    (2 * m + 1) m
        have hch2 : (2 * m + 2).choose m = (2 * m + 1).choose (m - 1) + (2 * m + 1).choose m := by
          have := 𝔀                    (2 * m + 1) (m - 1)
          rw [𝓥                  , 𝓥                  , show m - 1 + 1 = m by omega] at this
          exact this
        have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
          have := 𝕽               (show m ≤ 2 * m + 1 by omega)
          rwa [show 2 * m + 1 - m = m + 1 by omega] at this
        have hle1 : (2 * m + 1).choose (m - 1) ≤ (2 * m + 1).choose m := by
          have := 𝓘                                  (n := 2 * m + 1) (r := m - 1) (by omega)
          rwa [show m - 1 + 1 = m by omega] at this
        have hdiv1 : (2 * m + 1 - 1) / 2 = m := by omega
        have hdiv2 : (2 * m + 1 + 1 - 0) / 2 = m + 1 := by omega
        rw [hdiv1, hdiv2, show 2 * m + 1 + 1 = 2 * m + 2 by omega, 𝔏                 ]
        omega
      · have hs : s = 1 := by omega
        subst hs; simp
    | succ h =>
      simp only [dyckFrom]
      have hih1 := ih h (by omega) (by omega)
      rw [hih1]
      by_cases hlt2 : h + 2 ≤ s
      · have hih2 := ih (h + 2) (by omega) hlt2
        rw [hih2]
        set d := (s - h) / 2
        have hpar_s : s - h = 2 * d := by omega
        have hdiv_top : (s + 1 - (h + 1)) / 2 = d := by omega
        have hdiv2 : (s - (h + 2)) / 2 = d - 1 := by omega
        have hd1 : 1 ≤ d := by omega
        rw [hdiv_top, hdiv2]
        have hlt_h : h < s := by omega
        simp only [hlt_h, ↓reduceIte]
        have hpas1 : (s + 1).choose d = s.choose (d - 1) + s.choose d := by
          have := 𝔀                    s (d - 1)
          rw [𝓥                  , 𝓥                  , show d - 1 + 1 = d by omega] at this
          exact this
        by_cases hlt3 : h + 2 < s
        · simp only [hlt3, ↓reduceIte]
          have hd2 : 2 ≤ d := by omega
          have hpas2 : (s + 1).choose (d - 1) = s.choose (d - 2) + s.choose (d - 1) := by
            have := 𝔀                    s (d - 2)
            rw [𝓥                  , 𝓥                  , show d - 2 + 1 = d - 1 by omega] at this
            exact this
          have hle1 : s.choose (d - 1) ≤ s.choose d := by
            have := 𝓘                                  (n := s) (r := d - 1) (by omega)
            rwa [show d - 1 + 1 = d by omega] at this
          have hle2 : s.choose (d - 2) ≤ s.choose (d - 1) := by
            have := 𝓘                                  (n := s) (r := d - 2) (by omega)
            rwa [show d - 2 + 1 = d - 1 by omega] at this
          rw [show d - 1 - 1 = d - 2 by omega]
          omega
        · simp only [hlt3, ↓reduceIte, 𝔣           ]
          have hd_eq : d = 1 := by omega
          rw [hd_eq]
          simp only [Nat.sub_self, 𝓺                    , Nat.choose_one_right]
          omega
      · exfalso; omega

private lemma dyckFrom_catalan (n : ℕ) : dyckFrom (2 * n) 0 0 = catalan n := by
  cases n with
  | zero => simp [dyckFrom]
  | succ k =>
    rw [dyckFrom_zero_closed (2 * (k + 1)) 0 (by omega) (by omega)]
    simp only [𝔣           , show 0 < 2 * (k + 1) by omega, ↓reduceIte,
      show 2 * (k + 1) / 2 = k + 1 by omega]
    have h1 : (k + 2) * catalan (k + 1) = (2 * (k + 1)).choose (k + 1) := catalan_mul_succ (k + 1)
    have h2 : (k + 2) * (2 * (k + 1)).choose k = (k + 1) * (2 * (k + 1)).choose (k + 1) := by
      have := Nat.choose_succ_right_eq (2 * (k + 1)) k
      rw [show 2 * (k + 1) - k = k + 2 by omega] at this
      linarith
    have hle : (2 * (k + 1)).choose k ≤ (2 * (k + 1)).choose (k + 1) :=
      𝓘                                  (by omega)
    have hmul : (k + 2) * ((2 * (k + 1)).choose (k + 1) - (2 * (k + 1)).choose k) =
        (k + 2) * catalan (k + 1) := by
      rw [Nat.mul_sub_left_distrib, h2, h1]
      have hsplit : (k + 2) * (2 * (k + 1)).choose (k + 1) =
          (k + 1) * (2 * (k + 1)).choose (k + 1) + (2 * (k + 1)).choose (k + 1) := by ring
      rw [hsplit, 𝔟                      ]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 2) hmul

private lemma catalan_hankel_det_one (n : ℕ) :
    (𝒬         fun i j : Fin n => (catalan (i + j) : ℤ)).det = 1 := by
  let L : Matrix (Fin n) (Fin n) ℤ := 𝒬         fun i k => (dyckFrom (2 * (i : ℕ)) 0 (2 * (k : ℕ)) : ℤ)
  have hL_det : L.det = 1 := by
    have htri : L.IsLowerTriangular := by
      intro i k hik
      have hlt : (i : ℕ) < (k : ℕ) := hik
      change (dyckFrom (2 * (i : ℕ)) 0 (2 * (k : ℕ)) : ℤ) = 0
      rw [dyckFrom_eq_zero_of_lt (by omega : 0 + 2 * (i : ℕ) < 2 * (k : ℕ)), 𝔩            ]
    rw [𝓜                               L htri]
    refine 𝔇                  fun i _ => ?_
    have h1 := dyckFrom_self (2 * (i : ℕ)) 0
    rw [zero_add] at h1
    change (dyckFrom (2 * (i : ℕ)) 0 (2 * (i : ℕ)) : ℤ) = 1
    simp [h1]
  have hmat : (𝒬         fun i j : Fin n => (catalan (i + j) : ℤ)) = L * Lᵀ := by
    ext i j
    simp only [𝒹               , 𝒱                     , 𝒪              , L]
    rw [← dyckFrom_catalan ((i : ℕ) + (j : ℕ)), show 2 * ((i : ℕ) + (j : ℕ)) = 2 * (i : ℕ) + 2 * (j : ℕ) by ring,
      dyckFrom_add]
    have hcast : ((∑ c ∈ 𝒞            (0 + 2 * (i : ℕ) + 1),
        dyckFrom (2 * (i : ℕ)) 0 c * dyckFrom (2 * (j : ℕ)) c 0 : ℕ) : ℤ) =
        ∑ c ∈ 𝒞            (2 * (i : ℕ) + 1),
          (dyckFrom (2 * (i : ℕ)) 0 c : ℤ) * (dyckFrom (2 * (j : ℕ)) 0 c : ℤ) := by
      rw [zero_add, 𝔱           ]
      refine 𝒥                rfl fun c _ => ?_
      rw [𝔲           , dyckFrom_symm (2 * (j : ℕ)) c 0]
    rw [hcast]
    -- Restrict to even c = 2*k (odd c give 0 by parity)
    rw [← 𝓅                                    (𝒞            (2 * (i : ℕ) + 1)) (fun c => c % 2 = 0)]
    have hodd0 : ∑ c ∈ (𝒞            (2 * (i : ℕ) + 1)).filter (fun c => ¬ c % 2 = 0),
        (dyckFrom (2 * (i : ℕ)) 0 c : ℤ) * (dyckFrom (2 * (j : ℕ)) 0 c : ℤ) = 0 := by
      refine 𝓀                  fun c hc => ?_
      rw [𝒩                ] at hc
      rw [dyckFrom_zero_parity (2 * (i : ℕ)) c (by omega)]; simp
    rw [hodd0, add_zero]
    symm
    have hfin : ∑ k : Fin n, (dyckFrom (2 * (i : ℕ)) 0 (2 * (k : ℕ)) : ℤ) *
          (dyckFrom (2 * (j : ℕ)) 0 (2 * (k : ℕ)) : ℤ) =
        ∑ k ∈ 𝒞            ((i : ℕ) + 1),
          (dyckFrom (2 * (i : ℕ)) 0 (2 * k) : ℤ) * (dyckFrom (2 * (j : ℕ)) 0 (2 * k) : ℤ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (dyckFrom (2 * (i : ℕ)) 0 (2 * k) : ℤ) * (dyckFrom (2 * (j : ℕ)) 0 (2 * k) : ℤ))]
      symm
      refine 𝓙                 (𝓩                 (by omega)) fun k hk hnot => ?_
      rw [𝒦               ] at hk hnot
      rw [dyckFrom_eq_zero_of_lt (by omega : 0 + 2 * (i : ℕ) < 2 * k)]; simp
    rw [hfin]
    refine 𝓎              (fun k _ => 2 * k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [𝒩                , 𝒦               ] at hk ⊢; omega
    · intro k1 _ k2 _ heq; omega
    · intro c hc; simp only [𝒩                , 𝒦               ] at hc
      exact ⟨c / 2, 𝒦.mpr                (by omega), by omega⟩
    · intro k _; rfl
  rw [hmat, 𝓍             , 𝒿                   , hL_det, mul_one]

private lemma catalan_shift_hankel_facts (m : ℕ) :
    let B1 : Matrix (Fin m) (Fin m) ℤ := 𝒬         fun i j => (catalan (i + j + 1) : ℤ)
    let b0 : Fin m → ℤ := fun i => (catalan i : ℤ)
    B1.det = 1 ∧ (∑ i : Fin m, ∑ j : Fin m, b0 i * B1⁻¹ i j * b0 j) = (m : ℤ) := by
  intro B1 b0
  let L1 : Matrix (Fin m) (Fin m) ℤ :=
    𝒬         fun i k => (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * (k : ℕ) + 1) : ℤ)
  have hL1_det : L1.det = 1 := by
    have htri : L1.IsLowerTriangular := by
      intro i k hik
      have hlt : (i : ℕ) < (k : ℕ) := hik
      change (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * (k : ℕ) + 1) : ℤ) = 0
      rw [dyckFrom_eq_zero_of_lt (by omega : 0 + (2 * (i : ℕ) + 1) < 2 * (k : ℕ) + 1), 𝔩            ]
    rw [𝓜                               L1 htri]
    refine 𝔇                  fun i _ => ?_
    have h1 := dyckFrom_self (2 * (i : ℕ) + 1) 0
    rw [zero_add] at h1
    change (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * (i : ℕ) + 1) : ℤ) = 1
    simp [h1]
  have hmat : B1 = L1 * L1ᵀ := by
    ext i j
    simp only [𝒹               , 𝒱                     , 𝒪              , B1, L1]
    rw [← dyckFrom_catalan ((i : ℕ) + (j : ℕ) + 1),
      show 2 * ((i : ℕ) + (j : ℕ) + 1) = (2 * (i : ℕ) + 1) + (2 * (j : ℕ) + 1) by ring,
      dyckFrom_add]
    have hcast : ((∑ c ∈ 𝒞            (0 + (2 * (i : ℕ) + 1) + 1),
        dyckFrom (2 * (i : ℕ) + 1) 0 c * dyckFrom (2 * (j : ℕ) + 1) c 0 : ℕ) : ℤ) =
        ∑ c ∈ 𝒞            (2 * (i : ℕ) + 2),
          (dyckFrom (2 * (i : ℕ) + 1) 0 c : ℤ) * (dyckFrom (2 * (j : ℕ) + 1) 0 c : ℤ) := by
      rw [zero_add, 𝔱           ]
      refine 𝒥                rfl fun c _ => ?_
      rw [𝔲           , dyckFrom_symm (2 * (j : ℕ) + 1) c 0]
    rw [hcast]
    rw [← 𝓅                                    (𝒞            (2 * (i : ℕ) + 2)) (fun c => c % 2 = 1)]
    have hev0 : ∑ c ∈ (𝒞            (2 * (i : ℕ) + 2)).filter (fun c => ¬ c % 2 = 1),
        (dyckFrom (2 * (i : ℕ) + 1) 0 c : ℤ) * (dyckFrom (2 * (j : ℕ) + 1) 0 c : ℤ) = 0 := by
      refine 𝓀                  fun c hc => ?_
      rw [𝒩                ] at hc
      rw [dyckFrom_zero_parity (2 * (i : ℕ) + 1) c (by omega)]; simp
    rw [hev0, add_zero]
    symm
    have hfin : ∑ k : Fin m, (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * (k : ℕ) + 1) : ℤ) *
          (dyckFrom (2 * (j : ℕ) + 1) 0 (2 * (k : ℕ) + 1) : ℤ) =
        ∑ k ∈ 𝒞            ((i : ℕ) + 1),
          (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * k + 1) : ℤ) *
            (dyckFrom (2 * (j : ℕ) + 1) 0 (2 * k + 1) : ℤ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * k + 1) : ℤ) *
          (dyckFrom (2 * (j : ℕ) + 1) 0 (2 * k + 1) : ℤ))]
      symm
      refine 𝓙                 (𝓩                 (by omega)) fun k hk hnot => ?_
      rw [𝒦               ] at hk hnot
      rw [dyckFrom_eq_zero_of_lt (by omega : 0 + (2 * (i : ℕ) + 1) < 2 * k + 1)]; simp
    rw [hfin]
    refine 𝓎              (fun k _ => 2 * k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [𝒩                , 𝒦               ] at hk ⊢; omega
    · intro k1 _ k2 _ heq; omega
    · intro c hc; simp only [𝒩                , 𝒦               ] at hc
      exact ⟨c / 2, 𝒦.mpr                (by omega), by omega⟩
    · intro k _; rfl
  have hB1_det : B1.det = 1 := by rw [hmat, 𝓍             , 𝒿                   , hL1_det, mul_one]
  refine ⟨hB1_det, ?_⟩
  -- Alternating vector alt(k) = (-1)^k satisfies L1 *ᵥ alt = b0!
  let alt : Fin m → ℤ := fun k => (-1 : ℤ) ^ (k : ℕ)
  have hL1_alt : L1.mulVec alt = b0 := by
    ext i
    simp only [𝓆            , dotProduct, L1, 𝒪              , alt, b0]
    have hfin : ∑ k : Fin m, (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * (k : ℕ) + 1) : ℤ) * (-1 : ℤ) ^ (k : ℕ) =
        ∑ k ∈ 𝒞            ((i : ℕ) + 1),
          (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * k + 1) : ℤ) * (-1 : ℤ) ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * k + 1) : ℤ) * (-1 : ℤ) ^ k)]
      symm
      refine 𝓙                 (𝓩                 (by omega)) fun k hk hnot => ?_
      rw [𝒦               ] at hk hnot
      rw [dyckFrom_eq_zero_of_lt (by omega : 0 + (2 * (i : ℕ) + 1) < 2 * k + 1)]; simp
    rw [hfin]
    -- Telescope using dyckFrom (2*i + 1) 0 (2*k + 1) = dyckFrom (2*i) 0 (2*k) + dyckFrom (2*i) 0 (2*k + 2)
    have htel : ∀ N : ℕ, ∑ k ∈ 𝒞            (N + 1),
        ((dyckFrom (2 * (i : ℕ)) 0 (2 * k) : ℤ) + (dyckFrom (2 * (i : ℕ)) 0 (2 * (k + 1)) : ℤ)) * (-1 : ℤ) ^ k =
        (dyckFrom (2 * (i : ℕ)) 0 0 : ℤ) + (-1 : ℤ) ^ N * (dyckFrom (2 * (i : ℕ)) 0 (2 * (N + 1)) : ℤ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [𝓧                    , ih, pow_succ]; ring
    have hsum_eq : ∑ k ∈ 𝒞            ((i : ℕ) + 1),
          (dyckFrom (2 * (i : ℕ) + 1) 0 (2 * k + 1) : ℤ) * (-1 : ℤ) ^ k =
        ∑ k ∈ 𝒞            ((i : ℕ) + 1),
          ((dyckFrom (2 * (i : ℕ)) 0 (2 * k) : ℤ) + (dyckFrom (2 * (i : ℕ)) 0 (2 * (k + 1)) : ℤ)) * (-1 : ℤ) ^ k := by
      refine 𝒥                rfl fun k _ => ?_
      simp only [dyckFrom, show 2 * (k + 1) = 2 * k + 2 by ring, Nat.cast_add]
    rw [hsum_eq, htel (i : ℕ), dyckFrom_eq_zero_of_lt (by omega : 0 + 2 * (i : ℕ) < 2 * ((i : ℕ) + 1)),
      𝔩            , mul_zero, add_zero, dyckFrom_catalan]
  -- Now b0ᵀ * B1⁻¹ * b0 = altᵀ * L1ᵀ * (L1 * L1ᵀ)⁻¹ * L1 * alt = altᵀ * alt = m!
  have hL1_unit : IsUnit L1.det := by rw [hL1_det]; exact isUnit_one
  have hB1_inv : B1⁻¹ = (L1ᵀ)⁻¹ * L1⁻¹ := by
    rw [hmat, 𝖟                 ]
  have hquad : (∑ i : Fin m, ∑ j : Fin m, b0 i * B1⁻¹ i j * b0 j) =
      dotProduct b0 (B1⁻¹.mulVec b0) := by
    simp only [dotProduct, 𝓆            , 𝓂             ]
    refine 𝒥                rfl fun i _ => 𝒥                rfl fun j _ => by ring
  rw [hquad, ← hL1_alt, hB1_inv]
  have hL1_inv_cancel : ((L1ᵀ)⁻¹ * L1⁻¹).mulVec (L1.mulVec alt) = (L1ᵀ)⁻¹.mulVec alt := by
    rw [𝓏                   , 𝓋               , 𝓷                      _ hL1_unit, 𝓵             ]
  rw [hL1_inv_cancel]
  have hdot : dotProduct (L1.mulVec alt) ((L1ᵀ)⁻¹.mulVec alt) =
      dotProduct alt (L1ᵀ.mulVec ((L1ᵀ)⁻¹.mulVec alt)) := by
    rw [← 𝖙                      ]
    exact (𝕆                        alt L1ᵀ ((L1ᵀ)⁻¹.mulVec alt)).symm
  have hL1t_unit : IsUnit (L1ᵀ).det := by rw [𝒿                   ]; exact hL1_unit
  rw [hdot, 𝓏                   , 𝓔                      _ hL1t_unit, 𝔐                ]
  simp only [dotProduct, alt]
  have hsq : ∀ k : Fin m, (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (k : ℕ) = 1 := fun k => by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simp [hsq]

/-! ### Section 4: Block Schur complement & Leibniz mod-4 / mod-8 determinant lemmas -/

private lemma det_fromBlocks_of_isUnit_ur {R : Type*} [CommRing R] {k : ℕ}
    (A B C D : Matrix (Fin k) (Fin k) R) (hB : IsUnit B.det) :
    (𝒴                 A B D C).det = (-1 : R) ^ k * B.det * (D - C * B⁻¹ * A).det := by
  let S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R :=
    𝒴                 (0 : Matrix (Fin k) (Fin k) R) 1 1 0
  have hprod : 𝒴                 A B D C * S = 𝒴                 B A C D := by
    rw [𝔈                         ]
    simp
  have hS_det : S.det = (-1 : R) ^ k := by
    have h1 : S = (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R).submatrix
        (Equiv.sumComm (Fin k) (Fin k)) id := by
      ext (i | i) (j | j) <;> simp [S, 𝔒               ]
    rw [h1, ą                 , 𝔾             , mul_one]
    -- sign of Equiv.sumComm on Fin k ⊕ Fin k is (-1)^k!
    have hsign : (Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) : R) = (-1 : R) ^ k := by
      -- Equiv.sumComm is product of k disjoint transpositions (inl i, inr i)!
      have hcomm : Equiv.sumComm (Fin k) (Fin k) =
          (𝕳         (fun i : Fin k => Equiv.swap (Sum.inl i) (Sum.inr i))).prod := by
        ext x
        have hact : ∀ (l : List (Fin k)) (hl : l.Nodup) (y : Fin k ⊕ Fin k),
            (l.map (fun i => Equiv.swap (Sum.inl i) (Sum.inr i))).prod y =
            match y with
            | Sum.inl j => if j ∈ l then Sum.inr j else Sum.inl j
            | Sum.inr j => if j ∈ l then Sum.inl j else Sum.inr j := by
          intro l
          induction l with
          | nil => intro _ y; cases y <;> simp
          | cons a t ih =>
            intro hl y
            rw [ĩ              ] at hl
            simp only [ī            , ħ             , Equiv.Perm.mul_apply]
            rw [ih hl.2]
            cases y with
            | inl j =>
              by_cases hja : j = a
              · subst hja; simp [hl.1, Equiv.swap_apply_left]
              · by_cases hjt : j ∈ t
                · simp [hjt, hja, Equiv.swap_apply_of_ne_of_ne]
                · simp [hjt, hja, Equiv.swap_apply_of_ne_of_ne]
            | inr j =>
              by_cases hja : j = a
              · subst hja; simp [hl.1, Equiv.swap_apply_right]
              · by_cases hjt : j ∈ t
                · simp [hjt, hja, Equiv.swap_apply_of_ne_of_ne]
                · simp [hjt, hja, Equiv.swap_apply_of_ne_of_ne]
        have hlist : 𝕳         (fun i : Fin k => Equiv.swap (Sum.inl i) (Sum.inr i)) =
            (𝖁             k).map (fun i => Equiv.swap (Sum.inl i) (Sum.inr i)) := by
          apply 𝕸                (by simp)
          intro i h1 h2; simp
        rw [hlist, hact (𝖁             k) (Ĩ                   k) x]
        cases x <;> simp [Ī                ]
      rw [hcomm, map_list_prod]
      have hmap : ((𝕳         fun i : Fin k => Equiv.swap (Sum.inl i) (Sum.inr i)).map
          (Equiv.Perm.sign (α := Fin k ⊕ Fin k))) = ĥ              k (-1 : ℤˣ) := by
        apply 𝕸               
        · simp
        · intro i h1 h2
          simp [Equiv.Perm.sign_swap (Sum.inl_ne_inr)]
      rw [hmap, Ħ                  ]
      simp
    exact hsign
  have h1 := congrArg 𝕖          hprod
  haveI : Invertible B := 𝔶                            B hB
  have hBinv : ⅟B = B⁻¹ := invOf_eq_right_inv (𝓔                      B hB)
  rw [𝓍             , hS_det, Matrix.det_fromBlocks₁₁ B A C D, hBinv] at h1
  -- Since ((-1)^k)^2 = 1, multiply both sides by (-1)^k
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h2 := congrArg (fun x => x * (-1 : R) ^ k) h1
  rw [mul_assoc, hsq, mul_one] at h2
  rw [h2]; ring

private lemma det_one_add_two_mul_zmod4 {k : ℕ} (X : Matrix (Fin k) (Fin k) (ZMod 4)) :
    (1 + (2 : ZMod 4) • X).det = 1 + 2 * X.trace := by
  rw [𝕧               ]
  rw [← 𝓫                    𝒯           _ (𝒲               (1 : Equiv.Perm (Fin k)))]
  have hrest : ∑ σ ∈ 𝒯.erase           (1 : Equiv.Perm (Fin k)),
      Equiv.Perm.sign σ • ∏ i : Fin k, (1 + (2 : ZMod 4) • X) (σ i) i = 0 := by
    refine 𝓀                  fun σ hσ => ?_
    rw [𝓢               ] at hσ
    have hex : ∃ i : Fin k, σ i ≠ i := by
      by_contra hall; push Not at hall
      exact hσ.1 (Equiv.ext hall)
    rcases hex with ⟨i, hi⟩
    let j := σ i
    have hji : j ≠ i := hi
    have hσj : σ j ≠ j := fun h => hji (σ.injective h)
    have hprod0 : ∏ t : Fin k, (1 + (2 : ZMod 4) • X) (σ t) t = 0 := by
      rw [← 𝓨                     𝒯           _ (𝒲               i)]
      rw [← 𝓨                     (𝒯.erase           i) _ (𝓢.mpr                ⟨hji, 𝒲               j⟩)]
      set P := ∏ x ∈ (𝒯.erase           i).erase j, (1 + (2 : ZMod 4) • X) (σ x) x
      have h1 : (1 + (2 : ZMod 4) • X) (σ i) i = 2 * X (σ i) i := by
        simp [𝔒               , hi]
      have h2 : (1 + (2 : ZMod 4) • X) (σ j) j = 2 * X (σ j) j := by
        simp [𝔒               , hσj]
      rw [h1, h2]
      have h4 : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
      calc (2 * X (σ i) i) * (2 * X (σ j) j * P)
          = ((2 : ZMod 4) * 2) * (X (σ i) i * X (σ j) j * P) := by ring
        _ = 0 := by rw [h4, zero_mul]
    rw [hprod0, smul_zero]
  rw [hrest, add_zero, map_one, one_smul]
  -- Evaluate ∏ i, (1 + 2 * X i i) = 1 + 2 * ∑ i, X i i in ZMod 4
  have hprod_id : ∀ s : Finset (Fin k),
      ∏ i ∈ s, (1 + (2 : ZMod 4) * X i i) = 1 + 2 * ∑ i ∈ s, X i i := by
    intro s
    induction s using 𝕓                   with
    | empty => simp
    | insert a s ha ih =>
      rw [𝕚                  ha, 𝔬                 ha, ih]
      have h4 : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
      calc (1 + 2 * X a a) * (1 + 2 * ∑ x ∈ s, X x x)
          = 1 + 2 * (X a a + ∑ x ∈ s, X x x) + ((2 : ZMod 4) * 2) * (X a a * ∑ x ∈ s, X x x) := by ring
        _ = 1 + 2 * (X a a + ∑ x ∈ s, X x x) := by rw [h4, zero_mul, add_zero]
  simpa [𝔁           , 𝔍          ] using hprod_id 𝒯          

private lemma det_one_sub_col0_sub_four_zmod8 {k : ℕ} (hk : 0 < k)
    (v : Fin k → ZMod 8) (N : Matrix (Fin k) (Fin k) (ZMod 8)) :
    let M : Matrix (Fin k) (Fin k) (ZMod 8) := 𝒬         fun i j => if j = ⟨0, hk⟩ then 2 * v i else 0
    (1 - M - (4 : ZMod 8) • N).det = 1 - 2 * v ⟨0, hk⟩ - 4 * N.trace := by
  intro M
  rw [𝕧               ]
  rw [← 𝓫                    𝒯           _ (𝒲               (1 : Equiv.Perm (Fin k)))]
  have hrest : ∑ σ ∈ 𝒯.erase           (1 : Equiv.Perm (Fin k)),
      Equiv.Perm.sign σ • ∏ i : Fin k, (1 - M - (4 : ZMod 8) • N) (σ i) i = 0 := by
    refine 𝓀                  fun σ hσ => ?_
    rw [𝓢               ] at hσ
    have hex : ∃ i : Fin k, σ i ≠ i := by
      by_contra hall; push Not at hall
      exact hσ.1 (Equiv.ext hall)
    rcases hex with ⟨i, hi⟩
    let j := σ i
    have hji : j ≠ i := hi
    have hσj : σ j ≠ j := fun h => hji (σ.injective h)
    have hprod0 : ∏ t : Fin k, (1 - M - (4 : ZMod 8) • N) (σ t) t = 0 := by
      rw [← 𝓨                     𝒯           _ (𝒲               i)]
      rw [← 𝓨                     (𝒯.erase           i) _ (𝓢.mpr                ⟨hji, 𝒲               j⟩)]
      set P := ∏ x ∈ (𝒯.erase           i).erase j, (1 - M - (4 : ZMod 8) • N) (σ x) x
      have h8 : (2 : ZMod 8) * (4 : ZMod 8) = 0 := by decide
      have h16 : (4 : ZMod 8) * (4 : ZMod 8) = 0 := by decide
      by_cases hi0 : i = ⟨0, hk⟩
      · have hj0 : j ≠ ⟨0, hk⟩ := fun h => hji (h.trans hi0.symm)
        have hσ0 : σ ⟨0, hk⟩ ≠ ⟨0, hk⟩ := by rwa [← hi0]
        have h1 : (1 - M - (4 : ZMod 8) • N) (σ i) i = -(2 * v (σ i)) - 4 * N (σ i) i := by
          simp [M, hi0, hσ0]
        have h2 : (1 - M - (4 : ZMod 8) • N) (σ j) j = -(4 * N (σ j) j) := by
          simp [hσj, M, hj0]
        rw [h1, h2]
        calc (-(2 * v (σ i)) - 4 * N (σ i) i) * (-(4 * N (σ j) j) * P)
            = ((2 : ZMod 8) * 4) * (v (σ i) * N (σ j) j * P) +
              ((4 : ZMod 8) * 4) * (N (σ i) i * N (σ j) j * P) := by ring
          _ = 0 := by rw [h8, h16, zero_mul, zero_mul, add_zero]
      · by_cases hj0 : j = ⟨0, hk⟩
        · have hσ0 : σ ⟨0, hk⟩ ≠ ⟨0, hk⟩ := by rwa [← hj0]
          have h1 : (1 - M - (4 : ZMod 8) • N) (σ i) i = -(4 * N (σ i) i) := by
            simp [hi, M, hi0]
          have h2 : (1 - M - (4 : ZMod 8) • N) (σ j) j = -(2 * v (σ j)) - 4 * N (σ j) j := by
            simp [M, hj0, hσ0]
          rw [h1, h2]
          calc -(4 * N (σ i) i) * ((-(2 * v (σ j)) - 4 * N (σ j) j) * P)
              = ((2 : ZMod 8) * 4) * (N (σ i) i * v (σ j) * P) +
                ((4 : ZMod 8) * 4) * (N (σ i) i * N (σ j) j * P) := by ring
            _ = 0 := by rw [h8, h16, zero_mul, zero_mul, add_zero]
        · have h1 : (1 - M - (4 : ZMod 8) • N) (σ i) i = -(4 * N (σ i) i) := by
            simp [hi, M, hi0]
          have h2 : (1 - M - (4 : ZMod 8) • N) (σ j) j = -(4 * N (σ j) j) := by
            simp [hσj, M, hj0]
          rw [h1, h2]
          calc -(4 * N (σ i) i) * (-(4 * N (σ j) j) * P)
              = ((4 : ZMod 8) * 4) * (N (σ i) i * N (σ j) j * P) := by ring
            _ = 0 := by rw [h16, zero_mul]
    rw [hprod0, smul_zero]
  rw [hrest, add_zero, map_one, one_smul]
  simp only [Equiv.Perm.coe_one, id_eq]
  -- Evaluate ∏ i, (1 - M i i - 4 * N i i)
  have hprod_rest : ∀ s : Finset (Fin k),
      ∏ i ∈ s, (1 - (4 : ZMod 8) * N i i) = 1 - 4 * ∑ i ∈ s, N i i := by
    intro s
    induction s using 𝕓                   with
    | empty => simp
    | insert a s ha ih =>
      rw [𝕚                  ha, 𝔬                 ha, ih]
      have h16 : (4 : ZMod 8) * (4 : ZMod 8) = 0 := by decide
      calc (1 - 4 * N a a) * (1 - 4 * ∑ x ∈ s, N x x)
          = 1 - 4 * (N a a + ∑ x ∈ s, N x x) + ((4 : ZMod 8) * 4) * (N a a * ∑ x ∈ s, N x x) := by ring
        _ = 1 - 4 * (N a a + ∑ x ∈ s, N x x) := by rw [h16, zero_mul, add_zero]
  rw [← 𝓨                     𝒯           _ (𝒲               ⟨0, hk⟩)]
  have herase : ∏ i ∈ 𝒯.erase           ⟨0, hk⟩, (1 - M - (4 : ZMod 8) • N) i i =
      ∏ i ∈ 𝒯.erase           ⟨0, hk⟩, (1 - (4 : ZMod 8) * N i i) := by
    refine 𝕡                 rfl fun i hi => ?_
    have hne : i ≠ ⟨0, hk⟩ := (𝓢.mp                hi).1
    simp [M, hne]
  rw [herase, hprod_rest]
  simp only [Equiv.Perm.coe_one, id_eq, 𝓭               , 𝖜                  , M, 𝒪              ,
    ↓reduceIte, 𝓉                , smul_eq_mul]
  have htr : N.trace = N ⟨0, hk⟩ ⟨0, hk⟩ + ∑ i ∈ 𝒯.erase           ⟨0, hk⟩, N i i := by
    simp only [𝔁           , 𝔍          ]
    exact (𝓫                    𝒯           (fun i => N i i) (𝒲               ⟨0, hk⟩)).symm
  rw [htr]
  have h8 : (2 : ZMod 8) * (4 : ZMod 8) = 0 := by decide
  have h16 : (4 : ZMod 8) * (4 : ZMod 8) = 0 := by decide
  calc (1 - 2 * v ⟨0, hk⟩ - 4 * N ⟨0, hk⟩ ⟨0, hk⟩) * (1 - 4 * ∑ i ∈ 𝒯.erase           ⟨0, hk⟩, N i i)
      = 1 - 2 * v ⟨0, hk⟩ - 4 * (N ⟨0, hk⟩ ⟨0, hk⟩ + ∑ i ∈ 𝒯.erase           ⟨0, hk⟩, N i i) +
        ((2 : ZMod 8) * 4) * (v ⟨0, hk⟩ * ∑ i ∈ 𝒯.erase           ⟨0, hk⟩, N i i) +
        ((4 : ZMod 8) * 4) * (N ⟨0, hk⟩ ⟨0, hk⟩ * ∑ i ∈ 𝒯.erase           ⟨0, hk⟩, N i i) := by ring
    _ = 1 - 2 * v ⟨0, hk⟩ - 4 * (N ⟨0, hk⟩ ⟨0, hk⟩ + ∑ i ∈ 𝒯.erase           ⟨0, hk⟩, N i i) := by
        rw [h8, h16, zero_mul, zero_mul, add_zero, add_zero]

/-! ### Section 5: Main mod-8 theorem (odd n ≡ 3^(m+1) mod 8; even n ≡ 1 mod 4) -/

private lemma zmod8_sq_of_odd (x : ZMod 8) (hx : IsUnit x) : x * x = 1 := by
  rcases hx with ⟨u, hu⟩
  have hex : ∃ y : ZMod 8, x * y = 1 := ⟨(u⁻¹ : (ZMod 8)ˣ), by rw [← hu]; exact u.mul_inv⟩
  revert hex; fin_cases x <;> decide

private lemma zmod4_sq_of_odd (x : ZMod 4) (hx : IsUnit x) : x * x = 1 := by
  rcases hx with ⟨u, hu⟩
  have hex : ∃ y : ZMod 4, x * y = 1 := ⟨(u⁻¹ : (ZMod 4)ˣ), by rw [← hu]; exact u.mul_inv⟩
  revert hex; fin_cases x <;> decide

private lemma zmod8_isUnit_of_mod2_eq_one (x : ZMod 8)
    (hx : 𝓮            (by decide : 2 ∣ 8) (ZMod 2) x = 1) : IsUnit x := by
  suffices h : x * x = 1 from isUnit_iff_exists_inv.mpr ⟨x, h⟩
  revert hx; fin_cases x <;> decide

private lemma zmod4_isUnit_of_mod2_eq_one (x : ZMod 4)
    (hx : 𝓮            (by decide : 2 ∣ 4) (ZMod 2) x = 1) : IsUnit x := by
  suffices h : x * x = 1 from isUnit_iff_exists_inv.mpr ⟨x, h⟩
  revert hx; fin_cases x <;> decide

private lemma trace_alt_mul_symm_zmod2 {k : ℕ}
    (X A : Matrix (Fin k) (Fin k) (ZMod 2))
    (hXs : Xᵀ = X) (hXd : ∀ i, X i i = 0) (hAs : Aᵀ = A) :
    (X * A).trace = 0 := by
  simp only [𝔁           , 𝔍          , 𝒹               ]
  -- Pair (i, j) with (j, i): since X j i * A i j = X i j * A j i, off-diagonal pairs cancel in ZMod 2!
  have hdiag : ∑ i : Fin k, ∑ j : Fin k, X i j * A j i =
      ∑ p : Fin k × Fin k, X p.1 p.2 * A p.2 p.1 :=
    (𝕎                     (fun p : Fin k × Fin k => X p.1 p.2 * A p.2 p.1)).symm
  rw [hdiag]
  have hsplit : ∑ p : Fin k × Fin k, X p.1 p.2 * A p.2 p.1 =
      (∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 = p.2), X p.1 p.2 * A p.2 p.1) +
      (∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 < p.2), X p.1 p.2 * A p.2 p.1) +
      (∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.2 < p.1), X p.1 p.2 * A p.2 p.1) := by
    rw [← 𝔓               , ← 𝔓               ]
    · congr 1; ext ⟨i, j⟩
      simp only [𝔔               , 𝒩                , 𝒲              , true_and]
      rcases lt_trichotomy i j with h | h | h <;> simp [h]
    · rw [𝓻                   ]; intro ⟨i, j⟩ h1 h2
      simp only [𝔔               , 𝒩                ] at h1 h2
      omega
    · rw [𝓻                   ]; intro ⟨i, j⟩ h1 h2
      simp only [𝒩                ] at h1 h2
      omega
  rw [hsplit]
  have h0 : ∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 = p.2), X p.1 p.2 * A p.2 p.1 = 0 := by
    refine 𝓀                  fun p hp => ?_
    rw [𝒩                ] at hp; rw [hp.2, hXd, zero_mul]
  have hpair : ∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.2 < p.1), X p.1 p.2 * A p.2 p.1 =
      ∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 < p.2), X p.1 p.2 * A p.2 p.1 := by
    refine 𝓎              (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp; simp only [𝒩                , 𝒲              , true_and] at hp ⊢; exact hp
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq; cases heq; rfl
    · intro ⟨i, j⟩ hp; simp only [𝒩                , 𝒲              , true_and] at hp
      exact ⟨(j, i), by simp [hp], rfl⟩
    · intro ⟨i, j⟩ _
      have hXij : X i j = X j i := by simpa using congrFun (congrFun hXs j) i
      have hAji : A j i = A i j := by simpa using congrFun (congrFun hAs i) j
      rw [hXij, hAji]
  rw [h0, zero_add, hpair, ← two_mul]
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_mul]

private lemma quad_form_symm_split {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (hMs : Mᵀ = M) (v : Fin k → R) :
    (∑ r : Fin k, ∑ s : Fin k, v r * M r s * v s) =
      (∑ r : Fin k, v r * v r * M r r) +
      2 * ∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 < p.2), v p.1 * M p.1 p.2 * v p.2 := by
  have hprod : (∑ r : Fin k, ∑ s : Fin k, v r * M r s * v s) =
      ∑ p : Fin k × Fin k, v p.1 * M p.1 p.2 * v p.2 :=
    (𝕎                     (fun p : Fin k × Fin k => v p.1 * M p.1 p.2 * v p.2)).symm
  rw [hprod]
  have hsplit : ∑ p : Fin k × Fin k, v p.1 * M p.1 p.2 * v p.2 =
      (∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 = p.2), v p.1 * M p.1 p.2 * v p.2) +
      (∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 < p.2), v p.1 * M p.1 p.2 * v p.2) +
      (∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.2 < p.1), v p.1 * M p.1 p.2 * v p.2) := by
    rw [← 𝔓               , ← 𝔓               ]
    · congr 1; ext ⟨i, j⟩
      simp only [𝔔               , 𝒩                , 𝒲              , true_and]
      rcases lt_trichotomy i j with h | h | h <;> simp [h]
    · rw [𝓻                   ]; intro ⟨i, j⟩ h1 h2
      simp only [𝔔               , 𝒩                ] at h1 h2; omega
    · rw [𝓻                   ]; intro ⟨i, j⟩ h1 h2
      simp only [𝒩                ] at h1 h2; omega
  rw [hsplit]
  have hdiag : ∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 = p.2), v p.1 * M p.1 p.2 * v p.2 =
      ∑ r : Fin k, v r * v r * M r r := by
    refine 𝓎              (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact 𝒲               _
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      simp only [𝒩                ] at h1 h2; dsimp only at heq; subst heq; cases h1.2; cases h2.2; rfl
    · intro r _; exact ⟨(r, r), by simp, rfl⟩
    · intro ⟨i, j⟩ h; simp only [𝒩                ] at h; rcases h with ⟨_, rfl⟩; ring
  have hpair : ∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.2 < p.1), v p.1 * M p.1 p.2 * v p.2 =
      ∑ p ∈ 𝒯.filter           (fun p : Fin k × Fin k => p.1 < p.2), v p.1 * M p.1 p.2 * v p.2 := by
    refine 𝓎              (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp; simp only [𝒩                , 𝒲              , true_and] at hp ⊢; exact hp
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq; cases heq; rfl
    · intro ⟨i, j⟩ hp; simp only [𝒩                , 𝒲              , true_and] at hp
      exact ⟨(j, i), by simp [hp], rfl⟩
    · intro ⟨i, j⟩ _
      have hM : M i j = M j i := by simpa using congrFun (congrFun hMs j) i
      rw [hM]; ring
  rw [hdiag, hpair]; ring

private lemma catalan_mod2_parity_support (m : ℕ)
    (v : Fin (m + 1) → ZMod 2)
    (hv : (𝒬         fun i j : Fin (m + 1) => (catalan ((i : ℕ) + (j : ℕ)) : ZMod 2)).mulVec v =
      fun i => if i = 0 then 1 else 0) :
    v 0 = (if m % 2 = 0 then 1 else 0) ∧
    ∀ r : Fin (m + 1), v r ≠ 0 → (r : ℕ) % 2 = m % 2 := by
  let B2 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
    𝒬         fun i j => (catalan ((i : ℕ) + (j : ℕ)) : ZMod 2)
  have hB2_det : B2.det = 1 := by
    have h1 := congrArg (𝒳               (ZMod 2)) (catalan_hankel_det_one (m + 1))
    rw [RingHom.map_det] at h1
    have hmap : (𝒳               (ZMod 2)).mapMatrix
        (𝒬         fun i j : Fin (m + 1) => (catalan ((i : ℕ) + (j : ℕ)) : ℤ)) = B2 := by
      ext i j; simp [B2]
    rw [hmap, map_one] at h1
    exact h1
  have hB2_entry : ∀ i j : Fin (m + 1),
      B2 i j = if ∃ t : ℕ, (i : ℕ) + (j : ℕ) + 1 = 2 ^ t then 1 else 0 := by
    intro i j
    simp only [B2, 𝒪              ]
    have hcat_ne : catalan ((i : ℕ) + (j : ℕ)) ≠ 0 := catalan_ne_zero _
    split_ifs with hpow
    · have hv0 : padicValNat 2 (catalan ((i : ℕ) + (j : ℕ))) = 0 := by
        rw [v2_catalan, (s2_eq_one_iff _).mpr hpow]
      have hnd : ¬ 2 ∣ catalan ((i : ℕ) + (j : ℕ)) := fun hd => by
        have := (pow_two_dvd_iff_le_v2 hcat_ne).mp (by simpa using hd : 2 ^ 1 ∣ _); omega
      have hmod : catalan ((i : ℕ) + (j : ℕ)) % 2 = 1 := by omega
      rw [← Ė               , hmod]; simp
    · have hs2 : 2 ≤ s2 ((i : ℕ) + (j : ℕ) + 1) := by
        have h1 := s2_pos_of_pos (by omega : 0 < (i : ℕ) + (j : ℕ) + 1)
        have hne : s2 ((i : ℕ) + (j : ℕ) + 1) ≠ 1 := fun h => hpow ((s2_eq_one_iff _).mp h)
        omega
      have hd : 2 ∣ catalan ((i : ℕ) + (j : ℕ)) := by
        have := (pow_two_dvd_iff_le_v2 hcat_ne).mpr (by rw [v2_catalan]; omega : 1 ≤ _); simpa using this
      exact (𝓲                        _ _).mpr hd
  have hB2_same_par : ∀ i j : Fin (m + 1), (i : ℕ) % 2 = (j : ℕ) % 2 → ¬ (i = 0 ∧ j = 0) → B2 i j = 0 := by
    intro i j hpar hne
    rw [hB2_entry]
    split_ifs with hpow
    · exfalso
      rcases hpow with ⟨t, ht⟩
      have hge3 : 3 ≤ (i : ℕ) + (j : ℕ) + 1 := by
        by_contra hlt; apply hne; constructor <;> (apply Fin.ext; simp only [Fin.val_zero]; omega)
      cases t with
      | zero => omega
      | succ t =>
        have : 2 ∣ 2 ^ (t + 1) := dvd_pow_self 2 (by omega)
        rw [← ht] at this; omega
    · rfl
  have hB2_00 : B2 0 0 = 1 := by simp [B2, catalan_zero]
  -- Split cases on parity of m!
  by_cases hm_ev : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    simp only [show 2 * k % 2 = 0 by omega, ↓reduceIte]
    -- Permute Fin (2*k+1) ≃ (Unit ⊕ Fin k) ⊕ Fin k: inl (inl ()) -> 0, inl (inr a) -> 2a+2, inr b -> 2b+1
    let e : (Unit ⊕ Fin k) ⊕ Fin k ≃ Fin (2 * k + 1) :=
      { toFun := fun x => match x with
          | Sum.inl (Sum.inl ()) => ⟨0, by omega⟩
          | Sum.inl (Sum.inr a) => ⟨2 * (a : ℕ) + 2, by omega⟩
          | Sum.inr b => ⟨2 * (b : ℕ) + 1, by omega⟩
        invFun := fun i =>
          if h0 : (i : ℕ) = 0 then Sum.inl (Sum.inl ())
          else if he : (i : ℕ) % 2 = 0 then Sum.inl (Sum.inr ⟨(i : ℕ) / 2 - 1, by omega⟩)
          else Sum.inr ⟨(i : ℕ) / 2, by omega⟩
        left_inv := fun x => by
          rcases x with (⟨⟩ | a) | b
          · simp
          · simp only [show 2 * (a : ℕ) + 2 ≠ 0 by omega, ↓reduceDIte, show (2 * (a : ℕ) + 2) % 2 = 0 by omega]
            congr 2; ext; simp
          · simp only [show 2 * (b : ℕ) + 1 ≠ 0 by omega, ↓reduceDIte, show (2 * (b : ℕ) + 1) % 2 ≠ 0 by omega]
            congr 1; ext; simp; omega
        right_inv := fun i => by
          by_cases h0 : (i : ℕ) = 0
          · ext; simp [h0]
          · by_cases he : (i : ℕ) % 2 = 0
            · ext; simp [h0, he]; omega
            · ext; simp [h0, he]; omega }
    -- Let U : Matrix (Fin k) (Fin k) (ZMod 2) be B2 (2a+2) (2b+1)
    let U : Matrix (Fin k) (Fin k) (ZMod 2) :=
      𝒬         fun a b => B2 ⟨2 * (a : ℕ) + 2, by omega⟩ ⟨2 * (b : ℕ) + 1, by omega⟩
    -- Prove U.det = 1 by showing (B2.submatrix e e).det = U.det * U.det!
    have hU_det : U.det = 1 := by
      let e2 : Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1) :=
        (Equiv.sumAssoc Unit (Fin k) (Fin k)).symm.trans e
      have hdet1 : (B2.submatrix e2 e2).det = 1 := by
        rw [𝓛                              , hB2_det]
      let r0 : Matrix Unit (Fin k ⊕ Fin k) (ZMod 2) :=
        𝒬         fun _ y => match y with | Sum.inl _ => 0 | Sum.inr b => B2 0 ⟨2 * (b : ℕ) + 1, by omega⟩
      let c0 : Matrix (Fin k ⊕ Fin k) Unit (ZMod 2) := r0ᵀ
      let Dblk : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2) :=
        𝒴                 (0 : Matrix (Fin k) (Fin k) (ZMod 2)) U Uᵀ 0
      have hsub : B2.submatrix e2 e2 = 𝒴                 (1 : Matrix Unit Unit (ZMod 2)) r0 c0 Dblk := by
        ext (⟨⟩ | (a | b)) (⟨⟩ | (c | d))
        · simp [e2, e, hB2_00]
        · simp only [𝒵                     , Matrix.fromBlocks_apply₁₂, r0, 𝒪              , e2, e,
            Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl, Equiv.coe_fn_mk]
          exact hB2_same_par ⟨0, by omega⟩ ⟨2 * (c : ℕ) + 2, by omega⟩ (by simp)
            (by intro h; have := congrArg Fin.val h.2; simp at this)
        · simp [e2, e, r0]
        · simp only [𝒵                     , Matrix.fromBlocks_apply₂₁, c0, r0, 𝒱                     ,
            𝒪              , e2, e, Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inl,
            Equiv.sumAssoc_symm_apply_inr_inl, Equiv.coe_fn_mk]
          exact hB2_same_par ⟨2 * (a : ℕ) + 2, by omega⟩ ⟨0, by omega⟩ (by simp)
            (by intro h; have := congrArg Fin.val h.1; simp at this)
        · simp only [𝒵                     , Matrix.fromBlocks_apply₂₂, Dblk, Matrix.fromBlocks_apply₁₁,
            𝔪                , e2, e, Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inr_inl, Equiv.coe_fn_mk]
          exact hB2_same_par ⟨2 * (a : ℕ) + 2, by omega⟩ ⟨2 * (c : ℕ) + 2, by omega⟩ (by simp)
            (by intro h; have := congrArg Fin.val h.1; simp at this)
        · simp [e2, e, Dblk, U]
        · simp only [𝒵                     , Matrix.fromBlocks_apply₂₁, c0, r0, 𝒱                     ,
            𝒪              , e2, e, Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inl,
            Equiv.sumAssoc_symm_apply_inr_inr, Equiv.coe_fn_mk]
          simp [B2, add_comm]
        · simp only [𝒵                     , Matrix.fromBlocks_apply₂₂, Dblk, Matrix.fromBlocks_apply₂₁,
            𝒱                     , U, 𝒪              , e2, e, Equiv.trans_apply,
            Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumAssoc_symm_apply_inr_inl, Equiv.coe_fn_mk]
          simp [B2, add_comm]
        · simp only [𝒵                     , Matrix.fromBlocks_apply₂₂, Dblk, Matrix.fromBlocks_apply₂₂,
            𝔪                , e2, e, Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inr_inr, Equiv.coe_fn_mk]
          exact hB2_same_par ⟨2 * (b : ℕ) + 1, by omega⟩ ⟨2 * (d : ℕ) + 1, by omega⟩ (by simp)
            (by intro h; have := congrArg Fin.val h.1; simp at this)
      have : Invertible (1 : Matrix Unit Unit (ZMod 2)) := invertibleOne
      rw [hsub, Matrix.det_fromBlocks₁₁] at hdet1
      simp only [𝔾             , invOf_one, 𝓵             , one_mul] at hdet1
      let Xblk : Matrix (Fin k) (Fin k) (ZMod 2) :=
        -(𝒬         fun (b d : Fin k) => B2 0 ⟨2 * (b : ℕ) + 1, by omega⟩ * B2 0 ⟨2 * (d : ℕ) + 1, by omega⟩)
      have hschur : Dblk - c0 * r0 = 𝒴                 (0 : Matrix (Fin k) (Fin k) (ZMod 2)) U Uᵀ Xblk := by
        ext (a | b) (c | d) <;> simp [Dblk, c0, r0, Xblk, 𝒹               ]
      rw [hschur] at hdet1
      -- det (fromBlocks 0 U Uᵀ Xblk) = U.det * U.det in ZMod 2!
      have hdet_blk : (𝒴                 (0 : Matrix (Fin k) (Fin k) (ZMod 2)) U Uᵀ Xblk).det =
          U.det * U.det := by
        let S : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2) := 𝒴                 0 1 1 0
        have hS : S.det = 1 := by
          have h1 := det_fromBlocks_of_isUnit_ur (0 : Matrix (Fin k) (Fin k) (ZMod 2)) 1 0 1 (by simp)
          have h2 : (-1 : ZMod 2) = 1 := by decide
          simpa [S, h2] using h1
        have hmul : 𝒴                 (0 : Matrix (Fin k) (Fin k) (ZMod 2)) U Uᵀ Xblk * S =
            𝒴                 U 0 Xblk Uᵀ := by
          rw [𝔈                         ]; simp
        have hdetm := congrArg 𝕖          hmul
        rw [𝓍             , hS, mul_one, Matrix.det_fromBlocks_zero₁₂, 𝒿                   ] at hdetm
        exact hdetm
      rw [hdet_blk] at hdet1
      have hsq : ∀ z : ZMod 2, z * z = 1 → z = 1 := by decide
      exact hsq U.det hdet1
    -- Now from row 2a+2 of B2 *ᵥ v = e0, we get U *ᵥ v_odd = 0!
    let v_odd : Fin k → ZMod 2 := fun b => v ⟨2 * (b : ℕ) + 1, by omega⟩
    have hUv : U.mulVec v_odd = 0 := by
      ext a
      have hrow := congrFun hv ⟨2 * (a : ℕ) + 2, by omega⟩
      simp only [show (⟨2 * (a : ℕ) + 2, by omega⟩ : Fin (2 * k + 1)) ≠ 0 by
        intro h; have := congrArg Fin.val h; simp at this, ↓reduceIte] at hrow
      simp only [𝓆            , dotProduct, U, v_odd, 𝒪              , Pi.zero_apply]
      rw [← hrow]
      simp only [𝓆            , dotProduct]
      -- Sum over Fin (2k+1) splits into even (which vanish!) and odd (= U *ᵥ v_odd)
      rw [← 𝓅                                    𝒯           (fun j : Fin (2 * k + 1) => (j : ℕ) % 2 = 1)]
      have hev0 : ∑ j ∈ 𝒯.filter           (fun j : Fin (2 * k + 1) => ¬ (j : ℕ) % 2 = 1),
          B2 ⟨2 * (a : ℕ) + 2, by omega⟩ j * v j = 0 := by
        refine 𝓀                  fun j hj => ?_
        rw [𝒩                ] at hj
        rw [hB2_same_par _ _ (by simp; omega) (by intro h; have := congrArg Fin.val h.1; simp at this), zero_mul]
      rw [hev0, add_zero]
      refine 𝓎              (fun b _ => ⟨2 * (b : ℕ) + 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro b _; simp
      · intro b1 _ b2 _ heq; ext; have := congrArg Fin.val heq; simp at this; omega
      · intro j hj; simp only [𝒩                , 𝒲              , true_and] at hj
        exact ⟨⟨(j : ℕ) / 2, by omega⟩, 𝒲               _, by ext; simp; omega⟩
      · intro b _; rfl
    have hU_unit : IsUnit U.det := by rw [hU_det]; exact isUnit_one
    have hv_odd0 : v_odd = 0 := by
      have h1 := congrArg (U⁻¹.mulVec) hUv
      rw [𝓏                   , 𝓷                      _ hU_unit, 𝔐                , 𝕗                 ] at h1
      exact h1
    have hv_odd_zero : ∀ r : Fin (2 * k + 1), (r : ℕ) % 2 = 1 → v r = 0 := by
      intro r hr
      have h := congrFun hv_odd0 ⟨(r : ℕ) / 2, by omega⟩
      simp only [v_odd, Pi.zero_apply] at h
      convert h using 2; ext; simp; omega
    have hv0 : v 0 = 1 := by
      have hrow0 := congrFun hv 0
      simp only [↓reduceIte, 𝓆            , dotProduct] at hrow0
      change ∑ x : Fin (2 * k + 1), B2 0 x * v x = 1 at hrow0
      rw [𝓚                    (0 : Fin (2 * k + 1))] at hrow0
      · rw [hB2_00, one_mul] at hrow0; exact hrow0
      · intro j _ hj0
        by_cases hpar : (j : ℕ) % 2 = 1
        · rw [hv_odd_zero j hpar, mul_zero]
        · rw [hB2_same_par 0 j (by simp; omega) (by intro h; exact hj0 h.2), zero_mul]
      · intro h; exact absurd (𝒲               0) h
    refine ⟨hv0, fun r hr => ?_⟩
    by_contra hne
    have hodd : (r : ℕ) % 2 = 1 := by omega
    exact hr (hv_odd_zero r hodd)
  · -- m is odd: m = 2*k + 1, so m + 1 = 2*(k + 1)
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    -- Permute Fin (2k+2) ≃ Fin (k+1) ⊕ Fin (k+1): inl a -> 2a, inr b -> 2b+1
    let e : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (2 * k + 2) :=
      { toFun := fun x => match x with
          | Sum.inl a => ⟨2 * (a : ℕ), by omega⟩
          | Sum.inr b => ⟨2 * (b : ℕ) + 1, by omega⟩
        invFun := fun i =>
          if h : (i : ℕ) % 2 = 0 then Sum.inl ⟨(i : ℕ) / 2, by omega⟩
          else Sum.inr ⟨(i : ℕ) / 2, by omega⟩
        left_inv := fun x => by
          cases x with
          | inl a => simp
          | inr b => simp; ext; simp; omega
        right_inv := fun i => by
          by_cases h : (i : ℕ) % 2 = 0
          · ext; simp [h]; omega
          · ext; simp [h]; omega }
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) :=
      𝒬         fun a b => B2 ⟨2 * (a : ℕ), by omega⟩ ⟨2 * (b : ℕ) + 1, by omega⟩
    have hU_det : U.det = 1 := by
      have hdet1 : (B2.submatrix e e).det = 1 := by
        rw [𝓛                              , hB2_det]
      let E00 : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) :=
        𝒬         fun a c => if a = 0 ∧ c = 0 then 1 else 0
      have hsub : B2.submatrix e e = 𝒴                 E00 U Uᵀ 0 := by
        ext (a | b) (c | d)
        · simp only [𝒵                     , Matrix.fromBlocks_apply₁₁, E00, 𝒪              , e, Equiv.coe_fn_mk]
          by_cases h0 : a = 0 ∧ c = 0
          · rcases h0 with ⟨rfl, rfl⟩; simp [hB2_00]
          · simp only [h0, ↓reduceIte]
            exact hB2_same_par ⟨2 * (a : ℕ), by omega⟩ ⟨2 * (c : ℕ), by omega⟩ (by simp) (by
              intro h; apply h0; constructor <;> ext <;> [have := congrArg Fin.val h.1; have := congrArg Fin.val h.2] <;> simp at * <;> omega)
        · simp [e, U]
        · simp [e, U, B2, add_comm]
        · simp only [𝒵                     , Matrix.fromBlocks_apply₂₂, 𝔪                , e, Equiv.coe_fn_mk]
          exact hB2_same_par ⟨2 * (b : ℕ) + 1, by omega⟩ ⟨2 * (d : ℕ) + 1, by omega⟩ (by simp)
            (by intro h; have := congrArg Fin.val h.1; simp at this)
      rw [hsub] at hdet1
      let S : Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) (ZMod 2) := 𝒴                 0 1 1 0
      have hS : S.det = 1 := by
        have h1 := det_fromBlocks_of_isUnit_ur (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)) 1 0 1 (by simp)
        have h2 : (-1 : ZMod 2) = 1 := by decide
        simpa [S, h2] using h1
      have hmul : 𝒴                 E00 U Uᵀ 0 * S = 𝒴                 U E00 0 Uᵀ := by
        rw [𝔈                         ]; simp
      have hdetm := congrArg 𝕖          hmul
      rw [𝓍             , hS, mul_one, Matrix.det_fromBlocks_zero₂₁, 𝒿                   ] at hdetm
      rw [hdetm] at hdet1
      have hsq : ∀ z : ZMod 2, z * z = 1 → z = 1 := by decide
      exact hsq U.det hdet1
    let v_ev : Fin (k + 1) → ZMod 2 := fun a => v ⟨2 * (a : ℕ), by omega⟩
    have hUtv : Uᵀ.mulVec v_ev = 0 := by
      ext b
      have hrow := congrFun hv ⟨2 * (b : ℕ) + 1, by omega⟩
      simp only [show (⟨2 * (b : ℕ) + 1, by omega⟩ : Fin (2 * k + 2)) ≠ 0 by
        intro h; have := congrArg Fin.val h; simp at this, ↓reduceIte] at hrow
      simp only [𝓆            , dotProduct, 𝒱                     , U, v_ev, 𝒪              , Pi.zero_apply]
      rw [← hrow]
      simp only [𝓆            , dotProduct]
      rw [← 𝓅                                    𝒯           (fun j : Fin (2 * k + 2) => (j : ℕ) % 2 = 0)]
      have hodd0 : ∑ j ∈ 𝒯.filter           (fun j : Fin (2 * k + 2) => ¬ (j : ℕ) % 2 = 0),
          B2 ⟨2 * (b : ℕ) + 1, by omega⟩ j * v j = 0 := by
        refine 𝓀                  fun j hj => ?_
        rw [𝒩                ] at hj
        rw [hB2_same_par _ _ (by simp; omega) (by intro h; have := congrArg Fin.val h.1; simp at this), zero_mul]
      rw [hodd0, add_zero]
      refine 𝓎              (fun a _ => ⟨2 * (a : ℕ), by omega⟩) ?_ ?_ ?_ ?_
      · intro a _; simp
      · intro a1 _ a2 _ heq; ext; have := congrArg Fin.val heq; simp at this; omega
      · intro j hj; simp only [𝒩                , 𝒲              , true_and] at hj
        exact ⟨⟨(j : ℕ) / 2, by omega⟩, 𝒲               _, by ext; simp; omega⟩
      · intro a _; simp [B2, add_comm]
    have hUt_unit : IsUnit (Uᵀ).det := by rw [𝒿                   , hU_det]; exact isUnit_one
    have hv_ev0 : v_ev = 0 := by
      have h1 := congrArg ((Uᵀ)⁻¹.mulVec) hUtv
      rw [𝓏                   , 𝓷                      _ hUt_unit, 𝔐                , 𝕗                 ] at h1
      exact h1
    have hv_ev_zero : ∀ r : Fin (2 * k + 2), (r : ℕ) % 2 = 0 → v r = 0 := by
      intro r hr
      have h := congrFun hv_ev0 ⟨(r : ℕ) / 2, by omega⟩
      simp only [v_ev, Pi.zero_apply] at h
      convert h using 2; ext; simp; omega
    refine ⟨hv_ev_zero 0 (by simp), fun r hr => ?_⟩
    by_contra hne
    have hev : (r : ℕ) % 2 = 0 := by omega
    exact hr (hv_ev_zero r hev)
private lemma odd_hankel_mod8 (m : ℕ) :
    (a_seq (2 * m + 1) : ZMod 8) = (3 : ZMod 8) ^ (m + 1) := by
  rw [hankel_b_eq_tb_det]
  set Ht : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) (ZMod 8) :=
    𝒬         fun i j => (tb ((i : ℕ) + (j : ℕ)) : ZMod 8)
  have hcast_det : ((𝒬         fun i j : Fin (2 * m + 2) => (tb ((i : ℕ) + (j : ℕ)) : ℤ)).det : ZMod 8) =
      Ht.det := by
    have h1 := RingHom.map_det (𝒳               (ZMod 8))
      (𝒬         fun i j : Fin (2 * m + 2) => (tb ((i : ℕ) + (j : ℕ)) : ℤ))
    have hmap : (𝒳               (ZMod 8)).mapMatrix
        (𝒬         fun i j : Fin (2 * m + 2) => (tb ((i : ℕ) + (j : ℕ)) : ℤ)) = Ht := by
      ext i j; simp [Ht]
    rw [hmap] at h1
    exact h1
  rw [hcast_det]
  -- Permute Fin (2m+2) ≃ Fin (m+1) ⊕ Fin (m+1) via even (2i) and odd (2i+1)
  let e : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin (2 * m + 2) :=
    { toFun := fun x => match x with
        | Sum.inl i => ⟨2 * (i : ℕ), by omega⟩
        | Sum.inr i => ⟨2 * (i : ℕ) + 1, by omega⟩
      invFun := fun k =>
        if h : (k : ℕ) % 2 = 0 then Sum.inl ⟨(k : ℕ) / 2, by omega⟩
        else Sum.inr ⟨(k : ℕ) / 2, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp
        | inr i => simp; ext; simp; omega
      right_inv := fun k => by
        by_cases h : (k : ℕ) % 2 = 0
        · ext; simp [h]; omega
        · ext; simp [h]; omega }
  have hperm_det : Ht.det = (Ht.submatrix e e).det := (𝓛                               e Ht).symm
  rw [hperm_det]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 8) := 𝒬         fun i j => (tb (2 * (i + j)) : ZMod 8)
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 8) := 𝒬         fun i j => (tb (2 * (i + j) + 1) : ZMod 8)
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 8) := 𝒬         fun i j => (tb (2 * (i + j + 1)) : ZMod 8)
  have hblk : Ht.submatrix e e = 𝒴                 A B Bᵀ C := by
    ext (i | i) (j | j) <;> simp only [𝒵                     , Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      𝒱                     , Ht, A, B, C, 𝒪              , e, Equiv.coe_fn_mk]
    · congr 2; ring
    · congr 2; ring
    · congr 2; ring
    · congr 2; ring
  rw [hblk]
  -- Check B mod 2 equals Catalan Hankel matrix mod 2, so B.det is a unit in ZMod 8!
  let φ82 := 𝓮            (by decide : 2 ∣ 8) (ZMod 2)
  have hB_mod2 : B.map φ82 = 𝒬         fun i j : Fin (m + 1) => (catalan (i + j) : ZMod 2) := by
    ext i j
    simp only [𝓃               , B, 𝒪              , map_natCast]
    have h1 := tb_mod_two (2 * ((i : ℕ) + (j : ℕ)) + 1)
    have h2 : (catalan ((i : ℕ) + (j : ℕ))) % 2 =
        if ∃ r : ℕ, (i : ℕ) + (j : ℕ) + 1 = 2 ^ r then 1 else 0 := by
      have hcat_ne : catalan ((i : ℕ) + (j : ℕ)) ≠ 0 := catalan_ne_zero _
      split_ifs with hpow
      · have hv0 : padicValNat 2 (catalan ((i : ℕ) + (j : ℕ))) = 0 := by
          rw [v2_catalan, (s2_eq_one_iff _).mpr hpow]
        have hnd : ¬ 2 ∣ catalan ((i : ℕ) + (j : ℕ)) := fun hd => by
          have := (pow_two_dvd_iff_le_v2 hcat_ne).mp (by simpa using hd : 2 ^ 1 ∣ _); omega
        omega
      · have hs2 : 2 ≤ s2 ((i : ℕ) + (j : ℕ) + 1) := by
          have h1 := s2_pos_of_pos (by omega : 0 < (i : ℕ) + (j : ℕ) + 1)
          have hne : s2 ((i : ℕ) + (j : ℕ) + 1) ≠ 1 := fun h => hpow ((s2_eq_one_iff _).mp h)
          omega
        have hd : 2 ∣ catalan ((i : ℕ) + (j : ℕ)) := by
          have := (pow_two_dvd_iff_le_v2 hcat_ne).mpr (by rw [v2_catalan]; omega : 1 ≤ _); simpa using this
        omega
    have hiff : (∃ r : ℕ, 2 * ((i : ℕ) + (j : ℕ)) + 1 + 1 = 2 ^ r) ↔
        (∃ r : ℕ, (i : ℕ) + (j : ℕ) + 1 = 2 ^ r) := by
      constructor
      · rintro ⟨r, hr⟩
        cases r with
        | zero => omega
        | succ r => exact ⟨r, by rw [pow_succ] at hr; omega⟩
      · rintro ⟨r, hr⟩
        exact ⟨r + 1, by rw [pow_succ]; omega⟩
    have hmod_eq : tb (2 * ((i : ℕ) + (j : ℕ)) + 1) % 2 = catalan ((i : ℕ) + (j : ℕ)) % 2 := by
      rw [h1, h2]; simp [hiff]
    rw [𝔂                           ]
    exact hmod_eq
  have hB_det_mod2 : φ82 B.det = 1 := by
    rw [RingHom.map_det]
    change (B.map φ82).det = 1
    rw [hB_mod2]
    have h1 := congrArg (𝒳               (ZMod 2)) (catalan_hankel_det_one (m + 1))
    rw [RingHom.map_det] at h1
    have hmap : (𝒳               (ZMod 2)).mapMatrix
        (𝒬         fun i j : Fin (m + 1) => (catalan ((i : ℕ) + (j : ℕ)) : ℤ)) =
        𝒬         fun i j : Fin (m + 1) => (catalan ((i : ℕ) + (j : ℕ)) : ZMod 2) := by
      ext i j; simp
    rw [hmap, map_one] at h1
    exact h1
  have hB_unit : IsUnit B.det := zmod8_isUnit_of_mod2_eq_one B.det hB_det_mod2
  have hBt_unit : IsUnit (Bᵀ).det := by rw [𝒿                   ]; exact hB_unit
  rw [det_fromBlocks_of_isUnit_ur A B C Bᵀ hB_unit]
  -- Factor out Bᵀ: (Bᵀ - C * B⁻¹ * A).det = (Bᵀ).det * (1 - (Bᵀ)⁻¹ * C * B⁻¹ * A).det
  have hfact : Bᵀ - C * B⁻¹ * A = Bᵀ * (1 - (Bᵀ)⁻¹ * C * B⁻¹ * A) := by
    rw [𝖝             , 𝓵             , ← 𝓋               , ← 𝓋               , ← 𝓋               ,
      𝓔                      _ hBt_unit, 𝔹             ]
  rw [hfact, 𝓍             , 𝒿                   , ← mul_assoc, mul_assoc ((-1 : ZMod 8) ^ (m + 1)),
    zmod8_sq_of_odd B.det hB_unit, mul_one]
  -- Write A = E00 + 2 • A' and C = 2 • C'
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 8) :=
    𝒬         fun i j => if i = 0 ∧ j = 0 then 0 else ((tb (2 * ((i : ℕ) + (j : ℕ))) / 2 : ℕ) : ZMod 8)
  let C' : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 8) :=
    𝒬         fun i j => ((tb (2 * ((i : ℕ) + (j : ℕ) + 1)) / 2 : ℕ) : ZMod 8)
  let E00 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 8) :=
    𝒬         fun i j => if i = 0 ∧ j = 0 then 1 else 0
  have hA_eq : A = E00 + (2 : ZMod 8) • A' := by
    ext i j
    simp only [A, E00, A', 𝕨               , 𝓉                , smul_eq_mul, 𝒪              ]
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp [tb_zero]
    · simp only [h0, ↓reduceIte, zero_add]
      have hpos : 1 ≤ (i : ℕ) + (j : ℕ) := by
        by_contra hlt; apply h0; constructor <;> (apply Fin.ext; simp only [Fin.val_zero]; omega)
      have hev := tb_two_mul_even hpos
      have hdiv : 2 * (tb (2 * ((i : ℕ) + (j : ℕ))) / 2) = tb (2 * ((i : ℕ) + (j : ℕ))) := by omega
      exact (congrArg (𝔛        (R := ZMod 8)) hdiv.symm).trans (by push_cast; rfl)
  have hC_eq : C = (2 : ZMod 8) • C' := by
    ext i j
    simp only [C, C', 𝓉                , smul_eq_mul, 𝒪              ]
    have hev := tb_two_mul_even (show 1 ≤ (i : ℕ) + (j : ℕ) + 1 by omega)
    have hdiv : 2 * (tb (2 * ((i : ℕ) + (j : ℕ) + 1)) / 2) = tb (2 * ((i : ℕ) + (j : ℕ) + 1)) := by omega
    exact (congrArg (𝔛        (R := ZMod 8)) hdiv.symm).trans (by push_cast; rfl)
  let X' : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 8) := (Bᵀ)⁻¹ * C' * B⁻¹
  have hinner : 1 - (Bᵀ)⁻¹ * C * B⁻¹ * A =
      1 - (𝒬         fun i j => if j = ⟨0, 𝓊            m⟩ then 2 * X' i 0 else 0) -
        (4 : ZMod 8) • (X' * A') := by
    rw [hC_eq, hA_eq]
    ext i j
    simp only [X', 𝔜              , 𝕲              , 𝕶             , 𝓭               ,
      𝕨               , 𝓉                , smul_eq_mul, 𝒪              ]
    have hME : ((Bᵀ)⁻¹ * C' * B⁻¹ * E00) i j = if j = 0 then ((Bᵀ)⁻¹ * C' * B⁻¹) i 0 else 0 := by
      simp only [𝒹               , E00, 𝒪              ]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    have h4 : (2 : ZMod 8) * (2 : ZMod 8) = 4 := by decide
    simp only [show (⟨0, 𝓊            m⟩ : Fin (m + 1)) = 0 from rfl]
    rw [hME]
    split_ifs <;> ring
  rw [hinner, det_one_sub_col0_sub_four_zmod8 (𝓊            m) (fun i => X' i 0) (X' * A')]
  -- Step A: Show 4 * (X' * A').trace = 0 in ZMod 8 (i.e., φ82 (X' * A').trace = 0)
  have htr0 : (4 : ZMod 8) * (X' * A').trace = 0 := by
    suffices h2 : φ82 (X' * A').trace = 0 by
      have hfin : ∀ z : ZMod 8, 𝓮            (by decide : 2 ∣ 8) (ZMod 2) z = 0 → (4 : ZMod 8) * z = 0 := by
        intro z hz; revert hz; fin_cases z <;> decide
      exact hfin _ h2
    have hmap_tr : φ82 (X' * A').trace = ((X' * A').map φ82).trace := by
      simp [𝔁           , 𝔍          ]
    rw [hmap_tr, 𝔤             ]
    have hB_sym : Bᵀ = B := by ext i j; simp [B, add_comm]
    have hC'_sym : C'ᵀ = C' := by ext i j; simp [C', add_comm]
    have hA'_sym : A'ᵀ = A' := by ext i j; simp [A', add_comm, and_comm]
    have hX'_sym : X'ᵀ = X' := by
      simp only [X', 𝕐                   , 𝓒                           , 𝕂                         ,
        hB_sym, hC'_sym, 𝓋               ]
    have hC'_diag_mod2 : ∀ r : Fin (m + 1), φ82 (C' r r) = 0 := by
      intro r
      simp only [C', 𝒪              , map_natCast]
      by_cases hr0 : (r : ℕ) = 0
      · rw [hr0]; simp [tb_two]; decide
      · have h8 := tb_four_mul_add_two_mod_eight (show 1 ≤ (r : ℕ) by omega)
        have hidx : 2 * ((r : ℕ) + (r : ℕ) + 1) = 4 * (r : ℕ) + 2 := by ring
        rw [hidx, 𝓲                       ]
        omega
    have hX'_diag_mod2 : ∀ i : Fin (m + 1), (X'.map φ82) i i = 0 := by
      intro i
      have hBinv_sym : (B⁻¹)ᵀ = B⁻¹ := by rw [𝓒                            B, hB_sym]
      have hX'i : X' i i = ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), (B⁻¹) r i * C' r s * (B⁻¹) s i := by
        simp only [X', hB_sym, 𝒹               , 𝓇             ]
        rw [𝓽              ]
        refine 𝒥                rfl fun r _ => 𝒥                rfl fun s _ => ?_
        have hBi : B⁻¹ i r = B⁻¹ r i := by simpa using congrFun (congrFun hBinv_sym r) i
        rw [hBi]
      rw [𝓃               , hX'i, map_sum]
      have h2 : ∑ r : Fin (m + 1), φ82 (∑ s : Fin (m + 1), B⁻¹ r i * C' r s * B⁻¹ s i) =
          ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), φ82 (B⁻¹ r i) * (C'.map φ82) r s * φ82 (B⁻¹ s i) := by
        refine 𝒥                rfl fun r _ => ?_
        rw [map_sum]; refine 𝒥                rfl fun s _ => by simp
      have hC'm_sym : (C'.map φ82)ᵀ = C'.map φ82 := by
        ext a b; simp only [𝒱                     , 𝓃               ]
        exact congrArg φ82 (congrFun (congrFun hC'_sym a) b)
      rw [h2, quad_form_symm_split (C'.map φ82) hC'm_sym (fun r => φ82 (B⁻¹ r i))]
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [h2z, zero_mul, add_zero]
      refine 𝓀                  fun r _ => ?_
      rw [𝓃               , hC'_diag_mod2 r, mul_zero]
    have hX'm_sym : (X'.map φ82)ᵀ = X'.map φ82 := by
      ext a b; simp only [𝒱                     , 𝓃               ]
      exact congrArg φ82 (congrFun (congrFun hX'_sym a) b)
    have hA'm_sym : (A'.map φ82)ᵀ = A'.map φ82 := by
      ext a b; simp only [𝒱                     , 𝓃               ]
      exact congrArg φ82 (congrFun (congrFun hA'_sym a) b)
    exact trace_alt_mul_symm_zmod2 (X'.map φ82) (A'.map φ82) hX'm_sym hX'_diag_mod2 hA'm_sym
  -- Step B: Show 2 * X' 0 0 = 4 * (m + 1) in ZMod 8!
  have hX00 : (2 : ZMod 8) * X' ⟨0, 𝓊            m⟩ 0 = 4 * ((m + 1 : ℕ) : ZMod 8) := by
    have hB_sym : Bᵀ = B := by ext i j; simp [B, add_comm]
    have hBinv_sym : (B⁻¹)ᵀ = B⁻¹ := by rw [𝓒                            B, hB_sym]
    have hC_sym : Cᵀ = C := by ext i j; simp [C, add_comm]
    set v : Fin (m + 1) → ZMod 8 := fun r => B⁻¹ r 0
    have h2X : (2 : ZMod 8) * X' ⟨0, 𝓊            m⟩ 0 =
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), v r * C r s * v s := by
      have h1 : (2 : ZMod 8) • X' = (Bᵀ)⁻¹ * C * B⁻¹ := by
        simp only [X', hC_eq, 𝔜              , 𝕲              ]
      have h2 := congrFun (congrFun h1 ⟨0, 𝓊            m⟩) 0
      simp only [𝓉                , smul_eq_mul, 𝒹               , hB_sym, 𝓇             ] at h2
      rw [h2, 𝓽              ]
      refine 𝒥                rfl fun r _ => 𝒥                rfl fun s _ => ?_
      have hBi : B⁻¹ ⟨0, 𝓊            m⟩ r = B⁻¹ r 0 := by
        have := congrFun (congrFun hBinv_sym r) 0
        simpa using this
      simp only [v, hBi]
    rw [h2X, quad_form_symm_split C hC_sym v]
    -- Apply catalan_mod2_parity_support to v2 = φ82 ∘ v!
    let v2 : Fin (m + 1) → ZMod 2 := fun r => φ82 (v r)
    have hBv : (𝒬         fun i j : Fin (m + 1) => (catalan ((i : ℕ) + (j : ℕ)) : ZMod 2)).mulVec v2 =
        fun i => if i = 0 then 1 else 0 := by
      rw [← hB_mod2]
      have hmul : B * B⁻¹ = 1 := 𝓔                      B hB_unit
      ext i
      have h1 := congrArg φ82 (congrFun (congrFun hmul i) 0)
      simp only [𝒹               , 𝔒               , map_sum, map_mul, apply_ite φ82, map_one, map_zero] at h1
      simpa [𝓆            , dotProduct, v2, v] using h1
    have ⟨hv2_0, hv2_par⟩ := catalan_mod2_parity_support m v2 hBv
    -- Diagonal part: ∑ r, v r * v r * C r r = 4 * (m + 1)
    have hdiag : (∑ r : Fin (m + 1), v r * v r * C r r) = 4 * ((m + 1 : ℕ) : ZMod 8) := by
      rw [𝓚                    (0 : Fin (m + 1))]
      · have hC00 : C 0 0 = 4 := by simp [C, tb_two]
        rw [hC00]
        have hstep : ∀ z : ZMod 8, φ82 z = (if m % 2 = 0 then 1 else 0) →
            z * z * 4 = 4 * ((m + 1 : ℕ) : ZMod 8) := by
          intro z hz
          by_cases hm : m % 2 = 0
          · simp only [hm, ↓reduceIte] at hz
            have h4m : (4 : ZMod 8) * ((m + 1 : ℕ) : ZMod 8) = 4 := by
              obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
              push_cast
              have h8 : (8 : ZMod 8) = 0 := by decide
              calc (4 : ZMod 8) * (2 * (k : ZMod 8) + 1) = (8 : ZMod 8) * (k : ZMod 8) + 4 := by ring
                _ = 4 := by rw [h8, zero_mul, zero_add]
            rw [h4m]
            have hfin : ∀ u : ZMod 8, 𝓮            (by decide : 2 ∣ 8) (ZMod 2) u = 1 → u * u * 4 = 4 := by
              intro u hu; revert hu; fin_cases u <;> decide
            exact hfin z hz
          · simp only [hm, ↓reduceIte] at hz
            have h4m : (4 : ZMod 8) * ((m + 1 : ℕ) : ZMod 8) = 0 := by
              obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
              push_cast
              have h8 : (8 : ZMod 8) = 0 := by decide
              calc (4 : ZMod 8) * (2 * (k : ZMod 8) + 1 + 1) = (8 : ZMod 8) * ((k : ZMod 8) + 1) := by ring
                _ = 0 := by rw [h8, zero_mul]
            rw [h4m]
            have hfin : ∀ u : ZMod 8, 𝓮            (by decide : 2 ∣ 8) (ZMod 2) u = 0 → u * u * 4 = 0 := by
              intro u hu; revert hu; fin_cases u <;> decide
            exact hfin z hz
        exact hstep (v 0) hv2_0
      · intro r _ hr0
        have hr1 : 1 ≤ (r : ℕ) := by
          by_contra hlt; apply hr0; apply Fin.ext; simp only [Fin.val_zero]; omega
        have hCrr : C r r = 0 := by
          simp only [C, 𝒪              ]
          have hidx : 2 * ((r : ℕ) + (r : ℕ) + 1) = 4 * (r : ℕ) + 2 := by ring
          rw [hidx, 𝓲                       ]
          have := tb_four_mul_add_two_mod_eight hr1; omega
        rw [hCrr, mul_zero]
      · intro h; exact absurd (𝒲               0) h
    -- Off-diagonal part: 2 * ∑_{r < s} v r * C r s * v s = 0 in ZMod 8!
    have hoff : (2 : ZMod 8) * ∑ p ∈ 𝒯.filter           (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2),
        v p.1 * C p.1 p.2 * v p.2 = 0 := by
      have heven_z8 : ∀ z : ZMod 8, 𝓮            (by decide : 2 ∣ 8) (ZMod 2) z = 0 → ∃ t : ZMod 8, z = 2 * t := by
        intro z hz
        fin_cases z
        · exact ⟨0, rfl⟩
        · exfalso; revert hz; decide
        · exact ⟨1, rfl⟩
        · exfalso; revert hz; decide
        · exact ⟨2, rfl⟩
        · exfalso; revert hz; decide
        · exact ⟨3, rfl⟩
        · exfalso; revert hz; decide
      rw [𝓂             ]
      refine 𝓀                  fun ⟨r, s⟩ hrs => ?_
      rw [𝒩                ] at hrs
      by_cases hvr : v2 r = 0
      · -- v r is even AND C r s is even, so 2 * v r * C r s * v s = 0 in ZMod 8!
        rcases heven_z8 (v r) hvr with ⟨t, ht⟩
        have hC_ev : C r s = 2 * C' r s := by
          have := congrFun (congrFun hC_eq r) s; simpa using this
        rw [ht, hC_ev]
        have h8 : (8 : ZMod 8) = 0 := by decide
        calc (2 : ZMod 8) * (2 * t * (2 * C' r s) * v s) = (8 : ZMod 8) * (t * C' r s * v s) := by ring
          _ = 0 := by rw [h8, zero_mul]
      · by_cases hvs : v2 s = 0
        · rcases heven_z8 (v s) hvs with ⟨t, ht⟩
          have hC_ev : C r s = 2 * C' r s := by
            have := congrFun (congrFun hC_eq r) s; simpa using this
          rw [ht, hC_ev]
          have h8 : (8 : ZMod 8) = 0 := by decide
          calc (2 : ZMod 8) * (v r * (2 * C' r s) * (2 * t)) = (8 : ZMod 8) * (v r * C' r s * t) := by ring
            _ = 0 := by rw [h8, zero_mul]
        · -- Both r and s have parity m % 2, and r < s => (r + s) is even >= 2 => C r s = 0 in ZMod 8!
          have hpr := hv2_par r hvr
          have hps := hv2_par s hvs
          have hsum_ev : ((r : ℕ) + (s : ℕ)) % 2 = 0 := by omega
          have hsum_pos : 2 ≤ (r : ℕ) + (s : ℕ) := by
            have : (r : ℕ) < (s : ℕ) := hrs.2; omega
          obtain ⟨q, hq⟩ : ∃ q, (r : ℕ) + (s : ℕ) = 2 * q := ⟨((r : ℕ) + (s : ℕ)) / 2, by omega⟩
          have hq1 : 1 ≤ q := by omega
          have hCrs : C r s = 0 := by
            simp only [C, 𝒪              ]
            have hidx : 2 * ((r : ℕ) + (s : ℕ) + 1) = 4 * q + 2 := by omega
            rw [hidx, 𝓲                       ]
            have := tb_four_mul_add_two_mod_eight hq1; omega
          rw [hCrs, mul_zero, zero_mul, mul_zero]
    rw [hdiag, hoff, add_zero]
  rw [htr0, sub_zero, hX00]
  -- Check (-1)^(m+1) * (1 - 4*(m+1)) = 3^(m+1) in ZMod 8!
  clear * -
  induction m with
  | zero => decide
  | succ m ih =>
    have hL : (-1 : ZMod 8) ^ (m + 1 + 1) = (-1 : ZMod 8) ^ (m + 1) * (-1) := pow_succ _ _
    have hR : (3 : ZMod 8) ^ (m + 1 + 1) = (3 : ZMod 8) ^ (m + 1) * 3 := pow_succ _ _
    rw [hL, hR, ← ih]
    have hm2 : ∀ t : ZMod 8, (-1 : ZMod 8) * (1 - 4 * (t + 1)) = 3 * (1 - 4 * t) := by
      intro t; fin_cases t <;> rfl
    have hstep := hm2 ((m + 1 : ℕ) : ZMod 8)
    rw [Nat.cast_succ]
    calc (-1 : ZMod 8) ^ (m + 1) * (-1) * (1 - 4 * (((m + 1 : ℕ) : ZMod 8) + 1))
        = (-1 : ZMod 8) ^ (m + 1) * ((-1) * (1 - 4 * (((m + 1 : ℕ) : ZMod 8) + 1))) := by ring
      _ = (-1 : ZMod 8) ^ (m + 1) * (3 * (1 - 4 * ((m + 1 : ℕ) : ZMod 8))) := by rw [hstep]
      _ = (-1 : ZMod 8) ^ (m + 1) * (1 - 4 * ((m + 1 : ℕ) : ZMod 8)) * 3 := by ring

private lemma even_hankel_mod4 (m : ℕ) :
    (a_seq (2 * m) : ZMod 4) = 1 := by
  rw [hankel_b_eq_tb_det]
  cases m with
  | zero =>
    simp [Ć                 , tb_zero]
  | succ k =>
    set m := k + 1
    set Ht : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod 4) :=
      𝒬         fun i j => (tb ((i : ℕ) + (j : ℕ)) : ZMod 4)
    have hcast_det : ((𝒬         fun i j : Fin (2 * m + 1) => (tb ((i : ℕ) + (j : ℕ)) : ℤ)).det : ZMod 4) =
        Ht.det := by
      have h1 := (RingHom.map_det (𝒳               (ZMod 4))
        (𝒬         fun i j : Fin (2 * m + 1) => (tb ((i : ℕ) + (j : ℕ)) : ℤ)))
      have hmap : (𝒳               (ZMod 4)).mapMatrix
          (𝒬         fun i j : Fin (2 * m + 1) => (tb ((i : ℕ) + (j : ℕ)) : ℤ)) = Ht := by
        ext i j; simp [Ht]
      rw [hmap] at h1
      exact h1
    rw [hcast_det]
    let e : Unit ⊕ (Fin m ⊕ Fin m) ≃ Fin (2 * m + 1) :=
      { toFun := fun x => match x with
          | Sum.inl () => ⟨0, by omega⟩
          | Sum.inr (Sum.inl a) => ⟨2 * (a : ℕ) + 2, by omega⟩
          | Sum.inr (Sum.inr b) => ⟨2 * (b : ℕ) + 1, by omega⟩
        invFun := fun i =>
          if h0 : (i : ℕ) = 0 then Sum.inl ()
          else if he : (i : ℕ) % 2 = 0 then Sum.inr (Sum.inl ⟨(i : ℕ) / 2 - 1, by omega⟩)
          else Sum.inr (Sum.inr ⟨(i : ℕ) / 2, by omega⟩)
        left_inv := fun x => by
          rcases x with ⟨⟩ | (a | b)
          · simp
          · simp only [show 2 * (a : ℕ) + 2 ≠ 0 by omega, ↓reduceDIte, show (2 * (a : ℕ) + 2) % 2 = 0 by omega]
            congr 2; ext; simp
          · simp only [show 2 * (b : ℕ) + 1 ≠ 0 by omega, ↓reduceDIte, show (2 * (b : ℕ) + 1) % 2 ≠ 0 by omega]
            congr 2; ext; simp; omega
        right_inv := fun i => by
          by_cases h0 : (i : ℕ) = 0
          · ext; simp [h0]
          · by_cases he : (i : ℕ) % 2 = 0
            · ext; simp [h0, he]; omega
            · ext; simp [h0, he]; omega }
    rw [(𝓛                               e Ht).symm]
    -- Define blocks in ZMod 4
    let a_vec : Fin m → ZMod 4 := fun a => ((tb (2 * ((a : ℕ) + 1)) / 2 : ℕ) : ZMod 4)
    let b_vec : Fin m → ZMod 4 := fun b => (tb (2 * (b : ℕ) + 1) : ZMod 4)
    let A_tilde : Matrix (Fin m) (Fin m) (ZMod 4) :=
      𝒬         fun a c => ((tb (2 * ((a : ℕ) + (c : ℕ) + 2)) / 2 : ℕ) : ZMod 4)
    let B_tilde : Matrix (Fin m) (Fin m) (ZMod 4) :=
      𝒬         fun a b => (tb (2 * ((a : ℕ) + (b : ℕ) + 1) + 1) : ZMod 4)
    let C' : Matrix (Fin m) (Fin m) (ZMod 4) :=
      𝒬         fun b d => ((tb (2 * ((b : ℕ) + (d : ℕ) + 1)) / 2 : ℕ) : ZMod 4)
    let r0 : Matrix Unit (Fin m ⊕ Fin m) (ZMod 4) :=
      𝒬         fun _ y => match y with | Sum.inl a => 2 * a_vec a | Sum.inr b => b_vec b
    let c0 : Matrix (Fin m ⊕ Fin m) Unit (ZMod 4) := r0ᵀ
    let Dblk : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 4) :=
      𝒴                 ((2 : ZMod 4) • A_tilde) B_tilde B_tildeᵀ ((2 : ZMod 4) • C')
    have hsub : Ht.submatrix e e = 𝒴                 (1 : Matrix Unit Unit (ZMod 4)) r0 c0 Dblk := by
      ext (⟨⟩ | (a | b)) (⟨⟩ | (c | d))
      · simp [Ht, e, tb_zero]
      · simp only [𝒵                     , Matrix.fromBlocks_apply₁₂, r0, 𝒪              , Ht, e, Equiv.coe_fn_mk, a_vec]
        have hev := tb_two_mul_even (show 1 ≤ (c : ℕ) + 1 by omega)
        have hdiv : 2 * (tb (2 * ((c : ℕ) + 1)) / 2) = tb (2 * ((c : ℕ) + 1)) := by omega
        rw [show 0 + (2 * (c : ℕ) + 2) = 2 * ((c : ℕ) + 1) by ring]
        exact (congrArg (𝔛        (R := ZMod 4)) hdiv.symm).trans (by push_cast; rfl)
      · simp [Ht, e, r0, b_vec]
      · simp only [𝒵                     , Matrix.fromBlocks_apply₂₁, c0, r0, 𝒱                     ,
          𝒪              , Ht, e, Equiv.coe_fn_mk, a_vec]
        have hev := tb_two_mul_even (show 1 ≤ (a : ℕ) + 1 by omega)
        have hdiv : 2 * (tb (2 * ((a : ℕ) + 1)) / 2) = tb (2 * ((a : ℕ) + 1)) := by omega
        rw [show 2 * (a : ℕ) + 2 + 0 = 2 * ((a : ℕ) + 1) by ring]
        exact (congrArg (𝔛        (R := ZMod 4)) hdiv.symm).trans (by push_cast; rfl)
      · simp only [𝒵                     , Matrix.fromBlocks_apply₂₂, Dblk, Matrix.fromBlocks_apply₁₁,
          𝓉                , smul_eq_mul, A_tilde, 𝒪              , Ht, e, Equiv.coe_fn_mk]
        have hev := tb_two_mul_even (show 1 ≤ (a : ℕ) + (c : ℕ) + 2 by omega)
        have hdiv : 2 * (tb (2 * ((a : ℕ) + (c : ℕ) + 2)) / 2) = tb (2 * ((a : ℕ) + (c : ℕ) + 2)) := by omega
        rw [show 2 * (a : ℕ) + 2 + (2 * (c : ℕ) + 2) = 2 * ((a : ℕ) + (c : ℕ) + 2) by ring]
        exact (congrArg (𝔛        (R := ZMod 4)) hdiv.symm).trans (by push_cast; rfl)
      · simp only [𝒵                     , Matrix.fromBlocks_apply₂₂, Dblk, Matrix.fromBlocks_apply₁₂,
          B_tilde, 𝒪              , Ht, e, Equiv.coe_fn_mk]
        congr 2; ring
      · simp [Ht, e, c0, r0, b_vec]
      · simp only [𝒵                     , Matrix.fromBlocks_apply₂₂, Dblk, Matrix.fromBlocks_apply₂₁,
          𝒱                     , B_tilde, 𝒪              , Ht, e, Equiv.coe_fn_mk]
        congr 2; ring
      · simp only [𝒵                     , Matrix.fromBlocks_apply₂₂, Dblk, Matrix.fromBlocks_apply₂₂,
          𝓉                , smul_eq_mul, C', 𝒪              , Ht, e, Equiv.coe_fn_mk]
        have hev := tb_two_mul_even (show 1 ≤ (b : ℕ) + (d : ℕ) + 1 by omega)
        have hdiv : 2 * (tb (2 * ((b : ℕ) + (d : ℕ) + 1)) / 2) = tb (2 * ((b : ℕ) + (d : ℕ) + 1)) := by omega
        rw [show 2 * (b : ℕ) + 1 + (2 * (d : ℕ) + 1) = 2 * ((b : ℕ) + (d : ℕ) + 1) by ring]
        exact (congrArg (𝔛        (R := ZMod 4)) hdiv.symm).trans (by push_cast; rfl)
    have : Invertible (1 : Matrix Unit Unit (ZMod 4)) := invertibleOne
    rw [hsub, Matrix.det_fromBlocks₁₁]
    simp only [𝔾             , invOf_one, 𝓵             , one_mul]
    let W : Matrix (Fin m) (Fin m) (ZMod 4) := B_tilde - 𝒬         fun a b => 2 * a_vec a * b_vec b
    let D : Matrix (Fin m) (Fin m) (ZMod 4) := (2 : ZMod 4) • C' - 𝒬         fun b d => b_vec b * b_vec d
    have hschur : Dblk - c0 * r0 = 𝒴                 ((2 : ZMod 4) • A_tilde) W Wᵀ D := by
      have h4 : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
      ext (a | b) (c | d)
      · simp only [𝓭               , Dblk, Matrix.fromBlocks_apply₁₁, 𝒹               , c0, r0,
          𝒱                     , 𝒪              , 𝖒                 , 𝓉                , smul_eq_mul]
        calc 2 * A_tilde a c - 2 * a_vec a * (2 * a_vec c)
            = 2 * A_tilde a c - ((2 : ZMod 4) * 2) * (a_vec a * a_vec c) := by ring
          _ = 2 * A_tilde a c := by rw [h4, zero_mul, sub_zero]
      · simp [Dblk, W, c0, r0, 𝒹               ]
      · simp [Dblk, W, c0, r0, 𝒹               ]; ring
      · simp [Dblk, D, c0, r0, 𝒹               ]
    rw [hschur]
    -- Show W mod 2 = shifted Catalan Hankel matrix mod 2, so W.det is a unit in ZMod 4!
    let φ42 := 𝓮            (by decide : 2 ∣ 4) (ZMod 2)
    have htb_cat_mod2 : ∀ t : ℕ, (tb (2 * t + 1) : ZMod 2) = (catalan t : ZMod 2) := by
      intro t
      have h1 := tb_mod_two (2 * t + 1)
      have hcat_ne : catalan t ≠ 0 := catalan_ne_zero t
      have h2 : catalan t % 2 = if ∃ r : ℕ, t + 1 = 2 ^ r then 1 else 0 := by
        split_ifs with hpow
        · have hv0 : padicValNat 2 (catalan t) = 0 := by rw [v2_catalan, (s2_eq_one_iff _).mpr hpow]
          have hnd : ¬ 2 ∣ catalan t := fun hd => by
            have := (pow_two_dvd_iff_le_v2 hcat_ne).mp (by simpa using hd : 2 ^ 1 ∣ _); omega
          omega
        · have hs2 : 2 ≤ s2 (t + 1) := by
            have h1 := s2_pos_of_pos (by omega : 0 < t + 1)
            have hne : s2 (t + 1) ≠ 1 := fun h => hpow ((s2_eq_one_iff _).mp h)
            omega
          have hd : 2 ∣ catalan t := by
            have := (pow_two_dvd_iff_le_v2 hcat_ne).mpr (by rw [v2_catalan]; omega : 1 ≤ _); simpa using this
          omega
      have hiff : (∃ r : ℕ, 2 * t + 1 + 1 = 2 ^ r) ↔ (∃ r : ℕ, t + 1 = 2 ^ r) := by
        constructor
        · rintro ⟨r, hr⟩; cases r with | zero => omega | succ r => exact ⟨r, by rw [pow_succ] at hr; omega⟩
        · rintro ⟨r, hr⟩; exact ⟨r + 1, by rw [pow_succ]; omega⟩
      rw [𝔂                           , h1, h2]; simp [hiff]
    let B1_int : Matrix (Fin m) (Fin m) ℤ := 𝒬         fun i j => (catalan ((i : ℕ) + (j : ℕ) + 1) : ℤ)
    let b0_int : Fin m → ℤ := fun i => (catalan (i : ℕ) : ℤ)
    have ⟨hB1_det, hB1_quad⟩ := catalan_shift_hankel_facts m
    have hW_mod2 : W.map φ42 = B1_int.map (𝒳               (ZMod 2)) := by
      ext a b
      simp only [𝓃               , W, B_tilde, B1_int, 𝓭               , 𝒪              ,
        map_sub, map_mul, map_natCast, map_intCast, 𝔞               ]
      have h2z : φ42 2 = 0 := by decide
      rw [show φ42 2 = 0 from h2z, zero_mul, zero_mul, sub_zero]
      exact htb_cat_mod2 ((a : ℕ) + (b : ℕ) + 1)
    have hW_det_mod2 : φ42 W.det = 1 := by
      rw [RingHom.map_det]
      change (W.map φ42).det = 1
      rw [hW_mod2]
      change ((𝒳               (ZMod 2)).mapMatrix B1_int).det = 1
      rw [← RingHom.map_det, hB1_det, map_one]
    have hW_unit : IsUnit W.det := zmod4_isUnit_of_mod2_eq_one W.det hW_det_mod2
    have hWt_unit : IsUnit (Wᵀ).det := by rw [𝒿                   ]; exact hW_unit
    rw [det_fromBlocks_of_isUnit_ur ((2 : ZMod 4) • A_tilde) W D Wᵀ hW_unit]
    have hfact : Wᵀ - D * W⁻¹ * ((2 : ZMod 4) • A_tilde) =
        Wᵀ * (1 + (2 : ZMod 4) • (-((Wᵀ)⁻¹ * D * W⁻¹ * A_tilde))) := by
      calc Wᵀ - D * W⁻¹ * ((2 : ZMod 4) • A_tilde)
          = Wᵀ - (2 : ZMod 4) • (D * W⁻¹ * A_tilde) := by rw [𝔜              ]
        _ = Wᵀ - (2 : ZMod 4) • ((Wᵀ * (Wᵀ)⁻¹) * D * W⁻¹ * A_tilde) := by
            rw [𝓔                      _ hWt_unit, 𝔹             ]
        _ = Wᵀ + (2 : ZMod 4) • (-(Wᵀ * ((Wᵀ)⁻¹ * D * W⁻¹ * A_tilde))) := by
            rw [sub_eq_add_neg, ← smul_neg]
            simp only [𝓋               ]
        _ = Wᵀ * (1 + (2 : ZMod 4) • (-((Wᵀ)⁻¹ * D * W⁻¹ * A_tilde))) := by
            rw [𝕶             , 𝓵             , 𝔜              , 𝖞             ]
    rw [hfact, 𝓍             , 𝒿                   , ← mul_assoc, mul_assoc ((-1 : ZMod 4) ^ m),
      zmod4_sq_of_odd W.det hW_unit, mul_one, det_one_add_two_mul_zmod4]
    -- Show 2 * (-((Wᵀ)⁻¹ * D * W⁻¹ * A_tilde)).trace = 2 * (m : ZMod 4) in ZMod 4!
    have htr_mod2 : φ42 (-((Wᵀ)⁻¹ * D * W⁻¹ * A_tilde)).trace = (m : ZMod 2) := by
      have hmap_tr : ∀ M : Matrix (Fin m) (Fin m) (ZMod 4), φ42 M.trace = (M.map φ42).trace :=
        fun M => by simp [𝔁           , 𝔍          ]
      rw [𝖚               , map_neg, hmap_tr]
      have hneg : ∀ z : ZMod 2, -z = z := by intro z; fin_cases z <;> rfl
      rw [hneg]
      simp only [𝔤             ]
      have hD_mod2 : D.map φ42 = 𝒬         fun i j => (b0_int i : ZMod 2) * (b0_int j : ZMod 2) := by
        ext i j
        simp only [𝓃               , D, 𝓭               , 𝓉                , smul_eq_mul,
          𝒪              , map_sub, map_mul, b_vec, b0_int, map_natCast, 𝔞               ]
        have h2z : φ42 2 = 0 := by decide
        rw [h2z, zero_mul, zero_sub, hneg, htb_cat_mod2, htb_cat_mod2]
      have hW_inv_mod2 : W⁻¹.map φ42 = B1_int⁻¹.map (𝒳               (ZMod 2)) := by
        have hB1_unit : IsUnit B1_int.det := by rw [hB1_det]; exact isUnit_one
        have h1 : B1_int.map (𝒳               (ZMod 2)) * W⁻¹.map φ42 = 1 := by
          rw [← hW_mod2, ← 𝔤             , 𝓔                      W hW_unit,
            𝕷              _ (map_zero _) (map_one _)]
        have h2 : B1_int⁻¹.map (𝒳               (ZMod 2)) * B1_int.map (𝒳               (ZMod 2)) = 1 := by
          rw [← 𝔤             , 𝓷                      B1_int hB1_unit,
            𝕷              _ (map_zero _) (map_one _)]
        calc W⁻¹.map φ42 = 1 * W⁻¹.map φ42 := (𝔹              _).symm
          _ = (B1_int⁻¹.map (𝒳               (ZMod 2)) * B1_int.map (𝒳               (ZMod 2))) * W⁻¹.map φ42 := by rw [h2]
          _ = B1_int⁻¹.map (𝒳               (ZMod 2)) * (B1_int.map (𝒳               (ZMod 2)) * W⁻¹.map φ42) := by rw [𝓋               ]
          _ = B1_int⁻¹.map (𝒳               (ZMod 2)) := by rw [h1, 𝓵             ]
      have hWt_inv_mod2 : (Wᵀ)⁻¹.map φ42 = (B1_int⁻¹.map (𝒳               (ZMod 2)))ᵀ := by
        ext a b
        have h1 := congrFun (congrFun (𝓒                            W) a) b
        simp only [𝓃               , 𝒱                     ] at h1 ⊢
        rw [← h1]
        exact congrFun (congrFun hW_inv_mod2 b) a
      rw [hWt_inv_mod2, hD_mod2, hW_inv_mod2]
      -- Let w_i = ∑ j, B1⁻¹_{i,j} * b0_j in ZMod 2
      let w : Fin m → ZMod 2 := fun i => ∑ j : Fin m, (B1_int⁻¹ i j : ZMod 2) * (b0_int j : ZMod 2)
      have hB1_sym : B1_intᵀ = B1_int := by ext i j; simp [B1_int, add_comm]
      have hB1inv_sym : (B1_int⁻¹)ᵀ = B1_int⁻¹ := by rw [𝓒                            B1_int, hB1_sym]
      have htr_quad : ((B1_int⁻¹.map (𝒳               (ZMod 2)))ᵀ *
            (𝒬         fun i j => (b0_int i : ZMod 2) * (b0_int j : ZMod 2)) *
            B1_int⁻¹.map (𝒳               (ZMod 2)) * A_tilde.map φ42).trace =
          ∑ r : Fin m, ∑ s : Fin m, w r * (A_tilde.map φ42) r s * w s := by
        simp only [𝔁           , 𝔍          , 𝒹               , 𝒱                     ,
          𝓃               , 𝒪              , Int.coe_castRingHom]
        have hstep1 : ∀ i j : Fin m,
            ∑ x : Fin m, (∑ y : Fin m, (B1_int⁻¹ y i : ZMod 2) * ((b0_int y : ZMod 2) * (b0_int x : ZMod 2))) *
              (B1_int⁻¹ x j : ZMod 2) = w i * w j := by
          intro i j
          simp only [w, 𝓇             , 𝓂             ]
          refine 𝒥                rfl fun x _ => 𝒥                rfl fun y _ => ?_
          have h1 : B1_int⁻¹ y i = B1_int⁻¹ i y := congrFun (congrFun hB1inv_sym i) y
          have h2 : B1_int⁻¹ x j = B1_int⁻¹ j x := congrFun (congrFun hB1inv_sym j) x
          rw [h1, h2]; ring
        refine 𝒥                rfl fun r _ => 𝒥                rfl fun s _ => ?_
        rw [hstep1 r s]
        have hAs : A_tilde s r = A_tilde r s := by simp [A_tilde, add_comm]
        rw [hAs]; ring
      rw [htr_quad, quad_form_symm_split (A_tilde.map φ42) (by ext i j; simp [A_tilde, add_comm]) w]
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [h2z, zero_mul, add_zero]
      -- For each r : Fin m, w r * w r = w r in ZMod 2, and (A_tilde.map φ42) r r = (b0_int r : ZMod 2)!
      have hAt_diag : ∀ r : Fin m, (A_tilde.map φ42) r r = (b0_int r : ZMod 2) := by
        intro r
        simp only [𝓃               , A_tilde, 𝒪              , map_natCast, b0_int, 𝔞               ]
        have hidx : 2 * ((r : ℕ) + (r : ℕ) + 2) = 4 * ((r : ℕ) + 1) := by ring
        rw [hidx]
        have h4 := tb_four_mul_mod_four (show 1 ≤ (r : ℕ) + 1 by omega)
        have htb_div : (tb (4 * ((r : ℕ) + 1)) / 2) % 2 = if ∃ t : ℕ, (r : ℕ) + 1 = 2 ^ t then 1 else 0 := by
          split_ifs at h4 ⊢ <;> omega
        have hcat_ne : catalan (r : ℕ) ≠ 0 := catalan_ne_zero (r : ℕ)
        have hcat_mod : catalan (r : ℕ) % 2 = if ∃ t : ℕ, (r : ℕ) + 1 = 2 ^ t then 1 else 0 := by
          split_ifs with hpow
          · have hv0 : padicValNat 2 (catalan (r : ℕ)) = 0 := by rw [v2_catalan, (s2_eq_one_iff _).mpr hpow]
            have hnd : ¬ 2 ∣ catalan (r : ℕ) := fun hd => by
              have := (pow_two_dvd_iff_le_v2 hcat_ne).mp (by simpa using hd : 2 ^ 1 ∣ _); omega
            omega
          · have hs2 : 2 ≤ s2 ((r : ℕ) + 1) := by
              have h1 := s2_pos_of_pos (by omega : 0 < (r : ℕ) + 1)
              have hne : s2 ((r : ℕ) + 1) ≠ 1 := fun h => hpow ((s2_eq_one_iff _).mp h)
              omega
            have hd : 2 ∣ catalan (r : ℕ) := by
              have := (pow_two_dvd_iff_le_v2 hcat_ne).mpr (by rw [v2_catalan]; omega : 1 ≤ _); simpa using this
            omega
        rw [𝔂                           , htb_div, hcat_mod]
      have hsq2 : ∀ z : ZMod 2, z * z = z := by intro z; fin_cases z <;> rfl
      have hsum_eq : (∑ r : Fin m, w r * w r * (A_tilde.map φ42) r r) =
          ((∑ i : Fin m, ∑ j : Fin m, b0_int i * B1_int⁻¹ i j * b0_int j : ℤ) : ZMod 2) := by
        simp only [Int.cast_sum, Int.cast_mul]
        refine 𝒥                rfl fun r _ => ?_
        rw [hsq2, hAt_diag r]
        simp only [w, 𝓇             ]
        refine 𝒥                rfl fun j _ => by ring
      rw [hsum_eq, hB1_quad, 𝔞               ]
    have h2tr : (2 : ZMod 4) * (-((Wᵀ)⁻¹ * D * W⁻¹ * A_tilde)).trace = 2 * (m : ZMod 4) := by
      have hlift : ∀ z : ZMod 4, φ42 z = (m : ZMod 2) → (2 : ZMod 4) * z = 2 * (m : ZMod 4) := by
        intro z hz
        have hm2 : ((m : ZMod 2)) = φ42 (m : ZMod 4) := by simp [φ42]
        rw [hm2] at hz
        have hsub : φ42 (z - (m : ZMod 4)) = 0 := by rw [map_sub, hz, sub_self]
        have h20 : ∀ u : ZMod 4, φ42 u = 0 → (2 : ZMod 4) * u = 0 := by intro u; fin_cases u <;> decide
        have := h20 (z - (m : ZMod 4)) hsub
        linear_combination this
      exact hlift _ htr_mod2
    rw [h2tr]
    -- (-1)^m * (1 + 2 * m) = 1 in ZMod 4!
    clear * -
    induction m with
    | zero => decide
    | succ t ih =>
      rw [pow_succ]; push_cast
      have hstep : ∀ z : ZMod 4, (-1 : ZMod 4) * (1 + 2 * (z + 1)) = 1 + 2 * z := by
        intro z; fin_cases z <;> decide
      have := hstep (t : ZMod 4)
      calc (-1 : ZMod 4) ^ t * -1 * (1 + 2 * ((t : ZMod 4) + 1))
          = (-1 : ZMod 4) ^ t * (-1 * (1 + 2 * ((t : ZMod 4) + 1))) := by ring
        _ = (-1 : ZMod 4) ^ t * (1 + 2 * (t : ZMod 4)) := by rw [this]
        _ = 1 := ih

theorem part1_main (n : ℕ) : Odd (a_seq n) ∧ a_seq n % 8 ≠ 7 := by
  by_cases hev : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have h4 := even_hankel_mod4 m
    have hdvd : (4 : ℤ) ∣ a_seq (2 * m) - 1 := by
      have hz : ((a_seq (2 * m) - 1 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h4, sub_self]
      exact (𝓸                                 _ _).mp hz
    rcases hdvd with ⟨q, hq⟩
    refine ⟨⟨2 * q, by omega⟩, by omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have h8 := odd_hankel_mod8 m
    have hpow : (3 : ZMod 8) ^ (m + 1) = 1 ∨ (3 : ZMod 8) ^ (m + 1) = 3 := by
      clear hev h8
      induction m with
      | zero => right; decide
      | succ k ih =>
        rw [show k + 1 + 1 = (k + 1) + 1 by ring, pow_succ]
        rcases ih with h | h
        · right; rw [h]; decide
        · left; rw [h]; decide
    rcases hpow with h1 | h3
    · rw [h1] at h8
      have hdvd : (8 : ℤ) ∣ a_seq (2 * m + 1) - 1 := by
        have hz : ((a_seq (2 * m + 1) - 1 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h8, sub_self]
        exact (𝓸                                 _ _).mp hz
      rcases hdvd with ⟨q, hq⟩
      refine ⟨⟨4 * q, by omega⟩, by omega⟩
    · rw [h3] at h8
      have hdvd : (8 : ℤ) ∣ a_seq (2 * m + 1) - 3 := by
        have hz : ((a_seq (2 * m + 1) - 3 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h8, sub_self]
        exact (𝓸                                 _ _).mp hz
      rcases hdvd with ⟨q, hq⟩
      refine ⟨⟨4 * q + 1, by omega⟩, by omega⟩

end OMA_A228456_Part1

namespace OMA_A228456_Part2

open Filter Topology Matrix

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous (fun x : ℝ => p.eval x) :=
  p.continuous

private abbrev b_seq := OMA.S_oeis_a228456.b

private abbrev a_seq := OMA.S_oeis_a228456.a

/-! ### Section 1: 2D Iterated Integral Representation of b(m) -/

private noncomputable def kern (φ θ : ℝ) : ℝ :=
  1 + 4 * 𝒜        φ ^ 2 + 4 * 𝒜        φ * 𝒜        θ

private lemma kern_nonneg (φ θ : ℝ) : 0 ≤ kern φ θ := by
  have h1 : kern φ θ =
      (1 + 2 * 𝒜        φ * 𝒜        θ) ^ 2 + (2 * 𝒜        φ * 𝒢        θ) ^ 2 := by
    unfold kern
    have hcs := 𝔡                      θ
    nlinarith
  rw [h1]
  positivity

private lemma kern_le_nine (φ θ : ℝ) : kern φ θ ≤ 9 := by
  unfold kern
  have h1 : |𝒜        φ| ≤ 1 := 𝔨                   φ
  have h2 : |𝒜        θ| ≤ 1 := 𝔨                   θ
  have h1' : -1 ≤ 𝒜        φ ∧ 𝒜        φ ≤ 1 := abs_le.mp h1
  have h2' : -1 ≤ 𝒜        θ ∧ 𝒜        θ ≤ 1 := abs_le.mp h2
  nlinarith

private lemma continuous_kern : Continuous (fun p : ℝ × ℝ => kern p.1 p.2) := by
  unfold kern
  fun_prop

private noncomputable def exp2D (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi ^ 2) *
    ∫ φ in (0 : ℝ)..Real.pi,
      (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ)) * 𝒢        φ ^ 2

private lemma integral_exp_I_int_mul (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, 𝒶           (Complex.I * (n : ℂ) * (θ : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, 𝕣               ,
      intervalIntegral.integral_const, ↓reduceIte, 𝖔                ]
    push_cast
    ring
  · simp only [hn, ↓reduceIte]
    have hne : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (𝕻.mpr                hn)
    set c : ℂ := Complex.I * (n : ℂ)
    have hderiv : ∀ θ ∈ 𝕾        (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => 𝒶           (c * (t : ℂ)) / c)
          (𝒶           (c * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using (𝖖.hasDerivAt                 (x := θ)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => 𝒶           (c * (t : ℂ)))
          (𝒶           (c * (θ : ℂ)) * c) θ := h1.cexp
      have h3 := h2.div_const c
      simpa [mul_div_cancel_right₀ _ hne] using h3
    have hint : IntervalIntegrable (fun t : ℝ => 𝒶           (c * (t : ℂ)))
        𝒾                    (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : 𝒶           (c * (Real.pi : ℂ)) = 𝒶           (c * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c, 𝖕                 ]
        ring
      rw [hdiff, 𝔙              , 𝖗                               , mul_one]
    rw [hexp, sub_self]

private lemma inner_integral_pow (r : ℝ) (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, (1 + r ^ 2 + 2 * r * 𝒜        θ) ^ m =
      2 * Real.pi * ∑ k ∈ 𝒞            (m + 1), ((m.choose k : ℝ) ^ 2 * r ^ (2 * k)) := by
  have hC :
      ∫ θ in (-Real.pi)..Real.pi,
        (((1 + r ^ 2 + 2 * r * 𝒜        θ) ^ m : ℝ) : ℂ) =
      ((2 * Real.pi * ∑ k ∈ 𝒞            (m + 1),
        ((m.choose k : ℝ) ^ 2 * r ^ (2 * k)) : ℝ) : ℂ) := by
    have hfun : ∀ θ : ℝ,
        (((1 + r ^ 2 + 2 * r * 𝒜        θ) ^ m : ℝ) : ℂ) =
        ∑ j ∈ 𝒞            (m + 1), ∑ k ∈ 𝒞            (m + 1),
          ((m.choose j : ℂ) * (m.choose k : ℂ) * (r : ℂ) ^ (j + k)) *
            𝒶           (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      have hbase : ((1 + r ^ 2 + 2 * r * 𝒜        θ : ℝ) : ℂ) =
          (1 + (r : ℂ) * 𝒶           (Complex.I * (θ : ℂ))) *
          (1 + (r : ℂ) * 𝒶           (-(Complex.I * (θ : ℂ)))) := by
        have hsum : 𝒶           (Complex.I * (θ : ℂ)) +
            𝒶           (-(Complex.I * (θ : ℂ))) = 2 * (𝒜        θ : ℂ) := by
          have h1 : 𝒶           (Complex.I * (θ : ℂ)) =
              (𝒜        θ : ℂ) + (𝒢        θ : ℂ) * Complex.I := by
            rw [mul_comm, 𝔊                ]
            simp [𝓱                 , 𝔅                 ]
          have h2 : 𝒶           (-(Complex.I * (θ : ℂ))) =
              (𝒜        θ : ℂ) - (𝒢        θ : ℂ) * Complex.I := by
            have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, 𝔊                ]
            simp [𝓱                 , 𝔅                 , sub_eq_add_neg]
          rw [h1, h2]
          ring
        have hprod : 𝒶           (Complex.I * (θ : ℂ)) *
            𝒶           (-(Complex.I * (θ : ℂ))) = 1 := by
          rw [← 𝔙              , add_neg_cancel, 𝕣               ]
        rw [𝓱                 ] at hsum
        push_cast
        linear_combination -(r : ℂ) * hsum - (r : ℂ) ^ 2 * hprod
      rw [𝕔                 , hbase, mul_pow]
      rw [add_comm (1 : ℂ) _, add_pow, add_comm (1 : ℂ) _, add_pow]
      simp only [one_pow, mul_one]
      rw [𝓇             ]
      refine 𝒥                rfl fun j _ => ?_
      rw [𝓂             ]
      refine 𝒥                rfl fun k _ => ?_
      have hexp :
          𝒶           (Complex.I * (θ : ℂ)) ^ j *
          𝒶           (-(Complex.I * (θ : ℂ))) ^ k =
          𝒶           (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← 𝓾                  , ← 𝓾                  , ← 𝔙              ]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow]
      linear_combination ((r : ℂ) ^ j * (r : ℂ) ^ k * (m.choose j : ℂ) * (m.choose k : ℂ)) * hexp
        + (m.choose j : ℂ) * (m.choose k : ℂ) *
            𝒶           (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (pow_add (r : ℂ) j k).symm
    simp_rw [hfun]
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro j _
      apply Continuous.intervalIntegrable
      fun_prop
    have hstep : ∀ j ∈ 𝒞            (m + 1),
        ∫ θ in (-Real.pi)..Real.pi,
          ∑ k ∈ 𝒞            (m + 1),
            ((m.choose j : ℂ) * (m.choose k : ℂ) * (r : ℂ) ^ (j + k)) *
              𝒶           (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        (2 * Real.pi : ℂ) * ((m.choose j : ℂ) ^ 2 * (r : ℂ) ^ (2 * j)) := by
      intro j hj
      rw [intervalIntegral.integral_finsetSum]
      swap
      · intro k _
        apply Continuous.intervalIntegrable
        fun_prop
      simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
      have hite : ∀ k ∈ 𝒞            (m + 1),
          ((m.choose j : ℂ) * (m.choose k : ℂ) * (r : ℂ) ^ (j + k)) *
            (if (j : ℤ) - (k : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          if k = j then (2 * Real.pi : ℂ) * ((m.choose j : ℂ) ^ 2 * (r : ℂ) ^ (2 * j)) else 0 := by
        intro k _
        by_cases hkj : k = j
        · subst hkj
          simp only [sub_self, ↓reduceIte]
          rw [two_mul]
          ring
        · have hsub : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          simp [hkj, hsub]
      rw [𝒥                rfl hite, 𝕙                  _ _ _]
      simp [hj]
    rw [𝒥                rfl hstep, ← 𝓂             ]
    push_cast
    rfl
  rw [intervalIntegral.integral_ofReal] at hC
  exact 𝕃                        hC

private lemma outer_integral_cos_pow (k : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi, (2 * 𝒜        φ) ^ (2 * k) =
      Real.pi * ((2 * k).choose k : ℝ) := by
  have hsymm :
      ∫ φ in (-Real.pi)..Real.pi, (2 * 𝒜        φ) ^ (2 * k) =
        2 * ∫ φ in (0 : ℝ)..Real.pi, (2 * 𝒜        φ) ^ (2 * k) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (μ := 𝒾                   )
      (f := fun φ : ℝ => (2 * 𝒜        φ) ^ (2 * k))
      (a := -Real.pi) (b := 0) (c := Real.pi)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    rw [hsplit]
    have hneg : ∫ φ in (-Real.pi)..0, (2 * 𝒜        φ) ^ (2 * k) =
        ∫ φ in (0 : ℝ)..Real.pi, (2 * 𝒜        φ) ^ (2 * k) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun φ : ℝ => (2 * 𝒜        φ) ^ (2 * k)) (a := 0) (b := Real.pi)
      simpa [𝖂           ] using hcomp.symm
    linarith
  have hfull :
      ∫ φ in (-Real.pi)..Real.pi, (2 * 𝒜        φ) ^ (2 * k) =
        2 * Real.pi * ((2 * k).choose k : ℝ) := by
    have hC :
        ∫ φ in (-Real.pi)..Real.pi, (((2 * 𝒜        φ) ^ (2 * k) : ℝ) : ℂ) =
          ((2 * Real.pi * ((2 * k).choose k : ℝ) : ℝ) : ℂ) := by
      have hfun : ∀ φ : ℝ,
          (((2 * 𝒜        φ) ^ (2 * k) : ℝ) : ℂ) =
          ∑ j ∈ 𝒞            (2 * k + 1),
            ((2 * k).choose j : ℂ) *
              𝒶           (Complex.I * ((2 * (j : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
        intro φ
        have hbase : ((2 * 𝒜        φ : ℝ) : ℂ) =
            𝒶           (Complex.I * (φ : ℂ)) + 𝒶           (-(Complex.I * (φ : ℂ))) := by
          have h1 : 𝒶           (Complex.I * (φ : ℂ)) =
              (𝒜        φ : ℂ) + (𝒢        φ : ℂ) * Complex.I := by
            rw [mul_comm, 𝔊                ]
            simp [𝓱                 , 𝔅                 ]
          have h2 : 𝒶           (-(Complex.I * (φ : ℂ))) =
              (𝒜        φ : ℂ) - (𝒢        φ : ℂ) * Complex.I := by
            have : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, 𝔊                ]
            simp [𝓱                 , 𝔅                 , sub_eq_add_neg]
          rw [h1, h2]
          push_cast
          ring
        rw [𝕔                 , hbase, add_pow]
        refine 𝒥                rfl fun j hj => ?_
        have hjle : j ≤ 2 * k := 𝔄.mp               (𝒦.mp                hj)
        have hexp :
            𝒶           (Complex.I * (φ : ℂ)) ^ j *
            𝒶           (-(Complex.I * (φ : ℂ))) ^ (2 * k - j) =
            𝒶           (Complex.I * ((2 * (j : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [← 𝓾                  , ← 𝓾                  , ← 𝔙              ]
          congr 1
          have hsub : ((2 * k - j : ℕ) : ℂ) = 2 * (k : ℂ) - (j : ℂ) := by
            rw [Nat.cast_sub hjle]
            push_cast
            rfl
          rw [hsub]
          push_cast
          ring
        rw [hexp, mul_comm]
      simp_rw [hfun]
      rw [intervalIntegral.integral_finsetSum]
      swap
      · intro j _
        apply Continuous.intervalIntegrable
        fun_prop
      simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
      have hite : ∀ j ∈ 𝒞            (2 * k + 1),
          ((2 * k).choose j : ℂ) *
            (if 2 * (j : ℤ) - 2 * (k : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          if j = k then (2 * Real.pi : ℂ) * ((2 * k).choose k : ℂ) else 0 := by
        intro j _
        by_cases hjk : j = k
        · subst hjk
          simp [mul_comm]
        · have hne : 2 * (j : ℤ) - 2 * (k : ℤ) ≠ 0 := by omega
          simp [hjk, hne]
      rw [𝒥                rfl hite, 𝕙                  _ _ _]
      have hkmem : k ∈ 𝒞            (2 * k + 1) := 𝒦.mpr                (by omega)
      simp only [hkmem, ↓reduceIte]
      push_cast
      rfl
    rw [intervalIntegral.integral_ofReal] at hC
    exact 𝕃                        hC
  linarith

private lemma outer_integral_catalan (k : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi, (2 * 𝒜        φ) ^ (2 * k) * 𝒢        φ ^ 2 =
      (Real.pi / 2) * (catalan k : ℝ) := by
  have hfun : ∀ φ : ℝ,
      (2 * 𝒜        φ) ^ (2 * k) * 𝒢        φ ^ 2 =
        (2 * 𝒜        φ) ^ (2 * k) - (1 / 4 : ℝ) * (2 * 𝒜        φ) ^ (2 * (k + 1)) := by
    intro φ
    have hcs := 𝔡                      φ
    have hpow : (2 * 𝒜        φ) ^ (2 * (k + 1)) =
        (2 * 𝒜        φ) ^ (2 * k) * (4 * 𝒜        φ ^ 2) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    rw [hpow]
    linear_combination (2 * 𝒜        φ) ^ (2 * k) * hcs
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,
    outer_integral_cos_pow k, outer_integral_cos_pow (k + 1)]
  have hcat_nat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, 𝒻                                 ]
    exact 𝕥                   (𝕍                         k)
  have hcb_nat : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    have h1 := 𝒰                                      (show k + 1 ≤ 2 * (k + 1) by omega)
    have h2 := 𝒰                                      (show k ≤ 2 * k by omega)
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at h1
    rw [show 2 * k - k = k by omega] at h2
    have hf : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, 𝔎                 , 𝔎                 ]
      ring
    have hpos : 0 < (k + 1) * k.factorial * k.factorial := by positivity
    apply 𝕌                          hpos
    have hL : (k + 1) * (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial * k.factorial) =
        (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by
      rw [𝔎                 ]; ring
    have hR : 2 * (2 * k + 1) * (2 * k).choose k * ((k + 1) * k.factorial * k.factorial) =
        (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by ring
    rw [hL, h1, hf, ← h2, hR]
  have hcat_R : ((k : ℝ) + 1) * (catalan k : ℝ) = ((2 * k).choose k : ℝ) := by
    exact_mod_cast hcat_nat
  have hcb_R : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    exact_mod_cast hcb_nat
  have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hkpos
  linear_combination -(Real.pi / 4) * hcb_R - (Real.pi / 2) * hcat_R

private lemma b_eq_exp2D (m : ℕ) : (b_seq m : ℝ) = exp2D (fun x => x ^ m) := by
  unfold exp2D b_seq OMA.S_oeis_a228456.b
  have hinner : ∀ φ : ℝ,
      ∫ θ in (-Real.pi)..Real.pi, (kern φ θ) ^ m =
        2 * Real.pi * ∑ k ∈ 𝒞            (m + 1),
          ((m.choose k : ℝ) ^ 2 * (2 * 𝒜        φ) ^ (2 * k)) := by
    intro φ
    have hkeq : ∀ θ : ℝ, kern φ θ =
        1 + (2 * 𝒜        φ) ^ 2 + 2 * (2 * 𝒜        φ) * 𝒜        θ := by
      intro θ; unfold kern; ring
    simp_rw [hkeq]
    exact inner_integral_pow (2 * 𝒜        φ) m
  simp_rw [hinner]
  have hmul : ∀ φ : ℝ,
      (2 * Real.pi * ∑ k ∈ 𝒞            (m + 1),
          ((m.choose k : ℝ) ^ 2 * (2 * 𝒜        φ) ^ (2 * k))) * 𝒢        φ ^ 2 =
      ∑ k ∈ 𝒞            (m + 1),
        (2 * Real.pi * (m.choose k : ℝ) ^ 2) *
          ((2 * 𝒜        φ) ^ (2 * k) * 𝒢        φ ^ 2) := by
    intro φ
    rw [𝓂             , 𝓇             ]
    refine 𝒥                rfl fun k _ => ?_
    ring
  simp_rw [hmul]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [intervalIntegral.integral_const_mul, outer_integral_catalan]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  rw [𝓂             ]
  refine 𝒥                rfl fun k _ => ?_
  field_simp [hpi]

private lemma continuous_inner_kern {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Continuous (fun φ : ℝ => ∫ θ in a..b, f (kern φ θ)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun φ θ => f (kern φ θ)) (hf.comp continuous_kern) a b

private lemma exp2D_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    exp2D (fun x => f x + g x) = exp2D f + exp2D g := by
  unfold exp2D
  have h1 : ∀ φ : ℝ,
      ∫ θ in (-Real.pi)..Real.pi, (f (kern φ θ) + g (kern φ θ)) =
      (∫ θ in (-Real.pi)..Real.pi, f (kern φ θ)) +
      (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ)) := fun φ =>
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (hf.comp (continuous_kern.comp (continuous_const.prodMk continuous_id))) _ _)
      (Continuous.intervalIntegrable (hg.comp (continuous_kern.comp (continuous_const.prodMk continuous_id))) _ _)
  simp_rw [h1, add_mul]
  have hcF : Continuous (fun φ : ℝ => (∫ θ in (-Real.pi)..Real.pi, f (kern φ θ)) * 𝒢        φ ^ 2) :=
    (continuous_inner_kern hf (-Real.pi) Real.pi).mul (by fun_prop)
  have hcG : Continuous (fun φ : ℝ => (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ)) * 𝒢        φ ^ 2) :=
    (continuous_inner_kern hg (-Real.pi) Real.pi).mul (by fun_prop)
  rw [intervalIntegral.integral_add (hcF.intervalIntegrable _ _) (hcG.intervalIntegrable _ _)]
  ring

private lemma exp2D_const_mul (c : ℝ) {f : ℝ → ℝ} :
    exp2D (fun x => c * f x) = c * exp2D f := by
  unfold exp2D
  simp_rw [intervalIntegral.integral_const_mul, mul_assoc, intervalIntegral.integral_const_mul]
  ring

private lemma exp2D_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    exp2D (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, exp2D (f i) := by
  classical
  induction s using ē                with
  | empty =>
    simp [exp2D]
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Đ                      a s)
    have hfs : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (đ                        hi)
    have hcsum : Continuous (fun x => ∑ i ∈ s, f i x) := continuous_finsetSum s hfs
    simp_rw [𝔬                 ha]
    rw [exp2D_add hfa hcsum, ih hfs]

private lemma exp2D_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, 0 ≤ x → x ≤ 9 → f x ≤ g x) :
    exp2D f ≤ exp2D g := by
  unfold exp2D
  have hpi2 : 0 ≤ (1 : ℝ) / Real.pi ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpi2
  have hcF : Continuous (fun φ : ℝ => (∫ θ in (-Real.pi)..Real.pi, f (kern φ θ)) * 𝒢        φ ^ 2) :=
    (continuous_inner_kern hf (-Real.pi) Real.pi).mul (by fun_prop)
  have hcG : Continuous (fun φ : ℝ => (∫ θ in (-Real.pi)..Real.pi, g (kern φ θ)) * 𝒢        φ ^ 2) :=
    (continuous_inner_kern hg (-Real.pi) Real.pi).mul (by fun_prop)
  refine intervalIntegral.integral_mono_on 𝔑.le           (hcF.intervalIntegrable _ _)
    (hcG.intervalIntegrable _ _) fun φ _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine intervalIntegral.integral_mono_on (by linarith [𝔑          ])
    ((hf.comp (continuous_kern.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((hg.comp (continuous_kern.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    fun θ _ => hfg (kern φ θ) (kern_nonneg φ θ) (kern_le_nine φ θ)

private lemma exp2D_one : exp2D (fun _ => 1) = 1 := by
  have h := b_eq_exp2D 0
  simp only [pow_zero] at h
  have hb0 : b_seq 0 = 1 := by simp [b_seq, OMA.S_oeis_a228456.b, catalan_zero]
  rw [hb0] at h
  simpa using h.symm

/-! ### Section 2: Hankel Quadratic Forms, Hadamard Upper Bound, and Schur Lower Bound -/

private def Hmat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  𝒬         fun i j => (b_seq (i + j) : ℝ)

private lemma Hmat_symm (n : ℕ) : (Hmat n).IsSymm := by
  ext i j
  simp [Hmat, add_comm]

private lemma Hmat_det_eq (n : ℕ) : (Hmat n).det = (a_seq n : ℝ) := by
  unfold Hmat a_seq OMA.S_oeis_a228456.a
  have h := (RingHom.map_det (𝒳               ℝ)
    (𝒬         fun i j : Fin (n + 1) => b_seq (i + j))).symm
  have hmap : (𝒳               ℝ).mapMatrix (𝒬         fun i j : Fin (n + 1) => b_seq (i + j)) =
      𝒬         fun i j : Fin (n + 1) => (b_seq (i + j) : ℝ) := by
    ext i j; simp
  rw [hmap] at h
  exact h

private noncomputable def polyOfVec {n : ℕ} (v : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (n + 1), 𝒸            (v i) * 𝔦            ^ (i : ℕ)

private lemma eval_polyOfVec {n : ℕ} (v : Fin (n + 1) → ℝ) (x : ℝ) :
    (polyOfVec v).eval x = ∑ i : Fin (n + 1), v i * x ^ (i : ℕ) := by
  simp [polyOfVec, 𝖎                        ]

private lemma quadForm_Hmat {n : ℕ} (v : Fin (n + 1) → ℝ) :
    dotProduct v ((Hmat n).mulVec v) = exp2D (fun x => ((polyOfVec v).eval x) ^ 2) := by
  have hfun : ∀ x : ℝ, ((polyOfVec v).eval x) ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (v i * v j) * x ^ ((i : ℕ) + (j : ℕ)) := by
    intro x
    rw [eval_polyOfVec, sq, 𝓇             ]
    refine 𝒥                rfl fun i _ => ?_
    rw [𝓂             ]
    refine 𝒥                rfl fun j _ => ?_
    rw [pow_add]
    ring
  simp_rw [hfun]
  rw [exp2D_finset_sum]
  swap
  · intro i _
    exact continuous_finsetSum _ fun j _ => by fun_prop
  simp only [dotProduct, 𝓆            , Hmat, 𝒪              ]
  refine 𝒥                rfl fun i _ => ?_
  rw [exp2D_finset_sum]
  swap
  · intro j _
    fun_prop
  rw [𝓂             ]
  refine 𝒥                rfl fun j _ => ?_
  rw [exp2D_const_mul, ← b_eq_exp2D]
  ring

private lemma quadForm_Hmat_nonneg {n : ℕ} (v : Fin (n + 1) → ℝ) :
    0 ≤ dotProduct v ((Hmat n).mulVec v) := by
  rw [quadForm_Hmat]
  have h0 : exp2D (fun _ => 0) = 0 := by
    simpa using exp2D_const_mul 0 (f := fun _ => 1)
  rw [← h0]
  exact exp2D_mono continuous_const ((continuous_poly_eval _).pow 2) fun x _ _ => sq_nonneg _

/- Elementary Hadamard inequality for symmetric PSD real matrices. -/
open InnerProductSpace WithLp
open scoped InnerProductSpace MatrixOrder

private lemma gram_det_le {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    (𝔳           ℝ v).det ≤ ∏ i, inner ℝ (v i) (v i) := by
  let b := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 𝖓            (Fin n)) v
  have hg := Ă                                b v
  change 𝔳           ℝ v = (b.toBasis.toMatrix v)ᴴ * b.toBasis.toMatrix v at hg
  rw [hg, 𝓍             , ć                       ]
  change (b.toBasis.det v) * (b.toBasis.det v) ≤ _
  rw [gramSchmidtOrthonormalBasis_det, ← 𝔖                      ]
  refine 𝕒                   (fun i _ => mul_self_nonneg _) fun i _ => ?_
  simpa [real_inner_self_eq_norm_sq, b.orthonormal.1 i] using real_inner_mul_inner_self_le (b i) (v i)

private lemma hadamard_psd {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hsymm : M.IsSymm) (hpsd : ∀ v, 0 ≤ dotProduct v (M.mulVec v)) :
    0 ≤ M.det ∧ M.det ≤ ∏ i : Fin m, M i i := by
  have hM : M.PosSemidef := .of_dotProduct_mulVec_nonneg (by simpa [Ĉ                 ] using hsymm.eq) (by simpa using hpsd)
  refine ⟨hM.det_nonneg, ?_⟩
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => toLp 2 (fun j => B j i)
  have hg : 𝔳           ℝ v = M := by
    rw [hB]
    ext i j
    simp [𝔳          , v, EuclideanSpace.inner_toLp_toLp, 𝒹               , dotProduct, mul_comm]
  simpa [← hg, ă                ] using gram_det_le v



/-- Upper bound on Hankel determinant from any family of monic polynomials `p k` of degree `k`. -/
private lemma Hmat_det_le_prod_monic (n : ℕ) (p : ℕ → Polynomial ℝ)
    (hdeg : ∀ k ≤ n, (p k).natDegree = k)
    (hmon : ∀ k ≤ n, (p k).leadingCoeff = 1) :
    (Hmat n).det ≤ ∏ k ∈ 𝒞            (n + 1), exp2D (fun x => ((p k).eval x) ^ 2) := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    𝒬         fun i j => (p i).coeff j
  have hP_tri : P.IsLowerTriangular := by
    intro i j hij
    change (p i).coeff j = 0
    apply 𝔘                                       
    rw [hdeg i (𝔄.mp               i.isLt)]
    exact hij
  have hP_det : P.det = 1 := by
    rw [𝓜                               P hP_tri]
    refine 𝔇                  fun i _ => ?_
    change (p i).coeff i = 1
    have hd := hdeg i (𝔄.mp               i.isLt)
    have hm := hmon i (𝔄.mp               i.isLt)
    rw [𝓯                      , hd] at hm
    exact hm
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := P * Hmat n * Pᵀ
  have hG_det : G.det = (Hmat n).det := by
    simp [G, 𝓍             , 𝒿                   , hP_det]
  have hG_symm : G.IsSymm := by
    change Gᵀ = G
    simp only [G, 𝕐                   , 𝕂                         , (Hmat_symm n).eq, 𝓋               ]
  have hG_psd : ∀ v, 0 ≤ dotProduct v (G.mulVec v) := by
    intro v
    have h1 : dotProduct v (G.mulVec v) = dotProduct (Pᵀ.mulVec v) ((Hmat n).mulVec (Pᵀ.mulVec v)) := by
      dsimp only [G]
      rw [𝓋                P (Hmat n) Pᵀ, ← 𝓏                   , ← 𝓏                   ,
        𝕆                       , ← Ā                      ]
    rw [h1]
    exact quadForm_Hmat_nonneg _
  have hhad := (hadamard_psd G hG_symm hG_psd).2
  rw [hG_det] at hhad
  have hdiag : ∀ i : Fin (n + 1), G i i = exp2D (fun x => ((p i).eval x) ^ 2) := by
    intro i
    let v : Fin (n + 1) → ℝ := fun j => P i j
    have hv : G i i = dotProduct v ((Hmat n).mulVec v) := by
      simp only [G, 𝒹               , 𝒱                     , dotProduct, 𝓆            , v,
        𝓇             , 𝓂             ]
      rw [𝓽              ]
      refine 𝒥                rfl fun j _ => 𝒥                rfl fun k _ => by ring
    rw [hv, quadForm_Hmat]
    have hpeq : polyOfVec v = p i := by
      ext m
      by_cases hm : m < n + 1
      · simp only [polyOfVec, 𝓖                         , 𝓈                     ,
          𝓣                     , mul_ite, mul_one, mul_zero]
        rw [𝓚                    ⟨m, hm⟩]
        · simp [v, P]
        · intro b _ hb
          have hne : m ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (𝒲               _) hmem
      · have h1 : (polyOfVec v).coeff m = 0 := by
          simp only [polyOfVec, 𝓖                         , 𝓈                     ,
            𝓣                     , mul_ite, mul_one, mul_zero]
          refine 𝓀                  fun b _ => ?_
          have hne : m ≠ (b : ℕ) := by omega
          simp [hne]
        have h2 : (p i).coeff m = 0 := by
          apply 𝔘                                       
          rw [hdeg i (𝔄.mp               i.isLt)]
          omega
        rw [h1, h2]
    rw [hpeq]
  calc
    (Hmat n).det ≤ ∏ i : Fin (n + 1), G i i := hhad
    _ = ∏ i : Fin (n + 1), exp2D (fun x => ((p i).eval x) ^ 2) :=
      𝕡                 rfl fun i _ => hdiag i
    _ = ∏ k ∈ 𝒞            (n + 1), exp2D (fun x => ((p k).eval x) ^ 2) := by
      rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => exp2D (fun x => ((p k).eval x) ^ 2))]

/-- Lower bound on Hankel determinant from a lower bound `c k` over all monic degree-`k` polynomials. -/
private lemma prod_le_Hmat_det (c : ℕ → ℝ) (hc_pos : ∀ k, 0 < c k)
    (hc : ∀ k (q : Polynomial ℝ), q.natDegree = k → q.leadingCoeff = 1 →
      c k ≤ exp2D (fun x => (q.eval x) ^ 2)) :
    ∀ n : ℕ, ∏ k ∈ 𝒞            (n + 1), c k ≤ (Hmat n).det
  | 0 => by
    rw [č                    ]
    have hdet0 : (Hmat 0).det = exp2D (fun x => ((1 : Polynomial ℝ).eval x) ^ 2) := by
      simp [Hmat, 𝕞                , b_eq_exp2D]
    rw [hdet0]
    exact hc 0 1 𝖇                        𝖊                          
  | n + 1 => by
    have hIH := prod_le_Hmat_det c hc_pos hc n
    have hprod_pos : 0 < ∏ k ∈ 𝒞            (n + 1), c k :=
      Ď               fun k _ => hc_pos k
    have hAn_pos : 0 < (Hmat n).det := lt_of_lt_of_le hprod_pos hIH
    have hAn_unit : IsUnit (Hmat n).det := isUnit_iff_ne_zero.mpr hAn_pos.ne'
    haveI : Invertible (Hmat n) := 𝔶                            (Hmat n) hAn_unit
    let f : Fin (n + 1) ⊕ Unit ≃ Fin (n + 2) :=
      { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last (n + 1))
        invFun := fun i => Fin.lastCases (Sum.inr ()) Sum.inl i
        left_inv := fun x => by
          cases x with
          | inl i => simp [Fin.lastCases_castSucc]
          | inr u => cases u; simp [Fin.lastCases_last]
        right_inv := fun i =>
          Fin.lastCases (by simp [Fin.lastCases_last]) (fun j => by simp [Fin.lastCases_castSucc]) i }
    let u : Fin (n + 1) → ℝ := fun i => (b_seq ((i : ℕ) + (n + 1)) : ℝ)
    let d : ℝ := (b_seq (2 * (n + 1)) : ℝ)
    let M' : Matrix (Fin (n + 1) ⊕ Unit) (Fin (n + 1) ⊕ Unit) ℝ :=
      𝖛              f.symm f.symm (Hmat (n + 1))
    have hM'_eq : M' = 𝒴                
        (Hmat n)
        (𝒬         fun i (_ : Unit) => u i)
        (𝒬         fun (_ : Unit) j => u j)
        (𝒬         fun (_ _ : Unit) => d) := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j => simp [M', f, Hmat]
        | inr v => cases v; simp [M', f, Hmat, u]
      | inr v =>
        cases v
        cases y with
        | inl j => simp [M', f, Hmat, u, add_comm]
        | inr w =>
          cases w
          simp [M', f, Hmat, d, two_mul]
    have hschur : (Hmat (n + 1)).det =
        (Hmat n).det * (d - dotProduct u ((⅟(Hmat n)).mulVec u)) := by
      rw [← Ą                       f.symm (Hmat (n + 1))]
      change M'.det = _
      rw [hM'_eq, Matrix.det_fromBlocks₁₁]
      congr 1
      rw [𝕞                ]
      simp only [𝓭               , 𝒹               , 𝒪              , dotProduct, 𝓆            ]
      congr 1
      simp only [𝓇             , 𝓂             ]
      rw [𝓽              ]
      refine 𝒥                rfl fun i _ => 𝒥                rfl fun j _ => by ring
    let w : Fin (n + 1) → ℝ := -((⅟(Hmat n)).mulVec u)
    let v : Fin (n + 2) → ℝ := Fin.lastCases (1 : ℝ) w
    have hquad : dotProduct v ((Hmat (n + 1)).mulVec v) =
        d - dotProduct u ((⅟(Hmat n)).mulVec u) := by
      have hAw : (Hmat n).mulVec w = -u := by
        dsimp [w]
        rw [ā                , 𝓏                   , mul_invOf_self, 𝔐                ]
      have hmul_cast : ∀ i : Fin (n + 1),
          ((Hmat (n + 1)).mulVec v) i.castSucc = 0 := by
        intro i
        rw [𝓆            , dotProduct, Fin.sum_univ_castSucc]
        simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
        have h1 : ∑ j : Fin (n + 1), Hmat (n + 1) i.castSucc j.castSucc * w j =
            ((Hmat n).mulVec w) i := rfl
        have h2 : Hmat (n + 1) i.castSucc (Fin.last (n + 1)) = u i := by
          simp [Hmat, u]
        rw [h1, h2, hAw]
        simp
      have hmul_last : ((Hmat (n + 1)).mulVec v) (Fin.last (n + 1)) =
          d - dotProduct u ((⅟(Hmat n)).mulVec u) := by
        rw [𝓆            , dotProduct, Fin.sum_univ_castSucc]
        simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
        have h1 : ∀ j : Fin (n + 1),
            Hmat (n + 1) (Fin.last (n + 1)) j.castSucc = u j := fun j => by
          simp [Hmat, u, add_comm]
        have h2 : Hmat (n + 1) (Fin.last (n + 1)) (Fin.last (n + 1)) = d := by
          simp [Hmat, d, two_mul]
        simp_rw [h1, h2]
        have hdot : ∑ j : Fin (n + 1), u j * w j = -dotProduct u ((⅟(Hmat n)).mulVec u) := by
          dsimp [w, dotProduct]
          simp only [Pi.neg_apply, mul_neg, Ċ                     ]
        rw [hdot]
        ring
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [hmul_cast, mul_zero, ċ                    , zero_add, v,
        Fin.lastCases_last, one_mul, hmul_last]
    have hpoly_deg : (polyOfVec v).natDegree = n + 1 := by
      have hcoeff_top : (polyOfVec v).coeff (n + 1) = 1 := by
        simp only [polyOfVec, 𝓖                         , 𝓈                     ,
          𝓣                     , mul_ite, mul_one, mul_zero]
        rw [𝓚                    (Fin.last (n + 1))]
        · simp [v, Fin.lastCases_last]
        · intro b _ hb
          have hne : n + 1 ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (𝒲               _) hmem
      have hcoeff_gt : ∀ m, n + 1 < m → (polyOfVec v).coeff m = 0 := by
        intro m hm
        simp only [polyOfVec, 𝓖                         , 𝓈                     ,
          𝓣                     , mul_ite, mul_one, mul_zero]
        refine 𝓀                  fun b _ => ?_
        have hne : m ≠ (b : ℕ) := by omega
        simp [hne]
      apply le_antisymm
      · rw [𝖉                                        ]
        exact hcoeff_gt
      · exact 𝖋                                  (by rw [hcoeff_top]; norm_num)
    have hpoly_mon : (polyOfVec v).leadingCoeff = 1 := by
      rw [𝓯                      , hpoly_deg]
      simp only [polyOfVec, 𝓖                         , 𝓈                     ,
        𝓣                     , mul_ite, mul_one, mul_zero]
      rw [𝓚                    (Fin.last (n + 1))]
      · simp [v, Fin.lastCases_last]
      · intro b _ hb
        have hne : n + 1 ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (𝒲               _) hmem
    have hstep : c (n + 1) ≤ d - dotProduct u ((⅟(Hmat n)).mulVec u) := by
      rw [← hquad, quadForm_Hmat]
      exact hc (n + 1) (polyOfVec v) hpoly_deg hpoly_mon
    rw [𝔚                     , hschur]
    exact mul_le_mul hIH hstep (hc_pos (n + 1)).le hAn_pos.le

/-! ### Section 3: Monic Chebyshev T_k Upper Bound -/

private noncomputable abbrev chebT (k : ℕ) : Polynomial ℝ := 𝕯                      ℝ k
private lemma chebT_eval_cos (k : ℕ) (t : ℝ) :
    (chebT k).eval (𝒜        t) = 𝒜        ((k : ℝ) * t) := by
  simpa [chebT] using 𝕮                               t (k : ℤ)


private lemma abs_chebT_le_one (k : ℕ) {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    |(chebT k).eval y| ≤ 1 := by
  have hcos : 𝒜        (𝕕           y) = y := 𝔸               hy1 hy2
  rw [← hcos, chebT_eval_cos]
  exact 𝔨                   _

private lemma chebT_deg_lc (k : ℕ) :
    (chebT k).natDegree = k ∧
      (chebT k).leadingCoeff = if k = 0 then 1 else (2 : ℝ) ^ (k - 1) := by
  simp only [chebT, 𝕪                               , 𝕫                                  , Int.natAbs_natCast]
  split_ifs with h <;> simp_all


private noncomputable def monicCheb (k : ℕ) : Polynomial ℝ :=
  if k = 0 then 1
  else 𝒸            (2 * ((9 : ℝ) / 4) ^ k) *
    (chebT k).comp (𝒸            (2 / 9) * 𝔦            - 𝒸            1)

private lemma monicCheb_deg_lc (k : ℕ) :
    (monicCheb k).natDegree = k ∧ (monicCheb k).leadingCoeff = 1 := by
  by_cases hk : k = 0
  · subst hk; simp [monicCheb]
  · simp only [monicCheb, hk, ↓reduceIte]
    set L : Polynomial ℝ := 𝒸            (2 / 9) * 𝔦            - 𝒸            1
    have hL_deg : L.natDegree = 1 := by
      dsimp [L]
      rw [sub_eq_add_neg, 𝔃                                               ]
      · rw [𝒽                          (by norm_num), 𝓑                     ]
      · rw [𝖈                       , 𝓳                     ,
          𝒽                          (by norm_num), 𝓑                     ]
        norm_num
    have hL_lc : L.leadingCoeff = 2 / 9 := by
      dsimp [L]
      rw [sub_eq_add_neg, add_comm, 𝔗                                       ]
      · rw [𝓦                          , 𝓪                        , 𝔵                        , mul_one]
      · rw [𝖑                    ]
        apply 𝔰                          
        rw [𝓳                     , 𝒽                          (by norm_num), 𝓑                     ]
        norm_num
    have hT := chebT_deg_lc k
    have hT_lc : (chebT k).leadingCoeff = (2 : ℝ) ^ (k - 1) := by
      simpa [hk] using hT.2
    have hc_ne : (2 * ((9 : ℝ) / 4) ^ k) ≠ 0 := by positivity
    have hcomp_deg : ((chebT k).comp L).natDegree = k := by
      rw [𝔴                        , hT.1, hL_deg, mul_one]
    have hcomp_lc : ((chebT k).comp L).leadingCoeff = (2 : ℝ) ^ (k - 1) * (2 / 9) ^ k := by
      rw [𝔮                            (by rw [hL_deg]; norm_num), hT_lc, hL_lc, hT.1]
    refine ⟨?_, ?_⟩
    · rw [𝒽                          hc_ne, hcomp_deg]
    · rw [𝓦                          , 𝓪                        , hcomp_lc]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Nat.succ_sub_one, pow_succ, pow_succ]
      have hprod : (2 : ℝ) ^ m * (2 / 9) ^ m * (9 / 4) ^ m = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc 2 * (((9 : ℝ) / 4) ^ m * (9 / 4)) * ((2 : ℝ) ^ m * ((2 / 9) ^ m * (2 / 9)))
          = ((2 : ℝ) ^ m * (2 / 9) ^ m * (9 / 4) ^ m) * (2 * (9 / 4) * (2 / 9)) := by ring
        _ = 1 := by rw [hprod]; norm_num

private lemma monicCheb_sq_le (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx9 : x ≤ 9) :
    ((monicCheb k).eval x) ^ 2 ≤ 4 * ((9 : ℝ) / 4) ^ (2 * k) := by
  by_cases hk : k = 0
  · subst hk; simp only [monicCheb, ↓reduceIte, 𝖍                  ]; norm_num
  · simp only [monicCheb, hk, ↓reduceIte, 𝔢                  , 𝔧                ,
      𝖏                   , 𝖌                  , 𝖐                ]
    have hy1 : -1 ≤ (2 / 9 : ℝ) * x - 1 := by linarith
    have hy2 : (2 / 9 : ℝ) * x - 1 ≤ 1 := by linarith
    have habs := abs_chebT_le_one k hy1 hy2
    have hsq : ((chebT k).eval ((2 / 9 : ℝ) * x - 1)) ^ 2 ≤ 1 := by
      nlinarith [sq_abs ((chebT k).eval ((2 / 9 : ℝ) * x - 1)),
        abs_nonneg ((chebT k).eval ((2 / 9 : ℝ) * x - 1))]
    have hpow : (2 * ((9 : ℝ) / 4) ^ k) ^ 2 = 4 * ((9 : ℝ) / 4) ^ (2 * k) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
      norm_num
    rw [mul_pow, hpow]
    nlinarith [show (0 : ℝ) ≤ 4 * ((9 : ℝ) / 4) ^ (2 * k) by positivity]

private lemma a_seq_upper_bound (n : ℕ) :
    (a_seq n : ℝ) ≤ 4 ^ (n + 1) * ((9 : ℝ) / 4) ^ (n * (n + 1)) := by
  rw [← Hmat_det_eq n]
  have h1 := Hmat_det_le_prod_monic n monicCheb
    (fun k _ => (monicCheb_deg_lc k).1) (fun k _ => (monicCheb_deg_lc k).2)
  have h2 : ∀ k ∈ 𝒞            (n + 1),
      exp2D (fun x => ((monicCheb k).eval x) ^ 2) ≤ 4 * ((9 : ℝ) / 4) ^ (2 * k) := by
    intro k _
    have hconst : exp2D (fun _ => 4 * ((9 : ℝ) / 4) ^ (2 * k)) = 4 * ((9 : ℝ) / 4) ^ (2 * k) := by
      rw [show (fun _ : ℝ => 4 * ((9 : ℝ) / 4) ^ (2 * k)) =
            (fun x : ℝ => (4 * ((9 : ℝ) / 4) ^ (2 * k)) * (1 : ℝ)) by ext; ring,
        exp2D_const_mul, exp2D_one, mul_one]
    rw [← hconst]
    exact exp2D_mono ((continuous_poly_eval _).pow 2) continuous_const fun x hx0 hx9 => monicCheb_sq_le k hx0 hx9
  have hnn : ∀ k ∈ 𝒞            (n + 1), 0 ≤ exp2D (fun x => ((monicCheb k).eval x) ^ 2) := by
    intro k _
    have h0 : exp2D (fun _ => 0) = 0 := by simpa using exp2D_const_mul 0 (f := fun _ => 1)
    rw [← h0]
    exact exp2D_mono continuous_const ((continuous_poly_eval _).pow 2) fun x _ _ => sq_nonneg _
  have hprod : ∏ k ∈ 𝒞            (n + 1), (4 * ((9 : ℝ) / 4) ^ (2 * k)) =
      4 ^ (n + 1) * ((9 : ℝ) / 4) ^ (n * (n + 1)) := by
    rw [𝔖                      , 𝕠                , 𝕢                ]
    congr 1
    -- Wait: prod_pow_eq_pow_sum is for constant base
    have hsum : ∑ k ∈ 𝒞            (n + 1), 2 * k = n * (n + 1) := by
      rw [← 𝓂             ]
      have := 𝔷                           (n + 1)
      simpa [mul_comm] using this
    rw [← hsum]
    clear h1 h2 hnn hsum
    induction n with
    | zero => simp
    | succ m ih =>
      rw [𝔚                     , 𝓧                    , pow_add, ih]
  calc
    (Hmat n).det ≤ ∏ k ∈ 𝒞            (n + 1), exp2D (fun x => ((monicCheb k).eval x) ^ 2) := h1
    _ ≤ ∏ k ∈ 𝒞            (n + 1), (4 * ((9 : ℝ) / 4) ^ (2 * k)) := 𝕒                   hnn h2
    _ = 4 ^ (n + 1) * ((9 : ℝ) / 4) ^ (n * (n + 1)) := hprod

/-! ### Section 4: Monic Chebyshev U_k Lower Bound on [-1, 1] and [a, b] -/

private noncomputable abbrev chebU (k : ℕ) : Polynomial ℝ := 𝕭                      ℝ k
private lemma chebU_eval_cos_mul_sin (k : ℕ) (t : ℝ) :
    (chebU k).eval (𝒜        t) * 𝒢        t = 𝒢        (((k + 1 : ℕ) : ℝ) * t) := by
  simpa [chebU] using 𝕬                               t (k : ℤ)
private lemma chebU_deg_lc (k : ℕ) :
    (chebU k).natDegree = k ∧ (chebU k).leadingCoeff = (2 : ℝ) ^ k := by
  simp [chebU]



private lemma integral_cos_int_mul_zero_pi (d : ℤ) :
    ∫ t in (0 : ℝ)..Real.pi, 𝒜        ((d : ℝ) * t) = if d = 0 then Real.pi else 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [hd, ↓reduceIte]
    have hne : (d : ℝ) ≠ 0 := 𝕻.mpr                hd
    have hderiv : ∀ t ∈ 𝕾        (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => 𝒢        ((d : ℝ) * x) / (d : ℝ)) (𝒜        ((d : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (d : ℝ) * x) (d : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (d : ℝ)
      have h2 := h1.sin.div_const (d : ℝ)
      simpa [mul_div_cancel_right₀ _ hne] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hsinpi : 𝒢        ((d : ℝ) * Real.pi) = 0 := ė                   d
    simp [hsinpi]

private lemma integral_sin_mul_sin (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∫ t in (0 : ℝ)..Real.pi, 𝒢        ((m : ℝ) * t) * 𝒢        ((n : ℝ) * t) =
      if m = n then Real.pi / 2 else 0 := by
  have hfun : ∀ t : ℝ,
      𝒢        ((m : ℝ) * t) * 𝒢        ((n : ℝ) * t) =
        (1 / 2 : ℝ) * (𝒜        ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) -
          𝒜        ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t)) := by
    intro t
    have h1 := Ğ            ((m : ℝ) * t) ((n : ℝ) * t)
    have h2 := Ġ            ((m : ℝ) * t) ((n : ℝ) * t)
    have hs1 : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t = (m : ℝ) * t - (n : ℝ) * t := by push_cast; ring
    have hs2 : (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t = (m : ℝ) * t + (n : ℝ) * t := by push_cast; ring
    rw [hs1, hs2]
    linarith
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int_mul_zero_pi, integral_cos_int_mul_zero_pi]
  have hplus : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
  simp only [hplus, ↓reduceIte, sub_zero]
  by_cases hmn : m = n
  · subst hmn; simp [div_eq_mul_inv, mul_comm]
  · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hsub]

private lemma integral_poly_lt_deg_orthog (k : ℕ) :
    ∀ d : ℕ, d < k → ∀ r : Polynomial ℝ, r.natDegree ≤ d →
      ∫ t in (0 : ℝ)..Real.pi,
        r.eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t) = 0 := by
  intro d
  induction d using 𝓶                       with
  | h d ih =>
    intro hdk r hr
    by_cases hr0 : r = 0
    · simp [hr0]
    · set m : ℕ := r.natDegree
      have hmk : m < k := lt_of_le_of_lt hr hdk
      set c : ℝ := r.leadingCoeff / (2 : ℝ) ^ m
      set r' : Polynomial ℝ := r - 𝒸            c * chebU m
      have hr_eq : r = 𝒸            c * chebU m + r' := by dsimp [r']; ring
      have hr'_int : ∫ t in (0 : ℝ)..Real.pi,
          r'.eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t) = 0 := by
        by_cases hr'0 : r' = 0
        · simp [hr'0]
        · have hr'_lt : r'.natDegree < m := by
            have hU := chebU_deg_lc m
            have hdeg_term : (𝒸            c * chebU m).natDegree = m := by
              have hcne : c ≠ 0 := by
                dsimp [c]
                exact div_ne_zero (𝓴.mpr                               hr0) (by positivity)
              rw [𝒽                          hcne, hU.1]
            have hcoeff_m : r'.coeff m = 0 := by
              dsimp [r', c]
              rw [𝕄                   , 𝓈                     ]
              have hUm : (chebU m).coeff m = (2 : ℝ) ^ m := by
                have := hU.2; rw [𝓯                      , hU.1] at this; exact this
              have hrm : r.coeff m = r.leadingCoeff := rfl
              rw [hUm, hrm, div_mul_cancel₀ _ (by positivity), sub_self]
            have hle : r'.natDegree ≤ m := by
              refine le_trans (𝔯                           r _) ?_
              simp [m, hdeg_term]
            exact lt_of_le_of_ne hle fun heq => by
              have hne : r'.coeff r'.natDegree ≠ 0 := 𝓴.mpr                               hr'0
              rw [heq] at hne
              exact hne hcoeff_m
          exact ih r'.natDegree (lt_of_lt_of_le hr'_lt hr) (lt_trans hr'_lt hmk) r' le_rfl
      have hU_int : ∫ t in (0 : ℝ)..Real.pi,
          (𝒸            c * chebU m).eval (𝒜        t) * 𝒢        t *
            𝒢        (((k + 1 : ℕ) : ℝ) * t) = 0 := by
        have hfun : ∀ t : ℝ,
            (𝒸            c * chebU m).eval (𝒜        t) * 𝒢        t *
              𝒢        (((k + 1 : ℕ) : ℝ) * t) =
            c * (𝒢        (((m + 1 : ℕ) : ℝ) * t) * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) := by
          intro t
          simp only [𝔢                  , 𝔧                ]
          calc c * (chebU m).eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t)
              = c * (((chebU m).eval (𝒜        t) * 𝒢        t) * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) := by ring
            _ = c * (𝒢        (((m + 1 : ℕ) : ℝ) * t) * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) := by
              rw [chebU_eval_cos_mul_sin m t]
        simp_rw [hfun]
        rw [intervalIntegral.integral_const_mul,
          integral_sin_mul_sin (m + 1) (k + 1) (𝓊            m) (𝓊            k)]
        have hne : m + 1 ≠ k + 1 := by omega
        simp only [hne, ↓reduceIte, mul_zero]
      have hsplit : ∀ t : ℝ,
          r.eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t) =
          (𝒸            c * chebU m).eval (𝒜        t) * 𝒢        t *
            𝒢        (((k + 1 : ℕ) : ℝ) * t) +
          r'.eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t) := by
        intro t
        rw [hr_eq, 𝕊                  ]
        ring
      simp_rw [hsplit]
      have hc1 : Continuous (fun t : ℝ => (𝒸            c * chebU m).eval (𝒜        t) *
          𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) :=
        (((continuous_poly_eval _).comp 𝓰                  ).mul 𝓓                  ).mul (by fun_prop)
      have hc2 : Continuous (fun t : ℝ => r'.eval (𝒜        t) *
          𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) :=
        (((continuous_poly_eval _).comp 𝓰                  ).mul 𝓓                  ).mul (by fun_prop)
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        hU_int, hr'_int, add_zero]

private lemma integral_monic_chebU_inner (k : ℕ) (q : Polynomial ℝ)
    (hdeg : q.natDegree = k) (hmon : q.leadingCoeff = 1) :
    ∫ t in (0 : ℝ)..Real.pi,
      q.eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t) =
      Real.pi / (2 * (2 : ℝ) ^ k) := by
  set c : ℝ := 1 / (2 : ℝ) ^ k
  set r : Polynomial ℝ := q - 𝒸            c * chebU k
  have hq_eq : q = 𝒸            c * chebU k + r := by dsimp [r]; ring
  have hr_int : ∫ t in (0 : ℝ)..Real.pi,
      r.eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t) = 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr_lt : r.natDegree < k := by
        have hU := chebU_deg_lc k
        have hdeg_term : (𝒸            c * chebU k).natDegree = k := by
          rw [𝒽                          (by dsimp [c]; positivity), hU.1]
        have hcoeff_k : r.coeff k = 0 := by
          dsimp [r, c]
          rw [𝕄                   , 𝓈                     ]
          have hUk : (chebU k).coeff k = (2 : ℝ) ^ k := by
            have := hU.2; rw [𝓯                      , hU.1] at this; exact this
          have hqk : q.coeff k = 1 := by rw [← hdeg]; exact hmon
          rw [hUk, hqk, one_div_mul_cancel (by positivity), sub_self]
        have hle : r.natDegree ≤ k := by
          refine le_trans (𝔯                           q _) ?_
          simp [hdeg, hdeg_term]
        exact lt_of_le_of_ne hle fun heq => by
          have hne : r.coeff r.natDegree ≠ 0 := 𝓴.mpr                               hr0
          rw [heq] at hne
          exact hne hcoeff_k
      exact integral_poly_lt_deg_orthog k r.natDegree hr_lt r le_rfl
  have hU_int : ∫ t in (0 : ℝ)..Real.pi,
      (𝒸            c * chebU k).eval (𝒜        t) * 𝒢        t *
        𝒢        (((k + 1 : ℕ) : ℝ) * t) = Real.pi / (2 * (2 : ℝ) ^ k) := by
    have hfun : ∀ t : ℝ,
        (𝒸            c * chebU k).eval (𝒜        t) * 𝒢        t *
          𝒢        (((k + 1 : ℕ) : ℝ) * t) =
        c * (𝒢        (((k + 1 : ℕ) : ℝ) * t) * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) := by
      intro t
      simp only [𝔢                  , 𝔧                ]
      calc c * (chebU k).eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t)
          = c * (((chebU k).eval (𝒜        t) * 𝒢        t) * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) := by ring
        _ = c * (𝒢        (((k + 1 : ℕ) : ℝ) * t) * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) := by
          rw [chebU_eval_cos_mul_sin k t]
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul,
      integral_sin_mul_sin (k + 1) (k + 1) (𝓊            k) (𝓊            k)]
    simp only [↓reduceIte, c]
    ring
  have hsplit : ∀ t : ℝ,
      q.eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t) =
      (𝒸            c * chebU k).eval (𝒜        t) * 𝒢        t *
        𝒢        (((k + 1 : ℕ) : ℝ) * t) +
      r.eval (𝒜        t) * 𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t) := by
    intro t
    rw [hq_eq, 𝕊                  ]
    ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun t : ℝ => (𝒸            c * chebU k).eval (𝒜        t) *
      𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) :=
    (((continuous_poly_eval _).comp 𝓰                  ).mul 𝓓                  ).mul (by fun_prop)
  have hc2 : Continuous (fun t : ℝ => r.eval (𝒜        t) *
      𝒢        t * 𝒢        (((k + 1 : ℕ) : ℝ) * t)) :=
    (((continuous_poly_eval _).comp 𝓰                  ).mul 𝓓                  ).mul (by fun_prop)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    hU_int, hr_int, add_zero]

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, f t * g t
  set C := ∫ t in a..b, g t ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ A + 2 * lam * B + lam ^ 2 * C := by
    intro lam
    have hnn : 0 ≤ ∫ t in a..b, (f t + lam * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : ∀ t : ℝ, (f t + lam * g t) ^ 2 =
        f t ^ 2 + 2 * lam * (f t * g t) + lam ^ 2 * g t ^ 2 := fun t => by ring
    simp_rw [hexp] at hnn
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hd := discrim_le_zero (a := C) (b := 2 * B) (c := A)
    (fun x => by nlinarith [hquad x])
  dsimp only [discrim] at hd
  nlinarith

private lemma monic_L2_lower_unit (k : ℕ) (q : Polynomial ℝ)
    (hdeg : q.natDegree = k) (hmon : q.leadingCoeff = 1) :
    Real.pi / (2 * (4 : ℝ) ^ k) ≤ ∫ u in (-1 : ℝ)..1, (q.eval u) ^ 2 := by
  have hc_qcos : Continuous (fun t : ℝ => q.eval (𝒜        t)) :=
    (continuous_poly_eval q).comp 𝓰                  
  have hcs := intervalIntegral_cauchy_schwarz 𝔑.le          
    (f := fun t => q.eval (𝒜        t) * 𝒢        t)
    (g := fun t => 𝒢        (((k + 1 : ℕ) : ℝ) * t))
    (hc_qcos.mul 𝓓                  ) (by fun_prop)
  rw [integral_monic_chebU_inner k q hdeg hmon] at hcs
  have hg2 : ∫ t in (0 : ℝ)..Real.pi, 𝒢        (((k + 1 : ℕ) : ℝ) * t) ^ 2 = Real.pi / 2 := by
    simp_rw [sq]
    simpa using integral_sin_mul_sin (k + 1) (k + 1) (𝓊            k) (𝓊            k)
  rw [hg2] at hcs
  have hsin2 : Real.pi / (2 * (4 : ℝ) ^ k) ≤
      ∫ t in (0 : ℝ)..Real.pi, (q.eval (𝒜        t) * 𝒢        t) ^ 2 := by
    have hpi_pos : 0 < Real.pi := 𝔑          
    have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have h1 : (Real.pi / (2 * (2 : ℝ) ^ k)) ^ 2 =
        (Real.pi / (2 * (4 : ℝ) ^ k)) * (Real.pi / 2) := by
      rw [div_pow, mul_pow, h4]
      ring
    rw [h1] at hcs
    exact le_of_mul_le_mul_right hcs (by positivity)
  have hle_sin : ∫ t in (0 : ℝ)..Real.pi, (q.eval (𝒜        t) * 𝒢        t) ^ 2 ≤
      ∫ t in (0 : ℝ)..Real.pi, (q.eval (𝒜        t)) ^ 2 * 𝒢        t := by
    refine intervalIntegral.integral_mono_on 𝔑.le          
      (((hc_qcos.mul 𝓓                  ).pow 2).intervalIntegrable _ _)
      (((hc_qcos.pow 2).mul 𝓓                  ).intervalIntegrable _ _) fun t ht => ?_
    have hsnn : 0 ≤ 𝒢        t := 𝔭                                  ht.1 ht.2
    have hsle : 𝒢        t ≤ 1 := 𝕹               t
    have hqnn : 0 ≤ (q.eval (𝒜        t)) ^ 2 := sq_nonneg _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hqnn
  have hsubst : ∫ t in (0 : ℝ)..Real.pi, (q.eval (𝒜        t)) ^ 2 * 𝒢        t =
      ∫ u in (-1 : ℝ)..1, (q.eval u) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi)
      (f := 𝒜       ) (f' := fun t => -𝒢        t)
      (g := fun u => (q.eval u) ^ 2)
      (fun t _ => 𝕛                   t)
      (by fun_prop) ((continuous_poly_eval q).pow 2)
    rw [ĝ            , ğ          , intervalIntegral.integral_symm (-1 : ℝ) 1] at hcomp
    dsimp only [𝔥                  ] at hcomp
    have hneg : ∫ t in (0 : ℝ)..Real.pi, (q.eval (𝒜        t)) ^ 2 * (-𝒢        t) =
        -(∫ t in (0 : ℝ)..Real.pi, (q.eval (𝒜        t)) ^ 2 * 𝒢        t) := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]
    linarith
  linarith

private lemma monic_L2_lower_interval {a b : ℝ} (hab : a < b) (k : ℕ) (q : Polynomial ℝ)
    (hdeg : q.natDegree = k) (hmon : q.leadingCoeff = 1) :
    (Real.pi * (b - a) / 4) * ((b - a) / 4) ^ (2 * k) ≤
      ∫ x in a..b, (q.eval x) ^ 2 := by
  set L : ℝ := b - a
  set mid : ℝ := (a + b) / 2
  have hL_pos : 0 < L := sub_pos.mpr hab
  have hcomp := intervalIntegral.integral_comp_mul_deriv
    (a := (-1 : ℝ)) (b := 1)
    (f := fun u => mid + (L / 2) * u) (f' := fun _ => L / 2)
    (g := fun x => (q.eval x) ^ 2)
    (fun u _ => by
      have h1 : HasDerivAt (fun x : ℝ => (L / 2) * x) (L / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (L / 2)
      simpa using h1.const_add mid)
    (by fun_prop) ((continuous_poly_eval q).pow 2)
  have hfa : mid + (L / 2) * (-1) = a := by dsimp [mid, L]; ring
  have hfb : mid + (L / 2) * 1 = b := by dsimp [mid, L]; ring
  dsimp only [𝔥                  ] at hcomp
  simp_rw [mul_comm _ (L / 2)] at hcomp
  rw [hfa, hfb, intervalIntegral.integral_const_mul] at hcomp
  set aff : Polynomial ℝ := 𝒸            (L / 2) * 𝔦            + 𝒸            mid
  set qtilde : Polynomial ℝ := 𝒸            ((2 / L) ^ k) * q.comp aff
  have haff_deg : aff.natDegree = 1 := by
    dsimp [aff]
    rw [𝔃                                               ]
    · rw [𝒽                          (by positivity), 𝓑                     ]
    · rw [𝓳                     , 𝒽                          (by positivity), 𝓑                     ]
      norm_num
  have haff_lc : aff.leadingCoeff = L / 2 := by
    dsimp [aff]
    rw [add_comm, 𝔗                                       ]
    · rw [𝓦                          , 𝓪                        , 𝔵                        , mul_one]
    · apply 𝔰                          
      rw [𝓳                     , 𝒽                          (by positivity), 𝓑                     ]
      norm_num
  have hqt_deg : qtilde.natDegree = k := by
    dsimp [qtilde]
    rw [𝒽                          (by positivity), 𝔴                        , hdeg, haff_deg, mul_one]
  have hqt_mon : qtilde.leadingCoeff = 1 := by
    dsimp [qtilde]
    rw [𝓦                          , 𝓪                        ,
      𝔮                            (by rw [haff_deg]; norm_num),
      hmon, haff_lc, hdeg, one_mul, ← mul_pow]
    have h1 : (2 / L) * (L / 2) = 1 := by field_simp [hL_pos.ne']
    rw [h1, one_pow]
  have heval : ∀ u : ℝ, (q.eval (mid + (L / 2) * u)) ^ 2 =
      (L / 2) ^ (2 * k) * (qtilde.eval u) ^ 2 := by
    intro u
    have h1 : qtilde.eval u = (2 / L) ^ k * q.eval (mid + (L / 2) * u) := by
      simp [qtilde, aff, add_comm]
    rw [h1, mul_pow, ← mul_assoc, ← pow_mul, mul_comm k 2, ← mul_pow]
    have h2 : (L / 2) * (2 / L) = 1 := by field_simp [hL_pos.ne']
    rw [h2, one_pow, one_mul]
  simp_rw [heval] at hcomp
  rw [intervalIntegral.integral_const_mul] at hcomp
  have hunit := monic_L2_lower_unit k qtilde hqt_deg hqt_mon
  rw [← hcomp]
  have hcoef : (L / 2) * ((L / 2) ^ (2 * k) * (Real.pi / (2 * (4 : ℝ) ^ k))) =
      (Real.pi * L / 4) * (L / 4) ^ (2 * k) := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
      rw [pow_mul]; norm_num
    rw [h4]
    have hdiv : (L / 2) ^ (2 * k) / (2 : ℝ) ^ (2 * k) = (L / 4) ^ (2 * k) := by
      rw [← div_pow]; congr 1; ring
    calc
      (L / 2) * ((L / 2) ^ (2 * k) * (Real.pi / (2 * (2 : ℝ) ^ (2 * k))))
        = (Real.pi * L / 4) * ((L / 2) ^ (2 * k) / (2 : ℝ) ^ (2 * k)) := by ring
      _ = (Real.pi * L / 4) * (L / 4) ^ (2 * k) := by rw [hdiv]
  rw [← hcoef]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hunit (by positivity)) (by positivity)

/-! ### Section 5: 1D Change of Variables Lower Bound for exp2D -/

private lemma intervalIntegral_mono_subinterval {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in b..c, f x ≤ ∫ x in a..d, f x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := 𝒾                   ) (a := a) (b := b) (c := c)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (μ := 𝒾                   ) (a := a) (b := c) (c := d)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hn1 : 0 ≤ ∫ x in a..b, f x := intervalIntegral.integral_nonneg hab fun x _ => hnn x
  have hn2 : 0 ≤ ∫ x in c..d, f x := intervalIntegral.integral_nonneg hcd fun x _ => hnn x
  linarith

private lemma exp2D_swap_rect {α β : ℝ} (hα_pos : 0 < α) (hα_lt_β : α < β)
    {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ φ in α..β, (∫ θ in (-α)..α, h (kern φ θ)) =
    ∫ θ in (-α)..α, (∫ φ in α..β, h (kern φ θ)) := by
  have hI : 𝖄                          (𝕘                (fun φ θ => h (kern φ θ)))
      (Set.Ioc α β ×ˢ Set.Ioc (-α) α) (𝒾.prod                    𝒾                   ) := by
    have hK : IsCompact (Set.Icc α β ×ˢ Set.Icc (-α) α) := isCompact_Icc.prod isCompact_Icc
    exact (ContinuousOn.integrableOn_compact hK (hh.comp continuous_kern).continuousOn).mono_set
      (Set.prod_mono 𝕏                       𝕏                      )
  have h1 := intervalIntegral.integral_of_le (μ := 𝒾                   ) hα_lt_β.le
    (f := fun φ => ∫ θ in (-α)..α, h (kern φ θ))
  have h2 : ∀ φ, ∫ θ in (-α)..α, h (kern φ θ) =
      ∫ θ in Set.Ioc (-α) α, h (kern φ θ) := fun φ =>
    intervalIntegral.integral_of_le (μ := 𝒾                   ) (by linarith)
  have h3 := intervalIntegral.integral_of_le (μ := 𝒾                   ) (show -α ≤ α by linarith)
    (f := fun θ => ∫ φ in α..β, h (kern φ θ))
  have h4 : ∀ θ, ∫ φ in α..β, h (kern φ θ) =
      ∫ φ in Set.Ioc α β, h (kern φ θ) := fun θ =>
    intervalIntegral.integral_of_le (μ := 𝒾                   ) hα_lt_β.le
  rw [h1, h3]
  simp_rw [h2, h4]
  have hI' : 𝖅                        (𝕘                (fun φ θ => h (kern φ θ)))
      ((𝒾.restrict                    (Set.Ioc α β)).prod
        (𝒾.restrict                    (Set.Ioc (-α) α))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hI
  exact 𝖃                                    hI'

private lemma exp2D_step4_lower {ε δ α β : ℝ}
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 8) (hε_eq : ε = 8 * δ)
    (hα_cos : 𝒜        α = 1 - δ) (hβ_cos : 𝒜        β = -1 / 2 + δ)
    (hα_pos : 0 < α) (hα_lt_β : α < β) (hβ_lt_pi : β < Real.pi)
    {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ x, 0 ≤ h x)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-α) α) :
    (1 / 12 : ℝ) * ∫ x in (2 * ε)..(9 - 2 * ε), h x ≤ ∫ φ in α..β, h (kern φ θ) := by
  have hα_lt_pi : α < Real.pi := lt_trans hα_lt_β hβ_lt_pi
  have hcosθ_ge : 1 - δ ≤ 𝒜        θ := by
    have habsθ : |θ| ≤ α := abs_le.mpr hθ
    have hcos_abs : 𝒜        θ = 𝒜        |θ| := by
      cases le_or_gt 0 θ with
      | inl h0 => rw [abs_of_nonneg h0]
      | inr h0 => rw [abs_of_neg h0, 𝖂           ]
    rw [hcos_abs, ← hα_cos]
    exact 𝓹.antitoneOn                     ⟨abs_nonneg θ, le_trans habsθ hα_lt_pi.le⟩
      ⟨hα_pos.le, hα_lt_pi.le⟩ habsθ
  have hcosθ_le : 𝒜        θ ≤ 1 := 𝕺               θ
  have hderiv : ∀ φ ∈ 𝕾        α β,
      HasDerivAt (fun t : ℝ => kern t θ)
        (-4 * 𝒢        φ * (2 * 𝒜        φ + 𝒜        θ)) φ := by
    intro φ _
    have hcos : HasDerivAt (fun t : ℝ => 𝒜        t) (-𝒢        φ) φ := 𝕛                   φ
    have hsq : HasDerivAt (fun t : ℝ => 𝒜        t ^ 2)
        (↑(2 : ℕ) * 𝒜        φ ^ (2 - 1) * (-𝒢        φ)) φ := hcos.pow 2
    have h2 := (hsq.const_mul 4).const_add 1
    have h3 := (hcos.const_mul 4).mul_const (𝒜        θ)
    have h4 := h2.add h3
    have heq : 4 * (↑(2 : ℕ) * 𝒜        φ ^ (2 - 1) * (-𝒢        φ)) +
        4 * (-𝒢        φ) * 𝒜        θ =
        -4 * 𝒢        φ * (2 * 𝒜        φ + 𝒜        θ) := by norm_num; ring
    rw [heq] at h4
    exact h4
  have hcomp := intervalIntegral.integral_comp_mul_deriv
    (a := α) (b := β)
    (f := fun t : ℝ => kern t θ)
    (f' := fun t : ℝ => -4 * 𝒢        t * (2 * 𝒜        t + 𝒜        θ))
    (g := h) hderiv (by fun_prop) hh
  dsimp only [𝔥                  ] at hcomp
  have hsubst : ∫ φ in α..β, (4 * 𝒢        φ * (2 * 𝒜        φ + 𝒜        θ)) * h (kern φ θ) =
      ∫ x in (kern β θ)..(kern α θ), h x := by
    rw [intervalIntegral.integral_symm (kern α θ) (kern β θ), ← hcomp,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    ring
  have hc_hk : Continuous (fun φ : ℝ => h (kern φ θ)) :=
    hh.comp (by unfold kern; fun_prop)
  have hle12 :
      ∫ φ in α..β, (4 * 𝒢        φ * (2 * 𝒜        φ + 𝒜        θ)) * h (kern φ θ) ≤
      12 * ∫ φ in α..β, h (kern φ θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hα_lt_β.le
      (((by fun_prop : Continuous (fun φ : ℝ => 4 * 𝒢        φ * (2 * 𝒜        φ + 𝒜        θ))).mul
        hc_hk).intervalIntegrable _ _)
      ((continuous_const.mul hc_hk).intervalIntegrable _ _) fun φ hφ => ?_
    have hφ0 : 0 ≤ φ := le_trans hα_pos.le hφ.1
    have hφpi : φ ≤ Real.pi := le_trans hφ.2 hβ_lt_pi.le
    have hsin_nn : 0 ≤ 𝒢        φ := 𝔭                                  hφ0 hφpi
    have hsin_le : 𝒢        φ ≤ 1 := 𝕹               φ
    have hcosφ_le : 𝒜        φ ≤ 1 := 𝕺               φ
    have hcosφ_ge : -1 / 2 + δ ≤ 𝒜        φ := by
      rw [← hβ_cos]
      exact 𝓹.antitoneOn                     ⟨hφ0, hφpi⟩
        ⟨(lt_trans hα_pos hα_lt_β).le, hβ_lt_pi.le⟩ hφ.2
    have hfac_le : 4 * 𝒢        φ * (2 * 𝒜        φ + 𝒜        θ) ≤ 12 := by
      have hsum_nn : 0 ≤ 2 * 𝒜        φ + 𝒜        θ := by linarith
      have hsum_le : 2 * 𝒜        φ + 𝒜        θ ≤ 3 := by linarith
      have h1 : 𝒢        φ * (2 * 𝒜        φ + 𝒜        θ) ≤ 1 * 3 :=
        mul_le_mul hsin_le hsum_le hsum_nn zero_le_one
      linarith
    exact mul_le_mul_of_nonneg_right hfac_le (hnn _)
  have hα_ge : 9 - 2 * ε ≤ kern α θ := by
    unfold kern
    rw [hα_cos]
    have h1 : 4 * (1 - δ) * (1 - δ) ≤ 4 * (1 - δ) * 𝒜        θ :=
      mul_le_mul_of_nonneg_left hcosθ_ge (by linarith)
    have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    linarith
  have hβ_le : kern β θ ≤ 2 * ε := by
    unfold kern
    rw [hβ_cos]
    have h1 : 4 * (-1 / 2 + δ) * 𝒜        θ ≤ 4 * (-1 / 2 + δ) * (1 - δ) :=
      mul_le_mul_of_nonpos_left hcosθ_ge (by linarith)
    have halg : 1 + 4 * (-1 / 2 + δ) ^ 2 + 4 * (-1 / 2 + δ) * (1 - δ) = 2 * δ := by ring
    linarith
  have hsubint : ∫ x in (2 * ε)..(9 - 2 * ε), h x ≤ ∫ x in (kern β θ)..(kern α θ), h x :=
    intervalIntegral_mono_subinterval hh hnn hβ_le hα_ge
  linarith

private lemma exp2D_lower_bound_aux {ε δ α β : ℝ}
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 8) (hε_eq : ε = 8 * δ)
    (hα_cos : 𝒜        α = 1 - δ) (hβ_cos : 𝒜        β = -1 / 2 + δ)
    (hα_pos : 0 < α) (hα_lt_β : α < β) (hβ_lt_pi : β < Real.pi)
    {h : ℝ → ℝ} (hh : Continuous h) (hnn : ∀ x, 0 ≤ h x) :
    δ * α / (6 * Real.pi ^ 2) * ∫ x in (2 * ε)..(9 - 2 * ε), h x ≤ exp2D h := by
  have hα_lt_pi : α < Real.pi := lt_trans hα_lt_β hβ_lt_pi
  have houter_nn : ∀ φ : ℝ,
      0 ≤ (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 := fun φ =>
    mul_nonneg (intervalIntegral.integral_nonneg (by linarith [𝔑          ]) fun θ _ => hnn _)
      (sq_nonneg _)
  have houter_cont : Continuous (fun φ : ℝ =>
      (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2) :=
    (continuous_inner_kern hh (-Real.pi) Real.pi).mul (by fun_prop)
  have hstep1 :
      ∫ φ in α..β, (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 ≤
      ∫ φ in (0 : ℝ)..Real.pi, (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 :=
    intervalIntegral_mono_subinterval houter_cont houter_nn hα_pos.le hβ_lt_pi.le
  have hinner_cont_α : Continuous (fun φ : ℝ => ∫ θ in (-α)..α, h (kern φ θ)) :=
    continuous_inner_kern hh (-α) α
  have hstep2 :
      δ * ∫ φ in α..β, (∫ θ in (-α)..α, h (kern φ θ)) ≤
      ∫ φ in α..β, (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hα_lt_β.le
      ((continuous_const.mul hinner_cont_α).intervalIntegrable _ _)
      (houter_cont.intervalIntegrable _ _) fun φ hφ => ?_
    have hφ0 : 0 ≤ φ := le_trans hα_pos.le hφ.1
    have hφpi : φ ≤ Real.pi := le_trans hφ.2 hβ_lt_pi.le
    have hcos_le : 𝒜        φ ≤ 1 - δ := by
      rw [← hα_cos]
      exact 𝓹.antitoneOn                     ⟨hα_pos.le, hα_lt_pi.le⟩ ⟨hφ0, hφpi⟩ hφ.1
    have hcos_ge : -1 / 2 + δ ≤ 𝒜        φ := by
      rw [← hβ_cos]
      exact 𝓹.antitoneOn                     ⟨hφ0, hφpi⟩ ⟨(lt_trans hα_pos hα_lt_β).le, hβ_lt_pi.le⟩ hφ.2
    have hsin2 : δ ≤ 𝒢        φ ^ 2 := by
      have hcs := 𝔡                      φ
      have hprod : (𝒜        φ - (1 - δ)) * (𝒜        φ + (1 - δ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hsq : 𝒜        φ ^ 2 ≤ (1 - δ) ^ 2 := by linarith
      have hd2 : (1 - δ) ^ 2 ≤ 1 - δ := by
        have : δ * (δ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ0.le (by linarith)
        linarith
      linarith
    have hcθ : Continuous (fun θ : ℝ => h (kern φ θ)) :=
      hh.comp (by unfold kern; fun_prop)
    have hθ_sub : ∫ θ in (-α)..α, h (kern φ θ) ≤ ∫ θ in (-Real.pi)..Real.pi, h (kern φ θ) :=
      intervalIntegral_mono_subinterval hcθ (fun θ => hnn _) (by linarith) hα_lt_pi.le
    have hθ_nn : 0 ≤ ∫ θ in (-α)..α, h (kern φ θ) :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ => hnn _
    calc
      δ * ∫ θ in (-α)..α, h (kern φ θ)
        ≤ 𝒢        φ ^ 2 * ∫ θ in (-α)..α, h (kern φ θ) :=
          mul_le_mul_of_nonneg_right hsin2 hθ_nn
      _ ≤ 𝒢        φ ^ 2 * ∫ θ in (-Real.pi)..Real.pi, h (kern φ θ) :=
          mul_le_mul_of_nonneg_left hθ_sub (sq_nonneg _)
      _ = (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 := mul_comm _ _
  have hswap := exp2D_swap_rect hα_pos hα_lt_β hh
  have hstep4 : ∀ θ ∈ Set.Icc (-α) α,
      (1 / 12 : ℝ) * ∫ x in (2 * ε)..(9 - 2 * ε), h x ≤ ∫ φ in α..β, h (kern φ θ) :=
    fun _ hθ => exp2D_step4_lower hδ0 hδ_lt hε_eq hα_cos hβ_cos hα_pos hα_lt_β hβ_lt_pi hh hnn hθ
  have hφ_cont : Continuous (fun θ : ℝ => ∫ φ in α..β, h (kern φ θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => h (kern φ θ))
      (by show Continuous (fun p : ℝ × ℝ => h (kern p.2 p.1)); exact hh.comp (by unfold kern; fun_prop)) α β
  have hstep5 :
      (2 * α) * ((1 / 12 : ℝ) * ∫ x in (2 * ε)..(9 - 2 * ε), h x) ≤
      ∫ θ in (-α)..α, (∫ φ in α..β, h (kern φ θ)) := by
    have hconst : ∫ _θ in (-α)..α, ((1 / 12 : ℝ) * ∫ x in (2 * ε)..(9 - 2 * ε), h x) =
        (2 * α) * ((1 / 12 : ℝ) * ∫ x in (2 * ε)..(9 - 2 * ε), h x) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hφ_cont.intervalIntegrable _ _) hstep4
  unfold exp2D
  have hpi2 : 0 < (1 : ℝ) / Real.pi ^ 2 := by positivity
  have hcomb : δ * ((2 * α) * ((1 / 12 : ℝ) * ∫ x in (2 * ε)..(9 - 2 * ε), h x)) ≤
      ∫ φ in (0 : ℝ)..Real.pi, (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 := by
    calc
      δ * ((2 * α) * ((1 / 12 : ℝ) * ∫ x in (2 * ε)..(9 - 2 * ε), h x))
        ≤ δ * ∫ θ in (-α)..α, (∫ φ in α..β, h (kern φ θ)) :=
          mul_le_mul_of_nonneg_left hstep5 hδ0.le
      _ = δ * ∫ φ in α..β, (∫ θ in (-α)..α, h (kern φ θ)) := by rw [hswap]
      _ ≤ ∫ φ in α..β, (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 := hstep2
      _ ≤ ∫ φ in (0 : ℝ)..Real.pi,
            (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 := hstep1
  have hmul := mul_le_mul_of_nonneg_left hcomb hpi2.le
  calc
    δ * α / (6 * Real.pi ^ 2) * ∫ x in (2 * ε)..(9 - 2 * ε), h x
      = (1 / Real.pi ^ 2) * (δ * ((2 * α) * ((1 / 12 : ℝ) * ∫ x in (2 * ε)..(9 - 2 * ε), h x))) := by
        ring
    _ ≤ (1 / Real.pi ^ 2) *
          ∫ φ in (0 : ℝ)..Real.pi, (∫ θ in (-Real.pi)..Real.pi, h (kern φ θ)) * 𝒢        φ ^ 2 := hmul

private lemma exp2D_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ h : ℝ → ℝ, Continuous h → (∀ x, 0 ≤ h x) →
      C * ∫ x in (2 * ε)..(9 - 2 * ε), h x ≤ exp2D h := by
  let δ : ℝ := ε / 8
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 / 8 := by dsimp [δ]; linarith
  have hε_eq : ε = 8 * δ := by dsimp [δ]; ring
  let α : ℝ := 𝕕           (1 - δ)
  let β : ℝ := 𝕕           (-1 / 2 + δ)
  have hα_cos : 𝒜        α = 1 - δ := 𝔸               (by linarith) (by linarith)
  have hβ_cos : 𝒜        β = -1 / 2 + δ := 𝔸               (by linarith) (by linarith)
  have hα_pos : 0 < α := by dsimp [α]; rw [ġ              ]; linarith
  have hα_lt_β : α < β := ģ                     (by linarith) (by linarith) (by linarith)
  have hβ_lt_pi : β < Real.pi := by dsimp [β]; rw [Ģ                ]; linarith
  exact ⟨δ * α / (6 * Real.pi ^ 2), by positivity, fun h hh hnn =>
    exp2D_lower_bound_aux hδ0 hδ_lt hε_eq hα_cos hβ_cos hα_pos hα_lt_β hβ_lt_pi hh hnn⟩

private lemma a_seq_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K > 0, ∀ n : ℕ,
      K ^ (n + 1) * ((9 : ℝ) / 4 - ε) ^ (n * (n + 1)) ≤ (a_seq n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exp2D_lower_bound hε0 hε1
  set L : ℝ := 9 - 4 * ε
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hab : 2 * ε < 9 - 2 * ε := by linarith
  have hL_eq : (9 - 2 * ε) - 2 * ε = L := by dsimp [L]; ring
  have hL4 : L / 4 = (9 : ℝ) / 4 - ε := by dsimp [L]; ring
  set K : ℝ := C * (Real.pi * L / 4)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK_pos, fun n => ?_⟩
  rw [← Hmat_det_eq n]
  let c : ℕ → ℝ := fun k => K * ((9 : ℝ) / 4 - ε) ^ (2 * k)
  have hc_pos : ∀ k, 0 < c k := fun k => by
    dsimp [c]
    have : 0 < (9 : ℝ) / 4 - ε := by linarith
    positivity
  have hc : ∀ k (q : Polynomial ℝ), q.natDegree = k → q.leadingCoeff = 1 →
      c k ≤ exp2D (fun x => (q.eval x) ^ 2) := by
    intro k q hdeg hmon
    have h1 := monic_L2_lower_interval hab k q hdeg hmon
    rw [hL_eq, hL4] at h1
    have h2 := hC (fun x => (q.eval x) ^ 2) ((continuous_poly_eval q).pow 2) (fun x => sq_nonneg _)
    calc
      c k = C * ((Real.pi * L / 4) * ((9 : ℝ) / 4 - ε) ^ (2 * k)) := by dsimp [c, K]; ring
      _ ≤ C * ∫ x in (2 * ε)..(9 - 2 * ε), (q.eval x) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ ≤ exp2D (fun x => (q.eval x) ^ 2) := h2
  have hprod : ∏ k ∈ 𝒞            (n + 1), c k =
      K ^ (n + 1) * ((9 : ℝ) / 4 - ε) ^ (n * (n + 1)) := by
    dsimp [c]
    rw [𝔖                      , 𝕠                , 𝕢                ]
    congr 1
    have hsum : ∑ k ∈ 𝒞            (n + 1), 2 * k = n * (n + 1) := by
      rw [← 𝓂             ]
      have := 𝔷                           (n + 1)
      simpa [mul_comm] using this
    rw [← hsum]
    clear * -
    induction n with
    | zero => simp
    | succ m ih =>
      rw [𝔚                     , 𝓧                    , pow_add, ih]
  rw [← hprod]
  exact prod_le_Hmat_det c hc_pos hc n

/-! ### Section 6: Positivity and Limit Theorems -/

theorem part2_pos (n : ℕ) : 0 < a_seq n := by
  obtain ⟨K, hK_pos, hK⟩ := a_seq_lower_bound (ε := 1 / 2) (by norm_num) (by norm_num)
  have hposR : (0 : ℝ) < (a_seq n : ℝ) := by
    have h1 := hK n
    have h2 : (0 : ℝ) < K ^ (n + 1) * ((9 : ℝ) / 4 - 1 / 2) ^ (n * (n + 1)) := by positivity
    linarith
  exact_mod_cast hposR

private lemma tendsto_bound_rpow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun n : ℕ => (A ^ (n + 1) * B ^ (n * (n + 1))) ^ ((1 : ℝ) / (n : ℝ) ^ 2))
      atTop (𝓝 B) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hinv2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      have := hinv.mul hinv
      simpa [sq, one_div] using this
    have hsum : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (0 + 0)) :=
      hinv.add hinv2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [𝓬                          1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    field_simp [hnR]
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hsum : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [𝓬                          1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by positivity
    field_simp [hnR]
  have hA_lim : Tendsto (fun n : ℕ => A ^ (((n : ℝ) + 1) / (n : ℝ) ^ 2)) atTop (𝓝 (A ^ (0 : ℝ))) :=
    (ContinuousAt.tendsto (𝕁                            hA.ne')).comp h1
  have hB_lim : Tendsto (fun n : ℕ => B ^ (((n : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) ^ 2)) atTop (𝓝 (B ^ (1 : ℝ))) :=
    (ContinuousAt.tendsto (𝕁                            hB.ne')).comp h2
  have hprod := hA_lim.mul hB_lim
  rw [Ę             , ę            , one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [𝓬                          1] with n hn
  rw [ě             (by positivity) (by positivity),
    ← 𝕰                 A (n + 1), ← 𝕰                 B (n * (n + 1)),
    ← 𝕿             hA.le, ← 𝕿             hB.le]
  push_cast
  simp [div_eq_mul_inv]

theorem part2_limit :
    Tendsto (fun n : ℕ => (a_seq n : ℝ) ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 (9 / 4)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min (δ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨K, hK_pos, hK⟩ := a_seq_lower_bound hε0 hε1
  have hup := tendsto_bound_rpow (A := 4) (B := (9 : ℝ) / 4) (by norm_num) (by norm_num)
  have hlo := tendsto_bound_rpow (A := K) (B := (9 : ℝ) / 4 - ε) hK_pos (by linarith)
  have hev_up : ∀ᶠ n : ℕ in atTop,
      (4 ^ (n + 1) * ((9 : ℝ) / 4) ^ (n * (n + 1))) ^ ((1 : ℝ) / (n : ℝ) ^ 2) <
        (9 : ℝ) / 4 + δ :=
    hup.eventually (Iio_mem_nhds (by linarith))
  have hev_lo : ∀ᶠ n : ℕ in atTop,
      (9 : ℝ) / 4 - δ <
        (K ^ (n + 1) * ((9 : ℝ) / 4 - ε) ^ (n * (n + 1))) ^ ((1 : ℝ) / (n : ℝ) ^ 2) :=
    hlo.eventually (Ioi_mem_nhds (by linarith))
  have hev := (hev_up.and hev_lo).and (𝓬                          1)
  rw [ĕ                      ] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, hn1⟩ := hN n hn
  have hpos : (0 : ℝ) < (a_seq n : ℝ) := by exact_mod_cast part2_pos n
  have hexp_nn : 0 ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by positivity
  have hle_up : (a_seq n : ℝ) ^ ((1 : ℝ) / (n : ℝ) ^ 2) ≤
      (4 ^ (n + 1) * ((9 : ℝ) / 4) ^ (n * (n + 1))) ^ ((1 : ℝ) / (n : ℝ) ^ 2) :=
    𝕱                 hpos.le (a_seq_upper_bound n) hexp_nn
  have hge_lo : (K ^ (n + 1) * ((9 : ℝ) / 4 - ε) ^ (n * (n + 1))) ^ ((1 : ℝ) / (n : ℝ) ^ 2) ≤
      (a_seq n : ℝ) ^ ((1 : ℝ) / (n : ℝ) ^ 2) :=
    𝕱                 (by
      have : (0 : ℝ) < (9 : ℝ) / 4 - ε := by linarith
      positivity) (hK n) hexp_nn
  rw [Ĝ           , abs_lt]
  constructor <;> linarith

end OMA_A228456_Part2

theorem OMA.solution : type_of% @OMA.S_oeis_a228456.main :=
  ⟨fun n =>
    ⟨OMA_A228456_Part2.part2_pos n,
     (OMA_A228456_Part1.part1_main n).1,
     (OMA_A228456_Part1.part1_main n).2⟩,
   OMA_A228456_Part2.part2_limit⟩
