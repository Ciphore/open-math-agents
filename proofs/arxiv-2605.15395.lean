import OMAStatements.S_arxiv_2605_15395
open Complex renaming ofReal → 𝓯,ofRealHom → 𝕃,ofReal_zero → 𝕸,ofReal_re → 𝕹,ofReal_neg → 𝕺,neg_re → 𝕻
open ENNReal renaming ofReal → 𝓨,toReal_ofReal → 𝔈,ofReal_lt_top → 𝔲,ofReal_one → 𝕀
open Filter renaming Tendsto → 𝕜,atTop → 𝕝,tendsto_atTop → Ē,eventually_atTop → ē
open Filter.Eventually renaming of_forall → 𝒾
open Finset renaming mem_erase → 𝒢,mem_univ → 𝒦,univ → 𝒪,sum_congr → 𝒰,mem_filter → 𝒲,add_sum_erase → 𝒳,sum_eq_single → 𝒷,mem_subtype → 𝓖,mem_powerset → 𝓙,sum_apply → 𝓜,mem_insert → 𝓦,sum_mul → 𝓪,prod_insert → 𝓭,prod_ne_zero_iff → 𝓮,mul_sum → 𝓰,sup_le → 𝓵,sum_bij → 𝓻,mem_map → 𝓼,sum_eq_zero → 𝓾,mem_insert_self → 𝔅,sum_le_sum_of_subset_of_nonneg → 𝔒,prod_eq_zero → 𝔙,subset_univ → 𝔛,sum_neg_distrib → 𝔱,sum_const_zero → 𝔴,mul_prod_erase → 𝔵,single_le_sum → 𝔶,prod_coe_sort → 𝔷,mem_singleton → 𝔸,notMem_empty → 𝔹,induction_on → 𝔾,sum_nonneg → 𝕌,sum_filter → 𝕍,prod_empty → 𝕎,prod_congr → 𝕏,mem_compl → 𝕔,sum_union → 𝖍,sum_subset → 𝖎,sum_sub_distrib → 𝖏,sum_singleton → 𝖐,sum_pair → 𝖑,sum_ite_eq' → 𝖒,sum_image → 𝖓,sum_eq_zero_iff_of_nonneg → 𝖔,sum_comm → 𝖕,sum_coe_sort → 𝖖,sum_add_distrib → 𝖗,subset_insert → 𝖘,ssubset_iff_subset_ne → 𝖙,prod_subset → 𝖚,prod_singleton → 𝖛,prod_map → 𝖜,prod_eq_zero_iff → 𝖝,prod_eq_one → 𝖞,prod_bij → 𝖟,powerset_univ → Ā,powerset_insert → ā,powerset_empty → Ă,one_le_card → ă,not_subset → Ą,mem_insert_of_mem → ą,mem_image → Ć,insert_subset_insert → ć,exists_max_image → Ĉ,erase_subset_erase → ĉ,empty_subset → Ċ,disjoint_left → ċ,card_lt_card → Č,card_insert_of_notMem → č,card_eq_zero → Ď,card_eq_succ → ď,card_bij → Đ,abs_sum_le_sum_abs → đ
open Fintype renaming sum_sum_type → 𝓃,sum_prod_type → 𝔇,equivFinOfCardEq → 𝔯,card_coe → 𝕊
open Function renaming comp_apply → 𝓍
open Function.Embedding renaming coeFn_mk → 𝓘
open Matrix renaming fromBlocks → 𝒩,diagonal → 𝒯,mulVec → 𝒱,mul_nonsing_inv → 𝒴,fromBlocks_multiply → 𝒵,det_submatrix_equiv_self → 𝒸,vecMul → 𝒻,submatrix_apply → 𝒽,one_apply → 𝒿,mulVec_mulVec → 𝓀,vecMulVec → 𝓂,of_apply → 𝓅,smul_apply → 𝓆,diagonal_apply → 𝓇,mul_assoc → 𝓊,inv_eq_right_inv → 𝓋,vecMulVec_apply → 𝓎,add_apply → 𝓏,det_one → 𝓑,mul_apply → 𝓓,mul_one → 𝓔,one_mulVec → 𝓗,of → 𝓚,sub_apply → 𝓛,det_mul → 𝓩,sum_apply → 𝓫,nonsing_inv_mul → 𝓱,exists_mulVec_eq_zero_iff → 𝓳,neg_apply → 𝓴,one_mul → 𝓺,smul_mulVec → 𝓽,map_apply → 𝔂,charpoly_monic → 𝔊,cons_val_zero → 𝔏,updateRow_ne → 𝔖,one_apply_eq → 𝔗,cons_val_one → 𝔘,det_of_isUpperTriangular → 𝔣,mul_smul → 𝔥,cons_val → 𝔦,sub_mul → 𝔫,mul_sub → 𝔬,inv_def → 𝔭,dotProduct_mulVec → 𝔰,det → 𝕁,mulVec_smul → 𝕂,neg_mulVec → 𝕄,add_mulVec → 𝕆,zero_mul → 𝕖,mul_zero → 𝕗,neg_mul → 𝕘,mul_neg → 𝕙,mul_add → 𝕚,det_neg → 𝕛,zero_mulVec → 𝕼,zero_apply → 𝕽,vecMul_vecMul → 𝕾,vecMul_one → 𝕿,updateRow_self → 𝖀,updateRow_eq_self → 𝖁,sum_mul → 𝖂,sub_mulVec → 𝖃,smul_mul → 𝖄,scalar_apply → 𝖅,ofNat_apply → 𝖆,mul_sum → 𝖇,fromBlocks_toBlocks → 𝖈,diagonal_zero → 𝖉,det_updateRow_smul → 𝖊,det_updateRow_add → 𝖋,charmatrix → 𝖌
open MeasureTheory renaming integral_const_mul → 𝓉,withDensity_apply → 𝓬,ofReal_integral_eq_lintegral_ofReal → 𝓸,integral_Ici_eq_integral_Ioi → 𝔀,integral_add_right_eq_self → 𝔁,integrable_prod_iff' → 𝔉,integral_indicator → 𝔎,integral_prod_mul → 𝔐,integral_congr_ae → 𝔑,integral_prod → 𝔞,ae_map_iff → 𝔢,setLIntegral_congr_fun → 𝕟,measurePreserving_eval → 𝕠,integral_prod_symm → 𝕡,integral_mul_const → 𝕢,integral_map → 𝕣,integral_fintype_prod_eq_prod → 𝕤,integrable_indicator_iff → 𝕥,ae_iff → 𝕦,ae_all_iff → 𝕧,Ioi_ae_eq_Ici → 𝕨,IntegrableOn → 𝕩
open MeasureTheory.Measure renaming restrict_univ → 𝓿,restrict_congr_set → 𝕐,quasiMeasurePreserving_snd → 𝕒
open MvPolynomial renaming eval → 𝒜,C → 𝒞,X → 𝒥,mem_support_iff → 𝒶,coeff_homogeneousComponent → 𝒹,isHomogeneous_C → 𝓈,homogeneousComponent_eq_zero → 𝓌,isHomogeneous_X → 𝓐,le_totalDegree → 𝓒,totalDegree_mul → 𝓠,totalDegree_add → 𝓢,eval_C → 𝓧,support_nonempty → 𝓲,coeff → 𝓶,totalDegree_C → 𝓷,totalDegree_zero → 𝔚,continuous_eval → 𝔜,eval_monomial → 𝔡,coeff_mul → 𝔧,monomial → 𝔨,totalDegree_finsetSum → 𝕬,totalDegree_finsetProd → 𝕭,totalDegree → 𝕮,induction_on' → 𝕯,funext_set → 𝕰,ext → 𝕱,eval_X → 𝕲
open MvPolynomial.IsHomogeneous renaming sum → 𝓥,prod → 𝔳
open Nat renaming zero_le → 𝔪,pos_of_ne_zero → 𝕕
open Polynomial renaming continuous → 𝔃,IsRoot → 𝔔,eval → 𝔟,evalRingHom → 𝔮,tendsto_atTop_of_leadingCoeff_nonneg → 𝕳,eq_one_of_monic_natDegree_zero → 𝕴,degree_eq_natDegree → 𝕵,coe_evalRingHom → 𝕶
open Real renaming exp → 𝒬,sqrt → 𝓁,exp_add → 𝓣,exp_pos → 𝓹,norm_eq_abs → 𝔄,sqrt_nonneg → 𝔤,mul_self_sqrt → 𝕓,sqrt_sq → Ĕ,sqrt_pos → ĕ,sqrt_mul → Ė,sqrt_div → ė,sq_sqrt → Ę,exp_zero → ę,exp_sum → Ě,exp_le_one_iff → ě
open Ring renaming inverse_eq_inv' → 𝔓
open Set renaming mem_Ici → 𝔩,indicator → 𝕞,univ → 𝕷


/-!
# Proof of arXiv:2605.15395 — Equivalence and Separation for Multivariate Matrix-Exponential and Phase-Type Distribution Classes

Complete formalization of Oscar Peralta's results:
1. Self-contained multivariate Fornasini–Marchesini realization + `lem-input-one` + `lem-diag` + `lem-invert`
   proving `MVME_n = MME*_n` (Theorem 3.4 & Remark 2.4).
2. M-matrix principal minor positivity + diagonal-shift determinant expansion + `MvPolynomial` UFD leading-form
   factorization proving the `MPH*_n` factorization criterion (Theorem 4.2).
3. Explicit `2 × 2` Wishart trace law tensored with `Exp(1)` marginals proving `MPH*_n ⊂neq MVPH_n` for all `n ≥ 3`
   (Theorems 4.4, 4.5, and Corollary 4.6).
-/

namespace OMA.P_arxiv_2605_15395

open OMA.S_arxiv_2605_15395
open Matrix MvPolynomial MeasureTheory Polynomial

/-! ### Section 1: Characteristic Polynomial Evaluation, Hurwitz Stability, and M-Matrix Principal Minors -/

private lemma eval_charpoly_eq_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (x : R) :
    𝔟               x M.charpoly = (x • (1 : Matrix ι ι R) - M).det := by
  have hmap := RingHom.map_det (𝔮                      x) M.charmatrix
  change 𝔟               x M.charpoly = (M.charmatrix.map (𝔮                      x)).det at hmap
  rw [hmap]
  congr 1
  ext i j
  simp only [𝔂               , 𝖌                , 𝓛               , 𝖅                  ,
    𝓇                    , 𝓆                , 𝒿               , smul_eq_mul,
    𝕶                         ]
  split_ifs <;> simp

private lemma hurwitz_det_ne_zero {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ} (hH : IsHurwitzStable T) :
    T.det ≠ 0 := by
  intro h0
  have hdetc : (T.map 𝓯             ).det = (T.det : ℂ) := (RingHom.map_det 𝕃                 T).symm
  have hroot : (T.map 𝓯             ).charpoly.IsRoot 0 := by
    rw [𝔔                , eval_charpoly_eq_det, zero_smul, zero_sub, 𝕛             ,
        hdetc, h0, 𝕸                  , mul_zero]
  have hlt := hH 0 hroot
  simp at hlt

private lemma hurwitz_neg_det_ne_zero {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ} (hH : IsHurwitzStable T) :
    (-T).det ≠ 0 := by
  rw [𝕛             ]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hurwitz_det_ne_zero hH)

private lemma transient_principal_det_ne_zero {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsTransientSubgenerator T) (S : Finset (Fin m)) :
    ((-T).submatrix (Subtype.val : { i : Fin m // i ∈ S } → Fin m) Subtype.val).det ≠ 0 := by
  classical
  rcases hT with ⟨hH, hdiag, hoff, hrow⟩
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := 𝓳.mpr                                hdet0
  -- Extend `|v|` by zero outside `S`.
  let w : Fin m → ℝ := fun i => if hi : i ∈ S then |v ⟨i, hi⟩| else 0
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i => by dsimp [w]; split_ifs; exact abs_nonneg _; exact le_rfl
  have hw_ne : ∃ i, 0 < w i := by
    have : ∃ x : { i : Fin m // i ∈ S }, v x ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    obtain ⟨⟨i, hi⟩, hvi⟩ := this
    exact ⟨i, by simp only [w, dif_pos hi]; exact abs_pos.mpr hvi⟩
  -- `(T.mulVec w) i ≥ 0` for all `i : Fin m`.
  have hTw_nonneg : ∀ i : Fin m, 0 ≤ (T.mulVec w) i := by
    intro i
    by_cases hi : i ∈ S
    · have hrow_v := congrFun hv0 ⟨i, hi⟩
      simp only [𝒱            , dotProduct, 𝒽                     , 𝓴               , Pi.zero_apply] at hrow_v
      have hsplit := 𝒳                    (s := (𝒪           : Finset { j : Fin m // j ∈ S }))
        (f := fun j => -T i j.val * v j) (𝒦               ⟨i, hi⟩)
      rw [hrow_v] at hsplit
      have hdiag_eq : (-T i i) * v ⟨i, hi⟩ = ∑ j ∈ 𝒪.erase           ⟨i, hi⟩, T i j.val * v j := by
        have : -T i i * v ⟨i, hi⟩ + ∑ x ∈ 𝒪.erase           ⟨i, hi⟩, -T i x.val * v x = 0 := hsplit
        have hneg : ∑ x ∈ 𝒪.erase           ⟨i, hi⟩, -T i x.val * v x =
            -(∑ x ∈ 𝒪.erase           ⟨i, hi⟩, T i x.val * v x) := by
          rw [← 𝔱                     ]; refine 𝒰                rfl fun x _ => by ring
        linarith
      have hle : (-T i i) * |v ⟨i, hi⟩| ≤ ∑ j ∈ 𝒪.erase           ⟨i, hi⟩, T i j.val * |v j| := by
        calc (-T i i) * |v ⟨i, hi⟩|
            = |(-T i i) * v ⟨i, hi⟩| := by rw [abs_mul, abs_of_pos (neg_pos.mpr (hdiag i))]
          _ = |∑ j ∈ 𝒪.erase           ⟨i, hi⟩, T i j.val * v j| := by rw [hdiag_eq]
          _ ≤ ∑ j ∈ 𝒪.erase           ⟨i, hi⟩, |T i j.val * v j| := đ                         _ _
          _ = ∑ j ∈ 𝒪.erase           ⟨i, hi⟩, T i j.val * |v j| := by
              refine 𝒰                rfl fun j hj => ?_
              have hne : i ≠ j.val := fun h => (𝒢.mp                hj).1 (Subtype.ext h.symm)
              rw [abs_mul, abs_of_nonneg (hoff i j.val hne)]
      have hsum_eq : ∑ j ∈ 𝒪.erase           i, T i j * w j =
          ∑ j ∈ 𝒪.erase           ⟨i, hi⟩, T i j.val * |v j| := by
        have h1 : ∑ j ∈ 𝒪.erase           i, T i j * w j =
            ∑ j ∈ (𝒪.erase           i).filter (· ∈ S), T i j * w j := by
          rw [𝕍                ]
          refine 𝒰                rfl fun j _ => ?_
          by_cases hj : j ∈ S
          · rw [if_pos hj]
          · rw [if_neg hj]; simp [w, hj]
        rw [h1]
        refine 𝓻              (fun j hj => ⟨j, (𝒲.mp                 hj).2⟩) ?_ ?_ ?_ ?_
        · intro j hj; exact 𝒢.mpr                ⟨fun h => (𝒢.mp                (𝒲.mp                 hj).1).1 (congrArg Subtype.val h), 𝒦               _⟩
        · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
        · intro j hj; exact ⟨j.val, 𝒲.mpr                 ⟨𝒢.mpr                ⟨fun h => (𝒢.mp                hj).1 (Subtype.ext h), 𝒦               _⟩, j.prop⟩, Subtype.ext rfl⟩
        · intro j hj; simp [w, (𝒲.mp                 hj).2]
      have hmul : (T.mulVec w) i = T i i * w i + ∑ j ∈ 𝒪.erase           i, T i j * w j := by
        simp only [𝒱            , dotProduct]; rw [← 𝒳                    _ _ (𝒦               i)]
      rw [hmul, hsum_eq]
      have hwi : w i = |v ⟨i, hi⟩| := dif_pos hi
      rw [hwi]; linarith
    · have hwi0 : w i = 0 := dif_neg hi
      have hmul : (T.mulVec w) i = T i i * w i + ∑ j ∈ 𝒪.erase           i, T i j * w j := by
        simp only [𝒱            , dotProduct]; rw [← 𝒳                    _ _ (𝒦               i)]
      rw [hmul, hwi0, mul_zero, zero_add]
      exact 𝕌                 fun j hj =>
        mul_nonneg (hoff i j (𝒢.mp                hj).1.symm) (hw_nonneg j)
  -- Take `M = max_i w i > 0` and `K = {i | w i = M}` (nonempty).
  obtain ⟨i0, hi0_pos⟩ := hw_ne
  obtain ⟨imax, _, himax⟩ := Ĉ                       (𝒪           : Finset (Fin m)) w ⟨i0, 𝒦               i0⟩
  set M := w imax
  have hM_pos : 0 < M := lt_of_lt_of_le hi0_pos (himax i0 (𝒦               i0))
  let K : Finset (Fin m) := 𝒪.filter           fun i => w i = M
  have hKne : K.Nonempty := ⟨imax, 𝒲.mpr                 ⟨𝒦               _, rfl⟩⟩
  -- For every `i ∈ K`, `∑ j, T i j = 0` and `∀ j ∉ K, T i j = 0`.
  have hK_prop : ∀ i ∈ K, (∑ j : Fin m, T i j = 0) ∧ (∀ j, j ∉ K → T i j = 0) := by
    intro i hiK
    have hwi : w i = M := (𝒲.mp                 hiK).2
    have hge0 : 0 ≤ (T.mulVec w) i := hTw_nonneg i
    have hdiff_nonneg : ∀ j ∈ 𝒪.erase           i, 0 ≤ T i j * (M - w j) := fun j hj =>
      mul_nonneg (hoff i j (𝒢.mp                hj).1.symm) (sub_nonneg.mpr (himax j (𝒦               j)))
    have hsum_id : (∑ j : Fin m, T i j) * M - (T.mulVec w) i =
        ∑ j ∈ 𝒪.erase           i, T i j * (M - w j) := by
      simp only [𝒱            , dotProduct]
      rw [← 𝒳                    _ _ (𝒦               i),
          ← 𝒳                    (f := fun j => T i j * w j) _ (𝒦               i),
          hwi, add_mul, 𝓪             ]
      rw [show T i i * M + ∑ j ∈ 𝒪.erase           i, T i j * M -
            (T i i * M + ∑ j ∈ 𝒪.erase           i, T i j * w j) =
            ∑ j ∈ 𝒪.erase           i, (T i j * M - T i j * w j) by
          rw [𝖏                     ]; ring]
      refine 𝒰                rfl fun j _ => by ring
    have hrow_le : (∑ j : Fin m, T i j) * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hrow i) (le_of_lt hM_pos)
    have hsum_ge0 : 0 ≤ ∑ j ∈ 𝒪.erase           i, T i j * (M - w j) := 𝕌                 hdiff_nonneg
    have hsum0 : ∑ j ∈ 𝒪.erase           i, T i j * (M - w j) = 0 := by linarith
    have hrow0 : ∑ j : Fin m, T i j = 0 := by
      have : (∑ j : Fin m, T i j) * M = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hM_pos)
    refine ⟨hrow0, fun j hjK => ?_⟩
    have hji : j ≠ i := fun h => hjK (h ▸ hiK)
    have hj_in : j ∈ 𝒪.erase           i := 𝒢.mpr                ⟨hji, 𝒦               _⟩
    have hterm0 := (𝖔                                hdiff_nonneg).mp hsum0 j hj_in
    have hwj_lt : M - w j ≠ 0 := by
      intro h0
      exact hjK (𝒲.mpr                 ⟨𝒦               _, by linarith⟩)
    exact (mul_eq_zero.mp hterm0).resolve_right hwj_lt
  -- Reindex `Fin m ≃ {i // i ∈ K} ⊕ {i // i ∉ K}`: `T` is block lower-triangular with singular `K × K` block!
  let e : { i : Fin m // i ∈ K } ⊕ { i : Fin m // i ∉ K } ≃ Fin m :=
    (Equiv.sumCompl (· ∈ K))
  let B := T.submatrix e e
  have hdet_eq : B.det = T.det := 𝒸                               e T
  have hblock : Matrix.toBlocks₁₂ B = 0 := by
    ext i j
    simp only [B, Matrix.toBlocks₁₂, 𝒽                     , 𝕽                , 𝓅              , e, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    exact (hK_prop i.val i.prop).2 j.val j.prop
  have hdet_mul : B.det = (Matrix.toBlocks₁₁ B).det * (Matrix.toBlocks₂₂ B).det := by
    calc B.det = (𝒩                 (Matrix.toBlocks₁₁ B) (Matrix.toBlocks₁₂ B) (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B)).det := by
          rw [𝖈                         ]
      _ = (𝒩                 (Matrix.toBlocks₁₁ B) 0 (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B)).det := by
          rw [hblock]
      _ = (Matrix.toBlocks₁₁ B).det * (Matrix.toBlocks₂₂ B).det := Matrix.det_fromBlocks_zero₁₂ _ _ _
  have hdet11_zero : (Matrix.toBlocks₁₁ B).det = 0 := by
    apply 𝓳.mp                               
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h0
      obtain ⟨k, hk⟩ := hKne
      have := congrFun h0 ⟨k, hk⟩
      simp at this
    · ext i
      simp only [𝒱            , dotProduct, Matrix.toBlocks₁₁, 𝒽                     , 𝓅              ,
        B, e, Equiv.sumCompl_apply_inl, mul_one, Pi.zero_apply]
      have hfull := (hK_prop i.val i.prop).1
      have hsub : ∑ x : { j : Fin m // j ∈ K }, T i.val x.val = ∑ j ∈ K, T i.val j :=
        𝖖                   K (fun j => T i.val j)
      rw [hsub, ← hfull]
      rw [← 𝖎                 (𝔛                  K)]
      intro j _ hjK
      exact (hK_prop i.val i.prop).2 j hjK
  have hT0 : T.det = 0 := by rw [← hdet_eq, hdet_mul, hdet11_zero, zero_mul]
  exact hurwitz_det_ne_zero hH hT0

private lemma transient_principal_det_pos {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsTransientSubgenerator T) (S : Finset (Fin m)) :
    0 < ((-T).submatrix (Subtype.val : { i : Fin m // i ∈ S } → Fin m) Subtype.val).det := by
  let A : Matrix { i : Fin m // i ∈ S } { i : Fin m // i ∈ S } ℝ :=
    (-T).submatrix Subtype.val Subtype.val
  let I_S : Matrix { i : Fin m // i ∈ S } { i : Fin m // i ∈ S } ℝ := 1
  have hne0 : A.det ≠ 0 := transient_principal_det_ne_zero hT S
  -- Consider `f(t) = (t • 1 + A).det = Polynomial.eval t (-A).charpoly`.
  let f : ℝ → ℝ := fun t => 𝔟               t (-A).charpoly
  have hf_eq : ∀ t : ℝ, f t = (t • I_S + A).det := fun t => by
    simp only [f, I_S, eval_charpoly_eq_det, sub_neg_eq_add]
  have hf_ne : ∀ t : ℝ, 0 < t → f t ≠ 0 := fun t ht => by
    rw [hf_eq]
    refine det_ne_zero_of_sum_row_lt_diag fun i => ?_
    simp only [𝔄               ]
    have hdiag_t : (t • I_S + A) i i = t + (-T i.val i.val) := by
      simp only [I_S, A, 𝓏               , 𝓆                , 𝔗                  ,
        𝒽                     , 𝓴               , smul_eq_mul, mul_one]
    rw [hdiag_t, abs_of_pos (by linarith [hT.2.1 i.val])]
    have hsum_le : ∑ j ∈ 𝒪.erase           i, |(t • I_S + A) i j| ≤
        ∑ j ∈ 𝒪.erase           i.val, T i.val j := by
      have h1 : ∑ j ∈ 𝒪.erase           i, |(t • I_S + A) i j| =
          ∑ j ∈ 𝒪.erase           i, T i.val j.val := by
        refine 𝒰                rfl fun j hj => ?_
        have hne : i ≠ j := (𝒢.mp                hj).1.symm
        have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
        simp only [I_S, 𝓏               , 𝓆                , 𝒿               , if_neg hne, smul_zero,
          zero_add, A, 𝒽                     , 𝓴               , abs_neg,
          abs_of_nonneg (hT.2.2.1 i.val j.val hne')]
      rw [h1]
      have h2 : ∑ j ∈ 𝒪.erase           i, T i.val j.val =
          ∑ j ∈ S.erase i.val, T i.val j := by
        refine 𝓻              (fun j _ => j.val) ?_ ?_ ?_ ?_
        · intro j hj; exact 𝒢.mpr                ⟨fun h => (𝒢.mp                hj).1 (Subtype.ext h), j.prop⟩
        · intro j₁ _ j₂ _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (𝒢.mp                hj).2⟩, 𝒢.mpr                ⟨fun h => (𝒢.mp                hj).1 (congrArg Subtype.val h), 𝒦               _⟩, rfl⟩
        · intro _ _; rfl
      rw [h2]
      exact 𝔒                                     (ĉ                         _ (𝔛                  S))
        fun j hj _ => hT.2.2.1 i.val j (𝒢.mp                hj).1.symm
    have hrow_i := hT.2.2.2 i.val
    rw [← 𝒳                    _ _ (𝒦               i.val)] at hrow_i
    linarith
  -- For large `t > 0`, `f t > 0` because `(-A).charpoly` is monic.
  have hf_large : ∃ R : ℝ, 0 < R ∧ 0 < f R := by
    by_cases hdeg : (-A).charpoly.natDegree = 0
    · have hmon := 𝔊                     (-A)
      have h1 : (-A).charpoly = 1 := 𝕴                                         hmon hdeg
      exact ⟨1, zero_lt_one, by simp [f, h1]⟩
    · have htend : 𝕜              f 𝕝            𝕝            := by
        have hlc : 0 < (-A).charpoly.leadingCoeff := by rw [(𝔊                     (-A)).leadingCoeff]; exact zero_lt_one
        have hdeg_pos : 0 < (-A).charpoly.degree := by
          rw [𝕵                              (𝔊                     (-A)).ne_zero]
          exact_mod_cast 𝕕                  hdeg
        exact 𝕳                                               _ hdeg_pos (le_of_lt hlc)
      have hev := (Ē.mp                    htend) 1
      obtain ⟨R0, hR0⟩ := ē.mp                       hev
      exact ⟨max R0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), lt_of_lt_of_le zero_lt_one (hR0 _ (le_max_left _ _))⟩
  obtain ⟨R, hR_pos, hR_fpos⟩ := hf_large
  -- By IVT, `f t > 0` for all `t > 0`.
  have hf_pos : ∀ t : ℝ, 0 < t → 0 < f t := by
    intro t ht
    by_contra hle
    have hlt : f t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hf_ne t ht)
    by_cases htR : t ≤ R
    · have hmem : (0 : ℝ) ∈ Set.Icc (f t) (f R) := ⟨le_of_lt hlt, le_of_lt hR_fpos⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc htR (𝔃                     (-A).charpoly).continuousOn hmem
      exact hf_ne c (lt_of_lt_of_le ht hc.1) hfc
    · have hRt : R ≤ t := le_of_not_ge htR
      have hmem : (0 : ℝ) ∈ Set.Icc (f t) (f R) := ⟨le_of_lt hlt, le_of_lt hR_fpos⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hRt (𝔃                     (-A).charpoly).continuousOn hmem
      exact hf_ne c (lt_of_lt_of_le hR_pos hc.1) hfc
  -- By continuity at `t = 0`, `f 0 ≥ 0`; since `f 0 = A.det ≠ 0`, `0 < A.det`.
  have hf0_nonneg : 0 ≤ f 0 := by
    have hcont : 𝕜              f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
      (𝔃                     (-A).charpoly).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => le_of_lt (hf_pos t ht))
  have hf0_eq : f 0 = A.det := by rw [hf_eq, zero_smul, zero_add]
  rw [hf0_eq] at hf0_nonneg
  exact lt_of_le_of_ne hf0_nonneg hne0.symm

/-! ### Section 2: Multivariate Fornasini–Marchesini Realization and `MVME_n = MME*_n` (Theorem 3.4) -/

/-- A function `f : (Fin n → ℝ) → ℝ` has a zero-at-origin Fornasini–Marchesini realization on an open
neighborhood of `0` if `f(s) = ηᵀ (I - ∑ s_j A_j)⁻¹ (∑ s_j c_j)`. -/
private def HasZeroFM {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (N : ℕ) (η : Fin N → ℝ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (c : Fin n → Fin N → ℝ)
    (U : Set (Fin n → ℝ)),
    IsOpen U ∧ (0 : Fin n → ℝ) ∈ U ∧
    ∀ s ∈ U,
      IsUnit (1 - ∑ j : Fin n, s j • A j).det ∧
      f s = dotProduct η ((1 - ∑ j : Fin n, s j • A j)⁻¹.mulVec (∑ j : Fin n, s j • c j))

private lemma hasZeroFM_zero (n : ℕ) : HasZeroFM (fun _ : Fin n → ℝ => (0 : ℝ)) :=
  ⟨1, 0, 0, 0, 𝕷       , isOpen_univ, trivial, fun _ _ => by simp⟩

private lemma submatrix_mul_submatrix {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (e : ι ≃ κ) (M N : Matrix ι ι R) :
    M.submatrix e.symm e.symm * N.submatrix e.symm e.symm = (M * N).submatrix e.symm e.symm := by
  ext x y
  simp only [𝓓               , 𝒽                     ]
  exact Equiv.sum_comp e.symm (fun k => M (e.symm x) k * N k (e.symm y))

private lemma hasZeroFM_var {n : ℕ} (k : Fin n) : HasZeroFM (fun s : Fin n → ℝ => s k) := by
  refine ⟨1, fun _ => 1, 0, fun j _ => if j = k then 1 else 0, 𝕷       , isOpen_univ, trivial, fun s _ => ?_⟩
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := 𝓋                       (𝓔              1)
  simp only [Pi.zero_apply, smul_zero, 𝔴                    , sub_zero, 𝓑             , isUnit_one,
    h1, 𝓗                , dotProduct, Fin.sum_univ_one, one_mul, true_and]
  rw [𝓜               , 𝒷                    k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact absurd (𝒦               k) hk

private lemma hasZeroFM_smul {n : ℕ} (r : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : HasZeroFM f) :
    HasZeroFM (fun s => r * f s) := by
  obtain ⟨N, η, A, c, U, hUo, hU0, hU⟩ := hf
  refine ⟨N, r • η, A, c, U, hUo, hU0, fun s hs => ?_⟩
  obtain ⟨hu, heq⟩ := hU s hs
  exact ⟨hu, by dsimp only; rw [heq, smul_dotProduct, smul_eq_mul]⟩

private lemma hasZeroFM_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : HasZeroFM f) (hg : HasZeroFM g) :
    HasZeroFM (fun s => f s + g s) := by
  obtain ⟨N₁, η₁, A₁, c₁, U₁, hU₁o, hU₁0, hU₁⟩ := hf
  obtain ⟨N₂, η₂, A₂, c₂, U₂, hU₂o, hU₂0, hU₂⟩ := hg
  let e : Fin N₁ ⊕ Fin N₂ ≃ Fin (N₁ + N₂) := finSumFinEquiv
  let η : Fin (N₁ + N₂) → ℝ := Sum.elim η₁ η₂ ∘ e.symm
  let A : Fin n → Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℝ := fun j =>
    (𝒩                 (A₁ j) 0 0 (A₂ j)).submatrix e.symm e.symm
  let c : Fin n → Fin (N₁ + N₂) → ℝ := fun j => Sum.elim (c₁ j) (c₂ j) ∘ e.symm
  refine ⟨N₁ + N₂, η, A, c, U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hU₁0, hU₂0⟩, fun s hs => ?_⟩
  obtain ⟨hu₁, hf_s⟩ := hU₁ s hs.1
  obtain ⟨hu₂, hg_s⟩ := hU₂ s hs.2
  let M₁ := 1 - ∑ j : Fin n, s j • A₁ j
  let M₂ := 1 - ∑ j : Fin n, s j • A₂ j
  let M := 1 - ∑ j : Fin n, s j • A j
  have hM_eq : M = (𝒩                 M₁ 0 0 M₂).submatrix e.symm e.symm := by
    ext p q
    obtain ⟨p', rfl⟩ := e.surjective p
    obtain ⟨q', rfl⟩ := e.surjective q
    cases p' <;> cases q' <;>
      simp [M, M₁, M₂, A, 𝓫               , 𝒿               , e.symm_apply_apply]
  have hdet : M.det = M₁.det * M₂.det := by
    rw [hM_eq, 𝒸                              , Matrix.det_fromBlocks_zero₁₂]
  have hu : IsUnit M.det := hdet ▸ hu₁.mul hu₂
  refine ⟨hu, ?_⟩
  have hinv : M⁻¹ = (𝒩                 M₁⁻¹ 0 0 M₂⁻¹).submatrix e.symm e.symm := by
    apply 𝓋                      
    rw [hM_eq, submatrix_mul_submatrix, 𝒵                         ]
    simp only [𝕗              , 𝕖              , add_zero, zero_add,
        𝒴                      M₁ hu₁, 𝒴                      M₂ hu₂]
    ext p q
    obtain ⟨p', rfl⟩ := e.surjective p
    obtain ⟨q', rfl⟩ := e.surjective q
    cases p' <;> cases q' <;> simp [𝒿               , e.symm_apply_apply]
  have hv : ∑ j : Fin n, s j • c j = Sum.elim (∑ j : Fin n, s j • c₁ j) (∑ j : Fin n, s j • c₂ j) ∘ e.symm := by
    ext p; obtain ⟨p', rfl⟩ := e.surjective p
    cases p' <;> simp [c, 𝓜               , e.symm_apply_apply]
  have hmv : M⁻¹.mulVec (∑ j : Fin n, s j • c j) =
      Sum.elim (M₁⁻¹.mulVec (∑ j : Fin n, s j • c₁ j)) (M₂⁻¹.mulVec (∑ j : Fin n, s j • c₂ j)) ∘ e.symm := by
    rw [hinv, hv]
    ext p; obtain ⟨p', rfl⟩ := e.surjective p
    simp only [𝒱            , dotProduct, 𝒽                     , 𝓍                  ]
    rw [← e.sum_comp]
    cases p' <;> simp [𝓃                   , e.symm_apply_apply, 𝒱            , dotProduct, 𝓜               ]
  dsimp only
  rw [show (1 - ∑ j : Fin n, s j • A j)⁻¹ = M⁻¹ from rfl, hmv, hf_s, hg_s]
  simp only [dotProduct, η, 𝓍                  ]
  rw [← e.sum_comp]
  simp [𝓃                   , e.symm_apply_apply, M₁, M₂]

private lemma hasZeroFM_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : HasZeroFM f) (hg : HasZeroFM g) :
    HasZeroFM (fun s => f s * g s) := by
  obtain ⟨N₁, η₁, A₁, c₁, U₁, hU₁o, hU₁0, hU₁⟩ := hf
  obtain ⟨N₂, η₂, A₂, c₂, U₂, hU₂o, hU₂0, hU₂⟩ := hg
  let e : Fin N₁ ⊕ Fin N₂ ≃ Fin (N₁ + N₂) := finSumFinEquiv
  let η : Fin (N₁ + N₂) → ℝ := Sum.elim η₁ (0 : Fin N₂ → ℝ) ∘ e.symm
  let A : Fin n → Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℝ := fun j =>
    (𝒩                 (A₁ j) (𝓂                (c₁ j) η₂) 0 (A₂ j)).submatrix e.symm e.symm
  let c : Fin n → Fin (N₁ + N₂) → ℝ := fun j => Sum.elim (0 : Fin N₁ → ℝ) (c₂ j) ∘ e.symm
  refine ⟨N₁ + N₂, η, A, c, U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hU₁0, hU₂0⟩, fun s hs => ?_⟩
  obtain ⟨hu₁, hf_s⟩ := hU₁ s hs.1
  obtain ⟨hu₂, hg_s⟩ := hU₂ s hs.2
  let M₁ := 1 - ∑ j : Fin n, s j • A₁ j
  let M₂ := 1 - ∑ j : Fin n, s j • A₂ j
  let v₁ := ∑ j : Fin n, s j • c₁ j
  let v₂ := ∑ j : Fin n, s j • c₂ j
  let B₁₂ : Matrix (Fin N₁) (Fin N₂) ℝ := -(𝓂                v₁ η₂)
  let M := 1 - ∑ j : Fin n, s j • A j
  have hM_eq : M = (𝒩                 M₁ B₁₂ 0 M₂).submatrix e.symm e.symm := by
    ext p q
    obtain ⟨p', rfl⟩ := e.surjective p
    obtain ⟨q', rfl⟩ := e.surjective q
    cases p' <;> cases q' <;>
      simp [M, M₁, M₂, B₁₂, v₁, A, 𝓫               , 𝒿               , 𝓎                     ,
        𝓜               , 𝓪             , e.symm_apply_apply, mul_assoc]
  have hdet : M.det = M₁.det * M₂.det := by
    rw [hM_eq, 𝒸                              , Matrix.det_fromBlocks_zero₂₁]
  have hu : IsUnit M.det := hdet ▸ hu₁.mul hu₂
  refine ⟨hu, ?_⟩
  let R : Matrix (Fin N₁) (Fin N₂) ℝ := -(M₁⁻¹ * B₁₂ * M₂⁻¹)
  have hinv : M⁻¹ = (𝒩                 M₁⁻¹ R 0 M₂⁻¹).submatrix e.symm e.symm := by
    apply 𝓋                      
    rw [hM_eq, submatrix_mul_submatrix, 𝒵                         ]
    simp only [𝕗              , 𝕖              , add_zero, zero_add,
        𝒴                      M₁ hu₁, 𝒴                      M₂ hu₂]
    have h12 : M₁ * R + B₁₂ * M₂⁻¹ = 0 := by
      dsimp only [R]
      rw [𝕙             , ← 𝓊               , ← 𝓊               , 𝒴                      M₁ hu₁, 𝓺             , neg_add_cancel]
    rw [h12]
    ext p q; obtain ⟨p', rfl⟩ := e.surjective p; obtain ⟨q', rfl⟩ := e.surjective q
    cases p' <;> cases q' <;> simp [𝒿               , e.symm_apply_apply]
  have hv : ∑ j : Fin n, s j • c j = Sum.elim (0 : Fin N₁ → ℝ) v₂ ∘ e.symm := by
    ext p; obtain ⟨p', rfl⟩ := e.surjective p
    cases p' <;> simp [c, v₂, 𝓜               , e.symm_apply_apply]
  have hmv : M⁻¹.mulVec (∑ j : Fin n, s j • c j) = Sum.elim (R.mulVec v₂) (M₂⁻¹.mulVec v₂) ∘ e.symm := by
    rw [hinv, hv]
    ext p; obtain ⟨p', rfl⟩ := e.surjective p
    simp only [𝒱            , dotProduct, 𝒽                     , 𝓍                  ]
    rw [← e.sum_comp]
    cases p' <;> simp [𝓃                   , e.symm_apply_apply, 𝒱            , dotProduct]
  dsimp only
  rw [show (1 - ∑ j : Fin n, s j • A j)⁻¹ = M⁻¹ from rfl, hmv, hf_s, hg_s]
  have hdot : dotProduct η (Sum.elim (R.mulVec v₂) (M₂⁻¹.mulVec v₂) ∘ e.symm) = dotProduct η₁ (R.mulVec v₂) := by
    simp only [dotProduct, η, 𝓍                  ]
    rw [← e.sum_comp]; simp [𝓃                   , e.symm_apply_apply]
  rw [hdot]
  have hR_mv : R.mulVec v₂ = dotProduct η₂ (M₂⁻¹.mulVec v₂) • M₁⁻¹.mulVec v₁ := by
    dsimp only [R, B₁₂]
    rw [𝕙             , 𝕘             , neg_neg, 𝓊               , ← 𝓀                   , ← 𝓀                   ]
    have hvmv : (𝓂                v₁ η₂).mulVec (M₂⁻¹.mulVec v₂) = dotProduct η₂ (M₂⁻¹.mulVec v₂) • v₁ := by
      ext i; simp only [𝒱            , dotProduct, 𝓎                     , Pi.smul_apply, smul_eq_mul]
      rw [𝓪             ]; refine 𝒰                rfl fun j _ => by ring
    rw [hvmv, 𝕂                 ]
  rw [hR_mv, dotProduct_smul, smul_eq_mul, mul_comm]

private lemma hasZeroFM_inv_sub {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : HasZeroFM f) :
    HasZeroFM (fun s => f s / (1 - f s)) := by
  obtain ⟨N, η, A, c, U, hUo, hU0, hU⟩ := hf
  let A' : Fin n → Matrix (Fin N) (Fin N) ℝ := fun j => A j + 𝓂                (c j) η
  -- `U' = U ∩ {s | 1 - f s ≠ 0}` is open and contains `0`.
  let g : (Fin n → ℝ) → ℝ := fun s => 1 - dotProduct η ((1 - ∑ j : Fin n, s j • A j)⁻¹.mulVec (∑ j : Fin n, s j • c j))
  have hg_cont : ContinuousOn g U := by
    change ContinuousOn (fun s : Fin n → ℝ => 1 - ∑ i : Fin N, η i * ∑ k : Fin N,
        ((1 - ∑ j : Fin n, s j • A j)⁻¹ i k * (∑ j : Fin n, s j • c j) k)) U
    refine continuousOn_const.sub ?_
    refine continuousOn_finsetSum 𝒪           fun i _ => continuousOn_const.mul ?_
    refine continuousOn_finsetSum 𝒪           fun k _ => ?_
    have hM_cont : Continuous (fun s : Fin n → ℝ => (1 : Matrix (Fin N) (Fin N) ℝ) - ∑ j : Fin n, s j • A j) :=
      continuous_const.sub (continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const)
    have hinv_cont : ContinuousOn (fun s : Fin n → ℝ => ((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ j : Fin n, s j • A j)⁻¹ i k) U := by
      have h1 : ∀ s ∈ U, ((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ j : Fin n, s j • A j)⁻¹ i k =
          ((1 - ∑ j : Fin n, s j • A j).det)⁻¹ * ((1 - ∑ j : Fin n, s j • A j).adjugate i k) := fun s _ => by
        rw [𝔭             , 𝓆                , smul_eq_mul, 𝔓                   ]
      refine ContinuousOn.congr ?_ h1
      refine ContinuousOn.mul ?_ ?_
      · exact (hM_cont.matrix_det.continuousOn).inv₀ fun s hs => (hU s hs).1.ne_zero
      · exact ((continuous_apply k).comp ((continuous_apply i).comp hM_cont.matrix_adjugate)).continuousOn
    exact hinv_cont.mul ((continuous_apply k).comp (continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const)).continuousOn
  let U' : Set (Fin n → ℝ) := U ∩ { s | g s ≠ 0 }
  have hU'o : IsOpen U' := by
    have : U' = U ∩ g ⁻¹' {0}ᶜ := rfl
    rw [this]
    exact hg_cont.isOpen_inter_preimage hUo isClosed_singleton.isOpen_compl
  have hU'0 : (0 : Fin n → ℝ) ∈ U' := by
    refine ⟨hU0, ?_⟩
    simp [g]
  refine ⟨N, η, A', c, U', hU'o, hU'0, fun s hs => ?_⟩
  obtain ⟨hu, hf_s⟩ := hU s hs.1
  have hgs : 1 - f s ≠ 0 := by
    have : g s = 1 - f s := by dsimp [g]; rw [hf_s]
    rw [← this]; exact hs.2
  let M := (1 : Matrix (Fin N) (Fin N) ℝ) - ∑ j : Fin n, s j • A j
  let v := ∑ j : Fin n, s j • c j
  let M' := (1 : Matrix (Fin N) (Fin N) ℝ) - ∑ j : Fin n, s j • A' j
  have hM'_eq : M' = M - 𝓂                v η := by
    ext i k
    simp only [M', M, A', v, 𝓛               , 𝓫               , 𝓆                , 𝓏               ,
      𝓎                     , 𝓜               , Pi.smul_apply, smul_eq_mul, mul_add,
      𝖗                     , 𝓪             , mul_assoc]
    ring
  let w := M⁻¹.mulVec v
  let B : Matrix (Fin N) (Fin N) ℝ := M⁻¹ + (1 - f s)⁻¹ • 𝓂                w (𝒻             η M⁻¹)
  have hM'B : M' * B = 1 := by
    rw [hM'_eq]
    dsimp only [B]
    rw [𝔫             , 𝕚             , 𝕚             , 𝒴                      M hu,
        𝔥              , 𝔥              ]
    have h1 : M * 𝓂                w (𝒻             η M⁻¹) = 𝓂                v (𝒻             η M⁻¹) := by
      ext i k
      simp only [𝓓               , 𝓎                     , w]
      have : ∑ x, M i x * (M⁻¹.mulVec v x * 𝒻             η M⁻¹ k) =
          (M.mulVec (M⁻¹.mulVec v)) i * 𝒻             η M⁻¹ k := by
        simp only [𝒱            , dotProduct, 𝓪             , mul_assoc]
      rw [this, 𝓀                   , 𝒴                      M hu, 𝓗                ]
    have h2 : 𝓂                v η * M⁻¹ = 𝓂                v (𝒻             η M⁻¹) := by
      ext i k
      simp only [𝓓               , 𝓎                     , 𝒻            , dotProduct, 𝓰             , mul_assoc]
    have h3 : 𝓂                v η * 𝓂                w (𝒻             η M⁻¹) =
        f s • 𝓂                v (𝒻             η M⁻¹) := by
      ext i k
      simp only [𝓓               , 𝓎                     , 𝓆                , smul_eq_mul]
      have : ∑ x, v i * η x * (w x * 𝒻             η M⁻¹ k) =
          dotProduct η w * (v i * 𝒻             η M⁻¹ k) := by
        simp only [dotProduct, 𝓪             ]
        refine 𝒰                rfl fun x _ => by ring
      rw [this, ← hf_s]
    rw [h1, h2, h3, smul_smul]
    ext i k
    simp only [𝓛               , 𝓏               , 𝓆                , 𝒿               , smul_eq_mul]
    field_simp [hgs]
    ring
  have hu' : IsUnit M'.det := by
    have h := congrArg 𝕁          hM'B
    rw [𝓩             , 𝓑             ] at h
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h
  have hinv' : M'⁻¹ = B := 𝓋                       hM'B
  refine ⟨hu', ?_⟩
  rw [show (1 - ∑ j : Fin n, s j • A' j)⁻¹ = M'⁻¹ from rfl, hinv']
  dsimp only [B]
  rw [𝕆                , 𝓽                 , dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hvm : (𝓂                w (𝒻             η M⁻¹)).mulVec v = f s • w := by
    ext i
    simp only [𝒱            , dotProduct, 𝓎                     , 𝒻            , Pi.smul_apply, smul_eq_mul]
    have hassoc : dotProduct (𝒻             η M⁻¹) v = dotProduct η w := by
      simp only [dotProduct, 𝒻            , w, 𝒱            , 𝓪             , 𝓰             ]
      rw [𝖕              ]
      refine 𝒰                rfl fun a _ => 𝒰                rfl fun b _ => by ring
    calc ∑ x, w i * 𝒻             η M⁻¹ x * v x
        = w i * dotProduct (𝒻             η M⁻¹) v := by simp only [dotProduct, 𝓰             , mul_assoc]
      _ = w i * dotProduct η w := by rw [hassoc]
      _ = f s * w i := by rw [← hf_s, mul_comm]
  rw [hvm, dotProduct_smul, smul_eq_mul, ← hf_s]
  field_simp [hgs]
  ring

private lemma hasZeroFM_poly {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    HasZeroFM (fun s => 𝒜                 s P - 𝒜                 0 P) := by
  induction P using 𝕯                          with
  | add p q hp hq =>
    have heq : (fun s => 𝒜                 s (p + q) - 𝒜                 0 (p + q)) =
        (fun s => (𝒜                 s p - 𝒜                 0 p) + (𝒜                 s q - 𝒜                 0 q)) := by
      ext s; simp; ring
    rw [heq]; exact hasZeroFM_add hp hq
  | monomial d r =>
    by_cases hd : d = 0
    · subst hd
      have heq : (fun s : Fin n → ℝ => 𝒜                 s (𝔨                     (0 : Fin n →₀ ℕ) r) -
            𝒜                 0 (𝔨                     (0 : Fin n →₀ ℕ) r)) = fun _ => 0 := by
        ext s; simp
      rw [heq]; exact hasZeroFM_zero n
    · have heval0 : 𝒜                 0 (monomial d r) = 0 := by
        rw [𝔡                         ]
        have hex : ∃ j : Fin n, d j ≠ 0 := by
          by_contra hall; push Not at hall; exact hd (Finsupp.ext hall)
        obtain ⟨j, hj⟩ := hex
        rw [Finsupp.prod, 𝔙                   (Finsupp.mem_support_iff.mpr hj) (zero_pow hj), mul_zero]
      have heq : (fun s : Fin n → ℝ => 𝒜                 s (monomial d r) - 𝒜                 0 (monomial d r)) =
          fun s => r * (d.prod fun j k => s j ^ k) := by
        ext s; rw [heval0, sub_zero, 𝔡                         ]
      rw [heq]
      apply hasZeroFM_smul
      -- Prove `HasZeroFM (fun s => d.prod fun j k => s j ^ k)` for `d ≠ 0` by induction on `d.sum (fun _ k => k)`.
      generalize hm : d.sum (fun _ k => k) = m
      have hm_pos : 0 < m := by
        rw [← hm]
        have hex : ∃ j : Fin n, d j ≠ 0 := by
          by_contra hall; push Not at hall; exact hd (Finsupp.ext hall)
        obtain ⟨j, hj⟩ := hex
        exact lt_of_lt_of_le (𝕕                  hj)
          (𝔶                    (fun _ _ => 𝔪           _) (Finsupp.mem_support_iff.mpr hj))
      clear hd r heval0 heq
      induction m generalizing d with
      | zero => omega
      | succ m ih =>
        obtain ⟨j0, hj0⟩ : ∃ j : Fin n, 0 < d j := by
          by_contra hall; push Not at hall
          have h0 : d = 0 := Finsupp.ext fun j => Nat.le_zero.mp (hall j)
          rw [h0] at hm; simp at hm
        by_cases hm0 : m = 0
        · subst hm0
          have hd_eq : d = Finsupp.single j0 1 := by
            have hdj0 : d j0 = 1 := by
              have hle := 𝔶                    (f := fun j => d j) (fun _ _ => 𝔪           _) (Finsupp.mem_support_iff.mpr (ne_of_gt hj0))
              change d j0 ≤ d.sum (fun _ k => k) at hle; omega
            ext j
            by_cases hjj : j = j0
            · subst hjj; simp only [Finsupp.single_eq_same]; exact hdj0
            · simp only [Finsupp.single_apply, if_neg (Ne.symm hjj)]
              by_contra hne
              have hsum : d j0 + d j ≤ d.sum (fun _ k => k) := by
                have hpair : ({j0, j} : Finset (Fin n)) ⊆ d.support := by
                  intro x hx; simp only [𝓦                , 𝔸                   ] at hx
                  rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr (by omega)
                calc d j0 + d j = ∑ x ∈ ({j0, j} : Finset (Fin n)), d x := (𝖑               (Ne.symm hjj)).symm
                  _ ≤ ∑ x ∈ d.support, d x := 𝔒                                     hpair fun _ _ _ => 𝔪           _
              omega
          have hprod : (fun s : Fin n → ℝ => d.prod fun j k => s j ^ k) = fun s => s j0 := by
            ext s; rw [hd_eq, Finsupp.prod_single_index (h := fun j k => s j ^ k) (pow_zero _), pow_one]
          rw [hprod]; exact hasZeroFM_var j0
        · let d' : Fin n →₀ ℕ := d - Finsupp.single j0 1
          have hd_eq : d = d' + Finsupp.single j0 1 := by
            ext j; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h
            · subst h; omega
            · omega
          have hsum' : d'.sum (fun _ k => k) = m := by
            have h1 : d.sum (fun _ k => k) = d'.sum (fun _ k => k) + (Finsupp.single j0 1).sum (fun _ k => k) := by
              rw [hd_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
            rw [Finsupp.sum_single_index rfl] at h1; omega
          have hprod : (fun s : Fin n → ℝ => d.prod fun j k => s j ^ k) =
              fun s => (d'.prod fun j k => s j ^ k) * s j0 := by
            ext s
            rw [hd_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
                Finsupp.prod_single_index (h := fun j k => s j ^ k) (pow_zero _), pow_one]
          rw [hprod]
          exact hasZeroFM_mul (ih d' hsum' (by omega)) (hasZeroFM_var j0)

private lemma hasZeroFM_rat {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) (hQ0 : 𝒜                 0 Q ≠ 0) :
    HasZeroFM (fun s => 𝒜                 s P / 𝒜                 s Q - 𝒜                 0 P / 𝒜                 0 Q) := by
  let P₀ : (Fin n → ℝ) → ℝ := fun s => 𝒜                 s P - 𝒜                 0 P
  let R₀ : (Fin n → ℝ) → ℝ := fun s => (-(𝒜                 0 Q)⁻¹) * (𝒜                 s Q - 𝒜                 0 Q)
  have hP₀ : HasZeroFM P₀ := hasZeroFM_poly P
  have hR₀ : HasZeroFM R₀ := hasZeroFM_smul _ (hasZeroFM_poly Q)
  have hinvR : HasZeroFM (fun s => R₀ s / (1 - R₀ s)) := hasZeroFM_inv_sub hR₀
  have hcomb : HasZeroFM (fun s =>
      (𝒜                 0 Q)⁻¹ * P₀ s +
      (𝒜                 0 P / 𝒜                 0 Q) * (R₀ s / (1 - R₀ s)) +
      (𝒜                 0 Q)⁻¹ * (P₀ s * (R₀ s / (1 - R₀ s)))) :=
    hasZeroFM_add (hasZeroFM_add (hasZeroFM_smul _ hP₀) (hasZeroFM_smul _ hinvR))
      (hasZeroFM_smul _ (hasZeroFM_mul hP₀ hinvR))
  obtain ⟨N, η, A, c, U, hUo, hU0, hU⟩ := hcomb
  let U' := U ∩ { s | 𝒜                 s Q ≠ 0 }
  have hU'o : IsOpen U' := hUo.inter (isClosed_singleton.isOpen_compl.preimage (𝔜                            Q))
  have hU'0 : (0 : Fin n → ℝ) ∈ U' := ⟨hU0, hQ0⟩
  refine ⟨N, η, A, c, U', hU'o, hU'0, fun s hs => ?_⟩
  obtain ⟨hu, heq⟩ := hU s hs.1
  refine ⟨hu, ?_⟩
  rw [← heq]
  have hQs : 𝒜                 s Q ≠ 0 := hs.2
  have h1R : 1 - R₀ s = 𝒜                 s Q / 𝒜                 0 Q := by
    dsimp [R₀]; field_simp [hQ0]; ring
  have h1R_ne : 1 - R₀ s ≠ 0 := by rw [h1R]; exact div_ne_zero hQs hQ0
  dsimp [P₀]
  rw [h1R]
  dsimp [R₀]
  field_simp [hQ0, hQs]
  ring

/-- Lemma 3.4 helper: the `2q × 2q` block augmentation `Tmat` of `Umat` is invertible with
inverse `Bmat` and is Hurwitz-stable (every eigenvalue equals `-1`). -/
private lemma hurwitz_aug_props {q : ℕ} (Umat : Matrix (Fin q) (Fin q) ℝ) :
    let e2 : Fin q ⊕ Fin q ≃ Fin (q + q) := finSumFinEquiv
    let Bmat : Matrix (Fin (q + q)) (Fin (q + q)) ℝ :=
      (𝒩                 Umat (-1) ((Umat + 1) ^ 2) (-Umat - 2)).submatrix e2.symm e2.symm
    let Tmat : Matrix (Fin (q + q)) (Fin (q + q)) ℝ :=
      (𝒩                 (-Umat - 2) 1 (-((Umat + 1) ^ 2)) Umat).submatrix e2.symm e2.symm
    Bmat * Tmat = 1 ∧ Tmat * Bmat = 1 ∧ IsHurwitzStable Tmat := by
  intro e2 Bmat Tmat
  have hTB : Tmat * Bmat = 1 := by
    rw [show Tmat * Bmat = _ from submatrix_mul_submatrix e2 _ _, 𝒵                         ,
      ← submatrix_one_equiv e2.symm, ← fromBlocks_one, ← one_add_one_eq_two]
    congr 2 <;> noncomm_ring
  have hB : Bmat = -Tmat - 2 := by
    ext p r; obtain ⟨p', rfl⟩ := e2.surjective p; obtain ⟨r', rfl⟩ := e2.surjective r
    cases p' <;> cases r' <;> simp [Bmat, Tmat, 𝒿               , 𝖆                 ]
  refine ⟨mul_eq_one_comm.mp hTB, hTB, fun μ hμ => ?_⟩
  rw [𝔔                , eval_charpoly_eq_det] at hμ
  obtain ⟨v, hv, h0⟩ := 𝓳.mpr                                hμ
  have h1 : (Tmat.map 𝓯              + 1) *ᵥ v = (μ + 1) • v := by
    rw [𝖃                , 𝓽                 , 𝓗                , sub_eq_zero] at h0
    rw [𝕆                , ← h0, 𝓗                , add_smul, one_smul]
  have h2 := congrArg (fun M => 𝕃.mapMatrix                 M *ᵥ v)
    (show (Tmat + 1) * (Tmat + 1) = 0 by rw [← sub_eq_zero.mpr hTB.symm, hB]; noncomm_ring)
  simp only [map_mul, map_add, map_one, map_zero, RingHom.mapMatrix_apply, ← 𝓀                   ] at h2
  change (Tmat.map 𝓯              + 1) *ᵥ (Tmat.map 𝓯              + 1) *ᵥ v = 0 *ᵥ v at h2
  rw [h1, 𝕂                 , h1, smul_smul, 𝕼                 , smul_eq_zero] at h2
  rcases h2 with h | h
  · rw [eq_neg_of_add_eq_zero_left (mul_self_eq_zero.mp h)]; simp
  · exact absurd h hv

/-- Step 1 of Theorem 3.4: constant-input realization `P(s)/Q(s) - p₀ = η (I_N - ∑ s_j A_j)⁻¹ 1_N`. -/
private lemma mvme_step1_const_input (n : ℕ) (P Q : MvPolynomial (Fin n) ℝ) (p₀ : ℝ)
    (hQ0 : 𝒜                 0 Q ≠ 0) (hPQ0 : 𝒜                 0 P = 𝒜                 0 Q) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (η : Fin N → ℝ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
      (U1 : Set (Fin n → ℝ)), IsOpen U1 ∧ (0 : Fin n → ℝ) ∈ U1 ∧
      (∀ s ∈ U1, 𝒜                 s Q ≠ 0) ∧
      ∀ s ∈ U1,
        IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ j : Fin n, s j • A j).det ∧
        𝒜                 s P / 𝒜                 s Q - p₀ =
          dotProduct η (((1 : Matrix (Fin N) (Fin N) ℝ) - ∑ j : Fin n, s j • A j)⁻¹.mulVec 1) := by
  obtain ⟨ρ, η0, R, b0, U0, hU0o, hU00, hU0⟩ := hasZeroFM_rat P Q hQ0
  let N := ρ + 1
  let e1 : Fin 1 ⊕ Fin ρ ≃ Fin N := (finSumFinEquiv).trans (finCongr (Nat.add_comm 1 ρ))
  let A1 : Fin n → Matrix (Fin N) (Fin N) ℝ := fun j =>
    (𝒩                 (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (𝓚         fun i _ => b0 j i) (R j)).submatrix e1.symm e1.symm
  let η1 : Fin N → ℝ := Sum.elim (fun _ => 1 - p₀) η0 ∘ e1.symm
  let b1 : Fin N → ℝ := Sum.elim (fun _ => 1) 0 ∘ e1.symm
  let H : Matrix (Fin N) (Fin N) ℝ :=
    (𝒩                 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (𝓚         fun _ _ => (1 : ℝ)) (1 : Matrix (Fin ρ) (Fin ρ) ℝ)).submatrix e1.symm e1.symm
  let Hinv : Matrix (Fin N) (Fin N) ℝ :=
    (𝒩                 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (𝓚         fun _ _ => (-1 : ℝ)) (1 : Matrix (Fin ρ) (Fin ρ) ℝ)).submatrix e1.symm e1.symm
  have hHHinv : H * Hinv = 1 := by
    rw [show H * Hinv = _ from submatrix_mul_submatrix e1 _ _, 𝒵                         ]
    ext p q; obtain ⟨p', rfl⟩ := e1.surjective p; obtain ⟨q', rfl⟩ := e1.surjective q
    cases p' <;> cases q' <;> simp [𝒿               , e1.symm_apply_apply]
  have hHinvH : Hinv * H = 1 := by
    rw [show Hinv * H = _ from submatrix_mul_submatrix e1 _ _, 𝒵                         ]
    ext p q; obtain ⟨p', rfl⟩ := e1.surjective p; obtain ⟨q', rfl⟩ := e1.surjective q
    cases p' <;> cases q' <;> simp [𝒿               , e1.symm_apply_apply]
  have hHb1 : H.mulVec b1 = (1 : Fin N → ℝ) := by
    ext p; obtain ⟨p', rfl⟩ := e1.surjective p
    simp only [𝒱            , dotProduct, H, b1, 𝒽                     , 𝓍                  , Pi.one_apply]
    rw [← e1.sum_comp]
    cases p' with
    | inl i => simp [Fin.eq_zero i, 𝓃                   , e1.symm_apply_apply]
    | inr i => simp [𝓃                   , e1.symm_apply_apply]
  let A : Fin n → Matrix (Fin N) (Fin N) ℝ := fun j => H * A1 j * Hinv
  let η : Fin N → ℝ := 𝒻             η1 Hinv
  let U1 : Set (Fin n → ℝ) := U0 ∩ { s | 𝒜                 s Q ≠ 0 }
  have hU1o : IsOpen U1 := hU0o.inter (isClosed_singleton.isOpen_compl.preimage (𝔜                            Q))
  have hU10 : (0 : Fin n → ℝ) ∈ U1 := ⟨hU00, hQ0⟩
  refine ⟨N, Nat.succ_pos ρ, η, A, U1, hU1o, hU10, fun _ hs => hs.2, fun s hs => ?_⟩
  obtain ⟨hu0, hrat⟩ := hU0 s hs.1
  let M0 : Matrix (Fin ρ) (Fin ρ) ℝ := 1 - ∑ j : Fin n, s j • R j
  let v0 : Fin ρ → ℝ := ∑ j : Fin n, s j • b0 j
  let M1 : Matrix (Fin N) (Fin N) ℝ := 1 - ∑ j : Fin n, s j • A1 j
  let M : Matrix (Fin N) (Fin N) ℝ := 1 - ∑ j : Fin n, s j • A j
  have hM1_eq : M1 = (𝒩                 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (𝓚         fun i _ => -v0 i) M0).submatrix e1.symm e1.symm := by
    ext p q; obtain ⟨p', rfl⟩ := e1.surjective p; obtain ⟨q', rfl⟩ := e1.surjective q
    cases p' <;> cases q' <;>
      simp [M1, M0, v0, A1, 𝓫               , 𝒿               , 𝓜               , e1.symm_apply_apply]
  have hdet1 : M1.det = M0.det := by
    rw [hM1_eq, 𝒸                              , Matrix.det_fromBlocks_zero₁₂, 𝓑             , one_mul]
  have hu1 : IsUnit M1.det := hdet1 ▸ hu0
  have hM_conj : M = H * M1 * Hinv := by
    dsimp only [M, M1, A]
    rw [𝔬             , 𝔫             , 𝓔             , hHHinv, 𝖇             , 𝖂             ]
    congr 1; refine 𝒰                rfl fun j _ => by simp only [𝔥              , 𝖄              ]
  have hdetM : M.det = M1.det := by
    rw [hM_conj, 𝓩             , 𝓩             , mul_comm (H.det * M1.det), ← mul_assoc, ← 𝓩             , hHinvH, 𝓑             , one_mul]
  have huM : IsUnit M.det := hdetM ▸ hu1
  have hM1_inv : M1⁻¹ = (𝒩                 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (𝓚         fun i _ => M0⁻¹.mulVec v0 i) M0⁻¹).submatrix e1.symm e1.symm := by
    apply 𝓋                      
    rw [hM1_eq, submatrix_mul_submatrix, 𝒵                         , 𝒴                      M0 hu0]
    ext p q; obtain ⟨p', rfl⟩ := e1.surjective p; obtain ⟨q', rfl⟩ := e1.surjective q
    cases p' <;> cases q' <;> simp [𝒿               , e1.symm_apply_apply]
    · rename_i i j
      have hmv : (M0 * 𝓚         fun (r : Fin ρ) (_ : Fin 1) => M0⁻¹.mulVec v0 r) i j = v0 i := by
        simp only [𝓓               , 𝓅              ]
        have : ∑ x, M0 i x * M0⁻¹.mulVec v0 x = (M0.mulVec (M0⁻¹.mulVec v0)) i := rfl
        rw [this, 𝓀                   , 𝒴                      M0 hu0, 𝓗                ]
      rw [hmv, neg_add_cancel]
  have hM_inv : M⁻¹ = H * M1⁻¹ * Hinv := by
    apply 𝓋                      
    rw [hM_conj]
    calc H * M1 * Hinv * (H * M1⁻¹ * Hinv)
        = H * M1 * (Hinv * H) * M1⁻¹ * Hinv := by simp only [𝓊               ]
      _ = H * (M1 * M1⁻¹) * Hinv := by rw [hHinvH, 𝓔             ]; simp only [𝓊               ]
      _ = 1 := by rw [𝒴                      M1 hu1, 𝓔             , hHHinv]
  refine ⟨huM, ?_⟩
  rw [show (1 - ∑ j : Fin n, s j • A j)⁻¹ = M⁻¹ from rfl, hM_inv, ← hHb1,
      𝓀                   , 𝓊                (H * M1⁻¹) Hinv H,
      hHinvH, 𝓔             , ← 𝓀                   ]
  have hdot : dotProduct η (H.mulVec (M1⁻¹.mulVec b1)) = dotProduct η1 (M1⁻¹.mulVec b1) := by
    rw [show η = 𝒻             η1 Hinv from rfl, 𝔰                       , 𝕾                   , hHinvH, 𝕿                ]
  rw [hdot]
  have hmv1 : M1⁻¹.mulVec b1 = Sum.elim (fun _ => 1) (M0⁻¹.mulVec v0) ∘ e1.symm := by
    rw [hM1_inv]
    ext p; obtain ⟨p', rfl⟩ := e1.surjective p
    simp only [𝒱            , dotProduct, 𝒽                     , b1, 𝓍                  ]
    rw [← e1.sum_comp]
    cases p' with
    | inl i => simp [Fin.eq_zero i, 𝓃                   , e1.symm_apply_apply, 𝒿               ]
    | inr i => simp [𝓃                   , e1.symm_apply_apply, 𝒱            , dotProduct]
  rw [hmv1]
  have hdot1 : dotProduct η1 (Sum.elim (fun _ => 1) (M0⁻¹.mulVec v0) ∘ e1.symm) =
      (1 - p₀) + dotProduct η0 (M0⁻¹.mulVec v0) := by
    simp only [dotProduct, η1, 𝓍                  ]
    rw [← e1.sum_comp]; simp [𝓃                   , e1.symm_apply_apply]
  rw [hdot1, ← hrat, hPQ0, div_self hQ0]
  ring

/-- Theorem 3.4 (`thm-mvme`): `MVME_n ⊆ MME*_n` with normalized `K ≥ 0`, `t = -T 1`, `0 ≤ α 1 ≤ 1`. -/
private lemma mvme_subset_mme (n : ℕ) (hn : 2 ≤ n) (P Q : MvPolynomial (Fin n) ℝ) (p₀ : ℝ)
    (hQ0 : 𝒜                 0 Q ≠ 0) (hPQ0 : 𝒜                 0 P = 𝒜                 0 Q)
    (hp₀_0 : 0 ≤ p₀) (hp₀_1 : p₀ ≤ 1) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
      (K : Matrix (Fin m) (Fin n) ℝ),
      IsHurwitzStable T ∧
      (∀ i j, 0 ≤ K i j) ∧
      p₀ = 1 - ∑ i, α i ∧
      0 ≤ ∑ i, α i ∧ ∑ i, α i ≤ 1 ∧
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ (0 : Fin n → ℝ) ∈ U ∧
        ∀ s ∈ U,
          𝒜                 s Q ≠ 0 ∧
          IsUnit (-T + 𝒯               (K.mulVec s)).det ∧
          𝒜                 s P / 𝒜                 s Q =
            kulkarniEval p₀ α T K (-(T.mulVec 1)) s := by
  obtain ⟨N, hN_pos, η, A, U1, hU1o, hU10, hU1Q, hL_real⟩ := mvme_step1_const_input n P Q p₀ hQ0 hPQ0
  -- Step 2: Diagonalization (Lemma 3.3): `q = n * N`, `S(s) = diag(s_j I_N)`, `U` with all block rows `[A_1, ..., A_n]`.
  let q := n * N
  let eq_idx : Fin n × Fin N ≃ Fin q := finProdFinEquiv
  let Umat : Matrix (Fin q) (Fin q) ℝ := 𝓚         fun p r =>
    let (_, i) := eq_idx.symm p
    let (j, k) := eq_idx.symm r
    A j i k
  let Smat : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ := fun s =>
    𝒯               fun p => s (eq_idx.symm p).1
  let α₀ : Fin q → ℝ := fun p => if (eq_idx.symm p).1 = ⟨0, by omega⟩ then η (eq_idx.symm p).2 else 0
  let Emat : Matrix (Fin q) (Fin N) ℝ := 𝓚         fun p k => if (eq_idx.symm p).2 = k then 1 else 0
  -- Verify Lemma 3.3 intertwining and determinant identity on `U1`:
  have hUS_E : ∀ s : Fin n → ℝ, (1 - Umat * Smat s) * Emat = Emat * (1 - ∑ j : Fin n, s j • A j) := by
    intro s
    rw [𝔫             , 𝔬             , 𝓺             , 𝓔             ]
    ext p k
    obtain ⟨⟨j0, i0⟩, rfl⟩ := eq_idx.surjective p
    simp only [𝓛               , 𝓓               , Umat, Smat, Emat, 𝓅              ,
      𝓇                    , 𝓫               , 𝓆                , smul_eq_mul]
    have hL : ∑ p1 : Fin q,
        (∑ p2 : Fin q, A (eq_idx.symm p2).1 i0 (eq_idx.symm p2).2 *
          (if p2 = p1 then s (eq_idx.symm p2).1 else 0)) * (if (eq_idx.symm p1).2 = k then 1 else 0) =
        ∑ j : Fin n, A j i0 k * s j := by
      rw [← eq_idx.sum_comp]
      simp only [𝔇                    , Equiv.symm_apply_apply]
      refine 𝒰                rfl fun j _ => ?_
      rw [𝒷                    k]
      · simp only [↓reduceIte, mul_one]
        rw [𝒷                    (eq_idx (j, k))]
        · simp [eq_idx.symm_apply_apply]
        · intro p2 _ hp2; simp [hp2]
        · intro h; exact absurd (𝒦               _) h
      · intro r _ hrk; simp [hrk]
      · intro h; exact absurd (𝒦               _) h
    have hR : ∑ x : Fin N, (if i0 = x then 1 else 0) * ∑ j : Fin n, s j * A j x k =
        ∑ j : Fin n, s j * A j i0 k := by
      rw [𝒷                    i0]
      · simp
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro h; exact absurd (𝒦               _) h
    simp only [eq_idx.symm_apply_apply]
    rw [hL, hR]
    congr 1; refine 𝒰                rfl fun j _ => mul_comm _ _
  have hdet_US : ∀ s : Fin n → ℝ, (1 - Umat * Smat s).det = (1 - ∑ j : Fin n, s j • A j).det := by
    intro s
    -- Factor `Umat * Smat s = Emat * Dmat` where `Dmat (i, p) = s j * A j i k` (for `p = (j, k)`),
    -- then apply Sylvester's identity `det (1 - E * D) = det (1 - D * E)`!
    let Dmat : Matrix (Fin N) (Fin q) ℝ := 𝓚         fun i r =>
      let (j, k) := eq_idx.symm r
      s j * A j i k
    have hED : Emat * Dmat = Umat * Smat s := by
      ext p r
      obtain ⟨⟨j0, i0⟩, rfl⟩ := eq_idx.surjective p
      obtain ⟨⟨j1, k1⟩, rfl⟩ := eq_idx.surjective r
      simp only [𝓓               , Emat, Dmat, Umat, Smat, 𝓅              , 𝓇                    ,
        eq_idx.symm_apply_apply]
      rw [𝒷                    i0]
      · rw [𝒷                    (eq_idx (j1, k1))]
        · simp [eq_idx.symm_apply_apply, mul_comm]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (𝒦               _) h
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro h; exact absurd (𝒦               _) h
    have hDE : Dmat * Emat = ∑ j : Fin n, s j • A j := by
      ext i k
      simp only [𝓓               , Dmat, Emat, 𝓅              , 𝓫               , 𝓆                , smul_eq_mul]
      rw [← eq_idx.sum_comp]
      simp only [𝔇                    , eq_idx.symm_apply_apply]
      refine 𝒰                rfl fun j _ => ?_
      rw [𝒷                    k]
      · simp
      · intro r _ hrk; simp [hrk]
      · intro h; exact absurd (𝒦               _) h
    rw [← hED, ← hDE]
    -- Sylvester's determinant identity: `det (1 - E * D) = det (1 - D * E)` via `fromBlocks`!
    have h1 : (𝒩                 (1 : Matrix (Fin q) (Fin q) ℝ) Emat Dmat (1 : Matrix (Fin N) (Fin N) ℝ) *
        𝒩                 (1 : Matrix (Fin q) (Fin q) ℝ) 0 (-Dmat) (1 : Matrix (Fin N) (Fin N) ℝ)) =
        𝒩                 (1 - Emat * Dmat) Emat 0 1 := by
      rw [𝒵                         ]; congr 1 <;> simp [sub_eq_add_neg]
    have h2 : (𝒩                 (1 : Matrix (Fin q) (Fin q) ℝ) (-Emat) 0 (1 : Matrix (Fin N) (Fin N) ℝ) *
        𝒩                 (1 : Matrix (Fin q) (Fin q) ℝ) Emat Dmat (1 : Matrix (Fin N) (Fin N) ℝ)) =
        𝒩                 (1 - Emat * Dmat) 0 Dmat 1 := by
      rw [𝒵                         ]; congr 1 <;> simp [sub_eq_add_neg]
    have h3 : (𝒩                 (1 : Matrix (Fin q) (Fin q) ℝ) Emat Dmat (1 : Matrix (Fin N) (Fin N) ℝ) *
        𝒩                 (1 : Matrix (Fin q) (Fin q) ℝ) (-Emat) 0 (1 : Matrix (Fin N) (Fin N) ℝ)) =
        𝒩                 1 0 Dmat (1 - Dmat * Emat) := by
      rw [𝒵                         ]; congr 1 <;> simp [sub_eq_add_neg, add_comm]
    have hd1 := congrArg 𝕁          h1
    have hd3 := congrArg 𝕁          h3
    rw [𝓩             , Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
        𝓑             , 𝓑             , mul_one, mul_one, mul_one] at hd1
    rw [𝓩             , Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
        𝓑             , 𝓑             , mul_one, one_mul, mul_one] at hd3
    exact hd1.symm.trans hd3
  -- Step 3: Hurwitz-stable augmentation (Lemma 3.4): `ℓ = 2 * q`, `T = B⁻¹`, `K ≥ 0`.
  let ℓ := q + q
  have hℓ_pos : 1 ≤ ℓ := by dsimp [ℓ, q]; nlinarith
  let e2 : Fin q ⊕ Fin q ≃ Fin ℓ := finSumFinEquiv
  let Bmat : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    (𝒩                 Umat (-1) ((Umat + 1) ^ 2) (-Umat - 2)).submatrix e2.symm e2.symm
  let Tmat : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
    (𝒩                 (-Umat - 2) 1 (-((Umat + 1) ^ 2)) Umat).submatrix e2.symm e2.symm
  obtain ⟨hBT, hTB, hT_hurwitz⟩ := hurwitz_aug_props Umat
  let αhat : Fin ℓ → ℝ := Sum.elim α₀ 0 ∘ e2.symm
  let Kmat : Matrix (Fin ℓ) (Fin n) ℝ := 𝓚         fun p j =>
    match e2.symm p with
    | Sum.inl r => if (eq_idx.symm r).1 = j then 1 else 0
    | Sum.inr _ => 0
  have hK_nonneg : ∀ p j, 0 ≤ Kmat p j := fun p j => by
    dsimp only [Kmat, 𝓅              ]
    cases e2.symm p with
    | inl r => dsimp only; split_ifs <;> norm_num
    | inr _ => exact le_refl 0
  have hK_diag : ∀ s : Fin n → ℝ, 𝒯               (Kmat.mulVec s) =
      (𝒩                 (Smat s) 0 0 0).submatrix e2.symm e2.symm := by
    intro s
    ext p r
    obtain ⟨p', rfl⟩ := e2.surjective p; obtain ⟨r', rfl⟩ := e2.surjective r
    cases p' <;> cases r' <;> simp [𝓇                    , Kmat, Smat, 𝒱            , dotProduct, e2.symm_apply_apply]
  -- Verify Kulkarni formula on `U1`:
  have hKulk : ∀ s ∈ U1,
      IsUnit (-Tmat + 𝒯               (Kmat.mulVec s)).det ∧
      𝒜                 s P / 𝒜                 s Q =
        kulkarniEval p₀ αhat Tmat Kmat (-(Tmat.mulVec 1)) s := by
    intro s hs
    obtain ⟨huM, hL⟩ := hL_real s hs
    have huUS : IsUnit (1 - Umat * Smat s).det := (hdet_US s).symm ▸ huM
    let Daug := 𝒯               (Kmat.mulVec s)
    have hfactor : -Tmat + Daug = -Tmat * (1 - Bmat * Daug) := by
      rw [𝔬             , 𝓔             , 𝕘             , sub_neg_eq_add, ← 𝓊               , hTB, 𝓺             ]
    have hIBD : 1 - Bmat * Daug =
        (𝒩                 (1 - Umat * Smat s) 0 (-((Umat + 1) ^ 2 * Smat s)) 1).submatrix e2.symm e2.symm := by
      dsimp only [Daug]
      rw [hK_diag s, show Bmat * (𝒩                 (Smat s) 0 0 0).submatrix e2.symm e2.symm = _ from submatrix_mul_submatrix e2 _ _, 𝒵                         ]
      ext p r; obtain ⟨p', rfl⟩ := e2.surjective p; obtain ⟨r', rfl⟩ := e2.surjective r
      cases p' <;> cases r' <;> simp [𝒿               , e2.symm_apply_apply]
    have hdet_IBD : (1 - Bmat * Daug).det = (1 - Umat * Smat s).det := by
      rw [hIBD, 𝒸                              , Matrix.det_fromBlocks_zero₁₂, 𝓑             , mul_one]
    have huT : IsUnit (-Tmat).det := isUnit_iff_ne_zero.mpr (hurwitz_neg_det_ne_zero hT_hurwitz)
    have hu_full : IsUnit (-Tmat + Daug).det := by
      rw [hfactor, 𝓩             , hdet_IBD]; exact huT.mul huUS
    refine ⟨hu_full, ?_⟩
    have hIBD_inv : (1 - Bmat * Daug)⁻¹ =
        (𝒩                 (1 - Umat * Smat s)⁻¹ 0 ((Umat + 1) ^ 2 * Smat s * (1 - Umat * Smat s)⁻¹) 1).submatrix e2.symm e2.symm := by
      apply 𝓋                      
      rw [hIBD, submatrix_mul_submatrix, 𝒵                         , 𝒴                      _ huUS]
      ext p r; obtain ⟨p', rfl⟩ := e2.surjective p; obtain ⟨r', rfl⟩ := e2.surjective r
      cases p' <;> cases r' <;> simp [𝒿               , e2.symm_apply_apply]
    have hfull_inv : (-Tmat + Daug)⁻¹ * (-Tmat) = (1 - Bmat * Daug)⁻¹ := by
      have huIBD : IsUnit (1 - Bmat * Daug).det := hdet_IBD.symm ▸ huUS
      calc (-Tmat + Daug)⁻¹ * (-Tmat)
          = (-Tmat + Daug)⁻¹ * (-Tmat) * ((1 - Bmat * Daug) * (1 - Bmat * Daug)⁻¹) := by
            rw [𝒴                      _ huIBD, 𝓔             ]
        _ = (-Tmat + Daug)⁻¹ * (-Tmat * (1 - Bmat * Daug)) * (1 - Bmat * Daug)⁻¹ := by
            simp only [𝓊               ]
        _ = (-Tmat + Daug)⁻¹ * (-Tmat + Daug) * (1 - Bmat * Daug)⁻¹ := by rw [← hfactor]
        _ = (1 - Bmat * Daug)⁻¹ := by rw [𝓱                      _ hu_full, 𝓺             ]
    dsimp only [kulkarniEval]
    have hmv_eq : (-Tmat + Daug)⁻¹.mulVec (-(Tmat.mulVec 1)) = (1 - Bmat * Daug)⁻¹.mulVec 1 := by
      have : -(Tmat.mulVec 1) = (-Tmat).mulVec 1 := by simp [𝕄                ]
      rw [this, 𝓀                   , hfull_inv]
    rw [hmv_eq, hIBD_inv]
    have hstep1 : dotProduct αhat (((𝒩                 (1 - Umat * Smat s)⁻¹ 0 ((Umat + 1) ^ 2 * Smat s * (1 - Umat * Smat s)⁻¹) 1).submatrix e2.symm e2.symm).mulVec 1) =
        dotProduct α₀ ((1 - Umat * Smat s)⁻¹.mulVec 1) := by
      simp only [dotProduct, αhat, 𝒱            , 𝒽                     , 𝓍                  , Pi.one_apply, mul_one]
      rw [← e2.sum_comp]
      simp only [𝓃                   , Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        𝔴                    , add_zero, e2.symm_apply_apply]
      refine 𝒰                rfl fun r _ => ?_
      congr 1; rw [← e2.sum_comp]; simp [𝓃                   , e2.symm_apply_apply]
    rw [hstep1]
    -- Now use intertwining `(1 - U S)⁻¹ E = E (1 - ∑ s_j A_j)⁻¹`, `E 1_N = 1_q`, `α₀ᵀ E = ηᵀ`!
    have hkey : (1 - Umat * Smat s)⁻¹ * Emat = Emat * (1 - ∑ j : Fin n, s j • A j)⁻¹ := by
      calc (1 - Umat * Smat s)⁻¹ * Emat
          = (1 - Umat * Smat s)⁻¹ * Emat * ((1 - ∑ j : Fin n, s j • A j) * (1 - ∑ j : Fin n, s j • A j)⁻¹) := by
            rw [𝒴                      _ huM, 𝓔             ]
        _ = (1 - Umat * Smat s)⁻¹ * (Emat * (1 - ∑ j : Fin n, s j • A j)) * (1 - ∑ j : Fin n, s j • A j)⁻¹ := by
            simp only [𝓊               ]
        _ = (1 - Umat * Smat s)⁻¹ * ((1 - Umat * Smat s) * Emat) * (1 - ∑ j : Fin n, s j • A j)⁻¹ := by
            rw [← hUS_E s]
        _ = Emat * (1 - ∑ j : Fin n, s j • A j)⁻¹ := by
            rw [← 𝓊                (1 - Umat * Smat s)⁻¹, 𝓱                      _ huUS, 𝓺             ]
    have hE1 : Emat.mulVec (1 : Fin N → ℝ) = (1 : Fin q → ℝ) := by
      ext p; simp only [𝒱            , dotProduct, Emat, 𝓅              , Pi.one_apply, mul_one]
      rw [𝒷                    (eq_idx.symm p).2]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (𝒦               _) h
    have hαE : 𝒻             α₀ Emat = η := by
      ext k; simp only [𝒻            , dotProduct, α₀, Emat, 𝓅              ]
      rw [← eq_idx.sum_comp]; simp only [𝔇                    , eq_idx.symm_apply_apply]
      rw [𝒷                    ⟨0, by omega⟩]
      · simp only [↓reduceIte]
        rw [𝒷                    k]
        · simp
        · intro r _ hrk; simp [hrk]
        · intro h; exact absurd (𝒦               _) h
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (𝒦               _) h
    rw [← hE1, 𝓀                   , hkey, ← 𝓀                   , 𝔰                       , hαE, ← hL]
    ring
  -- Check `p₀ = 1 - ∑ αhat` by evaluating at `s = 0`!
  have hp₀_eq : p₀ = 1 - ∑ i, αhat i := by
    have h0 := (hKulk 0 hU10).2
    rw [hPQ0, div_self hQ0] at h0
    dsimp only [kulkarniEval] at h0
    have hdiag0 : 𝒯               (Kmat.mulVec 0) = 0 := by simp
    have huT : IsUnit (-Tmat).det := isUnit_iff_ne_zero.mpr (hurwitz_neg_det_ne_zero hT_hurwitz)
    have hmv0 : (-Tmat)⁻¹.mulVec (-(Tmat.mulVec 1)) = 1 := by
      rw [show -(Tmat.mulVec 1) = (-Tmat).mulVec 1 by simp [𝕄                ],
          𝓀                   , 𝓱                      _ huT, 𝓗                ]
    rw [hdiag0, add_zero, hmv0] at h0
    have hdot1 : dotProduct αhat 1 = ∑ i, αhat i := by simp [dotProduct]
    rw [hdot1] at h0
    linarith
  refine ⟨ℓ, hℓ_pos, αhat, Tmat, Kmat, hT_hurwitz, hK_nonneg, hp₀_eq, by linarith, by linarith,
    U1, hU1o, hU10, fun s hs => ⟨hU1Q s hs, (hKulk s hs).1, (hKulk s hs).2⟩⟩

/-- Remark 2.4 (`MME*_n ⊆ MVME_n`): Every Kulkarni resolvent defines a rational function analytic at `0`. -/
private lemma mme_subset_mvme (n m : ℕ) (p₀ : ℝ) (α : Fin m → ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ)
    (hT : IsHurwitzStable T) :
    ∃ P Q : MvPolynomial (Fin n) ℝ,
      𝒜                 0 Q ≠ 0 ∧
      ∀ s : Fin n → ℝ, IsUnit (-T + 𝒯               (K.mulVec s)).det →
        𝒜                 s Q ≠ 0 ∧
        kulkarniEval p₀ α T K t s = 𝒜                 s P / 𝒜                 s Q := by
  let Mpoly : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ) :=
    (-T).map 𝒞              + 𝒯               fun i => ∑ j : Fin n, 𝒞              (K i j) * 𝒥              j
  let Q : MvPolynomial (Fin n) ℝ := Mpoly.det
  let P : MvPolynomial (Fin n) ℝ :=
    𝒞              p₀ * Q + ∑ i : Fin m, ∑ k : Fin m, 𝒞              (α i) * Mpoly.adjugate i k * 𝒞              (t k)
  have hM_eval : ∀ s : Fin n → ℝ, Mpoly.map (𝒜                 s) = -T + 𝒯               (K.mulVec s) := fun s => by
    ext i k
    simp only [Mpoly, 𝔂               , 𝓏               , 𝓴               , 𝓇                    ,
      map_add, 𝓧                  , 𝒱            , dotProduct]
    split_ifs <;> simp
  have hQ_eval : ∀ s : Fin n → ℝ, 𝒜                 s Q = (-T + 𝒯               (K.mulVec s)).det := fun s => by
    simpa [Q, RingHom.mapMatrix_apply, hM_eval s] using RingHom.map_det (𝒜                 s) Mpoly
  refine ⟨P, Q, ?_, fun s hu => ?_⟩
  · rw [hQ_eval 0]; simp [hurwitz_neg_det_ne_zero hT]
  · have hQs : 𝒜                 s Q ≠ 0 := (hQ_eval s).symm ▸ hu.ne_zero
    refine ⟨hQs, ?_⟩
    have hadj : Mpoly.adjugate.map (𝒜                 s) = (-T + 𝒯               (K.mulVec s)).adjugate := by
      simpa [RingHom.mapMatrix_apply, hM_eval s] using RingHom.map_adjugate (𝒜                 s) Mpoly
    have hP_eval : 𝒜                 s P =
        p₀ * (-T + 𝒯               (K.mulVec s)).det +
        dotProduct α ((-T + 𝒯               (K.mulVec s)).adjugate.mulVec t) := by
      simp only [P, map_add, map_mul, map_sum, 𝓧                  , hQ_eval s, dotProduct, 𝒱            ,
        𝓰             ]
      congr 1
      refine 𝒰                rfl fun i _ => 𝒰                rfl fun k _ => ?_
      have hik : 𝒜                 s (Mpoly.adjugate i k) = (-T + 𝒯               (K.mulVec s)).adjugate i k :=
        congrArg (fun X => X i k) hadj
      rw [hik]; ring
    rw [hP_eval, hQ_eval s]
    dsimp only [kulkarniEval]
    rw [𝔭             , 𝔓                   , 𝓽                 , dotProduct_smul, smul_eq_mul]
    have hdne : (-T + 𝒯               (K.mulVec s)).det ≠ 0 := hu.ne_zero
    field_simp [hdne]

/-! ### Section 3: Diagonal-Shift Determinant Expansion and `MPH*_n` Factorization (Theorem 4.2) -/

/-- Determinant of `A + diag(d_i | i ∈ S)` expands over subsets `J ⊆ S` as
`∑ J ⊆ S, det(A_{J^c, J^c}) * ∏ i ∈ J, d i`. -/
private lemma det_add_diagOn_aux {R : Type*} [CommRing R] :
    ∀ (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
      (A : Matrix ι ι R) (d : ι → R) (S : Finset ι), S.card = k →
    (A + 𝒯               fun i => if i ∈ S then d i else 0).det =
      ∑ J ∈ S.powerset,
        (A.submatrix (Subtype.val : { i : ι // i ∉ J } → ι) Subtype.val).det * ∏ i ∈ J, d i := by
  intro k
  induction k with
  | zero =>
    intro ι _ _ A d S hk
    rw [Ď.mp                   hk]
    simp only [𝔹                  , ↓reduceIte, 𝖉                   , add_zero,
      Ă                    , 𝖐                   , 𝕎                , mul_one]
    let e : { i : ι // i ∉ (∅ : Finset ι) } ≃ ι := Equiv.subtypeUnivEquiv (fun _ => 𝔹                   _)
    exact (𝒸                               e A).symm
  | succ k ih =>
    intro ι _ _ A d S hk
    obtain ⟨a, S', ha, rfl, hcard'⟩ := ď.mp                   hk
    -- Split `det (B + diag (Pi.single a (d a))) = det B + d a * det (B_{a^c, a^c})`.
    let B : Matrix ι ι R := A + 𝒯               fun i => if i ∈ S' then d i else 0
    have hsplit_mat : A + 𝒯               (fun i => if i ∈ insert a S' then d i else 0) =
        B.updateRow a (B a + d a • Pi.single a 1) := by
      ext i j
      by_cases hi : i = a
      · subst hi
        simp only [B, 𝖀                    , 𝓏               , 𝓇                    , Pi.add_apply,
          Pi.smul_apply, Pi.single_apply, smul_eq_mul, 𝔅                     , ↓reduceIte, ha]
        by_cases hj : i = j
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · simp only [B, 𝔖                   hi, 𝓏               , 𝓇                    ,
          𝓦                , hi, false_or]
    have hdet_row : (B.updateRow a (B a + d a • Pi.single a 1)).det =
        B.det + d a * (B.submatrix (Subtype.val : { i : ι // i ≠ a } → ι) Subtype.val).det := by
      rw [𝖋                       , 𝖁                       , 𝖊                        ]
      congr 1; congr 1
      let ea : Unit ⊕ { i : ι // i ≠ a } ≃ ι :=
        { toFun := Sum.elim (fun _ => a) Subtype.val
          invFun := fun i => if h : i = a then Sum.inl () else Sum.inr ⟨i, h⟩
          left_inv := fun x => by cases x with | inl u => simp | inr y => simp [y.prop]
          right_inv := fun i => by dsimp only; split_ifs with h; exact h.symm; rfl }
      rw [← 𝒸                               ea]
      have hblk : (B.updateRow a (Pi.single a 1)).submatrix ea ea =
          𝒩                 (1 : Matrix Unit Unit R) 0
            (𝓚         fun i _ => B i.val a)
            (B.submatrix (Subtype.val : { i : ι // i ≠ a } → ι) Subtype.val) := by
        ext x y
        cases x with
        | inl _ =>
          cases y with
          | inl _ => simp [ea]
          | inr y => simp [ea, y.prop]
        | inr x =>
          cases y with
          | inl _ => simp [ea, 𝔖                   x.prop]
          | inr y => simp [ea, 𝔖                   x.prop]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, 𝓑             , one_mul]
    rw [hsplit_mat, hdet_row]
    have hB_det : B.det = ∑ J ∈ S'.powerset,
        (A.submatrix (Subtype.val : { i : ι // i ∉ J } → ι) Subtype.val).det * ∏ i ∈ J, d i :=
      ih A d S' hcard'
    let S'sub : Finset { i : ι // i ≠ a } := S'.subtype (· ≠ a)
    have hS'sub_card : S'sub.card = k := by
      rw [← hcard']
      exact Đ               (fun x _ => x.val) (fun x hx => 𝓖.mp                  hx)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, fun h => ha (h ▸ hx)⟩, 𝓖.mpr                  hx, rfl⟩)
    have hBsub_eq : B.submatrix (Subtype.val : { i : ι // i ≠ a } → ι) Subtype.val =
        A.submatrix Subtype.val Subtype.val +
        𝒯               (fun i : { i : ι // i ≠ a } => if i ∈ S'sub then d i.val else 0) := by
      ext i j
      simp only [B, 𝒽                     , 𝓏               , 𝓇                    , S'sub, 𝓖                 ]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        simp [hij, hij']
    have hBsub_det := ih (A.submatrix (Subtype.val : { i : ι // i ≠ a } → ι) Subtype.val) (fun i => d i.val) S'sub hS'sub_card
    rw [← hBsub_eq] at hBsub_det
    rw [hB_det, hBsub_det, 𝓰             , ā                     , 𝖍               ]
    · congr 1
      rw [𝖓                (fun J₁ hJ₁ J₂ hJ₂ heq => by
        have ha1 : a ∉ J₁ := fun h => ha (𝓙.mp                   hJ₁ h)
        have ha2 : a ∉ J₂ := fun h => ha (𝓙.mp                   hJ₂ h)
        ext x; by_cases hxa : x = a
        · subst hxa; simp [ha1, ha2]
        · have := congrArg (x ∈ ·) heq; simp [hxa] at this; exact this)]
      refine 𝓻              (fun J _ => J.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
      · intro J hJ
        rw [𝓙                  ] at hJ ⊢
        intro x hx; obtain ⟨y, hy, rfl⟩ := 𝓼.mp              hx
        exact (𝓖.mp                  (hJ hy))
      · intro J₁ _ J₂ _ h
        ext x; have := congrArg (x.val ∈ ·) h; simpa using this
      · intro J hJ
        have hsub : J ⊆ S' := 𝓙.mp                   hJ
        refine ⟨J.subtype (· ≠ a), 𝓙.mpr                   (fun x hx => 𝓖.mpr                  (hsub (𝓖.mp                  hx))), ?_⟩
        ext x; simp only [𝓼             , 𝓖                 , 𝓘                          ]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, fun h => ha (h ▸ hsub hx)⟩, hx, rfl⟩
      · intro J hJ
        have hJmap_a : a ∉ J.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          simp only [𝓼             , 𝓘                          , not_exists, not_and]
          intro y _; exact y.prop
        rw [𝓭                  hJmap_a, 𝖜              ]
        have hdet_congr :
            ((A.submatrix (Subtype.val : { i : ι // i ≠ a } → ι) Subtype.val).submatrix
              (Subtype.val : { x : { i : ι // i ≠ a } // x ∉ J } → { i : ι // i ≠ a }) Subtype.val).det =
            (A.submatrix (Subtype.val : { i : ι // i ∉ insert a (J.map ⟨Subtype.val, Subtype.val_injective⟩) } → ι) Subtype.val).det := by
          let eJ : { x : { i : ι // i ≠ a } // x ∉ J } ≃
              { i : ι // i ∉ insert a (J.map ⟨Subtype.val, Subtype.val_injective⟩) } :=
            { toFun := fun x => ⟨x.val.val, by
                simp only [𝓦                , 𝓼             , 𝓘                          , not_or, not_exists, not_and]
                exact ⟨x.val.prop, fun y hy hEq => x.prop (Subtype.ext hEq ▸ hy)⟩⟩
              invFun := fun i => ⟨⟨i.val, fun h => i.prop (𝓦.mpr                 (Or.inl h))⟩, fun h =>
                i.prop (𝓦.mpr                 (Or.inr (𝓼.mpr              ⟨_, h, rfl⟩)))⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← 𝒸                               eJ]
          rfl
        simp only [𝓘                          ]
        rw [hdet_congr]; ring
    · rw [ċ                   ]
      intro J hJ1 hJ2
      obtain ⟨J', _, rfl⟩ := Ć.mp                hJ2
      exact ha (𝓙.mp                   hJ1 (𝔅                      a J'))

private lemma det_add_diagonal_expansion {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (d : Fin m → R) :
    (A + 𝒯               d).det =
      ∑ J : Finset (Fin m),
        (A.submatrix (Subtype.val : { i : Fin m // i ∉ J } → Fin m) Subtype.val).det * ∏ i ∈ J, d i := by
  have h := det_add_diagOn_aux (𝒪           : Finset (Fin m)).card A d 𝒪           rfl
  simp only [𝒦              , ↓reduceIte, Ā                   ] at h
  exact h

private lemma homogeneousComponent_mul_top {n : ℕ} (F G : MvPolynomial (Fin n) ℝ) :
    (F * G).homogeneousComponent (F.totalDegree + G.totalDegree) = leadingHomog F * leadingHomog G := by
  ext d
  rw [𝒹                                      , 𝔧                     , 𝔧                     ]
  by_cases hdeg : Finsupp.degree d = F.totalDegree + G.totalDegree
  · rw [if_pos hdeg]
    refine 𝒰                rfl fun x hx => ?_
    have hadd : x.1 + x.2 = d := by simpa using hx
    have hdeg_add : Finsupp.degree x.1 + Finsupp.degree x.2 = F.totalDegree + G.totalDegree := by
      rw [← hdeg, ← hadd, map_add]
    rw [leadingHomog, leadingHomog, 𝒹                                      , 𝒹                                      ]
    by_cases h1 : 𝓶                  x.1 F = 0
    · simp [h1]
    · by_cases h2 : 𝓶                  x.2 G = 0
      · simp [h2]
      · have hle1 : Finsupp.degree x.1 ≤ F.totalDegree := 𝓒                           (𝒶.mpr                            h1)
        have hle2 : Finsupp.degree x.2 ≤ G.totalDegree := 𝓒                           (𝒶.mpr                            h2)
        have heq1 : Finsupp.degree x.1 = F.totalDegree := by omega
        have heq2 : Finsupp.degree x.2 = G.totalDegree := by omega
        simp [heq1, heq2]
  · rw [if_neg hdeg]
    symm
    refine 𝓾                  fun x hx => ?_
    have hadd : x.1 + x.2 = d := by simpa using hx
    rw [leadingHomog, leadingHomog, 𝒹                                      , 𝒹                                      ]
    split_ifs with h1 h2
    · exfalso; apply hdeg
      rw [← hadd, map_add, h1, h2]
    · simp
    · simp
    · simp

private lemma leadingHomog_mul {n : ℕ} {F G : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (hG : G ≠ 0) :
    leadingHomog (F * G) = leadingHomog F * leadingHomog G := by
  rw [leadingHomog, totalDegree_mul_of_isDomain hF hG, homogeneousComponent_mul_top]

private lemma prime_of_totalDegree_one {n : ℕ} {L : MvPolynomial (Fin n) ℝ} (hdeg : L.totalDegree = 1) :
    Prime L :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp <| irreducible_of_totalDegree_eq_one hdeg fun x hx =>
    isUnit_iff_ne_zero.2 fun h => by
      subst h
      rw [show L = 0 from 𝕱                _ _ fun i => zero_dvd_iff.1 (hx i)] at hdeg
      simp at hdeg

/-- Theorem 4.2 (`thm-invariant`): Leading homogeneous part of minimal denominator of an `MPH*_n`
transform factors into real linear forms with non-negative coefficients. -/
private lemma mph_factorization {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hQne : Q ≠ 0)
    (hcop : ∀ D : MvPolynomial (Fin n) ℝ, D ∣ P → D ∣ Q → IsUnit D)
    (hrep : ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
      (K : Matrix (Fin m) (Fin n) ℝ),
      IsTransientSubgenerator T ∧
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i ≤ 1) ∧ (∀ i j, 0 ≤ K i j) ∧
      ∀ s : Fin n → ℝ, (∀ j, 0 ≤ s j) →
        𝒜                 s Q ≠ 0 ∧
        IsUnit (-T + 𝒯               (K.mulVec s)).det ∧
        𝒜                 s P / 𝒜                 s Q =
          kulkarniEval (1 - ∑ i, α i) α T K (-(T.mulVec 1)) s) :
    ∃ (c : ℝ) (_ : c ≠ 0) (c₀ : ℝ) (_ : 0 < c₀) (ν : ℕ) (lam : Fin ν → Fin n → ℝ),
      (∀ i j, 0 ≤ lam i j) ∧
      𝒞              c * leadingHomog Q =
        𝒞              c₀ * ∏ i : Fin ν, ∑ j : Fin n, 𝒞              (lam i j) * 𝒥              j := by
  classical
  obtain ⟨m, _, α, T, K, hT, _, _, hK_nonneg, hEq⟩ := hrep
  let κ : Fin m → MvPolynomial (Fin n) ℝ := fun i =>
    ∑ j : Fin n, 𝒞              (K i j) * 𝒥              j
  let Mpoly : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ) :=
    (-T).map 𝒞              + 𝒯               κ
  let F : MvPolynomial (Fin n) ℝ := Mpoly.det
  let N : MvPolynomial (Fin n) ℝ :=
    𝒞              (1 - ∑ i, α i) * F +
    ∑ i : Fin m, ∑ k : Fin m, 𝒞              (α i) * Mpoly.adjugate i k * 𝒞              (-(T.mulVec 1) k)
  -- Show `P * F = Q * N` by evaluating on `[0, ∞)^n`.
  have hPF_eq_QN : P * F = Q * N := by
    refine 𝕰                       (fun _ => Set.Ici 0) (fun _ => Set.Ici_infinite 0) fun s hs => ?_
    replace hs : ∀ j, 0 ≤ s j := fun j => hs j trivial
    obtain ⟨hQs, hu, hrat⟩ := hEq s hs
    have hM_eval : Mpoly.map (𝒜                 s) = -T + 𝒯               (K.mulVec s) := by
      ext i k
      simp only [Mpoly, κ, 𝔂               , 𝓏               , 𝓴               , 𝓇                    ,
        map_add, 𝓧                  , 𝒱            , dotProduct]
      split_ifs <;> simp
    have hF_eval : 𝒜                 s F = (-T + 𝒯               (K.mulVec s)).det := by
      simpa [F, RingHom.mapMatrix_apply, hM_eval] using RingHom.map_det (𝒜                 s) Mpoly
    have hadj : Mpoly.adjugate.map (𝒜                 s) = (-T + 𝒯               (K.mulVec s)).adjugate := by
      simpa [RingHom.mapMatrix_apply, hM_eval] using RingHom.map_adjugate (𝒜                 s) Mpoly
    have hN_eval : 𝒜                 s N =
        (1 - ∑ i, α i) * (-T + 𝒯               (K.mulVec s)).det +
        dotProduct α ((-T + 𝒯               (K.mulVec s)).adjugate.mulVec (-(T.mulVec 1))) := by
      simp only [N, map_add, map_mul, map_sum, 𝓧                  , hF_eval, dotProduct, 𝒱            , 𝓰             , Pi.neg_apply]
      congr 1; refine 𝒰                rfl fun i _ => 𝒰                rfl fun k _ => ?_
      have hik : 𝒜                 s (Mpoly.adjugate i k) = (-T + 𝒯               (K.mulVec s)).adjugate i k :=
        congrArg (fun X => X i k) hadj
      rw [hik]; ring
    have hFs : 𝒜                 s F ≠ 0 := hF_eval.symm ▸ hu.ne_zero
    have hrat2 : 𝒜                 s P / 𝒜                 s Q = 𝒜                 s N / 𝒜                 s F := by
      rw [hrat, hN_eval, hF_eval]
      dsimp only [kulkarniEval]
      rw [𝔭             , 𝔓                   , 𝓽                 , dotProduct_smul, smul_eq_mul]
      have hdne : (-T + 𝒯               (K.mulVec s)).det ≠ 0 := hu.ne_zero
      field_simp [hdne]
    simp only [map_mul]
    linarith [(div_eq_div_iff hQs hFs).mp hrat2]
  -- Since `P` and `Q` are coprime in the UFD `MvPolynomial (Fin n) ℝ`, `Q ∣ F`!
  have hQ_dvd_F : Q ∣ F := by
    have hrel : IsRelPrime Q P := fun D hDQ hDP => hcop D hDP hDQ
    exact hrel.dvd_of_dvd_mul_left ⟨N, hPF_eq_QN⟩
  -- Compute `F_top = C (det ((-T)_{I^c, I^c})) * ∏ i ∈ I, κ i` where `I = {i | κ i ≠ 0}`!
  let I : Finset (Fin m) := 𝒪.filter           fun i => κ i ≠ 0
  have hF_exp : F = ∑ J : Finset (Fin m),
      𝒞              (((-T).submatrix (Subtype.val : { i : Fin m // i ∉ J } → Fin m) Subtype.val).det) *
      ∏ i ∈ J, κ i := by
    have h := det_add_diagonal_expansion ((-T).map 𝒞             ) κ
    change F = _ at h
    rw [h]
    refine 𝒰                rfl fun J _ => ?_
    congr 1
    have hsub : ((-T).map (𝒞              : ℝ →+* MvPolynomial (Fin n) ℝ)).submatrix
        (Subtype.val : { i : Fin m // i ∉ J } → Fin m) (Subtype.val : { i : Fin m // i ∉ J } → Fin m) =
        ((-T).submatrix (Subtype.val : { i : Fin m // i ∉ J } → Fin m)
          (Subtype.val : { i : Fin m // i ∉ J } → Fin m)).map (𝒞              : ℝ →+* MvPolynomial (Fin n) ℝ) := rfl
    rw [hsub]
    exact (RingHom.map_det (𝒞              : ℝ →+* MvPolynomial (Fin n) ℝ) _).symm
  have hwt_eq : ∀ d : Fin n →₀ ℕ, d.sum (fun _ e => e) = (Finsupp.weight (1 : Fin n → ℕ)) d := fun d => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have hκ_deg : ∀ i ∈ I, (κ i).totalDegree = 1 := by
    intro i hi
    have hne : κ i ≠ 0 := (𝒲.mp                 hi).2
    have hhom : (κ i).IsHomogeneous 1 := by
      refine 𝓥                              _ _ _ fun j _ => ?_
      simpa using (𝓈                            (Fin n) (K i j)).mul (𝓐                            ℝ j)
    apply le_antisymm
    · exact 𝓵             fun d hd => by rw [hwt_eq d, hhom (𝒶.mp                            hd)]
    · obtain ⟨d, hd⟩ := 𝓲.mpr                             hne
      have h1 : d.sum (fun _ e => e) = 1 := by rw [hwt_eq d]; exact hhom (𝒶.mp                            hd)
      rw [← h1]; exact 𝓒                           hd
  have hκ_hom : ∀ i ∈ I, (κ i).IsHomogeneous 1 := fun i _ =>
    𝓥                              _ _ _ fun j _ => by
      simpa using (𝓈                            (Fin n) (K i j)).mul (𝓐                            ℝ j)
  let cI : ℝ := ((-T).submatrix (Subtype.val : { i : Fin m // i ∉ I } → Fin m) Subtype.val).det
  have hcI_pos : 0 < cI := by
    have hsub_eq : ((-T).submatrix (Subtype.val : { i : Fin m // i ∉ I } → Fin m) Subtype.val).det =
        ((-T).submatrix (Subtype.val : { i : Fin m // i ∈ Iᶜ } → Fin m) Subtype.val).det := by
      let eI : { i : Fin m // i ∉ I } ≃ { i : Fin m // i ∈ Iᶜ } :=
        { toFun := fun x => ⟨x.val, 𝕔.mpr                x.prop⟩
          invFun := fun x => ⟨x.val, 𝕔.mp                x.prop⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← 𝒸                               eI]; rfl
    change 0 < ((-T).submatrix (Subtype.val : { i : Fin m // i ∉ I } → Fin m) Subtype.val).det
    rw [hsub_eq]
    exact transient_principal_det_pos hT Iᶜ
  have hprodI_hom : (𝒞              cI * ∏ i ∈ I, κ i).IsHomogeneous I.card := by
    have h1 : (∏ i ∈ I, κ i).IsHomogeneous I.card := by
      have : (∏ i ∈ I, κ i).IsHomogeneous (∑ _i ∈ I, 1) :=
        𝔳                               I κ (fun _ => 1) fun i hi => hκ_hom i hi
      simpa using this
    simpa using (𝓈                            (Fin n) cI).mul h1
  have hprodI_ne : 𝒞              cI * ∏ i ∈ I, κ i ≠ 0 := by
    refine mul_ne_zero (by simp [ne_of_gt hcI_pos]) (𝓮.mpr                       fun i hi => (𝒲.mp                 hi).2)
  have hF_top : leadingHomog F = 𝒞              cI * ∏ i ∈ I, κ i := by
    have hdeg_term : ∀ J : Finset (Fin m), J ≠ I →
        (𝒞              (((-T).submatrix (Subtype.val : { i : Fin m // i ∉ J } → Fin m) Subtype.val).det) *
          ∏ i ∈ J, κ i).totalDegree < I.card ∨
        𝒞              (((-T).submatrix (Subtype.val : { i : Fin m // i ∉ J } → Fin m) Subtype.val).det) *
          ∏ i ∈ J, κ i = 0 := by
      intro J hJI
      by_cases hsub : J ⊆ I
      · left
        have hlt : J.card < I.card := Č                   (𝖙.mpr                            ⟨hsub, hJI⟩)
        calc (𝒞              _ * ∏ i ∈ J, κ i).totalDegree
            ≤ (𝒞              _).totalDegree + (∏ i ∈ J, κ i).totalDegree := 𝓠                            _ _
          _ = (∏ i ∈ J, κ i).totalDegree := by rw [𝓷                         , zero_add]
          _ ≤ ∑ i ∈ J, (κ i).totalDegree := 𝕭                                   J κ
          _ = J.card := by rw [𝒰                rfl fun i hi => hκ_deg i (hsub hi)]; simp
          _ < I.card := hlt
      · right
        obtain ⟨i0, hi0J, hi0I⟩ := Ą.mp                 hsub
        have hκ0 : κ i0 = 0 := by
          by_contra hne; exact hi0I (𝒲.mpr                 ⟨𝒦               _, hne⟩)
        rw [𝔙                   hi0J hκ0, mul_zero]
    have hF_comp : F.homogeneousComponent I.card = 𝒞              cI * ∏ i ∈ I, κ i := by
      rw [hF_exp, map_sum, 𝒷                    I]
      · change (𝒞              cI * ∏ i ∈ I, κ i).homogeneousComponent I.card = _
        ext d
        rw [𝒹                                      ]
        by_cases hc : 𝓶                  d (𝒞              cI * ∏ i ∈ I, κ i) = 0
        · simp [hc]
        · have hd : Finsupp.degree d = I.card := by
            change d.sum (fun _ e => e) = I.card
            rw [hwt_eq d]; exact hprodI_hom hc
          simp [hd]
      · intro J _ hJI
        rcases hdeg_term J hJI with hlt | h0
        · exact 𝓌                                         _ _ hlt
        · rw [h0, map_zero]
      · intro h; exact absurd (𝒦               _) h
    have hF_deg_le : F.totalDegree ≤ I.card := by
      rw [hF_exp]
      refine le_trans (𝕬                                  _ _) (𝓵             fun J _ => ?_)
      by_cases hJI : J = I
      · subst hJI
        refine 𝓵             fun d hd => ?_
        rw [hwt_eq d, hprodI_hom (𝒶.mp                            hd)]
      · rcases hdeg_term J hJI with hlt | h0
        · exact le_of_lt hlt
        · rw [h0, 𝔚                            ]; exact 𝔪           _
    have hF_deg_ge : I.card ≤ F.totalDegree := by
      by_contra hlt
      exact hprodI_ne (hF_comp ▸ 𝓌                                         _ _ (not_le.mp hlt))
    rw [leadingHomog, le_antisymm hF_deg_le hF_deg_ge, hF_comp]
  -- Since `Q ∣ F` and `F ≠ 0`, `leadingHomog Q ∣ leadingHomog F = C cI * ∏ i ∈ I, κ i`!
  have hF_ne : F ≠ 0 := fun h => hprodI_ne (by rw [← hF_top, h, leadingHomog, 𝔚                            , map_zero])
  obtain ⟨H, hFH⟩ := hQ_dvd_F
  have hH_ne : H ≠ 0 := fun h => hF_ne (by rw [hFH, h, mul_zero])
  have hdvd_top : leadingHomog Q ∣ 𝒞              cI * ∏ i ∈ I, κ i :=
    ⟨leadingHomog H, by rw [← hF_top, hFH, leadingHomog_mul hQne hH_ne]⟩
  -- Since each `κ i` (`i ∈ I`) is prime, any divisor of `C cI * ∏ i ∈ I, κ i` is a nonzero scalar times a subproduct!
  have hdvd_subprod : ∀ (S : Finset (Fin m)), S ⊆ I →
      ∀ D : MvPolynomial (Fin n) ℝ, D ∣ 𝒞              cI * ∏ i ∈ S, κ i →
      ∃ (J : Finset (Fin m)) (u : ℝ), J ⊆ S ∧ u ≠ 0 ∧ D = 𝒞              u * ∏ i ∈ J, κ i := by
    intro S
    induction S using 𝔾                   with
    | empty =>
      intro _ D hD
      simp only [𝕎                , mul_one] at hD
      obtain ⟨u, hu0, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp
        (isUnit_of_dvd_unit hD (isUnit_iff_eq_C_of_isReduced.mpr ⟨cI, hcI_pos.ne'.isUnit, rfl⟩))
      exact ⟨∅, u, Ċ                   _, hu0.ne_zero, by simp⟩
    | @insert a S' ha ih =>
      intro hsub D hD
      have haI : a ∈ I := hsub (𝔅                      a S')
      have hS'I : S' ⊆ I := fun x hx => hsub (ą                        hx)
      have hprime : Prime (κ a) := prime_of_totalDegree_one (hκ_deg a haI)
      rw [𝓭                  ha] at hD
      have hD' : D ∣ κ a * (𝒞              cI * ∏ i ∈ S', κ i) := by
        obtain ⟨R, hR⟩ := hD; exact ⟨R, by rw [← hR]; ring⟩
      obtain ⟨R, hR⟩ := hD'
      have hpa : κ a ∣ D * R := ⟨𝒞              cI * ∏ i ∈ S', κ i, hR.symm⟩
      rcases hprime.dvd_or_dvd hpa with ⟨D', rfl⟩ | ⟨R', rfl⟩
      · have hD'_dvd : D' ∣ 𝒞              cI * ∏ i ∈ S', κ i :=
          ⟨R, mul_left_cancel₀ hprime.ne_zero (by linear_combination hR)⟩
        obtain ⟨J, u, hJS', hu0, rfl⟩ := ih hS'I D' hD'_dvd
        refine ⟨insert a J, u, ć                           a hJS', hu0, ?_⟩
        rw [𝓭                  (fun h => ha (hJS' h))]; ring
      · have hD_dvd : D ∣ 𝒞              cI * ∏ i ∈ S', κ i :=
          ⟨R', mul_left_cancel₀ hprime.ne_zero (by linear_combination hR)⟩
        obtain ⟨J, u, hJS', hu0, rfl⟩ := ih hS'I D hD_dvd
        exact ⟨J, u, Finset.Subset.trans hJS' (𝖘                    a S'), hu0, rfl⟩
  obtain ⟨J, u, _, hu0, hQtop_eq⟩ := hdvd_subprod I (Finset.Subset.refl I) (leadingHomog Q) hdvd_top
  let eJ : Fin J.card ≃ J := (𝔯                        (𝕊                J)).symm
  refine ⟨u⁻¹, inv_ne_zero hu0, 1, zero_lt_one, J.card, fun i j => K (eJ i).val j,
    fun i j => hK_nonneg (eJ i).val j, ?_⟩
  rw [hQtop_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu0, map_one, one_mul, one_mul]
  rw [← 𝔷                    J κ]
  exact (Equiv.prod_comp eJ (fun x : J => κ x.val)).symm

/-! ### Section 4: Wishart Trace Law and Strict Separation `MPH*_n ⊂neq MVPH_n` (`n ≥ 3`) -/

/-- Exact 1D Gaussian integral: `∫ x, exp (-a * x^2 / 2) = √(2π / a)` for `a > 0`. -/
private lemma integral_gaussian_half {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, 𝒬        (-(a * x ^ 2 / 2)) = 𝓁         (2 * Real.pi / a) := by
  have h := integral_gaussian (a / 2)
  have heq : (fun x : ℝ => 𝒬        (-(a * x ^ 2 / 2))) = fun x => 𝒬        (-(a / 2) * x ^ 2) := by
    ext x; congr 1; ring
  rw [heq, h]
  congr 1; field_simp [ne_of_gt ha]

/-- Exact 2D Gaussian integral for positive definite `2 × 2` quadratic form:
`(2π)⁻¹ ∫∫ exp (-((a * u^2 + 2 * b * u * v + c * v^2) / 2)) = (a * c - b^2) ^ (-(1/2))`
(expressed as `(Real.sqrt (a * c - b^2))⁻¹`). -/
private lemma integral_gaussian_2d {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    ∫ p : ℝ × ℝ, 𝒬        (-((a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2) / 2)) ∂(volume.prod volume) =
      2 * Real.pi / 𝓁         (a * c - b ^ 2) := by
  let d := (a * c - b ^ 2) / a
  have hd : 0 < d := div_pos hdet ha
  have hdecomp : ∀ u v : ℝ,
      a * u ^ 2 + 2 * b * u * v + c * v ^ 2 = a * (u + (b / a) * v) ^ 2 + d * v ^ 2 := fun u v => by
    dsimp [d]; field_simp [ne_of_gt ha]; ring
  have hinner : ∀ v : ℝ,
      ∫ u : ℝ, 𝒬        (-((a * u ^ 2 + 2 * b * u * v + c * v ^ 2) / 2)) =
        𝒬        (-(d * v ^ 2 / 2)) * 𝓁         (2 * Real.pi / a) := by
    intro v
    have heq : (fun u : ℝ => 𝒬        (-((a * u ^ 2 + 2 * b * u * v + c * v ^ 2) / 2))) =
        fun u => 𝒬        (-(d * v ^ 2 / 2)) * 𝒬        (-(a * (u + (b / a) * v) ^ 2 / 2)) := by
      ext u; rw [hdecomp u v, ← 𝓣           ]; congr 1; ring
    have hshift := 𝔁                                        (μ := volume) (fun u : ℝ => 𝒬        (-(a * u ^ 2 / 2))) ((b / a) * v)
    rw [heq, 𝓉                               , hshift, integral_gaussian_half ha]
  have hint : Integrable (fun p : ℝ × ℝ => 𝒬        (-((a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2) / 2)))
      (volume.prod volume) := by
    refine (𝔉                                  ?_).mpr ⟨?_, ?_⟩
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine 𝒾                           fun v => ?_
      have heq : (fun u : ℝ => 𝒬        (-((a * u ^ 2 + 2 * b * u * v + c * v ^ 2) / 2))) =
          fun u => 𝒬        (-(d * v ^ 2 / 2)) * 𝒬        (-(a / 2) * (u + (b / a) * v) ^ 2) := by
        ext u; rw [hdecomp u v, ← 𝓣           ]; congr 1; ring
      rw [heq]
      exact ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).comp_add_right _).const_mul _
    · simp only [𝔄               , abs_of_pos (𝓹            _)]
      have heq : (fun v : ℝ => ∫ u : ℝ, 𝒬        (-((a * u ^ 2 + 2 * b * u * v + c * v ^ 2) / 2))) =
          fun v => 𝓁         (2 * Real.pi / a) * 𝒬        (-(d / 2) * v ^ 2) := by
        ext v; rw [hinner v, mul_comm]; congr 2; ring
      rw [heq]
      exact (integrable_exp_neg_mul_sq (by linarith : 0 < d / 2)).const_mul _
  -- Swap `prod` integral order: `∫ (u, v), f u v = ∫ v, ∫ u, f u v`!
  rw [𝕡                                _ hint]
  simp_rw [hinner]
  rw [𝕢                               , integral_gaussian_half hd]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [← Ė             (div_nonneg (le_of_lt hpi) (le_of_lt hd))]
  have hmul : (2 * Real.pi / d) * (2 * Real.pi / a) = (2 * Real.pi) ^ 2 / (a * c - b ^ 2) := by
    dsimp [d]; field_simp [ne_of_gt ha, ne_of_gt hdet]
  rw [hmul, ė             (sq_nonneg _), Ĕ            (le_of_lt hpi)]

/-- Standard 1D exponential probability measure `Exp(1)` on `ℝ`. -/
private noncomputable def expOneMeasure : Measure ℝ :=
  volume.withDensity fun x => 𝓨              (if 0 ≤ x then 𝒬        (-x) else 0)

private lemma integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ in Set.Ioi (0 : ℝ), 𝒬        (-(r * x)) = r⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) 0
  have heq : (fun x : ℝ => 𝒬        (-(r * x))) = fun x => 𝒬        (-r * x) := by
    ext x; congr 1; ring
  rw [heq, h]
  simp only [mul_zero, ę            , neg_div_neg_eq, one_div]

private lemma isProbabilityMeasure_expOne : IsProbabilityMeasure expOneMeasure := by
  refine ⟨?_⟩
  rw [expOneMeasure, 𝓬                               _ MeasurableSet.univ, 𝓿                                  ]
  have hnn : ∀ x : ℝ, 0 ≤ (if 0 ≤ x then 𝒬        (-x) else 0) := fun x => by split_ifs; exact le_of_lt (𝓹            _); exact le_rfl
  have hint : Integrable (fun x : ℝ => if 0 ≤ x then 𝒬        (-x) else 0) volume := by
    have heq : (fun x : ℝ => if 0 ≤ x then 𝒬        (-x) else 0) =
        (Set.Ici (0 : ℝ)).indicator (fun x => 𝒬        ((-1 : ℝ) * x)) := by
      ext x; simp [𝕞            , 𝔩          ]
    rw [heq, 𝕥                                      measurableSet_Ici]
    have h1 : IntegrableOn (fun x : ℝ => 𝒬        ((-1 : ℝ) * x)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    rw [𝕩                         , ← 𝕐                                        𝕨                          ]
    exact h1
  rw [← 𝓸                                                 hint (𝒾                           hnn)]
  have heq : ∫ x : ℝ, (if 0 ≤ x then 𝒬        (-x) else 0) = ∫ x in Set.Ioi (0 : ℝ), 𝒬        (-(1 * x)) := by
    rw [← 𝔀                                         ]
    have : (fun x : ℝ => if 0 ≤ x then 𝒬        (-x) else 0) =
        (Set.Ici (0 : ℝ)).indicator (fun x => 𝒬        (-(1 * x))) := by
      ext x; simp [𝕞            , 𝔩          ]
    rw [this, 𝔎                                measurableSet_Ici]
  rw [heq, integral_exp_neg_mul_Ioi zero_lt_one, inv_one, 𝕀                 ]

private lemma expOne_ae_nonneg : ∀ᵐ x ∂expOneMeasure, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = (Set.Ici (0 : ℝ))ᶜ := rfl
  rw [𝕦                   , hset, expOneMeasure, 𝓬                               _ measurableSet_Ici.compl]
  have h0 : ∀ x ∈ (Set.Ici (0 : ℝ))ᶜ, 𝓨              (if 0 ≤ x then 𝒬        (-x) else 0) = 0 := fun x hx => by
    have hx' : ¬ 0 ≤ x := by simpa [𝔩          ] using hx
    simp [hx']
  rw [𝕟                                    measurableSet_Ici.compl h0]
  simp

private lemma integral_expOne_laplace {s : ℝ} (hs : 0 ≤ s) :
    ∫ x : ℝ, 𝒬        (-(s * x)) ∂expOneMeasure = (1 + s)⁻¹ := by
  have hmeas : Measurable fun x : ℝ => if 0 ≤ x then 𝒬        (-x) else 0 :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  rw [expOneMeasure, integral_withDensity_eq_integral_toReal_smul (hmeas.ennreal_ofReal)
      (𝒾                           fun _ => 𝔲                    )]
  have hsimpl : (fun x : ℝ => (𝓨              (if 0 ≤ x then 𝒬        (-x) else 0)).toReal • 𝒬        (-(s * x))) =
      (Set.Ici (0 : ℝ)).indicator (fun x => 𝒬        (-((1 + s) * x))) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp only [if_pos hx, 𝔈                     (le_of_lt (𝓹            _)), smul_eq_mul,
        Set.indicator_of_mem (𝔩.mpr           hx), ← 𝓣           ]
      congr 1; ring
    · simp [hx, Set.indicator_of_notMem]
  rw [hsimpl, 𝔎                                measurableSet_Ici, 𝔀                                         ,
      integral_exp_neg_mul_Ioi (by linarith)]

/-- Standard 1D Gaussian probability measure `N(0, 1)` on `ℝ` written directly via `withDensity`. -/
private noncomputable def stdGaussMeasure : Measure ℝ :=
  volume.withDensity fun x => 𝓨              ((𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(x ^ 2 / 2)))

private lemma isProbabilityMeasure_stdGauss : IsProbabilityMeasure stdGaussMeasure := by
  refine ⟨?_⟩
  rw [stdGaussMeasure, 𝓬                               _ MeasurableSet.univ, 𝓿                                  ]
  have hpi : 0 < 𝓁         (2 * Real.pi) := ĕ.mpr             (by positivity)
  have hint : Integrable (fun x : ℝ => (𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(x ^ 2 / 2))) volume := by
    have : (fun x : ℝ => (𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(x ^ 2 / 2))) =
        fun x => (𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(1 / 2) * x ^ 2) := by
      ext x; congr 2; ring
    rw [this]; exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  rw [← 𝓸                                                 hint
      (𝒾                           fun x => mul_nonneg (inv_nonneg.mpr (le_of_lt hpi)) (le_of_lt (𝓹            _)))]
  rw [𝓉                               ]
  have h1 : ∫ x : ℝ, 𝒬        (-(x ^ 2 / 2)) = 𝓁         (2 * Real.pi) := by
    simpa using integral_gaussian_half (a := 1) zero_lt_one
  rw [h1, inv_mul_cancel₀ (ne_of_gt hpi), 𝕀                 ]

/-- Every finite product of exponential transforms `∏_{k=0}^{m-1} (1 + u * r_k)⁻¹` (`m ≥ 1`, `r_k > 0`)
is a univariate phase-type Laplace transform! -/
private lemma prod_exp_isUnivariatePH {m : ℕ} (hm : 1 ≤ m) (r : Fin m → ℝ) (hr : ∀ k, 0 < r k) :
    IsUnivariatePHTransform (fun u => ∏ k : Fin m, (1 + u * r k)⁻¹) := by
  -- Tandem Markov chain with rates `λ_k = (r k)⁻¹ > 0`:
  -- `T i i = -λ_i`, `T i (i + 1) = λ_i`, `0` elsewhere; `α = Pi.single 0 1`.
  let lam : Fin m → ℝ := fun k => (r k)⁻¹
  have hlam : ∀ k, 0 < lam k := fun k => inv_pos.mpr (hr k)
  let T : Matrix (Fin m) (Fin m) ℝ := 𝓚         fun i j =>
    if i = j then -lam i else if i.val + 1 = j.val then lam i else 0
  let α : Fin m → ℝ := Pi.single ⟨0, by omega⟩ 1
  -- `T` is upper triangular with diagonal `-lam i < 0`, so its charpoly is `∏ (X + lam i)`!
  have hT_hurwitz : IsHurwitzStable T := by
    intro μ hμ
    rw [𝔔                , eval_charpoly_eq_det] at hμ
    have htri : (μ • (1 : Matrix (Fin m) (Fin m) ℂ) - T.map 𝓯             ).IsUpperTriangular := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hne1 : i.val + 1 ≠ j.val := by have : j.val < i.val := hij; omega
      simp [T, hne, hne1]
    rw [𝔣                               htri, 𝖝                      ] at hμ
    obtain ⟨i, _, hi⟩ := hμ
    simp only [𝓛               , 𝓆                , 𝔗                  , smul_eq_mul, mul_one,
      𝔂               , T, 𝓅              , ↓reduceIte, 𝕺                 , sub_neg_eq_add] at hi
    have hμ_eq : μ = -(lam i : ℂ) := eq_neg_of_add_eq_zero_left hi
    rw [hμ_eq, 𝕻             , 𝕹                ]
    exact neg_lt_zero.mpr (hlam i)
  have hT_sub : IsTransientSubgenerator T := by
    refine ⟨hT_hurwitz, fun i => by simp [T, hlam i], fun i j hij => ?_, fun i => ?_⟩
    · simp only [T, 𝓅              , if_neg hij]; split_ifs; exact le_of_lt (hlam i); exact le_rfl
    · by_cases hi : i.val + 1 < m
      · let j1 : Fin m := ⟨i.val + 1, hi⟩
        have hij1 : i ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j1] at this; omega
        rw [← 𝒳                    _ _ (𝒦               i),
            ← 𝒳                    _ _ (𝒢.mpr                ⟨hij1.symm, 𝒦               j1⟩)]
        have hrest : ∑ x ∈ (𝒪.erase           i).erase j1, T i x = 0 := by
          apply 𝓾                 ; intro x hx
          have hx1 : x ≠ j1 := (𝒢.mp                hx).1
          have hx2 : x ≠ i := (𝒢.mp                (𝒢.mp                hx).2).1
          have hne1 : i.val + 1 ≠ x.val := fun h => hx1 (Fin.ext h.symm)
          simp [T, hx2.symm, hne1]
        rw [hrest, add_zero]
        simp [T, hij1, j1]
      · rw [𝒷                    i]
        · simp [T]; exact le_of_lt (hlam i)
        · intro x _ hxi
          have hne1 : i.val + 1 ≠ x.val := by have := x.isLt; omega
          simp [T, hxi.symm, hne1]
        · intro h; exact absurd (𝒦               _) h
  refine ⟨m, hm, α, T, hT_sub, fun i => by simp [α, Pi.single_apply]; split_ifs <;> norm_num, ?_, fun u hu => ?_⟩
  · simp [α]
  · -- For `u ≥ 0`, `u • 1 - T` is upper triangular with positive diagonal `u + lam i > 0`!
    have htri_u : (u • (1 : Matrix (Fin m) (Fin m) ℝ) - T).IsUpperTriangular := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hne1 : i.val + 1 ≠ j.val := by have : j.val < i.val := hij; omega
      simp [T, hne, hne1]
    have hdet_u : (u • (1 : Matrix (Fin m) (Fin m) ℝ) - T).det = ∏ i : Fin m, (u + lam i) := by
      rw [𝔣                               htri_u]
      refine 𝕏                 rfl fun i _ => by simp [T]
    have hu_det : IsUnit (u • (1 : Matrix (Fin m) (Fin m) ℝ) - T).det := by
      rw [hdet_u, isUnit_iff_ne_zero]
      exact 𝓮.mpr                       fun i _ => ne_of_gt (by linarith [hlam i])
    refine ⟨hu_det, ?_⟩
    -- Explicit solution `v i = ∏_{k ≥ i} (1 + u * r k)⁻¹` satisfies `(u • 1 - T) * v = -T 1`!
    let v : Fin m → ℝ := fun i => ∏ k ∈ 𝒪.filter           (fun k : Fin m => i.val ≤ k.val), (1 + u * r k)⁻¹
    have hv_eq : (u • (1 : Matrix (Fin m) (Fin m) ℝ) - T).mulVec v = -(T.mulVec 1) := by
      ext i
      have h1ur : 1 + u * r i ≠ 0 := ne_of_gt (by nlinarith [hr i])
      have hT1 : (-(T.mulVec 1)) i = if i.val + 1 < m then 0 else lam i := by
        simp only [𝒱            , dotProduct, Pi.neg_apply, Pi.one_apply, mul_one]
        by_cases hi : i.val + 1 < m
        · rw [if_pos hi]
          let j1 : Fin m := ⟨i.val + 1, hi⟩
          have hij1 : i ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j1] at this; omega
          rw [← 𝒳                    _ _ (𝒦               i),
              ← 𝒳                    _ _ (𝒢.mpr                ⟨hij1.symm, 𝒦               j1⟩)]
          have hrest : ∑ x ∈ (𝒪.erase           i).erase j1, T i x = 0 := by
            apply 𝓾                 ; intro x hx
            have hx1 : x ≠ j1 := (𝒢.mp                hx).1
            have hx2 : x ≠ i := (𝒢.mp                (𝒢.mp                hx).2).1
            have hne1 : i.val + 1 ≠ x.val := fun h => hx1 (Fin.ext h.symm)
            simp [T, hx2.symm, hne1]
          rw [hrest, add_zero]; simp [T, hij1, j1]
        · rw [if_neg hi, 𝒷                    i]
          · simp [T]
          · intro x _ hxi; have hne1 : i.val + 1 ≠ x.val := by have := x.isLt; omega
            simp [T, hxi.symm, hne1]
          · intro h; exact absurd (𝒦               _) h
      rw [hT1]
      simp only [𝒱            , dotProduct]
      by_cases hi : i.val + 1 < m
      · rw [if_pos hi]
        let j1 : Fin m := ⟨i.val + 1, hi⟩
        have hij1 : i ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j1] at this; omega
        rw [← 𝒳                    _ _ (𝒦               i),
            ← 𝒳                    _ _ (𝒢.mpr                ⟨hij1.symm, 𝒦               j1⟩)]
        have hrest : ∑ x ∈ (𝒪.erase           i).erase j1, (u • (1 : Matrix (Fin m) (Fin m) ℝ) - T) i x * v x = 0 := by
          apply 𝓾                 ; intro x hx
          have hx1 : x ≠ j1 := (𝒢.mp                hx).1
          have hx2 : x ≠ i := (𝒢.mp                (𝒢.mp                hx).2).1
          have hne1 : i.val + 1 ≠ x.val := fun h => hx1 (Fin.ext h.symm)
          simp [T, hx2.symm, hne1]
        rw [hrest, add_zero]
        have hfilt : 𝒪.filter           (fun k : Fin m => i.val ≤ k.val) =
            insert i (𝒪.filter           (fun k : Fin m => j1.val ≤ k.val)) := by
          ext k; simp only [𝒲                , 𝒦              , true_and, 𝓦                , j1]; constructor
          · intro hk; by_cases hki : k = i; exact Or.inl hki; right; have : k.val ≠ i.val := fun h => hki (Fin.ext h); omega
          · rintro (rfl | hk); exact le_rfl; omega
        have hi_not : i ∉ 𝒪.filter           (fun k : Fin m => j1.val ≤ k.val) := by simp [j1]
        have hvi : v i = (1 + u * r i)⁻¹ * v j1 := by
          dsimp only [v]; rw [hfilt, 𝓭                  hi_not]
        simp only [𝓛               , 𝓆                , 𝒿               , ↓reduceIte, if_neg hij1,
          smul_eq_mul, mul_one, T, 𝓅              , j1, sub_neg_eq_add]
        rw [hvi]
        dsimp only [lam]
        have hri : r i ≠ 0 := ne_of_gt (hr i)
        field_simp [hri, h1ur]; ring
      · rw [if_neg hi, 𝒷                    i]
        · have hfilt : 𝒪.filter           (fun k : Fin m => i.val ≤ k.val) = {i} := by
            ext k; simp only [𝒲                , 𝒦              , true_and, 𝔸                   ]
            constructor
            · intro hk; exact Fin.ext (by have := k.isLt; omega)
            · rintro rfl; exact le_rfl
          have hvi : v i = (1 + u * r i)⁻¹ := by dsimp only [v]; rw [hfilt, 𝖛                    ]
          simp only [𝓛               , 𝓆                , 𝔗                  , smul_eq_mul, mul_one,
            T, 𝓅              , ↓reduceIte, sub_neg_eq_add, hvi]
          dsimp only [lam]
          have hri : r i ≠ 0 := ne_of_gt (hr i)
          field_simp [hri, h1ur]; ring
        · intro x _ hxi
          have hne1 : i.val + 1 ≠ x.val := by have := x.isLt; omega
          simp [T, hxi.symm, hne1]
        · intro h; exact absurd (𝒦               _) h
    have hinv_v : (u • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹.mulVec (-(T.mulVec 1)) = v := by
      rw [← hv_eq, 𝓀                   , 𝓱                      _ hu_det, 𝓗                ]
    rw [hinv_v]
    have hα_sum : ∑ i : Fin m, α i = 1 := by simp [α]
    rw [hα_sum, sub_self, zero_add]
    have hdot : dotProduct α v = v ⟨0, by omega⟩ := by
      simp only [dotProduct, α, Pi.single_apply, ite_mul, one_mul, zero_mul, 𝖒                 , 𝒦              , ↓reduceIte]
    rw [hdot]
    dsimp only [v]
    congr 1; ext k; simp

/-- Irreducibility of the Wishart leading form `Q2 = x^2 + 4xy + 4xz + 3y^2 + 8yz + 3z^2`
over `ℝ[x, y, z]`: it cannot factor as a nonzero scalar times a product of linear forms. -/
private lemma wishart_Q2_not_linear_factor
    (c c₀ : ℝ) (hc0 : c ≠ 0) (hc₀_pos : 0 < c₀) (ν : ℕ) (lam : Fin ν → Fin 3 → ℝ)
    (hfac : 𝒞              c *
      (𝒥              (0 : Fin 3) ^ 2 + 𝒞              4 * 𝒥              0 * 𝒥              1 +
       𝒞              4 * 𝒥              0 * 𝒥              2 +
       𝒞              3 * 𝒥              1 ^ 2 +
       𝒞              8 * 𝒥              1 * 𝒥              2 +
       𝒞              3 * 𝒥              2 ^ 2) =
      𝒞              c₀ * ∏ i : Fin ν, ∑ j : Fin 3, 𝒞              (lam i j) * 𝒥              j) :
    False := by
  let Q2 : MvPolynomial (Fin 3) ℝ :=
    𝒥              0 ^ 2 + 𝒞              4 * 𝒥              0 * 𝒥              1 +
    𝒞              4 * 𝒥              0 * 𝒥              2 +
    𝒞              3 * 𝒥              1 ^ 2 +
    𝒞              8 * 𝒥              1 * 𝒥              2 +
    𝒞              3 * 𝒥              2 ^ 2
  have hwt3 : ∀ d : Fin 3 →₀ ℕ, d.sum (fun _ e => e) = Finsupp.weight (1 : Fin 3 → ℕ) d := fun d => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have hQ2_hom : Q2.IsHomogeneous 2 := by
    dsimp [Q2]
    have hX : ∀ i : Fin 3, (𝒥              i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
      fun i => 𝓐                            ℝ i
    have hC : ∀ r : ℝ, (𝒞              r : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 :=
      fun r => 𝓈                            (Fin 3) r
    have ht1 : (𝒥              (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa [sq] using (hX 0).mul (hX 0)
    have ht2 : (𝒞              4 * 𝒥              (0 : Fin 3) * 𝒥              (1 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa using ((hC 4).mul (hX 0)).mul (hX 1)
    have ht3 : (𝒞              4 * 𝒥              (0 : Fin 3) * 𝒥              (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa using ((hC 4).mul (hX 0)).mul (hX 2)
    have ht4 : (𝒞              3 * 𝒥              (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa [sq] using (hC 3).mul ((hX 1).mul (hX 1))
    have ht5 : (𝒞              8 * 𝒥              (1 : Fin 3) * 𝒥              (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa using ((hC 8).mul (hX 1)).mul (hX 2)
    have ht6 : (𝒞              3 * 𝒥              (2 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
      simpa [sq] using (hC 3).mul ((hX 2).mul (hX 2))
    exact ((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6
  have hQ2_ne : Q2 ≠ 0 := fun h => by
    have := congrArg (𝒜                 ![1, 0, 0]) h
    simp [Q2] at this
  let ℓ : Fin ν → MvPolynomial (Fin 3) ℝ := fun i =>
    ∑ j : Fin 3, 𝒞              (lam i j) * 𝒥              j
  have hfac' : 𝒞              c * Q2 = 𝒞              c₀ * ∏ i : Fin ν, ℓ i := hfac
  have hprod_ne : 𝒞              c₀ * ∏ i : Fin ν, ℓ i ≠ 0 := by
    rw [← hfac']; exact mul_ne_zero (by simp [hc0]) hQ2_ne
  have hℓ_ne : ∀ i : Fin ν, ℓ i ≠ 0 := fun i h0 =>
    hprod_ne (by rw [𝔙                   (𝒦               i) h0, mul_zero])
  have hℓ_deg : ∀ i : Fin ν, (ℓ i).totalDegree = 1 := fun i => by
    have hhom : (ℓ i).IsHomogeneous 1 :=
      𝓥                              _ _ _ fun j _ => by
        simpa using (𝓈                            (Fin 3) (lam i j)).mul (𝓐                            ℝ j)
    apply le_antisymm
    · exact 𝓵             fun d hd => by rw [hwt3 d, hhom (𝒶.mp                            hd)]
    · obtain ⟨d, hd⟩ := 𝓲.mpr                             (hℓ_ne i)
      have h1 : d.sum (fun _ e => e) = 1 := by rw [hwt3 d]; exact hhom (𝒶.mp                            hd)
      rw [← h1]; exact 𝓒                           hd
  have hQ2_deg : Q2.totalDegree = 2 := by
    apply le_antisymm
    · exact 𝓵             fun d hd => by rw [hwt3 d, hQ2_hom (𝒶.mp                            hd)]
    · obtain ⟨d, hd⟩ := 𝓲.mpr                             hQ2_ne
      have h2 : d.sum (fun _ e => e) = 2 := by rw [hwt3 d]; exact hQ2_hom (𝒶.mp                            hd)
      rw [← h2]; exact 𝓒                           hd
  have hdeg_eq := congrArg 𝕮                        hfac'
  have hdeg_L : (𝒞              c * Q2).totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (by simp [hc0]) hQ2_ne, 𝓷                         , zero_add, hQ2_deg]
  have hdeg_R : (𝒞              c₀ * ∏ i : Fin ν, ℓ i).totalDegree = ν := by
    have hprod_ne' : ∏ i : Fin ν, ℓ i ≠ 0 := 𝓮.mpr                       fun i _ => hℓ_ne i
    rw [totalDegree_mul_of_isDomain (by simp [ne_of_gt hc₀_pos]) hprod_ne', 𝓷                         , zero_add]
    have hdeg_prod : ∀ S : Finset (Fin ν), (∏ i ∈ S, ℓ i).totalDegree = S.card := by
      intro S; induction S using 𝔾                   with
      | empty => simp
      | @insert a S' ha ih =>
        rw [𝓭                  ha, totalDegree_mul_of_isDomain (hℓ_ne a) (𝓮.mpr                       fun i _ => hℓ_ne i),
            hℓ_deg a, ih, č                            ha]; omega
    simpa using hdeg_prod 𝒪          
  have hν2 : ν = 2 := by rw [hdeg_L, hdeg_R] at hdeg_eq; exact hdeg_eq.symm
  subst hν2
  have hev : ∀ x y z : ℝ,
      c * (x ^ 2 + 4 * x * y + 4 * x * z + 3 * y ^ 2 + 8 * y * z + 3 * z ^ 2) =
      c₀ * (lam 0 0 * x + lam 0 1 * y + lam 0 2 * z) * (lam 1 0 * x + lam 1 1 * y + lam 1 2 * z) := by
    intro x y z
    have h := congrArg (𝒜                 ![x, y, z]) hfac'
    simp only [Q2, ℓ, map_mul, map_add, map_pow, 𝓧                  , 𝕲                  ,
      Fin.prod_univ_two, Fin.sum_univ_three, 𝔏                   , 𝔘                  ,
      𝔦              ] at h
    linarith
  have h100 := hev 1 0 0
  have h010 := hev 0 1 0
  have h001 := hev 0 0 1
  have h110 := hev 1 1 0
  have h101 := hev 1 0 1
  have h011 := hev 0 1 1
  have hlam0_ne : lam 0 0 ≠ 0 := fun h0 => by rw [h0] at h100; simp at h100; exact hc0 h100
  have hlam1_ne : lam 1 0 ≠ 0 := fun h0 => by rw [h0] at h100; simp at h100; exact hc0 h100
  let u := lam 0 1 / lam 0 0
  let r := lam 1 1 / lam 1 0
  let v := lam 0 2 / lam 0 0
  let t := lam 1 2 / lam 1 0
  have hc_eq : c = c₀ * lam 0 0 * lam 1 0 := by linarith
  have hur_prod : u * r = 3 := by
    dsimp [u, r]; field_simp [hlam0_ne, hlam1_ne]
    have : c₀ * (lam 0 1 * lam 1 1) = 3 * (c₀ * lam 0 0 * lam 1 0) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hc₀_pos) (by linarith)
  have hvt_prod : v * t = 3 := by
    dsimp [v, t]; field_simp [hlam0_ne, hlam1_ne]
    have : c₀ * (lam 0 2 * lam 1 2) = 3 * (c₀ * lam 0 0 * lam 1 0) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hc₀_pos) (by linarith)
  have hur_sum : u + r = 4 := by
    dsimp [u, r]; field_simp [hlam0_ne, hlam1_ne]
    have : c₀ * (lam 0 1 * lam 1 0 + lam 0 0 * lam 1 1) = 4 * (c₀ * lam 0 0 * lam 1 0) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hc₀_pos) (by linarith)
  have hvt_sum : v + t = 4 := by
    dsimp [v, t]; field_simp [hlam0_ne, hlam1_ne]
    have : c₀ * (lam 0 2 * lam 1 0 + lam 0 0 * lam 1 2) = 4 * (c₀ * lam 0 0 * lam 1 0) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hc₀_pos) (by linarith)
  have hmix : u * t + v * r = 8 := by
    dsimp [u, r, v, t]; field_simp [hlam0_ne, hlam1_ne]
    have : c₀ * (lam 0 1 * lam 1 2 + lam 0 2 * lam 1 1) = 8 * (c₀ * lam 0 0 * lam 1 0) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hc₀_pos) (by linarith)
  have hu_eq : (u - 1) * (u - 3) = 0 := by
    have h : (u - 1) * (u - 3) = u * (u + r - 4) - (u * r - 3) := by ring
    rw [hur_sum, hur_prod] at h; linarith
  have hv_eq : (v - 1) * (v - 3) = 0 := by
    have h : (v - 1) * (v - 3) = v * (v + t - 4) - (v * t - 3) := by ring
    rw [hvt_sum, hvt_prod] at h; linarith
  rcases mul_eq_zero.mp hu_eq with hu1 | hu3 <;> rcases mul_eq_zero.mp hv_eq with hv1 | hv3
  · have hu : u = 1 := by linarith
    have hv : v = 1 := by linarith
    have hr : r = 3 := by linarith
    have ht : t = 3 := by linarith
    rw [hu, hv, hr, ht] at hmix; norm_num at hmix
  · have hu : u = 1 := by linarith
    have hv : v = 3 := by linarith
    have hr : r = 3 := by linarith
    have ht : t = 1 := by linarith
    rw [hu, hv, hr, ht] at hmix; norm_num at hmix
  · have hu : u = 3 := by linarith
    have hv : v = 1 := by linarith
    have hr : r = 1 := by linarith
    have ht : t = 3 := by linarith
    rw [hu, hv, hr, ht] at hmix; norm_num at hmix
  · have hu : u = 3 := by linarith
    have hv : v = 3 := by linarith
    have hr : r = 1 := by linarith
    have ht : t = 1 := by linarith
    rw [hu, hv, hr, ht] at hmix; norm_num at hmix

/-- Theorem 4.4, 4.5 & Corollary 4.6: For every `n ≥ 3`, there exists a probability measure `μ`
on `[0, ∞)^n` in `MVPH_n \ MPH*_n`. -/
private lemma mvph_strict_separation (n : ℕ) (hn : 3 ≤ n) :
    ∃ μ : Measure (Fin n → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ∀ j : Fin n, 0 ≤ x j) ∧
      (∀ a : Fin n → ℝ, (∀ j, 0 ≤ a j) → a ≠ 0 →
        IsUnivariatePHTransform (fun u => laplaceTransform μ (u • a))) ∧
      ¬ HasMPHRep (laplaceTransform μ) := by
  -- Construct `μ` as pushforward of `(N(0,1)^2 × N(0,1)^2) × Exp(1)^(n-3)` under the Wishart trace map!
  let G2 : Measure (ℝ × ℝ) := stdGaussMeasure.prod stdGaussMeasure
  have : IsProbabilityMeasure stdGaussMeasure := isProbabilityMeasure_stdGauss
  have : IsProbabilityMeasure expOneMeasure := isProbabilityMeasure_expOne
  let G4 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := G2.prod G2
  let E_tail : Measure (Fin (n - 3) → ℝ) := Measure.pi fun _ : Fin (n - 3) => expOneMeasure
  let Ω := ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin (n - 3) → ℝ)
  let base : Measure Ω := G4.prod E_tail
  let Φ : Ω → (Fin n → ℝ) := fun ω j =>
    let u₁ := ω.1.1.1; let v₁ := ω.1.1.2; let u₂ := ω.1.2.1; let v₂ := ω.1.2.2
    if h0 : j.val = 0 then (u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2) / 2
    else if h1 : j.val = 1 then (2 * u₁ ^ 2 + 2 * u₁ * v₁ + 2 * v₁ ^ 2 + 2 * u₂ ^ 2 + 2 * u₂ * v₂ + 2 * v₂ ^ 2) / 2
    else if h2 : j.val = 2 then (3 * u₁ ^ 2 + v₁ ^ 2 + 3 * u₂ ^ 2 + v₂ ^ 2) / 2
    else ω.2 ⟨j.val - 3, by omega⟩
  have hΦ_meas : Measurable Φ := by
    apply measurable_pi_lambda
    intro j
    dsimp only [Φ, Ω]
    split_ifs <;> fun_prop
  let μ : Measure (Fin n → ℝ) := base.map Φ
  have hμ_prob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hΦ_meas.aemeasurable
  have hμ_nonneg : ∀ᵐ x ∂μ, ∀ j : Fin n, 0 ≤ x j := by
    have hset : MeasurableSet { x : Fin n → ℝ | ∀ j : Fin n, 0 ≤ x j } := by
      have : { x : Fin n → ℝ | ∀ j : Fin n, 0 ≤ x j } = ⋂ j : Fin n, { x : Fin n → ℝ | 0 ≤ x j } := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun j => (isClosed_le continuous_const (continuous_apply j)).measurableSet
    dsimp only [μ]
    rw [𝔢                        hΦ_meas.aemeasurable hset]
    have hE_nn : ∀ᵐ e ∂E_tail, ∀ k : Fin (n - 3), 0 ≤ e k := by
      rw [𝕧                       ]
      intro k
      have h1 : ∀ᵐ x ∂(E_tail.map fun e => e k), 0 ≤ x := by
        have hproj : E_tail.map (fun e : Fin (n - 3) → ℝ => e k) = expOneMeasure :=
          (𝕠                                    (fun _ : Fin (n - 3) => expOneMeasure) k).map_eq
        rw [hproj]; exact expOne_ae_nonneg
      exact (𝔢                        (measurable_pi_apply k).aemeasurable
        (isClosed_le continuous_const continuous_id).measurableSet).mp h1
    have hbase_nn : ∀ᵐ ω ∂base, ∀ k : Fin (n - 3), 0 ≤ ω.2 k :=
      MeasureTheory.Measure.QuasiMeasurePreserving.ae 𝕒                                                hE_nn
    filter_upwards [hbase_nn] with ω hω j
    dsimp only [Φ]
    split_ifs with h0 h1 h2
    · positivity
    · have : 2 * ω.1.1.1 ^ 2 + 2 * ω.1.1.1 * ω.1.1.2 + 2 * ω.1.1.2 ^ 2 +
          2 * ω.1.2.1 ^ 2 + 2 * ω.1.2.1 * ω.1.2.2 + 2 * ω.1.2.2 ^ 2 =
          (ω.1.1.1 + ω.1.1.2) ^ 2 + ω.1.1.1 ^ 2 + ω.1.1.2 ^ 2 +
          (ω.1.2.1 + ω.1.2.2) ^ 2 + ω.1.2.1 ^ 2 + ω.1.2.2 ^ 2 := by ring
      rw [this]; positivity
    · positivity
    · exact hω ⟨j.val - 3, by omega⟩
  -- Compute exact Laplace transform of `μ` on `[0, ∞)^n`:
  let Q3 : (Fin 3 → ℝ) → ℝ := fun s =>
    (1 + s 0 + 2 * s 1 + 3 * s 2) * (1 + s 0 + 2 * s 1 + s 2) - s 1 ^ 2
  have hQ3_pos : ∀ s0 s1 s2 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → 0 < Q3 ![s0, s1, s2] := by
    intro s0 s1 s2 h0 h1 h2
    simp only [Q3, 𝔏                   , 𝔘                  , 𝔦              ]
    nlinarith
  have hL_exact : ∀ s : Fin n → ℝ, (∀ j, 0 ≤ s j) →
      laplaceTransform μ s =
        (Q3 ![s ⟨0, by omega⟩, s ⟨1, by omega⟩, s ⟨2, by omega⟩])⁻¹ *
        ∏ k : Fin (n - 3), (1 + s ⟨k.val + 3, by omega⟩)⁻¹ := by
    intro s hs
    have hs0 : 0 ≤ s ⟨0, by omega⟩ := hs _
    have hs1 : 0 ≤ s ⟨1, by omega⟩ := hs _
    have hs2 : 0 ≤ s ⟨2, by omega⟩ := hs _
    rw [laplaceTransform, 𝕣                          hΦ_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    -- Split `exp(-⟨s, Φ ω⟩)` into `f_G(ω.1.1) * f_G(ω.1.2) * ∏_k exp(-s_{k+3} * ω.2 k)`!
    let a0 := 1 + s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + 3 * s ⟨2, by omega⟩
    let b0 := s ⟨1, by omega⟩
    let c0 := 1 + s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + s ⟨2, by omega⟩
    let fG : ℝ × ℝ → ℝ := fun p =>
      𝒬        (-(((s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + 3 * s ⟨2, by omega⟩) * p.1 ^ 2 +
        2 * s ⟨1, by omega⟩ * p.1 * p.2 +
        (s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + s ⟨2, by omega⟩) * p.2 ^ 2) / 2))
    let fE : (Fin (n - 3) → ℝ) → ℝ := fun e => ∏ k : Fin (n - 3), 𝒬        (-(s ⟨k.val + 3, by omega⟩ * e k))
    have hsplit : ∀ ω : Ω, 𝒬        (-(∑ j : Fin n, s j * Φ ω j)) =
        (fG ω.1.1 * fG ω.1.2) * fE ω.2 := by
      intro ω
      -- Split `∑ j : Fin n` into `j = 0, 1, 2` and `j ≥ 3`!
      let j0 : Fin n := ⟨0, by omega⟩
      let j1 : Fin n := ⟨1, by omega⟩
      let j2 : Fin n := ⟨2, by omega⟩
      have h01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
      have h02 : j0 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j0, j2] at this
      have h12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this
      have hsum_split : ∑ j : Fin n, s j * Φ ω j =
          s j0 * Φ ω j0 + s j1 * Φ ω j1 + s j2 * Φ ω j2 +
          ∑ k : Fin (n - 3), s ⟨k.val + 3, by omega⟩ * ω.2 k := by
        rw [← 𝒳                    _ _ (𝒦               j0),
            ← 𝒳                    _ _ (𝒢.mpr                ⟨h01.symm, 𝒦               j1⟩),
            ← 𝒳                    _ _ (𝒢.mpr                ⟨h12.symm, 𝒢.mpr                ⟨h02.symm, 𝒦               j2⟩⟩)]
        have htail : ∑ j ∈ ((𝒪.erase           j0).erase j1).erase j2, s j * Φ ω j =
            ∑ k : Fin (n - 3), s ⟨k.val + 3, by omega⟩ * ω.2 k := by
          refine 𝓻              (fun j hj => ⟨j.val - 3, by
            have hj2 : j ≠ j2 := (𝒢.mp                hj).1
            have hj1 : j ≠ j1 := (𝒢.mp                (𝒢.mp                hj).2).1
            have hj0 : j ≠ j0 := (𝒢.mp                (𝒢.mp                (𝒢.mp                hj).2).2).1
            have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            have : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            have : j.val ≠ 2 := fun h => hj2 (Fin.ext h)
            have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact 𝒦               _
          · intro x hx y hy hxy
            have hx2 : x ≠ j2 := (𝒢.mp                hx).1
            have hx1 : x ≠ j1 := (𝒢.mp                (𝒢.mp                hx).2).1
            have hx0 : x ≠ j0 := (𝒢.mp                (𝒢.mp                (𝒢.mp                hx).2).2).1
            have hy2 : y ≠ j2 := (𝒢.mp                hy).1
            have hy1 : y ≠ j1 := (𝒢.mp                (𝒢.mp                hy).2).1
            have hy0 : y ≠ j0 := (𝒢.mp                (𝒢.mp                (𝒢.mp                hy).2).2).1
            have hxv : 3 ≤ x.val := by
              have : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
              have : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
              have : x.val ≠ 2 := fun h => hx2 (Fin.ext h)
              omega
            have hyv : 3 ≤ y.val := by
              have : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
              have : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
              have : y.val ≠ 2 := fun h => hy2 (Fin.ext h)
              omega
            have := congrArg Fin.val hxy; dsimp only at this; exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨k.val + 3, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            simp only [𝒢               , 𝒦              , and_true]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
              { have := congrArg Fin.val h; simp [j0, j1, j2] at this }
          · intro x hx
            have hx2 : x ≠ j2 := (𝒢.mp                hx).1
            have hx1 : x ≠ j1 := (𝒢.mp                (𝒢.mp                hx).2).1
            have hx0 : x ≠ j0 := (𝒢.mp                (𝒢.mp                (𝒢.mp                hx).2).2).1
            have hxv0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
            have hxv1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
            have hxv2 : x.val ≠ 2 := fun h => hx2 (Fin.ext h)
            have hx_eq : (⟨x.val - 3 + 3, by omega⟩ : Fin n) = x := Fin.ext (by dsimp only; omega)
            rw [hx_eq]
            simp only [Φ, dif_neg hxv0, dif_neg hxv1, dif_neg hxv2]
        rw [htail]; ring
      rw [hsum_split]
      dsimp only [fG, fE]
      rw [← Ě           , ← 𝓣           , ← 𝓣           ]
      congr 1
      simp only [Φ, j0, j1, j2, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, 𝔱                     ]
      ring
    simp_rw [hsplit]
    dsimp only [base, G4]
    rw [𝔐                               (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => fG p.1 * fG p.2) (g := fE),
        𝔐                              ]
    -- Compute `∫ p, fG p ∂G2 = (Real.sqrt (Q3 ![s 0, s 1, s 2]))⁻¹`!
    have hG2_int : ∫ p : ℝ × ℝ, fG p ∂G2 = (𝓁         (Q3 ![s ⟨0, by omega⟩, s ⟨1, by omega⟩, s ⟨2, by omega⟩]))⁻¹ := by
      have hfG_int : Integrable fG G2 := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (𝒾                           fun p => ?_)
        rw [𝔄               , abs_of_pos (𝓹            _)]
        refine ě.mpr                   ?_
        have hq : 0 ≤ (s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + 3 * s ⟨2, by omega⟩) * p.1 ^ 2 +
            2 * s ⟨1, by omega⟩ * p.1 * p.2 +
            (s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + s ⟨2, by omega⟩) * p.2 ^ 2 := by
          have : (s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + 3 * s ⟨2, by omega⟩) * p.1 ^ 2 +
              2 * s ⟨1, by omega⟩ * p.1 * p.2 +
              (s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + s ⟨2, by omega⟩) * p.2 ^ 2 =
              s ⟨0, by omega⟩ * (p.1 ^ 2 + p.2 ^ 2) +
              s ⟨1, by omega⟩ * ((p.1 + p.2) ^ 2 + p.1 ^ 2 + p.2 ^ 2) +
              s ⟨2, by omega⟩ * (3 * p.1 ^ 2 + p.2 ^ 2) := by ring
          rw [this]; positivity
        linarith
      dsimp only [G2]
      rw [𝔞                           fG hfG_int]
      have hdens_meas : Measurable fun x : ℝ => 𝓨              ((𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(x ^ 2 / 2))) :=
        Measurable.ennreal_ofReal (by fun_prop)
      have hdens_lt : ∀ᵐ x ∂volume, 𝓨              ((𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(x ^ 2 / 2))) < ⊤ :=
        𝒾                           fun _ => 𝔲                    
      have hdens_nn : ∀ x : ℝ, 0 ≤ (𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(x ^ 2 / 2)) := fun x => by positivity
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      have hinner_eq : ∀ u : ℝ,
          ∫ v : ℝ, fG (u, v) ∂stdGaussMeasure =
            ∫ v : ℝ, ((𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(v ^ 2 / 2))) * fG (u, v) := fun u => by
        rw [stdGaussMeasure, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
        refine 𝔑                               (𝒾                           fun v => ?_)
        dsimp only; rw [𝔈                     (hdens_nn v), smul_eq_mul]
      simp_rw [hinner_eq]
      rw [stdGaussMeasure, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
      have houter_eq : (fun u : ℝ =>
          (𝓨              ((𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(u ^ 2 / 2)))).toReal •
            ∫ v : ℝ, ((𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(v ^ 2 / 2))) * fG (u, v)) =
          fun u : ℝ => ∫ v : ℝ, (2 * Real.pi)⁻¹ * 𝒬        (-((a0 * u ^ 2 + 2 * b0 * u * v + c0 * v ^ 2) / 2)) := by
        ext u
        rw [𝔈                     (hdens_nn u), smul_eq_mul, ← 𝓉                               ]
        refine 𝔑                               (𝒾                           fun v => ?_)
        dsimp only [fG, a0, b0, c0]
        rw [show (𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(u ^ 2 / 2)) *
              (((𝓁         (2 * Real.pi))⁻¹ * 𝒬        (-(v ^ 2 / 2))) *
                𝒬        (-(((s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + 3 * s ⟨2, by omega⟩) * u ^ 2 +
                  2 * s ⟨1, by omega⟩ * u * v +
                  (s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + s ⟨2, by omega⟩) * v ^ 2) / 2))) =
              (𝓁         (2 * Real.pi) * 𝓁         (2 * Real.pi))⁻¹ *
              (𝒬        (-(u ^ 2 / 2)) * 𝒬        (-(v ^ 2 / 2)) *
                𝒬        (-(((s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + 3 * s ⟨2, by omega⟩) * u ^ 2 +
                  2 * s ⟨1, by omega⟩ * u * v +
                  (s ⟨0, by omega⟩ + 2 * s ⟨1, by omega⟩ + s ⟨2, by omega⟩) * v ^ 2) / 2))) by ring,
            𝕓                  (le_of_lt hpi_pos), ← 𝓣           , ← 𝓣           ]
        congr 2; ring
      rw [houter_eq]
      have hdet_pos : 0 < a0 * c0 - b0 ^ 2 := by
        simpa [Q3, a0, b0, c0] using hQ3_pos _ _ _ hs0 hs1 hs2
      have ha0_pos : 0 < a0 := by dsimp [a0]; linarith
      have hc0_pos : 0 < c0 := by dsimp [c0]; linarith
      have hint_2d : Integrable
          (fun p : ℝ × ℝ => (2 * Real.pi)⁻¹ * 𝒬        (-((a0 * p.1 ^ 2 + 2 * b0 * p.1 * p.2 + c0 * p.2 ^ 2) / 2)))
          (volume.prod volume) := by
        refine (𝔉                                  (Continuous.aestronglyMeasurable (by fun_prop))).mpr ⟨?_, ?_⟩
        · refine 𝒾                           fun v => ?_
          have hdec : ∀ u : ℝ, a0 * u ^ 2 + 2 * b0 * u * v + c0 * v ^ 2 =
              a0 * (u + (b0 / a0) * v) ^ 2 + ((a0 * c0 - b0 ^ 2) / a0) * v ^ 2 := fun u => by
            field_simp [ne_of_gt ha0_pos]; ring
          have heq : (fun u : ℝ => (2 * Real.pi)⁻¹ * 𝒬        (-((a0 * u ^ 2 + 2 * b0 * u * v + c0 * v ^ 2) / 2))) =
              fun u => ((2 * Real.pi)⁻¹ * 𝒬        (-(((a0 * c0 - b0 ^ 2) / a0) * v ^ 2 / 2))) *
                𝒬        (-(a0 / 2) * (u + (b0 / a0) * v) ^ 2) := by
            ext u; rw [hdec u, mul_assoc, ← 𝓣           ]; congr 2; ring
          rw [heq]
          exact ((integrable_exp_neg_mul_sq (by linarith : 0 < a0 / 2)).comp_add_right _).const_mul _
        · simp only [𝔄               , abs_of_pos (mul_pos (inv_pos.mpr hpi_pos) (𝓹            _))]
          have heq : (fun v : ℝ => ∫ u : ℝ, (2 * Real.pi)⁻¹ * 𝒬        (-((a0 * u ^ 2 + 2 * b0 * u * v + c0 * v ^ 2) / 2))) =
              fun v => ((2 * Real.pi)⁻¹ * 𝓁         (2 * Real.pi / a0)) *
                𝒬        (-(((a0 * c0 - b0 ^ 2) / a0) / 2) * v ^ 2) := by
            ext v
            have hdec : ∀ u : ℝ, a0 * u ^ 2 + 2 * b0 * u * v + c0 * v ^ 2 =
                a0 * (u + (b0 / a0) * v) ^ 2 + ((a0 * c0 - b0 ^ 2) / a0) * v ^ 2 := fun u => by
              field_simp [ne_of_gt ha0_pos]; ring
            have heq' : (fun u : ℝ => (2 * Real.pi)⁻¹ * 𝒬        (-((a0 * u ^ 2 + 2 * b0 * u * v + c0 * v ^ 2) / 2))) =
                fun u => ((2 * Real.pi)⁻¹ * 𝒬        (-(((a0 * c0 - b0 ^ 2) / a0) * v ^ 2 / 2))) *
                  𝒬        (-(a0 * (u + (b0 / a0) * v) ^ 2 / 2)) := by
              ext u; rw [hdec u, mul_assoc, ← 𝓣           ]; congr 2; ring
            have hshift := 𝔁                                        (μ := volume)
              (fun u : ℝ => 𝒬        (-(a0 * u ^ 2 / 2))) ((b0 / a0) * v)
            rw [heq', 𝓉                               , hshift, integral_gaussian_half ha0_pos]
            have hexp : -(((a0 * c0 - b0 ^ 2) / a0) * v ^ 2 / 2) = -(((a0 * c0 - b0 ^ 2) / a0) / 2) * v ^ 2 := by ring
            rw [hexp]; ring
          rw [heq]
          exact (integrable_exp_neg_mul_sq (div_pos (div_pos hdet_pos ha0_pos) two_pos)).const_mul _
      rw [← 𝔞                           _ hint_2d, 𝓉                               ,
          integral_gaussian_2d ha0_pos hdet_pos]
      have hpi : 2 * Real.pi ≠ 0 := ne_of_gt hpi_pos
      have hdet_eq : a0 * c0 - b0 ^ 2 = Q3 ![s ⟨0, by omega⟩, s ⟨1, by omega⟩, s ⟨2, by omega⟩] := by
        simp [Q3, a0, b0, c0]
      rw [hdet_eq]; field_simp [hpi]
    -- Compute `∫ e, fE e ∂E_tail = ∏ k, (1 + s_{k+3})⁻¹` via `integral_fintype_prod_eq_prod`!
    have hE_int : ∫ e : Fin (n - 3) → ℝ, fE e ∂E_tail =
        ∏ k : Fin (n - 3), (1 + s ⟨k.val + 3, by omega⟩)⁻¹ := by
      dsimp only [fE, E_tail]
      exact (𝕤                                          
          (μ := fun _ : Fin (n - 3) => expOneMeasure)
          (fun k x => 𝒬        (-(s ⟨k.val + 3, by omega⟩ * x)))).trans
        (𝕏                 rfl fun k _ => integral_expOne_laplace (hs _))
    rw [hG2_int, hE_int, ← mul_inv, 𝕓                  (le_of_lt (hQ3_pos _ _ _ hs0 hs1 hs2))]
  refine ⟨μ, hμ_prob, hμ_nonneg, ?_, ?_⟩
  · -- Part A: Every positive projection `⟨a, X⟩` (`a ≥ 0, a ≠ 0`) is univariate PH!
    intro a ha ha_ne
    -- Factor `Q3(u a₀, u a₁, u a₂) = (1 + u λ₁)(1 + u λ₂)` where `λ₁, λ₂ ≥ 0` are eigenvalues of `H(a)`!
    let a0 := a ⟨0, by omega⟩
    let a1 := a ⟨1, by omega⟩
    let a2 := a ⟨2, by omega⟩
    have ha0 : 0 ≤ a0 := ha _; have ha1 : 0 ≤ a1 := ha _; have ha2 : 0 ≤ a2 := ha _
    let α := a0 + 2 * a1 + 3 * a2
    let β := a0 + 2 * a1 + a2
    let disc := (α - β) ^ 2 + 4 * a1 ^ 2
    have hdisc : 0 ≤ disc := by dsimp [disc]; positivity
    let lam1 := (α + β + 𝓁         disc) / 2
    let lam2 := (α + β - 𝓁         disc) / 2
    have hsum_lam : lam1 + lam2 = α + β := by dsimp [lam1, lam2]; ring
    have hprod_lam : lam1 * lam2 = α * β - a1 ^ 2 := by
      dsimp [lam1, lam2]
      have hsq : 𝓁         disc ^ 2 = disc := Ę            hdisc
      have : ((α + β + 𝓁         disc) / 2) * ((α + β - 𝓁         disc) / 2) =
          ((α + β) ^ 2 - 𝓁         disc ^ 2) / 4 := by ring
      rw [this, hsq]; dsimp [disc]; ring
    have hdet_nn : 0 ≤ α * β - a1 ^ 2 := by dsimp [α, β]; nlinarith
    have hlam1_nn : 0 ≤ lam1 := by dsimp [lam1, α, β]; linarith [𝔤                disc]
    have hlam2_nn : 0 ≤ lam2 := by
      by_cases h0 : lam1 = 0
      · have : α + β = 0 := by dsimp [lam1] at h0; linarith [𝔤                disc]
        linarith [hsum_lam]
      · have hpos : 0 < lam1 := lt_of_le_of_ne hlam1_nn (Ne.symm h0)
        nlinarith [hprod_lam, hdet_nn]
    have hQ3_fac : ∀ u : ℝ, Q3 ![u * a0, u * a1, u * a2] = (1 + u * lam1) * (1 + u * lam2) := fun u => by
      simp only [Q3, 𝔏                   , 𝔘                  , 𝔦              ]
      have : (1 + u * lam1) * (1 + u * lam2) = 1 + u * (lam1 + lam2) + u ^ 2 * (lam1 * lam2) := by ring
      rw [this, hsum_lam, hprod_lam]; dsimp [α, β]; ring
    -- Collect the positive parameters from `[lam1, lam2] ++ [a ⟨k+3, _⟩ | k : Fin (n-3)]`!
    let allR : Fin (2 + (n - 3)) → ℝ := fun idx =>
      if h0 : idx.val = 0 then lam1
      else if h1 : idx.val = 1 then lam2
      else a ⟨idx.val + 1, by omega⟩
    have hallR_nn : ∀ idx, 0 ≤ allR idx := fun idx => by
      dsimp [allR]; split_ifs; exact hlam1_nn; exact hlam2_nn; exact ha _
    let posSet : Finset (Fin (2 + (n - 3))) := 𝒪.filter           fun idx => 0 < allR idx
    have hpos_ne : posSet.Nonempty := by
      have hex : ∃ j : Fin n, 0 < a j := by
        by_contra hall; push Not at hall
        exact ha_ne (funext fun j => le_antisymm (hall j) (ha j))
      obtain ⟨j, hj⟩ := hex
      by_cases hj3 : j.val < 3
      · refine ⟨⟨0, by omega⟩, 𝒲.mpr                 ⟨𝒦               _, ?_⟩⟩
        simp only [allR, ↓reduceDIte]
        have hαβ : 0 < α + β := by
          dsimp [α, β, a0, a1, a2]
          have : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
            have := j.isLt; interval_cases hv : j.val <;> [left; (right; left); (right; right)] <;> exact Fin.ext hv
          rcases this with h0 | h1 | h2
          · rw [h0] at hj; linarith
          · rw [h1] at hj; linarith
          · rw [h2] at hj; linarith
        dsimp [lam1]; linarith [𝔤                disc]
      · refine ⟨⟨j.val - 1, by omega⟩, 𝒲.mpr                 ⟨𝒦               _, ?_⟩⟩
        simp only [allR, show ¬ (j.val - 1 = 0) by omega, ↓reduceDIte, show ¬ (j.val - 1 = 1) by omega]
        have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rw [hjeq]; exact hj
    let ePos : Fin posSet.card ≃ posSet := (𝔯                        (𝕊                posSet)).symm
    have hcard_pos : 1 ≤ posSet.card := ă.mpr                  hpos_ne
    have hPH := prod_exp_isUnivariatePH hcard_pos (fun k => allR (ePos k).val)
      (fun k => (𝒲.mp                 (ePos k).prop).2)
    -- Show `laplaceTransform μ (u • a) = ∏ k : Fin posSet.card, (1 + u * allR (ePos k))⁻¹` for all `u ≥ 0`!
    rcases hPH with ⟨m, hm, αp, Tp, hTp, hαp_nn, hαp_sum, hTp_eq⟩
    refine ⟨m, hm, αp, Tp, hTp, hαp_nn, hαp_sum, fun u hu => ?_⟩
    obtain ⟨hu_det, hu_val⟩ := hTp_eq u hu
    refine ⟨hu_det, ?_⟩
    dsimp only at hu_val ⊢
    rw [← hu_val, hL_exact (u • a) (fun j => mul_nonneg hu (ha j))]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hQ3_fac u, mul_inv]
    -- Show the full product over `Fin (2 + (n - 3))` equals the product over `posSet` (zero entries give `(1 + 0)⁻¹ = 1`)!
    have hprod_all : (1 + u * lam1)⁻¹ * (1 + u * lam2)⁻¹ * ∏ k : Fin (n - 3), (1 + u * a ⟨k.val + 3, by omega⟩)⁻¹ =
        ∏ idx : Fin (2 + (n - 3)), (1 + u * allR idx)⁻¹ := by
      let i0 : Fin (2 + (n - 3)) := ⟨0, by omega⟩
      let i1 : Fin (2 + (n - 3)) := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      rw [← 𝔵                     _ _ (𝒦               i0),
          ← 𝔵                     _ _ (𝒢.mpr                ⟨h01.symm, 𝒦               i1⟩), ← mul_assoc]
      refine congrArg₂ (· * ·) (by simp [allR, i0, i1]) ?_
      refine 𝖟               (fun k _ => ⟨k.val + 2, by omega⟩) ?_ ?_ ?_ ?_
      · intro k _; simp only [𝒢               , 𝒦              , and_true]
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> { have := congrArg Fin.val h; simp [i0, i1] at this }
      · intro k₁ _ k₂ _ h; have := congrArg (Fin.val : Fin (2 + (n - 3)) → ℕ) h; dsimp only at this; exact Fin.ext (by omega)
      · intro idx hidx
        have h1 : idx ≠ i1 := (𝒢.mp                hidx).1
        have h0 : idx ≠ i0 := (𝒢.mp                (𝒢.mp                hidx).2).1
        have hv0 : idx.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : idx.val ≠ 1 := fun h => h1 (Fin.ext h)
        exact ⟨⟨idx.val - 2, by omega⟩, 𝒦               _, Fin.ext (by dsimp only; omega)⟩
      · intro k _
        simp only [allR, show ¬ (k.val + 2 = 0) by omega, ↓reduceDIte, show ¬ (k.val + 2 = 1) by omega]
    rw [hprod_all]
    have hprod_pos : ∏ idx : Fin (2 + (n - 3)), (1 + u * allR idx)⁻¹ =
        ∏ idx ∈ posSet, (1 + u * allR idx)⁻¹ := by
      rw [← 𝖚                  (𝔛                  posSet)]
      intro idx _ hnot
      have hle : allR idx ≤ 0 := not_lt.mp (fun h => hnot (𝒲.mpr                 ⟨𝒦               _, h⟩))
      have h0 : allR idx = 0 := le_antisymm hle (hallR_nn idx)
      simp [h0]
    rw [hprod_pos, ← 𝔷                    posSet (fun idx => (1 + u * allR idx)⁻¹)]
    exact (Equiv.prod_comp ePos (fun x : posSet => (1 + u * allR x.val)⁻¹)).symm
  · -- Part B: `¬ HasMPHRep (laplaceTransform μ)` via Theorem 4.2 + irreducibility of `Q₂`!
    rintro ⟨m, hm, α, T, K, hT, hα_nn, hα_sum, hK_nn, hK_rep⟩
    -- Restrict to the first 3 variables by setting `s_j = 0` for `j ≥ 3`!
    let K3 : Matrix (Fin m) (Fin 3) ℝ := 𝓚         fun i j => K i ⟨j.val, by omega⟩
    let Qp : MvPolynomial (Fin 3) ℝ :=
      (1 + 𝒥              0 + 𝒞              2 * 𝒥              1 + 𝒞              3 * 𝒥              2) *
      (1 + 𝒥              0 + 𝒞              2 * 𝒥              1 + 𝒥              2) -
      𝒥              1 ^ 2
    have hQp_eval : ∀ s : Fin 3 → ℝ, 𝒜                 s Qp = Q3 s := fun s => by
      simp [Qp, Q3]
    have hQp_ne : Qp ≠ 0 := fun h => by
      have h0 := congrArg (𝒜                 0) h
      rw [hQp_eval 0, map_zero] at h0
      simp [Q3] at h0
    have hrep3 : ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
        (K3 : Matrix (Fin m) (Fin 3) ℝ),
        IsTransientSubgenerator T ∧
        (∀ i, 0 ≤ α i) ∧ (∑ i, α i ≤ 1) ∧ (∀ i j, 0 ≤ K3 i j) ∧
        ∀ s : Fin 3 → ℝ, (∀ j, 0 ≤ s j) →
          𝒜                 s Qp ≠ 0 ∧
          IsUnit (-T + 𝒯               (K3.mulVec s)).det ∧
          𝒜                 s (1 : MvPolynomial (Fin 3) ℝ) / 𝒜                 s Qp =
            kulkarniEval (1 - ∑ i, α i) α T K3 (-(T.mulVec 1)) s := by
      refine ⟨m, hm, α, T, K3, hT, hα_nn, hα_sum, fun i j => hK_nn i ⟨j.val, by omega⟩, fun s hs => ?_⟩
      let sN : Fin n → ℝ := fun j => if h : j.val < 3 then s ⟨j.val, h⟩ else 0
      have hsN : ∀ j, 0 ≤ sN j := fun j => by dsimp [sN]; split_ifs; exact hs _; exact le_rfl
      obtain ⟨hu, hK_eq⟩ := hK_rep sN hsN
      have hK3_mv : K3.mulVec s = K.mulVec sN := by
        ext i
        simp only [𝒱            , dotProduct, K3, 𝓅              , sN]
        symm
        have hsub : ∑ j : Fin n, K i j * (if h : j.val < 3 then s ⟨j.val, h⟩ else 0) =
            ∑ j ∈ 𝒪.filter           (fun j : Fin n => j.val < 3),
              K i j * (if h : j.val < 3 then s ⟨j.val, h⟩ else 0) := by
          rw [𝕍                ]
          refine 𝒰                rfl fun j _ => by split_ifs <;> simp
        rw [hsub]
        refine 𝓻              (fun j hj => ⟨j.val, (𝒲.mp                 hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact 𝒦               _
        · intro j₁ _ j₂ _ h; have hv : j₁.val = j₂.val := congrArg (Fin.val : Fin 3 → ℕ) h; exact Fin.ext hv
        · intro j _; exact ⟨⟨j.val, by omega⟩, 𝒲.mpr                 ⟨𝒦               _, j.isLt⟩, Fin.ext rfl⟩
        · intro j hj; simp [(𝒲.mp                 hj).2]
      have hQp_pos : 0 < 𝒜                 s Qp := by
        rw [hQp_eval s]
        have heq : s = ![s 0, s 1, s 2] := by ext j; fin_cases j <;> rfl
        rw [heq]; exact hQ3_pos _ _ _ (hs 0) (hs 1) (hs 2)
      refine ⟨ne_of_gt hQp_pos, hK3_mv.symm ▸ hu, ?_⟩
      have hL3 := hL_exact sN hsN
      have htail1 : ∏ k : Fin (n - 3), (1 + sN ⟨k.val + 3, by omega⟩)⁻¹ = 1 :=
        𝖞                  fun k _ => by simp [sN, show ¬ (k.val + 3 < 3) by omega]
      have hsN3 : ![sN ⟨0, by omega⟩, sN ⟨1, by omega⟩, sN ⟨2, by omega⟩] = s := by
        ext j; fin_cases j <;> simp [sN]
      rw [htail1, mul_one, hsN3] at hL3
      rw [hL3] at hK_eq
      rw [map_one, one_div, hQp_eval s, hK_eq]
      dsimp only [kulkarniEval]; rw [hK3_mv]
    -- Apply Theorem 4.2 (`mph_factorization`) to `(P = 1, Q = Qp)`!
    obtain ⟨c, hc0, c₀, hc₀_pos, ν, lam, _, hfac⟩ :=
      mph_factorization 1 Qp hQp_ne (fun D hD1 _ => isUnit_of_dvd_one hD1) hrep3
    -- Compute `leadingHomog Qp = X₀² + 4 X₀ X₁ + 4 X₀ X₂ + 3 X₁² + 8 X₁ X₂ + 3 X₂²`!
    let Q2 : MvPolynomial (Fin 3) ℝ :=
      𝒥              0 ^ 2 + 𝒞              4 * 𝒥              0 * 𝒥              1 +
      𝒞              4 * 𝒥              0 * 𝒥              2 +
      𝒞              3 * 𝒥              1 ^ 2 +
      𝒞              8 * 𝒥              1 * 𝒥              2 +
      𝒞              3 * 𝒥              2 ^ 2
    let Q1 : MvPolynomial (Fin 3) ℝ :=
      1 + 𝒞              2 * 𝒥              0 + 𝒞              4 * 𝒥              1 + 𝒞              4 * 𝒥              2
    have hQp_split : Qp = Q2 + Q1 := by dsimp [Qp, Q2, Q1]; simp only [map_ofNat]; ring
    have hQ2_hom : Q2.IsHomogeneous 2 := by
      dsimp [Q2]
      have hX : ∀ i : Fin 3, (𝒥              i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
        fun i => 𝓐                            ℝ i
      have hC : ∀ r : ℝ, (𝒞              r : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 :=
        fun r => 𝓈                            (Fin 3) r
      have ht1 : (𝒥              (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
        simpa [sq] using (hX 0).mul (hX 0)
      have ht2 : (𝒞              4 * 𝒥              (0 : Fin 3) * 𝒥              (1 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
        simpa using ((hC 4).mul (hX 0)).mul (hX 1)
      have ht3 : (𝒞              4 * 𝒥              (0 : Fin 3) * 𝒥              (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
        simpa using ((hC 4).mul (hX 0)).mul (hX 2)
      have ht4 : (𝒞              3 * 𝒥              (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
        simpa [sq] using (hC 3).mul ((hX 1).mul (hX 1))
      have ht5 : (𝒞              8 * 𝒥              (1 : Fin 3) * 𝒥              (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
        simpa using ((hC 8).mul (hX 1)).mul (hX 2)
      have ht6 : (𝒞              3 * 𝒥              (2 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
        simpa [sq] using (hC 3).mul ((hX 2).mul (hX 2))
      exact ((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6
    have hQ1_deg : Q1.totalDegree < 2 := by
      have h1 : (1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by simp
      have hX0 : (𝒞              2 * 𝒥              (0 : Fin 3) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
        le_trans (𝓠                            _ _) (by simp)
      have hX1 : (𝒞              4 * 𝒥              (1 : Fin 3) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
        le_trans (𝓠                            _ _) (by simp)
      have hX2 : (𝒞              4 * 𝒥              (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
        le_trans (𝓠                            _ _) (by simp)
      have hle : Q1.totalDegree ≤ 1 :=
        le_trans (𝓢                            _ _) (max_le
          (le_trans (𝓢                            _ _) (max_le
            (le_trans (𝓢                            _ _) (max_le h1 hX0)) hX1)) hX2)
      omega
    have hQ2_ne : Q2 ≠ 0 := fun h => by
      have := congrArg (𝒜                 ![1, 0, 0]) h
      simp [Q2] at this
    have hQp_top : leadingHomog Qp = Q2 := by
      have hwt3 : ∀ d : Fin 3 →₀ ℕ, d.sum (fun _ e => e) = Finsupp.weight (1 : Fin 3 → ℕ) d := fun d => by
        simp [Finsupp.weight_apply, Finsupp.sum]
      have hQ2_self : Q2.homogeneousComponent 2 = Q2 := by
        ext d; rw [𝒹                                      ]
        by_cases hc : 𝓶                  d Q2 = 0
        · simp [hc]
        · have hd : Finsupp.degree d = 2 := by
            change d.sum (fun _ e => e) = 2
            rw [hwt3 d]; exact hQ2_hom hc
          simp [hd]
      have hcomp2 : Qp.homogeneousComponent 2 = Q2 := by
        rw [hQp_split, map_add, hQ2_self,
            𝓌                                         2 Q1 hQ1_deg, add_zero]
      have hle2 : Qp.totalDegree ≤ 2 := by
        rw [hQp_split]
        refine le_trans (𝓢                            _ _) (max_le ?_ (le_of_lt hQ1_deg))
        exact 𝓵             fun d hd => by rw [hwt3 d, hQ2_hom (𝒶.mp                            hd)]
      have hge2 : 2 ≤ Qp.totalDegree := by
        by_contra hlt
        exact hQ2_ne (hcomp2 ▸ 𝓌                                         2 Qp (not_le.mp hlt))
      rw [leadingHomog, le_antisymm hle2 hge2, hcomp2]
    rw [hQp_top] at hfac
    exact wishart_Q2_not_linear_factor c c₀ hc0 hc₀_pos ν lam hfac

end OMA.P_arxiv_2605_15395

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_15395.main :=
  ⟨P_arxiv_2605_15395.mvme_subset_mme, P_arxiv_2605_15395.mme_subset_mvme,
    fun _ => P_arxiv_2605_15395.mph_factorization, P_arxiv_2605_15395.mvph_strict_separation⟩
