import OMAStatements.S_mo_105512
import Mathlib
open Algebra renaming algebraMap_self → k8
open Complex renaming ofReal → zj,I → x5,star_def → xf,ofRealHom → xk,continuous_ofReal → q3,continuous_re → qe,ofReal_re → qh,ofReal_injective → qi,ofReal_pow → qs,conj_ofReal → jc,reCLM → jl,conjCLE → jp,re_sum → jw,ext → k0,conj_mul' → k2,zero_re → ke
open Finset renaming mem_univ → z2,sum_congr → z4,mem_filter → z8,univ → zb,sum_eq_single → zd,sum_eq_zero → zh,mem_image → zi,prod_congr → zm,sum_eq_single_of_mem → zt,mem_singleton → zu,subset_univ → zy,sum_add_distrib → x4,sum_subset → x7,prod_mul_distrib → x9,prod_eq_one → xa,prod_pow_eq_pow_sum → xc,prod_eq_single → xh,sum_insert → xi,mem_insert → xj,mul_sum → xo,image → xx,filter_eq_empty_iff → xz,finite_toSet → q2,single_le_sum → q9,sum_pair → qb,mem_biUnion → qd,prod_eq_zero → qn,induction → qo,prod_filter → qr,Icc → j3,sum_image → j7,mem_erase → j8,sum_le_sum_of_subset_of_nonneg → j9,prod_insert → je,subset_union_left → k6,sum_sub_distrib → ka,smul_sum → kc,prod_pow → kd
open Fintype renaming card_fin → jk,linearIndependent_iff → jo
open Function renaming Injective → qq
open Matrix renaming diagonal → z1,mul_apply → z5,of_apply → z6,one_apply_ne → zc,of → zn,mul_assoc → zr,star_eq_conjTranspose → x1,add_apply → x6,submatrix_apply → xb,mul_diagonal → xd,one_apply_eq → xg,mem_unitaryGroup_iff → xm,conjTranspose_apply → xp,map_apply → xq,mem_orthogonalGroup_iff → xr,diagonal_mul → xt,one_apply → xy,det_mul → q6,trace → qc,det_of_isUpperTriangular → qj,unitaryGroup → ql,det_diagonal → qm,transpose_apply → qt,orthogonalGroup → qu,nonsing_inv_mul → qv,mul_nonsing_inv → qw,diagonal_apply → qx,diag_apply → qz,diag → jf,transpose_mul → jn,mem_unitaryGroup_iff' → jr,charpoly_diagonal → k5,smul_mul → kb,det_one → ki
open MvPolynomial renaming coeff → z3,monomial → z7,eval → z9,X → za,smul_eq_C_mul → zf,C → zg,aeval → zk,coeff_monomial → zl,mem_support_iff → zp,coeff_sum → zq,coeff_smul → zs,notMem_support_iff → zw,aeval_X → zx,ext → zz,mem_restrictTotalDegree → x0,X_pow_eq_monomial → x3,coeff_zero → x8,induction_on → xe,le_totalDegree → xl,restrictTotalDegree → xn,rename → xs,support_monomial_subset → xu,support_nonempty → xw,lcoeff → q1,map_C → q4,support_sum → q5,monomial_mul → qf,monomial_zero' → j0,smul_monomial → j5,coeff_sub → jj,totalDegree_mul → jq,eval_X → js,eval_C → jt,eval_monomial → jy,support_smul → jz,support_mul → k3,eval_rename → k4
open Nat renaming succ_le_of_lt → ze,le_succ → zv,not_even_iff_odd → q8,le_of_lt_succ → qa,sub_add_cancel → qp,choose → j2,not_lt_zero → jd,pow_right_injective → jg,ne_of_lt → jh,lt_succ_of_lt → ji,sub_lt → jv,lt_succ_of_le → k1,succ_pos → k9,zero_le → kh
open Polynomial renaming C → zo,X → x2,eval_C → xv,eval_mul → q0,mem_roots → q7,eval_X → qg,coeff_map → j4,coeff_monomial → ja,eval_pow → jb,finsetSum_coeff → jx,aeval → k7,coeff_zero → kf
open Set renaming infinite_univ → qy,Infinite → j6,finite_singleton → jm,range → ju,univ → kg


open scoped Matrix BigOperators Classical Topology RealInnerProductSpace
open MeasureTheory Matrix MvPolynomial

namespace MO105512Proof

noncomputable section

abbrev Unitary (n : ℕ) := OMA.S_mo_105512.Unitary n
abbrev Orthogonal (n : ℕ) := OMA.S_mo_105512.Orthogonal n

private lemma continuous_integrable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ### Section 1: Compactness and Haar Measure Helpers -/

section HaarHelpers

private lemma secondCountable_matrix (m n : ℕ) (α : Type*) [TopologicalSpace α]
    [SecondCountableTopology α] : SecondCountableTopology (Matrix (Fin m) (Fin n) α) := by
  let e : Matrix (Fin m) (Fin n) α ≃ₜ (Fin m → Fin n → α) :=
    { toFun := fun M i j => M i j
      invFun := fun f => zn f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
        ((continuous_apply j).comp (continuous_apply i))
      continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
        ((continuous_apply j).comp (continuous_apply i)) }
  exact e.isInducing.secondCountableTopology

private lemma secondCountable_unitary (n : ℕ) : SecondCountableTopology (Unitary n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := secondCountable_matrix n n ℂ
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private lemma secondCountable_orthogonal (n : ℕ) : SecondCountableTopology (Orthogonal n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) := secondCountable_matrix n n ℝ
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private lemma isCompact_unitaryGroup (n : ℕ) :
    IsCompact (ql (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  let box : Set (Matrix (Fin n) (Fin n) ℂ) :=
    Set.pi kg fun _ => Set.pi kg fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed (ql (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have hEq : (ql (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {U | U * star U = 1} := by
      ext U
      exact xm
    rw [hEq]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hsub : (ql (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆ box := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : (U * Uᴴ) i i = 1 := by
      have h1 : U * Uᴴ = 1 := by
        simpa [x1] using (xm).mp hU
      simp [h1]
    have hsum : ∑ k : Fin n, ‖U i k‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmul
      simp only [z5, xp, jw,
        Complex.one_re] at hre
      rw [← hre]
      refine z4 rfl fun k _ => ?_
      rw [xf, Complex.mul_conj', ← qs, qh]
    have hle : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact q9 (fun k _ => sq_nonneg ‖U i k‖) (z2 j)
    nlinarith [norm_nonneg (U i j)]
  exact hbox.of_isClosed_subset hclosed hsub

private lemma isCompact_orthogonalGroup (n : ℕ) :
    IsCompact (qu (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi kg fun _ => Set.pi kg fun _ => Metric.closedBall (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) 1
  have hclosed : IsClosed (qu (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have hEq : (qu (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
        {O | O * star O = 1} := by
      ext O
      simpa [x1] using xr (Fin n) ℝ
    rw [hEq]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hsub : (qu (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆ box := by
    intro O hO i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : (O * Oᵀ) i i = 1 := by
      have h1 : O * Oᵀ = 1 := (xr (Fin n) ℝ).mp hO
      simp [h1]
    have hsum : ∑ k : Fin n, (O i k) ^ 2 = 1 := by
      simpa [z5, qt, sq] using hmul
    have hle : (O i j) ^ 2 ≤ 1 := by
      rw [← hsum]
      exact q9 (fun k _ => sq_nonneg (O i k)) (z2 j)
    have habs : |O i j| ≤ 1 := by
      nlinarith [sq_abs (O i j), abs_nonneg (O i j)]
    simpa [Real.norm_eq_abs] using habs
  exact hbox.of_isClosed_subset hclosed hsub

private lemma compactSpace_unitary (n : ℕ) : CompactSpace (Unitary n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup n)

private lemma compactSpace_orthogonal (n : ℕ) : CompactSpace (Orthogonal n) :=
  isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup n)

private lemma compact_haar_eq_of_left_invariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] : μ = ν := by
  let K₀ : TopologicalSpace.PositiveCompacts G :=
    { carrier := kg
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }
  have h1 : Measure.haarMeasure K₀ = μ :=
    (Measure.haarMeasure_eq_iff K₀ μ).mpr (by simp [K₀])
  have h2 : Measure.haarMeasure K₀ = ν :=
    (Measure.haarMeasure_eq_iff K₀ ν).mpr (by simp [K₀])
  exact h1.symm.trans h2

private lemma compact_haar_map_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] (g : G) :
    Measure.map (· * g) μ = μ := by
  have hm : Measurable (fun x : G => x * g) := (continuous_mul_const g).measurable
  have hprob : IsProbabilityMeasure (Measure.map (· * g) μ) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hleft : (Measure.map (· * g) μ).IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    rw [Measure.map_map (continuous_const_mul a).measurable hm]
    have hcomp : ((a * ·) ∘ (· * g)) = ((· * g) ∘ (a * ·)) := by
      ext x
      simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hm (continuous_const_mul a).measurable, map_mul_left_eq_self]
  exact compact_haar_eq_of_left_invariant (Measure.map (· * g) μ) μ

private lemma compact_haar_integral_mul_right {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (f : G → E) (hf : Continuous f) (g : G) :
    ∫ x, f (x * g) ∂μ = ∫ x, f x ∂μ := by
  have hm : Measurable (fun x : G => x * g) := (continuous_mul_const g).measurable
  have h := integral_map (μ := μ) hm.aemeasurable hf.aestronglyMeasurable
  rw [compact_haar_map_mul_right μ g] at h
  exact h.symm

private def unitaryConjEquiv (n : ℕ) : Unitary n ≃* Unitary n where
  toFun U := ⟨U.val.map (star : ℂ → ℂ), by
    rw [xm, x1]
    have hU : U.val * U.valᴴ = 1 := by
      simpa [x1] using (xm).mp U.2
    have h1 : (U.val * U.valᴴ).map (star : ℂ → ℂ) = (1 : Matrix (Fin n) (Fin n) ℂ).map star :=
      congrArg (fun M => M.map (star : ℂ → ℂ)) hU
    have hmap : (U.val.map (star : ℂ → ℂ)) * (U.val.map (star : ℂ → ℂ))ᴴ =
        (U.val * U.valᴴ).map (star : ℂ → ℂ) := by
      ext i j
      simp [z5, xp, map_sum, map_mul]
    rw [hmap, h1]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]⟩
  invFun U := ⟨U.val.map (star : ℂ → ℂ), by
    rw [xm, x1]
    have hU : U.val * U.valᴴ = 1 := by
      simpa [x1] using (xm).mp U.2
    have h1 : (U.val * U.valᴴ).map (star : ℂ → ℂ) = (1 : Matrix (Fin n) (Fin n) ℂ).map star :=
      congrArg (fun M => M.map (star : ℂ → ℂ)) hU
    have hmap : (U.val.map (star : ℂ → ℂ)) * (U.val.map (star : ℂ → ℂ))ᴴ =
        (U.val * U.valᴴ).map (star : ℂ → ℂ) := by
      ext i j
      simp [z5, xp, map_sum, map_mul]
    rw [hmap, h1]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]⟩
  left_inv U := by
    ext i j
    simp
  right_inv U := by
    ext i j
    simp
  map_mul' U V := by
    ext i j
    simp [z5, map_sum, map_mul]

private lemma continuous_unitaryConjEquiv (n : ℕ) : Continuous (unitaryConjEquiv n) := by
  refine Continuous.subtype_mk ?_ _
  have hval : Continuous (fun U : Unitary n => (U.val : Fin n → Fin n → ℂ)) :=
    continuous_subtype_val
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hij : Continuous (fun U : Unitary n => U.val i j) :=
    continuous_pi_iff.mp (continuous_pi_iff.mp hval i) j
  exact Complex.continuous_conj.comp hij

private lemma unitary_haar_map_conj {n : ℕ}
    [MeasurableSpace (Unitary n)] [BorelSpace (Unitary n)]
    (μ : Measure (Unitary n)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    Measure.map (unitaryConjEquiv n) μ = μ := by
  have : CompactSpace (Unitary n) := compactSpace_unitary n
  have : SecondCountableTopology (Unitary n) := secondCountable_unitary n
  have hm : Measurable (unitaryConjEquiv n) := (continuous_unitaryConjEquiv n).measurable
  have hprob : IsProbabilityMeasure (Measure.map (unitaryConjEquiv n) μ) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hleft : (Measure.map (unitaryConjEquiv n) μ).IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    rw [Measure.map_map (continuous_const_mul a).measurable hm]
    have hcomp : ((a * ·) ∘ unitaryConjEquiv n) =
        (unitaryConjEquiv n ∘ ((unitaryConjEquiv n).symm a * ·)) := by
      ext U
      simp [map_mul]
    rw [hcomp, ← Measure.map_map hm (continuous_const_mul _).measurable, map_mul_left_eq_self]
  exact compact_haar_eq_of_left_invariant (Measure.map (unitaryConjEquiv n) μ) μ

private lemma orthogonal_det_eq_one_or_neg_one {m : ℕ} (O : Orthogonal m) :
    O.val.det = 1 ∨ O.val.det = -1 := by
  have h1 : O.val * O.valᵀ = 1 := (xr (Fin m) ℝ).mp O.2
  have hdet : O.val.det * O.val.det = 1 := by
    have := congrArg Matrix.det h1
    simpa [q6, Matrix.det_transpose, ki] using this
  have hsq : (O.val.det - 1) * (O.val.det + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hsq with h | h
  · left; linarith
  · right; linarith

private def orthogonalReflection (m : ℕ) : Orthogonal m :=
  ⟨z1 (fun i : Fin m => if i.val = 0 then (-1 : ℝ) else 1), by
    rw [xr]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i.val = 0 <;> simp [z5, z1, h0]
    · simp [z5, z1, hij]⟩

private lemma orthogonalReflection_det (m : ℕ) (hm : 0 < m) :
    (orthogonalReflection m).val.det = -1 := by
  simp only [orthogonalReflection, qm]
  let z0 : Fin m := ⟨0, hm⟩
  have h0 : z0 ∈ (zb : Finset (Fin m)) := z2 z0
  rw [← Finset.mul_prod_erase zb (fun i : Fin m => if i.val = 0 then (-1 : ℝ) else 1) h0]
  have hrest : ∏ x ∈ zb.erase z0, (if x.val = 0 then (-1 : ℝ) else 1) = 1 := by
    refine xa fun x hx => ?_
    have hne : x ≠ z0 := Finset.ne_of_mem_erase hx
    have hval : x.val ≠ 0 := fun hv => hne (Fin.ext hv)
    simp [hval]
  rw [hrest, mul_one]
  simp [z0]

private lemma orthogonal_measure_negative {m : ℕ} (hm : 0 < m)
    [MeasurableSpace (Orthogonal m)] [BorelSpace (Orthogonal m)]
    (ν : Measure (Orthogonal m)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν {O : Orthogonal m | O.val.det = -1} = 1 / 2 := by
  let posSet : Set (Orthogonal m) := {O | O.val.det = 1}
  let negSet : Set (Orthogonal m) := {O | O.val.det = -1}
  have hdet_cont : Continuous (fun O : Orthogonal m => O.val.det) :=
    continuous_subtype_val.matrix_det
  have hpos_m : MeasurableSet posSet := (isClosed_eq hdet_cont continuous_const).measurableSet
  have hneg_m : MeasurableSet negSet := (isClosed_eq hdet_cont continuous_const).measurableSet
  have hdisj : Disjoint posSet negSet := by
    rw [Set.disjoint_left]
    intro O h1 h2
    have : (1 : ℝ) = -1 := h1.symm.trans h2
    norm_num at this
  have hunion : posSet ∪ negSet = kg := by
    ext O
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact orthogonal_det_eq_one_or_neg_one O
  let R := orthogonalReflection m
  have hRdet : R.val.det = -1 := orthogonalReflection_det m hm
  have hpre : (R * ·) ⁻¹' negSet = posSet := by
    ext O
    change (R.val * O.val).det = -1 ↔ O.val.det = 1
    rw [q6, hRdet]
    constructor <;> intro h <;> linarith
  have heq : ν posSet = ν negSet := by
    rw [← hpre, ← Measure.map_apply (continuous_const_mul R).measurable hneg_m, map_mul_left_eq_self]
  have hsum : ν posSet + ν negSet = 1 := by
    rw [← measure_union hdisj hneg_m, hunion, measure_univ]
  rw [heq] at hsum
  have h2 : (2 : ENNReal) * ν negSet = 1 := by
    rw [two_mul]
    exact hsum
  calc ν negSet = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * ν negSet) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ENNReal)⁻¹ * 1 := by rw [h2]
    _ = 1 / 2 := by rw [mul_one, one_div]

private lemma orthogonal_integral_negative {m : ℕ} (hm : 0 < m)
    [MeasurableSpace (Orthogonal m)] [BorelSpace (Orthogonal m)]
    (ν : Measure (Orthogonal m)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
    (f : Orthogonal m → ℂ) :
    ∫ O, f O ∂((ν {O : Orthogonal m | O.val.det = -1})⁻¹ •
        ν.restrict {O : Orthogonal m | O.val.det = -1}) =
      ∫ O, (1 - (O.val.det : ℂ)) * f O ∂ν := by
  let negSet : Set (Orthogonal m) := {O | O.val.det = -1}
  have hdet_cont : Continuous (fun O : Orthogonal m => O.val.det) :=
    continuous_subtype_val.matrix_det
  have hneg_m : MeasurableSet negSet := (isClosed_eq hdet_cont continuous_const).measurableSet
  have hmeas : ν negSet = 1 / 2 := orthogonal_measure_negative hm ν
  have hinv : (ν negSet)⁻¹ = (2 : ENNReal) := by
    rw [hmeas, one_div, inv_inv]
  rw [hinv, integral_smul_measure]
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  rw [h2, ← integral_indicator hneg_m, ← integral_smul]
  congr 1
  ext O
  rcases orthogonal_det_eq_one_or_neg_one O with h1 | hneg
  · have hnot : O ∉ negSet := by
      change O.val.det ≠ -1
      rw [h1]
      norm_num
    simp [Set.indicator_of_notMem hnot, h1]
  · have hmem : O ∈ negSet := hneg
    simp only [Set.indicator_of_mem hmem, hneg, Complex.ofReal_neg, Complex.ofReal_one,
      sub_neg_eq_add, Complex.real_smul, Complex.ofReal_ofNat]
    ring

end HaarHelpers

/-! ### Section 2: Polynomial Vanishing, Cayley Zariski Density, LDU, and Real LQ -/

section AlgebraicTools

private lemma mvPoly_eq_zero_of_eval_real_fin :
    ∀ (N : ℕ) (p : MvPolynomial (Fin N) ℂ),
      (∀ x : Fin N → ℝ, z9 (fun i => (x i : ℂ)) p = 0) → p = 0 := by
  intro N
  induction N with
  | zero =>
    intro p hp
    have h0 : z9 (fun _ : Fin 0 => ((0 : ℝ) : ℂ)) p = 0 := hp (fun _ => 0)
    have hC : p = zg (p.coeff 0) := by
      ext m
      have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl]
    have hconst : p.coeff 0 = 0 := by
      have h1 := congrArg (z9 (fun _ : Fin 0 => ((0 : ℝ) : ℂ))) hC
      rw [h0, jt] at h1
      exact h1.symm
    rw [hC, hconst, map_zero]
  | succ N ih =>
    intro p hp
    let q : Polynomial (MvPolynomial (Fin N) ℂ) := MvPolynomial.finSuccEquiv ℂ N p
    suffices hq : q = 0 by
      exact (MvPolynomial.finSuccEquiv ℂ N).injective (by simpa [q] using hq)
    apply Polynomial.ext
    intro d
    rw [kf]
    apply ih
    intro y
    let r : Polynomial ℂ := q.map (z9 (fun i => (y i : ℂ)))
    have hr_zero : ∀ t : ℝ, r.eval (t : ℂ) = 0 := by
      intro t
      have hEval := MvPolynomial.eval_eq_eval_mv_eval'
        (s := fun i => (y i : ℂ)) (y := (t : ℂ)) (f := p)
      have hcons : (Fin.cons (t : ℂ) (fun i => (y i : ℂ))) =
          (fun i : Fin (N + 1) => ((Fin.cons (α := fun _ => ℝ) t y i : ℝ) : ℂ)) := by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      have hp0 : z9 (Fin.cons (t : ℂ) (fun i => (y i : ℂ))) p = 0 := by
        rw [hcons]
        exact hp (Fin.cons t y)
      simpa [r, q, Polynomial.eval_map, Polynomial.eval₂_at_apply, hEval] using hp0
    have hr : r = 0 := by
      by_contra hne
      have hinf : j6 {z : ℂ | r.eval z = 0} := by
        refine j6.mono ?_ (Set.infinite_range_of_injective qi)
        rintro _ ⟨t, rfl⟩
        exact hr_zero t
      have hfin : ({z : ℂ | r.eval z = 0}).Finite := by
        have hsub : {z : ℂ | r.eval z = 0} ⊆ (r.roots.toFinset : Set ℂ) := by
          intro z hz
          simp only [Finset.mem_coe, Multiset.mem_toFinset, q7 hne]
          exact hz
        exact (q2 _).subset hsub
      exact hinf hfin
    have hcoeff : r.coeff d = 0 := by simp [hr]
    simpa [r, j4] using hcoeff

private lemma mvPoly_eq_zero_of_eval_real {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ)
    (hp : ∀ x : ι → ℝ, z9 (fun i => (x i : ℂ)) p = 0) : p = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let p' : MvPolynomial (Fin (Fintype.card ι)) ℂ := xs e p
  have hp' : p' = 0 := by
    apply mvPoly_eq_zero_of_eval_real_fin
    intro x
    rw [k4]
    exact hp (x ∘ e)
  exact (MvPolynomial.rename_injective e e.injective) (by simpa [p'] using hp')

private lemma mvPoly_eq_zero_of_eval_ne_zero {ι : Type*} [Fintype ι]
    (p q : MvPolynomial ι ℂ) (hq : q ≠ 0)
    (hp : ∀ x : ι → ℂ, z9 x q ≠ 0 → z9 x p = 0) : p = 0 := by
  have hmul : p * q = 0 := by
    apply mvPoly_eq_zero_of_eval_real
    intro x
    rw [map_mul]
    by_cases hqx : z9 (fun i => (x i : ℂ)) q = 0
    · simp [hqx]
    · simp [hp _ hqx]
  exact (mul_eq_zero.mp hmul).resolve_right hq

private def matEval {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    MvPolynomial (Fin m × Fin m) ℂ →ₐ[ℂ] ℂ :=
  zk (fun p : Fin m × Fin m => X p.1 p.2)

private lemma matEval_eq_eval {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (p : MvPolynomial (Fin m × Fin m) ℂ) :
    matEval X p = z9 (fun ij : Fin m × Fin m => X ij.1 ij.2) p := rfl

private lemma skewHermitian_one_sub_isUnit {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : Aᴴ = -A) : IsUnit (1 - A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = v := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ v - A *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_eq
    rw [Matrix.one_mulVec] at h1
    exact (sub_eq_zero.mp h1).symm
  have hinner : dotProduct (star v) (A *ᵥ v) = dotProduct (star v) v := by
    rw [hAv]
  have hskew : dotProduct (star v) (A *ᵥ v) = -dotProduct (star v) v := by
    have h1 : dotProduct (star v) (A *ᵥ v) = star (dotProduct (star v) (Aᴴ *ᵥ v)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, xp,
        xo, star_sum, star_mul', star_star]
      rw [Finset.sum_comm (s := (zb : Finset (Fin m))) (t := zb)]
      refine z4 rfl fun i _ => z4 rfl fun j _ => ?_
      ring
    rw [h1, hA, Matrix.neg_mulVec, dotProduct_neg, star_neg, hAv]
    congr 1
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    refine z4 rfl fun i _ => mul_comm _ _
  have hzero : dotProduct (star v) v = 0 := by
    linear_combination (hinner.symm.trans hskew) / 2
  have hnorm : ∑ i : Fin m, ‖v i‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hzero
    simp only [dotProduct, Pi.star_apply, jw, ke] at hre
    rw [← hre]
    refine z4 rfl fun i _ => ?_
    rw [xf, k2, ← qs, qh]
  have hv0 : v = 0 := by
    ext i
    have hi : ‖v i‖ ^ 2 = 0 := by
      have hle : ‖v i‖ ^ 2 ≤ ∑ j : Fin m, ‖v j‖ ^ 2 :=
        q9 (fun j _ => sq_nonneg ‖v j‖) (z2 i)
      linarith [sq_nonneg ‖v i‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  exact hv_ne hv0

private lemma cayley_mem_unitaryGroup {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : Aᴴ = -A) : (1 + A) * (1 - A)⁻¹ ∈ ql (Fin m) ℂ := by
  have hu : IsUnit (1 - A).det := skewHermitian_one_sub_isUnit A hA
  have h1A_inv : (1 - A) * (1 - A)⁻¹ = 1 := qw (1 - A) hu
  have h1A_inv' : (1 - A)⁻¹ * (1 - A) = 1 := qv (1 - A) hu
  have hu' : IsUnit (1 + A).det := by
    have hneg : (-A)ᴴ = -(-A) := by simp [hA]
    simpa [sub_neg_eq_add] using skewHermitian_one_sub_isUnit (-A) hneg
  have h1pA_inv : (1 + A) * (1 + A)⁻¹ = 1 := qw (1 + A) hu'
  have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
    noncomm_ring
  have hcomm_inv : (1 - A)⁻¹ * (1 + A) = (1 + A) * (1 - A)⁻¹ := by
    calc (1 - A)⁻¹ * (1 + A)
        = (1 - A)⁻¹ * (1 + A) * ((1 - A) * (1 - A)⁻¹) := by rw [h1A_inv, mul_one]
      _ = (1 - A)⁻¹ * ((1 + A) * (1 - A)) * (1 - A)⁻¹ := by simp [mul_assoc]
      _ = (1 - A)⁻¹ * ((1 - A) * (1 + A)) * (1 - A)⁻¹ := by rw [hcomm]
      _ = ((1 - A)⁻¹ * (1 - A)) * (1 + A) * (1 - A)⁻¹ := by simp [mul_assoc]
      _ = (1 + A) * (1 - A)⁻¹ := by rw [h1A_inv', one_mul]
  have hstar_inv : ((1 - A)⁻¹)ᴴ = (1 + A)⁻¹ := by
    have hmul : (1 + A) * ((1 - A)⁻¹)ᴴ = 1 := by
      have h1 : ((1 - A)⁻¹ * (1 - A))ᴴ = (1 : Matrix (Fin m) (Fin m) ℂ)ᴴ :=
        congrArg conjTranspose h1A_inv'
      simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hA, sub_neg_eq_add] at h1
      exact h1
    calc ((1 - A)⁻¹)ᴴ = (1 + A)⁻¹ * ((1 + A) * ((1 - A)⁻¹)ᴴ) := by
          rw [← mul_assoc, qv _ hu', one_mul]
      _ = (1 + A)⁻¹ := by rw [hmul, mul_one]
  rw [xm, x1]
  calc ((1 + A) * (1 - A)⁻¹) * ((1 + A) * (1 - A)⁻¹)ᴴ
      = (1 + A) * (1 - A)⁻¹ * (((1 - A)⁻¹)ᴴ * (1 + A)ᴴ) := by rw [conjTranspose_mul]
    _ = (1 + A) * (1 - A)⁻¹ * ((1 + A)⁻¹ * (1 - A)) := by
          rw [hstar_inv, conjTranspose_add, conjTranspose_one, hA, sub_eq_add_neg]
    _ = (1 - A)⁻¹ * ((1 + A) * (1 + A)⁻¹) * (1 - A) := by
          rw [← hcomm_inv]; simp [mul_assoc]
    _ = 1 := by rw [h1pA_inv, mul_one, h1A_inv']

private def skewParam {m : ℕ} (z : Fin m × Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  zn fun i j =>
    if i = j then x5 * z (i, i)
    else if i < j then z (i, j) + x5 * z (j, i)
    else -z (j, i) + x5 * z (i, j)

private lemma skewParam_skewHermitian_of_real {m : ℕ} (x : Fin m × Fin m → ℝ) :
    (skewParam (fun p => (x p : ℂ)))ᴴ = -skewParam (fun p => (x p : ℂ)) := by
  ext i j
  simp only [conjTranspose_apply, skewParam, z6]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : j ≠ i := hij.ne'
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp [hij, hij.ne, hne, hnot, Complex.conj_I, jc]
    ring
  · simp [Complex.conj_I, jc]
  · have hne : i ≠ j := hji.ne'
    have hnot : ¬ i < j := not_lt.mpr hji.le
    simp [hji, hji.ne, hne, hnot, Complex.conj_I, jc]
    ring

private lemma skewParam_surjective {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ∃ z : Fin m × Fin m → ℂ, skewParam z = A := by
  refine ⟨fun p =>
    if p.1 = p.2 then -x5 * A p.1 p.1
    else if p.1 < p.2 then (A p.1 p.2 - A p.2 p.1) / 2
    else -x5 * (A p.1 p.2 + A p.2 p.1) / 2, ?_⟩
  ext i j
  simp only [skewParam, z6]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne1 : i ≠ j := hij.ne
    have hne2 : j ≠ i := hij.ne'
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp only [hne1, ↓reduceIte, hij, hne2, hnot]
    have hI2 : x5 * (-x5) = 1 := by simp
    linear_combination ((A j i + A i j) / 2) * hI2
  · simp only [↓reduceIte]
    have hI2 : x5 * (-x5) = 1 := by simp
    linear_combination A i i * hI2
  · have hne1 : i ≠ j := hji.ne'
    have hne2 : j ≠ i := hji.ne
    have hnot : ¬ i < j := not_lt.mpr hji.le
    simp only [hne1, ↓reduceIte, hnot, hne2, hji]
    have hI2 : x5 * (-x5) = 1 := by simp
    linear_combination ((A i j + A j i) / 2) * hI2

private lemma matPoly_eq_zero_of_eval_unitary {m : ℕ} (p : MvPolynomial (Fin m × Fin m) ℂ)
    (hp : ∀ U : Unitary m, matEval U.val p = 0) : p = 0 := by
  let R := MvPolynomial (Fin m × Fin m) ℂ
  let A_poly : Matrix (Fin m) (Fin m) R := zn fun i j =>
    if i = j then zg x5 * za (i, i)
    else if i < j then za (i, j) + zg x5 * za (j, i)
    else -za (j, i) + zg x5 * za (i, j)
  let detPoly : R := (1 - A_poly).det
  let numMat : Matrix (Fin m) (Fin m) R := (1 + A_poly) * (1 - A_poly).adjugate
  let d : ℕ := p.totalDegree
  let Q : R := ∑ s ∈ p.support,
    zg (p.coeff s) * detPoly ^ (d - s.sum (fun _ n => n)) *
      ∏ ij ∈ s.support, (numMat ij.1 ij.2) ^ (s ij)
  have hQ_eval : ∀ z : Fin m × Fin m → ℂ,
      IsUnit (1 - skewParam z).det →
      z9 z Q =
        ((1 - skewParam z).det) ^ d *
          matEval ((1 + skewParam z) * (1 - skewParam z)⁻¹) p := by
    intro z hz
    have hA_ev : (z9 z).mapMatrix A_poly = skewParam z := by
      ext i j
      simp only [RingHom.mapMatrix_apply, xq, A_poly, skewParam, z6]
      split_ifs <;> simp
    have h1mA_ev : (z9 z).mapMatrix (1 - A_poly) = 1 - skewParam z := by
      rw [map_sub, map_one, hA_ev]
    have h1pA_ev : (z9 z).mapMatrix (1 + A_poly) = 1 + skewParam z := by
      rw [map_add, map_one, hA_ev]
    have hdet_ev : z9 z detPoly = (1 - skewParam z).det := by
      dsimp only [detPoly]
      rw [← h1mA_ev, RingHom.map_det]
    have hnum_ev : ∀ i j, z9 z (numMat i j) =
        (1 - skewParam z).det * ((1 + skewParam z) * (1 - skewParam z)⁻¹) i j := by
      intro i j
      have hmap : (z9 z).mapMatrix numMat =
          (1 + skewParam z) * (1 - skewParam z).adjugate := by
        dsimp only [numMat]
        rw [map_mul, h1pA_ev, RingHom.map_adjugate, h1mA_ev]
      have hadj : (1 - skewParam z).adjugate =
          (1 - skewParam z).det • (1 - skewParam z)⁻¹ := by
        rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hz, one_smul]
      have := congrArg (fun M => M i j) hmap
      rw [RingHom.mapMatrix_apply, xq, hadj, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul] at this
      exact this
    have hQ_sum : z9 z Q = ∑ s ∈ p.support,
        p.coeff s * ((1 - skewParam z).det) ^ (d - s.sum (fun _ n => n)) *
          ∏ ij ∈ s.support,
            ((1 - skewParam z).det * ((1 + skewParam z) * (1 - skewParam z)⁻¹) ij.1 ij.2) ^
              (s ij) := by
      dsimp only [Q]
      rw [map_sum]
      refine z4 rfl fun s hs => ?_
      rw [map_mul, map_mul, jt, map_pow, hdet_ev, map_prod]
      congr 1
      refine zm rfl fun ij _ => ?_
      rw [map_pow, hnum_ev]
    rw [hQ_sum, matEval_eq_eval, MvPolynomial.eval_eq', xo]
    refine z4 rfl fun s hs => ?_
    have hle : s.sum (fun _ n => n) ≤ d := xl hs
    have hprod_split :
        ∏ ij ∈ s.support,
          ((1 - skewParam z).det * ((1 + skewParam z) * (1 - skewParam z)⁻¹) ij.1 ij.2) ^ (s ij) =
        ((1 - skewParam z).det) ^ (s.sum (fun _ n => n)) *
          ∏ ij ∈ s.support, (((1 + skewParam z) * (1 - skewParam z)⁻¹) ij.1 ij.2) ^ (s ij) := by
      simp_rw [mul_pow, x9, xc]
      rfl
    have hprod_univ :
        ∏ ij ∈ s.support, (((1 + skewParam z) * (1 - skewParam z)⁻¹) ij.1 ij.2) ^ (s ij) =
        ∏ ij : Fin m × Fin m, (((1 + skewParam z) * (1 - skewParam z)⁻¹) ij.1 ij.2) ^ (s ij) := by
      refine Finset.prod_subset (zy _) fun ij _ hij => ?_
      have h0 : s ij = 0 := Finsupp.notMem_support_iff.mp hij
      rw [h0, pow_zero]
    rw [hprod_split, hprod_univ]
    have hpow : ((1 - skewParam z).det) ^ (d - s.sum (fun _ n => n)) *
        ((1 - skewParam z).det) ^ (s.sum (fun _ n => n)) =
        ((1 - skewParam z).det) ^ d := by
      rw [← pow_add, qp hle]
    calc p.coeff s * (1 - skewParam z).det ^ (d - s.sum fun _ n => n) *
          ((1 - skewParam z).det ^ s.sum (fun _ n => n) *
            ∏ ij : Fin m × Fin m, ((1 + skewParam z) * (1 - skewParam z)⁻¹) ij.1 ij.2 ^ s ij)
        = p.coeff s * ((1 - skewParam z).det ^ (d - s.sum fun _ n => n) *
            (1 - skewParam z).det ^ s.sum (fun _ n => n)) *
            ∏ ij : Fin m × Fin m, ((1 + skewParam z) * (1 - skewParam z)⁻¹) ij.1 ij.2 ^ s ij := by
              ring
      _ = (1 - skewParam z).det ^ d *
          (p.coeff s *
            ∏ ij : Fin m × Fin m, ((1 + skewParam z) * (1 - skewParam z)⁻¹) ij.1 ij.2 ^ s ij) := by
              rw [hpow]; ring
  have hQ_zero : Q = 0 := by
    apply mvPoly_eq_zero_of_eval_real
    intro x
    have hskew := skewParam_skewHermitian_of_real x
    have hu := skewHermitian_one_sub_isUnit _ hskew
    rw [hQ_eval _ hu]
    have hmem := cayley_mem_unitaryGroup _ hskew
    have hp0 := hp ⟨_, hmem⟩
    simp [hp0]
  let Xmat : Matrix (Fin m) (Fin m) R := zn fun i j => za (i, j)
  let qZ : R := (1 + Xmat).det
  have hqZ_eval : ∀ x : Fin m × Fin m → ℂ,
      z9 x qZ = (1 + zn fun i j => x (i, j)).det := by
    intro x
    dsimp only [qZ]
    have hmap : (z9 x).mapMatrix (1 + Xmat) =
        1 + zn (fun i j => x (i, j)) := by
      rw [map_add, map_one]
      ext i j
      simp [RingHom.mapMatrix_apply, xq, Xmat]
    rw [← hmap, RingHom.map_det]
  have hqZ_ne : qZ ≠ 0 := by
    intro h0
    let oneVec : Fin m × Fin m → ℂ := fun ij => (1 : Matrix (Fin m) (Fin m) ℂ) ij.1 ij.2
    have h1 : z9 oneVec qZ = 0 := by simp [h0]
    rw [hqZ_eval oneVec] at h1
    have hmat : (1 : Matrix (Fin m) (Fin m) ℂ) + zn (fun i j => oneVec (i, j)) =
        z1 (fun _ : Fin m => (2 : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [oneVec, z1]; ring
      · simp [hij, oneVec, z1]
    rw [hmat, qm] at h1
    simp only [Finset.prod_const, Finset.card_univ, jk] at h1
    exact pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0) h1
  apply mvPoly_eq_zero_of_eval_ne_zero p qZ hqZ_ne
  intro x hqx
  let Z : Matrix (Fin m) (Fin m) ℂ := zn fun i j => x (i, j)
  have hZdet : (1 + Z).det ≠ 0 := by
    rwa [← hqZ_eval x]
  have hZu : IsUnit (1 + Z).det := isUnit_iff_ne_zero.mpr hZdet
  let A : Matrix (Fin m) (Fin m) ℂ := (Z - 1) * (1 + Z)⁻¹
  have h1mA : 1 - A = (2 : ℂ) • (1 + Z)⁻¹ := by
    have h1 : (1 + Z) * (1 + Z)⁻¹ = 1 := qw _ hZu
    have hsub : (1 + Z) - (Z - 1) = (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    calc 1 - (Z - 1) * (1 + Z)⁻¹
        = (1 + Z) * (1 + Z)⁻¹ - (Z - 1) * (1 + Z)⁻¹ := by rw [h1]
      _ = ((1 + Z) - (Z - 1)) * (1 + Z)⁻¹ := (sub_mul (1 + Z) (Z - 1) (1 + Z)⁻¹).symm
      _ = ((2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) * (1 + Z)⁻¹ := by rw [hsub]
      _ = (2 : ℂ) • (1 + Z)⁻¹ := by rw [kb, one_mul]
  have h1pA : 1 + A = (2 : ℂ) • (Z * (1 + Z)⁻¹) := by
    have h1 : (1 + Z) * (1 + Z)⁻¹ = 1 := qw _ hZu
    have hadd : (1 + Z) + (Z - 1) = (2 : ℂ) • Z := by
      ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
    calc 1 + (Z - 1) * (1 + Z)⁻¹
        = (1 + Z) * (1 + Z)⁻¹ + (Z - 1) * (1 + Z)⁻¹ := by rw [h1]
      _ = ((1 + Z) + (Z - 1)) * (1 + Z)⁻¹ := (add_mul (1 + Z) (Z - 1) (1 + Z)⁻¹).symm
      _ = ((2 : ℂ) • Z) * (1 + Z)⁻¹ := by rw [hadd]
      _ = (2 : ℂ) • (Z * (1 + Z)⁻¹) := by rw [kb]
  have h1mA_u : IsUnit (1 - A).det := by
    rw [h1mA, Matrix.det_smul, jk, Matrix.det_nonsing_inv]
    exact (IsUnit.pow m (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0))).mul hZu.ringInverse
  have hcayley : (1 + A) * (1 - A)⁻¹ = Z := by
    have hinv2 : (1 - A)⁻¹ = ((2 : ℂ)⁻¹) • (1 + Z) := by
      have hmul : (1 - A) * (((2 : ℂ)⁻¹) • (1 + Z)) = 1 := by
        rw [h1mA, kb, Matrix.mul_smul, smul_smul,
          mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, qv _ hZu]
      calc (1 - A)⁻¹ = (1 - A)⁻¹ * ((1 - A) * (((2 : ℂ)⁻¹) • (1 + Z))) := by rw [hmul, mul_one]
        _ = ((1 - A)⁻¹ * (1 - A)) * (((2 : ℂ)⁻¹) • (1 + Z)) := by rw [mul_assoc]
        _ = ((2 : ℂ)⁻¹) • (1 + Z) := by rw [qv _ h1mA_u, one_mul]
    rw [h1pA, hinv2, kb, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, mul_assoc,
      qv _ hZu, mul_one]
  obtain ⟨z, hz⟩ := skewParam_surjective A
  have hQ0 : z9 z Q = 0 := by simp [hQ_zero]
  have hev := hQ_eval z (by rwa [hz])
  rw [hQ0, hz, hcayley] at hev
  have hdet_pow : ((1 - A).det) ^ d ≠ 0 := pow_ne_zero d h1mA_u.ne_zero
  have hmat0 : matEval Z p = 0 := (mul_eq_zero.mp hev.symm).resolve_left hdet_pow
  simpa [matEval_eq_eval, Z] using hmat0

private def IsUnitLowerTri {m : ℕ} {R : Type*} [Zero R] [One R] (L : Matrix (Fin m) (Fin m) R) :
    Prop :=
  (∀ i : Fin m, L i i = 1) ∧ (∀ i j : Fin m, i < j → L i j = 0)

private def IsUnitUpperTri {m : ℕ} {R : Type*} [Zero R] [One R] (U : Matrix (Fin m) (Fin m) R) :
    Prop :=
  (∀ i : Fin m, U i i = 1) ∧ (∀ i j : Fin m, j < i → U i j = 0)

private def leadingMinor {m : ℕ} {R : Type*} [CommRing R] (k : Fin m)
    (X : Matrix (Fin m) (Fin m) R) : R :=
  (X.submatrix (Fin.castLE (ze k.isLt))
    (Fin.castLE (ze k.isLt))).det

private lemma leadingMinor_mul_unitLower_left {m : ℕ} {R : Type*} [CommRing R]
    (k : Fin m) (L X : Matrix (Fin m) (Fin m) R) (hL : IsUnitLowerTri L) :
    leadingMinor k (L * X) = leadingMinor k X := by
  dsimp only [leadingMinor]
  let f : Fin (k.val + 1) → Fin m := Fin.castLE (ze k.isLt)
  have hsub : (L * X).submatrix f f = (L.submatrix f f) * (X.submatrix f f) := by
    ext i j
    simp only [xb, z5]
    rw [← x7 (zy (xx f zb))]
    · rw [j7 (fun a _ b _ h => Fin.castLE_injective _ h)]
    · intro r _ hr
      have hgt : f i < r := by
        by_contra hle
        have hle' : r ≤ f i := not_lt.mp hle
        apply hr
        have hrlt : r.val < k.val + 1 := lt_of_le_of_lt hle' i.isLt
        refine zi.mpr ⟨⟨r.val, hrlt⟩, z2 _, ?_⟩
        ext; rfl
      rw [hL.2 (f i) r hgt, zero_mul]
  rw [hsub, q6]
  have hdetL : (L.submatrix f f).det = 1 := by
    have htri : (L.submatrix f f).IsLowerTriangular := by
      intro i j hij
      exact hL.2 (f i) (f j) (Fin.lt_def.mpr hij)
    rw [Matrix.det_of_isLowerTriangular _ htri]
    refine xa fun i _ => hL.1 (f i)
  rw [hdetL, one_mul]

private lemma leadingMinor_mul_unitUpper_right {m : ℕ} {R : Type*} [CommRing R]
    (k : Fin m) (X U : Matrix (Fin m) (Fin m) R) (hU : IsUnitUpperTri U) :
    leadingMinor k (X * U) = leadingMinor k X := by
  dsimp only [leadingMinor]
  let f : Fin (k.val + 1) → Fin m := Fin.castLE (ze k.isLt)
  have hsub : (X * U).submatrix f f = (X.submatrix f f) * (U.submatrix f f) := by
    ext i j
    simp only [xb, z5]
    rw [← x7 (zy (xx f zb))]
    · rw [j7 (fun a _ b _ h => Fin.castLE_injective _ h)]
    · intro r _ hr
      have hgt : f j < r := by
        by_contra hle
        have hle' : r ≤ f j := not_lt.mp hle
        apply hr
        have hrlt : r.val < k.val + 1 := lt_of_le_of_lt hle' j.isLt
        refine zi.mpr ⟨⟨r.val, hrlt⟩, z2 _, ?_⟩
        ext; rfl
      rw [hU.2 r (f j) hgt, mul_zero]
  rw [hsub, q6]
  have hdetU : (U.submatrix f f).det = 1 := by
    have htri : (U.submatrix f f).IsUpperTriangular := by
      intro i j hij
      exact hU.2 (f i) (f j) (Fin.lt_def.mpr hij)
    rw [qj htri]
    refine xa fun i _ => hU.1 (f i)
  rw [hdetU, mul_one]

private lemma leadingMinor_mul_diagonal_left {m : ℕ} {R : Type*} [CommRing R]
    (k : Fin m) (d : Fin m → R) (X : Matrix (Fin m) (Fin m) R) :
    leadingMinor k (z1 d * X) =
      (∏ i : Fin (k.val + 1), d (Fin.castLE (ze k.isLt) i)) *
        leadingMinor k X := by
  dsimp only [leadingMinor]
  let f : Fin (k.val + 1) → Fin m := Fin.castLE (ze k.isLt)
  have hsub : (z1 d * X).submatrix f f =
      z1 (d ∘ f) * X.submatrix f f := by
    ext i j
    simp [xt]
  rw [hsub, q6, qm]
  rfl

private lemma leadingMinor_mul_diagonal_right {m : ℕ} {R : Type*} [CommRing R]
    (k : Fin m) (X : Matrix (Fin m) (Fin m) R) (d : Fin m → R) :
    leadingMinor k (X * z1 d) =
      leadingMinor k X *
        (∏ i : Fin (k.val + 1), d (Fin.castLE (ze k.isLt) i)) := by
  dsimp only [leadingMinor]
  let f : Fin (k.val + 1) → Fin m := Fin.castLE (ze k.isLt)
  have hsub : (X * z1 d).submatrix f f =
      X.submatrix f f * z1 (d ∘ f) := by
    ext i j
    simp [xd]
  rw [hsub, q6, qm]
  rfl

private lemma leadingMinor_one {m : ℕ} {R : Type*} [CommRing R] (k : Fin m) :
    leadingMinor k (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  dsimp only [leadingMinor]
  have hsub : (1 : Matrix (Fin m) (Fin m) R).submatrix
      (Fin.castLE (ze k.isLt)) (Fin.castLE (ze k.isLt)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Fin.castLE (ze k.isLt) i ≠
          Fin.castLE (ze k.isLt) j := fun h => hij (Fin.castLE_injective _ h)
      simp [hij, hne]
  rw [hsub, ki]

private lemma exists_ldu_decomp :
    ∀ (m : ℕ) (X : Matrix (Fin m) (Fin m) ℂ),
      (∀ k : Fin m, leadingMinor k X ≠ 0) →
      ∃ (L U : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℂ),
        IsUnitLowerTri L ∧ IsUnitUpperTri U ∧ (∀ i, d i ≠ 0) ∧
        X = L * z1 d * U := by
  intro m
  induction m with
  | zero =>
    intro X _
    exact ⟨1, 1, Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
      by ext i; exact Fin.elim0 i⟩
  | succ m ih =>
    intro X hX
    have ha0 : X 0 0 ≠ 0 := by
      have h0 := hX 0
      dsimp only [leadingMinor] at h0
      let M1 : Matrix (Fin 1) (Fin 1) ℂ :=
        X.submatrix (Fin.castLE (ze (0 : Fin (m + 1)).isLt))
          (Fin.castLE (ze (0 : Fin (m + 1)).isLt))
      have hdet1 : M1.det = X 0 0 := by
        rw [Matrix.det_fin_one]
        rfl
      exact hdet1 ▸ h0
    let a : ℂ := X 0 0
    let L0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := zn fun i j =>
      if i = j then 1 else if j = 0 then X i 0 * a⁻¹ else 0
    let L0inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := zn fun i j =>
      if i = j then 1 else if j = 0 then -(X i 0 * a⁻¹) else 0
    let U0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := zn fun i j =>
      if i = j then 1 else if i = 0 then a⁻¹ * X 0 j else 0
    let U0inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := zn fun i j =>
      if i = j then 1 else if i = 0 then -(a⁻¹ * X 0 j) else 0
    have hL0 : IsUnitLowerTri L0 := by
      refine ⟨fun i => by simp [L0], fun i j hij => ?_⟩
      have hne : i ≠ j := hij.ne
      have hj0 : j ≠ 0 := fun h => by subst h; exact jd i.val hij
      simp [L0, hne, hj0]
    have hL0inv : IsUnitLowerTri L0inv := by
      refine ⟨fun i => by simp [L0inv], fun i j hij => ?_⟩
      have hne : i ≠ j := hij.ne
      have hj0 : j ≠ 0 := fun h => by subst h; exact jd i.val hij
      simp [L0inv, hne, hj0]
    have hU0 : IsUnitUpperTri U0 := by
      refine ⟨fun i => by simp [U0], fun i j hji => ?_⟩
      have hne : i ≠ j := hji.ne'
      have hi0 : i ≠ 0 := fun h => by subst h; exact jd j.val hji
      simp [U0, hne, hi0]
    have hU0inv : IsUnitUpperTri U0inv := by
      refine ⟨fun i => by simp [U0inv], fun i j hji => ?_⟩
      have hne : i ≠ j := hji.ne'
      have hi0 : i ≠ 0 := fun h => by subst h; exact jd j.val hji
      simp [U0inv, hne, hi0]
    have hL0_mul : L0 * L0inv = 1 := by
      ext i j
      simp only [z5, L0, L0inv, z6, xy]
      by_cases hij : i = j
      · subst hij
        rw [zd i]
        · simp
        · intro k _ hki
          by_cases hk0 : k = 0
          · subst hk0; simp [hki, hki.symm]
          · simp [hki.symm, hk0]
        · intro hi; exact absurd (z2 i) hi
      · by_cases hj0 : j = 0
        · subst hj0
          have hsub : ∀ k : Fin (m + 1), k ∉ ({i, (0 : Fin (m + 1))} : Finset _) →
              (if i = k then (1 : ℂ) else if k = 0 then X i 0 * a⁻¹ else 0) *
                (if k = 0 then 1 else if (0 : Fin (m + 1)) = 0 then -(X k 0 * a⁻¹) else 0) = 0 := by
            intro k hk
            simp only [xj, zu, not_or] at hk
            simp [Ne.symm hk.1, hk.2]
          rw [← x7 (zy {i, 0}) (fun k _ hk => hsub k hk)]
          rw [qb hij]
          simp [hij]
        · rw [if_neg hij]
          refine zh fun k _ => ?_
          by_cases hik : i = k
          · subst hik; simp [hij, hj0]
          · by_cases hk0 : k = 0
            · subst hk0; simp [hik, hj0, Ne.symm hj0]
            · simp [hik, hk0]
    have hU0_mul : U0inv * U0 = 1 := by
      ext i j
      simp only [z5, U0, U0inv, z6, xy]
      by_cases hij : i = j
      · subst hij
        rw [zd i]
        · simp
        · intro k _ hki
          by_cases hk0 : k = 0
          · subst hk0; simp [hki, hki.symm]
          · simp [hki, hk0]
        · intro hi; exact absurd (z2 i) hi
      · by_cases hi0 : i = 0
        · subst hi0
          have hsub : ∀ k : Fin (m + 1), k ∉ ({(0 : Fin (m + 1)), j} : Finset _) →
              (if (0 : Fin (m + 1)) = k then (1 : ℂ) else if (0 : Fin (m + 1)) = 0 then -(a⁻¹ * X 0 k) else 0) *
                (if k = j then 1 else if k = 0 then a⁻¹ * X 0 j else 0) = 0 := by
            intro k hk
            simp only [xj, zu, not_or] at hk
            simp [hk.1, hk.2]
          rw [← x7 (zy {0, j}) (fun k _ hk => hsub k hk)]
          rw [qb hij]
          simp [hij]
        · rw [if_neg hij]
          refine zh fun k _ => ?_
          by_cases hik : i = k
          · subst hik; simp [hij, hi0]
          · simp [hik, hi0]
    let Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := L0inv * X * U0inv
    have hL0invX_0 : ∀ k : Fin (m + 1), (L0inv * X) 0 k = X 0 k := by
      intro k
      simp only [z5, L0inv, z6]
      rw [zd 0]
      · simp
      · intro r _ hr0; simp [Ne.symm hr0, hr0]
      · intro h0; exact absurd (z2 0) h0
    have hY00 : Y 0 0 = a := by
      change ((L0inv * X) * U0inv) 0 0 = a
      rw [z5, zd 0]
      · simp [hL0invX_0 0, U0inv, a]
      · intro k _ hk0; simp [U0inv, hk0]
      · intro h0; exact absurd (z2 0) h0
    have hY0j : ∀ j : Fin m, Y 0 j.succ = 0 := by
      intro j
      change ((L0inv * X) * U0inv) 0 j.succ = 0
      simp only [z5, hL0invX_0, U0inv, z6]
      have hsub : ∀ k : Fin (m + 1), k ∉ ({(0 : Fin (m + 1)), j.succ} : Finset _) →
          X 0 k * (if k = j.succ then (1 : ℂ) else if k = 0 then -(a⁻¹ * X 0 j.succ) else 0) = 0 := by
        intro k hk
        simp only [xj, zu, not_or] at hk
        simp [hk.1, hk.2]
      rw [← x7 (zy {0, j.succ}) (fun k _ hk => hsub k hk)]
      rw [qb (Fin.succ_ne_zero j).symm]
      simp only [if_neg (Fin.succ_ne_zero j).symm, ↓reduceIte, mul_one]
      have hmul : X 0 0 * (-(a⁻¹ * X 0 j.succ)) = -X 0 j.succ := by
        dsimp only [a]
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
      rw [hmul, neg_add_cancel]
    have hYi0 : ∀ i : Fin m, Y i.succ 0 = 0 := by
      intro i
      have h1 : (L0inv * X) i.succ 0 = 0 := by
        simp only [z5, L0inv, z6]
        have hsub : ∀ k : Fin (m + 1), k ∉ ({i.succ, (0 : Fin (m + 1))} : Finset _) →
            (if i.succ = k then (1 : ℂ) else if k = 0 then -(X i.succ 0 * a⁻¹) else 0) * X k 0 = 0 := by
          intro k hk
          simp only [xj, zu, not_or] at hk
          simp [Ne.symm hk.1, hk.2]
        rw [← x7 (zy {i.succ, 0}) (fun k _ hk => hsub k hk)]
        rw [qb (Fin.succ_ne_zero i)]
        simp only [if_neg (Fin.succ_ne_zero i), ↓reduceIte, one_mul]
        have hmul : -(X i.succ 0 * a⁻¹) * X 0 0 = -X i.succ 0 := by
          dsimp only [a]
          rw [neg_mul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
        rw [hmul, add_neg_cancel]
      change ((L0inv * X) * U0inv) i.succ 0 = 0
      rw [z5, zd 0]
      · simp [h1]
      · intro k _ hk0; simp [U0inv, hk0]
      · intro h0; exact absurd (z2 0) h0
    let S : Matrix (Fin m) (Fin m) ℂ := Y.submatrix Fin.succ Fin.succ
    have hS : ∀ k : Fin m, leadingMinor k S ≠ 0 := by
      intro k
      have hYk : leadingMinor k.succ Y ≠ 0 := by
        dsimp only [Y]
        rw [leadingMinor_mul_unitUpper_right _ _ _ hU0inv,
          leadingMinor_mul_unitLower_left _ _ _ hL0inv]
        exact hX k.succ
      have hrel : leadingMinor k.succ Y = a * leadingMinor k S := by
        let f : Fin (k.val + 1 + 1) → Fin (m + 1) := Fin.castLE (ze k.succ.isLt)
        let g : Fin (k.val + 1) → Fin m := Fin.castLE (ze k.isLt)
        change (Y.submatrix f f).det = a * (S.submatrix g g).det
        rw [Matrix.det_succ_row_zero]
        rw [zd 0]
        · simp only [Fin.val_zero, pow_zero, one_mul, xb]
          change Y 0 0 * ((Y.submatrix f f).submatrix Fin.succ (Fin.succAbove 0)).det =
            a * (S.submatrix g g).det
          rw [hY00]
          congr 1
        · intro j _ hj0
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
          have hY0 : Y (f 0) (f j'.succ) = 0 := hY0j (g j')
          simp [xb, hY0]
        · intro h0; exact absurd (z2 0) h0
      rw [hrel] at hYk
      exact right_ne_zero_of_mul hYk
    obtain ⟨L1, U1, d1, hL1, hU1, hd1, hS_eq⟩ := ih S hS
    let L2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := zn fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => L1 i' j') j) i
    let U2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := zn fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U1 i' j') j) i
    let d : Fin (m + 1) → ℂ := Fin.cons a d1
    have hY_eq : Y = L2 * z1 d * U2 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [hY00, z5, z1, L2, U2, d, z6]
          rw [zd 0]
          · simp
          · intro k _ hk0
            obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk0
            simp
          · intro h0; exact absurd (z2 0) h0
        · rw [hY0j j']
          symm
          simp only [z5, z1, L2, U2, d, z6]
          refine zh fun k _ => ?_
          refine Fin.cases ?_ (fun k' => ?_) k
          · simp
          · simp only [Fin.cases_succ]
            apply mul_eq_zero_of_left
            refine zh fun x _ => ?_
            refine Fin.cases ?_ (fun x' => by simp) x
            simp [(Fin.succ_ne_zero k').symm]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · rw [hYi0 i']
          symm
          simp only [z5, z1, L2, U2, d, z6]
          refine zh fun k _ => ?_
          refine Fin.cases ?_ (fun k' => ?_) k
          · simp only [Fin.cases_zero, mul_one]
            refine zh fun x _ => ?_
            refine Fin.cases (by simp) (fun x' => by simp [Fin.succ_ne_zero]) x
          · simp
        · have hSij : Y i'.succ j'.succ = (L1 * z1 d1 * U1) i' j' := by
            have := congrArg (fun M => M i' j') hS_eq
            simpa [S] using this
          rw [hSij]
          simp only [z5, qx, Fin.sum_univ_succ, L2, U2, d,
            z6, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add,
            Fin.cons_succ]
          refine z4 rfl fun k' _ => ?_
          congr 1
          refine z4 rfl fun r' _ => ?_
          by_cases hrk : r' = k'
          · subst hrk; simp
          · have hrk' : r'.succ ≠ k'.succ := fun h => hrk (Fin.succ_injective _ h)
            simp [hrk, hrk']
    have hL2 : IsUnitLowerTri L2 := by
      refine ⟨fun i => Fin.cases (by simp [L2]) (fun i' => by simp [L2, hL1.1 i']) i, ?_⟩
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => by simp [L2]) j
      · refine Fin.cases (fun h => absurd h (jd _)) (fun j' hij => ?_) j
        have hlt : i' < j' := Fin.succ_lt_succ_iff.mp hij
        simp [L2, hL1.2 i' j' hlt]
    have hU2 : IsUnitUpperTri U2 := by
      refine ⟨fun i => Fin.cases (by simp [U2]) (fun i' => by simp [U2, hU1.1 i']) i, ?_⟩
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hji; exact absurd hji (jd _)
      · refine Fin.cases (fun _ => by simp [U2]) (fun j' hji => ?_) j
        have hlt : j' < i' := Fin.succ_lt_succ_iff.mp hji
        simp [U2, hU1.2 i' j' hlt]
    have hL_prod : IsUnitLowerTri (L0 * L2) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · simp only [z5]
        rw [zd i]
        · rw [hL0.1 i, hL2.1 i, mul_one]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hL2.2 k i hlt, mul_zero]
          · rw [hL0.2 i k hgt, zero_mul]
        · intro hi; exact absurd (z2 i) hi
      · simp only [z5]
        refine zh fun k _ => ?_
        by_cases hik : i < k
        · rw [hL0.2 i k hik, zero_mul]
        · have hik' : k ≤ i := not_lt.mp hik
          rw [hL2.2 k j (lt_of_le_of_lt hik' hij), mul_zero]
    have hU_prod : IsUnitUpperTri (U2 * U0) := by
      refine ⟨fun i => ?_, fun i j hji => ?_⟩
      · simp only [z5]
        rw [zd i]
        · rw [hU2.1 i, hU0.1 i, mul_one]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hU2.2 i k hlt, zero_mul]
          · rw [hU0.2 k i hgt, mul_zero]
        · intro hi; exact absurd (z2 i) hi
      · simp only [z5]
        refine zh fun k _ => ?_
        by_cases hkj : j < k
        · rw [hU0.2 k j hkj, mul_zero]
        · have hkj' : k ≤ j := not_lt.mp hkj
          rw [hU2.2 i k (lt_of_le_of_lt hkj' hji), zero_mul]
    refine ⟨L0 * L2, U2 * U0, d, hL_prod, hU_prod,
      fun i => Fin.cases ha0 hd1 i, ?_⟩
    calc X = (L0 * L0inv) * X * (U0inv * U0) := by rw [hL0_mul, hU0_mul, one_mul, mul_one]
      _ = L0 * (L0inv * X * U0inv) * U0 := by simp [mul_assoc]
      _ = L0 * (L2 * z1 d * U2) * U0 := by rw [← hY_eq]
      _ = (L0 * L2) * z1 d * (U2 * U0) := by simp [mul_assoc]

private lemma exists_real_lq_decomp {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (hX : X.det ≠ 0) :
    ∃ (L : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) (O : Orthogonal m),
      IsUnitLowerTri L ∧ (∀ i, 0 < d i) ∧ X = L * z1 d * O.val := by
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 (X i)
  have hv_li : LinearIndependent ℝ v := by
    rw [jo]
    intro g hg i
    have hvec : g ᵥ* X = 0 := by
      ext j
      have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) => w.ofLp j) hg
      simpa [Matrix.vecMul, dotProduct, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hmul : (g ᵥ* X) ᵥ* X⁻¹ = 0 := by rw [hvec, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, qw X (isUnit_iff_ne_zero.mpr hX),
      Matrix.vecMul_one] at hmul
    exact congrFun hmul i
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by
    simp
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
  let Omat : Matrix (Fin m) (Fin m) ℝ := zn fun i j => (b i).ofLp j
  have hO_mem : Omat ∈ qu (Fin m) ℝ := by
    rw [xr]
    ext i j
    have horth := b.orthonormal.2
    have hnorm := b.orthonormal.1
    by_cases hij : i = j
    · subst hij
      have h1 : inner ℝ (b i) (b i) = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm i, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa only [z5, qt, Omat, z6,
        xg, dotProduct, Pi.star_apply, star_trivial, mul_comm] using h1
    · have h0 : inner ℝ (b i) (b j) = 0 := horth hij
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa only [z5, qt, Omat, z6,
        zc hij, dotProduct, Pi.star_apply, star_trivial, mul_comm] using h0
  let Bmat : Matrix (Fin m) (Fin m) ℝ := zn fun i j => inner ℝ (b j) (v i)
  have hB_upper : ∀ i j : Fin m, i < j → Bmat i j = 0 := by
    intro i j hij
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hdim v hij
  have hB_diag_pos : ∀ i : Fin m, 0 < Bmat i i := by
    intro i
    dsimp only [Bmat, z6]
    have hgn : InnerProductSpace.gramSchmidt ℝ v i ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero i hv_li
    have hgs_ne : InnerProductSpace.gramSchmidtNormed ℝ v i ≠ 0 := by
      have hunit : ‖InnerProductSpace.gramSchmidtNormed ℝ v i‖ = 1 :=
        InnerProductSpace.gramSchmidtNormed_unit_length i hv_li
      intro h0
      rw [h0, norm_zero] at hunit
      norm_num at hunit
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply hdim hgs_ne]
    rw [InnerProductSpace.gramSchmidtNormed, real_inner_smul_left]
    have hinner : inner ℝ (InnerProductSpace.gramSchmidt ℝ v i) (v i) =
        ‖InnerProductSpace.gramSchmidt ℝ v i‖ ^ 2 := by
      have hsub : v i - InnerProductSpace.gramSchmidt ℝ v i ∈
          Submodule.span ℝ (v '' Set.Iio i) := by
        have h2 : v i - InnerProductSpace.gramSchmidt ℝ v i =
            ∑ j ∈ Finset.Iio i,
              (ℝ ∙ InnerProductSpace.gramSchmidt ℝ v j).starProjection (v i) := by
          rw [InnerProductSpace.gramSchmidt_def, sub_sub_cancel]
        rw [h2]
        refine Submodule.sum_mem _ fun j hj => ?_
        have hmem_gs :
            (ℝ ∙ InnerProductSpace.gramSchmidt ℝ v j).starProjection (v i) ∈
              ℝ ∙ InnerProductSpace.gramSchmidt ℝ v j :=
          Submodule.starProjection_apply_mem _ _
        have hspan_le : ℝ ∙ InnerProductSpace.gramSchmidt ℝ v j ≤
            Submodule.span ℝ (v '' Set.Iio i) := by
          rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.span_mono
            (Set.image_mono (Set.Iic_subset_Iio.mpr (Finset.mem_Iio.mp hj)))
            (InnerProductSpace.gramSchmidt_mem_span ℝ v le_rfl)
        exact hspan_le hmem_gs
      have horth : inner ℝ (InnerProductSpace.gramSchmidt ℝ v i)
          (v i - InnerProductSpace.gramSchmidt ℝ v i) = 0 := by
        have hperp : InnerProductSpace.gramSchmidt ℝ v i ∈
            (Submodule.span ℝ (v '' Set.Iio i))ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          refine Submodule.span_induction ?_ (by simp)
            (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
            (fun r x _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hu
          rintro _ ⟨j, hj, rfl⟩
          rw [real_inner_comm]
          exact InnerProductSpace.gramSchmidt_inv_triangular ℝ v hj
        rw [real_inner_comm]
        exact hperp _ hsub
      rw [inner_sub_right] at horth
      linarith [real_inner_self_eq_norm_sq (InnerProductSpace.gramSchmidt ℝ v i)]
    rw [hinner]
    have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ v i‖ := norm_pos_iff.mpr hgn
    positivity
  have hX_eq : X = Bmat * Omat := by
    ext i j
    have hrepr : v i = ∑ k : Fin m, inner ℝ (b k) (v i) • b k := (b.sum_repr' (v i)).symm
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) => w.ofLp j) hrepr
    simpa [z5, Bmat, Omat, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  let d : Fin m → ℝ := fun i => Bmat i i
  let L : Matrix (Fin m) (Fin m) ℝ := zn fun i j => Bmat i j * (d j)⁻¹
  refine ⟨L, d, ⟨Omat, hO_mem⟩, ?_, hB_diag_pos, ?_⟩
  · refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [L, z6, d]
      exact mul_inv_cancel₀ (hB_diag_pos i).ne'
    · simp only [L, z6, hB_upper i j hij, zero_mul]
  · rw [hX_eq]
    congr 1
    ext i j
    simp only [xd, L, z6]
    rw [mul_assoc, inv_mul_cancel₀ (hB_diag_pos j).ne', mul_one]

end AlgebraicTools

/-! ### Section 3: Polynomial Representations `V_lam`, Irreducibility, Multiplication, and Identities A and B -/

section PolyReps

private abbrev MatPoly (m : ℕ) := MvPolynomial (Fin m × Fin m) ℂ

private def Partition (m : ℕ) := { lam : Fin m → ℕ // Antitone lam }

private def partAdd {m : ℕ} (a b : Partition m) : Partition m :=
  ⟨fun i => a.1 i + b.1 i, fun _ _ hij => add_le_add (a.2 hij) (b.2 hij)⟩

private def partShiftOne {m : ℕ} (lam : Partition m) : Partition m :=
  ⟨fun i => lam.1 i + 1, fun _ _ hij => Nat.add_le_add_right (lam.2 hij) 1⟩

private def colExp {m : ℕ} (lam : Partition m) (k : Fin m) : ℕ :=
  if h : k.val + 1 < m then lam.1 k - lam.1 ⟨k.val + 1, h⟩ else lam.1 k

private lemma sum_colExp_from {m : ℕ} (lam : Partition m) :
    ∀ i : Fin m,
      ∑ k ∈ zb.filter (fun k : Fin m => i ≤ k), colExp lam k = lam.1 i := by
  intro i
  have hind : ∀ d : ℕ, ∀ j : Fin m, m - 1 - j.val = d →
      ∑ k ∈ zb.filter (fun k : Fin m => j ≤ k), colExp lam k = lam.1 j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj_last : j.val + 1 = m := by omega
      have hfilt : zb.filter (fun k : Fin m => j ≤ k) = {j} := by
        ext k
        simp only [z8, z2, true_and, zu]
        constructor
        · intro hjk
          ext
          omega
        · rintro rfl; exact le_rfl
      rw [hfilt, Finset.sum_singleton]
      simp [colExp, hj_last]
    | succ d ih =>
      intro j hj
      have hlt : j.val + 1 < m := by omega
      let j1 : Fin m := ⟨j.val + 1, hlt⟩
      have hj1 : m - 1 - j1.val = d := by dsimp [j1]; omega
      have hfilt : zb.filter (fun k : Fin m => j ≤ k) =
          insert j (zb.filter (fun k : Fin m => j1 ≤ k)) := by
        ext k
        simp only [z8, z2, true_and, xj]
        constructor
        · intro hjk
          by_cases hkj : k = j
          · exact Or.inl hkj
          · right
            show j.val + 1 ≤ k.val
            have : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
            have : j.val ≤ k.val := hjk
            omega
        · rintro (rfl | hk1)
          · exact le_rfl
          · exact le_trans (zv j.val) hk1
      have hnotmem : j ∉ zb.filter (fun k : Fin m => j1 ≤ k) := by
        simp only [z8, z2, true_and]
        show ¬ (j.val + 1 ≤ j.val)
        omega
      rw [hfilt, xi hnotmem, ih j1 hj1]
      have hcol : colExp lam j = lam.1 j - lam.1 j1 := by simp [colExp, hlt, j1]
      have hle : lam.1 j1 ≤ lam.1 j := lam.2 (zv j.val)
      rw [hcol, qp hle]
  exact hind (m - 1 - i.val) i rfl

private lemma colExp_add {m : ℕ} (a b : Partition m) (k : Fin m) :
    colExp (partAdd a b) k = colExp a k + colExp b k := by
  dsimp only [colExp, partAdd]
  split_ifs with h
  · have ha : a.1 ⟨k.val + 1, h⟩ ≤ a.1 k := a.2 (zv k.val)
    have hb : b.1 ⟨k.val + 1, h⟩ ≤ b.1 k := b.2 (zv k.val)
    omega
  · rfl

private lemma colExp_shiftOne {m : ℕ} (lam : Partition m) (k : Fin m) :
    colExp (partShiftOne lam) k =
      colExp lam k + if k.val + 1 < m then 0 else 1 := by
  dsimp only [colExp, partShiftOne]
  split_ifs with h
  · omega
  · rfl

private def XMat (m : ℕ) : Matrix (Fin m) (Fin m) (MatPoly m) :=
  zn fun i j => za (i, j)

private def leadingMinorPoly {m : ℕ} (k : Fin m) : MatPoly m :=
  leadingMinor k (XMat m)

private lemma matEval_leadingMinorPoly {m : ℕ} (k : Fin m) (X : Matrix (Fin m) (Fin m) ℂ) :
    matEval X (leadingMinorPoly k) = leadingMinor k X := by
  dsimp only [leadingMinorPoly, leadingMinor]
  have hmap : (matEval X).toRingHom.mapMatrix
      ((XMat m).submatrix (Fin.castLE (ze k.isLt))
        (Fin.castLE (ze k.isLt))) =
      X.submatrix (Fin.castLE (ze k.isLt))
        (Fin.castLE (ze k.isLt)) := by
    ext i j
    simp [RingHom.mapMatrix_apply, xq, XMat, matEval]
  rw [← hmap]
  exact RingHom.map_det (matEval X).toRingHom _

private def hwPoly {m : ℕ} (lam : Partition m) : MatPoly m :=
  ∏ k : Fin m, leadingMinorPoly k ^ colExp lam k

private lemma matEval_hwPoly {m : ℕ} (lam : Partition m) (X : Matrix (Fin m) (Fin m) ℂ) :
    matEval X (hwPoly lam) = ∏ k : Fin m, leadingMinor k X ^ colExp lam k := by
  dsimp only [hwPoly]
  rw [map_prod]
  refine zm rfl fun k _ => ?_
  rw [map_pow, matEval_leadingMinorPoly]

private lemma hwPoly_add {m : ℕ} (a b : Partition m) :
    hwPoly (partAdd a b) = hwPoly a * hwPoly b := by
  dsimp only [hwPoly]
  rw [← x9]
  refine zm rfl fun k _ => ?_
  rw [colExp_add, pow_add]

private lemma hwPoly_shiftOne {m : ℕ} (hm : 0 < m) (lam : Partition m) :
    hwPoly (partShiftOne lam) = leadingMinorPoly ⟨m - 1, jv hm one_pos⟩ * hwPoly lam := by
  dsimp only [hwPoly]
  let klast : Fin m := ⟨m - 1, jv hm one_pos⟩
  have hsplit : ∏ k : Fin m, leadingMinorPoly k ^ colExp (partShiftOne lam) k =
      (∏ k : Fin m, leadingMinorPoly k ^ colExp lam k) *
        ∏ k : Fin m, leadingMinorPoly k ^ (if k.val + 1 < m then 0 else 1) := by
    rw [← x9]
    refine zm rfl fun k _ => ?_
    rw [colExp_shiftOne, pow_add]
  rw [hsplit, mul_comm]
  congr 1
  rw [xh klast]
  · have hnot : ¬ (klast.val + 1 < m) := by dsimp [klast]; omega
    rw [if_neg hnot, pow_one]
  · intro k _ hne
    have hlt : k.val + 1 < m := by
      have : k.val ≠ m - 1 := fun h => hne (Fin.ext h)
      omega
    simp [hlt]
  · intro h; exact absurd (z2 klast) h

private lemma matEval_leadingMinor_last {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) ℂ) :
    matEval X (leadingMinorPoly ⟨m - 1, jv hm one_pos⟩) = X.det := by
  rw [matEval_leadingMinorPoly]
  dsimp only [leadingMinor]
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (qp hm)
  have hsub : X.submatrix (Fin.castLE (ze (jv hm one_pos)))
      (Fin.castLE (ze (jv hm one_pos))) = X.submatrix e e := by
    ext i j; rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma prod_leadingMinor_diagonal {m : ℕ} (lam : Partition m) (t : Fin m → ℂ) :
    (∏ k : Fin m,
        (∏ i : Fin (k.val + 1), t (Fin.castLE (ze k.isLt) i)) ^ colExp lam k) =
      ∏ i : Fin m, t i ^ lam.1 i := by
  have h1 : ∀ k : Fin m,
      (∏ i : Fin (k.val + 1), t (Fin.castLE (ze k.isLt) i)) =
        ∏ i ∈ zb.filter (fun i : Fin m => i ≤ k), t i := by
    intro k
    let f : Fin (k.val + 1) → Fin m := Fin.castLE (ze k.isLt)
    have himg : xx f zb = zb.filter (fun i : Fin m => i ≤ k) := by
      ext i
      simp only [zi, z2, true_and, z8]
      constructor
      · rintro ⟨a, rfl⟩
        exact qa a.isLt
      · intro hik
        refine ⟨⟨i.val, k1 hik⟩, ?_⟩
        ext; rfl
    rw [← himg, Finset.prod_image (fun a _ b _ h => Fin.castLE_injective _ h)]
  have h1pow : (∏ k : Fin m,
        (∏ i : Fin (k.val + 1), t (Fin.castLE (ze k.isLt) i)) ^ colExp lam k) =
      ∏ k : Fin m, ∏ i ∈ zb.filter (fun i : Fin m => i ≤ k),
        t i ^ colExp lam k := by
    refine zm rfl fun k _ => ?_
    rw [h1 k, kd]
  rw [h1pow]
  have h2 : (∏ k : Fin m, ∏ i ∈ zb.filter (fun i : Fin m => i ≤ k),
      t i ^ colExp lam k) =
      ∏ k : Fin m, ∏ i : Fin m, if i ≤ k then t i ^ colExp lam k else 1 := by
    refine zm rfl fun k _ => ?_
    rw [qr]
  rw [h2, Finset.prod_comm]
  refine zm rfl fun i _ => ?_
  rw [← qr, xc]
  have hsum := sum_colExp_from lam i
  rw [hsum]

private lemma matEval_hwPoly_mul_unitLower_left {m : ℕ} (lam : Partition m)
    (L X : Matrix (Fin m) (Fin m) ℂ) (hL : IsUnitLowerTri L) :
    matEval (L * X) (hwPoly lam) = matEval X (hwPoly lam) := by
  simp only [matEval_hwPoly]
  refine zm rfl fun k _ => ?_
  rw [leadingMinor_mul_unitLower_left k L X hL]

private lemma matEval_hwPoly_mul_unitUpper_right {m : ℕ} (lam : Partition m)
    (X U : Matrix (Fin m) (Fin m) ℂ) (hU : IsUnitUpperTri U) :
    matEval (X * U) (hwPoly lam) = matEval X (hwPoly lam) := by
  simp only [matEval_hwPoly]
  refine zm rfl fun k _ => ?_
  rw [leadingMinor_mul_unitUpper_right k X U hU]

private lemma matEval_hwPoly_mul_diagonal_left {m : ℕ} (lam : Partition m)
    (t : Fin m → ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    matEval (z1 t * X) (hwPoly lam) =
      (∏ i : Fin m, t i ^ lam.1 i) * matEval X (hwPoly lam) := by
  simp only [matEval_hwPoly]
  simp_rw [leadingMinor_mul_diagonal_left, mul_pow, x9]
  rw [prod_leadingMinor_diagonal]

private lemma matEval_hwPoly_mul_diagonal_right {m : ℕ} (lam : Partition m)
    (X : Matrix (Fin m) (Fin m) ℂ) (t : Fin m → ℂ) :
    matEval (X * z1 t) (hwPoly lam) =
      (∏ i : Fin m, t i ^ lam.1 i) * matEval X (hwPoly lam) := by
  simp only [matEval_hwPoly]
  simp_rw [leadingMinor_mul_diagonal_right, mul_pow, x9]
  rw [prod_leadingMinor_diagonal, mul_comm]

private lemma matEval_hwPoly_one {m : ℕ} (lam : Partition m) :
    matEval (1 : Matrix (Fin m) (Fin m) ℂ) (hwPoly lam) = 1 := by
  simp only [matEval_hwPoly, leadingMinor_one, one_pow, Finset.prod_const_one]

private def matAct {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) : MatPoly m →ₐ[ℂ] MatPoly m :=
  zk fun ij : Fin m × Fin m =>
    ∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)

private lemma matEval_matAct {m : ℕ} (g X : Matrix (Fin m) (Fin m) ℂ) (p : MatPoly m) :
    matEval X (matAct g p) = matEval (X * g) p := by
  induction p using xe with
  | C a => simp [matAct, matEval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [matAct, matEval, zx, map_sum, map_mul,
      MvPolynomial.aeval_C, k8, RingHom.id_apply, z5]

private lemma matPoly_ext_eval {m : ℕ} {p q : MatPoly m}
    (h : ∀ X : Matrix (Fin m) (Fin m) ℂ, matEval X p = matEval X q) : p = q := by
  suffices p - q = 0 from sub_eq_zero.mp this
  apply mvPoly_eq_zero_of_eval_real
  intro x
  let X : Matrix (Fin m) (Fin m) ℂ := zn fun i j => (x (i, j) : ℂ)
  have h1 := h X
  simpa [matEval_eq_eval, X] using sub_eq_zero.mpr h1

private lemma matAct_one {m : ℕ} (p : MatPoly m) : matAct (1 : Matrix (Fin m) (Fin m) ℂ) p = p := by
  apply matPoly_ext_eval
  intro X
  rw [matEval_matAct, mul_one]

private lemma matAct_mul {m : ℕ} (g₁ g₂ : Matrix (Fin m) (Fin m) ℂ) (p : MatPoly m) :
    matAct (g₁ * g₂) p = matAct g₁ (matAct g₂ p) := by
  apply matPoly_ext_eval
  intro X
  rw [matEval_matAct, matEval_matAct, matEval_matAct, zr]

private lemma matAct_totalDegree_le {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (p : MatPoly m) :
    (matAct g p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  have hsupp : ∑ t ∈ p.support, z7 t (p.coeff t) = p := (MvPolynomial.as_sum p).symm
  rw [← hsupp, map_sum] at hs
  obtain ⟨t, ht, hst⟩ := qd.mp (q5 hs)
  have htd : t.sum (fun _ n => n) ≤ p.totalDegree := xl ht
  refine le_trans ?_ htd
  have hmon : matAct g (z7 t (p.coeff t)) =
      zg (p.coeff t) *
        ∏ ij ∈ t.support,
          (∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)) ^ t ij := by
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    simp [matAct, Finsupp.prod]
  rw [hmon] at hst
  have hle1 : s.sum (fun _ n => n) ≤
      (zg (p.coeff t) *
        ∏ ij ∈ t.support,
          (∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)) ^ t ij).totalDegree :=
    xl hst
  refine le_trans hle1 ?_
  refine le_trans (jq _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd t.support
    (fun ij => (∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)) ^ t ij)) ?_
  have hterm : ∀ ij ∈ t.support,
      ((∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)) ^ t ij).totalDegree ≤
        t ij := by
    intro ij _
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have hsum1 : (∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_le_iff]
      intro k _
      refine le_trans (jq _ _) ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    calc t ij * (∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)).totalDegree
        ≤ t ij * 1 := Nat.mul_le_mul_left _ hsum1
      _ = t ij := mul_one _
  calc ∑ ij ∈ t.support,
        ((∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)) ^ t ij).totalDegree
      ≤ ∑ ij ∈ t.support, t ij :=
        Finset.sum_le_sum
          (f := fun ij => ((∑ k : Fin m, za (ij.1, k) * zg (g k ij.2)) ^ t ij).totalDegree)
          (g := fun ij => t ij) hterm
    _ = t.sum (fun _ n => n) := rfl

private lemma finiteDimensional_restrictTotalDegree (ι : Type*) [Fintype ι] (d : ℕ) :
    FiniteDimensional ℂ (xn ι ℂ d) := by
  let S : Finset (ι →₀ ℕ) :=
    xx (fun f : ι → Fin (d + 1) => Finsupp.equivFunOnFinite.symm (fun i => (f i).val))
      zb
  have hle : xn ι ℂ d ≤
      Submodule.span ℂ ((fun s : ι →₀ ℕ => z7 s (1 : ℂ)) '' (S : Set (ι →₀ ℕ))) := by
    intro p hp
    rw [x0] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsd : s.sum (fun _ n => n) ≤ d := le_trans (xl hs) hp
    have hsS : s ∈ S := by
      refine zi.mpr ⟨fun i => ⟨s i, ?_⟩, z2 _, ?_⟩
      · have hi : s i ≤ s.sum (fun _ n => n) := by
          by_cases hsi : i ∈ s.support
          · exact q9 (fun _ _ => kh _) hsi
          · rw [Finsupp.notMem_support_iff.mp hsi]; exact kh _
        omega
      · ext i; simp
    have hmon : z7 s (p.coeff s) =
        p.coeff s • z7 s (1 : ℂ) := by
      rw [j5, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hsS, rfl⟩)
  have hfin : FiniteDimensional ℂ
      (Submodule.span ℂ ((fun s : ι →₀ ℕ => z7 s (1 : ℂ)) '' (S : Set (ι →₀ ℕ)))) :=
    FiniteDimensional.span_of_finite ℂ ((q2 S).image _)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private def V {m : ℕ} (lam : Partition m) : Submodule ℂ (MatPoly m) :=
  Submodule.span ℂ (ju fun g : Matrix (Fin m) (Fin m) ℂ => matAct g (hwPoly lam))

private lemma V_le_restrictTotalDegree {m : ℕ} (lam : Partition m) :
    V lam ≤ xn (Fin m × Fin m) ℂ (hwPoly lam).totalDegree := by
  rw [V, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  rw [SetLike.mem_coe, x0]
  exact matAct_totalDegree_le g (hwPoly lam)

private lemma finiteDimensional_V {m : ℕ} (lam : Partition m) :
    FiniteDimensional ℂ (V lam) := by
  have : FiniteDimensional ℂ
      (xn (Fin m × Fin m) ℂ (hwPoly lam).totalDegree) :=
    finiteDimensional_restrictTotalDegree (Fin m × Fin m) (hwPoly lam).totalDegree
  exact Module.Finite.of_injective (Submodule.inclusion (V_le_restrictTotalDegree lam))
    (Submodule.inclusion_injective _)

private lemma hwPoly_mem_V {m : ℕ} (lam : Partition m) : hwPoly lam ∈ V lam := by
  rw [← matAct_one (hwPoly lam)]
  exact Submodule.subset_span ⟨1, rfl⟩

private lemma matAct_mem_V {m : ℕ} (lam : Partition m) (g : Matrix (Fin m) (Fin m) ℂ)
    {p : MatPoly m} (hp : p ∈ V lam) : matAct g p ∈ V lam := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨h, rfl⟩
    rw [← matAct_mul]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  · simp [map_zero]
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

private lemma V_left_unitLower_inv {m : ℕ} (lam : Partition m) {f : MatPoly m} (hf : f ∈ V lam)
    (L X : Matrix (Fin m) (Fin m) ℂ) (hL : IsUnitLowerTri L) :
    matEval (L * X) f = matEval X f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, rfl⟩
    rw [matEval_matAct, matEval_matAct, zr]
    exact matEval_hwPoly_mul_unitLower_left lam L (X * g) hL
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy]
  · intro c x _ hx; simp [map_smul, hx]

private lemma V_left_diagonal_weight {m : ℕ} (lam : Partition m) {f : MatPoly m} (hf : f ∈ V lam)
    (t : Fin m → ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    matEval (z1 t * X) f = (∏ i : Fin m, t i ^ lam.1 i) * matEval X f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, rfl⟩
    rw [matEval_matAct, matEval_matAct, zr]
    exact matEval_hwPoly_mul_diagonal_left lam t (X * g)
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy, mul_add]
  · intro c x _ hx; simp [map_smul, hx]; ring

private lemma ldu_uniqueness {m : ℕ} (lam : Partition m) (w : MatPoly m)
    (hL : ∀ L X : Matrix (Fin m) (Fin m) ℂ, IsUnitLowerTri L → matEval (L * X) w = matEval X w)
    (hD : ∀ (t : Fin m → ℂ) (X : Matrix (Fin m) (Fin m) ℂ),
      matEval (z1 t * X) w = (∏ i : Fin m, t i ^ lam.1 i) * matEval X w)
    (hU : ∀ X U : Matrix (Fin m) (Fin m) ℂ, IsUnitUpperTri U → matEval (X * U) w = matEval X w) :
    w = zg (matEval 1 w) * hwPoly lam := by
  suffices w - zg (matEval 1 w) * hwPoly lam = 0 from sub_eq_zero.mp this
  let q : MatPoly m := ∏ k : Fin m, leadingMinorPoly k
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 : matEval (1 : Matrix (Fin m) (Fin m) ℂ) q = 0 := by simp [h0]
    have h2 : matEval (1 : Matrix (Fin m) (Fin m) ℂ) q = 1 := by
      dsimp only [q]
      rw [map_prod]
      refine xa fun k _ => ?_
      rw [matEval_leadingMinorPoly, leadingMinor_one]
    rw [h2] at h1
    exact one_ne_zero h1
  apply mvPoly_eq_zero_of_eval_ne_zero _ q hq_ne
  intro x hqx
  let X : Matrix (Fin m) (Fin m) ℂ := zn fun i j => x (i, j)
  have hminors : ∀ k : Fin m, leadingMinor k X ≠ 0 := by
    intro k hk
    apply hqx
    have h1 : matEval X q = ∏ j : Fin m, leadingMinor j X := by
      dsimp only [q]
      rw [map_prod]
      refine zm rfl fun j _ => matEval_leadingMinorPoly j X
    have h0 : ∏ j : Fin m, leadingMinor j X = 0 :=
      qn (z2 k) hk
    change matEval X q = 0
    rw [h1]
    exact h0
  obtain ⟨L, U, d, hLtri, hUtri, _, hXeq⟩ := exists_ldu_decomp m X hminors
  have hEval_w : matEval X w = (∏ i : Fin m, d i ^ lam.1 i) * matEval 1 w := by
    rw [hXeq, hU _ U hUtri, hL L _ hLtri]
    have := hD d 1
    simpa using this
  have hEval_hw : matEval X (hwPoly lam) = ∏ i : Fin m, d i ^ lam.1 i := by
    rw [hXeq, matEval_hwPoly_mul_unitUpper_right lam _ U hUtri,
      matEval_hwPoly_mul_unitLower_left lam L _ hLtri]
    have := matEval_hwPoly_mul_diagonal_left lam d 1
    simpa [matEval_hwPoly_one] using this
  change matEval X (w - zg (matEval 1 w) * hwPoly lam) = 0
  rw [map_sub, map_mul, hEval_w, hEval_hw]
  dsimp only [matEval]
  rw [MvPolynomial.aeval_C, k8, RingHom.id_apply]
  ring

private def rho {m : ℕ} (lam : Partition m) (g : Matrix (Fin m) (Fin m) ℂ) :
    V lam →ₗ[ℂ] V lam where
  toFun v := ⟨matAct g v.1, matAct_mem_V lam g v.2⟩
  map_add' u v := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c v := by apply Subtype.ext; exact map_smul _ _ _

private lemma rho_one {m : ℕ} (lam : Partition m) :
    rho lam (1 : Matrix (Fin m) (Fin m) ℂ) = LinearMap.id := by
  apply LinearMap.ext; intro v; apply Subtype.ext
  exact matAct_one v.1

private lemma rho_mul {m : ℕ} (lam : Partition m) (g₁ g₂ : Matrix (Fin m) (Fin m) ℂ) :
    rho lam (g₁ * g₂) = (rho lam g₁).comp (rho lam g₂) := by
  apply LinearMap.ext; intro v; apply Subtype.ext
  exact matAct_mul g₁ g₂ v.1

private lemma matAct_eval_is_poly {m : ℕ} (p : MatPoly m) (φ : MatPoly m →ₗ[ℂ] ℂ) :
    ∃ q : MatPoly m, ∀ g : Matrix (Fin m) (Fin m) ℂ, φ (matAct g p) = matEval g q := by
  induction p using xe generalizing φ with
  | C a =>
    refine ⟨zg (φ (zg a)), fun g => ?_⟩
    simp [matAct, matEval]
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁ φ
    obtain ⟨q₂, hq₂⟩ := ih₂ φ
    refine ⟨q₁ + q₂, fun g => ?_⟩
    simp [map_add, hq₁ g, hq₂ g]
  | mul_X p ij ih =>
    have hlin : ∀ k : Fin m, ∃ qk : MatPoly m,
        ∀ g : Matrix (Fin m) (Fin m) ℂ,
          φ (matAct g p * za (ij.1, k)) = matEval g qk := by
      intro k
      let ψ : MatPoly m →ₗ[ℂ] ℂ :=
        { toFun := fun r => φ (r * za (ij.1, k))
          map_add' := fun x y => by rw [add_mul, map_add]
          map_smul' := fun c x => by rw [smul_mul_assoc, map_smul]; rfl }
      exact ih ψ
    choose qk hqk using hlin
    refine ⟨∑ k : Fin m, qk k * za (k, ij.2), fun g => ?_⟩
    have hmul : matAct g (p * za ij) =
        ∑ k : Fin m, g k ij.2 • (matAct g p * za (ij.1, k)) := by
      rw [map_mul]
      simp only [matAct, zx, xo]
      refine z4 rfl fun k _ => ?_
      rw [zf]
      ring
    rw [hmul, map_sum]
    simp only [map_smul, smul_eq_mul, map_sum, map_mul, matEval, zx]
    refine z4 rfl fun k _ => ?_
    rw [hqk k g, mul_comm]
    rfl

private lemma poly_func_continuous {m : ℕ} (q : MatPoly m) :
    Continuous (fun g : Matrix (Fin m) (Fin m) ℂ => matEval g q) := by
  induction q using xe with
  | C a =>
    simpa [matEval] using (continuous_const : Continuous (fun _ : Matrix (Fin m) (Fin m) ℂ => a))
  | add p₁ p₂ hp₁ hp₂ =>
    convert hp₁.add hp₂ using 1
    ext g; exact map_add (matEval g) p₁ p₂
  | mul_X p ij hp =>
    have hX : Continuous (fun g : Matrix (Fin m) (Fin m) ℂ => g ij.1 ij.2) :=
      continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id ij.1) ij.2
    convert hp.mul hX using 1
    ext g; simp [matEval]

private lemma linearMap_matAct_eq_of_unitary {m : ℕ} {W : Submodule ℂ (MatPoly m)}
    (hW : ∀ g : Matrix (Fin m) (Fin m) ℂ, ∀ v ∈ W, matAct g v ∈ W)
    (T : W →ₗ[ℂ] W)
    (hcomm : ∀ (U : Unitary m) (v : W), (T ⟨matAct U.val v.1, hW U.val v.1 v.2⟩).1 =
      matAct U.val (T v).1) :
    ∀ (g : Matrix (Fin m) (Fin m) ℂ) (v : W),
      (T ⟨matAct g v.1, hW g v.1 v.2⟩).1 = matAct g (T v).1 := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let projW : MatPoly m →ₗ[ℂ] W := W.projectionOnto W' hcompl
  intro g v
  apply zz
  intro s
  let φ₁ : MatPoly m →ₗ[ℂ] ℂ := (q1 ℂ s).comp (W.subtype.comp (T.comp projW))
  let φ₂ : MatPoly m →ₗ[ℂ] ℂ := q1 ℂ s
  obtain ⟨q₁, hq₁⟩ := matAct_eval_is_poly v.1 φ₁
  obtain ⟨q₂, hq₂⟩ := matAct_eval_is_poly (T v).1 φ₂
  have hproj : ∀ h : Matrix (Fin m) (Fin m) ℂ,
      projW (matAct h v.1) = ⟨matAct h v.1, hW h v.1 v.2⟩ := by
    intro h
    exact Submodule.projectionOnto_apply_left hcompl ⟨matAct h v.1, hW h v.1 v.2⟩
  have hdiff : q₁ - q₂ = 0 := by
    apply matPoly_eq_zero_of_eval_unitary
    intro U
    rw [map_sub, ← hq₁ U.val, ← hq₂ U.val]
    have h1 : φ₁ (matAct U.val v.1) =
        z3 s (T ⟨matAct U.val v.1, hW U.val v.1 v.2⟩).1 := by
      simp [φ₁, hproj U.val]
    have h2 : φ₂ (matAct U.val (T v).1) = z3 s (matAct U.val (T v).1) := rfl
    rw [h1, h2, hcomm U v, sub_self]
  have hqeq : q₁ = q₂ := sub_eq_zero.mp hdiff
  have h1 : φ₁ (matAct g v.1) =
      z3 s (T ⟨matAct g v.1, hW g v.1 v.2⟩).1 := by
    simp [φ₁, hproj g]
  have h2 : φ₂ (matAct g (T v).1) = z3 s (matAct g (T v).1) := rfl
  rw [← h1, ← h2, hq₁ g, hq₂ g, hqeq]

private lemma submodule_matAct_inv_of_unitary {m : ℕ} (W : Submodule ℂ (MatPoly m))
    (hU : ∀ U : Unitary m, ∀ v ∈ W, matAct U.val v ∈ W) :
    ∀ g : Matrix (Fin m) (Fin m) ℂ, ∀ v ∈ W, matAct g v ∈ W := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let projW' : MatPoly m →ₗ[ℂ] W' := W'.projectionOnto W hcompl.symm
  intro g v hv
  have h0 : projW' (matAct g v) = 0 := by
    apply Subtype.ext
    apply zz
    intro s
    let φ : MatPoly m →ₗ[ℂ] ℂ := (q1 ℂ s).comp (W'.subtype.comp projW')
    obtain ⟨q, hq⟩ := matAct_eval_is_poly v φ
    have hq0 : q = 0 := by
      apply matPoly_eq_zero_of_eval_unitary
      intro U
      rw [← hq U.val]
      have hmem : matAct U.val v ∈ W := hU U v hv
      have hzero : projW' (matAct U.val v) = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨matAct U.val v, hmem⟩
      simp [φ, hzero]
    have hg : φ (matAct g v) = 0 := by rw [hq g, hq0, map_zero]
    simpa [φ] using hg
  exact (Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm).mp h0

private lemma rho_irreducible {m : ℕ} (lam : Partition m) (T : V lam →ₗ[ℂ] V lam)
    (hcomm : ∀ U : Unitary m, T.comp (rho lam U.val) = (rho lam U.val).comp T) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have hcomm_all : ∀ (g : Matrix (Fin m) (Fin m) ℂ) (v : V lam),
      (T (rho lam g v)).1 = matAct g (T v).1 := by
    apply linearMap_matAct_eq_of_unitary (matAct_mem_V lam) T
    intro U v
    have h := congrArg (fun L : V lam →ₗ[ℂ] V lam => (L v).1) (hcomm U)
    simpa [rho] using h
  let v0 : V lam := ⟨hwPoly lam, hwPoly_mem_V lam⟩
  let w : MatPoly m := (T v0).1
  have hwU : ∀ X U : Matrix (Fin m) (Fin m) ℂ, IsUnitUpperTri U →
      matEval (X * U) w = matEval X w := by
    intro X U hU
    have hact_v0 : matAct U (hwPoly lam) = hwPoly lam := by
      apply matPoly_ext_eval
      intro Y
      rw [matEval_matAct]
      exact matEval_hwPoly_mul_unitUpper_right lam Y U hU
    have hTv0 : rho lam U v0 = v0 := by apply Subtype.ext; exact hact_v0
    have hTw : matAct U w = w := by
      have h := hcomm_all U v0
      rw [hTv0] at h
      exact h.symm
    rw [← matEval_matAct, hTw]
  have hw_eq : w = zg (matEval 1 w) * hwPoly lam :=
    ldu_uniqueness lam w
      (fun L X hL => V_left_unitLower_inv lam (T v0).2 L X hL)
      (fun t X => V_left_diagonal_weight lam (T v0).2 t X)
      hwU
  let c : ℂ := matEval 1 w
  refine ⟨c, ?_⟩
  apply LinearMap.ext; intro v; apply Subtype.ext
  change (T v).1 = c • v.1
  have hv_mem : v.1 ∈ V lam := v.2
  have hforall : ∀ f ∈ V lam, ∀ (hf : f ∈ V lam), (T ⟨f, hf⟩).1 = c • f := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨g, rfl⟩ hf'
      have h1 : (⟨matAct g (hwPoly lam), hf'⟩ : V lam) = rho lam g v0 := rfl
      rw [h1, hcomm_all g v0]
      change matAct g w = c • matAct g (hwPoly lam)
      rw [hw_eq, ← zf, map_smul]
    · intro hf'
      have h0 : (⟨0, hf'⟩ : V lam) = 0 := rfl
      rw [h0, map_zero, smul_zero]; rfl
    · intro x y hx hy ihx ihy hxy
      have hadd : (⟨x + y, hxy⟩ : V lam) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [hadd, map_add]
      change (T ⟨x, hx⟩).1 + (T ⟨y, hy⟩).1 = c • (x + y)
      rw [ihx hx, ihy hy, smul_add]
    · intro a x hx ihx hax
      have hsm : (⟨a • x, hax⟩ : V lam) = a • ⟨x, hx⟩ := rfl
      rw [hsm, map_smul]
      change a • (T ⟨x, hx⟩).1 = c • (a • x)
      rw [ihx hx, smul_comm]
  exact hforall v.1 hv_mem hv_mem

/-! #### Elementary Upper-Triangular Factorization & Column-Weight Decomposition -/

private def elemUpper {m : ℕ} (i j : Fin m) (s : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  1 + zn fun a b => if a = i ∧ b = j then s else 0

private lemma elemUpper_isUnitUpperTri {m : ℕ} {i j : Fin m} (hij : i < j) (s : ℂ) :
    IsUnitUpperTri (elemUpper i j s) := by
  refine ⟨fun a => ?_, fun a b hba => ?_⟩
  · simp only [elemUpper, x6, xg, z6]
    have hnot : ¬ (a = i ∧ a = j) := by rintro ⟨rfl, h⟩; exact hij.ne h
    simp [hnot]
  · simp only [elemUpper, x6, zc hba.ne', z6, zero_add]
    have hnot : ¬ (a = i ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hij hba
    simp [hnot]

private lemma unitUpper_induction {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ → Prop)
    (h1 : P 1)
    (hstep : ∀ (i j : Fin m), i < j → ∀ (s : ℂ) (U : Matrix (Fin m) (Fin m) ℂ),
      IsUnitUpperTri U → P U → P (elemUpper i j s * U)) :
    ∀ U : Matrix (Fin m) (Fin m) ℂ, IsUnitUpperTri U → P U := by
  let nz (U : Matrix (Fin m) (Fin m) ℂ) : Finset (Fin m × Fin m) :=
    zb.filter fun p => p.1 < p.2 ∧ U p.1 p.2 ≠ 0
  suffices h : ∀ k : ℕ, ∀ U : Matrix (Fin m) (Fin m) ℂ,
      IsUnitUpperTri U → (nz U).card = k → P U from
    fun U hU => h (nz U).card U hU rfl
  intro k
  induction k with
  | zero =>
    intro U hU hcard
    have hU1 : U = 1 := by
      ext a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [zc hab.ne]
        by_contra hne
        have hmem : (a, b) ∈ nz U := z8.mpr ⟨z2 _, hab, hne⟩
        have hpos : 0 < (nz U).card := Finset.card_pos.mpr ⟨(a, b), hmem⟩
        omega
      · rw [xg, hU.1 a]
      · rw [zc hba.ne', hU.2 a b hba]
    rw [hU1]
    exact h1
  | succ k ih =>
    intro U hU hcard
    have hne : (nz U).Nonempty := Finset.card_pos.mp (by omega)
    let rows : Finset (Fin m) := (nz U).image Prod.fst
    have hrows_ne : rows.Nonempty := hne.image Prod.fst
    let i : Fin m := rows.max' hrows_ne
    have hi_mem : i ∈ rows := Finset.max'_mem rows hrows_ne
    obtain ⟨p, hp_mem, hp_fst⟩ := zi.mp hi_mem
    let j : Fin m := p.2
    have hij : i < j := by rw [← hp_fst]; exact (z8.mp hp_mem).2.1
    have hUij : U i j ≠ 0 := by rw [← hp_fst]; exact (z8.mp hp_mem).2.2
    have hrow_j : ∀ b : Fin m, U j b = if b = j then 1 else 0 := by
      intro b
      rcases lt_trichotomy b j with hbj | rfl | hjb
      · simp [hbj.ne, hU.2 j b hbj]
      · simp [hU.1 j]
      · simp only [hjb.ne', ↓reduceIte]
        by_contra hnz
        have hmem_jb : (j, b) ∈ nz U := z8.mpr ⟨z2 _, hjb, hnz⟩
        have hj_in : j ∈ rows := zi.mpr ⟨(j, b), hmem_jb, rfl⟩
        have hj_le : j ≤ i := Finset.le_max' rows j hj_in
        exact not_lt_of_ge hj_le hij
    let U' : Matrix (Fin m) (Fin m) ℂ := elemUpper i j (-U i j) * U
    have hU'_entry : ∀ a b : Fin m,
        U' a b = if a = i ∧ b = j then 0 else U a b := by
      intro a b
      dsimp only [U', elemUpper]
      rw [Matrix.add_mul, one_mul, x6, z5]
      by_cases ha : a = i
      · subst ha
        have hsum : (∑ r : Fin m, zn (fun x y => if x = i ∧ y = j then -U i j else 0) i r * U r b) =
            (-U i j) * U j b := by
          rw [zd j]
          · simp
          · intro r _ hrj; simp [hrj]
          · intro hj; exact absurd (z2 j) hj
        rw [hsum, hrow_j b]
        by_cases hb : b = j
        · subst hb; simp
        · simp [hb]
      · have hsum : (∑ r : Fin m, zn (fun x y => if x = i ∧ y = j then -U i j else 0) a r * U r b) = 0 := by
          refine zh fun r _ => ?_
          simp [ha]
        rw [hsum, add_zero]
        simp [ha]
    have hU'_tri : IsUnitUpperTri U' := by
      refine ⟨fun a => ?_, fun a b hba => ?_⟩
      · rw [hU'_entry]
        have hnot : ¬ (a = i ∧ a = j) := by rintro ⟨rfl, h⟩; exact hij.ne h
        simp [hnot, hU.1 a]
      · rw [hU'_entry]
        have hnot : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hba
        simp [hnot, hU.2 a b hba]
    have hnz_eq : nz U' = (nz U).erase (i, j) := by
      ext q
      simp only [nz, z8, z2, true_and, j8]
      rw [hU'_entry q.1 q.2]
      by_cases hq : q.1 = i ∧ q.2 = j
      · have hqeq : q = (i, j) := Prod.ext hq.1 hq.2
        simp [hqeq]
      · have hqne : q ≠ (i, j) := fun h => hq ⟨by rw [h], by rw [h]⟩
        simp [hq, hqne]
    have hij_mem : (i, j) ∈ nz U := z8.mpr ⟨z2 _, hij, hUij⟩
    have hcard' : (nz U').card = k := by
      rw [hnz_eq, Finset.card_erase_of_mem hij_mem, hcard]
      omega
    have hU_eq : U = elemUpper i j (U i j) * U' := by
      dsimp only [U']
      rw [← zr]
      have hcancel : elemUpper i j (U i j) * elemUpper i j (-U i j) = 1 := by
        ext a b
        dsimp only [elemUpper]
        rw [z5]
        by_cases ha : a = i
        · subst ha
          have hsum : ∀ r : Fin m, r ∉ ({i, j} : Finset (Fin m)) →
              ((1 : Matrix (Fin m) (Fin m) ℂ) i r + if i = i ∧ r = j then U i j else 0) *
                ((1 : Matrix (Fin m) (Fin m) ℂ) r b + if r = i ∧ b = j then -U i j else 0) = 0 := by
            intro r hr
            simp only [xj, zu, not_or] at hr
            simp [zc (Ne.symm hr.1), hr.2]
          change (∑ r : Fin m,
              ((1 : Matrix (Fin m) (Fin m) ℂ) i r + if i = i ∧ r = j then U i j else 0) *
                ((1 : Matrix (Fin m) (Fin m) ℂ) r b + if r = i ∧ b = j then -U i j else 0)) =
              (1 : Matrix (Fin m) (Fin m) ℂ) i b
          rw [← x7 (zy {i, j}) (fun r _ hr => hsum r hr)]
          rw [qb hij.ne]
          by_cases hb : b = i
          · subst hb; simp [hij.ne, hij.ne']
          · by_cases hbj : b = j
            · subst hbj; simp [hij.ne, hij.ne']
            · simp [hij.ne, hij.ne', Ne.symm hb, hbj, Ne.symm hbj]
        · rw [zd a]
          · simp [ha]
          · intro r _ hra
            simp [zc (Ne.symm hra), ha]
          · intro ha'; exact absurd (z2 a) ha'
      rw [hcancel, one_mul]
    rw [hU_eq]
    exact hstep i j hij (U i j) U' hU'_tri (ih U' hU'_tri hcard')

private def colDegree {m : ℕ} (s : Fin m × Fin m →₀ ℕ) : Fin m → ℕ :=
  fun j => ∑ i : Fin m, s (i, j)

private def colWeightComp {m : ℕ} (w : Fin m → ℕ) (p : MatPoly m) : MatPoly m :=
  ∑ s ∈ p.support.filter (fun s => colDegree s = w), z7 s (p.coeff s)

private lemma matAct_diagonal_monomial {m : ℕ} (t : Fin m → ℂ) (s : Fin m × Fin m →₀ ℕ) (a : ℂ) :
    matAct (z1 t) (z7 s a) =
      (∏ j : Fin m, t j ^ colDegree s j) • z7 s a := by
  apply matPoly_ext_eval
  intro X
  rw [matEval_matAct, map_smul, smul_eq_mul]
  simp only [matEval, MvPolynomial.aeval_monomial, xd]
  have hprod : (∏ ij ∈ s.support, (X ij.1 ij.2 * t ij.2) ^ s ij) =
      (∏ j : Fin m, t j ^ colDegree s j) * ∏ ij ∈ s.support, (X ij.1 ij.2) ^ s ij := by
    simp_rw [mul_pow, x9]
    rw [mul_comm]
    congr 1
    have h1 : (∏ ij ∈ s.support, t ij.2 ^ s ij) =
        ∏ ij : Fin m × Fin m, t ij.2 ^ s ij := by
      refine Finset.prod_subset (zy _) fun ij _ hij => ?_
      rw [Finsupp.notMem_support_iff.mp hij, pow_zero]
    rw [h1, Fintype.prod_prod_type_right]
    refine zm rfl fun j _ => ?_
    change ∏ i : Fin m, t j ^ s (i, j) = t j ^ colDegree s j
    rw [xc]
    rfl
  change a * (∏ ij ∈ s.support, (X ij.1 ij.2 * t ij.2) ^ s ij) =
      (∏ j : Fin m, t j ^ colDegree s j) * (a * ∏ ij ∈ s.support, (X ij.1 ij.2) ^ s ij)
  rw [hprod]
  ring

private lemma matAct_diagonal_colWeightComp {m : ℕ} (t : Fin m → ℂ) (w : Fin m → ℕ)
    (p : MatPoly m) :
    matAct (z1 t) (colWeightComp w p) =
      (∏ j : Fin m, t j ^ w j) • colWeightComp w p := by
  dsimp only [colWeightComp]
  rw [map_sum, kc]
  refine z4 rfl fun s hs => ?_
  have hdeg : colDegree s = w := (z8.mp hs).2
  rw [matAct_diagonal_monomial, hdeg]

private lemma sum_colWeightComp {m : ℕ} (p : MatPoly m) :
    ∑ w ∈ p.support.image colDegree, colWeightComp w p = p := by
  dsimp only [colWeightComp]
  rw [← Finset.sum_biUnion]
  · have hunion : (p.support.image colDegree).biUnion
        (fun w => p.support.filter (fun s => colDegree s = w)) = p.support := by
      ext s
      simp only [qd, zi, z8]
      constructor
      · rintro ⟨_, _, hs, _⟩; exact hs
      · intro hs; exact ⟨colDegree s, ⟨s, hs, rfl⟩, hs, rfl⟩
    rw [hunion, ← MvPolynomial.as_sum p]
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne ((z8.mp hs₁).2.symm.trans (z8.mp hs₂).2)

private lemma colWeightComp_mem_of_diagonal_inv {m : ℕ} (W : Submodule ℂ (MatPoly m))
    (hD : ∀ (t : Fin m → ℂ), ∀ v ∈ W, matAct (z1 t) v ∈ W)
    {p : MatPoly m} (hp : p ∈ W) (w : Fin m → ℕ) :
    colWeightComp w p ∈ W := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let projW' : MatPoly m →ₗ[ℂ] W' := W'.projectionOnto W hcompl.symm
  have h0 : projW' (colWeightComp w p) = 0 := by
    apply Subtype.ext
    apply zz
    intro s
    let S : Finset (Fin m → ℕ) := p.support.image colDegree
    by_cases hw : w ∈ S
    · let Q : MvPolynomial (Fin m) ℂ :=
        ∑ u ∈ S,
          z7 (Finsupp.equivFunOnFinite.symm u)
            (z3 s (projW' (colWeightComp u p)).1)
      have hQ_zero : Q = 0 := by
        apply mvPoly_eq_zero_of_eval_real
        intro x
        let t : Fin m → ℂ := fun j => (x j : ℂ)
        have hdiag_mem : matAct (z1 t) p ∈ W := hD t p hp
        have hproj0 : projW' (matAct (z1 t) p) = 0 :=
          Submodule.projectionOnto_apply_right hcompl.symm ⟨_, hdiag_mem⟩
        have hsum_eq : matAct (z1 t) p =
            ∑ u ∈ S, (∏ j : Fin m, t j ^ u j) • colWeightComp u p := by
          conv_lhs => rw [← sum_colWeightComp p]
          rw [map_sum]
          refine z4 rfl fun u _ => matAct_diagonal_colWeightComp t u p
        have h1 : z3 s (projW' (matAct (z1 t) p)).1 = 0 := by
          simp [hproj0]
        rw [hsum_eq, map_sum] at h1
        have h2 : z9 t Q =
            ∑ u ∈ S, (∏ j : Fin m, t j ^ u j) *
              z3 s (projW' (colWeightComp u p)).1 := by
          dsimp only [Q]
          rw [map_sum]
          refine z4 rfl fun u _ => ?_
          rw [jy, mul_comm]
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          simp
        rw [h2]
        simpa [AddSubmonoidClass.coe_finsetSum, map_sum, zq,
          map_smul, zs, smul_eq_mul] using h1
      have hcoeff := congrArg (z3 (Finsupp.equivFunOnFinite.symm w)) hQ_zero
      rw [x8] at hcoeff
      dsimp only [Q] at hcoeff
      rw [zq, zd w] at hcoeff
      · simpa [zl] using hcoeff
      · intro u _ huw
        rw [zl, if_neg]
        intro hEq
        exact huw ((Finsupp.equivFunOnFinite.symm).injective hEq)
      · intro hnot; exact absurd hw hnot
    · have hemp : p.support.filter (fun s' => colDegree s' = w) = ∅ := by
        rw [xz]
        intro s' hs' hdeg
        exact hw (zi.mpr ⟨s', hs', hdeg⟩)
      simp [colWeightComp, hemp]
  exact (Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm).mp h0

private lemma colWeightComp_ne_zero_of_mem {m : ℕ} {p : MatPoly m} {s : Fin m × Fin m →₀ ℕ}
    (hs : s ∈ p.support) : colWeightComp (colDegree s) p ≠ 0 := by
  intro h0
  have hc := congrArg (z3 s) h0
  rw [x8] at hc
  dsimp only [colWeightComp] at hc
  rw [zq] at hc
  have hsing : ∑ x ∈ p.support.filter (fun s' => colDegree s' = colDegree s),
      z3 s (z7 x (p.coeff x)) = p.coeff s := by
    have hmem : s ∈ p.support.filter (fun s' => colDegree s' = colDegree s) :=
      z8.mpr ⟨hs, rfl⟩
    rw [zt s hmem]
    · rw [zl, if_pos rfl]
    · intro t _ hts; rw [zl, if_neg hts]
  rw [hsing] at hc
  exact (zp.mp hs) hc

private lemma colDegree_eq_of_diagonal_weight {m : ℕ} {w : MatPoly m} {γ : Fin m → ℕ}
    (hwt : ∀ t : Fin m → ℂ, matAct (z1 t) w = (∏ j : Fin m, t j ^ γ j) • w)
    {s0 : Fin m × Fin m →₀ ℕ} (hs0 : s0 ∈ w.support) : colDegree s0 = γ := by
  by_contra hne
  let P1 : MvPolynomial (Fin m) ℂ :=
    ∑ v0 ∈ w.support.image colDegree,
      z7 (Finsupp.equivFunOnFinite.symm v0)
        (z3 s0 (colWeightComp v0 w))
  let P2 : MvPolynomial (Fin m) ℂ :=
    z7 (Finsupp.equivFunOnFinite.symm γ) (z3 s0 w)
  have hPeq : P1 = P2 := by
    suffices P1 - P2 = 0 from sub_eq_zero.mp this
    apply mvPoly_eq_zero_of_eval_real
    intro x
    let t : Fin m → ℂ := fun r => (x r : ℂ)
    have h1 := congrArg (z3 s0) (hwt t)
    conv_lhs at h1 => rw [← sum_colWeightComp w, map_sum]
    rw [zq, zs, smul_eq_mul] at h1
    have hP1 : z9 t P1 =
        ∑ v0 ∈ w.support.image colDegree,
          (∏ r : Fin m, t r ^ v0 r) * z3 s0 (colWeightComp v0 w) := by
      dsimp only [P1]; rw [map_sum]
      refine z4 rfl fun v0 _ => ?_
      rw [jy, mul_comm]; congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; simp
    have hP2 : z9 t P2 =
        (∏ r : Fin m, t r ^ γ r) * z3 s0 w := by
      dsimp only [P2]; rw [jy, mul_comm]; congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; simp
    rw [map_sub, hP1, hP2]
    have hsum_eq : ∑ v0 ∈ w.support.image colDegree,
        z3 s0 (matAct (z1 t) (colWeightComp v0 w)) =
        ∑ v0 ∈ w.support.image colDegree,
          (∏ r : Fin m, t r ^ v0 r) * z3 s0 (colWeightComp v0 w) := by
      refine z4 rfl fun v0 _ => ?_
      rw [matAct_diagonal_colWeightComp, zs, smul_eq_mul]
    rw [← hsum_eq, h1, sub_self]
  have hc := congrArg (z3 (Finsupp.equivFunOnFinite.symm (colDegree s0))) hPeq
  dsimp only [P1, P2] at hc
  rw [zq] at hc
  have hLHS : ∑ v0 ∈ w.support.image colDegree,
      z3 (Finsupp.equivFunOnFinite.symm (colDegree s0))
        (z7 (Finsupp.equivFunOnFinite.symm v0)
          (z3 s0 (colWeightComp v0 w))) =
      z3 s0 (colWeightComp (colDegree s0) w) := by
    rw [zt (colDegree s0) (zi.mpr ⟨s0, hs0, rfl⟩)]
    · rw [zl, if_pos rfl]
    · intro v0 _ hv0
      rw [zl, if_neg]
      intro hEq; exact hv0 ((Finsupp.equivFunOnFinite.symm).injective hEq)
  have hRHS : z3 (Finsupp.equivFunOnFinite.symm (colDegree s0))
      (z7 (Finsupp.equivFunOnFinite.symm γ) (z3 s0 w)) = 0 := by
    rw [zl, if_neg]
    intro hEq; exact hne ((Finsupp.equivFunOnFinite.symm).injective hEq).symm
  rw [hLHS, hRHS] at hc
  dsimp only [colWeightComp] at hc
  rw [zq] at hc
  have hsing : ∑ x ∈ w.support.filter (fun s' => colDegree s' = colDegree s0),
      z3 s0 (z7 x (w.coeff x)) = w.coeff s0 := by
    have hmem : s0 ∈ w.support.filter (fun s' => colDegree s' = colDegree s0) :=
      z8.mpr ⟨hs0, rfl⟩
    rw [zt s0 hmem]
    · rw [zl, if_pos rfl]
    · intro t _ hts; rw [zl, if_neg hts]
  rw [hsing] at hc
  exact (zp.mp hs0) hc

private lemma colDegree_single_apply {m : ℕ} (ab : Fin m × Fin m) (n : ℕ) (k : Fin m) :
    colDegree (Finsupp.single ab n) k = if k = ab.2 then n else 0 := by
  simp only [colDegree]
  by_cases hkb : k = ab.2
  · subst hkb
    rw [if_pos rfl, zd ab.1]
    · simp
    · intro r _ hra
      rw [Finsupp.single_eq_of_ne]
      intro h; exact hra (congrArg Prod.fst h)
    · intro h; exact absurd (z2 ab.1) h
  · rw [if_neg hkb]
    refine zh fun r _ => ?_
    rw [Finsupp.single_eq_of_ne]
    intro h; exact hkb (congrArg Prod.snd h)

private lemma colDegree_add_apply {m : ℕ} (x y : Fin m × Fin m →₀ ℕ) (k : Fin m) :
    colDegree (x + y) k = colDegree x k + colDegree y k := by
  simp only [colDegree, Finsupp.add_apply, x4]

private lemma elemUpper_X_eq {m : ℕ} {i j : Fin m} (hij : i < j) (s : ℂ) (ab : Fin m × Fin m) :
    matAct (elemUpper i j s) (za ab) =
      if ab.2 = j then za (ab.1, j) + zg s * za (ab.1, i)
      else za ab := by
  simp only [matAct, zx, elemUpper, x6, z6]
  by_cases hbj : ab.2 = j
  · subst hbj
    have hsub : ∀ k : Fin m, k ∉ ({ab.2, i} : Finset (Fin m)) →
        za (ab.1, k) *
          zg ((1 : Matrix (Fin m) (Fin m) ℂ) k ab.2 +
            if k = i ∧ ab.2 = ab.2 then s else 0) = 0 := by
      intro k hk
      simp only [xj, zu, not_or] at hk
      simp [zc hk.1, hk.2]
    rw [← x7 (zy {ab.2, i}) (fun k _ hk => hsub k hk)]
    rw [qb hij.ne']
    simp only [xg, zc hij.ne, hij.ne', false_and,
      and_self, ↓reduceIte, add_zero, zero_add, map_one, mul_comm (za _)]
    simp
  · rw [if_neg hbj, zd ab.2]
    · simp [hbj]
    · intro k _ hkb; simp [zc hkb, hbj]
    · intro h; exact absurd (z2 ab.2) h

private lemma elemUpper_monomial_colDegree {m : ℕ} {i j : Fin m} (hij : i < j) (s : ℂ)
    (f : Fin m × Fin m →₀ ℕ) :
    ∀ s' ∈ (matAct (elemUpper i j s) (z7 f (1 : ℂ))).support,
      (∀ k : Fin m, k ≠ i → k ≠ j → colDegree s' k = colDegree f k) ∧
      colDegree f i ≤ colDegree s' i ∧
      colDegree s' i + colDegree s' j = colDegree f i + colDegree f j := by
  induction f using Finsupp.induction with
  | zero =>
    intro s' hs'
    have h1 : matAct (elemUpper i j s) (z7 (0 : Fin m × Fin m →₀ ℕ) (1 : ℂ)) = 1 := by
      rw [j0, map_one, map_one]
    rw [h1, MvPolynomial.support_one] at hs'
    have hs'0 : s' = 0 := zu.mp hs'
    subst hs'0
    simp [colDegree]
  | single_add ab n f hab hn ih =>
    intro s' hs'
    have hsplit : z7 (Finsupp.single ab n + f) (1 : ℂ) =
        (za ab) ^ n * z7 f (1 : ℂ) := by
      rw [x3, qf, one_mul]
    rw [hsplit, map_mul, map_pow] at hs'
    obtain ⟨a', ha', b', hb', hadd⟩ := Finset.mem_add.mp (k3 _ _ hs')
    have ihb := ih b' hb'
    have ha'_prop :
        (∀ k : Fin m, k ≠ i → k ≠ j → colDegree a' k = colDegree (Finsupp.single ab n) k) ∧
        colDegree (Finsupp.single ab n) i ≤ colDegree a' i ∧
        colDegree a' i + colDegree a' j =
          colDegree (Finsupp.single ab n) i + colDegree (Finsupp.single ab n) j := by
      rw [elemUpper_X_eq hij s ab] at ha'
      by_cases hbj : ab.2 = j
      · rw [if_pos hbj, add_pow] at ha'
        obtain ⟨r, hr, ha'r⟩ := qd.mp (q5 ha')
        have hr_le : r ≤ n := qa (Finset.mem_range.mp hr)
        have hterm_eq :
            za (ab.1, j) ^ r *
              (zg s * za (ab.1, i)) ^ (n - r) *
              (j2 n r : MatPoly m) =
            z7
              (Finsupp.single (ab.1, j) r + Finsupp.single (ab.1, i) (n - r))
              (s ^ (n - r) * (j2 n r : ℂ)) := by
          rw [mul_pow, ← map_pow, x3,
            x3]
          have hnat : (j2 n r : MatPoly m) = zg (j2 n r : ℂ) := by
            simp
          rw [hnat, ← j0]
          simp only [qf, mul_one, one_mul, add_zero, zero_add]
        rw [hterm_eq] at ha'r
        have ha'eq : a' = Finsupp.single (ab.1, j) r + Finsupp.single (ab.1, i) (n - r) :=
          zu.mp (xu ha'r)
        subst ha'eq
        refine ⟨fun k hki hkj => ?_, ?_, ?_⟩
        · simp only [colDegree_add_apply, colDegree_single_apply, hbj, hki, hkj, ↓reduceIte, add_zero]
        · simp [colDegree_add_apply, colDegree_single_apply, hbj, hij.ne]
        · simp only [colDegree_add_apply, colDegree_single_apply, hbj, hij.ne, hij.ne',
            ↓reduceIte, zero_add, add_zero]
          omega
      · rw [if_neg hbj, x3] at ha'
        have ha'eq : a' = Finsupp.single ab n :=
          zu.mp (xu ha')
        subst ha'eq
        exact ⟨fun _ _ _ => rfl, le_rfl, rfl⟩
    rw [← hadd]
    refine ⟨fun k hki hkj => ?_, ?_, ?_⟩
    · rw [colDegree_add_apply, colDegree_add_apply, ha'_prop.1 k hki hkj, ihb.1 k hki hkj]
    · rw [colDegree_add_apply, colDegree_add_apply]
      exact add_le_add ha'_prop.2.1 ihb.2.1
    · rw [colDegree_add_apply, colDegree_add_apply, colDegree_add_apply, colDegree_add_apply]
      linarith [ha'_prop.2.2, ihb.2.2]

private lemma colWeightComp_elemUpper_eq_self_of_max {m : ℕ} {W : Submodule ℂ (MatPoly m)}
    (hW : ∀ g : Matrix (Fin m) (Fin m) ℂ, ∀ v ∈ W, matAct g v ∈ W)
    {w : MatPoly m} (hwW : w ∈ W) {γ : Fin m → ℕ}
    (hwt : ∀ t : Fin m → ℂ, matAct (z1 t) w = (∏ j : Fin m, t j ^ γ j) • w)
    (hmax : ∀ u : Fin m → ℕ, ∀ v ∈ W, v ≠ 0 →
      (∀ t : Fin m → ℂ, matAct (z1 t) v = (∏ j : Fin m, t j ^ u j) • v) →
      toLex u ≤ toLex γ) :
    ∀ U : Matrix (Fin m) (Fin m) ℂ, IsUnitUpperTri U → matAct U w = w := by
  have helem : ∀ (i j : Fin m), i < j → ∀ s : ℂ, matAct (elemUpper i j s) w = w := by
    intro i j hij s
    let p : MatPoly m := matAct (elemUpper i j s) w
    have hpW : p ∈ W := hW _ w hwW
    have hp_diag : ∀ t : Fin m → ℂ, (∀ r, t r ≠ 0) →
        matAct (z1 t) p =
          (∏ r : Fin m, t r ^ γ r) • matAct (elemUpper i j (t i * (t j)⁻¹ * s)) w := by
      intro t ht
      dsimp only [p]
      rw [← matAct_mul]
      have hconj : z1 t * elemUpper i j s =
          elemUpper i j (t i * (t j)⁻¹ * s) * z1 t := by
        ext a b
        simp only [elemUpper, xt, xd, x6,
          z6]
        by_cases hab : a = b
        · subst hab
          have hnot : ¬ (a = i ∧ a = j) := by rintro ⟨rfl, h⟩; exact hij.ne h
          simp [hnot]
        · simp only [zc hab, zero_add]
          by_cases h1 : a = i ∧ b = j
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            calc t a * s = t a * s * ((t b)⁻¹ * t b) := by rw [inv_mul_cancel₀ (ht b), mul_one]
              _ = t a * (t b)⁻¹ * s * t b := by ring
          · simp [h1]
      rw [hconj, matAct_mul, hwt t, map_smul]
    have hcomp_zero : ∀ u ∈ p.support.image colDegree, u ≠ γ → colWeightComp u p = 0 := by
      intro u hu hu_ne
      by_contra hnz
      have huW : colWeightComp u p ∈ W :=
        colWeightComp_mem_of_diagonal_inv W (fun t v hv => hW _ v hv) hpW u
      have hu_le : toLex u ≤ toLex γ :=
        hmax u (colWeightComp u p) huW hnz (fun t => matAct_diagonal_colWeightComp t u p)
      obtain ⟨s', hs'_supp, hs'_deg⟩ := zi.mp hu
      have hsupp_p : p.support ⊆ w.support.biUnion
          (fun s0 => (matAct (elemUpper i j s) (z7 s0 (w.coeff s0))).support) := by
        dsimp only [p]
        conv_lhs => rw [w.as_sum, map_sum]
        exact q5
      obtain ⟨s0, hs0, hs'_in⟩ := qd.mp (hsupp_p hs'_supp)
      have hs0_deg : colDegree s0 = γ := colDegree_eq_of_diagonal_weight hwt hs0
      have hmon_smul : matAct (elemUpper i j s) (z7 s0 (w.coeff s0)) =
          w.coeff s0 • matAct (elemUpper i j s) (z7 s0 (1 : ℂ)) := by
        rw [← map_smul, j5, smul_eq_mul, mul_one]
      rw [hmon_smul] at hs'_in
      obtain ⟨hother, hge_i, hsum_ij⟩ :=
        elemUpper_monomial_colDegree hij s s0 s' (jz hs'_in)
      rw [hs'_deg, hs0_deg] at hother hge_i hsum_ij
      have hgt_i : γ i < u i := by
        by_contra hle
        have heq_i : u i = γ i := le_antisymm (not_lt.mp hle) hge_i
        have heq_j : u j = γ j := by omega
        apply hu_ne
        ext k
        by_cases hki : k = i
        · subst hki; exact heq_i
        · by_cases hkj : k = j
          · subst hkj; exact heq_j
          · exact hother k hki hkj
      have hlex_gt : toLex γ < toLex u := by
        refine ⟨i, fun k hk => ?_, hgt_i⟩
        have hki : k ≠ i := hk.ne
        have hkj : k ≠ j := (lt_trans hk hij).ne
        exact (hother k hki hkj).symm
      exact not_lt_of_ge hu_le hlex_gt
    have hp_eq_comp : p = colWeightComp γ p := by
      conv_lhs => rw [← sum_colWeightComp p]
      by_cases hγ : γ ∈ p.support.image colDegree
      · rw [zd γ]
        · intro u hu hu_ne; exact hcomp_zero u hu hu_ne
        · intro h; exact absurd hγ h
      · have h0 : ∑ u ∈ p.support.image colDegree, colWeightComp u p = 0 :=
          zh fun u hu => hcomp_zero u hu (fun heq => hγ (heq ▸ hu))
        have hemp : p.support.filter (fun s' => colDegree s' = γ) = ∅ := by
          rw [xz]
          intro s' hs' hdeg
          exact hγ (zi.mpr ⟨s', hs', hdeg⟩)
        rw [h0]; simp [colWeightComp, hemp]
    apply zz
    intro s'
    have hpoly_c : ∃ q : Polynomial ℂ, ∀ c : ℂ,
        z3 s' (matAct (elemUpper i j (c * s)) w) = q.eval c := by
      obtain ⟨Q, hQ⟩ := matAct_eval_is_poly w (q1 ℂ s')
      let q : Polynomial ℂ :=
        zk
          (fun ab : Fin m × Fin m =>
            if ab.1 = ab.2 then (1 : Polynomial ℂ)
            else if ab.1 = i ∧ ab.2 = j then zo s * x2
            else 0) Q
      refine ⟨q, fun c => ?_⟩
      change (q1 ℂ s') (matAct (elemUpper i j (c * s)) w) = q.eval c
      rw [hQ (elemUpper i j (c * s))]
      dsimp only [q, matEval]
      have hev : (zk (fun ab : Fin m × Fin m =>
          if ab.1 = ab.2 then (1 : Polynomial ℂ)
          else if ab.1 = i ∧ ab.2 = j then zo s * x2
          else 0) Q).eval c =
          zk (fun ab : Fin m × Fin m =>
            (if ab.1 = ab.2 then (1 : Polynomial ℂ)
             else if ab.1 = i ∧ ab.2 = j then zo s * x2
             else 0).eval c) Q := by
        change (k7 c) (zk _ Q) = _
        rw [← AlgHom.comp_apply]
        congr 1
        ext ab
        simp
      rw [hev]
      congr 1
      ext ab
      simp only [zx, elemUpper, x6, z6]
      by_cases hab : ab.1 = ab.2
      · rw [if_pos hab, hab, xg]
        have hnot : ¬ (ab.2 = i ∧ ab.2 = j) := by
          rintro ⟨h1, h2⟩; rw [← h1, h2] at hij; exact lt_irrefl j hij
        simp [hnot]
      · rw [if_neg hab, zc hab, zero_add]
        by_cases h1 : ab.1 = i ∧ ab.2 = j
        · rw [if_pos h1, if_pos h1, q0, xv, qg, mul_comm]
        · rw [if_neg h1, if_neg h1, Polynomial.eval_zero]
    obtain ⟨q, hq⟩ := hpoly_c
    have hq_const : ∀ c : ℂ, c ≠ 0 → q.eval c = z3 s' p := by
      intro c hc
      let t : Fin m → ℂ := fun r => if r = i then c else 1
      have ht : ∀ r, t r ≠ 0 := by
        intro r
        by_cases hri : r = i <;> simp [t, hri, hc]
      have h1 := hp_diag t ht
      have h2 : matAct (z1 t) p = (∏ r : Fin m, t r ^ γ r) • p := by
        rw [hp_eq_comp, matAct_diagonal_colWeightComp]
      have hti : t i * (t j)⁻¹ * s = c * s := by
        simp [t, hij.ne']
      rw [h2, hti] at h1
      have hprod_ne : (∏ r : Fin m, t r ^ γ r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (ht r)
      have heq_mat : matAct (elemUpper i j (c * s)) w = p :=
        smul_right_injective (MatPoly m) hprod_ne h1.symm
      rw [← hq c, heq_mat]
    have hq_eq : q = zo (z3 s' p) := by
      by_contra hne
      have hsub_ne : q - zo (z3 s' p) ≠ 0 := sub_ne_zero.mpr hne
      have hinf : j6 {c : ℂ | (q - zo (z3 s' p)).eval c = 0} := by
        have hsub : Set.compl {(0 : ℂ)} ⊆
            {c : ℂ | (q - zo (z3 s' p)).eval c = 0} := by
          intro c hc
          have hc' : c ≠ 0 := hc
          simp [hq_const c hc']
        exact (qy.sdiff (jm 0)).mono (by
          intro c hc; exact hsub hc.2)
      have hfin : ({c : ℂ | (q - zo (z3 s' p)).eval c = 0}).Finite := by
        have hsub : {c : ℂ | (q - zo (z3 s' p)).eval c = 0} ⊆
            ((q - zo (z3 s' p)).roots.toFinset : Set ℂ) := by
          intro c hc
          simp only [Finset.mem_coe, Multiset.mem_toFinset, q7 hsub_ne]
          exact hc
        exact (q2 _).subset hsub
      exact hinf hfin
    have h0 := hq 0
    rw [hq_eq, xv, zero_mul] at h0
    have he0 : elemUpper i j 0 = 1 := by
      ext a b
      simp only [elemUpper, x6, z6]
      split_ifs <;> simp
    rw [he0, matAct_one] at h0
    exact h0.symm
  exact unitUpper_induction (fun U => matAct U w = w) (matAct_one w)
    (fun i j hij s U _ hU => by rw [matAct_mul, hU, helem i j hij s])

/-! #### Unitary-Invariant Sesquilinear Forms, Orthogonal Complements, and Real Orthonormal Basis -/

private lemma exists_unitary_compl {m : ℕ}
    [MeasurableSpace (Unitary m)] [BorelSpace (Unitary m)]
    (μ : Measure (Unitary m)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {W : Submodule ℂ (MatPoly m)} [FiniteDimensional ℂ W]
    (hW : ∀ U : Unitary m, ∀ v ∈ W, matAct U.val v ∈ W)
    (S : Submodule ℂ W)
    (hS : ∀ U : Unitary m, ∀ v ∈ S, (⟨matAct U.val v.1, hW U v.1 v.2⟩ : W) ∈ S) :
    ∃ T : Submodule ℂ W,
      (∀ U : Unitary m, ∀ v ∈ T, (⟨matAct U.val v.1, hW U v.1 v.2⟩ : W) ∈ T) ∧
      IsCompl S T := by
  have : CompactSpace (Unitary m) := compactSpace_unitary m
  have : SecondCountableTopology (Unitary m) := secondCountable_unitary m
  let b := Module.finBasis ℂ W
  let act (U : Unitary m) (v : W) : W := ⟨matAct U.val v.1, hW U v.1 v.2⟩
  have hact_cont : ∀ (v : W) (i : Fin (Module.finrank ℂ W)),
      Continuous (fun U : Unitary m => b.repr (act U v) i) := by
    intro v i
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let projW : MatPoly m →ₗ[ℂ] W := W.projectionOnto W' hcompl
    let φ : MatPoly m →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((b.repr.toLinearMap).comp projW)
    obtain ⟨q, hq⟩ := matAct_eval_is_poly v.1 φ
    have heq : (fun U : Unitary m => b.repr (act U v) i) =
        (fun U : Unitary m => matEval U.val q) := by
      ext U
      rw [← hq U.val]
      have hp : projW (matAct U.val v.1) = act U v :=
        Submodule.projectionOnto_apply_left hcompl (act U v)
      simp [φ, hp]
    rw [heq]
    exact (poly_func_continuous q).comp continuous_subtype_val
  let B0 (u v : W) : ℂ := ∑ i, star (b.repr u i) * b.repr v i
  let B (u v : W) : ℂ := ∫ U, B0 (act U u) (act U v) ∂μ
  have hB0_cont : ∀ u v : W, Continuous (fun U : Unitary m => B0 (act U u) (act U v)) := by
    intro u v
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_star.comp (hact_cont u i)).mul (hact_cont v i)
  have hB_add_right : ∀ u v₁ v₂ : W, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    intro u v₁ v₂
    dsimp only [B]
    have hfun : (fun U => B0 (act U u) (act U (v₁ + v₂))) =
        (fun U => B0 (act U u) (act U v₁) + B0 (act U u) (act U v₂)) := by
      ext U
      have hact_add : act U (v₁ + v₂) = act U v₁ + act U v₂ := by apply Subtype.ext; exact map_add _ _ _
      rw [hact_add]
      simp only [B0, map_add, Finsupp.add_apply, mul_add, x4]
    rw [hfun, integral_add (continuous_integrable (hB0_cont u v₁))
      (continuous_integrable (hB0_cont u v₂))]
  have hB_smul_right : ∀ (u v : W) (c : ℂ), B u (c • v) = c * B u v := by
    intro u v c
    dsimp only [B]
    have hfun : (fun U => B0 (act U u) (act U (c • v))) =
        (fun U => c • B0 (act U u) (act U v)) := by
      ext U
      have hact_sm : act U (c • v) = c • act U v := by apply Subtype.ext; exact map_smul _ _ _
      rw [hact_sm]
      simp only [B0, map_smul, Finsupp.smul_apply, smul_eq_mul, xo]
      refine z4 rfl fun i _ => by ring
    rw [hfun, integral_smul, smul_eq_mul]
  have hB_inv : ∀ (g : Unitary m) (u v : W), B (act g u) (act g v) = B u v := by
    intro g u v
    dsimp only [B]
    have hfun : (fun U => B0 (act U (act g u)) (act U (act g v))) =
        (fun U => B0 (act (U * g) u) (act (U * g) v)) := by
      ext U
      have hu : act U (act g u) = act (U * g) u := by apply Subtype.ext; exact (matAct_mul U.val g.val u.1).symm
      have hv : act U (act g v) = act (U * g) v := by apply Subtype.ext; exact (matAct_mul U.val g.val v.1).symm
      rw [hu, hv]
    rw [hfun]
    exact compact_haar_integral_mul_right μ (fun U => B0 (act U u) (act U v)) (hB0_cont u v) g
  have hB_pos : ∀ u : W, u ≠ 0 → 0 < (B u u).re := by
    intro u hu
    dsimp only [B]
    have hre : (∫ U, B0 (act U u) (act U u) ∂μ).re =
        ∫ U, (B0 (act U u) (act U u)).re ∂μ :=
      (jl.integral_comp_comm (continuous_integrable (hB0_cont u u))).symm
    rw [hre]
    have hpoint : ∀ U : Unitary m, 0 < (B0 (act U u) (act U u)).re := by
      intro U
      have hne : act U u ≠ 0 := by
        intro h0
        apply hu
        have h1 : act U⁻¹ (act U u) = u := by
          apply Subtype.ext
          change matAct U⁻¹.val (matAct U.val u.1) = u.1
          rw [← matAct_mul]
          have hmul : U⁻¹.val * U.val = 1 := by simp
          rw [hmul, matAct_one]
        rw [h0] at h1
        have hact0 : act U⁻¹ 0 = 0 := by apply Subtype.ext; exact map_zero _
        rw [hact0] at h1
        exact h1.symm
      have hrepr : b.repr (act U u) ≠ 0 := fun h0 => hne (b.repr.injective (by simpa using h0))
      obtain ⟨i, hi⟩ : ∃ i, b.repr (act U u) i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hrepr (Finsupp.ext hall)
      have hsum : (B0 (act U u) (act U u)).re = ∑ j, ‖b.repr (act U u) j‖ ^ 2 := by
        simp only [B0, jw]
        refine z4 rfl fun j _ => ?_
        rw [xf, k2, ← qs, qh]
      rw [hsum]
      have hpos_i : 0 < ‖b.repr (act U u) i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
      exact lt_of_lt_of_le hpos_i
        (q9 (fun j _ => sq_nonneg ‖b.repr (act U u) j‖) (z2 i))
    have hmin_pos : ∃ c : ℝ, 0 < c ∧ ∀ U : Unitary m, c ≤ (B0 (act U u) (act U u)).re := by
      have hcont_re : Continuous (fun U : Unitary m => (B0 (act U u) (act U u)).re) :=
        qe.comp (hB0_cont u u)
      obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_re.continuousOn
      exact ⟨(B0 (act U0 u) (act U0 u)).re, hpoint U0, fun U => hU0 (Set.mem_univ U)⟩
    obtain ⟨c, hc_pos, hcle⟩ := hmin_pos
    have hint_le : ∫ _ : Unitary m, c ∂μ ≤ ∫ U, (B0 (act U u) (act U u)).re ∂μ :=
      integral_mono (integrable_const c)
        (continuous_integrable (qe.comp (hB0_cont u u))) hcle
    have hint_c : ∫ _ : Unitary m, c ∂μ = c := by simp
    linarith
  have hB_add_left : ∀ u₁ u₂ v : W, B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    intro u₁ u₂ v
    dsimp only [B]
    have hfun : (fun U => B0 (act U (u₁ + u₂)) (act U v)) =
        (fun U => B0 (act U u₁) (act U v) + B0 (act U u₂) (act U v)) := by
      ext U
      have hadd : act U (u₁ + u₂) = act U u₁ + act U u₂ := by apply Subtype.ext; exact map_add _ _ _
      rw [hadd]
      simp only [B0, map_add, Finsupp.add_apply, star_add, add_mul, x4]
    rw [hfun, integral_add (continuous_integrable (hB0_cont u₁ v))
      (continuous_integrable (hB0_cont u₂ v))]
  have hB_smul_left : ∀ (u v : W) (c : ℂ), B (c • u) v = star c * B u v := by
    intro u v c
    dsimp only [B]
    have hfun : (fun U => B0 (act U (c • u)) (act U v)) =
        (fun U => star c • B0 (act U u) (act U v)) := by
      ext U
      have hsm : act U (c • u) = c • act U u := by apply Subtype.ext; exact map_smul _ _ _
      rw [hsm]
      simp only [B0, map_smul, Finsupp.smul_apply, smul_eq_mul, star_mul', xo]
      refine z4 rfl fun i _ => by ring
    rw [hfun, integral_smul, smul_eq_mul]
  have : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  let eS := Module.finBasis ℂ S
  let Φ : W →ₗ[ℂ] (Fin (Module.finrank ℂ S) → ℂ) :=
    { toFun := fun v k => B (eS k).1 v
      map_add' := fun v₁ v₂ => by ext k; exact hB_add_right (eS k).1 v₁ v₂
      map_smul' := fun c v => by ext k; exact hB_smul_right (eS k).1 v c }
  let T : Submodule ℂ W := LinearMap.ker Φ
  have hT_iff : ∀ v : W, v ∈ T ↔ ∀ s : S, B s.1 v = 0 := by
    intro v
    constructor
    · intro hv s
      have hrepr : s = ∑ k, eS.repr s k • eS k := (eS.sum_repr s).symm
      have hval : s.1 = ∑ k, eS.repr s k • (eS k).1 := by
        have h1 := congrArg Subtype.val hrepr
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        exact h1
      rw [hval]
      have hsum : ∀ (F : Finset (Fin (Module.finrank ℂ S))) (f : Fin (Module.finrank ℂ S) → W),
          B (∑ k ∈ F, f k) v = ∑ k ∈ F, B (f k) v := by
        intro F f
        induction F using qo with
        | empty =>
          have h0 : B 0 v = 0 := by
            have := hB_smul_left 0 v 0
            simpa using this
          simpa using h0
        | insert a F ha ih =>
          rw [xi ha, hB_add_left, ih, xi ha]
      rw [hsum]
      refine zh fun k _ => ?_
      rw [hB_smul_left]
      have hk : B (eS k).1 v = 0 := congrFun (LinearMap.mem_ker.mp hv) k
      rw [hk, mul_zero]
    · intro hv
      rw [LinearMap.mem_ker]
      ext k
      exact hv (eS k)
  have hT_inv : ∀ U : Unitary m, ∀ v ∈ T, act U v ∈ T := by
    intro U v hv
    rw [hT_iff] at hv ⊢
    intro s
    have hs_inv : act U⁻¹ s.1 ∈ S := hS U⁻¹ s.1 s.2
    have hact_cancel : act U (act U⁻¹ s.1) = s.1 := by
      apply Subtype.ext
      change matAct U.val (matAct U⁻¹.val s.1.1) = s.1.1
      rw [← matAct_mul]
      have hmul : U.val * U⁻¹.val = 1 := by simp
      rw [hmul, matAct_one]
    calc B s.1 (act U v) = B (act U (act U⁻¹ s.1)) (act U v) := by rw [hact_cancel]
      _ = B (act U⁻¹ s.1) v := hB_inv U (act U⁻¹ s.1) v
      _ = 0 := hv ⟨act U⁻¹ s.1, hs_inv⟩
  have hdisj : Disjoint S T := by
    rw [Submodule.disjoint_def]
    intro v hvS hvT
    have h0 : B v v = 0 := (hT_iff v).mp hvT ⟨v, hvS⟩
    by_contra hne
    have hpos := hB_pos v hne
    rw [h0, ke] at hpos
    exact lt_irrefl 0 hpos
  have hcodisj : Codisjoint S T := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hrank_add := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hrank_add
    have hnull := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange_le : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ S := by
      calc Module.finrank ℂ (LinearMap.range Φ)
          ≤ Module.finrank ℂ (Fin (Module.finrank ℂ S) → ℂ) := Submodule.finrank_le _
        _ = Module.finrank ℂ S := by simp
    have hle_top : Module.finrank ℂ ↥(S ⊔ T) ≤ Module.finrank ℂ W := Submodule.finrank_le (S ⊔ T)
    have hT_eq : Module.finrank ℂ T = Module.finrank ℂ (LinearMap.ker Φ) := rfl
    omega
  exact ⟨T, hT_inv, ⟨hdisj, hcodisj⟩⟩

private def compactHaarProb (m : ℕ) [MeasurableSpace (Unitary m)] [BorelSpace (Unitary m)] :
    Measure (Unitary m) :=
  letI : CompactSpace (Unitary m) := compactSpace_unitary m
  Measure.haarMeasure
    ({ carrier := kg
       isCompact' := isCompact_univ
       interior_nonempty' := by simp } : TopologicalSpace.PositiveCompacts (Unitary m))

private lemma compactHaarProb_isMulLeftInvariant (m : ℕ)
    [MeasurableSpace (Unitary m)] [BorelSpace (Unitary m)] :
    (compactHaarProb m).IsMulLeftInvariant := by
  have : CompactSpace (Unitary m) := compactSpace_unitary m
  have : SecondCountableTopology (Unitary m) := secondCountable_unitary m
  dsimp only [compactHaarProb]
  exact Measure.isMulLeftInvariant_haarMeasure _

private lemma compactHaarProb_isProb (m : ℕ)
    [MeasurableSpace (Unitary m)] [BorelSpace (Unitary m)] :
    IsProbabilityMeasure (compactHaarProb m) := by
  have : CompactSpace (Unitary m) := compactSpace_unitary m
  refine ⟨?_⟩
  dsimp only [compactHaarProb]
  exact Measure.haarMeasure_self

private lemma V_mul_mem {m : ℕ} (a b : Partition m) {f g : MatPoly m}
    (hf : f ∈ V a) (hg : g ∈ V b) : f * g ∈ V (partAdd a b) := by
  let W : Submodule ℂ (MatPoly m) :=
    Submodule.span ℂ {h : MatPoly m | ∃ f' ∈ V a, ∃ g' ∈ V b, h = f' * g'}
  have hW_deg : W ≤ xn (Fin m × Fin m) ℂ
      ((hwPoly a).totalDegree + (hwPoly b).totalDegree) := by
    rw [Submodule.span_le]
    rintro _ ⟨f', hf', g', hg', rfl⟩
    rw [SetLike.mem_coe, x0]
    have h1 : f'.totalDegree ≤ (hwPoly a).totalDegree :=
      (x0 _ _ _).mp (V_le_restrictTotalDegree a hf')
    have h2 : g'.totalDegree ≤ (hwPoly b).totalDegree :=
      (x0 _ _ _).mp (V_le_restrictTotalDegree b hg')
    exact le_trans (jq f' g') (add_le_add h1 h2)
  have : FiniteDimensional ℂ
      (xn (Fin m × Fin m) ℂ
        ((hwPoly a).totalDegree + (hwPoly b).totalDegree)) :=
    finiteDimensional_restrictTotalDegree (Fin m × Fin m) _
  have : FiniteDimensional ℂ W :=
    Module.Finite.of_injective (Submodule.inclusion hW_deg) (Submodule.inclusion_injective _)
  have hW_act : ∀ M : Matrix (Fin m) (Fin m) ℂ, ∀ v ∈ W, matAct M v ∈ W := by
    intro M v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨f', hf', g', hg', rfl⟩
      rw [map_mul]
      exact Submodule.subset_span ⟨matAct M f', matAct_mem_V a M hf',
        matAct M g', matAct_mem_V b M hg', rfl⟩
    · simp [map_zero]
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hW_leftL : ∀ v ∈ W, ∀ L X : Matrix (Fin m) (Fin m) ℂ, IsUnitLowerTri L →
      matEval (L * X) v = matEval X v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨f', hf', g', hg', rfl⟩ L X hL
      rw [map_mul, map_mul, V_left_unitLower_inv a hf' L X hL,
        V_left_unitLower_inv b hg' L X hL]
    · intros; simp
    · intro x y _ _ hx hy L X hL; simp [map_add, hx L X hL, hy L X hL]
    · intro c x _ hx L X hL; simp [map_smul, hx L X hL]
  have hW_leftD : ∀ v ∈ W, ∀ (t : Fin m → ℂ) (X : Matrix (Fin m) (Fin m) ℂ),
      matEval (z1 t * X) v =
        (∏ i : Fin m, t i ^ (partAdd a b).1 i) * matEval X v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨f', hf', g', hg', rfl⟩ t X
      rw [map_mul, map_mul, V_left_diagonal_weight a hf' t X,
        V_left_diagonal_weight b hg' t X]
      have hprod : (∏ i : Fin m, t i ^ a.1 i) * (∏ i : Fin m, t i ^ b.1 i) =
          ∏ i : Fin m, t i ^ (partAdd a b).1 i := by
        rw [← x9]
        refine zm rfl fun i _ => ?_
        dsimp [partAdd]
        rw [pow_add]
      rw [← hprod]; ring
    · intros; simp
    · intro x y _ _ hx hy t X; simp [map_add, hx t X, hy t X, mul_add]
    · intro c x _ hx t X; simp [map_smul, hx t X]; ring
  have hVab_le : V (partAdd a b) ≤ W := by
    rw [V, Submodule.span_le]
    rintro _ ⟨M, rfl⟩
    change matAct M (hwPoly (partAdd a b)) ∈ W
    rw [hwPoly_add, map_mul]
    exact Submodule.subset_span ⟨matAct M (hwPoly a), matAct_mem_V a M (hwPoly_mem_V a),
      matAct M (hwPoly b), matAct_mem_V b M (hwPoly_mem_V b), rfl⟩
  let S : Submodule ℂ W := (V (partAdd a b)).comap W.subtype
  have hS_inv : ∀ U : Unitary m, ∀ v ∈ S, (⟨matAct U.val v.1, hW_act U.val v.1 v.2⟩ : W) ∈ S := by
    intro U v hv
    exact matAct_mem_V (partAdd a b) U.val hv
  let _ : MeasurableSpace (Unitary m) := borel (Unitary m)
  have : BorelSpace (Unitary m) := ⟨rfl⟩
  let μ := compactHaarProb m
  have : μ.IsMulLeftInvariant := compactHaarProb_isMulLeftInvariant m
  have : IsProbabilityMeasure μ := compactHaarProb_isProb m
  obtain ⟨T, hT_inv, hcompl⟩ :=
    exists_unitary_compl μ (fun U v hv => hW_act U.val v hv) S hS_inv
  have hT_bot : T = ⊥ := by
    by_contra hne
    let Tpoly : Submodule ℂ (MatPoly m) := T.map W.subtype
    have hTpoly_U : ∀ U : Unitary m, ∀ v ∈ Tpoly, matAct U.val v ∈ Tpoly := by
      rintro U _ ⟨v, hvT, rfl⟩
      exact ⟨⟨matAct U.val v.1, hW_act U.val v.1 v.2⟩, hT_inv U v hvT, rfl⟩
    have hTpoly_all : ∀ M : Matrix (Fin m) (Fin m) ℂ, ∀ v ∈ Tpoly, matAct M v ∈ Tpoly :=
      submodule_matAct_inv_of_unitary Tpoly hTpoly_U
    have hTpoly_le : Tpoly ≤ W := by
      rintro _ ⟨v, _, rfl⟩; exact v.2
    -- Every nonzero vector in `Tpoly` has finite support, hence has a nonzero `colWeightComp` in `Tpoly`!
    -- Since `Tpoly ≤ restrictTotalDegree D`, the set of column-weights of nonzero weight vectors in `Tpoly` is finite & nonempty!
    let D := (hwPoly a).totalDegree + (hwPoly b).totalDegree
    let allWts : Finset (Fin m → ℕ) :=
      xx (fun f : Fin m → Fin (D + 1) => fun j => (f j).val) zb
    let activeWts : Finset (Fin m → ℕ) :=
      allWts.filter fun u => ∃ v ∈ Tpoly, v ≠ 0 ∧
        ∀ t : Fin m → ℂ, matAct (z1 t) v = (∏ j : Fin m, t j ^ u j) • v
    have hactive_ne : activeWts.Nonempty := by
      obtain ⟨v0, hv0T, hv0_ne⟩ : ∃ v0 ∈ T, v0 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        rw [Submodule.eq_bot_iff]
        exact hall
      have hv0_poly_ne : v0.1 ≠ 0 := fun h0 => hv0_ne (Subtype.ext h0)
      have hv0_mem : v0.1 ∈ Tpoly := ⟨v0, hv0T, rfl⟩
      obtain ⟨s, hs⟩ := xw.mpr hv0_poly_ne
      let u := colDegree s
      have hu_all : u ∈ allWts := by
        have hsd : s.sum (fun _ k => k) ≤ D :=
          le_trans (xl hs)
            ((x0 _ _ _).mp (hW_deg (hTpoly_le hv0_mem)))
        refine zi.mpr ⟨fun j => ⟨u j, ?_⟩, z2 _, rfl⟩
        have huj : u j ≤ s.sum (fun _ k => k) := by
          dsimp only [u, colDegree]
          have hsub : xx (fun i : Fin m => (i, j)) zb ⊆ zb :=
            zy _
          calc ∑ i : Fin m, s (i, j)
              = ∑ p ∈ xx (fun i : Fin m => (i, j)) zb, s p := by
                  rw [j7 (fun x _ y _ h => congrArg Prod.fst h)]
            _ ≤ ∑ p : Fin m × Fin m, s p :=
                  j9 hsub (fun _ _ _ => kh _)
            _ = s.sum (fun _ k => k) := by
                  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        omega
      refine ⟨u, z8.mpr ⟨hu_all, colWeightComp u v0.1, ?_, ?_, ?_⟩⟩
      · exact colWeightComp_mem_of_diagonal_inv Tpoly (fun t v hv => hTpoly_all _ v hv) hv0_mem u
      · exact colWeightComp_ne_zero_of_mem hs
      · intro t; exact matAct_diagonal_colWeightComp t u v0.1
    let lexWts : Finset (Lex (Fin m → ℕ)) := activeWts.image toLex
    have hlex_ne : lexWts.Nonempty := hactive_ne.image toLex
    let γLex : Lex (Fin m → ℕ) := lexWts.max' hlex_ne
    obtain ⟨γ, hγ_act, hγ_eq⟩ := zi.mp (Finset.max'_mem lexWts hlex_ne)
    obtain ⟨w, hwT, hw_ne, hw_wt⟩ := (z8.mp hγ_act).2
    have hmax : ∀ u : Fin m → ℕ, ∀ v ∈ Tpoly, v ≠ 0 →
        (∀ t : Fin m → ℂ, matAct (z1 t) v = (∏ j : Fin m, t j ^ u j) • v) →
        toLex u ≤ toLex γ := by
      intro u v hvT hv_ne hv_wt
      have hu_all : u ∈ allWts := by
        obtain ⟨s, hs⟩ := xw.mpr hv_ne
        have hdeg_s : colDegree s = u := colDegree_eq_of_diagonal_weight hv_wt hs
        rw [← hdeg_s]
        have hsd : s.sum (fun _ k => k) ≤ D :=
          le_trans (xl hs)
            ((x0 _ _ _).mp (hW_deg (hTpoly_le hvT)))
        refine zi.mpr ⟨fun j => ⟨colDegree s j, ?_⟩, z2 _, rfl⟩
        have huj : colDegree s j ≤ s.sum (fun _ k => k) := by
          dsimp only [colDegree]
          have hsub : xx (fun i : Fin m => (i, j)) zb ⊆ zb :=
            zy _
          calc ∑ i : Fin m, s (i, j)
              = ∑ p ∈ xx (fun i : Fin m => (i, j)) zb, s p := by
                  rw [j7 (fun x _ y _ h => congrArg Prod.fst h)]
            _ ≤ ∑ p : Fin m × Fin m, s p :=
                  j9 hsub (fun _ _ _ => kh _)
            _ = s.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        omega
      have hu_act : u ∈ activeWts := z8.mpr ⟨hu_all, v, hvT, hv_ne, hv_wt⟩
      rw [hγ_eq]
      exact Finset.le_max' lexWts (toLex u) (zi.mpr ⟨u, hu_act, rfl⟩)
    have hw_U : ∀ X U : Matrix (Fin m) (Fin m) ℂ, IsUnitUpperTri U →
        matEval (X * U) w = matEval X w := by
      intro X U hU
      rw [← matEval_matAct, colWeightComp_elemUpper_eq_self_of_max hTpoly_all hwT hw_wt hmax U hU]
    have hw_eq := ldu_uniqueness (partAdd a b) w
      (fun L X hL => hW_leftL w (hTpoly_le hwT) L X hL)
      (fun t X => hW_leftD w (hTpoly_le hwT) t X)
      hw_U
    have hw_in_V : w ∈ V (partAdd a b) := by
      rw [hw_eq, ← zf]
      exact Submodule.smul_mem _ _ (hwPoly_mem_V (partAdd a b))
    obtain ⟨wW, hwWT, rfl⟩ := hwT
    have hwW_in_S : wW ∈ S := hw_in_V
    have hwW_zero : wW = 0 := Submodule.disjoint_def.mp hcompl.1 wW hwW_in_S hwWT
    exact hw_ne (congrArg Subtype.val hwW_zero)
  have hS_top : S = ⊤ := by
    have hsup : S ⊔ T = ⊤ := codisjoint_iff.mp hcompl.2
    rw [hT_bot, sup_bot_eq] at hsup
    exact hsup
  have hfgW : f * g ∈ W := Submodule.subset_span ⟨f, hf, g, hg, rfl⟩
  have hmemS : (⟨f * g, hfgW⟩ : W) ∈ S := by rw [hS_top]; trivial
  exact hmemS

/-! #### Real Structure and Identity A: Integral of `chi_mu(U * conj U)` -/

private def polyConj {m : ℕ} (p : MatPoly m) : MatPoly m :=
  MvPolynomial.map (starRingEnd ℂ) p

private lemma polyConj_invol {m : ℕ} (p : MatPoly m) : polyConj (polyConj p) = p := by
  dsimp only [polyConj]
  rw [MvPolynomial.map_map]
  have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext z; simp
  rw [hcomp, MvPolynomial.map_id]

private lemma polyConj_matAct {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) (p : MatPoly m) :
    polyConj (matAct g p) = matAct (g.map (star : ℂ → ℂ)) (polyConj p) := by
  induction p using xe with
  | C a =>
    simp [polyConj, matAct]
  | add p₁ p₂ h₁ h₂ =>
    have hadd1 : polyConj (matAct g (p₁ + p₂)) = polyConj (matAct g p₁) + polyConj (matAct g p₂) := by
      simp [polyConj, map_add]
    have hadd2 : matAct (g.map (star : ℂ → ℂ)) (polyConj (p₁ + p₂)) =
        matAct (g.map (star : ℂ → ℂ)) (polyConj p₁) + matAct (g.map (star : ℂ → ℂ)) (polyConj p₂) := by
      simp [polyConj, map_add]
    rw [hadd1, hadd2, h₁, h₂]
  | mul_X p ij hp =>
    have hmul1 : polyConj (matAct g (p * za ij)) =
        polyConj (matAct g p) * polyConj (matAct g (za ij)) := by
      simp [polyConj, map_mul]
    have hmul2 : matAct (g.map (star : ℂ → ℂ)) (polyConj (p * za ij)) =
        matAct (g.map (star : ℂ → ℂ)) (polyConj p) *
          matAct (g.map (star : ℂ → ℂ)) (polyConj (za ij)) := by
      simp [polyConj, map_mul]
    rw [hmul1, hmul2, hp]
    congr 1
    simp only [polyConj, matAct, zx, MvPolynomial.map_X, map_sum, map_mul,
      q4, xq]
    rfl

private lemma polyConj_hwPoly {m : ℕ} (lam : Partition m) :
    polyConj (hwPoly lam) = hwPoly lam := by
  dsimp only [polyConj, hwPoly, leadingMinorPoly, leadingMinor]
  rw [map_prod]
  refine zm rfl fun k _ => ?_
  rw [map_pow]
  congr 1
  have hmap : (MvPolynomial.map (starRingEnd ℂ)).mapMatrix
      ((XMat m).submatrix (Fin.castLE (ze k.isLt))
        (Fin.castLE (ze k.isLt))) =
      (XMat m).submatrix (Fin.castLE (ze k.isLt))
        (Fin.castLE (ze k.isLt)) := by
    ext i j
    simp [RingHom.mapMatrix_apply, xq, XMat]
  rw [RingHom.map_det, hmap]

private lemma polyConj_mem_V {m : ℕ} (lam : Partition m) {p : MatPoly m} (hp : p ∈ V lam) :
    polyConj p ∈ V lam := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨g, rfl⟩
    rw [polyConj_matAct, polyConj_hwPoly]
    exact Submodule.subset_span ⟨g.map star, rfl⟩
  · simp [polyConj]
  · intro x y _ _ hx hy; rw [polyConj, map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    have hsm : polyConj (c • x) = star c • polyConj x := by
      dsimp only [polyConj]
      rw [zf, map_mul, q4, ← zf]
      rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ hx

private def vConj {m : ℕ} (lam : Partition m) (v : V lam) : V lam :=
  ⟨polyConj v.1, polyConj_mem_V lam v.2⟩

private def VrealSub {m : ℕ} (lam : Partition m) : Submodule ℝ (V lam) where
  carrier := {v : V lam | vConj lam v = v}
  add_mem' {u v} hu hv := by
    apply Subtype.ext
    change polyConj (u.1 + v.1) = u.1 + v.1
    rw [polyConj, map_add]
    exact congrArg₂ (· + ·) (congrArg Subtype.val hu) (congrArg Subtype.val hv)
  zero_mem' := by apply Subtype.ext; simp [vConj, polyConj]
  smul_mem' r {v} hv := by
    apply Subtype.ext
    change polyConj ((r : ℂ) • v.1) = (r : ℂ) • v.1
    have hv' : polyConj v.1 = v.1 := congrArg Subtype.val hv
    rw [polyConj, zf, map_mul, q4, jc,
      ← polyConj, hv', ← zf]

private lemma vReal_re_mem {m : ℕ} (lam : Partition m) (v : V lam) :
    ((1 / 2 : ℂ) • (v + vConj lam v)) ∈ VrealSub lam := by
  apply Subtype.ext
  change polyConj ((1 / 2 : ℂ) • (v.1 + polyConj v.1)) = (1 / 2 : ℂ) • (v.1 + polyConj v.1)
  rw [polyConj, zf, map_mul, q4, map_add]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [hhalf, ← polyConj, ← polyConj, polyConj_invol, add_comm, ← zf]

private lemma vReal_im_mem {m : ℕ} (lam : Partition m) (v : V lam) :
    (((-x5) / 2 : ℂ) • (v - vConj lam v)) ∈ VrealSub lam := by
  apply Subtype.ext
  change polyConj (((-x5) / 2 : ℂ) • (v.1 - polyConj v.1)) =
    ((-x5) / 2 : ℂ) • (v.1 - polyConj v.1)
  rw [polyConj, zf, map_mul, q4, map_sub]
  have hcoeff : (starRingEnd ℂ) ((-x5) / 2 : ℂ) = x5 / 2 := by
    rw [map_div₀, map_neg, Complex.conj_I, map_ofNat]; ring
  rw [hcoeff, ← polyConj, ← polyConj, polyConj_invol]
  have hneg : zg (x5 / 2) * (polyConj v.1 - v.1) =
      zg ((-x5) / 2) * (v.1 - polyConj v.1) := by
    have : (zg (x5 / 2) : MatPoly m) = -zg ((-x5) / 2) := by
      rw [← map_neg]; congr 1; ring
    rw [this]; ring
  rw [hneg, ← zf]

private lemma vReal_split {m : ℕ} (lam : Partition m) (v : V lam) :
    v = ((1 / 2 : ℂ) • (v + vConj lam v)) +
      x5 • (((-x5) / 2 : ℂ) • (v - vConj lam v)) := by
  rw [smul_smul]
  have h1 : x5 * (-x5 / 2) = 1 / 2 := by
    have hI : x5 * x5 = -1 := Complex.I_mul_I
    linear_combination -(1 / 2 : ℂ) * hI
  rw [h1, smul_add, smul_sub]
  have h2 : (1 / 2 : ℂ) • v + (1 / 2 : ℂ) • v = v := by
    rw [← add_smul]; norm_num
  calc v = ((1 / 2 : ℂ) • v + (1 / 2 : ℂ) • v) +
        ((1 / 2 : ℂ) • vConj lam v - (1 / 2 : ℂ) • vConj lam v) := by
        rw [h2, sub_self, add_zero]
    _ = (1 / 2 : ℂ) • v + (1 / 2 : ℂ) • vConj lam v +
        ((1 / 2 : ℂ) • v - (1 / 2 : ℂ) • vConj lam v) := by abel

private lemma vReal_linInd_to_complex {m k : ℕ} (lam : Partition m) {f : Fin k → V lam}
    (hfJ : ∀ i, vConj lam (f i) = f i) (hf : LinearIndependent ℝ f) :
    LinearIndependent ℂ f := by
  rw [jo] at hf ⊢
  intro g hg i
  have hJhg : vConj lam (∑ r, g r • f r) = 0 := by
    rw [hg]; apply Subtype.ext; simp [vConj, polyConj]
  have hJsum : vConj lam (∑ r, g r • f r) = ∑ r, star (g r) • f r := by
    apply Subtype.ext
    change polyConj (∑ r, g r • f r : V lam).1 = (∑ r, star (g r) • f r : V lam).1
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, polyConj, map_sum]
    refine z4 rfl fun r _ => ?_
    change (MvPolynomial.map (starRingEnd ℂ)) (g r • (f r).1) = star (g r) • (f r).1
    rw [zf, map_mul, q4, ← polyConj]
    have hfr : polyConj (f r).1 = (f r).1 := congrArg Subtype.val (hfJ r)
    rw [hfr, ← zf]; rfl
  rw [hJsum] at hJhg
  have hre_sum : ∑ r, (g r).re • f r = 0 := by
    have hadd := congrArg ((1 / 2 : ℂ) • ·) (congrArg₂ (· + ·) hg hJhg)
    rw [add_zero, smul_zero, ← x4, kc] at hadd
    rw [← hadd]
    refine z4 rfl fun r _ => ?_
    change ((g r).re : ℂ) • f r = _
    rw [← add_smul, smul_smul]
    congr 1
    have hconj : g r + star (g r) = 2 * ((g r).re : ℂ) := by
      rw [xf, Complex.add_conj]
      push_cast; rfl
    rw [hconj]; ring
  have him_sum : ∑ r, (g r).im • f r = 0 := by
    have hsub := congrArg (((-x5) / 2 : ℂ) • ·) (congrArg₂ (· - ·) hg hJhg)
    rw [sub_zero, smul_zero, ← ka, kc] at hsub
    rw [← hsub]
    refine z4 rfl fun r _ => ?_
    change ((g r).im : ℂ) • f r = _
    rw [← sub_smul, smul_smul]
    congr 1
    have hconj : g r - star (g r) = 2 * ((g r).im : ℂ) * x5 := by
      rw [xf, Complex.sub_conj]
      push_cast; rfl
    rw [hconj]
    linear_combination ((g r).im : ℂ) * Complex.I_sq
  exact k0 (hf (fun r => (g r).re) hre_sum i) (hf (fun r => (g r).im) him_sum i)

private def vReal_basis_to_complex {m k : ℕ} (lam : Partition m)
    (bR : Module.Basis (Fin k) ℝ (VrealSub lam)) : Module.Basis (Fin k) ℂ (V lam) :=
  Module.Basis.mk
    (vReal_linInd_to_complex lam (fun i => (bR i).2) (by
      rw [jo]
      intro g hg i
      have hsub : ∑ r, g r • bR r = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact hg
      have hrepr := congrArg (fun x => bR.repr x i) hsub
      simp only [map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, bR.repr_self, Finsupp.single_apply,
        Finsupp.zero_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', z2,
        ↓reduceIte] at hrepr
      exact hrepr))
    (by
      intro v _
      rw [vReal_split lam v]
      have hmem_span : ∀ u : VrealSub lam,
          (u : V lam) ∈ Submodule.span ℂ (ju fun i => (bR i : V lam)) := by
        intro u
        have hu : u = ∑ i, bR.repr u i • bR i := (bR.sum_repr u).symm
        have hu' : (u : V lam) = ∑ i, ((bR.repr u i : ℝ) : ℂ) • (bR i : V lam) := by
          have h1 := congrArg Subtype.val hu
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          exact h1
        rw [hu']
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      exact Submodule.add_mem _ (hmem_span ⟨_, vReal_re_mem lam v⟩)
        (Submodule.smul_mem _ x5 (hmem_span ⟨_, vReal_im_mem lam v⟩)))

private lemma exists_real_unitary_basis {m : ℕ} (lam : Partition m)
    [MeasurableSpace (Unitary m)] [BorelSpace (Unitary m)]
    (μ : Measure (Unitary m)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    ∃ (e : Module.Basis (Fin (Module.finrank ℂ (V lam))) ℂ (V lam)),
      (∀ i, polyConj (e i).1 = (e i).1) ∧
      (∀ U : Unitary m,
        LinearMap.toMatrix e e (rho lam U.val) ∈ ql _ ℂ) ∧
      (∀ U : Unitary m,
        LinearMap.toMatrix e e (rho lam (U.val.map star)) =
          (LinearMap.toMatrix e e (rho lam U.val)).map (star : ℂ → ℂ)) := by
  have : CompactSpace (Unitary m) := compactSpace_unitary m
  have : SecondCountableTopology (Unitary m) := secondCountable_unitary m
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  let d := Module.finrank ℂ (V lam)
  let J : V lam → V lam := vConj lam
  have : FiniteDimensional ℝ (V lam) := FiniteDimensional.trans ℝ ℂ (V lam)
  have : FiniteDimensional ℝ (VrealSub lam) := inferInstance
  have : Module.Free ℝ (VrealSub lam) := Module.Free.of_divisionRing ℝ (VrealSub lam)
  let bR := Module.finBasis ℝ (VrealSub lam)
  let b0 : Module.Basis (Fin (Module.finrank ℝ (VrealSub lam))) ℂ (V lam) :=
    vReal_basis_to_complex lam bR
  have hdim_eq : Module.finrank ℝ (VrealSub lam) = d := by
    have h1 := Module.finrank_eq_card_basis b0
    simpa [d] using h1.symm
  -- Build the `U(m)`-invariant real inner product on `VrealSub lam` via `b0`!
  let B0 (u v : V lam) : ℂ := ∑ i, star (b0.repr u i) * b0.repr v i
  let B (u v : V lam) : ℂ := ∫ U, B0 (rho lam U.val u) (rho lam U.val v) ∂μ
  have hact_cont : ∀ (v : V lam) (i : Fin (Module.finrank ℝ (VrealSub lam))),
      Continuous (fun U : Unitary m => b0.repr (rho lam U.val v) i) := by
    intro v i
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (V lam)
    let projV : MatPoly m →ₗ[ℂ] V lam := (V lam).projectionOnto W' hcompl
    let φ : MatPoly m →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((b0.repr.toLinearMap).comp projV)
    obtain ⟨q, hq⟩ := matAct_eval_is_poly v.1 φ
    have heq : (fun U : Unitary m => b0.repr (rho lam U.val v) i) =
        (fun U : Unitary m => matEval U.val q) := by
      ext U
      rw [← hq U.val]
      have hp : projV (matAct U.val v.1) = rho lam U.val v :=
        Submodule.projectionOnto_apply_left hcompl (rho lam U.val v)
      simp [φ, hp]
    rw [heq]
    exact (poly_func_continuous q).comp continuous_subtype_val
  have hB0_cont : ∀ u v : V lam, Continuous (fun U : Unitary m => B0 (rho lam U.val u) (rho lam U.val v)) := by
    intro u v
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_star.comp (hact_cont u i)).mul (hact_cont v i)
  have hJ_repr : ∀ (v : V lam) (i : Fin (Module.finrank ℝ (VrealSub lam))),
      b0.repr (J v) i = star (b0.repr v i) := by
    intro v i
    have hv := (b0.sum_repr v).symm
    have hJv : J v = ∑ k, star (b0.repr v k) • b0 k := by
      conv_lhs => rw [hv]
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      have hL : (J (∑ k, b0.repr v k • b0 k)).1 = polyConj (∑ k, b0.repr v k • (b0 k).1) := by
        change polyConj (∑ k, b0.repr v k • b0 k : V lam).1 = _
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [hL, polyConj, map_sum]
      refine z4 rfl fun k _ => ?_
      rw [zf, map_mul, q4, ← polyConj]
      have hbk : polyConj (b0 k).1 = (b0 k).1 := by
        have : b0 k = (bR k : V lam) := by simp [b0, vReal_basis_to_complex]
        rw [this]; exact congrArg Subtype.val (bR k).2
      rw [hbk, ← zf]; rfl
    rw [hJv, map_sum]
    simp [Finsupp.single_apply]
  have hB_real : ∀ u v : VrealSub lam, (B u.1 v.1).im = 0 := by
    intro u v
    have hconj : star (B u.1 v.1) = B u.1 v.1 := by
      dsimp only [B]
      change jp (∫ U : Unitary m, B0 (rho lam U.val u.1) (rho lam U.val v.1) ∂μ) = _
      rw [← jp.integral_comp_comm]
      have hfun : (fun U : Unitary m => jp (B0 (rho lam U.val u.1) (rho lam U.val v.1))) =
          (fun U : Unitary m => B0 (rho lam (unitaryConjEquiv m U).val u.1)
            (rho lam (unitaryConjEquiv m U).val v.1)) := by
        ext U
        have hJu : rho lam (unitaryConjEquiv m U).val u.1 = J (rho lam U.val u.1) := by
          apply Subtype.ext
          change matAct (U.val.map star) u.1.1 = polyConj (matAct U.val u.1.1)
          rw [polyConj_matAct]
          have hu_fix : polyConj u.1.1 = u.1.1 := congrArg Subtype.val u.2
          rw [hu_fix]
        have hJv : rho lam (unitaryConjEquiv m U).val v.1 = J (rho lam U.val v.1) := by
          apply Subtype.ext
          change matAct (U.val.map star) v.1.1 = polyConj (matAct U.val v.1.1)
          rw [polyConj_matAct]
          have hv_fix : polyConj v.1.1 = v.1.1 := congrArg Subtype.val v.2
          rw [hv_fix]
        rw [hJu, hJv]
        simp only [B0, hJ_repr, Complex.conjCLE_apply, map_sum, map_mul, xf,
          starRingEnd_self_apply]
      rw [hfun]
      have hm : Measurable (unitaryConjEquiv m) := (continuous_unitaryConjEquiv m).measurable
      have hint := integral_map (μ := μ) hm.aemeasurable
        (hB0_cont u.1 v.1).aestronglyMeasurable
      rw [unitary_haar_map_conj μ] at hint
      exact hint.symm
    have him := congrArg Complex.im hconj
    simp only [xf, Complex.conj_im] at him
    linarith
  have hB_inv : ∀ (g : Unitary m) (u v : V lam),
      B (rho lam g.val u) (rho lam g.val v) = B u v := by
    intro g u v
    dsimp only [B]
    have hfun : (fun U : Unitary m => B0 (rho lam U.val (rho lam g.val u))
        (rho lam U.val (rho lam g.val v))) =
        (fun U : Unitary m => B0 (rho lam (U * g).val u) (rho lam (U * g).val v)) := by
      ext U
      have hu : rho lam U.val (rho lam g.val u) = rho lam (U * g).val u := by
        apply Subtype.ext; exact (matAct_mul U.val g.val u.1).symm
      have hv : rho lam U.val (rho lam g.val v) = rho lam (U * g).val v := by
        apply Subtype.ext; exact (matAct_mul U.val g.val v.1).symm
      rw [hu, hv]
    rw [hfun]
    exact compact_haar_integral_mul_right μ
      (fun U => B0 (rho lam U.val u) (rho lam U.val v)) (hB0_cont u v) g
  have hB_pos : ∀ u : V lam, u ≠ 0 → 0 < (B u u).re := by
    intro u hu
    dsimp only [B]
    have hre : (∫ U, B0 (rho lam U.val u) (rho lam U.val u) ∂μ).re =
        ∫ U, (B0 (rho lam U.val u) (rho lam U.val u)).re ∂μ :=
      (jl.integral_comp_comm (continuous_integrable (hB0_cont u u))).symm
    rw [hre]
    have hpoint : ∀ U : Unitary m, 0 < (B0 (rho lam U.val u) (rho lam U.val u)).re := by
      intro U
      have hne : rho lam U.val u ≠ 0 := by
        intro h0
        apply hu
        have h1 : rho lam U⁻¹.val (rho lam U.val u) = u := by
          apply Subtype.ext
          change matAct U⁻¹.val (matAct U.val u.1) = u.1
          rw [← matAct_mul]
          have hmul : U⁻¹.val * U.val = 1 := by simp
          rw [hmul, matAct_one]
        rw [h0, map_zero] at h1
        exact h1.symm
      have hrepr : b0.repr (rho lam U.val u) ≠ 0 :=
        fun h0 => hne (b0.repr.injective (by simp [h0]))
      obtain ⟨i, hi⟩ : ∃ i, b0.repr (rho lam U.val u) i ≠ 0 := by
        by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
      have hsum : (B0 (rho lam U.val u) (rho lam U.val u)).re =
          ∑ j, ‖b0.repr (rho lam U.val u) j‖ ^ 2 := by
        simp only [B0, jw]
        refine z4 rfl fun j _ => ?_
        rw [xf, k2, ← qs, qh]
      rw [hsum]
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
        (q9 (fun j _ => sq_nonneg ‖b0.repr (rho lam U.val u) j‖) (z2 i))
    have hcont_re : Continuous (fun U : Unitary m => (B0 (rho lam U.val u) (rho lam U.val u)).re) :=
      qe.comp (hB0_cont u u)
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_re.continuousOn
    have hint_le : ∫ _ : Unitary m, (B0 (rho lam U0.val u) (rho lam U0.val u)).re ∂μ ≤
        ∫ U, (B0 (rho lam U.val u) (rho lam U.val u)).re ∂μ :=
      integral_mono (integrable_const _) (continuous_integrable hcont_re)
        (fun U => hU0 (Set.mem_univ U))
    have hint_c : ∫ _ : Unitary m, (B0 (rho lam U0.val u) (rho lam U0.val u)).re ∂μ =
        (B0 (rho lam U0.val u) (rho lam U0.val u)).re := by simp
    linarith [hpoint U0]
  have hBR_add_left : ∀ u₁ u₂ v : VrealSub lam, (B (u₁ + u₂).1 v.1).re = (B u₁.1 v.1).re + (B u₂.1 v.1).re := by
    intro u₁ u₂ v
    have hadd : B (u₁ + u₂).1 v.1 = B u₁.1 v.1 + B u₂.1 v.1 := by
      dsimp only [B]
      have hfun : (fun U : Unitary m => B0 (rho lam U.val (u₁.1 + u₂.1)) (rho lam U.val v.1)) =
          (fun U : Unitary m => B0 (rho lam U.val u₁.1) (rho lam U.val v.1) +
            B0 (rho lam U.val u₂.1) (rho lam U.val v.1)) := by
        ext U
        simp only [B0, map_add, Finsupp.add_apply, star_add, add_mul, x4]
      exact (congrArg (fun f => ∫ U, f U ∂μ) hfun).trans
        (integral_add (continuous_integrable (hB0_cont u₁.1 v.1))
          (continuous_integrable (hB0_cont u₂.1 v.1)))
    rw [hadd, Complex.add_re]
  have hBR_smul_left : ∀ (r : ℝ) (u v : VrealSub lam), (B (r • u).1 v.1).re = r * (B u.1 v.1).re := by
    intro r u v
    have hsm : B (r • u).1 v.1 = (r : ℂ) * B u.1 v.1 := by
      dsimp only [B]
      have hfun : (fun U : Unitary m => B0 (rho lam U.val ((r : ℂ) • u.1)) (rho lam U.val v.1)) =
          (fun U : Unitary m => (r : ℂ) • B0 (rho lam U.val u.1) (rho lam U.val v.1)) := by
        ext U
        simp only [B0, map_smul, Finsupp.smul_apply, smul_eq_mul, xf,
          map_mul, jc, xo]
        refine z4 rfl fun i _ => by ring
      exact (congrArg (fun f => ∫ U, f U ∂μ) hfun).trans (by rw [integral_smul, smul_eq_mul])
    rw [hsm, Complex.mul_re, qh, Complex.ofReal_im, zero_mul, sub_zero]
  have hBR_symm : ∀ u v : VrealSub lam, (B u.1 v.1).re = (B v.1 u.1).re := by
    intro u v
    have hconj : B v.1 u.1 = star (B u.1 v.1) := by
      dsimp only [B]
      change _ = jp (∫ U : Unitary m, B0 (rho lam U.val u.1) (rho lam U.val v.1) ∂μ)
      rw [← jp.integral_comp_comm]
      congr 1; ext U
      simp only [B0, Complex.conjCLE_apply, map_sum, map_mul, xf,
        starRingEnd_self_apply]
      refine z4 rfl fun i _ => mul_comm _ _
    rw [hconj, xf, Complex.conj_re]
  let _ : Inner ℝ (VrealSub lam) := ⟨fun u v => (B u.1 v.1).re⟩
  let core : InnerProductSpace.Core ℝ (VrealSub lam) :=
    { inner := fun u v => (B u.1 v.1).re
      conj_inner_symm := fun u v => by simpa using hBR_symm v u
      re_inner_nonneg := fun u => by
        by_cases hu : u = 0
        · subst hu
          have h0 : B 0 0 = 0 := by
            dsimp only [B, B0]; simp
          simp [h0]
        · exact (hB_pos u.1 (fun h => hu (Subtype.ext h))).le
      add_left := hBR_add_left
      smul_left := fun u v r => hBR_smul_left r u v
      definite := fun u hu => by
        by_contra hne
        have hpos := hB_pos u.1 (fun h => hne (Subtype.ext h))
        linarith }
  let _ : NormedAddCommGroup (VrealSub lam) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (VrealSub lam) := InnerProductSpace.ofCore core.toCore
  let eR : OrthonormalBasis (Fin (Module.finrank ℝ (VrealSub lam))) ℝ (VrealSub lam) :=
    stdOrthonormalBasis ℝ (VrealSub lam)
  let eC0 : Module.Basis (Fin (Module.finrank ℝ (VrealSub lam))) ℂ (V lam) :=
    vReal_basis_to_complex lam eR.toBasis
  let e : Module.Basis (Fin d) ℂ (V lam) := eC0.reindex (finCongr hdim_eq)
  have he_fix : ∀ i : Fin d, polyConj (e i).1 = (e i).1 := by
    intro i
    have hval : e i = (eR ((finCongr hdim_eq).symm i) : V lam) := by
      simp [e, eC0, vReal_basis_to_complex]
    rw [hval]
    exact congrArg Subtype.val (eR ((finCongr hdim_eq).symm i)).2
  have he_ortho : ∀ i j : Fin d, B (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    let i' := (finCongr hdim_eq).symm i
    let j' := (finCongr hdim_eq).symm j
    have hi : e i = (eR i' : V lam) := by simp [e, eC0, vReal_basis_to_complex, i']
    have hj : e j = (eR j' : V lam) := by simp [e, eC0, vReal_basis_to_complex, j']
    rw [hi, hj]
    have him := hB_real (eR i') (eR j')
    have hre : (B (eR i').1 (eR j').1).re = if i = j then 1 else 0 := by
      change inner ℝ (eR i') (eR j') = if i = j then 1 else 0
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, real_inner_self_eq_norm_sq, eR.orthonormal.1 i', one_pow]
      · have hij' : i' ≠ j' := fun h => hij ((finCongr hdim_eq).symm.injective h)
        rw [if_neg hij, eR.orthonormal.2 hij']
    apply k0
    · rw [hre]; split_ifs <;> simp
    · rw [him]; split_ifs <;> simp
  have hB_add_r : ∀ u v₁ v₂ : V lam, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    intro u v₁ v₂; dsimp only [B]
    have hfun : (fun U : Unitary m => B0 (rho lam U.val u) (rho lam U.val (v₁ + v₂))) =
        (fun U : Unitary m => B0 (rho lam U.val u) (rho lam U.val v₁) + B0 (rho lam U.val u) (rho lam U.val v₂)) := by
      ext U; simp only [B0, map_add, Finsupp.add_apply, mul_add, x4]
    exact (congrArg (fun f => ∫ U, f U ∂μ) hfun).trans
      (integral_add (continuous_integrable (hB0_cont u v₁))
        (continuous_integrable (hB0_cont u v₂)))
  have hB_smul_r : ∀ (u v : V lam) (c : ℂ), B u (c • v) = c * B u v := by
    intro u v c; dsimp only [B]
    have hfun : (fun U : Unitary m => B0 (rho lam U.val u) (rho lam U.val (c • v))) =
        (fun U : Unitary m => c • B0 (rho lam U.val u) (rho lam U.val v)) := by
      ext U
      simp only [B0, map_smul, Finsupp.smul_apply, smul_eq_mul, xo]
      refine z4 rfl fun k _ => by ring
    exact (congrArg (fun f => ∫ U, f U ∂μ) hfun).trans (by rw [integral_smul, smul_eq_mul])
  have hB_add_l : ∀ u₁ u₂ v : V lam, B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    intro u₁ u₂ v; dsimp only [B]
    have hfun : (fun U : Unitary m => B0 (rho lam U.val (u₁ + u₂)) (rho lam U.val v)) =
        (fun U : Unitary m => B0 (rho lam U.val u₁) (rho lam U.val v) + B0 (rho lam U.val u₂) (rho lam U.val v)) := by
      ext U; simp only [B0, map_add, Finsupp.add_apply, star_add, add_mul, x4]
    exact (congrArg (fun f => ∫ U, f U ∂μ) hfun).trans
      (integral_add (continuous_integrable (hB0_cont u₁ v))
        (continuous_integrable (hB0_cont u₂ v)))
  have hB_smul_l : ∀ (u v : V lam) (c : ℂ), B (c • u) v = star c * B u v := by
    intro u v c; dsimp only [B]
    have hfun : (fun U : Unitary m => B0 (rho lam U.val (c • u)) (rho lam U.val v)) =
        (fun U : Unitary m => star c • B0 (rho lam U.val u) (rho lam U.val v)) := by
      ext U
      simp only [B0, map_smul, Finsupp.smul_apply, smul_eq_mul, star_mul', xo]
      refine z4 rfl fun k _ => by ring
    exact (congrArg (fun f => ∫ U, f U ∂μ) hfun).trans (by rw [integral_smul, smul_eq_mul])
  have hB_sum_r : ∀ (u : V lam) (s : Finset (Fin d)) (f : Fin d → V lam),
      B u (∑ k ∈ s, f k) = ∑ k ∈ s, B u (f k) := by
    intro u s f
    induction s using qo with
    | empty =>
      have h0 : B u 0 = 0 := by simpa using hB_smul_r u 0 0
      simpa using h0
    | insert a s ha ih => rw [xi ha, hB_add_r, ih, xi ha]
  have hB_sum_l : ∀ (v : V lam) (s : Finset (Fin d)) (f : Fin d → V lam),
      B (∑ k ∈ s, f k) v = ∑ k ∈ s, B (f k) v := by
    intro v s f
    induction s using qo with
    | empty =>
      have h0 : B 0 v = 0 := by simpa using hB_smul_l 0 v 0
      simpa using h0
    | insert a s ha ih => rw [xi ha, hB_add_l, ih, xi ha]
  have hB_coords : ∀ u v : V lam, B u v = ∑ k : Fin d, star (e.repr u k) * e.repr v k := by
    intro u v
    conv_lhs => rw [← e.sum_repr u, ← e.sum_repr v]
    rw [hB_sum_l]
    refine z4 rfl fun k _ => ?_
    rw [hB_sum_r, zd k]
    · rw [hB_smul_l, hB_smul_r, he_ortho k k, if_pos rfl, mul_one, mul_comm]
    · intro l _ hlk
      rw [hB_smul_l, hB_smul_r, he_ortho k l, if_neg hlk.symm, mul_zero, mul_zero]
    · intro hk; exact absurd (z2 k) hk
  refine ⟨e, he_fix, ?_, ?_⟩
  · intro U
    rw [jr, x1]
    ext i j
    have hM := hB_inv U (e i) (e j)
    rw [he_ortho i j, hB_coords] at hM
    simp only [z5, xp, LinearMap.toMatrix_apply,
      xy]
    exact hM
  · intro U
    ext i j
    simp only [xq, LinearMap.toMatrix_apply]
    have hJe_repr : ∀ v : V lam, ∀ k : Fin d, e.repr (J v) k = star (e.repr v k) := by
      intro v k
      have hJv : J v = ∑ r : Fin d, star (e.repr v r) • e r := by
        conv_lhs => rw [← e.sum_repr v]
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        have hL : (J (∑ r : Fin d, e.repr v r • e r)).1 =
            polyConj (∑ r : Fin d, e.repr v r • (e r).1) := by
          change polyConj (∑ r : Fin d, e.repr v r • e r : V lam).1 = _
          rw [AddSubmonoidClass.coe_finsetSum]; rfl
        rw [hL, polyConj, map_sum]
        refine z4 rfl fun r _ => ?_
        rw [zf, map_mul, q4, ← polyConj, he_fix r,
          ← zf]
        rfl
      rw [hJv, map_sum]
      simp [Finsupp.single_apply]
    have hJrho : rho lam (U.val.map star) (e j) = J (rho lam U.val (e j)) := by
      apply Subtype.ext
      change matAct (U.val.map star) (e j).1 = polyConj (matAct U.val (e j).1)
      rw [polyConj_matAct, he_fix j]
    rw [hJrho, hJe_repr]

/-! #### Identity A: Integral of `tr(rho mu (U * conj U))` over `Unitary n` equals `1` -/

private lemma integral_trace_rho_unitary_mul_conj {n : ℕ} (mu : Partition n)
    [MeasurableSpace (Unitary n)] [BorelSpace (Unitary n)]
    (μ : Measure (Unitary n)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    ∫ U : Unitary n, LinearMap.trace ℂ (V mu) (rho mu (U.val * U.val.map (star : ℂ → ℂ))) ∂μ =
      (1 : ℂ) := by
  have : CompactSpace (Unitary n) := compactSpace_unitary n
  have : SecondCountableTopology (Unitary n) := secondCountable_unitary n
  have : FiniteDimensional ℂ (V mu) := finiteDimensional_V mu
  obtain ⟨e, _, he_unit, he_conj⟩ := exists_real_unitary_basis mu μ
  let d := Module.finrank ℂ (V mu)
  have hd_pos : 0 < d := by
    have hne : (hwPoly mu : MatPoly n) ≠ 0 := by
      intro h0
      have h1 := congrArg (matEval (1 : Matrix (Fin n) (Fin n) ℂ)) h0
      rw [matEval_hwPoly_one, map_zero] at h1
      exact one_ne_zero h1
    have hv0 : (⟨hwPoly mu, hwPoly_mem_V mu⟩ : V mu) ≠ 0 := fun h => hne (congrArg Subtype.val h)
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨hwPoly mu, hwPoly_mem_V mu⟩, 0, hv0⟩⟩
  let M (U : Unitary n) : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix e e (rho mu U.val)
  have hM_cont : ∀ i j : Fin d, Continuous (fun U : Unitary n => M U i j) := by
    intro i j
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (V mu)
    let projV : MatPoly n →ₗ[ℂ] V mu := (V mu).projectionOnto W' hcompl
    let φ : MatPoly n →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((e.repr.toLinearMap).comp projV)
    obtain ⟨q, hq⟩ := matAct_eval_is_poly (e j).1 φ
    have heq : (fun U : Unitary n => M U i j) = (fun U : Unitary n => matEval U.val q) := by
      ext U
      rw [← hq U.val]
      have hp : projV (matAct U.val (e j).1) = rho mu U.val (e j) :=
        Submodule.projectionOnto_apply_left hcompl (rho mu U.val (e j))
      simp [M, LinearMap.toMatrix_apply, φ, hp]
    rw [heq]
    exact (poly_func_continuous q).comp continuous_subtype_val
  have hM_mul : ∀ U₁ U₂ : Unitary n, M (U₁ * U₂) = M U₁ * M U₂ := by
    intro U₁ U₂
    dsimp only [M]
    change LinearMap.toMatrix e e (rho mu (U₁.val * U₂.val)) = _
    rw [rho_mul, LinearMap.toMatrix_comp e e e]
  have hSchur : ∀ (j l i k : Fin d),
      ∫ U : Unitary n, M U i j * star (M U k l) ∂μ =
        if i = k ∧ j = l then (1 : ℂ) / (d : ℂ) else 0 := by
    intro j l i k
    let X : Matrix (Fin d) (Fin d) ℂ := zn fun a b => if a = j ∧ b = l then 1 else 0
    let A : Matrix (Fin d) (Fin d) ℂ := zn fun a b =>
      ∫ U : Unitary n, (M U * X * (M U)ᴴ) a b ∂μ
    have hMXM_cont : ∀ a b : Fin d,
        Continuous (fun U : Unitary n => (M U * X * (M U)ᴴ) a b) := by
      intro a b
      have hval : (fun U : Unitary n => (M U * X * (M U)ᴴ) a b) =
          (fun U : Unitary n => M U a j * star (M U b l)) := by
        ext U
        simp only [z5, xp, X, z6]
        rw [zd l]
        · rw [zd j]
          · simp
          · intro r _ hrj; simp [hrj]
          · intro hj; exact absurd (z2 j) hj
        · intro r _ hrl
          have h0 : ∑ x : Fin d, M U a x * (if x = j ∧ r = l then (1 : ℂ) else 0) = 0 :=
            zh fun x _ => by simp [hrl]
          rw [h0, zero_mul]
        · intro hl; exact absurd (z2 l) hl
      rw [hval]
      exact (hM_cont a j).mul (continuous_star.comp (hM_cont b l))
    have hA_comm : ∀ g : Unitary n, M g * A = A * M g := by
      intro g
      have hcomm_inv : M g * A * (M g)ᴴ = A := by
        ext a b
        have hLHS : (M g * A * (M g)ᴴ) a b =
            ∫ U : Unitary n, (M g * (M U * X * (M U)ᴴ) * (M g)ᴴ) a b ∂μ := by
          change ∑ r : Fin d,
              (∑ x : Fin d, M g a x * ∫ U, (M U * X * (M U)ᴴ) x r ∂μ) * (M g)ᴴ r b =
            ∫ U : Unitary n,
              ∑ r : Fin d, (∑ x : Fin d, M g a x * (M U * X * (M U)ᴴ) x r) * (M g)ᴴ r b ∂μ
          have h1 : ∀ r : Fin d,
              (∑ x : Fin d, M g a x * ∫ U, (M U * X * (M U)ᴴ) x r ∂μ) * (M g)ᴴ r b =
              ∫ U, (∑ x : Fin d, M g a x * (M U * X * (M U)ᴴ) x r) * (M g)ᴴ r b ∂μ := by
            intro r
            have hsum_int : ∑ x : Fin d, M g a x * ∫ U, (M U * X * (M U)ᴴ) x r ∂μ =
                ∫ U, ∑ x : Fin d, M g a x * (M U * X * (M U)ᴴ) x r ∂μ := by
              rw [integral_finsetSum _ fun x _ =>
                (continuous_integrable (hMXM_cont x r)).const_mul (M g a x)]
              refine z4 rfl fun x _ => (integral_const_mul _ _).symm
            rw [hsum_int, ← integral_mul_const]
          have hsum_r : ∑ r : Fin d,
              (∑ x : Fin d, M g a x * ∫ U, (M U * X * (M U)ᴴ) x r ∂μ) * (M g)ᴴ r b =
              ∑ r : Fin d, ∫ U, (∑ x : Fin d, M g a x * (M U * X * (M U)ᴴ) x r) * (M g)ᴴ r b ∂μ :=
            z4 rfl fun r _ => h1 r
          rw [hsum_r, ← integral_finsetSum]
          intro r _
          exact continuous_integrable ((continuous_finsetSum _ fun x _ =>
            continuous_const.mul (hMXM_cont x r)).mul continuous_const)
        rw [hLHS]
        have hfun : (fun U : Unitary n => (M g * (M U * X * (M U)ᴴ) * (M g)ᴴ) a b) =
            (fun U : Unitary n => (M (g * U) * X * (M (g * U))ᴴ) a b) := by
          ext U
          have hmat : M g * (M U * X * (M U)ᴴ) * (M g)ᴴ = M (g * U) * X * (M (g * U))ᴴ := by
            rw [hM_mul g U, Matrix.conjTranspose_mul]
            simp only [zr]
          exact congrArg (fun N => N a b) hmat
        rw [hfun]
        exact integral_mul_left_eq_self (fun U => (M U * X * (M U)ᴴ) a b) g
      calc M g * A = (M g * A) * ((M g)ᴴ * M g) := by
            have hg' : (M g)ᴴ * M g = 1 := by
              simpa [x1] using (jr).mp (he_unit g)
            rw [hg', mul_one]
        _ = (M g * A * (M g)ᴴ) * M g := by simp only [zr]
        _ = A * M g := by rw [hcomm_inv]
    let T : V mu →ₗ[ℂ] V mu := Matrix.toLin e e A
    have hT_comm : ∀ g : Unitary n, T.comp (rho mu g.val) = (rho mu g.val).comp T := by
      intro g
      apply (LinearMap.toMatrix e e).injective
      rw [LinearMap.toMatrix_comp e e e, LinearMap.toMatrix_comp e e e]
      simp only [T, LinearMap.toMatrix_toLin]
      exact (hA_comm g).symm
    obtain ⟨c, hc⟩ := rho_irreducible mu T hT_comm
    have hA_eq : A = c • 1 := by
      have h1 := congrArg (LinearMap.toMatrix e e) hc
      simp only [T, LinearMap.toMatrix_toLin, map_smul, LinearMap.toMatrix_id] at h1
      exact h1
    have htr : A.trace = X.trace := by
      dsimp only [qc, jf, A, z6]
      rw [← integral_finsetSum (f := fun a U => (M U * X * (M U)ᴴ) a a) _ fun a _ =>
        continuous_integrable (hMXM_cont a a)]
      have hfun : (fun U : Unitary n => ∑ a : Fin d, (M U * X * (M U)ᴴ) a a) =
          fun _ => X.trace := by
        ext U
        change (M U * X * (M U)ᴴ).trace = X.trace
        rw [Matrix.trace_mul_cycle]
        have hU' : (M U)ᴴ * M U = 1 := by
          simpa [x1] using (jr).mp (he_unit U)
        rw [hU', one_mul]
      rw [hfun]
      simp [qc, jf]
    have hc_val : c = (if j = l then (1 : ℂ) else 0) / (d : ℂ) := by
      have htrA : A.trace = c * (d : ℂ) := by
        rw [hA_eq, Matrix.trace_smul, Matrix.trace_one, jk, smul_eq_mul, mul_comm]
      have htrX : X.trace = if j = l then (1 : ℂ) else 0 := by
        dsimp only [qc, jf, X, z6]
        rw [zd j]
        · by_cases hjl : j = l <;> simp [hjl]
        · intro a _ haj; simp [haj]
        · intro hj; exact absurd (z2 j) hj
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [htrA, htrX] at htr
      exact eq_div_of_mul_eq hd_ne htr
    have hA_ik : A i k = ∫ U : Unitary n, M U i j * star (M U k l) ∂μ := by
      dsimp only [A, z6]
      congr 1; ext U
      simp only [z5, xp, X, z6]
      rw [zd l]
      · rw [zd j]
        · simp
        · intro r _ hrj; simp [hrj]
        · intro hj; exact absurd (z2 j) hj
      · intro r _ hrl
        have h0 : ∑ x : Fin d, M U i x * (if x = j ∧ r = l then (1 : ℂ) else 0) = 0 :=
          zh fun x _ => by simp [hrl]
        rw [h0, zero_mul]
      · intro hl; exact absurd (z2 l) hl
    rw [← hA_ik, hA_eq, Matrix.smul_apply, xy, smul_eq_mul, hc_val]
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
  have htr_eq : ∀ U : Unitary n,
      LinearMap.trace ℂ (V mu) (rho mu (U.val * U.val.map (star : ℂ → ℂ))) =
        ∑ i : Fin d, ∑ j : Fin d, M U i j * star (M U j i) := by
    intro U
    rw [LinearMap.trace_eq_matrix_trace ℂ e]
    rw [rho_mul, LinearMap.toMatrix_comp e e e, he_conj U]
    change (M U * (M U).map star).trace = _
    simp only [qc, jf, z5, xq]
  simp_rw [htr_eq]
  rw [integral_finsetSum (f := fun i U => ∑ j : Fin d, M U i j * star (M U j i)) _ fun i _ =>
    continuous_integrable (continuous_finsetSum _ fun j _ =>
      (hM_cont i j).mul (continuous_star.comp (hM_cont j i)))]
  have hsum : ∑ i : Fin d, ∫ U : Unitary n, ∑ j : Fin d, M U i j * star (M U j i) ∂μ =
      ∑ i : Fin d, (1 : ℂ) / (d : ℂ) := by
    refine z4 rfl fun i _ => ?_
    rw [integral_finsetSum (f := fun j U => M U i j * star (M U j i)) _ fun j _ =>
      continuous_integrable ((hM_cont i j).mul (continuous_star.comp (hM_cont j i)))]
    simp_rw [hSchur]
    rw [zd i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (z2 i) hi
  rw [hsum, Finset.sum_const, Finset.card_univ, jk, nsmul_eq_mul]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [mul_one_div_cancel hd_ne]

/-! #### Identity B: Integral of `tr(rho lam O)` over `Orthogonal m` and `O^-(m)` -/

private lemma integral_trace_rho_orthogonal {m : ℕ} (lam : Partition m)
    [MeasurableSpace (Orthogonal m)] [BorelSpace (Orthogonal m)]
    (ν : Measure (Orthogonal m)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    ∫ O : Orthogonal m,
        LinearMap.trace ℂ (V lam) (rho lam (O.val.map (zj : ℝ → ℂ))) ∂ν =
      if ∀ i : Fin m, Even (lam.1 i) then (1 : ℂ) else 0 := by
  have : CompactSpace (Orthogonal m) := compactSpace_orthogonal m
  have : SecondCountableTopology (Orthogonal m) := secondCountable_orthogonal m
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  let e := Module.finBasis ℂ (V lam)
  let d := Module.finrank ℂ (V lam)
  let emb (O : Orthogonal m) : Matrix (Fin m) (Fin m) ℂ := O.val.map zj
  have hemb_mul : ∀ O₁ O₂ : Orthogonal m, emb (O₁ * O₂) = emb O₁ * emb O₂ := by
    intro O₁ O₂
    ext i j
    simp [emb, z5]
  let M (O : Orthogonal m) : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix e e (rho lam (emb O))
  have hM_cont : ∀ i j : Fin d, Continuous (fun O : Orthogonal m => M O i j) := by
    intro i j
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (V lam)
    let projV : MatPoly m →ₗ[ℂ] V lam := (V lam).projectionOnto W' hcompl
    let φ : MatPoly m →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((e.repr.toLinearMap).comp projV)
    obtain ⟨q, hq⟩ := matAct_eval_is_poly (e j).1 φ
    have heq : (fun O : Orthogonal m => M O i j) = (fun O : Orthogonal m => matEval (emb O) q) := by
      ext O
      rw [← hq (emb O)]
      have hp : projV (matAct (emb O) (e j).1) = rho lam (emb O) (e j) :=
        Submodule.projectionOnto_apply_left hcompl (rho lam (emb O) (e j))
      simp [M, LinearMap.toMatrix_apply, φ, hp]
    rw [heq]
    have hemb_cont : Continuous emb := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      have hval : Continuous (fun O : Orthogonal m => (O.val : Fin m → Fin m → ℝ)) :=
        continuous_subtype_val
      exact q3.comp
        (continuous_pi_iff.mp (continuous_pi_iff.mp hval a) b)
    exact (poly_func_continuous q).comp hemb_cont
  let Pmat : Matrix (Fin d) (Fin d) ℂ := zn fun i j => ∫ O : Orthogonal m, M O i j ∂ν
  let P : V lam →ₗ[ℂ] V lam := Matrix.toLin e e Pmat
  have hP_eval : ∀ (v : V lam) (X : Matrix (Fin m) (Fin m) ℂ),
      matEval X (P v).1 = ∫ O : Orthogonal m, matEval (X * emb O) v.1 ∂ν := by
    intro v X
    have hv : P v = ∑ i : Fin d, (∑ j : Fin d, Pmat i j * e.repr v j) • e i := by
      have h1 := (e.sum_repr (P v)).symm
      rw [h1]
      refine z4 rfl fun i _ => ?_
      congr 1
      have h2 := LinearMap.toMatrix_mulVec_repr e e P v
      have hi := congrFun h2 i
      simp only [P, LinearMap.toMatrix_toLin, Matrix.mulVec, dotProduct] at hi
      exact hi.symm
    rw [hv, AddSubmonoidClass.coe_finsetSum, map_sum]
    simp only [SetLike.val_smul]
    have hLHS : ∑ i : Fin d, matEval X ((∑ j : Fin d, Pmat i j * e.repr v j) • (e i).1) =
        ∫ O : Orthogonal m,
          ∑ i : Fin d, (∑ j : Fin d, M O i j * e.repr v j) * matEval X (e i).1 ∂ν := by
      rw [integral_finsetSum (f := fun i O => (∑ j : Fin d, M O i j * e.repr v j) * matEval X (e i).1)]
      · refine z4 rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        have hsum_j : ∑ j : Fin d, Pmat i j * e.repr v j =
            ∫ O : Orthogonal m, ∑ j : Fin d, M O i j * e.repr v j ∂ν := by
          rw [integral_finsetSum (f := fun j O => M O i j * e.repr v j)]
          · refine z4 rfl fun j _ => ?_
            dsimp only [Pmat, z6]
            exact (integral_mul_const _ _).symm
          · intro j _
            exact continuous_integrable ((hM_cont i j).mul continuous_const)
        rw [hsum_j, ← integral_mul_const]
      · intro i _
        exact continuous_integrable ((continuous_finsetSum _ fun j _ =>
          (hM_cont i j).mul continuous_const).mul continuous_const)
    rw [hLHS]
    congr 1; ext O
    have hrepr : rho lam (emb O) v =
        ∑ i : Fin d, (∑ j : Fin d, M O i j * e.repr v j) • e i := by
      conv_lhs => rw [← e.sum_repr (rho lam (emb O) v)]
      refine z4 rfl fun i _ => ?_
      congr 1
      have h2 := LinearMap.toMatrix_mulVec_repr e e (rho lam (emb O)) v
      simpa [M, Matrix.mulVec, dotProduct] using (congrFun h2 i).symm
    have hev := congrArg (fun w : V lam => matEval X w.1) hrepr
    rw [AddSubmonoidClass.coe_finsetSum, map_sum] at hev
    rw [← matEval_matAct]
    change _ = matEval X (rho lam (emb O) v).1
    rw [hev]
    refine z4 rfl fun i _ => ?_
    change _ = matEval X ((∑ j : Fin d, M O i j * e.repr v j) • (e i).1)
    rw [map_smul, smul_eq_mul]
  have hP_left : ∀ O : Orthogonal m, (rho lam (emb O)).comp P = P := by
    intro O
    apply (LinearMap.toMatrix e e).injective
    rw [LinearMap.toMatrix_comp e e e]
    simp only [P, LinearMap.toMatrix_toLin]
    ext i j
    simp only [z5, Pmat, z6]
    have h1 : ∑ k : Fin d, M O i k * ∫ g, M g k j ∂ν =
        ∫ g, ∑ k : Fin d, M O i k * M g k j ∂ν := by
      rw [integral_finsetSum (f := fun k g => M O i k * M g k j) _ fun k _ =>
        continuous_integrable (continuous_const.mul (hM_cont k j))]
      refine z4 rfl fun k _ => (integral_const_mul _ _).symm
    rw [h1]
    have hfun : (fun g : Orthogonal m => ∑ k : Fin d, M O i k * M g k j) =
        (fun g : Orthogonal m => M (O * g) i j) := by
      ext g
      have hmul : M (O * g) = M O * M g := by
        dsimp only [M]; rw [hemb_mul, rho_mul, LinearMap.toMatrix_comp e e e]
      rw [hmul, z5]
    rw [hfun]
    exact integral_mul_left_eq_self (fun g => M g i j) O
  have hP_idem : P.comp P = P := by
    apply (LinearMap.toMatrix e e).injective
    rw [LinearMap.toMatrix_comp e e e]
    simp only [P, LinearMap.toMatrix_toLin]
    ext i j
    simp only [z5, Pmat, z6]
    have h1 : ∑ k : Fin d, (∫ g, M g i k ∂ν) * Pmat k j =
        ∫ g, (M g * Pmat) i j ∂ν := by
      have h1' : ∑ k : Fin d, (∫ g, M g i k ∂ν) * Pmat k j =
          ∫ g, ∑ k : Fin d, M g i k * Pmat k j ∂ν := by
        rw [integral_finsetSum (f := fun k g => M g i k * Pmat k j) _ fun k _ =>
          continuous_integrable ((hM_cont i k).mul continuous_const)]
        refine z4 rfl fun k _ => (integral_mul_const _ _).symm
      exact h1'
    have h2 : ∀ g : Orthogonal m, M g * Pmat = Pmat := by
      intro g
      have := congrArg (LinearMap.toMatrix e e) (hP_left g)
      rw [LinearMap.toMatrix_comp e e e] at this
      simpa [P, M, LinearMap.toMatrix_toLin] using this
    change ∑ k : Fin d, (∫ g, M g i k ∂ν) * Pmat k j = Pmat i j
    rw [h1]
    simp_rw [h2]
    simp
  have htr_P : ∫ O : Orthogonal m,
      LinearMap.trace ℂ (V lam) (rho lam (emb O)) ∂ν = LinearMap.trace ℂ (V lam) P := by
    have htr_eq : ∀ O : Orthogonal m,
        LinearMap.trace ℂ (V lam) (rho lam (emb O)) = ∑ i : Fin d, M O i i := by
      intro O
      rw [LinearMap.trace_eq_matrix_trace ℂ e]
      rfl
    simp_rw [htr_eq]
    rw [integral_finsetSum (f := fun i O => M O i i) _ fun i _ => continuous_integrable (hM_cont i i)]
    rw [LinearMap.trace_eq_matrix_trace ℂ e]
    simp only [P, LinearMap.toMatrix_toLin, qc, jf, Pmat, z6]
    rfl
  have htr_idem : LinearMap.trace ℂ (V lam) P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
    have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
      constructor
      · rw [Submodule.disjoint_def]
        rintro _ ⟨v, rfl⟩ hvker
        have h1 : P (P v) = P v := congrArg (fun L : V lam →ₗ[ℂ] V lam => L v) hP_idem
        rw [LinearMap.mem_ker.mp hvker] at h1
        exact h1.symm
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hsplit : v = P v + (v - P v) := by abel
        rw [hsplit]
        refine Submodule.add_mem_sup (LinearMap.mem_range_self P v) ?_
        rw [LinearMap.mem_ker, map_sub]
        have h1 : P (P v) = P v := congrArg (fun L : V lam →ₗ[ℂ] V lam => L v) hP_idem
        rw [h1, sub_self]
    have : Module.Free ℂ (LinearMap.range P) := Module.Free.of_divisionRing ℂ (LinearMap.range P)
    have : Module.Free ℂ (LinearMap.ker P) := Module.Free.of_divisionRing ℂ (LinearMap.ker P)
    let bR := Module.finBasis ℂ (LinearMap.range P)
    let bK := Module.finBasis ℂ (LinearMap.ker P)
    let bSum : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range P)) ⊕
        Fin (Module.finrank ℂ (LinearMap.ker P))) ℂ (V lam) :=
      Module.Basis.map (bR.prod bK)
        (Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl)
    rw [LinearMap.trace_eq_matrix_trace ℂ bSum]
    simp only [qc, qz, Fintype.sum_sum_type]
    have hR : ∑ i, LinearMap.toMatrix bSum bSum P (Sum.inl i) (Sum.inl i) =
        (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
      have hterm : ∀ i, LinearMap.toMatrix bSum bSum P (Sum.inl i) (Sum.inl i) = 1 := by
        intro i
        have hfix : P (bSum (Sum.inl i)) = bSum (Sum.inl i) := by
          obtain ⟨v, hv⟩ := (bR i).2
          have hb : bSum (Sum.inl i) = (bR i).1 := by
            simp only [bSum, Module.Basis.map_apply, Module.Basis.prod_apply,
              Submodule.prodEquivOfIsCompl]
            change (bR i).1 + 0 = (bR i).1
            exact add_zero _
          rw [hb, ← hv]
          exact congrArg (fun L : V lam →ₗ[ℂ] V lam => L v) hP_idem
        rw [LinearMap.toMatrix_apply, hfix, bSum.repr_self, Finsupp.single_eq_same]
      simp [hterm]
    have hK : ∑ j, LinearMap.toMatrix bSum bSum P (Sum.inr j) (Sum.inr j) = 0 := by
      refine zh fun j _ => ?_
      have hzero : P (bSum (Sum.inr j)) = 0 := by
        have hb : bSum (Sum.inr j) = (bK j).1 := by
          simp only [bSum, Module.Basis.map_apply, Module.Basis.prod_apply,
            Submodule.prodEquivOfIsCompl]
          change 0 + (bK j).1 = (bK j).1
          exact zero_add _
        rw [hb]
        exact (bK j).2
      rw [LinearMap.toMatrix_apply, hzero, map_zero, Finsupp.zero_apply]
    rw [hR, hK, add_zero]
  have hrange_inv : ∀ f ∈ LinearMap.range P, ∀ O : Orthogonal m, rho lam (emb O) f = f := by
    rintro _ ⟨v, rfl⟩ O
    exact congrArg (fun L : V lam →ₗ[ℂ] V lam => L v) (hP_left O)
  have hrange_inj : ∀ f ∈ LinearMap.range P, matEval (1 : Matrix (Fin m) (Fin m) ℂ) f.1 = 0 → f = 0 := by
    intro f hf h1
    apply Subtype.ext
    change f.1 = 0
    apply mvPoly_eq_zero_of_eval_real
    intro x
    let Xr : Matrix (Fin m) (Fin m) ℝ := zn fun i j => x (i, j)
    suffices hXr : ∀ Yr : Matrix (Fin m) (Fin m) ℝ, Yr.det ≠ 0 →
        matEval (Yr.map zj) f.1 = 0 by
      let detP : MatPoly m := (XMat m).det
      have hdetP_ne : detP ≠ 0 := by
        intro h0
        have hev : matEval (1 : Matrix (Fin m) (Fin m) ℂ) detP = 0 := by simp [h0]
        have h1det : matEval (1 : Matrix (Fin m) (Fin m) ℂ) detP = 1 := by
          dsimp only [detP]
          have hmap : (matEval (1 : Matrix (Fin m) (Fin m) ℂ)).toRingHom.mapMatrix (XMat m) = 1 := by
            ext a b; simp [RingHom.mapMatrix_apply, xq, XMat, matEval]
          change (matEval (1 : Matrix (Fin m) (Fin m) ℂ)).toRingHom (XMat m).det = 1
          rw [RingHom.map_det, hmap, ki]
        rw [h1det] at hev; exact one_ne_zero hev
      have hmul0 : f.1 * detP = 0 := by
        apply mvPoly_eq_zero_of_eval_real
        intro y
        let Yr : Matrix (Fin m) (Fin m) ℝ := zn fun i j => y (i, j)
        have hdet_ev : z9 (fun p => (y p : ℂ)) detP = (Yr.det : ℂ) := by
          change (matEval (Yr.map zj)).toRingHom (XMat m).det = xk Yr.det
          have hmap : (matEval (Yr.map zj)).toRingHom.mapMatrix (XMat m) =
              xk.mapMatrix Yr := by
            ext a b; simp [RingHom.mapMatrix_apply, xq, XMat, matEval]
          rw [RingHom.map_det, hmap, ← RingHom.map_det]
        rw [map_mul, hdet_ev]
        by_cases hdet0 : Yr.det = 0
        · simp [hdet0]
        · have hf0 := hXr Yr hdet0
          change matEval (Yr.map zj) f.1 * (Yr.det : ℂ) = 0
          rw [hf0, zero_mul]
      have hf0 := (mul_eq_zero.mp hmul0).resolve_right hdetP_ne
      simp [hf0]
    intro Yr hYr
    obtain ⟨L, dr, O, hL, _, hYeq⟩ := exists_real_lq_decomp Yr hYr
    let Lc : Matrix (Fin m) (Fin m) ℂ := L.map zj
    let dc : Fin m → ℂ := fun i => (dr i : ℂ)
    have hYc : Yr.map zj = Lc * z1 dc * emb O := by
      rw [hYeq]
      have hmap_mul : ∀ A B : Matrix (Fin m) (Fin m) ℝ,
          (A * B).map zj = A.map zj * B.map zj := by
        intro A B; ext a b; simp [z5]
      rw [hmap_mul, hmap_mul]
      congr 2
      ext a b; by_cases hab : a = b <;> simp [hab, z1, dc]
    have hLc : IsUnitLowerTri Lc :=
      ⟨fun i => by simp [Lc, hL.1 i], fun i j hij => by simp [Lc, hL.2 i j hij]⟩
    rw [hYc]
    have hO_inv : matEval (Lc * z1 dc * emb O) f.1 =
        matEval (Lc * z1 dc) f.1 := by
      rw [← matEval_matAct]
      have hfix := congrArg Subtype.val (hrange_inv f hf O)
      exact congrArg (matEval (Lc * z1 dc)) hfix
    rw [hO_inv, V_left_unitLower_inv lam f.2 Lc _ hLc]
    have hD := V_left_diagonal_weight lam f.2 dc 1
    simp only [mul_one, h1, mul_zero] at hD
    exact hD
  have hfinrank_le : Module.finrank ℂ (LinearMap.range P) ≤ 1 := by
    let ev1 : LinearMap.range P →ₗ[ℂ] ℂ :=
      { toFun := fun f => matEval (1 : Matrix (Fin m) (Fin m) ℂ) f.1.1
        map_add' := fun x y => map_add _ _ _
        map_smul' := fun c x => map_smul _ _ _ }
    have hev1_inj : qq ev1 := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      exact Subtype.ext (hrange_inj f.1 f.2 hf)
    calc Module.finrank ℂ (LinearMap.range P)
        ≤ Module.finrank ℂ ℂ := LinearMap.finrank_le_finrank_of_injective hev1_inj
      _ = 1 := Module.finrank_self ℂ
  rw [htr_P, htr_idem]
  by_cases hall : ∀ i : Fin m, Even (lam.1 i)
  · rw [if_pos hall]
    let F : V lam := P ⟨hwPoly lam, hwPoly_mem_V lam⟩
    have hF_eval1 : matEval (1 : Matrix (Fin m) (Fin m) ℂ) F.1 =
        ∫ O : Orthogonal m, (∏ k : Fin m, (leadingMinor k O.val) ^ colExp lam k : ℝ) ∂ν := by
      rw [hP_eval ⟨hwPoly lam, hwPoly_mem_V lam⟩ 1]
      simp only [one_mul, matEval_hwPoly]
      have hcast : ∀ O : Orthogonal m,
          (∏ k : Fin m, leadingMinor k (emb O) ^ colExp lam k) =
            ((∏ k : Fin m, leadingMinor k O.val ^ colExp lam k : ℝ) : ℂ) := by
        intro O
        rw [Complex.ofReal_prod]
        refine zm rfl fun k _ => ?_
        rw [qs]
        congr 1
        dsimp only [leadingMinor, emb]
        have hsub : (O.val.map zj).submatrix
            (Fin.castLE (ze k.isLt)) (Fin.castLE (ze k.isLt)) =
            xk.mapMatrix
              (O.val.submatrix (Fin.castLE (ze k.isLt))
                (Fin.castLE (ze k.isLt))) := rfl
        rw [hsub, ← RingHom.map_det xk]
        rfl
      simp_rw [hcast]
      exact integral_ofReal
    let gReal : Orthogonal m → ℝ := fun O => ∏ k : Fin m, leadingMinor k O.val ^ colExp lam k
    have hg_cont : Continuous gReal := by
      refine continuous_finsetProd _ fun k _ => ?_
      refine Continuous.pow ?_ _
      dsimp only [leadingMinor]
      refine Continuous.matrix_det ?_
      refine continuous_pi fun a => continuous_pi fun b => ?_
      have hval : Continuous (fun O : Orthogonal m => (O.val : Fin m → Fin m → ℝ)) :=
        continuous_subtype_val
      exact continuous_pi_iff.mp (continuous_pi_iff.mp hval _) _
    have hg_nonneg : ∀ O : Orthogonal m, 0 ≤ gReal O := by
      intro O
      refine Finset.prod_nonneg fun k _ => ?_
      have heven : Even (colExp lam k) := by
        dsimp only [colExp]
        split_ifs with h
        · exact (hall k).tsub (hall ⟨k.val + 1, h⟩)
        · exact hall k
      exact heven.pow_nonneg _
    have hg_one : gReal 1 = 1 := by
      dsimp only [gReal]
      refine xa fun k _ => ?_
      change leadingMinor k (1 : Matrix (Fin m) (Fin m) ℝ) ^ colExp lam k = 1
      rw [leadingMinor_one, one_pow]
    have hg_pos : 0 < ∫ O : Orthogonal m, gReal O ∂ν := by
      let U : Set (Orthogonal m) := {O | (1 / 2 : ℝ) < gReal O}
      have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
      have hU_ne : U.Nonempty := ⟨1, by change (1 / 2 : ℝ) < gReal 1; rw [hg_one]; norm_num⟩
      have hU_meas_pos : 0 < ν U := hU_open.measure_pos ν hU_ne
      have hbound : ∀ O : Orthogonal m, U.indicator (fun _ => (1 / 2 : ℝ)) O ≤ gReal O := by
        intro O
        by_cases hO : O ∈ U
        · rw [Set.indicator_of_mem hO]; exact le_of_lt hO
        · rw [Set.indicator_of_notMem hO]; exact hg_nonneg O
      have hint_ind : ∫ O : Orthogonal m, U.indicator (fun _ => (1 / 2 : ℝ)) O ∂ν =
          (ν U).toReal * (1 / 2 : ℝ) := by
        rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul,
          Measure.real_def]
      have hmono := integral_mono
        ((integrable_const (μ := ν) (1 / 2 : ℝ)).indicator hU_open.measurableSet)
        (continuous_integrable hg_cont) hbound
      rw [hint_ind] at hmono
      have htoReal_pos : 0 < (ν U).toReal :=
        ENNReal.toReal_pos hU_meas_pos.ne' (measure_ne_top ν U)
      linarith
    have hF_ne : F ≠ 0 := by
      intro h0
      have hev := hF_eval1
      rw [h0] at hev
      change matEval 1 (0 : MatPoly m) = _ at hev
      rw [map_zero] at hev
      have hre := congrArg Complex.re hev
      rw [ke, qh] at hre
      linarith
    have hfinrank_pos : 0 < Module.finrank ℂ (LinearMap.range P) :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨F, LinearMap.mem_range_self P _⟩, 0,
        fun h => hF_ne (congrArg Subtype.val h)⟩⟩
    have hfinrank_eq : Module.finrank ℂ (LinearMap.range P) = 1 := le_antisymm hfinrank_le hfinrank_pos
    rw [hfinrank_eq]; simp
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨i0, hi0_not_even⟩ := hall
    have hi0_odd : Odd (lam.1 i0) := q8.mp hi0_not_even
    let D0 : Orthogonal m :=
      ⟨z1 (fun j : Fin m => if j = i0 then (-1 : ℝ) else 1), by
        rw [xr]
        ext a b
        by_cases hab : a = b
        · subst hab
          by_cases ha : a = i0 <;> simp [z5, z1, ha]
        · simp [z5, z1, hab]⟩
    have hrange_bot : LinearMap.range P = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      apply hrange_inj f hf
      have hfix := congrArg (fun w : V lam => matEval (1 : Matrix (Fin m) (Fin m) ℂ) w.1)
        (hrange_inv f hf D0)
      change matEval (1 : Matrix (Fin m) (Fin m) ℂ) (matAct (emb D0) f.1) =
        matEval (1 : Matrix (Fin m) (Fin m) ℂ) f.1 at hfix
      rw [matEval_matAct, one_mul] at hfix
      have hD0_diag : emb D0 = z1 (fun j : Fin m => if j = i0 then (-1 : ℂ) else 1) := by
        ext a b
        by_cases hab : a = b
        · subst hab; by_cases ha : a = i0 <;> simp [emb, D0, z1, ha]
        · simp [emb, D0, z1, hab]
      rw [hD0_diag] at hfix
      have hleft := V_left_diagonal_weight lam f.2
        (fun j : Fin m => if j = i0 then (-1 : ℂ) else 1) 1
      rw [mul_one] at hleft
      rw [hleft] at hfix
      have hprod : (∏ j : Fin m, (if j = i0 then (-1 : ℂ) else 1) ^ lam.1 j) = -1 := by
        rw [xh i0]
        · simp [hi0_odd.neg_one_pow]
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (z2 i0) hi
      rw [hprod] at hfix
      linear_combination -hfix / 2
    rw [hrange_bot, finrank_bot, Nat.cast_zero]

private lemma trace_rho_shiftOne {m : ℕ} (hm : 0 < m) (lam : Partition m)
    (g : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.trace ℂ (V (partShiftOne lam)) (rho (partShiftOne lam) g) =
      g.det * LinearMap.trace ℂ (V lam) (rho lam g) := by
  let detP : MatPoly m := leadingMinorPoly ⟨m - 1, jv hm one_pos⟩
  have hdetP_ne : detP ≠ 0 := by
    intro h0
    have h1 := congrArg (matEval (1 : Matrix (Fin m) (Fin m) ℂ)) h0
    rw [matEval_leadingMinor_last hm, ki, map_zero] at h1
    exact one_ne_zero h1
  have hmatAct_detP : ∀ h : Matrix (Fin m) (Fin m) ℂ, matAct h detP = zg h.det * detP := by
    intro h
    apply matPoly_ext_eval
    intro X
    rw [matEval_matAct, map_mul, matEval_leadingMinor_last hm, matEval_leadingMinor_last hm,
      q6]
    dsimp only [matEval]
    rw [MvPolynomial.aeval_C, k8, RingHom.id_apply, mul_comm]
  have hmul_mem : ∀ f ∈ V lam, detP * f ∈ V (partShiftOne lam) := by
    intro f hf
    let e0 : Partition m := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    let e1 : Partition m := ⟨fun _ => 1, fun _ _ _ => le_rfl⟩
    have hdet_in : detP ∈ V e1 := by
      have he1_hw : hwPoly e1 = detP := by
        have := hwPoly_shiftOne hm e0
        have h0 : hwPoly e0 = 1 := by
          dsimp only [hwPoly]
          refine xa fun k _ => ?_
          have hc : colExp e0 k = 0 := by
            dsimp [colExp, e0]; split_ifs <;> rfl
          rw [hc, pow_zero]
        have hsh : partShiftOne e0 = e1 := by
          apply Subtype.ext; ext i; simp [partShiftOne, e0, e1]
        rw [hsh, h0, mul_one] at this
        exact this
      rw [← he1_hw]; exact hwPoly_mem_V e1
    have hadd : partAdd e1 lam = partShiftOne lam := by
      apply Subtype.ext; ext i; dsimp [partAdd, e1, partShiftOne]; omega
    rw [← hadd]
    exact V_mul_mem e1 lam hdet_in hf
  let Φ : V lam →ₗ[ℂ] V (partShiftOne lam) :=
    { toFun := fun v => ⟨detP * v.1, hmul_mem v.1 v.2⟩
      map_add' := fun u v => by apply Subtype.ext; exact mul_add _ _ _
      map_smul' := fun c v => by apply Subtype.ext; exact mul_smul_comm _ _ _ }
  have hΦ_inj : qq Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    have h0 : detP * v.1 = 0 := congrArg Subtype.val hv
    exact (mul_eq_zero.mp h0).resolve_left hdetP_ne
  have hΦ_surj : Function.Surjective Φ := by
    intro w
    have hw_mem : w.1 ∈ V (partShiftOne lam) := w.2
    suffices h : ∃ v ∈ V lam, detP * v = w.1 by
      obtain ⟨v, hv, heq⟩ := h
      exact ⟨⟨v, hv⟩, Subtype.ext heq⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_mem
    · rintro _ ⟨h, rfl⟩
      refine ⟨h.det • matAct h (hwPoly lam),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩), ?_⟩
      change detP * (h.det • matAct h (hwPoly lam)) = matAct h (hwPoly (partShiftOne lam))
      rw [hwPoly_shiftOne hm lam, map_mul, hmatAct_detP h, zf]
      ring
    · exact ⟨0, Submodule.zero_mem _, mul_zero _⟩
    · rintro x y _ _ ⟨vx, hvx, rfl⟩ ⟨vy, hvy, rfl⟩
      exact ⟨vx + vy, Submodule.add_mem _ hvx hvy, mul_add _ _ _⟩
    · rintro c x _ ⟨vx, hvx, rfl⟩
      exact ⟨c • vx, Submodule.smul_mem _ c hvx, mul_smul_comm _ _ _⟩
  let eEquiv : V lam ≃ₗ[ℂ] V (partShiftOne lam) := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have hinter : rho (partShiftOne lam) g =
      (eEquiv.toLinearMap.comp (g.det • rho lam g)).comp eEquiv.symm.toLinearMap := by
    apply LinearMap.ext; intro w
    obtain ⟨v, rfl⟩ := eEquiv.surjective w
    apply Subtype.ext
    have hL : (rho (partShiftOne lam) g (eEquiv v)).1 = matAct g (detP * v.1) := rfl
    have hR : (eEquiv ((g.det • rho lam g) (eEquiv.symm (eEquiv v)))).1 =
        detP * (g.det • matAct g v.1) := by
      rw [eEquiv.symm_apply_apply]
      rfl
    change (rho (partShiftOne lam) g (eEquiv v)).1 =
      (eEquiv ((g.det • rho lam g) (eEquiv.symm (eEquiv v)))).1
    rw [hL, hR, map_mul, hmatAct_detP g, zf]
    ring
  rw [hinter]
  have htr_conj := LinearMap.trace_conj' (g.det • rho lam g) eEquiv
  rw [LinearEquiv.conj_apply] at htr_conj
  rw [htr_conj, map_smul, smul_eq_mul]

private lemma integral_trace_rho_orthogonal_neg {m : ℕ} (hm : 0 < m) (lam : Partition m)
    [MeasurableSpace (Orthogonal m)] [BorelSpace (Orthogonal m)]
    (ν : Measure (Orthogonal m)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    ∫ O : Orthogonal m,
        LinearMap.trace ℂ (V lam) (rho lam (O.val.map (zj : ℝ → ℂ)))
        ∂((ν {O : Orthogonal m | O.val.det = -1})⁻¹ •
          ν.restrict {O : Orthogonal m | O.val.det = -1}) =
      (if ∀ i : Fin m, Even (lam.1 i) then (1 : ℂ) else 0) -
        (if ∀ i : Fin m, Odd (lam.1 i) then (1 : ℂ) else 0) := by
  have : CompactSpace (Orthogonal m) := compactSpace_orthogonal m
  have : SecondCountableTopology (Orthogonal m) := secondCountable_orthogonal m
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  rw [orthogonal_integral_negative hm ν]
  let f1 : Orthogonal m → ℂ := fun O =>
    LinearMap.trace ℂ (V lam) (rho lam (O.val.map zj))
  let f2 : Orthogonal m → ℂ := fun O =>
    LinearMap.trace ℂ (V (partShiftOne lam)) (rho (partShiftOne lam) (O.val.map zj))
  have hfun : (fun O : Orthogonal m => (1 - (O.val.det : ℂ)) * f1 O) =
      (fun O : Orthogonal m => f1 O - f2 O) := by
    ext O
    dsimp only [f1, f2]
    have hdet : (O.val.map (zj : ℝ → ℂ)).det = (O.val.det : ℂ) := by
      change (xk.mapMatrix O.val).det = xk O.val.det
      exact (RingHom.map_det xk O.val).symm
    rw [trace_rho_shiftOne hm lam (O.val.map zj), hdet]
    ring
  have hf_cont : ∀ (mu : Partition m),
      Continuous (fun O : Orthogonal m =>
        LinearMap.trace ℂ (V mu) (rho mu (O.val.map zj))) := by
    intro mu
    have : FiniteDimensional ℂ (V mu) := finiteDimensional_V mu
    let e := Module.finBasis ℂ (V mu)
    have htr : (fun O : Orthogonal m =>
        LinearMap.trace ℂ (V mu) (rho mu (O.val.map zj))) =
        (fun O : Orthogonal m => ∑ i, LinearMap.toMatrix e e (rho mu (O.val.map zj)) i i) := by
      ext O; rw [LinearMap.trace_eq_matrix_trace ℂ e]; rfl
    rw [htr]
    refine continuous_finsetSum _ fun i _ => ?_
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (V mu)
    let projV : MatPoly m →ₗ[ℂ] V mu := (V mu).projectionOnto W' hcompl
    let φ : MatPoly m →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((e.repr.toLinearMap).comp projV)
    obtain ⟨q, hq⟩ := matAct_eval_is_poly (e i).1 φ
    have heq : (fun O : Orthogonal m =>
        LinearMap.toMatrix e e (rho mu (O.val.map zj)) i i) =
        (fun O : Orthogonal m => matEval (O.val.map zj) q) := by
      ext O
      rw [← hq (O.val.map zj)]
      have hp : projV (matAct (O.val.map zj) (e i).1) =
          rho mu (O.val.map zj) (e i) :=
        Submodule.projectionOnto_apply_left hcompl (rho mu (O.val.map zj) (e i))
      simp [LinearMap.toMatrix_apply, φ, hp]
    rw [heq]
    have hemb_cont : Continuous (fun O : Orthogonal m => O.val.map (zj : ℝ → ℂ)) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      have hval : Continuous (fun O : Orthogonal m => (O.val : Fin m → Fin m → ℝ)) :=
        continuous_subtype_val
      exact q3.comp
        (continuous_pi_iff.mp (continuous_pi_iff.mp hval a) b)
    exact (poly_func_continuous q).comp hemb_cont
  rw [hfun, integral_sub (continuous_integrable (hf_cont lam))
    (continuous_integrable (hf_cont (partShiftOne lam)))]
  rw [integral_trace_rho_orthogonal lam ν, integral_trace_rho_orthogonal (partShiftOne lam) ν]
  have hiff : (∀ i : Fin m, Even ((partShiftOne lam).1 i)) ↔ (∀ i : Fin m, Odd (lam.1 i)) := by
    simp only [partShiftOne, Nat.even_add_one, q8]
  simp [hiff]

end PolyReps

/-! ### Section 4: GL(n+1) to GL(n) Branching Rule -/

section BranchingRule

private def partSum {m : ℕ} (lam : Partition m) : ℕ :=
  ∑ i : Fin m, lam.1 i

private def Interlaces {n : ℕ} (mu : Partition n) (lam : Partition (n + 1)) : Prop :=
  ∀ i : Fin n, lam.1 i.succ ≤ mu.1 i ∧ mu.1 i ≤ lam.1 i.castSucc

private def partZero (m : ℕ) : Partition m :=
  ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private def colPart {m : ℕ} (r : Fin m) : Partition m :=
  ⟨fun i => if i ≤ r then 1 else 0, by
    intro a b hab
    dsimp only
    by_cases hb : b ≤ r
    · rw [if_pos hb, if_pos (le_trans hab hb)]
    · rw [if_neg hb]; split_ifs <;> omega⟩

private def partSmul {m : ℕ} (k : ℕ) (a : Partition m) : Partition m :=
  ⟨fun i => k * a.1 i, fun _ _ hab => Nat.mul_le_mul_left k (a.2 hab)⟩

private def partFinsetSum {m : ℕ} {ι : Type*} (s : Finset ι) (a : ι → Partition m) : Partition m :=
  ⟨fun i => ∑ x ∈ s, (a x).1 i, fun _ _ hab => Finset.sum_le_sum fun x _ => (a x).2 hab⟩

private lemma hwPoly_zero (m : ℕ) : hwPoly (partZero m) = 1 := by
  dsimp only [hwPoly]
  refine xa fun k _ => ?_
  have hc : colExp (partZero m) k = 0 := by dsimp [colExp, partZero]; split_ifs <;> rfl
  rw [hc, pow_zero]

private lemma one_mem_V_zero (m : ℕ) : (1 : MatPoly m) ∈ V (partZero m) := by
  rw [← hwPoly_zero m]
  exact hwPoly_mem_V (partZero m)

private lemma hwPoly_colPart {m : ℕ} (r : Fin m) : hwPoly (colPart r) = leadingMinorPoly r := by
  dsimp only [hwPoly]
  rw [xh r]
  · have hc : colExp (colPart r) r = 1 := by
      dsimp only [colExp, colPart]
      by_cases h1 : r.val + 1 < m
      · rw [dif_pos h1, if_pos le_rfl]
        have hnot : ¬ (⟨r.val + 1, h1⟩ : Fin m) ≤ r := fun h => Nat.not_succ_le_self r.val h
        rw [if_neg hnot]
      · rw [dif_neg h1, if_pos le_rfl]
    rw [hc, pow_one]
  · intro k _ hkr
    have hc : colExp (colPart r) k = 0 := by
      dsimp only [colExp, colPart]
      by_cases h1 : k.val + 1 < m
      · rw [dif_pos h1]
        by_cases hkr' : k ≤ r
        · have hlt : k < r := lt_of_le_of_ne hkr' hkr
          have hsucc : (⟨k.val + 1, h1⟩ : Fin m) ≤ r := ze hlt
          rw [if_pos hkr', if_pos hsucc]
        · have hnot : ¬ (⟨k.val + 1, h1⟩ : Fin m) ≤ r := fun h =>
            hkr' (le_trans (zv k.val) h)
          rw [if_neg hkr', if_neg hnot]
      · rw [dif_neg h1]
        have hnot : ¬ k ≤ r := by
          intro hle
          have hlt : k.val < r.val := lt_of_le_of_ne hle (fun h => hkr (Fin.ext h))
          have hr : r.val < m := r.isLt
          omega
        rw [if_neg hnot]
    rw [hc, pow_zero]
  · intro h; exact absurd (z2 r) h

private lemma leadingMinorPoly_mem_V {m : ℕ} (r : Fin m) : leadingMinorPoly r ∈ V (colPart r) := by
  rw [← hwPoly_colPart r]
  exact hwPoly_mem_V (colPart r)

private lemma V_pow_mem {m : ℕ} (a : Partition m) {f : MatPoly m} (hf : f ∈ V a) (k : ℕ) :
    f ^ k ∈ V (partSmul k a) := by
  induction k with
  | zero =>
    have h0 : partSmul 0 a = partZero m := by
      apply Subtype.ext; ext i; simp [partSmul, partZero]
    rw [pow_zero, h0]
    exact one_mem_V_zero m
  | succ k ih =>
    have hadd : partSmul (k + 1) a = partAdd (partSmul k a) a := by
      apply Subtype.ext; ext i; dsimp [partSmul, partAdd]; ring
    rw [pow_succ, hadd]
    exact V_mul_mem (partSmul k a) a ih hf

private lemma V_finsetProd_mem {m : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → Partition m) (f : ι → MatPoly m) (hf : ∀ x ∈ s, f x ∈ V (a x)) :
    (∏ x ∈ s, f x) ∈ V (partFinsetSum s a) := by
  induction s using qo with
  | empty =>
    have h0 : partFinsetSum ∅ a = partZero m := by
      apply Subtype.ext; ext i; simp [partFinsetSum, partZero]
    rw [Finset.prod_empty, h0]
    exact one_mem_V_zero m
  | insert x s hx ih =>
    have hadd : partFinsetSum (insert x s) a = partAdd (a x) (partFinsetSum s a) := by
      apply Subtype.ext; ext i
      dsimp only [partFinsetSum, partAdd]
      exact xi hx
    rw [je hx, hadd]
    exact V_mul_mem (a x) (partFinsetSum s a) (hf x (Finset.mem_insert_self x s))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-! #### Unit-Triangular Inverses & Block-Diagonal Operations -/

private lemma isUnitUpperTri_mul {m : ℕ} {U₁ U₂ : Matrix (Fin m) (Fin m) ℂ}
    (h₁ : IsUnitUpperTri U₁) (h₂ : IsUnitUpperTri U₂) : IsUnitUpperTri (U₁ * U₂) := by
  refine ⟨fun i => ?_, fun i j hji => ?_⟩
  · rw [z5, zd i]
    · rw [h₁.1 i, h₂.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [h₁.2 i k hlt, zero_mul]
      · rw [h₂.2 k i hgt, mul_zero]
    · intro hi; exact absurd (z2 i) hi
  · rw [z5]
    refine zh fun k _ => ?_
    by_cases hki : k < i
    · rw [h₁.2 i k hki, zero_mul]
    · have hik : i ≤ k := not_lt.mp hki
      rw [h₂.2 k j (lt_of_lt_of_le hji hik), mul_zero]

private lemma isUnitLowerTri_iff_transpose {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ) :
    IsUnitLowerTri L ↔ IsUnitUpperTri Lᵀ := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i j hji => h2 j i hji⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i j hij => h2 j i hij⟩

private lemma isUnitLowerTri_mul {m : ℕ} {L₁ L₂ : Matrix (Fin m) (Fin m) ℂ}
    (h₁ : IsUnitLowerTri L₁) (h₂ : IsUnitLowerTri L₂) : IsUnitLowerTri (L₁ * L₂) := by
  rw [isUnitLowerTri_iff_transpose, jn]
  exact isUnitUpperTri_mul ((isUnitLowerTri_iff_transpose L₂).mp h₂)
    ((isUnitLowerTri_iff_transpose L₁).mp h₁)

private lemma elemUpper_mul_neg {m : ℕ} {i j : Fin m} (hij : i < j) (s : ℂ) :
    elemUpper i j s * elemUpper i j (-s) = 1 := by
  ext a b
  dsimp only [elemUpper]
  rw [z5]
  by_cases ha : a = i
  · subst ha
    have hsub : ∀ r : Fin m, r ∉ ({a, j} : Finset (Fin m)) →
        ((1 : Matrix (Fin m) (Fin m) ℂ) a r + if a = a ∧ r = j then s else 0) *
          ((1 : Matrix (Fin m) (Fin m) ℂ) r b + if r = a ∧ b = j then -s else 0) = 0 := by
      intro r hr
      simp only [xj, zu, not_or] at hr
      simp [zc (Ne.symm hr.1), hr.2]
    change (∑ r : Fin m,
        ((1 : Matrix (Fin m) (Fin m) ℂ) a r + if a = a ∧ r = j then s else 0) *
          ((1 : Matrix (Fin m) (Fin m) ℂ) r b + if r = a ∧ b = j then -s else 0)) =
        (1 : Matrix (Fin m) (Fin m) ℂ) a b
    rw [← x7 (zy {a, j}) (fun r _ hr => hsub r hr)]
    rw [qb hij.ne]
    by_cases hb : b = a
    · subst hb; simp [hij.ne, hij.ne']
    · by_cases hbj : b = j
      · subst hbj; simp [hij.ne, hij.ne']
      · simp [hij.ne, hij.ne', Ne.symm hb, hbj, Ne.symm hbj]
  · rw [zd a]
    · simp [ha]
    · intro r _ hra; simp [zc (Ne.symm hra), ha]
    · intro h; exact absurd (z2 a) h

private lemma exists_unitUpper_inv {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : IsUnitUpperTri U) :
    ∃ U' : Matrix (Fin m) (Fin m) ℂ, IsUnitUpperTri U' ∧ U * U' = 1 ∧ U' * U = 1 := by
  refine unitUpper_induction
    (fun M => ∃ M' : Matrix (Fin m) (Fin m) ℂ, IsUnitUpperTri M' ∧ M * M' = 1 ∧ M' * M = 1)
    ⟨1, ⟨fun i => xg i, fun _ _ h => zc h.ne'⟩, mul_one 1, mul_one 1⟩
    (fun i j hij s M _ ⟨M', hM'tri, hMM', hM'M⟩ => ?_) U hU
  refine ⟨M' * elemUpper i j (-s), isUnitUpperTri_mul hM'tri (elemUpper_isUnitUpperTri hij (-s)),
    ?_, ?_⟩
  · calc (elemUpper i j s * M) * (M' * elemUpper i j (-s))
        = elemUpper i j s * (M * M') * elemUpper i j (-s) := by simp only [zr]
      _ = elemUpper i j s * elemUpper i j (-s) := by rw [hMM', mul_one]
      _ = 1 := elemUpper_mul_neg hij s
  · calc (M' * elemUpper i j (-s)) * (elemUpper i j s * M)
        = M' * (elemUpper i j (-s) * elemUpper i j s) * M := by simp only [zr]
      _ = M' * M := by
          have hneg := elemUpper_mul_neg hij (-s)
          rw [neg_neg] at hneg
          rw [hneg, mul_one]
      _ = 1 := hM'M

private lemma exists_unitLower_inv {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ)
    (hL : IsUnitLowerTri L) :
    ∃ L' : Matrix (Fin m) (Fin m) ℂ, IsUnitLowerTri L' ∧ L * L' = 1 ∧ L' * L = 1 := by
  obtain ⟨U', hU'tri, hLU, hUL⟩ := exists_unitUpper_inv Lᵀ ((isUnitLowerTri_iff_transpose L).mp hL)
  refine ⟨U'ᵀ, (isUnitLowerTri_iff_transpose U'ᵀ).mpr (by simpa using hU'tri), ?_, ?_⟩
  · have h := congrArg Matrix.transpose hUL
    simpa [jn] using h
  · have h := congrArg Matrix.transpose hLU
    simpa [jn] using h

private def blockDiag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  zn fun i j =>
    Fin.lastCases
      (Fin.lastCases c (fun _ => 0) j)
      (fun i' => Fin.lastCases 0 (fun j' => M i' j') j)
      i

private lemma blockDiag_castSucc_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (i j : Fin n) : blockDiag M c i.castSucc j.castSucc = M i j := by
  simp [blockDiag]

private lemma blockDiag_castSucc_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (i : Fin n) : blockDiag M c i.castSucc (Fin.last n) = 0 := by
  simp [blockDiag]

private lemma blockDiag_last_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (j : Fin n) : blockDiag M c (Fin.last n) j.castSucc = 0 := by
  simp [blockDiag]

private lemma blockDiag_last_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    blockDiag M c (Fin.last n) (Fin.last n) = c := by
  simp [blockDiag]

private lemma blockDiag_one (n : ℕ) :
    blockDiag (1 : Matrix (Fin n) (Fin n) ℂ) 1 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [blockDiag]
    · simp [blockDiag, zc (Fin.castSucc_lt_last j').ne']
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [blockDiag, zc (Fin.castSucc_lt_last i').ne]
    · by_cases h : i' = j'
      · subst h; simp [blockDiag]
      · have h' : i'.castSucc ≠ j'.castSucc := fun he => h (Fin.castSucc_injective n he)
        simp [blockDiag, zc h, zc h']

private lemma blockDiag_mul {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) (c₁ c₂ : ℂ) :
    blockDiag M₁ c₁ * blockDiag M₂ c₂ = blockDiag (M₁ * M₂) (c₁ * c₂) := by
  ext i j
  rw [z5, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [blockDiag]
    · simp [blockDiag]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [blockDiag]
    · simp [blockDiag, z5]

private lemma blockDiag_diagonal {n : ℕ} (t : Fin n → ℂ) (c : ℂ) :
    blockDiag (z1 t) c = z1 (Fin.snoc t c) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [blockDiag, z1]
    · simp [blockDiag, z1, (Fin.castSucc_lt_last j').ne']
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [blockDiag, z1, (Fin.castSucc_lt_last i').ne]
    · by_cases h : i' = j'
      · subst h; simp [blockDiag, z1]
      · have h' : i'.castSucc ≠ j'.castSucc := fun he => h (Fin.castSucc_injective n he)
        simp [blockDiag, z1, h, h']

private lemma blockDiag_isUnitUpperTri {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitUpperTri U) : IsUnitUpperTri (blockDiag U 1) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [blockDiag]
    · simp [blockDiag, hU.1 i']
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hji; exact absurd hji (lt_irrefl _)
      · intro _; simp [blockDiag]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hji; exact absurd hji (not_lt_of_ge (Fin.le_last _))
      · intro hji
        simp only [blockDiag_castSucc_castSucc]
        exact hU.2 i' j' hji

private lemma blockDiag_isUnitLowerTri {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : IsUnitLowerTri L) : IsUnitLowerTri (blockDiag L 1) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [blockDiag]
    · simp [blockDiag, hL.1 i']
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij; exact absurd hij (lt_irrefl _)
      · intro hij; exact absurd hij (not_lt_of_ge (Fin.le_last _))
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _; simp [blockDiag]
      · intro hij
        simp only [blockDiag_castSucc_castSucc]
        exact hL.2 i' j' hij

private lemma blockDiag_elemUpper {n : ℕ} (i j : Fin n) (s : ℂ) :
    blockDiag (elemUpper i j s) 1 = elemUpper i.castSucc j.castSucc s := by
  ext a b
  refine Fin.lastCases ?_ (fun a' => ?_) a
  · refine Fin.lastCases ?_ (fun b' => ?_) b
    · simp [blockDiag, elemUpper, (Fin.castSucc_lt_last i).ne']
    · simp [blockDiag, elemUpper, zc (Fin.castSucc_lt_last b').ne',
        (Fin.castSucc_lt_last i).ne']
  · refine Fin.lastCases ?_ (fun b' => ?_) b
    · simp [blockDiag, elemUpper, zc (Fin.castSucc_lt_last a').ne,
        (Fin.castSucc_lt_last j).ne']
    · simp only [blockDiag_castSucc_castSucc, elemUpper, x6, z6]
      have h1 : a'.castSucc = i.castSucc ↔ a' = i := Fin.castSucc_inj
      have h2 : b'.castSucc = j.castSucc ↔ b' = j := Fin.castSucc_inj
      have h3 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a'.castSucc b'.castSucc =
          (1 : Matrix (Fin n) (Fin n) ℂ) a' b' := by
        by_cases h : a' = b'
        · subst h; simp
        · simp [zc h, zc (fun he => h (Fin.castSucc_injective n he))]
      simp only [h1, h2, h3]

private lemma blockDiag_continuous {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => blockDiag M 1) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [blockDiag] using (continuous_const : Continuous (fun _ : Matrix (Fin n) (Fin n) ℂ => (1 : ℂ)))
    · simpa [blockDiag] using (continuous_const : Continuous (fun _ : Matrix (Fin n) (Fin n) ℂ => (0 : ℂ)))
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [blockDiag] using (continuous_const : Continuous (fun _ : Matrix (Fin n) (Fin n) ℂ => (0 : ℂ)))
    · simpa [blockDiag] using
        (continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id i') j')

/-! #### Swap Matrices, `tildeMinorPoly`, `J0`, and Explicit Branching Vectors `F_branch` -/

private def swapMat {n : ℕ} (k : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  zn fun a b => if a = Equiv.swap k.castSucc (Fin.last n) b then 1 else 0

private lemma mul_swapMat_apply {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (k : Fin n) (a b : Fin (n + 1)) :
    (X * swapMat k) a b = X a (Equiv.swap k.castSucc (Fin.last n) b) := by
  rw [z5, zd (Equiv.swap k.castSucc (Fin.last n) b)]
  · simp [swapMat]
  · intro r _ hr; simp [swapMat, hr]
  · intro h; exact absurd (z2 _) h

private def tildeMinorPoly {n : ℕ} (k : Fin n) : MatPoly (n + 1) :=
  matAct (swapMat k) (leadingMinorPoly k.castSucc)

private lemma tildeMinorPoly_mem_V {n : ℕ} (k : Fin n) :
    tildeMinorPoly k ∈ V (colPart k.castSucc) :=
  matAct_mem_V (colPart k.castSucc) (swapMat k) (leadingMinorPoly_mem_V k.castSucc)

private lemma matEval_tildeMinorPoly {n : ℕ} (k : Fin n)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matEval X (tildeMinorPoly k) = leadingMinor k.castSucc (X * swapMat k) := by
  rw [tildeMinorPoly, matEval_matAct, matEval_leadingMinorPoly]

private lemma matAct_blockDiag_unitUpper_tildeMinorPoly {n : ℕ} (k : Fin n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnitUpperTri U) :
    matAct (blockDiag U 1) (tildeMinorPoly k) = tildeMinorPoly k := by
  apply matPoly_ext_eval
  intro X
  rw [matEval_matAct, matEval_tildeMinorPoly, matEval_tildeMinorPoly]
  dsimp only [leadingMinor]
  let hk : k.castSucc.val + 1 ≤ n + 1 := ze k.castSucc.isLt
  let Usub : Matrix (Fin (k.castSucc.val + 1)) (Fin (k.castSucc.val + 1)) ℂ :=
    zn fun a b =>
      if ha : a.val < k.val then
        if hb : b.val < k.val then U ⟨a.val, lt_trans ha k.isLt⟩ ⟨b.val, lt_trans hb k.isLt⟩
        else 0
      else if a = b then 1 else 0
  have hsub : ((X * blockDiag U 1) * swapMat k).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      (X * swapMat k).submatrix (Fin.castLE hk) (Fin.castLE hk) * Usub := by
    ext a b
    simp only [xb, z5]
    change ((X * blockDiag U 1) * swapMat k) (Fin.castLE hk a) (Fin.castLE hk b) =
      ∑ r : Fin (k.castSucc.val + 1),
        (X * swapMat k) (Fin.castLE hk a) (Fin.castLE hk r) * Usub r b
    rw [mul_swapMat_apply]
    simp_rw [mul_swapMat_apply]
    rw [z5]
    by_cases hb : b.val < k.val
    · have hbsw : Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk b) =
          (⟨b.val, lt_trans hb k.isLt⟩ : Fin n).castSucc := by
        have hne1 : Fin.castLE hk b ≠ k.castSucc := fun h =>
          (jh hb) (congrArg Fin.val h)
        have hne2 : Fin.castLE hk b ≠ Fin.last n := fun h => by
          have : b.val = n := congrArg Fin.val h
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; ext; rfl
      rw [hbsw, Fin.sum_univ_castSucc, blockDiag_last_castSucc, mul_zero, add_zero]
      simp_rw [blockDiag_castSucc_castSucc]
      have hLHS_filter : ∑ i : Fin n, X (Fin.castLE hk a) i.castSucc *
            U i ⟨b.val, lt_trans hb k.isLt⟩ =
          ∑ i ∈ zb.filter (fun i : Fin n => i.val < k.val),
            X (Fin.castLE hk a) i.castSucc * U i ⟨b.val, lt_trans hb k.isLt⟩ := by
        symm
        refine x7 (Finset.filter_subset _ _) fun i _ hi => ?_
        have hge : k.val ≤ i.val := not_lt.mp (by simpa using hi)
        have hgt : (⟨b.val, lt_trans hb k.isLt⟩ : Fin n) < i := by
          change b.val < i.val; omega
        rw [hU.2 i _ hgt, mul_zero]
      have hRHS_filter : ∑ r : Fin (k.castSucc.val + 1),
            X (Fin.castLE hk a) (Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk r)) * Usub r b =
          ∑ r ∈ zb.filter (fun r : Fin (k.castSucc.val + 1) => r.val < k.val),
            X (Fin.castLE hk a) (Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk r)) * Usub r b := by
        symm
        refine x7 (Finset.filter_subset _ _) fun r _ hr => ?_
        have hrnot : ¬ r.val < k.val := by simpa using hr
        have hrb : r ≠ b := fun h => hrnot (h ▸ hb)
        simp [Usub, hrnot, hrb]
      rw [hLHS_filter, hRHS_filter]
      refine Finset.sum_bij
        (fun i hi => ⟨i.val, ji (z8.mp hi).2⟩)
        (fun i hi => z8.mpr ⟨z2 _, (z8.mp hi).2⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r hr => ⟨⟨r.val, lt_trans (z8.mp hr).2 k.isLt⟩,
          z8.mpr ⟨z2 _, (z8.mp hr).2⟩, by ext; rfl⟩)
        (fun i hi => ?_)
      have hilt : i.val < k.val := (z8.mp hi).2
      have hisw : Equiv.swap k.castSucc (Fin.last n)
            (Fin.castLE hk ⟨i.val, ji hilt⟩) = i.castSucc := by
        have hne1 : Fin.castLE hk ⟨i.val, ji hilt⟩ ≠ k.castSucc :=
          fun h => (jh hilt) (congrArg (fun x : Fin (n + 1) => x.val) h)
        have hne2 : Fin.castLE hk ⟨i.val, ji hilt⟩ ≠ Fin.last n := fun h => by
          have : i.val = n := congrArg Fin.val h
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; ext; rfl
      rw [hisw]
      simp [Usub, hilt, hb]
    · have hb_eq : b.val = k.val := by have := b.isLt; dsimp [Fin.castSucc] at this; omega
      have hbsw : Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk b) = Fin.last n := by
        have h1 : Fin.castLE hk b = k.castSucc := Fin.ext hb_eq
        rw [h1, Equiv.swap_apply_left]
      rw [hbsw, Fin.sum_univ_castSucc]
      have h0 : ∑ i : Fin n, X (Fin.castLE hk a) i.castSucc * blockDiag U 1 i.castSucc (Fin.last n) = 0 :=
        zh fun i _ => by rw [blockDiag_castSucc_last, mul_zero]
      rw [h0, zero_add, blockDiag_last_last, mul_one]
      rw [zd b]
      · simp [Usub, hb, hbsw]
      · intro r _ hrb
        by_cases hr : r.val < k.val
        · simp [Usub, hr, hb]
        · simp [Usub, hr, hrb]
      · intro h; exact absurd (z2 b) h
  rw [hsub, q6]
  have hUsub_tri : Usub.BlockTriangular id := by
    intro a b hba
    dsimp only [Usub, z6]
    by_cases ha : a.val < k.val
    · rw [dif_pos ha]
      have hb : b.val < k.val := lt_trans hba ha
      rw [dif_pos hb]
      exact hU.2 ⟨a.val, lt_trans ha k.isLt⟩ ⟨b.val, lt_trans hb k.isLt⟩ hba
    · have hne : a ≠ b := (ne_of_lt hba).symm
      rw [dif_neg ha, if_neg hne]
  have hUsub_det : Usub.det = 1 := by
    rw [qj hUsub_tri]
    refine xa fun a _ => ?_
    dsimp only [Usub, z6]
    by_cases ha : a.val < k.val
    · rw [dif_pos ha, dif_pos ha]; exact hU.1 _
    · rw [dif_neg ha, if_pos rfl]
  rw [hUsub_det, mul_one]

private lemma matAct_blockDiag_diagonal_tildeMinorPoly {n : ℕ} (k : Fin n)
    (t : Fin n → ℂ) (c : ℂ) :
    matAct (blockDiag (z1 t) c) (tildeMinorPoly k) =
      (c * ∏ i ∈ zb.filter (fun i : Fin n => i < k), t i) • tildeMinorPoly k := by
  apply matPoly_ext_eval
  intro X
  rw [matEval_matAct, map_smul, smul_eq_mul, matEval_tildeMinorPoly, matEval_tildeMinorPoly]
  dsimp only [leadingMinor]
  let hk : k.castSucc.val + 1 ≤ n + 1 := ze k.castSucc.isLt
  let dVec : Fin (k.castSucc.val + 1) → ℂ := fun b =>
    if hb : b.val < k.val then t ⟨b.val, lt_trans hb k.isLt⟩ else c
  have hsub : ((X * blockDiag (z1 t) c) * swapMat k).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      (X * swapMat k).submatrix (Fin.castLE hk) (Fin.castLE hk) * z1 dVec := by
    ext a b
    simp only [xb, xd, mul_swapMat_apply, blockDiag_diagonal]
    by_cases hb : b.val < k.val
    · have hbsw : Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk b) =
          (⟨b.val, lt_trans hb k.isLt⟩ : Fin n).castSucc := by
        have hne1 : Fin.castLE hk b ≠ k.castSucc := fun h => (jh hb) (congrArg Fin.val h)
        have hne2 : Fin.castLE hk b ≠ Fin.last n := fun h => by
          have : b.val = n := congrArg Fin.val h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; ext; rfl
      rw [hbsw, Fin.snoc_castSucc]
      simp [dVec, hb]
    · have hb_eq : b.val = k.val := by have := b.isLt; dsimp [Fin.castSucc] at this; omega
      have hbsw : Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk b) = Fin.last n := by
        have h1 : Fin.castLE hk b = k.castSucc := Fin.ext hb_eq
        rw [h1, Equiv.swap_apply_left]
      rw [hbsw]
      simp [dVec, hb]
  rw [hsub, q6, qm, mul_comm]
  congr 1
  have hsplit : (∏ b : Fin (k.castSucc.val + 1), dVec b) =
      dVec (Fin.last k.castSucc.val) *
        ∏ b ∈ zb.filter (fun b : Fin (k.castSucc.val + 1) => b.val < k.val), dVec b := by
    have hmem : Fin.last k.castSucc.val ∈ (zb : Finset (Fin (k.castSucc.val + 1))) :=
      z2 _
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    refine zm ?_ (fun _ _ => rfl)
    ext b
    simp only [j8, z2, and_true, z8, true_and]
    constructor
    · intro hne
      have h1 : b.val ≠ k.val := fun h => hne (Fin.ext h)
      have h2 := b.isLt; dsimp [Fin.castSucc] at h2; omega
    · intro hlt hEq; exact (jh hlt) (congrArg Fin.val hEq)
  rw [hsplit]
  have hlast : dVec (Fin.last k.castSucc.val) = c := by
    dsimp only [dVec]; rw [dif_neg]; simp [Fin.castSucc]
  rw [hlast]
  congr 1
  refine Finset.prod_bij
    (fun b hb => ⟨b.val, lt_trans (z8.mp hb).2 k.isLt⟩)
    (fun b hb => z8.mpr ⟨z2 _, (z8.mp hb).2⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun i hi => ⟨⟨i.val, ji (z8.mp hi).2⟩,
      z8.mpr ⟨z2 _, (z8.mp hi).2⟩, by ext; rfl⟩)
    (fun b hb => by dsimp only [dVec]; rw [dif_pos (z8.mp hb).2])

private lemma matAct_blockDiag_diagonal_leadingMinor_castSucc {n : ℕ} (k : Fin n)
    (t : Fin n → ℂ) (c : ℂ) :
    matAct (blockDiag (z1 t) c) (leadingMinorPoly k.castSucc) =
      (∏ i ∈ zb.filter (fun i : Fin n => i ≤ k), t i) • leadingMinorPoly k.castSucc := by
  apply matPoly_ext_eval
  intro X
  rw [matEval_matAct, map_smul, smul_eq_mul, matEval_leadingMinorPoly, matEval_leadingMinorPoly,
    blockDiag_diagonal, leadingMinor_mul_diagonal_right, mul_comm]
  congr 1
  refine Finset.prod_bij
    (fun i _ => ⟨i.val, lt_of_le_of_lt (qa i.isLt) k.isLt⟩)
    (fun i _ => z8.mpr ⟨z2 _, qa i.isLt⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun i hi => ⟨⟨i.val, k1 (z8.mp hi).2⟩, z2 _, by ext; rfl⟩)
    (fun i _ => by
      have hcast : Fin.castLE (ze k.castSucc.isLt) i =
          (⟨i.val, lt_of_le_of_lt (qa i.isLt) k.isLt⟩ : Fin n).castSucc := by
        ext; rfl
      rw [hcast, Fin.snoc_castSucc])

private lemma matAct_blockDiag_diagonal_leadingMinor_last {n : ℕ}
    (t : Fin n → ℂ) (c : ℂ) :
    matAct (blockDiag (z1 t) c) (leadingMinorPoly (Fin.last n)) =
      (c * ∏ i : Fin n, t i) • leadingMinorPoly (Fin.last n) := by
  apply matPoly_ext_eval
  intro X
  have hlast : (Fin.last n : Fin (n + 1)) = ⟨(n + 1) - 1, jv (k9 n) one_pos⟩ := rfl
  rw [matEval_matAct, map_smul, smul_eq_mul, hlast, matEval_leadingMinor_last (k9 n),
    matEval_leadingMinor_last (k9 n), q6, blockDiag_diagonal,
    qm, Fin.prod_univ_castSucc, mul_comm]
  congr 1
  simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

private def J0 (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  zn fun a b => if a = b ∨ b = Fin.last n then 1 else 0

private lemma J0_isUnitUpperTri (n : ℕ) : IsUnitUpperTri (J0 n) := by
  refine ⟨fun i => by simp [J0], fun i j hji => ?_⟩
  have h1 : i ≠ j := hji.ne'
  have h2 : j ≠ Fin.last n := (lt_of_lt_of_le hji (Fin.le_last i)).ne
  simp [J0, h1, h2]

private lemma leadingMinor_J0 {n : ℕ} (r : Fin (n + 1)) :
    leadingMinor r (J0 n) = 1 := by
  have h1 := leadingMinor_mul_unitUpper_right r (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (J0 n) (J0_isUnitUpperTri n)
  rw [one_mul, leadingMinor_one] at h1
  exact h1

private lemma matEval_J0_tildeMinorPoly {n : ℕ} (k : Fin n) :
    matEval (J0 n) (tildeMinorPoly k) = 1 := by
  rw [matEval_tildeMinorPoly]
  dsimp only [leadingMinor]
  let hk : k.castSucc.val + 1 ≤ n + 1 := ze k.castSucc.isLt
  have htri : ((J0 n * swapMat k).submatrix (Fin.castLE hk) (Fin.castLE hk)).BlockTriangular id := by
    intro a b hba
    simp only [xb, mul_swapMat_apply, J0, z6]
    have hb : b.val < k.val := by
      have ha : a.val ≤ k.val := qa a.isLt
      have : b.val < a.val := hba
      omega
    have hbsw : Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk b) = Fin.castLE hk b := by
      have hne1 : Fin.castLE hk b ≠ k.castSucc := fun h => (jh hb) (congrArg Fin.val h)
      have hne2 : Fin.castLE hk b ≠ Fin.last n := fun h => by
        have : b.val = n := congrArg Fin.val h; omega
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    rw [hbsw]
    have h1 : Fin.castLE hk a ≠ Fin.castLE hk b := fun h => hba.ne' (Fin.castLE_injective hk h)
    have h2 : Fin.castLE hk b ≠ Fin.last n := fun h => by
      have : b.val = n := congrArg Fin.val h; omega
    simp [h1, h2]
  rw [qj htri]
  refine xa fun a _ => ?_
  simp only [xb, mul_swapMat_apply, J0, z6]
  by_cases ha : a.val < k.val
  · have hasw : Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk a) = Fin.castLE hk a := by
      have hne1 : Fin.castLE hk a ≠ k.castSucc := fun h => (jh ha) (congrArg Fin.val h)
      have hne2 : Fin.castLE hk a ≠ Fin.last n := fun h => by
        have : a.val = n := congrArg Fin.val h; omega
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    rw [hasw]; simp
  · have ha_eq : a.val = k.val := by have := a.isLt; dsimp [Fin.castSucc] at this; omega
    have hasw : Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk a) = Fin.last n := by
      have h1 : Fin.castLE hk a = k.castSucc := Fin.ext ha_eq
      rw [h1, Equiv.swap_apply_left]
    rw [hasw]; simp

private def F_branch {n : ℕ} (lam : Partition (n + 1)) (mu : Partition n) : MatPoly (n + 1) :=
  leadingMinorPoly (Fin.last n) ^ lam.1 (Fin.last n) *
    ∏ k : Fin n,
      leadingMinorPoly k.castSucc ^ (mu.1 k - lam.1 k.succ) *
        tildeMinorPoly k ^ (lam.1 k.castSucc - mu.1 k)

private lemma F_branch_mem_V {n : ℕ} (lam : Partition (n + 1)) (mu : Partition n)
    (hInt : Interlaces mu lam) : F_branch lam mu ∈ V lam := by
  have hlast : leadingMinorPoly (Fin.last n) ^ lam.1 (Fin.last n) ∈
      V (partSmul (lam.1 (Fin.last n)) (colPart (Fin.last n))) :=
    V_pow_mem _ (leadingMinorPoly_mem_V (Fin.last n)) _
  have hprod : (∏ k : Fin n,
      leadingMinorPoly k.castSucc ^ (mu.1 k - lam.1 k.succ) *
        tildeMinorPoly k ^ (lam.1 k.castSucc - mu.1 k)) ∈
      V (partFinsetSum zb fun k : Fin n =>
        partSmul (colExp lam k.castSucc) (colPart k.castSucc)) := by
    refine V_finsetProd_mem zb _ _ fun k _ => ?_
    have h1 := V_pow_mem (colPart k.castSucc) (leadingMinorPoly_mem_V k.castSucc)
      (mu.1 k - lam.1 k.succ)
    have h2 := V_pow_mem (colPart k.castSucc) (tildeMinorPoly_mem_V k)
      (lam.1 k.castSucc - mu.1 k)
    have hadd : partAdd (partSmul (mu.1 k - lam.1 k.succ) (colPart k.castSucc))
        (partSmul (lam.1 k.castSucc - mu.1 k) (colPart k.castSucc)) =
        partSmul (colExp lam k.castSucc) (colPart k.castSucc) := by
      apply Subtype.ext; ext i
      dsimp only [partAdd, partSmul, colExp]
      have hk : k.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ k.isLt
      rw [dif_pos hk]
      have hsucc : (⟨k.castSucc.val + 1, hk⟩ : Fin (n + 1)) = k.succ := by ext; rfl
      rw [hsucc, ← add_mul]
      obtain ⟨hlo, hhi⟩ := hInt k
      congr 1; omega
    rw [← hadd]
    exact V_mul_mem _ _ h1 h2
  have htot : partAdd (partSmul (lam.1 (Fin.last n)) (colPart (Fin.last n)))
      (partFinsetSum zb fun k : Fin n =>
        partSmul (colExp lam k.castSucc) (colPart k.castSucc)) = lam := by
    apply Subtype.ext; ext i
    dsimp only [partAdd, partSmul, partFinsetSum, colPart]
    have hlast_le : i ≤ Fin.last n := Fin.le_last i
    rw [if_pos hlast_le, mul_one]
    have hsum_all : (∑ r : Fin (n + 1), colExp lam r * if i ≤ r then 1 else 0) = lam.1 i := by
      have h1 : (∑ r : Fin (n + 1), colExp lam r * if i ≤ r then 1 else 0) =
          ∑ r ∈ zb.filter (fun r : Fin (n + 1) => i ≤ r), colExp lam r := by
        rw [Finset.sum_filter]
        refine z4 rfl fun r _ => by split_ifs <;> simp
      rw [h1, sum_colExp_from lam i]
    rw [Fin.sum_univ_castSucc] at hsum_all
    have hlast_exp : colExp lam (Fin.last n) = lam.1 (Fin.last n) := by
      dsimp only [colExp]
      rw [dif_neg (by simp)]
    rw [hlast_exp, if_pos hlast_le, mul_one, add_comm] at hsum_all
    exact hsum_all
  have hmem := V_mul_mem _ _ hlast hprod
  rwa [htot] at hmem

private lemma F_branch_unitUpper_inv {n : ℕ} (lam : Partition (n + 1)) (mu : Partition n)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnitUpperTri U) :
    matAct (blockDiag U 1) (F_branch lam mu) = F_branch lam mu := by
  dsimp only [F_branch]
  rw [map_mul, map_pow, map_prod]
  have hlead : ∀ r : Fin (n + 1), matAct (blockDiag U 1) (leadingMinorPoly r) = leadingMinorPoly r := by
    intro r
    apply matPoly_ext_eval; intro X
    rw [matEval_matAct, matEval_leadingMinorPoly, matEval_leadingMinorPoly]
    exact leadingMinor_mul_unitUpper_right r X (blockDiag U 1) (blockDiag_isUnitUpperTri hU)
  rw [hlead (Fin.last n)]
  congr 1
  refine zm rfl fun k _ => ?_
  rw [map_mul, map_pow, map_pow, hlead k.castSucc, matAct_blockDiag_unitUpper_tildeMinorPoly k hU]

private lemma F_branch_diag_weight {n : ℕ} (lam : Partition (n + 1)) (mu : Partition n)
    (hInt : Interlaces mu lam) (t : Fin n → ℂ) (c : ℂ) :
    matAct (blockDiag (z1 t) c) (F_branch lam mu) =
      ((∏ i : Fin n, t i ^ mu.1 i) * c ^ (partSum lam - partSum mu)) • F_branch lam mu := by
  dsimp only [F_branch]
  rw [map_mul, map_pow, map_prod, matAct_blockDiag_diagonal_leadingMinor_last, smul_pow]
  have hterm : ∀ k : Fin n,
      matAct (blockDiag (z1 t) c)
        (leadingMinorPoly k.castSucc ^ (mu.1 k - lam.1 k.succ) *
          tildeMinorPoly k ^ (lam.1 k.castSucc - mu.1 k)) =
      ((∏ i ∈ zb.filter (fun i : Fin n => i ≤ k), t i) ^ (mu.1 k - lam.1 k.succ) *
        (c * ∏ i ∈ zb.filter (fun i : Fin n => i < k), t i) ^ (lam.1 k.castSucc - mu.1 k)) •
      (leadingMinorPoly k.castSucc ^ (mu.1 k - lam.1 k.succ) *
        tildeMinorPoly k ^ (lam.1 k.castSucc - mu.1 k)) := by
    intro k
    rw [map_mul, map_pow, map_pow, matAct_blockDiag_diagonal_leadingMinor_castSucc,
      matAct_blockDiag_diagonal_tildeMinorPoly, smul_pow, smul_pow, smul_mul_smul_comm]
  have hprod : (∏ k : Fin n, matAct (blockDiag (z1 t) c)
        (leadingMinorPoly k.castSucc ^ (mu.1 k - lam.1 k.succ) *
          tildeMinorPoly k ^ (lam.1 k.castSucc - mu.1 k))) =
      (∏ k : Fin n,
        (∏ i ∈ zb.filter (fun i : Fin n => i ≤ k), t i) ^ (mu.1 k - lam.1 k.succ) *
          (c * ∏ i ∈ zb.filter (fun i : Fin n => i < k), t i) ^ (lam.1 k.castSucc - mu.1 k)) •
      (∏ k : Fin n,
        leadingMinorPoly k.castSucc ^ (mu.1 k - lam.1 k.succ) *
          tildeMinorPoly k ^ (lam.1 k.castSucc - mu.1 k)) := by
    have hsmul_prod : ∀ (s : Finset (Fin n)) (a : Fin n → ℂ) (f : Fin n → MatPoly (n + 1)),
        (∏ x ∈ s, a x • f x) = (∏ x ∈ s, a x) • (∏ x ∈ s, f x) := by
      intro s a f
      induction s using qo with
      | empty => simp
      | insert x s hx ih =>
        rw [je hx, je hx, je hx, ih, smul_mul_smul_comm]
    rw [zm rfl fun k _ => hterm k]
    exact hsmul_prod zb
      (fun k : Fin n =>
        (∏ i ∈ zb.filter (fun i : Fin n => i ≤ k), t i) ^ (mu.1 k - lam.1 k.succ) *
        (c * ∏ i ∈ zb.filter (fun i : Fin n => i < k), t i) ^ (lam.1 k.castSucc - mu.1 k))
      (fun k : Fin n =>
        leadingMinorPoly k.castSucc ^ (mu.1 k - lam.1 k.succ) *
        tildeMinorPoly k ^ (lam.1 k.castSucc - mu.1 k))
  rw [hprod, smul_mul_smul_comm]
  congr 1
  -- Match the scalar exponents of `c` and each `t i`!
  have hLHS_expand :
      (c * ∏ i : Fin n, t i) ^ lam.1 (Fin.last n) *
        ∏ k : Fin n,
          (∏ i ∈ zb.filter (fun i : Fin n => i ≤ k), t i) ^ (mu.1 k - lam.1 k.succ) *
            (c * ∏ i ∈ zb.filter (fun i : Fin n => i < k), t i) ^
              (lam.1 k.castSucc - mu.1 k) =
      c ^ lam.1 (Fin.last n) * (∏ i : Fin n, t i ^ lam.1 (Fin.last n)) *
        ((∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i ≤ k),
            t i ^ (mu.1 k - lam.1 k.succ)) *
         (c ^ (∑ k : Fin n, (lam.1 k.castSucc - mu.1 k)) *
          ∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i < k),
            t i ^ (lam.1 k.castSucc - mu.1 k))) := by
    rw [mul_pow, kd, x9]
    congr 1
    congr 1
    · refine zm rfl fun k _ => (kd _ _ _).symm
    · have h2 : (∏ k : Fin n, (c * ∏ i ∈ zb.filter (fun i : Fin n => i < k), t i) ^
            (lam.1 k.castSucc - mu.1 k)) =
          ∏ k : Fin n, c ^ (lam.1 k.castSucc - mu.1 k) *
            ∏ i ∈ zb.filter (fun i : Fin n => i < k), t i ^ (lam.1 k.castSucc - mu.1 k) :=
        zm rfl fun k _ => by rw [mul_pow, kd]
      rw [h2, x9, xc]
  rw [hLHS_expand]
  have hc_exp : lam.1 (Fin.last n) + ∑ k : Fin n, (lam.1 k.castSucc - mu.1 k) =
      partSum lam - partSum mu := by
    have hle : ∀ k : Fin n, mu.1 k ≤ lam.1 k.castSucc := fun k => (hInt k).2
    have hsum_sub : (∑ k : Fin n, (lam.1 k.castSucc - mu.1 k)) + (∑ k : Fin n, mu.1 k) =
        ∑ k : Fin n, lam.1 k.castSucc := by
      rw [← x4]
      refine z4 rfl fun k _ => qp (hle k)
    have hpart : partSum lam = (∑ k : Fin n, lam.1 k.castSucc) + lam.1 (Fin.last n) := by
      dsimp only [partSum]; exact Fin.sum_univ_castSucc _
    have hmu : partSum mu = ∑ k : Fin n, mu.1 k := rfl
    omega
  have ht_prod : (∏ i : Fin n, t i ^ lam.1 (Fin.last n)) *
      ((∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i ≤ k),
          t i ^ (mu.1 k - lam.1 k.succ)) *
       (∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i < k),
          t i ^ (lam.1 k.castSucc - mu.1 k))) =
      ∏ i : Fin n, t i ^ mu.1 i := by
    have hswap1 : (∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i ≤ k),
          t i ^ (mu.1 k - lam.1 k.succ)) =
        ∏ i : Fin n, t i ^ (∑ k ∈ zb.filter (fun k : Fin n => i ≤ k),
          (mu.1 k - lam.1 k.succ)) := by
      have h1 : ∀ k : Fin n, (∏ i ∈ zb.filter (fun i : Fin n => i ≤ k),
            t i ^ (mu.1 k - lam.1 k.succ)) =
          ∏ i : Fin n, if i ≤ k then t i ^ (mu.1 k - lam.1 k.succ) else 1 := fun k => by
        rw [qr]
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine zm rfl fun i _ => ?_
      rw [← qr, xc]
    have hswap2 : (∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i < k),
          t i ^ (lam.1 k.castSucc - mu.1 k)) =
        ∏ i : Fin n, t i ^ (∑ k ∈ zb.filter (fun k : Fin n => i < k),
          (lam.1 k.castSucc - mu.1 k)) := by
      have h1 : ∀ k : Fin n, (∏ i ∈ zb.filter (fun i : Fin n => i < k),
            t i ^ (lam.1 k.castSucc - mu.1 k)) =
          ∏ i : Fin n, if i < k then t i ^ (lam.1 k.castSucc - mu.1 k) else 1 := fun k => by
        rw [qr]
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine zm rfl fun i _ => ?_
      rw [← qr, xc]
    rw [hswap1, hswap2, ← x9, ← x9]
    refine zm rfl fun i _ => ?_
    rw [← pow_add, ← pow_add]
    congr 1
    have hle_split : ∑ k ∈ zb.filter (fun k : Fin n => i ≤ k), (mu.1 k - lam.1 k.succ) =
        (mu.1 i - lam.1 i.succ) +
          ∑ k ∈ zb.filter (fun k : Fin n => i < k), (mu.1 k - lam.1 k.succ) := by
      have hmem : i ∈ zb.filter (fun k : Fin n => i ≤ k) :=
        z8.mpr ⟨z2 i, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine z4 ?_ (fun _ _ => rfl)
      ext k
      simp only [j8, z8, z2, true_and]
      exact ⟨fun ⟨hne, hle⟩ => lt_of_le_of_ne hle (Ne.symm hne), fun hlt => ⟨hlt.ne', hlt.le⟩⟩
    rw [hle_split]
    have hpair : (∑ k ∈ zb.filter (fun k : Fin n => i < k), (mu.1 k - lam.1 k.succ)) +
        (∑ k ∈ zb.filter (fun k : Fin n => i < k), (lam.1 k.castSucc - mu.1 k)) =
        ∑ k ∈ zb.filter (fun k : Fin n => i < k), colExp lam k.castSucc := by
      rw [← x4]
      refine z4 rfl fun k _ => ?_
      dsimp only [colExp]
      have hk : k.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ k.isLt
      rw [dif_pos hk]
      have hsucc : (⟨k.castSucc.val + 1, hk⟩ : Fin (n + 1)) = k.succ := by ext; rfl
      rw [hsucc]
      obtain ⟨hlo, hhi⟩ := hInt k
      omega
    have htelescope : lam.1 (Fin.last n) +
        (∑ k ∈ zb.filter (fun k : Fin n => i < k), colExp lam k.castSucc) = lam.1 i.succ := by
      have hfrom := sum_colExp_from lam i.succ
      have hsplit2 : ∑ r ∈ zb.filter (fun r : Fin (n + 1) => i.succ ≤ r), colExp lam r =
          colExp lam (Fin.last n) +
            ∑ k ∈ zb.filter (fun k : Fin n => i < k), colExp lam k.castSucc := by
        have hmem : Fin.last n ∈ zb.filter (fun r : Fin (n + 1) => i.succ ≤ r) :=
          z8.mpr ⟨z2 _, Fin.le_last _⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        congr 1
        refine Finset.sum_bij
          (fun r hr => ⟨r.val, by
            have hne : r ≠ Fin.last n := (j8.mp hr).1
            have : r.val ≠ n := fun h => hne (Fin.ext h)
            omega⟩)
          (fun r hr => by
            refine z8.mpr ⟨z2 _, ?_⟩
            have hge : i.succ ≤ r := (z8.mp (j8.mp hr).2).2
            change i.val < r.val
            exact hge)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun k hk => ⟨k.castSucc, j8.mpr
            ⟨(Fin.castSucc_lt_last k).ne,
              z8.mpr ⟨z2 _, (z8.mp hk).2⟩⟩, by ext; rfl⟩)
          (fun r _ => by congr 1)
      have hlast_exp : colExp lam (Fin.last n) = lam.1 (Fin.last n) := by
        dsimp only [colExp]; rw [dif_neg (by simp)]
      rw [hsplit2, hlast_exp] at hfrom
      exact hfrom
    obtain ⟨hlo, _⟩ := hInt i
    omega
  calc c ^ lam.1 (Fin.last n) * (∏ i : Fin n, t i ^ lam.1 (Fin.last n)) *
        ((∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i ≤ k),
            t i ^ (mu.1 k - lam.1 k.succ)) *
         (c ^ (∑ k : Fin n, (lam.1 k.castSucc - mu.1 k)) *
          ∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i < k),
            t i ^ (lam.1 k.castSucc - mu.1 k)))
      = ((∏ i : Fin n, t i ^ lam.1 (Fin.last n)) *
          ((∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i ≤ k),
              t i ^ (mu.1 k - lam.1 k.succ)) *
           (∏ k : Fin n, ∏ i ∈ zb.filter (fun i : Fin n => i < k),
              t i ^ (lam.1 k.castSucc - mu.1 k)))) *
        (c ^ lam.1 (Fin.last n) * c ^ (∑ k : Fin n, (lam.1 k.castSucc - mu.1 k))) := by ring
    _ = (∏ i : Fin n, t i ^ mu.1 i) * c ^ (partSum lam - partSum mu) := by
        rw [ht_prod, ← pow_add, hc_exp]

private lemma matEval_J0_F_branch {n : ℕ} (lam : Partition (n + 1)) (mu : Partition n) :
    matEval (J0 n) (F_branch lam mu) = 1 := by
  dsimp only [F_branch]
  rw [map_mul, map_pow, matEval_leadingMinorPoly, leadingMinor_J0, one_pow, one_mul, map_prod]
  refine xa fun k _ => ?_
  rw [map_mul, map_pow, map_pow, matEval_leadingMinorPoly, leadingMinor_J0,
    matEval_J0_tildeMinorPoly, one_pow, one_pow, one_mul]

/-! #### Partial LDU Uniqueness & Exact Weight Constraints on `W_hw` -/

private def W_hw {n : ℕ} (lam : Partition (n + 1)) (γ : Fin n → ℕ) (d : ℕ) :
    Submodule ℂ (V lam) where
  carrier := {v : V lam |
    (∀ U : Matrix (Fin n) (Fin n) ℂ, IsUnitUpperTri U →
      matAct (blockDiag U 1) v.1 = v.1) ∧
    (∀ (t : Fin n → ℂ) (c : ℂ),
      matAct (blockDiag (z1 t) c) v.1 =
        ((∏ i : Fin n, t i ^ γ i) * c ^ d) • v.1)}
  add_mem' {u v} hu hv :=
    ⟨fun U hU => by change matAct _ (u.1 + v.1) = u.1 + v.1; rw [map_add, hu.1 U hU, hv.1 U hU],
     fun t c => by
       change matAct _ (u.1 + v.1) = _ • (u.1 + v.1)
       rw [map_add, hu.2 t c, hv.2 t c, smul_add]⟩
  zero_mem' := ⟨fun _ _ => map_zero _, fun _ _ => by simp⟩
  smul_mem' a {v} hv :=
    ⟨fun U hU => by change matAct _ (a • v.1) = a • v.1; rw [map_smul, hv.1 U hU],
     fun t c => by
       change matAct _ (a • v.1) = _ • (a • v.1)
       rw [map_smul, hv.2 t c, smul_comm]⟩

private lemma W_hw_eval_J0_eq_zero_imp_zero {n : ℕ} (lam : Partition (n + 1))
    (γ : Fin n → ℕ) (d : ℕ) {f : V lam} (hf : f ∈ W_hw lam γ d)
    (hJ0 : matEval (J0 n) f.1 = 0) : f = 0 := by
  apply Subtype.ext
  change f.1 = 0
  let q : MatPoly (n + 1) :=
    (∏ r : Fin (n + 1), leadingMinorPoly r) * (∏ k : Fin n, tildeMinorPoly k)
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 := congrArg (matEval (J0 n)) h0
    rw [map_zero] at h1
    have h2 : matEval (J0 n) q = 1 := by
      dsimp only [q]
      rw [map_mul, map_prod, map_prod]
      have ha : (∏ r : Fin (n + 1), matEval (J0 n) (leadingMinorPoly r)) = 1 :=
        xa fun r _ => by rw [matEval_leadingMinorPoly, leadingMinor_J0]
      have hb : (∏ k : Fin n, matEval (J0 n) (tildeMinorPoly k)) = 1 :=
        xa fun k _ => matEval_J0_tildeMinorPoly k
      rw [ha, hb, one_mul]
    rw [h2] at h1; exact one_ne_zero h1
  apply mvPoly_eq_zero_of_eval_ne_zero f.1 q hq_ne
  intro x hqx
  let X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := zn fun i j => x (i, j)
  have hminors_all : ∀ r : Fin (n + 1), leadingMinor r X ≠ 0 := by
    intro r hr
    apply hqx
    change matEval X q = 0
    dsimp only [q]
    rw [map_mul, map_prod]
    have h0 : ∏ j : Fin (n + 1), matEval X (leadingMinorPoly j) = 0 :=
      qn (z2 r) (by rw [matEval_leadingMinorPoly]; exact hr)
    rw [h0, zero_mul]
  have htilde_all : ∀ k : Fin n, matEval X (tildeMinorPoly k) ≠ 0 := by
    intro k hk
    apply hqx
    change matEval X q = 0
    dsimp only [q]
    rw [map_mul, map_prod, map_prod]
    have h0 : ∏ j : Fin n, matEval X (tildeMinorPoly j) = 0 :=
      qn (z2 k) hk
    rw [h0, mul_zero]
  let A : Matrix (Fin n) (Fin n) ℂ := zn fun i j => X i.castSucc j.castSucc
  have hA_minors : ∀ k : Fin n, leadingMinor k A ≠ 0 := by
    intro k
    have hsub : A.submatrix (Fin.castLE (ze k.isLt))
        (Fin.castLE (ze k.isLt)) =
        X.submatrix (Fin.castLE (ze k.castSucc.isLt))
          (Fin.castLE (ze k.castSucc.isLt)) := by
      ext a b; rfl
    change (A.submatrix _ _).det ≠ 0
    rw [hsub]
    exact hminors_all k.castSucc
  obtain ⟨LA, UA, dA, hLAtri, hUAtri, hdA_ne, hAeq⟩ := exists_ldu_decomp n A hA_minors
  obtain ⟨LA', hLA'tri, hLA_inv, hLA'_inv⟩ := exists_unitLower_inv LA hLAtri
  obtain ⟨UA', hUA'tri, hUA_inv, hUA'_inv⟩ := exists_unitUpper_inv UA hUAtri
  let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    blockDiag LA' 1 * X * blockDiag UA' 1
  have hY_tl : ∀ i j : Fin n, Y i.castSucc j.castSucc = if i = j then dA i else 0 := by
    intro i j
    have hprod : (blockDiag LA' 1 * X * blockDiag UA' 1) i.castSucc j.castSucc =
        (LA' * A * UA') i j := by
      simp only [z5, Fin.sum_univ_castSucc, blockDiag_castSucc_castSucc,
        blockDiag_castSucc_last, blockDiag_last_castSucc, mul_zero, zero_mul, add_zero]
      rfl
    change (blockDiag LA' 1 * X * blockDiag UA' 1) i.castSucc j.castSucc = _
    rw [hprod, hAeq]
    have hcancel : LA' * (LA * z1 dA * UA) * UA' = z1 dA := by
      calc LA' * (LA * z1 dA * UA) * UA'
          = (LA' * LA) * z1 dA * (UA * UA') := by simp only [zr]
        _ = z1 dA := by rw [hLA'_inv, hUA_inv, one_mul, mul_one]
    rw [hcancel, z1]
    simp
  let L2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    zn fun i j =>
      if i = j then 1
      else if i = Fin.last n then
        Fin.lastCases 0 (fun j' => -Y (Fin.last n) j'.castSucc / dA j') j
      else 0
  have hL2_tri : IsUnitLowerTri L2 := by
    refine ⟨fun i => by simp [L2], fun i j hij => ?_⟩
    have hne : i ≠ j := hij.ne
    have hnotlast : i ≠ Fin.last n := (lt_of_lt_of_le hij (Fin.le_last j)).ne
    simp [L2, hne, hnotlast]
  let Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := L2 * Y
  let w : Fin n → ℂ := fun i => Y i.castSucc (Fin.last n)
  let s : ℂ := Z (Fin.last n) (Fin.last n)
  have hZ_tl : ∀ i j : Fin n, Z i.castSucc j.castSucc = if i = j then dA i else 0 := by
    intro i j
    dsimp only [Z]
    rw [z5, zd i.castSucc]
    · have h1 : L2 i.castSucc i.castSucc = 1 := hL2_tri.1 i.castSucc
      rw [h1, one_mul, hY_tl]
    · intro r _ hri
      have hnotlast : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
      have h0 : L2 i.castSucc r = 0 := by simp [L2, Ne.symm hri, hnotlast]
      rw [h0, zero_mul]
    · intro h; exact absurd (z2 _) h
  have hZ_bl : ∀ j : Fin n, Z (Fin.last n) j.castSucc = 0 := by
    intro j
    dsimp only [Z]
    rw [z5, Fin.sum_univ_castSucc]
    have hlast : L2 (Fin.last n) (Fin.last n) = 1 := hL2_tri.1 (Fin.last n)
    rw [hlast, one_mul]
    have hsum : ∑ i : Fin n, L2 (Fin.last n) i.castSucc * Y i.castSucc j.castSucc =
        -Y (Fin.last n) j.castSucc := by
      rw [zd j]
      · rw [hY_tl j j, if_pos rfl]
        have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
        simp only [L2, z6, if_neg hne, ↓reduceIte, Fin.lastCases_castSucc]
        exact div_mul_cancel₀ _ (hdA_ne j)
      · intro i _ hij
        rw [hY_tl i j, if_neg hij, mul_zero]
      · intro h; exact absurd (z2 j) h
    rw [hsum, neg_add_cancel]
  have hZ_tr : ∀ i : Fin n, Z i.castSucc (Fin.last n) = w i := by
    intro i
    dsimp only [Z, w]
    rw [z5, zd i.castSucc]
    · rw [hL2_tri.1 i.castSucc, one_mul]
    · intro r _ hri
      have hnotlast : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
      have h0 : L2 i.castSucc r = 0 := by simp [L2, Ne.symm hri, hnotlast]
      rw [h0, zero_mul]
    · intro h; exact absurd (z2 _) h
  let Ltot' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := L2 * blockDiag LA' 1
  have hLtot'_tri : IsUnitLowerTri Ltot' :=
    isUnitLowerTri_mul hL2_tri (blockDiag_isUnitLowerTri hLA'tri)
  obtain ⟨Ltot, hLtot_tri, hLtot_r, hLtot_l⟩ := exists_unitLower_inv Ltot' hLtot'_tri
  have hXeq : X = Ltot * Z * blockDiag UA 1 := by
    dsimp only [Z, Y, Ltot']
    have hUcancel : blockDiag UA' 1 * blockDiag UA 1 = 1 := by
      rw [blockDiag_mul, hUA'_inv, mul_one, blockDiag_one]
    calc X = 1 * X * 1 := by rw [one_mul, mul_one]
      _ = (Ltot * (L2 * blockDiag LA' 1)) * X * (blockDiag UA' 1 * blockDiag UA 1) := by
          rw [hLtot_l, hUcancel]
      _ = Ltot * (L2 * (blockDiag LA' 1 * X * blockDiag UA' 1)) * blockDiag UA 1 := by
          simp only [zr]
  have hw_ne : ∀ k : Fin n, w k ≠ 0 := by
    intro k hwk
    apply htilde_all k
    rw [hXeq, matEval_tildeMinorPoly, zr Ltot, zr Ltot,
      leadingMinor_mul_unitLower_left k.castSucc Ltot _ hLtot_tri]
    have hUinv := congrArg (matEval Z) (matAct_blockDiag_unitUpper_tildeMinorPoly k hUAtri)
    rw [matEval_matAct, matEval_tildeMinorPoly, matEval_tildeMinorPoly] at hUinv
    rw [hUinv]
    dsimp only [leadingMinor]
    let hk : k.castSucc.val + 1 ≤ n + 1 := ze k.castSucc.isLt
    have htri : ((Z * swapMat k).submatrix (Fin.castLE hk) (Fin.castLE hk)).BlockTriangular id := by
      intro a b hba
      simp only [xb, mul_swapMat_apply]
      have hb : b.val < k.val := by
        have ha : a.val ≤ k.val := qa a.isLt
        have : b.val < a.val := hba
        omega
      have hbsw : Equiv.swap k.castSucc (Fin.last n) (Fin.castLE hk b) =
          (⟨b.val, lt_trans hb k.isLt⟩ : Fin n).castSucc := by
        have hne1 : Fin.castLE hk b ≠ k.castSucc := fun h => (jh hb) (congrArg Fin.val h)
        have hne2 : Fin.castLE hk b ≠ Fin.last n := fun h => by
          have : b.val = n := congrArg Fin.val h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; ext; rfl
      rw [hbsw]
      have ha_lt : a.val < n := lt_of_le_of_lt (qa a.isLt) k.isLt
      have hcast_a : Fin.castLE hk a = (⟨a.val, ha_lt⟩ : Fin n).castSucc := by ext; rfl
      rw [hcast_a, hZ_tl]
      have hne_ab : (⟨a.val, ha_lt⟩ : Fin n) ≠ ⟨b.val, lt_trans hb k.isLt⟩ := by
        intro h; have hv : a.val = b.val := congrArg (Fin.val (n := n)) h; exact Nat.ne_of_gt hba hv
      rw [if_neg hne_ab]
    rw [qj htri]
    refine qn (z2 (Fin.last k.castSucc.val)) ?_
    simp only [xb, mul_swapMat_apply]
    have hlast_eq : Fin.castLE hk (Fin.last k.castSucc.val) = k.castSucc := by ext; rfl
    rw [hlast_eq, Equiv.swap_apply_left, hZ_tr k, hwk]
  have hZ_factor : Z = z1 (Fin.snoc w s) * J0 n *
      blockDiag (z1 (fun i : Fin n => dA i / w i)) 1 := by
    rw [blockDiag_diagonal]
    ext a b
    rw [xd, xt]
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · refine Fin.lastCases ?_ (fun b' => ?_) b
      · simp [J0, s]
      · rw [hZ_bl b']; simp [J0, (Fin.castSucc_lt_last b').ne', (Fin.castSucc_lt_last b').ne]
    · refine Fin.lastCases ?_ (fun b' => ?_) b
      · rw [hZ_tr a']; simp [J0]
      · rw [hZ_tl a' b']
        simp only [Fin.snoc_castSucc, J0, z6, (Fin.castSucc_lt_last b').ne, or_false]
        by_cases h : a' = b'
        · subst h
          rw [if_pos rfl, if_pos rfl, mul_one, mul_div_cancel₀ _ (hw_ne a')]
        · have h' : a'.castSucc ≠ b'.castSucc := fun he => h (Fin.castSucc_injective n he)
          rw [if_neg h, if_neg h', mul_zero, zero_mul]
  change matEval X f.1 = 0
  rw [hXeq, ← matEval_matAct, hf.1 UA hUAtri, V_left_unitLower_inv lam f.2 Ltot Z hLtot_tri,
    hZ_factor, ← matEval_matAct, hf.2, map_smul, smul_eq_mul, V_left_diagonal_weight lam f.2,
    hJ0, mul_zero, mul_zero]

private lemma W_hw_constraints {n : ℕ} (lam : Partition (n + 1)) (γ : Fin n → ℕ) (d : ℕ)
    {f : V lam} (hf : f ∈ W_hw lam γ d) (hf_ne : f ≠ 0) :
    (∀ i : Fin n, lam.1 i.succ ≤ γ i ∧ γ i ≤ lam.1 i.castSucc) ∧
      d = partSum lam - ∑ i : Fin n, γ i := by
  have hJ0_ne : matEval (J0 n) f.1 ≠ 0 :=
    fun h0 => hf_ne (W_hw_eval_J0_eq_zero_imp_zero lam γ d hf h0)
  have hsum : partSum lam = (∑ i : Fin n, γ i) + d := by
    have hL := V_left_diagonal_weight lam f.2 (fun _ : Fin (n + 1) => (2 : ℂ)) (J0 n)
    have hR : matEval (J0 n * blockDiag (z1 (fun _ : Fin n => (2 : ℂ))) 2) f.1 =
        ((∏ i : Fin n, (2 : ℂ) ^ γ i) * (2 : ℂ) ^ d) * matEval (J0 n) f.1 := by
      rw [← matEval_matAct, hf.2, map_smul, smul_eq_mul]
    have hcomm : z1 (fun _ : Fin (n + 1) => (2 : ℂ)) * J0 n =
        J0 n * blockDiag (z1 (fun _ : Fin n => (2 : ℂ))) 2 := by
      rw [blockDiag_diagonal]
      ext a b
      rw [xt, xd]
      have hsn : Fin.snoc (α := fun _ => ℂ) (fun _ : Fin n => (2 : ℂ)) (2 : ℂ) b = 2 := by
        refine Fin.lastCases ?_ (fun _ => ?_) b <;> simp
      rw [hsn, mul_comm]
    rw [hcomm, hR] at hL
    have hpow := mul_right_cancel₀ hJ0_ne hL
    rw [xc, xc, ← pow_add] at hpow
    have hreal : (((2 : ℝ) ^ (∑ i : Fin n, γ i + d) : ℝ) : ℂ) = (((2 : ℝ) ^ partSum lam : ℝ) : ℂ) := by
      push_cast
      simpa [partSum] using hpow
    have hnat : (2 : ℕ) ^ (∑ i : Fin n, γ i + d) = (2 : ℕ) ^ partSum lam := by
      have hr := qi hreal
      exact_mod_cast hr
    exact (jg (by norm_num : 2 ≤ 2) hnat).symm
  -- Helper: if a polynomial identity `P(ε) * ε^a = Q(ε)` holds for all `ε ≠ 0` with `P, Q` univariate polynomials, it holds at `ε = 0`!
  have hpoly_zero : ∀ (P Q : Polynomial ℂ), (∀ ε : ℂ, ε ≠ 0 → P.eval ε = Q.eval ε) →
      P.eval 0 = Q.eval 0 := by
    intro P Q heq
    have hPQ : P = Q := by
      by_contra hne
      have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
      have hinf : j6 {ε : ℂ | (P - Q).eval ε = 0} :=
        (qy.sdiff (jm 0)).mono fun ε hε => by
          simp [heq ε hε.2]
      have hfin : ({ε : ℂ | (P - Q).eval ε = 0}).Finite :=
        (q2 (P - Q).roots.toFinset).subset fun ε hε => by
          simpa [q7 hsub] using hε
      exact hinf hfin
    rw [hPQ]
  have hle_upper : ∀ i : Fin n, γ i ≤ lam.1 i.castSucc := by
    intro i
    by_contra hgt
    have hlt : lam.1 i.castSucc < γ i := not_le.mp hgt
    let Zpoly : Fin (n + 1) × Fin (n + 1) → Polynomial ℂ := fun ab =>
      if ab.1 = i.castSucc ∧ ab.2 = Fin.last n then x2
      else zo (J0 n ab.1 ab.2)
    let P : Polynomial ℂ := zk Zpoly f.1 * x2 ^ (γ i - lam.1 i.castSucc)
    let Q : Polynomial ℂ := zo (matEval (J0 n) f.1)
    have heval : ∀ ε : ℂ, ε ≠ 0 → P.eval ε = Q.eval ε := by
      intro ε hε
      let Zε : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        zn fun a b => if a = i.castSucc ∧ b = Fin.last n then ε else J0 n a b
      have hPev : (zk Zpoly f.1).eval ε = matEval Zε f.1 := by
        change (k7 ε) (zk Zpoly f.1) = _
        rw [← AlgHom.comp_apply]
        dsimp only [matEval]
        congr 1; ext ab
        simp only [AlgHom.comp_apply, zx, Zpoly, Zε, z6]
        split_ifs <;> simp
      have hZfac : Zε = z1 (fun r : Fin (n + 1) => if r = i.castSucc then ε else 1) *
          J0 n * blockDiag (z1 (fun r : Fin n => if r = i then ε⁻¹ else 1)) 1 := by
        rw [blockDiag_diagonal]
        ext a b
        rw [xd, xt]
        dsimp only [Zε, z6]
        by_cases ha : a = i.castSucc
        · subst ha
          refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp [J0]
          · have hnot : ¬ (i.castSucc = i.castSucc ∧ b'.castSucc = Fin.last n) :=
              fun h => (Fin.castSucc_lt_last b').ne h.2
            rw [if_neg hnot, if_pos rfl, Fin.snoc_castSucc]
            by_cases hb : b' = i
            · subst hb; simp [J0, mul_inv_cancel₀ hε]
            · have hne : i.castSucc ≠ b'.castSucc := fun h => hb (Fin.castSucc_injective n h).symm
              simp [J0, hne, (Fin.castSucc_lt_last b').ne]
        · rw [if_neg (fun h => ha h.1), if_neg ha, one_mul]
          refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp [J0]
          · rw [Fin.snoc_castSucc]
            by_cases hb : b' = i
            · rw [hb]; simp [J0, ha, (Fin.castSucc_lt_last i).ne]
            · simp [hb]
      have hfev : matEval Zε f.1 = ε ^ lam.1 i.castSucc * (ε⁻¹) ^ γ i * matEval (J0 n) f.1 := by
        rw [hZfac, ← matEval_matAct, hf.2, map_smul, smul_eq_mul, V_left_diagonal_weight lam f.2]
        have hp1 : (∏ r : Fin (n + 1), (if r = i.castSucc then ε else 1) ^ lam.1 r) =
            ε ^ lam.1 i.castSucc := by
          rw [xh i.castSucc]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (z2 _) h
        have hp2 : (∏ r : Fin n, (if r = i then ε⁻¹ else 1) ^ γ r) = (ε⁻¹) ^ γ i := by
          rw [xh i]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (z2 _) h
        rw [hp1, hp2, one_pow, mul_one]; ring
      simp only [P, Q, q0, jb, qg,
        xv, hPev, hfev]
      have hpow_eq : ε ^ lam.1 i.castSucc * (ε⁻¹) ^ γ i * ε ^ (γ i - lam.1 i.castSucc) = 1 := by
        rw [inv_pow]
        have hadd : lam.1 i.castSucc + (γ i - lam.1 i.castSucc) = γ i := Nat.add_sub_of_le hlt.le
        calc ε ^ lam.1 i.castSucc * (ε ^ γ i)⁻¹ * ε ^ (γ i - lam.1 i.castSucc)
            = (ε ^ lam.1 i.castSucc * ε ^ (γ i - lam.1 i.castSucc)) * (ε ^ γ i)⁻¹ := by ring
          _ = ε ^ γ i * (ε ^ γ i)⁻¹ := by rw [← pow_add, hadd]
          _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hε)
      calc ε ^ lam.1 i.castSucc * (ε⁻¹) ^ γ i * matEval (J0 n) f.1 * ε ^ (γ i - lam.1 i.castSucc)
          = (ε ^ lam.1 i.castSucc * (ε⁻¹) ^ γ i * ε ^ (γ i - lam.1 i.castSucc)) *
              matEval (J0 n) f.1 := by ring
        _ = matEval (J0 n) f.1 := by rw [hpow_eq, one_mul]
    have h0 := hpoly_zero P Q heval
    have hpos : 0 < γ i - lam.1 i.castSucc := Nat.sub_pos_of_lt hlt
    simp only [P, Q, q0, jb, qg,
      xv, zero_pow hpos.ne', mul_zero] at h0
    exact hJ0_ne h0.symm
  have hge_lower : ∀ k : Fin n, lam.1 k.succ ≤ γ k := by
    intro k
    by_contra hlt'
    have hlt : γ k < lam.1 k.succ := not_le.mp hlt'
    let Mpoly : Fin (n + 1) × Fin (n + 1) → Polynomial ℂ := fun ab =>
      if ab.1 = k.castSucc ∧ ab.2 = k.castSucc then x2
      else if ab.1 = k.succ ∧ ab.2 = k.castSucc then -1
      else if ab.1 = k.castSucc ∧ ab.2 = k.succ then 1
      else zo (J0 n ab.1 ab.2)
    let P : Polynomial ℂ := zk Mpoly f.1 * x2 ^ (lam.1 k.succ - γ k)
    let Q : Polynomial ℂ := (x2 + 1) ^ lam.1 k.succ * zo (matEval (J0 n) f.1)
    have heval : ∀ ε : ℂ, ε ≠ 0 → P.eval ε = Q.eval ε := by
      intro ε hε
      let Mε : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := zn fun a b =>
        if a = k.castSucc ∧ b = k.castSucc then ε
        else if a = k.succ ∧ b = k.castSucc then -1
        else if a = k.castSucc ∧ b = k.succ then 1
        else J0 n a b
      have hPev : (zk Mpoly f.1).eval ε = matEval Mε f.1 := by
        change (k7 ε) (zk Mpoly f.1) = _
        rw [← AlgHom.comp_apply]
        dsimp only [matEval]
        congr 1; ext ab
        simp only [AlgHom.comp_apply, zx, Mpoly, Mε, z6]
        split_ifs <;> simp
      let Lε : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        1 + zn fun a b => if a = k.succ ∧ b = k.castSucc then -ε⁻¹ else 0
      have hLε_tri : IsUnitLowerTri Lε := by
        refine ⟨fun a => ?_, fun a b hab => ?_⟩
        · have hnot : ¬ (a = k.succ ∧ a = k.castSucc) := by
            rintro ⟨h1, h2⟩; rw [h1] at h2; exact (Fin.castSucc_lt_succ (i := k)).ne' h2
          simp [Lε, hnot]
        · have hnot : ¬ (a = k.succ ∧ b = k.castSucc) := by
            rintro ⟨rfl, rfl⟩; exact not_lt_of_ge (Fin.castSucc_lt_succ (i := k)).le hab
          simp [Lε, zc hab.ne, hnot]
      let DL : Fin (n + 1) → ℂ := fun a => if a = k.succ then (ε + 1) / ε else 1
      let DR : Fin n → ℂ := fun b => if b = k then ε else 1
      let Uε : Matrix (Fin n) (Fin n) ℂ :=
        if hk : k.val + 1 < n then elemUpper k ⟨k.val + 1, hk⟩ ε⁻¹ else 1
      have hUε_tri : IsUnitUpperTri Uε := by
        dsimp only [Uε]
        split_ifs with hk
        · exact elemUpper_isUnitUpperTri (by change k.val < k.val + 1; omega) ε⁻¹
        · exact ⟨fun a => xg a, fun _ _ h => zc h.ne'⟩
      have hMfac : Mε = Lε * z1 DL * J0 n *
          blockDiag (z1 DR) 1 * blockDiag Uε 1 := by
        -- Compute step by step!
        have hstep1 : z1 DL * J0 n * blockDiag (z1 DR) 1 *
            blockDiag Uε 1 = zn fun a b =>
              if a = k.castSucc ∧ b = k.castSucc then ε
              else if a = k.castSucc ∧ b = k.succ then 1
              else if a = k.succ ∧ (b = k.succ ∨ b = Fin.last n) then (ε + 1) / ε
              else J0 n a b := by
          rw [zr (z1 DL * J0 n), blockDiag_mul, mul_one, zr]
          ext a b
          rw [xt]
          have hDU : (z1 DR * Uε) = zn fun r c =>
              if r = k ∧ c = k then ε
              else if r = k ∧ c.val = k.val + 1 then 1
              else if r = c then 1 else 0 := by
            ext r c
            rw [xt]
            dsimp only [DR, Uε, z6]
            by_cases hk : k.val + 1 < n
            · rw [dif_pos hk]
              simp only [elemUpper, x6, z6]
              by_cases hrk : r = k
              · rw [hrk, if_pos rfl]
                by_cases hck : c = k
                · rw [hck]
                  have hne' : k ≠ ⟨k.val + 1, hk⟩ := fun h => by
                    have : k.val = k.val + 1 := congrArg Fin.val h; omega
                  simp [hne']
                · by_cases hc1 : c.val = k.val + 1
                  · have hceq : c = ⟨k.val + 1, hk⟩ := Fin.ext hc1
                    rw [hceq]
                    have hne1 : k ≠ ⟨k.val + 1, hk⟩ := fun h => by
                      have : k.val = k.val + 1 := congrArg Fin.val h; omega
                    simp only [zc hne1, zero_add, and_self, ↓reduceIte,
                      mul_inv_cancel₀ hε, hne1.symm, and_false]
                  · have hne' : c ≠ ⟨k.val + 1, hk⟩ := fun h => hc1 (congrArg Fin.val h)
                    simp [hck, Ne.symm hck, hc1, hne', zc (Ne.symm hck)]
              · rw [if_neg hrk, one_mul, if_neg (fun h => hrk h.1), if_neg (fun h => hrk h.1)]
                by_cases hrc : r = c
                · rw [hrc]; simp
                · simp [zc hrc, hrk, hrc]
            · rw [dif_neg hk]
              simp only [xy]
              have hnot1 : ¬ (c.val = k.val + 1) := by omega
              by_cases hrk : r = k
              · rw [hrk, if_pos rfl]
                by_cases hck : c = k
                · rw [hck]; simp
                · simp [hnot1, Ne.symm hck, hck]
              · simp [hrk]
          rw [hDU]
          -- Multiply `J0 n` by `blockDiag (DR * Uε) 1`!
          let M0 : Matrix (Fin n) (Fin n) ℂ := zn fun r c =>
            if r = k ∧ c = k then ε
            else if r = k ∧ c.val = k.val + 1 then 1
            else if r = c then 1 else 0
          have hJDU : (J0 n * blockDiag M0 1) a b =
              if a = k.castSucc ∧ b = k.castSucc then ε
              else if a = k.castSucc ∧ b = k.succ then 1
              else J0 n a b := by
            rw [z5, Fin.sum_univ_castSucc]
            refine Fin.lastCases ?_ (fun b' => ?_) b
            · have h0 : ∑ r : Fin n, J0 n a r.castSucc * blockDiag M0 1 r.castSucc (Fin.last n) = 0 :=
                zh fun r _ => by rw [blockDiag_castSucc_last, mul_zero]
              rw [h0, zero_add, blockDiag_last_last, mul_one]
              have h1 : ¬ (a = k.castSucc ∧ Fin.last n = k.castSucc) :=
                fun h => (Fin.castSucc_lt_last k).ne' h.2
              rw [if_neg h1]
              by_cases h2 : a = k.castSucc ∧ Fin.last n = k.succ
              · rw [if_pos h2]; simp [J0]
              · rw [if_neg h2]
            · rw [blockDiag_last_castSucc, mul_zero, add_zero]
              simp_rw [blockDiag_castSucc_castSucc, M0, z6]
              by_cases hb'k : b' = k
              · subst hb'k
                rw [zd b']
                · have hne1 : ¬ (b'.castSucc = b'.succ) := (Fin.castSucc_lt_succ (i := b')).ne
                  simp only [and_self, ↓reduceIte, hne1, and_false]
                  by_cases ha : a = b'.castSucc
                  · subst ha; simp [J0]
                  · simp [J0, ha, (Fin.castSucc_lt_last b').ne]
                · intro r _ hrk
                  simp [hrk]
                · intro h; exact absurd (z2 b') h
              · by_cases hb'1 : b'.val = k.val + 1
                · have hb'succ : b'.castSucc = k.succ := Fin.ext hb'1
                  have hsub : ∀ r : Fin n, r ∉ ({k, b'} : Finset (Fin n)) →
                      J0 n a r.castSucc *
                        (if r = k ∧ b' = k then ε
                         else if r = k ∧ b'.val = k.val + 1 then 1
                         else if r = b' then 1 else 0) = 0 := by
                    intro r hr
                    simp only [xj, zu, not_or] at hr
                    simp [hr.1, hr.2]
                  rw [← x7 (zy {k, b'}) (fun r _ hr => hsub r hr)]
                  rw [qb (Ne.symm hb'k)]
                  simp only [hb'k, and_false, ↓reduceIte, hb'1, and_self, mul_one,
                    false_and, hb'succ]
                  have hne_kk : k.succ ≠ k.castSucc := (Fin.castSucc_lt_succ (i := k)).ne'
                  rw [if_neg (fun h => hne_kk h.2)]
                  by_cases ha : a = k.castSucc
                  · subst ha
                    have hnot_last : k.succ ≠ Fin.last n := by
                      rw [← hb'succ]; exact (Fin.castSucc_lt_last b').ne
                    simp [J0, hne_kk.symm, (Fin.castSucc_lt_last k).ne, hnot_last]
                  · simp [J0, ha, (Fin.castSucc_lt_last k).ne]
                · rw [zd b']
                  · have hne_succ : b'.castSucc ≠ k.succ := fun h => hb'1 (congrArg Fin.val h)
                    have hne_cast : b'.castSucc ≠ k.castSucc := fun h => hb'k (Fin.castSucc_injective n h)
                    simp [hb'k, hb'1, hne_succ, hne_cast]
                  · intro r _ hrb
                    simp [hb'k, hb'1, hrb]
                  · intro h; exact absurd (z2 b') h
          rw [hJDU]
          dsimp only [DL, z6]
          by_cases ha1 : a = k.castSucc
          · subst ha1
            have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
            rw [if_neg hne, one_mul]
            split_ifs with h1 h2 h3
            · rfl
            · rfl
            · exact absurd h3.1 hne
            · rfl
          · by_cases ha2 : a = k.succ
            · subst ha2
              rw [if_pos rfl, if_neg (fun h => ha1 h.1), if_neg (fun h => ha1 h.1),
                if_neg (fun h => ha1 h.1), if_neg (fun h => ha1 h.1)]
              by_cases hb : b = k.succ ∨ b = Fin.last n
              · rw [if_pos ⟨rfl, hb⟩]
                have hJ : J0 n k.succ b = 1 := by
                  simp only [J0, z6]; rcases hb with rfl | rfl <;> simp
                rw [hJ, mul_one]
              · rw [if_neg (fun h => hb h.2)]
                push Not at hb
                have hJ : J0 n k.succ b = 0 := by
                  simp only [J0, z6, hb.2, or_false, if_neg (Ne.symm hb.1)]
                rw [hJ, mul_zero]
            · rw [if_neg ha2, one_mul, if_neg (fun h => ha1 h.1), if_neg (fun h => ha1 h.1),
                if_neg (fun h => ha1 h.1), if_neg (fun h => ha1 h.1), if_neg (fun h => ha2 h.1)]
        rw [zr Lε, zr Lε, zr Lε, hstep1]
        ext a b
        dsimp only [Lε, Mε]
        rw [Matrix.add_mul, one_mul, x6, z5]
        simp only [z6]
        by_cases ha2 : a = k.succ
        · subst ha2
          have hsum : ∑ r : Fin (n + 1),
              (if k.succ = k.succ ∧ r = k.castSucc then -ε⁻¹ else 0) *
                (if r = k.castSucc ∧ b = k.castSucc then ε
                 else if r = k.castSucc ∧ b = k.succ then 1
                 else if r = k.succ ∧ (b = k.succ ∨ b = Fin.last n) then (ε + 1) / ε
                 else J0 n r b) =
              (-ε⁻¹) * (if b = k.castSucc then ε else if b = k.succ then 1 else J0 n k.castSucc b) := by
            rw [zd k.castSucc]
            · have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
              simp [hne]
            · intro r _ hr; simp [hr]
            · intro h; exact absurd (z2 _) h
          rw [hsum]
          have hne : k.succ ≠ k.castSucc := (Fin.castSucc_lt_succ (i := k)).ne'
          simp only [hne, false_and, ↓reduceIte, true_and]
          by_cases hbk : b = k.castSucc
          · subst hbk
            have hnot : ¬ (k.castSucc = k.succ ∨ k.castSucc = Fin.last n) := by
              rintro (h | h)
              · exact hne h.symm
              · exact (Fin.castSucc_lt_last k).ne h
            have hJ0_0 : J0 n k.succ k.castSucc = 0 := by
              simp [J0, hne, (Fin.castSucc_lt_last k).ne]
            rw [if_neg hnot, if_pos rfl, if_pos rfl, hJ0_0, zero_add]
            field_simp [hε]
          · rw [if_neg hbk, if_neg hbk]
            by_cases hbs : b = k.succ
            · subst hbs
              rw [if_pos (Or.inl rfl), if_pos rfl]
              have hJ0_1 : J0 n k.succ k.succ = 1 := by simp [J0]
              rw [hJ0_1]; field_simp [hε]; ring
            · rw [if_neg hbs]
              by_cases hbl : b = Fin.last n
              · subst hbl
                rw [if_pos (Or.inr rfl)]
                have hJ0_1 : J0 n k.castSucc (Fin.last n) = 1 := by simp [J0]
                have hJ0_2 : J0 n k.succ (Fin.last n) = 1 := by simp [J0]
                rw [hJ0_1, hJ0_2]; field_simp [hε]; ring
              · rw [if_neg (by tauto)]
                have hJ0_0 : J0 n k.castSucc b = 0 := by simp [J0, Ne.symm hbk, hbl]
                rw [hJ0_0, mul_zero, add_zero]
        · have hsum : ∑ r : Fin (n + 1),
              (if a = k.succ ∧ r = k.castSucc then -ε⁻¹ else 0) *
                (if r = k.castSucc ∧ b = k.castSucc then ε
                 else if r = k.castSucc ∧ b = k.succ then 1
                 else if r = k.succ ∧ (b = k.succ ∨ b = Fin.last n) then (ε + 1) / ε
                 else J0 n r b) = 0 :=
            zh fun r _ => by simp [ha2]
          rw [hsum, add_zero]
          simp [ha2]
      have hfev : matEval Mε f.1 = ((ε + 1) / ε) ^ lam.1 k.succ * ε ^ γ k * matEval (J0 n) f.1 := by
        rw [hMfac, ← matEval_matAct, hf.1 Uε hUε_tri, ← matEval_matAct, hf.2, map_smul, smul_eq_mul,
          zr Lε, V_left_unitLower_inv lam f.2 Lε _ hLε_tri,
          V_left_diagonal_weight lam f.2]
        have hpL : (∏ a : Fin (n + 1), DL a ^ lam.1 a) = ((ε + 1) / ε) ^ lam.1 k.succ := by
          rw [xh k.succ]
          · simp [DL]
          · intro a _ ha; simp [DL, ha]
          · intro h; exact absurd (z2 _) h
        have hpR : (∏ b : Fin n, DR b ^ γ b) = ε ^ γ k := by
          rw [xh k]
          · simp [DR]
          · intro b _ hb; simp [DR, hb]
          · intro h; exact absurd (z2 _) h
        rw [hpL, hpR, one_pow, mul_one]; ring
      simp only [P, Q, q0, jb, Polynomial.eval_add,
        qg, Polynomial.eval_one, xv, hPev, hfev]
      have hcancel : ((ε + 1) / ε) ^ lam.1 k.succ * ε ^ γ k * ε ^ (lam.1 k.succ - γ k) =
          (ε + 1) ^ lam.1 k.succ := by
        rw [div_pow]
        have hadd : γ k + (lam.1 k.succ - γ k) = lam.1 k.succ := Nat.add_sub_of_le hlt.le
        calc (ε + 1) ^ lam.1 k.succ / ε ^ lam.1 k.succ * ε ^ γ k * ε ^ (lam.1 k.succ - γ k)
            = (ε + 1) ^ lam.1 k.succ / ε ^ lam.1 k.succ *
                (ε ^ γ k * ε ^ (lam.1 k.succ - γ k)) := by ring
          _ = (ε + 1) ^ lam.1 k.succ / ε ^ lam.1 k.succ * ε ^ lam.1 k.succ := by
                rw [← pow_add, hadd]
          _ = (ε + 1) ^ lam.1 k.succ := div_mul_cancel₀ _ (pow_ne_zero _ hε)
      calc ((ε + 1) / ε) ^ lam.1 k.succ * ε ^ γ k * matEval (J0 n) f.1 * ε ^ (lam.1 k.succ - γ k)
          = (((ε + 1) / ε) ^ lam.1 k.succ * ε ^ γ k * ε ^ (lam.1 k.succ - γ k)) *
              matEval (J0 n) f.1 := by ring
        _ = (ε + 1) ^ lam.1 k.succ * matEval (J0 n) f.1 := by rw [hcancel]
    have h0 := hpoly_zero P Q heval
    have hpos : 0 < lam.1 k.succ - γ k := Nat.sub_pos_of_lt hlt
    simp only [P, Q, q0, jb, Polynomial.eval_add,
      qg, Polynomial.eval_one, xv, zero_pow hpos.ne',
      mul_zero, zero_add, one_pow, one_mul] at h0
    exact hJ0_ne h0.symm
  refine ⟨fun i => ⟨hge_lower i, hle_upper i⟩, ?_⟩
  omega

private lemma finrank_pos_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {S : Submodule ℂ E} [FiniteDimensional ℂ S] {x : S} (hx : x ≠ 0) :
    0 < Module.finrank ℂ S := by
  have : Nontrivial S := ⟨⟨x, 0, hx⟩⟩
  exact Module.finrank_pos

private lemma finrank_W_hw_of_interlaces {n : ℕ} (lam : Partition (n + 1)) (mu : Partition n)
    (hInt : Interlaces mu lam) :
    Module.finrank ℂ (W_hw lam mu.1 (partSum lam - partSum mu)) = 1 := by
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  let evJ0 : W_hw lam mu.1 (partSum lam - partSum mu) →ₗ[ℂ] ℂ :=
    { toFun := fun v => matEval (J0 n) v.1.1
      map_add' := fun x y => map_add _ _ _
      map_smul' := fun c x => map_smul _ _ _ }
  have hinj : qq evJ0 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact Subtype.ext (W_hw_eval_J0_eq_zero_imp_zero lam mu.1 _ v.2 hv)
  have hle : Module.finrank ℂ (W_hw lam mu.1 (partSum lam - partSum mu)) ≤ 1 := by
    calc Module.finrank ℂ (W_hw lam mu.1 (partSum lam - partSum mu))
        ≤ Module.finrank ℂ ℂ := LinearMap.finrank_le_finrank_of_injective hinj
      _ = 1 := Module.finrank_self ℂ
  let vF : V lam := ⟨F_branch lam mu, F_branch_mem_V lam mu hInt⟩
  have hvF_mem : vF ∈ W_hw lam mu.1 (partSum lam - partSum mu) :=
    ⟨fun U hU => F_branch_unitUpper_inv lam mu hU,
     fun t c => F_branch_diag_weight lam mu hInt t c⟩
  have hvF_ne : (⟨vF, hvF_mem⟩ : W_hw lam mu.1 (partSum lam - partSum mu)) ≠ 0 := by
    intro h0
    have hev := congrArg (fun x : W_hw lam mu.1 (partSum lam - partSum mu) => matEval (J0 n) x.1.1) h0
    change matEval (J0 n) (F_branch lam mu) = matEval (J0 n) (0 : MatPoly (n + 1)) at hev
    rw [matEval_J0_F_branch, map_zero] at hev
    exact one_ne_zero hev
  have hpos : 0 < Module.finrank ℂ (W_hw lam mu.1 (partSum lam - partSum mu)) :=
    finrank_pos_of_ne_zero hvF_ne
  exact le_antisymm hle hpos

/-! #### Prefix Column Weights, Unit-Lower Invariance, and Highest-Weight Isomorphism -/

private def prefixColDeg {n m : ℕ} (hn : n ≤ m) (s : Fin m × Fin m →₀ ℕ) : Fin n → ℕ :=
  fun j => colDegree s (Fin.castLE hn j)

private def prefixColWeightComp {n m : ℕ} (hn : n ≤ m) (w : Fin n → ℕ) (p : MatPoly m) :
    MatPoly m :=
  ∑ s ∈ p.support.filter (fun s => prefixColDeg hn s = w), z7 s (p.coeff s)

private lemma prefixColDeg_add {n m : ℕ} (hn : n ≤ m) (x y : Fin m × Fin m →₀ ℕ) :
    prefixColDeg hn (x + y) = prefixColDeg hn x + prefixColDeg hn y := by
  ext j; exact colDegree_add_apply x y (Fin.castLE hn j)

private lemma prefixColWeightComp_zero {n m : ℕ} (hn : n ≤ m) (w : Fin n → ℕ) :
    prefixColWeightComp hn w (0 : MatPoly m) = 0 := by
  simp [prefixColWeightComp]

private lemma prefixColWeightComp_coeff {n m : ℕ} (hn : n ≤ m) (w : Fin n → ℕ) (p : MatPoly m)
    (s : Fin m × Fin m →₀ ℕ) :
    z3 s (prefixColWeightComp hn w p) =
      if prefixColDeg hn s = w then z3 s p else 0 := by
  dsimp only [prefixColWeightComp]
  rw [zq]
  by_cases h : s ∈ p.support ∧ prefixColDeg hn s = w
  · have hmem : s ∈ p.support.filter (fun s' => prefixColDeg hn s' = w) :=
      z8.mpr h
    rw [zt s hmem]
    · rw [zl, if_pos rfl, if_pos h.2]
    · intro t _ hts; rw [zl, if_neg hts]
  · have h0 : ∑ x ∈ p.support.filter (fun s' => prefixColDeg hn s' = w),
        z3 s (z7 x (p.coeff x)) = 0 := by
      refine zh fun x hx => ?_
      rw [zl, if_neg]
      rintro rfl
      exact h (z8.mp hx)
    rw [h0]
    by_cases hdeg : prefixColDeg hn s = w
    · rw [if_pos hdeg]
      have hnot : s ∉ p.support := fun hs => h ⟨hs, hdeg⟩
      exact (zw.mp hnot).symm
    · rw [if_neg hdeg]

private lemma prefixColWeightComp_add {n m : ℕ} (hn : n ≤ m) (w : Fin n → ℕ) (p q : MatPoly m) :
    prefixColWeightComp hn w (p + q) =
      prefixColWeightComp hn w p + prefixColWeightComp hn w q := by
  apply zz; intro s
  simp only [MvPolynomial.coeff_add, prefixColWeightComp_coeff]
  split_ifs <;> simp

private lemma prefixColWeightComp_smul {n m : ℕ} (hn : n ≤ m) (w : Fin n → ℕ) (c : ℂ)
    (p : MatPoly m) :
    prefixColWeightComp hn w (c • p) = c • prefixColWeightComp hn w p := by
  apply zz; intro s
  simp only [zs, smul_eq_mul, prefixColWeightComp_coeff]
  split_ifs <;> simp

private def prefixColWeightCompLM {n m : ℕ} (hn : n ≤ m) (w : Fin n → ℕ) :
    MatPoly m →ₗ[ℂ] MatPoly m where
  toFun := prefixColWeightComp hn w
  map_add' := prefixColWeightComp_add hn w
  map_smul' := prefixColWeightComp_smul hn w

private lemma prefixColWeightComp_eq_self_of_hom {n m : ℕ} (hn : n ≤ m) (w : Fin n → ℕ)
    {p : MatPoly m} (hp : ∀ s ∈ p.support, prefixColDeg hn s = w) :
    prefixColWeightComp hn w p = p := by
  apply zz; intro s
  rw [prefixColWeightComp_coeff]
  by_cases hs : s ∈ p.support
  · rw [if_pos (hp s hs)]
  · have h0 : z3 s p = 0 := zw.mp hs
    rw [h0]; split_ifs <;> rfl

private lemma prefixColWeightComp_eq_zero_of_lt {n m : ℕ} (hn : n ≤ m) (w : Fin n → ℕ)
    {p : MatPoly m} (hp : ∀ s ∈ p.support, toLex (prefixColDeg hn s) < toLex w) :
    prefixColWeightComp hn w p = 0 := by
  apply zz; intro s
  rw [prefixColWeightComp_coeff, x8]
  by_cases hs : s ∈ p.support
  · have hne : prefixColDeg hn s ≠ w := fun heq => (lt_irrefl (toLex w)) (heq ▸ hp s hs)
    rw [if_neg hne]
  · rw [zw.mp hs]; split_ifs <;> rfl

private lemma toLex_add_lt_add_of_lt_of_le {n : ℕ} {a b c d : Fin n → ℕ}
    (h1 : toLex a < toLex b) (h2 : toLex c ≤ toLex d) :
    toLex (a + c) < toLex (b + d) := by
  obtain ⟨i, hi_eq, hi_lt⟩ := h1
  simp only [Pi.toLex_apply] at hi_eq hi_lt
  rcases eq_or_lt_of_le h2 with heq | ⟨j, hj_eq, hj_lt⟩
  · have hcd : c = d := toLex.injective heq
    subst hcd
    refine ⟨i, fun k hk => ?_, ?_⟩
    · simp only [Pi.toLex_apply, Pi.add_apply, hi_eq k hk]
    · simp only [Pi.toLex_apply, Pi.add_apply]; omega
  · simp only [Pi.toLex_apply] at hj_eq hj_lt
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨i, fun k hk => ?_, ?_⟩
      · simp only [Pi.toLex_apply, Pi.add_apply, hi_eq k hk, hj_eq k (lt_trans hk hij)]
      · simp only [Pi.toLex_apply, Pi.add_apply, hj_eq i hij]; omega
    · refine ⟨i, fun k hk => ?_, ?_⟩
      · simp only [Pi.toLex_apply, Pi.add_apply, hi_eq k hk, hj_eq k hk]
      · simp only [Pi.toLex_apply, Pi.add_apply]; omega
    · refine ⟨j, fun k hk => ?_, ?_⟩
      · simp only [Pi.toLex_apply, Pi.add_apply, hi_eq k (lt_trans hk hji), hj_eq k hk]
      · simp only [Pi.toLex_apply, Pi.add_apply, hi_eq j hji]; omega

private lemma toLex_add_le_add {n : ℕ} {a b c d : Fin n → ℕ}
    (h1 : toLex a ≤ toLex b) (h2 : toLex c ≤ toLex d) :
    toLex (a + c) ≤ toLex (b + d) := by
  rcases eq_or_lt_of_le h1 with h1e | h1l
  · rcases eq_or_lt_of_le h2 with h2e | h2l
    · rw [toLex.injective h1e, toLex.injective h2e]
    · rw [toLex.injective h1e]
      have hcomm : b + c = c + b := add_comm b c
      have hcomm2 : b + d = d + b := add_comm b d
      rw [hcomm, hcomm2]
      exact (toLex_add_lt_add_of_lt_of_le h2l le_rfl).le
  · exact (toLex_add_lt_add_of_lt_of_le h1l h2).le

private def elemLowerEmbed {n m : ℕ} (hn : n ≤ m) (i j : Fin n) (s : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  1 + zn fun a b => if a = Fin.castLE hn i ∧ b = Fin.castLE hn j then s else 0

private lemma elemLowerEmbed_X_eq {n m : ℕ} (hn : n ≤ m) {i j : Fin n} (hji : j < i) (s : ℂ)
    (ab : Fin m × Fin m) :
    matAct (elemLowerEmbed hn i j s) (za ab) =
      if ab.2 = Fin.castLE hn j then
        za ab + zg s * za (ab.1, Fin.castLE hn i)
      else za ab := by
  have hne : Fin.castLE hn j ≠ Fin.castLE hn i := fun h => hji.ne (Fin.castLE_injective hn h)
  simp only [matAct, zx, elemLowerEmbed, x6, z6]
  by_cases hbj : ab.2 = Fin.castLE hn j
  · rw [if_pos hbj, hbj]
    have hsub : ∀ k : Fin m, k ∉ ({Fin.castLE hn j, Fin.castLE hn i} : Finset (Fin m)) →
        za (ab.1, k) *
          zg ((1 : Matrix (Fin m) (Fin m) ℂ) k (Fin.castLE hn j) +
            if k = Fin.castLE hn i ∧ Fin.castLE hn j = Fin.castLE hn j then s else 0) = 0 := by
      intro k hk
      simp only [xj, zu, not_or] at hk
      simp [zc hk.1, hk.2]
    rw [← x7 (zy {Fin.castLE hn j, Fin.castLE hn i})
      (fun k _ hk => hsub k hk), qb hne]
    simp only [xg, zc hne.symm, hne, false_and,
      and_self, ↓reduceIte, add_zero, zero_add, map_one, mul_comm (za _)]
    have hab : (ab.1, Fin.castLE hn j) = ab := Prod.ext rfl hbj.symm
    rw [hab]; simp
  · rw [if_neg hbj, zd ab.2]
    · simp [hbj]
    · intro k _ hkb; simp [zc hkb, hbj]
    · intro h; exact absurd (z2 ab.2) h

private lemma elemLowerEmbed_monomial_lt {n m : ℕ} (hn : n ≤ m) {i j : Fin n} (hji : j < i)
    (s : ℂ) (f : Fin m × Fin m →₀ ℕ) :
    ∀ s' ∈ (matAct (elemLowerEmbed hn i j s) (z7 f (1 : ℂ)) -
      z7 f (1 : ℂ)).support,
      toLex (prefixColDeg hn s') < toLex (prefixColDeg hn f) := by
  induction f using Finsupp.induction with
  | zero =>
    intro s' hs'
    have h1 : matAct (elemLowerEmbed hn i j s) (z7 (0 : Fin m × Fin m →₀ ℕ) (1 : ℂ)) =
        z7 0 (1 : ℂ) := by
      rw [j0, map_one, map_one]
    rw [h1, sub_self, MvPolynomial.support_zero] at hs'
    exact absurd hs' (Finset.notMem_empty _)
  | single_add ab r f hab hr ih =>
    intro s' hs'
    let A0 : MatPoly m := (za ab) ^ r
    let A : MatPoly m := matAct (elemLowerEmbed hn i j s) A0
    let B0 : MatPoly m := z7 f (1 : ℂ)
    let B : MatPoly m := matAct (elemLowerEmbed hn i j s) B0
    have hsplit : matAct (elemLowerEmbed hn i j s) (z7 (Finsupp.single ab r + f) (1 : ℂ)) -
        z7 (Finsupp.single ab r + f) (1 : ℂ) =
        (A - A0) * B + A0 * (B - B0) := by
      have hm : z7 (Finsupp.single ab r + f) (1 : ℂ) = A0 * B0 := by
        dsimp only [A0, B0]; rw [x3, qf, one_mul]
      rw [hm, map_mul]; dsimp only [A, B]; ring
    rw [hsplit] at hs'
    have hB_le : ∀ b' ∈ B.support, toLex (prefixColDeg hn b') ≤ toLex (prefixColDeg hn f) := by
      intro b' hb'
      by_cases hbb : b' ∈ (B - B0).support
      · exact (ih b' hbb).le
      · have hceq : z3 b' B = z3 b' B0 := by
          have := zw.mp hbb
          rw [jj] at this
          exact sub_eq_zero.mp this
        have hb0 : b' ∈ B0.support := by
          rw [zp, ← hceq]
          exact zp.mp hb'
        have hbeq : b' = f := zu.mp (xu hb0)
        rw [hbeq]
    have hA_diff_lt : ∀ a' ∈ (A - A0).support,
        toLex (prefixColDeg hn a') < toLex (prefixColDeg hn (Finsupp.single ab r)) := by
      intro a' ha'
      dsimp only [A, A0] at ha'
      rw [map_pow, elemLowerEmbed_X_eq hn hji s ab] at ha'
      by_cases hbj : ab.2 = Fin.castLE hn j
      · rw [if_pos hbj, add_pow] at ha'
        have hsplit_sum : (∑ t ∈ Finset.range (r + 1),
            za ab ^ t * (zg s * za (ab.1, Fin.castLE hn i)) ^ (r - t) *
              (j2 r t : MatPoly m)) - za ab ^ r =
            ∑ t ∈ Finset.range r,
              za ab ^ t * (zg s * za (ab.1, Fin.castLE hn i)) ^ (r - t) *
                (j2 r t : MatPoly m) := by
          rw [Finset.sum_range_succ]; simp
        rw [hsplit_sum] at ha'
        obtain ⟨t, ht, ha't⟩ := qd.mp (q5 ha')
        have ht_lt : t < r := Finset.mem_range.mp ht
        have hterm : za ab ^ t *
              (zg s * za (ab.1, Fin.castLE hn i)) ^ (r - t) *
              (j2 r t : MatPoly m) =
            z7
              (Finsupp.single ab t + Finsupp.single (ab.1, Fin.castLE hn i) (r - t))
              (s ^ (r - t) * (j2 r t : ℂ)) := by
          rw [mul_pow, ← map_pow, x3, x3]
          have hnat : (j2 r t : MatPoly m) = zg (j2 r t : ℂ) := by simp
          rw [hnat, ← j0]
          simp only [qf, mul_one, one_mul, add_zero, zero_add]
        rw [hterm] at ha't
        have ha'eq : a' = Finsupp.single ab t + Finsupp.single (ab.1, Fin.castLE hn i) (r - t) :=
          zu.mp (xu ha't)
        subst ha'eq
        refine ⟨j, fun k hk => ?_, ?_⟩
        · have hkj : Fin.castLE hn k ≠ Fin.castLE hn j := fun h => hk.ne (Fin.castLE_injective hn h)
          have hki : Fin.castLE hn k ≠ Fin.castLE hn i := fun h =>
            (lt_trans hk hji).ne (Fin.castLE_injective hn h)
          simp only [Pi.toLex_apply, prefixColDeg, colDegree_add_apply, colDegree_single_apply,
            hbj, hkj, hki, ↓reduceIte, add_zero]
        · have hji' : Fin.castLE hn j ≠ Fin.castLE hn i := fun h => hji.ne (Fin.castLE_injective hn h)
          simp only [Pi.toLex_apply, prefixColDeg, colDegree_add_apply, colDegree_single_apply,
            hbj, hji', ↓reduceIte, add_zero]
          exact ht_lt
      · rw [if_neg hbj, sub_self, MvPolynomial.support_zero] at ha'
        exact absurd ha' (Finset.notMem_empty _)
    have hmem_add := MvPolynomial.support_add hs'
    rw [Finset.mem_union] at hmem_add
    rw [prefixColDeg_add]
    rcases hmem_add with h1 | h2
    · obtain ⟨a', ha', b', hb', rfl⟩ := Finset.mem_add.mp (k3 _ _ h1)
      rw [prefixColDeg_add]
      exact toLex_add_lt_add_of_lt_of_le (hA_diff_lt a' ha') (hB_le b' hb')
    · obtain ⟨a', ha', b', hb', rfl⟩ := Finset.mem_add.mp (k3 _ _ h2)
      rw [prefixColDeg_add]
      have ha'eq : a' = Finsupp.single ab r := by
        dsimp only [A0] at ha'
        rw [x3] at ha'
        exact zu.mp (xu ha')
      subst ha'eq
      have hcomm1 : prefixColDeg hn (Finsupp.single ab r) + prefixColDeg hn b' =
          prefixColDeg hn b' + prefixColDeg hn (Finsupp.single ab r) := add_comm _ _
      have hcomm2 : prefixColDeg hn (Finsupp.single ab r) + prefixColDeg hn f =
          prefixColDeg hn f + prefixColDeg hn (Finsupp.single ab r) := add_comm _ _
      rw [hcomm1, hcomm2]
      exact toLex_add_lt_add_of_lt_of_le (ih b' hb') le_rfl

private lemma elemLowerEmbed_prefixColWeightComp {n m : ℕ} (hn : n ≤ m) {i j : Fin n}
    (hji : j < i) (s : ℂ) (γ : Fin n → ℕ) (p : MatPoly m)
    (hp : ∀ f ∈ p.support, toLex (prefixColDeg hn f) ≤ toLex γ) :
    (∀ f' ∈ (matAct (elemLowerEmbed hn i j s) p).support, toLex (prefixColDeg hn f') ≤ toLex γ) ∧
    prefixColWeightComp hn γ (matAct (elemLowerEmbed hn i j s) p) = prefixColWeightComp hn γ p := by
  have hdiff_lt : ∀ f' ∈ (matAct (elemLowerEmbed hn i j s) p - p).support,
      toLex (prefixColDeg hn f') < toLex γ := by
    intro f' hf'
    have hsum : matAct (elemLowerEmbed hn i j s) p - p =
        ∑ f ∈ p.support, p.coeff f •
          (matAct (elemLowerEmbed hn i j s) (z7 f (1 : ℂ)) -
            z7 f (1 : ℂ)) := by
      conv_lhs => rw [p.as_sum, map_sum, ← ka]
      refine z4 rfl fun f _ => ?_
      have hm : z7 f (p.coeff f) = p.coeff f • z7 f (1 : ℂ) := by
        rw [j5, smul_eq_mul, mul_one]
      rw [hm, map_smul, smul_sub]
    rw [hsum] at hf'
    obtain ⟨f, hf, hf'in⟩ := qd.mp (q5 hf')
    have hlt := elemLowerEmbed_monomial_lt hn hji s f f' (jz hf'in)
    exact lt_of_lt_of_le hlt (hp f hf)
  refine ⟨fun f' hf' => ?_, ?_⟩
  · by_cases hmem : f' ∈ (matAct (elemLowerEmbed hn i j s) p - p).support
    · exact (hdiff_lt f' hmem).le
    · have hceq : z3 f' (matAct (elemLowerEmbed hn i j s) p) = z3 f' p :=
        sub_eq_zero.mp (by simpa [jj] using zw.mp hmem)
      have hf'p : f' ∈ p.support := by
        rw [zp, ← hceq]; exact zp.mp hf'
      exact hp f' hf'p
  · have hsub0 : prefixColWeightComp hn γ (matAct (elemLowerEmbed hn i j s) p - p) = 0 :=
      prefixColWeightComp_eq_zero_of_lt hn γ hdiff_lt
    have hlin : prefixColWeightComp hn γ (matAct (elemLowerEmbed hn i j s) p) -
        prefixColWeightComp hn γ p = 0 := by
      change prefixColWeightCompLM hn γ (matAct (elemLowerEmbed hn i j s) p) -
        prefixColWeightCompLM hn γ p = 0
      rw [← map_sub (prefixColWeightCompLM hn γ)]
      exact hsub0
    exact sub_eq_zero.mp hlin

private lemma unitLower_induction {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ → Prop)
    (h1 : P 1)
    (hstep : ∀ (i j : Fin n), j < i → ∀ (s : ℂ) (L : Matrix (Fin n) (Fin n) ℂ),
      IsUnitLowerTri L → P L → P (L * (elemUpper j i s)ᵀ)) :
    ∀ L : Matrix (Fin n) (Fin n) ℂ, IsUnitLowerTri L → P L := by
  intro L hL
  have hU : IsUnitUpperTri Lᵀ := (isUnitLowerTri_iff_transpose L).mp hL
  have hP := unitUpper_induction (fun U => P Uᵀ) (by simpa using h1)
    (fun j i hji s U hUtri hPU => by
      rw [jn]
      exact hstep i j hji s Uᵀ ((isUnitLowerTri_iff_transpose Uᵀ).mpr (by simpa using hUtri)) hPU)
    Lᵀ hU
  simpa using hP

private lemma unitLower_colWeightComp_eq_self {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ)
    (hL : IsUnitLowerTri L) (γ : Fin n → ℕ) (p : MatPoly n)
    (hp : ∀ f ∈ p.support, toLex (colDegree f) ≤ toLex γ) :
    colWeightComp γ (matAct L p) = colWeightComp γ p := by
  have heq_deg : prefixColDeg (le_refl n) = colDegree := by ext s j; rfl
  have heq_comp : ∀ q, prefixColWeightComp (le_refl n) γ q = colWeightComp γ q := by
    intro q; simp [prefixColWeightComp, colWeightComp, heq_deg]
  have hmain : ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnitLowerTri M →
      ∀ q : MatPoly n, (∀ f ∈ q.support, toLex (prefixColDeg (le_refl n) f) ≤ toLex γ) →
        (∀ f' ∈ (matAct M q).support, toLex (prefixColDeg (le_refl n) f') ≤ toLex γ) ∧
        prefixColWeightComp (le_refl n) γ (matAct M q) = prefixColWeightComp (le_refl n) γ q := by
    refine unitLower_induction _ (fun q hq => by rw [matAct_one]; exact ⟨hq, rfl⟩)
      (fun i j hji s M _ ihM q hq => ?_)
    have helem : (elemUpper j i s)ᵀ = elemLowerEmbed (le_refl n) i j s := by
      ext a b
      simp only [qt, elemUpper, elemLowerEmbed, x6,
        z6, Fin.castLE_refl]
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) b a = (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
        by_cases h : a = b
        · subst h; simp
        · simp [zc h, zc (Ne.symm h)]
      simp only [h1, and_comm]
    rw [matAct_mul, helem]
    obtain ⟨h1, h2⟩ := elemLowerEmbed_prefixColWeightComp (le_refl n) hji s γ q hq
    obtain ⟨h3, h4⟩ := ihM _ h1
    exact ⟨h3, h4.trans h2⟩
  have hres := (hmain L hL p (by simpa [heq_deg] using hp)).2
  simpa [heq_comp] using hres

private lemma unitLower_blockDiag_prefixColWeightComp_eq_self {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℂ) (hL : IsUnitLowerTri L) (γ : Fin n → ℕ) (p : MatPoly (n + 1))
    (hp : ∀ f ∈ p.support, toLex (prefixColDeg (zv n) f) ≤ toLex γ) :
    prefixColWeightComp (zv n) γ (matAct (blockDiag L 1) p) =
      prefixColWeightComp (zv n) γ p := by
  have hmain : ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnitLowerTri M →
      ∀ q : MatPoly (n + 1),
        (∀ f ∈ q.support, toLex (prefixColDeg (zv n) f) ≤ toLex γ) →
        (∀ f' ∈ (matAct (blockDiag M 1) q).support,
          toLex (prefixColDeg (zv n) f') ≤ toLex γ) ∧
        prefixColWeightComp (zv n) γ (matAct (blockDiag M 1) q) =
          prefixColWeightComp (zv n) γ q := by
    refine unitLower_induction _
      (fun q hq => by rw [blockDiag_one, matAct_one]; exact ⟨hq, rfl⟩)
      (fun i j hji s M _ ihM q hq => ?_)
    have hsplit : blockDiag (M * (elemUpper j i s)ᵀ) 1 =
        blockDiag M 1 * elemLowerEmbed (zv n) i j s := by
      have helem : blockDiag ((elemUpper j i s)ᵀ) 1 = elemLowerEmbed (zv n) i j s := by
        have hci : Fin.castLE (zv n) i = i.castSucc := rfl
        have hcj : Fin.castLE (zv n) j = j.castSucc := rfl
        ext a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp [blockDiag, elemLowerEmbed, hci, (Fin.castSucc_lt_last i).ne']
          · simp [blockDiag, elemLowerEmbed, hci, zc (Fin.castSucc_lt_last b').ne',
              (Fin.castSucc_lt_last i).ne']
        · refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp [blockDiag, elemLowerEmbed, hcj, zc (Fin.castSucc_lt_last a').ne,
              (Fin.castSucc_lt_last j).ne']
          · simp only [blockDiag_castSucc_castSucc, qt, elemUpper,
              elemLowerEmbed, x6, z6, hci, hcj]
            have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) b' a' =
                (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a'.castSucc b'.castSucc := by
              by_cases h : a' = b'
              · subst h; simp
              · simp [zc (Ne.symm h),
                  zc (fun he => h (Fin.castSucc_injective n he))]
            have h2 : (b' = j ∧ a' = i) ↔ (a'.castSucc = i.castSucc ∧ b'.castSucc = j.castSucc) := by
              rw [Fin.castSucc_inj, Fin.castSucc_inj, and_comm]
            simp only [h1, h2]
      rw [← helem, blockDiag_mul, mul_one]
    rw [hsplit, matAct_mul]
    obtain ⟨h1, h2⟩ := elemLowerEmbed_prefixColWeightComp (zv n) hji s γ q hq
    obtain ⟨h3, h4⟩ := ihM _ h1
    exact ⟨h3, h4.trans h2⟩
  exact (hmain L hL p hp).2

private lemma prefixColWeightComp_ldu_ratio {n : ℕ} (mu : Partition n) (w : MatPoly (n + 1))
    (hwU : ∀ U : Matrix (Fin n) (Fin n) ℂ, IsUnitUpperTri U → matAct (blockDiag U 1) w = w)
    (hwD : ∀ t : Fin n → ℂ, matAct (blockDiag (z1 t) 1) w =
      (∏ i : Fin n, t i ^ mu.1 i) • w)
    (hw_supp : ∀ s ∈ w.support, prefixColDeg (zv n) s = mu.1)
    (g : Matrix (Fin n) (Fin n) ℂ) :
    matEval (J0 n) (prefixColWeightComp (zv n) mu.1 (matAct (blockDiag g 1) w)) =
      matEval (J0 n) w * matEval 1 (colWeightComp mu.1 (matAct g (hwPoly mu))) := by
  -- Both sides are polynomials in `g : Matrix (Fin n) (Fin n) ℂ`!
  let φL : MatPoly (n + 1) →ₗ[ℂ] ℂ :=
    (matEval (J0 n)).toLinearMap.comp (prefixColWeightCompLM (zv n) mu.1)
  obtain ⟨qL_big, hqL_big⟩ := matAct_eval_is_poly w φL
  let qL : MatPoly n :=
    zk (fun ab : Fin (n + 1) × Fin (n + 1) =>
      Fin.lastCases
        (Fin.lastCases (1 : MatPoly n) (fun _ => 0) ab.2)
        (fun a' => Fin.lastCases 0 (fun b' => za (a', b')) ab.2) ab.1) qL_big
  have hqL : ∀ h : Matrix (Fin n) (Fin n) ℂ,
      matEval (J0 n) (prefixColWeightComp (zv n) mu.1 (matAct (blockDiag h 1) w)) =
        matEval h qL := by
    intro h
    change φL (matAct (blockDiag h 1) w) = matEval h qL
    rw [hqL_big (blockDiag h 1)]
    dsimp only [qL, matEval]
    rw [← AlgHom.comp_apply]
    congr 1; ext ab
    simp only [AlgHom.comp_apply, zx]
    refine Fin.lastCases ?_ (fun a' => ?_) ab.1
    · refine Fin.lastCases ?_ (fun b' => ?_) ab.2 <;> simp [blockDiag]
    · refine Fin.lastCases ?_ (fun b' => ?_) ab.2 <;> simp [blockDiag]
  let φR : MatPoly n →ₗ[ℂ] ℂ :=
    (matEval (1 : Matrix (Fin n) (Fin n) ℂ)).toLinearMap.comp (prefixColWeightCompLM (le_refl n) mu.1)
  obtain ⟨qR0, hqR0⟩ := matAct_eval_is_poly (hwPoly mu) φR
  let qR : MatPoly n := zg (matEval (J0 n) w) * qR0
  have hqR : ∀ h : Matrix (Fin n) (Fin n) ℂ,
      matEval (J0 n) w * matEval 1 (colWeightComp mu.1 (matAct h (hwPoly mu))) = matEval h qR := by
    intro h
    have heq_deg : prefixColDeg (le_refl n) = colDegree := by ext s j; rfl
    have heq_comp : prefixColWeightComp (le_refl n) mu.1 (matAct h (hwPoly mu)) =
        colWeightComp mu.1 (matAct h (hwPoly mu)) := by
      simp [prefixColWeightComp, colWeightComp, heq_deg]
    have h1 := hqR0 h
    change matEval 1 (prefixColWeightComp (le_refl n) mu.1 (matAct h (hwPoly mu))) = matEval h qR0 at h1
    rw [heq_comp] at h1
    dsimp only [qR]; rw [map_mul, ← h1]
    simp [matEval]
  suffices hdiff : qL - qR = 0 by
    have hEq := sub_eq_zero.mp hdiff
    rw [hqL g, hqR g, hEq]
  let qdet : MatPoly n := ∏ k : Fin n, leadingMinorPoly k
  have hqdet_ne : qdet ≠ 0 := by
    intro h0
    have h1 := congrArg (matEval (1 : Matrix (Fin n) (Fin n) ℂ)) h0
    rw [map_zero, map_prod] at h1
    have h2 : (∏ k : Fin n, matEval (1 : Matrix (Fin n) (Fin n) ℂ) (leadingMinorPoly k)) = 1 :=
      xa fun k _ => by rw [matEval_leadingMinorPoly, leadingMinor_one]
    rw [h2] at h1; exact one_ne_zero h1
  apply mvPoly_eq_zero_of_eval_ne_zero (qL - qR) qdet hqdet_ne
  intro x hqx
  let h : Matrix (Fin n) (Fin n) ℂ := zn fun a b => x (a, b)
  have hminors : ∀ k : Fin n, leadingMinor k h ≠ 0 := by
    intro k hk
    apply hqx
    change matEval h qdet = 0
    dsimp only [qdet]; rw [map_prod]
    exact qn (z2 k) (by rw [matEval_leadingMinorPoly]; exact hk)
  obtain ⟨L, U, d, hLtri, hUtri, _, hheq⟩ := exists_ldu_decomp n h hminors
  change matEval h (qL - qR) = 0
  rw [map_sub, ← hqL h, ← hqR h, hheq]
  have hblk : blockDiag (L * z1 d * U) 1 =
      blockDiag L 1 * blockDiag (z1 d) 1 * blockDiag U 1 := by
    rw [blockDiag_mul, blockDiag_mul, mul_one, mul_one]
  rw [hblk, matAct_mul, matAct_mul, hwU U hUtri, hwD d, map_smul, prefixColWeightComp_smul,
    unitLower_blockDiag_prefixColWeightComp_eq_self L hLtri mu.1 w (fun s hs => by rw [hw_supp s hs]),
    prefixColWeightComp_eq_self_of_hom (zv n) mu.1 hw_supp, map_smul, smul_eq_mul]
  have hhwU : matAct U (hwPoly mu) = hwPoly mu := by
    apply matPoly_ext_eval; intro Y
    rw [matEval_matAct]; exact matEval_hwPoly_mul_unitUpper_right mu Y U hUtri
  have hhwD : matAct (z1 d) (hwPoly mu) = (∏ i : Fin n, d i ^ mu.1 i) • hwPoly mu := by
    apply matPoly_ext_eval; intro Y
    rw [matEval_matAct, map_smul, smul_eq_mul]
    exact matEval_hwPoly_mul_diagonal_right mu Y d
  have hhw_supp : ∀ s ∈ (hwPoly mu).support, colDegree s = mu.1 := by
    intro s hs
    exact colDegree_eq_of_diagonal_weight (fun t => by
      apply matPoly_ext_eval; intro Y
      rw [matEval_matAct, map_smul, smul_eq_mul]
      exact matEval_hwPoly_mul_diagonal_right mu Y t) hs
  rw [matAct_mul, matAct_mul, hhwU, hhwD, map_smul]
  have hcw_sm : colWeightComp mu.1 ((∏ i : Fin n, d i ^ mu.1 i) • matAct L (hwPoly mu)) =
      (∏ i : Fin n, d i ^ mu.1 i) • colWeightComp mu.1 (matAct L (hwPoly mu)) :=
    prefixColWeightComp_smul (le_refl n) mu.1 _ _
  rw [hcw_sm, unitLower_colWeightComp_eq_self L hLtri mu.1 (hwPoly mu)
    (fun s hs => by rw [hhw_supp s hs])]
  have hcw_self : colWeightComp mu.1 (hwPoly mu) = hwPoly mu :=
    prefixColWeightComp_eq_self_of_hom (le_refl n) mu.1 hhw_supp
  rw [hcw_self, map_smul, smul_eq_mul, matEval_hwPoly_one, mul_one]
  ring

/-! #### Irreducibility of `V mu`, Block-Unitary Complements, and Highest-Weight Isomorphism -/

private lemma V_is_irred {n : ℕ} (mu : Partition n) (S : Submodule ℂ (V mu))
    (hS : ∀ U : Unitary n, ∀ v ∈ S, rho mu U.val v ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have : FiniteDimensional ℂ (V mu) := finiteDimensional_V mu
  let _ : MeasurableSpace (Unitary n) := borel (Unitary n)
  have : BorelSpace (Unitary n) := ⟨rfl⟩
  let μ := compactHaarProb n
  have : μ.IsMulLeftInvariant := compactHaarProb_isMulLeftInvariant n
  have : IsProbabilityMeasure μ := compactHaarProb_isProb n
  obtain ⟨T, hT_inv, hcompl⟩ :=
    exists_unitary_compl μ (fun U v hv => matAct_mem_V mu U.val hv) S hS
  let P : V mu →ₗ[ℂ] V mu := S.subtype.comp (S.projectionOnto T hcompl)
  have hP_comm : ∀ U : Unitary n, P.comp (rho mu U.val) = (rho mu U.val).comp P := by
    intro U
    apply LinearMap.ext; intro v
    have hsplit : v = P v + (v - P v) := by abel
    have hPv_S : P v ∈ S := (S.projectionOnto T hcompl v).2
    have hv_T : v - P v ∈ T := by
      have hproj0 : S.projectionOnto T hcompl (v - P v) = 0 := by
        rw [map_sub]
        have h1 : S.projectionOnto T hcompl (P v) = S.projectionOnto T hcompl v :=
          Submodule.projectionOnto_apply_left hcompl (S.projectionOnto T hcompl v)
        rw [h1, sub_self]
      exact (Submodule.projectionOnto_apply_eq_zero_iff hcompl).mp hproj0
    have h1 : rho mu U.val (P v) ∈ S := hS U (P v) hPv_S
    have h2 : rho mu U.val (v - P v) ∈ T := hT_inv U (v - P v) hv_T
    change P (rho mu U.val v) = rho mu U.val (P v)
    conv_lhs => rw [hsplit, map_add, map_add]
    have hP1 : P (rho mu U.val (P v)) = rho mu U.val (P v) :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨rho mu U.val (P v), h1⟩)
    have hP2 : P (rho mu U.val (v - P v)) = 0 :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_right hcompl ⟨rho mu U.val (v - P v), h2⟩)
    rw [hP1, hP2, add_zero]
  obtain ⟨c, hc⟩ := rho_irreducible mu P hP_comm
  by_cases hc0 : c = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro v hvS
    have h1 : P v = v := by
      dsimp only [P]
      simpa using congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨v, hvS⟩)
    have h2 : P v = 0 := by rw [hc, hc0]; simp
    exact h1.symm.trans h2
  · right
    rw [eq_top_iff]
    intro v _
    have hv : c • v = P v := by rw [hc]; rfl
    have hcv_S : c • v ∈ S := by rw [hv]; exact (S.projectionOnto T hcompl v).2
    have : c⁻¹ • (c • v) ∈ S := S.smul_mem c⁻¹ hcv_S
    simpa [smul_smul, inv_mul_cancel₀ hc0] using this

private lemma exists_blockUnitary_compl {n : ℕ}
    {W : Submodule ℂ (MatPoly (n + 1))} [FiniteDimensional ℂ W]
    (hW : ∀ U : Unitary n, ∀ v ∈ W, matAct (blockDiag U.val 1) v ∈ W)
    (S : Submodule ℂ W)
    (hS : ∀ U : Unitary n, ∀ v ∈ S,
      (⟨matAct (blockDiag U.val 1) v.1, hW U v.1 v.2⟩ : W) ∈ S) :
    ∃ T : Submodule ℂ W,
      (∀ U : Unitary n, ∀ v ∈ T,
        (⟨matAct (blockDiag U.val 1) v.1, hW U v.1 v.2⟩ : W) ∈ T) ∧
      IsCompl S T := by
  let _ : MeasurableSpace (Unitary n) := borel (Unitary n)
  have : BorelSpace (Unitary n) := ⟨rfl⟩
  have : CompactSpace (Unitary n) := compactSpace_unitary n
  have : SecondCountableTopology (Unitary n) := secondCountable_unitary n
  let μ := compactHaarProb n
  have : μ.IsMulLeftInvariant := compactHaarProb_isMulLeftInvariant n
  have : IsProbabilityMeasure μ := compactHaarProb_isProb n
  let b := Module.finBasis ℂ W
  let act (U : Unitary n) (v : W) : W := ⟨matAct (blockDiag U.val 1) v.1, hW U v.1 v.2⟩
  have hact_cont : ∀ (v : W) (i : Fin (Module.finrank ℂ W)),
      Continuous (fun U : Unitary n => b.repr (act U v) i) := by
    intro v i
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let projW : MatPoly (n + 1) →ₗ[ℂ] W := W.projectionOnto W' hcompl
    let φ : MatPoly (n + 1) →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((b.repr.toLinearMap).comp projW)
    obtain ⟨q, hq⟩ := matAct_eval_is_poly v.1 φ
    have heq : (fun U : Unitary n => b.repr (act U v) i) =
        (fun U : Unitary n => matEval (blockDiag U.val 1) q) := by
      ext U
      rw [← hq (blockDiag U.val 1)]
      have hp : projW (matAct (blockDiag U.val 1) v.1) = act U v :=
        Submodule.projectionOnto_apply_left hcompl (act U v)
      simp [φ, hp]
    rw [heq]
    exact (poly_func_continuous q).comp (blockDiag_continuous.comp continuous_subtype_val)
  let B0 (u v : W) : ℂ := ∑ i, star (b.repr u i) * b.repr v i
  let B (u v : W) : ℂ := ∫ U, B0 (act U u) (act U v) ∂μ
  have hB0_cont : ∀ u v : W, Continuous (fun U : Unitary n => B0 (act U u) (act U v)) := by
    intro u v
    refine continuous_finsetSum _ fun i _ =>
      (continuous_star.comp (hact_cont u i)).mul (hact_cont v i)
  have hB_add_r : ∀ u v₁ v₂ : W, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    intro u v₁ v₂; dsimp only [B]
    have hfun : (fun U => B0 (act U u) (act U (v₁ + v₂))) =
        (fun U => B0 (act U u) (act U v₁) + B0 (act U u) (act U v₂)) := by
      ext U
      have hadd : act U (v₁ + v₂) = act U v₁ + act U v₂ := by apply Subtype.ext; exact map_add _ _ _
      rw [hadd]; simp only [B0, map_add, Finsupp.add_apply, mul_add, x4]
    rw [hfun, integral_add (continuous_integrable (hB0_cont u v₁))
      (continuous_integrable (hB0_cont u v₂))]
  have hB_smul_r : ∀ (u v : W) (c : ℂ), B u (c • v) = c * B u v := by
    intro u v c; dsimp only [B]
    have hfun : (fun U => B0 (act U u) (act U (c • v))) =
        (fun U => c • B0 (act U u) (act U v)) := by
      ext U
      have hsm : act U (c • v) = c • act U v := by apply Subtype.ext; exact map_smul _ _ _
      rw [hsm]; simp only [B0, map_smul, Finsupp.smul_apply, smul_eq_mul, xo]
      refine z4 rfl fun i _ => by ring
    rw [hfun, integral_smul, smul_eq_mul]
  have hB_add_l : ∀ u₁ u₂ v : W, B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    intro u₁ u₂ v; dsimp only [B]
    have hfun : (fun U => B0 (act U (u₁ + u₂)) (act U v)) =
        (fun U => B0 (act U u₁) (act U v) + B0 (act U u₂) (act U v)) := by
      ext U
      have hadd : act U (u₁ + u₂) = act U u₁ + act U u₂ := by apply Subtype.ext; exact map_add _ _ _
      rw [hadd]; simp only [B0, map_add, Finsupp.add_apply, star_add, add_mul, x4]
    rw [hfun, integral_add (continuous_integrable (hB0_cont u₁ v))
      (continuous_integrable (hB0_cont u₂ v))]
  have hB_smul_l : ∀ (u v : W) (c : ℂ), B (c • u) v = star c * B u v := by
    intro u v c; dsimp only [B]
    have hfun : (fun U => B0 (act U (c • u)) (act U v)) =
        (fun U => star c • B0 (act U u) (act U v)) := by
      ext U
      have hsm : act U (c • u) = c • act U u := by apply Subtype.ext; exact map_smul _ _ _
      rw [hsm]; simp only [B0, map_smul, Finsupp.smul_apply, smul_eq_mul, star_mul', xo]
      refine z4 rfl fun i _ => by ring
    rw [hfun, integral_smul, smul_eq_mul]
  have hB_inv : ∀ (g : Unitary n) (u v : W), B (act g u) (act g v) = B u v := by
    intro g u v; dsimp only [B]
    have hfun : (fun U => B0 (act U (act g u)) (act U (act g v))) =
        (fun U => B0 (act (U * g) u) (act (U * g) v)) := by
      ext U
      have hu : act U (act g u) = act (U * g) u := by
        apply Subtype.ext
        change matAct (blockDiag U.val 1) (matAct (blockDiag g.val 1) u.1) =
          matAct (blockDiag (U.val * g.val) 1) u.1
        rw [← matAct_mul, blockDiag_mul, mul_one]
      have hv : act U (act g v) = act (U * g) v := by
        apply Subtype.ext
        change matAct (blockDiag U.val 1) (matAct (blockDiag g.val 1) v.1) =
          matAct (blockDiag (U.val * g.val) 1) v.1
        rw [← matAct_mul, blockDiag_mul, mul_one]
      rw [hu, hv]
    rw [hfun]
    exact compact_haar_integral_mul_right μ (fun U => B0 (act U u) (act U v)) (hB0_cont u v) g
  have hB_pos : ∀ u : W, u ≠ 0 → 0 < (B u u).re := by
    intro u hu; dsimp only [B]
    have hre : (∫ U, B0 (act U u) (act U u) ∂μ).re = ∫ U, (B0 (act U u) (act U u)).re ∂μ :=
      (jl.integral_comp_comm (continuous_integrable (hB0_cont u u))).symm
    rw [hre]
    have hpoint : ∀ U : Unitary n, 0 < (B0 (act U u) (act U u)).re := by
      intro U
      have hne : act U u ≠ 0 := by
        intro h0; apply hu
        have h1 : act U⁻¹ (act U u) = u := by
          apply Subtype.ext
          change matAct (blockDiag U⁻¹.val 1) (matAct (blockDiag U.val 1) u.1) = u.1
          rw [← matAct_mul, blockDiag_mul, mul_one]
          have hmul : U⁻¹.val * U.val = 1 := by simp
          rw [hmul, blockDiag_one, matAct_one]
        rw [h0] at h1
        have hact0 : act U⁻¹ 0 = 0 := by apply Subtype.ext; exact map_zero _
        rw [hact0] at h1; exact h1.symm
      have hrepr : b.repr (act U u) ≠ 0 := fun h0 => hne (b.repr.injective (by simp [h0]))
      obtain ⟨i, hi⟩ : ∃ i, b.repr (act U u) i ≠ 0 := by
        by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
      have hsum : (B0 (act U u) (act U u)).re = ∑ j, ‖b.repr (act U u) j‖ ^ 2 := by
        simp only [B0, jw]
        refine z4 rfl fun j _ => ?_
        rw [xf, k2, ← qs, qh]
      rw [hsum]
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
        (q9 (fun j _ => sq_nonneg ‖b.repr (act U u) j‖) (z2 i))
    have hcont_re : Continuous (fun U : Unitary n => (B0 (act U u) (act U u)).re) :=
      qe.comp (hB0_cont u u)
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_re.continuousOn
    have hint_le : ∫ _ : Unitary n, (B0 (act U0 u) (act U0 u)).re ∂μ ≤
        ∫ U, (B0 (act U u) (act U u)).re ∂μ :=
      integral_mono (integrable_const _) (continuous_integrable hcont_re)
        (fun U => hU0 (Set.mem_univ U))
    have hint_c : ∫ _ : Unitary n, (B0 (act U0 u) (act U0 u)).re ∂μ =
        (B0 (act U0 u) (act U0 u)).re := by simp
    linarith [hpoint U0]
  have : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  let eS := Module.finBasis ℂ S
  let Φ : W →ₗ[ℂ] (Fin (Module.finrank ℂ S) → ℂ) :=
    { toFun := fun v k => B (eS k).1 v
      map_add' := fun v₁ v₂ => by ext k; exact hB_add_r (eS k).1 v₁ v₂
      map_smul' := fun c v => by ext k; exact hB_smul_r (eS k).1 v c }
  let T : Submodule ℂ W := LinearMap.ker Φ
  have hT_iff : ∀ v : W, v ∈ T ↔ ∀ s : S, B s.1 v = 0 := by
    intro v; constructor
    · intro hv s
      have hval : s.1 = ∑ k, eS.repr s k • (eS k).1 := by
        have h1 := congrArg Subtype.val (eS.sum_repr s).symm
        rw [AddSubmonoidClass.coe_finsetSum] at h1; exact h1
      rw [hval]
      have hsum : ∀ (F : Finset (Fin (Module.finrank ℂ S))) (f : Fin (Module.finrank ℂ S) → W),
          B (∑ k ∈ F, f k) v = ∑ k ∈ F, B (f k) v := by
        intro F f
        induction F using qo with
        | empty =>
          have h0 : B 0 v = 0 := by simpa using hB_smul_l 0 v 0
          simpa using h0
        | insert a F ha ih => rw [xi ha, hB_add_l, ih, xi ha]
      rw [hsum]
      refine zh fun k _ => ?_
      have hk : B (eS k).1 v = 0 := congrFun (LinearMap.mem_ker.mp hv) k
      rw [hB_smul_l, hk, mul_zero]
    · intro hv; rw [LinearMap.mem_ker]; ext k; exact hv (eS k)
  have hT_inv : ∀ U : Unitary n, ∀ v ∈ T, act U v ∈ T := by
    intro U v hv
    rw [hT_iff] at hv ⊢
    intro s
    have hact_cancel : act U (act U⁻¹ s.1) = s.1 := by
      apply Subtype.ext
      change matAct (blockDiag U.val 1) (matAct (blockDiag U⁻¹.val 1) s.1.1) = s.1.1
      rw [← matAct_mul, blockDiag_mul, mul_one]
      have hmul : U.val * U⁻¹.val = 1 := by simp
      rw [hmul, blockDiag_one, matAct_one]
    calc B s.1 (act U v) = B (act U (act U⁻¹ s.1)) (act U v) := by rw [hact_cancel]
      _ = B (act U⁻¹ s.1) v := hB_inv U (act U⁻¹ s.1) v
      _ = 0 := hv ⟨act U⁻¹ s.1, hS U⁻¹ s.1 s.2⟩
  have hdisj : Disjoint S T := by
    rw [Submodule.disjoint_def]
    intro v hvS hvT
    have h0 : B v v = 0 := (hT_iff v).mp hvT ⟨v, hvS⟩
    by_contra hne
    have hpos := hB_pos v hne
    rw [h0, ke] at hpos; exact lt_irrefl 0 hpos
  have hcodisj : Codisjoint S T := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hrank_add := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hrank_add
    have hnull := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange_le : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ S := by
      calc Module.finrank ℂ (LinearMap.range Φ)
          ≤ Module.finrank ℂ (Fin (Module.finrank ℂ S) → ℂ) := Submodule.finrank_le _
        _ = Module.finrank ℂ S := by simp
    have hle_top : Module.finrank ℂ ↥(S ⊔ T) ≤ Module.finrank ℂ W := Submodule.finrank_le (S ⊔ T)
    have hT_eq : Module.finrank ℂ T = Module.finrank ℂ (LinearMap.ker Φ) := rfl
    omega
  exact ⟨T, hT_inv, ⟨hdisj, hcodisj⟩⟩

private lemma submodule_blockMatAct_inv_of_unitary {n : ℕ} (W : Submodule ℂ (MatPoly (n + 1)))
    (hU : ∀ U : Unitary n, ∀ v ∈ W, matAct (blockDiag U.val 1) v ∈ W) :
    ∀ g : Matrix (Fin n) (Fin n) ℂ, ∀ v ∈ W, matAct (blockDiag g 1) v ∈ W := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let projW' : MatPoly (n + 1) →ₗ[ℂ] W' := W'.projectionOnto W hcompl.symm
  intro g v hv
  have h0 : projW' (matAct (blockDiag g 1) v) = 0 := by
    apply Subtype.ext; apply zz; intro s
    let φ : MatPoly (n + 1) →ₗ[ℂ] ℂ := (q1 ℂ s).comp (W'.subtype.comp projW')
    obtain ⟨qBig, hqBig⟩ := matAct_eval_is_poly v φ
    let q : MatPoly n :=
      zk (fun ab : Fin (n + 1) × Fin (n + 1) =>
        Fin.lastCases
          (Fin.lastCases (1 : MatPoly n) (fun _ => 0) ab.2)
          (fun a' => Fin.lastCases 0 (fun b' => za (a', b')) ab.2) ab.1) qBig
    have hq : ∀ h : Matrix (Fin n) (Fin n) ℂ, φ (matAct (blockDiag h 1) v) = matEval h q := by
      intro h; rw [hqBig (blockDiag h 1)]
      dsimp only [q, matEval]; rw [← AlgHom.comp_apply]; congr 1; ext ab
      simp only [AlgHom.comp_apply, zx]
      refine Fin.lastCases ?_ (fun a' => ?_) ab.1
      · refine Fin.lastCases ?_ (fun b' => ?_) ab.2 <;> simp [blockDiag]
      · refine Fin.lastCases ?_ (fun b' => ?_) ab.2 <;> simp [blockDiag]
    have hq0 : q = 0 := by
      apply matPoly_eq_zero_of_eval_unitary; intro U
      rw [← hq U.val]
      have hzero : projW' (matAct (blockDiag U.val 1) v) = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨_, hU U v hv⟩
      simp [φ, hzero]
    have hg : φ (matAct (blockDiag g 1) v) = 0 := by rw [hq g, hq0, map_zero]
    simpa [φ] using hg
  exact (Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm).mp h0

private lemma block_elemUpper_eq_self_of_max {n : ℕ} {S : Submodule ℂ (MatPoly (n + 1))}
    (hS : ∀ g : Matrix (Fin n) (Fin n) ℂ, ∀ v ∈ S, matAct (blockDiag g 1) v ∈ S)
    {d : ℕ} (hS_d : ∀ v ∈ S, ∀ c : ℂ, matAct (blockDiag 1 c) v = c ^ d • v)
    {w : MatPoly (n + 1)} (hwS : w ∈ S) {γ : Fin n → ℕ}
    (hwt : ∀ t : Fin n → ℂ, matAct (blockDiag (z1 t) 1) w = (∏ j : Fin n, t j ^ γ j) • w)
    (hmax : ∀ u : Fin n → ℕ, ∀ v ∈ S, v ≠ 0 →
      (∀ t : Fin n → ℂ, matAct (blockDiag (z1 t) 1) v = (∏ j : Fin n, t j ^ u j) • v) →
      toLex u ≤ toLex γ) :
    ∀ U : Matrix (Fin n) (Fin n) ℂ, IsUnitUpperTri U → matAct (blockDiag U 1) w = w := by
  have hS_diag : ∀ (t : Fin (n + 1) → ℂ), ∀ v ∈ S, matAct (z1 t) v ∈ S := by
    intro t v hv
    have hfac : z1 t =
        blockDiag (z1 (fun j : Fin n => t j.castSucc)) 1 *
          blockDiag 1 (t (Fin.last n)) := by
      rw [blockDiag_mul, mul_one, one_mul, blockDiag_diagonal]
      congr 1; ext j
      refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
    rw [hfac, matAct_mul, hS_d v hv, map_smul]
    exact S.smul_mem _ (hS _ v hv)
  have hw_diag : ∀ t : Fin (n + 1) → ℂ,
      matAct (z1 t) w = (∏ j : Fin (n + 1), t j ^ Fin.snoc γ d j) • w := by
    intro t
    have hfac : z1 t =
        blockDiag (z1 (fun j : Fin n => t j.castSucc)) 1 *
          blockDiag 1 (t (Fin.last n)) := by
      rw [blockDiag_mul, mul_one, one_mul, blockDiag_diagonal]
      congr 1; ext j
      refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
    rw [hfac, matAct_mul, hS_d w hwS, map_smul, hwt, smul_smul, Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
  have helem : ∀ (i j : Fin n), i < j → ∀ s : ℂ, matAct (blockDiag (elemUpper i j s) 1) w = w := by
    intro i j hij s
    rw [blockDiag_elemUpper]
    let p : MatPoly (n + 1) := matAct (elemUpper i.castSucc j.castSucc s) w
    have hpS : p ∈ S := by
      dsimp only [p]; rw [← blockDiag_elemUpper]; exact hS _ w hwS
    have hp_diag : ∀ t : Fin (n + 1) → ℂ, (∀ r, t r ≠ 0) →
        matAct (z1 t) p =
          (∏ r : Fin (n + 1), t r ^ Fin.snoc γ d r) •
            matAct (elemUpper i.castSucc j.castSucc (t i.castSucc * (t j.castSucc)⁻¹ * s)) w := by
      intro t ht; dsimp only [p]; rw [← matAct_mul]
      have hij' : i.castSucc < j.castSucc := hij
      have hconj : z1 t * elemUpper i.castSucc j.castSucc s =
          elemUpper i.castSucc j.castSucc (t i.castSucc * (t j.castSucc)⁻¹ * s) * z1 t := by
        ext a b
        simp only [elemUpper, xt, xd, x6,
          z6]
        by_cases hab : a = b
        · subst hab
          have hnot : ¬ (a = i.castSucc ∧ a = j.castSucc) := by rintro ⟨rfl, h⟩; exact hij'.ne h
          simp [hnot]
        · simp only [zc hab, zero_add]
          by_cases h1 : a = i.castSucc ∧ b = j.castSucc
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            calc t i.castSucc * s = t i.castSucc * s * ((t j.castSucc)⁻¹ * t j.castSucc) := by
                  rw [inv_mul_cancel₀ (ht j.castSucc), mul_one]
              _ = t i.castSucc * (t j.castSucc)⁻¹ * s * t j.castSucc := by ring
          · simp [h1]
      rw [hconj, matAct_mul, hw_diag t, map_smul]
    have hcomp_zero : ∀ u ∈ p.support.image colDegree, u ≠ Fin.snoc γ d → colWeightComp u p = 0 := by
      intro u hu hu_ne
      by_contra hnz
      have huS : colWeightComp u p ∈ S := colWeightComp_mem_of_diagonal_inv S hS_diag hpS u
      obtain ⟨s', hs'_supp, hs'_deg⟩ := zi.mp hu
      have hsupp_p : p.support ⊆ w.support.biUnion
          (fun s0 => (matAct (elemUpper i.castSucc j.castSucc s) (z7 s0 (w.coeff s0))).support) := by
        have hpeq : p = ∑ s0 ∈ w.support,
            matAct (elemUpper i.castSucc j.castSucc s) (z7 s0 (w.coeff s0)) := by
          dsimp only [p]; conv_lhs => rw [w.as_sum, map_sum]
        rw [hpeq]; exact q5
      obtain ⟨s0, hs0, hs'_in⟩ := qd.mp (hsupp_p hs'_supp)
      have hs0_deg : colDegree s0 = Fin.snoc γ d := colDegree_eq_of_diagonal_weight hw_diag hs0
      have hmon_smul : matAct (elemUpper i.castSucc j.castSucc s) (z7 s0 (w.coeff s0)) =
          w.coeff s0 • matAct (elemUpper i.castSucc j.castSucc s) (z7 s0 (1 : ℂ)) := by
        rw [← map_smul, j5, smul_eq_mul, mul_one]
      rw [hmon_smul] at hs'_in
      have hij' : i.castSucc < j.castSucc := hij
      obtain ⟨hother, hge_i, hsum_ij⟩ :=
        elemUpper_monomial_colDegree hij' s s0 s' (jz hs'_in)
      rw [hs'_deg, hs0_deg] at hother hge_i hsum_ij
      have hu_last : u (Fin.last n) = d := by
        have := hother (Fin.last n) (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last j).ne'
        simpa using this
      let u0 : Fin n → ℕ := fun r => u r.castSucc
      have hu0_wt : ∀ t : Fin n → ℂ,
          matAct (blockDiag (z1 t) 1) (colWeightComp u p) =
            (∏ r : Fin n, t r ^ u0 r) • colWeightComp u p := by
        intro t
        rw [blockDiag_diagonal, matAct_diagonal_colWeightComp, Fin.prod_univ_castSucc]
        simp [u0]
      have hu0_le : toLex u0 ≤ toLex γ := hmax u0 (colWeightComp u p) huS hnz hu0_wt
      have hgt_i : γ i < u0 i := by
        by_contra hle
        have hge_i' : γ i ≤ u0 i := by simpa [u0] using hge_i
        have heq_i : u0 i = γ i := le_antisymm (not_lt.mp hle) hge_i'
        have hsum_ij' : u0 i + u0 j = γ i + γ j := by simpa [u0] using hsum_ij
        have heq_j : u0 j = γ j := by omega
        apply hu_ne; ext k
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · simpa using hu_last
        · simp only [Fin.snoc_castSucc]
          by_cases hki : k' = i
          · subst hki; exact heq_i
          · by_cases hkj : k' = j
            · subst hkj; exact heq_j
            · have := hother k'.castSucc (fun h => hki (Fin.castSucc_injective n h))
                (fun h => hkj (Fin.castSucc_injective n h))
              simpa using this
      have hlex_gt : toLex γ < toLex u0 := by
        refine ⟨i, fun k hk => ?_, hgt_i⟩
        have hki : k.castSucc ≠ i.castSucc := fun h => hk.ne (Fin.castSucc_injective n h)
        have hkj : k.castSucc ≠ j.castSucc := fun h => (lt_trans hk hij).ne (Fin.castSucc_injective n h)
        have := hother k.castSucc hki hkj
        simpa [u0] using this.symm
      exact not_lt_of_ge hu0_le hlex_gt
    have hp_eq_comp : p = colWeightComp (Fin.snoc γ d) p := by
      conv_lhs => rw [← sum_colWeightComp p]
      by_cases hγ : Fin.snoc γ d ∈ p.support.image colDegree
      · rw [zd (Fin.snoc γ d)]
        · intro u hu hu_ne; exact hcomp_zero u hu hu_ne
        · intro h; exact absurd hγ h
      · have h0 : ∑ u ∈ p.support.image colDegree, colWeightComp u p = 0 :=
          zh fun u hu => hcomp_zero u hu (fun heq => hγ (heq ▸ hu))
        have hemp : p.support.filter (fun s' => colDegree s' = Fin.snoc γ d) = ∅ := by
          rw [xz]
          intro s' hs' hdeg; exact hγ (zi.mpr ⟨s', hs', hdeg⟩)
        rw [h0]; simp [colWeightComp, hemp]
    apply zz; intro s'
    have hpoly_c : ∃ q : Polynomial ℂ, ∀ c : ℂ,
        z3 s' (matAct (elemUpper i.castSucc j.castSucc (c * s)) w) = q.eval c := by
      obtain ⟨Q, hQ⟩ := matAct_eval_is_poly w (q1 ℂ s')
      let q : Polynomial ℂ :=
        zk (fun ab : Fin (n + 1) × Fin (n + 1) =>
          if ab.1 = ab.2 then (1 : Polynomial ℂ)
          else if ab.1 = i.castSucc ∧ ab.2 = j.castSucc then zo s * x2
          else 0) Q
      refine ⟨q, fun c => ?_⟩
      change (q1 ℂ s') (matAct (elemUpper i.castSucc j.castSucc (c * s)) w) = q.eval c
      rw [hQ]
      dsimp only [q, matEval]
      have hev : (zk (fun ab : Fin (n + 1) × Fin (n + 1) =>
          if ab.1 = ab.2 then (1 : Polynomial ℂ)
          else if ab.1 = i.castSucc ∧ ab.2 = j.castSucc then zo s * x2
          else 0) Q).eval c =
          zk (fun ab : Fin (n + 1) × Fin (n + 1) =>
            (if ab.1 = ab.2 then (1 : Polynomial ℂ)
             else if ab.1 = i.castSucc ∧ ab.2 = j.castSucc then zo s * x2
             else 0).eval c) Q := by
        change (k7 c) (zk _ Q) = _
        rw [← AlgHom.comp_apply]; congr 1; ext ab; simp
      rw [hev]; congr 1; ext ab
      simp only [zx, elemUpper, x6, z6]
      by_cases hab : ab.1 = ab.2
      · rw [if_pos hab, hab, xg]
        have hnot : ¬ (ab.2 = i.castSucc ∧ ab.2 = j.castSucc) := by
          rintro ⟨h1, h2⟩; exact hij.ne (Fin.castSucc_injective n (h1.symm.trans h2))
        simp [hnot]
      · rw [if_neg hab, zc hab, zero_add]
        by_cases h1 : ab.1 = i.castSucc ∧ ab.2 = j.castSucc
        · rw [if_pos h1, if_pos h1, q0, xv, qg, mul_comm]
        · rw [if_neg h1, if_neg h1, Polynomial.eval_zero]
    obtain ⟨q, hq⟩ := hpoly_c
    have hq_const : ∀ c : ℂ, c ≠ 0 → q.eval c = z3 s' p := by
      intro c hc
      let t : Fin (n + 1) → ℂ := fun r => if r = i.castSucc then c else 1
      have ht : ∀ r, t r ≠ 0 := fun r => by by_cases hri : r = i.castSucc <;> simp [t, hri, hc]
      have h1 := hp_diag t ht
      have h2 : matAct (z1 t) p = (∏ r : Fin (n + 1), t r ^ Fin.snoc γ d r) • p := by
        rw [hp_eq_comp, matAct_diagonal_colWeightComp]
      have hne' : j.castSucc ≠ i.castSucc := fun h => hij.ne' (Fin.castSucc_injective n h)
      have hti : t i.castSucc * (t j.castSucc)⁻¹ * s = c * s := by simp [t, hne']
      rw [h2, hti] at h1
      have hprod_ne : (∏ r : Fin (n + 1), t r ^ Fin.snoc γ d r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (ht r)
      have heq_mat : matAct (elemUpper i.castSucc j.castSucc (c * s)) w = p :=
        smul_right_injective (MatPoly (n + 1)) hprod_ne h1.symm
      rw [← hq c, heq_mat]
    have hq_eq : q = zo (z3 s' p) := by
      by_contra hne
      have hsub_ne : q - zo (z3 s' p) ≠ 0 := sub_ne_zero.mpr hne
      have hinf : j6 {c : ℂ | (q - zo (z3 s' p)).eval c = 0} :=
        (qy.sdiff (jm 0)).mono fun c hc => by
          simp [hq_const c hc.2]
      have hfin : ({c : ℂ | (q - zo (z3 s' p)).eval c = 0}).Finite :=
        (q2 (q - zo (z3 s' p)).roots.toFinset).subset
          fun c hc => by simpa [q7 hsub_ne] using hc
      exact hinf hfin
    have h0 := hq 0
    rw [hq_eq, xv, zero_mul] at h0
    have he0 : elemUpper i.castSucc j.castSucc 0 = 1 := by
      ext a b; simp only [elemUpper, x6, z6]; split_ifs <;> simp
    rw [he0, matAct_one] at h0
    exact h0.symm
  exact unitUpper_induction (fun U => matAct (blockDiag U 1) w = w)
    (by rw [blockDiag_one, matAct_one])
    (fun i j hij s U _ hU => by rw [← mul_one (1 : ℂ), ← blockDiag_mul, matAct_mul, hU, helem i j hij s])

private lemma blockIrred_equiv_V_of_hw {n : ℕ} (mu : Partition n)
    (S : Submodule ℂ (MatPoly (n + 1)))
    (hS_U : ∀ U : Unitary n, ∀ v ∈ S, matAct (blockDiag U.val 1) v ∈ S)
    (hS_irred : ∀ T : Submodule ℂ (MatPoly (n + 1)), T ≤ S →
      (∀ U : Unitary n, ∀ v ∈ T, matAct (blockDiag U.val 1) v ∈ T) → T = ⊥ ∨ T = S)
    (w : MatPoly (n + 1)) (hwS : w ∈ S) (hw_ne : w ≠ 0)
    (hw_U : ∀ U : Matrix (Fin n) (Fin n) ℂ, IsUnitUpperTri U → matAct (blockDiag U 1) w = w)
    (hw_wt : ∀ t : Fin n → ℂ,
      matAct (blockDiag (z1 t) 1) w = (∏ j : Fin n, t j ^ mu.1 j) • w)
    (hw_supp : ∀ s ∈ w.support, prefixColDeg (zv n) s = mu.1)
    (hw_J0_ne : matEval (J0 n) w ≠ 0) :
    ∃ e : S ≃ₗ[ℂ] V mu,
      ∀ (g : Matrix (Fin n) (Fin n) ℂ) (v : S),
        e ⟨matAct (blockDiag g 1) v.1, submodule_blockMatAct_inv_of_unitary S hS_U g v.1 v.2⟩ =
          rho mu g (e v) := by
  have hS_all := submodule_blockMatAct_inv_of_unitary S hS_U
  let wS : S := ⟨w, hwS⟩
  let v0 : V mu := ⟨hwPoly mu, hwPoly_mem_V mu⟩
  let actS (g : Matrix (Fin n) (Fin n) ℂ) (x : S) : S := ⟨matAct (blockDiag g 1) x.1, hS_all g x.1 x.2⟩
  let Z : Submodule ℂ (S × V mu) :=
    Submodule.span ℂ (ju fun g : Matrix (Fin n) (Fin n) ℂ => (actS g wS, rho mu g v0))
  have hZ_inv : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (z : S × V mu), z ∈ Z →
      (actS g z.1, rho mu g z.2) ∈ Z := by
    intro g z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨h, rfl⟩
      have h1 : actS g (actS h wS) = actS (g * h) wS := by
        apply Subtype.ext
        change matAct (blockDiag g 1) (matAct (blockDiag h 1) w) = matAct (blockDiag (g * h) 1) w
        rw [← matAct_mul, blockDiag_mul, mul_one]
      have h2 : rho mu g (rho mu h v0) = rho mu (g * h) v0 := by
        rw [rho_mul]; rfl
      rw [h1, h2]; exact Submodule.subset_span ⟨g * h, rfl⟩
    · have h0 : (actS g (0 : S × V mu).1, rho mu g (0 : S × V mu).2) = (0 : S × V mu) :=
        Prod.ext (Subtype.ext (map_zero _)) (map_zero _)
      rw [h0]; exact Z.zero_mem
    · intro x y _ _ hx hy
      have hadd : (actS g (x + y).1, rho mu g (x + y).2) =
          (actS g x.1, rho mu g x.2) + (actS g y.1, rho mu g y.2) := by
        apply Prod.ext
        · apply Subtype.ext; exact map_add _ _ _
        · exact map_add _ _ _
      rw [hadd]; exact Z.add_mem hx hy
    · intro c x _ hx
      have hsm : (actS g (c • x).1, rho mu g (c • x).2) =
          c • (actS g x.1, rho mu g x.2) := by
        apply Prod.ext
        · apply Subtype.ext; exact map_smul _ _ _
        · exact map_smul _ _ _
      rw [hsm]; exact Z.smul_mem c hx
  have hZ_eq : ∀ z ∈ Z,
      matEval (J0 n) (prefixColWeightComp (zv n) mu.1 z.1.1) =
        matEval (J0 n) w * matEval 1 (colWeightComp mu.1 z.2.1) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨g, rfl⟩
      exact prefixColWeightComp_ldu_ratio mu w hw_U hw_wt hw_supp g
    · simp [prefixColWeightComp_zero, colWeightComp]
    · intro x y _ _ hx hy
      change matEval (J0 n) (prefixColWeightComp (zv n) mu.1 (x.1.1 + y.1.1)) =
        matEval (J0 n) w * matEval 1 (colWeightComp mu.1 (x.2.1 + y.2.1))
      rw [prefixColWeightComp_add, map_add, hx, hy]
      have hcw_add : colWeightComp mu.1 (x.2.1 + y.2.1) =
          colWeightComp mu.1 x.2.1 + colWeightComp mu.1 y.2.1 :=
        prefixColWeightComp_add (le_refl n) mu.1 _ _
      rw [hcw_add, map_add, mul_add]
    · intro c x _ hx
      change matEval (J0 n) (prefixColWeightComp (zv n) mu.1 (c • x.1.1)) =
        matEval (J0 n) w * matEval 1 (colWeightComp mu.1 (c • x.2.1))
      rw [prefixColWeightComp_smul, map_smul, smul_eq_mul, hx]
      have hcw_sm : colWeightComp mu.1 (c • x.2.1) = c • colWeightComp mu.1 x.2.1 :=
        prefixColWeightComp_smul (le_refl n) mu.1 c _
      rw [hcw_sm, map_smul, smul_eq_mul]; ring
  let π₁ : Z →ₗ[ℂ] S := (LinearMap.fst ℂ S (V mu)).comp Z.subtype
  let π₂ : Z →ₗ[ℂ] V mu := (LinearMap.snd ℂ S (V mu)).comp Z.subtype
  have hmem_one : (wS, v0) ∈ Z := by
    have h1 : actS 1 wS = wS := by
      apply Subtype.ext; change matAct (blockDiag 1 1) w = w; rw [blockDiag_one, matAct_one]
    have h2 : rho mu 1 v0 = v0 := by rw [rho_one]; rfl
    rw [← h1, ← h2]; exact Submodule.subset_span ⟨1, rfl⟩
  have hπ₁_surj : Function.Surjective π₁ := by
    let R : Submodule ℂ (MatPoly (n + 1)) := (LinearMap.range π₁).map S.subtype
    have hR_le : R ≤ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hR_U : ∀ U : Unitary n, ∀ v ∈ R, matAct (blockDiag U.val 1) v ∈ R := by
      rintro U _ ⟨_, ⟨⟨z, hzZ⟩, rfl⟩, rfl⟩
      exact ⟨actS U.val z.1, ⟨⟨(actS U.val z.1, rho mu U.val z.2), hZ_inv U.val z hzZ⟩, rfl⟩, rfl⟩
    have hR_ne : R ≠ ⊥ := by
      intro h0
      have hwR : w ∈ R := ⟨wS, ⟨⟨(wS, v0), hmem_one⟩, rfl⟩, rfl⟩
      rw [h0] at hwR; exact hw_ne hwR
    have hR_eq : R = S := (hS_irred R hR_le hR_U).resolve_left hR_ne
    intro x
    have hxR : x.1 ∈ R := by rw [hR_eq]; exact x.2
    obtain ⟨y, ⟨z, hz⟩, hyx⟩ := hxR
    exact ⟨z, hz.trans (Subtype.ext hyx)⟩
  have hπ₁_inj : qq π₁ := by
    rw [injective_iff_map_eq_zero]
    let K : Submodule ℂ (V mu) :=
      { carrier := {v : V mu | ((0 : S), v) ∈ Z}
        add_mem' := fun {u v} hu hv => by
          change ((0 : S), u + v) ∈ Z
          have : ((0 : S), u + v) = ((0 : S), u) + ((0 : S), v) := by simp
          rw [this]; exact Z.add_mem hu hv
        zero_mem' := Z.zero_mem
        smul_mem' := fun c {v} hv => by
          change ((0 : S), c • v) ∈ Z
          have : ((0 : S), c • v) = c • ((0 : S), v) := by simp
          rw [this]; exact Z.smul_mem c hv }
    have hK_U : ∀ U : Unitary n, ∀ v ∈ K, rho mu U.val v ∈ K := by
      intro U v hv
      have h0 : actS U.val 0 = 0 := by apply Subtype.ext; exact map_zero _
      have := hZ_inv U.val (0, v) hv
      rwa [h0] at this
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have hv0K : ((0 : S), v0) ∈ Z := by change v0 ∈ K; rw [htop]; trivial
      have heq := hZ_eq ((0 : S), v0) hv0K
      have hcw_v0 : colWeightComp mu.1 (hwPoly mu) = hwPoly mu :=
        prefixColWeightComp_eq_self_of_hom (le_refl n) mu.1 fun s hs =>
          colDegree_eq_of_diagonal_weight (fun t => by
            apply matPoly_ext_eval; intro Y
            rw [matEval_matAct, map_smul, smul_eq_mul]
            exact matEval_hwPoly_mul_diagonal_right mu Y t) hs
      change matEval (J0 n) (prefixColWeightComp (zv n) mu.1 0) =
        matEval (J0 n) w * matEval 1 (colWeightComp mu.1 (hwPoly mu)) at heq
      rw [prefixColWeightComp_zero, map_zero, hcw_v0, matEval_hwPoly_one, mul_one] at heq
      exact hw_J0_ne heq.symm
    have hK_bot : K = ⊥ := (V_is_irred mu K hK_U).resolve_right hK_ne_top
    intro z hz
    apply Subtype.ext
    have hz1 : z.1.1 = 0 := hz
    have hz2_mem : z.1.2 ∈ K := by change ((0 : S), z.1.2) ∈ Z; rw [← hz1]; exact z.2
    rw [hK_bot] at hz2_mem
    exact Prod.ext hz1 hz2_mem
  have hπ₂_surj : Function.Surjective π₂ := by
    have hrange_top : LinearMap.range π₂ = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv : v.1 ∈ V mu := v.2
      suffices h : ∀ p ∈ V mu, ∀ (hp : p ∈ V mu), (⟨p, hp⟩ : V mu) ∈ LinearMap.range π₂ from
        h v.1 hv hv
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨g, rfl⟩ hp'
        exact ⟨⟨(actS g wS, rho mu g v0), Submodule.subset_span ⟨g, rfl⟩⟩, rfl⟩
      · intro _; exact ⟨0, map_zero π₂⟩
      · intro x y hx hy ihx ihy hxy
        exact Submodule.add_mem _ (ihx hx) (ihy hy)
      · intro c x hx ihx hcx
        exact Submodule.smul_mem _ c (ihx hx)
    intro v
    have : v ∈ LinearMap.range π₂ := by rw [hrange_top]; trivial
    exact this
  have hπ₂_inj : qq π₂ := by
    rw [injective_iff_map_eq_zero]
    let K : Submodule ℂ (MatPoly (n + 1)) :=
      { carrier := {p : MatPoly (n + 1) | ∃ hp : p ∈ S, (⟨p, hp⟩, (0 : V mu)) ∈ Z}
        add_mem' := by
          rintro p q ⟨hp, hZp⟩ ⟨hq, hZq⟩
          refine ⟨S.add_mem hp hq, ?_⟩
          have : ((⟨p + q, S.add_mem hp hq⟩ : S), (0 : V mu)) =
              ((⟨p, hp⟩ : S), 0) + ((⟨q, hq⟩ : S), 0) := by
            apply Prod.ext <;> [apply Subtype.ext; simp]; rfl
          rw [this]; exact Z.add_mem hZp hZq
        zero_mem' := ⟨S.zero_mem, Z.zero_mem⟩
        smul_mem' := by
          rintro c p ⟨hp, hZp⟩
          refine ⟨S.smul_mem c hp, ?_⟩
          have : ((⟨c • p, S.smul_mem c hp⟩ : S), (0 : V mu)) =
              c • ((⟨p, hp⟩ : S), (0 : V mu)) := by
            apply Prod.ext <;> [apply Subtype.ext; simp]; rfl
          rw [this]; exact Z.smul_mem c hZp }
    have hK_le : K ≤ S := fun _ ⟨hp, _⟩ => hp
    have hK_U : ∀ U : Unitary n, ∀ p ∈ K, matAct (blockDiag U.val 1) p ∈ K := by
      rintro U p ⟨hp, hZp⟩
      refine ⟨hS_U U p hp, ?_⟩
      have := hZ_inv U.val (⟨p, hp⟩, 0) hZp
      simpa using this
    have hK_ne_S : K ≠ S := by
      intro hEq
      have hwK : w ∈ K := by rw [hEq]; exact hwS
      obtain ⟨_, hZw⟩ := hwK
      have heq := hZ_eq (wS, 0) hZw
      have hcw_0 : colWeightComp mu.1 (0 : MatPoly n) = 0 := by simp [colWeightComp]
      change matEval (J0 n) (prefixColWeightComp (zv n) mu.1 w) =
        matEval (J0 n) w * matEval 1 (colWeightComp mu.1 0) at heq
      rw [prefixColWeightComp_eq_self_of_hom (zv n) mu.1 hw_supp, hcw_0, map_zero,
        mul_zero] at heq
      exact hw_J0_ne heq
    have hK_bot : K = ⊥ := (hS_irred K hK_le hK_U).resolve_right hK_ne_S
    intro z hz
    apply Subtype.ext
    have hz2 : z.1.2 = 0 := hz
    have hz1_mem : z.1.1.1 ∈ K := ⟨z.1.1.2, by rw [← hz2]; exact z.2⟩
    rw [hK_bot] at hz1_mem
    exact Prod.ext (Subtype.ext hz1_mem) hz2
  let e1 : Z ≃ₗ[ℂ] S := LinearEquiv.ofBijective π₁ ⟨hπ₁_inj, hπ₁_surj⟩
  let e2 : Z ≃ₗ[ℂ] V mu := LinearEquiv.ofBijective π₂ ⟨hπ₂_inj, hπ₂_surj⟩
  let e : S ≃ₗ[ℂ] V mu := e1.symm.trans e2
  refine ⟨e, fun g v => ?_⟩
  let z : Z := e1.symm v
  have hz1 : z.1.1 = v := e1.apply_symm_apply v
  let z' : Z := ⟨(actS g z.1.1, rho mu g z.1.2), hZ_inv g z.1 z.2⟩
  have hz'_eq : e1.symm (actS g v) = z' := by
    apply e1.injective
    rw [e1.apply_symm_apply]
    change actS g v = actS g z.1.1
    rw [hz1]
  change e2 (e1.symm (actS g v)) = rho mu g (e2 z)
  rw [hz'_eq]
  rfl

private lemma blockIrred_equiv_V {n : ℕ} (lam : Partition (n + 1)) (d : ℕ)
    (S : Submodule ℂ (MatPoly (n + 1))) (hS_le : S ≤ V lam) (hS_ne : S ≠ ⊥)
    (hS_U : ∀ U : Unitary n, ∀ v ∈ S, matAct (blockDiag U.val 1) v ∈ S)
    (hS_d : ∀ v ∈ S, ∀ c : ℂ, matAct (blockDiag 1 c) v = c ^ d • v)
    (hS_irred : ∀ T : Submodule ℂ (MatPoly (n + 1)), T ≤ S →
      (∀ U : Unitary n, ∀ v ∈ T, matAct (blockDiag U.val 1) v ∈ T) → T = ⊥ ∨ T = S) :
    ∃ (mu : Partition n) (e : S ≃ₗ[ℂ] V mu),
      Interlaces mu lam ∧ d = partSum lam - partSum mu ∧
      ∀ (g : Matrix (Fin n) (Fin n) ℂ) (v : S),
        e ⟨matAct (blockDiag g 1) v.1, submodule_blockMatAct_inv_of_unitary S hS_U g v.1 v.2⟩ =
          rho mu g (e v) := by
  have hS_all := submodule_blockMatAct_inv_of_unitary S hS_U
  have hS_diag : ∀ (t : Fin (n + 1) → ℂ), ∀ v ∈ S, matAct (z1 t) v ∈ S := by
    intro t v hv
    have hfac : z1 t =
        blockDiag (z1 (fun j : Fin n => t j.castSucc)) 1 *
          blockDiag 1 (t (Fin.last n)) := by
      rw [blockDiag_mul, mul_one, one_mul, blockDiag_diagonal]
      congr 1; ext j; refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
    rw [hfac, matAct_mul, hS_d v hv, map_smul]; exact S.smul_mem _ (hS_all _ v hv)
  let D := (hwPoly lam).totalDegree
  let allWts : Finset (Fin n → ℕ) :=
    xx (fun f : Fin n → Fin (D + 1) => fun j => (f j).val) zb
  let activeWts : Finset (Fin n → ℕ) :=
    allWts.filter fun u => ∃ v ∈ S, v ≠ 0 ∧
      ∀ t : Fin n → ℂ, matAct (blockDiag (z1 t) 1) v = (∏ j : Fin n, t j ^ u j) • v
  have hdeg_le : ∀ v ∈ S, ∀ s ∈ v.support, ∀ j : Fin (n + 1), colDegree s j ≤ D := by
    intro v hv s hs j
    have hsd : s.sum (fun _ k => k) ≤ D :=
      le_trans (xl hs)
        ((x0 _ _ _).mp (V_le_restrictTotalDegree lam (hS_le hv)))
    have hsub : xx (fun i : Fin (n + 1) => (i, j)) zb ⊆ zb :=
      zy _
    calc colDegree s j = ∑ i : Fin (n + 1), s (i, j) := rfl
      _ = ∑ p ∈ xx (fun i : Fin (n + 1) => (i, j)) zb, s p := by
            rw [j7 (fun x _ y _ h => congrArg Prod.fst h)]
      _ ≤ ∑ p : Fin (n + 1) × Fin (n + 1), s p :=
            j9 hsub (fun _ _ _ => kh _)
      _ = s.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      _ ≤ D := hsd
  have hactive_ne : activeWts.Nonempty := by
    obtain ⟨v0, hv0S, hv0_ne⟩ : ∃ v0 ∈ S, v0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hS_ne ((Submodule.eq_bot_iff _).mpr hall)
    obtain ⟨s, hs⟩ := xw.mpr hv0_ne
    let u : Fin n → ℕ := fun j => colDegree s j.castSucc
    have hu_all : u ∈ allWts :=
      zi.mpr ⟨fun j => ⟨u j, k1 (hdeg_le v0 hv0S s hs j.castSucc)⟩,
        z2 _, rfl⟩
    refine ⟨u, z8.mpr ⟨hu_all, colWeightComp (colDegree s) v0,
      colWeightComp_mem_of_diagonal_inv S hS_diag hv0S (colDegree s),
      colWeightComp_ne_zero_of_mem hs, fun t => ?_⟩⟩
    rw [blockDiag_diagonal, matAct_diagonal_colWeightComp, Fin.prod_univ_castSucc]
    simp [u]
  let lexWts : Finset (Lex (Fin n → ℕ)) := activeWts.image toLex
  have hlex_ne : lexWts.Nonempty := hactive_ne.image toLex
  obtain ⟨γ, hγ_act, hγ_eq⟩ := zi.mp (Finset.max'_mem lexWts hlex_ne)
  obtain ⟨w, hwS, hw_ne, hw_wt⟩ := (z8.mp hγ_act).2
  have hmax : ∀ u : Fin n → ℕ, ∀ v ∈ S, v ≠ 0 →
      (∀ t : Fin n → ℂ, matAct (blockDiag (z1 t) 1) v = (∏ j : Fin n, t j ^ u j) • v) →
      toLex u ≤ toLex γ := by
    intro u v hvS hv_ne hv_wt
    have hv_diag : ∀ t : Fin (n + 1) → ℂ,
        matAct (z1 t) v = (∏ j : Fin (n + 1), t j ^ Fin.snoc u d j) • v := by
      intro t
      have hfac : z1 t =
          blockDiag (z1 (fun j : Fin n => t j.castSucc)) 1 *
            blockDiag 1 (t (Fin.last n)) := by
        rw [blockDiag_mul, mul_one, one_mul, blockDiag_diagonal]
        congr 1; ext j; refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
      rw [hfac, matAct_mul, hS_d v hvS, map_smul, hv_wt, smul_smul, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
    obtain ⟨s, hs⟩ := xw.mpr hv_ne
    have hdeg_s : colDegree s = Fin.snoc u d := colDegree_eq_of_diagonal_weight hv_diag hs
    have hu_all : u ∈ allWts := by
      refine zi.mpr ⟨fun j => ⟨u j, ?_⟩, z2 _, rfl⟩
      have h1 : colDegree s j.castSucc = u j := by rw [hdeg_s]; simp
      rw [← h1]; exact k1 (hdeg_le v hvS s hs j.castSucc)
    rw [hγ_eq]
    exact Finset.le_max' lexWts (toLex u)
      (zi.mpr ⟨u, z8.mpr ⟨hu_all, v, hvS, hv_ne, hv_wt⟩, rfl⟩)
  have hw_U : ∀ U : Matrix (Fin n) (Fin n) ℂ, IsUnitUpperTri U → matAct (blockDiag U 1) w = w :=
    block_elemUpper_eq_self_of_max hS_all hS_d hwS hw_wt hmax
  have hw_in_Whw : (⟨w, hS_le hwS⟩ : V lam) ∈ W_hw lam γ d := by
    refine ⟨hw_U, fun t c => ?_⟩
    have hfac : blockDiag (z1 t) c =
        blockDiag (z1 t) 1 * blockDiag 1 c := by rw [blockDiag_mul, mul_one, one_mul]
    rw [hfac, matAct_mul, hS_d w hwS c, map_smul, hw_wt t, smul_smul, mul_comm]
  have hw_V_ne : (⟨w, hS_le hwS⟩ : V lam) ≠ 0 := fun h => hw_ne (congrArg Subtype.val h)
  obtain ⟨hInt_raw, hd_eq⟩ := W_hw_constraints lam γ d hw_in_Whw hw_V_ne
  have hγ_anti : Antitone γ := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 : γ b ≤ lam.1 b.castSucc := (hInt_raw b).2
      have h2 : lam.1 a.succ ≤ γ a := (hInt_raw a).1
      have h3 : a.succ ≤ b.castSucc := hlt
      exact le_trans h1 (le_trans (lam.2 h3) h2)
  let mu : Partition n := ⟨γ, hγ_anti⟩
  have hw_J0_ne : matEval (J0 n) w ≠ 0 :=
    fun h0 => hw_V_ne (W_hw_eval_J0_eq_zero_imp_zero lam γ d hw_in_Whw h0)
  have hw_supp : ∀ s ∈ w.support, prefixColDeg (zv n) s = mu.1 := by
    intro s hs
    have hw_diag : ∀ t : Fin (n + 1) → ℂ,
        matAct (z1 t) w = (∏ j : Fin (n + 1), t j ^ Fin.snoc γ d j) • w := by
      intro t
      have hfac : z1 t =
          blockDiag (z1 (fun j : Fin n => t j.castSucc)) 1 *
            blockDiag 1 (t (Fin.last n)) := by
        rw [blockDiag_mul, mul_one, one_mul, blockDiag_diagonal]
        congr 1; ext j; refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
      rw [hfac, matAct_mul, hS_d w hwS, map_smul, hw_wt, smul_smul, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
    have hdeg := colDegree_eq_of_diagonal_weight hw_diag hs
    ext j; change colDegree s j.castSucc = γ j; rw [hdeg]; simp
  obtain ⟨e, he⟩ := blockIrred_equiv_V_of_hw mu S hS_U hS_irred w hwS hw_ne hw_U hw_wt hw_supp hw_J0_ne
  exact ⟨mu, e, hInt_raw, hd_eq, he⟩

/-! #### Inductive Block Decomposition, Trace Branching Rule, and Integral Equality -/

private def lastColComp {n : ℕ} (d : ℕ) (p : MatPoly (n + 1)) : MatPoly (n + 1) :=
  ∑ s ∈ p.support.filter (fun s => colDegree s (Fin.last n) = d),
    z7 s (p.coeff s)

private lemma lastColComp_coeff {n : ℕ} (d : ℕ) (p : MatPoly (n + 1))
    (s : Fin (n + 1) × Fin (n + 1) →₀ ℕ) :
    z3 s (lastColComp d p) =
      if colDegree s (Fin.last n) = d then z3 s p else 0 := by
  dsimp only [lastColComp]
  rw [zq]
  by_cases h : s ∈ p.support ∧ colDegree s (Fin.last n) = d
  · have hmem : s ∈ p.support.filter (fun s' => colDegree s' (Fin.last n) = d) :=
      z8.mpr h
    rw [zt s hmem]
    · rw [zl, if_pos rfl, if_pos h.2]
    · intro t _ hts; rw [zl, if_neg hts]
  · have h0 : ∑ x ∈ p.support.filter (fun s' => colDegree s' (Fin.last n) = d),
        z3 s (z7 x (p.coeff x)) = 0 := by
      refine zh fun x hx => ?_
      rw [zl, if_neg]
      rintro rfl; exact h (z8.mp hx)
    rw [h0]
    by_cases hdeg : colDegree s (Fin.last n) = d
    · rw [if_pos hdeg]; exact (zw.mp (fun hs => h ⟨hs, hdeg⟩)).symm
    · rw [if_neg hdeg]

private lemma matAct_blockDiag_one_lastColComp {n : ℕ} (d : ℕ) (c : ℂ) (p : MatPoly (n + 1)) :
    matAct (blockDiag 1 c) (lastColComp d p) = c ^ d • lastColComp d p := by
  have hdiag : blockDiag (1 : Matrix (Fin n) (Fin n) ℂ) c =
      z1 (Fin.snoc (fun _ : Fin n => (1 : ℂ)) c) := by
    rw [← blockDiag_diagonal, Matrix.diagonal_one]
  rw [hdiag]
  dsimp only [lastColComp]
  rw [map_sum, kc]
  refine z4 rfl fun s hs => ?_
  rw [matAct_diagonal_monomial, Fin.prod_univ_castSucc]
  have hd : colDegree s (Fin.last n) = d := (z8.mp hs).2
  simp [hd]

private lemma sum_lastColComp {n : ℕ} (p : MatPoly (n + 1)) :
    ∑ d ∈ p.support.image (fun s => colDegree s (Fin.last n)), lastColComp d p = p := by
  apply zz; intro s
  rw [zq]
  simp_rw [lastColComp_coeff]
  by_cases hs : s ∈ p.support
  · have hmem : colDegree s (Fin.last n) ∈ p.support.image (fun s' => colDegree s' (Fin.last n)) :=
      zi.mpr ⟨s, hs, rfl⟩
    rw [zt (colDegree s (Fin.last n)) hmem]
    · simp
    · intro d _ hd; rw [if_neg (Ne.symm hd)]
  · have h0 : z3 s p = 0 := zw.mp hs
    rw [h0]; refine zh fun d _ => by split_ifs <;> rfl

private lemma lastColComp_mem_of_c_inv {n : ℕ} (W : Submodule ℂ (MatPoly (n + 1)))
    (hc : ∀ c : ℂ, ∀ v ∈ W, matAct (blockDiag 1 c) v ∈ W)
    {p : MatPoly (n + 1)} (hp : p ∈ W) (d : ℕ) : lastColComp d p ∈ W := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let projW' : MatPoly (n + 1) →ₗ[ℂ] W' := W'.projectionOnto W hcompl.symm
  have h0 : projW' (lastColComp d p) = 0 := by
    apply Subtype.ext; apply zz; intro s
    let S : Finset ℕ := p.support.image (fun s' => colDegree s' (Fin.last n))
    by_cases hd : d ∈ S
    · let Q : Polynomial ℂ :=
        ∑ k ∈ S, Polynomial.monomial k (z3 s (projW' (lastColComp k p)).1)
      have hQ0 : Q = 0 := by
        by_contra hne
        have hinf : j6 {c : ℂ | Q.eval c = 0} :=
          qy.mono fun c _ => by
            change Q.eval c = 0
            have h1 : z3 s (projW' (matAct (blockDiag 1 c) p)).1 = 0 := by
              have hz : projW' (matAct (blockDiag 1 c) p) = 0 :=
                Submodule.projectionOnto_apply_right hcompl.symm ⟨_, hc c p hp⟩
              simp [hz]
            have h2 : matAct (blockDiag 1 c) p = ∑ k ∈ S, c ^ k • lastColComp k p := by
              conv_lhs => rw [← sum_lastColComp p]
              rw [map_sum]
              refine z4 rfl fun k _ => matAct_blockDiag_one_lastColComp k c p
            rw [h2, map_sum] at h1
            dsimp only [Q]
            rw [Polynomial.eval_finsetSum]
            simpa [AddSubmonoidClass.coe_finsetSum, zq, map_smul,
              zs, smul_eq_mul, mul_comm, Polynomial.eval_monomial] using h1
        have hfin : ({c : ℂ | Q.eval c = 0}).Finite :=
          (q2 Q.roots.toFinset).subset fun c hc => by
            simpa [q7 hne] using hc
        exact hinf hfin
      have hcoeff := congrArg (fun P : Polynomial ℂ => P.coeff d) hQ0
      rw [kf] at hcoeff
      dsimp only [Q] at hcoeff
      rw [jx, zt d hd] at hcoeff
      · simpa [ja] using hcoeff
      · intro k _ hkd; simp [ja, hkd]
    · have hemp : p.support.filter (fun s' => colDegree s' (Fin.last n) = d) = ∅ := by
        rw [xz]
        intro s' hs' hdeg; exact hd (zi.mpr ⟨s', hs', hdeg⟩)
      simp [lastColComp, hemp]
  exact (Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm).mp h0

private lemma lastColComp_matAct_blockDiag_comm {n : ℕ} (d : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (p : MatPoly (n + 1)) :
    lastColComp d (matAct (blockDiag M 1) p) = matAct (blockDiag M 1) (lastColComp d p) := by
  -- Both sides agree because `blockDiag M 1` commutes with `blockDiag 1 c`!
  apply zz; intro s
  let S : Finset ℕ := (matAct (blockDiag M 1) p).support.image (fun s' => colDegree s' (Fin.last n)) ∪
    p.support.image (fun s' => colDegree s' (Fin.last n)) ∪ {d}
  let Q : Polynomial ℂ :=
    ∑ k ∈ S, Polynomial.monomial k
      (z3 s (lastColComp k (matAct (blockDiag M 1) p) -
        matAct (blockDiag M 1) (lastColComp k p)))
  have hQ0 : Q = 0 := by
    by_contra hne
    have hinf : j6 {c : ℂ | Q.eval c = 0} :=
      qy.mono fun c _ => by
        change Q.eval c = 0
        have hcomm : matAct (blockDiag 1 c) (matAct (blockDiag M 1) p) =
            matAct (blockDiag M 1) (matAct (blockDiag 1 c) p) := by
          rw [← matAct_mul, ← matAct_mul, blockDiag_mul, blockDiag_mul, one_mul, mul_one,
            one_mul, mul_one]
        have hLHS : matAct (blockDiag 1 c) (matAct (blockDiag M 1) p) =
            ∑ k ∈ S, c ^ k • lastColComp k (matAct (blockDiag M 1) p) := by
          have hsub : (matAct (blockDiag M 1) p).support.image (fun s' => colDegree s' (Fin.last n)) ⊆ S :=
            k6.trans k6
          conv_lhs => rw [← sum_lastColComp (matAct (blockDiag M 1) p)]
          rw [map_sum]
          have hsum_eq : ∑ k ∈ (matAct (blockDiag M 1) p).support.image (fun s' => colDegree s' (Fin.last n)),
              matAct (blockDiag 1 c) (lastColComp k (matAct (blockDiag M 1) p)) =
              ∑ k ∈ S, c ^ k • lastColComp k (matAct (blockDiag M 1) p) := by
            rw [z4 rfl fun k _ => matAct_blockDiag_one_lastColComp k c _]
            refine x7 hsub fun k _ hk => ?_
            have hemp : (matAct (blockDiag M 1) p).support.filter
                (fun s' => colDegree s' (Fin.last n) = k) = ∅ := by
              rw [xz]
              intro s' hs' hdeg; exact hk (zi.mpr ⟨s', hs', hdeg⟩)
            simp [lastColComp, hemp]
          exact hsum_eq
        have hRHS : matAct (blockDiag M 1) (matAct (blockDiag 1 c) p) =
            ∑ k ∈ S, c ^ k • matAct (blockDiag M 1) (lastColComp k p) := by
          have hsub : p.support.image (fun s' => colDegree s' (Fin.last n)) ⊆ S :=
            Finset.subset_union_right.trans k6
          conv_lhs => rw [← sum_lastColComp p]
          rw [map_sum, map_sum]
          have hsum_eq : ∑ k ∈ p.support.image (fun s' => colDegree s' (Fin.last n)),
              matAct (blockDiag M 1) (matAct (blockDiag 1 c) (lastColComp k p)) =
              ∑ k ∈ S, c ^ k • matAct (blockDiag M 1) (lastColComp k p) := by
            rw [z4 rfl fun k _ => by rw [matAct_blockDiag_one_lastColComp, map_smul]]
            refine x7 hsub fun k _ hk => ?_
            have hemp : p.support.filter (fun s' => colDegree s' (Fin.last n) = k) = ∅ := by
              rw [xz]
              intro s' hs' hdeg; exact hk (zi.mpr ⟨s', hs', hdeg⟩)
            simp [lastColComp, hemp]
          exact hsum_eq
        rw [hLHS, hRHS] at hcomm
        have h0 := congrArg (z3 s) (sub_eq_zero.mpr hcomm)
        rw [← ka, zq, x8] at h0
        dsimp only [Q]
        rw [Polynomial.eval_finsetSum, ← h0]
        refine z4 rfl fun k _ => ?_
        rw [Polynomial.eval_monomial, ← smul_sub, zs, smul_eq_mul, mul_comm]
    have hfin : ({c : ℂ | Q.eval c = 0}).Finite :=
      (q2 Q.roots.toFinset).subset fun c hc => by
        simpa [q7 hne] using hc
    exact hinf hfin
  have hcoeff := congrArg (fun P : Polynomial ℂ => P.coeff d) hQ0
  rw [kf] at hcoeff
  dsimp only [Q] at hcoeff
  have hdS : d ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self d)
  rw [jx, zt d hdS] at hcoeff
  · simp only [ja, ↓reduceIte, jj] at hcoeff
    exact sub_eq_zero.mp hcoeff
  · intro k _ hkd; simp [ja, hkd]

private def W_hw_sub {n : ℕ} (W : Submodule ℂ (MatPoly (n + 1))) (γ : Fin n → ℕ) (d : ℕ) :
    Submodule ℂ W where
  carrier := {v : W |
    (∀ U : Matrix (Fin n) (Fin n) ℂ, IsUnitUpperTri U →
      matAct (blockDiag U 1) v.1 = v.1) ∧
    (∀ (t : Fin n → ℂ) (c : ℂ),
      matAct (blockDiag (z1 t) c) v.1 =
        ((∏ i : Fin n, t i ^ γ i) * c ^ d) • v.1)}
  add_mem' {u v} hu hv :=
    ⟨fun U hU => by change matAct _ (u.1 + v.1) = u.1 + v.1; rw [map_add, hu.1 U hU, hv.1 U hU],
     fun t c => by
       change matAct _ (u.1 + v.1) = _ • (u.1 + v.1)
       rw [map_add, hu.2 t c, hv.2 t c, smul_add]⟩
  zero_mem' := ⟨fun _ _ => map_zero _, fun _ _ => by simp⟩
  smul_mem' a {v} hv :=
    ⟨fun U hU => by change matAct _ (a • v.1) = a • v.1; rw [map_smul, hv.1 U hU],
     fun t c => by
       change matAct _ (a • v.1) = _ • (a • v.1)
       rw [map_smul, hv.2 t c, smul_comm]⟩

private lemma trace_add_of_isCompl {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S T : Submodule ℂ E) (hcompl : IsCompl S T)
    (L : E →ₗ[ℂ] E) (hS : ∀ x ∈ S, L x ∈ S) (hT : ∀ x ∈ T, L x ∈ T) :
    LinearMap.trace ℂ E L =
      LinearMap.trace ℂ S (L.restrict hS) + LinearMap.trace ℂ T (L.restrict hT) := by
  have : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  have : Module.Free ℂ T := Module.Free.of_divisionRing ℂ T
  let bS := Module.finBasis ℂ S
  let bT := Module.finBasis ℂ T
  let e := Submodule.prodEquivOfIsCompl S T hcompl
  let bSum : Module.Basis (Fin (Module.finrank ℂ S) ⊕ Fin (Module.finrank ℂ T)) ℂ E :=
    (bS.prod bT).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ bSum, LinearMap.trace_eq_matrix_trace ℂ bS,
    LinearMap.trace_eq_matrix_trace ℂ bT]
  simp only [qc, qz, Fintype.sum_sum_type]
  congr 1
  · refine z4 rfl fun i _ => ?_
    have hb : bSum (Sum.inl i) = (bS i).1 := by
      simp only [bSum, Module.Basis.map_apply, Module.Basis.prod_apply, e, Submodule.prodEquivOfIsCompl]
      change (bS i).1 + 0 = (bS i).1; exact add_zero _
    have hL : L (bSum (Sum.inl i)) = e (L.restrict hS (bS i), 0) := by
      rw [hb]
      simp only [e, Submodule.prodEquivOfIsCompl]
      change L (bS i).1 = L (bS i).1 + 0; exact (add_zero _).symm
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hL]
    simp [bSum]
  · refine z4 rfl fun j _ => ?_
    have hb : bSum (Sum.inr j) = (bT j).1 := by
      simp only [bSum, Module.Basis.map_apply, Module.Basis.prod_apply, e, Submodule.prodEquivOfIsCompl]
      change 0 + (bT j).1 = (bT j).1; exact zero_add _
    have hL : L (bSum (Sum.inr j)) = e (0, L.restrict hT (bT j)) := by
      rw [hb]
      simp only [e, Submodule.prodEquivOfIsCompl]
      change L (bT j).1 = 0 + L (bT j).1; exact (zero_add _).symm
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hL]
    simp [bSum]

private def blockRhoSub {n : ℕ} (W : Submodule ℂ (MatPoly (n + 1)))
    (hW : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), ∀ v ∈ W, matAct (blockDiag M c) v ∈ W)
    (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) : W →ₗ[ℂ] W where
  toFun v := ⟨matAct (blockDiag M c) v.1, hW M c v.1 v.2⟩
  map_add' u v := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a v := by apply Subtype.ext; exact map_smul _ _ _

private noncomputable def traceRho {m : ℕ} (lam : Partition m) (g : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  LinearMap.trace ℂ (V lam) (rho lam g)

private lemma trace_conj_equiv {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {A : Submodule ℂ E} {B : Submodule ℂ F}
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (e : A ≃ₗ[ℂ] B) (f : A →ₗ[ℂ] A) :
    LinearMap.trace ℂ B ((e.toLinearMap.comp f).comp e.symm.toLinearMap) =
      LinearMap.trace ℂ A f := by
  let bA := Module.finBasis ℂ A
  let bB := bA.map e
  rw [LinearMap.trace_eq_matrix_trace ℂ bB, LinearMap.trace_eq_matrix_trace ℂ bA]
  simp only [qc, qz]
  refine z4 rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp [bB]

private lemma finrank_prod_sub {K : Type*} [Field K] {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (A : Submodule K E) (B : Submodule K F)
    [FiniteDimensional K A] [FiniteDimensional K B] :
    Module.finrank K (A × B) = Module.finrank K A + Module.finrank K B :=
  Module.finrank_prod

private lemma decomp_block_combine_isCompl {n : ℕ}
    (W S T : Submodule ℂ (MatPoly (n + 1))) [FiniteDimensional ℂ W]
    (hSW : S ≤ W) (hTW : T ≤ W)
    (hcompl : IsCompl (S.comap W.subtype) (T.comap W.subtype))
    (hW : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), ∀ v ∈ W, matAct (blockDiag M c) v ∈ W)
    (hS_inv : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), ∀ v ∈ S, matAct (blockDiag M c) v ∈ S)
    (hT_inv : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), ∀ v ∈ T, matAct (blockDiag M c) v ∈ T)
    (L₁ L₂ : List (Partition n × ℕ))
    (htr₁ : ∀ M c, LinearMap.trace ℂ S (blockRhoSub S hS_inv M c) =
      (L₁.map fun p => c ^ p.2 * traceRho p.1 M).sum)
    (htr₂ : ∀ M c, LinearMap.trace ℂ T (blockRhoSub T hT_inv M c) =
      (L₂.map fun p => c ^ p.2 * traceRho p.1 M).sum)
    (hhw₁ : ∀ γ d', Module.finrank ℂ (W_hw_sub S γ d') =
      (L₁.filter fun p => decide (p.1.1 = γ ∧ p.2 = d')).length)
    (hhw₂ : ∀ γ d', Module.finrank ℂ (W_hw_sub T γ d') =
      (L₂.filter fun p => decide (p.1.1 = γ ∧ p.2 = d')).length) :
    (∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
      LinearMap.trace ℂ W (blockRhoSub W hW M c) =
        ((L₁ ++ L₂).map fun p => c ^ p.2 * traceRho p.1 M).sum) ∧
    (∀ (γ : Fin n → ℕ) (d' : ℕ),
      Module.finrank ℂ (W_hw_sub W γ d') =
        ((L₁ ++ L₂).filter fun p => decide (p.1.1 = γ ∧ p.2 = d')).length) := by
  let Ssub : Submodule ℂ W := S.comap W.subtype
  let Tsub : Submodule ℂ W := T.comap W.subtype
  have hSfin : FiniteDimensional ℂ S :=
    Module.Finite.of_injective (Submodule.inclusion hSW) (Submodule.inclusion_injective hSW)
  have hTfin : FiniteDimensional ℂ T :=
    Module.Finite.of_injective (Submodule.inclusion hTW) (Submodule.inclusion_injective hTW)
  constructor
  · intro M c
    rw [List.map_append, List.sum_append, ← htr₁ M c, ← htr₂ M c]
    have hSsub_m : ∀ x ∈ Ssub, blockRhoSub W hW M c x ∈ Ssub := fun x hx => hS_inv M c x.1 hx
    have hTsub_m : ∀ x ∈ Tsub, blockRhoSub W hW M c x ∈ Tsub := fun x hx => hT_inv M c x.1 hx
    rw [trace_add_of_isCompl Ssub Tsub hcompl (blockRhoSub W hW M c) hSsub_m hTsub_m]
    congr 1
    · let eS : S ≃ₗ[ℂ] Ssub :=
        { toFun := fun x => ⟨⟨x.1, hSW x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hconj : (blockRhoSub W hW M c).restrict hSsub_m =
          (eS.toLinearMap.comp (blockRhoSub S hS_inv M c)).comp eS.symm.toLinearMap := by
        apply LinearMap.ext; intro y; apply Subtype.ext; apply Subtype.ext; rfl
      rw [hconj]
      exact trace_conj_equiv eS (blockRhoSub S hS_inv M c)
    · let eT : T ≃ₗ[ℂ] Tsub :=
        { toFun := fun x => ⟨⟨x.1, hTW x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hconj : (blockRhoSub W hW M c).restrict hTsub_m =
          (eT.toLinearMap.comp (blockRhoSub T hT_inv M c)).comp eT.symm.toLinearMap := by
        apply LinearMap.ext; intro y; apply Subtype.ext; apply Subtype.ext; rfl
      rw [hconj]
      exact trace_conj_equiv eT (blockRhoSub T hT_inv M c)
  · intro γ d'
    rw [List.filter_append, List.length_append, ← hhw₁ γ d', ← hhw₂ γ d']
    let eP := Submodule.prodEquivOfIsCompl Ssub Tsub hcompl
    let Φ : W_hw_sub W γ d' ≃ₗ[ℂ] (W_hw_sub S γ d' × W_hw_sub T γ d') :=
      { toFun := fun v =>
          let pr := eP.symm v.1
          have hsum : pr.1.1.1 + pr.2.1.1 = v.1.1 := congrArg Subtype.val (eP.apply_symm_apply v.1)
          have h1_hw : (⟨pr.1.1.1, pr.1.2⟩ : S) ∈ W_hw_sub S γ d' := by
            constructor
            · intro U hU
              have hboth : (⟨matAct (blockDiag U 1) pr.1.1.1, hW U 1 _ pr.1.1.2⟩ : W) +
                  (⟨matAct (blockDiag U 1) pr.2.1.1, hW U 1 _ pr.2.1.2⟩ : W) =
                  pr.1.1 + pr.2.1 := by
                apply Subtype.ext
                change matAct (blockDiag U 1) pr.1.1.1 + matAct (blockDiag U 1) pr.2.1.1 =
                  pr.1.1.1 + pr.2.1.1
                rw [← map_add, hsum, v.2.1 U hU]
              have hdiff : (⟨matAct (blockDiag U 1) pr.1.1.1, hW U 1 _ pr.1.1.2⟩ : W) - pr.1.1 =
                  pr.2.1 - (⟨matAct (blockDiag U 1) pr.2.1.1, hW U 1 _ pr.2.1.2⟩ : W) :=
                sub_eq_sub_iff_add_eq_add.mpr (hboth.trans (add_comm _ _))
              have hmemS : (⟨matAct (blockDiag U 1) pr.1.1.1, hW U 1 _ pr.1.1.2⟩ : W) - pr.1.1 ∈ Ssub :=
                Ssub.sub_mem (hS_inv U 1 _ pr.1.2) pr.1.2
              have hmemT : (⟨matAct (blockDiag U 1) pr.1.1.1, hW U 1 _ pr.1.1.2⟩ : W) - pr.1.1 ∈ Tsub := by
                rw [hdiff]; exact Tsub.sub_mem pr.2.2 (hT_inv U 1 _ pr.2.2)
              exact sub_eq_zero.mp (congrArg Subtype.val
                (Submodule.disjoint_def.mp hcompl.1 _ hmemS hmemT))
            · intro t c
              let sc := (∏ i : Fin n, t i ^ γ i) * c ^ d'
              have hboth : (⟨matAct (blockDiag (z1 t) c) pr.1.1.1,
                    hW _ c _ pr.1.1.2⟩ : W) +
                  (⟨matAct (blockDiag (z1 t) c) pr.2.1.1,
                    hW _ c _ pr.2.1.2⟩ : W) =
                  sc • pr.1.1 + sc • pr.2.1 := by
                apply Subtype.ext
                change matAct (blockDiag (z1 t) c) pr.1.1.1 +
                    matAct (blockDiag (z1 t) c) pr.2.1.1 =
                  sc • pr.1.1.1 + sc • pr.2.1.1
                rw [← map_add, ← smul_add, hsum, v.2.2 t c]
              have hdiff : (⟨matAct (blockDiag (z1 t) c) pr.1.1.1,
                    hW _ c _ pr.1.1.2⟩ : W) - sc • pr.1.1 =
                  sc • pr.2.1 - (⟨matAct (blockDiag (z1 t) c) pr.2.1.1,
                    hW _ c _ pr.2.1.2⟩ : W) :=
                sub_eq_sub_iff_add_eq_add.mpr (hboth.trans (add_comm _ _))
              have hmemS : (⟨matAct (blockDiag (z1 t) c) pr.1.1.1,
                    hW _ c _ pr.1.1.2⟩ : W) - sc • pr.1.1 ∈ Ssub :=
                Ssub.sub_mem (hS_inv _ c _ pr.1.2) (Ssub.smul_mem sc pr.1.2)
              have hmemT : (⟨matAct (blockDiag (z1 t) c) pr.1.1.1,
                    hW _ c _ pr.1.1.2⟩ : W) - sc • pr.1.1 ∈ Tsub := by
                rw [hdiff]; exact Tsub.sub_mem (Tsub.smul_mem sc pr.2.2) (hT_inv _ c _ pr.2.2)
              exact sub_eq_zero.mp (congrArg Subtype.val
                (Submodule.disjoint_def.mp hcompl.1 _ hmemS hmemT))
          have h2_hw : (⟨pr.2.1.1, pr.2.2⟩ : T) ∈ W_hw_sub T γ d' := by
            constructor
            · intro U hU
              have htot := v.2.1 U hU; rw [← hsum, map_add, h1_hw.1 U hU] at htot
              exact add_left_cancel htot
            · intro t c
              have htot := v.2.2 t c; rw [← hsum, map_add, smul_add, h1_hw.2 t c] at htot
              exact add_left_cancel htot
          (⟨⟨pr.1.1.1, pr.1.2⟩, h1_hw⟩, ⟨⟨pr.2.1.1, pr.2.2⟩, h2_hw⟩)
        invFun := fun p =>
          ⟨⟨p.1.1.1 + p.2.1.1, W.add_mem (hSW p.1.1.2) (hTW p.2.1.2)⟩,
            ⟨fun U hU => by
              change matAct _ (p.1.1.1 + p.2.1.1) = p.1.1.1 + p.2.1.1
              rw [map_add, p.1.2.1 U hU, p.2.2.1 U hU],
             fun t c => by
              change matAct _ (p.1.1.1 + p.2.1.1) = _ • (p.1.1.1 + p.2.1.1)
              rw [map_add, p.1.2.2 t c, p.2.2.2 t c, smul_add]⟩⟩
        left_inv := fun v => by
          apply Subtype.ext; apply Subtype.ext
          exact congrArg Subtype.val (eP.apply_symm_apply v.1)
        right_inv := fun p => by
          have hin : (⟨p.1.1.1 + p.2.1.1, W.add_mem (hSW p.1.1.2) (hTW p.2.1.2)⟩ : W) =
              eP (⟨⟨p.1.1.1, hSW p.1.1.2⟩, p.1.1.2⟩,
                  ⟨⟨p.2.1.1, hTW p.2.1.2⟩, p.2.1.2⟩) := by apply Subtype.ext; rfl
          apply Prod.ext
          · apply Subtype.ext; apply Subtype.ext
            change (eP.symm ⟨p.1.1.1 + p.2.1.1, W.add_mem (hSW p.1.1.2) (hTW p.2.1.2)⟩).1.1.1 = p.1.1.1
            rw [hin, eP.symm_apply_apply]
          · apply Subtype.ext; apply Subtype.ext
            change (eP.symm ⟨p.1.1.1 + p.2.1.1, W.add_mem (hSW p.1.1.2) (hTW p.2.1.2)⟩).2.1.1 = p.2.1.1
            rw [hin, eP.symm_apply_apply]
        map_add' := fun u v => by
          apply Prod.ext
          · apply Subtype.ext; apply Subtype.ext
            change (eP.symm (u.1 + v.1)).1.1.1 = (eP.symm u.1).1.1.1 + (eP.symm v.1).1.1.1
            rw [map_add]; rfl
          · apply Subtype.ext; apply Subtype.ext
            change (eP.symm (u.1 + v.1)).2.1.1 = (eP.symm u.1).2.1.1 + (eP.symm v.1).2.1.1
            rw [map_add]; rfl
        map_smul' := fun c v => by
          apply Prod.ext
          · apply Subtype.ext; apply Subtype.ext
            change (eP.symm (c • v.1)).1.1.1 = c • (eP.symm v.1).1.1.1
            rw [map_smul]; rfl
          · apply Subtype.ext; apply Subtype.ext
            change (eP.symm (c • v.1)).2.1.1 = c • (eP.symm v.1).2.1.1
            rw [map_smul]; rfl }
    have : FiniteDimensional ℂ (W_hw_sub S γ d') :=
      Module.Finite.of_injective (W_hw_sub S γ d').subtype Subtype.val_injective
    have : FiniteDimensional ℂ (W_hw_sub T γ d') :=
      Module.Finite.of_injective (W_hw_sub T γ d').subtype Subtype.val_injective
    rw [Φ.finrank_eq]
    exact finrank_prod_sub (W_hw_sub S γ d') (W_hw_sub T γ d')

private lemma decomp_block_irred_case {n : ℕ} (lam : Partition (n + 1)) (d0 : ℕ)
    (W : Submodule ℂ (MatPoly (n + 1))) (hW_le : W ≤ V lam) (hbot : W ≠ ⊥)
    (hW : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), ∀ v ∈ W, matAct (blockDiag M c) v ∈ W)
    (hW_d0 : ∀ v ∈ W, ∀ c : ℂ, matAct (blockDiag 1 c) v = c ^ d0 • v)
    (hW_irred : ∀ T : Submodule ℂ (MatPoly (n + 1)), T ≤ W →
      (∀ U : Unitary n, ∀ v ∈ T, matAct (blockDiag U.val 1) v ∈ T) → T = ⊥ ∨ T = W) :
    ∃ L : List (Partition n × ℕ),
      (∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
        LinearMap.trace ℂ W (blockRhoSub W hW M c) =
          (L.map fun p => c ^ p.2 * traceRho p.1 M).sum) ∧
      (∀ (γ : Fin n → ℕ) (d' : ℕ),
        Module.finrank ℂ (W_hw_sub W γ d') =
          (L.filter fun p => decide (p.1.1 = γ ∧ p.2 = d')).length) := by
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  have : FiniteDimensional ℂ W :=
    Module.Finite.of_injective (Submodule.inclusion hW_le) (Submodule.inclusion_injective hW_le)
  obtain ⟨mu, e, _, _, he_inter⟩ :=
    blockIrred_equiv_V lam d0 W hW_le hbot (fun U v hv => hW U.val 1 v hv) hW_d0 hW_irred
  refine ⟨[(mu, d0)], fun M c => ?_, fun γ d' => ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hconj : blockRhoSub W hW M c =
        (e.symm.toLinearMap.comp (c ^ d0 • rho mu M)).comp e.toLinearMap := by
      apply LinearMap.ext; intro v
      apply e.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.smul_apply]
      have hfac : blockDiag M c = blockDiag M 1 * blockDiag 1 c := by
        rw [blockDiag_mul, mul_one, one_mul]
      have hact : blockRhoSub W hW M c v =
          c ^ d0 • ⟨matAct (blockDiag M 1) v.1,
            submodule_blockMatAct_inv_of_unitary W (fun U x hx => hW U.val 1 x hx) M v.1 v.2⟩ := by
        apply Subtype.ext
        change matAct (blockDiag M c) v.1 = c ^ d0 • matAct (blockDiag M 1) v.1
        rw [hfac, matAct_mul, hW_d0 v.1 v.2 c, map_smul]
      rw [hact, map_smul, he_inter M v]
    rw [hconj]
    have : FiniteDimensional ℂ (V mu) := finiteDimensional_V mu
    have htr := trace_conj_equiv e.symm (c ^ d0 • rho mu M)
    rw [LinearEquiv.symm_symm] at htr
    rw [htr, map_smul, smul_eq_mul]; rfl
  · have hiff : ∀ v : W, v ∈ W_hw_sub W γ d' ↔
        (∀ U : Matrix (Fin n) (Fin n) ℂ, IsUnitUpperTri U → rho mu U (e v) = e v) ∧
        (∀ t : Fin n → ℂ, rho mu (z1 t) (e v) = (∏ i : Fin n, t i ^ γ i) • e v) ∧
        (∀ c : ℂ, c ^ d0 • e v = c ^ d' • e v) := by
      intro v; constructor
      · rintro ⟨hU, hD⟩
        refine ⟨fun U hUtri => ?_, fun t => ?_, fun c => ?_⟩
        · rw [← he_inter U v]; congr 1; apply Subtype.ext; exact hU U hUtri
        · rw [← he_inter (z1 t) v, ← map_smul]; congr 1
          apply Subtype.ext; have := hD t 1; simpa using this
        · rw [← map_smul, ← map_smul]; congr 1; apply Subtype.ext
          have h1 := hW_d0 v.1 v.2 c
          have h2 := hD (fun _ => 1) c
          rw [Matrix.diagonal_one] at h2
          simpa [h1] using h2
      · rintro ⟨hU, hD, hc⟩
        refine ⟨fun U hUtri => ?_, fun t c => ?_⟩
        · have h1 := e.injective ((he_inter U v).trans (hU U hUtri))
          exact congrArg Subtype.val h1
        · have hfac : blockDiag (z1 t) c =
              blockDiag (z1 t) 1 * blockDiag 1 c := by
            rw [blockDiag_mul, mul_one, one_mul]
          rw [hfac, matAct_mul, hW_d0 v.1 v.2 c, map_smul]
          have h1 : (⟨matAct (blockDiag (z1 t) 1) v.1,
              submodule_blockMatAct_inv_of_unitary W (fun U x hx => hW U.val 1 x hx)
                (z1 t) v.1 v.2⟩ : W) = (∏ i : Fin n, t i ^ γ i) • v :=
            e.injective (by rw [he_inter, hD t, map_smul])
          have h1' : matAct (blockDiag (z1 t) 1) v.1 = (∏ i : Fin n, t i ^ γ i) • v.1 :=
            congrArg Subtype.val h1
          have h2 : c ^ d0 • v = c ^ d' • v := e.injective (by rw [map_smul, map_smul]; exact hc c)
          have h2' : c ^ d0 • v.1 = c ^ d' • v.1 := congrArg Subtype.val h2
          rw [h1', smul_comm, h2', smul_smul, mul_comm]
    have hhw_V : ∀ u : V mu,
        (∀ U : Matrix (Fin n) (Fin n) ℂ, IsUnitUpperTri U → rho mu U u = u) →
        u.1 = zg (matEval 1 u.1) * hwPoly mu := by
      intro u huU
      exact ldu_uniqueness mu u.1
        (fun L X hL => V_left_unitLower_inv mu u.2 L X hL)
        (fun t X => V_left_diagonal_weight mu u.2 t X)
        (fun X U hUtri => by rw [← matEval_matAct]; exact congrArg (fun x : V mu => matEval X x.1) (huU U hUtri))
    by_cases hmatch : mu.1 = γ ∧ d0 = d'
    · rcases hmatch with ⟨rfl, rfl⟩
      simp only [List.filter_cons, and_self, decide_true, ↓reduceIte, List.filter_nil,
        List.length_cons, List.length_nil, zero_add]
      let ev1 : W_hw_sub W mu.1 d0 →ₗ[ℂ] ℂ :=
        { toFun := fun v => matEval (1 : Matrix (Fin n) (Fin n) ℂ) (e v.1).1
          map_add' := fun x y => by
            change matEval 1 (e (x.1 + y.1)).1 = _
            rw [map_add]; exact map_add _ _ _
          map_smul' := fun c x => by
            change matEval 1 (e (c • x.1)).1 = _
            rw [map_smul]; exact map_smul _ _ _ }
      have hinj : qq ev1 := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        apply Subtype.ext; apply e.injective; rw [Submodule.coe_zero, map_zero]; apply Subtype.ext
        have h1 := hhw_V (e v.1) ((hiff v.1).mp v.2).1
        have hv0 : matEval (1 : Matrix (Fin n) (Fin n) ℂ) (e v.1).1 = 0 := hv
        rw [hv0, map_zero, zero_mul] at h1; exact h1
      have hle : Module.finrank ℂ (W_hw_sub W mu.1 d0) ≤ 1 := by
        calc Module.finrank ℂ (W_hw_sub W mu.1 d0)
            ≤ Module.finrank ℂ ℂ := LinearMap.finrank_le_finrank_of_injective hinj
          _ = 1 := Module.finrank_self ℂ
      let w0 : W := e.symm ⟨hwPoly mu, hwPoly_mem_V mu⟩
      have hw0_mem : w0 ∈ W_hw_sub W mu.1 d0 := by
        rw [hiff]
        have hew0 : e w0 = ⟨hwPoly mu, hwPoly_mem_V mu⟩ := e.apply_symm_apply _
        rw [hew0]
        refine ⟨fun U hU => ?_, fun t => ?_, fun _ => rfl⟩
        · apply Subtype.ext; apply matPoly_ext_eval; intro X
          change matEval X (matAct U (hwPoly mu)) = matEval X (hwPoly mu)
          rw [matEval_matAct]; exact matEval_hwPoly_mul_unitUpper_right mu X U hU
        · apply Subtype.ext; apply matPoly_ext_eval; intro X
          change matEval X (matAct (z1 t) (hwPoly mu)) =
            matEval X ((∏ i : Fin n, t i ^ mu.1 i) • hwPoly mu)
          rw [matEval_matAct, map_smul, smul_eq_mul]
          exact matEval_hwPoly_mul_diagonal_right mu X t
      have hw0_ne : (⟨w0, hw0_mem⟩ : W_hw_sub W mu.1 d0) ≠ 0 := by
        intro h0
        have hev := congrArg (fun x : W_hw_sub W mu.1 d0 => matEval (1 : Matrix (Fin n) (Fin n) ℂ) (e x.1).1) h0
        change matEval 1 (e w0).1 = matEval 1 (e 0).1 at hev
        rw [e.apply_symm_apply, map_zero] at hev
        change matEval 1 (hwPoly mu) = matEval 1 (0 : MatPoly n) at hev
        rw [matEval_hwPoly_one, map_zero] at hev
        exact one_ne_zero hev
      have hpos : 0 < Module.finrank ℂ (W_hw_sub W mu.1 d0) := finrank_pos_of_ne_zero hw0_ne
      exact le_antisymm hle hpos
    · simp only [List.filter_cons, hmatch, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.length_nil]
      have hbot_hw : W_hw_sub W γ d' = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        by_contra hv_ne
        obtain ⟨hU, hD, hc⟩ := (hiff v).mp hv
        have hev_ne : e v ≠ 0 := fun h0 => hv_ne (e.injective (by rwa [map_zero]))
        have h1 := hhw_V (e v) hU
        have hcoeff_ne : matEval (1 : Matrix (Fin n) (Fin n) ℂ) (e v).1 ≠ 0 := by
          intro h0; apply hev_ne; apply Subtype.ext; rw [h1, h0, map_zero, zero_mul]; rfl
        apply hmatch; constructor
        · ext i
          let t : Fin n → ℂ := fun j => if j = i then 2 else 1
          have hD1 := congrArg (fun u : V mu => matEval (1 : Matrix (Fin n) (Fin n) ℂ) u.1) (hD t)
          simp only [SetLike.val_smul, map_smul, smul_eq_mul] at hD1
          change matEval 1 (matAct (z1 t) (e v).1) =
            (∏ j : Fin n, t j ^ γ j) * matEval 1 (e v).1 at hD1
          conv_lhs at hD1 => rw [h1]
          rw [← zf, map_smul, map_smul, smul_eq_mul,
            matEval_matAct, matEval_hwPoly_mul_diagonal_right mu 1 t,
            matEval_hwPoly_one, mul_one, mul_comm] at hD1
          have hEq := mul_right_cancel₀ hcoeff_ne hD1
          have hp1 : (∏ j : Fin n, t j ^ mu.1 j) = (2 : ℂ) ^ mu.1 i := by
            rw [xh i]
            · simp [t]
            · intro j _ hj; simp [t, hj]
            · intro h; exact absurd (z2 i) h
          have hp2 : (∏ j : Fin n, t j ^ γ j) = (2 : ℂ) ^ γ i := by
            rw [xh i]
            · simp [t]
            · intro j _ hj; simp [t, hj]
            · intro h; exact absurd (z2 i) h
          rw [hp1, hp2] at hEq
          have hreal : (((2 : ℝ) ^ mu.1 i : ℝ) : ℂ) = (((2 : ℝ) ^ γ i : ℝ) : ℂ) := by
            push_cast; exact hEq
          have hnat : (2 : ℕ) ^ mu.1 i = (2 : ℕ) ^ γ i := by
            exact_mod_cast qi hreal
          exact jg (by norm_num : 2 ≤ 2) hnat
        · have hc2 := congrArg (fun u : V mu => matEval (1 : Matrix (Fin n) (Fin n) ℂ) u.1) (hc 2)
          simp only [SetLike.val_smul, map_smul, smul_eq_mul] at hc2
          have hEq := mul_right_cancel₀ hcoeff_ne hc2
          have hreal : (((2 : ℝ) ^ d0 : ℝ) : ℂ) = (((2 : ℝ) ^ d' : ℝ) : ℂ) := by
            push_cast; exact hEq
          have hnat : (2 : ℕ) ^ d0 = (2 : ℕ) ^ d' := by
            exact_mod_cast qi hreal
          exact jg (by norm_num : 2 ≤ 2) hnat
      rw [hbot_hw, finrank_bot]

private lemma decomp_block_submodule {n : ℕ} (lam : Partition (n + 1)) :
    ∀ k : ℕ, ∀ W : Submodule ℂ (MatPoly (n + 1)),
      W ≤ V lam → Module.finrank ℂ W = k →
      (hW : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), ∀ v ∈ W, matAct (blockDiag M c) v ∈ W) →
      ∃ L : List (Partition n × ℕ),
        (∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
          LinearMap.trace ℂ W (blockRhoSub W hW M c) =
            (L.map fun p => c ^ p.2 * traceRho p.1 M).sum) ∧
        (∀ (γ : Fin n → ℕ) (d : ℕ),
          Module.finrank ℂ (W_hw_sub W γ d) =
            (L.filter fun p => decide (p.1.1 = γ ∧ p.2 = d)).length) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W hW_le hk hW
    have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
    have : FiniteDimensional ℂ W :=
      Module.Finite.of_injective (Submodule.inclusion hW_le) (Submodule.inclusion_injective hW_le)
    by_cases hbot : W = ⊥
    · refine ⟨[], fun M c => ?_, fun γ d => ?_⟩
      · subst hbot
        simp only [List.map_nil, List.sum_nil]
        rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ (⊥ : Submodule ℂ (MatPoly (n + 1))))]
        simp only [qc, qz]
        refine zh fun i _ => ?_
        have h0 : Module.finrank ℂ (⊥ : Submodule ℂ (MatPoly (n + 1))) = 0 := finrank_bot _ _
        exact absurd i.isLt (by omega)
      · subst hbot
        have h0 : Module.finrank ℂ (W_hw_sub (⊥ : Submodule ℂ (MatPoly (n + 1))) γ d) = 0 := by
          have hle : Module.finrank ℂ (W_hw_sub (⊥ : Submodule ℂ (MatPoly (n + 1))) γ d) ≤
              Module.finrank ℂ (⊥ : Submodule ℂ (MatPoly (n + 1))) := Submodule.finrank_le _
          rw [finrank_bot] at hle; omega
        simp [h0]
    · by_cases hsplit : ∃ S : Submodule ℂ (MatPoly (n + 1)),
          S ≤ W ∧ S ≠ ⊥ ∧ S ≠ W ∧
          (∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), ∀ v ∈ S, matAct (blockDiag M c) v ∈ S)
      · obtain ⟨S, hSW, hS_ne, hS_neW, hS_inv⟩ := hsplit
        by_cases hhom : ∃ d : ℕ, ∀ v ∈ W, ∀ c : ℂ, matAct (blockDiag 1 c) v = c ^ d • v
        · obtain ⟨d, hWd⟩ := hhom
          let Ssub : Submodule ℂ W := S.comap W.subtype
          have hSsub_U : ∀ U : Unitary n, ∀ v ∈ Ssub,
              (⟨matAct (blockDiag U.val 1) v.1, hW U.val 1 v.1 v.2⟩ : W) ∈ Ssub :=
            fun U v hv => hS_inv U.val 1 v.1 hv
          obtain ⟨Tsub, hTsub_U, hcompl⟩ :=
            exists_blockUnitary_compl (fun U v hv => hW U.val 1 v hv) Ssub hSsub_U
          let T : Submodule ℂ (MatPoly (n + 1)) := Tsub.map W.subtype
          have hTW : T ≤ W := by rintro _ ⟨v, _, rfl⟩; exact v.2
          have hT_comap : T.comap W.subtype = Tsub := by
            ext x; constructor
            · rintro ⟨y, hyT, hyx⟩; exact Subtype.ext hyx ▸ hyT
            · intro hx; exact ⟨x, hx, rfl⟩
          have hT_U : ∀ U : Unitary n, ∀ v ∈ T, matAct (blockDiag U.val 1) v ∈ T := by
            rintro U _ ⟨v, hvT, rfl⟩; exact ⟨_, hTsub_U U v hvT, rfl⟩
          have hT_inv : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
              ∀ v ∈ T, matAct (blockDiag M c) v ∈ T := by
            intro M c v hv
            have hfac : blockDiag M c = blockDiag M 1 * blockDiag 1 c := by
              rw [blockDiag_mul, mul_one, one_mul]
            rw [hfac, matAct_mul, hWd v (hTW hv) c, map_smul]
            exact T.smul_mem _ (submodule_blockMatAct_inv_of_unitary T hT_U M v hv)
          have hS_lt : Module.finrank ℂ S < k := by
            rw [← hk]
            have hSsub_lt : Module.finrank ℂ Ssub < Module.finrank ℂ W := by
              rw [← finrank_top ℂ W]
              refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top ?_)
              intro htop; apply hS_neW
              refine le_antisymm hSW fun v hv => ?_
              have : (⟨v, hv⟩ : W) ∈ Ssub := by rw [htop]; trivial
              exact this
            have heq : Module.finrank ℂ S = Module.finrank ℂ Ssub :=
              (LinearEquiv.mk ⟨⟨fun x => ⟨⟨x.1, hSW x.2⟩, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
                (fun y => ⟨y.1.1, y.2⟩) (fun _ => rfl) (fun _ => rfl)).finrank_eq
            omega
          have hT_lt : Module.finrank ℂ T < k := by
            rw [← hk]
            have hrank_add := Submodule.finrank_sup_add_finrank_inf_eq Ssub Tsub
            rw [codisjoint_iff.mp hcompl.2, disjoint_iff.mp hcompl.1, finrank_top, finrank_bot,
              add_zero] at hrank_add
            have hS_pos : 0 < Module.finrank ℂ Ssub := by
              obtain ⟨v0, hv0S, hv0_ne⟩ : ∃ v0 ∈ S, v0 ≠ 0 := by
                by_contra hall; push Not at hall; exact hS_ne ((Submodule.eq_bot_iff _).mpr hall)
              exact finrank_pos_of_ne_zero (x := (⟨⟨v0, hSW hv0S⟩, hv0S⟩ : Ssub))
                fun h => hv0_ne (congrArg (fun x : Ssub => x.1.1) h)
            have heq : Module.finrank ℂ T = Module.finrank ℂ Tsub := by
              let e : T ≃ₗ[ℂ] Tsub :=
                { toFun := fun x => ⟨⟨x.1, hTW x.2⟩, by
                    obtain ⟨y, hyT, hyx⟩ := x.2
                    have heq : (⟨x.1, hTW x.2⟩ : W) = y := Subtype.ext (show x.1 = y.1 from hyx.symm)
                    exact heq.symm ▸ hyT⟩
                  invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              exact e.finrank_eq
            omega
          obtain ⟨L₁, htr₁, hhw₁⟩ := ih _ hS_lt S (hSW.trans hW_le) rfl hS_inv
          obtain ⟨L₂, htr₂, hhw₂⟩ := ih _ hT_lt T (hTW.trans hW_le) rfl hT_inv
          exact ⟨L₁ ++ L₂, decomp_block_combine_isCompl W S T hSW hTW (hT_comap.symm ▸ hcompl)
            hW hS_inv hT_inv L₁ L₂ htr₁ htr₂ hhw₁ hhw₂⟩
        · obtain ⟨v0, hv0W, hv0_ne⟩ : ∃ v0 ∈ W, v0 ≠ 0 := by
            by_contra hall; push Not at hall; exact hbot ((Submodule.eq_bot_iff _).mpr hall)
          obtain ⟨s0, hs0⟩ := xw.mpr hv0_ne
          let d0 : ℕ := colDegree s0 (Fin.last n)
          let Wd : Submodule ℂ (MatPoly (n + 1)) :=
            { carrier := {v ∈ W | ∀ c : ℂ, matAct (blockDiag 1 c) v = c ^ d0 • v}
              add_mem' := fun {x y} hx hy =>
                ⟨W.add_mem hx.1 hy.1, fun c => by rw [map_add, hx.2 c, hy.2 c, smul_add]⟩
              zero_mem' := ⟨W.zero_mem, fun c => by simp⟩
              smul_mem' := fun a {x} hx =>
                ⟨W.smul_mem a hx.1, fun c => by rw [map_smul, hx.2 c, smul_comm]⟩ }
          let Wrest : Submodule ℂ (MatPoly (n + 1)) :=
            { carrier := {v ∈ W | lastColComp d0 v = 0}
              add_mem' := fun {x y} hx hy =>
                ⟨W.add_mem hx.1 hy.1, by
                  apply zz; intro s
                  rw [lastColComp_coeff, MvPolynomial.coeff_add, x8]
                  have h1 := congrArg (z3 s) hx.2
                  have h2 := congrArg (z3 s) hy.2
                  rw [lastColComp_coeff, x8] at h1 h2
                  split_ifs at h1 h2 ⊢ <;> simp [h1, h2]⟩
              zero_mem' := ⟨W.zero_mem, by simp [lastColComp]⟩
              smul_mem' := fun a {x} hx =>
                ⟨W.smul_mem a hx.1, by
                  apply zz; intro s
                  rw [lastColComp_coeff, zs, smul_eq_mul, x8]
                  have h1 := congrArg (z3 s) hx.2
                  rw [lastColComp_coeff, x8] at h1
                  split_ifs at h1 ⊢ <;> simp [h1]⟩ }
          have hWd_le : Wd ≤ W := fun _ hv => hv.1
          have hWrest_le : Wrest ≤ W := fun _ hv => hv.1
          have hWd_inv : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
              ∀ v ∈ Wd, matAct (blockDiag M c) v ∈ Wd := by
            intro M c v hv
            refine ⟨hW M c v hv.1, fun c' => ?_⟩
            have hcomm : blockDiag 1 c' * blockDiag M c = blockDiag M c * blockDiag 1 c' := by
              rw [blockDiag_mul, blockDiag_mul, one_mul, mul_one, mul_comm c' c]
            rw [← matAct_mul, hcomm, matAct_mul, hv.2 c', map_smul]
          have hWrest_inv : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
              ∀ v ∈ Wrest, matAct (blockDiag M c) v ∈ Wrest := by
            intro M c v hv
            refine ⟨hW M c v hv.1, ?_⟩
            have hfac : blockDiag M c = blockDiag M 1 * blockDiag 1 c := by
              rw [blockDiag_mul, mul_one, one_mul]
            rw [hfac, matAct_mul, lastColComp_matAct_blockDiag_comm]
            have hcomm_c : lastColComp d0 (matAct (blockDiag 1 c) v) = c ^ d0 • lastColComp d0 v := by
              apply zz; intro s
              have hsum_v : matAct (blockDiag 1 c) v =
                  ∑ d' ∈ v.support.image (fun s' => colDegree s' (Fin.last n)),
                    c ^ d' • lastColComp d' v := by
                conv_lhs => rw [← sum_lastColComp v]
                rw [map_sum]
                exact z4 rfl fun d' _ => matAct_blockDiag_one_lastColComp d' c v
              rw [lastColComp_coeff, zs, smul_eq_mul, lastColComp_coeff]
              by_cases hsd : colDegree s (Fin.last n) = d0
              · rw [if_pos hsd, if_pos hsd, hsum_v, zq]
                by_cases hs_in : s ∈ v.support
                · have hmem : d0 ∈ v.support.image (fun s' => colDegree s' (Fin.last n)) :=
                    zi.mpr ⟨s, hs_in, hsd⟩
                  rw [zt d0 hmem]
                  · rw [zs, smul_eq_mul, lastColComp_coeff, if_pos hsd]
                  · intro d' _ hd'
                    rw [zs, smul_eq_mul, lastColComp_coeff,
                      if_neg (by omega), mul_zero]
                · have h0' : z3 s v = 0 := zw.mp hs_in
                  rw [h0', mul_zero]
                  refine zh fun d' _ => ?_
                  rw [zs, smul_eq_mul, lastColComp_coeff]
                  split_ifs <;> simp [h0']
              · rw [if_neg hsd, if_neg hsd, mul_zero]
            rw [hcomm_c, hv.2, smul_zero, map_zero]
          let Ssub : Submodule ℂ W := Wd.comap W.subtype
          let Tsub : Submodule ℂ W := Wrest.comap W.subtype
          have hcompl : IsCompl Ssub Tsub := by
            constructor
            · rw [Submodule.disjoint_def]
              intro x hxS hxT
              apply Subtype.ext
              have hlc : lastColComp d0 x.1 = x.1 := by
                apply zz; intro s
                rw [lastColComp_coeff]
                by_cases hs : s ∈ x.1.support
                · have hdeg : colDegree s (Fin.last n) = d0 := by
                    by_contra hne
                    have hsum_x : matAct (blockDiag 1 (2 : ℂ)) x.1 =
                        ∑ d' ∈ x.1.support.image (fun s' => colDegree s' (Fin.last n)),
                          (2 : ℂ) ^ d' • lastColComp d' x.1 := by
                      conv_lhs => rw [← sum_lastColComp x.1]
                      rw [map_sum]
                      exact z4 rfl fun d' _ => matAct_blockDiag_one_lastColComp d' 2 x.1
                    have hc := congrArg (z3 s) (hxS.2 2)
                    simp only [Submodule.coe_subtype] at hc
                    rw [hsum_x, zq, zs, smul_eq_mul] at hc
                    have hmem : colDegree s (Fin.last n) ∈
                        x.1.support.image (fun s' => colDegree s' (Fin.last n)) :=
                      zi.mpr ⟨s, hs, rfl⟩
                    rw [zt (colDegree s (Fin.last n)) hmem] at hc
                    · rw [zs, smul_eq_mul, lastColComp_coeff, if_pos rfl] at hc
                      have hpow := mul_right_cancel₀ (zp.mp hs) hc
                      have hreal : (((2 : ℝ) ^ colDegree s (Fin.last n) : ℝ) : ℂ) =
                          (((2 : ℝ) ^ d0 : ℝ) : ℂ) := by push_cast; exact hpow
                      have hnat : (2 : ℕ) ^ colDegree s (Fin.last n) = (2 : ℕ) ^ d0 := by
                        exact_mod_cast qi hreal
                      exact hne (jg (by norm_num : 2 ≤ 2) hnat)
                    · intro d' _ hd'
                      rw [zs, smul_eq_mul, lastColComp_coeff,
                        if_neg (Ne.symm hd'), mul_zero]
                  rw [if_pos hdeg]
                · rw [zw.mp hs]; split_ifs <;> rfl
              exact hlc.symm.trans hxT.2
            · rw [codisjoint_iff, eq_top_iff]
              intro x _
              have hx_lc : lastColComp d0 x.1 ∈ W :=
                lastColComp_mem_of_c_inv W (fun c v hv => hW 1 c v hv) x.2 d0
              have hx1 : (⟨lastColComp d0 x.1, hx_lc⟩ : W) ∈ Ssub :=
                ⟨hx_lc, fun c => matAct_blockDiag_one_lastColComp d0 c x.1⟩
              have hx2 : (⟨x.1 - lastColComp d0 x.1, W.sub_mem x.2 hx_lc⟩ : W) ∈ Tsub := by
                refine ⟨W.sub_mem x.2 hx_lc, ?_⟩
                apply zz; intro s
                simp only [Submodule.coe_subtype]
                rw [lastColComp_coeff, jj, lastColComp_coeff,
                  x8]
                split_ifs <;> simp
              have hadd : x = ⟨lastColComp d0 x.1, hx_lc⟩ +
                  ⟨x.1 - lastColComp d0 x.1, W.sub_mem x.2 hx_lc⟩ := by
                apply Subtype.ext; simp
              rw [hadd]
              exact Submodule.add_mem_sup hx1 hx2
          have hWd_ne : Wd ≠ ⊥ := by
            intro h0
            have hlc_in : lastColComp d0 v0 ∈ Wd :=
              ⟨lastColComp_mem_of_c_inv W (fun c v hv => hW 1 c v hv) hv0W d0,
               fun c => matAct_blockDiag_one_lastColComp d0 c v0⟩
            rw [h0] at hlc_in
            have hc := congrArg (z3 s0) hlc_in
            rw [lastColComp_coeff, if_pos rfl, x8] at hc
            exact zp.mp hs0 hc
          have hWd_neW : Wd ≠ W := by
            intro hEq
            apply hhom; refine ⟨d0, fun v hv c => ?_⟩
            have hv' : v ∈ Wd := by rw [hEq]; exact hv
            exact hv'.2 c
          have hWd_lt : Module.finrank ℂ Wd < k := by
            rw [← hk]
            have hSsub_lt : Module.finrank ℂ Ssub < Module.finrank ℂ W := by
              rw [← finrank_top ℂ W]
              refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top ?_)
              intro htop; apply hWd_neW
              refine le_antisymm hWd_le fun v hv => ?_
              have : (⟨v, hv⟩ : W) ∈ Ssub := by rw [htop]; trivial
              exact this
            have heq : Module.finrank ℂ Wd = Module.finrank ℂ Ssub :=
              (LinearEquiv.mk ⟨⟨fun x => ⟨⟨x.1, hWd_le x.2⟩, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
                (fun y => ⟨y.1.1, y.2⟩) (fun _ => rfl) (fun _ => rfl)).finrank_eq
            omega
          have hWrest_lt : Module.finrank ℂ Wrest < k := by
            rw [← hk]
            have hrank_add := Submodule.finrank_sup_add_finrank_inf_eq Ssub Tsub
            rw [codisjoint_iff.mp hcompl.2, disjoint_iff.mp hcompl.1, finrank_top, finrank_bot,
              add_zero] at hrank_add
            have hS_pos : 0 < Module.finrank ℂ Ssub := by
              obtain ⟨u0, hu0, hu0_ne⟩ : ∃ u0 ∈ Wd, u0 ≠ 0 := by
                by_contra hall; push Not at hall; exact hWd_ne ((Submodule.eq_bot_iff _).mpr hall)
              exact finrank_pos_of_ne_zero (x := (⟨⟨u0, hWd_le hu0⟩, hu0⟩ : Ssub))
                fun h => hu0_ne (congrArg (fun x : Ssub => x.1.1) h)
            have heq : Module.finrank ℂ Wrest = Module.finrank ℂ Tsub :=
              (LinearEquiv.mk ⟨⟨fun x => ⟨⟨x.1, hWrest_le x.2⟩, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
                (fun y => ⟨y.1.1, y.2⟩) (fun _ => rfl) (fun _ => rfl)).finrank_eq
            omega
          obtain ⟨L₁, htr₁, hhw₁⟩ := ih _ hWd_lt Wd (hWd_le.trans hW_le) rfl hWd_inv
          obtain ⟨L₂, htr₂, hhw₂⟩ := ih _ hWrest_lt Wrest (hWrest_le.trans hW_le) rfl hWrest_inv
          exact ⟨L₁ ++ L₂, decomp_block_combine_isCompl W Wd Wrest hWd_le hWrest_le hcompl
            hW hWd_inv hWrest_inv L₁ L₂ htr₁ htr₂ hhw₁ hhw₂⟩
      · obtain ⟨v0, hv0W, hv0_ne⟩ : ∃ v0 ∈ W, v0 ≠ 0 := by
          by_contra hall; push Not at hall; exact hbot ((Submodule.eq_bot_iff _).mpr hall)
        obtain ⟨s0, hs0⟩ := xw.mpr hv0_ne
        let d0 : ℕ := colDegree s0 (Fin.last n)
        let Wd : Submodule ℂ (MatPoly (n + 1)) :=
          { carrier := {v ∈ W | ∀ c : ℂ, matAct (blockDiag 1 c) v = c ^ d0 • v}
            add_mem' := fun {x y} hx hy =>
              ⟨W.add_mem hx.1 hy.1, fun c => by rw [map_add, hx.2 c, hy.2 c, smul_add]⟩
            zero_mem' := ⟨W.zero_mem, fun c => by simp⟩
            smul_mem' := fun a {x} hx =>
              ⟨W.smul_mem a hx.1, fun c => by rw [map_smul, hx.2 c, smul_comm]⟩ }
        have hWd_inv : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
            ∀ v ∈ Wd, matAct (blockDiag M c) v ∈ Wd := by
          intro M c v hv
          refine ⟨hW M c v hv.1, fun c' => ?_⟩
          have hcomm : blockDiag 1 c' * blockDiag M c = blockDiag M c * blockDiag 1 c' := by
            rw [blockDiag_mul, blockDiag_mul, one_mul, mul_one, mul_comm c' c]
          rw [← matAct_mul, hcomm, matAct_mul, hv.2 c', map_smul]
        have hWd_ne : Wd ≠ ⊥ := by
          intro h0
          have hlc : lastColComp d0 v0 ∈ Wd :=
            ⟨lastColComp_mem_of_c_inv W (fun c v hv => hW 1 c v hv) hv0W d0,
             fun c => matAct_blockDiag_one_lastColComp d0 c v0⟩
          rw [h0] at hlc
          have hc := congrArg (z3 s0) hlc
          rw [lastColComp_coeff, if_pos rfl, x8] at hc
          exact zp.mp hs0 hc
        have hWd_eq : Wd = W := by
          by_contra hne
          exact hsplit ⟨Wd, fun _ hv => hv.1, hWd_ne, hne, hWd_inv⟩
        have hW_d0 : ∀ v ∈ W, ∀ c : ℂ, matAct (blockDiag 1 c) v = c ^ d0 • v := fun v hv =>
          (hWd_eq ▸ hv : v ∈ Wd).2
        have hW_irred : ∀ T : Submodule ℂ (MatPoly (n + 1)), T ≤ W →
            (∀ U : Unitary n, ∀ v ∈ T, matAct (blockDiag U.val 1) v ∈ T) → T = ⊥ ∨ T = W := by
          intro T hTW hTU
          by_contra hboth
          push Not at hboth
          refine hsplit ⟨T, hTW, hboth.1, hboth.2, fun M c v hv => ?_⟩
          have hfac : blockDiag M c = blockDiag M 1 * blockDiag 1 c := by
            rw [blockDiag_mul, mul_one, one_mul]
          rw [hfac, matAct_mul, hW_d0 v (hTW hv) c, map_smul]
          exact T.smul_mem _ (submodule_blockMatAct_inv_of_unitary T hTU M v hv)
        exact decomp_block_irred_case lam d0 W hW_le hbot hW hW_d0 hW_irred

private def interlacingFinset {n : ℕ} (lam : Partition (n + 1)) : Finset (Partition n) :=
  let M := lam.1 0 + 1
  let all : Finset (Fin n → ℕ) :=
    xx (fun f : Fin n → Fin M => fun i => (f i).val) zb
  (all.filter fun γ => ∀ i : Fin n, lam.1 i.succ ≤ γ i ∧ γ i ≤ lam.1 i.castSucc).attach.image
    fun ⟨γ, hγ⟩ =>
      ⟨γ, by
        have hInt := (z8.mp hγ).2
        intro a b hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (hInt b).2 (le_trans (lam.2 (hlt : a.succ ≤ b.castSucc)) (hInt a).1)⟩

private lemma mem_interlacingFinset_iff {n : ℕ} (lam : Partition (n + 1)) (mu : Partition n) :
    mu ∈ interlacingFinset lam ↔ Interlaces mu lam := by
  dsimp only [interlacingFinset, Interlaces]
  constructor
  · intro hmem
    obtain ⟨⟨γ, hγ⟩, _, hEq⟩ := zi.mp hmem
    have hγ' : γ = mu.1 := congrArg Subtype.val hEq
    rw [← hγ']; exact (z8.mp hγ).2
  · intro hInt
    have hmu_filt : mu.1 ∈ (xx (fun f : Fin n → Fin (lam.1 0 + 1) => fun i => (f i).val)
        zb).filter (fun γ => ∀ i : Fin n, lam.1 i.succ ≤ γ i ∧ γ i ≤ lam.1 i.castSucc) := by
      refine z8.mpr ⟨zi.mpr ?_, hInt⟩
      refine ⟨fun i => ⟨mu.1 i, ?_⟩, z2 _, rfl⟩
      have h1 : mu.1 i ≤ lam.1 i.castSucc := (hInt i).2
      have h2 : lam.1 i.castSucc ≤ lam.1 0 := lam.2 (Fin.zero_le _)
      omega
    exact zi.mpr ⟨⟨mu.1, hmu_filt⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma trace_rho_blockDiag {n : ℕ} (lam : Partition (n + 1))
    (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    LinearMap.trace ℂ (V lam) (rho lam (blockDiag M c)) =
      ∑ mu ∈ interlacingFinset lam,
        c ^ (partSum lam - partSum mu) * LinearMap.trace ℂ (V mu) (rho mu M) := by
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  have hV_inv : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (a : ℂ), ∀ v ∈ V lam, matAct (blockDiag A a) v ∈ V lam :=
    fun A a _ hv => matAct_mem_V lam (blockDiag A a) hv
  obtain ⟨L, htr, hhw⟩ := decomp_block_submodule lam (Module.finrank ℂ (V lam)) (V lam) le_rfl rfl hV_inv
  have hrho_eq : rho lam (blockDiag M c) = blockRhoSub (V lam) hV_inv M c := rfl
  rw [hrho_eq, htr M c]
  -- Show `L` contains each `(mu, partSum lam - partSum mu)` with `Interlaces mu lam` exactly once, and nothing else!
  have hcount : ∀ p : Partition n × ℕ,
      (L.filter fun q => decide (q = p)).length =
        if Interlaces p.1 lam ∧ p.2 = partSum lam - partSum p.1 then 1 else 0 := by
    intro p
    have hfilt_eq : (L.filter fun q => decide (q = p)) =
        (L.filter fun q => decide (q.1.1 = p.1.1 ∧ q.2 = p.2)) := by
      congr 1; ext q
      simp only [decide_eq_decide]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) h2
    rw [hfilt_eq, ← hhw p.1.1 p.2]
    have hsub_eq : W_hw_sub (V lam) p.1.1 p.2 = W_hw lam p.1.1 p.2 := rfl
    rw [hsub_eq]
    by_cases hp : Interlaces p.1 lam ∧ p.2 = partSum lam - partSum p.1
    · rw [if_pos hp, hp.2]
      exact finrank_W_hw_of_interlaces lam p.1 hp.1
    · rw [if_neg hp]
      have hbot : W_hw lam p.1.1 p.2 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        by_contra hv_ne
        obtain ⟨hInt, hd⟩ := W_hw_constraints lam p.1.1 p.2 hv hv_ne
        exact hp ⟨hInt, hd⟩
      rw [hbot, finrank_bot]
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro p
    have hc : L.count p = (L.filter fun q => decide (q = p)).length := by
      rw [List.count_eq_length_filter]
      congr 1; apply List.filter_congr; intro q _
      exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
    rw [hc, hcount p]
    split_ifs <;> omega
  have htoFinset : L.toFinset = (interlacingFinset lam).image (fun mu => (mu, partSum lam - partSum mu)) := by
    ext p
    rw [List.mem_toFinset, zi]
    constructor
    · intro hpL
      have hpos : 0 < (L.filter fun q => decide (q = p)).length := by
        refine List.length_pos_iff.mpr ?_
        intro hemp
        have hmem : p ∈ L.filter (fun q => decide (q = p)) :=
          List.mem_filter.mpr ⟨hpL, decide_eq_true rfl⟩
        rw [hemp] at hmem; exact List.not_mem_nil hmem
      rw [hcount p] at hpos
      split_ifs at hpos with hcond
      · exact ⟨p.1, (mem_interlacingFinset_iff lam p.1).mpr hcond.1, Prod.ext rfl hcond.2.symm⟩
      · omega
    · rintro ⟨mu, hmu, rfl⟩
      have hInt : Interlaces mu lam := (mem_interlacingFinset_iff lam mu).mp hmu
      have h1 : (L.filter fun q => decide (q = (mu, partSum lam - partSum mu))).length = 1 := by
        rw [hcount]; exact if_pos ⟨hInt, rfl⟩
      have hne : (L.filter fun q => decide (q = (mu, partSum lam - partSum mu))) ≠ [] :=
        List.length_pos_iff.mp (by omega)
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hqL, hqeq⟩ := List.mem_filter.mp hq
      rwa [of_decide_eq_true hqeq] at hqL
  have hsum_eq : (L.map fun p => c ^ p.2 * traceRho p.1 M).sum =
      ∑ p ∈ L.toFinset, c ^ p.2 * traceRho p.1 M := by
    exact (List.sum_toFinset _ hnodup).symm
  rw [hsum_eq, htoFinset, j7]
  · rfl
  · intro a _ b _ h; exact congrArg Prod.fst h

/-! #### Alternating Interlacing Sum and Integral Equality -/

private lemma sum_Icc_neg_one_pow (b a : ℕ) (hba : b ≤ a) :
    ∑ x ∈ j3 b a, (-1 : ℂ) ^ (a - x) = if Even (a - b) then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
  have hsub : b + k - b = k := Nat.add_sub_cancel_left b k
  rw [hsub]
  clear hba hsub
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : j3 b (b + (k + 1)) = insert (b + (k + 1)) (j3 b (b + k)) := by
      ext x; simp only [Finset.mem_Icc, xj]; omega
    have hnot : b + (k + 1) ∉ j3 b (b + k) := by simp
    rw [hIcc, xi hnot, Nat.sub_self, pow_zero]
    have hshift : ∑ x ∈ j3 b (b + k), (-1 : ℂ) ^ (b + (k + 1) - x) =
        (-1 : ℂ) * ∑ x ∈ j3 b (b + k), (-1 : ℂ) ^ (b + k - x) := by
      rw [xo]
      refine z4 rfl fun x hx => ?_
      have hxle : x ≤ b + k := (Finset.mem_Icc.mp hx).2
      have h1 : b + (k + 1) - x = (b + k - x) + 1 := by omega
      rw [h1, pow_succ, mul_comm]
    rw [hshift, ih]
    by_cases hk : Even k
    · have hnot' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_pos hk, if_neg hnot']; ring
    · have hev' : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_neg hk, if_pos hev']; ring

private lemma sum_interlacing_neg_one_pow {n : ℕ} (lam : Partition (n + 1)) :
    ∑ mu ∈ interlacingFinset lam, (-1 : ℂ) ^ (partSum lam - partSum mu) =
      (if ∀ i : Fin (n + 1), Even (lam.1 i) then (1 : ℂ) else 0) -
        (if ∀ i : Fin (n + 1), Odd (lam.1 i) then (1 : ℂ) else 0) := by
  let box : Finset (Fin n → ℕ) :=
    Fintype.piFinset fun i : Fin n => j3 (lam.1 i.succ) (lam.1 i.castSucc)
  have hbij : ∑ mu ∈ interlacingFinset lam, (-1 : ℂ) ^ (partSum lam - partSum mu) =
      ∑ γ ∈ box, (-1 : ℂ) ^ (lam.1 (Fin.last n) + ∑ i : Fin n, (lam.1 i.castSucc - γ i)) := by
    refine Finset.sum_bij
      (fun mu _ => mu.1)
      (fun mu hmu => by
        rw [Fintype.mem_piFinset]
        intro i; exact Finset.mem_Icc.mpr ((mem_interlacingFinset_iff lam mu).mp hmu i))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun γ hγ => ?_)
      (fun mu hmu => ?_)
    · have hInt : ∀ i : Fin n, lam.1 i.succ ≤ γ i ∧ γ i ≤ lam.1 i.castSucc :=
        fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hγ i)
      have hanti : Antitone γ := by
        intro a b hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (hInt b).2 (le_trans (lam.2 (hlt : a.succ ≤ b.castSucc)) (hInt a).1)
      exact ⟨⟨γ, hanti⟩, (mem_interlacingFinset_iff lam ⟨γ, hanti⟩).mpr hInt, rfl⟩
    · congr 1
      have hInt := (mem_interlacingFinset_iff lam mu).mp hmu
      have hsum_sub : (∑ i : Fin n, (lam.1 i.castSucc - mu.1 i)) + partSum mu =
          ∑ i : Fin n, lam.1 i.castSucc := by
        dsimp only [partSum]; rw [← x4]
        exact z4 rfl fun i _ => qp (hInt i).2
      have hpart : partSum lam = (∑ i : Fin n, lam.1 i.castSucc) + lam.1 (Fin.last n) :=
        Fin.sum_univ_castSucc _
      omega
  rw [hbij]
  have hfactor : ∑ γ ∈ box, (-1 : ℂ) ^ (lam.1 (Fin.last n) + ∑ i : Fin n, (lam.1 i.castSucc - γ i)) =
      (-1 : ℂ) ^ lam.1 (Fin.last n) *
        ∏ i : Fin n, ∑ x ∈ j3 (lam.1 i.succ) (lam.1 i.castSucc),
          (-1 : ℂ) ^ (lam.1 i.castSucc - x) := by
    have hsplit : ∀ γ : Fin n → ℕ,
        (-1 : ℂ) ^ (lam.1 (Fin.last n) + ∑ i : Fin n, (lam.1 i.castSucc - γ i)) =
        (-1 : ℂ) ^ lam.1 (Fin.last n) * ∏ i : Fin n, (-1 : ℂ) ^ (lam.1 i.castSucc - γ i) := by
      intro γ; rw [pow_add, xc]
    simp_rw [hsplit, ← xo]
    congr 1
    exact (Finset.prod_univ_sum (fun i : Fin n => j3 (lam.1 i.succ) (lam.1 i.castSucc))
      (fun i x => (-1 : ℂ) ^ (lam.1 i.castSucc - x))).symm
  rw [hfactor]
  have hprod_eval : (∏ i : Fin n, ∑ x ∈ j3 (lam.1 i.succ) (lam.1 i.castSucc),
        (-1 : ℂ) ^ (lam.1 i.castSucc - x)) =
      ∏ i : Fin n, if Even (lam.1 i.castSucc - lam.1 i.succ) then (1 : ℂ) else 0 := by
    refine zm rfl fun i _ =>
      sum_Icc_neg_one_pow (lam.1 i.succ) (lam.1 i.castSucc) (lam.2 (Fin.castSucc_lt_succ (i := i)).le)
  rw [hprod_eval]
  by_cases hsame : ∀ i : Fin n, Even (lam.1 i.castSucc - lam.1 i.succ)
  · have hprod1 : (∏ i : Fin n, if Even (lam.1 i.castSucc - lam.1 i.succ) then (1 : ℂ) else 0) = 1 :=
      xa fun i _ => if_pos (hsame i)
    rw [hprod1, mul_one]
    have hall_parity : ∀ j : Fin (n + 1), Even (lam.1 j) ↔ Even (lam.1 (Fin.last n)) := by
      intro j
      have hstep : ∀ k : ℕ, ∀ hk : k < n + 1,
          Even (lam.1 ⟨n - k, by omega⟩) ↔ Even (lam.1 (Fin.last n)) := by
        intro k
        induction k with
        | zero => intro _; have : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
                  rw [this]
        | succ k ih =>
          intro hk
          let i : Fin n := ⟨n - (k + 1), by omega⟩
          have hi_cast : i.castSucc = ⟨n - (k + 1), by omega⟩ := by ext; rfl
          have hi_succ : i.succ = ⟨n - k, by omega⟩ := by ext; dsimp [i]; omega
          have hle : lam.1 i.succ ≤ lam.1 i.castSucc := lam.2 (Fin.castSucc_lt_succ (i := i)).le
          have hev := hsame i
          rw [Nat.even_sub hle] at hev
          rw [← hi_cast, hev, hi_succ]
          exact ih (by omega)
      have hj : j = ⟨n - (n - j.val), by omega⟩ := by ext; dsimp; omega
      rw [hj]
      exact hstep (n - j.val) (by omega)
    by_cases hlast : Even (lam.1 (Fin.last n))
    · have hall_ev : ∀ j : Fin (n + 1), Even (lam.1 j) := fun j => (hall_parity j).mpr hlast
      have hnot_odd : ¬ ∀ j : Fin (n + 1), Odd (lam.1 j) := fun h =>
        (q8.mpr (h (Fin.last n))) hlast
      rw [if_pos hall_ev, if_neg hnot_odd, hlast.neg_one_pow, sub_zero]
    · have hlast_odd : Odd (lam.1 (Fin.last n)) := q8.mp hlast
      have hall_odd : ∀ j : Fin (n + 1), Odd (lam.1 j) := fun j =>
        q8.mp (fun h => hlast ((hall_parity j).mp h))
      have hnot_ev : ¬ ∀ j : Fin (n + 1), Even (lam.1 j) := fun h => hlast (h (Fin.last n))
      rw [if_neg hnot_ev, if_pos hall_odd, hlast_odd.neg_one_pow, zero_sub]
  · push Not at hsame
    obtain ⟨i0, hi0⟩ := hsame
    have hprod0 : (∏ i : Fin n, if Even (lam.1 i.castSucc - lam.1 i.succ) then (1 : ℂ) else 0) = 0 :=
      qn (z2 i0) (if_neg hi0)
    rw [hprod0, mul_zero]
    have hnot_ev : ¬ ∀ j : Fin (n + 1), Even (lam.1 j) := by
      intro hall
      exact hi0 ((hall i0.castSucc).tsub (hall i0.succ))
    have hnot_odd : ¬ ∀ j : Fin (n + 1), Odd (lam.1 j) := by
      intro hall
      have hle : lam.1 i0.succ ≤ lam.1 i0.castSucc := lam.2 (Fin.castSucc_lt_succ (i := i0)).le
      have hev : Even (lam.1 i0.castSucc - lam.1 i0.succ) := by
        rw [Nat.even_sub hle]
        exact iff_of_false (q8.mpr (hall i0.castSucc))
          (q8.mpr (hall i0.succ))
      exact hi0 hev
    rw [if_neg hnot_ev, if_neg hnot_odd, sub_zero]

private lemma integral_trace_rho_eq {n : ℕ} (lam : Partition (n + 1))
    [MeasurableSpace (Unitary n)] [BorelSpace (Unitary n)]
    [MeasurableSpace (Orthogonal (n + 1))] [BorelSpace (Orthogonal (n + 1))]
    (μ : Measure (Unitary n)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (Orthogonal (n + 1))) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    ∫ U : Unitary n,
        LinearMap.trace ℂ (V lam)
          (rho lam (blockDiag (U.val * U.val.map (star : ℂ → ℂ)) (-1))) ∂μ =
      ∫ O : Orthogonal (n + 1),
        LinearMap.trace ℂ (V lam) (rho lam (O.val.map (zj : ℝ → ℂ)))
        ∂((ν {O : Orthogonal (n + 1) | O.val.det = -1})⁻¹ •
          ν.restrict {O : Orthogonal (n + 1) | O.val.det = -1}) := by
  have : CompactSpace (Unitary n) := compactSpace_unitary n
  have : SecondCountableTopology (Unitary n) := secondCountable_unitary n
  have hcont_mu : ∀ mu : Partition n,
      Continuous (fun U : Unitary n =>
        LinearMap.trace ℂ (V mu) (rho mu (U.val * U.val.map (star : ℂ → ℂ)))) := by
    intro mu
    have : FiniteDimensional ℂ (V mu) := finiteDimensional_V mu
    let e := Module.finBasis ℂ (V mu)
    have htr : (fun U : Unitary n =>
        LinearMap.trace ℂ (V mu) (rho mu (U.val * U.val.map (star : ℂ → ℂ)))) =
        (fun U : Unitary n => ∑ i, LinearMap.toMatrix e e (rho mu (U.val * U.val.map star)) i i) := by
      ext U; rw [LinearMap.trace_eq_matrix_trace ℂ e]; rfl
    rw [htr]
    refine continuous_finsetSum _ fun i _ => ?_
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (V mu)
    let projV : MatPoly n →ₗ[ℂ] V mu := (V mu).projectionOnto W' hcompl
    let φ : MatPoly n →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((e.repr.toLinearMap).comp projV)
    obtain ⟨q, hq⟩ := matAct_eval_is_poly (e i).1 φ
    have heq : (fun U : Unitary n => LinearMap.toMatrix e e (rho mu (U.val * U.val.map star)) i i) =
        (fun U : Unitary n => matEval (U.val * U.val.map star) q) := by
      ext U; rw [← hq]
      have hp : projV (matAct (U.val * U.val.map star) (e i).1) =
          rho mu (U.val * U.val.map star) (e i) :=
        Submodule.projectionOnto_apply_left hcompl (rho mu (U.val * U.val.map star) (e i))
      simp only [LinearMap.toMatrix_apply, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Finsupp.lapply_apply]
      rw [hp]
    rw [heq]
    have hmul_cont : Continuous (fun U : Unitary n => U.val * U.val.map (star : ℂ → ℂ)) := by
      have h1 : Continuous (fun U : Unitary n => U.val) := continuous_subtype_val
      have h2 : Continuous (fun U : Unitary n => U.val.map (star : ℂ → ℂ)) :=
        continuous_pi fun a => continuous_pi fun b =>
          continuous_star.comp (continuous_pi_iff.mp (continuous_pi_iff.mp h1 a) b)
      exact h1.mul h2
    exact (poly_func_continuous q).comp hmul_cont
  simp_rw [trace_rho_blockDiag lam _ (-1)]
  have hint : ∀ mu ∈ interlacingFinset lam,
      Integrable (fun U : Unitary n => (-1 : ℂ) ^ (partSum lam - partSum mu) *
        LinearMap.trace ℂ (V mu) (rho mu (U.val * U.val.map (star : ℂ → ℂ)))) μ :=
    fun mu _ => continuous_integrable (continuous_const.mul (hcont_mu mu))
  rw [integral_finsetSum (interlacingFinset lam) hint]
  have hterm : ∀ mu ∈ interlacingFinset lam,
      ∫ U : Unitary n, (-1 : ℂ) ^ (partSum lam - partSum mu) *
        LinearMap.trace ℂ (V mu) (rho mu (U.val * U.val.map (star : ℂ → ℂ))) ∂μ =
      (-1 : ℂ) ^ (partSum lam - partSum mu) := by
    intro mu _
    rw [integral_const_mul, integral_trace_rho_unitary_mul_conj mu μ, mul_one]
  rw [z4 rfl hterm, sum_interlacing_neg_one_pow lam,
    integral_trace_rho_orthogonal_neg (k9 n) lam ν]

end BranchingRule

/-! ### Section 5: Symmetric Polynomials, Triangularization, Stone-Weierstrass, and Main Theorem -/

section FinalProof

private def diagCharPoly : {m : ℕ} → Partition m → MvPolynomial (Fin m) ℂ
  | 0, _ => 1
  | n + 1, lam =>
      ∑ mu ∈ interlacingFinset lam,
        za (Fin.last n) ^ (partSum lam - partSum mu) *
          xs Fin.castSucc (diagCharPoly mu)

private lemma traceRho_zero (lam : Partition 0) (g : Matrix (Fin 0) (Fin 0) ℂ) :
    traceRho lam g = 1 := by
  have hhw : hwPoly lam = 1 := by
    dsimp only [hwPoly]; simp
  have h1V : (1 : MatPoly 0) ∈ V lam := by
    rw [← hhw]; exact hwPoly_mem_V lam
  have hact1 : ∀ h : Matrix (Fin 0) (Fin 0) ℂ, matAct h (1 : MatPoly 0) = 1 := fun _ => map_one _
  have hall : ∀ p ∈ V lam, p = matEval (1 : Matrix (Fin 0) (Fin 0) ℂ) p • (1 : MatPoly 0) := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨h, rfl⟩
      dsimp only
      rw [hhw, hact1, map_one, one_smul]
    · simp
    · intro x y _ _ hx hy
      rw [map_add, add_smul, ← hx, ← hy]
    · intro c x _ hx
      rw [map_smul, smul_eq_mul, mul_smul, ← hx]
  let e0 : V lam ≃ₗ[ℂ] ℂ :=
    { toFun := fun v => matEval (1 : Matrix (Fin 0) (Fin 0) ℂ) v.1
      invFun := fun c => c • ⟨1, h1V⟩
      left_inv := fun v => Subtype.ext (hall v.1 v.2).symm
      right_inv := fun c => by simp
      map_add' := fun u v => map_add _ u.1 v.1
      map_smul' := fun c v => map_smul _ c v.1 }
  have hrho_id : rho lam g = LinearMap.id := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    change matAct g v.1 = v.1
    conv_lhs => rw [hall v.1 v.2]
    rw [map_smul, hact1, ← hall v.1 v.2]
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  have hfin : Module.finrank ℂ (V lam) = 1 := e0.finrank_eq.trans (Module.finrank_self ℂ)
  dsimp only [traceRho]
  rw [hrho_id, LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ (V lam))]
  simp only [qc, qz, LinearMap.toMatrix_id, xg,
    Finset.sum_const, Finset.card_univ, jk, hfin, one_smul]

private lemma eval_diagCharPoly : ∀ {m : ℕ} (lam : Partition m) (t : Fin m → ℂ),
    z9 t (diagCharPoly lam) = traceRho lam (z1 t)
  | 0, lam, t => by
      dsimp only [diagCharPoly]; rw [map_one, traceRho_zero]
  | n + 1, lam, t => by
      dsimp only [diagCharPoly]
      have hdiag : z1 t =
          blockDiag (z1 (fun i : Fin n => t i.castSucc)) (t (Fin.last n)) := by
        rw [blockDiag_diagonal]; congr 1; ext i
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
      rw [hdiag]
      change z9 t (∑ mu ∈ interlacingFinset lam, _) =
        LinearMap.trace ℂ (V lam) (rho lam (blockDiag _ _))
      rw [trace_rho_blockDiag, map_sum]
      refine z4 rfl fun mu _ => ?_
      rw [map_mul, map_pow, js, k4,
        eval_diagCharPoly mu (t ∘ Fin.castSucc)]
      rfl

private lemma traceRho_eq_of_conj {m : ℕ} (lam : Partition m)
    (P Q M : Matrix (Fin m) (Fin m) ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    traceRho lam (Q * M * P) = traceRho lam M := by
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  let e : V lam ≃ₗ[ℂ] V lam :=
    { toFun := rho lam Q
      invFun := rho lam P
      left_inv := fun v => by
        have h := congrArg (fun f : V lam →ₗ[ℂ] V lam => f v) ((rho_mul lam P Q).symm.trans (hPQ ▸ rho_one lam))
        exact h
      right_inv := fun v => by
        have h := congrArg (fun f : V lam →ₗ[ℂ] V lam => f v) ((rho_mul lam Q P).symm.trans (hQP ▸ rho_one lam))
        exact h
      map_add' := map_add (rho lam Q)
      map_smul' := map_smul (rho lam Q) }
  have hconj : rho lam (Q * M * P) = (e.toLinearMap.comp (rho lam M)).comp e.symm.toLinearMap := by
    rw [rho_mul, rho_mul]; rfl
  dsimp only [traceRho]
  rw [hconj]
  exact trace_conj_equiv e (rho lam M)

private lemma diagCharPoly_isSymmetric {m : ℕ} (lam : Partition m) :
    (diagCharPoly lam).IsSymmetric := by
  intro σ
  apply MvPolynomial.funext; intro t
  rw [k4, eval_diagCharPoly, eval_diagCharPoly]
  let P : Matrix (Fin m) (Fin m) ℂ := zn fun i j => if σ i = j then 1 else 0
  let Q : Matrix (Fin m) (Fin m) ℂ := zn fun i j => if i = σ j then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i j; rw [z5, xy]
    rw [zd (σ i)]
    · simp only [P, Q, z6, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (fun h => hij (σ.injective h))]
    · intro k _ hk; simp [P, Ne.symm hk]
    · intro h; exact absurd (z2 _) h
  have hQP : Q * P = 1 := by
    ext i j; rw [z5, xy]
    rw [zd (σ.symm i)]
    · simp only [P, Q, z6, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [Q, hne]
    · intro h; exact absurd (z2 _) h
  have hconj : Q * z1 (t ∘ σ) * P = z1 t := by
    ext i j
    rw [z5, zd (σ.symm i)]
    · rw [xd]
      simp only [Q, P, z6, Function.comp_apply, Equiv.apply_symm_apply, ↓reduceIte,
        one_mul, qx]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk
      rw [xd]
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [Q, hne]
    · intro h; exact absurd (z2 _) h
  rw [← hconj]
  exact (traceRho_eq_of_conj lam P Q (z1 (t ∘ σ)) hPQ hQP).symm

private def lamFinsupp {m : ℕ} (lam : Partition m) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm lam.1

private lemma diagCharPoly_leading : ∀ {m : ℕ} (lam : Partition m),
    (∀ s ∈ (diagCharPoly lam).support, toLex s ≤ toLex (lamFinsupp lam)) ∧
    z3 (lamFinsupp lam) (diagCharPoly lam) = 1
  | 0, lam => by
      constructor
      · intro s hs
        have hs0 : s = 0 := by ext i; exact Fin.elim0 i
        have hl0 : lamFinsupp lam = 0 := by ext i; exact Fin.elim0 i
        rw [hs0, hl0]
      · have hl0 : lamFinsupp lam = 0 := by ext i; exact Fin.elim0 i
        dsimp only [diagCharPoly]; rw [hl0, MvPolynomial.coeff_one, if_pos rfl]
  | n + 1, lam => by
      dsimp only [diagCharPoly]
      let muTop : Partition n := ⟨fun i => lam.1 i.castSucc, fun _ _ hab => lam.2 hab⟩
      have hmuTop_mem : muTop ∈ interlacingFinset lam :=
        (mem_interlacingFinset_iff lam muTop).mpr fun i =>
          ⟨lam.2 (Fin.castSucc_lt_succ (i := i)).le, le_rfl⟩
      have hmuTop_sub : partSum lam - partSum muTop = lam.1 (Fin.last n) := by
        have hpart : partSum lam = partSum muTop + lam.1 (Fin.last n) := Fin.sum_univ_castSucc _
        omega
      have hterm_coeff : ∀ (mu : Partition n) (s : Fin (n + 1) →₀ ℕ),
          z3 s (za (Fin.last n) ^ (partSum lam - partSum mu) *
              xs Fin.castSucc (diagCharPoly mu)) =
            if s (Fin.last n) = partSum lam - partSum mu then
              z3 (Finsupp.equivFunOnFinite.symm (fun i : Fin n => s i.castSucc))
                (diagCharPoly mu)
            else 0 := by
        intro mu s
        let d := partSum lam - partSum mu
        let u0 : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin n => s i.castSucc)
        conv_lhs => rw [(diagCharPoly mu).as_sum]
        rw [map_sum, xo, zq]
        have hstep : ∀ u : Fin n →₀ ℕ,
            z3 s (za (Fin.last n) ^ d *
                xs Fin.castSucc (z7 u ((diagCharPoly mu).coeff u))) =
              if s (Fin.last n) = d ∧ u = u0 then (diagCharPoly mu).coeff u else 0 := by
          intro u
          rw [MvPolynomial.rename_monomial, x3,
            qf, one_mul, zl]
          have hiff : Finsupp.single (Fin.last n) d + Finsupp.mapDomain Fin.castSucc u = s ↔
              s (Fin.last n) = d ∧ u = u0 := by
            constructor
            · intro heq
              constructor
              · have h1 := congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) heq
                simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
                have h2 : Finsupp.mapDomain Fin.castSucc u (Fin.last n) = 0 := by
                  rw [Finsupp.mapDomain_of_notMem_range]
                  rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
                rw [h2, add_zero] at h1; exact h1.symm
              · ext i
                have h1 := congrArg (fun f : Fin (n + 1) →₀ ℕ => f i.castSucc) heq
                simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne,
                  zero_add, Finsupp.mapDomain_apply (Fin.castSucc_injective n)] at h1
                exact h1
            · rintro ⟨hlast, rfl⟩
              ext j
              refine Fin.lastCases ?_ (fun i => ?_) j
              · simp only [Finsupp.add_apply, Finsupp.single_eq_same, hlast]
                have h2 : Finsupp.mapDomain Fin.castSucc u0 (Fin.last n) = 0 := by
                  rw [Finsupp.mapDomain_of_notMem_range]
                  rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
                rw [h2, add_zero]
              · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne,
                  zero_add, Finsupp.mapDomain_apply (Fin.castSucc_injective n)]
                rfl
          by_cases hc : s (Fin.last n) = d ∧ u = u0
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
        rw [z4 rfl fun u _ => hstep u]
        by_cases hlast : s (Fin.last n) = d
        · rw [if_pos hlast]
          by_cases hu0 : u0 ∈ (diagCharPoly mu).support
          · rw [zt u0 hu0]
            · simp [hlast]; rfl
            · intro u _ hu; rw [if_neg (fun h => hu h.2)]
          · rw [zw.mp hu0]
            refine zh fun u hu => ?_
            rw [if_neg (fun h : s (Fin.last n) = d ∧ u = u0 => hu0 (h.2 ▸ hu))]
        · rw [if_neg hlast]
          exact zh fun u _ => if_neg (fun h => hlast h.1)
      have hle_mu : ∀ mu ∈ interlacingFinset lam, ∀ s : Fin (n + 1) →₀ ℕ,
          z3 s (za (Fin.last n) ^ (partSum lam - partSum mu) *
              xs Fin.castSucc (diagCharPoly mu)) ≠ 0 →
          toLex s ≤ toLex (lamFinsupp lam) ∧ (mu ≠ muTop → toLex s < toLex (lamFinsupp lam)) := by
        intro mu hmu s hne
        rw [hterm_coeff mu s] at hne
        split_ifs at hne with hlast
        · let u0 : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin n => s i.castSucc)
          have hu0_supp : u0 ∈ (diagCharPoly mu).support := zp.mpr hne
          have hu0_le : toLex u0 ≤ toLex (lamFinsupp mu) := (diagCharPoly_leading mu).1 u0 hu0_supp
          have hInt : Interlaces mu lam := (mem_interlacingFinset_iff lam mu).mp hmu
          have hmu_le_top : toLex (lamFinsupp mu) ≤ toLex (lamFinsupp muTop) := by
            by_cases heq : lamFinsupp mu = lamFinsupp muTop
            · rw [heq]
            · refine le_of_lt ?_
              have hne_fn : (fun i => lamFinsupp mu i) ≠ (fun i => lamFinsupp muTop i) :=
                fun h => heq (DFunLike.ext' h)
              have hex : ∃ i : Fin n, lamFinsupp mu i ≠ lamFinsupp muTop i := by
                by_contra hall; push Not at hall; exact hne_fn (funext hall)
              let S : Finset (Fin n) := zb.filter fun i => lamFinsupp mu i ≠ lamFinsupp muTop i
              have hSne : S.Nonempty := by
                obtain ⟨i, hi⟩ := hex; exact ⟨i, z8.mpr ⟨z2 _, hi⟩⟩
              let i0 := S.min' hSne
              have hi0_ne : mu.1 i0 ≠ lam.1 i0.castSucc := (z8.mp (S.min'_mem hSne)).2
              have hi0_lt : lamFinsupp mu i0 < lamFinsupp muTop i0 :=
                lt_of_le_of_ne (hInt i0).2 hi0_ne
              refine ⟨i0, fun j hj => ?_, hi0_lt⟩
              by_contra hne_j
              have hjS : j ∈ S := z8.mpr ⟨z2 _, hne_j⟩
              exact not_lt_of_ge (S.min'_le j hjS) hj
          have hu0_top : toLex u0 ≤ toLex (lamFinsupp muTop) := le_trans hu0_le hmu_le_top
          have hlift : ∀ (hstrict : toLex u0 < toLex (lamFinsupp muTop)),
              toLex s < toLex (lamFinsupp lam) := by
            rintro ⟨i0, hlt_eq, hlt_val⟩
            refine ⟨i0.castSucc, fun j hj => ?_, hlt_val⟩
            have hj_lt : j.val < n := lt_trans hj i0.isLt
            have hj_eq : j = (⟨j.val, hj_lt⟩ : Fin n).castSucc := by ext; rfl
            rw [hj_eq]
            exact hlt_eq ⟨j.val, hj_lt⟩ hj
          constructor
          · rcases eq_or_lt_of_le hu0_top with hu_eq | hu_lt
            · have hcast_eq : ∀ i : Fin n, s i.castSucc = lam.1 i.castSucc := fun i =>
                congrArg (fun f : Fin n →₀ ℕ => f i) (toLex.injective hu_eq)
              have hmu_eq : mu = muTop := by
                have h1 : toLex (lamFinsupp mu) = toLex (lamFinsupp muTop) :=
                  le_antisymm hmu_le_top (hu_eq ▸ hu0_le)
                exact Subtype.ext (funext fun i => congrArg (fun f : Fin n →₀ ℕ => f i) (toLex.injective h1))
              have hs_eq : s = lamFinsupp lam := by
                ext j; refine Fin.lastCases ?_ (fun i => hcast_eq i) j
                rw [hlast, hmu_eq, hmuTop_sub]; rfl
              rw [hs_eq]
            · exact le_of_lt (hlift hu_lt)
          · intro hmu_ne
            have hmu_lt : toLex (lamFinsupp mu) < toLex (lamFinsupp muTop) := by
              refine lt_of_le_of_ne hmu_le_top fun hEq => hmu_ne ?_
              exact Subtype.ext (funext fun i => congrArg (fun f : Fin n →₀ ℕ => f i) (toLex.injective hEq))
            exact hlift (lt_of_le_of_lt hu0_le hmu_lt)
        · exact absurd rfl hne
      constructor
      · intro s hs
        rw [zp, zq] at hs
        obtain ⟨mu, hmu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        exact (hle_mu mu hmu s hne).1
      · rw [zq, zt muTop hmuTop_mem]
        · rw [hterm_coeff muTop (lamFinsupp lam)]
          have hlast_eq : lamFinsupp lam (Fin.last n) = partSum lam - partSum muTop := hmuTop_sub.symm
          rw [if_pos hlast_eq]
          have hcast_eq : Finsupp.equivFunOnFinite.symm (fun i : Fin n => lamFinsupp lam i.castSucc) =
              lamFinsupp muTop := by ext i; rfl
          rw [hcast_eq]
          exact (diagCharPoly_leading muTop).2
        · intro mu hmu hne_mu
          by_contra h0
          exact lt_irrefl _ ((hle_mu mu hmu (lamFinsupp lam) h0).2 hne_mu)

private lemma diagCharPoly_supDegree_and_leadingCoeff {m : ℕ} (lam : Partition m) :
    (diagCharPoly lam).supDegree toLex = toLex (lamFinsupp lam) ∧
    (diagCharPoly lam).leadingCoeff toLex = 1 := by
  obtain ⟨hle, hcoeff⟩ := diagCharPoly_leading lam
  have hmem : lamFinsupp lam ∈ (diagCharPoly lam).support :=
    zp.mpr (by rw [hcoeff]; exact one_ne_zero)
  have hdeg : (diagCharPoly lam).supDegree toLex = toLex (lamFinsupp lam) := by
    apply le_antisymm
    · exact Finset.sup_le fun s hs => hle s hs
    · exact Finset.le_sup (f := toLex) hmem
  refine ⟨hdeg, ?_⟩
  rw [AddMonoidAlgebra.leadingCoeff, hdeg, Function.leftInverse_invFun toLex.injective]
  exact hcoeff

private lemma mem_span_diagCharPoly_of_isSymmetric {m : ℕ} (p : MvPolynomial (Fin m) ℂ)
    (hp : p.IsSymmetric) :
    p ∈ Submodule.span ℂ (ju (diagCharPoly (m := m))) := by
  obtain rfl | h0 := eq_or_ne p 0
  · exact Submodule.zero_mem _
  induction he : p.supDegree toLex using WellFoundedLT.induction generalizing p with
  | _ d ih =>
    subst he
    let lam : Partition m := ⟨fun i => (ofLex (p.supDegree toLex)) i, hp.antitone_supDegree⟩
    let c : ℂ := p.leadingCoeff toLex
    have hc_ne : c ≠ 0 := by
      rwa [Ne, AddMonoidAlgebra.leadingCoeff_eq_zero toLex.injective]
    let q : MvPolynomial (Fin m) ℂ := c • diagCharPoly lam
    have hlam_eq : toLex (lamFinsupp lam) = p.supDegree toLex := by
      have : lamFinsupp lam = ofLex (p.supDegree toLex) := by ext i; rfl
      rw [this, toLex_ofLex]
    have hq_deg : q.supDegree toLex = p.supDegree toLex := by
      have hsupp : q.support = (diagCharPoly lam).support := by
        ext s; simp [q, zp, hc_ne]
      change q.support.sup toLex = p.supDegree toLex
      rw [hsupp]
      exact (diagCharPoly_supDegree_and_leadingCoeff lam).1.trans hlam_eq
    have hq_lc : q.leadingCoeff toLex = c := by
      rw [AddMonoidAlgebra.leadingCoeff, hq_deg, ← hlam_eq,
        Function.leftInverse_invFun toLex.injective]
      change z3 (lamFinsupp lam) (c • diagCharPoly lam) = c
      rw [zs, smul_eq_mul, (diagCharPoly_leading lam).2, mul_one]
    have hq_mem : q ∈ Submodule.span ℂ (ju (diagCharPoly (m := m))) :=
      Submodule.smul_mem _ c (Submodule.subset_span ⟨lam, rfl⟩)
    by_cases hpq : p = q
    · rw [hpq]; exact hq_mem
    · have hlt : (p - q).supDegree toLex < p.supDegree toLex :=
        (AddMonoidAlgebra.supDegree_sub_lt_of_leadingCoeff_eq toLex.injective hq_deg.symm
          hq_lc.symm).resolve_right hpq
      have hsym_sub : (p - q).IsSymmetric := fun σ => by
        rw [map_sub, hp σ, map_smul, diagCharPoly_isSymmetric lam σ]
      have hsub_mem : p - q ∈ Submodule.span ℂ (ju (diagCharPoly (m := m))) :=
        ih _ hlt (p - q) hsym_sub (sub_ne_zero.mpr hpq) rfl
      have : p = (p - q) + q := (sub_add_cancel p q).symm
      rw [this]
      exact Submodule.add_mem _ hsub_mem hq_mem

private lemma exists_conj_upperTriangular : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ),
    ∃ P Q : Matrix (Fin m) (Fin m) ℂ, P * Q = 1 ∧ Q * P = 1 ∧ (Q * M * P).IsUpperTriangular
  | 0, M => ⟨1, 1, mul_one 1, mul_one 1, fun i _ _ => Fin.elim0 i⟩
  | k + 1, M => by
      let f : Module.End ℂ (Fin (k + 1) → ℂ) := Matrix.toLin' M
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
      obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
      have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
      let L : Submodule ℂ (Fin (k + 1) → ℂ) := Submodule.span ℂ {v}
      obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L
      have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
      have hW_dim : Module.finrank ℂ W = k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq L W
        rw [codisjoint_iff.mp hcompl.2, disjoint_iff.mp hcompl.1, finrank_top, finrank_bot,
          add_zero, Module.finrank_fin_fun ℂ, hL_dim] at hsum
        omega
      let bL : Module.Basis (Fin 1) ℂ L :=
        Module.Basis.singleton (Fin 1) ℂ |>.map
          { toFun := fun c => c • ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩
            invFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.2)
            left_inv := fun c => by
              have hspec := Classical.choose_spec
                (Submodule.mem_span_singleton.mp (c • ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ : L).2)
              exact smul_left_injective ℂ hv_ne hspec
            right_inv := fun x => Subtype.ext (Classical.choose_spec (Submodule.mem_span_singleton.mp x.2))
            map_add' := fun a b => add_smul a b _
            map_smul' := fun a b => by simp [mul_smul] }
      let bW : Module.Basis (Fin k) ℂ W := (Module.finBasis ℂ W).reindex (finCongr hW_dim)
      let eP := Submodule.prodEquivOfIsCompl L W hcompl
      let eIdx : (Fin 1 ⊕ Fin k) ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (by omega))
      let b : Module.Basis (Fin (k + 1)) ℂ (Fin (k + 1) → ℂ) :=
        ((bL.prod bW).map eP).reindex eIdx
      have hb0 : b 0 = v := by
        have h0 : eIdx (Sum.inl 0) = 0 := by ext; simp [eIdx]
        rw [← h0, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
        simp only [Module.Basis.map_apply, Module.Basis.prod_apply, eP, Submodule.prodEquivOfIsCompl]
        change (bL 0).1 + 0 = v
        rw [add_zero]
        simp [bL]
      let bStd := Pi.basisFun ℂ (Fin (k + 1))
      let P1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := bStd.toMatrix b
      let Q1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := b.toMatrix bStd
      have hPQ1 : P1 * Q1 = 1 := Module.Basis.toMatrix_mul_toMatrix_flip bStd b
      have hQP1 : Q1 * P1 = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b bStd
      let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Q1 * M * P1
      have hN_eq : N = LinearMap.toMatrix b b f := by
        have hM : M = LinearMap.toMatrix bStd bStd f := by
          rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
        dsimp only [N, P1, Q1]
        rw [hM, ← LinearMap.toMatrix_id_eq_basis_toMatrix, ← LinearMap.toMatrix_id_eq_basis_toMatrix,
          ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
      have hN_col0 : ∀ i : Fin k, N i.succ 0 = 0 := by
        intro i
        rw [hN_eq, LinearMap.toMatrix_apply, hb0, hfv, ← hb0, map_smul, Finsupp.smul_apply,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero]
      let A : Matrix (Fin k) (Fin k) ℂ := zn fun i j => N i.succ j.succ
      obtain ⟨P', Q', hPQ', hQP', hTri'⟩ := exists_conj_upperTriangular A
      let lift1 : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun X =>
        zn fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => X i' j') j) i
      have hlift_mul : ∀ X Y : Matrix (Fin k) (Fin k) ℂ, lift1 X * lift1 Y = lift1 (X * Y) := by
        intro X Y; ext i j
        rw [z5, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [lift1]
        · simp [lift1]
        · simp [lift1]
        · simp [lift1, z5]
      have hlift_one : lift1 1 = 1 := by
        ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [lift1]
        · simp only [lift1, z6, Fin.cases_zero, Fin.cases_succ]
          rw [zc (Fin.succ_ne_zero j').symm]
        · simp only [lift1, z6, Fin.cases_zero, Fin.cases_succ]
          rw [zc (Fin.succ_ne_zero i')]
        · simp [lift1, xy]
      refine ⟨P1 * lift1 P', lift1 Q' * Q1, ?_, ?_, ?_⟩
      · calc P1 * lift1 P' * (lift1 Q' * Q1) = P1 * (lift1 P' * lift1 Q') * Q1 := by
              simp only [zr]
          _ = P1 * lift1 (P' * Q') * Q1 := by rw [hlift_mul]
          _ = 1 := by rw [hPQ', hlift_one, Matrix.mul_one, hPQ1]
      · calc lift1 Q' * Q1 * (P1 * lift1 P') = lift1 Q' * (Q1 * P1) * lift1 P' := by
              simp only [zr]
          _ = lift1 (Q' * P') := by rw [hQP1, Matrix.mul_one, hlift_mul]
          _ = 1 := by rw [hQP', hlift_one]
      · have hprod : lift1 Q' * Q1 * M * (P1 * lift1 P') = lift1 Q' * N * lift1 P' := by
          dsimp only [N]; simp only [zr]
        rw [hprod]
        intro i j hij
        have hlt : j < i := hij
        refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le j))) (fun i' hlt' => ?_) i hlt
        refine Fin.cases (fun _ => ?_) (fun j' hlt'' => ?_) j hlt'
        · rw [z5, Fin.sum_univ_succ, z5, Fin.sum_univ_succ]
          simp only [lift1, z6, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero,
            zero_add, mul_one, Finset.sum_const_zero, add_zero]
          refine zh fun r _ => ?_
          rw [hN_col0 r, mul_zero]
        · have hsub_eq : (lift1 Q' * N * lift1 P') i'.succ j'.succ = (Q' * A * P') i' j' := by
            rw [z5, Fin.sum_univ_succ]
            simp only [lift1, z6, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
            rw [z5]
            refine z4 rfl fun r _ => ?_
            congr 1
            rw [z5, Fin.sum_univ_succ, z5]
            simp [A]
          rw [hsub_eq]
          exact hTri' (show j' < i' from Fin.succ_lt_succ_iff.mp hlt'')

private lemma traceRho_upperTriangular_eq_diagonal {m : ℕ} (lam : Partition m)
    (T : Matrix (Fin m) (Fin m) ℂ) (hT : T.IsUpperTriangular) :
    traceRho lam T = traceRho lam (z1 (jf T)) := by
  let Ts : ℂ → Matrix (Fin m) (Fin m) ℂ := fun s =>
    zn fun i j => if i ≤ j then s ^ (j.val - i.val) * T i j else 0
  have hTs1 : Ts 1 = T := by
    ext i j; dsimp only [Ts, z6]
    by_cases h : i ≤ j
    · rw [if_pos h, one_pow, one_mul]
    · rw [if_neg h]; exact (hT (lt_of_not_ge h)).symm
  have hTs0 : Ts 0 = z1 (jf T) := by
    ext i j; dsimp only [Ts, z6, qx, qz]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      by_cases hle : i ≤ j
      · rw [if_pos hle]
        have hpos : j.val - i.val ≠ 0 := by
          have : i.val < j.val := lt_of_le_of_ne hle (fun h => hij (Fin.ext h))
          omega
        rw [zero_pow hpos, zero_mul]
      · rw [if_neg hle]
  have hconst : ∀ s : ℂ, s ≠ 0 → traceRho lam (Ts s) = traceRho lam T := by
    intro s hs
    let D : Matrix (Fin m) (Fin m) ℂ := z1 fun i : Fin m => s ^ i.val
    let D' : Matrix (Fin m) (Fin m) ℂ := z1 fun i : Fin m => (s⁻¹) ^ i.val
    have hDD' : D * D' = 1 := by
      ext i j; simp only [D, D', Matrix.diagonal_mul_diagonal, qx, xy]
      split_ifs with h
      · rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
      · rfl
    have hD'D : D' * D = 1 := by
      ext i j; simp only [D, D', Matrix.diagonal_mul_diagonal, qx, xy]
      split_ifs with h
      · rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
      · rfl
    have hconj : D' * T * D = Ts s := by
      ext i j
      simp only [D, D', xd, xt, Ts, z6]
      by_cases hle : i ≤ j
      · rw [if_pos hle]
        have hpow : (s⁻¹) ^ i.val * T i j * s ^ j.val = s ^ (j.val - i.val) * T i j := by
          have hj : j.val = (j.val - i.val) + i.val := (qp hle).symm
          conv_lhs => rw [hj, pow_add]
          calc (s⁻¹) ^ i.val * T i j * (s ^ (j.val - i.val) * s ^ i.val)
              = ((s⁻¹) ^ i.val * s ^ i.val) * (s ^ (j.val - i.val) * T i j) := by ring
            _ = (s⁻¹ * s) ^ i.val * (s ^ (j.val - i.val) * T i j) := by rw [← mul_pow]
            _ = s ^ (j.val - i.val) * T i j := by rw [inv_mul_cancel₀ hs, one_pow, one_mul]
        exact hpow
      · rw [if_neg hle, hT (lt_of_not_ge hle), mul_zero, zero_mul]
    rw [← hconj]
    exact traceRho_eq_of_conj lam D D' T hDD' hD'D
  -- `s ↦ traceRho lam (Ts s)` is a univariate polynomial in `s`!
  have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
  let b := Module.finBasis ℂ (V lam)
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (V lam)
  let projV : MatPoly m →ₗ[ℂ] V lam := (V lam).projectionOnto W' hcompl
  have hpoly_entry : ∀ i : Fin (Module.finrank ℂ (V lam)),
      ∃ q : MatPoly m, ∀ g : Matrix (Fin m) (Fin m) ℂ,
        LinearMap.toMatrix b b (rho lam g) i i = matEval g q := by
    intro i
    let φ : MatPoly m →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((b.repr.toLinearMap).comp projV)
    obtain ⟨q, hq⟩ := matAct_eval_is_poly (b i).1 φ
    refine ⟨q, fun g => ?_⟩
    rw [← hq g]
    have hp : projV (matAct g (b i).1) = rho lam g (b i) :=
      Submodule.projectionOnto_apply_left hcompl (rho lam g (b i))
    simp only [LinearMap.toMatrix_apply, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply]
    rw [hp]
  choose q_entry hq_entry using hpoly_entry
  let Qmat : MatPoly m := ∑ i, q_entry i
  have hQmat : ∀ g : Matrix (Fin m) (Fin m) ℂ, traceRho lam g = matEval g Qmat := by
    intro g
    dsimp only [traceRho, Qmat]
    rw [LinearMap.trace_eq_matrix_trace ℂ b, qc, map_sum]
    exact z4 rfl fun i _ => hq_entry i g
  let P : Polynomial ℂ :=
    zk (fun p : Fin m × Fin m =>
      if p.1 ≤ p.2 then zo (T p.1 p.2) * x2 ^ (p.2.val - p.1.val) else 0) Qmat
  have hP_eval : ∀ s : ℂ, P.eval s = traceRho lam (Ts s) := by
    intro s
    rw [hQmat (Ts s)]
    dsimp only [P, matEval]
    have hev : ∀ r : MatPoly m,
        Polynomial.eval s (zk (fun p : Fin m × Fin m =>
          if p.1 ≤ p.2 then zo (T p.1 p.2) * x2 ^ (p.2.val - p.1.val) else 0) r) =
        z9 (fun p : Fin m × Fin m => Ts s p.1 p.2) r := by
      intro r
      induction r using xe with
      | C c => simp
      | add r1 r2 hr1 hr2 => simp [hr1, hr2]
      | mul_X r1 p hr1 =>
        simp only [map_mul, q0, hr1, zx, js,
          Ts, z6]
        congr 1
        split_ifs
        · rw [q0, xv, jb, qg, mul_comm]
        · rw [Polynomial.eval_zero]
    exact hev Qmat
  have hP_eq : P = zo (traceRho lam T) := by
    by_contra hne
    have hsub_ne : P - zo (traceRho lam T) ≠ 0 := sub_ne_zero.mpr hne
    have hinf : j6 {s : ℂ | (P - zo (traceRho lam T)).eval s = 0} :=
      (qy.sdiff (jm 0)).mono fun s hs => by
        simp [hP_eval s, hconst s hs.2]
    have hfin : ({s : ℂ | (P - zo (traceRho lam T)).eval s = 0}).Finite :=
      (q2 (P - zo (traceRho lam T)).roots.toFinset).subset
        fun s hs => by simpa [q7 hsub_ne] using hs
    exact hinf hfin
  have h0 := hP_eval 0
  rw [hP_eq, xv, hTs0] at h0
  exact h0

private def charpolyDiagCoeff (m : ℕ) (k : Fin (m + 1)) : MvPolynomial (Fin m) ℂ :=
  (∏ i : Fin m, (x2 - zo (za i)) :
    Polynomial (MvPolynomial (Fin m) ℂ)).coeff k.val

private lemma eval_charpolyDiagCoeff (m : ℕ) (k : Fin (m + 1)) (t : Fin m → ℂ) :
    z9 t (charpolyDiagCoeff m k) = (z1 t).charpoly.coeff k.val := by
  dsimp only [charpolyDiagCoeff]
  rw [← j4, Polynomial.map_prod, k5]
  congr 1; refine zm rfl fun i _ => ?_
  simp

private lemma charpolyDiagCoeff_isSymmetric (m : ℕ) (k : Fin (m + 1)) :
    (charpolyDiagCoeff m k).IsSymmetric := by
  intro σ
  dsimp only [charpolyDiagCoeff]
  change (xs σ).toRingHom _ = _
  rw [← j4, Polynomial.map_prod]
  congr 1
  have hfac : ∀ i : Fin m,
      Polynomial.map (xs (R := ℂ) σ).toRingHom
        (x2 - zo (za i)) =
      x2 - zo (za (σ i)) := fun i => by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change x2 - zo (xs σ (za i)) = _
    rw [MvPolynomial.rename_X]
  rw [zm rfl fun i _ => hfac i]
  exact Equiv.prod_comp σ fun i => x2 - zo (za i)

private lemma poly_charpoly_eq_sum_traceRho {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℂ) :
    ∃ (S : Finset (Partition m)) (a : Partition m → ℂ),
      ∀ M : Matrix (Fin m) (Fin m) ℂ,
        z9 (fun k : Fin (m + 1) => M.charpoly.coeff k.val) P =
          ∑ lam ∈ S, a lam * traceRho lam M := by
  let Q : MvPolynomial (Fin m) ℂ := zk (charpolyDiagCoeff m) P
  have hQ_sym : Q.IsSymmetric := by
    intro σ
    dsimp only [Q]
    have hcomp : ∀ r : MvPolynomial (Fin (m + 1)) ℂ,
        xs σ (zk (charpolyDiagCoeff m) r) =
          zk (charpolyDiagCoeff m) r := by
      intro r
      induction r using xe with
      | C c => simp
      | add r1 r2 h1 h2 => rw [map_add, map_add, h1, h2]
      | mul_X r1 k h1 => rw [map_mul, map_mul, h1, zx, charpolyDiagCoeff_isSymmetric m k σ]
    exact hcomp P
  have hQ_span := mem_span_diagCharPoly_of_isSymmetric Q hQ_sym
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hQ_span
  obtain ⟨c, hc⟩ := hQ_span
  refine ⟨c.support, fun lam => c lam, fun M => ?_⟩
  obtain ⟨P0, Q0, hPQ, hQP, hTri⟩ := exists_conj_upperTriangular M
  let T := Q0 * M * P0
  let t := jf T
  have hch : M.charpoly = (z1 t).charpoly := by
    have h1 : T.charpoly = M.charpoly := by
      dsimp only [T]
      rw [Matrix.charpoly_mul_comm, ← zr, hPQ, Matrix.one_mul]
    rw [← h1, Matrix.charpoly_of_isUpperTriangular T hTri, k5]
    rfl
  have htr : ∀ lam : Partition m, traceRho lam M = traceRho lam (z1 t) := fun lam => by
    rw [← traceRho_eq_of_conj lam P0 Q0 M hPQ hQP, traceRho_upperTriangular_eq_diagonal lam T hTri]
  simp_rw [hch, htr]
  have hevQ : ∀ r : MvPolynomial (Fin (m + 1)) ℂ,
      z9 t (zk (charpolyDiagCoeff m) r) =
        z9 (fun k : Fin (m + 1) => (z1 t).charpoly.coeff k.val) r := by
    intro r
    induction r using xe with
    | C z => simp
    | add p1 p2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    | mul_X p1 k h1 =>
      rw [map_mul, map_mul, map_mul, h1, zx, js,
        eval_charpolyDiagCoeff]
  rw [← hevQ P, show zk (charpolyDiagCoeff m) P = Q from rfl, ← hc,
    Finsupp.sum, map_sum]
  refine z4 rfl fun lam _ => ?_
  rw [zf, map_mul, jt, eval_diagCharPoly]

private lemma charpoly_blockDiag_neg_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (blockDiag M (-1)).charpoly = (x2 + 1) * M.charpoly := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ :=
    Matrix.fromBlocks M 0 0 (zn fun _ _ => (-1 : ℂ))
  have hre : Matrix.reindex e e B = blockDiag M (-1) := by
    ext i j
    rw [Matrix.reindex_apply, xb]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · have hl : e.symm (Fin.last n) = Sum.inr 0 := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
      rw [hl, blockDiag_last_last]; simp [B]
    · have hl : e.symm (Fin.last n) = Sum.inr 0 := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
      have hc : e.symm j'.castSucc = Sum.inl j' := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
      rw [hl, hc, blockDiag_last_castSucc]; simp [B]
    · have hl : e.symm (Fin.last n) = Sum.inr 0 := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
      have hc : e.symm i'.castSucc = Sum.inl i' := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
      rw [hl, hc, blockDiag_castSucc_last]; simp [B]
    · have hci : e.symm i'.castSucc = Sum.inl i' := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
      have hcj : e.symm j'.castSucc = Sum.inl j' := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
      rw [hci, hcj, blockDiag_castSucc_castSucc]; simp [B]
  rw [← hre, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, mul_comm]
  congr 1
  have h1 : (zn fun (_ _ : Fin 1) => (-1 : ℂ)) = z1 (fun _ : Fin 1 => (-1 : ℂ)) := by
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp
  rw [h1, k5, Fin.prod_univ_one]
  simp [sub_neg_eq_add]

private lemma unitaryCoefficients_im_zero {n : ℕ} (U : Unitary n) (k : Fin (n + 2)) :
    (((x2 + 1) * (U.val * U.val.map (star : ℂ → ℂ)).charpoly).coeff k.val).im = 0 := by
  let A := U.val * U.val.map (star : ℂ → ℂ)
  have hmapA : A.map (starRingEnd ℂ) = U.val.map (star : ℂ → ℂ) * U.val := by
    ext i j
    simp only [A, xq, z5, map_sum, map_mul]
    refine z4 rfl fun r _ => ?_
    change star (U.val i r) * star (star (U.val r j)) = star (U.val i r) * U.val r j
    rw [star_star]
  have hch_star : A.charpoly.map (starRingEnd ℂ) = A.charpoly := by
    rw [← Matrix.charpoly_map, hmapA, Matrix.charpoly_mul_comm]
  have hpoly_star : ((x2 + 1) * A.charpoly).map (starRingEnd ℂ) =
      (x2 + 1) * A.charpoly := by
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, hch_star]
  have hcoeff_star := congrArg (fun p : Polynomial ℂ => p.coeff k.val) hpoly_star
  rw [j4] at hcoeff_star
  exact Complex.conj_eq_iff_im.mp hcoeff_star

private lemma orthogonalCoefficients_im_zero {n : ℕ} (O : Orthogonal (n + 1)) (k : Fin (n + 2)) :
    ((O.val.map (fun x : ℝ => (x : ℂ))).charpoly.coeff k.val).im = 0 := by
  have hch : (O.val.map (fun x : ℝ => (x : ℂ))).charpoly = O.val.charpoly.map xk :=
    Matrix.charpoly_map O.val xk
  rw [hch, j4]
  exact Complex.ofReal_im _

private lemma continuous_charpoly_coeff {m : ℕ} (k : ℕ) :
    Continuous (fun M : Matrix (Fin m) (Fin m) ℂ => M.charpoly.coeff k) := by
  have hdet : ∀ (N : Matrix (Fin m) (Fin m) (Polynomial ℂ)),
      N.det.coeff k = ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℂ) * (∏ i : Fin m, N (σ i) i).coeff k := by
    intro N
    rw [Matrix.det_apply, jx]
    refine z4 rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  have hEntry : ∀ i j : Fin m, Continuous (fun M : Matrix (Fin m) (Fin m) ℂ => M i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hprod_cont : ∀ (σ : Equiv.Perm (Fin m)) (j : ℕ),
      Continuous (fun M : Matrix (Fin m) (Fin m) ℂ => (∏ i : Fin m, M.charmatrix (σ i) i).coeff j) := by
    intro σ
    suffices ∀ (s : Finset (Fin m)) (j : ℕ),
        Continuous (fun M : Matrix (Fin m) (Fin m) ℂ => (∏ i ∈ s, M.charmatrix (σ i) i).coeff j) from
      this zb
    intro s
    induction s using qo with
    | empty =>
      intro j; simp only [Finset.prod_empty]; exact continuous_const
    | @insert a s ha ih =>
      intro j
      simp_rw [je ha, Polynomial.coeff_mul]
      refine continuous_finsetSum _ fun ab _ => Continuous.mul ?_ (ih ab.2)
      by_cases hσ : σ a = a
      · have h1 : ∀ M : Matrix (Fin m) (Fin m) ℂ,
            (M.charmatrix (σ a) a).coeff ab.1 =
              if ab.1 = 1 then 1 else if ab.1 = 0 then -M (σ a) a else 0 := by
          intro M; rw [hσ, Matrix.charmatrix_apply_eq]
          rcases ab.1 with _ | (_ | k') <;> simp [Polynomial.coeff_X]
        simp_rw [h1]
        split_ifs
        · exact continuous_const
        · exact (hEntry (σ a) a).neg
        · exact continuous_const
      · have h1 : ∀ M : Matrix (Fin m) (Fin m) ℂ,
            (M.charmatrix (σ a) a).coeff ab.1 = if ab.1 = 0 then -M (σ a) a else 0 := by
          intro M; rw [Matrix.charmatrix_apply_ne M (σ a) a hσ]
          rcases ab.1 with _ | k' <;> simp
        simp_rw [h1]
        split_ifs
        · exact (hEntry (σ a) a).neg
        · exact continuous_const
  simp_rw [Matrix.charpoly, hdet]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul (hprod_cont σ k)

private lemma eval_map_ofReal {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    ((z9 x P : ℝ) : ℂ) =
      z9 (fun k => (x k : ℂ)) (P.map xk) := by
  induction P using xe with
  | C r => simp
  | add p1 p2 h1 h2 => simp [h1, h2]
  | mul_X p1 k h1 => simp [h1]

private lemma main_proof :
    ∀ n : ℕ, 0 < n →
    letI : MeasurableSpace (Unitary n) := borel (Unitary n)
    letI : MeasurableSpace (Orthogonal (n + 1)) := borel (Orthogonal (n + 1))
    ∀ (μ : Measure (Unitary n)) (ν : Measure (Orthogonal (n + 1))),
      μ.IsHaarMeasure → IsProbabilityMeasure μ →
      ν.IsHaarMeasure → IsProbabilityMeasure ν →
      let negative : Set (Orthogonal (n + 1)) := {O | O.val.det = -1}
      let unitaryCoefficients (U : Unitary n) (k : Fin (n + 2)) :=
        ((x2 + 1) * (U.val * U.val.map (star : ℂ → ℂ)).charpoly).coeff k.val
      let orthogonalCoefficients (O : Orthogonal (n + 1)) (k : Fin (n + 2)) :=
        (O.val.map (fun x : ℝ => (x : ℂ))).charpoly.coeff k.val
      Measure.map unitaryCoefficients μ =
        Measure.map orthogonalCoefficients ((ν negative)⁻¹ • ν.restrict negative) := by
  intro n _
  let : MeasurableSpace (Unitary n) := borel (Unitary n)
  let : MeasurableSpace (Orthogonal (n + 1)) := borel (Orthogonal (n + 1))
  have : BorelSpace (Unitary n) := ⟨rfl⟩
  have : BorelSpace (Orthogonal (n + 1)) := ⟨rfl⟩
  intro μ ν hμ_haar hμ_prob hν_haar hν_prob
  let negative : Set (Orthogonal (n + 1)) := {O | O.val.det = -1}
  let unitaryCoefficients (U : Unitary n) (k : Fin (n + 2)) :=
    ((x2 + 1) * (U.val * U.val.map (star : ℂ → ℂ)).charpoly).coeff k.val
  let orthogonalCoefficients (O : Orthogonal (n + 1)) (k : Fin (n + 2)) :=
    (O.val.map (fun x : ℝ => (x : ℂ))).charpoly.coeff k.val
  let νNeg : Measure (Orthogonal (n + 1)) := (ν negative)⁻¹ • ν.restrict negative
  have : CompactSpace (Unitary n) := compactSpace_unitary n
  have : SecondCountableTopology (Unitary n) := secondCountable_unitary n
  have : CompactSpace (Orthogonal (n + 1)) := compactSpace_orthogonal (n + 1)
  have : SecondCountableTopology (Orthogonal (n + 1)) := secondCountable_orthogonal (n + 1)
  have hν_neg_half : ν negative = 1 / 2 :=
    orthogonal_measure_negative (k9 n) ν
  have hνNeg_prob : IsProbabilityMeasure νNeg := by
    constructor
    simp only [νNeg, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hν_neg_half]
    rw [ENNReal.inv_mul_cancel]
    · simp
    · simp
  let uReal : Unitary n → (Fin (n + 2) → ℝ) := fun U k => (unitaryCoefficients U k).re
  let oReal : Orthogonal (n + 1) → (Fin (n + 2) → ℝ) := fun O k => (orthogonalCoefficients O k).re
  let emb : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℂ) := fun x k => (x k : ℂ)
  have hU_val_cont : Continuous (fun U : Unitary n => U.val) := continuous_subtype_val
  have hO_val_cont : Continuous (fun O : Orthogonal (n + 1) => O.val) := continuous_subtype_val
  have hmul_cont : Continuous (fun U : Unitary n => blockDiag (U.val * U.val.map (star : ℂ → ℂ)) (-1)) := by
    have hm : Continuous (fun U : Unitary n => U.val * U.val.map (star : ℂ → ℂ)) :=
      hU_val_cont.mul (continuous_pi fun a => continuous_pi fun b =>
        continuous_star.comp (continuous_pi_iff.mp (continuous_pi_iff.mp hU_val_cont a) b))
    have hbd : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => blockDiag M (-1)) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
      · simp_rw [blockDiag_last_last]; exact continuous_const
      · simp_rw [blockDiag_last_castSucc]; exact continuous_const
      · simp_rw [blockDiag_castSucc_last]; exact continuous_const
      · simp_rw [blockDiag_castSucc_castSucc]
        exact continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id a') b'
    exact hbd.comp hm
  have hO_map_cont : Continuous (fun O : Orthogonal (n + 1) => O.val.map (zj : ℝ → ℂ)) :=
    continuous_pi fun a => continuous_pi fun b =>
      q3.comp
        (continuous_pi_iff.mp (continuous_pi_iff.mp hO_val_cont a) b)
  have hu_cont : Continuous unitaryCoefficients := by
    refine continuous_pi fun k => ?_
    have heq : (fun U : Unitary n => unitaryCoefficients U k) =
        (fun U : Unitary n => (blockDiag (U.val * U.val.map (star : ℂ → ℂ)) (-1)).charpoly.coeff k.val) := by
      ext U; dsimp only [unitaryCoefficients]; rw [charpoly_blockDiag_neg_one]
    rw [heq]
    exact (continuous_charpoly_coeff k.val).comp hmul_cont
  have ho_cont : Continuous orthogonalCoefficients :=
    continuous_pi fun k => (continuous_charpoly_coeff k.val).comp hO_map_cont
  have huReal_cont : Continuous uReal :=
    continuous_pi fun k => qe.comp ((continuous_apply k).comp hu_cont)
  have hoReal_cont : Continuous oReal :=
    continuous_pi fun k => qe.comp ((continuous_apply k).comp ho_cont)
  have hemb_cont : Continuous emb :=
    continuous_pi fun k => q3.comp (continuous_apply k)
  have hu_factor : unitaryCoefficients = emb ∘ uReal := by
    ext U k
    exact k0 rfl (unitaryCoefficients_im_zero U k)
  have ho_factor : orthogonalCoefficients = emb ∘ oReal := by
    ext O k
    exact k0 rfl (orthogonalCoefficients_im_zero O k)
  let X := Fin (n + 2) → ℝ
  let evalAlg : MvPolynomial (Fin (n + 2)) ℝ →ₐ[ℝ] C(X, ℝ) :=
    { toFun := fun P => ⟨fun x => z9 x P, by
        induction P using xe with
        | C c => simp only [jt]; exact continuous_const
        | add p1 p2 h1 h2 => simp only [map_add]; exact h1.add h2
        | mul_X p1 k h1 => simp only [map_mul, js]; exact h1.mul (continuous_apply k)⟩
      map_one' := by ext x; simp
      map_mul' := fun p q => by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun p q => by ext x; simp
      commutes' := fun r => by ext x; simp }
  -- Step 1: Equal integrals for all complex polynomials, hence all real polynomials!
  have hpoly_real : ∀ P : MvPolynomial (Fin (n + 2)) ℝ,
      ∫ U, z9 (uReal U) P ∂μ = ∫ O, z9 (oReal O) P ∂νNeg := by
    intro P
    let Pℂ : MvPolynomial (Fin (n + 2)) ℂ := P.map xk
    obtain ⟨S, a, hP_eq⟩ := poly_charpoly_eq_sum_traceRho Pℂ
    have hU_eval : ∀ U : Unitary n,
        ((z9 (uReal U) P : ℝ) : ℂ) =
          ∑ lam ∈ S, a lam * traceRho lam (blockDiag (U.val * U.val.map (star : ℂ → ℂ)) (-1)) := by
      intro U
      rw [eval_map_ofReal]
      have harg : (fun k : Fin (n + 2) => (uReal U k : ℂ)) =
          (fun k : Fin (n + 2) => (blockDiag (U.val * U.val.map (star : ℂ → ℂ)) (-1)).charpoly.coeff k.val) := by
        ext k
        have h1 : ((uReal U k : ℝ) : ℂ) = unitaryCoefficients U k :=
          k0 rfl (unitaryCoefficients_im_zero U k).symm
        rw [h1]; dsimp only [unitaryCoefficients]; rw [charpoly_blockDiag_neg_one]
      rw [harg]
      exact hP_eq (blockDiag (U.val * U.val.map (star : ℂ → ℂ)) (-1))
    have hO_eval : ∀ O : Orthogonal (n + 1),
        ((z9 (oReal O) P : ℝ) : ℂ) =
          ∑ lam ∈ S, a lam * traceRho lam (O.val.map (zj : ℝ → ℂ)) := by
      intro O
      rw [eval_map_ofReal]
      have harg : (fun k : Fin (n + 2) => (oReal O k : ℂ)) =
          (fun k : Fin (n + 2) => (O.val.map (zj : ℝ → ℂ)).charpoly.coeff k.val) :=
        funext fun k => k0 rfl (orthogonalCoefficients_im_zero O k).symm
      rw [harg]
      exact hP_eq (O.val.map (zj : ℝ → ℂ))
    have htr_cont : ∀ lam : Partition (n + 1), Continuous (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ =>
        traceRho lam M) := by
      intro lam
      have : FiniteDimensional ℂ (V lam) := finiteDimensional_V lam
      let b := Module.finBasis ℂ (V lam)
      obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (V lam)
      let projV : MatPoly (n + 1) →ₗ[ℂ] V lam := (V lam).projectionOnto W' hcompl
      have htr : (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => traceRho lam M) =
          (fun M => ∑ i, LinearMap.toMatrix b b (rho lam M) i i) := by
        ext M; dsimp only [traceRho]; rw [LinearMap.trace_eq_matrix_trace ℂ b]; rfl
      rw [htr]
      refine continuous_finsetSum _ fun i _ => ?_
      let φ : MatPoly (n + 1) →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp ((b.repr.toLinearMap).comp projV)
      obtain ⟨q, hq⟩ := matAct_eval_is_poly (b i).1 φ
      have heq : (fun M => LinearMap.toMatrix b b (rho lam M) i i) = (fun M => matEval M q) := by
        ext M; rw [← hq M]
        have hp : projV (matAct M (b i).1) = rho lam M (b i) :=
          Submodule.projectionOnto_apply_left hcompl (rho lam M (b i))
        simp only [LinearMap.toMatrix_apply, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Finsupp.lapply_apply]
        rw [hp]
      rw [heq]; exact poly_func_continuous q
    have hC_eq : ∫ U, ((z9 (uReal U) P : ℝ) : ℂ) ∂μ =
        ∫ O, ((z9 (oReal O) P : ℝ) : ℂ) ∂νNeg := by
      simp_rw [hU_eval, hO_eval]
      have hIntU : ∀ lam ∈ S, Integrable (fun U : Unitary n =>
          a lam * traceRho lam (blockDiag (U.val * U.val.map (star : ℂ → ℂ)) (-1))) μ :=
        fun lam _ => continuous_integrable (continuous_const.mul ((htr_cont lam).comp hmul_cont))
      have hIntO : ∀ lam ∈ S, Integrable (fun O : Orthogonal (n + 1) =>
          a lam * traceRho lam (O.val.map (zj : ℝ → ℂ))) νNeg :=
        fun lam _ => continuous_integrable (continuous_const.mul ((htr_cont lam).comp hO_map_cont))
      rw [integral_finsetSum S hIntU, integral_finsetSum S hIntO]
      refine z4 rfl fun lam _ => ?_
      rw [integral_const_mul, integral_const_mul]
      congr 1
      exact integral_trace_rho_eq lam μ ν
    have hre := congrArg jl hC_eq
    have hIntPU : Integrable (fun U : Unitary n => ((z9 (uReal U) P : ℝ) : ℂ)) μ :=
      continuous_integrable (q3.comp ((evalAlg P).continuous.comp huReal_cont))
    have hIntPO : Integrable (fun O : Orthogonal (n + 1) => ((z9 (oReal O) P : ℝ) : ℂ)) νNeg :=
      continuous_integrable (q3.comp ((evalAlg P).continuous.comp hoReal_cont))
    rw [← jl.integral_comp_comm hIntPU, ← jl.integral_comp_comm hIntPO] at hre
    simpa using hre
  -- Step 2: Stone-Weierstrass on compact `K = range uReal ∪ range oReal` -> equal real pushforwards!
  let K : Set X := ju uReal ∪ ju oReal
  have hK : IsCompact K := (isCompact_range huReal_cont).union (isCompact_range hoReal_cont)
  let A : Subalgebra ℝ C(X, ℝ) := evalAlg.range
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hex : ∃ k : Fin (n + 2), x k ≠ y k := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine ⟨evalAlg (za k), ⟨evalAlg (za k), ⟨za k, rfl⟩, rfl⟩, ?_⟩
    simpa [evalAlg] using hk
  let μR : Measure X := Measure.map uReal μ
  let νR : Measure X := Measure.map oReal νNeg
  have : IsProbabilityMeasure μR := Measure.isProbabilityMeasure_map huReal_cont.measurable.aemeasurable
  have : IsProbabilityMeasure νR := Measure.isProbabilityMeasure_map hoReal_cont.measurable.aemeasurable
  have hReal_eq : μR = νR := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hf_int_μ : Integrable (fun U => f (uReal U)) μ :=
      continuous_integrable (f.continuous.comp huReal_cont)
    have hf_int_ν : Integrable (fun O => f (oReal O)) νNeg :=
      continuous_integrable (f.continuous.comp hoReal_cont)
    have hL : ∫ x, f x ∂μR = ∫ U, f (uReal U) ∂μ :=
      integral_map huReal_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable
    have hR : ∫ x, f x ∂νR = ∫ O, f (oReal O) ∂νNeg :=
      integral_map hoReal_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable
    rw [hL, hR]
    apply eq_of_abs_sub_le_all
    intro ε hε
    obtain ⟨g, ⟨P, rfl⟩, happrox⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hA_sep f.toContinuousMap hK (half_pos hε)
    have hP_int_μ : Integrable (fun U => z9 (uReal U) P) μ :=
      continuous_integrable ((evalAlg P).continuous.comp huReal_cont)
    have hP_int_ν : Integrable (fun O => z9 (oReal O) P) νNeg :=
      continuous_integrable ((evalAlg P).continuous.comp hoReal_cont)
    have hbound_μ : |∫ U, f (uReal U) ∂μ - ∫ U, z9 (uReal U) P ∂μ| ≤ ε / 2 := by
      rw [← integral_sub hf_int_μ hP_int_μ]
      calc |∫ U, (f (uReal U) - z9 (uReal U) P) ∂μ|
          ≤ ∫ U, |f (uReal U) - z9 (uReal U) P| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Unitary n, (ε / 2) ∂μ := by
            refine integral_mono (hf_int_μ.sub hP_int_μ).abs (integrable_const _) fun U => ?_
            have h1 := happrox (uReal U) (Or.inl ⟨U, rfl⟩)
            rw [Real.norm_eq_abs, abs_sub_comm] at h1
            exact h1.le
        _ = ε / 2 := by simp
    have hbound_ν : |∫ O, f (oReal O) ∂νNeg - ∫ O, z9 (oReal O) P ∂νNeg| ≤ ε / 2 := by
      rw [← integral_sub hf_int_ν hP_int_ν]
      calc |∫ O, (f (oReal O) - z9 (oReal O) P) ∂νNeg|
          ≤ ∫ O, |f (oReal O) - z9 (oReal O) P| ∂νNeg := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Orthogonal (n + 1), (ε / 2) ∂νNeg := by
            refine integral_mono (hf_int_ν.sub hP_int_ν).abs (integrable_const _) fun O => ?_
            have h1 := happrox (oReal O) (Or.inr ⟨O, rfl⟩)
            rw [Real.norm_eq_abs, abs_sub_comm] at h1
            exact h1.le
        _ = ε / 2 := by simp
    have htri := abs_sub_le (∫ U, f (uReal U) ∂μ) (∫ U, z9 (uReal U) P ∂μ)
      (∫ O, f (oReal O) ∂νNeg)
    rw [hpoly_real P] at htri hbound_μ
    rw [abs_sub_comm (∫ O, z9 (oReal O) P ∂νNeg)] at htri
    linarith
  -- Step 3: Push forward along `emb : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℂ)`!
  change Measure.map unitaryCoefficients μ = Measure.map orthogonalCoefficients νNeg
  rw [hu_factor, ho_factor,
    ← Measure.map_map hemb_cont.measurable huReal_cont.measurable,
    ← Measure.map_map hemb_cont.measurable hoReal_cont.measurable]
  exact congrArg (Measure.map emb) hReal_eq

end FinalProof

end

end MO105512Proof

theorem OMA.solution : type_of% @OMA.S_mo_105512.main :=
  MO105512Proof.main_proof

