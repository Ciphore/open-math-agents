import OMAStatements.S_mo_190657
import Mathlib.Algebra.Category.ModuleCat.Ulift

/-
Crux (`cuff_coordinate_smooth`). For all functions w : Coordinates → Coordinates
and shift : Coordinates → ℝ, all points p : Coordinates, and all periods P : ℝ,
assume w is continuous at p, p 1 > 0, w p 1 > 0, and shift is smooth at p.
Assume that for all q in a neighborhood of p, the class of
cuffLongitudinal (w q) - (cuffLongitudinal q + shift q) in AddCircle P is zero,
cuffTransverse (w q) = cuffTransverse q, and w q 1 > 0.
Then w is smooth at p.
-/

open OMA.S_mo_190657
open AlgebraicTopology Bundle CategoryTheory Filter Manifold MeasureTheory Set
open scoped BigOperators Bundle ContDiff ENNReal Manifold NNReal Topology

universe u

noncomputable section

namespace OMA

private def surfaceIterate {S : Type u} [TopologicalSpace S] [ChartedSpace Coordinates S]
    (f : SurfaceDiffeomorph S) : ℕ → SurfaceDiffeomorph S
  | 0 => Diffeomorph.refl surfaceModel S ∞
  | n + 1 => (surfaceIterate f n).trans f

private theorem homology_iterate_eq_id {S : Type u} [TopologicalSpace S]
    [ChartedSpace Coordinates S] (f : SurfaceDiffeomorph S)
    (hf : (complexHomology 1).map (TopCat.ofHom (asContinuousMap f)) = 𝟙 (homology 1 S))
    (n : ℕ) :
    (complexHomology 1).map (TopCat.ofHom (asContinuousMap (surfaceIterate f n))) =
      𝟙 (homology 1 S) := by
  induction n with
  | zero =>
    exact CategoryTheory.Functor.map_id _ _
  | succ n ih =>
    change (complexHomology 1).map
      (TopCat.ofHom (asContinuousMap (surfaceIterate f n)) ≫
        TopCat.ofHom (asContinuousMap f)) = _
    rw [Functor.map_comp, ih, hf, Category.id_comp]

private theorem homological_dilatation_eq_one {S : Type u} [TopologicalSpace S]
    [ChartedSpace Coordinates S] (f : SurfaceDiffeomorph S)
    (hf : (complexHomology 1).map (TopCat.ofHom (asContinuousMap f)) = 𝟙 (homology 1 S))
    (hS : 0 < Module.finrank ℂ (homology 1 S)) :
    homologicalDilatation f = 1 := by
  letI := Module.nontrivial_of_finrank_pos hS
  obtain ⟨v, hv⟩ := exists_ne (0 : homology 1 S)
  unfold homologicalDilatation
  rw [hf]
  suffices hset : {r : ℝ | ∃ μ : ℂ,
      Module.End.HasEigenvalue (LinearMap.id : Module.End ℂ (homology 1 S)) μ ∧ r = ‖μ‖} = {1} by
    change sSup {r : ℝ | ∃ μ : ℂ,
      Module.End.HasEigenvalue (LinearMap.id : Module.End ℂ (homology 1 S)) μ ∧ r = ‖μ‖} = 1
    rw [hset, csSup_singleton]
  ext r
  change (∃ μ : ℂ, Module.End.HasEigenvalue
    (LinearMap.id : Module.End ℂ (homology 1 S)) μ ∧ r = ‖μ‖) ↔ r = 1
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hμ.exists_hasEigenvector
    have he : w = μ • w := by simpa using Module.End.mem_eigenspace_iff.mp hw
    have hz : (μ - 1) • w = 0 := by rw [sub_smul, one_smul, ← he, sub_self]
    have hμ' : μ = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hw')
    simp [hμ']
  · rintro rfl
    refine ⟨1, ?_, norm_one.symm⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simp), hv⟩

section Riemannian

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Coordinates S] [IsManifold surfaceModel ∞ S]

private abbrev tangentRiemannianBundle (g : SurfaceMetric S) :
    RiemannianBundle (TangentSpace surfaceModel : S → Type) := ⟨g.toRiemannianMetric⟩

private theorem tangent_continuous_riemannian (g : SurfaceMetric S) :
    letI := tangentRiemannianBundle g
    IsContinuousRiemannianBundle Coordinates (TangentSpace surfaceModel : S → Type) := by
  letI := tangentRiemannianBundle g
  exact ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩

private abbrev surfaceEMetric (g : SurfaceMetric S) : EMetricSpace S :=
  letI := tangentRiemannianBundle g
  letI := tangent_continuous_riemannian g
  EMetricSpace.ofRiemannianMetric surfaceModel S

private theorem derivative_norm_bounded (g : SurfaceMetric S) (h : SurfaceDiffeomorph S) :
    letI := tangentRiemannianBundle g
    ∃ C : ℝ, ∀ x : S, ‖mfderiv surfaceModel surfaceModel (h : S → S) x‖ ≤ C := by
  classical
  letI := tangentRiemannianBundle g
  letI := tangent_continuous_riemannian g
  let E := (TangentSpace surfaceModel : S → Type)
  let D := mfderiv surfaceModel surfaceModel (h : S → S)
  have localBound (x : S) : ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖D y‖ ≤ C := by
    let tx := trivializationAt Coordinates E x
    let th := trivializationAt Coordinates E (h x)
    let A (y : S) := ContinuousLinearMap.inCoordinates Coordinates E Coordinates E x y
      (h x) (h y) (D y)
    have hA : ContinuousAt A x :=
      (h.contMDiffAt.mfderiv_const (m := 0) (by simp)).continuousAt
    obtain ⟨B, hB, hBx⟩ := eventually_norm_trivializationAt_lt Coordinates E x
    obtain ⟨C, hC, hCh⟩ := eventually_norm_symmL_trivializationAt_lt Coordinates E (h x)
    have hAh : ∀ᶠ y in 𝓝 x, ‖A y‖ < ‖A x‖ + 1 :=
      hA.norm.eventually_lt_const (lt_add_one _)
    refine ⟨C * (‖A x‖ + 1) * B, ?_⟩
    filter_upwards [hAh, hBx, h.continuous.continuousAt.eventually hCh,
      tx.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x),
      h.continuous.continuousAt.eventually
        (th.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (h x)))] with
      y hyA hyB hyC hyt hyh
    have hD : D y = ((th.symmL ℝ (h y)).comp (A y)).comp (tx.continuousLinearMapAt ℝ y) := by
      change D y = ((th.symmL ℝ (h y)).comp
        (ContinuousLinearMap.inCoordinates Coordinates E Coordinates E x y (h x) (h y)
          (D y))).comp (tx.continuousLinearMapAt ℝ y)
      ext v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
      rw [tx.symmL_continuousLinearMapAt hyt, th.symmL_continuousLinearMapAt hyh]
    calc
      ‖D y‖ ≤ ‖(th.symmL ℝ (h y)).comp (A y)‖ * ‖tx.continuousLinearMapAt ℝ y‖ :=
        hD ▸ ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖th.symmL ℝ (h y)‖ * ‖A y‖ * ‖tx.continuousLinearMapAt ℝ y‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * (‖A x‖ + 1) * B := by gcongr
  choose C hC using localBound
  have existsOpen (x : S) :
      ∃ U : Set S, U ⊆ {y | ‖D y‖ ≤ C x} ∧ IsOpen U ∧ x ∈ U :=
    mem_nhds_iff.mp (hC x)
  choose U hUC hU hUx using existsOpen
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hUx x⟩)
  refine ⟨∑ x ∈ t, max (C x) 0, fun x ↦ ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact (hUC y hxy).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun z _ ↦ le_max_right (C z) 0) hyt))

private theorem geometric_dilatation_lipschitz (g : SurfaceMetric S)
    (h : SurfaceDiffeomorph S) (hh : geometricDilatation g h < 2) :
    letI := surfaceEMetric g
    LipschitzWith 2 h := by
  letI := tangentRiemannianBundle g
  letI := surfaceEMetric g
  have norm_eq (p : S) (v : TangentSpace surfaceModel p) :
      Real.sqrt (g.inner p v v) = ‖v‖ := by
    change Real.sqrt (inner ℝ v v) = ‖v‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm]
  let r (p : S) (v : TangentSpace surfaceModel p) :=
    ‖mfderiv surfaceModel surfaceModel (h : S → S) p v‖ / ‖v‖
  let R : Set ℝ := {a | ∃ (p : S) (v : TangentSpace surfaceModel p), v ≠ 0 ∧ a = r p v}
  have hs : geometricDilatation g h = sSup R := by
    unfold geometricDilatation
    simp only [norm_eq, R, r]
  obtain ⟨C, hC⟩ := derivative_norm_bounded g h
  have hR : BddAbove R := by
    refine ⟨C, ?_⟩
    rintro _ ⟨p, v, hv, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mpr
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _)))
  have hD (p : S) (v : TangentSpace surfaceModel p) :
      ‖mfderiv surfaceModel surfaceModel (h : S → S) p v‖ₑ ≤ (2 : ℝ≥0∞) * ‖v‖ₑ := by
    by_cases hv : v = 0
    · simp [hv]
    have hv' : r p v ≤ sSup R := le_csSup hR ⟨p, v, hv, rfl⟩
    have hv'' := (div_le_iff₀ (norm_pos_iff.mpr hv)).mp (hv'.trans (hs ▸ hh.le))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hv''
  intro x y
  change riemannianEDist surfaceModel (h x) (h y) ≤
    (2 : ℝ≥0∞) * riemannianEDist surfaceModel x y
  rw [riemannianEDist, riemannianEDist, ENNReal.mul_iInf_of_ne (by norm_num) (by simp)]
  refine le_iInf fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by simp)]
  refine le_iInf fun hγ ↦ ?_
  have hγh : ContMDiff _ surfaceModel 1 (γ.map h.continuous : unitInterval → S) :=
    (h.contMDiff.of_le (by simp)).comp hγ
  refine (iInf_le_of_le (γ.map h.continuous) (iInf_le _ hγh)).trans ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono (fun t ↦ ?_)
  rw [Path.map_coe, mfderiv_comp t (h.contMDiff.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt one_ne_zero)]
  exact hD _ _

end Riemannian

private theorem observed_lipschitz_maps_homotopic {S : Type u} [EMetricSpace S] [CompactSpace S]
    {U : Set Coordinates} (hU : IsOpen U) (q : C(S, U)) (f : ℕ → C(S, S))
    (hf : ∀ n, LipschitzWith 2 (f n)) :
    ∃ m n : ℕ, m ≠ n ∧ (q.comp (f m)).Homotopic (q.comp (f n)) := by
  let P : C(S, Coordinates) := ⟨fun x ↦ (q x : Coordinates),
    continuous_subtype_val.comp q.continuous⟩
  let F (n : ℕ) : BoundedContinuousFunction S Coordinates :=
    BoundedContinuousFunction.mkOfCompact (P.comp (f n))
  have eF : Equicontinuous (fun n (x : S) ↦ F n x) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨δ, hδ, hc⟩ := EMetric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous P.continuous)
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
    have hball : ∀ᶠ y in 𝓝 x, edist y x < δ / 2 := Metric.eball_mem_nhds x hδ2
    filter_upwards [hball] with y hy n
    have hy' : edist y x * 2 < δ :=
      (ENNReal.lt_div_iff_mul_lt (by simp) (by simp)).mp hy
    have hb : edist (f n y) (f n x) < δ := by
      exact ((hf n) y x).trans_lt (by simpa [mul_comm] using hy')
    change dist (P (f n x)) (P (f n y)) < ε
    rw [dist_comm]
    exact edist_lt_ofReal.mp (hc hb)
  have hK : IsCompact (range P) := isCompact_range P.continuous
  have hKU : range P ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact (q x).property
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
  have hcompact : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (range P) hK (range F)
      (by rintro _ x ⟨n, rfl⟩; exact ⟨f n x, rfl⟩) (by
        intro x
        rw [Metric.equicontinuousAt_iff_right]
        intro δ hδ
        filter_upwards [Metric.equicontinuousAt_iff_right.mp (eF x) δ hδ] with y hy v
        obtain ⟨i, hi⟩ := v.property
        rw [← hi]
        exact hy i)
  obtain ⟨v, _, φ, hφ, hv⟩ := hcompact.tendsto_subseq
    (fun n ↦ subset_closure (mem_range_self n))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hv) (ε / 2) (half_pos hε))
  let m := φ N
  let n := φ (N + 1)
  have hmn : m ≠ n := (hφ (Nat.lt_succ_self N)).ne
  have hclose : dist (F m) (F n) < ε := by
    calc
      _ ≤ dist (F m) v + dist (F n) v := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hN N le_rfl) (hN (N + 1) (by omega))
      _ = ε := add_halves ε
  let H (tx : unitInterval × S) :=
    AffineMap.lineMap (P (f m tx.2)) (P (f n tx.2)) (tx.1 : ℝ)
  have hH (tx : unitInterval × S) : H tx ∈ U := by
    apply hεU (Metric.ball_subset_thickening (mem_range_self (f m tx.2)) ε ?_)
    have ht := (BoundedContinuousFunction.dist_coe_le_dist
      (f := F m) (g := F n) tx.2).trans_lt hclose
    exact (convex_ball (P (f m tx.2)) ε).lineMap_mem
      (Metric.mem_ball_self hε) (by simpa [F, Metric.mem_ball, dist_comm] using ht) tx.1.property
  refine ⟨m, n, hmn, ⟨⟨⟨fun tx ↦ ⟨H tx, hH tx⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · apply Continuous.subtype_mk
    dsimp only [H]
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · intro x
    apply Subtype.ext
    simp [H, P]
  · intro x
    apply Subtype.ext
    simp [H, P]

private abbrev LineIsometry := ℝ ≃ᵃⁱ[ℝ] ℝ

private def reflectLine : LineIsometry :=
  (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toAffineIsometryEquiv

private def translateLine (t : ℝ) : LineIsometry :=
  AffineIsometryEquiv.constVAdd ℝ ℝ t

private def twistCommutator : LineIsometry :=
  reflectLine * translateLine 1 * reflectLine⁻¹ * (translateLine 1)⁻¹

private def twistedLoop (n : ℕ) : LineIsometry :=
  reflectLine * twistCommutator ^ n * reflectLine * (twistCommutator ^ n)⁻¹

private theorem translated_line_apply (t x : ℝ) : translateLine t x = t + x := rfl

private theorem inverse_translation (t : ℝ) : (translateLine t)⁻¹ = translateLine (-t) := by
  apply inv_eq_of_mul_eq_one_left
  ext x
  change -t + (t + x) = x
  ring

private theorem reflected_line_apply (x : ℝ) : reflectLine x = -x := rfl

private theorem inverse_reflection : reflectLine⁻¹ = reflectLine := by
  apply inv_eq_of_mul_eq_one_left
  ext x
  change -(-x) = x
  ring

private theorem twist_commutator_power (n : ℕ) :
    twistCommutator ^ n = translateLine (-2 * (n : ℝ)) := by
  have hk : twistCommutator = translateLine (-2) := by
    rw [twistCommutator, inverse_reflection, inverse_translation]
    ext x
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
      reflected_line_apply, translated_line_apply]
    ring
  induction n with
  | zero =>
    ext x
    simp only [pow_zero, AffineIsometryEquiv.coe_one, id_eq, translated_line_apply,
      Nat.cast_zero, mul_zero, zero_add]
  | succ n ih =>
    rw [pow_succ, ih, hk]
    ext x
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
      translated_line_apply, Nat.cast_succ]
    ring

private theorem twisted_loop_apply (n : ℕ) (x : ℝ) : twistedLoop n x = 4 * (n : ℝ) + x := by
  rw [twistedLoop, twist_commutator_power, inverse_translation]
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
    reflected_line_apply, translated_line_apply]
  ring

private theorem twisted_loops_not_conjugate {m n : ℕ} (hmn : m ≠ n) :
    ¬ IsConj (twistedLoop m) (twistedLoop n) := by
  have displacement (k : ℕ) (x : ℝ) : dist (twistedLoop k x) x = 4 * (k : ℝ) := by
    rw [twisted_loop_apply, Real.dist_eq, add_sub_cancel_right, abs_of_nonneg (by positivity)]
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  have h := congrArg (fun a : LineIsometry ↦ a (c 0)) hc
  have he : c (twistedLoop m 0) = twistedLoop n (c 0) := by
    simpa only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
      AffineIsometryEquiv.coe_inv, AffineIsometryEquiv.symm_apply_apply] using h
  have hd : 4 * (m : ℝ) = 4 * (n : ℝ) := by
    rw [← displacement m 0, ← displacement n (c 0), ← he, c.dist_map]
  exact hmn (Nat.cast_injective (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) hd))

private theorem homotopy_conjugates_loops {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (H : f.Homotopic g)
    {x : X} {y : Y} (hf : f x = y) (hg : g x = y) (p : FundamentalGroup X x) :
    IsConj (FundamentalGroup.mapOfEq f hf p) (FundamentalGroup.mapOfEq g hg p) := by
  let η := asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H.some)
  let a : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk (g x) :=
    η.app (FundamentalGroupoid.mk x)
  let b : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk y :=
    eqToIso (congrArg FundamentalGroupoid.mk hf)
  let c : FundamentalGroupoid.mk (g x) ≅ FundamentalGroupoid.mk y :=
    eqToIso (congrArg FundamentalGroupoid.mk hg)
  let v := FundamentalGroupoid.mk x
  have hn' : (η.app v).conj ((FundamentalGroupoid.map f).map p) =
      (FundamentalGroupoid.map g).map p := by
    rw [Iso.conj_apply]
    change (η.app v).inv ≫ (FundamentalGroupoid.map f).map p ≫ η.hom.app v =
      (FundamentalGroupoid.map g).map p
    rw [η.hom.naturality p]
    exact (η.app v).inv_hom_id_assoc _
  have hn : a.conj (FundamentalGroup.map f x p) = FundamentalGroup.map g x p := hn'
  let e := b.symm ≪≫ a ≪≫ c
  have he : e.conj (FundamentalGroup.mapOfEq f hf p) = FundamentalGroup.mapOfEq g hg p := by
    change (b.symm ≪≫ a ≪≫ c).conj (b.conj (FundamentalGroup.map f x p)) =
      c.conj (FundamentalGroup.map g x p)
    simp only [Iso.trans_conj, Iso.symm_self_conj, hn]
  refine isConj_iff.mpr ⟨e.hom, ?_⟩
  have hInv : (e.hom : FundamentalGroup Y y)⁻¹ = (e.inv : FundamentalGroup Y y) := by
    change Groupoid.inv e.hom = e.inv
    rw [Groupoid.inv_eq_inv]
    exact IsIso.inv_eq_of_hom_inv_id e.hom_inv_id
  rw [hInv]
  exact he

private theorem winding_detects_twist {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : ℕ → C(X, Y)) {x : X} {y : Y} (hp : ∀ n, F n x = y) (p : FundamentalGroup X x)
    (ρ : FundamentalGroup Y y →* LineIsometry)
    (hw : ∀ n, ρ (FundamentalGroup.mapOfEq (F n) (hp n) p) = twistedLoop n)
    {m n : ℕ} (hmn : m ≠ n) : ¬ (F m).Homotopic (F n) := by
  intro H
  obtain ⟨a, ha⟩ := isConj_iff.mp (homotopy_conjugates_loops H (hp m) (hp n) p)
  have h := congrArg ρ ha
  simp only [map_mul, map_inv, hw] at h
  exact twisted_loops_not_conjugate hmn (isConj_iff.mpr ⟨ρ a, h⟩)

private theorem based_map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) p =
      FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf p) := by
  subst y
  subst z
  simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.map_comp]

private theorem surface_iterate_fixed {S : Type u} [TopologicalSpace S]
    [ChartedSpace Coordinates S] {f : SurfaceDiffeomorph S} {x : S} (hx : f x = x)
    (n : ℕ) : surfaceIterate f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (surfaceIterate f n x) = x
    rw [ih, hx]

private theorem based_iterate_succ {S : Type u} [TopologicalSpace S]
    [ChartedSpace Coordinates S] {f : SurfaceDiffeomorph S} {x : S} (hx : f x = x)
    (n : ℕ) (p : FundamentalGroup S x) :
    FundamentalGroup.mapOfEq (asContinuousMap (surfaceIterate f (n + 1)))
        (surface_iterate_fixed hx (n + 1)) p =
      FundamentalGroup.mapOfEq (asContinuousMap f) hx
        (FundamentalGroup.mapOfEq (asContinuousMap (surfaceIterate f n))
          (surface_iterate_fixed hx n) p) := by
  exact based_map_comp (asContinuousMap (surfaceIterate f n)) (asContinuousMap f)
    (surface_iterate_fixed hx n) hx p

private def loopCommutator {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

private theorem winding_of_generators {S : Type u} {Y : Type*} [TopologicalSpace S]
    [ChartedSpace Coordinates S] [TopologicalSpace Y] {f : SurfaceDiffeomorph S}
    (q : C(S, Y)) {x : S} {y : Y} (hx : f x = x) (hy : q x = y)
    (a b e : FundamentalGroup S x) (ρ : FundamentalGroup Y y →* LineIsometry)
    (ha : FundamentalGroup.mapOfEq (asContinuousMap f) hx a = a)
    (hb : FundamentalGroup.mapOfEq (asContinuousMap f) hx b = b)
    (he : FundamentalGroup.mapOfEq (asContinuousMap f) hx e =
      loopCommutator a b * e * (loopCommutator a b)⁻¹)
    (qa : ρ (FundamentalGroup.mapOfEq q hy a) = reflectLine)
    (qb : ρ (FundamentalGroup.mapOfEq q hy b) = translateLine 1)
    (qe : ρ (FundamentalGroup.mapOfEq q hy e) = reflectLine) (n : ℕ) :
    ρ (FundamentalGroup.mapOfEq
      (q.comp (asContinuousMap (surfaceIterate f n)))
      ((congrArg q (surface_iterate_fixed hx n)).trans hy) (a * e)) = twistedLoop n := by
  let T := FundamentalGroup.mapOfEq (asContinuousMap f) hx
  let k := loopCommutator a b
  let F (n : ℕ) := FundamentalGroup.mapOfEq (asContinuousMap (surfaceIterate f n))
    (surface_iterate_fixed hx n)
  have hzero (p : FundamentalGroup S x) : F 0 p = p := by
    change FundamentalGroup.mapOfEq (ContinuousMap.id S) rfl p = p
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rcases p with ⟨p⟩
    rfl
  have hk : T k = k := by simp only [T, k, loopCommutator, map_mul, map_inv, ha, hb]
  have hstep (n : ℕ) (p : FundamentalGroup S x) : F (n + 1) p = T (F n p) :=
    based_iterate_succ hx n p
  have hF (n : ℕ) : F n a = a ∧ F n e = k ^ n * e * (k ^ n)⁻¹ := by
    induction n with
    | zero => simp only [hzero, pow_zero, inv_one, one_mul, mul_one, and_self]
    | succ n ih =>
      refine ⟨by rw [hstep, ih.1]; exact ha, ?_⟩
      rw [hstep, ih.2]
      change T (k ^ n * e * (k ^ n)⁻¹) = _
      simp only [map_mul, map_inv, map_pow, hk, show T e = k * e * k⁻¹ from he,
        pow_succ, mul_inv_rev, mul_assoc]
  rw [based_map_comp]
  change ρ (FundamentalGroup.mapOfEq q hy (F n (a * e))) = _
  have hqk : ρ (FundamentalGroup.mapOfEq q hy k) = twistCommutator := by
    simp only [k, loopCommutator, map_mul, map_inv, qa, qb, twistCommutator]
  simp only [map_mul, (hF n).1, (hF n).2, map_inv, map_pow, qa, qe, hqk, twistedLoop, mul_assoc]

private def zA (z : Coordinates) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((z 1)^2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private theorem partial_height (i : Fin 2) (z : Coordinates)
    {r : ℝ → ℝ} {d : ℝ} (hr : HasDerivAt r d (z 1)) :
    partialCoordinate i (fun v ↦ r (v 1)) z = if i = 1 then d else 0 := by
  let L : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h := hr.comp_hasFDerivAt z L.hasFDerivAt
  change fderiv ℝ (r ∘ ⇑L) z (Pi.single i 1) = _
  rw [h.fderiv]
  by_cases hi : i = 1
  · subst i
    simp [L]
  · simp [L, hi, Ne.symm hi]

private theorem half_plane_partials (i a b : Fin 2) (z : Coordinates) (hz : z 1 ≠ 0) :
    partialCoordinate i (fun v ↦ zA v a b) z =
      if a = b ∧ i = 1 then -2 / (z 1)^3 else 0 := by
  by_cases hab : a = b
  · subst b
    have hd : HasDerivAt (fun t : ℝ ↦ (t^2)⁻¹) (-2 / (z 1)^3) (z 1) := by
      have hp : HasDerivAt (fun t : ℝ ↦ t^2) (2 * z 1) (z 1) := by
        simpa using hasDerivAt_pow 2 (z 1)
      have hd' := hp.fun_inv (pow_ne_zero 2 hz)
      have heq : -(2 * z 1) / ((z 1)^2)^2 = -2 / (z 1)^3 := by
        field_simp [hz] <;> ring
      rwa [heq] at hd'
    simpa [zA, Matrix.smul_apply] using partial_height i z hd
  · simp [zA, Matrix.one_apply_ne hab, Matrix.smul_apply, partialCoordinate, hab]

private theorem half_plane_christoffel (k i j : Fin 2) (z : Coordinates) (hz : z 1 ≠ 0) :
    christoffel zA k i j z =
      (if i = 1 ∧ j = k then -(z 1)⁻¹ else 0) +
      (if j = 1 ∧ i = k then -(z 1)⁻¹ else 0) +
      (if k = 1 ∧ i = j then (z 1)⁻¹ else 0) := by
  have hInv : (zA z)⁻¹ =
      (z 1)^2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_left_inv
    rw [zA, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hz), one_smul]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [christoffel, hInv, half_plane_partials, hz, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply] <;>
    field_simp [hz] <;> ring

private theorem christoffel_congr {G G' : Coordinates → Matrix (Fin 2) (Fin 2) ℝ}
    {z : Coordinates} (hG : G =ᶠ[𝓝 z] G') (k i j : Fin 2) :
    christoffel G k i j =ᶠ[𝓝 z] christoffel G' k i j := by
  filter_upwards [hG.eventuallyEq_nhds] with v hv
  have hp (a b c : Fin 2) :
      partialCoordinate a (fun w ↦ G w b c) v =
        partialCoordinate a (fun w ↦ G' w b c) v := by
    have hh : (fun w ↦ G w b c) =ᶠ[𝓝 v] (fun w ↦ G' w b c) :=
      hv.fun_comp (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M b c)
    exact congrArg (fun D : Coordinates →L[ℝ] ℝ ↦ D (Pi.single a 1)) hh.fderiv_eq
  have hv' : G v = G' v := hv.self_of_nhds
  change christoffel G k i j v = christoffel G' k i j v
  simp only [christoffel, hp, hv']

private theorem curvature_of_half_plane_charts {S : Type u} [TopologicalSpace S]
    [ChartedSpace Coordinates S] [IsManifold surfaceModel ∞ S]
    (g : SurfaceMetric S) (p : S) (hz : (chartAt Coordinates p p) 1 ≠ 0)
    (hg : coordinateMetric g p =ᶠ[𝓝 (chartAt Coordinates p p)] zA) :
    gaussianCurvature g p = -1 := by
  let z := chartAt Coordinates p p
  change z 1 ≠ 0 at hz
  change coordinateMetric g p =ᶠ[𝓝 z] zA at hg
  have hg' : coordinateMetric g p z = zA z := hg.self_of_nhds
  have hn : ∀ᶠ v : Coordinates in 𝓝 z, v 1 ≠ 0 :=
    (continuous_apply 1).continuousAt.eventually_ne hz
  have hΓ (i j k : Fin 2) := christoffel_congr hg i j k
  have hΓ' (i j k : Fin 2) : christoffel (coordinateMetric g p) i j k z =
      christoffel zA i j k z := (hΓ i j k).self_of_nhds
  have h0 : christoffel zA 0 1 1 =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hn] with v hv
    change christoffel zA 0 1 1 v = 0
    norm_num [half_plane_christoffel, hv]
  have h1 : christoffel zA 0 0 1 =ᶠ[𝓝 z] fun v ↦ -(v 1)⁻¹ := by
    filter_upwards [hn] with v hv
    change christoffel zA 0 0 1 v = -(v 1)⁻¹
    norm_num [half_plane_christoffel, hv]
  have hD0 : partialCoordinate 0 (christoffel (coordinateMetric g p) 0 1 1) z = 0 := by
    unfold partialCoordinate
    rw [((hΓ 0 1 1).trans h0).fderiv_eq]
    simp
  have hD1 : partialCoordinate 1 (christoffel (coordinateMetric g p) 0 0 1) z = ((z 1)^2)⁻¹ := by
    have h : HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((z 1)^2)⁻¹ (z 1) := by
      simpa using (hasDerivAt_inv hz).fun_neg
    have h' := partial_height 1 z h
    unfold partialCoordinate at h' ⊢
    rw [((hΓ 0 0 1).trans h1).fderiv_eq]
    simpa using h'
  change
    (∑ k : Fin 2, coordinateMetric g p z 0 k *
      (partialCoordinate 0 (christoffel (coordinateMetric g p) k 1 1) z -
       partialCoordinate 1 (christoffel (coordinateMetric g p) k 0 1) z +
       ∑ l : Fin 2, (christoffel (coordinateMetric g p) k 0 l z *
         christoffel (coordinateMetric g p) l 1 1 z -
         christoffel (coordinateMetric g p) k 1 l z *
         christoffel (coordinateMetric g p) l 0 1 z))) /
      (coordinateMetric g p z).det = -1
  simp only [Fin.sum_univ_two, hD0, hD1, hg', hΓ']
  norm_num [zA, half_plane_christoffel, hz, Matrix.det_fin_two,
    Matrix.smul_apply, Matrix.one_apply] <;>
    field_simp [hz] <;> ring

private abbrev Doubled {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) :=
  { z : X × ℝ // z.2 = d z.1 ∨ z.2 = -d z.1 }

private def qm {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) : C(X, Doubled d) where
  toFun x := ⟨(x, d x), Or.inl rfl⟩
  continuous_toFun := (continuous_id.prodMk d.continuous).subtype_mk _

private def qy {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) : C(X, Doubled d) where
  toFun x := ⟨(x, -d x), Or.inr rfl⟩
  continuous_toFun := (continuous_id.prodMk d.continuous.neg).subtype_mk _

private def qP {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) : C(Doubled d, X) where
  toFun z := z.val.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

private theorem double_cover {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) :
    range (qm d) ∪ range (qy d) = univ := by
  apply eq_univ_of_forall
  intro z
  rcases z.property with hz | hz
  · exact Or.inl ⟨z.val.1, Subtype.ext (Prod.ext rfl hz.symm)⟩
  · exact Or.inr ⟨z.val.1, Subtype.ext (Prod.ext rfl hz.symm)⟩

private instance doubleCompact {X : Type u} [TopologicalSpace X] [CompactSpace X] (d : C(X, ℝ)) :
    CompactSpace (Doubled d) := by
  constructor
  rw [← double_cover d]
  exact (isCompact_range (qm d).continuous).union (isCompact_range (qy d).continuous)

private theorem double_connected {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
    (d : C(X, ℝ)) (hd : ∃ x, d x = 0) : ConnectedSpace (Doubled d) := by
  obtain ⟨x, hx⟩ := hd
  have hsame : qy d x = qm d x := by
    exact Subtype.ext (Prod.ext rfl (by change -d x = d x; rw [hx, neg_zero]))
  rw [connectedSpace_iff_univ, ← double_cover d]
  exact IsConnected.union ⟨qm d x, ⟨x, rfl⟩, ⟨x, hsame⟩⟩
    (isConnected_range (qm d).continuous) (isConnected_range (qy d).continuous)

private def qZ {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) :
    C(Doubled d, ℝ) :=
  ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtype_val⟩

private theorem doubleSignedHeight_pos {X : Type u} [TopologicalSpace X] {d : C(X, ℝ)}
    (hd : ∀ x, 0 ≤ d x) {z : Doubled d} (hz : 0 ≤ qZ d z) :
    z = qm d (qP d z) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change z.val.2 = d z.val.1
  rcases z.property with h | h
  · exact h
  · change 0 ≤ z.val.2 at hz
    linarith [hd z.val.1]

private theorem zi {X : Type u} [TopologicalSpace X] {d : C(X, ℝ)}
    (hd : ∀ x, 0 ≤ d x) {z : Doubled d} (hz : qZ d z ≤ 0) :
    z = qy d (qP d z) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change z.val.2 = -d z.val.1
  rcases z.property with h | h
  · change z.val.2 ≤ 0 at hz
    linarith [hd z.val.1]
  · exact h

private theorem doubleSignedHeight_zero {X : Type u} [TopologicalSpace X] {d : C(X, ℝ)}
    {z : Doubled d} (hz : qZ d z = 0) : d (qP d z) = 0 := by
  change z.val.2 = 0 at hz
  change d z.val.1 = 0
  rcases z.property with h | h <;> linarith

private def qM {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) (r : ℝ) :
    Set X := {x | d x < r}

private def zB {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) (r : ℝ) :
    Set (Doubled d) := {z | -r < qZ d z}

private def zK {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) (r : ℝ) :
    Set (Doubled d) := {z | qZ d z < r}

private theorem doubleEnlarged_cover {X : Type u} [TopologicalSpace X]
    (d : C(X, ℝ)) {r : ℝ} (hr : 0 < r) :
    IsOpen (zB d r) ∧ IsOpen (zK d r) ∧
      zB d r ∪ zK d r = univ := by
  refine ⟨isOpen_lt continuous_const (qZ d).continuous,
    isOpen_lt (qZ d).continuous continuous_const, eq_univ_of_forall ?_⟩
  intro z
  change -r < qZ d z ∨ qZ d z < r
  by_cases h : -r < qZ d z
  · exact Or.inl h
  · exact Or.inr ((le_of_not_gt h).trans_lt (by linarith))

private theorem doubleEnlarged_inter {X : Type u} [TopologicalSpace X]
    (d : C(X, ℝ)) {r : ℝ} (hd : ∀ x, 0 ≤ d x) :
    zB d r ∩ zK d r = qP d ⁻¹' qM d r := by
  ext z
  change (-r < z.val.2 ∧ z.val.2 < r) ↔ d z.val.1 < r
  rcases z.property with h | h <;> rw [h] <;> constructor
  · exact And.right
  · exact fun h' ↦ ⟨by linarith [hd z.val.1], h'⟩
  · exact fun h' ↦ by linarith [h'.1]
  · exact fun h' ↦ ⟨by linarith, by linarith [hd z.val.1]⟩

private def doubleSwap {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) : Doubled d ≃ₜ Doubled d :=
  let f : Doubled d → Doubled d := fun z ↦
    ⟨(z.val.1, -z.val.2), z.property.elim (fun h ↦ Or.inr (congrArg Neg.neg h))
      (fun h ↦ Or.inl (by rw [h, neg_neg]))⟩
  have hf : Continuous f :=
    ((qP d).continuous.prodMk (qZ d).continuous.neg).subtype_mk _
  have hi : Function.Involutive f := fun z ↦ Subtype.ext (Prod.ext rfl (neg_neg _))
  ⟨⟨f, f, hi, hi⟩, hf, hf⟩

private def doubleEnlargedSwap {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) (r : ℝ) :
    zK d r ≃ₜ zB d r :=
  (doubleSwap d).subtype fun z ↦ by
    change z.val.2 < r ↔ -r < -z.val.2
    exact neg_lt_neg_iff.symm

private theorem continuous_of_closed_pair {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s t : Set A} (hs : IsClosed s) (ht : IsClosed t) (hst : s ∪ t = univ) (f : A → B)
    (hfs : Continuous (fun z : s ↦ f z.val)) (hft : Continuous (fun z : t ↦ f z.val)) :
    Continuous f := by
  rw [← continuousOn_univ, ← hst]
  exact (continuousOn_iff_continuous_domRestrict.mpr hfs).union_of_isClosed
    (continuousOn_iff_continuous_domRestrict.mpr hft) hs ht

private def doubleEnlargedUpperEquiv {X : Type u} [TopologicalSpace X]
    (d : C(X, ℝ)) (hd : ∀ x, 0 ≤ d x) {r : ℝ} (hr : 0 < r)
    (H : C(unitInterval × qM d r, qM d r))
    (h₀ : ∀ x, H (0,x) = x) (h₁ : ∀ x, d (H (1,x)).val = 0)
    (hfix : ∀ t x, d x.val = 0 → H (t,x) = x) :
    ContinuousMap.HomotopyEquiv (zB d r) X := by
  classical
  let U := zB d r
  have hj (x : X) : qm d x ∈ U := by
    change -r < d x
    linarith [hd x]
  let j : C(X, U) := ⟨fun x ↦ ⟨qm d x, hj x⟩,
    (qm d).continuous.subtype_mk hj⟩
  let k : C(U, X) := ⟨fun x ↦ qP d x.val,
    (qP d).continuous.comp continuous_subtype_val⟩
  let s (tx : unitInterval × U) := qZ d tx.2.val
  have hsc : Continuous s :=
    (qZ d).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hneg (tx : unitInterval × U) (hn : s tx ≤ 0) :
      k tx.2 ∈ qM d r := by
    have h := congrArg (qZ d) (zi hd hn)
    change s tx = -d (k tx.2) at h
    have hp : -r < s tx := tx.2.property
    change d (k tx.2) < r
    linarith
  let back (tx : unitInterval × U) (hn : s tx ≤ 0) : U :=
    let p := H (tx.1, ⟨k tx.2, hneg tx hn⟩)
    ⟨qy d p.val, by
      change -r < -d p.val
      exact neg_lt_neg p.property⟩
  have hsame (tx : unitInterval × U) (hz : s tx = 0) : back tx hz.le = tx.2 := by
    apply Subtype.ext
    change qy d (H (tx.1, ⟨k tx.2, _⟩)).val = tx.2.val
    rw [hfix _ _ (doubleSignedHeight_zero hz)]
    exact (zi hd hz.le).symm
  let G (tx : unitInterval × U) : U := if hn : s tx ≤ 0 then back tx hn else tx.2
  have hG : Continuous G := by
    let A : Set (unitInterval × U) := {tx | s tx ≤ 0}
    let B : Set (unitInterval × U) := {tx | 0 ≤ s tx}
    have hA : IsClosed A := isClosed_le hsc continuous_const
    have hB : IsClosed B := isClosed_le continuous_const hsc
    have hAB : A ∪ B = univ := eq_univ_of_forall fun tx ↦ le_total (s tx) 0
    apply continuous_of_closed_pair hA hB hAB
    · have hproj : Continuous (fun tx : A ↦ k tx.val.2) :=
        k.continuous.comp (continuous_snd.comp continuous_subtype_val)
      have harg : Continuous (fun tx : A ↦ (tx.val.1,
          (⟨k tx.val.2, hneg tx.val tx.property⟩ : qM d r))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk (hproj.subtype_mk _)
      have hc : Continuous (fun tx : A ↦ back tx.val tx.property) :=
        ((qy d).continuous.comp (continuous_subtype_val.comp
          (H.continuous.comp harg))).subtype_mk _
      convert hc using 1
      funext tx
      exact dif_pos tx.property
    · convert (continuous_snd.comp continuous_subtype_val : Continuous (fun tx : B ↦ tx.val.2))
        using 1
      funext tx
      by_cases hz : s tx.val ≤ 0
      · exact (dif_pos hz).trans (hsame _ (le_antisymm hz tx.property))
      · exact dif_neg hz
  have hstart (z : U) : G (0,z) = z := by
    by_cases hz : s (0,z) ≤ 0
    · rw [show G (0,z) = back (0,z) hz from dif_pos hz]
      apply Subtype.ext
      change qy d (H (0, ⟨k z, _⟩)).val = z.val
      rw [h₀]
      exact (zi hd hz).symm
    · exact dif_neg hz
  let p : C(U, X) := ⟨fun z ↦ k (G (1,z)),
    k.continuous.comp (hG.comp (continuous_const.prodMk continuous_id))⟩
  have hend (z : U) : G (1,z) = j (p z) := by
    by_cases hz : s (1,z) ≤ 0
    · have he : G (1,z) = back (1,z) hz := dif_pos hz
      rw [he]
      apply Subtype.ext
      let x : qM d r := ⟨k z, hneg (1,z) hz⟩
      have hp : p z = (H (1,x)).val := by
        change k (G (1,z)) = _
        rw [he]
        rfl
      change qy d (H (1,x)).val = qm d (p z)
      rw [hp]
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change -d (H (1,x)).val = d (H (1,x)).val
      rw [h₁, neg_zero]
    · have he : G (1,z) = z := dif_neg hz
      have hp : p z = k z := congrArg k he
      rw [he, hp]
      exact Subtype.ext (doubleSignedHeight_pos hd (le_of_not_ge hz))
  have hleft : (j.comp p).Homotopic (ContinuousMap.id U) :=
    ⟨(show (ContinuousMap.id U).Homotopy (j.comp p) from ⟨⟨G, hG⟩, hstart, hend⟩).symm⟩
  let L : C(unitInterval × U, U) := ⟨fun tx ↦ j (k (G tx)),
    j.continuous.comp (k.continuous.comp hG)⟩
  have hL : (j.comp k).Homotopic (j.comp p) := ⟨
    ⟨L, fun z ↦ congrArg (j.comp k) (hstart z), fun _ ↦ rfl⟩⟩
  have hright : k.comp j = ContinuousMap.id X := by
    ext x
    rfl
  exact ⟨k, j, hL.trans hleft, hright ▸ ContinuousMap.Homotopic.refl _⟩

private def doubleLiftAlong {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {d : C(X, ℝ)} (e : C(Y, ℝ)) (c : C(A, Doubled d))
    (f : C(A, Y)) (h : ∀ a, qZ d (c a) = 0 → e (f a) = 0) :
    C(A, Doubled e) := by
  let s := (qZ d).comp c
  refine ⟨fun a ↦ if 0 ≤ s a then qm e (f a) else qy e (f a), ?_⟩
  refine continuous_if_le (continuous_const : Continuous (fun _ : A ↦ (0 : ℝ)))
    s.continuous ((qm e).continuous.comp f.continuous).continuousOn
    ((qy e).continuous.comp f.continuous).continuousOn ?_
  intro a ha
  exact Subtype.ext (Prod.ext rfl (by
    change e (f a) = -e (f a)
    rw [h a ha.symm, neg_zero]))

private theorem doubleLiftAlong_fold {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {d : C(X, ℝ)} (e : C(Y, ℝ)) (c : C(A, Doubled d))
    (f : C(A, Y)) (h : ∀ a, qZ d (c a) = 0 → e (f a) = 0) (a : A) :
    qP e (doubleLiftAlong e c f h a) = f a := by
  change qP e (if 0 ≤ qZ d (c a)
    then qm e (f a) else qy e (f a)) = f a
  split_ifs <;> rfl

private theorem doubleLiftAlong_fix {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {d : C(X, ℝ)} (c : C(A, Doubled d)) (f : C(A, X))
    (h : ∀ a, qZ d (c a) = 0 → d (f a) = 0) (hd : ∀ x, 0 ≤ d x)
    {a : A} (ha : f a = qP d (c a)) :
    doubleLiftAlong d c f h a = c a := by
  change (if 0 ≤ qZ d (c a) then qm d (f a)
    else qy d (f a)) = c a
  rw [ha]
  split_ifs with hz
  · exact (doubleSignedHeight_pos hd hz).symm
  · exact (zi hd (le_of_not_ge hz)).symm

private theorem double_pathConnected {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (d : C(X, ℝ)) {x : X} (hx : d x = 0) : PathConnectedSpace (Doubled d) := by
  have hsame : qm d x = qy d x := by
    apply Subtype.ext
    exact Prod.ext rfl (by change d x = -d x; rw [hx, neg_zero])
  have hj (z : Doubled d) : Joined (qm d x) z := by
    have hz : z ∈ range (qm d) ∪ range (qy d) := by
      rw [double_cover]
      exact mem_univ _
    rcases hz with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact (PathConnectedSpace.joined x y).map (qm d).continuous
    · rw [hsame]
      exact (PathConnectedSpace.joined x y).map (qy d).continuous
  exact ⟨⟨qm d x⟩, fun a b ↦ (hj a).symm.trans (hj b)⟩

section SmallChains

open CategoryTheory.Limits
open scoped Simplicial

private abbrev qF : ModuleCat.{u} ℂ :=
  ModuleCat.of ℂ (ULift.{u} ℂ)

private abbrev qL : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} ℂ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat.{u} ℂ)).obj qF

private theorem simplicialChains_preserves_pushouts :
    PreservesColimitsOfShape WalkingSpan qL.{u} := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (Opposite.op ⦋n⦌) ⋙
      sigmaConst.obj (qF.{u}))
  infer_instance

private theorem simplicialChains_map_mono {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (qL.map f) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono ((sigmaConst.obj (qF.{u})).map (f.app (Opposite.op ⦋n⦌)))
  infer_instance

private theorem smallChainsSquare {W : SSet.{u}} (A B : W.Subcomplex) :
    IsPushout (qL.map (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)))
      (qL.map (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)))
      (qL.map (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)))
      (qL.map (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B))) := by
  let := simplicialChains_preserves_pushouts.{u}
  let h : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  exact h.isPushout.map qL

private theorem zs {W : SSet.{u}} (A B : W.Subcomplex) :
    (smallChainsSquare A B).shortComplex.ShortExact where
  exact := (smallChainsSquare A B).exact_shortComplex
  mono_f := by
    change Mono (biprod.lift (qL.map
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))) _)
    let := simplicialChains_map_mono (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
    infer_instance
  epi_g := (smallChainsSquare A B).epi_shortComplex_g

private def zI {X : TopCat.{u}} {U V : Set X} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩

private def qD {X : TopCat.{u}} (U : Set X) : (TopCat.toSSet.obj X).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of U ⟶ X))

private abbrev simplexMap {X : TopCat.{u}} {k : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj k) : SimplexCategory.toTop.obj k.unop ⟶ X :=
  σ.down

private theorem mem_singularSubcomplex {X : TopCat.{u}} (U : Set X)
    {k : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj X).obj k) :
    σ ∈ (qD U).obj k ↔ ∀ t, simplexMap σ t ∈ U := by
  change (∃ τ : (TopCat.toSSet.obj (TopCat.of U)).obj k,
    ULift.up (τ.down ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) = σ) ↔ _
  constructor
  · rintro ⟨τ, rfl⟩ t
    exact (simplexMap τ t).property
  · intro h
    refine ⟨ULift.up (TopCat.ofHom ⟨_, (simplexMap σ).hom.continuous.subtype_mk h⟩), ?_⟩
    apply ULift.ext
    apply TopCat.ext
    intro t
    rfl

private theorem singularSubcomplex_inf {X : TopCat.{u}} (U V : Set X) :
    qD (U ∩ V) = qD U ⊓ qD V := by
  apply Subfunctor.ext
  funext k
  ext σ
  change (σ ∈ (qD (U ∩ V)).obj k) ↔
    (σ ∈ (qD U).obj k ∧ σ ∈ (qD V).obj k)
  simp only [mem_singularSubcomplex, Set.mem_inter_iff, forall_and]

private def ze {X : TopCat.{u}} (U : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (qD U : SSet.{u}) := by
  let f : TopCat.of U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let i : TopCat.toSSet.obj (TopCat.of U) ⟶ (qD U : SSet.{u}) :=
    Subfunctor.toRange (TopCat.toSSet.map f)
  have hi : IsIso i := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro k
    rw [isIso_iff_bijective]
    constructor
    · intro σ τ h
      have h' := congrArg Subtype.val h
      apply ULift.ext
      apply TopCat.ext
      intro t
      apply Subtype.ext
      exact congrArg (fun ζ : (TopCat.toSSet.obj X).obj k ↦ simplexMap ζ t) h'
    · rintro ⟨σ, ⟨τ, rfl⟩⟩
      exact ⟨τ, rfl⟩
  exact @asIso _ _ _ _ i hi

private def secondHomologyIso {S : ShortComplex (ChainComplex (ModuleCat.{u} ℂ) ℕ)}
    (hS : S.ShortExact) (h₂ : IsZero (S.X₂.homology 2))
    (hf : HomologicalComplex.homologyMap S.f 1 = 0) :
    S.X₃.homology 2 ≅ S.X₁.homology 1 := by
  let δ := hS.δ 2 1 (rfl : (ComplexShape.down ℕ).Rel 2 1)
  letI : Mono δ := hS.mono_δ 2 1 rfl h₂
  letI : Epi δ := ModuleCat.epi_iff_surjective δ |>.2 (fun x ↦ by
    apply (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₁ 2 1 rfl) x
    simp [hf])
  exact @asIso _ _ _ _ δ (isIso_of_mono_of_epi _)

private def firstHomologyIso {S : ShortComplex (ChainComplex (ModuleCat.{u} ℂ) ℕ)}
    (hS : S.ShortExact) (hf : HomologicalComplex.homologyMap S.f 1 = 0)
    (h₀ : Mono (HomologicalComplex.homologyMap S.f 0)) :
    S.X₂.homology 1 ≅ S.X₃.homology 1 := by
  let g := HomologicalComplex.homologyMap S.g 1
  have δzero : hS.δ 1 0 rfl = 0 := by
    let := h₀
    rw [← cancel_mono (HomologicalComplex.homologyMap S.f 0), zero_comp]
    exact hS.δ_comp 1 0 rfl
  letI : Epi g := ModuleCat.epi_iff_surjective g |>.2 (fun x ↦ by
    apply (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₃ 1 0 rfl) x
    simp [δzero])
  letI : Mono g := ModuleCat.mono_iff_injective g |>.2 (by
    apply (LinearMap.ker_eq_bot).1
    have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (hS.homology_exact₂ 1)
    change LinearMap.range (HomologicalComplex.homologyMap S.f 1).hom =
      LinearMap.ker g.hom at h
    rw [hf] at h
    exact h.symm.trans LinearMap.range_zero)
  exact @asIso _ _ _ _ g (isIso_of_mono_of_epi _)

-- Arity zero is the augmentation degree.
private abbrev qs (K : Type u) (n : ℕ) := (Fin n → K) →₀ ℂ

private def qh (K : Type u) (n : ℕ) :
    qs K (n + 1) →ₗ[ℂ] qs K n :=
  ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • Finsupp.lmapDomain ℂ ℂ (Fin.removeNth i)

private theorem vertexBoundary_single {K : Type u} {n : ℕ} (v : Fin (n + 1) → K) (a : ℂ) :
    qh K n (Finsupp.single v a) =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • Finsupp.single (i.removeNth v) a := by
  simp [qh, LinearMap.sum_apply, Finsupp.mapDomain_single]

private def vertexCone {K : Type u} {n : ℕ} (p : K) :
    qs K n →ₗ[ℂ] qs K (n + 1) :=
  Finsupp.lmapDomain ℂ ℂ (fun v ↦ Fin.cons (α := fun _ ↦ K) p v)

private theorem vertexCone_single {K : Type u} {n : ℕ} (p : K) (v : Fin n → K) (a : ℂ) :
    vertexCone p (Finsupp.single v a) = Finsupp.single (Fin.cons p v) a :=
  Finsupp.mapDomain_single ..

private theorem vertexBoundary_cone {K : Type u} {n : ℕ} (p : K) (c : qs K (n + 1)) :
    qh K (n + 1) (vertexCone p c) = c - vertexCone p (qh K n c) := by
  have h : (qh K (n + 1)).comp (vertexCone p) =
      LinearMap.id - (vertexCone p).comp (qh K n) := by
    apply Finsupp.lhom_ext
    intro v a
    have hs (i : Fin (n + 1)) : i.succ.removeNth (Fin.cons (α := fun _ ↦ K) p v) =
        Fin.cons (α := fun _ ↦ K) p (i.removeNth v) := Fin.cons_comp_succ_succAbove p v i
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      vertexCone_single, vertexBoundary_single]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.removeNth_zero, Fin.tail_cons,
      Fin.val_succ, pow_succ, mul_neg, mul_one, neg_zsmul, hs, Finset.sum_neg_distrib,
      map_sum, map_zsmul, vertexCone_single, sub_eq_add_neg]
  exact LinearMap.congr_fun h c

private theorem vertexBoundary_cone_zero {K : Type u} (p : K) (c : qs K 0) :
    qh K 0 (vertexCone p c) = c := by
  have h : (qh K 0).comp (vertexCone p) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    simp only [LinearMap.comp_apply, LinearMap.id_apply, vertexCone_single,
      vertexBoundary_single]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.removeNth_zero, Fin.tail_cons]
  exact LinearMap.congr_fun h c

private def vertexSimplicialModule (K : Type u) : SimplicialObject (ModuleCat.{u} ℂ) where
  obj k := ModuleCat.of ℂ (qs K (k.unop.len + 1))
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℂ ℂ (fun v ↦ v ∘ f.unop.toOrderHom))
  map_id _ := by
    change ModuleCat.ofHom (Finsupp.lmapDomain ℂ ℂ id) = _
    rw [Finsupp.lmapDomain_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain ℂ ℂ (fun v ↦ v ∘ (g.unop ≫ f.unop).toOrderHom) =
      (Finsupp.lmapDomain ℂ ℂ (fun v ↦ v ∘ g.unop.toOrderHom)).comp
        (Finsupp.lmapDomain ℂ ℂ (fun v ↦ v ∘ f.unop.toOrderHom))
    rw [← Finsupp.lmapDomain_comp]
    rfl

private theorem vertexBoundary_boundary {K : Type u} (n : ℕ) (c : qs K (n + 2)) :
    qh K n (qh K (n + 1) c) = 0 := by
  cases n with
  | zero =>
    have h : (qh K 0).comp (qh K 1) = 0 := by
      apply Finsupp.lhom_ext
      intro v a
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, vertexBoundary_single]
      have h (i : Fin 2) : qh K 0 (Finsupp.single (i.removeNth v) a) =
          Finsupp.single Fin.elim0 a := by
        rw [vertexBoundary_single, Fin.sum_univ_one]
        simp only [Fin.val_zero, pow_zero, one_zsmul]
        congr 1
        funext j
        exact Fin.elim0 j
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
        map_add, map_neg, h, add_neg_cancel]
    exact LinearMap.congr_fun h c
  | succ n =>
    have h := AlternatingFaceMapComplex.d_squared (vertexSimplicialModule K) n
    have hD (k : ℕ) :
        (AlternatingFaceMapComplex.objD (vertexSimplicialModule K) k).hom =
          qh K (k + 1) := by
      simp only [AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
      rfl
    have h' := congrArg ModuleCat.Hom.hom h
    rw [ModuleCat.hom_comp, hD, hD, ModuleCat.hom_zero] at h'
    exact LinearMap.congr_fun h' c

private def qX {K : Type u}
    (avg : ∀ n, (Fin (n + 1) → K) → K) : (n : ℕ) → Module.End ℂ (qs K n) :=
  Nat.rec (motive := fun n ↦ Module.End ℂ (qs K n)) LinearMap.id
    fun n sd ↦ Finsupp.linearCombination ℂ fun v ↦
      vertexCone (avg n v) (sd (qh K n (Finsupp.single v 1)))

private theorem vertexSubdivision_zero {K : Type u} (avg : ∀ n, (Fin (n + 1) → K) → K)
    (c : qs K 0) : qX avg 0 c = c := rfl

private theorem vertexSubdivision_single {K : Type u} (avg : ∀ n, (Fin (n + 1) → K) → K)
    {n : ℕ} (v : Fin (n + 1) → K) (a : ℂ) :
    qX avg (n + 1) (Finsupp.single v a) =
      vertexCone (avg n v) (qX avg n (qh K n (Finsupp.single v a))) := by
  have h : Finsupp.single v a = a • Finsupp.single v (1 : ℂ) :=
    (Finsupp.smul_single_one v a).symm
  calc
    _ = a • vertexCone (avg n v) (qX avg n
        (qh K n (Finsupp.single v 1))) := by
          change Finsupp.linearCombination ℂ _ _ = _
          rw [Finsupp.linearCombination_single]
          rfl
    _ = _ := by rw [h]; simp only [map_smul]

private theorem vertexBoundary_subdivision {K : Type u} (avg : ∀ n, (Fin (n + 1) → K) → K)
    (n : ℕ) (c : qs K (n + 1)) :
    qh K n (qX avg (n + 1) c) =
      qX avg n (qh K n c) := by
  induction n with
  | zero =>
    have h : (qh K 0).comp (qX avg 1) =
        (qX avg 0).comp (qh K 0) := by
      apply Finsupp.lhom_ext
      intro v a
      simp only [LinearMap.comp_apply, vertexSubdivision_single, vertexBoundary_cone_zero]
    exact LinearMap.congr_fun h c
  | succ n ih =>
    have h : (qh K (n + 1)).comp (qX avg (n + 2)) =
        (qX avg (n + 1)).comp (qh K (n + 1)) := by
      apply Finsupp.lhom_ext
      intro v a
      simp only [LinearMap.comp_apply, vertexSubdivision_single, vertexBoundary_cone,
        ih, vertexBoundary_boundary, map_zero, sub_zero]
    exact LinearMap.congr_fun h c

private def zy {K : Type u} {L : Type*} (f : K → L) (n : ℕ) :
    qs K n →ₗ[ℂ] qs L n :=
  Finsupp.lmapDomain ℂ ℂ fun v ↦ f ∘ v

private theorem vertexPush_single {K : Type u} {L : Type*} (f : K → L) {n : ℕ}
    (v : Fin n → K) (a : ℂ) :
    zy f n (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single ..

private theorem vertexPush_boundary {K : Type u} {L : Type*} (f : K → L) (n : ℕ)
    (c : qs K (n + 1)) :
    zy f n (qh K n c) = qh L n (zy f (n + 1) c) := by
  have h : (zy f n).comp (qh K n) =
      (qh L n).comp (zy f (n + 1)) := by
    apply Finsupp.lhom_ext
    intro v a
    simp only [LinearMap.comp_apply, vertexBoundary_single, vertexPush_single, map_sum, map_zsmul]
    rfl
  exact LinearMap.congr_fun h c

private theorem vertexPush_cone {K : Type u} {L : Type*} (f : K → L) {n : ℕ}
    (p : K) (c : qs K n) :
    zy f (n + 1) (vertexCone p c) = vertexCone (f p) (zy f n c) := by
  have h : (zy f (n + 1)).comp (vertexCone p) =
      (vertexCone (f p)).comp (zy f n) := by
    apply Finsupp.lhom_ext
    intro v a
    simp only [LinearMap.comp_apply, vertexPush_single, vertexCone_single]
    congr 1
    exact Fin.comp_cons f p v
  exact LinearMap.congr_fun h c

private theorem vertexPush_subdivision {K : Type u} {L : Type*} (f : K → L)
    (avg : ∀ n, (Fin (n + 1) → K) → K) (avg' : ∀ n, (Fin (n + 1) → L) → L)
    (hf : ∀ n v, f (avg n v) = avg' n (f ∘ v))
    (n : ℕ) (c : qs K n) :
    zy f n (qX avg n c) =
      qX avg' n (zy f n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (zy f (n + 1)).comp (qX avg (n + 1)) =
        (qX avg' (n + 1)).comp (zy f (n + 1)) := by
      apply Finsupp.lhom_ext
      intro v a
      simp only [LinearMap.comp_apply, vertexSubdivision_single, vertexPush_cone, ih, hf,
        vertexPush_boundary, vertexPush_single]
    exact LinearMap.congr_fun h c

private def zj {K : Type u} (avg : ∀ n, (Fin (n + 1) → K) → K) :
    (n : ℕ) → qs K n →ₗ[ℂ] qs K (n + 1) :=
  Nat.rec (motive := fun n ↦ qs K n →ₗ[ℂ] qs K (n + 1)) 0
    fun n T ↦ Finsupp.linearCombination ℂ fun v ↦
      let c := Finsupp.single v 1
      vertexCone (v 0) (qX avg (n + 1) c - c - T (qh K n c))

private theorem vertexHomotopy_zero {K : Type u} (avg : ∀ n, (Fin (n + 1) → K) → K)
    (c : qs K 0) : zj avg 0 c = 0 := rfl

private theorem vertexHomotopy_single {K : Type u} (avg : ∀ n, (Fin (n + 1) → K) → K)
    {n : ℕ} (v : Fin (n + 1) → K) (a : ℂ) :
    let c := Finsupp.single v a
    zj avg (n + 1) c = vertexCone (v 0)
      (qX avg (n + 1) c - c - zj avg n (qh K n c)) := by
  dsimp only
  have h : Finsupp.single v a = a • Finsupp.single v (1 : ℂ) :=
    (Finsupp.smul_single_one v a).symm
  calc
    _ = a • vertexCone (v 0) (qX avg (n + 1) (Finsupp.single v 1) -
        Finsupp.single v 1 -
        zj avg n (qh K n (Finsupp.single v 1))) := by
          change Finsupp.linearCombination ℂ _ _ = _
          rw [Finsupp.linearCombination_single]
          rfl
    _ = _ := by rw [h, ← map_smul, smul_sub, smul_sub]; simp only [map_smul]

private theorem vertexBoundary_homotopy {K : Type u} (avg : ∀ n, (Fin (n + 1) → K) → K)
    (n : ℕ) (c : qs K (n + 1)) :
    qh K (n + 1) (zj avg (n + 1) c) =
      qX avg (n + 1) c - c - zj avg n (qh K n c) := by
  induction n with
  | zero =>
    have h : (qh K 1).comp (zj avg 1) =
        qX avg 1 - LinearMap.id := by
      apply Finsupp.lhom_ext
      intro v a
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        vertexHomotopy_single, vertexHomotopy_zero, sub_zero, vertexBoundary_cone]
      rw [map_sub, vertexBoundary_subdivision, vertexSubdivision_zero, sub_self, map_zero,
        sub_zero]
    simpa only [vertexHomotopy_zero, sub_zero, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply] using LinearMap.congr_fun h c
  | succ n ih =>
    have h : (qh K (n + 2)).comp (zj avg (n + 2)) =
        qX avg (n + 2) - LinearMap.id -
          (zj avg (n + 1)).comp (qh K (n + 1)) := by
      apply Finsupp.lhom_ext
      intro v a
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        vertexHomotopy_single, vertexBoundary_cone, map_sub, vertexBoundary_subdivision,
        ih, vertexBoundary_boundary, map_zero, sub_zero]
      abel
    exact LinearMap.congr_fun h c

private theorem vertexPush_homotopy {K : Type u} {L : Type*} (f : K → L)
    (avg : ∀ n, (Fin (n + 1) → K) → K) (avg' : ∀ n, (Fin (n + 1) → L) → L)
    (hf : ∀ n v, f (avg n v) = avg' n (f ∘ v))
    (n : ℕ) (c : qs K n) :
    zy f (n + 1) (zj avg n c) =
      zj avg' n (zy f n c) := by
  induction n with
  | zero => simp [zj]
  | succ n ih =>
    have h : (zy f (n + 2)).comp (zj avg (n + 1)) =
        (zj avg' (n + 1)).comp (zy f (n + 1)) := by
      apply Finsupp.lhom_ext
      intro v a
      simp only [LinearMap.comp_apply, vertexHomotopy_single, vertexPush_cone, map_sub,
        vertexPush_subdivision f avg avg' hf, ih, vertexPush_boundary, vertexPush_single,
        Function.comp_apply]
    exact LinearMap.congr_fun h c

private abbrev zh {K : Type u} (A : Set K) (n : ℕ) :
    Submodule ℂ (qs K n) := Finsupp.supported ℂ ℂ {v | ∀ i, v i ∈ A}

private theorem vertexSupported_of_single {K : Type u} {i j : ℕ} {A : Set K}
    (f : qs K i →ₗ[ℂ] qs K j)
    (hf : ∀ v : Fin i → K, (∀ k, v k ∈ A) →
      f (Finsupp.single v 1) ∈ zh A j)
    {c : qs K i} (hc : c ∈ zh A i) : f c ∈ zh A j := by
  have h : zh A i ≤ (zh A j).comap f := by
    change Finsupp.supported ℂ ℂ _ ≤ _
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact hf v hv
  exact h hc

private theorem vertexBoundary_supported {K : Type u} {A : Set K} {n : ℕ}
    {c : qs K (n + 1)} (hc : c ∈ zh A (n + 1)) :
    qh K n c ∈ zh A n := by
  apply vertexSupported_of_single (qh K n) _ hc
  intro v hv
  rw [vertexBoundary_single]
  apply Submodule.sum_mem
  intro i _
  exact (zh A n).toAddSubgroup.zsmul_mem
    (Finsupp.single_mem_supported ℂ 1 (fun k ↦ hv (i.succAbove k))) _

private theorem vertexCone_supported {K : Type u} {A : Set K} {n : ℕ}
    {p : K} (hp : p ∈ A) {c : qs K n} (hc : c ∈ zh A n) :
    vertexCone p c ∈ zh A (n + 1) := by
  apply vertexSupported_of_single (vertexCone p) _ hc
  intro v hv
  rw [vertexCone_single]
  apply Finsupp.single_mem_supported ℂ
  change ∀ i, Fin.cons (α := fun _ ↦ K) p v i ∈ A
  intro i
  exact Fin.cases (by simpa using hp) (fun k ↦ by simpa using hv k) i

private theorem vertexSubdivision_supported {K : Type u} {A : Set K}
    (avg : ∀ n, (Fin (n + 1) → K) → K) (ha : ∀ n v, (∀ i, v i ∈ A) → avg n v ∈ A)
    (n : ℕ) {c : qs K n} (hc : c ∈ zh A n) :
    qX avg n c ∈ zh A n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    apply vertexSupported_of_single (qX avg (n + 1)) _ hc
    intro v hv
    rw [vertexSubdivision_single]
    exact vertexCone_supported (ha n v hv)
      (ih (vertexBoundary_supported (Finsupp.single_mem_supported ℂ 1 hv)))

private theorem vertexHomotopy_supported {K : Type u} {A : Set K}
    (avg : ∀ n, (Fin (n + 1) → K) → K) (ha : ∀ n v, (∀ i, v i ∈ A) → avg n v ∈ A)
    (n : ℕ) {c : qs K n} (hc : c ∈ zh A n) :
    zj avg n c ∈ zh A (n + 1) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    apply vertexSupported_of_single (zj avg (n + 1)) _ hc
    intro v hv
    have hv' : Finsupp.single v 1 ∈ zh A (n + 1) :=
      Finsupp.single_mem_supported ℂ 1 hv
    rw [vertexHomotopy_single]
    exact vertexCone_supported (hv 0) (Submodule.sub_mem _
      (Submodule.sub_mem _ (vertexSubdivision_supported avg ha (n + 1) hv') hv')
      (ih (vertexBoundary_supported hv')))

private def vertexMean {E : Type u} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (v : Fin (n + 1) → E) : E := ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, v i

private theorem vertexMean_mem {E : Type u} [AddCommGroup E] [Module ℝ E]
    {A : Set E} (hA : Convex ℝ A) (n : ℕ) (v : Fin (n + 1) → E)
    (hv : ∀ i, v i ∈ A) : vertexMean n v ∈ A := by
  rw [vertexMean, Finset.smul_sum]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  exact hA.sum_mem (fun _ _ ↦ by positivity) (by simp [hn]) (fun i _ ↦ hv i)

private theorem vertexMean_linear {E F : Type u} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (n : ℕ) (v : Fin (n + 1) → E) :
    f (vertexMean n v) = vertexMean n (f ∘ v) := by
  simp [vertexMean]

private def meshFactor (n : ℕ) : ℝ := (n : ℝ) / (n + 1)

private theorem meshFactor_nonneg (n : ℕ) : 0 ≤ meshFactor n := by
  unfold meshFactor
  positivity

private theorem meshFactor_lt_one (n : ℕ) : meshFactor n < 1 := by
  unfold meshFactor
  apply (div_lt_one (by positivity)).2
  linarith

private theorem meshFactor_succ (n : ℕ) : meshFactor n ≤ meshFactor (n + 1) := by
  simp only [meshFactor, Nat.cast_add, Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

private theorem vertexMean_dist {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (v : Fin (n + 1) → E) {y : E} (hy : y ∈ convexHull ℝ (range v)) :
    dist y (vertexMean n v) ≤ meshFactor n * Metric.diam (range v) := by
  let D := Metric.diam (range v)
  suffices h : range v ⊆ Metric.closedBall (vertexMean n v) (meshFactor n * D) from
    convexHull_min h (convex_closedBall _ _) hy
  rintro _ ⟨j, rfl⟩
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : vertexMean n v - v j =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), (v i - v j) := by
    rw [vertexMean, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hterm (i : Fin (n + 1)) : ‖v i - v j‖ ≤ D := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (Set.finite_range v).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  have hj : (∑ i : Fin (n + 1), ‖v i - v j‖) =
      ∑ i ∈ Finset.univ.erase j, ‖v i - v j‖ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), sub_self, norm_zero, add_zero]
  have hbound : ‖∑ i : Fin (n + 1), (v i - v j)‖ ≤ n * D := by
    apply (norm_sum_le _ _).trans
    rw [hj]
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.erase j) ↦ hterm i)
    simpa [Finset.card_erase_of_mem (Finset.mem_univ j), nsmul_eq_mul] using h
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (n * D) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one, meshFactor, div_eq_mul_inv]; ring

private theorem vertexSubdivision_single_diam {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (v : Fin (n + 1) → E) (a : ℂ) {w : Fin (n + 1) → E}
    (hw : w ∈ (qX vertexMean (n + 1) (Finsupp.single v a)).support) :
    Metric.diam (range w) ≤ meshFactor n * Metric.diam (range v) := by
  classical
  induction n with
  | zero =>
    let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg (meshFactor_nonneg _) Metric.diam_nonneg)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [Subsingleton.elim i j, dist_self]
    exact mul_nonneg (meshFactor_nonneg _) Metric.diam_nonneg
  | succ n ih =>
    let c := qX vertexMean (n + 1)
      (qh E (n + 1) (Finsupp.single v a))
    rw [vertexSubdivision_single] at hw
    change w ∈ (Finsupp.mapDomain (fun w' ↦ Fin.cons (α := fun _ ↦ E) (vertexMean (n + 1) v) w') c).support at hw
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    have hs : c ∈ zh (convexHull ℝ (range v)) (n + 1) :=
      vertexSubdivision_supported _ (vertexMean_mem (convex_convexHull ℝ (range v))) _
        (vertexBoundary_supported (Finsupp.single_mem_supported ℂ a
          (fun i ↦ subset_convexHull ℝ (range v) ⟨i, rfl⟩)))
    have hverts : range w' ⊆ convexHull ℝ (range v) := by
      rintro _ ⟨i, rfl⟩
      exact (Finsupp.mem_supported ℂ c).1 hs hw' i
    have hfaces : w' ∈ (∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        qX vertexMean (n + 1) (Finsupp.single (i.removeNth v) a)).support := by
      simpa only [c, vertexBoundary_single, map_sum, map_zsmul] using hw'
    obtain ⟨j, _, hj⟩ := Finsupp.mem_support_finsetSum w' hfaces
    have hdiam : Metric.diam (range w') ≤ meshFactor (n + 1) * Metric.diam (range v) :=
      (ih (j.removeNth v) (Finsupp.support_smul hj)).trans <|
        mul_le_mul (meshFactor_succ n)
          (Metric.diam_mono (by rintro _ ⟨i, rfl⟩; exact ⟨j.succAbove i, rfl⟩)
            (Set.finite_range v).isBounded) Metric.diam_nonneg (meshFactor_nonneg _)
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg (meshFactor_nonneg _) Metric.diam_nonneg)
    rw [Fin.range_cons]
    intro x hx y hy
    rcases Set.mem_insert_iff.1 hx with rfl | hx <;> rcases Set.mem_insert_iff.1 hy with rfl | hy
    · rw [dist_self]
      exact mul_nonneg (meshFactor_nonneg _) Metric.diam_nonneg
    · rw [dist_comm]
      exact vertexMean_dist _ _ (hverts hy)
    · exact vertexMean_dist _ _ (hverts hx)
    · exact (Metric.dist_le_diam_of_mem (Set.finite_range w').isBounded hx hy).trans hdiam


private abbrev StdCell (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private def simplexMean {m : ℕ} (n : ℕ) (v : Fin (n + 1) → StdCell m) : StdCell m :=
  ⟨vertexMean n (fun i ↦ (v i).val),
    vertexMean_mem (convex_stdSimplex ℝ (Fin (m + 1))) n _ (fun i ↦ (v i).property)⟩

private theorem simplexMean_map {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (n : ℕ) (v : Fin (n + 1) → StdCell m) :
    stdSimplex.map f (simplexMean n v) = simplexMean n (stdSimplex.map f ∘ v) := by
  apply Subtype.ext
  exact vertexMean_linear (FunOnFinite.linearMap ℝ ℝ f) n _

private def zY {m n : ℕ} (v : Fin (n + 1) → StdCell m) : C(StdCell n, StdCell m) :=
  ⟨fun x ↦ ⟨Fintype.linearCombination ℝ (fun i ↦ (v i).val) x.val,
    by
      rw [Fintype.linearCombination_apply]
      exact (convex_stdSimplex ℝ (Fin (m + 1))).sum_mem (fun i _ ↦ x.property.1 i)
        x.property.2 (fun i _ ↦ (v i).property)⟩,
    (LinearMap.continuous_of_finiteDimensional _ |>.comp continuous_subtype_val).subtype_mk _⟩

private theorem linearCombination_precomp {m n : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (v : Fin (m + 1) → E) (f : Fin (n + 1) → Fin (m + 1)) :
    (Fintype.linearCombination ℝ v).comp (FunOnFinite.linearMap ℝ ℝ f) =
      Fintype.linearCombination ℝ (v ∘ f) := by
  apply (Pi.basisFun ℝ (Fin (n + 1))).ext
  intro i
  simp [Pi.basisFun_apply, Fintype.linearCombination_apply_single]

private theorem vertexSimplex_precomp {l m n : ℕ} (v : Fin (m + 1) → StdCell l)
    (f : Fin (n + 1) → Fin (m + 1)) (x : StdCell n) :
    zY v (stdSimplex.map f x) = zY (v ∘ f) x := by
  apply Subtype.ext
  exact LinearMap.congr_fun (linearCombination_precomp (fun i ↦ (v i).val) f) x.val

private theorem vertexSimplex_postcomp {l m n : ℕ} (v : Fin (n + 1) → StdCell m)
    (f : Fin (m + 1) → Fin (l + 1)) (x : StdCell n) :
    stdSimplex.map f (zY v x) = zY (stdSimplex.map f ∘ v) x := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (Fintype.linearCombination ℝ (fun i ↦ (v i).val) x.val) =
    Fintype.linearCombination ℝ (fun i ↦ FunOnFinite.linearMap ℝ ℝ f (v i).val) x.val
  simp only [Fintype.linearCombination_apply, map_sum, map_smul]

private theorem vertexSimplex_vertices {n : ℕ} (x : StdCell n) :
    zY (stdSimplex.vertex (S := ℝ) (X := Fin (n + 1))) x = x := by
  apply Subtype.ext
  have h : Fintype.linearCombination ℝ (fun i : Fin (n + 1) ↦ Pi.single i (1 : ℝ)) =
      LinearMap.id := by
    apply (Pi.basisFun ℝ (Fin (n + 1))).ext
    intro i
    simp [Pi.basisFun_apply, Fintype.linearCombination_apply_single]
  exact LinearMap.congr_fun h x.val

private abbrev zG (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

private abbrev singularCellMap {X : TopCat.{u}} {n : ℕ} (σ : zG X n) : C(StdCell n, X) :=
  X.toSSetObjEquiv _ σ

private def qt {X : TopCat.{u}} {m n : ℕ}
    (σ : zG X m) (v : Fin (n + 1) → StdCell m) : zG X n :=
  (X.toSSetObjEquiv _).symm ((singularCellMap σ).comp (zY v))

private theorem vertexSingularSimplex_boundary {X : TopCat.{u}} {m n : ℕ}
    (σ : zG X m) (v : Fin (n + 2) → StdCell m) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (qt σ v) =
      qt σ (i.removeNth v) := by
  apply (X.toSSetObjEquiv _).injective
  ext x : 1
  simp only [TopCat.toSSetObjEquiv_δ_apply, qt, Equiv.apply_symm_apply,
    ContinuousMap.comp_apply, vertexSimplex_precomp]
  rfl

private theorem vertexSingularSimplex_face {X : TopCat.{u}} {m n : ℕ}
    (σ : zG X (m + 1)) (v : Fin (n + 1) → StdCell m) (i : Fin (m + 2)) :
    qt ((TopCat.toSSet.obj X).δ i σ) v =
      qt σ (stdSimplex.map i.succAbove ∘ v) := by
  apply (X.toSSetObjEquiv _).injective
  ext x : 1
  simp only [qt, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
    TopCat.toSSetObjEquiv_δ_apply, vertexSimplex_postcomp]

private theorem vertexSingularSimplex_vertices {X : TopCat.{u}} {n : ℕ}
    (σ : zG X n) : qt σ (stdSimplex.vertex (S := ℝ)) = σ := by
  apply (X.toSSetObjEquiv _).injective
  ext x : 1
  simp only [qt, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
    vertexSimplex_vertices]

private abbrev qV (X : TopCat.{u}) := qL.obj (TopCat.toSSet.obj X)

private def ql {X : TopCat.{u}} {n : ℕ} (σ : zG X n) :
    (qV X).X n :=
  ((TopCat.toSSet.obj X).ιChainComplex (R := qF) σ) (ULift.up 1)

private theorem singularGenerator_d {X : TopCat.{u}} {n : ℕ} (σ : zG X (n + 1)) :
    (qV X).d (n + 1) n (ql σ) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        ql ((TopCat.toSSet.obj X).δ i σ) := by
  have h := (TopCat.toSSet.obj X).ιChainComplex_d (R := qF) σ
  have he := congrArg (fun f : qF ⟶ (qV X).X n ↦
    f.hom (ULift.up 1)) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, ql] using he

private def qj {X : TopCat.{u}} {m : ℕ} (σ : zG X m) (n : ℕ) :
    qs (StdCell m) (n + 1) →ₗ[ℂ] (qV X).X n :=
  Finsupp.linearCombination ℂ (fun v ↦ ql (qt σ v))

private theorem realizeVertexChain_d {X : TopCat.{u}} {m : ℕ} (σ : zG X m)
    (n : ℕ) (c : qs (StdCell m) (n + 2)) :
    (qV X).d (n + 1) n (qj σ (n + 1) c) =
      qj σ n (qh _ (n + 1) c) := by
  have h : ((qV X).d (n + 1) n).hom.comp (qj σ (n + 1)) =
      (qj σ n).comp (qh _ (n + 1)) := by
    apply Finsupp.lhom_ext
    intro v a
    simp only [LinearMap.comp_apply, qj, Finsupp.linearCombination_single,
      vertexBoundary_single, map_smul, map_sum, map_zsmul]
    change a • (qV X).d (n + 1) n (ql (qt σ v)) = _
    rw [singularGenerator_d, Finset.smul_sum]
    simp only [vertexSingularSimplex_boundary, smul_comm a]
  exact LinearMap.congr_fun h c

private theorem realizeVertexChain_face {X : TopCat.{u}} {m : ℕ} (σ : zG X (m + 1))
    (i : Fin (m + 2)) (n : ℕ) (c : qs (StdCell m) (n + 1)) :
    qj ((TopCat.toSSet.obj X).δ i σ) n c =
      qj σ n (zy (stdSimplex.map i.succAbove) (n + 1) c) := by
  have h : qj ((TopCat.toSSet.obj X).δ i σ) n =
      (qj σ n).comp (zy (stdSimplex.map i.succAbove) (n + 1)) := by
    apply Finsupp.lhom_ext
    intro v a
    simp only [qj, Finsupp.linearCombination_single, LinearMap.comp_apply,
      vertexPush_single, vertexSingularSimplex_face]
  exact LinearMap.congr_fun h c

private def originalVertexChain (n : ℕ) : qs (StdCell n) (n + 1) :=
  Finsupp.single (stdSimplex.vertex (S := ℝ)) 1

private theorem realizeVertexChain_original {X : TopCat.{u}} {n : ℕ} (σ : zG X n) :
    qj σ n (originalVertexChain n) = ql σ := by
  simp only [qj, originalVertexChain, Finsupp.linearCombination_single,
    vertexSingularSimplex_vertices, one_smul]

private theorem originalVertexChain_boundary (n : ℕ) :
    qh _ (n + 1) (originalVertexChain (n + 1)) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        zy (stdSimplex.map i.succAbove) (n + 1) (originalVertexChain n) := by
  simp only [originalVertexChain, vertexBoundary_single, vertexPush_single,
    ← Function.comp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  funext j
  exact (stdSimplex.map_vertex _ _).symm

private def singularLift {X : TopCat.{u}} {n : ℕ} {V : ModuleCat.{u} ℂ}
    (v : zG X n → V) : (qV X).X n ⟶ V :=
  (TopCat.toSSet.obj X).isColimitChainComplexXCofan qF n |>.desc
    (Cofan.mk V fun σ ↦ ModuleCat.ofHom
      { toFun := fun a ↦ a.down • v σ
        map_add' := fun a b ↦ add_smul a.down b.down (v σ)
        map_smul' := fun a b ↦ smul_assoc a b.down (v σ) })

private theorem zt {X : TopCat.{u}} {n : ℕ} {V : ModuleCat.{u} ℂ}
    (v : zG X n → V) (σ : zG X n) :
    singularLift v (ql σ) = v σ := by
  have h := ((TopCat.toSSet.obj X).isColimitChainComplexXCofan qF n).fac
    (Cofan.mk V fun τ ↦ ModuleCat.ofHom
      { toFun := fun a ↦ a.down • v τ
        map_add' := fun a b ↦ add_smul a.down b.down (v τ)
        map_smul' := fun a b ↦ smul_assoc a b.down (v τ) }) ⟨σ⟩
  have he := congrArg (fun f : qF ⟶ V ↦ f (ULift.up 1)) h
  change singularLift v (ql σ) = (1 : ℂ) • v σ at he
  simpa only [one_smul] using he

private theorem singular_hom_ext {X : TopCat.{u}} {n : ℕ} {V : ModuleCat.{u} ℂ}
    {f g : (qV X).X n ⟶ V}
    (h : ∀ σ : zG X n, f (ql σ) = g (ql σ)) : f = g := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change f (((TopCat.toSSet.obj X).ιChainComplex (R := qF) σ) a) =
    g (((TopCat.toSSet.obj X).ιChainComplex (R := qF) σ) a)
  obtain ⟨a⟩ := a
  have ha : (ULift.up a : ULift.{u} ℂ) = a • ULift.up 1 := by
    apply ULift.ext
    exact (mul_one a).symm
  rw [ha]
  change f.hom (((TopCat.toSSet.obj X).ιChainComplex (R := qF) σ).hom (a • ULift.up 1)) =
    g.hom (((TopCat.toSSet.obj X).ιChainComplex (R := qF) σ).hom (a • ULift.up 1))
  simpa only [map_smul, ql] using congrArg (a • ·) (h σ)

private def zM (X : TopCat.{u}) (n : ℕ) :
    (qV X).X n ⟶ (qV X).X n :=
  singularLift fun σ ↦
    qj σ n (qX simplexMean (n + 1) (originalVertexChain n))

private def singularSubdivision (X : TopCat.{u}) : qV X ⟶ qV X :=
  ChainComplex.ofHom (zM X) fun n ↦ by
    apply singular_hom_ext
    intro σ
    simp only [ModuleCat.comp_apply, zM, zt,
      realizeVertexChain_d, vertexBoundary_subdivision, originalVertexChain_boundary,
      map_sum, map_zsmul, singularGenerator_d]
    apply Finset.sum_congr rfl
    intro i _
    rw [← vertexPush_subdivision _ _ _ (simplexMean_map i.succAbove),
      ← realizeVertexChain_face]


private def singularHomotopyF (X : TopCat.{u}) (n : ℕ) :
    (qV X).X n ⟶ (qV X).X (n + 1) :=
  singularLift fun σ ↦
    qj σ (n + 1) (zj simplexMean (n + 1) (originalVertexChain n))

private theorem moduleCat_sub_apply {M N : ModuleCat.{u} ℂ} (f g : M ⟶ N) (a : M) :
    (f - g) a = f a - g a := rfl

private theorem singularHomotopy_succ (X : TopCat.{u}) (n : ℕ) :
    singularHomotopyF X (n + 1) ≫ (qV X).d (n + 2) (n + 1) =
      zM X (n + 1) - 𝟙 _ -
        (qV X).d (n + 1) n ≫ singularHomotopyF X n := by
  apply singular_hom_ext
  intro σ
  simp only [moduleCat_sub_apply, ModuleCat.comp_apply, ModuleCat.id_apply,
    singularHomotopyF, zM,
    zt, realizeVertexChain_d, vertexBoundary_homotopy,
    map_sub, realizeVertexChain_original, originalVertexChain_boundary,
    map_sum, map_zsmul, singularGenerator_d]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← vertexPush_homotopy _ _ _ (simplexMean_map i.succAbove),
    ← realizeVertexChain_face]


private theorem singularHomotopy_zero (X : TopCat.{u}) :
    singularHomotopyF X 0 ≫ (qV X).d 1 0 = zM X 0 - 𝟙 _ := by
  apply singular_hom_ext
  intro σ
  simp only [moduleCat_sub_apply, ModuleCat.comp_apply, ModuleCat.id_apply,
    singularHomotopyF, zM,
    zt, realizeVertexChain_d, vertexBoundary_homotopy,
    vertexHomotopy_zero, sub_zero, map_sub, realizeVertexChain_original]

private def singularSubdivisionHomotopy (X : TopCat.{u}) :
    Homotopy (singularSubdivision X) (𝟙 _) where
  hom i j := if h : j = i + 1 then singularHomotopyF X i ≫ eqToHom (congrArg (qV X).X h.symm) else 0
  zero i j h := by
    exact dif_neg (fun e ↦ h e.symm)
  comm i := by
    have hp : (ComplexShape.down ℕ).Rel (i + 1) i := rfl
    rw [prevD_eq _ hp]
    simp only [dif_pos rfl, eqToHom_refl, Category.comp_id]
    change zM X i = _ + singularHomotopyF X i ≫
      (qV X).d (i + 1) i + 𝟙 _
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp [ComplexShape.down_Rel]), singularHomotopy_zero]
      abel
    | succ n =>
      have hn : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
      rw [dNext_eq _ hn]
      simp only [dif_pos rfl, eqToHom_refl, Category.comp_id]
      rw [singularHomotopy_succ]
      abel

private theorem simplexSubdivision_single_diam {m n : ℕ} (v w : Fin (n + 1) → StdCell m)
    (hw : w ∈ (qX simplexMean (n + 1) (Finsupp.single v 1)).support) :
    Metric.diam (range w) ≤ meshFactor n * Metric.diam (range v) := by
  classical
  let val : StdCell m → (Fin (m + 1) → ℝ) := Subtype.val
  have hinj : Function.Injective (fun v : Fin (n + 1) → StdCell m ↦ val ∘ v) := by
    intro v w h
    exact funext fun i ↦ Subtype.val_injective (congrFun h i)
  have h :=
    vertexPush_subdivision val simplexMean vertexMean (fun _ _ ↦ rfl) (n + 1)
      (Finsupp.single v 1)
  rw [vertexPush_single] at h
  have hw' : val ∘ w ∈
      (qX vertexMean (n + 1) (Finsupp.single (val ∘ v) 1)).support := by
    rw [← h, zy, Finsupp.lmapDomain_apply, Finsupp.mapDomain_support_of_injective hinj]
    exact Finset.mem_image_of_mem _ hw
  have hiso : Isometry val := isometry_subtype_coe
  have hb := vertexSubdivision_single_diam n (val ∘ v) 1 hw'
  simpa only [Set.range_comp, hiso.diam_image] using hb

private abbrev MeshSupported (m n : ℕ) (r : ℝ) : Submodule ℂ (qs (StdCell m) (n + 1)) :=
  Finsupp.supported ℂ ℂ {v | Metric.diam (range v) ≤ r}

private theorem simplexSubdivision_mesh {m n : ℕ} {r : ℝ}
    {c : qs (StdCell m) (n + 1)} (hc : c ∈ MeshSupported m n r) :
    qX simplexMean (n + 1) c ∈ MeshSupported m n (meshFactor n * r) := by
  have h : MeshSupported m n r ≤
      (MeshSupported m n (meshFactor n * r)).comap (qX simplexMean (n + 1)) := by
    change Finsupp.supported ℂ ℂ _ ≤ _
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change qX simplexMean (n + 1) (Finsupp.single v 1) ∈ MeshSupported m n _
    rw [Finsupp.mem_supported]
    intro w hw
    exact (simplexSubdivision_single_diam v w hw).trans
      (mul_le_mul_of_nonneg_left hv (meshFactor_nonneg n))
  exact h hc

private theorem simplexSubdivision_iterate_mesh {m n : ℕ} {r : ℝ}
    {c : qs (StdCell m) (n + 1)} (hc : c ∈ MeshSupported m n r) (k : ℕ) :
    (qX simplexMean (n + 1))^[k] c ∈ MeshSupported m n (meshFactor n ^ k * r) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact simplexSubdivision_mesh ih

private theorem vertexSimplex_ball {m n : ℕ} (v : Fin (n + 1) → StdCell m) {r : ℝ}
    (hr : Metric.diam (range v) < r) : range (zY v) ⊆ Metric.ball (v 0) r := by
  rintro _ ⟨x, rfl⟩
  suffices h : (zY v x).val ∈
      Metric.ball (v 0).val r by exact h
  change Fintype.linearCombination ℝ (fun i ↦ (v i).val) x.val ∈ _
  rw [Fintype.linearCombination_apply]
  refine (convex_ball _ _).sum_mem (fun i _ ↦ x.property.1 i) x.property.2 ?_
  intro i _
  apply (Metric.dist_le_diam_of_mem (Set.finite_range v).isBounded ⟨i, rfl⟩ ⟨0, rfl⟩).trans_lt hr

private theorem simplexSubdivision_eventually_small {m n : ℕ} {ι : Type*} (U : ι → Set (StdCell m))
    (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (c : qs (StdCell m) (n + 1)) :
    ∀ᶠ k in Filter.atTop, ∀ w ∈ ((qX simplexMean (n + 1))^[k] c).support,
      ∃ i, range (zY w) ⊆ U i := by
  have hcomp : IsCompact (univ : Set (StdCell m)) := isCompact_univ
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hcomp hopen (by rw [hcover])
  let r := Metric.diam (univ : Set (StdCell m))
  have hc : c ∈ MeshSupported m n r := by
    rw [Finsupp.mem_supported]
    intro v _
    exact Metric.diam_mono (subset_univ _) hcomp.isBounded
  have ht : Tendsto (fun k : ℕ ↦ meshFactor n ^ k * r) Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (meshFactor_nonneg n) (meshFactor_lt_one n)).mul_const r
  filter_upwards [(tendsto_order.mp ht).2 δ hδ] with k hk w hw
  have hd := (Finsupp.mem_supported _ _).mp (simplexSubdivision_iterate_mesh hc k) hw
  obtain ⟨i, hi⟩ := hball (w 0) (mem_univ _)
  exact ⟨i, (vertexSimplex_ball w (lt_of_le_of_lt hd hk)).trans hi⟩

private theorem vertexSimplex_vertex {m n : ℕ} (v : Fin (n + 1) → StdCell m) (i : Fin (n + 1)) :
    zY v (stdSimplex.vertex (S := ℝ) i) = v i := by
  apply Subtype.ext
  exact Fintype.linearCombination_apply_single _ _ _ _ |>.trans (one_smul ℝ _)

private theorem vertexSimplex_comp {l m n : ℕ} (v : Fin (m + 1) → StdCell l)
    (w : Fin (n + 1) → StdCell m) (x : StdCell n) :
    zY v (zY w x) = zY (zY v ∘ w) x := by
  apply Subtype.ext
  let L := Fintype.linearCombination ℝ (fun i ↦ (v i).val)
  change L (Fintype.linearCombination ℝ (fun i ↦ (w i).val) x.val) =
    Fintype.linearCombination ℝ (fun i ↦ L (w i).val) x.val
  simp only [Fintype.linearCombination_apply, map_sum, map_smul]

private theorem vertexSimplex_mean {l m : ℕ} (v : Fin (m + 1) → StdCell l)
    (n : ℕ) (w : Fin (n + 1) → StdCell m) :
    zY v (simplexMean n w) = simplexMean n (zY v ∘ w) := by
  apply Subtype.ext
  exact vertexMean_linear (Fintype.linearCombination ℝ (fun i ↦ (v i).val)) n _

private theorem vertexSingularSimplex_comp {X : TopCat.{u}} {l m n : ℕ}
    (σ : zG X l) (v : Fin (m + 1) → StdCell l) (w : Fin (n + 1) → StdCell m) :
    qt (qt σ v) w =
      qt σ (zY v ∘ w) := by
  apply (X.toSSetObjEquiv _).injective
  ext x : 1
  simp only [qt, Equiv.apply_symm_apply, ContinuousMap.comp_apply, vertexSimplex_comp]

private theorem realizeVertexChain_comp {X : TopCat.{u}} {l m : ℕ}
    (σ : zG X l) (v : Fin (m + 1) → StdCell l) (n : ℕ)
    (c : qs (StdCell m) (n + 1)) :
    qj (qt σ v) n c =
      qj σ n (zy (zY v) (n + 1) c) := by
  have h : qj (qt σ v) n =
      (qj σ n).comp (zy (zY v) (n + 1)) := by
    apply Finsupp.lhom_ext
    intro w a
    simp only [qj, Finsupp.linearCombination_single, LinearMap.comp_apply,
      vertexPush_single, vertexSingularSimplex_comp]
  exact LinearMap.congr_fun h c

private theorem singularSubdivision_realize {X : TopCat.{u}} {m n : ℕ}
    (σ : zG X m) (c : qs (StdCell m) (n + 1)) :
    zM X n (qj σ n c) =
      qj σ n (qX simplexMean (n + 1) c) := by
  have h : (zM X n).hom.comp (qj σ n) =
      (qj σ n).comp (qX simplexMean (n + 1)) := by
    apply Finsupp.lhom_ext
    intro v a
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    have hv : zY v ∘ (stdSimplex.vertex (S := ℝ)) = v := funext (vertexSimplex_vertex v)
    change (zM X n).hom
      (Finsupp.linearCombination ℂ (fun w ↦ ql (qt σ w))
        (Finsupp.single v a)) = _
    rw [Finsupp.linearCombination_single, map_smul]
    change a • singularLift (fun τ ↦
      qj τ n (qX simplexMean (n + 1) (originalVertexChain n)))
        (ql (qt σ v)) = _
    rw [zt, realizeVertexChain_comp,
      vertexPush_subdivision _ _ _ (vertexSimplex_mean v), originalVertexChain, vertexPush_single, hv,
      show Finsupp.single v a = a • Finsupp.single v 1 by simp, map_smul, map_smul]
  exact LinearMap.congr_fun h c

private theorem singularSubdivision_iterate_realize {X : TopCat.{u}} {m n : ℕ}
    (σ : zG X m) (c : qs (StdCell m) (n + 1)) (k : ℕ) :
    (zM X n)^[k] (qj σ n c) =
      qj σ n ((qX simplexMean (n + 1))^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      singularSubdivision_realize]

private abbrev zq {X : TopCat.{u}} {ι : Type*} (U : ι → Set X) :=
  ⨆ i, qD (U i)

private abbrev zS {X : TopCat.{u}} (A : (TopCat.toSSet.obj X).Subcomplex)
    (n : ℕ) : Submodule ℂ ((qV X).X n) :=
  LinearMap.range ((qL.map A.ι).f n).hom

private theorem singularGenerator_mem_subcomplexChainRange {X : TopCat.{u}}
    (A : (TopCat.toSSet.obj X).Subcomplex) {n : ℕ} (σ : zG X n)
    (hσ : σ ∈ A.obj (Opposite.op ⦋n⦌)) :
    ql σ ∈ zS A n := by
  let τ : (A : SSet.{u}) _⦋n⦌ := ⟨σ, hσ⟩
  refine ⟨A.toSSet.ιChainComplex (R := qF) τ (ULift.up 1), ?_⟩
  have h := SSet.ι_chainComplexMap_f (A : SSet.{u}) (TopCat.toSSet.obj X) A.ι
    (R := qF) τ
  have he := congrArg (fun f : qF ⟶ (qV X).X n ↦ f (ULift.up 1)) h
  exact he

private theorem realizeVertexChain_mem_subcomplexChainRange {X : TopCat.{u}} {m n : ℕ}
    (A : (TopCat.toSSet.obj X).Subcomplex) (σ : zG X m)
    (c : qs (StdCell m) (n + 1))
    (hc : ∀ v ∈ c.support, qt σ v ∈ A.obj (Opposite.op ⦋n⦌)) :
    qj σ n c ∈ zS A n := by
  have h : Finsupp.supported ℂ ℂ (c.support : Set (Fin (n + 1) → StdCell m)) ≤
      (zS A n).comap (qj σ n) := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change qj σ n (Finsupp.single v 1) ∈ zS A n
    simp only [qj, Finsupp.linearCombination_single, one_smul]
    exact singularGenerator_mem_subcomplexChainRange A _ (hc v hv)
  exact h (Finsupp.mem_supported_support _ _)

private theorem singularGenerator_eventually_small {X : TopCat.{u}} {ι : Type*}
    (U : ι → Set X) (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    {n : ℕ} (σ : zG X n) :
    ∀ᶠ k in Filter.atTop, (zM X n)^[k] (ql σ) ∈
      zS (zq U) n := by
  have hcov : ⋃ i, (singularCellMap σ) ⁻¹' U i = univ := by
    rw [← preimage_iUnion, hcover, preimage_univ]
  filter_upwards [simplexSubdivision_eventually_small (fun i ↦ (singularCellMap σ) ⁻¹' U i)
    (fun i ↦ (hopen i).preimage (singularCellMap σ).continuous) hcov (originalVertexChain n)]
      with k hk
  rw [← realizeVertexChain_original σ, singularSubdivision_iterate_realize]
  apply realizeVertexChain_mem_subcomplexChainRange
  intro v hv
  obtain ⟨i, hi⟩ := hk v hv
  apply (le_iSup (fun i ↦ qD (U i)) i) _
  apply (mem_singularSubcomplex (U i) _).2
  intro t
  change singularCellMap (qt σ v) t.down ∈ U i
  exact (show (singularCellMap σ).comp (zY v) t.down ∈ U i from hi ⟨t.down, rfl⟩)

private theorem singularGenerators_span (X : TopCat.{u}) (n : ℕ) :
    Submodule.span ℂ (range (@ql X n)) = ⊤ := by
  let V := Submodule.span ℂ (range (@ql X n))
  have hz : (ModuleCat.ofHom V.mkQ :
      (qV X).X n ⟶ ModuleCat.of ℂ (((qV X).X n) ⧸ V)) = 0 := by
    apply singular_hom_ext
    intro σ
    exact (Submodule.Quotient.mk_eq_zero V).2 (Submodule.subset_span ⟨σ, rfl⟩)
  apply top_unique
  intro c _
  exact (Submodule.Quotient.mk_eq_zero V).1
    (congrArg (fun f : (qV X).X n ⟶ ModuleCat.of ℂ
      (((qV X).X n) ⧸ V) ↦ f c) hz)

private theorem singularChain_eventually_small {X : TopCat.{u}} {ι : Type*}
    (U : ι → Set X) (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    {n : ℕ} (c : (qV X).X n) :
    ∀ᶠ k in Filter.atTop, (zM X n)^[k] c ∈
      zS (zq U) n := by
  have hc : c ∈ Submodule.span ℂ (range (@ql X n)) := by
    rw [singularGenerators_span]
    trivial
  let D : Module.End ℂ ((qV X).X n) := (zM X n).hom
  suffices h : ∀ᶠ k in Filter.atTop, (D ^ k) c ∈ zS (zq U) n by
    simpa only [Module.End.pow_apply] using h
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    simpa only [Module.End.pow_apply] using singularGenerator_eventually_small U hopen hcover σ
  | zero =>
    exact Filter.Eventually.of_forall fun k ↦ by simp
  | add x y hx hy ihx ihy =>
    filter_upwards [ihx, ihy] with k hk h'k
    rw [map_add]
    exact Submodule.add_mem _ hk h'k
  | smul a x hx ih =>
    filter_upwards [ih] with k hk
    rw [map_smul]
    exact Submodule.smul_mem _ _ hk


private theorem coverSubcomplex_precomp {X : TopCat.{u}} {ι : Type*}
    (U : ι → Set X) {m n : ℕ} {σ : zG X m}
    (hσ : σ ∈ (zq U).obj (Opposite.op ⦋m⦌))
    (v : Fin (n + 1) → StdCell m) :
    qt σ v ∈ (zq U).obj (Opposite.op ⦋n⦌) := by
  simp only [zq, Subfunctor.iSup_obj, Set.mem_iUnion] at hσ ⊢
  obtain ⟨i, hi⟩ := hσ
  refine ⟨i, (mem_singularSubcomplex (U i) _).2 fun t ↦ ?_⟩
  exact (mem_singularSubcomplex (U i) _).1 hi (ULift.up (zY v t.down))

private theorem map_preserves_subcomplexChainRange {X : TopCat.{u}}
    (A : (TopCat.toSSet.obj X).Subcomplex) {m n : ℕ}
    (F : (qV X).X m ⟶ (qV X).X n)
    (hF : ∀ (σ : zG X m), σ ∈ A.obj (Opposite.op ⦋m⦌) →
      F (ql σ) ∈ zS A n)
    (c : (qV X).X m) (hc : c ∈ zS A m) :
    F c ∈ zS A n := by
  let j := qL.map A.ι
  let R := zS A n
  let proj : (qV X).X n ⟶ ModuleCat.of ℂ (((qV X).X n) ⧸ R) :=
    ModuleCat.ofHom R.mkQ
  have hzero : j.f m ≫ F ≫ proj = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, SSet.ι_chainComplexMap_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    obtain ⟨a⟩ := a
    have ha : (ULift.up a : ULift.{u} ℂ) = a • ULift.up 1 := by
      apply ULift.ext
      exact (mul_one a).symm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, ha, map_smul]
    apply congrArg (a • ·)
    exact (Submodule.Quotient.mk_eq_zero R).2 (hF σ.val σ.property)
  obtain ⟨b, rfl⟩ := hc
  apply (Submodule.Quotient.mk_eq_zero R).1
  have hb := congrArg (fun f : (qL.obj (A : SSet.{u})).X m ⟶
    ModuleCat.of ℂ (((qV X).X n) ⧸ R) ↦ f b) hzero
  exact hb

private theorem singularSubdivision_preserves_small {X : TopCat.{u}} {ι : Type*}
    (U : ι → Set X) {n : ℕ} (c : (qV X).X n)
    (hc : c ∈ zS (zq U) n) :
    zM X n c ∈ zS (zq U) n := by
  refine map_preserves_subcomplexChainRange _ _ (fun σ hσ ↦ ?_) c hc
  rw [zM, zt]
  exact realizeVertexChain_mem_subcomplexChainRange _ _ _ (fun v _ ↦
    coverSubcomplex_precomp U hσ v)

private theorem singularHomotopy_preserves_small {X : TopCat.{u}} {ι : Type*}
    (U : ι → Set X) {m n : ℕ} (c : (qV X).X m)
    (hc : c ∈ zS (zq U) m) :
    (singularSubdivisionHomotopy X).hom m n c ∈
      zS (zq U) n := by
  by_cases h : n = m + 1
  · subst n
    change (if h : m + 1 = m + 1 then singularHomotopyF X m ≫
      eqToHom (congrArg (qV X).X h.symm) else 0) c ∈ _
    simp only [dif_pos rfl, eqToHom_refl, Category.comp_id]
    refine map_preserves_subcomplexChainRange _ _ (fun σ hσ ↦ ?_) c hc
    rw [singularHomotopyF, zt]
    exact realizeVertexChain_mem_subcomplexChainRange _ _ _ (fun v _ ↦
      coverSubcomplex_precomp U hσ v)
  · have hz := (singularSubdivisionHomotopy X).zero m n (fun e ↦ h e.symm)
    rw [hz]
    exact Submodule.zero_mem _

section ChainQuotient

open HomologicalComplex

private abbrev SurfaceChains := ChainComplex (ModuleCat.{u} ℂ) ℕ

variable {C D : SurfaceChains.{u}} (j : C ⟶ D)

private abbrev zl (n : ℕ) : Submodule ℂ (D.X n) := LinearMap.range (j.f n).hom

private abbrev chainQuotientObj (n : ℕ) : ModuleCat.{u} ℂ :=
  ModuleCat.of ℂ ((D.X n) ⧸ zl j n)

private def chainQuotientπF (n : ℕ) : D.X n ⟶ chainQuotientObj j n :=
  ModuleCat.ofHom (zl j n).mkQ

private instance chainQuotientπF_epi (n : ℕ) : Epi (chainQuotientπF j n) :=
  ModuleCat.epi_iff_surjective _ |>.2 (zl j n).mkQ_surjective

private def chainQuotientMapF {m n : ℕ} (g : D.X m ⟶ D.X n)
    (hg : ∀ x ∈ zl j m, g x ∈ zl j n) :
    chainQuotientObj j m ⟶ chainQuotientObj j n :=
  ModuleCat.ofHom ((zl j m).mapQ (zl j n) g.hom hg)

private theorem zu {m n : ℕ} (g : D.X m ⟶ D.X n)
    (hg : ∀ x ∈ zl j m, g x ∈ zl j n) :
    chainQuotientπF j m ≫ chainQuotientMapF j g hg = g ≫ chainQuotientπF j n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private theorem d_preserves_chainRange {m n : ℕ} (x : D.X m) (hx : x ∈ zl j m) :
    D.d m n x ∈ zl j n := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨C.d m n y, DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (j.comm m n).symm) y⟩

private abbrev chainQuotient : SurfaceChains.{u} where
  X := chainQuotientObj j
  d m n := chainQuotientMapF j (D.d m n) (d_preserves_chainRange j)
  shape m n h := by
    apply (cancel_epi (chainQuotientπF j m)).1
    rw [zu, D.shape m n h, zero_comp, comp_zero]
  d_comp_d' m n p _ _ := by
    apply (cancel_epi (chainQuotientπF j m)).1
    rw [← Category.assoc, zu, Category.assoc,
      zu, ← Category.assoc, d_comp_d, zero_comp, comp_zero]

private def chainQuotientπ : D ⟶ chainQuotient j where
  f := chainQuotientπF j
  comm' m n _ := zu j (D.d m n) _

private def chainQuotientShortComplex : ShortComplex SurfaceChains.{u} :=
  ShortComplex.mk j (chainQuotientπ j) (by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)

private theorem chainQuotient_shortExact
    (hj : ∀ n, Mono (j.f n)) : (chainQuotientShortComplex j).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ShortComplex.ShortExact.mk' ?_ (hj n) (chainQuotientπF_epi j n)
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero (zl j n)).1 hx

private def chainQuotientMap (F : D ⟶ D)
    (hF : ∀ n x, x ∈ zl j n → F.f n x ∈ zl j n) :
    chainQuotient j ⟶ chainQuotient j where
  f n := chainQuotientMapF j (F.f n) (hF n)
  comm' m n _ := by
    change chainQuotientMapF j (F.f m) _ ≫ chainQuotientMapF j (D.d m n) _ =
      chainQuotientMapF j (D.d m n) _ ≫ chainQuotientMapF j (F.f n) _
    apply (cancel_epi (chainQuotientπF j m)).1
    simp only [← Category.assoc, zu]
    simp only [Category.assoc, zu, F.comm_assoc]

private theorem chainQuotientMap_comm (F : D ⟶ D)
    (hF : ∀ n x, x ∈ zl j n → F.f n x ∈ zl j n) :
    chainQuotientπ j ≫ chainQuotientMap j F hF = F ≫ chainQuotientπ j := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact zu j (F.f n) _

private def chainQuotientHomotopy {F : D ⟶ D}
    (hF : ∀ n x, x ∈ zl j n → F.f n x ∈ zl j n)
    (H : Homotopy F (𝟙 _))
    (hH : ∀ m n x, x ∈ zl j m → H.hom m n x ∈ zl j n) :
    Homotopy (chainQuotientMap j F hF) (𝟙 _) := by
  let h (m n : ℕ) : (chainQuotient j).X m ⟶ (chainQuotient j).X n :=
    chainQuotientMapF j (H.hom m n) (hH m n)
  have hc (m n : ℕ) : (chainQuotientπ j).f m ≫ h m n =
      H.hom m n ≫ (chainQuotientπ j).f n := zu j _ _
  refine ⟨h, ?_, ?_⟩
  · intro m n hmn
    apply (cancel_epi (chainQuotientπF j m)).1
    change (chainQuotientπ j).f m ≫ h m n = (chainQuotientπ j).f m ≫ 0
    rw [hc, H.zero m n hmn, zero_comp, comp_zero]
  · intro n
    let q := chainQuotientπ j
    apply (cancel_epi (chainQuotientπF j n)).1
    change q.f n ≫ (chainQuotientMap j F hF).f n =
      q.f n ≫ (dNext n h + prevD n h + 𝟙 _)
    have hleft : q.f n ≫ (chainQuotientMap j F hF).f n = F.f n ≫ q.f n :=
      zu j _ _
    rw [hleft, H.comm n]
    simp only [Preadditive.comp_add, Preadditive.add_comp, id_f,
      Category.id_comp, Category.comp_id]
    rw [← dNext_comp_left q h, ← prevD_comp_left q h, ← dNext_comp_right H.hom q,
      ← prevD_comp_right H.hom q]
    have ht : (fun (i k : ℕ) ↦ H.hom i k ≫ q.f k) =
        (fun (i k : ℕ) ↦ q.f i ≫ h i k) :=
      funext fun i ↦ funext fun k ↦ (hc i k).symm
    rw [ht]

private def chainIterate (F : D ⟶ D) (k : ℕ) : D ⟶ D :=
  Nat.rec (𝟙 D) (fun _ g ↦ g ≫ F) k

private theorem chainIterate_f (F : D ⟶ D) (k n : ℕ) (x : D.X n) :
    (chainIterate F k).f n x = (F.f n)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change F.f n ((chainIterate F k).f n x) = _
    rw [Function.iterate_succ_apply', ih]

private theorem chainIterate_homologyMap {F : D ⟶ D} (H : Homotopy F (𝟙 _))
    (k n : ℕ) : homologyMap (chainIterate F k) n = 𝟙 _ := by
  induction k with
  | zero => exact homologyMap_id _ _
  | succ k ih =>
    change homologyMap (chainIterate F k ≫ F) n = _
    rw [homologyMap_comp, ih, H.homologyMap_eq, homologyMap_id, Category.id_comp]

private theorem chainIterate_comm {E : SurfaceChains.{u}} (q : D ⟶ E)
    (F : D ⟶ D) (G : E ⟶ E) (h : q ≫ G = F ≫ q) (k : ℕ) :
    q ≫ chainIterate G k = chainIterate F k ≫ q := by
  induction k with
  | zero => simp [chainIterate]
  | succ k ih =>
    change q ≫ chainIterate G k ≫ G = (chainIterate F k ≫ F) ≫ q
    rw [← Category.assoc, ih, Category.assoc, h, Category.assoc]

private theorem chainQuotient_isZero_homology {F : D ⟶ D}
    (hF : ∀ n x, x ∈ zl j n → F.f n x ∈ zl j n)
    (H : Homotopy F (𝟙 _))
    (hH : ∀ m n x, x ∈ zl j m → H.hom m n x ∈ zl j n)
    (hsmall : ∀ n (x : D.X n), ∃ k : ℕ, (F.f n)^[k] x ∈ zl j n)
    (n : ℕ) : IsZero ((chainQuotient j).homology n) := by
  let Q := chainQuotient j
  let q := chainQuotientπ j
  let G := chainQuotientMap j F hF
  have HG : Homotopy G (𝟙 Q) := chainQuotientHomotopy j hF H hH
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (Q.homologyπ n)).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, hx⟩ := (zl j n).mkQ_surjective (Q.iCycles n z)
  change q.f n x = Q.iCycles n z at hx
  obtain ⟨k, hk⟩ := hsmall n x
  let T := chainIterate G k
  have hc : q ≫ T = chainIterate F k ≫ q :=
    chainIterate_comm q F G (chainQuotientMap_comm j F hF) k
  have he := DFunLike.congr_fun (congrArg (fun f : D ⟶ Q ↦ (f.f n).hom) hc) x
  change T.f n (q.f n x) = q.f n ((chainIterate F k).f n x) at he
  rw [hx, chainIterate_f F k n x] at he
  have hz : Q.iCycles n (cyclesMap T n z) = 0 := by
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i T n)) z
    change Q.iCycles n (cyclesMap T n z) = T.f n (Q.iCycles n z) at h
    rw [h, he]
    exact (Submodule.Quotient.mk_eq_zero _).2 hk
  have hz' : cyclesMap T n z = 0 := (ModuleCat.mono_iff_injective (Q.iCycles n)).1
    inferInstance (hz.trans (map_zero (Q.iCycles n).hom).symm)
  have hp := homologyπ_naturality T n
  rw [chainIterate_homologyMap HG k n] at hp
  have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hp.symm) z
  change Q.homologyπ n (cyclesMap T n z) = Q.homologyπ n z at hh
  rw [hz', map_zero] at hh
  exact hh.symm

end ChainQuotient

private theorem coverChains_homologyMap_isIso {X : TopCat.{u}} {ι : Type*}
    (U : ι → Set X) (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (n : ℕ) : IsIso (HomologicalComplex.homologyMap
      (qL.map (zq U).ι) n) := by
  let A := zq U
  let j := qL.map A.ι
  have hj (k : ℕ) : Mono (j.f k) := by
    change Mono ((sigmaConst.obj qF).map (A.ι.app (Opposite.op ⦋k⦌)))
    infer_instance
  let S := chainQuotientShortComplex j
  have hS : S.ShortExact := chainQuotient_shortExact j hj
  have hz (k : ℕ) : IsZero (S.X₃.homology k) :=
    chainQuotient_isZero_homology j
      (fun _ ↦ singularSubdivision_preserves_small U)
      (singularSubdivisionHomotopy X)
      (fun _ _ ↦ singularHomotopy_preserves_small U)
      (fun _ x ↦ (singularChain_eventually_small U hopen hcover x).exists) k
  letI : Epi (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f ((hz n).eq_of_tgt _ _)
  letI : Mono (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₁ (n + 1) n rfl).mono_g ((hz (n + 1)).eq_of_src _ _)
  exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap S.f n)

private abbrev zU (n : ℕ) :
    ChainComplex (ModuleCat.{u} ℂ) ℕ ⥤ ModuleCat.{u} ℂ :=
  HomologicalComplex.homologyFunctor _ _ n

private def qS {X : TopCat.{u}} (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private theorem singularSubcomplexIso_ι {X : TopCat.{u}} (U : Set X) :
    (ze U).hom ≫ (qD U).ι =
      TopCat.toSSet.map (qS U) :=
  Subfunctor.toRange_ι _

private theorem singularSubcomplexIso_restrict {X : TopCat.{u}} (U V : Set X)
    (h : U ⊆ V) (h' : qD U ≤ qD V) :
    (ze U).hom ≫ SSet.Subcomplex.homOfLE h' =
      TopCat.toSSet.map (zI h) ≫ (ze V).hom := by
  rw [← cancel_mono (qD V).ι, Category.assoc,
    SSet.Subcomplex.homOfLE_ι, Category.assoc, singularSubcomplexIso_ι,
    singularSubcomplexIso_ι, ← Functor.map_comp]
  rfl

private theorem openPair_homology_isIso {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    IsIso ((zU n).map (qL.map
      (qD U ⊔ qD V).ι)) := by
  let W (b : Bool) : Set X := cond b U V
  have hopen (b : Bool) : IsOpen (W b) := by cases b <;> assumption
  have hcover : ⋃ b, W b = univ := by
    change (⨆ b, W b) = univ
    rw [iSup_bool_eq]
    exact hUV
  have h := coverChains_homologyMap_isIso W hopen hcover n
  have heq : zq W = qD U ⊔ qD V := by
    simp only [zq, iSup_bool_eq, W, Bool.cond_true, Bool.cond_false]
  change IsIso ((zU n).map (qL.map (zq W).ι)) at h
  rwa [heq] at h

private def qr {X : TopCat.{u}} (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℂ) ℕ) :=
  (smallChainsSquare (qD U) (qD V)).shortComplex

private def zT {X : TopCat.{u}} (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of (U ∩ V : Set X)) ≅
      (qD U ⊓ qD V : (TopCat.toSSet.obj X).Subcomplex).toSSet :=
  ze (U ∩ V) ≪≫
    eqToIso (congrArg (fun A : (TopCat.toSSet.obj X).Subcomplex ↦ (A : SSet))
      (singularSubcomplex_inf U V))

private def zQ {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    homology n (U ∩ V : Set X) ≅ (qr U V).X₁.homology n :=
  (zU n).mapIso (qL.mapIso (zT U V))

private theorem subcomplexEqToIso_comp_ι {Y : SSet.{u}} {A B : Y.Subcomplex} (h : A = B) :
    (eqToIso (congrArg (fun C : Y.Subcomplex ↦ (C : SSet)) h)).hom ≫ B.ι = A.ι := by
  subst B
  simp

private theorem openPairIntersectionSSetIso_ι {X : TopCat.{u}} (U V : Set X) :
    (zT U V).hom ≫ (qD U ⊓ qD V).ι =
      TopCat.toSSet.map (qS (U ∩ V)) := by
  rw [zT, Iso.trans_hom, Category.assoc,
    subcomplexEqToIso_comp_ι (singularSubcomplex_inf U V), singularSubcomplexIso_ι]

private theorem openPairIntersectionSSetIso_restrict {X : TopCat.{u}} (U V W : Set X)
    (h : U ∩ V ⊆ W) (h' : qD U ⊓ qD V ≤ qD W) :
    (zT U V).hom ≫ SSet.Subcomplex.homOfLE h' =
      TopCat.toSSet.map (zI h) ≫ (ze W).hom := by
  rw [← cancel_mono (qD W).ι, Category.assoc,
    SSet.Subcomplex.homOfLE_ι, Category.assoc, singularSubcomplexIso_ι,
    zT, Iso.trans_hom, Category.assoc,
    subcomplexEqToIso_comp_ι (singularSubcomplex_inf U V),
    singularSubcomplexIso_ι, ← Functor.map_comp]
  rfl

private def zm {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    (homology n U ⊞ homology n V) ≅ (qr U V).X₂.homology n := by
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts (zU n)
  exact biprod.mapIso ((zU n).mapIso (qL.mapIso (ze U)))
    ((zU n).mapIso (qL.mapIso (ze V))) ≪≫
      ((zU n).mapBiprod (qL.obj (qD U : SSet))
        (qL.obj (qD V : SSet))).symm

private def openPairAmbientIso {X : TopCat.{u}} (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    (qr U V).X₃.homology n ≅ homology n X := by
  exact @asIso _ _ _ _ _ (openPair_homology_isIso U V hU hV hUV n)

private theorem openPairMiddleIso_comp_g {X : TopCat.{u}} (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    (zm U V n).hom ≫
        (zU n).map (qr U V).g ≫
        (openPairAmbientIso U V hU hV hUV n).hom =
      biprod.desc ((complexHomology n).map (qS U))
        ((complexHomology n).map (qS V)) := by
  let H := zU n
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts H
  let A := qD U
  let B := qD V
  let i := qL.map (A ⊔ B).ι
  let iU := qL.map (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
  let iV := qL.map (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B))
  let sU := qL.map (ze U).hom
  let sV := qL.map (ze V).hom
  let fU := qL.map (TopCat.toSSet.map (qS U))
  let fV := qL.map (TopCat.toSSet.map (qS V))
  have hU' : sU ≫ iU ≫ i = fU := by
    simp only [sU, iU, i, fU, ← Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
    exact congrArg qL.map (singularSubcomplexIso_ι U)
  have hV' : sV ≫ iV ≫ i = fV := by
    simp only [sV, iV, i, fV, ← Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
    exact congrArg qL.map (singularSubcomplexIso_ι V)
  change (biprod.map (H.map sU) (H.map sV) ≫ (H.mapBiprod _ _).inv) ≫
    H.map (biprod.desc iU iV) ≫ H.map i = biprod.desc (H.map fU) (H.map fV)
  rw [Category.assoc, ← Category.assoc (H.mapBiprod _ _).inv, biprod.mapBiprod_inv_map_desc]
  apply biprod.hom_ext' <;>
    simp only [Category.assoc, biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, biprod.inl_desc, biprod.inr_desc, ← H.map_comp, hU', hV']

private theorem openPair_f_comparison {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    (zQ U V n).hom ≫ (zU n).map (qr U V).f =
      biprod.lift ((complexHomology n).map (zI (U := U ∩ V) (V := U) inter_subset_left))
        (- (complexHomology n).map (zI (U := U ∩ V) (V := V) inter_subset_right)) ≫
        (zm U V n).hom := by
  let H := zU n
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts H
  let A := qD U
  let B := qD V
  let jU := qL.map (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
  let jV := qL.map (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
  let s := qL.map (zT U V).hom
  let sU := qL.map (ze U).hom
  let sV := qL.map (ze V).hom
  let fU := qL.map (TopCat.toSSet.map
    (zI (U := U ∩ V) (V := U) inter_subset_left))
  let fV := qL.map (TopCat.toSSet.map
    (zI (U := U ∩ V) (V := V) inter_subset_right))
  have hU : s ≫ jU = fU ≫ sU := by
    simp only [s, jU, fU, sU, ← Functor.map_comp]
    exact congrArg qL.map
      (openPairIntersectionSSetIso_restrict U V U inter_subset_left inf_le_left)
  have hV : s ≫ jV = fV ≫ sV := by
    simp only [s, jV, fV, sV, ← Functor.map_comp]
    exact congrArg qL.map
      (openPairIntersectionSSetIso_restrict U V V inter_subset_right inf_le_right)
  let cmp := H.mapBiprod (qL.obj (A : SSet)) (qL.obj (B : SSet))
  change H.map s ≫ H.map (biprod.lift jU (-jV)) = biprod.lift (H.map fU) (- H.map fV) ≫
    (biprod.map (H.map sU) (H.map sV) ≫ cmp.inv)
  rw [← cancel_mono cmp.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change H.map s ≫ (H.map (biprod.lift jU (-jV)) ≫ (H.mapBiprod _ _).hom) = _
  rw [biprod.map_lift_mapBiprod]
  apply biprod.hom_ext
  · simp only [Category.assoc]
    rw [biprod.map_fst (H.map sU) (H.map sV)]
    simp only [biprod.lift_fst_assoc, biprod.lift_fst, ← H.map_comp, hU]
  · simp only [Category.assoc]
    rw [biprod.map_snd (H.map sU) (H.map sV)]
    simp only [biprod.lift_snd_assoc, biprod.lift_snd, Functor.map_neg,
      Preadditive.comp_neg, Preadditive.neg_comp, ← H.map_comp, hV]

private theorem openPair_f_eq_zero {X : TopCat.{u}} (U V : Set X) (n : ℕ)
    (hU : (complexHomology n).map (zI (U := U ∩ V) (V := U) inter_subset_left) = 0)
    (hV : (complexHomology n).map (zI (U := U ∩ V) (V := V) inter_subset_right) = 0) :
    (zU n).map (qr U V).f = 0 := by
  have h := openPair_f_comparison U V n
  have hz : biprod.lift
      ((complexHomology n).map (zI (U := U ∩ V) (V := U) inter_subset_left))
      (- (complexHomology n).map (zI (U := U ∩ V) (V := V) inter_subset_right)) = 0 := by
    apply biprod.hom_ext
    · simpa only [biprod.lift_fst, zero_comp] using hU
    · simpa only [biprod.lift_snd, zero_comp, hV, neg_zero]
  have hzero : (zQ U V n).hom ≫
      (zU n).map (qr U V).f = 0 := by
    rw [h, hz, zero_comp] <;> rfl
  change (HomologicalComplex.homologyMap (qr U V).f n :
    (qr U V).X₁.homology n ⟶ (qr U V).X₂.homology n) = 0
  apply (cancel_epi (zQ U V n).hom).1
  exact hzero.trans comp_zero.symm

private theorem openPair_f_mono {X : TopCat.{u}} (U V : Set X)
    (h₀ : Mono ((complexHomology 0).map
      (zI (U := U ∩ V) (V := U) inter_subset_left))) :
    Mono ((zU 0).map (qr U V).f) := by
  let fU := (complexHomology 0).map (zI (U := U ∩ V) (V := U) inter_subset_left)
  let fV := (complexHomology 0).map (zI (U := U ∩ V) (V := V) inter_subset_right)
  letI : Mono fU := h₀
  letI : Mono (biprod.lift fU (-fV)) := mono_of_mono_fac (biprod.lift_fst fU (-fV))
  have h : Mono (biprod.lift fU (-fV) ≫ (zm U V 0).hom) := inferInstance
  change Mono (biprod.lift _ _ ≫ _) at h
  rw [← openPair_f_comparison U V 0] at h
  exact (mono_comp_iff_of_isIso (zQ U V 0).hom _).1 h

private def openPairSecondIso {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h₂U : IsZero (homology 2 U)) (h₂V : IsZero (homology 2 V))
    (h₁U : (complexHomology 1).map (zI (U := U ∩ V) (V := U) inter_subset_left) = 0)
    (h₁V : (complexHomology 1).map (zI (U := U ∩ V) (V := V) inter_subset_right) = 0) :
    homology 2 X ≅ homology 1 (U ∩ V : Set X) := by
  have h₂ := (biprod_isZero_iff (homology 2 U) (homology 2 V)).2 ⟨h₂U, h₂V⟩
  have h₂' := IsZero.of_iso h₂ (zm U V 2).symm
  exact (openPairAmbientIso U V hU hV hUV 2).symm ≪≫
    secondHomologyIso (zs (qD U) (qD V))
      h₂' (openPair_f_eq_zero U V 1 h₁U h₁V) ≪≫
    (zQ U V 1).symm

private def openPairFirstIso {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h₁U : (complexHomology 1).map (zI (U := U ∩ V) (V := U) inter_subset_left) = 0)
    (h₁V : (complexHomology 1).map (zI (U := U ∩ V) (V := V) inter_subset_right) = 0)
    (h₀ : Mono ((complexHomology 0).map
      (zI (U := U ∩ V) (V := U) inter_subset_left))) :
    homology 1 U ⊞ homology 1 V ≅ homology 1 X :=
  zm U V 1 ≪≫
    firstHomologyIso (zs (qD U) (qD V))
      (openPair_f_eq_zero U V 1 h₁U h₁V) (openPair_f_mono U V h₀) ≪≫
    openPairAmbientIso U V hU hV hUV 1

private theorem complexHomology_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (n : ℕ) :
    (complexHomology n).map f = (complexHomology n).map g := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy f g from H) qF n

private def qU {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    homology n X ≅ homology n Y where
  hom := (complexHomology n).map (TopCat.ofHom e.toFun)
  inv := (complexHomology n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp, ← (complexHomology n).map_id (TopCat.of X)]
    exact complexHomology_homotopic e.left_inv n
  inv_hom_id := by
    rw [← Functor.map_comp, ← (complexHomology n).map_id (TopCat.of Y)]
    exact complexHomology_homotopic e.right_inv n

private theorem complexHomology_isZero_of_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) : IsZero (homology n X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact IsZero.of_iso
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} ℂ)
      n qF (TopCat.of (ULift.{u} Unit)) hn)
    (qU (e.trans Homeomorph.ulift.symm.toHomotopyEquiv) n)

private theorem simplicialHomologyZero_augmentation_natural {A B : SSet.{u}} (f : A ⟶ B) :
    HomologicalComplex.homologyMap (SSet.chainComplexMap f qF) 0 ≫
      B.homology₀ε qF = A.homology₀ε qF := by
  let K := A.chainComplex qF
  let Q := inv (K.iCycles 0) ≫ K.homologyπ 0
  haveI : Epi Q := inferInstanceAs (Epi (inv (K.iCycles 0) ≫ K.homologyπ 0))
  rw [← cancel_epi Q]
  apply SSet.chainComplex_hom_ext
  intro x
  let j := A.ιChainComplex (R := qF) x
  let l := K.liftCycles j 0 (by simp) (by simp)
  have hj : j ≫ inv (K.iCycles 0) = l := by
    apply (cancel_mono (K.iCycles 0)).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, HomologicalComplex.liftCycles_i]
  have hl (a : K.cycles 0 ⟶ qF) : j ≫ inv (K.iCycles 0) ≫ a = l ≫ a := by
    rw [← Category.assoc, hj]
  change j ≫ (Q ≫ HomologicalComplex.homologyMap (SSet.chainComplexMap f qF) 0 ≫
    B.homology₀ε qF) = j ≫ (Q ≫ A.homology₀ε qF)
  simp only [Q, Category.assoc, hl, HomologicalComplex.homologyπ_naturality_assoc]
  dsimp only [l, j, K]
  simp only [HomologicalComplex.liftCycles_comp_cyclesMap_assoc, SSet.ι_chainComplexMap_f,
    SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

private theorem zF {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (complexHomology 0).map f ≫ Y.singularHomology₀ε qF =
      X.singularHomology₀ε qF :=
  simplicialHomologyZero_augmentation_natural (TopCat.toSSet.map f)

private theorem complexHomologyZero_map_isIso {X Y : TopCat.{u}} (f : X ⟶ Y)
    [PathConnectedSpace X] [PathConnectedSpace Y] : IsIso ((complexHomology 0).map f) := by
  apply (isIso_comp_right_iff ((complexHomology 0).map f)
    (Y.singularHomology₀ε qF)).1
  rw [zF f]
  infer_instance

private def complexHomologyZeroFinsuppIso (X : TopCat.{u}) :
    homology 0 X ≅ ModuleCat.of ℂ (ZerothHomotopy X →₀ ULift.{u} ℂ) :=
  X.singularHomology₀Iso qF ≪≫
    (coproductIsCoproduct (fun _ : ZerothHomotopy X ↦ qF)).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℂ (ULift.{u} ℂ) (ZerothHomotopy X))

private theorem complexHomologyZero_finrank (X : TopCat.{u}) [Fintype (ZerothHomotopy X)] :
    Module.finrank ℂ (homology 0 X) = Fintype.card (ZerothHomotopy X) := by
  exact (complexHomologyZeroFinsuppIso X).toLinearEquiv.finrank_eq.trans (by
    change Module.finrank ℂ (ZerothHomotopy X →₀ ULift.{u} ℂ) = _
    rw [Module.finrank_finsupp, finrank_ulift, Module.finrank_self, mul_one])

private def openPairFirstAugmentationKernelEquiv {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [ContractibleSpace U] [ContractibleSpace V] :
    homology 1 X ≃ₗ[ℂ]
      LinearMap.ker ((TopCat.of (U ∩ V : Set X)).singularHomology₀ε qF).hom := by
  let S := qr U V
  let E := zs (qD U) (qD V)
  let e := zQ U V 0
  let m := zm U V 0
  let a := (TopCat.of (U ∩ V : Set X)).singularHomology₀ε qF
  let au := (TopCat.of U).singularHomology₀ε qF
  let av := (TopCat.of V).singularHomology₀ε qF
  let fu := zI (U := U ∩ V) (V := U) inter_subset_left
  let fv := zI (U := U ∩ V) (V := V) inter_subset_right
  let j := biprod.lift (inv au) (- inv av)
  have hu : (complexHomology 0).map fu = a ≫ inv au := by
    have h : (complexHomology 0).map fu ≫ au = a := zF fu
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hv : (complexHomology 0).map fv = a ≫ inv av := by
    have h : (complexHomology 0).map fv ≫ av = a := zF fv
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hj : e.hom ≫ HomologicalComplex.homologyMap S.f 0 = a ≫ j ≫ m.hom := by
    calc
      _ = biprod.lift ((complexHomology 0).map fu) (- (complexHomology 0).map fv) ≫ m.hom :=
        openPair_f_comparison U V 0
      _ = _ := by
        rw [hu, hv, ← Category.assoc]
        congr 1
        apply biprod.hom_ext
        · simp [j]
        · simp [j, Preadditive.comp_neg]
  have hzero : IsZero (S.X₂.homology 1) := IsZero.of_iso
    ((biprod_isZero_iff (homology 1 U) (homology 1 V)).2
      ⟨complexHomology_isZero_of_contractible U 1 (by omega),
        complexHomology_isZero_of_contractible V 1 (by omega)⟩)
    (zm U V 1).symm
  let δ := E.δ 1 0 rfl
  let l := δ ≫ e.inv
  have hd : Function.Injective δ.hom := (ModuleCat.mono_iff_injective δ).1
    (E.mono_δ 1 0 rfl hzero)
  have hl : Function.Injective l.hom := e.toLinearEquiv.symm.injective.comp hd
  have hker (x : homology 0 (U ∩ V : Set X)) :
      HomologicalComplex.homologyMap S.f 0 (e.hom x) = 0 ↔ a x = 0 := by
    have he := congrArg (fun k : homology 0 (U ∩ V : Set X) ⟶ S.X₂.homology 0 ↦ k x) hj
    change HomologicalComplex.homologyMap S.f 0 (e.hom x) = (j ≫ m.hom) (a x) at he
    have hinj := (ModuleCat.mono_iff_injective (j ≫ m.hom)).1 inferInstance
    rw [he]
    change (j ≫ m.hom).hom (a x) = 0 ↔ a x = 0
    exact ⟨fun h ↦ hinj (h.trans (LinearMap.map_zero _).symm),
      fun h ↦ by rw [h, LinearMap.map_zero]⟩
  have hr : LinearMap.range l.hom = LinearMap.ker a.hom := by
    ext x
    change (∃ y, l y = x) ↔ a x = 0
    have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (E.homology_exact₁ 1 0 rfl)
    change LinearMap.range δ.hom = LinearMap.ker (HomologicalComplex.homologyMap S.f 0).hom at he
    have h : HomologicalComplex.homologyMap S.f 0 (e.hom x) = 0 ↔
        ∃ y, δ y = e.hom x := (SetLike.ext_iff.mp he (e.hom x)).symm
    rw [← hker x, h]
    apply exists_congr
    intro y
    change e.toLinearEquiv.symm (δ y) = x ↔ δ y = e.toLinearEquiv x
    exact ⟨fun h ↦ (e.toLinearEquiv.apply_symm_apply (δ y)).symm.trans
        (congrArg e.toLinearEquiv h),
      fun h ↦ by rw [h, LinearEquiv.symm_apply_apply]⟩
  exact (openPairAmbientIso U V hU hV hUV 1).symm.toLinearEquiv.trans
    ((LinearEquiv.ofInjective l.hom hl).trans (LinearEquiv.ofEq _ _ hr))

private theorem openPair_trivialFirstAction {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h₁U : (complexHomology 1).map (zI (U := U ∩ V) (V := U) inter_subset_left) = 0)
    (h₁V : (complexHomology 1).map (zI (U := U ∩ V) (V := V) inter_subset_right) = 0)
    [PathConnectedSpace (U ∩ V : Set X)] [PathConnectedSpace U]
    (f : X ⟶ X)
    (hfU : (qS U ≫ f).hom.Homotopic (qS U).hom)
    (hfV : (qS V ≫ f).hom.Homotopic (qS V).hom) :
    (complexHomology 1).map f = 𝟙 (homology 1 X) := by
  have h₀ : Mono ((complexHomology 0).map
      (zI (U := U ∩ V) (V := U) inter_subset_left)) := by
    letI := complexHomologyZero_map_isIso
      (zI (U := U ∩ V) (V := U) inter_subset_left)
    infer_instance
  let j := biprod.desc ((complexHomology 1).map (qS U))
    ((complexHomology 1).map (qS V))
  have hj : IsIso j := by
    have h := openPairMiddleIso_comp_g U V hU hV hUV 1
    change _ = j at h
    rw [← h]
    change IsIso (openPairFirstIso U V hU hV hUV h₁U h₁V h₀).hom
    infer_instance
  rw [← cancel_epi j, Category.comp_id]
  apply biprod.hom_ext'
  · simp only [j, Category.assoc, biprod.inl_desc_assoc, biprod.inl_desc, ← Functor.map_comp]
    exact complexHomology_homotopic hfU 1
  · simp only [j, Category.assoc, biprod.inr_desc_assoc, biprod.inr_desc, ← Functor.map_comp]
    exact complexHomology_homotopic hfV 1

end SmallChains

private def planePoint (x y : ℝ) : Coordinates := ![x, y]

@[simp] private theorem planePoint_zero (x y : ℝ) : planePoint x y 0 = x := rfl

@[simp] private theorem planePoint_one (x y : ℝ) : planePoint x y 1 = y := rfl

private theorem planePoint_ext {z w : Coordinates} (h₀ : z 0 = w 0) (h₁ : z 1 = w 1) :
    z = w := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private def qC (c : ℝ) (z : Coordinates) : ℝ := (z 0 - c) ^ 2 + (z 1) ^ 2

private theorem qY (c : ℝ) {z : Coordinates} (hz : 0 < z 1) :
    0 < qC c z := by
  unfold qC
  positivity

private def qg (c r : ℝ) (z : Coordinates) : Coordinates :=
  planePoint (c + r * (z 0 - c) / qC c z) (r * z 1 / qC c z)

@[simp] private theorem planeCircleFlip_zero (c r : ℝ) (z : Coordinates) :
    qg c r z 0 = c + r * (z 0 - c) / qC c z := rfl

@[simp] private theorem planeCircleFlip_one (c r : ℝ) (z : Coordinates) :
    qg c r z 1 = r * z 1 / qC c z := rfl

private theorem planeCircleFlip_height (c : ℝ) {r : ℝ} (hr : 0 < r) {z : Coordinates}
    (hz : 0 < z 1) : 0 < qg c r z 1 :=
  div_pos (mul_pos hr hz) (qY c hz)

private theorem planeCircleSq_flip_same (c r : ℝ) {z : Coordinates} (hz : 0 < z 1) :
    qC c (qg c r z) = r ^ 2 / qC c z := by
  have hd : (z 0 - c) ^ 2 + (z 1) ^ 2 ≠ 0 := (qY c hz).ne'
  simp only [qC, planeCircleFlip_zero, planeCircleFlip_one, add_sub_cancel_left]
  field_simp

private theorem planeCircleFlip_apply_apply (c : ℝ) {r : ℝ} (hr : 0 < r) {z : Coordinates}
    (hz : 0 < z 1) : qg c r (qg c r z) = z := by
  apply planePoint_ext <;>
    simp only [planeCircleFlip_zero, planeCircleFlip_one, add_sub_cancel_left,
      planeCircleSq_flip_same c r hz] <;>
    field_simp [(qY c hz).ne', hr.ne'] <;> ring

private theorem planeCircleFlip_eq_self (c : ℝ) {r : ℝ} (hr : 0 < r) {z : Coordinates}
    (hz : qC c z = r) : qg c r z = z := by
  apply planePoint_ext <;>
    simp only [planeCircleFlip_zero, planeCircleFlip_one, hz] <;>
    field_simp [hr.ne'] <;> ring

private theorem planeCircleSq_flip_of_orthogonal {a b r s : ℝ}
    (ho : (a - b) ^ 2 = r + s) {z : Coordinates} (hz : 0 < z 1) :
    qC b (qg a r z) - s =
      r / qC a z * (qC b z - s) := by
  have hd : (z 0 - a) ^ 2 + (z 1) ^ 2 ≠ 0 := (qY a hz).ne'
  simp only [qC, planeCircleFlip_zero, planeCircleFlip_one]
  field_simp
  linear_combination
    (((z 0 - a) ^ 2 + (z 1) ^ 2) ^ 2 - r * ((z 0 - a) ^ 2 + (z 1) ^ 2)) * ho

private theorem planeCircleFlip_comm {a b r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ho : (a - b) ^ 2 = r + s) {z : Coordinates} (hz : 0 < z 1) :
    qg a r (qg b s z) = qg b s (qg a r z) := by
  have ha := qY a hz
  have hb := qY b hz
  have hab : qC b (qg a r z) =
      (s * qC a z + r * qC b z - r * s) / qC a z := by
    have h := planeCircleSq_flip_of_orthogonal ho hz
    apply (eq_div_iff ha.ne').mpr
    apply_fun (fun t : ℝ ↦ t * qC a z) at h
    field_simp at h
    linear_combination h
  have hba : qC a (qg b s z) =
      (s * qC a z + r * qC b z - r * s) / qC b z := by
    have ho' : (b - a) ^ 2 = s + r := by nlinarith
    have h := planeCircleSq_flip_of_orthogonal ho' hz
    apply (eq_div_iff hb.ne').mpr
    apply_fun (fun t : ℝ ↦ t * qC b z) at h
    field_simp at h
    linear_combination h
  have hd : 0 < s * qC a z + r * qC b z - r * s := by
    rw [← (eq_div_iff ha.ne').mp hab]
    exact mul_pos (qY b (planeCircleFlip_height a hr hz)) ha
  apply planePoint_ext <;>
    simp only [planeCircleFlip_zero, planeCircleFlip_one, hab, hba] <;>
    field_simp [ha.ne', hb.ne', hd.ne'] <;> ring

private theorem planeCircleFlip_contDiffAt (c r : ℝ) {z : Coordinates} (hz : 0 < z 1) :
    ContDiffAt ℝ ∞ (qg c r) z := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · simp only [planeCircleFlip_zero]
    apply contDiffAt_const.add
    apply ContDiffAt.div
    · fun_prop
    · unfold qC
      fun_prop
    · exact (qY c hz).ne'
  · simp only [planeCircleFlip_one]
    apply ContDiffAt.div
    · fun_prop
    · unfold qC
      fun_prop
    · exact (qY c hz).ne'

private theorem planeCircleSq_flip_sub_same (c r : ℝ) {z : Coordinates} (hz : 0 < z 1) :
    qC c (qg c r z) - r =
      -(r / qC c z) * (qC c z - r) := by
  rw [planeCircleSq_flip_same c r hz]
  field_simp [(qY c hz).ne']
  <;> ring

private def qu (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 3 / 2
  | 3 => 9 / 2
  | 4 => 6
  | _ => 3

private def qi (i : Fin 6) : ℝ :=
  match i.val with
  | 1 | 3 => 5 / 4
  | 5 => 8
  | _ => 1

private def hexSign (i : Fin 6) : ℝ := if i.val = 5 then -1 else 1

private def qK (i : Fin 6) (w : ℝ × ℝ) : ℝ :=
  hexSign i * (w.2 - 2 * qu i * w.1 + qu i ^ 2 - qi i)

private def qq : Set (ℝ × ℝ) := {w | ∀ i, 0 ≤ qK i w}

private def qJ (i : Fin 6) (z : Coordinates) : ℝ :=
  hexSign i * (qC (qu i) z - qi i)

private def hexagon : Set Coordinates := {z | 0 < z 1 ∧ ∀ i, 0 ≤ qJ i z}

private def hexMirror (z : Coordinates) : Coordinates := planePoint (6 - z 0) (z 1)

private theorem hexMirror_involutive : Function.Involutive hexMirror := by
  intro z
  apply planePoint_ext
  · simp [hexMirror]
  · simp [hexMirror]

private theorem hexSlack_mirror (i : Fin 6) (z : Coordinates) :
    qJ (4 - i) (hexMirror z) = qJ i z := by
  fin_cases i <;>
    norm_num [qJ, hexMirror, qC, hexSign, qu, qi,
      Fin.sub_def, Fin.val_ofNat] <;> ring

private theorem hexMirror_mem {z : Coordinates} (hz : z ∈ hexagon) : hexMirror z ∈ hexagon := by
  refine ⟨hz.1, fun i ↦ ?_⟩
  have hi : 4 - (4 - i) = i := by fin_cases i <;> decide
  rw [← hi, hexSlack_mirror]
  exact hz.2 (4 - i)

private theorem hexRadiusSq_pos (i : Fin 6) : 0 < qi i := by
  fin_cases i <;> norm_num [qi]

private theorem hexSign_ne_zero (i : Fin 6) : hexSign i ≠ 0 := by
  unfold hexSign
  split <;> norm_num

private theorem hexLinearSlack_continuous (i : Fin 6) : Continuous (qK i) := by
  unfold qK
  fun_prop

private theorem hexSlack_continuous (i : Fin 6) : Continuous (qJ i) := by
  unfold qJ qC
  fun_prop

private theorem hexagonLinear_ineq {w : ℝ × ℝ} (hw : w ∈ qq) :
    1 ≤ w.2 ∧ 3 * w.1 - 1 ≤ w.2 ∧ 6 * w.1 - 8 ≤ w.2 ∧
      9 * w.1 - 19 ≤ w.2 ∧ 12 * w.1 - 35 ≤ w.2 ∧ w.2 ≤ 6 * w.1 - 1 := by
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have h3 := hw 3
  have h4 := hw 4
  have h5 := hw 5
  norm_num [qK, hexSign, qu, qi, Fin.val_ofNat] at h0 h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem hexagonLinear_closed : IsClosed qq := by
  rw [show qq = ⋂ i : Fin 6, {w | 0 ≤ qK i w} by
    ext w
    simp [qq]]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (hexLinearSlack_continuous i)

private theorem hexagonLinear_convex : Convex ℝ qq := by
  intro p hp q hq a b ha hb hab i
  change 0 ≤ qK i (a • p + b • q)
  have hp' := mul_nonneg ha (hp i)
  have hq' := mul_nonneg hb (hq i)
  calc
    0 ≤ a * qK i p + b * qK i q := add_nonneg hp' hq'
    _ = qK i (a • p + b • q) := by
      change _ = hexSign i * ((a * p.2 + b * q.2) -
        2 * qu i * (a * p.1 + b * q.1) + qu i ^ 2 - qi i)
      unfold qK
      linear_combination (hexSign i * (qu i ^ 2 - qi i)) * hab

private theorem hexagonLinear_compact : IsCompact qq := by
  refine (isCompact_Icc (α := ℝ × ℝ) (a := (0, 0)) (b := (6, 36))).of_isClosed_subset
    hexagonLinear_closed fun w hw ↦ ?_
  obtain ⟨h0, _, _, _, h4, h5⟩ := hexagonLinear_ineq hw
  change (0 ≤ w.1 ∧ 0 ≤ w.2) ∧ (w.1 ≤ 6 ∧ w.2 ≤ 36)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem hexagonLinear_nonempty : qq.Nonempty := by
  refine ⟨(3, 14), ?_⟩
  intro i
  fin_cases i <;> norm_num [qK, hexSign, qu, qi]

private theorem hexagonLinear_height {w : ℝ × ℝ} (hw : w ∈ qq) :
    0 < w.2 - w.1 ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hexagonLinear_ineq hw
  have hx₀ : 0 ≤ w.1 := by linarith
  have hx₁ : w.1 ≤ 6 := by linarith
  by_cases hA : w.1 ≤ 3 / 4
  · nlinarith only [h0, mul_nonneg (show 0 ≤ 3 / 4 - w.1 by linarith)
      (show 0 ≤ 3 / 4 + w.1 by linarith)]
  by_cases hB : w.1 ≤ 9 / 4
  · nlinarith only [h1, mul_nonneg (show 0 ≤ w.1 - 3 / 4 by linarith)
      (show 0 ≤ 9 / 4 - w.1 by linarith)]
  by_cases hC : w.1 ≤ 15 / 4
  · nlinarith only [h2, mul_nonneg (show 0 ≤ w.1 - 9 / 4 by linarith)
      (show 0 ≤ 15 / 4 - w.1 by linarith)]
  by_cases hD : w.1 ≤ 21 / 4
  · nlinarith only [h3, mul_nonneg (show 0 ≤ w.1 - 15 / 4 by linarith)
      (show 0 ≤ 21 / 4 - w.1 by linarith)]
  · nlinarith only [h4, mul_nonneg (show 0 ≤ w.1 - 21 / 4 by linarith)
      (show 0 ≤ 27 / 4 - w.1 by linarith)]

private theorem zn (i : Fin 6) (z : Coordinates) :
    qK i (z 0, (z 0) ^ 2 + (z 1) ^ 2) = qJ i z := by
  unfold qK qJ qC
  ring

private def qH : hexagon ≃ₜ qq where
  toFun z := ⟨(z.1 0, (z.1 0) ^ 2 + (z.1 1) ^ 2), fun i ↦
    zn i z |>.symm ▸ z.2.2 i⟩
  invFun w := ⟨planePoint w.1.1 (Real.sqrt (w.1.2 - w.1.1 ^ 2)), by
    refine ⟨Real.sqrt_pos.2 (hexagonLinear_height w.2), fun i ↦ ?_⟩
    rw [← zn, planePoint_zero, planePoint_one,
      Real.sq_sqrt (hexagonLinear_height w.2).le]
    convert w.2 i using 2
    ext <;> simp⟩
  left_inv z := by
    apply Subtype.ext
    apply planePoint_ext
    · rfl
    · change Real.sqrt (((z : Coordinates) 0) ^ 2 + ((z : Coordinates) 1) ^ 2 -
        ((z : Coordinates) 0) ^ 2) = (z : Coordinates) 1
      rw [add_sub_cancel_left, Real.sqrt_sq z.2.1.le]
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp only [planePoint_zero, planePoint_one, Real.sq_sqrt (hexagonLinear_height w.2).le]
      ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h (i : Fin 2) : Continuous (fun z : hexagon ↦ (z : Coordinates) i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (h 0).prodMk (((h 0).pow 2).add ((h 1).pow 2))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun w : qq ↦ (w : ℝ × ℝ).1)
      exact continuous_fst.comp continuous_subtype_val
    · change Continuous (fun w : qq ↦ Real.sqrt ((w : ℝ × ℝ).2 - (w : ℝ × ℝ).1 ^ 2))
      exact ((continuous_snd.comp continuous_subtype_val).sub
        ((continuous_fst.comp continuous_subtype_val).pow 2)).sqrt

private theorem hexagon_active_orthogonal {z : hexagon} {i j : Fin 6} (hne : i ≠ j)
    (hi : qJ i z = 0) (hj : qJ j z = 0) :
    (qu i - qu j) ^ 2 = qi i + qi j := by
  let w := qH z
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hexagonLinear_ineq w.2
  rw [← zn] at hi hj
  change qK i w.1 = 0 at hi
  change qK j w.1 = 0 at hj
  fin_cases i <;> fin_cases j
  all_goals norm_num [Fin.ext_iff] at hne <;>
    norm_num [qu, qi] <;>
      norm_num [qK, hexSign, qu, qi] at hi hj <;>
      linarith

private def qT (i j : Fin 6) : Prop :=
  (qu i - qu j) ^ 2 = qi i + qi j

private theorem hexOrthogonal_symm {i j : Fin 6} (h : qT i j) :
    qT j i := by
  unfold qT at *
  nlinarith

private def hexFlip (i : Fin 6) : Coordinates → Coordinates :=
  qg (qu i) (qi i)

private theorem hexFlip_height (i : Fin 6) {z : Coordinates} (hz : 0 < z 1) :
    0 < hexFlip i z 1 :=
  planeCircleFlip_height _ (hexRadiusSq_pos _) hz

private theorem hexFlip_same (i : Fin 6) {z : Coordinates} (hz : 0 < z 1) :
    qJ i (hexFlip i z) =
      -(qi i / qC (qu i) z) * qJ i z := by
  unfold qJ hexFlip
  rw [planeCircleSq_flip_sub_same _ _ hz]
  ring

private theorem hexFlip_other {i j : Fin 6} (h : qT i j) {z : Coordinates}
    (hz : 0 < z 1) : qJ j (hexFlip i z) =
      (qi i / qC (qu i) z) * qJ j z := by
  unfold qJ hexFlip
  rw [planeCircleSq_flip_of_orthogonal h hz]
  ring

private theorem hexFlip_fixed (i : Fin 6) {z : Coordinates} (hz : qJ i z = 0) :
    hexFlip i z = z := by
  unfold qJ at hz
  exact planeCircleFlip_eq_self _ (hexRadiusSq_pos _)
    (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hexSign_ne_zero _)))

private theorem hexFlip_apply_apply (i : Fin 6) {z : Coordinates} (hz : 0 < z 1) :
    hexFlip i (hexFlip i z) = z :=
  planeCircleFlip_apply_apply _ (hexRadiusSq_pos _) hz

private theorem hexFlip_comm {i j : Fin 6} (h : qT i j) {z : Coordinates}
    (hz : 0 < z 1) : hexFlip i (hexFlip j z) = hexFlip j (hexFlip i z) :=
  planeCircleFlip_comm (hexRadiusSq_pos _) (hexRadiusSq_pos _) h hz

private theorem hexFlip_same_nonneg (i : Fin 6) {z : Coordinates} (hz : 0 < z 1) :
    0 ≤ qJ i (hexFlip i z) ↔ qJ i z ≤ 0 := by
  rw [hexFlip_same i hz, neg_mul, neg_nonneg]
  have hfactor := div_pos (hexRadiusSq_pos i) (qY (qu i) hz)
  constructor
  · intro h
    by_contra! hp
    exact (not_lt_of_ge h) (mul_pos hfactor hp)
  · exact mul_nonpos_of_nonneg_of_nonpos hfactor.le

private theorem hexFlip_other_nonneg {i j : Fin 6} (h : qT i j) {z : Coordinates}
    (hz : 0 < z 1) : 0 ≤ qJ j (hexFlip i z) ↔ 0 ≤ qJ j z := by
  rw [hexFlip_other h hz]
  exact mul_nonneg_iff_of_pos_left (div_pos (hexRadiusSq_pos i) (qY _ hz))

private def hexPlane : Set Coordinates := {z | 0 < z 1}

private theorem hexPlane_open : IsOpen hexPlane :=
  isOpen_lt continuous_const (continuous_apply 1)

private def zJ (i : Fin 6) : hexPlane ≃ₜ hexPlane where
  toFun z := ⟨hexFlip i z, hexFlip_height i z.2⟩
  invFun z := ⟨hexFlip i z, hexFlip_height i z.2⟩
  left_inv z := Subtype.ext (hexFlip_apply_apply i z.2)
  right_inv z := Subtype.ext (hexFlip_apply_apply i z.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro z
    exact ((planeCircleFlip_contDiffAt _ _ z.2).continuousAt).comp continuous_subtype_val.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro z
    exact ((planeCircleFlip_contDiffAt _ _ z.2).continuousAt).comp continuous_subtype_val.continuousAt

private def hexSide (i : Fin 6) : C(hexPlane, ℝ) :=
  ⟨fun z ↦ qJ i z, (hexSlack_continuous i).comp continuous_subtype_val⟩

private def hexFoldSide (i : Fin 6) : C(hexPlane, hexPlane) := by
  classical
  refine ⟨fun z ↦ if 0 ≤ hexSide i z then z else zJ i z,
    Continuous.if ?_ continuous_id (zJ i).continuous⟩
  intro z hz
  exact (Subtype.ext (hexFlip_fixed i
    (frontier_le_subset_eq continuous_const (hexSide i).continuous hz).symm)).symm

private theorem hexFoldSide_nonneg (i : Fin 6) (z : hexPlane) :
    0 ≤ hexSide i (hexFoldSide i z) := by
  change 0 ≤ hexSide i (if 0 ≤ hexSide i z then z else zJ i z)
  split_ifs with h
  · exact h
  · exact (hexFlip_same_nonneg i z.2).2 (le_of_not_ge h)

private theorem hexFoldSide_other_nonneg {i j : Fin 6} (h : qT i j) (z : hexPlane) :
    0 ≤ hexSide j (hexFoldSide i z) ↔ 0 ≤ hexSide j z := by
  change (0 ≤ hexSide j (if 0 ≤ hexSide i z then z else zJ i z)) ↔ _
  split_ifs
  · rfl
  · exact hexFlip_other_nonneg h z.2

private theorem hexFoldSide_reflection (i : Fin 6) (z : hexPlane) :
    hexFoldSide i (zJ i z) = hexFoldSide i z := by
  change (if 0 ≤ hexSide i (zJ i z) then zJ i z
      else zJ i (zJ i z)) =
        if 0 ≤ hexSide i z then z else zJ i z
  change (if 0 ≤ qJ i (hexFlip i z) then zJ i z
      else zJ i (zJ i z)) =
        if 0 ≤ qJ i z then z else zJ i z
  simp only [hexFlip_same_nonneg i z.2]
  by_cases h : qJ i z ≤ 0 <;> by_cases h' : 0 ≤ qJ i z
  · rw [if_pos h, if_pos h']
    exact Subtype.ext (hexFlip_fixed i (le_antisymm h h'))
  · rw [if_pos h, if_neg h']
  · rw [if_neg h, if_pos h']
    exact Subtype.ext (hexFlip_apply_apply i z.2)
  · exact False.elim (h (le_of_not_ge h'))

private theorem hexFoldSide_comm_reflection {i j : Fin 6} (h : qT i j) (z : hexPlane) :
    hexFoldSide i (zJ j z) = zJ j (hexFoldSide i z) := by
  change (if 0 ≤ qJ i (hexFlip j z) then zJ j z
      else zJ i (zJ j z)) =
        zJ j (if 0 ≤ qJ i z then z else zJ i z)
  simp only [hexFlip_other_nonneg (hexOrthogonal_symm h) z.2]
  split_ifs
  · rfl
  · exact Subtype.ext (hexFlip_comm h z.2)

private def hexFoldFaces (i j : Fin 6) : C(hexPlane, hexPlane) :=
  (hexFoldSide i).comp (hexFoldSide j)

private theorem hexFoldFaces_reflection_left {i j : Fin 6} (h : qT i j) (z : hexPlane) :
    hexFoldFaces i j (zJ i z) = hexFoldFaces i j z := by
  change hexFoldSide i (hexFoldSide j (zJ i z)) = hexFoldSide i (hexFoldSide j z)
  rw [hexFoldSide_comm_reflection (hexOrthogonal_symm h), hexFoldSide_reflection]

private theorem hexFoldFaces_reflection_right (i j : Fin 6) (z : hexPlane) :
    hexFoldFaces i j (zJ j z) = hexFoldFaces i j z := by
  change hexFoldSide i (hexFoldSide j (zJ j z)) = hexFoldSide i (hexFoldSide j z)
  rw [hexFoldSide_reflection]

private def hexChartZone (i j : Fin 6) : Set hexPlane :=
  { z | ∀ k, k ≠ i → k ≠ j → 0 < hexSide k (hexFoldFaces i j z) }

private theorem hexChartZone_open (i j : Fin 6) : IsOpen (hexChartZone i j) := by
  rw [show hexChartZone i j = ⋂ k : { k : Fin 6 // k ≠ i ∧ k ≠ j },
      { z | 0 < hexSide k.1 (hexFoldFaces i j z) } by
    ext z
    simp only [hexChartZone, mem_setOf_eq, mem_iInter, Subtype.forall, and_imp]]
  exact isOpen_iInter_of_finite (fun k ↦ isOpen_lt continuous_const
    ((hexSide k).continuous.comp (hexFoldFaces i j).continuous))

private def zN (z v w : Coordinates) : ℝ :=
  (v 0 * w 0 + v 1 * w 1) / (z 1)^2

private theorem planeCircleFlip_derivative (c r : ℝ) {z : Coordinates} (hz : 0 < z 1)
    (v : Coordinates) :
    let D := fderiv ℝ (qg c r) z v
    let t := r / qC c z
    let p := 2 * ((z 0 - c) * v 0 + z 1 * v 1) / qC c z
    D 0 = t * (v 0 - p * (z 0 - c)) ∧ D 1 = t * (v 1 - p * z 1) := by
  let px : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let py : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hx := (px.hasFDerivAt (x := z)).sub_const c
  have hy := py.hasFDerivAt (x := z)
  have hd := (hx.pow 2).add (hy.pow 2)
  have hD := qY c hz
  have hd' : ((px z - c) ^ 2 + (py z) ^ 2) ≠ 0 := hD.ne'
  have hi := (hasDerivAt_inv hd').comp_hasFDerivAt z hd
  have h₀ := ((hx.const_mul r).mul hi).const_add c
  have h₁ := (hy.const_mul r).mul hi
  have hdiff := (planeCircleFlip_contDiffAt c r hz).differentiableAt (by simp)
  have e₀ : (fun w ↦ qg c r w 0) =
      (fun w ↦ c + r * (px w - c) * ((px w - c)^2 + (py w)^2)⁻¹) := by
    ext w
    simp [planeCircleFlip_zero, div_eq_mul_inv, qC, px, py]
  have e₁ : (fun w ↦ qg c r w 1) =
      (fun w ↦ r * py w * ((px w - c)^2 + (py w)^2)⁻¹) := by
    ext w
    simp [planeCircleFlip_one, div_eq_mul_inv, qC, px, py]
  dsimp only
  constructor
  · change ((ContinuousLinearMap.proj 0).comp (fderiv ℝ (qg c r) z)) v = _
    have h := congrArg (fun L : Coordinates →L[ℝ] ℝ ↦ L v) h₀.fderiv
    change (fderiv ℝ (fun w ↦ c + r * (px w - c) *
      ((px w - c)^2 + (py w)^2)⁻¹) z) v = _ at h
    rw [← fderiv_apply hdiff, e₀, h]
    simp [px, py, qC, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    field_simp [hd']
    <;> ring
  · change ((ContinuousLinearMap.proj 1).comp (fderiv ℝ (qg c r) z)) v = _
    have h := congrArg (fun L : Coordinates →L[ℝ] ℝ ↦ L v) h₁.fderiv
    change (fderiv ℝ (fun w ↦ r * py w *
      ((px w - c)^2 + (py w)^2)⁻¹) z) v = _ at h
    rw [← fderiv_apply hdiff, e₁, h]
    simp [px, py, qC, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    field_simp [hd']
    <;> ring

private theorem planeCircleFlip_preserves_inner (c : ℝ) {r : ℝ} (hr : 0 < r)
    {z : Coordinates} (hz : 0 < z 1) (v w : Coordinates) :
    let D := fderiv ℝ (qg c r) z
    zN (qg c r z) (D v) (D w) = zN z v w := by
  obtain ⟨hv₀, hv₁⟩ := planeCircleFlip_derivative c r hz v
  obtain ⟨hw₀, hw₁⟩ := planeCircleFlip_derivative c r hz w
  have hD : (z 0 - c) ^ 2 + (z 1) ^ 2 ≠ 0 := (qY c hz).ne'
  simp only [zN, planeCircleFlip_one, hv₀, hv₁, hw₀, hw₁, qC]
  field_simp [hD, hz.ne', hr.ne']
  <;> ring

private def doubleHalfSpaceHomeo {Y : Type u} [TopologicalSpace Y] (s : C(Y, ℝ))
    (r : Y ≃ₜ Y) (hr : Function.Involutive r)
    (hs : ∀ p, 0 ≤ s (r p) ↔ s p ≤ 0)
    (hfix : ∀ p, s p = 0 → r p = p)
    (d : C({ p : Y // 0 ≤ s p }, ℝ))
    (hd : ∀ p, 0 ≤ d p) (hzero : ∀ p, d p = 0 ↔ s p.val = 0) :
    Doubled d ≃ₜ Y := by
  let side : Y → Y := fun p ↦ if 0 ≤ s p then p else r p
  have hside (p : Y) : 0 ≤ s (side p) := by
    dsimp [side]
    split_ifs with h
    · exact h
    · exact (hs p).2 (le_of_not_ge h)
  let fold : C(Y, { p : Y // 0 ≤ s p }) :=
    ⟨fun p ↦ ⟨side p, hside p⟩, by
      refine (Continuous.if ?_ continuous_id r.continuous).subtype_mk hside
      intro p hp
      exact (hfix p ((frontier_le_subset_eq continuous_const s.continuous hp).symm)).symm⟩
  have fold_pos {p : Y} (hp : 0 ≤ s p) : (fold p).val = p := if_pos hp
  have fold_neg {p : Y} (hp : ¬0 ≤ s p) : (fold p).val = r p := if_neg hp
  let height : Y → ℝ := fun p ↦ if 0 ≤ s p then d (fold p) else -d (fold p)
  have height_cont : Continuous height := by
    refine Continuous.if ?_ (d.continuous.comp fold.continuous)
      (d.continuous.comp fold.continuous).neg
    intro p hp
    have hz := (frontier_le_subset_eq continuous_const s.continuous hp).symm
    have hd₀ : d (fold p) = 0 := (hzero _).2 (by rw [fold_pos (ge_of_eq hz), hz])
    rw [hd₀, neg_zero]
  let forward : Doubled d → Y := fun z ↦ if 0 ≤ z.val.2 then z.val.1.val else r z.val.1.val
  have forward_cont : Continuous forward := by
    have hfst : Continuous (fun z : Doubled d ↦ z.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hsnd : Continuous (fun z : Doubled d ↦ z.val.2) :=
      continuous_snd.comp continuous_subtype_val
    refine Continuous.if ?_ hfst (r.continuous.comp hfst)
    intro z hz
    have ht := (frontier_le_subset_eq continuous_const hsnd hz).symm
    have hd₀ : d z.val.1 = 0 := by
      rcases z.property with h | h <;> linarith
    exact (hfix _ ((hzero _).1 hd₀)).symm
  let backward : Y → Doubled d := fun p ↦
    ⟨(fold p, height p), by
      dsimp [height]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl⟩
  refine ⟨⟨forward, backward, ?_, ?_⟩, forward_cont,
    (fold.continuous.prodMk height_cont).subtype_mk _⟩
  · intro z
    by_cases hz : 0 ≤ z.val.2
    · have hf : forward z = z.val.1.val := if_pos hz
      have hs₀ := z.val.1.property
      have hf₀ : fold z.val.1.val = z.val.1 := Subtype.ext (fold_pos hs₀)
      have ht : z.val.2 = d z.val.1 := by
        rcases z.property with h | h
        · exact h
        · have := hd z.val.1
          linarith
      apply Subtype.ext
      rw [hf]
      exact Prod.ext hf₀ (by change height z.val.1.val = _; simp [height, hs₀, hf₀, ht])
    · have hf : forward z = r z.val.1.val := if_neg hz
      have ht : z.val.2 = -d z.val.1 := by
        rcases z.property with h | h
        · exact False.elim (hz (h.symm ▸ hd z.val.1))
        · exact h
      have hs₀ : ¬ 0 ≤ s (r z.val.1.val) := by
        rw [hs]
        intro h
        have hd₀ := (hzero _).2 (le_antisymm h z.val.1.property)
        exact hz (by rw [ht, hd₀, neg_zero])
      have hf₀ : fold (r z.val.1.val) = z.val.1 :=
        Subtype.ext ((fold_neg hs₀).trans (hr _))
      apply Subtype.ext
      rw [hf]
      exact Prod.ext hf₀ (by change height (r z.val.1.val) = _; simp [height, hs₀, hf₀, ht])
  · intro p
    by_cases hp : 0 ≤ s p
    · have ht : 0 ≤ height p := by simpa [height, hp] using hd (fold p)
      change (if 0 ≤ height p then (fold p).val else r (fold p).val) = p
      rw [if_pos ht, fold_pos hp]
    · have hd₀ : d (fold p) ≠ 0 := by
        rw [Ne, hzero, fold_neg hp]
        intro h
        have hp₀ := (hs (r p)).2 h.le
        exact hp ((hr p) ▸ hp₀)
      have ht : ¬0 ≤ height p := by
        simp [height, hp, not_le, lt_of_le_of_ne (hd _) (Ne.symm hd₀)]
      change (if 0 ≤ height p then (fold p).val else r (fold p).val) = p
      rw [if_neg ht, fold_neg hp, hr]

private def homeoContinuous {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

private def doubleTransport {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (d : C(X, ℝ)) :
    Doubled d ≃ₜ Doubled (d.comp (homeoContinuous e.symm)) where
  toFun z := ⟨(e z.val.1, z.val.2), by
    change z.val.2 = d (e.symm (e z.val.1)) ∨ z.val.2 = -d (e.symm (e z.val.1))
    simpa only [e.symm_apply_apply] using z.property⟩
  invFun z := ⟨(e.symm z.val.1, z.val.2), z.property⟩
  left_inv z := Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
  right_inv z := Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (e.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (e.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

private def restrictHeight {X : Type u} [TopologicalSpace X] (d : C(X, ℝ))
    (A : Set X) : C(A, ℝ) := d.comp ⟨Subtype.val, continuous_subtype_val⟩

private def doubleRestrict {X : Type u} [TopologicalSpace X] (d : C(X, ℝ)) (A : Set X) :
    ({ z : Doubled d // z.val.1 ∈ A }) ≃ₜ Doubled (restrictHeight d A) where
  toFun z := ⟨(⟨z.val.val.1, z.property⟩, z.val.val.2), z.val.property⟩
  invFun z := ⟨⟨(z.val.1.val, z.val.2), z.property⟩, z.val.1.property⟩
  left_inv z := rfl
  right_inv z := rfl
  continuous_toFun := by
    have hc : Continuous (fun z : { z : Doubled d // z.val.1 ∈ A } ↦ z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp hc).subtype_mk _).prodMk (continuous_snd.comp hc)
  continuous_invFun := by
    have hc : Continuous (fun z : Doubled (restrictHeight d A) ↦ z.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact hc.prodMk (continuous_snd.comp continuous_subtype_val)

private def hexRed (z : Coordinates) : ℝ :=
  min (qJ 0 z) (min (qJ 2 z) (qJ 4 z))

private def hexGreen (z : Coordinates) : ℝ :=
  min (qJ 1 z) (min (qJ 3 z) (qJ 5 z))

private theorem hexRed_continuous : Continuous hexRed :=
  (hexSlack_continuous 0).min ((hexSlack_continuous 2).min (hexSlack_continuous 4))

private theorem hexGreen_continuous : Continuous hexGreen :=
  (hexSlack_continuous 1).min ((hexSlack_continuous 3).min (hexSlack_continuous 5))

private def qp (i : Fin 6) : Prop := i = 0 ∨ i = 2 ∨ i = 4

private def qW (i : Fin 6) : Prop := i = 1 ∨ i = 3 ∨ i = 5

private theorem hexIndex_cases (i : Fin 6) : qp i ∨ qW i := by
  unfold qp qW
  fin_cases i <;> decide

private theorem hexRed_ne_green {i j : Fin 6} (hi : qp i) (hj : qW j) :
    i ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all [qp, qW, Fin.ext_iff]

private theorem hexOrthogonal_red_red {i j : Fin 6} (hi : qp i) (hj : qp j) :
    ¬ qT i j := by
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    norm_num [qT, qu, qi, Fin.val_ofNat]

private theorem hexOrthogonal_green_green {i j : Fin 6}
    (hi : qW i) (hj : qW j) : ¬ qT i j := by
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    norm_num [qT, qu, qi, Fin.val_ofNat]

private theorem hexOrthogonal_neighbour_red {i : Fin 6} (hi : qp i) :
    ∃ j, qW j ∧ qT i j := by
  rcases hi with rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, by norm_num [qT, qu, qi]⟩
  · exact ⟨1, Or.inl rfl, by norm_num [qT, qu, qi]⟩
  · exact ⟨3, Or.inr (Or.inl rfl), by norm_num [qT, qu, qi]⟩

private theorem hexOrthogonal_neighbour_green {j : Fin 6} (hj : qW j) :
    ∃ i, qp i ∧ qT i j := by
  rcases hj with rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, by norm_num [qT, qu, qi]⟩
  · exact ⟨2, Or.inr (Or.inl rfl), by norm_num [qT, qu, qi]⟩
  · exact ⟨0, Or.inl rfl, by norm_num [qT, qu, qi]⟩

private theorem hexChooseChart (z : hexagon) :
    ∃ i j, qp i ∧ qW j ∧ qT i j ∧
      ∀ k, k ≠ i → k ≠ j → 0 < qJ k z := by
  classical
  have red_unique {i k : Fin 6} (hi : qp i) (hk : qp k)
      (hne : k ≠ i) (hz : qJ i z = 0) : 0 < qJ k z :=
    lt_of_le_of_ne (z.property.2 k) fun h ↦
      hexOrthogonal_red_red hk hi (hexagon_active_orthogonal hne h.symm hz)
  have green_unique {j k : Fin 6} (hj : qW j) (hk : qW k)
      (hne : k ≠ j) (hz : qJ j z = 0) : 0 < qJ k z :=
    lt_of_le_of_ne (z.property.2 k) fun h ↦
      hexOrthogonal_green_green hk hj (hexagon_active_orthogonal hne h.symm hz)
  by_cases hR : ∃ i, qp i ∧ qJ i z = 0
  · obtain ⟨i, hi, hi₀⟩ := hR
    by_cases hG : ∃ j, qW j ∧ qJ j z = 0
    · obtain ⟨j, hj, hj₀⟩ := hG
      refine ⟨i, j, hi, hj, hexagon_active_orthogonal (hexRed_ne_green hi hj) hi₀ hj₀,
        fun k hki hkj ↦ ?_⟩
      rcases hexIndex_cases k with hk | hk
      · exact red_unique hi hk hki hi₀
      · exact green_unique hj hk hkj hj₀
    · obtain ⟨j, hj, hij⟩ := hexOrthogonal_neighbour_red hi
      refine ⟨i, j, hi, hj, hij, fun k hki _ ↦ ?_⟩
      rcases hexIndex_cases k with hk | hk
      · exact red_unique hi hk hki hi₀
      · exact lt_of_le_of_ne (z.property.2 k) fun h ↦ hG ⟨k, hk, h.symm⟩
  · by_cases hG : ∃ j, qW j ∧ qJ j z = 0
    · obtain ⟨j, hj, hj₀⟩ := hG
      obtain ⟨i, hi, hij⟩ := hexOrthogonal_neighbour_green hj
      refine ⟨i, j, hi, hj, hij, fun k _ hkj ↦ ?_⟩
      rcases hexIndex_cases k with hk | hk
      · exact lt_of_le_of_ne (z.property.2 k) fun h ↦ hR ⟨k, hk, h.symm⟩
      · exact green_unique hj hk hkj hj₀
    · refine ⟨0, 1, Or.inl rfl, Or.inl rfl,
        by norm_num [qT, qu, qi], fun k _ _ ↦ ?_⟩
      rcases hexIndex_cases k with hk | hk
      · exact lt_of_le_of_ne (z.property.2 k) fun h ↦ hR ⟨k, hk, h.symm⟩
      · exact lt_of_le_of_ne (z.property.2 k) fun h ↦ hG ⟨k, hk, h.symm⟩

private theorem hexFoldFaces_of_nonneg {i j : Fin 6} (z : hexPlane)
    (hi : 0 ≤ hexSide i z) (hj : 0 ≤ hexSide j z) : hexFoldFaces i j z = z := by
  have hfold (k : Fin 6) (hk : 0 ≤ hexSide k z) : hexFoldSide k z = z := if_pos hk
  change hexFoldSide i (hexFoldSide j z) = z
  rw [hfold j hj, hfold i hi]

private abbrev HexZone (i j : Fin 6) := hexChartZone i j

private def hexZoneSide (i j k : Fin 6) : C(HexZone i j, ℝ) :=
  (hexSide k).comp ⟨Subtype.val, continuous_subtype_val⟩

private abbrev HexZoneGreen (i j : Fin 6) :=
  { z : HexZone i j // 0 ≤ hexZoneSide i j j z }

private def hexZoneGreenSide (i j : Fin 6) : C(HexZoneGreen i j, ℝ) :=
  (hexZoneSide i j i).comp ⟨Subtype.val, continuous_subtype_val⟩

private abbrev HexZoneBoth (i j : Fin 6) :=
  { z : HexZoneGreen i j // 0 ≤ hexZoneGreenSide i j z }

private def hexPatch (i j : Fin 6) : Set hexagon :=
  { z | ∀ k, k ≠ i → k ≠ j → 0 < qJ k z }

private theorem hexPatch_open (i j : Fin 6) : IsOpen (hexPatch i j) := by
  rw [show hexPatch i j = ⋂ k : { k : Fin 6 // k ≠ i ∧ k ≠ j },
      { z : hexagon | 0 < qJ k.1 z } by
    ext z
    simp only [hexPatch, mem_ofPred_eq, mem_iInter, Subtype.forall, and_imp]]
  exact isOpen_iInter_of_finite (fun k ↦ isOpen_lt continuous_const
    ((hexSlack_continuous k).comp continuous_subtype_val))

private def hexPatchHomeo (i j : Fin 6) : hexPatch i j ≃ₜ HexZoneBoth i j where
  toFun z := by
    let p : hexPlane := ⟨z.val.val, z.val.property.1⟩
    have hi : 0 ≤ hexSide i p := z.val.property.2 i
    have hj : 0 ≤ hexSide j p := z.val.property.2 j
    have hp : p ∈ hexChartZone i j := by
      intro k hki hkj
      rw [hexFoldFaces_of_nonneg p hi hj]
      exact z.property k hki hkj
    exact ⟨⟨⟨p, hp⟩, hj⟩, hi⟩
  invFun z := by
    let p : hexPlane := z.val.val.val
    have hi : 0 ≤ hexSide i p := z.property
    have hj : 0 ≤ hexSide j p := z.val.property
    have hp : p ∈ hexChartZone i j := z.val.val.property
    have hother (k : Fin 6) (hki : k ≠ i) (hkj : k ≠ j) : 0 < qJ k p := by
      have h := hp k hki hkj
      rw [hexFoldFaces_of_nonneg p hi hj] at h
      exact h
    have hall (k : Fin 6) : 0 ≤ qJ k p := by
      by_cases hki : k = i
      · subst k
        exact hi
      by_cases hkj : k = j
      · subst k
        exact hj
      exact (hother k hki hkj).le
    exact ⟨⟨p.val, p.property, hall⟩, hother⟩
  left_inv z := rfl
  right_inv z := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))

private def hexZoneReflectionRed {i j : Fin 6} (h : qT i j) :
    HexZone i j ≃ₜ HexZone i j :=
  (zJ i).subtype fun z ↦ by
    change (∀ k, k ≠ i → k ≠ j → 0 < hexSide k (hexFoldFaces i j z)) ↔
      (∀ k, k ≠ i → k ≠ j → 0 < hexSide k (hexFoldFaces i j (zJ i z)))
    rw [hexFoldFaces_reflection_left h]

private def hexZoneReflectionGreen (i j : Fin 6) : HexZone i j ≃ₜ HexZone i j :=
  (zJ j).subtype fun z ↦ by
    change (∀ k, k ≠ i → k ≠ j → 0 < hexSide k (hexFoldFaces i j z)) ↔
      (∀ k, k ≠ i → k ≠ j → 0 < hexSide k (hexFoldFaces i j (zJ j z)))
    rw [hexFoldFaces_reflection_right]

private def hexZoneGreenReflection {i j : Fin 6} (h : qT i j) :
    HexZoneGreen i j ≃ₜ HexZoneGreen i j :=
  (hexZoneReflectionRed h).subtype fun z ↦ (hexFlip_other_nonneg h z.val.property).symm

private def qA : C(hexagon, ℝ) :=
  ⟨fun z ↦ hexRed z, hexRed_continuous.comp continuous_subtype_val⟩

private abbrev zH := Doubled qA

private def qB : C(zH, ℝ) :=
  ⟨fun z ↦ hexGreen z.val.1, hexGreen_continuous.comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))⟩

private abbrev HexSurface := Doubled qB

private def hexPantsPatch (i j : Fin 6) : Set zH :=
  { z | z.val.1 ∈ hexPatch i j }

private def qc (i j : Fin 6) : Set HexSurface :=
  { z | z.val.1 ∈ hexPantsPatch i j }

private theorem hexSurfacePatch_open (i j : Fin 6) : IsOpen (qc i j) :=
  ((hexPatch_open i j).preimage (continuous_fst.comp continuous_subtype_val)).preimage
    (continuous_fst.comp continuous_subtype_val)

private theorem zR (z : hexagon) : 0 ≤ qA z :=
  le_min (z.property.2 0) (le_min (z.property.2 2) (z.property.2 4))

private theorem za (z : zH) : 0 ≤ qB z :=
  le_min (z.val.1.property.2 1) (le_min (z.val.1.property.2 3) (z.val.1.property.2 5))

private theorem min_eq_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · rw [min_def]
    split
    · exact Or.inl
    · exact Or.inr
  · rintro (rfl | rfl)
    · exact min_eq_left hb
    · exact min_eq_right ha

private theorem zk {z : hexagon} :
    qA z = 0 ↔ ∃ k, qp k ∧ qJ k z = 0 := by
  change min (qJ 0 z) (min (qJ 2 z) (qJ 4 z)) = 0 ↔ _
  rw [min_eq_zero_of_nonneg (z.property.2 0) (le_min (z.property.2 2) (z.property.2 4)),
    min_eq_zero_of_nonneg (z.property.2 2) (z.property.2 4)]
  simp only [qp, or_and_right, exists_or, exists_eq_left]

private theorem hexGreen_eq_zero {z : zH} :
    qB z = 0 ↔ ∃ k, qW k ∧ qJ k z.val.1 = 0 := by
  change min (qJ 1 z.val.1) (min (qJ 3 z.val.1) (qJ 5 z.val.1)) = 0 ↔ _
  rw [min_eq_zero_of_nonneg (z.val.1.property.2 1)
    (le_min (z.val.1.property.2 3) (z.val.1.property.2 5)),
    min_eq_zero_of_nonneg (z.val.1.property.2 3) (z.val.1.property.2 5)]
  simp only [qW, or_and_right, exists_or, exists_eq_left]

private theorem hexRed_eq_zero_on_patch {i j : Fin 6} (hi : qp i)
    (hj : qW j) (z : hexPatch i j) : qA z.val = 0 ↔ qJ i z.val = 0 := by
  rw [zk]
  constructor
  · rintro ⟨k, hk, hz⟩
    have hki : k = i := by
      by_contra h
      exact (z.property k h (hexRed_ne_green hk hj)).ne' hz
    simpa only [hki] using hz
  · intro hz
    exact ⟨i, hi, hz⟩

private theorem hexGreen_eq_zero_on_patch {i j : Fin 6} (hi : qp i)
    (hj : qW j) (z : hexPantsPatch i j) :
    qB z.val = 0 ↔ qJ j z.val.val.1 = 0 := by
  rw [hexGreen_eq_zero]
  constructor
  · rintro ⟨k, hk, hz⟩
    have hkj : k = j := by
      by_contra h
      exact (z.property k (Ne.symm (hexRed_ne_green hi hk)) h).ne' hz
    simpa only [hkj] using hz
  · intro hz
    exact ⟨j, hj, hz⟩

private def hexPantsPatchHomeo {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) : hexPantsPatch i j ≃ₜ HexZoneGreen i j := by
  let e := hexPatchHomeo i j
  let d := restrictHeight qA (hexPatch i j)
  refine (doubleRestrict qA (hexPatch i j)).trans ((doubleTransport e d).trans
    (doubleHalfSpaceHomeo (hexZoneGreenSide i j) (hexZoneGreenReflection h) ?_ ?_ ?_
      (d.comp (homeoContinuous e.symm)) ?_ ?_))
  · intro z
    exact Subtype.ext (Subtype.ext (Subtype.ext (hexFlip_apply_apply i z.val.val.property)))
  · intro z
    exact hexFlip_same_nonneg i z.val.val.property
  · intro z hz
    exact Subtype.ext (Subtype.ext (Subtype.ext (hexFlip_fixed i hz)))
  · intro z
    exact zR (e.symm z).val
  · intro z
    exact hexRed_eq_zero_on_patch hi hj (e.symm z)

private theorem hexPantsPatchHomeo_value {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : hexPantsPatch i j) :
    (hexPantsPatchHomeo hi hj h z).val.val.val =
      if 0 ≤ z.val.val.2 then z.val.val.1.val else hexFlip i z.val.val.1 := by
  unfold hexPantsPatchHomeo doubleHalfSpaceHomeo
  change (if 0 ≤ z.val.val.2 then _ else _ : HexZoneGreen i j).val.val.val = _
  split_ifs <;> rfl

private theorem hexGreenHeight_pantsHomeo {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : hexPantsPatch i j) :
    qB z.val = 0 ↔ hexZoneSide i j j (hexPantsPatchHomeo hi hj h z).val = 0 := by
  rw [hexGreen_eq_zero_on_patch hi hj z]
  change (qJ j z.val.val.1 = 0) ↔
    qJ j (hexPantsPatchHomeo hi hj h z).val.val.val = 0
  rw [hexPantsPatchHomeo_value]
  split_ifs
  · rfl
  · have hy := z.val.val.1.property.1
    rw [hexFlip_other h hy, mul_eq_zero,
      or_iff_right (div_pos (hexRadiusSq_pos _) (qY _ hy)).ne']

private def hexSurfacePatchHomeo {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) : qc i j ≃ₜ HexZone i j := by
  let e := hexPantsPatchHomeo hi hj h
  let d := restrictHeight qB (hexPantsPatch i j)
  refine (doubleRestrict qB (hexPantsPatch i j)).trans ((doubleTransport e d).trans
    (doubleHalfSpaceHomeo (hexZoneSide i j j) (hexZoneReflectionGreen i j) ?_ ?_ ?_
      (d.comp (homeoContinuous e.symm)) ?_ ?_))
  · intro z
    exact Subtype.ext (Subtype.ext (hexFlip_apply_apply j z.val.property))
  · intro z
    exact hexFlip_same_nonneg j z.val.property
  · intro z hz
    exact Subtype.ext (Subtype.ext (hexFlip_fixed j hz))
  · intro z
    exact za (e.symm z).val
  · intro z
    have hz := hexGreenHeight_pantsHomeo hi hj h (e.symm z)
    change (qB (e.symm z).val = 0) ↔ _
    change (qB (e.symm z).val = 0) ↔ hexZoneSide i j j (e (e.symm z)).val = 0 at hz
    rwa [e.apply_symm_apply] at hz

private theorem hexSurfacePatchHomeo_value {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : qc i j) :
    let p := z.val.val.1.val.1.val
    let q := if 0 ≤ z.val.val.1.val.2 then p else hexFlip i p
    (hexSurfacePatchHomeo hi hj h z).val.val =
      if 0 ≤ z.val.val.2 then q else hexFlip j q := by
  have hz : z.val.val.1 ∈ hexPantsPatch i j := z.property
  let w : hexPantsPatch i j := ⟨z.val.val.1, hz⟩
  let p := (hexPantsPatchHomeo hi hj h w).val
  have hh := hexPantsPatchHomeo_value hi hj h w
  dsimp only
  change (if 0 ≤ z.val.val.2 then p else hexZoneReflectionGreen i j p).val.val = _
  by_cases hg : 0 ≤ z.val.val.2
  · rw [if_pos hg, if_pos hg]
    exact hh
  · rw [if_neg hg, if_neg hg]
    exact congrArg (hexFlip j) hh

private def hexChartIncl {i j : Fin 6} (z : qc i j) :
    OpenPartialHomeomorph (qc i j) HexSurface :=
  (⟨qc i j, hexSurfacePatch_open i j⟩ : TopologicalSpace.Opens HexSurface).openPartialHomeomorphSubtypeCoe ⟨z⟩

private def hexChartToPlane {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : qc i j) :
    OpenPartialHomeomorph (qc i j) Coordinates := by
  letI : Nonempty (qc i j) := ⟨z⟩
  let f : qc i j → Coordinates := fun w ↦ (hexSurfacePatchHomeo hi hj h w).val.val
  have hf : Topology.IsOpenEmbedding f :=
    hexPlane_open.isOpenEmbedding_subtypeVal.comp ((hexChartZone_open i j).isOpenEmbedding_subtypeVal.comp
      (hexSurfacePatchHomeo hi hj h).isOpenEmbedding)
  exact hf.toOpenPartialHomeomorph f

private def zX {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : qc i j) : OpenPartialHomeomorph HexSurface Coordinates :=
  (hexChartIncl z).symm.trans (hexChartToPlane hi hj h z)

private theorem hexChartOn_source {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : qc i j) :
    (zX hi hj h z).source = qc i j := by
  rw [zX, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  simp [hexChartIncl, hexChartToPlane]

private theorem hexChartOn_value {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : qc i j) {w : HexSurface}
    (hw : w ∈ qc i j) :
    (zX hi hj h z) w = (hexSurfacePatchHomeo hi hj h ⟨w, hw⟩).val.val := by
  have hw' : w ∈ (hexChartIncl z).target := by simpa [hexChartIncl] using hw
  have hpre : (hexChartIncl z).symm w = ⟨w, hw⟩ := by
    apply Subtype.ext
    have he : (hexChartIncl z : qc i j → HexSurface) = Subtype.val := rfl
    rw [← he]
    exact (hexChartIncl z).right_inv hw'
  change (hexChartToPlane hi hj h z) ((hexChartIncl z).symm w) = _
  rw [hpre]
  rfl

private theorem hexChartOn_target_height {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : qc i j) {q : Coordinates}
    (hq : q ∈ (zX hi hj h z).target) : 0 < q 1 := by
  obtain ⟨w, hw, rfl⟩ := (zX hi hj h z).surjOn hq
  rw [hexChartOn_source] at hw
  rw [hexChartOn_value hi hj h z hw]
  exact (hexSurfacePatchHomeo hi hj h ⟨w, hw⟩).val.property

private def hexChartAt (z : HexSurface) : OpenPartialHomeomorph HexSurface Coordinates := by
  classical
  let h := hexChooseChart z.val.1.val.1
  let i := h.choose
  let j := h.choose_spec.choose
  have hj := h.choose_spec.choose_spec
  exact zX hj.1 hj.2.1 hj.2.2.1 (⟨z, hj.2.2.2⟩ : qc i j)

private theorem hexChartAt_has (z : HexSurface) :
    ∃ (i j : Fin 6) (hi : qp i) (hj : qW j) (h : qT i j)
      (w : qc i j), z ∈ qc i j ∧ hexChartAt z = zX hi hj h w := by
  unfold hexChartAt
  exact ⟨_, _, _, _, _, _, (hexChooseChart z.val.1.val.1).choose_spec.choose_spec.2.2.2, rfl⟩

private def hexChartedSpace : ChartedSpace Coordinates HexSurface where
  atlas := range hexChartAt
  chartAt := hexChartAt
  mem_chart_source z := by
    obtain ⟨i, j, hi, hj, h, w, hz, he⟩ := hexChartAt_has z
    rwa [he, hexChartOn_source]
  chart_mem_atlas z := mem_range_self z

private def zE (i : Fin 6) (t : ℝ) (z : Coordinates) : Coordinates :=
  if 0 ≤ t then z else hexFlip i z

private theorem hexChoice_height (i : Fin 6) (t : ℝ) {z : Coordinates} (hz : 0 < z 1) :
    0 < zE i t z 1 := by
  unfold zE
  split_ifs
  · exact hz
  · exact hexFlip_height i hz

private theorem hexChoice_involutive (i : Fin 6) (t : ℝ) {z : Coordinates} (hz : 0 < z 1) :
    zE i t (zE i t z) = z := by
  by_cases ht : 0 ≤ t
  · simp [zE, ht]
  · simp [zE, ht, hexFlip_apply_apply i hz]

private theorem hexChoice_comm {i j : Fin 6} (h : qT i j) (s t : ℝ)
    {z : Coordinates} (hz : 0 < z 1) :
    zE i s (zE j t z) = zE j t (zE i s z) := by
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t <;>
    simp [zE, hs, ht, hexFlip_comm h hz]

private def hexChartWord (i j i' j' : Fin 6) (r g : ℝ) : Coordinates → Coordinates :=
  if i = i' then
    if j = j' then id else zE j' g ∘ zE j g
  else if j = j' then
    zE i' r ∘ zE i r
  else
    zE j' g ∘ zE i' r ∘ zE i r ∘ zE j g

private theorem hexChartWord_apply {i j i' j' : Fin 6} (h : qT i j)
    (h' : qT i' j') (r g : ℝ) {z : Coordinates} (hz : 0 < z 1) :
    hexChartWord i j i' j' r g (zE j g (zE i r z)) =
      zE j' g (zE i' r z) := by
  by_cases hi : i = i'
  · subst i'
    by_cases hj : j = j'
    · subst j'
      simp [hexChartWord]
    · simp only [hexChartWord, if_pos rfl, if_true, if_neg hj, Function.comp_apply]
      rw [hexChoice_involutive j g (hexChoice_height i r hz)]
  · by_cases hj : j = j'
    · subst j'
      simp only [hexChartWord, if_neg hi, if_pos rfl, if_true, Function.comp_apply]
      rw [hexChoice_comm h r g (hexChoice_height i r hz), hexChoice_involutive i r hz,
        hexChoice_comm h' r g hz]
    · simp only [hexChartWord, if_neg hi, if_neg hj, Function.comp_apply]
      rw [hexChoice_involutive j g (hexChoice_height i r hz), hexChoice_involutive i r hz]

private def IsHalfPlaneIsometry (F : Coordinates → Coordinates) : Prop :=
  ∀ z, 0 < z 1 → ContDiffAt ℝ ∞ F z ∧ 0 < F z 1 ∧
    ∀ v w, zN (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) =
      zN z v w

private theorem halfPlaneIsometry_id : IsHalfPlaneIsometry id := by
  intro z hz
  refine ⟨contDiffAt_id, hz, fun v w ↦ ?_⟩
  simp

private theorem halfPlaneIsometry_comp {F G : Coordinates → Coordinates}
    (hF : IsHalfPlaneIsometry F) (hG : IsHalfPlaneIsometry G) : IsHalfPlaneIsometry (F ∘ G) := by
  intro z hz
  obtain ⟨hdG, hzG, hiG⟩ := hG z hz
  obtain ⟨hdF, hzF, hiF⟩ := hF (G z) hzG
  refine ⟨hdF.comp z hdG, hzF, fun v w ↦ ?_⟩
  rw [fderiv_comp z (hdF.differentiableAt (by simp)) (hdG.differentiableAt (by simp))]
  exact (hiF _ _).trans (hiG _ _)

private theorem hexChoice_isometry (i : Fin 6) (t : ℝ) :
    IsHalfPlaneIsometry (zE i t) := by
  by_cases ht : 0 ≤ t
  · rw [show zE i t = id from funext fun _ ↦ if_pos ht]
    exact halfPlaneIsometry_id
  · rw [show zE i t = hexFlip i from funext fun _ ↦ if_neg ht]
    intro z hz
    exact ⟨planeCircleFlip_contDiffAt _ _ hz, hexFlip_height i hz,
      planeCircleFlip_preserves_inner _ (hexRadiusSq_pos i) hz⟩

private theorem hexChartWord_isometry (i j i' j' : Fin 6) (r g : ℝ) :
    IsHalfPlaneIsometry (hexChartWord i j i' j' r g) := by
  unfold hexChartWord
  split_ifs
  · exact halfPlaneIsometry_id
  · exact halfPlaneIsometry_comp (hexChoice_isometry j' g) (hexChoice_isometry j g)
  · exact halfPlaneIsometry_comp (hexChoice_isometry i' r) (hexChoice_isometry i r)
  · exact halfPlaneIsometry_comp (hexChoice_isometry j' g)
      (halfPlaneIsometry_comp (hexChoice_isometry i' r)
        (halfPlaneIsometry_comp (hexChoice_isometry i r) (hexChoice_isometry j g)))

private theorem hexChoice_congr (i : Fin 6) {s t : ℝ} (h : 0 ≤ s ↔ 0 ≤ t) (z : Coordinates) :
    zE i s z = zE i t z := by
  simp only [zE, h]

private theorem hexChartWord_congr (i j i' j' : Fin 6) {r g r' g' : ℝ}
    (hr : i ≠ i' → (0 ≤ r ↔ 0 ≤ r')) (hg : j ≠ j' → (0 ≤ g ↔ 0 ≤ g')) :
    hexChartWord i j i' j' r g = hexChartWord i j i' j' r' g' := by
  unfold hexChartWord
  split_ifs with hi hj hj
  · rfl
  · funext z
    simp only [Function.comp_apply, hexChoice_congr _ (hg hj)]
  · funext z
    simp only [Function.comp_apply, hexChoice_congr _ (hr hi)]
  · funext z
    simp only [Function.comp_apply, hexChoice_congr _ (hg hj), hexChoice_congr _ (hr hi)]

private def hexRedCoordinate (z : HexSurface) : ℝ := z.val.1.val.2

private def hexGreenCoordinate (z : HexSurface) : ℝ := z.val.2

private theorem hexRedCoordinate_continuous : Continuous hexRedCoordinate :=
  continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

private theorem hexGreenCoordinate_continuous : Continuous hexGreenCoordinate :=
  continuous_snd.comp continuous_subtype_val

private theorem eventually_sign_eq {X : Type u} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {p : X} (hp : f p ≠ 0) :
    ∀ᶠ q in 𝓝 p, 0 ≤ f q ↔ 0 ≤ f p := by
  rcases lt_or_gt_of_ne hp with hp' | hp'
  · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hp'] with q hq
    have hp₀ : ¬ 0 ≤ f p := hp'.not_ge
    have hq₀ : ¬ 0 ≤ f q := hq.not_ge
    simp only [hp₀, hq₀]
  · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hp'] with q hq
    exact iff_of_true hq.le hp'.le

private theorem hexChartOn_word {i j : Fin 6} (hi : qp i) (hj : qW j)
    (h : qT i j) (z : qc i j) {w : HexSurface}
    (hw : w ∈ qc i j) :
    (zX hi hj h z) w =
      zE j (hexGreenCoordinate w)
        (zE i (hexRedCoordinate w) w.val.1.val.1.val) := by
  rw [hexChartOn_value hi hj h z hw]
  exact hexSurfacePatchHomeo_value hi hj h ⟨w, hw⟩

private theorem hexChartOn_eventual_word {i j i' j' : Fin 6}
    (hi : qp i) (hj : qW j) (h : qT i j)
    (hi' : qp i') (hj' : qW j') (h' : qT i' j')
    (z : qc i j) (z' : qc i' j') {p : HexSurface}
    (hp : p ∈ qc i j) (hp' : p ∈ qc i' j') :
    ∀ᶠ q in 𝓝 p, (zX hi' hj' h' z') q =
      hexChartWord i j i' j' (hexRedCoordinate p) (hexGreenCoordinate p)
        ((zX hi hj h z) q) := by
  have hR : i ≠ i' → ∀ᶠ q in 𝓝 p, 0 ≤ hexRedCoordinate q ↔ 0 ≤ hexRedCoordinate p := by
    intro hne
    have hh : qA p.val.1.val.1 ≠ 0 := by
      rw [Ne, hexRed_eq_zero_on_patch hi hj ⟨p.val.1.val.1, hp⟩]
      exact (hp' i hne (hexRed_ne_green hi hj')).ne'
    apply eventually_sign_eq hexRedCoordinate_continuous
    change p.val.1.val.2 ≠ 0
    rcases p.val.1.property with ht | ht
    · exact ht ▸ hh
    · exact ht ▸ neg_ne_zero.mpr hh
  have hG : j ≠ j' → ∀ᶠ q in 𝓝 p, 0 ≤ hexGreenCoordinate q ↔ 0 ≤ hexGreenCoordinate p := by
    intro hne
    have hh : qB p.val.1 ≠ 0 := by
      rw [Ne, hexGreen_eq_zero_on_patch hi hj ⟨p.val.1, hp⟩]
      exact (hp' j (Ne.symm (hexRed_ne_green hi' hj)) hne).ne'
    apply eventually_sign_eq hexGreenCoordinate_continuous
    change p.val.2 ≠ 0
    rcases p.property with ht | ht
    · exact ht ▸ hh
    · exact ht ▸ neg_ne_zero.mpr hh
  classical
  have hR' : ∀ᶠ q in 𝓝 p, i ≠ i' → (0 ≤ hexRedCoordinate q ↔ 0 ≤ hexRedCoordinate p) := by
    by_cases he : i = i'
    · exact Filter.Eventually.of_forall fun q hn ↦ False.elim (hn he)
    · filter_upwards [hR he] with q hq _
      exact hq
  have hG' : ∀ᶠ q in 𝓝 p, j ≠ j' → (0 ≤ hexGreenCoordinate q ↔ 0 ≤ hexGreenCoordinate p) := by
    by_cases he : j = j'
    · exact Filter.Eventually.of_forall fun q hn ↦ False.elim (hn he)
    · filter_upwards [hG he] with q hq _
      exact hq
  filter_upwards [(hexSurfacePatch_open i j).mem_nhds hp,
    (hexSurfacePatch_open i' j').mem_nhds hp', hR', hG'] with q hq hq' hqr hqg
  rw [hexChartOn_word hi hj h z hq, hexChartOn_word hi' hj' h' z' hq',
    ← hexChartWord_congr i j i' j' hqr hqg]
  symm
  exact hexChartWord_apply h h' _ _ q.val.1.val.1.property.1

private theorem hexChartOn_transition {i j i' j' : Fin 6}
    (hi : qp i) (hj : qW j) (h : qT i j)
    (hi' : qp i') (hj' : qW j') (h' : qT i' j')
    (z : qc i j) (z' : qc i' j') {q : Coordinates}
    (hq : q ∈ ((zX hi hj h z).symm.trans (zX hi' hj' h' z')).source) :
    ∃ F, IsHalfPlaneIsometry F ∧
      (zX hi hj h z).symm.trans (zX hi' hj' h' z') =ᶠ[𝓝 q] F := by
  let e := zX hi hj h z
  let e' := zX hi' hj' h' z'
  let p := e.symm q
  change q ∈ (e.symm.trans e').source at hq
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq
  have hp : p ∈ qc i j := by
    have hm := e.map_target hq.1
    rwa [hexChartOn_source hi hj h z] at hm
  have hp' : p ∈ qc i' j' := by
    have hm : p ∈ e'.source := hq.2
    rwa [hexChartOn_source hi' hj' h' z'] at hm
  let F := hexChartWord i j i' j' (hexRedCoordinate p) (hexGreenCoordinate p)
  refine ⟨F, hexChartWord_isometry i j i' j' (hexRedCoordinate p) (hexGreenCoordinate p), ?_⟩
  have ev := hexChartOn_eventual_word hi hj h hi' hj' h' z z' hp hp'
  change ∀ᶠ w in 𝓝 p, e' w = F (e w) at ev
  have ev' := (e.continuousAt_symm hq.1).eventually ev
  filter_upwards [ev', e.open_target.mem_nhds hq.1] with w hw hw'
  change e' (e.symm w) = F w
  rw [hw, e.right_inv hw']

private theorem hexIsManifold : @IsManifold ℝ _ Coordinates _ _ Coordinates _ surfaceModel
    ∞ HexSurface _ hexChartedSpace := by
  letI := hexChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨z, rfl⟩ : e ∈ range hexChartAt := he
  obtain ⟨z', rfl⟩ : e' ∈ range hexChartAt := he'
  obtain ⟨i,j,hi,hj,h,w,_,hw⟩ := hexChartAt_has z
  obtain ⟨i',j',hi',hj',h',w',_,hw'⟩ := hexChartAt_has z'
  rw [hw, hw']
  intro q hq
  have hsrc : q ∈ ((zX hi hj h w).symm.trans (zX hi' hj' h' w')).source := hq.1
  obtain ⟨F, hF, hc⟩ := hexChartOn_transition hi hj h hi' hj' h' w w' hsrc
  have htarget : q ∈ (zX hi hj h w).target := hsrc.1
  have hd := (hF q (hexChartOn_target_height hi hj h w htarget)).1
  exact (hd.congr_of_eventuallyEq hc).contDiffWithinAt


section HexMetric

open Bundle Bornology Metric

local instance : ChartedSpace Coordinates HexSurface := hexChartedSpace
local instance : IsManifold surfaceModel ∞ HexSurface := hexIsManifold

private theorem hexChartAt_height (p w : HexSurface)
    (hw : w ∈ (chartAt Coordinates p).source) : 0 < chartAt Coordinates p w 1 := by
  obtain ⟨i,j,hi,hj,h,z,_,hz⟩ := hexChartAt_has p
  change w ∈ (hexChartAt p).source at hw
  change 0 < hexChartAt p w 1
  rw [hz] at hw ⊢
  exact hexChartOn_target_height hi hj h z ((zX hi hj h z).map_source hw)

private theorem hexChartAt_transition (p w : HexSurface)
    (hw : w ∈ (chartAt Coordinates p).source) :
    let e := chartAt Coordinates p
    let e' := chartAt Coordinates w
    ∃ F, IsHalfPlaneIsometry F ∧ (e.symm.trans e' : Coordinates → Coordinates) =ᶠ[𝓝 (e w)] F := by
  have hx : (chartAt Coordinates p) w ∈
      ((chartAt Coordinates p).symm.trans (chartAt Coordinates w)).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(chartAt Coordinates p).map_source hw, by
      change (chartAt Coordinates p).symm (chartAt Coordinates p w) ∈ (chartAt Coordinates w).source
      rw [(chartAt Coordinates p).left_inv hw]
      exact mem_chart_source Coordinates w⟩
  obtain ⟨i,j,hi,hj,h,z,_,hz⟩ := hexChartAt_has p
  obtain ⟨i',j',hi',hj',h',z',_,hz'⟩ := hexChartAt_has w
  dsimp only
  change ∃ F, IsHalfPlaneIsometry F ∧
    (hexChartAt p).symm.trans (hexChartAt w) =ᶠ[𝓝 (hexChartAt p w)] F
  change hexChartAt p w ∈ ((hexChartAt p).symm.trans (hexChartAt w)).source at hx
  rw [hz, hz'] at hx ⊢
  exact hexChartOn_transition hi hj h hi' hj' h' z z' hx

private theorem hexChartAt_inner_eq (p w : HexSurface) (hw : w ∈ (chartAt Coordinates p).source)
    (v v' : Coordinates) :
    let e := chartAt Coordinates p
    let e' := chartAt Coordinates w
    let D := mfderiv surfaceModel surfaceModel e.symm (e w)
    zN (e' w) (D v) (D v') = zN (e w) v v' := by
  let e := chartAt Coordinates p
  let e' := chartAt Coordinates w
  have hq : e w ∈ e.target := e.map_source hw
  obtain ⟨F, hF, heq⟩ := hexChartAt_transition p w hw
  have hv : F (e w) = e' w := by
    rw [← heq.eq_of_nhds]
    change e' (e.symm (e w)) = e' w
    rw [e.left_inv hw]
  have hderiv := heq.fderiv_eq (𝕜 := ℝ)
  have hcomp : mfderiv surfaceModel surfaceModel (e' ∘ e.symm) (e w) =
      mfderiv surfaceModel surfaceModel e.symm (e w) := by
    have h₁ : MDifferentiableAt surfaceModel surfaceModel e.symm (e w) := by
      have hq' : e w ∈ (extChartAt surfaceModel p).target := by
        rw [extChartAt_target]
        exact ⟨hq, mem_range_self _⟩
      have h₀ := mdifferentiableWithinAt_extChartAt_symm (I := surfaceModel) (x := p) hq'
      apply h₀.mdifferentiableAt
      simp
    have h₂ : MDifferentiableAt surfaceModel surfaceModel e' (e.symm (e w)) := by
      rw [e.left_inv hw]
      exact mdifferentiableAt_extChartAt (I := surfaceModel) (mem_chart_source Coordinates w)
    rw [mfderiv_comp (e w) h₂ h₁, e.left_inv hw]
    have h₃ : mfderiv surfaceModel surfaceModel e' w = ContinuousLinearMap.id ℝ Coordinates :=
      mfderiv_extChartAt_self (I := surfaceModel) (x := w)
    rw [h₃]
    ext v
    rfl
  rw [mfderiv_eq_fderiv] at hcomp
  change fderiv ℝ (e' ∘ e.symm) (e w) = fderiv ℝ F (e w) at hderiv
  obtain ⟨_, _, hi⟩ := hF (e w) (hexChartAt_height p w hw)
  rw [hv, ← hderiv, hcomp] at hi
  exact hi v v'

private def zx (z : Coordinates) : Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ :=
  let p₀ : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  ((z 1)^2)⁻¹ • (p₀.smulRight p₀ + p₁.smulRight p₁)

set_option synthInstance.maxHeartbeats 200000 in
private theorem halfPlaneBilinear_apply (z v w : Coordinates) :
    zx z v w = zN z v w := by
  simp [zx, zN, ContinuousLinearMap.smulRight_apply, div_eq_mul_inv]
  ring

set_option synthInstance.maxHeartbeats 200000 in
private theorem halfPlaneBilinear_smooth {z : Coordinates} (hz : 0 < z 1) :
    ContDiffAt ℝ ∞ zx z := by
  have hd : ContDiffAt ℝ ∞ (fun w : Coordinates ↦ ((w 1)^2)⁻¹) z := by
    apply ContDiffAt.inv
    · fun_prop
    · exact pow_ne_zero _ hz.ne'
  let p₀ : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (p₀.smulRight p₀ + p₁.smulRight p₁)
  exact (L.contDiff (F := Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)).contDiffAt.comp z hd

private def hexInner (p : HexSurface) :
    TangentSpace surfaceModel p →L[ℝ] TangentSpace surfaceModel p →L[ℝ] ℝ :=
  zx (chartAt Coordinates p p)

set_option synthInstance.maxHeartbeats 200000 in
private theorem hexInner_smooth :
    ContMDiff surfaceModel (surfaceModel.prod 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) p (hexInner p)) := by
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := chartAt Coordinates p
  have hp : p ∈ e.source := mem_chart_source Coordinates p
  have hloc : ContMDiffAt surfaceModel 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) ∞
      (fun w ↦ zx (e w)) p :=
    (halfPlaneBilinear_smooth (hexChartAt_height p p hp)).contMDiffAt.comp p
      (contMDiffAt_extChartAt (I := surfaceModel) (n := ∞))
  apply hloc.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with w hw
  ext v v'
  have hb : w ∈ (trivializationAt Coordinates (TangentSpace surfaceModel : HexSurface → Type) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  simp only [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hb,
    TangentBundle.symmL_trivializationAt hw, show range surfaceModel = univ by simp,
    mfderivWithin_univ]
  let D := mfderiv surfaceModel surfaceModel e.symm (e w)
  change zx (chartAt Coordinates w w) (D v) (D v') =
    zx (e w) v v'
  calc
    _ = zN (chartAt Coordinates w w) (D v) (D v') :=
      halfPlaneBilinear_apply _ _ _
    _ = zN (e w) v v' := hexChartAt_inner_eq p w hw v v'
    _ = _ := (halfPlaneBilinear_apply _ _ _).symm

set_option synthInstance.maxHeartbeats 200000 in
private def hexMetric : SurfaceMetric HexSurface where
  inner := hexInner
  symm p v w := by
    change zx (chartAt Coordinates p p) v w =
      zx (chartAt Coordinates p p) w v
    rw [halfPlaneBilinear_apply (chartAt Coordinates p p) v w,
      halfPlaneBilinear_apply (chartAt Coordinates p p) w v]
    unfold zN
    ring
  pos p v hv := by
    change 0 < zx (chartAt Coordinates p p) v v
    rw [halfPlaneBilinear_apply (chartAt Coordinates p p) v v]
    unfold zN
    apply div_pos _ (sq_pos_of_pos (hexChartAt_height p p (mem_chart_source _ _)))
    have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      contrapose! hv
      exact planePoint_ext hv.1 hv.2
    rcases hn with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)
  isVonNBounded p := by
    change IsVonNBounded ℝ {v : Coordinates | hexInner p v v < 1}
    apply NormedSpace.isVonNBounded_of_isBounded
    have ht := hexChartAt_height p p (mem_chart_source Coordinates p)
    refine isBounded_iff_forall_norm_le.2 ⟨chartAt Coordinates p p 1, fun v hv ↦ ?_⟩
    have h : (v 0)^2 + (v 1)^2 < (chartAt Coordinates p p 1)^2 := by
      change zx (chartAt Coordinates p p) v v < 1 at hv
      simp only [halfPlaneBilinear_apply, zN, ← pow_two] at hv
      simpa only [one_mul] using (div_lt_iff₀ (sq_pos_of_pos ht)).mp hv
    apply (pi_norm_le_iff_of_nonneg ht.le).2
    intro i
    rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ ht.le
    fin_cases i
    · change (v 0)^2 ≤ _
      nlinarith [sq_nonneg (v 1)]
    · change (v 1)^2 ≤ _
      nlinarith [sq_nonneg (v 0)]
  contMDiff := hexInner_smooth

set_option synthInstance.maxHeartbeats 200000 in
private theorem hexMetric_coordinates (p : HexSurface) :
    coordinateMetric hexMetric p =ᶠ[𝓝 (chartAt Coordinates p p)] zA := by
  let e := chartAt Coordinates p
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source Coordinates p))]
    with z hz
  let w := e.symm z
  have hw : w ∈ e.source := e.map_target hz
  have hzw : e w = z := e.right_inv hz
  ext i j
  let D := mfderiv surfaceModel surfaceModel e.symm z
  change zx (chartAt Coordinates w w) (D (Pi.single i 1))
    (D (Pi.single j 1)) = zA z i j
  refine (halfPlaneBilinear_apply _ (D (Pi.single i 1)) (D (Pi.single j 1))).trans ?_
  have h := hexChartAt_inner_eq p w hw (Pi.single i 1) (Pi.single j 1)
  change zN (chartAt Coordinates w w)
    (mfderiv surfaceModel surfaceModel e.symm (e w) (Pi.single i 1))
    (mfderiv surfaceModel surfaceModel e.symm (e w) (Pi.single j 1)) =
      zN (e w) (Pi.single i 1) (Pi.single j 1) at h
  rw [hzw] at h
  rw [h]
  fin_cases i <;> fin_cases j <;>
    norm_num [zN, zA, Pi.single_apply,
      Matrix.smul_apply, Matrix.one_apply, one_div]

private theorem hexMetric_curvature (p : HexSurface) : gaussianCurvature hexMetric p = -1 :=
  curvature_of_half_plane_charts hexMetric p
    (hexChartAt_height p p (mem_chart_source Coordinates p)).ne' (hexMetric_coordinates p)

end HexMetric

private instance hexagonCompact : CompactSpace hexagon := by
  letI := isCompact_iff_compactSpace.mp hexagonLinear_compact
  exact qH.symm.compactSpace

private instance hexagonConnected : ConnectedSpace hexagon := by
  letI := isConnected_iff_connectedSpace.mp
    (hexagonLinear_convex.isConnected hexagonLinear_nonempty)
  exact qH.symm.surjective.connectedSpace qH.symm.continuous

private theorem hexagon_has_red_and_green_zero :
    ∃ z : hexagon, qA z = 0 ∧ qB (qm qA z) = 0 := by
  let w : qq := ⟨(1 / 3, 1), by
    intro i
    fin_cases i <;> norm_num [qK, qu, qi, hexSign]⟩
  let z := qH.symm w
  have hface (i : Fin 6) : qJ i z = qK i w.val := by
    rw [← zn]
    change qK i (qH (qH.symm w)).val = _
    rw [qH.apply_symm_apply]
  refine ⟨z, zk.mpr ⟨0, Or.inl rfl, ?_⟩,
    hexGreen_eq_zero.mpr ⟨5, Or.inr (Or.inr rfl), ?_⟩⟩
  · rw [hface]
    norm_num [w, qK, qu, qi, hexSign]
  · change qJ 5 z = 0
    rw [hface]
    norm_num [w, qK, qu, qi, hexSign]

private instance hexPantsConnected : ConnectedSpace zH := by
  obtain ⟨z, hz, _⟩ := hexagon_has_red_and_green_zero
  exact double_connected qA ⟨z, hz⟩

private instance hexSurfaceConnected : ConnectedSpace HexSurface := by
  obtain ⟨z, _, hz⟩ := hexagon_has_red_and_green_zero
  exact double_connected qB ⟨qm qA z, hz⟩

private def hexNext (i : Fin 6) : Fin 6 := i + 1

private def hexPrev (i : Fin 6) : Fin 6 := i + 5

private def zd (i : Fin 6) : ℝ × ℝ :=
  match i.val with
  | 0 => (2 / 3, 1)
  | 1 => (7 / 3, 6)
  | 2 => (11 / 3, 14)
  | 3 => (16 / 3, 29)
  | 4 => (17 / 3, 33)
  | _ => (1 / 3, 1)

private theorem hexVertex_mem (i : Fin 6) : zd i ∈ qq := by
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [zd, qK, hexSign, qu, qi]

private theorem hexVertex_right (i : Fin 6) : qK i (zd i) = 0 := by
  fin_cases i <;> norm_num [zd, qK, hexSign, qu, qi]

private theorem hexVertex_left (i : Fin 6) :
    qK i (zd (hexPrev i)) = 0 := by
  fin_cases i <;>
    norm_num [hexPrev, zd, qK, hexSign, qu, qi,
      Fin.val_add]

private theorem hexVertex_next (i : Fin 6) :
    qK (hexNext i) (zd i) = 0 := by
  fin_cases i <;>
    norm_num [hexNext, zd, qK, hexSign, qu, qi,
      Fin.val_add]

private theorem hexVertex_next_pos (i : Fin 6) :
    0 < qK (hexNext i) (zd (hexPrev i)) := by
  fin_cases i <;>
    norm_num [hexNext, hexPrev, zd, qK, hexSign, qu, qi,
      Fin.val_add]

private theorem hexVertex_prev_pos (i : Fin 6) :
    0 < qK (hexPrev i) (zd i) := by
  fin_cases i <;>
    norm_num [hexPrev, zd, qK, hexSign, qu, qi, Fin.val_add]

private theorem hexLinearSlack_far {i j : Fin 6} (h₀ : i ≠ j)
    (h₁ : hexPrev i ≠ j) (h₂ : hexNext i ≠ j) (w : qq) :
    1 ≤ qK i w.val + qK j w.val := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := hexagonLinear_ineq w.property
  fin_cases i <;> fin_cases j <;>
    first
    | exact (h₀ (by decide)).elim
    | exact (h₁ (by decide)).elim
    | exact (h₂ (by decide)).elim
    | norm_num [qK, hexSign, qu, qi] <;> linarith

private def qI : ℝ := 1 / 4

private def hexLinearBand (i : Fin 6) : Set qq :=
  {w | qK i w.val < qI}

private theorem hexLinearBand_open (i : Fin 6) : IsOpen (hexLinearBand i) :=
  isOpen_lt ((hexLinearSlack_continuous i).comp continuous_subtype_val) continuous_const

private theorem hexLinearBand_far {i j : Fin 6} (h₀ : i ≠ j)
    (h₁ : hexPrev i ≠ j) (h₂ : hexNext i ≠ j)
    {w : qq} (h : w ∈ hexLinearBand i) :
    qI < qK j w.val := by
  have hh := hexLinearSlack_far h₀ h₁ h₂ w
  change qK i w.val < qI at h
  norm_num [qI] at h ⊢
  linarith

private theorem hexLinearSlack_lineMap (i : Fin 6) (p q : ℝ × ℝ) (t : ℝ) :
    qK i (AffineMap.lineMap p q t) =
      (1 - t) * qK i p + t * qK i q := by
  simp [qK, AffineMap.lineMap_apply_module, Prod.smul_mk,
    Prod.add_def, smul_eq_mul]
  ring

private def hexWeightLeft (i : Fin 6) (w : ℝ × ℝ) : ℝ :=
  qK (hexNext i) w * qK (hexPrev i) (zd i)

private def hexWeightRight (i : Fin 6) (w : ℝ × ℝ) : ℝ :=
  qK (hexPrev i) w * qK (hexNext i) (zd (hexPrev i))

private theorem hexWeights_pos (i : Fin 6) (w : qq) :
    0 < hexWeightLeft i w.val + hexWeightRight i w.val := by
  have hne : ∀ i : Fin 6, hexPrev i ≠ hexNext i ∧
      hexPrev (hexPrev i) ≠ hexNext i ∧ hexNext (hexPrev i) ≠ hexNext i := by decide
  have h := hexLinearSlack_far (hne i).1 (hne i).2.1 (hne i).2.2 w
  change 0 < _ * _ + _ * _
  rcases (show 0 < qK (hexPrev i) w.val ∨
      0 < qK (hexNext i) w.val by
    by_contra! hn
    linarith [hn.1, hn.2]) with hp | hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (w.property _) (hexVertex_prev_pos i).le)
      (mul_pos hp (hexVertex_next_pos i))
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (hexVertex_prev_pos i))
      (mul_nonneg (w.property _) (hexVertex_next_pos i).le)

private def hexSegmentParameter (i : Fin 6) (w : qq) : ℝ :=
  hexWeightRight i w.val / (hexWeightLeft i w.val + hexWeightRight i w.val)

private theorem hexSegmentParameter_continuous (i : Fin 6) : Continuous (hexSegmentParameter i) := by
  have hL : Continuous (fun w : qq ↦ hexWeightLeft i w.val) :=
    ((hexLinearSlack_continuous _).comp continuous_subtype_val).mul continuous_const
  have hR : Continuous (fun w : qq ↦ hexWeightRight i w.val) :=
    ((hexLinearSlack_continuous _).comp continuous_subtype_val).mul continuous_const
  exact hR.div (hL.add hR) (fun w ↦ (hexWeights_pos i w).ne')

private theorem hexSegmentParameter_mem (i : Fin 6) (w : qq) :
    hexSegmentParameter i w ∈ unitInterval := by
  have hL : 0 ≤ hexWeightLeft i w.val := mul_nonneg (w.property _) (hexVertex_prev_pos i).le
  have hR : 0 ≤ hexWeightRight i w.val := mul_nonneg (w.property _) (hexVertex_next_pos i).le
  exact ⟨div_nonneg hR (hexWeights_pos i w).le,
    (div_le_one (hexWeights_pos i w)).2 (by linarith)⟩

private def hexLinearProject (i : Fin 6) (w : qq) : qq :=
  ⟨AffineMap.lineMap (zd (hexPrev i)) (zd i) (hexSegmentParameter i w),
    hexagonLinear_convex.lineMap_mem (hexVertex_mem _) (hexVertex_mem _)
      (hexSegmentParameter_mem i w)⟩

private theorem hexLinearProject_continuous (i : Fin 6) : Continuous (hexLinearProject i) := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub (hexSegmentParameter_continuous i)).smul continuous_const).add
    ((hexSegmentParameter_continuous i).smul continuous_const)

private theorem hexLinearProject_face (i : Fin 6) (w : qq) :
    qK i (hexLinearProject i w).val = 0 := by
  change qK i (AffineMap.lineMap _ _ _) = 0
  rw [hexLinearSlack_lineMap, hexVertex_left, hexVertex_right]
  ring

private theorem hexLinearProject_prev (i : Fin 6) (w : qq)
    (h : qK (hexPrev i) w.val = 0) :
    hexLinearProject i w = ⟨zd (hexPrev i), hexVertex_mem _⟩ := by
  have ht : hexSegmentParameter i w = 0 := by simp [hexSegmentParameter, hexWeightRight, h]
  apply Subtype.ext
  change AffineMap.lineMap _ _ _ = _
  rw [ht, AffineMap.lineMap_apply_zero]

private theorem hexLinearProject_next (i : Fin 6) (w : qq)
    (h : qK (hexNext i) w.val = 0) :
    hexLinearProject i w = ⟨zd i, hexVertex_mem _⟩ := by
  have ht : hexSegmentParameter i w = 1 := by
    have hp := hexWeights_pos i w
    have hz : hexWeightLeft i w.val = 0 := by simp [hexWeightLeft, h]
    rw [hz, zero_add] at hp
    rw [hexSegmentParameter, hz, zero_add, div_self hp.ne']
  apply Subtype.ext
  change AffineMap.lineMap _ _ _ = _
  rw [ht, AffineMap.lineMap_apply_one]

private theorem hexLinearProject_fix (i : Fin 6) (w : qq)
    (h : qK i w.val = 0) : hexLinearProject i w = w := by
  have hp := (hexWeights_pos i w).ne'
  apply Subtype.ext
  change AffineMap.lineMap (zd (hexPrev i)) (zd i) (hexSegmentParameter i w) = w.val
  rw [AffineMap.lineMap_apply_module]
  unfold hexSegmentParameter
  have hL : 1 - hexWeightRight i w.val / (hexWeightLeft i w.val + hexWeightRight i w.val) =
      hexWeightLeft i w.val / (hexWeightLeft i w.val + hexWeightRight i w.val) := by
    field_simp [hp]
    ring
  rw [hL]
  have hsum : hexWeightLeft i w.val + hexWeightRight i w.val =
      qK (hexPrev i) (zd i) *
        qK (hexNext i) (zd (hexPrev i)) := by
    fin_cases i <;>
      norm_num [hexWeightLeft, hexWeightRight, hexPrev, hexNext, zd, qK,
        hexSign, qu, qi, Fin.val_add] at h ⊢ <;> linarith
  apply Prod.ext
  all_goals
    simp only [Prod.add_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hp).2
    rw [hsum]
    fin_cases i <;>
      norm_num [hexWeightLeft, hexWeightRight, hexPrev, hexNext, zd, qK,
        hexSign, qu, qi, Fin.val_add] at h ⊢ <;>
      nlinarith

private def hexLinearDeform (i : Fin 6) (t : unitInterval) (w : qq) : qq :=
  ⟨AffineMap.lineMap w.val (hexLinearProject i w).val (t : ℝ),
    hexagonLinear_convex.lineMap_mem w.property (hexLinearProject i w).property t.property⟩

private theorem hexLinearDeform_continuous (i : Fin 6) :
    Continuous (fun tw : unitInterval × qq ↦ hexLinearDeform i tw.1 tw.2) := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module]
  have ht : Continuous (fun tw : unitInterval × qq ↦ (tw.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun tw : unitInterval × qq ↦ tw.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hp : Continuous (fun tw : unitInterval × qq ↦ (hexLinearProject i tw.2).val) :=
    continuous_subtype_val.comp ((hexLinearProject_continuous i).comp continuous_snd)
  exact ((continuous_const.sub ht).smul hw).add (ht.smul hp)

private theorem hexLinearDeform_zero (i : Fin 6) (w : qq) : hexLinearDeform i 0 w = w :=
  Subtype.ext (AffineMap.lineMap_apply_zero _ _)

private theorem hexLinearDeform_one (i : Fin 6) (w : qq) :
    hexLinearDeform i 1 w = hexLinearProject i w :=
  Subtype.ext (AffineMap.lineMap_apply_one _ _)

private theorem hexLinearDeform_stays {i : Fin 6} (t : unitInterval) {w : qq}
    (h : w ∈ hexLinearBand i) : hexLinearDeform i t w ∈ hexLinearBand i := by
  change qK i (AffineMap.lineMap w.val (hexLinearProject i w).val (t : ℝ)) < qI
  rw [hexLinearSlack_lineMap, hexLinearProject_face, mul_zero, add_zero]
  exact (mul_le_of_le_one_left (w.property i) (sub_le_self _ t.property.1)).trans_lt h

private theorem hexLinearDeform_fix (i : Fin 6) (t : unitInterval) (w : qq)
    (h : qK i w.val = 0) : hexLinearDeform i t w = w := by
  apply Subtype.ext
  change AffineMap.lineMap w.val (hexLinearProject i w).val (t : ℝ) = _
  simp [hexLinearProject_fix i w h, AffineMap.lineMap_same]

private theorem hexLinearDeform_adjacent {i j : Fin 6} (h : j = hexPrev i ∨ j = hexNext i)
    (t : unitInterval) (w : qq) (hw : qK j w.val = 0) :
    qK j (hexLinearDeform i t w).val = 0 := by
  change qK j (AffineMap.lineMap w.val (hexLinearProject i w).val (t : ℝ)) = 0
  rw [hexLinearSlack_lineMap, hw, mul_zero, zero_add]
  rcases h with rfl | rfl
  · rw [hexLinearProject_prev i w hw, hexVertex_right, mul_zero]
  · rw [hexLinearProject_next i w hw, hexVertex_next, mul_zero]

private def qo (i : Fin 6) : Set hexagon :=
  qH ⁻¹' hexLinearBand i

private theorem hexPolygonBand_open (i : Fin 6) : IsOpen (qo i) :=
  (hexLinearBand_open i).preimage qH.continuous

private theorem zb (i : Fin 6) (z : hexagon) :
    qK i (qH z).val = qJ i z :=
  zn i z

private theorem zg (i : Fin 6) (z : hexagon) :
    z ∈ qo i ↔ qJ i z < qI := by
  change qK i (qH z).val < qI ↔ _
  rw [zb]

private def zW (i : Fin 6) (t : unitInterval) (z : hexagon) : hexagon :=
  qH.symm (hexLinearDeform i t (qH z))

set_option maxHeartbeats 800000 in
private theorem hexPolygonDeform_continuous (i : Fin 6) :
    Continuous (fun tz : unitInterval × hexagon ↦ zW i tz.1 tz.2) := by
  have h : Continuous (fun tz : unitInterval × hexagon ↦ (tz.1, qH tz.2)) :=
    continuous_fst.prodMk (qH.continuous.comp continuous_snd)
  let f : C(unitInterval × hexagon, unitInterval × qq) := ⟨_, h⟩
  let d : C(unitInterval × qq, qq) :=
    ⟨fun tz ↦ hexLinearDeform i tz.1 tz.2, hexLinearDeform_continuous i⟩
  let c : C(unitInterval × hexagon, hexagon) := (homeoContinuous qH.symm).comp
    (d.comp f)
  exact c.continuous

private theorem hexPolygonDeform_zero (i : Fin 6) (z : hexagon) :
    zW i 0 z = z := by
  simp [zW, hexLinearDeform_zero]

private theorem hexPolygonDeform_face (i : Fin 6) (z : hexagon) :
    qJ i (zW i 1 z) = 0 := by
  rw [← zn]
  change qK i (qH (zW i 1 z)).val = _
  simp [zW, hexLinearDeform_one, hexLinearProject_face]

private theorem hexPolygonDeform_stays {i : Fin 6} (t : unitInterval) {z : hexagon}
    (h : z ∈ qo i) : zW i t z ∈ qo i := by
  change qH (qH.symm _) ∈ hexLinearBand i
  rw [qH.apply_symm_apply]
  exact hexLinearDeform_stays t h

private theorem hexPolygonDeform_fix (i : Fin 6) (t : unitInterval) (z : hexagon)
    (h : qJ i z = 0) : zW i t z = z := by
  unfold zW
  rw [hexLinearDeform_fix, qH.symm_apply_apply]
  change qK i (qH z).val = 0
  rwa [zb]

private theorem hexPolygonBand_far {i j : Fin 6} (hne : i ≠ j)
    (hp : hexPrev i ≠ j) (hn : hexNext i ≠ j) {z : hexagon} (hz : z ∈ qo i) :
    qI < qJ j z := by
  rw [← zn]
  exact hexLinearBand_far hne hp hn (w := qH z) hz

private def qd := {i : Fin 6 // qp i}

private def qO := {i : Fin 6 // qW i}

private theorem hexRedBand_separated {i j : Fin 6} (hi : qp i) (hj : qp j) :
    hexPrev i ≠ j ∧ hexNext i ≠ j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [qp, hexPrev, hexNext, Fin.ext_iff, Fin.val_add]

private theorem hexGreenBand_separated {i j : Fin 6}
    (hi : qW i) (hj : qW j) : hexPrev i ≠ j ∧ hexNext i ≠ j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [qW, hexPrev, hexNext, Fin.ext_iff, Fin.val_add]

private theorem hexRedHeightBand_iff (z : hexagon) :
    z ∈ qM qA qI ↔
      ∃ i : qd, z ∈ qo i.val := by
  change min (qJ 0 z) (min (qJ 2 z) (qJ 4 z)) < _ ↔ _
  simp only [min_lt_iff, zg]
  constructor
  · rintro (h | h | h)
    · exact ⟨⟨0, Or.inl rfl⟩, h⟩
    · exact ⟨⟨2, Or.inr (Or.inl rfl)⟩, h⟩
    · exact ⟨⟨4, Or.inr (Or.inr rfl)⟩, h⟩
  · rintro ⟨⟨i, hi⟩, hz⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr hz)

private theorem hexGreenHeightBand_iff (z : zH) :
    z ∈ qM qB qI ↔
      ∃ i : qO, qP qA z ∈ qo i.val := by
  change min (qJ 1 z.val.1) (min (qJ 3 z.val.1) (qJ 5 z.val.1)) < _ ↔ _
  simp only [min_lt_iff, zg]
  constructor
  · rintro (h | h | h)
    · exact ⟨⟨1, Or.inl rfl⟩, h⟩
    · exact ⟨⟨3, Or.inr (Or.inl rfl)⟩, h⟩
    · exact ⟨⟨5, Or.inr (Or.inr rfl)⟩, h⟩
  · rintro ⟨⟨i, hi⟩, hz⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr hz)

private theorem hexBand_unique {P : Fin 6 → Prop}
    (hsep : ∀ ⦃i j⦄, P i → P j → hexPrev i ≠ j ∧ hexNext i ≠ j)
    {z : hexagon} {i j : {i : Fin 6 // P i}}
    (hi : z ∈ qo i.val) (hj : z ∈ qo j.val) : i = j := by
  apply Subtype.ext
  by_contra hne
  have h := hexPolygonBand_far hne (hsep i.property j.property).1
    (hsep i.property j.property).2 hi
  exact (not_lt_of_ge h.le) ((zg _ _).1 hj)

private def hexRedBandIndex (z : qM qA qI) :
    qd :=
  Classical.choose ((hexRedHeightBand_iff z.val).1 z.property)

private theorem hexRedBandIndex_mem (z : qM qA qI) :
    z.val ∈ qo (hexRedBandIndex z).val :=
  Classical.choose_spec ((hexRedHeightBand_iff z.val).1 z.property)

private theorem hexRedBandIndex_eq (z : qM qA qI)
    {i : qd} (hi : z.val ∈ qo i.val) : hexRedBandIndex z = i :=
  hexBand_unique (P := qp) (fun {_ _} ↦ hexRedBand_separated) (hexRedBandIndex_mem z) hi

private theorem hexRedBandIndex_locallyConstant : IsLocallyConstant hexRedBandIndex := by
  apply IsLocallyConstant.iff_isOpen_fiber.2
  intro i
  have h : hexRedBandIndex ⁻¹' {i} = Subtype.val ⁻¹' qo i.val := by
    ext z
    change hexRedBandIndex z = i ↔ z.val ∈ qo i.val
    exact ⟨fun e ↦ e ▸ hexRedBandIndex_mem z, hexRedBandIndex_eq z⟩
  rw [h]
  exact (hexPolygonBand_open _).preimage continuous_subtype_val

private def hexRedBandDeform :
    C(unitInterval × qM qA qI,
      qM qA qI) := by
  let F (tz : unitInterval × qM qA qI) :=
    zW (hexRedBandIndex tz.2).val tz.1 tz.2.val
  have hc : Continuous F := by
    apply continuous_of_cover_nhds
      (s := fun i : qd ↦ {tz | hexRedBandIndex tz.2 = i})
    · intro tz
      exact ⟨hexRedBandIndex tz.2, ((hexRedBandIndex_locallyConstant.isOpen_fiber _).preimage
        continuous_snd).mem_nhds rfl⟩
    · intro i
      refine ((hexPolygonDeform_continuous i.val).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn.congr ?_
      intro tz h
      change hexRedBandIndex tz.2 = i at h
      simp [F, h]
  have hmem (tz : unitInterval × qM qA qI) :
      F tz ∈ qM qA qI :=
    (hexRedHeightBand_iff _).2
      ⟨hexRedBandIndex tz.2, hexPolygonDeform_stays tz.1 (hexRedBandIndex_mem tz.2)⟩
  exact ⟨fun tz ↦ ⟨F tz, hmem tz⟩, hc.subtype_mk hmem⟩

private theorem hexRedBandDeform_zero (z : qM qA qI) :
    hexRedBandDeform (0,z) = z :=
  Subtype.ext (hexPolygonDeform_zero _ _)

private theorem hexRedBandDeform_one (z : qM qA qI) :
    qA (hexRedBandDeform (1,z)).val = 0 :=
  zk.2 ⟨_, (hexRedBandIndex z).property, hexPolygonDeform_face _ _⟩

private theorem hexRedBandDeform_fix (t : unitInterval)
    (z : qM qA qI) (hz : qA z.val = 0) :
    hexRedBandDeform (t,z) = z := by
  obtain ⟨i, hi, hzi⟩ := zk.1 hz
  let j : qd := ⟨i, hi⟩
  have hm : z.val ∈ qo j.val :=
    (zg _ _).2 (hzi.symm ▸ (by norm_num [qI] : 0 < qI))
  have he := hexRedBandIndex_eq z hm
  apply Subtype.ext
  change zW (hexRedBandIndex z).val t z.val = z.val
  rw [he]
  exact hexPolygonDeform_fix i t z.val hzi

private theorem qz : 0 < qI := by norm_num [qI]

private def hexPantsUpperEquiv :
    ContinuousMap.HomotopyEquiv (zB qA qI) hexagon :=
  doubleEnlargedUpperEquiv qA zR qz
    hexRedBandDeform hexRedBandDeform_zero hexRedBandDeform_one hexRedBandDeform_fix

private def hexPantsLowerEquiv :
    ContinuousMap.HomotopyEquiv (zK qA qI) hexagon :=
  (doubleEnlargedSwap qA qI).toHomotopyEquiv.trans hexPantsUpperEquiv

private def qR (i : Fin 6) : hexagon :=
  qH.symm ⟨zd i, hexVertex_mem i⟩

private theorem qv (i : Fin 6) : qJ i (qR i) = 0 := by
  rw [← zn]
  change qK i (qH (qH.symm _)).val = _
  rw [qH.apply_symm_apply]
  exact hexVertex_right i

private def hexPolygonContract (i : Fin 6) (t : unitInterval) (z : hexagon) : hexagon :=
  qH.symm
    ⟨AffineMap.lineMap (qH z).val (zd i) (t : ℝ),
      hexagonLinear_convex.lineMap_mem (qH z).property (hexVertex_mem i) t.property⟩

private theorem hexPolygonContract_continuous (i : Fin 6) :
    Continuous (fun tz : unitInterval × hexagon ↦ hexPolygonContract i tz.1 tz.2) := by
  apply qH.symm.continuous.comp
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module]
  have ht : Continuous (fun tz : unitInterval × hexagon ↦ (tz.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun tz : unitInterval × hexagon ↦ (qH tz.2).val) :=
    continuous_subtype_val.comp (qH.continuous.comp continuous_snd)
  exact ((continuous_const.sub ht).smul hz).add (ht.smul continuous_const)

private theorem hexPolygonContract_slack (i : Fin 6) (t : unitInterval) (z : hexagon) :
    qJ i (hexPolygonContract i t z) = (1 - (t : ℝ)) * qJ i z := by
  rw [← zn]
  change qK i (qH (qH.symm _)).val = _
  rw [qH.apply_symm_apply]
  change qK i (AffineMap.lineMap (qH z).val (zd i) (t : ℝ)) = _
  rw [hexLinearSlack_lineMap, zb, hexVertex_right, mul_zero, add_zero]

private theorem hexPolygonContract_stays {i : Fin 6} (t : unitInterval) {z : hexagon}
    (hz : z ∈ qo i) : hexPolygonContract i t z ∈ qo i := by
  rw [zg, hexPolygonContract_slack]
  exact (mul_le_of_le_one_left (z.property.2 i) (sub_le_self _ t.property.1)).trans_lt
    ((zg i z).1 hz)

private theorem hexPolygonContract_zero (i : Fin 6) (z : hexagon) :
    hexPolygonContract i 0 z = z := by
  conv_rhs => rw [← qH.symm_apply_apply z]
  apply congrArg qH.symm
  apply Subtype.ext
  exact AffineMap.lineMap_apply_zero _ _

private theorem hexPolygonContract_one (i : Fin 6) (z : hexagon) :
    hexPolygonContract i 1 z = qR i := by
  apply congrArg qH.symm
  apply Subtype.ext
  exact AffineMap.lineMap_apply_one _ _

private abbrev zV := zB qA qI ∩
  zK qA qI

private def hexPantsOverlapBase :
    C(zV, qM qA qI) := by
  have h (z : zV) : qP qA z.val ∈
      qM qA qI := by
    have hz := z.property
    change z.val ∈ zB qA qI ∩
      zK qA qI at hz
    rwa [doubleEnlarged_inter _ zR] at hz
  exact ⟨fun z ↦ ⟨qP qA z.val, h z⟩,
    ((qP qA).continuous.comp continuous_subtype_val).subtype_mk h⟩

private def hexPantsOverlapVertex (i : qd) : zV := by
  let z := qR i.val
  have hz : qA z = 0 := zk.2 ⟨i.val, i.property, qv _⟩
  refine ⟨qm qA z, ?_⟩
  change -qI < qA z ∧ qA z < qI
  rw [hz]
  exact ⟨neg_lt_zero.mpr qz, qz⟩

private def hexPantsOverlapIndex (z : zV) : qd :=
  hexRedBandIndex (hexPantsOverlapBase z)

private theorem hexPantsOverlapIndex_vertex (i : qd) :
    hexPantsOverlapIndex (hexPantsOverlapVertex i) = i := by
  apply hexRedBandIndex_eq
  change qR i.val ∈ qo i.val
  rw [zg, qv]
  exact qz

private def hexPantsOverlapContract : C(unitInterval × zV, zV) := by
  let A := unitInterval × zV
  let c : C(A, zH) :=
    ⟨fun tz ↦ tz.2.val, continuous_subtype_val.comp continuous_snd⟩
  let b (tz : A) := hexPantsOverlapBase tz.2
  let I (tz : A) := hexPantsOverlapIndex tz.2
  have hI : IsLocallyConstant I :=
    hexRedBandIndex_locallyConstant.comp_continuous
      (hexPantsOverlapBase.continuous.comp continuous_snd)
  let F (tz : A) := hexPolygonContract (I tz).val tz.1 (b tz).val
  have hF : Continuous F := by
    apply continuous_of_cover_nhds (s := fun i : qd ↦ {tz | I tz = i})
    · intro tz
      exact ⟨I tz, (hI.isOpen_fiber _).mem_nhds rfl⟩
    · intro i
      refine ((hexPolygonContract_continuous i.val).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp
          (hexPantsOverlapBase.continuous.comp continuous_snd)))).continuousOn.congr ?_
      intro tz hz
      change I tz = i at hz
      simp [F, hz, b]
  have hm (tz : A) : F tz ∈ qo (I tz).val :=
    hexPolygonContract_stays tz.1 (hexRedBandIndex_mem (b tz))
  have hfix (tz : A) (hz : qZ qA (c tz) = 0) :
      qA (F tz) = 0 := by
    obtain ⟨i, hi, he⟩ := zk.1 (doubleSignedHeight_zero hz)
    let j : qd := ⟨i, hi⟩
    have hmem : (b tz).val ∈ qo j.val := by
      rw [zg]
      change qJ i (qP qA (c tz)) < qI
      rw [he]
      exact qz
    have hj : I tz = j := hexRedBandIndex_eq (b tz) hmem
    apply zk.2
    refine ⟨i, hi, ?_⟩
    change qJ i (hexPolygonContract (I tz).val tz.1 (b tz).val) = 0
    rw [hj, hexPolygonContract_slack]
    change (1 - (tz.1 : ℝ)) * qJ i (qP qA (c tz)) = 0
    rw [he, mul_zero]
  let f : C(A, hexagon) := ⟨F, hF⟩
  let G : C(A, zH) := doubleLiftAlong qA c f hfix
  have hG (tz : A) : G tz ∈ zV := by
    change G tz ∈ zB qA qI ∩
      zK qA qI
    rw [doubleEnlarged_inter _ zR]
    change qP qA (G tz) ∈ qM qA qI
    rw [doubleLiftAlong_fold]
    exact (hexRedHeightBand_iff _).2 ⟨I tz, hm tz⟩
  exact ⟨fun tz ↦ ⟨G tz, hG tz⟩, G.continuous.subtype_mk hG⟩

private theorem hexPantsOverlapContract_zero (z : zV) :
    hexPantsOverlapContract (0,z) = z := by
  apply Subtype.ext
  apply doubleLiftAlong_fix _ _ _ zR
  exact hexPolygonContract_zero _ _

private theorem hexPantsOverlapContract_one (z : zV) :
    hexPantsOverlapContract (1,z) = hexPantsOverlapVertex (hexPantsOverlapIndex z) := by
  apply Subtype.ext
  change (if 0 ≤ qZ qA z.val then
    qm qA (hexPolygonContract (hexPantsOverlapIndex z).val 1
      (hexPantsOverlapBase z).val) else
    qy qA (hexPolygonContract (hexPantsOverlapIndex z).val 1
      (hexPantsOverlapBase z).val)) = _
  rw [hexPolygonContract_one]
  split_ifs
  · rfl
  · apply Subtype.ext
    refine Prod.ext rfl ?_
    change -qA (qR (hexPantsOverlapIndex z).val) =
      qA (qR (hexPantsOverlapIndex z).val)
    rw [zk.2 ⟨_, (hexPantsOverlapIndex z).property, qv _⟩, neg_zero]

private instance : TopologicalSpace qd := ⊥
private instance : DiscreteTopology qd := ⟨rfl⟩

private def hexPantsOverlapEquiv : ContinuousMap.HomotopyEquiv zV qd := by
  let f : C(zV, qd) :=
    ⟨hexPantsOverlapIndex,
      (hexRedBandIndex_locallyConstant.comp_continuous hexPantsOverlapBase.continuous).continuous⟩
  let g : C(qd, zV) :=
    ⟨hexPantsOverlapVertex, continuous_of_discreteTopology⟩
  have hg : f.comp g = ContinuousMap.id _ :=
    ContinuousMap.ext hexPantsOverlapIndex_vertex
  exact ⟨f, g, ⟨(show (ContinuousMap.id _).Homotopy (g.comp f) from
    ⟨hexPantsOverlapContract, hexPantsOverlapContract_zero, hexPantsOverlapContract_one⟩).symm⟩,
    hg ▸ ContinuousMap.Homotopic.refl _⟩

private def zerothHomotopyEquivDiscrete (Y : Type u) [TopologicalSpace Y]
    [DiscreteTopology Y] : ZerothHomotopy Y ≃ Y where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have hp := (IsLocallyConstant.of_discrete (id : Y → Y)).comp_continuous p.continuous
    have h := hp.apply_eq_of_preconnectedSpace 0 1
    simpa only [Function.comp_apply, id_eq, Path.source, Path.target] using h)
  invFun := ZerothHomotopy.mk
  left_inv x := by
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective x
    rfl
  right_inv _ := rfl

private theorem complexHomologyZero_augmentation_epi {X : TopCat.{u}} (x : X) :
    Epi (X.singularHomology₀ε qF.{u}) := by
  let j : TopCat.of (ULift.{u} Unit) ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
  exact epi_of_epi_fac (zF j)

private theorem openPair_first_finrank_of_contractible {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [ContractibleSpace U] [ContractibleSpace V] (x : (U ∩ V : Set X))
    (h : 0 < Module.finrank ℂ (homology 0 (U ∩ V : Set X))) :
    Module.finrank ℂ (homology 1 X) + 1 = Module.finrank ℂ (homology 0 (U ∩ V : Set X)) := by
  let A := TopCat.of (U ∩ V : Set X)
  let a := A.singularHomology₀ε qF
  letI : FiniteDimensional ℂ (homology 0 A) := Module.finite_of_finrank_pos h
  have ha : Epi a := complexHomologyZero_augmentation_epi x
  have hr : LinearMap.range a.hom = ⊤ :=
    LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective a).1 ha)
  have heq := a.hom.finrank_range_add_finrank_ker
  rw [hr, finrank_top] at heq
  change Module.finrank ℂ (ULift.{u} ℂ) + _ = _ at heq
  rw [finrank_ulift, Module.finrank_self, add_comm] at heq
  rwa [(openPairFirstAugmentationKernelEquiv U V hU hV hUV).finrank_eq]

private instance hexagonContractible : ContractibleSpace hexagon :=
  qH.contractibleSpace_iff.mpr
    (hexagonLinear_convex.contractibleSpace hexagonLinear_nonempty)

private instance hexPantsPathConnected : PathConnectedSpace zH :=
  double_pathConnected qA (x := qR 0)
    (zk.2 ⟨0, Or.inl rfl, qv 0⟩)

private theorem hexRedBandLabel_card : Nat.card qd = 3 := by
  letI : DecidablePred qp := fun i ↦
    inferInstanceAs (Decidable (i = 0 ∨ i = 2 ∨ i = 4))
  change Nat.card {i : Fin 6 // qp i} = 3
  rw [Nat.card_eq_fintype_card]
  decide

private theorem hexPantsOverlap_finrank_zero :
    Module.finrank ℂ (homology 0 zV) = 3 := by
  let e := zerothHomotopyEquivDiscrete qd
  letI : Finite qd := Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype qd := Fintype.ofFinite _
  letI : Fintype (ZerothHomotopy qd) := Fintype.ofEquiv _ e.symm
  calc
    _ = Module.finrank ℂ (homology 0 qd) :=
      (qU hexPantsOverlapEquiv 0).toLinearEquiv.finrank_eq
    _ = Fintype.card (ZerothHomotopy qd) := complexHomologyZero_finrank (TopCat.of qd)
    _ = Fintype.card qd := Fintype.card_congr e
    _ = 3 := (Nat.card_eq_fintype_card (α := qd)).symm.trans hexRedBandLabel_card

open CategoryTheory.Limits in
private theorem hexPantsOverlap_isZero_first : IsZero (homology 1 zV) :=
  IsZero.of_iso
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℂ)
      1 qF (TopCat.of qd) (by omega))
    (qU hexPantsOverlapEquiv 1)

private instance hexPantsUpperContractible :
    ContractibleSpace (zB qA qI) :=
  hexPantsUpperEquiv.contractibleSpace

private instance hexPantsLowerContractible :
    ContractibleSpace (zK qA qI) :=
  hexPantsLowerEquiv.contractibleSpace

private theorem hexPants_finrank_first : Module.finrank ℂ (homology 1 zH) = 2 := by
  let U : Set zH := zB qA qI
  let V : Set zH := zK qA qI
  have hc := doubleEnlarged_cover qA qz
  have hp : 0 < Module.finrank ℂ (homology 0 (U ∩ V : Set zH)) := by
    change 0 < Module.finrank ℂ (homology 0 zV)
    rw [hexPantsOverlap_finrank_zero]
    decide
  have h := openPair_first_finrank_of_contractible (X := TopCat.of zH)
    U V hc.1 hc.2.1 hc.2.2 (hexPantsOverlapVertex ⟨0, Or.inl rfl⟩) hp
  change Module.finrank ℂ (homology 1 zH) + 1 =
    Module.finrank ℂ (homology 0 zV) at h
  rw [hexPantsOverlap_finrank_zero] at h
  omega

open CategoryTheory.Limits in
private theorem hexPants_isZero_second : IsZero (homology 2 zH) := by
  let U : Set zH := zB qA qI
  let V : Set zH := zK qA qI
  have hc := doubleEnlarged_cover qA qz
  have hU : IsZero (homology 2 U) := complexHomology_isZero_of_contractible U 2 (by decide)
  have hV : IsZero (homology 2 V) := complexHomology_isZero_of_contractible V 2 (by decide)
  have e := openPairSecondIso (X := TopCat.of zH) U V hc.1 hc.2.1 hc.2.2 hU hV
    (hexPantsOverlap_isZero_first.eq_of_src _ _) (hexPantsOverlap_isZero_first.eq_of_src _ _)
  exact IsZero.of_iso hexPantsOverlap_isZero_first e

private theorem hexPolygonDeform_adjacent {i j : Fin 6} (h : j = hexPrev i ∨ j = hexNext i)
    (t : unitInterval) (z : hexagon) (hz : qJ j z = 0) :
    qJ j (zW i t z) = 0 := by
  rw [← zb, zW, qH.apply_symm_apply]
  exact hexLinearDeform_adjacent h t (qH z) ((zb j z).trans hz)

private def zf (z : qM qB qI) :
    qO :=
  Classical.choose ((hexGreenHeightBand_iff z.val).1 z.property)

private theorem hexGreenBandIndex_mem (z : qM qB qI) :
    qP qA z.val ∈ qo (zf z).val :=
  Classical.choose_spec ((hexGreenHeightBand_iff z.val).1 z.property)

private theorem hexGreenBandIndex_eq (z : qM qB qI)
    {i : qO} (hi : qP qA z.val ∈ qo i.val) :
    zf z = i :=
  hexBand_unique (P := qW) (fun {_ _} ↦ hexGreenBand_separated)
    (hexGreenBandIndex_mem z) hi

private theorem hexGreenBandIndex_locallyConstant : IsLocallyConstant zf := by
  apply IsLocallyConstant.iff_isOpen_fiber.2
  intro i
  have h : zf ⁻¹' {i} =
      (fun z : qM qB qI ↦ qP qA z.val) ⁻¹'
        qo i.val := by
    ext z
    change zf z = i ↔ qP qA z.val ∈ qo i.val
    exact ⟨fun e ↦ e ▸ hexGreenBandIndex_mem z, hexGreenBandIndex_eq z⟩
  rw [h]
  exact (hexPolygonBand_open _).preimage
    ((qP qA).continuous.comp continuous_subtype_val)

private theorem hexPolygonDeform_preserves_red {i : qO} {z : hexagon}
    (hz : z ∈ qo i.val) (t : unitInterval) (hr : qA z = 0) :
    qA (zW i.val t z) = 0 := by
  obtain ⟨j, hj, he⟩ := zk.1 hr
  apply zk.2
  refine ⟨j, hj, hexPolygonDeform_adjacent ?_ t z he⟩
  by_contra! h
  exact (qz.trans
    (hexPolygonBand_far (hexRed_ne_green hj i.property).symm h.1.symm h.2.symm hz)).ne' he

private def hexGreenBandDeformBase :
    C(unitInterval × qM qB qI, hexagon) := by
  let F (tz : unitInterval × qM qB qI) :=
    zW (zf tz.2).val tz.1 (qP qA tz.2.val)
  refine ⟨F, ?_⟩
  apply continuous_of_cover_nhds
    (s := fun i : qO ↦ {tz | zf tz.2 = i})
  · intro tz
    exact ⟨zf tz.2,
      ((hexGreenBandIndex_locallyConstant.isOpen_fiber _).preimage continuous_snd).mem_nhds rfl⟩
  · intro i
    have h : Continuous (fun tz : unitInterval × qM qB qI ↦
        (tz.1, qP qA tz.2.val)) :=
      continuous_fst.prodMk ((qP qA).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
    refine ((hexPolygonDeform_continuous i.val).comp h).continuousOn.congr ?_
    intro tz hz
    change zf tz.2 = i at hz
    simp [F, hz]

private def hexGreenBandDeformLift :
    C(unitInterval × qM qB qI, zH) :=
  doubleLiftAlong qA
    ⟨fun tz ↦ tz.2.val, continuous_subtype_val.comp continuous_snd⟩
    hexGreenBandDeformBase
    (fun tz hz ↦ hexPolygonDeform_preserves_red (hexGreenBandIndex_mem tz.2) tz.1
      (doubleSignedHeight_zero hz))

private theorem hexGreenBandDeformLift_fold
    (tz : unitInterval × qM qB qI) :
    qP qA (hexGreenBandDeformLift tz) =
      zW (zf tz.2).val tz.1 (qP qA tz.2.val) :=
  doubleLiftAlong_fold _ _ _ _ tz

private def hexGreenBandDeform :
    C(unitInterval × qM qB qI,
      qM qB qI) := by
  have h (tz : unitInterval × qM qB qI) :
      hexGreenBandDeformLift tz ∈ qM qB qI := by
    apply (hexGreenHeightBand_iff _).2
    refine ⟨zf tz.2, ?_⟩
    rw [hexGreenBandDeformLift_fold]
    exact hexPolygonDeform_stays tz.1 (hexGreenBandIndex_mem tz.2)
  exact ⟨fun tz ↦ ⟨hexGreenBandDeformLift tz, h tz⟩,
    hexGreenBandDeformLift.continuous.subtype_mk h⟩

private theorem hexGreenBandDeform_zero (z : qM qB qI) :
    hexGreenBandDeform (0,z) = z := by
  apply Subtype.ext
  apply doubleLiftAlong_fix _ _ _ zR
  exact hexPolygonDeform_zero _ _

private theorem hexGreenBandDeform_one (z : qM qB qI) :
    qB (hexGreenBandDeform (1,z)).val = 0 := by
  apply hexGreen_eq_zero.2
  refine ⟨_, (zf z).property, ?_⟩
  change qJ _ (qP qA (hexGreenBandDeformLift (1,z))) = 0
  rw [hexGreenBandDeformLift_fold]
  exact hexPolygonDeform_face _ _

private theorem hexGreenBandDeform_fix (t : unitInterval)
    (z : qM qB qI) (hz : qB z.val = 0) :
    hexGreenBandDeform (t,z) = z := by
  obtain ⟨i, hi, he⟩ := hexGreen_eq_zero.1 hz
  let j : qO := ⟨i, hi⟩
  have hm : qP qA z.val ∈ qo j.val := by
    rw [zg]
    change qJ i z.val.val.1 < qI
    rw [he]
    exact qz
  have e := hexGreenBandIndex_eq z hm
  apply Subtype.ext
  apply doubleLiftAlong_fix _ _ _ zR
  change zW (zf z).val t (qP qA z.val) = _
  rw [e]
  exact hexPolygonDeform_fix i t _ he

private abbrev HexSurfaceUpper := zB qB qI
private abbrev HexSurfaceLower := zK qB qI
private abbrev zO := HexSurfaceUpper ∩ HexSurfaceLower

private def hexSurfaceUpperEquiv : ContinuousMap.HomotopyEquiv HexSurfaceUpper zH :=
  doubleEnlargedUpperEquiv qB za qz
    hexGreenBandDeform hexGreenBandDeform_zero hexGreenBandDeform_one hexGreenBandDeform_fix

private def hexSurfaceLowerEquiv : ContinuousMap.HomotopyEquiv HexSurfaceLower zH :=
  (doubleEnlargedSwap qB qI).toHomotopyEquiv.trans hexSurfaceUpperEquiv

private instance hexSurfacePathConnected : PathConnectedSpace HexSurface :=
  double_pathConnected qB (x := qm qA (qR 1))
    (hexGreen_eq_zero.2 ⟨1, Or.inl rfl, qv 1⟩)

private theorem hexSurfaceUpper_finrank_first : Module.finrank ℂ (homology 1 HexSurfaceUpper) = 2 :=
  (qU hexSurfaceUpperEquiv 1).toLinearEquiv.finrank_eq.trans
    hexPants_finrank_first

private theorem hexSurfaceLower_finrank_first : Module.finrank ℂ (homology 1 HexSurfaceLower) = 2 :=
  (qU hexSurfaceLowerEquiv 1).toLinearEquiv.finrank_eq.trans
    hexPants_finrank_first

open CategoryTheory.Limits in
private theorem hexSurfaceUpper_isZero_second : IsZero (homology 2 HexSurfaceUpper) :=
  IsZero.of_iso hexPants_isZero_second (qU hexSurfaceUpperEquiv 2)

open CategoryTheory.Limits in
private theorem hexSurfaceLower_isZero_second : IsZero (homology 2 HexSurfaceLower) :=
  IsZero.of_iso hexPants_isZero_second (qU hexSurfaceLowerEquiv 2)

private theorem hexNext_green_red (i : qO) : qp (hexNext i.val) := by
  obtain ⟨i, hi⟩ := i
  rcases hi with rfl | rfl | rfl
  all_goals simp [qp, hexNext, Fin.ext_iff]

private def hexSurfaceOverlapBase :
    C(zO, qM qB qI) := by
  have h (z : zO) : qP qB z.val ∈
      qM qB qI := by
    have hz := z.property
    change z.val ∈ HexSurfaceUpper ∩ HexSurfaceLower at hz
    rwa [doubleEnlarged_inter _ za] at hz
  exact ⟨fun z ↦ ⟨qP qB z.val, h z⟩,
    ((qP qB).continuous.comp continuous_subtype_val).subtype_mk h⟩

private def hexSurfaceOverlapIndex (z : zO) : qO :=
  zf (hexSurfaceOverlapBase z)

private theorem hexSurfaceOverlapIndex_locallyConstant : IsLocallyConstant hexSurfaceOverlapIndex :=
  hexGreenBandIndex_locallyConstant.comp_continuous hexSurfaceOverlapBase.continuous

private def hexSurfaceOverlapCopy (i : qO) (red green : Bool) :
    C(qo i.val, zO) := by
  let r : C(hexagon, zH) := if red then qm qA else qy qA
  let g : C(zH, HexSurface) :=
    if green then qm qB else qy qB
  have hr (x : hexagon) : qP qA (r x) = x := by
    cases red <;> rfl
  have hg (y : zH) : qP qB (g y) = y := by
    cases green <;> rfl
  have h (x : qo i.val) : g (r x.val) ∈ zO := by
    change g (r x.val) ∈ HexSurfaceUpper ∩ HexSurfaceLower
    rw [doubleEnlarged_inter _ za]
    change qP qB (g (r x.val)) ∈ qM qB qI
    rw [hg]
    exact (hexGreenHeightBand_iff _).2 ⟨i, (hr x.val).symm ▸ x.property⟩
  exact ⟨fun x ↦ ⟨g (r x.val), h x⟩,
    (g.continuous.comp (r.continuous.comp continuous_subtype_val)).subtype_mk h⟩

private theorem hexPolygonVertex_band (i : Fin 6) : qR i ∈ qo i := by
  rw [zg, qv]
  exact qz

private def hexSurfaceOverlapVertex (i : qO) : zO :=
  hexSurfaceOverlapCopy i true true ⟨qR i.val, hexPolygonVertex_band i.val⟩

private theorem hexSurfaceOverlapCopy_index (i : qO) (r g : Bool)
    (z : qo i.val) : hexSurfaceOverlapIndex (hexSurfaceOverlapCopy i r g z) = i := by
  apply hexGreenBandIndex_eq
  cases r <;> cases g <;> exact z.property

private theorem hexSurfaceOverlapCopy_vertex (i : qO) (r g : Bool) :
    hexSurfaceOverlapCopy i r g ⟨qR i.val, hexPolygonVertex_band i.val⟩ =
      hexSurfaceOverlapVertex i := by
  have hr : qA (qR i.val) = 0 := by
    apply zk.2
    refine ⟨hexNext i.val, hexNext_green_red i, ?_⟩
    rw [← zb, qR, qH.apply_symm_apply]
    exact hexVertex_next i.val
  have hr' : qy qA (qR i.val) =
      qm qA (qR i.val) := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change -qA (qR i.val) = qA (qR i.val)
    rw [hr, neg_zero]
  have hg : qB (qm qA (qR i.val)) = 0 :=
    hexGreen_eq_zero.2 ⟨i.val, i.property, qv i.val⟩
  have hg' : qy qB (qm qA (qR i.val)) =
      qm qB (qm qA (qR i.val)) := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change -qB (qm qA (qR i.val)) =
      qB (qm qA (qR i.val))
    rw [hg, neg_zero]
  apply Subtype.ext
  cases r <;> cases g <;>
    first
    | rfl
    | exact hg'
    | exact congrArg (qm qB) hr'
    | exact (congrArg (qy qB) hr').trans hg'

private theorem hexSurfaceOverlapCopy_surjective (z : zO) :
    ∃ r g : Bool, ∃ q : qo (hexSurfaceOverlapIndex z).val,
      hexSurfaceOverlapCopy (hexSurfaceOverlapIndex z) r g q = z := by
  let i := hexSurfaceOverlapIndex z
  let p := qP qB z.val
  let q : qo i.val :=
    ⟨qP qA p, hexGreenBandIndex_mem (hexSurfaceOverlapBase z)⟩
  have hr : p ∈ range (qm qA) ∪ range (qy qA) := by
    rw [double_cover]
    trivial
  have hg : z.val ∈ range (qm qB) ∪ range (qy qB) := by
    rw [double_cover]
    trivial
  have hr' : qm qA q.val = p ∨ qy qA q.val = p := by
    rcases hr with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact Or.inl (by change qm qA (qP qA p) = p; rw [← hy]; rfl)
    · exact Or.inr (by change qy qA (qP qA p) = p; rw [← hy]; rfl)
  have hg' : qm qB p = z.val ∨ qy qB p = z.val := by
    rcases hg with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact Or.inl (by change qm qB (qP qB z.val) = z.val; rw [← hy]; rfl)
    · exact Or.inr (by change qy qB (qP qB z.val) = z.val; rw [← hy]; rfl)
  rcases hr' with hr' | hr' <;> rcases hg' with hg' | hg'
  · exact ⟨true, true, q, Subtype.ext ((congrArg (qm qB) hr').trans hg')⟩
  · exact ⟨true, false, q, Subtype.ext ((congrArg (qy qB) hr').trans hg')⟩
  · exact ⟨false, true, q, Subtype.ext ((congrArg (qm qB) hr').trans hg')⟩
  · exact ⟨false, false, q, Subtype.ext ((congrArg (qy qB) hr').trans hg')⟩

private theorem hexPolygonBand_joined (i : Fin 6) (z : qo i) :
    Joined z (⟨qR i, hexPolygonVertex_band i⟩ : qo i) := by
  let h (t : unitInterval) := hexPolygonContract i t z.val
  have hd : Continuous (fun t : unitInterval ↦ (t, z.val)) :=
    continuous_id.prodMk continuous_const
  let f : C(unitInterval, unitInterval × hexagon) := ⟨_, hd⟩
  let g : C(unitInterval × hexagon, hexagon) := ⟨_, hexPolygonContract_continuous i⟩
  have hc : Continuous h := (g.comp f).continuous
  have hm (t : unitInterval) : h t ∈ qo i :=
    hexPolygonContract_stays t z.property
  exact ⟨⟨⟨fun t ↦ ⟨h t, hm t⟩, hc.subtype_mk hm⟩,
    Subtype.ext (hexPolygonContract_zero _ _), Subtype.ext (hexPolygonContract_one _ _)⟩⟩

private theorem hexSurfaceOverlap_joined (z : zO) :
    Joined z (hexSurfaceOverlapVertex (hexSurfaceOverlapIndex z)) := by
  obtain ⟨r, g, q, hq⟩ := hexSurfaceOverlapCopy_surjective z
  have h := (hexPolygonBand_joined _ q).map
    (hexSurfaceOverlapCopy (hexSurfaceOverlapIndex z) r g).continuous
  rwa [hq, hexSurfaceOverlapCopy_vertex] at h

private def hexSurfaceOverlapComponents : ZerothHomotopy zO ≃ qO where
  toFun := ZerothHomotopy.lift hexSurfaceOverlapIndex (by
    intro x y p
    have hp := hexSurfaceOverlapIndex_locallyConstant.comp_continuous p.continuous
    simpa only [Function.comp_apply, Path.source, Path.target] using
      hp.apply_eq_of_preconnectedSpace 0 1)
  invFun i := ZerothHomotopy.mk (hexSurfaceOverlapVertex i)
  left_inv z := by
    obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective z
    exact (ZerothHomotopy.sound (hexSurfaceOverlap_joined p).somePath).symm
  right_inv i := hexSurfaceOverlapCopy_index i true true _

private theorem hexGreenBandLabel_card : Nat.card qO = 3 := by
  letI : DecidablePred qW := fun i ↦
    inferInstanceAs (Decidable (i = 1 ∨ i = 3 ∨ i = 5))
  change Nat.card {i : Fin 6 // qW i} = 3
  rw [Nat.card_eq_fintype_card]
  decide

private theorem hexSurfaceOverlap_finrank_zero :
    Module.finrank ℂ (homology 0 zO) = 3 := by
  letI : Finite qO :=
    Finite.of_injective (Subtype.val : qO → Fin 6) Subtype.val_injective
  letI : Fintype qO := Fintype.ofFinite _
  letI : Fintype (ZerothHomotopy zO) :=
    Fintype.ofEquiv _ hexSurfaceOverlapComponents.symm
  calc
    _ = Fintype.card (ZerothHomotopy zO) :=
      complexHomologyZero_finrank (TopCat.of zO)
    _ = Fintype.card qO := Fintype.card_congr hexSurfaceOverlapComponents
    _ = 3 := (Nat.card_eq_fintype_card (α := qO)).symm.trans hexGreenBandLabel_card

private theorem double_copies_eq {X : Type u} [TopologicalSpace X] {d : C(X, ℝ)} {x : X}
    (hx : d x = 0) : qy d x = qm d x := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change -d x = d x
  rw [hx, neg_zero]

private def doubleEnlargedOverlapEquiv {X : Type u} [TopologicalSpace X]
    (d : C(X, ℝ)) (hd : ∀ x, 0 ≤ d x) {r : ℝ} (hr : 0 < r)
    (H : C(unitInterval × qM d r, qM d r))
    (h₀ : ∀ x, H (0,x) = x) (h₁ : ∀ x, d (H (1,x)).val = 0)
    (hfix : ∀ t x, d x.val = 0 → H (t,x) = x) :
    ContinuousMap.HomotopyEquiv (zB d r ∩ zK d r : Set (Doubled d))
      {x : X | d x = 0} := by
  let O : Set (Doubled d) := zB d r ∩ zK d r
  let B := qM d r
  let Z : Set X := {x | d x = 0}
  have hb (x : O) : qP d x.val ∈ B := by
    have hx := x.property
    change x.val ∈ zB d r ∩ zK d r at hx
    rwa [doubleEnlarged_inter _ hd] at hx
  let b : C(O,B) := ⟨fun x ↦ ⟨qP d x.val, hb x⟩,
    ((qP d).continuous.comp continuous_subtype_val).subtype_mk hb⟩
  let c : C(unitInterval × O, Doubled d) :=
    ⟨fun tx ↦ tx.2.val, continuous_subtype_val.comp continuous_snd⟩
  let P : C(unitInterval × O, unitInterval × B) :=
    ⟨fun tx ↦ (tx.1, b tx.2), continuous_fst.prodMk (b.continuous.comp continuous_snd)⟩
  let D : C(unitInterval × O, B) := H.comp P
  let D' : C(unitInterval × O, X) := ⟨fun tx ↦ (D tx).val,
    continuous_subtype_val.comp D.continuous⟩
  have hD (tx : unitInterval × O) (hz : qZ d (c tx) = 0) :
      d (D' tx) = 0 := by
    change d (H (tx.1, b tx.2)).val = 0
    rw [hfix tx.1 (b tx.2) (doubleSignedHeight_zero hz)]
    exact doubleSignedHeight_zero hz
  let W : C(unitInterval × O, Doubled d) := doubleLiftAlong d c D' hD
  have hW (tx : unitInterval × O) : W tx ∈ O := by
    change W tx ∈ zB d r ∩ zK d r
    rw [doubleEnlarged_inter _ hd]
    change qP d (W tx) ∈ B
    rw [doubleLiftAlong_fold]
    exact (D tx).property
  let w : C(unitInterval × O, O) := ⟨fun tx ↦ ⟨W tx, hW tx⟩, W.continuous.subtype_mk hW⟩
  let A : C(O, unitInterval × O) :=
    ⟨fun z ↦ (1,z), continuous_const.prodMk continuous_id⟩
  have hf (x : O) : D' (A x) ∈ Z := h₁ (b x)
  let f : C(O,Z) := ⟨fun x ↦ ⟨D' (A x), hf x⟩,
    (D'.continuous.comp A.continuous).subtype_mk hf⟩
  have hg (x : Z) : qm d x.val ∈ O := by
    change -r < d x.val ∧ d x.val < r
    exact ⟨(neg_lt_zero.mpr hr).trans_le (hd _), by rw [x.property]; exact hr⟩
  let g : C(Z,O) := ⟨fun x ↦ ⟨qm d x.val, hg x⟩,
    ((qm d).continuous.comp continuous_subtype_val).subtype_mk hg⟩
  have hw₀ (x : O) : w (0,x) = x := by
    apply Subtype.ext
    apply doubleLiftAlong_fix _ _ _ hd
    change (H (0,b x)).val = (b x).val
    rw [h₀]
  have hw₁ (x : O) : w (1,x) = g (f x) := by
    apply Subtype.ext
    change (if 0 ≤ qZ d x.val then qm d (D' (1,x))
      else qy d (D' (1,x))) = qm d (D' (1,x))
    split_ifs
    · rfl
    · exact double_copies_eq (h₁ (b x))
  have hfg : f.comp g = ContinuousMap.id Z := by
    ext x
    change (H (1,b (g x))).val = x.val
    rw [hfix 1 (b (g x)) x.property]
    rfl
  exact ⟨f, g, ⟨(show (ContinuousMap.id O).Homotopy (g.comp f) from ⟨w, hw₀, hw₁⟩).symm⟩,
    hfg ▸ ContinuousMap.Homotopic.refl _⟩

private def hexSurfaceOverlapEquivSeam : ContinuousMap.HomotopyEquiv
    zO {x : zH | qB x = 0} :=
  doubleEnlargedOverlapEquiv qB za qz
    hexGreenBandDeform hexGreenBandDeform_zero hexGreenBandDeform_one hexGreenBandDeform_fix

section OpenPairNaturality

open CategoryTheory.Limits
open scoped Simplicial

private def subcomplexMapAlong {X Y : SSet.{u}} (f : X ⟶ Y)
    {A : X.Subcomplex} {B : Y.Subcomplex}
    (h : ∀ k (s : X.obj k), s ∈ A.obj k → f.app k s ∈ B.obj k) : A.toSSet ⟶ B.toSSet :=
  SSet.Subcomplex.lift (A.ι ≫ f) (fun k _ ⟨s, hs⟩ ↦ hs ▸ h k s.val s.property)

private theorem subcomplexMapAlong_ι {X Y : SSet.{u}} (f : X ⟶ Y)
    {A : X.Subcomplex} {B : Y.Subcomplex} (h) :
    subcomplexMapAlong f (A := A) (B := B) h ≫ B.ι = A.ι ≫ f :=
  SSet.Subcomplex.lift_ι _ _

private theorem subcomplexMapAlong_square {X Y : SSet.{u}} (f : X ⟶ Y)
    {A C : X.Subcomplex} {B D : Y.Subcomplex} (ac : A ≤ C) (bd : B ≤ D)
    (h₁ : ∀ k (s : X.obj k), s ∈ A.obj k → f.app k s ∈ B.obj k)
    (h₂ : ∀ k (s : X.obj k), s ∈ C.obj k → f.app k s ∈ D.obj k) :
    subcomplexMapAlong f h₁ ≫ SSet.Subcomplex.homOfLE bd =
      SSet.Subcomplex.homOfLE ac ≫ subcomplexMapAlong f h₂ := by
  apply (cancel_mono D.ι).1
  simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι, subcomplexMapAlong_ι,
    SSet.Subcomplex.homOfLE_ι_assoc]

private theorem singularSubcomplex_map_mem {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U : Set X} {V : Set Y} (h : MapsTo f U V) (k) (s : (TopCat.toSSet.obj X).obj k)
    (hs : s ∈ (qD U).obj k) :
    (TopCat.toSSet.map f).app k s ∈ (qD V).obj k := by
  rw [mem_singularSubcomplex] at hs ⊢
  exact fun t ↦ h (hs t)

private def openPairMap {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hu : MapsTo f U U') (hv : MapsTo f V V') :
    qr U V ⟶ qr U' V' := by
  let A := qD U
  let B := qD V
  let A' := qD U'
  let B' := qD V'
  let F := TopCat.toSSet.map f
  let ha := singularSubcomplex_map_mem f hu
  let hb := singularSubcomplex_map_mem f hv
  let hi : ∀ k s, s ∈ (A ⊓ B).obj k → F.app k s ∈ (A' ⊓ B').obj k :=
    fun k s h ↦ ⟨ha k s h.1, hb k s h.2⟩
  let hj : ∀ k s, s ∈ (A ⊔ B).obj k → F.app k s ∈ (A' ⊔ B').obj k :=
    fun k s h ↦ h.elim (fun h' ↦ Or.inl (ha k s h')) (fun h' ↦ Or.inr (hb k s h'))
  let a := qL.map (subcomplexMapAlong F ha)
  let b := qL.map (subcomplexMapAlong F hb)
  let i := qL.map (subcomplexMapAlong F hi)
  let j := qL.map (subcomplexMapAlong F hj)
  refine ⟨i, biprod.map a b, j, ?_, ?_⟩
  · change i ≫ biprod.lift _ (- _) = biprod.lift _ (- _) ≫ biprod.map a b
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
      simp only [i, a, ← Functor.map_comp]
      exact congrArg qL.map (subcomplexMapAlong_square F inf_le_left inf_le_left hi ha)
    · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp]
      simp only [i, b, ← Functor.map_comp]
      rw [subcomplexMapAlong_square F inf_le_right inf_le_right hi hb]
  · change biprod.map a b ≫ biprod.desc _ _ = biprod.desc _ _ ≫ j
    apply biprod.hom_ext'
    · simp only [Category.assoc, biprod.inl_desc, biprod.inl_map_assoc, biprod.inl_desc_assoc]
      simp only [a, j, ← Functor.map_comp]
      exact congrArg qL.map (subcomplexMapAlong_square F le_sup_left le_sup_left ha hj)
    · simp only [Category.assoc, biprod.inr_desc, biprod.inr_map_assoc, biprod.inr_desc_assoc]
      simp only [b, j, ← Functor.map_comp]
      exact congrArg qL.map (subcomplexMapAlong_square F le_sup_right le_sup_right hb hj)

private def openPairConnecting {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    homology (n + 1) X ⟶ homology n (U ∩ V : Set X) :=
  (openPairAmbientIso U V hU hV hUV (n + 1)).inv ≫
    (zs (qD U) (qD V)).δ (n + 1) n rfl ≫
    (zQ U V n).inv

private theorem openPairConnecting_natural {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hu : MapsTo f U U') (hv : MapsTo f V V')
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = univ) (n : ℕ) :
    openPairConnecting U V hU hV hUV n ≫
        (complexHomology n).map (TopCat.ofHom ⟨fun x : (U ∩ V : Set X) ↦
          (⟨f x.val, hu x.property.1, hv x.property.2⟩ : (U' ∩ V' : Set Y)),
          (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) =
      (complexHomology (n + 1)).map f ≫ openPairConnecting U' V' hU' hV' hUV' n := by
  let φ := openPairMap f hu hv
  let E : (qr U V).ShortExact := zs (qD U) (qD V)
  let E' : (qr U' V').ShortExact := zs (qD U') (qD V')
  let A := openPairAmbientIso U V hU hV hUV (n + 1)
  let A' := openPairAmbientIso U' V' hU' hV' hUV' (n + 1)
  let I := zQ U V n
  let I' := zQ U' V' n
  let r : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of (U' ∩ V' : Set Y) :=
    TopCat.ofHom ⟨fun x ↦ ⟨f x.val, hu x.property.1, hv x.property.2⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ha : HomologicalComplex.homologyMap φ.τ₃ (n + 1) ≫ A'.hom =
      A.hom ≫ (complexHomology (n + 1)).map f := by
    change (zU (n + 1)).map (qL.map (subcomplexMapAlong
      (TopCat.toSSet.map f) _)) ≫ (zU (n + 1)).map (qL.map _) =
      (zU (n + 1)).map (qL.map _) ≫
      (zU (n + 1)).map (qL.map (TopCat.toSSet.map f))
    simp only [← Functor.map_comp, subcomplexMapAlong_ι]
  have hi : I.hom ≫ HomologicalComplex.homologyMap φ.τ₁ n = (complexHomology n).map r ≫ I'.hom := by
    change (zU n).map (qL.map (zT U V).hom) ≫
      (zU n).map (qL.map (subcomplexMapAlong (TopCat.toSSet.map f) _)) =
      (zU n).map (qL.map (TopCat.toSSet.map r)) ≫
      (zU n).map (qL.map (zT U' V').hom)
    simp only [← Functor.map_comp]
    apply congrArg (fun k ↦ (zU n).map (qL.map k))
    apply (cancel_mono (qD U' ⊓ qD V').ι).1
    let j := subcomplexMapAlong (TopCat.toSSet.map f)
      (A := qD U ⊓ qD V)
      (B := qD U' ⊓ qD V')
      (fun k s hs ↦ ⟨singularSubcomplex_map_mem f hu k s hs.1, singularSubcomplex_map_mem f hv k s hs.2⟩)
    change ((zT U V).hom ≫ j) ≫
      (qD U' ⊓ qD V').ι =
      (TopCat.toSSet.map r ≫ (zT U' V').hom) ≫
        (qD U' ⊓ qD V').ι
    have hj := subcomplexMapAlong_ι (TopCat.toSSet.map f)
      (A := qD U ⊓ qD V)
      (B := qD U' ⊓ qD V')
      (fun k s hs ↦ ⟨singularSubcomplex_map_mem f hu k s hs.1, singularSubcomplex_map_mem f hv k s hs.2⟩)
    change j ≫ _ = _ at hj
    rw [Category.assoc, hj, ← Category.assoc, openPairIntersectionSSetIso_ι,
      Category.assoc, openPairIntersectionSSetIso_ι, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  change (A.inv ≫ E.δ (n + 1) n rfl ≫ I.inv) ≫ (complexHomology n).map r =
    (complexHomology (n + 1)).map f ≫ A'.inv ≫ E'.δ (n + 1) n rfl ≫ I'.inv
  have hδ : E.δ (n + 1) n rfl ≫ HomologicalComplex.homologyMap φ.τ₁ n =
      HomologicalComplex.homologyMap φ.τ₃ (n + 1) ≫ E'.δ (n + 1) n rfl :=
    HomologicalComplex.HomologySequence.δ_naturality φ E E' (n + 1) n rfl
  have ha' : (A.hom ≫ (complexHomology (n + 1)).map f) ≫ A'.inv =
      HomologicalComplex.homologyMap φ.τ₃ (n + 1) := by
    rw [← ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hi' : I.inv ≫ (complexHomology n).map r ≫ I'.hom =
      HomologicalComplex.homologyMap φ.τ₁ n := by
    rw [← hi, Iso.inv_hom_id_assoc]
  apply (cancel_epi A.hom).1
  apply (cancel_mono I'.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = E.δ (n + 1) n rfl ≫ HomologicalComplex.homologyMap φ.τ₁ n := by
      erw [Category.assoc, hi']
      rfl
    _ = HomologicalComplex.homologyMap φ.τ₃ (n + 1) ≫ E'.δ (n + 1) n rfl := hδ
    _ = _ := by
      rw [← ha']
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end OpenPairNaturality


private abbrev zp := {z : hexagon | ∃ i : qO, qJ i.val z = 0}

private def hexGreenSidesIndex (z : zp) : qO :=
  Classical.choose z.property

private theorem hexGreenSidesIndex_zero (z : zp) :
    qJ (hexGreenSidesIndex z).val z.val = 0 := Classical.choose_spec z.property

private theorem hexGreenSidesIndex_eq (z : zp) {i : qO}
    (hi : qJ i.val z.val = 0) : hexGreenSidesIndex z = i := by
  apply hexBand_unique (P := qW) (fun {_ _} ↦ hexGreenBand_separated)
    (z := z.val) <;>
    rw [zg]
  · rw [hexGreenSidesIndex_zero]
    exact qz
  · rw [hi]
    exact qz

private theorem hexGreenSidesIndex_locallyConstant : IsLocallyConstant hexGreenSidesIndex := by
  apply IsLocallyConstant.iff_isOpen_fiber.2
  intro i
  have h : hexGreenSidesIndex ⁻¹' {i} = Subtype.val ⁻¹' qo i.val := by
    ext z
    change hexGreenSidesIndex z = i ↔ z.val ∈ qo i.val
    have hi : z.val ∈ qo (hexGreenSidesIndex z).val := by
      rw [zg, hexGreenSidesIndex_zero]
      exact qz
    exact ⟨fun e ↦ e ▸ hi, hexBand_unique (P := qW)
      (fun {_ _} ↦ hexGreenBand_separated) hi⟩
  rw [h]
  exact (hexPolygonBand_open _).preimage continuous_subtype_val

private instance : TopologicalSpace qO := ⊥
private instance : DiscreteTopology qO := ⟨rfl⟩

private def hexGreenSidesEquiv : ContinuousMap.HomotopyEquiv zp qO := by
  let f : C(zp, qO) :=
    ⟨hexGreenSidesIndex, hexGreenSidesIndex_locallyConstant.continuous⟩
  let g : C(qO, zp) :=
    ⟨fun i ↦ ⟨qR i.val, i, qv _⟩, continuous_of_discreteTopology⟩
  let C (tz : unitInterval × zp) : hexagon :=
    hexPolygonContract (f tz.2).val tz.1 tz.2.val
  have hC : Continuous C := by
    apply continuous_of_cover_nhds (s := fun i : qO ↦ {tz | f tz.2 = i})
    · intro tz
      exact ⟨f tz.2, ((hexGreenSidesIndex_locallyConstant.comp_continuous continuous_snd).isOpen_fiber
        _).mem_nhds rfl⟩
    · intro i
      apply ((hexPolygonContract_continuous i.val).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn.congr
      intro tz hz
      change f tz.2 = i at hz
      simp only [C, hz, Function.comp_apply]
  have hm (tz : unitInterval × zp) : C tz ∈
      {z : hexagon | ∃ i : qO, qJ i.val z = 0} := by
    refine ⟨f tz.2, ?_⟩
    change qJ (hexGreenSidesIndex tz.2).val (C tz) = 0
    exact (hexPolygonContract_slack _ _ _).trans (by rw [hexGreenSidesIndex_zero, mul_zero])
  have hc : (ContinuousMap.id zp).Homotopy (g.comp f) :=
    ⟨⟨fun tz ↦ ⟨C tz, hm tz⟩, hC.subtype_mk hm⟩,
      fun z ↦ Subtype.ext (hexPolygonContract_zero _ _),
      fun z ↦ Subtype.ext (hexPolygonContract_one _ _)⟩
  have hg : f.comp g = ContinuousMap.id _ := ContinuousMap.ext
    (fun i ↦ hexGreenSidesIndex_eq (g i) (qv i.val))
  exact ⟨f, g, ⟨hc.symm⟩, hg ▸ ContinuousMap.Homotopic.refl _⟩

private def zL : C(zp, ℝ) :=
  ⟨fun z ↦ qA z.val, qA.continuous.comp continuous_subtype_val⟩

private abbrev HexSeam := Doubled zL

private def hexSeamInPants : C(HexSeam, zH) :=
  ⟨fun z ↦ ⟨(z.val.1.val, z.val.2), z.property⟩,
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (qZ zL).continuous).subtype_mk _⟩

private theorem hexSeamInPants_zero (z : HexSeam) : qB (hexSeamInPants z) = 0 :=
  hexGreen_eq_zero.2 (let ⟨i, hi⟩ := z.val.1.property; ⟨i.val, i.property, hi⟩)

private def hexSeamHomeo : HexSeam ≃ₜ {x : zH | qB x = 0} := by
  let g (x : {x : zH | qB x = 0}) : zp :=
    ⟨x.val.val.1, by
      obtain ⟨i, hi, h⟩ := hexGreen_eq_zero.1 x.property
      exact ⟨⟨i, hi⟩, h⟩⟩
  refine ⟨⟨fun z ↦ ⟨hexSeamInPants z, hexSeamInPants_zero z⟩,
    fun x ↦ ⟨(g x, x.val.val.2), x.val.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    hexSeamInPants.continuous.subtype_mk _, ?_⟩
  have hp := continuous_subtype_val.comp
    (continuous_subtype_val : Continuous (Subtype.val :
      {x : zH | qB x = 0} → zH))
  exact (((continuous_fst.comp hp).subtype_mk _).prodMk (continuous_snd.comp hp)).subtype_mk _

private theorem hexRedDeform_preserves_green {i : qd} {z : hexagon}
    (hz : z ∈ qo i.val) (t : unitInterval) {j : qO}
    (hj : qJ j.val z = 0) :
    qJ j.val (zW i.val t z) = 0 := by
  apply hexPolygonDeform_adjacent _ t z hj
  by_contra! h
  exact (qz.trans
    (hexPolygonBand_far (hexRed_ne_green i.property j.property) h.1.symm h.2.symm hz)).ne' hj

private def hexSeamRedBandForget :
    C(qM zL qI, qM qA qI) :=
  ⟨fun z ↦ ⟨z.val.val, z.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private def hexSeamRedBandDeform :
    C(unitInterval × qM zL qI,
      qM zL qI) := by
  let arg : C(unitInterval × qM zL qI,
      unitInterval × qM qA qI) :=
    ⟨fun tz ↦ (tz.1, hexSeamRedBandForget tz.2),
      continuous_fst.prodMk (hexSeamRedBandForget.continuous.comp continuous_snd)⟩
  let D := hexRedBandDeform.comp arg
  have hD (tz : unitInterval × qM zL qI) :
      ∃ j : qO, qJ j.val (D tz).val = 0 := by
    obtain ⟨j, hj⟩ := tz.2.val.property
    exact ⟨j, hexRedDeform_preserves_green (hexRedBandIndex_mem (hexSeamRedBandForget tz.2)) tz.1 hj⟩
  exact ⟨fun tz ↦ ⟨⟨(D tz).val, hD tz⟩, (D tz).property⟩,
    ((continuous_subtype_val.comp D.continuous).subtype_mk hD).subtype_mk _⟩

private theorem hexSeamRedBandDeform_zero (z : qM zL qI) :
    hexSeamRedBandDeform (0,z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : qM qA qI ↦ x.val)
    (hexRedBandDeform_zero (hexSeamRedBandForget z))

private theorem hexSeamRedBandDeform_one (z : qM zL qI) :
    zL (hexSeamRedBandDeform (1,z)).val = 0 :=
  hexRedBandDeform_one (hexSeamRedBandForget z)

private theorem hexSeamRedBandDeform_fix (t : unitInterval)
    (z : qM zL qI) (hz : zL z.val = 0) :
    hexSeamRedBandDeform (t,z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : qM qA qI ↦ x.val)
    (hexRedBandDeform_fix t (hexSeamRedBandForget z) hz)

private abbrev HexSeamUpper := zB zL qI
private abbrev HexSeamLower := zK zL qI
private abbrev HexSeamOverlap := HexSeamUpper ∩ HexSeamLower
private abbrev HexCorners := {z : zp | zL z = 0}

private def hexSeamUpperEquiv : ContinuousMap.HomotopyEquiv HexSeamUpper zp :=
  doubleEnlargedUpperEquiv zL (fun z ↦ zR z.val) qz
    hexSeamRedBandDeform hexSeamRedBandDeform_zero hexSeamRedBandDeform_one hexSeamRedBandDeform_fix

private def hexSeamLowerEquiv : ContinuousMap.HomotopyEquiv HexSeamLower zp :=
  (doubleEnlargedSwap zL qI).toHomotopyEquiv.trans hexSeamUpperEquiv

private def hexSeamOverlapEquiv : ContinuousMap.HomotopyEquiv HexSeamOverlap HexCorners :=
  doubleEnlargedOverlapEquiv zL (fun z ↦ zR z.val) qz
    hexSeamRedBandDeform hexSeamRedBandDeform_zero hexSeamRedBandDeform_one hexSeamRedBandDeform_fix


private theorem hexPolygonVertex_next_face (i : Fin 6) :
    qJ (hexNext i) (qR i) = 0 := by
  rw [← zb, qR, qH.apply_symm_apply]
  exact hexVertex_next i

private theorem hexPolygonVertex_unique (i : Fin 6) (z : hexagon)
    (hi : qJ i z = 0) (hj : qJ (hexNext i) z = 0) :
    z = qR i := by
  rw [← zb] at hi hj
  apply qH.injective
  rw [qR, qH.apply_symm_apply]
  apply Subtype.ext
  change (qH z).val = zd i
  apply Prod.ext <;> fin_cases i <;>
    norm_num [hexNext, zd, qK, hexSign, qu, qi,
      Fin.val_add] at hi hj ⊢ <;> linarith

private def hexCorner (i : Fin 6) : HexCorners := by
  have hg : ∃ j : qO, qJ j.val (qR i) = 0 := by
    by_cases h : qW i
    · exact ⟨⟨i, h⟩, qv i⟩
    · have hn : qW (hexNext i) := by
        fin_cases i <;> simp_all [qW, hexNext, Fin.ext_iff, Fin.val_add]
      exact ⟨⟨hexNext i, hn⟩, hexPolygonVertex_next_face i⟩
  refine ⟨⟨qR i, hg⟩, zk.2 ?_⟩
  by_cases h : qp i
  · exact ⟨i, h, qv i⟩
  · have hn : qp (hexNext i) := by
      fin_cases i <;> simp_all [qp, hexNext, Fin.ext_iff, Fin.val_add]
    exact ⟨hexNext i, hn, hexPolygonVertex_next_face i⟩

private theorem hexCorner_injective : Function.Injective hexCorner := by
  intro i j h
  have he := congrArg (fun z : HexCorners ↦ (qH z.val.val).val) h
  change (qH (qR i)).val =
    (qH (qR j)).val at he
  simp only [qR, qH.apply_symm_apply] at he
  change zd i = zd j at he
  have hx := congrArg Prod.fst he
  fin_cases i <;> fin_cases j <;> norm_num [zd] at hx <;> rfl

private theorem hexCorner_surjective : Function.Surjective hexCorner := by
  intro z
  obtain ⟨g, hg⟩ := z.val.property
  have hz : qA z.val.val = 0 := z.property
  obtain ⟨r, hr, hzr⟩ := zk.1 hz
  have he : g.val ≠ r := by
    intro h
    have h' : qW r := h ▸ g.property
    rcases hr with rfl | rfl | rfl <;>
      rcases h' with h' | h' | h' <;> (revert h'; decide)
  by_cases hp : hexPrev g.val = r
  · have hn : hexNext r = g.val := by
      rw [← hp]
      change g.val + 5 + 1 = g.val
      rw [add_assoc]
      exact add_zero _
    refine ⟨r, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (hexPolygonVertex_unique r z.val.val hzr (hn.symm ▸ hg)).symm
  · by_cases hn : hexNext g.val = r
    · refine ⟨g.val, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact (hexPolygonVertex_unique g.val z.val.val hg (hn.symm ▸ hzr)).symm
    · have hb := hexLinearSlack_far he hp hn (qH z.val.val)
      rw [zb, zb, hg, hzr] at hb
      linarith

private def hexCornerEquiv : Fin 6 ≃ HexCorners :=
  Equiv.ofBijective hexCorner ⟨hexCorner_injective, hexCorner_surjective⟩

private instance : Finite HexCorners := Finite.of_surjective hexCorner hexCorner_surjective

private theorem hexSeamOverlap_finrank_zero : Module.finrank ℂ (homology 0 HexSeamOverlap) = 6 := by
  let e := zerothHomotopyEquivDiscrete HexCorners
  letI : Fintype HexCorners := Fintype.ofFinite _
  letI : Fintype (ZerothHomotopy HexCorners) := Fintype.ofEquiv _ e.symm
  calc
    _ = Module.finrank ℂ (homology 0 HexCorners) :=
      (qU hexSeamOverlapEquiv 0).toLinearEquiv.finrank_eq
    _ = Fintype.card (ZerothHomotopy HexCorners) := complexHomologyZero_finrank (TopCat.of HexCorners)
    _ = Fintype.card HexCorners := Fintype.card_congr e
    _ = 6 := (Fintype.card_congr hexCornerEquiv).symm.trans (Fintype.card_fin 6)

open CategoryTheory.Limits in
private theorem hexGreenSides_isZero_first : IsZero (homology 1 zp) :=
  IsZero.of_iso
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℂ)
      1 qF (TopCat.of qO) (by omega))
    (qU hexGreenSidesEquiv 1)


section ClosedDoubleHomology

open CategoryTheory.Limits

private theorem openPairConnecting_range {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    (openPairConnecting U V hU hV hUV n).hom.range =
      (biprod.lift
        ((complexHomology n).map (zI (U := U ∩ V) (V := U) inter_subset_left))
        (- (complexHomology n).map (zI (U := U ∩ V) (V := V) inter_subset_right))).hom.ker := by
  let A := openPairAmbientIso U V hU hV hUV (n + 1)
  let I := zQ U V n
  let M := zm U V n
  let E : (qr U V).ShortExact := zs (qD U) (qD V)
  let δ := E.δ (n + 1) n rfl
  let f := HomologicalComplex.homologyMap (qr U V).f n
  let L := biprod.lift
    ((complexHomology n).map (zI (U := U ∩ V) (V := U) inter_subset_left))
    (- (complexHomology n).map (zI (U := U ∩ V) (V := V) inter_subset_right))
  have eq : I.hom ≫ f = L ≫ M.hom := openPair_f_comparison U V n
  have he : δ.hom.range = f.hom.ker :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (E.homology_exact₁ (n + 1) n rfl)
  have hz (x : homology n (U ∩ V : Set X)) : I.hom x ∈ δ.hom.range ↔ L.hom x = 0 := by
    rw [he]
    change f.hom (I.hom x) = 0 ↔ L.hom x = 0
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) x
    change f.hom (I.hom x) = M.hom.hom (L.hom x) at h
    rw [h]
    exact ⟨fun h₀ ↦ M.toLinearEquiv.injective (h₀.trans (map_zero M.toLinearEquiv).symm),
      fun h₀ ↦ h₀ ▸ map_zero M.hom.hom⟩
  ext x
  change x ∈ (A.inv ≫ δ ≫ I.inv).hom.range ↔ L.hom x = 0
  rw [← hz]
  change (∃ z, I.inv (δ (A.inv z)) = x) ↔ (∃ w, δ w = I.hom x)
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨A.inv z, (I.toLinearEquiv.apply_symm_apply _).symm⟩
  · rintro ⟨w, hw⟩
    refine ⟨A.hom w, ?_⟩
    change I.toLinearEquiv.symm (δ (A.toLinearEquiv.symm (A.toLinearEquiv w))) = x
    rw [A.toLinearEquiv.symm_apply_apply]
    erw [hw]
    exact I.toLinearEquiv.symm_apply_apply x

private theorem openPairConnecting_mono {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ)
    (hu : IsZero (homology (n + 1) U)) (hv : IsZero (homology (n + 1) V)) :
    Mono (openPairConnecting U V hU hV hUV n) := by
  have h : IsZero ((qr U V).X₂.homology (n + 1)) :=
    IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨hu, hv⟩)
      (zm U V (n + 1)).symm
  let E : (qr U V).ShortExact := zs (qD U) (qD V)
  letI := E.mono_δ (n + 1) n rfl h
  change Mono ((openPairAmbientIso U V hU hV hUV (n + 1)).inv ≫
    E.δ (n + 1) n rfl ≫ (zQ U V n).inv)
  infer_instance

private theorem openPairConnecting_range_fold {X Y : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) (r : X ⟶ Y)
    (hu : IsIso ((complexHomology n).map (qS U ≫ r)))
    (hv : IsIso ((complexHomology n).map (qS V ≫ r))) :
    (openPairConnecting U V hU hV hUV n).hom.range =
      ((complexHomology n).map (qS (U ∩ V) ≫ r)).hom.ker := by
  let H := complexHomology n
  let iu := zI (U := U ∩ V) (V := U) inter_subset_left
  let iv := zI (U := U ∩ V) (V := V) inter_subset_right
  let i := qS (U ∩ V)
  let u := qS U ≫ r
  let v := qS V ≫ r
  let L := biprod.lift (H.map iu) (- H.map iv)
  have eu : i ≫ r = iu ≫ u := rfl
  have ev : i ≫ r = iv ≫ v := rfl
  change IsIso (H.map u) at hu
  change IsIso (H.map v) at hv
  have hu' : Function.Injective (H.map u).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hv' : Function.Injective (H.map v).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [openPairConnecting_range]
  ext x
  change L.hom x = 0 ↔ (H.map (i ≫ r)).hom x = 0
  have hfu : (H.map u).hom ((H.map iu).hom x) = (H.map (i ≫ r)).hom x := by
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((congrArg H.map eu).trans (H.map_comp iu u))) x).symm
  have hfv : (H.map v).hom ((H.map iv).hom x) = (H.map (i ≫ r)).hom x := by
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((congrArg H.map ev).trans (H.map_comp iv v))) x).symm
  have hfst : (biprod.fst : _ ⊞ _ ⟶ H.obj (TopCat.of U)).hom (L.hom x) = (H.map iu).hom x := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (biprod.lift_fst (H.map iu) (- H.map iv))) x
  have hsnd : (biprod.snd : _ ⊞ _ ⟶ H.obj (TopCat.of V)).hom (L.hom x) = -(H.map iv).hom x := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (biprod.lift_snd (H.map iu) (- H.map iv))) x
  constructor
  · intro hx
    rw [hx, map_zero] at hfst
    rw [← hfu, ← hfst, map_zero]
  · intro hx
    have hu₀ : (H.map iu).hom x = 0 := hu' (hfu.trans (hx.trans (map_zero _).symm))
    have hv₀ : (H.map iv).hom x = 0 := hv' (hfv.trans (hx.trans (map_zero _).symm))
    apply (ModuleCat.biprodIsoProd (H.obj (TopCat.of U)) (H.obj (TopCat.of V))).toLinearEquiv.injective
    apply Prod.ext
    · exact hfst.trans (hu₀.trans (by simp))
    · exact hsnd.trans (by simp [hv₀])

private theorem openPair_finrank_succ_of_fold {X Y : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) (r : X ⟶ Y)
    (hu : IsIso ((complexHomology n).map (qS U ≫ r)))
    (hv : IsIso ((complexHomology n).map (qS V ≫ r)))
    (h₂u : IsZero (homology (n + 1) U)) (h₂v : IsZero (homology (n + 1) V))
    [FiniteDimensional ℂ (homology n (U ∩ V : Set X))] :
    Module.finrank ℂ (homology (n + 1) X) +
        Module.finrank ℂ ((complexHomology n).map (qS (U ∩ V) ≫ r)).hom.range =
      Module.finrank ℂ (homology n (U ∩ V : Set X)) := by
  let δ := openPairConnecting U V hU hV hUV n
  let l := ((complexHomology n).map (qS (U ∩ V) ≫ r)).hom
  have hinj := (ModuleCat.mono_iff_injective δ).1
    (openPairConnecting_mono U V hU hV hUV n h₂u h₂v)
  have hl := (LinearEquiv.ofInjective δ.hom hinj).finrank_eq
  change Module.finrank ℂ (homology (n + 1) X) = Module.finrank ℂ δ.hom.range at hl
  rw [openPairConnecting_range_fold U V hU hV hUV n r hu hv] at hl
  rw [hl, add_comm]
  exact l.finrank_range_add_finrank_ker


open scoped Simplicial in
private def zerothPointHom (X : TopCat.{u}) (x : X) : qF ⟶ homology 0 X :=
  let A := TopCat.toSSet.obj X
  (A.chainComplex qF).liftCycles
    (A.ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)) 0 (by simp) (by simp) ≫
    (A.chainComplex qF).homologyπ 0

private def zerothPoint (X : TopCat.{u}) (x : X) : homology 0 X :=
  (zerothPointHom X x).hom (ULift.up 1)

open scoped Simplicial in
private theorem zerothPointHom_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    zerothPointHom X x ≫ (complexHomology 0).map f = zerothPointHom Y (f x) := by
  change zerothPointHom X x ≫
    HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) qF) 0 = _
  dsimp only [zerothPointHom]
  erw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc, SSet.ι_chainComplexMap_f]
  rfl

private theorem zerothPoint_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    ((complexHomology 0).map f).hom (zerothPoint X x) = zerothPoint Y (f x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (zerothPointHom_natural f x)) (ULift.up 1)

open scoped Simplicial in
private theorem zerothPoint_finsupp (X : TopCat.{u}) (x : X) :
    (complexHomologyZeroFinsuppIso X).hom.hom (zerothPoint X x) =
      Finsupp.single (ZerothHomotopy.mk x) (ULift.up 1) := by
  let a := coproductIsCoproduct (fun _ : ZerothHomotopy X ↦ qF)
  let b := ModuleCat.finsuppCoconeIsColimit ℂ (ULift.{u} ℂ) (ZerothHomotopy X)
  have h : zerothPointHom X x ≫ (X.singularHomology₀Iso qF).hom =
      Sigma.ι (fun _ : ZerothHomotopy X ↦ qF) (ZerothHomotopy.mk x) := by
    dsimp only [zerothPointHom, TopCat.singularHomology₀Iso, Iso.trans_hom, Functor.mapIso_hom]
    erw [Category.assoc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc]
    change (Sigma.ι (fun _ : (TopCat.toSSet.obj X).π₀ ↦ qF)
      (SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x))) ≫
      Sigma.map' (g := fun _ : ZerothHomotopy X ↦ qF)
        (TopCat.zerothHomotopyEquiv (X := X)).symm (fun _ ↦ 𝟙 _) = _
    rw [Sigma.ι_comp_map', Category.id_comp, TopCat.zerothHomotopyEquiv_symm_mk, Equiv.apply_symm_apply]
  have he : zerothPointHom X x ≫ (complexHomologyZeroFinsuppIso X).hom =
      ModuleCat.ofHom (Finsupp.lsingle (ZerothHomotopy.mk x)) := by
    change zerothPointHom X x ≫ (X.singularHomology₀Iso qF).hom ≫
      (a.coconePointUniqueUpToIso b).hom = _
    rw [← Category.assoc, h]
    exact a.comp_coconePointUniqueUpToIso_hom b ⟨ZerothHomotopy.mk x⟩
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (ULift.up 1)


private def hexSeamCorner (i : Fin 6) : HexSeamOverlap :=
  hexSeamOverlapEquiv.invFun (hexCorner i)

private abbrev hexSeamFold : TopCat.of HexSeam ⟶ TopCat.of zp :=
  TopCat.ofHom (qP zL)

private abbrev hexSeamOverlapFold : TopCat.of HexSeamOverlap ⟶ TopCat.of zp :=
  qS (X := TopCat.of HexSeam) HexSeamOverlap ≫ hexSeamFold

private theorem hexGreenSides_finrank_zero : Module.finrank ℂ (homology 0 zp) = 3 := by
  let e := zerothHomotopyEquivDiscrete qO
  letI : Finite qO := Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype qO := Fintype.ofFinite _
  letI : Fintype (ZerothHomotopy qO) := Fintype.ofEquiv _ e.symm
  calc
    _ = Module.finrank ℂ (homology 0 qO) :=
      (qU hexGreenSidesEquiv 0).toLinearEquiv.finrank_eq
    _ = Fintype.card (ZerothHomotopy qO) := complexHomologyZero_finrank (TopCat.of qO)
    _ = Fintype.card qO := Fintype.card_congr e
    _ = 3 := (Nat.card_eq_fintype_card (α := qO)).symm.trans hexGreenBandLabel_card

private theorem hexSeamOverlapFold_epi : Epi ((complexHomology 0).map hexSeamOverlapFold) := by
  let s : TopCat.of qO ⟶ TopCat.of HexSeamOverlap :=
    TopCat.ofHom ⟨fun i ↦ hexSeamCorner i.val, continuous_of_discreteTopology⟩
  let j := TopCat.ofHom hexGreenSidesEquiv.toFun
  have he : s ≫ hexSeamOverlapFold ≫ j = 𝟙 _ := by
    apply TopCat.ext
    intro i
    change hexGreenSidesIndex (hexCorner i.val).val = i
    exact hexGreenSidesIndex_eq _ (qv i.val)
  let H := complexHomology 0
  have hH : H.map s ≫ (H.map hexSeamOverlapFold ≫ H.map j) = 𝟙 _ := by
    rw [← H.map_comp hexSeamOverlapFold j, ← H.map_comp s, he, H.map_id]
  letI : Epi (H.map hexSeamOverlapFold ≫ H.map j) := epi_of_epi_fac hH
  letI : IsIso (H.map j) := inferInstanceAs (IsIso (qU hexGreenSidesEquiv 0).hom)
  exact (epi_comp_iff_of_isIso (H.map hexSeamOverlapFold) (H.map j)).1 inferInstance

set_option maxHeartbeats 1000000 in
private theorem hexSeam_finrank_first : Module.finrank ℂ (homology 1 HexSeam) = 3 := by
  have hc := doubleEnlarged_cover zL qz
  let eu := qU hexSeamUpperEquiv
  let ev := qU hexSeamLowerEquiv
  have hu : IsIso ((complexHomology 0).map (qS (X := TopCat.of HexSeam) HexSeamUpper ≫ hexSeamFold)) :=
    inferInstanceAs (IsIso (eu 0).hom)
  have hv : IsIso ((complexHomology 0).map (qS (X := TopCat.of HexSeam) HexSeamLower ≫ hexSeamFold)) :=
    inferInstanceAs (IsIso (ev 0).hom)
  letI : FiniteDimensional ℂ (homology 0 HexSeamOverlap) :=
    Module.finite_of_finrank_pos (by rw [hexSeamOverlap_finrank_zero]; decide)
  have h := openPair_finrank_succ_of_fold (X := TopCat.of HexSeam) HexSeamUpper HexSeamLower hc.1 hc.2.1 hc.2.2
    0 hexSeamFold hu hv (IsZero.of_iso hexGreenSides_isZero_first (eu 1))
    (IsZero.of_iso hexGreenSides_isZero_first (ev 1))
  have hr := LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 hexSeamOverlapFold_epi)
  change Module.finrank ℂ (homology 1 HexSeam) +
    Module.finrank ℂ ((complexHomology 0).map hexSeamOverlapFold).hom.range =
    Module.finrank ℂ (homology 0 HexSeamOverlap) at h
  rw [hr, finrank_top, hexGreenSides_finrank_zero, hexSeamOverlap_finrank_zero] at h
  omega


private theorem exact_finrank_middle
    {S : ShortComplex (ModuleCat.{u} ℂ)} (hs : S.Exact)
    [FiniteDimensional ℂ S.X₁] [FiniteDimensional ℂ S.X₃] :
    Module.finrank ℂ S.X₂ =
      Module.finrank ℂ S.f.hom.range + Module.finrank ℂ S.g.hom.range := by
  have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 hs
  letI : FiniteDimensional ℂ S.g.hom.ker := he ▸ inferInstance
  have h := congrArg Cardinal.toNat (S.g.hom.rank_range_add_rank_ker)
  rw [Cardinal.toNat_add (Module.rank_lt_aleph0 ℂ _) (Module.rank_lt_aleph0 ℂ _)] at h
  change Module.finrank ℂ S.g.hom.range + Module.finrank ℂ S.g.hom.ker =
    Module.finrank ℂ S.X₂ at h
  rw [← he, add_comm] at h
  exact h.symm

private theorem openPair_kernel_zero_finrank {X : TopCat.{u}} (U V : Set X)
    [IsIso ((TopCat.of U).singularHomology₀ε qF.{u})]
    [IsIso ((TopCat.of V).singularHomology₀ε qF.{u})]
    (x : (U ∩ V : Set X)) (hA : Module.finrank ℂ (homology 0 (U ∩ V : Set X)) = 3) :
    Module.finrank ℂ (HomologicalComplex.homologyMap (qr U V).f 0).hom.ker =
      2 := by
  let A := TopCat.of (U ∩ V : Set X)
  let S := qr U V
  let e := zQ U V 0
  let m := zm U V 0
  let a := A.singularHomology₀ε qF
  let au := (TopCat.of U).singularHomology₀ε qF
  let av := (TopCat.of V).singularHomology₀ε qF
  let fu := zI (U := U ∩ V) (V := U) inter_subset_left
  let fv := zI (U := U ∩ V) (V := V) inter_subset_right
  let j := biprod.lift (inv au) (- inv av)
  have hu : (complexHomology 0).map fu = a ≫ inv au := by
    have h : (complexHomology 0).map fu ≫ au = a := zF fu
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hv : (complexHomology 0).map fv = a ≫ inv av := by
    have h : (complexHomology 0).map fv ≫ av = a := zF fv
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let f := HomologicalComplex.homologyMap S.f 0
  have hj : e.hom ≫ f = a ≫ j ≫ m.hom := by
    calc
      _ = biprod.lift ((complexHomology 0).map fu) (- (complexHomology 0).map fv) ≫ m.hom :=
        openPair_f_comparison U V 0
      _ = _ := by
        rw [hu, hv, ← Category.assoc]
        congr 1
        apply biprod.hom_ext
        · simp [j]
        · simp [j, Preadditive.comp_neg]
  letI : Mono j := mono_of_mono_fac (biprod.lift_fst (inv au) (- inv av))
  have hc := congrArg ModuleCat.Hom.hom hj
  change f.hom.comp e.hom.hom = (j ≫ m.hom).hom.comp a.hom at hc
  have hcomp : (f.hom.comp e.hom.hom).ker = a.hom.ker := by
    rw [hc, LinearMap.ker_comp_of_ker_eq_bot]
    exact LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective (j ≫ m.hom)).1 inferInstance)
  have hmap : a.hom.ker.map (e.toLinearEquiv : _ →ₗ[ℂ] _) = f.hom.ker := by
    rw [← hcomp]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨e.toLinearEquiv.symm y, by
        change f.hom (e.toLinearEquiv (e.toLinearEquiv.symm y)) = 0
        simpa only [LinearEquiv.apply_symm_apply] using (LinearMap.mem_ker.1 hy),
        e.toLinearEquiv.apply_symm_apply y⟩
  let k := e.toLinearEquiv.ofSubmodules a.hom.ker f.hom.ker hmap
  have hA' : Module.finrank ℂ (homology 0 A) = 3 := hA
  letI : FiniteDimensional ℂ (homology 0 A) := Module.finite_of_finrank_pos (by rw [hA']; decide)
  have hl := a.hom.finrank_range_add_finrank_ker
  have ha : Epi a := complexHomologyZero_augmentation_epi x
  have htop := LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective a).1 ha)
  rw [htop, finrank_top, finrank_ulift, Module.finrank_self] at hl
  change 1 + Module.finrank ℂ a.hom.ker = Module.finrank ℂ (homology 0 A) at hl
  rw [hA'] at hl
  change Module.finrank ℂ f.hom.ker = 2
  rw [← k.finrank_eq]
  exact Nat.add_left_cancel (show 1 + Module.finrank ℂ a.hom.ker = 1 + 2 from hl)

private theorem openPair_first_finrank_lower {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [IsIso ((TopCat.of U).singularHomology₀ε qF.{u})]
    [IsIso ((TopCat.of V).singularHomology₀ε qF.{u})]
    [FiniteDimensional ℂ (homology 1 U)] [FiniteDimensional ℂ (homology 1 V)]
    (x : (U ∩ V : Set X)) (hA : Module.finrank ℂ (homology 0 (U ∩ V : Set X)) = 3)
    (hm : Mono ((complexHomology 1).map (qS U))) :
    Module.finrank ℂ (homology 1 U) + 2 ≤ Module.finrank ℂ (homology 1 X) := by
  let S := qr U V
  let hS : S.ShortExact := zs (qD U) (qD V)
  let f := HomologicalComplex.homologyMap S.f 0
  let g := HomologicalComplex.homologyMap S.g 1
  let δ := hS.δ 1 0 rfl
  letI : FiniteDimensional ℂ (homology 0 (U ∩ V : Set X)) := Module.finite_of_finrank_pos (by omega)
  letI : FiniteDimensional ℂ (S.X₁.homology 0) :=
    Module.Finite.equiv (zQ U V 0).toLinearEquiv
  letI : FiniteDimensional ℂ (S.X₂.homology 1) :=
    Module.Finite.equiv ((ModuleCat.biprodIsoProd (homology 1 U) (homology 1 V)).symm ≪≫
      zm U V 1).toLinearEquiv
  have hk := openPair_kernel_zero_finrank U V x hA
  have hr : δ.hom.range = f.hom.ker :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (hS.homology_exact₁ 1 0 rfl)
  have he : Module.finrank ℂ (S.X₃.homology 1) =
      Module.finrank ℂ g.hom.range + Module.finrank ℂ δ.hom.range :=
    @exact_finrank_middle _ (hS.homology_exact₃ 1 0 rfl)
      (inferInstanceAs (FiniteDimensional ℂ (S.X₂.homology 1)))
      (inferInstanceAs (FiniteDimensional ℂ (S.X₁.homology 0)))
  have hδ : Module.finrank ℂ δ.hom.range = 2 :=
    (congrArg (fun p : Submodule ℂ (S.X₁.homology 0) ↦ Module.finrank ℂ p) hr).trans hk
  rw [hδ] at he
  let b := openPairAmbientIso U V hU hV hUV 1
  let i : homology 1 U ⟶ S.X₂.homology 1 := biprod.inl ≫ (zm U V 1).hom
  have hi : (i ≫ g) ≫ b.hom = (complexHomology 1).map (qS U) := by
    change (biprod.inl ≫ (zm U V 1).hom) ≫
      (zU 1).map (qr U V).g ≫
      (openPairAmbientIso U V hU hV hUV 1).hom = _
    simp only [Category.assoc]
    rw [openPairMiddleIso_comp_g U V hU hV hUV 1, biprod.inl_desc]
  letI : Mono ((complexHomology 1).map (qS U)) := hm
  have hai := (ModuleCat.mono_iff_injective _).1 (mono_of_mono_fac hi)
  let l : homology 1 U →ₗ[ℂ] g.hom.range :=
    (i ≫ g).hom.codRestrict _ (fun z ↦ ⟨i z, rfl⟩)
  have hl := LinearMap.finrank_le_finrank_of_injective (f := l)
    (fun z y h ↦ hai (congrArg Subtype.val h))
  rw [← b.toLinearEquiv.finrank_eq, he]
  omega

private theorem openPair_first_finrank_lower_of_fold {X Y : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [PathConnectedSpace Y] (r : X ⟶ Y)
    (eU : ContinuousMap.HomotopyEquiv U Y) (eV : ContinuousMap.HomotopyEquiv V Y)
    (hu : qS U ≫ r = TopCat.ofHom eU.toFun)
    (hv : qS V ≫ r = TopCat.ofHom eV.toFun)
    (hposU : 0 < Module.finrank ℂ (homology 1 U))
    (hposV : 0 < Module.finrank ℂ (homology 1 V))
    (x : (U ∩ V : Set X)) (hA : Module.finrank ℂ (homology 0 (U ∩ V : Set X)) = 3) :
    Module.finrank ℂ (homology 1 U) + 2 ≤ Module.finrank ℂ (homology 1 X) := by
  have hU' (n : ℕ) : (complexHomology n).map (qS U ≫ r) =
      (qU eU n).hom := congrArg (complexHomology n).map hu
  have hV' (n : ℕ) : (complexHomology n).map (qS V ≫ r) =
      (qU eV n).hom := congrArg (complexHomology n).map hv
  letI : IsIso ((TopCat.of U).singularHomology₀ε qF.{u}) := by
    rw [← zF (qS U ≫ r), hU' 0]
    infer_instance
  letI : IsIso ((TopCat.of V).singularHomology₀ε qF.{u}) := by
    rw [← zF (qS V ≫ r), hV' 0]
    infer_instance
  letI : FiniteDimensional ℂ (homology 1 U) := Module.finite_of_finrank_pos hposU
  letI : FiniteDimensional ℂ (homology 1 V) := Module.finite_of_finrank_pos hposV
  haveI : IsIso ((complexHomology 1).map (qS U ≫ r)) := by
    rw [hU' 1]
    infer_instance
  have hm : Mono ((complexHomology 1).map (qS U)) :=
    mono_of_mono_fac ((complexHomology 1).map_comp (qS U) r).symm
  exact openPair_first_finrank_lower U V hU hV hUV x hA hm

private theorem hexSurface_finrank_first_lower : 4 ≤ Module.finrank ℂ (homology 1 HexSurface) := by
  have hc := doubleEnlarged_cover qB qz
  have hposU : 0 < Module.finrank ℂ (homology 1 HexSurfaceUpper) := by
    rw [hexSurfaceUpper_finrank_first]
    decide
  have hposV : 0 < Module.finrank ℂ (homology 1 HexSurfaceLower) := by
    rw [hexSurfaceLower_finrank_first]
    decide
  have h := openPair_first_finrank_lower_of_fold
    (X := TopCat.of HexSurface) (Y := TopCat.of zH) HexSurfaceUpper HexSurfaceLower
    hc.1 hc.2.1 hc.2.2 (TopCat.ofHom (qP qB))
    hexSurfaceUpperEquiv hexSurfaceLowerEquiv rfl rfl hposU hposV
    (hexSurfaceOverlapVertex ⟨1, Or.inl rfl⟩) hexSurfaceOverlap_finrank_zero
  change Module.finrank ℂ (homology 1 HexSurfaceUpper) + 2 ≤ _ at h
  rw [hexSurfaceUpper_finrank_first] at h
  exact h

private abbrev HexPantsUpper := zB qA qI
private abbrev HexPantsLower := zK qA qI

private abbrev hexSeamIncl : TopCat.of HexSeam ⟶ TopCat.of zH :=
  TopCat.ofHom hexSeamInPants

private def hexSeamOverlapInPants : TopCat.of HexSeamOverlap ⟶ TopCat.of zV :=
  TopCat.ofHom ⟨fun z ↦ ⟨hexSeamInPants z.val, z.property⟩,
    (hexSeamInPants.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def hexPantsConnecting : homology 1 zH ⟶ homology 0 zV :=
  let hc := doubleEnlarged_cover qA qz
  openPairConnecting (X := TopCat.of zH) HexPantsUpper HexPantsLower hc.1 hc.2.1 hc.2.2 0

private def hexPantsRedIndex : TopCat.of zV ⟶ TopCat.of qd :=
  TopCat.ofHom hexPantsOverlapEquiv.toFun

private theorem hexSeamCorner_redIndex (i : Fin 6) (r : qd)
    (hz : qJ r.val (qR i) = 0) :
    hexPantsRedIndex (hexSeamOverlapInPants (hexSeamCorner i)) = r := by
  apply hexRedBandIndex_eq
  change qR i ∈ qo r.val
  rw [zg, hz]
  exact qz

private abbrev hexCuffMap := ((complexHomology 1).map hexSeamIncl).hom

set_option maxHeartbeats 1000000 in
private theorem hexCuff_difference (i j : Fin 6) (g : qO) (r s : qd)
    (hig : qJ g.val (qR i) = 0)
    (hjg : qJ g.val (qR j) = 0)
    (hir : qJ r.val (qR i) = 0)
    (hjs : qJ s.val (qR j) = 0) :
    ∃ w : hexCuffMap.range,
      ((complexHomology 0).map hexPantsRedIndex).hom (hexPantsConnecting.hom w.val) =
        zerothPoint (TopCat.of qd) r - zerothPoint (TopCat.of qd) s := by
  let hc := doubleEnlarged_cover zL qz
  let hp := doubleEnlarged_cover qA qz
  let δ := openPairConnecting (X := TopCat.of HexSeam) HexSeamUpper HexSeamLower hc.1 hc.2.1 hc.2.2 0
  let eu := qU hexSeamUpperEquiv
  let ev := qU hexSeamLowerEquiv
  have hu : IsIso ((complexHomology 0).map (qS (X := TopCat.of HexSeam) HexSeamUpper ≫ hexSeamFold)) :=
    inferInstanceAs (IsIso (eu 0).hom)
  have hv : IsIso ((complexHomology 0).map (qS (X := TopCat.of HexSeam) HexSeamLower ≫ hexSeamFold)) :=
    inferInstanceAs (IsIso (ev 0).hom)
  have hz : zerothPoint (TopCat.of HexSeamOverlap) (hexSeamCorner i) -
      zerothPoint (TopCat.of HexSeamOverlap) (hexSeamCorner j) ∈ δ.hom.range := by
    change _ ∈ (openPairConnecting (X := TopCat.of HexSeam) HexSeamUpper HexSeamLower hc.1 hc.2.1 hc.2.2 0).hom.range
    rw [openPairConnecting_range_fold _ _ _ _ _ 0 hexSeamFold hu hv, LinearMap.mem_ker]
    change ((complexHomology 0).map hexSeamOverlapFold).hom (_ - _) = 0
    rw [map_sub, zerothPoint_natural, zerothPoint_natural, sub_eq_zero]
    apply (qU hexGreenSidesEquiv 0).toLinearEquiv.injective
    change ((complexHomology 0).map (TopCat.ofHom hexGreenSidesEquiv.toFun)).hom _ =
      ((complexHomology 0).map (TopCat.ofHom hexGreenSidesEquiv.toFun)).hom _
    rw [zerothPoint_natural, zerothPoint_natural]
    have hi : hexGreenSidesEquiv.toFun (hexSeamOverlapFold (hexSeamCorner i)) = g :=
      hexGreenSidesIndex_eq _ hig
    have hj : hexGreenSidesEquiv.toFun (hexSeamOverlapFold (hexSeamCorner j)) = g :=
      hexGreenSidesIndex_eq _ hjg
    exact congrArg (zerothPoint (TopCat.of qO)) (hi.trans hj.symm)
  obtain ⟨w, hw⟩ := hz
  have hn : δ ≫ (complexHomology 0).map hexSeamOverlapInPants =
      (complexHomology 1).map hexSeamIncl ≫ hexPantsConnecting :=
    openPairConnecting_natural hexSeamIncl (U := HexSeamUpper) (V := HexSeamLower)
      (U' := HexPantsUpper) (V' := HexPantsLower) (fun _ h ↦ h) (fun _ h ↦ h)
      hc.1 hc.2.1 hc.2.2 hp.1 hp.2.1 hp.2.2 0
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hn) w
  change ((complexHomology 0).map hexSeamOverlapInPants).hom (δ.hom w) =
    hexPantsConnecting.hom (hexCuffMap w) at he
  refine ⟨⟨hexCuffMap w, ⟨w, rfl⟩⟩, ?_⟩
  change ((complexHomology 0).map hexPantsRedIndex).hom (hexPantsConnecting.hom (hexCuffMap w)) = _
  rw [← he, hw, map_sub, map_sub, zerothPoint_natural, zerothPoint_natural,
    zerothPoint_natural, zerothPoint_natural, hexSeamCorner_redIndex i r hir, hexSeamCorner_redIndex j s hjs]

set_option maxHeartbeats 1000000 in
private theorem hexCuff_finrank_range : Module.finrank ℂ hexCuffMap.range = 2 := by
  let r0 : qd := ⟨0, Or.inl rfl⟩
  let r2 : qd := ⟨2, Or.inr (Or.inl rfl)⟩
  let r4 : qd := ⟨4, Or.inr (Or.inr rfl)⟩
  let g1 : qO := ⟨1, Or.inl rfl⟩
  let g3 : qO := ⟨3, Or.inr (Or.inl rfl)⟩
  let Z := TopCat.of qd
  let E := (complexHomologyZeroFinsuppIso Z).hom.hom
  let c (r : qd) : homology 0 qd →ₗ[ℂ] ℂ :=
    ULift.moduleEquiv.toLinearMap.comp ((Finsupp.lapply (ZerothHomotopy.mk r)).comp E)
  let F := (c r0).prod (c r4)
  let D := ((complexHomology 0).map hexPantsRedIndex).hom.comp
    (hexPantsConnecting.hom.comp hexCuffMap.range.subtype)
  let L := F.comp D
  have hc (r s : qd) : c r (zerothPoint Z s) = @ite ℂ (r = s) (Classical.propDecidable _) 1 0 := by
    change (E (zerothPoint Z s) (ZerothHomotopy.mk r)).down = _
    change ((complexHomologyZeroFinsuppIso Z).hom.hom (zerothPoint Z s)
      (ZerothHomotopy.mk r)).down = _
    rw [zerothPoint_finsupp]
    classical
    by_cases h : r = s
    · subst s
      rw [Finsupp.single_eq_same, if_pos rfl]
    · have hn : ZerothHomotopy.mk s ≠ ZerothHomotopy.mk r :=
        fun e ↦ h ((zerothHomotopyEquivDiscrete qd).symm.injective e).symm
      rw [Finsupp.single_eq_of_ne (Ne.symm hn), if_neg h]
      rfl
  have h02 : r0 ≠ r2 := fun h ↦ (by decide : (0 : Fin 6) ≠ 2) (congrArg Subtype.val h)
  have h04 : r0 ≠ r4 := fun h ↦ (by decide : (0 : Fin 6) ≠ 4) (congrArg Subtype.val h)
  have h42 : r4 ≠ r2 := fun h ↦ (by decide : (4 : Fin 6) ≠ 2) (congrArg Subtype.val h)
  obtain ⟨v, hv⟩ := hexCuff_difference 0 1 g1 r0 r2
    (hexPolygonVertex_next_face 0) (qv 1)
    (qv 0) (hexPolygonVertex_next_face 1)
  obtain ⟨w, hw⟩ := hexCuff_difference 3 2 g3 r4 r2
    (qv 3) (hexPolygonVertex_next_face 2)
    (hexPolygonVertex_next_face 3) (qv 2)
  have hv' : L v = ((1 : ℂ), 0) := by
    change F (D v) = _
    change D v = _ at hv
    rw [hv]
    apply Prod.ext <;>
      change c _ (_ - _) = _ <;>
      rw [map_sub, hc, hc] <;>
      simp only [if_pos rfl, if_neg h02, if_neg h04, if_neg (Ne.symm h04), if_neg h42, sub_zero, if_true]
  have hw' : L w = ((0 : ℂ), 1) := by
    change F (D w) = _
    change D w = _ at hw
    rw [hw]
    apply Prod.ext <;>
      change c _ (_ - _) = _ <;>
      rw [map_sub, hc, hc] <;>
      simp only [if_pos rfl, if_neg h02, if_neg h04, if_neg (Ne.symm h04), if_neg h42, sub_zero, if_true]
  have hsurj : Function.Surjective L := by
    intro q
    refine ⟨q.1 • v + q.2 • w, ?_⟩
    rw [map_add, map_smul, map_smul, hv', hw']
    apply Prod.ext <;> simp [Prod.smul_fst, Prod.smul_snd]
  letI : FiniteDimensional ℂ (homology 1 HexSeam) :=
    Module.finite_of_finrank_pos (by rw [hexSeam_finrank_first]; decide)
  have hlo := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_prod, Module.finrank_self] at hlo
  letI : FiniteDimensional ℂ (homology 1 zH) :=
    Module.finite_of_finrank_pos (by rw [hexPants_finrank_first]; decide)
  have hhi := Submodule.finrank_le (hexCuffMap.range)
  rw [hexPants_finrank_first] at hhi
  omega


set_option maxHeartbeats 1000000 in
private theorem hexSurface_finrank_second : Module.finrank ℂ (homology 2 HexSurface) = 1 := by
  let d := TopCat.ofHom (qP qB)
  let e : ContinuousMap.HomotopyEquiv zO HexSeam :=
    hexSurfaceOverlapEquivSeam.trans hexSeamHomeo.symm.toHomotopyEquiv
  let H := complexHomology 1
  let E := qU e 1
  let p := qS (X := TopCat.of HexSurface) zO ≫ d
  have he : TopCat.ofHom e.invFun ≫ p = hexSeamIncl := rfl
  have hc : hexCuffMap = (H.map p).hom.comp E.inv.hom := by
    exact congrArg ModuleCat.Hom.hom ((congrArg H.map he.symm).trans (H.map_comp _ _))
  have hr : Module.finrank ℂ (H.map p).hom.range = 2 := by
    have h := hexCuff_finrank_range
    have htop : E.inv.hom.range = ⊤ := E.toLinearEquiv.symm.range
    rw [hc, LinearMap.range_comp_of_range_eq_top _ htop] at h
    exact h
  have he' : Module.finrank ℂ (homology 1 zO) = 3 :=
    E.toLinearEquiv.finrank_eq.trans hexSeam_finrank_first
  letI : FiniteDimensional ℂ (homology 1 zO) :=
    Module.finite_of_finrank_pos (by rw [he']; decide)
  have cover := doubleEnlarged_cover qB qz
  have hu : IsIso (H.map (qS (X := TopCat.of HexSurface) HexSurfaceUpper ≫ d)) :=
    inferInstanceAs (IsIso (qU hexSurfaceUpperEquiv 1).hom)
  have hv : IsIso (H.map (qS (X := TopCat.of HexSurface) HexSurfaceLower ≫ d)) :=
    inferInstanceAs (IsIso (qU hexSurfaceLowerEquiv 1).hom)
  have eq := openPair_finrank_succ_of_fold (X := TopCat.of HexSurface) HexSurfaceUpper HexSurfaceLower
    cover.1 cover.2.1 cover.2.2 1 d hu hv hexSurfaceUpper_isZero_second hexSurfaceLower_isZero_second
  change Module.finrank ℂ (homology 2 HexSurface) + Module.finrank ℂ (H.map p).hom.range =
    Module.finrank ℂ (homology 1 zO) at eq
  rw [hr, he'] at eq
  omega


end ClosedDoubleHomology


section CuffCoordinates

private def cuffRadius : ℝ := Real.sqrt 8
private def qw : ℝ := 3 - cuffRadius
private def qf : ℝ := 3 + cuffRadius
private def qG : ℝ := Real.log qf

private theorem cuffRadius_pos : 0 < cuffRadius := Real.sqrt_pos.2 (by norm_num)

private theorem cuffRadius_sq : cuffRadius ^ 2 = 8 := Real.sq_sqrt (by norm_num)

private theorem cuffRight_gt : 1 < qf := by
  unfold qf
  linarith [cuffRadius_pos]

private theorem cuffLeft_mul_right : qw * qf = 1 := by
  unfold qw qf
  nlinarith [cuffRadius_sq]

private theorem cuffLeft_pos : 0 < qw := by
  have h : qw * qf > 0 := by rw [cuffLeft_mul_right]; norm_num
  exact pos_of_mul_pos_left h (lt_trans zero_lt_one cuffRight_gt).le

private theorem cuffLeft_lt : qw < 1 := by
  have hr : qw * 1 < qw * qf := mul_lt_mul_of_pos_left cuffRight_gt cuffLeft_pos
  simpa [cuffLeft_mul_right] using hr

private theorem cuffHalfLength_pos : 0 < qG := Real.log_pos cuffRight_gt

private def cuffComplex (z : Coordinates) : ℂ := ⟨z 0, z 1⟩

private def cuffMobius (z : Coordinates) : ℂ :=
  (cuffComplex z - (qw : ℂ)) / ((qf : ℂ) - cuffComplex z)

private def cuffMobiusInv (w : ℂ) : Coordinates :=
  let z := ((qf : ℂ) * w + (qw : ℂ)) / (1 + w)
  planePoint z.re z.im

private theorem cuffComplex_point (w : ℂ) : cuffComplex (planePoint w.re w.im) = w := by
  exact Complex.ext rfl rfl

private theorem cuffMobius_im (z : Coordinates) :
    (cuffMobius z).im = (2 * cuffRadius * z 1) / qC qf z := by
  unfold cuffMobius
  simp [Complex.div_im, Complex.normSq_apply, cuffComplex, qC, qw, qf]
  ring

private theorem cuffMobius_re (z : Coordinates) :
    (cuffMobius z).re = (8 - qC 3 z) / qC qf z := by
  unfold cuffMobius
  simp [Complex.div_re, Complex.normSq_apply, cuffComplex, qC, qw, qf]
  rw [← add_div]
  congr 1
  · nlinarith [cuffRadius_sq]
  · ring

private theorem cuffMobius_normSq (z : Coordinates) :
    Complex.normSq (cuffMobius z) = qC qw z / qC qf z := by
  unfold cuffMobius
  rw [Complex.normSq_div]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, cuffComplex, qC]
  ring

private theorem cuffMobius_im_pos {z : Coordinates} (hz : 0 < z 1) :
    0 < (cuffMobius z).im := by
  rw [cuffMobius_im]
  exact div_pos (by linarith [mul_pos cuffRadius_pos hz]) (qY _ hz)

private theorem cuffMobiusInv_height {w : ℂ} (hw : 0 < w.im) : 0 < cuffMobiusInv w 1 := by
  have hd : 0 < Complex.normSq (1 + w) := Complex.normSq_pos.mpr (by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith)
  change 0 < (((qf : ℂ) * w + (qw : ℂ)) / (1 + w)).im
  simp only [Complex.div_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.one_im, zero_add, add_zero, zero_mul, Complex.add_re,
    Complex.one_re, Complex.mul_re, mul_zero, sub_zero]
  have ha : 0 < (2 * cuffRadius) * w.im := mul_pos (by positivity [cuffRadius_pos]) hw
  rw [← sub_div, lt_div_iff₀ hd]
  dsimp [qf, qw] at ha ⊢
  nlinarith

private theorem cuffMobius_left_inv {z : Coordinates} (hz : 0 < z 1) :
    cuffMobiusInv (cuffMobius z) = z := by
  have hb : (qf : ℂ) - cuffComplex z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [cuffComplex] at this
    linarith
  have hne : (1 : ℂ) + cuffMobius z ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith [cuffMobius_im_pos hz]
  have he : ((qf : ℂ) * cuffMobius z + (qw : ℂ)) /
      (1 + cuffMobius z) = cuffComplex z := by
    apply (div_eq_iff hne).2
    unfold cuffMobius
    field_simp [hb]
    <;> ring
  unfold cuffMobiusInv
  rw [he]
  exact planePoint_ext rfl rfl

private theorem cuffMobius_right_inv {w : ℂ} (hw : 0 < w.im) :
    cuffMobius (cuffMobiusInv w) = w := by
  have hw' : (1 : ℂ) + w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hz : (qf : ℂ) - cuffComplex (cuffMobiusInv w) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [cuffComplex] at this
    linarith [cuffMobiusInv_height hw]
  unfold cuffMobius
  apply (div_eq_iff hz).2
  simp only [cuffMobiusInv, cuffComplex_point]
  field_simp [hw']
  <;> ring

private def qN (z : Coordinates) : ℝ :=
  Real.log (Complex.normSq (cuffMobius z)) / 2

private def qE (z : Coordinates) : ℝ := (cuffMobius z).re / (cuffMobius z).im

private def cuffParamComplex (t v : ℝ) : ℂ :=
  ⟨Real.exp t * v / Real.sqrt (1 + v ^ 2), Real.exp t / Real.sqrt (1 + v ^ 2)⟩

private def zw (t v : ℝ) : Coordinates := cuffMobiusInv (cuffParamComplex t v)

private theorem cuffParamComplex_im_pos (t v : ℝ) : 0 < (cuffParamComplex t v).im := by
  change 0 < Real.exp t / Real.sqrt (1 + v ^ 2)
  positivity

private theorem cuffParam_height (t v : ℝ) : 0 < zw t v 1 :=
  cuffMobiusInv_height (cuffParamComplex_im_pos t v)

private theorem cuffParamComplex_normSq (t v : ℝ) :
    Complex.normSq (cuffParamComplex t v) = Real.exp t ^ 2 := by
  have hs : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hp : 0 < Real.sqrt (1 + v ^ 2) := by positivity
  rw [Complex.normSq_apply]
  dsimp only [cuffParamComplex]
  field_simp [hp.ne']
  nlinarith [congrArg (fun q : ℝ ↦ Real.exp t ^ 2 * q) hs]

private theorem cuffParam_longitudinal (t v : ℝ) : qN (zw t v) = t := by
  rw [qN, zw, cuffMobius_right_inv (cuffParamComplex_im_pos t v),
    cuffParamComplex_normSq, pow_two, Real.log_mul (Real.exp_pos t).ne' (Real.exp_pos t).ne',
    Real.log_exp]
  ring

private theorem cuffParam_transverse (t v : ℝ) : qE (zw t v) = v := by
  rw [qE, zw, cuffMobius_right_inv (cuffParamComplex_im_pos t v)]
  change (Real.exp t * v / Real.sqrt (1 + v ^ 2)) / (Real.exp t / Real.sqrt (1 + v ^ 2)) = v
  have hp : 0 < Real.sqrt (1 + v ^ 2) := by positivity
  field_simp [(Real.exp_pos t).ne', hp.ne']

private theorem cuffParam_of_coords {z : Coordinates} (hz : 0 < z 1) :
    zw (qN z) (qE z) = z := by
  let w := cuffMobius z
  have hi : 0 < w.im := cuffMobius_im_pos hz
  have hp : 0 < Complex.normSq w := Complex.normSq_pos.mpr (by
    intro h; simpa [h] using hi)
  let t := qN z
  let v := qE z
  have ht : Real.exp t ^ 2 = Complex.normSq w := by
    rw [← Real.exp_nat_mul]
    change Real.exp (2 * t) = _
    rw [show 2 * t = Real.log (Complex.normSq w) by
      dsimp [t, qN, w]; ring, Real.exp_log hp]
  have hv : w.re = v * w.im := by
    change w.re = (w.re / w.im) * w.im
    rw [div_mul_cancel₀ _ hi.ne']
  have hv' : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hs : Real.exp t = w.im * Real.sqrt (1 + v ^ 2) := by
    have hsp : 0 < Real.sqrt (1 + v ^ 2) := by positivity
    have he : Real.exp t ^ 2 = (w.im * Real.sqrt (1 + v ^ 2)) ^ 2 := by
      rw [mul_pow, hv', ht, Complex.normSq_apply, hv]
      ring
    nlinarith [sq_nonneg (Real.exp t - w.im * Real.sqrt (1 + v ^ 2)),
      mul_pos hi hsp, Real.exp_pos t]
  have hw : cuffParamComplex t v = w := by
    have hp' : 0 < Real.sqrt (1 + v ^ 2) := by positivity
    apply Complex.ext <;> dsimp only [cuffParamComplex] <;> rw [hs] <;>
      field_simp [hp'.ne']
    rw [hv]
    ring
  exact (congrArg cuffMobiusInv hw).trans (cuffMobius_left_inv hz)


private theorem cuffTransverse_eq {z : Coordinates} (hz : 0 < z 1) :
    qE z = (8 - qC 3 z) / (2 * cuffRadius * z 1) := by
  unfold qE
  rw [cuffMobius_re, cuffMobius_im]
  have hp := qY qf hz
  have hr := cuffRadius_pos
  field_simp

private theorem cuffTransverse_flip {z : Coordinates} (hz : 0 < z 1) :
    qE (hexFlip 5 z) = -qE z := by
  rw [cuffTransverse_eq (hexFlip_height 5 hz), cuffTransverse_eq hz]
  change (8 - qC 3 (qg 3 8 z)) /
    (2 * cuffRadius * qg 3 8 z 1) = _
  rw [planeCircleSq_flip_same 3 8 hz, planeCircleFlip_one]
  have hd := qY 3 hz
  have hr := cuffRadius_pos
  field_simp
  <;> ring

private theorem cuffTransverse_red {i : Fin 6} (hi : i = 0 ∨ i = 4)
    {z : Coordinates} (hz : 0 < z 1) : qE (hexFlip i z) = qE z := by
  let c := qu i
  have hc : (3 - c) ^ 2 = 8 + 1 := by rcases hi with rfl | rfl <;> norm_num [c, qu]
  have hh : qi i = 1 := by rcases hi with rfl | rfl <;> rfl
  rw [cuffTransverse_eq (hexFlip_height i hz), cuffTransverse_eq hz, hexFlip, hh]
  change (8 - qC 3 (qg c 1 z)) /
    (2 * cuffRadius * qg c 1 z 1) = _
  rw [show 8 - qC 3 (qg c 1 z) =
      (8 - qC 3 z) / qC c z by
    have hc' : (c - 3) ^ 2 = 1 + 8 := by nlinarith [hc]
    have h := planeCircleSq_flip_of_orthogonal hc' hz
    calc
      _ = -(qC 3 (qg c 1 z) - 8) := by ring
      _ = _ := by rw [h]; ring]
  rw [planeCircleFlip_one]
  have hd := qY c hz
  have hr := cuffRadius_pos
  field_simp
  <;> ring

private def zD (z : Coordinates) : ℝ :=
  qC qw z / qC qf z

private theorem cuffDistanceRatio_pos {z : Coordinates} (hz : 0 < z 1) : 0 < zD z :=
  div_pos (qY _ hz) (qY _ hz)

private theorem cuffLongitudinal_eq (z : Coordinates) :
    qN z = Real.log (zD z) / 2 := by
  rw [qN, cuffMobius_normSq]
  rfl

private theorem cuffDistances_left (z : Coordinates) :
    qC qw z - qw ^ 2 * qC qf z =
      (1 - qw ^ 2) * (qC 0 z - 1) := by
  have h := cuffLeft_mul_right
  unfold qC
  linear_combination (2 * qw * z 0 - qw * qf - 1) * h

private theorem cuffDistances_right (z : Coordinates) :
    qC qw z - qf ^ 2 * qC qf z =
      (1 - qf ^ 2) * (qC 6 z - 1) := by
  have hsum : qw + qf = 6 := by unfold qw qf; ring
  have hefor (w : Coordinates) : qC qw (hexMirror w) = qC qf w := by
    unfold qC
    simp [hexMirror]
    linear_combination (qw - qf + 2 * w 0 - 6) * hsum
  have he' : qC qf (hexMirror z) = qC qw z := by
    have h := hefor (hexMirror z)
    rw [hexMirror_involutive z] at h
    exact h.symm
  have h6 : qC 0 (hexMirror z) = qC 6 z := by
    simp [qC, hexMirror]
    ring
  have h := cuffDistances_left (hexMirror z)
  rw [hefor, he', h6] at h
  have hprod : qf ^ 2 * qw ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, cuffLeft_mul_right, one_pow]
  linear_combination -qf ^ 2 * h +
    (-qC qw z + qC 6 z - 1) * hprod

private theorem cuffLog_left : Real.log (qw ^ 2) / 2 = -qG := by
  have he : qw = qf⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (lt_trans zero_lt_one cuffRight_gt).ne').2 cuffLeft_mul_right
  rw [pow_two, Real.log_mul cuffLeft_pos.ne' cuffLeft_pos.ne', he, Real.log_inv, qG]
  ring

private theorem cuffLog_right : Real.log (qf ^ 2) / 2 = qG := by
  have hp : 0 < qf := lt_trans zero_lt_one cuffRight_gt
  rw [pow_two, Real.log_mul hp.ne' hp.ne', qG]
  ring

private theorem cuffLongitudinal_left {z : Coordinates} (hz : 0 < z 1) :
    -qG ≤ qN z ↔ 0 ≤ qJ 0 z := by
  have hp : 0 < 1 - qw ^ 2 := by nlinarith [cuffLeft_pos, cuffLeft_lt]
  have hc : 0 < qw ^ 2 := by positivity [cuffLeft_pos]
  rw [← cuffLog_left, cuffLongitudinal_eq, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    Real.log_le_log_iff hc (cuffDistanceRatio_pos hz), zD,
    le_div_iff₀ (qY _ hz), ← sub_nonneg, cuffDistances_left,
    mul_nonneg_iff_of_pos_left hp]
  simp [qJ, hexSign, qu, qi]

private theorem cuffLongitudinal_right {z : Coordinates} (hz : 0 < z 1) :
    qN z ≤ qG ↔ 0 ≤ qJ 4 z := by
  have hp : 0 < qf ^ 2 - 1 := by nlinarith [cuffRight_gt]
  have hc : 0 < qf ^ 2 := by positivity [cuffRight_gt]
  rw [← cuffLog_right, cuffLongitudinal_eq, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    Real.log_le_log_iff (cuffDistanceRatio_pos hz) hc, zD,
    div_le_iff₀ (qY _ hz), ← sub_nonneg]
  have h := cuffDistances_right z
  have he : qf ^ 2 * qC qf z - qC qw z =
      (qf ^ 2 - 1) * (qC 6 z - 1) := by linarith
  rw [he, mul_nonneg_iff_of_pos_left hp]
  simp [qJ, hexSign, qu, qi]

private theorem cuffLongitudinal_left_eq {z : Coordinates} (hz : 0 < z 1) :
    qN z = -qG ↔ qJ 0 z = 0 := by
  have hp : 0 < 1 - qw ^ 2 := by nlinarith [cuffLeft_pos, cuffLeft_lt]
  have hc : 0 < qw ^ 2 := by positivity [cuffLeft_pos]
  rw [← cuffLog_left, cuffLongitudinal_eq, div_left_inj' (by norm_num : (2 : ℝ) ≠ 0),
    show Real.log (zD z) = Real.log (qw ^ 2) ↔
      zD z = qw ^ 2 from
      ⟨Real.log_injOn_pos (cuffDistanceRatio_pos hz) hc, congrArg Real.log⟩]
  rw [zD, div_eq_iff (qY _ hz).ne', ← sub_eq_zero,
    cuffDistances_left, mul_eq_zero, or_iff_right hp.ne']
  simp [qJ, hexSign, qu, qi]

private theorem cuffLongitudinal_right_eq {z : Coordinates} (hz : 0 < z 1) :
    qN z = qG ↔ qJ 4 z = 0 := by
  have hp : 0 < qf ^ 2 - 1 := by nlinarith [cuffRight_gt]
  have hc : 0 < qf ^ 2 := by positivity [cuffRight_gt]
  rw [← cuffLog_right, cuffLongitudinal_eq, div_left_inj' (by norm_num : (2 : ℝ) ≠ 0),
    show Real.log (zD z) = Real.log (qf ^ 2) ↔
      zD z = qf ^ 2 from
      ⟨Real.log_injOn_pos (cuffDistanceRatio_pos hz) hc, congrArg Real.log⟩]
  rw [zD, div_eq_iff (qY _ hz).ne', ← sub_eq_zero,
    cuffDistances_right, mul_eq_zero, or_iff_right (by linarith : 1 - qf ^ 2 ≠ 0)]
  simp [qJ, hexSign, qu, qi]


private theorem cuffDistance_inv_left {s D : ℝ} {z : Coordinates} (hz : 0 < z 1)
    (h : s * D = 1) :
    qC s (qg 0 1 z) = s ^ 2 * qC D z / qC 0 z := by
  have hd : (z 0)^2 + (z 1)^2 ≠ 0 := by simpa [qC] using (qY 0 hz).ne'
  simp only [qC, planeCircleFlip_zero, planeCircleFlip_one, sub_zero, zero_add, one_mul]
  field_simp
  linear_combination (z 0 ^ 2 + z 1 ^ 2) * (2 * s * z 0 - (s * D + 1)) * h

private theorem cuffDistance_inv_right {s D : ℝ} {z : Coordinates} (hz : 0 < z 1)
    (h : (s - 6) * (D - 6) = 1) :
    qC s (qg 6 1 z) =
      (s - 6) ^ 2 * qC D z / qC 6 z := by
  have hd : (z 0 - 6)^2 + (z 1)^2 ≠ 0 := (qY 6 hz).ne'
  simp only [qC, planeCircleFlip_zero, planeCircleFlip_one, one_mul]
  field_simp
  linear_combination ((z 0 - 6) ^ 2 + z 1 ^ 2) *
    (2 * (s - 6) * (z 0 - 6) - ((s - 6) * (D - 6) + 1)) * h

private theorem cuffDistance_inv_green {s : ℝ} {z : Coordinates} (hz : 0 < z 1)
    (h : (s - 3) ^ 2 = 8) :
    qC s (qg 3 8 z) = 8 * qC s z / qC 3 z := by
  have hd : (z 0 - 3)^2 + (z 1)^2 ≠ 0 := (qY 3 hz).ne'
  simp only [qC, planeCircleFlip_zero, planeCircleFlip_one]
  field_simp
  linear_combination ((z 0 - 3) ^ 2 + z 1 ^ 2) *
    ((z 0 - 3) ^ 2 + z 1 ^ 2 - 8) * h

private theorem cuffDistanceRatio_flip_green {z : Coordinates} (hz : 0 < z 1) :
    zD (hexFlip 5 z) = zD z := by
  have hL : (qw - 3) ^ 2 = 8 := by unfold qw; nlinarith [cuffRadius_sq]
  have hR : (qf - 3) ^ 2 = 8 := by unfold qf; nlinarith [cuffRadius_sq]
  change qC qw (qg 3 8 z) /
    qC qf (qg 3 8 z) = zD z
  rw [cuffDistance_inv_green hz hL, cuffDistance_inv_green hz hR, zD]
  have h3 := qY 3 hz
  have hR := qY qf hz
  field_simp

private theorem cuffDistanceRatio_flip_left {z : Coordinates} (hz : 0 < z 1) :
    zD (hexFlip 0 z) = qw ^ 4 / zD z := by
  change qC qw (qg 0 1 z) /
    qC qf (qg 0 1 z) = _
  have hi : qf * qw = 1 := by rw [mul_comm, cuffLeft_mul_right]
  rw [cuffDistance_inv_left (s := qw) (D := qf) hz cuffLeft_mul_right,
    cuffDistance_inv_left (s := qf) (D := qw) hz hi, zD]
  have h0 := qY 0 hz
  have hR := qY qf hz
  have hL := qY qw hz
  have hr : qf ≠ 0 := (lt_trans zero_lt_one cuffRight_gt).ne'
  have hp : qw ^ 2 * qf ^ 2 = 1 := by rw [← mul_pow, cuffLeft_mul_right, one_pow]
  field_simp [hr]
  linear_combination -qw ^ 2 * hp

private theorem cuffDistanceRatio_flip_right {z : Coordinates} (hz : 0 < z 1) :
    zD (hexFlip 4 z) = qf ^ 4 / zD z := by
  have hL' : qw - 6 = -qf := by unfold qw qf; ring
  have hR' : qf - 6 = -qw := by unfold qw qf; ring
  have hp' : (qw - 6) * (qf - 6) = 1 := by
    rw [hL', hR', neg_mul_neg, mul_comm, cuffLeft_mul_right]
  change qC qw (qg 6 1 z) /
    qC qf (qg 6 1 z) = _
  have hi : (qf - 6) * (qw - 6) = 1 := (mul_comm _ _).trans hp'
  rw [cuffDistance_inv_right (s := qw) (D := qf) hz hp',
    cuffDistance_inv_right (s := qf) (D := qw) hz hi,
    zD, hL', hR', neg_sq, neg_sq]
  have h6 := qY 6 hz
  have hR := qY qf hz
  have hL := qY qw hz
  have hp : qw ^ 2 * qf ^ 2 = 1 := by rw [← mul_pow, cuffLeft_mul_right, one_pow]
  field_simp [cuffLeft_pos.ne']
  linear_combination -qf ^ 2 * hp

private theorem cuffLongitudinal_flip_green {z : Coordinates} (hz : 0 < z 1) :
    qN (hexFlip 5 z) = qN z := by
  simp only [cuffLongitudinal_eq, cuffDistanceRatio_flip_green hz]

private theorem cuffLongitudinal_flip_left {z : Coordinates} (hz : 0 < z 1) :
    qN (hexFlip 0 z) = -2 * qG - qN z := by
  have h := cuffLog_left
  rw [cuffLongitudinal_eq, cuffDistanceRatio_flip_left hz, Real.log_div
    (pow_ne_zero _ cuffLeft_pos.ne') (cuffDistanceRatio_pos hz).ne', cuffLongitudinal_eq]
  rw [show qw ^ 4 = (qw ^ 2) ^ 2 by ring, pow_two,
    Real.log_mul (pow_ne_zero _ cuffLeft_pos.ne') (pow_ne_zero _ cuffLeft_pos.ne')]
  linarith

private theorem cuffLongitudinal_flip_right {z : Coordinates} (hz : 0 < z 1) :
    qN (hexFlip 4 z) = 2 * qG - qN z := by
  have h := cuffLog_right
  have hp : 0 < qf := lt_trans zero_lt_one cuffRight_gt
  rw [cuffLongitudinal_eq, cuffDistanceRatio_flip_right hz, Real.log_div
    (pow_ne_zero _ hp.ne') (cuffDistanceRatio_pos hz).ne', cuffLongitudinal_eq]
  rw [show qf ^ 4 = (qf ^ 2) ^ 2 by ring, pow_two,
    Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ hp.ne')]
  linarith


private theorem cuffParam_contDiff : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ zw q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  let d (x : ℝ × ℝ) := Real.sqrt (1 + x.2 ^ 2)
  have hd (x : ℝ × ℝ) : 0 < d x := by dsimp [d]; positivity
  have hd' : ContDiffAt ℝ ∞ d q := by
    apply ContDiffAt.sqrt (f := fun x : ℝ × ℝ ↦ 1 + x.2 ^ 2)
    · fun_prop
    · positivity
  have h₁ : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ Real.exp x.1 * x.2 / d x) q :=
    (show ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ Real.exp x.1 * x.2) q by fun_prop).div hd' (hd q).ne'
  have h₂ : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ Real.exp x.1 / d x) q :=
    (show ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ Real.exp x.1) q by fun_prop).div hd' (hd q).ne'
  let w (x : ℝ × ℝ) := cuffParamComplex x.1 x.2
  have hw : ContDiffAt ℝ ∞ w q := by
    have h := (Complex.ofRealCLM.contDiff.contDiffAt.comp q h₁).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp q h₂).mul
        (show ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ ↦ Complex.I) q from contDiffAt_const))
    convert h using 1
    funext x
    apply Complex.ext <;>
      simp only [w, cuffParamComplex, d, Function.comp_apply, Complex.ofRealCLM_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
        mul_one, zero_sub, neg_zero, add_zero, zero_add, sub_zero]
  have hc : (1 : ℂ) + w q ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    exact (cuffParamComplex_im_pos q.1 q.2).ne' hh
  let f (x : ℝ × ℝ) := ((qf : ℂ) * w x + (qw : ℂ)) / (1 + w x)
  have hf : ContDiffAt ℝ ∞ f q := by
    unfold f
    simp only [div_eq_mul_inv]
    exact ((contDiffAt_const.mul hw).add contDiffAt_const).mul
      ((contDiffAt_const.add hw).inv hc)
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp q hf
  · exact Complex.imCLM.contDiff.contDiffAt.comp q hf

private theorem cuffLongitudinal_contDiffAt {z : Coordinates} (hz : 0 < z 1) :
    ContDiffAt ℝ ∞ qN z := by
  rw [show qN = fun y ↦ Real.log (zD y) / 2 from
    funext cuffLongitudinal_eq]
  unfold zD
  have h₁ : ContDiffAt ℝ ∞ (qC qw) z := by unfold qC; fun_prop
  have h₂ : ContDiffAt ℝ ∞ (qC qf) z := by unfold qC; fun_prop
  exact ((h₁.div h₂ (qY _ hz).ne').log
    (cuffDistanceRatio_pos hz).ne').div_const 2

private theorem cuffTransverse_contDiffAt {z : Coordinates} (hz : 0 < z 1) :
    ContDiffAt ℝ ∞ qE z := by
  have hf : qE =ᶠ[𝓝 z] fun y ↦
      (8 - qC 3 y) / (2 * cuffRadius * y 1) := by
    have ho : IsOpen {y : Coordinates | 0 < y 1} := isOpen_lt continuous_const (continuous_apply 1)
    have hm : {y : Coordinates | 0 < y 1} ∈ 𝓝 z := ho.mem_nhds hz
    filter_upwards [hm] with y hy
    exact cuffTransverse_eq hy
  apply ContDiffAt.congr_of_eventuallyEq _ hf
  have h : ContDiffAt ℝ ∞ (qC 3) z := by unfold qC; fun_prop
  exact (contDiffAt_const.sub h).div (by fun_prop) (by positivity [cuffRadius_pos])

private theorem cuffParam_slack_far (t : ℝ) (ht : t ∈ Icc (-qG) qG)
    (i : Fin 6) (hi : i = 1 ∨ i = 2 ∨ i = 3) : (1 / 2 : ℝ) < qJ i (zw t 0) := by
  let z := zw t 0
  have hz : 0 < z 1 := cuffParam_height _ _
  have h₀ : 0 ≤ qJ 0 z := (cuffLongitudinal_left hz).1
    ((cuffParam_longitudinal t 0).symm ▸ ht.1)
  have h₄ : 0 ≤ qJ 4 z := (cuffLongitudinal_right hz).1
    ((cuffParam_longitudinal t 0).symm ▸ ht.2)
  have hcircle : qC 3 z = 8 := by
    have h := cuffParam_transverse t 0
    rw [cuffTransverse_eq hz, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · exact ((mul_pos (mul_pos (by norm_num) cuffRadius_pos) hz).ne' h).elim
  norm_num [qJ, hexSign, qu, qi, qC] at h₀ h₄ hcircle
  rcases hi with rfl | rfl | rfl <;>
    norm_num [qJ, hexSign, qu, qi, qC] <;>
    linarith only [h₀, h₄, hcircle]

private theorem cuffParam_band_exists :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (-qG) qG, ∀ v ∈ Icc (-δ) δ,
      ∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 3 → (1 / 2 : ℝ) < qJ i (zw t v) := by
  let U : Set (ℝ × ℝ) := {q | 1 / 2 < qJ 1 (zw q.1 q.2)} ∩
    {q | 1 / 2 < qJ 2 (zw q.1 q.2)} ∩ {q | 1 / 2 < qJ 3 (zw q.1 q.2)}
  have ho (i : Fin 6) : IsOpen {q : ℝ × ℝ | 1 / 2 < qJ i (zw q.1 q.2)} :=
    isOpen_lt continuous_const ((hexSlack_continuous i).comp cuffParam_contDiff.continuous)
  have hU : IsOpen U := ((ho 1).inter (ho 2)).inter (ho 3)
  have hsub : Icc (-qG) qG ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    change v = 0 at hv
    subst v
    exact ⟨⟨cuffParam_slack_far t ht 1 (Or.inl rfl),
      cuffParam_slack_far t ht 2 (Or.inr (Or.inl rfl))⟩,
      cuffParam_slack_far t ht 3 (Or.inr (Or.inr rfl))⟩
  obtain ⟨V, W, _, hW, hV, hzero, hVW⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hsub
  have hz : (0 : ℝ) ∈ W := hzero (mem_singleton _)
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW 0 hz
  refine ⟨r / 2, by positivity, fun t ht v hv i hi ↦ ?_⟩
  have hvW : v ∈ W := hrW (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have h : (t,v) ∈ U := hVW ⟨hV ht,hvW⟩
  rcases hi with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private theorem cuffParam_mem_hexagon {δ t v : ℝ}
    (hband : ∀ t ∈ Icc (-qG) qG, ∀ v ∈ Icc (-δ) δ,
      ∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 3 → 0 < qJ i (zw t v))
    (ht : t ∈ Icc (-qG) qG) (hv : v ∈ Icc 0 δ) :
    zw t v ∈ hexagon := by
  have hz := cuffParam_height t v
  have h₀ := (cuffLongitudinal_left hz).1 ((cuffParam_longitudinal t v).symm ▸ ht.1)
  have h₄ := (cuffLongitudinal_right hz).1 ((cuffParam_longitudinal t v).symm ▸ ht.2)
  have hh : 0 < 2 * cuffRadius * zw t v 1 := by positivity [cuffRadius_pos]
  have h₅ : 0 ≤ qJ 5 (zw t v) := by
    have h := cuffParam_transverse t v
    rw [cuffTransverse_eq hz] at h
    have h' := (div_eq_iff hh.ne').1 h
    have hp : 0 ≤ v * (2 * cuffRadius * zw t v 1) := mul_nonneg hv.1 hh.le
    norm_num [qJ, hexSign, qu, qi]
    linarith only [h', hp]
  have hv' : v ∈ Icc (-δ) δ := ⟨by linarith [hv.1, hv.2],hv.2⟩
  refine ⟨hz, fun i ↦ ?_⟩
  fin_cases i
  · exact h₀
  · exact (hband t ht v hv' _ (Or.inl rfl)).le
  · exact (hband t ht v hv' _ (Or.inr (Or.inl rfl))).le
  · exact (hband t ht v hv' _ (Or.inr (Or.inr rfl))).le
  · exact h₄
  · exact h₅


private def qk : ℝ := 4 * qG

private instance cuffPeriod_positive : Fact (0 < qk) :=
  ⟨mul_pos (by norm_num) cuffHalfLength_pos⟩

private theorem cuffAngle_wrap :
    ((3 * qG : ℝ) : AddCircle qk) =
      ((-qG : ℝ) : AddCircle qk) := by
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, show 3 * qG - -qG = qk by
    unfold qk; ring]
  exact (AddCircle.coe_eq_zero_iff qk).2 ⟨1, one_zsmul _⟩

private def zc (z : hexagon) : ℝ :=
  -qG + min 1 (2 * qJ 2 z) * (qN z + qG)

private theorem cuffBaseAngle_continuous : Continuous zc := by
  have h : Continuous (fun z : hexagon ↦ qN z) :=
    continuous_iff_continuousAt.2 fun z ↦
      (cuffLongitudinal_contDiffAt z.property.1).continuousAt.comp continuous_subtype_val.continuousAt
  exact continuous_const.add ((continuous_const.min
    (continuous_const.mul ((hexSlack_continuous 2).comp continuous_subtype_val))).mul (h.add continuous_const))

private theorem cuffSlack_two_of_red_right {z : hexagon} (hz : qJ 4 z = 0) :
    1 ≤ qJ 2 z := by
  have h : ((z : Coordinates) 0 - 6) ^ 2 + ((z : Coordinates) 1) ^ 2 = 1 := by
    exact sub_eq_zero.mp (by
      simpa [qJ, hexSign, qu, qi, qC] using hz)
  have hp : 0 ≤ ((z : Coordinates) 1) ^ 2 := sq_nonneg _
  have hx : 5 ≤ (z : Coordinates) 0 := by
    by_contra! hbad
    have hp' := mul_pos (sub_pos.mpr hbad) (show 0 < 7 - (z : Coordinates) 0 by linarith)
    nlinarith only [h, hp, hp']
  norm_num [qJ, hexSign, qu, qi, qC]
  nlinarith only [h, hx]

private theorem cuffBaseAngle_eq_longitudinal {z : hexagon} (hz : (1 / 2 : ℝ) ≤ qJ 2 z) :
    zc z = qN z := by
  rw [zc, min_eq_left (show 1 ≤ 2 * qJ 2 z by linarith)]
  ring

private theorem cuffBaseAngle_at_seam {z : hexagon} (hz : qA z = 0) :
    zc z = -qG ∨ zc z = qG := by
  obtain ⟨i, hi, hzi⟩ := zk.1 hz
  rcases hi with rfl | rfl | rfl
  · left
    rw [zc, (cuffLongitudinal_left_eq z.property.1).2 hzi]
    ring
  · left
    rw [zc, hzi]
    norm_num
  · right
    rw [cuffBaseAngle_eq_longitudinal (le_trans (by norm_num) (cuffSlack_two_of_red_right hzi))]
    exact (cuffLongitudinal_right_eq z.property.1).2 hzi

private def cuffPantsAngle : C(zH, AddCircle qk) := by
  let t := zc ∘ qP qA
  let s := qZ qA
  have ht : Continuous t := cuffBaseAngle_continuous.comp (qP qA).continuous
  let G : ℝ → AddCircle qk := fun x ↦ x
  have hG : Continuous G := AddCircle.continuous_mk' qk
  refine ⟨fun z ↦ if 0 ≤ s z then G (t z) else G (2 * qG - t z), ?_⟩
  apply continuous_if_le continuous_const s.continuous (hG.comp ht).continuousOn
    (hG.comp (continuous_const.sub ht)).continuousOn
  intro z hz
  have hh := cuffBaseAngle_at_seam (doubleSignedHeight_zero hz.symm)
  rcases hh with hh | hh <;> change G (zc _) = G (2 * qG - zc _)
  · rw [hh, show 2 * qG - -qG = 3 * qG by ring]
    exact cuffAngle_wrap.symm
  · rw [hh, show 2 * qG - qG = qG by ring]

private theorem cuffPantsAngle_upper (z : hexagon) :
    cuffPantsAngle (qm qA z) = (zc z : AddCircle qk) := by
  change (if 0 ≤ qA z then (zc z : AddCircle qk)
    else ((2 * qG - zc z : ℝ) : AddCircle qk)) = _
  exact if_pos (zR z)

private theorem cuffPantsAngle_lower (z : hexagon) :
    cuffPantsAngle (qy qA z) =
      ((2 * qG - zc z : ℝ) : AddCircle qk) := by
  change (if 0 ≤ -qA z then (zc z : AddCircle qk)
    else ((2 * qG - zc z : ℝ) : AddCircle qk)) = _
  by_cases hz : qA z = 0
  · rw [hz, neg_zero, if_pos le_rfl]
    rcases cuffBaseAngle_at_seam hz with h | h
    · rw [h, show 2 * qG - -qG = 3 * qG by ring]
      exact cuffAngle_wrap.symm
    · rw [h, show 2 * qG - qG = qG by ring]
  · rw [if_neg (not_le.mpr (neg_neg_of_pos ((zR z).lt_of_ne (Ne.symm hz))))]

private def cuffSurfaceAngle : C(HexSurface, AddCircle qk) :=
  cuffPantsAngle.comp (qP qB)


private def qn : C(HexSurface, hexagon) :=
  (qP qA).comp (qP qB)

private def qQ (δ : ℝ) : Set HexSurface :=
  {z | qE (qn z) ≤ δ}

private def cuffOpenBand (δ : ℝ) : Set HexSurface :=
  {z | qE (qn z) < δ}

private theorem zo :
    Continuous (fun z : HexSurface ↦ qE (qn z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h : Continuous (fun p : HexSurface ↦ (qn p : Coordinates)) :=
    continuous_subtype_val.comp qn.continuous
  have hc : ContinuousAt qE (qn z : Coordinates) :=
    (cuffTransverse_contDiffAt (qn z).property.1).continuousAt
  exact hc.comp (f := fun p : HexSurface ↦ (qn p : Coordinates))
    (h.continuousAt (x := z))

private theorem cuffClosedBand_closed (δ : ℝ) : IsClosed (qQ δ) :=
  isClosed_le zo continuous_const

private theorem cuffOpenBand_open (δ : ℝ) : IsOpen (cuffOpenBand δ) :=
  isOpen_lt zo continuous_const

private theorem cuffTransverse_nonneg (z : hexagon) : 0 ≤ qE z := by
  rw [cuffTransverse_eq z.property.1]
  apply div_nonneg _ (by positivity [cuffRadius_pos, z.property.1])
  have h := z.property.2 5
  norm_num [qJ, hexSign, qu, qi] at h
  linarith

private theorem cuffTransverse_zero_iff (z : hexagon) :
    qE z = 0 ↔ qJ 5 z = 0 := by
  rw [cuffTransverse_eq z.property.1, div_eq_zero_iff,
    or_iff_left (show 2 * cuffRadius * (z : Coordinates) 1 ≠ 0 by
      positivity [cuffRadius_pos, z.property.1])]
  norm_num [qJ, hexSign, qu, qi]

private def qx (δ : ℝ) : Prop :=
  ∀ t ∈ Icc (-qG) qG, ∀ v ∈ Icc (-δ) δ,
    ∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 3 → (1 / 2 : ℝ) < qJ i (zw t v)

private theorem cuffBandBound_far {δ : ℝ} (hδ : qx δ) {z : hexagon}
    (hz : qE z ≤ δ) (i : Fin 6) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    (1 / 2 : ℝ) < qJ i z := by
  have hl := (cuffLongitudinal_left z.property.1).2 (z.property.2 0)
  have hr := (cuffLongitudinal_right z.property.1).2 (z.property.2 4)
  have hv := cuffTransverse_nonneg z
  have h := hδ (qN z) ⟨hl,hr⟩ (qE z)
    ⟨by linarith, hz⟩ i hi
  rw [cuffParam_of_coords z.property.1] at h
  exact h

private theorem cuffGreen_zero_of_band {δ : ℝ} (hδ : qx δ)
    {z : zH} (hb : qE (qP qA z) ≤ δ)
    (hz : qB z = 0) :
    qE (qP qA z) = 0 := by
  obtain ⟨i, hi, he⟩ := hexGreen_eq_zero.1 hz
  rcases hi with rfl | rfl | rfl
  · change qJ 1 (qP qA z) = 0 at he
    exact False.elim (by linarith [cuffBandBound_far hδ hb 1 (Or.inl rfl)])
  · change qJ 3 (qP qA z) = 0 at he
    exact False.elim (by linarith [cuffBandBound_far hδ hb 3 (Or.inr (Or.inr rfl))])
  · exact (cuffTransverse_zero_iff _).2 he

private def zP (δ : ℝ) (hδ : qx δ) :
    C(qQ δ, ℝ) := by
  let s (z : qQ δ) := qZ qB z.val
  let u (z : qQ δ) := qE (qn z.val)
  have hs : Continuous s :=
    (qZ qB).continuous.comp continuous_subtype_val
  have hu : Continuous u := zo.comp continuous_subtype_val
  refine ⟨fun z ↦ if 0 ≤ s z then u z else -u z, ?_⟩
  apply continuous_if_le continuous_const hs hu.continuousOn hu.neg.continuousOn
  intro z hz
  have h := cuffGreen_zero_of_band hδ z.property (doubleSignedHeight_zero hz.symm)
  have hu0 : u z = 0 := h
  change u z = -u z
  rw [hu0, neg_zero]

private theorem cuffNormal_mem_Icc {δ : ℝ} (hδ : qx δ) (z : qQ δ) :
    zP δ hδ z ∈ Icc (-δ) δ := by
  have hv := cuffTransverse_nonneg (qn z.val)
  have hb : qE (qn z.val) ≤ δ := z.property
  change (if 0 ≤ qZ qB z.val then qE (qn z.val)
    else -qE (qn z.val)) ∈ Icc (-δ) δ
  split_ifs <;> exact ⟨by linarith, by linarith⟩

private theorem cuffNormal_upper {δ : ℝ} (hδ : qx δ) (z : zH)
    (hz : qm qB z ∈ qQ δ) :
    zP δ hδ ⟨qm qB z, hz⟩ =
      qE (qP qA z) := by
  change (if 0 ≤ qB z then _ else _) = _
  rw [if_pos (za z)]
  rfl

private theorem cuffNormal_lower {δ : ℝ} (hδ : qx δ) (z : zH)
    (hz : qy qB z ∈ qQ δ) :
    zP δ hδ ⟨qy qB z, hz⟩ =
      -qE (qP qA z) := by
  change (if 0 ≤ -qB z then qE (qP qA z)
    else -qE (qP qA z)) = _
  split_ifs with hs
  · have hg : qB z = 0 := by linarith [za z]
    have hv : qE (qP qA z) = 0 :=
      cuffGreen_zero_of_band hδ (z := z) hz hg
    rw [hv, neg_zero]
  · rfl

private def cuffCollarMap (δ : ℝ) (hδ : qx δ) :
    C(qQ δ, AddCircle qk × Icc (-δ) δ) :=
  ⟨fun z ↦ (cuffSurfaceAngle z.val, ⟨zP δ hδ z, cuffNormal_mem_Icc hδ z⟩),
    (cuffSurfaceAngle.continuous.comp continuous_subtype_val).prodMk
      ((zP δ hδ).continuous.subtype_mk _)⟩

private theorem cuffCollarMap_surjective {δ : ℝ} (hδ : qx δ) :
    Function.Surjective (cuffCollarMap δ hδ) := by
  rintro ⟨a, v⟩
  let t := AddCircle.equivIco qk (-qG) a
  have ht₀ : -qG ≤ t.val := t.property.1
  have ht₃ : t.val < 3 * qG := by
    have h := t.property.2
    unfold qk at h
    linarith
  let τ := if t.val ≤ qG then t.val else 2 * qG - t.val
  have ht : τ ∈ Icc (-qG) qG := by
    dsimp only [τ]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hv : |v.val| ∈ Icc (0 : ℝ) δ := ⟨abs_nonneg _, abs_le.2 v.property⟩
  let z : hexagon := ⟨zw τ |v.val|,
    cuffParam_mem_hexagon (fun t ht u hu i hi ↦ (by linarith [hδ t ht u hu i hi])) ht hv⟩
  let p := if t.val ≤ qG then qm qA z else qy qA z
  have hp : qP qA p = z := by
    dsimp only [p]
    split_ifs <;> rfl
  have hA : cuffPantsAngle p = a := by
    have hb : zc z = τ := by
      have hj : |v.val| ∈ Icc (-δ) δ := ⟨by linarith [hv.1, hv.2], hv.2⟩
      exact (cuffBaseAngle_eq_longitudinal (hδ τ ht |v.val| hj 2 (Or.inr (Or.inl rfl))).le).trans
        (cuffParam_longitudinal _ _)
    have hcoe : (t.val : AddCircle qk) = a := AddCircle.coe_equivIco
    by_cases he : t.val ≤ qG
    · rw [show p = qm qA z from if_pos he, cuffPantsAngle_upper, hb]
      simpa only [τ, if_pos he] using hcoe
    · rw [show p = qy qA z from if_neg he, cuffPantsAngle_lower, hb]
      simpa only [τ, if_neg he, sub_sub_cancel] using hcoe
  have hvz : qE (qP qA p) = |v.val| := by
    rw [hp]
    exact cuffParam_transverse _ _
  by_cases hsign : 0 ≤ v.val
  · let q := qm qB p
    have hq : q ∈ qQ δ := by
      change qE (qP qA p) ≤ δ
      exact hvz.trans_le hv.2
    refine ⟨⟨q,hq⟩, Prod.ext hA (Subtype.ext ?_)⟩
    change zP δ hδ ⟨q,hq⟩ = v.val
    rw [cuffNormal_upper, hvz, abs_of_nonneg hsign]
  · let q := qy qB p
    have hq : q ∈ qQ δ := by
      change qE (qP qA p) ≤ δ
      exact hvz.trans_le hv.2
    refine ⟨⟨q,hq⟩, Prod.ext hA (Subtype.ext ?_)⟩
    change zP δ hδ ⟨q,hq⟩ = v.val
    rw [cuffNormal_lower, hvz, abs_of_neg (lt_of_not_ge hsign), neg_neg]


private theorem cuffPantsAngle_injective_of_transverse {δ : ℝ} (hδ : qx δ)
    {x y : zH} (hx : qE (qP qA x) ≤ δ)
    (hy : qE (qP qA y) ≤ δ)
    (hn : qE (qP qA x) =
      qE (qP qA y))
    (ha : cuffPantsAngle x = cuffPantsAngle y) : x = y := by
  let s := qZ qA
  let q := qP qA
  let t (z : zH) := qN (q z)
  let T (z : zH) := if 0 ≤ s z then t z else 2 * qG - t z
  have hbound (z : zH) : -qG ≤ t z ∧ t z ≤ qG :=
    ⟨(cuffLongitudinal_left (q z).property.1).2 ((q z).property.2 0),
      (cuffLongitudinal_right (q z).property.1).2 ((q z).property.2 4)⟩
  have hstrict (z : zH) (hz : ¬ 0 ≤ s z) :
      -qG < t z ∧ t z < qG := by
    have hd : qA (q z) ≠ 0 := by
      intro hd
      have he := zi zR (le_of_not_ge hz)
      have hh := congrArg s he
      change s z = -qA (q z) at hh
      rw [hd, neg_zero] at hh
      exact hz hh.ge
    have h0 : t z ≠ -qG := by
      intro he
      exact hd (zk.2 ⟨0, Or.inl rfl,
        (cuffLongitudinal_left_eq (q z).property.1).1 he⟩)
    have h4 : t z ≠ qG := by
      intro he
      exact hd (zk.2 ⟨4, Or.inr (Or.inr rfl),
        (cuffLongitudinal_right_eq (q z).property.1).1 he⟩)
    exact ⟨(hbound z).1.lt_of_ne h0.symm, (hbound z).2.lt_of_ne h4⟩
  have hI (z : zH) : T z ∈ Ico (-qG) (-qG + qk) := by
    dsimp only [T]
    unfold qk
    split_ifs with hz
    · exact ⟨(hbound z).1, by linarith [(hbound z).2, cuffHalfLength_pos]⟩
    · exact ⟨by linarith [(hstrict z hz).2, cuffHalfLength_pos], by linarith [(hstrict z hz).1]⟩
  have hsign (z : zH) : T z ≤ qG ↔ 0 ≤ s z := by
    dsimp only [T]
    split_ifs with hz
    · exact iff_of_true (hbound z).2 hz
    · exact iff_of_false (by linarith [(hstrict z hz).2]) hz
  have hangle (z : zH) (hz : qE (q z) ≤ δ) :
      cuffPantsAngle z = (T z : AddCircle qk) := by
    have hb := cuffBaseAngle_eq_longitudinal (cuffBandBound_far hδ hz 2 (Or.inr (Or.inl rfl))).le
    change (if 0 ≤ s z then (zc (q z) : AddCircle qk)
      else ((2 * qG - zc (q z) : ℝ) : AddCircle qk)) = _
    rw [hb]
    dsimp only [T, t]
    split_ifs <;> rfl
  rw [hangle x hx, hangle y hy] at ha
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hI x) (hI y)).1 ha
  have hsame : 0 ≤ s x ↔ 0 ≤ s y := by rw [← hsign x, ← hsign y, he]
  have ht : t x = t y := by
    by_cases hs : 0 ≤ s x
    · simpa only [T, if_pos hs, if_pos (hsame.1 hs)] using he
    · have hh : ¬ 0 ≤ s y := fun hy ↦ hs (hsame.2 hy)
      simp only [T, if_neg hs, if_neg hh] at he
      linarith
  have hbase : q x = q y := by
    apply Subtype.ext
    rw [← cuffParam_of_coords (q x).property.1, ← cuffParam_of_coords (q y).property.1]
    change zw (t x) (qE (q x)) = zw (t y) (qE (q y))
    rw [ht, hn]
  by_cases hs : 0 ≤ s x
  · rw [doubleSignedHeight_pos zR hs,
      doubleSignedHeight_pos zR (hsame.1 hs), hbase]
  · have hh : ¬ 0 ≤ s y := fun hy ↦ hs (hsame.2 hy)
    rw [zi zR (le_of_not_ge hs),
      zi zR (le_of_not_ge hh), hbase]

private theorem cuffCollarMap_injective {δ : ℝ} (hδ : qx δ) :
    Function.Injective (cuffCollarMap δ hδ) := by
  intro x y h
  let s (z : qQ δ) := qZ qB z.val
  let v (z : qQ δ) := qE (qn z.val)
  have hv (z : qQ δ) : 0 ≤ v z := cuffTransverse_nonneg _
  have hu (z : qQ δ) : zP δ hδ z = if 0 ≤ s z then v z else -v z := rfl
  have he : zP δ hδ x = zP δ hδ y := congrArg (fun y ↦ y.2.val) h
  have ha : cuffSurfaceAngle x.val = cuffSurfaceAngle y.val := congrArg Prod.fst h
  have habs (z : qQ δ) : |zP δ hδ z| = v z := by
    rw [hu]
    split_ifs <;> simp [abs_of_nonneg (hv z)]
  have hvxy : v x = v y := by rw [← habs x, ← habs y, he]
  have hsign (z : qQ δ) : 0 ≤ zP δ hδ z ↔ 0 ≤ s z := by
    rw [hu]
    split_ifs with hz
    · exact iff_of_true (hv z) hz
    · refine iff_of_false (fun hh ↦ hz ?_) hz
      have hvz : v z = 0 := by linarith [hv z]
      have hh' : qB (qP qB z.val) = 0 :=
        hexGreen_eq_zero.2 ⟨5, Or.inr (Or.inr rfl), (cuffTransverse_zero_iff _).1 hvz⟩
      have hs := congrArg (qZ qB)
        (zi za (le_of_not_ge hz))
      change s z = -qB (qP qB z.val) at hs
      rw [hh', neg_zero] at hs
      exact hs.ge
  have hsame : 0 ≤ s x ↔ 0 ≤ s y := by rw [← hsign x, ← hsign y, he]
  have hbase : qP qB x.val = qP qB y.val :=
    cuffPantsAngle_injective_of_transverse hδ x.property y.property hvxy ha
  apply Subtype.ext
  by_cases hs : 0 ≤ s x
  · rw [doubleSignedHeight_pos za hs,
      doubleSignedHeight_pos za (hsame.1 hs), hbase]
  · have hh : ¬ 0 ≤ s y := fun hy ↦ hs (hsame.2 hy)
    rw [zi za (le_of_not_ge hs),
      zi za (le_of_not_ge hh), hbase]

private def cuffCollarHomeomorph {δ : ℝ} (hδ : qx δ) :
    qQ δ ≃ₜ AddCircle qk × Icc (-δ) δ := by
  letI : CompactSpace (qQ δ) :=
    isCompact_iff_compactSpace.mp ((cuffClosedBand_closed δ).isCompact)
  exact Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective (cuffCollarMap δ hδ)
      ⟨cuffCollarMap_injective hδ, cuffCollarMap_surjective hδ⟩)
      (cuffCollarMap δ hδ).continuous
      (cuffCollarMap δ hδ).continuous.isClosedMap


local instance : ChartedSpace Coordinates HexSurface := hexChartedSpace
local instance : IsManifold surfaceModel ∞ HexSurface := hexIsManifold

private def zC : HexSurface ≃ₜ HexSurface := by
  let F (z : HexSurface) : HexSurface :=
    ⟨(doubleSwap qA z.val.1, z.val.2), z.property⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact ((doubleSwap qA).continuous.comp (qP qB).continuous).prodMk
      hexGreenCoordinate_continuous
  have hFF : Function.Involutive F := by
    intro z
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (neg_neg _))) rfl)
  exact ⟨⟨F,F,hFF,hFF⟩,hF,hF⟩

private theorem hexChartOn_mem_maximalAtlas {i j : Fin 6} (hi : qp i)
    (hj : qW j) (h : qT i j) (z : qc i j) :
    zX hi hj h z ∈ IsManifold.maximalAtlas surfaceModel ∞ HexSurface := by
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e he
  obtain ⟨p, rfl⟩ : e ∈ range hexChartAt := he
  obtain ⟨i',j',hi',hj',h',z',_,hE⟩ := hexChartAt_has p
  rw [hE]
  have transition {i j i' j' : Fin 6} (hi : qp i) (hj : qW j)
      (h : qT i j) (hi' : qp i') (hj' : qW j')
      (h' : qT i' j') (z : qc i j) (z' : qc i' j') :
      ContDiffOn ℝ ∞ ((zX hi hj h z).symm.trans (zX hi' hj' h' z'))
        ((zX hi hj h z).symm.trans (zX hi' hj' h' z')).source := by
    intro q hq
    obtain ⟨F,hF,heq⟩ := hexChartOn_transition hi hj h hi' hj' h' z z' hq
    have ht : q ∈ (zX hi hj h z).target := hq.1
    have hd := (hF q (hexChartOn_target_height hi hj h z ht)).1
    exact (hd.congr_of_eventuallyEq heq).contDiffWithinAt
  have h₁ := transition hi hj h hi' hj' h' z z'
  have h₂ := transition hi' hj' h' hi hj h z' z
  constructor
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simpa only [contDiffPregroupoid, mfld_simps, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using And.intro h₁ h₂
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simpa only [contDiffPregroupoid, mfld_simps, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using And.intro h₂ h₁

private theorem hexChartOn_redSwap {i j : Fin 6} (hi : qp i)
    (hj : qW j) (h : qT i j) (z : qc i j)
    {p : HexSurface} (hp : p ∈ qc i j) :
    zX hi hj h z (zC p) = hexFlip i (zX hi hj h z p) := by
  have hq : zC p ∈ qc i j := hp
  rw [hexChartOn_word hi hj h z hq, hexChartOn_word hi hj h z hp]
  let x := p.val.1.val.1
  let s := hexRedCoordinate p
  let t := hexGreenCoordinate p
  change zE j t (zE i (-s) x) = hexFlip i (zE j t (zE i s x))
  have hs : zE i (-s) x = hexFlip i (zE i s x) := by
    rcases lt_trichotomy s 0 with hneg | hzero | hpos
    · simp only [zE, if_pos (neg_nonneg.mpr hneg.le), if_neg hneg.not_ge,
        hexFlip_apply_apply i x.property.1]
    · have hseam : qA x = 0 := doubleSignedHeight_zero
        (z := p.val.1) hzero
      have hx := (hexRed_eq_zero_on_patch hi hj ⟨x,hp⟩).1 hseam
      simp only [hzero, neg_zero, zE, if_pos le_rfl, hexFlip_fixed i hx]
    · simp only [zE, if_pos hpos.le, if_neg (neg_neg_of_pos hpos).not_ge]
  rw [hs]
  by_cases ht : 0 ≤ t
  · simp only [zE, if_pos ht]
  · simp only [zE, if_neg ht]
    exact (hexFlip_comm h (hexChoice_height i s x.property.1)).symm

private theorem hexSurfaceRedSwap_smooth :
    ContMDiff surfaceModel surfaceModel ∞ zC := by
  intro p
  obtain ⟨i,j,hi,hj,h,z,hp,_⟩ := hexChartAt_has p
  let e := zX hi hj h z
  have he := hexChartOn_mem_maximalAtlas hi hj h z
  have hps : p ∈ e.source := (hexChartOn_source hi hj h z).symm ▸ hp
  have hfs : zC p ∈ e.source := (hexChartOn_source hi hj h z).symm ▸ hp
  apply (contMDiffAt_iff_of_mem_maximalAtlas he he hps hfs).2
  refine ⟨zC.continuous.continuousAt, ?_⟩
  have htarget : e p ∈ e.target := e.map_source hps
  have hEq : (e ∘ zC ∘ e.symm) =ᶠ[𝓝 (e p)] hexFlip i := by
    filter_upwards [e.open_target.mem_nhds htarget] with q hq
    have hqs : e.symm q ∈ qc i j :=
      (hexChartOn_source hi hj h z) ▸ e.map_target hq
    change e (zC (e.symm q)) = hexFlip i q
    rw [hexChartOn_redSwap hi hj h z hqs, e.right_inv hq]
  have hd := planeCircleFlip_contDiffAt (qu i) (qi i)
    (hexChartOn_target_height hi hj h z htarget)
  simpa only [mfld_simps] using (hd.congr_of_eventuallyEq hEq).contDiffWithinAt
    (s := range surfaceModel)

private def hexSurfaceRedReflection : SurfaceDiffeomorph HexSurface :=
  ⟨zC.toEquiv, hexSurfaceRedSwap_smooth, hexSurfaceRedSwap_smooth⟩


private theorem cuffBand_has_patch {δ : ℝ} (hδ : qx δ) (p : qQ δ) :
    ∃ i : Fin 6, (i = 0 ∨ i = 4) ∧ p.val ∈ qc i 5 := by
  let z := qn p.val
  have hfar (i : Fin 6) (hi : i = 1 ∨ i = 2 ∨ i = 3) : 0 < qJ i z :=
    lt_trans (by norm_num) (cuffBandBound_far hδ p.property i hi)
  by_cases h₄ : 0 < qJ 4 z
  · refine ⟨0,Or.inl rfl,?_⟩
    intro k h0 h5
    change 0 < qJ k z
    fin_cases k
    · exact (h0 rfl).elim
    · exact hfar 1 (Or.inl rfl)
    · exact hfar 2 (Or.inr (Or.inl rfl))
    · exact hfar 3 (Or.inr (Or.inr rfl))
    · exact h₄
    · exact (h5 rfl).elim
  · have he : qJ 4 z = 0 := le_antisymm (le_of_not_gt h₄) (z.property.2 4)
    have h₀ : 0 < qJ 0 z := by
      by_contra! h
      have h' := le_antisymm h (z.property.2 0)
      have hL := (cuffLongitudinal_left_eq z.property.1).2 h'
      have hR := (cuffLongitudinal_right_eq z.property.1).2 he
      linarith only [hL,hR,cuffHalfLength_pos]
    refine ⟨4,Or.inr rfl,?_⟩
    intro k h4 h5
    change 0 < qJ k z
    fin_cases k
    · exact h₀
    · exact hfar 1 (Or.inl rfl)
    · exact hfar 2 (Or.inr (Or.inl rfl))
    · exact hfar 3 (Or.inr (Or.inr rfl))
    · exact (h4 rfl).elim
    · exact (h5 rfl).elim

private theorem cuffChart_coordinates {δ : ℝ} (hδ : qx δ) {i : Fin 6}
    (hi : i = 0 ∨ i = 4) (hir : qp i) (hio : qT i 5)
    (z : qc i 5) {p : qQ δ}
    (hp : p.val ∈ qc i 5) :
    let y := zX hir (Or.inr (Or.inr rfl)) hio z p.val
    (qN y : AddCircle qk) = cuffSurfaceAngle p.val ∧
      qE y = zP δ hδ p := by
  let b := qn p.val
  let q := qP qB p.val
  let r := hexRedCoordinate p.val
  let s := hexGreenCoordinate p.val
  let c := zE i r b
  have hc : 0 < c 1 := hexChoice_height i r b.property.1
  have hn : qE c = qE b := by
    unfold c zE
    split_ifs
    · rfl
    · exact cuffTransverse_red hi b.property.1
  have hA : cuffPantsAngle q = (qN c : AddCircle qk) := by
    have hB := cuffBaseAngle_eq_longitudinal
      (cuffBandBound_far hδ p.property 2 (Or.inr (Or.inl rfl))).le
    change (if 0 ≤ r then (zc b : AddCircle qk)
      else ((2 * qG - zc b : ℝ) : AddCircle qk)) = _
    rw [hB]
    unfold c zE
    split_ifs
    · rfl
    · rcases hi with rfl | rfl
      · rw [cuffLongitudinal_flip_left b.property.1,
          show 2 * qG - qN b =
            (-2 * qG - qN b) + qk by unfold qk; ring,
          AddCircle.coe_add]
        have hP : (qk : AddCircle qk) = 0 :=
          (AddCircle.coe_eq_zero_iff qk).2 ⟨1,one_zsmul _⟩
        rw [hP, add_zero]
      · rw [cuffLongitudinal_flip_right b.property.1]
  dsimp only
  rw [hexChartOn_word hir (Or.inr (Or.inr rfl)) hio z hp]
  change (qN (zE 5 s c) : AddCircle qk) = cuffPantsAngle q ∧
    qE (zE 5 s c) = (if 0 ≤ s then qE b else -qE b)
  rw [hA]
  unfold zE
  by_cases hs : 0 ≤ s
  · simpa only [if_pos hs, true_and] using hn
  · simp only [if_neg hs, cuffLongitudinal_flip_green hc, cuffTransverse_flip hc, hn,
      and_self]


private theorem circle_displacement_homotopy {P : ℝ} [Fact (0 < P)]
    (H : C(unitInterval × unitInterval, AddCircle P))
    (hH : ∀ t : unitInterval, H (t, 1) = H (t, 0))
    (L₀ L₁ : C(unitInterval, ℝ))
    (h₀ : ∀ a : unitInterval, H (0,a) = (L₀ a : AddCircle P))
    (h₁ : ∀ a : unitInterval, H (1,a) = (L₁ a : AddCircle P)) :
    L₀ 1 - L₀ 0 = L₁ 1 - L₁ 0 := by
  let cov := AddCircle.isCoveringMap_coe P
  let G := cov.liftHomotopy H L₀ h₀
  have hG (t a : unitInterval) : (G (t,a) : AddCircle P) = H (t,a) :=
    congr_fun (cov.liftHomotopy_lifts H L₀ h₀) (t,a)
  let d (t : unitInterval) := G (t,1) - G (t,0)
  have hd : Continuous d :=
    (G.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (G.continuous.comp (continuous_id.prodMk continuous_const))
  have hd0 (t : unitInterval) : (d t : AddCircle P) = 0 := by
    dsimp only [d]
    rw [AddCircle.coe_sub, hG, hG, hH, sub_self]
  have hD : d 0 = d 1 := cov.const_of_comp hd
    (fun a b ↦ (hd0 a).trans (hd0 b).symm) 0 1
  let e (a : unitInterval) := G (1,a) - L₁ a
  have he : Continuous e :=
    (G.continuous.comp (continuous_const.prodMk continuous_id)).sub L₁.continuous
  have he0 (a : unitInterval) : (e a : AddCircle P) = 0 := by
    dsimp only [e]
    rw [AddCircle.coe_sub, hG, h₁, sub_self]
  have hE : e 0 = e 1 := cov.const_of_comp he
    (fun a b ↦ (he0 a).trans (he0 b).symm) 0 1
  dsimp only [d, e] at hD hE
  rw [cov.liftHomotopy_zero H L₀ h₀, cov.liftHomotopy_zero H L₀ h₀] at hD
  linarith only [hD,hE]

private theorem homological_dilatation_le_one_of_involutive {S : Type u}
    [TopologicalSpace S] [ChartedSpace Coordinates S] (f : SurfaceDiffeomorph S)
    (hf : Function.Involutive f) : homologicalDilatation f ≤ 1 := by
  let F := complexHomology.{u} 1
  let g := TopCat.ofHom (asContinuousMap f)
  have hg : g ≫ g = 𝟙 (TopCat.of S) := by
    ext x
    exact hf x
  have hF : F.map g ≫ F.map g = 𝟙 _ := by
    rw [← F.map_comp, hg, F.map_id]
  let A : Module.End ℂ (homology 1 S) := (F.map g).hom
  have hA (x : homology 1 S) : A (A x) = x := congrArg (fun B : homology 1 S ⟶ homology 1 S ↦ B x) hF
  change sSup {r : ℝ | ∃ μ : ℂ, A.HasEigenvalue μ ∧ r = ‖μ‖} ≤ 1
  by_cases h : {r : ℝ | ∃ μ : ℂ, A.HasEigenvalue μ ∧ r = ‖μ‖}.Nonempty
  · apply csSup_le h
    rintro _ ⟨μ,hμ,rfl⟩
    obtain ⟨x,hx,hne⟩ := hμ.exists_hasEigenvector
    have hAx := Module.End.mem_eigenspace_iff.1 hx
    have hAA := hA x
    rw [hAx, map_smul, hAx, smul_smul] at hAA
    have hμ2 : μ * μ = 1 := by
      apply sub_eq_zero.mp
      refine (smul_eq_zero.mp (show (μ * μ - 1) • x = 0 by
        rw [sub_smul, one_smul, hAA, sub_self])).resolve_right hne
    have hn := congrArg (fun z : ℂ ↦ ‖z‖) hμ2
    rw [norm_mul, norm_one] at hn
    nlinarith [norm_nonneg μ, sq_nonneg (‖μ‖ - 1)]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    norm_num


private def cuffBump (δ v : ℝ) : ℝ :=
  Real.smoothTransition (v / δ + 1 / 2)

private theorem cuffBump_contDiff (δ : ℝ) : ContDiff ℝ ∞ (cuffBump δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).add contDiff_const)

private theorem cuffBump_zero {δ v : ℝ} (hδ : 0 < δ) (h : v ≤ -(δ / 2)) :
    cuffBump δ v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have he := (div_le_div_iff_of_pos_right hδ).2 h
  have hh : -(δ / 2) / δ = -(1 / 2) := by field_simp [hδ.ne'] <;> ring
  linarith only [he, hh]

private theorem cuffBump_one {δ v : ℝ} (hδ : 0 < δ) (h : δ / 2 ≤ v) :
    cuffBump δ v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have he := (div_le_div_iff_of_pos_right hδ).2 h
  have hh : (δ / 2) / δ = 1 / 2 := by field_simp [hδ.ne']
  linarith only [he, hh]

private def cuffShift (δ : ℝ) (n : ℤ) (v : ℝ) : AddCircle qk :=
  ((n : ℝ) * qk * cuffBump δ v : ℝ)

private theorem cuffShift_continuous (δ : ℝ) (n : ℤ) : Continuous (cuffShift δ n) :=
  (AddCircle.continuous_mk' qk).comp
    (continuous_const.mul (cuffBump_contDiff δ).continuous)

private theorem cuffShift_neg (δ : ℝ) (n : ℤ) (v : ℝ) :
    cuffShift δ (-n) v = -cuffShift δ n v := by
  rw [cuffShift, cuffShift, Int.cast_neg, neg_mul, neg_mul, AddCircle.coe_neg]

private theorem cuffShift_of_large_abs {δ v : ℝ} (hδ : 0 < δ) (n : ℤ) (hv : δ / 2 ≤ |v|) :
    cuffShift δ n v = 0 := by
  rw [le_abs] at hv
  rcases hv with hv | hv
  · rw [cuffShift, cuffBump_one hδ hv, mul_one]
    exact (AddCircle.coe_eq_zero_iff qk).2 ⟨n, zsmul_eq_mul ..⟩
  · rw [cuffShift, cuffBump_zero hδ (by linarith), mul_zero, AddCircle.coe_zero]

private def zv {δ : ℝ} (hδ : qx δ) (n : ℤ) :
    C(qQ δ, qQ δ) := by
  let e := cuffCollarHomeomorph hδ
  let s (z : AddCircle qk × Icc (-δ) δ) := (z.1 + cuffShift δ n z.2.val, z.2)
  have hs : Continuous s := (continuous_fst.add ((cuffShift_continuous δ n).comp
    (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd
  exact ⟨e.symm ∘ s ∘ e, e.symm.continuous.comp (hs.comp e.continuous)⟩

private theorem zZ {δ : ℝ} (hδ : qx δ) (n : ℤ)
    (z : qQ δ) :
    cuffCollarMap δ hδ (zv hδ n z) =
      (cuffSurfaceAngle z.val + cuffShift δ n (zP δ hδ z),
        ⟨zP δ hδ z, cuffNormal_mem_Icc hδ z⟩) := by
  exact (cuffCollarHomeomorph hδ).apply_symm_apply _

private theorem cuffNormal_abs {δ : ℝ} (hδ : qx δ) (z : qQ δ) :
    |zP δ hδ z| = qE (qn z.val) := by
  change |if 0 ≤ qZ qB z.val then
    qE (qn z.val) else -qE (qn z.val)| = _
  split_ifs <;> simp [abs_of_nonneg (cuffTransverse_nonneg (qn z.val))]

private theorem cuffBandTwist_fix {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ)
    (n : ℤ) {z : qQ δ} (hz : δ / 2 ≤ qE (qn z.val)) :
    zv hδ n z = z := by
  apply cuffCollarMap_injective hδ
  rw [zZ, cuffShift_of_large_abs hpos n ((cuffNormal_abs hδ z).symm ▸ hz),
    add_zero]
  rfl

private def zr {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ) (n : ℤ) :
    C(HexSurface, HexSurface) := by
  classical
  let V : Set HexSurface := {z | δ ≤ qE (qn z)}
  have hV : IsClosed V := isClosed_le continuous_const zo
  let F (z : HexSurface) := if hz : z ∈ qQ δ then
    (zv hδ n ⟨z,hz⟩).val else z
  refine ⟨F, ?_⟩
  have hcover : qQ δ ∪ V = univ :=
    eq_univ_of_forall fun z ↦ le_total (qE (qn z)) δ
  apply continuous_of_closed_pair (cuffClosedBand_closed δ) hV hcover
  · convert continuous_subtype_val.comp (zv hδ n).continuous using 1
    funext z
    exact dif_pos z.property
  · convert (continuous_subtype_val : Continuous fun z : V ↦ z.val) using 1
    funext z
    by_cases hz : z.val ∈ qQ δ
    · have hv : δ ≤ qE (qn z.val) := z.property
      rw [show F z.val = (zv hδ n ⟨z.val,hz⟩).val from dif_pos hz,
        cuffBandTwist_fix hδ hpos n (by linarith only [hv, hpos])]
    · exact dif_neg hz

private theorem cuffTwist_in_band {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ) (n : ℤ)
    {z : HexSurface} (hz : z ∈ qQ δ) :
    zr hδ hpos n z = (zv hδ n ⟨z,hz⟩).val :=
  by
    classical
    exact dif_pos hz

set_option maxHeartbeats 800000 in
private theorem cuffTwist_fix {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ) (n : ℤ)
    {z : HexSurface} (hz : δ / 2 ≤ qE (qn z)) :
    zr hδ hpos n z = z := by
  classical
  by_cases h : z ∈ qQ δ
  · exact (cuffTwist_in_band hδ hpos n h).trans
      (congrArg Subtype.val (cuffBandTwist_fix hδ hpos n (z := ⟨z,h⟩) hz))
  · change (if hz : z ∈ qQ δ then (zv hδ n ⟨z,hz⟩).val else z) = z
    exact dif_neg h

private theorem cuffTwist_inverse {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ)
    (n : ℤ) (z : HexSurface) :
    zr hδ hpos (-n) (zr hδ hpos n z) = z := by
  by_cases hz : z ∈ qQ δ
  · rw [cuffTwist_in_band hδ hpos n hz,
      cuffTwist_in_band hδ hpos (-n) (zv hδ n ⟨z,hz⟩).property]
    let x : qQ δ := ⟨z,hz⟩
    change (zv hδ (-n) (zv hδ n x)).val = x.val
    apply congrArg (fun a : qQ δ ↦ a.val)
    apply cuffCollarMap_injective hδ
    rw [zZ, cuffShift_neg]
    have hh := zZ hδ n ⟨z,hz⟩
    have ha := congrArg Prod.fst hh
    have hn := congrArg (fun y ↦ y.2.val) hh
    change cuffSurfaceAngle _ = _ at ha
    change zP δ hδ _ = _ at hn
    apply Prod.ext
    · change cuffSurfaceAngle (zv hδ n x).val +
          -cuffShift δ n (zP δ hδ (zv hδ n x)) = cuffSurfaceAngle x.val
      rw [ha, hn, add_neg_cancel_right]
    · exact Subtype.ext hn
  · have h : δ / 2 ≤ qE (qn z) := by
      have h' : δ < qE (qn z) := lt_of_not_ge hz
      linarith
    rw [cuffTwist_fix hδ hpos n h, cuffTwist_fix hδ hpos (-n) h]


private theorem cuffTwist_preserves_transverse {δ : ℝ} (hδ : qx δ)
    (hpos : 0 < δ) (n : ℤ) {z : HexSurface} (hz : z ∈ qQ δ) :
    qE (qn (zr hδ hpos n z)) =
      qE (qn z) := by
  rw [cuffTwist_in_band hδ hpos n hz]
  let x : qQ δ := ⟨z,hz⟩
  have h := congrArg (fun y ↦ y.2.val) (zZ hδ n x)
  change zP δ hδ (zv hδ n x) = zP δ hδ x at h
  rw [← cuffNormal_abs hδ (zv hδ n x), h, cuffNormal_abs]

private theorem eventually_eq_of_circle_eq {E : Type*} [TopologicalSpace E]
    {p : E} {P : ℝ} {D : E → ℝ} (hD : ContinuousAt D p)
    (hzero : ∀ᶠ q in 𝓝 p, (D q : AddCircle P) = 0) :
    ∀ᶠ q in 𝓝 p, D q = D p := by
  obtain ⟨V, hV, hpV, hinj⟩ := (AddCircle.isLocalHomeomorph_coe P).isLocallyInjective (D p)
  have hp : (D p : AddCircle P) = 0 := hzero.self_of_nhds
  filter_upwards [hzero, hD.eventually (hV.mem_nhds hpV)] with q hq hqV
  exact hinj hqV hpV (hq.trans hp.symm)

private theorem cuff_coordinates_recover {w : Coordinates → Coordinates} {p : Coordinates}
    {P : ℝ} {shift : Coordinates → ℝ} (hw : ContinuousAt w p)
    (ht : ContinuousAt qN p) (hwt : ContinuousAt qN (w p))
    (hshift : ContinuousAt shift p)
    (hcoords : ∀ᶠ q in 𝓝 p,
      ((qN (w q) - (qN q + shift q) : ℝ) : AddCircle P) = 0 ∧
      qE (w q) = qE q ∧ 0 < w q 1) :
    ∀ᶠ q in 𝓝 p, zw (qN q + shift q +
      (qN (w p) - (qN p + shift p))) (qE q) = w q := by
  let D (q : Coordinates) := qN (w q) - (qN q + shift q)
  have hD : ContinuousAt D p := (hwt.comp hw).sub (ht.add hshift)
  have hzero : ∀ᶠ q in 𝓝 p, (D q : AddCircle P) = 0 := hcoords.mono fun _ hq ↦ hq.1
  have hlocal := eventually_eq_of_circle_eq hD hzero
  filter_upwards [hcoords, hlocal] with q hq hd
  have he : qN (w q) = qN q + shift q + D p :=
    (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)
  exact (congrArg₂ zw he hq.2.1).symm.trans (cuffParam_of_coords hq.2.2)

private theorem cuff_coordinate_smooth {w : Coordinates → Coordinates} {p : Coordinates}
    {P : ℝ} {shift : Coordinates → ℝ} (hw : ContinuousAt w p)
    (hp : 0 < p 1) (hwp : 0 < w p 1)
    (hshift : ContDiffAt ℝ ∞ shift p)
    (hcoords : ∀ᶠ q in 𝓝 p,
      ((qN (w q) - (qN q + shift q) : ℝ) : AddCircle P) = 0 ∧
      qE (w q) = qE q ∧ 0 < w q 1) :
    ContDiffAt ℝ ∞ w p := by

  have ht := cuffLongitudinal_contDiffAt hp
  have hv := cuffTransverse_contDiffAt hp
  have hwt : ContinuousAt qN (w p) := (cuffLongitudinal_contDiffAt hwp).continuousAt
  let d := qN (w p) - (qN p + shift p)
  let c (q : Coordinates) := (qN q + shift q + d, qE q)
  have hc : ContDiffAt ℝ ∞ c p := ((ht.add hshift).add (contDiffAt_const (c := d))).prodMk hv
  have hg : ContDiffAt ℝ ∞ ((fun x : ℝ × ℝ ↦ zw x.1 x.2) ∘ c) p :=
    cuffParam_contDiff.contDiffAt.comp p hc
  have he : ((fun x : ℝ × ℝ ↦ zw x.1 x.2) ∘ c) =ᶠ[𝓝 p] w :=
    cuff_coordinates_recover hw ht.continuousAt hwt hshift.continuousAt hcoords
  exact hg.congr_of_eventuallyEq he.symm

set_option maxHeartbeats 1400000 in
private theorem cuffTwist_chart_relation {δ : ℝ} (hδ : qx δ)
    (hpos : 0 < δ) (n : ℤ) {p : HexSurface} (hp : p ∈ cuffOpenBand δ)
    (e e' : OpenPartialHomeomorph HexSurface Coordinates)
    (hes : p ∈ e.source) (he't : zr hδ hpos n p ∈ e'.source)
    (hX : ∀ x : qQ δ, x.val ∈ e.source →
      ((qN (e x.val) : AddCircle qk) = cuffSurfaceAngle x.val) ∧
        qE (e x.val) = zP δ hδ x)
    (hY : ∀ y : qQ δ, y.val ∈ e'.source →
      ((qN (e' y.val) : AddCircle qk) = cuffSurfaceAngle y.val) ∧
        qE (e' y.val) = zP δ hδ y)
    (hypos : ∀ y ∈ e'.source, 0 < e' y 1) :
    let w := e' ∘ (zr hδ hpos n) ∘ e.symm
    let shift (q : Coordinates) := (n : ℝ) * qk * cuffBump δ (qE q)
    ∀ᶠ q in 𝓝 (e p),
      ((qN (w q) - (qN q + shift q) : ℝ) : AddCircle qk) = 0 ∧
      qE (w q) = qE q ∧ 0 < w q 1 := by
  let F := zr hδ hpos n
  let w := e' ∘ F ∘ e.symm
  let shift (q : Coordinates) := (n : ℝ) * qk * cuffBump δ (qE q)
  have het : e p ∈ e.target := e.map_source hes
  have he0 : e.symm (e p) = p := e.left_inv hes
  change ∀ᶠ q in 𝓝 (e p),
    ((qN (w q) - (qN q + shift q) : ℝ) : AddCircle qk) = 0 ∧
    qE (w q) = qE q ∧ 0 < w q 1
  have hs : ∀ᶠ q in 𝓝 (e p), e.symm q ∈ cuffOpenBand δ :=
    (e.continuousAt_symm het).eventually ((cuffOpenBand_open δ).mem_nhds (he0.symm ▸ hp))
  have hs' : ∀ᶠ q in 𝓝 (e p), F (e.symm q) ∈ e'.source :=
    (show ContinuousAt (fun q ↦ F (e.symm q)) (e p) from
      F.continuous.continuousAt.comp (e.continuousAt_symm het)).eventually
      (e'.open_source.mem_nhds (show F (e.symm (e p)) ∈ e'.source by rwa [he0]))
  filter_upwards [e.open_target.mem_nhds het, hs, hs'] with q hq hs hs'
  let a := e.symm q
  have ha : a ∈ qQ δ := (show qE _ < δ from hs).le
  let x : qQ δ := ⟨a,ha⟩
  let y := zv hδ n x
  have hy : y.val = F a := (cuffTwist_in_band hδ hpos n ha).symm
  have hcoordX := hX x (e.map_target hq)
  have hcoordY := hY y (hy.symm ▸ hs')
  rw [show e a = q from e.right_inv hq] at hcoordX
  have hY : e' y.val = w q := congrArg e' hy
  rw [hY] at hcoordY
  have hh := zZ hδ n x
  have hU := congrArg Prod.fst hh
  have hV := congrArg (fun a ↦ a.2.val) hh
  change cuffSurfaceAngle y.val =
    cuffSurfaceAngle a + cuffShift δ n (zP δ hδ x) at hU
  change zP δ hδ y = zP δ hδ x at hV
  refine ⟨?_, hcoordY.2.trans (hV.trans hcoordX.2.symm), ?_⟩
  · change ((qN (w q) - (qN q + shift q) : ℝ) :
      AddCircle qk) = 0
    rw [AddCircle.coe_sub, AddCircle.coe_add, hcoordX.1, hcoordY.1, hU,
      ← hcoordX.2, show (shift q : AddCircle qk) =
        cuffShift δ n (qE q) from rfl, sub_self]
  · exact hypos _ hs'

set_option maxHeartbeats 1200000 in
private theorem cuffTwist_smooth {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ) (n : ℤ) :
    ContMDiff surfaceModel surfaceModel ∞ (zr hδ hpos n) := by
  intro p
  let F := zr hδ hpos n
  by_cases hp : p ∈ cuffOpenBand δ
  swap
  · change ¬ qE (qn p) < δ at hp
    have hlarge : δ / 2 < qE (qn p) := by
      linarith [le_of_not_gt hp]
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt
      zo.continuousAt hlarge] with w hw
    exact cuffTwist_fix hδ hpos n hw.le
  have hp' : p ∈ qQ δ := (show qE _ < δ from hp).le
  have hFp : F p ∈ cuffOpenBand δ := by
    change qE (qn (F p)) < δ
    rwa [cuffTwist_preserves_transverse hδ hpos n hp']
  have hFp' : F p ∈ qQ δ := (show qE _ < δ from hFp).le
  obtain ⟨i, hi, hpi⟩ := cuffBand_has_patch hδ ⟨p,hp'⟩
  obtain ⟨j, hj, hpj⟩ := cuffBand_has_patch hδ ⟨F p,hFp'⟩
  have hir : qp i := hi.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hjr : qp j := hj.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hg : qW (5 : Fin 6) := Or.inr (Or.inr rfl)
  have hio : qT i 5 := by
    rcases hi with rfl | rfl <;> norm_num [qT, qu, qi]
  have hjo : qT j 5 := by
    rcases hj with rfl | rfl <;> norm_num [qT, qu, qi]
  let e := zX hir hg hio ⟨p,hpi⟩
  let e' := zX hjr hg hjo ⟨F p,hpj⟩
  have hes : p ∈ e.source := (hexChartOn_source hir hg hio _).symm ▸ hpi
  have he't : F p ∈ e'.source := (hexChartOn_source hjr hg hjo _).symm ▸ hpj
  have het : e p ∈ e.target := e.map_source hes
  have he0 : e.symm (e p) = p := e.left_inv hes
  apply (contMDiffAt_iff_of_mem_maximalAtlas (hexChartOn_mem_maximalAtlas hir hg hio _)
    (hexChartOn_mem_maximalAtlas hjr hg hjo _) hes he't).2
  refine ⟨F.continuous.continuousAt, ?_⟩
  let w := e' ∘ F ∘ e.symm
  have hW : ContinuousAt w (e p) := by
    have hf : ContinuousAt (F ∘ e.symm) (e p) :=
      F.continuous.continuousAt.comp (e.continuousAt_symm het)
    have hs : F (e.symm (e p)) ∈ e'.source := he0.symm ▸ he't
    exact (e'.continuousAt hs).comp (f := fun q : Coordinates ↦ F (e.symm q)) hf
  have hheight : 0 < e p 1 := hexChartOn_target_height hir hg hio _ het
  have hwheight : 0 < w (e p) 1 := by
    change 0 < e' (F (e.symm (e p))) 1
    rw [he0]
    exact hexChartOn_target_height hjr hg hjo _ (e'.map_source he't)
  let shift (q : Coordinates) := (n : ℝ) * qk * cuffBump δ (qE q)
  have hshift : ContDiffAt ℝ ∞ shift (e p) :=
    contDiffAt_const.mul ((cuffBump_contDiff δ).contDiffAt.comp _
      (cuffTransverse_contDiffAt hheight))
  have hcoords := cuffTwist_chart_relation hδ hpos n hp e e' hes he't
    (fun x hx ↦ cuffChart_coordinates hδ hi hir hio ⟨p,hpi⟩
      ((hexChartOn_source hir hg hio _) ▸ hx))
    (fun y hy ↦ cuffChart_coordinates hδ hj hjr hjo ⟨F p,hpj⟩
      ((hexChartOn_source hjr hg hjo _) ▸ hy))
    (fun y hy ↦ hexChartOn_target_height hjr hg hjo _ (e'.map_source hy))
  change ContDiffWithinAt ℝ ∞ w (range surfaceModel) (e p)
  exact (cuff_coordinate_smooth hW hheight hwheight hshift hcoords).contDiffWithinAt

private def cuffTwistDiffeomorph {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ) (n : ℤ) :
    SurfaceDiffeomorph HexSurface where
  toFun := zr hδ hpos n
  invFun := zr hδ hpos (-n)
  left_inv := cuffTwist_inverse hδ hpos n
  right_inv z := by simpa only [neg_neg] using cuffTwist_inverse hδ hpos (-n) z
  contMDiff_toFun := cuffTwist_smooth hδ hpos n
  contMDiff_invFun := cuffTwist_smooth hδ hpos (-n)


private theorem cuffPantsAngle_redSwap (z : zH) :
    cuffPantsAngle (doubleSwap qA z) =
      ((2 * qG : ℝ) : AddCircle qk) - cuffPantsAngle z := by
  rcases z with ⟨⟨x,s⟩, hs | hs⟩
  · change s = qA x at hs
    subst s
    change cuffPantsAngle (qy qA x) =
      _ - cuffPantsAngle (qm qA x)
    rw [cuffPantsAngle_lower, cuffPantsAngle_upper, AddCircle.coe_sub]
  · change s = -qA x at hs
    subst s
    have he : doubleSwap qA (qy qA x) =
        qm qA x := Subtype.ext (Prod.ext rfl (neg_neg _))
    change cuffPantsAngle (doubleSwap qA (qy qA x)) =
      _ - cuffPantsAngle (qy qA x)
    rw [he, cuffPantsAngle_upper, cuffPantsAngle_lower, AddCircle.coe_sub, sub_sub_cancel]

private theorem cuffSurfaceAngle_redSwap (z : HexSurface) :
    cuffSurfaceAngle (zC z) =
      ((2 * qG : ℝ) : AddCircle qk) - cuffSurfaceAngle z :=
  cuffPantsAngle_redSwap (qP qB z)

private theorem cuffNormal_redSwap {δ : ℝ} (hδ : qx δ) (z : qQ δ) :
    zP δ hδ ⟨zC z.val, z.property⟩ = zP δ hδ z := rfl

private theorem cuffTwist_redSwap {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ)
    (n : ℤ) (z : HexSurface) :
    zC (zr hδ hpos n z) =
      zr hδ hpos (-n) (zC z) := by
  by_cases hz : z ∈ qQ δ
  · have hR : zC z ∈ qQ δ := hz
    rw [cuffTwist_in_band hδ hpos n hz, cuffTwist_in_band hδ hpos (-n) hR]
    let x : qQ δ := ⟨z,hz⟩
    let y := zv hδ n x
    let R (a : qQ δ) : qQ δ := ⟨zC a.val,a.property⟩
    change (R y).val = (zv hδ (-n) (R x)).val
    apply congrArg (fun a : qQ δ ↦ a.val)
    apply cuffCollarMap_injective hδ
    rw [zZ, cuffShift_neg]
    apply Prod.ext
    · change cuffSurfaceAngle (zC y.val) =
        cuffSurfaceAngle (zC x.val) - cuffShift δ n (zP δ hδ (R x))
      rw [cuffSurfaceAngle_redSwap, cuffSurfaceAngle_redSwap,
        show zP δ hδ (R x) = zP δ hδ x from cuffNormal_redSwap hδ x]
      have hh := congrArg Prod.fst (zZ hδ n x)
      change cuffSurfaceAngle y.val = _ at hh
      rw [hh, sub_add_eq_sub_sub]
    · apply Subtype.ext
      change zP δ hδ (R y) = zP δ hδ (R x)
      rw [show zP δ hδ (R y) = zP δ hδ y from cuffNormal_redSwap hδ y,
        show zP δ hδ (R x) = zP δ hδ x from cuffNormal_redSwap hδ x]
      exact congrArg (fun a ↦ a.2.val) (zZ hδ n x)
  · have h : δ / 2 ≤ qE (qn z) := by
      have h' : δ < qE (qn z) := lt_of_not_ge hz
      linarith
    rw [cuffTwist_fix hδ hpos n h,
      cuffTwist_fix hδ hpos (-n) (z := zC z) h]

private def cuffInvolution {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ) (n : ℤ) :
    SurfaceDiffeomorph HexSurface :=
  hexSurfaceRedReflection.trans (cuffTwistDiffeomorph hδ hpos n)

private theorem cuffInvolution_apply {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ)
    (n : ℤ) (z : HexSurface) :
    cuffInvolution hδ hpos n z = zr hδ hpos n (zC z) := rfl

private theorem cuffInvolution_involutive {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ) (n : ℤ) :
    Function.Involutive (cuffInvolution hδ hpos n) := by
  intro z
  rw [cuffInvolution_apply, cuffInvolution_apply, cuffTwist_redSwap]
  rw [show ∀ z, zr hδ hpos n (zr hδ hpos (-n) z) = z from
    fun z ↦ by simpa only [neg_neg] using cuffTwist_inverse hδ hpos (-n) z]
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (neg_neg _))) rfl)


private theorem circle_observer_lifts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] {P : ℝ} [Fact (0 < P)] {f g : C(X, AddCircle P)}
    (h : f.Homotopic g) (U V : C(Y, X)) (x y : Y) (hx : U x = V x) (hy : U y = V y)
    (L M : C(Y, ℝ))
    (hL : ∀ z, f (U z) - g (U z) = (L z : AddCircle P))
    (hM : ∀ z, f (V z) - g (V z) = (M z : AddCircle P)) :
    L x - M x = L y - M y := by
  obtain ⟨H⟩ := h
  let cut (W : C(Y,X)) : C(unitInterval × Y, AddCircle P) :=
    ⟨fun p ↦ H (p.1, W p.2) - g (W p.2),
      (H.continuous.comp (continuous_fst.prodMk (W.continuous.comp continuous_snd))).sub
        (g.continuous.comp (W.continuous.comp continuous_snd))⟩
  have cut_zero (W : C(Y,X)) (z : Y) : cut W (0,z) = f (W z) - g (W z) := by
    change H (0, W z) - g (W z) = _
    rw [H.apply_zero]
  have cut_one (W : C(Y,X)) (z : Y) : cut W (1,z) = 0 := by
    change H (1, W z) - g (W z) = 0
    rw [H.apply_one, sub_self]
  let cov := AddCircle.isCoveringMap_coe P
  let A := cov.liftHomotopy (cut U) L (fun z ↦ (cut_zero U z).trans (hL z))
  let B := cov.liftHomotopy (cut V) M (fun z ↦ (cut_zero V z).trans (hM z))
  have ha (p : unitInterval × Y) : (A p : AddCircle P) = cut U p :=
    congr_fun (cov.liftHomotopy_lifts (cut U) L _) p
  have hb (p : unitInterval × Y) : (B p : AddCircle P) = cut V p :=
    congr_fun (cov.liftHomotopy_lifts (cut V) M _) p
  have finalA : A (1,x) = A (1,y) := cov.const_of_comp
    (A.continuous.comp (continuous_const.prodMk continuous_id))
    (fun a b ↦ ((ha (1,a)).trans (cut_one U a)).trans
      (((ha (1,b)).trans (cut_one U b)).symm)) x y
  have finalB : B (1,x) = B (1,y) := cov.const_of_comp
    (B.continuous.comp (continuous_const.prodMk continuous_id))
    (fun a b ↦ ((hb (1,a)).trans (cut_one V a)).trans
      (((hb (1,b)).trans (cut_one V b)).symm)) x y
  have seam (z : Y) (hz : U z = V z) :
      A (0,z) - B (0,z) = A (1,z) - B (1,z) := by
    have hc (t : unitInterval) : ((A (t,z) - B (t,z) : ℝ) : AddCircle P) = 0 := by
      rw [AddCircle.coe_sub, ha, hb]
      change H (t, U z) - g (U z) - (H (t, V z) - g (V z)) = 0
      rw [hz, sub_self]
    exact cov.const_of_comp
      ((A.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (B.continuous.comp (continuous_id.prodMk continuous_const)))
      (fun a b ↦ (hc a).trans (hc b).symm) 0 1
  calc
    L x - M x = A (0,x) - B (0,x) := by
      rw [cov.liftHomotopy_zero (cut U) L _, cov.liftHomotopy_zero (cut V) M _]
    _ = A (0,y) - B (0,y) := by rw [seam x hx, seam y hy, finalA, finalB]
    _ = L y - M y := by
      rw [cov.liftHomotopy_zero (cut U) L _, cov.liftHomotopy_zero (cut V) M _]

private theorem cuffTwist_angle_upper {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ)
    (n : ℤ) (z : zH) :
    cuffSurfaceAngle (zr hδ hpos n (qm qB z)) =
      cuffSurfaceAngle (qm qB z) +
        cuffShift δ n (qE (qP qA z)) := by
  by_cases hb : qm qB z ∈ qQ δ
  · rw [cuffTwist_in_band hδ hpos n hb]
    have h := congrArg Prod.fst (zZ hδ n ⟨_,hb⟩)
    change cuffSurfaceAngle _ = _ at h
    exact h.trans (congrArg (fun v ↦ cuffSurfaceAngle (qm qB z) +
      cuffShift δ n v) (cuffNormal_upper hδ z hb))
  · have hp : δ < qE (qP qA z) := lt_of_not_ge hb
    have hp' : δ / 2 ≤ qE (qn (qm qB z)) := by
      change δ / 2 ≤ qE (qP qA z)
      linarith
    rw [cuffTwist_fix hδ hpos n hp',
      cuffShift_of_large_abs hpos n (by rw [abs_of_nonneg (cuffTransverse_nonneg _)]; linarith),
      add_zero]

private theorem cuffTwist_angle_lower {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ)
    (n : ℤ) (z : zH) :
    cuffSurfaceAngle (zr hδ hpos n (qy qB z)) =
      cuffSurfaceAngle (qy qB z) +
        cuffShift δ n (-qE (qP qA z)) := by
  by_cases hb : qy qB z ∈ qQ δ
  · rw [cuffTwist_in_band hδ hpos n hb]
    have h := congrArg Prod.fst (zZ hδ n ⟨_,hb⟩)
    change cuffSurfaceAngle _ = _ at h
    exact h.trans (congrArg (fun v ↦ cuffSurfaceAngle (qy qB z) +
      cuffShift δ n v) (cuffNormal_lower hδ z hb))
  · have hp : δ < qE (qP qA z) := lt_of_not_ge hb
    have hp' : δ / 2 ≤ qE (qn (qy qB z)) := by
      change δ / 2 ≤ qE (qP qA z)
      linarith
    rw [cuffTwist_fix hδ hpos n hp',
      cuffShift_of_large_abs hpos n (by rw [abs_neg, abs_of_nonneg (cuffTransverse_nonneg _)]; linarith),
      add_zero]

private theorem cuffTwist_observed_distinct {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ)
    {n m : ℤ} (hne : n ≠ m) :
    ¬ (cuffSurfaceAngle.comp (zr hδ hpos n)).Homotopic
      (cuffSurfaceAngle.comp (zr hδ hpos m)) := by
  intro h
  let x := qm qA (qR 5)
  let y := qm qA (qR 1)
  have hg5 : qB x = 0 := hexGreen_eq_zero.2
    ⟨5, Or.inr (Or.inr rfl), qv 5⟩
  have hg1 : qB y = 0 := hexGreen_eq_zero.2
    ⟨1, Or.inl rfl, qv 1⟩
  have same (z : zH) (hz : qB z = 0) :
      qm qB z = qy qB z :=
    Subtype.ext (Prod.ext rfl (by change qB z = -qB z; rw [hz, neg_zero]))
  let v : C(zH, ℝ) := ⟨fun z ↦ qE (qP qA z),
    zo.comp (qm qB).continuous⟩
  let c : ℝ := ((n : ℝ) - (m : ℝ)) * qk
  let L : C(zH,ℝ) := ⟨fun z ↦ c * cuffBump δ (v z),
    continuous_const.mul ((cuffBump_contDiff δ).continuous.comp v.continuous)⟩
  let M : C(zH,ℝ) := ⟨fun z ↦ c * cuffBump δ (-v z),
    continuous_const.mul ((cuffBump_contDiff δ).continuous.comp v.continuous.neg)⟩
  have diff (r : ℝ) : cuffShift δ n r - cuffShift δ m r =
      ((c * cuffBump δ r : ℝ) : AddCircle qk) := by
    rw [cuffShift, cuffShift, ← AddCircle.coe_sub, show
      (n : ℝ) * qk * cuffBump δ r - (m : ℝ) * qk * cuffBump δ r =
        c * cuffBump δ r by dsimp only [c]; ring]
  have hd := circle_observer_lifts h (qm qB) (qy qB)
    x y (same x hg5) (same y hg1) L M (fun z ↦ by
      change cuffSurfaceAngle (zr hδ hpos n (qm qB z)) -
        cuffSurfaceAngle (zr hδ hpos m (qm qB z)) = _
      rw [cuffTwist_angle_upper, cuffTwist_angle_upper, add_sub_add_left_eq_sub]
      exact diff _) (fun z ↦ by
      change cuffSurfaceAngle (zr hδ hpos n (qy qB z)) -
        cuffSurfaceAngle (zr hδ hpos m (qy qB z)) = _
      rw [cuffTwist_angle_lower, cuffTwist_angle_lower, add_sub_add_left_eq_sub]
      exact diff _)
  have hvx : v x = 0 := (cuffTransverse_zero_iff _).2 (qv 5)
  have hvy : δ < v y := by
    by_contra! hy
    have hfar := cuffBandBound_far hδ hy 1 (Or.inl rfl)
    change _ < qJ 1 (qR 1) at hfar
    rw [qv 1] at hfar
    norm_num at hfar
  change c * cuffBump δ (v x) - c * cuffBump δ (-v x) =
    c * cuffBump δ (v y) - c * cuffBump δ (-v y) at hd
  rw [hvx, neg_zero, sub_self, cuffBump_one hpos (by linarith),
    cuffBump_zero hpos (by linarith), mul_one, mul_zero, sub_zero] at hd
  have hc : (n : ℝ) - (m : ℝ) = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_right cuffPeriod_positive.out.ne'
  exact hne (by exact_mod_cast sub_eq_zero.mp hc)


private def cuffNonzeroPlane : Set Coordinates := {z | z ≠ 0}

private theorem cuffNonzeroPlane_open : IsOpen cuffNonzeroPlane :=
  isOpen_ne_fun continuous_id continuous_const

private def cuffPlaneComplex (z : Coordinates) : ℂ :=
  Complex.equivRealProdCLM.symm (z 0, z 1)

private theorem cuffPlaneComplex_continuous : Continuous cuffPlaneComplex :=
  Complex.equivRealProdCLM.symm.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))

private theorem cuffPlaneComplex_ne_zero (z : cuffNonzeroPlane) : cuffPlaneComplex z ≠ 0 := by
  intro hz
  change Complex.equivRealProdCLM.symm ((z : Coordinates) 0, (z : Coordinates) 1) = 0 at hz
  have hp : ((z : Coordinates) 0, (z : Coordinates) 1) = 0 :=
    Complex.equivRealProdCLM.symm.injective (by simpa only [map_zero] using hz)
  apply z.property
  funext i
  fin_cases i
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp

private def cuffCircleEmbed : C(Circle, cuffNonzeroPlane) := by
  let F (z : Circle) : Coordinates := ![(z : ℂ).re, (z : ℂ).im]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  have hmem (z : Circle) : F z ∈ cuffNonzeroPlane := by
    intro h
    apply z.coe_ne_zero
    apply Complex.ext
    · exact congr_fun h 0
    · exact congr_fun h 1
  exact ⟨fun z ↦ ⟨F z, hmem z⟩, hF.subtype_mk hmem⟩

private def cuffCircleRetract : C(cuffNonzeroPlane, Circle) := by
  let F (z : cuffNonzeroPlane) := cuffPlaneComplex z / (‖cuffPlaneComplex z‖ : ℂ)
  have hc : Continuous (fun z : cuffNonzeroPlane ↦ cuffPlaneComplex z) :=
    cuffPlaneComplex_continuous.comp continuous_subtype_val
  have hF : Continuous F := hc.div (Complex.continuous_ofReal.comp hc.norm)
    (fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (cuffPlaneComplex_ne_zero z)))
  have hmem (z : cuffNonzeroPlane) : F z ∈ Submonoid.unitSphere ℂ := by
    change F z ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, show F z = cuffPlaneComplex z / (‖cuffPlaneComplex z‖ : ℂ) from rfl,
      norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (cuffPlaneComplex_ne_zero z))]
  exact ⟨fun z ↦ ⟨F z, hmem z⟩, hF.subtype_mk hmem⟩

private theorem cuffCircleRetract_embed (z : Circle) :
    cuffCircleRetract (cuffCircleEmbed z) = z := by
  apply Subtype.ext
  have hz : cuffPlaneComplex (cuffCircleEmbed z) = z := by
    apply Complex.equivRealProdCLM.injective
    change Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm ((z : ℂ).re, (z : ℂ).im)) =
      ((z : ℂ).re, (z : ℂ).im)
    exact Complex.equivRealProdCLM.apply_symm_apply _
  change cuffPlaneComplex (cuffCircleEmbed z) / (‖cuffPlaneComplex (cuffCircleEmbed z)‖ : ℂ) = z
  rw [hz, z.norm_coe, Complex.ofReal_one, div_one]


end CuffCoordinates

private instance hexSurfaceCharted : ChartedSpace Coordinates HexSurface := hexChartedSpace
private instance hexSurfaceManifold : IsManifold surfaceModel ∞ HexSurface := hexIsManifold

section UniverseTransfer

open CategoryTheory.Limits
open scoped Simplicial

private def singularFinsupp (X : TopCat.{u}) (n : ℕ) :
    (qV X).X n ≃ₗ[ℂ] (zG X n →₀ ℂ) := by
  classical
  let f : (qV X).X n ⟶ ModuleCat.of ℂ (zG X n →₀ ℂ) :=
    singularLift (fun σ ↦ Finsupp.single σ 1)
  let g : (zG X n →₀ ℂ) →ₗ[ℂ] (qV X).X n :=
    Finsupp.linearCombination ℂ ql
  have hfg : g.comp f.hom = LinearMap.id := by
    have h : f ≫ ModuleCat.ofHom g = 𝟙 _ := by
      apply singular_hom_ext
      intro σ
      change g (f (ql σ)) = ql σ
      rw [show f (ql σ) = Finsupp.single σ 1 from
        zt _ σ]
      simp [g, Finsupp.linearCombination_single]
    exact congrArg ModuleCat.Hom.hom h
  have hgf : f.hom.comp g = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro σ a
    change f (g (Finsupp.single σ a)) = _
    rw [show g (Finsupp.single σ a) = a • ql σ from
      Finsupp.linearCombination_single _ _ _]
    change f.hom (a • ql σ) = _
    rw [map_smul]
    change a • f (ql σ) = _
    rw [show f (ql σ) = Finsupp.single σ 1 from
      zt _ σ, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  exact LinearEquiv.ofLinear f.hom g hgf hfg

private theorem singularFinsupp_generator {X : TopCat.{u}} {n : ℕ} (σ : zG X n) :
    singularFinsupp X n (ql σ) = Finsupp.single σ 1 :=
  zt _ σ

private def singularCellHomeo {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (n : ℕ) :
    zG X n ≃ zG Y n :=
  (X.toSSetObjEquiv _).trans (((Homeomorph.refl _).continuousMapCongr e).trans
    (Y.toSSetObjEquiv _).symm)

private theorem singularCellHomeo_face {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y)
    {n : ℕ} (i : Fin (n + 2)) (σ : zG X (n + 1)) :
    singularCellHomeo e n ((TopCat.toSSet.obj X).δ i σ) =
      (TopCat.toSSet.obj Y).δ i (singularCellHomeo e (n + 1) σ) := by
  apply (Y.toSSetObjEquiv _).injective
  ext z : 1
  simp only [singularCellHomeo, Equiv.trans_apply, Equiv.apply_symm_apply,
    Homeomorph.continuousMapCongr_apply, ContinuousMap.comp_apply, Homeomorph.refl_symm,
    Homeomorph.refl_apply, TopCat.toSSetObjEquiv_δ_apply]
  rfl

private def singularDegreeHomeo {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (n : ℕ) :
    (qV Y).X n ≃ₗ[ℂ] ULift.{u} ((qV X).X n) :=
  (singularFinsupp Y n).trans ((Finsupp.domLCongr (singularCellHomeo e n).symm).trans
    ((singularFinsupp X n).symm.trans ULift.moduleEquiv.symm))

private theorem singularDegreeHomeo_generator {X : TopCat.{0}} {Y : TopCat.{u}}
    (e : X ≃ₜ Y) {n : ℕ} (σ : zG Y n) :
    singularDegreeHomeo e n (ql σ) =
      ULift.up (ql ((singularCellHomeo e n).symm σ)) := by
  simp only [singularDegreeHomeo, LinearEquiv.trans_apply]
  rw [singularFinsupp_generator, Finsupp.domLCongr_single,
    ← singularFinsupp_generator, LinearEquiv.symm_apply_apply]
  rfl

private abbrev liftedModule : ModuleCat.{0} ℂ ⥤ ModuleCat.{u} ℂ :=
  ModuleCat.uliftFunctor.{u,0} ℂ

private def singularChainsHomeo {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) :
    qV Y ≅ (liftedModule.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (qV X) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (singularDegreeHomeo e i).toModuleIso) ?_
  intro i j hij
  have heq : j + 1 = i := hij
  subst i
  apply singular_hom_ext
  intro σ
  obtain ⟨τ, rfl⟩ := (singularCellHomeo e (j + 1)).surjective σ
  change ULift.up ((qV X).d (j + 1) j
      (singularDegreeHomeo e (j + 1)
        (ql (singularCellHomeo e (j + 1) τ))).down) =
    singularDegreeHomeo e j ((qV Y).d (j + 1) j
      (ql (singularCellHomeo e (j + 1) τ)))
  rw [singularDegreeHomeo_generator, Equiv.symm_apply_apply, ULift.down_up,
    singularGenerator_d, singularGenerator_d, map_sum]
  apply ULift.down_injective
  change _ = (ULift.moduleEquiv (R := ℂ)) _
  rw [ULift.down_up, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, ← singularCellHomeo_face, singularDegreeHomeo_generator, Equiv.symm_apply_apply]
  rfl

private def singularHomologyHomeo {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (n : ℕ) :
    homology n Y ≃ₗ[ℂ] homology n X := by
  let F := liftedModule.{u}
  let K := qV X
  let L := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  have e₁ : homology n Y ≅ L.homology n :=
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (singularChainsHomeo e)
  have e₂ : L.homology n ≅ F.obj (homology n X) :=
    (K.sc n).mapHomologyIso F
  exact (e₁ ≪≫ e₂).toLinearEquiv.trans ULift.moduleEquiv

private def liftedChart {S : Type} [TopologicalSpace S] (e : OpenPartialHomeomorph S Coordinates) :
    OpenPartialHomeomorph (ULift.{u} S) Coordinates :=
  (Homeomorph.ulift : ULift.{u} S ≃ₜ S).transOpenPartialHomeomorph e

private instance liftedChartedSpace {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] :
    ChartedSpace Coordinates (ULift.{u} S) where
  atlas := liftedChart '' atlas Coordinates S
  chartAt p := liftedChart (chartAt Coordinates p.down)
  mem_chart_source p := mem_chart_source Coordinates p.down
  chart_mem_atlas p := ⟨_, chart_mem_atlas Coordinates p.down, rfl⟩

private theorem liftedChart_trans {S : Type} [TopologicalSpace S]
    (e f : OpenPartialHomeomorph S Coordinates) :
    (liftedChart.{u} e).symm.trans (liftedChart.{u} f) = e.symm.trans f := by
  let h : ULift.{u} S ≃ₜ S := Homeomorph.ulift
  change (h.transOpenPartialHomeomorph e).symm.trans (h.transOpenPartialHomeomorph f) = _
  rw [Homeomorph.transOpenPartialHomeomorph_eq_trans,
    Homeomorph.transOpenPartialHomeomorph_eq_trans, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc h.toOpenPartialHomeomorph.symm h.toOpenPartialHomeomorph f]
  change e.symm.trans ((h.symm.toOpenPartialHomeomorph.trans h.toOpenPartialHomeomorph).trans f) = _
  rw [← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self]
  change e.symm.trans ((OpenPartialHomeomorph.refl S).trans f) = _
  rw [OpenPartialHomeomorph.refl_trans]

private instance liftedIsManifold {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S]
    [IsManifold surfaceModel ∞ S] : IsManifold surfaceModel ∞ (ULift.{u} S) where
  compatible := by
    rintro _ _ ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩
    rw [liftedChart_trans]
    exact HasGroupoid.compatible he hf

private theorem lift_chart_eventually_id {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S]
    (p : S) :
    ((chartAt Coordinates p : S → Coordinates) ∘ (chartAt Coordinates p).symm)
      =ᶠ[𝓝 (chartAt Coordinates p p)] id := by
  let e := chartAt Coordinates p
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source Coordinates p))] with z hz
  exact e.right_inv hz

private theorem lift_down_smooth {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] :
    ContMDiff surfaceModel surfaceModel ∞ (ULift.down : ULift.{u} S → S) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨Homeomorph.ulift.continuous.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ ((chartAt Coordinates p.down : S → Coordinates) ∘
    (chartAt Coordinates p.down).symm) (range surfaceModel) (chartAt Coordinates p.down p.down)
  exact (contDiffAt_id.congr_of_eventuallyEq (lift_chart_eventually_id p.down)).contDiffWithinAt

private theorem lift_up_smooth {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] :
    ContMDiff surfaceModel surfaceModel ∞ (ULift.up : S → ULift.{u} S) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨Homeomorph.ulift.symm.continuous.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ ((chartAt Coordinates p : S → Coordinates) ∘
    (chartAt Coordinates p).symm) (range surfaceModel) (chartAt Coordinates p p)
  exact (contDiffAt_id.congr_of_eventuallyEq (lift_chart_eventually_id p)).contDiffWithinAt

private theorem lift_down_mfderiv {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S]
    (p : ULift.{u} S) :
    mfderiv surfaceModel surfaceModel (ULift.down : ULift.{u} S → S) p =
      ContinuousLinearMap.id ℝ Coordinates := by
  apply HasMFDerivAt.mfderiv
  refine ⟨Homeomorph.ulift.continuous.continuousAt, ?_⟩
  change HasFDerivWithinAt ((chartAt Coordinates p.down : S → Coordinates) ∘
    (chartAt Coordinates p.down).symm) (ContinuousLinearMap.id ℝ Coordinates)
    (range surfaceModel) (chartAt Coordinates p.down p.down)
  exact ((hasFDerivAt_id _).congr_of_eventuallyEq (lift_chart_eventually_id p.down)).hasFDerivWithinAt

private def liftedDiffeomorph {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S]
    (f : SurfaceDiffeomorph S) : SurfaceDiffeomorph (ULift.{u} S) where
  toFun p := ULift.up (f p.down)
  invFun p := ULift.up (f.symm p.down)
  left_inv p := congrArg ULift.up (f.left_inv p.down)
  right_inv p := congrArg ULift.up (f.right_inv p.down)
  contMDiff_toFun := lift_up_smooth.comp (f.contMDiff.comp lift_down_smooth)
  contMDiff_invFun := lift_up_smooth.comp (f.symm.contMDiff.comp lift_down_smooth)

private theorem liftedChart_symm_mfderiv {S : Type} [TopologicalSpace S]
    [ChartedSpace Coordinates S] [IsManifold surfaceModel ∞ S] (p : ULift.{u} S)
    {z : Coordinates} (hz : z ∈ (chartAt Coordinates p.down).target) :
    mfderiv surfaceModel surfaceModel (chartAt Coordinates p).symm z =
      mfderiv surfaceModel surfaceModel (chartAt Coordinates p.down).symm z := by
  let e := chartAt Coordinates p
  have hz' : z ∈ e.target := hz
  have hs : ContMDiffAt surfaceModel surfaceModel ∞ e.symm z := by
    exact contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := surfaceModel) (n := ∞) p) hz'
  have hD := hs.mdifferentiableAt (by simp)
  have h := mfderiv_comp z (lift_down_smooth.mdifferentiableAt (by simp) (x := e.symm z)) hD
  change mfderiv surfaceModel surfaceModel (chartAt Coordinates p.down).symm z =
    (mfderiv surfaceModel surfaceModel (ULift.down : ULift.{u} S → S) (e.symm z)).comp
      (mfderiv surfaceModel surfaceModel e.symm z) at h
  rw [lift_down_mfderiv] at h
  ext v
  have hv := congrArg (fun D : Coordinates →L[ℝ] Coordinates ↦ D v) h
  exact hv.symm

private def liftedInner {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S]
    [IsManifold surfaceModel ∞ S] (g : SurfaceMetric S) (p : ULift.{u} S) :
    TangentSpace surfaceModel p →L[ℝ] TangentSpace surfaceModel p →L[ℝ] ℝ :=
  g.inner p.down

set_option synthInstance.maxHeartbeats 200000 in
private theorem liftedInner_smooth {S : Type} [TopologicalSpace S]
    [ChartedSpace Coordinates S] [IsManifold surfaceModel ∞ S] (g : SurfaceMetric S) :
    ContMDiff surfaceModel (surfaceModel.prod 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)) ∞
      (fun p : ULift.{u} S ↦ Bundle.TotalSpace.mk' (Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)
        p (liftedInner g p)) := by
  intro p
  rw [contMDiffAt_hom_bundle]
  have h := g.contMDiff p.down
  rw [contMDiffAt_hom_bundle] at h
  refine ⟨contMDiffAt_id, ?_⟩
  apply (h.2.comp p (lift_down_smooth p)).congr_of_eventuallyEq
  let e := chartAt Coordinates p
  let e₀ := chartAt Coordinates p.down
  filter_upwards [e.open_source.mem_nhds (mem_chart_source Coordinates p)] with w hw
  have hw₀ : w.down ∈ e₀.source := hw
  ext v v'
  have hb : w ∈ (trivializationAt Coordinates (TangentSpace surfaceModel : ULift.{u} S → Type) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hb₀ : w.down ∈ (trivializationAt Coordinates (TangentSpace surfaceModel : S → Type) p.down).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  simp only [Function.comp_apply]
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _),
    inCoordinates_apply_eq₂ hb₀ hb₀ (Set.mem_univ _)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  simp only [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hb,
    ← Bundle.Trivialization.symmL_apply (R := ℝ) _ hb₀,
    TangentBundle.symmL_trivializationAt hw, TangentBundle.symmL_trivializationAt hw₀,
    show range surfaceModel = univ by simp, mfderivWithin_univ]
  change g.inner w.down (mfderiv surfaceModel surfaceModel e.symm (e₀ w.down) v)
      (mfderiv surfaceModel surfaceModel e.symm (e₀ w.down) v') =
    g.inner w.down (mfderiv surfaceModel surfaceModel e₀.symm (e₀ w.down) v)
      (mfderiv surfaceModel surfaceModel e₀.symm (e₀ w.down) v')
  rw [liftedChart_symm_mfderiv p (e₀.map_source hw₀)]
  rfl

private def liftedMetric {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S]
    [IsManifold surfaceModel ∞ S] (g : SurfaceMetric S) : SurfaceMetric (ULift.{u} S) where
  inner := liftedInner g
  symm p := g.symm p.down
  pos p := g.pos p.down
  isVonNBounded p := g.isVonNBounded p.down
  contMDiff := liftedInner_smooth g

private theorem liftedMetric_coordinates {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S]
    [IsManifold surfaceModel ∞ S] (g : SurfaceMetric S) (p : ULift.{u} S) :
    coordinateMetric (liftedMetric g) p =ᶠ[𝓝 (chartAt Coordinates p.down p.down)]
      coordinateMetric g p.down := by
  let e := chartAt Coordinates p
  let e₀ := chartAt Coordinates p.down
  filter_upwards [e₀.open_target.mem_nhds (e₀.map_source (mem_chart_source Coordinates p.down))]
    with z hz
  ext i j
  change g.inner (e₀.symm z)
      (mfderiv surfaceModel surfaceModel e.symm z (Pi.single i 1))
      (mfderiv surfaceModel surfaceModel e.symm z (Pi.single j 1)) =
    g.inner (e₀.symm z)
      (mfderiv surfaceModel surfaceModel e₀.symm z (Pi.single i 1))
      (mfderiv surfaceModel surfaceModel e₀.symm z (Pi.single j 1))
  rw [liftedChart_symm_mfderiv p hz]
  rfl

end UniverseTransfer

private def cuffAngleCircle : AddCircle qk ≃ₜ Circle :=
  AddCircle.homeomorphCircle cuffPeriod_positive.out.ne'

private def cuffAngleEncode : C(AddCircle qk, cuffNonzeroPlane) :=
  cuffCircleEmbed.comp ⟨cuffAngleCircle, cuffAngleCircle.continuous⟩

private def cuffAngleDecode : C(cuffNonzeroPlane, AddCircle qk) :=
  (⟨cuffAngleCircle.symm, cuffAngleCircle.symm.continuous⟩ :
    C(Circle, AddCircle qk)).comp cuffCircleRetract

private theorem cuffAngleDecode_encode (a : AddCircle qk) :
    cuffAngleDecode (cuffAngleEncode a) = a := by
  change cuffAngleCircle.symm (cuffCircleRetract (cuffCircleEmbed (cuffAngleCircle a))) = a
  rw [cuffCircleRetract_embed, Homeomorph.symm_apply_apply]

private theorem cuff_involution_observers_distinct {δ : ℝ} (hδ : qx δ) (hpos : 0 < δ)
    {n m : ℤ} (hne : n ≠ m) :
    ¬ (cuffSurfaceAngle.comp (asContinuousMap (cuffInvolution hδ hpos n))).Homotopic
      (cuffSurfaceAngle.comp (asContinuousMap (cuffInvolution hδ hpos m))) := by
  intro h
  let R := asContinuousMap hexSurfaceRedReflection
  have hh := h.comp (ContinuousMap.Homotopic.refl R)
  have heq (k : ℤ) :
      (cuffSurfaceAngle.comp (asContinuousMap (cuffInvolution hδ hpos k))).comp R =
        cuffSurfaceAngle.comp (zr hδ hpos k) := by
    ext z
    change cuffSurfaceAngle (zr hδ hpos k (zC (zC z))) =
      cuffSurfaceAngle (zr hδ hpos k z)
    have hr : zC (zC z) = z :=
      Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (neg_neg _))) rfl)
    rw [hr]
  rw [heq, heq] at hh
  exact cuffTwist_observed_distinct hδ hpos hne hh

end OMA

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190657.main) := by
  intro proposed
  obtain ⟨δ, hpos, hδ⟩ := OMA.cuffParam_band_exists
  let X := ULift.{_} OMA.HexSurface
  have specialize := @proposed X
  let e : X ≃ₜ OMA.HexSurface := Homeomorph.ulift
  letI : T2Space X := e.isEmbedding.t2Space
  letI : CompactSpace X := e.symm.surjective.compactSpace e.symm.continuous
  letI : SecondCountableTopology X := e.secondCountableTopology
  letI : ConnectedSpace X := e.symm.surjective.connectedSpace e.symm.continuous
  have hdim (k : ℕ) : Module.finrank ℂ (homology k X) =
      Module.finrank ℂ (homology k OMA.HexSurface) :=
    (OMA.singularHomologyHomeo (X := TopCat.of OMA.HexSurface) (Y := TopCat.of X)
      e.symm k).finrank_eq
  have oriented : Module.finrank ℂ (homology 2 X) = 1 :=
    (hdim 2).trans OMA.hexSurface_finrank_second
  have genus : 4 ≤ Module.finrank ℂ (homology 1 X) :=
    (hdim 1).symm ▸ OMA.hexSurface_finrank_first_lower
  let g : SurfaceMetric X := OMA.liftedMetric OMA.hexMetric
  have neg (p : X) : gaussianCurvature g p < 0 := by
    have hg := (OMA.liftedMetric_coordinates OMA.hexMetric p).trans (OMA.hexMetric_coordinates p.down)
    have hp : (chartAt Coordinates p p) 1 ≠ 0 :=
      (OMA.hexChartAt_height p.down p.down (mem_chart_source Coordinates p.down)).ne'
    rw [OMA.curvature_of_half_plane_charts g p hp hg]
    norm_num
  let f (n : ℕ) : SurfaceDiffeomorph X :=
    OMA.liftedDiffeomorph (OMA.cuffInvolution hδ hpos (n : ℤ))
  have inv (n : ℕ) : Function.Involutive (f n) := fun p ↦
    congrArg ULift.up (OMA.cuffInvolution_involutive hδ hpos (n : ℤ) p.down)
  have approx (n : ℕ) : ∃ h : SurfaceDiffeomorph X,
      (asContinuousMap h).Homotopic (asContinuousMap (f n)) ∧ geometricDilatation g h < 2 := by
    obtain ⟨h, hH, hb⟩ := @specialize inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance oriented genus (f n) g neg 1 zero_lt_one
    have hd : homologicalDilatation (f n) ≤ 1 :=
      OMA.homological_dilatation_le_one_of_involutive _ (inv n)
    exact ⟨h, hH, hb.trans_le (by linarith only [hd])⟩
  let down : C(X, OMA.HexSurface) := ⟨e, e.continuous⟩
  let up : C(OMA.HexSurface, X) := ⟨e.symm, e.symm.continuous⟩
  let q := OMA.cuffAngleEncode.comp (OMA.cuffSurfaceAngle.comp down)
  choose h hh hbound using approx
  letI := OMA.surfaceEMetric g
  obtain ⟨m, n, hmn, hHom⟩ := OMA.observed_lipschitz_maps_homotopic OMA.cuffNonzeroPlane_open q
    (fun n ↦ asContinuousMap (h n))
    (fun n ↦ OMA.geometric_dilatation_lipschitz g (h n) (hbound n))
  have pq (k : ℕ) : (q.comp (asContinuousMap (h k))).Homotopic (q.comp (asContinuousMap (f k))) :=
    (ContinuousMap.Homotopic.refl q).comp (hh k)
  have h' := (pq m).symm.trans (hHom.trans (pq n))
  have h'' := (ContinuousMap.Homotopic.refl OMA.cuffAngleDecode).comp
    (h'.comp (ContinuousMap.Homotopic.refl up))
  have heq (k : ℕ) :
      OMA.cuffAngleDecode.comp ((q.comp (asContinuousMap (f k))).comp up) =
        OMA.cuffSurfaceAngle.comp (asContinuousMap (OMA.cuffInvolution hδ hpos (k : ℤ))) := by
    ext z
    exact OMA.cuffAngleDecode_encode _
  rw [heq, heq] at h''
  exact OMA.cuff_involution_observers_distinct hδ hpos (by exact_mod_cast hmn) h''
