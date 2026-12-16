import OMAReductions.R_Erdos1038_erdos_1038_parts_ii_R1
import Mathlib

/-!
Separate the transport and finite sampling from the two outer
dual witnesses in Section 2 of Tao, Superlevel Sets of Logarithmic
Potentials (December 27, 2025). The origin is a selected point of the
large sublevel set after reflection and translation.
-/

-- Credit: @dk8827

section

open MeasureTheory Set
open scoped ENNReal

open Filter MeasureTheory Finset Set
open scoped BigOperators Topology ENNReal

namespace OMA.LogPotentialSampling

theorem finite_certificate (E : Set ℝ) (n : ℕ) (r : Fin n → ℝ) (μ : Measure ℝ)
    (hμ : IsProbabilityMeasure μ) (hE : μ Eᶜ = 0)
    (hlog : ∀ i, μ {r i} = 0 ∧ Integrable (fun x => Real.log |x - r i|) μ ∧
      0 < ∫ x, Real.log |x - r i| ∂μ) :
    ∃ (k : ℕ) (w : Fin (k + 1) → ℝ), (∀ j, w j ∈ E) ∧
      ∀ i, 1 ≤ ∏ j, |w j - r i| := by
  classical
  let _ : IsProbabilityMeasure μ := hμ
  let D := {x ∈ E | ∀ i, x ≠ r i}
  have haE : ∀ᵐ x ∂μ, x ∈ E := ae_iff.2 hE
  have haD : ∀ᵐ x ∂μ, x ∈ D := by
    have hd : ∀ i, ∀ᵐ x ∂μ, x ≠ r i := fun i => by
      rw [ae_iff]
      rw [show {x : ℝ | ¬ x ≠ r i} = {r i} by ext x; simp]
      exact (hlog i).1
    exact haE.and (ae_all_iff.2 hd)
  obtain ⟨x₀, hx₀⟩ := haD.exists
  by_cases hn : 0 < n
  swap
  · obtain rfl : n = 0 := by omega
    exact ⟨0, fun _ => x₀, fun _ => hx₀.1, fun i => i.elim0⟩
  let F : ℝ → Fin n → ℝ := fun x i => Real.log |x - r i|
  have hcoord (i : Fin n) : Integrable (fun x => F x i) μ := (hlog i).2.1
  let C := convexHull ℝ (F '' D)
  have hconv : Convex ℝ (closure C) := (convex_convexHull ℝ (F '' D)).closure
  have hFc : ∀ᵐ x ∂μ, F x ∈ closure C := haD.mono fun x hx =>
    subset_closure (subset_convexHull ℝ _ (mem_image_of_mem F hx))
  have hclose := hconv.integral_mem isClosed_closure hFc (Integrable.of_eval hcoord)
  let U : Set (Fin n → ℝ) := ⋂ i, {v | 0 < v i}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i)
  have hmean : (∫ x, F x ∂μ) ∈ U := by
    apply mem_iInter.2
    intro i
    change 0 < (∫ x, F x ∂μ) i
    rw [eval_integral hcoord]
    exact (hlog i).2.2
  obtain ⟨v, hvU, hvC⟩ := (mem_closure_iff_nhds.1 hclose U (hU.mem_nhds hmean))
  change v ∈ convexHull ℝ (F '' D) at hvC
  rw [_root_.convexHull_eq] at hvC
  obtain ⟨I, T, a, z, ha, hasum, hz, hv⟩ := hvC
  have hz' : ∀ j ∈ T, ∃ y ∈ D, F y = z j := fun j hj => hz j hj
  choose y hy hzEq using hz'
  let Y (j : I) := if hj : j ∈ T then y j hj else x₀
  have hY (j : I) (hj : j ∈ T) : Y j ∈ D := by simpa [Y, hj] using hy j hj
  have hYZ (j : I) (hj : j ∈ T) : F (Y j) = z j := by simpa [Y, hj] using hzEq j hj
  have hv' : (∑ j ∈ T, a j • z j) = v := by simpa [Finset.centerMass, hasum] using hv
  let A (i : Fin n) := ∑ j ∈ T, a j * F (Y j) i
  have hA (i : Fin n) : 0 < A i := by
    have he : A i = v i := by
      rw [← hv']
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun j hj => by rw [hYZ j hj]
    rw [he]
    exact mem_iInter.1 hvU i
  have hlarge (i : Fin n) : ∀ᶠ M : ℕ in atTop,
      (∑ j ∈ T, |F (Y j) i|) < (M : ℝ) * A i := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((∑ j ∈ T, |F (Y j) i|) / A i)
    filter_upwards [eventually_ge_atTop M₀] with M hM
    exact (div_lt_iff₀ (hA i)).1 (hM₀.trans_le (by exact_mod_cast hM))
  obtain ⟨M, hM, hMlarge⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (eventually_all.2 hlarge)).exists
  let b (j : I) := ⌈(M : ℝ) * a j⌉₊
  have hround (j : I) (hj : j ∈ T) (i : Fin n) :
      (M : ℝ) * a j * F (Y j) i - |F (Y j) i| ≤ (b j : ℝ) * F (Y j) i := by
    have hlo : (M : ℝ) * a j ≤ b j := Nat.le_ceil _
    have hhi : (b j : ℝ) < (M : ℝ) * a j + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) (ha j hj))
    have hdist : |(b j : ℝ) - (M : ℝ) * a j| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 hlo)]
      linarith
    have hbound : |((b j : ℝ) - (M : ℝ) * a j) * F (Y j) i| ≤ |F (Y j) i| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hdist
    have hs := (neg_le_abs _).trans hbound
    nlinarith only [hs]
  have hsum (i : Fin n) : 0 < ∑ j ∈ T, (b j : ℝ) * F (Y j) i := by
    have hh := sum_le_sum fun j hj => hround j hj i
    simp_rw [mul_assoc] at hh
    rw [sum_sub_distrib, ← mul_sum] at hh
    exact (sub_pos.2 (hMlarge i)).trans_le hh
  let K : Multiset ℝ := ∑ j ∈ T, Multiset.replicate (b j) (Y j)
  have hKD (x : ℝ) (hx : x ∈ K) : x ∈ D := by
    obtain ⟨j, hj, hxj⟩ := Multiset.mem_sum.1 hx
    have he : x = Y j := (Multiset.mem_replicate.1 hxj).2
    exact he.symm ▸ hY j hj
  have hKlogs (i : Fin n) :
      (K.map fun x => F x i).sum = ∑ j ∈ T, (b j : ℝ) * F (Y j) i := by
    have aux (S : Finset I) :
        ((∑ j ∈ S, Multiset.replicate (b j) (Y j)).map fun x => F x i).sum =
          ∑ j ∈ S, (b j : ℝ) * F (Y j) i := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih =>
        rw [sum_insert hj, sum_insert hj, Multiset.map_add, Multiset.sum_add, ih,
          Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    exact aux T
  let W := K.toList
  have hW : 0 < W.length := by
    by_contra! hh
    have hh' : K = 0 := by
      apply Multiset.card_eq_zero.1
      simpa [W] using (show W.length = 0 by omega)
    have hz := (hKlogs ⟨0, hn⟩).symm
    rw [hh'] at hz
    simp at hz
    linarith only [hsum ⟨0, hn⟩, hz]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hW.ne'
  let w : Fin (k + 1) → ℝ := fun j => W.get ⟨j, by omega⟩
  have hwM (j : Fin (k + 1)) : w j ∈ K := Multiset.mem_toList.1 (List.get_mem _ _)
  refine ⟨k, w, fun j => (hKD _ (hwM j)).1, fun i => ?_⟩
  have hne (j : Fin (k + 1)) : |w j - r i| ≠ 0 :=
    abs_ne_zero.2 (sub_ne_zero.2 ((hKD _ (hwM j)).2 i))
  have hlogs : (∑ j, Real.log |w j - r i|) = (K.map fun x => F x i).sum := by
    rw [← List.sum_ofFn]
    have hwList : List.ofFn w = W := by
      apply List.ext_get
      · simp [hk]
      · intro j hj₁ hj₂
        rw [List.get_ofFn]
        rfl
    change (List.ofFn (fun j => F (w j) i)).sum = _
    rw [List.ofFn_comp' w (fun x => F x i), hwList,
      show W = K.toList from rfl, Multiset.sum_map_toList]
  apply ((Real.log_pos_iff (prod_nonneg fun _ _ => abs_nonneg _)).1 ?_).le
  rw [Real.log_prod (fun j _ => hne j), hlogs, hKlogs]
  exact hsum i

end OMA.LogPotentialSampling

namespace OMA.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1

/-- Transport the template witness to the open set and normalize its mass. -/
def H1 : Prop :=
  ∀ E : Set ℝ, IsOpen E → E ⊆ Ioo (-2) 2 →
    ENNReal.ofReal (2 * Real.sqrt 2) < volume E →
    (∃ x ∈ E, (1.7624 : ℝ) < |x|) →
  ∃ a : ℝ, 0.7624 < a ∧ a ≤ 1 ∧
    ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν ≠ 0 → ν ({0} ∪ Icc a (2 * Real.sqrt 2))ᶜ = 0 →
    (∀ t ∈ Icc a (a + 2), ν {t} = 0 ∧
      Integrable (fun s => Real.log |s - t|) ν ∧
      0 < ∫ s, Real.log |s - t| ∂ν) →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, μ {t} = 0 ∧
      Integrable (fun x => Real.log |x - t|) μ ∧
      0 < ∫ x, Real.log |x - t| ∂μ

/-- The intermediate witness uses atoms at 0 and 2√2 and the two interval
densities in equation (2.6) of Tao's note. -/
def H2 : Prop :=
  ∀ a : ℝ, 0.7624 < a → a ≤ 0.7987 →
  ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≠ 0 ∧ ν ({0} ∪ Icc a (2 * Real.sqrt 2))ᶜ = 0 ∧
    ∀ t ∈ Icc a (a + 2), ν {t} = 0 ∧
      Integrable (fun s => Real.log |s - t|) ν ∧
      0 < ∫ s, Real.log |s - t| ∂ν

/-- The far witness uses the atom at 0 and the interval density in (2.5). -/
def H3 : Prop :=
  ∀ a : ℝ, 0.7987 < a → a ≤ 1 →
  ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≠ 0 ∧ ν ({0} ∪ Icc a (2 * Real.sqrt 2))ᶜ = 0 ∧
    ∀ t ∈ Icc a (a + 2), ν {t} = 0 ∧
      Integrable (fun s => Real.log |s - t|) ν ∧
      0 < ∫ s, Real.log |s - t| ∂ν

theorem main : H1 → H2 → H3 → OMA.R_Erdos1038_erdos_1038_parts_ii_R1.H2 := by
  intro transfer mid far E hopen hbox hvol hfar n r hr
  obtain ⟨a, ha, ha₁, trans⟩ := transfer E hopen hbox hvol hfar
  have hw : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≠ 0 ∧ ν ({0} ∪ Icc a (2 * Real.sqrt 2))ᶜ = 0 ∧
        ∀ t ∈ Icc a (a + 2), ν {t} = 0 ∧
          Integrable (fun s => Real.log |s - t|) ν ∧
          0 < ∫ s, Real.log |s - t| ∂ν := by
    by_cases ha₂ : a ≤ 0.7987
    · exact mid a ha ha₂
    · exact far a (lt_of_not_ge ha₂) ha₁
  obtain ⟨ν, hn, hn₀, hs, hpos⟩ := hw
  obtain ⟨μ, hμ, hE, hμpos⟩ := trans ν hn hn₀ hs hpos
  exact OMA.LogPotentialSampling.finite_certificate E n r μ hμ hE (fun i => hμpos (r i) (hr i))

end OMA.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1
end

namespace TailTransportProof

-- Quantile transport adapted from the merged sibling proof by @dk8827.
/- Transport the tail witness for Tao's logarithmic-potential proof.
First keep a compact set of sufficient measure. Its cumulative
measure is 1-Lipschitz and the inverse quantile realizes every
positive required mass at a point in the compact set. -/

open Set MeasureTheory
open scoped ENNReal

namespace OMA.TaoQuantile

noncomputable def cumulative (K : Set ℝ) (x : ℝ) : ℝ :=
  (volume (K ∩ Iic x)).toReal

private theorem finite_part {K : Set ℝ} (hK : IsCompact K) (S : Set ℝ) :
    volume (K ∩ S) ≠ ∞ :=
  ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)

theorem cumulative_mono {K : Set ℝ} (hK : IsCompact K) : Monotone (cumulative K) := by
  intro x y hxy
  exact ENNReal.toReal_mono (finite_part hK _) (measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hxy)))

theorem zm {K : Set ℝ} (hK : IsCompact K) {x y : ℝ} (hxy : x ≤ y) :
    cumulative K y - cumulative K x ≤ y-x := by
  have hsplit : K ∩ Iic y = (K ∩ Iic x) ∪ (K ∩ Ioc x y) := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_union,mem_Ioc]
    constructor
    · intro h
      by_cases ht : t ≤ x
      · exact Or.inl ⟨h.1,ht⟩
      · exact Or.inr ⟨h.1,lt_of_not_ge ht,h.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hxy⟩
      · exact ⟨h.1,h.2.2⟩
  have hdis : Disjoint (K ∩ Iic x) (K ∩ Ioc x y) := by
    apply Set.disjoint_left.2
    intro t ht ht'
    exact ht'.2.1.not_ge ht.2
  have hbound : (volume (K ∩ Ioc x y)).toReal ≤ y-x := by
    have hmono := measure_mono (μ := volume) (inter_subset_right : K ∩ Ioc x y ⊆ Ioc x y)
    rw [Real.volume_Ioc] at hmono
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono
    rwa [ENNReal.toReal_ofReal (sub_nonneg.2 hxy)] at h
  unfold cumulative
  rw [hsplit,measure_union hdis (hK.isClosed.measurableSet.inter measurableSet_Ioc),
    ENNReal.toReal_add (finite_part hK _) (finite_part hK _)]
  linarith only [hbound]

theorem zo {K : Set ℝ} (hK : IsCompact K) :
    LipschitzWith 1 (cumulative K) := by
  apply lipschitzWith_iff_dist_le_mul.2
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.2 (cumulative_mono hK hxy)),abs_of_nonpos (sub_nonpos.2 hxy),
      neg_sub,neg_sub]
    exact zm hK hxy
  · rw [abs_of_nonneg (sub_nonneg.2 (cumulative_mono hK hyx)),abs_of_nonneg (sub_nonneg.2 hyx)]
    exact zm hK hyx

theorem cumulative_left {K : Set ℝ} {a L : ℝ} (hKa : K ⊆ Icc a L) : cumulative K a=0 := by
  have hsub : K ∩ Iic a ⊆ {a} := by
    intro x hx
    exact le_antisymm hx.2 (hKa hx.1).1
  have h : volume (K ∩ Iic a) = 0 := by
    apply le_antisymm _ (by simp)
    exact (measure_mono hsub).trans (by simp)
  simp [cumulative,h]

theorem cumulative_right {K : Set ℝ} {a L : ℝ} (hKa : K ⊆ Icc a L) :
    cumulative K L = (volume K).toReal := by
  have hz : K ⊆ Iic L := fun x hx => (hKa hx).2
  rw [cumulative, inter_eq_left.2 hz]

theorem transport {K : Set ℝ} (hK : IsCompact K) {a L m : ℝ} (ha : a ≤ L)
    (hsub : K ⊆ Icc a L) (_hm : 0 ≤ m) (hMass : m ≤ (volume K).toReal) :
    ∃ g : ℝ → ℝ, Measurable g ∧
      ∀ y ∈ Icc 0 m,
        g y ∈ Icc a L ∧ cumulative K (g y) = y ∧ (0 < y → g y ∈ K) := by
  let c (y : ℝ) := min (max y 0) m
  let T (y : ℝ) := Icc a L ∩ {x | c y ≤ cumulative K x}
  let g (y : ℝ) := sInf (T y)
  have hclamp (y : ℝ) (hy : y ∈ Icc 0 m) : c y=y := by
    simp only [c,max_eq_left hy.1,min_eq_left hy.2]
  have hleast (y : ℝ) : IsLeast (T y) (g y) := by
    have hc : IsClosed {x : ℝ | c y ≤ cumulative K x} :=
      isClosed_le continuous_const (zo hK).continuous
    have hcomp : IsCompact (T y) := isCompact_Icc.inter_right hc
    have hL : L ∈ T y := by
      refine ⟨⟨ha,le_rfl⟩,?_⟩
      change c y ≤ cumulative K L
      rw [cumulative_right hsub]
      exact (min_le_right ..).trans hMass
    exact hcomp.isLeast_sInf ⟨L,hL⟩
  have hg : Monotone g := by
    intro x y hxy
    have hcy : c x ≤ c y := min_le_min (max_le_max_right _ hxy) le_rfl
    exact (hleast x).2 ⟨(hleast y).1.1,hcy.trans (hleast y).1.2⟩
  refine ⟨g,hg.measurable,?_⟩
  intro y hy
  have hmem := (hleast y).1
  have hr := hmem.1
  have ht : y ≤ cumulative K (g y) := by
    have he : c y ≤ cumulative K (g y) := hmem.2
    rwa [hclamp y hy] at he
  have heq : cumulative K (g y) = y := by
    apply le_antisymm _ ht
    by_contra! h
    have hct : ContinuousOn (cumulative K) (Icc a (g y)) :=
      (zo hK).continuous.continuousOn
    have hy' : y ∈ Icc (cumulative K a) (cumulative K (g y)) := by
      rw [cumulative_left hsub]
      exact ⟨hy.1,h.le⟩
    obtain ⟨x,hx,hEx⟩ := intermediate_value_Icc hr.1 hct hy'
    have hxg : g y ≤ x := by
      apply (hleast y).2
      refine ⟨⟨hx.1,hx.2.trans hr.2⟩,?_⟩
      change c y ≤ cumulative K x
      rw [hclamp y hy,hEx]
    have hxEq : x=g y := hx.2.antisymm hxg
    exact h.ne (hxEq ▸ hEx).symm
  refine ⟨hr,heq,?_⟩
  intro hypos
  by_contra hnot
  have hga : a < g y := by
    apply lt_of_le_of_ne hr.1
    intro he
    have hh := cumulative_left hsub
    rw [he,heq] at hh
    exact hypos.ne' hh
  have hope : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.1 hope (g y) hnot
  let x := g y - min (δ/2) ((g y-a)/2)
  have hxg : x < g y := by
    dsimp only [x]
    exact sub_lt_self _ (lt_min (by linarith only [hδ]) (by linarith only [hga]))
  have hxa : a ≤ x := by
    have hh := min_le_right (δ/2) ((g y-a)/2)
    dsimp only [x]
    linarith only [hh,hga]
  have hsame : K ∩ Iic (g y) = K ∩ Iic x := by
    apply le_antisymm _ (inter_subset_inter_right _ (Iic_subset_Iic.2 hxg.le))
    intro t ht
    refine ⟨ht.1,?_⟩
    change t ≤ x
    by_contra! h
    have hdist : t ∈ Metric.ball (g y) δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.2 ht.2)]
      have hh := min_le_left (δ/2) ((g y-a)/2)
      dsimp only [x] at h
      linarith only [h,hδ,hh]
    exact hBall hdist ht.1
  have hcum : cumulative K x = y := by
    unfold cumulative at heq ⊢
    rwa [hsame] at heq
  have hmemb : x ∈ T y := by
    refine ⟨⟨hxa,hxg.le.trans hr.2⟩,?_⟩
    change c y ≤ cumulative K x
    rw [hclamp y hy,hcum]
  exact hxg.not_ge ((hleast y).2 hmemb)

end OMA.TaoQuantile

namespace OMA.TaoCompact

private theorem finite_of_bounded {E : Set ℝ} (hE : E ⊆ Ioo (-2 : ℝ) 2) : volume E ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (measure_mono hE)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

theorem compact_left (E : Set ℝ) (hE : IsOpen E) (hbox : E ⊆ Ioo (-2 : ℝ) 2)
    (hvol : ENNReal.ofReal (2*Real.sqrt 2) < volume E)
    (hfar : ∃ x ∈ E, (1.7624 : ℝ) < x) :
    ∃ p ∈ E, (1.7624 : ℝ) < p ∧ p < 2 ∧
      ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc (p-1) 4 ∧
        2*Real.sqrt 2-(p-1) < (volume K).toReal ∧
        ∀ z ∈ K, p-z ∈ E := by
  obtain ⟨x,hx,hx'⟩ := hfar
  have hne : E.Nonempty := ⟨x,hx⟩
  have hbd : BddAbove E := ⟨2,fun y hy => (hbox hy).2.le⟩
  let M := sSup E
  have hM (x : ℝ) (hx : x ∈ E) : x ≤ M := le_csSup hbd hx
  have hM₀ : (1.7624 : ℝ) < M := hx'.trans_le (hM x hx)
  have hδ : 2*Real.sqrt 2 < (volume E).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (finite_of_bounded hbox)).1 hvol
  let δ := (volume E).toReal-2*Real.sqrt 2
  have hd : 0 < δ := sub_pos.2 hδ
  have hM₁ : max (1.7624 : ℝ) (M-δ/2) < M := max_lt hM₀ (by linarith only [hd])
  obtain ⟨p,hp,hp'⟩ := exists_lt_of_lt_csSup hne hM₁
  have hpa := lt_of_le_of_lt (le_max_left (1.7624 : ℝ) (M-δ/2)) hp'
  have hpx := lt_of_le_of_lt (le_max_right (1.7624 : ℝ) (M-δ/2)) hp'
  have hpb := (hbox hp).2
  let F := E ∩ Iic 1
  have hsub : E ⊆ F ∪ Ioc 1 M := by
    intro y hy
    by_cases h : y ≤ 1
    · exact Or.inl ⟨hy,h⟩
    · exact Or.inr ⟨lt_of_not_ge h,hM y hy⟩
  have hvF : volume F ≠ ∞ := finite_of_bounded (fun x hx => hbox hx.1)
  have hvM : volume (Ioc 1 M) ≠ ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hFplus : (volume E).toReal ≤ (volume F).toReal + (M-1) := by
    have hh := (measure_mono (μ := volume) hsub).trans (measure_union_le F (Ioc 1 M))
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hvF,hvM⟩) hh
    rw [ENNReal.toReal_add hvF hvM, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith only [hM₀] : 0 ≤ M-1)] at h
    exact h
  let ℓ := 2*Real.sqrt 2-(p-1)
  have hℓ : 0 ≤ ℓ := by
    have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ),
        mul_nonneg (by linarith only [Real.sqrt_nonneg (2 : ℝ)] : 0 ≤ Real.sqrt 2 + 1)
          (by positivity : 0 ≤ Real.sqrt 2)]
    dsimp only [ℓ]
    linarith only [hs,hpb]
  have hL : ℓ < (volume F).toReal := by
    dsimp only [ℓ,δ] at *
    linarith only [hpx,hFplus,hδ]
  obtain ⟨K₀,hKF,hK,hvolK⟩ := (hE.measurableSet.inter measurableSet_Iic).exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal hℓ hvF).2 hL)
  let f (x : ℝ) := p-x
  let K := f '' K₀
  have hf : Continuous f := continuous_const.sub continuous_id
  have hK' : IsCompact K := hK.image hf
  have hmp : MeasurePreserving f (volume : Measure ℝ) volume := by
    have hn : MeasurePreserving (fun y : ℝ => -y) (volume : Measure ℝ) volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self _⟩
    have hp := (measurePreserving_add_left (volume : Measure ℝ) p).comp hn
    change MeasurePreserving (fun x : ℝ => p + -x) volume volume at hp
    simpa only [f,sub_eq_add_neg] using hp
  have hpre : f ⁻¹' K = K₀ := by
    apply Set.preimage_image_eq
    intro x y h
    dsimp only [f] at h
    linarith only [h]
  have hvol_eq : volume K=volume K₀ := by
    have hh := hmp.measure_preimage hK'.isClosed.measurableSet.nullMeasurableSet
    rwa [hpre,eq_comm] at hh
  refine ⟨p,hp,hpa,hpb,K,hK',?_,?_,?_⟩
  · rintro z ⟨y,hy,rfl⟩
    have h := hKF hy
    have hy₁ : y ≤ 1 := h.2
    have hy₂ := (hbox h.1).1
    change p-1 ≤ p-y ∧ p-y ≤ 4
    constructor <;> linarith only [hy₁,hy₂,hpb]
  · rw [hvol_eq]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hℓ hK.measure_lt_top.ne).1 hvolK
  · rintro z ⟨y,hy,rfl⟩
    change p-(p-y) ∈ E
    rw [sub_sub_cancel]
    exact (hKF hy).1

end OMA.TaoCompact

namespace OMA.TaoNormalize

noncomputable def logDistance (t x : ℝ) : ℝ := Real.log |x-t|

theorem zl (t : ℝ) : Measurable (logDistance t) :=
  Real.measurable_log.comp (measurable_id.sub measurable_const).abs

theorem normalize
    (E : Set ℝ) (hE : MeasurableSet E) (hbox : E ⊆ Ioo (-2 : ℝ) 2)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≠ 0) (φ : ℝ → ℝ)
    (hφ : Measurable φ) (himg : ∀ᵐ s ∂ν, φ s ∈ E)
    (hseed : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ τ : ℝ,
      ν {τ} = 0 ∧ Integrable (logDistance τ) ν ∧
      0 < ∫ x, logDistance τ x ∂ν ∧ (∀ᵐ s ∂ν, |s-τ| ≤ |φ s-t|)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, μ {t}=0 ∧
        Integrable (logDistance t) μ ∧ 0 < ∫ x, logDistance t x ∂μ := by
  let μ₀ := ν.map φ
  let c := (ν univ)⁻¹
  let μ := c • μ₀
  have h0 : ν univ ≠ 0 := fun h => hν (Measure.measure_univ_eq_zero.1 h)
  have ht : ν univ ≠ ∞ := measure_ne_top _ _
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hc₀ : 0 < c.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 ht) hc
  have hprob : IsProbabilityMeasure μ := by
    constructor
    unfold μ μ₀
    rw [Measure.smul_apply,Measure.map_apply hφ MeasurableSet.univ,preimage_univ]
    exact ENNReal.inv_mul_cancel h0 ht
  have hmass : μ Eᶜ=0 := by
    unfold μ μ₀
    rw [Measure.smul_apply,Measure.map_apply hφ hE.compl]
    have hnull : ν (φ ⁻¹' Eᶜ)=0 := ae_iff.1 himg
    rw [hnull]
    simp
  refine ⟨μ,hprob,hmass,?_⟩
  intro t ht'
  obtain ⟨τ,hτ,hτi,hτp,hineq⟩ := hseed t ht'
  have hne : ∀ᵐ s ∂ν, s≠τ := by
    rw [ae_iff]
    have he : {s : ℝ | ¬s ≠ τ} = {τ} := by ext s; simp
    rwa [he]
  have hA : ∀ᵐ s ∂ν, 0 < |φ s-t| ∧ logDistance τ s ≤ logDistance t (φ s) := by
    filter_upwards [hne,hineq] with s hs hin
    have hp : 0 < |s-τ| := abs_pos.2 (sub_ne_zero.2 hs)
    exact ⟨hp.trans_le hin,Real.log_le_log hp hin⟩
  have hn : μ {t}=0 := by
    unfold μ μ₀
    rw [Measure.smul_apply,Measure.map_apply hφ (measurableSet_singleton _)]
    have hae : ∀ᵐ s ∂ν, s ∉ φ ⁻¹' {t} := by
      filter_upwards [hA] with x hx hx'
      have he : φ x=t := hx'
      rw [he,sub_self,abs_zero] at hx
      exact hx.1.false
    have hnull : ν (φ ⁻¹' {t}) = 0 := by
      simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.1 hae
    rw [hnull]
    simp
  have hB : ∀ᵐ s ∂ν, |φ s-t| ≤ 3 := by
    filter_upwards [himg] with s hs
    have hb := hbox hs
    apply abs_le.2
    constructor <;> linarith only [hb.1,hb.2,ht'.1,ht'.2]
  have hupper : ∀ᵐ s ∂ν, logDistance t (φ s) ≤ Real.log 3 := by
    filter_upwards [hA,hB] with s hA hB
    exact Real.log_le_log hA.1 hB
  have hdom : ∀ᵐ s ∂ν, ‖logDistance t (φ s)‖ ≤ |logDistance τ s| + Real.log 3 := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    filter_upwards [hA,hupper] with s hl hu
    rw [Real.norm_eq_abs]
    apply abs_le.2
    constructor
    · linarith only [hl.2,hlog,neg_abs_le (logDistance τ s)]
    · linarith only [hu,abs_nonneg (logDistance τ s)]
  have hbd : Integrable (fun s => |logDistance τ s| + Real.log 3) ν :=
    hτi.abs.add (integrable_const _)
  have hcomp : Integrable (logDistance t ∘ φ) ν :=
    hbd.mono' ((zl t).comp hφ).aestronglyMeasurable hdom
  have hμi : Integrable (logDistance t) μ₀ :=
    (integrable_map_measure (zl t).aestronglyMeasurable hφ.aemeasurable).2 hcomp
  refine ⟨hn,hμi.smul_measure hc,?_⟩
  have hmono : (∫ s, logDistance τ s ∂ν) ≤ ∫ s, logDistance t (φ s) ∂ν :=
    integral_mono_ae hτi hcomp (hA.mono (fun s hs => hs.2))
  have hpositive := lt_of_lt_of_le hτp hmono
  unfold μ μ₀
  rw [integral_smul_measure,integral_map hφ.aemeasurable (zl t).aestronglyMeasurable]
  exact mul_pos hc₀ hpositive

end OMA.TaoNormalize

namespace OMA.TaoTailTransport

open TaoQuantile TaoCompact TaoNormalize

theorem transfer (E : Set ℝ) (hE : IsOpen E) (hbox : E ⊆ Ioo (-2 : ℝ) 2)
    (hvol : ENNReal.ofReal (2 * Real.sqrt 2) < volume E)
    (hfar : ∃ x ∈ E, (1.7624 : ℝ) < |x|) :
    ∃ a : ℝ, 0.7624 < a ∧ a ≤ 1 ∧
    ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν ≠ 0 → ν ({0} ∪ Icc a (2 * Real.sqrt 2))ᶜ = 0 →
    (∀ t ∈ Icc a (a + 2), ν {t} = 0 ∧
      Integrable (fun s => Real.log |s - t|) ν ∧
      0 < ∫ s, Real.log |s - t| ∂ν) →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, μ {t} = 0 ∧
      Integrable (fun x => Real.log |x - t|) μ ∧
      0 < ∫ x, Real.log |x - t| ∂μ := by
  obtain ⟨x,hx,hxa⟩ := hfar
  let ε := if 0 ≤ x then (1 : ℝ) else -1
  have heps : ε=1 ∨ ε= -1 := by unfold ε; split_ifs <;> simp
  let F := (fun y : ℝ => ε*y) ⁻¹' E
  have hFopen : IsOpen F := hE.preimage (continuous_const.mul continuous_id)
  have hFbox : F ⊆ Ioo (-2 : ℝ) 2 := by
    intro y hy
    have hh : ε*y ∈ Ioo (-2 : ℝ) 2 := hbox hy
    rcases heps with h | h
    · simpa only [h,one_mul] using hh
    · rw [h,neg_one_mul] at hh
      exact ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
  have hFvol : volume F = volume E := by
    rcases heps with h | h
    · simp [F,h]
    · change volume ((fun y : ℝ => ε*y) ⁻¹' E)=volume E
      simp only [h,neg_one_mul]
      have hmap := Measure.map_neg_eq_self (volume : Measure ℝ)
      rw [← Measure.map_apply measurable_neg hE.measurableSet, hmap]
  have hFx : |x| ∈ F := by
    change ε*|x| ∈ E
    unfold ε
    by_cases hp : 0 ≤ x
    · rwa [if_pos hp,abs_of_nonneg hp,one_mul]
    · rwa [if_neg hp,abs_of_neg (lt_of_not_ge hp),neg_one_mul,neg_neg]
  obtain ⟨p,hp,hp₁,hp₂,K,hK,hKsub,hKm,hpK⟩ :=
    compact_left F hFopen hFbox (hFvol.symm ▸ hvol) ⟨_,hFx,hxa⟩
  let a := p-1
  let m := 2*Real.sqrt 2-a
  have ha₁ : (0.7624 : ℝ) < a := by dsimp only [a]; linarith only [hp₁]
  have ha₂ : a ≤ 1 := by dsimp only [a]; linarith only [hp₂]
  have ha₀ : 0 < a := by linarith only [ha₁]
  have hm : 0 ≤ m := by
    have hs : 1 ≤ Real.sqrt 2 := by
      nlinarith only [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [m]
    linarith only [ha₂,hs]
  obtain ⟨g,hg,hgl⟩ := transport hK (show a ≤ 4 by linarith only [ha₂]) hKsub hm hKm.le
  refine ⟨a,ha₁,ha₂,?_⟩
  intro ν hνfin hν hSupport hνpot
  let : IsFiniteMeasure ν := hνfin
  let φ (s : ℝ) : ℝ := if s=0 then ε*p else ε*(p - g (s-a))
  have hφ : Measurable φ := by
    apply Measurable.ite (measurableSet_singleton (0 : ℝ))
    · exact measurable_const
    · exact measurable_const.mul (measurable_const.sub (hg.comp (measurable_id.sub measurable_const)))
  have hνa : ν {a}=0 := (hνpot a ⟨le_rfl,by linarith⟩).1
  have hSupport₁ : ∀ᵐ s ∂ν, s ∈ ({0} ∪ Icc a (2 * Real.sqrt 2)) := ae_iff.2 hSupport
  have hSupport₂ : ∀ᵐ s ∂ν, s ≠ a := by
    rw [ae_iff]
    have he : {s : ℝ | ¬s ≠ a} = {a} := by ext s; simp
    rwa [he]
  have hSupport' : ∀ᵐ s ∂ν, s=0 ∨ s∈Ioc a (2 * Real.sqrt 2) := by
    filter_upwards [hSupport₁,hSupport₂] with s hs hne
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr ⟨lt_of_le_of_ne h.1 hne.symm,h.2⟩
  have hsRange (s : ℝ) (hs : s∈Ioc a (2 * Real.sqrt 2)) : s-a∈Icc 0 m :=
    ⟨sub_nonneg.2 hs.1.le,sub_le_sub_right hs.2 _⟩
  have hImage : ∀ᵐ s ∂ν, φ s ∈ E := by
    filter_upwards [hSupport'] with s hs
    rcases hs with rfl | hs
    · simpa only [φ,if_true] using (show ε*p ∈ E from hp)
    · have hs₀ : s ≠ 0 := (ha₀.trans hs.1).ne'
      have hG := (hgl (s-a) (hsRange s hs)).2.2 (sub_pos.2 hs.1)
      have h := hpK _ hG
      simpa only [φ,if_neg hs₀] using (show ε*(p - g (s-a)) ∈ E from h)
  have hAbs (v t : ℝ) : |ε*v-t|=|v-ε*t| := by
    rcases heps with h | h
    · simp only [h,one_mul]
    · rw [h]
      have he : (-1 : ℝ)*v-t=-(v-(-1 : ℝ)*t) := by ring
      rw [he,abs_neg]
  have hwitness (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ∃ τ : ℝ,
      ν {τ}=0 ∧ Integrable (logDistance τ) ν ∧
      0 < ∫ x, logDistance τ x ∂ν ∧ (∀ᵐ s ∂ν, |s-τ| ≤ |φ s-t|) := by
    have htε : ε*t ∈ Icc (-1 : ℝ) 1 := by
      rcases heps with h | h
      · simpa only [h,one_mul] using ht
      · rw [h,neg_one_mul]
        exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    let u := p-ε*t
    have hu : u∈Icc a (a+2) := by
      change p-1 ≤ p-ε*t ∧ p-ε*t ≤ p-1+2
      constructor <;> linarith only [htε.1,htε.2]
    let τ := a+cumulative K u
    have hτ₀ : a ≤ τ := le_add_of_nonneg_right ENNReal.toReal_nonneg
    have hτu : τ ≤ u := by
      have h := zm hK hu.1
      rw [cumulative_left hKsub,sub_zero] at h
      dsimp only [τ]
      linarith only [h]
    have hτm : τ∈Icc a (a+2) := ⟨hτ₀,hτu.trans hu.2⟩
    obtain ⟨hντ,hint,hpos⟩ := hνpot τ hτm
    refine ⟨τ,hντ,hint,hpos,?_⟩
    filter_upwards [hSupport'] with s hs
    rcases hs with rfl | hs
    · have hφ0 : φ 0 = ε*p := by simp [φ]
      rw [hφ0,hAbs,zero_sub,abs_neg,abs_of_nonneg (ha₀.le.trans hτ₀)]
      change τ ≤ |u|
      rw [abs_of_nonneg (ha₀.le.trans hu.1)]
      exact hτu
    · have hs₀ : s ≠ 0 := (ha₀.trans hs.1).ne'
      have h := (hgl (s-a) (hsRange s hs)).2.1
      have hd := (zo hK).dist_le_mul u (g (s-a))
      simp only [Real.dist_eq,NNReal.coe_one,one_mul,h] at hd
      have hl : cumulative K u-(s-a) = -(s-τ) := by dsimp only [τ]; ring
      rw [hl,abs_neg] at hd
      have hφs : φ s = ε*(p - g (s-a)) := by simp [φ,hs₀]
      rw [hφs,hAbs]
      have hr : p - g (s-a) - ε*t = u - g (s-a) := by dsimp only [u]; ring
      rwa [hr]
  exact normalize E hE.measurableSet hbox ν hν φ hφ hImage hwitness

end OMA.TaoTailTransport

theorem transport : OMA.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1.H1 :=
  OMA.TaoTailTransport.transfer

end TailTransportProof

namespace MiddleTrialProof

/- Tao's interval-density trial from Shouqiao Wang's proof of Erdős 1038.
Port of plby/lean-proofs @8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
from ShouqiaoW/erdos @dc20752268ede5a3548e3d63ae74e45c3cfcf78c.
The bridge applies the source measure directly on the pinned support and root interval.

MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
-- Credit: @marcusbuffett

section
open scoped ENNReal Real

open MeasureTheory Set Polynomial

namespace WangTrial

noncomputable section

def H (q : ℝ) : ℝ := 2 * q / (1 + q) ^ 2

def s (q : ℝ) : ℝ := (1 - q) / (1 + q)

def A (q : ℝ) : ℝ := Real.log (H q) / Real.log q

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := by
  norm_num

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def taoUpperEdge : ℝ := 2 * Real.sqrt 2

lemma qT                       : (7 / 5 : ℝ) < Real.sqrt 2 := by
  have hsqrtNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_sq]

end

end WangTrial

end

section
open Set

open scoped Interval

namespace WangTrial

noncomputable section

def qQ (x : ℝ) : ℝ :=
  x - x * Real.log |x|

theorem zi                   : qQ              0 = 0 := by
  simp [qQ]

theorem zH                         : Continuous qQ              := by
  have hmul : Continuous (fun x : ℝ ↦ x * Real.log x) :=
    Real.continuous_mul_log
  change Continuous (fun x : ℝ ↦ x - x * Real.log |x|)
  simpa only [Real.log_abs] using! continuous_id.sub hmul

theorem hasDerivAt_taoLogPrimitive {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt qQ              (-Real.log |x|) x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y)
      (Real.log x + 1) x := Real.hasDerivAt_mul_log hx
  have hderiv := (hasDerivAt_id x).sub hmul
  have hderiv' : HasDerivAt (fun y : ℝ ↦ y - y * Real.log y)
      (-Real.log x) x := by
    convert! hderiv using 1
    ring
  unfold qQ
  simpa only [Real.log_abs] using! hderiv'

theorem intervalIntegral_neg_log_abs (a b : ℝ) :
    (∫ x in a..b, -Real.log |x|) =
      qQ              b - qQ              a := by
  rw [intervalIntegral.integral_neg]
  rw [show (fun x : ℝ ↦ Real.log |x|) = Real.log by
    funext x
    exact Real.log_abs x]
  rw [integral_log]
  simp only [qQ, Real.log_abs]
  ring

theorem zC (a b t : ℝ) :
    (∫ s in a..b, -Real.log |t - s|) =
      qQ              (b - t) - qQ              (a - t) := by
  calc
    (∫ s in a..b, -Real.log |t - s|) =
        ∫ s in a..b, -Real.log |s - t| := by
      apply intervalIntegral.integral_congr
      intro s _
      change -Real.log |t - s| = -Real.log |s - t|
      rw [abs_sub_comm]
    _ = ∫ x in a - t..b - t, -Real.log |x| := by
      simpa only using!
        (intervalIntegral.integral_comp_sub_right
          (fun x : ℝ ↦ -Real.log |x|) t (a := a) (b := b))
    _ = qQ (b - t) - qQ (a - t) :=
      intervalIntegral_neg_log_abs (a - t) (b - t)

def qR : ℝ := 953 / 1250

def qO : ℝ := 27987 / 10000

def zE : ℝ := 2203 / 1250

def qo : ℝ := 17987 / 10000

def qG : ℝ := 192829 / 1000000

def qF : ℝ := 28 / 125

def qI : ℝ := 31 / 200

def qC : ℝ := 163 / 100

def qB : ℝ := 1919 / 1000

def qD (t : ℝ) : ℝ :=
  -Real.log t +
    qG *
      (qQ (taoUpperEdge - t) -
        qQ (qC - t)) +
    qF *
      (qQ (taoUpperEdge - t) -
        qQ (qB - t)) -
    qI * Real.log |taoUpperEdge - t|

theorem tao_case_three_center_interval_mem_input
    {t0 t : ℝ}
    (ht0Lower : zE ≤ t0)
    (ht0Upper : t0 ≤ qo)
    (ht : t ∈ Icc (t0 - 1) (t0 + 1)) :
    t ∈ Icc qR                     qO                       := by
  unfold zE qo
    qR qO at *
  constructor <;> linarith [ht.1, ht.2]

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def qJ (t : ℝ) : ℝ :=
  -1 / t + qG *
      (Real.log |taoUpperEdge - t| -
        Real.log |qC - t|) +
    qF *
      (Real.log |taoUpperEdge - t| -
        Real.log |qB - t|) +
    qI / (taoUpperEdge - t)

theorem qn
    {c t : ℝ} (hct : c - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ qQ (c - x))
      (Real.log |c - t|) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ c - x) (-1) t := by
    convert! (hasDerivAt_const t c).sub (hasDerivAt_id t) using 1
    ring
  have hcomp := (hasDerivAt_taoLogPrimitive hct).comp t hinner
  convert! hcomp using 1
  ring

theorem qs
    {c t : ℝ} (hct : c - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log |c - x|)
      (-1 / (c - t)) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ c - x) (-1) t := by
    convert! (hasDerivAt_const t c).sub (hasDerivAt_id t) using 1
    ring
  have hcomp := (Real.hasDerivAt_log hct).comp t hinner
  rw [show (fun x : ℝ ↦ Real.log |c - x|) =
      fun x : ℝ ↦ Real.log (c - x) by
    funext x
    exact Real.log_abs (c - x)]
  convert! hcomp using 1
  ring

theorem qr {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : qC - t ≠ 0)
    (hb : qB - t ≠ 0) :
    HasDerivAt qD
      (qJ                              t) t := by
  have hzero : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-1 / t) t := by
    convert! (Real.hasDerivAt_log ht).neg using 1
    ring
  have hA := ((qn hM).sub
    (qn ha)).const_mul qG
  have hB := ((qn hM).sub
    (qn hb)).const_mul qF
  have hC := (qs hM).const_mul (-qI)
  convert! ((hzero.add hA).add hB).add hC using 1
  · funext x
    unfold qD
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · unfold qJ
    ring

theorem qc :
    qO                       < taoUpperEdge := by
  unfold qO taoUpperEdge
  nlinarith [qT]

theorem qu :
    ContinuousOn qD
      (Icc qR                     qO                      ) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have htPos : 0 < t := by
    unfold qR at ht
    norm_num at ht ⊢
    linarith
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans_lt qc)
  have hzero : ContinuousAt (fun x : ℝ ↦ -Real.log x) t :=
    (Real.continuousAt_log htPos.ne').neg
  have hprimM : ContinuousAt
      (fun x : ℝ ↦ qQ (taoUpperEdge - x)) t :=
    zH.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hprimA : ContinuousAt
      (fun x : ℝ ↦ qQ (qC - x)) t :=
    zH.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hprimB : ContinuousAt
      (fun x : ℝ ↦ qQ (qB - x)) t :=
    zH.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hlogM : ContinuousAt
      (fun x : ℝ ↦ Real.log |taoUpperEdge - x|) t := by
    simpa only [Real.log_abs] using!
      (Real.continuousAt_log hMPos.ne').comp
        (continuousAt_const.sub continuousAt_id)
  exact (((hzero.add ((hprimM.sub hprimA).const_mul qG)).add
    ((hprimM.sub hprimB).const_mul qF)).sub
      (hlogM.const_mul qI))

end

end WangTrial

end

section
open Finset

namespace WangTrial

noncomputable section

def zb : Nat → Rat → Rat
  | 0, _ => 0
  | n + 1, t =>
      zb n t + 2 * t ^ (2 * n + 1) / (2 * n + 1)

def zq (n : Nat) (t : Rat) : Rat :=
  zb n t + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)

def zk (n : Nat) (t : ℝ) : ℝ :=
  2 * (∑ i ∈ Finset.range n,
    t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))

def atanhUpperReal (n : Nat) (t : ℝ) : ℝ :=
  zk n t + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)

theorem atanhLowerRat_cast (n : Nat) (t : Rat) :
    ((zb            n t : Rat) : ℝ) = zk             n (t : ℝ) := by
  induction n with
  | zero =>
      simp [zb, zk]
  | succ n ih =>
      rw [zb]
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_pow]
      rw [ih]
      simp [zk, Finset.sum_range_succ]
      ring

theorem atanhUpperRat_cast (n : Nat) (t : Rat) :
    ((zq            n t : Rat) : ℝ) = atanhUpperReal n (t : ℝ) := by
  simp [zq, atanhUpperReal, atanhLowerRat_cast]

theorem zu (r t : Rat) (n : Nat)
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hr : (r : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ))) :
    ((zb            n t : Rat) : ℝ) ≤ Real.log (r : ℝ) := by
  have h := Real.sum_range_le_log_div ht0 ht1 n
  rw [atanhLowerRat_cast]
  unfold zk
  rw [hr]
  nlinarith

theorem zt (r t : Rat) (n : Nat)
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hr : (r : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ))) :
    Real.log (r : ℝ) ≤ ((zq            n t : Rat) : ℝ) := by
  have h := Real.log_div_le_sum_range_add ht0 ht1 n
  rw [atanhUpperRat_cast]
  unfold atanhUpperReal zk
  rw [hr]
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  calc
    Real.log ((1 + (t : ℝ)) / (1 - (t : ℝ))) =
        2 * (1 / 2 * Real.log
          ((1 + (t : ℝ)) / (1 - (t : ℝ)))) := by ring
    _ ≤ 2 * (∑ i ∈ Finset.range n,
          (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          (t : ℝ) ^ (2 * n + 1) / (1 - (t : ℝ) ^ 2)) := h2
    _ = 2 * ∑ i ∈ Finset.range n,
          (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          2 * (t : ℝ) ^ (2 * n + 1) / (1 - (t : ℝ) ^ 2) := by ring

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

def qb (r : Rat) : Rat := (r - 1) / (r + 1)

def zn (n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    zb n (qb r)
  else
    -zq n (qb (1 / r))

def zv (n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    zq n (qb r)
  else
    -zb n (qb (1 / r))

private theorem qZ
    {r : Rat} (hr : (1 : Rat) ≤ r) :
    (0 : ℝ) ≤ (qb r : Rat) ∧
      ((qb                   r : Rat) : ℝ) < 1 := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  constructor
  · rw [qb]
    norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    exact div_nonneg (by linarith) hden.le
  · rw [qb]
    norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    rw [div_lt_one hden]
    linarith

private theorem zK
    {r : Rat} (hr : (1 : Rat) ≤ r) :
    (r : ℝ) =
      (1 + ((qb r : Rat) : ℝ)) /
        (1 - ((qb                   r : Rat) : ℝ)) := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (r : ℝ) + 1 ≠ 0 := by linarith
  rw [qb]
  norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  field_simp [hden]
  ring

theorem logLowerRat_le_log {n : Nat} {r : Rat} (hr : (0 : Rat) < r) :
    ((zn          n r : Rat) : ℝ) ≤ Real.log (r : ℝ) := by
  by_cases h1 : (1 : Rat) ≤ r
  · rw [zn, if_pos h1]
    exact zu r (qb r) n
      (qZ h1).1
      (qZ h1).2
      (zK h1)
  · rw [zn, if_neg h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hinv : (1 : Rat) ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      simpa using! (le_of_not_ge h1)
    have hupper := zt (1 / r)
      (qb (1 / r)) n
      (qZ hinv).1
      (qZ hinv).2
      (zK hinv)
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one] at hupper ⊢
    have hlog : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hupper
    linarith

theorem log_le_logUpperRat {n : Nat} {r : Rat} (hr : (0 : Rat) < r) :
    Real.log (r : ℝ) ≤ ((zv          n r : Rat) : ℝ) := by
  by_cases h1 : (1 : Rat) ≤ r
  · rw [zv, if_pos h1]
    exact zt r (qb r) n
      (qZ h1).1
      (qZ h1).2
      (zK h1)
  · rw [zv, if_neg h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hinv : (1 : Rat) ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      simpa using! (le_of_not_ge h1)
    have hlower := zu (1 / r)
      (qb (1 / r)) n
      (qZ hinv).1
      (qZ hinv).2
      (zK hinv)
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one] at hlower ⊢
    have hlog : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hlower
    linarith

def zI : Nat → Rat → Rat × Rat
  | 0, r => (0, max 1 r)
  | n + 1, r =>
      let B := zI n r
      let m := (B.1 + B.2) / 2
      if m * m ≤ r then (m, B.2) else (B.1, m)

def zp (n : Nat) (r : Rat) : Rat := (zI n r).1

def zs (n : Nat) (r : Rat) : Rat := (zI n r).2

theorem zr (n : Nat) {r : Rat} (hr : 0 ≤ r) :
    0 ≤ (zI n r).1 ∧
      (zI n r).1 ≤ (zI n r).2 ∧
      (zI n r).1 * (zI n r).1 ≤ r ∧
      r ≤ (zI            n r).2 * (zI            n r).2 := by
  induction n with
  | zero =>
      simp only [zI, zero_mul]
      constructor
      · exact le_rfl
      constructor
      · exact (show (0 : Rat) ≤ 1 by norm_num).trans (le_max_left 1 r)
      constructor
      · exact hr
      · by_cases hr1 : r ≤ 1
        · rw [max_eq_left hr1]
          norm_num
          exact hr1
        · have h1r : 1 ≤ r := le_of_not_ge hr1
          rw [max_eq_right h1r]
          nlinarith
  | succ n ih =>
      let B := zI n r
      let m := (B.1 + B.2) / 2
      have hB : 0 ≤ B.1 ∧ B.1 ≤ B.2 ∧ B.1 * B.1 ≤ r ∧
          r ≤ B.2 * B.2 := by
        simpa only [B] using! ih
      have hm0 : 0 ≤ m := by
        dsimp only [m]
        nlinarith [hB.1, hB.2.1]
      have hlm : B.1 ≤ m := by
        dsimp only [m]
        nlinarith [hB.2.1]
      have hmh : m ≤ B.2 := by
        dsimp only [m]
        nlinarith [hB.2.1]
      by_cases hsq : m * m ≤ r
      · change 0 ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 *
              (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤ r ∧
          r ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).2 *
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2
        rw [if_pos hsq]
        exact ⟨hm0, hmh, hsq, hB.2.2.2⟩
      · change 0 ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 *
              (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤ r ∧
          r ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).2 *
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2
        rw [if_neg hsq]
        exact ⟨hB.1, hlm, hB.2.2.1, le_of_not_ge hsq⟩

theorem sqrtLowerRat_le_sqrt {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    ((zp           n r : Rat) : ℝ) ≤ Real.sqrt (r : ℝ) := by
  have hB := zr n hr
  have hlo : (0 : ℝ) ≤ ((zp           n r : Rat) : ℝ) := by
    exact_mod_cast hB.1
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  apply (Real.le_sqrt hlo hr').2
  have hsq : ((zp n r : Rat) : ℝ) * ((zp n r : Rat) : ℝ) ≤
      (r : ℝ) := by
    exact_mod_cast hB.2.2.1
  simpa only [pow_two] using! hsq

theorem sqrt_le_sqrtUpperRat {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    Real.sqrt (r : ℝ) ≤ ((zs           n r : Rat) : ℝ) := by
  have hB := zr n hr
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast hB.1.trans hB.2.1
  · have hsq : (r : ℝ) ≤
        ((zs           n r : Rat) : ℝ) * ((zs           n r : Rat) : ℝ) := by
      exact_mod_cast hB.2.2.2
    simpa only [pow_two] using! hsq

structure RatInterval where
  lo : Rat
  hi : Rat
deriving DecidableEq, Repr

namespace RatInterval

def Contains (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def point (r : Rat) : RatInterval := ⟨r, r⟩

def add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi⟩

def neg (I : RatInterval) : RatInterval := ⟨-I.hi, -I.lo⟩

def sub (I J : RatInterval) : RatInterval := add I (neg J)

def mul (I J : RatInterval) : RatInterval :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi))
      (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi))
      (max (I.hi * J.lo) (I.hi * J.hi))⟩

def inv? (I : RatInterval) : Option RatInterval :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨1 / I.hi, 1 / I.lo⟩ else none

def div? (I J : RatInterval) : Option RatInterval := do
  let Jinv ← inv? J
  pure (mul I Jinv)

def log? (n : Nat) (I : RatInterval) : Option RatInterval :=
  if 0 < I.lo then some ⟨zn n I.lo, zv n I.hi⟩ else none

def sqrt? (n : Nat) (I : RatInterval) : Option RatInterval :=
  if 0 ≤ I.lo then some ⟨zp n I.lo, zs n I.hi⟩ else none

theorem point_contains (r : Rat) : (point r).Contains (r : ℝ) := ⟨le_rfl, le_rfl⟩

theorem add_contains {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (add I J).Contains (x + y) := by
  constructor <;> norm_num only [add, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem neg_contains {I : RatInterval} {x : ℝ} (hx : I.Contains x) :
    (neg I).Contains (-x) := by
  constructor <;> norm_num only [neg, Rat.cast_neg] <;> linarith [hx.1, hx.2]

theorem sub_contains {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (sub I J).Contains (x - y) := by
  simpa only [sub, sub_eq_add_neg] using! add_contains hx (neg_contains hy)

private theorem mul_minmax_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hcd : c ≤ d := hy.1.trans hy.2
  rcases le_total 0 x with hx0 | hx0 <;>
    rcases le_total 0 y with hy0 | hy0
  · have hb0 : 0 ≤ b := hx0.trans hx.2
    have hd0 : 0 ≤ d := hy0.trans hy.2
    constructor
    · by_cases ha0 : 0 ≤ a
      · apply min_le_of_left_le
        apply min_le_of_left_le
        calc
          a * c ≤ a * y := mul_le_mul_of_nonneg_left hy.1 ha0
          _ ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
      · apply min_le_of_left_le
        apply min_le_of_right_le
        exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha0) hd0).trans
          (mul_nonneg hx0 hy0)
    · apply le_max_of_le_right
      apply le_max_of_le_right
      exact mul_le_mul hx.2 hy.2 hy0 hb0
  · have hb0 : 0 ≤ b := hx0.trans hx.2
    have hc0 : c ≤ 0 := hy.1.trans hy0
    constructor
    · apply min_le_of_right_le
      apply min_le_of_left_le
      calc
        b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.1 hb0
        _ ≤ x * y := mul_le_mul_of_nonpos_right hx.2 hy0
    · by_cases ha0 : 0 ≤ a
      · apply le_max_of_le_left
        apply le_max_of_le_right
        calc
          x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
          _ ≤ a * d := mul_le_mul_of_nonneg_left hy.2 ha0
      · apply le_max_of_le_left
        apply le_max_of_le_left
        calc
          x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
          _ ≤ a * c := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha0)
  · have ha0 : a ≤ 0 := hx.1.trans hx0
    have hd0 : 0 ≤ d := hy0.trans hy.2
    constructor
    · apply min_le_of_left_le
      apply min_le_of_right_le
      calc
        a * d ≤ a * y := mul_le_mul_of_nonpos_left hy.2 ha0
        _ ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
    · by_cases hb0 : 0 ≤ b
      · apply le_max_of_le_right
        apply le_max_of_le_right
        exact (mul_nonpos_of_nonpos_of_nonneg hx0 hy0).trans
          (mul_nonneg hb0 hd0)
      · apply le_max_of_le_right
        apply le_max_of_le_left
        calc
          x * y ≤ b * y := mul_le_mul_of_nonneg_right hx.2 hy0
          _ ≤ b * c := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hb0)
  · have ha0 : a ≤ 0 := hx.1.trans hx0
    have hc0 : c ≤ 0 := hy.1.trans hy0
    constructor
    · by_cases hb0 : 0 ≤ b
      · apply min_le_of_right_le
        apply min_le_of_left_le
        exact (mul_nonpos_of_nonneg_of_nonpos hb0 hc0).trans (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)
      · by_cases hd0 : 0 ≤ d
        · apply min_le_of_left_le
          apply min_le_of_right_le
          exact (mul_nonpos_of_nonpos_of_nonneg ha0 hd0).trans
            (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)
        · apply min_le_of_right_le
          apply min_le_of_right_le
          calc
            b * d ≤ x * d := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hd0)
            _ ≤ x * y := mul_le_mul_of_nonpos_left hy.2 hx0
    · apply le_max_of_le_left
      apply le_max_of_le_left
      calc
        x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
        _ ≤ a * c := mul_le_mul_of_nonpos_left hy.1 ha0

theorem mul_contains {I J : RatInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (mul I J).Contains (x * y) := by
  simpa only [mul, Contains, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using!
    mul_minmax_bounds hx hy

theorem inv_contains {I J : RatInterval} {x : ℝ} (hx : I.Contains x)
    (h : inv? I = some J) : J.Contains x⁻¹ := by
  by_cases hsign : 0 < I.lo ∨ I.hi < 0
  · rw [inv?, if_pos hsign] at h
    cases h
    simp only [Contains]
    norm_num
    rcases hsign with hlo | hhi
    · have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
      have hx' : 0 < x := hlo'.trans_le hx.1
      constructor
      · simpa only [one_div] using! one_div_le_one_div_of_le hx' hx.2
      · simpa only [one_div] using! one_div_le_one_div_of_le hlo' hx.1
    · have hhi' : (I.hi : ℝ) < 0 := by exact_mod_cast hhi
      have hx' : x < 0 := hx.2.trans_lt hhi'
      constructor
      · simpa only [one_div] using! one_div_le_one_div_of_neg_of_le hhi' hx.2
      · simpa only [one_div] using! one_div_le_one_div_of_neg_of_le hx' hx.1
  · simp only [inv?, if_neg hsign, reduceCtorEq] at h

theorem log_contains {n : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : log? n I = some J) : J.Contains (Real.log x) := by
  by_cases hlo : 0 < I.lo
  · rw [log?, if_pos hlo] at h
    cases h
    change ((zn n I.lo : Rat) : ℝ) ≤ Real.log x ∧
      Real.log x ≤ ((zv n I.hi : Rat) : ℝ)
    have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    have hx' : 0 < x := hlo'.trans_le hx.1
    have hhi : (0 : Rat) < I.hi := by
      have hhi' : (0 : ℝ) < (I.hi : ℝ) := hx'.trans_le hx.2
      exact_mod_cast hhi'
    constructor
    · exact (logLowerRat_le_log (n := n) hlo).trans (Real.log_le_log hlo' hx.1)
    · exact (Real.log_le_log hx' hx.2).trans (log_le_logUpperRat (n := n) hhi)
  · simp only [log?, if_neg hlo, reduceCtorEq] at h

theorem sqrt_contains {n : Nat} {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : sqrt? n I = some J) : J.Contains (Real.sqrt x) := by
  by_cases hlo : 0 ≤ I.lo
  · rw [sqrt?, if_pos hlo] at h
    cases h
    change ((zp n I.lo : Rat) : ℝ) ≤ Real.sqrt x ∧
      Real.sqrt x ≤ ((zs n I.hi : Rat) : ℝ)
    have hlo' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    have hx0 : 0 ≤ x := hlo'.trans hx.1
    have hhi : (0 : Rat) ≤ I.hi := by
      have hhi' : (0 : ℝ) ≤ (I.hi : ℝ) := hx0.trans hx.2
      exact_mod_cast hhi'
    constructor
    · exact (sqrtLowerRat_le_sqrt (n := n) hlo).trans (Real.sqrt_le_sqrt hx.1)
    · exact (Real.sqrt_le_sqrt hx.2).trans (sqrt_le_sqrtUpperRat (n := n) hhi)
  · simp only [sqrt?, if_neg hlo, reduceCtorEq] at h

end RatInterval

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def qM (t : ℝ) : ℝ :=
  1 / t ^ 2 +
    qG *
      (-1 / (taoUpperEdge - t) +
        1 / (qC - t)) +
    qF *
      (-1 / (taoUpperEdge - t) +
        1 / (qB - t)) +
    qI / (taoUpperEdge - t) ^ 2

theorem hasDerivAt_taoCaseThreePotentialDerivative {t : ℝ}
    (ht : t ≠ 0) (hM : taoUpperEdge - t ≠ 0)
    (ha : qC - t ≠ 0)
    (hb : qB - t ≠ 0) :
    HasDerivAt qJ
      (qM                                    t) t := by
  have hrecip : HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / t ^ 2) t := by
    convert! (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) ht using 1
    simp only [id_eq]
    field_simp [ht]
    ring
  have hA := ((qs hM).sub
    (qs ha)).const_mul qG
  have hB := ((qs hM).sub
    (qs hb)).const_mul qF
  have hC : HasDerivAt
      (fun x : ℝ ↦ qI / (taoUpperEdge - x))
      (qI            / (taoUpperEdge - t) ^ 2) t := by
    have hden : HasDerivAt (fun x : ℝ ↦ taoUpperEdge - x) (-1) t := by
      convert! (hasDerivAt_const t taoUpperEdge).sub (hasDerivAt_id t) using 1
      ring
    convert! (hasDerivAt_const t qI).div hden hM using 1
    field_simp [hM]
    ring
  convert! (((hrecip.add hA).add hB).add hC) using 1
  unfold qM
  ring

theorem qz {t : ℝ}
    (ht : t ≠ 0) (hM : taoUpperEdge - t ≠ 0)
    (ha : qC - t ≠ 0)
    (hb : qB - t ≠ 0) :
    HasDerivAt (deriv qD)
      (qM                                    t) t := by
  have htM : t ≠ taoUpperEdge := (sub_ne_zero.mp hM).symm
  have hta : t ≠ qC := (sub_ne_zero.mp ha).symm
  have htb : t ≠ qB := (sub_ne_zero.mp hb).symm
  have heq : Filter.EventuallyEq (nhds t)
      (deriv qD                   ) qJ                              := by
    filter_upwards [eventually_ne_nhds ht, eventually_ne_nhds htM,
      eventually_ne_nhds hta, eventually_ne_nhds htb] with y hy0 hyM hya hyb
    exact (qr hy0
      (sub_ne_zero.mpr hyM.symm) (sub_ne_zero.mpr hya.symm)
      (sub_ne_zero.mpr hyb.symm)).deriv
  exact (hasDerivAt_taoCaseThreePotentialDerivative ht hM ha hb).congr_of_eventuallyEq
    heq

theorem zd {t : ℝ}
    (ht : t ≠ 0) (hM : taoUpperEdge - t ≠ 0)
    (ha : qC - t ≠ 0)
    (hb : qB - t ≠ 0) :
    deriv^[2] qD t =
      qM                                    t := by
  rw [show deriv^[2] qD t =
      deriv (deriv qD                   ) t by rfl]
  exact (qz ht hM ha hb).deriv

theorem zG :
    0 < qR                     := by
  norm_num [qR]

theorem zg :
    qR                     < qC                := by
  norm_num [qR, qC]

theorem qh :
    qC                < qB                := by
  norm_num [qC, qB]

theorem qw :
    qC                < taoUpperEdge := by
  unfold qC taoUpperEdge
  nlinarith [qT]

theorem zP :
    qB                < taoUpperEdge := by
  unfold qB taoUpperEdge
  nlinarith [qT]

theorem zO :
    (51 / 20 : ℝ) < qO                       := by
  norm_num [qO]

theorem taoCaseThreePotentialSecondDerivative_pos_of_left
    {t : ℝ} (ht : t ∈ Ioo qR qC) :
    0 < qM                                    t := by
  have htPos : 0 < t := zG.trans ht.1
  have haPos : 0 < qC - t := sub_pos.mpr ht.2
  have hbPos : 0 < qB - t :=
    sub_pos.mpr (ht.2.trans qh)
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans qw)
  have hAinv : 0 < -1 / (taoUpperEdge - t) +
      1 / (qC                - t) := by
    have hden : qC                - t < taoUpperEdge - t := by
      linarith [qw]
    have := one_div_lt_one_div_of_lt haPos hden
    rw [neg_div]
    linarith
  have hBinv : 0 < -1 / (taoUpperEdge - t) +
      1 / (qB                - t) := by
    have hden : qB                - t < taoUpperEdge - t := by
      linarith [zP]
    have := one_div_lt_one_div_of_lt hbPos hden
    rw [neg_div]
    linarith
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hA : 0 < qG *
      (-1 / (taoUpperEdge - t) +
        1 / (qC - t)) :=
    mul_pos (by norm_num [qG]) hAinv
  have hB : 0 < qF *
      (-1 / (taoUpperEdge - t) +
        1 / (qB - t)) :=
    mul_pos (by norm_num [qF]) hBinv
  have hC : 0 < qI / (taoUpperEdge - t) ^ 2 :=
    div_pos (by norm_num [qI]) (sq_pos_of_pos hMPos)
  unfold qM
  linarith

theorem taoCaseThreePotential_convexOn_left :
    ConvexOn ℝ (Icc qR qC)
      qD                    := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact qu.mono fun _ ht ↦
      ⟨ht.1, ht.2.trans (by
        norm_num [qC, qO])⟩
  · rw [interior_Icc]
    intro t ht
    exact (qr
      (zG.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans qw)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans qh)).ne'
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (qz
      (zG.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans qw)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans qh)).ne'
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [zd
      (zG.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans qw)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans qh)).ne']
    exact (taoCaseThreePotentialSecondDerivative_pos_of_left ht).le

theorem taoCaseThreePotentialDerivative_pos_of_middle
    {t : ℝ} (ht : t ∈ Ioo qC qB) :
    0 < qJ                              t := by
  have haPos : 0 < qC                := by
    norm_num [qC]
  have htPos : 0 < t := haPos.trans ht.1
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans zP)
  have htaPos : 0 < t - qC := sub_pos.mpr ht.1
  have hbtPos : 0 < qB - t := sub_pos.mpr ht.2
  have hthreshold :
      4 * qB                - 3 * qC                < taoUpperEdge := by
    unfold qC qB taoUpperEdge
    nlinarith [qT]
  have hratioA : (3 : ℝ) <
      (taoUpperEdge - t) / (t - qC               ) := by
    rw [lt_div_iff₀ htaPos]
    nlinarith [ht.2, hthreshold]
  have hratioB : (4 : ℝ) <
      (taoUpperEdge - t) / (qB                - t) := by
    rw [lt_div_iff₀ hbtPos]
    nlinarith [ht.1, hthreshold]
  have hlogThree : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    have hbound := logLowerRat_le_log
      (n := 3) (r := (4 : Rat)) (by norm_num)
    have hrat : (4 / 3 : ℝ) <
        ((zn          3 4 : Rat) : ℝ) := by
      norm_num [zn, qb, zb]
    exact hrat.trans_le hbound
  have hlogA : (1 : ℝ) <
      Real.log |taoUpperEdge - t| -
        Real.log |qC                - t| := by
    rw [abs_of_pos hMPos,
      abs_of_neg (sub_neg.mpr ht.1)]
    rw [show -(qC - t) =
      t - qC                by ring]
    rw [← Real.log_div hMPos.ne' htaPos.ne']
    exact hlogThree.trans
      (Real.log_lt_log (by norm_num) hratioA)
  have hlogB : (4 / 3 : ℝ) <
      Real.log |taoUpperEdge - t| -
        Real.log |qB                - t| := by
    rw [abs_of_pos hMPos, abs_of_pos hbtPos]
    rw [← Real.log_div hMPos.ne' hbtPos.ne']
    exact hlogFour.trans
      (Real.log_lt_log (by norm_num) hratioB)
  have hrecip :
      -1 / qC                < -1 / t := by
    have hinv := one_div_lt_one_div_of_lt haPos ht.1
    simpa only [neg_div] using! neg_lt_neg hinv
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by
    norm_num
  have hMUpper : taoUpperEdge < (283 / 100 : ℝ) := by
    unfold taoUpperEdge
    have hsqrtNonneg := Real.sqrt_nonneg 2
    nlinarith
  have hC : (1 / 8 : ℝ) <
      qI            / (taoUpperEdge - t) := by
    rw [lt_div_iff₀ hMPos]
    have htLower : (163 / 100 : ℝ) < t := by
      simpa only [qC] using! ht.1
    norm_num only [qI]
    nlinarith [htLower, hMUpper]
  have hApos : 0 < qG            := by
    norm_num [qG]
  have hBpos : 0 < qF            := by
    norm_num [qF]
  have hscaledA := mul_lt_mul_of_pos_left hlogA hApos
  have hscaledB := mul_lt_mul_of_pos_left hlogB hBpos
  have hbase : 0 <
      -1 / qC + qG * 1 +
        qF            * (4 / 3) + (1 / 8 : ℝ) := by
    norm_num [qC, qG, qF]
  unfold qJ
  nlinarith

theorem taoCaseThreePotential_strictMonoOn_middle :
    StrictMonoOn qD
      (Icc qC                qB               ) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact qu.mono                                       fun _ ht ↦ by
      constructor
      · exact (by
          norm_num [qR, qC] at ht ⊢
          linarith [ht.1])
      · exact (by
          norm_num [qO, qB] at ht ⊢
          linarith [ht.2])
  · rw [interior_Icc]
    intro t ht
    rw [(qr
      (by
        have : 0 < qC                := by
          norm_num [qC]
        exact (this.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans zP)).ne'
      (sub_neg.mpr ht.1).ne
      (sub_pos.mpr ht.2).ne').deriv]
    exact taoCaseThreePotentialDerivative_pos_of_middle ht

private theorem zB
    {t : ℝ} :
    qM t =
      1 / t ^ 2 -
        (qG + qF) / (taoUpperEdge - t) -
        qG / (t - qC) -
        qF / (t - qB) +
        qI            / (taoUpperEdge - t) ^ 2 := by
  rw [qM,
    show qC - t =
      -(t - qC               ) by ring,
    show qB - t =
      -(t - qB               ) by ring,
    one_div_neg_eq_neg_one_div, one_div_neg_eq_neg_one_div]
  ring

theorem taoCaseThreePotentialSecondDerivative_neg_of_right_low
    {t : ℝ} (htLower : qB < t)
    (htUpper : t ≤ (11 / 5 : ℝ)) :
    qM                                    t < 0 := by
  have htPos : 0 < t := by
    have : 0 < qB                := by
      norm_num [qB]
    exact this.trans htLower
  have htaPos : 0 < t - qC :=
    sub_pos.mpr (qh.trans htLower)
  have htbPos : 0 < t - qB := sub_pos.mpr htLower
  have hMPos : 0 < taoUpperEdge - t := by
    have hM : (14 / 5 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [qT]
    linarith
  rw [zB]
  have htBound : (19 / 10 : ℝ) < t := by
    norm_num [qB] at htLower ⊢
    linarith
  have htSq : (10 / 3 : ℝ) < t ^ 2 := by
    nlinarith
  have hfirst : 1 / t ^ 2 < (3 / 10 : ℝ) := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 10 / 3) htSq
    norm_num at h ⊢
    exact h
  have hu : (3 / 5 : ℝ) < taoUpperEdge - t := by
    have hM : (14 / 5 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [qT]
    linarith
  have huSq : (9 / 25 : ℝ) < (taoUpperEdge - t) ^ 2 := by
    nlinarith
  have hC : qI / (taoUpperEdge - t) ^ 2 <
      (13 / 30 : ℝ) := by
    rw [div_lt_iff₀ (sq_pos_of_pos hMPos)]
    unfold qI
    nlinarith
  have htaUpper : t - qC                ≤ (57 / 100 : ℝ) := by
    unfold qC
    linarith
  have htbUpper : t - qB                ≤ (281 / 1000 : ℝ) := by
    unfold qB
    linarith
  have hA : -qG / (t - qC) ≤
      -qG            / (57 / 100 : ℝ) := by
    have hinv := one_div_le_one_div_of_le htaPos htaUpper
    have hmul := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ qG            by norm_num [qG])
    convert! neg_le_neg hmul using 1 <;> ring
  have hB : -qF / (t - qB) ≤
      -qF            / (281 / 1000 : ℝ) := by
    have hinv := one_div_le_one_div_of_le htbPos htbUpper
    have hmul := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ qF            by norm_num [qF])
    convert! neg_le_neg hmul using 1 <;> ring
  have hshared :
      -(qG            + qF           ) / (taoUpperEdge - t) < 0 := by
    exact div_neg_of_neg_of_pos (by
      norm_num [qG, qF]) hMPos
  have hbase :
      (3 / 10 : ℝ) + 13 / 30 -
        qG / (57 / 100) -
        qF            / (281 / 1000) < 0 := by
    norm_num [qG, qF]
  ring_nf at hfirst hC hA hB hshared hbase ⊢
  linarith

theorem taoCaseThreePotentialSecondDerivative_neg_of_right_high
    {t : ℝ} (htLower : (11 / 5 : ℝ) ≤ t)
    (htUpper : t < (253 / 100 : ℝ)) :
    qM                                    t < 0 := by
  have htPos : 0 < t := by linarith
  have htaPos : 0 < t - qC                := by
    norm_num [qC] at htLower ⊢
    linarith
  have htbPos : 0 < t - qB                := by
    norm_num [qB] at htLower ⊢
    linarith
  have hMPos : 0 < taoUpperEdge - t := by
    have hM : (14 / 5 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [qT]
    linarith
  rw [zB]
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hsqrtNonneg := Real.sqrt_nonneg 2
  have hsqrtLower : (707 / 500 : ℝ) < Real.sqrt 2 := by
    nlinarith
  have hu : (149 / 500 : ℝ) < taoUpperEdge - t := by
    unfold taoUpperEdge
    linarith
  have huSq : (149 / 500 : ℝ) ^ 2 <
      (taoUpperEdge - t) ^ 2 := by
    nlinarith
  let K : ℝ := qG + qF
  have hKpos : 0 < K := by
    dsimp only [K]
    norm_num [qG, qF]
  have hquadBase : qI <
      (7 / 20 : ℝ) * (149 / 500) ^ 2 +
        K * (149 / 500) := by
    dsimp only [K]
    norm_num [qG, qF, qI]
  have hquad : qI <
      (7 / 20 : ℝ) * (taoUpperEdge - t) ^ 2 +
        K * (taoUpperEdge - t) := by
    have hscaledSq := mul_lt_mul_of_pos_left huSq
      (by norm_num : (0 : ℝ) < 7 / 20)
    have hscaled := mul_lt_mul_of_pos_left hu hKpos
    linarith
  have hcombined :
      qI / (taoUpperEdge - t) ^ 2 -
          K / (taoUpperEdge - t) < (7 / 20 : ℝ) := by
    rw [show qI / (taoUpperEdge - t) ^ 2 -
        K / (taoUpperEdge - t) =
      (qI - K * (taoUpperEdge - t)) /
        (taoUpperEdge - t) ^ 2 by
          field_simp [hMPos.ne']]
    rw [div_lt_iff₀ (sq_pos_of_pos hMPos)]
    linarith
  have htSq : (121 / 25 : ℝ) ≤ t ^ 2 := by
    nlinarith
  have hfirst : 1 / t ^ 2 ≤ (25 / 121 : ℝ) := by
    have h := one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 121 / 25) htSq
    norm_num at h ⊢
    exact h
  have htaUpper : t - qC                < (9 / 10 : ℝ) := by
    unfold qC
    linarith
  have htbUpper : t - qB                < (611 / 1000 : ℝ) := by
    unfold qB
    linarith
  have hA : -qG / (t - qC) <
      -qG            / (9 / 10 : ℝ) := by
    have hinv := one_div_lt_one_div_of_lt htaPos htaUpper
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < qG            by norm_num [qG])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hB : -qF / (t - qB) <
      -qF            / (611 / 1000 : ℝ) := by
    have hinv := one_div_lt_one_div_of_lt htbPos htbUpper
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < qF            by norm_num [qF])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hbase : (25 / 121 : ℝ) + 7 / 20 -
      qG / (9 / 10) -
      qF            / (611 / 1000) < 0 := by
    norm_num [qG, qF]
  dsimp only [K] at hcombined
  ring_nf at hcombined hfirst hA hB hbase ⊢
  linarith

theorem taoCaseThreePotentialSecondDerivative_neg_of_right
    {t : ℝ} (ht : t ∈ Ioo qB (253 / 100 : ℝ)) :
    qM                                    t < 0 := by
  by_cases hsplit : t ≤ (11 / 5 : ℝ)
  · exact taoCaseThreePotentialSecondDerivative_neg_of_right_low
      ht.1 hsplit
  · exact taoCaseThreePotentialSecondDerivative_neg_of_right_high
      (le_of_not_ge hsplit) ht.2

theorem taoCaseThreePotential_concaveOn_right :
    ConcaveOn ℝ (Icc qB (253 / 100 : ℝ))
      qD                    := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact qu.mono                                       fun _ ht ↦ by
      constructor
      · have hfloor : qR                     < qB                := by
          norm_num [qR, qB]
        exact hfloor.le.trans ht.1
      · have hceiling : (253 / 100 : ℝ) < qO                       := by
          norm_num [qO]
        exact ht.2.trans hceiling.le
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [qT]
    exact (qr
      (by
        have h : 0 < qB                := by
          norm_num [qB]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (qh.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [qT]
    exact (qz
      (by
        have h : 0 < qB                := by
          norm_num [qB]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (qh.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < taoUpperEdge := by
      unfold taoUpperEdge
      nlinarith [qT]
    rw [zd
      (by
        have h : 0 < qB                := by
          norm_num [qB]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (qh.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne]
    exact (taoCaseThreePotentialSecondDerivative_neg_of_right ht).le

theorem taoCaseThreePotentialSecondDerivative_pos_of_upper
    {t : ℝ} (ht : t ∈ Ioo (51 / 20 : ℝ)
      qO) :
    0 < qM                                    t := by
  have htPos : 0 < t :=
    (by norm_num : (0 : ℝ) < 51 / 20).trans ht.1
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans qc)
  have htaPos : 0 < t - qC                := by
    norm_num [qC] at ht ⊢
    linarith [ht.1]
  have htbPos : 0 < t - qB                := by
    norm_num [qB] at ht ⊢
    linarith [ht.1]
  rw [zB]
  let K : ℝ := qG + qF
  let U : ℝ := 6961 / 25000
  have hKpos : 0 < K := by
    dsimp only [K]
    norm_num [qG, qF]
  have hUpos : 0 < U := by
    dsimp only [U]
    norm_num
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hsqrtNonneg := Real.sqrt_nonneg 2
  have hsqrtUpper : Real.sqrt 2 < (70711 / 50000 : ℝ) := by
    nlinarith
  have huUpper : taoUpperEdge - t < U := by
    dsimp only [U]
    unfold taoUpperEdge
    linarith [ht.1, hsqrtUpper]
  have huSq : (taoUpperEdge - t) ^ 2 < U ^ 2 := by
    nlinarith
  have hnumU : 0 < qI            - K * U := by
    dsimp only [K, U]
    norm_num [qG, qF, qI]
  have hnum : qI - K * U <
      qI            - K * (taoUpperEdge - t) := by
    nlinarith
  have hinvSq : 1 / U ^ 2 < 1 / (taoUpperEdge - t) ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hMPos) huSq
  have hcombined :
      qI / U ^ 2 - K / U <
        qI / (taoUpperEdge - t) ^ 2 -
          K / (taoUpperEdge - t) := by
    rw [show qI / U ^ 2 - K / U =
        (qI            - K * U) / U ^ 2 by
          field_simp [hUpos.ne']
      , show qI / (taoUpperEdge - t) ^ 2 -
          K / (taoUpperEdge - t) =
        (qI - K * (taoUpperEdge - t)) /
          (taoUpperEdge - t) ^ 2 by
          field_simp [hMPos.ne']]
    have hfirstStep :
        (qI - K * U) / U ^ 2 <
          (qI - K * U) /
            (taoUpperEdge - t) ^ 2 := by
      simpa only [div_eq_mul_inv, one_mul] using!
        mul_lt_mul_of_pos_left hinvSq hnumU
    have hsecondStep :
        (qI - K * U) /
            (taoUpperEdge - t) ^ 2 <
          (qI - K * (taoUpperEdge - t)) /
            (taoUpperEdge - t) ^ 2 := by
      exact div_lt_div_of_pos_right hnum
        (sq_pos_of_pos hMPos)
    exact hfirstStep.trans hsecondStep
  have htSq : t ^ 2 < 8 := by
    have hMPos' : 0 < taoUpperEdge := by
      unfold taoUpperEdge
      positivity
    have htM : t < taoUpperEdge :=
      ht.2.trans qc
    have hMsq : taoUpperEdge ^ 2 = 8 := by
      unfold taoUpperEdge
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  have hfirst : (1 / 8 : ℝ) < 1 / t ^ 2 := by
    have h := one_div_lt_one_div_of_lt (sq_pos_of_pos htPos) htSq
    norm_num at h ⊢
    exact h
  have htaLower : (51 / 20 : ℝ) - qC <
      t - qC                := by linarith [ht.1]
  have htbLower : (51 / 20 : ℝ) - qB <
      t - qB                := by linarith [ht.1]
  have hA : -qG /
        ((51 / 20 : ℝ) - qC) <
      -qG            / (t - qC               ) := by
    have hinv := one_div_lt_one_div_of_lt (by
      norm_num [qC]) htaLower
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < qG            by norm_num [qG])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hB : -qF /
        ((51 / 20 : ℝ) - qB) <
      -qF            / (t - qB               ) := by
    have hinv := one_div_lt_one_div_of_lt (by
      norm_num [qB]) htbLower
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < qF            by norm_num [qF])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hbase : 0 < (1 / 8 : ℝ) -
      qG / ((51 / 20 : ℝ) - qC) -
      qF / ((51 / 20 : ℝ) - qB) +
      (qI            / U ^ 2 - K / U) := by
    dsimp only [K, U]
    norm_num [qG, qF, qI,
      qC, qB]
  dsimp only [K] at hcombined ⊢
  ring_nf at hcombined hfirst hA hB hbase ⊢
  linarith

theorem taoCaseThreePotential_convexOn_upper :
    ConvexOn ℝ (Icc (51 / 20 : ℝ) qO)
      qD                    := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact qu.mono fun _ ht ↦
      ⟨(by
        have h : qR                     ≤ (51 / 20 : ℝ) := by
          norm_num [qR]
        exact h.trans ht.1), ht.2⟩
  · rw [interior_Icc]
    intro t ht
    exact (qr
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        qc)).ne'
      (sub_neg.mpr (by
        have h : qC                < (51 / 20 : ℝ) := by
          norm_num [qC]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : qB                < (51 / 20 : ℝ) := by
          norm_num [qB]
        exact h.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (qz
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        qc)).ne'
      (sub_neg.mpr (by
        have h : qC                < (51 / 20 : ℝ) := by
          norm_num [qC]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : qB                < (51 / 20 : ℝ) := by
          norm_num [qB]
        exact h.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [zd
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        qc)).ne'
      (sub_neg.mpr (by
        have h : qC                < (51 / 20 : ℝ) := by
          norm_num [qC]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : qB                < (51 / 20 : ℝ) := by
          norm_num [qB]
        exact h.trans ht.1)).ne]
    exact (taoCaseThreePotentialSecondDerivative_pos_of_upper ht).le

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

namespace RatInterval

def abs? (I : RatInterval) : Option RatInterval :=
  if 0 ≤ I.lo then some I
  else if I.hi ≤ 0 then some (neg I)
  else none

theorem abs_contains {I J : RatInterval} {x : ℝ}
    (hx : I.Contains x) (h : abs? I = some J) :
    J.Contains |x| := by
  by_cases hlo : 0 ≤ I.lo
  · rw [abs?, if_pos hlo] at h
    cases h
    have hloReal : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    rw [abs_of_nonneg (hloReal.trans hx.1)]
    exact hx
  · rw [abs?, if_neg hlo] at h
    by_cases hhi : I.hi ≤ 0
    · rw [if_pos hhi] at h
      cases h
      have hhiReal : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
      rw [abs_of_nonpos (hx.2.trans hhiReal)]
      exact neg_contains hx
    · simp only [if_neg hhi, reduceCtorEq] at h

end RatInterval

def qE
    (precision : Nat) (X : RatInterval) : Option RatInterval := do
  let AX ← RatInterval.abs? X
  let LX ← RatInterval.log? precision AX
  pure (RatInterval.sub X (RatInterval.mul X LX))

theorem qP
    {precision : Nat} {X R : RatInterval} {x : ℝ}
    (hX : X.Contains x)
    (hEval : qE precision X = some R) :
    R.Contains (qQ              x) := by
  cases hAX : RatInterval.abs? X with
  | none => simp [qE, hAX] at hEval
  | some AX =>
      cases hLX : RatInterval.log? precision AX with
      | none => simp [qE, hAX, hLX] at hEval
      | some LX =>
          simp [qE, hAX, hLX] at hEval
          subst R
          have hAbs := RatInterval.abs_contains hX hAX
          have hLog := RatInterval.log_contains hAbs hLX
          have hMul := RatInterval.mul_contains hX hLog
          simpa only [qQ] using!
            RatInterval.sub_contains hX hMul

def qK
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.sqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let logT ← RatInterval.log? precision T
  let FM ← qE precision (RatInterval.sub M T)
  let Fa ← qE precision
    (RatInterval.sub (RatInterval.point (163 / 100)) T)
  let Fb ← qE precision
    (RatInterval.sub (RatInterval.point (1919 / 1000)) T)
  let absM ← RatInterval.abs? (RatInterval.sub M T)
  let logM ← RatInterval.log? precision absM
  pure (RatInterval.sub
    (RatInterval.add
      (RatInterval.add (RatInterval.neg logT)
        (RatInterval.mul (RatInterval.point (192829 / 1000000))
          (RatInterval.sub FM Fa)))
      (RatInterval.mul (RatInterval.point (28 / 125))
        (RatInterval.sub FM Fb)))
    (RatInterval.mul (RatInterval.point (31 / 200)) logM))

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

theorem zU
    {precision : Nat} {T R : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : qK precision T = some R) :
    R.Contains (qD                    t) := by
  cases hS : RatInterval.sqrt? precision (RatInterval.point 2) with
  | none => simp [qK, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hlogT : RatInterval.log? precision T with
      | none =>
          simp [qK, hS, hlogT] at hEval
      | some logT =>
          cases hFM : qE precision
              (RatInterval.sub M T) with
          | none =>
              simp [qK, hS, M,
                hlogT, hFM] at hEval
          | some FM =>
              let XA := RatInterval.sub (RatInterval.point (163 / 100)) T
              cases hFa : qE precision XA with
              | none =>
                  simp [qK, hS,
                    hlogT, XA, hFa] at hEval
              | some Fa =>
                  let XB := RatInterval.sub
                    (RatInterval.point (1919 / 1000)) T
                  cases hFb : qE precision XB with
                  | none =>
                      simp [qK, hS,
                        hlogT, XA, hFa, XB, hFb] at hEval
                  | some Fb =>
                      cases hAbsM : RatInterval.abs?
                          (RatInterval.sub M T) with
                      | none =>
                          simp [qK, hS, M,
                            hlogT, hFM, XA, hFa, XB, hFb,
                            hAbsM] at hEval
                      | some absM =>
                          cases hLogM : RatInterval.log? precision absM with
                          | none =>
                              simp [qK, hS,
                                M, hlogT, hFM, XA, hFa, XB, hFb,
                                hAbsM, hLogM] at hEval
                          | some logM =>
                              simp [qK, hS,
                                M, hlogT, hFM, XA, hFa, XB, hFb,
                                hAbsM, hLogM] at hEval
                              subst R
                              have hSContains := RatInterval.sqrt_contains
                                (RatInterval.point_contains (2 : Rat)) hS
                              have hM : M.Contains taoUpperEdge := by
                                simpa only [M, taoUpperEdge,
                                  Rat.cast_ofNat] using!
                                  RatInterval.mul_contains
                                    (RatInterval.point_contains (2 : Rat))
                                    hSContains
                              have hMT := RatInterval.sub_contains hM hT
                              have hFMContains :=
                                qP hMT hFM
                              have hA :
                                  (RatInterval.point (163 / 100)).Contains
                                    qC                := by
                                simpa only [qC, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains (163 / 100 : Rat)
                              have hB :
                                  (RatInterval.point (1919 / 1000)).Contains
                                    qB                := by
                                simpa only [qB, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains
                                    (1919 / 1000 : Rat)
                              have hFaContains :=
                                qP
                                  (RatInterval.sub_contains hA hT) hFa
                              have hFbContains :=
                                qP
                                  (RatInterval.sub_contains hB hT) hFb
                              have hlogTContains :=
                                RatInterval.log_contains hT hlogT
                              have hlogMContains := RatInterval.log_contains
                                (RatInterval.abs_contains hMT hAbsM) hLogM
                              have hWeightA :
                                  (RatInterval.point
                                    (192829 / 1000000)).Contains
                                      qG            := by
                                simpa only [qG, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains
                                    (192829 / 1000000 : Rat)
                              have hWeightB :
                                  (RatInterval.point (28 / 125)).Contains
                                    qF            := by
                                simpa only [qF, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains (28 / 125 : Rat)
                              have hWeightC :
                                  (RatInterval.point (31 / 200)).Contains
                                    qI            := by
                                simpa only [qI, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  RatInterval.point_contains (31 / 200 : Rat)
                              have hValue := RatInterval.sub_contains
                                (RatInterval.add_contains
                                  (RatInterval.add_contains
                                    (RatInterval.neg_contains hlogTContains)
                                    (RatInterval.mul_contains hWeightA
                                      (RatInterval.sub_contains hFMContains
                                        hFaContains)))
                                  (RatInterval.mul_contains hWeightB
                                    (RatInterval.sub_contains hFMContains
                                      hFbContains)))
                                (RatInterval.mul_contains hWeightC
                                  hlogMContains)
                              simpa only [qD] using! hValue

theorem qv
    {precision : Nat} {T : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hcert : ∃ R,
      qK precision T = some R ∧ R.hi < 0) :
    qD                    t < 0 := by
  obtain ⟨R, hEval, hhi⟩ := hcert
  have hContains := zU hT hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

def qN
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.sqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let invT ← RatInterval.inv? T
  let MT := RatInterval.sub M T
  let absM ← RatInterval.abs? MT
  let logM ← RatInterval.log? precision absM
  let absA ← RatInterval.abs?
    (RatInterval.sub (RatInterval.point (163 / 100)) T)
  let logA ← RatInterval.log? precision absA
  let absB ← RatInterval.abs?
    (RatInterval.sub (RatInterval.point (1919 / 1000)) T)
  let logB ← RatInterval.log? precision absB
  let invM ← RatInterval.inv? MT
  pure (RatInterval.add
    (RatInterval.add
      (RatInterval.add (RatInterval.neg invT)
        (RatInterval.mul (RatInterval.point (192829 / 1000000))
          (RatInterval.sub logM logA)))
      (RatInterval.mul (RatInterval.point (28 / 125))
        (RatInterval.sub logM logB)))
    (RatInterval.mul (RatInterval.point (31 / 200)) invM))

theorem evalTaoCaseThreeDerivativeInterval_contains
    {precision : Nat} {T R : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : qN precision T = some R) :
    R.Contains (qJ                              t) := by
  cases hS : RatInterval.sqrt? precision (RatInterval.point 2) with
  | none => simp [qN, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hInvT : RatInterval.inv? T with
      | none =>
          simp [qN, hS, hInvT] at hEval
      | some invT =>
          let MT := RatInterval.sub M T
          cases hAbsM : RatInterval.abs? MT with
          | none =>
              simp [qN, hS, M, MT,
                hInvT, hAbsM] at hEval
          | some absM =>
              cases hLogM : RatInterval.log? precision absM with
              | none =>
                  simp [qN, hS, M, MT,
                    hInvT, hAbsM, hLogM] at hEval
              | some logM =>
                  let XA := RatInterval.sub
                    (RatInterval.point (163 / 100)) T
                  cases hAbsA : RatInterval.abs? XA with
                  | none =>
                      simp [qN, hS,
                        hInvT, XA, hAbsA] at hEval
                  | some absA =>
                      cases hLogA : RatInterval.log? precision absA with
                      | none =>
                          simp [qN, hS,
                            hInvT, XA, hAbsA,
                            hLogA] at hEval
                      | some logA =>
                          let XB := RatInterval.sub
                            (RatInterval.point (1919 / 1000)) T
                          cases hAbsB : RatInterval.abs? XB with
                          | none =>
                              simp [qN,
                                hS, hInvT, XA,
                                hAbsA, XB, hAbsB] at hEval
                          | some absB =>
                              cases hLogB : RatInterval.log? precision absB with
                              | none =>
                                  simp [qN,
                                    hS, hInvT, XA,
                                    hAbsA, XB, hAbsB,
                                    hLogB] at hEval
                              | some logB =>
                                  cases hInvM : RatInterval.inv? MT with
                                  | none =>
                                      simp [qN,
                                        hS, M, MT, hInvT, hAbsM,
                                        XA, hAbsA, hLogA, XB, hAbsB,
                                        hLogB, hInvM] at hEval
                                  | some invM =>
                                      simp [qN,
                                        hS, M, MT, hInvT, hAbsM, hLogM,
                                        XA, hAbsA, hLogA, XB, hAbsB,
                                        hLogB, hInvM] at hEval
                                      subst R
                                      have hSContains :=
                                        RatInterval.sqrt_contains
                                          (RatInterval.point_contains
                                            (2 : Rat)) hS
                                      have hM : M.Contains taoUpperEdge := by
                                        simpa only [M, taoUpperEdge,
                                          Rat.cast_ofNat] using!
                                          RatInterval.mul_contains
                                            (RatInterval.point_contains
                                              (2 : Rat)) hSContains
                                      have hMT := RatInterval.sub_contains hM hT
                                      have hA :
                                          (RatInterval.point (163 / 100)).Contains
                                            qC                := by
                                        simpa only [qC,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (163 / 100 : Rat)
                                      have hB :
                                          (RatInterval.point
                                            (1919 / 1000)).Contains
                                              qB                := by
                                        simpa only [qB,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (1919 / 1000 : Rat)
                                      have hlogMContains :=
                                        RatInterval.log_contains
                                          (RatInterval.abs_contains hMT hAbsM)
                                          hLogM
                                      have hlogAContains :=
                                        RatInterval.log_contains
                                          (RatInterval.abs_contains
                                            (RatInterval.sub_contains hA hT)
                                            hAbsA) hLogA
                                      have hlogBContains :=
                                        RatInterval.log_contains
                                          (RatInterval.abs_contains
                                            (RatInterval.sub_contains hB hT)
                                            hAbsB) hLogB
                                      have hInvTContains :=
                                        RatInterval.inv_contains hT hInvT
                                      have hInvMContains :=
                                        RatInterval.inv_contains hMT hInvM
                                      have hWeightA :
                                          (RatInterval.point
                                            (192829 / 1000000)).Contains
                                              qG            := by
                                        simpa only [qG,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (192829 / 1000000 : Rat)
                                      have hWeightB :
                                          (RatInterval.point (28 / 125)).Contains
                                            qF            := by
                                        simpa only [qF,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (28 / 125 : Rat)
                                      have hWeightC :
                                          (RatInterval.point (31 / 200)).Contains
                                            qI            := by
                                        simpa only [qI,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          RatInterval.point_contains
                                            (31 / 200 : Rat)
                                      have hValue := RatInterval.add_contains
                                        (RatInterval.add_contains
                                          (RatInterval.add_contains
                                            (RatInterval.neg_contains
                                              hInvTContains)
                                            (RatInterval.mul_contains hWeightA
                                              (RatInterval.sub_contains
                                                hlogMContains
                                                hlogAContains)))
                                          (RatInterval.mul_contains hWeightB
                                            (RatInterval.sub_contains
                                              hlogMContains hlogBContains)))
                                        (RatInterval.mul_contains hWeightC
                                          hInvMContains)
                                      simpa only [qJ,
                                        neg_div, one_div, one_mul] using! hValue

def qf
    (precision : Nat) : Option RatInterval := do
  let S ← RatInterval.sqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let A0 := RatInterval.point (163 / 100)
  let B0 := RatInterval.point (1919 / 1000)
  let logA ← RatInterval.log? precision A0
  let FM ← qE precision (RatInterval.sub M A0)
  let FB ← qE precision (RatInterval.sub B0 A0)
  let absM ← RatInterval.abs? (RatInterval.sub M A0)
  let logM ← RatInterval.log? precision absM
  pure (RatInterval.sub
    (RatInterval.add
      (RatInterval.add (RatInterval.neg logA)
        (RatInterval.mul (RatInterval.point (192829 / 1000000)) FM))
      (RatInterval.mul (RatInterval.point (28 / 125))
        (RatInterval.sub FM FB)))
    (RatInterval.mul (RatInterval.point (31 / 200)) logM))

theorem evalTaoCaseThreePotentialAtLeftA_contains
    {precision : Nat} {R : RatInterval}
    (hEval : qf precision = some R) :
    R.Contains (qD                    qC               ) := by
  cases hS : RatInterval.sqrt? precision (RatInterval.point 2) with
  | none => simp [qf, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      let A0 := RatInterval.point (163 / 100)
      let B0 := RatInterval.point (1919 / 1000)
      cases hlogA : RatInterval.log? precision A0 with
      | none =>
          simp [qf, hS, A0, hlogA] at hEval
      | some logA =>
          cases hFM : qE precision
              (RatInterval.sub M A0) with
          | none =>
              simp [qf, hS, M, A0,
                hlogA, hFM] at hEval
          | some FM =>
              cases hFB : qE precision
                  (RatInterval.sub B0 A0) with
              | none =>
                  simp [qf, hS, A0,
                    B0, hlogA, hFB] at hEval
              | some FB =>
                  cases hAbsM : RatInterval.abs?
                      (RatInterval.sub M A0) with
                  | none =>
                      simp [qf, hS, M, A0,
                        B0, hlogA, hFM, hFB, hAbsM] at hEval
                  | some absM =>
                      cases hLogM : RatInterval.log? precision absM with
                      | none =>
                          simp [qf, hS, M,
                            A0, B0, hlogA, hFM, hFB, hAbsM,
                            hLogM] at hEval
                      | some logM =>
                          simp [qf, hS, M,
                            A0, B0, hlogA, hFM, hFB, hAbsM,
                            hLogM] at hEval
                          subst R
                          have hSContains := RatInterval.sqrt_contains
                            (RatInterval.point_contains (2 : Rat)) hS
                          have hM : M.Contains taoUpperEdge := by
                            simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                              RatInterval.mul_contains
                                (RatInterval.point_contains (2 : Rat))
                                hSContains
                          have hA : A0.Contains qC                := by
                            simpa only [A0, qC, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (163 / 100 : Rat)
                          have hB : B0.Contains qB                := by
                            simpa only [B0, qB, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (1919 / 1000 : Rat)
                          have hFMContains :=
                            qP
                              (RatInterval.sub_contains hM hA) hFM
                          have hFBContains :=
                            qP
                              (RatInterval.sub_contains hB hA) hFB
                          have hlogAContains :=
                            RatInterval.log_contains hA hlogA
                          have hlogMContains := RatInterval.log_contains
                            (RatInterval.abs_contains
                              (RatInterval.sub_contains hM hA) hAbsM) hLogM
                          have hWeightA :
                              (RatInterval.point
                                (192829 / 1000000)).Contains
                                  qG            := by
                            simpa only [qG, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (192829 / 1000000 : Rat)
                          have hWeightB :
                              (RatInterval.point (28 / 125)).Contains
                                qF            := by
                            simpa only [qF, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (28 / 125 : Rat)
                          have hWeightC :
                              (RatInterval.point (31 / 200)).Contains
                                qI            := by
                            simpa only [qI, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (31 / 200 : Rat)
                          have hValue := RatInterval.sub_contains
                            (RatInterval.add_contains
                              (RatInterval.add_contains
                                (RatInterval.neg_contains hlogAContains)
                                (RatInterval.mul_contains hWeightA
                                  hFMContains))
                              (RatInterval.mul_contains hWeightB
                                (RatInterval.sub_contains hFMContains
                                  hFBContains)))
                            (RatInterval.mul_contains hWeightC hlogMContains)
                          convert! hValue using 1
                          unfold qD
                          rw [sub_self, zi]
                          ring

def qe
    (precision : Nat) : Option RatInterval := do
  let S ← RatInterval.sqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let A0 := RatInterval.point (163 / 100)
  let B0 := RatInterval.point (1919 / 1000)
  let logB ← RatInterval.log? precision B0
  let FM ← qE precision (RatInterval.sub M B0)
  let FA ← qE precision (RatInterval.sub A0 B0)
  let absM ← RatInterval.abs? (RatInterval.sub M B0)
  let logM ← RatInterval.log? precision absM
  pure (RatInterval.sub
    (RatInterval.add
      (RatInterval.add (RatInterval.neg logB)
        (RatInterval.mul (RatInterval.point (192829 / 1000000))
          (RatInterval.sub FM FA)))
      (RatInterval.mul (RatInterval.point (28 / 125)) FM))
    (RatInterval.mul (RatInterval.point (31 / 200)) logM))

theorem evalTaoCaseThreePotentialAtLeftB_contains
    {precision : Nat} {R : RatInterval}
    (hEval : qe precision = some R) :
    R.Contains (qD                    qB               ) := by
  cases hS : RatInterval.sqrt? precision (RatInterval.point 2) with
  | none => simp [qe, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      let A0 := RatInterval.point (163 / 100)
      let B0 := RatInterval.point (1919 / 1000)
      cases hlogB : RatInterval.log? precision B0 with
      | none =>
          simp [qe, hS, B0, hlogB] at hEval
      | some logB =>
          cases hFM : qE precision
              (RatInterval.sub M B0) with
          | none =>
              simp [qe, hS, M, B0,
                hlogB, hFM] at hEval
          | some FM =>
              cases hFA : qE precision
                  (RatInterval.sub A0 B0) with
              | none =>
                  simp [qe, hS, A0,
                    B0, hlogB, hFA] at hEval
              | some FA =>
                  cases hAbsM : RatInterval.abs?
                      (RatInterval.sub M B0) with
                  | none =>
                      simp [qe, hS, M, A0,
                        B0, hlogB, hFM, hFA, hAbsM] at hEval
                  | some absM =>
                      cases hLogM : RatInterval.log? precision absM with
                      | none =>
                          simp [qe, hS, M,
                            A0, B0, hlogB, hFM, hFA, hAbsM,
                            hLogM] at hEval
                      | some logM =>
                          simp [qe, hS, M,
                            A0, B0, hlogB, hFM, hFA, hAbsM,
                            hLogM] at hEval
                          subst R
                          have hSContains := RatInterval.sqrt_contains
                            (RatInterval.point_contains (2 : Rat)) hS
                          have hM : M.Contains taoUpperEdge := by
                            simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                              RatInterval.mul_contains
                                (RatInterval.point_contains (2 : Rat))
                                hSContains
                          have hA : A0.Contains qC                := by
                            simpa only [A0, qC, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (163 / 100 : Rat)
                          have hB : B0.Contains qB                := by
                            simpa only [B0, qB, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (1919 / 1000 : Rat)
                          have hFMContains :=
                            qP
                              (RatInterval.sub_contains hM hB) hFM
                          have hFAContains :=
                            qP
                              (RatInterval.sub_contains hA hB) hFA
                          have hlogBContains :=
                            RatInterval.log_contains hB hlogB
                          have hlogMContains := RatInterval.log_contains
                            (RatInterval.abs_contains
                              (RatInterval.sub_contains hM hB) hAbsM) hLogM
                          have hWeightA :
                              (RatInterval.point
                                (192829 / 1000000)).Contains
                                  qG            := by
                            simpa only [qG, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (192829 / 1000000 : Rat)
                          have hWeightB :
                              (RatInterval.point (28 / 125)).Contains
                                qF            := by
                            simpa only [qF, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (28 / 125 : Rat)
                          have hWeightC :
                              (RatInterval.point (31 / 200)).Contains
                                qI            := by
                            simpa only [qI, Rat.cast_div,
                              Rat.cast_ofNat] using! RatInterval.point_contains
                                (31 / 200 : Rat)
                          have hValue := RatInterval.sub_contains
                            (RatInterval.add_contains
                              (RatInterval.add_contains
                                (RatInterval.neg_contains hlogBContains)
                                (RatInterval.mul_contains hWeightA
                                  (RatInterval.sub_contains hFMContains
                                    hFAContains)))
                              (RatInterval.mul_contains hWeightB hFMContains))
                            (RatInterval.mul_contains hWeightC hlogMContains)
                          convert! hValue using 1
                          unfold qD
                          rw [sub_self, zi]
                          ring

def qt
    (precision : Nat) (q x : Rat) : Option RatInterval := do
  let P ← qK precision (RatInterval.point q)
  let D ← qN precision (RatInterval.point q)
  pure (RatInterval.add P
    (RatInterval.mul D (RatInterval.point (x - q))))

theorem zY
    {precision : Nat} {q x : Rat} {R : RatInterval}
    (hEval : qt precision q x = some R) :
    R.Contains (qD (q : ℝ) +
      qJ                              (q : ℝ) * ((x : ℝ) - (q : ℝ))) := by
  cases hP : qK precision
      (RatInterval.point q) with
  | none => simp [qt, hP] at hEval
  | some P =>
      cases hD : qN precision
          (RatInterval.point q) with
      | none =>
          simp [qt, hP, hD] at hEval
      | some D =>
          simp [qt, hP, hD] at hEval
          subst R
          exact RatInterval.add_contains
            (zU
              (RatInterval.point_contains q) hP)
            (RatInterval.mul_contains
              (evalTaoCaseThreeDerivativeInterval_contains
                (RatInterval.point_contains q) hD)
              (by simpa only [Rat.cast_sub] using!
                RatInterval.point_contains (x - q)))

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

theorem ConcaveOn.le_tangent_of_hasDerivAt
    {S : Set ℝ} {f : ℝ → ℝ} {q x d : ℝ}
    (hconc : ConcaveOn ℝ S f) (hq : q ∈ S) (hx : x ∈ S)
    (hderiv : HasDerivAt f d q) :
    f x ≤ f q + d * (x - q) := by
  rcases lt_trichotomy x q with hxq | rfl | hqx
  · have hs := hconc.deriv_le_slope hx hq hxq hderiv.differentiableAt
    rw [hderiv.deriv] at hs
    have hqsub : 0 < q - x := sub_pos.mpr hxq
    have hne : q - x ≠ 0 := hqsub.ne'
    have hslope : (q - x) * slope f x q = f q - f x := by
      rw [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hs hqsub.le
    rw [hslope] at hmul
    nlinarith
  · simp
  · have hs := hconc.slope_le_deriv hq hx hqx hderiv.differentiableAt
    rw [hderiv.deriv] at hs
    have hxsub : 0 < x - q := sub_pos.mpr hqx
    have hne : x - q ≠ 0 := hxsub.ne'
    have hslope : (x - q) * slope f q x = f x - f q := by
      rw [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hs hxsub.le
    rw [hslope] at hmul
    nlinarith

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def qd : Rat := 8771 / 4000

theorem taoCaseThree_floor_certificate :
    ∃ R, qK 50
      (RatInterval.point (953 / 1250)) = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseThree_leftA_certificate :
    ∃ R, qf                               50 = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseThree_leftB_certificate :
    ∃ R, qe                               50 = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseThree_left_tangent_certificate :
    ∃ R, qt 50
      qd                          (1919 / 1000) = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseThree_right_tangent_certificate :
    ∃ R, qt 50
      qd                          (253 / 100) = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseThree_transition_certificate :
    ∃ R, qK 50
      ⟨253 / 100, 51 / 20⟩ = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseThree_ceiling_certificate :
    ∃ R, qK 80
      (RatInterval.point (27987 / 10000)) = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseThreePotential_floor_neg :
    qD                    qR                     < 0 := by
  have hPoint := RatInterval.point_contains (953 / 1250 : Rat)
  have hContains :
      (RatInterval.point (953 / 1250)).Contains
        qR                     := by
    simpa only [qR, Rat.cast_div,
      Rat.cast_ofNat] using! hPoint
  exact qv
    hContains taoCaseThree_floor_certificate

theorem taoCaseThreePotential_leftA_neg :
    qD                    qC                < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_leftA_certificate
  have hContains := evalTaoCaseThreePotentialAtLeftA_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem taoCaseThreePotential_leftB_neg :
    qD                    qB                < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_leftB_certificate
  have hContains := evalTaoCaseThreePotentialAtLeftB_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem taoCaseThreePotential_ceiling_neg :
    qD                    qO                       < 0 := by
  have hPoint := RatInterval.point_contains (27987 / 10000 : Rat)
  have hContains :
      (RatInterval.point (27987 / 10000)).Contains
        qO                       := by
    simpa only [qO, Rat.cast_div,
      Rat.cast_ofNat] using! hPoint
  exact qv
    hContains taoCaseThree_ceiling_certificate

theorem za :
    ∀ t ∈ Icc (253 / 100 : ℝ) (51 / 20 : ℝ),
      qD                    t < 0 := by
  intro t ht
  have hContains : (RatInterval.mk (253 / 100) (51 / 20)).Contains t := by
    simpa only [RatInterval.Contains, Rat.cast_div,
      Rat.cast_ofNat] using! ht
  exact qv
    hContains taoCaseThree_transition_certificate

private theorem taoCaseThree_left_tangent_neg :
    qD (qd : ℝ) +
      qJ (qd : ℝ) *
        (qB                - (qd                          : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_left_tangent_certificate
  have hContains := zY hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  have hValue := hContains.2.trans_lt hhiReal
  simpa only [qB, Rat.cast_div,
    Rat.cast_ofNat] using! hValue

private theorem taoCaseThree_right_tangent_neg :
    qD (qd : ℝ) +
      qJ (qd : ℝ) *
        ((253 / 100 : ℝ) - (qd                          : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_right_tangent_certificate
  have hContains := zY hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  simpa only [Rat.cast_div, Rat.cast_ofNat] using!
    hContains.2.trans_lt hhiReal

theorem taoCaseThreePotential_neg_on_concave_right :
    ∀ t ∈ Icc qB (253 / 100 : ℝ),
      qD                    t < 0 := by
  intro t ht
  let q : ℝ := qd
  have hqOpen : q ∈ Ioo qB                (253 / 100 : ℝ) := by
    constructor <;>
      norm_num [q, qd, qB]
  have hq : q ∈ Icc qB (253 / 100 : ℝ) :=
    ⟨hqOpen.1.le, hqOpen.2.le⟩
  have hqPos : 0 < q := by
    norm_num [q, qd]
  have hM : taoUpperEdge - q ≠ 0 := by
    have hqM : q < taoUpperEdge := by
      have hqC : q < (253 / 100 : ℝ) := hqOpen.2
      have hCM : (253 / 100 : ℝ) < taoUpperEdge := by
        unfold taoUpperEdge
        nlinarith [qT]
      exact hqC.trans hCM
    exact (sub_pos.mpr hqM).ne'
  have ha : qC                - q ≠ 0 := by
    have : qC < q :=
      qh.trans hqOpen.1
    exact (sub_neg.mpr this).ne
  have hb : qB - q ≠ 0 :=
    (sub_neg.mpr hqOpen.1).ne
  have hderiv : HasDerivAt qD
      (qJ q) q :=
    qr hqPos.ne' hM ha hb
  have htangent := ConcaveOn.le_tangent_of_hasDerivAt
    taoCaseThreePotential_concaveOn_right hq ht hderiv
  by_cases hD : 0 ≤ qJ q
  · have hdelta : t - q ≤ (253 / 100 : ℝ) - q := by
      linarith [ht.2]
    have hmul := mul_le_mul_of_nonneg_left hdelta hD
    calc
      qD t ≤
          qD q +
            qJ q * (t - q) := htangent
      _ ≤ qD q +
          qJ q *
            ((253 / 100 : ℝ) - q) := by linarith
      _ < 0 := by
        simpa only [q] using! taoCaseThree_right_tangent_neg
  · have hDnonpos : qJ q ≤ 0 :=
      le_of_not_ge hD
    have hdelta : qB                - q ≤ t - q := by
      linarith [ht.1]
    have hmul := mul_le_mul_of_nonpos_left hdelta hDnonpos
    calc
      qD t ≤
          qD q +
            qJ q * (t - q) := htangent
      _ ≤ qD q +
          qJ q *
            (qB                - q) := by linarith
      _ < 0 := by
        simpa only [q] using! taoCaseThree_left_tangent_neg

theorem taoCaseThreePotential_neg_on_input :
    ∀ t ∈ Icc qR qO,
      qD                    t < 0 := by
  intro t ht
  by_cases hta : t ≤ qC
  · have hle := taoCaseThreePotential_convexOn_left.le_max_of_mem_Icc
      ⟨le_rfl, zg.le⟩
      ⟨zg.le, le_rfl⟩
      ⟨ht.1, hta⟩
    exact hle.trans_lt (max_lt taoCaseThreePotential_floor_neg
      taoCaseThreePotential_leftA_neg)
  · have hat : qC < t := lt_of_not_ge hta
    by_cases htb : t ≤ qB
    · exact (taoCaseThreePotential_strictMonoOn_middle.monotoneOn
        ⟨hat.le, htb⟩
        ⟨qh.le, le_rfl⟩ htb).trans_lt
          taoCaseThreePotential_leftB_neg
    · have hbt : qB < t := lt_of_not_ge htb
      by_cases htc : t ≤ (253 / 100 : ℝ)
      · exact taoCaseThreePotential_neg_on_concave_right t ⟨hbt.le, htc⟩
      · have hct : (253 / 100 : ℝ) < t := lt_of_not_ge htc
        by_cases htd : t ≤ (51 / 20 : ℝ)
        · exact za t ⟨hct.le, htd⟩
        · have hdt : (51 / 20 : ℝ) < t := lt_of_not_ge htd
          have hDneg : qD (51 / 20 : ℝ) < 0 :=
            za                                      _ ⟨by norm_num, le_rfl⟩
          have hle := taoCaseThreePotential_convexOn_upper.le_max_of_mem_Icc
            ⟨le_rfl, zO.le⟩
            ⟨zO.le, le_rfl⟩
            ⟨hdt.le, ht.2⟩
          exact hle.trans_lt (max_lt hDneg
            taoCaseThreePotential_ceiling_neg)

end

end WangTrial

end

section
open scoped BigOperators

open MeasureTheory Set Polynomial

namespace WangTrial

noncomputable section

def qL (ν : Measure ℝ) (t : ℝ) : ℝ :=
  -∫ x, Real.log |t - x| ∂ν

end

end WangTrial

end

section
open scoped ENNReal Real BoundedContinuousFunction

open MeasureTheory Set Filter

namespace WangTrial

noncomputable section

def logKernel (t x : ℝ) : ℝ := Real.log |x - t|

theorem integrableOn_logKernel_Icc {a b t : ℝ} (hab : a ≤ b) :
    IntegrableOn (logKernel t) (Icc a b) volume := by
  have hlog : IntervalIntegrable Real.log volume (a - t) (b - t) :=
    intervalIntegral.intervalIntegrable_log'
  have htranslate := hlog.comp_sub_right t
  have hinterval : IntervalIntegrable (logKernel t) volume a b := by
    change IntervalIntegrable (fun x ↦ Real.log |x - t|) volume a b
    simpa only [Real.log_abs, sub_add_cancel] using! htranslate
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hinterval

section FiniteRank

variable {X E ι κ : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

end FiniteRank

section CompactFiniteRank

variable {Y F : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end CompactFiniteRank

end

end WangTrial

end

section
open scoped ENNReal

open MeasureTheory Set

namespace WangTrial

noncomputable section

def qi (A a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal A • volume.restrict (Icc a b)

def qV : Measure ℝ :=
  Measure.dirac 0 +
    qi qG qC taoUpperEdge +
    qi qF qB taoUpperEdge +
    ENNReal.ofReal qI • Measure.dirac taoUpperEdge

instance instIsFiniteMeasureTaoIntervalTrialMeasure (A a b : ℝ) :
    IsFiniteMeasure (qi A a b) :=
  (volume.restrict (Icc a b)).smul_finite (by simp)

instance instIsFiniteMeasureTaoCaseThreeTrialMeasure :
    IsFiniteMeasure qV                       := by
  let : IsFiniteMeasure
      (ENNReal.ofReal qI • Measure.dirac taoUpperEdge) :=
    (Measure.dirac taoUpperEdge).smul_finite (by simp)
  unfold qV
  infer_instance

theorem taoCaseThreeTrialMeasure_singleton {s : ℝ}
    (hs0 : s ≠ 0) (hsM : s ≠ taoUpperEdge) :
    qV                       {s} = 0 := by
  simp [qV, hs0, hsM,
    qi]

theorem zZ (A a b : ℝ) :
    ∀ᵐ s ∂qi                      A a b, s ∈ Icc a b := by
  exact Measure.ae_smul_measure
    (ae_restrict_mem measurableSet_Icc) _

theorem ae_taoCaseThreeTrialMeasure_mem :
    ∀ᵐ s ∂qV,
      s = 0 ∨ s ∈ Icc qC                taoUpperEdge := by
  rw [qV, ae_add_measure_iff,
    ae_add_measure_iff, ae_add_measure_iff]
  constructor
  · constructor
    · constructor
      · simp
      · exact (zZ qG
          qC taoUpperEdge).mono
            (fun s hs ↦ Or.inr hs)
    · exact (zZ qF
        qB taoUpperEdge).mono (fun s hs ↦
          Or.inr ⟨by
            norm_num [qC, qB] at hs ⊢
            linarith, hs.2⟩)
  · apply Measure.ae_smul_measure
    refine (ae_dirac_iff (by measurability)).2 ?_
    refine Or.inr ⟨?_, le_rfl⟩
    unfold qC taoUpperEdge
    nlinarith [qT]

theorem integrable_log_sub_taoIntervalTrialMeasure
    {A a b r : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      (qi                      A a b) := by
  have hbase : Integrable (fun x : ℝ ↦ Real.log |x - r|)
      (volume.restrict (Icc a b)) := by
    simpa only [logKernel] using!
      (integrableOn_logKernel_Icc (t := r) hab)
  exact hbase.smul_measure (by simp)

theorem qj
    {A a b t : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (qi                      A a b) := by
  refine (integrable_log_sub_taoIntervalTrialMeasure
    (A := A) (r := t) hab).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]

theorem zj (a t : ℝ) :
    qL (Measure.dirac a) t =
      -Real.log |t - a| := by
  simp [qL]

theorem zS
    {A a b t : ℝ} (hA : 0 ≤ A) (hab : a ≤ b) :
    qL (qi A a b) t =
      A * (∫ s in a..b, -Real.log |t - s|) := by
  unfold qL qi
  rw [integral_smul_measure, ENNReal.toReal_ofReal hA]
  have hset :
      (∫ s, Real.log |t - s| ∂volume.restrict (Icc a b)) =
        ∫ s in a..b, Real.log |t - s| := by
    rw [intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  rw [hset, intervalIntegral.integral_neg]
  simp only [smul_eq_mul]
  ring

theorem zN
    {nu mu : Measure ℝ} {t : ℝ}
    (hnu : Integrable (fun x : ℝ ↦ Real.log |t - x|) nu)
    (hmu : Integrable (fun x : ℝ ↦ Real.log |t - x|) mu) :
    qL (nu + mu) t =
      qL                       nu t + qL                       mu t := by
  unfold qL
  rw [integral_add_measure hnu hmu]
  ring

theorem taoCaseThreeA_nonnegative : 0 ≤ qG            := by
  norm_num [qG]

theorem taoCaseThreeB_nonnegative : 0 ≤ qF            := by
  norm_num [qF]

theorem taoCaseThreeC_nonnegative : 0 ≤ qI            := by
  norm_num [qI]

theorem zR :
    qC                ≤ taoUpperEdge := by
  unfold qC taoUpperEdge
  nlinarith [qT]

theorem zQ :
    qB                ≤ taoUpperEdge := by
  unfold qB taoUpperEdge
  nlinarith [qT]

theorem integrable_log_t_sub_taoCaseThreeTrialMeasure (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      qV                       := by
  unfold qV
  apply Integrable.add_measure
  · apply Integrable.add_measure
    · apply Integrable.add_measure
      · apply integrable_dirac
        finiteness
      · exact qj
          zR
    · exact qj
        zQ
  · exact (integrable_dirac (by finiteness)).smul_measure (by simp)

theorem integrable_log_sub_taoCaseThreeTrialMeasure (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      qV                       := by
  refine (integrable_log_t_sub_taoCaseThreeTrialMeasure r).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]

theorem taoCaseThreeTrialMeasure_potential {t : ℝ} (ht : 0 < t) :
    qL qV t =
      qD                    t := by
  let mu0 : Measure ℝ := Measure.dirac 0
  let muA : Measure ℝ :=
    qi qG qC taoUpperEdge
  let muB : Measure ℝ :=
    qi qF qB taoUpperEdge
  let muC : Measure ℝ :=
    ENNReal.ofReal qI • Measure.dirac taoUpperEdge
  have h0 : Integrable (fun x : ℝ ↦ Real.log |t - x|) mu0 := by
    dsimp only [mu0]
    exact integrable_dirac (by finiteness)
  have hA : Integrable (fun x : ℝ ↦ Real.log |t - x|) muA := by
    dsimp only [muA]
    exact qj
      zR
  have hB : Integrable (fun x : ℝ ↦ Real.log |t - x|) muB := by
    dsimp only [muB]
    exact qj
      zQ
  have hC : Integrable (fun x : ℝ ↦ Real.log |t - x|) muC := by
    dsimp only [muC]
    exact (integrable_dirac (by finiteness)).smul_measure (by simp)
  have hCpot : qL muC t =
      -qI            * Real.log |t - taoUpperEdge| := by
    dsimp only [muC]
    unfold qL
    rw [integral_smul_measure, ENNReal.toReal_ofReal
      taoCaseThreeC_nonnegative, integral_dirac]
    simp only [smul_eq_mul]
    ring
  change qL (((mu0 + muA) + muB) + muC) t = _
  rw [zN ((h0.add_measure hA).add_measure hB) hC,
    zN (h0.add_measure hA) hB,
    zN h0 hA,
    show qL                       mu0 t = -Real.log |t| by
      dsimp only [mu0]
      rw [zj, sub_zero],
    show qL muA t =
        qG *
          (∫ s in qC..taoUpperEdge,
            -Real.log |t - s|) by
      dsimp only [muA]
      exact zS taoCaseThreeA_nonnegative
        zR,
    show qL muB t =
        qF *
          (∫ s in qB..taoUpperEdge,
            -Real.log |t - s|) by
      dsimp only [muB]
      exact zS taoCaseThreeB_nonnegative
        zQ,
    hCpot]
  rw [abs_of_pos ht, zC,
    zC, abs_sub_comm]
  unfold qD
  ring

end

end WangTrial

end

section
open MeasureTheory Set

namespace WangTrial

noncomputable section

theorem zc
    {t0 : ℝ}
    (ht0Lower : zE ≤ t0)
    (ht0Upper : t0 ≤ qo) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      qL                       qV                       t < 0 := by
  intro t ht
  have hinput := tao_case_three_center_interval_mem_input
    ht0Lower ht0Upper ht
  have htPos : 0 < t :=
    zG.trans_le hinput.1
  rw [taoCaseThreeTrialMeasure_potential htPos]
  exact taoCaseThreePotential_neg_on_input t hinput

theorem ae_taoCaseThreeTrialMeasure_source_support
    {t0 : ℝ} (ht0Upper : t0 ≤ qo) :
    ∀ᵐ s ∂qV,
      s = 0 ∨ s ∈ Ioc (t0 - 1) taoUpperEdge := by
  filter_upwards [ae_taoCaseThreeTrialMeasure_mem] with s hs
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, hs.2⟩
    have hleft : t0 - 1 < qC                := by
      unfold qo qC at *
      linarith
    exact hleft.trans_le hs.1

theorem taoCaseThreeTrialMeasure_singleton_on_rootInterval
    {t0 s : ℝ}
    (ht0Lower : zE ≤ t0)
    (ht0Upper : t0 ≤ qo)
    (hs : s ∈ Icc (t0 - 1) (t0 + 1)) :
    qV                       {s} = 0 := by
  apply taoCaseThreeTrialMeasure_singleton
  · have hleftPos : 0 < t0 - 1 := by
      unfold zE at ht0Lower
      norm_num at ht0Lower ⊢
      linarith
    exact ne_of_gt (hleftPos.trans_le hs.1)
  · have hsUpper : s < taoUpperEdge := by
      have hceiling : qO < taoUpperEdge :=
        qc
      unfold qo qO at *
      linarith [hs.2]
    exact ne_of_lt hsUpper

end

end WangTrial

end

open MeasureTheory Set WangTrial

theorem middle : OMA.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1.H2 := by
  intro a ha ha₁
  let ν := qV
  have hc : zE                      ≤ a + 1 := by
    unfold zE
    linarith
  have hd : a + 1 ≤ qo                        := by
    unfold qo
    linarith
  refine ⟨ν, inferInstanceAs (IsFiniteMeasure qV), ?_, ?_, ?_⟩
  · intro he
    have hpos := zc hc hd (a + 1)
      (show a + 1 ∈ Icc (a + 1 - 1) (a + 1 + 1) by constructor <;> linarith)
    change qV = 0 at he
    simp [qL, he] at hpos
  · apply MeasureTheory.ae_iff.mp
    filter_upwards [ae_taoCaseThreeTrialMeasure_source_support hd] with s hs
    change s ∈ ({0} ∪ Icc a (2 * Real.sqrt 2) : Set ℝ)
    rcases hs with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith [hs.1], hs.2⟩
  · intro t ht
    have ht' : t ∈ Icc (a + 1 - 1) (a + 1 + 1) := by constructor <;> linarith [ht.1, ht.2]
    refine ⟨taoCaseThreeTrialMeasure_singleton_on_rootInterval hc hd ht',
      integrable_log_sub_taoCaseThreeTrialMeasure t, ?_⟩
    have hneg := zc hc hd t ht'
    change -(∫ s, Real.log |t - s| ∂ν) < 0 at hneg
    simp_rw [abs_sub_comm t] at hneg
    linarith

end MiddleTrialProof

namespace MiddleTrialProof

/- Tao's interval-density trial from Shouqiao Wang's proof of Erdős 1038.
Port of plby/lean-proofs @8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
from ShouqiaoW/erdos @dc20752268ede5a3548e3d63ae74e45c3cfcf78c.
The bridge applies the source measure directly on the pinned support and root interval.

MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
-- Credit: @marcusbuffett

section
open scoped ENNReal Real

open MeasureTheory Set Polynomial

namespace WangTrial

noncomputable section

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

theorem sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_sq]

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

end

end WangTrial

end

section
open Set

open scoped Interval

namespace WangTrial

noncomputable section

def zJ (A a b t : ℝ) : ℝ :=
  -Real.log |t| + A * (∫ s in a..b, -Real.log |t - s|)

theorem taoPointIntervalTrialPotential_eq
    (A a b t : ℝ) :
    zJ A a b t =
      -Real.log |t| +
        A * (qQ              (b - t) - qQ              (a - t)) := by
  rw [zJ, zC]

def qq : ℝ := 7987 / 10000

def zW : ℝ := 17987 / 10000

def qk : ℝ := 7233 / 10000

def qA : ℝ := 1134371 / 500000

def qH (t : ℝ) : ℝ :=
  -Real.log t +
    qk *
      (qQ (taoUpperEdge - t) -
        qQ (qA - t))

theorem tao_case_two_trial_eq_potential {t : ℝ} (ht : 0 < t) :
    zJ qk
        qA taoUpperEdge t =
      qH                  t := by
  rw [taoPointIntervalTrialPotential_eq]
  simp only [abs_of_pos ht]
  rfl

theorem tao_case_two_center_interval_mem_floor
    {t0 t : ℝ} (ht0 : zW ≤ t0)
    (ht : t ∈ Icc (t0 - 1) (t0 + 1)) :
    qq              ≤ t := by
  unfold zW qq at *
  linarith [ht.1]

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def qU (t : ℝ) : ℝ :=
  -1 / t + qk *
    (Real.log |taoUpperEdge - t| -
      Real.log |qA - t|)

def qW (t : ℝ) : ℝ :=
  1 / t ^ 2 + qk *
    (-1 / (taoUpperEdge - t) +
      1 / (qA - t))

theorem zF {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : qA - t ≠ 0) :
    HasDerivAt qH
      (qU                            t) t := by
  have hzero : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-1 / t) t := by
    convert! (Real.hasDerivAt_log ht).neg using 1
    ring
  have hinterval :=
    (qn hM).sub
      (qn ha)
  have hscaled := hinterval.const_mul qk
  convert! hzero.add hscaled using 1

theorem hasDerivAt_taoCaseTwoPotentialDerivative {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : qA - t ≠ 0) :
    HasDerivAt qU
      (qW                                  t) t := by
  have hrecip : HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / t ^ 2) t := by
    convert! (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) ht using 1
    simp only [id_eq]
    field_simp [ht]
    ring
  have hlogs := (qs hM).sub
    (qs ha)
  have hscaled := hlogs.const_mul qk
  convert! hrecip.add hscaled using 1
  unfold qW
  ring

theorem zD {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : qA - t ≠ 0) :
    HasDerivAt (deriv qH)
      (qW                                  t) t := by
  have htM : t ≠ taoUpperEdge := (sub_ne_zero.mp hM).symm
  have hta : t ≠ qA := (sub_ne_zero.mp ha).symm
  have heq : Filter.EventuallyEq (nhds t)
      (deriv qH                 ) qU                            := by
    filter_upwards [eventually_ne_nhds ht, eventually_ne_nhds htM,
      eventually_ne_nhds hta] with y hy0 hyM hya
    exact (zF hy0
      (sub_ne_zero.mpr hyM.symm) (sub_ne_zero.mpr hya.symm)).deriv
  exact (hasDerivAt_taoCaseTwoPotentialDerivative ht hM ha).congr_of_eventuallyEq
    heq

theorem zh {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : qA - t ≠ 0) :
    deriv^[2] qH t =
      qW                                  t := by
  rw [show deriv^[2] qH t =
      deriv (deriv qH                 ) t by rfl]
  exact (zD ht hM ha).deriv

theorem zL :
    ContinuousOn qH                  (Ioi (0 : ℝ)) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ht0 : t ≠ 0 := ht.ne'
  have hzero : ContinuousAt (fun x : ℝ ↦ -Real.log x) t :=
    (Real.continuousAt_log ht0).neg
  have hM : ContinuousAt
      (fun x : ℝ ↦ qQ (taoUpperEdge - x)) t :=
    zH.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have ha : ContinuousAt
      (fun x : ℝ ↦ qQ (qA - x)) t :=
    zH.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  exact hzero.add ((hM.sub ha).const_mul qk)

theorem qy :
    qA                     ≤ taoUpperEdge := by
  unfold qA taoUpperEdge
  nlinarith [qT]

theorem taoCaseTwoA_nonneg : 0 ≤ qk          := by
  norm_num [qk]

theorem taoCaseTwoA_pos : 0 < qk          := by
  norm_num [qk]

theorem zT                     : 0 < qq              := by
  norm_num [qq]

theorem zf :
    qq              < qA                     := by
  norm_num [qq, qA]

theorem qS :
    qA                     < taoUpperEdge := by
  unfold qA taoUpperEdge
  nlinarith [qT]

theorem zA :
    taoUpperEdge - qA                     < 1 := by
  unfold taoUpperEdge qA
  nlinarith [sqrt_two_lt_three_halves]

theorem taoCaseTwoPotentialSecondDerivative_pos_of_left
    {t : ℝ} (ht : t ∈ Ioo qq qA) :
    0 < qW                                  t := by
  have htPos : 0 < t := zT.trans ht.1
  have haPos : 0 < qA - t := sub_pos.mpr ht.2
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans qS)
  have hInv :
      0 < -1 / (taoUpperEdge - t) +
        1 / (qA                     - t) := by
    have hden : qA                     - t < taoUpperEdge - t := by
      linarith [qS]
    have hlt : 1 / (taoUpperEdge - t) <
        1 / (qA - t) :=
      one_div_lt_one_div_of_lt haPos hden
    rw [neg_div]
    linarith
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hsecond : 0 < qk *
      (-1 / (taoUpperEdge - t) +
        1 / (qA - t)) :=
    mul_pos taoCaseTwoA_pos hInv
  unfold qW
  linarith

theorem taoCaseTwoPotentialSecondDerivative_neg_of_middle
    {t : ℝ} (ht : t ∈ Ioo qA taoUpperEdge) :
    qW                                  t < 0 := by
  have haTwo : 2 < qA                     := by
    norm_num [qA]
  have htTwo : 2 < t := haTwo.trans ht.1
  have htSq : 4 < t ^ 2 := by nlinarith
  have hfirst : 1 / t ^ 2 < (1 / 4 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) htSq
  have huPos : 0 < t - qA := sub_pos.mpr ht.1
  have hvPos : 0 < taoUpperEdge - t := sub_pos.mpr ht.2
  have huOne : t - qA                     < 1 := by
    linarith [zA]
  have hvOne : taoUpperEdge - t < 1 := by
    linarith [zA]
  have hInvU : 1 < 1 / (t - qA) :=
    one_lt_one_div huPos huOne
  have hInvV : 1 < 1 / (taoUpperEdge - t) :=
    one_lt_one_div hvPos hvOne
  have hbracket :
      -1 / (taoUpperEdge - t) +
          1 / (qA                     - t) < -2 := by
    rw [show qA - t =
      -(t - qA                    ) by ring,
      one_div_neg_eq_neg_one_div]
    rw [neg_div]
    linarith
  have hscaled := mul_lt_mul_of_pos_left hbracket taoCaseTwoA_pos
  have hASevenTenths : (7 / 10 : ℝ) < qk          := by
    norm_num [qk]
  have hscaledBound : qk *
      (-1 / (taoUpperEdge - t) +
        1 / (qA                     - t)) < -(7 / 5 : ℝ) := by
    calc
      qk *
          (-1 / (taoUpperEdge - t) +
            1 / (qA - t)) <
          qk * (-2) := hscaled
      _ < -(7 / 5 : ℝ) := by nlinarith
  unfold qW
  linarith

theorem taoCaseTwoPotentialSecondDerivative_pos_of_right
    {t : ℝ} (ht : taoUpperEdge < t) :
    0 < qW                                  t := by
  have huPos : 0 < t - taoUpperEdge := sub_pos.mpr ht
  have hvPos : 0 < t - qA :=
    sub_pos.mpr (qS.trans ht)
  have huv : t - taoUpperEdge < t - qA                     := by
    linarith [qS]
  have hInv := one_div_lt_one_div_of_lt huPos huv
  have hbracket :
      0 < -1 / (taoUpperEdge - t) +
        1 / (qA                     - t) := by
    rw [show taoUpperEdge - t = -(t - taoUpperEdge) by ring,
      show qA - t =
        -(t - qA                    ) by ring,
      neg_div_neg_eq, one_div_neg_eq_neg_one_div]
    linarith
  have htPos : 0 < t := by
    have hMPos : 0 < taoUpperEdge := by
      unfold taoUpperEdge
      positivity
    exact hMPos.trans ht
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hsecond := mul_pos taoCaseTwoA_pos hbracket
  unfold qW
  linarith

theorem taoCaseTwoPotential_convexOn_left :
    ConvexOn ℝ (Icc qq qA)
      qH                  := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact zL.mono fun _ ht ↦
      zT.trans_le ht.1
  · rw [interior_Icc]
    intro t ht
    exact (zF
      (zT.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans qS)).ne'
      (sub_pos.mpr ht.2).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (zD
      (zT.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans qS)).ne'
      (sub_pos.mpr ht.2).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [zh
      (zT.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans qS)).ne'
      (sub_pos.mpr ht.2).ne']
    exact (taoCaseTwoPotentialSecondDerivative_pos_of_left ht).le

theorem taoCaseTwoPotential_concaveOn_middle :
    ConcaveOn ℝ (Icc qA taoUpperEdge)
      qH                  := by
  have haPos : 0 < qA                     := by
    norm_num [qA]
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact zL.mono fun _ ht ↦
      (by
        exact haPos.trans_le ht.1)
  · rw [interior_Icc]
    intro t ht
    exact (zF
      (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_neg.mpr ht.1).ne).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (zD
      (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_neg.mpr ht.1).ne).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [zh (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne' (sub_neg.mpr ht.1).ne]
    exact (taoCaseTwoPotentialSecondDerivative_neg_of_middle ht).le

theorem taoCaseTwoPotential_convexOn_right :
    ConvexOn ℝ (Icc taoUpperEdge (taoUpperEdge + 1))
      qH                  := by
  have hMPos : 0 < taoUpperEdge := by
    unfold taoUpperEdge
    positivity
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact zL.mono                                   fun _ ht ↦ by
      exact hMPos.trans_le ht.1
  · rw [interior_Icc]
    intro t ht
    exact (zF
      (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (qS.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (zD
      (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (qS.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [zh (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (qS.trans ht.1)).ne]
    exact (taoCaseTwoPotentialSecondDerivative_pos_of_right ht.1).le

theorem zM
    {t : ℝ} (ht : taoUpperEdge + 1 ≤ t) :
    qH                  t < 0 := by
  have htOne : 1 < t := by
    have hMPos : 0 < taoUpperEdge := by
      unfold taoUpperEdge
      positivity
    linarith
  have hlogt : -Real.log t < 0 := neg_lt_zero.mpr (Real.log_pos htOne)
  have hkernelNonneg :
      0 ≤ ∫ s in qA..taoUpperEdge,
        Real.log |t - s| := by
    apply intervalIntegral.integral_nonneg qy
    intro s hs
    have hdist : 1 ≤ t - s := by
      linarith [hs.2]
    rw [abs_of_nonneg (le_trans (by norm_num) hdist)]
    exact Real.log_nonneg hdist
  have hkernel :
      (∫ s in qA..taoUpperEdge,
          -Real.log |t - s|) ≤ 0 := by
    rw [intervalIntegral.integral_neg]
    linarith
  have hscaled :
      qk *
          (∫ s in qA..taoUpperEdge,
            -Real.log |t - s|) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos taoCaseTwoA_nonneg hkernel
  rw [← tao_case_two_trial_eq_potential (lt_trans zero_lt_one htOne)]
  unfold zJ
  rw [abs_of_pos (lt_trans zero_lt_one htOne)]
  linarith

theorem tao_case_two_of_compact_certificate
    (hcompact : ∀ t ∈ Icc qq (taoUpperEdge + 1),
      qH t < 0) :
    ∀ t, qq              ≤ t → qH                  t < 0 := by
  intro t ht
  by_cases hupper : t ≤ taoUpperEdge + 1
  · exact hcompact t ⟨ht, hupper⟩
  · exact zM
      (le_of_not_ge hupper)

end

end WangTrial

end

section
open Finset

namespace WangTrial

noncomputable section

end

end WangTrial

end

section
namespace WangTrial

noncomputable section


namespace RatInterval

end RatInterval

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

namespace RatInterval

end RatInterval

def qa
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.sqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let logT ← RatInterval.log? precision T
  let FM ← qE precision (RatInterval.sub M T)
  let Fa ← qE precision
    (RatInterval.sub (RatInterval.point (1134371 / 500000)) T)
  pure (RatInterval.add (RatInterval.neg logT)
    (RatInterval.mul (RatInterval.point (7233 / 10000))
      (RatInterval.sub FM Fa)))

theorem zX
    {precision : Nat} {T R : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : qa precision T = some R) :
    R.Contains (qH                  t) := by
  cases hS : RatInterval.sqrt? precision (RatInterval.point 2) with
  | none => simp [qa, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hlogT : RatInterval.log? precision T with
      | none =>
          simp [qa, hS, hlogT] at hEval
      | some logT =>
          cases hFM : qE precision
              (RatInterval.sub M T) with
          | none =>
              simp [qa, hS, hlogT,
                M, hFM] at hEval
          | some FM =>
              let XA := RatInterval.sub
                (RatInterval.point (1134371 / 500000)) T
              cases hFa : qE precision XA with
              | none =>
                  simp [qa, hS, hlogT,
                    XA, hFa] at hEval
              | some Fa =>
                  simp [qa, hS, hlogT,
                    M, hFM, XA, hFa] at hEval
                  subst R
                  have hTwo := RatInterval.point_contains (2 : Rat)
                  have hSContains := RatInterval.sqrt_contains
                    (RatInterval.point_contains (2 : Rat)) hS
                  have hM : M.Contains taoUpperEdge := by
                    simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                      RatInterval.mul_contains hTwo hSContains
                  have hMT := RatInterval.sub_contains hM hT
                  have hFMContains := qP
                    hMT hFM
                  have hARat := RatInterval.point_contains
                    (1134371 / 500000 : Rat)
                  have hAReal :
                      (RatInterval.point (1134371 / 500000)).Contains
                        qA                     := by
                    simpa only [qA, Rat.cast_div,
                      Rat.cast_ofNat] using! hARat
                  have hXA := RatInterval.sub_contains hAReal hT
                  have hFaContains := qP
                    hXA hFa
                  have hlogContains := RatInterval.log_contains hT hlogT
                  have hWeightRat := RatInterval.point_contains
                    (7233 / 10000 : Rat)
                  have hWeight :
                      (RatInterval.point (7233 / 10000)).Contains
                        qk          := by
                    simpa only [qk, Rat.cast_div,
                      Rat.cast_ofNat] using! hWeightRat
                  have hValue := RatInterval.add_contains
                    (RatInterval.neg_contains hlogContains)
                    (RatInterval.mul_contains hWeight
                      (RatInterval.sub_contains hFMContains hFaContains))
                  simpa only [qH] using! hValue

def qX
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.sqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let invT ← RatInterval.inv? T
  let absM ← RatInterval.abs? (RatInterval.sub M T)
  let logM ← RatInterval.log? precision absM
  let absA ← RatInterval.abs?
    (RatInterval.sub (RatInterval.point (1134371 / 500000)) T)
  let logA ← RatInterval.log? precision absA
  pure (RatInterval.add (RatInterval.neg invT)
    (RatInterval.mul (RatInterval.point (7233 / 10000))
      (RatInterval.sub logM logA)))

theorem zV
    {precision : Nat} {T R : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : qX precision T = some R) :
    R.Contains (qU                            t) := by
  cases hS : RatInterval.sqrt? precision (RatInterval.point 2) with
  | none => simp [qX, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hInvT : RatInterval.inv? T with
      | none =>
          simp [qX, hS, hInvT] at hEval
      | some invT =>
          cases hAbsM : RatInterval.abs? (RatInterval.sub M T) with
          | none =>
              simp [qX, hS, hInvT,
                M, hAbsM] at hEval
          | some absM =>
              cases hLogM : RatInterval.log? precision absM with
              | none =>
                  simp [qX, hS, hInvT,
                    M, hAbsM, hLogM] at hEval
              | some logM =>
                  let XA := RatInterval.sub
                    (RatInterval.point (1134371 / 500000)) T
                  cases hAbsA : RatInterval.abs? XA with
                  | none =>
                      simp [qX, hS, hInvT,
                        XA, hAbsA] at hEval
                  | some absA =>
                      cases hLogA : RatInterval.log? precision absA with
                      | none =>
                          simp [qX, hS,
                            hInvT, XA, hAbsA,
                            hLogA] at hEval
                      | some logA =>
                          simp [qX, hS,
                            hInvT, M, hAbsM, hLogM, XA, hAbsA,
                            hLogA] at hEval
                          subst R
                          have hTwo := RatInterval.point_contains (2 : Rat)
                          have hSContains := RatInterval.sqrt_contains
                            (RatInterval.point_contains (2 : Rat)) hS
                          have hM : M.Contains taoUpperEdge := by
                            simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                              RatInterval.mul_contains hTwo hSContains
                          have hMT := RatInterval.sub_contains hM hT
                          have hAbsMContains :=
                            RatInterval.abs_contains hMT hAbsM
                          have hLogMContains := RatInterval.log_contains
                            hAbsMContains hLogM
                          have hARat := RatInterval.point_contains
                            (1134371 / 500000 : Rat)
                          have hAReal :
                              (RatInterval.point (1134371 / 500000)).Contains
                                qA                     := by
                            simpa only [qA, Rat.cast_div,
                              Rat.cast_ofNat] using! hARat
                          have hXA := RatInterval.sub_contains hAReal hT
                          have hAbsAContains :=
                            RatInterval.abs_contains hXA hAbsA
                          have hLogAContains := RatInterval.log_contains
                            hAbsAContains hLogA
                          have hInvContains :=
                            RatInterval.inv_contains hT hInvT
                          have hWeightRat := RatInterval.point_contains
                            (7233 / 10000 : Rat)
                          have hWeight :
                              (RatInterval.point (7233 / 10000)).Contains
                                qk          := by
                            simpa only [qk, Rat.cast_div,
                              Rat.cast_ofNat] using! hWeightRat
                          have hValue := RatInterval.add_contains
                            (RatInterval.neg_contains hInvContains)
                            (RatInterval.mul_contains hWeight
                              (RatInterval.sub_contains hLogMContains
                                hLogAContains))
                          simpa only [qU,
                            neg_div, one_div, one_mul] using! hValue

theorem taoCaseTwoPotential_neg_of_interval_certificate
    {precision : Nat} {T : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hcert : ∃ R, qa precision T = some R ∧
      R.hi < 0) :
    qH                  t < 0 := by
  obtain ⟨R, hEval, hhi⟩ := hcert
  have hContains := zX hT hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

def qx
    (precision : Nat) (q : Rat) : Option RatInterval := do
  let P ← qa precision (RatInterval.point q)
  let D ← qX precision (RatInterval.point q)
  pure (RatInterval.add P
    (RatInterval.mul D
      (RatInterval.point ((1134371 / 500000) - q))))

theorem evalTaoCaseTwoLeftTangentInterval_contains
    {precision : Nat} {q : Rat} {R : RatInterval}
    (hEval : qx precision q = some R) :
    R.Contains
      (qH (q : ℝ) +
        qU (q : ℝ) *
          (qA                     - (q : ℝ))) := by
  cases hP : qa precision
      (RatInterval.point q) with
  | none => simp [qx, hP] at hEval
  | some P =>
      cases hD : qX precision
          (RatInterval.point q) with
      | none =>
          simp [qx, hP, hD] at hEval
      | some D =>
          simp [qx, hP, hD] at hEval
          subst R
          have hQ := RatInterval.point_contains q
          have hPContains := zX hQ hP
          have hDContains := zV hQ hD
          have hDeltaRat := RatInterval.point_contains
            ((1134371 / 500000 : Rat) - q)
          have hDelta :
              (RatInterval.point ((1134371 / 500000) - q)).Contains
                (qA                     - (q : ℝ)) := by
            simpa only [qA, Rat.cast_sub,
              Rat.cast_div, Rat.cast_ofNat] using! hDeltaRat
          exact RatInterval.add_contains hPContains
            (RatInterval.mul_contains hDContains hDelta)

def ql
    (precision : Nat) : Option RatInterval := do
  let S ← RatInterval.sqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let A0 := RatInterval.point (1134371 / 500000)
  let logA ← RatInterval.log? precision A0
  let FM ← qE precision (RatInterval.sub M A0)
  pure (RatInterval.add (RatInterval.neg logA)
    (RatInterval.mul (RatInterval.point (7233 / 10000)) FM))

theorem evalTaoCaseTwoPotentialAtLeftEndpoint_contains
    {precision : Nat} {R : RatInterval}
    (hEval : ql precision = some R) :
    R.Contains (qH                  qA                    ) := by
  cases hS : RatInterval.sqrt? precision (RatInterval.point 2) with
  | none => simp [ql, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      let A0 := RatInterval.point (1134371 / 500000)
      cases hlogA : RatInterval.log? precision A0 with
      | none =>
          simp [ql, hS, A0,
            hlogA] at hEval
      | some logA =>
          cases hFM : qE precision
              (RatInterval.sub M A0) with
          | none =>
              simp [ql, hS, M,
                A0, hlogA, hFM] at hEval
          | some FM =>
              simp [ql, hS, M,
                A0, hlogA, hFM] at hEval
              subst R
              have hSContains := RatInterval.sqrt_contains
                (RatInterval.point_contains (2 : Rat)) hS
              have hM : M.Contains taoUpperEdge := by
                simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                  RatInterval.mul_contains
                    (RatInterval.point_contains (2 : Rat)) hSContains
              have hARat := RatInterval.point_contains
                (1134371 / 500000 : Rat)
              have hA : A0.Contains qA                     := by
                simpa only [A0, qA, Rat.cast_div,
                  Rat.cast_ofNat] using! hARat
              have hlogContains := RatInterval.log_contains hA hlogA
              have hFMContains := qP
                (RatInterval.sub_contains hM hA) hFM
              have hWeightRat := RatInterval.point_contains
                (7233 / 10000 : Rat)
              have hWeight :
                  (RatInterval.point (7233 / 10000)).Contains
                    qk          := by
                simpa only [qk, Rat.cast_div,
                  Rat.cast_ofNat] using! hWeightRat
              have hValue := RatInterval.add_contains
                (RatInterval.neg_contains hlogContains)
                (RatInterval.mul_contains hWeight hFMContains)
              have hzero :
                  qQ
                    (qA                     - qA                    ) = 0 := by
                rw [sub_self, zi]
              simpa only [qH, hzero, sub_zero] using! hValue

def qp
    (precision : Nat) : Option RatInterval := do
  let S ← RatInterval.sqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let logM ← RatInterval.log? precision M
  let Fa ← qE precision
    (RatInterval.sub (RatInterval.point (1134371 / 500000)) M)
  pure (RatInterval.sub (RatInterval.neg logM)
    (RatInterval.mul (RatInterval.point (7233 / 10000)) Fa))

theorem evalTaoCaseTwoPotentialAtUpperEdge_contains
    {precision : Nat} {R : RatInterval}
    (hEval : qp precision = some R) :
    R.Contains (qH                  taoUpperEdge) := by
  cases hS : RatInterval.sqrt? precision (RatInterval.point 2) with
  | none => simp [qp, hS] at hEval
  | some S =>
      let M := RatInterval.mul (RatInterval.point 2) S
      cases hlogM : RatInterval.log? precision M with
      | none =>
          simp [qp, hS, M,
            hlogM] at hEval
      | some logM =>
          let XA := RatInterval.sub
            (RatInterval.point (1134371 / 500000)) M
          cases hFa : qE precision XA with
          | none =>
              simp [qp, hS, M,
                hlogM, XA, hFa] at hEval
          | some Fa =>
              simp [qp, hS, M,
                hlogM, XA, hFa] at hEval
              subst R
              have hSContains := RatInterval.sqrt_contains
                (RatInterval.point_contains (2 : Rat)) hS
              have hM : M.Contains taoUpperEdge := by
                simpa only [M, taoUpperEdge, Rat.cast_ofNat] using!
                  RatInterval.mul_contains
                    (RatInterval.point_contains (2 : Rat)) hSContains
              have hlogContains := RatInterval.log_contains hM hlogM
              have hARat := RatInterval.point_contains
                (1134371 / 500000 : Rat)
              have hA :
                  (RatInterval.point (1134371 / 500000)).Contains
                    qA                     := by
                simpa only [qA, Rat.cast_div,
                  Rat.cast_ofNat] using! hARat
              have hFaContains := qP
                (RatInterval.sub_contains hA hM) hFa
              have hWeightRat := RatInterval.point_contains
                (7233 / 10000 : Rat)
              have hWeight :
                  (RatInterval.point (7233 / 10000)).Contains
                    qk          := by
                simpa only [qk, Rat.cast_div,
                  Rat.cast_ofNat] using! hWeightRat
              have hValue := RatInterval.sub_contains
                (RatInterval.neg_contains hlogContains)
                (RatInterval.mul_contains hWeight hFaContains)
              have hzero : qQ              (taoUpperEdge - taoUpperEdge) = 0 := by
                rw [sub_self, zi]
              convert! hValue using 1
              unfold qH
              rw [hzero]
              ring

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def qg : Rat := 618079 / 250000

theorem taoCaseTwoTangentPoint_eq :
    (qg                        : ℝ) = (2472316 / 1000000 : ℝ) := by
  norm_num [qg]

theorem taoCaseTwo_floor_certificate :
    ∃ R, qa 50
        (RatInterval.point (7987 / 10000)) = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseTwo_leftEndpoint_certificate :
    ∃ R, ql 50 = some R ∧
      R.hi < 0 := by
  decide +kernel

theorem taoCaseTwo_upperEdge_certificate :
    ∃ R, qp 50 = some R ∧
      R.hi < 0 := by
  decide +kernel

theorem taoCaseTwo_tangent_derivative_certificate :
    ∃ R, qX 50
        (RatInterval.point qg) = some R ∧
      R.hi < 0 := by
  decide +kernel

theorem taoCaseTwo_left_tangent_certificate :
    ∃ R, qx 50
        qg                        = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseTwoPotential_floor_neg :
    qH                  qq              < 0 := by
  have hPoint := RatInterval.point_contains (7987 / 10000 : Rat)
  have hContains :
      (RatInterval.point (7987 / 10000)).Contains qq              := by
    simpa only [qq, Rat.cast_div, Rat.cast_ofNat] using! hPoint
  exact taoCaseTwoPotential_neg_of_interval_certificate
    hContains taoCaseTwo_floor_certificate

theorem taoCaseTwoPotential_leftEndpoint_neg :
    qH                  qA                     < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseTwo_leftEndpoint_certificate
  have hContains := evalTaoCaseTwoPotentialAtLeftEndpoint_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem taoCaseTwoPotential_upperEdge_neg :
    qH                  taoUpperEdge < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseTwo_upperEdge_certificate
  have hContains := evalTaoCaseTwoPotentialAtUpperEdge_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem taoCaseTwoPotentialDerivative_tangentPoint_neg :
    qU                            (qg                        : ℝ) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseTwo_tangent_derivative_certificate
  have hContains := zV
    (RatInterval.point_contains qg) hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem taoCaseTwoPotential_leftTangent_neg :
    qH (qg : ℝ) +
        qU (qg : ℝ) *
          (qA                     - (qg                        : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseTwo_left_tangent_certificate
  have hContains := evalTaoCaseTwoLeftTangentInterval_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem qm :
    (qg : ℝ) ∈
      Ioo qA                     taoUpperEdge := by
  constructor
  · norm_num [qg, qA]
  · rw [taoCaseTwoTangentPoint_eq]
    unfold taoUpperEdge
    nlinarith [qT]

theorem taoCaseTwoPotential_neg_on_middle :
    ∀ t ∈ Icc qA taoUpperEdge,
      qH                  t < 0 := by
  intro t ht
  let q : ℝ := qg
  have hq : q ∈ Icc qA taoUpperEdge :=
    ⟨qm.1.le,
      qm.2.le⟩
  have hqPos : 0 < q := by
    exact (show 0 < qA                     by
      norm_num [qA]).trans
        qm.1
  have hMne : taoUpperEdge - q ≠ 0 :=
    (sub_pos.mpr qm.2).ne'
  have hane : qA - q ≠ 0 :=
    (sub_neg.mpr qm.1).ne
  have hderiv : HasDerivAt qH
      (qU q) q :=
    zF hqPos.ne' hMne hane
  have htangent := ConcaveOn.le_tangent_of_hasDerivAt
    taoCaseTwoPotential_concaveOn_middle hq ht hderiv
  have hDneg : qU                            q < 0 := by
    simpa only [q] using! taoCaseTwoPotentialDerivative_tangentPoint_neg
  have hleftTangent :
      qH q + qU q *
          (qA                     - q) < 0 := by
    simpa only [q] using! taoCaseTwoPotential_leftTangent_neg
  by_cases htq : t ≤ q
  · have hdelta : qA                     - q ≤ t - q := by
      linarith [ht.1]
    have hmul := mul_le_mul_of_nonpos_left hdelta hDneg.le
    exact htangent.trans_lt (by linarith)
  · have hqt : q < t := lt_of_not_ge htq
    have hmul : qU q * (t - q) < 0 :=
      mul_neg_of_neg_of_pos hDneg (sub_pos.mpr hqt)
    have hqNeg : qH                  q < 0 := by
      have hleftDelta : qA - q < 0 :=
        sub_neg.mpr qm.1
      have hleftProduct :
          0 < qU q *
            (qA - q) :=
        mul_pos_of_neg_of_neg hDneg hleftDelta
      linarith
    exact htangent.trans_lt (by linarith)

theorem taoCaseTwoPotential_neg_on_compact :
    ∀ t ∈ Icc qq (taoUpperEdge + 1),
      qH                  t < 0 := by
  intro t ht
  by_cases hta : t ≤ qA
  · have hle := taoCaseTwoPotential_convexOn_left.le_max_of_mem_Icc
      ⟨le_rfl, zf.le⟩
      ⟨zf.le, le_rfl⟩
      ⟨ht.1, hta⟩
    exact hle.trans_lt (max_lt taoCaseTwoPotential_floor_neg
      taoCaseTwoPotential_leftEndpoint_neg)
  · have hat : qA < t := lt_of_not_ge hta
    by_cases htM : t ≤ taoUpperEdge
    · exact taoCaseTwoPotential_neg_on_middle t ⟨hat.le, htM⟩
    · have hMt : taoUpperEdge < t := lt_of_not_ge htM
      have hle := taoCaseTwoPotential_convexOn_right.le_max_of_mem_Icc
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
        ⟨hMt.le, ht.2⟩
      have hrightNeg : qH (taoUpperEdge + 1) < 0 :=
        zM le_rfl
      exact hle.trans_lt (max_lt taoCaseTwoPotential_upperEdge_neg hrightNeg)

theorem taoCaseTwoPotential_neg_of_floor_le :
    ∀ t, qq ≤ t → qH t < 0 :=
  tao_case_two_of_compact_certificate taoCaseTwoPotential_neg_on_compact

end

end WangTrial

end

section
open scoped BigOperators

open MeasureTheory Set Polynomial

namespace WangTrial

noncomputable section

end

end WangTrial

end

section
open scoped ENNReal Real BoundedContinuousFunction

open MeasureTheory Set Filter

namespace WangTrial

noncomputable section

section FiniteRank

variable {X E ι κ : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

end FiniteRank

section CompactFiniteRank

variable {Y F : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end CompactFiniteRank

end

end WangTrial

end

section
open scoped ENNReal

open MeasureTheory Set

namespace WangTrial

noncomputable section

def qY : Measure ℝ :=
  Measure.dirac 0 +
    qi qk qA taoUpperEdge

instance instIsFiniteMeasureTaoCaseTwoTrialMeasure :
    IsFiniteMeasure qY                     := by
  unfold qY
  infer_instance

theorem taoCaseTwoTrialMeasure_singleton {s : ℝ} (hs : s ≠ 0) :
    qY                     {s} = 0 := by
  simp [qY, hs, qi]

theorem ae_taoCaseTwoTrialMeasure_mem :
    ∀ᵐ s ∂qY,
      s = 0 ∨ s ∈ Icc qA                     taoUpperEdge := by
  rw [qY, ae_add_measure_iff]
  constructor
  · simp
  · exact (zZ qk
      qA taoUpperEdge).mono
        (fun s hs ↦ Or.inr hs)

theorem taoCaseTwoA_nonnegative : 0 ≤ qk          := by
  norm_num [qk]

theorem integrable_log_t_sub_taoCaseTwoTrialMeasure (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      qY                     := by
  unfold qY
  apply Integrable.add_measure
  · apply integrable_dirac
    finiteness
  · exact qj
      qy

theorem integrable_log_sub_taoCaseTwoTrialMeasure (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      qY                     := by
  refine (integrable_log_t_sub_taoCaseTwoTrialMeasure r).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]

theorem taoCaseTwoTrialMeasure_potential {t : ℝ} (ht : 0 < t) :
    qL qY t =
      qH                  t := by
  have hdirac : Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hinterval := qj
    (A := qk) (t := t) qy
  rw [qY,
    zN hdirac hinterval,
    zj,
    zS taoCaseTwoA_nonnegative
      qy]
  rw [sub_zero, abs_of_pos ht]
  rw [zC]
  rfl

end

end WangTrial

end

section
open MeasureTheory Set

namespace WangTrial

noncomputable section

theorem ze
    {t0 : ℝ} (ht0 : zW ≤ t0) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      qL                       qY                     t < 0 := by
  intro t ht
  have hfloor := tao_case_two_center_interval_mem_floor ht0 ht
  have htPos : 0 < t := by
    unfold qq at hfloor
    norm_num at hfloor ⊢
    linarith
  rw [taoCaseTwoTrialMeasure_potential htPos]
  exact taoCaseTwoPotential_neg_of_floor_le t hfloor

theorem ae_taoCaseTwoTrialMeasure_source_support
    {t0 : ℝ} (ht0Upper : t0 ≤ taoUpperEdge) :
    ∀ᵐ s ∂qY,
      s = 0 ∨ s ∈ Ioc (t0 - 1) taoUpperEdge := by
  filter_upwards [ae_taoCaseTwoTrialMeasure_mem] with s hs
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, hs.2⟩
    have hgap : taoUpperEdge < qA                     + 1 := by
      linarith [zA]
    linarith [hs.1, ht0Upper, hgap]

end

end WangTrial

end

open MeasureTheory Set WangTrial

theorem far : OMA.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1.H3 := by
  intro a ha ha₁
  let ν := qY
  have hc : zW                    ≤ a + 1 := by
    unfold zW
    linarith
  have hM : a + 1 ≤ taoUpperEdge := by
    unfold taoUpperEdge
    have := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  refine ⟨ν, inferInstanceAs (IsFiniteMeasure qY), ?_, ?_, ?_⟩
  · intro he
    have hpos := ze hc (a + 1)
      (show a + 1 ∈ Icc (a + 1 - 1) (a + 1 + 1) by constructor <;> linarith)
    change qY = 0 at he
    simp [qL, he] at hpos
  · apply MeasureTheory.ae_iff.mp
    filter_upwards [ae_taoCaseTwoTrialMeasure_source_support hM] with s hs
    change s ∈ ({0} ∪ Icc a (2 * Real.sqrt 2) : Set ℝ)
    rcases hs with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith [hs.1], hs.2⟩
  · intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    refine ⟨taoCaseTwoTrialMeasure_singleton ht0, integrable_log_sub_taoCaseTwoTrialMeasure t, ?_⟩
    have hneg := ze hc t
      (show t ∈ Icc (a + 1 - 1) (a + 1 + 1) by constructor <;> linarith [ht.1, ht.2])
    change -(∫ s, Real.log |t - s| ∂ν) < 0 at hneg
    simp_rw [abs_sub_comm t] at hneg
    linarith

end MiddleTrialProof

open TailTransportProof MiddleTrialProof

-- Credit: @MrSeizy
theorem OMA.solution : OMA.R_Erdos1038_erdos_1038_parts_ii_R1.H2 := by
  exact OMA.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1.main transport middle far
