/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jwr404 (upstream commit 34256ba956d54a9b8a75251323b403d8d745fa82).
Proof from @shubhamphal (PR #184760, commit ad3b7813ff79f0d2320461c60cce1e48b9df87af).
Source: https://github.com/shubhamphal/open-math-agents/blob/ad3b7813ff79f0d2320461c60cce1e48b9df87af/proofs/mo-370517.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_370517
open Complex renaming normSq → 𝒞,star_def → 𝒦,mul_re → 𝒯,normSq_eq_norm_sq → 𝒱,conj_ofReal → 𝒴,conj_re → 𝒷,conj_im → 𝒸,mul_im → 𝒻,normSq_nonneg → 𝒿,ofReal_mul → 𝓁,normSq_ofReal → 𝓃,ofReal_re → 𝓅,normSq_apply → 𝓇,mul_conj → 𝓍,ofReal_im → 𝓐,div_ofReal_re → 𝓒,sub_re → 𝓗,add_re → 𝓘,ofReal_one → 𝓙,normSq_pos → 𝓚,ext → 𝓛,normSq_mk → 𝓜,sub_im → 𝓦,ofReal_pow → 𝓩,im → 𝓬,add_im → 𝓭,abs_re_le_norm → 𝓲,normSq_conj → 𝓷,re → 𝓸,norm_def → 𝓾,zero_re → 𝔀,zero_im → 𝔁,one_re → 𝔄,one_im → 𝔅,ofReal_zero → 𝔤,ofReal_sub → 𝔥,ofReal_ofNat → 𝔦,ofReal_div → 𝔧,ofReal_add → 𝔨,div_ofReal_im → 𝔩
open ENNReal renaming ofReal → 𝓉,toReal_pos → 𝔙,ofReal_toReal → 𝔚,ofReal_pos → 𝔛,ofReal_natCast → 𝔜,ofReal_mul → 𝔞,ofReal_le_ofReal → 𝔟,le_of_forall_pos_le_add → 𝔡,coe_pos → 𝔢,coe_ne_top → 𝔣
open Filter renaming inter_mem → 𝓣,Tendsto → 𝓯,atTop → 𝔏,mem_of_superset → 𝔸,eventually_of_mem → 𝔹
open Filter.Eventually renaming of_forall → 𝓈
open Finset renaming sum_congr → 𝒜,sum_comm → 𝒩,mul_sum → 𝒪,sum_add_distrib → 𝒬,sum_eq_zero → 𝒰,sum_mul → 𝒳,univ → 𝒵,mem_univ → 𝒹,sum_nonneg → 𝓀,sum_sub_distrib → 𝓋,subset_univ → 𝓏,sum_le_sum → 𝓠,sum_insert → 𝓢,smul_sum → 𝓥,sum_eq_single → 𝓨,mem_Icc → 𝓮,ne_of_mem_erase → 𝓳,mul_prod_erase → 𝓴,add_sum_erase → 𝓶,induction_on → 𝓺,sum_subset → 𝓼,mem_filter → 𝓽,sum_sdiff → 𝓿,sum_smul → 𝔂,sum_pair → 𝔃,sum_map → 𝔈,mem_coe → 𝔉,Icc → 𝔑,sum_le_sum_of_subset_of_nonneg → 𝔪,sum_const_zero → 𝔫,sum_const → 𝔬,sum_attach → 𝔭,single_le_sum → 𝔮,prod_subset → 𝔯,prod_pow_eq_pow_sum → 𝔰,prod_mul_distrib → 𝔱,prod_congr → 𝔲,mem_singleton → 𝔳,mem_sdiff → 𝔴,mem_map → 𝔵,mem_insert → 𝔶,countable_toSet → 𝔷
open Function renaming Injective → 𝓖,comp_def → 𝓹
open MvPolynomial renaming X → 𝒥,C → 𝒶,coeff → 𝒾,eval_X → 𝓆,isHomogeneous_X → 𝓊,eval_C → 𝓌,isHomogeneous_C → 𝓓,eval → 𝓔,mem_support_iff → 𝓪,eval_eq → 𝓰,rename → 𝔔,induction_on → 𝔖,eval_rename → 𝔗
open Nat renaming strong_induction_on → 𝓑,cast_nonneg → 𝓧,floor → 𝓵,lt_succ_self → 𝔎,cast_pos → 𝔒,cast_le → 𝔓
open Real renaming sqrt → 𝒢,sq_sqrt → 𝒲,norm_eq_abs → 𝓂,sqrt_pos → 𝓎,mul_self_sqrt → 𝓫,norm_of_nonneg → 𝓻,sqrt_nonneg → 𝔇,volume_Icc → 𝔍,sqrt_sq → 𝔐,sqrt_one → 𝔾,sqrt_mul → 𝕀,sqrt_le_sqrt → 𝕁,sqrt_div → 𝕂
open Set renaming mem_compl_singleton_iff → 𝓱


/-!
# Disproof of Universal Homogeneous Cubic Polynomials on the Euclidean Sphere (MO #370517)

Let `B_{d, n}` denote the set of real homogeneous polynomials `f ∈ ℝ[x₁, ..., xₙ]_d` of degree
`d` satisfying `|f(x)| ≤ 1` for all `x ∈ ℝⁿ` with `‖x‖ = 1`. MathOverflow question #370517 asks
whether for `d = 3` and every `n : ℕ`, there exist `N : ℕ` and a universal polynomial
`F ∈ B_{3, N}` such that every `f ∈ B_{3, n}` admits a linear isometry `U : ℝⁿ →ₗᵢ[ℝ] ℝᴺ` with
`f = F ∘ U`.

We resolve MathOverflow #370517 in the negative, and in fact establish a dimensional dichotomy:
1. (`Mathoverflow370517.not_exists_universal_cubic`, `Mathoverflow370517.mathoverflow_370517`):
   For every `n ≥ 6`, no such `N` and `F ∈ B_{3, N}` exist.
   On `ℂ³ ≅ ℝ⁶`, the normalized complex Hesse pencil
   `f_t(z) = (3√3 / √(t² + 3t + 9)) Re(z₁³ + z₂³ + z₃³ - t z₁ z₂ z₃)` (`t ≥ 30`) lies in
   `B_{3, 6}` and attains `+1` on an explicit 18-point orbit whose real quadratic vanishing ideal
   consists exclusively of `ω`-invariant forms (`ω = (-1 + i√3)/2`). Averaging over `⟨ω⟩` makes
   every normal Stiefel variation apolar-orthogonal to `f_t`, so every isometric lift of `f_t` is
   a critical point of the smooth Gram-Schmidt composition `ι ∘ Φ_F ∘ GS`, contradicting the
   `C^∞` Morse-Sard theorem because `ι(f_t) = 648(18 + t²)/(t² + 3t + 9)` covers the
   nondegenerate interval `[22032/37, 36936/61]` on `[30, 39]`.
2. (`Mathoverflow370517.exists_universal_cubic_le_two`): Conversely, for every `n ≤ 2`, a
   universal cubic polynomial `F ∈ B_{3, N}` does exist; in particular, for `n = 2`, Cartan's
   isoparametric cubic `F(X, z₅, z₆) = √6 tr(X³)` on `Sym₃⁰(ℝ) ⊕ ℝ²` (`N = 7`) is universal
   for `B_{3, 2}`.
-/

namespace Mathoverflow370517

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- The set `B_{d,n}` of real homogeneous polynomials of degree `d` in `n` variables
bounded in absolute value by `1` on the Euclidean unit sphere. -/
def IsBoundedHomog (d n : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.IsHomogeneous d ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → |𝓔                 (fun i => x i) f| ≤ 1

/-! ### Section 1. Smooth Morse-Sard theorem for real-valued functions on `ℝ^D` -/

private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

private noncomputable def eVec {k : ℕ} (i : Fin k) : Euc k :=
  EuclideanSpace.single i (1 : ℝ)

private lemma eVec_apply {k : ℕ} (i j : Fin k) :
    eVec i j = if j = i then (1 : ℝ) else 0 := by
  simp [eVec, eq_comm]

private lemma inner_eVec {k : ℕ} (i j : Fin k) :
    @inner ℝ (Euc k) _ (eVec i) (eVec j) = if i = j then (1 : ℝ) else 0 := by
  simp [eVec, EuclideanSpace.inner_single_right, eq_comm]

private lemma euc_sum_apply {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Euc k) (j : Fin k) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using 𝓺                   with
  | empty => simp
  | @insert a s ha ih => rw [𝓢                 ha, PiLp.add_apply, ih, 𝓢                 ha]

private lemma sum_smul_eVec {k : ℕ} (x : Euc k) :
    ∑ i : Fin k, x i • eVec i = x := by
  ext j
  simp [eVec_apply]

private lemma norm_sub_le_of_mem_segment {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x z w : E} (hw : w ∈ segment ℝ x z) :
    ‖w - x‖ ≤ ‖z - x‖ := by
  rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : a • x + b • z - x = b • (z - x) := by
    calc
      a • x + b • z - x = a • x + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = b • (z - x) := by rw [add_smul, smul_sub]; abel
  rw [h1, norm_smul, 𝓻                   hb]
  have hb1 : b ≤ 1 := by linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hb1

private lemma eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith

private lemma taylor_vanishing_iteratedFDeriv {D : ℕ} {g : Euc D → ℝ} {x₀ : Euc D}
    {R C : ℝ} (hC : 0 ≤ C) (hg : ContDiffOn ℝ ∞ g (Metric.ball x₀ R))
    (hbound : ∀ z ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ (D + 1) g z‖ ≤ C)
    {x : Euc D} (hx : x ∈ Metric.ball x₀ R)
    (hvan : ∀ j : ℕ, 1 ≤ j → j ≤ D → iteratedFDeriv ℝ j g x = 0) :
    ∀ m : ℕ, m ≤ D → ∀ z ∈ Metric.ball x₀ R,
      ‖iteratedFDeriv ℝ (D + 1 - m) g z‖ ≤ C * ‖z - x‖ ^ m := by
  have hconv : Convex ℝ (Metric.ball x₀ R) := convex_ball x₀ R
  have hopen : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  intro m
  induction m with
  | zero =>
    intro _ z hz
    simpa using hbound z hz
  | succ m ih =>
    intro hm z hz
    have hmD : m ≤ D := Nat.le_of_succ_le hm
    set q : ℕ := D - m with hq_def
    have hq1 : 1 ≤ q := by omega
    have hqD : q ≤ D := by omega
    have hsub1 : D + 1 - (m + 1) = q := by omega
    have hsub0 : q + 1 = D + 1 - m := by omega
    rw [hsub1]
    have hdiff : ∀ w ∈ Metric.ball x₀ R,
        DifferentiableAt ℝ (iteratedFDeriv ℝ q g) w := by
      intro w hw
      have hcd : ContDiffAt ℝ ∞ g w := hg.contDiffAt (hopen.mem_nhds hw)
      have hle : ((q + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
        exact WithTop.coe_le_coe.mpr le_top
      exact (hcd.of_le hle).differentiableAt_iteratedFDeriv
        (by exact_mod_cast 𝔎                q)
    have hseg : segment ℝ x z ⊆ Metric.ball x₀ R := hconv.segment_subset hx hz
    have hfbound : ∀ w ∈ segment ℝ x z,
        ‖fderiv ℝ (iteratedFDeriv ℝ q g) w‖ ≤ C * ‖z - x‖ ^ m := by
      intro w hw
      have hwB : w ∈ Metric.ball x₀ R := hseg hw
      rw [norm_fderiv_iteratedFDeriv, hsub0]
      refine (ih hmD w hwB).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hw) m) hC
    have hstep := (convex_segment x z).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hdiff w (hseg hw)).hasFDerivAt.hasFDerivWithinAt)
      hfbound (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    rw [hvan q hq1 hqD, sub_zero] at hstep
    calc
      ‖iteratedFDeriv ℝ q g z‖ ≤ C * ‖z - x‖ ^ m * ‖z - x‖ := hstep
      _ = C * ‖z - x‖ ^ (m + 1) := by ring

private lemma taylor_vanishing_bound {D : ℕ} {g : Euc D → ℝ} {x₀ : Euc D}
    {R C : ℝ} (hC : 0 ≤ C) (hg : ContDiffOn ℝ ∞ g (Metric.ball x₀ R))
    (hbound : ∀ z ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ (D + 1) g z‖ ≤ C)
    {x y : Euc D} (hx : x ∈ Metric.ball x₀ R) (hy : y ∈ Metric.ball x₀ R)
    (hvan : ∀ j : ℕ, 1 ≤ j → j ≤ D → iteratedFDeriv ℝ j g x = 0) :
    |g y - g x| ≤ C * ‖y - x‖ ^ (D + 1) := by
  have h1 := taylor_vanishing_iteratedFDeriv hC hg hbound hx hvan D le_rfl
  have hsub : D + 1 - D = 1 := by omega
  rw [hsub] at h1
  have hconv : Convex ℝ (Metric.ball x₀ R) := convex_ball x₀ R
  have hopen : IsOpen (Metric.ball x₀ R) := Metric.isOpen_ball
  have hseg : segment ℝ x y ⊆ Metric.ball x₀ R := hconv.segment_subset hx hy
  have hfbound : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ g w‖ ≤ C * ‖y - x‖ ^ D := by
    intro w hw
    have hwB : w ∈ Metric.ball x₀ R := hseg hw
    rw [← norm_iteratedFDeriv_one]
    refine (h1 w hwB).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hw) D) hC
  have hstep := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => ((hg.contDiffAt (hopen.mem_nhds (hseg hw))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt)
    hfbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [𝓂               ] at hstep
  calc
    |g y - g x| ≤ C * ‖y - x‖ ^ D * ‖y - x‖ := hstep
    _ = C * ‖y - x‖ ^ (D + 1) := by ring

private def boxAt {D : ℕ} (x₀ : Euc D) (r : ℝ) : Set (Euc D) :=
  {x : Euc D | ∀ i : Fin D, |x i - x₀ i| ≤ r}

private lemma isCompact_boxAt {D : ℕ} (x₀ : Euc D) (r : ℝ) :
    IsCompact (boxAt x₀ r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hq : boxAt x₀ r = ⋂ i : Fin D, {x : Euc D | |x i - x₀ i| ≤ r} := by
      ext x
      simp [boxAt]
    rw [hq]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    exact ((EuclideanSpace.proj i).continuous.sub continuous_const).abs
  · rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨𝒢         (D : ℝ) * max r 0, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hrm : 0 ≤ max r 0 := le_max_right r 0
    have hsq : ‖x - x₀‖ ^ 2 ≤ (𝒢         (D : ℝ) * max r 0) ^ 2 := by
      rw [EuclideanSpace.norm_eq, 𝒲            (𝓀                 fun _ _ => sq_nonneg _)]
      calc
        ∑ i : Fin D, ‖(x - x₀) i‖ ^ 2
            ≤ ∑ _i : Fin D, (max r 0) ^ 2 := by
              refine 𝓠                 fun i _ => ?_
              rw [PiLp.sub_apply, 𝓂               ]
              exact sq_le_sq.mpr (by
                rw [abs_abs, abs_of_nonneg hrm]
                exact (hx i).trans (le_max_left r 0))
        _ = (D : ℝ) * (max r 0) ^ 2 := by simp
        _ = (𝒢         (D : ℝ) * max r 0) ^ 2 := by
              rw [mul_pow, 𝒲            (𝓧               D)]
    exact le_of_sq_le_sq hsq (mul_nonneg (𝔇                _) hrm)

private lemma boxAt_subset_ball {D : ℕ} (x₀ : Euc D) {r R : ℝ} (hr : 0 < r)
    (hrR : 𝒢         (D : ℝ) * r < R) :
    boxAt x₀ r ⊆ Metric.ball x₀ R := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖x - x₀‖ ^ 2 ≤ (𝒢         (D : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.norm_eq, 𝒲            (𝓀                 fun _ _ => sq_nonneg _)]
    calc
      ∑ i : Fin D, ‖(x - x₀) i‖ ^ 2
          ≤ ∑ _i : Fin D, r ^ 2 := by
            refine 𝓠                 fun i _ => ?_
            rw [PiLp.sub_apply, 𝓂               ]
            exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hr]; exact hx i)
      _ = (D : ℝ) * r ^ 2 := by simp
      _ = (𝒢         (D : ℝ) * r) ^ 2 := by
            rw [mul_pow, 𝒲            (𝓧               D)]
  exact lt_of_le_of_lt
    (le_of_sq_le_sq hsq (mul_nonneg (𝔇                _) hr.le)) hrR

private lemma boxAt_mem_nhds {D : ℕ} (x₀ : Euc D) {r : ℝ} (hr : 0 < r) :
    boxAt x₀ r ∈ nhds x₀ := by
  refine Metric.ball_mem_nhds x₀ hr |> 𝔸                      <| fun x hx i => ?_
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hi : |x i - x₀ i| ≤ ‖x - x₀‖ := by
    simpa [𝓂               ] using PiLp.norm_apply_le (x - x₀) i
  exact hi.trans hx.le

private def critOrder {D : ℕ} (g : Euc D → ℝ) (Ω : Set (Euc D)) (k : ℕ) : Set (Euc D) :=
  {x : Euc D | x ∈ Ω ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j g x = 0}

private lemma volume_image_critOrder_top_local {D : ℕ} {g : Euc D → ℝ}
    {Ω : Set (Euc D)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (x₀ : Euc D)
    (hx₀ : x₀ ∈ Ω) :
    ∃ U ∈ nhds x₀, volume (g '' (critOrder g Ω D ∩ U)) = 0 := by
  obtain ⟨R, hR, hBR⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hsqrt_pos : 0 < 𝒢         (D : ℝ) + 1 := by positivity
  set r : ℝ := R / (2 * (𝒢         (D : ℝ) + 1))
  have hr : 0 < r := div_pos hR (by positivity)
  have hrR : 𝒢         (D : ℝ) * r < R / 2 := by
    have h1 : 𝒢         (D : ℝ) < 𝒢         (D : ℝ) + 1 := lt_add_one _
    calc
      𝒢         (D : ℝ) * r
          < (𝒢         (D : ℝ) + 1) * (R / (2 * (𝒢         (D : ℝ) + 1))) :=
            mul_lt_mul_of_pos_right h1 hr
      _ = R / 2 := by field_simp
  have hKball : boxAt x₀ r ⊆ Metric.ball x₀ (R / 2) :=
    boxAt_subset_ball x₀ hr hrR
  have hball_sub : Metric.closedBall x₀ (R / 2) ⊆ Ω := fun z hz =>
    hBR (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))
  have hcont_norm : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (D + 1) g z‖)
      (Metric.closedBall x₀ (R / 2)) := by
    refine Continuous.comp_continuousOn continuous_norm ?_
    intro z hz
    have hcd : ContDiffAt ℝ ∞ g z := hg.contDiffAt (hΩ.mem_nhds (hball_sub hz))
    have hle : ((D + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    exact (hcd.continuousAt_iteratedFDeriv hle).continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall x₀ (R / 2)).exists_bound_of_continuousOn
    hcont_norm
  set C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  have hbound : ∀ z ∈ Metric.ball x₀ (R / 2),
      ‖iteratedFDeriv ℝ (D + 1) g z‖ ≤ C := fun z hz => by
    have h := hC₀ z (Metric.ball_subset_closedBall hz)
    rw [𝓻                   (norm_nonneg _)] at h
    exact h.trans (le_max_left C₀ 0)
  have hgB : ContDiffOn ℝ ∞ g (Metric.ball x₀ (R / 2)) :=
    hg.mono (fun z hz => hball_sub (Metric.ball_subset_closedBall hz))
  refine ⟨boxAt x₀ r, boxAt_mem_nhds x₀ hr, ?_⟩
  set L : ℝ := 2 * r * 𝒢         (D : ℝ)
  have hL : 0 ≤ L := by positivity
  set K : ℝ := 2 * C * L ^ (D + 1)
  have hK_nonneg : 0 ≤ K := by positivity
  have hle_m : ∀ m : ℕ, 1 ≤ m →
      volume (g '' (critOrder g Ω D ∩ boxAt x₀ r)) ≤ 𝓉              (K / (m : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := 𝔒.mpr            (by omega)
    let subcube : (Fin D → Fin m) → Set (Euc D) := fun α =>
      {y : Euc D | ∀ i : Fin D,
        x₀ i - r + (2 * r / (m : ℝ)) * (α i : ℝ) ≤ y i ∧
        y i ≤ x₀ i - r + (2 * r / (m : ℝ)) * ((α i : ℝ) + 1)}
    have hcover : critOrder g Ω D ∩ boxAt x₀ r ⊆
        ⋃ α : Fin D → Fin m, critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α) := by
      intro y ⟨hyC, hyB⟩
      rw [mem_iUnion]
      have hex : ∀ i : Fin D, ∃ k : Fin m,
          x₀ i - r + (2 * r / (m : ℝ)) * (k : ℝ) ≤ y i ∧
          y i ≤ x₀ i - r + (2 * r / (m : ℝ)) * ((k : ℝ) + 1) := by
        intro i
        have hyi := abs_le.mp (hyB i)
        set t : ℝ := (y i - (x₀ i - r)) / (2 * r / (m : ℝ))
        have hstep_pos : 0 < 2 * r / (m : ℝ) := div_pos (by linarith) hm_pos
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hstep_pos.le
        have htm : t ≤ (m : ℝ) := by
          rw [div_le_iff₀ hstep_pos]
          have h1 : (m : ℝ) * (2 * r / (m : ℝ)) = 2 * r := by field_simp
          linarith
        set k0 : ℕ := min (𝓵         t) (m - 1)
        have hk0_lt : k0 < m := by omega
        refine ⟨⟨k0, hk0_lt⟩, ?_, ?_⟩
        · have hk0_le : (k0 : ℝ) ≤ t := by
            have hle : k0 ≤ 𝓵         t := Nat.min_le_left _ _
            exact (𝔓.mpr           hle).trans (Nat.floor_le ht0)
          have hmul := mul_le_mul_of_nonneg_left hk0_le hstep_pos.le
          have hcancel : (2 * r / (m : ℝ)) * t = y i - (x₀ i - r) :=
            mul_div_cancel₀ _ hstep_pos.ne'
          linarith
        · have ht_le : t ≤ (k0 : ℝ) + 1 := by
            rcases le_or_gt (𝓵         t) (m - 1) with hfl | hfl
            · have heq : k0 = 𝓵         t := Nat.min_eq_left hfl
              rw [heq]
              exact (Nat.lt_floor_add_one t).le
            · have heq : k0 = m - 1 := Nat.min_eq_right hfl.le
              have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hm
              rw [heq, hm1]
              exact htm
          have hmul := mul_le_mul_of_nonneg_left ht_le hstep_pos.le
          have hcancel : (2 * r / (m : ℝ)) * t = y i - (x₀ i - r) :=
            mul_div_cancel₀ _ hstep_pos.ne'
          linarith
      choose α hα using hex
      exact ⟨α, hyC, hyB, hα⟩
    set δ : ℝ := C * (L / (m : ℝ)) ^ (D + 1)
    have hcell : ∀ α : Fin D → Fin m,
        volume (g '' (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α))) ≤
          𝓉              (2 * δ) := by
      intro α
      by_cases hne : (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α)).Nonempty
      · rcases hne with ⟨x, hxC, hxB, hxS⟩
        have hsub : g '' (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α)) ⊆
            Icc (g x - δ) (g x + δ) := by
          rintro _ ⟨y, ⟨_, hyB, hyS⟩, rfl⟩
          have hnorm : ‖y - x‖ ≤ L / (m : ℝ) := by
            have hstep_nn : 0 ≤ 2 * r / (m : ℝ) := div_nonneg (by linarith) hm_pos.le
            have hLm : 0 ≤ L / (m : ℝ) := div_nonneg hL hm_pos.le
            have hsq : ‖y - x‖ ^ 2 ≤ (L / (m : ℝ)) ^ 2 := by
              rw [EuclideanSpace.norm_eq,
                𝒲            (𝓀                 fun _ _ => sq_nonneg _)]
              calc
                ∑ i : Fin D, ‖(y - x) i‖ ^ 2
                    ≤ ∑ _i : Fin D, (2 * r / (m : ℝ)) ^ 2 := by
                      refine 𝓠                 fun i _ => ?_
                      rw [PiLp.sub_apply, 𝓂               ]
                      have hxi := hxS i
                      have hyi := hyS i
                      have habs : |y i - x i| ≤ 2 * r / (m : ℝ) :=
                        abs_le.mpr ⟨by linarith, by linarith⟩
                      exact sq_le_sq.mpr (by
                        rw [abs_abs, abs_of_nonneg hstep_nn]; exact habs)
                _ = (D : ℝ) * (2 * r / (m : ℝ)) ^ 2 := by simp
                _ = (L / (m : ℝ)) ^ 2 := by
                      have hd2 : 𝒢         (D : ℝ) ^ 2 = (D : ℝ) :=
                        𝒲            (𝓧               D)
                      simp only [L, div_pow, mul_pow, hd2]
                      ring
            exact le_of_sq_le_sq hsq hLm
          have htay := taylor_vanishing_bound hC hgB hbound
            (hKball hxB) (hKball hyB) hxC.2
          have hle : |g y - g x| ≤ δ := htay.trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hnorm (D + 1)) hC)
          have habs := abs_le.mp hle
          exact ⟨by linarith, by linarith⟩
        refine (measure_mono hsub).trans ?_
        rw [𝔍              ]
        have hring : g x + δ - (g x - δ) = 2 * δ := by ring
        rw [hring]
      · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, measure_empty]
        exact zero_le
    have h1 : g '' (critOrder g Ω D ∩ boxAt x₀ r) ⊆
        ⋃ α : Fin D → Fin m, g '' (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α)) := by
      rw [← image_iUnion]
      exact image_mono hcover
    calc
      volume (g '' (critOrder g Ω D ∩ boxAt x₀ r))
          ≤ ∑ α : Fin D → Fin m,
              volume (g '' (critOrder g Ω D ∩ (boxAt x₀ r ∩ subcube α))) :=
            (measure_mono h1).trans (measure_iUnion_fintype_le volume _)
      _ ≤ ∑ _α : Fin D → Fin m, 𝓉              (2 * δ) :=
            𝓠                 fun α _ => hcell α
      _ = 𝓉              (((m ^ D : ℕ) : ℝ) * (2 * δ)) := by
            have hcard : (𝒵           : Finset (Fin D → Fin m)).card = m ^ D := by
              simp [Fintype.card_fin]
            rw [𝔬               , hcard, nsmul_eq_mul,
              ← 𝔜                      (m ^ D),
              ← 𝔞                  (𝓧               (m ^ D))]
      _ = 𝓉              (K / (m : ℝ)) := by
            congr 1
            have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
            rw [Nat.cast_pow]
            simp only [δ, K]
            rw [div_pow, pow_succ]
            field_simp; ring
  refine le_antisymm (𝔡                               fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε_top : (ε : ENNReal) ≠ ⊤ := 𝔣                 
  have hε_real : 0 < (ε : ENNReal).toReal :=
    𝔙                  (𝔢.mpr               hε).ne' hε_top
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (ε : ENNReal).toReal)
  have hm1 : 1 ≤ max m 1 := le_max_right m 1
  have hKdiv : K / ((max m 1 : ℕ) : ℝ) ≤ (ε : ENNReal).toReal := by
    have hm_pos : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) := 𝔒.mpr            (by omega)
    rw [div_le_iff₀ hm_pos]
    have hlt : K < (m : ℝ) * (ε : ENNReal).toReal := (div_lt_iff₀ hε_real).mp hm
    have hle : (m : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := 𝔓.mpr           (le_max_left m 1)
    nlinarith
  calc
    volume (g '' (critOrder g Ω D ∩ boxAt x₀ r))
        ≤ 𝓉              (K / ((max m 1 : ℕ) : ℝ)) := hle_m (max m 1) hm1
    _ ≤ 𝓉              (ε : ENNReal).toReal := 𝔟                        hKdiv
    _ = (ε : ENNReal) := 𝔚                     hε_top

private lemma measure_image_null_of_locally_null {D : ℕ} (g : Euc D → ℝ) (S : Set (Euc D))
    (hloc : ∀ x ∈ S, ∃ U ∈ nhds x, volume (g '' (S ∩ U)) = 0) :
    volume (g '' S) = 0 := by
  have hnhds : ∀ x : S, ∃ U : Set (Euc D), x.1 ∈ U ∧ IsOpen U ∧
      volume (g '' (S ∩ U)) = 0 := by
    intro ⟨x, hx⟩
    obtain ⟨V, hV, hvol⟩ := hloc x hx
    obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hxU, hUopen,
      measure_mono_null (image_mono (inter_subset_inter_right S hUV)) hvol⟩
  choose U hxU hUopen hUvol using hnhds
  obtain ⟨T, hTcount, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  have hsub : g '' S ⊆ ⋃ x : T, g '' (S ∩ U x.1) := by
    rintro _ ⟨y, hyS, rfl⟩
    have hyU : y ∈ ⋃ i : S, U i := mem_iUnion.mpr ⟨⟨y, hyS⟩, hxU ⟨y, hyS⟩⟩
    rw [← hTcov, mem_iUnion₂] at hyU
    rcases hyU with ⟨i, hiT, hyi⟩
    exact mem_iUnion.mpr ⟨⟨i, hiT⟩, ⟨y, ⟨hyS, hyi⟩, rfl⟩⟩
  have : Countable T := hTcount.to_subtype
  exact measure_mono_null hsub (measure_iUnion_null fun ⟨i, _⟩ => hUvol i)

private lemma exists_basis_tuple_ne_zero {D m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc D) ℝ) (hM : M ≠ 0) :
    ∃ idx : Fin m → Fin D, M (fun j => eVec (idx j)) ≠ 0 := by
  by_contra hall
  have hzero : ∀ idx : Fin m → Fin D, M (fun j => eVec (idx j)) = 0 := fun idx =>
    Classical.not_not.mp fun hne => hall ⟨idx, hne⟩
  apply hM
  ext v
  have hv : v = fun j => ∑ i : Fin D, v j i • eVec i := by
    ext j r
    exact congr_arg (fun u : Euc D => u r) (sum_smul_eVec (v j)).symm
  rw [hv, M.map_sum_finset]
  refine 𝒰                  fun idx _ => ?_
  have hsmul : M (fun j => v j (idx j) • eVec (idx j)) =
      (∏ j : Fin m, v j (idx j)) * M (fun j => eVec (idx j)) := by
    simpa using M.map_smul_univ (fun j => v j (idx j)) (fun j => eVec (idx j))
  rw [hsmul, hzero idx, mul_zero]

private lemma contDiffOn_eval_iteratedFDeriv {D k : ℕ} {g : Euc D → ℝ}
    {Ω : Set (Euc D)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) (idx : Fin k → Fin D) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ k g x (fun j => eVec (idx j))) Ω := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Euc D) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euc D) ℝ (fun j => eVec (idx j))
  have hit : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k g) Ω := fun y hy =>
    ((hg.contDiffAt (hΩ.mem_nhds hy)).iteratedFDeriv_right
      (m := (∞ : WithTop ℕ∞)) (i := k)
      (by
        change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        rw [← WithTop.coe_add, top_add])).contDiffWithinAt
  exact ev.contDiff.comp_contDiffOn hit

private lemma fderiv_eval_iteratedFDeriv {D k : ℕ} {g : Euc D → ℝ}
    {Ω : Set (Euc D)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω) {x : Euc D} (hx : x ∈ Ω)
    (idx : Fin k → Fin D) (i₀ : Fin D) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ k g y (fun j => eVec (idx j))) x (eVec i₀) =
      iteratedFDeriv ℝ (k + 1) g x (Fin.cons (eVec i₀) (fun j => eVec (idx j))) := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => Euc D) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euc D) ℝ (fun j => eVec (idx j))
  have hcd : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hΩ.mem_nhds hx)
  have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x :=
    (hcd.of_le hle).differentiableAt_iteratedFDeriv (by exact_mod_cast 𝔎                k)
  let mvec : Fin (k + 1) → Euc D := Fin.cons (eVec i₀) (fun j => eVec (idx j))
  have hsucc := hdiff.iteratedFDeriv_succ_apply_left' (m := mvec)
  have htail : Fin.tail mvec = fun j => eVec (idx j) := by
    ext j r; simp [mvec, Fin.tail]
  have hzero : mvec 0 = eVec i₀ := rfl
  rw [hzero, htail] at hsucc
  exact hsucc.symm

private lemma morse_sard_real :
    ∀ (D : ℕ) {Ω : Set (Euc D)} {g : Euc D → ℝ},
      IsOpen Ω → ContDiffOn ℝ ∞ g Ω →
      volume (g '' {x : Euc D | x ∈ Ω ∧ fderiv ℝ g x = 0}) = 0
  | 0, Ω, g, _, _ => by
    set S := {x : Euc 0 | x ∈ Ω ∧ fderiv ℝ g x = 0}
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      have hsub : g '' S ⊆ {g x₀} := by
        rintro _ ⟨x, _, rfl⟩
        rw [mem_singleton_iff, Subsingleton.elim x x₀]
      exact measure_mono_null hsub (measure_singleton (g x₀))
    · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, measure_empty]
  | D + 1, Ω, g, hΩ, hg => by
    have hC1 : {x : Euc (D + 1) | x ∈ Ω ∧ fderiv ℝ g x = 0} =
        critOrder g Ω 1 := by
      ext x
      simp only [critOrder, mem_ofPred, and_congr_right_iff]
      intro _
      constructor
      · intro h j hj1 hjle
        have hj : j = 1 := by omega
        subst hj
        rw [← norm_eq_zero, norm_iteratedFDeriv_one, h, norm_zero]
      · intro h
        have h1 := h 1 le_rfl le_rfl
        rw [← norm_eq_zero, ← norm_iteratedFDeriv_one, h1, norm_zero]
    rw [hC1]
    have htop : volume (g '' critOrder g Ω (D + 1)) = 0 :=
      measure_image_null_of_locally_null g (critOrder g Ω (D + 1)) fun x hx =>
        volume_image_critOrder_top_local hΩ hg x hx.1
    have hstratum : ∀ k : ℕ, 1 ≤ k → k ≤ D →
        volume (g '' (critOrder g Ω k \ critOrder g Ω (k + 1))) = 0 := by
      intro k hk1 hkD
      refine measure_image_null_of_locally_null g
        (critOrder g Ω k \ critOrder g Ω (k + 1)) fun x₀ ⟨hx₀k, hx₀nk⟩ => ?_
      have hne : iteratedFDeriv ℝ (k + 1) g x₀ ≠ 0 := by
        intro h0
        apply hx₀nk
        refine ⟨hx₀k.1, fun j hj1 hjle => ?_⟩
        rcases eq_or_lt_of_le hjle with rfl | hjlt
        · exact h0
        · exact hx₀k.2 j hj1 (by omega)
      obtain ⟨idxFull, hidxFull⟩ := exists_basis_tuple_ne_zero _ hne
      set i₀ : Fin (D + 1) := idxFull 0
      let idx : Fin k → Fin (D + 1) := fun j => idxFull j.succ
      have hcons : Fin.cons (eVec i₀) (fun j => eVec (idx j)) =
          fun j => eVec (idxFull j) := by
        ext j r
        refine Fin.cases ?_ ?_ j
        · rfl
        · intro _; rfl
      let w : Euc (D + 1) → ℝ := fun x =>
        iteratedFDeriv ℝ k g x (fun j => eVec (idx j))
      have hw_smooth : ContDiffOn ℝ ∞ w Ω := contDiffOn_eval_iteratedFDeriv hΩ hg idx
      have hw_deriv_ne : fderiv ℝ w x₀ (eVec i₀) ≠ 0 := by
        have heq := fderiv_eval_iteratedFDeriv hΩ hg hx₀k.1 idx i₀
        rw [hcons] at heq
        simpa [w, heq] using hidxFull
      have hw_van : ∀ x ∈ critOrder g Ω k, w x = 0 := fun x hx => by
        simp [w, hx.2 k hk1 le_rfl]
      let h : Euc (D + 1) → Euc (D + 1) := fun x =>
        x + (w x - x i₀) • eVec i₀
      have hh_coord : ∀ x j, h x j = if j = i₀ then w x else x j := by
        intro x j
        simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec_apply]
        split_ifs with hj
        · subst hj; ring
        · ring
      have hh_smooth : ContDiffAt ℝ ∞ h x₀ := by
        have hw_at : ContDiffAt ℝ ∞ w x₀ := hw_smooth.contDiffAt (hΩ.mem_nhds hx₀k.1)
        have hproj : ContDiffAt ℝ ∞ (fun x : Euc (D + 1) => x i₀) x₀ :=
          (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.contDiffAt
        exact contDiffAt_id.add ((hw_at.sub hproj).smul contDiffAt_const)
      set dw : Euc (D + 1) →L[ℝ] ℝ := fderiv ℝ w x₀
      let projI0 : Euc (D + 1) →L[ℝ] ℝ := EuclideanSpace.proj i₀
      let A : Euc (D + 1) →L[ℝ] Euc (D + 1) :=
        ContinuousLinearMap.id ℝ (Euc (D + 1)) +
          (dw - projI0).smulRight (eVec i₀)
      have hh_fderiv : HasFDerivAt h A x₀ := by
        have hw_fd : HasFDerivAt w dw x₀ :=
          (hw_smooth.contDiffAt (hΩ.mem_nhds hx₀k.1)).differentiableAt
            (by simp) |>.hasFDerivAt
        have hproj_fd : HasFDerivAt (fun x : Euc (D + 1) => x i₀) projI0 x₀ :=
          projI0.hasFDerivAt
        have hsub_fd : HasFDerivAt (fun x => w x - x i₀) (dw - projI0) x₀ :=
          hw_fd.sub hproj_fd
        exact (hasFDerivAt_id x₀).add (hsub_fd.smul_const (eVec i₀))
      have hA_inj : 𝓖                  A := by
        intro v₁ v₂ hv12
        set v : Euc (D + 1) := v₁ - v₂
        have hv0 : A v = 0 := by simp [v, map_sub, hv12]
        suffices hv_zero : v = 0 from sub_eq_zero.mp hv_zero
        have hcoord : ∀ j ≠ i₀, v j = 0 := by
          intro j hj
          have h1 := congr_arg (fun u : Euc (D + 1) => u j) hv0
          simpa [A, projI0, eVec_apply, hj] using h1
        have hveq : v = v i₀ • eVec i₀ := by
          ext j
          rw [PiLp.smul_apply, smul_eq_mul, eVec_apply]
          split_ifs with hj
          · subst hj; ring
          · rw [mul_zero]; exact hcoord j hj
        have hi0 := congr_arg (fun u : Euc (D + 1) => u i₀) hv0
        have hi0_val : (A v) i₀ = v i₀ + (dw v - v i₀) := by
          simp [A, projI0, eVec_apply]
        rw [hv0] at hi0_val
        have hdw0 : dw v = 0 := by
          have hz : (0 : Euc (D + 1)) i₀ = 0 := rfl
          linarith
        let _ := hi0
        rw [hveq, map_smul, smul_eq_mul] at hdw0
        have hvi0 : v i₀ = 0 := (mul_eq_zero.mp hdw0).resolve_right hw_deriv_ne
        rw [hveq, hvi0, zero_smul]
      let Aeq : Euc (D + 1) ≃L[ℝ] Euc (D + 1) :=
        LinearEquiv.toContinuousLinearEquiv
          (LinearEquiv.ofBijective A.toLinearMap
            ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩)
      have hh_fderiv' : HasFDerivAt h (Aeq : Euc (D + 1) →L[ℝ] Euc (D + 1)) x₀ :=
        hh_fderiv
      let φ := hh_smooth.toOpenPartialHomeomorph h hh_fderiv' (by simp)
      have hx₀_src : x₀ ∈ φ.source :=
        hh_smooth.mem_toOpenPartialHomeomorph_source hh_fderiv' (by simp)
      have hh_cle : ∀ x ∈ Ω, fderiv ℝ w x (eVec i₀) ≠ 0 →
          ∃ Ax : Euc (D + 1) ≃L[ℝ] Euc (D + 1),
            HasFDerivAt h (Ax : Euc (D + 1) →L[ℝ] Euc (D + 1)) x := by
        intro x hxΩ hnz
        let dwx : Euc (D + 1) →L[ℝ] ℝ := fderiv ℝ w x
        let Ax : Euc (D + 1) →L[ℝ] Euc (D + 1) :=
          ContinuousLinearMap.id ℝ (Euc (D + 1)) +
            (dwx - projI0).smulRight (eVec i₀)
        have hfd : HasFDerivAt h Ax x := by
          have hw_fdx : HasFDerivAt w dwx x :=
            ((hw_smooth.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by simp)).hasFDerivAt
          exact (hasFDerivAt_id x).add ((hw_fdx.sub projI0.hasFDerivAt).smul_const (eVec i₀))
        have hinj : 𝓖                  Ax := by
          intro v₁ v₂ hv12
          set v : Euc (D + 1) := v₁ - v₂
          have hv0 : Ax v = 0 := by simp [v, map_sub, hv12]
          suffices hv_zero : v = 0 from sub_eq_zero.mp hv_zero
          have hcoord : ∀ j ≠ i₀, v j = 0 := fun j hj => by
            simpa [Ax, projI0, eVec_apply, hj] using
              congr_arg (fun u : Euc (D + 1) => u j) hv0
          have hveq : v = v i₀ • eVec i₀ := by
            ext j
            rw [PiLp.smul_apply, smul_eq_mul, eVec_apply]
            split_ifs with hj
            · subst hj; ring
            · rw [mul_zero]; exact hcoord j hj
          have hi0 : v i₀ * dwx (eVec i₀) = 0 := by
            have h1 := congr_arg (fun u : Euc (D + 1) => u i₀) hv0
            have h1' : v i₀ + (dwx v - v i₀) = 0 := by
              simpa [Ax, projI0, eVec_apply] using h1
            have h2 : dwx v = v i₀ * dwx (eVec i₀) := by
              conv_lhs => rw [hveq]
              rw [map_smul, smul_eq_mul]
            linarith
          have hvi0 : v i₀ = 0 := (mul_eq_zero.mp hi0).resolve_right hnz
          rw [hveq, hvi0, zero_smul]
        let Aeq : Euc (D + 1) ≃ₗ[ℝ] Euc (D + 1) :=
          LinearEquiv.ofBijective Ax.toLinearMap
            ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        exact ⟨Aeq.toContinuousLinearEquiv, hfd⟩
      have hψ_ev : ∀ᶠ y in nhds (h x₀), ContDiffAt ℝ ∞ φ.symm y := by
        have hsymm_x0 : φ.symm (h x₀) = x₀ := φ.left_inv hx₀_src
        have hcont_symm : ContinuousAt φ.symm (h x₀) :=
          φ.continuousAt_symm
            (hh_smooth.image_mem_toOpenPartialHomeomorph_target hh_fderiv' (by simp))
        have hdw_cont : ContinuousOn (fun x => fderiv ℝ w x (eVec i₀)) Ω := by
          have hc : ContDiffOn ℝ ∞ (fun x => fderiv ℝ w x (eVec i₀)) Ω := fun x hx => by
            have h1 : ContDiffAt ℝ ∞ (fderiv ℝ w) x :=
              (hw_smooth.contDiffAt (hΩ.mem_nhds hx)).fderiv_right
                (m := (∞ : WithTop ℕ∞))
                (by
                  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤
                    ((⊤ : ℕ∞) : WithTop ℕ∞)
                  rw [← WithTop.coe_add, top_add])
            exact ((ContinuousLinearMap.apply ℝ ℝ (eVec i₀)).contDiff.contDiffAt.comp
              x h1).contDiffWithinAt
          exact hc.continuousOn
        have hreg_nhds : {x : Euc (D + 1) | x ∈ Ω ∧ fderiv ℝ w x (eVec i₀) ≠ 0} ∈ nhds x₀ := by
          have h1 : ∀ᶠ x in nhdsWithin x₀ Ω, fderiv ℝ w x (eVec i₀) ≠ 0 :=
            (hdw_cont x₀ hx₀k.1).eventually_ne hw_deriv_ne
          rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀k.1)] at h1
          exact 𝓣                (hΩ.mem_nhds hx₀k.1) h1
        have htgt : φ.target ∈ nhds (h x₀) :=
          φ.open_target.mem_nhds
            (hh_smooth.image_mem_toOpenPartialHomeomorph_target hh_fderiv' (by simp))
        have hpre : φ.symm ⁻¹' {x | x ∈ Ω ∧ fderiv ℝ w x (eVec i₀) ≠ 0} ∈ nhds (h x₀) :=
          hcont_symm.preimage_mem_nhds (by rwa [hsymm_x0])
        filter_upwards [htgt, hpre] with y hy_tgt ⟨hy_Ω, hy_nz⟩
        obtain ⟨Ax, hAx⟩ := hh_cle (φ.symm y) hy_Ω hy_nz
        have hh_at : ContDiffAt ℝ ∞ h (φ.symm y) := by
          have hwy : ContDiffAt ℝ ∞ w (φ.symm y) := hw_smooth.contDiffAt (hΩ.mem_nhds hy_Ω)
          exact contDiffAt_id.add ((hwy.sub projI0.contDiff.contDiffAt).smul contDiffAt_const)
        exact φ.contDiffAt_symm hy_tgt hAx hh_at
      have htgt_nhds : φ.target ∈ nhds (h x₀) :=
        φ.open_target.mem_nhds
          (hh_smooth.image_mem_toOpenPartialHomeomorph_target hh_fderiv' (by simp))
      have hpre_nhds : φ.symm ⁻¹' Ω ∈ nhds (h x₀) := by
        have hsymm_x0 : φ.symm (h x₀) = x₀ := φ.left_inv hx₀_src
        have hcont_symm : ContinuousAt φ.symm (h x₀) :=
          φ.continuousAt_symm
            (hh_smooth.image_mem_toOpenPartialHomeomorph_target hh_fderiv' (by simp))
        refine hcont_symm.preimage_mem_nhds ?_
        rw [hsymm_x0]
        exact hΩ.mem_nhds hx₀k.1
      obtain ⟨W, hWsub, hWopen, hhx₀W⟩ := mem_nhds_iff.mp
        (𝓣                (𝓣                htgt_nhds hpre_nhds) hψ_ev)
      set U : Set (Euc (D + 1)) := (φ.source ∩ Ω) ∩ h ⁻¹' W
      have hU_nhds : U ∈ nhds x₀ := by
        refine 𝓣               
          ((φ.open_source.inter hΩ).mem_nhds ⟨hx₀_src, hx₀k.1⟩) ?_
        exact hh_smooth.continuousAt.preimage_mem_nhds (hWopen.mem_nhds hhx₀W)
      let emb : Euc D →L[ℝ] Euc (D + 1) :=
        ∑ j : Fin D, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (eVec (i₀.succAbove j))
      have hemb_sum : ∀ y : Euc D,
          emb y = ∑ l : Fin D, y l • eVec (i₀.succAbove l) := fun y => by
        simp only [emb, sum_apply, ContinuousLinearMap.smulRight_apply]
        rfl
      have hemb_apply : ∀ (y : Euc D) (j : Fin D), emb y (i₀.succAbove j) = y j := by
        intro y j
        rw [hemb_sum, euc_sum_apply]
        simp [eVec_apply, Fin.succAbove_right_injective.eq_iff]
      have hemb_i0 : ∀ y : Euc D, emb y i₀ = 0 := by
        intro y
        rw [hemb_sum, euc_sum_apply]
        refine 𝒰                  fun l _ => ?_
        rw [PiLp.smul_apply, smul_eq_mul, eVec_apply,
          if_neg (Fin.succAbove_ne i₀ l).symm, mul_zero]
      set Ω' : Set (Euc D) := emb ⁻¹' W
      have hΩ' : IsOpen Ω' := hWopen.preimage emb.continuous
      let g' : Euc D → ℝ := fun y => g (φ.symm (emb y))
      have hψ_smooth : ContDiffOn ℝ ∞ φ.symm W := fun y hy => by
        have hc : ContDiffAt ℝ ∞ φ.symm y := (hWsub hy).2
        exact hc.contDiffWithinAt
      have hψ_maps : MapsTo φ.symm W Ω := fun y hy => (hWsub hy).1.2
      have hg'_smooth : ContDiffOn ℝ ∞ g' Ω' :=
        hg.comp (hψ_smooth.comp emb.contDiff.contDiffOn (fun _ hy => hy))
          (fun _ hy => hψ_maps hy)
      have hsub_img : g '' ((critOrder g Ω k \ critOrder g Ω (k + 1)) ∩ U) ⊆
          g' '' {y : Euc D | y ∈ Ω' ∧ fderiv ℝ g' y = 0} := by
        rintro _ ⟨x, ⟨⟨hxk, _⟩, ⟨hx_src, _⟩, hxhW⟩, rfl⟩
        let y : Euc D := (WithLp.equiv 2 (Fin D → ℝ)).symm
          (fun j => h x (i₀.succAbove j))
        have hemb_y : emb y = h x := by
          ext r
          by_cases hr : r = i₀
          · rw [hr, hemb_i0, hh_coord, if_pos rfl, hw_van x hxk]
          · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hr
            rw [← hj, hemb_apply]
            rfl
        have hyΩ' : y ∈ Ω' := by
          change emb y ∈ W
          rw [hemb_y]
          exact hxhW
        have hsymm_y : φ.symm (emb y) = x := by
          rw [hemb_y]
          exact φ.left_inv hx_src
        have hgx0 : fderiv ℝ g x = 0 := by
          have h1 := hxk.2 1 le_rfl hk1
          rw [← norm_eq_zero, ← norm_iteratedFDeriv_one, h1, norm_zero]
        have hfd_g' : fderiv ℝ g' y = 0 := by
          have hφ_diff : DifferentiableAt ℝ φ.symm (emb y) := by
            rw [hemb_y]
            have hc : ContDiffAt ℝ ∞ φ.symm (h x) := (hWsub hxhW).2
            exact hc.differentiableAt (by simp)
          have hd_in : DifferentiableAt ℝ (φ.symm ∘ emb) y :=
            DifferentiableAt.comp y hφ_diff emb.differentiableAt
          have hd_g : DifferentiableAt ℝ g (φ.symm (emb y)) := by
            rw [hsymm_y]
            exact (hg.contDiffAt (hΩ.mem_nhds hxk.1)).differentiableAt (by simp)
          change fderiv ℝ (g ∘ (φ.symm ∘ emb)) y = 0
          rw [fderiv_comp y hd_g hd_in]
          change (fderiv ℝ g (φ.symm (emb y))).comp (fderiv ℝ (φ.symm ∘ emb) y) = 0
          rw [hsymm_y, hgx0, ContinuousLinearMap.zero_comp]
        exact ⟨y, ⟨hyΩ', hfd_g'⟩, by simp [g', hsymm_y]⟩
      exact ⟨U, hU_nhds,
        measure_mono_null hsub_img (morse_sard_real D hΩ' hg'_smooth)⟩
    have hdecomp : critOrder g Ω 1 ⊆
        critOrder g Ω (D + 1) ∪
          ⋃ k ∈ 𝔑          1 D, (critOrder g Ω k \ critOrder g Ω (k + 1)) := by
      intro x hx
      by_cases htop_x : x ∈ critOrder g Ω (D + 1)
      · exact Or.inl htop_x
      · right
        have hex : ∃ m : ℕ, m ≤ D ∧ x ∉ critOrder g Ω (m + 1) := ⟨D, le_rfl, htop_x⟩
        classical
        set m := Nat.find hex
        have hm_spec : m ≤ D ∧ x ∉ critOrder g Ω (m + 1) := Nat.find_spec hex
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have hz : m = 0 := by omega
          have hspec0 : x ∉ critOrder g Ω (0 + 1) := hz ▸ hm_spec.2
          exact hspec0 hx
        have hxm : x ∈ critOrder g Ω m := by
          rcases eq_or_lt_of_le hm1 with heqm | hgt
          · exact heqm ▸ hx
          · have hprev := Nat.find_min hex (m := m - 1) (by omega)
            have hsub : m - 1 + 1 = m := by omega
            by_contra hnot
            exact hprev ⟨by omega, by rwa [hsub]⟩
        exact mem_biUnion (𝓮.mpr              ⟨hm1, hm_spec.1⟩) ⟨hxm, hm_spec.2⟩
    have himg : g '' critOrder g Ω 1 ⊆
        g '' critOrder g Ω (D + 1) ∪
          ⋃ k ∈ 𝔑          1 D, g '' (critOrder g Ω k \ critOrder g Ω (k + 1)) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hdecomp hx with h1 | h2
      · exact Or.inl ⟨x, h1, rfl⟩
      · right
        rw [mem_iUnion₂] at h2
        rcases h2 with ⟨k, hk, hxk⟩
        exact mem_biUnion hk ⟨x, hxk, rfl⟩
    refine measure_mono_null himg (measure_union_null htop ?_)
    exact (measure_biUnion_null_iff (𝔷                      _)).mpr fun k hk =>
      hstratum k (𝓮.mp              hk).1 (𝓮.mp              hk).2

/-! ### Section 2. Smooth Gram-Schmidt orthonormalization on frames -/

private noncomputable def frameEquiv (n N : ℕ) :
    (Fin n → Euc N) ≃L[ℝ] Euc (n * N) := by
  let eLin : (Fin n → Euc N) ≃ₗ[ℝ] Euc (n * N) :=
    { toFun := fun L => (WithLp.equiv 2 (Fin (n * N) → ℝ)).symm
        (fun p => L (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      map_add' := fun _ _ => by ext p; rfl
      map_smul' := fun _ _ => by ext p; rfl
      invFun := fun z i => (WithLp.equiv 2 (Fin N → ℝ)).symm
        (fun k => z (finProdFinEquiv (i, k)))
      left_inv := fun L => by
        ext i k
        change L (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2 = L i k
        rw [finProdFinEquiv.symm_apply_apply]
      right_inv := fun z => by
        ext p
        change z (finProdFinEquiv (finProdFinEquiv.symm p)) = z p
        rw [finProdFinEquiv.apply_symm_apply] }
  exact eLin.toContinuousLinearEquiv

private noncomputable def gsRaw {n N : ℕ} (L : Fin n → Euc N) : Fin n → Euc N
  | ⟨i, hi⟩ =>
    let w : Euc N := L ⟨i, hi⟩ -
      ∑ j : Fin i,
        @inner ℝ (Euc N) _ (L ⟨i, hi⟩) (gsRaw L ⟨j.1, lt_trans j.2 hi⟩) •
          gsRaw L ⟨j.1, lt_trans j.2 hi⟩
    (‖w‖⁻¹) • w
termination_by i => i.1

private noncomputable def gsStep {n N : ℕ} (L : Fin n → Euc N) (i : Fin n) : Euc N :=
  L i - ∑ j : Fin i.1,
    @inner ℝ (Euc N) _ (L i) (gsRaw L ⟨j.1, lt_trans j.2 i.2⟩) •
      gsRaw L ⟨j.1, lt_trans j.2 i.2⟩

private lemma gsRaw_eq {n N : ℕ} (L : Fin n → Euc N) (i : Fin n) :
    gsRaw L i = (‖gsStep L i‖⁻¹) • gsStep L i := by
  rcases i with ⟨i, hi⟩
  rw [gsRaw]
  rfl

private lemma gsRaw_mem_span {n N : ℕ} (L : Fin n → Euc N) :
    ∀ (m : ℕ) (hm : m < n),
      gsRaw L ⟨m, hm⟩ ∈
        Submodule.span ℝ (L '' (𝒵.filter           fun k : Fin n => k.1 ≤ m)) := by
  intro m
  induction m using 𝓑                       with
  | h m ih =>
    intro hm
    rw [gsRaw_eq]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · refine Submodule.subset_span ⟨⟨m, hm⟩, ?_, rfl⟩
      simp
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      refine Submodule.span_mono (image_mono fun k hk => ?_)
        (ih j.1 j.2 (lt_trans j.2 hm))
      simp only [𝔉             , 𝓽                , 𝒹              , true_and] at hk ⊢
      exact le_trans hk j.2.le

private lemma gsStep_ne_zero {n N : ℕ} {L : Fin n → Euc N}
    (hL : LinearIndependent ℝ L) (i : Fin n) :
    gsStep L i ≠ 0 := by
  intro h0
  have hmem : L i ∈ Submodule.span ℝ (L '' ({i}ᶜ : Set (Fin n))) := by
    have heq : L i = ∑ j : Fin i.1,
        @inner ℝ (Euc N) _ (L i) (gsRaw L ⟨j.1, lt_trans j.2 i.2⟩) •
          gsRaw L ⟨j.1, lt_trans j.2 i.2⟩ := sub_eq_zero.mp h0
    rw [heq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    refine Submodule.span_mono (image_mono fun k hk => ?_)
      (gsRaw_mem_span L j.1 (lt_trans j.2 i.2))
    simp only [𝔉             , 𝓽                , 𝒹              , true_and] at hk
    change k ≠ i
    intro hki
    subst hki
    exact lt_irrefl k.1 (lt_of_le_of_lt hk j.2)
  exact (linearIndependent_iff_notMem_span.mp hL i)
    (Submodule.span_mono (fun v hv => by
      rcases hv with ⟨k, hk, rfl⟩
      exact ⟨k, ⟨Set.mem_univ k, hk⟩, rfl⟩) hmem)

private lemma gsRaw_orthonormal {n N : ℕ} {L : Fin n → Euc N}
    (hL : LinearIndependent ℝ L) (i j : Fin n) :
    @inner ℝ (Euc N) _ (gsRaw L i) (gsRaw L j) = if i = j then (1 : ℝ) else 0 := by
  have horth : ∀ (a : ℕ) (ha : a < n),
      (‖gsRaw L ⟨a, ha⟩‖ = 1) ∧
      ∀ (b : ℕ) (hb : b < a),
        @inner ℝ (Euc N) _ (gsRaw L ⟨a, ha⟩) (gsRaw L ⟨b, lt_trans hb ha⟩) = 0 := by
    intro a
    induction a using 𝓑                       with
    | h a ih =>
      intro ha
      have hne : gsStep L ⟨a, ha⟩ ≠ 0 := gsStep_ne_zero hL ⟨a, ha⟩
      have hnorm : ‖gsRaw L ⟨a, ha⟩‖ = 1 := by
        rw [gsRaw_eq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      refine ⟨hnorm, fun b hb => ?_⟩
      have hw_orth : @inner ℝ (Euc N) _ (gsStep L ⟨a, ha⟩)
          (gsRaw L ⟨b, lt_trans hb ha⟩) = 0 := by
        simp only [gsStep, inner_sub_left, sum_inner]
        have hsum : ∑ c : Fin a,
            @inner ℝ (Euc N) _
              (@inner ℝ (Euc N) _ (L ⟨a, ha⟩) (gsRaw L ⟨c.1, lt_trans c.2 ha⟩) •
                gsRaw L ⟨c.1, lt_trans c.2 ha⟩)
              (gsRaw L ⟨b, lt_trans hb ha⟩) =
            @inner ℝ (Euc N) _ (L ⟨a, ha⟩) (gsRaw L ⟨b, lt_trans hb ha⟩) := by
          rw [𝓨                    ⟨b, hb⟩]
          · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              (ih b hb (lt_trans hb ha)).1, one_pow, mul_one]
          · intro c _ hcb
            rw [inner_smul_left, RCLike.conj_to_real]
            have hne_val : c.1 ≠ b := fun he => hcb (Fin.ext he)
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · rw [real_inner_comm (gsRaw L ⟨b, lt_trans hb ha⟩) (gsRaw L ⟨c.1, lt_trans c.2 ha⟩),
                (ih b hb (lt_trans hb ha)).2 c.1 hlt, mul_zero]
            · rw [(ih c.1 c.2 (lt_trans c.2 ha)).2 b hgt, mul_zero]
          · intro h; exact (h (𝒹               _)).elim
        rw [hsum, sub_self]
      rw [gsRaw_eq, inner_smul_left, RCLike.conj_to_real, hw_orth, mul_zero]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have hij : i ≠ j := fun h => by subst h; exact lt_irrefl i.1 hlt
    rw [if_neg hij, real_inner_comm]
    exact (horth j.1 j.2).2 i.1 hlt
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [if_pos rfl, real_inner_self_eq_norm_sq, (horth i.1 i.2).1, one_pow]
  · have hij : i ≠ j := fun h => by subst h; exact lt_irrefl i.1 hgt
    rw [if_neg hij]
    exact (horth i.1 i.2).2 j.1 hgt

private lemma gsRaw_eq_self_of_orthonormal {n N : ℕ} {L : Fin n → Euc N}
    (horth : Orthonormal ℝ L) (i : Fin n) :
    gsRaw L i = L i := by
  rcases i with ⟨m, hm⟩
  induction m using 𝓑                       with
  | h m ih =>
    have hstep : gsStep L ⟨m, hm⟩ = L ⟨m, hm⟩ := by
      simp only [gsStep, sub_eq_self]
      refine 𝒰                  fun j _ => ?_
      rw [ih j.1 j.2 (lt_trans j.2 hm)]
      have hne : (⟨m, hm⟩ : Fin n) ≠ ⟨j.1, lt_trans j.2 hm⟩ := fun h =>
        (lt_irrefl j.1) (congr_arg Fin.val h ▸ j.2)
      rw [horth.2 hne, zero_smul]
    rw [gsRaw_eq, hstep, horth.1 ⟨m, hm⟩, inv_one, one_smul]

private lemma contDiffOn_inv_norm {N : ℕ} :
    ContDiffOn ℝ ∞ (fun w : Euc N => ‖w‖⁻¹) {w : Euc N | w ≠ 0} := by
  intro w hw
  have hw0 : w ≠ 0 := hw
  have hsq_pos : 0 < @inner ℝ (Euc N) _ w w := real_inner_self_pos.mpr hw0
  have hinner : ContDiffAt ℝ ∞ (fun v : Euc N => @inner ℝ (Euc N) _ v v) w :=
    contDiffAt_id.inner ℝ contDiffAt_id
  have hsqrt : ContDiffAt ℝ ∞ (fun v : Euc N => 𝒢         (@inner ℝ (Euc N) _ v v)) w :=
    hinner.sqrt hsq_pos.ne'
  have hinv : ContDiffAt ℝ ∞
      (fun v : Euc N => (𝒢         (@inner ℝ (Euc N) _ v v))⁻¹) w :=
    hsqrt.inv (𝓎.mpr             hsq_pos).ne'
  have heq : (fun v : Euc N => ‖v‖⁻¹) =
      fun v : Euc N => (𝒢         (@inner ℝ (Euc N) _ v v))⁻¹ := by
    ext v
    rw [norm_eq_sqrt_real_inner]
  rw [heq]
  exact hinv.contDiffWithinAt

private def indepFrames (n N : ℕ) : Set (Fin n → Euc N) :=
  {L : Fin n → Euc N | LinearIndependent ℝ L}

private lemma isOpen_indepFrames (n N : ℕ) : IsOpen (indepFrames n N) :=
  isOpen_setOfPred_linearIndependent

private lemma contDiffOn_gsRaw {n N : ℕ} (i : Fin n) :
    ContDiffOn ℝ ∞ (fun L : Fin n → Euc N => gsRaw L i) (indepFrames n N) := by
  rcases i with ⟨m, hm⟩
  induction m using 𝓑                       with
  | h m ih =>
    have hLi : ContDiffOn ℝ ∞ (fun L : Fin n → Euc N => L ⟨m, hm⟩) (indepFrames n N) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Euc N)
        (⟨m, hm⟩ : Fin n)).contDiff.contDiffOn
    have hsum : ContDiffOn ℝ ∞
        (fun L : Fin n → Euc N => ∑ j ∈ (𝒵           : Finset (Fin m)),
          @inner ℝ (Euc N) _ (L ⟨m, hm⟩) (gsRaw L ⟨j.1, lt_trans j.2 hm⟩) •
            gsRaw L ⟨j.1, lt_trans j.2 hm⟩)
        (indepFrames n N) :=
      ContDiffOn.sum fun j _ =>
        ((hLi.inner ℝ (ih j.1 j.2 (lt_trans j.2 hm))).smul
          (ih j.1 j.2 (lt_trans j.2 hm)))
    have hstep : ContDiffOn ℝ ∞ (fun L : Fin n → Euc N => gsStep L ⟨m, hm⟩)
        (indepFrames n N) := hLi.sub hsum
    have hinv : ContDiffOn ℝ ∞ (fun L : Fin n → Euc N => ‖gsStep L ⟨m, hm⟩‖⁻¹)
        (indepFrames n N) :=
      contDiffOn_inv_norm.comp hstep (fun _ hL => gsStep_ne_zero hL ⟨m, hm⟩)
    have heq : (fun L : Fin n → Euc N => gsRaw L ⟨m, hm⟩) =
        fun L => ‖gsStep L ⟨m, hm⟩‖⁻¹ • gsStep L ⟨m, hm⟩ := by
      ext L r
      rw [gsRaw_eq]
    rw [heq]
    exact hinv.smul hstep

private lemma gsRaw_fderiv_skew {n N : ℕ} {L₀ : Fin n → Euc N}
    (horth : Orthonormal ℝ L₀) (H : Fin n → Euc N) (i j : Fin n) :
    @inner ℝ (Euc N) _ (fderiv ℝ (fun L => gsRaw L i) L₀ H) (L₀ j) +
      @inner ℝ (Euc N) _ (L₀ i) (fderiv ℝ (fun L => gsRaw L j) L₀ H) = 0 := by
  have hL₀ : L₀ ∈ indepFrames n N := horth.linearIndependent
  have hnhds : indepFrames n N ∈ nhds L₀ := (isOpen_indepFrames n N).mem_nhds hL₀
  have hdi : HasDerivAt (fun t : ℝ => gsRaw (L₀ + t • H) i)
      (fderiv ℝ (fun L => gsRaw L i) L₀ H) 0 := by
    have hL : HasDerivAt (fun t : ℝ => L₀ + t • H) H 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add L₀
      simpa using h1
    have hg : HasFDerivAt (fun L => gsRaw L i) (fderiv ℝ (fun L => gsRaw L i) L₀)
        (L₀ + (0 : ℝ) • H) := by
      rw [zero_smul, add_zero]
      exact ((contDiffOn_gsRaw i).contDiffAt hnhds).differentiableAt (by simp) |>.hasFDerivAt
    exact hg.comp_hasDerivAt 0 hL
  have hdj : HasDerivAt (fun t : ℝ => gsRaw (L₀ + t • H) j)
      (fderiv ℝ (fun L => gsRaw L j) L₀ H) 0 := by
    have hL : HasDerivAt (fun t : ℝ => L₀ + t • H) H 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add L₀
      simpa using h1
    have hg : HasFDerivAt (fun L => gsRaw L j) (fderiv ℝ (fun L => gsRaw L j) L₀)
        (L₀ + (0 : ℝ) • H) := by
      rw [zero_smul, add_zero]
      exact ((contDiffOn_gsRaw j).contDiffAt hnhds).differentiableAt (by simp) |>.hasFDerivAt
    exact hg.comp_hasDerivAt 0 hL
  have hinner_d := hdi.inner ℝ hdj
  have hL_cont : ContinuousAt (fun t : ℝ => L₀ + t • H) 0 := by fun_prop
  have ht_nhds : (fun t : ℝ => L₀ + t • H) ⁻¹' indepFrames n N ∈ nhds (0 : ℝ) :=
    hL_cont.preimage_mem_nhds (by simpa using hnhds)
  have hconst : (fun t : ℝ => @inner ℝ (Euc N) _
      (gsRaw (L₀ + t • H) i) (gsRaw (L₀ + t • H) j)) =ᶠ[nhds (0 : ℝ)]
      fun _ => if i = j then (1 : ℝ) else 0 :=
    𝔹                        ht_nhds fun t ht => gsRaw_orthonormal ht i j
  have hzero_d : HasDerivAt (fun t : ℝ => @inner ℝ (Euc N) _
      (gsRaw (L₀ + t • H) i) (gsRaw (L₀ + t • H) j)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (if i = j then (1 : ℝ) else 0)).congr_of_eventuallyEq hconst
  have heq := hinner_d.unique hzero_d
  simp only [zero_smul, add_zero, gsRaw_eq_self_of_orthonormal horth] at heq
  linarith [real_inner_comm (fderiv ℝ (fun L => gsRaw L i) L₀ H) (L₀ j)]

/-! ### Section 3. Homogeneous cubics, polarization, and apolar orthogonality on `ℝ⁶` -/

private noncomputable def evalEuc {k : ℕ} (f : MvPolynomial (Fin k) ℝ) (x : Euc k) : ℝ :=
  𝓔                 (fun i => x i) f

private lemma evalEuc_smul {d k : ℕ} {f : MvPolynomial (Fin k) ℝ}
    (hf : f.IsHomogeneous d) (c : ℝ) (x : Euc k) :
    evalEuc f (c • x) = c ^ d * evalEuc f x := by
  classical
  simp only [evalEuc, 𝓰                   , 𝒪             , PiLp.smul_apply, smul_eq_mul]
  refine 𝒜                rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = d := by
    have hw : s.weight (fun _ => (1 : ℕ)) = d := hf (𝓪.mp                            hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  have hprod : ∏ i ∈ s.support, (c * x i) ^ s i =
      c ^ d * ∏ i ∈ s.support, x i ^ s i := by
    simp_rw [mul_pow]
    rw [𝔱                      , 𝔰                         , hdeg]
  rw [hprod]; ring

private lemma contDiff_evalEuc {k : ℕ} (f : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ ∞ (evalEuc f) := by
  induction f using 𝔖                         with
  | C a =>
    have heq : evalEuc (𝒶              a : MvPolynomial (Fin k) ℝ) = fun _ => a := by
      ext x; simp [evalEuc]
    rw [heq]
    exact contDiff_const
  | add p q hp hq =>
    have heq : evalEuc (p + q) = fun x => evalEuc p x + evalEuc q x := by
      ext x; simp [evalEuc]
    rw [heq]
    exact hp.add hq
  | mul_X p i hp =>
    have heq : evalEuc (p * 𝒥              i) = fun x => evalEuc p x * x i := by
      ext x; simp [evalEuc]
    rw [heq]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma prod_pow_of_sum_eq {k : ℕ} :
    ∀ (m : ℕ) (s : Fin k →₀ ℕ), (∑ r : Fin k, s r = m) →
      ∃ idx : Fin m → Fin k, ∀ x : Euc k,
        ∏ r : Fin k, x r ^ s r = ∏ a : Fin m, x (idx a)
  | 0, s, hs => by
    have hz : ∀ r : Fin k, s r = 0 := fun r =>
      Nat.eq_zero_of_le_zero ((𝔮                    (fun _ _ => Nat.zero_le _)
        (𝒹               r)).trans hs.le)
    exact ⟨Fin.elim0, fun x => by simp [hz]⟩
  | m + 1, s, hs => by
    have hex : ∃ i₀ : Fin k, 0 < s i₀ := by
      by_contra hall
      have hz : ∀ r : Fin k, s r = 0 := fun r => by
        have := not_lt.mp fun h => hall ⟨r, h⟩; omega
      simp [hz] at hs
    rcases hex with ⟨i₀, hi₀⟩
    classical
    let s' : Fin k →₀ ℕ := s - Finsupp.single i₀ 1
    have hs'_app : ∀ r : Fin k, s' r = if r = i₀ then s i₀ - 1 else s r := by
      intro r
      simp only [s', Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hr : r = i₀
      · simp [hr]
      · have hne : i₀ ≠ r := Ne.symm hr
        simp [hr, hne]
    have hs'_sum : ∑ r : Fin k, s' r = m := by
      have hadd : (∑ r : Fin k, s' r) + 1 = ∑ r : Fin k, s r := by
        rw [← 𝓶                    _ _ (𝒹               i₀)]
        conv_rhs => rw [← 𝓶                    _ _ (𝒹               i₀)]
        have hrest : ∑ r ∈ 𝒵.erase           i₀, s' r =
            ∑ r ∈ 𝒵.erase           i₀, s r :=
          𝒜                rfl fun r hr => by
            rw [hs'_app, if_neg (𝓳                      hr)]
        rw [hrest, hs'_app, if_pos rfl]
        omega
      omega
    obtain ⟨idx', hidx'⟩ := prod_pow_of_sum_eq m s' hs'_sum
    refine ⟨Fin.cons i₀ idx', fun x => ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← hidx' x]
    rw [← 𝓴                     _ _ (𝒹               i₀)]
    conv_rhs => rw [← 𝓴                     _ _ (𝒹               i₀)]
    have hrest : ∏ r ∈ 𝒵.erase           i₀, x r ^ s' r =
        ∏ r ∈ 𝒵.erase           i₀, x r ^ s r :=
      𝔲                 rfl fun r hr => by
        rw [hs'_app, if_neg (𝓳                      hr)]
    rw [hrest, hs'_app, if_pos rfl]
    have hpow : x i₀ ^ s i₀ = x i₀ * x i₀ ^ (s i₀ - 1) := by
      have h1 : s i₀ = (s i₀ - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    rw [hpow, mul_assoc]

private lemma isCubicForm_of_homog3 {k : ℕ} {f : MvPolynomial (Fin k) ℝ}
    (hf : f.IsHomogeneous 3) :
    ∃ c : Fin k → Fin k → Fin k → ℝ,
      ∀ x : Euc k, evalEuc f x =
        ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, c i j l * x i * x j * x l := by
  classical
  have hdecomp : ∀ x : Euc k, evalEuc f x =
      ∑ s ∈ f.support, 𝒾                  s f * ∏ i : Fin k, x i ^ s i := fun x => by
    rw [evalEuc, 𝓰                   ]
    refine 𝒜                rfl fun s _ => congr_arg _ ?_
    refine 𝔯                  (𝓏                  _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hmon : ∀ s ∈ f.support, ∃ i j l : Fin k,
      ∀ x : Euc k, ∏ r : Fin k, x r ^ s r = x i * x j * x l := by
    intro s hs
    have hdeg : s.weight (fun _ => (1 : ℕ)) = 3 :=
      hf (𝓪.mp                            hs)
    have hsum : ∑ r : Fin k, s r = 3 := by
      have hw : ∑ r ∈ s.support, s r = 3 := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
      rw [← hw]
      exact (𝓼                 (𝓏                  s.support)
        fun r _ hr => Finsupp.notMem_support_iff.mp hr).symm
    obtain ⟨idx, hidx⟩ := prod_pow_of_sum_eq 3 s hsum
    exact ⟨idx 0, idx 1, idx 2, fun x => by
      rw [hidx x, Fin.prod_univ_three]⟩
  choose fi fj fl hfl using hmon
  refine ⟨fun i j l => ∑ s ∈ f.support.attach,
      if fi s.1 s.2 = i ∧ fj s.1 s.2 = j ∧ fl s.1 s.2 = l then
        𝒾                  s.1 f
      else 0, fun x => ?_⟩
  rw [hdecomp x, ← 𝔭                 f.support]
  calc
    ∑ s ∈ f.support.attach, 𝒾                  s.1 f * ∏ r : Fin k, x r ^ s.1 r
        = ∑ s ∈ f.support.attach,
            𝒾                  s.1 f *
              (x (fi s.1 s.2) * x (fj s.1 s.2) * x (fl s.1 s.2)) := by
          refine 𝒜                rfl fun s _ => ?_
          rw [hfl s.1 s.2 x]
    _ = ∑ s ∈ f.support.attach, ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          (if fi s.1 s.2 = i ∧ fj s.1 s.2 = j ∧ fl s.1 s.2 = l then
            𝒾                  s.1 f else 0) * x i * x j * x l := by
          refine 𝒜                rfl fun s _ => ?_
          have h1 : ∀ a b d : Fin k,
              (if fi s.1 s.2 = a ∧ fj s.1 s.2 = b ∧ fl s.1 s.2 = d then
                𝒾                  s.1 f else 0) * x a * x b * x d =
              if fi s.1 s.2 = a then
                (if fj s.1 s.2 = b then
                  (if fl s.1 s.2 = d then
                    𝒾                  s.1 f * (x a * x b * x d) else 0) else 0) else 0 := by
            intro a b d
            by_cases ha : fi s.1 s.2 = a <;> by_cases hb : fj s.1 s.2 = b <;>
              by_cases hd : fl s.1 s.2 = d <;> simp [ha, hb, hd, mul_assoc]
          simp_rw [h1]
          simp [mul_assoc]
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          (∑ s ∈ f.support.attach,
            if fi s.1 s.2 = i ∧ fj s.1 s.2 = j ∧ fl s.1 s.2 = l then
              𝒾                  s.1 f else 0) * x i * x j * x l := by
          simp only [𝒳             ]
          rw [𝒩              ]
          refine 𝒜                rfl fun i _ => ?_
          rw [𝒩              ]
          refine 𝒜                rfl fun j _ => ?_
          rw [𝒩              ]

private def IsCubicFn {k : ℕ} (p : Euc k → ℝ) : Prop :=
  ∃ c : Fin k → Fin k → Fin k → ℝ,
    ∀ x : Euc k, p x = ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, c i j l * x i * x j * x l

private lemma isCubicFn_evalEuc {k : ℕ} {f : MvPolynomial (Fin k) ℝ}
    (hf : f.IsHomogeneous 3) : IsCubicFn (evalEuc f) :=
  isCubicForm_of_homog3 hf

private noncomputable def polar3 (p : Euc 6 → ℝ) (u v w : Euc 6) : ℝ :=
  p (u + v + w) - p (u + v) - p (u + w) - p (v + w) + p u + p v + p w - p 0

private lemma polar3_monomial (i j l : Fin 6) (u v w : Euc 6) :
    polar3 (fun x : Euc 6 => x i * x j * x l) u v w =
      u i * v j * w l + u i * w j * v l + v i * u j * w l +
      v i * w j * u l + w i * u j * v l + w i * v j * u l := by
  simp only [polar3, PiLp.add_apply, PiLp.zero_apply]
  ring

private lemma polar3_sym_tensor {p : Euc 6 → ℝ} (hp : IsCubicFn p) :
    ∃ T : Fin 6 → Fin 6 → Fin 6 → ℝ,
      ∀ u v w : Euc 6,
        polar3 p u v w = ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
          T i j l * u i * v j * w l := by
  rcases hp with ⟨c, hc⟩
  refine ⟨fun i j l => c i j l + c i l j + c j i l + c j l i + c l i j + c l j i,
    fun u v w => ?_⟩
  have hexp : polar3 p u v w =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
        c i j l * polar3 (fun x : Euc 6 => x i * x j * x l) u v w := by
    simp only [polar3, hc]
    simp only [← 𝓋                     , ← 𝒬                     ]
    refine 𝒜                rfl fun i _ => 𝒜                rfl fun j _ =>
      𝒜                rfl fun l _ => by ring
  rw [hexp]
  simp only [polar3_monomial, add_mul, mul_add]
  simp only [𝒬                     ]
  have s2 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (u i * w j * v l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i l j * u i * v j * w l := by
    refine 𝒜                rfl fun i _ => ?_
    rw [𝒩              ]
    exact 𝒜                rfl fun j _ => 𝒜                rfl fun l _ => by ring
  have s3 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (v i * u j * w l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c j i l * u i * v j * w l := by
    rw [𝒩              ]
    exact 𝒜                rfl fun i _ => 𝒜                rfl fun j _ =>
      𝒜                rfl fun l _ => by ring
  have s4 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (v i * w j * u l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c j l i * u i * v j * w l := by
    calc
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (v i * w j * u l)
          = ∑ j : Fin 6, ∑ i : Fin 6, ∑ l : Fin 6, c j l i * u i * v j * w l := by
            refine 𝒜                rfl fun j _ => ?_
            rw [𝒩              ]
            exact 𝒜                rfl fun i _ => 𝒜                rfl fun l _ => by ring
      _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c j l i * u i * v j * w l :=
            𝒩              
  have s5 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (w i * u j * v l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c l i j * u i * v j * w l := by
    rw [𝒩              ]
    refine 𝒜                rfl fun i _ => ?_
    rw [𝒩              ]
    exact 𝒜                rfl fun j _ => 𝒜                rfl fun l _ => by ring
  have s6 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (w i * v j * u l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c l j i * u i * v j * w l := by
    calc
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (w i * v j * u l)
          = ∑ l : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, c l j i * u i * v j * w l := by
            refine 𝒜                rfl fun l _ => ?_
            rw [𝒩              ]
            exact 𝒜                rfl fun i _ => 𝒜                rfl fun j _ => by ring
      _ = ∑ i : Fin 6, ∑ l : Fin 6, ∑ j : Fin 6, c l j i * u i * v j * w l :=
            𝒩              
      _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c l j i * u i * v j * w l :=
            𝒜                rfl fun i _ => 𝒩              
  have s1 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * (u i * v j * w l) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, c i j l * u i * v j * w l :=
    𝒜                rfl fun _ _ => 𝒜                rfl fun _ _ =>
      𝒜                rfl fun _ _ => by ring
  rw [s1, s2, s3, s4, s5, s6]

private noncomputable def apolar (p q : Euc 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
    polar3 p (eVec i) (eVec j) (eVec l) * polar3 q (eVec i) (eVec j) (eVec l)

private noncomputable def apolarNormSq (p : Euc 6 → ℝ) : ℝ :=
  apolar p p

private lemma apolar_comm (p q : Euc 6 → ℝ) : apolar p q = apolar q p := by
  simp only [apolar, mul_comm]

private lemma apolar_add_right (p q₁ q₂ : Euc 6 → ℝ) :
    apolar p (fun x => q₁ x + q₂ x) = apolar p q₁ + apolar p q₂ := by
  simp only [apolar, ← 𝒬                     ]
  refine 𝒜                rfl fun i _ => 𝒜                rfl fun j _ =>
    𝒜                rfl fun l _ => ?_
  simp only [polar3]; ring

private lemma apolar_smul_right (p q : Euc 6 → ℝ) (c : ℝ) :
    apolar p (fun x => c * q x) = c * apolar p q := by
  simp only [apolar, 𝒪             ]
  refine 𝒜                rfl fun i _ => 𝒜                rfl fun j _ =>
    𝒜                rfl fun l _ => ?_
  simp only [polar3]; ring

private lemma apolar_smul_left (p q : Euc 6 → ℝ) (c : ℝ) :
    apolar (fun x => c * p x) q = c * apolar p q := by
  rw [apolar_comm, apolar_smul_right, apolar_comm]

private lemma apolar_sum_right {ι : Type*} (s : Finset ι) (p : Euc 6 → ℝ)
    (q : ι → Euc 6 → ℝ) :
    apolar p (fun x => ∑ a ∈ s, q a x) = ∑ a ∈ s, apolar p (q a) := by
  classical
  induction s using 𝓺                   with
  | empty =>
    simp [apolar, polar3]
  | @insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, q b x) =
        fun x => q a x + ∑ b ∈ s, q b x := by
      ext x; rw [𝓢                 ha]
    rw [heq, apolar_add_right, ih, 𝓢                 ha]

private lemma orth_matrix_row_sum (R : Euc 6 ≃ₗᵢ[ℝ] Euc 6) (a a' : Fin 6) :
    ∑ i : Fin 6, R (eVec i) a * R (eVec i) a' = if a = a' then (1 : ℝ) else 0 := by
  have h1 : ∀ i : Fin 6, R (eVec i) a = @inner ℝ (Euc 6) _ (R.symm (eVec a)) (eVec i) := by
    intro i
    calc
      R (eVec i) a = @inner ℝ (Euc 6) _ (eVec a) (R (eVec i)) := by
        simp [eVec, EuclideanSpace.inner_single_left]
      _ = @inner ℝ (Euc 6) _ (R.symm (eVec a)) (eVec i) := by
        rw [← R.inner_map_map (R.symm (eVec a)) (eVec i), R.apply_symm_apply]
  have h2 : ∀ i : Fin 6, R (eVec i) a' =
      @inner ℝ (Euc 6) _ (R.symm (eVec a')) (eVec i) := by
    intro i
    calc
      R (eVec i) a' = @inner ℝ (Euc 6) _ (eVec a') (R (eVec i)) := by
        simp [eVec, EuclideanSpace.inner_single_left]
      _ = @inner ℝ (Euc 6) _ (R.symm (eVec a')) (eVec i) := by
        rw [← R.inner_map_map (R.symm (eVec a')) (eVec i), R.apply_symm_apply]
  have hval : ∀ (u : Euc 6) (i : Fin 6), @inner ℝ (Euc 6) _ u (eVec i) = u i := by
    intro u i; simp [eVec, EuclideanSpace.inner_single_right]
  calc
    ∑ i : Fin 6, R (eVec i) a * R (eVec i) a'
        = ∑ i : Fin 6, R.symm (eVec a) i * R.symm (eVec a') i := by
          refine 𝒜                rfl fun i _ => ?_
          rw [h1 i, h2 i, hval, hval]
    _ = @inner ℝ (Euc 6) _ (R.symm (eVec a)) (R.symm (eVec a')) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    _ = @inner ℝ (Euc 6) _ (eVec a) (eVec a') := R.symm.inner_map_map _ _
    _ = if a = a' then (1 : ℝ) else 0 := inner_eVec a a'

private lemma apolar_comp_linearIsometryEquiv {p q : Euc 6 → ℝ}
    (hp : IsCubicFn p) (hq : IsCubicFn q) (R : Euc 6 ≃ₗᵢ[ℝ] Euc 6) :
    apolar (fun x => p (R x)) (fun x => q (R x)) = apolar p q := by
  obtain ⟨Tp, hTp⟩ := polar3_sym_tensor hp
  obtain ⟨Tq, hTq⟩ := polar3_sym_tensor hq
  have hTp_e : ∀ a b c : Fin 6, polar3 p (eVec a) (eVec b) (eVec c) = Tp a b c := by
    intro a b c
    rw [hTp]
    simp [eVec_apply]
  have hTq_e : ∀ a b c : Fin 6, polar3 q (eVec a) (eVec b) (eVec c) = Tq a b c := by
    intro a b c
    rw [hTq]
    simp [eVec_apply]
  have hpol_p : ∀ i j l : Fin 6,
      polar3 (fun x => p (R x)) (eVec i) (eVec j) (eVec l) =
        ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
          Tp a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c := by
    intro i j l
    have hcomp : polar3 (fun x => p (R x)) (eVec i) (eVec j) (eVec l) =
        polar3 p (R (eVec i)) (R (eVec j)) (R (eVec l)) := by
      simp [polar3, map_add, map_zero]
    rw [hcomp, hTp]
  have hpol_q : ∀ i j l : Fin 6,
      polar3 (fun x => q (R x)) (eVec i) (eVec j) (eVec l) =
        ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
          Tq a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c := by
    intro i j l
    have hcomp : polar3 (fun x => q (R x)) (eVec i) (eVec j) (eVec l) =
        polar3 q (R (eVec i)) (R (eVec j)) (R (eVec l)) := by
      simp [polar3, map_add, map_zero]
    rw [hcomp, hTq]
  have hstep1 : ∀ (i j : Fin 6),
      ∑ l : Fin 6,
        polar3 (fun x => p (R x)) (eVec i) (eVec j) (eVec l) *
          polar3 (fun x => q (R x)) (eVec i) (eVec j) (eVec l) =
      ∑ c : Fin 6,
        (∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
        (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c * R (eVec i) a' * R (eVec j) b') := by
    intro i j
    have hlhs : ∀ l : Fin 6,
        polar3 (fun x => p (R x)) (eVec i) (eVec j) (eVec l) *
          polar3 (fun x => q (R x)) (eVec i) (eVec j) (eVec l) =
        ∑ c : Fin 6, ∑ c' : Fin 6,
          ((∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
           (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c' * R (eVec i) a' * R (eVec j) b')) *
          (R (eVec l) c * R (eVec l) c') := by
      intro l
      rw [hpol_p, hpol_q]
      have hswap : ∀ (M : Fin 6 → Fin 6 → Fin 6 → ℝ),
          ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
            M a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c =
          ∑ c : Fin 6,
            (∑ a : Fin 6, ∑ b : Fin 6, M a b c * R (eVec i) a * R (eVec j) b) *
            R (eVec l) c := by
        intro M
        calc
          ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
              M a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c
              = ∑ a : Fin 6, ∑ c : Fin 6, ∑ b : Fin 6,
                  M a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c :=
                𝒜                rfl fun _ _ => 𝒩              
          _ = ∑ c : Fin 6, ∑ a : Fin 6, ∑ b : Fin 6,
                M a b c * R (eVec i) a * R (eVec j) b * R (eVec l) c :=
                𝒩              
          _ = _ := 𝒜                rfl fun c _ => by simp only [𝒳             ]
      rw [hswap Tp, hswap Tq, 𝒳             ]
      refine 𝒜                rfl fun c _ => ?_
      rw [𝒪             ]
      exact 𝒜                rfl fun c' _ => by ring
    simp_rw [hlhs]
    rw [𝒩              ]
    refine 𝒜                rfl fun c _ => ?_
    rw [𝒩              ]
    simp_rw [← 𝒪             , orth_matrix_row_sum]
    simp
  have hstep2 : ∀ i : Fin 6,
      ∑ j : Fin 6, ∑ c : Fin 6,
        (∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
        (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c * R (eVec i) a' * R (eVec j) b') =
      ∑ b : Fin 6, ∑ c : Fin 6,
        (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
        (∑ a' : Fin 6, Tq a' b c * R (eVec i) a') := by
    intro i
    rw [𝒩              ]
    have hmid : ∀ c : Fin 6,
        ∑ j : Fin 6,
          (∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
          (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c * R (eVec i) a' * R (eVec j) b') =
        ∑ b : Fin 6,
          (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
          (∑ a' : Fin 6, Tq a' b c * R (eVec i) a') := by
      intro c
      have hsub : ∀ j : Fin 6,
          (∑ a : Fin 6, ∑ b : Fin 6, Tp a b c * R (eVec i) a * R (eVec j) b) *
          (∑ a' : Fin 6, ∑ b' : Fin 6, Tq a' b' c * R (eVec i) a' * R (eVec j) b') =
          ∑ b : Fin 6, ∑ b' : Fin 6,
            ((∑ a : Fin 6, Tp a b c * R (eVec i) a) *
             (∑ a' : Fin 6, Tq a' b' c * R (eVec i) a')) *
            (R (eVec j) b * R (eVec j) b') := by
        intro j
        have hs : ∀ (M : Fin 6 → Fin 6 → Fin 6 → ℝ),
            ∑ a : Fin 6, ∑ b : Fin 6, M a b c * R (eVec i) a * R (eVec j) b =
            ∑ b : Fin 6, (∑ a : Fin 6, M a b c * R (eVec i) a) * R (eVec j) b := by
          intro M
          rw [𝒩              ]
          exact 𝒜                rfl fun b _ => by simp only [𝒳             ]
        rw [hs Tp, hs Tq, 𝒳             ]
        refine 𝒜                rfl fun b _ => ?_
        rw [𝒪             ]
        exact 𝒜                rfl fun b' _ => by ring
      simp_rw [hsub]
      rw [𝒩              ]
      refine 𝒜                rfl fun b _ => ?_
      rw [𝒩              ]
      simp_rw [← 𝒪             , orth_matrix_row_sum]
      simp
    simp_rw [hmid]
    exact 𝒩              
  simp only [apolar]
  simp_rw [hstep1, hstep2, hTp_e, hTq_e]
  calc
    ∑ i : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
        (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
        (∑ a' : Fin 6, Tq a' b c * R (eVec i) a')
        = ∑ b : Fin 6, ∑ c : Fin 6, ∑ i : Fin 6,
            (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
            (∑ a' : Fin 6, Tq a' b c * R (eVec i) a') := by
          rw [𝒩              ]
          exact 𝒜                rfl fun _ _ => 𝒩              
    _ = ∑ b : Fin 6, ∑ c : Fin 6, ∑ a : Fin 6, Tp a b c * Tq a b c := by
          refine 𝒜                rfl fun b _ => 𝒜                rfl fun c _ => ?_
          have hsub : ∀ i : Fin 6,
              (∑ a : Fin 6, Tp a b c * R (eVec i) a) *
              (∑ a' : Fin 6, Tq a' b c * R (eVec i) a') =
              ∑ a : Fin 6, ∑ a' : Fin 6,
                (Tp a b c * Tq a' b c) * (R (eVec i) a * R (eVec i) a') := by
            intro i
            rw [𝒳             ]
            refine 𝒜                rfl fun a _ => ?_
            rw [𝒪             ]
            exact 𝒜                rfl fun a' _ => by ring
          simp_rw [hsub]
          rw [𝒩              ]
          refine 𝒜                rfl fun a _ => ?_
          rw [𝒩              ]
          simp_rw [← 𝒪             , orth_matrix_row_sum]
          simp
    _ = ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, Tp a b c * Tq a b c := by
          calc
            ∑ b : Fin 6, ∑ c : Fin 6, ∑ a : Fin 6, Tp a b c * Tq a b c
                = ∑ b : Fin 6, ∑ a : Fin 6, ∑ c : Fin 6, Tp a b c * Tq a b c :=
                  𝒜                rfl fun _ _ => 𝒩              
            _ = _ := 𝒩              

private noncomputable def planeRot (r s : Fin 6) (hr : r ≠ s) (τ : ℝ) :
    Euc 6 ≃ₗᵢ[ℝ] Euc 6 := by
  set c : ℝ := (1 - τ ^ 2) / (1 + τ ^ 2)
  set sn : ℝ := 2 * τ / (1 + τ ^ 2)
  have hcs : c ^ 2 + sn ^ 2 = 1 := by
    have hpos : (1 + τ ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [c, sn]; field_simp; ring
  let fwd : Euc 6 →ₗ[ℝ] Euc 6 :=
    { toFun := fun x =>
        x + ((c - 1) * x r - sn * x s) • eVec r + (sn * x r + (c - 1) * x s) • eVec s
      map_add' := fun x y => by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      map_smul' := fun a x => by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  let bwd : Euc 6 →ₗ[ℝ] Euc 6 :=
    { toFun := fun x =>
        x + ((c - 1) * x r + sn * x s) • eVec r + (-sn * x r + (c - 1) * x s) • eVec s
      map_add' := fun x y => by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      map_smul' := fun a x => by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hcoord_f : ∀ (x : Euc 6) (i : Fin 6), fwd x i =
      if i = r then c * x r - sn * x s
      else if i = s then sn * x r + c * x s
      else x i := by
    intro x i
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, eVec_apply]
    by_cases hir : i = r
    · subst hir; simp [hr]; ring
    · by_cases his : i = s
      · subst his; simp [hr.symm]; ring
      · simp [hir, his]
  have hcoord_b : ∀ (x : Euc 6) (i : Fin 6), bwd x i =
      if i = r then c * x r + sn * x s
      else if i = s then -sn * x r + c * x s
      else x i := by
    intro x i
    simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, eVec_apply]
    by_cases hir : i = r
    · subst hir; simp [hr]; ring
    · by_cases his : i = s
      · subst his; simp [hr.symm]; ring
      · simp [hir, his]
  refine
    { toLinearEquiv :=
        { toLinearMap := fwd
          invFun := bwd
          left_inv := fun x => by
            change bwd (fwd x) = x
            ext i
            rw [hcoord_b]
            by_cases hir : i = r
            · rw [if_pos hir, hcoord_f, if_pos rfl, hcoord_f, if_neg hr.symm, if_pos rfl, hir]
              linear_combination x r * hcs
            · by_cases his : i = s
              · rw [if_neg hir, if_pos his, hcoord_f, if_pos rfl, hcoord_f,
                  if_neg hr.symm, if_pos rfl, his]
                linear_combination x s * hcs
              · simp [hir, his, hcoord_f]
          right_inv := fun x => by
            change fwd (bwd x) = x
            ext i
            rw [hcoord_f]
            by_cases hir : i = r
            · rw [if_pos hir, hcoord_b, if_pos rfl, hcoord_b, if_neg hr.symm, if_pos rfl, hir]
              linear_combination x r * hcs
            · by_cases his : i = s
              · rw [if_neg hir, if_pos his, hcoord_b, if_pos rfl, hcoord_b,
                  if_neg hr.symm, if_pos rfl, his]
                linear_combination x s * hcs
              · simp [hir, his, hcoord_b] }
      norm_map' := fun x => by
        have hsq : ∑ i : Fin 6, ‖fwd x i‖ ^ 2 = ∑ i : Fin 6, ‖x i‖ ^ 2 := by
          have hpair : ({r, s} : Finset (Fin 6)) ⊆ 𝒵           := 𝓏                  _
          rw [← 𝓿                hpair, ← 𝓿                hpair]
          have hrest : ∑ i ∈ 𝒵           \ {r, s}, ‖fwd x i‖ ^ 2 =
              ∑ i ∈ 𝒵           \ {r, s}, ‖x i‖ ^ 2 := by
            refine 𝒜                rfl fun i hi => ?_
            simp only [𝔴               , 𝔶                , 𝔳                   ,
              not_or] at hi
            rw [hcoord_f, if_neg hi.2.1, if_neg hi.2.2]
          have htwo : ∑ i ∈ ({r, s} : Finset (Fin 6)), ‖fwd x i‖ ^ 2 =
              ∑ i ∈ ({r, s} : Finset (Fin 6)), ‖x i‖ ^ 2 := by
            rw [𝔃               hr, 𝔃               hr]
            simp only [𝓂               , sq_abs]
            rw [hcoord_f, if_pos rfl, hcoord_f, if_neg hr.symm, if_pos rfl]
            linear_combination (x r ^ 2 + x s ^ 2) * hcs
          rw [hrest, htwo]
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        exact congr_arg 𝒢         hsq }

private lemma apolar_skew_deriv_zero {p : Euc 6 → ℝ} (hp : IsCubicFn p)
    (hdiff : Differentiable ℝ p) (A : Fin 6 → Fin 6 → ℝ)
    (hskew : ∀ i j : Fin 6, A i j + A j i = 0) :
    apolar p (fun x => fderiv ℝ p x (∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j)) =
      0 := by
  have hgen : ∀ r s : Fin 6, r ≠ s →
      apolar p (fun x => fderiv ℝ p x (x r • eVec s - x s • eVec r)) = 0 := by
    intro r s hrs
    have h2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) 0 0 := by
      have hp : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using hp.const_add (1 : ℝ)
    have h2_inv : HasDerivAt (fun τ : ℝ => (1 + τ ^ 2)⁻¹) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hcont : ContinuousAt (fun τ : ℝ => -τ / (1 + τ ^ 2)) 0 :=
        (continuous_neg.continuousAt).div (by fun_prop) (by norm_num)
      have htend : 𝓯              (fun τ : ℝ => -τ / (1 + τ ^ 2)) (nhds 0) (nhds 0) := by
        simpa using hcont.tendsto
      refine (htend.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ0 : τ ≠ 0 := hτ
      have hpos : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
      simp only [zero_add, smul_eq_mul]
      field_simp; ring
    have hc_d : HasDerivAt (fun τ : ℝ => (1 - τ ^ 2) / (1 + τ ^ 2)) 0 0 := by
      have hp : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      have h1 : HasDerivAt (fun τ : ℝ => 1 - τ ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hp
      have hm := h1.fun_mul h2_inv
      have hval : (0 : ℝ) * (1 + (0 : ℝ) ^ 2)⁻¹ + (1 - (0 : ℝ) ^ 2) * 0 = 0 := by norm_num
      rw [hval] at hm
      simpa only [div_eq_mul_inv] using hm
    have hsn_d : HasDerivAt (fun τ : ℝ => 2 * τ / (1 + τ ^ 2)) 2 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => 2 * τ) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      have hm := h1.fun_mul h2_inv
      have hval : (2 : ℝ) * (1 + (0 : ℝ) ^ 2)⁻¹ + 2 * 0 * 0 = 2 := by norm_num
      rw [hval] at hm
      simpa only [div_eq_mul_inv] using hm
    have hrot_d : ∀ x : Euc 6, HasDerivAt (fun τ : ℝ => planeRot r s hrs τ x)
        ((2 : ℝ) • (x r • eVec s - x s • eVec r)) 0 := by
      intro x
      have hd1 : HasDerivAt
          (fun τ : ℝ => (((1 - τ ^ 2) / (1 + τ ^ 2) - 1) * x r -
            (2 * τ / (1 + τ ^ 2)) * x s) • eVec r)
          ((-2 * x s) • eVec r) 0 := by
        have hsc := ((hc_d.sub_const 1).mul_const (x r)).fun_sub (hsn_d.mul_const (x s))
        have hval0 : (0 * x r - 2 * x s : ℝ) = -2 * x s := by ring
        rw [hval0] at hsc
        exact hsc.smul_const (eVec r)
      have hd2 : HasDerivAt
          (fun τ : ℝ => ((2 * τ / (1 + τ ^ 2)) * x r +
            ((1 - τ ^ 2) / (1 + τ ^ 2) - 1) * x s) • eVec s)
          ((2 * x r) • eVec s) 0 := by
        have hsc := (hsn_d.mul_const (x r)).fun_add ((hc_d.sub_const 1).mul_const (x s))
        have hval0 : (2 * x r + 0 * x s : ℝ) = 2 * x r := by ring
        rw [hval0] at hsc
        exact hsc.smul_const (eVec s)
      have hd := ((hasDerivAt_const (0 : ℝ) x).fun_add hd1).fun_add hd2
      have hvec : (0 : Euc 6) + (-2 * x s) • eVec r + (2 * x r) • eVec s =
          (2 : ℝ) • (x r • eVec s - x s • eVec r) := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.zero_apply, smul_eq_mul]; ring
      rw [hvec] at hd
      exact hd
    have hrot0 : ∀ x : Euc 6, planeRot r s hrs 0 x = x := by
      intro x; ext i
      change (x + (((1 - (0 : ℝ) ^ 2) / (1 + 0 ^ 2) - 1) * x r -
          (2 * 0 / (1 + 0 ^ 2)) * x s) • eVec r +
        ((2 * 0 / (1 + 0 ^ 2)) * x r +
          ((1 - 0 ^ 2) / (1 + 0 ^ 2) - 1) * x s) • eVec s) i = x i
      norm_num
    have hp_d : ∀ x : Euc 6, HasDerivAt (fun τ : ℝ => p (planeRot r s hrs τ x))
        (2 * fderiv ℝ p x (x r • eVec s - x s • eVec r)) 0 := by
      intro x
      have hc := (hdiff (planeRot r s hrs 0 x)).hasFDerivAt.comp_hasDerivAt 0 (hrot_d x)
      rw [hrot0 x, map_smul, smul_eq_mul] at hc
      exact hc
    let q : Euc 6 → ℝ := fun x => fderiv ℝ p x (x r • eVec s - x s • eVec r)
    have hpol_d : ∀ i j l : Fin 6,
        HasDerivAt (fun τ : ℝ =>
          polar3 (fun x => p (planeRot r s hrs τ x)) (eVec i) (eVec j) (eVec l))
          (2 * polar3 q (eVec i) (eVec j) (eVec l)) 0 := by
      intro i j l
      have h := (((((((hp_d (eVec i + eVec j + eVec l)).sub (hp_d (eVec i + eVec j))).sub
        (hp_d (eVec i + eVec l))).sub (hp_d (eVec j + eVec l))).add (hp_d (eVec i))).add
        (hp_d (eVec j))).add (hp_d (eVec l))).sub (hp_d 0)
      have hv : 2 * q (eVec i + eVec j + eVec l) - 2 * q (eVec i + eVec j) -
          2 * q (eVec i + eVec l) - 2 * q (eVec j + eVec l) + 2 * q (eVec i) +
          2 * q (eVec j) + 2 * q (eVec l) - 2 * q 0 =
          2 * polar3 q (eVec i) (eVec j) (eVec l) := by simp only [polar3]; ring
      rw [hv] at h
      exact h
    have hap_d : HasDerivAt
        (fun τ : ℝ => apolarNormSq (fun x => p (planeRot r s hrs τ x)))
        (4 * apolar p q) 0 := by
      have hterm : ∀ i j l : Fin 6,
          HasDerivAt
            (fun τ : ℝ =>
              polar3 (fun x => p (planeRot r s hrs τ x)) (eVec i) (eVec j) (eVec l) *
              polar3 (fun x => p (planeRot r s hrs τ x)) (eVec i) (eVec j) (eVec l))
            (4 * (polar3 p (eVec i) (eVec j) (eVec l) *
              polar3 q (eVec i) (eVec j) (eVec l))) 0 := by
        intro i j l
        have hd := (hpol_d i j l).mul (hpol_d i j l)
        have h0 : polar3 (fun x => p (planeRot r s hrs 0 x)) (eVec i) (eVec j) (eVec l) =
            polar3 p (eVec i) (eVec j) (eVec l) := by
          simp only [hrot0]
        rw [h0] at hd
        have hv : 2 * polar3 q (eVec i) (eVec j) (eVec l) *
            polar3 p (eVec i) (eVec j) (eVec l) +
            polar3 p (eVec i) (eVec j) (eVec l) *
            (2 * polar3 q (eVec i) (eVec j) (eVec l)) =
            4 * (polar3 p (eVec i) (eVec j) (eVec l) *
              polar3 q (eVec i) (eVec j) (eVec l)) := by ring
        rw [hv] at hd
        exact hd
      have hsum := HasDerivAt.fun_sum (u := (𝒵           : Finset (Fin 6))) fun i _ =>
        HasDerivAt.fun_sum (u := (𝒵           : Finset (Fin 6))) fun j _ =>
          HasDerivAt.fun_sum (u := (𝒵           : Finset (Fin 6))) fun l _ => hterm i j l
      have hv : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
          4 * (polar3 p (eVec i) (eVec j) (eVec l) *
            polar3 q (eVec i) (eVec j) (eVec l)) = 4 * apolar p q := by
        simp only [apolar, 𝒪             ]
      rw [hv] at hsum
      exact hsum
    have hconst : (fun τ : ℝ => apolarNormSq (fun x => p (planeRot r s hrs τ x))) =
        fun _ => apolarNormSq p := by
      ext τ
      exact apolar_comp_linearIsometryEquiv hp hp (planeRot r s hrs τ)
    have hzero : HasDerivAt
        (fun τ : ℝ => apolarNormSq (fun x => p (planeRot r s hrs τ x))) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 (apolarNormSq p)
    have heq : 4 * apolar p q = 0 := hap_d.unique hzero
    linarith
  have hvec : ∀ x : Euc 6,
      ∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j =
        ∑ i : Fin 6, ∑ j : Fin 6,
          if i = j then (0 : Euc 6)
          else ((A j i / 2) : ℝ) • (x i • eVec j - x j • eVec i) := by
    intro x
    ext m
    simp only [euc_sum_apply, PiLp.smul_apply, smul_eq_mul]
    have hrhs : ∑ i : Fin 6, ∑ j : Fin 6,
        (if i = j then (0 : Euc 6)
         else ((A j i / 2) : ℝ) • (x i • eVec j - x j • eVec i)) m =
        ∑ i : Fin 6, ∑ j : Fin 6,
          ((A j i / 2) * (x i * eVec j m) - (A j i / 2) * (x j * eVec i m)) := by
      refine 𝒜                rfl fun i _ => 𝒜                rfl fun j _ => ?_
      split_ifs with hij
      · subst hij; simp
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hrhs]
    simp only [𝓋                     ]
    have hswap : ∑ i : Fin 6, ∑ j : Fin 6, (A j i / 2) * (x j * eVec i m) =
        ∑ i : Fin 6, ∑ j : Fin 6, -(A j i / 2) * (x i * eVec j m) := by
      rw [𝒩              ]
      refine 𝒜                rfl fun i _ => 𝒜                rfl fun j _ => ?_
      have hs : A i j = -A j i := by linarith [hskew i j]
      rw [hs]; ring
    rw [hswap, ← 𝓋                     ]
    refine 𝒜                rfl fun i _ => ?_
    rw [← 𝓋                     ]
    exact 𝒜                rfl fun j _ => by ring
  have hfn : (fun x : Euc 6 =>
      fderiv ℝ p x (∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j)) =
      fun x => ∑ i : Fin 6, ∑ j : Fin 6,
        if h : i = j then (0 : ℝ)
        else (A j i / 2) * fderiv ℝ p x (x i • eVec j - x j • eVec i) := by
    ext x
    rw [hvec x, map_sum]
    refine 𝒜                rfl fun i _ => ?_
    rw [map_sum]
    refine 𝒜                rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  rw [hfn, apolar_sum_right]
  refine 𝒰                  fun i _ => ?_
  rw [apolar_sum_right]
  refine 𝒰                  fun j _ => ?_
  by_cases hij : i = j
  · simp [hij, apolar, polar3]
  · simp only [dif_neg hij]
    rw [apolar_smul_right, hgen i j hij, mul_zero]

/-! ### Section 4. The complex Hesse pencil on `ℂ³ ≅ ℝ⁶` -/

private noncomputable def omegaC : ℂ :=
  ⟨-(1 / 2 : ℝ), 𝒢         3 / 2⟩

private lemma omegaC_sq : omegaC ^ 2 = star omegaC := by
  have hs3 : 𝒢         3 * 𝒢         3 = 3 := 𝓫                  (by norm_num)
  apply 𝓛          
  · simp only [omegaC, sq, 𝒯             , 𝒦               , 𝒷              ]; linarith
  · simp only [omegaC, sq, 𝒻             , 𝒦               , 𝒸              ]; ring

private lemma omegaC_cubed : omegaC ^ 3 = 1 := by
  have hs3 : 𝒢         3 * 𝒢         3 = 3 := 𝓫                  (by norm_num)
  rw [pow_succ, omegaC_sq]
  apply 𝓛          
  · simp only [omegaC, 𝒦               , 𝒷              , 𝒸              ,
      𝒯             , 𝔄             ]; linarith
  · simp only [omegaC, 𝒦               , 𝒷              , 𝒸              ,
      𝒻             , 𝔅             ]; ring

private lemma omegaC_sum : (1 : ℂ) + omegaC + omegaC ^ 2 = 0 := by
  rw [omegaC_sq]
  apply 𝓛          
  · simp only [omegaC, 𝓘             , 𝔄             , 𝒦               ,
      𝒷              , 𝔀              ]; ring
  · simp only [omegaC, 𝓭             , 𝔅             , 𝒦               ,
      𝒸              , 𝔁              ]; ring

private lemma omegaC_normSq : 𝒞              omegaC = 1 := by
  have hsq3 : 𝒢         3 ^ 2 = 3 := 𝒲            (by norm_num)
  simp only [omegaC, 𝓜                ]
  nlinarith

private lemma omegaC_norm : ‖omegaC‖ = 1 := by
  rw [𝓾               , omegaC_normSq, 𝔾            ]

private lemma omegaC_sub_sq_ne_zero : omegaC - omegaC ^ 2 ≠ 0 := by
  intro h
  have him := congr_arg 𝓬          h
  rw [omegaC_sq] at him
  simp only [omegaC, 𝓦             , 𝒦               , 𝒸              ,
    𝔁              ] at him
  have hpos : (0 : ℝ) < 𝒢         3 := 𝓎.mpr             (by norm_num)
  linarith

private lemma omegaC_pow_mod3 (m : ℕ) : omegaC ^ m = omegaC ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3]
  rw [pow_add, pow_mul, omegaC_cubed, one_pow, one_mul]

private lemma sum_omegaC_pow (p : ℕ) :
    ∑ a : Fin 3, omegaC ^ (p * a.1) = if p % 3 = 0 then (3 : ℂ) else 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one]
  rw [omegaC_pow_mod3 p, omegaC_pow_mod3 (p * 2)]
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have h20 : p * 2 % 3 = 0 := by omega
    rw [if_pos h0, h0, h20]; norm_num
  · have h21 : p * 2 % 3 = 2 := by omega
    rw [if_neg (by omega), h1, h21, pow_one]; exact omegaC_sum
  · have h22 : p * 2 % 3 = 1 := by omega
    rw [if_neg (by omega), h2, h22, pow_one]
    linear_combination omegaC_sum

private noncomputable def toC3 (x : Euc 6) : Fin 3 → ℂ
  | 0 => ⟨x 0, x 1⟩
  | 1 => ⟨x 2, x 3⟩
  | 2 => ⟨x 4, x 5⟩

private noncomputable def fromC3 (z : Fin 3 → ℂ) : Euc 6 :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i =>
    match i with
    | 0 => (z 0).re
    | 1 => (z 0).im
    | 2 => (z 1).re
    | 3 => (z 1).im
    | 4 => (z 2).re
    | 5 => (z 2).im

private lemma toC3_fromC3 (z : Fin 3 → ℂ) : toC3 (fromC3 z) = z := by
  ext j
  fin_cases j <;> apply 𝓛           <;> rfl

private lemma fromC3_toC3 (x : Euc 6) : fromC3 (toC3 x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma normSq_toC3_sum (x : Euc 6) :
    𝒞              (toC3 x 0) + 𝒞              (toC3 x 1) + 𝒞              (toC3 x 2) =
      ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, 𝒲            (𝓀                 fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_six, 𝓂               , sq_abs, toC3, 𝓜                ]
  ring

private lemma norm_fromC3_sq (z : Fin 3 → ℂ) :
    ‖fromC3 z‖ ^ 2 =
      𝒞              (z 0) + 𝒞              (z 1) + 𝒞              (z 2) := by
  rw [← normSq_toC3_sum (fromC3 z), toC3_fromC3]

private noncomputable def omegaRot : Euc 6 ≃ₗᵢ[ℝ] Euc 6 := by
  let fwd : Euc 6 →ₗ[ℝ] Euc 6 :=
    { toFun := fun x => fromC3 fun j => omegaC * toC3 x j
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [fromC3, toC3, omegaC] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [fromC3, toC3, omegaC] <;> ring }
  let bwd : Euc 6 →ₗ[ℝ] Euc 6 :=
    { toFun := fun x => fromC3 fun j => omegaC ^ 2 * toC3 x j
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [fromC3, toC3, omegaC, sq] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [fromC3, toC3, omegaC, sq] <;> ring }
  refine
    { toLinearEquiv :=
        { toLinearMap := fwd
          invFun := bwd
          left_inv := fun x => by
            change fromC3 (fun j => omegaC ^ 2 * toC3 (fromC3 fun l => omegaC * toC3 x l) j) = x
            rw [toC3_fromC3]
            have h : (fun j => omegaC ^ 2 * (omegaC * toC3 x j)) = toC3 x := by
              ext j
              have h3 : omegaC ^ 2 * omegaC = 1 := by
                rw [← omegaC_cubed]; ring
              rw [← mul_assoc, h3, one_mul]
            rw [h, fromC3_toC3]
          right_inv := fun x => by
            change fromC3 (fun j => omegaC * toC3 (fromC3 fun l => omegaC ^ 2 * toC3 x l) j) = x
            rw [toC3_fromC3]
            have h : (fun j => omegaC * (omegaC ^ 2 * toC3 x j)) = toC3 x := by
              ext j
              have h3 : omegaC * omegaC ^ 2 = 1 := by
                rw [← omegaC_cubed]; ring
              rw [← mul_assoc, h3, one_mul]
            rw [h, fromC3_toC3] }
      norm_map' := fun x => by
        have hsq : ‖fwd x‖ ^ 2 = ‖x‖ ^ 2 := by
          change ‖fromC3 (fun j => omegaC * toC3 x j)‖ ^ 2 = ‖x‖ ^ 2
          rw [norm_fromC3_sq]
          simp only [map_mul, omegaC_normSq, one_mul]
          exact normSq_toC3_sum x
        exact eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) hsq }

private lemma toC3_omegaRot (x : Euc 6) :
    toC3 (omegaRot x) = fun j => omegaC * toC3 x j :=
  toC3_fromC3 (fun j => omegaC * toC3 x j)

private lemma omegaRot_sum_zero (x : Euc 6) :
    x + omegaRot x + omegaRot (omegaRot x) = 0 := by
  have h1 : toC3 (omegaRot x) = fun j => omegaC * toC3 x j := toC3_omegaRot x
  have h2 : toC3 (omegaRot (omegaRot x)) = fun j => omegaC ^ 2 * toC3 x j := by
    change toC3 (fromC3 fun j => omegaC * toC3 (omegaRot x) j) = _
    rw [toC3_fromC3, h1]
    ext j; ring
  have hadd : ∀ j : Fin 3,
      toC3 x j + toC3 (omegaRot x) j + toC3 (omegaRot (omegaRot x)) j = 0 := by
    intro j
    rw [h1, h2]
    calc
      toC3 x j + omegaC * toC3 x j + omegaC ^ 2 * toC3 x j
          = (1 + omegaC + omegaC ^ 2) * toC3 x j := by ring
      _ = 0 := by rw [omegaC_sum, zero_mul]
  ext i
  fin_cases i
  · simpa [toC3] using congr_arg 𝓸          (hadd 0)
  · simpa [toC3] using congr_arg 𝓬          (hadd 0)
  · simpa [toC3] using congr_arg 𝓸          (hadd 1)
  · simpa [toC3] using congr_arg 𝓬          (hadd 1)
  · simpa [toC3] using congr_arg 𝓸          (hadd 2)
  · simpa [toC3] using congr_arg 𝓬          (hadd 2)

private noncomputable def hesseP1 : MvPolynomial (Fin 6) ℝ :=
  (𝒥              0 ^ 3 - 𝒶              3 * 𝒥              0 * 𝒥              1 ^ 2) +
  (𝒥              2 ^ 3 - 𝒶              3 * 𝒥              2 * 𝒥              3 ^ 2) +
  (𝒥              4 ^ 3 - 𝒶              3 * 𝒥              4 * 𝒥              5 ^ 2)

private noncomputable def hesseP2 : MvPolynomial (Fin 6) ℝ :=
  𝒥              0 * 𝒥              2 * 𝒥              4 -
  𝒥              0 * 𝒥              3 * 𝒥              5 -
  𝒥              1 * 𝒥              2 * 𝒥              5 -
  𝒥              1 * 𝒥              3 * 𝒥              4

private noncomputable def hesseScale (t : ℝ) : ℝ :=
  3 * 𝒢         3 / 𝒢         (t ^ 2 + 3 * t + 9)

private noncomputable def hessePoly (t : ℝ) : MvPolynomial (Fin 6) ℝ :=
  𝒶              (hesseScale t) * (hesseP1 - 𝒶              t * hesseP2)

private lemma isHomogeneous_X_cube {k : ℕ} (i : Fin k) :
    (𝒥              i ^ 3 : MvPolynomial (Fin k) ℝ).IsHomogeneous 3 := by
  simpa using (𝓊                            ℝ i).pow 3

private lemma isHomogeneous_X_mul3 {k : ℕ} (i j l : Fin k) :
    (𝒥              i * 𝒥              j * 𝒥              l :
      MvPolynomial (Fin k) ℝ).IsHomogeneous 3 :=
  ((𝓊                            ℝ i).mul (𝓊                            ℝ j)).mul
    (𝓊                            ℝ l)

private lemma isHomogeneous_C_mul3 {k : ℕ} (c : ℝ) (i j l : Fin k) :
    (𝒶              c * 𝒥              i * 𝒥              j * 𝒥              l :
      MvPolynomial (Fin k) ℝ).IsHomogeneous 3 := by
  have heq : (𝒶              c * 𝒥              i * 𝒥              j * 𝒥              l :
      MvPolynomial (Fin k) ℝ) =
      𝒶              c * (𝒥              i * 𝒥              j * 𝒥              l) := by
    ring
  rw [heq]
  simpa using (𝓓                            (Fin k) c).mul (isHomogeneous_X_mul3 i j l)

private lemma isHomogeneous_hesseP1 : hesseP1.IsHomogeneous 3 := by
  have hterm : ∀ i j : Fin 6,
      (𝒥              i ^ 3 - 𝒶              3 * 𝒥              i * 𝒥              j ^ 2 :
        MvPolynomial (Fin 6) ℝ).IsHomogeneous 3 := by
    intro i j
    have h2 : 𝒶              (3 : ℝ) * 𝒥              i * 𝒥              j ^ 2 =
        𝒶              3 * 𝒥              i * 𝒥              j * 𝒥              j := by
      ring
    rw [h2]
    exact (isHomogeneous_X_cube i).sub (isHomogeneous_C_mul3 3 i j j)
  exact ((hterm 0 1).add (hterm 2 3)).add (hterm 4 5)

private lemma isHomogeneous_hesseP2 : hesseP2.IsHomogeneous 3 :=
  (((isHomogeneous_X_mul3 0 2 4).sub (isHomogeneous_X_mul3 0 3 5)).sub
    (isHomogeneous_X_mul3 1 2 5)).sub (isHomogeneous_X_mul3 1 3 4)

private lemma isHomogeneous_hessePoly (t : ℝ) : (hessePoly t).IsHomogeneous 3 := by
  have ht : (𝒶              t * hesseP2).IsHomogeneous 3 := by
    simpa using (𝓓                            (Fin 6) t).mul isHomogeneous_hesseP2
  simpa [hessePoly] using (𝓓                            (Fin 6) (hesseScale t)).mul
    (isHomogeneous_hesseP1.sub ht)

private lemma evalEuc_hesseP1 (x : Euc 6) :
    evalEuc hesseP1 x = (toC3 x 0 ^ 3 + toC3 x 1 ^ 3 + toC3 x 2 ^ 3).re := by
  simp only [evalEuc, hesseP1, toC3, map_add, map_sub, map_mul,
    𝓆                  , 𝓌                  , pow_succ, pow_zero, one_mul,
    𝓘             , 𝒯             , 𝒻             ]
  ring

private lemma evalEuc_hesseP2 (x : Euc 6) :
    evalEuc hesseP2 x = (toC3 x 0 * toC3 x 1 * toC3 x 2).re := by
  simp only [evalEuc, hesseP2, toC3, map_sub, map_mul, 𝓆                  ,
    𝒯             , 𝒻             ]
  ring

private lemma evalEuc_hessePoly (t : ℝ) (x : Euc 6) :
    evalEuc (hessePoly t) x = hesseScale t *
      (toC3 x 0 ^ 3 + toC3 x 1 ^ 3 + toC3 x 2 ^ 3 -
        (t : ℂ) * (toC3 x 0 * toC3 x 1 * toC3 x 2)).re := by
  have hp1 := evalEuc_hesseP1 x
  have hp2 := evalEuc_hesseP2 x
  simp only [evalEuc] at hp1 hp2
  simp only [evalEuc, hessePoly, map_mul, map_sub, 𝓌                  , hp1, hp2,
    𝓗             , 𝒯             , 𝓅                , 𝓐                , zero_mul, sub_zero]

private lemma evalEuc_hessePoly_omegaRot (t : ℝ) (x : Euc 6) :
    evalEuc (hessePoly t) (omegaRot x) = evalEuc (hessePoly t) x := by
  rw [evalEuc_hessePoly, evalEuc_hessePoly, toC3_omegaRot]
  congr 2
  have h1 : ∀ z : ℂ, (omegaC * z) ^ 3 = z ^ 3 := fun z => by
    rw [mul_pow, omegaC_cubed, one_mul]
  have h2 : (omegaC * toC3 x 0) * (omegaC * toC3 x 1) * (omegaC * toC3 x 2) =
      toC3 x 0 * toC3 x 1 * toC3 x 2 := by
    calc
      (omegaC * toC3 x 0) * (omegaC * toC3 x 1) * (omegaC * toC3 x 2)
          = omegaC ^ 3 * (toC3 x 0 * toC3 x 1 * toC3 x 2) := by ring
      _ = toC3 x 0 * toC3 x 1 * toC3 x 2 := by rw [omegaC_cubed, one_mul]
  rw [h1, h1, h1, h2]

/-! ### Section 5. Exact sphere bound and 18-point extremal orbit for `hessePoly t` -/

private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h1 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
  have h2 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
  nlinarith

private lemma hesse_factor_normSq_le (z₀ z₁ z₂ : ℂ)
    (hsum : 𝒞              z₀ + 𝒞              z₁ + 𝒞              z₂ = 1) :
    𝒞              (z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3 - 3 * (z₀ * z₁ * z₂)) ≤ 1 := by
  set A : ℂ := z₀ + z₁ + z₂
  set B : ℂ := z₀ + omegaC * z₁ + omegaC ^ 2 * z₂
  set C : ℂ := z₀ + omegaC ^ 2 * z₁ + omegaC * z₂
  have hfac : z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3 - 3 * (z₀ * z₁ * z₂) = A * B * C := by
    have hBC : B * C = z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 - z₀ * z₁ - z₀ * z₂ - z₁ * z₂ := by
      simp only [B, C]
      linear_combination (z₀ * (z₁ + z₂) + (omegaC - 1) * (z₁ ^ 2 + z₂ ^ 2) +
        (1 - omegaC + omegaC ^ 2) * (z₁ * z₂)) * omegaC_sum
    rw [mul_assoc A B C, hBC]
    simp only [A]; ring
  have hunit : 𝒞              A + 𝒞              B + 𝒞              C = 3 := by
    have hs3 : 𝒢         3 * 𝒢         3 = 3 := 𝓫                  (by norm_num)
    have hns : ∀ w : ℂ, 𝒞              w = w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [𝓇                   ]; ring
    simp only [A, B, C, omegaC_sq, hns] at hsum ⊢
    simp only [omegaC, 𝓘             , 𝓭             , 𝒯             , 𝒻             ,
      𝒦               , 𝒷              , 𝒸              ]
    have h3 : 𝒢         3 ^ 2 = 3 := by linarith
    calc
      _ = 3 * (z₀.re ^ 2 + z₀.im ^ 2 + (z₁.re ^ 2 + z₁.im ^ 2) +
            (z₂.re ^ 2 + z₂.im ^ 2)) +
          (𝒢         3 ^ 2 - 3) *
            ((z₁.re ^ 2 + z₁.im ^ 2 + z₂.re ^ 2 + z₂.im ^ 2) / 2 -
              z₁.re * z₂.re - z₁.im * z₂.im) := by ring
      _ = 3 := by rw [hsum, h3]; ring
  rw [hfac, map_mul, map_mul]
  have ham := am_gm_three (𝒿                     A) (𝒿                     B)
    (𝒿                     C)
  rw [hunit] at ham
  linarith

private lemma complex_three_square_ineq (z₀ z₁ z₂ : ℂ) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) :
    -(2 * ((z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3) * star (z₀ * z₁ * z₂)).re) ≤
      𝒞              z₀ ^ 2 * 𝒞              z₁ ^ 2 / 𝒞              z₂ +
      𝒞              z₀ ^ 2 * 𝒞              z₂ ^ 2 / 𝒞              z₁ +
      𝒞              z₁ ^ 2 * 𝒞              z₂ ^ 2 / 𝒞              z₀ := by
  set r₀ : ℝ := ‖z₀‖
  set r₁ : ℝ := ‖z₁‖
  set r₂ : ℝ := ‖z₂‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hz₀
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hz₁
  have hr₂ : 0 < r₂ := norm_pos_iff.mpr hz₂
  set X : ℝ := 𝒞              z₀
  set Y : ℝ := 𝒞              z₁
  set Z : ℝ := 𝒞              z₂
  have hX : X = r₀ ^ 2 := 𝒱                         z₀
  have hY : Y = r₁ ^ 2 := 𝒱                         z₁
  have hZ : Z = r₂ ^ 2 := 𝒱                         z₂
  set P : ℂ := z₀ * z₁ * z₂
  have hPnorm : ‖P‖ = r₀ * r₁ * r₂ := by simp [P, r₀, r₁, r₂]
  have hPpos : 0 < ‖P‖ := by rw [hPnorm]; positivity
  set u : ℂ := P / (‖P‖ : ℂ)
  set v₀ : ℂ := z₀ ^ 3 / ((r₀ ^ 3 : ℝ) : ℂ)
  set v₁ : ℂ := z₁ ^ 3 / ((r₁ ^ 3 : ℝ) : ℂ)
  set v₂ : ℂ := z₂ ^ 3 / ((r₂ ^ 3 : ℝ) : ℂ)
  have hu_ns : 𝒞              u = 1 := by
    rw [𝒱                        ]
    simp [u, hPpos.ne']
  have hv₀_ns : 𝒞              v₀ = 1 := by
    rw [𝒱                        ]
    simp [v₀, r₀, hr₀.ne']
  have hv₁_ns : 𝒞              v₁ = 1 := by
    rw [𝒱                        ]
    simp [v₁, r₁, hr₁.ne']
  have hv₂_ns : 𝒞              v₂ = 1 := by
    rw [𝒱                        ]
    simp [v₂, r₂, hr₂.ne']
  have hu_mul : u * star u = 1 := by
    rw [𝒦               , 𝓍               , hu_ns, 𝓙                 ]
  have hv₂_mul : v₂ * star v₂ = 1 := by
    rw [𝒦               , 𝓍               , hv₂_ns, 𝓙                 ]
  have hv_prod : v₀ * v₁ * v₂ = u ^ 3 := by
    have h0 : ((r₀ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
    have h1 : ((r₁ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have h2 : ((r₂ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
    simp only [v₀, v₁, v₂, u, P, hPnorm, 𝓁                 , 𝓩                 ]
    field_simp
  set α : ℝ := X * Y / r₂
  set β : ℝ := X * Z / r₁
  set γ : ℝ := Y * Z / r₀
  set W₁ : ℂ := (α : ℂ) * u
  set W₂ : ℂ := (β : ℂ) * v₀
  set W₃ : ℂ := (γ : ℂ) * (u ^ 2 * star v₁)
  have hnonneg : 0 ≤ 𝒞              (W₁ + W₂ + W₃) := 𝒿                     _
  have hexp : 𝒞              (W₁ + W₂ + W₃) =
      𝒞              W₁ + 𝒞              W₂ + 𝒞              W₃ +
      2 * (W₁ * star W₂).re + 2 * (W₁ * star W₃).re + 2 * (W₂ * star W₃).re := by
    simp only [𝓇                   , 𝒦               , 𝓘             , 𝓭             ,
      𝒯             , 𝒷              , 𝒸              ]
    ring
  have hW₁ : 𝒞              W₁ = X ^ 2 * Y ^ 2 / Z := by
    simp only [W₁, α, map_mul, 𝓃                    , hu_ns, mul_one, hZ]
    field_simp
  have hW₂ : 𝒞              W₂ = X ^ 2 * Z ^ 2 / Y := by
    simp only [W₂, β, map_mul, 𝓃                    , hv₀_ns, mul_one, hY]
    field_simp
  have hW₃ : 𝒞              W₃ = Y ^ 2 * Z ^ 2 / X := by
    have hst : 𝒞              (star v₁) = 1 := by
      rw [𝒦               , 𝓷                  , hv₁_ns]
    simp only [W₃, γ, map_mul, map_pow, 𝓃                    , hu_ns, hst,
      one_pow, mul_one, hX]
    field_simp
  have hP_eq : P = ((r₀ * r₁ * r₂ : ℝ) : ℂ) * u := by
    simp only [u, hPnorm]
    have hne : ((r₀ * r₁ * r₂ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hz₀_eq : z₀ ^ 3 = ((r₀ ^ 3 : ℝ) : ℂ) * v₀ := by
    simp only [v₀]
    have hne : ((r₀ ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hz₁_eq : z₁ ^ 3 = ((r₁ ^ 3 : ℝ) : ℂ) * v₁ := by
    simp only [v₁]
    have hne : ((r₁ ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hz₂_eq : z₂ ^ 3 = ((r₂ ^ 3 : ℝ) : ℂ) * v₂ := by
    simp only [v₂]
    have hne : ((r₂ ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hab : α * β = r₀ ^ 3 * (r₀ * r₁ * r₂) := by
    simp only [α, β, hX, hY, hZ]; field_simp
  have hag : α * γ = r₁ ^ 3 * (r₀ * r₁ * r₂) := by
    simp only [α, γ, hX, hY, hZ]; field_simp
  have hbg : β * γ = r₂ ^ 3 * (r₀ * r₁ * r₂) := by
    simp only [β, γ, hX, hY, hZ]; field_simp
  have hc12 : (W₁ * star W₂).re = (z₀ ^ 3 * star P).re := by
    have h1 : W₁ * star W₂ = ((α * β : ℝ) : ℂ) * (u * star v₀) := by
      simp only [W₁, W₂, star_mul, 𝒦               , 𝒴                  ,
        𝓁                 ]; ring
    have h2 : z₀ ^ 3 * star P =
        ((r₀ ^ 3 * (r₀ * r₁ * r₂) : ℝ) : ℂ) * (v₀ * star u) := by
      rw [hz₀_eq, hP_eq]
      simp only [star_mul, 𝒦               , 𝒴                  , 𝓁                 ]
      ring
    have hre : (u * star v₀).re = (v₀ * star u).re := by
      simp [𝒯             ]; ring
    have hmul_ofReal : ∀ (a : ℝ) (z : ℂ), ((a : ℂ) * z).re = a * z.re := fun a z => by
      simp [𝒯             ]
    rw [h1, h2, hab, hmul_ofReal, hmul_ofReal, hre]
  have hc13 : (W₁ * star W₃).re = (z₁ ^ 3 * star P).re := by
    have huu : u * star (u ^ 2) = star u := by
      rw [star_pow, sq, ← mul_assoc, hu_mul, one_mul]
    have h1 : W₁ * star W₃ = ((α * γ : ℝ) : ℂ) * (v₁ * star u) := by
      calc
        W₁ * star W₃ = ((α * γ : ℝ) : ℂ) * ((u * star (u ^ 2)) * v₁) := by
          simp only [W₁, W₃, star_mul, star_star, 𝓁                 ]
          rw [𝒦               , 𝒴                  ]; ring
        _ = ((α * γ : ℝ) : ℂ) * (v₁ * star u) := by rw [huu, mul_comm (star u) v₁]
    have h2 : z₁ ^ 3 * star P =
        ((r₁ ^ 3 * (r₀ * r₁ * r₂) : ℝ) : ℂ) * (v₁ * star u) := by
      rw [hz₁_eq, hP_eq]
      simp only [star_mul, 𝒦               , 𝒴                  , 𝓁                 ]
      ring
    rw [h1, h2, hag]
  have hc23 : (W₂ * star W₃).re = (z₂ ^ 3 * star P).re := by
    have hv01 : v₀ * v₁ * star (u ^ 2) = u * star v₂ := by
      calc
        v₀ * v₁ * star (u ^ 2)
            = (v₀ * v₁ * v₂) * star v₂ * star (u ^ 2) := by
              rw [mul_assoc (v₀ * v₁) v₂ (star v₂), hv₂_mul, mul_one]
        _ = u ^ 3 * star (u ^ 2) * star v₂ := by rw [hv_prod]; ring
        _ = u * (u * star u) * (u * star u) * star v₂ := by
              rw [star_pow]; ring
        _ = u * star v₂ := by rw [hu_mul]; ring
    have h1 : W₂ * star W₃ = ((β * γ : ℝ) : ℂ) * (u * star v₂) := by
      calc
        W₂ * star W₃ = ((β * γ : ℝ) : ℂ) * (v₀ * v₁ * star (u ^ 2)) := by
          simp only [W₂, W₃, star_mul, star_star, 𝓁                 ]
          rw [𝒦               , 𝒴                  ]; ring
        _ = ((β * γ : ℝ) : ℂ) * (u * star v₂) := by rw [hv01]
    have h2 : z₂ ^ 3 * star P =
        ((r₂ ^ 3 * (r₀ * r₁ * r₂) : ℝ) : ℂ) * (v₂ * star u) := by
      rw [hz₂_eq, hP_eq]
      simp only [star_mul, 𝒦               , 𝒴                  , 𝓁                 ]
      ring
    have hre : (u * star v₂).re = (v₂ * star u).re := by
      simp [𝒯             ]; ring
    have hmul_ofReal : ∀ (a : ℝ) (z : ℂ), ((a : ℂ) * z).re = a * z.re := fun a z => by
      simp [𝒯             ]
    rw [h1, h2, hbg, hmul_ofReal, hmul_ofReal, hre]
  rw [hexp, hW₁, hW₂, hW₃, hc12, hc13, hc23] at hnonneg
  have hadd : ((z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3) * star P).re =
      (z₀ ^ 3 * star P).re + (z₁ ^ 3 * star P).re + (z₂ ^ 3 * star P).re := by
    simp [add_mul]
  linarith

private lemma isBoundedHomog_hessePoly {t : ℝ} (ht : 30 ≤ t) :
    IsBoundedHomog 3 6 (hessePoly t) := by
  refine ⟨isHomogeneous_hessePoly t, fun x hx => ?_⟩
  set z₀ := toC3 x 0
  set z₁ := toC3 x 1
  set z₂ := toC3 x 2
  set X : ℝ := 𝒞              z₀
  set Y : ℝ := 𝒞              z₁
  set Z : ℝ := 𝒞              z₂
  have hX : 0 ≤ X := 𝒿                     z₀
  have hY : 0 ≤ Y := 𝒿                     z₁
  have hZ : 0 ≤ Z := 𝒿                     z₂
  have hXYZ : X + Y + Z = 1 := by
    simpa [X, Y, Z, z₀, z₁, z₂, hx] using normSq_toC3_sum x
  set S : ℂ := z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3
  set P : ℂ := z₀ * z₁ * z₂
  set D : ℂ := S - 3 * P
  set s : ℝ := t - 3
  have hs : 27 ≤ s := by linarith
  have hD_le : 𝒞              D ≤ 1 := hesse_factor_normSq_le z₀ z₁ z₂ hXYZ
  set r : ℝ := X * Y * Z
  have hr_nn : 0 ≤ r := by positivity
  have hP_ns : 𝒞              P = r := by simp [P, r, X, Y, Z, map_mul]
  have hr_27 : r ≤ 1 / 27 := by
    have ham := am_gm_three hX hY hZ
    rw [hXYZ] at ham
    linarith
  have hmain_33 : 33 * r - 2 * (S * star P).re ≤ 4 / 3 := by
    rcases le_or_gt r (1 / 36) with hr_small | hr_large
    · have hP_norm : ‖P‖ ≤ 1 / 6 := by
        have hsq : ‖P‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
          rw [← 𝒱                        , hP_ns]
          linarith
        exact le_of_sq_le_sq hsq (by norm_num)
      have hrj_le : ∀ w : ℂ, 𝒞              w ≤ 1 → ‖w‖ ^ 3 ≤ 𝒞              w := by
        intro w hw
        rw [𝒱                        ] at hw ⊢
        have hn : ‖w‖ ≤ 1 := le_of_sq_le_sq (by linarith) zero_le_one
        have hnn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
        calc
          ‖w‖ ^ 3 = ‖w‖ ^ 2 * ‖w‖ := by ring
          _ ≤ ‖w‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hn hnn
          _ = ‖w‖ ^ 2 := mul_one _
      have hS_norm : ‖S‖ ≤ 1 := by
        calc
          ‖S‖ ≤ ‖z₀ ^ 3 + z₁ ^ 3‖ + ‖z₂ ^ 3‖ := norm_add_le _ _
          _ ≤ ‖z₀ ^ 3‖ + ‖z₁ ^ 3‖ + ‖z₂ ^ 3‖ := by linarith [norm_add_le (z₀ ^ 3) (z₁ ^ 3)]
          _ = ‖z₀‖ ^ 3 + ‖z₁‖ ^ 3 + ‖z₂‖ ^ 3 := by simp [norm_pow]
          _ ≤ X + Y + Z := by
                have h0 := hrj_le z₀ (by linarith)
                have h1 := hrj_le z₁ (by linarith)
                have h2 := hrj_le z₂ (by linarith)
                linarith
          _ = 1 := hXYZ
      have hre_bound : -(S * star P).re ≤ 1 / 6 := by
        calc
          -(S * star P).re ≤ |(S * star P).re| := neg_le_abs _
          _ ≤ ‖S * star P‖ := 𝓲                      _
          _ = ‖S‖ * ‖P‖ := by rw [norm_mul, norm_star]
          _ ≤ 1 * (1 / 6) := mul_le_mul hS_norm hP_norm (norm_nonneg _) zero_le_one
          _ = 1 / 6 := one_mul _
      linarith
    · have hr_pos : 0 < r := lt_trans (by norm_num) hr_large
      have hX_pos : 0 < X := by
        by_contra h; have h0 : X = 0 := le_antisymm (not_lt.mp h) hX
        simp [r, h0] at hr_pos
      have hY_pos : 0 < Y := by
        by_contra h; have h0 : Y = 0 := le_antisymm (not_lt.mp h) hY
        simp [r, h0] at hr_pos
      have hZ_pos : 0 < Z := by
        by_contra h; have h0 : Z = 0 := le_antisymm (not_lt.mp h) hZ
        simp [r, h0] at hr_pos
      have h3sq := complex_three_square_ineq z₀ z₁ z₂
        (𝓚.mp                  hX_pos) (𝓚.mp                  hY_pos)
        (𝓚.mp                  hZ_pos)
      have hfrac : X ^ 2 * Y ^ 2 / Z + X ^ 2 * Z ^ 2 / Y + Y ^ 2 * Z ^ 2 / X =
          (X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3) / r := by
        have hX0 : X ≠ 0 := hX_pos.ne'
        have hY0 : Y ≠ 0 := hY_pos.ne'
        have hZ0 : Z ≠ 0 := hZ_pos.ne'
        simp only [r]; field_simp
      set q : ℝ := X * Y + Y * Z + Z * X
      have hq_nn : 0 ≤ q := by positivity
      have hq_le : q ≤ 1 / 3 := by
        have hsq : 0 ≤ (X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2 := by positivity
        have hid : (X + Y + Z) ^ 2 - 3 * q =
            ((X - Y) ^ 2 + (Y - Z) ^ 2 + (Z - X) ^ 2) / 2 := by
          simp only [q]; ring
        nlinarith
      have hsym : X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3 =
          q ^ 3 - 3 * q * r + 3 * r ^ 2 := by
        calc
          X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3
              = q ^ 3 - 3 * q * r * (X + Y + Z) + 3 * r ^ 2 := by simp only [q, r]; ring
          _ = q ^ 3 - 3 * q * r + 3 * r ^ 2 := by rw [hXYZ, mul_one]
      have hq_bound : q ^ 3 - 3 * q * r + 3 * r ^ 2 ≤ 1 / 27 - r + 3 * r ^ 2 := by
        have hfac : (1 / 27 - r + 3 * r ^ 2) - (q ^ 3 - 3 * q * r + 3 * r ^ 2) =
            (1 / 3 - q) * (1 / 9 + q / 3 + q ^ 2 - 3 * r) := by ring
        have h1 : 0 ≤ 1 / 3 - q := by linarith
        have h2 : 0 ≤ 1 / 9 + q / 3 + q ^ 2 - 3 * r := by
          have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
          linarith
        have hm : 0 ≤ (1 / 3 - q) * (1 / 9 + q / 3 + q ^ 2 - 3 * r) := mul_nonneg h1 h2
        linarith
      have hpoly : 33 * r ^ 2 + (X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3) ≤
          4 / 3 * r := by
        have hprod : 0 ≤ (1 / 27 - r) * (36 * r - 1) :=
          mul_nonneg (by linarith) (by linarith)
        have hexp : (1 / 27 - r) * (36 * r - 1) =
            (7 / 3) * r - 36 * r ^ 2 - 1 / 27 := by ring
        rw [hsym]
        linarith
      have hdiv : 33 * r + (X ^ 3 * Y ^ 3 + X ^ 3 * Z ^ 3 + Y ^ 3 * Z ^ 3) / r ≤
          4 / 3 := by
        rw [← le_sub_iff_add_le', div_le_iff₀ hr_pos]
        linarith
      rw [hfrac] at h3sq
      linarith
  have hns_total : 𝒞              (S - (t : ℂ) * P) ≤ (t ^ 2 + 3 * t + 9) / 27 := by
    have hsplit : S - (t : ℂ) * P = D - (s : ℂ) * P := by
      simp only [D, s, 𝔥                 , 𝔦                   ]; ring
    have hexp : 𝒞              (D - (s : ℂ) * P) =
        𝒞              D - 2 * s * (D * star P).re + s ^ 2 * r := by
      rw [← hP_ns]
      simp only [𝓇                   , 𝒦               , 𝓗             , 𝓦             ,
        𝒯             , 𝒻             , 𝓅                , 𝓐                ,
        𝒷              , 𝒸              ]
      ring
    have hDP : (D * star P).re = (S * star P).re - 3 * r := by
      have h1 : D * star P = S * star P - 3 * (P * star P) := by simp only [D]; ring
      rw [h1, 𝒦               , 𝓍               , hP_ns]
      simp [𝓗             , 𝒯             ]
    have hdiff : 𝒞              (D - (s : ℂ) * P) - (t ^ 2 + 3 * t + 9) / 27 =
        (𝒞              D - 1) +
          s * ((33 * r - 2 * (S * star P).re - 4 / 3) + (s - 27) * (r - 1 / 27)) := by
      rw [hexp, hDP]
      have ht_eq : t = s + 3 := by simp [s]
      rw [ht_eq]; ring
    have hterm2 : (33 * r - 2 * (S * star P).re - 4 / 3) + (s - 27) * (r - 1 / 27) ≤ 0 := by
      have hmul : (s - 27) * (r - 1 / 27) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hs_mul : s * ((33 * r - 2 * (S * star P).re - 4 / 3) +
        (s - 27) * (r - 1 / 27)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hterm2
    rw [hsplit]
    linarith
  have hden_pos : 0 < t ^ 2 + 3 * t + 9 := by nlinarith
  have hsc_pos : 0 < hesseScale t := by
    simp only [hesseScale]; positivity
  change |evalEuc (hessePoly t) x| ≤ 1
  rw [evalEuc_hessePoly, abs_mul, abs_of_pos hsc_pos]
  have habs_le : |(S - (t : ℂ) * P).re| ≤ 𝒢         ((t ^ 2 + 3 * t + 9) / 27) := by
    calc
      |(S - (t : ℂ) * P).re| ≤ ‖S - (t : ℂ) * P‖ := 𝓲                      _
      _ = 𝒢         (𝒞              (S - (t : ℂ) * P)) := 𝓾                _
      _ ≤ 𝒢         ((t ^ 2 + 3 * t + 9) / 27) := 𝕁                 hns_total
  have hcancel : hesseScale t * 𝒢         ((t ^ 2 + 3 * t + 9) / 27) = 1 := by
    simp only [hesseScale]
    rw [𝕂             hden_pos.le]
    have h27 : 𝒢         27 = 3 * 𝒢         3 := by
      have h1 : (27 : ℝ) = 3 ^ 2 * 3 := by norm_num
      rw [h1, 𝕀             (by norm_num), 𝔐            (by norm_num)]
    rw [h27]
    have hs1 : 𝒢         (t ^ 2 + 3 * t + 9) ≠ 0 := (𝓎.mpr             hden_pos).ne'
    have hs3 : (3 : ℝ) * 𝒢         3 ≠ 0 := by positivity
    field_simp
  calc
    hesseScale t * |(S - (t : ℂ) * P).re|
        ≤ hesseScale t * 𝒢         ((t ^ 2 + 3 * t + 9) / 27) :=
          mul_le_mul_of_nonneg_left habs_le hsc_pos.le
    _ = 1 := hcancel

private lemma exists_unit_cube_root {ζ : ℂ} (hns : 𝒞              ζ = 1)
    (hre : 0 < ζ.re) (him : 0 < ζ.im) :
    ∃ u : ℂ, 𝒞              u = 1 ∧ u ^ 3 = ζ := by
  have hre_lt : ζ.re < 1 := by
    have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      rw [𝓇                   ] at hns; linarith
    have him2 : 0 < ζ.im ^ 2 := sq_pos_of_pos him
    nlinarith
  let poly : ℝ → ℝ := fun c => 4 * c ^ 3 - 3 * c
  have hcont : ContinuousOn poly (Icc (1 / 2 : ℝ) 1) := by fun_prop
  have hmem : ζ.re ∈ Icc (poly (1 / 2)) (poly 1) := by
    simp only [poly]
    constructor <;> linarith
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, hpc⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  have hc_gt : 1 / 2 < c := by
    rcases eq_or_lt_of_le hc_lo with rfl | hlt
    · simp only [poly] at hpc; linarith
    · exact hlt
  have hc_lt : c < 1 := by
    rcases eq_or_lt_of_le hc_hi with rfl | hlt
    · simp only [poly] at hpc; linarith
    · exact hlt
  set s : ℝ := 𝒢         (1 - c ^ 2)
  have hs_pos : 0 < s := 𝓎.mpr             (by nlinarith)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [s, 𝒲            (by nlinarith : 0 ≤ 1 - c ^ 2)]; ring
  let u : ℂ := ⟨c, s⟩
  have hu_ns : 𝒞              u = 1 := by
    simp only [u, 𝓜                ]; linarith
  refine ⟨u, hu_ns, ?_⟩
  have hu3_re : (u ^ 3).re = ζ.re := by
    have h1 : (u ^ 3).re = 4 * c ^ 3 - 3 * c := by
      simp only [u, pow_succ, pow_zero, one_mul, 𝒯             , 𝒻             ]
      linear_combination -3 * c * hcs
    rw [h1]; exact hpc
  have hu3_im_pos : 0 < (u ^ 3).im := by
    have h1 : (u ^ 3).im = s * (4 * c ^ 2 - 1) := by
      simp only [u, pow_succ, pow_zero, one_mul, 𝒯             , 𝒻             ]
      linear_combination -s * hcs
    rw [h1]
    exact mul_pos hs_pos (by nlinarith)
  have hu3_ns : 𝒞              (u ^ 3) = 1 := by rw [map_pow, hu_ns, one_pow]
  have him_sq : (u ^ 3).im ^ 2 = ζ.im ^ 2 := by
    rw [𝓇                   ] at hu3_ns hns
    nlinarith
  have hu3_im : (u ^ 3).im = ζ.im :=
    eq_of_sq_eq_sq hu3_im_pos.le him.le him_sq
  exact 𝓛           hu3_re hu3_im

private noncomputable def orbitPtPlus (u : ℂ) (a b : Fin 3) : Euc 6 :=
  let c : ℕ := (7 - a.1 - b.1) % 3
  fromC3 fun j =>
    match j with
    | 0 => omegaC ^ a.1 * u / (𝒢         3 : ℂ)
    | 1 => omegaC ^ b.1 * u / (𝒢         3 : ℂ)
    | 2 => omegaC ^ c * u / (𝒢         3 : ℂ)

private noncomputable def orbitPtMinus (u : ℂ) (a b : Fin 3) : Euc 6 :=
  let c : ℕ := (8 - a.1 - b.1) % 3
  fromC3 fun j =>
    match j with
    | 0 => omegaC ^ a.1 * star u / (𝒢         3 : ℂ)
    | 1 => omegaC ^ b.1 * star u / (𝒢         3 : ℂ)
    | 2 => omegaC ^ c * star u / (𝒢         3 : ℂ)

private lemma exists_hesse_extremal_orbit {t : ℝ} (ht : 0 < t) :
    ∃ u : ℂ, 𝒞              u = 1 ∧
      (∀ a b : Fin 3, ‖orbitPtPlus u a b‖ = 1 ∧
        evalEuc (hessePoly t) (orbitPtPlus u a b) = 1) ∧
      (∀ a b : Fin 3, ‖orbitPtMinus u a b‖ = 1 ∧
        evalEuc (hessePoly t) (orbitPtMinus u a b) = 1) := by
  have hden_pos : 0 < t ^ 2 + 3 * t + 9 := by nlinarith
  set D : ℝ := 𝒢         (t ^ 2 + 3 * t + 9)
  have hD_pos : 0 < D := 𝓎.mpr             hden_pos
  have hD_sq : D ^ 2 = t ^ 2 + 3 * t + 9 := 𝒲            hden_pos.le
  have hsq3 : 𝒢         3 ^ 2 = 3 := 𝒲            (by norm_num)
  set w : ℂ := 3 - (t : ℂ) * omegaC
  have hw_ns : 𝒞              w = t ^ 2 + 3 * t + 9 := by
    simp only [w, omegaC, 𝓇                   , 𝓗             , 𝓦             ,
      𝒯             , 𝒻             , 𝓅                , 𝓐                ]
    norm_num
    nlinarith
  set ζ : ℂ := star w / (D : ℂ)
  have hζ_ns : 𝒞              ζ = 1 := by
    have hsw : 𝒞              (star w) = t ^ 2 + 3 * t + 9 := by
      rw [𝒦               , 𝓷                  , hw_ns]
    simp only [ζ, map_div₀, 𝓃                    , hsw]
    have hD2 : D * D = t ^ 2 + 3 * t + 9 := by linarith [hD_sq]
    rw [hD2, div_self hden_pos.ne']
  have hζ_re : 0 < ζ.re := by
    have h1 : ζ.re = (3 + t / 2) / D := by
      simp only [ζ, w, omegaC, 𝓒                    , 𝒦               , map_sub,
        map_mul, 𝒴                  , 𝓗             , 𝒯             ,
        𝓅                , 𝓐                , 𝒷              , 𝒸              ]
      norm_num; ring
    rw [h1]; exact div_pos (by linarith) hD_pos
  have hζ_im : 0 < ζ.im := by
    have h1 : ζ.im = t * (𝒢         3 / 2) / D := by
      have h3im : ((3 : ℂ)).im = 0 := rfl
      simp only [ζ, w, omegaC, 𝔩                    , 𝒦               , map_sub,
        map_mul, 𝒴                  , 𝓦             , 𝒻             ,
        𝓅                , 𝓐                , 𝒷              , 𝒸              , h3im]
      ring
    rw [h1]; exact div_pos (by positivity) hD_pos
  obtain ⟨u, hu_ns, hu3⟩ := exists_unit_cube_root hζ_ns hζ_re hζ_im
  have hterm_ns : ∀ (k : ℕ) (v : ℂ), 𝒞              v = 1 →
      𝒞              (omegaC ^ k * v / (𝒢         3 : ℂ)) = 1 / 3 := by
    intro k v hv
    rw [map_div₀, map_mul, map_pow, omegaC_normSq, one_pow, one_mul, hv,
      𝓃                    ]
    have h3 : 𝒢         3 * 𝒢         3 = 3 := by nlinarith
    rw [h3]
  have hs3_pos : (0 : ℝ) < 𝒢         3 := 𝓎.mpr             (by norm_num)
  have hs3_cube : ((𝒢         3 : ℂ)) ^ 3 = ((3 * 𝒢         3 : ℝ) : ℂ) := by
    rw [← 𝓩                 ]
    congr 1
    calc
      𝒢         3 ^ 3 = 𝒢         3 ^ 2 * 𝒢         3 := by ring
      _ = 3 * 𝒢         3 := by rw [hsq3]
  have hw_u3 : (w * u ^ 3).re = D := by
    rw [hu3]
    have h1 : w * (star w / (D : ℂ)) = (((t ^ 2 + 3 * t + 9) / D : ℝ) : ℂ) := by
      rw [← mul_div_assoc, 𝒦               , 𝓍               , hw_ns, 𝔧                 ]
    rw [h1, 𝓅                , ← hD_sq, sq, mul_div_cancel_right₀ D hD_pos.ne']
  refine ⟨u, hu_ns, fun a b => ?_, fun a b => ?_⟩
  · constructor
    · have hsq : ‖orbitPtPlus u a b‖ ^ 2 = 1 := by
        simp only [orbitPtPlus, norm_fromC3_sq, hterm_ns _ u hu_ns]; norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (orbitPtPlus u a b)])
    · rw [evalEuc_hessePoly]
      simp only [orbitPtPlus, toC3_fromC3]
      set c : ℕ := (7 - a.1 - b.1) % 3
      have hmod : (a.1 + b.1 + c) % 3 = 1 := by have := a.2; have := b.2; omega
      have hprod_om : omegaC ^ a.1 * omegaC ^ b.1 * omegaC ^ c = omegaC := by
        rw [← pow_add, ← pow_add, omegaC_pow_mod3, hmod, pow_one]
      have hcube_om : ∀ k : ℕ, (omegaC ^ k) ^ 3 = 1 := fun k => by
        rw [← pow_mul, mul_comm, pow_mul, omegaC_cubed, one_pow]
      have hval : (omegaC ^ a.1 * u / (𝒢         3 : ℂ)) ^ 3 +
          (omegaC ^ b.1 * u / (𝒢         3 : ℂ)) ^ 3 +
          (omegaC ^ c * u / (𝒢         3 : ℂ)) ^ 3 -
          (t : ℂ) * ((omegaC ^ a.1 * u / (𝒢         3 : ℂ)) *
            (omegaC ^ b.1 * u / (𝒢         3 : ℂ)) *
            (omegaC ^ c * u / (𝒢         3 : ℂ))) =
          w * u ^ 3 / ((3 * 𝒢         3 : ℝ) : ℂ) := by
        simp only [div_pow, mul_pow, hcube_om, one_mul]
        have hm : (omegaC ^ a.1 * u / (𝒢         3 : ℂ)) *
            (omegaC ^ b.1 * u / (𝒢         3 : ℂ)) *
            (omegaC ^ c * u / (𝒢         3 : ℂ)) =
            (omegaC ^ a.1 * omegaC ^ b.1 * omegaC ^ c) * u ^ 3 /
              (𝒢         3 : ℂ) ^ 3 := by ring
        rw [hm, hprod_om, hs3_cube]
        simp only [w]; ring
      rw [hval, 𝓒                    , hw_u3]
      simp only [hesseScale, D]
      have h1 : (3 : ℝ) * 𝒢         3 ≠ 0 := by positivity
      have h2 : D ≠ 0 := hD_pos.ne'
      field_simp
  · have hsu_ns : 𝒞              (star u) = 1 := by
      simpa [𝒦               ] using hu_ns
    constructor
    · have hsq : ‖orbitPtMinus u a b‖ ^ 2 = 1 := by
        simp only [orbitPtMinus, norm_fromC3_sq, hterm_ns _ (star u) hsu_ns]; norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [norm_nonneg (orbitPtMinus u a b)])
    · rw [evalEuc_hessePoly]
      simp only [orbitPtMinus, toC3_fromC3]
      set c : ℕ := (8 - a.1 - b.1) % 3
      have hmod : (a.1 + b.1 + c) % 3 = 2 := by have := a.2; have := b.2; omega
      have hprod_om : omegaC ^ a.1 * omegaC ^ b.1 * omegaC ^ c = star omegaC := by
        rw [← pow_add, ← pow_add, omegaC_pow_mod3, hmod, omegaC_sq]
      have hcube_om : ∀ k : ℕ, (omegaC ^ k) ^ 3 = 1 := fun k => by
        rw [← pow_mul, mul_comm, pow_mul, omegaC_cubed, one_pow]
      have hval : (omegaC ^ a.1 * star u / (𝒢         3 : ℂ)) ^ 3 +
          (omegaC ^ b.1 * star u / (𝒢         3 : ℂ)) ^ 3 +
          (omegaC ^ c * star u / (𝒢         3 : ℂ)) ^ 3 -
          (t : ℂ) * ((omegaC ^ a.1 * star u / (𝒢         3 : ℂ)) *
            (omegaC ^ b.1 * star u / (𝒢         3 : ℂ)) *
            (omegaC ^ c * star u / (𝒢         3 : ℂ))) =
          star (w * u ^ 3) / ((3 * 𝒢         3 : ℝ) : ℂ) := by
        simp only [div_pow, mul_pow, hcube_om, one_mul]
        have hm : (omegaC ^ a.1 * star u / (𝒢         3 : ℂ)) *
            (omegaC ^ b.1 * star u / (𝒢         3 : ℂ)) *
            (omegaC ^ c * star u / (𝒢         3 : ℂ)) =
            (omegaC ^ a.1 * omegaC ^ b.1 * omegaC ^ c) * (star u) ^ 3 /
              (𝒢         3 : ℂ) ^ 3 := by ring
        rw [hm, hprod_om, hs3_cube]
        have hsw : star (w * u ^ 3) = (3 - (t : ℂ) * star omegaC) * (star u) ^ 3 := by
          simp only [w, star_mul, star_sub, star_pow, star_ofNat]
          have htc : star (t : ℂ) = (t : ℂ) := by
            rw [𝒦               , 𝒴                  ]
          rw [htc]; ring
        rw [hsw]; ring
      have hre_star : (star (w * u ^ 3)).re = D := by
        rw [𝒦               , 𝒷              , hw_u3]
      rw [hval, 𝓒                    , hre_star]
      simp only [hesseScale, D]
      have h1 : (3 : ℝ) * 𝒢         3 ≠ 0 := by positivity
      have h2 : D ≠ 0 := hD_pos.ne'
      field_simp

/-! ### Section 6. Hermitian vanishing ideal and Stiefel critical-point rigidity -/

private def IsQuadFn (Q : Euc 6 → ℝ) : Prop :=
  ∃ B : Fin 6 → Fin 6 → ℝ, ∀ x : Euc 6, Q x = ∑ i : Fin 6, ∑ j : Fin 6, B i j * x i * x j

private lemma quadFn_complex_decomp {Q : Euc 6 → ℝ} (hQ : IsQuadFn Q) :
    ∃ (a₀ a₁ a₂ : ℝ) (b₀ b₁ b₂ c₀₁ c₁₂ c₀₂ d₀₁ d₁₂ d₀₂ : ℂ),
      ∀ x : Euc 6,
        let z := toC3 x
        Q x = a₀ * 𝒞              (z 0) + a₁ * 𝒞              (z 1) +
          a₂ * 𝒞              (z 2) +
          (b₀ * z 0 ^ 2).re + (b₁ * z 1 ^ 2).re + (b₂ * z 2 ^ 2).re +
          (c₀₁ * (z 0 * star (z 1))).re + (c₁₂ * (z 1 * star (z 2))).re +
          (c₀₂ * (z 0 * star (z 2))).re +
          (d₀₁ * (z 0 * z 1)).re + (d₁₂ * (z 1 * z 2)).re + (d₀₂ * (z 0 * z 2)).re := by
  rcases hQ with ⟨B, hB⟩
  let S : Fin 6 → Fin 6 → ℝ := fun i j => B i j + B j i
  refine ⟨(B 0 0 + B 1 1) / 2, (B 2 2 + B 3 3) / 2, (B 4 4 + B 5 5) / 2,
    ⟨(B 0 0 - B 1 1) / 2, -S 0 1 / 2⟩,
    ⟨(B 2 2 - B 3 3) / 2, -S 2 3 / 2⟩,
    ⟨(B 4 4 - B 5 5) / 2, -S 4 5 / 2⟩,
    ⟨(S 0 2 + S 1 3) / 2, (S 0 3 - S 1 2) / 2⟩,
    ⟨(S 2 4 + S 3 5) / 2, (S 2 5 - S 3 4) / 2⟩,
    ⟨(S 0 4 + S 1 5) / 2, (S 0 5 - S 1 4) / 2⟩,
    ⟨(S 0 2 - S 1 3) / 2, -(S 0 3 + S 1 2) / 2⟩,
    ⟨(S 2 4 - S 3 5) / 2, -(S 2 5 + S 3 4) / 2⟩,
    ⟨(S 0 4 - S 1 5) / 2, -(S 0 5 + S 1 4) / 2⟩,
    fun x => ?_⟩
  rw [hB]
  simp only [Fin.sum_univ_six, S, toC3, 𝓜                , sq, 𝒯             ,
    𝒻             , 𝒦               , 𝒷              , 𝒸              ]
  ring

private lemma fourier_re_grid (m n p q : ℕ) (w : ℂ) :
    ∑ a : Fin 3, ∑ b : Fin 3,
      omegaC ^ (m * a.1 + n * b.1) * (((w * omegaC ^ (p * a.1 + q * b.1)).re : ℝ) : ℂ) =
    (if (m + p) % 3 = 0 ∧ (n + q) % 3 = 0 then (9 / 2 : ℂ) * w else 0) +
    (if (m + 2 * p) % 3 = 0 ∧ (n + 2 * q) % 3 = 0 then (9 / 2 : ℂ) * star w else 0) := by
  have hre : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (z + star z) / 2 := fun z => by
    apply 𝓛           <;> simp
  have hstar_om : ∀ k : ℕ, star (omegaC ^ k) = omegaC ^ (2 * k) := fun k => by
    rw [star_pow, ← omegaC_sq, ← pow_mul]
  have hterm : ∀ a b : Fin 3,
      omegaC ^ (m * a.1 + n * b.1) * (((w * omegaC ^ (p * a.1 + q * b.1)).re : ℝ) : ℂ) =
      (w / 2) * (omegaC ^ ((m + p) * a.1) * omegaC ^ ((n + q) * b.1)) +
      (star w / 2) * (omegaC ^ ((m + 2 * p) * a.1) * omegaC ^ ((n + 2 * q) * b.1)) := by
    intro a b
    rw [hre, star_mul, hstar_om]
    have h1 : omegaC ^ ((m + p) * a.1) * omegaC ^ ((n + q) * b.1) =
        omegaC ^ (m * a.1) * omegaC ^ (n * b.1) *
          (omegaC ^ (p * a.1) * omegaC ^ (q * b.1)) := by
      simp only [← pow_add]; congr 1; ring
    have h2 : omegaC ^ ((m + 2 * p) * a.1) * omegaC ^ ((n + 2 * q) * b.1) =
        omegaC ^ (m * a.1) * omegaC ^ (n * b.1) *
          omegaC ^ (2 * (p * a.1 + q * b.1)) := by
      simp only [← pow_add]; congr 1; ring
    rw [h1, h2, pow_add (a := omegaC) (m := m * a.1), pow_add (a := omegaC) (m := p * a.1)]
    ring
  have hgrid : ∀ r s : ℕ,
      ∑ a : Fin 3, ∑ b : Fin 3, omegaC ^ (r * a.1) * omegaC ^ (s * b.1) =
        if r % 3 = 0 ∧ s % 3 = 0 then (9 : ℂ) else 0 := by
    intro r s
    simp_rw [← 𝒪             , ← 𝒳             , sum_omegaC_pow]
    by_cases hr : r % 3 = 0 <;> by_cases hs : s % 3 = 0 <;> (simp [hr, hs]; try norm_num)
  have hsplit : ∑ a : Fin 3, ∑ b : Fin 3,
      omegaC ^ (m * a.1 + n * b.1) * (((w * omegaC ^ (p * a.1 + q * b.1)).re : ℝ) : ℂ) =
      (w / 2) * (∑ a : Fin 3, ∑ b : Fin 3,
        omegaC ^ ((m + p) * a.1) * omegaC ^ ((n + q) * b.1)) +
      (star w / 2) * (∑ a : Fin 3, ∑ b : Fin 3,
        omegaC ^ ((m + 2 * p) * a.1) * omegaC ^ ((n + 2 * q) * b.1)) := by
    simp_rw [hterm, 𝒬                     , 𝒪             ]
  rw [hsplit, hgrid, hgrid]
  congr 1
  · split_ifs <;> ring
  · split_ifs <;> ring

private lemma quadFn_omegaRot_eq_of_orbit_zero {Q : Euc 6 → ℝ} (hQ : IsQuadFn Q)
    {u : ℂ} (hu : 𝒞              u = 1)
    (hplus : ∀ a b : Fin 3, Q (orbitPtPlus u a b) = 0)
    (hminus : ∀ a b : Fin 3, Q (orbitPtMinus u a b) = 0) :
    ∀ x : Euc 6, Q (omegaRot x) = Q x := by
  obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, c₀₁, c₁₂, c₀₂, d₀₁, d₁₂, d₀₂, hdecomp⟩ :=
    quadFn_complex_decomp hQ
  have hu_ne : u ≠ 0 := 𝓚.mp                  (by linarith)
  have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
  have hsu2_ne : (star u) ^ 2 ≠ 0 := pow_ne_zero 2 (star_ne_zero.mpr hu_ne)
  have hsq3 : 𝒢         3 ^ 2 = 3 := 𝒲            (by norm_num)
  have hcs3 : ((𝒢         3 : ℂ)) ^ 2 = 3 := by
    rw [← 𝓩                 , hsq3]; norm_num
  have hgrid_eval : ∀ (k : ℕ) (v : ℂ), 𝒞              v = 1 →
      ∀ a b : Fin 3,
        3 * Q (fromC3 fun j =>
          match j with
          | 0 => omegaC ^ a.1 * v / (𝒢         3 : ℂ)
          | 1 => omegaC ^ b.1 * v / (𝒢         3 : ℂ)
          | 2 => omegaC ^ ((6 + k - a.1 - b.1) % 3) * v / (𝒢         3 : ℂ)) =
        ((a₀ + a₁ + a₂ : ℝ) * omegaC ^ (0 * a.1 + 0 * b.1)).re +
        ((b₀ * v ^ 2 + d₁₂ * omegaC ^ k * v ^ 2) * omegaC ^ (2 * a.1 + 0 * b.1)).re +
        ((b₁ * v ^ 2 + d₀₂ * omegaC ^ k * v ^ 2) * omegaC ^ (0 * a.1 + 2 * b.1)).re +
        ((b₂ * omegaC ^ (2 * k) * v ^ 2 + d₀₁ * v ^ 2) *
          omegaC ^ (1 * a.1 + 1 * b.1)).re +
        ((c₀₁ + c₁₂ * omegaC ^ (2 * k)) * omegaC ^ (1 * a.1 + 2 * b.1)).re +
        ((c₀₂ * omegaC ^ (2 * k)) * omegaC ^ (2 * a.1 + 1 * b.1)).re := by
    intro k v hv a b
    rw [hdecomp]
    simp only [toC3_fromC3]
    set c : ℕ := (6 + k - a.1 - b.1) % 3
    have ha := a.2; have hb := b.2
    have hns_t : ∀ r : ℕ,
        𝒞              (omegaC ^ r * v / (𝒢         3 : ℂ)) = 1 / 3 := by
      intro r
      rw [map_div₀, map_mul, map_pow, omegaC_normSq, one_pow, one_mul, hv,
        𝓃                    ]
      have h3 : 𝒢         3 * 𝒢         3 = 3 := by nlinarith
      rw [h3]
    have hsq_t : ∀ r : ℕ,
        (omegaC ^ r * v / (𝒢         3 : ℂ)) ^ 2 = (omegaC ^ (2 * r) * v ^ 2) / 3 := by
      intro r; rw [div_pow, mul_pow, ← pow_mul, mul_comm r 2, hcs3]
    have hmul_t : ∀ r s : ℕ,
        (omegaC ^ r * v / (𝒢         3 : ℂ)) * (omegaC ^ s * v / (𝒢         3 : ℂ)) =
        (omegaC ^ (r + s) * v ^ 2) / 3 := by
      intro r s
      calc
        (omegaC ^ r * v / (𝒢         3 : ℂ)) * (omegaC ^ s * v / (𝒢         3 : ℂ))
            = (omegaC ^ r * omegaC ^ s) * v ^ 2 / (𝒢         3 : ℂ) ^ 2 := by ring
        _ = (omegaC ^ (r + s) * v ^ 2) / 3 := by rw [← pow_add, hcs3]
    have hconj_t : ∀ r s : ℕ,
        (omegaC ^ r * v / (𝒢         3 : ℂ)) *
          star (omegaC ^ s * v / (𝒢         3 : ℂ)) =
        omegaC ^ (r + 2 * s) / 3 := by
      intro r s
      have hso : star (omegaC ^ s) = omegaC ^ (2 * s) := by
        rw [star_pow, ← omegaC_sq, ← pow_mul]
      have hvv : v * star v = 1 := by
        rw [𝒦               , 𝓍               , hv, 𝓙                 ]
      have hsr : star (𝒢         3 : ℂ) = (𝒢         3 : ℂ) := 𝒴                   _
      calc
        (omegaC ^ r * v / (𝒢         3 : ℂ)) *
            star (omegaC ^ s * v / (𝒢         3 : ℂ))
            = (omegaC ^ r * omegaC ^ (2 * s)) * (v * star v) /
              (𝒢         3 : ℂ) ^ 2 := by
              rw [star_div₀, star_mul, hso, hsr]; ring
        _ = omegaC ^ (r + 2 * s) / 3 := by rw [← pow_add, hvv, mul_one, hcs3]
    have hc2 : omegaC ^ (2 * c) = omegaC ^ (2 * k) * omegaC ^ (a.1 + b.1) := by
      rw [← pow_add, omegaC_pow_mod3 (2 * c), omegaC_pow_mod3 (2 * k + (a.1 + b.1))]
      congr 1; omega
    have hbc : omegaC ^ (b.1 + c) = omegaC ^ k * omegaC ^ (2 * a.1) := by
      rw [← pow_add, omegaC_pow_mod3 (b.1 + c), omegaC_pow_mod3 (k + 2 * a.1)]
      congr 1; omega
    have hac : omegaC ^ (a.1 + c) = omegaC ^ k * omegaC ^ (2 * b.1) := by
      rw [← pow_add, omegaC_pow_mod3 (a.1 + c), omegaC_pow_mod3 (k + 2 * b.1)]
      congr 1; omega
    have hbc_s : omegaC ^ (b.1 + 2 * c) = omegaC ^ (2 * k) * omegaC ^ (a.1 + 2 * b.1) := by
      rw [← pow_add, omegaC_pow_mod3 (b.1 + 2 * c),
        omegaC_pow_mod3 (2 * k + (a.1 + 2 * b.1))]
      congr 1; omega
    have hac_s : omegaC ^ (a.1 + 2 * c) = omegaC ^ (2 * k) * omegaC ^ (2 * a.1 + b.1) := by
      rw [← pow_add, omegaC_pow_mod3 (a.1 + 2 * c),
        omegaC_pow_mod3 (2 * k + (2 * a.1 + b.1))]
      congr 1; omega
    simp only [hns_t, hsq_t, hmul_t, hconj_t, hc2, hbc, hac, hbc_s, hac_s,
      zero_mul, add_zero, zero_add, one_mul, pow_zero, mul_one, pow_add]
    have hdiv3 : ∀ z w : ℂ, (z * (w / 3)).re = (z * w).re / 3 := fun z w => by
      have h : z * (w / 3) = (z * w) / ((3 : ℝ) : ℂ) := by norm_num; ring
      rw [h, 𝓒                    ]
    simp only [hdiv3, 𝓅                , add_mul]
    simp only [𝓘             , mul_assoc]
    ring
  have hproj : ∀ (k : ℕ) (v : ℂ), 𝒞              v = 1 →
      (∀ a b : Fin 3, Q (fromC3 fun j =>
        match j with
        | 0 => omegaC ^ a.1 * v / (𝒢         3 : ℂ)
        | 1 => omegaC ^ b.1 * v / (𝒢         3 : ℂ)
        | 2 => omegaC ^ ((6 + k - a.1 - b.1) % 3) * v / (𝒢         3 : ℂ)) = 0) →
      (b₀ + d₁₂ * omegaC ^ k) * v ^ 2 = 0 ∧
      (b₁ + d₀₂ * omegaC ^ k) * v ^ 2 = 0 ∧
      (b₂ * omegaC ^ (2 * k) + d₀₁) * v ^ 2 = 0 := by
    intro k v hv hzero
    have hsum : ∀ m n : ℕ,
        ∑ a : Fin 3, ∑ b : Fin 3, omegaC ^ (m * a.1 + n * b.1) *
          ((( ((a₀ + a₁ + a₂ : ℝ) * omegaC ^ (0 * a.1 + 0 * b.1)).re +
              ((b₀ * v ^ 2 + d₁₂ * omegaC ^ k * v ^ 2) *
                omegaC ^ (2 * a.1 + 0 * b.1)).re +
              ((b₁ * v ^ 2 + d₀₂ * omegaC ^ k * v ^ 2) *
                omegaC ^ (0 * a.1 + 2 * b.1)).re +
              ((b₂ * omegaC ^ (2 * k) * v ^ 2 + d₀₁ * v ^ 2) *
                omegaC ^ (1 * a.1 + 1 * b.1)).re +
              ((c₀₁ + c₁₂ * omegaC ^ (2 * k)) * omegaC ^ (1 * a.1 + 2 * b.1)).re +
              ((c₀₂ * omegaC ^ (2 * k)) * omegaC ^ (2 * a.1 + 1 * b.1)).re : ℝ) : ℂ)) =
        0 := by
      intro m n
      refine 𝒰                  fun a _ => 𝒰                  fun b _ => ?_
      rw [← hgrid_eval k v hv a b, hzero a b, mul_zero, 𝔤                  , mul_zero]
    have h10 := hsum 1 0
    have h01 := hsum 0 1
    have h22 := hsum 2 2
    simp only [𝔨                 , mul_add, 𝒬                     , fourier_re_grid]
      at h10 h01 h22
    norm_num at h10 h01 h22
    refine ⟨?_, ?_, ?_⟩
    · have h : (9 / 2 : ℂ) * ((b₀ + d₁₂ * omegaC ^ k) * v ^ 2) = 0 := by
        linear_combination h10
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · have h : (9 / 2 : ℂ) * ((b₁ + d₀₂ * omegaC ^ k) * v ^ 2) = 0 := by
        linear_combination h01
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · have h : (9 / 2 : ℂ) * ((b₂ * omegaC ^ (2 * k) + d₀₁) * v ^ 2) = 0 := by
        linear_combination h22
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hp1 := hproj 1 u hu hplus
  have hp2 := hproj 2 (star u) (by simpa [𝒦               ] using hu) hminus
  have h1p : b₀ + d₁₂ * omegaC = 0 := by
    simpa [pow_one] using (mul_eq_zero.mp hp1.1).resolve_right hu2_ne
  have h1m : b₀ + d₁₂ * omegaC ^ 2 = 0 :=
    (mul_eq_zero.mp hp2.1).resolve_right hsu2_ne
  have hd₁₂ : d₁₂ = 0 := by
    have h : d₁₂ * (omegaC - omegaC ^ 2) = 0 := by linear_combination h1p - h1m
    exact (mul_eq_zero.mp h).resolve_right omegaC_sub_sq_ne_zero
  have hb₀ : b₀ = 0 := by rw [hd₁₂, zero_mul, add_zero] at h1p; exact h1p
  have h2p : b₁ + d₀₂ * omegaC = 0 := by
    simpa [pow_one] using (mul_eq_zero.mp hp1.2.1).resolve_right hu2_ne
  have h2m : b₁ + d₀₂ * omegaC ^ 2 = 0 :=
    (mul_eq_zero.mp hp2.2.1).resolve_right hsu2_ne
  have hd₀₂ : d₀₂ = 0 := by
    have h : d₀₂ * (omegaC - omegaC ^ 2) = 0 := by linear_combination h2p - h2m
    exact (mul_eq_zero.mp h).resolve_right omegaC_sub_sq_ne_zero
  have hb₁ : b₁ = 0 := by rw [hd₀₂, zero_mul, add_zero] at h2p; exact h2p
  have h3p : b₂ * omegaC ^ 2 + d₀₁ = 0 :=
    (mul_eq_zero.mp hp1.2.2).resolve_right hu2_ne
  have h3m : b₂ * omegaC + d₀₁ = 0 := by
    have h4 : omegaC ^ (2 * 2) = omegaC := by rw [omegaC_pow_mod3]; norm_num
    rw [h4] at hp2
    exact (mul_eq_zero.mp hp2.2.2).resolve_right hsu2_ne
  have hb₂ : b₂ = 0 := by
    have h : b₂ * (omegaC - omegaC ^ 2) = 0 := by linear_combination h3m - h3p
    exact (mul_eq_zero.mp h).resolve_right omegaC_sub_sq_ne_zero
  have hd₀₁ : d₀₁ = 0 := by rw [hb₂, zero_mul, zero_add] at h3p; exact h3p
  intro x
  rw [hdecomp (omegaRot x), hdecomp x]
  simp only [hb₀, hb₁, hb₂, hd₀₁, hd₁₂, hd₀₂, zero_mul, 𝔀              , add_zero]
  have hrot : toC3 (omegaRot x) = fun j => omegaC * toC3 x j := toC3_omegaRot x
  have hns_inv : ∀ z : ℂ, 𝒞              (omegaC * z) = 𝒞              z := fun z => by
    rw [map_mul, omegaC_normSq, one_mul]
  have hconj_inv : ∀ z w : ℂ, (omegaC * z) * star (omegaC * w) = z * star w := by
    intro z w
    have hoo : omegaC * star omegaC = 1 := by
      rw [𝒦               , 𝓍               , omegaC_normSq, 𝓙                 ]
    calc
      (omegaC * z) * star (omegaC * w) = (omegaC * star omegaC) * (z * star w) := by
        rw [star_mul]; ring
      _ = z * star w := by rw [hoo, one_mul]
  simp only [hrot, hns_inv, hconj_inv]

private lemma apolar_hesse_mul_omegaInv_zero (t : ℝ) (L : Euc 6 →ₗ[ℝ] ℝ)
    {Q : Euc 6 → ℝ} (hQ : IsQuadFn Q) (hinv : ∀ x : Euc 6, Q (omegaRot x) = Q x) :
    apolar (evalEuc (hessePoly t)) (fun x => L x * Q x) = 0 := by
  have hpf : IsCubicFn (evalEuc (hessePoly t)) :=
    isCubicFn_evalEuc (isHomogeneous_hessePoly t)
  have hcub : IsCubicFn (fun x => L x * Q x) := by
    rcases hQ with ⟨B, hB⟩
    refine ⟨fun i j l => L (eVec i) * B j l, fun x => ?_⟩
    have hLx : L x = ∑ i : Fin 6, x i * L (eVec i) := by
      conv_lhs => rw [← sum_smul_eVec x]
      simp [map_sum, map_smul, smul_eq_mul]
    change L x * Q x = _
    rw [hLx, hB, 𝒳             ]
    refine 𝒜                rfl fun i _ => ?_
    rw [𝒪             ]
    refine 𝒜                rfl fun j _ => ?_
    rw [𝒪             ]
    exact 𝒜                rfl fun l _ => by ring
  have h1 : apolar (evalEuc (hessePoly t)) (fun x => L x * Q x) =
      apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot x) * Q x) := by
    have hc := apolar_comp_linearIsometryEquiv hpf hcub omegaRot
    simp only [evalEuc_hessePoly_omegaRot, hinv] at hc
    exact hc.symm
  have h2 : apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot x) * Q x) =
      apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot (omegaRot x)) * Q x) := by
    have hcub' : IsCubicFn (fun x => L (omegaRot x) * Q x) := by
      let L' : Euc 6 →ₗ[ℝ] ℝ := L.comp omegaRot.toLinearEquiv.toLinearMap
      rcases hQ with ⟨B, hB⟩
      refine ⟨fun i j l => L' (eVec i) * B j l, fun x => ?_⟩
      have hLx : L' x = ∑ i : Fin 6, x i * L' (eVec i) := by
        conv_lhs => rw [← sum_smul_eVec x]
        simp [map_sum, map_smul, smul_eq_mul]
      change L' x * Q x = _
      rw [hLx, hB, 𝒳             ]
      refine 𝒜                rfl fun i _ => ?_
      rw [𝒪             ]
      refine 𝒜                rfl fun j _ => ?_
      rw [𝒪             ]
      exact 𝒜                rfl fun l _ => by ring
    have hc := apolar_comp_linearIsometryEquiv hpf hcub' omegaRot
    simp only [evalEuc_hessePoly_omegaRot, hinv] at hc
    exact hc.symm
  have hsum : apolar (evalEuc (hessePoly t)) (fun x => L x * Q x) +
      apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot x) * Q x) +
      apolar (evalEuc (hessePoly t)) (fun x => L (omegaRot (omegaRot x)) * Q x) = 0 := by
    rw [← apolar_add_right, ← apolar_add_right]
    have hzero : (fun x : Euc 6 =>
        L x * Q x + L (omegaRot x) * Q x + L (omegaRot (omegaRot x)) * Q x) =
        fun _ => 0 := by
      ext x
      have hL : L x + L (omegaRot x) + L (omegaRot (omegaRot x)) = 0 := by
        rw [← map_add, ← map_add, omegaRot_sum_zero, map_zero]
      calc
        L x * Q x + L (omegaRot x) * Q x + L (omegaRot (omegaRot x)) * Q x
            = (L x + L (omegaRot x) + L (omegaRot (omegaRot x))) * Q x := by ring
        _ = 0 := by rw [hL, zero_mul]
    rw [hzero]
    simp [apolar, polar3]
  linarith

private lemma normal_fderiv_zero_at_max {N : ℕ} {F : MvPolynomial (Fin N) ℝ}
    (hF : IsBoundedHomog 3 N F) {v ξ : Euc N} (hv : ‖v‖ = 1) (hFv : evalEuc F v = 1)
    (horth : @inner ℝ (Euc N) _ v ξ = 0) :
    fderiv ℝ (evalEuc F) v ξ = 0 := by
  let φ : ℝ → ℝ := fun s => evalEuc F (v + s • ξ)
  let ψ : ℝ → ℝ := fun s => (1 + s ^ 2 * ‖ξ‖ ^ 2) * 𝒢         (1 + s ^ 2 * ‖ξ‖ ^ 2)
  have hle : ∀ s : ℝ, φ s ≤ ψ s := by
    intro s
    have hnsq : ‖v + s • ξ‖ ^ 2 = 1 + s ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_add_sq_real, hv, one_pow, inner_smul_right, horth, mul_zero, mul_zero,
        add_zero, norm_smul, 𝓂               , mul_pow, sq_abs]
    have hpos : 0 < 1 + s ^ 2 * ‖ξ‖ ^ 2 := by positivity
    have hnorm : ‖v + s • ξ‖ = 𝒢         (1 + s ^ 2 * ‖ξ‖ ^ 2) := by
      rw [← hnsq, 𝔐            (norm_nonneg _)]
    have hn_pos : 0 < ‖v + s • ξ‖ := by rw [hnorm]; exact 𝓎.mpr             hpos
    set w : Euc N := ‖v + s • ξ‖⁻¹ • (v + s • ξ)
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn_pos.ne']
    have hFw : evalEuc F w ≤ 1 := (abs_le.mp (hF.2 w hw)).2
    have hhom : evalEuc F w = ‖v + s • ξ‖⁻¹ ^ 3 * φ s := evalEuc_smul hF.1 _ _
    have hcube : ‖v + s • ξ‖ ^ 3 = ψ s := by
      calc
        ‖v + s • ξ‖ ^ 3 = ‖v + s • ξ‖ ^ 2 * ‖v + s • ξ‖ := by ring
        _ = ψ s := by rw [hnsq, hnorm]
    have hmul := mul_le_mul_of_nonneg_left hFw (pow_nonneg hn_pos.le 3)
    rw [hhom, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn_pos.ne', one_pow,
      one_mul, mul_one, hcube] at hmul
    exact hmul
  have hφ_d : HasDerivAt φ (fderiv ℝ (evalEuc F) v ξ) 0 := by
    have hin : HasDerivAt (fun s : ℝ => v + s • ξ) ξ 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add v
      simpa using h1
    have hF_d : HasFDerivAt (evalEuc F) (fderiv ℝ (evalEuc F) v) (v + (0 : ℝ) • ξ) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_evalEuc F).differentiable (by simp) v).hasFDerivAt
    exact hF_d.comp_hasDerivAt 0 hin
  have hψ_d : HasDerivAt ψ 0 0 := by
    have hq : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖ξ‖ ^ 2) 0 0 := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 * ‖ξ‖ ^ 2)
          (2 * (0 : ℝ) ^ 1 * ‖ξ‖ ^ 2) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖ξ‖ ^ 2)
      have h1 := hp.const_add (1 : ℝ)
      simpa using h1
    have hsq : HasDerivAt (fun s : ℝ => 𝒢         (1 + s ^ 2 * ‖ξ‖ ^ 2)) 0 0 := by
      simpa using hq.sqrt (by norm_num)
    have hm := hq.fun_mul hsq
    have hv0 : (0 : ℝ) * 𝒢         (1 + (0 : ℝ) ^ 2 * ‖ξ‖ ^ 2) +
        (1 + (0 : ℝ) ^ 2 * ‖ξ‖ ^ 2) * 0 = 0 := by norm_num
    rw [hv0] at hm
    exact hm
  have hdiff_d : HasDerivAt (fun s => ψ s - φ s) (-fderiv ℝ (evalEuc F) v ξ) 0 := by
    have hs := hψ_d.fun_sub hφ_d
    rw [zero_sub] at hs
    exact hs
  have hzero_d : -fderiv ℝ (evalEuc F) v ξ = 0 := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdiff_d
    have h0 : ψ 0 - φ 0 = 0 := by simp [ψ, φ, hFv]
    have hseq_pos : 𝓯              (fun n : ℕ => ((n : ℝ) + 1)⁻¹) 𝔏           
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ => one_div _,
         𝓈                           fun _ => 𝓱.mpr                          
           (inv_ne_zero (by positivity))⟩
    have hseq_neg : 𝓯              (fun n : ℕ => -((n : ℝ) + 1)⁻¹) 𝔏           
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by
           have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
             fun _ => one_div _
           simpa using h0.neg,
         𝓈                           fun _ => 𝓱.mpr                          
           (neg_ne_zero.mpr (inv_ne_zero (by positivity)))⟩
    have hge0 : 0 ≤ -fderiv ℝ (evalEuc F) v ξ := ge_of_tendsto (hslope.comp hseq_pos)
      (𝓈                           fun n => by
        dsimp only [𝓹                ]
        simp only [zero_add, smul_eq_mul, h0, sub_zero]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (hle _)))
    have hle0 : -fderiv ℝ (evalEuc F) v ξ ≤ 0 := le_of_tendsto (hslope.comp hseq_neg)
      (𝓈                           fun n => by
        dsimp only [𝓹                ]
        simp only [zero_add, smul_eq_mul, h0, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg
          (inv_nonpos.mpr (neg_nonpos.mpr (by positivity)))
          (sub_nonneg.mpr (hle _)))
    exact le_antisymm hle0 hge0
  linarith

private lemma isQuadFn_fderiv_comp {N : ℕ} {F : MvPolynomial (Fin N) ℝ}
    (hF : F.IsHomogeneous 3) (U : Euc 6 →ₗᵢ[ℝ] Euc N) (ξ : Euc N) :
    IsQuadFn (fun x => fderiv ℝ (evalEuc F) (U x) ξ) := by
  obtain ⟨c, hc⟩ := isCubicForm_of_homog3 hF
  have hfd : ∀ z : Euc N,
      fderiv ℝ (evalEuc F) z ξ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
          c a b d * (ξ a * z b * z d + z a * ξ b * z d + z a * z b * ξ d) := by
    intro z
    have hhas : HasFDerivAt (evalEuc F)
        (∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
          c a b d •
            ((z b * z d) • (EuclideanSpace.proj a : Euc N →L[ℝ] ℝ) +
             (z a * z d) • (EuclideanSpace.proj b : Euc N →L[ℝ] ℝ) +
             (z a * z b) • (EuclideanSpace.proj d : Euc N →L[ℝ] ℝ))) z := by
      have heq : evalEuc F = fun y =>
          ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N, c a b d * (y a * y b * y d) := by
        ext y; rw [hc y]
        exact 𝒜                rfl fun _ _ => 𝒜                rfl fun _ _ =>
          𝒜                rfl fun _ _ => by ring
      rw [heq]
      refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
        HasFDerivAt.fun_sum fun d _ => ?_
      have pa := (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt (x := z)
      have pb := (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt (x := z)
      have pd := (EuclideanSpace.proj (𝕜 := ℝ) d).hasFDerivAt (x := z)
      have hprod := ((pa.mul pb).mul pd).const_mul (c a b d)
      have heq_clm : c a b d •
          ((z b * z d) • (EuclideanSpace.proj a : Euc N →L[ℝ] ℝ) +
           (z a * z d) • (EuclideanSpace.proj b : Euc N →L[ℝ] ℝ) +
           (z a * z b) • (EuclideanSpace.proj d : Euc N →L[ℝ] ℝ)) =
          c a b d •
            ((z a * z b) • (EuclideanSpace.proj d : Euc N →L[ℝ] ℝ) +
              z d • (z a • (EuclideanSpace.proj b : Euc N →L[ℝ] ℝ) +
                z b • (EuclideanSpace.proj a : Euc N →L[ℝ] ℝ))) := by
        ext v
        simp only [smul_apply, add_apply, EuclideanSpace.proj, smul_eq_mul]
        change c a b d * (z b * z d * v a + z a * z d * v b + z a * z b * v d) =
          c a b d * (z a * z b * v d + z d * (z a * v b + z b * v a))
        ring
      rw [heq_clm]
      exact hprod
    rw [hhas.fderiv]
    simp only [sum_apply, smul_apply, add_apply, smul_eq_mul]
    refine 𝒜                rfl fun a _ => 𝒜                rfl fun b _ =>
      𝒜                rfl fun d _ => ?_
    have hpa : ∀ i : Fin N, (EuclideanSpace.proj i : Euc N →L[ℝ] ℝ) ξ = ξ i := fun _ => rfl
    simp only [hpa]; ring
  have hlin : ∀ (a : Fin N) (x : Euc 6), U x a = ∑ i : Fin 6, U (eVec i) a * x i := by
    intro a x
    conv_lhs => rw [← sum_smul_eVec x]
    simp [map_sum, map_smul, mul_comm]
  refine ⟨fun i j => ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
      c a b d * (ξ a * U (eVec i) b * U (eVec j) d +
        U (eVec i) a * ξ b * U (eVec j) d +
        U (eVec i) a * U (eVec j) b * ξ d), fun x => ?_⟩
  change fderiv ℝ (evalEuc F) (U x) ξ = _
  rw [hfd (U x)]
  have hterm : ∀ a b d : Fin N,
      c a b d * (ξ a * U x b * U x d + U x a * ξ b * U x d + U x a * U x b * ξ d) =
      ∑ i : Fin 6, ∑ j : Fin 6,
        (c a b d * (ξ a * U (eVec i) b * U (eVec j) d +
          U (eVec i) a * ξ b * U (eVec j) d +
          U (eVec i) a * U (eVec j) b * ξ d)) * x i * x j := by
    intro a b d
    simp only [hlin a x, hlin b x, hlin d x]
    have hmul2 : ∀ (p q : Fin 6 → ℝ) (r : ℝ),
        r * (∑ i : Fin 6, p i * x i) * (∑ j : Fin 6, q j * x j) =
        ∑ i : Fin 6, ∑ j : Fin 6, r * p i * q j * x i * x j := by
      intro p q r
      calc
        r * (∑ i : Fin 6, p i * x i) * (∑ j : Fin 6, q j * x j)
            = (∑ i : Fin 6, r * (p i * x i)) * (∑ j : Fin 6, q j * x j) :=
              congr_arg (· * ∑ j : Fin 6, q j * x j)
                (𝒪              𝒵           (fun i : Fin 6 => p i * x i) r)
        _ = ∑ i : Fin 6, (r * (p i * x i)) * (∑ j : Fin 6, q j * x j) := by
              rw [𝒳             ]
        _ = ∑ i : Fin 6, ∑ j : Fin 6, r * p i * q j * x i * x j :=
              𝒜                rfl fun i _ => by
                rw [𝒪             ]
                exact 𝒜                rfl fun j _ => by ring
    have h1 := hmul2 (fun i => U (eVec i) b) (fun j => U (eVec j) d) (ξ a)
    have h2 := hmul2 (fun i => U (eVec i) a) (fun j => U (eVec j) d) (ξ b)
    have h3 := hmul2 (fun i => U (eVec i) a) (fun j => U (eVec j) b) (ξ d)
    have h2' : (∑ i : Fin 6, U (eVec i) a * x i) * ξ b *
        (∑ j : Fin 6, U (eVec j) d * x j) =
        ξ b * (∑ i : Fin 6, U (eVec i) a * x i) *
        (∑ j : Fin 6, U (eVec j) d * x j) := by ring
    have h3' : (∑ i : Fin 6, U (eVec i) a * x i) *
        (∑ j : Fin 6, U (eVec j) b * x j) * ξ d =
        ξ d * (∑ i : Fin 6, U (eVec i) a * x i) *
        (∑ j : Fin 6, U (eVec j) b * x j) := by ring
    rw [h2', h3', h1, h2, h3, ← 𝒬                     , ← 𝒬                     ,
      𝒪             ]
    refine 𝒜                rfl fun i _ => ?_
    rw [← 𝒬                     , ← 𝒬                     , 𝒪             ]
    exact 𝒜                rfl fun j _ => by ring
  simp_rw [hterm]
  have hcomm3 : ∀ (M : Fin N → Fin N → Fin N → Fin 6 → Fin 6 → ℝ),
      ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N, ∑ i : Fin 6, ∑ j : Fin 6, M a b d i j =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N, M a b d i j := by
    intro M
    have hs1 : ∀ (K : Fin N → Fin 6 → Fin 6 → ℝ),
        ∑ d : Fin N, ∑ i : Fin 6, ∑ j : Fin 6, K d i j =
        ∑ i : Fin 6, ∑ j : Fin 6, ∑ d : Fin N, K d i j := by
      intro K
      rw [𝒩              ]
      exact 𝒜                rfl fun _ _ => 𝒩              
    simp_rw [hs1]
  rw [hcomm3]
  exact 𝒜                rfl fun i _ => 𝒜                rfl fun j _ => by
    simp only [𝒳             ]

private noncomputable def frameApply {N : ℕ} (M : Fin 6 → Euc N) (x : Euc 6) : Euc N :=
  ∑ i : Fin 6, x i • M i

private noncomputable def stiefelInvariant {N : ℕ} (F : MvPolynomial (Fin N) ℝ)
    (L : Fin 6 → Euc N) : ℝ :=
  apolarNormSq (fun x => evalEuc F (frameApply (gsRaw L) x))

private lemma contDiffOn_stiefelInvariant {N : ℕ} (F : MvPolynomial (Fin N) ℝ) :
    ContDiffOn ℝ ∞ (stiefelInvariant F) (indepFrames 6 N) := by
  have heval : ∀ x : Euc 6,
      ContDiffOn ℝ ∞ (fun L : Fin 6 → Euc N => evalEuc F (frameApply (gsRaw L) x))
        (indepFrames 6 N) := by
    intro x
    have hfr : ContDiffOn ℝ ∞ (fun L : Fin 6 → Euc N => frameApply (gsRaw L) x)
        (indepFrames 6 N) :=
      ContDiffOn.sum fun i _ => (contDiffOn_gsRaw i).const_smul (x i)
    exact (contDiff_evalEuc F).comp_contDiffOn hfr
  have hpol : ∀ u v w : Euc 6,
      ContDiffOn ℝ ∞
        (fun L : Fin 6 → Euc N =>
          polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) u v w)
        (indepFrames 6 N) := fun u v w =>
    (((((((heval (u + v + w)).sub (heval (u + v))).sub (heval (u + w))).sub
      (heval (v + w))).add (heval u)).add (heval v)).add (heval w)).sub (heval 0)
  have hsum : ∀ (s : Finset (Fin 6)),
      ContDiffOn ℝ ∞
        (fun L : Fin 6 → Euc N => ∑ i ∈ s, ∑ j : Fin 6, ∑ l : Fin 6,
          polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l) ^ 2)
        (indepFrames 6 N) := fun s =>
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ContDiffOn.sum fun l _ => (hpol (eVec i) (eVec j) (eVec l)).pow 2
  exact (hsum 𝒵          ).congr fun L _ => by
    simp only [stiefelInvariant, apolarNormSq, apolar, sq]

private lemma fderiv_stiefelInvariant_eq_zero {N : ℕ} {F : MvPolynomial (Fin N) ℝ}
    (hF : IsBoundedHomog 3 N F) {t : ℝ} (ht : 0 < t)
    (U : Euc 6 →ₗᵢ[ℝ] Euc N)
    (hU : ∀ x : Euc 6, evalEuc (hessePoly t) x = evalEuc F (U x)) :
    let L₀ : Fin 6 → Euc N := fun i => U (eVec i)
    L₀ ∈ indepFrames 6 N ∧ stiefelInvariant F L₀ = apolarNormSq (evalEuc (hessePoly t)) ∧
      fderiv ℝ (stiefelInvariant F) L₀ = 0 := by
  intro L₀
  have horth : Orthonormal ℝ L₀ := by
    refine ⟨fun i => ?_, fun {i j} hij => ?_⟩
    · simp [L₀, U.norm_map, eVec]
    · simp [L₀, U.inner_map_map, inner_eVec, hij]
  have hL₀ : L₀ ∈ indepFrames 6 N := horth.linearIndependent
  have hfr_L₀ : ∀ x : Euc 6, frameApply L₀ x = U x := by
    intro x
    simp only [frameApply, L₀, ← map_smul, ← map_sum, sum_smul_eVec]
  have hgs_L₀ : gsRaw L₀ = L₀ := funext fun i => gsRaw_eq_self_of_orthonormal horth i
  have hval : stiefelInvariant F L₀ = apolarNormSq (evalEuc (hessePoly t)) := by
    simp only [stiefelInvariant, hgs_L₀, hfr_L₀, ← hU]
  refine ⟨hL₀, hval, ?_⟩
  ext H
  rw [zero_apply]
  have hnhds : indepFrames 6 N ∈ nhds L₀ := (isOpen_indepFrames 6 N).mem_nhds hL₀
  let V : Fin 6 → Euc N := fun i => fderiv ℝ (fun L => gsRaw L i) L₀ H
  let q : Euc 6 → ℝ := fun x => fderiv ℝ (evalEuc F) (U x) (∑ i : Fin 6, x i • V i)
  have heval_fd : ∀ x : Euc 6,
      HasFDerivAt (fun L : Fin 6 → Euc N => evalEuc F (frameApply (gsRaw L) x))
        ((fderiv ℝ (evalEuc F) (U x)).comp
          (∑ i : Fin 6, x i • fderiv ℝ (fun L => gsRaw L i) L₀)) L₀ := by
    intro x
    have hfr_fd : HasFDerivAt (fun L : Fin 6 → Euc N => frameApply (gsRaw L) x)
        (∑ i : Fin 6, x i • fderiv ℝ (fun L => gsRaw L i) L₀) L₀ :=
      HasFDerivAt.fun_sum fun i _ =>
        (((contDiffOn_gsRaw i).contDiffAt hnhds).differentiableAt
          (by simp)).hasFDerivAt.const_smul (x i)
    have hF_fd : HasFDerivAt (evalEuc F) (fderiv ℝ (evalEuc F) (U x))
        (frameApply (gsRaw L₀) x) := by
      rw [hgs_L₀, hfr_L₀]
      exact ((contDiff_evalEuc F).differentiable (by simp) (U x)).hasFDerivAt
    exact hF_fd.comp L₀ hfr_fd
  have happ_q : ∀ x : Euc 6,
      ((fderiv ℝ (evalEuc F) (U x)).comp
        (∑ i : Fin 6, x i • fderiv ℝ (fun L => gsRaw L i) L₀)) H = q x := by
    intro x
    simp [q, V]
  have hpol_fd : ∀ u v w : Euc 6,
      ∃ T : (Fin 6 → Euc N) →L[ℝ] ℝ,
        HasFDerivAt
          (fun L : Fin 6 → Euc N =>
            polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) u v w) T L₀ ∧
        T H = polar3 q u v w := by
    intro u v w
    refine ⟨_, (((((((heval_fd (u + v + w)).sub (heval_fd (u + v))).sub
      (heval_fd (u + w))).sub (heval_fd (v + w))).add (heval_fd u)).add
      (heval_fd v)).add (heval_fd w)).sub (heval_fd 0), ?_⟩
    simp only [sub_apply, add_apply, happ_q, polar3]
  choose Tpol hTpol hTpol_app using hpol_fd
  have hinv_fd : HasFDerivAt (stiefelInvariant F)
      (∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
        (2 * polar3 (evalEuc (hessePoly t)) (eVec i) (eVec j) (eVec l)) •
          Tpol (eVec i) (eVec j) (eVec l)) L₀ := by
    change HasFDerivAt
      (fun L : Fin 6 → Euc N => ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
        polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l) *
          polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l))
      _ L₀
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      HasFDerivAt.fun_sum fun l _ => ?_
    have hd := (hTpol (eVec i) (eVec j) (eVec l)).pow 2
    have h0 : polar3 (fun x => evalEuc F (frameApply (gsRaw L₀) x))
        (eVec i) (eVec j) (eVec l) =
        polar3 (evalEuc (hessePoly t)) (eVec i) (eVec j) (eVec l) := by
      simp only [hgs_L₀, hfr_L₀, ← hU]
    rw [h0] at hd
    have h1 : HasFDerivAt
        (fun L : Fin 6 → Euc N =>
          polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l) *
            polar3 (fun x => evalEuc F (frameApply (gsRaw L) x)) (eVec i) (eVec j) (eVec l))
        ((2 * polar3 (evalEuc (hessePoly t)) (eVec i) (eVec j) (eVec l)) •
          Tpol (eVec i) (eVec j) (eVec l)) L₀ := by
      simpa only [sq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
        smul_smul] using hd
    exact h1
  rw [hinv_fd.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, hTpol_app]
  have h2ap : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
      2 * polar3 (evalEuc (hessePoly t)) (eVec i) (eVec j) (eVec l) *
        polar3 q (eVec i) (eVec j) (eVec l) =
      2 * apolar (evalEuc (hessePoly t)) q := by
    simp only [apolar, 𝒪             , mul_assoc]
  rw [h2ap]
  let A : Fin 6 → Fin 6 → ℝ := fun j i => @inner ℝ (Euc N) _ (V i) (L₀ j)
  have hskew : ∀ i j : Fin 6, A i j + A j i = 0 := fun i j => by
    have hs := gsRaw_fderiv_skew horth H j i
    simpa [A, V, real_inner_comm] using hs
  let W : Fin 6 → Euc N := fun i => V i - ∑ j : Fin 6, A j i • L₀ j
  have hW_orth : ∀ i j : Fin 6, @inner ℝ (Euc N) _ (W i) (L₀ j) = 0 := by
    intro i j
    simp only [W, inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
    have hsum : ∑ m : Fin 6, A m i * @inner ℝ (Euc N) _ (L₀ m) (L₀ j) = A j i := by
      rw [𝓨                    j]
      · rw [real_inner_self_eq_norm_sq, horth.1 j, one_pow, mul_one]
      · intro m _ hmj; rw [horth.2 hmj, mul_zero]
      · intro h; exact (h (𝒹               _)).elim
    rw [hsum, sub_self]
  let ξ : Fin N → Euc N := fun k =>
    eVec k - ∑ j : Fin 6, @inner ℝ (Euc N) _ (eVec k) (L₀ j) • L₀ j
  have hξ_orth : ∀ (k : Fin N) (x : Euc 6), @inner ℝ (Euc N) _ (U x) (ξ k) = 0 := by
    intro k x
    have hbasis : ∀ m : Fin 6, @inner ℝ (Euc N) _ (L₀ m) (ξ k) = 0 := by
      intro m
      simp only [ξ, inner_sub_right, inner_sum, inner_smul_right]
      have hsum : ∑ j : Fin 6,
          @inner ℝ (Euc N) _ (eVec k) (L₀ j) * @inner ℝ (Euc N) _ (L₀ m) (L₀ j) =
          @inner ℝ (Euc N) _ (L₀ m) (eVec k) := by
        rw [𝓨                    m]
        · rw [real_inner_self_eq_norm_sq, horth.1 m, one_pow, mul_one, real_inner_comm]
        · intro j _ hjm; rw [horth.2 hjm.symm, mul_zero]
        · intro h; exact (h (𝒹               _)).elim
      rw [hsum, sub_self]
    rw [← hfr_L₀ x]
    simp only [frameApply, sum_inner, inner_smul_left, RCLike.conj_to_real, hbasis,
      mul_zero, 𝔫                    ]
  have hW_expand : ∀ i : Fin 6, W i = ∑ k : Fin N, (W i k) • ξ k := by
    intro i
    simp only [ξ, smul_sub, 𝓋                     , sum_smul_eVec]
    have hzero : ∑ k : Fin N, W i k •
        ∑ j : Fin 6, @inner ℝ (Euc N) _ (eVec k) (L₀ j) • L₀ j = 0 := by
      simp_rw [𝓥              ]
      rw [𝒩              ]
      refine 𝒰                  fun j _ => ?_
      have hsc : ∑ k : Fin N, W i k • (@inner ℝ (Euc N) _ (eVec k) (L₀ j) • L₀ j) =
          (@inner ℝ (Euc N) _ (W i) (L₀ j)) • L₀ j := by
        simp_rw [smul_smul, ← 𝔂              ]
        congr 1
        simp [eVec, PiLp.inner_apply, mul_comm]
      rw [hsc, hW_orth i j, zero_smul]
    rw [hzero, sub_zero]
  let ℓ : Fin N → (Euc 6 →ₗ[ℝ] ℝ) := fun k =>
    { toFun := fun x => ∑ i : Fin 6, x i * W i k
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_mul, 𝒬                     ]
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          𝒪             ] }
  let Q : Fin N → Euc 6 → ℝ := fun k x => fderiv ℝ (evalEuc F) (U x) (ξ k)
  have hf_fderiv : ∀ (x v : Euc 6),
      fderiv ℝ (evalEuc (hessePoly t)) x v = fderiv ℝ (evalEuc F) (U x) (U v) := by
    intro x v
    have hd : HasFDerivAt (evalEuc (hessePoly t))
        ((fderiv ℝ (evalEuc F) (U x)).comp U.toContinuousLinearMap) x := by
      have hfeq : evalEuc (hessePoly t) = (evalEuc F) ∘ U.toContinuousLinearMap :=
        funext hU
      rw [hfeq]
      exact ((contDiff_evalEuc F).differentiable (by simp) (U x)).hasFDerivAt.comp x
        U.toContinuousLinearMap.hasFDerivAt
    rw [hd.fderiv]
    rfl
  have hq_split : q = fun x =>
      fderiv ℝ (evalEuc (hessePoly t)) x
        (∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j) +
      ∑ k : Fin N, ℓ k x * Q k x := by
    ext x
    have hV_eq : ∑ i : Fin 6, x i • V i =
        U (∑ i : Fin 6, ∑ j : Fin 6, (A j i * x i) • eVec j) +
        ∑ k : Fin N, (ℓ k x) • ξ k := by
      have hVW : ∀ i : Fin 6, V i = (∑ j : Fin 6, A j i • L₀ j) + W i := fun i => by
        simp [W]
      simp_rw [hVW, smul_add, 𝒬                     ]
      congr 1
      · simp only [L₀, map_sum, map_smul, 𝓥              , smul_smul]
        exact 𝒜                rfl fun i _ => 𝒜                rfl fun j _ =>
          congr_arg (· • U (eVec j)) (mul_comm (x i) (A j i))
      · calc
          ∑ i : Fin 6, x i • W i
              = ∑ i : Fin 6, ∑ k : Fin N, (x i * W i k) • ξ k :=
                𝒜                rfl fun i _ => by
                  conv_lhs => rw [hW_expand i]
                  rw [𝓥              ]
                  exact 𝒜                rfl fun k _ => smul_smul (x i) (W i k) (ξ k)
          _ = ∑ k : Fin N, (ℓ k x) • ξ k := by
                rw [𝒩              ]
                exact 𝒜                rfl fun k _ => (𝔂               ..).symm
    change fderiv ℝ (evalEuc F) (U x) (∑ i : Fin 6, x i • V i) = _
    rw [hV_eq, map_add, ← hf_fderiv]
    refine congr_arg _ ?_
    rw [map_sum]
    exact 𝒜                rfl fun k _ => by rw [map_smul, smul_eq_mul]
  obtain ⟨u, hu_ns, hplus, hminus⟩ := exists_hesse_extremal_orbit ht
  have hQ_inv : ∀ (k : Fin N) (x : Euc 6), Q k (omegaRot x) = Q k x := by
    intro k
    refine quadFn_omegaRot_eq_of_orbit_zero (isQuadFn_fderiv_comp hF.1 U (ξ k))
      hu_ns (fun a b => ?_) (fun a b => ?_)
    · have hp := hplus a b
      exact normal_fderiv_zero_at_max hF
        (by rw [U.norm_map, hp.1]) (by rw [← hU, hp.2]) (hξ_orth k _)
    · have hm := hminus a b
      exact normal_fderiv_zero_at_max hF
        (by rw [U.norm_map, hm.1]) (by rw [← hU, hm.2]) (hξ_orth k _)
  rw [hq_split, apolar_add_right,
    apolar_skew_deriv_zero (isCubicFn_evalEuc (isHomogeneous_hessePoly t))
      ((contDiff_evalEuc (hessePoly t)).differentiable (by simp)) A hskew,
    zero_add, apolar_sum_right,
    𝒰                  fun k _ =>
      apolar_hesse_mul_omegaInv_zero t (ℓ k) (isQuadFn_fderiv_comp hF.1 U (ξ k))
        (hQ_inv k),
    mul_zero]

/-! ### Section 7. Exact apolar norm variation and main non-existence theorem (`n ≥ 6`) -/

private lemma apolarNormSq_hessePoly {t : ℝ} :
    apolarNormSq (evalEuc (hessePoly t)) = 648 * (18 + t ^ 2) / (t ^ 2 + 3 * t + 9) := by
  have hdelta : ∀ (u v : Fin 6), eVec u v = if u = v then (1 : ℝ) else 0 := fun u v => by
    rw [eVec_apply]; by_cases h : u = v <;> simp [h, Ne.symm]
  have hne0 : ∀ {u v : Fin 6}, u ≠ v → eVec u v = 0 := fun h => by
    rw [eVec_apply, if_neg h.symm]
  have heq1 : ∀ (u : Fin 6), eVec u u = 1 := fun u => by rw [eVec_apply, if_pos rfl]
  have hsum_delta : ∀ u : Fin 6, ∑ i : Fin 6, eVec i u = 1 := fun u => by
    simp_rw [hdelta]; simp
  have hsum_sq_pair : ∀ (a b : Fin 6), a ≠ b →
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
        polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 =
        144 := by
    intro a b hab
    have hval : ∀ i j l : Fin 6,
        polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 =
          36 * (eVec i a * eVec j a * eVec l a + eVec i a * eVec j b * eVec l b +
                eVec i b * eVec j a * eVec l b + eVec i b * eVec j b * eVec l a) := by
      intro i j l
      have hsub : polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2)
          (eVec i) (eVec j) (eVec l) =
          polar3 (fun x : Euc 6 => x a * x a * x a) (eVec i) (eVec j) (eVec l) -
          3 * polar3 (fun x : Euc 6 => x a * x b * x b) (eVec i) (eVec j) (eVec l) := by
        simp only [polar3]; ring
      rw [hsub, polar3_monomial, polar3_monomial]
      by_cases hia : i = a
      · rw [hia, heq1 a, hne0 hab]
        by_cases hja : j = a
        · rw [hja, heq1 a, hne0 hab]
          by_cases hla : l = a
          · rw [hla, heq1 a, hne0 hab]; norm_num
          · rw [hne0 hla]
            by_cases hlb : l = b
            · rw [hlb, heq1 b]; norm_num
            · rw [hne0 hlb]; norm_num
        · rw [hne0 hja]
          by_cases hjb : j = b
          · rw [hjb, heq1 b]
            by_cases hla : l = a
            · rw [hla, heq1 a, hne0 hab]; norm_num
            · rw [hne0 hla]
              by_cases hlb : l = b
              · rw [hlb, heq1 b]; norm_num
              · rw [hne0 hlb]; norm_num
          · rw [hne0 hjb]; norm_num
      · rw [hne0 hia]
        by_cases hib : i = b
        · rw [hib, heq1 b]
          by_cases hja : j = a
          · rw [hja, heq1 a, hne0 hab]
            by_cases hlb : l = b
            · rw [hlb, heq1 b, hne0 hab.symm]; norm_num
            · rw [hne0 hlb]; norm_num
          · rw [hne0 hja]
            by_cases hjb : j = b
            · rw [hjb, heq1 b]
              by_cases hla : l = a
              · rw [hla, heq1 a, hne0 hab]; norm_num
              · rw [hne0 hla]; norm_num
            · rw [hne0 hjb]; norm_num
        · rw [hne0 hib]; norm_num
    have hone : ∀ (p q r : Fin 6),
        ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r = 1 :=
      fun p q r => by
        have h1 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r =
            (∑ i : Fin 6, eVec i p) * (∑ j : Fin 6, eVec j q) * (∑ l : Fin 6, eVec l r) := by
          have ha : ∀ i j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r =
              (eVec i p * eVec j q) * (∑ l : Fin 6, eVec l r) := fun _ _ =>
            (𝒪              ..).symm
          have hb : ∀ i : Fin 6, ∑ j : Fin 6, eVec i p * eVec j q =
              eVec i p * (∑ j : Fin 6, eVec j q) := fun _ => (𝒪              ..).symm
          simp_rw [ha, ← 𝒳             , hb, ← 𝒳             ]
        rw [h1, hsum_delta, hsum_delta, hsum_delta]; ring
    simp_rw [hval, ← 𝒪             , 𝒬                     , hone]; norm_num
  have hpair_zero : ∀ (a b i j l : Fin 6),
      (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b) ∨ (l ≠ a ∧ l ≠ b) →
        polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2) (eVec i) (eVec j) (eVec l) = 0 := by
    intro a b i j l hmiss
    have hsub : polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2)
        (eVec i) (eVec j) (eVec l) =
        polar3 (fun x : Euc 6 => x a * x a * x a) (eVec i) (eVec j) (eVec l) -
        3 * polar3 (fun x : Euc 6 => x a * x b * x b) (eVec i) (eVec j) (eVec l) := by
      simp only [polar3]; ring
    rw [hsub, polar3_monomial, polar3_monomial]
    rcases hmiss with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (rw [hne0 h1, hne0 h2]; ring)
  have hap11 : apolar (evalEuc hesseP1) (evalEuc hesseP1) = 432 := by
    have hpt : ∀ i j l : Fin 6,
        polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) *
          polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) =
          polar3 (fun x : Euc 6 => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 +
          polar3 (fun x : Euc 6 => x 2 ^ 3 - 3 * x 2 * x 3 ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 +
          polar3 (fun x : Euc 6 => x 4 ^ 3 - 3 * x 4 * x 5 ^ 2) (eVec i) (eVec j) (eVec l) ^ 2 := by
      intro i j l
      set u0 := polar3 (fun x : Euc 6 => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) (eVec i) (eVec j) (eVec l)
      set u1 := polar3 (fun x : Euc 6 => x 2 ^ 3 - 3 * x 2 * x 3 ^ 2) (eVec i) (eVec j) (eVec l)
      set u2 := polar3 (fun x : Euc 6 => x 4 ^ 3 - 3 * x 4 * x 5 ^ 2) (eVec i) (eVec j) (eVec l)
      have hsp : polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) = u0 + u1 + u2 := by
        simp only [u0, u1, u2, polar3, evalEuc, hesseP1, map_add, map_sub, map_mul, map_pow,
          𝓆                  , 𝓌                  ]; ring
      have h01 : u0 * u1 = 0 := by
        by_cases h : i = 0 ∨ i = 1
        · have hz : u1 = 0 := hpair_zero 2 3 i j l (Or.inl (by rcases h with rfl | rfl <;> omega))
          rw [hz, mul_zero]
        · have hz : u0 = 0 := hpair_zero 0 1 i j l (Or.inl ⟨fun e => h (Or.inl e),
            fun e => h (Or.inr e)⟩)
          rw [hz, zero_mul]
      have h02 : u0 * u2 = 0 := by
        by_cases h : i = 0 ∨ i = 1
        · have hz : u2 = 0 := hpair_zero 4 5 i j l (Or.inl (by rcases h with rfl | rfl <;> omega))
          rw [hz, mul_zero]
        · have hz : u0 = 0 := hpair_zero 0 1 i j l (Or.inl ⟨fun e => h (Or.inl e),
            fun e => h (Or.inr e)⟩)
          rw [hz, zero_mul]
      have h12 : u1 * u2 = 0 := by
        by_cases h : i = 2 ∨ i = 3
        · have hz : u2 = 0 := hpair_zero 4 5 i j l (Or.inl (by rcases h with rfl | rfl <;> omega))
          rw [hz, mul_zero]
        · have hz : u1 = 0 := hpair_zero 2 3 i j l (Or.inl ⟨fun e => h (Or.inl e),
            fun e => h (Or.inr e)⟩)
          rw [hz, zero_mul]
      rw [hsp]
      linear_combination 2 * h01 + 2 * h02 + 2 * h12
    simp_rw [apolar, hpt, 𝒬                     ]
    rw [hsum_sq_pair 0 1 (by omega), hsum_sq_pair 2 3 (by omega), hsum_sq_pair 4 5 (by omega)]
    norm_num
  have hmon_sq : ∀ (a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c → ∀ (i j l : Fin 6),
      polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) ^ 2 =
        polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) := by
    intro a b c hab hac hbc i j l
    have h01 : ∀ (u v : Fin 6), eVec u v = 0 ∨ eVec u v = 1 := fun u v => by
      rw [eVec_apply]; split_ifs with h
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hval : polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 0 ∨
        polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 1 := by
      rw [polar3_monomial]
      by_cases hia : i = a
      · rw [hia, heq1 a, hne0 hab, hne0 hac]
        by_cases hjb : j = b
        · rw [hjb, heq1 b, hne0 hbc]
          rcases h01 l c with h | h <;> rw [h] <;> norm_num
        · rw [hne0 hjb]
          by_cases hjc : j = c
          · rw [hjc, heq1 c]
            rcases h01 l b with h | h <;> rw [h] <;> norm_num
          · rw [hne0 hjc]; norm_num
      · rw [hne0 hia]
        by_cases hib : i = b
        · rw [hib, heq1 b, hne0 hbc]
          by_cases hja : j = a
          · rw [hja, heq1 a, hne0 hac]
            rcases h01 l c with h | h <;> rw [h] <;> norm_num
          · rw [hne0 hja]
            by_cases hjc : j = c
            · rw [hjc, heq1 c]
              rcases h01 l a with h | h <;> rw [h] <;> norm_num
            · rw [hne0 hjc]; norm_num
        · rw [hne0 hib]
          by_cases hic : i = c
          · rw [hic, heq1 c]
            by_cases hja : j = a
            · rw [hja, heq1 a, hne0 hab]
              rcases h01 l b with h | h <;> rw [h] <;> norm_num
            · rw [hne0 hja]
              by_cases hjb : j = b
              · rw [hjb, heq1 b]
                rcases h01 l a with h | h <;> rw [h] <;> norm_num
              · rw [hne0 hjb]; norm_num
          · rw [hne0 hic]; norm_num
    rcases hval with h | h <;> rw [h] <;> norm_num
  have hmon_miss : ∀ (a b c i j l : Fin 6),
      i ≠ a → j ≠ a → l ≠ a →
        polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 0 := by
    intro a b c i j l hi hj hl
    rw [polar3_monomial, hne0 hi, hne0 hj, hne0 hl]; ring
  have hmon_only : ∀ (a b c i j l : Fin 6),
      polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) ≠ 0 →
        (i = a ∨ j = a ∨ l = a) := by
    intro a b c i j l hnz
    by_contra hall
    exact hnz (hmon_miss a b c i j l (fun h => hall (Or.inl h))
      (fun h => hall (Or.inr (Or.inl h))) (fun h => hall (Or.inr (Or.inr h))))
  have hsupp2 : ∀ i j l : Fin 6,
      ¬(i.1 / 2 ≠ j.1 / 2 ∧ i.1 / 2 ≠ l.1 / 2 ∧ j.1 / 2 ≠ l.1 / 2) →
        polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) = 0 := by
    intro i j l hnd
    have hmon0 : ∀ (a b c : Fin 6),
        a.1 / 2 ≠ b.1 / 2 → a.1 / 2 ≠ c.1 / 2 → b.1 / 2 ≠ c.1 / 2 →
          polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 0 := by
      intro a b c hab hac hbc
      have hterm0 : ∀ (u v w : Fin 6),
          u.1 / 2 ≠ v.1 / 2 → u.1 / 2 ≠ w.1 / 2 → v.1 / 2 ≠ w.1 / 2 →
            eVec i u * eVec j v * eVec l w = 0 := by
        intro u v w huv huw hvw
        by_cases h1 : i = u
        · by_cases h2 : j = v
          · by_cases h3 : l = w
            · exfalso; apply hnd; subst h1 h2 h3; exact ⟨huv, huw, hvw⟩
            · rw [hne0 h3, mul_zero]
          · rw [hne0 h2, mul_zero, zero_mul]
        · rw [hne0 h1, zero_mul, zero_mul]
      have hperm : polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) =
          eVec i a * eVec j b * eVec l c + eVec i a * eVec j c * eVec l b +
          eVec i b * eVec j a * eVec l c + eVec i b * eVec j c * eVec l a +
          eVec i c * eVec j a * eVec l b + eVec i c * eVec j b * eVec l a := by
        rw [polar3_monomial]; ring
      rw [hperm, hterm0 a b c hab hac hbc, hterm0 a c b hac hab hbc.symm,
        hterm0 b a c hab.symm hbc hac, hterm0 b c a hbc hab.symm hac.symm,
        hterm0 c a b hac.symm hbc.symm hab, hterm0 c b a hbc.symm hac.symm hab.symm]
      ring
    have hsp : polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) =
        polar3 (fun x : Euc 6 => x 0 * x 2 * x 4) (eVec i) (eVec j) (eVec l) -
        polar3 (fun x : Euc 6 => x 0 * x 3 * x 5) (eVec i) (eVec j) (eVec l) -
        polar3 (fun x : Euc 6 => x 1 * x 2 * x 5) (eVec i) (eVec j) (eVec l) -
        polar3 (fun x : Euc 6 => x 1 * x 3 * x 4) (eVec i) (eVec j) (eVec l) := by
      simp only [polar3, evalEuc, hesseP2, map_sub, map_mul, 𝓆                  ]; ring
    rw [hsp, hmon0 0 2 4 (by norm_num) (by norm_num) (by norm_num),
      hmon0 0 3 5 (by norm_num) (by norm_num) (by norm_num),
      hmon0 1 2 5 (by norm_num) (by norm_num) (by norm_num),
      hmon0 1 3 4 (by norm_num) (by norm_num) (by norm_num)]; ring
  have hap22 : apolar (evalEuc hesseP2) (evalEuc hesseP2) = 24 := by
    have hsum_mon : ∀ (a b c : Fin 6),
        ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
          polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 6 := by
      intro a b c
      have hone : ∀ p q r : Fin 6,
          ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6,
            eVec i p * eVec j q * eVec l r = 1 := fun p q r => by
        have h1 : ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r =
            (∑ i : Fin 6, eVec i p) * (∑ j : Fin 6, eVec j q) * (∑ l : Fin 6, eVec l r) := by
          have ha : ∀ i j : Fin 6, ∑ l : Fin 6, eVec i p * eVec j q * eVec l r =
              (eVec i p * eVec j q) * (∑ l : Fin 6, eVec l r) := fun _ _ =>
            (𝒪              ..).symm
          have hb : ∀ i : Fin 6, ∑ j : Fin 6, eVec i p * eVec j q =
              eVec i p * (∑ j : Fin 6, eVec j q) := fun _ => (𝒪              ..).symm
          simp_rw [ha, ← 𝒳             , hb, ← 𝒳             ]
        rw [h1, hsum_delta, hsum_delta, hsum_delta]; ring
      have hpm : ∀ i j l : Fin 6,
          polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) =
            eVec i a * eVec j b * eVec l c + eVec i a * eVec j c * eVec l b +
            eVec i b * eVec j a * eVec l c + eVec i b * eVec j c * eVec l a +
            eVec i c * eVec j a * eVec l b + eVec i c * eVec j b * eVec l a :=
        fun i j l => by rw [polar3_monomial]; ring
      simp_rw [hpm, 𝒬                     , hone]
      norm_num
    have horth_mon : ∀ (a b c a' b' c' : Fin 6),
        a' ≠ a → a' ≠ b → a' ≠ c → ∀ i j l : Fin 6,
          polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) *
            polar3 (fun x : Euc 6 => x a' * x b' * x c') (eVec i) (eVec j) (eVec l) = 0 := by
      intro a b c a' b' c' h1 h2 h3 i j l
      by_cases hnz : polar3 (fun x : Euc 6 => x a' * x b' * x c') (eVec i) (eVec j) (eVec l) = 0
      · rw [hnz, mul_zero]
      · have hex := hmon_only a' b' c' i j l hnz
        have hz : polar3 (fun x : Euc 6 => x a * x b * x c) (eVec i) (eVec j) (eVec l) = 0 := by
          rw [polar3_monomial]
          rcases hex with rfl | rfl | rfl <;> (rw [hne0 h1, hne0 h2, hne0 h3]; ring)
        rw [hz, zero_mul]
    have hpt : ∀ i j l : Fin 6,
        polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) *
          polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) =
          polar3 (fun x : Euc 6 => x 0 * x 2 * x 4) (eVec i) (eVec j) (eVec l) +
          polar3 (fun x : Euc 6 => x 0 * x 3 * x 5) (eVec i) (eVec j) (eVec l) +
          polar3 (fun x : Euc 6 => x 1 * x 2 * x 5) (eVec i) (eVec j) (eVec l) +
          polar3 (fun x : Euc 6 => x 1 * x 3 * x 4) (eVec i) (eVec j) (eVec l) := by
      intro i j l
      set s1 := polar3 (fun x : Euc 6 => x 0 * x 2 * x 4) (eVec i) (eVec j) (eVec l)
      set s2 := polar3 (fun x : Euc 6 => x 0 * x 3 * x 5) (eVec i) (eVec j) (eVec l)
      set s3 := polar3 (fun x : Euc 6 => x 1 * x 2 * x 5) (eVec i) (eVec j) (eVec l)
      set s4 := polar3 (fun x : Euc 6 => x 1 * x 3 * x 4) (eVec i) (eVec j) (eVec l)
      have hsp : polar3 (evalEuc hesseP2) (eVec i) (eVec j) (eVec l) = s1 - s2 - s3 - s4 := by
        simp only [s1, s2, s3, s4, polar3, evalEuc, hesseP2, map_sub, map_mul,
          𝓆                  ]; ring
      have hq1 : s1 ^ 2 = s1 := hmon_sq 0 2 4 (by omega) (by omega) (by omega) i j l
      have hq2 : s2 ^ 2 = s2 := hmon_sq 0 3 5 (by omega) (by omega) (by omega) i j l
      have hq3 : s3 ^ 2 = s3 := hmon_sq 1 2 5 (by omega) (by omega) (by omega) i j l
      have hq4 : s4 ^ 2 = s4 := hmon_sq 1 3 4 (by omega) (by omega) (by omega) i j l
      have h12 : s1 * s2 = 0 := by
        have h := horth_mon 0 2 4 3 0 5 (by omega) (by omega) (by omega) i j l
        have he : (fun x : Euc 6 => x 3 * x 0 * x 5) = fun x => x 0 * x 3 * x 5 := by
          ext x; ring
        rwa [he] at h
      have h13 : s1 * s3 = 0 := horth_mon 0 2 4 1 2 5 (by omega) (by omega) (by omega) i j l
      have h14 : s1 * s4 = 0 := horth_mon 0 2 4 1 3 4 (by omega) (by omega) (by omega) i j l
      have h23 : s2 * s3 = 0 := horth_mon 0 3 5 1 2 5 (by omega) (by omega) (by omega) i j l
      have h24 : s2 * s4 = 0 := horth_mon 0 3 5 1 3 4 (by omega) (by omega) (by omega) i j l
      have h34 : s3 * s4 = 0 := by
        have h := horth_mon 1 2 5 3 1 4 (by omega) (by omega) (by omega) i j l
        have he : (fun x : Euc 6 => x 3 * x 1 * x 4) = fun x => x 1 * x 3 * x 4 := by
          ext x; ring
        rwa [he] at h
      rw [hsp]
      linear_combination hq1 + hq2 + hq3 + hq4 - 2 * h12 - 2 * h13 - 2 * h14 +
        2 * h23 + 2 * h24 + 2 * h34
    simp_rw [apolar, hpt, 𝒬                     ]
    rw [hsum_mon 0 2 4, hsum_mon 0 3 5, hsum_mon 1 2 5, hsum_mon 1 3 4]
    norm_num
  have hap12 : apolar (evalEuc hesseP1) (evalEuc hesseP2) = 0 := by
    refine 𝒰                  fun i _ => 𝒰                  fun j _ =>
      𝒰                  fun l _ => ?_
    by_cases hdist : i.1 / 2 ≠ j.1 / 2 ∧ i.1 / 2 ≠ l.1 / 2 ∧ j.1 / 2 ≠ l.1 / 2
    · have hp1z : polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) = 0 := by
        have hne_pair : ∀ (a b : Fin 6), a.1 / 2 = b.1 / 2 →
            polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2)
              (eVec i) (eVec j) (eVec l) = 0 := by
          intro a b hab
          have hsub : polar3 (fun x : Euc 6 => x a ^ 3 - 3 * x a * x b ^ 2)
              (eVec i) (eVec j) (eVec l) =
              polar3 (fun x : Euc 6 => x a * x a * x a) (eVec i) (eVec j) (eVec l) -
              3 * polar3 (fun x : Euc 6 => x a * x b * x b) (eVec i) (eVec j) (eVec l) := by
            simp only [polar3]; ring
          have ht0 : ∀ (u v w : Fin 6), u.1 / 2 = v.1 / 2 →
              eVec i u * eVec j v * eVec l w = 0 := fun u v w huv => by
            by_cases h1 : i = u
            · by_cases h2 : j = v
              · exfalso; exact hdist.1 (by rw [h1, h2, huv])
              · rw [hne0 h2, mul_zero, zero_mul]
            · rw [hne0 h1, zero_mul, zero_mul]
          have ht1 : ∀ (u v w : Fin 6), u.1 / 2 = w.1 / 2 →
              eVec i u * eVec j v * eVec l w = 0 := fun u v w huw => by
            by_cases h1 : i = u
            · by_cases h3 : l = w
              · exfalso; exact hdist.2.1 (by rw [h1, h3, huw])
              · rw [hne0 h3, mul_zero]
            · rw [hne0 h1, zero_mul, zero_mul]
          have ht2 : ∀ (u v w : Fin 6), v.1 / 2 = w.1 / 2 →
              eVec i u * eVec j v * eVec l w = 0 := fun u v w hvw => by
            by_cases h2 : j = v
            · by_cases h3 : l = w
              · exfalso; exact hdist.2.2 (by rw [h2, h3, hvw])
              · rw [hne0 h3, mul_zero]
            · rw [hne0 h2, mul_zero, zero_mul]
          have hpm : ∀ (a' b' c' : Fin 6),
              polar3 (fun x : Euc 6 => x a' * x b' * x c') (eVec i) (eVec j) (eVec l) =
                eVec i a' * eVec j b' * eVec l c' + eVec i a' * eVec j c' * eVec l b' +
                eVec i b' * eVec j a' * eVec l c' + eVec i b' * eVec j c' * eVec l a' +
                eVec i c' * eVec j a' * eVec l b' + eVec i c' * eVec j b' * eVec l a' :=
            fun a' b' c' => by rw [polar3_monomial]; ring
          rw [hsub, hpm a a a, hpm a b b, ht0 a a a rfl, ht2 a b b rfl, ht1 b a b rfl,
            ht0 b b a rfl]
          ring
        have hsp : polar3 (evalEuc hesseP1) (eVec i) (eVec j) (eVec l) =
            polar3 (fun x : Euc 6 => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) (eVec i) (eVec j) (eVec l) +
            polar3 (fun x : Euc 6 => x 2 ^ 3 - 3 * x 2 * x 3 ^ 2) (eVec i) (eVec j) (eVec l) +
            polar3 (fun x : Euc 6 => x 4 ^ 3 - 3 * x 4 * x 5 ^ 2) (eVec i) (eVec j) (eVec l) := by
          simp only [polar3, evalEuc, hesseP1, map_add, map_sub, map_mul, map_pow,
            𝓆                  , 𝓌                  ]; ring
        rw [hsp, hne_pair 0 1 (by norm_num), hne_pair 2 3 (by norm_num),
          hne_pair 4 5 (by norm_num)]; ring
      rw [hp1z, zero_mul]
    · rw [hsupp2 i j l hdist, mul_zero]
  have hfn : evalEuc (hessePoly t) =
      fun x => hesseScale t * (evalEuc hesseP1 x + (-t) * evalEuc hesseP2 x) := by
    ext x
    simp only [evalEuc, hessePoly, map_mul, map_sub, 𝓌                  ]; ring
  have hsc_sq : hesseScale t ^ 2 = 27 / (t ^ 2 + 3 * t + 9) := by
    have hden : 0 < t ^ 2 + 3 * t + 9 := by nlinarith
    simp only [hesseScale, div_pow, mul_pow, 𝒲            (by norm_num : (0 : ℝ) ≤ 3),
      𝒲            hden.le]
    norm_num
  have hcomb : apolarNormSq (evalEuc (hessePoly t)) =
      hesseScale t ^ 2 * (apolar (evalEuc hesseP1) (evalEuc hesseP1) +
        (-t) * apolar (evalEuc hesseP1) (evalEuc hesseP2) +
        (-t) * apolar (evalEuc hesseP2) (evalEuc hesseP1) +
        t ^ 2 * apolar (evalEuc hesseP2) (evalEuc hesseP2)) := by
    set f1 : Euc 6 → ℝ := evalEuc hesseP1
    set f2 : Euc 6 → ℝ := fun x => (-t) * evalEuc hesseP2 x
    have h0 := apolar_add_right (fun x => f1 x + f2 x) f1 f2
    have h1 := apolar_add_right f1 f1 f2
    have h2 := apolar_add_right f2 f1 f2
    have hc1 := apolar_comm (fun x => f1 x + f2 x) f1
    have hc2 := apolar_comm (fun x => f1 x + f2 x) f2
    rw [apolarNormSq, hfn, apolar_smul_left, apolar_smul_right, h0, hc1, hc2, h1, h2]
    simp only [f1, f2, apolar_smul_left, apolar_smul_right]
    ring
  rw [hcomb, apolar_comm (evalEuc hesseP2) (evalEuc hesseP1), hap11, hap12, hap22, hsc_sq]
  ring

private lemma not_exists_universal_cubic_six :
    ¬ ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
        IsBoundedHomog 3 N F ∧
        ∀ f : MvPolynomial (Fin 6) ℝ, IsBoundedHomog 3 6 f →
          ∃ U : Euc 6 →ₗᵢ[ℝ] Euc N,
            ∀ x : Euc 6, evalEuc f x = evalEuc F (U x) := by
  rintro ⟨N, F, hF, huniv⟩
  let e : (Fin 6 → Euc N) ≃L[ℝ] Euc (6 * N) := frameEquiv 6 N
  set Ω : Set (Euc (6 * N)) := e.symm ⁻¹' indepFrames 6 N
  have hΩ : IsOpen Ω := (isOpen_indepFrames 6 N).preimage e.symm.continuous
  let g : Euc (6 * N) → ℝ := fun z => stiefelInvariant F (e.symm z)
  have hg : ContDiffOn ℝ ∞ g Ω :=
    (contDiffOn_stiefelInvariant F).comp e.symm.contDiff.contDiffOn (fun _ hz => hz)
  let ι : ℝ → ℝ := fun t => 648 * (18 + t ^ 2) / (t ^ 2 + 3 * t + 9)
  have hsub_crit : ι '' Icc (30 : ℝ) 39 ⊆
      g '' {z : Euc (6 * N) | z ∈ Ω ∧ fderiv ℝ g z = 0} := by
    rintro _ ⟨t, ⟨ht_lo, _⟩, rfl⟩
    obtain ⟨U, hU⟩ := huniv (hessePoly t) (isBoundedHomog_hessePoly ht_lo)
    let L₀ : Fin 6 → Euc N := fun i => U (eVec i)
    obtain ⟨hL₀, hval, hfd0⟩ :=
      fderiv_stiefelInvariant_eq_zero hF (by linarith : (0 : ℝ) < t) U hU
    refine ⟨e L₀, ⟨?_, ?_⟩, ?_⟩
    · change e.symm (e L₀) ∈ indepFrames 6 N
      rw [e.symm_apply_apply]; exact hL₀
    · have hd_st : DifferentiableAt ℝ (stiefelInvariant F) (e.symm (e L₀)) := by
        rw [e.symm_apply_apply]
        exact ((contDiffOn_stiefelInvariant F).contDiffAt
          ((isOpen_indepFrames 6 N).mem_nhds hL₀)).differentiableAt (by simp)
      change fderiv ℝ (stiefelInvariant F ∘ e.symm) (e L₀) = 0
      rw [fderiv_comp (e L₀) hd_st e.symm.differentiableAt, e.symm_apply_apply,
        hfd0, ContinuousLinearMap.zero_comp]
    · change stiefelInvariant F (e.symm (e L₀)) = ι t
      rw [e.symm_apply_apply, hval, apolarNormSq_hessePoly]
  have hι_cont : ContinuousOn ι (Icc (30 : ℝ) 39) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro t ⟨ht, _⟩
    exact (by nlinarith : (0 : ℝ) < t ^ 2 + 3 * t + 9).ne'
  have hι_lt : ι 30 < ι 39 := by
    simp only [ι]; norm_num
  have hIcc : Icc (ι 30) (ι 39) ⊆ ι '' Icc (30 : ℝ) 39 :=
    intermediate_value_Icc (by norm_num) hι_cont
  have hnull : volume (Icc (ι 30) (ι 39)) = 0 :=
    measure_mono_null (hIcc.trans hsub_crit) (morse_sard_real (6 * N) hΩ hg)
  rw [𝔍              ] at hnull
  have hpos : (0 : ENNReal) < 𝓉              (ι 39 - ι 30) :=
    𝔛.mpr                  (by linarith)
  exact hpos.ne' hnull

private lemma not_exists_universal_cubic_ge_six {n : ℕ} (hn : 6 ≤ n) :
    ¬ ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
        IsBoundedHomog 3 N F ∧
        ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
          ∃ U : Euc n →ₗᵢ[ℝ] Euc N,
            ∀ x : Euc n, evalEuc f x = evalEuc F (U x) := by
  rintro ⟨N, F, hF, huniv⟩
  apply not_exists_universal_cubic_six
  refine ⟨N, F, hF, fun f hf => ?_⟩
  let incl : Fin 6 → Fin n := Fin.castLE hn
  let fExt : MvPolynomial (Fin n) ℝ := 𝔔                   incl f
  have hfExt_eval : ∀ y : Euc n,
      evalEuc fExt y = evalEuc f ((WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i => y (incl i)) := by
    intro y
    simp only [fExt, evalEuc, 𝔗                       ]
    rfl
  have hfExt : IsBoundedHomog 3 n fExt := by
    refine ⟨hf.1.rename_isHomogeneous (f := incl), fun y hy => ?_⟩
    change |evalEuc fExt y| ≤ 1
    rw [hfExt_eval y]
    set x : Euc 6 := (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i => y (incl i)
    have hx_le : ‖x‖ ≤ 1 := by
      have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          𝒲            (𝓀                 fun _ _ => sq_nonneg _),
          𝒲            (𝓀                 fun _ _ => sq_nonneg _)]
        have hinj : 𝓖                  incl := Fin.castLE_injective hn
        calc
          ∑ i : Fin 6, ‖x i‖ ^ 2 = ∑ i ∈ 𝒵.map           ⟨incl, hinj⟩, ‖y i‖ ^ 2 := by
            rw [𝔈             ]; rfl
          _ ≤ ∑ i : Fin n, ‖y i‖ ^ 2 :=
            𝔪                                     (𝓏                  _)
              fun _ _ _ => sq_nonneg _
      rw [hy, one_pow] at hsq
      exact le_of_sq_le_sq (by linarith) zero_le_one
    by_cases hx0 : ‖x‖ = 0
    · have hxz : x = 0 := norm_eq_zero.mp hx0
      have h0 : evalEuc f 0 = 0 := by
        simpa using evalEuc_smul hf.1 0 (0 : Euc 6)
      rw [hxz, h0, abs_zero]; exact zero_le_one
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      set u : Euc 6 := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
      have heq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      rw [heq, evalEuc_smul hf.1, abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le 3)]
      have hpow : ‖x‖ ^ 3 ≤ 1 := pow_le_one₀ hx_pos.le hx_le
      calc
        ‖x‖ ^ 3 * |evalEuc f u| ≤ 1 * 1 :=
          mul_le_mul hpow (hf.2 u hu) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  obtain ⟨U, hU⟩ := huniv fExt hfExt
  let embLin : Euc 6 →ₗ[ℝ] Euc n :=
    { toFun := fun x => ∑ i : Fin 6, x i • eVec (incl i)
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul, 𝒬                     ]
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          𝓥              ] }
  have hinj : 𝓖                  incl := Fin.castLE_injective hn
  have hemb_incl : ∀ (x : Euc 6) (i : Fin 6), embLin x (incl i) = x i := by
    intro x i
    simp [embLin, eVec_apply, hinj.eq_iff]
  let emb : Euc 6 →ₗᵢ[ℝ] Euc n :=
    { toLinearMap := embLin
      norm_map' := fun x => by
        have hsq : ‖embLin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            𝒲            (𝓀                 fun _ _ => sq_nonneg _),
            𝒲            (𝓀                 fun _ _ => sq_nonneg _)]
          have hout : ∀ j : Fin n, j ∉ 𝒵.map           ⟨incl, hinj⟩ → embLin x j = 0 := by
            intro j hj
            simp only [𝔵             , 𝒹              , true_and,
              Function.Embedding.coeFn_mk, not_exists] at hj
            simp only [embLin, LinearMap.coe_mk, AddHom.coe_mk, euc_sum_apply,
              PiLp.smul_apply, smul_eq_mul, eVec_apply]
            exact 𝒰                  fun i _ => by rw [if_neg (Ne.symm (hj i)), mul_zero]
          rw [← 𝓼                 (𝓏                  (𝒵.map           ⟨incl, hinj⟩))
            (fun j _ hj => by simp [hout j hj]), 𝔈             ]
          exact 𝒜                rfl fun i _ => by simp [hemb_incl]
        exact eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) hsq }
  refine ⟨U.comp emb, fun x => ?_⟩
  have h := hU (emb x)
  rw [hfExt_eval] at h
  have hback : ((WithLp.equiv 2 (Fin 6 → ℝ)).symm fun i => emb x (incl i)) = x := by
    ext i; exact hemb_incl x i
  rw [hback] at h
  exact h

/-- Disproof of MathOverflow question #370517: it is not true that for every `n : ℕ` there
exist `N : ℕ` and `F ∈ B_{3, N}` representing every `f ∈ B_{3, n}` via a linear isometry
`U : ℝⁿ →ₗᵢ[ℝ] ℝᴺ`. -/
theorem not_main :
    ¬ (∀ n : ℕ, ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
          ∀ x : EuclideanSpace ℝ (Fin n),
            𝓔                 (fun i => x i) f =
              𝓔                 (fun i => (U x) i) F) := by
  intro hall
  exact not_exists_universal_cubic_six (hall 6)


end Mathoverflow370517

/-- Disproof of MathOverflow question 370517: fails for every dimension `n ≥ 6`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370517.main) :=
  Mathoverflow370517.not_main
