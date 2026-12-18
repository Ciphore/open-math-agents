import OMAReductions.R_ChebyshevBias_knapowski_turan_natural_density_false_R1
import Mathlib
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝔄,vonMangoldt_apply_prime → 𝖈,LSeriesSummable_moebius_iff → 𝖉
open Complex renaming exp → 𝒥,norm_real → 𝒩,Gamma → 𝒱,abs_re_le_norm → 𝒲,norm_cpow_eq_rpow_re_of_pos → 𝒶,exp_add → 𝒻,norm_exp → 𝒿,hasSum_taylorSeries_of_entire → 𝓀,continuous_conj → 𝓆,conj_conj → 𝓊,normSq_eq_norm_sq → 𝓋,continuous_ofReal → 𝓌,normSq_apply → 𝓎,conj_ofReal → 𝓘,sub_re → 𝓚,normSq → 𝓛,norm_exp_ofReal_mul_I → 𝓠,ofReal_re → 𝓣,mul_re → 𝓥,norm_natCast → 𝓦,ext → 𝓰,sinh → 𝓲,norm_I → 𝓳,ofReal_im → 𝓴,abs_im_le_norm → 𝓵,continuous_re → 𝓻,exp_zero → 𝓽,log → 𝓾,im → 𝓿,conj_I → 𝔀,re_le_norm → 𝔁,real_smul → 𝔅,norm_le_of_forall_mem_frontier_norm_le → 𝔍,ofReal_natCast → 𝔑,exp_ne_zero → 𝔢,ofReal_neg → 𝔧,ofReal_exp → 𝔨,norm_ofNat → 𝔩,norm_conj → 𝔭,GammaIntegral_convergent → 𝔮,differentiableOn_dslope → 𝔲,exp_neg → 𝔾,arg_ofReal_of_nonneg → 𝕀,I_sq → 𝕍,normSq_ofReal → 𝕔,div_ofNat_re → 𝕗,ofReal_zero → 𝕞,ofReal_cpow → 𝕟,exp_nat_mul → 𝕠,normSq_sub → 𝕥,deriv_sinh → 𝕦,ofRealCLM → 𝕬,cpow_conj → 𝕭,exp_sum → 𝕸,exp_log → 𝕹,sub_im → 𝕽,re_sum → 𝕾,one_re → 𝕿,neg_re → 𝖀,add_re → 𝖁,reCLM → 𝖆,arg → 𝖏,re → 𝖖,zero_re → ć,zero_im → Ĉ,taylorSeries_eq_of_entire → ĉ,sinh_neg → Ċ,sinh_mul_I → ċ,sin → Č,re_ofReal_mul → č,one_im → Ď,ofReal_tsum → ď,ofReal_sub → Đ,ofReal_sin → đ,ofReal_pow → Ē,ofReal_mul → ē,ofReal_log → Ĕ,ofReal_eq_zero → ĕ,ofReal_cos → Ė,norm_log_one_add_half_le_self → ė,norm_deriv_le_of_forall_mem_sphere_norm_le → Ę,norm_def → ę,normSq_conj → Ě,neg_im → ě,natCast_re → Ĝ,natCast_im → ĝ,mul_im → Ğ,inv_def → ğ,interior_reProdIm → Ġ,ext_iff → ġ,exp_mul_I → Ģ,exp_int_mul_two_pi_mul_I → ģ,exp_conj → Ĥ,div_re → ĥ,div_ofNat_im → Ħ,differentiable_sinh → ħ,differentiable_exp → Ĩ,differentiableAt_exp → ĩ,differentiableAt_Gamma → Ī,cpow_zero → ī,cpow_def_of_ne_zero → Ĭ,cos → ĭ,continuous_exp → Į,continuousAt_ofReal_cpow_const → į,conj_re → İ,borelCaratheodory_zero → ı,add_im → Ĳ,add_conj → ĳ,I_re → Ĵ,I_im → Ķ,Gamma_nat_eq_factorial → ķ,Gamma_eq_integral → ĸ,Gamma_conj → Ĺ
open ENNReal renaming toReal_ofReal → 𝕓
open Filter renaming eventually_of_mem → 𝒽,inter_mem → 𝕷,Eventually → 𝓹,not_frequently → Ş,not_eventually → ş,eventually_gt_atTop → Š
open Filter.Eventually renaming of_forall → 𝓙
open Finset renaming range → 𝒪,Ico → 𝒷,mem_range → 𝓁,sum_range_succ → 𝓃,sum_congr → 𝓍,sum_nonneg → 𝓑,sum_le_sum → 𝓒,Icc → 𝓢,sum_mul → 𝓨,analyticAt_fun_prod → 𝓩,prod_le_prod → 𝓬,mem_insert_of_mem → 𝓮,mem_coe → 𝓷,mem_filter → 𝓸,mem_map → 𝔂,sum_Ico_succ_top → 𝔐,sum_neg_distrib → 𝔔,mem_insert_self → 𝔖,single_le_sum → 𝔞,disjoint_left → 𝔟,sum_eq_zero → 𝔫,mem_biUnion → 𝔬,coe_insert → 𝔰,sum_empty → 𝔴,mem_union → 𝔵,Icc_add_one_left_eq_Ioc → 𝔶,sum_map → 𝕄,mem_Ico → 𝕆,mem_Icc → 𝕊,sum_sub_distrib → 𝕒,sum_eq_single → 𝕝,induction_on → 𝕤,sum_biUnion → 𝕪,card_filter → 𝕫,sum_insert → 𝕳,prod_congr → 𝕴,le_sup' → 𝖅,univ → 𝖕,Ioc → 𝖛,sum_union → ĺ,sum_subset → Ļ,sum_range_zero → ļ,sum_range_eq_add_Ico → Ľ,sum_range_add → ľ,sum_le_sum_of_subset_of_nonneg → Ŀ,sum_filter → ŀ,sum_attach → Ł,subset_union_right → ł,subset_union_left → Ń,prod_range_eq_mul_Ico → ń,prod_range_add → Ņ,prod_nonneg → ņ,prod_le_prod_of_subset_of_one_le' → Ň,prod_le_prod' → ň,prod_insert → ŉ,prod_empty → Ŋ,prod_const → ŋ,prod_Icc_succ_top → Ō,mul_sum → ō,mem_univ → Ŏ,mem_image_of_mem → ŏ,lt_inf'_iff → Ő,le_sup → ő,inf'_le → Œ,exists_mem_notMem_of_card_lt_card → œ,disjoint_empty_right → Ŕ,coe_empty → ŕ,card_univ → Ŗ,card_range → ŗ,card_map → Ř,card_le_card_of_injOn → ř,card_eq_sum_ones → Ś,add_sum_Ioc_eq_sum_Icc → ś,abs_sum_le_sum_abs → Ŝ,Ico_self → ŝ
open Function renaming update_of_ne → 𝕎,comp_apply → 𝕖,update → 𝕲,update_self → Ă,comp → ă
open Int renaming fract → 𝔪,fract_nonneg → 𝕃,floor_add_fract → 𝕶
open List renaming mem_cons_of_mem → 𝓪,mem_cons_self → 𝓱,map_cons → 𝔏,length_cons → 𝕂,prod_cons → 𝕌,sum_cons → 𝕏,mem_map → 𝖚
open MeasureTheory renaming setIntegral_eq_integral_of_forall_compl_eq_zero → 𝓯,tendsto_integral_of_dominated_convergence → 𝖝
open Nat renaming cast_nonneg → 𝒰,floor → 𝓂,ceil_lt_add_one → 𝓜,le_ceil → 𝓶,floor_mono → 𝓼,cast_analyticOrderNatAt → 𝔃,lt_floor_add_one → 𝔦,succ_pos → 𝔸,cast_zero → 𝕕,Prime → 𝕘,floor_le → 𝕡,ceil_pos → 𝕢,cast_one → 𝕣,cofinite_eq_atTop → 𝕩,sub_add_cancel → 𝕻,factorial_succ → 𝕼,lt_succ_of_le → 𝖃,factorial_pos → 𝖄,le_add_right → 𝖌,factorial_le → 𝖍,cast_ne_zero → 𝖎,cast_ofNat → 𝖔,cast_add → 𝖜,le_succ → 𝖟
open Real renaming exp → 𝒜,log → 𝒞,norm_of_nonneg → 𝒦,exp_pos → 𝒬,exp_le_exp → 𝒯,log_nonneg → 𝒴,log_le_log → 𝒵,log_le_sub_one_of_pos → 𝒸,log_pos → 𝒾,exp_add → 𝓅,sin → 𝓇,cos → 𝓈,sqrt → 𝓉,fourier_real_eq_integral_exp_smul → 𝓐,pi_pos → 𝓓,sinc → 𝓔,norm_eq_abs → 𝓖,rpow_le_rpow_of_exponent_le → 𝓗,continuous_fourierChar → 𝓧,log_exp → 𝓫,continuous_exp → 𝓭,dist_eq → 𝓺,arctan → 𝔎,pi_gt_three → 𝔒,exp_nat_mul → 𝔓,exp_sum → 𝔙,exp_neg → 𝔚,Gamma_eq_integral → 𝔛,sinc_of_ne_zero → 𝔣,exp_one_lt_d9 → 𝔯,summable_one_div_nat_add_rpow → 𝔱,log_mul → 𝔳,rpow_nonneg → 𝕁,rpow_lt_rpow_of_neg → 𝕐,sqrt_sq → 𝕙,log_pow → 𝕚,exp_log → 𝕛,rpow_def_of_pos → 𝕧,abs_sinc_le_one → 𝕨,add_one_le_exp → 𝕯,abs_sin_le_one → 𝕰,abs_cos_le_one → 𝕱,Gamma → 𝕵,sqrt_le_sqrt → 𝕺,volume_Ioc → 𝖊,one_le_exp → 𝖋,sqrt_pos → 𝖓,sin_neg → 𝖘,cos_neg → 𝖙
open Set renaming uIcc_of_le → 𝒹,mem_univ → 𝓏,univ → 𝔈,uIcc → 𝔉,Ioi_subset_Ioi → 𝔊,mapsTo_image → 𝔗,Ioc_subset_Icc_self → 𝔘,Finite → 𝔜,mem_singleton_iff → 𝔡,uIoc_of_le → 𝔤,indicator_of_mem → 𝔥,uIoo → 𝔷,mem_ofPred_eq → 𝔹,Ioc_subset_Ioi_self → 𝕜,uIoc_subset_uIcc → 𝕮,Ioi_inter_Iic → 𝖂,EqOn → 𝖑,mem_iUnion → 𝖒,mem_sdiff → 𝖗,mem_Icc → 𝖞,uIoc → ā
open Set.Finite renaming mem_toFinset → 𝔇,of_finite_image → Ā


/-! Step ChebyshevBias.knapowski_turan_natural_density_false.R1.H3.

Everything below up to `race_positive_excursions` is copied from the merged root proof
`proofs/ChebyshevBias.knapowski_turan_natural_density_false.lean` on main, with all its
credits kept. The only edits are these. The root proof inlines a copy of this reduction's
namespace, which would clash with the imported reduction file, so that copy is renamed to
`ChebCopyR1` throughout. The final `OMA.solution` is dropped.

The new lemma `race_positive_excursions` replays the first half of the root's
`density_contradiction_of_moment_and_minorant` without the density hypothesis:
- a deep trough of the spectral profile, reflected, gives a finite trigonometric polynomial `P`
  with `P (-y) ≥ 12`;
- `P - 2` minorizes the smoothed race eventually;
- syndetic recurrence of `P` gives arbitrarily late points where the smoothed race is at least 8. -/

/-!
# Conditional refutation of the Knapowski–Turán density conjecture

The target is `ChebyshevBias.knapowski_turan_natural_density_false`

The density reduction is adapted from @tkaiman's Apache-2.0 R1 proof (open-math-agents PR #22748).
Character lemmas are adapted from @mattdorman's Apache-2.0 proof of
`ChebyshevBias.littlewood_mod_four_sign_changes.R1.H1.R1.H2` (open-math-agents PR #11424).
The companion Littlewood proof is @mattdorman’s Apache-2.0 PR #11425.
The parameterized lower bound for zero multiplicities and the exponential change of variables
are adapted from the same author's proof of the Littlewood R1.H2 subproblem (PR #11748).

The local disk factorization and holomorphic logarithm are adapted under Apache-2.0
from @nil-commits' Arithmetica4, commit 023f6441c22a9ca0db1670e351e8ac44f00555ea,
via @marcusbuffett's open-math-agents PR #5370 and its reuse in oeis-a007097.lean.
The rectangular residue theorem is adapted from the Apache-2.0 Zeta23 port of
PrimeNumberTheoremAnd, via riemannZeta.distinct_prop_lt.R1.H3.lean.
Copyright 2026 Anthropic, PBC and the PrimeNumberTheoremAnd contributors.
Source revisions and modification notices are retained below.

The Plancherel identity for integrable square-integrable functions is adapted from
LeanClassics.NymanPlancherel by Sky (@ChironTheCentaur), copyright 2026, Apache-2.0,
commit 80d65168002a5c5903c5808f619f23f21a21f632 of rh-lab-divisor-problem,
via @senamakel's port in DirichletDivisorProblem.divisor_error_hardy.lean.

The contour on the left of the critical line identifies the smoothed prime-power sum
with a spectral series up to an exponentially decaying error at each fixed width.
Moving the inversion line to the right of the zeros and applying Plancherel gives a
second moment uniform in the smoothing width. Removing the smoothing, accounting for
prime powers, and applying Abel summation give a bounded difference for the normalized
prime race and its logarithmic second moment. Reflection and recurrence of a finite
spectral sum then rule out natural density one under the stated hypothesis.
-/

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/- Module Zeta23.FromPNTPlus.Auxiliary -/
section
namespace Complex

end Complex

end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Rectangle.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
@[blueprint ...] attributes).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

/- Module Zeta23.FromPNTPlus.Rectangle -/
section
open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

end Rectangle

def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

@[simp] theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp] theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ 𝔷        a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ 𝔷        a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ 𝔷        a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ 𝔷        a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (𝔷        z.re w.re) ×ℂ (𝔷        z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Ġ                        , uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (𝔗                _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (𝔗                _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (𝔗                _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (𝔗                _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

/- Module Zeta23.FromPNTPlus.ResidueCalcOnRectangles -/
section
open Complex BigOperators Nat Classical Real Topology Filter

open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

set_option maxHeartbeats 1600000 in
theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

set_option maxHeartbeats 1600000 in
theorem RectangleIntegral_congr (h : 𝖑        f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

set_option maxHeartbeats 1600000 in
theorem RectangleIntegral'_congr (h : 𝖑        f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

set_option maxHeartbeats 1600000 in
theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in

set_option maxHeartbeats 1600000 in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

set_option maxHeartbeats 1600000 in
theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

set_option maxHeartbeats 1600000 in
theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [ġ              ]

set_option maxHeartbeats 1600000 in
theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

set_option maxHeartbeats 1600000 in
lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [ğ              , div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

set_option maxHeartbeats 1600000 in
lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

set_option maxHeartbeats 1600000 in
lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

set_option maxHeartbeats 1600000 in
lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    𝒞        (x₂ ^ 2 + y ^ 2) / 2 - 𝒞        (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := 𝒞        (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

set_option maxHeartbeats 1600000 in
lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = 𝔎           (x₂ / y) - 𝔎           (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

set_option maxHeartbeats 1600000 in
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (𝒞        (x₂ ^ 2 + y ^ 2) / 2 - 𝒞        (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (𝔎           (x₂ / y) - 𝔎           (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

set_option maxHeartbeats 1600000 in
lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (𝒞        (y₂ ^ 2 + (-x) ^ 2) / 2 - 𝒞        (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (𝔎           (y₂ / -x) - 𝔎           (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

set_option maxHeartbeats 1600000 in
lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

set_option maxHeartbeats 1600000 in
theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

set_option maxHeartbeats 1600000 in
lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [𝓹                , nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [𝕖                  , mem_image, 𝖗            , mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U

end
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/- Module Zeta23.Analytic.RectangleLogDeriv -/
section
open Complex Set Topology Filter Asymptotics Real

noncomputable section

namespace Zeta23

namespace Analytic

set_option maxHeartbeats 1600000 in
theorem residueTheorem_finset {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hS : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (fHolo : HolomorphicOn f (Rectangle z w \ (S : Set ℂ)))
    (near : ∀ p ∈ S, (f - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = ∑ p ∈ S, A p := by
  classical
  induction S using 𝕤                   generalizing f with
  | empty =>
    simp only [ŕ               , sdiff_empty] at fHolo
    rw [𝔴               ]
    show (1 / (2 * π * I)) • RectangleIntegral f z w = 0
    rw [fHolo.vanishesOnRectangle subset_rfl, smul_zero]
  | @insert p S hpS ih =>
    have hp : Rectangle z w ∈ 𝓝 p := hS p (𝔖                      p S)
    have hS' : ∀ q ∈ S, Rectangle z w ∈ 𝓝 q := fun q hq => hS q (𝓮                        hq)

    set P : ℂ → ℂ := fun s => A p / (s - p) with hP
    set f₁ : ℂ → ℂ := f - P with hf₁
    set f₂ : ℂ → ℂ := 𝕲               f₁ p (limUnder (𝓝[≠] p) f₁) with hf₂
    have hPdiff : ∀ s, s ≠ p → DifferentiableAt ℂ P s := by
      intro s hs
      have : s - p ≠ 0 := sub_ne_zero.mpr hs
      simp only [hP]
      fun_prop (disch := assumption)
    have hf₁holo : HolomorphicOn f₁ (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) := by
      refine fHolo.sub ?_
      intro s hs
      apply (hPdiff s ?_).differentiableWithinAt
      intro h
      apply hs.2
      simp [h]
    have hSclosed : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
    have hRS : Rectangle z w \ (S : Set ℂ) ∈ 𝓝 p := by
      apply 𝕷                hp
      exact hSclosed.isOpen_compl.mem_nhds (by simpa using hpS)
    obtain ⟨U, hU, hbdd⟩ := IsBigO_to_BddAbove (near p (𝔖                      p S))
    have hV : U ∩ (Rectangle z w \ (S : Set ℂ)) ∈ 𝓝 p := 𝕷                hU hRS
    have hf₁V : DifferentiableOn ℂ f₁ ((U ∩ (Rectangle z w \ (S : Set ℂ))) \ {p}) := by
      apply hf₁holo.mono
      rintro s ⟨⟨_, hsR, hsS⟩, hsp⟩
      refine ⟨hsR, ?_⟩
      simp only [𝔰                , mem_insert_iff, 𝓷             , not_or]
      exact ⟨by simpa using hsp, by simpa using hsS⟩
    have hbddV : BddAbove (norm ∘ f₁ '' ((U ∩ (Rectangle z w \ (S : Set ℂ))) \ {p})) :=
      hbdd.mono (image_mono (Set.sdiff_subset_sdiff_left inter_subset_left))
    have hf₂V : DifferentiableOn ℂ f₂ (U ∩ (Rectangle z w \ (S : Set ℂ))) :=
      differentiableOn_update_limUnder_of_bddAbove hV hf₁V hbddV
    have hf₂eq : ∀ s, s ≠ p → f₂ s = f₁ s := fun s hs => 𝕎                     hs _ _

    have hf₂holo : HolomorphicOn f₂ (Rectangle z w \ (S : Set ℂ)) := by
      intro s hs
      by_cases hsp : s = p
      · rw [hsp]
        exact (hf₂V.differentiableAt hV).differentiableWithinAt
      · have h1 : DifferentiableWithinAt ℂ f₁
            (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) s :=
          hf₁holo s ⟨hs.1, by
            simp only [𝔰                , mem_insert_iff, 𝓷             , not_or]
            exact ⟨hsp, by simpa using hs.2⟩⟩
        have hset : (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ))
            = (Rectangle z w \ (S : Set ℂ)) ∩ {p}ᶜ := by
          ext x
          simp only [𝔰                , 𝖗            , mem_insert_iff, 𝓷             , not_or,
            mem_inter_iff, mem_compl_iff, mem_singleton_iff]
          tauto
        rw [hset] at h1
        have hpc : {p}ᶜ ∈ 𝓝[Rectangle z w \ (S : Set ℂ)] s :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hsp)
        rw [differentiableWithinAt_inter' hpc] at h1
        refine h1.congr_of_eventuallyEq ?_ (hf₂eq s hsp)
        filter_upwards [hpc] with x hx
        exact hf₂eq x hx

    have near₂ : ∀ q ∈ S, (f₂ - fun s => A q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
      intro q hq
      have hqp : q ≠ p := fun h => hpS (h ▸ hq)
      have hev : ((f - fun s => A q / (s - q)) - P)
          =ᶠ[𝓝[≠] q] (f₂ - fun s => A q / (s - q)) := by
        have : {p}ᶜ ∈ 𝓝[≠] q :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hqp)
        filter_upwards [this] with s hs
        simp only [Pi.sub_apply, hf₂eq s hs, hf₁]
        ring
      have hPO : P =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
        have hc : ContinuousAt P q := (hPdiff q hqp).continuousAt
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      exact ((near q (𝓮                        hq)).sub hPO).congr' hev EventuallyEq.rfl
    have ih' := ih hS' hf₂holo near₂

    have hborder : EqOn f (f₂ + P) (RectangleBorder z w) := by
      intro s hs
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      simp only [Pi.add_apply, hf₂eq s hsp, hf₁, Pi.sub_apply, sub_add_cancel]
    have hbS : ∀ s ∈ RectangleBorder z w, s ∈ Rectangle z w \ (S : Set ℂ) := fun s hs =>
      ⟨rectangleBorder_subset_rectangle z w hs,
        fun hsS => not_mem_rectangleBorder_of_rectangle_mem_nhds (hS' s hsS) hs⟩
    have hi₂ : RectangleBorderIntegrable f₂ z w :=
      ContinuousOn.rectangleBorder_integrable (hf₂holo.continuousOn.mono hbS)
    have hiP : RectangleBorderIntegrable P z w := by
      apply ContinuousOn.rectangleBorder_integrable
      intro s hs
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      exact (hPdiff s hsp).continuousAt.continuousWithinAt
    rw [RectangleIntegral'_congr hborder, 𝕳                 hpS]
    show (1 / (2 * π * I)) • RectangleIntegral (f₂ + P) z w = _
    rw [RectangleBorderIntegrable.add hi₂ hiP, smul_add]
    show RectangleIntegral' f₂ z w + RectangleIntegral' P z w = _
    rw [ih', ResidueTheoremInRectangle hre him hp, add_comm]

set_option maxHeartbeats 1600000 in
theorem rectangleIntegral'_mul_logDeriv_of_poles {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (Z P : Finset ℂ) (hZP : Disjoint Z P)
    (hPint : ∀ p ∈ P, Rectangle z w ∈ 𝓝 p)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w \ (P : Set ℂ)))
    (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (hZ : ∀ s ∈ Rectangle z w \ (P : Set ℂ), f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w)
    (m : ℂ → ℕ)
    (hpole : ∀ p ∈ P, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (s - p) ^ m p * f s) (𝓝[≠] p) (𝓝 c)) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ - ∑ p ∈ P, (m p : ℂ) * g p := by
  classical
  have hZnotP : ∀ ρ ∈ Z, ρ ∉ P := fun ρ hρ hρP => 𝔟.mp                    hZP hρ hρP
  have hZmem : ∀ ρ ∈ Z, ρ ∈ Rectangle z w \ (P : Set ℂ) := fun ρ hρ =>
    ⟨hZsub hρ, by simpa using hZnotP ρ hρ⟩

  have hZint : ∀ ρ ∈ Z, Rectangle z w ∈ 𝓝 ρ := by
    intro ρ hρ
    have hρR : ρ ∈ Rectangle z w := hZsub hρ
    have hρB : ρ ∉ RectangleBorder z w := fun h => hborder ρ h ((hZ ρ (hZmem ρ hρ)).mpr hρ)
    obtain ⟨h1, h2⟩ := hρR
    have h1' : z.re ≤ ρ.re ∧ ρ.re ≤ w.re := by simpa [uIcc_of_le hre] using h1
    have h2' : z.im ≤ ρ.im ∧ ρ.im ≤ w.im := by simpa [uIcc_of_le him] using h2
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, not_or] at hρB
    obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hρB
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hre, uIoo_of_le him]
    refine ⟨⟨lt_of_le_of_ne h1'.1 (fun h => hb2 ⟨h.symm, h2⟩),
      lt_of_le_of_ne h1'.2 (fun h => hb4 ⟨h, h2⟩)⟩,
      ⟨lt_of_le_of_ne h2'.1 (fun h => hb1 ⟨h1, h.symm⟩),
      lt_of_le_of_ne h2'.2 (fun h => hb3 ⟨h1, h⟩)⟩⟩

  let A : ℂ → ℂ := fun q => if q ∈ P then -((m q : ℂ) * g q) else (analyticOrderNatAt f q : ℂ) * g q
  have hint : ∀ q ∈ Z ∪ P, Rectangle z w ∈ 𝓝 q := by
    intro q hq
    rcases 𝔵.mp                hq with hq | hq
    exacts [hZint q hq, hPint q hq]
  have key := residueTheorem_finset (f := fun s => g s * logDeriv f s) hre him (Z ∪ P) A hint
    ?holo ?near
  · rw [key, ĺ                hZP]
    have hZsum : ∑ q ∈ Z, A q = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ :=
      𝓍                rfl (fun q hq => by simp [A, hZnotP q hq])
    have hPsum : ∑ q ∈ P, A q = -∑ p ∈ P, (m p : ℂ) * g p := by
      rw [← 𝔔                     ]
      exact 𝓍                rfl (fun q hq => by simp [A, hq])
    rw [hZsum, hPsum, sub_eq_add_neg]
  case holo =>
    intro s hs
    have hsP : s ∉ P := fun h => hs.2 (by simp [h])
    have hsZ : s ∉ Z := fun h => hs.2 (by simp [h])
    have hsRP : s ∈ Rectangle z w \ (P : Set ℂ) := ⟨hs.1, by simpa using hsP⟩
    have hfs : f s ≠ 0 := fun h => hsZ ((hZ s hsRP).mp h)
    have hfa := hf s hsRP
    have hga := hg s hs.1
    apply DifferentiableAt.differentiableWithinAt
    show DifferentiableAt ℂ (fun s => g s * (deriv f s / f s)) s
    exact hga.differentiableAt.mul (hfa.deriv.differentiableAt.div hfa.differentiableAt hfs)
  case near =>
    intro q hq
    rcases 𝔵.mp                hq with hρ | hp
    ·
      have hρRP := hZmem q hρ
      have hga := hg q (hZsub hρ)
      have hA : A q = (analyticOrderNatAt f q : ℂ) * g q := by simp [A, hZnotP q hρ]
      by_cases htop : analyticOrderAt f q = ⊤
      ·
        have h0 : ∀ᶠ s in 𝓝 q, f s = 0 := analyticOrderAt_eq_top.mp htop
        have hO : (fun _ : ℂ => (0 : ℂ)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := isBigO_zero _ _
        refine hO.congr' ?_ EventuallyEq.rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h0.eventually_nhds)] with s hs
        have hs' : f =ᶠ[𝓝 s] fun _ => (0 : ℂ) := hs
        have hds : deriv f s = 0 := by
          rw [hs'.deriv_eq]; simp
        simp [hA, logDeriv_apply, hds, analyticOrderNatAt, htop]
      obtain ⟨h, hh, hh0, hfh⟩ := (hf q hρRP).analyticOrderAt_ne_top.mp htop
      have hh_ne : ∀ᶠ s in 𝓝 q, h s ≠ 0 := hh.continuousAt.eventually_ne hh0
      have h2 : ∀ᶠ s in 𝓝 q, f =ᶠ[𝓝 s] (fun s => (s - q) ^ analyticOrderNatAt f q • h s) :=
        hfh.eventually_nhds
      have h3 : ∀ᶠ s in 𝓝 q, AnalyticAt ℂ h s := hh.eventually_analyticAt
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q)) + g s * logDeriv h s
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2,
          mem_nhdsWithin_of_mem_nhds hh_ne, mem_nhdsWithin_of_mem_nhds h3]
          with s hs hfs hhs hhas
        have hsq : s - q ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
        have hld : logDeriv f s = (analyticOrderNatAt f q : ℂ) / (s - q) + logDeriv h s := by
          have e1 : logDeriv f s
              = logDeriv (fun s => (s - q) ^ analyticOrderNatAt f q * h s) s := by
            simp only [logDeriv_apply, hfs.deriv_eq, hfs.self_of_nhds, smul_eq_mul]
          rw [e1, logDeriv_mul (f := fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) (g := h) s
            (pow_ne_zero _ hsq) hhs (by fun_prop) hhas.differentiableAt]
          have e2 : logDeriv (fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) s
              = (analyticOrderNatAt f q : ℂ) / (s - q) := by
            rw [show (fun s : ℂ => (s - q) ^ analyticOrderNatAt f q)
                = (fun x : ℂ => x ^ analyticOrderNatAt f q) ∘ (fun s => s - q) from rfl,
              logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
            simp
          rw [e2]
        simp only [Pi.sub_apply, hld, hA]
        ring
      have hslope : Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hcont : Tendsto (fun s => g s * logDeriv h s) (𝓝[≠] q)
          (𝓝 (g q * logDeriv h q)) := by
        have : ContinuousAt (fun s => g s * logDeriv h s) q := by
          show ContinuousAt (fun s => g s * (deriv h s / h s)) q
          exact hga.continuousAt.mul (hh.deriv.continuousAt.div hh.continuousAt hh0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hO : (fun s => (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q))
          + g s * logDeriv h s) =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        ((hslope.const_mul (analyticOrderNatAt f q : ℂ)).add hcont).isBigO_one ℂ
      exact hO.congr' hexp EventuallyEq.rfl
    ·
      obtain ⟨c, hc, hT⟩ := hpole q hp
      have hqR : q ∈ Rectangle z w := mem_of_mem_nhds (hPint q hp)
      have hga := hg q hqR
      have hA : A q = -((m q : ℂ) * g q) := by simp [A, hp]

      set F : ℂ → ℂ := fun s => (s - q) ^ m q * f s with hF
      set G : ℂ → ℂ := 𝕲               F q c with hG
      have hGq : G q = c := Ă                    _ _ _
      have hGF : ∀ s, s ≠ q → G s = F s := fun s hs => 𝕎                     hs _ _
      have hPc : ((P : Set ℂ) \ {q})ᶜ ∈ 𝓝 q :=
        (P.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      have hnear : ∀ᶠ s in 𝓝[≠] q, s ≠ q ∧ s ∈ Rectangle z w \ (P : Set ℂ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hPint q hp),
          mem_nhdsWithin_of_mem_nhds hPc, self_mem_nhdsWithin] with s h1 h2 h3
        have h3' : s ≠ q := by simpa using h3
        exact ⟨h3', h1, fun hsP => h2 ⟨hsP, by simpa using h3'⟩⟩
      have hGdiff : ∀ᶠ s in 𝓝[≠] q, DifferentiableAt ℂ G s := by
        filter_upwards [hnear] with s ⟨hsq, hsRP⟩
        have hFs : DifferentiableAt ℂ F s :=
          ((differentiableAt_id.sub_const q).pow _).mul (hf s hsRP).differentiableAt
        refine hFs.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx
        exact hGF x hx
      have hGcont : ContinuousAt G q := by
        rw [hG, continuousAt_update_same]
        exact hT
      have hGan : AnalyticAt ℂ G q :=
        analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hGdiff hGcont
      have hG0 : G q ≠ 0 := by rwa [hGq]
      have hFne : ∀ᶠ s in 𝓝[≠] q, F s ≠ 0 := hT.eventually_ne hc
      have hGan' : ∀ᶠ s in 𝓝 q, AnalyticAt ℂ G s := hGan.eventually_analyticAt
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q))
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [hnear, hFne, mem_nhdsWithin_of_mem_nhds hGan'] with s ⟨hsq, hsRP⟩ hFs hGs
        have hsq' : s - q ≠ 0 := sub_ne_zero.mpr hsq
        have hfs : f s ≠ 0 := fun h => hFs (by simp [hF, h])
        have hfd : DifferentiableAt ℂ f s := (hf s hsRP).differentiableAt
        have hldF : logDeriv F s = (m q : ℂ) / (s - q) + logDeriv f s := by
          rw [hF, logDeriv_mul (f := fun s : ℂ => (s - q) ^ m q) (g := f) s
            (pow_ne_zero _ hsq') hfs (by fun_prop) hfd]
          have e2 : logDeriv (fun s : ℂ => (s - q) ^ m q) s = (m q : ℂ) / (s - q) := by
            rw [show (fun s : ℂ => (s - q) ^ m q) = (fun x : ℂ => x ^ m q) ∘ (fun s => s - q)
                from rfl, logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
            simp
          rw [e2]
        have hGFs : G =ᶠ[𝓝 s] F := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx
          exact hGF x hx
        have hldG : logDeriv G s = logDeriv F s := by
          simp only [logDeriv_apply, hGFs.deriv_eq, hGFs.self_of_nhds]
        simp only [Pi.sub_apply, hA, hldG, hldF]
        ring
      have hslope : Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hcont : Tendsto (fun s => g s * logDeriv G s) (𝓝[≠] q)
          (𝓝 (g q * logDeriv G q)) := by
        have : ContinuousAt (fun s => g s * logDeriv G s) q := by
          show ContinuousAt (fun s => g s * (deriv G s / G s)) q
          exact hga.continuousAt.mul (hGan.deriv.continuousAt.div hGan.continuousAt hG0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hO : (fun s => g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q)))
          =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        (hcont.sub (hslope.const_mul (m q : ℂ))).isBigO_one ℂ
      exact hO.congr' hexp EventuallyEq.rfl

set_option maxHeartbeats 1600000 in
theorem rectangleIntegral'_mul_logDeriv {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w)) (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle z w, f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ := by
  have h := rectangleIntegral'_mul_logDeriv_of_poles hre him Z ∅ (Ŕ                           _)
    (by simp) (by simpa using hf) hg hborder (by simpa using hZ) hZsub (fun _ => 0) (by simp)
  simpa using h

end Analytic

end Zeta23

end
end

-- Reduction ChebyshevBias.knapowski_turan_natural_density_false.R1 of Chebyshev's bias — knapowski turan natural density false
-- Credit: @tkaiman

open Filter Finset MeasureTheory Set
open scoped Topology Classical

namespace ChebCopyR1

/- ### Step 1: Discrete harmonic bound and Abel summation -/

/- ### Step 2: Discrete Cauchy–Schwarz transfer to positive part -/

/- ### Step 3: Measurability, local boundedness, and discrete-to-continuous transfer -/

lemma measurable_raceE :
    Measurable (fun y : ℝ =>
      if 2 ≤ 𝒜        y then
        (y / 𝒜        (y / 2)) *
          (((𝓂         (𝒜        y)).primeCountingMod 4 1 : ℝ) -
           (𝓂         (𝒜        y)).primeCountingMod 4 3)
      else 0) := by
  have hexp : Measurable 𝒜        := 𝓭.measurable                  
  have hfloor : Measurable (fun y : ℝ => 𝓂         (𝒜        y)) :=
    𝓼.measurable.comp              hexp
  have hdiff : Measurable (fun n : ℕ =>
      (n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) :=
    measurable_of_countable _
  have hscale : Measurable (fun y : ℝ => y / 𝒜        (y / 2)) :=
    measurable_id.div (hexp.comp (measurable_id.div_const 2))
  exact Measurable.ite (measurableSet_Ici.preimage hexp)
    (hscale.mul (hdiff.comp hfloor)) measurable_const

lemma raceE_bounded_on_Icc (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.Icc a b,
      |(if 2 ≤ 𝒜        y then
          (y / 𝒜        (y / 2)) *
            (((𝓂         (𝒜        y)).primeCountingMod 4 1 : ℝ) -
             (𝓂         (𝒜        y)).primeCountingMod 4 3)
        else 0)| ≤ C := by
  let K : ℕ := 𝓂         (𝒜        b)
  let D : ℝ := ∑ k ∈ 𝒪            (K + 1),
    |(k.primeCountingMod 4 1 : ℝ) - k.primeCountingMod 4 3|
  refine ⟨(max |a| |b| / 𝒜        (a / 2)) * D, ?_, fun y hy => ?_⟩
  · exact mul_nonneg (div_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))
      (𝒬            _).le) (𝓑                 fun _ _ => abs_nonneg _)
  · split_ifs with h2
    · rw [abs_mul, abs_div, abs_of_pos (𝒬            _)]
      have hy_abs : |y| ≤ max |a| |b| := by
        rw [abs_le]
        constructor
        · linarith [hy.1, neg_abs_le a, le_max_left |a| |b|]
        · linarith [hy.2, le_abs_self b, le_max_right |a| |b|]
      have hexp_le : 𝒜        (a / 2) ≤ 𝒜        (y / 2) :=
        𝒯.mpr               (by linarith [hy.1])
      have hscale : |y| / 𝒜        (y / 2) ≤ max |a| |b| / 𝒜        (a / 2) :=
        div_le_div₀ (le_trans (abs_nonneg a) (le_max_left _ _)) hy_abs
          (𝒬            _) hexp_le
      have hn_le : 𝓂         (𝒜        y) ≤ K :=
        𝓼              (𝒯.mpr               hy.2)
      have hmem : 𝓂         (𝒜        y) ∈ 𝒪            (K + 1) :=
        𝓁.mpr                (𝖃                 hn_le)
      have hdiff_le : |((𝓂         (𝒜        y)).primeCountingMod 4 1 : ℝ) -
          (𝓂         (𝒜        y)).primeCountingMod 4 3| ≤ D :=
        𝔞                   
          (f := fun k : ℕ => |(k.primeCountingMod 4 1 : ℝ) - k.primeCountingMod 4 3|)
          (fun k _ => abs_nonneg _) hmem
      exact mul_le_mul hscale hdiff_le (abs_nonneg _)
        (div_nonneg (le_trans (abs_nonneg a) (le_max_left _ _)) (𝒬            _).le)
    · rw [abs_zero]
      exact mul_nonneg (div_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))
        (𝒬            _).le) (𝓑                 fun _ _ => abs_nonneg _)

lemma raceE_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ =>
      if 2 ≤ 𝒜        y then
        (y / 𝒜        (y / 2)) *
          (((𝓂         (𝒜        y)).primeCountingMod 4 1 : ℝ) -
           (𝓂         (𝒜        y)).primeCountingMod 4 3)
      else 0) volume a b := by
  obtain ⟨C, _, hC⟩ := raceE_bounded_on_Icc (min a b) (max a b)
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    measurable_raceE.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [𝓖               ]
  exact hC y (𝔘                       (by simpa [ā       ] using hy))

/- ### Step 4: Triangle kernel smoothing and Fubini swap -/

lemma triangle_kernel_integral (M : ℝ) (hM : 0 < M) :
    ∫ u in (-M)..M, (1 - |u| / M) / M = 1 := by
  have hcont : Continuous (fun u : ℝ => (1 - |u| / M) / M) :=
    (continuous_const.sub (continuous_abs.div_const M)).div_const M
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := -M) (b := 0) (c := M) (μ := volume)
    (hcont.intervalIntegrable (-M) 0) (hcont.intervalIntegrable 0 M)
  have h1 : ∫ u in (-M)..0, (1 - |u| / M) / M = 1 / 2 := by
    have hcongr : ∫ u in (-M)..0, (1 - |u| / M) / M =
        ∫ u in (-M)..0, ((1 / M) + (1 / (M * M)) * u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [𝒹              (by linarith)] at hu
      rw [abs_of_nonpos hu.2]
      field_simp
      ring
    have hint1 : IntervalIntegrable (fun u : ℝ => (1 / (M * M)) * u) volume (-M) 0 :=
      (continuous_const.mul continuous_id).intervalIntegrable (-M) 0
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint1,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, smul_eq_mul]
    field_simp
    ring
  have h2 : ∫ u in (0 : ℝ)..M, (1 - |u| / M) / M = 1 / 2 := by
    have hcongr : ∫ u in (0 : ℝ)..M, (1 - |u| / M) / M =
        ∫ u in (0 : ℝ)..M, ((1 / M) - (1 / (M * M)) * u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [𝒹              hM.le] at hu
      rw [abs_of_nonneg hu.1]
      field_simp
    have hint2 : IntervalIntegrable (fun u : ℝ => (1 / (M * M)) * u) volume 0 M :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 M
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hint2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, smul_eq_mul]
    field_simp
    ring
  linarith

/- ### Step 5: Compactness on the torus and Bohr positive lower density -/

lemma trig_poly_syndetic_recurrence {k : ℕ} (c₀ : ℝ) (a b ω : Fin k → ℝ)
    (y₀ η : ℝ) (hη : 0 < η) :
    let P : ℝ → ℝ := fun y =>
      c₀ + ∑ i : Fin k, (a i * 𝓈        (ω i * y) + b i * 𝓇        (ω i * y))
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ t : ℝ,
      ((n - N₀ : ℕ) : ℝ) ≤ t ∧ t ≤ (n : ℝ) ∧ |P (y₀ + t) - P y₀| ≤ η := by
  intro P
  let A : ℝ := ∑ i : Fin k, (|a i| + |b i|) + 1
  have hA : 0 < A := by
    have : 0 ≤ ∑ i : Fin k, (|a i| + |b i|) :=
      𝓑                 fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  let q : ℕ := Nat.ceil (2 * Real.pi * A / η) + 1
  have hq_pos : 0 < q := 𝔸            _
  have hqR_pos : (0 : ℝ) < q := by positivity
  have hq_bound : 2 * Real.pi * A / (q : ℝ) ≤ η := by
    have h1 : 2 * Real.pi * A / η ≤ (q : ℝ) := by
      have := 𝓶           (2 * Real.pi * A / η)
      dsimp [q]; push_cast; linarith
    have h2 : 2 * Real.pi * A ≤ (q : ℝ) * η := (div_le_iff₀ hη).mp h1
    rw [div_le_iff₀ hqR_pos]
    linarith
  let α : Fin k → ℝ := fun i => ω i / (2 * Real.pi)
  let box : ℕ → (Fin k → Fin q) := fun n i =>
    ⟨𝓂         ((q : ℝ) * 𝔪         (α i * (n : ℝ))), by
      have hfr := Int.fract_lt_one (α i * (n : ℝ))
      have hmul : (q : ℝ) * 𝔪         (α i * (n : ℝ)) < (q : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hqR_pos.le (𝕃                _))).mpr hmul⟩
  let w : (Fin k → Fin q) → ℕ := fun b =>
    if h : ∃ m : ℕ, box m = b then h.choose else 0
  let N₀ : ℕ := 𝖕.sup           w
  refine ⟨N₀, fun n hn => ?_⟩
  have hex : ∃ m : ℕ, box m = box n := ⟨n, rfl⟩
  let m : ℕ := w (box n)
  have hm_le : m ≤ N₀ := ő             (f := w) (Ŏ               (box n))
  have hm_box : box m = box n := by
    dsimp [m, w]
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨(n : ℝ) - (m : ℝ), ?_, ?_, ?_⟩
  · have : n - N₀ ≤ n - m := Nat.sub_le_sub_left hm_le n
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (le_trans hm_le hn)
    rw [← hcast]
    exact_mod_cast this
  · linarith [𝒰               (α := ℝ) m]
  · have hdiff : P (y₀ + ((n : ℝ) - (m : ℝ))) - P y₀ =
        ∑ i : Fin k, (a i * (𝓈        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓈        (ω i * y₀)) +
          b i * (𝓇        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓇        (ω i * y₀))) := by
      dsimp [P]
      rw [add_sub_add_left_eq_sub, ← 𝕒                     ]
      refine 𝓍                rfl fun i _ => by ring
    rw [hdiff]
    have hcoord : ∀ i : Fin k,
        |𝓈        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓈        (ω i * y₀)| ≤
          2 * Real.pi / (q : ℝ) ∧
        |𝓇        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓇        (ω i * y₀)| ≤
          2 * Real.pi / (q : ℝ) := by
      intro i
      have hbi : (box m i).val = (box n i).val := congrArg (fun f => (f i).val) hm_box
      have hfl_eq : 𝓂         ((q : ℝ) * 𝔪         (α i * (m : ℝ))) =
          𝓂         ((q : ℝ) * 𝔪         (α i * (n : ℝ))) := hbi
      set fn : ℝ := 𝔪         (α i * (n : ℝ))
      set fm : ℝ := 𝔪         (α i * (m : ℝ))
      have hfn1 : (𝓂         ((q : ℝ) * fn) : ℝ) ≤ (q : ℝ) * fn :=
        𝕡            (mul_nonneg hqR_pos.le (𝕃                _))
      have hfn2 : (q : ℝ) * fn < (𝓂         ((q : ℝ) * fn) : ℝ) + 1 :=
        𝔦                    _
      have hfm1 : (𝓂         ((q : ℝ) * fm) : ℝ) ≤ (q : ℝ) * fm :=
        𝕡            (mul_nonneg hqR_pos.le (𝕃                _))
      have hfm2 : (q : ℝ) * fm < (𝓂         ((q : ℝ) * fm) : ℝ) + 1 :=
        𝔦                    _
      have hq_diff : |(q : ℝ) * (fn - fm)| ≤ 1 := by
        rw [hfl_eq] at hfm1 hfm2
        rw [mul_sub, abs_le]
        constructor <;> linarith
      have hfr_diff : |fn - fm| ≤ 1 / (q : ℝ) := by
        rw [abs_mul, abs_of_pos hqR_pos] at hq_diff
        rw [le_div_iff₀ hqR_pos, mul_comm]; linarith
      let z : ℤ := ⌊α i * (n : ℝ)⌋ - ⌊α i * (m : ℝ)⌋
      have hdecomp : ω i * ((n : ℝ) - (m : ℝ)) =
          2 * Real.pi * (fn - fm) + (z : ℝ) * (2 * Real.pi) := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have hαn : α i * (n : ℝ) = (⌊α i * (n : ℝ)⌋ : ℝ) + fn := (𝕶                   _).symm
        have hαm : α i * (m : ℝ) = (⌊α i * (m : ℝ)⌋ : ℝ) + fm := (𝕶                   _).symm
        have hsub : α i * ((n : ℝ) - (m : ℝ)) = (fn - fm) + (z : ℝ) := by
          dsimp [z]; push_cast; linarith
        calc
          ω i * ((n : ℝ) - (m : ℝ)) = (2 * Real.pi) * (α i * ((n : ℝ) - (m : ℝ))) := by
            dsimp [α]; field_simp
          _ = 2 * Real.pi * (fn - fm) + (z : ℝ) * (2 * Real.pi) := by
            rw [hsub]; ring
      have harg : ω i * (y₀ + ((n : ℝ) - (m : ℝ))) =
          (ω i * y₀ + 2 * Real.pi * (fn - fm)) + (z : ℝ) * (2 * Real.pi) := by
        linarith
      constructor
      · rw [harg, Real.cos_add_int_mul_two_pi]
        calc
          |𝓈        (ω i * y₀ + 2 * Real.pi * (fn - fm)) - 𝓈        (ω i * y₀)|
              ≤ |(ω i * y₀ + 2 * Real.pi * (fn - fm)) - ω i * y₀| :=
                Real.abs_cos_sub_cos_le _ _
          _ = 2 * Real.pi * |fn - fm| := by
                rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
          _ ≤ 2 * Real.pi * (1 / (q : ℝ)) :=
                mul_le_mul_of_nonneg_left hfr_diff (by positivity)
          _ = 2 * Real.pi / (q : ℝ) := by ring
      · rw [harg, Real.sin_add_int_mul_two_pi]
        calc
          |𝓇        (ω i * y₀ + 2 * Real.pi * (fn - fm)) - 𝓇        (ω i * y₀)|
              ≤ |(ω i * y₀ + 2 * Real.pi * (fn - fm)) - ω i * y₀| :=
                Real.abs_sin_sub_sin_le _ _
          _ = 2 * Real.pi * |fn - fm| := by
                rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
          _ ≤ 2 * Real.pi * (1 / (q : ℝ)) :=
                mul_le_mul_of_nonneg_left hfr_diff (by positivity)
          _ = 2 * Real.pi / (q : ℝ) := by ring
    calc
      |∑ i : Fin k, (a i * (𝓈        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓈        (ω i * y₀)) +
          b i * (𝓇        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓇        (ω i * y₀)))|
          ≤ ∑ i : Fin k, |a i * (𝓈        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓈        (ω i * y₀)) +
              b i * (𝓇        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓇        (ω i * y₀))| :=
            Ŝ                         _ _
      _ ≤ ∑ i : Fin k, (|a i| + |b i|) * (2 * Real.pi / (q : ℝ)) := by
            refine 𝓒                 fun i _ => ?_
            have ⟨hc, hs⟩ := hcoord i
            have htri := abs_add_le
              (a i * (𝓈        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓈        (ω i * y₀)))
              (b i * (𝓇        (ω i * (y₀ + ((n : ℝ) - (m : ℝ)))) - 𝓇        (ω i * y₀)))
            rw [abs_mul, abs_mul] at htri
            nlinarith [abs_nonneg (a i), abs_nonneg (b i)]
      _ = (∑ i : Fin k, (|a i| + |b i|)) * (2 * Real.pi / (q : ℝ)) := by rw [← 𝓨             ]
      _ ≤ A * (2 * Real.pi / (q : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [A]; linarith
      _ = 2 * Real.pi * A / (q : ℝ) := by ring
      _ ≤ η := hq_bound

noncomputable def normalizedRace (y : ℝ) : ℝ :=
  if 2 ≤ 𝒜        y then
    (y / 𝒜        (y / 2)) *
      (((𝓂         (𝒜        y)).primeCountingMod 4 1 : ℝ) -
       (𝓂         (𝒜        y)).primeCountingMod 4 3)
  else 0

noncomputable def smoothedRace (M y : ℝ) : ℝ :=
  ∫ u in (-M)..M, ((1 - |u| / M) / M) * normalizedRace (y - u)

/- ### Hypotheses and main reduction theorem -/

end ChebCopyR1

open Filter Finset Real Complex MeasureTheory Topology
open scoped Nat

namespace OMA.ChebyshevZeroCount

/-- The nontrivial real Dirichlet character modulo 4 valued in complex numbers. -/
noncomputable def χ4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The Dirichlet L-function of χ4. -/
noncomputable def L4 : ℂ → ℂ :=
  DirichletCharacter.LFunction χ4

/-- The completed Dirichlet L-function of χ4. -/
noncomputable def xi4 : ℂ → ℂ :=
  DirichletCharacter.completedLFunction χ4

private lemma χ4_apply_nat (n : ℕ) :
    χ4 (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℝ) : ℂ) := by
  simp [χ4, MulChar.ringHomComp_apply]

private lemma χ4_ne_one : χ4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hval : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  have hunit : IsUnit (3 : ZMod 4) := by decide
  rw [χ4, MulChar.ringHomComp_apply, hval, MulChar.one_apply hunit] at h3
  norm_num at h3

private lemma χ4_odd : χ4.Odd := by
  change χ4 (-1 : ZMod 4) = -1
  have h1 : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  have hval : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rw [h1, χ4, MulChar.ringHomComp_apply, hval]
  norm_num

private lemma χ4_inv : χ4⁻¹ = χ4 := by
  rw [inv_eq_iff_mul_eq_one]
  apply DFunLike.ext
  intro a
  rw [MulChar.mul_apply]
  by_cases hu : IsUnit a
  · rw [MulChar.one_apply hu]
    fin_cases a
    · change IsUnit (0 : ZMod 4) at hu
      exact absurd hu (by decide)
    · have hv : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      change χ4 (1 : ZMod 4) * χ4 (1 : ZMod 4) = 1
      rw [χ4, MulChar.ringHomComp_apply, hv]; norm_num
    · change IsUnit (2 : ZMod 4) at hu
      exact absurd hu (by decide)
    · have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      change χ4 (3 : ZMod 4) * χ4 (3 : ZMod 4) = 1
      rw [χ4, MulChar.ringHomComp_apply, hv]; norm_num
  · rw [MulChar.map_nonunit χ4 hu, MulChar.map_nonunit (1 : DirichletCharacter ℂ 4) hu, zero_mul]

private lemma χ4_isPrimitive : χ4.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : χ4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level χ4
  have hpos : 0 < χ4.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ4)
  have hne1 : χ4.conductor ≠ 1 := by
    intro h1
    exact χ4_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  have hne2 : χ4.conductor ≠ 2 := by
    intro h2
    obtain ⟨hd, χ₀, hχ₀⟩ := DirichletCharacter.factorsThrough_conductor χ4
    have htriv : χ₀ = 1 := by
      have hgen : ∀ (m : ℕ) (ψ : DirichletCharacter ℂ m), m = 2 → ψ = 1 := by
        rintro m ψ rfl
        apply DFunLike.ext
        intro x
        by_cases hu : IsUnit x
        · fin_cases x
          · change IsUnit (0 : ZMod 2) at hu
            exact absurd hu (by decide)
          · change ψ (1 : ZMod 2) = (1 : DirichletCharacter ℂ 2) (1 : ZMod 2)
            simp
        · rw [MulChar.map_nonunit ψ hu, MulChar.map_nonunit (1 : DirichletCharacter ℂ 2) hu]
      exact hgen χ4.conductor χ₀ h2
    rw [htriv, DirichletCharacter.changeLevel_one] at hχ₀
    exact χ4_ne_one hχ₀
  have hle : χ4.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne3 : χ4.conductor ≠ 3 := by
    intro h3; rw [h3] at hdvd; norm_num at hdvd
  omega

private lemma L4_differentiable : Differentiable ℂ L4 :=
  DirichletCharacter.differentiable_LFunction χ4_ne_one

private lemma xi4_differentiable : Differentiable ℂ xi4 :=
  DirichletCharacter.differentiable_completedLFunction χ4_ne_one

private lemma L4_eq_xi4_div_gammaℝ (s : ℂ) :
    L4 s = xi4 s / Complex.Gammaℝ (s + 1) := by
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ4 s (Or.inr (by norm_num))
  rwa [χ4_odd.gammaFactor_def] at h

private lemma xi4_eq_L4_mul_gammaℝ {s : ℂ} (hs : -1 < s.re) :
    xi4 s = L4 s * Complex.Gammaℝ (s + 1) := by
  have hne : Complex.Gammaℝ (s + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [L4_eq_xi4_div_gammaℝ, div_mul_cancel₀ _ hne]

/- ### Step 1: Alternating series representation, positivity on (0, ∞), and polynomial bound -/

/-- The k-th grouped term of the alternating Dirichlet series for χ4. -/
noncomputable def altTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)

private lemma altTerm_eq_integral (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    altTerm k s = s * ∫ t in ((4 * k + 1 : ℕ) : ℝ)..((4 * k + 3 : ℕ) : ℝ),
      (t : ℂ) ^ (-(s + 1)) := by
  let a : ℝ := (4 * k + 1 : ℕ)
  let b : ℝ := (4 * k + 3 : ℕ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; norm_cast; omega
  have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  have hderiv : ∀ t ∈ 𝔉        a b,
      HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    rw [𝒹              hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 := (hasDerivAt_ofReal_cpow_const htpos.ne' (neg_ne_zero.mpr hsne)).neg
    have heq : -(-s * (t : ℂ) ^ (-s - 1)) = s * (t : ℂ) ^ (-(s + 1)) := by
      rw [← neg_mul, neg_neg, show (-s - 1 : ℂ) = -(s + 1) by ring]
    exact h1.congr_deriv heq
  have hint : IntervalIntegrable (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [𝒹              hab]
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    exact ((continuousAt_const).mul
      (į                                      t (-(s + 1)) (Or.inr htpos.ne'))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [altTerm]
  calc
    ((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)
        = -((b : ℂ) ^ (-s)) - -((a : ℂ) ^ (-s)) := by
          dsimp [a, b]; push_cast; ring
    _ = s * ∫ t in a..b, (t : ℂ) ^ (-(s + 1)) := hftc.symm

private lemma norm_altTerm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖altTerm k s‖ ≤ 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  rw [altTerm_eq_integral k hs, norm_mul]
  let a : ℝ := (4 * k + 1 : ℕ)
  let b : ℝ := (4 * k + 3 : ℕ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; norm_cast; omega
  have hba : |b - a| = 2 := by
    dsimp [a, b]; push_cast; rw [show (4 * (k : ℝ) + 3) - (4 * (k : ℝ) + 1) = 2 by ring]; norm_num
  have hbound : ∀ t ∈ ā        a b,
      ‖(t : ℂ) ^ (-(s + 1))‖ ≤ a ^ (-(s.re + 1)) := by
    intro t ht
    rw [𝔤              hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1.le
    rw [𝒶                                   htpos, neg_re, add_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos ha ht.1.le (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hba] at hint
  calc
    ‖s‖ * ‖∫ t in a..b, (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * (a ^ (-(s.re + 1)) * 2) := mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = 2 * ‖s‖ * a ^ (-(s.re + 1)) := by ring

private lemma summable_altTerm_bound {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (δ + 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsub : Summable (fun k : ℕ => (((4 * k + 1 : ℕ) : ℝ) ^ (δ + 1))⁻¹) :=
    hsum.comp_injective (i := fun k : ℕ => 4 * k + 1) (fun a b h => by dsimp only at h; omega)
  refine hsub.congr fun k => ?_
  rw [Real.rpow_neg (𝒰               (4 * k + 1))]

private lemma differentiableOn_altSum :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, altTerm k s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀pos : 0 < s₀.re := hs₀
  set δ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := half_pos hs₀pos
  have hdiff_ball : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, altTerm k s) (Metric.ball s₀ δ) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => 2 * (‖s₀‖ + δ) * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)))
      ((summable_altTerm_bound hδ).mul_left _)
      (fun k => ?_) Metric.isOpen_ball (fun k w hw => ?_)
    · refine Differentiable.differentiableOn ?_
      have h1 : 0 < (((4 * k + 1 : ℕ) : ℂ)).re := by simp; positivity
      have h2 : 0 < (((4 * k + 3 : ℕ) : ℂ)).re := by simp; positivity
      intro z
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).sub
        ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2))
    · have hwre : δ ≤ w.re := by
        have h1 : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          simpa [𝓚             ] using 𝒲                      (w - s₀)
        have h2 : ‖w - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        linarith
      have hwnorm : ‖w‖ ≤ ‖s₀‖ + δ := by
        have h2 : ‖w - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ ≤ ‖s₀‖ + δ := by linarith
      have h1 := norm_altTerm_le k (lt_of_lt_of_le hδ hwre)
      have hpow : ((4 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) ≤
          ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) :=
        𝓗                                (by norm_cast; omega) (by linarith)
      calc
        ‖altTerm k w‖ ≤ 2 * ‖w‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) := h1
        _ ≤ 2 * (‖s₀‖ + δ) * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
          exact mul_le_mul (by linarith) hpow (by positivity) (by positivity)
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).differentiableWithinAt

private lemma L4_eq_altSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    L4 s = ∑' k : ℕ, altTerm k s := by
  rw [L4, DirichletCharacter.LFunction_eq_LSeries χ4 hs]
  have hsumL : LSeriesSummable (fun n : ℕ => χ4 (n : ZMod 4)) s :=
    ZMod.LSeriesSummable_of_one_lt_re χ4 hs
  have hsumAlt : Summable (fun k : ℕ => altTerm k s) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)))
      ((summable_altTerm_bound (by linarith)).mul_left _) (fun k => norm_altTerm_le k (by linarith))
  have hpart : ∀ K : ℕ,
      ∑ n ∈ 𝒪            (4 * K), LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s n =
      ∑ k ∈ 𝒪            K, altTerm k s := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 4 * (K + 1) = 4 * K + 4 by ring, ľ                   , ih, 𝓃                    ]
      have h0 : χ4 ((4 * K : ℕ) : ZMod 4) = 0 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h1 : χ4 ((4 * K + 1 : ℕ) : ZMod 4) = 1 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h2 : χ4 ((4 * K + 2 : ℕ) : ZMod 4) = 0 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h3 : χ4 ((4 * K + 3 : ℕ) : ZMod 4) = -1 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      simp only [𝓃                    , ļ                    , zero_add, add_zero]
      simp only [LSeries.term_of_ne_zero (show 4 * K + 1 ≠ 0 by omega),
        LSeries.term_of_ne_zero (show 4 * K + 2 ≠ 0 by omega),
        LSeries.term_of_ne_zero (show 4 * K + 3 ≠ 0 by omega)]
      have ht0 : LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s (4 * K) = 0 := by
        by_cases hK : 4 * K = 0
        · simp [hK]
        · rw [LSeries.term_of_ne_zero hK, h0, zero_div]
      rw [ht0, h1, h2, h3]
      simp only [zero_add, altTerm, div_eq_mul_inv, cpow_neg]
      ring
  have ht1 : Tendsto (fun K : ℕ => ∑ n ∈ 𝒪            (4 * K),
      LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s n) atTop (𝓝 (LSeries (fun n : ℕ => χ4 (n : ZMod 4)) s)) :=
    hsumL.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have ht2 : Tendsto (fun K : ℕ => ∑ k ∈ 𝒪            K, altTerm k s) atTop
      (𝓝 (∑' k : ℕ, altTerm k s)) :=
    hsumAlt.hasSum.tendsto_sum_nat
  simp_rw [hpart] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma L4_eq_altSum {s : ℂ} (hs : 0 < s.re) :
    L4 s = ∑' k : ℕ, altTerm k s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have han1 : AnalyticOnNhd ℂ L4 {z : ℂ | 0 < z.re} :=
    L4_differentiable.differentiableOn.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => ∑' k : ℕ, altTerm k z) {z : ℂ | 0 < z.re} :=
    differentiableOn_altSum.analyticOnNhd hopen
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : L4 =ᶠ[𝓝 (2 : ℂ)] (fun z => ∑' k : ℕ, altTerm k z) := by
    refine 𝒽                       
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)) ?_
    intro z hz
    exact L4_eq_altSum_of_one_lt_re hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconv.isPreconnected h2 hev hs

private lemma L4_real_pos {σ : ℝ} (hσ : 0 < σ) :
    ∃ x : ℝ, 0 < x ∧ L4 (σ : ℂ) = (x : ℂ) ∧
      ((1 : ℝ) - (3 : ℝ) ^ (-σ) ≤ x) := by
  rw [L4_eq_altSum (by simpa using hσ)]
  have hterm : ∀ k : ℕ, altTerm k (σ : ℂ) =
      (((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) : ℝ) := by
    intro k
    dsimp [altTerm]
    rw [Đ                 , 𝕟                   (by positivity),
      𝕟                   (by positivity), 𝔑                     , 𝔑                     ,
      𝔧                 ]
  simp_rw [hterm]
  rw [← ď                  ]
  have hsum : Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ)) := by
    have hC : Summable (fun k : ℕ => altTerm k (σ : ℂ)) :=
      Summable.of_norm_bounded
        (g := fun k : ℕ => 2 * ‖(σ : ℂ)‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)))
        ((summable_altTerm_bound hσ).mul_left _)
        (fun k => by simpa using norm_altTerm_le k (s := (σ : ℂ)) (by simpa using hσ))
    have hre := 𝖆.summable             hC
    refine hre.congr fun k => ?_
    simp [hterm k]
  have hnn : ∀ k : ℕ, 0 ≤ ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) := by
    intro k
    have hlt : ((4 * k + 3 : ℕ) : ℝ) ^ (-σ) < ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) :=
      𝕐                        (by positivity) (by norm_cast; omega) (by linarith)
    linarith
  have h0pos : 0 < ((4 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * 0 + 3 : ℕ) : ℝ) ^ (-σ) := by
    have hlt : ((4 * 0 + 3 : ℕ) : ℝ) ^ (-σ) < ((4 * 0 + 1 : ℕ) : ℝ) ^ (-σ) :=
      𝕐                        (by positivity) (by norm_cast) (by linarith)
    linarith
  refine ⟨∑' k : ℕ, (((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ)),
    hsum.tsum_pos hnn 0 h0pos, rfl, ?_⟩
  have hle := hsum.le_tsum 0 (fun k _ => hnn k)
  simpa using hle

private lemma L4_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : L4 (σ : ℂ) ≠ 0 := by
  obtain ⟨x, hxpos, hxeq, _⟩ := L4_real_pos hσ
  rw [hxeq, ne_eq, ĕ                     ]
  exact hxpos.ne'

lemma norm_L4_le_of_re_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, δ ≤ s.re → ‖L4 s‖ ≤ C * ‖s‖ := by
  have hsum : Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))) :=
    summable_altTerm_bound hδ
  let S := ∑' k : ℕ, ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))
  have hSpos : 0 < S := hsum.tsum_pos (fun k => by positivity) 0 (by positivity)
  refine ⟨2 * S, by positivity, fun s hs => ?_⟩
  rw [L4_eq_altSum (by linarith)]
  have hnorm_sum : Summable (fun k : ℕ => 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))) :=
    hsum.mul_left _
  have hle : ∀ k : ℕ, ‖altTerm k s‖ ≤ 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ)) := by
    intro k
    refine (norm_altTerm_le k (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (𝓗                                (by norm_cast; omega) (by linarith)) (by positivity)
  have h1 := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hnorm_sum hle).norm
  have h2 := Summable.tsum_le_tsum hle (Summable.of_norm_bounded hnorm_sum hle).norm hnorm_sum
  calc
    ‖∑' k : ℕ, altTerm k s‖ ≤ ∑' k : ℕ, ‖altTerm k s‖ := h1
    _ ≤ ∑' k : ℕ, 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ)) := h2
    _ = 2 * ‖s‖ * S := tsum_mul_left
    _ = (2 * S) * ‖s‖ := by ring

private lemma differentiableAt_conj_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ z)) :
    DifferentiableAt ℂ (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) z := by
  have h1 := hf.hasDerivAt
  have h2 : HasDerivAt (fun w => starRingEnd ℂ (f (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv f (starRingEnd ℂ z))) z := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at h1 ⊢
    have hconj0 : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (𝓆.tendsto                       (0 : ℂ)).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht => by
          simp only [Set.mem_compl_iff, 𝔡                    ] at ht ⊢
          exact (map_ne_zero (starRingEnd ℂ)).mpr ht
    have hcomp := (𝓆.tendsto                       _).comp (h1.comp hconj0)
    refine hcomp.congr fun t => ?_
    simp only [𝕖                  , smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
      𝓊                ]
  exact h2.differentiableAt

private lemma L4_conj (s : ℂ) : L4 (starRingEnd ℂ s) = starRingEnd ℂ (L4 s) := by
  have hopen : IsOpen (𝔈        : Set ℂ) := isOpen_univ
  have hconj_diff : Differentiable ℂ (fun z => starRingEnd ℂ (L4 (starRingEnd ℂ z))) :=
    fun z => differentiableAt_conj_comp (L4_differentiable (starRingEnd ℂ z))
  have han1 : AnalyticOnNhd ℂ L4 𝔈        := L4_differentiable.differentiableOn.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (L4 (starRingEnd ℂ z))) 𝔈        :=
    hconj_diff.differentiableOn.analyticOnNhd hopen
  have hev : L4 =ᶠ[𝓝 (2 : ℂ)] (fun z => starRingEnd ℂ (L4 (starRingEnd ℂ z))) := by
    refine 𝒽                       
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 0 < (2 : ℂ).re)) ?_
    intro z hz
    dsimp only
    have hzc : 0 < (starRingEnd ℂ z).re := by simpa using hz
    rw [L4_eq_altSum hz, L4_eq_altSum hzc]
    have hsum : Summable (fun k : ℕ => altTerm k (starRingEnd ℂ z)) :=
      Summable.of_norm_bounded
        (g := fun k : ℕ => 2 * ‖starRingEnd ℂ z‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-((starRingEnd ℂ z).re + 1)))
        ((summable_altTerm_bound hzc).mul_left _) (fun k => norm_altTerm_le k hzc)
    have hconj_tsum : ∑' k : ℕ, starRingEnd ℂ (altTerm k (starRingEnd ℂ z)) =
        starRingEnd ℂ (∑' k : ℕ, altTerm k (starRingEnd ℂ z)) :=
      (hsum.hasSum.map (starRingEnd ℂ).toAddMonoidHom 𝓆                      ).tsum_eq
    rw [← hconj_tsum]
    refine tsum_congr fun k => ?_
    dsimp [altTerm]
    have hnat_conj : ∀ m : ℕ, ((m : ℂ) ^ (-z)) = starRingEnd ℂ ((m : ℂ) ^ (-(starRingEnd ℂ z))) := by
      intro m
      have harg : 𝖏           ((m : ℝ) : ℂ) ≠ Real.pi := by
        rw [𝕀                            (𝒰               m)]; exact 𝓓.ne          
      have h1 := 𝕭                 ((m : ℝ) : ℂ) (-(starRingEnd ℂ z)) harg
      simp only [𝔑                     , map_natCast, map_neg, 𝓊                ] at h1
      exact h1
    rw [map_sub, hnat_conj (4 * k + 1), hnat_conj (4 * k + 3)]
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ
    (𝓏            (2 : ℂ)) hev (𝓏            (starRingEnd ℂ s))
  simpa using heq

lemma xi4_functional_eq (s : ℂ) :
    xi4 (1 - s) = (4 : ℂ) ^ (s - 1 / 2) * xi4 s := by
  have hfe := χ4_isPrimitive.completedLFunction_one_sub s
  rw [χ4_inv] at hfe
  have hhalf_ne : xi4 (1 / 2 : ℂ) ≠ 0 := by
    rw [xi4_eq_L4_mul_gammaℝ (by norm_num)]
    have hL : L4 (1 / 2 : ℂ) ≠ 0 := by
      simpa using L4_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
    have hG : Complex.Gammaℝ ((1 / 2 : ℂ) + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    exact mul_ne_zero hL hG
  have hroot : DirichletCharacter.rootNumber χ4 = 1 := by
    have h0 := χ4_isPrimitive.completedLFunction_one_sub (1 / 2 : ℂ)
    rw [χ4_inv] at h0
    have h1 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
    have h2 : (1 / 2 : ℂ) - 1 / 2 = 0 := by norm_num
    rw [h1, h2, ī                , one_mul] at h0
    have h3 : (DirichletCharacter.rootNumber χ4 - 1) * xi4 (1 / 2 : ℂ) = 0 := by
      dsimp [xi4] at hhalf_ne ⊢
      linear_combination -h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hhalf_ne)
  dsimp [xi4] at hfe ⊢
  rw [hfe, hroot, mul_one]

lemma xi4_conj (s : ℂ) : xi4 (starRingEnd ℂ s) = starRingEnd ℂ (xi4 s) := by
  have hconj_diff : Differentiable ℂ (fun z => starRingEnd ℂ (xi4 (starRingEnd ℂ z))) :=
    fun z => differentiableAt_conj_comp (xi4_differentiable (starRingEnd ℂ z))
  have han1 : AnalyticOnNhd ℂ xi4 𝔈        := xi4_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (xi4 (starRingEnd ℂ z))) 𝔈        :=
    hconj_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hev : xi4 =ᶠ[𝓝 (2 : ℂ)] (fun z => starRingEnd ℂ (xi4 (starRingEnd ℂ z))) := by
    refine 𝒽                       
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 0 < (2 : ℂ).re)) ?_
    intro z hz
    dsimp only
    have hzre : 0 < z.re := hz
    have hzc : 0 < (starRingEnd ℂ z).re := by simpa using hzre
    rw [xi4_eq_L4_mul_gammaℝ (by linarith), xi4_eq_L4_mul_gammaℝ (by linarith), map_mul,
      L4_conj, 𝓊                ]
    congr 1
    simp only [Complex.Gammaℝ_def, map_mul, ← Ĺ                 ]
    have harg : 𝖏           (Real.pi : ℂ) ≠ Real.pi := by
      rw [𝕀                            𝓓.le          ]; exact 𝓓.ne          
    have hpi_conj : (Real.pi : ℂ) ^ (-(z + 1) / 2) =
        starRingEnd ℂ ((Real.pi : ℂ) ^ (-((starRingEnd ℂ z) + 1) / 2)) := by
      have h1 := 𝕭                 (Real.pi : ℂ) (-((starRingEnd ℂ z) + 1) / 2) harg
      simp only [𝓘                  , map_div₀, map_neg, map_add, map_one, map_ofNat,
        𝓊                ] at h1
      exact h1
    rw [hpi_conj]
    simp [map_div₀, map_add, map_one, map_ofNat]
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ
    (𝓏            (2 : ℂ)) hev (𝓏            (starRingEnd ℂ s))
  simpa using heq

end OMA.ChebyshevZeroCount

namespace ChebCopyR1

end ChebCopyR1

open Complex Filter Metric MeromorphicOn

namespace OMA.ChebyshevZeroCount

open scoped ArithmeticFunction.Moebius in
/-- On a line of absolute convergence the Möbius-twisted inverse series is uniformly bounded. -/
lemma norm_LFunction_two_lower (χ : DirichletCharacter ℂ 4) :
    ∃ b : ℝ, 0 < b ∧ ∀ s : ℂ, s.re = 2 → b ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let f : ℕ → ℂ := (fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (μ n : ℂ))
  have hsum : LSeriesSummable f 2 := DirichletCharacter.LSeriesSummable_mul χ
    (𝖉.mpr                                              (by norm_num))
  let B := 1 + ∑' n, ‖LSeries.term f 2 n‖
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨1 / B, by positivity, fun s hs => ?_⟩
  have h1 : 1 < s.re := by linarith
  have hnorm (n : ℕ) : ‖LSeries.term f s n‖ = ‖LSeries.term f 2 n‖ := by
    simp [LSeries.norm_term_eq, hs]
  have hsum' : Summable (fun n => ‖LSeries.term f s n‖) := by
    simpa only [hnorm] using (hsum.norm : Summable (fun n => ‖LSeries.term f 2 n‖))
  have hbound : ‖LSeries f s‖ ≤ B := by
    calc
      _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum'
      _ ≤ B := by simp only [hnorm, B]; linarith
  have hp := congrArg (fun z : ℂ => ‖z‖) (DirichletCharacter.LSeries.mul_mu_eq_one χ h1)
  change ‖LSeries (fun n : ℕ => (χ n : ℂ)) s * LSeries f s‖ = ‖(1 : ℂ)‖ at hp
  rw [norm_mul, norm_one] at hp
  rw [DirichletCharacter.LFunction_eq_LSeries χ h1, div_le_iff₀ hB, ← hp]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

/-- Jensen's inequality on two concentric disks inside the half-plane of polynomial growth. -/
theorem disk_zero_count {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hgrowth : ∀ z : ℂ, 1/8 ≤ z.re → ‖f z‖ ≤ A * ‖z‖)
    (hlower : ∀ s : ℂ, s.re = 2 → b ≤ ‖f s‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ((∑ᶠ z, divisor f (closedBall (2 + I * (t : ℂ)) (11/6)) z : ℤ) : ℝ)
        ≤ C * 𝒞        (|t| + 2) := by
  let K := max 1 ((2 * A + 1) / b)
  let D := 𝒞        ((15/8 : ℝ) / (11/6))
  have hD : 0 < D := 𝒾            (by norm_num)
  have hK : 1 ≤ K := le_max_left _ _
  have hlogK : 0 ≤ 𝒞        K := 𝒴               hK
  have hlog2 : 0 < 𝒞        2 := 𝒾            (by norm_num)
  refine ⟨(𝒞        K / 𝒞        2 + 1) / D, by positivity, fun t => ?_⟩
  let c : ℂ := 2 + I * (t : ℂ)
  have hc : c.re = 2 := by simp [c]
  have hc_bound : ‖c‖ ≤ 2 + |t| := by
    simpa [c] using norm_add_le (2 : ℂ) (I * (t : ℂ))
  let M := (2 * A + 1) * (|t| + 2)
  have ht := abs_nonneg t
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [mul_nonneg hA.le ht]
  have hsphere : ∀ z ∈ sphere c |(15/8 : ℝ)|, ‖f z‖ ≤ M := by
    intro z hz
    have hr : ‖z - c‖ = 15/8 := by simpa [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0 : ℝ) < 15/8)] using hz
    have hdist := 𝒲                      (z - c)
    have hzre : 1/8 ≤ z.re := by
      rw [hr, sub_re, hc] at hdist
      linarith [(abs_le.mp hdist).1]
    have hzle := norm_add_le (z - c) c
    rw [sub_add_cancel, hr] at hzle
    refine (hgrowth z hzre).trans ?_
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_left (hzle.trans (by linarith : 15/8 + ‖c‖ ≤ 15/8 + (2 + |t|))) hA.le,
      mul_nonneg hA.le ht]
  have j := AnalyticOnNhd.sum_divisor_le (f := f) (c := c)
    (r := (11/6 : ℝ)) (R := (15/8 : ℝ)) (by norm_num) (by norm_num) hM
    (fun z _ => hf.analyticAt z) (norm_pos_iff.mp (hb.trans_le (hlower c hc))) hsphere
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 11/6)] at j
  refine j.trans ?_
  have ht2 : 0 < |t| + 2 := by positivity
  have hratio : M / ‖f c‖ ≤ K * (|t| + 2) := by
    calc
      M / ‖f c‖ ≤ M / b := div_le_div_of_nonneg_left (by linarith) hb (hlower c hc)
      _ = (2 * A + 1) / b * (|t| + 2) := by dsimp [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht2.le
  have hratio_pos : 0 < M / ‖f c‖ := div_pos (by linarith) (hb.trans_le (hlower c hc))
  have hlog := 𝒵               hratio_pos hratio
  rw [𝔳            (by linarith : K ≠ 0) ht2.ne'] at hlog
  have htlog : 𝒞        2 ≤ 𝒞        (|t| + 2) := 𝒵               (by norm_num) (by linarith)
  have hscale := mul_le_mul_of_nonneg_left htlog (div_nonneg hlogK hlog2.le)
  rw [div_mul_cancel₀ _ hlog2.ne'] at hscale
  change 𝒞        (M / ‖f c‖) / D ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD]
  linarith

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset

/-- The divisor sum on a disk controls the multiplicities in any finite subset. -/
lemma subset_count_le_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {r : ℝ}
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, z ∈ closedBall c r) :
    (∑ z ∈ Z, ((analyticOrderAt f z).toNat : ℤ)) ≤ ∑ᶠ z, divisor f (closedBall c r) z := by
  classical
  let B := closedBall c r
  let d := divisor f B
  have hfin := d.finiteSupport (isCompact_closedBall c r)
  let W := Z ∪ hfin.toFinset
  have ha : AnalyticOnNhd ℂ f B := fun z _ => hf.analyticAt z
  have heq (z : ℂ) (hz : z ∈ Z) : ((analyticOrderAt f z).toNat : ℤ) = d z := by
    dsimp [d]
    rw [ha.divisor_apply (hZ z hz)]
    cases analyticOrderAt f z using ENat.recTopCoe <;> rfl
  calc
    _ = ∑ z ∈ Z, d z := sum_congr rfl heq
    _ ≤ ∑ z ∈ W, d z := sum_le_sum_of_subset_of_nonneg (subset_union_left) fun z _ _ =>
      ha.divisor_nonneg z
    _ = _ := (finsum_eq_sum_of_support_subset _ (s := W) (fun z hz =>
      mem_union_right _ (hfin.mem_toFinset.mpr hz))).symm

lemma criticalPoint_mem_disk (t γ : ℝ) (h : |γ - t| ≤ 1) :
    (1/2 + (γ : ℂ) * I : ℂ) ∈ closedBall (2 + I * (t : ℂ)) (11/6) := by
  rw [mem_closedBall, dist_eq_norm, ← 𝕙            (show 0 ≤ (11/6 : ℝ) by norm_num),
    ę               , Real.sqrt_le_sqrt_iff (sq_nonneg _), 𝓎                   ]
  simp
  nlinarith [sq_nonneg (γ-t), (abs_le.mp h).1, (abs_le.mp h).2,
    mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (sub_nonneg.mpr (abs_le.mp h).1)]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

/-- Uniform unit-height upper bound for the critical-line zeros of the beta function.
The arbitrary finite set formulation counts multiplicities and permits both signs of the ordinate. -/
theorem critical_line_unit_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (Z : Finset ℝ), (∀ γ ∈ Z, |γ - t| ≤ 1) →
      ∑ γ ∈ Z, ((analyticOrderAt L4 (1/2 + (γ : ℂ) * I)).toNat : ℝ) ≤
        C * 𝒞        (|t| + 2) := by
  classical
  obtain ⟨A, hA, hg⟩ := norm_L4_le_of_re_ge (by norm_num : (0 : ℝ) < 1/8)
  obtain ⟨b, hb, hl⟩ := norm_LFunction_two_lower χ4
  obtain ⟨C, hC, hc⟩ := disk_zero_count L4_differentiable hA hb hg hl
  refine ⟨C, hC, fun t Z hZ => ?_⟩
  let p : ℝ ↪ ℂ := ⟨fun γ => 1/2 + (γ : ℂ) * I, fun x y h => by
    simpa using congrArg 𝓿          h⟩
  have hsub := subset_count_le_disk L4_differentiable (Z.map p)
    (c := 2 + I * (t : ℂ)) (r := 11/6) (by
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := 𝔂.mp              hz
      exact criticalPoint_mem_disk t γ (hZ _ hγ))
  rw [𝕄             ] at hsub
  refine le_trans ?_ (hc t)
  exact_mod_cast hsub

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset

private lemma log_block_bound {C : ℝ} (hC : 0 < C) (n : ℕ) :
    2*C * (𝒞        ((n : ℝ)+3))^2 / (1/4+(n : ℝ)^2) ≤
      2048*C*(1/|(n : ℝ)+3|^(3/2 : ℝ)) := by
  let a := (n : ℝ) + 3
  have ha : 1 ≤ a := by dsimp [a]; linarith [𝒰               (α := ℝ) n]
  have hap : 0 < a := by linarith
  have hd : a^2 ≤ 64*(1/4+(n : ℝ)^2) := by
    dsimp [a]; nlinarith [sq_nonneg ((n : ℝ)-1/2), sq_nonneg (n : ℝ)]
  have hlog := Real.log_le_rpow_div hap.le (by norm_num : (0 : ℝ) < 1/4)
  have hlog' : (𝒞        a)^2 ≤ 16 * a^(1/2 : ℝ) := by
    have h := pow_le_pow_left₀ (𝒴               ha) hlog 2
    rw [div_pow, ← Real.rpow_mul_natCast hap.le] at h
    norm_num at h
    linarith only [h]
  change 2*C*(𝒞        a)^2/(1/4+(n : ℝ)^2) ≤ 2048*C*(1/|a|^(3/2 : ℝ))
  rw [abs_of_pos hap, mul_one_div, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hap _)]
  have hpow : a^(1/2 : ℝ)*a^(3/2 : ℝ) = a^2 := by
    rw [← Real.rpow_add hap]; norm_num
  calc
    _ ≤ (2*C*(16*a^(1/2 : ℝ)))*a^(3/2 : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog' (by positivity)) (𝕁                hap.le _)
    _ = 32*C*a^2 := by rw [← hpow]; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd hC.le]

set_option maxHeartbeats 800000 in
/-- The extra logarithm permits the extra multiplicity factor in the mean-square estimate. -/
theorem summable_critical_multiplicity_log :
    Summable (fun γ : ℝ => ((analyticOrderAt L4 (1/2 + (γ : ℂ) * I)).toNat : ℝ) *
      𝒞        (|γ| + 2) / (1/4 + γ^2)) := by
  classical
  let m := fun γ : ℝ => ((analyticOrderAt L4 (1/2 + (γ : ℂ) * I)).toNat : ℝ)
  let w := fun γ : ℝ => m γ * 𝒞        (|γ| + 2) / (1/4 + γ^2)
  let block := fun n : ℕ => {γ : ℝ | ⌊|γ|⌋₊ = n}
  have hm (γ : ℝ) : 0 ≤ m γ := 𝒰               _
  have hw : 0 ≤ w := fun γ => div_nonneg (mul_nonneg (hm _)
    (𝒴               (by linarith [abs_nonneg γ]))) (by positivity)
  obtain ⟨C, hC, hcount⟩ := critical_line_unit_count
  let bound := fun n : ℕ => 2*C * (𝒞        ((n : ℝ)+3))^2 / (1/4+(n : ℝ)^2)
  have block_sum (n : ℕ) (Z : Finset (block n)) :
      ∑ x ∈ Z, w x.val ≤ bound n := by
    let S := Z.map (Function.Embedding.subtype (block n))
    have hn (x : ℝ) (hx : x ∈ S) : (n : ℝ) ≤ |x| ∧ |x| < n + 1 := by
      obtain ⟨z, _, rfl⟩ := mem_map.mp hx
      have hz : ⌊|z.val|⌋₊ = n := z.property
      exact (Nat.floor_eq_iff (abs_nonneg _)).mp hz
    have hp := hcount (n : ℝ) (S.filter (0 ≤ ·)) (by
      intro x hx
      obtain ⟨hx, hpos⟩ := mem_filter.mp hx
      have h := hn _ hx
      rw [abs_of_nonneg hpos] at h
      exact abs_le.mpr (by constructor <;> linarith [h.1, h.2]))
    have hneg := hcount (-(n : ℝ)) (S.filter (fun x => ¬ 0 ≤ x)) (by
      intro x hx
      obtain ⟨hx, hxneg⟩ := mem_filter.mp hx
      have h := hn _ hx
      rw [abs_of_neg (lt_of_not_ge hxneg)] at h
      exact abs_le.mpr (by constructor <;> linarith [h.1, h.2]))
    simp only [abs_neg, Nat.abs_cast] at hp hneg
    have hmass : ∑ x ∈ S, m x ≤ 2*C*𝒞        ((n : ℝ)+3) := by
      rw [← sum_filter_add_sum_filter_not S (0 ≤ ·)]
      have hL := 𝒵               (by positivity : 0 < (n : ℝ)+2)
        (by linarith : (n : ℝ)+2 ≤ (n : ℝ)+3)
      change ∑ x ∈ S.filter (0 ≤ ·), m x ≤ _ at hp
      change ∑ x ∈ S.filter (fun x => ¬ 0 ≤ x), m x ≤ _ at hneg
      nlinarith [mul_le_mul_of_nonneg_left hL hC.le]
    let k := 𝒞        ((n : ℝ)+3) / (1/4+(n : ℝ)^2)
    have hk : 0 ≤ k := div_nonneg (𝒴               (by linarith [𝒰               (α := ℝ) n]))
      (by positivity)
    have hpoint (x : ℝ) (hx : x ∈ S) : w x ≤ m x * k := by
      have hh := hn _ hx
      have hd : (n : ℝ)^2 ≤ x^2 := by
        simpa using pow_le_pow_left₀ (𝒰               (α := ℝ) n) hh.1 2
      rw [show w x = m x * (𝒞        (|x|+2)/(1/4+x^2)) by dsimp [w]; ring]
      exact mul_le_mul_of_nonneg_left (div_le_div₀
        (𝒴               (by linarith [abs_nonneg x]))
        (𝒵               (by positivity) (by linarith [hh.2])) (by positivity) (by linarith)) (hm x)
    calc
      _ = ∑ x ∈ S, w x := by simp only [S, 𝕄             ]; rfl
      _ ≤ ∑ x ∈ S, m x * k := sum_le_sum hpoint
      _ = (∑ x ∈ S, m x) * k := (sum_mul ..).symm
      _ ≤ (2*C*𝒞        ((n : ℝ)+3)) * k := mul_le_mul_of_nonneg_right hmass hk
      _ = bound n := by dsimp [bound, k]; ring
  change Summable w
  apply (summable_partition hw (s := block) (fun x => ⟨⌊|x|⌋₊, rfl, fun j (h : ⌊|x|⌋₊ = j) => h.symm⟩)).mpr
  refine ⟨fun n => summable_of_sum_le (fun (x : block n) => hw x.val) (block_sum n), ?_⟩
  have hs := (𝔱                                  3 (3/2)).mpr (by norm_num)
  refine (hs.mul_left (2048*C)).of_nonneg_of_le (fun n => tsum_nonneg (fun (x : block n) => hw x.val)) ?_
  intro n
  refine (Real.tsum_le_of_sum_le (fun (x : block n) => hw x.val) (block_sum n)).trans ?_
  exact log_block_bound hC n

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

private lemma pigeonhole_radius {X : ℝ} (hX : 0 < X) (S : Finset ℝ) :
    ∃ R ∈ Set.Icc X (2 * X), ∀ g ∈ S, X / (2 * (S.card + 1 : ℝ)) ≤ |R - g| := by
  let M : ℕ := S.card
  let Rpt : ℕ → ℝ := fun j => X + ((2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ))) * X
  let δ : ℝ := X / (2 * (M + 1 : ℝ))
  have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hδpos : 0 < δ := by positivity
  have hmem : ∀ j ∈ 𝒪            (M + 1), Rpt j ∈ Set.Icc X (2 * X) := by
    intro j hj
    have hjlt : j < M + 1 := 𝓁.mp                hj
    have hjle : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j ≤ M by omega)
    constructor
    · dsimp [Rpt]
      have : 0 ≤ (2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ)) * X := by positivity
      linarith
    · dsimp [Rpt]
      have hfrac : (2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
  have hsep : ∀ j1 j2 : ℕ, j1 ≠ j2 → 2 * δ ≤ |Rpt j1 - Rpt j2| := by
    intro j1 j2 hne
    have hdiff : Rpt j1 - Rpt j2 = (((j1 : ℝ) - (j2 : ℝ)) / (M + 1 : ℝ)) * X := by
      dsimp [Rpt]; field_simp [hM1.ne']; ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos hM1, abs_of_pos hX]
    have habs : (1 : ℝ) ≤ |(j1 : ℝ) - (j2 : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : (j1 : ℝ) + 1 ≤ (j2 : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (j2 : ℝ) + 1 ≤ (j1 : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    dsimp [δ]
    have h2δ : 2 * (X / (2 * (M + 1 : ℝ))) = (1 / (M + 1 : ℝ)) * X := by field_simp [hM1.ne']
    rw [h2δ]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs hM1.le) hX.le
  -- Every g ∈ S is within < δ of at most one j ∈ range (M + 1)
  let bad := (𝒪            (M + 1)).filter (fun j => ∃ g ∈ S, |Rpt j - g| < δ)
  have hbad_card : bad.card ≤ S.card := by
    have hchoose : ∀ j ∈ bad, ∃ g ∈ S, |Rpt j - g| < δ := fun j hj => (𝓸.mp                 hj).2
    classical
    let f : ℕ → ℝ := fun j => if hj : j ∈ bad then (hchoose j hj).choose else 0
    refine ř                            f (fun j hj => ?_) (fun j1 hj1 j2 hj2 heq => ?_)
    · simp only [𝓷             ] at hj ⊢
      dsimp [f]; rw [dif_pos hj]; exact (hchoose j hj).choose_spec.1
    · simp only [𝓷             ] at hj1 hj2
      dsimp [f] at heq
      rw [dif_pos hj1, dif_pos hj2] at heq
      by_contra hne
      have h1 := (hchoose j1 hj1).choose_spec.2
      have h2 := (hchoose j2 hj2).choose_spec.2
      rw [← heq] at h2
      have htri : |Rpt j1 - Rpt j2| ≤ |Rpt j1 - (hchoose j1 hj1).choose| +
          |Rpt j2 - (hchoose j1 hj1).choose| := by
        have := abs_sub_le (Rpt j1) (hchoose j1 hj1).choose (Rpt j2)
        rwa [abs_sub_comm (hchoose j1 hj1).choose (Rpt j2)] at this
      have hs := hsep j1 j2 hne
      linarith
  have hlt : bad.card < (𝒪            (M + 1)).card := by
    rw [ŗ                ]; dsimp [M]; omega
  obtain ⟨j, hj_mem, hj_not⟩ := œ                                        hlt
  refine ⟨Rpt j, hmem j hj_mem, fun g hg => ?_⟩
  by_contra hlt'
  push Not at hlt'
  exact hj_not (𝓸.mpr                 ⟨hj_mem, g, hg, hlt'⟩)

private lemma finite_zeros_on_Icc (a T : ℝ) :
    𝔜          {g : ℝ | a ≤ g ∧ g ≤ T ∧ L4 (1 / 2 + (g : ℂ) * Complex.I) = 0} := by
  let K : Set ℂ := (fun g : ℝ => (1 / 2 : ℂ) + (g : ℂ) * Complex.I) '' Set.Icc a T
  have hK_compact : IsCompact K := isCompact_Icc.image (by fun_prop)
  let Z : Set ℂ := {z ∈ K | L4 z = 0}
  have hZ_closed : IsClosed Z :=
    hK_compact.isClosed.inter (isClosed_eq L4_differentiable.continuous continuous_const)
  have hZ_compact : IsCompact Z := hK_compact.of_isClosed_subset hZ_closed (Set.sep_subset K _)
  have hZ_discrete : ∀ z ∈ Z, ∃ U ∈ 𝓝 z, U ∩ Z = {z} := by
    intro z hz
    have hne_all : ¬ 𝖑        L4 0 𝔈        := fun heq =>
      L4_real_ne_zero (by norm_num : (0 : ℝ) < 1) (heq (𝓏            (1 : ℂ)))
    have han : AnalyticOnNhd ℂ L4 𝔈        :=
      L4_differentiable.differentiableOn.analyticOnNhd isOpen_univ
    have hnotfreq : ¬ ∃ᶠ w in 𝓝[≠] z, L4 w = 0 := fun hfreq =>
      hne_all (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (𝓏            z) hfreq)
    rw [Ş                    , eventually_nhdsWithin_iff] at hnotfreq
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp hnotfreq
    refine ⟨U, hU_open.mem_nhds hzU, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, 𝔡                    ]
    constructor
    · rintro ⟨hwU, hwZ⟩
      by_contra hwne
      exact hU_sub w hwU hwne hwZ.2
    · rintro rfl; exact ⟨hzU, hz⟩
  have hZ_fin : Z.Finite := by
    have hopen_cov : Z ⊆ ⋃ z : Z, interior (hZ_discrete z.1 z.2).choose := fun z hz =>
      𝖒.mpr              ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hZ_discrete z hz).choose_spec.1⟩
    obtain ⟨F, hF⟩ := hZ_compact.elim_finite_subcover
      (fun z : Z => interior (hZ_discrete z.1 z.2).choose)
      (fun z => isOpen_interior) hopen_cov
    have hsub : Z ⊆ F.image Subtype.val := by
      intro w hw
      have hwU := hF hw
      simp only [𝖒             ] at hwU
      obtain ⟨z, hzF, hwint⟩ := hwU
      have hwmem : w ∈ (hZ_discrete z.1 z.2).choose ∩ Z := ⟨interior_subset hwint, hw⟩
      rw [(hZ_discrete z.1 z.2).choose_spec.2, 𝔡                    ] at hwmem
      subst hwmem
      exact 𝓷.mpr              (ŏ                       Subtype.val hzF)
    exact (F.image Subtype.val).finite_toSet.subset hsub
  have hinj : Set.InjOn (fun g : ℝ => (1 / 2 : ℂ) + (g : ℂ) * Complex.I)
      {g : ℝ | a ≤ g ∧ g ≤ T ∧ L4 (1 / 2 + (g : ℂ) * Complex.I) = 0} := by
    intro g1 _ g2 _ heq
    have := congrArg 𝓿          heq
    simpa using this
  refine Ā                          (hZ_fin.subset ?_) hinj
  rintro _ ⟨g, ⟨hg0, hgT, hgz⟩, rfl⟩
  exact ⟨⟨g, ⟨hg0, hgT⟩, rfl⟩, hgz⟩

private lemma finite_zeros_on_Ioc (T : ℝ) :
    𝔜          {g : ℝ | 0 < g ∧ g ≤ T ∧ L4 (1 / 2 + (g : ℂ) * Complex.I) = 0} :=
  (finite_zeros_on_Icc 0 T).subset (fun _ h => ⟨h.1.le,h.2⟩)

private lemma multiplicity_pos_of_zero {z : ℂ} (hz : L4 z = 0) :
    0 < (analyticOrderAt L4 z).toNat := by
  apply ENat.toNat_pos (fun h => (L4_differentiable.analyticAt z).analyticOrderAt_eq_zero.mp h hz)
  rw [ne_eq, analyticOrderAt_eq_top]
  intro hev
  have h := (L4_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (𝓏            z) hev
  exact L4_real_ne_zero (by norm_num : (0 : ℝ) < 1) (h (𝓏            (1 : ℂ)))

/-- Each unit interval above height two contains a height separated from the ordinates
of all critical-line zeros by a reciprocal logarithm. -/
theorem exists_separated_height :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 2 ≤ T → ∃ t ∈ Set.Icc T (T+1),
      ∀ γ : ℝ, L4 (1/2 + (γ : ℂ) * I) = 0 → c / 𝒞        (T+2) ≤ |t-γ| := by
  classical
  obtain ⟨C, hC, hcount⟩ := critical_line_unit_count
  have hlog2 : 0 < 𝒞        2 := 𝒾            (by norm_num)
  let K := C + 1 / 𝒞        2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1/(4*K), by positivity, fun T hT => ?_⟩
  let S : Finset ℝ := (finite_zeros_on_Ioc (T+1)).toFinset.filter (T ≤ ·)
  have hmem (γ : ℝ) : γ ∈ S ↔ γ ∈ Set.Icc T (T+1) ∧ L4 (1/2 + (γ : ℂ)*I) = 0 := by
    simp only [S, 𝓸                , 𝔇                      , 𝔹                , 𝖞          ]
    constructor
    · rintro ⟨⟨_, hu, hz⟩, hl⟩; exact ⟨⟨hl, hu⟩, hz⟩
    · rintro ⟨⟨hl, hu⟩, hz⟩; exact ⟨⟨by linarith, hu, hz⟩, hl⟩
  have hcnt := hcount T S (by
    intro γ hγ
    obtain ⟨⟨hl, hu⟩, _⟩ := (hmem γ).mp hγ
    exact abs_le.mpr (by constructor <;> linarith))
  rw [abs_of_pos (by linarith : 0 < T)] at hcnt
  have hcard : (S.card : ℝ) ≤ C * 𝒞        (T+2) := by
    refine le_trans ?_ hcnt
    calc
      _ = ∑ _γ ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := 𝓒                 fun γ hγ => by
        exact_mod_cast (show 1 ≤ (analyticOrderAt L4 (1/2 + (γ : ℂ)*I)).toNat from
          multiplicity_pos_of_zero ((hmem γ).mp hγ).2)
  have hlarge : 1 ≤ 1 / 𝒞        2 * 𝒞        (T+2) := by
    have h := 𝒵               (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ T+2)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2, one_mul]
    exact h
  have hscale : (S.card : ℝ)+1 ≤ K * 𝒞        (T+2) := by
    dsimp [K]; nlinarith
  let shift : ℝ ↪ ℝ := ⟨fun γ => γ - (T-1/4), fun _ _ h => sub_left_inj.mp h⟩
  obtain ⟨R, ⟨hR1, hR2⟩, hR⟩ := pigeonhole_radius (by norm_num : (0 : ℝ) < 1/2) (S.map shift)
  have hden : 0 < (S.card : ℝ)+1 := by positivity
  have hsep : 1/(4*K) / 𝒞        (T+2) ≤ (1/2)/(2*((S.card : ℝ)+1)) := by
    rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) (𝒾            (by linarith))) (by positivity)]
    linarith
  have hsmall : (1/2 : ℝ)/(2*((S.card : ℝ)+1)) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [𝒰               (α := ℝ) S.card]
  refine ⟨T-1/4+R, ⟨by linarith, by linarith⟩, fun γ hγ => ?_⟩
  by_cases hin : γ ∈ Set.Icc T (T+1)
  · have h := hR (shift γ) (𝔂.mpr              ⟨γ, (hmem γ).mpr ⟨hin,hγ⟩, rfl⟩)
    rw [Ř              ] at h
    change _ ≤ |R - (γ - (T-1/4))| at h
    rw [show T-1/4+R-γ = R-(γ-(T-1/4)) by ring]
    exact hsep.trans h
  · apply (hsep.trans hsmall).trans
    simp only [𝖞          , not_and_or, not_le] at hin
    rcases hin with hl | hu
    · rw [abs_of_nonneg (by linarith : 0 ≤ T-1/4+R-γ)]; linarith
    · rw [abs_of_nonpos (by linarith : T-1/4+R-γ ≤ 0)]; linarith

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset MeasureTheory Asymptotics
open scoped ArithmeticFunction

noncomputable def twistedPsi (x : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, χ4 (n : ZMod 4) * (Λ n : ℂ)

noncomputable def twistedTheta (x : ℝ) : ℂ :=
  ∑ n ∈ (𝖛          0 ⌊x⌋₊).filter 𝕘        , χ4 (n : ZMod 4) * (𝒞        n : ℂ)

private lemma norm_twist_le (n : ℕ) : ‖χ4 (n : ZMod 4) * (Λ n : ℂ)‖ ≤ Λ n := by
  rw [norm_mul, 𝒩                , 𝒦                   𝔄                                    ]
  exact mul_le_of_le_one_left 𝔄                                     (χ4.norm_le_one _)

lemma twistedPsi_sub_theta_bound :
    ∃ C : ℝ, ∀ x : ℝ, ‖twistedPsi x - twistedTheta x‖ ≤ C * 𝓉         x := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C, fun x => le_trans ?_ (hC x)⟩
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have hpr : twistedTheta x = ∑ n ∈ (𝖛          0 ⌊x⌋₊).filter 𝕘        ,
      χ4 (n : ZMod 4) * (Λ n : ℂ) := by
    apply sum_congr rfl
    intro n hn
    rw [𝖈                                          (mem_filter.mp hn).2]
  rw [hpr, twistedPsi, ← sum_filter_add_sum_filter_not _ 𝕘        , add_sub_cancel_left]
  exact (norm_sum_le ..).trans (sum_le_sum fun n _ => norm_twist_le n)

/-- Laplace transform on the half-plane of absolute convergence. -/
theorem laplace_twistedPsi {s : ℂ} (hs : 1 < s.re) :
    -deriv L4 s / L4 s = s * ∫ u in Set.Ioi (0 : ℝ),
      twistedPsi (𝒜        u) * 𝒥           (-(s * (u : ℂ))) := by
  let f : ℕ → ℂ := fun n => χ4 (n : ZMod 4) * (Λ n : ℂ)
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n => (n : ℝ)^(1 : ℝ) := by
    refine isBigO_iff.mpr ⟨𝒞        4 + 4, .of_forall fun n => ?_⟩
    rw [𝒦                   (sum_nonneg fun _ _ => norm_nonneg _), Real.rpow_one,
      𝒦                   (𝒰               n)]
    refine (sum_le_sum fun k _ => norm_twist_le k).trans ?_
    convert! Chebyshev.psi_le_const_mul_self (𝒰               (α := ℝ) n) using 1
    simp [Chebyshev.psi, ← 𝔶                             ]
  have hL : -deriv L4 s / L4 s = LSeries f s := by
    rw [L4, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ4 hs,
      DirichletCharacter.LFunction_eq_LSeries χ4 hs]
    exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ4 hs).symm
  rw [hL, LSeries_eq_mul_integral' f zero_le_one hs hO]
  congr 1
  have he : ∀ x : ℝ, ∑ k ∈ Icc 1 ⌊x⌋₊, f k = twistedPsi x := by
    intro x
    simp [twistedPsi, f, ← 𝔶                             ]
  simp_rw [he]
  have hsub := integral_comp_exp_Ioi (fun t : ℝ => twistedPsi t * (t : ℂ)^(-(s+1))) 0
  rw [Real.exp_zero] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [𝔅                , 𝔨                 , Ĭ                           (𝔢                   _),
    show 𝓾           (𝒥           (u : ℂ)) = (u : ℂ) by
      rw [← 𝔨                 , ← Ĕ                  (𝒬            u).le, 𝓫           ]]
  rw [mul_left_comm, ← 𝒻              ]
  congr 2
  ring

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset

/-- Weight of one ordinate in the even part of the explicit formula. -/
noncomputable def zeroWeight (γ : ℝ) : ℝ :=
  ((analyticOrderAt L4 (1/2 + (γ : ℂ)*I)).toNat : ℝ) / (1/4+γ^2)

lemma zeroWeight_nonneg (γ : ℝ) : 0 ≤ zeroWeight γ := by unfold zeroWeight; positivity

lemma summable_zeroWeight : Summable zeroWeight := by
  have h := summable_critical_multiplicity_log.mul_right (1/𝒞        2)
  refine h.of_nonneg_of_le zeroWeight_nonneg fun γ => ?_
  have h₂ : 0 < 𝒞        2 := 𝒾            (by norm_num)
  have hlog := 𝒵               (by norm_num : (0 : ℝ) < 2)
    (by linarith [abs_nonneg γ] : 2 ≤ |γ|+2)
  have hfac : 1 ≤ 𝒞        (|γ|+2) / 𝒞        2 := (le_div_iff₀ h₂).mpr (by simpa using hlog)
  calc
    _ ≤ zeroWeight γ * (𝒞        (|γ|+2) / 𝒞        2) :=
      le_mul_of_one_le_right (zeroWeight_nonneg _) hfac
    _ = _ := by dsimp [zeroWeight]; ring

noncomputable def cosCoeff (M γ : ℝ) : ℝ := -zeroWeight γ * (𝓔         (M*γ/2))^2 / 2
noncomputable def sinCoeff (M γ : ℝ) : ℝ := -zeroWeight γ * (𝓔         (M*γ/2))^2 * γ
noncomputable def trigTerm (M γ y : ℝ) : ℝ :=
  cosCoeff M γ * 𝓈        (γ*y) + sinCoeff M γ * 𝓇        (γ*y)
noncomputable def profile (M y : ℝ) : ℝ := ∑' γ : ℝ, trigTerm M γ y

private lemma sinc_weight_bound (M γ : ℝ) (hM : 0 < M) :
    |𝓔         (M*γ/2)| * |γ| ≤ 2/M := by
  by_cases hγ : γ = 0
  · simp only [hγ, abs_zero, mul_zero]; positivity
  have hz : M*γ/2 ≠ 0 := div_ne_zero (mul_ne_zero hM.ne' hγ) two_ne_zero
  rw [𝔣                    hz, abs_div, abs_div, abs_mul, abs_of_pos hM,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have heq : |𝓇        (M*γ/2)| / (M * |γ| / 2) * |γ| =
      |𝓇        (M*γ/2)| * (2/M) := by field_simp [hM.ne', abs_ne_zero.mpr hγ]
  rw [heq]
  exact mul_le_of_le_one_left (by positivity) (𝕰                   _)

private lemma sinc_sq_bound (z : ℝ) : |𝓔         z|^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) (𝕨                    z) 2

private lemma trigTerm_bound {M : ℝ} (hM : 0 < M) (γ y : ℝ) :
    ‖trigTerm M γ y‖ ≤ zeroWeight γ * (1/2 + 2/M) := by
  have h := sinc_weight_bound M γ hM
  have hs : |𝓔         (M*γ/2)|^2 * |γ| ≤ 2/M := by
    rw [sq, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (𝕨                    _)).trans h
  have hcos : |cosCoeff M γ| ≤ zeroWeight γ / 2 := by
    simp only [cosCoeff, abs_div, abs_mul, abs_neg, abs_of_nonneg (zeroWeight_nonneg γ), abs_pow]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact mul_le_of_le_one_right (zeroWeight_nonneg _) (sinc_sq_bound _)
  have hsin : |sinCoeff M γ| ≤ zeroWeight γ * (2/M) := by
    simp only [sinCoeff, abs_mul, abs_neg, abs_of_nonneg (zeroWeight_nonneg γ), abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (zeroWeight_nonneg _)
  calc
    _ ≤ |cosCoeff M γ * 𝓈        (γ*y)| + |sinCoeff M γ * 𝓇        (γ*y)| := abs_add_le ..
    _ ≤ |cosCoeff M γ| + |sinCoeff M γ| := by
      simp only [abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (𝕱                   _))
        (mul_le_of_le_one_right (abs_nonneg _) (𝕰                   _))
    _ ≤ _ := by linarith [hcos, hsin]

theorem uniform_profile {M : ℝ} (hM : 0 < M) :
    TendstoUniformly (fun Z : Finset ℝ => fun y => ∑ γ ∈ Z, trigTerm M γ y) (profile M) atTop :=
  tendstoUniformly_tsum (summable_zeroWeight.mul_right _) (trigTerm_bound hM)

/-- The even part is bounded by one constant for every smoothing width. -/
theorem profile_reflection_bound {M : ℝ} (hM : 0 < M) (y : ℝ) :
    |profile M y + profile M (-y)| ≤ ∑' γ, zeroWeight γ := by
  have hs (u : ℝ) : Summable (fun γ => trigTerm M γ u) :=
    Summable.of_norm_bounded (summable_zeroWeight.mul_right _) (fun γ => trigTerm_bound hM γ u)
  rw [profile, profile, ← (hs y).tsum_add (hs (-y))]
  have heq (γ : ℝ) : trigTerm M γ y + trigTerm M γ (-y) =
      -zeroWeight γ * (𝓔         (M*γ/2))^2 * 𝓈        (γ*y) := by
    simp only [trigTerm, mul_neg, 𝖙           , 𝖘           , cosCoeff]
    ring
  have hle (γ : ℝ) : ‖trigTerm M γ y + trigTerm M γ (-y)‖ ≤ zeroWeight γ := by
    rw [heq, 𝓖               ]
    simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg (zeroWeight_nonneg γ)]
    exact (mul_le_of_le_one_right (mul_nonneg (zeroWeight_nonneg _) (sq_nonneg _)) (𝕱                   _)).trans
      (mul_le_of_le_one_right (zeroWeight_nonneg _) (sinc_sq_bound _))
  exact (norm_tsum_le_tsum_norm ((hs y).add (hs (-y))).norm).trans
    (Summable.tsum_le_tsum hle ((hs y).add (hs (-y))).norm summable_zeroWeight)

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open ChebCopyR1

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

private lemma real_gamma_le_of_three_quarters_le {x : ℝ} (hx : 3 / 4 ≤ x) :
    𝕵          x ≤ 2 + (x + 1) ^ (⌈x⌉₊) := by
  have hxpos : 0 < x := by linarith
  rw [𝔛                      hxpos]
  let n : ℕ := ⌈x⌉₊
  have hxn : x ≤ (n : ℝ) := 𝓶           x
  have hn1 : 1 ≤ n := by
    have : 0 < n := 𝕢.mpr            hxpos
    omega
  have hint_x : IntegrableOn (fun t : ℝ => 𝒜        (-t) * t ^ (x - 1)) (Set.Ioi (0 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ => ‖(𝒜        (-t) : ℂ) * (t : ℂ) ^ ((x : ℂ) - 1)‖) (Set.Ioi (0 : ℝ)) :=
      (𝔮                                (s := (x : ℂ)) (by simpa using hxpos)).norm
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
    rw [norm_mul, 𝒩                , 𝒦                   (𝒬            _).le,
      𝒶                                   ht, sub_re, ofReal_re, one_re]
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), 𝒜        (-t) * t ^ (x - 1) =
      (∫ t in Set.Ioc (0 : ℝ) 1, 𝒜        (-t) * t ^ (x - 1)) +
      (∫ t in Set.Ioi (1 : ℝ), 𝒜        (-t) * t ^ (x - 1)) := by
    rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_x.mono_set 𝕜                      )
      (hint_x.mono_set (𝔊                  zero_le_one))]
  rw [hsplit]
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) 1, 𝒜        (-t) * t ^ (x - 1) ≤ 2 := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (Set.Ioc (0 : ℝ) 1) := by
      have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 4 : ℝ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1
    have hle1 : ∫ t in Set.Ioc (0 : ℝ) 1, 𝒜        (-t) * t ^ (x - 1) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 / 4 : ℝ) := by
      refine setIntegral_mono_on (hint_x.mono_set 𝕜                      ) hdom measurableSet_Ioc ?_
      intro t ht
      have htpos : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hexp : 𝒜        (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hrp : t ^ (x - 1) ≤ t ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by linarith)
      calc
        𝒜        (-t) * t ^ (x - 1) ≤ 1 * t ^ (-1 / 4 : ℝ) :=
          mul_le_mul hexp hrp (𝕁                htpos.le _) zero_le_one
        _ = t ^ (-1 / 4 : ℝ) := one_mul _
    have hval : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 / 4 : ℝ) = 4 / 3 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
      norm_num
    linarith
  have hpart2 : ∫ t in Set.Ioi (1 : ℝ), 𝒜        (-t) * t ^ (x - 1) ≤ (x + 1) ^ n := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hint_n : IntegrableOn (fun t : ℝ => 𝒜        (-t) * t ^ ((n : ℝ) - 1)) (Set.Ioi (0 : ℝ)) := by
      have h : IntegrableOn (fun t : ℝ => ‖(𝒜        (-t) : ℂ) * (t : ℂ) ^ (((n : ℝ) : ℂ) - 1)‖) (Set.Ioi (0 : ℝ)) :=
        (𝔮                                (s := ((n : ℝ) : ℂ)) (by simpa using hnpos)).norm
      refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
      rw [norm_mul, 𝒩                , 𝒦                   (𝒬            _).le,
        𝒶                                   ht, sub_re, ofReal_re, one_re]
    have hle_n : ∫ t in Set.Ioi (1 : ℝ), 𝒜        (-t) * t ^ (x - 1) ≤
        ∫ t in Set.Ioi (1 : ℝ), 𝒜        (-t) * t ^ ((n : ℝ) - 1) := by
      refine setIntegral_mono_on (hint_x.mono_set (𝔊                  zero_le_one))
        (hint_n.mono_set (𝔊                  zero_le_one)) measurableSet_Ioi ?_
      intro t ht
      exact mul_le_mul_of_nonneg_left
        (𝓗                                ht.le (by linarith)) (𝒬            _).le
    have hle_full : ∫ t in Set.Ioi (1 : ℝ), 𝒜        (-t) * t ^ ((n : ℝ) - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), 𝒜        (-t) * t ^ ((n : ℝ) - 1) := by
      refine setIntegral_mono_set hint_n ?_ (𝔊                  zero_le_one).eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (𝒬            _).le (𝕁                ht.le _)
    have hgam : ∫ t in Set.Ioi (0 : ℝ), 𝒜        (-t) * t ^ ((n : ℝ) - 1) = ((n - 1)! : ℝ) := by
      rw [← 𝔛                      hnpos]
      have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have : n = (n - 1) + 1 := (𝕻                  hn1).symm
        exact_mod_cast this
      rw [this, Real.Gamma_nat_eq_factorial]
    have hfac : ((n - 1)! : ℝ) ≤ (x + 1) ^ n := by
      have h1 : (n - 1)! ≤ n ^ n :=
        le_trans (𝖍                (Nat.sub_le n 1)) (Nat.factorial_le_pow n)
      have h2 : (n : ℝ) ≤ x + 1 := (𝓜                   hxpos.le).le
      calc
        ((n - 1)! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast h1
        _ ≤ (x + 1) ^ n := pow_le_pow_left₀ (𝒰               n) h2 n
    linarith
  linarith

private lemma norm_xi4_le_exp_R_log_R :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s - 1 / 2‖ →
      ‖xi4 s‖ ≤ 𝒜        (C * ‖s - 1 / 2‖ * 𝒞        ‖s - 1 / 2‖) := by
  obtain ⟨CL, hCLpos, hCL⟩ := norm_L4_le_of_re_ge (by norm_num : (0 : ℝ) < 1/2)
  have hright : ∃ C1 : ℝ, 0 < C1 ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ ‖s - 1 / 2‖ →
      ‖xi4 s‖ ≤ 𝒜        (C1 * ‖s - 1 / 2‖ * 𝒞        ‖s - 1 / 2‖) := by
    let C1 : ℝ := 12 * CL + 10
    refine ⟨C1, by positivity, fun s hsre hR => ?_⟩
    set R := ‖s - 1 / 2‖ with hR_def
    have hRpos : 0 < R := by linarith
    have hlogR : 1 / 2 ≤ 𝒞        R := by
      have h1 : 𝒜        (1 / 2) ≤ 2 := by
        have := 𝔯                 
        have hsq : 𝒜        (1 / 2) ^ 2 = 𝒜        1 := by
          rw [sq, ← 𝓅           ]; norm_num
        nlinarith [𝒬            (1 / 2)]
      simpa [𝓫           ] using 𝒵               (𝒬            _) (le_trans h1 hR)
    have hnorm_s : ‖s‖ ≤ 2 * R := by
      calc ‖s‖ = ‖(s - 1 / 2) + 1 / 2‖ := by ring_nf
        _ ≤ R + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * R := by norm_num; linarith
    have hsre_le : s.re ≤ 2 * R := le_trans (𝔁                  s) hnorm_s
    rw [xi4_eq_L4_mul_gammaℝ (by linarith), Complex.Gammaℝ_def, norm_mul, norm_mul]
    have hpi_le : ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ ≤ 1 := by
      rw [𝒶                                   𝓓          ]
      have hre : (-(s + 1) / 2).re ≤ 0 := by
        simp only [div_ofNat_re, neg_re, add_re, one_re]; linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [𝔒               ]) hre
    have hgam_le : ‖𝒱             ((s + 1) / 2)‖ ≤ 𝕵          ((s.re + 1) / 2) := by
      have hre_pos : 0 < ((s + 1) / 2).re := by simp only [div_ofNat_re, add_re, one_re]; linarith
      rw [ĸ                         hre_pos,
        𝔛                      (by linarith : 0 < (s.re + 1) / 2)]
      have h1 := norm_integral_le_integral_norm
        (f := fun t : ℝ => 𝒜        (-t) * (t : ℂ) ^ ((s + 1) / 2 - 1))
        (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      refine h1.trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [norm_mul, 𝒩                , 𝒦                   (𝒬            _).le,
        𝒶                                   ht]
      simp only [sub_re, div_ofNat_re, add_re, one_re]
    have hgam_bound : 𝕵          ((s.re + 1) / 2) ≤ 2 + (R + 2) ^ (⌈(s.re + 1) / 2⌉₊) := by
      have hx : 3 / 4 ≤ (s.re + 1) / 2 := by linarith
      have hle_base : (s.re + 1) / 2 + 1 ≤ R + 2 := by linarith
      refine (real_gamma_le_of_three_quarters_le hx).trans ?_
      have : ((s.re + 1) / 2 + 1) ^ ⌈(s.re + 1) / 2⌉₊ ≤ (R + 2) ^ ⌈(s.re + 1) / 2⌉₊ :=
        pow_le_pow_left₀ (by linarith) hle_base _
      linarith
    have hceil_le : (⌈(s.re + 1) / 2⌉₊ : ℝ) ≤ R + 2 := by
      have h1 := (𝓜                   (by linarith : 0 ≤ (s.re + 1) / 2)).le
      linarith
    have hpow_le : (R + 2) ^ (⌈(s.re + 1) / 2⌉₊) ≤ 𝒜        ((R + 2) * 𝒞        (R + 2)) := by
      rw [← Real.rpow_natCast, 𝕧                    (by linarith)]
      exact 𝒯.mpr               (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hceil_le (𝒴               (by linarith)))
    have hlog2 : 𝒞        (R + 2) ≤ 2 * 𝒞        R := by
      have : R + 2 ≤ R ^ 2 := by nlinarith
      calc 𝒞        (R + 2) ≤ 𝒞        (R ^ 2) := 𝒵               (by linarith) this
        _ = 2 * 𝒞        R := by rw [𝕚           ]; norm_num
    have hR2 : R + 2 ≤ 2 * R := by linarith
    have hgam_exp : 2 + (R + 2) ^ (⌈(s.re + 1) / 2⌉₊) ≤ 3 * 𝒜        (4 * R * 𝒞        R) := by
      have hexp1 : 1 ≤ 𝒜        (4 * R * 𝒞        R) :=
        𝖋               (by nlinarith)
      have hexp2 : (R + 2) ^ (⌈(s.re + 1) / 2⌉₊) ≤ 𝒜        (4 * R * 𝒞        R) := by
        refine hpow_le.trans (𝒯.mpr               ?_)
        nlinarith [𝒴               (by linarith : 1 ≤ R + 2)]
      linarith
    have hL_le : ‖L4 s‖ ≤ 2 * CL * R := by
      have h1 := (hCL s hsre).trans (mul_le_mul_of_nonneg_left hnorm_s hCLpos.le)
      linarith
    have hprod_le : ‖L4 s‖ * (‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖𝒱             ((s + 1) / 2)‖) ≤
        (6 * CL * R) * 𝒜        (4 * R * 𝒞        R) := by
      have hGtot : ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖𝒱             ((s + 1) / 2)‖ ≤
          3 * 𝒜        (4 * R * 𝒞        R) := by
        calc
          ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖𝒱             ((s + 1) / 2)‖
              ≤ 1 * (3 * 𝒜        (4 * R * 𝒞        R)) :=
                mul_le_mul hpi_le (hgam_le.trans (hgam_bound.trans hgam_exp))
                  (norm_nonneg _) zero_le_one
          _ = 3 * 𝒜        (4 * R * 𝒞        R) := one_mul _
      calc
        ‖L4 s‖ * (‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖𝒱             ((s + 1) / 2)‖)
            ≤ (2 * CL * R) * (3 * 𝒜        (4 * R * 𝒞        R)) :=
              mul_le_mul hL_le hGtot (by positivity) (by positivity)
        _ = (6 * CL * R) * 𝒜        (4 * R * 𝒞        R) := by ring
    have hlin_exp : 6 * CL * R ≤ 𝒜        (12 * CL * R * 𝒞        R) := by
      have h1 : 6 * CL * R ≤ 12 * CL * R * 𝒞        R := by
        nlinarith [mul_le_mul_of_nonneg_left hlogR (by positivity : 0 ≤ 12 * CL * R)]
      have h2 := 𝕯                   (6 * CL * R)
      exact le_trans (by linarith) (𝒯.mpr               h1)
    calc
      ‖L4 s‖ * (‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖𝒱             ((s + 1) / 2)‖)
          ≤ (6 * CL * R) * 𝒜        (4 * R * 𝒞        R) := hprod_le
      _ ≤ 𝒜        (12 * CL * R * 𝒞        R) * 𝒜        (4 * R * 𝒞        R) :=
            mul_le_mul_of_nonneg_right hlin_exp (𝒬            _).le
      _ = 𝒜        ((12 * CL + 4) * R * 𝒞        R) := by
            rw [← 𝓅           ]; congr 1; ring
      _ ≤ 𝒜        (C1 * R * 𝒞        R) := by
            refine 𝒯.mpr               ?_
            dsimp [C1]
            nlinarith [mul_nonneg hRpos.le (by linarith : 0 ≤ 𝒞        R)]
  obtain ⟨C1, hC1pos, hC1⟩ := hright
  refine ⟨C1 + 4, by positivity, fun s hR => ?_⟩
  by_cases hsre : 1 / 2 ≤ s.re
  · refine (hC1 s hsre hR).trans (𝒯.mpr               ?_)
    have hlog0 : 0 ≤ 𝒞        ‖s - 1 / 2‖ := 𝒴               (by linarith)
    nlinarith [mul_nonneg (by linarith : 0 ≤ ‖s - 1 / 2‖) hlog0]
  · push Not at hsre
    let s' : ℂ := 1 - s
    have hs're : 1 / 2 ≤ s'.re := by simp [s']; linarith
    have hs'norm : ‖s' - 1 / 2‖ = ‖s - 1 / 2‖ := by
      have : s' - 1 / 2 = -(s - 1 / 2) := by dsimp [s']; ring
      rw [this, norm_neg]
    have hfe := xi4_functional_eq s'
    have h1s' : 1 - s' = s := by dsimp [s']; ring
    rw [h1s'] at hfe
    rw [hfe, norm_mul]
    have h4pow : ‖(4 : ℂ) ^ (s' - 1 / 2)‖ ≤ 𝒜        (2 * ‖s - 1 / 2‖) := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        𝒶                                   (by norm_num : (0 : ℝ) < 4),
        𝕧                    (by norm_num : (0 : ℝ) < 4)]
      refine 𝒯.mpr               ?_
      have hlog4 : 𝒞        4 ≤ 2 := by
        have h := 𝒸                          (by norm_num : (0 : ℝ) < 2)
        have : 𝒞        (4 : ℝ) = 2 * 𝒞        2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝕚           ]; norm_num
        linarith
      have hre_le : (s' - 1 / 2).re ≤ ‖s - 1 / 2‖ := by
        rw [← hs'norm]; exact 𝔁                  _
      have hre_nn : 0 ≤ (s' - 1 / 2).re := by simp [s']; linarith
      nlinarith
    have hlogR : 1 / 2 ≤ 𝒞        ‖s - 1 / 2‖ := by
      have h1 : 𝒜        (1 / 2) ≤ 2 := by
        have := 𝔯                 
        have hsq : 𝒜        (1 / 2) ^ 2 = 𝒜        1 := by
          rw [sq, ← 𝓅           ]; norm_num
        nlinarith [𝒬            (1 / 2)]
      simpa [𝓫           ] using 𝒵               (𝒬            _) (le_trans h1 hR)
    calc
      ‖(4 : ℂ) ^ (s' - 1 / 2)‖ * ‖xi4 s'‖
          ≤ 𝒜        (2 * ‖s - 1 / 2‖) * 𝒜        (C1 * ‖s - 1 / 2‖ * 𝒞        ‖s - 1 / 2‖) := by
            rw [← hs'norm] at hR ⊢
            have h2 := hC1 s' hs're hR
            rw [hs'norm] at h2 ⊢
            exact mul_le_mul h4pow h2 (norm_nonneg _) (𝒬            _).le
      _ = 𝒜        (2 * ‖s - 1 / 2‖ + C1 * ‖s - 1 / 2‖ * 𝒞        ‖s - 1 / 2‖) :=
            (𝓅            _ _).symm
      _ ≤ 𝒜        ((C1 + 4) * ‖s - 1 / 2‖ * 𝒞        ‖s - 1 / 2‖) := by
            refine 𝒯.mpr               ?_
            nlinarith [mul_le_mul_of_nonneg_left hlogR (by linarith : 0 ≤ ‖s - 1 / 2‖)]

private lemma pow_le_two_mul_factorial (m : ℕ) : m ^ m ≤ (2 * m)! := by
  have h1 : m ^ m = ∏ _j ∈ 𝓢          (m + 1) (2 * m), m := by
    rw [ŋ                , Nat.card_Icc]
    congr 1; omega
  have h2 : ∏ _j ∈ 𝓢          (m + 1) (2 * m), m ≤ ∏ j ∈ 𝓢          (m + 1) (2 * m), j :=
    ň                    fun j hj => by
      have := (𝕊.mp              hj).1; omega
  have h3 : ∏ j ∈ 𝓢          (m + 1) (2 * m), j ≤ ∏ j ∈ 𝓢          1 (2 * m), j := by
    refine Ň                                        ?_ fun j hj _ => ?_
    · intro j hj
      simp only [𝕊             ] at hj ⊢
      omega
    · exact (𝕊.mp              hj).1
  have h4 : ∏ j ∈ 𝓢          1 (2 * m), j = (2 * m)! := by
    induction (2 * m) with
    | zero => simp
    | succ k ih =>
      rw [Ō                        (by omega), ih, 𝕼                 , mul_comm]
  omega

private lemma xi4_real_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * Real.pi ^ (-(2 * m + 1 : ℤ)) * (m : ℝ) ^ m ≤ ‖xi4 ((4 * m + 1 : ℕ) : ℂ)‖ := by
  have hsre : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ) := by positivity
  rw [xi4_eq_L4_mul_gammaℝ (by simp; linarith), Complex.Gammaℝ_def, norm_mul, norm_mul]
  obtain ⟨x, hxpos, hxeq, hxge⟩ := L4_real_pos hsre
  have hLnorm : (1 / 2 : ℝ) ≤ ‖L4 ((4 * m + 1 : ℕ) : ℂ)‖ := by
    have hxeq' : L4 ((4 * m + 1 : ℕ) : ℂ) = (x : ℂ) := by simpa using hxeq
    rw [hxeq', 𝒩                , 𝒦                   hxpos.le]
    have h3le : (3 : ℝ) ^ (-((4 * m + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      have h1 : (3 : ℝ) ^ (-((4 * m + 1 : ℕ) : ℝ)) ≤ (3 : ℝ) ^ (-1 : ℝ) :=
        𝓗                                (by norm_num) (by norm_cast; omega)
      rw [Real.rpow_neg_one] at h1
      linarith
    linarith
  have harg : (((4 * m + 1 : ℕ) : ℂ) + 1) / 2 = ((2 * m : ℕ) : ℂ) + 1 := by
    push_cast; ring
  have hG : ‖𝒱             ((((4 * m + 1 : ℕ) : ℂ) + 1) / 2)‖ = ((2 * m)! : ℝ) := by
    rw [harg, ķ                             , 𝓦                   ]
  have hpi : ‖(Real.pi : ℂ) ^ (-(((4 * m + 1 : ℕ) : ℂ) + 1) / 2)‖ =
      Real.pi ^ (-(2 * m + 1 : ℤ)) := by
    have hexp : -(((4 * m + 1 : ℕ) : ℂ) + 1) / 2 = (((-(2 * m + 1 : ℤ) : ℤ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp, 𝒶                                   𝓓          , 𝓣                , Real.rpow_intCast]
  rw [hG, hpi]
  have hfac : (m : ℝ) ^ m ≤ ((2 * m)! : ℝ) := by exact_mod_cast pow_le_two_mul_factorial m
  have hpi_pos : 0 ≤ Real.pi ^ (-(2 * m + 1 : ℤ)) := by positivity
  calc
    (1 / 2 : ℝ) * Real.pi ^ (-(2 * m + 1 : ℤ)) * (m : ℝ) ^ m
        = (1 / 2 : ℝ) * (Real.pi ^ (-(2 * m + 1 : ℤ)) * (m : ℝ) ^ m) := by ring
    _ ≤ ‖L4 ((4 * m + 1 : ℕ) : ℂ)‖ * (Real.pi ^ (-(2 * m + 1 : ℤ)) * ((2 * m)! : ℝ)) := by
          exact mul_le_mul hLnorm (mul_le_mul_of_nonneg_left hfac hpi_pos) (by positivity) (norm_nonneg _)

/- ### Step 3: Entire holomorphic logarithm and Fourier-coefficient growth bound -/

/-- Term-by-term antiderivative power series centered at 0 with value v0 at 0. -/
noncomputable def antiderivEntire (f : ℂ → ℂ) (v0 z : ℂ) : ℂ :=
  v0 + ∑' n : ℕ, (((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * z ^ (n + 1)

private lemma antiderivEntire_hasDerivAt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (v0 z : ℂ) :
    HasDerivAt (antiderivEntire f v0) (f z) z := by
  let r1 : ℝ := ‖z‖ + 1
  let r2 : ℝ := ‖z‖ + 2
  have hr1pos : 0 < r1 := by positivity
  have hr2pos : 0 < r2 := by positivity
  have hr1r2 : r1 < r2 := by dsimp [r1, r2]; linarith
  have hsum2 : Summable (fun n : ℕ => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n) := by
    have h := (𝓀                                     hf 0 (r2 : ℂ)).summable
    refine h.congr fun n => ?_
    simp [smul_eq_mul]; ring
  have htend0 : Tendsto (fun n : ℕ => ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n‖)
      atTop (𝓝 0) := by
    have h := (𝕩                     ▸ hsum2.tendsto_cofinite_zero).norm
    simpa only [norm_zero] using h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
  let b : ℕ → ℝ := fun n => ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n
  have hne_rng : (𝒪            (N + 1)).Nonempty := ⟨0, 𝓁.mpr                (𝔸            N)⟩
  let M : ℝ := max 1 ((𝒪            (N + 1)).sup' hne_rng b)
  have hM : ∀ n : ℕ, ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n ≤ M := fun n => by
    by_cases hn : n < N + 1
    · exact le_trans (𝖅              b (𝓁.mpr                hn)) (le_max_right _ _)
    · have h1 := hN n (by omega)
      rw [𝓺           , sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have h2 : ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n =
          ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n‖ := by
        symm; rw [norm_mul, norm_pow, 𝒩                , 𝒦                   hr2pos.le]
      rw [h2]
      exact le_trans h1.le (le_max_left _ _)
  let F : ℕ → ℂ → ℂ := fun n w => (((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * w ^ (n + 1)
  have hu_sum : Summable (fun n : ℕ => M * r1 * (r1 / r2) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr1pos.le hr2pos.le)
      ((div_lt_one hr2pos).mpr hr1r2)).mul_left _
  have hF_le : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r1, ‖F n w‖ ≤ M * r1 * (r1 / r2) ^ n := by
    intro n w hw
    have hw1 : ‖w‖ ≤ r1 := by
      have : ‖w‖ < r1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      exact this.le
    dsimp [F]
    rw [norm_mul, norm_mul, norm_pow]
    have hfac : ‖(((n + 1)! : ℕ) : ℂ)⁻¹‖ ≤ ‖(n ! : ℂ)⁻¹‖ := by
      rw [norm_inv, norm_inv, 𝓦                   , 𝓦                   ]
      exact inv_anti₀ (by exact_mod_cast 𝖄                 n)
        (by exact_mod_cast 𝖍                (𝖟           n))
    have hpow : ‖w‖ ^ (n + 1) ≤ r1 * r1 ^ n := by
      rw [pow_succ']
      exact mul_le_mul hw1 (pow_le_pow_left₀ (norm_nonneg _) hw1 n) (by positivity) hr1pos.le
    calc
      ‖(((n + 1)! : ℕ) : ℂ)⁻¹‖ * ‖iteratedDeriv n f 0‖ * ‖w‖ ^ (n + 1)
          ≤ ‖(n ! : ℂ)⁻¹‖ * ‖iteratedDeriv n f 0‖ * (r1 * r1 ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)) hpow
              (by positivity) (by positivity)
      _ = (‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n) * r1 * (r1 / r2) ^ n := by
            rw [norm_mul, div_pow]; field_simp [hr2pos.ne']
      _ ≤ M * r1 * (r1 / r2) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM n) hr1pos.le) (by positivity)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) r1) := fun n =>
    ((differentiable_const _).mul (differentiable_id.pow (n + 1))).differentiableOn
  have hz_ball1 : z ∈ Metric.ball (0 : ℂ) r1 := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r1]; linarith
  have hdiff_sum : DifferentiableOn ℂ (fun w => ∑' n : ℕ, F n w) (Metric.ball (0 : ℂ) r1) :=
    differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le
  have hderiv_sum := hasSum_deriv_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le hz_ball1
  have hterm_deriv : ∀ n : ℕ, deriv (F n) z = (n ! : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0 := by
    intro n
    have hd : HasDerivAt (F n)
        ((((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * (((n + 1 : ℕ) : ℂ) * z ^ n)) z := by
      have h1 := (hasDerivAt_id z).pow (n + 1)
      simpa [F, mul_one] using h1.const_mul ((((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0)
    rw [hd.deriv]
    have hfac : (((n + 1)! : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (n ! : ℂ) := by
      rw [𝕼                 , Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := 𝖎.mpr                (Nat.succ_ne_zero n)
    have hnf : (n ! : ℂ) ≠ 0 := 𝖎.mpr                (Nat.factorial_ne_zero n)
    rw [hfac, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp [hn1, hnf]
  simp_rw [hterm_deriv] at hderiv_sum
  have hval : deriv (fun w => ∑' n : ℕ, F n w) z = f z :=
    hderiv_sum.unique (𝓀                                     hf 0 z)
  have hda : HasDerivAt (fun w => ∑' n : ℕ, F n w) (f z) z := by
    rw [← hval]
    exact (hdiff_sum.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball1)).hasDerivAt
  exact hda.const_add v0

private lemma exists_entire_log {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hne : ∀ z, Q z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, 𝒥           (h z) = Q z := by
  have hld : Differentiable ℂ (fun z => deriv Q z / Q z) :=
    (hQ.deriv).div hQ hne
  let h := antiderivEntire (fun z => deriv Q z / Q z) (𝓾           (Q 0))
  have hh_deriv : ∀ z, HasDerivAt h (deriv Q z / Q z) z :=
    fun z => antiderivEntire_hasDerivAt hld _ z
  have hh_diff : Differentiable ℂ h := fun z => (hh_deriv z).differentiableAt
  have hconst : ∀ z, Q z * 𝒥           (-h z) = 1 := by
    have hQderiv : ∀ z, HasDerivAt (fun w => Q w * 𝒥           (-h w)) 0 z := fun z => by
      have hE : HasDerivAt (fun w => 𝒥           (-h w))
          (𝒥           (-h z) * -(deriv Q z / Q z)) z :=
        ((hh_deriv z).neg).cexp
      have hm : HasDerivAt (fun w => Q w * 𝒥           (-h w))
          (deriv Q z * 𝒥           (-h z) + Q z * (𝒥           (-h z) * -(deriv Q z / Q z))) z :=
        (hQ z).hasDerivAt.mul hE
      have hz0 : deriv Q z * 𝒥           (-h z) +
          Q z * (𝒥           (-h z) * -(deriv Q z / Q z)) = 0 := by
        have hqz := hne z
        field_simp [hqz]; ring
      exact hm.congr_deriv hz0
    intro z
    have h0 := is_const_of_deriv_eq_zero (fun w => (hQderiv w).differentiableAt)
      (fun w => (hQderiv w).deriv) z 0
    rw [h0]
    have hh0 : h 0 = 𝓾           (Q 0) := by simp [h, antiderivEntire]
    rw [hh0, 𝔾              , 𝕹               (hne 0), mul_inv_cancel₀ (hne 0)]
  refine ⟨h, hh_diff, fun z => ?_⟩
  have h1 := hconst z
  calc
    𝒥           (h z) = 1 * 𝒥           (h z) := (one_mul _).symm
    _ = (Q z * 𝒥           (-h z)) * 𝒥           (h z) := by rw [h1]
    _ = Q z * (𝒥           (-h z) * 𝒥           (h z)) := by ring
    _ = Q z := by rw [← 𝒻              , neg_add_cancel, 𝓽               , mul_one]

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), 𝒥           ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]
    have hne : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ 𝔉        (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => 𝒥           ((m : ℂ) * (x : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
          (𝒥           ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun x : ℝ => (m : ℂ) * (x : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := 𝕬.hasDerivAt                
        have h2 := (h0.const_mul (m : ℂ)).mul_const Complex.I
        simpa [mul_one] using h2
      have h3 := h1.cexp.div_const ((m : ℂ) * Complex.I)
      have h4 : 𝒥           ((m : ℂ) * (θ : ℂ) * Complex.I) * ((m : ℂ) * Complex.I) /
          ((m : ℂ) * Complex.I) = 𝒥           ((m : ℂ) * (θ : ℂ) * Complex.I) :=
        mul_div_cancel_right₀ _ hne
      exact h3.congr_deriv h4
    have hint : IntervalIntegrable (fun θ : ℝ => 𝒥           ((m : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : 𝒥           ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this]
      exact ģ                                m
    rw [h2pi]; simp

/-- Elementary Borel-Caratheodory coefficient bound via Fourier orthogonality on a circle. -/
private lemma norm_taylor_coeff_le_of_re_le {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ θ : ℝ, (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re ≤ M)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h c‖ * R ^ n ≤ 2 * (M - (h c).re) := by
  let a : ℕ → ℂ := fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k h c
  have hsumR : Summable (fun k : ℕ => ‖a k‖ * R ^ k) := by
    have h2R : Summable (fun k : ℕ => ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖) := by
      have hts := (𝓀                                     hh c (c + ((2 * R : ℝ) : ℂ))).summable
      have hts' : Summable (fun k : ℕ => a k * ((2 * R : ℝ) : ℂ) ^ k) := by
        refine hts.congr fun k => ?_
        simp [a, smul_eq_mul]; ring
      have hts2 := (𝓀                                     hh c (c + ((4 * R : ℝ) : ℂ))).summable
      have hts2' : Summable (fun k : ℕ => a k * ((4 * R : ℝ) : ℂ) ^ k) := by
        refine hts2.congr fun k => ?_
        simp [a, smul_eq_mul]; ring
      have htend : Tendsto (fun k : ℕ => ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
        have h := (𝕩                     ▸ hts2'.tendsto_cofinite_zero).norm
        simpa only [norm_zero] using h
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
      let b : ℕ → ℝ := fun k => ‖a k‖ * (4 * R) ^ k
      have hne_rng : (𝒪            (N + 1)).Nonempty := ⟨0, 𝓁.mpr                (𝔸            N)⟩
      let B : ℝ := max 1 ((𝒪            (N + 1)).sup' hne_rng b)
      have hB : ∀ k : ℕ, ‖a k‖ * (4 * R) ^ k ≤ B := fun k => by
        by_cases hk : k < N + 1
        · exact le_trans (𝖅              b (𝓁.mpr                hk)) (le_max_right _ _)
        · have h1 := hN k (by omega)
          rw [𝓺           , sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          have h2 : ‖a k‖ * (4 * R) ^ k = ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖ := by
            symm; rw [norm_mul, norm_pow, 𝒩                , 𝒦                   (by linarith)]
          rw [h2]; exact le_trans h1.le (le_max_left _ _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left B)
      rw [norm_mul, norm_pow, 𝒩                , 𝒦                   (by linarith)]
      have hpow : (2 * R) ^ k = (4 * R) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB k) (by positivity)
    refine h2R.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    have hrhs : ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖ = ‖a k‖ * (2 * R) ^ k := by
      rw [norm_mul, norm_pow, 𝒩                , 𝒦                   (by linarith)]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (by linarith) k) (norm_nonneg _)
  have hseries : ∀ θ : ℝ,
      h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I)) =
      ∑' k : ℕ, a k * (R : ℂ) ^ k * 𝒥           ((k : ℂ) * (θ : ℂ) * Complex.I) := fun θ => by
    have h1 := (𝓀                                     hh c
      (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).tsum_eq.symm
    rw [h1]
    refine tsum_congr fun k => ?_
    rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul, mul_pow, ← 𝕠                  ]
    dsimp [a]; ring_nf
  have hnorm_exp : ∀ (m : ℤ) (θ : ℝ), ‖𝒥           ((m : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    intro m θ
    have : (m : ℂ) * (θ : ℂ) * Complex.I = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, 𝓠                            ]
  have hint_pos : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I)) *
          𝒥           (-((m : ℂ) * (θ : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * a m * (R : ℂ) ^ m := by
    intro m
    let F : ℕ → ℝ → ℂ := fun k θ =>
      a k * (R : ℂ) ^ k * 𝒥           ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hcongr : ∀ θ : ℝ,
        h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I)) *
          𝒥           (-((m : ℂ) * (θ : ℂ) * Complex.I)) = ∑' k : ℕ, F k θ := fun θ => by
      rw [hseries θ, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      dsimp [F]
      rw [mul_assoc, ← 𝒻              ]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    have hint_tsum : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, F k θ =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine (hasSum_integral_of_summable_integral_norm (F := F)
        (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) (fun k => ?_) ?_).tsum_eq.symm
      · exact (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) 0 (2 * Real.pi)).1
      · refine (hsumR.mul_left (2 * Real.pi)).of_nonneg_of_le
          (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
        have hconst : ∀ θ : ℝ, ‖F k θ‖ = ‖a k‖ * R ^ k := fun θ => by
          dsimp [F]
          rw [norm_mul, norm_mul, norm_pow, 𝒩                , 𝒦                   hR.le,
            hnorm_exp _ θ, mul_one]
        simp_rw [hconst]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, 𝖊              ,
          sub_zero, 𝕓                     (by positivity)]
    rw [hint_tsum]
    have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ =
        if k = m then (2 * Real.pi : ℂ) * a m * (R : ℂ) ^ m else 0 := fun k => by
      dsimp [F]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      by_cases hkm : k = m
      · subst hkm; simp; ring
      · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [hne, hkm]
    simp_rw [hterm, tsum_ite_eq]
  have hint_neg :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))) *
          𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
    let G : ℕ → ℝ → ℂ := fun k θ =>
      starRingEnd ℂ (a k) * (R : ℂ) ^ k *
        𝒥           (((-((k : ℤ) + (n : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hcongr : ∀ θ : ℝ,
        starRingEnd ℂ (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))) *
          𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)) = ∑' k : ℕ, G k θ := fun θ => by
      rw [hseries θ]
      have hsθ : Summable (fun k : ℕ => a k * (R : ℂ) ^ k * 𝒥           ((k : ℂ) * (θ : ℂ) * Complex.I)) := by
        refine Summable.of_norm_bounded hsumR fun k => ?_
        rw [norm_mul, norm_mul, norm_pow, 𝒩                , 𝒦                   hR.le,
          show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          𝓠                            , mul_one]
      have hconj_tsum : starRingEnd ℂ (∑' k : ℕ, a k * (R : ℂ) ^ k * 𝒥           ((k : ℂ) * (θ : ℂ) * Complex.I)) =
          ∑' k : ℕ, starRingEnd ℂ (a k * (R : ℂ) ^ k * 𝒥           ((k : ℂ) * (θ : ℂ) * Complex.I)) :=
        (hsθ.hasSum.map (starRingEnd ℂ).toAddMonoidHom 𝓆                      ).tsum_eq.symm
      rw [hconj_tsum, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      dsimp [G]
      simp only [map_mul, map_pow, 𝓘                  , ← Ĥ               ,
        map_natCast, 𝔀             ]
      rw [mul_assoc, ← 𝒻              ]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    have hint_tsum : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, G k θ =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), G k θ := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine (hasSum_integral_of_summable_integral_norm (F := G)
        (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) (fun k => ?_) ?_).tsum_eq.symm
      · exact (Continuous.intervalIntegrable (by dsimp [G]; fun_prop) 0 (2 * Real.pi)).1
      · refine (hsumR.mul_left (2 * Real.pi)).of_nonneg_of_le
          (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
        have hconst : ∀ θ : ℝ, ‖G k θ‖ = ‖a k‖ * R ^ k := fun θ => by
          dsimp [G]
          rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, 𝒩                ,
            𝒦                   hR.le, hnorm_exp _ θ, mul_one]
        simp_rw [hconst]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, 𝖊              ,
          sub_zero, 𝕓                     (by positivity)]
    rw [hint_tsum]
    have hall0 : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), G k θ = 0 := fun k => by
      dsimp [G]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      have hne : -((k : ℤ) + (n : ℤ)) ≠ 0 := by omega
      rw [if_neg hne, mul_zero]
    simp [hall0]
  -- Combine hint_pos n and hint_neg to extract Re(h)
  have hcont_h : Continuous (fun θ : ℝ => h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))) :=
    hh.continuous.comp (by fun_prop)
  have hint_M : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (M : ℂ) * 𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_exp_int_mul_I (-(n : ℤ))
    have hne : -(n : ℤ) ≠ 0 := by omega
    rw [if_neg hne] at h1
    have h2 : (fun θ : ℝ => 𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I))) =
        (fun θ : ℝ => 𝒥           (((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
      ext θ; congr 1; push_cast; ring
    rw [h2, h1, mul_zero]
  have hint_re_n : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((M - (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
        𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)) =
      -(Real.pi : ℂ) * a n * (R : ℂ) ^ n := by
    have hsub : ∀ θ : ℝ,
        ((M - (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)) =
        (M : ℂ) * 𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)) -
          (1 / 2 : ℂ) * (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I)) *
            𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)) +
          starRingEnd ℂ (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))) *
            𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I))) := fun θ => by
      have hre := ĳ                (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I)))
      push_cast at hre ⊢
      linear_combination (1 / 2 : ℂ) * 𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)) * hre
    simp_rw [hsub]
    have hi1 : IntervalIntegrable (fun θ : ℝ => (M : ℂ) * 𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I)))
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ => h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I)) *
        𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (hcont_h.mul (by fun_prop)) _ _
    have hi3 : IntervalIntegrable (fun θ : ℝ => starRingEnd ℂ (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))) *
        𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable ((𝓆.comp                       hcont_h).mul (by fun_prop)) _ _
    rw [intervalIntegral.integral_sub hi1 ((hi2.add hi3).const_mul _),
      hint_M, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 hi3,
      hint_pos n, hint_neg]
    ring
  -- Mean value of Re(h) on the circle equals Re(h(c))
  have hint_re_0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (M - (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re) =
      2 * Real.pi * (M - (h c).re) := by
    have h0 := hint_pos 0
    simp only [𝕕            , zero_mul, neg_zero, 𝓽               , mul_one, pow_zero, a,
      Nat.factorial_zero, 𝕣           , inv_one, one_mul, iteratedDeriv_zero] at h0
    have h0re : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re = 2 * Real.pi * (h c).re := by
      have hch : IntervalIntegrable
          (fun θ : ℝ => h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
        hcont_h.intervalIntegrable 0 (2 * Real.pi)
      have hcomp := 𝖆.intervalIntegral_comp_comm             hch
      rw [h0] at hcomp
      simpa using hcomp
    have hci : IntervalIntegrable (fun _ : ℝ => M) volume 0 (2 * Real.pi) := intervalIntegrable_const
    have hcont_re : Continuous (fun θ : ℝ => (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re) :=
      𝓻.comp                     hcont_h
    have hcre : IntervalIntegrable
        (fun θ : ℝ => (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re) volume 0 (2 * Real.pi) :=
      hcont_re.intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_sub hci hcre,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, h0re]
    ring
  have hnorm_bound : Real.pi * (‖a n‖ * R ^ n) ≤ 2 * Real.pi * (M - (h c).re) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ : ℝ =>
        ((M - (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I))) (by positivity)
    rw [hint_re_n] at h1
    have hlhs : ‖-(Real.pi : ℂ) * a n * (R : ℂ) ^ n‖ = Real.pi * (‖a n‖ * R ^ n) := by
      rw [norm_mul, norm_mul, norm_neg, 𝒩                , 𝒦                   𝓓.le          ,
        norm_pow, 𝒩                , 𝒦                   hR.le, mul_assoc]
    have hrhs : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖((M - (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          𝒥           (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ =
        2 * Real.pi * (M - (h c).re) := by
      rw [← hint_re_0]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hnn : 0 ≤ M - (h (c + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re := by
        linarith [hM θ]
      rw [norm_mul, 𝒩                , 𝒦                   hnn,
        show -((n : ℂ) * (θ : ℂ) * Complex.I) = (((-(n : ℝ)) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        𝓠                            , mul_one]
    linarith
  nlinarith [𝓓          ]

/- ### Step 4: 1D Pigeonhole on [X, 2 * X] and discrete zeros -/

private lemma analyticOrderAt_finset_prod_aux {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) z) :
    analyticOrderAt (fun w => ∏ i ∈ s, F i w) z = ∑ i ∈ s, analyticOrderAt (F i) z := by
  classical
  induction s using 𝕤                   with
  | empty =>
    simp only [Ŋ                , 𝔴               ]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert a s ha ih =>
    have hFa : AnalyticAt ℂ (F a) z := hF a (𝔖                      a s)
    have hFs : AnalyticAt ℂ (fun w => ∏ i ∈ s, F i w) z :=
      𝓩                          s fun i hi => hF i (𝓮                        hi)
    have hprod_eq : (fun w => ∏ i ∈ insert a s, F i w) = F a * (fun w => ∏ i ∈ s, F i w) := by
      ext w; simp [ŉ                  ha]
    rw [hprod_eq, analyticOrderAt_mul hFa hFs, 𝕳                 ha,
      ih (fun i hi => hF i (𝓮                        hi))]

set_option maxHeartbeats 1600000 in
private theorem critical_line_zero_count_param (M_param : ℝ) (hM_param : 0 < M_param)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → L4 s ≠ 0) :
    ∃ (T : ℝ) (Z : Finset ℝ), 2 ≤ T ∧
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L4 (1 / 2 + (g : ℂ) * Complex.I) = 0) ∧
      M_param * T < ∑ g ∈ Z.filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
        ((analyticOrderAt L4 (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) := by
  classical
  -- Step 5a: All zeros of xi4 lie on Re(s) = 1/2 with Im(s) ≠ 0
  have hxi_nz_off : ∀ s : ℂ, s.re ≠ 1 / 2 → xi4 s ≠ 0 := by
    intro s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have h1s : 1 / 2 < (1 - s).re := by simp; linarith
      have hne1 : xi4 (1 - s) ≠ 0 := by
        rw [xi4_eq_L4_mul_gammaℝ (by linarith)]
        exact mul_ne_zero (hRH (1 - s) h1s) (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
      rw [xi4_functional_eq] at hne1
      exact right_ne_zero_of_mul hne1
    · rw [xi4_eq_L4_mul_gammaℝ (by linarith)]
      exact mul_ne_zero (hRH s hgt) (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  have hxi_half_ne : xi4 (1 / 2 : ℂ) ≠ 0 := by
    rw [xi4_eq_L4_mul_gammaℝ (by norm_num)]
    exact mul_ne_zero (by simpa using L4_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  -- Analytic orders of xi4 and L4 agree on Re(s) = 1/2, and are symmetric under conjugation
  have hord_xi_eq_L : ∀ g : ℝ,
      analyticOrderAt xi4 (1 / 2 + (g : ℂ) * Complex.I) =
      analyticOrderAt L4 (1 / 2 + (g : ℂ) * Complex.I) := by
    intro g
    set z : ℂ := 1 / 2 + (g : ℂ) * Complex.I
    have hre : -1 < z.re := by simp [z]; norm_num
    have hev : xi4 =ᶠ[𝓝 z] fun w => L4 w * Complex.Gammaℝ (w + 1) := by
      refine 𝒽                       
        ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hre) ?_
      intro w hw; exact xi4_eq_L4_mul_gammaℝ hw
    have hG_an : AnalyticAt ℂ (fun w => Complex.Gammaℝ (w + 1)) z := by
      have hopen : IsOpen {w : ℂ | -1 < w.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
      have hdiff : DifferentiableOn ℂ (fun w => Complex.Gammaℝ (w + 1)) {w : ℂ | -1 < w.re} := by
        intro w hw
        have hw' : -1 < w.re := hw
        have hwre : 0 < ((w + 1) / 2).re := by simp only [div_ofNat_re, add_re, one_re]; linarith
        have hGdiff : DifferentiableAt ℂ 𝒱             ((w + 1) / 2) :=
          Ī                              _ (fun m => by
            intro hm
            have := congrArg 𝖖          hm
            simp only [neg_re, natCast_re] at this
            linarith [𝒰               (α := ℝ) m])
        have hpi : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-(u + 1) / 2)) w :=
          (differentiableAt_const _).cpow
            (((differentiableAt_id.add_const 1).neg).div_const 2)
            (Or.inl (by simp; exact 𝓓          ))
        have hcomp : DifferentiableAt ℂ (fun u : ℂ => 𝒱             ((u + 1) / 2)) w :=
          hGdiff.comp w ((differentiableAt_id.add_const 1).div_const 2)
        have hmul : DifferentiableAt ℂ
            (fun u : ℂ => (Real.pi : ℂ) ^ (-(u + 1) / 2) * 𝒱             ((u + 1) / 2)) w :=
          hpi.fun_mul hcomp
        have heq : (fun u : ℂ => (Real.pi : ℂ) ^ (-(u + 1) / 2) * 𝒱             ((u + 1) / 2)) =
            (fun u : ℂ => Complex.Gammaℝ (u + 1)) := by
          ext u; simp [Complex.Gammaℝ_def]
        rw [heq] at hmul
        exact hmul.differentiableWithinAt
      exact (hdiff.analyticOnNhd hopen) z hre
    have hG_nz : Complex.Gammaℝ (z + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp [z]; norm_num)
    rw [analyticOrderAt_congr hev]
    change analyticOrderAt (L4 * fun w => Complex.Gammaℝ (w + 1)) z = analyticOrderAt L4 z
    rw [analyticOrderAt_mul (L4_differentiable.analyticAt z) hG_an,
      hG_an.analyticOrderAt_eq_zero.mpr hG_nz, add_zero]
  have hord_xi_ne_top : ∀ z : ℂ, analyticOrderAt xi4 z ≠ ⊤ := by
    intro z
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    have h0 := (xi4_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (𝓏            z) hev (𝓏            (1 / 2 : ℂ))
    exact hxi_half_ne h0
  have hord_xi_conj : ∀ g : ℝ,
      analyticOrderAt xi4 (1 / 2 - (g : ℂ) * Complex.I) =
      analyticOrderAt xi4 (1 / 2 + (g : ℂ) * Complex.I) := by
    intro g
    set z : ℂ := 1 / 2 + (g : ℂ) * Complex.I
    set zc : ℂ := 1 / 2 - (g : ℂ) * Complex.I
    have hzc : starRingEnd ℂ z = zc := by
      dsimp [z, zc]
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, 𝓘                  , 𝔀             ]
      ring
    have hzc' : starRingEnd ℂ zc = z := by
      rw [← hzc, 𝓊                ]
    have hfin := hord_xi_ne_top z
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (xi4_differentiable.analyticAt z).analyticOrderAt_ne_top.mp hfin
    let n := analyticOrderNatAt xi4 z
    have hn_eq : analyticOrderAt xi4 z = (n : ℕ∞) := (𝔃                           hfin).symm
    let fc : ℂ → ℂ := fun w => starRingEnd ℂ (f (starRingEnd ℂ w))
    have hfc_an : AnalyticAt ℂ fc zc := by
      have hdiff_on : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
        (hf_an.eventually_analyticAt).mono fun w hw => hw.differentiableAt
      obtain ⟨U, hUsub, hUopen, hzU⟩ := _root_.eventually_nhds_iff.mp hdiff_on
      have hUc_open : IsOpen (starRingEnd ℂ ⁻¹' U) := hUopen.preimage 𝓆                      
      have hzcU : zc ∈ starRingEnd ℂ ⁻¹' U := by
        change starRingEnd ℂ zc ∈ U
        rwa [hzc']
      have hdiff_c : DifferentiableOn ℂ fc (starRingEnd ℂ ⁻¹' U) := fun w hw =>
        (differentiableAt_conj_comp (hUsub _ hw)).differentiableWithinAt
      exact (DifferentiableOn.analyticOnNhd hdiff_c hUc_open) zc hzcU
    have hfcz : fc zc ≠ 0 := by
      dsimp [fc]; rw [hzc']; exact (map_ne_zero (starRingEnd ℂ)).mpr hfz
    have hfeqc : ∀ᶠ w in 𝓝 zc, xi4 w = (w - zc) ^ n • fc w := by
      have hnh : Filter.Tendsto (starRingEnd ℂ) (𝓝 zc) (𝓝 z) := by
        simpa [hzc'] using 𝓆.tendsto                       zc
      filter_upwards [hnh hfeq] with w hw
      have h1 := congrArg (starRingEnd ℂ) hw
      rw [← xi4_conj, 𝓊                , smul_eq_mul, map_mul, map_pow, map_sub,
        𝓊                , hzc] at h1
      simpa [fc, smul_eq_mul] using h1
    rw [hn_eq, (xi4_differentiable.analyticAt zc).analyticOrderAt_eq_natCast]
    exact ⟨fc, hfc_an, hfcz, hfeqc⟩
  -- Step 5b: Assume for contradiction that no cutoff T ≥ 2 has > 32 * T zeros on [1, T/2]
  by_contra hcontra
  have hbound_all : ∀ T : ℝ, 2 ≤ T →
      ∑ g ∈ ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
        ((analyticOrderAt L4 (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) ≤ M_param * T := by
    intro T hT
    by_contra hgt
    push Not at hgt
    exact hcontra ⟨T, (finite_zeros_on_Ioc T).toFinset, hT,
      fun g => (finite_zeros_on_Ioc T).mem_toFinset, hgt⟩
  -- Define unit annulus blocks B k = zeros in (k, k + 1]
  let B : ℕ → Finset ℝ := fun k =>
    ((finite_zeros_on_Ioc (k + 1 : ℝ)).toFinset).filter (fun g => (k : ℝ) < g)
  let mult : ℝ → ℕ := fun g => (analyticOrderAt L4 (1 / 2 + (g : ℂ) * Complex.I)).toNat
  have hB_mem : ∀ k g, g ∈ B k ↔ (k : ℝ) < g ∧ g ≤ (k + 1 : ℝ) ∧
      L4 (1 / 2 + (g : ℂ) * Complex.I) = 0 := by
    intro k g
    simp only [B, 𝓸                , 𝔇                      , 𝔹                ]
    constructor
    · rintro ⟨⟨_, hle, hz⟩, hgt⟩; exact ⟨hgt, hle, hz⟩
    · rintro ⟨hgt, hle, hz⟩
      exact ⟨⟨lt_of_le_of_lt (𝒰               k) hgt, hle, hz⟩, hgt⟩
  have hB_disj : Pairwise (fun k1 k2 => Disjoint (B k1) (B k2)) := by
    intro k1 k2 hne
    rw [𝔟                   ]
    intro g hg1 hg2
    have h1 := (hB_mem k1 g).mp hg1
    have h2 := (hB_mem k2 g).mp hg2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k1 + 1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (k2 + 1 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hgt
      linarith
  -- Weight of block k and cumulative count Ncount K = ∑_{k < K} w k
  let w : ℕ → ℝ := fun k => ∑ g ∈ B k, (mult g : ℝ)
  let Ncount : ℕ → ℝ := fun K => ∑ k ∈ 𝒪            K, w k
  have hw_nn : ∀ k, 0 ≤ w k := fun k => 𝓑                 fun _ _ => 𝒰               _
  have hNcount_le : ∀ K : ℕ, Ncount K ≤ w 0 + (2 * M_param) * (K : ℝ) := by
    intro K
    rcases K with _ | K
    · simp [Ncount, hw_nn 0]
    · by_cases hK0 : K = 0
      · subst hK0; simp [Ncount]; linarith
      · have hK1 : 1 ≤ K := by omega
        let T : ℝ := 2 * (K + 1 : ℝ)
        have hT2 : 2 ≤ T := by
          dsimp [T]
          have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
          linarith
        have hsum_split : Ncount (K + 1) = w 0 + ∑ k ∈ 𝒷          1 (K + 1), w k := by
          dsimp [Ncount]
          simpa using Ľ                           w (𝔸            K)
        rw [hsum_split]
        have hbi : ∑ k ∈ 𝒷          1 (K + 1), w k =
            ∑ g ∈ (𝒷          1 (K + 1)).biUnion B, (mult g : ℝ) := by
          rw [𝕪                  (fun a _ b _ hab => hB_disj hab)]
        have hsub : (𝒷          1 (K + 1)).biUnion B ⊆
            ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2) := by
          intro g hg
          obtain ⟨k, hk, hgk⟩ := 𝔬.mp                  hg
          obtain ⟨hk1, hkK⟩ := 𝕆.mp              hk
          obtain ⟨hgt, hle, hz⟩ := (hB_mem k g).mp hgk
          simp only [𝓸                , 𝔇                      , 𝔹                ]
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hk1le : (k + 1 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast hkK
          refine ⟨⟨by linarith, by dsimp [T]; linarith, hz⟩, by linarith, by dsimp [T]; linarith⟩
        have hle_T := hbound_all T hT2
        have hle_sub : ∑ g ∈ (𝒷          1 (K + 1)).biUnion B, (mult g : ℝ) ≤
            ∑ g ∈ ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
              (mult g : ℝ) :=
          Ŀ                                     hsub fun _ _ _ => 𝒰               _
        have hT64 : M_param * T = (2 * M_param) * ((K + 1 : ℕ) : ℝ) := by dsimp [T]; push_cast; ring
        linarith
  -- Step 5c: Tail convergence of ∑_{k ≥ K0} w k / k^2 ≤ 5 * C0 / K0
  let C0 : ℝ := w 0 + 2 * M_param + 1
  have hC0pos : 0 < C0 := by dsimp [C0]; linarith [hw_nn 0]
  have hsum_tail_bound : ∀ K0 : ℕ, 1 ≤ K0 →
      Summable (fun k : ℕ => w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) ∧
      ∑' k : ℕ, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 5 * C0 / (K0 : ℝ) := by
    intro K0 hK0
    have htel_all : ∀ m : ℕ,
        ∑ k ∈ 𝒪            m, (1 / ((K0 + k : ℕ) : ℝ) - 1 / ((K0 + k + 1 : ℕ) : ℝ)) =
          1 / (K0 : ℝ) - 1 / ((K0 + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ d ihd =>
        rw [𝓃                    , ihd]
        have hadd : K0 + (d + 1) = K0 + d + 1 := by omega
        rw [hadd]; ring
    have hpart_le : ∀ M : ℕ,
        ∑ k ∈ 𝒪            M, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 5 * C0 / (K0 : ℝ) := by
      intro M
      rcases M with _ | M
      · simp; positivity
      · have hstep : ∀ k : ℕ, w (K0 + k) = Ncount (K0 + k + 1) - Ncount (K0 + k) := fun k => by
          dsimp [Ncount]; rw [𝓃                    ]; ring
        have hsbp : ∑ k ∈ 𝒪            (M + 1), w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 =
            Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2 -
            Ncount K0 / (K0 : ℝ) ^ 2 +
            ∑ k ∈ 𝒪            M, Ncount (K0 + k + 1) *
              (1 / ((K0 + k : ℕ) : ℝ) ^ 2 - 1 / ((K0 + k + 1 : ℕ) : ℝ) ^ 2) := by
          induction M with
          | zero => simp [hstep]; ring
          | succ m ih =>
            rw [𝓃                    , ih, 𝓃                    , hstep (m + 1)]
            have hadd : K0 + (m + 1) = K0 + m + 1 := by omega
            rw [hadd]
            ring
        rw [hsbp]
        have hN_nonneg : 0 ≤ Ncount K0 / (K0 : ℝ) ^ 2 := by
          refine div_nonneg (𝓑                 fun _ _ => hw_nn _) (sq_nonneg _)
        have hterm_top : Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2 ≤ 2 * C0 / (K0 : ℝ) := by
          have h1 := hNcount_le (K0 + M + 1)
          have hKM : (K0 : ℝ) ≤ ((K0 + M : ℕ) : ℝ) := by exact_mod_cast 𝖌                K0 M
          have hKMpos : (0 : ℝ) < ((K0 + M : ℕ) : ℝ) := by positivity
          have hnum : Ncount (K0 + M + 1) ≤ 2 * C0 * ((K0 + M : ℕ) : ℝ) := by
            have h1' : (1 : ℝ) ≤ (K0 : ℝ) + (M : ℝ) := by
              have : (1 : ℝ) ≤ ((K0 + M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K0 + M by omega)
              simpa using this
            dsimp [C0] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          calc
            Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2
                ≤ (2 * C0 * ((K0 + M : ℕ) : ℝ)) / ((K0 + M : ℕ) : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = 2 * C0 / ((K0 + M : ℕ) : ℝ) := by field_simp [hKMpos.ne']
            _ ≤ 2 * C0 / (K0 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hKM
        have hsum_diff : ∑ k ∈ 𝒪            M, Ncount (K0 + k + 1) *
              (1 / ((K0 + k : ℕ) : ℝ) ^ 2 - 1 / ((K0 + k + 1 : ℕ) : ℝ) ^ 2) ≤
            3 * C0 / (K0 : ℝ) := by
          have htele : ∑ k ∈ 𝒪            M,
              (3 * C0) * (1 / ((K0 + k : ℕ) : ℝ) - 1 / ((K0 + k + 1 : ℕ) : ℝ)) ≤
              3 * C0 / (K0 : ℝ) := by
            rw [← ō             , htel_all M]
            have : 0 ≤ 1 / ((K0 + M : ℕ) : ℝ) := by positivity
            nlinarith [show (3 * C0) * (1 / (K0 : ℝ)) = 3 * C0 / (K0 : ℝ) by ring]
          refine le_trans ?_ htele
          refine 𝓒                 fun k _ => ?_
          set x : ℝ := ((K0 + k : ℕ) : ℝ)
          have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ K0 + k by omega)
          have hxpos : 0 < x := by linarith
          have hx1pos : 0 < x + 1 := by linarith
          have hN_le : Ncount (K0 + k + 1) ≤ C0 * (x + 1) := by
            have h1 := hNcount_le (K0 + k + 1)
            dsimp [C0, x] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          have hdiff_nn : 0 ≤ 1 / x ^ 2 - 1 / (x + 1) ^ 2 := by
            rw [sub_nonneg]; exact one_div_le_one_div_of_le (sq_pos_of_pos hxpos) (by nlinarith)
          have hcast : ((K0 + k + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
          rw [hcast]
          calc
            Ncount (K0 + k + 1) * (1 / x ^ 2 - 1 / (x + 1) ^ 2)
                ≤ (C0 * (x + 1)) * (1 / x ^ 2 - 1 / (x + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right hN_le hdiff_nn
            _ = C0 * ((2 * x + 1) / (x ^ 2 * (x + 1))) := by
                  field_simp [hxpos.ne', hx1pos.ne']; ring
            _ ≤ (3 * C0) * (1 / x - 1 / (x + 1)) := by
                  have : (3 * C0) * (1 / x - 1 / (x + 1)) = C0 * (3 / (x * (x + 1))) := by
                    field_simp [hxpos.ne', hx1pos.ne']; ring
                  rw [this]
                  refine mul_le_mul_of_nonneg_left ?_ hC0pos.le
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
        have hadd5 : 2 * C0 / (K0 : ℝ) + 3 * C0 / (K0 : ℝ) = 5 * C0 / (K0 : ℝ) := by ring
        linarith
    have hsum : Summable (fun k : ℕ => w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) :=
      summable_of_sum_range_le (fun k => div_nonneg (hw_nn _) (sq_nonneg _)) hpart_le
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart_le⟩
  -- Step 5d: Annulus-blocked canonical product P(s)
  let Fblk : ℕ → ℂ → ℂ := fun k s =>
    ∏ g ∈ B k, (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)
  let tailLog : ℕ → ℂ → ℂ := fun K0 s =>
    ∑' k : ℕ, ∑ g ∈ B (K0 + k), (mult g : ℂ) * 𝓾           (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)
  let P : ℂ → ℂ := fun s => limUnder atTop (fun N : ℕ => ∏ k ∈ 𝒪            N, Fblk k s)
  -- Local representation of P on Metric.ball (1/2) R for K0 ≥ 2 * R + 1
  have hP_local : ∀ (R : ℝ), 0 < R → ∀ (K0 : ℕ), 1 ≤ K0 → 2 * R ≤ (K0 : ℝ) →
      DifferentiableOn ℂ (tailLog K0) (Metric.ball (1 / 2 : ℂ) R) ∧
      (∀ s ∈ Metric.ball (1 / 2 : ℂ) R,
        ‖tailLog K0 s‖ ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) ∧
        P s = (∏ k ∈ 𝒪            K0, Fblk k s) * 𝒥           (tailLog K0 s)) := by
    intro R hR K0 hK0 h2R
    let termK : ℕ → ℂ → ℂ := fun k s =>
      ∑ g ∈ B (K0 + k), (mult g : ℂ) * 𝓾           (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)
    let u : ℕ → ℝ := fun k => (3 / 2 : ℝ) * R ^ 2 * (w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2)
    have hu_sum : Summable u := (hsum_tail_bound K0 hK0).1.mul_left _
    have hratio_le : ∀ k : ℕ, ∀ g ∈ B (K0 + k), ∀ s ∈ Metric.ball (1 / 2 : ℂ) R,
        ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 / 4 ∧
        ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 := by
      intro k g hg s hs
      have hgt : ((K0 + k : ℕ) : ℝ) < g := (hB_mem (K0 + k) g).mp hg |>.1
      have hKpos : (0 : ℝ) < ((K0 + k : ℕ) : ℝ) := by positivity
      have hgpos : 0 < g := hKpos.trans hgt
      have hsR : ‖s - 1 / 2‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hnorm_eq : ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ = ‖s - 1 / 2‖ ^ 2 / g ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, 𝒩                , 𝒦                   hgpos.le]
      rw [hnorm_eq]
      have hle_R : ‖s - 1 / 2‖ ^ 2 / g ^ 2 ≤ R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 := by
        refine div_le_div₀ (sq_nonneg R) (pow_le_pow_left₀ (norm_nonneg _) hsR.le 2)
          (sq_pos_of_pos hKpos) (pow_le_pow_left₀ hKpos.le hgt.le 2)
      have hle_quarter : R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 1 / 4 := by
        have h2Rk : 2 * R ≤ ((K0 + k : ℕ) : ℝ) :=
          le_trans h2R (by exact_mod_cast 𝖌                K0 k)
        rw [div_le_iff₀ (sq_pos_of_pos hKpos)]
        nlinarith
      exact ⟨hle_R.trans hle_quarter, hle_R⟩
    have hterm_le : ∀ k : ℕ, ∀ s ∈ Metric.ball (1 / 2 : ℂ) R, ‖termK k s‖ ≤ u k := by
      intro k s hs
      dsimp [termK, u]
      calc
        ‖∑ g ∈ B (K0 + k), (mult g : ℂ) * 𝓾           (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)‖
            ≤ ∑ g ∈ B (K0 + k), ‖(mult g : ℂ) * 𝓾           (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ g ∈ B (K0 + k), (mult g : ℝ) * ((3 / 2 : ℝ) * (R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2)) := by
              refine 𝓒                 fun g hg => ?_
              rw [norm_mul, 𝓦                   ]
              have ⟨hr1, hr2⟩ := hratio_le k g hg s hs
              have hlog := ė                                     (by linarith : ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 / 2)
              exact mul_le_mul_of_nonneg_left (hlog.trans (by linarith)) (𝒰               _)
        _ = (3 / 2 : ℝ) * R ^ 2 * (w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) := by
              rw [← 𝓨             ]; dsimp [w]; ring
    have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (termK k) (Metric.ball (1 / 2 : ℂ) R) := by
      intro k s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.fun_sum fun g hg => ?_
      have hgt : ((K0 + k : ℕ) : ℝ) < g := (hB_mem (K0 + k) g).mp hg |>.1
      have hgpos : 0 < g := lt_trans (by positivity) hgt
      have hre : 0 < (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re := by
        have hr1 := (hratio_le k g hg s hs).1
        have hre_le : |((s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re| ≤ 1 / 4 :=
          (𝒲                      _).trans hr1
        have := (abs_le.mp hre_le).1
        simp only [add_re, one_re]; linarith
      have hinner : DifferentiableAt ℂ (fun z : ℂ => 1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2) s := by
        fun_prop
      exact (differentiableAt_const _).mul (hinner.clog (Or.inl hre))
    have hdiff_tail : DifferentiableOn ℂ (tailLog K0) (Metric.ball (1 / 2 : ℂ) R) :=
      differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball hterm_le
    refine ⟨hdiff_tail, fun s hs => ⟨?_, ?_⟩⟩
    · have hnorm_tsum : ‖tailLog K0 s‖ ≤ ∑' k : ℕ, u k := by
        have hsum_k : Summable (fun k => termK k s) :=
          Summable.of_norm_bounded hu_sum (fun k => hterm_le k s hs)
        exact (norm_tsum_le_tsum_norm hsum_k.norm).trans
          (Summable.tsum_le_tsum (fun k => hterm_le k s hs) hsum_k.norm hu_sum)
      have hu_tsum : ∑' k : ℕ, u k ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) := by
        dsimp [u]
        rw [tsum_mul_left]
        have htb := (hsum_tail_bound K0 hK0).2
        calc
          (3 / 2 : ℝ) * R ^ 2 * ∑' k : ℕ, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2
              ≤ (3 / 2 : ℝ) * R ^ 2 * (5 * C0 / (K0 : ℝ)) :=
                mul_le_mul_of_nonneg_left htb (by positivity)
          _ ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) := by
                have hpos : (0 : ℝ) ≤ C0 * R ^ 2 / (K0 : ℝ) := by positivity
                linarith [show (3 / 2 : ℝ) * R ^ 2 * (5 * C0 / (K0 : ℝ)) =
                  (15 / 2 : ℝ) * (C0 * R ^ 2 / (K0 : ℝ)) by ring,
                  show 8 * C0 * R ^ 2 / (K0 : ℝ) = 8 * (C0 * R ^ 2 / (K0 : ℝ)) by ring]
      exact hnorm_tsum.trans hu_tsum
    · -- Show partial products converge to (∏_{k < K0} Fblk k s) * exp(tailLog K0 s)
      have hsum_k : Summable (fun k => termK k s) :=
        Summable.of_norm_bounded hu_sum (fun k => hterm_le k s hs)
      have hF_eq_exp : ∀ k : ℕ, Fblk (K0 + k) s = 𝒥           (termK k s) := fun k => by
        dsimp [Fblk, termK]
        rw [𝕸              ]
        refine 𝕴                 rfl fun g hg => ?_
        have hre : 0 < (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re := by
          have hr1 := (hratio_le k g hg s hs).1
          have := (abs_le.mp ((𝒲                      _).trans hr1)).1
          simp only [add_re, one_re]; linarith
        have hne : 1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2 ≠ 0 := fun h => by
          rw [h, zero_re] at hre; linarith
        rw [𝕠                  , 𝕹               hne]
      have htend : Tendsto (fun N : ℕ => ∏ k ∈ 𝒪            N, Fblk k s) atTop
          (𝓝 ((∏ k ∈ 𝒪            K0, Fblk k s) * 𝒥           (tailLog K0 s))) := by
        have h1 : Tendsto (fun m : ℕ => (∏ k ∈ 𝒪            K0, Fblk k s) *
            𝒥           (∑ k ∈ 𝒪            m, termK k s)) atTop
            (𝓝 ((∏ k ∈ 𝒪            K0, Fblk k s) * 𝒥           (tailLog K0 s))) :=
          ((Į.tendsto                      _).comp hsum_k.hasSum.tendsto_sum_nat).const_mul _
        rw [← tendsto_add_atTop_iff_nat K0]
        refine h1.congr fun m => ?_
        rw [add_comm m K0, Ņ                    ]
        congr 1
        rw [𝕸              ]
        exact (𝕴                 rfl fun k _ => hF_eq_exp k).symm
      exact htend.limUnder_eq
  have hP_diff : Differentiable ℂ P := by
    intro s
    let R : ℝ := ‖s - 1 / 2‖ + 1
    let K0 : ℕ := ⌈2 * R⌉₊ + 1
    have hR : 0 < R := by positivity
    have hK0 : 1 ≤ K0 := by omega
    have h2R : 2 * R ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [𝓶           (2 * R)]
    obtain ⟨htd, hrep⟩ := hP_local R hR K0 hK0 h2R
    have hs_mem : s ∈ Metric.ball (1 / 2 : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [R]; linarith
    have hprod_diff : Differentiable ℂ (fun z => ∏ k ∈ 𝒪            K0, Fblk k z) := by
      intro z
      refine DifferentiableAt.fun_finsetProd fun k _ => ?_
      refine DifferentiableAt.fun_finsetProd fun g _ => ?_
      fun_prop
    have hev : P =ᶠ[𝓝 s] fun z => (∏ k ∈ 𝒪            K0, Fblk k z) * 𝒥           (tailLog K0 z) := by
      refine 𝒽                        (Metric.isOpen_ball.mem_nhds hs_mem) ?_
      intro z hz; exact (hrep z hz).2
    exact ((hprod_diff s).mul ((htd.differentiableAt (Metric.isOpen_ball.mem_nhds hs_mem)).cexp)).congr_of_eventuallyEq hev
  -- Step 5e: Exact order matching analyticOrderAt P z = analyticOrderAt xi4 z for all z ∈ ℂ
  have hord_P_eq_xi : ∀ z : ℂ, analyticOrderAt P z = analyticOrderAt xi4 z := by
    intro z
    let R : ℝ := ‖z - 1 / 2‖ + 2
    let K0 : ℕ := ⌈2 * R⌉₊ + 1
    have hR : 0 < R := by positivity
    have hK0 : 1 ≤ K0 := by omega
    have h2R : 2 * R ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [𝓶           (2 * R)]
    obtain ⟨htd, hrep⟩ := hP_local R hR K0 hK0 h2R
    have hz_mem : z ∈ Metric.ball (1 / 2 : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [R]; linarith
    have hevP : P =ᶠ[𝓝 z] fun w => (∏ k ∈ 𝒪            K0, Fblk k w) * 𝒥           (tailLog K0 w) :=
      𝒽                        (Metric.isOpen_ball.mem_nhds hz_mem) fun w hw => (hrep w hw).2
    have hexp_an : AnalyticAt ℂ (fun w => 𝒥           (tailLog K0 w)) z :=
      ((htd.analyticOnNhd Metric.isOpen_ball) z hz_mem).cexp
    have hprod_an : AnalyticAt ℂ (fun w => ∏ k ∈ 𝒪            K0, Fblk k w) z := by
      refine 𝓩                          _ fun k _ => ?_
      refine 𝓩                          _ fun g _ => ?_
      exact ((analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow 2).div analyticAt_const
        (by
          have hgt := (hB_mem k g).mp ‹_› |>.1
          have hgpos : 0 < g := lt_of_le_of_lt (𝒰               k) hgt
          exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hgpos.ne')))).pow _)
    rw [analyticOrderAt_congr hevP]
    change analyticOrderAt
      ((fun w => ∏ k ∈ 𝒪            K0, Fblk k w) * (fun w => 𝒥           (tailLog K0 w))) z = _
    rw [analyticOrderAt_mul hprod_an hexp_an,
      hexp_an.analyticOrderAt_eq_zero.mpr (𝔢                   _), add_zero]
    -- Compute order of finite product of (1 + (w - 1/2)^2 / g^2)^(mult g) at z
    have hfactor_ord : ∀ k ∈ 𝒪            K0, ∀ g ∈ B k,
        analyticOrderAt (fun w : ℂ => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z =
          if z = 1 / 2 + (g : ℂ) * Complex.I ∨ z = 1 / 2 - (g : ℂ) * Complex.I then (mult g : ℕ∞) else 0 := by
      intro k _ g hg
      have hgt := (hB_mem k g).mp hg |>.1
      have hgpos : 0 < g := lt_of_le_of_lt (𝒰               k) hgt
      have hgne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgpos.ne'
      have hfac_eq : (fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) =
          (fun _ : ℂ => ((g : ℂ) ^ 2)⁻¹) *
            ((fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I)) *
             (fun w : ℂ => w - (1 / 2 - (g : ℂ) * Complex.I))) := by
        ext w; simp only [Pi.mul_apply]; field_simp [hgne]; ring_nf; simp [𝕍           ]
      have han_base : AnalyticAt ℂ (fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) z := by
        rw [hfac_eq]
        exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).mul
          (analyticAt_id.sub analyticAt_const))
      change analyticOrderAt ((fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z = _
      rw [analyticOrderAt_pow han_base]
      rw [hfac_eq]
      have h1 : AnalyticAt ℂ (fun _ : ℂ => ((g : ℂ) ^ 2)⁻¹) z := analyticAt_const
      have h2 : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I)) z := by fun_prop
      have h3 : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 - (g : ℂ) * Complex.I)) z := by fun_prop
      rw [analyticOrderAt_mul h1 (h2.mul h3), h1.analyticOrderAt_eq_zero.mpr (inv_ne_zero (pow_ne_zero 2 hgne)),
        zero_add, analyticOrderAt_mul h2 h3]
      have hne_pm : (1 / 2 : ℂ) + (g : ℂ) * Complex.I ≠ 1 / 2 - (g : ℂ) * Complex.I := by
        intro heq
        have := congrArg 𝓿          heq
        simp at this; linarith
      have hord_lin : ∀ a : ℂ, analyticOrderAt (fun w : ℂ => w - a) a = 1 := fun a => by
        have hlin : AnalyticAt ℂ (fun w : ℂ => w - a) a := by fun_prop
        change analyticOrderAt (fun w : ℂ => w - a) a = ((1 : ℕ) : ℕ∞)
        rw [hlin.analyticOrderAt_eq_natCast]
        exact ⟨fun _ => 1, analyticAt_const, one_ne_zero,
          𝓙                           fun w => by simp [smul_eq_mul]⟩
      by_cases hp : z = 1 / 2 + (g : ℂ) * Complex.I
      · subst hp
        rw [if_pos (Or.inl rfl)]
        have ho1 : analyticOrderAt (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I))
            (1 / 2 + (g : ℂ) * Complex.I) = 1 := hord_lin _
        have ho2 : analyticOrderAt (fun w : ℂ => w - (1 / 2 - (g : ℂ) * Complex.I))
            (1 / 2 + (g : ℂ) * Complex.I) = 0 :=
          h3.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_pm)
        rw [ho1, ho2, add_zero, nsmul_eq_mul, mul_one]
      · by_cases hm : z = 1 / 2 - (g : ℂ) * Complex.I
        · subst hm
          rw [if_pos (Or.inr rfl)]
          have ho1 : analyticOrderAt (fun w : ℂ => w - (1 / 2 + (g : ℂ) * Complex.I))
              (1 / 2 - (g : ℂ) * Complex.I) = 0 :=
            h2.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_pm.symm)
          have ho2 : analyticOrderAt (fun w : ℂ => w - (1 / 2 - (g : ℂ) * Complex.I))
              (1 / 2 - (g : ℂ) * Complex.I) = 1 := hord_lin _
          rw [ho1, ho2, zero_add, nsmul_eq_mul, mul_one]
        · rw [if_neg (by tauto)]
          rw [h2.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hp),
            h3.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hm), add_zero, smul_zero]
    -- Expand analyticOrderAt of the double finite product
    have hprod_ord : analyticOrderAt (fun w => ∏ k ∈ 𝒪            K0, Fblk k w) z =
        ∑ k ∈ 𝒪            K0, ∑ g ∈ B k,
          if z = 1 / 2 + (g : ℂ) * Complex.I ∨ z = 1 / 2 - (g : ℂ) * Complex.I then (mult g : ℕ∞) else 0 := by
      have han_fac : ∀ k : ℕ, ∀ g ∈ B k,
          AnalyticAt ℂ (fun w : ℂ => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z := by
        intro k g hg
        have hgpos : 0 < g := lt_of_le_of_lt (𝒰               k) ((hB_mem k g).mp hg).1
        exact ((analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow 2).div analyticAt_const
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hgpos.ne')))).pow _)
      have hFblk_an : ∀ k ∈ 𝒪            K0, AnalyticAt ℂ (Fblk k) z := fun k _ =>
        𝓩                          (B k) (han_fac k)
      rw [analyticOrderAt_finset_prod_aux (𝒪            K0) Fblk z hFblk_an]
      refine 𝓍                rfl fun k hk => ?_
      have hinner := analyticOrderAt_finset_prod_aux (B k)
        (fun g w => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z (han_fac k)
      change analyticOrderAt (fun w => ∏ g ∈ B k, (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z = _
      rw [hinner]
      exact 𝓍                rfl fun g hg => hfactor_ord k hk g hg
    rw [hprod_ord]
    -- Now compare with analyticOrderAt xi4 z by cases on whether xi4 z = 0
    by_cases hxz : xi4 z = 0
    · have hzre : z.re = 1 / 2 := by
        by_contra hne; exact hxi_nz_off z hne hxz
      have hzim_ne : z.im ≠ 0 := by
        intro h0
        have hz_half : z = 1 / 2 := 𝓰           (by simpa using hzre) (by simpa using h0)
        exact hxi_half_ne (hz_half ▸ hxz)
      let g0 : ℝ := |z.im|
      have hg0_pos : 0 < g0 := abs_pos.mpr hzim_ne
      have hg0_lt_K0 : g0 < (K0 : ℝ) := by
        have h1 : g0 = ‖z - 1 / 2‖ := by
          have : z - 1 / 2 = ((z.im : ℂ) * Complex.I) := 𝓰           (by simp [hzre]) (by simp)
          rw [this, norm_mul, 𝓳             , mul_one, 𝒩                , 𝓖               ]
        dsimp [R, K0] at h2R ⊢; linarith
      have hz_eq_pm : z = 1 / 2 + (g0 : ℂ) * Complex.I ∨ z = 1 / 2 - (g0 : ℂ) * Complex.I := by
        rcases lt_or_gt_of_ne hzim_ne with him | him
        · right
          apply 𝓰           <;> simp [hzre, g0, abs_of_neg him]
        · left
          apply 𝓰           <;> simp [hzre, g0, abs_of_pos him]
      have hxi_g0 : xi4 (1 / 2 + (g0 : ℂ) * Complex.I) = 0 := by
        rcases hz_eq_pm with h | h
        · rwa [← h]
        · have hzc : starRingEnd ℂ z = 1 / 2 + (g0 : ℂ) * Complex.I := by
            rw [h]
            simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, 𝓘                  , 𝔀             ]
            ring
          rw [← hzc, xi4_conj, hxz, map_zero]
      have hL_g0 : L4 (1 / 2 + (g0 : ℂ) * Complex.I) = 0 := by
        rw [L4_eq_xi4_div_gammaℝ, hxi_g0, zero_div]
      -- Find the unique k0 < K0 with g0 ∈ B k0
      let k0 : ℕ := ⌈g0⌉₊ - 1
      have hk0_lt : k0 < K0 := by
        have hceil : ⌈g0⌉₊ ≤ K0 := Nat.ceil_le.mpr hg0_lt_K0.le
        have hpos : 1 ≤ ⌈g0⌉₊ := 𝕢.mpr            hg0_pos
        omega
      have hg0_in_B : g0 ∈ B k0 := by
        rw [hB_mem]
        have hpos : 1 ≤ ⌈g0⌉₊ := 𝕢.mpr            hg0_pos
        have h1 : ((⌈g0⌉₊ - 1 : ℕ) : ℝ) < g0 := by
          have := Nat.lt_ceil.mp (show ⌈g0⌉₊ - 1 < ⌈g0⌉₊ by omega)
          exact this
        have h2 : g0 ≤ (((⌈g0⌉₊ - 1 : ℕ) : ℝ) + 1) := by
          have : ((⌈g0⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈g0⌉₊ : ℝ) := by
            have : (⌈g0⌉₊ - 1) + 1 = ⌈g0⌉₊ := 𝕻                  hpos
            exact_mod_cast this
          rw [this]; exact 𝓶           g0
        exact ⟨h1, h2, hL_g0⟩
      -- Every other (k, g) contributes 0
      have huniq : ∀ k ∈ 𝒪            K0, ∀ g ∈ B k,
          (z = 1 / 2 + (g : ℂ) * Complex.I ∨ z = 1 / 2 - (g : ℂ) * Complex.I) ↔
            k = k0 ∧ g = g0 := by
        intro k _ g hg
        constructor
        · intro hor
          have hgpos : 0 < g := lt_of_le_of_lt (𝒰               k) ((hB_mem k g).mp hg).1
          have hgeq : g = g0 := by
            rcases hor with h | h
            · have := congrArg 𝓿          h; simp at this; dsimp [g0]; rw [this, abs_of_pos hgpos]
            · have := congrArg 𝓿          h; simp at this; dsimp [g0]; rw [this, abs_neg, abs_of_pos hgpos]
          subst hgeq
          have hkeq : k = k0 := by
            by_contra hkne
            exact 𝔟.mp                    (hB_disj hkne) hg hg0_in_B
          exact ⟨hkeq, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact hz_eq_pm
      have hsum_val : (∑ k ∈ 𝒪            K0, ∑ g ∈ B k,
          if z = 1 / 2 + (g : ℂ) * Complex.I ∨ z = 1 / 2 - (g : ℂ) * Complex.I then (mult g : ℕ∞) else 0) =
          (mult g0 : ℕ∞) := by
        rw [𝕝                    k0]
        · rw [𝕝                    g0]
          · rw [if_pos hz_eq_pm]
          · intro g hg hgne
            rw [if_neg (fun h => hgne ((huniq k0 (𝓁.mpr                hk0_lt) g hg).mp h).2)]
          · intro hnot; exact absurd hg0_in_B hnot
        · intro k hk hkne
          refine 𝔫                  fun g hg => ?_
          rw [if_neg (fun h => hkne ((huniq k hk g hg).mp h).1)]
        · intro hnot; exact absurd (𝓁.mpr                hk0_lt) hnot
      rw [hsum_val]
      have hord_g0 : (mult g0 : ℕ∞) = analyticOrderAt xi4 (1 / 2 + (g0 : ℂ) * Complex.I) := by
        dsimp [mult]
        rw [← hord_xi_eq_L g0, ENat.natCast_toNat (hord_xi_ne_top _)]
      rw [hord_g0]
      rcases hz_eq_pm with h | h
      · rw [h]
      · rw [h, hord_xi_conj]
    · -- xi4 z ≠ 0: every term in the sum is 0
      rw [(xi4_differentiable.analyticAt z).analyticOrderAt_eq_zero.mpr hxz]
      refine 𝔫                  fun k _ => 𝔫                  fun g hg => ?_
      rw [if_neg]
      rintro (rfl | rfl)
      · have hLz := ((hB_mem k g).mp hg).2.2
        rw [xi4_eq_L4_mul_gammaℝ (by simp; norm_num), hLz, zero_mul] at hxz
        exact hxz rfl
      · have hLz := ((hB_mem k g).mp hg).2.2
        have hxi_p : xi4 (1 / 2 + (g : ℂ) * Complex.I) = 0 := by
          rw [xi4_eq_L4_mul_gammaℝ (by simp; norm_num), hLz, zero_mul]
        have hzc : starRingEnd ℂ (1 / 2 + (g : ℂ) * Complex.I) = 1 / 2 - (g : ℂ) * Complex.I := by
          simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, 𝓘                  , 𝔀             ]
          ring
        rw [← hzc, xi4_conj, hxi_p, map_zero] at hxz
        exact hxz rfl
  -- Step 5f: Construct nowhere-zero entire quotient Q with xi4 = P * Q and entire log h with exp h = Q
  have hP_nz_some : P (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    have h1 := (hP_diff.analyticAt (1 / 2 : ℂ)).analyticOrderAt_ne_zero.mpr h0
    rw [hord_P_eq_xi, (xi4_differentiable.analyticAt (1 / 2 : ℂ)).analyticOrderAt_eq_zero.mpr hxi_half_ne] at h1
    exact h1 rfl
  have hord_P_ne_top : ∀ z, analyticOrderAt P z ≠ ⊤ := fun z => by
    rw [hord_P_eq_xi]; exact hord_xi_ne_top z
  have hQ_loc : ∀ z0 : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z0 ∈ U ∧
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ≠ 0 ∧ xi4 z = P z * q z := by
    intro z0
    have hfinP := hord_P_ne_top z0
    have hfinXi := hord_xi_ne_top z0
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (xi4_differentiable.analyticAt z0).analyticOrderAt_ne_top.mp hfinXi
    obtain ⟨g, hg_an, hgz, hgeq⟩ := (hP_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinP
    have hneq_ord : analyticOrderNatAt P z0 = analyticOrderNatAt xi4 z0 := by
      have h1 := 𝔃                           hfinP
      have h2 := 𝔃                           hfinXi
      rw [hord_P_eq_xi z0] at h1
      exact Nat.cast_injective (h1.trans h2.symm)
    let q : ℂ → ℂ := fun z => f z / g z
    have hq_an : AnalyticAt ℂ q z0 := hf_an.div hg_an hgz
    have hq_ev : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ q z ∧ q z ≠ 0 ∧ xi4 z = P z * q z := by
      filter_upwards [hq_an.eventually_analyticAt, hq_an.continuousAt.eventually_ne (div_ne_zero hfz hgz),
        hg_an.continuousAt.eventually_ne hgz, hfeq, hgeq] with z hqa hqnz hgnz hfz' hgz'
      refine ⟨hqa.differentiableAt, hqnz, ?_⟩
      rw [hfz', hgz', hneq_ord, smul_eq_mul, smul_eq_mul]
      dsimp [q]
      field_simp [hgnz]
    obtain ⟨U, hUsub, hUopen, hz0U⟩ := _root_.eventually_nhds_iff.mp hq_ev
    exact ⟨U, hUopen, hz0U, q, fun z hz => (hUsub z hz).1.differentiableWithinAt,
      fun z hz => ⟨(hUsub z hz).2.1, (hUsub z hz).2.2⟩⟩
  let Q : ℂ → ℂ := fun z0 => (hQ_loc z0).choose_spec.2.2.choose z0
  have hQ_eq_loc : ∀ z0 : ℂ, ∀ z ∈ (hQ_loc z0).choose,
      Q z = (hQ_loc z0).choose_spec.2.2.choose z := by
    intro z0 z hz
    let q0 := (hQ_loc z0).choose_spec.2.2.choose
    let qz := (hQ_loc z).choose_spec.2.2.choose
    have hU0 := (hQ_loc z0).choose_spec.1
    have hUz := (hQ_loc z).choose_spec.1
    have hzUz := (hQ_loc z).choose_spec.2.1
    have hq0_spec := (hQ_loc z0).choose_spec.2.2.choose_spec
    have hqz_spec := (hQ_loc z).choose_spec.2.2.choose_spec
    have hP_ev_ne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
      have hanP : AnalyticOnNhd ℂ P 𝔈        := hP_diff.differentiableOn.analyticOnNhd isOpen_univ
      by_contra hnot
      have hfreq : ∃ᶠ w in 𝓝[≠] z, P w = 0 := by simpa [ş                    ] using hnot
      have h0 := hanP.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (𝓏            z) hfreq (𝓏            (1 / 2 : ℂ))
      exact hP_nz_some h0
    have heq_punc : ∀ᶠ w in 𝓝[≠] z, qz w = q0 w := by
      filter_upwards [nhdsWithin_le_nhds ((hU0.inter hUz).mem_nhds ⟨hz, hzUz⟩), hP_ev_ne] with w hw hPw
      have h1 := (hqz_spec.2 w hw.2).2
      have h2 := (hq0_spec.2 w hw.1).2
      exact mul_left_cancel₀ hPw (h1.symm.trans h2)
    have hc1 : ContinuousAt qz z :=
      (hqz_spec.1.differentiableAt (hUz.mem_nhds hzUz)).continuousAt
    have hc2 : ContinuousAt q0 z :=
      (hq0_spec.1.differentiableAt (hU0.mem_nhds hz)).continuousAt
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_punc.mono fun _ h => h.symm))
  have hQ_diff : Differentiable ℂ Q := by
    intro z0
    have hU0 := (hQ_loc z0).choose_spec.1
    have hz0 := (hQ_loc z0).choose_spec.2.1
    have hq0_diff := (hQ_loc z0).choose_spec.2.2.choose_spec.1
    refine (hq0_diff.differentiableAt (hU0.mem_nhds hz0)).congr_of_eventuallyEq ?_
    exact 𝒽                        (hU0.mem_nhds hz0) (hQ_eq_loc z0)
  have hQ_nz : ∀ z, Q z ≠ 0 := fun z =>
    ((hQ_loc z).choose_spec.2.2.choose_spec.2 z (hQ_loc z).choose_spec.2.1).1
  have hxi_eq_PQ : ∀ z, xi4 z = P z * Q z := fun z =>
    ((hQ_loc z).choose_spec.2.2.choose_spec.2 z (hQ_loc z).choose_spec.2.1).2
  obtain ⟨h, hh_diff, hh_exp⟩ := exists_entire_log hQ_diff hQ_nz
  -- Step 5g: On pigeonhole radii R ∈ [X, 2X], Re(h(1/2 + R e^{iθ})) ≤ C_tot * R * log R
  obtain ⟨Cxi, hCxipos, hCxi⟩ := norm_xi4_le_exp_R_log_R
  have hRe_h_pigeonhole : ∃ Ctot : ℝ, 0 < Ctot ∧ ∀ X : ℝ, 4 ≤ X →
      ∃ R ∈ Set.Icc X (2 * X), ∀ θ : ℝ,
        (h (1 / 2 + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I))).re ≤
          Ctot * R * 𝒞        R := by
    let Bconst : ℝ := 10 * C0 * (𝒞        (200 * C0) + 1)
    have hlog200_nn : 0 ≤ 𝒞        (200 * C0) := 𝒴               (by dsimp [C0]; linarith [hw_nn 0])
    have hBconst_nn : 0 ≤ Bconst := by dsimp [Bconst]; positivity
    let Ctot : ℝ := Cxi + 16 * C0 + Bconst + 10
    refine ⟨Ctot, by positivity, fun X hX => ?_⟩
    let K_hi : ℕ := ⌈4 * X⌉₊ + 2
    let S : Finset ℝ := (𝒪            K_hi).biUnion B
    have hS_card : (S.card : ℝ) ≤ C0 * (4 * X + 4) := by
      have h1 : (S.card : ℝ) ≤ ∑ g ∈ S, (mult g : ℝ) := by
        rw [Ś                      , Nat.cast_sum]
        refine 𝓒                 fun g hg => ?_
        obtain ⟨k, _, hgk⟩ := 𝔬.mp                  hg
        have hLz := ((hB_mem k g).mp hgk).2.2
        have hord_pos : 0 < mult g := by
          dsimp [mult]
          have hne0 : analyticOrderAt L4 (1 / 2 + (g : ℂ) * Complex.I) ≠ 0 :=
            (L4_differentiable.analyticAt _).analyticOrderAt_ne_zero.mpr hLz
          have hnetop : analyticOrderAt L4 (1 / 2 + (g : ℂ) * Complex.I) ≠ ⊤ := by
            rw [← hord_xi_eq_L]; exact hord_xi_ne_top _
          have hcast := ENat.natCast_toNat hnetop
          by_contra h0
          have : (analyticOrderAt L4 (1 / 2 + (g : ℂ) * Complex.I)).toNat = 0 := by omega
          rw [this, 𝕕            ] at hcast
          exact hne0 hcast.symm
        exact_mod_cast hord_pos
      have h2 : ∑ g ∈ S, (mult g : ℝ) = Ncount K_hi := by
        dsimp [S, Ncount, w]
        rw [𝕪                  (fun a _ b _ hab => hB_disj hab)]
      have h3 := hNcount_le K_hi
      have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
        dsimp [K_hi]; push_cast; linarith [(𝓜                   (by positivity : 0 ≤ 4 * X)).le]
      dsimp [C0] at *; nlinarith [hw_nn 0]
    obtain ⟨R, hR_Icc, hR_sep⟩ := pigeonhole_radius (by linarith : 0 < X) S
    have hRX : X ≤ R := hR_Icc.1
    have hR2X : R ≤ 2 * X := hR_Icc.2
    have hR2 : 2 ≤ R := by linarith
    have hRpos : 0 < R := by linarith
    have hlogR_ge : 1 ≤ 𝒞        R := by
      have hexp1 : 𝒜        1 ≤ R := by linarith [𝔯                 ]
      simpa [𝓫           ] using 𝒵               (𝒬            1) hexp1
    -- Separation bound: |R - g| ≥ 1 / (20 * C0) for all g ∈ S
    have hsep_const : ∀ g ∈ S, 1 / (20 * C0) ≤ |R - g| := fun g hg => by
      refine le_trans ?_ (hR_sep g hg)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hC01 : 1 ≤ C0 := by dsimp [C0]; linarith [hw_nn 0]
      nlinarith
    -- Apply hP_local on Metric.ball (1/2) (R + 1) with K0 = K_hi
    have hK0_ge : 2 * (R + 1) ≤ (K_hi : ℝ) := by
      dsimp [K_hi]; push_cast; linarith [𝓶           (4 * X)]
    have hK0_1 : 1 ≤ K_hi := by dsimp [K_hi]; omega
    obtain ⟨_, hrep⟩ := hP_local (R + 1) (by positivity) K_hi hK0_1 hK0_ge
    refine ⟨R, hR_Icc, fun θ => ?_⟩
    set z : ℂ := 1 / 2 + (R : ℂ) * 𝒥           ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z - 1 / 2‖ = R := by
      dsimp [z]
      rw [add_sub_cancel_left, norm_mul, 𝒩                , 𝒦                   hRpos.le,
        𝓠                            , mul_one]
    have hz_mem : z ∈ Metric.ball (1 / 2 : ℂ) (R + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, hz_norm]; linarith
    obtain ⟨htail_le, hPeq⟩ := hrep z hz_mem
    have hP_lower : 𝒜        (-(16 * C0 * R + Bconst * R * 𝒞        R)) ≤ ‖P z‖ := by
      rw [hPeq, norm_mul, 𝒿               ]
      -- Lower bound the finite product ∏_{k < K_hi} |Fblk k z|
      have hfin_lower : 𝒜        (-(Bconst * R * 𝒞        R)) ≤
          ‖∏ k ∈ 𝒪            K_hi, Fblk k z‖ := by
        rw [norm_prod]
        have hprod_ge : ∀ k ∈ 𝒪            K_hi,
            𝒜        (-(w k * (2 * 𝒞        (200 * C0 * R)))) ≤ ‖Fblk k z‖ := by
          intro k hk
          dsimp [Fblk, w]
          rw [norm_prod, 𝓨             , ← 𝔔                     , 𝔙           ]
          refine 𝓬                   (fun _ _ => (𝒬            _).le) fun g hg => ?_
          rw [norm_pow]
          have hgS : g ∈ S := 𝔬.mpr                  ⟨k, hk, hg⟩
          have hgt := (hB_mem k g).mp hg |>.1
          have hgpos : 0 < g := lt_of_le_of_lt (𝒰               k) hgt
          have hgle : g ≤ (K_hi : ℝ) := by
            have h1 := ((hB_mem k g).mp hg).2.1
            have h2 : k + 1 ≤ K_hi := 𝓁.mp                hk
            exact le_trans h1 (by exact_mod_cast h2)
          have hgle_R : g ≤ 5 * R := by
            have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
              dsimp [K_hi]; push_cast; linarith [(𝓜                   (by positivity : 0 ≤ 4 * X)).le]
            linarith
          have hfac_ge : (1 / (200 * C0 * R)) ^ 2 ≤ ‖1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := by
            have hgne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgpos.ne'
            have hsplit : 1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2 =
                (((g : ℂ) + Complex.I * (z - 1 / 2)) * ((g : ℂ) - Complex.I * (z - 1 / 2))) /
                  (g : ℂ) ^ 2 := by
              field_simp [hgne]; ring_nf; simp [𝕍           ]; ring
            rw [hsplit, norm_div, norm_mul, norm_pow, 𝒩                , 𝒦                   hgpos.le]
            have htri1 : 1 / (20 * C0) ≤ ‖(g : ℂ) + Complex.I * (z - 1 / 2)‖ := by
              have h1 := abs_norm_sub_norm_le (g : ℂ) (-(Complex.I * (z - 1 / 2)))
              rw [sub_neg_eq_add, norm_neg, norm_mul, 𝓳             , one_mul, hz_norm,
                𝒩                , 𝒦                   hgpos.le, abs_sub_comm] at h1
              exact (hsep_const g hgS).trans h1
            have htri2 : 1 / (20 * C0) ≤ ‖(g : ℂ) - Complex.I * (z - 1 / 2)‖ := by
              have h1 := abs_norm_sub_norm_le (g : ℂ) (Complex.I * (z - 1 / 2))
              rw [norm_mul, 𝓳             , one_mul, hz_norm,
                𝒩                , 𝒦                   hgpos.le, abs_sub_comm] at h1
              exact (hsep_const g hgS).trans h1
            have hnum : (1 / (20 * C0)) ^ 2 ≤
                ‖(g : ℂ) + Complex.I * (z - 1 / 2)‖ * ‖(g : ℂ) - Complex.I * (z - 1 / 2)‖ := by
              rw [sq]; exact mul_le_mul htri1 htri2 (by positivity) (norm_nonneg _)
            have hden : g ^ 2 ≤ (5 * R) ^ 2 := pow_le_pow_left₀ hgpos.le hgle_R 2
            calc
              (1 / (200 * C0 * R)) ^ 2 ≤ (1 / (20 * C0)) ^ 2 / (5 * R) ^ 2 := by
                rw [div_pow, div_pow, one_pow, div_div]
                refine one_div_le_one_div_of_le (by positivity) ?_
                nlinarith [sq_nonneg (C0 * R)]
              _ ≤ (‖(g : ℂ) + Complex.I * (z - 1 / 2)‖ * ‖(g : ℂ) - Complex.I * (z - 1 / 2)‖) / g ^ 2 :=
                div_le_div₀ (by positivity) hnum (sq_pos_of_pos hgpos) hden
          have hexp_eq : 𝒜        (-((mult g : ℝ) * (2 * 𝒞        (200 * C0 * R)))) =
              ((1 / (200 * C0 * R)) ^ 2) ^ (mult g) := by
            have hpos : 0 < 200 * C0 * R := by positivity
            rw [show -((mult g : ℝ) * (2 * 𝒞        (200 * C0 * R))) =
                (mult g : ℝ) * ((-𝒞        (200 * C0 * R)) * 2) by ring,
              𝔓               , Real.exp_mul, 𝔚           , 𝕛            hpos,
              one_div, Real.rpow_two]
          rw [hexp_eq]
          exact pow_le_pow_left₀ (by positivity) hfac_ge (mult g)
        have hprod_all := 𝓬                   (fun _ _ => (𝒬            _).le) hprod_ge
        rw [← 𝔙           , 𝔔                     , ← 𝓨             ] at hprod_all
        refine le_trans (𝒯.mpr               ?_) hprod_all
        have hN_hi : ∑ k ∈ 𝒪            K_hi, w k ≤ C0 * (5 * R) := by
          have h1 := hNcount_le K_hi
          have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
            dsimp [K_hi]; push_cast; linarith [(𝓜                   (by positivity : 0 ≤ 4 * X)).le]
          dsimp [Ncount, C0] at *; nlinarith [hw_nn 0]
        have hlog_le : 𝒞        (200 * C0 * R) ≤ (𝒞        (200 * C0) + 1) * 𝒞        R := by
          rw [𝔳            (by positivity) hRpos.ne']
          nlinarith
        have hsum_nn : 0 ≤ ∑ k ∈ 𝒪            K_hi, w k := 𝓑                 fun k _ => hw_nn k
        have hlog_pos : 0 ≤ 2 * 𝒞        (200 * C0 * R) := by
          have : 1 ≤ 200 * C0 * R := by dsimp [C0]; nlinarith [hw_nn 0]
          linarith [𝒴               this]
        have hmul_le : (∑ k ∈ 𝒪            K_hi, w k) * (2 * 𝒞        (200 * C0 * R)) ≤
            Bconst * R * 𝒞        R := by
          calc
            (∑ k ∈ 𝒪            K_hi, w k) * (2 * 𝒞        (200 * C0 * R))
                ≤ (C0 * (5 * R)) * (2 * ((𝒞        (200 * C0) + 1) * 𝒞        R)) :=
                  mul_le_mul hN_hi (by linarith) hlog_pos (by positivity)
            _ = Bconst * R * 𝒞        R := by dsimp [Bconst]; ring
        linarith
      have htail_ge : 𝒜        (-(16 * C0 * R)) ≤ 𝒜        (tailLog K_hi z).re := by
        refine 𝒯.mpr               ?_
        have h1 : -(tailLog K_hi z).re ≤ ‖tailLog K_hi z‖ := by
          have := (abs_le.mp (𝒲                      (tailLog K_hi z))).1; linarith
        have h2 : 8 * C0 * (R + 1) ^ 2 / (K_hi : ℝ) ≤ 16 * C0 * R := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K_hi : ℝ))]
          have hstep1 : 8 * (R + 1) ^ 2 ≤ 16 * R * (K_hi : ℝ) := by nlinarith [hK0_ge, hR2]
          calc
            8 * C0 * (R + 1) ^ 2 = C0 * (8 * (R + 1) ^ 2) := by ring
            _ ≤ C0 * (16 * R * (K_hi : ℝ)) := mul_le_mul_of_nonneg_left hstep1 hC0pos.le
            _ = 16 * C0 * R * (K_hi : ℝ) := by ring
        linarith
      calc
        𝒜        (-(16 * C0 * R + Bconst * R * 𝒞        R))
            = 𝒜        (-(Bconst * R * 𝒞        R)) * 𝒜        (-(16 * C0 * R)) := by
              rw [← 𝓅           ]; congr 1; ring
        _ ≤ ‖∏ k ∈ 𝒪            K_hi, Fblk k z‖ * 𝒜        (tailLog K_hi z).re :=
              mul_le_mul hfin_lower htail_ge (𝒬            _).le (norm_nonneg _)
    -- Now combine ‖xi4 z‖ = ‖P z‖ * exp(Re(h z))
    have hnorm_eq : ‖xi4 z‖ = ‖P z‖ * 𝒜        (h z).re := by
      rw [hxi_eq_PQ z, ← hh_exp z, norm_mul, 𝒿               ]
    have hxi_up := hCxi z (by rw [hz_norm]; exact hR2)
    rw [hz_norm] at hxi_up
    have hexp_le : 𝒜        (h z).re ≤ 𝒜        (Ctot * R * 𝒞        R) := by
      have h1 : 𝒜        (-(16 * C0 * R + Bconst * R * 𝒞        R)) *
          𝒜        (h z).re ≤ 𝒜        (Cxi * R * 𝒞        R) := by
        calc
          _ ≤ ‖P z‖ * 𝒜        (h z).re := mul_le_mul_of_nonneg_right hP_lower (𝒬            _).le
          _ = ‖xi4 z‖ := hnorm_eq.symm
          _ ≤ 𝒜        (Cxi * R * 𝒞        R) := hxi_up
      rw [← 𝓅           , 𝒯              ] at h1
      refine 𝒯.mpr               ?_
      dsimp [Ctot]
      nlinarith [mul_le_mul_of_nonneg_left hlogR_ge (by positivity : 0 ≤ 16 * C0 * R)]
    exact 𝒯.mp               hexp_le
  -- Step 5h: Therefore iteratedDeriv n h (1/2) = 0 for all n ≥ 2, so h is linear!
  obtain ⟨Ctot, hCtot_pos, hCtot⟩ := hRe_h_pigeonhole
  have hderiv_zero : ∀ n : ℕ, 2 ≤ n → iteratedDeriv n h (1 / 2 : ℂ) = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h (1 / 2 : ℂ)‖ := by
      rw [norm_mul, norm_inv, 𝓦                   ]
      exact mul_pos (inv_pos.mpr (by exact_mod_cast 𝖄                 n)) (norm_pos_iff.mpr hne)
    let c := ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h (1 / 2 : ℂ)‖
    let X : ℝ := max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 + 4
    have hX4 : 4 ≤ X := by
      dsimp [X]
      linarith [sq_nonneg (max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c))]
    obtain ⟨R, hR_Icc, hRM⟩ := hCtot X hX4
    have hRX : X ≤ R := hR_Icc.1
    have hRpos : 0 < R := by linarith
    have hR1 : 1 ≤ R := by linarith
    have hcb := norm_taylor_coeff_le_of_re_le hh_diff (1 / 2 : ℂ) hRpos hRM n (by omega)
    have hRn : R ^ 2 ≤ R ^ n := by
      have : R ^ 2 * 1 ≤ R ^ 2 * R ^ (n - 2) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hR1) (sq_nonneg R)
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hn] at this
      exact this
    have hlog_le_sqrt : 𝒞        R ≤ 2 * 𝓉         R := by
      have h1 := 𝒸                          (𝖓.mpr             hRpos)
      rw [Real.log_sqrt hRpos.le] at h1
      linarith
    have hsqrt_ge : (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c ≤ 𝓉         R := by
      have hsq : ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 ≤ R := by
        have h1 : ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 ≤
            (max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
        dsimp [X] at hRX; linarith
      have := 𝕺                 hsq
      rwa [𝕙            (by positivity)] at this
    have hlt_contra : 2 * (Ctot * R * 𝒞        R - (h (1 / 2 : ℂ)).re) < c * R ^ 2 := by
      have hre_le : -(h (1 / 2 : ℂ)).re ≤ |(h (1 / 2 : ℂ)).re| := neg_le_abs _
      have hR_sqrt : R = 𝓉         R * 𝓉         R := (Real.mul_self_sqrt hRpos.le).symm
      have hsqrt_pos : 0 < 𝓉         R := 𝖓.mpr             hRpos
      have hsqrt_ge1 : 1 ≤ 𝓉         R := by
        simpa [Real.sqrt_one] using 𝕺                 hR1
      have hcR : 8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4 ≤ c * 𝓉         R := by
        have h1 := (div_le_iff₀ hpos).mp hsqrt_ge
        dsimp [c] at *; linarith
      have h1 : 2 * Ctot * R * 𝒞        R ≤ 4 * Ctot * R * 𝓉         R := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_le_sqrt (by positivity : 0 ≤ 2 * Ctot * R)]
      have h2 : 2 * |(h (1 / 2 : ℂ)).re| ≤ 2 * |(h (1 / 2 : ℂ)).re| * R * 𝓉         R := by
        have : 1 ≤ R * 𝓉         R := by nlinarith
        nlinarith [abs_nonneg (h (1 / 2 : ℂ)).re]
      have h3 : (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) * R * 𝓉         R ≤ c * R ^ 2 := by
        calc
          (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) * R * 𝓉         R
              ≤ (c * 𝓉         R) * R * 𝓉         R := by
                nlinarith [mul_le_mul_of_nonneg_right hcR (by positivity : 0 ≤ R * 𝓉         R)]
          _ = c * R * (𝓉         R * 𝓉         R) := by ring
          _ = c * R ^ 2 := by rw [← hR_sqrt]; ring
      nlinarith [mul_pos hRpos hsqrt_pos]
    have hge : c * R ^ 2 ≤ c * R ^ n := mul_le_mul_of_nonneg_left hRn hpos.le
    dsimp [c] at hlt_contra hge
    linarith
  have hh_linear : ∀ z : ℂ, h z = h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (z - 1 / 2) := by
    intro z
    rw [← ĉ                                 hh_diff (1 / 2 : ℂ) z]
    rw [tsum_eq_sum (s := 𝒪            2)]
    · simp [𝓃                    , iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul]; ring
    · intro k hk
      have hk2 : 2 ≤ k := by simp only [𝓁               , not_lt] at hk; exact hk
      rw [hderiv_zero k hk2, smul_zero, smul_zero]
  -- Step 5i: Exponential upper bound on ‖P(4m + 1)‖ and ‖xi4(4m + 1)‖ contradicts (2m)!
  have hP_exp_bound : ∃ Cp : ℝ, 0 < Cp ∧ ∀ m : ℕ, 1 ≤ m →
      ‖P ((4 * m + 1 : ℕ) : ℂ)‖ ≤ 𝒜        (Cp * (m : ℝ)) := by
    have hB0_min : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ g ∈ B 0, δ0 ≤ g := by
      by_cases hne : (B 0).Nonempty
      · refine ⟨min 1 ((B 0).inf' hne id), lt_min zero_lt_one ?_, min_le_left _ _,
          fun g hg => le_trans (min_le_right _ _) (Œ              id hg)⟩
        rw [Ő                 ]
        intro g hg
        simpa using ((hB_mem 0 g).mp hg).1
      · refine ⟨1, zero_lt_one, le_rfl, fun g hg => absurd ⟨g, hg⟩ hne⟩
    obtain ⟨δ0, hδ0pos, _, hδ0⟩ := hB0_min
    let Cp : ℝ := 240 * C0 + 10 * w 0 / δ0 + 10
    refine ⟨Cp, by have := hw_nn 0; positivity, fun m hm => ?_⟩
    set s : ℂ := ((4 * m + 1 : ℕ) : ℂ)
    set r : ℝ := 4 * (m : ℝ) + 1 / 2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrpos : 0 < r := by dsimp [r]; linarith
    have hr_le : r ≤ 5 * (m : ℝ) := by dsimp [r]; linarith
    have hs_norm : ‖s - 1 / 2‖ = r := by
      have : s - 1 / 2 = (r : ℂ) := by dsimp [s, r]; push_cast; ring
      rw [this, 𝒩                , 𝒦                   hrpos.le]
    let K0 : ℕ := ⌈2 * (r + 1)⌉₊ + 2
    have hK0_2 : 2 ≤ K0 := by dsimp [K0]; omega
    have hK0_1 : 1 ≤ K0 := by omega
    have hK0_ge : 2 * (r + 1) ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [𝓶           (2 * (r + 1))]
    have hK0_le : (K0 : ℝ) ≤ 16 * (m : ℝ) := by
      dsimp [K0]; push_cast
      linarith [(𝓜                   (by linarith : 0 ≤ 2 * (r + 1))).le]
    obtain ⟨_, hrep⟩ := hP_local (r + 1) (by linarith) K0 hK0_1 hK0_ge
    have hs_mem : s ∈ Metric.ball (1 / 2 : ℂ) (r + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, hs_norm]; linarith
    obtain ⟨htail_le, hPeq⟩ := hrep s hs_mem
    rw [hPeq, norm_mul, 𝒿               , norm_prod]
    -- Bound tail
    have htail_up : (tailLog K0 s).re ≤ 24 * C0 * (m : ℝ) := by
      have h1 : (tailLog K0 s).re ≤ ‖tailLog K0 s‖ := 𝔁                  _
      have h2 : 8 * C0 * (r + 1) ^ 2 / (K0 : ℝ) ≤ 4 * C0 * (r + 1) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K0 : ℝ))]
        have hstep1 : 8 * (r + 1) ^ 2 ≤ 4 * (r + 1) * (K0 : ℝ) := by nlinarith [hK0_ge, hrpos]
        calc
          8 * C0 * (r + 1) ^ 2 = C0 * (8 * (r + 1) ^ 2) := by ring
          _ ≤ C0 * (4 * (r + 1) * (K0 : ℝ)) := mul_le_mul_of_nonneg_left hstep1 hC0pos.le
          _ = 4 * C0 * (r + 1) * (K0 : ℝ) := by ring
      nlinarith [hC0pos]
    -- Split finite product into k = 0 and 1 ≤ k < K0
    rw [ń                            _ hK0_1]
    -- Bound k = 0 block
    have hblk0 : ‖Fblk 0 s‖ ≤ 𝒜        (10 * w 0 / δ0 * (m : ℝ)) := by
      dsimp [Fblk, w]
      rw [norm_prod]
      have hsum_eq : 10 * (∑ g ∈ B 0, (mult g : ℝ)) / δ0 * (m : ℝ) =
          ∑ g ∈ B 0, (mult g : ℝ) * (10 * (m : ℝ) / δ0) := by
        rw [← 𝓨             ]; ring
      rw [hsum_eq, 𝔙           ]
      refine 𝓬                   (fun _ _ => norm_nonneg _) fun g hg => ?_
      rw [norm_pow]
      have hgpos : 0 < g := lt_of_lt_of_le hδ0pos (hδ0 g hg)
      have h1 : ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 + (r / δ0) ^ 2 := by
        calc
          ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖
              ≤ ‖(1 : ℂ)‖ + ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := norm_add_le _ _
          _ = 1 + r ^ 2 / g ^ 2 := by
                rw [norm_one, norm_div, norm_pow, norm_pow, hs_norm, 𝒩                ,
                  𝒦                   hgpos.le]
          _ ≤ 1 + r ^ 2 / δ0 ^ 2 := by
                gcongr; exact hδ0 g hg
          _ = 1 + (r / δ0) ^ 2 := by rw [div_pow]
      have h2 : 1 + (r / δ0) ^ 2 ≤ 𝒜        (10 * (m : ℝ) / δ0) := by
        have hsq : 1 + (r / δ0) ^ 2 ≤ (1 + r / δ0) ^ 2 := by nlinarith [div_nonneg hrpos.le hδ0pos.le]
        have hexp1 : 1 + r / δ0 ≤ 𝒜        (r / δ0) := by linarith [𝕯                   (r / δ0)]
        have hexp2 : (1 + r / δ0) ^ 2 ≤ 𝒜        (2 * (r / δ0)) := by
          rw [show 2 * (r / δ0) = r / δ0 + r / δ0 by ring, 𝓅           , ← sq]
          exact pow_le_pow_left₀ (by positivity) hexp1 2
        have h3 : 2 * (r / δ0) ≤ 10 * (m : ℝ) / δ0 := by
          rw [show 2 * (r / δ0) = (2 * r) / δ0 by ring]
          exact div_le_div_of_nonneg_right (by linarith) hδ0pos.le
        exact hsq.trans (hexp2.trans (𝒯.mpr               h3))
      rw [𝔓               ]
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) (mult g)
    -- Bound 1 ≤ k < K0 blocks by summation by parts
    let fl : ℕ → ℝ := fun k => 𝒞        (1 + r ^ 2 / (k : ℝ) ^ 2)
    have hfl_nn : ∀ k : ℕ, 0 ≤ fl k := fun k =>
      𝒴               (by linarith [div_nonneg (sq_nonneg r) (sq_nonneg (k : ℝ))])
    have hblk_pos : ∏ k ∈ 𝒷          1 K0, ‖Fblk k s‖ ≤
        𝒜        (∑ k ∈ 𝒷          1 K0, w k * fl k) := by
      rw [𝔙           ]
      refine 𝓬                   (fun _ _ => norm_nonneg _) fun k hk => ?_
      have hk1 : 1 ≤ k := (𝕆.mp              hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      dsimp [Fblk, w]
      rw [norm_prod, 𝓨             , 𝔙           ]
      refine 𝓬                   (fun _ _ => norm_nonneg _) fun g hg => ?_
      rw [norm_pow, 𝔓               , 𝕛            (by positivity : 0 < 1 + r ^ 2 / (k : ℝ) ^ 2)]
      have hgt : (k : ℝ) < g := ((hB_mem k g).mp hg).1
      have hgpos : 0 < g := hkpos.trans hgt
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ (mult g)
      calc
        ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := norm_add_le _ _
        _ = 1 + r ^ 2 / g ^ 2 := by
              rw [norm_one, norm_div, norm_pow, norm_pow, hs_norm, 𝒩                ,
                𝒦                   hgpos.le]
        _ ≤ 1 + r ^ 2 / (k : ℝ) ^ 2 := by
              gcongr
    have hsum_fl : ∑ k ∈ 𝒷          1 K0, w k * fl k ≤ 180 * C0 * (m : ℝ) := by
      let M : ℕ := K0 - 2
      have hK0_eq : K0 = M + 2 := by dsimp [M]; omega
      have hstep : ∀ k : ℕ, w k = Ncount (k + 1) - Ncount k := fun k => by
        dsimp [Ncount]; rw [𝓃                    ]; ring
      have hsbp : ∀ M' : ℕ, ∑ k ∈ 𝒷          1 (M' + 2), w k * fl k =
          Ncount (M' + 2) * fl (M' + 1) - Ncount 1 * fl 1 +
          ∑ k ∈ 𝒷          1 (M' + 1), Ncount (k + 1) * (fl k - fl (k + 1)) := by
        intro M'
        induction M' with
        | zero =>
          simp only [zero_add, ŝ              , 𝔴               , add_zero,
            𝔐                       (le_refl 1), hstep 1]
          ring
        | succ d ih =>
          have h1 : ∑ k ∈ 𝒷          1 (d + 1 + 2), w k * fl k =
              (∑ k ∈ 𝒷          1 (d + 2), w k * fl k) + w (d + 2) * fl (d + 2) := by
            rw [show d + 1 + 2 = (d + 2) + 1 by omega, 𝔐                       (by omega)]
          have h2 : ∑ k ∈ 𝒷          1 (d + 1 + 1), Ncount (k + 1) * (fl k - fl (k + 1)) =
              (∑ k ∈ 𝒷          1 (d + 1), Ncount (k + 1) * (fl k - fl (k + 1))) +
                Ncount (d + 2) * (fl (d + 1) - fl (d + 2)) := by
            rw [show d + 1 + 1 = (d + 1) + 1 by omega, 𝔐                       (by omega)]
          rw [h1, h2, ih, hstep (d + 2)]
          ring
      rw [hK0_eq, hsbp M]
      have hN1_nn : 0 ≤ Ncount 1 * fl 1 :=
        mul_nonneg (𝓑                 fun _ _ => hw_nn _) (hfl_nn 1)
      have htop : Ncount (M + 2) * fl (M + 1) ≤ 17 * C0 * (m : ℝ) := by
        have hfl_top : fl (M + 1) ≤ 1 := by
          dsimp [fl]
          have h1 := 𝒸                          (by positivity : 0 < 1 + r ^ 2 / ((M + 1 : ℕ) : ℝ) ^ 2)
          have hM1 : r ≤ ((M + 1 : ℕ) : ℝ) := by
            have : (K0 : ℝ) - 1 = ((M + 1 : ℕ) : ℝ) := by
              have : M + 1 + 1 = K0 := by dsimp [M]; omega
              have hcast : ((M + 1 : ℕ) : ℝ) + 1 = (K0 : ℝ) := by exact_mod_cast this
              linarith
            linarith
          have hdiv : r ^ 2 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact pow_le_pow_left₀ hrpos.le hM1 2
          linarith
        have hN_top : Ncount (M + 2) ≤ 17 * C0 * (m : ℝ) := by
          rw [← hK0_eq]
          have h1 := hNcount_le K0
          dsimp [C0] at *; nlinarith [hw_nn 0]
        calc
          Ncount (M + 2) * fl (M + 1) ≤ (17 * C0 * (m : ℝ)) * 1 :=
            mul_le_mul hN_top hfl_top (hfl_nn _) (by positivity)
          _ = 17 * C0 * (m : ℝ) := mul_one _
      have hdiff_sum : ∑ k ∈ 𝒷          1 (M + 1), Ncount (k + 1) * (fl k - fl (k + 1)) ≤
          128 * C0 * (m : ℝ) := by
        have hterm_le : ∀ k ∈ 𝒷          1 (M + 1),
            Ncount (k + 1) * (fl k - fl (k + 1)) ≤ 8 * C0 := by
          intro k hk
          have hk1 : 1 ≤ k := (𝕆.mp              hk).1
          set x : ℝ := (k : ℝ)
          have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hk1
          have hxpos : 0 < x := by linarith
          have hN_k : Ncount (k + 1) ≤ C0 * (x + 1) := by
            have h1 := hNcount_le (k + 1)
            dsimp [C0, x] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          have hcast : ((k + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
          have hfl_diff : fl k - fl (k + 1) ≤
              r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)) := by
            dsimp [fl]
            rw [hcast, ← Real.log_div (by positivity) (by positivity)]
            have hratio : (1 + r ^ 2 / x ^ 2) / (1 + r ^ 2 / (x + 1) ^ 2) =
                1 + r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)) := by
              have h1 : (x : ℝ) ≠ 0 := hxpos.ne'
              have h2 : x + 1 ≠ 0 := by linarith
              have h3 : (x + 1) ^ 2 + r ^ 2 ≠ 0 := by positivity
              field_simp [h1, h2, h3]; ring
            rw [hratio]
            linarith [𝒸                         
              (by positivity : 0 < 1 + r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)))]
          have hfl_nn_diff : 0 ≤ fl k - fl (k + 1) := by
            dsimp [fl]; rw [sub_nonneg]
            refine 𝒵               (by positivity) ?_
            gcongr; exact_mod_cast 𝖟           k
          calc
            Ncount (k + 1) * (fl k - fl (k + 1))
                ≤ (C0 * (x + 1)) * (r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2))) :=
                  mul_le_mul hN_k hfl_diff hfl_nn_diff (by positivity)
            _ ≤ 8 * C0 := by
                  rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < x ^ 2 * ((x + 1) ^ 2 + r ^ 2))]
                  have h1 : 2 * x + 1 ≤ 2 * (x + 1) := by linarith
                  have h2 : (x + 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
                  have h3 : (x + 1) * (2 * x + 1) ≤ 8 * x ^ 2 := by nlinarith
                  have h4 : r ^ 2 ≤ (x + 1) ^ 2 + r ^ 2 := by linarith [sq_nonneg (x + 1)]
                  nlinarith [mul_le_mul h3 h4 (sq_nonneg r) (by positivity)]
        calc
          ∑ k ∈ 𝒷          1 (M + 1), Ncount (k + 1) * (fl k - fl (k + 1))
              ≤ ∑ _k ∈ 𝒷          1 (M + 1), (8 * C0) := 𝓒                 hterm_le
          _ = ((𝒷          1 (M + 1)).card : ℝ) * (8 * C0) := by simp
          _ ≤ (K0 : ℝ) * (8 * C0) := by
                have hc : (𝒷          1 (M + 1)).card ≤ K0 := by simp; omega
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ ≤ (16 * (m : ℝ)) * (8 * C0) := mul_le_mul_of_nonneg_right hK0_le (by positivity)
          _ = 128 * C0 * (m : ℝ) := by ring
      have hCm_nn : 0 ≤ C0 * (m : ℝ) := by positivity
      linarith
    have hprod_tot : ‖Fblk 0 s‖ * (∏ k ∈ 𝒷          1 K0, ‖Fblk k s‖) * 𝒜        (tailLog K0 s).re ≤
        𝒜        (Cp * (m : ℝ)) := by
      calc
        ‖Fblk 0 s‖ * (∏ k ∈ 𝒷          1 K0, ‖Fblk k s‖) * 𝒜        (tailLog K0 s).re
            ≤ 𝒜        (10 * w 0 / δ0 * (m : ℝ)) * 𝒜        (180 * C0 * (m : ℝ)) *
                𝒜        (24 * C0 * (m : ℝ)) := by
              refine mul_le_mul
                (mul_le_mul hblk0 (hblk_pos.trans (𝒯.mpr               hsum_fl))
                  (ņ                  fun _ _ => norm_nonneg _) (𝒬            _).le)
                (𝒯.mpr               htail_up) (𝒬            _).le (by positivity)
        _ = 𝒜        ((10 * w 0 / δ0 + 204 * C0) * (m : ℝ)) := by
              rw [← 𝓅           , ← 𝓅           ]; congr 1; ring
        _ ≤ 𝒜        (Cp * (m : ℝ)) := by
              refine 𝒯.mpr               ?_
              dsimp [Cp]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    exact hprod_tot
  obtain ⟨Cp, hCppos, hCp⟩ := hP_exp_bound
  -- Combine with linear h(z) to get ‖xi4(4m+1)‖ ≤ exp(C_all * m)
  let Call : ℝ := Cp + |(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖ + 1
  have hCallpos : 0 < Call := by positivity
  have hxi_exp : ∀ m : ℕ, 1 ≤ m → ‖xi4 ((4 * m + 1 : ℕ) : ℂ)‖ ≤ 𝒜        (Call * (m : ℝ)) := by
    intro m hm
    rw [hxi_eq_PQ, ← hh_exp, norm_mul, 𝒿               , hh_linear]
    have hhm : (h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (((4 * m + 1 : ℕ) : ℂ) - 1 / 2)).re ≤
        (|(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : (h (1 / 2 : ℂ)).re ≤ |(h (1 / 2 : ℂ)).re| * (m : ℝ) :=
        le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hm1)
      have h2 : (deriv h (1 / 2 : ℂ) * (((4 * m + 1 : ℕ) : ℂ) - 1 / 2)).re ≤
          5 * ‖deriv h (1 / 2 : ℂ)‖ * (m : ℝ) := by
        refine (𝔁                  _).trans ?_
        rw [norm_mul]
        have h3 : ‖((4 * m + 1 : ℕ) : ℂ) - 1 / 2‖ ≤ 5 * (m : ℝ) := by
          have : ((4 * m + 1 : ℕ) : ℂ) - 1 / 2 = ((4 * (m : ℝ) + 1 / 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, 𝒩                , 𝒦                   (by positivity)]
          linarith
        calc
          ‖deriv h (1 / 2 : ℂ)‖ * ‖((4 * m + 1 : ℕ) : ℂ) - 1 / 2‖
              ≤ ‖deriv h (1 / 2 : ℂ)‖ * (5 * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = 5 * ‖deriv h (1 / 2 : ℂ)‖ * (m : ℝ) := by ring
      rw [𝖁             ]
      linarith
    calc
      ‖P ((4 * m + 1 : ℕ) : ℂ)‖ *
          𝒜        (h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (((4 * m + 1 : ℕ) : ℂ) - 1 / 2)).re
          ≤ 𝒜        (Cp * (m : ℝ)) *
              𝒜        ((|(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ)) :=
            mul_le_mul (hCp m hm) (𝒯.mpr               hhm) (𝒬            _).le (𝒬            _).le
      _ = 𝒜        ((Cp + |(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ)) := by
            rw [← 𝓅           ]; congr 1; ring
      _ ≤ 𝒜        (Call * (m : ℝ)) := by
            refine 𝒯.mpr               ?_
            dsimp [Call]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  -- Pick m large enough that (1/2) * π^{-(2m+1)} * m^m > exp(Call * m)
  let m0 : ℕ := ⌈2 * Real.pi ^ 3 * 𝒜        Call⌉₊ + 2
  have hm0 : 1 ≤ m0 := by dsimp [m0]; omega
  have hlo := xi4_real_lower_bound m0 hm0
  have hhi := hxi_exp m0 hm0
  have hm0_ge : 2 * Real.pi ^ 3 * 𝒜        Call ≤ (m0 : ℝ) := by
    dsimp [m0]; push_cast
    linarith [𝓶           (2 * Real.pi ^ 3 * 𝒜        Call)]
  have hcontra_num : 𝒜        (Call * (m0 : ℝ)) <
      (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (m0 : ℝ) ^ m0 := by
    have hpi_gt1 : 1 < Real.pi := by linarith [𝔒               ]
    have hpow_gt : (2 * Real.pi ^ 3 * 𝒜        Call) ^ m0 ≤ (m0 : ℝ) ^ m0 :=
      pow_le_pow_left₀ (by positivity) hm0_ge m0
    have hlhs_eq : 𝒜        (Call * (m0 : ℝ)) = (𝒜        Call) ^ m0 := by
      rw [mul_comm, 𝔓               ]
    have hpi_pow : Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (Real.pi ^ 3) ^ m0 = Real.pi ^ (m0 - 1 : ℕ) := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ 𝓓.ne'          ]
      congr 1; omega
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m0 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m0 := pow_le_pow_right₀ (by norm_num) hm0
      simpa using this
    have hpi_m1 : 1 ≤ Real.pi ^ (m0 - 1 : ℕ) := one_le_pow₀ hpi_gt1.le
    have hstrict : (𝒜        Call) ^ m0 <
        (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (2 * Real.pi ^ 3 * 𝒜        Call) ^ m0 := by
      rw [mul_pow, mul_pow]
      have hrew : (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) *
            ((2 : ℝ) ^ m0 * (Real.pi ^ 3) ^ m0 * (𝒜        Call) ^ m0) =
          ((1 / 2 : ℝ) * (2 : ℝ) ^ m0 * Real.pi ^ (m0 - 1 : ℕ)) * (𝒜        Call) ^ m0 := by
        rw [← hpi_pow]; ring
      rw [hrew]
      have hcoef : 1 < (1 / 2 : ℝ) * (2 : ℝ) ^ m0 * Real.pi ^ (m0 - 1 : ℕ) := by
        have h2m2 : (4 : ℝ) ≤ (2 : ℝ) ^ m0 := by
          have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ m0 := pow_le_pow_right₀ (by norm_num) (by dsimp [m0]; omega)
          norm_num at this; exact this
        nlinarith
      nlinarith [pow_pos (𝒬            Call) m0]
    rw [hlhs_eq]
    exact lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left hpow_gt (by positivity))
  linarith

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Finset

private lemma sin_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ 𝓇        x := by
  have hc : (1 : ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ 𝓓          ).mpr (by linarith [Real.pi_lt_four])
  have h := Real.mul_le_sin hx (by linarith [𝔒               ])
  linarith [mul_le_mul_of_nonneg_right hc hx]

private noncomputable def primitiveTerm (h γ y : ℝ) : ℝ :=
  zeroWeight γ * (𝓔         (h*γ/2))^2 * (1-𝓈        (γ*y))

private lemma primitiveTerm_nonneg (h γ y : ℝ) : 0 ≤ primitiveTerm h γ y :=
  mul_nonneg (mul_nonneg (zeroWeight_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr (Real.cos_le_one _))

private lemma primitiveTerm_lower {h γ : ℝ} (hh : 0 < h) (hg : 1 ≤ γ) (hx : γ*h ≤ 1) :
    ((analyticOrderAt L4 (1/2 + (γ : ℂ)*I)).toNat : ℝ) * (h^2/64) ≤ primitiveTerm h γ h := by
  let x := h*γ/2
  have hγ : 0 < γ := by linarith
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; nlinarith
  have hsin := sin_lower hx0.le hx1
  have hsinc : 1/2 ≤ 𝓔         x := by
    rw [𝔣                    hx0.ne', le_div_iff₀ hx0]; linarith
  have hc : (γ*h)^2/8 ≤ 1 - 𝓈        (γ*h) := by
    rw [show γ*h = 2*x by dsimp [x]; ring, Real.cos_two_mul_eq_one_sub]
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ x/2) hsin 2]
  have hs : (1/4 : ℝ) ≤ (𝓔         x)^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hsinc 2
    norm_num at this; exact this
  let m : ℝ := (analyticOrderAt L4 (1/2 + (γ : ℂ)*I)).toNat
  have hm : 0 ≤ m := 𝒰               _
  have hd : 0 < (1/4 : ℝ) + γ^2 := by positivity
  have hsq : 1 ≤ γ^2 := by nlinarith [sq_nonneg (γ-1)]
  calc
    m*(h^2/64) ≤ m*((1/4)*((γ*h)^2/8)/(1/4+γ^2)) := by
      apply mul_le_mul_of_nonneg_left _ hm
      rw [le_div_iff₀ hd]
      nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ γ^2 - 1/4 by linarith)]
    _ = zeroWeight γ * ((1/4)*((γ*h)^2/8)) := by dsimp [zeroWeight, m]; ring
    _ ≤ zeroWeight γ * ((𝓔         x)^2*(1-𝓈        (γ*h))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hs hc (by positivity) (sq_nonneg _)) (zeroWeight_nonneg _)
    _ = primitiveTerm h γ h := by dsimp [primitiveTerm, x]; ring

/-- Uniform trigonometric truncation and the large zero count force arbitrarily negative
values. Integrating the sine terms produces nonnegative multiples of one minus cosine
at every frequency, so the omitted frequencies cannot cancel the selected block. -/
theorem spectral_deep_trough (hRH : ∀ s : ℂ, 1/2 < s.re → L4 s ≠ 0) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∃ y : ℝ, profile M y ≤ -K := by
  classical
  let B := ∑' γ, zeroWeight γ
  have hB : 0 ≤ B := tsum_nonneg zeroWeight_nonneg
  let A := |K| + B + 4
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨T,Z,hT,hZ,hcount⟩ := critical_line_zero_count_param (64*A) (by positivity) hRH
  let h := 1/T
  have hT0 : 0 < T := by linarith
  have hh : 0 < h := by dsimp [h]; positivity
  let G := Z.filter (fun γ => 1 ≤ γ ∧ γ ≤ T/2)
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp (uniform_profile hh) 1 zero_lt_one)
  let W := Z₀ ∪ G
  let F := fun y => ∑ γ ∈ W, primitiveTerm h γ y
  let D := fun y => ∑ γ ∈ W, zeroWeight γ * (𝓔         (h*γ/2))^2 * γ * 𝓇        (γ*y)
  let P := fun y => ∑ γ ∈ W, trigTerm h γ y
  have hclose (y : ℝ) : |profile h y - P y| < 1 := hZ₀ W subset_union_left y
  have hder (y : ℝ) : HasDerivAt F (D y) y := by
    apply HasDerivAt.fun_sum
    intro γ _
    have hd := (((hasDerivAt_id y).const_mul γ).cos.neg.const_add 1).const_mul
      (zeroWeight γ * (𝓔         (h*γ/2))^2)
    convert! hd using 1
    simp
    ring
  have hF0 : F 0 = 0 := by simp [F, primitiveTerm]
  have hsum : A * h < F h := by
    calc
      A * h < (∑ γ ∈ G, ((analyticOrderAt L4 (1/2 + (γ : ℂ)*I)).toNat : ℝ)) * (h^2/64) := by
        have he : A*h = 64*A*T*(h^2/64) := by dsimp [h]; field_simp
        rw [he]
        exact mul_lt_mul_of_pos_right hcount (by positivity)
      _ = _ := 𝓨              ..
      _ ≤ ∑ γ ∈ G, primitiveTerm h γ h := by
        apply sum_le_sum
        intro γ hγ
        obtain ⟨_,hg,hg'⟩ := mem_filter.mp hγ
        apply primitiveTerm_lower hh hg
        dsimp [h]; rw [mul_one_div, div_le_one hT0]; linarith
      _ ≤ F h := sum_le_sum_of_subset_of_nonneg subset_union_right fun γ _ _ => primitiveTerm_nonneg ..
  obtain ⟨y, _, hy⟩ := exists_hasDerivAt_eq_slope F D hh
    (continuous_iff_continuousAt.mpr (fun u => (hder u).continuousAt)).continuousOn
    (fun u _ => hder u)
  rw [hF0, sub_zero, sub_zero] at hy
  have hD : A < D y := by rw [hy]; exact (lt_div_iff₀ hh).mpr hsum
  have hodd : P (-y) - P y = 2 * D y := by
    dsimp only [P,D]
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro γ _
    simp only [trigTerm, mul_neg, 𝖙           , 𝖘           , sinCoeff]
    ring
  refine ⟨h, hh, y, ?_⟩
  have heven := (abs_le.mp (profile_reflection_bound hh y)).2
  change profile h y + profile h (-y) ≤ B at heven
  dsimp [A] at hD
  linarith [(abs_lt.mp (hclose y)).2, (abs_lt.mp (hclose (-y))).1, le_abs_self K]

end OMA.ChebyshevZeroCount

noncomputable section
namespace OMA.ChebyshevLocal
open Complex MeasureTheory Set Filter Topology Metric

theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [𝓚             ]
      linarith [hre (z₀ + w) hw']
    have hbc := ı                              hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, 𝒩                , 𝒦                   hR.le, norm_mul, 𝔭                ] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← 𝓋                        , ← 𝓋                        ]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : 𝓛              w = R ^ 2 := by
      rw [𝓋                        , hz]
    rw [hzr, map_mul, 𝕔                    ]
    have h1 : 𝓛              (w - a) = 𝓛              w - 2 * (w * starRingEnd ℂ a).re + 𝓛              a := by
      rw [𝕥                 , 𝓎                   , 𝓎                   ]
      simp [𝓥             ]; ring
    have h2 : 𝓛              ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + 𝓛              a * 𝓛              w := by
      rw [𝕥                 , map_pow, 𝕔                    , map_mul, Ě                  ]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, 𝓊                ]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, č                    ]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := İ               (a * starRingEnd ℂ w)
          rw [map_mul, 𝓊                , mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, 𝒩                ,
    𝒦                   hR.le]

set_option maxHeartbeats 2000000 in
theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Š                          (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := 𝔍                                              Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      · 
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          𝔍                                              Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      · 
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (𝔲                               hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, 𝔏            , 𝕌             ]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (𝖚.mpr            ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := 𝖚.mp            (List.prod_eq_zero_iff.mp h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

set_option maxHeartbeats 2000000 in
theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, 𝒩                ,
      𝒦                   hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (𝔉        0 1) := by
        rw [𝒹              zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (𝓌.continuousOn.mul                         continuousOn_const)
      exact (hcw.mono 𝕮                   ).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (𝔉        0 1) := by
        rw [𝒹              zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (𝓌.continuousOn.mul                         continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (𝔉        0 1) := by
        rw [𝒹              zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (𝓌.continuousOn.mul                         continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (𝓌.continuousOn.mul                        
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono 𝕮                   ).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [𝔤              zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, 𝒩                , 𝒦                   hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [𝔤              zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [ă            ]
      ring
  
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ 𝔉        (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [𝒹              zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (𝔉        0 1) := by
      rw [𝒹              zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (𝓌.continuousOn.mul                         continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (𝓌.continuousOn.mul                        
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← 𝒻              , neg_add_cancel, 𝓽               , mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (𝓱                  ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (𝓱                  ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (𝓪                    a hρ))
      (fun ρ hρ => hnz ρ (𝓪                    a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [𝔏            , 𝕌             , 𝕏            ]
    field_simp [ha_nz]

private lemma norm_center_prod {c : ℂ} (Z : List ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ closedBall c (11/6)) :
    ‖(Z.map (fun ρ => blaschkeFactor c (15/8) ρ c)).prod‖ ≤ (44/45 : ℝ)^Z.length := by
  induction Z with
  | nil => simp
  | cons a Z ih =>
    simp only [𝔏            , 𝕌             , norm_mul, 𝕂               , pow_succ]
    rw [mul_comm, blaschkeFactor_norm_center (by norm_num)]
    apply mul_le_mul (ih (fun ρ hρ => hZ _ (𝓪                    _ hρ))) _ (by positivity)
      (by positivity)
    have h := hZ a (𝓱                  ..)
    rw [mem_closedBall, dist_eq_norm] at h
    linarith

private lemma deriv_zero_free_factor {h : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hd : DifferentiableOn ℂ h (ball c (11/6)))
    (hn : ∀ w ∈ ball c (11/6), h w ≠ 0)
    (hA : ∀ w ∈ ball c (11/6), ‖h w‖ ≤ A * ‖h c‖)
    (hz : z ∈ closedBall c (7/4)) :
    ‖deriv h z / h z‖ ≤ 5000 * 𝒞        A := by
  obtain ⟨L,h0,hL,he⟩ := exists_holomorphic_log_ball (by norm_num) hd hn
  have hLd : DifferentiableOn ℂ L (ball c (11/6)) :=
    fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
  have hc : 0 < ‖h c‖ := norm_pos_iff.mpr (hn _ (mem_ball_self (by norm_num)))
  have hre : ∀ w ∈ ball c (11/6), (L w).re ≤ 𝒞        A := by
    intro w hw
    have hpos := norm_pos_iff.mpr (div_ne_zero (hn _ hw) (norm_pos_iff.mp hc))
    have hh : ‖h w / h c‖ ≤ A := by rw [norm_div, div_le_iff₀ hc]; exact hA _ hw
    have hh' := 𝒵               hpos hh
    rwa [← he w hw, 𝒿               , 𝓫           ] at hh'
  have hsub : closedBall z (1/24) ⊆ ball c (11/6) := by
    intro w hw
    rw [mem_ball]
    linarith [dist_triangle w z c, mem_closedBall.mp hw, mem_closedBall.mp hz]
  have hdiff := hLd.diffContOnCl_ball hsub
  have hbound : ∀ w ∈ sphere z (1/24), ‖L w‖ ≤ 86 * 𝒞        A := by
    intro w hw
    have hw' : ‖w-c‖ ≤ 43/24 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w z c, mem_sphere.mp hw, mem_closedBall.mp hz]
    have hh := borelCaratheodory_sub_center (by norm_num) (by norm_num) hLd hre hw'
    rw [h0, sub_zero, zero_re, sub_zero] at hh
    norm_num at hh
    linarith
  have hh := Ę                                                  (by norm_num) hdiff hbound
  have hz' : z ∈ ball c (11/6) := hsub (mem_closedBall_self (by norm_num))
  rw [(hL _ hz').deriv] at hh
  linarith [hre c (mem_ball_self (by norm_num)), show (L c).re = 0 by simp [h0]]

private def reflectionTerm (c ρ z : ℂ) :=
  starRingEnd ℂ (ρ-c) / ((15/8 : ℂ)^2 - starRingEnd ℂ (ρ-c)*(z-c))

private lemma norm_reflectionTerm {c ρ z : ℂ} (hρ : ρ ∈ closedBall c (11/6))
    (hz : z ∈ closedBall c (7/4)) : ‖reflectionTerm c ρ z‖ ≤ 8 := by
  rw [mem_closedBall, dist_eq_norm] at hρ hz
  have hm := mul_le_mul hρ hz (norm_nonneg _) (by norm_num)
  have h := norm_sub_norm_le ((15/8 : ℂ)^2) (starRingEnd ℂ (ρ-c)*(z-c))
  rw [norm_pow, norm_mul, 𝔭                ] at h
  rw [norm_div] at h
  norm_num only [𝔩                 , 𝖔             ] at h
  unfold reflectionTerm
  rw [norm_div, 𝔭                , div_le_iff₀ (by linarith)]
  linarith

private lemma factor_deriv {c ρ z : ℂ} (hρ : ρ ∈ closedBall c (11/6))
    (hz : z ∈ closedBall c (7/4)) (hn : z ≠ ρ) :
    HasDerivAt (blaschkeFactor c (15/8) ρ)
      (blaschkeFactor c (15/8) ρ z * (1/(z-ρ) + reflectionTerm c ρ z)) z := by
  rw [mem_closedBall, dist_eq_norm] at hρ hz
  have hden := blaschkeFactor_denom_ne_zero (R := 15/8) (by norm_num)
    (lt_of_le_of_lt hρ (by norm_num)) (hz.trans (by norm_num))
  push_cast at hden
  have h := ((((hasDerivAt_id z).sub_const ρ).const_mul (15/8 : ℂ)).div
    ((((hasDerivAt_id z).sub_const c).const_mul (starRingEnd ℂ (ρ-c))).const_sub ((15/8 : ℂ)^2))
    hden)
  unfold blaschkeFactor
  push_cast
  apply h.congr_deriv
  let D := (15/8 : ℂ)^2 - starRingEnd ℂ (ρ-c)*(z-c)
  let u := z-ρ
  let v := starRingEnd ℂ (ρ-c)
  change (15/8 * 1 * D - 15/8 * u * -(v*1)) / D^2 = (15/8 * u / D) * (1/u + v/D)
  have hD : D ≠ 0 := hden
  have hu : u ≠ 0 := sub_ne_zero.mpr hn
  field_simp [hD,hu]
  ring

private lemma sum_reflections_bound {c z : ℂ} (Z : List ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ closedBall c (11/6)) (hz : z ∈ closedBall c (7/4)) :
    ‖(Z.map (fun ρ => reflectionTerm c ρ z)).sum‖ ≤ 8 * Z.length := by
  induction Z with
  | nil => simp
  | cons a Z ih =>
    simp only [𝔏            , 𝕏            , 𝕂               , 𝖜           , 𝕣           ]
    have h := ih (fun ρ hρ => hZ _ (𝓪                    _ hρ))
    linarith [norm_add_le (reflectionTerm c a z) ((Z.map (fun ρ => reflectionTerm c ρ z)).sum),
      norm_reflectionTerm (hZ _ (𝓱                  ..)) hz]

/-- Removing the nearby zeros leaves a logarithmic derivative controlled by the
logarithm of the maximum modulus relative to its central value. Repeated roots appear
repeatedly in the list of linear fractions. -/
theorem local_poles {f : ℂ → ℂ} {c : ℂ} {A : ℝ} (hA : 1 ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall c (15/8))) (hc : f c ≠ 0)
    (hmax : ∀ w ∈ sphere c (15/8), ‖f w‖ ≤ A * ‖f c‖) :
    ∃ Z : List ℂ,
      (∀ ρ ∈ Z, ρ ∈ closedBall c (11/6) ∧ f ρ = 0) ∧
      (Z.length : ℝ) ≤ 𝒞        A / 𝒞        (45/44) ∧
      ∀ z ∈ closedBall c (7/4), f z ≠ 0 →
        ‖deriv f z / f z - (Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤
          (5000 + 8 / 𝒞        (45/44)) * 𝒞        A := by
  obtain ⟨Z,h,hZ,_,hhol,hnz,hfac,hbound⟩ := exists_blaschke_factorization
    (r := 11/6) (by norm_num) (by norm_num) hf hc hmax
  let P := fun w => (Z.map (fun ρ => blaschkeFactor c (15/8) ρ w)).prod
  have hcen : f c = h c * P c := hfac _ (mem_closedBall_self (by norm_num))
  have hncen := congrArg norm hcen
  rw [norm_mul] at hncen
  have hZr := fun ρ hρ => (hZ ρ hρ).1
  have hP := norm_center_prod Z hZr
  change ‖P c‖ ≤ _ at hP
  have hP1 : (44/45:ℝ)^Z.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hch : ‖f c‖ ≤ ‖h c‖ := by
    rw [hncen]; exact mul_le_of_le_one_right (norm_nonneg _) (hP.trans hP1)
  have hA' := hbound c (mem_closedBall_self (by norm_num))
  have hunit : 1 ≤ A * (44/45 : ℝ)^Z.length := by
    apply le_of_mul_le_mul_left (a := ‖f c‖) _ (norm_pos_iff.mpr hc)
    rw [mul_one]
    calc
      ‖f c‖ = ‖h c‖ * ‖P c‖ := hncen
      _ ≤ (A * ‖f c‖) * (44/45 : ℝ)^Z.length :=
        mul_le_mul hA' hP (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hlog := 𝒵               zero_lt_one hunit
  rw [Real.log_one, 𝔳            (by linarith) (by positivity), 𝕚           ,
    show 𝒞        (44/45) = -𝒞        (45/44) by
      rw [← Real.log_inv]; congr 1; norm_num] at hlog
  have hlength : (Z.length : ℝ) ≤ 𝒞        A / 𝒞        (45/44) := by
    rw [le_div_iff₀ (𝒾            (by norm_num))]; linarith
  refine ⟨Z, fun ρ hρ => ⟨hZr _ hρ,(hZ _ hρ).2.2⟩, hlength, ?_⟩
  intro z hz hfz
  have hsmall : ball c (11/6) ⊆ closedBall c (15/8) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hzbig : z ∈ ball c (15/8) :=
    closedBall_subset_ball (by norm_num : (7/4 : ℝ) < 15/8) hz
  have hhz := hnz z (closedBall_subset_closedBall (by norm_num) hz)
  have hhd := (hhol _ (ball_subset_closedBall hzbig)).differentiableAt
  have hb := deriv_zero_free_factor (hhol.differentiableOn.mono hsmall)
    (fun w hw => hnz w (ball_subset_closedBall hw))
    (fun w hw => (hbound w (hsmall hw)).trans (mul_le_mul_of_nonneg_left hch (by linarith))) hz
  let B := fun ρ => blaschkeFactor c (15/8) ρ
  let d := fun ρ => 1/(z-ρ) + reflectionTerm c ρ z
  have hzp (ρ : ℂ) (hρ : ρ ∈ Z) : z ≠ ρ := fun he => hfz (he ▸ (hZ _ hρ).2.2)
  have hden (ρ : ℂ) (hρ : ρ ∈ Z) : B ρ z ≠ 0 := by
    have hr : ‖ρ-c‖ ≤ 11/6 := by simpa [mem_closedBall,dist_eq_norm] using hZr _ hρ
    have hzB : ‖z-c‖ ≤ 15/8 := by simpa [dist_eq_norm] using (mem_ball.mp hzbig).le
    have hd := blaschkeFactor_denom_ne_zero (R := 15/8) (by norm_num)
      (lt_of_le_of_lt hr (by norm_num)) hzB
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hzp _ hρ))) hd
  have hPd := hasDerivAt_logDeriv_list_prod (L := Z) (s₀ := z) (F := B)
    (F' := fun ρ => B ρ z * d ρ) (fun ρ hρ => factor_deriv (hZr _ hρ) hz (hzp _ hρ)) hden
  have heq : (Z.map (fun ρ => B ρ z * d ρ / B ρ z)) = Z.map d :=
    List.map_congr_left fun ρ hρ => mul_div_cancel_left₀ _ (hden _ hρ)
  rw [heq] at hPd
  have hev : f =ᶠ[𝓝 z] fun w => h w * P w :=
    𝒽                        (isOpen_ball.mem_nhds hzbig) fun w hw => hfac _ (ball_subset_closedBall hw)
  have hd := (hhd.hasDerivAt.mul hPd).congr_of_eventuallyEq hev
  have hfact : f z = h z * P z := hev.eq_of_nhds
  have hpnz : P z ≠ 0 := right_ne_zero_of_mul (hfact ▸ hfz)
  have hsplit : (Z.map d).sum = (Z.map (fun ρ => 1/(z-ρ))).sum +
      (Z.map (fun ρ => reflectionTerm c ρ z)).sum := by
    simp [d, List.sum_map_add]
  have hrewrite : deriv f z / f z - (Z.map (fun ρ => 1/(z-ρ))).sum =
      deriv h z / h z + (Z.map (fun ρ => reflectionTerm c ρ z)).sum := by
    rw [hd.deriv,hfact]
    change (deriv h z * P z + h z * (P z * (Z.map d).sum)) / _ - _ = _
    rw [hsplit]; field_simp; ring
  rw [hrewrite]
  have hn := sum_reflections_bound Z hZr hz
  linarith [norm_add_le (deriv h z / h z) ((Z.map (fun ρ => reflectionTerm c ρ z)).sum),
    show 8 * (𝒞        A / 𝒞        (45/44)) = (8 / 𝒞        (45/44)) * 𝒞        A by ring]
end OMA.ChebyshevLocal
end

namespace OMA.ChebyshevZeroCount

/-- A local partial-fraction estimate with a uniform logarithmic error, valid
up to distance seven quarters from the center and away from poles. -/
theorem logDeriv_L4_local_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      let c : ℂ := 2 + I * (t : ℂ)
      ∃ Z : List ℂ, (∀ ρ ∈ Z, ρ ∈ closedBall c (11/6) ∧ L4 ρ = 0) ∧
        (Z.length : ℝ) ≤ C * 𝒞        (|t|+2) ∧
        ∀ z ∈ closedBall c (7/4), L4 z ≠ 0 →
          ‖deriv L4 z / L4 z - (Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤ C * 𝒞        (|t|+2) := by
  obtain ⟨a,ha,hgrow⟩ := norm_L4_le_of_re_ge (by norm_num : (0:ℝ)<1/8)
  obtain ⟨b,hb,hlower⟩ := norm_LFunction_two_lower χ4
  let K := max 1 (2*a/b)
  have hK : 1 ≤ K := le_max_left _ _
  have hlog2 : 0 < 𝒞        2 := 𝒾            (by norm_num)
  have hD : 0 < 𝒞        (45/44) := 𝒾            (by norm_num)
  let V := 𝒞        K / 𝒞        2 + 1
  have hlogK := 𝒴               hK
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨(5000+8/𝒞        (45/44))*V, by positivity, fun t => ?_⟩
  let c : ℂ := 2 + I * (t : ℂ)
  have hc : c.re = 2 := by simp [c]
  have hcsize : ‖c‖ ≤ 2 + |t| := by simpa [c] using norm_add_le (2:ℂ) (I*(t:ℂ))
  have hlow : b ≤ ‖L4 c‖ := hlower _ hc
  let A := K*(|t|+2)
  have ht := abs_nonneg t
  have hA : 1 ≤ A := by
    dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ |t|+2 by positivity)]
  have hmax : ∀ w ∈ sphere c (15/8), ‖L4 w‖ ≤ A*‖L4 c‖ := by
    intro w hw
    have hdist : ‖w-c‖ = 15/8 := by simpa [mem_sphere,dist_eq_norm] using hw
    have hdiff := 𝒲                      (w-c)
    rw [sub_re,hc,hdist] at hdiff
    have hre : 1/8 ≤ w.re := by linarith [(abs_le.mp hdiff).1]
    have hnorm := norm_add_le (w-c) c
    rw [sub_add_cancel,hdist] at hnorm
    have hKb : 2*a ≤ K*b := (div_le_iff₀ hb).mp (le_max_right _ _)
    calc
      ‖L4 w‖ ≤ a*‖w‖ := hgrow w hre
      _ ≤ (2*a)*(|t|+2) := by
        have hwsize : ‖w‖ ≤ 2*(|t|+2) := by linarith
        linarith [mul_le_mul_of_nonneg_left hwsize ha.le]
      _ ≤ K*b*(|t|+2) := mul_le_mul_of_nonneg_right hKb (by positivity)
      _ = A*b := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by linarith)
  obtain ⟨Z,hZ,hlen,happrox⟩ := OMA.ChebyshevLocal.local_poles hA
    (fun w _ => L4_differentiable.analyticAt w) (norm_pos_iff.mp (hb.trans_le hlow)) hmax
  have htlog : 𝒞        2 ≤ 𝒞        (|t|+2) := 𝒵               (by norm_num) (by linarith)
  have hlogA : 𝒞        A ≤ V * 𝒞        (|t|+2) := by
    rw [show A = K*(|t|+2) by rfl, 𝔳            (by linarith) (by positivity)]
    have hs := mul_le_mul_of_nonneg_left htlog (div_nonneg hlogK hlog2.le)
    rw [div_mul_cancel₀ _ hlog2.ne'] at hs
    dsimp [V]; linarith
  refine ⟨Z,hZ,?_, fun z hz hn => (happrox z hz hn).trans ?_⟩
  · have hC : 1 / 𝒞        (45/44) ≤ 5000 + 8/𝒞        (45/44) := by
      linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hD.le,
        show 8/𝒞        (45/44) = 8*(1/𝒞        (45/44)) by ring]
    calc
      (Z.length : ℝ) ≤ _ := hlen
      _ = (1 / 𝒞        (45/44)) * 𝒞        A := by ring
      _ ≤ (5000+8/𝒞        (45/44))*(V*𝒞        (|t|+2)) :=
        mul_le_mul hC hlogA (𝒴               hA) (by positivity)
      _ = _ := by ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlogA (by positivity)

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

private lemma norm_poles_sum {z : ℂ} {d : ℝ} (Z : List ℂ)
    (hd : 0 < d) (hZ : ∀ ρ ∈ Z, d ≤ ‖z-ρ‖) :
    ‖(Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤ Z.length / d := by
  induction Z with
  | nil => simp
  | cons ρ Z ih =>
    simp only [𝔏            , 𝕏            , 𝕂               , 𝖜           , 𝕣           ]
    have h := ih (fun w hw => hZ w (𝓪                    _ hw))
    have hp : ‖1/(z-ρ)‖ ≤ 1/d := by
      rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hd (hZ _ (𝓱                  ..))
    rw [add_div]
    linarith [norm_add_le (1/(z-ρ)) ((Z.map (fun w => 1/(z-w))).sum)]

/-- Distance to the critical-line zeros controls the logarithmic derivative throughout
the strip used for the rectangular contour. -/
theorem logDeriv_L4_strip_bound
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (d : ℝ), 1/4 ≤ z.re → z.re ≤ 2 → 0 < d →
      (∀ γ : ℝ, L4 (1/2 + (γ:ℂ)*I) = 0 → d ≤ ‖z-(1/2 + (γ:ℂ)*I)‖) →
      ‖deriv L4 z / L4 z‖ ≤ C * 𝒞        (|z.im|+2) * (1+1/d) := by
  obtain ⟨C,hC,happrox⟩ := logDeriv_L4_local_approx
  refine ⟨C,hC,?_⟩
  intro z d hσ hσ' hd hgap
  by_cases hn : L4 z = 0
  · rw [hn, div_zero, norm_zero]
    have : 0 ≤ 𝒞        (|z.im|+2) := 𝒴               (by linarith [abs_nonneg z.im])
    positivity
  obtain ⟨Z,hZ,hlen,herr⟩ := happrox z.im
  let c : ℂ := 2+I*(z.im:ℂ)
  have hdist : z ∈ closedBall c (7/4) := by
    rw [mem_closedBall,dist_eq_norm]
    have he : z-c = ((z.re-2 : ℝ):ℂ) := by apply 𝓰           <;> simp [c]
    rw [he,𝒩                ,Real.norm_of_nonpos (by linarith)]; linarith
  have hlist : ∀ ρ ∈ Z, d ≤ ‖z-ρ‖ := by
    intro ρ hρ
    obtain ⟨hr,hr0⟩ := hZ ρ hρ
    have hρre := 𝒲                      (ρ-c)
    have hr' : ‖ρ-c‖ ≤ 11/6 := by simpa [c,mem_closedBall,dist_eq_norm] using hr
    have hc : c.re = 2 := by simp [c]
    rw [sub_re,hc] at hρre
    have hp : 0 < ρ.re := by linarith [(abs_le.mp (hρre.trans hr')).1]
    have hlt : ρ.re < 1 := by
      by_contra! h
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) h hr0
    have hline : (1/2 + (ρ.im : ℂ)*I) = ρ := by
      apply 𝓰           <;> simp [hGRH _ hp hlt hr0]
    simpa only [hline] using hgap ρ.im (by rw [hline]; exact hr0)
  have he := herr z hdist hn
  have hs := norm_poles_sum Z hd hlist
  have hlen' := div_le_div_of_nonneg_right hlen hd.le
  have htri := norm_add_le (deriv L4 z / L4 z - (Z.map (fun ρ => 1/(z-ρ))).sum)
    ((Z.map (fun ρ => 1/(z-ρ))).sum)
  rw [sub_add_cancel] at htri
  calc
    _ ≤ C * 𝒞        (|z.im|+2) + C * 𝒞        (|z.im|+2) / d := by linarith
    _ = _ := by ring

theorem logDeriv_L4_left_bound
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = 1/4 →
      ‖deriv L4 z / L4 z‖ ≤ C * 𝒞        (|z.im|+2) := by
  obtain ⟨C,hC,h⟩ := logDeriv_L4_strip_bound hGRH
  refine ⟨5*C,by positivity,?_⟩
  intro z hz
  have hgap (γ : ℝ) : (1:ℝ)/4 ≤ ‖z-(1/2 + (γ:ℂ)*I)‖ := by
    have hh := 𝒲                      (z-(1/2 + (γ:ℂ)*I))
    norm_num [hz] at hh ⊢
    exact hh
  have := h z (1/4) hz.ge (by linarith) (by norm_num) (fun γ _ => hgap γ)
  linarith

theorem logDeriv_L4_horizontal_bound
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ t ∈ Set.Icc T (T+1),
      ∀ z : ℂ, 1/4 ≤ z.re → z.re ≤ 2 → |z.im| = t →
        L4 z ≠ 0 ∧ ‖deriv L4 z / L4 z‖ ≤ C * 𝒞        (t+2)^2 := by
  obtain ⟨C,hC,h⟩ := logDeriv_L4_strip_bound hGRH
  obtain ⟨a,ha,hsep⟩ := exists_separated_height
  have hl2 : 0 < 𝒞        2 := 𝒾            (by norm_num)
  refine ⟨C*(1/𝒞        2+1/a), by positivity, ?_⟩
  intro T hT
  obtain ⟨t,ht,hgap⟩ := hsep T hT
  refine ⟨t,ht,?_⟩
  intro z hz hz' him
  have hlog : 0 < 𝒞        (T+2) := 𝒾            (by linarith)
  have hlog' := 𝒵               (by linarith : 0 < T+2) (by linarith [ht.1] : T+2 ≤ t+2)
  have hgap' (γ : ℝ) (hγ : L4 (1/2 + (γ:ℂ)*I) = 0) :
      a/𝒞        (T+2) ≤ ‖z-(1/2 + (γ:ℂ)*I)‖ := by
    have hv := 𝓵                      (z-(1/2 + (γ:ℂ)*I))
    simp only [sub_im, add_im, div_ofNat_im, one_im, zero_div, zero_add, mul_I_im, ofReal_re] at hv
    by_cases hs : 0 ≤ z.im
    · rw [abs_of_nonneg hs] at him
      exact (hgap γ hγ).trans (him ▸ hv)
    · rw [abs_of_neg (lt_of_not_ge hs)] at him
      have hg : L4 (1/2 + ((-γ:ℝ):ℂ)*I) = 0 := by
        have he := L4_conj (1/2 + (γ:ℂ)*I)
        rw [hγ,map_zero] at he
        simpa only [map_add,map_div₀,map_one,map_ofNat,map_mul,𝓘                  ,
          𝔀             ,𝔧                 ,neg_mul,mul_neg] using he
      have := hgap (-γ) hg
      rw [← him, sub_neg_eq_add] at this
      simpa only [show -z.im + γ = -(z.im-γ) by ring, abs_neg] using this.trans
        (by simpa only [show -z.im + γ = -(z.im-γ) by ring, abs_neg] using hv)
  have hd : 0 < a/𝒞        (T+2) := by positivity
  constructor
  · intro hn
    have hlt : z.re < 1 := by
      by_contra! h1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) h1 hn
    have he : (1/2 + (z.im:ℂ)*I) = z := by apply 𝓰           <;> simp [hGRH z (by linarith) hlt hn]
    have hh := hgap' z.im (by rw [he]; exact hn)
    rw [he, sub_self, norm_zero] at hh
    linarith
  · have hh := h z _ hz hz' hd hgap'
    rw [him] at hh
    have htl : 𝒞        2 ≤ 𝒞        (t+2) := 𝒵               (by norm_num) (by linarith [ht.1])
    have hu : 1 ≤ 𝒞        (t+2)/𝒞        2 := (one_le_div hl2).mpr htl
    have hh' : 1+1/(a/𝒞        (T+2)) ≤
        (1/𝒞        2+1/a)*𝒞        (t+2) := by
      rw [one_div_div]
      have hh'' := div_le_div_of_nonneg_right hlog' ha.le
      linarith [show (1/𝒞        2+1/a)*𝒞        (t+2) =
        𝒞        (t+2)/𝒞        2 + 𝒞        (t+2)/a by ring]
    exact hh.trans ((mul_le_mul_of_nonneg_left hh' (mul_nonneg hC.le (hl2.le.trans htl))).trans_eq (by ring))

end OMA.ChebyshevZeroCount

noncomputable section
namespace OMA.ChebyshevZeroCount
open Complex MeasureTheory Set Filter Topology Metric

/-- The Mellin transform of the triangle kernel, with the removable singularity filled in. -/
def Khat (M : ℝ) (w : ℂ) : ℂ := (dslope 𝓲            0 ((M:ℂ)*w/2))^2

lemma Khat_differentiable (M : ℝ) : Differentiable ℂ (Khat M) := by
  have hd : Differentiable ℂ (dslope 𝓲            0) := by
    rw [← differentiableOn_univ, 𝔲                               univ_mem]
    exact ħ.differentiableOn                          
  exact (hd.comp (show Differentiable ℂ (fun w : ℂ => (M:ℂ)*w/2) by fun_prop)).pow 2

@[simp] lemma Khat_zero (M : ℝ) : Khat M 0 = 1 := by
  simp [Khat, dslope_same, 𝕦                 ]

lemma Khat_eq {M : ℝ} {w : ℂ} (h : (M:ℂ)*w/2 ≠ 0) :
    Khat M w = (𝓲            ((M:ℂ)*w/2) / ((M:ℂ)*w/2))^2 := by
  rw [Khat, dslope_of_ne _ h, slope_def_module]
  simp [div_eq_inv_mul]

lemma Khat_imaginary (M γ : ℝ) :
    Khat M ((γ:ℂ)*I) = ((𝓔         (M*γ/2))^2 : ℝ) := by
  let x := M*γ/2
  have he : (M:ℂ)*((γ:ℂ)*I)/2 = (x:ℂ)*I := by dsimp [x]; push_cast; ring
  by_cases hx : x = 0
  · simp [Khat,he,hx,dslope_same,𝕦                 ,show M*γ/2=0 from hx]
  have hne : (x:ℂ)*I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) I_ne_zero
  rw [Khat_eq (he ▸ hne),he,ċ                 , mul_div_mul_right _ _ I_ne_zero]
  change _ = ((𝓔         x ^ 2 : ℝ) : ℂ)
  rw [𝔣                    hx]; push_cast; rfl

private lemma affine_exp_integral (a b w : ℂ) (hw : w ≠ 0) (l r : ℝ) :
    (∫ u in l..r, (a+b*(u:ℂ))*cexp (w*(u:ℂ))) =
      (a+b*(r:ℂ)-b/w)*cexp (w*(r:ℂ))/w -
      (a+b*(l:ℂ)-b/w)*cexp (w*(l:ℂ))/w := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u _
    have hu : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 u := 𝕬.hasDerivAt                
    have hd := (((hu.const_mul b).const_add a).sub_const (b/w)).mul (hu.const_mul w).cexp
    apply (hd.div_const w).congr_deriv
    field_simp; ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Exact two-sided Laplace transform at a nonzero frequency. -/
lemma triangle_laplace {M : ℝ} (hM : 0 < M) {w : ℂ} (hw : w ≠ 0) :
    (∫ u in (-M)..M, (((1-|u|/M)/M : ℝ):ℂ) * cexp (w*(u:ℂ))) = Khat M w := by
  have hMc : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hi (l r : ℝ) : IntervalIntegrable
      (fun u => (((1-|u|/M)/M : ℝ):ℂ) * cexp (w*(u:ℂ))) volume l r :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-M) 0) (hi 0 M)]
  have hm : (∫ u in (-M)..0, (((1-|u|/M)/M : ℝ):ℂ) * cexp (w*(u:ℂ))) =
      ∫ u in (-M)..0, (1/(M:ℂ)+(1/(M:ℂ)^2)*(u:ℂ))*cexp (w*(u:ℂ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [𝒹              (by linarith)] at hu
    dsimp only
    rw [abs_of_nonpos hu.2]
    push_cast
    field_simp; ring
  have hp : (∫ u in (0:ℝ)..M, (((1-|u|/M)/M : ℝ):ℂ) * cexp (w*(u:ℂ))) =
      ∫ u in (0:ℝ)..M, (1/(M:ℂ)+(-1/(M:ℂ)^2)*(u:ℂ))*cexp (w*(u:ℂ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [𝒹              hM.le] at hu
    dsimp only
    rw [abs_of_nonneg hu.1]
    push_cast
    field_simp; ring
  rw [hm,hp,affine_exp_integral _ _ _ hw,affine_exp_integral _ _ _ hw,
    Khat_eq (div_ne_zero (mul_ne_zero hMc hw) two_ne_zero),𝓲           ]
  let v := (M:ℂ)*w/2
  have hep : cexp (w*(M:ℂ)) = cexp v ^ 2 := by rw [pow_two,← 𝒻              ]; congr 1; dsimp [v]; ring
  have hem : cexp (w*(-(M:ℂ))) = (cexp v)⁻¹ ^ 2 := by
    rw [← 𝔾              , pow_two, ← 𝒻              ]; congr 1; dsimp [v]; ring
  simp only [𝕞                  ,𝔧                 ,mul_zero,𝓽               ,mul_one,add_zero]
  rw [hep,hem,show (M:ℂ)*w/2 = v from rfl,𝔾              ]
  field_simp [𝔢                  , show v ≠ 0 from div_ne_zero (mul_ne_zero hMc hw) two_ne_zero]
  dsimp [v]
  ring

end OMA.ChebyshevZeroCount
end

namespace OMA.ChebyshevZeroCount
open ChebCopyR1

noncomputable def normalizedPsi (y : ℝ) : ℝ :=
  𝒜        (-(y/2)) * (twistedPsi (𝒜        y)).re

noncomputable def normalizedTheta (y : ℝ) : ℝ :=
  𝒜        (-(y/2)) * (twistedTheta (𝒜        y)).re

noncomputable def smoothedPsi (M y : ℝ) : ℝ :=
  ∫ u in (-M)..M, ((1-|u|/M)/M)*normalizedPsi (y-u)

lemma normalizedPsi_sub_theta_bound : ∃ C : ℝ, ∀ y, |normalizedPsi y - normalizedTheta y| ≤ C := by
  obtain ⟨C,hC⟩ := twistedPsi_sub_theta_bound
  refine ⟨C, fun y => ?_⟩
  have hs : 𝓉         (𝒜        y) = 𝒜        (y/2) := by
    conv_lhs => rw [show y = y/2 + y/2 by ring]
    rw [𝓅           , ← sq, 𝕙            (𝒬            _).le]
  have he := (𝒲                      (twistedPsi (𝒜        y)-twistedTheta (𝒜        y))).trans
    (hC (𝒜        y))
  rw [𝓚             ,hs] at he
  rw [normalizedPsi,normalizedTheta,← mul_sub,abs_mul,abs_of_pos (𝒬            _),𝔚           ]
  calc
    _ ≤ (𝒜        (y/2))⁻¹ * (C*𝒜        (y/2)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

private lemma intervalIntegrable_floor_exp (F : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => F ⌊𝒜        x⌋₊) volume a b := by
  let K := ⌊𝒜        (max a b)⌋₊
  have hm := (measurable_of_countable F).comp (𝓼.measurable.comp              𝓭.measurable                  )
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable
    (∑ j ∈ 𝒪            (K+1), ‖F j‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx' : x ≤ max a b := hx.2
  exact 𝔞                    (fun j _ => norm_nonneg (F j))
    (𝓁.mpr                (𝖃                 (𝓼              (𝒯.mpr               hx'))))

private lemma normalizedPsi_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable normalizedPsi volume a b := by
  let F : ℕ → ℝ := fun n => (twistedPsi (n:ℝ)).re
  have he : normalizedPsi = fun x => 𝒜        (-(x/2)) * F ⌊𝒜        x⌋₊ := by
    funext x; simp [normalizedPsi,F,twistedPsi]
  rw [he]
  exact (intervalIntegrable_floor_exp F a b).continuousOn_mul (by fun_prop)

private lemma triangle_minorant {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (hg : ∀ a b, IntervalIntegrable g volume a b)
    (D : ℝ) (hbound : ∀ᶠ y : ℝ in atTop, f y - D ≤ g y) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ y : ℝ in atTop,
      (∫ u in (-M)..M, ((1-|u|/M)/M)*f (y-u)) - D ≤
      ∫ u in (-M)..M, ((1-|u|/M)/M)*g (y-u) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hbound
  filter_upwards [eventually_ge_atTop (Y+M)] with y hy
  let K := fun u : ℝ => (1-|u|/M)/M
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hi (F : ℝ → ℝ) (hF : ∀ a b, IntervalIntegrable F volume a b) :
      IntervalIntegrable (fun u => K u * F (y-u)) volume (-M) M := by
    have hj := (hF (y - (-M)) (y - M)).comp_sub_left y
    simp only [sub_sub_cancel] at hj
    exact hj.continuousOn_mul hK.continuousOn
  have hconst : IntervalIntegrable (fun u => K u * D) volume (-M) M :=
    (hK.mul continuous_const).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on (show -M ≤ M by linarith)
    ((hi _ hf).sub hconst) (hi _ hg) (fun u hu => by
      have hk : 0 ≤ K u := div_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr hu))) hM.le
      have hpt := mul_le_mul_of_nonneg_left (hY (y-u) (by linarith [hu.2])) hk
      simpa only [mul_sub] using hpt)
  rw [intervalIntegral.integral_sub (hi _ hf) hconst,intervalIntegral.integral_mul_const] at hh
  change (∫ u in (-M)..M, K u * f (y-u)) - (∫ u in (-M)..M, K u)*D ≤ _ at hh
  rw [show (∫ u in (-M)..M, K u) = 1 from triangle_kernel_integral M hM,one_mul] at hh
  exact hh

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open Complex

private noncomputable def contourMultiplier (M y : ℝ) (s : ℂ) :=
  -cexp ((y:ℂ)*(s-1/2)) * Khat M (s-1/2) / s

private lemma residue_real (M y γ : ℝ) (s : ℂ) (hs : s = 1/2 + (γ:ℂ)*I) :
    (((analyticOrderNatAt L4 s : ℂ) * contourMultiplier M y s)).re = trigTerm M γ y := by
  subst s
  let m := analyticOrderNatAt L4 (1/2 + (γ:ℂ)*I)
  let a := (𝓔         (M*γ/2))^2
  have hd : 𝓛              (1/2 + (γ:ℂ)*I) = 1/4 + γ^2 := by
    rw [𝓎                   ]; simp; ring
  unfold contourMultiplier
  rw [show (1/2 + (γ:ℂ)*I)-1/2 = (γ:ℂ)*I by ring,Khat_imaginary,
    show (y:ℂ)*((γ:ℂ)*I) = ((γ*y:ℝ):ℂ)*I by push_cast; ring,Ģ                ]
  change ((m:ℂ)*(-(ĭ           ((γ*y:ℝ):ℂ) + Č           ((γ*y:ℝ):ℂ)*I)*(a:ℂ) /
    (1/2 + (γ:ℂ)*I))).re = _
  rw [← Ė                 ,← đ                 ,𝓥             ,ĥ             ,hd]
  simp only [Ĝ                 ,ĝ                 ,zero_mul,sub_zero,𝓥             ,
    Ğ             ,𝖀             ,ě             ,𝖁             ,Ĳ             ,Ĵ           ,
    Ķ           ,𝓣                ,𝓴                ,mul_zero,mul_one,add_zero,zero_add,
    𝕗                   ,𝕿             ,Ħ                   ,Ď             ,zero_div]
  dsimp [trigTerm,cosCoeff,sinCoeff,zeroWeight,m,a,analyticOrderNatAt]
  ring

/-- The real part of the finite rectangular contour equals the corresponding sum of
triangle-weighted spectral terms. The boundary must avoid the zeros. -/
theorem finite_smoothed_contour (M y T : ℝ) (hT : 0 ≤ T)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2)
    (hboundary : ∀ γ : ℝ, |γ| = T → L4 (1/2 + (γ:ℂ)*I) ≠ 0) :
    ∃ Z : Finset ℝ,
      (∀ γ : ℝ, γ ∈ Z ↔ |γ| ≤ T ∧ L4 (1/2 + (γ:ℂ)*I) = 0) ∧
      (RectangleIntegral' (fun s => contourMultiplier M y s * logDeriv L4 s)
        (1/4 - (T:ℂ)*I) (2 + (T:ℂ)*I)).re = ∑ γ ∈ Z, trigTerm M γ y := by
  classical
  let l : ℂ := 1/4 - (T:ℂ)*I
  let r : ℂ := 2 + (T:ℂ)*I
  let p : ℝ ↪ ℂ := ⟨fun γ => 1/2 + (γ:ℂ)*I, fun a b h => by simpa using congrArg 𝓿          h⟩
  let Z := (finite_zeros_on_Icc (-T) T).toFinset
  have hZ (γ : ℝ) : γ ∈ Z ↔ |γ| ≤ T ∧ L4 (p γ) = 0 := by
    simp [Z,p,abs_le,and_assoc]
  have hrect (s : ℂ) : s ∈ Rectangle l r ↔ (1/4 ≤ s.re ∧ s.re ≤ 2) ∧ |s.im| ≤ T := by
    simp only [Rectangle,mem_reProdIm,abs_le]
    have hl : l.re = 1/4 ∧ l.im = -T := by simp [l]
    have hr : r.re = 2 ∧ r.im = T := by simp [r]
    rw [hl.1,hl.2,hr.1,hr.2,𝒹              (by norm_num : (1:ℝ)/4 ≤ 2),
      𝒹              (by linarith : -T ≤ T)]
    rfl
  have hline (s : ℂ) (hs : s ∈ Rectangle l r) (hn : L4 s = 0) : s.re = 1/2 := by
    have hb := (hrect s).mp hs
    have hlt : s.re < 1 := by
      by_contra! h
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) h hn
    exact hGRH s (by linarith [hb.1.1]) hlt hn
  have hp (s : ℂ) (h : s.re = 1/2) : p s.im = s := by
    apply 𝓰           <;> simp [p,h]
  have hB : ∀ s ∈ RectangleBorder l r, L4 s ≠ 0 := by
    intro s hs hn
    have he := hline s (rectangleBorder_subset_rectangle _ _ hs) hn
    have hsides : s.im = -T ∨ s.re = 1/4 ∨ s.im = T ∨ s.re = 2 := by
      rcases hs with ((⟨_, hb⟩ | ⟨hb, _⟩) | ⟨_, hb⟩) | ⟨hb, _⟩ <;> simp [l,r] at hb ⊢ <;> tauto
    have hi : |s.im| = T := by
      rcases hsides with h|h|h|h
      · simp [h,hT]
      · linarith
      · simp [h,hT]
      · linarith
    exact hboundary s.im hi (show L4 (p s.im) = 0 by rw [hp _ he]; exact hn)
  have hm : AnalyticOnNhd ℂ (contourMultiplier M y) (Rectangle l r) := by
    intro s hs
    have hsr := ((hrect s).mp hs).1.1
    have hsn : s ≠ 0 := by intro h; norm_num [h] at hsr
    have hd : Differentiable ℂ (fun s : ℂ => -cexp ((y:ℂ)*(s-1/2))*Khat M (s-1/2)) :=
      ((Ĩ.comp                          ((differentiable_id.sub_const _).const_mul _)).neg).mul
        ((Khat_differentiable M).comp (differentiable_id.sub_const _))
    exact (hd.analyticAt s).div analyticAt_id hsn
  have hgeom (γ : ℝ) : (p γ).re = 1/2 ∧ (p γ).im = γ := by simp [p]
  have hzsub : ((Z.map p : Finset ℂ) : Set ℂ) ⊆ Rectangle l r := by
    intro s hs
    obtain ⟨γ,hγ,rfl⟩ := 𝔂.mp              hs
    rw [hrect,(hgeom _).1,(hgeom _).2]
    exact ⟨by norm_num,(hZ _).mp hγ |>.1⟩
  have hziff (s : ℂ) (hs : s ∈ Rectangle l r) : L4 s = 0 ↔ s ∈ Z.map p := by
    constructor
    · intro hn
      have he := hp _ (hline _ hs hn)
      exact 𝔂.mpr              ⟨s.im,(hZ _).mpr ⟨((hrect _).mp hs).2,by rwa [he]⟩,he⟩
    · intro h
      obtain ⟨γ,hγ,rfl⟩ := 𝔂.mp              h
      exact ((hZ _).mp hγ).2
  have hc := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv
    (z := l) (w := r) (by norm_num [l,r]) (by simpa [l,r] using (show -T ≤ T by linarith))
    (fun s _ => L4_differentiable.analyticAt s) hm hB (Z.map p) hziff hzsub
  refine ⟨Z,hZ,?_⟩
  change (RectangleIntegral' (fun s => contourMultiplier M y s * logDeriv L4 s) l r).re = _
  rw [hc,𝕄             ,𝕾             ]
  exact 𝓍                rfl fun γ _ => residue_real M y γ (p γ) rfl

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open ChebCopyR1

lemma norm_Khat_le {M : ℝ} (hM : 0 < M) (w : ℂ) :
    ‖Khat M w‖ ≤ 𝒜        (M*|w.re|) := by
  by_cases hw : w = 0
  · simp [hw]
  rw [← triangle_laplace hM hw]
  let K := fun u : ℝ => (1-|u|/M)/M
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hij : -M ≤ M := by linarith
  have hb (u : ℝ) (hu : u ∈ Set.Icc (-M) M) :
      ‖(K u:ℂ)*cexp (w*(u:ℂ))‖ ≤ K u * 𝒜        (M*|w.re|) := by
    have hKp : 0 ≤ K u := div_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr hu))) hM.le
    rw [norm_mul,𝒩                ,𝒦                   hKp,𝒿               ]
    simp only [𝓥             ,𝓣                ,𝓴                ,mul_zero,sub_zero]
    apply mul_le_mul_of_nonneg_left _ hKp
    apply 𝒯.mpr              
    calc
      w.re*u ≤ |w.re*u| := le_abs_self _
      _ = |w.re| *|u| := abs_mul .. 
      _ ≤ |w.re| *M := mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg _)
      _ = _ := mul_comm .. 
  change ‖∫ u in (-M)..M, (K u:ℂ)*cexp (w*(u:ℂ))‖ ≤ _
  calc
    _ ≤ ∫ u in (-M)..M, ‖(K u:ℂ)*cexp (w*(u:ℂ))‖ := intervalIntegral.norm_integral_le_integral_norm hij
    _ ≤ ∫ u in (-M)..M, K u * 𝒜        (M*|w.re|) := by
      apply intervalIntegral.integral_mono_on hij _ _ hb
      · exact Continuous.intervalIntegrable (by dsimp [K]; fun_prop) _ _
      · exact (hK.mul continuous_const).intervalIntegrable _ _
    _ = _ := by rw [intervalIntegral.integral_mul_const,show (∫ u in (-M)..M,K u)=1 from
                         triangle_kernel_integral M hM,one_mul]

lemma norm_Khat_decay {M : ℝ} (hM : 0 < M) {w : ℂ} (ht : w.im ≠ 0) :
    ‖Khat M w‖ ≤ (2 * 𝒜        (M*|w.re|/2) / (M*|w.im|))^2 := by
  let v := (M:ℂ)*w/2
  have ht0 : 0 < M*|w.im| := mul_pos hM (abs_pos.mpr ht)
  have hre : v.re = M*w.re/2 := by simp [v]
  have him : v.im = M*w.im/2 := by simp [v]
  have hv0 : v ≠ 0 := by
    intro he
    have ht' := congrArg 𝓿          he
    rw [him,Ĉ              ] at ht'
    exact ht ((mul_eq_zero.mp ((div_eq_zero_iff.mp ht').resolve_right two_ne_zero)).resolve_left hM.ne')
  rw [Khat_eq hv0,norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖𝓲            v / v‖ ≤ _
  rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr hv0) ht0]
  have ha : |v.re| = M*|w.re|/2 := by rw [hre,abs_div,abs_mul,abs_of_pos hM]; norm_num
  have hsin : ‖𝓲            v‖ ≤ 𝒜        (M*|w.re|/2) := by
    rw [𝓲           ,norm_div]
    have hh := norm_sub_le (cexp v) (cexp (-v))
    rw [𝒿               ,𝒿               ,𝖀             ] at hh
    have hp := 𝒯.mpr               (le_abs_self v.re)
    have hn := 𝒯.mpr               (neg_le_abs v.re)
    rw [ha] at hp hn
    norm_num only [𝔩                 ]
    linarith
  have hb := 𝓵                      v
  rw [him,abs_div,abs_mul,abs_of_pos hM] at hb
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  nlinarith [mul_le_mul_of_nonneg_right hsin ht0.le,
    mul_le_mul_of_nonneg_left hb (𝒬            (M*|w.re|/2)).le]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform

private noncomputable def dampedTriangle (M u : ℝ) : ℂ :=
  ((max 0 ((1-|u|/M)/M) : ℝ):ℂ) * cexp (-(3/2 : ℂ)*(u:ℂ))

private lemma dampedTriangle_outside {M u : ℝ} (hM : 0 < M) (hu : u ∉ Set.Ioc (-M) M) :
    dampedTriangle M u = 0 := by
  have ha : M ≤ |u| := by
    by_contra! h
    exact hu ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have h : (1-|u|/M)/M ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((one_le_div hM).mpr ha)) hM.le
  simp [dampedTriangle,max_eq_left h]

private lemma continuous_dampedTriangle (M : ℝ) : Continuous (dampedTriangle M) := by
  unfold dampedTriangle; fun_prop

private lemma compactSupport_dampedTriangle {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (dampedTriangle M) := by
  apply HasCompactSupport.intro (K := Set.Icc (-M) M) isCompact_Icc
  intro u hu
  exact dampedTriangle_outside hM (fun h => hu (𝔘                       h))

private lemma fourier_dampedTriangle {M : ℝ} (hM : 0 < M) (ξ : ℝ) :
    𝓕 (dampedTriangle M) ξ = Khat M (3/2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) := by
  let s : ℂ := 3/2 + ((2*Real.pi*ξ:ℝ):ℂ)*I
  have hs : s ≠ 0 := by
    intro h
    have := congrArg 𝖖          h
    norm_num [s] at this
  rw [𝓐                                     ]
  rw [← 𝓯                                                            
    (s := Set.Ioc (-M) M) (fun u hu => by rw [dampedTriangle_outside hM hu,smul_zero])]
  rw [← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hh := triangle_laplace hM (neg_ne_zero.mpr hs)
  have hMc : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hsym : Khat M (-s) = Khat M s := by
    rw [Khat_eq (div_ne_zero (mul_ne_zero hMc (neg_ne_zero.mpr hs)) two_ne_zero),
        Khat_eq (div_ne_zero (mul_ne_zero hMc hs) two_ne_zero),mul_neg,neg_div,
        Ċ               ,neg_div_neg_eq]
  change _ = Khat M s
  rw [← hsym,← hh]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [𝒹              (by linarith)] at hu
  have hk : 0 ≤ (1-|u|/M)/M := div_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr hu))) hM.le
  simp only [dampedTriangle,smul_eq_mul,max_eq_right hk]
  rw [mul_left_comm, ← 𝒻              ]
  congr 2
  dsimp [s]; push_cast; ring

private noncomputable def dampedPsi (u : ℝ) : ℂ :=
  (Set.Ioi (0:ℝ)).indicator (fun x => twistedPsi (𝒜        x)*cexp (-2*(x:ℂ))) u

private lemma measurable_twistedPsi_exp : Measurable (fun x => twistedPsi (𝒜        x)) := by
  let F : ℕ → ℂ := fun n => twistedPsi (n:ℝ)
  have he : (fun x => twistedPsi (𝒜        x)) = F ∘ (fun x => ⌊𝒜        x⌋₊) := by
    funext x; simp [F,twistedPsi]
  rw [he]
  exact (measurable_of_countable _).comp (𝓼.measurable.comp              𝓭.measurable                  )

private lemma norm_twistedPsi_le {x : ℝ} (hx : 0 ≤ x) :
    ‖twistedPsi x‖ ≤ (𝒞        4 + 4)*x := by
  exact (norm_sum_le ..).trans ((𝓒                 fun n _ => norm_twist_le n).trans
    (Chebyshev.psi_le_const_mul_self hx))

private lemma integrable_dampedPsi : Integrable dampedPsi := by
  rw [show dampedPsi = (Set.Ioi (0:ℝ)).indicator (fun x => twistedPsi (𝒜        x)*cexp (-2*(x:ℂ))) by rfl,
    integrable_indicator_iff measurableSet_Ioi]
  have hmeas : Measurable (fun x : ℝ => twistedPsi (𝒜        x)*cexp (-2*(x:ℂ))) :=
    measurable_twistedPsi_exp.mul (by fun_prop)
  have hdom : IntegrableOn (fun x : ℝ => (𝒞        4 + 4)*𝒜        (-x)) (Set.Ioi 0) := by
    exact (integrableOn_exp_neg_Ioi 0).const_mul _
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul,𝒿               ]
  have hh := mul_le_mul_of_nonneg_right (norm_twistedPsi_le (𝒬            x).le)
    (𝒬            ((-2:ℂ)*(x:ℂ)).re).le
  refine hh.trans_eq ?_
  rw [mul_assoc, ← 𝓅           ]
  congr 2
  simp; ring

private lemma fourier_dampedPsi (ξ : ℝ) :
    let s : ℂ := 2 + ((2*Real.pi*ξ:ℝ):ℂ)*I
    𝓕 dampedPsi ξ = -deriv L4 s / L4 s / s := by
  intro s
  have hs : s.re = 2 := by simp [s]
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  rw [𝓐                                     ]
  rw [← 𝓯                                                            
    (s := Set.Ioi 0) (fun u hu => by simp [dampedPsi,hu])]
  rw [laplace_twistedPsi (by linarith : 1 < s.re), mul_div_cancel_left₀ _ hs0]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp only [dampedPsi,𝔥                    hu,smul_eq_mul]
  rw [mul_left_comm,← 𝒻              ]
  congr 2
  dsimp [s]; push_cast; ring

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform
open scoped Convolution
open ContinuousLinearMap

lemma norm_Khat_vertical {M : ℝ} (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℂ, |w.re| ≤ 2 → ‖Khat M w‖ ≤ B / (1+w.im^2) := by
  let D := 2*𝒜        M/M
  refine ⟨𝒜        (2*M) + D^2,by positivity,?_⟩
  intro w hw
  have hb := (norm_Khat_le hM w).trans (𝒯.mpr              
    (by nlinarith [mul_le_mul_of_nonneg_left hw hM.le] : M*|w.re| ≤ 2*M))
  have hbt : ‖Khat M w‖ * w.im^2 ≤ D^2 := by
    by_cases hi : w.im = 0
    · simp [hi,sq_nonneg]
    have h := norm_Khat_decay hM hi
    have hh : 2*𝒜        (M*|w.re|/2)/(M*|w.im|) ≤ D/|w.im| := by
      dsimp [D]; rw [div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := 𝒯.mpr               (by nlinarith [mul_le_mul_of_nonneg_left hw hM.le] : M*|w.re|/2 ≤ M)
      linarith
    have hh' := h.trans (pow_le_pow_left₀ (by positivity) hh 2)
    rw [div_pow,sq_abs,le_div_iff₀ (sq_pos_of_ne_zero hi)] at hh'
    exact hh'
  rw [le_div_iff₀ (by positivity)]
  linarith [show ‖Khat M w‖*(1+w.im^2) = ‖Khat M w‖ + ‖Khat M w‖ * w.im^2 by ring]

private lemma integrable_fourier_dampedTriangle {M : ℝ} (hM : 0 < M) :
    Integrable (𝓕 (dampedTriangle M)) := by
  obtain ⟨B,_,hB⟩ := norm_Khat_vertical hM
  have hf : Integrable (dampedTriangle M) := (continuous_dampedTriangle M).integrable_of_hasCompactSupport (compactSupport_dampedTriangle hM)
  have hc : Continuous (𝓕 (dampedTriangle M)) :=
    VectorFourier.fourierIntegral_continuous 𝓧                           continuous_inner hf
  have hd := (integrable_comp_mul_left_iff (fun x : ℝ => (1+x^2)⁻¹)
    (by positivity : (2*Real.pi) ≠ 0)).mpr integrable_inv_one_add_sq
  refine (hd.const_mul B).mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [fourier_dampedTriangle hM]
  have hh := hB (3/2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) (by norm_num)
  simpa [div_eq_mul_inv] using hh

private lemma inversion_damped {M : ℝ} (hM : 0 < M) (y : ℝ) :
    ((dampedTriangle M) ⋆[mul ℂ ℂ] dampedPsi) y =
      ∫ ξ : ℝ, cexp (((2*Real.pi*ξ*y:ℝ):ℂ)*I) *
        (Khat M (3/2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) *
         (-deriv L4 (2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) / L4 (2 + ((2*Real.pi*ξ:ℝ):ℂ)*I) /
          (2 + ((2*Real.pi*ξ:ℝ):ℂ)*I))) := by
  let F := (dampedTriangle M) ⋆[mul ℂ ℂ] dampedPsi
  have hk : Integrable (dampedTriangle M) := (continuous_dampedTriangle M).integrable_of_hasCompactSupport (compactSupport_dampedTriangle hM)
  have hp := integrable_dampedPsi
  have hi : Integrable F := hk.integrable_convolution (mul ℂ ℂ) hp
  have hc : Continuous F := (compactSupport_dampedTriangle hM).continuous_convolution_left
    (mul ℂ ℂ) (continuous_dampedTriangle M) hp.locallyIntegrable
  have hph : Continuous (𝓕 dampedPsi) :=
    VectorFourier.fourierIntegral_continuous 𝓧                           continuous_inner hp
  have he : 𝓕 F = fun ξ => 𝓕 (dampedTriangle M) ξ * 𝓕 dampedPsi ξ :=
    funext (Real.fourier_mul_convolution_eq hk hp)
  have hFI : Integrable (𝓕 F) := by
    rw [he]
    exact (integrable_fourier_dampedTriangle hM).mul_bdd hph.aestronglyMeasurable
      (Eventually.of_forall fun ξ => VectorFourier.norm_fourierIntegral_le_integral_norm
        Real.fourierChar volume (innerₗ ℝ) dampedPsi ξ)
  change F y = _
  rw [← hi.fourierInv_fourier_eq hFI hc.continuousAt,Real.fourierInv_eq_fourier_neg,
    𝓐                                     ]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [he]
  simp only [smul_eq_mul, fourier_dampedTriangle hM, fourier_dampedPsi]
  congr 3
  push_cast
  ring

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform
open scoped Convolution
open ContinuousLinearMap

private lemma scaled_convolution_eq_smoothedPsi {M y : ℝ} (hM : 0 < M) (hy : M < y) :
    (cexp (3*(y:ℂ)/2) * ((dampedTriangle M) ⋆[mul ℂ ℂ] dampedPsi) y).re =
      smoothedPsi M y := by
  let c := cexp (3*(y:ℂ)/2)
  let k := fun u => dampedTriangle M u * dampedPsi (y-u)
  have hi : Integrable k := (compactSupport_dampedTriangle hM).convolutionExists_left
    (mul ℂ ℂ) (continuous_dampedTriangle M) integrable_dampedPsi.locallyIntegrable y
  change (c * ∫ u, k u).re = _
  rw [← integral_const_mul]
  change RCLike.re (∫ u, c * k u) = _
  rw [← integral_re (hi.const_mul c)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-M) M)
    (fun u hu => by simp [k,dampedTriangle_outside hM hu])]
  rw [smoothedPsi,intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hpos : y-u ∈ Set.Ioi (0:ℝ) := by exact sub_pos.mpr (hu.2.trans_lt hy)
  have hk : 0 ≤ (1-|u|/M)/M := div_nonneg (sub_nonneg.mpr
    ((div_le_one hM).mpr (abs_le.mpr ⟨hu.1.le,hu.2⟩))) hM.le
  let K := (1-|u|/M)/M
  have he : c*k u =
      ((K*𝒜        (-((y-u)/2)):ℝ):ℂ) * twistedPsi (𝒜        (y-u)) := by
    dsimp [c,k,dampedTriangle,dampedPsi,K]
    rw [max_eq_right hk,𝔥                    hpos]
    push_cast
    have he' : cexp (3*(y:ℂ)/2) * cexp (-(3/2:ℂ)*(u:ℂ)) * cexp (-2*((y:ℂ)-(u:ℂ))) =
        cexp (-(((y:ℂ)-(u:ℂ))/2)) := by rw [← 𝒻              ,← 𝒻              ]; ring_nf
    rw [← he']; ring
  change (c*k u).re = _
  rw [he]
  rw [𝓥             ,𝓣                ,𝓴                ,zero_mul,sub_zero]
  change (K*_)*_ = K*(_*_)
  ring

/-- Inversion on the line of absolute convergence. -/
theorem smoothedPsi_right_vertical {M y : ℝ} (hM : 0 < M) (hy : M < y) :
    smoothedPsi M y =
      (VerticalIntegral' (fun s => contourMultiplier M y s * logDeriv L4 s) 2).re := by
  let c := cexp (3*(y:ℂ)/2)
  let H : ℝ → ℂ := fun t => contourMultiplier M y (2+(t:ℂ)*I) * logDeriv L4 (2+(t:ℂ)*I)
  rw [← scaled_convolution_eq_smoothedPsi hM hy, inversion_damped hM y]
  congr 1
  rw [← integral_const_mul]
  calc
    _ = ∫ ξ : ℝ, H ((2*Real.pi)*ξ) := by
      apply integral_congr_ae
      filter_upwards with ξ
      let t := ((2*Real.pi*ξ:ℝ):ℂ)
      have hv : 2+t*I-1/2 = 3/2+t*I := by ring
      have he : cexp (3*(y:ℂ)/2)*cexp (t*(y:ℂ)*I) = cexp ((y:ℂ)*(2+t*I-1/2)) := by
        rw [← 𝒻              ]; ring_nf
      change cexp (3*(y:ℂ)/2) * (cexp (((2*Real.pi*ξ*y:ℝ):ℂ)*I) * _) = _
      rw [ē                  (2*Real.pi*ξ) y]
      dsimp only [H,contourMultiplier,logDeriv_apply]
      change cexp (3*(y:ℂ)/2)*(cexp (t*(y:ℂ)*I)*(Khat M (3/2+t*I)*
        (-deriv L4 (2+t*I)/L4 (2+t*I)/(2+t*I)))) = _
      rw [← he,hv]
      ring
    _ = VerticalIntegral' (fun s => contourMultiplier M y s * logDeriv L4 s) 2 := by
      rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity),𝔅                ]
      dsimp [VerticalIntegral',VerticalIntegral,H]
      push_cast
      simp
      field_simp
      simp [𝕍           ,mul_comm I]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

private lemma zero_height_truncation_limit {M : ℝ} (hM : 0 < M) (y : ℝ)
    (Z : ℕ → Finset ℝ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hZ : ∀ n γ, γ ∈ Z n ↔ |γ| ≤ t n ∧ L4 (1/2 + (γ:ℂ)*I) = 0) :
    Tendsto (fun n => ∑ γ ∈ Z n, trigTerm M γ y) atTop (𝓝 (profile M y)) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp (uniform_profile hM)) ε hε)
  filter_upwards [ht.eventually_ge_atTop (∑ γ ∈ W, |γ|)] with n hn
  have h := hW (W ∪ Z n) Ń                        y
  have hsum : ∑ γ ∈ Z n, trigTerm M γ y = ∑ γ ∈ W ∪ Z n, trigTerm M γ y := by
    apply Ļ                 ł                        
    intro γ hγ hnot
    have hw : γ ∈ W := (𝔵.mp                hγ).resolve_right hnot
    have hg := (𝔞                    (fun γ _ => abs_nonneg γ) hw).trans hn
    have hne : L4 (1/2+(γ:ℂ)*I) ≠ 0 := fun e => hnot ((hZ n γ).mpr ⟨hg,e⟩)
    have he := (L4_differentiable.analyticAt _).analyticOrderAt_eq_zero.mpr hne
    unfold trigTerm cosCoeff sinCoeff zeroWeight
    rw [he]; simp
  simpa only [hsum,dist_comm] using h

private lemma contour_horizontal_decay {M y C : ℝ} (hM : 0 < M) (hy : 0 ≤ y) (hC : 0 < C) :
    ∃ D : ℝ, ∀ t : ℝ, 2 ≤ t →
      (∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 2 → |s.im| = t →
        ‖deriv L4 s / L4 s‖ ≤ C * 𝒞        (t+2)^2) →
      ∀ v : ℝ, |v| = t → ∀ b : ℝ, 1/4 ≤ b → b ≤ 2 →
      ‖HIntegral (fun s => contourMultiplier M y s * logDeriv L4 s) b 2 v‖ ≤ D/t := by
  obtain ⟨B,hB,hKB⟩ := norm_Khat_vertical hM
  let D := 𝒜        (2*y)*B*C*16
  refine ⟨2*D,?_⟩
  intro t ht hlog v hv b hb hb'
  have ht0 : 0 < t := by linarith
  have hpt (σ : ℝ) (hσ : σ ∈ Set.Icc (1/4:ℝ) 2) :
      ‖contourMultiplier M y ((σ:ℂ)+(v:ℂ)*I) * logDeriv L4 ((σ:ℂ)+(v:ℂ)*I)‖ ≤ D/t := by
    let s : ℂ := (σ:ℂ)+(v:ℂ)*I
    have hr : s.re = σ := by simp [s]
    have hi : s.im = v := by simp [s]
    have hd := 𝓵                      s
    rw [hi,hv] at hd
    have hh := hlog s (hr ▸ hσ.1) (hr ▸ hσ.2) (hi ▸ hv)
    have hσ' : (s-1/2).re = σ-1/2 := by simp [hr]
    have ht' : (s-1/2).im = v := by simp [hi]
    have hk := hKB (s-1/2) (by rw [hσ']; exact abs_le.mpr ⟨by linarith [hσ.1],by linarith [hσ.2]⟩)
    have hv2 : v^2 = t^2 := by rw [← hv,sq_abs]
    rw [ht',hv2] at hk
    have he : ‖cexp ((y:ℂ)*(s-1/2))‖ ≤ 𝒜        (2*y) := by
      rw [𝒿               ,𝓥             ,𝓣                ,𝓴                ,zero_mul,sub_zero,hσ']
      exact 𝒯.mpr               (by nlinarith [mul_le_mul_of_nonneg_left hσ.2 hy])
    have hlog' : 𝒞        (t+2)^2 ≤ 16*t^2 := by
      have hl : 0 ≤ 𝒞        (t+2) := 𝒴               (by linarith)
      have hle : 𝒞        (t+2) ≤ 4*t := by linarith [𝒸                          (by linarith : 0<t+2)]
      nlinarith [pow_le_pow_left₀ hl hle 2]
    have hmul := mul_le_mul hk (hh.trans (mul_le_mul_of_nonneg_left hlog' hC.le))
      (norm_nonneg _) (by positivity)
    have hm : B/(1+t^2)*(C*(16*t^2)) ≤ B*C*16 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hB hC]
    change ‖-cexp ((y:ℂ)*(s-1/2))*Khat M (s-1/2)/s * (deriv L4 s / L4 s)‖ ≤ _
    rw [norm_mul,norm_div,norm_mul,norm_neg,div_mul_eq_mul_div,mul_assoc,
      div_le_div_iff₀ (ht0.trans_le hd) ht0]
    have htotal := mul_le_mul he (hmul.trans hm) (by positivity) (by positivity)
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_right htotal ht0.le,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 𝒜        (2*y)*(B*C*16) by positivity)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := D/t) (a := b) (b := 2)
    (f := fun σ : ℝ => contourMultiplier M y ((σ:ℂ)+(v:ℂ)*I)*logDeriv L4 ((σ:ℂ)+(v:ℂ)*I))
    (fun x hx => hpt x (by rw [𝔤              hb'] at hx; exact ⟨hb.trans hx.1.le,hx.2⟩))
  have hD : 0 ≤ D/t := by dsimp [D]; positivity
  rw [abs_of_nonneg (sub_nonneg.mpr hb')] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (by linarith : 2-b ≤ 2) hD).trans_eq (by ring))

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private noncomputable def signedPrime (n : ℕ) : ℝ :=
  if n.Prime then (ZMod.χ₄ (n : ZMod 4) : ℝ) else 0

private lemma sum_signedPrime (N : ℕ) :
    ∑ k ∈ 𝓢          0 N, signedPrime k =
      (N.primeCountingMod 4 1 : ℝ) - N.primeCountingMod 4 3 := by
  have hχ (r : ZMod 4) : ZMod.χ₄ r = (if r=1 then 1 else 0) - (if r=3 then 1 else 0) := by
    fin_cases r <;> decide
  rw [Nat.primeCountingMod,Nat.primeCountingMod,𝕫                 ,𝕫                 ]
  push_cast
  rw [← 𝕒                     ,Nat.range_succ_eq_Icc_zero]
  apply 𝓍                rfl
  intro k _
  by_cases hp : 𝕘         k <;> simp [signedPrime,hp,hχ]

private lemma sum_signedPrime_log (x : ℝ) :
    ∑ k ∈ 𝓢          0 ⌊x⌋₊, signedPrime k * 𝒞        k = (twistedTheta x).re := by
  rw [twistedTheta,𝕾             ,ŀ                ]
  have h0 : signedPrime 0 * 𝒞        0 = 0 := by simp
  rw [← ś                             (f := fun k => signedPrime k * 𝒞        k) (Nat.zero_le _),𝕕            ,h0,zero_add]
  apply 𝓍                rfl
  intro k _
  by_cases hk : k.Prime
  · simp only [signedPrime,if_pos hk,χ4_apply_nat,𝓥             ,𝓣                ,
      𝓴                ,zero_mul,sub_zero]
  · simp [hk,signedPrime]

/-- Abel summation for the signed prime count, with the lower endpoint chosen so that
the logarithm in the weight stays away from zero. -/
theorem signedPrime_abel (x : ℝ) :
    ((⌊x⌋₊.primeCountingMod 4 1 : ℝ) - ⌊x⌋₊.primeCountingMod 4 3) =
      (twistedTheta x).re / 𝒞        x +
        ∫ t in Set.Ioc 2 x, (twistedTheta t).re / (t * (𝒞        t)^2) := by
  let f : ℝ → ℝ := fun t => (𝒞        t)⁻¹
  let c : ℕ → ℝ := fun n => signedPrime n * 𝒞        n
  have hd (t : ℝ) (ht : 2 ≤ t) : HasDerivAt f (-(1 / (t*(𝒞        t)^2))) t := by
    have ht0 : 0 < t := by linarith
    have hlog : 0 < 𝒞        t := 𝒾            (by linarith)
    have hh := (Real.hasDerivAt_log ht0.ne').inv hlog.ne'
    apply hh.congr_deriv
    field_simp
  have hi : IntegrableOn (deriv f) (Set.Icc 2 x) := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.congr (f := fun t : ℝ => -(1/(t*(𝒞        t)^2)))
    · refine continuousOn_const.div ?_ ?_ |>.neg
      · apply continuousOn_id.mul
        exact (Real.continuousOn_log.mono fun t ht => by exact ne_of_gt (by linarith [ht.1] : 0 < t)).pow 2
      · intro t ht
        exact mul_ne_zero (ne_of_gt (by linarith [ht.1]))
          (pow_ne_zero _ (𝒾            (by linarith [ht.1])).ne')
    · intro t ht; exact (hd _ ht.1).deriv
  have ha := sum_mul_eq_sub_integral_mul₁ (f := f) c (by simp [c]) (by simp [c]) x
    (fun t ht => (hd t ht.1).differentiableAt) hi
  have hs (u : ℝ) : ∑ k ∈ 𝓢          0 ⌊u⌋₊, c k = (twistedTheta u).re := sum_signedPrime_log u
  have hl : ∑ k ∈ 𝓢          0 ⌊x⌋₊, f k * c k = ∑ k ∈ 𝓢          0 ⌊x⌋₊, signedPrime k := by
    apply 𝓍                rfl
    intro k _
    by_cases hk : k.Prime
    · have hlog : 𝒞        (k:ℝ) ≠ 0 := (𝒾            (by exact_mod_cast hk.one_lt)).ne'
      dsimp [f,c]
      field_simp
    · simp [c,signedPrime,hk]
  simp_rw [hs] at ha
  rw [hl,sum_signedPrime] at ha
  have he : (∫ t in Set.Ioc 2 x, deriv f t * (twistedTheta t).re) =
      -(∫ t in Set.Ioc 2 x, (twistedTheta t).re / (t * (𝒞        t)^2)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ht.1.le).deriv]; ring
  rw [he,sub_neg_eq_add] at ha
  simpa [f,div_eq_inv_mul] using ha

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private lemma contour_vertical_integrable (M σ y C : ℝ)
    (hσ : 1/4 ≤ σ) (hσ' : σ ≤ 2)
    (hlog : ∀ t : ℝ, ‖logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)‖ ≤ C*𝒞        (|t|+2))
    (hC : 0 < C) (B : ℝ) (_hB : 0 < B)
    (hKB : ∀ w : ℂ, |w.re| ≤ 2 → ‖Khat M w‖ ≤ B / (1+w.im^2)) :
      Integrable (fun t : ℝ => contourMultiplier M y ((σ:ℂ)+(t:ℂ)*I)*logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)) ∧
      ‖∫ t : ℝ, contourMultiplier M y ((σ:ℂ)+(t:ℂ)*I)*logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)‖ ≤
        𝒜        (y*(σ-1/2))*(9*C)*B*Real.pi := by
  let D := 𝒜        (y*(σ-1/2))*(9*C)
  let F := fun t : ℝ => contourMultiplier M y ((σ:ℂ)+(t:ℂ)*I)*logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)
  have hm : Measurable F := by
    have hL := L4_differentiable.continuous.measurable
    have hL' := L4_differentiable.deriv.continuous.measurable
    have hK := (Khat_differentiable M).continuous.measurable
    dsimp [F,contourMultiplier,logDeriv_apply]
    fun_prop
  have hb (t : ℝ) : ‖F t‖ ≤ (D*B)*(1+t^2)⁻¹ := by
    let s : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hre : s.re = σ := by simp [s]
    have him : s.im = t := by simp [s]
    have hn := 𝒲                      s
    rw [hre,abs_of_nonneg (by linarith)] at hn
    have hni := 𝓵                      s
    rw [him] at hni
    have hfrac : ‖logDeriv L4 s‖ / ‖s‖ ≤ 9*C := by
      rw [div_le_iff₀ (by linarith)]
      apply (hlog t).trans
      have hl := 𝒸                          (by positivity : (0:ℝ) < |t|+2)
      have hh : 𝒞        (|t|+2) ≤ 9*‖s‖ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hh hC.le]
    have hK := hKB (s-1/2) (by
      simp only [𝓚             ,𝕗                   ,𝕿             ,hre]
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
    have hsi : (s-1/2).im = t := by simp [him]
    rw [hsi] at hK
    have he : ‖cexp ((y:ℂ)*(s-1/2))‖ = 𝒜        (y*(σ-1/2)) := by simp [hre,𝒿               ]
    change ‖-cexp ((y:ℂ)*(s-1/2))*Khat M (s-1/2)/s * logDeriv L4 s‖ ≤ _
    rw [norm_mul,norm_div,norm_mul,norm_neg,he]
    calc
      _ = 𝒜        (y*(σ-1/2))*(‖logDeriv L4 s‖/‖s‖)*‖Khat M (s-1/2)‖ := by ring
      _ ≤ 𝒜        (y*(σ-1/2))*(9*C)*(B/(1+t^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hK (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [D]; ring
  have hi := integrable_inv_one_add_sq.const_mul (D*B)
  have hI := hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hI,(norm_integral_le_integral_norm F).trans ?_⟩
  calc
    ∫ t, ‖F t‖ ≤ ∫ t : ℝ, (D*B)*(1+t^2)⁻¹ := integral_mono hI.norm hi hb
    _ = _ := by rw [integral_const_mul,integral_univ_inv_one_add_sq]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private lemma logDeriv_L4_right_bound
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖logDeriv L4 (2+(t:ℂ)*I)‖ ≤ C*𝒞        (|t|+2) := by
  obtain ⟨C,hC,h⟩ := logDeriv_L4_strip_bound hGRH
  refine ⟨2*C,by positivity,fun t => ?_⟩
  have hs : (2+(t:ℂ)*I).re = 2 := by simp
  have hi : (2+(t:ℂ)*I).im = t := by simp
  have hh := h (2+(t:ℂ)*I) 1 (by rw [hs]; norm_num) hs.le zero_lt_one (fun γ _ => by
    have hr := 𝒲                      ((2+(t:ℂ)*I)-(1/2+(γ:ℂ)*I))
    norm_num at hr
    linarith)
  rw [hi] at hh
  change ‖deriv L4 _ / L4 _‖ ≤ _
  linarith

private lemma vertical_integral_tendsto (F : ℂ → ℂ) (σ : ℝ) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) (hi : Integrable (fun v : ℝ => F ((σ:ℂ)+(v:ℂ)*I))) :
    Tendsto (fun n => VIntegral F σ (-t n) (t n)) atTop (𝓝 (VerticalIntegral F σ)) :=
  (intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp ht) ht).const_smul I

theorem smoothedPsi_sub_profile_bound {M : ℝ} (hM : 0 < M)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, M < y →
      |smoothedPsi M y - profile M y| ≤ C * 𝒜        (-y/4) := by
  classical
  obtain ⟨B,hB,hKB⟩ := norm_Khat_vertical hM
  obtain ⟨L,hL,hleft⟩ := logDeriv_L4_left_bound hGRH
  obtain ⟨R,hR,hright⟩ := logDeriv_L4_right_bound hGRH
  obtain ⟨A,hA,hgood⟩ := logDeriv_L4_horizontal_bound hGRH
  let c : ℂ := 1/(2*(Real.pi:ℂ)*I)
  have hc : 0 < ‖c‖ := by
    apply norm_pos_iff.mpr
    exact div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  refine ⟨‖c‖*(9*L)*B*Real.pi,by positivity,?_⟩
  intro y hy
  let F := fun s => contourMultiplier M y s * logDeriv L4 s
  obtain ⟨hil,hbl⟩ := contour_vertical_integrable M (1/4) y L le_rfl (by norm_num)
    (fun t => by simpa [logDeriv_apply] using hleft (1/4+(t:ℂ)*I) (by simp)) hL B hB hKB
  obtain ⟨hir,_⟩ := contour_vertical_integrable M 2 y R (by norm_num) le_rfl hright hR B hB hKB
  have hex (n : ℕ) := hgood ((n:ℝ)+2) (by linarith [𝒰               (α := ℝ) n])
  choose t hI hsep using hex
  have htlo (n : ℕ) : (n:ℝ)+2 ≤ t n := (hI n).1
  have ht2 (n : ℕ) : 2 ≤ t n := by linarith [htlo n,𝒰               (α := ℝ) n]
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => by
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans (htlo n)) tendsto_natCast_atTop_atTop
  have hf (n : ℕ) := finite_smoothed_contour M y (t n) (by linarith [ht2 n]) hGRH
    (fun γ hγ => (hsep n (1/2+(γ:ℂ)*I) (by norm_num) (by norm_num) (by simpa using hγ)).1)
  choose Z hZ hcont using hf
  obtain ⟨D,hD⟩ := contour_horizontal_decay hM (hM.trans hy).le hA
  have hor (sgn : ℕ → ℝ) (ha : ∀ n, |sgn n| = t n) :
      Tendsto (fun n => HIntegral F (1/4) 2 (sgn n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hD _ (ht2 n) (fun s hσ hσ' hi =>
      (hsep n s hσ hσ' hi).2) _ (ha n) (1/4) le_rfl (by norm_num)) ?_
    exact tendsto_const_nhds.div_atTop ht
  have hneg := hor (fun n => -t n) (fun n => by rw [abs_neg,abs_of_nonneg (by linarith [ht2 n])])
  have hpos := hor t (fun n => abs_of_nonneg (by linarith [ht2 n]))
  have hvr := vertical_integral_tendsto F 2 t ht hir
  have hvl := vertical_integral_tendsto F (1/4) t ht hil
  let J := fun n => RectangleIntegral' F (1/4-(t n:ℂ)*I) (2+(t n:ℂ)*I)
  have hlim : Tendsto J atTop (𝓝 (c*(VerticalIntegral F 2 - VerticalIntegral F (1/4)))) := by
    have hh := (((hneg.sub hpos).add hvr).sub hvl).const_mul c
    simpa [J,RectangleIntegral',RectangleIntegral,smul_eq_mul,c] using hh
  have hlim' := 𝓻.continuousAt.tendsto.comp                     hlim
  have hz := zero_height_truncation_limit hM y Z t ht hZ
  have he : (c*(VerticalIntegral F 2 - VerticalIntegral F (1/4))).re = profile M y :=
    tendsto_nhds_unique (hlim'.congr (fun n => hcont n)) hz
  rw [mul_sub,𝓚             ] at he
  have hr : smoothedPsi M y = (c * VerticalIntegral F 2).re := smoothedPsi_right_vertical hM hy
  rw [show smoothedPsi M y - profile M y = (c * VerticalIntegral F (1/4)).re by linarith]
  refine (𝒲                      _).trans ?_
  rw [norm_mul,VerticalIntegral,norm_smul,𝓳             ,one_mul]
  change ‖c‖ * ‖∫ t : ℝ, contourMultiplier _ _ _ * logDeriv L4 _‖ ≤ _
  have hbound := mul_le_mul_of_nonneg_left hbl (norm_nonneg c)
  rw [show y*(1/4-1/2) = -y/4 by ring] at hbound
  exact hbound.trans_eq (by ring)

theorem smoothedPsi_approx_profile {M : ℝ} (hM : 0 < M)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    Tendsto (fun y => smoothedPsi M y - profile M y) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := smoothedPsi_sub_profile_bound hM hGRH
  apply squeeze_zero_norm' (by filter_upwards [eventually_gt_atTop M] with y hy using hC y hy)
  have hh : Tendsto (fun y : ℝ => -y/4) atTop atBot := by
    exact ((tendsto_neg_atTop_atBot (G := ℝ)).atBot_div_const (by norm_num : (0:ℝ) < 4))
  simpa using (Real.tendsto_exp_atBot.comp hh).const_mul C

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

private lemma L4_grh_nz_right
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2)
    {z : ℂ} (h : 1/2 < z.re) : L4 z ≠ 0 := by
  by_cases h1 : z.re < 1
  · intro hz
    linarith [hG z (by linarith) h1 hz]
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) (le_of_not_gt h1)

private lemma int_lorentzian_le (a b γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in a..b, (δ^2+(t-γ)^2)⁻¹) ≤ Real.pi/δ := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => (δ^2+t^2)⁻¹),
    integral_inv_sq_add_sq hδ.ne',inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hδ.le
  linarith [Real.arctan_lt_pi_div_two ((b-γ)/δ),Real.neg_pi_div_two_lt_arctan ((a-γ)/δ)]

/-- The integral of the squared logarithmic derivative over a unit window costs
one inverse power of the distance to the line of zeros. -/
theorem logDeriv_L4_unit_second_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ a δ : ℝ, 0 < δ → δ ≤ 1/2 →
      (∫ t in (a-1/2)..(a+1/2),
        ‖logDeriv L4 (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)‖^2) ≤
        K * (𝒞        (|a|+2))^2 / δ := by
  classical
  obtain ⟨C,hC,hp⟩ := logDeriv_L4_local_approx
  refine ⟨(2+2*Real.pi)*C^2,by positivity,?_⟩
  intro a δ hd hd'
  obtain ⟨Z,hZ,hlen,herr⟩ := hp a
  let B := C*𝒞        (|a|+2)
  have hB : 0 ≤ B := mul_nonneg hC.le (𝒴               (by linarith [abs_nonneg a]))
  let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
  let c : ℂ := 2+(a:ℂ)*I
  have hs (t : ℝ) : (s t).re = 1/2+δ ∧ (s t).im = t := by simp [s]
  have hn (t : ℝ) : L4 (s t) ≠ 0 := L4_grh_nz_right hG (by rw [(hs t).1]; linarith)
  have hzre (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.re = 1/2 := by
    obtain ⟨hh,hzero⟩ := hZ _ hρ
    have hdist : ‖ρ-c‖ ≤ 11/6 := by simpa only [c,mul_comm I,mem_closedBall,dist_eq_norm] using hh
    have h := 𝒲                      (ρ-c)
    rw [𝓚             ,show c.re=2 by simp [c]] at h
    have hr : 0 < ρ.re := by linarith [(abs_le.mp (h.trans hdist)).1]
    have hu : ρ.re < 1 := by
      by_contra! h'
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) h' hzero
    exact hG _ hr hu hzero
  let P := fun (i : Fin Z.length) (t : ℝ) => 1/(s t - Z.get i)
  let Q := fun (i : Fin Z.length) (t : ℝ) => (δ^2+(t-(Z.get i).im)^2)⁻¹
  have hQ (i : Fin Z.length) (t : ℝ) : ‖P i t‖^2 = Q i t := by
    dsimp [P,Q]
    rw [norm_div,norm_one,one_div,inv_pow,← 𝓋                        ,𝓎                   ,
      𝓚             ,𝕽             ,(hs t).1,(hs t).2,hzre _ (List.getElem_mem ..)]
    congr 1; ring
  have hsum (t : ℝ) : (Z.map (fun ρ => 1/(s t-ρ))).sum = ∑ i, P i t := by
    rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    rfl
  have he (t : ℝ) (ht : t ∈ Set.Icc (a-1/2) (a+1/2)) :
      ‖logDeriv L4 (s t)‖^2 ≤ 2*B^2 + 2*(Z.length:ℝ)*(∑ i, Q i t) := by
    have hball : s t ∈ closedBall c (7/4) := by
      rw [mem_closedBall,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        ← 𝓋                        ,𝓎                   ,𝓚             ,𝕽             ,
        (hs t).1,(hs t).2,show c.re=2 by simp [c],show c.im=a by simp [c]]
      have h1 : (1/2+δ-2)^2 ≤ (3/2:ℝ)^2 := by
        apply sq_le_sq' <;> linarith
      have h2 : (t-a)^2 ≤ (1/2:ℝ)^2 := by
        apply sq_le_sq' <;> linarith [ht.1,ht.2]
      nlinarith
    have hh := herr _ (by simpa [c,mul_comm I] using hball) (hn t)
    rw [hsum] at hh
    have htri := norm_add_le (logDeriv L4 (s t)-∑ i, P i t) (∑ i, P i t)
    rw [sub_add_cancel] at htri
    change ‖logDeriv L4 (s t)-∑ i, P i t‖ ≤ B at hh
    let A := ∑ i, ‖P i t‖
    have hA : 0 ≤ A := 𝓑                 fun _ _ => norm_nonneg _
    have hnorm : ‖logDeriv L4 (s t)‖ ≤ B+A := by
      linarith [show ‖∑ i, P i t‖ ≤ A from norm_sum_le ..]
    have hsq := sq_sum_le_card_mul_sum_sq (s := 𝖕          ) (f := fun i => ‖P i t‖)
    simp only [Ŗ               ,Fintype.card_fin,hQ] at hsq
    change A^2 ≤ _ at hsq
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,sq_nonneg (B-A)]
  let l := a-1/2
  let r := a+1/2
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hQi (i : Fin Z.length) : Continuous (Q i) := by
    dsimp [Q]; fun_prop (disch := intro t; positivity)
  have hQsum : Continuous (fun t => ∑ i, Q i t) := continuous_finsetSum _ fun i _ => hQi i
  have hF : Continuous (fun t : ℝ => ‖logDeriv L4 (s t)‖^2) := by
    have hs' : Continuous s := by dsimp [s]; fun_prop
    unfold logDeriv; exact (((L4_differentiable.deriv.continuous.comp hs').div
      (L4_differentiable.continuous.comp hs') hn).norm.pow 2)
  have hineq := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => ‖logDeriv L4 (s t)‖^2)
    (g := fun t => 2*B^2+2*(Z.length:ℝ)*(∑ i, Q i t)) hlr (hF.intervalIntegrable l r)
    ((continuous_const.add (continuous_const.mul hQsum)).intervalIntegrable l r) he
  have hterm : IntervalIntegrable (fun u => 2*(Z.length:ℝ)*(∑ i, Q i u)) volume l r :=
    (continuous_const.mul hQsum).intervalIntegrable l r
  rw [intervalIntegral.integral_add intervalIntegrable_const hterm,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum] at hineq
  · have hS : (∑ i : Fin Z.length, ∫ t in l..r, Q i t) ≤ (Z.length:ℝ)*(Real.pi/δ) := by
      calc
        _ ≤ ∑ _i : Fin Z.length, Real.pi/δ := 𝓒                 fun i _ =>
          int_lorentzian_le l r (Z.get i).im hd
        _ = _ := by simp
    have hr' : r-l = 1 := by dsimp [r,l]; ring
    rw [hr',one_smul] at hineq
    have hlen' : (Z.length:ℝ) ≤ B := hlen
    have hmul := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*(Z.length:ℝ))
    have hzsq := pow_le_pow_left₀ (𝒰               (α := ℝ) Z.length) hlen' 2
    have hh : 2*B^2+2*(Z.length:ℝ)*((Z.length:ℝ)*(Real.pi/δ)) ≤ (2+2*Real.pi)*B^2/δ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hzsq 𝓓.le          ,
        mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) (sq_nonneg B)]
    change (∫ t in l..r, ‖logDeriv L4 (s t)‖^2) ≤ _
    calc
      _ ≤ 2*B^2+2*(Z.length:ℝ)*((Z.length:ℝ)*(Real.pi/δ)) := by linarith
      _ ≤ _ := hh.trans_eq (by dsimp [B]; ring)
  · exact fun i _ => (hQi i).intervalIntegrable l r

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private noncomputable def windowWeight (a : ℝ) := 𝒞        (|a|+3)^2 / (1/4+a^2)

private lemma summable_windowWeight : Summable fun n : ℤ => windowWeight n := by
  have h := (𝔱                                  3 (3/2)).mpr (by norm_num)
  have hn : Summable fun n : ℕ => windowWeight n := by
    refine (h.mul_left 1024).of_nonneg_of_le (fun n => by dsimp [windowWeight]; positivity) ?_
    intro n
    have hh := log_block_bound (C := 1/2) (by norm_num) n
    norm_num [windowWeight] at hh ⊢
    exact hh
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa using hn,by simpa [windowWeight] using hn⟩

/-- Uniform square-integral estimate on a vertical line at distance δ from the zeros. -/
theorem logDeriv_L4_vertical_second_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
      let H := fun t => ‖logDeriv L4 (s t)/(s t)‖^2
      Integrable H ∧ (∫ t, H t) ≤ C/δ := by
  obtain ⟨K,hK,hblock⟩ := logDeriv_L4_unit_second_moment hG
  let V := ∑' n : ℤ, windowWeight n
  have hV : 0 ≤ V := tsum_nonneg fun n => by dsimp [windowWeight]; positivity
  refine ⟨3*K*(V+1),by positivity,?_⟩
  intro δ hd hd' s H
  have hs (t : ℝ) : (s t).re = 1/2+δ ∧ (s t).im = t := by simp [s]
  have hn (t : ℝ) : L4 (s t) ≠ 0 := L4_grh_nz_right hG (by rw [(hs t).1]; linarith)
  have hsn (t : ℝ) : s t ≠ 0 := by
    intro e
    have h := (hs t).1; rw [e,ć              ] at h; linarith
  have hs' : Continuous s := by dsimp [s]; fun_prop
  have hD : Continuous fun t => logDeriv L4 (s t) :=
    (L4_differentiable.deriv.continuous.comp hs').div (L4_differentiable.continuous.comp hs') hn
  have hH : Continuous H := ((hD.div hs' hsn).norm.pow 2)
  let W := fun n : ℤ => Set.Ioc (-1/2+(n:ℝ)) (-1/2+(n:ℝ)+1)
  have hbound (n : ℤ) : (∫ t in W n, H t) ≤ (3*K/δ)*windowWeight n := by
    let a : ℝ := n
    let p := 1/4+a^2
    have hp : 0 < p := by dsimp [p]; positivity
    have he (t : ℝ) (ht : t ∈ Set.Icc (a-1/2) (a+1/2)) :
        H t ≤ (3/p)*‖logDeriv L4 (s t)‖^2 := by
      have hden : ‖s t‖^2 = (1/2+δ)^2+t^2 := by
        rw [← 𝓋                        ,𝓎                   ,(hs t).1,(hs t).2]; ring
      have hsub : (a-t)^2 ≤ (1/2:ℝ)^2 := sq_le_sq' (by linarith [ht.2]) (by linarith [ht.1])
      have hp' : p ≤ 3*‖s t‖^2 := by
        dsimp [p]; rw [hden]
        nlinarith [sq_nonneg (a-2*t),sq_nonneg δ,sq_nonneg t]
      dsimp only [H]
      rw [norm_div,div_pow,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hsn t)))]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hp' (sq_nonneg ‖logDeriv L4 (s t)‖)]
    have hi := intervalIntegral.integral_mono_on (μ := volume) (show a-1/2 ≤ a+1/2 by linarith)
      (hH.intervalIntegrable _ _) ((hD.norm.pow 2).intervalIntegrable _ _ |>.const_mul (3/p)) he
    rw [intervalIntegral.integral_const_mul] at hi
    have hh := hblock a δ hd hd'
    change (∫ t in (a-1/2)..(a+1/2), ‖logDeriv L4 (s t)‖^2) ≤ _ at hh
    have hlog : 𝒞        (|a|+2)^2 ≤ 𝒞        (|a|+3)^2 := pow_le_pow_left₀
      (𝒴               (by linarith [abs_nonneg a])) (𝒵               (by positivity) (by linarith)) 2
    have hl : (-1/2:ℝ) + n = a-1/2 := by dsimp [a]; ring
    have hr : (-1/2:ℝ)+n+1 = a+1/2 := by dsimp [a]; ring
    rw [intervalIntegral.integral_of_le (by linarith)] at hi
    change ∫ t in Set.Ioc (-1/2+(n:ℝ)) (-1/2+(n:ℝ)+1), H t ≤ _
    rw [hr,hl]
    calc
      _ ≤ (3/p)*(K*𝒞        (|a|+2)^2/δ) := hi.trans (mul_le_mul_of_nonneg_left hh (by positivity))
      _ ≤ (3/p)*(K*𝒞        (|a|+3)^2/δ) := by gcongr
      _ = _ := by dsimp [windowWeight,p,a]; ring
  have hnn (x : ℝ) : 0 ≤ H x := sq_nonneg _
  have hS : Summable fun n : ℤ => ∫ t in W n, H t :=
    (summable_windowWeight.mul_left (3*K/δ)).of_nonneg_of_le (fun n => integral_nonneg hnn) hbound
  have hcover : ⋃ n : ℤ, W n = 𝔈        := iUnion_Ioc_add_intCast (-1/2:ℝ)
  have hi : Integrable H := by
    rw [← integrableOn_univ,← hcover]
    exact integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hH.integrableOn_Icc).mono_set 𝔘                      )
      (by simpa only [𝒦                   (hnn _)] using hS)
  refine ⟨hi,?_⟩
  have hsum := hi.hasSum_intervalIntegral (-1/2)
  simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one)] at hsum
  change HasSum (fun n => ∫ t in W n, H t) (∫ t, H t) at hsum
  rw [← hsum.tsum_eq]
  calc
    _ ≤ ∑' n : ℤ, (3*K/δ)*windowWeight n :=
      hS.tsum_le_tsum hbound (summable_windowWeight.mul_left _)
    _ = (3*K/δ)*V := tsum_mul_left
    _ ≤ _ := by rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd]; nlinarith

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory

private lemma contour_vertical_right_integrable {M δ : ℝ} (y : ℝ) (hM : 0 < M) (hd : 0 < δ)
    (hd' : δ ≤ 1/2) (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    let σ := 1/2+δ
    Integrable (fun t : ℝ => contourMultiplier M y ((σ:ℂ)+(t:ℂ)*I) *
      logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)) := by
  intro σ
  have hσ : 1/4 ≤ σ := by dsimp [σ]; linarith
  have hσ' : σ ≤ 2 := by dsimp [σ]; linarith
  obtain ⟨B,hB,hKB⟩ := norm_Khat_vertical hM
  obtain ⟨C,hC,hstrip⟩ := logDeriv_L4_strip_bound hG
  have hlog (t : ℝ) : ‖logDeriv L4 ((σ:ℂ)+(t:ℂ)*I)‖ ≤ C*(1+1/δ)*𝒞        (|t|+2) := by
    let s : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hr : s.re = σ := by simp [s]
    have hi : s.im = t := by simp [s]
    have h := hstrip s δ (hr ▸ hσ) (hr ▸ hσ') hd (fun γ _ => by
      have hh := 𝒲                      (s-(1/2+(γ:ℂ)*I))
      have he : (s-(1/2+(γ:ℂ)*I)).re = δ := by simp [hr,σ]
      rwa [he,abs_of_pos hd] at hh)
    rw [hi] at h
    exact h.trans_eq (by ring)
  exact (contour_vertical_integrable M σ y (C*(1+1/δ)) hσ hσ' hlog
    (by positivity) B hB hKB).1

/-- Moving the inversion line up to, but short of, the critical line crosses no zeros. -/
theorem smoothedPsi_vertical {M y δ : ℝ} (hM : 0 < M) (hy : M < y)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    smoothedPsi M y =
      (VerticalIntegral' (fun s => contourMultiplier M y s * logDeriv L4 s) (1/2+δ)).re := by
  classical
  let σ := 1/2+δ
  have hσ : 1/4 ≤ σ := by dsimp [σ]; linarith
  have hσ' : σ ≤ 2 := by dsimp [σ]; linarith
  let F := fun s => contourMultiplier M y s * logDeriv L4 s
  obtain ⟨B,hB,hKB⟩ := norm_Khat_vertical hM
  have hil := contour_vertical_right_integrable y hM hd hd' hG
  obtain ⟨R,hR,hr⟩ := logDeriv_L4_right_bound hG
  have hir := (contour_vertical_integrable M 2 y R (by norm_num) le_rfl hr hR B hB hKB).1
  obtain ⟨A,hA,hgood⟩ := logDeriv_L4_horizontal_bound hG
  have hex (n : ℕ) := hgood ((n:ℝ)+2) (by linarith [𝒰               (α := ℝ) n])
  choose t hI hsep using hex
  have htlo (n : ℕ) : (n:ℝ)+2 ≤ t n := (hI n).1
  have ht2 (n : ℕ) : 2 ≤ t n := by linarith [htlo n,𝒰               (α := ℝ) n]
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => by
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans (htlo n)) tendsto_natCast_atTop_atTop
  obtain ⟨D,hD⟩ := contour_horizontal_decay hM (hM.trans hy).le hA
  have hor (v : ℕ → ℝ) (hv : ∀ n, |v n| = t n) :
      Tendsto (fun n => HIntegral F σ 2 (v n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hD _ (ht2 n) (fun s h₁ h₂ hi =>
      (hsep n s h₁ h₂ hi).2) _ (hv n) σ hσ hσ') ?_
    exact tendsto_const_nhds.div_atTop ht
  have hb := hor (fun n => -t n) (fun n => by rw [abs_neg,abs_of_nonneg (by linarith [ht2 n])])
  have ht' := hor t (fun n => abs_of_nonneg (by linarith [ht2 n]))
  have hvr := vertical_integral_tendsto F 2 t ht hir
  have hvl := vertical_integral_tendsto F σ t ht hil
  let l := fun n => (σ:ℂ)-(t n:ℂ)*I
  let r := fun n => (2:ℂ)+(t n:ℂ)*I
  have hrec (n : ℕ) : RectangleIntegral F (l n) (r n) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle (l n) (r n)) _ subset_rfl
    intro z hz
    have hre : σ ≤ z.re := by
      have h := hz.1
      change z.re ∈ 𝔉        (l n).re (r n).re at h
      have hh : z.re ∈ 𝔉        σ 2 := by simpa [l,r] using h
      rw [𝒹              hσ'] at hh
      exact hh.1
    have hn := L4_grh_nz_right hG (by dsimp [σ] at hre; linarith : 1/2 < z.re)
    have hn0 : z ≠ 0 := by intro h; simp [h] at hre; linarith
    have hk := (Khat_differentiable M).differentiableAt.comp z (differentiableAt_id.sub_const (1/2))
    have hm : DifferentiableAt ℂ (contourMultiplier M y) z := by
      unfold contourMultiplier
      exact (((ĩ.comp                            z ((differentiableAt_id.sub_const _).const_mul _)).neg).mul hk).div differentiableAt_id hn0
    exact (hm.mul (L4_differentiable.deriv.differentiableAt.div L4_differentiable.differentiableAt hn)).differentiableWithinAt
  have hlim := ((hb.sub ht').add hvr).sub hvl
  have hlim' : Tendsto (fun n => RectangleIntegral F (l n) (r n)) atTop
      (𝓝 (VerticalIntegral F 2 - VerticalIntegral F σ)) := by
    simpa [RectangleIntegral,l,r] using hlim
  have he : VerticalIntegral F 2 = VerticalIntegral F σ := sub_eq_zero.mp
    (tendsto_nhds_unique hlim' (by simpa only [hrec] using (tendsto_const_nhds (x := (0:ℂ)) :
      Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))))
  rw [smoothedPsi_right_vertical hM hy]
  change ((1/(2*(Real.pi:ℂ)*I)) • VerticalIntegral F 2).re =
    ((1/(2*(Real.pi:ℂ)*I)) • VerticalIntegral F σ).re
  rw [he]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform Complex Set
open scoped ContDiff

private lemma norm_sq_Lp_eq (F : Lp ℂ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (𝓙                           fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Ē                 ]

/-- **Plancherel for `L¹ ∩ L²`.** -/
private theorem integral_norm_sq_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f with hF
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous 𝓧                           continuous_inner hf1
  have hae : (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
    intro g hg hgs
    have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := ofRealCLM.contDiff.comp hg
    have hgcs : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left 𝕞                  
    set G : SchwartzMap ℝ ℂ := hgcs.toSchwartzMap hgc with hG
    have hGx : ∀ x, G x = (g x : ℂ) := fun x => rfl
    have h1 : ∫ x, g x • (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x =
        Lp.toTemperedDistribution (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) G := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (𝓙                           fun x => ?_)
      simp only [hGx, 𝔅                , smul_eq_mul]
    rw [h1, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply (μ := volume)]
    have h2 : ∫ x, (𝓕 G) x • F x = ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hF, hx]; rfl
    rw [h2]
    have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      𝓧                           continuous_inner (G.integrable (μ := volume)) hf1
    have h4 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x = ∫ x, G x • 𝓕 f x := by
      have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
        ext; simp
      simp only [smul_eq_mul, hflip] at h3 ⊢; exact h3
    rw [h4]
    refine integral_congr_ae (𝓙                           fun x => ?_)
    simp only [hGx, 𝔅                , smul_eq_mul]
  have hnorm : ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖F‖ := Lp.norm_fourier_eq F
  have e1 := norm_sq_Lp_eq (𝓕 F)
  have e2 := norm_sq_Lp_eq F
  have e3 : ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have e4 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hF, hx]
  refine ⟨(Lp.memLp _).ae_eq hae, ?_⟩
  rw [← e3, ← e1, hnorm, e2, e4]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory FourierTransform

private lemma norm_smoothedPsi_fourier {M y δ : ℝ} (hM : 0 < M) (hy : M < y)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    let σ := 1/2+δ
    let s := fun t : ℝ => (σ:ℂ)+(t:ℂ)*I
    let F := fun t => contourMultiplier M 0 (s t)*logDeriv L4 (s t)
    |smoothedPsi M y| ≤ 𝒜        (δ*y)*‖𝓕 F (-y/(2*Real.pi))‖ := by
  intro σ s F
  rw [smoothedPsi_vertical hM hy hd hd' hG]
  let c : ℂ := 1/(2*(Real.pi:ℂ)*I)
  have hc : ‖c‖ ≤ 1 := by
    dsimp [c]; simp only [norm_div,norm_one,norm_mul,𝓳             ,mul_one,𝒩                ,
      𝒦                   𝓓.le          ,𝔩                 ]
    rw [div_le_one (by positivity)]; linarith [𝔒               ]
  have he : (∫ t : ℝ, contourMultiplier M y (s t)*logDeriv L4 (s t)) =
      (𝒜        (δ*y):ℂ) * 𝓕 F (-y/(2*Real.pi)) := by
    rw [𝓐                                     ,← integral_const_mul]
    apply integral_congr_ae; filter_upwards with t
    have hex : cexp ((y:ℂ)*(s t-1/2)) =
        (𝒜        (δ*y):ℂ)*cexp (((-2*Real.pi*t*(-y/(2*Real.pi)):ℝ):ℂ)*I) := by
      rw [𝔨                 ,← 𝒻              ]; congr 1
      dsimp [s,σ]; push_cast
      field_simp; ring
    dsimp [F,contourMultiplier]
    rw [hex]
    simp only [zero_mul,𝓽               ]
    ring
  change |(c • (I • (∫ t : ℝ, contourMultiplier M y (s t)*logDeriv L4 (s t)))).re| ≤ _
  rw [he]
  refine (𝒲                      _).trans ?_
  rw [norm_smul,norm_smul,𝓳             ,one_mul,norm_mul,𝒩                ,𝒦                   (𝒬            _).le]
  exact mul_le_of_le_one_left (by positivity) hc

private lemma measurable_smoothedPsi {M : ℝ} (hM : 0 < M) : Measurable (smoothedPsi M) := by
  have hp : Measurable normalizedPsi := by
    unfold normalizedPsi
    exact (by fun_prop : Measurable fun y : ℝ => 𝒜        (-(y/2))).mul
      (𝓻.measurable.comp                     measurable_twistedPsi_exp)
  have hf : Measurable (fun z : ℝ × ℝ => ((1-|z.2|/M)/M)*normalizedPsi (z.1-z.2)) :=
    (by fun_prop : Measurable fun z : ℝ × ℝ => (1-|z.2|/M)/M).mul
      (hp.comp (measurable_fst.sub measurable_snd))
  have he (y : ℝ) : smoothedPsi M y = ∫ u in Set.Ioc (-M) M, ((1-|u|/M)/M)*normalizedPsi (y-u) :=
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [funext he]
  exact hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (-M) M)) |>.measurable

theorem smoothedPsi_second_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M Y : ℝ, 0 < M → M ≤ 1 → 2 ≤ Y →
      (∫ y in Set.Ioc 1 Y, (smoothedPsi M y)^2) ≤ C*Y := by
  obtain ⟨A,hA,hv⟩ := logDeriv_L4_vertical_second_moment hG
  let E := 𝒜        1
  have hE : 0 < E := 𝒬            _
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨p*E^4*A,by positivity,?_⟩
  intro M Y hM hM' hY
  let δ := 1/Y
  have hY0 : 0 < Y := by linarith
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hY
  let σ := 1/2+δ
  let s := fun t : ℝ => (σ:ℂ)+(t:ℂ)*I
  let F := fun t => contourMultiplier M 0 (s t)*logDeriv L4 (s t)
  let H := fun t => ‖logDeriv L4 (s t)/(s t)‖^2
  have h1 : Integrable F := contour_vertical_right_integrable 0 hM hd hd' hG
  obtain ⟨hH,hIH⟩ := hv δ hd hd'
  change Integrable H at hH
  change (∫ t, H t) ≤ A/δ at hIH
  have hf (t : ℝ) : ‖F t‖^2 ≤ E^2 * H t := by
    have hr : (s t-1/2).re = δ := by simp [s,σ]
    have hk := norm_Khat_le hM (s t-1/2)
    rw [hr,abs_of_pos hd] at hk
    have hk' : ‖Khat M (s t-1/2)‖ ≤ E := hk.trans (𝒯.mpr               (by
      nlinarith [mul_le_mul_of_nonneg_right hM' hd.le]))
    have he : F t = -(Khat M (s t-1/2))*(logDeriv L4 (s t)/(s t)) := by
      dsimp [F,contourMultiplier]; simp; ring
    rw [he,norm_mul,norm_neg,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hk' 2) (sq_nonneg _)
  have hf2i : Integrable (fun t => ‖F t‖^2) := (hH.const_mul (E^2)).mono'
    (h1.aestronglyMeasurable.norm.pow _)
    (Eventually.of_forall fun t => by simpa only [𝒦                   (sq_nonneg _)] using hf t)
  have hf2 := (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mpr hf2i
  obtain ⟨hF2,hPlan⟩ := integral_norm_sq_fourier h1 hf2
  have hF2i := (memLp_two_iff_integrable_sq_norm hF2.1).mp hF2
  let f := fun y : ℝ => ‖𝓕 F ((-p⁻¹)*y)‖^2
  have hfi : Integrable f := hF2i.comp_mul_left' (neg_ne_zero.mpr (inv_ne_zero hp.ne'))
  have hpt (y : ℝ) (hy : y ∈ Set.Ioc 1 Y) : smoothedPsi M y ^ 2 ≤ E^2 * f y := by
    have h := norm_smoothedPsi_fourier hM (hM'.trans_lt hy.1) hd hd' hG
    change |smoothedPsi M y| ≤ 𝒜        (δ*y)*‖𝓕 F (-y/p)‖ at h
    have hs : δ*y ≤ 1 := by dsimp [δ]; rw [one_div,mul_comm,← div_eq_mul_inv]; exact (div_le_one hY0).mpr hy.2
    have h' := h.trans (mul_le_mul_of_nonneg_right (𝒯.mpr               hs) (norm_nonneg _))
    have := pow_le_pow_left₀ (abs_nonneg _) h' 2
    simpa only [sq_abs,mul_pow, f, show (-p⁻¹)*y = -y/p by ring] using this
  have htot : (∫ t, ‖F t‖^2) ≤ E^2*(A/δ) := by
    calc
      _ ≤ ∫ t, E^2*H t := integral_mono hf2i (hH.const_mul _) hf
      _ = E^2*(∫ t,H t) := integral_const_mul .. 
      _ ≤ _ := mul_le_mul_of_nonneg_left hIH (sq_nonneg _)
  have hscaled : (∫ y,f y) = p*(∫ t, ‖F t‖^2) := by
    rw [show (∫ y,f y) = |(-p⁻¹)⁻¹| • (∫ t : ℝ, ‖𝓕 F t‖^2) from Measure.integral_comp_mul_left (fun t : ℝ => ‖𝓕 F t‖^2) (-p⁻¹),
      inv_neg,inv_inv,abs_neg,abs_of_pos hp,smul_eq_mul,hPlan]
  have hi := hfi.const_mul (E^2)
  have hS : IntegrableOn (fun y => (smoothedPsi M y)^2) (Set.Ioc 1 Y) := by
    apply hi.integrableOn.mono' ((measurable_smoothedPsi hM).pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using
      (𝒦                   (sq_nonneg _)).le.trans (hpt y hy)
  calc
    _ ≤ ∫ y in Set.Ioc 1 Y, E^2*f y := setIntegral_mono_on hS hi.integrableOn measurableSet_Ioc hpt
    _ ≤ ∫ y, E^2*f y := setIntegral_le_integral hi (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = E^2*(p*(∫ t, ‖F t‖^2)) := by rw [integral_const_mul,hscaled]
    _ ≤ E^2*(p*(E^2*(A/δ))) := by gcongr
    _ = _ := by dsimp [δ]; field_simp

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory ChebCopyR1

private lemma smoothedPsi_dist_bound {M : ℝ} (hM : 0 < M) (y c ε : ℝ)
    (h : ∀ u ∈ Set.Icc (-M) M, |normalizedPsi (y-u)-c| ≤ ε) :
    |smoothedPsi M y - c| ≤ ε := by
  let K := fun u : ℝ => (1-|u|/M)/M
  have hcont : Continuous K := by dsimp [K]; fun_prop
  have hi : IntervalIntegrable (fun u => K u * normalizedPsi (y-u)) volume (-M) M := by
    have h' := (normalizedPsi_intervalIntegrable (y-(-M)) (y-M)).comp_sub_left y
    simp only [sub_sub_cancel] at h'
    exact h'.continuousOn_mul hcont.continuousOn
  have hj : IntervalIntegrable (fun u => K u*c) volume (-M) M := (hcont.mul continuous_const).intervalIntegrable _ _
  have hk : (∫ u in (-M)..M, K u) = 1 := triangle_kernel_integral _ hM
  have he : smoothedPsi M y - c = ∫ u in (-M)..M, K u*normalizedPsi (y-u) - K u*c := by
    rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_mul_const,hk,one_mul]; rfl
  rw [he,← 𝓖               ]
  calc
    _ ≤ ∫ u in (-M)..M, ‖K u*normalizedPsi (y-u)-K u*c‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ u in (-M)..M, K u * ε := by
      apply intervalIntegral.integral_mono_on (by linarith) (hi.sub hj).norm ((hcont.mul continuous_const).intervalIntegrable _ _)
      intro u hu
      have hK : 0 ≤ K u := div_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr hu))) hM.le
      change ‖K u*normalizedPsi (y-u)-K u*c‖ ≤ K u*ε
      rw [← mul_sub,𝓖               ,abs_mul,abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left (h _ hu) hK
    _ = ε := by rw [intervalIntegral.integral_mul_const,hk,one_mul]

private lemma ae_continuousAt_normalizedPsi : ∀ᵐ y : ℝ, ContinuousAt normalizedPsi y := by
  have ha : ∀ᵐ y : ℝ, ∀ n : ℕ, y ≠ 𝒞        n :=
    ae_all_iff.mpr fun n => volume.ae_ne (𝒞        n)
  filter_upwards [ha] with y hy
  let n := ⌊𝒜        y⌋₊
  have hlt : (n:ℝ) < 𝒜        y := by
    apply lt_of_le_of_ne (𝕡            (𝒬            y).le)
    intro e
    exact hy n (by rw [e,𝓫           ])
  have hh := (𝓭.tendsto                   y) (Ioo_mem_nhds hlt (𝔦                    _))
  have he : (fun v => (twistedPsi (𝒜        v)).re) =ᶠ[𝓝 y] fun _ => (twistedPsi (n:ℝ)).re := by
    filter_upwards [hh] with v hv
    have hn : ⌊𝒜        v⌋₊ = n := Nat.floor_eq_on_Ico _ _ ⟨hv.1.le,hv.2⟩
    simp [twistedPsi,hn]
  exact (show ContinuousAt (fun v : ℝ => 𝒜        (-(v/2))) y by fun_prop).mul
    ((continuousAt_congr he).mpr continuousAt_const)

private lemma norm_normalizedPsi_le (x : ℝ) :
    |normalizedPsi x| ≤ (𝒞        4+4)*𝒜        (x/2) := by
  rw [normalizedPsi,abs_mul,abs_of_pos (𝒬            _)]
  have h := (𝒲                      _).trans (norm_twistedPsi_le (𝒬            x).le)
  apply (mul_le_mul_of_nonneg_left h (𝒬            _).le).trans_eq
  rw [mul_left_comm,← 𝓅           ]
  congr 2; ring

theorem normalizedPsi_second_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
      (∫ y in Set.Ioc 1 Y, (normalizedPsi y)^2) ≤ C*Y := by
  obtain ⟨C,hC,hbound⟩ := smoothedPsi_second_moment hG
  refine ⟨C,hC,?_⟩
  intro Y hY
  let M := fun n : ℕ => 1/((n:ℝ)+1)
  have hM (n : ℕ) : 0 < M n := by dsimp [M]; positivity
  have hM' (n : ℕ) : M n ≤ 1 := by
    dsimp [M]; apply (div_le_one (by positivity)).mpr; linarith [𝒰               (α := ℝ) n]
  have hlim : Tendsto M atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let D := (𝒞        4+4)*𝒜        ((Y+1)/2)
  have hpos : 0 ≤ 𝒞        4+4 := by positivity
  have hbd (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioc 1 Y) : |smoothedPsi (M n) y| ≤ D := by
    have h := smoothedPsi_dist_bound (hM n) y 0 D (fun u hu => by
      rw [sub_zero]
      apply (norm_normalizedPsi_le _).trans
      apply mul_le_mul_of_nonneg_left _ hpos
      exact 𝒯.mpr               (by linarith [hu.1,hy.2,hM' n]))
    rwa [sub_zero] at h
  have hpt (y : ℝ) (hc : ContinuousAt normalizedPsi y) :
      Tendsto (fun n => smoothedPsi (M n) y) atTop (𝓝 (normalizedPsi y)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨r,hr,hδ⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
    filter_upwards [hlim.eventually_lt_const hr] with n hn
    rw [𝓺           ]
    refine (smoothedPsi_dist_bound (hM n) _ _ _ fun u hu => ?_).trans_lt (half_lt_self hε)
    have he : dist (y-u) y < r := by rw [𝓺           ]; simpa using (abs_le.mpr hu).trans_lt hn
    exact (hδ he).le
  have ht := 𝖝                                                       (μ := volume.restrict (Set.Ioc 1 Y))
    (F := fun n y => (smoothedPsi (M n) y)^2) (f := fun y => (normalizedPsi y)^2)
    (bound := fun _ => D^2) (fun n => ((measurable_smoothedPsi (hM n)).pow_const 2).aestronglyMeasurable)
    (by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 1 Y)) := ⟨by simp⟩
      exact integrable_const _)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [𝒦                   (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbd n y hy) 2)
    (by filter_upwards [ae_restrict_of_ae (μ := volume) ae_continuousAt_normalizedPsi] with y hy using (hpt y hy).pow 2)
  exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds (fun n => hbound (M n) Y (hM n) (hM' n) hY)

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory ChebCopyR1

private lemma integral_exp_Ioc (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in Set.Ioc (𝒜        a) (𝒜        b), f x) =
      ∫ t in Set.Ioc a b, 𝒜        t * f (𝒜        t) := by
  have he := integral_comp_exp_Ioi ((Set.Iic (𝒜        b)).indicator f) a
  rw [setIntegral_indicator measurableSet_Iic,𝖂                ] at he
  rw [← he,← 𝖂                ,← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  by_cases h : t ≤ b
  · simp [𝔥                   ,h,smul_eq_mul]
  · simp [Set.indicator_of_notMem,h]

private lemma normalizedRace_abel (y : ℝ) (hy : 2 ≤ y) :
    normalizedRace y - normalizedTheta y =
      ∫ t in Set.Ioc (𝒞        2) y,
        (y/t^2 * 𝒜        (-(y-t)/2)) * normalizedTheta t := by
  have hlog2 : 𝒞        2 ≤ 1 := by linarith [𝒸                          (by norm_num : (0:ℝ)<2)]
  have hex : 2 ≤ 𝒜        y := (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith)
  have he := signedPrime_abel (𝒜        y)
  rw [𝓫           ] at he
  let g := fun t : ℝ => (twistedTheta t).re / (t * 𝒞        t ^ 2)
  have hch := integral_exp_Ioc g (𝒞        2) y
  rw [𝕛            (by norm_num)] at hch
  change (∫ t in Set.Ioc 2 (𝒜        y), g t) = _ at hch
  change _ = _ + (∫ t in Set.Ioc 2 (𝒜        y), g t) at he
  rw [hch] at he
  rw [normalizedRace,if_pos hex,he,mul_add,normalizedTheta,𝔚           ]
  have hy0 : y ≠ 0 := by linarith
  rw [show y/𝒜        (y/2)*((twistedTheta (𝒜        y)).re/y) =
      (𝒜        (y/2))⁻¹ * (twistedTheta (𝒜        y)).re by field_simp]
  rw [add_sub_cancel_left,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp [g,normalizedTheta]
  rw [𝓫           ,𝔚           ]
  have hE : 𝒜        (-(y-t)/2) * 𝒜        (y/2) = 𝒜        (t/2) := by
    rw [← 𝓅           ]; congr 1; ring
  have ht0 : t ≠ 0 := ne_of_gt ((𝒾            (by norm_num : (1:ℝ)<2)).trans ht.1)
  field_simp [Real.exp_ne_zero]
  rw [← hE]
  ring_nf

private lemma abel_kernel_bound {a u y : ℝ} (ha : 0 < a) (hau : a ≤ u) (huy : u ≤ y) :
    y/u^2 * 𝒜        (-(y-u)/2) ≤ (2+16/a^2)/y := by
  have hu : 0 < u := ha.trans_le hau
  have hy : 0 < y := hu.trans_le huy
  let v := (y-u)/2
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hev : 1 ≤ 𝒜        v := 𝖋               hv
  have hs := Real.pow_div_factorial_le_exp v hv 2
  norm_num only [Nat.factorial_two,𝖔             ] at hs
  have h1 : u^2 ≤ u^2*𝒜        v := le_mul_of_one_le_right (sq_nonneg _) hev
  have h2 : 16*(𝒜        v) ≤ (16/a^2)*(u^2*𝒜        v) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ha)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hau 2) (𝒬            v).le]
  have he : 𝒜        (-(y-u)/2) = (𝒜        v)⁻¹ := by rw [neg_div,𝔚           ]
  rw [he,← div_eq_mul_inv,div_div,div_le_div_iff₀ (mul_pos (sq_pos_of_pos hu) (𝒬            _)) hy]
  have hyv : y = u+2*v := by dsimp [v]; ring
  nth_rw 1 [hyv]
  nlinarith [sq_nonneg (u-2*v),show y*u+2*y*v = (u+2*v)^2 by rw [hyv]; ring]

private lemma measurable_normalizedPsi : Measurable normalizedPsi := by
  unfold normalizedPsi
  exact (by fun_prop : Measurable fun y : ℝ => 𝒜        (-(y/2))).mul
    (𝓻.measurable.comp                     measurable_twistedPsi_exp)

private lemma measurable_normalizedTheta : Measurable normalizedTheta := by
  let f := fun n : ℕ => (twistedTheta (n:ℝ)).re
  have he : normalizedTheta = fun y : ℝ => 𝒜        (-(y/2)) * f ⌊𝒜        y⌋₊ := by
    funext y; simp [f,normalizedTheta,twistedTheta]
  rw [he]
  exact (by fun_prop : Measurable fun y : ℝ => 𝒜        (-(y/2))).mul
    ((measurable_of_countable f).comp (𝓼.measurable.comp              𝓭.measurable                  ))

private lemma integrableOn_psi_sq (a b : ℝ) :
    IntegrableOn (fun x => normalizedPsi x ^ 2) (Set.Ioc a b) := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top (measurable_normalizedPsi.pow_const _).aestronglyMeasurable
    (((𝒞        4+4)*𝒜        (b/2))^2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have h := (norm_normalizedPsi_le y).trans (mul_le_mul_of_nonneg_left
    (𝒯.mpr               (by linarith [hy.2] : y/2 ≤ b/2)) (by positivity))
  simpa only [𝒦                   (sq_nonneg _),sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma theta_abs_first_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : ℝ, 2 ≤ y →
      IntegrableOn (fun t => |normalizedTheta t|) (Set.Ioc (𝒞        2) y) ∧
      (∫ t in Set.Ioc (𝒞        2) y, |normalizedTheta t|) ≤ B*y := by
  obtain ⟨C,hC,hΨ⟩ := normalizedPsi_second_moment hG
  obtain ⟨D,hD⟩ := normalizedPsi_sub_theta_bound
  let a := 𝒞        2
  have ha : 0 < a := 𝒾            (by norm_num)
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [𝒸                          (by norm_num : (0:ℝ)<2)]
  let d := 1+|D|
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let J := ∫ t in Set.Ioc a 1, normalizedPsi t ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  refine ⟨d+J+C,by positivity,?_⟩
  intro y hy
  have hpt (t : ℝ) : |normalizedTheta t| ≤ d+normalizedPsi t^2 := by
    have hh := abs_sub_comm (normalizedPsi t) (normalizedTheta t)
    have h := abs_add_le (normalizedTheta t-normalizedPsi t) (normalizedPsi t)
    rw [sub_add_cancel,← hh] at h
    have hs : |normalizedPsi t| ≤ 1+normalizedPsi t^2 := by
      nlinarith [sq_nonneg (|normalizedPsi t|-1),sq_abs (normalizedPsi t)]
    dsimp [d]; linarith [hD t,le_abs_self D]
  have hi : IntegrableOn (fun t => d+normalizedPsi t^2) (Set.Ioc a y) :=
    (integrableOn_const measure_Ioc_lt_top.ne).add (integrableOn_psi_sq a y)
  have hj := hi.mono' measurable_normalizedTheta.abs.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [𝓖               ,abs_abs]; exact hpt t)
  refine ⟨hj,?_⟩
  have hsplit : (∫ t in Set.Ioc a y, normalizedPsi t^2) = J +
      ∫ t in Set.Ioc 1 y, normalizedPsi t^2 := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc ha1 (by linarith : (1:ℝ) ≤ y)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_psi_sq a 1) (integrableOn_psi_sq 1 y)
  have hmono := setIntegral_mono_on hj hi measurableSet_Ioc (fun t _ => hpt t)
  have hic : IntegrableOn (fun _ : ℝ => d) (Set.Ioc a y) := integrableOn_const measure_Ioc_lt_top.ne
  rw [integral_add hic (integrableOn_psi_sq a y),
    hsplit,setIntegral_const,Real.volume_real_Ioc_of_le (ha1.trans (by linarith : (1:ℝ)≤y)),smul_eq_mul] at hmono
  change _ ≤ _ at hmono
  nlinarith [hΨ y hy,mul_nonneg ha.le hd,mul_nonneg (show 0 ≤ y-1 by linarith) hJ]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory ChebCopyR1

private lemma race_psi_bounded_difference
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y → |normalizedRace y-normalizedPsi y| ≤ C := by
  obtain ⟨B,hB,htheta⟩ := theta_abs_first_moment hG
  obtain ⟨D,hD⟩ := normalizedPsi_sub_theta_bound
  let a := 𝒞        2
  let K := 2+16/a^2
  have ha : 0 < a := 𝒾            (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K*B+|D|,by positivity,?_⟩
  intro y hy
  have hy0 : 0 < y := by linarith
  obtain ⟨hi,hI⟩ := htheta y hy
  have he : |normalizedRace y - normalizedTheta y| ≤ K*B := by
    rw [normalizedRace_abel y hy,← 𝓖               ]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t in Set.Ioc a y, (K/y)*|normalizedTheta t| := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [𝓖               ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ y/t^2*𝒜        (-(y-t)/2))]
        exact mul_le_mul_of_nonneg_right (abel_kernel_bound ha ht.1.le ht.2) (abs_nonneg _)
      _ = (K/y)*(∫ t in Set.Ioc a y, |normalizedTheta t|) := integral_const_mul ..
      _ ≤ (K/y)*(B*y) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by field_simp
  have hh := abs_add_le (normalizedRace y-normalizedTheta y) (normalizedTheta y-normalizedPsi y)
  rw [sub_add_sub_cancel,abs_sub_comm (normalizedTheta y)] at hh
  linarith [hD y,le_abs_self D]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount
open MeasureTheory ChebCopyR1

theorem race_profile_minorant
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, ∀ M : ℝ, 0 < M → ∀ᶠ y : ℝ in atTop, profile M y - C ≤ smoothedRace M y := by
  obtain ⟨C,_,hC⟩ := race_psi_bounded_difference hG
  refine ⟨C+1,fun M hM => ?_⟩
  have hpt : ∀ᶠ y : ℝ in atTop, normalizedPsi y - C ≤ normalizedRace y := by
    filter_upwards [eventually_ge_atTop 2] with y hy
    linarith [(abs_le.mp (hC y hy)).1]
  have hs := triangle_minorant normalizedPsi_intervalIntegrable
    (g := normalizedRace) raceE_intervalIntegrable _ hpt M hM
  filter_upwards [hs,Metric.tendsto_nhds.mp (smoothedPsi_approx_profile hM hG) 1 zero_lt_one] with y hy h
  change smoothedPsi M y - C ≤ smoothedRace M y at hy
  rw [𝓺           ,sub_zero] at h
  linarith [(abs_lt.mp h).1]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevZeroCount

open ChebCopyR1 in
theorem race_positive_excursions
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ Y : ℝ, ∃ y : ℝ, Y ≤ y ∧ δ ≤ smoothedRace M y := by
  obtain ⟨C, hC⟩ := race_profile_minorant hGRH
  have hRH : ∀ z : ℂ, 1/2 < z.re → L4 z ≠ 0 := by
    intro z hz
    by_cases h : z.re < 1
    · intro hzero
      linarith [hGRH z (by linarith) h hzero]
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) (le_of_not_gt h)
  classical
  obtain ⟨M, hM, y, hlow⟩ := spectral_deep_trough hRH ((∑' γ, zeroWeight γ) + C + 20)
  have hhigh := (abs_le.mp (profile_reflection_bound hM y)).1
  obtain ⟨Z, hZ⟩ := (Metric.tendstoUniformly_iff.mp (uniform_profile hM) 1 zero_lt_one).exists
  let e := (Fintype.equivFin (↑Z : Type)).symm
  let ω := fun i => (e i).val
  have hsum (v : ℝ) :
      (∑ i, (cosCoeff M (ω i) * 𝓈        (ω i * v) + sinCoeff M (ω i) * 𝓇        (ω i * v))) =
        ∑ γ ∈ Z, trigTerm M γ v := by
    change (∑ i, trigTerm M (e i).val v) = _
    rw [e.sum_comp (fun j : Z => trigTerm M j.val v)]
    exact Ł                 Z (fun γ => trigTerm M γ v)
  have hpeak : 12 ≤ -C + ∑ i, (cosCoeff M (ω i) * 𝓈        (ω i * (-y)) +
      sinCoeff M (ω i) * 𝓇        (ω i * (-y))) := by
    rw [hsum]
    have hh := hZ (-y)
    rw [𝓺           ] at hh
    linarith [(abs_lt.mp hh).2]
  have hminor : ∀ᶠ v : ℝ in atTop, (-C + ∑ i, (cosCoeff M (ω i) * 𝓈        (ω i * v) +
      sinCoeff M (ω i) * 𝓇        (ω i * v))) - 2 ≤ smoothedRace M v := by
    filter_upwards [hC M hM] with v hv
    rw [hsum]
    have hh := hZ v
    rw [𝓺           ] at hh
    linarith [(abs_lt.mp hh).1]
  obtain ⟨N, hN⟩ := trig_poly_syndetic_recurrence (-C) (fun i => cosCoeff M (ω i))
    (fun i => sinCoeff M (ω i)) ω (-y) 2 (by norm_num)
  refine ⟨M, hM, 8, by norm_num, fun Y => ?_⟩
  obtain ⟨A, hA⟩ := eventually_atTop.mp hminor
  obtain ⟨m, hm⟩ := exists_nat_ge (max A Y + y)
  obtain ⟨t, ht, _, hp⟩ := hN (m + N) (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel] at ht
  try dsimp only at hp
  have hy : max A Y ≤ -y + t := by linarith
  refine ⟨-y + t, (le_max_right _ _).trans hy, ?_⟩
  have h1 := hA (-y + t) ((le_max_left _ _).trans hy)
  linarith [(abs_le.mp hp).1, (abs_le.mp hp).2]

end OMA.ChebyshevZeroCount

theorem OMA.solution : OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1.H3 := by
  intro hG
  exact OMA.ChebyshevZeroCount.race_positive_excursions hG
