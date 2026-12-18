import OMAReductions.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1
open Complex renaming exp → 𝒞,log → 𝒪,norm_real → 𝒯,abs_im_le_norm → 𝒱,norm_exp → 𝒵,exp_add → 𝒶,slitPlane → 𝒸,abs_re_le_norm → 𝒹,mem_slitPlane_iff → 𝒾,arg → 𝓀,norm_ofNat → 𝓁,norm_le_abs_re_add_abs_im → 𝓈,Gamma → 𝓌,isOpen_slitPlane → 𝓗,exp_ne_zero → 𝓘,log_re → 𝓚,slitPlane_ne_zero → 𝓠,cos → 𝓥,log_im → 𝓨,I_sq → 𝓬,cpow_def_of_ne_zero → 𝓭,normSq_eq_norm_sq → 𝓲,Gamma_eq_integral → 𝓳,logTaylor_succ → 𝓵,exp_log → 𝓶,GammaIntegral → 𝓷,norm_I → 𝓹,normSq_apply → 𝓺,norm_log_one_add_half_le_self → 𝓻,ofReal_log → 𝔁,norm_log_sub_logTaylor_le → 𝔂,GammaIntegral_convergent → 𝔈,exp_sub → 𝔔,differentiableAt_log → 𝔖,norm_exp_sub_one_le → 𝔙,one_mem_slitPlane → 𝔛,exp_eq_one_iff → 𝔞,abs_arg_le_pi → 𝔢,Gamma_add_one → 𝔣,ofReal_tsum → 𝔩,im → 𝔪,normSq_pos → 𝔫,logTaylor → 𝔮,arg_le_pi → 𝔯,ext → 𝔹,re → 𝕀,taylorSeries_eq_of_entire' → 𝕏,summable_ofReal → 𝕐,starConvex_one_slitPlane → 𝕒,re_tsum → 𝕓,re_le_norm → 𝕔,ofReal_re → 𝕕,ofReal_inj → 𝕖,ofReal_exp → 𝕗,ofReal_cpow → 𝕘,norm_natCast → 𝕙,norm_mul_sin_arg → 𝕚,norm_mul_cos_arg → 𝕛,norm_le_of_forall_mem_frontier_norm_le → 𝕜,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝕝,norm_cpow_eq_rpow_re_of_pos → 𝕞,normSq → 𝕟,neg_pi_div_two_le_arg_iff → 𝕠,logTaylor_zero → 𝕡,integral_boundary_rect_eq_zero_of_differentiableOn → 𝕢,hasSum_ofReal → 𝕣,exp_zero → 𝕤,exp_re → 𝕥,exp_neg → 𝕦,differentiableAt_Gamma → 𝕧,cpow_one → 𝕨,cpow_add → 𝕩,cos_neg → 𝕪,continuous_ofReal → 𝕫,borelCaratheodory_zero → 𝕬,arg_nonneg_iff → 𝕭,arg_le_pi_div_two_iff → 𝕮,Gamma_ofReal → 𝕯
open Filter renaming eventuallyEq_of_mem → 𝓜,eventually_atTop → 𝓴,frequently_iff_seq_forall → 𝕺
open Finset renaming range → 𝓆,Ico → 𝓓,sum_le_sum → 𝔎,mem_range → 𝔑,sum_add_distrib → 𝔡,sum_const → 𝔲,sum_mul → 𝔳,mul_sum → 𝔴,sum_range_succ → 𝕰,sum_range_sub' → 𝕱,sum_range_one → 𝕲,sum_range_add_sum_Ico → 𝕳,sum_pair → 𝕴,sum_nonneg → 𝕵,sum_empty → 𝕶,range_zero → 𝕷,mem_Ico → 𝕸,card_range → 𝕹
open Function renaming uncurry → 𝔍,iterate_succ → 𝔜,iterate_one → 𝔟,comp_apply → 𝔥
open Int renaming fract → 𝓍,fract_nonneg → 𝔚,floor_add_fract → 𝔱,cast_zero → 𝕆
open MeasureTheory renaming integral_const_mul → 𝒲,setIntegral_univ → 𝓧,integral_integral_swap → 𝕊
open Nat renaming cast_nonneg → 𝒽,lt_floor_add_one → 𝓡,floor → 𝓪,cast_zero → 𝓫,cast_one → 𝓱,floor_le → 𝓸,cofinite_eq_atTop → 𝓼,cast_le → 𝔀,cast_add → 𝔒,succ_le_of_lt → 𝔓,factorial → 𝔤,add_le_add_right → 𝔰,le_add_left → 𝔸,ceil → 𝕍
open Real renaming exp → 𝒜,log → 𝒢,sqrt → 𝒥,exp_pos → 𝒦,exp_le_exp → 𝒩,exp_add → 𝒬,norm_of_nonneg → 𝒰,rpow_le_rpow_of_exponent_le → 𝒳,rpow_natCast → 𝒴,add_one_le_exp → 𝒷,norm_eq_abs → 𝒻,rpow_pos_of_pos → 𝒿,rpow_mul → 𝓂,rpow_nonneg → 𝓃,exp_le_one_iff → 𝓅,rpow_add → 𝓇,pi_pos → 𝓉,exp_log → 𝓊,exp_nat_mul → 𝓋,log_le_sub_one_of_pos → 𝓎,pi_lt_four → 𝓏,log_nonneg → 𝓐,pi_gt_three → 𝓑,summable_one_div_nat_pow → 𝓒,log_le_log → 𝓔,exp_mul → 𝓖,hasDerivAt_log → 𝓙,rpow_le_rpow → 𝓛,log_exp → 𝓢,tendsto_exp_neg_atTop_nhds_zero → 𝓣,rpow_one → 𝓦,log_pos → 𝓩,one_le_exp → 𝓮,hasDerivAt_exp → 𝓯,exp_lt_one_iff → 𝓰,sin → 𝓽,cos → 𝓾,sin_lt_sin_of_lt_of_le_pi_div_two → 𝓿,sqrt_pos → 𝔃,rpow_neg → 𝔄,log_sqrt → 𝔅,exp_zero → 𝔇,Gamma → 𝔉,sqrt_ne_zero' → 𝔊,cos_lt_cos_of_nonneg_of_le_pi → 𝔏,exp_neg → 𝔐,sqrt_nonneg → 𝔗,one_le_rpow → 𝔘,log_div → 𝔦,exp_sub → 𝔧,tendsto_log_atTop → 𝔨,sin_pi_div_four → 𝔬,cos_pi_div_four → 𝔭,log_lt_log → 𝔶,sqrt_mul → 𝔾,sq_sqrt → 𝕂,log_pow → 𝕃,log_mul → 𝕄,tendsto_exp_atTop → 𝕻,sqrt_le_left → 𝕼,sqrt_eq_rpow → 𝕽,sin_pi_sub → 𝕾,rpow_zero → 𝕿,rpow_two → 𝖀,norm_ofNat → 𝖁,norm_exp_I_mul_ofReal_sub_one_le → 𝖂,log_rpow → 𝖃,log_one → 𝖄,le_sqrt → 𝖅,exp_one_pow → 𝖆,exp_injective → 𝖇,eq_Gamma_of_log_convex → 𝖈,div_rpow → 𝖉,cos_pos_of_mem_Ioo → 𝖊,cos_pi_sub → 𝖋,continuous_exp → 𝖌,continuousAt_log → 𝖍,Gamma_nat_eq_factorial → 𝖎,Gamma_add_one → 𝖏


/-!
# Proof of Newman's Conjecture (`Λ ≥ 0`)

Self-contained complex-analytic proof following Alexander Dobner,
*A proof of Newman's conjecture for the extended Selberg class*,
Proc. Amer. Math. Soc. 149 (2021), 3343–3355 (`arXiv:2005.05142`),
specialized to the Riemann xi kernel `Φ(u)`.
-/

noncomputable section

namespace NewmanProof

open Complex MeasureTheory Set Filter Topology
open OMA.S_wp_find_the_value_of_the_de_bruijn_newman_constant
open OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1

/-! ## Section 1: Kernel `Φ`, Evenness, Super-Exponential Decay, and `ξ_t` Identities -/

/-- Individual summand of `Φ(u)` for `n : ℕ` (corresponding to index `n + 1 ≥ 1`). -/
def phiTerm (n : ℕ) (u : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * 𝒜        (9 * u) -
      3 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * u)) *
    𝒜        (-Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u))

lemma continuous_phiTerm (n : ℕ) : Continuous (phiTerm n) := by
  unfold phiTerm
  fun_prop

lemma Φ_eq_tsum (u : ℝ) : Φ u = ∑' n : ℕ, phiTerm n u := rfl

lemma sq_le_sixteen_exp_half {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 16 * 𝒜        (x / 2) := by
  have h1 : x / 4 ≤ 𝒜        (x / 4) := (le_add_of_nonneg_right zero_le_one).trans (𝒷                   _)
  have h2 : (x / 4) ^ 2 ≤ (𝒜        (x / 4)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (𝒜        (x / 4)) ^ 2 = 𝒜        (x / 2) := by
    rw [← 𝓋               ]; congr 1; ring
  nlinarith

lemma fourth_le_exp_half {x : ℝ} (hx : 0 ≤ x) : x ^ 4 ≤ 4096 * 𝒜        (x / 2) := by
  have h1 : x / 8 ≤ 𝒜        (x / 8) := (le_add_of_nonneg_right zero_le_one).trans (𝒷                   _)
  have h2 : (x / 8) ^ 4 ≤ (𝒜        (x / 8)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have h3 : (𝒜        (x / 8)) ^ 4 = 𝒜        (x / 2) := by
    rw [← 𝓋               ]; congr 1; ring
  nlinarith

/-- Theta-series helper `g_n(u) = e^u exp(-π (n+1)² e^{4u})`. -/
def thetaTerm (n : ℕ) (u : ℝ) : ℝ :=
  𝒜        u * 𝒜        (-Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u))

/-- First derivative of `thetaTerm n`. -/
def thetaTerm1 (n : ℕ) (u : ℝ) : ℝ :=
  (𝒜        u - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * u)) *
    𝒜        (-Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u))

/-- Second derivative of `thetaTerm n`. -/
def thetaTerm2 (n : ℕ) (u : ℝ) : ℝ :=
  (𝒜        u - 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * u) +
      16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * 𝒜        (9 * u)) *
    𝒜        (-Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u))

lemma thetaTerm2_sub_thetaTerm (n : ℕ) (u : ℝ) :
    thetaTerm2 n u - thetaTerm n u = 8 * phiTerm n u := by
  unfold thetaTerm2 thetaTerm phiTerm
  ring

lemma hasDerivAt_thetaTerm (n : ℕ) (u : ℝ) :
    HasDerivAt (thetaTerm n) (thetaTerm1 n u) u := by
  unfold thetaTerm thetaTerm1
  have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 u := by
    simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  have hexp4 : HasDerivAt (fun x : ℝ => 𝒜        (4 * x)) (𝒜        (4 * u) * 4) u :=
    h4.exp
  have hinner : HasDerivAt (fun x : ℝ => -Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * x))
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * (𝒜        (4 * u) * 4)) u :=
    hexp4.const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)
  have he5 : 𝒜        (5 * u) = 𝒜        u * 𝒜        (4 * u) := by
    rw [← 𝒬           ]; congr 1; ring
  exact ((𝓯                   u).mul hinner.exp).congr_deriv (by rw [he5]; ring)

lemma hasDerivAt_thetaTerm1 (n : ℕ) (u : ℝ) :
    HasDerivAt (thetaTerm1 n) (thetaTerm2 n u) u := by
  unfold thetaTerm1 thetaTerm2
  have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 u := by
    simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  have h5 : HasDerivAt (fun x : ℝ => 5 * x) 5 u := by
    simpa using (hasDerivAt_id u).const_mul (5 : ℝ)
  have hexp4 : HasDerivAt (fun x : ℝ => 𝒜        (4 * x)) (𝒜        (4 * u) * 4) u := h4.exp
  have hexp5 : HasDerivAt (fun x : ℝ => 𝒜        (5 * x)) (𝒜        (5 * u) * 5) u := h5.exp
  have hpoly : HasDerivAt
      (fun x : ℝ => 𝒜        x - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * x))
      (𝒜        u - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * (𝒜        (5 * u) * 5)) u :=
    (𝓯                   u).sub (hexp5.const_mul _)
  have hinner : HasDerivAt (fun x : ℝ => -Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * x))
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * (𝒜        (4 * u) * 4)) u :=
    hexp4.const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)
  have he5 : 𝒜        (5 * u) = 𝒜        u * 𝒜        (4 * u) := by
    rw [← 𝒬           ]; congr 1; ring
  have he9 : 𝒜        (9 * u) = 𝒜        u * 𝒜        (4 * u) * 𝒜        (4 * u) := by
    rw [← 𝒬           , ← 𝒬           ]; congr 1; ring
  exact (hpoly.mul hinner.exp).congr_deriv (by rw [he5, he9]; ring)

/-- Uniform geometric bound on `exp(-c * (n+1)²)` for `c > 0`. -/
lemma exp_neg_mul_sq_le_rpow {c : ℝ} (hc : 0 < c) (n : ℕ) :
    𝒜        (-c * ((n : ℝ) + 1) ^ 2) ≤ (𝒜        (-c)) ^ (n + 1) := by
  rw [← 𝓋               ]
  apply 𝒩.mpr              
  have hn : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [𝒽               (α := ℝ) n]
  push_cast
  nlinarith

lemma summable_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (𝒜        (-c)) ^ (n + 1)) := by
  simp_rw [_root_.pow_succ']
  exact (summable_geometric_of_lt_one (𝒦            _).le
    (𝓰.mpr                   (by linarith))).mul_left _

/-- Local uniform bounds on `thetaTerm1` and `thetaTerm2` for `u ∈ Metric.ball 0 B`. -/
lemma norm_thetaTerm1_le_on_ball (B : ℝ) {u : ℝ} (hu : u ∈ Metric.ball (0 : ℝ) B) (n : ℕ) :
    ‖thetaTerm1 n u‖ ≤
      (𝒜        B + 64 * 𝒜        (4 * B)) *
        (𝒜        (-(Real.pi / 2 * 𝒜        (-4 * B)))) ^ (n + 1) := by
  have hu' : -B < u ∧ u < B := abs_lt.mp (by simpa using hu)
  rw [𝒻               ]
  unfold thetaTerm1
  rw [abs_mul, abs_of_pos (𝒦            _)]
  set X := Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u)
  have hnegX_eq : -Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u) = -X := by dsimp [X]; ring
  rw [hnegX_eq]
  have hXpos : 0 ≤ X := by positivity
  have h1 : |𝒜        u - 4 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * u)| ≤
      𝒜        u + 4 * X * 𝒜        u := by
    have he5 : 𝒜        (5 * u) = 𝒜        (4 * u) * 𝒜        u := by
      rw [← 𝒬           ]; congr 1; ring
    rw [he5]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (𝒦            _), abs_of_nonneg (by positivity)]
    dsimp [X]; linarith
  have h4X : 4 * X ≤ 64 * 𝒜        (X / 2) := by
    have hx2 : X / 2 ≤ 𝒜        (X / 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (𝒷                   _)
    linarith
  have hprod : (𝒜        u + 4 * X * 𝒜        u) * 𝒜        (-X) ≤
      (𝒜        B + 64 * 𝒜        (4 * B)) * 𝒜        (-(X / 2)) := by
    have hexp_u : 𝒜        u ≤ 𝒜        B := 𝒩.mpr               hu'.2.le
    have hexp_4B : 𝒜        u ≤ 𝒜        (4 * B) :=
      𝒩.mpr               (by linarith [hu'.1, hu'.2])
    have hnegX : 𝒜        (-X) ≤ 𝒜        (-(X / 2)) := 𝒩.mpr               (by linarith)
    have hhalf : 𝒜        (X / 2) * 𝒜        (-X) = 𝒜        (-(X / 2)) := by
      rw [← 𝒬           ]; congr 1; ring
    have ht1 : 𝒜        u * 𝒜        (-X) ≤ 𝒜        B * 𝒜        (-(X / 2)) :=
      mul_le_mul hexp_u hnegX (𝒦            _).le (𝒦            _).le
    have ht2 : 4 * X * 𝒜        u * 𝒜        (-X) ≤
        64 * 𝒜        (4 * B) * 𝒜        (-(X / 2)) := by
      calc 4 * X * 𝒜        u * 𝒜        (-X)
          ≤ (64 * 𝒜        (X / 2)) * 𝒜        (4 * B) * 𝒜        (-X) := by gcongr
        _ = 64 * 𝒜        (4 * B) * (𝒜        (X / 2) * 𝒜        (-X)) := by ring
        _ = 64 * 𝒜        (4 * B) * 𝒜        (-(X / 2)) := by rw [hhalf]
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (𝒦            _).le).trans (hprod.trans ?_)
  gcongr
  have hXge : -(X / 2) ≤ -(Real.pi / 2 * 𝒜        (-4 * B)) * ((n : ℝ) + 1) ^ 2 := by
    have : 𝒜        (-4 * B) ≤ 𝒜        (4 * u) := 𝒩.mpr               (by linarith [hu'.1])
    have hpi : 0 ≤ Real.pi / 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    dsimp [X]
    nlinarith
  exact (𝒩.mpr               hXge).trans
    (exp_neg_mul_sq_le_rpow (c := Real.pi / 2 * 𝒜        (-4 * B)) (by positivity) n)

lemma norm_thetaTerm2_le_on_ball (B : ℝ) {u : ℝ} (hu : u ∈ Metric.ball (0 : ℝ) B) (n : ℕ) :
    ‖thetaTerm2 n u‖ ≤
      (289 * 𝒜        B) *
        (𝒜        (-(Real.pi / 2 * 𝒜        (-4 * B)))) ^ (n + 1) := by
  have hu' : -B < u ∧ u < B := abs_lt.mp (by simpa using hu)
  rw [𝒻               ]
  unfold thetaTerm2
  rw [abs_mul, abs_of_pos (𝒦            _)]
  set X := Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u)
  have hnegX_eq : -Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u) = -X := by dsimp [X]; ring
  rw [hnegX_eq]
  have hXpos : 0 ≤ X := by positivity
  have h1 : |𝒜        u - 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * u) +
      16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * 𝒜        (9 * u)| ≤
      𝒜        u * (1 + 24 * X + 16 * X ^ 2) := by
    have he5 : 𝒜        (5 * u) = 𝒜        (4 * u) * 𝒜        u := by
      rw [← 𝒬           ]; congr 1; ring
    have he9 : 𝒜        (9 * u) = 𝒜        (4 * u) ^ 2 * 𝒜        u := by
      rw [← 𝓋               , ← 𝒬           ]; congr 1; ring
    rw [he5, he9]
    have hrew : 𝒜        u - 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * (𝒜        (4 * u) * 𝒜        u) +
        16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * (𝒜        (4 * u) ^ 2 * 𝒜        u) =
        𝒜        u * (1 - 24 * X + 16 * X ^ 2) := by dsimp [X]; ring
    rw [hrew, abs_mul, abs_of_pos (𝒦            _)]
    gcongr
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_sub _ _).trans ?_) ?_
    · simp [abs_of_nonneg hXpos]
    · exact le_of_eq (abs_of_nonneg (by positivity))
  have hpoly : 1 + 24 * X + 16 * X ^ 2 ≤ 289 * 𝒜        (X / 2) := by
    have hq : 1 + X / 4 ≤ 𝒜        (X / 4) := by linarith [𝒷                   (X / 4)]
    have hq2 : (1 + X / 4) ^ 2 ≤ (𝒜        (X / 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq 2
    have hq3 : (𝒜        (X / 4)) ^ 2 = 𝒜        (X / 2) := by
      rw [← 𝓋               ]; congr 1; ring
    nlinarith
  have hexp_u : 𝒜        u ≤ 𝒜        B := 𝒩.mpr               hu'.2.le
  have hhalf : 𝒜        (X / 2) * 𝒜        (-X) = 𝒜        (-(X / 2)) := by
    rw [← 𝒬           ]; congr 1; ring
  calc |𝒜        u - 24 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * u) +
          16 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * 𝒜        (9 * u)| * 𝒜        (-X)
      ≤ 𝒜        u * (1 + 24 * X + 16 * X ^ 2) * 𝒜        (-X) :=
        mul_le_mul_of_nonneg_right h1 (𝒦            _).le
    _ ≤ 𝒜        B * (289 * 𝒜        (X / 2)) * 𝒜        (-X) := by gcongr
    _ = (289 * 𝒜        B) * 𝒜        (-(X / 2)) := by
        calc 𝒜        B * (289 * 𝒜        (X / 2)) * 𝒜        (-X)
            = (289 * 𝒜        B) * (𝒜        (X / 2) * 𝒜        (-X)) := by ring
          _ = (289 * 𝒜        B) * 𝒜        (-(X / 2)) := by rw [hhalf]
    _ ≤ (289 * 𝒜        B) * (𝒜        (-(Real.pi / 2 * 𝒜        (-4 * B)))) ^ (n + 1) := by
        gcongr
        have hXge : -(X / 2) ≤ -(Real.pi / 2 * 𝒜        (-4 * B)) * ((n : ℝ) + 1) ^ 2 := by
          have : 𝒜        (-4 * B) ≤ 𝒜        (4 * u) := 𝒩.mpr               (by linarith [hu'.1])
          have hpi : 0 ≤ Real.pi / 2 * ((n : ℝ) + 1) ^ 2 := by positivity
          dsimp [X]; nlinarith
        exact (𝒩.mpr               hXge).trans
          (exp_neg_mul_sq_le_rpow (c := Real.pi / 2 * 𝒜        (-4 * B)) (by positivity) n)

lemma summable_thetaTerm (u : ℝ) : Summable (fun n : ℕ => thetaTerm n u) := by
  unfold thetaTerm
  refine Summable.mul_left _ ?_
  refine .of_nonneg_of_le (fun _ => (𝒦            _).le)
    (fun n => by
      simpa [mul_assoc, mul_comm (𝒜        (4 * u))] using
        exp_neg_mul_sq_le_rpow (mul_pos 𝓉           (𝒦            (4 * u))) n)
    (summable_exp_neg_mul (mul_pos 𝓉           (𝒦            (4 * u))))

lemma summable_thetaTerm1 (u : ℝ) : Summable (fun n : ℕ => thetaTerm1 n u) := by
  set B := |u| + 1
  have hu : u ∈ Metric.ball (0 : ℝ) B := by simp [B]
  exact .of_norm_bounded
    ((summable_exp_neg_mul (c := Real.pi / 2 * 𝒜        (-4 * B)) (by positivity)).mul_left _)
    (norm_thetaTerm1_le_on_ball B hu)

lemma summable_thetaTerm2 (u : ℝ) : Summable (fun n : ℕ => thetaTerm2 n u) := by
  set B := |u| + 1
  have hu : u ∈ Metric.ball (0 : ℝ) B := by simp [B]
  exact .of_norm_bounded
    ((summable_exp_neg_mul (c := Real.pi / 2 * 𝒜        (-4 * B)) (by positivity)).mul_left _)
    (norm_thetaTerm2_le_on_ball B hu)

lemma summable_phiTerm (u : ℝ) : Summable (fun n : ℕ => phiTerm n u) := by
  have hsub := (summable_thetaTerm2 u).sub (summable_thetaTerm u)
  simp_rw [thetaTerm2_sub_thetaTerm] at hsub
  simpa using hsub.mul_left (1 / 8 : ℝ)

/-- Symmetrized theta function `ψ(u) = e^u ∑_{n ∈ ℤ} exp(-π n² e^{4u})`. -/
def psiTheta (u : ℝ) : ℝ :=
  𝒜        u * HurwitzZeta.evenKernel 0 (𝒜        (4 * u))

lemma evenKernel_zero_eq_cosKernel_zero {x : ℝ} (hx : 0 < x) :
    HurwitzZeta.evenKernel 0 x = HurwitzZeta.cosKernel 0 x := by
  have h1 := 𝕣.mpr                     (HurwitzZeta.hasSum_int_evenKernel 0 hx)
  have h2 := HurwitzZeta.hasSum_int_cosKernel 0 hx
  rw [← 𝕖                 ]
  refine h1.unique (h2.congr_fun fun n => ?_)
  simp

lemma psiTheta_neg (u : ℝ) : psiTheta (-u) = psiTheta u := by
  unfold psiTheta
  have hfe := HurwitzZeta.evenKernel_functional_equation 0 (𝒜        (-4 * u))
  have h1x : 1 / 𝒜        (-4 * u) = 𝒜        (4 * u) := by
    rw [one_div, ← 𝔐           ]; congr 1; ring
  have hrpow : (𝒜        (-4 * u)) ^ (1 / 2 : ℝ) = 𝒜        (-2 * u) := by
    rw [← 𝓖           ]; congr 1; ring
  have h12 : 1 / 𝒜        (-2 * u) = 𝒜        (2 * u) := by
    rw [one_div, ← 𝔐           ]; congr 1; ring
  rw [show 4 * -u = -4 * u by ring, hfe, h1x, hrpow, h12,
    ← evenKernel_zero_eq_cosKernel_zero (𝒦            (4 * u)), ← mul_assoc, ← 𝒬           ]
  congr 2; ring

lemma psiTheta_eq_tsum (u : ℝ) :
    psiTheta u = 𝒜        u + 2 * ∑' n : ℕ, thetaTerm n u := by
  unfold psiTheta thetaTerm
  have h := (HurwitzZeta.hasSum_int_evenKernel 0 (𝒦            (4 * u))).nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [𝕲                   , 𝕆            , add_zero, zero_pow two_ne_zero, mul_zero,
    zero_mul, 𝔇            , Int.cast_neg, neg_sq, 𝔒           , 𝓱           ,
    Int.cast_add, Int.cast_natCast, Int.cast_one, ← two_mul] at h
  have htsum : HurwitzZeta.evenKernel 0 (𝒜        (4 * u)) =
      1 + 2 * ∑' n : ℕ, 𝒜        (-Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u)) := by
    have h0 := h.tsum_eq
    rw [tsum_mul_left, QuotientAddGroup.mk_zero, 𝓫            , zero_pow two_ne_zero, mul_zero,
      zero_mul, 𝔇            , mul_one] at h0
    linarith
  rw [htsum, mul_add, mul_one, ← mul_assoc, mul_comm (𝒜        u) 2, mul_assoc, ← tsum_mul_left]

lemma hasDerivAt_psiTheta (u : ℝ) :
    HasDerivAt psiTheta (𝒜        u + 2 * ∑' n : ℕ, thetaTerm1 n u) u := by
  set B := |u| + 1
  have hu : u ∈ Metric.ball (0 : ℝ) B := by simp [B]
  have htsum : HasDerivAt (fun x => ∑' n : ℕ, thetaTerm n x) (∑' n : ℕ, thetaTerm1 n u) u :=
    hasDerivAt_tsum_of_isPreconnected
      ((summable_exp_neg_mul (c := Real.pi / 2 * 𝒜        (-4 * B)) (by positivity)).mul_left _)
      Metric.isOpen_ball (convex_ball (0 : ℝ) B).isPreconnected
      (fun n y _ => hasDerivAt_thetaTerm n y)
      (fun n _ hy => norm_thetaTerm1_le_on_ball B hy n)
      hu (summable_thetaTerm u) hu
  rw [funext psiTheta_eq_tsum]
  exact (𝓯                   u).add (htsum.const_mul 2)

lemma deriv_psiTheta_eq (u : ℝ) :
    deriv psiTheta u = 𝒜        u + 2 * ∑' n : ℕ, thetaTerm1 n u :=
  (hasDerivAt_psiTheta u).deriv

lemma hasDerivAt_deriv_psiTheta (u : ℝ) :
    HasDerivAt (deriv psiTheta) (𝒜        u + 2 * ∑' n : ℕ, thetaTerm2 n u) u := by
  set B := |u| + 1
  have hu : u ∈ Metric.ball (0 : ℝ) B := by simp [B]
  have htsum : HasDerivAt (fun x => ∑' n : ℕ, thetaTerm1 n x) (∑' n : ℕ, thetaTerm2 n u) u :=
    hasDerivAt_tsum_of_isPreconnected
      ((summable_exp_neg_mul (c := Real.pi / 2 * 𝒜        (-4 * B)) (by positivity)).mul_left _)
      Metric.isOpen_ball (convex_ball (0 : ℝ) B).isPreconnected
      (fun n y _ => hasDerivAt_thetaTerm1 n y)
      (fun n _ hy => norm_thetaTerm2_le_on_ball B hy n)
      hu (summable_thetaTerm1 u) hu
  rw [funext deriv_psiTheta_eq]
  exact (𝓯                   u).add (htsum.const_mul 2)

lemma deriv2_psiTheta_sub_psiTheta (u : ℝ) :
    deriv (deriv psiTheta) u - psiTheta u = 16 * Φ u := by
  rw [(hasDerivAt_deriv_psiTheta u).deriv, psiTheta_eq_tsum, Φ_eq_tsum]
  have hsub : (∑' n : ℕ, thetaTerm2 n u) - (∑' n : ℕ, thetaTerm n u) =
      8 * ∑' n : ℕ, phiTerm n u := by
    rw [← (summable_thetaTerm2 u).tsum_sub (summable_thetaTerm u)]
    simp_rw [thetaTerm2_sub_thetaTerm, tsum_mul_left]
  linarith

/-- `Φ` is an even function on `ℝ`: `Φ(-u) = Φ(u)`. -/
theorem Φ_neg (u : ℝ) : Φ (-u) = Φ u := by
  have hd1 : ∀ x : ℝ, deriv psiTheta (-x) = -deriv psiTheta x := by
    intro x
    have h1x := (hasDerivAt_psiTheta (-x)).comp x (hasDerivAt_id x).neg
    change HasDerivAt (fun y : ℝ => psiTheta (-y)) _ x at h1x
    rw [funext psiTheta_neg] at h1x
    linarith [h1x.unique (hasDerivAt_psiTheta x), deriv_psiTheta_eq (-x), deriv_psiTheta_eq x]
  have hd2 : deriv (deriv psiTheta) (-u) = deriv (deriv psiTheta) u := by
    have h2u := (hasDerivAt_deriv_psiTheta (-u)).comp u (hasDerivAt_id u).neg
    change HasDerivAt (fun y : ℝ => deriv psiTheta (-y)) _ u at h2u
    rw [funext hd1] at h2u
    have hneg : HasDerivAt (fun y : ℝ => -deriv psiTheta y)
        (-(𝒜        u + 2 * ∑' n : ℕ, thetaTerm2 n u)) u :=
      (hasDerivAt_deriv_psiTheta u).neg
    linarith [h2u.unique hneg, (hasDerivAt_deriv_psiTheta (-u)).deriv,
      (hasDerivAt_deriv_psiTheta u).deriv]
  have h1 := deriv2_psiTheta_sub_psiTheta (-u)
  have h2 := deriv2_psiTheta_sub_psiTheta u
  linarith [psiTheta_neg u]

/-- Pointwise super-exponential decay of `phiTerm n u` for `u ≥ 0`. -/
lemma abs_phiTerm_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    |phiTerm n u| ≤ 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * u)) *
      (𝒜        (-1)) ^ (n + 1) := by
  unfold phiTerm
  rw [abs_mul, abs_of_pos (𝒦            _)]
  set X := Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u)
  have hnegX_eq : -Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u) = -X := by dsimp [X]; ring
  rw [hnegX_eq]
  have hXpos : 0 ≤ X := by positivity
  have h1 : |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * 𝒜        (9 * u) -
      3 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * u)| ≤
      𝒜        u * (2 * X ^ 2 + 3 * X) := by
    have he5 : 𝒜        (5 * u) = 𝒜        (4 * u) * 𝒜        u := by
      rw [← 𝒬           ]; congr 1; ring
    have he9 : 𝒜        (9 * u) = 𝒜        (4 * u) ^ 2 * 𝒜        u := by
      rw [← 𝓋               , ← 𝒬           ]; congr 1; ring
    rw [he5, he9]
    have hrew : 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * (𝒜        (4 * u) ^ 2 * 𝒜        u) -
        3 * Real.pi * ((n : ℝ) + 1) ^ 2 * (𝒜        (4 * u) * 𝒜        u) =
        𝒜        u * (2 * X ^ 2 - 3 * X) := by dsimp [X]; ring
    rw [hrew, abs_mul, abs_of_pos (𝒦            _)]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hpoly : 2 * X ^ 2 + 3 * X ≤ 40 * 𝒜        (X / 2) := by
    have hq : 1 + X / 4 ≤ 𝒜        (X / 4) := by linarith [𝒷                   (X / 4)]
    have hq2 : (1 + X / 4) ^ 2 ≤ (𝒜        (X / 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq 2
    have hq3 : (𝒜        (X / 4)) ^ 2 = 𝒜        (X / 2) := by
      rw [← 𝓋               ]; congr 1; ring
    nlinarith
  have hhalf : 𝒜        (X / 2) * 𝒜        (-X) = 𝒜        (-(X / 2)) := by
    rw [← 𝒬           ]; congr 1; ring
  have hexp_bound : u - X / 2 ≤ -(1 / 4) * 𝒜        (4 * u) + (-1 : ℝ) * (n + 1 : ℕ) := by
    have hpi : (3 : ℝ) < Real.pi := 𝓑               
    have he4 : 1 + 4 * u ≤ 𝒜        (4 * u) := by linarith [𝒷                   (4 * u)]
    have he4_ge1 : (1 : ℝ) ≤ 𝒜        (4 * u) := 𝓮               (by positivity)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [𝒽               (α := ℝ) n]
    have hX2 : (3 / 2 : ℝ) * (((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u)) ≤ X / 2 := by
      dsimp [X]; nlinarith [mul_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2) (𝒦            (4 * u))]
    -- Split (3/2) * (n+1)^2 * e^{4u} ≥ (1/2) * e^{4u} + 1 * (n+1)^2 * 1
    have hsplit : (1 / 2 : ℝ) * 𝒜        (4 * u) + ((n : ℝ) + 1) ^ 2 ≤
        (3 / 2 : ℝ) * (((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u)) := by
      have hn_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [𝒽               (α := ℝ) n]
      nlinarith
    push_cast at hn1 ⊢
    nlinarith
  calc |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * 𝒜        (9 * u) -
          3 * Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (5 * u)| * 𝒜        (-X)
      ≤ 𝒜        u * (2 * X ^ 2 + 3 * X) * 𝒜        (-X) :=
        mul_le_mul_of_nonneg_right h1 (𝒦            _).le
    _ ≤ 𝒜        u * (40 * 𝒜        (X / 2)) * 𝒜        (-X) := by gcongr
    _ = 40 * 𝒜        (u - X / 2) := by
        calc 𝒜        u * (40 * 𝒜        (X / 2)) * 𝒜        (-X)
            = 40 * (𝒜        u * (𝒜        (X / 2) * 𝒜        (-X))) := by ring
          _ = 40 * (𝒜        u * 𝒜        (-(X / 2))) := by rw [hhalf]
          _ = 40 * 𝒜        (u - X / 2) := by rw [← 𝒬           , sub_eq_add_neg]
    _ ≤ 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * u) + (-1 : ℝ) * (n + 1 : ℕ)) := by
        gcongr
    _ = 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * u)) * (𝒜        (-1)) ^ (n + 1) := by
        rw [𝒬           , mul_assoc]
        congr 2
        rw [← 𝓋               ]; congr 1; ring

/-- Global super-exponential decay of `Φ` on all of `ℝ` (using evenness `Φ(-u) = Φ(u)`). -/
lemma abs_Φ_le (u : ℝ) :
    |Φ u| ≤ (40 / (1 - 𝒜        (-1))) * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|)) := by
  have heven : Φ u = Φ |u| := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg hu, Φ_neg]
  rw [heven, Φ_eq_tsum]
  have hgeom : HasSum (fun n : ℕ => (𝒜        (-1)) ^ (n + 1))
      (𝒜        (-1) / (1 - 𝒜        (-1))) := by
    simp_rw [_root_.pow_succ']
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (𝒦            _).le
      (𝓰.mpr                   (by norm_num))).mul_left (𝒜        (-1))
  have hsum_norm' : Summable (fun n : ℕ => ‖phiTerm n (|u|)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hgeom.summable.mul_left (40 * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|))))
    rw [𝒻               ]
    exact abs_phiTerm_le_of_nonneg (abs_nonneg u) n
  have hsum_norm : Summable (fun n : ℕ => |phiTerm n (|u|)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (abs_phiTerm_le_of_nonneg (abs_nonneg u))
      (hgeom.summable.mul_left (40 * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|))))
  calc |∑' n : ℕ, phiTerm n (|u|)|
      = ‖∑' n : ℕ, phiTerm n (|u|)‖ := (𝒻                _).symm
    _ ≤ ∑' n : ℕ, ‖phiTerm n (|u|)‖ := norm_tsum_le_tsum_norm hsum_norm'
    _ = ∑' n : ℕ, |phiTerm n (|u|)| := tsum_congr fun n => 𝒻                _
    _ ≤ ∑' n : ℕ, 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|)) * (𝒜        (-1)) ^ (n + 1) :=
        hsum_norm.tsum_mono (hgeom.summable.mul_left _) (abs_phiTerm_le_of_nonneg (abs_nonneg u))
    _ = 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|)) *
          (𝒜        (-1) / (1 - 𝒜        (-1))) := by
        rw [tsum_mul_left, hgeom.tsum_eq]
    _ ≤ (40 / (1 - 𝒜        (-1))) * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|)) := by
        have he1 : 𝒜        (-1 : ℝ) ≤ 1 := 𝓅.mpr                   (by norm_num)
        have h1e : 0 < 1 - 𝒜        (-1 : ℝ) := sub_pos.mpr (𝓰.mpr                   (by norm_num))
        calc 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|)) *
              (𝒜        (-1) / (1 - 𝒜        (-1)))
            ≤ 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|)) *
              (1 / (1 - 𝒜        (-1))) := by gcongr
          _ = (40 / (1 - 𝒜        (-1))) * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|)) := by ring

lemma continuous_Φ : Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro u
  set B := |u| + 1
  have hu : u ∈ Metric.ball (0 : ℝ) B := by simp [B]
  have hcontOn : ContinuousOn (fun x => ∑' n : ℕ, phiTerm n x) (Metric.ball (0 : ℝ) B) := by
    refine continuousOn_tsum (fun n => (continuous_phiTerm n).continuousOn)
      ((summable_exp_neg_mul (c := Real.pi / 2 * 𝒜        (-4 * B)) (by positivity)).mul_left
        ((289 * 𝒜        B + 𝒜        B) / 8)) ?_
    intro n x hx
    have hx' : -B < x ∧ x < B := abs_lt.mp (by simpa using hx)
    have heq : phiTerm n x = (thetaTerm2 n x - thetaTerm n x) / 8 := by
      linarith [thetaTerm2_sub_thetaTerm n x]
    rw [heq, norm_div, 𝖁              ]
    have h2 := norm_thetaTerm2_le_on_ball B hx n
    have h0 : ‖thetaTerm n x‖ ≤ 𝒜        B *
        (𝒜        (-(Real.pi / 2 * 𝒜        (-4 * B)))) ^ (n + 1) := by
      rw [𝒻               , thetaTerm, abs_mul, abs_of_pos (𝒦            _),
        abs_of_pos (𝒦            _)]
      refine mul_le_mul (𝒩.mpr               hx'.2.le) ?_ (𝒦            _).le (𝒦            _).le
      have hXge : -Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * x) ≤
          -(Real.pi / 2 * 𝒜        (-4 * B)) * ((n : ℝ) + 1) ^ 2 := by
        have : 𝒜        (-4 * B) ≤ 𝒜        (4 * x) := 𝒩.mpr               (by linarith [hx'.1])
        have hpi : 0 ≤ Real.pi / 2 * ((n : ℝ) + 1) ^ 2 := by positivity
        nlinarith [𝓉          , 𝒦            (4 * x)]
      exact (𝒩.mpr               hXge).trans
        (exp_neg_mul_sq_le_rpow (c := Real.pi / 2 * 𝒜        (-4 * B)) (by positivity) n)
    have hsub := (norm_sub_le (thetaTerm2 n x) (thetaTerm n x)).trans (add_le_add h2 h0)
    linarith
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds hu)

lemma integrable_Φ_mul_exp_abs (K : ℝ) :
    Integrable (fun u : ℝ => |Φ u| * 𝒜        (K * |u|)) := by
  set C₀ := 40 / (1 - 𝒜        (-1 : ℝ))
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]; positivity [sub_pos.mpr (𝓰.mpr                   (by norm_num : (-1 : ℝ) < 0))]
  set M := max K 0
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (C₀ * 𝒜        (M ^ 2 / 2)))
    (Continuous.aestronglyMeasurable (by have := continuous_Φ; fun_prop)) ?_
  filter_upwards with u
  rw [𝒻               , abs_of_nonneg (by positivity)]
  have he4 : u ^ 2 ≤ (1 / 4 : ℝ) * 𝒜        (4 * |u|) := by
    have hq : 1 + 2 * |u| ≤ 𝒜        (2 * |u|) := by linarith [𝒷                   (2 * |u|)]
    have hq2 : (1 + 2 * |u|) ^ 2 ≤ (𝒜        (2 * |u|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq 2
    have hq3 : (𝒜        (2 * |u|)) ^ 2 = 𝒜        (4 * |u|) := by
      rw [← 𝓋               ]; congr 1; ring
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith [abs_nonneg u]
  have hKM : K * |u| ≤ M * |u| := mul_le_mul_of_nonneg_right (le_max_left K 0) (abs_nonneg u)
  have hquad : -(u ^ 2) + M * |u| ≤ M ^ 2 / 2 - (1 / 2 : ℝ) * u ^ 2 := by
    have : (|u| - M) ^ 2 ≥ 0 := sq_nonneg _
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith
  calc |Φ u| * 𝒜        (K * |u|)
      ≤ (C₀ * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|))) * 𝒜        (M * |u|) := by
        gcongr; exact abs_Φ_le u
    _ = C₀ * 𝒜        (-(1 / 4) * 𝒜        (4 * |u|) + M * |u|) := by
        rw [mul_assoc, ← 𝒬           ]
    _ ≤ C₀ * 𝒜        (-(u ^ 2) + M * |u|) := by gcongr; linarith
    _ ≤ C₀ * 𝒜        (M ^ 2 / 2 - (1 / 2 : ℝ) * u ^ 2) := by gcongr
    _ = C₀ * 𝒜        (M ^ 2 / 2) * 𝒜        (-(1 / 2 : ℝ) * u ^ 2) := by
        rw [show M ^ 2 / 2 - (1 / 2 : ℝ) * u ^ 2 = M ^ 2 / 2 + (-(1 / 2 : ℝ) * u ^ 2) by ring,
          𝒬           ]
        ring

/-- Full-line deformed xi function `ξ_t(w) = ∫_{u : ℝ} e^{t u²} Φ(u) e^{(2w - 1) u} du`. -/
def xi_t (t : ℝ) (w : ℂ) : ℂ :=
  ∫ u : ℝ, ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           ((2 * w - 1) * (u : ℂ))

lemma integrable_xi_t_integrand {t : ℝ} (ht : t ≤ 0) (w : ℂ) :
    Integrable (fun u : ℝ =>
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           ((2 * w - 1) * (u : ℂ))) := by
  set K := |2 * w.re - 1|
  refine Integrable.mono' (integrable_Φ_mul_exp_abs K) ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by have := continuous_Φ; fun_prop))
  · filter_upwards with u
    rw [norm_mul, 𝒯                , 𝒻               , abs_mul, abs_of_pos (𝒦            _),
      𝒵               ]
    have hexp1 : 𝒜        (t * u ^ 2) ≤ 1 :=
      𝓅.mpr                   (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg u))
    have hre : ((2 * w - 1) * (u : ℂ)).re ≤ K * |u| := by
      have : ((2 * w - 1) * (u : ℂ)).re = (2 * w.re - 1) * u := by simp [sub_mul]
      rw [this]
      exact (le_abs_self _).trans (by rw [abs_mul])
    calc 𝒜        (t * u ^ 2) * |Φ u| * 𝒜        (((2 * w - 1) * (u : ℂ)).re)
        ≤ 1 * |Φ u| * 𝒜        (K * |u|) := by gcongr
      _ = |Φ u| * 𝒜        (K * |u|) := by ring

/-- Relation between `H t` and `xi_t t`: `2 * H t (-I * (2 * w - 1)) = xi_t t w`. -/
theorem two_mul_H_eq_xi_t {t : ℝ} (ht : t ≤ 0) (w : ℂ) :
    2 * H t (-I * (2 * w - 1)) = xi_t t w := by
  unfold H xi_t
  set z := -I * (2 * w - 1)
  have hiz : I * z = 2 * w - 1 := by
    dsimp [z]; linear_combination -(2 * w - 1) * 𝓬           
  have hf_pos : Integrable (fun u : ℝ =>
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           (I * z * (u : ℂ))) := by
    rw [hiz]; exact integrable_xi_t_integrand ht w
  have hf_neg : Integrable (fun u : ℝ =>
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           (-(I * z * (u : ℂ)))) := by
    have hnegw : -(2 * w - 1) = 2 * (1 - w) - 1 := by ring
    have := integrable_xi_t_integrand ht (1 - w)
    convert this using 2 with u
    rw [hiz, ← hnegw, neg_mul]
  have hcos_eq : ∀ u : ℝ,
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝓥           (z * (u : ℂ)) =
      (((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           (I * z * (u : ℂ)) +
       ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           (-(I * z * (u : ℂ)))) / 2 := by
    intro u
    rw [𝓥          ]
    have h1 : z * (u : ℂ) * I = I * z * (u : ℂ) := by ring
    have h2 : -(z * (u : ℂ)) * I = -(I * z * (u : ℂ)) := by ring
    rw [h1, h2]; ring
  have hf_cos : Integrable (fun u : ℝ =>
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝓥           (z * (u : ℂ))) := by
    simp_rw [hcos_eq]
    exact (hf_pos.add hf_neg).div_const 2
  -- Full-line integral of even cos-integrand is twice the half-line integral
  have hfull_cos : (∫ u : ℝ, ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝓥           (z * (u : ℂ))) =
      2 * ∫ u in Ioi (0 : ℝ),
        ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝓥           (z * (u : ℂ)) := by
    rw [← integral_add_compl measurableSet_Ioi hf_cos, compl_Ioi,
      ← integral_comp_neg_Ioi 0 (fun u : ℝ =>
        ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝓥           (z * (u : ℂ))), neg_zero]
    have heven : EqOn (fun x : ℝ =>
        ((𝒜        (t * (-x) ^ 2) * Φ (-x) : ℝ) : ℂ) * 𝓥           (z * ((-x : ℝ) : ℂ)))
        (fun x : ℝ => ((𝒜        (t * x ^ 2) * Φ x : ℝ) : ℂ) * 𝓥           (z * (x : ℂ)))
        (Ioi 0) := by
      intro x _
      dsimp only
      rw [neg_sq, Φ_neg, ofReal_neg, mul_neg, 𝕪              ]
    rw [setIntegral_congr_fun measurableSet_Ioi heven, two_mul, add_comm]
  simp_rw [← ofReal_mul]
  rw [← hfull_cos]
  simp_rw [hcos_eq]
  rw [integral_div, integral_add hf_pos hf_neg]
  have hneg_eq : (∫ u : ℝ,
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           (-(I * z * (u : ℂ)))) =
      ∫ u : ℝ, ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           (I * z * (u : ℂ)) := by
    rw [← integral_neg_eq_self (fun u : ℝ =>
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           (-(I * z * (u : ℂ))))]
    congr 1 with u
    rw [neg_sq, Φ_neg, ofReal_neg, mul_neg, neg_neg]
  rw [hneg_eq, hiz]
  ring

/-- `xi_t t` is an entire function of `w : ℂ` for every `t ≤ 0`. -/
theorem differentiable_xi_t {t : ℝ} (ht : t ≤ 0) : Differentiable ℂ (xi_t t) := by
  intro w₀
  set K := |2 * w₀.re - 1| + 3
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball w₀ 1)
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (F := fun w (u : ℝ) =>
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           ((2 * w - 1) * (u : ℂ)))
    (F' := fun w (u : ℝ) =>
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) *
        (𝒞           ((2 * w - 1) * (u : ℂ)) * (2 * (u : ℂ))))
    (bound := fun u : ℝ => 2 * (|Φ u| * 𝒜        (K * |u|)))
    (Eventually.of_forall fun w => Continuous.aestronglyMeasurable (by have := continuous_Φ; fun_prop))
    (integrable_xi_t_integrand ht w₀)
    (Continuous.aestronglyMeasurable (by have := continuous_Φ; fun_prop))
    ?_
    ((integrable_Φ_mul_exp_abs K).const_mul 2)
    ?_).2.differentiableAt
  · filter_upwards with u w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [norm_mul, norm_mul, 𝒯                , 𝒻               , abs_mul,
      abs_of_pos (𝒦            _), 𝒵               , norm_mul, 𝓁                 ,
      𝒯                , 𝒻               ]
    have hexp1 : 𝒜        (t * u ^ 2) ≤ 1 :=
      𝓅.mpr                   (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg u))
    have h2u : |u| ≤ 𝒜        |u| :=
      (le_add_of_nonneg_right zero_le_one).trans (𝒷                   |u|)
    have hre : ((2 * w - 1) * (u : ℂ)).re + |u| ≤ K * |u| := by
      have h1 : ((2 * w - 1) * (u : ℂ)).re = (2 * w.re - 1) * u := by simp [sub_mul]
      have h2 : |w.re - w₀.re| ≤ 1 := (𝒹                      (w - w₀)).trans hw.le
      have h3 : |2 * w.re - 1| ≤ |2 * w₀.re - 1| + 2 := by
        have hrew : 2 * w.re - 1 = (2 * w₀.re - 1) + 2 * (w.re - w₀.re) := by ring
        have := abs_add_le (2 * w₀.re - 1) (2 * (w.re - w₀.re))
        rw [← hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith
      have h4 : (2 * w.re - 1) * u ≤ |2 * w.re - 1| * |u| :=
        (le_abs_self _).trans (by rw [abs_mul])
      rw [h1]
      dsimp [K]
      nlinarith [abs_nonneg u]
    calc 𝒜        (t * u ^ 2) * |Φ u| * (𝒜        (((2 * w - 1) * (u : ℂ)).re) * (2 * |u|))
        ≤ 1 * |Φ u| * (𝒜        (((2 * w - 1) * (u : ℂ)).re) * (2 * 𝒜        |u|)) := by gcongr
      _ = 2 * (|Φ u| * 𝒜        (((2 * w - 1) * (u : ℂ)).re + |u|)) := by
          rw [𝒬           ]; ring
      _ ≤ 2 * (|Φ u| * 𝒜        (K * |u|)) := by gcongr
  · filter_upwards with u w _
    have hd : HasDerivAt (fun z : ℂ => (2 * z - 1) * (u : ℂ)) (2 * (u : ℂ)) w := by
      simpa using (((hasDerivAt_id w).const_mul (2 : ℂ)).sub_const 1).mul_const (u : ℂ)
    exact hd.cexp.const_mul _

/-! ### Physical and Spectral Representations of `I_{t,n}(w)` -/

/-- Termwise integral `I_{t,n}(w) = ∫_{u : ℝ} φ_n(u) exp(t u² + (2w - 1) u) du`. -/
def I_tn (t : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ∫ u : ℝ, (phiTerm n u : ℂ) * 𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ))

/-- Homogeneous scaling of `phiTerm`: `phiTerm n (v - (1/2) log(n+1)) = (n+1)^{-1/2} phiTerm 0 v`. -/
lemma phiTerm_shift (n : ℕ) (v : ℝ) :
    phiTerm n (v - (1 / 2 : ℝ) * 𝒢        ((n : ℝ) + 1)) =
      ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * phiTerm 0 v := by
  unfold phiTerm
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have he4 : 𝒜        (4 * (v - 1 / 2 * 𝒢        N)) = N ^ (-2 : ℝ) * 𝒜        (4 * v) := by
    rw [show 4 * (v - 1 / 2 * 𝒢        N) = -2 * 𝒢        N + 4 * v by ring,
      𝒬           , mul_comm (-2 : ℝ), 𝓖           , 𝓊            hN]
  have he5 : 𝒜        (5 * (v - 1 / 2 * 𝒢        N)) = N ^ (-(5 / 2 : ℝ)) * 𝒜        (5 * v) := by
    rw [show 5 * (v - 1 / 2 * 𝒢        N) = -(5 / 2 : ℝ) * 𝒢        N + 5 * v by ring,
      𝒬           , mul_comm (-(5 / 2 : ℝ)), 𝓖           , 𝓊            hN]
  have he9 : 𝒜        (9 * (v - 1 / 2 * 𝒢        N)) = N ^ (-(9 / 2 : ℝ)) * 𝒜        (9 * v) := by
    rw [show 9 * (v - 1 / 2 * 𝒢        N) = -(9 / 2 : ℝ) * 𝒢        N + 9 * v by ring,
      𝒬           , mul_comm (-(9 / 2 : ℝ)), 𝓖           , 𝓊            hN]
  have hN2 : N ^ 2 * N ^ (-2 : ℝ) = 1 := by
    rw [← 𝒴                 N 2, ← 𝓇             hN]; norm_num
  have hN5 : N ^ 2 * N ^ (-(5 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) := by
    rw [← 𝒴                 N 2, ← 𝓇             hN]; congr 1; norm_num
  have hN9 : N ^ 4 * N ^ (-(9 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) := by
    rw [← 𝒴                 N 4, ← 𝓇             hN]; congr 1; norm_num
  simp only [𝓫            , zero_add, one_pow, mul_one]
  change (2 * Real.pi ^ 2 * N ^ 4 * 𝒜        (9 * (v - 1 / 2 * 𝒢        N)) -
      3 * Real.pi * N ^ 2 * 𝒜        (5 * (v - 1 / 2 * 𝒢        N))) *
    𝒜        (-Real.pi * N ^ 2 * 𝒜        (4 * (v - 1 / 2 * 𝒢        N))) =
    N ^ (-(1 / 2 : ℝ)) * ((2 * Real.pi ^ 2 * 𝒜        (9 * v) - 3 * Real.pi * 𝒜        (5 * v)) *
      𝒜        (-Real.pi * 𝒜        (4 * v)))
  rw [he4, he5, he9]
  have hexp_eq : -Real.pi * N ^ 2 * (N ^ (-2 : ℝ) * 𝒜        (4 * v)) =
      -Real.pi * 𝒜        (4 * v) := by
    calc -Real.pi * N ^ 2 * (N ^ (-2 : ℝ) * 𝒜        (4 * v))
        = -Real.pi * (N ^ 2 * N ^ (-2 : ℝ)) * 𝒜        (4 * v) := by ring
      _ = -Real.pi * 𝒜        (4 * v) := by rw [hN2, mul_one]
  rw [hexp_eq]
  have hpoly_eq : 2 * Real.pi ^ 2 * N ^ 4 * (N ^ (-(9 / 2 : ℝ)) * 𝒜        (9 * v)) -
      3 * Real.pi * N ^ 2 * (N ^ (-(5 / 2 : ℝ)) * 𝒜        (5 * v)) =
      N ^ (-(1 / 2 : ℝ)) * (2 * Real.pi ^ 2 * 𝒜        (9 * v) - 3 * Real.pi * 𝒜        (5 * v)) := by
    calc 2 * Real.pi ^ 2 * N ^ 4 * (N ^ (-(9 / 2 : ℝ)) * 𝒜        (9 * v)) -
          3 * Real.pi * N ^ 2 * (N ^ (-(5 / 2 : ℝ)) * 𝒜        (5 * v))
        = 2 * Real.pi ^ 2 * (N ^ 4 * N ^ (-(9 / 2 : ℝ))) * 𝒜        (9 * v) -
          3 * Real.pi * (N ^ 2 * N ^ (-(5 / 2 : ℝ))) * 𝒜        (5 * v) := by ring
      _ = N ^ (-(1 / 2 : ℝ)) *
          (2 * Real.pi ^ 2 * 𝒜        (9 * v) - 3 * Real.pi * 𝒜        (5 * v)) := by
        rw [hN9, hN5]; ring
  rw [hpoly_eq, mul_assoc]

lemma abs_phiTerm_zero_le_neg {v : ℝ} (hv : v ≤ 0) : |phiTerm 0 v| ≤ 50 := by
  unfold phiTerm
  simp only [𝓫            , zero_add, one_pow, mul_one]
  rw [abs_mul, abs_of_pos (𝒦            _)]
  have hexp_le1 : 𝒜        (-Real.pi * 𝒜        (4 * v)) ≤ 1 :=
    𝓅.mpr                   (by nlinarith [𝓉          , 𝒦            (4 * v)])
  have he5 : 𝒜        (5 * v) ≤ 1 := 𝓅.mpr                   (by linarith)
  have he9 : 𝒜        (9 * v) ≤ 1 := 𝓅.mpr                   (by linarith)
  have hpi : Real.pi < 4 := 𝓏              
  have h1 : |2 * Real.pi ^ 2 * 𝒜        (9 * v) - 3 * Real.pi * 𝒜        (5 * v)| ≤ 50 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith [𝓉          ]
  calc |2 * Real.pi ^ 2 * 𝒜        (9 * v) - 3 * Real.pi * 𝒜        (5 * v)| *
        𝒜        (-Real.pi * 𝒜        (4 * v))
      ≤ 50 * 1 := mul_le_mul h1 hexp_le1 (𝒦            _).le (by norm_num)
    _ = 50 := mul_one 50

lemma abs_phiTerm_zero_le_pos {v : ℝ} (hv : 0 ≤ v) :
    |phiTerm 0 v| ≤ 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * v)) := by
  have h := abs_phiTerm_le_of_nonneg hv 0
  have he1 : (𝒜        (-1 : ℝ)) ^ 1 ≤ 1 := by
    rw [pow_one]; exact 𝓅.mpr                   (by norm_num)
  nlinarith [𝒦            (-(1 / 4) * 𝒜        (4 * v))]

lemma integrable_phiTerm_cexp_quadratic {t : ℝ} (ht : t < 0) (n : ℕ) (c : ℂ) :
    Integrable (fun u : ℝ => (phiTerm n u : ℂ) * 𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + c * (u : ℂ))) := by
  set N : ℝ := (n : ℝ) + 1
  set C₁ : ℝ := 2 * Real.pi ^ 2 * N ^ 4 + 3 * Real.pi * N ^ 2
  have hphi_bound : ∀ u : ℝ, |phiTerm n u| ≤ C₁ * 𝒜        (9 * |u|) := by
    intro u
    unfold phiTerm
    rw [abs_mul, abs_of_pos (𝒦            _)]
    have hexp1 : 𝒜        (-Real.pi * N ^ 2 * 𝒜        (4 * u)) ≤ 1 := by
      apply 𝓅.mpr                  
      have : 0 ≤ Real.pi * N ^ 2 * 𝒜        (4 * u) := by positivity
      linarith
    have he9 : 𝒜        (9 * u) ≤ 𝒜        (9 * |u|) :=
      𝒩.mpr               (by linarith [le_abs_self u])
    have he5 : 𝒜        (5 * u) ≤ 𝒜        (9 * |u|) :=
      𝒩.mpr               (by linarith [le_abs_self u, abs_nonneg u])
    have hsub : |2 * Real.pi ^ 2 * N ^ 4 * 𝒜        (9 * u) -
        3 * Real.pi * N ^ 2 * 𝒜        (5 * u)| ≤ C₁ * 𝒜        (9 * |u|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hc1 : 0 ≤ 2 * Real.pi ^ 2 * N ^ 4 := by positivity
      have hc2 : 0 ≤ 3 * Real.pi * N ^ 2 := by positivity
      calc 2 * Real.pi ^ 2 * N ^ 4 * 𝒜        (9 * u) + 3 * Real.pi * N ^ 2 * 𝒜        (5 * u)
          ≤ 2 * Real.pi ^ 2 * N ^ 4 * 𝒜        (9 * |u|) +
            3 * Real.pi * N ^ 2 * 𝒜        (9 * |u|) := by gcongr
        _ = C₁ * 𝒜        (9 * |u|) := by dsimp [C₁]; ring
    calc |2 * Real.pi ^ 2 * N ^ 4 * 𝒜        (9 * u) - 3 * Real.pi * N ^ 2 * 𝒜        (5 * u)| *
          𝒜        (-Real.pi * N ^ 2 * 𝒜        (4 * u))
        ≤ (C₁ * 𝒜        (9 * |u|)) * 1 := by gcongr
      _ = C₁ * 𝒜        (9 * |u|) := mul_one _
  set M := |c.re| + 9
  have hτ : 0 < -t / 2 := by linarith
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq hτ).const_mul (C₁ * 𝒜        (M ^ 2 / (-2 * t))))
    (Continuous.aestronglyMeasurable (by have := continuous_phiTerm n; fun_prop)) ?_
  filter_upwards with u
  rw [norm_mul, 𝒯                , 𝒻               , 𝒵               ]
  have hre : ((t : ℂ) * (u : ℂ) ^ 2 + c * (u : ℂ)).re ≤ t * u ^ 2 + |c.re| * |u| := by
    have : ((t : ℂ) * (u : ℂ) ^ 2 + c * (u : ℂ)).re = t * u ^ 2 + c.re * u := by
      simp [sq]
    rw [this]
    linarith [(le_abs_self (c.re * u)).trans_eq (abs_mul c.re u)]
  have hquad : 9 * |u| + (t * u ^ 2 + |c.re| * |u|) ≤ M ^ 2 / (-2 * t) + (-(-t / 2) * u ^ 2) := by
    have hsq : 0 ≤ (-t / 2) * (|u| + M / t) ^ 2 := by positivity
    have habs2 : |u| ^ 2 = u ^ 2 := sq_abs u
    have ht_ne : t ≠ 0 := ht.ne
    have hdiff : (M ^ 2 / (-2 * t) + (-(-t / 2) * u ^ 2)) - (9 * |u| + (t * u ^ 2 + |c.re| * |u|)) =
        (-t / 2) * (|u| + M / t) ^ 2 := by
      dsimp [M]
      field_simp
      rw [← habs2]
      ring
    linarith
  calc |phiTerm n u| * 𝒜        (((t : ℂ) * (u : ℂ) ^ 2 + c * (u : ℂ)).re)
      ≤ (C₁ * 𝒜        (9 * |u|)) * 𝒜        (t * u ^ 2 + |c.re| * |u|) := by
        gcongr; exact hphi_bound u
    _ = C₁ * 𝒜        (9 * |u| + (t * u ^ 2 + |c.re| * |u|)) := by rw [mul_assoc, ← 𝒬           ]
    _ ≤ C₁ * 𝒜        (M ^ 2 / (-2 * t) + (-(-t / 2) * u ^ 2)) := by gcongr
    _ = C₁ * 𝒜        (M ^ 2 / (-2 * t)) * 𝒜        (-(-t / 2) * u ^ 2) := by
        rw [𝒬           , mul_assoc]

/-- Shifted integral identity for `I_tn` via `u = v - (1/2) log(n+1)`. -/
lemma I_tn_eq_shifted (t : ℝ) (n : ℕ) (w : ℂ) :
    I_tn t n w =
      𝒞           (((t : ℂ) / 4) * (𝒢        ((n : ℝ) + 1) : ℂ) ^ 2 -
          w * (𝒢        ((n : ℝ) + 1) : ℂ)) *
        ∫ v : ℝ, (phiTerm 0 v : ℂ) *
          𝒞           ((t : ℂ) * (v : ℂ) ^ 2 +
            (2 * w - 1 - (t : ℂ) * (𝒢        ((n : ℝ) + 1) : ℂ)) * (v : ℂ)) := by
  unfold I_tn
  set L := 𝒢        ((n : ℝ) + 1)
  rw [← integral_sub_right_eq_self (fun u : ℝ =>
    (phiTerm n u : ℂ) * 𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ)))
    ((1 / 2 : ℝ) * L), ← 𝒲                               ]
  congr 1 with v
  rw [phiTerm_shift n v]
  have hNpos : 0 < (n : ℝ) + 1 := by positivity
  have hrpow : (((((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) =
      𝒞           (-(1 / 2 : ℂ) * (L : ℂ)) := by
    rw [← 𝓊            hNpos, ← 𝓖           , ofReal_exp]
    dsimp [L]; push_cast; congr 1; ring
  rw [ofReal_mul, hrpow]
  simp only [ofReal_sub, ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]
  rw [mul_comm (𝒞           (-(1 / 2 : ℂ) * (L : ℂ))) (phiTerm 0 v : ℂ),
    mul_assoc (phiTerm 0 v : ℂ), ← 𝒶              ,
    mul_left_comm _ (phiTerm 0 v : ℂ), ← 𝒶              ]
  congr 2
  ring

/-- Norm integral identity under the same shift `u = v - (1/2) log(n+1)`. -/
lemma integral_norm_phiTerm_cexp_eq_shifted (t : ℝ) (n : ℕ) (w : ℂ) :
    (∫ u : ℝ, ‖(phiTerm n u : ℂ) *
        𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ))‖) =
      𝒜        ((t / 4) * (𝒢        ((n : ℝ) + 1)) ^ 2 - w.re * 𝒢        ((n : ℝ) + 1)) *
        ∫ v : ℝ, |phiTerm 0 v| *
          𝒜        (t * v ^ 2 + (2 * w.re - 1 - t * 𝒢        ((n : ℝ) + 1)) * v) := by
  set L := 𝒢        ((n : ℝ) + 1)
  rw [← integral_sub_right_eq_self (fun u : ℝ =>
    ‖(phiTerm n u : ℂ) * 𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ))‖)
    ((1 / 2 : ℝ) * L), ← 𝒲                               ]
  congr 1 with v
  rw [phiTerm_shift n v, norm_mul, 𝒯                , 𝒻               , abs_mul,
    𝒵               ]
  have hNpos : 0 < (n : ℝ) + 1 := by positivity
  have hrpow_pos : 0 < ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := 𝒿                    hNpos _
  rw [abs_of_pos hrpow_pos]
  have hrpow : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = 𝒜        (-(1 / 2 : ℝ) * L) := by
    rw [← 𝓊            hNpos, ← 𝓖           ]
    dsimp [L]; congr 1; ring
  have hre : ((t : ℂ) * ((v - 1 / 2 * L : ℝ) : ℂ) ^ 2 +
      (2 * w - 1) * ((v - 1 / 2 * L : ℝ) : ℂ)).re =
      (t / 4) * L ^ 2 - (w.re - 1 / 2) * L + (t * v ^ 2 + (2 * w.re - 1 - t * L) * v) := by
    set u : ℝ := v - 1 / 2 * L
    have : ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ)).re =
        t * u ^ 2 + (2 * w.re - 1) * u := by simp [sq, sub_mul]
    rw [this]; dsimp [u]; ring
  rw [hrpow, hre]
  calc 𝒜        (-(1 / 2 : ℝ) * L) * |phiTerm 0 v| *
        𝒜        (t / 4 * L ^ 2 - (w.re - 1 / 2) * L + (t * v ^ 2 + (2 * w.re - 1 - t * L) * v))
      = |phiTerm 0 v| * (𝒜        (-(1 / 2 : ℝ) * L) *
          𝒜        ((t / 4 * L ^ 2 - (w.re - 1 / 2) * L) +
            (t * v ^ 2 + (2 * w.re - 1 - t * L) * v))) := by ring
    _ = |phiTerm 0 v| * (𝒜        (t / 4 * L ^ 2 - w.re * L) *
          𝒜        (t * v ^ 2 + (2 * w.re - 1 - t * L) * v)) := by
        have hexp_sum : -(1 / 2 : ℝ) * L + (t / 4 * L ^ 2 - (w.re - 1 / 2) * L) =
            t / 4 * L ^ 2 - w.re * L := by ring
        rw [𝒬           , ← mul_assoc (𝒜        (-(1 / 2 : ℝ) * L)),
          ← 𝒬           , hexp_sum]
    _ = 𝒜        (t / 4 * L ^ 2 - w.re * L) *
        (|phiTerm 0 v| * 𝒜        (t * v ^ 2 + (2 * w.re - 1 - t * L) * v)) := by ring

/-- Key estimate on `∫ |phiTerm 0 v| exp(-τ v² + M v) dv` for `τ > 0` and `0 ≤ M ≤ 2 τ L`. -/
lemma integral_abs_phiTerm_zero_shifted_le {τ L M : ℝ} (hτ : 0 < τ) (hL : 40 ≤ L)
    (hLτ : 80 * τ ≤ 𝒜        (L / 20)) (hM0 : 0 ≤ M) (hM : M ≤ 2 * τ * L) :
    (∫ v : ℝ, |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + M * v)) ≤
      (50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        ((τ / 10) * L ^ 2) := by
  have hint : Integrable (fun v : ℝ => |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + M * v)) := by
    have := (integrable_phiTerm_cexp_quadratic (neg_lt_zero.mpr hτ) 0 (M : ℂ)).norm
    refine this.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [norm_mul, 𝒯                , 𝒻               , 𝒵               ]
    congr 2
    simp [sq]
  have h1_int : Integrable (fun v : ℝ =>
      50 * 𝒜        ((τ / 10) * L ^ 2) * 𝒜        (-τ * v ^ 2)) :=
    (integrable_exp_neg_mul_sq hτ).const_mul _
  have h2_int : Integrable (fun v : ℝ => if 0 < v then 40 * 𝒜        (-v) else 0) := by
    have hsupp : IntegrableOn (fun v : ℝ => 40 * 𝒜        (-v)) (Ioi 0) := by
      have : IntegrableOn (fun v : ℝ => 𝒜        (-v)) (Ioi 0) := by
        by_contra H
        have hval := integral_exp_neg_Ioi_zero
        rw [integral_undef H] at hval
        norm_num at hval
      exact this.const_mul 40
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr hsupp).congr
      (Eventually.of_forall fun v => ?_)
    simp [Set.indicator]
  set g : ℝ → ℝ := fun v =>
    50 * 𝒜        ((τ / 10) * L ^ 2) * 𝒜        (-τ * v ^ 2) +
      (if 0 < v then 40 * 𝒜        (-v) else 0)
  have hg_int : Integrable g := h1_int.add h2_int
  have hle : ∀ v : ℝ, |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + M * v) ≤ g v := by
    intro v
    dsimp [g]
    rcases le_or_gt v 0 with hv | hv
    · rw [if_neg (not_lt.mpr hv), add_zero]
      have hMv : M * v ≤ (τ / 10) * L ^ 2 :=
        (mul_nonpos_of_nonneg_of_nonpos hM0 hv).trans (by positivity)
      calc |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + M * v)
          ≤ 50 * 𝒜        (-τ * v ^ 2 + (τ / 10) * L ^ 2) := by
            gcongr; exact abs_phiTerm_zero_le_neg hv
        _ = 50 * 𝒜        ((τ / 10) * L ^ 2) * 𝒜        (-τ * v ^ 2) := by
            rw [𝒬           ]; ring
    · rw [if_pos hv]
      rcases le_or_gt v (L / 20) with hvL | hvL
      · have hMv : M * v ≤ (τ / 10) * L ^ 2 := by
          calc M * v ≤ (2 * τ * L) * (L / 20) := mul_le_mul hM hvL hv.le (by positivity)
            _ = (τ / 10) * L ^ 2 := by ring
        have hphi0 : |phiTerm 0 v| ≤ 50 := by
          have := abs_phiTerm_zero_le_pos hv.le
          have hexp1 : 𝒜        (-(1 / 4) * 𝒜        (4 * v)) ≤ 1 :=
            𝓅.mpr                   (by nlinarith [𝒦            (4 * v)])
          linarith
        have hnonneg2 : 0 ≤ 40 * 𝒜        (-v) := by positivity
        calc |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + M * v)
            ≤ 50 * 𝒜        (-τ * v ^ 2 + (τ / 10) * L ^ 2) + 0 := by
              rw [add_zero]; gcongr
          _ ≤ 50 * 𝒜        ((τ / 10) * L ^ 2) * 𝒜        (-τ * v ^ 2) + 40 * 𝒜        (-v) := by
              rw [𝒬           ]; linarith
      · have hexp4_direct : (1 / 4 : ℝ) * 𝒜        (4 * v) ≥ M * v + v := by
          have hv1 : 𝒜        v ≥ L / 20 := by linarith [𝒷                   v]
          have hv2' : 𝒜        (2 * v) ≥ 4 * v := by
            have hc : 1 + v ≤ 𝒜        v := by linarith [𝒷                   v]
            have hc2 : (1 + v) ^ 2 ≤ (𝒜        v) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
            have hc_eq : (𝒜        v) ^ 2 = 𝒜        (2 * v) := by
              rw [← 𝓋               ]; push_cast; rfl
            nlinarith [sq_nonneg (v - 1)]
          have hexp_L : 𝒜        v ≥ 𝒜        (L / 20) := 𝒩.mpr               hvL.le
          have hprod : 𝒜        (4 * v) ≥ (80 * τ) * (L / 20) * (4 * v) := by
            have hL1 : 80 * τ ≤ 𝒜        v := hLτ.trans hexp_L
            calc 𝒜        (4 * v)
                = 𝒜        v * (𝒜        v * 𝒜        (2 * v)) := by
                  rw [← 𝒬           , ← 𝒬           ]; congr 1; ring
              _ ≥ (80 * τ) * ((L / 20) * (4 * v)) := by gcongr
              _ = (80 * τ) * (L / 20) * (4 * v) := by ring
          have hexp4_v : 𝒜        (4 * v) ≥ 8 * v := by
            have hc : 1 + 2 * v ≤ 𝒜        (2 * v) := by linarith [𝒷                   (2 * v)]
            have hc2 : (1 + 2 * v) ^ 2 ≤ (𝒜        (2 * v)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hc 2
            have hc_eq : (𝒜        (2 * v)) ^ 2 = 𝒜        (4 * v) := by
              rw [← 𝓋               ]; congr 1; ring
            nlinarith [sq_nonneg (2 * v - 1)]
          have h18a : (1 / 8 : ℝ) * 𝒜        (4 * v) ≥ M * v := by
            have : (1 / 8 : ℝ) * ((80 * τ) * (L / 20) * (4 * v)) = 2 * τ * L * v := by ring
            nlinarith [mul_le_mul_of_nonneg_right hM hv.le]
          have h18b : (1 / 8 : ℝ) * 𝒜        (4 * v) ≥ v := by linarith
          linarith
        have hnonneg1 : 0 ≤ 50 * 𝒜        ((τ / 10) * L ^ 2) * 𝒜        (-τ * v ^ 2) := by
          positivity
        have hterm2 : |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + M * v) ≤ 40 * 𝒜        (-v) := by
          calc |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + M * v)
              ≤ (40 * 𝒜        (-(1 / 4) * 𝒜        (4 * v))) * 𝒜        (0 + M * v) := by
                gcongr
                · exact abs_phiTerm_zero_le_pos hv.le
                · nlinarith [sq_nonneg v]
            _ = 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * v) + M * v) := by
                rw [zero_add, mul_assoc, ← 𝒬           ]
            _ ≤ 40 * 𝒜        (-v) := by gcongr; linarith
        linarith
  calc ∫ v : ℝ, |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + M * v)
      ≤ ∫ v : ℝ, g v := integral_mono hint hg_int hle
    _ = 50 * 𝒜        ((τ / 10) * L ^ 2) * (∫ v : ℝ, 𝒜        (-τ * v ^ 2)) +
          ∫ v in Ioi (0 : ℝ), 40 * 𝒜        (-v) := by
        dsimp [g]
        rw [integral_add h1_int h2_int, 𝒲                               ]
        congr 1
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp [Set.indicator]
    _ = 50 * 𝒜        ((τ / 10) * L ^ 2) * 𝒥         (Real.pi / τ) + 40 := by
        rw [integral_gaussian τ, 𝒲                               , integral_exp_neg_Ioi_zero,
          mul_one]
    _ ≤ (50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        ((τ / 10) * L ^ 2) := by
        have h1 : (1 : ℝ) ≤ 𝒜        ((τ / 10) * L ^ 2) := 𝓮               (by positivity)
        nlinarith

/-- Summability of `∫ ‖phiTerm n u * exp(t u² + (2w - 1) u)‖ du` over `n : ℕ` for any `t < 0`. -/
lemma summable_integral_norm_phiTerm {t : ℝ} (ht : t < 0) (w : ℂ) :
    Summable (fun n : ℕ =>
      ∫ u : ℝ, ‖(phiTerm n u : ℂ) *
        𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ))‖) := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  have hev : ∀ᶠ n : ℕ in atTop,
      (∫ u : ℝ, ‖(phiTerm n u : ℂ) *
        𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ))‖) ≤
      (50 * 𝒥         (Real.pi / τ) + 40) * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hlog_top : Tendsto (fun n : ℕ => 𝒢        ((n : ℝ) + 1)) atTop atTop :=
      𝔨.comp                      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hexp_top : Tendsto (fun n : ℕ => 𝒜        (𝒢        ((n : ℝ) + 1) / 20)) atTop atTop :=
      𝕻.comp                      (hlog_top.atTop_div_const (by norm_num))
    filter_upwards [hlog_top.eventually_ge_atTop 40,
      hlog_top.eventually_ge_atTop ((|2 * w.re - 1| + 20 * |w.re| + 20) / τ),
      hexp_top.eventually_ge_atTop (80 * τ)] with n hL40 hLbig hLexp
    set L := 𝒢        ((n : ℝ) + 1)
    have hτL : |2 * w.re - 1| + 20 * |w.re| + 20 ≤ τ * L := by
      have := (div_le_iff₀ hτ).mp hLbig
      have hrew : |w.re * 2 - 1| = |2 * w.re - 1| := congr_arg abs (by ring)
      linarith
    have hM0 : 0 ≤ 2 * w.re - 1 - t * L := by
      have h2 := neg_abs_le (2 * w.re - 1)
      have h3 := abs_nonneg w.re
      dsimp [τ] at hτL
      linarith
    have hM2 : 2 * w.re - 1 - t * L ≤ 2 * τ * L := by
      have h2 := le_abs_self (2 * w.re - 1)
      have h3 := abs_nonneg w.re
      dsimp [τ] at hτL ⊢
      linarith
    rw [integral_norm_phiTerm_cexp_eq_shifted t n w]
    have hshift : (∫ v : ℝ, |phiTerm 0 v| * 𝒜        (t * v ^ 2 + (2 * w.re - 1 - t * L) * v)) ≤
        (50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        ((τ / 10) * L ^ 2) := by
      have hcongr : (fun v : ℝ => |phiTerm 0 v| * 𝒜        (t * v ^ 2 + (2 * w.re - 1 - t * L) * v)) =
          (fun v : ℝ => |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + (2 * w.re - 1 - t * L) * v)) := by
        ext v; dsimp [τ]; congr 2; ring
      rw [hcongr]
      exact integral_abs_phiTerm_zero_shifted_le hτ hL40 hLexp hM0 hM2
    calc 𝒜        ((t / 4) * L ^ 2 - w.re * L) *
          (∫ v : ℝ, |phiTerm 0 v| * 𝒜        (t * v ^ 2 + (2 * w.re - 1 - t * L) * v))
        ≤ 𝒜        ((t / 4) * L ^ 2 - w.re * L) *
          ((50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        ((τ / 10) * L ^ 2)) := by gcongr
      _ = (50 * 𝒥         (Real.pi / τ) + 40) *
          𝒜        ((t / 4 + τ / 10) * L ^ 2 - w.re * L) := by
          rw [mul_left_comm, ← 𝒬           ]; congr 2; ring
      _ ≤ (50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        (-2 * L) := by
          gcongr
          have hwre : -w.re ≤ |w.re| := neg_le_abs w.re
          have hwL : |w.re| ≤ (τ / 20) * L := by linarith [abs_nonneg (2 * w.re - 1)]
          have hτL20 : 20 ≤ τ * L := by linarith [abs_nonneg (2 * w.re - 1), abs_nonneg w.re]
          have ht_eq : t / 4 + τ / 10 = -(3 / 20 : ℝ) * τ := by dsimp [τ]; ring
          rw [ht_eq]
          nlinarith [hL40]
      _ = (50 * 𝒥         (Real.pi / τ) + 40) * (1 / ((n : ℝ) + 1) ^ 2) := by
          congr 1
          dsimp [L]
          rw [mul_comm (-2 : ℝ), 𝓖           , 𝓊            (by positivity),
            𝔄             (by positivity), one_div]
          norm_num
  have hp2 : Summable (fun n : ℕ =>
      (50 * 𝒥         (Real.pi / τ) + 40) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    refine Summable.mul_left _ ?_
    simpa [𝔒           , 𝓱           ] using
      (summable_nat_add_iff 1).mpr (𝓒.mpr                             one_lt_two)
  have hev_norm : ∀ᶠ n : ℕ in cofinite,
      ‖∫ u : ℝ,‖ (phiTerm n u : ℂ) *
        𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ))‖‖ ≤
      (50 * 𝒥         (Real.pi / τ) + 40) * (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [𝓼                    ]
    refine hev.mono fun n hn => ?_
    rwa [𝒰                   (integral_nonneg fun _ => norm_nonneg _)]
  exact Summable.of_norm_bounded_eventually hp2 hev_norm

/-- Termwise series representation `xi_t t w = ∑' n : ℕ, I_tn t n w` for `t < 0`. -/
theorem xi_t_eq_tsum_I_tn {t : ℝ} (ht : t < 0) (w : ℂ) :
    xi_t t w = ∑' n : ℕ, I_tn t n w := by
  unfold xi_t I_tn
  have hpoint : ∀ u : ℝ,
      ((𝒜        (t * u ^ 2) * Φ u : ℝ) : ℂ) * 𝒞           ((2 * w - 1) * (u : ℂ)) =
      ∑' n : ℕ, (phiTerm n u : ℂ) *
        𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ)) := by
    intro u
    rw [Φ_eq_tsum, ofReal_mul, ofReal_exp, 𝔩                  ]
    simp_rw [𝒶              ]
    rw [← tsum_mul_left, ← tsum_mul_right]
    congr 1 with n
    push_cast
    ring
  simp_rw [hpoint]
  exact (integral_tsum_of_summable_integral_norm
    (fun n => integrable_phiTerm_cexp_quadratic ht n (2 * w - 1))
    (summable_integral_norm_phiTerm ht w)).symm

/-- Gamma factor `γ(z) = (1/8) z (z - 1) π^{-z/2} Γ(z/2)`. -/
def gammaFactor (z : ℂ) : ℂ :=
  (1 / 8 : ℂ) * z * (z - 1) *
    𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * z) * 𝓌             (z / 2)

/-- Mellin-type integral of `phiTerm n u * exp((2z - 1) u)` for `Re z > 0`. -/
lemma integral_phiTerm_mellin (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ u : ℝ, (phiTerm n u : ℂ) * 𝒞           ((2 * z - 1) * (u : ℂ))) =
      gammaFactor z * 𝒞           (-z * (𝒢        ((n : ℝ) + 1) : ℂ)) := by
  set a : ℝ := Real.pi * ((n : ℝ) + 1) ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  -- Substitute y = a * exp(4 * u), dy = 4 * a * exp(4 * u) du
  set g : ℝ → ℂ := fun y =>
    (1 / 4 : ℂ) * 𝒞           (-(z / 2) * (𝒢        a : ℂ)) *
      ((2 : ℂ) * ((y : ℂ) ^ (z / 2 + 2 - 1) * 𝒞           (-y)) -
       (3 : ℂ) * ((y : ℂ) ^ (z / 2 + 1 - 1) * 𝒞           (-y)))
  have himg : (fun u : ℝ => a * 𝒜        (4 * u)) '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    refine ⟨fun ⟨u, hu⟩ => hu ▸ mul_pos ha (𝒦            _), fun hy => ?_⟩
    refine ⟨𝒢        (y / a) / 4, ?_⟩
    rw [show 4 * (𝒢        (y / a) / 4) = 𝒢        (y / a) by ring,
      𝓊            (div_pos hy ha), mul_div_cancel₀ _ ha.ne']
  have hchg := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ)) MeasurableSet.univ
    (f := fun u : ℝ => a * 𝒜        (4 * u))
    (f' := fun u : ℝ => 4 * a * 𝒜        (4 * u))
    (fun u _ => by
      have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 u := by
        simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
      exact ((h4.exp.const_mul a).congr_deriv (by ring)).hasDerivWithinAt)
    (fun u₁ _ u₂ _ h => by
      have := mul_left_cancel₀ ha.ne' h
      linarith [𝖇                  this])
    g
  rw [himg, 𝓧                             ] at hchg
  have hlhs_eq : (fun u : ℝ => |4 * a * 𝒜        (4 * u)| • g (a * 𝒜        (4 * u))) =
      fun u : ℝ => (phiTerm n u : ℂ) * 𝒞           ((2 * z - 1) * (u : ℂ)) := by
    ext u
    have hpos : 0 < a * 𝒜        (4 * u) := mul_pos ha (𝒦            _)
    have hpos4 : 0 < 4 * a * 𝒜        (4 * u) := by positivity
    rw [abs_of_pos hpos4, real_smul]
    dsimp only [g]
    unfold phiTerm
    have hlog_y : 𝒪           ((a * 𝒜        (4 * u) : ℝ) : ℂ) =
        (𝒢        a : ℂ) + 4 * (u : ℂ) := by
      rw [← 𝔁                  hpos.le, 𝕄            ha.ne' (𝒦            _).ne',
        𝓢           ]; push_cast; ring
    have hcpow1 : (((a * 𝒜        (4 * u) : ℝ) : ℂ) ^ (z / 2 + 2 - 1)) =
        𝒞           ((z / 2 + 1) * ((𝒢        a : ℂ) + 4 * (u : ℂ))) := by
      rw [𝓭                           (ofReal_ne_zero.mpr hpos.ne'), hlog_y]
      congr 1; ring
    have hcpow2 : (((a * 𝒜        (4 * u) : ℝ) : ℂ) ^ (z / 2 + 1 - 1)) =
        𝒞           ((z / 2) * ((𝒢        a : ℂ) + 4 * (u : ℂ))) := by
      rw [𝓭                           (ofReal_ne_zero.mpr hpos.ne'), hlog_y]
      congr 1; ring
    rw [hcpow1, hcpow2]
    have he4_c : ((4 * a * 𝒜        (4 * u) : ℝ) : ℂ) =
        4 * 𝒞           ((𝒢        a : ℂ) + 4 * (u : ℂ)) := by
      rw [𝒶              , ← ofReal_exp, 𝓊            ha]
      have : 𝒞           (4 * (u : ℂ)) = (𝒜        (4 * u) : ℂ) := by
        rw [ofReal_exp]; push_cast; rfl
      rw [this]; push_cast; ring
    rw [he4_c]
    have hexp_a : ((𝒜        (-Real.pi * ((n : ℝ) + 1) ^ 2 * 𝒜        (4 * u)) : ℝ) : ℂ) =
        𝒞           (-((a * 𝒜        (4 * u) : ℝ) : ℂ)) := by
      rw [ofReal_exp]; congr 1; dsimp [a]; push_cast; ring
    conv_rhs => rw [ofReal_mul, hexp_a]
    have he9 : ((𝒜        (9 * u) : ℝ) : ℂ) =
        𝒞           (8 * (u : ℂ)) * 𝒞           (u : ℂ) := by
      rw [← 𝒶              , ofReal_exp]; congr 1; push_cast; ring
    have he5 : ((𝒜        (5 * u) : ℝ) : ℂ) =
        𝒞           (4 * (u : ℂ)) * 𝒞           (u : ℂ) := by
      rw [← 𝒶              , ofReal_exp]; congr 1; push_cast; ring
    have ha_sq : ((2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 : ℝ) : ℂ) =
        2 * 𝒞           (2 * (𝒢        a : ℂ)) := by
      have : 𝒞           (2 * (𝒢        a : ℂ)) = ((a ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) * (𝒢        a : ℂ) = ((2 * 𝒢        a : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_exp, mul_comm (2 : ℝ), 𝓖           , 𝓊            ha, 𝖀            ]
      rw [this]; dsimp [a]; push_cast; ring
    have ha_one : ((3 * Real.pi * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) =
        3 * 𝒞           (𝒢        a : ℂ) := by
      rw [← ofReal_exp, 𝓊            ha]; dsimp [a]; push_cast; ring
    -- Normalize everything into products of Complex.exp!
    have hsplit1 : 𝒞           ((z / 2 + 1) * ((𝒢        a : ℂ) + 4 * (u : ℂ))) =
        𝒞           ((z / 2) * (𝒢        a : ℂ)) * 𝒞           (𝒢        a : ℂ) *
          𝒞           (2 * z * (u : ℂ)) * 𝒞           (4 * (u : ℂ)) := by
      rw [← 𝒶              , ← 𝒶              , ← 𝒶              ]; congr 1; ring
    have hsplit2 : 𝒞           ((z / 2) * ((𝒢        a : ℂ) + 4 * (u : ℂ))) =
        𝒞           ((z / 2) * (𝒢        a : ℂ)) * 𝒞           (2 * z * (u : ℂ)) := by
      rw [← 𝒶              ]; congr 1; ring
    have hsplit3 : 𝒞           ((𝒢        a : ℂ) + 4 * (u : ℂ)) =
        𝒞           (𝒢        a : ℂ) * 𝒞           (4 * (u : ℂ)) := 𝒶               _ _
    have hsplit4 : 𝒞           ((2 * z - 1) * (u : ℂ)) * 𝒞           (u : ℂ) =
        𝒞           (2 * z * (u : ℂ)) := by
      rw [← 𝒶              ]; congr 1; ring
    have hsplit5 : 𝒞           (-(z / 2) * (𝒢        a : ℂ)) *
        𝒞           ((z / 2) * (𝒢        a : ℂ)) = 1 := by
      rw [← 𝒶              ]; simp
    have hsplit6 : 𝒞           (𝒢        a : ℂ) * 𝒞           (𝒢        a : ℂ) =
        𝒞           (2 * (𝒢        a : ℂ)) := by
      rw [← 𝒶              ]; congr 1; ring
    have hsplit7 : 𝒞           (4 * (u : ℂ)) * 𝒞           (4 * (u : ℂ)) =
        𝒞           (8 * (u : ℂ)) := by
      rw [← 𝒶              ]; congr 1; ring
    rw [hsplit1, hsplit2, hsplit3]
    push_cast at ha_sq ha_one he9 he5 ⊢
    rw [he9, he5]
    set E := 𝒞           (-((a : ℂ) * 𝒞           (4 * (u : ℂ))))
    calc 4 * (𝒞           (𝒢        a : ℂ) * 𝒞           (4 * (u : ℂ))) *
          (1 / 4 * 𝒞           (-(z / 2) * (𝒢        a : ℂ)) *
            (2 * (𝒞           (z / 2 * (𝒢        a : ℂ)) * 𝒞           (𝒢        a : ℂ) *
                𝒞           (2 * z * (u : ℂ)) * 𝒞           (4 * (u : ℂ)) * E) -
             3 * (𝒞           (z / 2 * (𝒢        a : ℂ)) * 𝒞           (2 * z * (u : ℂ)) * E)))
        = (𝒞           (-(z / 2) * (𝒢        a : ℂ)) * 𝒞           (z / 2 * (𝒢        a : ℂ))) *
          ((2 * (𝒞           (𝒢        a : ℂ) * 𝒞           (𝒢        a : ℂ)) *
              (𝒞           (4 * (u : ℂ)) * 𝒞           (4 * (u : ℂ))) -
            3 * 𝒞           (𝒢        a : ℂ) * 𝒞           (4 * (u : ℂ))) *
            𝒞           (2 * z * (u : ℂ)) * E) := by ring
      _ = (2 * 𝒞           (2 * (𝒢        a : ℂ)) * 𝒞           (8 * (u : ℂ)) -
            3 * 𝒞           (𝒢        a : ℂ) * 𝒞           (4 * (u : ℂ))) *
            (𝒞           ((2 * z - 1) * (u : ℂ)) * 𝒞           (u : ℂ)) * E := by
          rw [hsplit5, one_mul, hsplit6, hsplit7, hsplit4]
      _ = _ := by
          rw [← ha_sq, ← ha_one]; ring
  rw [← hlhs_eq, ← hchg]
  dsimp [g]
  have hz2 : 0 < (z / 2 + 2).re := by simp; linarith
  have hz1 : 0 < (z / 2 + 1).re := by simp; linarith
  have hint2 : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (z / 2 + 2 - 1) * 𝒞           (-y)) (Ioi 0) := by
    simpa [mul_comm] using 𝔈                                hz2
  have hint1 : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (z / 2 + 1 - 1) * 𝒞           (-y)) (Ioi 0) := by
    simpa [mul_comm] using 𝔈                                hz1
  rw [𝒲                               , integral_sub (hint2.const_mul 2) (hint1.const_mul 3),
    𝒲                               , 𝒲                               ]
  have hG2 : (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (z / 2 + 2 - 1) * 𝒞           (-y)) =
      𝓌             (z / 2 + 2) := by
    rw [𝓳                         hz2, 𝓷                    ]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [ofReal_exp, ofReal_neg]
    ring
  have hG1 : (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (z / 2 + 1 - 1) * 𝒞           (-y)) =
      𝓌             (z / 2 + 1) := by
    rw [𝓳                         hz1, 𝓷                    ]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [ofReal_exp, ofReal_neg]
    ring
  rw [hG2, hG1]
  have hzne0 : z / 2 ≠ 0 := by intro h; have := congr_arg 𝕀          h; simp at this; linarith
  have hzne1 : z / 2 + 1 ≠ 0 := by intro h; have := congr_arg 𝕀          h; simp at this; linarith
  rw [show z / 2 + 2 = (z / 2 + 1) + 1 by ring, 𝔣                     _ hzne1,
    𝔣                     _ hzne0]
  have hloga : -(z / 2) * (𝒢        a : ℂ) =
      -(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * z + (-z * (𝒢        ((n : ℝ) + 1) : ℂ)) := by
    dsimp [a]
    rw [𝕄            𝓉.ne'           (by positivity), 𝕃           ]
    push_cast; ring
  unfold gammaFactor
  rw [hloga, 𝒶              ]
  ring

/-- Spectral vertical-line representation of `I_tn` on `Re z = 2` for `t < 0`. -/
theorem I_tn_eq_vertical_integral {t : ℝ} (ht : t < 0) (n : ℕ) (w : ℂ) :
    I_tn t n w =
      ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
        ∫ v : ℝ, gammaFactor (2 + I * (v : ℂ)) *
          𝒞           (-(2 + I * (v : ℂ)) * (𝒢        ((n : ℝ) + 1) : ℂ)) *
          𝒞           ((w - (2 + I * (v : ℂ))) ^ 2 / ((-t : ℝ) : ℂ)) := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  -- Step 1: Express exp(t * u² + (2w - 4) u) as a 1D Gaussian integral over v : ℝ
  have hgauss : ∀ u : ℝ,
      𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ)) =
      ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        ∫ v : ℝ, 𝒞           ((w - (2 + I * (v : ℂ))) ^ 2 / (τ : ℂ)) *
          𝒞           ((3 + 2 * I * (v : ℂ)) * (u : ℂ)) := by
    intro u
    have hb : (-(1 / (τ : ℂ))).re < 0 := by
      have : -(1 / (τ : ℂ)) = ((-1 / τ : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_re]; exact div_neg_of_neg_of_pos (by norm_num) hτ
    set c : ℂ := 2 * I * ((u : ℂ) - (w - 2) / (τ : ℂ))
    set d : ℂ := (w - 2) ^ 2 / (τ : ℂ) + 3 * (u : ℂ)
    have hrew : ∀ v : ℝ,
        𝒞           ((w - (2 + I * (v : ℂ))) ^ 2 / (τ : ℂ)) *
          𝒞           ((3 + 2 * I * (v : ℂ)) * (u : ℂ)) =
        𝒞           (-(1 / (τ : ℂ)) * (v : ℂ) ^ 2 + c * (v : ℂ) + d) := by
      intro v
      rw [← 𝒶              ]
      congr 1
      dsimp [c, d]
      have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
      field_simp
      linear_combination (v : ℂ) ^ 2 * 𝓬           
    simp_rw [hrew]
    rw [integral_cexp_quadratic hb c d]
    have hpi_b : ((Real.pi : ℂ) / -(-(1 / (τ : ℂ)))) ^ (1 / 2 : ℂ) =
        (𝒥         (Real.pi * τ) : ℂ) := by
      have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
      have hdiv : (Real.pi : ℂ) / -(-(1 / (τ : ℂ))) = ((Real.pi * τ : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [hdiv, 𝕽                , 𝕘                   (mul_pos 𝓉           hτ).le]
      push_cast; rfl
    rw [hpi_b]
    have hsqrt_ne : 𝒥         (Real.pi * τ) ≠ 0 := 𝔊.mpr                  (mul_pos 𝓉           hτ)
    have hcancel : ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) * (𝒥         (Real.pi * τ) : ℂ) = 1 := by
      rw [← ofReal_mul, one_div_mul_cancel hsqrt_ne, ofReal_one]
    rw [← mul_assoc, hcancel, one_mul]
    congr 1
    have hc2 : c ^ 2 = -4 * ((u : ℂ) - (w - 2) / (τ : ℂ)) ^ 2 := by
      dsimp [c]
      linear_combination 4 * ((u : ℂ) - (w - 2) / (τ : ℂ)) ^ 2 * 𝓬           
    rw [hc2]
    dsimp [d]
    have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
    have ht_eq : (t : ℂ) = -(τ : ℂ) := by dsimp [τ]; push_cast; ring
    rw [ht_eq]
    field_simp
    ring
  -- Step 2: Apply Fubini on ℝ × ℝ to (u, v)
  unfold I_tn
  simp_rw [hgauss, ← mul_assoc ((phiTerm n _ : ℂ)), mul_comm (phiTerm n _ : ℂ)
    ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ), mul_assoc ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ)]
  rw [𝒲                               ]
  congr 1
  simp_rw [← 𝒲                                (phiTerm n _ : ℂ)]
  have hint_u : Integrable (fun u : ℝ => |phiTerm n u| * 𝒜        (3 * u)) := by
    set N : ℝ := (n : ℝ) + 1
    set C₁ : ℝ := (2 * Real.pi ^ 2 * N ^ 4 + 3 * Real.pi * N ^ 2 + 40) * 𝒜        2
    have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
    refine Integrable.mono'
      (g := fun u : ℝ => if 0 ≤ u then C₁ * 𝒜        (-u) else C₁ * 𝒜        (3 * u))
      ?_ (Continuous.aestronglyMeasurable (by have := continuous_phiTerm n; fun_prop)) ?_
    · rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
      refine ⟨?_, ?_⟩
      · have h3 : IntegrableOn (fun u : ℝ => 𝒜        (3 * u)) (Iic 0) := by
          by_contra H
          have hval := integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 3) 0
          rw [integral_undef H] at hval
          norm_num at hval
        have h3' : IntegrableOn (fun u : ℝ => C₁ * 𝒜        (3 * u)) (Iio 0) :=
          (h3.mono_set Iio_subset_Iic_self).const_mul C₁
        exact h3'.congr_fun (fun u hu => by rw [if_neg (not_le.mpr hu)]) measurableSet_Iio
      · rw [integrableOn_Ici_iff_integrableOn_Ioi]
        have h1 : IntegrableOn (fun u : ℝ => 𝒜        (-u)) (Ioi 0) := by
          by_contra H
          have hval := integral_exp_neg_Ioi_zero
          rw [integral_undef H] at hval
          norm_num at hval
        have h1' : IntegrableOn (fun u : ℝ => C₁ * 𝒜        (-u)) (Ioi 0) := h1.const_mul C₁
        exact h1'.congr_fun (fun u hu => by rw [if_pos (le_of_lt hu)]) measurableSet_Ioi
    · filter_upwards with u
      rw [𝒻               , abs_mul, abs_abs, abs_of_pos (𝒦            _)]
      rcases le_or_gt 0 u with hu | hu
      · rw [if_pos hu]
        have hp := abs_phiTerm_le_of_nonneg hu n
        have hr1 : (𝒜        (-1 : ℝ)) ^ (n + 1) ≤ 1 :=
          pow_le_one₀ (𝒦            _).le (𝓅.mpr                   (by norm_num))
        have he4 : 16 * u - 8 ≤ 𝒜        (4 * u) := by
          have hq : 1 + 2 * u ≤ 𝒜        (2 * u) := by linarith [𝒷                   (2 * u)]
          have hq2 : (1 + 2 * u) ^ 2 ≤ (𝒜        (2 * u)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hq 2
          have hq3 : (𝒜        (2 * u)) ^ 2 = 𝒜        (4 * u) := by
            rw [← 𝓋               ]; congr 1; ring
          nlinarith [sq_nonneg (2 * u - 3)]
        have h40_le : 40 * 𝒜        2 ≤ C₁ := by
          dsimp [C₁]
          have : 0 ≤ (2 * Real.pi ^ 2 * N ^ 4 + 3 * Real.pi * N ^ 2) * 𝒜        2 := by positivity
          linarith
        calc |phiTerm n u| * 𝒜        (3 * u)
            ≤ (40 * 𝒜        (-(1 / 4) * 𝒜        (4 * u)) * 1) * 𝒜        (3 * u) := by
              gcongr; exact hp.trans (mul_le_mul_of_nonneg_left hr1 (by positivity))
          _ = 40 * 𝒜        (-(1 / 4) * 𝒜        (4 * u) + 3 * u) := by
              rw [mul_one, mul_assoc, ← 𝒬           ]
          _ ≤ 40 * 𝒜        (2 + (-u)) :=
              mul_le_mul_of_nonneg_left (𝒩.mpr               (by linarith)) (by positivity)
          _ = (40 * 𝒜        2) * 𝒜        (-u) := by rw [𝒬           , mul_assoc]
          _ ≤ C₁ * 𝒜        (-u) := by gcongr
      · rw [if_neg (not_le.mpr hu)]
        refine mul_le_mul_of_nonneg_right ?_ (𝒦            _).le
        unfold phiTerm
        rw [abs_mul, abs_of_pos (𝒦            _)]
        have hexp1 : 𝒜        (-Real.pi * N ^ 2 * 𝒜        (4 * u)) ≤ 1 := by
          apply 𝓅.mpr                  
          have : 0 ≤ Real.pi * N ^ 2 * 𝒜        (4 * u) := by positivity
          linarith
        have he9 : 𝒜        (9 * u) ≤ 1 := 𝓅.mpr                   (by linarith)
        have he5 : 𝒜        (5 * u) ≤ 1 := 𝓅.mpr                   (by linarith)
        have hc1 : 0 ≤ 2 * Real.pi ^ 2 * N ^ 4 := by positivity
        have hc2 : 0 ≤ 3 * Real.pi * N ^ 2 := by positivity
        have he2_ge1 : (1 : ℝ) ≤ 𝒜        2 := 𝓮               (by norm_num)
        have hsub : |2 * Real.pi ^ 2 * N ^ 4 * 𝒜        (9 * u) -
            3 * Real.pi * N ^ 2 * 𝒜        (5 * u)| ≤ C₁ := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          dsimp [C₁]
          nlinarith [mul_le_mul_of_nonneg_left he2_ge1 (by positivity :
            0 ≤ 2 * Real.pi ^ 2 * N ^ 4 + 3 * Real.pi * N ^ 2 + 40)]
        calc |2 * Real.pi ^ 2 * N ^ 4 * 𝒜        (9 * u) -
              3 * Real.pi * N ^ 2 * 𝒜        (5 * u)| *
              𝒜        (-Real.pi * N ^ 2 * 𝒜        (4 * u))
            ≤ C₁ * 1 := mul_le_mul hsub hexp1 (𝒦            _).le hC₁
          _ = C₁ := mul_one C₁
  have hint_v : Integrable (fun v : ℝ =>
      𝒞           ((w - (2 + I * (v : ℂ))) ^ 2 / (τ : ℂ))) := by
    have hb : (-(1 / (τ : ℂ))).re < 0 := by
      have : -(1 / (τ : ℂ)) = ((-1 / τ : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_re]; exact div_neg_of_neg_of_pos (by norm_num) hτ
    refine (integrable_cexp_quadratic' hb (-2 * I * (w - 2) / (τ : ℂ))
      ((w - 2) ^ 2 / (τ : ℂ))).congr (Eventually.of_forall fun v => ?_)
    dsimp only
    congr 1
    have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
    have hsq : (w - (2 + I * (v : ℂ))) ^ 2 =
        -(v : ℂ) ^ 2 - 2 * I * (w - 2) * (v : ℂ) + (w - 2) ^ 2 := by
      linear_combination (v : ℂ) ^ 2 * 𝓬           
    rw [hsq]
    field_simp
    ring
  have hprod_int : Integrable (𝔍                fun (u v : ℝ) =>
      (phiTerm n u : ℂ) * (𝒞           ((w - (2 + I * (v : ℂ))) ^ 2 / (τ : ℂ)) *
        𝒞           ((3 + 2 * I * (v : ℂ)) * (u : ℂ)))) := by
    refine Integrable.mono' (hint_u.smul_prod hint_v.norm)
      (Continuous.aestronglyMeasurable (by
        have := continuous_phiTerm n; unfold 𝔍               ; fun_prop)) ?_
    filter_upwards with p
    dsimp [𝔍               ]
    rw [norm_mul, norm_mul, 𝒯                , 𝒻               , 𝒵               , 𝒵               ]
    have hre : ((3 + 2 * I * (p.2 : ℂ)) * (p.1 : ℂ)).re = 3 * p.1 := by
      simp [add_mul, mul_assoc]
    rw [hre]
    exact le_of_eq (by ring)
  rw [𝕊                                    hprod_int]
  congr 1 with v
  have hexp_eq : ∀ u : ℝ,
      (phiTerm n u : ℂ) * (𝒞           ((w - (2 + I * (v : ℂ))) ^ 2 / (τ : ℂ)) *
        𝒞           ((3 + 2 * I * (v : ℂ)) * (u : ℂ))) =
      𝒞           ((w - (2 + I * (v : ℂ))) ^ 2 / (τ : ℂ)) *
        ((phiTerm n u : ℂ) * 𝒞           ((2 * (2 + I * (v : ℂ)) - 1) * (u : ℂ))) := by
    intro u
    have : (3 : ℂ) + 2 * I * (v : ℂ) = 2 * (2 + I * (v : ℂ)) - 1 := by ring
    rw [this]; ring
  simp_rw [hexp_eq, 𝒲                               ]
  rw [integral_phiTerm_mellin n (by simp : 0 < (2 + I * (v : ℂ)).re)]
  dsimp [τ]; ring

/-! ## Section 2: Complex Stirling Formula on `slitPlane` and `gammaFactor` Estimates -/

/-- Individual term of the Binet–Stirling remainder series. -/
def stirlingTerm (z : ℂ) (m : ℕ) : ℂ :=
  (z + (m : ℂ) + (1 / 2 : ℂ)) * 𝒪           (1 + 1 / (z + (m : ℂ))) - 1

/-- Binet–Stirling remainder `R(z) = ∑' m : ℕ, stirlingTerm z m`. -/
def stirlingRem (z : ℂ) : ℂ :=
  ∑' m : ℕ, stirlingTerm z m

/-- Complex Stirling right-hand side on `Complex.slitPlane`. -/
def stirlingFunC (z : ℂ) : ℂ :=
  (𝒥         (2 * Real.pi) : ℂ) *
    𝒞           ((z - (1 / 2 : ℂ)) * 𝒪           z - z + stirlingRem z)

lemma add_nat_mem_slitPlane {z : ℂ} (hz : z ∈ 𝒸                ) (m : ℕ) :
    z + (m : ℂ) ∈ 𝒸                 := by
  rw [𝒾                        ] at hz ⊢
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  rcases hz with hre | him
  · exact Or.inl (by linarith [𝒽               (α := ℝ) m])
  · exact Or.inr him

lemma one_add_inv_mem_slitPlane {w : ℂ} (hw : w ∈ 𝒸                ) :
    1 + 1 / w ∈ 𝒸                 := by
  rw [𝒾                        ] at hw ⊢
  have hw0 : w ≠ 0 := 𝓠                         hw
  have hnsq : 0 < 𝕟              w := 𝔫.mpr                  hw0
  rw [one_div, add_re, one_re, inv_re, add_im, one_im, inv_im, zero_add]
  rcases hw with hre | him
  · exact Or.inl (by positivity)
  · exact Or.inr (div_ne_zero (neg_ne_zero.mpr him) hnsq.ne')

lemma differentiableAt_stirlingTerm {z : ℂ} (hz : z ∈ 𝒸                ) (m : ℕ) :
    DifferentiableAt ℂ (fun w => stirlingTerm w m) z := by
  unfold stirlingTerm
  have hzm : z + (m : ℂ) ∈ 𝒸                 := add_nat_mem_slitPlane hz m
  have hzm0 : z + (m : ℂ) ≠ 0 := 𝓠                         hzm
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 + 1 / (w + (m : ℂ))) z :=
    differentiableAt_const _ |>.add (differentiableAt_const _ |>.div
      (differentiableAt_id.add (differentiableAt_const _)) hzm0)
  have hlog : DifferentiableAt ℂ (fun w : ℂ => 𝒪           (1 + 1 / (w + (m : ℂ)))) z :=
    DifferentiableAt.comp z (𝔖                            (one_add_inv_mem_slitPlane hzm)) h1
  exact (((differentiableAt_id.add (differentiableAt_const _)).add
    (differentiableAt_const _)).mul hlog).sub (differentiableAt_const _)

lemma logTaylor_three_eq (u : ℂ) : 𝔮                 3 u = u - u ^ 2 / 2 := by
  rw [𝓵                     , 𝓵                     , 𝓵                     ,
    𝕡                     ]
  simp only [Pi.add_apply, 𝓫            , div_zero, zero_add, 𝓱           , pow_one, div_one]
  ring

/-- Quadratic bound `‖(w + 1/2) Log(1 + 1/w) - 1‖ ≤ 2 / ‖w‖²` for `‖w‖ ≥ 2`. -/
lemma norm_stirlingSingle_le {w : ℂ} (hw : 2 ≤ ‖w‖) :
    ‖(w + (1 / 2 : ℂ)) * 𝒪           (1 + 1 / w) - 1‖ ≤ 2 / ‖w‖ ^ 2 := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  set u : ℂ := 1 / w
  have hu_norm : ‖u‖ = 1 / ‖w‖ := by simp [u]
  have hu_half : ‖u‖ ≤ 1 / 2 := by
    rw [hu_norm]; exact one_div_le_one_div_of_le two_pos hw
  have hu_lt1 : ‖u‖ < 1 := lt_of_le_of_lt hu_half (by norm_num)
  have htaylor := 𝔂                                 2 hu_lt1
  rw [logTaylor_three_eq] at htaylor
  have hinv_le : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hrem_le : ‖𝒪           (1 + u) - (u - u ^ 2 / 2)‖ ≤ (2 / 3 : ℝ) * ‖u‖ ^ 3 := by
    calc ‖𝒪           (1 + u) - (u - u ^ 2 / 2)‖
        ≤ ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ / 3 := by
          simpa [show (2 : ℝ) + 1 = 3 by norm_num] using htaylor
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by gcongr
      _ = (2 / 3 : ℝ) * ‖u‖ ^ 3 := by ring
  have halg : (w + (1 / 2 : ℂ)) * 𝒪           (1 + u) - 1 =
      (w + (1 / 2 : ℂ)) * (𝒪           (1 + u) - (u - u ^ 2 / 2)) - 1 / (4 * w ^ 2) := by
    have h1 : (w + (1 / 2 : ℂ)) * (u - u ^ 2 / 2) - 1 = -1 / (4 * w ^ 2) := by
      dsimp [u]; field_simp; ring
    linear_combination h1
  rw [halg]
  have hw12 : ‖w + (1 / 2 : ℂ)‖ ≤ (5 / 4 : ℝ) * ‖w‖ := by
    calc ‖w + (1 / 2 : ℂ)‖ ≤ ‖w‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ = ‖w‖ + 1 / 2 := by norm_num
      _ ≤ (5 / 4 : ℝ) * ‖w‖ := by linarith
  calc ‖(w + (1 / 2 : ℂ)) * (𝒪           (1 + u) - (u - u ^ 2 / 2)) - 1 / (4 * w ^ 2)‖
      ≤ ‖(w + (1 / 2 : ℂ)) * (𝒪           (1 + u) - (u - u ^ 2 / 2))‖ + ‖1 / (4 * w ^ 2)‖ :=
        norm_sub_le _ _
    _ = ‖w + (1 / 2 : ℂ)‖ * ‖𝒪           (1 + u) - (u - u ^ 2 / 2)‖ + 1 / (4 * ‖w‖ ^ 2) := by
        rw [norm_mul, norm_div, norm_one, norm_mul, 𝓁                 , norm_pow]
    _ ≤ ((5 / 4 : ℝ) * ‖w‖) * ((2 / 3 : ℝ) * ‖u‖ ^ 3) + 1 / (4 * ‖w‖ ^ 2) := by gcongr
    _ = (13 / 12 : ℝ) / ‖w‖ ^ 2 := by
        rw [hu_norm]; field_simp; ring
    _ ≤ 2 / ‖w‖ ^ 2 := by gcongr; norm_num

lemma norm_stirlingTerm_le {z : ℂ} {m : ℕ} (hzm : 2 ≤ ‖z + (m : ℂ)‖) :
    ‖stirlingTerm z m‖ ≤ 2 / ‖z + (m : ℂ)‖ ^ 2 :=
  norm_stirlingSingle_le hzm

lemma summableLocallyUniformlyOn_stirlingTerm :
    SummableLocallyUniformlyOn (fun m z => stirlingTerm z m) 𝒸                 := by
  refine SummableLocallyUniformlyOn.of_locally_bounded_eventually 𝓗                        ?_
  intro K _ hKc
  obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
  set M₀ : ℕ := 2 * 𝕍        (max B 0) + 4
  refine ⟨fun m : ℕ => 8 * (1 / (m : ℝ) ^ 2),
    (𝓒.mpr                             one_lt_two).mul_left 8, ?_⟩
  rw [𝓼                    ]
  filter_upwards [eventually_ge_atTop M₀] with m hm z hzK
  have hzB : ‖z‖ ≤ max B 0 :=
    (mem_closedBall_zero_iff.mp (hB hzK)).trans (le_max_left B 0)
  have hm_ge : 2 * max B 0 + 4 ≤ (m : ℝ) := by
    have hceil : max B 0 ≤ (𝕍        (max B 0) : ℝ) := Nat.le_ceil _
    have hm' : (M₀ : ℝ) ≤ (m : ℝ) := 𝔀.mpr           hm
    dsimp [M₀] at hm'; push_cast at hm'; linarith
  have hm_pos : (4 : ℝ) ≤ (m : ℝ) := by linarith [le_max_right B 0]
  have hzm_ge : (m : ℝ) / 2 ≤ ‖z + (m : ℂ)‖ := by
    have htri := norm_sub_norm_le (m : ℂ) (-z)
    rw [norm_neg, sub_neg_eq_add, 𝕙                   , add_comm] at htri
    linarith [le_max_right B 0]
  have hzm2 : 2 ≤ ‖z + (m : ℂ)‖ := by linarith
  calc ‖stirlingTerm z m‖
      ≤ 2 / ‖z + (m : ℂ)‖ ^ 2 := norm_stirlingTerm_le hzm2
    _ ≤ 2 / ((m : ℝ) / 2) ^ 2 := by gcongr
    _ = 8 * (1 / (m : ℝ) ^ 2) := by field_simp; ring

lemma differentiableOn_stirlingRem :
    DifferentiableOn ℂ stirlingRem 𝒸                 :=
  summableLocallyUniformlyOn_stirlingTerm.differentiableOn 𝓗                       
    (fun m _ hr => differentiableAt_stirlingTerm hr m)

lemma analyticOnNhd_stirlingFunC :
    AnalyticOnNhd ℂ stirlingFunC 𝒸                 := by
  refine DifferentiableOn.analyticOnNhd ?_ 𝓗                       
  intro z hz
  unfold stirlingFunC
  have hd_rem : DifferentiableAt ℂ stirlingRem z :=
    (differentiableOn_stirlingRem z hz).differentiableAt
      (𝓗.mem_nhds                        hz)
  have hd_log : DifferentiableAt ℂ 𝒪           z := 𝔖                            hz
  exact ((differentiableAt_const _).mul
    (((((differentiableAt_id.sub (differentiableAt_const _)).mul hd_log).sub
      differentiableAt_id).add hd_rem).cexp)).differentiableWithinAt

lemma analyticOnNhd_Gamma_slitPlane :
    AnalyticOnNhd ℂ 𝓌             𝒸                 := by
  refine DifferentiableOn.analyticOnNhd ?_ 𝓗                       
  intro z hz
  refine (𝕧                              z fun m hm => ?_).differentiableWithinAt
  rw [hm, 𝒾                        ] at hz
  simp only [neg_re, natCast_re, neg_im, natCast_im, neg_zero, ne_eq, not_true_eq_false,
    or_false] at hz
  linarith [𝒽               (α := ℝ) m]

/-- Sector bound `‖stirlingRem w‖ ≤ 36 / ‖w‖` when `8 ≤ ‖w‖` and `0 ≤ w.re ∨ ‖w‖ / 2 ≤ |w.im|`. -/
lemma norm_stirlingRem_le_of_sector {w : ℂ} (hw8 : 8 ≤ ‖w‖)
    (hsec : 0 ≤ w.re ∨ (1 / 2 : ℝ) * ‖w‖ ≤ |w.im|) :
    ‖stirlingRem w‖ ≤ 36 / ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have hwm_ge : ∀ m : ℕ, (1 / 4 : ℝ) * (‖w‖ + (m : ℝ)) ≤ ‖w + (m : ℂ)‖ := by
    intro m
    have hre_ge : -(7 / 8 : ℝ) * ‖w‖ ≤ w.re := by
      rcases hsec with hre | him
      · linarith
      · have hsq1 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [← 𝓲                        , 𝓺                   ]; ring
        have him2 : ((1 / 2 : ℝ) * ‖w‖) ^ 2 ≤ w.im ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) him 2
          rwa [sq_abs] at this
        have hre2 : w.re ^ 2 ≤ ((7 / 8 : ℝ) * ‖w‖) ^ 2 := by nlinarith
        linarith [(abs_le_of_sq_le_sq' hre2 (by positivity)).1]
    have hsq_wm : ((1 / 4 : ℝ) * (‖w‖ + (m : ℝ))) ^ 2 ≤ ‖w + (m : ℂ)‖ ^ 2 := by
      have hnorm_sq : ‖w + (m : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * w.re * (m : ℝ) + (m : ℝ) ^ 2 := by
        rw [← 𝓲                        , ← 𝓲                        , 𝓺                   ,
          𝓺                   ]
        simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
        ring
      rw [hnorm_sq]
      have hm_nonneg : 0 ≤ (m : ℝ) := 𝒽               m
      have hmul : -(7 / 4 : ℝ) * ‖w‖ * (m : ℝ) ≤ 2 * w.re * (m : ℝ) := by nlinarith
      nlinarith [sq_nonneg (‖w‖ - (m : ℝ))]
    exact (abs_le_of_sq_le_sq' hsq_wm (norm_nonneg _)).2
  have hterm_le : ∀ m : ℕ, ‖stirlingTerm w m‖ ≤ 32 / (‖w‖ + (m : ℝ)) ^ 2 := by
    intro m
    have h1 := hwm_ge m
    have h2 : 2 ≤ ‖w + (m : ℂ)‖ := by linarith [𝒽               (α := ℝ) m]
    calc ‖stirlingTerm w m‖ ≤ 2 / ‖w + (m : ℂ)‖ ^ 2 := norm_stirlingTerm_le h2
      _ ≤ 2 / ((1 / 4 : ℝ) * (‖w‖ + (m : ℝ))) ^ 2 := by gcongr
      _ = 32 / (‖w‖ + (m : ℝ)) ^ 2 := by field_simp; ring
  -- Bound ∑' m, 32 / (‖w‖ + m)^2 by telescoping: m = 0 term + ∑_{m ≥ 0} 32 / ((‖w‖ + m)(‖w‖ + m + 1))
  have htel : HasSum (fun k : ℕ => 32 * (1 / (‖w‖ + (k : ℝ)) - 1 / (‖w‖ + ((k + 1 : ℕ) : ℝ))))
      (32 / ‖w‖) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hsum_eq : ∀ N : ℕ,
          (∑ k ∈ 𝓆            N, 32 * (1 / (‖w‖ + (k : ℝ)) - 1 / (‖w‖ + ((k + 1 : ℕ) : ℝ)))) =
          32 * (1 / ‖w‖ - 1 / (‖w‖ + (N : ℝ))) := by
        intro N
        rw [← 𝔴             ]
        congr 1
        have := 𝕱                     (fun k : ℕ => 1 / (‖w‖ + (k : ℝ))) N
        simpa using this
      simp_rw [hsum_eq]
      have htend : Tendsto (fun N : ℕ => 1 / (‖w‖ + (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left _ ‖w‖ tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.sub htend).const_mul 32
    · refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_nat_add_iff 1).mpr (𝓒.mpr                             one_lt_two) |>.mul_left 32)
      have hk_pos : 0 < ‖w‖ + (k : ℝ) := by positivity
      have hk1_pos : 0 < ‖w‖ + ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiff_nonneg : 0 ≤ 1 / (‖w‖ + (k : ℝ)) - 1 / (‖w‖ + ((k + 1 : ℕ) : ℝ)) := by
        apply sub_nonneg.mpr
        gcongr
        linarith
      rw [𝒰                   (mul_nonneg (by norm_num) hdiff_nonneg)]
      gcongr 32 * ?_
      have hcomb : 1 / (‖w‖ + (k : ℝ)) - 1 / (‖w‖ + ((k + 1 : ℕ) : ℝ)) =
          1 / ((‖w‖ + (k : ℝ)) * (‖w‖ + ((k + 1 : ℕ) : ℝ))) := by
        push_cast; field_simp; ring
      rw [hcomb]
      push_cast
      gcongr
      have h1 : (k : ℝ) + 1 ≤ ‖w‖ + (k : ℝ) := by linarith
      have h2 : (k : ℝ) + 1 ≤ ‖w‖ + ((k : ℝ) + 1) := by linarith
      calc ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 1) := sq _
        _ ≤ (‖w‖ + (k : ℝ)) * (‖w‖ + ((k : ℝ) + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have hmajor_succ : Summable (fun k : ℕ => 32 / (‖w‖ + ((k + 1 : ℕ) : ℝ)) ^ 2) := by
    refine .of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) htel.summable
    have hcomb : 32 * (1 / (‖w‖ + (k : ℝ)) - 1 / (‖w‖ + ((k + 1 : ℕ) : ℝ))) =
        32 / ((‖w‖ + (k : ℝ)) * (‖w‖ + ((k + 1 : ℕ) : ℝ))) := by
      push_cast; field_simp; ring
    rw [hcomb]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
  have hmajor : Summable (fun m : ℕ => 32 / (‖w‖ + (m : ℝ)) ^ 2) :=
    (summable_nat_add_iff 1).mp hmajor_succ
  have hnorm_sum : Summable (fun m : ℕ => ‖stirlingTerm w m‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmajor
  unfold stirlingRem
  calc ‖∑' m : ℕ, stirlingTerm w m‖
      ≤ ∑' m : ℕ, ‖stirlingTerm w m‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, 32 / (‖w‖ + (m : ℝ)) ^ 2 := hnorm_sum.tsum_mono hmajor hterm_le
    _ = 32 / (‖w‖ + (0 : ℕ)) ^ 2 + ∑' k : ℕ, 32 / (‖w‖ + ((k + 1 : ℕ) : ℝ)) ^ 2 :=
        hmajor.tsum_eq_zero_add
    _ ≤ 32 / ‖w‖ ^ 2 + ∑' k : ℕ, 32 * (1 / (‖w‖ + (k : ℝ)) - 1 / (‖w‖ + ((k + 1 : ℕ) : ℝ))) := by
        rw [𝓫            , add_zero]
        refine add_le_add le_rfl (hmajor_succ.tsum_mono htel.summable fun k => ?_)
        have hcomb : 32 * (1 / (‖w‖ + (k : ℝ)) - 1 / (‖w‖ + ((k + 1 : ℕ) : ℝ))) =
            32 / ((‖w‖ + (k : ℝ)) * (‖w‖ + ((k + 1 : ℕ) : ℝ))) := by
          push_cast; field_simp; ring
        rw [hcomb]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
    _ = 32 / ‖w‖ ^ 2 + 32 / ‖w‖ := by rw [htel.tsum_eq]
    _ ≤ 4 / ‖w‖ + 32 / ‖w‖ := by
        refine add_le_add ?_ le_rfl
        rw [div_le_div_iff₀ (by positivity) hw_pos]
        nlinarith
    _ = 36 / ‖w‖ := by ring

/-! ### Real Bohr–Mollerup Identification of `stirlingFunC` with `Complex.Gamma` -/

/-- Real Binet–Stirling term for `x > 0`. -/
def stirlingTermR (x : ℝ) (m : ℕ) : ℝ :=
  (x + (m : ℝ) + 1 / 2) * 𝒢        (1 + 1 / (x + (m : ℝ))) - 1

/-- Real Binet–Stirling remainder. -/
def stirlingRemR (x : ℝ) : ℝ :=
  ∑' m : ℕ, stirlingTermR x m

/-- Real log-Stirling function. -/
def logStirlingR (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * 𝒢        (2 * Real.pi) + (x - 1 / 2) * 𝒢        x - x + stirlingRemR x

/-- Real Stirling function `exp(logStirlingR x)`. -/
def stirlingFunR (x : ℝ) : ℝ :=
  𝒜        (logStirlingR x)

lemma ofReal_stirlingTermR {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (stirlingTermR x m : ℂ) = stirlingTerm (x : ℂ) m := by
  unfold stirlingTermR stirlingTerm
  have hxm : 0 < x + (m : ℝ) := by positivity
  have harg : 0 < 1 + 1 / (x + (m : ℝ)) := by positivity
  rw [ofReal_sub, ofReal_one, ofReal_mul, 𝔁                  harg.le]
  push_cast
  rfl

lemma summable_stirlingTermR {x : ℝ} (hx : 0 < x) :
    Summable (fun m : ℕ => stirlingTermR x m) := by
  have hx_slit : (x : ℂ) ∈ 𝒸                 :=
    𝒾.mpr                         (Or.inl (by simpa using hx))
  have hsumC : Summable (fun m : ℕ => stirlingTerm (x : ℂ) m) :=
    summableLocallyUniformlyOn_stirlingTerm.summable hx_slit
  rw [← 𝕐                      ]
  exact hsumC.congr fun m => (ofReal_stirlingTermR hx m).symm

lemma ofReal_stirlingFunR {x : ℝ} (hx : 0 < x) :
    (stirlingFunR x : ℂ) = stirlingFunC (x : ℂ) := by
  unfold stirlingFunR logStirlingR stirlingFunC stirlingRem stirlingRemR
  rw [ofReal_exp]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsqrt : (𝒥         (2 * Real.pi) : ℂ) =
      𝒞           (((1 / 2 : ℝ) * 𝒢        (2 * Real.pi) : ℝ)) := by
    rw [← ofReal_exp, ← 𝓊            (𝔃.mpr             h2pi), 𝔅             h2pi.le]
    congr 2; ring
  rw [hsqrt, ← 𝒶              ]
  congr 1
  have hrem : (∑' m : ℕ, (stirlingTermR x m : ℂ)) = ∑' m : ℕ, stirlingTerm (x : ℂ) m :=
    tsum_congr fun m => ofReal_stirlingTermR hx m
  push_cast
  rw [hrem, 𝔁                  hx.le]
  ring

lemma stirlingRemR_eq_add_one {x : ℝ} (hx : 0 < x) :
    stirlingRemR x = stirlingTermR x 0 + stirlingRemR (x + 1) := by
  unfold stirlingRemR
  rw [(summable_stirlingTermR hx).tsum_eq_zero_add]
  congr 1
  refine tsum_congr fun m => ?_
  unfold stirlingTermR
  push_cast
  ring_nf

lemma logStirlingR_add_one {x : ℝ} (hx : 0 < x) :
    logStirlingR (x + 1) = logStirlingR x + 𝒢        x := by
  unfold logStirlingR
  rw [stirlingRemR_eq_add_one hx]
  unfold stirlingTermR
  simp only [𝓫            , add_zero]
  have h1x : 1 + 1 / x = (x + 1) / x := by field_simp
  have hx1 : 0 < x + 1 := by linarith
  rw [h1x, 𝔦            hx1.ne' hx.ne']
  ring

lemma stirlingFunR_add_one {x : ℝ} (hx : 0 < x) :
    stirlingFunR (x + 1) = x * stirlingFunR x := by
  unfold stirlingFunR
  rw [logStirlingR_add_one hx, 𝒬           , 𝓊            hx, mul_comm]

lemma convexOn_stirlingBaseR :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => (x - 1 / 2) * 𝒢        x - x) := by
  have hd1 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y => (y - 1 / 2) * 𝒢        y - y) (𝒢        x - 1 / (2 * x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have hlog := 𝓙                   hx0
    have hmul := ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).mul hlog
    exact (hmul.sub (hasDerivAt_id x)).congr_deriv (by dsimp; field_simp; ring)
  have hd2 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y => 𝒢        y - 1 / (2 * y)) (1 / x + 1 / (2 * x ^ 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have hlog := 𝓙                   hx0
    have hinv : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y⁻¹) ((1 / 2 : ℝ) * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx0).const_mul (1 / 2 : ℝ)
    exact ((hlog.sub hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by dsimp; ring)).congr_deriv (by field_simp; ring)
  refine (strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_).convexOn
  · exact fun x hx => (hd1 x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [𝔜                    , 𝔟                   , 𝔥                  ]
    have hderiv_eq : EqOn (deriv (fun y => (y - 1 / 2) * 𝒢        y - y))
        (fun y => 𝒢        y - 1 / (2 * y)) (Ioi 0) := fun y hy => (hd1 y hy).deriv
    have hderiv2 : HasDerivAt (deriv (fun y => (y - 1 / 2) * 𝒢        y - y))
        (1 / x + 1 / (2 * x ^ 2)) x :=
      (hd2 x hx).congr_of_eventuallyEq (𝓜                          (isOpen_Ioi.mem_nhds hx) hderiv_eq)
    rw [hderiv2.deriv]
    have hx_pos : 0 < x := mem_Ioi.mp hx
    positivity

lemma convexOn_stirlingTermR (m : ℕ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => stirlingTermR x m) := by
  have hd1 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y => stirlingTermR y m)
        (𝒢        (x + (m : ℝ) + 1) - 𝒢        (x + (m : ℝ)) -
          1 / (2 * (x + (m : ℝ))) - 1 / (2 * (x + (m : ℝ) + 1))) x := by
    intro x hx
    have hxm : 0 < x + (m : ℝ) := add_pos_of_pos_of_nonneg hx (𝒽               m)
    have hxm1 : 0 < x + (m : ℝ) + 1 := by linarith
    have heq : EqOn (fun y : ℝ => (y + (m : ℝ) + 1 / 2) *
        (𝒢        (y + (m : ℝ) + 1) - 𝒢        (y + (m : ℝ))) - 1)
        (fun y : ℝ => stirlingTermR y m) (Ioi 0) := by
      intro y hy
      unfold stirlingTermR
      have hym : 0 < y + (m : ℝ) := add_pos_of_pos_of_nonneg hy (𝒽               m)
      have hym1 : 0 < y + (m : ℝ) + 1 := by linarith
      have h1 : 1 + 1 / (y + (m : ℝ)) = (y + (m : ℝ) + 1) / (y + (m : ℝ)) := by
        field_simp
      dsimp
      rw [h1, 𝔦            hym1.ne' hym.ne']
    have hlin : HasDerivAt (fun y : ℝ => y + (m : ℝ)) 1 x := by
      simpa using (hasDerivAt_id x).add_const (m : ℝ)
    have hlin1 : HasDerivAt (fun y : ℝ => y + (m : ℝ) + 1) 1 x := by
      simpa using hlin.add_const (1 : ℝ)
    have hlin12 : HasDerivAt (fun y : ℝ => y + (m : ℝ) + 1 / 2) 1 x := by
      simpa using hlin.add_const (1 / 2 : ℝ)
    have hlog1 : HasDerivAt (fun y : ℝ => 𝒢        (y + (m : ℝ) + 1))
        ((x + (m : ℝ) + 1)⁻¹ * 1) x :=
      HasDerivAt.comp x (𝓙                   hxm1.ne') hlin1
    have hlog0 : HasDerivAt (fun y : ℝ => 𝒢        (y + (m : ℝ)))
        ((x + (m : ℝ))⁻¹ * 1) x :=
      HasDerivAt.comp x (𝓙                   hxm.ne') hlin
    have hprod := (hlin12.mul (hlog1.sub hlog0)).sub_const 1
    refine (hprod.congr_of_eventuallyEq
      (𝓜                          (isOpen_Ioi.mem_nhds hx) heq.symm)).congr_deriv ?_
    have hne0 : x + (m : ℝ) ≠ 0 := hxm.ne'
    have hne1 : x + (m : ℝ) + 1 ≠ 0 := hxm1.ne'
    dsimp
    field_simp
    ring
  have hd2 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y => 𝒢        (y + (m : ℝ) + 1) - 𝒢        (y + (m : ℝ)) -
        1 / (2 * (y + (m : ℝ))) - 1 / (2 * (y + (m : ℝ) + 1)))
        (1 / (2 * (x + (m : ℝ)) ^ 2 * (x + (m : ℝ) + 1) ^ 2)) x := by
    intro x hx
    have hxm : 0 < x + (m : ℝ) := add_pos_of_pos_of_nonneg hx (𝒽               m)
    have hxm1 : 0 < x + (m : ℝ) + 1 := by linarith
    have hlin : HasDerivAt (fun y : ℝ => y + (m : ℝ)) 1 x := by
      simpa using (hasDerivAt_id x).add_const (m : ℝ)
    have hlin1 : HasDerivAt (fun y : ℝ => y + (m : ℝ) + 1) 1 x := by
      simpa using hlin.add_const (1 : ℝ)
    have hlog1 : HasDerivAt (fun y : ℝ => 𝒢        (y + (m : ℝ) + 1))
        ((x + (m : ℝ) + 1)⁻¹ * 1) x :=
      HasDerivAt.comp x (𝓙                   hxm1.ne') hlin1
    have hlog0 : HasDerivAt (fun y : ℝ => 𝒢        (y + (m : ℝ)))
        ((x + (m : ℝ))⁻¹ * 1) x :=
      HasDerivAt.comp x (𝓙                   hxm.ne') hlin
    have hinv0 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (y + (m : ℝ))⁻¹)
        ((1 / 2 : ℝ) * (-((x + (m : ℝ)) ^ 2)⁻¹ * 1)) x :=
      ((hasDerivAt_inv hxm.ne').comp x hlin).const_mul (1 / 2 : ℝ)
    have hinv1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (y + (m : ℝ) + 1)⁻¹)
        ((1 / 2 : ℝ) * (-((x + (m : ℝ) + 1) ^ 2)⁻¹ * 1)) x :=
      ((hasDerivAt_inv hxm1.ne').comp x hlin1).const_mul (1 / 2 : ℝ)
    refine ((((hlog1.sub hlog0).sub hinv0).sub hinv1).congr_of_eventuallyEq
      (𝓜                          (isOpen_Ioi.mem_nhds hx) fun y hy => ?_)).congr_deriv ?_
    · have hym : 0 < y + (m : ℝ) := add_pos_of_pos_of_nonneg hy (𝒽               m)
      have hym1 : 0 < y + (m : ℝ) + 1 := by linarith
      have hy0 : y + (m : ℝ) ≠ 0 := hym.ne'
      have hy1 : y + (m : ℝ) + 1 ≠ 0 := hym1.ne'
      dsimp
      field_simp
    · have hne0 : x + (m : ℝ) ≠ 0 := hxm.ne'
      have hne1 : x + (m : ℝ) + 1 ≠ 0 := hxm1.ne'
      field_simp
      ring
  refine (strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_).convexOn
  · exact fun x hx => (hd1 x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [𝔜                    , 𝔟                   , 𝔥                  ]
    have hderiv_eq : EqOn (deriv (fun y => stirlingTermR y m))
        (fun y => 𝒢        (y + (m : ℝ) + 1) - 𝒢        (y + (m : ℝ)) -
          1 / (2 * (y + (m : ℝ))) - 1 / (2 * (y + (m : ℝ) + 1))) (Ioi 0) :=
      fun y hy => (hd1 y hy).deriv
    have hderiv2 := (hd2 x hx).congr_of_eventuallyEq
      (𝓜                          (isOpen_Ioi.mem_nhds hx) hderiv_eq)
    rw [hderiv2.deriv]
    have hxm : 0 < x + (m : ℝ) := add_pos_of_pos_of_nonneg hx (𝒽               m)
    positivity

lemma convexOn_stirlingRemR : ConvexOn ℝ (Ioi (0 : ℝ)) stirlingRemR := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  unfold stirlingRemR
  have hsx := summable_stirlingTermR hx
  have hsy := summable_stirlingTermR hy
  have hsxy := summable_stirlingTermR hxy
  simp only [smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsx.mul_left a).tsum_add (hsy.mul_left b)]
  exact hsxy.tsum_mono ((hsx.mul_left a).add (hsy.mul_left b)) fun m =>
    (convexOn_stirlingTermR m).2 hx hy ha hb hab

lemma convexOn_logStirlingR : ConvexOn ℝ (Ioi (0 : ℝ)) logStirlingR := by
  have heq : logStirlingR = fun x =>
      ((x - 1 / 2) * 𝒢        x - x + stirlingRemR x) + (1 / 2 : ℝ) * 𝒢        (2 * Real.pi) := by
    ext x; unfold logStirlingR; ring
  rw [heq]
  exact (convexOn_stirlingBaseR.add convexOn_stirlingRemR).add_const _

lemma stirlingFunR_eq_Gamma {x : ℝ} (hx : 0 < x) : stirlingFunR x = 𝔉          x := by
  set c := stirlingFunR 1
  have hc_pos : 0 < c := by unfold c stirlingFunR; positivity
  set f : ℝ → ℝ := fun y => stirlingFunR y / c
  have hf_pos : ∀ {y : ℝ}, 0 < y → 0 < f y := fun _ => div_pos (𝒦            _) hc_pos
  have hlog_f : EqOn (𝒢        ∘ f) (fun y => logStirlingR y + (-𝒢        c)) (Ioi 0) := by
    intro y _
    dsimp [f, stirlingFunR]
    rw [𝔦            (𝒦            _).ne' hc_pos.ne', 𝓢           , sub_eq_add_neg]
  have hf_conv : ConvexOn ℝ (Ioi 0) (𝒢        ∘ f) :=
    (convexOn_logStirlingR.add_const (-𝒢        c)).congr hlog_f.symm
  have hf_feq : ∀ {y : ℝ}, 0 < y → f (y + 1) = y * f y := by
    intro y hy
    dsimp [f]
    rw [stirlingFunR_add_one hy, mul_div_assoc]
  have hf_one : f 1 = 1 := div_self hc_pos.ne'
  have hBM := 𝖈                           hf_conv hf_feq hf_pos hf_one
  have hrem_tendsto : Tendsto (fun n : ℕ => stirlingRemR ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_const_nhds (x := (36 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 8] with n hn
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hcast_rem : (stirlingRemR ((n : ℝ) + 1) : ℂ) = stirlingRem (((n : ℝ) + 1 : ℝ) : ℂ) := by
      unfold stirlingRemR stirlingRem
      rw [𝔩                  ]
      exact tsum_congr fun m => ofReal_stirlingTermR hn1_pos m
    have hnorm_eq : ‖stirlingRemR ((n : ℝ) + 1)‖ = ‖stirlingRem (((n : ℝ) + 1 : ℝ) : ℂ)‖ := by
      rw [← 𝒯                , hcast_rem]
    have hnorm_w : ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ = (n : ℝ) + 1 := by
      rw [𝒯                , 𝒰                   hn1_pos.le]
    have hw8 : (8 : ℝ) ≤ ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ := by
      rw [hnorm_w]
      have : (8 : ℝ) ≤ (n : ℝ) := 𝔀.mpr           hn
      linarith
    have hsec : 0 ≤ (((n : ℝ) + 1 : ℝ) : ℂ).re ∨
        (1 / 2 : ℝ) * ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ ≤ |(((n : ℝ) + 1 : ℝ) : ℂ).im| :=
      Or.inl (by simp; positivity)
    rw [hnorm_eq]
    exact (norm_stirlingRem_le_of_sector hw8 hsec).trans_eq (by rw [hnorm_w])
  have hratio : ∀ m : ℕ,
      c = 𝒜        (stirlingRemR ((m : ℝ) + 1)) *
        (𝒥         Real.pi / Stirling.stirlingSeq (m + 1)) := by
    intro m
    set k : ℕ := m + 1
    have hk_pos : 0 < (k : ℝ) := by dsimp [k]; positivity
    have hBM_k : stirlingFunR (k : ℝ) / c = 𝔉          (k : ℝ) := hBM hk_pos
    have hGk : (k : ℝ) * 𝔉          (k : ℝ) = (𝔤             k : ℝ) := by
      rw [← 𝖏                  hk_pos.ne', 𝖎                          ]
    have hSk : (k : ℝ) * stirlingFunR (k : ℝ) =
        𝒜        (stirlingRemR (k : ℝ)) * 𝒥         Real.pi *
          (𝒥         (2 * (k : ℝ)) * ((k : ℝ) / 𝒜        1) ^ k) := by
      unfold stirlingFunR logStirlingR
      have hpi2 : 0 < 2 * Real.pi := by positivity
      have hexp_k : (k : ℝ) = 𝒜        (𝒢        (k : ℝ)) := (𝓊            hk_pos).symm
      have hpow_k : ((k : ℝ) / 𝒜        1) ^ k = 𝒜        ((k : ℝ) * 𝒢        (k : ℝ) - (k : ℝ)) := by
        rw [div_pow, ← 𝓊            (pow_pos hk_pos k), 𝕃           , 𝖆               ]
        rw [← 𝔧           ]
      have hsqrt_2k : 𝒥         Real.pi * 𝒥         (2 * (k : ℝ)) =
          𝒜        ((1 / 2 : ℝ) * 𝒢        (2 * Real.pi) + (1 / 2 : ℝ) * 𝒢        (k : ℝ)) := by
        rw [← 𝔾             𝓉.le          , show Real.pi * (2 * (k : ℝ)) = (2 * Real.pi) * (k : ℝ) by ring,
          𝔾             hpi2.le, ← 𝓊            (𝔃.mpr             hpi2),
          ← 𝓊            (𝔃.mpr             hk_pos), 𝔅             hpi2.le,
          𝔅             hk_pos.le, ← 𝒬           ]
        congr 1; ring
      calc (k : ℝ) * 𝒜        ((1 / 2 : ℝ) * 𝒢        (2 * Real.pi) +
              ((k : ℝ) - 1 / 2) * 𝒢        (k : ℝ) - (k : ℝ) + stirlingRemR (k : ℝ))
          = 𝒜        (𝒢        (k : ℝ)) * 𝒜        ((1 / 2 : ℝ) * 𝒢        (2 * Real.pi) +
              ((k : ℝ) - 1 / 2) * 𝒢        (k : ℝ) - (k : ℝ) + stirlingRemR (k : ℝ)) := by
              rw [← hexp_k]
        _ = 𝒜        (stirlingRemR (k : ℝ)) *
            𝒜        ((1 / 2 : ℝ) * 𝒢        (2 * Real.pi) + (1 / 2 : ℝ) * 𝒢        (k : ℝ)) *
            𝒜        ((k : ℝ) * 𝒢        (k : ℝ) - (k : ℝ)) := by
              rw [← 𝒬           , ← 𝒬           , ← 𝒬           ]; congr 1; ring
        _ = 𝒜        (stirlingRemR (k : ℝ)) * 𝒥         Real.pi *
            (𝒥         (2 * (k : ℝ)) * ((k : ℝ) / 𝒜        1) ^ k) := by
              rw [← hsqrt_2k, ← hpow_k]; ring
    have hfact_ne : (𝔤             k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    unfold Stirling.stirlingSeq
    have hk_eq : (m : ℝ) + 1 = (k : ℝ) := by dsimp [k]; push_cast; rfl
    change c = 𝒜        (stirlingRemR ((m : ℝ) + 1)) *
      (𝒥         Real.pi / ((𝔤             k : ℝ) /
        (𝒥         (2 * (k : ℝ)) * ((k : ℝ) / 𝒜        1) ^ k)))
    rw [hk_eq, ← hGk]
    have h1 : (k : ℝ) * stirlingFunR (k : ℝ) = c * ((k : ℝ) * 𝔉          (k : ℝ)) := by
      have := congr_arg ((k : ℝ) * ·) hBM_k
      rw [← this]; field_simp
    have hG_ne : (k : ℝ) * 𝔉          (k : ℝ) ≠ 0 := by rw [hGk]; exact hfact_ne
    rw [div_div_eq_mul_div, ← mul_div_assoc, ← mul_assoc, ← hSk, h1,
      mul_div_cancel_right₀ c hG_ne]
  have hc_tendsto : Tendsto (fun m : ℕ =>
      𝒜        (stirlingRemR ((m : ℝ) + 1)) *
        (𝒥         Real.pi / Stirling.stirlingSeq (m + 1))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 𝒜        (stirlingRemR ((m : ℝ) + 1))) atTop (𝓝 1) := by
      have hc := (𝖌.tendsto                   0).comp hrem_tendsto
      rw [𝔇            ] at hc
      exact hc
    have h2 : Tendsto (fun m : ℕ => 𝒥         Real.pi / Stirling.stirlingSeq (m + 1)) atTop (𝓝 1) := by
      have hpi_ne : 𝒥         Real.pi ≠ 0 := 𝔊.mpr                  𝓉          
      rw [← div_self hpi_ne]
      exact tendsto_const_nhds.div
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)) hpi_ne
    simpa using h1.mul h2
  have hc_eq1 : c = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun m => hratio m) hc_tendsto
  have := hBM hx
  dsimp [f] at this
  rwa [hc_eq1, div_one] at this

/-- **Complex Stirling Formula on `Complex.slitPlane`**. -/
theorem Gamma_eq_stirlingFunC {z : ℂ} (hz : z ∈ 𝒸                ) :
    𝓌             z = stirlingFunC z := by
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), 𝓌             w = stirlingFunC w := by
    rw [𝕺                               ]
    refine ⟨fun n : ℕ => (1 : ℂ) + 1 / ((n : ℂ) + 2), ?_, fun n => ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have hr : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
        have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝 0) := by
          have hc : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
            (𝕫.tendsto                         0).comp hr
          simpa using hc
        simpa using tendsto_const_nhds.add h0
      · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, one_div, inv_eq_zero]
        exact_mod_cast (by positivity : ((n : ℝ) + 2) ≠ 0)
    · dsimp only
      set x : ℝ := 1 + 1 / ((n : ℝ) + 2)
      have hx : 0 < x := by dsimp [x]; positivity
      have hcast : (1 : ℂ) + 1 / ((n : ℂ) + 2) = (x : ℂ) := by dsimp [x]; push_cast; rfl
      rw [hcast, 𝕯                   , ← ofReal_stirlingFunR hx, stirlingFunR_eq_Gamma hx]
  exact analyticOnNhd_Gamma_slitPlane.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_stirlingFunC
    (𝕒.isPathConnected                                𝔛                        ).isConnected.isPreconnected
    𝔛                         hfreq hz

/-! ### Four `gammaFactor` Estimates Needed for Steepest Descent -/

/-- Bound `‖gammaFactor (2 + i v)‖ ≤ 4 + v²` on the vertical line `Re z = 2`. -/
lemma norm_gammaFactor_two_add_I (v : ℝ) :
    ‖gammaFactor (2 + I * (v : ℂ))‖ ≤ 4 + v ^ 2 := by
  unfold gammaFactor
  have hre1 : 0 < ((2 + I * (v : ℂ)) / 2).re := by simp
  have hG_le1 : ‖𝓌             ((2 + I * (v : ℂ)) / 2)‖ ≤ 1 := by
    rw [𝓳                         hre1, 𝓷                    ]
    calc ‖∫ x in Ioi (0 : ℝ), ((𝒜        (-x) : ℝ) : ℂ) * (x : ℂ) ^ ((2 + I * (v : ℂ)) / 2 - 1)‖
        ≤ ∫ x in Ioi (0 : ℝ), ‖((𝒜        (-x) : ℝ) : ℂ) * (x : ℂ) ^ ((2 + I * (v : ℂ)) / 2 - 1)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x in Ioi (0 : ℝ), 𝒜        (-x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
          rw [norm_mul, 𝒯                , 𝒰                   (𝒦            _).le,
            𝕞                                   hx]
          have : ((2 + I * (v : ℂ)) / 2 - 1).re = 0 := by simp
          rw [this, 𝕿             , mul_one]
      _ = 1 := integral_exp_neg_Ioi_zero
  have hexp_le1 : ‖𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * (2 + I * (v : ℂ)))‖ ≤ 1 := by
    rw [𝒵               ]
    apply 𝓅.mpr                  
    have hlogpi : 0 < 𝒢        Real.pi := 𝓩            (by linarith [𝓑               ])
    have hre : (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * (2 + I * (v : ℂ))).re =
        -𝒢        Real.pi := by simp; ring
    linarith
  have hz1 : ‖(2 : ℂ) + I * (v : ℂ)‖ ≤ 2 + |v| := by
    refine (norm_add_le _ _).trans ?_
    simp [𝒯                ]
  have hz2 : ‖(2 : ℂ) + I * (v : ℂ) - 1‖ ≤ 1 + |v| := by
    rw [show (2 : ℂ) + I * (v : ℂ) - 1 = 1 + I * (v : ℂ) by ring]
    refine (norm_add_le _ _).trans ?_
    simp [𝒯                ]
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have h18 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  rw [h18]
  have hprod1 : 1 / 8 * ‖(2 : ℂ) + I * (v : ℂ)‖ * ‖(2 : ℂ) + I * (v : ℂ) - 1‖ ≤
      1 / 8 * (2 + |v|) * (1 + |v|) := by gcongr
  have hprod2 : (1 / 8 * ‖(2 : ℂ) + I * (v : ℂ)‖ * ‖(2 : ℂ) + I * (v : ℂ) - 1‖) *
      ‖𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * (2 + I * (v : ℂ)))‖ *
      ‖𝓌             ((2 + I * (v : ℂ)) / 2)‖ ≤
      (1 / 8 * (2 + |v|) * (1 + |v|)) * 1 * 1 := by gcongr
  have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
  nlinarith [sq_nonneg (|v| - 3 / 2)]

/-- Argument bounds `π / 4 ≤ arg w ≤ 3 * π / 4` when `0 < w.im` and `|w.re| ≤ w.im`. -/
lemma arg_mem_Icc_of_abs_re_le_im {w : ℂ} (him : 0 < w.im) (hre : |w.re| ≤ w.im) :
    Real.pi / 4 ≤ 𝓀           w ∧ 𝓀           w ≤ 3 * Real.pi / 4 := by
  have hw0 : w ≠ 0 := by intro h; rw [h, zero_im] at him; linarith
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have harg_nonneg : 0 ≤ 𝓀           w := 𝕭.mpr                      him.le
  have harg_le_pi : 𝓀           w ≤ Real.pi := 𝔯                 w
  have hcos : ‖w‖ * 𝓾        (𝓀           w) = w.re := 𝕛                        w
  have hsin : ‖w‖ * 𝓽        (𝓀           w) = w.im := 𝕚                        w
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have hsin_lt : 𝓽        (𝓀           w) < 𝓽        (Real.pi / 4) :=
      𝓿                                      (by linarith [𝓉          ]) (by linarith [𝓉          ]) hlt
    have hcos_gt : 𝓾        (Real.pi / 4) < 𝓾        (𝓀           w) :=
      𝔏                                  harg_nonneg (by linarith [𝓉          ]) hlt
    rw [𝔬                   ] at hsin_lt
    rw [𝔭                   ] at hcos_gt
    have : w.im < w.re := by nlinarith [lt_trans hsin_lt hcos_gt]
    linarith [le_abs_self w.re]
  · by_contra hgt
    rw [not_le] at hgt
    set θ := Real.pi - 𝓀           w
    have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; linarith
    have hθ_lt : θ < Real.pi / 4 := by dsimp [θ]; linarith
    have hsin_lt : 𝓽        θ < 𝓽        (Real.pi / 4) :=
      𝓿                                      (by linarith [𝓉          ]) (by linarith [𝓉          ]) hθ_lt
    have hcos_gt : 𝓾        (Real.pi / 4) < 𝓾        θ :=
      𝔏                                  hθ_nonneg (by linarith [𝓉          ]) hθ_lt
    have hsin_eq : 𝓽        θ = 𝓽        (𝓀           w) := 𝕾               _
    have hcos_eq : 𝓾        θ = -𝓾        (𝓀           w) := 𝖋               _
    rw [𝔬                   , hsin_eq] at hsin_lt
    rw [𝔭                   , hcos_eq] at hcos_gt
    have : w.im < -w.re := by nlinarith [lt_trans hsin_lt hcos_gt]
    linarith [neg_abs_le w.re]

/-- Elementary log bound `Real.log x ≤ 6 * x ^ (1 / 6)` for `x > 0`. -/
lemma log_le_six_rpow_one_sixth {x : ℝ} (hx : 0 < x) :
    𝒢        x ≤ 6 * x ^ (1 / 6 : ℝ) := by
  have hx6 : 0 < x ^ (1 / 6 : ℝ) := 𝒿                    hx _
  have h1 := 𝓎                          hx6
  rw [𝖃             hx] at h1
  linarith

/-- Upper bound `‖gammaFactor z‖ ≤ 1` in the upper half-plane when `|z.re| ≤ z.im ^ (2/3)`
and `z.im` is sufficiently large. -/
lemma exists_norm_gammaFactor_le_one_of_upper :
    ∃ Y₀ : ℝ, 100 ≤ Y₀ ∧ ∀ z : ℂ, Y₀ ≤ z.im → |z.re| ≤ z.im ^ (2 / 3 : ℝ) →
      ‖gammaFactor z‖ ≤ 1 := by
  refine ⟨(100 : ℝ) ^ (6 : ℝ), ?_, ?_⟩
  · have h1 : (100 : ℝ) ^ (1 : ℝ) ≤ (100 : ℝ) ^ (6 : ℝ) :=
      𝒳                                (by norm_num) (by norm_num)
    simpa using h1
  intro z hy hx
  set y := z.im
  have hy_pos : 0 < y := by
    have : (0 : ℝ) < (100 : ℝ) ^ (6 : ℝ) := 𝒿                    (by norm_num) _
    linarith
  have hy16 : 100 ≤ y ^ (1 / 6 : ℝ) := by
    have h1 : ((100 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤ y ^ (1 / 6 : ℝ) :=
      𝓛                 (by positivity) hy (by norm_num)
    rw [← 𝓂             (by norm_num)] at h1
    norm_num at h1
    exact h1
  have hy56_eq : y ^ (5 / 6 : ℝ) * y ^ (1 / 6 : ℝ) = y := by
    rw [← 𝓇             hy_pos]; norm_num
  have hy56_le : y ^ (5 / 6 : ℝ) ≤ y / 100 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [𝓃                hy_pos.le (5 / 6 : ℝ)]
  have hy23_le_56 : y ^ (2 / 3 : ℝ) ≤ y ^ (5 / 6 : ℝ) :=
    𝒳                                (by linarith [hy56_le, 𝓃                hy_pos.le (5 / 6 : ℝ)])
      (by norm_num)
  have hy1000 : 1000 ≤ y := by
    nlinarith [𝒿                    hy_pos (5 / 6 : ℝ), hy16, hy56_eq,
      𝔘                (by nlinarith [hy56_eq, hy16, 𝓃                hy_pos.le (5 / 6 : ℝ)] : 1 ≤ y)
        (by norm_num : (0 : ℝ) ≤ 5 / 6)]
  have hy23_le : y ^ (2 / 3 : ℝ) ≤ y / 100 := hy23_le_56.trans hy56_le
  set w := z / 2
  have hw_im : w.im = y / 2 := by simp [w, y]
  have hw_re : w.re = z.re / 2 := by simp [w]
  have hw_im_pos : 0 < w.im := by rw [hw_im]; linarith
  have hw_abs_re : |w.re| ≤ w.im := by
    rw [hw_re, hw_im, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [hx, hy23_le]
  have hw_slit : w ∈ 𝒸                 :=
    𝒾.mpr                         (Or.inr hw_im_pos.ne')
  have hw_norm_ge : y / 2 ≤ ‖w‖ := by
    have := 𝒱                      w
    rwa [hw_im, abs_of_pos (by linarith)] at this
  have hw8 : 8 ≤ ‖w‖ := by linarith
  have hw_norm_le : ‖w‖ ≤ y := by
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := 𝓈                                 w
    have h2 : |w.im| = y / 2 := by rw [hw_im, abs_of_pos (by linarith)]
    linarith [hw_abs_re, hw_im]
  have hsec : 0 ≤ w.re ∨ (1 / 2 : ℝ) * ‖w‖ ≤ |w.im| := by
    right; rw [hw_im, abs_of_pos (by linarith)]; linarith
  have hrem := norm_stirlingRem_le_of_sector hw8 hsec
  have hrem1 : ‖stirlingRem w‖ ≤ 1 := by
    calc ‖stirlingRem w‖ ≤ 36 / ‖w‖ := hrem
      _ ≤ 36 / 500 := by gcongr; linarith
      _ ≤ 1 := by norm_num
  have harg := (arg_mem_Icc_of_abs_re_le_im hw_im_pos hw_abs_re).1
  have hlog_w : |𝒢        ‖w‖| ≤ 6 * y ^ (1 / 6 : ℝ) := by
    have hlog_ge0 : 0 ≤ 𝒢        ‖w‖ := 𝓐               (by linarith)
    rw [abs_of_nonneg hlog_ge0]
    exact (log_le_six_rpow_one_sixth (by linarith)).trans
      (mul_le_mul_of_nonneg_left (𝓛                 (by positivity) hw_norm_le (by norm_num))
        (by norm_num))
  -- Evaluate ‖Complex.Gamma w‖ via Stirling
  have hGamma_norm : ‖𝓌             w‖ ≤ 𝒥         (2 * Real.pi) *
      𝒜        (-((1 / 5 : ℝ) * y)) := by
    rw [Gamma_eq_stirlingFunC hw_slit]
    unfold stirlingFunC
    rw [norm_mul, 𝒯                , 𝒰                   (𝔗                _), 𝒵               ]
    gcongr
    have hre_exp : ((w - (1 / 2 : ℂ)) * 𝒪           w - w + stirlingRem w).re =
        (w.re - 1 / 2) * 𝒢        ‖w‖ - w.im * 𝓀           w - w.re + (stirlingRem w).re := by
      simp [𝓚             , 𝓨             ]
    rw [hre_exp]
    have ht1 : (w.re - 1 / 2) * 𝒢        ‖w‖ ≤ 6 * y ^ (5 / 6 : ℝ) := by
      have habs1 : |w.re - 1 / 2| ≤ y ^ (2 / 3 : ℝ) := by
        have h1 : |w.re - 1 / 2| ≤ |w.re| + 1 / 2 := (abs_sub _ _).trans (by norm_num)
        have h2 : |w.re| = |z.re| / 2 := by rw [hw_re, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        have hy23_ge2 : (2 : ℝ) ≤ y ^ (2 / 3 : ℝ) := by
          have : (1000 : ℝ) ^ (2 / 3 : ℝ) ≤ y ^ (2 / 3 : ℝ) :=
            𝓛                 (by norm_num) hy1000 (by norm_num)
          have h100 : (100 : ℝ) ≤ (1000 : ℝ) ^ (2 / 3 : ℝ) := by
            rw [show (1000 : ℝ) = 10 ^ (3 : ℝ) by norm_num, ← 𝓂             (by norm_num)]
            norm_num
          linarith
        linarith
      have hmul_abs : |(w.re - 1 / 2) * 𝒢        ‖w‖| ≤ y ^ (2 / 3 : ℝ) * (6 * y ^ (1 / 6 : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul habs1 hlog_w (abs_nonneg _) (by positivity)
      have h56 : y ^ (2 / 3 : ℝ) * (6 * y ^ (1 / 6 : ℝ)) = 6 * y ^ (5 / 6 : ℝ) := by
        rw [mul_left_comm, ← 𝓇             hy_pos]; congr 2; norm_num
      linarith [le_abs_self ((w.re - 1 / 2) * 𝒢        ‖w‖)]
    have ht2 : -w.im * 𝓀           w ≤ -(3 / 8 : ℝ) * y := by
      rw [hw_im]
      nlinarith [𝓑               ]
    have ht3 : -w.re ≤ y / 200 := by
      have : |w.re| ≤ y / 200 := by
        rw [hw_re, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [hx, hy23_le]
      linarith [neg_abs_le w.re]
    have ht4 : (stirlingRem w).re ≤ 1 :=
      (le_abs_self _).trans ((𝒹                      _).trans hrem1)
    linarith [hy56_le]
  -- Combine with prefactor ‖(1/8) * z * (z - 1) * exp(-(1/2) * log π * z)‖
  unfold gammaFactor
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have h18 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  have hz_le : ‖z‖ ≤ 2 * y := by
    have : ‖z‖ = 2 * ‖w‖ := by dsimp [w]; rw [norm_div, 𝓁                 ]; ring
    linarith [hw_norm_le]
  have hz1_le : ‖z - 1‖ ≤ 3 * y := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * y + 1 := by simp [hz_le]
      _ ≤ 3 * y := by linarith
  have hexp_pi : ‖𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * z)‖ ≤
      𝒜        ((2 / 100 : ℝ) * y) := by
    rw [𝒵               ]
    apply 𝒩.mpr              
    have hre : (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * z).re =
        -(1 / 2 : ℝ) * 𝒢        Real.pi * z.re := by simp
    rw [hre]
    have hlogpi_lt : |𝒢        Real.pi| ≤ 3 := by
      have hp0 : 0 < 𝒢        Real.pi := 𝓩            (by linarith [𝓑               ])
      rw [abs_of_pos hp0]
      have := 𝓎                          𝓉          
      linarith [𝓏              ]
    have habs_prod : |-(1 / 2 : ℝ) * 𝒢        Real.pi * z.re| ≤ (3 / 2 : ℝ) * y ^ (2 / 3 : ℝ) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos one_half_pos]
      calc 1 / 2 * |𝒢        Real.pi| * |z.re|
          ≤ 1 / 2 * 3 * y ^ (2 / 3 : ℝ) := by gcongr
        _ = (3 / 2 : ℝ) * y ^ (2 / 3 : ℝ) := by ring
    linarith [le_abs_self (-(1 / 2 : ℝ) * 𝒢        Real.pi * z.re), hy23_le]
  have hsqrt_le : 𝒥         (2 * Real.pi) ≤ 4 := by
    rw [𝕼                 (by norm_num)]
    linarith [𝓏              ]
  have h1 : ‖(1 / 8 : ℂ)‖ * ‖z‖ * ‖z - 1‖ *
      ‖𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * z)‖ * ‖𝓌             (z / 2)‖ ≤
      (1 / 8) * (2 * y) * (3 * y) * 𝒜        ((2 / 100 : ℝ) * y) *
        (4 * 𝒜        (-((1 / 5 : ℝ) * y))) := by
    rw [h18]
    have hG' : ‖𝓌             (z / 2)‖ ≤ 4 * 𝒜        (-((1 / 5 : ℝ) * y)) :=
      hGamma_norm.trans (mul_le_mul_of_nonneg_right hsqrt_le (𝒦            _).le)
    gcongr
  refine h1.trans ?_
  have hcomb : (1 / 8 : ℝ) * (2 * y) * (3 * y) * 𝒜        ((2 / 100 : ℝ) * y) *
      (4 * 𝒜        (-((1 / 5 : ℝ) * y))) =
      3 * y ^ 2 * 𝒜        (-((18 / 100 : ℝ) * y)) := by
    calc _ = 3 * y ^ 2 * (𝒜        ((2 / 100 : ℝ) * y) * 𝒜        (-((1 / 5 : ℝ) * y))) := by ring
      _ = 3 * y ^ 2 * 𝒜        (-((18 / 100 : ℝ) * y)) := by
          rw [← 𝒬           ]; congr 2; ring
  rw [hcomb]
  have hy24000 : 24000 ≤ y := by
    have h100_6 : (24000 : ℝ) ≤ (100 : ℝ) ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, 𝒴                ]
      norm_num
    linarith
  have hexp_ge : 3 * y ^ 2 ≤ 𝒜        ((18 / 100 : ℝ) * y) := by
    have hc : y / 20 ≤ 𝒜        (y / 20) :=
      (le_add_of_nonneg_left zero_le_one).trans (by linarith [𝒷                   (y / 20)])
    have hc3 : (y / 20) ^ 3 ≤ (𝒜        (y / 20)) ^ 3 := pow_le_pow_left₀ (by positivity) hc 3
    have hceq : (𝒜        (y / 20)) ^ 3 = 𝒜        ((3 / 20 : ℝ) * y) := by
      rw [← 𝓋               ]; congr 1; ring
    have hle_exp : 𝒜        ((3 / 20 : ℝ) * y) ≤ 𝒜        ((18 / 100 : ℝ) * y) :=
      𝒩.mpr               (by linarith)
    have hpoly : 3 * y ^ 2 ≤ (y / 20) ^ 3 := by
      have : 24000 * y ^ 2 ≤ y ^ 3 := by nlinarith [sq_nonneg y]
      linarith
    linarith
  rw [𝔐           , ← div_eq_mul_inv, div_le_one (𝒦            _)]
  exact hexp_ge

/-- Exponential lower bound `exp(-3 * s.im) ≤ ‖gammaFactor s‖` on a fixed vertical strip `|s.re| ≤ X`. -/
lemma exists_norm_gammaFactor_ge_strip (X : ℝ) (hX : 0 < X) :
    ∃ Y₀ : ℝ, 100 ≤ Y₀ ∧ ∀ s : ℂ, Y₀ ≤ s.im → |s.re| ≤ X →
      𝒜        (-3 * s.im) ≤ ‖gammaFactor s‖ ∧ gammaFactor s ≠ 0 := by
  set Y₀ := max 100 (4 * X + 100 * (X + 2) ^ 2 + 100)
  refine ⟨Y₀, le_max_left _ _, fun s hy hx => ?_⟩
  have hy_ge : 4 * X + 100 * (X + 2) ^ 2 + 100 ≤ s.im :=
    (le_max_right _ _).trans hy
  set y := s.im
  have hy100 : 100 ≤ y := (le_max_left _ _).trans hy
  set w := s / 2
  have hw_im : w.im = y / 2 := by simp [w, y]
  have hw_re : w.re = s.re / 2 := by simp [w]
  have hw_im_pos : 0 < w.im := by rw [hw_im]; linarith
  have hw_slit : w ∈ 𝒸                 :=
    𝒾.mpr                         (Or.inr hw_im_pos.ne')
  have hw_norm_ge : y / 2 ≤ ‖w‖ := by
    have := 𝒱                      w
    rwa [hw_im, abs_of_pos (by linarith)] at this
  have hw8 : 8 ≤ ‖w‖ := by linarith
  have hw_norm_le : ‖w‖ ≤ y := by
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := 𝓈                                 w
    have h2 : |w.im| = y / 2 := by rw [hw_im, abs_of_pos (by linarith)]
    have h3 : |w.re| = |s.re| / 2 := by rw [hw_re, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [sq_nonneg (X + 2)]
  have hsec : 0 ≤ w.re ∨ (1 / 2 : ℝ) * ‖w‖ ≤ |w.im| := by
    right; rw [hw_im, abs_of_pos (by linarith)]; linarith
  have hrem1 : ‖stirlingRem w‖ ≤ 1 := by
    calc ‖stirlingRem w‖ ≤ 36 / ‖w‖ := norm_stirlingRem_le_of_sector hw8 hsec
      _ ≤ 36 / 50 := by gcongr; linarith
      _ ≤ 1 := by norm_num
  have hGamma_ge : 𝒜        (-((5 / 2 : ℝ) * y)) ≤ ‖𝓌             w‖ := by
    rw [Gamma_eq_stirlingFunC hw_slit]
    unfold stirlingFunC
    rw [norm_mul, 𝒯                , 𝒰                   (𝔗                _), 𝒵               ]
    have hsqrt_ge1 : (1 : ℝ) ≤ 𝒥         (2 * Real.pi) := by
      rw [𝖅            (by norm_num) (by positivity)]
      linarith [𝓑               ]
    have hre_exp : ((w - (1 / 2 : ℂ)) * 𝒪           w - w + stirlingRem w).re =
        (w.re - 1 / 2) * 𝒢        ‖w‖ - w.im * 𝓀           w - w.re + (stirlingRem w).re := by
      simp [𝓚             , 𝓨             ]
    have hre_ge : -((5 / 2 : ℝ) * y) ≤
        ((w - (1 / 2 : ℂ)) * 𝒪           w - w + stirlingRem w).re := by
      rw [hre_exp]
      have harg_le4 : 𝓀           w ≤ 4 := (𝔯                 w).trans 𝓏.le              
      have him_arg : -w.im * 𝓀           w ≥ -2 * y := by
        rw [hw_im]; nlinarith
      have hlog_pos : 0 ≤ 𝒢        ‖w‖ := 𝓐               (by linarith)
      have hlog_sqrt : 𝒢        ‖w‖ ≤ 2 * 𝒥         y := by
        have hsy : 0 < 𝒥         y := 𝔃.mpr             (by linarith)
        have hl := 𝓎                          hsy
        rw [𝔅             (by linarith)] at hl
        have hlw : 𝒢        ‖w‖ ≤ 𝒢        y := 𝓔               (by linarith) hw_norm_le
        linarith
      have habs_wre : |w.re - 1 / 2| ≤ X + 1 := by
        have h1 : |w.re - 1 / 2| ≤ |w.re| + 1 / 2 := (abs_sub _ _).trans (by norm_num)
        have h2 : |w.re| = |s.re| / 2 := by rw [hw_re, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith
      have ht1 : (w.re - 1 / 2) * 𝒢        ‖w‖ ≥ -(X + 1) * (2 * 𝒥         y) := by
        have hprod : |(w.re - 1 / 2) * 𝒢        ‖w‖| ≤ (X + 1) * (2 * 𝒥         y) := by
          rw [abs_mul, abs_of_nonneg hlog_pos]
          exact mul_le_mul habs_wre hlog_sqrt hlog_pos (by positivity)
        linarith [neg_abs_le ((w.re - 1 / 2) * 𝒢        ‖w‖)]
      have hsqrt_quad : (X + 1) * (2 * 𝒥         y) ≤ (1 / 4 : ℝ) * y := by
        have hsq : 0 ≤ ((1 / 4 : ℝ) * 𝒥         y - 4 * (X + 1)) ^ 2 := sq_nonneg _
        have hysq : (𝒥         y) ^ 2 = y := 𝕂            (by linarith)
        nlinarith [sq_nonneg X]
      have ht3 : -w.re ≥ -X := by
        rw [hw_re]; linarith [le_abs_self s.re]
      have ht4 : (stirlingRem w).re ≥ -1 := by
        linarith [𝒹                      (stirlingRem w), neg_abs_le (stirlingRem w).re, hrem1]
      linarith [sq_nonneg (X + 2)]
    calc 𝒜        (-((5 / 2 : ℝ) * y))
        = 1 * 𝒜        (-((5 / 2 : ℝ) * y)) := (one_mul _).symm
      _ ≤ 𝒥         (2 * Real.pi) *
          𝒜        (((w - (1 / 2 : ℂ)) * 𝒪           w - w + stirlingRem w).re) :=
        mul_le_mul hsqrt_ge1 (𝒩.mpr               hre_ge) (𝒦            _).le
          (𝔗                _)
  have hs_ge : 8 ≤ ‖s‖ := by linarith [𝒱                      s, show |s.im| = y from abs_of_pos (by linarith)]
  have hs1_ge : 1 ≤ ‖s - 1‖ := by
    have : ‖s‖ - ‖(1 : ℂ)‖ ≤ ‖s - 1‖ := norm_sub_norm_le s 1
    simp at this; linarith
  have hpre_ge : (1 : ℝ) ≤ (1 / 8 : ℝ) * ‖s‖ * ‖s - 1‖ := by nlinarith
  have hexp_pi_ge : 𝒜        (-(1 / 2 : ℝ) * y) ≤
      ‖𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s)‖ := by
    rw [𝒵               ]
    apply 𝒩.mpr              
    have hre : (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s).re =
        -(1 / 2 : ℝ) * 𝒢        Real.pi * s.re := by simp
    rw [hre]
    have hlogpi : 0 < 𝒢        Real.pi := 𝓩            (by linarith [𝓑               ])
    have hlogpi3 : 𝒢        Real.pi ≤ 3 := by
      have := 𝓎                          𝓉          
      linarith [𝓏              ]
    have habs : |-(1 / 2 : ℝ) * 𝒢        Real.pi * s.re| ≤ (3 / 2 : ℝ) * X := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos one_half_pos, abs_of_pos hlogpi]
      calc 1 / 2 * 𝒢        Real.pi * |s.re| ≤ 1 / 2 * 3 * X := by gcongr
        _ = (3 / 2 : ℝ) * X := by ring
    linarith [neg_abs_le (-(1 / 2 : ℝ) * 𝒢        Real.pi * s.re), hy_ge, sq_nonneg (X + 2)]
  have hmain : 𝒜        (-3 * y) ≤ ‖gammaFactor s‖ := by
    unfold gammaFactor
    rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]
    calc 𝒜        (-3 * y)
        = 1 * 𝒜        (-(1 / 2 : ℝ) * y) * 𝒜        (-((5 / 2 : ℝ) * y)) := by
          rw [one_mul, ← 𝒬           ]; congr 1; ring
      _ ≤ ((1 / 8 : ℝ) * ‖s‖ * ‖s - 1‖) *
          ‖𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s)‖ *
          ‖𝓌             (s / 2)‖ := by gcongr
  refine ⟨hmain, fun h0 => ?_⟩
  rw [h0, norm_zero] at hmain
  linarith [𝒦            (-3 * y)]

/-- Local Taylor approximation of `gammaFactor z / gammaFactor s` near `s = x + i y`
(Dobner's Lemma 5 specialized to `γ`). -/
lemma exists_gammaFactor_ratio_approx (X : ℝ) (hX : 0 < X) :
    ∃ Y₀ : ℝ, 100 ≤ Y₀ ∧ ∃ C_g : ℝ, 0 < C_g ∧
      ∀ s z : ℂ, Y₀ ≤ s.im → |s.re| ≤ X → ‖z - s‖ ≤ 3 * (s.im) ^ (2 / 3 : ℝ) →
        ‖gammaFactor z /
            (gammaFactor s *
              𝒞           (((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) *
                  (z - s) +
                (1 / (4 * s)) * (z - s) ^ 2)) - 1‖ ≤
          C_g * ((1 + ‖z - s‖) / ‖s‖ + ‖z - s‖ ^ 3 / ‖s‖ ^ 2) := by
  obtain ⟨Y₁, hY₁_100, hY₁_strip⟩ := exists_norm_gammaFactor_ge_strip X hX
  -- Choose Y₀ large enough so 3 * y^(2/3) ≤ y / 10 (e.g. y^(1/3) ≥ 100, i.e. y ≥ 10^6) and y ≥ 100 * X + Y₁
  set Y₀ := max Y₁ (max ((100 : ℝ) ^ (3 : ℝ)) (100 * X + 1000))
  refine ⟨Y₀, hY₁_100.trans (le_max_left _ _), 1000 * (𝒜        7000 + 2), by positivity,
    fun s z hy hx hzs => ?_⟩
  set y := s.im
  have hy_Y₁ : Y₁ ≤ y := (le_max_left _ _).trans hy
  have hy_106 : (100 : ℝ) ^ (3 : ℝ) ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hy_X : 100 * X + 1000 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have hy_pos : 0 < y := by linarith
  have hy13 : 100 ≤ y ^ (1 / 3 : ℝ) := by
    have h1 : ((100 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ y ^ (1 / 3 : ℝ) :=
      𝓛                 (by positivity) hy_106 (by norm_num)
    rw [← 𝓂             (by norm_num)] at h1; norm_num at h1; exact h1
  have hy23_eq : y ^ (2 / 3 : ℝ) * y ^ (1 / 3 : ℝ) = y := by
    rw [← 𝓇             hy_pos]; norm_num
  have hy23_le : y ^ (2 / 3 : ℝ) ≤ y / 100 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [𝓃                hy_pos.le (2 / 3 : ℝ)]
  have hzs_le_y : ‖z - s‖ ≤ (3 / 100 : ℝ) * y := by linarith
  -- Properties of w₀ = s / 2 and w = z / 2
  set w₀ := s / 2
  set w := z / 2
  have hw₀_im : w₀.im = y / 2 := by simp [w₀, y]
  have hw₀_re : w₀.re = s.re / 2 := by simp [w₀]
  have hw₀_im_pos : 0 < w₀.im := by rw [hw₀_im]; linarith
  have hw₀_abs_re : |w₀.re| ≤ w₀.im := by
    rw [hw₀_re, hw₀_im, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hw₀_norm_ge : y / 2 ≤ ‖w₀‖ := by
    have := 𝒱                      w₀
    rwa [hw₀_im, abs_of_pos (by linarith)] at this
  have hw₀8 : 8 ≤ ‖w₀‖ := by linarith
  have hw₀0 : w₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖w₀‖ ≠ 0)
  have hs0 : s ≠ 0 := by intro h; apply hw₀0; simp [w₀, h]
  have hs_norm_ge : y ≤ ‖s‖ := by
    have : ‖s‖ = 2 * ‖w₀‖ := by dsimp [w₀]; rw [norm_div, 𝓁                 ]; ring
    linarith
  have hw_sub : w - w₀ = (z - s) / 2 := by dsimp [w, w₀]; ring
  have hw_sub_norm : ‖w - w₀‖ = ‖z - s‖ / 2 := by rw [hw_sub, norm_div, 𝓁                 ]
  have hw_im_ge : (4 / 10 : ℝ) * y ≤ w.im := by
    have : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      rw [← sub_im]; exact 𝒱                      _
    rw [hw₀_im, hw_sub_norm] at this
    linarith [neg_abs_le (w.im - y / 2)]
  have hw_im_pos : 0 < w.im := by linarith
  have hw_abs_re : |w.re| ≤ w.im := by
    have hdiff : |w.re - w₀.re| ≤ ‖z - s‖ / 2 := by
      rw [← hw_sub_norm, ← sub_re]; exact 𝒹                      _
    have h1 : |w.re| ≤ |w₀.re| + |w.re - w₀.re| := by
      have := abs_add_le w₀.re (w.re - w₀.re)
      ring_nf at this ⊢; exact this
    have h2 : |w₀.re| = |s.re| / 2 := by rw [hw₀_re, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have hw_norm_ge : (4 / 10 : ℝ) * y ≤ ‖w‖ := by
    have := 𝒱                      w
    rw [abs_of_pos hw_im_pos] at this
    linarith
  have hw8 : 8 ≤ ‖w‖ := by linarith
  have hw_slit : w ∈ 𝒸                 :=
    𝒾.mpr                         (Or.inr hw_im_pos.ne')
  have hw₀_slit : w₀ ∈ 𝒸                 :=
    𝒾.mpr                         (Or.inr hw₀_im_pos.ne')
  -- Step 1: Log identity `Complex.log w = Complex.log w₀ + Complex.log (1 + (w - w₀) / w₀)`
  set u := (w - w₀) / w₀
  have hu_norm : ‖u‖ = ‖z - s‖ / ‖s‖ := by
    dsimp [u, w, w₀]
    rw [norm_div, hw_sub, norm_div, norm_div, 𝓁                 ]
    field_simp
  have hu_le : ‖u‖ ≤ 3 / 100 := by
    rw [hu_norm, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hu_half : ‖u‖ ≤ 1 / 2 := hu_le.trans (by norm_num)
  have hu_lt1 : ‖u‖ < 1 := hu_le.trans_lt (by norm_num)
  have h1u_ne : 1 + u ≠ 0 := by
    intro h
    have : ‖u‖ = 1 := by
      have h1 : u = -1 := eq_neg_of_add_eq_zero_right h
      rw [h1, norm_neg, norm_one]
    linarith
  have hlog_add : 𝒪           w = 𝒪           w₀ + 𝒪           (1 + u) := by
    set d := 𝒪           w - 𝒪           w₀ - 𝒪           (1 + u)
    have hexp_d : 𝒞           d = 1 := by
      dsimp [d]
      rw [𝔔              , 𝔔              , 𝓶               (𝓠                         hw_slit),
        𝓶               hw₀0, 𝓶               h1u_ne]
      have h1u : 1 + u = w / w₀ := by dsimp [u]; field_simp; ring
      rw [h1u, div_self (div_ne_zero (𝓠                         hw_slit) hw₀0)]
    obtain ⟨k, hk⟩ := 𝔞.mp                      hexp_d
    have harg_w := arg_mem_Icc_of_abs_re_le_im hw_im_pos hw_abs_re
    have harg_w₀ := arg_mem_Icc_of_abs_re_le_im hw₀_im_pos hw₀_abs_re
    have hlog_u_im : |(𝒪           (1 + u)).im| ≤ 1 := by
      refine (𝒱                      _).trans ?_
      exact (𝓻                                     hu_half).trans (by linarith)
    have hd_im_lt : |d.im| < 2 * Real.pi := by
      have hd_im : d.im = 𝓀           w - 𝓀           w₀ - (𝒪           (1 + u)).im := by
        simp [d, 𝓨             ]
      rw [hd_im]
      have h1 : |𝓀           w - 𝓀           w₀| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 := (abs_sub (𝓀           w - 𝓀           w₀) (𝒪           (1 + u)).im).trans
        (add_le_add h1 hlog_u_im)
      linarith [𝓑               ]
    have hk0 : k = 0 := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have him_k : d.im = (k : ℝ) * (2 * Real.pi) := by
        rw [hk]
        have : (k : ℂ) * (2 * ↑Real.pi * I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, mul_I_im, ofReal_re]
      rw [him_k, abs_mul, abs_of_pos h2pi_pos] at hd_im_lt
      have hk_abs : |(k : ℝ)| < 1 := (mul_lt_iff_lt_one_left h2pi_pos).mp hd_im_lt
      have hk_int : |(k : ℤ)| < 1 := by exact_mod_cast hk_abs
      exact Int.abs_lt_one_iff.mp hk_int
    rw [hk0, 𝕆            , zero_mul] at hk
    dsimp [d] at hk
    linear_combination hk
  -- Step 2: Express the ratio `gammaFactor z / (gammaFactor s * exp(...))` as `(z*(z-1))/(s*(s-1)) * exp(Δ)`
  have hs_ne1 : s - 1 ≠ 0 := by
    intro h
    have := congr_arg 𝔪          h
    simp at this; linarith
  have hgam_s_ne : gammaFactor s ≠ 0 := (hY₁_strip s hy_Y₁ hx).2
  set E_lin : ℂ := ((1 / 2 : ℂ) * (𝒪           w₀ - (𝒢        Real.pi : ℂ))) * (z - s) +
    (1 / (4 * s)) * (z - s) ^ 2
  set Δ : ℂ := ((w - (1 / 2 : ℂ)) * 𝒪           w - w + stirlingRem w) -
    ((w₀ - (1 / 2 : ℂ)) * 𝒪           w₀ - w₀ + stirlingRem w₀) -
    ((1 / 2 : ℂ) * 𝒪           w₀ * (z - s) + (1 / (4 * s)) * (z - s) ^ 2)
  have hratio_eq : gammaFactor z / (gammaFactor s * 𝒞           E_lin) =
      (z / s) * ((z - 1) / (s - 1)) * 𝒞           Δ := by
    unfold gammaFactor
    rw [Gamma_eq_stirlingFunC hw_slit, Gamma_eq_stirlingFunC hw₀_slit]
    unfold stirlingFunC
    change ((1 / 8 : ℂ) * z * (z - 1) *
        𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * z) *
        ((𝒥         (2 * Real.pi) : ℂ) *
          𝒞           ((w - 1 / 2) * 𝒪           w - w + stirlingRem w))) /
      (((1 / 8 : ℂ) * s * (s - 1) *
        𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s) *
        ((𝒥         (2 * Real.pi) : ℂ) *
          𝒞           ((w₀ - 1 / 2) * 𝒪           w₀ - w₀ + stirlingRem w₀))) *
        𝒞           E_lin) = _
    have hsqrt_ne : (𝒥         (2 * Real.pi) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (𝔊.mpr                  (by positivity))
    have hexp_comb : 𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * z) *
        𝒞           ((w - 1 / 2) * 𝒪           w - w + stirlingRem w) =
        𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s) *
        𝒞           ((w₀ - 1 / 2) * 𝒪           w₀ - w₀ + stirlingRem w₀) *
        𝒞           E_lin * 𝒞           Δ := by
      simp_rw [← 𝒶              ]
      congr 1
      dsimp [E_lin, Δ]
      ring
    have h18_ne : (1 / 8 : ℂ) ≠ 0 := by norm_num
    have hexp1_ne : 𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s) ≠ 0 :=
      𝓘                   _
    have hexp2_ne : 𝒞           ((w₀ - 1 / 2) * 𝒪           w₀ - w₀ + stirlingRem w₀) ≠ 0 :=
      𝓘                   _
    have hexp3_ne : 𝒞           E_lin ≠ 0 := 𝓘                   _
    have hnum : (1 / 8 : ℂ) * z * (z - 1) *
        𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * z) *
        ((𝒥         (2 * Real.pi) : ℂ) *
          𝒞           ((w - 1 / 2) * 𝒪           w - w + stirlingRem w)) =
        ((1 / 8 : ℂ) * (𝒥         (2 * Real.pi) : ℂ) *
          𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s) *
          𝒞           ((w₀ - 1 / 2) * 𝒪           w₀ - w₀ + stirlingRem w₀) *
          𝒞           E_lin) * (z * (z - 1) * 𝒞           Δ) := by
      linear_combination (1 / 8 : ℂ) * z * (z - 1) * (𝒥         (2 * Real.pi) : ℂ) * hexp_comb
    have hden : ((1 / 8 : ℂ) * s * (s - 1) *
        𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s) *
        ((𝒥         (2 * Real.pi) : ℂ) *
          𝒞           ((w₀ - 1 / 2) * 𝒪           w₀ - w₀ + stirlingRem w₀))) *
        𝒞           E_lin =
        ((1 / 8 : ℂ) * (𝒥         (2 * Real.pi) : ℂ) *
          𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s) *
          𝒞           ((w₀ - 1 / 2) * 𝒪           w₀ - w₀ + stirlingRem w₀) *
          𝒞           E_lin) * (s * (s - 1)) := by ring
    have hcommon_ne : (1 / 8 : ℂ) * (𝒥         (2 * Real.pi) : ℂ) *
        𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * s) *
        𝒞           ((w₀ - 1 / 2) * 𝒪           w₀ - w₀ + stirlingRem w₀) *
        𝒞           E_lin ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h18_ne hsqrt_ne) hexp1_ne) hexp2_ne) hexp3_ne
    rw [hnum, hden, mul_div_mul_left _ _ hcommon_ne]
    field_simp
  -- Step 3: Bound `‖Δ‖` in terms of `B_err` and globally by `7000`
  have hΔ_eq : Δ = w * (𝒪           (1 + u) - (u - u ^ 2 / 2)) +
      (-(1 / 2 : ℂ) * 𝒪           (1 + u) - w₀ * u ^ 3 / 2) +
      (stirlingRem w - stirlingRem w₀) := by
    dsimp [Δ]
    rw [hlog_add]
    have hw_eq : w = w₀ * (1 + u) := by dsimp [u]; field_simp; ring
    have hzs_eq : z - s = 2 * w₀ * u := by dsimp [u, w, w₀]; field_simp
    have hs_eq : s = 2 * w₀ := by dsimp [w₀]; ring
    set L₁ := 𝒪           (1 + u)
    set Lw₀ := 𝒪           w₀
    rw [hw_eq, hzs_eq, hs_eq]
    field_simp
    ring
  set B_err : ℝ := (1 + ‖z - s‖) / ‖s‖ + ‖z - s‖ ^ 3 / ‖s‖ ^ 2
  have hB_nonneg : 0 ≤ B_err := by dsimp [B_err]; positivity
  have hs_pos : 0 < ‖s‖ := by linarith only [hy_pos, hs_norm_ge]
  have hw₀_norm : ‖w₀‖ = ‖s‖ / 2 := by dsimp [w₀]; rw [norm_div, 𝓁                 ]
  have hw_eq_u : w = w₀ * (1 + u) := by dsimp [u]; field_simp; ring
  have hw_norm_le_s : ‖w‖ ≤ ‖s‖ := by
    rw [hw_eq_u, norm_mul, hw₀_norm]
    have h1u_le : ‖1 + u‖ ≤ 2 := (norm_add_le 1 u).trans (by rw [norm_one]; linarith only [hu_half])
    nlinarith only [h1u_le, hs_pos]
  have hw_norm_ge_s4 : ‖s‖ / 4 ≤ ‖w‖ := by
    rw [hw_eq_u, norm_mul, hw₀_norm]
    have h1u_ge : (1 / 2 : ℝ) ≤ ‖1 + u‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖-u‖ ≤ ‖1 - (-u)‖ := norm_sub_norm_le 1 (-u)
      rw [norm_one, norm_neg, sub_neg_eq_add] at h1
      linarith only [h1, hu_half]
    nlinarith only [h1u_ge, hs_pos]
  have hlog_rem : ‖𝒪           (1 + u) - (u - u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 := by
    rw [← logTaylor_three_eq u]
    have h1 := 𝔂                                 2 hu_lt1
    have h2 : (1 - ‖u‖)⁻¹ / (2 + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by norm_num)]
      rw [inv_le_comm₀ (by linarith only [hu_half]) (by norm_num)]
      linarith only [hu_half]
    calc ‖𝒪           (1 + u) - 𝔮                 (2 + 1) u‖
        ≤ ‖u‖ ^ (2 + 1) * ((1 - ‖u‖)⁻¹ / (2 + 1 : ℝ)) := by
          simpa [mul_div_assoc] using h1
      _ ≤ ‖u‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg u) 3)
      _ = ‖u‖ ^ 3 := mul_one _
  have hterm1 : ‖w * (𝒪           (1 + u) - (u - u ^ 2 / 2))‖ ≤ ‖z - s‖ ^ 3 / ‖s‖ ^ 2 := by
    rw [norm_mul]
    calc ‖w‖ * ‖𝒪           (1 + u) - (u - u ^ 2 / 2)‖
        ≤ ‖s‖ * ‖u‖ ^ 3 := mul_le_mul hw_norm_le_s hlog_rem (norm_nonneg _) hs_pos.le
      _ = ‖z - s‖ ^ 3 / ‖s‖ ^ 2 := by
          rw [hu_norm, div_pow]
          field_simp
  have hterm2 : ‖-(1 / 2 : ℂ) * 𝒪           (1 + u) - w₀ * u ^ 3 / 2‖ ≤
      ‖z - s‖ / ‖s‖ + ‖z - s‖ ^ 3 / ‖s‖ ^ 2 := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hl1 := 𝓻                                     hu_half
      calc 1 / 2 * ‖𝒪           (1 + u)‖ ≤ 1 / 2 * (3 / 2 * ‖u‖) := by gcongr
        _ ≤ ‖u‖ := by linarith only [norm_nonneg u]
        _ = ‖z - s‖ / ‖s‖ := hu_norm
    · rw [norm_div, norm_mul, norm_pow, 𝓁                 , hw₀_norm, hu_norm, div_pow]
      have h_eq : ‖s‖ / 2 * (‖z - s‖ ^ 3 / ‖s‖ ^ 3) / 2 = (1 / 4 : ℝ) * (‖z - s‖ ^ 3 / ‖s‖ ^ 2) := by
        field_simp; ring
      rw [h_eq]
      have hpos : 0 ≤ ‖z - s‖ ^ 3 / ‖s‖ ^ 2 := by positivity
      linarith only [hpos]
  have hsec_w : 0 ≤ w.re ∨ (1 / 2 : ℝ) * ‖w‖ ≤ |w.im| := by
    right
    rw [abs_of_pos hw_im_pos]
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := 𝓈                                 w
    rw [abs_of_pos hw_im_pos] at h1
    linarith only [h1, hw_abs_re]
  have hsec_w₀ : 0 ≤ w₀.re ∨ (1 / 2 : ℝ) * ‖w₀‖ ≤ |w₀.im| := by
    right
    rw [abs_of_pos hw₀_im_pos]
    have h1 : ‖w₀‖ ≤ |w₀.re| + |w₀.im| := 𝓈                                 w₀
    rw [abs_of_pos hw₀_im_pos] at h1
    linarith only [h1, hw₀_abs_re]
  have hterm3 : ‖stirlingRem w - stirlingRem w₀‖ ≤ 216 / ‖s‖ := by
    refine (norm_sub_le _ _).trans ?_
    have hr1 : ‖stirlingRem w‖ ≤ 144 / ‖s‖ := by
      calc ‖stirlingRem w‖ ≤ 36 / ‖w‖ := norm_stirlingRem_le_of_sector hw8 hsec_w
        _ ≤ 36 / (‖s‖ / 4) := div_le_div_of_nonneg_left (by norm_num) (by linarith only [hs_pos]) hw_norm_ge_s4
        _ = 144 / ‖s‖ := by ring
    have hr2 : ‖stirlingRem w₀‖ ≤ 72 / ‖s‖ := by
      calc ‖stirlingRem w₀‖ ≤ 36 / ‖w₀‖ := norm_stirlingRem_le_of_sector hw₀8 hsec_w₀
        _ = 36 / (‖s‖ / 2) := by rw [hw₀_norm]
        _ = 72 / ‖s‖ := by ring
    exact (add_le_add hr1 hr2).trans_eq (by ring)
  have hΔ_le_B : ‖Δ‖ ≤ 220 * B_err := by
    rw [hΔ_eq]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have h216 : 216 / ‖s‖ ≤ 216 * ((1 + ‖z - s‖) / ‖s‖) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [norm_nonneg (z - s)]) hs_pos.le
    have hzs_div : ‖z - s‖ / ‖s‖ ≤ (1 + ‖z - s‖) / ‖s‖ :=
      div_le_div_of_nonneg_right (by linarith only [norm_nonneg (z - s)]) hs_pos.le
    have hdiv1 : 0 ≤ (1 + ‖z - s‖) / ‖s‖ :=
      div_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z - s‖) hs_pos.le
    have hdiv2 : 0 ≤ ‖z - s‖ ^ 3 / ‖s‖ ^ 2 :=
      div_nonneg (pow_nonneg (norm_nonneg (z - s)) 3) (sq_nonneg ‖s‖)
    dsimp [B_err]
    linarith only [hterm1, hterm2, hterm3, h216, hzs_div, hdiv1, hdiv2]
  have hB_le28 : B_err ≤ 28 := by
    dsimp [B_err]
    have h1 : (1 + ‖z - s‖) / ‖s‖ ≤ 1 := by
      rw [div_le_one hs_pos]
      linarith only [hzs_le_y, hs_norm_ge, hy_X, hX]
    have hy23_pow3 : (y ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = y ^ 2 := by
      rw [← 𝒴                , ← 𝓂             hy_pos.le]
      norm_num
    have h2 : ‖z - s‖ ^ 3 / ‖s‖ ^ 2 ≤ 27 := by
      rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
      calc ‖z - s‖ ^ 3 ≤ (3 * y ^ (2 / 3 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) hzs 3
        _ = 27 * (y ^ (2 / 3 : ℝ)) ^ 3 := by ring
        _ = 27 * y ^ 2 := by rw [hy23_pow3]
        _ ≤ 27 * ‖s‖ ^ 2 := by gcongr
    linarith only [h1, h2]
  have hΔ_le7000 : ‖Δ‖ ≤ 7000 := by linarith only [hΔ_le_B, hB_le28]
  have hexpΔ_sub : ‖𝒞           Δ - 1‖ ≤ (𝒜        7000 + 2) * ‖Δ‖ := by
    by_cases hΔ1 : ‖Δ‖ ≤ 1
    · calc ‖𝒞           Δ - 1‖ ≤ 2 * ‖Δ‖ := 𝔙                           hΔ1
        _ ≤ (𝒜        7000 + 2) * ‖Δ‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [𝒦            7000]) (norm_nonneg Δ)
    · rw [not_le] at hΔ1
      calc ‖𝒞           Δ - 1‖ ≤ ‖𝒞           Δ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 𝒜        Δ.re + 1 := by rw [𝒵               , norm_one]
        _ ≤ 𝒜        7000 + 2 := by
            have hre_le : Δ.re ≤ 7000 :=
              (le_abs_self Δ.re).trans ((𝒹                      Δ).trans hΔ_le7000)
            exact add_le_add (𝒩.mpr               hre_le) (by norm_num)
        _ = (𝒜        7000 + 2) * 1 := (mul_one _).symm
        _ ≤ (𝒜        7000 + 2) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_left hΔ1.le (by positivity)
  -- Step 4: Combine `(z / s) * ((z - 1) / (s - 1))` with `Complex.exp Δ`
  set P : ℂ := (z / s) * ((z - 1) / (s - 1))
  set a₁ : ℂ := (z - s) / s
  set a₂ : ℂ := (z - s) / (s - 1)
  have hP_eq : P = (1 + a₁) * (1 + a₂) := by
    dsimp [P, a₁, a₂]
    field_simp
    ring
  have hs1_ge_half : ‖s‖ / 2 ≤ ‖s - 1‖ := by
    have h1 : ‖s‖ - ‖(1 : ℂ)‖ ≤ ‖s - 1‖ := norm_sub_norm_le s 1
    rw [norm_one] at h1
    linarith only [h1, hs_norm_ge, hy_X, hX]
  have ha₁_norm : ‖a₁‖ = ‖z - s‖ / ‖s‖ := norm_div (z - s) s
  have ha₂_norm : ‖a₂‖ ≤ 2 * (‖z - s‖ / ‖s‖) := by
    dsimp [a₂]
    rw [norm_div]
    calc ‖z - s‖ / ‖s - 1‖ ≤ ‖z - s‖ / (‖s‖ / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by linarith only [hs_pos]) hs1_ge_half
      _ = 2 * (‖z - s‖ / ‖s‖) := by ring
  have ha₁_le1 : ‖a₁‖ ≤ 1 := by
    rw [ha₁_norm, div_le_one hs_pos]; linarith only [hzs_le_y, hs_norm_ge, hy_pos]
  have ha₂_le1 : ‖a₂‖ ≤ 1 := by
    have h1 : ‖z - s‖ / ‖s‖ ≤ 3 / 100 := by
      rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith only [hzs_le_y, hs_norm_ge]
    linarith only [ha₂_norm, h1]
  have hP_norm : ‖P‖ ≤ 4 := by
    rw [hP_eq, norm_mul]
    have h1 : ‖1 + a₁‖ ≤ 2 := (norm_add_le 1 a₁).trans (by rw [norm_one]; linarith only [ha₁_le1])
    have h2 : ‖1 + a₂‖ ≤ 2 := (norm_add_le 1 a₂).trans (by rw [norm_one]; linarith only [ha₂_le1])
    nlinarith only [h1, h2, norm_nonneg (1 + a₁), norm_nonneg (1 + a₂)]
  have hP_sub1 : ‖P - 1‖ ≤ 4 * B_err := by
    have hP1 : P - 1 = a₁ + a₂ + a₁ * a₂ := by rw [hP_eq]; ring
    rw [hP1]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_mul]
    have ha₁a₂ : ‖a₁‖ * ‖a₂‖ ≤ ‖a₁‖ * 1 :=
      mul_le_mul_of_nonneg_left ha₂_le1 (norm_nonneg a₁)
    have hzs_B : ‖z - s‖ / ‖s‖ ≤ B_err := by
      dsimp [B_err]
      have h1 : ‖z - s‖ / ‖s‖ ≤ (1 + ‖z - s‖) / ‖s‖ :=
        div_le_div_of_nonneg_right (by linarith only [norm_nonneg (z - s)]) hs_pos.le
      have h2 : 0 ≤ ‖z - s‖ ^ 3 / ‖s‖ ^ 2 := by positivity
      linarith only [h1, h2]
    linarith only [ha₁a₂, hzs_B, ha₁_norm, ha₂_norm]
  rw [hratio_eq]
  change ‖P * 𝒞           Δ - 1‖ ≤ _
  have hsplit : P * 𝒞           Δ - 1 = P * (𝒞           Δ - 1) + (P - 1) := by ring
  rw [hsplit]
  calc ‖P * (𝒞           Δ - 1) + (P - 1)‖
      ≤ ‖P * (𝒞           Δ - 1)‖ + ‖P - 1‖ := norm_add_le _ _
    _ = ‖P‖ * ‖𝒞           Δ - 1‖ + ‖P - 1‖ := by rw [norm_mul]
    _ ≤ 4 * ((𝒜        7000 + 2) * (220 * B_err)) + 4 * B_err := by
        gcongr
        exact hexpΔ_sub.trans (mul_le_mul_of_nonneg_left hΔ_le_B (by positivity))
    _ ≤ 1000 * (𝒜        7000 + 2) * B_err := by
        nlinarith only [𝒦            7000, hB_nonneg]

/-! ## Section 3: Steepest-Descent Approximation on Vertical Strips -/

/-- Individual Dirichlet-type term `exp((t/4) log²(n+1) - s log(n+1))` of `F_t`. -/
def f_tn (t : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  𝒞           (((t : ℂ) / 4) * (𝒢        ((n : ℝ) + 1) : ℂ) ^ 2 -
    s * (𝒢        ((n : ℝ) + 1) : ℂ))

/-- Dobner's auxiliary entire Dirichlet series `F_t(s) = ∑' n : ℕ, f_tn t n s`. -/
def F_t (t : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, f_tn t n s

/-- Change-of-variable map `J_t(s) = s + (-t/4) (Log(s/2) - log π)`. -/
def J_t (t : ℝ) (s : ℂ) : ℂ :=
  s + ((-t : ℝ) : ℂ) / 4 * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))

/-- Modified Gamma factor `γ_t(s) = γ(s) exp((s - J_t(s))² / (-t))`. -/
def gamma_t (t : ℝ) (s : ℂ) : ℂ :=
  gammaFactor s * 𝒞           ((s - J_t t s) ^ 2 / ((-t : ℝ) : ℂ))

/-- Quadratic saddle-point coefficient `A(s) = 1/(-t) + 1/(4s)`. -/
def A_param (t : ℝ) (s : ℂ) : ℂ :=
  1 / ((-t : ℝ) : ℂ) + 1 / (4 * s)

/-- Complex contour integrand for `I_tn t n (J_t t s)`. -/
def vertIntegrand (t : ℝ) (n : ℕ) (s z : ℂ) : ℂ :=
  gammaFactor z * 𝒞           (-z * (𝒢        ((n : ℝ) + 1) : ℂ)) *
    𝒞           ((J_t t s - z) ^ 2 / ((-t : ℝ) : ℂ))

lemma norm_f_tn (t : ℝ) (n : ℕ) (s : ℂ) :
    ‖f_tn t n s‖ =
      𝒜        ((t / 4) * (𝒢        ((n : ℝ) + 1)) ^ 2 - s.re * 𝒢        ((n : ℝ) + 1)) := by
  unfold f_tn
  rw [𝒵               ]
  congr 1
  simp [sq]

lemma summable_exp_neg_mul_log_sq {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Summable (fun n : ℕ =>
      𝒜        (-c * (𝒢        ((n : ℝ) + 1)) ^ 2 + B * 𝒢        ((n : ℝ) + 1))) := by
  have hp2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa [𝔒           , 𝓱           ] using
      (summable_nat_add_iff 1).mpr (𝓒.mpr                             one_lt_two)
  have hlog_top : Tendsto (fun n : ℕ => 𝒢        ((n : ℝ) + 1)) atTop atTop :=
    𝔨.comp                      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in cofinite,
      ‖𝒜        (-c * (𝒢        ((n : ℝ) + 1)) ^ 2 + B * 𝒢        ((n : ℝ) + 1))‖ ≤
        1 / ((n : ℝ) + 1) ^ 2 := by
    rw [𝓼                    ]
    filter_upwards [hlog_top.eventually_ge_atTop ((|B| + 2) / c),
      hlog_top.eventually_ge_atTop 0] with n hL hL0
    set L := 𝒢        ((n : ℝ) + 1)
    rw [𝒰                   (𝒦            _).le]
    have hcL : |B| + 2 ≤ L * c := (div_le_iff₀ hc).mp hL
    have hexp_le : -c * L ^ 2 + B * L ≤ -2 * L := by
      nlinarith [le_abs_self B]
    calc 𝒜        (-c * L ^ 2 + B * L)
        ≤ 𝒜        (-2 * L) := 𝒩.mpr               hexp_le
      _ = 1 / ((n : ℝ) + 1) ^ 2 := by
          dsimp [L]
          rw [mul_comm (-2 : ℝ), 𝓖           , 𝓊            (by positivity),
            𝔄             (by positivity), one_div]
          norm_num
  exact Summable.of_norm_bounded_eventually hp2 hev

lemma summableLocallyUniformlyOn_f_tn {t : ℝ} (ht : t < 0) :
    SummableLocallyUniformlyOn (fun n s => f_tn t n s) univ := by
  refine SummableLocallyUniformlyOn.of_locally_bounded_eventually isOpen_univ ?_
  intro K _ hKc
  obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
  set X := max B 0
  refine ⟨fun n : ℕ => 𝒜        (-( -t / 4) * (𝒢        ((n : ℝ) + 1)) ^ 2 +
      X * 𝒢        ((n : ℝ) + 1)),
    summable_exp_neg_mul_log_sq (by linarith) X, ?_⟩
  refine Eventually.of_forall fun n s hsK => ?_
  have hsX : |s.re| ≤ X := by
    have h1 : ‖s‖ ≤ X := (mem_closedBall_zero_iff.mp (hB hsK)).trans (le_max_left B 0)
    exact (𝒹                      s).trans h1
  have hL0 : 0 ≤ 𝒢        ((n : ℝ) + 1) := 𝓐               (by linarith [𝒽               (α := ℝ) n])
  rw [norm_f_tn]
  apply 𝒩.mpr              
  have hmul : -s.re * 𝒢        ((n : ℝ) + 1) ≤ X * 𝒢        ((n : ℝ) + 1) := by
    nlinarith [neg_abs_le s.re]
  linarith

lemma differentiable_F_t {t : ℝ} (ht : t < 0) : Differentiable ℂ (F_t t) := by
  rw [← differentiableOn_univ]
  refine (summableLocallyUniformlyOn_f_tn ht).differentiableOn isOpen_univ fun n _ _ => ?_
  unfold f_tn
  exact (((differentiableAt_const _).sub
    (differentiableAt_id.mul (differentiableAt_const _))).cexp)

lemma summable_f_tn {t : ℝ} (ht : t < 0) (s : ℂ) : Summable (fun n : ℕ => f_tn t n s) :=
  (summableLocallyUniformlyOn_f_tn ht).summable (mem_univ s)

/-- Global growth bound `‖F_t t s‖ ≤ C_F * exp(2 * s.re² / (-t))` for all `s : ℂ`. -/
lemma exists_norm_F_t_le {t : ℝ} (ht : t < 0) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ s : ℂ, ‖F_t t s‖ ≤ C_F * 𝒜        (2 * s.re ^ 2 / (-t)) := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  have hsum_base : Summable (fun n : ℕ =>
      𝒜        (-(τ / 8) * (𝒢        ((n : ℝ) + 1)) ^ 2)) := by
    simpa using summable_exp_neg_mul_log_sq (by positivity : 0 < τ / 8) 0
  set C_F : ℝ := (∑' n : ℕ, 𝒜        (-(τ / 8) * (𝒢        ((n : ℝ) + 1)) ^ 2)) + 1
  have hCF_pos : 0 < C_F := by
    dsimp [C_F]
    have h0 : 0 ≤ ∑' n : ℕ, 𝒜        (-(τ / 8) * (𝒢        ((n : ℝ) + 1)) ^ 2) :=
      tsum_nonneg fun _ => (𝒦            _).le
    linarith
  refine ⟨C_F, hCF_pos, fun s => ?_⟩
  have hterm : ∀ n : ℕ, ‖f_tn t n s‖ ≤
      𝒜        (2 * s.re ^ 2 / τ) * 𝒜        (-(τ / 8) * (𝒢        ((n : ℝ) + 1)) ^ 2) := by
    intro n
    set L := 𝒢        ((n : ℝ) + 1)
    rw [norm_f_tn, ← 𝒬           ]
    apply 𝒩.mpr              
    have hsq : 0 ≤ (τ * L + 4 * s.re) ^ 2 / (8 * τ) := by positivity
    have ht0 : t ≠ 0 := ht.ne
    have hid : (2 * s.re ^ 2 / τ + -(τ / 8) * L ^ 2) - ((t / 4) * L ^ 2 - s.re * L) =
        (τ * L + 4 * s.re) ^ 2 / (8 * τ) := by
      dsimp [τ]; field_simp; ring
    linarith
  have hnorm_sum : Summable (fun n : ℕ => ‖f_tn t n s‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum_base.mul_left _)
  unfold F_t
  calc ‖∑' n : ℕ, f_tn t n s‖
      ≤ ∑' n : ℕ, ‖f_tn t n s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, 𝒜        (2 * s.re ^ 2 / τ) *
          𝒜        (-(τ / 8) * (𝒢        ((n : ℝ) + 1)) ^ 2) :=
        hnorm_sum.tsum_mono (hsum_base.mul_left _) hterm
    _ = 𝒜        (2 * s.re ^ 2 / τ) *
          ∑' n : ℕ, 𝒜        (-(τ / 8) * (𝒢        ((n : ℝ) + 1)) ^ 2) := tsum_mul_left
    _ ≤ C_F * 𝒜        (2 * s.re ^ 2 / τ) := by
        dsimp [C_F]
        nlinarith [𝒦            (2 * s.re ^ 2 / τ)]

/-- Lower bound `exp(-4 * s.im) ≤ ‖gamma_t t s‖` on vertical strips `|s.re| ≤ X`. -/
lemma exists_norm_gamma_t_ge_strip {t : ℝ} (ht : t < 0) (X : ℝ) (hX : 0 < X) :
    ∃ Y₀ : ℝ, 100 ≤ Y₀ ∧ ∀ s : ℂ, Y₀ ≤ s.im → |s.re| ≤ X →
      𝒜        (-4 * s.im) ≤ ‖gamma_t t s‖ ∧ gamma_t t s ≠ 0 := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  obtain ⟨Y₁, hY₁_100, hY₁_strip⟩ := exists_norm_gammaFactor_ge_strip X hX
  -- Need τ * (Real.log y + 6)^2 ≤ y. Since log y ≤ 6 * y^(1/6), (log y + 6)^2 ≤ 144 * y^(1/3),
  -- so for y^(2/3) ≥ 144 * τ (e.g. y ≥ (144 * τ + 100)^3), τ * (log y + 6)^2 ≤ y!
  set Y₀ := max Y₁ (max ((144 * τ + 100) ^ (3 : ℝ)) (2 * X + 100))
  refine ⟨Y₀, hY₁_100.trans (le_max_left _ _), fun s hy hx => ?_⟩
  set y := s.im
  have hy_Y₁ : Y₁ ≤ y := (le_max_left _ _).trans hy
  have hy_pow : (144 * τ + 100) ^ (3 : ℝ) ≤ y :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hy_X : 2 * X + 100 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have hy_pos : 0 < y := by linarith
  obtain ⟨hgam_ge, hgam_ne⟩ := hY₁_strip s hy_Y₁ hx
  have hs_div2_ge : y / 2 ≤ ‖s / 2‖ := by
    have := 𝒱                      (s / 2)
    simp only [div_ofNat_im] at this
    rwa [abs_of_pos (by linarith)] at this
  have hs_div2_le : ‖s / 2‖ ≤ y := by
    have h1 := 𝓈                                 (s / 2)
    have h2 : |(s / 2).re| = |s.re| / 2 := by simp [abs_div]
    have h3 : |(s / 2).im| = y / 2 := by simp [y, abs_div, abs_of_pos hy_pos]
    linarith
  have hlog_norm : ‖𝒪           (s / 2) - (𝒢        Real.pi : ℂ)‖ ≤ 𝒢        y + 8 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖𝒪           (s / 2)‖ ≤ 𝒢        y + 4 := by
      refine (𝓈                                 _).trans ?_
      rw [𝓚             , 𝓨             ]
      have hre_pos : 0 ≤ 𝒢        ‖s / 2‖ := 𝓐               (by linarith)
      rw [abs_of_nonneg hre_pos]
      have hle_y : 𝒢        ‖s / 2‖ ≤ 𝒢        y := 𝓔               (by linarith) hs_div2_le
      have harg_le : |𝓀           (s / 2)| ≤ 4 :=
        (𝔢                     _).trans 𝓏.le              
      linarith
    have h2 : ‖(𝒢        Real.pi : ℂ)‖ ≤ 4 := by
      rw [𝒯                , 𝒻               ,
        abs_of_pos (𝓩            (by linarith [𝓑               ]))]
      linarith [𝓎                          𝓉          , 𝓏              ]
    linarith
  have hsJ_norm : ‖s - J_t t s‖ ≤ (τ / 4) * (𝒢        y + 8) := by
    have hsub : s - J_t t s = -(((τ : ℂ) / 4) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) := by
      unfold J_t; dsimp [τ]; ring
    rw [hsub, norm_neg, norm_mul, norm_div, 𝒯                , 𝒰                   hτ.le,
      𝓁                 ]
    gcongr
  have hy13_ge : 144 * τ + 100 ≤ y ^ (1 / 3 : ℝ) := by
    have h1 : ((144 * τ + 100) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ y ^ (1 / 3 : ℝ) :=
      𝓛                 (by positivity) hy_pow (by norm_num)
    rw [← 𝓂             (by positivity)] at h1; norm_num at h1; exact h1
  have hy16_ge : 1 ≤ y ^ (1 / 6 : ℝ) :=
    𝔘                (by linarith) (by norm_num)
  have hlog_y_le : 𝒢        y + 8 ≤ 14 * y ^ (1 / 6 : ℝ) := by
    linarith [log_le_six_rpow_one_sixth hy_pos]
  have hexp_ge : 𝒜        (-y) ≤ ‖𝒞           ((s - J_t t s) ^ 2 / ((-t : ℝ) : ℂ))‖ := by
    rw [𝒵               ]
    apply 𝒩.mpr              
    have hnorm_div : ‖(s - J_t t s) ^ 2 / (τ : ℂ)‖ ≤ y := by
      rw [norm_div, norm_pow, 𝒯                , 𝒰                   hτ.le]
      have hsq : ‖s - J_t t s‖ ^ 2 ≤ ((τ / 4) * (14 * y ^ (1 / 6 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hsJ_norm.trans (mul_le_mul_of_nonneg_left hlog_y_le (by positivity))) 2
      have hy16_sq : (y ^ (1 / 6 : ℝ)) ^ 2 = y ^ (1 / 3 : ℝ) := by
        rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
      have hy23_eq : y ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) = y := by
        rw [← 𝓇             hy_pos]; norm_num
      have hy23_ge : 144 * τ + 100 ≤ y ^ (2 / 3 : ℝ) :=
        hy13_ge.trans (𝒳                                (by linarith) (by norm_num))
      rw [div_le_iff₀ hτ]
      have hsimp : ((τ / 4) * (14 * y ^ (1 / 6 : ℝ))) ^ 2 =
          (49 / 4 : ℝ) * τ ^ 2 * y ^ (1 / 3 : ℝ) := by
        calc ((τ / 4) * (14 * y ^ (1 / 6 : ℝ))) ^ 2
            = (49 / 4 : ℝ) * τ ^ 2 * (y ^ (1 / 6 : ℝ)) ^ 2 := by ring
          _ = (49 / 4 : ℝ) * τ ^ 2 * y ^ (1 / 3 : ℝ) := by rw [hy16_sq]
      have hmul : 144 * (τ ^ 2 * y ^ (1 / 3 : ℝ)) + 100 * (τ * y ^ (1 / 3 : ℝ)) ≤ y * τ := by
        have h1 := mul_le_mul_of_nonneg_right hy23_ge
          (mul_nonneg hτ.le (𝓃                hy_pos.le (1 / 3 : ℝ)))
        have h2 : y ^ (2 / 3 : ℝ) * (τ * y ^ (1 / 3 : ℝ)) = y * τ := by
          linear_combination τ * hy23_eq
        have h3 : (144 * τ + 100) * (τ * y ^ (1 / 3 : ℝ)) =
            144 * (τ ^ 2 * y ^ (1 / 3 : ℝ)) + 100 * (τ * y ^ (1 / 3 : ℝ)) := by ring
        linarith
      have hpos1 : 0 < τ * y ^ (1 / 3 : ℝ) := mul_pos hτ (𝒿                    hy_pos _)
      have hpos2 : 0 < τ ^ 2 * y ^ (1 / 3 : ℝ) :=
        mul_pos (sq_pos_of_pos hτ) (𝒿                    hy_pos _)
      linarith
    have hre_ge : -‖(s - J_t t s) ^ 2 / (τ : ℂ)‖ ≤ ((s - J_t t s) ^ 2 / (τ : ℂ)).re :=
      (neg_le_neg (𝒹                      _)).trans (neg_abs_le _)
    dsimp [τ] at hre_ge hnorm_div
    linarith
  have hmain : 𝒜        (-4 * y) ≤ ‖gamma_t t s‖ := by
    unfold gamma_t
    rw [norm_mul]
    calc 𝒜        (-4 * y) = 𝒜        (-3 * y) * 𝒜        (-y) := by
          rw [← 𝒬           ]; congr 1; ring
      _ ≤ ‖gammaFactor s‖ * ‖𝒞           ((s - J_t t s) ^ 2 / ((-t : ℝ) : ℂ))‖ :=
          mul_le_mul hgam_ge hexp_ge (𝒦            _).le (norm_nonneg _)
  exact ⟨hmain, mul_ne_zero hgam_ne (𝓘                   _)⟩

/-- Basic bounds on `A_param t s` when `s.im ≥ -t + 100`. -/
lemma A_param_estimates {t : ℝ} (ht : t < 0) {s : ℂ} (hs_im : -t + 100 ≤ s.im) :
    1 / (2 * (-t)) ≤ (A_param t s).re ∧ A_param t s ≠ 0 ∧
      ‖1 / (2 * A_param t s)‖ ≤ -t ∧ 4 * s + ((-t : ℝ) : ℂ) ≠ 0 := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  have hs_im_pos : 0 < s.im := by linarith
  have hs_norm_ge : s.im ≤ ‖s‖ := by
    have := 𝒱                      s
    rwa [abs_of_pos hs_im_pos] at this
  have hs_pos : 0 < ‖s‖ := by linarith
  have h1_4s : ‖1 / (4 * s)‖ ≤ 1 / (4 * τ) := by
    rw [norm_div, norm_one, norm_mul, 𝓁                 ]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hA_re : 1 / (2 * τ) ≤ (A_param t s).re := by
    unfold A_param
    have hτ_re : (1 / ((τ : ℝ) : ℂ)).re = 1 / τ := by
      rw [show (1 : ℂ) / (τ : ℂ) = ((1 / τ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [add_re, hτ_re]
    have hre2 : -(1 / (4 * τ)) ≤ (1 / (4 * s)).re :=
      (neg_le_neg ((𝒹                      _).trans h1_4s)).trans (neg_abs_le _)
    have h1 : 1 / τ - 1 / (4 * τ) = 3 / (4 * τ) := by field_simp; ring
    have h2 : 1 / (2 * τ) ≤ 3 / (4 * τ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hA_norm_ge : 1 / (2 * τ) ≤ ‖A_param t s‖ :=
    hA_re.trans ((le_abs_self _).trans (𝒹                      _))
  have hA_ne : A_param t s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hA_norm_ge
    linarith [show 0 < 1 / (2 * τ) by positivity]
  have hinv_le : ‖1 / (2 * A_param t s)‖ ≤ τ := by
    rw [norm_div, norm_one, norm_mul, 𝓁                 ]
    rw [div_le_iff₀ (mul_pos two_pos (norm_pos_iff.mpr hA_ne))]
    have : 1 = τ * (2 * (1 / (2 * τ))) := by field_simp
    nlinarith
  have h4s_ne : 4 * s + ((τ : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have := congr_arg 𝔪          h0
    simp at this
    linarith
  exact ⟨hA_re, hA_ne, hinv_le, h4s_ne⟩

/-- Square-root prefactor bound `‖(1 / √(π * (-t))) * (π / A_param t s)^(1/2) - 1‖ ≤ (-t) / (3 * ‖s‖)`
without branch cuts via `(Q - 1) = (Q² - 1) / (Q + 1)` and `Re Q > 0`. -/
lemma norm_gaussian_prefactor_sub_one_le {t : ℝ} (ht : t < 0) {s : ℂ}
    (hs_im : -t + 100 ≤ s.im) :
    ‖((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
        ((Real.pi : ℂ) / A_param t s) ^ (1 / 2 : ℂ) - 1‖ ≤ (-t) / (3 * ‖s‖) := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  obtain ⟨hA_re, hA_ne, _, h4s_ne⟩ := A_param_estimates ht hs_im
  have hs_im_pos : 0 < s.im := by linarith
  have hs_norm_ge : s.im ≤ ‖s‖ := by
    have := 𝒱                      s
    rwa [abs_of_pos hs_im_pos] at this
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp hs_pos.ne'
  set w := (Real.pi : ℂ) / A_param t s
  have hw_ne : w ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hA_ne
  have hw_re_pos : 0 < w.re := by
    dsimp [w]
    rw [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re]
    exact mul_pos 𝓉          
      (div_pos (lt_of_lt_of_le (by positivity) hA_re) (𝔫.mpr                  hA_ne))
  set Q := ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) * w ^ (1 / 2 : ℂ)
  have hQ_re_pos : 0 < Q.re := by
    dsimp [Q]
    rw [𝓭                           hw_ne, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      𝕥             ]
    have hc_pos : 0 < 1 / 𝒥         (Real.pi * τ) := by positivity
    refine mul_pos hc_pos (mul_pos (𝒦            _) ?_)
    have him : (𝒪           w * (1 / 2 : ℂ)).im = (1 / 2 : ℝ) * 𝓀           w := by
      simp [𝓨             ]; ring
    rw [him]
    have harg1 : -(Real.pi / 2) ≤ 𝓀           w :=
      𝕠.mpr                                 (Or.inl hw_re_pos.le)
    have harg2 : 𝓀           w ≤ Real.pi / 2 :=
      𝕮.mpr                             (Or.inl hw_re_pos.le)
    exact 𝖊                       ⟨by linarith [𝓉          ], by linarith [𝓉          ]⟩
  have hQ1_ge1 : (1 : ℝ) ≤ ‖Q + 1‖ := by
    have h1 : Q.re + 1 ≤ (Q + 1).re := by simp
    have h2 : (Q + 1).re ≤ ‖Q + 1‖ := (le_abs_self _).trans (𝒹                      _)
    linarith
  have hQ1_ne : Q + 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h4s_ne' : s * 4 + (τ : ℂ) ≠ 0 := by
    have : 4 * s + (τ : ℂ) ≠ 0 := h4s_ne
    intro h0; apply this; linear_combination h0
  have hden_ne : 1 + (τ : ℂ) / (4 * s) ≠ 0 := by
    have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
    intro h0
    have h1 : 4 * s + (τ : ℂ) = (4 * s) * (1 + (τ : ℂ) / (4 * s)) := by field_simp
    rw [h0, mul_zero] at h1
    exact h4s_ne h1
  have hQ_sq : Q ^ 2 = 1 / (1 + (τ : ℂ) / (4 * s)) := by
    dsimp [Q]
    rw [mul_pow, sq (w ^ (1 / 2 : ℂ)), ← 𝕩                _ _ hw_ne]
    have hhalf : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
    rw [hhalf, 𝕨               ]
    have hsqrt_sq : (((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ)) ^ 2 =
        1 / ((Real.pi : ℂ) * (τ : ℂ)) := by
      rw [← ofReal_pow, div_pow, one_pow, 𝕂            (by positivity)]
      push_cast; rfl
    rw [hsqrt_sq]
    dsimp [w]
    have hA_eq : A_param t s = 1 / (τ : ℂ) + 1 / (4 * s) := rfl
    rw [hA_eq]
    have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hQ_sub : Q - 1 = (Q ^ 2 - 1) / (Q + 1) := by
    field_simp
    ring
  rw [hQ_sub, norm_div]
  have hden_ge : (3 / 4 : ℝ) ≤ ‖1 + (τ : ℂ) / (4 * s)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-((τ : ℂ) / (4 * s)))
    rw [norm_one, norm_neg, sub_neg_eq_add, norm_div, 𝒯                ,
      𝒰                   hτ.le, norm_mul, 𝓁                 ] at htri
    have hsmall : τ / (4 * ‖s‖) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hQsq_sub : Q ^ 2 - 1 = -((τ : ℂ) / (4 * s)) / (1 + (τ : ℂ) / (4 * s)) := by
    rw [hQ_sq, div_sub_one hden_ne]; congr 1; ring
  calc ‖Q ^ 2 - 1‖ / ‖Q + 1‖
      ≤ ‖Q ^ 2 - 1‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hQ1_ge1
    _ = ‖-((τ : ℂ) / (4 * s)) / (1 + (τ : ℂ) / (4 * s))‖ := by rw [div_one, hQsq_sub]
    _ = (τ / (4 * ‖s‖)) / ‖1 + (τ : ℂ) / (4 * s)‖ := by
        rw [norm_div, norm_neg, norm_div, 𝒯                , 𝒰                   hτ.le,
          norm_mul, 𝓁                 ]
    _ ≤ (τ / (4 * ‖s‖)) / (3 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
    _ = τ / (3 * ‖s‖) := by ring

/-- Exact saddle-point factorization of `vertIntegrand t n s z` around `s_n = s + L / (2 * A(s))`. -/
lemma vertIntegrand_master_eq {t : ℝ} (ht : t < 0) (n : ℕ) {s z : ℂ}
    (hgam_s : gammaFactor s ≠ 0)
    (h4s_ne : 4 * s + ((-t : ℝ) : ℂ) ≠ 0) (hs0 : s ≠ 0) :
    let L : ℂ := (𝒢        ((n : ℝ) + 1) : ℂ)
    let s_n : ℂ := s + L / (2 * A_param t s)
    let E_lin : ℂ := ((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) * (z - s) +
      (1 / (4 * s)) * (z - s) ^ 2
    vertIntegrand t n s z =
      gamma_t t s * f_tn t n s *
        𝒞           (((-t : ℝ) : ℂ) ^ 2 * L ^ 2 / (4 * (4 * s + ((-t : ℝ) : ℂ)))) *
        (gammaFactor z / (gammaFactor s * 𝒞           E_lin)) *
        𝒞           (A_param t s * (z - s_n) ^ 2) := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  intro L s_n E_lin
  unfold vertIntegrand gamma_t f_tn
  have hexp_E_ne : 𝒞           E_lin ≠ 0 := 𝓘                   _
  have hcancel : gammaFactor s * 𝒞           ((s - J_t t s) ^ 2 / (τ : ℂ)) *
      𝒞           (((t : ℂ) / 4) * L ^ 2 - s * L) *
      𝒞           ((τ : ℂ) ^ 2 * L ^ 2 / (4 * (4 * s + (τ : ℂ)))) *
      (gammaFactor z / (gammaFactor s * 𝒞           E_lin)) *
      𝒞           (A_param t s * (z - s_n) ^ 2) =
      gammaFactor z *
        (𝒞           ((s - J_t t s) ^ 2 / (τ : ℂ)) *
          𝒞           (((t : ℂ) / 4) * L ^ 2 - s * L) *
          𝒞           ((τ : ℂ) ^ 2 * L ^ 2 / (4 * (4 * s + (τ : ℂ)))) *
          𝒞           (A_param t s * (z - s_n) ^ 2) / 𝒞           E_lin) := by
    field_simp
  dsimp [τ] at hcancel hτne h4s_ne ⊢
  rw [hcancel]
  simp_rw [← 𝒶              , ← 𝔔              ]
  rw [mul_assoc (gammaFactor z), ← 𝒶              ]
  congr 2
  dsimp [s_n, E_lin, L]
  unfold J_t A_param
  have ht_eq : (t : ℂ) = -((-t : ℝ) : ℂ) := by push_cast; ring
  rw [ht_eq]
  set Λ := 𝒪           (s / 2) - (𝒢        Real.pi : ℂ)
  set Lg := (𝒢        ((n : ℝ) + 1) : ℂ)
  have h4s_ne' : s * 4 + ((-t : ℝ) : ℂ) ≠ 0 := by
    intro h0; apply h4s_ne; linear_combination h0
  field_simp
  ring

/-- Holomorphy of `vertIntegrand t n s` on the upper half-plane `{z : ℂ | 0 < z.im}`. -/
lemma differentiableOn_vertIntegrand (t : ℝ) (n : ℕ) (s : ℂ) :
    DifferentiableOn ℂ (vertIntegrand t n s) {z : ℂ | 0 < z.im} := by
  intro z hz
  refine (DifferentiableAt.differentiableWithinAt ?_)
  unfold vertIntegrand gammaFactor
  have hz_im : 0 < z.im := hz
  have hz2_slit : z / 2 ∈ 𝒸                 :=
    𝒾.mpr                         (Or.inr (by simp; linarith))
  have hd_G : DifferentiableAt ℂ (fun w : ℂ => 𝓌             (w / 2)) z :=
    DifferentiableAt.comp z (analyticOnNhd_Gamma_slitPlane (z / 2) hz2_slit).differentiableAt
      (differentiableAt_id.div_const 2)
  have hd_gam : DifferentiableAt ℂ
      (fun w : ℂ => (1 / 8 : ℂ) * w * (w - 1) *
        𝒞           (-(1 / 2 : ℂ) * (𝒢        Real.pi : ℂ) * w) * 𝓌             (w / 2)) z :=
    ((((differentiableAt_const _).mul differentiableAt_id).mul
      (differentiableAt_id.sub (differentiableAt_const _))).mul
      (((differentiableAt_const _).mul differentiableAt_id).cexp)).mul hd_G
  exact (hd_gam.mul (((differentiableAt_id.neg).mul (differentiableAt_const _)).cexp)).mul
    (((((differentiableAt_const _).sub differentiableAt_id).pow 2).div_const _).cexp)

/-- Splitting a full-line integral minus an interval integral into left and right tails. -/
lemma integral_sub_intervalIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) (a b : ℝ) :
    (∫ x : ℝ, f x) - (∫ x in a..b, f x) =
      (∫ x in Iic a, f x) + (∫ x in Ioi b, f x) := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := a) hf.integrableOn hf.integrableOn
  have h2 := intervalIntegral.integral_interval_add_Ioi (a := a) (b := b)
    hf.integrableOn hf.integrableOn
  rw [← h1, ← h2]
  abel

/-- Tail bound for `(B + 2 * u²) * exp(-c * u²)` on `(-∞, -R] ∪ (R, ∞)` when `R ≥ 1` and `c * R ≥ 4`. -/
lemma integral_poly_exp_neg_sq_tails_le {c R B : ℝ} (hc : 0 < c) (hR1 : 1 ≤ R)
    (hcR : 4 ≤ c * R) (hB : 0 ≤ B) :
    (∫ u in Iic (-R), (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2)) +
      (∫ u in Ioi R, (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2)) ≤
      2 * (B + 8) * 𝒜        (-(c / 2) * R ^ 2) := by
  -- For u ≥ R: c * u² ≥ (c/2) * R² + 2 * u, and u² ≤ 4 * exp u, so
  -- (B + 2 * u²) * exp(-c * u²) ≤ (B + 8) * exp(-(c/2) * R²) * exp(-u)!
  have hexp_u_int : IntegrableOn (fun u : ℝ => 𝒜        (-u)) (Ioi 0) := by
    by_contra H
    have hval := integral_exp_neg_Ioi_zero
    rw [integral_undef H] at hval
    norm_num at hval
  have hright_bound : ∀ u : ℝ, R ≤ u →
      (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2) ≤
        (B + 8) * 𝒜        (-(c / 2) * R ^ 2) * 𝒜        (-u) := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith
    have hu_sq : u ^ 2 ≤ 4 * 𝒜        u := by
      have h1 : 1 + u / 2 ≤ 𝒜        (u / 2) := by linarith [𝒷                   (u / 2)]
      have h2 : (1 + u / 2) ^ 2 ≤ (𝒜        (u / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (𝒜        (u / 2)) ^ 2 = 𝒜        u := by
        rw [← 𝓋               ]; congr 1; ring
      nlinarith [sq_nonneg (u / 2 - 1)]
    have hpoly : B + 2 * u ^ 2 ≤ (B + 8) * 𝒜        u := by
      have he1 : 1 ≤ 𝒜        u := 𝓮               hu0
      nlinarith
    have hcu2 : (c / 2) * R ^ 2 + 2 * u ≤ c * u ^ 2 := by
      have h1 : R ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
      have h1c : (c / 2) * R ^ 2 ≤ (c / 2) * u ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h2 : 4 * u ≤ (c * R) * u := mul_le_mul_of_nonneg_right hcR hu0
      have h3 : (c * R) * u ≤ c * u ^ 2 := by
        have := mul_le_mul_of_nonneg_left hu (mul_nonneg hc.le hu0)
        linarith
      linarith
    calc (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2)
        ≤ ((B + 8) * 𝒜        u) * 𝒜        (-((c / 2) * R ^ 2 + 2 * u)) := by
          gcongr; linarith
      _ = (B + 8) * 𝒜        (-(c / 2) * R ^ 2) * 𝒜        (-u) := by
          rw [mul_assoc, ← 𝒬           , mul_assoc (B + 8), ← 𝒬           ]
          congr 2; ring
  have hright_int_dom : IntegrableOn
      (fun u : ℝ => (B + 8) * 𝒜        (-(c / 2) * R ^ 2) * 𝒜        (-u)) (Ioi R) :=
    (hexp_u_int.mono_set (Ioi_subset_Ioi (by linarith))).const_mul _
  have hright_int : IntegrableOn (fun u : ℝ => (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2)) (Ioi R) := by
    refine hright_int_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [𝒰                   (by positivity)]
    exact hright_bound u (le_of_lt hu)
  have hright : (∫ u in Ioi R, (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2)) ≤
      (B + 8) * 𝒜        (-(c / 2) * R ^ 2) := by
    calc ∫ u in Ioi R, (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2)
        ≤ ∫ u in Ioi R, (B + 8) * 𝒜        (-(c / 2) * R ^ 2) * 𝒜        (-u) :=
          setIntegral_mono_on hright_int hright_int_dom measurableSet_Ioi fun u hu =>
            hright_bound u (le_of_lt hu)
      _ = (B + 8) * 𝒜        (-(c / 2) * R ^ 2) * ∫ u in Ioi R, 𝒜        (-u) :=
          𝒲                                _ _
      _ ≤ (B + 8) * 𝒜        (-(c / 2) * R ^ 2) * ∫ u in Ioi (0 : ℝ), 𝒜        (-u) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hexp_u_int
              (Eventually.of_forall fun u => (𝒦            _).le)
              (LE.le.eventuallyLE (Ioi_subset_Ioi (by linarith))))
            (by positivity)
      _ = (B + 8) * 𝒜        (-(c / 2) * R ^ 2) := by
          rw [integral_exp_neg_Ioi_zero, mul_one]
  have hleft_eq : (∫ u in Iic (-R), (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2)) =
      ∫ u in Ioi R, (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2) := by
    have hchg := integral_comp_neg_Iic (-R) (fun u : ℝ => (B + 2 * u ^ 2) * 𝒜        (-c * u ^ 2))
    simp only [neg_neg, even_two.neg_pow] at hchg
    exact hchg
  linarith

/-- Integrability of `(1 + |u| + |u|³) * exp(-c * u²)` on `ℝ` for `c > 0`. -/
lemma integrable_poly3_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => (1 + |u| + |u| ^ 3) * 𝒜        (-c * u ^ 2)) := by
  set U₀ : ℝ := max 2 (12 / c)
  have hU₀_pos : 0 < U₀ := by dsimp [U₀]; positivity
  set K₀ : ℝ := 1 + U₀ + U₀ ^ 3 + 30
  have hdom : Integrable (fun u : ℝ => K₀ * 𝒜        (-(c / 2) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hc)).const_mul K₀
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u => ?_)
  rw [𝒰                   (by positivity)]
  rcases le_or_gt |u| U₀ with hu | hu
  · have h1 : 1 + |u| + |u| ^ 3 ≤ K₀ := by
      have hp : |u| ^ 3 ≤ U₀ ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
      dsimp [K₀]; linarith
    have h2 : 𝒜        (-c * u ^ 2) ≤ 𝒜        (-(c / 2) * u ^ 2) :=
      𝒩.mpr               (by nlinarith [sq_nonneg u])
    exact mul_le_mul h1 h2 (𝒦            _).le (by dsimp [K₀]; positivity)
  · -- For |u| > U₀ ≥ max 2 (12/c): (c/2) * u² ≥ 6 * |u|, and (1 + |u|/2)^3 ≤ exp(3*|u|/2) ≤ exp(2*|u|)!
    have hu2 : 2 ≤ |u| := (le_max_left 2 (12 / c)).trans hu.le
    have hcu : 12 ≤ c * |u| := by
      have := (le_max_right 2 (12 / c)).trans hu.le
      have := (div_le_iff₀ hc).mp this
      linarith
    have hcu2 : 6 * |u| ≤ (c / 2) * u ^ 2 := by
      have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
      have := mul_le_mul_of_nonneg_right hcu (abs_nonneg u)
      nlinarith
    have hU₀_ge2 : 2 ≤ U₀ := le_max_left 2 (12 / c)
    have h30K : (30 : ℝ) ≤ K₀ := by
      dsimp [K₀]; linarith [hU₀_pos, pow_pos hU₀_pos 3]
    have hexp_cub : 1 + |u| + |u| ^ 3 ≤ 30 * 𝒜        (6 * |u|) := by
      have hb : 1 + |u| ≤ 𝒜        |u| := by linarith [𝒷                   |u|]
      have hb3 : (1 + |u|) ^ 3 ≤ (𝒜        |u|) ^ 3 := pow_le_pow_left₀ (by positivity) hb 3
      have hbeq : (𝒜        |u|) ^ 3 = 𝒜        (3 * |u|) := by
        rw [← 𝓋               ]; congr 1
      have hle6 : 𝒜        (3 * |u|) ≤ 𝒜        (6 * |u|) :=
        𝒩.mpr               (by linarith)
      have hpoly : 1 + |u| + |u| ^ 3 ≤ (1 + |u|) ^ 3 := by nlinarith [abs_nonneg u]
      nlinarith [𝒦            (6 * |u|)]
    calc (1 + |u| + |u| ^ 3) * 𝒜        (-c * u ^ 2)
        ≤ (30 * 𝒜        (6 * |u|)) * 𝒜        (-(c / 2) * u ^ 2 - 6 * |u|) := by
          gcongr; linarith
      _ = 30 * 𝒜        (-(c / 2) * u ^ 2) := by
          rw [mul_assoc, ← 𝒬           ]; ring_nf
      _ ≤ K₀ * 𝒜        (-(c / 2) * u ^ 2) := by gcongr

/-- Step A of contour approximation: truncating the `Re z = 2` integral of `vertIntegrand`
to `[s.im - s.im^(2/3), s.im + s.im^(2/3)]`. -/
lemma vertIntegrand_two_tail_le {t X : ℝ} (ht : t < 0) (hX : 0 < X)
    {s : ℂ} (hy_pos : 0 < s.im)
    (hy23_big : 8 * (-t) + 100 ≤ (s.im) ^ (2 / 3 : ℝ))
    (hy35_X : 10 * (X + 4 * (-t) + 10) ≤ (s.im) ^ (3 / 5 : ℝ))
    (hy215_big : 400 * ((-t) + 1) ≤ (s.im) ^ (2 / 15 : ℝ))
    (hdom1 : (1 / 𝒥         (Real.pi * (-t))) * (2 * (12 + 2 * (s.im) ^ 2)) ≤
      (1 / 2 : ℝ) * 𝒜        ((s.im) ^ (4 / 3 : ℝ) / (24 * (-t))))
    (hw_im_sub : |(J_t t s).im - s.im| ≤ -t)
    (hw_re_bound : |(J_t t s).re| ≤ (s.im) ^ (3 / 5 : ℝ))
    (n : ℕ) :
    ‖((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
      ((∫ v : ℝ, vertIntegrand t n s (2 + I * (v : ℂ))) -
        (∫ v in (s.im - (s.im) ^ (2 / 3 : ℝ))..(s.im + (s.im) ^ (2 / 3 : ℝ)),
          vertIntegrand t n s (2 + I * (v : ℂ))))‖ ≤
      (1 / 2 : ℝ) * 𝒜        (-((s.im) ^ (2 / 3 : ℝ)) ^ 2 / (6 * (-t))) := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  set y := s.im
  set w := J_t t s
  set R := y ^ (2 / 3 : ℝ)
  set L := 𝒢        ((n : ℝ) + 1)
  have hL_nonneg : 0 ≤ L := 𝓐               (by
    have hn0 := 𝒽               (α := ℝ) n
    linarith only [hn0])
  have hy65_le_43 : 400 * (τ + 1) * y ^ (6 / 5 : ℝ) ≤ R ^ 2 := by
    have hR2 : R ^ 2 = y ^ (4 / 3 : ℝ) := by
      dsimp [R]; rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
    have hadd : y ^ (6 / 5 : ℝ) * y ^ (2 / 15 : ℝ) = y ^ (4 / 3 : ℝ) := by
      rw [← 𝓇             hy_pos]; norm_num
    rw [hR2, ← hadd, mul_comm (400 * (τ + 1))]
    exact mul_le_mul_of_nonneg_left hy215_big (𝓃                hy_pos.le _)
  have hy35_sq : (y ^ (3 / 5 : ℝ)) ^ 2 = y ^ (6 / 5 : ℝ) := by
    rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
  set g2 : ℝ → ℂ := fun u => vertIntegrand t n s (2 + I * ((u + y : ℝ) : ℂ))
  have hg2_bound : ∀ u : ℝ,
      ‖g2 u‖ ≤ 𝒜        (((w.re - 2) ^ 2 + τ ^ 2) / τ) *
        ((4 + 2 * y ^ 2 + 2 * u ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2)) := by
    intro u
    dsimp [g2]
    unfold vertIntegrand
    rw [norm_mul, norm_mul, 𝒵               , 𝒵               ]
    have hgam2 := norm_gammaFactor_two_add_I (u + y)
    have hpoly : 4 + (u + y) ^ 2 ≤ 4 + 2 * y ^ 2 + 2 * u ^ 2 := by
      have hsq_uy := sq_nonneg (u - y)
      nlinarith only [hsq_uy]
    have hexpL : (-(2 + I * ((u + y : ℝ) : ℂ)) * (L : ℂ)).re ≤ 0 := by
      have : (-(2 + I * ((u + y : ℝ) : ℂ)) * (L : ℂ)).re = -2 * L := by simp
      rw [this]; linarith only [hL_nonneg]
    have hexpL_le1 : 𝒜        ((-(2 + I * ((u + y : ℝ) : ℂ)) * (L : ℂ)).re) ≤ 1 :=
      𝓅.mpr                   hexpL
    have hre_quad : ((w - (2 + I * ((u + y : ℝ) : ℂ))) ^ 2 / (τ : ℂ)).re ≤
        ((w.re - 2) ^ 2 + τ ^ 2) / τ + (-(1 / (2 * τ)) * u ^ 2) := by
      have hre_eq : ((w - (2 + I * ((u + y : ℝ) : ℂ))) ^ 2 / (τ : ℂ)).re =
          ((w.re - 2) ^ 2 - (w.im - y - u) ^ 2) / τ := by
        rw [div_eq_mul_inv, show ((τ : ℂ))⁻¹ = ((τ⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sq, mul_re]
        simp
        ring
      rw [hre_eq]
      have hsq_u : (1 / 2 : ℝ) * u ^ 2 - (w.im - y) ^ 2 ≤ (w.im - y - u) ^ 2 := by
        have hsq_aux := sq_nonneg (u - 2 * (w.im - y))
        nlinarith only [hsq_aux]
      have hw_im_sq : (w.im - y) ^ 2 ≤ τ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hw_im_sub 2
        rwa [sq_abs] at this
      have hnum : (w.re - 2) ^ 2 - (w.im - y - u) ^ 2 ≤
          ((w.re - 2) ^ 2 + τ ^ 2) - (1 / 2 : ℝ) * u ^ 2 := by linarith only [hsq_u, hw_im_sq]
      calc ((w.re - 2) ^ 2 - (w.im - y - u) ^ 2) / τ
          ≤ (((w.re - 2) ^ 2 + τ ^ 2) - (1 / 2 : ℝ) * u ^ 2) / τ :=
            div_le_div_of_nonneg_right hnum hτ.le
        _ = ((w.re - 2) ^ 2 + τ ^ 2) / τ + (-(1 / (2 * τ)) * u ^ 2) := by ring
    calc ‖gammaFactor (2 + I * ((u + y : ℝ) : ℂ))‖ *
          𝒜        ((-(2 + I * ((u + y : ℝ) : ℂ)) * (L : ℂ)).re) *
          𝒜        (((w - (2 + I * ((u + y : ℝ) : ℂ))) ^ 2 / ((-t : ℝ) : ℂ)).re)
        ≤ (4 + 2 * y ^ 2 + 2 * u ^ 2) * 1 *
            𝒜        (((w.re - 2) ^ 2 + τ ^ 2) / τ + (-(1 / (2 * τ)) * u ^ 2)) := by
          dsimp [τ]
          exact mul_le_mul
            (mul_le_mul (hgam2.trans hpoly) hexpL_le1 (𝒦            _).le (by positivity))
            (𝒩.mpr               hre_quad) (𝒦            _).le (by positivity)
      _ = 𝒜        (((w.re - 2) ^ 2 + τ ^ 2) / τ) *
            ((4 + 2 * y ^ 2 + 2 * u ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2)) := by
          rw [𝒬           ]; ring
  have hg2_int : Integrable g2 := by
    have hc : 0 < 1 / (2 * τ) := by positivity
    have h1 : Integrable (fun u : ℝ => (4 + 2 * y ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2)) :=
      (integrable_exp_neg_mul_sq hc).const_mul _
    have h2 : Integrable (fun u : ℝ => 2 * (u ^ 2 * 𝒜        (-(1 / (2 * τ)) * u ^ 2))) := by
      refine ((integrable_poly3_exp_neg_sq hc).const_mul 2).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u => ?_)
      rw [𝒰                   (by positivity)]
      gcongr
      have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      rw [hsq]
      have hsq1 := sq_nonneg (|u| - 1)
      have habs0 := abs_nonneg u
      nlinarith only [hsq1, habs0]
    have hdom : Integrable (fun u : ℝ => 𝒜        (((w.re - 2) ^ 2 + τ ^ 2) / τ) *
        ((4 + 2 * y ^ 2 + 2 * u ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2))) := by
      refine ((h1.add h2).const_mul (𝒜        (((w.re - 2) ^ 2 + τ ^ 2) / τ))).congr
        (Eventually.of_forall fun u => ?_)
      simp only [Pi.add_apply]; ring
    have hg2_cont : Continuous g2 := by
      dsimp [g2]
      unfold vertIntegrand
      refine (Continuous.mul ?_ (by fun_prop)).mul (by fun_prop)
      unfold gammaFactor
      have hc_z : Continuous (fun u : ℝ => (2 : ℂ) + I * ((u + y : ℝ) : ℂ)) := by fun_prop
      set f_div2 : ℝ → ℂ := fun u => ((2 : ℂ) + I * ((u + y : ℝ) : ℂ)) / 2
      have hc_f2 : Continuous f_div2 := hc_z.div_const 2
      have hc_G : Continuous (fun u : ℝ => 𝓌             (f_div2 u)) := by
        rw [continuous_iff_continuousAt]
        intro u
        have hslit : f_div2 u ∈ 𝒸                 :=
          𝒾.mpr                         (Or.inl (by dsimp [f_div2]; simp))
        exact (analyticOnNhd_Gamma_slitPlane (f_div2 u) hslit).continuousAt.comp hc_f2.continuousAt
      exact ((((continuous_const.mul hc_z).mul (hc_z.sub continuous_const)).mul
        ((continuous_const.mul hc_z).cexp)).mul hc_G)
    exact hdom.mono' hg2_cont.aestronglyMeasurable (Eventually.of_forall hg2_bound)
  have hchg_all : (∫ v : ℝ, vertIntegrand t n s (2 + I * (v : ℂ))) = ∫ u : ℝ, g2 u :=
    (integral_add_right_eq_self (fun v : ℝ => vertIntegrand t n s (2 + I * (v : ℂ))) y).symm
  have hchg_int : (∫ v in (y - R)..(y + R), vertIntegrand t n s (2 + I * (v : ℂ))) =
      ∫ u in (-R)..R, g2 u := by
    have := intervalIntegral.integral_comp_add_right
      (fun v : ℝ => vertIntegrand t n s (2 + I * (v : ℂ))) y (a := -R) (b := R)
    have ha : -R + y = y - R := by ring
    have hb : R + y = y + R := by ring
    rw [ha, hb] at this
    exact this.symm
  rw [hchg_all, hchg_int, integral_sub_intervalIntegral_eq hg2_int (-R) R,
    norm_mul, 𝒯                , 𝒰                   (by positivity)]
  have hc : 0 < 1 / (2 * τ) := by positivity
  have hR1 : 1 ≤ R := by dsimp [R]; linarith only [hy23_big, hτ]
  have hcR : 4 ≤ (1 / (2 * τ)) * R := by
    dsimp [R]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith only [hy23_big]
  set Kw := 𝒜        (((w.re - 2) ^ 2 + τ ^ 2) / τ)
  have hmaj_int : Integrable (fun u : ℝ =>
      (4 + 2 * y ^ 2 + 2 * u ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2)) := by
    have h1 : Integrable (fun u : ℝ => (4 + 2 * y ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2)) :=
      (integrable_exp_neg_mul_sq hc).const_mul _
    have h2 : Integrable (fun u : ℝ => 2 * (u ^ 2 * 𝒜        (-(1 / (2 * τ)) * u ^ 2))) := by
      refine ((integrable_poly3_exp_neg_sq hc).const_mul 2).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u => ?_)
      rw [𝒰                   (by positivity)]
      gcongr
      rw [← sq_abs u]
      have hsq1 := sq_nonneg (|u| - 1)
      have habs0 := abs_nonneg u
      nlinarith only [hsq1, habs0]
    exact (h1.add h2).congr (Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring)
  have htails_norm : ‖(∫ u in Iic (-R), g2 u) + (∫ u in Ioi R, g2 u)‖ ≤
      Kw * (2 * (12 + 2 * y ^ 2) * 𝒜        (-R ^ 2 / (4 * τ))) := by
    calc ‖(∫ u in Iic (-R), g2 u) + (∫ u in Ioi R, g2 u)‖
        ≤ ‖∫ u in Iic (-R), g2 u‖ + ‖∫ u in Ioi R, g2 u‖ := norm_add_le _ _
      _ ≤ (∫ u in Iic (-R), ‖g2 u‖) + (∫ u in Ioi R, ‖g2 u‖) :=
          add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
      _ ≤ (∫ u in Iic (-R), Kw * ((4 + 2 * y ^ 2 + 2 * u ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2))) +
            (∫ u in Ioi R, Kw * ((4 + 2 * y ^ 2 + 2 * u ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2))) :=
          add_le_add
            (integral_mono hg2_int.norm.integrableOn (hmaj_int.const_mul Kw).integrableOn hg2_bound)
            (integral_mono hg2_int.norm.integrableOn (hmaj_int.const_mul Kw).integrableOn hg2_bound)
      _ = Kw * ((∫ u in Iic (-R), (4 + 2 * y ^ 2 + 2 * u ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2)) +
            (∫ u in Ioi R, (4 + 2 * y ^ 2 + 2 * u ^ 2) * 𝒜        (-(1 / (2 * τ)) * u ^ 2))) := by
          rw [𝒲                               , 𝒲                               , ← mul_add]
      _ ≤ Kw * (2 * (4 + 2 * y ^ 2 + 8) * 𝒜        (-((1 / (2 * τ)) / 2) * R ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (integral_poly_exp_neg_sq_tails_le hc hR1 hcR (by positivity))
            (𝒦            _).le
      _ = Kw * (2 * (12 + 2 * y ^ 2) * 𝒜        (-R ^ 2 / (4 * τ))) := by
          congr 2
          · ring
          · congr 1; ring
  have hKw_le : Kw ≤ 𝒜        (R ^ 2 / (24 * τ)) := by
    dsimp [Kw]
    apply 𝒩.mpr              
    rw [div_le_div_iff₀ hτ (by positivity)]
    have hw2 : (w.re - 2) ^ 2 ≤ 4 * y ^ (6 / 5 : ℝ) := by
      have h1 : |w.re - 2| ≤ 2 * y ^ (3 / 5 : ℝ) := by
        have := (abs_sub w.re 2).trans (add_le_add hw_re_bound (le_of_eq (by norm_num : |(2 : ℝ)| = 2)))
        linarith only [this, hy35_X, hX, hτ]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      calc (w.re - 2) ^ 2 ≤ 4 * (y ^ (3 / 5 : ℝ)) ^ 2 := by linarith only [h2]
        _ = 4 * y ^ (6 / 5 : ℝ) := by rw [hy35_sq]
    have hτ2_le : τ ^ 2 ≤ τ * y ^ (6 / 5 : ℝ) := by
      have hy65_ge : τ ≤ y ^ (6 / 5 : ℝ) := by
        have h1 : 1 ≤ y ^ (3 / 5 : ℝ) := by linarith only [hy35_X, hX, hτ]
        have h2 : τ ≤ y ^ (3 / 5 : ℝ) := by linarith only [hy35_X, hX, hτ]
        rw [← hy35_sq]; nlinarith only [h1, h2]
      rw [sq]; exact mul_le_mul_of_nonneg_left hy65_ge hτ.le
    have hy65_pos : 0 < y ^ (6 / 5 : ℝ) := 𝒿                    hy_pos (6 / 5 : ℝ)
    nlinarith only [hw2, hτ2_le, hy65_le_43, hy65_pos, hτ]
  calc (1 / 𝒥         (Real.pi * τ)) * ‖(∫ u in Iic (-R), g2 u) + (∫ u in Ioi R, g2 u)‖
      ≤ (1 / 𝒥         (Real.pi * τ)) *
          (𝒜        (R ^ 2 / (24 * τ)) * (2 * (12 + 2 * y ^ 2) * 𝒜        (-R ^ 2 / (4 * τ)))) :=
        mul_le_mul_of_nonneg_left
          (htails_norm.trans (mul_le_mul_of_nonneg_right hKw_le (by positivity)))
          (by positivity)
    _ = ((1 / 𝒥         (Real.pi * τ)) * (2 * (12 + 2 * y ^ 2))) *
          𝒜        (-5 * R ^ 2 / (24 * τ)) := by
        have : 𝒜        (R ^ 2 / (24 * τ)) * 𝒜        (-R ^ 2 / (4 * τ)) =
            𝒜        (-5 * R ^ 2 / (24 * τ)) := by
          rw [← 𝒬           ]; congr 1; ring
        calc _ = ((1 / 𝒥         (Real.pi * τ)) * (2 * (12 + 2 * y ^ 2))) *
              (𝒜        (R ^ 2 / (24 * τ)) * 𝒜        (-R ^ 2 / (4 * τ))) := by ring
          _ = _ := by rw [this]
    _ ≤ ((1 / 2 : ℝ) * 𝒜        (y ^ (4 / 3 : ℝ) / (24 * τ))) *
          𝒜        (-5 * R ^ 2 / (24 * τ)) :=
        mul_le_mul_of_nonneg_right hdom1 (𝒦            _).le
    _ = (1 / 2 : ℝ) * 𝒜        (-R ^ 2 / (6 * τ)) := by
        have hR2 : y ^ (4 / 3 : ℝ) = R ^ 2 := by
          dsimp [R]; rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
        rw [hR2, mul_assoc, ← 𝒬           ]; congr 2; ring

/-- Contour-shift approximation of `I_tn t n (J_t t s)` for `(-t) * log(n+1) ≤ s.im ^ (3/5)`
via Cauchy's rectangle theorem on `[2, s_n.re] × [y - y^(2/3), y + y^(2/3)]`. -/
lemma exists_I_tn_contour_approx {t : ℝ} (ht : t < 0) (X : ℝ) (hX : 0 < X) :
    ∃ Y_c : ℝ, 100 ≤ Y_c ∧ ∀ s : ℂ, Y_c ≤ s.im → |s.re| ≤ X →
      ∀ n : ℕ, (-t) * 𝒢        ((n : ℝ) + 1) ≤ (s.im) ^ (3 / 5 : ℝ) →
        let L : ℝ := 𝒢        ((n : ℝ) + 1)
        let s_n : ℂ := s + (L : ℂ) / (2 * A_param t s)
        let δ_n : ℝ := s_n.im - s.im
        |δ_n| ≤ 1 ∧
          ‖I_tn t n (J_t t s) -
              ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
                ∫ u in (-(s.im) ^ (2 / 3 : ℝ) - δ_n)..((s.im) ^ (2 / 3 : ℝ) - δ_n),
                  vertIntegrand t n s (s_n + I * (u : ℂ))‖ ≤
            𝒜        (-(s.im) ^ (4 / 3 : ℝ) / (6 * (-t))) := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  obtain ⟨Y_up, hY_up100, hgam_up⟩ := exists_norm_gammaFactor_le_one_of_upper
  -- Use `Filter.atTop` to select `Y_c` cleanly!
  suffices hev : ∀ᶠ y : ℝ in atTop, ∀ s : ℂ, s.im = y → |s.re| ≤ X →
      ∀ n : ℕ, τ * 𝒢        ((n : ℝ) + 1) ≤ y ^ (3 / 5 : ℝ) →
        let L : ℝ := 𝒢        ((n : ℝ) + 1)
        let s_n : ℂ := s + (L : ℂ) / (2 * A_param t s)
        let δ_n : ℝ := s_n.im - y
        |δ_n| ≤ 1 ∧
          ‖I_tn t n (J_t t s) -
              ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
                ∫ u in (-y ^ (2 / 3 : ℝ) - δ_n)..(y ^ (2 / 3 : ℝ) - δ_n),
                  vertIntegrand t n s (s_n + I * (u : ℂ))‖ ≤
            𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) by
    obtain ⟨Y₀, hY₀⟩ := 𝓴.mp                       hev
    refine ⟨max Y₀ 100, le_max_right _ _, fun s hs hx n hn => ?_⟩
    exact hY₀ s.im ((le_max_left _ _).trans hs) s rfl hx n hn
  -- Asymptotic dominance ingredients as `y → ∞`:
  have hr23 : Tendsto (fun y : ℝ => y ^ (2 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hr13 : Tendsto (fun y : ℝ => y ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hr25 : Tendsto (fun y : ℝ => y ^ (2 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hr215 : Tendsto (fun y : ℝ => y ^ (2 / 15 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hr35 : Tendsto (fun y : ℝ => y ^ (3 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hr15 : Tendsto (fun y : ℝ => y ^ (1 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  -- Also `2 * (20 + 2 * y²) * (1 / √(π * τ)) ≤ exp(y^(4/3) / (24 * τ))` eventually:
  have hexp_dom1 : ∀ᶠ y : ℝ in atTop,
      (1 / 𝒥         (Real.pi * τ)) * (2 * (12 + 2 * y ^ 2)) ≤
        (1 / 2 : ℝ) * 𝒜        (y ^ (4 / 3 : ℝ) / (24 * τ)) := by
    filter_upwards [eventually_ge_atTop 100,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop
        (30000 * τ ^ 2 * (1 / 𝒥         (Real.pi * τ) + 1))] with y hy100 hy_big
    have hy_pos : 0 < y := by linarith
    set u := y ^ (4 / 3 : ℝ) / (24 * τ)
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hexp_u : u ^ 2 / 4 ≤ 𝒜        u := by
      have h1 : 1 + u / 2 ≤ 𝒜        (u / 2) := by linarith [𝒷                   (u / 2)]
      have h2 : (1 + u / 2) ^ 2 ≤ (𝒜        (u / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (𝒜        (u / 2)) ^ 2 = 𝒜        u := by
        rw [← 𝓋               ]; congr 1; ring
      nlinarith [hu_pos]
    have hy83 : (y ^ (4 / 3 : ℝ)) ^ 2 = y ^ 2 * y ^ (2 / 3 : ℝ) := by
      rw [← 𝒴                , ← 𝓂             hy_pos.le,
        ← 𝒴                 y 2, ← 𝓇             hy_pos]
      norm_num
    have hu_sq : u ^ 2 = y ^ 2 * (y ^ (2 / 3 : ℝ) / (576 * τ ^ 2)) := by
      dsimp [u]; rw [div_pow, hy83]; ring
    have hquot : 8 * (1 / 𝒥         (Real.pi * τ) + 1) * 5 ≤ y ^ (2 / 3 : ℝ) / (576 * τ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 8 * (1 / 𝒥         (Real.pi * τ) + 1) * 5 * (576 * τ ^ 2) =
          23040 * (τ ^ 2 * (1 / 𝒥         (Real.pi * τ) + 1)) := by ring
      have h2 : 24000 * (τ ^ 2 * (1 / 𝒥         (Real.pi * τ) + 1)) ≤ y ^ (2 / 3 : ℝ) := by
        have hp : 0 ≤ τ ^ 2 * (1 / 𝒥         (Real.pi * τ) + 1) := by positivity
        linarith
      have hp : 0 ≤ τ ^ 2 * (1 / 𝒥         (Real.pi * τ) + 1) := by positivity
      linarith
    have h12 : 2 * (12 + 2 * y ^ 2) ≤ 5 * y ^ 2 := by nlinarith
    have hc_le : 0 < 1 / 𝒥         (Real.pi * τ) := by positivity
    nlinarith
  have hexp_dom2 : ∀ᶠ y : ℝ in atTop,
      (1 / 𝒥         (Real.pi * τ)) * (4 * y) ≤
        (1 / 2 : ℝ) * 𝒜        (y ^ (4 / 3 : ℝ) / (12 * τ)) := by
    filter_upwards [eventually_ge_atTop 100,
      hr13.eventually_ge_atTop (100 * τ * (1 / 𝒥         (Real.pi * τ) + 1))] with y hy100 hy13
    have hy_pos : 0 < y := by linarith
    have hy43 : y * y ^ (1 / 3 : ℝ) = y ^ (4 / 3 : ℝ) := by
      have h1 : y ^ (1 : ℝ) * y ^ (1 / 3 : ℝ) = y ^ ((1 : ℝ) + 1 / 3) :=
        (𝓇             hy_pos 1 (1 / 3)).symm
      rw [𝓦            ] at h1; norm_num at h1; exact h1
    have hu : 8 * (1 / 𝒥         (Real.pi * τ) + 1) * y ≤ y ^ (4 / 3 : ℝ) / (12 * τ) := by
      rw [le_div_iff₀ (by positivity), ← hy43]
      have hmul := mul_le_mul_of_nonneg_left hy13 hy_pos.le
      have hp : 0 ≤ y * (τ * (1 / 𝒥         (Real.pi * τ) + 1)) := by positivity
      have heq1 : 8 * (1 / 𝒥         (Real.pi * τ) + 1) * y * (12 * τ) =
          96 * (y * (τ * (1 / 𝒥         (Real.pi * τ) + 1))) := by ring
      have heq2 : y * (100 * τ * (1 / 𝒥         (Real.pi * τ) + 1)) =
          100 * (y * (τ * (1 / 𝒥         (Real.pi * τ) + 1))) := by ring
      linarith
    have hexp_lin : y ^ (4 / 3 : ℝ) / (12 * τ) ≤ 𝒜        (y ^ (4 / 3 : ℝ) / (12 * τ)) := by
      linarith [𝒷                   (y ^ (4 / 3 : ℝ) / (12 * τ))]
    have hc_pos : 0 < 1 / 𝒥         (Real.pi * τ) := by positivity
    nlinarith
  filter_upwards [eventually_ge_atTop (max (τ + 2 * X + 200) (2 * Y_up)),
    hr23.eventually_ge_atTop (8 * τ + 100),
    hr13.eventually_ge_atTop 10,
    hr25.eventually_ge_atTop (τ + 10),
    hr35.eventually_ge_atTop (10 * (X + 4 * τ + 10)),
    hr15.eventually_ge_atTop (10 * (τ + 1)),
    hr215.eventually_ge_atTop (400 * (τ + 1)),
    hexp_dom1, hexp_dom2] with
    y hy_base hy23_big hy13_10 hy25_τ hy35_X hy15_τ hy215_big hdom1 hdom2
    s hs_im hx n hn_cut
  intro L s_n δ_n
  have hy_pos : 0 < y := by
    have : τ + 2 * X + 200 ≤ y := (le_max_left _ _).trans hy_base
    linarith
  have hy_Y_up : 2 * Y_up ≤ y := (le_max_right _ _).trans hy_base
  have hy_τX : τ + 2 * X + 200 ≤ y := (le_max_left _ _).trans hy_base
  have hs_im_ge : -t + 100 ≤ s.im := by rw [hs_im]; dsimp [τ] at hy_τX; linarith
  obtain ⟨hA_re, hA_ne, hinv_A_le, h4s_ne⟩ := A_param_estimates ht hs_im_ge
  have hL_nonneg : 0 ≤ L := 𝓐               (by linarith [𝒽               (α := ℝ) n])
  -- 1. Prove `|δ_n| ≤ 1`
  have hδ_le1 : |δ_n| ≤ 1 := by
    have hδ_eq : δ_n = L * (1 / (2 * A_param t s)).im := by
      dsimp [δ_n, s_n]
      rw [hs_im, div_eq_mul_inv, ← one_div, mul_im, ofReal_re, ofReal_im]
      ring
    have hinv_diff : 1 / (2 * A_param t s) - ((τ / 2 : ℝ) : ℂ) =
        -((τ : ℂ) ^ 2) / (2 * (4 * s + (τ : ℂ))) := by
      have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
      have hs0 : s ≠ 0 := by intro h; rw [h, zero_im] at hs_im; linarith only [hs_im, hy_pos]
      have h4s_ne' : 4 * s + (τ : ℂ) ≠ 0 := by
        dsimp [τ]; exact h4s_ne
      have h1div : 1 / (2 * A_param t s) = (2 * (τ : ℂ) * s) / (4 * s + (τ : ℂ)) := by
        rw [div_eq_div_iff (mul_ne_zero two_ne_zero hA_ne) h4s_ne']
        unfold A_param
        have hτeq : ((-t : ℝ) : ℂ) = (τ : ℂ) := rfl
        rw [hτeq]
        field_simp
        ring
      rw [h1div, show ((τ / 2 : ℝ) : ℂ) = (τ : ℂ) / 2 by push_cast; rfl,
        div_sub_div _ _ h4s_ne' two_ne_zero,
        div_eq_div_iff (mul_ne_zero h4s_ne' two_ne_zero) (mul_ne_zero two_ne_zero h4s_ne')]
      ring
    have him_eq : (1 / (2 * A_param t s)).im = (-((τ : ℂ) ^ 2) / (2 * (4 * s + (τ : ℂ)))).im := by
      have := congr_arg 𝔪          hinv_diff
      simp only [sub_im, ofReal_im, sub_zero] at this
      exact this
    have h4s_norm : 4 * y ≤ ‖4 * s + (τ : ℂ)‖ := by
      have h1 := 𝒱                      (4 * s + (τ : ℂ))
      have h2 : (4 * s + (τ : ℂ)).im = 4 * y := by simp [hs_im]
      rwa [h2, abs_of_pos (by linarith)] at h1
    have him_bound : |(1 / (2 * A_param t s)).im| ≤ τ ^ 2 / (8 * y) := by
      rw [him_eq]
      refine (𝒱                      _).trans ?_
      rw [norm_div, norm_neg, norm_pow, 𝒯                , 𝒰                   hτ.le,
        norm_mul, 𝓁                 ]
      calc τ ^ 2 / (2 * ‖4 * s + (τ : ℂ)‖)
          ≤ τ ^ 2 / (2 * (4 * y)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = τ ^ 2 / (8 * y) := by ring
    rw [hδ_eq, abs_mul, abs_of_nonneg hL_nonneg]
    have hy35_25 : y ^ (3 / 5 : ℝ) * y ^ (2 / 5 : ℝ) = y := by
      rw [← 𝓇             hy_pos]; norm_num
    have hL_y : τ * L * (τ + 10) ≤ y := by
      calc τ * L * (τ + 10) ≤ y ^ (3 / 5 : ℝ) * y ^ (2 / 5 : ℝ) :=
            mul_le_mul hn_cut hy25_τ (by positivity) (𝓃                hy_pos.le _)
        _ = y := hy35_25
    calc L * |(1 / (2 * A_param t s)).im|
        ≤ L * (τ ^ 2 / (8 * y)) := mul_le_mul_of_nonneg_left him_bound hL_nonneg
      _ = (τ * L * τ) / (8 * y) := by ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hτL0 : 0 ≤ τ * L := mul_nonneg hτ.le hL_nonneg
          have h1 : τ * L * τ ≤ τ * L * (τ + 10) :=
            mul_le_mul_of_nonneg_left (by linarith only) hτL0
          linarith only [h1, hL_y, hy_pos]
  refine ⟨hδ_le1, ?_⟩
  -- 2. Properties of `w := J_t t s` and `R := y ^ (2 / 3 : ℝ)`
  set w := J_t t s
  set R := y ^ (2 / 3 : ℝ)
  have hR_pos : 0 < R := 𝒿                    hy_pos _
  have hR_le_half_y : R ≤ y / 2 := by
    have h1 : y ^ (2 / 3 : ℝ) * y ^ (1 / 3 : ℝ) = y := by
      rw [← 𝓇             hy_pos]; norm_num
    dsimp [R]; nlinarith only [h1, hy13_10, hR_pos]
  have hw_im_sub : |w.im - y| ≤ τ := by
    have h1 : w.im - y = (τ / 4) * 𝓀           (s / 2) := by
      dsimp [w]; unfold J_t
      simp [hs_im, τ, 𝓨             ]
    rw [h1, abs_mul, abs_of_pos (by positivity)]
    have harg : |𝓀           (s / 2)| ≤ 4 :=
      (𝔢                     _).trans 𝓏.le              
    nlinarith only [harg, hτ]
  have hw_re_bound : |w.re| ≤ y ^ (3 / 5 : ℝ) := by
    have hs2_le : ‖s / 2‖ ≤ y := by
      have h1 := 𝓈                                 (s / 2)
      have h2 : |(s / 2).re| = |s.re| / 2 := by
        rw [div_ofNat_re, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have h3 : |(s / 2).im| = y / 2 := by
        rw [div_ofNat_im, hs_im, abs_div, abs_of_pos hy_pos, show |(2 : ℝ)| = 2 by norm_num]
      linarith only [h1, h2, h3, hx, hy_τX, hτ, hy_pos]
    have hs2_ge1 : 1 ≤ ‖s / 2‖ := by
      have h1 := 𝒱                      (s / 2)
      have h2 : |(s / 2).im| = y / 2 := by
        rw [div_ofNat_im, hs_im, abs_div, abs_of_pos hy_pos, show |(2 : ℝ)| = 2 by norm_num]
      linarith only [h1, h2, hy_τX, hτ, hX]
    have hlog_le : |𝒢        ‖s / 2‖| ≤ 6 * y ^ (1 / 5 : ℝ) := by
      rw [abs_of_nonneg (𝓐               hs2_ge1)]
      calc 𝒢        ‖s / 2‖ ≤ 𝒢        y := 𝓔               (by linarith only [hs2_ge1]) hs2_le
        _ ≤ 6 * y ^ (1 / 6 : ℝ) := log_le_six_rpow_one_sixth hy_pos
        _ ≤ 6 * y ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (𝒳                                (by linarith only [hy_τX, hτ, hX]) (by norm_num))
              (by norm_num)
    have hw_re_eq : w.re = s.re + (τ / 4) * (𝒢        ‖s / 2‖ - 𝒢        Real.pi) := by
      dsimp [w]; unfold J_t
      simp [τ, 𝓚             ]
    rw [hw_re_eq]
    have hlogpi : |𝒢        Real.pi| ≤ 4 := by
      have hpi3 := 𝓑               
      have hpi4 := 𝓏              
      have hlog1 := 𝓎                          𝓉          
      rw [abs_of_pos (𝓩            (by linarith only [hpi3]))]
      linarith only [hlog1, hpi4]
    have htri1 := (abs_add_le s.re ((τ / 4) * (𝒢        ‖s / 2‖ - 𝒢        Real.pi)))
    have htri2 : |(τ / 4) * (𝒢        ‖s / 2‖ - 𝒢        Real.pi)| ≤
        (τ / 4) * (6 * y ^ (1 / 5 : ℝ) + 4) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hlog_le hlogpi)) (by positivity)
    have hy15_25 : y ^ (1 / 5 : ℝ) * y ^ (2 / 5 : ℝ) = y ^ (3 / 5 : ℝ) := by
      rw [← 𝓇             hy_pos]; norm_num
    have hτy15 : τ * y ^ (1 / 5 : ℝ) ≤ (1 / 10 : ℝ) * y ^ (3 / 5 : ℝ) := by
      have hy25_eq : (y ^ (1 / 5 : ℝ)) ^ 2 = y ^ (2 / 5 : ℝ) := by
        rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
      have hy15_nn : 0 ≤ y ^ (1 / 5 : ℝ) := 𝓃                hy_pos.le _
      have hy25_10 : 10 * τ ≤ y ^ (2 / 5 : ℝ) := by
        rw [← hy25_eq]; nlinarith only [hy15_τ, hτ, hy15_nn]
      have hprod := mul_le_mul_of_nonneg_left hy25_10 hy15_nn
      rw [hy15_25] at hprod
      linarith only [hprod]
    linarith only [htri1, htri2, hx, hτy15, hy35_X, hτ, hX]
  -- Key exponent comparison `400 * (τ + 1) * y^(6/5) ≤ y^(4/3)`:
  have hy65_le_43 : 400 * (τ + 1) * y ^ (6 / 5 : ℝ) ≤ R ^ 2 := by
    have hR2 : R ^ 2 = y ^ (4 / 3 : ℝ) := by
      dsimp [R]; rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
    have hadd : y ^ (6 / 5 : ℝ) * y ^ (2 / 15 : ℝ) = y ^ (4 / 3 : ℝ) := by
      rw [← 𝓇             hy_pos]; norm_num
    rw [hR2, ← hadd, mul_comm (400 * (τ + 1))]
    exact mul_le_mul_of_nonneg_left hy215_big (𝓃                hy_pos.le _)
  have hy35_sq : (y ^ (3 / 5 : ℝ)) ^ 2 = y ^ (6 / 5 : ℝ) := by
    rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
  -- 3. Step A: Truncate `I_tn t n w` on `Re z = 2` to `[y - R, y + R]`
  have hI_vert : I_tn t n w =
      ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        ∫ v : ℝ, vertIntegrand t n s (2 + I * (v : ℂ)) :=
    I_tn_eq_vertical_integral ht n w
  have htail_2 : ‖((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
      ((∫ v : ℝ, vertIntegrand t n s (2 + I * (v : ℂ))) -
        (∫ v in (y - R)..(y + R), vertIntegrand t n s (2 + I * (v : ℂ))))‖ ≤
      (1 / 2 : ℝ) * 𝒜        (-R ^ 2 / (6 * τ)) := by
    have htA := vertIntegrand_two_tail_le ht hX (hs_im ▸ hy_pos)
      (hs_im ▸ hy23_big) (hs_im ▸ hy35_X) (hs_im ▸ hy215_big) (hs_im ▸ hdom1)
      (hs_im ▸ hw_im_sub) (hs_im ▸ hw_re_bound) n
    simpa only [hs_im] using htA
  -- 4. Step B: Shift vertical segment `[y - R, y + R]` from `Re = 2` to `Re = s_n.re` via Cauchy's rectangle theorem
  set z₁ : ℂ := (2 : ℂ) + ((y - R : ℝ) : ℂ) * I
  set z₂ : ℂ := (s_n.re : ℂ) + ((y + R : ℝ) : ℂ) * I
  have hz₁_re : z₁.re = 2 := by simp [z₁]
  have hz₁_im : z₁.im = y - R := by simp [z₁]
  have hz₂_re : z₂.re = s_n.re := by simp [z₂]
  have hz₂_im : z₂.im = y + R := by simp [z₂]
  have hrect_diff : DifferentiableOn ℂ (vertIntegrand t n s)
      (Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im) := by
    refine (differentiableOn_vertIntegrand t n s).mono fun z hz => ?_
    have him_mem : z.im ∈ uIcc (y - R) (y + R) := by simpa [hz₁_im, hz₂_im] using hz.2
    rw [uIcc_of_le (by linarith only [hR_pos])] at him_mem
    change 0 < z.im
    have him1 := him_mem.1
    linarith only [him1, hR_le_half_y, hy_pos]
  have hrect := 𝕢                                                         
    (vertIntegrand t n s) z₁ z₂ hrect_diff
  rw [hz₁_re, hz₁_im, hz₂_re, hz₂_im] at hrect
  have hsn_re_bound : |s_n.re| ≤ X + y ^ (3 / 5 : ℝ) := by
    dsimp [s_n]
    refine (abs_add_le _ _).trans ?_
    have h1 : |((L : ℂ) / (2 * A_param t s)).re| ≤ L * τ := by
      refine (𝒹                      _).trans ?_
      rw [div_eq_mul_inv, ← one_div, norm_mul, 𝒯                , 𝒰                   hL_nonneg]
      exact mul_le_mul_of_nonneg_left hinv_A_le hL_nonneg
    linarith only [hx, h1, hn_cut]
  -- Bound `‖vertIntegrand t n s (x + (y ± R) * I)‖` on BOTH horizontal segments!
  have hhoriz_bound : ∀ (σ : ℝ) (hσ : σ = y - R ∨ σ = y + R) (x : ℝ)
      (hx_mem : x ∈ uIoc 2 s_n.re),
      ‖vertIntegrand t n s ((x : ℂ) + (σ : ℂ) * I)‖ ≤ 𝒜        (-R ^ 2 / (4 * τ)) := by
    intro σ hσ x hx_mem
    have hx_cc : x ∈ uIcc 2 s_n.re := uIoc_subset_uIcc hx_mem
    have hy35_nn : 0 ≤ y ^ (3 / 5 : ℝ) := 𝓃                hy_pos.le (3 / 5 : ℝ)
    have hx_abs : |x| ≤ X + 2 + y ^ (3 / 5 : ℝ) := by
      have hsn_le := le_abs_self s_n.re
      have hsn_neg := neg_abs_le s_n.re
      rcases mem_uIcc.mp hx_cc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨by linarith only [h1, hX, hy35_nn],
          by linarith only [h2, hsn_le, hsn_re_bound]⟩
      · exact abs_le.mpr ⟨by linarith only [h1, hsn_neg, hsn_re_bound],
          by linarith only [h2, hX, hy35_nn]⟩
    set z := (x : ℂ) + (σ : ℂ) * I
    have hz_re : z.re = x := by simp [z]
    have hz_im : z.im = σ := by simp [z]
    have hσ_ge : y / 2 ≤ σ := by
      rcases hσ with rfl | rfl <;> linarith only [hR_le_half_y, hR_pos]
    have hz_im_Y : Y_up ≤ z.im := by rw [hz_im]; linarith only [hσ_ge, hy_Y_up, hy_pos]
    have hz_re_im : |z.re| ≤ z.im ^ (2 / 3 : ℝ) := by
      rw [hz_re, hz_im]
      -- Since σ ≥ y / 2, σ^(2/3) ≥ (y / 2)^(2/3) ≥ y^(2/3) / 4, while X + 2 + y^(3/5) ≤ y^(2/3) / 4!
      have hhalf23 : y ^ (2 / 3 : ℝ) / 4 ≤ (y / 2) ^ (2 / 3 : ℝ) := by
        rw [𝖉             hy_pos.le two_pos.le]
        have h2_le4 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
          have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            𝒳                                one_le_two (by norm_num)
          simpa using this.trans (by norm_num)
        exact div_le_div_of_nonneg_left (𝓃                hy_pos.le _)
          (𝒿                    two_pos _) h2_le4
      have hσ23 : (y / 2) ^ (2 / 3 : ℝ) ≤ σ ^ (2 / 3 : ℝ) :=
        𝓛                 (by positivity) hσ_ge (by norm_num)
      have hy35_le_23 : X + 2 + y ^ (3 / 5 : ℝ) ≤ y ^ (2 / 3 : ℝ) / 4 := by
        have h1 : y ^ (3 / 5 : ℝ) * y ^ (1 / 15 : ℝ) = y ^ (2 / 3 : ℝ) := by
          rw [← 𝓇             hy_pos]; norm_num
        have hy115 : 8 ≤ y ^ (1 / 15 : ℝ) := by
          have hsq : (y ^ (1 / 15 : ℝ)) ^ 2 = y ^ (2 / 15 : ℝ) := by
            rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
          have hy115_nn : 0 ≤ y ^ (1 / 15 : ℝ) := 𝓃                hy_pos.le (1 / 15 : ℝ)
          nlinarith only [hsq, hy215_big, hτ, hy115_nn]
        have hprod := mul_le_mul_of_nonneg_left hy115 hy35_nn
        rw [h1] at hprod
        linarith only [hprod, hy35_X, hX, hτ]
      linarith only [hx_abs, hy35_le_23, hhalf23, hσ23]
    have hgam1 : ‖gammaFactor z‖ ≤ 1 := hgam_up z hz_im_Y hz_re_im
    unfold vertIntegrand
    rw [norm_mul, norm_mul, 𝒵               , 𝒵               ]
    have hexp_re : (-z * (L : ℂ)).re + ((w - z) ^ 2 / ((-t : ℝ) : ℂ)).re ≤
        -R ^ 2 / (4 * τ) := by
      have hr1 : (-z * (L : ℂ)).re = -x * L := by simp [hz_re]
      have hr2 : ((w - z) ^ 2 / ((-t : ℝ) : ℂ)).re =
          ((w.re - x) ^ 2 - (w.im - σ) ^ 2) / τ := by
        dsimp [τ]
        rw [div_eq_mul_inv, show (((-t : ℝ) : ℂ))⁻¹ = (((-t)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sq, mul_re]
        simp only [sub_re, hz_re, sub_im, hz_im]
        ring
      rw [hr1, hr2]
      have hxL : -x * L ≤ (X + 2 + y ^ (3 / 5 : ℝ)) * (y ^ (3 / 5 : ℝ) / τ) := by
        have hx_neg : -x ≤ |x| := neg_le_abs x
        have hL_div : L ≤ y ^ (3 / 5 : ℝ) / τ := (le_div_iff₀ hτ).mpr (by linarith only [hn_cut])
        exact (mul_le_mul_of_nonneg_right hx_neg hL_nonneg).trans
          (mul_le_mul hx_abs hL_div hL_nonneg (by positivity))
      have hwx_sq : (w.re - x) ^ 2 ≤ 9 * y ^ (6 / 5 : ℝ) := by
        have h1 : |w.re - x| ≤ 3 * y ^ (3 / 5 : ℝ) := by
          have := (abs_sub w.re x).trans (add_le_add hw_re_bound hx_abs)
          linarith only [this, hy35_X, hX, hτ]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        calc (w.re - x) ^ 2 ≤ 9 * (y ^ (3 / 5 : ℝ)) ^ 2 := by linarith only [h2]
          _ = 9 * y ^ (6 / 5 : ℝ) := by rw [hy35_sq]
      have hwσ_sq : (1 / 2 : ℝ) * R ^ 2 - τ ^ 2 ≤ (w.im - σ) ^ 2 := by
        have hw_im_sq : (w.im - y) ^ 2 ≤ τ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hw_im_sub 2
          rwa [sq_abs] at this
        rcases hσ with rfl | rfl
        · have hsq_p := sq_nonneg (R + 2 * (w.im - y))
          nlinarith only [hw_im_sq, hsq_p]
        · have hsq_m := sq_nonneg (R - 2 * (w.im - y))
          nlinarith only [hw_im_sq, hsq_m]
      -- Combine everything over denominator `τ`:
      have hxL_simp : (X + 2 + y ^ (3 / 5 : ℝ)) * (y ^ (3 / 5 : ℝ) / τ) ≤
          2 * y ^ (6 / 5 : ℝ) / τ := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hτ.le
        have : X + 2 + y ^ (3 / 5 : ℝ) ≤ 2 * y ^ (3 / 5 : ℝ) := by linarith only [hy35_X, hX, hτ]
        calc (X + 2 + y ^ (3 / 5 : ℝ)) * y ^ (3 / 5 : ℝ)
            ≤ (2 * y ^ (3 / 5 : ℝ)) * y ^ (3 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_right this hy35_nn
          _ = 2 * (y ^ (3 / 5 : ℝ)) ^ 2 := by ring
          _ = 2 * y ^ (6 / 5 : ℝ) := by rw [hy35_sq]
      have hτ2_le : τ ^ 2 ≤ τ * y ^ (6 / 5 : ℝ) := by
        have hy65_ge : τ ≤ y ^ (6 / 5 : ℝ) := by
          have h1 : 1 ≤ y ^ (3 / 5 : ℝ) := by linarith only [hy35_X, hX, hτ]
          have h2 : τ ≤ y ^ (3 / 5 : ℝ) := by linarith only [hy35_X, hX, hτ]
          rw [← hy35_sq]; nlinarith only [h1, h2]
        rw [sq]; exact mul_le_mul_of_nonneg_left hy65_ge hτ.le
      have hy65_nn : 0 ≤ y ^ (6 / 5 : ℝ) := 𝓃                hy_pos.le (6 / 5 : ℝ)
      have hsum_num : -x * L + ((w.re - x) ^ 2 - (w.im - σ) ^ 2) / τ ≤
          (12 * (τ + 1) * y ^ (6 / 5 : ℝ) - (1 / 2 : ℝ) * R ^ 2) / τ := by
        have hfrac : ((w.re - x) ^ 2 - (w.im - σ) ^ 2) / τ ≤
            (9 * y ^ (6 / 5 : ℝ) + τ ^ 2 - (1 / 2 : ℝ) * R ^ 2) / τ :=
          div_le_div_of_nonneg_right (by linarith only [hwx_sq, hwσ_sq]) hτ.le
        have hadd : 2 * y ^ (6 / 5 : ℝ) / τ +
            (9 * y ^ (6 / 5 : ℝ) + τ ^ 2 - (1 / 2 : ℝ) * R ^ 2) / τ =
            (11 * y ^ (6 / 5 : ℝ) + τ ^ 2 - (1 / 2 : ℝ) * R ^ 2) / τ := by ring
        have hle2 : (11 * y ^ (6 / 5 : ℝ) + τ ^ 2 - (1 / 2 : ℝ) * R ^ 2) / τ ≤
            (12 * (τ + 1) * y ^ (6 / 5 : ℝ) - (1 / 2 : ℝ) * R ^ 2) / τ :=
          div_le_div_of_nonneg_right (by nlinarith only [hτ2_le, hy65_nn]) hτ.le
        linarith only [hxL, hxL_simp, hfrac, hadd, hle2]
      refine hsum_num.trans ?_
      have hτy65 : 0 ≤ τ * y ^ (6 / 5 : ℝ) := mul_nonneg hτ.le hy65_nn
      have h12 : 12 * (τ + 1) * y ^ (6 / 5 : ℝ) ≤ (1 / 4 : ℝ) * R ^ 2 := by
        linarith only [hy65_le_43, hy65_nn, hτy65]
      calc (12 * (τ + 1) * y ^ (6 / 5 : ℝ) - (1 / 2 : ℝ) * R ^ 2) / τ
          ≤ (-(1 / 4 : ℝ) * R ^ 2) / τ :=
            div_le_div_of_nonneg_right (by linarith only [h12]) hτ.le
        _ = -R ^ 2 / (4 * τ) := by ring
    calc ‖gammaFactor z‖ * 𝒜        ((-z * (L : ℂ)).re) *
          𝒜        (((w - z) ^ 2 / ((-t : ℝ) : ℂ)).re)
        ≤ 1 * 𝒜        ((-z * (L : ℂ)).re) *
          𝒜        (((w - z) ^ 2 / ((-t : ℝ) : ℂ)).re) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgam1 (𝒦            _).le)
            (𝒦            _).le
      _ = 𝒜        ((-z * (L : ℂ)).re + ((w - z) ^ 2 / ((-t : ℝ) : ℂ)).re) := by
          rw [one_mul, ← 𝒬           ]
      _ ≤ 𝒜        (-R ^ 2 / (4 * τ)) := 𝒩.mpr               hexp_re
  -- Deduce vertical segment shift bound from `hrect` and `hhoriz_bound`!
  have hshift_diff : ‖((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
      ((∫ v in (y - R)..(y + R), vertIntegrand t n s (2 + I * (v : ℂ))) -
        (∫ u in (-R - δ_n)..(R - δ_n), vertIntegrand t n s (s_n + I * (u : ℂ))))‖ ≤
      (1 / 2 : ℝ) * 𝒜        (-R ^ 2 / (6 * τ)) := by
    have hleft_seg : (∫ v in (y - R)..(y + R), vertIntegrand t n s (2 + I * (v : ℂ))) =
        ∫ v in (y - R)..(y + R), vertIntegrand t n s (((2 : ℝ) : ℂ) + (v : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      congr 1; push_cast; ring
    have hright_seg : (∫ u in (-R - δ_n)..(R - δ_n), vertIntegrand t n s (s_n + I * (u : ℂ))) =
        ∫ v in (y - R)..(y + R), vertIntegrand t n s ((s_n.re : ℂ) + (v : ℂ) * I) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun v : ℝ => vertIntegrand t n s ((s_n.re : ℂ) + (v : ℂ) * I))
        s_n.im (a := -R - δ_n) (b := R - δ_n)
      have ha : -R - δ_n + s_n.im = y - R := by dsimp [δ_n]; ring
      have hb : R - δ_n + s_n.im = y + R := by dsimp [δ_n]; ring
      rw [ha, hb] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 1
      apply 𝔹          
      · simp
      · simp [add_comm]
    rw [hleft_seg, hright_seg]
    have hrect_sub : (∫ v in (y - R)..(y + R), vertIntegrand t n s (((2 : ℝ) : ℂ) + (v : ℂ) * I)) -
        (∫ v in (y - R)..(y + R), vertIntegrand t n s ((s_n.re : ℂ) + (v : ℂ) * I)) =
        (-I) * ((∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y - R : ℝ) : ℂ) * I)) -
          (∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y + R : ℝ) : ℂ) * I))) := by
      set V_2 := ∫ v in (y - R)..(y + R), vertIntegrand t n s (((2 : ℝ) : ℂ) + (v : ℂ) * I)
      set V_sn := ∫ v in (y - R)..(y + R), vertIntegrand t n s ((s_n.re : ℂ) + (v : ℂ) * I)
      set H_bot := ∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y - R : ℝ) : ℂ) * I)
      set H_top := ∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y + R : ℝ) : ℂ) * I)
      have hrect' : ((H_bot - H_top) + I * V_sn) - I * V_2 = 0 := by
        simpa only [smul_eq_mul] using hrect
      linear_combination (V_2 - V_sn) * 𝓬            - (-I) * hrect'
    rw [hrect_sub, norm_mul, norm_mul, 𝒯                , 𝒰                   (by positivity),
      norm_neg, 𝓹             , one_mul]
    have hb1 : ‖∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y - R : ℝ) : ℂ) * I)‖ ≤
        𝒜        (-R ^ 2 / (4 * τ)) * |s_n.re - 2| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx_m =>
        hhoriz_bound (y - R) (Or.inl rfl) x hx_m
    have hb2 : ‖∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y + R : ℝ) : ℂ) * I)‖ ≤
        𝒜        (-R ^ 2 / (4 * τ)) * |s_n.re - 2| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx_m =>
        hhoriz_bound (y + R) (Or.inr rfl) x hx_m
    have hlen : 2 * |s_n.re - 2| ≤ 4 * y := by
      have h1 : |s_n.re - 2| ≤ |s_n.re| + 2 :=
        (abs_sub s_n.re 2).trans (add_le_add le_rfl (by norm_num))
      have hy35_le_y : y ^ (3 / 5 : ℝ) ≤ y := by
        have : y ^ (3 / 5 : ℝ) ≤ y ^ (1 : ℝ) :=
          𝒳                                (by linarith only [hy_τX, hτ, hX]) (by norm_num)
        simpa using this
      linarith only [h1, hsn_re_bound, hy35_le_y, hy_τX, hτ, hX]
    have hsum_h : ‖(∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y - R : ℝ) : ℂ) * I)) -
        (∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y + R : ℝ) : ℂ) * I))‖ ≤
        (4 * y) * 𝒜        (-R ^ 2 / (4 * τ)) := by
      refine (norm_sub_le _ _).trans ?_
      have := add_le_add hb1 hb2
      have hexp_pos := 𝒦            (-R ^ 2 / (4 * τ))
      nlinarith only [this, hlen, hexp_pos]
    calc (1 / 𝒥         (Real.pi * τ)) *
          ‖(∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y - R : ℝ) : ℂ) * I)) -
            (∫ x in (2 : ℝ)..s_n.re, vertIntegrand t n s ((x : ℂ) + ((y + R : ℝ) : ℂ) * I))‖
        ≤ (1 / 𝒥         (Real.pi * τ)) * ((4 * y) * 𝒜        (-R ^ 2 / (4 * τ))) := by gcongr
      _ = ((1 / 𝒥         (Real.pi * τ)) * (4 * y)) * 𝒜        (-R ^ 2 / (4 * τ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * 𝒜        (y ^ (4 / 3 : ℝ) / (12 * τ))) *
            𝒜        (-R ^ 2 / (4 * τ)) :=
          mul_le_mul_of_nonneg_right hdom2 (𝒦            _).le
      _ = (1 / 2 : ℝ) * 𝒜        (-R ^ 2 / (6 * τ)) := by
          have hR2 : y ^ (4 / 3 : ℝ) = R ^ 2 := by
            dsimp [R]; rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
          rw [hR2, mul_assoc, ← 𝒬           ]; congr 2; ring
  -- Combine Step A and Step B!
  rw [hI_vert]
  have hsplit_tot : ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
      (∫ v : ℝ, vertIntegrand t n s (2 + I * (v : ℂ))) -
      ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
        (∫ u in (-R - δ_n)..(R - δ_n), vertIntegrand t n s (s_n + I * (u : ℂ))) =
      ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        ((∫ v : ℝ, vertIntegrand t n s (2 + I * (v : ℂ))) -
          (∫ v in (y - R)..(y + R), vertIntegrand t n s (2 + I * (v : ℂ)))) +
      ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        ((∫ v in (y - R)..(y + R), vertIntegrand t n s (2 + I * (v : ℂ))) -
          (∫ u in (-R - δ_n)..(R - δ_n), vertIntegrand t n s (s_n + I * (u : ℂ)))) := by
    dsimp [τ]; ring
  have hR2_eq : y ^ (4 / 3 : ℝ) = R ^ 2 := by
    dsimp [R]; rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
  change ‖((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
      (∫ v : ℝ, vertIntegrand t n s (2 + I * (v : ℂ))) -
      ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
        (∫ u in (-R - δ_n)..(R - δ_n), vertIntegrand t n s (s_n + I * (u : ℂ)))‖ ≤
      𝒜        (-y ^ (4 / 3 : ℝ) / (6 * (-t)))
  rw [hsplit_tot, hR2_eq]
  refine (norm_add_le _ _).trans ?_
  dsimp [τ] at htail_2 hshift_diff
  linarith only [htail_2, hshift_diff]

/-- Large-`n` term bound (`(-t) * log(n+1) > s.im ^ (3/5)`) for Dobner's Theorem 2. -/
lemma norm_dn_large_le {t X : ℝ} (ht : t < 0) (hX : 0 < X)
    {s : ℂ} (hx : |s.re| ≤ X) (hy_τX : (-t) + 2 * X + 200 ≤ s.im)
    (hy35_big : max (40 * (-t) + 20 * (X + 2)) (20 * (-t) * 𝒢        (80 * (-t) + 2) + 100) ≤
      (s.im) ^ (3 / 5 : ℝ))
    (hy15_big : 80 * (-t) + 10 ≤ (s.im) ^ (1 / 5 : ℝ))
    (hgt_ge : 𝒜        (-4 * s.im) ≤ ‖gamma_t t s‖)
    {n k : ℕ} (hk_le : k ≤ n)
    (hτL_large : (s.im) ^ (3 / 5 : ℝ) < (-t) * 𝒢        ((n : ℝ) + 1)) :
    ‖I_tn t n (J_t t s) / gamma_t t s - f_tn t n s‖ ≤
      (50 * 𝒥         (Real.pi / (-t)) + 41) * 𝒜        (-s.im) * (1 / ((k : ℝ) + 1) ^ 2) := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  set y := s.im
  have hy_pos : 0 < y := by linarith only [hy_τX, hτ, hX]
  set w := J_t t s
  set L := 𝒢        ((n : ℝ) + 1)
  have hy35_left : 40 * τ + 20 * (X + 2) ≤ y ^ (3 / 5 : ℝ) := (le_max_left _ _).trans hy35_big
  have hy35_right : 20 * τ * 𝒢        (80 * τ + 2) + 100 ≤ y ^ (3 / 5 : ℝ) :=
    (le_max_right _ _).trans hy35_big
  have hL40 : 40 ≤ L := by
    have hlt40 : τ * 40 < τ * L := by
      dsimp [τ, L] at hτL_large
      linarith only [hy35_left, hτL_large, hX]
    exact le_of_lt (lt_of_mul_lt_mul_left hlt40 hτ.le)
  have hL_exp : 80 * τ ≤ 𝒜        (L / 20) := by
    have hlog80 : 𝒢        (80 * τ + 2) ≤ L / 20 := by
      rw [le_div_iff₀ (by norm_num)]
      have hlt1 : τ * (20 * 𝒢        (80 * τ + 2)) < τ * L := by
        dsimp [τ, L] at hτL_large
        linarith only [hy35_right, hτL_large]
      have hle1 := le_of_lt (lt_of_mul_lt_mul_left hlt1 hτ.le)
      linarith only [hle1]
    have := 𝒩.mpr               hlog80
    rw [𝓊            (by positivity)] at this
    linarith only [this]
  have hw_re_ge : -X ≤ w.re := by
    have hw_re_eq : w.re = s.re + (τ / 4) * (𝒢        ‖s / 2‖ - 𝒢        Real.pi) := by
      dsimp [w]; unfold J_t; simp [τ, 𝓚             ]
    have hs2_ge : Real.pi ≤ ‖s / 2‖ := by
      have h1 := 𝒱                      (s / 2)
      have h2 : |(s / 2).im| = y / 2 := by
        rw [div_ofNat_im, abs_div, abs_of_pos hy_pos, show |(2 : ℝ)| = 2 by norm_num]
      have hpi4 := 𝓏              
      linarith only [h1, h2, hpi4, hy_τX, hτ, hX]
    have hlog_ge : 𝒢        Real.pi ≤ 𝒢        ‖s / 2‖ :=
      𝓔               𝓉           hs2_ge
    have hnonneg : 0 ≤ (τ / 4) * (𝒢        ‖s / 2‖ - 𝒢        Real.pi) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hlog_ge)
    have hsre_neg := neg_abs_le s.re
    linarith only [hw_re_eq, hsre_neg, hx, hnonneg]
  have hw_re_le : 2 * w.re - 1 ≤ τ * L := by
    have hw_re_eq : w.re = s.re + (τ / 4) * (𝒢        ‖s / 2‖ - 𝒢        Real.pi) := by
      dsimp [w]; unfold J_t; simp [τ, 𝓚             ]
    have hs2_le : ‖s / 2‖ ≤ y := by
      have h1 := 𝓈                                 (s / 2)
      have h2 : |(s / 2).re| = |s.re| / 2 := by
        rw [div_ofNat_re, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have h3 : |(s / 2).im| = y / 2 := by
        rw [div_ofNat_im, abs_div, abs_of_pos hy_pos, show |(2 : ℝ)| = 2 by norm_num]
      linarith only [h1, h2, h3, hx, hy_τX, hτ, hy_pos]
    have hlog_le : 𝒢        ‖s / 2‖ ≤ 6 * y ^ (1 / 5 : ℝ) := by
      have hs2_pos : 0 < ‖s / 2‖ := by
        have h1 := 𝒱                      (s / 2)
        have h2 : |(s / 2).im| = y / 2 := by
          rw [div_ofNat_im, abs_div, abs_of_pos hy_pos, show |(2 : ℝ)| = 2 by norm_num]
        linarith only [h1, h2, hy_pos]
      calc 𝒢        ‖s / 2‖ ≤ 𝒢        y := 𝓔               hs2_pos hs2_le
        _ ≤ 6 * y ^ (1 / 6 : ℝ) := log_le_six_rpow_one_sixth hy_pos
        _ ≤ 6 * y ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (𝒳                                (by linarith only [hy_τX, hτ, hX]) (by norm_num))
              (by norm_num)
    have hpi3 := 𝓑               
    have hlogpi_pos : 0 < 𝒢        Real.pi := 𝓩            (by linarith only [hpi3])
    have hy15_35 : τ * y ^ (1 / 5 : ℝ) ≤ (1 / 10 : ℝ) * y ^ (3 / 5 : ℝ) := by
      have h1 : y ^ (1 / 5 : ℝ) * (y ^ (1 / 5 : ℝ)) ^ 2 = y ^ (3 / 5 : ℝ) := by
        rw [← 𝒴                , ← 𝓂             hy_pos.le, ← 𝓇             hy_pos]; norm_num
      have hy15_nn : 0 ≤ y ^ (1 / 5 : ℝ) := 𝓃                hy_pos.le (1 / 5 : ℝ)
      have h2 : 10 * τ ≤ (y ^ (1 / 5 : ℝ)) ^ 2 := by nlinarith only [hy15_big, hτ, hy15_nn]
      have hprod := mul_le_mul_of_nonneg_left h2 hy15_nn
      rw [h1] at hprod; linarith only [hprod]
    have hmul_log : (τ / 4) * (𝒢        ‖s / 2‖ - 𝒢        Real.pi) ≤
        (3 / 2 : ℝ) * (τ * y ^ (1 / 5 : ℝ)) := by
      have hsub : 𝒢        ‖s / 2‖ - 𝒢        Real.pi ≤ 6 * y ^ (1 / 5 : ℝ) := by
        linarith only [hlog_le, hlogpi_pos]
      calc (τ / 4) * (𝒢        ‖s / 2‖ - 𝒢        Real.pi)
          ≤ (τ / 4) * (6 * y ^ (1 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (3 / 2 : ℝ) * (τ * y ^ (1 / 5 : ℝ)) := by ring
    have hsre_le := le_abs_self s.re
    dsimp [τ, L] at hτL_large
    linarith only [hw_re_eq, hsre_le, hx, hmul_log, hy15_35, hy35_left, hτL_large, hτ, hX]
  have hM0 : 0 ≤ 2 * w.re - 1 - t * L := by
    dsimp [τ] at hy35_left hτL_large; linarith only [hw_re_ge, hy35_left, hτL_large, hτ, hX]
  have hM_le : 2 * w.re - 1 - t * L ≤ 2 * τ * L := by
    dsimp [τ] at hw_re_le ⊢; linarith only [hw_re_le]
  have hItn_le : ‖I_tn t n w‖ ≤
      (50 * 𝒥         (Real.pi / τ) + 40) *
        𝒜        (-(3 / 20 : ℝ) * τ * L ^ 2 + X * L) := by
    calc ‖I_tn t n w‖
        ≤ ∫ u : ℝ, ‖(phiTerm n u : ℂ) *
            𝒞           ((t : ℂ) * (u : ℂ) ^ 2 + (2 * w - 1) * (u : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = 𝒜        ((t / 4) * L ^ 2 - w.re * L) *
            ∫ v : ℝ, |phiTerm 0 v| * 𝒜        (-τ * v ^ 2 + (2 * w.re - 1 - t * L) * v) := by
          have hsh := integral_norm_phiTerm_cexp_eq_shifted t n w
          dsimp [L]; rw [hsh]; congr 2; ext v; congr 2; dsimp [τ]; ring
      _ ≤ 𝒜        (-(τ / 4) * L ^ 2 + X * L) *
            ((50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        ((τ / 10) * L ^ 2)) := by
          refine mul_le_mul ?_
            (integral_abs_phiTerm_zero_shifted_le hτ hL40 hL_exp hM0 hM_le)
            (integral_nonneg fun v => by positivity) (𝒦            _).le
          apply 𝒩.mpr              
          have : -w.re * L ≤ X * L := by nlinarith only [hw_re_ge, hL40]
          dsimp [τ]; linarith only [this]
      _ = (50 * 𝒥         (Real.pi / τ) + 40) *
            𝒜        (-(3 / 20 : ℝ) * τ * L ^ 2 + X * L) := by
          rw [mul_left_comm, ← 𝒬           ]; congr 2; ring
  have hexp_large : -(3 / 20 : ℝ) * τ * L ^ 2 + X * L + 4 * y ≤ -y - 2 * L := by
    have h20X : 20 * (X + 2) ≤ τ * L := by linarith only [hy35_left, hτL_large, hτ]
    have h1 : (1 / 20 : ℝ) * τ * L ^ 2 ≥ (X + 2) * L := by
      have := mul_le_mul_of_nonneg_right h20X (by linarith only [hL40] : 0 ≤ L)
      linarith only [this]
    have hy65_tauL : y ^ (6 / 5 : ℝ) ≤ (τ * L) ^ 2 := by
      have hsq : (y ^ (3 / 5 : ℝ)) ^ 2 = y ^ (6 / 5 : ℝ) := by
        rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
      rw [← hsq]
      exact pow_le_pow_left₀ (𝓃                hy_pos.le _) hτL_large.le 2
    have hy65_50y : 50 * τ * y ≤ y ^ (6 / 5 : ℝ) := by
      have hadd : y * y ^ (1 / 5 : ℝ) = y ^ (6 / 5 : ℝ) := by
        have hp : y ^ (1 : ℝ) * y ^ (1 / 5 : ℝ) = y ^ ((1 : ℝ) + 1 / 5) :=
          (𝓇             hy_pos 1 (1 / 5)).symm
        rw [𝓦            ] at hp; norm_num at hp; exact hp
      have h50 : 50 * τ ≤ y ^ (1 / 5 : ℝ) := by linarith only [hy15_big, hτ]
      have hmul := mul_le_mul_of_nonneg_left h50 hy_pos.le
      linarith only [hadd, hmul]
    have h2 : (1 / 10 : ℝ) * τ * L ^ 2 ≥ 5 * y := by
      have hmul_τ : τ * (50 * y) ≤ τ * (τ * L ^ 2) := by
        calc τ * (50 * y) = 50 * τ * y := by ring
          _ ≤ (τ * L) ^ 2 := hy65_50y.trans hy65_tauL
          _ = τ * (τ * L ^ 2) := by ring
      have hcancel_τ : 50 * y ≤ τ * L ^ 2 := le_of_mul_le_mul_left hmul_τ hτ
      linarith only [hcancel_τ]
    linarith only [h1, h2]
  have hn_le_k : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have hnk_r : (k : ℝ) ≤ (n : ℝ) := 𝔀.mpr           hk_le
    linarith only [hnk_r]
  have hexp_n2 : 𝒜        (-y - 2 * L) ≤ 𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hn2 : 𝒜        (-2 * L) = 1 / ((n : ℝ) + 1) ^ 2 := by
      dsimp [L]
      rw [mul_comm (-2 : ℝ), 𝓖           , 𝓊            (by positivity),
        𝔄             (by positivity), one_div]
      norm_num
    rw [show -y - 2 * L = -y + (-2 * L) by ring, 𝒬           , hn2]
    exact mul_le_mul_of_nonneg_left hn_le_k (𝒦            _).le
  have hItn_div_le : ‖I_tn t n w / gamma_t t s‖ ≤
      (50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [norm_div]
    calc ‖I_tn t n w‖ / ‖gamma_t t s‖
        ≤ ((50 * 𝒥         (Real.pi / τ) + 40) *
            𝒜        (-(3 / 20 : ℝ) * τ * L ^ 2 + X * L)) / 𝒜        (-4 * y) :=
          div_le_div₀ (by positivity) hItn_le (𝒦            _) hgt_ge
      _ = (50 * 𝒥         (Real.pi / τ) + 40) *
            𝒜        (-(3 / 20 : ℝ) * τ * L ^ 2 + X * L + 4 * y) := by
          rw [mul_div_assoc, ← 𝔧           ]; congr 2; ring
      _ ≤ (50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        (-y - 2 * L) :=
          mul_le_mul_of_nonneg_left (𝒩.mpr               hexp_large) (by positivity)
      _ ≤ (50 * 𝒥         (Real.pi / τ) + 40) * (𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_n2 (by positivity)
      _ = (50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) := by ring
  have hftn_le : ‖f_tn t n s‖ ≤ 𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [norm_f_tn]
    have h1 : (t / 4) * L ^ 2 - s.re * L ≤ -(3 / 20 : ℝ) * τ * L ^ 2 + X * L + 4 * y := by
      have hsre := neg_abs_le s.re
      have hXL : -s.re * L ≤ X * L := by nlinarith only [hsre, hx, hL40]
      have hL2 := sq_nonneg L
      dsimp [τ]; nlinarith only [hXL, hL2, hτ, hy_pos]
    exact (𝒩.mpr               (h1.trans hexp_large)).trans hexp_n2
  calc ‖I_tn t n w / gamma_t t s - f_tn t n s‖
      ≤ ‖I_tn t n w / gamma_t t s‖ + ‖f_tn t n s‖ := norm_sub_le _ _
    _ ≤ (50 * 𝒥         (Real.pi / τ) + 40) * 𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) +
          𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) := add_le_add hItn_div_le hftn_le
    _ = (50 * 𝒥         (Real.pi / τ) + 41) * 𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) := by ring

/-- Medium-`n` saddle-factor bound (`s.im ^ (1/3) < (-t) * log(n+1) ≤ s.im ^ (3/5)`) for Dobner's Theorem 2. -/
lemma norm_saddle_factor_med_le {t X C_g K_gauss : ℝ} (ht : t < 0) (hX : 0 < X)
    (hCg_pos : 0 < C_g) (hKg_pos : 0 < K_gauss)
    (hKg_ge : (∫ u : ℝ, 𝒜        (-(1 / (2 * (-t))) * u ^ 2)) ≤ K_gauss)
    {s : ℂ} (hx : |s.re| ≤ X) (hy_τX : (-t) + 2 * X + 200 ≤ s.im)
    (hy13_16X : 16 * (X + 2) ≤ (s.im) ^ (1 / 3 : ℝ))
    (hy13_10 : 10 ≤ (s.im) ^ (1 / 3 : ℝ))
    (hy23_big : 32 * (-t) + 100 ≤ (s.im) ^ (2 / 3 : ℝ))
    (hgam_approx_s : ∀ z : ℂ, ‖z - s‖ ≤ 3 * (s.im) ^ (2 / 3 : ℝ) →
      ‖gammaFactor z / (gammaFactor s * 𝒞           (
          ((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) * (z - s) +
          (1 / (4 * s)) * (z - s) ^ 2)) - 1‖ ≤
        C_g * ((1 + ‖z - s‖) / ‖s‖ + ‖z - s‖ ^ 3 / ‖s‖ ^ 2))
    {n : ℕ} (hτL_gt : (s.im) ^ (1 / 3 : ℝ) < (-t) * 𝒢        ((n : ℝ) + 1))
    (hτL_cut : (-t) * 𝒢        ((n : ℝ) + 1) ≤ (s.im) ^ (3 / 5 : ℝ))
    (hδ_le1 : |(s + (𝒢        ((n : ℝ) + 1) : ℂ) / (2 * A_param t s)).im - s.im| ≤ 1) :
    let L : ℝ := 𝒢        ((n : ℝ) + 1)
    let s_n : ℂ := s + (L : ℂ) / (2 * A_param t s)
    let δ_n : ℝ := s_n.im - s.im
    let w_n : ℂ := ((-t : ℝ) : ℂ) ^ 2 * (L : ℂ) ^ 2 / (4 * (4 * s + ((-t : ℝ) : ℂ)))
    let E_lin : ℂ → ℂ := fun z =>
      ((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) * (z - s) +
        (1 / (4 * s)) * (z - s) ^ 2
    let J_int : ℂ := ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
      ∫ u in (-(s.im) ^ (2 / 3 : ℝ) - δ_n)..((s.im) ^ (2 / 3 : ℝ) - δ_n),
        (gammaFactor (s_n + I * (u : ℂ)) / (gammaFactor s * 𝒞           (E_lin (s_n + I * (u : ℂ))))) *
          𝒞           (-A_param t s * (u : ℂ) ^ 2)
    ‖f_tn t n s‖ * ‖𝒞           w_n * J_int - 1‖ ≤
      (1 + (1 / 𝒥         (Real.pi * (-t))) * (1 + 28 * C_g) * K_gauss) *
        𝒜        (-(s.im) ^ (2 / 3 : ℝ) / (16 * (-t))) * (1 / ((n : ℝ) + 1) ^ 2) := by
  intro L s_n δ_n w_n E_lin J_int
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  set y := s.im
  have hy_pos : 0 < y := by linarith only [hy_τX, hτ, hX]
  have hs_im_ge : -t + 100 ≤ s.im := by dsimp [τ] at hy_τX; linarith only [hy_τX, hX]
  obtain ⟨hA_re, _, hinv_A_le, _⟩ := A_param_estimates ht hs_im_ge
  have hs_norm_ge : y ≤ ‖s‖ := by
    have := 𝒱                      s
    rwa [abs_of_pos hy_pos] at this
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le hy_pos hs_norm_ge
  have hL0 : 0 ≤ L := 𝓐               (by
    have hn0 := 𝒽               (α := ℝ) n
    linarith only [hn0])
  set R := y ^ (2 / 3 : ℝ)
  have hR_pos : 0 < R := 𝒿                    hy_pos _
  set a_n := -R - δ_n
  set b_n := R - δ_n
  have hab_le : a_n ≤ b_n := by dsimp [a_n, b_n]; linarith only [hR_pos]
  set c_0 : ℝ := 1 / (2 * τ)
  have hc0_pos : 0 < c_0 := by dsimp [c_0]; positivity
  have hint_gauss0 : Integrable (fun u : ℝ => 𝒜        (-c_0 * u ^ 2)) :=
    integrable_exp_neg_mul_sq hc0_pos
  set R_rat : ℝ → ℂ := fun u =>
    gammaFactor (s_n + I * (u : ℂ)) / (gammaFactor s * 𝒞           (E_lin (s_n + I * (u : ℂ))))
  have hJ_med_bound : ‖J_int‖ ≤ (1 / 𝒥         (Real.pi * τ)) * (1 + 28 * C_g) * K_gauss := by
    change ‖((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
      ∫ u in a_n..b_n, R_rat u * 𝒞           (-A_param t s * (u : ℂ) ^ 2)‖ ≤ _
    rw [norm_mul, 𝒯                , 𝒰                   (by positivity)]
    have hdom_ii : IntervalIntegrable
        (fun u : ℝ => (1 + 28 * C_g) * 𝒜        (-c_0 * u ^ 2)) volume a_n b_n :=
      (hint_gauss0.const_mul (1 + 28 * C_g)).intervalIntegrable
    have hpt_med : ∀ u ∈ Ioc a_n b_n,
        ‖R_rat u * 𝒞           (-A_param t s * (u : ℂ) ^ 2)‖ ≤
          (1 + 28 * C_g) * 𝒜        (-c_0 * u ^ 2) := by
      intro u hu
      rw [norm_mul, 𝒵               ]
      have hre_A : (-A_param t s * (u : ℂ) ^ 2).re ≤ -c_0 * u ^ 2 := by
        have : (-A_param t s * (u : ℂ) ^ 2).re = -(A_param t s).re * u ^ 2 := by
          rw [← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re]
        rw [this]
        have hnegA : -(A_param t s).re ≤ -c_0 := by
          dsimp [c_0, τ]; linarith only [hA_re]
        exact mul_le_mul_of_nonneg_right hnegA (sq_nonneg u)
      have hzs3 : ‖s_n + I * (u : ℂ) - s‖ ≤ 3 * R := by
        have hu_cc : u ∈ Icc a_n b_n := Ioc_subset_Icc_self hu
        have hu_abs : |u| ≤ R + 1 := by
          dsimp [a_n, b_n] at hu_cc
          have hδ1 := (abs_le.mp hδ_le1).1
          have hδ2 := (abs_le.mp hδ_le1).2
          have hu1 := hu_cc.1
          have hu2 := hu_cc.2
          exact abs_le.mpr ⟨by linarith only [hu1, hδ2], by linarith only [hu2, hδ1]⟩
        have hsn_sub : ‖s_n - s‖ ≤ y ^ (3 / 5 : ℝ) := by
          have hsub : s_n - s = (L : ℂ) * (1 / (2 * A_param t s)) := by dsimp [s_n]; ring
          rw [hsub, norm_mul, 𝒯                , 𝒰                   hL0]
          exact (mul_le_mul_of_nonneg_left hinv_A_le hL0).trans
            (by dsimp [τ] at hτL_cut; linarith only [hτL_cut])
        have hy35_le_R : y ^ (3 / 5 : ℝ) ≤ R :=
          𝒳                                (by linarith only [hy_τX, hτ, hX]) (by norm_num)
        have h1_le_R : 1 ≤ R := by dsimp [R]; linarith only [hy23_big, hτ]
        rw [show s_n + I * (u : ℂ) - s = (s_n - s) + I * (u : ℂ) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, 𝓹             , one_mul, 𝒯                , 𝒻               ]
        linarith only [hsn_sub, hu_abs, hy35_le_R, h1_le_R]
      have hR_sub1 := hgam_approx_s (s_n + I * (u : ℂ)) hzs3
      set d_z := ‖s_n + I * (u : ℂ) - s‖
      have hB28 : (1 + d_z) / ‖s‖ + d_z ^ 3 / ‖s‖ ^ 2 ≤ 28 := by
        have h1 : (1 + d_z) / ‖s‖ ≤ 1 := by
          rw [div_le_one hs_pos]
          have hR_le : 3 * R ≤ y / 2 := by
            have hy23_13 : R * y ^ (1 / 3 : ℝ) = y := by
              dsimp [R]; rw [← 𝓇             hy_pos]; norm_num
            nlinarith only [hy23_13, hy13_10, hR_pos]
          have hdz0 : d_z ≤ 3 * R := hzs3
          linarith only [hdz0, hR_le, hs_norm_ge, hy_τX, hτ, hX]
        have hR3 : R ^ 3 = y ^ 2 := by
          dsimp [R]; rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
        have h2 : d_z ^ 3 / ‖s‖ ^ 2 ≤ 27 := by
          rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
          calc d_z ^ 3 ≤ (3 * R) ^ 3 := pow_le_pow_left₀ (by dsimp [d_z]; positivity) hzs3 3
            _ = 27 * R ^ 3 := by ring
            _ = 27 * y ^ 2 := by rw [hR3]
            _ ≤ 27 * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_pos.le hs_norm_ge 2) (by norm_num)
        linarith only [h1, h2]
      have hR_le : ‖R_rat u‖ ≤ 1 + 28 * C_g := by
        have htri : ‖R_rat u‖ ≤ ‖(1 : ℂ)‖ + ‖R_rat u - 1‖ := by
          simpa [add_sub_cancel] using norm_add_le (1 : ℂ) (R_rat u - 1)
        rw [norm_one] at htri
        have hrb := hR_sub1.trans (mul_le_mul_of_nonneg_left hB28 hCg_pos.le)
        linarith only [htri, hrb]
      exact mul_le_mul hR_le (𝒩.mpr               hre_A) (𝒦            _).le (by positivity)
    have hint_le : ‖∫ u in a_n..b_n, R_rat u * 𝒞           (-A_param t s * (u : ℂ) ^ 2)‖ ≤
        (1 + 28 * C_g) * K_gauss := by
      calc ‖∫ u in a_n..b_n, R_rat u * 𝒞           (-A_param t s * (u : ℂ) ^ 2)‖
          ≤ ∫ u in a_n..b_n, (1 + 28 * C_g) * 𝒜        (-c_0 * u ^ 2) :=
            intervalIntegral.norm_integral_le_of_norm_le hab_le
              (Eventually.of_forall hpt_med) hdom_ii
        _ = (1 + 28 * C_g) * ∫ u in Ioc a_n b_n, 𝒜        (-c_0 * u ^ 2) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab_le]
        _ ≤ (1 + 28 * C_g) * K_gauss := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle_u : (∫ u in Ioc a_n b_n, 𝒜        (-c_0 * u ^ 2)) ≤
                ∫ u : ℝ, 𝒜        (-c_0 * u ^ 2) := by
              conv_rhs => rw [← 𝓧                             ]
              exact setIntegral_mono_set hint_gauss0.integrableOn
                (Eventually.of_forall fun u => (𝒦            _).le)
                (LE.le.eventuallyLE (subset_univ _))
            exact hle_u.trans hKg_ge
    calc (1 / 𝒥         (Real.pi * τ)) *
          ‖∫ u in a_n..b_n, R_rat u * 𝒞           (-A_param t s * (u : ℂ) ^ 2)‖
        ≤ (1 / 𝒥         (Real.pi * τ)) * ((1 + 28 * C_g) * K_gauss) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / 𝒥         (Real.pi * τ)) * (1 + 28 * C_g) * K_gauss := by ring
  have hexp_wn_med : ‖𝒞           w_n‖ ≤ 𝒜        ((τ / 8) * L ^ 2) := by
    rw [𝒵               ]
    apply 𝒩.mpr              
    refine ((le_abs_self _).trans (𝒹                      _)).trans ?_
    dsimp [w_n]
    rw [norm_div, norm_mul, norm_pow, norm_pow, 𝒯                , 𝒰                   hτ.le,
      𝒯                , 𝒰                   hL0, norm_mul, 𝓁                 ]
    have h4s_ge : 4 * y ≤ ‖4 * s + (τ : ℂ)‖ := by
      have h1 := 𝒱                      (4 * s + (τ : ℂ))
      have h2 : (4 * s + (τ : ℂ)).im = 4 * y := by simp [y]
      rwa [h2, abs_of_pos (by linarith only [hy_pos])] at h1
    have hτ_le_y : τ ≤ y := by linarith only [hy_τX, hX, hτ]
    calc τ ^ 2 * L ^ 2 / (4 * ‖4 * s + (τ : ℂ)‖)
        ≤ (τ * (τ * L ^ 2)) / (16 * y) :=
          div_le_div₀ (by positivity) (by ring_nf; rfl) (by positivity) (by linarith only [h4s_ge])
      _ ≤ (y * (τ * L ^ 2)) / (16 * y) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hτ_le_y (by positivity)) (by positivity)
      _ = (τ / 16) * L ^ 2 := by field_simp
      _ ≤ (τ / 8) * L ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hτ]) (sq_nonneg L)
  have hf_le : ‖f_tn t n s‖ ≤ 𝒜        (-(τ / 4) * L ^ 2 + X * L) := by
    rw [norm_f_tn]
    apply 𝒩.mpr              
    have hXL : -s.re * L ≤ X * L :=
      (mul_le_mul_of_nonneg_right (neg_le_abs s.re) hL0).trans
        (mul_le_mul_of_nonneg_right hx hL0)
    dsimp [τ]; linarith only [hXL]
  set C_med : ℝ := 1 + (1 / 𝒥         (Real.pi * τ)) * (1 + 28 * C_g) * K_gauss
  have hCmed_pos : 0 < C_med := by dsimp [C_med]; positivity
  have h1 : ‖𝒞           w_n * J_int - 1‖ ≤ ‖𝒞           w_n‖ * ‖J_int‖ + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_one]
  have h1_le_ew : 1 ≤ 𝒜        ((τ / 8) * L ^ 2) := 𝓮               (by positivity)
  have h2 : ‖𝒞           w_n * J_int - 1‖ ≤ C_med * 𝒜        ((τ / 8) * L ^ 2) := by
    dsimp [C_med]
    rw [add_mul, one_mul]
    have hm := mul_le_mul hexp_wn_med hJ_med_bound (norm_nonneg _) (𝒦            _).le
    rw [mul_comm (𝒜        ((τ / 8) * L ^ 2))] at hm
    linarith only [h1, hm, h1_le_ew]
  have hexp_decay : 𝒜        (-(τ / 4) * L ^ 2 + X * L) * 𝒜        ((τ / 8) * L ^ 2) ≤
      𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hn2 : 1 / ((n : ℝ) + 1) ^ 2 = 𝒜        (-2 * L) := by
      dsimp [L]
      rw [mul_comm (-2 : ℝ), 𝓖           , 𝓊            (by positivity),
        𝔄             (by positivity), one_div]
      norm_num
    rw [hn2, ← 𝒬           , ← 𝒬           ]
    apply 𝒩.mpr              
    have hXL : (X + 2) * L ≤ (τ / 16) * L ^ 2 := by
      have := mul_le_mul_of_nonneg_right (hy13_16X.trans hτL_gt.le) hL0
      linarith only [this]
    have hy23_τL : y ^ (2 / 3 : ℝ) ≤ (τ * L) ^ 2 := by
      have hsq : (y ^ (1 / 3 : ℝ)) ^ 2 = y ^ (2 / 3 : ℝ) := by
        rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
      rw [← hsq]
      exact pow_le_pow_left₀ (𝓃                hy_pos.le _) hτL_gt.le 2
    have hdiv_τ : y ^ (2 / 3 : ℝ) / (16 * τ) ≤ (τ / 16) * L ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc y ^ (2 / 3 : ℝ) ≤ (τ * L) ^ 2 := hy23_τL
        _ = (τ / 16) * L ^ 2 * (16 * τ) := by ring
    have hid_τ : (-(τ / 4) * L ^ 2 + X * L) + (τ / 8) * L ^ 2 -
        (-y ^ (2 / 3 : ℝ) / (16 * τ) + -2 * L) =
        ((X + 2) * L - (τ / 16) * L ^ 2) + (y ^ (2 / 3 : ℝ) / (16 * τ) - (τ / 16) * L ^ 2) := by
      ring
    linarith only [hid_τ, hXL, hdiv_τ]
  calc ‖f_tn t n s‖ * ‖𝒞           w_n * J_int - 1‖
      ≤ 𝒜        (-(τ / 4) * L ^ 2 + X * L) * (C_med * 𝒜        ((τ / 8) * L ^ 2)) :=
        mul_le_mul hf_le h2 (norm_nonneg _) (𝒦            _).le
    _ = C_med * (𝒜        (-(τ / 4) * L ^ 2 + X * L) * 𝒜        ((τ / 8) * L ^ 2)) := by ring
    _ ≤ C_med * (𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) * (1 / ((n : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_decay hCmed_pos.le
    _ = C_med * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) * (1 / ((n : ℝ) + 1) ^ 2) := by ring

/-- Small-`n` saddle-factor bound (`(-t) * log(n+1) ≤ s.im ^ (1/3)`) for Dobner's Theorem 2. -/
lemma norm_saddle_factor_small_le {t X C_g K_mom : ℝ} (ht : t < 0) (hX : 0 < X)
    (hCg_pos : 0 < C_g) (hKm_pos : 0 < K_mom)
    (hKm_ge : (∫ u : ℝ, (1 + |u| + |u| ^ 3) * 𝒜        (-(1 / (2 * (-t))) * u ^ 2)) ≤ K_mom)
    {s : ℂ} (hx : |s.re| ≤ X) (hy_τX : (-t) + 2 * X + 200 ≤ s.im)
    (hgam_s_ne : gammaFactor s ≠ 0)
    (hy13_left : 16 * (X + 2) + ((1 / 𝒥         (Real.pi * (-t))) * (24 * C_g * K_mom + 36) + (-t) + 1) + 100 ≤
      (s.im) ^ (1 / 3 : ℝ))
    (hy13_right : 40 * ((-t) + 1) ≤ (s.im) ^ (1 / 3 : ℝ))
    (hy23_big : 32 * (-t) + 100 ≤ (s.im) ^ (2 / 3 : ℝ))
    (hgam_approx_s : ∀ z : ℂ, ‖z - s‖ ≤ 3 * (s.im) ^ (2 / 3 : ℝ) →
      ‖gammaFactor z / (gammaFactor s * 𝒞           (
          ((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) * (z - s) +
          (1 / (4 * s)) * (z - s) ^ 2)) - 1‖ ≤
        C_g * ((1 + ‖z - s‖) / ‖s‖ + ‖z - s‖ ^ 3 / ‖s‖ ^ 2))
    {n : ℕ} (hτL_small : (-t) * 𝒢        ((n : ℝ) + 1) ≤ (s.im) ^ (1 / 3 : ℝ))
    (hδ_le1 : |(s + (𝒢        ((n : ℝ) + 1) : ℂ) / (2 * A_param t s)).im - s.im| ≤ 1) :
    let L : ℝ := 𝒢        ((n : ℝ) + 1)
    let s_n : ℂ := s + (L : ℂ) / (2 * A_param t s)
    let δ_n : ℝ := s_n.im - s.im
    let w_n : ℂ := ((-t : ℝ) : ℂ) ^ 2 * (L : ℂ) ^ 2 / (4 * (4 * s + ((-t : ℝ) : ℂ)))
    let E_lin : ℂ → ℂ := fun z =>
      ((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) * (z - s) +
        (1 / (4 * s)) * (z - s) ^ 2
    let J_int : ℂ := ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
      ∫ u in (-(s.im) ^ (2 / 3 : ℝ) - δ_n)..((s.im) ^ (2 / 3 : ℝ) - δ_n),
        (gammaFactor (s_n + I * (u : ℂ)) / (gammaFactor s * 𝒞           (E_lin (s_n + I * (u : ℂ))))) *
          𝒞           (-A_param t s * (u : ℂ) ^ 2)
    ‖f_tn t n s‖ * ‖𝒞           w_n * J_int - 1‖ ≤
      𝒜        (-((-t) / 4) * L ^ 2 + X * L) *
        ((2 + ((1 / 𝒥         (Real.pi * (-t))) * (24 * C_g * K_mom + 36) + (-t) + 1)) /
          (s.im) ^ (1 / 3 : ℝ)) := by
  intro L s_n δ_n w_n E_lin J_int
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  set y := s.im
  have hy_pos : 0 < y := by linarith only [hy_τX, hτ, hX]
  have hs_im_ge : -t + 100 ≤ s.im := by dsimp [τ] at hy_τX; linarith only [hy_τX, hX]
  obtain ⟨hA_re, _, hinv_A_le, _⟩ := A_param_estimates ht hs_im_ge
  have hs_norm_ge : y ≤ ‖s‖ := by
    have := 𝒱                      s
    rwa [abs_of_pos hy_pos] at this
  set c_0 : ℝ := 1 / (2 * τ)
  have hc0_pos : 0 < c_0 := by dsimp [c_0]; positivity
  have hint_mom := integrable_poly3_exp_neg_sq hc0_pos
  have hint_gauss0 : Integrable (fun u : ℝ => 𝒜        (-c_0 * u ^ 2)) :=
    integrable_exp_neg_mul_sq hc0_pos
  set C_J : ℝ := (1 / 𝒥         (Real.pi * τ)) * (24 * C_g * K_mom + 36) + τ + 1
  have hCJ_pos : 0 < C_J := by dsimp [C_J]; positivity
  have hL0 : 0 ≤ L := 𝓐               (by
    have hn0 := 𝒽               (α := ℝ) n
    linarith only [hn0])
  set R := y ^ (2 / 3 : ℝ)
  have hR_pos : 0 < R := 𝒿                    hy_pos _
  set R_rat : ℝ → ℂ := fun u =>
    gammaFactor (s_n + I * (u : ℂ)) / (gammaFactor s * 𝒞           (E_lin (s_n + I * (u : ℂ))))
  have hf_le : ‖f_tn t n s‖ ≤ 𝒜        (-(τ / 4) * L ^ 2 + X * L) := by
    rw [norm_f_tn]
    apply 𝒩.mpr              
    have hXL : -s.re * L ≤ X * L :=
      (mul_le_mul_of_nonneg_right (neg_le_abs s.re) hL0).trans
        (mul_le_mul_of_nonneg_right hx hL0)
    dsimp [τ]; linarith only [hXL]
  have h4s_ge : 4 * y ≤ ‖4 * s + (τ : ℂ)‖ := by
    have h1 := 𝒱                      (4 * s + (τ : ℂ))
    have h2 : (4 * s + (τ : ℂ)).im = 4 * y := by simp [y]
    rwa [h2, abs_of_pos (by linarith only [hy_pos])] at h1
  have hwn_norm : ‖w_n‖ ≤ 1 / (2 * y ^ (1 / 3 : ℝ)) := by
    dsimp [w_n]
    rw [norm_div, norm_mul, norm_pow, norm_pow, 𝒯                , 𝒰                   hτ.le,
      𝒯                , 𝒰                   hL0, norm_mul, 𝓁                 ]
    set q_0 := y ^ (1 / 3 : ℝ)
    have hq0_pos : 0 < q_0 := 𝒿                    hy_pos _
    have hτL2 : τ ^ 2 * L ^ 2 ≤ q_0 ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hτL_small 2
      dsimp [q_0, τ, L] at this ⊢; linarith only [this]
    have hy13_pow3 : q_0 ^ 3 = y := by
      dsimp [q_0]; rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
    calc τ ^ 2 * L ^ 2 / (4 * ‖4 * s + (τ : ℂ)‖)
        ≤ q_0 ^ 2 / (16 * y) :=
          div_le_div₀ (by positivity) hτL2 (by positivity) (by linarith only [h4s_ge])
      _ = 1 / (16 * q_0) := by rw [← hy13_pow3]; field_simp
      _ ≤ 1 / (2 * q_0) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hq0_pos])
  have hy13_ge1 : 1 ≤ y ^ (1 / 3 : ℝ) :=
    𝔘                (by linarith only [hy_τX, hτ, hX]) (by norm_num)
  have hwn_le1 : ‖w_n‖ ≤ 1 := hwn_norm.trans (by
    rw [div_le_one (by positivity)]; linarith only [hy13_ge1])
  have hexp_wn_sub : ‖𝒞           w_n - 1‖ ≤ 1 / y ^ (1 / 3 : ℝ) := by
    refine (𝔙                           hwn_le1).trans ?_
    calc 2 * ‖w_n‖ ≤ 2 * (1 / (2 * y ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hwn_norm two_pos.le
      _ = 1 / y ^ (1 / 3 : ℝ) := by ring
  set a_n := -R - δ_n
  set b_n := R - δ_n
  have hab_le : a_n ≤ b_n := by dsimp [a_n, b_n]; linarith only [hR_pos]
  have hsn_sub_norm : ‖s_n - s‖ ≤ y ^ (1 / 3 : ℝ) := by
    have hsub : s_n - s = (L : ℂ) * (1 / (2 * A_param t s)) := by dsimp [s_n]; ring
    rw [hsub, norm_mul, 𝒯                , 𝒰                   hL0]
    exact (mul_le_mul_of_nonneg_left hinv_A_le hL0).trans
      (by dsimp [τ, L] at hτL_small; linarith only [hτL_small])
  have hzs_ab : ∀ u ∈ Icc a_n b_n, ‖s_n + I * (u : ℂ) - s‖ ≤ 3 * R := by
    intro u hu
    have hu_abs : |u| ≤ R + 1 := by
      dsimp [a_n, b_n] at hu
      have hδ1 := (abs_le.mp hδ_le1).1
      have hδ2 := (abs_le.mp hδ_le1).2
      have hu1 := hu.1
      have hu2 := hu.2
      exact abs_le.mpr ⟨by linarith only [hu1, hδ2], by linarith only [hu2, hδ1]⟩
    have htri : ‖(s_n - s) + I * (u : ℂ)‖ ≤ ‖s_n - s‖ + |u| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, 𝓹             , one_mul, 𝒯                , 𝒻               ]
    have heq_z : s_n + I * (u : ℂ) - s = (s_n - s) + I * (u : ℂ) := by ring
    have hy13_le_R : y ^ (1 / 3 : ℝ) ≤ R :=
      𝒳                                (by linarith only [hy_τX, hτ, hX]) (by norm_num)
    have h1_le_R : 1 ≤ R := by dsimp [R]; linarith only [hy23_big, hτ]
    rw [heq_z]; linarith only [htri, hsn_sub_norm, hu_abs, hy13_le_R, h1_le_R]
  have hcont_Rrat : ContinuousOn (fun u : ℝ => (R_rat u - 1) * 𝒞           (-A_param t s * (u : ℂ) ^ 2))
      (Icc a_n b_n) := by
    refine ContinuousOn.mul (ContinuousOn.sub ?_ continuousOn_const)
      (Continuous.continuousOn (by fun_prop))
    refine ContinuousOn.div ?_ ?_ (fun u _ => mul_ne_zero hgam_s_ne (𝓘                   _))
    · intro u hu
      have hzs := hzs_ab u hu
      have hz_im_pos : 0 < (s_n + I * (u : ℂ)).im := by
        have h1 : |(s_n + I * (u : ℂ) - s).im| ≤ 3 * R :=
          (𝒱                      _).trans hzs
        have h2 : (s_n + I * (u : ℂ) - s).im = (s_n + I * (u : ℂ)).im - y := by simp [y]
        rw [h2] at h1
        have hR_le : 3 * R ≤ y / 2 := by
          have hy23_13 : R * y ^ (1 / 3 : ℝ) = y := by
            dsimp [R]; rw [← 𝓇             hy_pos]; norm_num
          have h10 : (10 : ℝ) ≤ y ^ (1 / 3 : ℝ) := by
            linarith only [hy13_left, hX, hCJ_pos]
          nlinarith only [hy23_13, h10, hR_pos]
        have hneg_im := neg_abs_le ((s_n + I * (u : ℂ)).im - y)
        linarith only [h1, hR_le, hneg_im, hy_pos]
      set f_div2 : ℝ → ℂ := fun v => (s_n + I * (v : ℂ)) / 2
      have hz2_slit : f_div2 u ∈ 𝒸                 :=
        𝒾.mpr                        
          (Or.inr (by dsimp [f_div2]; rw [div_ofNat_im]; exact (div_pos hz_im_pos two_pos).ne'))
      unfold gammaFactor
      refine ContinuousAt.continuousWithinAt ?_
      have hc_z : ContinuousAt (fun v : ℝ => s_n + I * (v : ℂ)) u :=
        (by fun_prop : Continuous fun v : ℝ => s_n + I * (v : ℂ)).continuousAt
      have hc_f2 : ContinuousAt f_div2 u := hc_z.div_const 2
      have hc_G : ContinuousAt (fun v : ℝ => 𝓌             (f_div2 v)) u :=
        (analyticOnNhd_Gamma_slitPlane (f_div2 u) hz2_slit).continuousAt.comp hc_f2
      exact ((((continuousAt_const.mul hc_z).mul (hc_z.sub continuousAt_const)).mul
        ((continuousAt_const.mul hc_z).cexp)).mul hc_G)
    · refine ContinuousOn.mul continuousOn_const (Continuous.continuousOn ?_)
      dsimp [E_lin]; fun_prop
  have hint_main_ii : IntervalIntegrable (fun u : ℝ => 𝒞           (-A_param t s * (u : ℂ) ^ 2))
      volume a_n b_n := Continuous.intervalIntegrable (by fun_prop) a_n b_n
  have hint_err_ii : IntervalIntegrable
      (fun u : ℝ => (R_rat u - 1) * 𝒞           (-A_param t s * (u : ℂ) ^ 2)) volume a_n b_n :=
    (Set.uIcc_of_le hab_le ▸ hcont_Rrat).intervalIntegrable
  have hJ_split : J_int =
      ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        (∫ u in a_n..b_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) +
      ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        (∫ u in a_n..b_n, (R_rat u - 1) * 𝒞           (-A_param t s * (u : ℂ) ^ 2)) := by
    change ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
      (∫ u in a_n..b_n, R_rat u * 𝒞           (-A_param t s * (u : ℂ) ^ 2)) = _
    have hfun : (fun u : ℝ => R_rat u * 𝒞           (-A_param t s * (u : ℂ) ^ 2)) =
        fun u : ℝ => 𝒞           (-A_param t s * (u : ℂ) ^ 2) +
          (R_rat u - 1) * 𝒞           (-A_param t s * (u : ℂ) ^ 2) := by
      ext u; ring
    rw [hfun, intervalIntegral.integral_add hint_main_ii hint_err_ii, mul_add]
  have herr_int_le : ‖∫ u in a_n..b_n, (R_rat u - 1) * 𝒞           (-A_param t s * (u : ℂ) ^ 2)‖ ≤
      (24 * C_g * K_mom) / y ^ (1 / 3 : ℝ) := by
    have hdom_ii : IntervalIntegrable
        (fun u : ℝ => (24 * C_g / y ^ (1 / 3 : ℝ)) *
          ((1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2))) volume a_n b_n :=
      (hint_mom.const_mul (24 * C_g / y ^ (1 / 3 : ℝ))).intervalIntegrable
    have hpt_le : ∀ u ∈ Icc a_n b_n,
        ‖(R_rat u - 1) * 𝒞           (-A_param t s * (u : ℂ) ^ 2)‖ ≤
          (24 * C_g / y ^ (1 / 3 : ℝ)) * ((1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2)) := by
      intro u hu
      rw [norm_mul, 𝒵               ]
      have hre_A : (-A_param t s * (u : ℂ) ^ 2).re ≤ -c_0 * u ^ 2 := by
        have : (-A_param t s * (u : ℂ) ^ 2).re = -(A_param t s).re * u ^ 2 := by
          rw [← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re]
        rw [this]
        have hnegA : -(A_param t s).re ≤ -c_0 := by
          dsimp [c_0, τ]; linarith only [hA_re]
        exact mul_le_mul_of_nonneg_right hnegA (sq_nonneg u)
      have hR_bound := hgam_approx_s (s_n + I * (u : ℂ)) (hzs_ab u hu)
      set d_z := ‖s_n + I * (u : ℂ) - s‖
      have hdz_le : d_z ≤ y ^ (1 / 3 : ℝ) + |u| := by
        dsimp [d_z]
        rw [show s_n + I * (u : ℂ) - s = (s_n - s) + I * (u : ℂ) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, 𝓹             , one_mul, 𝒯                , 𝒻               ]
        linarith only [hsn_sub_norm]
      have hB_le : (1 + d_z) / ‖s‖ + d_z ^ 3 / ‖s‖ ^ 2 ≤
          (24 / y ^ (1 / 3 : ℝ)) * (1 + |u| + |u| ^ 3) := by
        set q := y ^ (1 / 3 : ℝ)
        have hq_pos : 0 < q := 𝒿                    hy_pos _
        have hq1 : 1 ≤ q := hy13_ge1
        have hq3 : q ^ 3 = y := by
          dsimp [q]; rw [← 𝒴                , ← 𝓂             hy_pos.le]; norm_num
        have h1_le_y : 1 ≤ y := by linarith only [hy_τX, hτ, hX]
        have hq_le_y : q ≤ y := by
          dsimp [q]
          calc y ^ (1 / 3 : ℝ) ≤ y ^ (1 : ℝ) :=
                𝒳                                h1_le_y (by norm_num)
            _ = y := 𝓦             y
        have hq2_le_y : q ^ 2 ≤ y := by
          rw [← hq3]
          have hsqq := sq_nonneg q
          nlinarith only [hq1, hsqq]
        have hq_le_y2 : q ≤ y ^ 2 := hq_le_y.trans (by nlinarith only [h1_le_y])
        have hq4_le_y2 : q ^ 4 ≤ y ^ 2 := by
          calc q ^ 4 = (q ^ 2) ^ 2 := by ring
            _ ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hq2_le_y 2
        have habsu := abs_nonneg u
        have h1_part : (1 + d_z) / ‖s‖ ≤ (2 / q) * (1 + |u|) := by
          calc (1 + d_z) / ‖s‖ ≤ (1 + q + |u|) / y :=
                div_le_div₀ (by positivity) (by linarith only [hdz_le]) hy_pos hs_norm_ge
            _ ≤ (2 * q * (1 + |u|)) / q ^ 2 :=
                div_le_div₀ (by positivity) (by nlinarith only [habsu, hq1]) (by positivity) hq2_le_y
            _ = (2 / q) * (1 + |u|) := by field_simp
        have h2_part : d_z ^ 3 / ‖s‖ ^ 2 ≤ (4 / q) * (1 + |u| ^ 3) := by
          have hcub : d_z ^ 3 ≤ 4 * (q ^ 3 + |u| ^ 3) := by
            have hdiff3 : 0 ≤ (q + |u|) * (q - |u|) ^ 2 :=
              mul_nonneg (by positivity) (sq_nonneg (q - |u|))
            have hid3 : 4 * (q ^ 3 + |u| ^ 3) - (q + |u|) ^ 3 =
                3 * ((q + |u|) * (q - |u|) ^ 2) := by ring
            calc d_z ^ 3 ≤ (q + |u|) ^ 3 := pow_le_pow_left₀ (by dsimp [d_z]; positivity) hdz_le 3
              _ ≤ 4 * (q ^ 3 + |u| ^ 3) := by linarith only [hdiff3, hid3]
          calc d_z ^ 3 / ‖s‖ ^ 2 ≤ (4 * (q ^ 3 + |u| ^ 3)) / y ^ 2 :=
                div_le_div₀ (by positivity) hcub (by positivity) (pow_le_pow_left₀ hy_pos.le hs_norm_ge 2)
            _ = 4 * (q ^ 3 / y ^ 2) + 4 * (|u| ^ 3 / y ^ 2) := by ring
            _ ≤ 4 * (q ^ 3 / q ^ 4) + 4 * (|u| ^ 3 / q) := by
                gcongr
            _ = (4 / q) * (1 + |u| ^ 3) := by field_simp
        calc (1 + d_z) / ‖s‖ + d_z ^ 3 / ‖s‖ ^ 2
            ≤ (2 / q) * (1 + |u|) + (4 / q) * (1 + |u| ^ 3) := add_le_add h1_part h2_part
          _ ≤ (24 / q) * (1 + |u| + |u| ^ 3) := by
              have hdiv_eq : ∀ r : ℝ, r / q = r * (1 / q) := fun r => div_eq_mul_one_div r q
              rw [hdiv_eq 2, hdiv_eq 4, hdiv_eq 24]
              have hq_inv : 0 ≤ 1 / q := by positivity
              have habsu3 : 0 ≤ |u| ^ 3 := by positivity
              nlinarith only [hq_inv, habsu, habsu3]
      calc ‖R_rat u - 1‖ * 𝒜        ((-A_param t s * (u : ℂ) ^ 2).re)
          ≤ (C_g * ((1 + d_z) / ‖s‖ + d_z ^ 3 / ‖s‖ ^ 2)) * 𝒜        (-c_0 * u ^ 2) :=
            mul_le_mul hR_bound (𝒩.mpr               hre_A) (𝒦            _).le (by positivity)
        _ ≤ (C_g * ((24 / y ^ (1 / 3 : ℝ)) * (1 + |u| + |u| ^ 3))) * 𝒜        (-c_0 * u ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le hCg_pos.le) (𝒦            _).le
        _ = (24 * C_g / y ^ (1 / 3 : ℝ)) * ((1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2)) := by
            ring
    calc ‖∫ u in a_n..b_n, (R_rat u - 1) * 𝒞           (-A_param t s * (u : ℂ) ^ 2)‖
        ≤ ∫ u in a_n..b_n, (24 * C_g / y ^ (1 / 3 : ℝ)) *
            ((1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2)) :=
          intervalIntegral.norm_integral_le_of_norm_le hab_le
            (Eventually.of_forall fun u hu => hpt_le u (Ioc_subset_Icc_self hu)) hdom_ii
      _ = (24 * C_g / y ^ (1 / 3 : ℝ)) *
            ∫ u in Ioc a_n b_n, (1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab_le]
      _ ≤ (24 * C_g / y ^ (1 / 3 : ℝ)) * K_mom := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle_univ : (∫ u in Ioc a_n b_n, (1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2)) ≤
              ∫ u : ℝ, (1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2) := by
            conv_rhs => rw [← 𝓧                             ]
            exact setIntegral_mono_set hint_mom.integrableOn
              (Eventually.of_forall fun u => by positivity)
              (LE.le.eventuallyLE (subset_univ _))
          exact hle_univ.trans hKm_ge
      _ = (24 * C_g * K_mom) / y ^ (1 / 3 : ℝ) := by ring
  have hmain_gauss_sub :
      ‖((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
          (∫ u in a_n..b_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) - 1‖ ≤
        ((1 / 𝒥         (Real.pi * τ)) * 36 + τ) / y ^ (1 / 3 : ℝ) := by
    have hA_re_pos : 0 < (A_param t s).re := lt_of_lt_of_le (by positivity) hA_re
    have hgauss_all : (∫ u : ℝ, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) =
        ((Real.pi : ℂ) / A_param t s) ^ (1 / 2 : ℂ) :=
      integral_gaussian_complex hA_re_pos
    have hint_cexp_A : Integrable (fun u : ℝ => 𝒞           (-A_param t s * (u : ℂ) ^ 2)) := by
      refine hint_gauss0.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun u => ?_)
      rw [𝒵               ]
      apply 𝒩.mpr              
      have : (-A_param t s * (u : ℂ) ^ 2).re = -(A_param t s).re * u ^ 2 := by
        rw [← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re]
      rw [this]
      have hnegA : -(A_param t s).re ≤ -c_0 := by dsimp [c_0, τ]; linarith only [hA_re]
      exact mul_le_mul_of_nonneg_right hnegA (sq_nonneg u)
    have hgtail : ‖(∫ u : ℝ, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) -
        (∫ u in a_n..b_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2))‖ ≤
        36 / y ^ (1 / 3 : ℝ) := by
      rw [integral_sub_intervalIntegral_eq hint_cexp_A a_n b_n]
      have hR2_ge1 : 1 ≤ R / 2 := by dsimp [R]; linarith only [hy23_big, hτ]
      have hδ1 := (abs_le.mp hδ_le1).1
      have hδ2 := (abs_le.mp hδ_le1).2
      have ha_le : a_n ≤ -(R / 2) := by dsimp [a_n]; linarith only [hδ1, hR2_ge1]
      have hb_ge : R / 2 ≤ b_n := by dsimp [b_n]; linarith only [hδ2, hR2_ge1]
      have hc0R : 4 ≤ c_0 * (R / 2) := by
        dsimp [c_0]
        rw [show 1 / (2 * τ) * (R / 2) = R / (4 * τ) by ring, le_div_iff₀ (by positivity)]
        linarith only [hy23_big, hτ]
      have hpt_dom : ∀ u : ℝ, ‖𝒞           (-A_param t s * (u : ℂ) ^ 2)‖ ≤
          (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2) := by
        intro u
        rw [𝒵               ]
        have hsqu := sq_nonneg u
        have hre : (-A_param t s * (u : ℂ) ^ 2).re ≤ -c_0 * u ^ 2 := by
          have : (-A_param t s * (u : ℂ) ^ 2).re = -(A_param t s).re * u ^ 2 := by
            rw [← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re]
          rw [this]
          have hnegA : -(A_param t s).re ≤ -c_0 := by dsimp [c_0, τ]; linarith only [hA_re]
          exact mul_le_mul_of_nonneg_right hnegA hsqu
        calc 𝒜        ((-A_param t s * (u : ℂ) ^ 2).re)
            ≤ 1 * 𝒜        (-c_0 * u ^ 2) := by rw [one_mul]; exact 𝒩.mpr               hre
          _ ≤ (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith only [hsqu]) (𝒦            _).le
      have hdom_all : Integrable (fun u : ℝ => (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2)) := by
        refine (hint_mom.const_mul 2).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (Eventually.of_forall fun u => ?_)
        rw [𝒰                   (by positivity)]
        have : 1 + 2 * u ^ 2 ≤ 2 * (1 + |u| + |u| ^ 3) := by
          rw [← sq_abs u]
          have habsu := abs_nonneg u
          have hcub0 : 0 ≤ |u| * (|u| - 1) ^ 2 := mul_nonneg habsu (sq_nonneg (|u| - 1))
          have hsq_u := sq_nonneg |u|
          have hid : 2 * (1 + |u| + |u| ^ 3) - (1 + 2 * |u| ^ 2) =
              1 + 2 * (|u| * (|u| - 1) ^ 2) + 2 * |u| ^ 2 := by ring
          linarith only [hcub0, hsq_u, hid]
        calc (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2)
            ≤ (2 * (1 + |u| + |u| ^ 3)) * 𝒜        (-c_0 * u ^ 2) :=
              mul_le_mul_of_nonneg_right this (𝒦            _).le
          _ = 2 * ((1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2)) := by ring
      have htail18 : (∫ u in Iic (-(R / 2)), (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2)) +
          (∫ u in Ioi (R / 2), (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2)) ≤
          18 * 𝒜        (-(c_0 / 2) * (R / 2) ^ 2) := by
        simpa only [show (2 : ℝ) * (1 + 8) = 18 by norm_num] using
          integral_poly_exp_neg_sq_tails_le hc0_pos hR2_ge1 hc0R zero_le_one
      have hexp_le_inv : 𝒜        (-(c_0 / 2) * (R / 2) ^ 2) ≤ 1 / y ^ (1 / 3 : ℝ) := by
        rw [show -(c_0 / 2) * (R / 2) ^ 2 = -((c_0 / 2) * (R / 2) ^ 2) by ring, 𝔐           , one_div]
        refine inv_anti₀ (𝒿                    hy_pos _) ?_
        have hlin : y ^ (1 / 3 : ℝ) ≤ (c_0 / 2) * (R / 2) ^ 2 := by
          dsimp [c_0, R]
          have hy43 : (y ^ (2 / 3 : ℝ)) ^ 2 = y ^ (1 / 3 : ℝ) * y := by
            have hp : y ^ (1 / 3 : ℝ) * y ^ (1 : ℝ) = y ^ ((1 / 3 : ℝ) + 1) :=
              (𝓇             hy_pos (1 / 3) 1).symm
            rw [𝓦            ] at hp
            rw [← 𝒴                , ← 𝓂             hy_pos.le, hp]
            norm_num
          have hrew : (1 / (2 * τ) / 2) * (y ^ (2 / 3 : ℝ) / 2) ^ 2 =
              ((y ^ (2 / 3 : ℝ)) ^ 2) / (16 * τ) := by ring
          rw [hrew, hy43, le_div_iff₀ (by positivity)]
          have hy_16τ : 16 * τ ≤ y := by
            have hle1 : y ^ (1 / 3 : ℝ) ≤ y := by
              have h1 : y ^ (1 / 3 : ℝ) ≤ y ^ (1 : ℝ) :=
                𝒳                                (by linarith only [hy_τX, hτ, hX]) (by norm_num)
              rwa [𝓦            ] at h1
            linarith only [hy13_right, hle1, hτ]
          exact mul_le_mul_of_nonneg_left hy_16τ (𝓃                hy_pos.le _)
        have hexp1 := 𝒷                   ((c_0 / 2) * (R / 2) ^ 2)
        exact hlin.trans (by linarith only [hexp1])
      calc ‖(∫ u in Iic a_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) +
              (∫ u in Ioi b_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2))‖
          ≤ (∫ u in Iic a_n, ‖𝒞           (-A_param t s * (u : ℂ) ^ 2)‖) +
              (∫ u in Ioi b_n, ‖𝒞           (-A_param t s * (u : ℂ) ^ 2)‖) :=
            (norm_add_le _ _).trans
              (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))
        _ ≤ (∫ u in Iic a_n, (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2)) +
              (∫ u in Ioi b_n, (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2)) :=
            add_le_add
              (integral_mono hint_cexp_A.norm.integrableOn hdom_all.integrableOn hpt_dom)
              (integral_mono hint_cexp_A.norm.integrableOn hdom_all.integrableOn hpt_dom)
        _ ≤ (∫ u in Iic (-(R / 2)), (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2)) +
              (∫ u in Ioi (R / 2), (1 + 2 * u ^ 2) * 𝒜        (-c_0 * u ^ 2)) :=
            add_le_add
              (setIntegral_mono_set hdom_all.integrableOn
                (Eventually.of_forall fun u => by positivity)
                (LE.le.eventuallyLE (Iic_subset_Iic.mpr ha_le)))
              (setIntegral_mono_set hdom_all.integrableOn
                (Eventually.of_forall fun u => by positivity)
                (LE.le.eventuallyLE (Ioi_subset_Ioi hb_ge)))
        _ ≤ 18 * (1 / y ^ (1 / 3 : ℝ)) := htail18.trans (mul_le_mul_of_nonneg_left hexp_le_inv (by norm_num))
        _ ≤ 36 / y ^ (1 / 3 : ℝ) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hQ_sub1 := norm_gaussian_prefactor_sub_one_le ht hs_im_ge
    have hQ_sub1' : ‖((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        ((Real.pi : ℂ) / A_param t s) ^ (1 / 2 : ℂ) - 1‖ ≤ τ / y ^ (1 / 3 : ℝ) := by
      dsimp [τ]
      refine hQ_sub1.trans ?_
      have hy13_le_3s : y ^ (1 / 3 : ℝ) ≤ 3 * ‖s‖ := by
        have h1 : y ^ (1 / 3 : ℝ) ≤ y ^ (1 : ℝ) :=
          𝒳                                (by linarith only [hy_τX, hτ, hX]) (by norm_num)
        rw [𝓦            ] at h1
        linarith only [h1, hs_norm_ge, hy_pos]
      exact div_le_div_of_nonneg_left hτ.le (by positivity) hy13_le_3s
    have hsplit_Q : ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        (∫ u in a_n..b_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) - 1 =
        (((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
          ((Real.pi : ℂ) / A_param t s) ^ (1 / 2 : ℂ) - 1) -
        ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
          ((∫ u : ℝ, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) -
            (∫ u in a_n..b_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2))) := by
      rw [hgauss_all]; ring
    rw [hsplit_Q]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, 𝒯                , 𝒰                   (by positivity)]
    calc ‖((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
            ((Real.pi : ℂ) / A_param t s) ^ (1 / 2 : ℂ) - 1‖ +
          (1 / 𝒥         (Real.pi * τ)) *
            ‖(∫ u : ℝ, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) -
              (∫ u in a_n..b_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2))‖
        ≤ τ / y ^ (1 / 3 : ℝ) + (1 / 𝒥         (Real.pi * τ)) * (36 / y ^ (1 / 3 : ℝ)) :=
          add_le_add hQ_sub1' (mul_le_mul_of_nonneg_left hgtail (by positivity))
      _ = ((1 / 𝒥         (Real.pi * τ)) * 36 + τ) / y ^ (1 / 3 : ℝ) := by ring
  have hJ_sub1 : ‖J_int - 1‖ ≤ C_J / y ^ (1 / 3 : ℝ) := by
    have hrew : J_int - 1 =
        (((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
          (∫ u in a_n..b_n, 𝒞           (-A_param t s * (u : ℂ) ^ 2)) - 1) +
        ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
          (∫ u in a_n..b_n, (R_rat u - 1) * 𝒞           (-A_param t s * (u : ℂ) ^ 2)) := by
      rw [hJ_split]; ring
    rw [hrew]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, 𝒯                , 𝒰                   (by positivity)]
    calc _ ≤ ((1 / 𝒥         (Real.pi * τ)) * 36 + τ) / y ^ (1 / 3 : ℝ) +
          (1 / 𝒥         (Real.pi * τ)) * ((24 * C_g * K_mom) / y ^ (1 / 3 : ℝ)) :=
          add_le_add hmain_gauss_sub (mul_le_mul_of_nonneg_left herr_int_le (by positivity))
      _ ≤ C_J / y ^ (1 / 3 : ℝ) := by
          dsimp [C_J]
          rw [← mul_div_assoc, ← add_div]
          have hnum_le : (1 / 𝒥         (Real.pi * τ)) * 36 + τ +
              (1 / 𝒥         (Real.pi * τ)) * (24 * C_g * K_mom) ≤
              (1 / 𝒥         (Real.pi * τ)) * (24 * C_g * K_mom + 36) + τ + 1 := by
            have hid : (1 / 𝒥         (Real.pi * τ)) * (24 * C_g * K_mom + 36) + τ + 1 -
                ((1 / 𝒥         (Real.pi * τ)) * 36 + τ +
                  (1 / 𝒥         (Real.pi * τ)) * (24 * C_g * K_mom)) = 1 := by ring
            linarith only [hid]
          exact div_le_div_of_nonneg_right hnum_le (by positivity)
  have hJ_norm_le2 : ‖J_int‖ ≤ 2 := by
    have hCJ_le : C_J / y ^ (1 / 3 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [hy13_left, hX]
    have h1 : ‖J_int‖ ≤ ‖J_int - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le (J_int - 1) 1
    rw [norm_one] at h1
    linarith only [h1, hJ_sub1, hCJ_le]
  have hcomb_J : ‖𝒞           w_n * J_int - 1‖ ≤ (2 + C_J) / y ^ (1 / 3 : ℝ) := by
    have hsplit : 𝒞           w_n * J_int - 1 =
        (𝒞           w_n - 1) * J_int + (J_int - 1) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc ‖𝒞           w_n - 1‖ * ‖J_int‖ + ‖J_int - 1‖
        ≤ (1 / y ^ (1 / 3 : ℝ)) * 2 + C_J / y ^ (1 / 3 : ℝ) :=
          add_le_add (mul_le_mul hexp_wn_sub hJ_norm_le2 (norm_nonneg _) (by positivity)) hJ_sub1
      _ = (2 + C_J) / y ^ (1 / 3 : ℝ) := by ring
  exact mul_le_mul hf_le hcomb_J (norm_nonneg _) (𝒦            _).le

/-- **Dobner's Theorem 2 (Specialized to `Φ` on Vertical Strips)**:
For any `t < 0`, `X > 0`, and `ε > 0`, `xi_t t (J_t t s) / gamma_t t s` converges uniformly
to `F_t t s` on `{s : ℂ | |s.re| ≤ X}` as `s.im → +∞`. -/
theorem exists_xi_t_div_gamma_t_approx_F_t {t : ℝ} (ht : t < 0) (X : ℝ) (hX : 0 < X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₁ : ℝ, 100 ≤ Y₁ ∧ ∀ s : ℂ, Y₁ ≤ s.im → |s.re| ≤ X →
      gamma_t t s ≠ 0 ∧ ‖xi_t t (J_t t s) / gamma_t t s - F_t t s‖ < ε := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  obtain ⟨Y_gt, hY_gt100, hY_gt⟩ := exists_norm_gamma_t_ge_strip ht X hX
  obtain ⟨Y_gam, hY_gam100, C_g, hCg_pos, hgam_approx⟩ := exists_gammaFactor_ratio_approx X hX
  obtain ⟨Y_gstrip, _, hY_gstrip⟩ := exists_norm_gammaFactor_ge_strip X hX
  obtain ⟨Y_cont, hY_cont100, hcont⟩ := exists_I_tn_contour_approx ht X hX
  -- Fixed constants depending only on `t`, `X`, `C_g`:
  set g_strip : ℕ → ℝ := fun n =>
    𝒜        (-(τ / 4) * (𝒢        ((n : ℝ) + 1)) ^ 2 + X * 𝒢        ((n : ℝ) + 1))
  have hsum_strip : Summable g_strip := summable_exp_neg_mul_log_sq (by positivity) X
  set S_X : ℝ := (∑' n : ℕ, g_strip n) + 1
  have hSX_pos : 0 < S_X := by
    dsimp [S_X]
    have h0 : 0 ≤ ∑' n : ℕ, g_strip n := tsum_nonneg fun _ => (𝒦            _).le
    linarith
  have hp2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa [𝔒           , 𝓱           ] using
      (summable_nat_add_iff 1).mpr (𝓒.mpr                             one_lt_two)
  set S_p2 : ℝ := (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) + 1
  have hSp2_pos : 0 < S_p2 := by
    dsimp [S_p2]
    have h0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := tsum_nonneg fun _ => by positivity
    linarith
  set c_0 : ℝ := 1 / (2 * τ)
  have hc0_pos : 0 < c_0 := by dsimp [c_0]; positivity
  have hint_mom := integrable_poly3_exp_neg_sq hc0_pos
  set K_mom : ℝ := (∫ u : ℝ, (1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2)) + 1
  have hKmom_pos : 0 < K_mom := by
    dsimp [K_mom]
    have : 0 ≤ ∫ u : ℝ, (1 + |u| + |u| ^ 3) * 𝒜        (-c_0 * u ^ 2) :=
      integral_nonneg fun u => by positivity
    linarith
  have hint_gauss0 : Integrable (fun u : ℝ => 𝒜        (-c_0 * u ^ 2)) :=
    integrable_exp_neg_mul_sq hc0_pos
  set K_gauss : ℝ := (∫ u : ℝ, 𝒜        (-c_0 * u ^ 2)) + 1
  have hKgauss_pos : 0 < K_gauss := by
    dsimp [K_gauss]
    have : 0 ≤ ∫ u : ℝ, 𝒜        (-c_0 * u ^ 2) :=
      integral_nonneg fun u => (𝒦            _).le
    linarith only [this]
  -- Select `Y₁` via `Filter.atTop`:
  suffices hev : ∀ᶠ y : ℝ in atTop, ∀ s : ℂ, s.im = y → |s.re| ≤ X →
      gamma_t t s ≠ 0 ∧ ‖xi_t t (J_t t s) / gamma_t t s - F_t t s‖ < ε by
    obtain ⟨Y₀, hY₀⟩ := 𝓴.mp                       hev
    refine ⟨max Y₀ 100, le_max_right _ _, fun s hs hx => ?_⟩
    exact hY₀ s.im ((le_max_left _ _).trans hs) s rfl hx
  set C_J : ℝ := (1 / 𝒥         (Real.pi * τ)) * (24 * C_g * K_mom + 36) + τ + 1
  have hCJ_pos : 0 < C_J := by dsimp [C_J]; positivity
  set C_med : ℝ := 1 + (1 / 𝒥         (Real.pi * τ)) * (1 + 28 * C_g) * K_gauss
  have hCmed_pos : 0 < C_med := by dsimp [C_med]; positivity
  set C_large : ℝ := 50 * 𝒥         (Real.pi / τ) + 41
  have hClarge_pos : 0 < C_large := by dsimp [C_large]; positivity
  -- Filter conditions for `y`:
  have htend_small : ∀ᶠ y : ℝ in atTop, S_X * (2 + C_J) / y ^ (1 / 3 : ℝ) < ε / 6 := by
    have ht0 : Tendsto (fun y : ℝ => S_X * (2 + C_J) / y ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    exact ht0.eventually (gt_mem_nhds (by positivity))
  have htend_med : ∀ᶠ y : ℝ in atTop,
      C_med * S_p2 * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) < ε / 6 := by
    have h1 : Tendsto (fun y : ℝ => y ^ (2 / 3 : ℝ) / (16 * τ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).atTop_div_const (by positivity)
    have h2 : Tendsto (fun y : ℝ => C_med * S_p2 * 𝒜        (-(y ^ (2 / 3 : ℝ) / (16 * τ))))
        atTop (𝓝 (C_med * S_p2 * 0)) :=
      (𝓣.comp                                    h1).const_mul _
    rw [mul_zero] at h2
    exact (h2.congr fun y => by ring_nf).eventually (gt_mem_nhds (by positivity))
  have htend_exp_y : ∀ᶠ y : ℝ in atTop,
      𝒜        (-y) < min (ε / 6) (ε / (3 * C_large * S_p2)) :=
    𝓣.eventually                                    (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (max (max Y_gt Y_gam) (max Y_gstrip (max Y_cont (τ + 2 * X + 200)))),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop
      (max (16 * (X + 2) + C_J + 100) (40 * (τ + 1))),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop (32 * τ + 100),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).eventually_ge_atTop
      (max (40 * τ + 20 * (X + 2)) (20 * τ * 𝒢        (80 * τ + 2) + 100)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop (80 * τ + 10),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop (1 / τ + 1),
    htend_small, htend_med, htend_exp_y] with
    y hy_Y hy13_big hy23_big hy35_big hy15_big hy25_invτ hsmall_ε hmed_ε hexp_y_ε
    s hs_im hx
  have hy_Y_gt : Y_gt ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy_Y
  have hy_Y_gam : Y_gam ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy_Y
  have hy_Y_gs : Y_gstrip ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy_Y
  have hy_Y_cont : Y_cont ≤ y :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_Y
  have hy_τX : τ + 2 * X + 200 ≤ y :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_Y
  have hy_pos : 0 < y := by linarith
  have hs_im_ge : -t + 100 ≤ s.im := by rw [hs_im]; dsimp [τ] at hy_τX; linarith
  obtain ⟨hgt_ge, hgt_ne⟩ := hY_gt s (hs_im ▸ hy_Y_gt) hx
  rw [hs_im] at hgt_ge
  refine ⟨hgt_ne, ?_⟩
  obtain ⟨hA_re, hA_ne, hinv_A_le, h4s_ne⟩ := A_param_estimates ht hs_im_ge
  have hgam_s_ne : gammaFactor s ≠ 0 := (hY_gstrip s (hs_im ▸ hy_Y_gs) hx).2
  have hs_norm_ge : y ≤ ‖s‖ := by
    have := 𝒱                      s
    rwa [hs_im, abs_of_pos hy_pos] at this
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp hs_pos.ne'
  -- Express `xi_t t (J_t t s) / gamma_t t s - F_t t s` as `∑' n : ℕ, d_n n`
  set w := J_t t s
  set d_n : ℕ → ℂ := fun n => I_tn t n w / gamma_t t s - f_tn t n s
  have hsum_Itn : Summable (fun n : ℕ => I_tn t n w) := by
    refine Summable.of_norm ?_
    exact .of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_integral_le_integral_norm _) (summable_integral_norm_phiTerm ht w)
  have hsum_d : Summable d_n := (hsum_Itn.div_const (gamma_t t s)).sub (summable_f_tn ht s)
  have htsum_eq : xi_t t w / gamma_t t s - F_t t s = ∑' n : ℕ, d_n n := by
    rw [xi_t_eq_tsum_I_tn ht w, F_t, ← tsum_div_const,
      ← (hsum_Itn.div_const (gamma_t t s)).tsum_sub (summable_f_tn ht s)]
  rw [htsum_eq]
  -- Cutoff indices `M₁ ≤ M₂`
  set M₁ : ℕ := 𝓪         (𝒜        (y ^ (1 / 3 : ℝ) / τ))
  set M₂ : ℕ := 𝓪         (𝒜        (y ^ (3 / 5 : ℝ) / τ))
  have hM₁M₂ : M₁ ≤ M₂ := by
    apply Nat.floor_mono
    apply 𝒩.mpr              
    exact div_le_div_of_nonneg_right
      (𝒳                                (by linarith) (by norm_num)) hτ.le
  have hM₂_le : (M₂ : ℝ) ≤ 𝒜        (y ^ (3 / 5 : ℝ) / τ) :=
    𝓸            (𝒦            _).le
  rw [← hsum_d.sum_add_tsum_nat_add M₂, ← 𝕳                            _ hM₁M₂]
  -- Bound contour error sum: for ANY subset `S ⊆ Finset.range M₂` and `n ∈ S`, `τ * L ≤ y^(3/5)`
  have hn_lt_M₂_log : ∀ {n : ℕ}, n < M₂ → τ * 𝒢        ((n : ℝ) + 1) ≤ y ^ (3 / 5 : ℝ) := by
    intro n hn
    have hn1 : (n : ℝ) + 1 ≤ (M₂ : ℝ) := by exact_mod_cast 𝔓                 hn
    have hexp_le : (n : ℝ) + 1 ≤ 𝒜        (y ^ (3 / 5 : ℝ) / τ) := hn1.trans hM₂_le
    have hlog_le : 𝒢        ((n : ℝ) + 1) ≤ y ^ (3 / 5 : ℝ) / τ := by
      rw [← 𝓢            (y ^ (3 / 5 : ℝ) / τ)]
      exact 𝓔               (by positivity) hexp_le
    have := (le_div_iff₀ hτ).mp hlog_le
    linarith
  have hcont_sum_small : (M₂ : ℝ) * (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y)) ≤
      𝒜        (-y) := by
    have hy35_le_y : y ^ (3 / 5 : ℝ) / τ ≤ y := by
      rw [div_le_iff₀ hτ]
      have hy35_25 : y ^ (3 / 5 : ℝ) * y ^ (2 / 5 : ℝ) = y := by
        rw [← 𝓇             hy_pos]; norm_num
      have h1_le_τy25 : 1 ≤ τ * y ^ (2 / 5 : ℝ) := by
        have h1 : 1 / τ ≤ y ^ (2 / 5 : ℝ) := by linarith only [hy25_invτ]
        have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
        rwa [mul_one_div_cancel hτ.ne'] at h2
      have hmul := mul_le_mul_of_nonneg_left h1_le_τy25 (𝓃                hy_pos.le (3 / 5 : ℝ))
      calc y ^ (3 / 5 : ℝ) = y ^ (3 / 5 : ℝ) * 1 := (mul_one _).symm
        _ ≤ y ^ (3 / 5 : ℝ) * (τ * y ^ (2 / 5 : ℝ)) := hmul
        _ = (y ^ (3 / 5 : ℝ) * y ^ (2 / 5 : ℝ)) * τ := by ring
        _ = y * τ := by rw [hy35_25]
    have hy43_ge : 36 * τ * y ≤ y ^ (4 / 3 : ℝ) := by
      have h1 : y * y ^ (1 / 3 : ℝ) = y ^ (4 / 3 : ℝ) := by
        have hp : y ^ (1 : ℝ) * y ^ (1 / 3 : ℝ) = y ^ ((1 : ℝ) + 1 / 3) :=
          (𝓇             hy_pos 1 (1 / 3)).symm
        rw [𝓦            ] at hp; norm_num at hp; exact hp
      have h40 : 40 * (τ + 1) ≤ y ^ (1 / 3 : ℝ) :=
        (le_max_right _ _).trans hy13_big
      have hmul := mul_le_mul_of_nonneg_left h40 hy_pos.le
      have hτy := mul_pos hτ hy_pos
      linarith only [h1, hmul, hτy, hy_pos]
    calc (M₂ : ℝ) * (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y))
        ≤ 𝒜        y * (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y)) := by
          gcongr; exact hM₂_le.trans (𝒩.mpr               hy35_le_y)
      _ = 𝒜        (5 * y - y ^ (4 / 3 : ℝ) / (6 * τ)) := by
          rw [← 𝔧           , ← 𝒬           ]; congr 1; ring
      _ ≤ 𝒜        (-y) := by
          apply 𝒩.mpr              
          have : 6 * y ≤ y ^ (4 / 3 : ℝ) / (6 * τ) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith only [hy43_ge])
          linarith only [this]
  -- Helper for `n < M₂`: decompose `d_n n` via `exists_I_tn_contour_approx` and `vertIntegrand_master_eq`
  set R := y ^ (2 / 3 : ℝ)
  have hR_pos : 0 < R := 𝒿                    hy_pos _
  have h_decomp_small_med : ∀ {n : ℕ} (hn : n < M₂),
      let L : ℝ := 𝒢        ((n : ℝ) + 1)
      let s_n : ℂ := s + (L : ℂ) / (2 * A_param t s)
      let δ_n : ℝ := s_n.im - y
      let w_n : ℂ := (τ : ℂ) ^ 2 * (L : ℂ) ^ 2 / (4 * (4 * s + (τ : ℂ)))
      let E_lin : ℂ → ℂ := fun z =>
        ((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) * (z - s) +
          (1 / (4 * s)) * (z - s) ^ 2
      let J_int : ℂ := ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        ∫ u in (-R - δ_n)..(R - δ_n),
          (gammaFactor (s_n + I * (u : ℂ)) / (gammaFactor s * 𝒞           (E_lin (s_n + I * (u : ℂ))))) *
            𝒞           (-A_param t s * (u : ℂ) ^ 2)
      |δ_n| ≤ 1 ∧
        ‖d_n n - f_tn t n s * (𝒞           w_n * J_int - 1)‖ ≤
          𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y) := by
    intro n hn L s_n δ_n w_n E_lin J_int
    have hτL := hn_lt_M₂_log hn
    have hc := hcont s (hs_im ▸ hy_Y_cont) hx n (by simpa [hs_im, τ] using hτL)
    simp only [hs_im] at hc
    obtain ⟨hδ_le1, hI_approx⟩ := hc
    refine ⟨hδ_le1, ?_⟩
    -- Rewrite the shifted integral using `vertIntegrand_master_eq`!
    have hint_eq : ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
        (∫ u in (-R - δ_n)..(R - δ_n), vertIntegrand t n s (s_n + I * (u : ℂ))) =
        gamma_t t s * (f_tn t n s * (𝒞           w_n * J_int)) := by
      have hpt : ∀ u : ℝ, vertIntegrand t n s (s_n + I * (u : ℂ)) =
          (gamma_t t s * f_tn t n s * 𝒞           w_n) *
            ((gammaFactor (s_n + I * (u : ℂ)) /
                (gammaFactor s * 𝒞           (E_lin (s_n + I * (u : ℂ))))) *
              𝒞           (-A_param t s * (u : ℂ) ^ 2)) := by
        intro u
        have hm := vertIntegrand_master_eq ht n hgam_s_ne h4s_ne hs0 (z := s_n + I * (u : ℂ))
        dsimp only at hm
        rw [hm]
        have hzu : A_param t s * (s_n + I * (u : ℂ) - s_n) ^ 2 = -A_param t s * (u : ℂ) ^ 2 := by
          linear_combination A_param t s * (u : ℂ) ^ 2 * 𝓬           
        rw [hzu]
        dsimp [w_n, L, s_n, E_lin, τ]
        ring
      simp_rw [hpt, intervalIntegral.integral_const_mul]
      dsimp [J_int, τ]
      ring
    have hd_sub : d_n n - f_tn t n s * (𝒞           w_n * J_int - 1) =
        (I_tn t n w - ((1 / 𝒥         (Real.pi * (-t)) : ℝ) : ℂ) *
          (∫ u in (-R - δ_n)..(R - δ_n), vertIntegrand t n s (s_n + I * (u : ℂ)))) /
          gamma_t t s := by
      dsimp [d_n]
      rw [hint_eq]
      field_simp
      ring
    rw [hd_sub, norm_div]
    exact div_le_div₀ (𝒦            _).le hI_approx (𝒦            _) hgt_ge
  -- Bound `1`: Small `n` (`n ∈ Finset.range M₁`, so `τ * L ≤ y^(1/3)`) via `norm_saddle_factor_small_le`!
  have hpiece1 : ‖∑ n ∈ 𝓆            M₁, d_n n‖ < ε / 3 := by
    have hterm_small : ∀ n ∈ 𝓆            M₁,
        ‖d_n n‖ ≤ 𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y) +
          g_strip n * ((2 + C_J) / y ^ (1 / 3 : ℝ)) := by
      intro n hn_mem
      have hn_M₁ : n < M₁ := 𝔑.mp                hn_mem
      have hn_M₂ : n < M₂ := lt_of_lt_of_le hn_M₁ hM₁M₂
      obtain ⟨hδ_le1, hcont_n⟩ := h_decomp_small_med hn_M₂
      set L : ℝ := 𝒢        ((n : ℝ) + 1)
      have hτL_small : τ * L ≤ y ^ (1 / 3 : ℝ) := by
        have hn1 : (n : ℝ) + 1 ≤ (M₁ : ℝ) := by exact_mod_cast 𝔓                 hn_M₁
        have hM₁_le : (M₁ : ℝ) ≤ 𝒜        (y ^ (1 / 3 : ℝ) / τ) :=
          𝓸            (𝒦            _).le
        have hlog_le : L ≤ y ^ (1 / 3 : ℝ) / τ := by
          rw [← 𝓢            (y ^ (1 / 3 : ℝ) / τ)]
          exact 𝓔               (by positivity) (hn1.trans hM₁_le)
        have := (le_div_iff₀ hτ).mp hlog_le
        linarith only [this]
      have hKm_ge : (∫ u : ℝ, (1 + |u| + |u| ^ 3) * 𝒜        (-(1 / (2 * (-t))) * u ^ 2)) ≤ K_mom := by
        dsimp [K_mom, c_0, τ]; linarith only
      have hy13_left : 16 * (X + 2) + ((1 / 𝒥         (Real.pi * (-t))) * (24 * C_g * K_mom + 36) + (-t) + 1) + 100 ≤
          (s.im) ^ (1 / 3 : ℝ) := by
        rw [hs_im]; exact (le_max_left _ _).trans hy13_big
      have hy13_right : 40 * ((-t) + 1) ≤ (s.im) ^ (1 / 3 : ℝ) := by
        rw [hs_im]; exact (le_max_right _ _).trans hy13_big
      have hsm_prod := norm_saddle_factor_small_le ht hX hCg_pos hKmom_pos hKm_ge hx
        (hs_im ▸ hy_τX) hgam_s_ne hy13_left hy13_right (hs_im ▸ hy23_big)
        (fun z hz => hgam_approx s z (hs_im ▸ hy_Y_gam) hx hz)
        (hs_im ▸ hτL_small) (hs_im ▸ hδ_le1)
      simp only [hs_im] at hsm_prod
      set s_n : ℂ := s + (L : ℂ) / (2 * A_param t s)
      set δ_n : ℝ := s_n.im - y
      set w_n : ℂ := (τ : ℂ) ^ 2 * (L : ℂ) ^ 2 / (4 * (4 * s + (τ : ℂ)))
      set E_lin : ℂ → ℂ := fun z =>
        ((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) * (z - s) +
          (1 / (4 * s)) * (z - s) ^ 2
      set J_int : ℂ := ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        ∫ u in (-R - δ_n)..(R - δ_n),
          (gammaFactor (s_n + I * (u : ℂ)) / (gammaFactor s * 𝒞           (E_lin (s_n + I * (u : ℂ))))) *
            𝒞           (-A_param t s * (u : ℂ) ^ 2)
      have htri_dn : ‖d_n n‖ ≤ ‖d_n n - f_tn t n s * (𝒞           w_n * J_int - 1)‖ +
          ‖f_tn t n s‖ * ‖𝒞           w_n * J_int - 1‖ := by
        have h1 := norm_add_le (d_n n - f_tn t n s * (𝒞           w_n * J_int - 1))
          (f_tn t n s * (𝒞           w_n * J_int - 1))
        rw [sub_add_cancel, norm_mul] at h1
        exact h1
      exact htri_dn.trans (add_le_add hcont_n hsm_prod)
    -- Sum `hterm_small` over `n ∈ Finset.range M₁`!
    have hM₁_le_M₂_r : (M₁ : ℝ) ≤ (M₂ : ℝ) := 𝔀.mpr           hM₁M₂
    have hsum_g_M₁ : ∑ n ∈ 𝓆            M₁, g_strip n ≤ S_X := by
      have h1 : ∑ n ∈ 𝓆            M₁, g_strip n ≤ ∑' n : ℕ, g_strip n :=
        hsum_strip.sum_le_tsum (𝓆            M₁) fun _ _ => (𝒦            _).le
      dsimp [S_X]; linarith only [h1]
    calc ‖∑ n ∈ 𝓆            M₁, d_n n‖
        ≤ ∑ n ∈ 𝓆            M₁, ‖d_n n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ 𝓆            M₁,
            (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y) +
              g_strip n * ((2 + C_J) / y ^ (1 / 3 : ℝ))) :=
          𝔎                 hterm_small
      _ = (M₁ : ℝ) * (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y)) +
            (∑ n ∈ 𝓆            M₁, g_strip n) * ((2 + C_J) / y ^ (1 / 3 : ℝ)) := by
          rw [𝔡                     , 𝔲               , 𝕹                , nsmul_eq_mul,
            ← 𝔳             ]
      _ ≤ (M₂ : ℝ) * (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y)) +
            S_X * ((2 + C_J) / y ^ (1 / 3 : ℝ)) := by
          gcongr
      _ ≤ 𝒜        (-y) + S_X * (2 + C_J) / y ^ (1 / 3 : ℝ) := by
          have : S_X * ((2 + C_J) / y ^ (1 / 3 : ℝ)) = S_X * (2 + C_J) / y ^ (1 / 3 : ℝ) :=
            (mul_div_assoc _ _ _).symm
          rw [this]; exact add_le_add hcont_sum_small le_rfl
      _ < ε / 6 + ε / 6 := add_lt_add (lt_of_lt_of_le hexp_y_ε (min_le_left _ _)) hsmall_ε
      _ = ε / 3 := by ring
  -- Bound `2`: Medium `n` (`n ∈ Finset.Ico M₁ M₂`, so `y^(1/3) < τ * L ≤ y^(3/5)`)
  have hpiece2 : ‖∑ n ∈ 𝓓          M₁ M₂, d_n n‖ < ε / 3 := by
    have hterm_med : ∀ n ∈ 𝓓          M₁ M₂,
        ‖d_n n‖ ≤ 𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y) +
          C_med * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) * (1 / ((n : ℝ) + 1) ^ 2) := by
      intro n hn_mem
      obtain ⟨hn_ge_M₁, hn_lt_M₂⟩ := 𝕸.mp              hn_mem
      obtain ⟨hδ_le1, hcont_n⟩ := h_decomp_small_med hn_lt_M₂
      set L : ℝ := 𝒢        ((n : ℝ) + 1)
      have hτL_cut : τ * L ≤ y ^ (3 / 5 : ℝ) := hn_lt_M₂_log hn_lt_M₂
      have hτL_gt : y ^ (1 / 3 : ℝ) < τ * L := by
        have hlt_fl : 𝒜        (y ^ (1 / 3 : ℝ) / τ) < (M₁ : ℝ) + 1 :=
          𝓡                    _
        have hn1_ge : (M₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast 𝔰                    hn_ge_M₁ 1
        have hlog_lt : y ^ (1 / 3 : ℝ) / τ < L := by
          rw [← 𝓢            (y ^ (1 / 3 : ℝ) / τ)]
          exact 𝔶               (𝒦            _) (lt_of_lt_of_le hlt_fl hn1_ge)
        exact ((div_lt_iff₀ hτ).mp hlog_lt).trans_eq (mul_comm _ _)
      have hy13_16X : 16 * (X + 2) ≤ (s.im) ^ (1 / 3 : ℝ) := by
        rw [hs_im]
        have := (le_max_left _ _).trans hy13_big
        linarith only [this, hCJ_pos]
      have hy13_10 : 10 ≤ (s.im) ^ (1 / 3 : ℝ) := by
        rw [hs_im]
        have := (le_max_right _ _).trans hy13_big
        linarith only [this, hτ]
      have hKg_ge : (∫ u : ℝ, 𝒜        (-(1 / (2 * (-t))) * u ^ 2)) ≤ K_gauss := by
        dsimp [K_gauss, c_0, τ]; linarith only
      have hmed_prod := norm_saddle_factor_med_le ht hX hCg_pos hKgauss_pos hKg_ge hx
        (hs_im ▸ hy_τX) hy13_16X hy13_10 (hs_im ▸ hy23_big)
        (fun z hz => hgam_approx s z (hs_im ▸ hy_Y_gam) hx hz)
        (hs_im ▸ hτL_gt) (hs_im ▸ hτL_cut) (hs_im ▸ hδ_le1)
      simp only [hs_im] at hmed_prod
      set s_n : ℂ := s + (L : ℂ) / (2 * A_param t s)
      set δ_n : ℝ := s_n.im - y
      set w_n : ℂ := (τ : ℂ) ^ 2 * (L : ℂ) ^ 2 / (4 * (4 * s + (τ : ℂ)))
      set E_lin : ℂ → ℂ := fun z =>
        ((1 / 2 : ℂ) * (𝒪           (s / 2) - (𝒢        Real.pi : ℂ))) * (z - s) +
          (1 / (4 * s)) * (z - s) ^ 2
      set J_int : ℂ := ((1 / 𝒥         (Real.pi * τ) : ℝ) : ℂ) *
        ∫ u in (-R - δ_n)..(R - δ_n),
          (gammaFactor (s_n + I * (u : ℂ)) / (gammaFactor s * 𝒞           (E_lin (s_n + I * (u : ℂ))))) *
            𝒞           (-A_param t s * (u : ℂ) ^ 2)
      have htri_dn : ‖d_n n‖ ≤ ‖d_n n - f_tn t n s * (𝒞           w_n * J_int - 1)‖ +
          ‖f_tn t n s‖ * ‖𝒞           w_n * J_int - 1‖ := by
        have h1 := norm_add_le (d_n n - f_tn t n s * (𝒞           w_n * J_int - 1))
          (f_tn t n s * (𝒞           w_n * J_int - 1))
        rw [sub_add_cancel, norm_mul] at h1
        exact h1
      exact htri_dn.trans (add_le_add hcont_n hmed_prod)
    -- Sum `hterm_med` over `n ∈ Finset.Ico M₁ M₂`!
    have hcard_Ico : ((𝓓          M₁ M₂).card : ℝ) ≤ (M₂ : ℝ) := by
      have : (𝓓          M₁ M₂).card ≤ M₂ := by
        rw [Nat.card_Ico]; exact Nat.sub_le M₂ M₁
      exact_mod_cast this
    have hsum_p2_med : ∑ n ∈ 𝓓          M₁ M₂, (1 / ((n : ℝ) + 1) ^ 2) ≤ S_p2 := by
      have h1 : ∑ n ∈ 𝓓          M₁ M₂, (1 / ((n : ℝ) + 1) ^ 2) ≤
          ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ 2) :=
        hp2.sum_le_tsum (𝓓          M₁ M₂) fun _ _ => by positivity
      dsimp [S_p2]; linarith only [h1]
    calc ‖∑ n ∈ 𝓓          M₁ M₂, d_n n‖
        ≤ ∑ n ∈ 𝓓          M₁ M₂, ‖d_n n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ 𝓓          M₁ M₂,
            (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y) +
              C_med * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) * (1 / ((n : ℝ) + 1) ^ 2)) :=
          𝔎                 hterm_med
      _ = ((𝓓          M₁ M₂).card : ℝ) *
              (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y)) +
            C_med * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) *
              (∑ n ∈ 𝓓          M₁ M₂, (1 / ((n : ℝ) + 1) ^ 2)) := by
          rw [𝔡                     , 𝔲               , nsmul_eq_mul, ← 𝔴             ]
      _ ≤ (M₂ : ℝ) * (𝒜        (-y ^ (4 / 3 : ℝ) / (6 * τ)) / 𝒜        (-4 * y)) +
            C_med * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) * S_p2 := by
          gcongr
      _ ≤ 𝒜        (-y) + C_med * S_p2 * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) := by
          have : C_med * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) * S_p2 =
              C_med * S_p2 * 𝒜        (-y ^ (2 / 3 : ℝ) / (16 * τ)) := by ring
          rw [this]; exact add_le_add hcont_sum_small le_rfl
      _ < ε / 6 + ε / 6 := add_lt_add (lt_of_lt_of_le hexp_y_ε (min_le_left _ _)) hmed_ε
      _ = ε / 3 := by ring
  -- Bound `3`: Large `n` (`n = k + M₂`, so `τ * L > y^(3/5)`) via `norm_dn_large_le`!
  have hpiece3 : ‖∑' k : ℕ, d_n (k + M₂)‖ < ε / 3 := by
    have hterm_large : ∀ k : ℕ,
        ‖d_n (k + M₂)‖ ≤ C_large * 𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) := by
      intro k
      have hτL_large : (s.im) ^ (3 / 5 : ℝ) < (-t) * 𝒢        (((k + M₂ : ℕ) : ℝ) + 1) := by
        rw [hs_im]
        have hlt_fl : 𝒜        (y ^ (3 / 5 : ℝ) / τ) < (M₂ : ℝ) + 1 := 𝓡                    _
        have hn1_ge : (M₂ : ℝ) + 1 ≤ ((k + M₂ : ℕ) : ℝ) + 1 := by
          exact_mod_cast 𝔰                    (𝔸               M₂ k) 1
        have hlog_lt : y ^ (3 / 5 : ℝ) / τ < 𝒢        (((k + M₂ : ℕ) : ℝ) + 1) := by
          rw [← 𝓢            (y ^ (3 / 5 : ℝ) / τ)]
          exact 𝔶               (𝒦            _) (lt_of_lt_of_le hlt_fl hn1_ge)
        exact ((div_lt_iff₀ hτ).mp hlog_lt).trans_eq (mul_comm _ _)
      have hlg := norm_dn_large_le ht hX hx (hs_im ▸ hy_τX) (hs_im ▸ hy35_big)
        (hs_im ▸ hy15_big) (hs_im ▸ hgt_ge) (Nat.le_add_right k M₂) hτL_large
      simpa only [hs_im, d_n, w, C_large, τ] using hlg
    have hnorm_sum_k : Summable (fun k : ℕ => ‖d_n (k + M₂)‖) :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) hterm_large (hp2.mul_left _)
    calc ‖∑' k : ℕ, d_n (k + M₂)‖
        ≤ ∑' k : ℕ, ‖d_n (k + M₂)‖ := norm_tsum_le_tsum_norm hnorm_sum_k
      _ ≤ ∑' k : ℕ, C_large * 𝒜        (-y) * (1 / ((k : ℝ) + 1) ^ 2) :=
          hnorm_sum_k.tsum_mono (hp2.mul_left _) hterm_large
      _ = C_large * 𝒜        (-y) * ∑' k : ℕ, (1 / ((k : ℝ) + 1) ^ 2) := tsum_mul_left
      _ ≤ C_large * 𝒜        (-y) * S_p2 :=
          mul_le_mul_of_nonneg_left (by dsimp [S_p2]; linarith only) (by positivity)
      _ = (C_large * S_p2) * 𝒜        (-y) := by ring
      _ < (C_large * S_p2) * (ε / (3 * C_large * S_p2)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hexp_y_ε (min_le_right _ _)) (by positivity)
      _ = ε / 3 := by field_simp
  -- Combine `hpiece1`, `hpiece2`, `hpiece3`!
  calc ‖(∑ n ∈ 𝓆            M₁, d_n n + ∑ n ∈ 𝓓          M₁ M₂, d_n n) + ∑' k : ℕ, d_n (k + M₂)‖
      ≤ (‖∑ n ∈ 𝓆            M₁, d_n n‖ + ‖∑ n ∈ 𝓓          M₁ M₂, d_n n‖) +
          ‖∑' k : ℕ, d_n (k + M₂)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add hpiece1 hpiece2) hpiece3
    _ = ε := by ring

/-! ## Section 4: Existence of a Zero of `F_t` (Dobner Lemma 4 via Borel–Carathéodory) -/

/-- Behavior of `F_t t` at `0` (`(F_t t 0).re > 1`), on `{Re z ≥ 0}`, and along `x → +∞`. -/
lemma F_t_basic_properties {t : ℝ} (ht : t < 0) :
    1 < (F_t t 0).re ∧ F_t t 0 ≠ 0 ∧
      (∃ S₀ : ℝ, 0 < S₀ ∧ ∀ z : ℂ, 0 ≤ z.re → ‖F_t t z‖ ≤ S₀) ∧
      Tendsto (fun x : ℝ => ‖F_t t (x : ℂ)‖) atTop (𝓝 1) := by
  set g0 : ℕ → ℝ := fun n => 𝒜        ((t / 4) * (𝒢        ((n : ℝ) + 1)) ^ 2)
  have hg0 : Summable g0 := by
    have h1 := summable_exp_neg_mul_log_sq (by linarith : 0 < (-t) / 4) 0
    refine h1.congr fun n => ?_
    dsimp [g0]; congr 1; ring
  have hf0_re : ∀ n : ℕ, (f_tn t n 0).re = g0 n := by
    intro n
    have hf0 : f_tn t n 0 = ((g0 n : ℝ) : ℂ) := by
      unfold f_tn; dsimp [g0]
      rw [𝕗                 ]
      congr 1; push_cast; ring
    rw [hf0, 𝕕                ]
  have hF0_re : (F_t t 0).re = ∑' n : ℕ, g0 n := by
    unfold F_t
    rw [𝕓               (summable_f_tn ht 0)]
    exact tsum_congr hf0_re
  have hgt1 : 1 < (F_t t 0).re := by
    rw [hF0_re]
    have hle := hg0.sum_le_tsum ({0, 1} : Finset ℕ) (fun _ _ => (𝒦            _).le)
    rw [𝕴               zero_ne_one] at hle
    change g0 0 + g0 1 ≤ ∑' n : ℕ, g0 n at hle
    have hg00 : g0 0 = 1 := by simp [g0]
    have hg01 : 0 < g0 1 := 𝒦            _
    linarith only [hle, hg00, hg01]
  have hF0_ne : F_t t 0 ≠ 0 := by
    intro h0; rw [h0, zero_re] at hgt1; linarith only [hgt1]
  set S₀ : ℝ := ∑' n : ℕ, g0 n
  have hS0_pos : 0 < S₀ := by dsimp [S₀]; linarith only [hF0_re, hgt1]
  have hre_nonneg_bound : ∀ z : ℂ, 0 ≤ z.re → ‖F_t t z‖ ≤ S₀ := by
    intro z hz
    have hterm : ∀ n : ℕ, ‖f_tn t n z‖ ≤ g0 n := by
      intro n
      rw [norm_f_tn]; dsimp [g0]
      apply 𝒩.mpr              
      have hL0 : 0 ≤ 𝒢        ((n : ℝ) + 1) :=
        𝓐               (by linarith [𝒽               (α := ℝ) n])
      have hprod : 0 ≤ z.re * 𝒢        ((n : ℝ) + 1) := mul_nonneg hz hL0
      linarith only [hprod]
    have hns : Summable (fun n : ℕ => ‖f_tn t n z‖) :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) hterm hg0
    unfold F_t
    exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_mono hg0 hterm)
  -- Limit `‖F_t t (x : ℂ)‖ → 1` as `x → +∞`:
  have htend : Tendsto (fun x : ℝ => ‖F_t t (x : ℂ)‖) atTop (𝓝 1) := by
    suffices hsub : Tendsto (fun x : ℝ => F_t t (x : ℂ)) atTop (𝓝 (1 : ℂ)) by
      simpa using hsub.norm
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hg0_shift : Summable (fun k : ℕ => g0 (k + 1)) := (summable_nat_add_iff 1).mpr hg0
    set C₁ : ℝ := (∑' k : ℕ, g0 (k + 1)) + 1
    have hC1_pos : 0 < C₁ := by
      dsimp [C₁]
      have : 0 ≤ ∑' k : ℕ, g0 (k + 1) := tsum_nonneg fun _ => (𝒦            _).le
      linarith only [this]
    have hlog2 : 0 < 𝒢        2 := 𝓩            one_lt_two
    have hexp_tend : Tendsto (fun x : ℝ => 𝒜        (-(x * 𝒢        2)) * C₁) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x * 𝒢        2) atTop atTop :=
        tendsto_id.atTop_mul_const hlog2
      simpa using (𝓣.comp                                    h1).mul_const C₁
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hexp_tend.eventually (gt_mem_nhds hε)] with x hx0 hx_lt
    rw [dist_eq_norm]
    have hsplit : F_t t (x : ℂ) - 1 = ∑' k : ℕ, f_tn t (k + 1) (x : ℂ) := by
      unfold F_t
      rw [(summable_f_tn ht (x : ℂ)).tsum_eq_zero_add]
      have hf00 : f_tn t 0 (x : ℂ) = 1 := by unfold f_tn; simp
      rw [hf00, add_sub_cancel_left]
    rw [hsplit]
    have hterm_k : ∀ k : ℕ, ‖f_tn t (k + 1) (x : ℂ)‖ ≤
        𝒜        (-(x * 𝒢        2)) * g0 (k + 1) := by
      intro k
      rw [norm_f_tn, ofReal_re]; dsimp [g0]
      rw [← 𝒬           ]
      apply 𝒩.mpr              
      have hlog_ge : 𝒢        2 ≤ 𝒢        (((k + 1 : ℕ) : ℝ) + 1) :=
        𝓔               zero_lt_two (by push_cast; linarith [𝒽               (α := ℝ) k])
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hx0
      linarith only [hmul]
    have hns_k : Summable (fun k : ℕ => ‖f_tn t (k + 1) (x : ℂ)‖) :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) hterm_k (hg0_shift.mul_left _)
    calc ‖∑' k : ℕ, f_tn t (k + 1) (x : ℂ)‖
        ≤ ∑' k : ℕ, ‖f_tn t (k + 1) (x : ℂ)‖ := norm_tsum_le_tsum_norm hns_k
      _ ≤ ∑' k : ℕ, 𝒜        (-(x * 𝒢        2)) * g0 (k + 1) :=
          hns_k.tsum_mono (hg0_shift.mul_left _) hterm_k
      _ = 𝒜        (-(x * 𝒢        2)) * ∑' k : ℕ, g0 (k + 1) := tsum_mul_left
      _ ≤ 𝒜        (-(x * 𝒢        2)) * C₁ :=
          mul_le_mul_of_nonneg_left (by dsimp [C₁]; linarith only) (𝒦            _).le
      _ < ε := hx_lt
  exact ⟨hgt1, hF0_ne, ⟨S₀, hS0_pos, hre_nonneg_bound⟩, htend⟩

/-- An entire function `g : ℂ → ℂ` satisfying `(g z).re ≤ A₀ + B₀ * ‖z‖ ^ 2` is a polynomial
of degree at most `2` (via Borel–Carathéodory + Cauchy's derivative estimate + Taylor series). -/
lemma entire_quad_bound_is_deg_two {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A₀ B₀ : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    (hbound : ∀ z : ℂ, (g z).re ≤ A₀ + B₀ * ‖z‖ ^ 2) :
    ∃ b a : ℂ, ∀ z : ℂ, g z = g 0 + b * z + a * z ^ 2 := by
  set h : ℂ → ℂ := fun z => g z - g 0
  have hh : Differentiable ℂ h := hg.sub (differentiable_const _)
  have hh0 : h 0 = 0 := sub_self _
  set C₁ : ℝ := A₀ + ‖g 0‖ + 1
  have hC₁ : 0 < C₁ := by positivity
  -- 1. Borel–Carathéodory on `ball 0 (2 * R)` bounds `‖h z‖` on `sphere 0 R`:
  have hsphere_bound : ∀ {R : ℝ} (hR : 0 < R), ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖h z‖ ≤ 2 * C₁ + 8 * B₀ * R ^ 2 := by
    intro R hR z hz
    have hz_norm : ‖z‖ = R := by simpa using hz
    set M_R : ℝ := C₁ + 4 * B₀ * R ^ 2
    have hMR_pos : 0 < M_R := by dsimp [M_R]; positivity
    have hmaps : Set.MapsTo h (Metric.ball (0 : ℂ) (2 * R)) {w : ℂ | w.re ≤ M_R} := by
      intro w hw
      have hw_lt : ‖w‖ < 2 * R := by simpa using hw
      have hw_sq : ‖w‖ ^ 2 ≤ 4 * R ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg w) hw_lt.le 2
        linarith only [this]
      have hgw := hbound w
      have hg0_le : -(g 0).re ≤ ‖g 0‖ :=
        (neg_le_abs (g 0).re).trans (𝒹                      (g 0))
      change (g w - g 0).re ≤ C₁ + 4 * B₀ * R ^ 2
      rw [sub_re]
      have hB_mul : B₀ * ‖w‖ ^ 2 ≤ 4 * B₀ * R ^ 2 := by
        have := mul_le_mul_of_nonneg_left hw_sq hB₀.le
        linarith only [this]
      dsimp [C₁]; linarith only [hgw, hg0_le, hB_mul]
    have hz_in : z ∈ Metric.ball (0 : ℂ) (2 * R) := by
      rw [Metric.mem_ball, dist_zero_right, hz_norm]; linarith only [hR]
    have hbc := 𝕬                              hMR_pos hh.differentiableOn hmaps
      (by positivity : 0 < 2 * R) hz_in hh0
    rw [hz_norm, show 2 * R - R = R by ring, mul_div_cancel_right₀ _ hR.ne'] at hbc
    dsimp [M_R] at hbc
    linarith only [hbc]
  -- 2. Cauchy's estimate forces `iteratedDeriv n h 0 = 0` for all `n ≥ 3`:
  have hderiv_zero : ∀ n : ℕ, 3 ≤ n → iteratedDeriv n h 0 = 0 := by
    intro n hn3
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set K_n : ℝ := (n.factorial : ℝ) * (2 * C₁ + 8 * B₀)
    have hKn_pos : 0 < K_n := by dsimp [K_n]; positivity
    set R : ℝ := max 1 (K_n / ε)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hcauchy := 𝕝                                                          n hR_pos
      hh.diffContOnCl (hsphere_bound hR_pos)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hn3).symm⟩
    have hR2_le : R ^ 2 ≤ R ^ (m + 2) :=
      pow_le_pow_right₀ hR1 (𝔸               2 m)
    have h1_le_R2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    have hnum_le : ((m + 3).factorial : ℝ) * (2 * C₁ + 8 * B₀ * R ^ 2) ≤ K_n * R ^ (m + 2) := by
      have hmid : 2 * C₁ + 8 * B₀ * R ^ 2 ≤ (2 * C₁ + 8 * B₀) * R ^ (m + 2) := by
        calc 2 * C₁ + 8 * B₀ * R ^ 2
            ≤ 2 * C₁ * R ^ 2 + 8 * B₀ * R ^ 2 :=
              add_le_add (by nlinarith only [hC₁, h1_le_R2]) le_rfl
          _ = (2 * C₁ + 8 * B₀) * R ^ 2 := by ring
          _ ≤ (2 * C₁ + 8 * B₀) * R ^ (m + 2) :=
              mul_le_mul_of_nonneg_left hR2_le (by positivity)
      calc ((m + 3).factorial : ℝ) * (2 * C₁ + 8 * B₀ * R ^ 2)
          ≤ ((m + 3).factorial : ℝ) * ((2 * C₁ + 8 * B₀) * R ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left hmid (𝒽               _)
        _ = K_n * R ^ (m + 2) := by dsimp [K_n]; ring
    calc ‖iteratedDeriv (m + 3) h 0‖
        ≤ ((m + 3).factorial : ℝ) * (2 * C₁ + 8 * B₀ * R ^ 2) / R ^ (m + 3) := hcauchy
      _ ≤ (K_n * R ^ (m + 2)) / (R ^ (m + 2) * R) := by
          rw [pow_succ]
          exact div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = K_n / R := by
          have hpow_ne : R ^ (m + 2) ≠ 0 := pow_ne_zero _ hR_pos.ne'
          field_simp
      _ ≤ K_n / (K_n / ε) :=
          div_le_div_of_nonneg_left hKn_pos.le (by positivity) (le_max_right _ _)
      _ = ε := div_div_cancel₀ hKn_pos.ne'
  -- 3. Taylor series of `h` at `0` collapses to `Finset.range 3`:
  refine ⟨iteratedDeriv 1 h 0, (2 : ℂ)⁻¹ * iteratedDeriv 2 h 0, fun z => ?_⟩
  have htay := (𝕏                                  (0 : ℂ) z hh).symm
  have hfin : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 * (z - 0) ^ n)) =
      ∑ n ∈ 𝓆            3, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 * (z - 0) ^ n) := by
    refine tsum_eq_sum fun n hn => ?_
    have hn3 : 3 ≤ n := not_lt.mp (mt 𝔑.mpr                hn)
    rw [hderiv_zero n hn3, mul_zero, zero_mul]
  rw [hfin] at htay
  simp only [𝕰                    , 𝕷                , 𝕶               , zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, 𝓱           , Nat.cast_ofNat,
    inv_one, one_mul, pow_zero, pow_one, mul_one, sub_zero, iteratedDeriv_zero, hh0, mul_zero]
    at htay
  dsimp [h] at htay
  linear_combination htay

/-- **Dobner's Lemma 4 (Specialized to `F_t`, without Hadamard Factorization)**:
For every `t < 0`, the entire function `F_t t` has at least one zero in `ℂ`. -/
theorem exists_zero_F_t {t : ℝ} (ht : t < 0) : ∃ s₀ : ℂ, F_t t s₀ = 0 := by
  by_contra hno
  have hne : ∀ z : ℂ, F_t t z ≠ 0 := fun z hz => hno ⟨z, hz⟩
  have hFt_diff : Differentiable ℂ (F_t t) := differentiable_F_t ht
  obtain ⟨hF0_gt1, hF0_ne, ⟨S₀, hS0_pos, hre_bound⟩, htend_x⟩ := F_t_basic_properties ht
  obtain ⟨C_F, hCF_pos, hglob_bound⟩ := exists_norm_F_t_le ht
  -- 1. Construct entire logarithm `g` with `F_t t z = Complex.exp (g z)` via `isExactOn_univ`:
  set L_fn : ℂ → ℂ := fun z => deriv (F_t t) z / F_t t z
  have hL_diff : Differentiable ℂ L_fn := hFt_diff.deriv.div hFt_diff hne
  obtain ⟨g, hg0, hg_hasDeriv⟩ :=
    hL_diff.isExactOn_univ.with_val_at (0 : ℂ) (𝒪           (F_t t 0))
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (L_fn z) z := fun z => hg_hasDeriv z (mem_univ z)
  have hg_diff : Differentiable ℂ g := fun z => (hg_deriv z).differentiableAt
  set q_fn : ℂ → ℂ := fun z => F_t t z * 𝒞           (-g z)
  have hq_deriv : ∀ z : ℂ, HasDerivAt q_fn 0 z := by
    intro z
    have h1 := (hFt_diff z).hasDerivAt.mul ((hg_deriv z).neg.cexp)
    refine h1.congr_deriv ?_
    dsimp [L_fn]
    have hFz := hne z
    field_simp
    ring
  have hq_diff : Differentiable ℂ q_fn := fun z => (hq_deriv z).differentiableAt
  have hq_const : ∀ z : ℂ, q_fn z = 1 := by
    intro z
    have h1 : q_fn z = q_fn 0 :=
      is_const_of_deriv_eq_zero hq_diff (fun w => (hq_deriv w).deriv) z 0
    rw [h1]
    dsimp [q_fn]
    rw [hg0, 𝕦              , 𝓶               hF0_ne, mul_inv_cancel₀ hF0_ne]
  have hF_eq_exp : ∀ z : ℂ, F_t t z = 𝒞           (g z) := by
    intro z
    have h1 := congr_arg (· * 𝒞           (g z)) (hq_const z)
    dsimp [q_fn] at h1
    rw [mul_assoc, ← 𝒶              , neg_add_cancel, 𝕤               , mul_one, one_mul] at h1
    exact h1
  have hexp_re : ∀ z : ℂ, 𝒜        (g z).re = ‖F_t t z‖ := by
    intro z; rw [hF_eq_exp z, 𝒵               ]
  -- 2. Quadratic upper bound on `(g z).re` -> `g` is a polynomial of degree ≤ 2:
  set A₀ : ℝ := |𝒢        C_F| + 1
  set B₀ : ℝ := 2 / (-t)
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
  have hB₀_pos : 0 < B₀ := div_pos two_pos (neg_pos.mpr ht)
  have hg_re_quad : ∀ z : ℂ, (g z).re ≤ A₀ + B₀ * ‖z‖ ^ 2 := by
    intro z
    apply 𝒩.mp              
    rw [hexp_re z]
    refine (hglob_bound z).trans ?_
    have hCF_exp : C_F = 𝒜        (𝒢        C_F) := (𝓊            hCF_pos).symm
    rw [hCF_exp, ← 𝒬           ]
    apply 𝒩.mpr              
    have hlog_le : 𝒢        C_F ≤ A₀ := by
      dsimp [A₀]; linarith [le_abs_self (𝒢        C_F)]
    have hz_sq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg z.re) (𝒹                      z) 2
      rwa [sq_abs] at this
    have hB_le : 2 * z.re ^ 2 / (-t) ≤ B₀ * ‖z‖ ^ 2 := by
      dsimp [B₀]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
      exact mul_le_mul_of_nonneg_left hz_sq
        (mul_nonneg zero_le_two (inv_nonneg.mpr (neg_pos.mpr ht).le))
    linarith only [hlog_le, hB_le]
  obtain ⟨b, a, hg_poly⟩ := entire_quad_bound_is_deg_two hg_diff hA₀_pos hB₀_pos hg_re_quad
  -- 3. Uniform upper bound `(g z).re ≤ M₀` on `{z : ℂ | 0 ≤ z.re}` kills `a` and `b.im`:
  set M₀ : ℝ := 𝒢        S₀
  have hg_re_half : ∀ z : ℂ, 0 ≤ z.re → (g z).re ≤ M₀ := by
    intro z hz
    apply 𝒩.mp              
    rw [hexp_re z, 𝓊            hS0_pos]
    exact hre_bound z hz
  -- Rule out `a.re > 0` via `z = R` (`R ≥ 0`) and `a.re < 0` via `z = I * R` (`R ≥ 0`):
  have hare_le0 : a.re ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    set R : ℝ := (|b.re| + |M₀ - (g 0).re| + 2) / a.re + 1
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (by positivity : 0 ≤ |b.re| + |M₀ - (g 0).re| + 2) hpos.le]
    have hle := hg_re_half (R : ℂ) (by simp; linarith only [hR1])
    have hre_R : (g (R : ℂ)).re = (g 0).re + b.re * R + a.re * R ^ 2 := by
      rw [hg_poly (R : ℂ)]; simp [sq]
    rw [hre_R] at hle
    have haR : |b.re| + |M₀ - (g 0).re| + 2 ≤ a.re * R := by
      have h1 : (|b.re| + |M₀ - (g 0).re| + 2) / a.re ≤ R := by dsimp [R]; linarith only
      have h2 := (div_le_iff₀ hpos).mp h1
      linarith only [h2]
    have haR2 : (|b.re| + |M₀ - (g 0).re| + 2) * R ≤ a.re * R ^ 2 := by
      have := mul_le_mul_of_nonneg_right haR (by linarith only [hR1] : 0 ≤ R)
      calc (|b.re| + |M₀ - (g 0).re| + 2) * R ≤ (a.re * R) * R := this
        _ = a.re * R ^ 2 := by ring
    have hbR : -(|b.re| * R) ≤ b.re * R := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le b.re) (by linarith only [hR1] : 0 ≤ R)
      linarith only [this]
    have hM_le : M₀ - (g 0).re ≤ |M₀ - (g 0).re| * R := by
      calc M₀ - (g 0).re ≤ |M₀ - (g 0).re| * 1 := by rw [mul_one]; exact le_abs_self _
        _ ≤ |M₀ - (g 0).re| * R := mul_le_mul_of_nonneg_left hR1 (abs_nonneg _)
    linarith [haR2, hbR, hM_le, hle, hR1]
  have hare_ge0 : 0 ≤ a.re := by
    by_contra hneg
    rw [not_le] at hneg
    have hpos : 0 < -a.re := neg_pos.mpr hneg
    set R : ℝ := (|b.im| + |M₀ - (g 0).re| + 2) / (-a.re) + 1
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (by positivity : 0 ≤ |b.im| + |M₀ - (g 0).re| + 2) hpos.le]
    have hle := hg_re_half (I * (R : ℂ)) (by simp)
    have hre_IR : (g (I * (R : ℂ))).re = (g 0).re - b.im * R + (-a.re) * R ^ 2 := by
      rw [hg_poly (I * (R : ℂ))]; simp [sq]; ring
    rw [hre_IR] at hle
    have haR : |b.im| + |M₀ - (g 0).re| + 2 ≤ (-a.re) * R := by
      have h1 : (|b.im| + |M₀ - (g 0).re| + 2) / (-a.re) ≤ R := by dsimp [R]; linarith only
      have h2 := (div_le_iff₀ hpos).mp h1
      linarith only [h2]
    have haR2 : (|b.im| + |M₀ - (g 0).re| + 2) * R ≤ (-a.re) * R ^ 2 := by
      have := mul_le_mul_of_nonneg_right haR (by linarith only [hR1] : 0 ≤ R)
      calc (|b.im| + |M₀ - (g 0).re| + 2) * R ≤ ((-a.re) * R) * R := this
        _ = (-a.re) * R ^ 2 := by ring
    have hbR : -(b.im * R) ≥ -(|b.im| * R) := by
      have := mul_le_mul_of_nonneg_right (le_abs_self b.im) (by linarith only [hR1] : 0 ≤ R)
      linarith only [this]
    have hM_le : M₀ - (g 0).re ≤ |M₀ - (g 0).re| * R := by
      calc M₀ - (g 0).re ≤ |M₀ - (g 0).re| * 1 := by rw [mul_one]; exact le_abs_self _
        _ ≤ |M₀ - (g 0).re| * R := mul_le_mul_of_nonneg_left hR1 (abs_nonneg _)
    linarith [haR2, hbR, hM_le, hle, hR1]
  have hare_eq0 : a.re = 0 := le_antisymm hare_le0 hare_ge0
  -- Helper: if `∀ R : ℝ, c₀ + m * R ≤ M₀`, then `m = 0`!
  have hlin_zero : ∀ {c₀ m : ℝ}, (∀ R : ℝ, c₀ + m * R ≤ M₀) → m = 0 := by
    intro c₀ m hall
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · set R : ℝ := (M₀ - c₀ + 1) / m
      have h1 := hall R
      have hmR : m * R = M₀ - c₀ + 1 := mul_div_cancel₀ _ hlt.ne
      linarith only [h1, hmR]
    · set R : ℝ := (M₀ - c₀ + 1) / m
      have h1 := hall R
      have hmR : m * R = M₀ - c₀ + 1 := mul_div_cancel₀ _ hgt.ne'
      linarith only [h1, hmR]
  have hbim_eq0 : b.im = 0 := by
    refine neg_eq_zero.mp (hlin_zero (c₀ := (g 0).re) fun R => ?_)
    have hle := hg_re_half (I * (R : ℂ)) (by simp)
    have hre_IR : (g (I * (R : ℂ))).re = (g 0).re + (-b.im) * R := by
      rw [hg_poly (I * (R : ℂ))]; simp [sq, hare_eq0]
    rwa [hre_IR] at hle
  have haim_eq0 : a.im = 0 := by
    have h2a : -2 * a.im = 0 := by
      refine hlin_zero (c₀ := (g 0).re + b.re) fun R => ?_
      have hle := hg_re_half (1 + I * (R : ℂ)) (by simp)
      have hre_1IR : (g (1 + I * (R : ℂ))).re = ((g 0).re + b.re) + (-2 * a.im) * R := by
        rw [hg_poly (1 + I * (R : ℂ))]; simp [sq, hare_eq0, hbim_eq0]; ring
      rwa [hre_1IR] at hle
    linarith only [h2a]
  have ha_eq0 : a = 0 := 𝔹           hare_eq0 haim_eq0
  -- 4. Along `x → +∞`, `Real.exp ((g 0).re + b.re * x) = ‖F_t t (x : ℂ)‖ → 1`, forcing `(g 0).re = 0`:
  have hg_real : ∀ x : ℝ, (g 0).re + b.re * x = 𝒢        ‖F_t t (x : ℂ)‖ := by
    intro x
    have hre_x : (g (x : ℂ)).re = (g 0).re + b.re * x := by
      rw [hg_poly (x : ℂ), ha_eq0]; simp
    rw [← hre_x, ← hexp_re (x : ℂ), 𝓢           ]
  have htend_lin : Tendsto (fun x : ℝ => (g 0).re + b.re * x) atTop (𝓝 0) := by
    have hlog_tend : Tendsto (fun x : ℝ => 𝒢        ‖F_t t (x : ℂ)‖) atTop (𝓝 (𝒢        1)) :=
      (𝖍                     one_ne_zero).tendsto.comp htend_x
    rw [𝖄           ] at hlog_tend
    exact hlog_tend.congr fun x => (hg_real x).symm
  have hbre_eq0 : b.re = 0 := by
    have hshift : Tendsto (fun x : ℝ => (g 0).re + b.re * (x + 1)) atTop (𝓝 0) :=
      htend_lin.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    have hdiff : Tendsto (fun x : ℝ => ((g 0).re + b.re * (x + 1)) - ((g 0).re + b.re * x))
        atTop (𝓝 (0 - 0)) := hshift.sub htend_lin
    have hconst : (fun x : ℝ => ((g 0).re + b.re * (x + 1)) - ((g 0).re + b.re * x)) =
        fun _ => b.re := by ext x; ring
    rw [hconst, sub_self] at hdiff
    exact tendsto_nhds_unique tendsto_const_nhds hdiff
  have hg0_re_eq0 : (g 0).re = 0 := by
    have hconst : (fun x : ℝ => (g 0).re + b.re * x) = fun _ => (g 0).re := by
      ext x; rw [hbre_eq0]; ring
    rw [hconst] at htend_lin
    exact tendsto_nhds_unique tendsto_const_nhds htend_lin
  -- Contradiction: `‖F_t t 0‖ = Real.exp (g 0).re = 1`, yet `(F_t t 0).re > 1`!
  have hnorm0 : ‖F_t t 0‖ = 1 := by rw [← hexp_re 0, hg0_re_eq0, 𝔇            ]
  have hre_le_norm : (F_t t 0).re ≤ ‖F_t t 0‖ := 𝕔                  _
  linarith only [hF0_gt1, hnorm0, hre_le_norm]

/-! ## Section 5: Dirichlet/Bohr Shifts, Zero Transfer, and Proof of `OMA.solution` -/

/-- **Dobner's Theorem 4 (Bohr/Dirichlet Vertical Almost-Periodicity of `F_t`)**:
For any `t < 0`, `X > 0`, `ε > 0`, and `Y : ℝ`, there exists `T ≥ Y` such that
`‖F_t t (s + I * T) - F_t t s‖ < ε` uniformly for all `s` with `|s.re| ≤ X`. -/
lemma exists_bohr_shift_F_t {t : ℝ} (ht : t < 0) {X : ℝ} (_hX : 0 < X)
    {ε : ℝ} (hε : 0 < ε) (Y : ℝ) :
    ∃ T : ℝ, Y ≤ T ∧ ∀ s : ℂ, |s.re| ≤ X →
      ‖F_t t (s + I * (T : ℂ)) - F_t t s‖ < ε := by
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  set g_strip : ℕ → ℝ := fun n =>
    𝒜        (-(τ / 4) * (𝒢        ((n : ℝ) + 1)) ^ 2 + X * 𝒢        ((n : ℝ) + 1))
  have hsum_strip : Summable g_strip := summable_exp_neg_mul_log_sq (by positivity) X
  -- 1. Choose tail cutoff `M : ℕ` so `∑' k, g_strip (k + M) < ε / 4`:
  have htail_ev : ∀ᶠ M : ℕ in atTop, ∑' k : ℕ, g_strip (k + M) < ε / 4 :=
    (tendsto_sum_nat_add g_strip).eventually (gt_mem_nhds (by positivity))
  obtain ⟨M, hM_tail⟩ := 𝓴.mp                       htail_ev
  specialize hM_tail M le_rfl
  -- 2. Choose grid fineness `q ≥ 1` so `(2 * π / q) * S_M < ε / 2`:
  set S_M : ℝ := (∑ n ∈ 𝓆            M, g_strip n) + 1
  have hSM_pos : 0 < S_M := by
    dsimp [S_M]
    have : 0 ≤ ∑ n ∈ 𝓆            M, g_strip n :=
      𝕵                 fun _ _ => (𝒦            _).le
    linarith only [this]
  set q : ℕ := 𝓪         (4 * Real.pi * S_M / ε) + 1
  have hq_pos_nat : 0 < q := Nat.succ_pos _
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hq_small : (2 * Real.pi / (q : ℝ)) * S_M < ε / 2 := by
    have hgt : 4 * Real.pi * S_M / ε < (q : ℝ) := by
      dsimp [q]; exact_mod_cast 𝓡                    (4 * Real.pi * S_M / ε)
    have hmul := (div_lt_iff₀ hε).mp hgt
    rw [div_mul_eq_mul_div, div_lt_iff₀ hq_pos]
    linarith only [hmul]
  -- 3. Pigeonhole over `q ^ M + 1` multiples of `Δ := max Y 1`:
  set Δ : ℝ := max Y 1
  have hΔ_ge_Y : Y ≤ Δ := le_max_left _ _
  have hΔ_ge1 : 1 ≤ Δ := le_max_right _ _
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ_ge1
  let binOf (j : Fin (q ^ M + 1)) (m : Fin M) : Fin q :=
    ⟨𝓪         ((q : ℝ) * 𝓍         (((j : ℕ) : ℝ) * Δ *
        𝒢        (((m : ℕ) : ℝ) + 1) / (2 * Real.pi))), by
      set α := ((j : ℕ) : ℝ) * Δ * 𝒢        (((m : ℕ) : ℝ) + 1) / (2 * Real.pi)
      have h0 : 0 ≤ (q : ℝ) * 𝓍         α := mul_nonneg hq_pos.le (𝔚                α)
      have h1 : (q : ℝ) * 𝓍         α < (q : ℝ) := by
        have := mul_lt_mul_of_pos_left (Int.fract_lt_one α) hq_pos
        simpa using this
      by_contra hge
      have hle_q : (q : ℝ) ≤ (𝓪         ((q : ℝ) * 𝓍         α) : ℝ) :=
        𝔀.mpr           (not_lt.mp hge)
      have hfl_le : (𝓪         ((q : ℝ) * 𝓍         α) : ℝ) ≤ (q : ℝ) * 𝓍         α :=
        𝓸            h0
      linarith only [h1, hle_q, hfl_le]⟩
  have hcard : Fintype.card (Fin M → Fin q) < Fintype.card (Fin (q ^ M + 1)) := by
    simp
  obtain ⟨i₁, i₂, hne_i, hmap_i⟩ := Fintype.exists_ne_map_eq_of_card_lt binOf hcard
  obtain ⟨j₁, j₂, hj_lt, hbin⟩ :
      ∃ j₁ j₂ : Fin (q ^ M + 1), (j₁ : ℕ) < (j₂ : ℕ) ∧ binOf j₁ = binOf j₂ := by
    rcases lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hlt | heq | hgt
    · exact ⟨i₁, i₂, hlt, hmap_i⟩
    · exact absurd (Fin.ext heq) hne_i
    · exact ⟨i₂, i₁, hgt, hmap_i.symm⟩
  set T : ℝ := (((j₂ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ)) * Δ
  have hT_ge_Y : Y ≤ T := by
    have hj1 : ((j₁ : ℕ) : ℝ) + 1 ≤ ((j₂ : ℕ) : ℝ) := by
      exact_mod_cast 𝔓                 hj_lt
    have hdiff1 : 1 ≤ ((j₂ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ) := by linarith only [hj1]
    calc Y ≤ 1 * Δ := by rw [one_mul]; exact hΔ_ge_Y
      _ ≤ (((j₂ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ)) * Δ := mul_le_mul_of_nonneg_right hdiff1 hΔ_pos.le
  refine ⟨T, hT_ge_Y, fun s hx => ?_⟩
  -- 4. Phase alignment for each `n ∈ Finset.range M`:
  have hphase_small : ∀ n ∈ 𝓆            M,
      ‖𝒞           (-I * ((T * 𝒢        ((n : ℝ) + 1) : ℝ) : ℂ)) - 1‖ ≤
        2 * Real.pi / (q : ℝ) := by
    intro n hn_mem
    have hn : n < M := 𝔑.mp                hn_mem
    let m : Fin M := ⟨n, hn⟩
    have hbm : (binOf j₁ m).val = (binOf j₂ m).val := congr_arg (fun f => (f m).val) hbin
    set L : ℝ := 𝒢        ((n : ℝ) + 1)
    set x₁ : ℝ := ((j₁ : ℕ) : ℝ) * Δ * L / (2 * Real.pi)
    set x₂ : ℝ := ((j₂ : ℕ) : ℝ) * Δ * L / (2 * Real.pi)
    change 𝓪         ((q : ℝ) * 𝓍         x₁) = 𝓪         ((q : ℝ) * 𝓍         x₂) at hbm
    set b : ℕ := 𝓪         ((q : ℝ) * 𝓍         x₁)
    have hb1_lo : (b : ℝ) ≤ (q : ℝ) * 𝓍         x₁ :=
      𝓸            (mul_nonneg hq_pos.le (𝔚                x₁))
    have hb1_hi : (q : ℝ) * 𝓍         x₁ < (b : ℝ) + 1 := 𝓡                    _
    have hb2_lo : (b : ℝ) ≤ (q : ℝ) * 𝓍         x₂ := by
      rw [hbm]; exact 𝓸            (mul_nonneg hq_pos.le (𝔚                x₂))
    have hb2_hi : (q : ℝ) * 𝓍         x₂ < (b : ℝ) + 1 := by
      rw [hbm]; exact 𝓡                    _
    have hfr_abs : |𝓍         x₂ - 𝓍         x₁| ≤ 1 / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos, ← abs_of_pos hq_pos, ← abs_mul]
      have hmul_eq : (𝓍         x₂ - 𝓍         x₁) * (q : ℝ) =
          (q : ℝ) * 𝓍         x₂ - (q : ℝ) * 𝓍         x₁ := by ring
      rw [hmul_eq]
      exact abs_le.mpr ⟨by linarith only [hb1_hi, hb2_lo], by linarith only [hb2_hi, hb1_lo]⟩
    set k : ℤ := ⌊x₂⌋ - ⌊x₁⌋
    set θ : ℝ := 2 * Real.pi * (𝓍         x₂ - 𝓍         x₁)
    have hθ_abs : |θ| ≤ 2 * Real.pi / (q : ℝ) := by
      dsimp [θ]
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 2 * Real.pi * |𝓍         x₂ - 𝓍         x₁|
          ≤ 2 * Real.pi * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left hfr_abs (by positivity)
        _ = 2 * Real.pi / (q : ℝ) := by ring
    have hTL_eq : T * L = (k : ℝ) * (2 * Real.pi) + θ := by
      have hx1 := 𝔱                   x₁
      have hx2 := 𝔱                   x₂
      have hsub_x : x₂ - x₁ = (k : ℝ) + (𝓍         x₂ - 𝓍         x₁) := by
        dsimp [k]; push_cast; linarith only [hx1, hx2]
      have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
      have hTL_x : T * L = 2 * Real.pi * (x₂ - x₁) := by
        dsimp [T, x₁, x₂]; field_simp
      rw [hTL_x, hsub_x]; dsimp [θ]; ring
    have hexp_eq : 𝒞           (-I * ((T * L : ℝ) : ℂ)) = 𝒞           (I * ((-θ : ℝ) : ℂ)) := by
      have harg : -I * ((T * L : ℝ) : ℂ) =
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) + I * ((-θ : ℝ) : ℂ) := by
        rw [hTL_eq]; push_cast; ring
      rw [harg, 𝒶              , 𝔞.mpr                      ⟨-k, rfl⟩, one_mul]
    rw [hexp_eq]
    refine (𝖂                                     (x := -θ)).trans ?_
    rw [𝒻               , abs_neg]
    exact hθ_abs
  -- 5. Combine prefix `Finset.range M` and tail `k + M`:
  have hf_strip : ∀ w : ℂ, |w.re| ≤ X → ∀ n : ℕ, ‖f_tn t n w‖ ≤ g_strip n := by
    intro w hw n
    set L := 𝒢        ((n : ℝ) + 1)
    have hL0 : 0 ≤ L := 𝓐               (by linarith [𝒽               (α := ℝ) n])
    rw [norm_f_tn]; dsimp [g_strip]
    apply 𝒩.mpr              
    have hXL : -w.re * L ≤ X * L :=
      (mul_le_mul_of_nonneg_right (neg_le_abs w.re) hL0).trans
        (mul_le_mul_of_nonneg_right hw hL0)
    dsimp [τ]; linarith only [hXL]
  have hsT_re : |(s + I * (T : ℂ)).re| ≤ X := by simpa using hx
  set b_n : ℕ → ℂ := fun n => f_tn t n (s + I * (T : ℂ)) - f_tn t n s
  have hsum_b : Summable b_n :=
    (summable_f_tn ht (s + I * (T : ℂ))).sub (summable_f_tn ht s)
  have hF_diff : F_t t (s + I * (T : ℂ)) - F_t t s = ∑' n : ℕ, b_n n := by
    unfold F_t
    exact ((summable_f_tn ht (s + I * (T : ℂ))).tsum_sub (summable_f_tn ht s)).symm
  rw [hF_diff, ← hsum_b.sum_add_tsum_nat_add M]
  have hpref_lt : ‖∑ n ∈ 𝓆            M, b_n n‖ < ε / 2 := by
    have hterm_pref : ∀ n ∈ 𝓆            M,
        ‖b_n n‖ ≤ g_strip n * (2 * Real.pi / (q : ℝ)) := by
      intro n hn_mem
      have hfac : b_n n = f_tn t n s *
          (𝒞           (-I * ((T * 𝒢        ((n : ℝ) + 1) : ℝ) : ℂ)) - 1) := by
        dsimp [b_n]
        rw [mul_sub, mul_one]
        congr 1
        unfold f_tn
        rw [← 𝒶              ]
        congr 1; push_cast; ring
      rw [hfac, norm_mul]
      exact mul_le_mul (hf_strip s hx n) (hphase_small n hn_mem)
        (norm_nonneg _) (𝒦            _).le
    calc ‖∑ n ∈ 𝓆            M, b_n n‖
        ≤ ∑ n ∈ 𝓆            M, ‖b_n n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ 𝓆            M, g_strip n * (2 * Real.pi / (q : ℝ)) :=
          𝔎                 hterm_pref
      _ = (2 * Real.pi / (q : ℝ)) * ∑ n ∈ 𝓆            M, g_strip n := by
          rw [← 𝔳             , mul_comm]
      _ ≤ (2 * Real.pi / (q : ℝ)) * S_M :=
          mul_le_mul_of_nonneg_left (by dsimp [S_M]; linarith only) (by positivity)
      _ < ε / 2 := hq_small
  have htail_lt : ‖∑' k : ℕ, b_n (k + M)‖ < ε / 2 := by
    have hg_shift : Summable (fun k : ℕ => g_strip (k + M)) :=
      (summable_nat_add_iff M).mpr hsum_strip
    have hterm_tail : ∀ k : ℕ, ‖b_n (k + M)‖ ≤ 2 * g_strip (k + M) := by
      intro k
      dsimp [b_n]
      have h1 := hf_strip (s + I * (T : ℂ)) hsT_re (k + M)
      have h2 := hf_strip s hx (k + M)
      exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
    have hns_tail : Summable (fun k : ℕ => ‖b_n (k + M)‖) :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) hterm_tail (hg_shift.mul_left 2)
    calc ‖∑' k : ℕ, b_n (k + M)‖
        ≤ ∑' k : ℕ, ‖b_n (k + M)‖ := norm_tsum_le_tsum_norm hns_tail
      _ ≤ ∑' k : ℕ, 2 * g_strip (k + M) :=
          hns_tail.tsum_mono (hg_shift.mul_left 2) hterm_tail
      _ = 2 * ∑' k : ℕ, g_strip (k + M) := tsum_mul_left
      _ < 2 * (ε / 4) := mul_lt_mul_of_pos_left hM_tail two_pos
      _ = ε / 2 := by ring
  calc ‖(∑ n ∈ 𝓆            M, b_n n) + ∑' k : ℕ, b_n (k + M)‖
      ≤ ‖∑ n ∈ 𝓆            M, b_n n‖ + ‖∑' k : ℕ, b_n (k + M)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpref_lt htail_lt
    _ = ε := by ring

/-- Holomorphicity of `J_t t` and `gamma_t t` in the upper half-plane `{u : ℂ | 0 < u.im}`. -/
lemma differentiableAt_J_t_and_gamma_t (t : ℝ) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (J_t t) u ∧ DifferentiableAt ℂ (gamma_t t) u := by
  have hu2_slit : u / 2 ∈ 𝒸                 :=
    𝒾.mpr                        
      (Or.inr (by rw [div_ofNat_im]; exact (div_pos hu two_pos).ne'))
  have hd_div2 : DifferentiableAt ℂ (fun w : ℂ => w / 2) u :=
    differentiableAt_id.div_const 2
  have hd_log : DifferentiableAt ℂ (fun w : ℂ => 𝒪           (w / 2)) u :=
    hd_div2.clog hu2_slit
  have hd_J : DifferentiableAt ℂ (J_t t) u := by
    unfold J_t
    exact differentiableAt_id.add
      ((differentiableAt_const _).mul (hd_log.sub (differentiableAt_const _)))
  have hd_G : DifferentiableAt ℂ (fun w : ℂ => 𝓌             (w / 2)) u :=
    show DifferentiableAt ℂ (𝓌             ∘ fun w : ℂ => w / 2) u from
      (analyticOnNhd_Gamma_slitPlane (u / 2) hu2_slit).differentiableAt.comp u hd_div2
  have hd_gam : DifferentiableAt ℂ gammaFactor u := by
    unfold gammaFactor
    exact ((((differentiableAt_const _).mul differentiableAt_id).mul
      (differentiableAt_id.sub (differentiableAt_const _))).mul
      (((differentiableAt_const _).mul differentiableAt_id).cexp)).mul hd_G
  have hd_gt : DifferentiableAt ℂ (gamma_t t) u := by
    unfold gamma_t
    exact hd_gam.mul ((((differentiableAt_id.sub hd_J).pow 2).div_const ((-t : ℝ) : ℂ)).cexp)
  exact ⟨hd_J, hd_gt⟩

/-- **Newman's Conjecture (`Λ ≥ 0`)**: For every `t < 0`, `H t` has a zero `z : ℂ` with `z.im ≠ 0`. -/
theorem exists_nonreal_zero_H : ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := by
  intro t ht
  set τ := -t
  have hτ : 0 < τ := neg_pos.mpr ht
  obtain ⟨s₀, hs₀⟩ := exists_zero_F_t ht
  have hF0_ne : F_t t 0 ≠ 0 := (F_t_basic_properties ht).2.1
  have hFt_diff : Differentiable ℂ (F_t t) := differentiable_F_t ht
  have hFt_an_univ : AnalyticOnNhd ℂ (F_t t) univ := fun z _ => hFt_diff.analyticAt z
  -- 1. Isolate the zero `s₀` of the nonconstant entire function `F_t t`:
  have hpunct : ∀ᶠ z in 𝓝[≠] s₀, F_t t z ≠ 0 := by
    rcases (hFt_diff.analyticAt s₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      exact hF0_ne (hFt_an_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ s₀) hzero (mem_univ 0))
    · exact hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpunct
  obtain ⟨r₀, hr₀_pos, hr₀_ne⟩ := hpunct
  set r : ℝ := min (r₀ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) zero_lt_one
  have hr_lt_r₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  -- Minimum of `‖F_t t ·‖` on the compact circle `sphere s₀ r` is strictly positive:
  have hsphere_ne : (Metric.sphere s₀ r).Nonempty :=
    ⟨s₀ + (r : ℂ), by simp [abs_of_pos hr_pos]⟩
  obtain ⟨w_min, hw_mem, hw_min⟩ :=
    (isCompact_sphere s₀ r).exists_isMinOn hsphere_ne hFt_diff.continuous.norm.continuousOn
  have hw_ne_zero : F_t t w_min ≠ 0 := by
    have hdist : dist w_min s₀ = r := Metric.mem_sphere.mp hw_mem
    have hw_ne_s₀ : w_min ≠ s₀ := by
      intro heq; rw [heq, dist_self] at hdist; linarith only [hdist, hr_pos]
    exact hr₀_ne (hdist.trans_lt hr_lt_r₀) hw_ne_s₀
  set δ : ℝ := ‖F_t t w_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hw_ne_zero
  have hδ_sphere : ∀ s ∈ Metric.sphere s₀ r, δ ≤ ‖F_t t s‖ := fun s hs => hw_min hs
  -- 2. Choose strip width `X`, steepest-descent height `Y₁`, real-part height `Y_re`, and Bohr shift `T`:
  set X : ℝ := |s₀.re| + r + 1
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hδ5_pos : 0 < δ / 5 := div_pos hδ_pos (by norm_num)
  obtain ⟨Y₁, hY₁_100, hY₁⟩ :=
    exists_xi_t_div_gamma_t_approx_F_t ht X hX_pos hδ5_pos
  set Y_re : ℝ := 4 * 𝒜        ((4 / τ) * (X + 2) + 4) + 100
  set Y_min : ℝ := max Y₁ Y_re + |s₀.im| + r + 10
  obtain ⟨T, hT_ge, hT_bohr⟩ :=
    exists_bohr_shift_F_t ht hX_pos hδ5_pos Y_min
  -- Geometry of `s + I * T` for `s ∈ Metric.closedBall s₀ r`:
  have hball_geom : ∀ s ∈ Metric.closedBall s₀ r,
      |s.re| ≤ X ∧ |(s + I * (T : ℂ)).re| ≤ X ∧
        Y₁ ≤ (s + I * (T : ℂ)).im ∧ Y_re ≤ (s + I * (T : ℂ)).im ∧
        0 < (s + I * (T : ℂ)).im := by
    intro s hs
    have hnorm_le : ‖s - s₀‖ ≤ r := by simpa [dist_eq_norm] using hs
    have hre_diff : |s.re - s₀.re| ≤ r := (𝒹                      (s - s₀)).trans hnorm_le
    have him_diff : |s.im - s₀.im| ≤ r := (𝒱                      (s - s₀)).trans hnorm_le
    have hs_re : |s.re| ≤ X := by
      have h1 : |s.re| ≤ |s₀.re| + |s.re - s₀.re| := by
        simpa using abs_add_le s₀.re (s.re - s₀.re)
      dsimp [X]; linarith only [h1, hre_diff]
    have hsT_re : |(s + I * (T : ℂ)).re| ≤ X := by simpa using hs_re
    have hs_im_ge : -|s₀.im| - r ≤ s.im := by
      have h1 := (abs_le.mp him_diff).1
      have h2 := neg_abs_le s₀.im
      linarith only [h1, h2]
    have hsT_im : (s + I * (T : ℂ)).im = s.im + T := by simp
    have hY₁_le : Y₁ ≤ (s + I * (T : ℂ)).im := by
      rw [hsT_im]
      have hm := le_max_left Y₁ Y_re
      dsimp [Y_min] at hT_ge
      linarith only [hs_im_ge, hT_ge, hm]
    have hYre_le : Y_re ≤ (s + I * (T : ℂ)).im := by
      rw [hsT_im]
      have hm := le_max_right Y₁ Y_re
      dsimp [Y_min] at hT_ge
      linarith only [hs_im_ge, hT_ge, hm]
    exact ⟨hs_re, hsT_re, hY₁_le, hYre_le, by linarith only [hY₁_100, hY₁_le]⟩
  -- 3. Transfer the zero from `F_t t` to `h_shift s := xi_t t (J_t t (s + I * T)) / gamma_t t (s + I * T)`
  --    on `closedBall s₀ r` via the Maximum Modulus Principle!
  set h_shift : ℂ → ℂ := fun s =>
    xi_t t (J_t t (s + I * (T : ℂ))) / gamma_t t (s + I * (T : ℂ))
  have hh_diff : DifferentiableOn ℂ h_shift (Metric.closedBall s₀ r) := by
    intro s hs
    obtain ⟨_, hsT_re, hY₁_le, _, hu_pos⟩ := hball_geom s hs
    have hgt_ne : gamma_t t (s + I * (T : ℂ)) ≠ 0 := (hY₁ (s + I * (T : ℂ)) hY₁_le hsT_re).1
    obtain ⟨hd_J, hd_gt⟩ := differentiableAt_J_t_and_gamma_t t hu_pos
    have hd_sh : DifferentiableAt ℂ (fun w : ℂ => w + I * (T : ℂ)) s :=
      differentiableAt_id.add (differentiableAt_const _)
    have hd_Js : DifferentiableAt ℂ (fun w : ℂ => J_t t (w + I * (T : ℂ))) s :=
      show DifferentiableAt ℂ (J_t t ∘ fun w : ℂ => w + I * (T : ℂ)) s from
        hd_J.comp s hd_sh
    have hd_num : DifferentiableAt ℂ (fun w : ℂ => xi_t t (J_t t (w + I * (T : ℂ)))) s :=
      show DifferentiableAt ℂ (xi_t t ∘ fun w : ℂ => J_t t (w + I * (T : ℂ))) s from
        ((differentiable_xi_t ht.le) (J_t t (s + I * (T : ℂ)))).comp s hd_Js
    have hd_den : DifferentiableAt ℂ (fun w : ℂ => gamma_t t (w + I * (T : ℂ))) s :=
      show DifferentiableAt ℂ (gamma_t t ∘ fun w : ℂ => w + I * (T : ℂ)) s from
        hd_gt.comp s hd_sh
    exact (hd_num.div hd_den hgt_ne).differentiableWithinAt
  have hexists_s₁ : ∃ s₁ ∈ Metric.closedBall s₀ r, h_shift s₁ = 0 := by
    by_contra hno_s₁
    have hne_s₁ : ∀ s ∈ Metric.closedBall s₀ r, h_shift s ≠ 0 :=
      fun s hs h0 => hno_s₁ ⟨s, hs, h0⟩
    set W : ℂ → ℂ := fun s => (h_shift s - F_t t s) / h_shift s
    have hW_diff_cb : DifferentiableOn ℂ W (Metric.closedBall s₀ r) :=
      (hh_diff.sub hFt_diff.differentiableOn).div hh_diff hne_s₁
    have hW_diffCont : DiffContOnCl ℂ W (Metric.ball s₀ r) :=
      ⟨hW_diff_cb.mono Metric.ball_subset_closedBall,
        hW_diff_cb.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hW_front : ∀ s ∈ frontier (Metric.ball s₀ r), ‖W s‖ ≤ 2 / 3 := by
      intro s hs_fr
      have hs_sph : s ∈ Metric.sphere s₀ r := Metric.frontier_ball_subset_sphere hs_fr
      have hs_cb : s ∈ Metric.closedBall s₀ r := Metric.sphere_subset_closedBall hs_sph
      obtain ⟨hs_re, hsT_re, hY₁_le, _, _⟩ := hball_geom s hs_cb
      have hF_ge : δ ≤ ‖F_t t s‖ := hδ_sphere s hs_sph
      have h1 : ‖h_shift s - F_t t (s + I * (T : ℂ))‖ < δ / 5 :=
        (hY₁ (s + I * (T : ℂ)) hY₁_le hsT_re).2
      have h2 : ‖F_t t (s + I * (T : ℂ)) - F_t t s‖ < δ / 5 :=
        hT_bohr s hs_re
      have hdiff_le : ‖h_shift s - F_t t s‖ ≤ 2 * δ / 5 := by
        have htri : ‖h_shift s - F_t t s‖ ≤
            ‖h_shift s - F_t t (s + I * (T : ℂ))‖ + ‖F_t t (s + I * (T : ℂ)) - F_t t s‖ := by
          simpa using norm_add_le (h_shift s - F_t t (s + I * (T : ℂ)))
            (F_t t (s + I * (T : ℂ)) - F_t t s)
        linarith only [htri, h1, h2]
      have hh_ge : 3 * δ / 5 ≤ ‖h_shift s‖ := by
        have htri : ‖F_t t s‖ ≤ ‖h_shift s‖ + ‖F_t t s - h_shift s‖ := by
          simpa using norm_add_le (h_shift s) (F_t t s - h_shift s)
        rw [norm_sub_rev] at htri
        linarith only [hF_ge, htri, hdiff_le]
      dsimp [W]
      rw [norm_div]
      exact (div_le_iff₀ (by linarith only [hδ_pos, hh_ge])).mpr
        (by linarith only [hdiff_le, hh_ge])
    have hs₀_cl : s₀ ∈ closure (Metric.ball s₀ r) :=
      subset_closure (Metric.mem_ball_self hr_pos)
    have hW_s₀_le := 𝕜                                             
      Metric.isBounded_ball hW_diffCont hW_front hs₀_cl
    have hs₀_cb : s₀ ∈ Metric.closedBall s₀ r := Metric.mem_closedBall_self hr_pos.le
    have hW_s₀_eq : ‖W s₀‖ = 1 := by
      dsimp [W]
      rw [hs₀, sub_zero, div_self (hne_s₁ s₀ hs₀_cb), norm_one]
    linarith only [hW_s₀_le, hW_s₀_eq]
  -- 4. Extract nonreal zero `z` of `H t`:
  obtain ⟨s₁, hs₁_cb, hs₁_zero⟩ := hexists_s₁
  obtain ⟨_, hs₁T_re, hY₁_s₁, hYre_s₁, hu₁_pos⟩ := hball_geom s₁ hs₁_cb
  set u₁ : ℂ := s₁ + I * (T : ℂ)
  have hgt_u₁_ne : gamma_t t u₁ ≠ 0 := (hY₁ u₁ hY₁_s₁ hs₁T_re).1
  have hxi_zero : xi_t t (J_t t u₁) = 0 := by
    dsimp [h_shift, u₁] at hs₁_zero
    exact (div_eq_zero_iff.mp hs₁_zero).resolve_right hgt_u₁_ne
  set w₁ : ℂ := J_t t u₁
  -- Verify `w₁.re ≥ 2 > 1 / 2`:
  have hw₁_re_gt : 1 < w₁.re := by
    have hw_re_eq : w₁.re = u₁.re + (τ / 4) * (𝒢        ‖u₁ / 2‖ - 𝒢        Real.pi) := by
      have hJ_eq : w₁ = u₁ + ((τ / 4 : ℝ) : ℂ) *
          (𝒪           (u₁ / 2) - (𝒢        Real.pi : ℂ)) := by
        dsimp [w₁, τ]; unfold J_t; push_cast; ring
      rw [hJ_eq]
      simp [𝓚             ]
    have hu₁_div2 : 𝒜        ((4 / τ) * (X + 2) + 4) ≤ ‖u₁ / 2‖ := by
      have h1 := 𝒱                      (u₁ / 2)
      have h2 : |(u₁ / 2).im| = u₁.im / 2 := by
        rw [div_ofNat_im, abs_div, abs_of_pos hu₁_pos, show |(2 : ℝ)| = 2 by norm_num]
      dsimp [Y_re] at hYre_s₁
      have hexp_pos := 𝒦            ((4 / τ) * (X + 2) + 4)
      linarith only [h1, h2, hYre_s₁, hexp_pos]
    have hlog_ge : (4 / τ) * (X + 2) + 4 ≤ 𝒢        ‖u₁ / 2‖ := by
      rw [← 𝓢            ((4 / τ) * (X + 2) + 4)]
      exact 𝓔               (𝒦            _) hu₁_div2
    have hlogpi : 𝒢        Real.pi ≤ 4 := by
      have h1 := 𝓎                          𝓉          
      have h2 := 𝓏              
      linarith only [h1, h2]
    have hsub_ge : (4 / τ) * (X + 2) ≤ 𝒢        ‖u₁ / 2‖ - 𝒢        Real.pi := by
      linarith only [hlog_ge, hlogpi]
    have hmul_ge : X + 2 ≤ (τ / 4) * (𝒢        ‖u₁ / 2‖ - 𝒢        Real.pi) := by
      calc X + 2 = (τ / 4) * ((4 / τ) * (X + 2)) := by field_simp
        _ ≤ (τ / 4) * (𝒢        ‖u₁ / 2‖ - 𝒢        Real.pi) :=
            mul_le_mul_of_nonneg_left hsub_ge (by positivity)
    have hu₁_re_ge : -X ≤ u₁.re := by
      have hneg := neg_abs_le u₁.re
      linarith only [hneg, hs₁T_re]
    linarith only [hw_re_eq, hu₁_re_ge, hmul_ge]
  set z : ℂ := -I * (2 * w₁ - 1)
  have hH_zero : H t z = 0 := by
    have h2H := two_mul_H_eq_xi_t ht.le w₁
    dsimp [z]
    rw [hxi_zero] at h2H
    exact (mul_eq_zero.mp h2H).resolve_left two_ne_zero
  have hz_im_ne : z.im ≠ 0 := by
    have hz_im : z.im = 1 - 2 * w₁.re := by
      dsimp [z]
      simp only [neg_mul, mul_im, sub_re, sub_im, mul_re, I_re, I_im, re_ofNat, im_ofNat,
        one_re, one_im, neg_im]
      ring
    rw [hz_im]
    linarith only [hw₁_re_gt]
  exact ⟨z, hH_zero, hz_im_ne⟩

end NewmanProof

/-- Complete proof of `OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1.H1`
(Newman's Conjecture, `Λ ≥ 0`). -/
theorem OMA.solution : OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1.H1 :=
  NewmanProof.exists_nonreal_zero_H



