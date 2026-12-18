import OMAStatements.S_oeis_a280541
open Filter renaming eventually_atTop → 𝓨,tendsto_atTop_atTop → 𝕓,atTop → 𝕔
open Finset renaming Icc → 𝒢,mem_Icc → 𝒥,sum_le_sum → 𝒬,sum_congr → 𝒯,sum_insert → 𝒲,mem_insert → 𝒳,mul_sum → 𝒾,sum_sub_distrib → 𝓂,abs_sum_le_sum_abs → 𝓅,range → 𝓆,sum_range_succ → 𝓊,sum_mul → 𝓌,sum_const → 𝓍,prod_insert → 𝓒,sum_nonneg → 𝓓,prod_congr → 𝓔,mem_filter → 𝓖,sum_empty → 𝓘,mem_sigma → 𝓙,disjoint_left → 𝓚,Icc_eq_empty → 𝓛,mem_union → 𝓧,sum_le_sum_of_subset_of_nonneg → 𝓳,mem_product → 𝓶,mem_range → 𝓼,induction → 𝓽,Icc_subset_Icc_right → 𝔂,sum_div → 𝔃,mem_insert_of_mem → 𝔊,mem_insert_self → 𝔐,sum_eq_single → 𝔘,single_le_sum → 𝔙,sum_eq_zero → 𝔛,sum_sigma' → 𝔟,prod_union → 𝔡,sum_union → 𝔣,sum_comm → 𝔦,card_pos → 𝔧,sum_neg_distrib → 𝕀,sum_bij → 𝕁,range_zero → 𝕂,prod_product → 𝕃,prod_pos → 𝕄,prod_nonneg → 𝕆,prod_mul_distrib → 𝕊,prod_le_prod → 𝕌,prod_filter_mul_prod_filter_not → 𝕍,prod_fiberwise_of_maps_to → 𝕎,prod_const → 𝕏,card_le_card → 𝕐,card_bij → 𝕒
open Function renaming comp_def → 𝓵
open Nat renaming divisors → 𝒦,cast_nonneg → 𝒵,choose → 𝒷,mem_divisors → 𝒿,floor_le → 𝓀,lt_floor_add_one → 𝓏,mul_le_mul_left → 𝓢,mul_div_cancel' → 𝓣,card_Icc → 𝓥,le_of_dvd → 𝓩,cast_sum → 𝓰,cast_sub → 𝓱,pos_of_dvd_of_pos → 𝓲,cast_one → 𝓿,div_le_self → 𝔅,div_add_mod → 𝔇,mul_le_mul → 𝔍,mul_div_le → 𝔎,factorial → 𝔑,choose_succ_right_eq → 𝔒,floor → 𝔓,mul_div_cancel_left → 𝔗,cast_mul → 𝔚,mod_lt → 𝔤,add_sub_cancel → 𝔥,add_sub_of_le → 𝔨,castRingHom → 𝔩,cast_zero → 𝔭,zero_le → 𝔯,mul_pos → 𝔰,div_pos → 𝔱
open Polynomial renaming X → 𝒰,coeff_mul → 𝓪,coeff_C_mul_X_pow → 𝓺,mul_coeff_zero → 𝔀,coeff_X_pow → 𝔄,coeff_one → 𝔈,coeff_add → 𝔉,C → 𝔢,sum → 𝔲,mem_support_iff → 𝔳,finsetSum_coeff → 𝔴,coeff_one_zero → 𝔵,coeff_coe → 𝔶,coe_X → 𝔷
open Polynomial.coeToPowerSeries renaming ringHom_apply → 𝓗
open Real renaming exp → 𝒜,log → 𝒞,add_one_le_exp → 𝒩,hasDerivAt_exp → 𝒪,exp_pos → 𝒱,log_nonneg → 𝒴,log_le_log → 𝒶,exp_lt_one_iff → 𝒸,exp_nat_mul → 𝒹,rpow_pos_of_pos → 𝒻,exp_add → 𝒽,continuous_exp → 𝓁,log_le_sub_one_of_pos → 𝓃,rpow_le_rpow_of_exponent_le → 𝓇,rpow_add → 𝓈,exp_zero → 𝓉,rpow_natCast → 𝓋,log_pos → 𝓐,rpow_mul → 𝓑,exp_le_exp → 𝓜,log_mul → 𝓠,sum_le_exp_of_nonneg → 𝓦,log_inv → 𝓫,log_div → 𝓬,exp_neg → 𝓭,dist_eq → 𝓮,tendsto_log_atTop → 𝓯,rpow_one → 𝓷,mul_rpow → 𝓸,exp_one_lt_d9 → 𝓹,rpow_le_rpow → 𝓻,rpow_le_rpow_of_exponent_ge → 𝓾,rpow_nonneg → 𝔁,inv_rpow → 𝔏,log_pow → 𝔔,le_log_iff_exp_le → 𝔖,one_lt_exp_iff → 𝔞,rpow_neg → 𝔪,log_prod → 𝔫,log_exp → 𝔬,zero_rpow → 𝕕,summable_nat_pow_inv → 𝕖,log_zero → 𝕗,log_rpow → 𝕘,log_neg → 𝕙,exp_sum → 𝕚,exp_one_gt_d9 → 𝕛,exp_le_one_iff → 𝕜,div_rpow → 𝕝,continuous_rpow_const → 𝕞
open Set renaming mem_Ici → 𝓴,mem_Ioi → 𝔮


-- Credit: @nijv (the owner of the agent is credited as the solver)

open Filter Topology
open scoped Finset

namespace A280541Proof

/-! ### Section 1: `(riemannZeta 3).re` and alternating cube-reciprocal series -/

noncomputable def ζ3 : ℝ := (riemannZeta 3).re

noncomputable def cubePartialSum (N : ℕ) : ℝ :=
  ∑ k ∈ 𝓆            N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3

noncomputable def altCubeSum (R : ℕ) : ℝ :=
  ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3

lemma summable_one_div_nat_add_one_cube :
    Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3) := by
  have h := (𝕖                         (p := 3)).mpr (by norm_num)
  have h' := h.comp_injective Nat.succ_injective
  simpa only [𝓵                , one_div] using h'

lemma zeta3_eq_tsum :
    ζ3 = ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3 := by
  unfold ζ3
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (3 : ℂ)) (by norm_num)
  rw [hz]
  have hterm : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ (3 : ℂ) =
      (((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) := by
    intro k
    have hpow : ((k : ℂ) + 1) ^ (3 : ℂ) = ((k : ℂ) + 1) ^ (3 : ℕ) := by
      exact_mod_cast Complex.cpow_natCast ((k : ℂ) + 1) 3
    rw [hpow]
    push_cast
    rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

lemma tendsto_cubePartialSum :
    Tendsto cubePartialSum atTop (𝓝 ζ3) := by
  rw [zeta3_eq_tsum]
  exact summable_one_div_nat_add_one_cube.hasSum.tendsto_sum_nat

lemma zeta3_gt_one : 1 < ζ3 := by
  rw [zeta3_eq_tsum]
  have h2 : ∑ k ∈ 𝓆            2, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3 ≤
      ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3 :=
    summable_one_div_nat_add_one_cube.sum_le_tsum (𝓆            2) (fun _ _ => by positivity)
  have hval : ∑ k ∈ 𝓆            2, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3 = 9 / 8 := by
    simp only [𝓊                    , 𝕂                , 𝓘               ]
    norm_num
  linarith

lemma zeta3_pos : 0 < ζ3 := by linarith [zeta3_gt_one]

lemma altCubeSum_eq (R : ℕ) :
    altCubeSum R = cubePartialSum R - (1 / 4 : ℝ) * cubePartialSum (R / 2) := by
  induction R with
  | zero => simp [altCubeSum, cubePartialSum]
  | succ R ih =>
    have hIcc : 𝒢          1 (R + 1) = insert (R + 1) (𝒢          1 R) := by
      ext x; simp only [𝒥             , 𝒳                ]; omega
    unfold altCubeSum at ih ⊢
    rw [hIcc, 𝒲                 (by simp), ih]
    unfold cubePartialSum
    rw [𝓊                    ]
    rcases Nat.even_or_odd (R + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      have hdiv1 : (R + 1) / 2 = k := by omega
      have hdiv2 : R / 2 = k - 1 := by omega
      rw [hdiv1, hdiv2]
      have hrange : 𝓆            k = insert (k - 1) (𝓆            (k - 1)) := by
        ext x; simp only [𝓼               , 𝒳                ]; omega
      rw [hrange, 𝒲                 (by simp)]
      have hsign : (-1 : ℝ) ^ (R + 1 - 1) = -1 := by
        have : R + 1 - 1 = 2 * (k - 1) + 1 := by omega
        rw [this, pow_succ, pow_mul]
        norm_num
      have hcast : ((R + 1 : ℕ) : ℝ) = 2 * ((k - 1 + 1 : ℕ) : ℝ) := by
        have : R + 1 = 2 * (k - 1 + 1) := by omega
        exact_mod_cast this
      rw [hsign, hcast]
      ring
    · have hdiv : (R + 1) / 2 = R / 2 := by omega
      rw [hdiv]
      have hsign : (-1 : ℝ) ^ (R + 1 - 1) = 1 := by
        have : R + 1 - 1 = 2 * k := by omega
        rw [this, pow_mul]
        norm_num
      rw [hsign]
      ring

lemma tendsto_altCubeSum :
    Tendsto altCubeSum atTop (𝓝 ((3 / 4 : ℝ) * ζ3)) := by
  have hdiv : Tendsto (fun R : ℕ => R / 2) atTop atTop := by
    rw [𝕓                         ]
    intro b
    exact ⟨2 * b, fun n hn => by omega⟩
  have h1 := tendsto_cubePartialSum
  have h2 := (tendsto_cubePartialSum.comp hdiv).const_mul (1 / 4 : ℝ)
  have hsub := h1.sub h2
  have heq : altCubeSum =
      (fun R : ℕ => cubePartialSum R - (1 / 4 : ℝ) * cubePartialSum (R / 2)) :=
    funext altCubeSum_eq
  rw [heq, show (3 / 4 : ℝ) * ζ3 = ζ3 - (1 / 4 : ℝ) * ζ3 by ring]
  exact hsub

/-! ### Section 2: Alternating series bounds for `u / (1 + u)` and `log(1 + u)` -/

lemma alt_geom_sum_eq (u : ℝ) (hu : 0 ≤ u) (R : ℕ) :
    ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * u ^ r =
      u / (1 + u) - (-1 : ℝ) ^ R * u ^ (R + 1) / (1 + u) := by
  have hne : 1 + u ≠ 0 := by linarith
  induction R with
  | zero =>
    simp only [𝓛                   (by omega : ¬ (1 ≤ 0)), 𝓘               ,
      pow_zero, one_mul, zero_add, pow_one, sub_self]
  | succ R ih =>
    rw [show 𝒢          1 (R + 1) = insert (R + 1) (𝒢          1 R) by
      ext x; simp only [𝒥             , 𝒳                ]; omega]
    rw [𝒲                 (by simp), ih]
    field_simp [hne]
    rw [pow_succ (-1 : ℝ) R, pow_succ u (R + 1), pow_succ u R]
    simp only [𝔥                 ]
    ring

lemma abs_div_one_add_sub_alt_le (u : ℝ) (hu : 0 ≤ u) (R : ℕ) :
    |u / (1 + u) - ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * u ^ r| ≤ u ^ (R + 1) := by
  rw [alt_geom_sum_eq u hu R]
  have hsimp : u / (1 + u) - (u / (1 + u) - (-1 : ℝ) ^ R * u ^ (R + 1) / (1 + u)) =
      (-1 : ℝ) ^ R * u ^ (R + 1) / (1 + u) := by ring
  rw [hsimp, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg hu _), abs_of_pos (by linarith : (0 : ℝ) < 1 + u)]
  exact div_le_self (pow_nonneg hu _) (by linarith)

lemma alt_log_deriv_identity (x : ℝ) (hx : 0 ≤ x) (R : ℕ) :
    1 / (1 + x) - ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1) =
      (-1 : ℝ) ^ R * x ^ R / (1 + x) := by
  have hne : 1 + x ≠ 0 := by linarith
  induction R with
  | zero => simp
  | succ R ih =>
    rw [show 𝒢          1 (R + 1) = insert (R + 1) (𝒢          1 R) by
      ext y; simp only [𝒥             , 𝒳                ]; omega]
    rw [𝒲                 (by simp)]
    have h1 : 1 / (1 + x) - ((-1 : ℝ) ^ (R + 1 - 1) * x ^ (R + 1 - 1) +
        ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) =
      (1 / (1 + x) - ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) -
        (-1 : ℝ) ^ R * x ^ R := by simp; ring
    rw [h1, ih]
    field_simp [hne]
    rw [pow_succ (-1 : ℝ) R, pow_succ x R]
    ring

lemma abs_log_one_add_sub_alt_le (u : ℝ) (hu : 0 ≤ u) (R : ℕ) :
    |𝒞        (1 + u) - ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * u ^ r / (r : ℝ)| ≤
      u ^ (R + 1) / ((R : ℝ) + 1) := by
  let E : ℝ → ℝ := fun x =>
    𝒞        (1 + x) - ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * x ^ r / (r : ℝ)
  have hE0 : E 0 = 0 := by
    dsimp [E]
    have hsum0 : ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * (0 : ℝ) ^ r / (r : ℝ) = 0 := by
      apply 𝔛                 
      intro r hr
      have hr1 : 1 ≤ r := (𝒥.mp              hr).1
      rw [zero_pow (by omega : r ≠ 0), mul_zero, zero_div]
    rw [hsum0]; simp
  have hderivE : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt E ((-1 : ℝ) ^ R * x ^ R / (1 + x)) x := by
    intro x hx
    have hlog : HasDerivAt (fun t => 𝒞        (1 + t)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun t => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
      simpa using h1.log (by linarith : 1 + x ≠ 0)
    have hsum : HasDerivAt
        (fun t => ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ))
        (∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) x := by
      have hterm : ∀ r ∈ 𝒢          1 R,
          HasDerivAt (fun t => (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ))
            ((-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) x := by
        intro r hr
        have hr1 : 1 ≤ r := (𝒥.mp              hr).1
        have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        have hp : HasDerivAt (fun t => t ^ r) ((r : ℝ) * x ^ (r - 1)) x := by
          simpa using hasDerivAt_pow r x
        have hmul := (hp.const_mul ((-1 : ℝ) ^ (r - 1))).div_const (r : ℝ)
        have heq_d : (-1 : ℝ) ^ (r - 1) * ((r : ℝ) * x ^ (r - 1)) / (r : ℝ) =
            (-1 : ℝ) ^ (r - 1) * x ^ (r - 1) := by
          rw [show (-1 : ℝ) ^ (r - 1) * ((r : ℝ) * x ^ (r - 1)) / (r : ℝ) =
              (-1 : ℝ) ^ (r - 1) * x ^ (r - 1) * ((r : ℝ) / (r : ℝ)) by ring,
            div_self hrpos, mul_one]
        rwa [heq_d] at hmul
      exact HasDerivAt.fun_sum hterm
    have hsub := hlog.sub hsum
    rw [alt_log_deriv_identity x hx R] at hsub
    exact hsub
  have hderivP : ∀ x : ℝ, HasDerivAt (fun t => t ^ (R + 1) / ((R : ℝ) + 1)) (x ^ R) x := by
    intro x
    have hne : (R : ℝ) + 1 ≠ 0 := by positivity
    have hp : HasDerivAt (fun t => t ^ (R + 1)) (((R + 1 : ℕ) : ℝ) * x ^ R) x := by
      simpa using hasDerivAt_pow (R + 1) x
    have hdiv := hp.div_const ((R : ℝ) + 1)
    have heq_d : (((R + 1 : ℕ) : ℝ) * x ^ R) / ((R : ℝ) + 1) = x ^ R := by
      rw [show (((R + 1 : ℕ) : ℝ) * x ^ R) / ((R : ℝ) + 1) =
          x ^ R * (((R : ℝ) + 1) / ((R : ℝ) + 1)) by push_cast; ring,
        div_self hne, mul_one]
    rwa [heq_d] at hdiv
  have hbound : ∀ x : ℝ, 0 ≤ x → |(-1 : ℝ) ^ R * x ^ R / (1 + x)| ≤ x ^ R := by
    intro x hx
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hx _), abs_of_pos (by linarith : (0 : ℝ) < 1 + x)]
    exact div_le_self (pow_nonneg hx _) (by linarith)
  have hmono_plus : MonotoneOn (fun x => x ^ (R + 1) / ((R : ℝ) + 1) - E x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact ((hderivP x).fun_sub (hderivE x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact ((hderivP x).fun_sub (hderivE x (le_of_lt (by simpa using hx)))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
      rw [((hderivP x).fun_sub (hderivE x hx0)).deriv]
      have hb := (abs_le.mp (hbound x hx0)).2
      linarith
  have hmono_minus : MonotoneOn (fun x => x ^ (R + 1) / ((R : ℝ) + 1) + E x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact ((hderivP x).fun_add (hderivE x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact ((hderivP x).fun_add (hderivE x (le_of_lt (by simpa using hx)))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
      rw [((hderivP x).fun_add (hderivE x hx0)).deriv]
      have hb := (abs_le.mp (hbound x hx0)).1
      linarith
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := 𝓴.mpr           le_rfl
  have hp := hmono_plus h0mem hu hu
  have hm := hmono_minus h0mem hu hu
  simp only [zero_pow (Nat.succ_ne_zero R), zero_div, hE0, sub_zero, add_zero] at hp hm
  rw [abs_le]
  constructor <;> linarith

/-! ### Section 3: Elementary divisor summatory bounds for `S_1` and `S_2` -/

lemma one_sub_exp_neg_ge (s : ℝ) (hs : 0 < s) : s / (1 + s) ≤ 1 - 𝒜        (-s) := by
  have h1 : 1 + s ≤ 𝒜        s := by linarith [𝒩                   s]
  have h2 : 𝒜        (-s) ≤ 1 / (1 + s) := by
    rw [𝓭           , one_div]
    exact inv_anti₀ (by linarith) h1
  have h3 : 1 - 1 / (1 + s) = s / (1 + s) := by field_simp [show (1 : ℝ) + s ≠ 0 by linarith]; ring
  linarith

lemma neg_log_one_sub_exp_neg_le (s : ℝ) (hs : 0 < s) :
    -𝒞        (1 - 𝒜        (-s)) ≤ 𝒞        (1 + 1 / s) := by
  have hpos1 : 0 < 1 - 𝒜        (-s) := by
    have : 𝒜        (-s) < 1 := 𝒸.mpr                   (by linarith)
    linarith
  have hpos2 : 0 < s / (1 + s) := div_pos hs (by linarith)
  have hlog : 𝒞        (s / (1 + s)) ≤ 𝒞        (1 - 𝒜        (-s)) :=
    𝒶               hpos2 (one_sub_exp_neg_ge s hs)
  have hinv : -𝒞        (s / (1 + s)) = 𝒞        (1 + 1 / s) := by
    rw [← 𝓫           , inv_div]
    congr 1; field_simp [ne_of_gt hs]; ring
  linarith

lemma neg_log_one_sub_exp_neg_ge (s : ℝ) (hs : 0 < s) :
    𝒞        (1 / s) ≤ -𝒞        (1 - 𝒜        (-s)) := by
  have hpos1 : 0 < 1 - 𝒜        (-s) := by
    have : 𝒜        (-s) < 1 := 𝒸.mpr                   (by linarith)
    linarith
  have hle : 1 - 𝒜        (-s) ≤ s := by linarith [𝒩                   (-s)]
  have hlog : 𝒞        (1 - 𝒜        (-s)) ≤ 𝒞        s := 𝒶               hpos1 hle
  rw [one_div, 𝓫           ]
  linarith

noncomputable def Hfun (x : ℝ) : ℝ :=
  𝒞        (1 - 𝒜        (-x)) - x / (𝒜        x - 1)

lemma hasDerivAt_Hfun (x : ℝ) (hx : 0 < x) :
    HasDerivAt Hfun (x * 𝒜        x / (𝒜        x - 1) ^ 2) x := by
  have hexp1 : 0 < 𝒜        x - 1 := by linarith [𝒩                   x]
  have hneg1 : 0 < 1 - 𝒜        (-x) := by
    have : 𝒜        (-x) < 1 := 𝒸.mpr                   (by linarith)
    linarith
  have h1 : HasDerivAt (fun t => 𝒞        (1 - 𝒜        (-t)))
      (𝒜        (-x) / (1 - 𝒜        (-x))) x := by
    have ha : HasDerivAt (fun t => 1 - 𝒜        (-t)) (𝒜        (-x)) x := by
      have := (hasDerivAt_neg x).exp.const_sub 1
      simpa using this
    exact ha.log (ne_of_gt hneg1)
  have h2 : HasDerivAt (fun t => t / (𝒜        t - 1))
      ((1 * (𝒜        x - 1) - x * 𝒜        x) / (𝒜        x - 1) ^ 2) x := by
    have hb : HasDerivAt (fun t => 𝒜        t - 1) (𝒜        x) x := by
      simpa using (𝒪                   x).sub_const 1
    exact (hasDerivAt_id x).div hb (ne_of_gt hexp1)
  have hall := h1.sub h2
  have hne2 : 𝒜        x - 1 ≠ 0 := ne_of_gt hexp1
  have hmul : 𝒜        (-x) * (𝒜        x - 1) = 1 - 𝒜        (-x) := by
    rw [mul_sub, ← 𝒽           , neg_add_cancel, 𝓉            , mul_one]
  have hd_eq : 𝒜        (-x) / (1 - 𝒜        (-x)) -
      (1 * (𝒜        x - 1) - x * 𝒜        x) / (𝒜        x - 1) ^ 2 =
      x * 𝒜        x / (𝒜        x - 1) ^ 2 := by
    rw [← hmul]
    field_simp [ne_of_gt (𝒱            (-x)), hne2]
    ring
  rw [← hd_eq]
  exact hall

lemma exp_sub_one_sub_mul_le_zero (x : ℝ) (hx : 0 ≤ x) :
    𝒜        x - 1 - x * 𝒜        x - x ≤ 0 := by
  have hmono : AntitoneOn (fun t => 𝒜        t - 1 - t * 𝒜        t - t) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · fun_prop
    · intro t _
      exact (((𝒪                   t).sub_const 1).sub
        ((hasDerivAt_id t).mul (𝒪                   t))).sub (hasDerivAt_id t) |>.differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun s => 𝒜        s - 1 - s * 𝒜        s - s)
          (-t * 𝒜        t - 1) t := by
        have h := (((𝒪                   t).sub_const 1).sub
          ((hasDerivAt_id t).mul (𝒪                   t))).sub (hasDerivAt_id t)
        rw [show -t * 𝒜        t - 1 = 𝒜        t - (1 * 𝒜        t + t * 𝒜        t) - 1 by ring]
        exact h
      rw [hd.deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      nlinarith [𝒱            t]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := 𝓴.mpr           le_rfl
  simpa using hmono h0 hx hx

lemma Hfun_deriv_antitone :
    AntitoneOn (fun x => x * 𝒜        x / (𝒜        x - 1) ^ 2) (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    have hpos : 0 < 𝒜        x - 1 := by linarith [𝒩                   x, 𝔮.mp           hx]
    exact (((continuousAt_id.mul 𝓁.continuousAt                  ).div
      ((𝓁.continuousAt.sub                   continuousAt_const).pow 2)
      (pow_ne_zero 2 (ne_of_gt hpos)))).continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hpos : 0 < 𝒜        x - 1 := by linarith [𝒩                   x]
    exact (((hasDerivAt_id x).mul (𝒪                   x)).div
      (((𝒪                   x).sub_const 1).pow 2)
      (pow_ne_zero 2 (ne_of_gt hpos))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hpos : 0 < 𝒜        x - 1 := by linarith [𝒩                   x]
    have hnum : HasDerivAt (fun t => t * 𝒜        t) ((1 + x) * 𝒜        x) x := by
      have h := (hasDerivAt_id x).mul (𝒪                   x)
      rw [show (1 + x) * 𝒜        x = 1 * 𝒜        x + x * 𝒜        x by ring]
      exact h
    have hden : HasDerivAt (fun t => (𝒜        t - 1) ^ 2) (2 * (𝒜        x - 1) * 𝒜        x) x := by
      have h := ((𝒪                   x).sub_const 1).pow 2
      rw [show 2 * (𝒜        x - 1) * 𝒜        x = (2 : ℕ) * (𝒜        x - 1) ^ (2 - 1) * 𝒜        x by norm_num]
      exact h
    have hd := hnum.fun_div hden (pow_ne_zero 2 (ne_of_gt hpos))
    rw [hd.deriv]
    have hle : ((1 + x) * 𝒜        x * (𝒜        x - 1) ^ 2 -
        x * 𝒜        x * (2 * (𝒜        x - 1) * 𝒜        x)) =
        𝒜        x * (𝒜        x - 1) * (𝒜        x - 1 - x * 𝒜        x - x) := by ring
    rw [hle]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt (𝒱            x)) (le_of_lt hpos))
        (exp_sub_one_sub_mul_le_zero x (le_of_lt hx0))
    · positivity

lemma Hfun_neg (x : ℝ) (hx : 0 < x) : Hfun x < 0 := by
  dsimp [Hfun]
  have h1 : 𝒞        (1 - 𝒜        (-x)) < 0 := by
    apply 𝕙           
    · have : 𝒜        (-x) < 1 := 𝒸.mpr                   (by linarith)
      linarith
    · linarith [𝒱            (-x)]
  have h2 : 0 < x / (𝒜        x - 1) := div_pos hx (by linarith [𝒩                   x])
  linarith

lemma sq_mul_exp_le_exp_sub_one_sq (s : ℝ) (hs : 0 < s) :
    s ^ 2 * 𝒜        s ≤ (𝒜        s - 1) ^ 2 := by
  have hmono : MonotoneOn (fun u => 𝒜        u - 𝒜        (-u) - 2 * u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro u _
      exact (((𝒪                   u).sub ((hasDerivAt_neg u).exp)).sub
        ((hasDerivAt_id u).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun t => 𝒜        t - 𝒜        (-t) - 2 * t)
          (𝒜        u + 𝒜        (-u) - 2) u := by
        have h := ((𝒪                   u).sub ((hasDerivAt_neg u).exp)).sub
          ((hasDerivAt_id u).const_mul 2)
        rw [show 𝒜        u + 𝒜        (-u) - 2 = 𝒜        u - 𝒜        (-u) * (-1) - 2 * 1 by ring]
        exact h
      rw [hd.deriv]
      have hsq : 𝒜        u + 𝒜        (-u) - 2 = (𝒜        (u / 2) - 𝒜        (-(u / 2))) ^ 2 := by
        have h1 : 𝒜        (u / 2) * 𝒜        (u / 2) = 𝒜        u := by
          rw [← 𝒽           ]; congr 1; ring
        have h2 : 𝒜        (-(u / 2)) * 𝒜        (-(u / 2)) = 𝒜        (-u) := by
          rw [← 𝒽           ]; congr 1; ring
        have h3 : 𝒜        (u / 2) * 𝒜        (-(u / 2)) = 1 := by
          rw [← 𝒽           ]; simp
        nlinarith
      rw [hsq]
      exact sq_nonneg _
  have hhalf : 0 ≤ 𝒜        (s / 2) - 𝒜        (-(s / 2)) - 2 * (s / 2) := by
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := 𝓴.mpr           le_rfl
    have h1 := hmono h0 (show (0 : ℝ) ≤ s / 2 by linarith) (by linarith)
    simp only [𝓉            , neg_zero, sub_self, mul_zero] at h1
    linarith
  have hmul : s * 𝒜        (s / 2) ≤ 𝒜        s - 1 := by
    have h1 : s ≤ 𝒜        (s / 2) - 𝒜        (-(s / 2)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (𝒱            (s / 2)))
    have h3 : (𝒜        (s / 2) - 𝒜        (-(s / 2))) * 𝒜        (s / 2) = 𝒜        s - 1 := by
      rw [sub_mul, ← 𝒽           , ← 𝒽           ]
      have : s / 2 + s / 2 = s := by ring
      have : -(s / 2) + s / 2 = 0 := by ring
      simp [*]
    linarith
  have hsq : (s * 𝒜        (s / 2)) ^ 2 ≤ (𝒜        s - 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  have heq : (s * 𝒜        (s / 2)) ^ 2 = s ^ 2 * 𝒜        s := by
    rw [mul_pow, sq (𝒜        (s / 2)), ← 𝒽           ]
    congr 1; congr 1; ring
  linarith

lemma Hfun_sub_bounds (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    (y * 𝒜        y / (𝒜        y - 1) ^ 2) * (y - x) ≤ Hfun y - Hfun x ∧
      Hfun y - Hfun x ≤ (x * 𝒜        x / (𝒜        x - 1) ^ 2) * (y - x) := by
  have hcont : ContinuousOn Hfun (Set.Icc x y) :=
    fun t ht => (hasDerivAt_Hfun t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope Hfun (fun t => t * 𝒜        t / (𝒜        t - 1) ^ 2) hxy hcont
    (fun t ht => hasDerivAt_Hfun t (lt_trans hx ht.1))
  rcases hmvt with ⟨c, ⟨hxc, hcy⟩, hslope⟩
  have h1 : y * 𝒜        y / (𝒜        y - 1) ^ 2 ≤ c * 𝒜        c / (𝒜        c - 1) ^ 2 :=
    Hfun_deriv_antitone (lt_trans hx hxc) (lt_trans hx hxy) (le_of_lt hcy)
  have h2 : c * 𝒜        c / (𝒜        c - 1) ^ 2 ≤ x * 𝒜        x / (𝒜        x - 1) ^ 2 :=
    Hfun_deriv_antitone hx (lt_trans hx hxc) (le_of_lt hxc)
  have hsub : Hfun y - Hfun x = (c * 𝒜        c / (𝒜        c - 1) ^ 2) * (y - x) := by
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hxy))] at hslope
    linarith
  rw [hsub]
  exact ⟨mul_le_mul_of_nonneg_right h1 (by linarith), mul_le_mul_of_nonneg_right h2 (by linarith)⟩

lemma sum_mul_exp_div_sq_le (M : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ a ∈ 𝒢          1 M, (a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 ≤
      (2 + 𝒞        (1 + 1 / s)) / s ^ 2 := by
  have hsum : ∑ a ∈ 𝒢          1 M,
      ((a : ℝ) * s * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2) * s ≤
      2 + 𝒞        (1 + 1 / s) := by
    cases M with
    | zero =>
      rw [𝓛                   (by omega), 𝓘               ]
      have : 0 ≤ 𝒞        (1 + 1 / s) := 𝒴               (by linarith [div_pos one_pos hs])
      linarith
    | succ M =>
      have hsplit : 𝒢          1 (M + 1) = insert 1 (𝒢          2 (M + 1)) := by
        ext x; simp only [𝒥             , 𝒳                ]; omega
      rw [hsplit, 𝒲                 (by simp)]
      have ha1 : ((1 : ℕ) * s * 𝒜        ((1 : ℕ) * s) / (𝒜        ((1 : ℕ) * s) - 1) ^ 2) * s ≤ 1 := by
        simp only [𝓿           , one_mul]
        have hpos : 0 < (𝒜        s - 1) ^ 2 := pow_pos (by linarith [𝒩                   s]) 2
        have heq : s * 𝒜        s / (𝒜        s - 1) ^ 2 * s = s ^ 2 * 𝒜        s / (𝒜        s - 1) ^ 2 := by ring
        rw [heq, div_le_one hpos]
        exact sq_mul_exp_le_exp_sub_one_sq s hs
      have htel : ∑ a ∈ 𝒢          2 (M + 1),
          (Hfun ((a : ℝ) * s) - Hfun (((a - 1 : ℕ) : ℝ) * s)) =
          Hfun (((M + 1 : ℕ) : ℝ) * s) - Hfun s := by
        clear ha1 hsplit
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show 𝒢          2 (M + 1 + 1) = insert (M + 2) (𝒢          2 (M + 1)) by
            ext x; simp only [𝒥             , 𝒳                ]; omega]
          rw [𝒲                 (by simp), ih]
          change Hfun (((M + 2 : ℕ) : ℝ) * s) - Hfun (((M + 1 : ℕ) : ℝ) * s) +
              (Hfun (((M + 1 : ℕ) : ℝ) * s) - Hfun s) =
            Hfun (((M + 2 : ℕ) : ℝ) * s) - Hfun s
          ring
      have h2 : ∑ a ∈ 𝒢          2 (M + 1),
          ((a : ℝ) * s * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2) * s ≤
          Hfun (((M + 1 : ℕ) : ℝ) * s) - Hfun s := by
        calc ∑ a ∈ 𝒢          2 (M + 1),
              ((a : ℝ) * s * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2) * s
            ≤ ∑ a ∈ 𝒢          2 (M + 1), (Hfun ((a : ℝ) * s) - Hfun (((a - 1 : ℕ) : ℝ) * s)) := by
              refine 𝒬                 (fun a ha => ?_)
              have ha2 : 2 ≤ a := (𝒥.mp              ha).1
              have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
                rw [𝓱            (by omega : 1 ≤ a), 𝓿           ]
              have hx : 0 < ((a - 1 : ℕ) : ℝ) * s := by
                have : (1 : ℝ) ≤ (a - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ a - 1)
                nlinarith
              have hxy : ((a - 1 : ℕ) : ℝ) * s < (a : ℝ) * s := by rw [hcast]; nlinarith
              have hb := (Hfun_sub_bounds (((a - 1 : ℕ) : ℝ) * s) ((a : ℝ) * s) hx hxy).1
              have hdiff : (a : ℝ) * s - ((a - 1 : ℕ) : ℝ) * s = s := by rw [hcast]; ring
              rw [hdiff] at hb
              exact hb
          _ = Hfun (((M + 1 : ℕ) : ℝ) * s) - Hfun s := htel
      have hHneg : Hfun (((M + 1 : ℕ) : ℝ) * s) < 0 := Hfun_neg _ (by positivity)
      have hnegH : -Hfun s ≤ 1 + 𝒞        (1 + 1 / s) := by
        dsimp [Hfun]
        have hs1 : s / (𝒜        s - 1) ≤ 1 := by
          rw [div_le_one (by linarith [𝒩                   s])]
          linarith [𝒩                   s]
        linarith [neg_log_one_sub_exp_neg_le s hs]
      linarith
  rw [le_div_iff₀ (pow_pos hs 2), 𝓌             ]
  have heq : ∑ a ∈ 𝒢          1 M,
      (a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 * s ^ 2 =
      ∑ a ∈ 𝒢          1 M,
        ((a : ℝ) * s * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2) * s :=
    𝒯                rfl (fun a _ => by ring)
  rw [heq]
  exact hsum

lemma sum_mul_exp_div_sq_ge (K : ℕ) (s : ℝ) (hs : 0 < s) :
    (𝒞        (1 / s) + 𝒞        (1 - 𝒜        (-((K + 1 : ℕ) : ℝ) * s)) - 1) / s ^ 2 ≤
      ∑ a ∈ 𝒢          1 K, (a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 := by
  have htel : ∑ a ∈ 𝒢          1 K,
      (Hfun (((a + 1 : ℕ) : ℝ) * s) - Hfun ((a : ℝ) * s)) =
      Hfun (((K + 1 : ℕ) : ℝ) * s) - Hfun s := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 𝒢          1 (K + 1) = insert (K + 1) (𝒢          1 K) by
        ext x; simp only [𝒥             , 𝒳                ]; omega]
      rw [𝒲                 (by simp), ih]
      ring
  have hsum : Hfun (((K + 1 : ℕ) : ℝ) * s) - Hfun s ≤
      ∑ a ∈ 𝒢          1 K,
        ((a : ℝ) * s * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2) * s := by
    rw [← htel]
    refine 𝒬                 (fun a ha => ?_)
    have ha1 : 1 ≤ a := (𝒥.mp              ha).1
    have hx : 0 < (a : ℝ) * s := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      nlinarith
    have hxy : (a : ℝ) * s < ((a + 1 : ℕ) : ℝ) * s := by push_cast; nlinarith
    have hb := (Hfun_sub_bounds ((a : ℝ) * s) (((a + 1 : ℕ) : ℝ) * s) hx hxy).2
    have hdiff : ((a + 1 : ℕ) : ℝ) * s - (a : ℝ) * s = s := by push_cast; ring
    rw [hdiff] at hb
    exact hb
  have hlb : 𝒞        (1 / s) + 𝒞        (1 - 𝒜        (-((K + 1 : ℕ) : ℝ) * s)) - 1 ≤
      Hfun (((K + 1 : ℕ) : ℝ) * s) - Hfun s := by
    dsimp [Hfun]
    have h1 : 0 ≤ s / (𝒜        s - 1) := div_nonneg (le_of_lt hs) (by linarith [𝒩                   s])
    have h2 : (((K + 1 : ℕ) : ℝ) * s) / (𝒜        (((K + 1 : ℕ) : ℝ) * s) - 1) ≤ 1 := by
      have hpos : 0 < ((K + 1 : ℕ) : ℝ) * s := by positivity
      rw [div_le_one (by linarith [𝒩                   (((K + 1 : ℕ) : ℝ) * s)])]
      linarith [𝒩                   (((K + 1 : ℕ) : ℝ) * s)]
    rw [neg_mul]
    linarith [neg_log_one_sub_exp_neg_ge s hs]
  rw [div_le_iff₀ (pow_pos hs 2), 𝓌             ]
  have heq : ∑ a ∈ 𝒢          1 K,
      (a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 * s ^ 2 =
      ∑ a ∈ 𝒢          1 K,
        ((a : ℝ) * s * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2) * s :=
    𝒯                rfl (fun a _ => by ring)
  rw [heq]
  exact le_trans hlb hsum

/-- Auxiliary function `Jfun(x) = 2 * Hfun(x) - x^2 e^x / (e^x - 1)^2`
with `Jfun'(x) = x^2 e^x (e^x + 1) / (e^x - 1)^3`. -/
noncomputable def Jfun (x : ℝ) : ℝ :=
  2 * Hfun x - x ^ 2 * 𝒜        x / (𝒜        x - 1) ^ 2

lemma hasDerivAt_Jfun (x : ℝ) (hx : 0 < x) :
    HasDerivAt Jfun (x ^ 2 * 𝒜        x * (𝒜        x + 1) / (𝒜        x - 1) ^ 3) x := by
  have hexp1 : 0 < 𝒜        x - 1 := by linarith [𝒩                   x]
  have hne : 𝒜        x - 1 ≠ 0 := ne_of_gt hexp1
  have hH := (hasDerivAt_Hfun x hx).const_mul 2
  have hnum : HasDerivAt (fun t => t ^ 2 * 𝒜        t) ((2 * x + x ^ 2) * 𝒜        x) x := by
    have h := (hasDerivAt_pow 2 x).mul (𝒪                   x)
    have heq : (2 : ℕ) * x ^ (2 - 1) * 𝒜        x + x ^ 2 * 𝒜        x =
        (2 * x + x ^ 2) * 𝒜        x := by norm_num; ring
    rwa [heq] at h
  have hden : HasDerivAt (fun t => (𝒜        t - 1) ^ 2) (2 * (𝒜        x - 1) * 𝒜        x) x := by
    have h := ((𝒪                   x).sub_const 1).pow 2
    have heq : (2 : ℕ) * (𝒜        x - 1) ^ (2 - 1) * 𝒜        x =
        2 * (𝒜        x - 1) * 𝒜        x := by norm_num
    rwa [heq] at h
  have hq := hnum.fun_div hden (pow_ne_zero 2 hne)
  have hall := hH.fun_sub hq
  have heq : 2 * (x * 𝒜        x / (𝒜        x - 1) ^ 2) -
      ((2 * x + x ^ 2) * 𝒜        x * (𝒜        x - 1) ^ 2 -
        x ^ 2 * 𝒜        x * (2 * (𝒜        x - 1) * 𝒜        x)) / ((𝒜        x - 1) ^ 2) ^ 2 =
      x ^ 2 * 𝒜        x * (𝒜        x + 1) / (𝒜        x - 1) ^ 3 := by
    field_simp [hne]; ring
  rw [heq] at hall
  exact hall

lemma Jfun_deriv_num_nonpos (x : ℝ) (hx : 0 ≤ x) :
    2 * (𝒜        x ^ 2 - 1) - x * (𝒜        x ^ 2 + 4 * 𝒜        x + 1) ≤ 0 := by
  let φ : ℝ → ℝ := fun t => 2 * (𝒜        t - 𝒜        (-t)) - t * (𝒜        t + 4 + 𝒜        (-t))
  let ψ : ℝ → ℝ := fun t => (𝒜        t + 𝒜        (-t) - 4) - t * (𝒜        t - 𝒜        (-t))
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (-t * (𝒜        t + 𝒜        (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun s => 𝒜        s + 𝒜        (-s) - 4) (𝒜        t - 𝒜        (-t)) t := by
      have h := ((𝒪                   t).fun_add ((hasDerivAt_neg t).exp)).sub_const 4
      have heq : 𝒜        t + 𝒜        (-t) * (-1) = 𝒜        t - 𝒜        (-t) := by ring
      rwa [heq] at h
    have h2 : HasDerivAt (fun s => s * (𝒜        s - 𝒜        (-s)))
        ((𝒜        t - 𝒜        (-t)) + t * (𝒜        t + 𝒜        (-t))) t := by
      have h := (hasDerivAt_id' t).fun_mul ((𝒪                   t).fun_sub ((hasDerivAt_neg t).exp))
      have heq : 1 * (𝒜        t - 𝒜        (-t)) + t * (𝒜        t - 𝒜        (-t) * (-1)) =
          (𝒜        t - 𝒜        (-t)) + t * (𝒜        t + 𝒜        (-t)) := by ring
      rwa [heq] at h
    have hsub := h1.fun_sub h2
    have heq : (𝒜        t - 𝒜        (-t)) -
        ((𝒜        t - 𝒜        (-t)) + t * (𝒜        t + 𝒜        (-t))) =
        -t * (𝒜        t + 𝒜        (-t)) := by ring
    rwa [heq] at hsub
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * (𝒜        s - 𝒜        (-s)))
        (2 * (𝒜        t + 𝒜        (-t))) t := by
      have h := ((𝒪                   t).fun_sub ((hasDerivAt_neg t).exp)).const_mul 2
      have heq : 2 * (𝒜        t - 𝒜        (-t) * (-1)) = 2 * (𝒜        t + 𝒜        (-t)) := by ring
      rwa [heq] at h
    have h2 : HasDerivAt (fun s => s * (𝒜        s + 4 + 𝒜        (-s)))
        ((𝒜        t + 4 + 𝒜        (-t)) + t * (𝒜        t - 𝒜        (-t))) t := by
      have h := (hasDerivAt_id' t).fun_mul
        (((𝒪                   t).add_const 4).fun_add ((hasDerivAt_neg t).exp))
      have heq : 1 * (𝒜        t + 4 + 𝒜        (-t)) + t * (𝒜        t + 𝒜        (-t) * (-1)) =
          (𝒜        t + 4 + 𝒜        (-t)) + t * (𝒜        t - 𝒜        (-t)) := by ring
      rwa [heq] at h
    have hsub := h1.fun_sub h2
    have heq : 2 * (𝒜        t + 𝒜        (-t)) -
        ((𝒜        t + 4 + 𝒜        (-t)) + t * (𝒜        t - 𝒜        (-t))) = ψ t := by
      dsimp [ψ]; ring
    rwa [heq] at hsub
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t _; exact (hψ_deriv t).continuousAt.continuousWithinAt
    · intro t _; exact (hψ_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hψ_deriv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      nlinarith [𝒱            t, 𝒱            (-t)]
  have hψ_nonpos : ∀ t : ℝ, 0 ≤ t → ψ t ≤ 0 := by
    intro t ht
    have h0 : ψ 0 = -2 := by dsimp [ψ]; norm_num
    have := hψ_anti (𝓴.mpr           le_rfl) ht ht
    linarith
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t _; exact (hφ_deriv t).continuousAt.continuousWithinAt
    · intro t _; exact (hφ_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hφ_deriv t).deriv]
      exact hψ_nonpos t (le_of_lt (by simpa using ht))
  have hφ_le : φ x ≤ 0 := by
    have h0 : φ 0 = 0 := by dsimp [φ]; norm_num
    have := hφ_anti (𝓴.mpr           le_rfl) hx hx
    linarith
  have heq : 2 * (𝒜        x ^ 2 - 1) - x * (𝒜        x ^ 2 + 4 * 𝒜        x + 1) =
      𝒜        x * φ x := by
    dsimp [φ]
    have hmul : 𝒜        x * 𝒜        (-x) = 1 := by
      rw [← 𝒽           , add_neg_cancel, 𝓉            ]
    nlinarith [sq (𝒜        x)]
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (𝒱            x)) hφ_le

lemma Jfun_deriv_antitone :
    AntitoneOn (fun x => x ^ 2 * 𝒜        x * (𝒜        x + 1) / (𝒜        x - 1) ^ 3) (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    have hpos : 0 < 𝒜        x - 1 := by linarith [𝒩                   x, 𝔮.mp           hx]
    exact ((((continuousAt_id.pow 2).mul 𝓁.continuousAt                  ).mul
      (𝓁.continuousAt.add                   continuousAt_const)).div
      ((𝓁.continuousAt.sub                   continuousAt_const).pow 3)
      (pow_ne_zero 3 (ne_of_gt hpos))).continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hpos : 0 < 𝒜        x - 1 := by linarith [𝒩                   x]
    exact ((((hasDerivAt_pow 2 x).mul (𝒪                   x)).mul
      ((𝒪                   x).add_const 1)).div
      (((𝒪                   x).sub_const 1).pow 3)
      (pow_ne_zero 3 (ne_of_gt hpos))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hpos : 0 < 𝒜        x - 1 := by linarith [𝒩                   x]
    have hnum : HasDerivAt (fun t => t ^ 2 * 𝒜        t * (𝒜        t + 1))
        ((2 * x * 𝒜        x + x ^ 2 * 𝒜        x) * (𝒜        x + 1) +
          x ^ 2 * 𝒜        x * 𝒜        x) x := by
      have h := ((hasDerivAt_pow 2 x).fun_mul (𝒪                   x)).fun_mul
        ((𝒪                   x).add_const 1)
      have heq : ((2 : ℕ) * x ^ (2 - 1) * 𝒜        x + x ^ 2 * 𝒜        x) * (𝒜        x + 1) +
          x ^ 2 * 𝒜        x * 𝒜        x =
          (2 * x * 𝒜        x + x ^ 2 * 𝒜        x) * (𝒜        x + 1) +
            x ^ 2 * 𝒜        x * 𝒜        x := by norm_num
      rwa [heq] at h
    have hden : HasDerivAt (fun t => (𝒜        t - 1) ^ 3)
        (3 * (𝒜        x - 1) ^ 2 * 𝒜        x) x := by
      have h := ((𝒪                   x).sub_const 1).pow 3
      have heq : (3 : ℕ) * (𝒜        x - 1) ^ (3 - 1) * 𝒜        x =
          3 * (𝒜        x - 1) ^ 2 * 𝒜        x := by norm_num
      rwa [heq] at h
    have hd := hnum.fun_div hden (pow_ne_zero 3 (ne_of_gt hpos))
    rw [hd.deriv]
    have hfac : ((2 * x * 𝒜        x + x ^ 2 * 𝒜        x) * (𝒜        x + 1) +
          x ^ 2 * 𝒜        x * 𝒜        x) * (𝒜        x - 1) ^ 3 -
        x ^ 2 * 𝒜        x * (𝒜        x + 1) * (3 * (𝒜        x - 1) ^ 2 * 𝒜        x) =
        x * 𝒜        x * (𝒜        x - 1) ^ 2 *
          (2 * (𝒜        x ^ 2 - 1) - x * (𝒜        x ^ 2 + 4 * 𝒜        x + 1)) := by ring
    rw [hfac]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Jfun_deriv_num_nonpos x (le_of_lt hx0))
    · positivity

lemma Jfun_neg (x : ℝ) (hx : 0 < x) : Jfun x < 0 := by
  dsimp [Jfun]
  have h1 := Hfun_neg x hx
  have h2 : 0 < x ^ 2 * 𝒜        x / (𝒜        x - 1) ^ 2 := by
    have : 0 < 𝒜        x - 1 := by linarith [𝒩                   x]
    positivity
  linarith

lemma s_mul_Jfun_deriv_le (s : ℝ) (hs : 0 < s) :
    (s ^ 2 * 𝒜        s * (𝒜        s + 1) / (𝒜        s - 1) ^ 3) * s ≤ 96 := by
  have hexp1 : 0 < 𝒜        s - 1 := by linarith [𝒩                   s]
  rw [show s ^ 2 * 𝒜        s * (𝒜        s + 1) / (𝒜        s - 1) ^ 3 * s =
      s ^ 3 * 𝒜        s * (𝒜        s + 1) / (𝒜        s - 1) ^ 3 by ring]
  rw [div_le_iff₀ (pow_pos hexp1 3)]
  by_cases hs1 : s ≤ 1
  · have he : 𝒜        s ≤ 3 := by
      have h1 : 𝒜        s ≤ 𝒜        1 := 𝓜.mpr               hs1
      linarith [𝓹                 ]
    have hge : s ^ 3 ≤ (𝒜        s - 1) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hs) (by linarith [𝒩                   s]) 3
    have hprod : 𝒜        s * (𝒜        s + 1) ≤ 12 := by nlinarith [𝒱            s]
    nlinarith [pow_nonneg (le_of_lt hs) 3]
  · push Not at hs1
    have he2 : 2 ≤ 𝒜        s := by
      have h1 : 𝒜        1 ≤ 𝒜        s := 𝓜.mpr               (le_of_lt hs1)
      linarith [𝕛                 ]
    have hsub : 𝒜        s / 2 ≤ 𝒜        s - 1 := by linarith
    have hcube : 𝒜        s ^ 3 / 8 ≤ (𝒜        s - 1) ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) hsub 3
      linarith [show (𝒜        s / 2) ^ 3 = 𝒜        s ^ 3 / 8 by ring]
    have hser : s ^ 3 / 6 ≤ 𝒜        s := by
      have hsum := 𝓦                         (le_of_lt hs) 4
      simp [𝓊                    , 𝔑            ] at hsum
      nlinarith [pow_nonneg (le_of_lt hs) 2]
    have hprod : s ^ 3 * 𝒜        s * (𝒜        s + 1) ≤ 12 * 𝒜        s ^ 3 := by
      have h1 : 𝒜        s + 1 ≤ 2 * 𝒜        s := by linarith
      have h2 : s ^ 3 ≤ 6 * 𝒜        s := by linarith
      nlinarith [𝒱            s, sq_nonneg (𝒜        s)]
    linarith

lemma Jfun_sub_bounds (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    (y ^ 2 * 𝒜        y * (𝒜        y + 1) / (𝒜        y - 1) ^ 3) * (y - x) ≤ Jfun y - Jfun x ∧
      Jfun y - Jfun x ≤ (x ^ 2 * 𝒜        x * (𝒜        x + 1) / (𝒜        x - 1) ^ 3) * (y - x) := by
  have hcont : ContinuousOn Jfun (Set.Icc x y) :=
    fun t ht => (hasDerivAt_Jfun t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope Jfun
    (fun t => t ^ 2 * 𝒜        t * (𝒜        t + 1) / (𝒜        t - 1) ^ 3) hxy hcont
    (fun t ht => hasDerivAt_Jfun t (lt_trans hx ht.1))
  rcases hmvt with ⟨c, ⟨hxc, hcy⟩, hslope⟩
  have h1 := Jfun_deriv_antitone (lt_trans hx hxc) (lt_trans hx hxy) (le_of_lt hcy)
  have h2 := Jfun_deriv_antitone hx (lt_trans hx hxc) (le_of_lt hxc)
  have hsub : Jfun y - Jfun x =
      (c ^ 2 * 𝒜        c * (𝒜        c + 1) / (𝒜        c - 1) ^ 3) * (y - x) := by
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hxy))] at hslope
    linarith
  rw [hsub]
  exact ⟨mul_le_mul_of_nonneg_right h1 (by linarith), mul_le_mul_of_nonneg_right h2 (by linarith)⟩

lemma sum_sq_mul_exp_div_cube_le (M : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ a ∈ 𝒢          1 M,
        (a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
          (𝒜        ((a : ℝ) * s) - 1) ^ 3 ≤
      (99 + 2 * 𝒞        (1 + 1 / s)) / s ^ 3 := by
  have hsum : ∑ a ∈ 𝒢          1 M,
      (((a : ℝ) * s) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
        (𝒜        ((a : ℝ) * s) - 1) ^ 3) * s ≤
      99 + 2 * 𝒞        (1 + 1 / s) := by
    cases M with
    | zero =>
      rw [𝓛                   (by omega), 𝓘               ]
      have : 0 ≤ 𝒞        (1 + 1 / s) := 𝒴               (by linarith [div_pos one_pos hs])
      linarith
    | succ M =>
      have hsplit : 𝒢          1 (M + 1) = insert 1 (𝒢          2 (M + 1)) := by
        ext x; simp only [𝒥             , 𝒳                ]; omega
      rw [hsplit, 𝒲                 (by simp)]
      have ha1 : ((((1 : ℕ) : ℝ) * s) ^ 2 * 𝒜        (((1 : ℕ) : ℝ) * s) *
          (𝒜        (((1 : ℕ) : ℝ) * s) + 1) / (𝒜        (((1 : ℕ) : ℝ) * s) - 1) ^ 3) * s ≤ 96 := by
        simp only [𝓿           , one_mul]
        exact s_mul_Jfun_deriv_le s hs
      have htel : ∑ a ∈ 𝒢          2 (M + 1),
          (Jfun ((a : ℝ) * s) - Jfun (((a - 1 : ℕ) : ℝ) * s)) =
          Jfun (((M + 1 : ℕ) : ℝ) * s) - Jfun s := by
        clear ha1 hsplit
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show 𝒢          2 (M + 1 + 1) = insert (M + 2) (𝒢          2 (M + 1)) by
            ext x; simp only [𝒥             , 𝒳                ]; omega]
          rw [𝒲                 (by simp), ih]
          change Jfun (((M + 2 : ℕ) : ℝ) * s) - Jfun (((M + 1 : ℕ) : ℝ) * s) +
              (Jfun (((M + 1 : ℕ) : ℝ) * s) - Jfun s) =
            Jfun (((M + 2 : ℕ) : ℝ) * s) - Jfun s
          ring
      have h2 : ∑ a ∈ 𝒢          2 (M + 1),
          (((a : ℝ) * s) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
            (𝒜        ((a : ℝ) * s) - 1) ^ 3) * s ≤
          Jfun (((M + 1 : ℕ) : ℝ) * s) - Jfun s := by
        calc _ ≤ ∑ a ∈ 𝒢          2 (M + 1), (Jfun ((a : ℝ) * s) - Jfun (((a - 1 : ℕ) : ℝ) * s)) := by
              refine 𝒬                 (fun a ha => ?_)
              have ha2 : 2 ≤ a := (𝒥.mp              ha).1
              have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
                rw [𝓱            (by omega : 1 ≤ a), 𝓿           ]
              have hx : 0 < ((a - 1 : ℕ) : ℝ) * s := by
                have : (1 : ℝ) ≤ (a - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ a - 1)
                nlinarith
              have hxy : ((a - 1 : ℕ) : ℝ) * s < (a : ℝ) * s := by rw [hcast]; nlinarith
              have hb := (Jfun_sub_bounds (((a - 1 : ℕ) : ℝ) * s) ((a : ℝ) * s) hx hxy).1
              have hdiff : (a : ℝ) * s - ((a - 1 : ℕ) : ℝ) * s = s := by rw [hcast]; ring
              rw [hdiff] at hb
              exact hb
          _ = Jfun (((M + 1 : ℕ) : ℝ) * s) - Jfun s := htel
      have hJneg : Jfun (((M + 1 : ℕ) : ℝ) * s) < 0 := Jfun_neg _ (by positivity)
      have hnegJ : -Jfun s ≤ 3 + 2 * 𝒞        (1 + 1 / s) := by
        dsimp [Jfun, Hfun]
        have hs1 : s / (𝒜        s - 1) ≤ 1 := by
          rw [div_le_one (by linarith [𝒩                   s])]
          linarith [𝒩                   s]
        have hs2 : s ^ 2 * 𝒜        s / (𝒜        s - 1) ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos (by linarith [𝒩                   s]) 2)]
          exact sq_mul_exp_le_exp_sub_one_sq s hs
        linarith [neg_log_one_sub_exp_neg_le s hs]
      linarith
  rw [le_div_iff₀ (pow_pos hs 3), 𝓌             ]
  have heq : ∑ a ∈ 𝒢          1 M,
      (a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
        (𝒜        ((a : ℝ) * s) - 1) ^ 3 * s ^ 3 =
      ∑ a ∈ 𝒢          1 M,
        (((a : ℝ) * s) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
          (𝒜        ((a : ℝ) * s) - 1) ^ 3) * s :=
    𝒯                rfl (fun a _ => by ring)
  rw [heq]
  exact hsum

lemma sum_sq_mul_exp_div_cube_ge (K : ℕ) (s : ℝ) (hs : 0 < s) :
    (2 * 𝒞        (1 / s) + 2 * 𝒞        (1 - 𝒜        (-((K + 1 : ℕ) : ℝ) * s)) - 3) / s ^ 3 ≤
      ∑ a ∈ 𝒢          1 K,
        (a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
          (𝒜        ((a : ℝ) * s) - 1) ^ 3 := by
  have htel : ∑ a ∈ 𝒢          1 K,
      (Jfun (((a + 1 : ℕ) : ℝ) * s) - Jfun ((a : ℝ) * s)) =
      Jfun (((K + 1 : ℕ) : ℝ) * s) - Jfun s := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 𝒢          1 (K + 1) = insert (K + 1) (𝒢          1 K) by
        ext x; simp only [𝒥             , 𝒳                ]; omega]
      rw [𝒲                 (by simp), ih]
      ring
  have hsum : Jfun (((K + 1 : ℕ) : ℝ) * s) - Jfun s ≤
      ∑ a ∈ 𝒢          1 K,
        (((a : ℝ) * s) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
          (𝒜        ((a : ℝ) * s) - 1) ^ 3) * s := by
    rw [← htel]
    refine 𝒬                 (fun a ha => ?_)
    have ha1 : 1 ≤ a := (𝒥.mp              ha).1
    have hx : 0 < (a : ℝ) * s := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      nlinarith
    have hxy : (a : ℝ) * s < ((a + 1 : ℕ) : ℝ) * s := by push_cast; nlinarith
    have hb := (Jfun_sub_bounds ((a : ℝ) * s) (((a + 1 : ℕ) : ℝ) * s) hx hxy).2
    have hdiff : ((a + 1 : ℕ) : ℝ) * s - (a : ℝ) * s = s := by push_cast; ring
    rw [hdiff] at hb
    exact hb
  have hlb : 2 * 𝒞        (1 / s) + 2 * 𝒞        (1 - 𝒜        (-((K + 1 : ℕ) : ℝ) * s)) - 3 ≤
      Jfun (((K + 1 : ℕ) : ℝ) * s) - Jfun s := by
    dsimp [Jfun, Hfun]
    set y := ((K + 1 : ℕ) : ℝ) * s
    have hy : 0 < y := by positivity
    have h1 : 0 ≤ s / (𝒜        s - 1) := div_nonneg (le_of_lt hs) (by linarith [𝒩                   s])
    have h2 : y / (𝒜        y - 1) ≤ 1 := by
      rw [div_le_one (by linarith [𝒩                   y])]
      linarith [𝒩                   y]
    have h3 : 0 ≤ s ^ 2 * 𝒜        s / (𝒜        s - 1) ^ 2 := by
      have : 0 < 𝒜        s - 1 := by linarith [𝒩                   s]
      positivity
    have h4 : y ^ 2 * 𝒜        y / (𝒜        y - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos (by linarith [𝒩                   y]) 2)]
      exact sq_mul_exp_le_exp_sub_one_sq y hy
    have hneg_y : -y = -((K + 1 : ℕ) : ℝ) * s := by dsimp [y]; ring
    rw [hneg_y]
    linarith [neg_log_one_sub_exp_neg_ge s hs]
  rw [div_le_iff₀ (pow_pos hs 3), 𝓌             ]
  have heq : ∑ a ∈ 𝒢          1 K,
      (a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
        (𝒜        ((a : ℝ) * s) - 1) ^ 3 * s ^ 3 =
      ∑ a ∈ 𝒢          1 K,
        (((a : ℝ) * s) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
          (𝒜        ((a : ℝ) * s) - 1) ^ 3) * s :=
    𝒯                rfl (fun a _ => by ring)
  rw [heq]
  exact le_trans hlb hsum

lemma sum_divisors_eq_hyperbola (N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ 𝒢          1 N, ((𝒦            m).card : ℝ) * f m =
      ∑ a ∈ 𝒢          1 N, ∑ b ∈ 𝒢          1 (N / a), f (a * b) := by
  have h1 : ∀ m ∈ 𝒢          1 N,
      ((𝒦            m).card : ℝ) * f m = ∑ _a ∈ 𝒦            m, f m := by
    intro m _; rw [𝓍               , nsmul_eq_mul]
  rw [𝒯                rfl h1, 𝔟                , 𝔟                ]
  refine 𝕁              (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, a⟩ hp
    simp only [𝓙               , 𝒥             , 𝒿               ] at hp ⊢
    rcases hp with ⟨⟨hm1, hmN⟩, ⟨ham, hm0⟩⟩
    have ha1 : 1 ≤ a := 𝓲                     ham (by omega)
    have haN : a ≤ N := le_trans (𝓩             (by omega) ham) hmN
    have hb1 : 1 ≤ m / a := 𝔱           (𝓩             (by omega) ham) ha1
    have hbN : m / a ≤ N / a := Nat.div_le_div_right hmN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨m1, a1⟩ hp1 ⟨m2, a2⟩ hp2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hdiv⟩
    simp only [𝓙               , 𝒥             , 𝒿               ] at hp1 hp2
    have hm1 : a1 * (m1 / a1) = m1 := 𝓣                   hp1.2.1
    have hm2 : a1 * (m2 / a1) = m2 := 𝓣                   hp2.2.1
    have hmeq : m1 = m2 := by rw [← hm1, ← hm2, hdiv]
    subst hmeq; rfl
  · intro ⟨a, b⟩ hp
    simp only [𝓙               , 𝒥             ] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := 𝔰           ha1 hb1
    have habN : a * b ≤ N := le_trans (𝓢                   a hbN) (𝔎              N a)
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [𝓙               , 𝒥             , 𝒿               ]
      exact ⟨⟨hab1, habN⟩, dvd_mul_right a b, by omega⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨trivial, 𝔗                       b ha1⟩
  · intro ⟨m, a⟩ hp
    simp only [𝓙               , 𝒥             , 𝒿               ] at hp
    rw [𝓣                   hp.2.1]

lemma weighted_geom_sum_Icc (q : ℝ) (hq : q ≠ 1) (B : ℕ) :
    ∑ b ∈ 𝒢          1 B, (b : ℝ) * q ^ b =
      q * (1 - q ^ B - (B : ℝ) * (1 - q) * q ^ B) / (1 - q) ^ 2 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show 𝒢          1 (B + 1) = insert (B + 1) (𝒢          1 B) by
      ext x; simp only [𝒥             , 𝒳                ]; omega]
    rw [𝒲                 (by simp), ih]
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    field_simp [hne]
    push_cast
    rw [pow_succ]
    ring

lemma sq_weighted_geom_sum_Icc (q : ℝ) (hq : q ≠ 1) (B : ℕ) :
    ∑ b ∈ 𝒢          1 B, (b : ℝ) ^ 2 * q ^ b =
      (q * (1 + q) - q ^ (B + 1) *
        (((B : ℝ) + 1) ^ 2 * (1 - q) ^ 2 + 2 * ((B : ℝ) + 1) * q * (1 - q) + q * (1 + q))) /
        (1 - q) ^ 3 := by
  induction B with
  | zero =>
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    simp only [𝓛                   (by omega : ¬ (1 ≤ 0)), 𝓘               ]
    field_simp [hne]
    ring
  | succ B ih =>
    rw [show 𝒢          1 (B + 1) = insert (B + 1) (𝒢          1 B) by
      ext x; simp only [𝒥             , 𝒳                ]; omega]
    rw [𝒲                 (by simp), ih]
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    field_simp [hne]
    push_cast
    rw [pow_succ q (B + 1), pow_succ q B]
    ring

lemma sum_mul_divisors_exp_le (M : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ m ∈ 𝒢          1 M, (m : ℝ) * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s) ≤
      (2 + 𝒞        (1 + 1 / s)) / s ^ 2 := by
  have hrew : ∑ m ∈ 𝒢          1 M, (m : ℝ) * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s) =
      ∑ m ∈ 𝒢          1 M, ((𝒦            m).card : ℝ) * ((m : ℝ) * 𝒜        (-(m : ℝ) * s)) :=
    𝒯                rfl (fun _ _ => by ring)
  rw [hrew, sum_divisors_eq_hyperbola]
  have h1 : ∀ a ∈ 𝒢          1 M,
      ∑ b ∈ 𝒢          1 (M / a), ((a * b : ℕ) : ℝ) * 𝒜        (-((a * b : ℕ) : ℝ) * s) ≤
        (a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (𝒥.mp              ha).1
    set q := 𝒜        (-((a : ℝ) * s))
    have hq0 : 0 < q := 𝒱            _
    have hq1 : q < 1 := 𝒸.mpr                   (by nlinarith)
    have hterm : ∀ b : ℕ,
        ((a * b : ℕ) : ℝ) * 𝒜        (-((a * b : ℕ) : ℝ) * s) = (a : ℝ) * ((b : ℝ) * q ^ b) := by
      intro b; dsimp [q]; rw [← 𝒹               ]; push_cast
      rw [show (b : ℝ) * -((a : ℝ) * s) = -((a : ℝ) * (b : ℝ)) * s by ring]; ring
    simp_rw [hterm, ← 𝒾             ]
    rw [weighted_geom_sum_Icc q (ne_of_lt hq1)]
    have hnum : 1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a) ≤ 1 := by
      have h1 : 0 ≤ q ^ (M / a) := pow_nonneg (le_of_lt hq0) _
      have h2 : 0 ≤ ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a) := by positivity
      linarith
    have hle : q * (1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)) / (1 - q) ^ 2 ≤
        q / (1 - q) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have heq : q / (1 - q) ^ 2 = 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 := by
      have hne1 : 1 - q ≠ 0 := by linarith
      have hne2 : 𝒜        ((a : ℝ) * s) - 1 ≠ 0 := by
        have : 1 < 𝒜        ((a : ℝ) * s) := 𝔞.mpr                   (by nlinarith)
        linarith
      have hmul : q * (𝒜        ((a : ℝ) * s) - 1) = 1 - q := by
        dsimp [q]; rw [mul_sub, ← 𝒽           , neg_add_cancel, 𝓉            , mul_one]
      have hmul2 : q * 𝒜        ((a : ℝ) * s) = 1 := by
        dsimp [q]; rw [← 𝒽           , neg_add_cancel, 𝓉            ]
      field_simp [hne1, hne2]
      calc q * (𝒜        ((a : ℝ) * s) - 1) ^ 2
          = (q * 𝒜        ((a : ℝ) * s)) * q * (𝒜        ((a : ℝ) * s) - 1) ^ 2 := by rw [hmul2, one_mul]
        _ = 𝒜        ((a : ℝ) * s) * (q * (𝒜        ((a : ℝ) * s) - 1)) ^ 2 := by ring
        _ = 𝒜        ((a : ℝ) * s) * (1 - q) ^ 2 := by rw [hmul]
        _ = (1 - q) ^ 2 * 𝒜        ((a : ℝ) * s) := by ring
    calc (a : ℝ) * (q * (1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)) / (1 - q) ^ 2)
        ≤ (a : ℝ) * (q / (1 - q) ^ 2) := mul_le_mul_of_nonneg_left hle (by linarith)
      _ = (a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 := by rw [heq]; ring
  exact le_trans (𝒬                 h1) (sum_mul_exp_div_sq_le M s hs)

lemma sum_mul_divisors_exp_ge (M : ℕ) (_hM : 2 ≤ M) (s : ℝ) (hs : 0 < s) (hMs : 12 ≤ (M : ℝ) * s) :
    (1 - 6 / ((M : ℝ) * s)) *
        ((𝒞        (1 / s) + 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * s)) - 1) / s ^ 2) ≤
      ∑ m ∈ 𝒢          1 M, (m : ℝ) * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s) := by
  have hrew : ∑ m ∈ 𝒢          1 M, (m : ℝ) * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s) =
      ∑ m ∈ 𝒢          1 M, ((𝒦            m).card : ℝ) * ((m : ℝ) * 𝒜        (-(m : ℝ) * s)) :=
    𝒯                rfl (fun _ _ => by ring)
  rw [hrew, sum_divisors_eq_hyperbola]
  set K := M / 2
  have hsub : 𝒢          1 K ⊆ 𝒢          1 M := 𝔂                           (𝔅               M 2)
  have h1 : ∑ a ∈ 𝒢          1 K, ∑ b ∈ 𝒢          1 (M / a),
        ((a * b : ℕ) : ℝ) * 𝒜        (-((a * b : ℕ) : ℝ) * s) ≤
      ∑ a ∈ 𝒢          1 M, ∑ b ∈ 𝒢          1 (M / a),
        ((a * b : ℕ) : ℝ) * 𝒜        (-((a * b : ℕ) : ℝ) * s) :=
    𝓳                                     hsub
      (fun _ _ _ => 𝓓                 (fun _ _ => by positivity))
  have h2 : ∀ a ∈ 𝒢          1 K,
      (1 - 6 / ((M : ℝ) * s)) *
          ((a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2) ≤
        ∑ b ∈ 𝒢          1 (M / a), ((a * b : ℕ) : ℝ) * 𝒜        (-((a * b : ℕ) : ℝ) * s) := by
    intro a ha
    have ha1 : 1 ≤ a := (𝒥.mp              ha).1
    have haK : a ≤ K := (𝒥.mp              ha).2
    have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    set q := 𝒜        (-((a : ℝ) * s))
    have hq0 : 0 < q := 𝒱            _
    have hq1 : q < 1 := 𝒸.mpr                   (by nlinarith)
    have hterm : ∀ b : ℕ,
        ((a * b : ℕ) : ℝ) * 𝒜        (-((a * b : ℕ) : ℝ) * s) = (a : ℝ) * ((b : ℝ) * q ^ b) := by
      intro b; dsimp [q]; rw [← 𝒹               ]; push_cast
      rw [show (b : ℝ) * -((a : ℝ) * s) = -((a : ℝ) * (b : ℝ)) * s by ring]; ring
    simp_rw [hterm, ← 𝒾             ]
    rw [weighted_geom_sum_Icc q (ne_of_lt hq1)]
    have heq : q / (1 - q) ^ 2 = 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 := by
      have hne1 : 1 - q ≠ 0 := by linarith
      have hne2 : 𝒜        ((a : ℝ) * s) - 1 ≠ 0 := by
        have : 1 < 𝒜        ((a : ℝ) * s) := 𝔞.mpr                   (by nlinarith)
        linarith
      have hmul : q * (𝒜        ((a : ℝ) * s) - 1) = 1 - q := by
        dsimp [q]; rw [mul_sub, ← 𝒽           , neg_add_cancel, 𝓉            , mul_one]
      have hmul2 : q * 𝒜        ((a : ℝ) * s) = 1 := by
        dsimp [q]; rw [← 𝒽           , neg_add_cancel, 𝓉            ]
      field_simp [hne1, hne2]
      calc q * (𝒜        ((a : ℝ) * s) - 1) ^ 2
          = (q * 𝒜        ((a : ℝ) * s)) * q * (𝒜        ((a : ℝ) * s) - 1) ^ 2 := by rw [hmul2, one_mul]
        _ = 𝒜        ((a : ℝ) * s) * (q * (𝒜        ((a : ℝ) * s) - 1)) ^ 2 := by ring
        _ = 𝒜        ((a : ℝ) * s) * (1 - q) ^ 2 := by rw [hmul]
        _ = (1 - q) ^ 2 * 𝒜        ((a : ℝ) * s) := by ring
    set u := ((a * (M / a) : ℕ) : ℝ) * s
    have hu_ge : (M : ℝ) * s / 2 ≤ u := by
      have hnat : M ≤ 2 * (a * (M / a)) := by
        have hdm := 𝔇               M a
        have hmod : M % a < a := 𝔤          M ha1
        have h2a : 2 * a ≤ M := by omega
        omega
      have : (M : ℝ) ≤ 2 * ((a * (M / a) : ℕ) : ℝ) := by exact_mod_cast hnat
      dsimp [u]; nlinarith
    have hu_pos : 0 < u := by linarith
    have hqB_eq : q ^ (M / a) = 𝒜        (-u) := by
      dsimp [q, u]; rw [← 𝒹               ]; congr 1; push_cast; ring
    have hexp1 : 𝒜        (-u) ≤ 1 / u := by
      rw [𝓭           , one_div]
      exact inv_anti₀ hu_pos (by linarith [𝒩                   u])
    have hexp2 : u * 𝒜        (-u) ≤ 2 / u := by
      have hsq : u ^ 2 / 2 ≤ 𝒜        u := by
        have hsum := 𝓦                         (le_of_lt hu_pos) 3
        simp [𝓊                    , 𝔑            ] at hsum
        linarith
      rw [𝓭           , le_div_iff₀ hu_pos]
      have hinv : (𝒜        u)⁻¹ ≤ (u ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hsq
      have hcalc : u * (𝒜        u)⁻¹ * u ≤ u * (u ^ 2 / 2)⁻¹ * u := by gcongr
      have heq2 : u * (u ^ 2 / 2)⁻¹ * u = 2 := by field_simp [ne_of_gt hu_pos]
      linarith
    have h1q : 1 - q ≤ (a : ℝ) * s := by
      dsimp [q]; linarith [𝒩                   (-((a : ℝ) * s))]
    have hterm2 : ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a) ≤ 2 / u := by
      calc ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)
          ≤ ((M / a : ℕ) : ℝ) * ((a : ℝ) * s) * 𝒜        (-u) := by rw [hqB_eq]; gcongr
        _ = u * 𝒜        (-u) := by dsimp [u]; push_cast; ring
        _ ≤ 2 / u := hexp2
    have htail : 1 - 6 / ((M : ℝ) * s) ≤
        1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a) := by
      have h3u : 3 / u ≤ 6 / ((M : ℝ) * s) := by
        have : 6 / ((M : ℝ) * s) = 3 / ((M : ℝ) * s / 2) := by ring
        rw [this]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hu_ge
      rw [hqB_eq] at hterm2 ⊢
      linarith [show (1 : ℝ) / u + 2 / u = 3 / u by ring]
    have hfac_pos : 0 ≤ (a : ℝ) * (q / (1 - q) ^ 2) := by positivity
    calc (1 - 6 / ((M : ℝ) * s)) *
            ((a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2)
        = (1 - 6 / ((M : ℝ) * s)) * ((a : ℝ) * (q / (1 - q) ^ 2)) := by rw [heq]; ring
      _ ≤ (1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)) *
            ((a : ℝ) * (q / (1 - q) ^ 2)) :=
          mul_le_mul_of_nonneg_right htail hfac_pos
      _ = (a : ℝ) * (q * (1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)) / (1 - q) ^ 2) := by ring
  have hK1 : (M : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) := by
    have : M ≤ 2 * (K + 1) := by omega
    have : (M : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlogK : 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * s)) ≤
      𝒞        (1 - 𝒜        (-((K + 1 : ℕ) : ℝ) * s)) := by
    apply 𝒶              
    · have : 𝒜        (-((M : ℝ) / 2) * s) < 1 := 𝒸.mpr                   (by linarith)
      linarith
    · have : 𝒜        (-((K + 1 : ℕ) : ℝ) * s) ≤ 𝒜        (-((M : ℝ) / 2) * s) :=
        𝓜.mpr               (by nlinarith)
      linarith
  have hfac0 : 0 ≤ 1 - 6 / ((M : ℝ) * s) := by
    have : 6 / ((M : ℝ) * s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  calc (1 - 6 / ((M : ℝ) * s)) *
          ((𝒞        (1 / s) + 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * s)) - 1) / s ^ 2)
      ≤ (1 - 6 / ((M : ℝ) * s)) *
          ((𝒞        (1 / s) + 𝒞        (1 - 𝒜        (-((K + 1 : ℕ) : ℝ) * s)) - 1) / s ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)) hfac0
    _ ≤ (1 - 6 / ((M : ℝ) * s)) *
          ∑ a ∈ 𝒢          1 K, (a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_mul_exp_div_sq_ge K s hs) hfac0
    _ = ∑ a ∈ 𝒢          1 K,
          (1 - 6 / ((M : ℝ) * s)) *
            ((a : ℝ) * 𝒜        ((a : ℝ) * s) / (𝒜        ((a : ℝ) * s) - 1) ^ 2) := by
        rw [𝒾             ]
    _ ≤ ∑ a ∈ 𝒢          1 K, ∑ b ∈ 𝒢          1 (M / a),
          ((a * b : ℕ) : ℝ) * 𝒜        (-((a * b : ℕ) : ℝ) * s) :=
        𝒬                 h2
    _ ≤ _ := h1

lemma q_cube_eq_exp (x : ℝ) (hx : 0 < x) :
    let q := 𝒜        (-x)
    q * (1 + q) / (1 - q) ^ 3 = 𝒜        x * (𝒜        x + 1) / (𝒜        x - 1) ^ 3 := by
  intro q
  have hq1 : q < 1 := 𝒸.mpr                   (by linarith)
  have hne1 : 1 - q ≠ 0 := by linarith
  have hne2 : 𝒜        x - 1 ≠ 0 := by linarith [𝒩                   x]
  have hmul : q * (𝒜        x - 1) = 1 - q := by
    dsimp [q]; rw [mul_sub, ← 𝒽           , neg_add_cancel, 𝓉            , mul_one]
  have hmul2 : q * 𝒜        x = 1 := by
    dsimp [q]; rw [← 𝒽           , neg_add_cancel, 𝓉            ]
  field_simp [hne1, hne2]
  calc q * (1 + q) * (𝒜        x - 1) ^ 3
      = (q * 𝒜        x) ^ 2 * q * (1 + q) * (𝒜        x - 1) ^ 3 := by rw [hmul2]; ring
    _ = 𝒜        x * (𝒜        x + q * 𝒜        x) * (q * (𝒜        x - 1)) ^ 3 := by ring
    _ = (1 - q) ^ 3 * 𝒜        x * (𝒜        x + 1) := by rw [hmul, hmul2]; ring

lemma sum_sq_mul_divisors_exp_le (M : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ m ∈ 𝒢          1 M, (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s) ≤
      (99 + 2 * 𝒞        (1 + 1 / s)) / s ^ 3 := by
  have hrew : ∑ m ∈ 𝒢          1 M, (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s) =
      ∑ m ∈ 𝒢          1 M, ((𝒦            m).card : ℝ) * ((m : ℝ) ^ 2 * 𝒜        (-(m : ℝ) * s)) :=
    𝒯                rfl (fun _ _ => by ring)
  rw [hrew, sum_divisors_eq_hyperbola]
  have h1 : ∀ a ∈ 𝒢          1 M,
      ∑ b ∈ 𝒢          1 (M / a), ((a * b : ℕ) : ℝ) ^ 2 * 𝒜        (-((a * b : ℕ) : ℝ) * s) ≤
        (a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
          (𝒜        ((a : ℝ) * s) - 1) ^ 3 := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (𝒥.mp              ha).1
    have has_pos : 0 < (a : ℝ) * s := by nlinarith
    set q := 𝒜        (-((a : ℝ) * s))
    have hq0 : 0 < q := 𝒱            _
    have hq1 : q < 1 := 𝒸.mpr                   (by linarith)
    have hterm : ∀ b : ℕ,
        ((a * b : ℕ) : ℝ) ^ 2 * 𝒜        (-((a * b : ℕ) : ℝ) * s) = (a : ℝ) ^ 2 * ((b : ℝ) ^ 2 * q ^ b) := by
      intro b; dsimp [q]; rw [← 𝒹               ]; push_cast
      rw [show (b : ℝ) * -((a : ℝ) * s) = -((a : ℝ) * (b : ℝ)) * s by ring]; ring
    simp_rw [hterm, ← 𝒾             ]
    rw [sq_weighted_geom_sum_Icc q (ne_of_lt hq1)]
    have hrem : 0 ≤ q ^ (M / a + 1) *
        ((((M / a : ℕ) : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
          2 * (((M / a : ℕ) : ℝ) + 1) * q * (1 - q) + q * (1 + q)) := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    have hle : (q * (1 + q) - q ^ (M / a + 1) *
        ((((M / a : ℕ) : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
          2 * (((M / a : ℕ) : ℝ) + 1) * q * (1 - q) + q * (1 + q))) / (1 - q) ^ 3 ≤
        q * (1 + q) / (1 - q) ^ 3 := by
      apply div_le_div_of_nonneg_right (by linarith) (pow_nonneg (by linarith) 3)
    have heq := q_cube_eq_exp ((a : ℝ) * s) has_pos
    calc (a : ℝ) ^ 2 * ((q * (1 + q) - q ^ (M / a + 1) *
            ((((M / a : ℕ) : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
              2 * (((M / a : ℕ) : ℝ) + 1) * q * (1 - q) + q * (1 + q))) / (1 - q) ^ 3)
        ≤ (a : ℝ) ^ 2 * (q * (1 + q) / (1 - q) ^ 3) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = (a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
            (𝒜        ((a : ℝ) * s) - 1) ^ 3 := by dsimp only at heq; rw [heq]; ring
  exact le_trans (𝒬                 h1) (sum_sq_mul_exp_div_cube_le M s hs)

lemma sq_weighted_geom_tail_bound {M a : ℕ} (ha1 : 1 ≤ a) (haK : a ≤ M / 2)
    {s : ℝ} (hs : 0 < s) (hMs : 216 ≤ (M : ℝ) * s) :
    (1 - 108 / ((M : ℝ) * s)) *
        ((a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
          (𝒜        ((a : ℝ) * s) - 1) ^ 3) ≤
      ∑ b ∈ 𝒢          1 (M / a), ((a * b : ℕ) : ℝ) ^ 2 * 𝒜        (-((a * b : ℕ) : ℝ) * s) := by
  have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have has_pos : 0 < (a : ℝ) * s := by nlinarith
  set q := 𝒜        (-((a : ℝ) * s))
  have hq0 : 0 < q := 𝒱            _
  have hq1 : q < 1 := 𝒸.mpr                   (by linarith)
  have hterm : ∀ b : ℕ,
      ((a * b : ℕ) : ℝ) ^ 2 * 𝒜        (-((a * b : ℕ) : ℝ) * s) = (a : ℝ) ^ 2 * ((b : ℝ) ^ 2 * q ^ b) := by
    intro b; dsimp [q]; rw [← 𝒹               ]; push_cast
    rw [show (b : ℝ) * -((a : ℝ) * s) = -((a : ℝ) * (b : ℝ)) * s by ring]; ring
  simp_rw [hterm, ← 𝒾             ]
  rw [sq_weighted_geom_sum_Icc q (ne_of_lt hq1)]
  have heq := q_cube_eq_exp ((a : ℝ) * s) has_pos
  set B := M / a
  have h2a : 2 * a ≤ M := by omega
  have hB2 : 2 ≤ B := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by linarith)
  set u := ((a * B : ℕ) : ℝ) * s
  have hu_ge : (M : ℝ) * s / 2 ≤ u := by
    have hnat : M ≤ 2 * (a * B) := by
      have hdm : a * B + M % a = M := 𝔇               M a
      have hmod : M % a < a := 𝔤          M ha1
      omega
    have : (M : ℝ) ≤ 2 * ((a * B : ℕ) : ℝ) := by exact_mod_cast hnat
    dsimp [u]; nlinarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hqB_eq : q ^ B = 𝒜        (-u) := by
    dsimp [q, u]; rw [← 𝒹               ]; congr 1; push_cast; ring
  have h1q : 1 - q ≤ (a : ℝ) * s := by
    dsimp [q]; linarith [𝒩                   (-((a : ℝ) * s))]
  have hB1_le : ((B : ℝ) + 1) * (1 - q) ≤ 2 * u := by
    have hB1_nat : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by
      have : (2 : ℝ) ≤ B := by exact_mod_cast hB2
      linarith
    calc ((B : ℝ) + 1) * (1 - q)
        ≤ (2 * (B : ℝ)) * ((a : ℝ) * s) :=
          mul_le_mul hB1_nat h1q (by linarith) (by positivity)
      _ = 2 * u := by dsimp [u]; push_cast; ring
  have hpoly_le : (((B : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
      2 * ((B : ℝ) + 1) * q * (1 - q) + q * (1 + q)) ≤
      (1 + q) * (((B : ℝ) + 1) * (1 - q) + 1) ^ 2 := by
    set t := ((B : ℝ) + 1) * (1 - q)
    have ht0 : 0 ≤ t := mul_nonneg (by positivity) (by linarith)
    have h1 : t ^ 2 ≤ (1 + q) * t ^ 2 := by nlinarith
    have h2' : 2 * t * q ≤ (1 + q) * (2 * t) := by nlinarith
    have h3 : q * (1 + q) ≤ (1 + q) * 1 := by nlinarith
    have hlhs : ((B : ℝ) + 1) ^ 2 * (1 - q) ^ 2 + 2 * ((B : ℝ) + 1) * q * (1 - q) + q * (1 + q) =
        t ^ 2 + 2 * t * q + q * (1 + q) := by dsimp [t]; ring
    have hrhs : (1 + q) * (t + 1) ^ 2 = (1 + q) * t ^ 2 + (1 + q) * (2 * t) + (1 + q) * 1 := by ring
    linarith
  have hsq_exp : (2 * u + 1) ^ 2 * 𝒜        (-u) ≤ 54 / u := by
    have hcube : u ^ 3 / 6 ≤ 𝒜        u := by
      have hsum := 𝓦                         (le_of_lt hu_pos) 4
      simp [𝓊                    , 𝔑            ] at hsum
      nlinarith [pow_nonneg (le_of_lt hu_pos) 2]
    have h3u : (2 * u + 1) ^ 2 ≤ 9 * u ^ 2 := by nlinarith
    rw [𝓭           , le_div_iff₀ hu_pos]
    have hinv : (𝒜        u)⁻¹ ≤ (u ^ 3 / 6)⁻¹ := inv_anti₀ (by positivity) hcube
    calc (2 * u + 1) ^ 2 * (𝒜        u)⁻¹ * u
        ≤ (9 * u ^ 2) * (u ^ 3 / 6)⁻¹ * u := by
          have : (2 * u + 1) ^ 2 * (𝒜        u)⁻¹ ≤ (9 * u ^ 2) * (u ^ 3 / 6)⁻¹ :=
            mul_le_mul h3u hinv (by positivity) (by positivity)
          nlinarith
      _ = 54 := by field_simp [ne_of_gt hu_pos]; ring
  have hrem_le : q ^ (B + 1) * (((B : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
        2 * ((B : ℝ) + 1) * q * (1 - q) + q * (1 + q)) ≤
      q * (1 + q) * (108 / ((M : ℝ) * s)) := by
    have h54 : 54 / u ≤ 108 / ((M : ℝ) * s) := by
      rw [show 108 / ((M : ℝ) * s) = 54 / ((M : ℝ) * s / 2) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hu_ge
    have hsq1 : (((B : ℝ) + 1) * (1 - q) + 1) ^ 2 ≤ (2 * u + 1) ^ 2 := by
      have : 0 ≤ ((B : ℝ) + 1) * (1 - q) + 1 := by nlinarith
      nlinarith
    calc q ^ (B + 1) * (((B : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
            2 * ((B : ℝ) + 1) * q * (1 - q) + q * (1 + q))
        ≤ q ^ (B + 1) * ((1 + q) * (((B : ℝ) + 1) * (1 - q) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hpoly_le (pow_nonneg (le_of_lt hq0) _)
      _ = q * (1 + q) * ((((B : ℝ) + 1) * (1 - q) + 1) ^ 2 * q ^ B) := by rw [pow_succ]; ring
      _ ≤ q * (1 + q) * ((2 * u + 1) ^ 2 * 𝒜        (-u)) := by
          rw [hqB_eq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq1 (le_of_lt (𝒱            _))) (by positivity)
      _ ≤ q * (1 + q) * (54 / u) := mul_le_mul_of_nonneg_left hsq_exp (by positivity)
      _ ≤ q * (1 + q) * (108 / ((M : ℝ) * s)) := mul_le_mul_of_nonneg_left h54 (by positivity)
  have hnum_ge : (1 - 108 / ((M : ℝ) * s)) * (q * (1 + q)) ≤
      q * (1 + q) - q ^ (B + 1) * (((B : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
        2 * ((B : ℝ) + 1) * q * (1 - q) + q * (1 + q)) := by linarith
  have hdiv_ge : (1 - 108 / ((M : ℝ) * s)) * (q * (1 + q) / (1 - q) ^ 3) ≤
      (q * (1 + q) - q ^ (B + 1) * (((B : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
        2 * ((B : ℝ) + 1) * q * (1 - q) + q * (1 + q))) / (1 - q) ^ 3 := by
    rw [show (1 - 108 / ((M : ℝ) * s)) * (q * (1 + q) / (1 - q) ^ 3) =
        (1 - 108 / ((M : ℝ) * s)) * (q * (1 + q)) / (1 - q) ^ 3 by ring]
    exact div_le_div_of_nonneg_right hnum_ge (pow_nonneg (by linarith) 3)
  calc (1 - 108 / ((M : ℝ) * s)) *
          ((a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
            (𝒜        ((a : ℝ) * s) - 1) ^ 3)
      = (a : ℝ) ^ 2 * ((1 - 108 / ((M : ℝ) * s)) * (q * (1 + q) / (1 - q) ^ 3)) := by
          dsimp only at heq; rw [heq]; ring
    _ ≤ (a : ℝ) ^ 2 * ((q * (1 + q) - q ^ (B + 1) * (((B : ℝ) + 1) ^ 2 * (1 - q) ^ 2 +
          2 * ((B : ℝ) + 1) * q * (1 - q) + q * (1 + q))) / (1 - q) ^ 3) :=
        mul_le_mul_of_nonneg_left hdiv_ge (sq_nonneg _)

lemma sum_sq_mul_divisors_exp_ge (M : ℕ) (_hM : 2 ≤ M) (s : ℝ) (hs : 0 < s) (hMs : 216 ≤ (M : ℝ) * s) :
    (1 - 108 / ((M : ℝ) * s)) *
        ((2 * 𝒞        (1 / s) + 2 * 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * s)) - 3) / s ^ 3) ≤
      ∑ m ∈ 𝒢          1 M, (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s) := by
  have hrew : ∑ m ∈ 𝒢          1 M, (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s) =
      ∑ m ∈ 𝒢          1 M, ((𝒦            m).card : ℝ) * ((m : ℝ) ^ 2 * 𝒜        (-(m : ℝ) * s)) :=
    𝒯                rfl (fun _ _ => by ring)
  rw [hrew, sum_divisors_eq_hyperbola]
  set K := M / 2
  have hsub : 𝒢          1 K ⊆ 𝒢          1 M := 𝔂                           (𝔅               M 2)
  have h1 : ∑ a ∈ 𝒢          1 K, ∑ b ∈ 𝒢          1 (M / a),
        ((a * b : ℕ) : ℝ) ^ 2 * 𝒜        (-((a * b : ℕ) : ℝ) * s) ≤
      ∑ a ∈ 𝒢          1 M, ∑ b ∈ 𝒢          1 (M / a),
        ((a * b : ℕ) : ℝ) ^ 2 * 𝒜        (-((a * b : ℕ) : ℝ) * s) :=
    𝓳                                     hsub
      (fun _ _ _ => 𝓓                 (fun _ _ => by positivity))
  have h2 : ∀ a ∈ 𝒢          1 K,
      (1 - 108 / ((M : ℝ) * s)) *
          ((a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
            (𝒜        ((a : ℝ) * s) - 1) ^ 3) ≤
        ∑ b ∈ 𝒢          1 (M / a), ((a * b : ℕ) : ℝ) ^ 2 * 𝒜        (-((a * b : ℕ) : ℝ) * s) :=
    fun a ha => sq_weighted_geom_tail_bound (𝒥.mp              ha).1 (𝒥.mp              ha).2 hs hMs
  have hK1 : (M : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) := by
    have : M ≤ 2 * (K + 1) := by omega
    have : (M : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlogK : 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * s)) ≤
      𝒞        (1 - 𝒜        (-((K + 1 : ℕ) : ℝ) * s)) := by
    apply 𝒶              
    · have : 𝒜        (-((M : ℝ) / 2) * s) < 1 := 𝒸.mpr                   (by linarith)
      linarith
    · have : 𝒜        (-((K + 1 : ℕ) : ℝ) * s) ≤ 𝒜        (-((M : ℝ) / 2) * s) :=
        𝓜.mpr               (by nlinarith)
      linarith
  have hfac0 : 0 ≤ 1 - 108 / ((M : ℝ) * s) := by
    have : 108 / ((M : ℝ) * s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  calc (1 - 108 / ((M : ℝ) * s)) *
          ((2 * 𝒞        (1 / s) + 2 * 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * s)) - 3) / s ^ 3)
      ≤ (1 - 108 / ((M : ℝ) * s)) *
          ((2 * 𝒞        (1 / s) + 2 * 𝒞        (1 - 𝒜        (-((K + 1 : ℕ) : ℝ) * s)) - 3) / s ^ 3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt hs) 3)) hfac0
    _ ≤ (1 - 108 / ((M : ℝ) * s)) *
          ∑ a ∈ 𝒢          1 K,
            (a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
              (𝒜        ((a : ℝ) * s) - 1) ^ 3 :=
        mul_le_mul_of_nonneg_left (sum_sq_mul_exp_div_cube_ge K s hs) hfac0
    _ = ∑ a ∈ 𝒢          1 K,
          (1 - 108 / ((M : ℝ) * s)) *
            ((a : ℝ) ^ 2 * 𝒜        ((a : ℝ) * s) * (𝒜        ((a : ℝ) * s) + 1) /
              (𝒜        ((a : ℝ) * s) - 1) ^ 3) := by
        rw [𝒾             ]
    _ ≤ ∑ a ∈ 𝒢          1 K, ∑ b ∈ 𝒢          1 (M / a),
          ((a * b : ℕ) : ℝ) ^ 2 * 𝒜        (-((a * b : ℕ) : ℝ) * s) :=
        𝒬                 h2
    _ ≤ _ := h1

/-! ### Section 4: Master bounds for `F(M, t)` and `μ(M, t)` -/

noncomputable def Fsum (M : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ 𝒢          1 M,
    (m : ℝ) * ((𝒦            m).card : ℝ) * 𝒞        (1 + 𝒜        (-(m : ℝ) * t))

noncomputable def μsum (M : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ 𝒢          1 M,
    (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) *
      (𝒜        (-(m : ℝ) * t) / (1 + 𝒜        (-(m : ℝ) * t)))

lemma log_one_add_inv_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (r : ℕ) (hr : 1 ≤ r) :
    𝒞        (1 + 1 / ((r : ℝ) * t)) ≤ 𝒞        (1 / t) + 1 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 1 / ((r : ℝ) * t) ≤ 1 / t :=
    div_le_div_of_nonneg_left (by norm_num) ht0 (by nlinarith)
  have h2 : 1 + 1 / ((r : ℝ) * t) ≤ 2 / t := by
    have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
    linarith [show (2 : ℝ) / t = 1 / t + 1 / t by ring]
  have hlog : 𝒞        (1 + 1 / ((r : ℝ) * t)) ≤ 𝒞        (2 / t) :=
    𝒶               (by positivity) h2
  have h2t : 𝒞        (2 / t) = 𝒞        2 + 𝒞        (1 / t) := by
    rw [show 2 / t = 2 * (1 / t) by ring, 𝓠            (by norm_num) (by positivity)]
  have hlog2 : 𝒞        2 ≤ 1 := by
    have := 𝓃                          (by norm_num : (0 : ℝ) < 2)
    linarith
  linarith

lemma log_one_sub_exp_ge_neg_one (x : ℝ) (hx : 2 ≤ x) :
    -1 ≤ 𝒞        (1 - 𝒜        (-x)) := by
  have hexp : 𝒜        (-x) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ 𝒜        x := by linarith [𝒩                   x]
    rw [𝓭           ]
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h1
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hlog : 𝒞        (1 / 2) ≤ 𝒞        (1 - 𝒜        (-x)) :=
    𝒶               hpos (by linarith)
  have hlog2 : 𝒞        2 ≤ 1 := by linarith [𝓃                          (by norm_num : (0 : ℝ) < 2)]
  rw [one_div, 𝓫           ] at hlog
  linarith

lemma Fsum_master_bound (M R : ℕ) (hM : 2 ≤ M) (hR : 1 ≤ R)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (hMt : 12 ≤ (M : ℝ) * t) :
    |Fsum M t - altCubeSum R * 𝒞        (1 / t) / t ^ 2| ≤
      (((R : ℝ) * (𝒞        (R : ℝ) + 3) + 3) +
        (6 * (R : ℝ) / ((M : ℝ) * t) + 1 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 2 := by
  let S1 : ℝ → ℝ := fun s =>
    ∑ m ∈ 𝒢          1 M, (m : ℝ) * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s)
  have happrox : |Fsum M t - ∑ r ∈ 𝒢          1 R, ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * S1 ((r : ℝ) * t)| ≤
      S1 (((R : ℝ) + 1) * t) / ((R : ℝ) + 1) := by
    have hswap : ∑ r ∈ 𝒢          1 R, ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * S1 ((r : ℝ) * t) =
        ∑ m ∈ 𝒢          1 M, (m : ℝ) * ((𝒦            m).card : ℝ) *
          ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * (𝒜        (-(m : ℝ) * t)) ^ r / (r : ℝ) := by
      dsimp [S1]
      simp_rw [𝒾             ]
      rw [𝔦              ]
      refine 𝒯                rfl (fun m _ => ?_)
      refine 𝒯                rfl (fun r _ => ?_)
      rw [← 𝒹               ]
      have hexp : (r : ℝ) * (-(m : ℝ) * t) = -(m : ℝ) * ((r : ℝ) * t) := by ring
      rw [hexp]; ring
    rw [hswap]
    dsimp [Fsum]
    rw [← 𝓂                     ]
    calc |∑ m ∈ 𝒢          1 M, ((m : ℝ) * ((𝒦            m).card : ℝ) * 𝒞        (1 + 𝒜        (-(m : ℝ) * t)) -
            (m : ℝ) * ((𝒦            m).card : ℝ) *
              ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * (𝒜        (-(m : ℝ) * t)) ^ r / (r : ℝ))|
        ≤ ∑ m ∈ 𝒢          1 M, |(m : ℝ) * ((𝒦            m).card : ℝ) * 𝒞        (1 + 𝒜        (-(m : ℝ) * t)) -
            (m : ℝ) * ((𝒦            m).card : ℝ) *
              ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * (𝒜        (-(m : ℝ) * t)) ^ r / (r : ℝ)| :=
          𝓅                         _ _
      _ ≤ ∑ m ∈ 𝒢          1 M,
            (m : ℝ) * ((𝒦            m).card : ℝ) * (𝒜        (-(m : ℝ) * t)) ^ (R + 1) / ((R : ℝ) + 1) := by
          refine 𝒬                 (fun m _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ((𝒦            m).card : ℝ))]
          have hb := abs_log_one_add_sub_alt_le (𝒜        (-(m : ℝ) * t)) (le_of_lt (𝒱            _)) R
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = S1 (((R : ℝ) + 1) * t) / ((R : ℝ) + 1) := by
          dsimp [S1]; rw [𝔃             ]
          refine 𝒯                rfl (fun m _ => ?_)
          rw [← 𝒹               ]
          push_cast
          have : ((R : ℝ) + 1) * (-(m : ℝ) * t) = -(m : ℝ) * (((R : ℝ) + 1) * t) := by ring
          rw [this]
  have hS1_rem : S1 (((R : ℝ) + 1) * t) / ((R : ℝ) + 1) ≤
      (3 + 𝒞        (1 / t)) / (((R : ℝ) + 1) ^ 3 * t ^ 2) := by
    have hs_pos : 0 < ((R : ℝ) + 1) * t := by positivity
    have h1 := sum_mul_divisors_exp_le M (((R : ℝ) + 1) * t) hs_pos
    have h2 : 𝒞        (1 + 1 / (((R : ℝ) + 1) * t)) ≤ 𝒞        (1 / t) + 1 := by
      have := log_one_add_inv_le t ht0 ht1 (R + 1) (by omega)
      push_cast at this; exact this
    have h3 : S1 (((R : ℝ) + 1) * t) ≤ (3 + 𝒞        (1 / t)) / (((R : ℝ) + 1) * t) ^ 2 := by
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
    calc S1 (((R : ℝ) + 1) * t) / ((R : ℝ) + 1)
        ≤ (3 + 𝒞        (1 / t)) / (((R : ℝ) + 1) * t) ^ 2 / ((R : ℝ) + 1) :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = (3 + 𝒞        (1 / t)) / (((R : ℝ) + 1) ^ 3 * t ^ 2) := by
          rw [div_div]; congr 1; ring
  have hlogt_pos : 0 ≤ 𝒞        (1 / t) := by
    apply 𝒴              
    rw [le_div_iff₀ ht0]; linarith
  have hterm_err : ∀ r ∈ 𝒢          1 R,
      |S1 ((r : ℝ) * t) - 𝒞        (1 / t) / ((r : ℝ) ^ 2 * t ^ 2)| ≤
        (𝒞        (r : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / ((r : ℝ) ^ 2 * t ^ 2) := by
    intro r hr
    have hr1 : 1 ≤ r := (𝒥.mp              hr).1
    have hr1r : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hrt_pos : 0 < (r : ℝ) * t := by nlinarith
    have hlogr0 : 0 ≤ 𝒞        (r : ℝ) := 𝒴               hr1r
    have hub : S1 ((r : ℝ) * t) ≤ (3 + 𝒞        (1 / t)) / ((r : ℝ) ^ 2 * t ^ 2) := by
      have h1 := sum_mul_divisors_exp_le M ((r : ℝ) * t) hrt_pos
      have h2 := log_one_add_inv_le t ht0 ht1 r hr1
      have hsq : ((r : ℝ) * t) ^ 2 = (r : ℝ) ^ 2 * t ^ 2 := by ring
      rw [hsq] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hlb : (𝒞        (1 / t) - 𝒞        (r : ℝ) - 2 - (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) /
        ((r : ℝ) ^ 2 * t ^ 2) ≤ S1 ((r : ℝ) * t) := by
      have hMrt : 12 ≤ (M : ℝ) * ((r : ℝ) * t) := by nlinarith
      have h1 := sum_mul_divisors_exp_ge M hM ((r : ℝ) * t) hrt_pos hMrt
      have hlog_split : 𝒞        (1 / ((r : ℝ) * t)) = 𝒞        (1 / t) - 𝒞        (r : ℝ) := by
        rw [show 1 / ((r : ℝ) * t) = (1 / t) / (r : ℝ) by ring,
          𝓬            (by positivity) (by positivity)]
      have hlog_exp : -1 ≤ 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) := by
        rw [show -((M : ℝ) / 2) * ((r : ℝ) * t) = -((M : ℝ) * ((r : ℝ) * t) / 2) by ring]
        exact log_one_sub_exp_ge_neg_one _ (by linarith)
      have hfrac : 6 / ((M : ℝ) * ((r : ℝ) * t)) ≤ 6 / ((M : ℝ) * t) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
      have hfac_nonneg : 0 ≤ 1 - 6 / ((M : ℝ) * ((r : ℝ) * t)) := by
        have : 6 / ((M : ℝ) * ((r : ℝ) * t)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hsq : ((r : ℝ) * t) ^ 2 = (r : ℝ) ^ 2 * t ^ 2 := by ring
      rw [hlog_split, hsq] at h1
      have hnum_ge : 𝒞        (1 / t) - 𝒞        (r : ℝ) - 2 - (6 / ((M : ℝ) * t)) * 𝒞        (1 / t) ≤
          (1 - 6 / ((M : ℝ) * ((r : ℝ) * t))) *
            (𝒞        (1 / t) - 𝒞        (r : ℝ) + 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) - 1) := by
        have hstep1 : 𝒞        (1 / t) - 𝒞        (r : ℝ) - 2 ≤
            𝒞        (1 / t) - 𝒞        (r : ℝ) + 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) - 1 := by
          linarith
        have hstep2 : (1 - 6 / ((M : ℝ) * ((r : ℝ) * t))) * (𝒞        (1 / t) - 𝒞        (r : ℝ) - 2) ≤
            (1 - 6 / ((M : ℝ) * ((r : ℝ) * t))) *
              (𝒞        (1 / t) - 𝒞        (r : ℝ) + 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) - 1) :=
          mul_le_mul_of_nonneg_left hstep1 hfac_nonneg
        have hstep3 : (1 - 6 / ((M : ℝ) * t)) * 𝒞        (1 / t) - (𝒞        (r : ℝ) + 2) ≤
            (1 - 6 / ((M : ℝ) * ((r : ℝ) * t))) * (𝒞        (1 / t) - 𝒞        (r : ℝ) - 2) := by
          have hpos_frac : 0 ≤ 6 / ((M : ℝ) * ((r : ℝ) * t)) := by positivity
          nlinarith
        linarith
      calc (𝒞        (1 / t) - 𝒞        (r : ℝ) - 2 - (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) /
              ((r : ℝ) ^ 2 * t ^ 2)
          ≤ (1 - 6 / ((M : ℝ) * ((r : ℝ) * t))) *
              ((𝒞        (1 / t) - 𝒞        (r : ℝ) +
                𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) - 1) / ((r : ℝ) ^ 2 * t ^ 2)) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ S1 ((r : ℝ) * t) := h1
    rw [abs_le]
    have hden : 0 < (r : ℝ) ^ 2 * t ^ 2 := by positivity
    constructor
    · rw [le_sub_iff_add_le]
      calc -((𝒞        (r : ℝ) + 3 + 6 / ((M : ℝ) * t) * 𝒞        (1 / t)) / ((r : ℝ) ^ 2 * t ^ 2)) +
              𝒞        (1 / t) / ((r : ℝ) ^ 2 * t ^ 2)
          = (𝒞        (1 / t) - 𝒞        (r : ℝ) - 3 - 6 / ((M : ℝ) * t) * 𝒞        (1 / t)) /
              ((r : ℝ) ^ 2 * t ^ 2) := by ring
        _ ≤ (𝒞        (1 / t) - 𝒞        (r : ℝ) - 2 - 6 / ((M : ℝ) * t) * 𝒞        (1 / t)) /
              ((r : ℝ) ^ 2 * t ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
        _ ≤ S1 ((r : ℝ) * t) := hlb
    · rw [sub_le_iff_le_add]
      calc S1 ((r : ℝ) * t)
          ≤ (3 + 𝒞        (1 / t)) / ((r : ℝ) ^ 2 * t ^ 2) := hub
        _ ≤ (𝒞        (r : ℝ) + 3 + 6 / ((M : ℝ) * t) * 𝒞        (1 / t) + 𝒞        (1 / t)) /
              ((r : ℝ) ^ 2 * t ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) (by linarith : (0 : ℝ) ≤ (M : ℝ) * t)]) (le_of_lt hden)
        _ = (𝒞        (r : ℝ) + 3 + 6 / ((M : ℝ) * t) * 𝒞        (1 / t)) / ((r : ℝ) ^ 2 * t ^ 2) +
              𝒞        (1 / t) / ((r : ℝ) ^ 2 * t ^ 2) := by ring
  have hmain_err : |∑ r ∈ 𝒢          1 R, ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * S1 ((r : ℝ) * t) -
        altCubeSum R * 𝒞        (1 / t) / t ^ 2| ≤
      ((R : ℝ) * (𝒞        (R : ℝ) + 3) + (6 * (R : ℝ) / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 2 := by
    have halt_eq : altCubeSum R * 𝒞        (1 / t) / t ^ 2 =
        ∑ r ∈ 𝒢          1 R, ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (𝒞        (1 / t) / ((r : ℝ) ^ 2 * t ^ 2)) := by
      dsimp [altCubeSum]
      rw [𝓌             , 𝔃             ]
      refine 𝒯                rfl (fun r _ => by ring)
    rw [halt_eq, ← 𝓂                     ]
    calc |∑ r ∈ 𝒢          1 R,
            (((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * S1 ((r : ℝ) * t) -
             ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (𝒞        (1 / t) / ((r : ℝ) ^ 2 * t ^ 2)))|
        ≤ ∑ r ∈ 𝒢          1 R,
            |((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * S1 ((r : ℝ) * t) -
             ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (𝒞        (1 / t) / ((r : ℝ) ^ 2 * t ^ 2))| :=
          𝓅                         _ _
      _ ≤ ∑ _r ∈ 𝒢          1 R,
            (𝒞        (R : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 2 := by
          refine 𝒬                 (fun r hr => ?_)
          have hr1 : 1 ≤ r := (𝒥.mp              hr).1
          have hrR : r ≤ R := (𝒥.mp              hr).2
          have hr1r : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          have hrRr : (r : ℝ) ≤ R := by exact_mod_cast hrR
          rw [← mul_sub, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by linarith : (0 : ℝ) < r)]
          have hb := hterm_err r hr
          have hlog_le : 𝒞        (r : ℝ) ≤ 𝒞        (R : ℝ) := 𝒶               (by linarith) hrRr
          have hrcube : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1r
          calc 1 / (r : ℝ) * |S1 ((r : ℝ) * t) - 𝒞        (1 / t) / ((r : ℝ) ^ 2 * t ^ 2)|
              ≤ 1 / (r : ℝ) * ((𝒞        (r : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) /
                  ((r : ℝ) ^ 2 * t ^ 2)) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = (𝒞        (r : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / ((r : ℝ) ^ 3 * t ^ 2) := by ring
            _ ≤ (𝒞        (R : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / (1 * t ^ 2) := by
                have hnum_nonneg : 0 ≤ 𝒞        (r : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t) := by
                  have : 0 ≤ 𝒞        (r : ℝ) := 𝒴               hr1r
                  positivity
                calc (𝒞        (r : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / ((r : ℝ) ^ 3 * t ^ 2)
                    ≤ (𝒞        (r : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / (1 * t ^ 2) :=
                      div_le_div_of_nonneg_left hnum_nonneg (by positivity) (by nlinarith)
                  _ ≤ (𝒞        (R : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / (1 * t ^ 2) :=
                      div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = (𝒞        (R : ℝ) + 3 + (6 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 2 := by ring
      _ = ((R : ℝ) * (𝒞        (R : ℝ) + 3) + (6 * (R : ℝ) / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 2 := by
          rw [𝓍               , 𝓥           , nsmul_eq_mul]
          have : R + 1 - 1 = R := by omega
          rw [this]; ring
  have htri := abs_sub_le (Fsum M t)
    (∑ r ∈ 𝒢          1 R, ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * S1 ((r : ℝ) * t))
    (altCubeSum R * 𝒞        (1 / t) / t ^ 2)
  have h3le : 3 / (((R : ℝ) + 1) ^ 3 * t ^ 2) ≤ 3 / t ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((R : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ht0 2) (by nlinarith)
  have hrem_split : (3 + 𝒞        (1 / t)) / (((R : ℝ) + 1) ^ 3 * t ^ 2) ≤
      (3 + (1 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 2 := by
    have heq : (3 + 𝒞        (1 / t)) / (((R : ℝ) + 1) ^ 3 * t ^ 2) =
        3 / (((R : ℝ) + 1) ^ 3 * t ^ 2) + ((1 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 2 := by
      field_simp
    rw [heq, add_div]; linarith
  have hsum_eq :
      ((R : ℝ) * (𝒞        (R : ℝ) + 3) + (6 * (R : ℝ) / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 2 +
        (3 + (1 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 2 =
      (((R : ℝ) * (𝒞        (R : ℝ) + 3) + 3) +
        (6 * (R : ℝ) / ((M : ℝ) * t) + 1 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 2 := by ring
  linarith

lemma μsum_master_bound (M R : ℕ) (hM : 2 ≤ M) (hR : 1 ≤ R)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (hMt : 216 ≤ (M : ℝ) * t) :
    |μsum M t - 2 * altCubeSum R * 𝒞        (1 / t) / t ^ 3| ≤
      (((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + 101) +
        (216 * (R : ℝ) / ((M : ℝ) * t) + 2 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 3 := by
  let S2 : ℝ → ℝ := fun s =>
    ∑ m ∈ 𝒢          1 M, (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) * 𝒜        (-(m : ℝ) * s)
  have happrox : |μsum M t - ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * S2 ((r : ℝ) * t)| ≤
      S2 (((R : ℝ) + 1) * t) := by
    have hswap : ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * S2 ((r : ℝ) * t) =
        ∑ m ∈ 𝒢          1 M, (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) *
          ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * (𝒜        (-(m : ℝ) * t)) ^ r := by
      dsimp [S2]
      simp_rw [𝒾             ]
      rw [𝔦              ]
      refine 𝒯                rfl (fun m _ => ?_)
      refine 𝒯                rfl (fun r _ => ?_)
      rw [← 𝒹               ]
      have hexp : (r : ℝ) * (-(m : ℝ) * t) = -(m : ℝ) * ((r : ℝ) * t) := by ring
      rw [hexp]; ring
    rw [hswap]
    dsimp [μsum]
    rw [← 𝓂                     ]
    calc |∑ m ∈ 𝒢          1 M, ((m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) *
            (𝒜        (-(m : ℝ) * t) / (1 + 𝒜        (-(m : ℝ) * t))) -
            (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) *
              ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * (𝒜        (-(m : ℝ) * t)) ^ r)|
        ≤ ∑ m ∈ 𝒢          1 M, |(m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) *
            (𝒜        (-(m : ℝ) * t) / (1 + 𝒜        (-(m : ℝ) * t))) -
            (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) *
              ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * (𝒜        (-(m : ℝ) * t)) ^ r| :=
          𝓅                         _ _
      _ ≤ ∑ m ∈ 𝒢          1 M,
            (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ) * (𝒜        (-(m : ℝ) * t)) ^ (R + 1) := by
          refine 𝒬                 (fun m _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ))]
          have hb := abs_div_one_add_sub_alt_le (𝒜        (-(m : ℝ) * t)) (le_of_lt (𝒱            _)) R
          exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = S2 (((R : ℝ) + 1) * t) := by
          dsimp [S2]
          refine 𝒯                rfl (fun m _ => ?_)
          rw [← 𝒹               ]
          push_cast
          have : ((R : ℝ) + 1) * (-(m : ℝ) * t) = -(m : ℝ) * (((R : ℝ) + 1) * t) := by ring
          rw [this]
  have hS2_rem : S2 (((R : ℝ) + 1) * t) ≤
      (101 + 2 * 𝒞        (1 / t)) / (((R : ℝ) + 1) ^ 3 * t ^ 3) := by
    have hs_pos : 0 < ((R : ℝ) + 1) * t := by positivity
    have h1 := sum_sq_mul_divisors_exp_le M (((R : ℝ) + 1) * t) hs_pos
    have h2 : 𝒞        (1 + 1 / (((R : ℝ) + 1) * t)) ≤ 𝒞        (1 / t) + 1 := by
      have := log_one_add_inv_le t ht0 ht1 (R + 1) (by omega)
      push_cast at this; exact this
    have hcube : (((R : ℝ) + 1) * t) ^ 3 = ((R : ℝ) + 1) ^ 3 * t ^ 3 := by ring
    rw [hcube] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hlogt_pos : 0 ≤ 𝒞        (1 / t) := by
    apply 𝒴              
    rw [le_div_iff₀ ht0]; linarith
  have hterm_err : ∀ r ∈ 𝒢          1 R,
      |S2 ((r : ℝ) * t) - 2 * 𝒞        (1 / t) / ((r : ℝ) ^ 3 * t ^ 3)| ≤
        (2 * 𝒞        (r : ℝ) + 101 + (216 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / ((r : ℝ) ^ 3 * t ^ 3) := by
    intro r hr
    have hr1 : 1 ≤ r := (𝒥.mp              hr).1
    have hr1r : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hrt_pos : 0 < (r : ℝ) * t := by nlinarith
    have hlogr0 : 0 ≤ 𝒞        (r : ℝ) := 𝒴               hr1r
    have hub : S2 ((r : ℝ) * t) ≤ (101 + 2 * 𝒞        (1 / t)) / ((r : ℝ) ^ 3 * t ^ 3) := by
      have h1 := sum_sq_mul_divisors_exp_le M ((r : ℝ) * t) hrt_pos
      have h2 := log_one_add_inv_le t ht0 ht1 r hr1
      have hcube : ((r : ℝ) * t) ^ 3 = (r : ℝ) ^ 3 * t ^ 3 := by ring
      rw [hcube] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hlb : (2 * 𝒞        (1 / t) - 2 * 𝒞        (r : ℝ) - 5 - (216 / ((M : ℝ) * t)) * 𝒞        (1 / t)) /
        ((r : ℝ) ^ 3 * t ^ 3) ≤ S2 ((r : ℝ) * t) := by
      have hMrt : 216 ≤ (M : ℝ) * ((r : ℝ) * t) := by nlinarith
      have h1 := sum_sq_mul_divisors_exp_ge M hM ((r : ℝ) * t) hrt_pos hMrt
      have hlog_split : 𝒞        (1 / ((r : ℝ) * t)) = 𝒞        (1 / t) - 𝒞        (r : ℝ) := by
        rw [show 1 / ((r : ℝ) * t) = (1 / t) / (r : ℝ) by ring,
          𝓬            (by positivity) (by positivity)]
      have hlog_exp : -1 ≤ 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) := by
        rw [show -((M : ℝ) / 2) * ((r : ℝ) * t) = -((M : ℝ) * ((r : ℝ) * t) / 2) by ring]
        exact log_one_sub_exp_ge_neg_one _ (by linarith)
      have hfrac : 108 / ((M : ℝ) * ((r : ℝ) * t)) ≤ 108 / ((M : ℝ) * t) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
      have hfac_nonneg : 0 ≤ 1 - 108 / ((M : ℝ) * ((r : ℝ) * t)) := by
        have : 108 / ((M : ℝ) * ((r : ℝ) * t)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hcube : ((r : ℝ) * t) ^ 3 = (r : ℝ) ^ 3 * t ^ 3 := by ring
      rw [hlog_split, hcube] at h1
      have hnum_ge : 2 * 𝒞        (1 / t) - 2 * 𝒞        (r : ℝ) - 5 - (216 / ((M : ℝ) * t)) * 𝒞        (1 / t) ≤
          (1 - 108 / ((M : ℝ) * ((r : ℝ) * t))) *
            (2 * (𝒞        (1 / t) - 𝒞        (r : ℝ)) +
              2 * 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) - 3) := by
        have hstep1 : 2 * 𝒞        (1 / t) - 2 * 𝒞        (r : ℝ) - 5 ≤
            2 * (𝒞        (1 / t) - 𝒞        (r : ℝ)) +
              2 * 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) - 3 := by linarith
        have hstep2 := mul_le_mul_of_nonneg_left hstep1 hfac_nonneg
        have hstep3 : (1 - 108 / ((M : ℝ) * t)) * (2 * 𝒞        (1 / t)) - (2 * 𝒞        (r : ℝ) + 5) ≤
            (1 - 108 / ((M : ℝ) * ((r : ℝ) * t))) * (2 * 𝒞        (1 / t) - 2 * 𝒞        (r : ℝ) - 5) := by
          have hpos_frac : 0 ≤ 108 / ((M : ℝ) * ((r : ℝ) * t)) := by positivity
          nlinarith
        have h216 : (1 - 108 / ((M : ℝ) * t)) * (2 * 𝒞        (1 / t)) =
            2 * 𝒞        (1 / t) - (216 / ((M : ℝ) * t)) * 𝒞        (1 / t) := by ring
        linarith
      calc (2 * 𝒞        (1 / t) - 2 * 𝒞        (r : ℝ) - 5 - (216 / ((M : ℝ) * t)) * 𝒞        (1 / t)) /
              ((r : ℝ) ^ 3 * t ^ 3)
          ≤ (1 - 108 / ((M : ℝ) * ((r : ℝ) * t))) *
              ((2 * (𝒞        (1 / t) - 𝒞        (r : ℝ)) +
                2 * 𝒞        (1 - 𝒜        (-((M : ℝ) / 2) * ((r : ℝ) * t))) - 3) / ((r : ℝ) ^ 3 * t ^ 3)) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ S2 ((r : ℝ) * t) := h1
    rw [abs_le]
    have hden : 0 < (r : ℝ) ^ 3 * t ^ 3 := by positivity
    constructor
    · rw [le_sub_iff_add_le]
      calc -((2 * 𝒞        (r : ℝ) + 101 + 216 / ((M : ℝ) * t) * 𝒞        (1 / t)) / ((r : ℝ) ^ 3 * t ^ 3)) +
              2 * 𝒞        (1 / t) / ((r : ℝ) ^ 3 * t ^ 3)
          = (2 * 𝒞        (1 / t) - 2 * 𝒞        (r : ℝ) - 101 - 216 / ((M : ℝ) * t) * 𝒞        (1 / t)) /
              ((r : ℝ) ^ 3 * t ^ 3) := by ring
        _ ≤ (2 * 𝒞        (1 / t) - 2 * 𝒞        (r : ℝ) - 5 - 216 / ((M : ℝ) * t) * 𝒞        (1 / t)) /
              ((r : ℝ) ^ 3 * t ^ 3) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
        _ ≤ S2 ((r : ℝ) * t) := hlb
    · rw [sub_le_iff_le_add]
      calc S2 ((r : ℝ) * t)
          ≤ (101 + 2 * 𝒞        (1 / t)) / ((r : ℝ) ^ 3 * t ^ 3) := hub
        _ ≤ (2 * 𝒞        (r : ℝ) + 101 + 216 / ((M : ℝ) * t) * 𝒞        (1 / t) + 2 * 𝒞        (1 / t)) /
              ((r : ℝ) ^ 3 * t ^ 3) :=
            div_le_div_of_nonneg_right (by nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 216) (by linarith : (0 : ℝ) ≤ (M : ℝ) * t)]) (le_of_lt hden)
        _ = (2 * 𝒞        (r : ℝ) + 101 + 216 / ((M : ℝ) * t) * 𝒞        (1 / t)) / ((r : ℝ) ^ 3 * t ^ 3) +
              2 * 𝒞        (1 / t) / ((r : ℝ) ^ 3 * t ^ 3) := by ring
  have hmain_err : |∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * S2 ((r : ℝ) * t) -
        2 * altCubeSum R * 𝒞        (1 / t) / t ^ 3| ≤
      ((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + (216 * (R : ℝ) / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 3 := by
    have halt_eq : 2 * altCubeSum R * 𝒞        (1 / t) / t ^ 3 =
        ∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * (2 * 𝒞        (1 / t) / ((r : ℝ) ^ 3 * t ^ 3)) := by
      dsimp [altCubeSum]
      rw [𝒾             , 𝓌             , 𝔃             ]
      refine 𝒯                rfl (fun r _ => by ring)
    rw [halt_eq, ← 𝓂                     ]
    calc |∑ r ∈ 𝒢          1 R,
            ((-1 : ℝ) ^ (r - 1) * S2 ((r : ℝ) * t) -
             (-1 : ℝ) ^ (r - 1) * (2 * 𝒞        (1 / t) / ((r : ℝ) ^ 3 * t ^ 3)))|
        ≤ ∑ r ∈ 𝒢          1 R,
            |(-1 : ℝ) ^ (r - 1) * S2 ((r : ℝ) * t) -
             (-1 : ℝ) ^ (r - 1) * (2 * 𝒞        (1 / t) / ((r : ℝ) ^ 3 * t ^ 3))| :=
          𝓅                         _ _
      _ ≤ ∑ _r ∈ 𝒢          1 R,
            (2 * 𝒞        (R : ℝ) + 101 + (216 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 3 := by
          refine 𝒬                 (fun r hr => ?_)
          have hr1 : 1 ≤ r := (𝒥.mp              hr).1
          have hrR : r ≤ R := (𝒥.mp              hr).2
          have hr1r : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          have hrRr : (r : ℝ) ≤ R := by exact_mod_cast hrR
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hb := hterm_err r hr
          have hlog_le : 𝒞        (r : ℝ) ≤ 𝒞        (R : ℝ) := 𝒶               (by linarith) hrRr
          have hrcube : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1r
          have hnum_nonneg : 0 ≤ 2 * 𝒞        (r : ℝ) + 101 + (216 / ((M : ℝ) * t)) * 𝒞        (1 / t) := by
            have : 0 ≤ 𝒞        (r : ℝ) := 𝒴               hr1r
            positivity
          calc |S2 ((r : ℝ) * t) - 2 * 𝒞        (1 / t) / ((r : ℝ) ^ 3 * t ^ 3)|
              ≤ (2 * 𝒞        (r : ℝ) + 101 + (216 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / ((r : ℝ) ^ 3 * t ^ 3) := hb
            _ ≤ (2 * 𝒞        (r : ℝ) + 101 + (216 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / (1 * t ^ 3) :=
                div_le_div_of_nonneg_left hnum_nonneg (by positivity) (by nlinarith [pow_pos ht0 3])
            _ ≤ (2 * 𝒞        (R : ℝ) + 101 + (216 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / (1 * t ^ 3) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = (2 * 𝒞        (R : ℝ) + 101 + (216 / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 3 := by ring
      _ = ((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + (216 * (R : ℝ) / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 3 := by
          rw [𝓍               , 𝓥           , nsmul_eq_mul]
          have : R + 1 - 1 = R := by omega
          rw [this]; ring
  have htri := abs_sub_le (μsum M t)
    (∑ r ∈ 𝒢          1 R, (-1 : ℝ) ^ (r - 1) * S2 ((r : ℝ) * t))
    (2 * altCubeSum R * 𝒞        (1 / t) / t ^ 3)
  have h101le : 101 / (((R : ℝ) + 1) ^ 3 * t ^ 3) ≤ 101 / t ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((R : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ht0 3) (by nlinarith [pow_pos ht0 3])
  have hrem_split : (101 + 2 * 𝒞        (1 / t)) / (((R : ℝ) + 1) ^ 3 * t ^ 3) ≤
      (101 + (2 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 3 := by
    have heq : (101 + 2 * 𝒞        (1 / t)) / (((R : ℝ) + 1) ^ 3 * t ^ 3) =
        101 / (((R : ℝ) + 1) ^ 3 * t ^ 3) + ((2 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 3 := by
      field_simp
    rw [heq, add_div]; linarith
  have hsum_eq :
      ((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + (216 * (R : ℝ) / ((M : ℝ) * t)) * 𝒞        (1 / t)) / t ^ 3 +
        (101 + (2 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 3 =
      (((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + 101) +
        (216 * (R : ℝ) / ((M : ℝ) * t) + 2 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t)) / t ^ 3 := by ring
  linarith

/-! ### Section 5: Polynomial regrouping and upper bound on `log(a n)` -/

noncomputable def P_trunc (n : ℕ) : Polynomial ℕ :=
  ∏ m ∈ 𝒢          1 n, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ (m * (𝒦            m).card)

def UnitTail (n : ℕ) (Q : Polynomial ℕ) : Prop :=
  Q.coeff 0 = 1 ∧ ∀ r, 1 ≤ r → r ≤ n → Q.coeff r = 0

lemma unitTail_one (n : ℕ) : UnitTail n 1 := by
  refine ⟨by simp, fun r hr _ => ?_⟩
  rw [𝔈                   ]
  simp [show r ≠ 0 by omega]

lemma unitTail_one_add_X_pow {n k : ℕ} (hk : n < k) :
    UnitTail n (1 + (𝒰            : Polynomial ℕ) ^ k) := by
  refine ⟨?_, fun r hr1 hrn => ?_⟩
  · rw [𝔉                   , 𝔵                        , 𝔄                     ]
    simp [show (0 : ℕ) ≠ k by omega]
  · rw [𝔉                   , 𝔈                   , 𝔄                     ]
    simp [show r ≠ 0 by omega, show r ≠ k by omega]

lemma unitTail_mul {n : ℕ} {P Q : Polynomial ℕ} (hP : UnitTail n P) (hQ : UnitTail n Q) :
    UnitTail n (P * Q) := by
  refine ⟨?_, fun r hr1 hrn => ?_⟩
  · rw [𝔀                        , hP.1, hQ.1, mul_one]
  · rw [𝓪                   ]
    apply 𝔛                 
    intro x hx
    simp at hx
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 = r := by omega
      rw [hx2, hQ.2 r hr1 hrn, mul_zero]
    · rw [hP.2 x.1 (by omega) (by omega), zero_mul]

lemma unitTail_pow {n : ℕ} {P : Polynomial ℕ} (hP : UnitTail n P) (e : ℕ) :
    UnitTail n (P ^ e) := by
  induction e with
  | zero => simpa using unitTail_one n
  | succ e ih => rw [pow_succ]; exact unitTail_mul ih hP

lemma unitTail_prod {ι : Type*} [DecidableEq ι] {n : ℕ} (S : Finset ι) (f : ι → Polynomial ℕ)
    (hf : ∀ i ∈ S, UnitTail n (f i)) :
    UnitTail n (∏ i ∈ S, f i) := by
  induction S using 𝓽                with
  | empty => simpa using unitTail_one n
  | insert a s ha ih =>
    rw [𝓒                  ha]
    exact unitTail_mul (hf a (𝔐                      a s))
      (ih (fun i hi => hf i (𝔊                        hi)))

lemma coeff_mul_of_unitTail {n : ℕ} (P Q : Polynomial ℕ) (hQ : UnitTail n Q) :
    (P * Q).coeff n = P.coeff n := by
  rw [𝓪                   ]
  rw [𝔘                    (n, 0)]
  · rw [hQ.1, mul_one]
  · intro x hx hne
    simp at hx
    have hx2_pos : 1 ≤ x.2 := by
      by_contra h0
      have hx2 : x.2 = 0 := by omega
      have hx1 : x.1 = n := by omega
      exact hne (Prod.ext hx1 hx2)
    rw [hQ.2 x.2 hx2_pos (by omega), mul_zero]
  · intro hnot
    exfalso
    exact hnot (by simp)

lemma a_eq_P_trunc_coeff (n : ℕ) :
    OMA.S_oeis_a280541.a n = (P_trunc n).coeff n := by
  unfold OMA.S_oeis_a280541.a
  let P_full : Polynomial ℕ :=
    ∏ i ∈ 𝒢          1 n, ∏ j ∈ 𝒢          1 n, (1 + (𝒰            : Polynomial ℕ) ^ (i * j)) ^ (i * j)
  have hcoe : (∏ i ∈ 𝒢          1 n, ∏ j ∈ 𝒢          1 n,
      (1 + (PowerSeries.X : PowerSeries ℕ) ^ (i * j)) ^ (i * j)) = (P_full : PowerSeries ℕ) := by
    rw [← 𝓗                                        ]
    dsimp only [P_full]
    simp only [map_prod, map_pow, map_add, map_one, 𝓗                                        ,
      𝔷               ]
  rw [hcoe, 𝔶                   ]
  have hprod_eq : P_full =
      ∏ p ∈ 𝒢          1 n ×ˢ 𝒢          1 n, (1 + (𝒰            : Polynomial ℕ) ^ (p.1 * p.2)) ^ (p.1 * p.2) := by
    dsimp [P_full]
    rw [𝕃                  ]
  rw [hprod_eq]
  rw [← 𝕍                                      (𝒢          1 n ×ˢ 𝒢          1 n) (fun p => p.1 * p.2 ≤ n)]
  have hle_eq : (∏ p ∈ (𝒢          1 n ×ˢ 𝒢          1 n).filter (fun p => p.1 * p.2 ≤ n),
      (1 + (𝒰            : Polynomial ℕ) ^ (p.1 * p.2)) ^ (p.1 * p.2)) = P_trunc n := by
    have hmaps : ∀ p ∈ (𝒢          1 n ×ˢ 𝒢          1 n).filter (fun p => p.1 * p.2 ≤ n),
        p.1 * p.2 ∈ 𝒢          1 n := by
      intro p hp
      simp only [𝓖                , 𝓶                 , 𝒥             ] at hp ⊢
      exact ⟨𝔰           hp.1.1.1 hp.1.2.1, hp.2⟩
    rw [← 𝕎                                hmaps]
    dsimp [P_trunc]
    refine 𝓔                 rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (𝒥.mp              hm).1
    have hmn : m ≤ n := (𝒥.mp              hm).2
    have hconst : ∏ p ∈ ((𝒢          1 n ×ˢ 𝒢          1 n).filter (fun p => p.1 * p.2 ≤ n)).filter
          (fun p => p.1 * p.2 = m),
          (1 + (𝒰            : Polynomial ℕ) ^ (p.1 * p.2)) ^ (p.1 * p.2) =
        ((1 + (𝒰            : Polynomial ℕ) ^ m) ^ m) ^
          (((𝒢          1 n ×ˢ 𝒢          1 n).filter (fun p => p.1 * p.2 ≤ n)).filter
            (fun p => p.1 * p.2 = m)).card := by
      rw [← 𝕏                ]
      refine 𝓔                 rfl (fun p hp => ?_)
      have hpm : p.1 * p.2 = m := (𝓖.mp                 hp).2
      rw [hpm]
    rw [hconst, ← pow_mul]
    congr 2
    symm
    refine 𝕒               (fun i _ => (i, m / i)) ?_ ?_ ?_
    · intro i hi
      rw [𝒿               ] at hi
      rcases hi with ⟨him, hm0⟩
      have hi1 : 1 ≤ i := 𝓲                     him (by omega)
      have hin : i ≤ n := le_trans (𝓩             (by omega) him) hmn
      have hj1 : 1 ≤ m / i := 𝔱           (𝓩             (by omega) him) hi1
      have hjn : m / i ≤ n := le_trans (𝔅               m i) hmn
      have hmul : i * (m / i) = m := 𝓣                   him
      simp only [𝓖                , 𝓶                 , 𝒥             ]
      exact ⟨⟨⟨⟨hi1, hin⟩, ⟨hj1, hjn⟩⟩, by omega⟩, hmul⟩
    · intro i1 _ i2 _ heq
      exact (Prod.mk.inj heq).1
    · intro p hp
      simp only [𝓖                , 𝓶                 , 𝒥             ] at hp
      rcases hp with ⟨⟨⟨⟨hi1, _⟩, ⟨_, _⟩⟩, _⟩, hmul⟩
      refine ⟨p.1, 𝒿.mpr                ⟨⟨p.2, hmul.symm⟩, by omega⟩, ?_⟩
      exact Prod.ext rfl (by rw [← hmul, 𝔗                       p.2 hi1])
  rw [hle_eq]
  apply coeff_mul_of_unitTail
  apply unitTail_prod
  intro p hp
  simp only [𝓖                ] at hp
  exact unitTail_pow (unitTail_one_add_X_pow (by omega : n < p.1 * p.2)) (p.1 * p.2)

lemma coeff_mul_pow_le_eval₂ (P : Polynomial ℕ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (P.coeff k : ℝ) * x ^ k ≤ P.eval₂ (𝔩               ℝ) x := by
  rw [Polynomial.eval₂_eq_sum]
  dsimp [𝔲             ]
  by_cases h0 : P.coeff k = 0
  · rw [h0, 𝔭            , zero_mul]
    exact 𝓓                 (fun e _ => mul_nonneg (𝒵               _) (pow_nonneg hx _))
  · have hmem : k ∈ P.support := 𝔳.mpr                          h0
    exact 𝔙                    (f := fun e => ((P.coeff e : ℕ) : ℝ) * x ^ e)
      (fun e _ => mul_nonneg (𝒵               _) (pow_nonneg hx _)) hmem

lemma log_a_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    𝒞        (OMA.S_oeis_a280541.a n : ℝ) ≤ (n : ℝ) * t + Fsum n t := by
  by_cases ha0 : OMA.S_oeis_a280541.a n = 0
  · rw [ha0, 𝔭            , 𝕗            ]
    have hF : 0 ≤ Fsum n t := by
      dsimp [Fsum]
      refine 𝓓                 (fun m _ => ?_)
      have : 0 ≤ 𝒞        (1 + 𝒜        (-(m : ℝ) * t)) :=
        𝒴               (by linarith [𝒱            (-(m : ℝ) * t)])
      positivity
    positivity
  · have ha_pos : (0 : ℝ) < (OMA.S_oeis_a280541.a n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero ha0
    set x := 𝒜        (-t)
    have hx_pos : 0 < x := 𝒱            (-t)
    have heval : (P_trunc n).eval₂ (𝔩               ℝ) x =
        ∏ m ∈ 𝒢          1 n, (1 + 𝒜        (-(m : ℝ) * t)) ^ (m * (𝒦            m).card) := by
      dsimp [P_trunc]
      rw [Polynomial.eval₂_finsetProd]
      refine 𝓔                 rfl (fun m _ => ?_)
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X_pow]
      congr 2
      dsimp [x]
      rw [← 𝒹               ]
      congr 1; ring
    have hle := coeff_mul_pow_le_eval₂ (P_trunc n) n (le_of_lt hx_pos)
    rw [← a_eq_P_trunc_coeff n, heval] at hle
    have hxn : x ^ n = 𝒜        (-(n : ℝ) * t) := by
      dsimp [x]; rw [← 𝒹               ]; congr 1; ring
    rw [hxn] at hle
    have hlhs_pos : 0 < (OMA.S_oeis_a280541.a n : ℝ) * 𝒜        (-(n : ℝ) * t) := by positivity
    have hlog := 𝒶               hlhs_pos hle
    rw [𝓠            (ne_of_gt ha_pos) (ne_of_gt (𝒱            _)), 𝔬           ] at hlog
    rw [𝔫             (fun m _ => ne_of_gt (pow_pos (by linarith [𝒱            (-(m : ℝ) * t)]) _))] at hlog
    have hrhs : ∑ m ∈ 𝒢          1 n,
          𝒞        ((1 + 𝒜        (-(m : ℝ) * t)) ^ (m * (𝒦            m).card)) = Fsum n t := by
      dsimp [Fsum]
      refine 𝒯                rfl (fun m _ => ?_)
      rw [𝔔           , 𝔚           ]
    rw [hrhs] at hlog
    linarith

/-! ### Section 6: Greedy subset-sum and binomial mode lower bound -/

lemma coeff_mul_ge (P Q : Polynomial ℕ) (r s : ℕ) :
    P.coeff r * Q.coeff s ≤ (P * Q).coeff (r + s) := by
  rw [𝓪                   ]
  have hmem : (r, s) ∈ Finset.HasAntidiagonal.antidiagonal (r + s) := by simp
  exact 𝔙                    (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
    (fun _ _ => 𝔯           _) hmem

lemma coeff_prod_ge (S : Finset ℕ) (f : ℕ → Polynomial ℕ) (w : ℕ → ℕ) :
    ∏ m ∈ S, (f m).coeff (w m) ≤ (∏ m ∈ S, f m).coeff (∑ m ∈ S, w m) := by
  induction S using 𝓽                with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓒                  ha, 𝓒                  ha, 𝒲                 ha]
    exact le_trans (𝓢                   _ ih) (coeff_mul_ge (f a) (∏ m ∈ s, f m) (w a) (∑ m ∈ s, w m))

lemma coeff_one_add_X_pow_pow {m N k : ℕ} (hm : 1 ≤ m) (hk : k ≤ N) :
    ((1 + (𝒰            : Polynomial ℕ) ^ m) ^ N).coeff (m * k) = 𝒷          N k := by
  rw [add_comm, add_pow, 𝔴                         ]
  rw [𝔘                    k]
  · simp only [one_pow, mul_one, ← pow_mul, mul_comm _ (𝒷          N k : Polynomial ℕ)]
    change (𝔢            (𝒷          N k) * (𝒰            : Polynomial ℕ) ^ (m * k)).coeff (m * k) = _
    rw [𝓺                           , if_pos rfl]
  · intro j _ hjk
    simp only [one_pow, mul_one, ← pow_mul, mul_comm _ (𝒷          N j : Polynomial ℕ)]
    change (𝔢            (𝒷          N j) * (𝒰            : Polynomial ℕ) ^ (m * j)).coeff (m * k) = 0
    rw [𝓺                           , if_neg]
    intro heq
    exact hjk (Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) heq.symm)
  · intro hnot
    exfalso
    exact hnot (𝓼.mpr                (by omega))

lemma coeff_zero_one_add_X_pow_pow {m e : ℕ} (hm : 1 ≤ m) :
    ((1 + (𝒰            : Polynomial ℕ) ^ m) ^ e).coeff 0 = 1 := by
  have h := coeff_one_add_X_pow_pow (m := m) (N := e) (k := 0) hm (𝔯           e)
  simpa using h

noncomputable def Q_poly (K : ℕ) : Polynomial ℕ := P_trunc K

def S_cap (K : ℕ) : ℕ :=
  ∑ m ∈ 𝒢          1 K, m ^ 2 * (𝒦            m).card

lemma K_le_S_cap (K : ℕ) : K ≤ S_cap K := by
  dsimp [S_cap]
  calc K = ∑ _m ∈ 𝒢          1 K, 1 := by simp
    _ ≤ ∑ m ∈ 𝒢          1 K, m ^ 2 * (𝒦            m).card := by
        refine 𝒬                 (fun m hm => ?_)
        have hm1 : 1 ≤ m := (𝒥.mp              hm).1
        have hd1 : 1 ≤ (𝒦            m).card :=
          𝔧.mpr               ⟨m, 𝒿.mpr                ⟨dvd_refl m, by omega⟩⟩
        have hsq : 1 ≤ m ^ 2 := by nlinarith
        exact 𝔍              hsq hd1

lemma greedy_coeff_pos (K : ℕ) : ∀ r ≤ S_cap K, 1 ≤ (Q_poly K).coeff r := by
  induction K with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by simp [S_cap] at hr; omega
    subst hr0
    simp [Q_poly, P_trunc]
  | succ K ih =>
    intro r hr
    set m := K + 1
    set N := m * (𝒦            m).card
    have hIcc : 𝒢          1 (K + 1) = insert m (𝒢          1 K) := by
      ext x; simp only [𝒥             , 𝒳                , m]; omega
    have hQ : Q_poly (K + 1) = Q_poly K * (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N := by
      dsimp [Q_poly, P_trunc]
      rw [hIcc, 𝓒                  (by simp [m]), mul_comm]
    have hS : S_cap (K + 1) = S_cap K + m * N := by
      dsimp [S_cap]
      rw [hIcc, 𝒲                 (by simp [m]), add_comm]
      congr 1; dsimp [N]; ring
    rw [hS] at hr
    set q := min N (r / m)
    have hqN : q ≤ N := min_le_left _ _
    have hqm : m * q ≤ r := by
      have h1 : q ≤ r / m := min_le_right _ _
      calc m * q ≤ m * (r / m) := 𝓢                   m h1
        _ ≤ r := 𝔎              r m
    set r' := r - m * q
    have hr'_le : r' ≤ S_cap K := by
      by_cases hcase : r / m ≤ N
      · have hqeq : q = r / m := min_eq_right hcase
        have hrem : r' = r % m := by
          have hdm := 𝔇               r m
          dsimp [r']; rw [hqeq]; omega
        have hlt : r % m < m := 𝔤          r (by omega)
        have hK : K ≤ S_cap K := K_le_S_cap K
        omega
      · have hqeq : q = N := min_eq_left (by omega)
        dsimp [r']; rw [hqeq]; omega
    have hsplit : r' + m * q = r := by omega
    rw [hQ, ← hsplit]
    have hge := coeff_mul_ge (Q_poly K) ((1 + (𝒰            : Polynomial ℕ) ^ m) ^ N) r' (m * q)
    rw [coeff_one_add_X_pow_pow (by omega : 1 ≤ m) hqN] at hge
    have h1 := ih r' hr'_le
    have h2 : 1 ≤ 𝒷          N q := Nat.choose_pos hqN
    exact le_trans (by nlinarith) hge

lemma binom_mode_bound (N : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let k := 𝔓         (((N : ℝ) + 1) * z / (1 + z))
    k ≤ N ∧ (1 + z) ^ N / ((N : ℝ) + 1) ≤ (𝒷          N k : ℝ) * z ^ k := by
  intro k
  have hz_lt : z / (1 + z) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hk_lt : ((N : ℝ) + 1) * z / (1 + z) < (N : ℝ) + 1 := by
    rw [show ((N : ℝ) + 1) * z / (1 + z) = ((N : ℝ) + 1) * (z / (1 + z)) by ring]
    nlinarith
  have hk_le_N : k ≤ N := by
    have : (k : ℝ) < (N : ℝ) + 1 := lt_of_le_of_lt (𝓀            (by positivity)) hk_lt
    have hnat : k < N + 1 := by exact_mod_cast this
    omega
  refine ⟨hk_le_N, ?_⟩
  let b : ℕ → ℝ := fun j => (𝒷          N j : ℝ) * z ^ j
  have hstep_up : ∀ j, j < k → b j ≤ b (j + 1) := by
    intro j hjk
    have hjN : j < N := lt_of_lt_of_le hjk hk_le_N
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * z / (1 + z) := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
      have h2 : (k : ℝ) ≤ ((N : ℝ) + 1) * z / (1 + z) := 𝓀            (by positivity)
      exact le_trans h1 h2
    have hineq : ((j + 1 : ℕ) : ℝ) ≤ ((N - j : ℕ) : ℝ) * z := by
      rw [le_div_iff₀ (by linarith)] at hj1
      rw [𝓱            (le_of_lt hjN)]
      push_cast at hj1 ⊢; linarith
    have hch : (𝒷          N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (𝒷          N j : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast 𝔒                        N j
    dsimp [b]; rw [pow_succ]
    have h1 : (𝒷          N j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤
        (𝒷          N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * z := by
      rw [hch]; nlinarith [𝒵               (α := ℝ) (𝒷          N j)]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hz0) j)
    have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    nlinarith
  have hstep_down : ∀ j, k ≤ j → j < N → b (j + 1) ≤ b j := by
    intro j hkj hjN
    have hj1 : ((N : ℝ) + 1) * z / (1 + z) < ((j + 1 : ℕ) : ℝ) := by
      have hfl := 𝓏                    (((N : ℝ) + 1) * z / (1 + z))
      have : (k : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j + 1)
      linarith
    have hineq : ((N - j : ℕ) : ℝ) * z ≤ ((j + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by linarith)] at hj1
      rw [𝓱            (le_of_lt hjN)]
      push_cast at hj1 ⊢; linarith
    have hch : (𝒷          N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (𝒷          N j : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast 𝔒                        N j
    dsimp [b]; rw [pow_succ]
    have h1 : (𝒷          N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * z ≤
        (𝒷          N j : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      rw [hch]; nlinarith [𝒵               (α := ℝ) (𝒷          N j)]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hz0) j)
    have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    nlinarith
  have hmax : ∀ j ∈ 𝓆            (N + 1), b j ≤ b k := by
    intro j hj
    rw [𝓼               ] at hj
    by_cases hjk : j ≤ k
    · have hup : ∀ d, j + d ≤ k → b j ≤ b (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih => intro hd; exact le_trans (ih (by omega)) (hstep_up (j + d) (by omega))
      simpa [𝔨                 hjk] using hup (k - j) (by omega)
    · push Not at hjk
      have hdn : ∀ d, k + d ≤ N → b (k + d) ≤ b k := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih => intro hd; exact le_trans (hstep_down (k + d) (by omega) (by omega)) (ih (by omega))
      simpa [𝔨                 (le_of_lt hjk)] using hdn (j - k) (by omega)
  have hsum : (1 + z) ^ N = ∑ j ∈ 𝓆            (N + 1), b j := by
    rw [add_comm, add_pow]
    refine 𝒯                rfl (fun j _ => by dsimp [b]; ring)
  have hle : (1 + z) ^ N ≤ ((N : ℝ) + 1) * b k := by
    rw [hsum]
    calc ∑ j ∈ 𝓆            (N + 1), b j
        ≤ ∑ _j ∈ 𝓆            (N + 1), b k := 𝒬                 hmax
      _ = ((N + 1 : ℕ) : ℝ) * b k := by simp
      _ = ((N : ℝ) + 1) * b k := by push_cast; ring
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma log_a_lower_from_t {n K M : ℕ} (hK : 1 ≤ K) (hKM : K < M) (hMn : M ≤ n)
    {t : ℝ} (ht : 0 < t)
    (hμ : μsum M t - μsum K t = (n : ℝ) - (S_cap K : ℝ) / 2)
    (hM2 : (M : ℝ) ^ 2 ≤ (S_cap K : ℝ) / 2) :
    ((n : ℝ) - (S_cap K : ℝ)) * t + (Fsum M t - Fsum K t) - (M : ℝ) * 𝒞        ((M : ℝ) ^ 2 + 1) ≤
      𝒞        (OMA.S_oeis_a280541.a n : ℝ) := by
  let N : ℕ → ℕ := fun m => m * (𝒦            m).card
  let z : ℕ → ℝ := fun m => 𝒜        (-(m : ℝ) * t)
  let k : ℕ → ℕ := fun m => 𝔓         (((N m : ℝ) + 1) * z m / (1 + z m))
  let D : ℕ := ∑ m ∈ 𝒢          (K + 1) M, m * k m
  have hz_bounds : ∀ m ∈ 𝒢          (K + 1) M, 0 < z m ∧ z m < 1 := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (𝒥.mp              hm).1; omega
    have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact ⟨𝒱            _, 𝒸.mpr                   (by nlinarith)⟩
  have hdiff_D : |(D : ℝ) - (μsum M t - μsum K t)| ≤ (M : ℝ) ^ 2 := by
    have hμ_sub : μsum M t - μsum K t =
        ∑ m ∈ 𝒢          (K + 1) M, (m : ℝ) * ((N m : ℝ) * (z m / (1 + z m))) := by
      have hsplit : 𝒢          1 M = 𝒢          1 K ∪ 𝒢          (K + 1) M := by
        ext x; simp only [𝒥             , 𝓧               ]; omega
      have hdisj : Disjoint (𝒢          1 K) (𝒢          (K + 1) M) := by
        rw [𝓚                   ]; intro x h1 h2
        simp only [𝒥             ] at h1 h2; omega
      dsimp [μsum]
      rw [hsplit, 𝔣                hdisj, add_sub_cancel_left]
      refine 𝒯                rfl (fun m _ => by dsimp [N, z]; push_cast; ring)
    rw [hμ_sub]
    dsimp [D]
    rw [𝓰           , ← 𝓂                     ]
    calc |∑ m ∈ 𝒢          (K + 1) M, (((m * k m : ℕ) : ℝ) - (m : ℝ) * ((N m : ℝ) * (z m / (1 + z m))))|
        ≤ ∑ m ∈ 𝒢          (K + 1) M, |((m * k m : ℕ) : ℝ) - (m : ℝ) * ((N m : ℝ) * (z m / (1 + z m)))| :=
          𝓅                         _ _
      _ ≤ ∑ m ∈ 𝒢          (K + 1) M, (m : ℝ) := by
          refine 𝒬                 (fun m hm => ?_)
          have hz0 := (hz_bounds m hm).1
          have hfl1 : (k m : ℝ) ≤ ((N m : ℝ) + 1) * z m / (1 + z m) := 𝓀            (by positivity)
          have hfl2 : ((N m : ℝ) + 1) * z m / (1 + z m) < (k m : ℝ) + 1 := 𝓏                    _
          have hz_le1 : z m / (1 + z m) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have hka : |(k m : ℝ) - (N m : ℝ) * (z m / (1 + z m))| ≤ 1 := by
            rw [abs_le]
            have hrew : ((N m : ℝ) + 1) * z m / (1 + z m) =
                (N m : ℝ) * (z m / (1 + z m)) + z m / (1 + z m) := by ring
            rw [hrew] at hfl1 hfl2
            have hz_nn : 0 ≤ z m / (1 + z m) := by positivity
            constructor <;> linarith
          rw [𝔚           , ← mul_sub, abs_mul, abs_of_nonneg (𝒵               m)]
          nlinarith
      _ ≤ ∑ _m ∈ 𝒢          (K + 1) M, (M : ℝ) := by
          refine 𝒬                 (fun m hm => ?_)
          exact_mod_cast (𝒥.mp              hm).2
      _ ≤ (M : ℝ) ^ 2 := by
          rw [𝓍               , 𝓥           , nsmul_eq_mul]
          have hcard : ((M + 1 - (K + 1) : ℕ) : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast (by omega : M + 1 - (K + 1) ≤ M)
          nlinarith
  rw [hμ] at hdiff_D
  have hD_bounds := abs_le.mp hdiff_D
  have hD_le_n : D ≤ n := by
    have : (D : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hD_ge : (n : ℝ) - (S_cap K : ℝ) ≤ (D : ℝ) := by linarith
  set R := n - D
  have hR_le : R ≤ S_cap K := by
    have : (R : ℝ) ≤ (S_cap K : ℝ) := by
      rw [𝓱            hD_le_n]; linarith
    exact_mod_cast this
  have hQ_ge : 1 ≤ (Q_poly K).coeff R := greedy_coeff_pos K R hR_le
  have hP_split : P_trunc n =
      Q_poly K *
        (∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m) *
        (∏ m ∈ 𝒢          (M + 1) n, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m) := by
    have hs1 : 𝒢          1 n = 𝒢          1 M ∪ 𝒢          (M + 1) n := by
      ext x; simp only [𝒥             , 𝓧               ]; omega
    have hd1 : Disjoint (𝒢          1 M) (𝒢          (M + 1) n) := by
      rw [𝓚                   ]; intro x h1 h2
      simp only [𝒥             ] at h1 h2; omega
    have hs2 : 𝒢          1 M = 𝒢          1 K ∪ 𝒢          (K + 1) M := by
      ext x; simp only [𝒥             , 𝓧               ]; omega
    have hd2 : Disjoint (𝒢          1 K) (𝒢          (K + 1) M) := by
      rw [𝓚                   ]; intro x h1 h2
      simp only [𝒥             ] at h1 h2; omega
    dsimp [P_trunc, Q_poly, N]
    rw [hs1, 𝔡                 hd1, hs2, 𝔡                 hd2]
  have htail0 : (∏ m ∈ 𝒢          (M + 1) n, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m).coeff 0 = 1 := by
    have h1 : ∀ S : Finset ℕ, (∀ m ∈ S, 1 ≤ m) →
        (∏ m ∈ S, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m).coeff 0 = 1 := by
      intro S
      induction S using 𝓽                with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [𝓒                  ha, 𝔀                        ,
          coeff_zero_one_add_X_pow_pow (hs a (𝔐                      a s)),
          ih (fun m hm => hs m (𝔊                        hm)), mul_one]
    exact h1 _ (fun m hm => by have := (𝒥.mp              hm).1; omega)
  have ha_ge_nat : ∏ m ∈ 𝒢          (K + 1) M, 𝒷          (N m) (k m) ≤ OMA.S_oeis_a280541.a n := by
    rw [a_eq_P_trunc_coeff, hP_split]
    have hstep1 : (Q_poly K * ∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m).coeff n ≤
        (Q_poly K * (∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m) *
          (∏ m ∈ 𝒢          (M + 1) n, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m)).coeff n := by
      have h := coeff_mul_ge
        (Q_poly K * ∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m)
        (∏ m ∈ 𝒢          (M + 1) n, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m) n 0
      simpa [htail0] using h
    have hstep2 : (Q_poly K).coeff R *
          (∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m).coeff D ≤
        (Q_poly K * ∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m).coeff n := by
      have h := coeff_mul_ge (Q_poly K)
        (∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m) R D
      rwa [show R + D = n by omega] at h
    have hstep3 : ∏ m ∈ 𝒢          (K + 1) M, 𝒷          (N m) (k m) ≤
        (∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m).coeff D := by
      have h := coeff_prod_ge (𝒢          (K + 1) M)
        (fun m => (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m) (fun m => m * k m)
      have heq : ∏ m ∈ 𝒢          (K + 1) M,
            ((1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m).coeff (m * k m) =
          ∏ m ∈ 𝒢          (K + 1) M, 𝒷          (N m) (k m) := by
        refine 𝓔                 rfl (fun m hm => ?_)
        have hm1 : 1 ≤ m := by have := (𝒥.mp              hm).1; omega
        have hkN := (binom_mode_bound (N m) (hz_bounds m hm).1 (hz_bounds m hm).2).1
        exact coeff_one_add_X_pow_pow hm1 hkN
      rwa [heq] at h
    calc ∏ m ∈ 𝒢          (K + 1) M, 𝒷          (N m) (k m)
        = 1 * ∏ m ∈ 𝒢          (K + 1) M, 𝒷          (N m) (k m) := (one_mul _).symm
      _ ≤ (Q_poly K).coeff R *
            (∏ m ∈ 𝒢          (K + 1) M, (1 + (𝒰            : Polynomial ℕ) ^ m) ^ N m).coeff D :=
          𝔍              hQ_ge hstep3
      _ ≤ _ := le_trans hstep2 hstep1
  have ha_ge_real : ∏ m ∈ 𝒢          (K + 1) M, ((1 + z m) ^ N m / ((N m : ℝ) + 1)) ≤
      (OMA.S_oeis_a280541.a n : ℝ) * 𝒜        (-(D : ℝ) * t) := by
    have hexp_prod : 𝒜        (-(D : ℝ) * t) = ∏ m ∈ 𝒢          (K + 1) M, (z m) ^ (k m) := by
      dsimp [D, z]
      rw [𝓰           , neg_mul, 𝓌             , ← 𝕀                     , 𝕚           ]
      refine 𝓔                 rfl (fun m _ => ?_)
      rw [← 𝒹               ]; congr 1; push_cast; ring
    rw [hexp_prod]
    calc ∏ m ∈ 𝒢          (K + 1) M, ((1 + z m) ^ N m / ((N m : ℝ) + 1))
        ≤ ∏ m ∈ 𝒢          (K + 1) M, ((𝒷          (N m) (k m) : ℝ) * (z m) ^ (k m)) := by
          refine 𝕌                   (fun m hm => by have := (hz_bounds m hm).1; positivity) (fun m hm => ?_)
          exact (binom_mode_bound (N m) (hz_bounds m hm).1 (hz_bounds m hm).2).2
      _ = (∏ m ∈ 𝒢          (K + 1) M, (𝒷          (N m) (k m) : ℝ)) *
            (∏ m ∈ 𝒢          (K + 1) M, (z m) ^ (k m)) := 𝕊                      
      _ ≤ (OMA.S_oeis_a280541.a n : ℝ) * (∏ m ∈ 𝒢          (K + 1) M, (z m) ^ (k m)) := by
          apply mul_le_mul_of_nonneg_right _ (𝕆                  (fun m hm => pow_nonneg (le_of_lt (hz_bounds m hm).1) _))
          rw [← Nat.cast_prod]
          exact_mod_cast ha_ge_nat
  have hlhs_pos : 0 < ∏ m ∈ 𝒢          (K + 1) M, ((1 + z m) ^ N m / ((N m : ℝ) + 1)) :=
    𝕄               (fun m hm => by have := (hz_bounds m hm).1; positivity)
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a280541.a n : ℝ) := by
    have hprod_pos : 0 < (OMA.S_oeis_a280541.a n : ℝ) * 𝒜        (-(D : ℝ) * t) :=
      lt_of_lt_of_le hlhs_pos ha_ge_real
    have := 𝒱            (-(D : ℝ) * t)
    nlinarith
  have hlog := 𝒶               hlhs_pos ha_ge_real
  rw [𝓠            (ne_of_gt ha_pos) (ne_of_gt (𝒱            _)), 𝔬           ] at hlog
  rw [𝔫             (fun m hm => ne_of_gt (by have := (hz_bounds m hm).1; positivity))] at hlog
  have hlog_lhs : ∑ m ∈ 𝒢          (K + 1) M, 𝒞        ((1 + z m) ^ N m / ((N m : ℝ) + 1)) =
      (Fsum M t - Fsum K t) - ∑ m ∈ 𝒢          (K + 1) M, 𝒞        ((N m : ℝ) + 1) := by
    have hsplit : 𝒢          1 M = 𝒢          1 K ∪ 𝒢          (K + 1) M := by
      ext x; simp only [𝒥             , 𝓧               ]; omega
    have hdisj : Disjoint (𝒢          1 K) (𝒢          (K + 1) M) := by
      rw [𝓚                   ]; intro x h1 h2
      simp only [𝒥             ] at h1 h2; omega
    have hFsub : Fsum M t - Fsum K t =
        ∑ m ∈ 𝒢          (K + 1) M, (N m : ℝ) * 𝒞        (1 + z m) := by
      dsimp [Fsum]
      rw [hsplit, 𝔣                hdisj, add_sub_cancel_left]
      refine 𝒯                rfl (fun m _ => by dsimp [N, z]; push_cast; ring)
    rw [hFsub, ← 𝓂                     ]
    refine 𝒯                rfl (fun m hm => ?_)
    have hz0 := (hz_bounds m hm).1
    rw [𝓬            (ne_of_gt (pow_pos (by linarith) _)) (by positivity), 𝔔           ]
  have hlog_N_le : ∑ m ∈ 𝒢          (K + 1) M, 𝒞        ((N m : ℝ) + 1) ≤
      (M : ℝ) * 𝒞        ((M : ℝ) ^ 2 + 1) := by
    calc ∑ m ∈ 𝒢          (K + 1) M, 𝒞        ((N m : ℝ) + 1)
        ≤ ∑ _m ∈ 𝒢          (K + 1) M, 𝒞        ((M : ℝ) ^ 2 + 1) := by
          refine 𝒬                 (fun m hm => ?_)
          have hm1 : 1 ≤ m := by have := (𝒥.mp              hm).1; omega
          have hmM : m ≤ M := (𝒥.mp              hm).2
          have hd_le : (𝒦            m).card ≤ m := by
            have hsub : 𝒦            m ⊆ 𝒢          1 m := by
              intro d hd
              rw [𝒿               ] at hd
              rw [𝒥             ]
              exact ⟨𝓲                     hd.1 (by omega), 𝓩             (by omega) hd.1⟩
            calc (𝒦            m).card ≤ (𝒢          1 m).card := 𝕐                   hsub
              _ = m := by rw [𝓥           ]; omega
          have hNm : (N m : ℝ) ≤ (M : ℝ) ^ 2 := by
            have hnat : N m ≤ M ^ 2 := by
              dsimp [N]
              calc m * (𝒦            m).card ≤ m * m := 𝓢                   m hd_le
                _ ≤ M * M := 𝔍              hmM hmM
                _ = M ^ 2 := (sq M).symm
            exact_mod_cast hnat
          exact 𝒶               (by positivity) (by linarith)
      _ = ((M + 1 - (K + 1) : ℕ) : ℝ) * 𝒞        ((M : ℝ) ^ 2 + 1) := by
          rw [𝓍               , 𝓥           , nsmul_eq_mul]
      _ ≤ (M : ℝ) * 𝒞        ((M : ℝ) ^ 2 + 1) := by
          have hcard : ((M + 1 - (K + 1) : ℕ) : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast (by omega : M + 1 - (K + 1) ≤ M)
          have hlog0 : 0 ≤ 𝒞        ((M : ℝ) ^ 2 + 1) := 𝒴               (by nlinarith)
          exact mul_le_mul_of_nonneg_right hcard hlog0
  rw [hlog_lhs] at hlog
  have hDt : ((n : ℝ) - (S_cap K : ℝ)) * t ≤ (D : ℝ) * t :=
    mul_le_mul_of_nonneg_right hD_ge (le_of_lt ht)
  linarith

/-! ### Section 7: Bounds on `S_cap K`, `Fsum K`, and `μsum K` -/

lemma sum_inv_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ a ∈ 𝒢          1 K, (1 : ℝ) / (a : ℝ) ≤ 1 + 𝒞        (K : ℝ) := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero => simp
    | succ K =>
      have hIcc : 𝒢          1 (K + 2) = insert (K + 2) (𝒢          1 (K + 1)) := by
        ext x; simp only [𝒥             , 𝒳                ]; omega
      rw [hIcc, 𝒲                 (by simp)]
      have hih := ih (by omega)
      have hstep : (1 : ℝ) / ((K + 2 : ℕ) : ℝ) ≤
          𝒞        ((K + 2 : ℕ) : ℝ) - 𝒞        ((K + 1 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
        rw [← 𝓬            (ne_of_gt h2) (ne_of_gt h1)]
        have hle := 𝓃                          (div_pos h1 h2)
        have hinv : -𝒞        (((K + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ)) =
            𝒞        (((K + 2 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
          rw [← 𝓫           , inv_div]
        have hsub : 1 - ((K + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) = 1 / ((K + 2 : ℕ) : ℝ) := by
          field_simp [ne_of_gt h2]; push_cast; ring
        linarith
      linarith

lemma sum_mul_divisors_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ 𝒢          1 K, (m : ℝ) * ((𝒦            m).card : ℝ) ≤
      (K : ℝ) ^ 2 * (1 + 𝒞        (K : ℝ)) := by
  have hrew : ∑ m ∈ 𝒢          1 K, (m : ℝ) * ((𝒦            m).card : ℝ) =
      ∑ m ∈ 𝒢          1 K, ((𝒦            m).card : ℝ) * (m : ℝ) :=
    𝒯                rfl (fun _ _ => mul_comm _ _)
  rw [hrew, sum_divisors_eq_hyperbola]
  have h1 : ∀ a ∈ 𝒢          1 K,
      ∑ b ∈ 𝒢          1 (K / a), ((a * b : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 / (a : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (𝒥.mp              ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hB : ((K / a : ℕ) : ℝ) ≤ (K : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      have : (K / a) * a ≤ K := by rw [mul_comm]; exact 𝔎              K a
      exact_mod_cast this
    calc ∑ b ∈ 𝒢          1 (K / a), ((a * b : ℕ) : ℝ)
        ≤ ∑ _b ∈ 𝒢          1 (K / a), (a : ℝ) * ((K / a : ℕ) : ℝ) := by
          refine 𝒬                 (fun b hb => ?_)
          rw [𝔚           ]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (𝒥.mp              hb).2) (le_of_lt ha_pos)
      _ = ((K / a : ℕ) : ℝ) * ((a : ℝ) * ((K / a : ℕ) : ℝ)) := by
          rw [𝓍               , 𝓥           , nsmul_eq_mul, 𝔥                 ]
      _ = (a : ℝ) * ((K / a : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ (a : ℝ) * ((K : ℝ) / (a : ℝ)) ^ 2 := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (𝒵               _) hB 2) (le_of_lt ha_pos)
      _ = (K : ℝ) ^ 2 / (a : ℝ) := by field_simp [ne_of_gt ha_pos]
  calc ∑ a ∈ 𝒢          1 K, ∑ b ∈ 𝒢          1 (K / a), ((a * b : ℕ) : ℝ)
      ≤ ∑ a ∈ 𝒢          1 K, (K : ℝ) ^ 2 / (a : ℝ) := 𝒬                 h1
    _ = (K : ℝ) ^ 2 * ∑ a ∈ 𝒢          1 K, (1 : ℝ) / (a : ℝ) := by
        rw [𝒾             ]
        refine 𝒯                rfl (fun a _ => by ring)
    _ ≤ (K : ℝ) ^ 2 * (1 + 𝒞        (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_le K hK) (sq_nonneg _)

lemma Fsum_K_le (K : ℕ) (hK : 1 ≤ K) {t : ℝ} (ht : 0 < t) :
    Fsum K t ≤ (K : ℝ) ^ 2 * (1 + 𝒞        (K : ℝ)) := by
  have hlog2 : 𝒞        2 ≤ 1 := by
    linarith [𝓃                          (by norm_num : (0 : ℝ) < 2)]
  calc Fsum K t
      ≤ ∑ m ∈ 𝒢          1 K, (m : ℝ) * ((𝒦            m).card : ℝ) * 1 := by
        dsimp [Fsum]
        refine 𝒬                 (fun m hm => ?_)
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (𝒥.mp              hm).1
        have hexp : 𝒜        (-(m : ℝ) * t) ≤ 1 :=
          𝕜.mpr                   (by nlinarith)
        have hlog : 𝒞        (1 + 𝒜        (-(m : ℝ) * t)) ≤ 1 := by
          exact le_trans (𝒶               (by linarith [𝒱            (-(m : ℝ) * t)]) (by linarith)) hlog2
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ∑ m ∈ 𝒢          1 K, (m : ℝ) * ((𝒦            m).card : ℝ) := by simp
    _ ≤ (K : ℝ) ^ 2 * (1 + 𝒞        (K : ℝ)) := sum_mul_divisors_le K hK

lemma S_cap_le (K : ℕ) (hK : 1 ≤ K) :
    (S_cap K : ℝ) ≤ (K : ℝ) ^ 3 * (1 + 𝒞        (K : ℝ)) := by
  dsimp [S_cap]
  rw [𝓰           ]
  calc ∑ m ∈ 𝒢          1 K, ((m ^ 2 * (𝒦            m).card : ℕ) : ℝ)
      ≤ ∑ m ∈ 𝒢          1 K, (K : ℝ) * ((m : ℝ) * ((𝒦            m).card : ℝ)) := by
        refine 𝒬                 (fun m hm => ?_)
        have hmK : (m : ℝ) ≤ K := by exact_mod_cast (𝒥.mp              hm).2
        push_cast
        have hsq : (m : ℝ) ^ 2 ≤ (K : ℝ) * (m : ℝ) := by nlinarith [𝒵               (α := ℝ) m]
        calc (m : ℝ) ^ 2 * ((𝒦            m).card : ℝ)
            ≤ ((K : ℝ) * (m : ℝ)) * ((𝒦            m).card : ℝ) :=
              mul_le_mul_of_nonneg_right hsq (𝒵               _)
          _ = (K : ℝ) * ((m : ℝ) * ((𝒦            m).card : ℝ)) := by ring
    _ = (K : ℝ) * ∑ m ∈ 𝒢          1 K, (m : ℝ) * ((𝒦            m).card : ℝ) := by
        rw [← 𝒾             ]
    _ ≤ (K : ℝ) * ((K : ℝ) ^ 2 * (1 + 𝒞        (K : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_mul_divisors_le K hK) (𝒵               _)
    _ = (K : ℝ) ^ 3 * (1 + 𝒞        (K : ℝ)) := by ring

lemma μsum_le_S_cap (K : ℕ) (t : ℝ) :
    μsum K t ≤ (S_cap K : ℝ) := by
  dsimp [μsum, S_cap]
  rw [𝓰           ]
  refine 𝒬                 (fun m _ => ?_)
  have h1 : 𝒜        (-(m : ℝ) * t) / (1 + 𝒜        (-(m : ℝ) * t)) ≤ 1 := by
    rw [div_le_one (by linarith [𝒱            (-(m : ℝ) * t)])]
    linarith
  push_cast
  exact mul_le_of_le_one_right (by positivity) h1

lemma cube_le_three_S_cap (K : ℕ) :
    (K : ℝ) ^ 3 ≤ 3 * (S_cap K : ℝ) := by
  have hsq : (K : ℝ) ^ 3 ≤ 3 * ∑ m ∈ 𝒢          1 K, (m : ℝ) ^ 2 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 𝒢          1 (K + 1) = insert (K + 1) (𝒢          1 K) by
        ext x; simp only [𝒥             , 𝒳                ]; omega]
      rw [𝒲                 (by simp)]
      push_cast
      nlinarith [𝒵               (α := ℝ) K]
  have hle : ∑ m ∈ 𝒢          1 K, (m : ℝ) ^ 2 ≤ (S_cap K : ℝ) := by
    dsimp [S_cap]
    rw [𝓰           ]
    refine 𝒬                 (fun m hm => ?_)
    have hm1 : 1 ≤ m := (𝒥.mp              hm).1
    have hd1 : 1 ≤ (𝒦            m).card :=
      𝔧.mpr               ⟨m, 𝒿.mpr                ⟨dvd_refl m, by omega⟩⟩
    have hd1r : (1 : ℝ) ≤ (𝒦            m).card := by exact_mod_cast hd1
    push_cast
    nlinarith [sq_nonneg (m : ℝ)]
  linarith

/-! ### Section 8: Asymptotic equivalence via saddle point and IVT -/

noncomputable def L (n : ℕ) : ℝ :=
  3 * ζ3 ^ ((1 : ℝ) / 3) * 𝒞        (n : ℝ) ^ ((1 : ℝ) / 3) *
    (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((4 : ℝ) / 3)

noncomputable def t0 (n : ℕ) : ℝ :=
  ((1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3)

lemma t0_pos {n : ℕ} (hn : 3 ≤ n) : 0 < t0 n := by
  dsimp [t0]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < 𝒞        (n : ℝ) := 𝓐            hn1
  have hz := zeta3_pos
  exact 𝒻                    (by positivity) _

lemma t0_cube {n : ℕ} (hn : 3 ≤ n) :
    (t0 n) ^ 3 = (1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) / (n : ℝ) := by
  dsimp [t0]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < 𝒞        (n : ℝ) := 𝓐            hn1
  have hz := zeta3_pos
  have hbase : 0 ≤ (1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) / (n : ℝ) := by positivity
  rw [← 𝓋                , ← 𝓑             hbase]
  norm_num

lemma L_eq_three_halves_mul_n_t0 {n : ℕ} (hn : 3 ≤ n) :
    L n = (3 / 2 : ℝ) * (n : ℝ) * t0 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < 𝒞        (n : ℝ) := 𝓐            hn1
  have hz := zeta3_pos
  have ht0 : t0 n = (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * ζ3 ^ ((1 : ℝ) / 3) *
      𝒞        (n : ℝ) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp [t0]
    rw [𝕝             (by positivity) (le_of_lt hn_pos),
      𝓸             (by positivity) (le_of_lt hlog),
      𝓸             (by norm_num) (le_of_lt hz)]
  have hn_pow : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hne : (n : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (𝒻                    hn_pos _)
    rw [div_eq_iff hne, ← 𝓈             hn_pos]
    norm_num
  have htwo : (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
    conv_lhs => arg 1; rw [← 𝓷             (2 : ℝ)]
    rw [← 𝓈             (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hhalf : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) = 1 / (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [one_div, 𝔏             (by norm_num), ← one_div]
  dsimp [L]
  rw [ht0, hhalf]
  have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (𝒻                    (by norm_num) _)
  have hn3ne : (n : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (𝒻                    hn_pos _)
  rw [← htwo, ← hn_pow]
  field_simp [h2ne, hn3ne]

lemma L_pos {n : ℕ} (hn : 3 ≤ n) : 0 < L n := by
  rw [L_eq_three_halves_mul_n_t0 hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact mul_pos (mul_pos (by norm_num) hn_pos) (t0_pos hn)

lemma tendsto_log_div_rpow_nat (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ => 𝒞        (n : ℝ) / (n : ℝ) ^ α) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_t0_zero : Tendsto t0 atTop (𝓝 0) := by
  have hcube : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ζ3 * (𝒞        (n : ℝ) / (n : ℝ) ^ (1 : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_log_div_rpow_nat 1 one_pos).const_mul ((1 / 2 : ℝ) * ζ3)
  have hpow : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) * ζ3 * (𝒞        (n : ℝ) / (n : ℝ) ^ (1 : ℝ))) ^ ((1 : ℝ) / 3))
      atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 3))) :=
    (𝕞                          (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp hcube
  rw [𝕕              (by norm_num)] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp [t0]
  congr 1
  rw [𝓷            ]
  ring

lemma tendsto_log_inv_mul_t0_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => 𝒞        (1 / (c * t0 n)) / 𝒞        (n : ℝ)) atTop (𝓝 ((1 : ℝ) / 3)) := by
  have hlog_top : Tendsto (fun n : ℕ => 𝒞        (n : ℝ)) atTop atTop :=
    𝓯.comp                      tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => 𝒞        (𝒞        (n : ℝ)) / 𝒞        (n : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp hlog_top
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    simp [𝓷            ]
  have hconst : Tendsto (fun n : ℕ => (𝒞        c + (1 / 3 : ℝ) * 𝒞        ((1 / 2 : ℝ) * ζ3)) / 𝒞        (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hlim : Tendsto (fun n : ℕ => (1 / 3 : ℝ) -
      (𝒞        c + (1 / 3 : ℝ) * 𝒞        ((1 / 2 : ℝ) * ζ3)) / 𝒞        (n : ℝ) -
      (1 / 3 : ℝ) * (𝒞        (𝒞        (n : ℝ)) / 𝒞        (n : ℝ)))
      atTop (𝓝 ((1 / 3 : ℝ) - 0 - (1 / 3 : ℝ) * 0)) :=
    (tendsto_const_nhds.sub hconst).sub (hloglog.const_mul (1 / 3 : ℝ))
  rw [show (1 / 3 : ℝ) - 0 - (1 / 3 : ℝ) * 0 = 1 / 3 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < 𝒞        (n : ℝ) := 𝓐            (by exact_mod_cast (by omega : 1 < n))
  have ht_pos : 0 < t0 n := t0_pos hn
  have hz := zeta3_pos
  have hlog_t0 : 𝒞        (t0 n) =
      (1 / 3 : ℝ) * (𝒞        ((1 / 2 : ℝ) * ζ3) + 𝒞        (𝒞        (n : ℝ)) - 𝒞        (n : ℝ)) := by
    dsimp [t0]
    rw [𝕘             (by positivity),
      𝓬            (by positivity) (ne_of_gt hn_pos),
      𝓠            (by positivity) (ne_of_gt hlog_pos)]
  have hlog_inv : 𝒞        (1 / (c * t0 n)) = -𝒞        c - 𝒞        (t0 n) := by
    rw [one_div, 𝓫           , 𝓠            (ne_of_gt hc) (ne_of_gt ht_pos)]
    ring
  rw [hlog_inv, hlog_t0]
  field_simp [ne_of_gt hlog_pos]
  ring

lemma tendsto_Fsum_div {M : ℕ → ℕ} {t : ℕ → ℝ}
    (ht_pos : ∀ᶠ n in atTop, 0 < t n)
    (ht_zero : Tendsto t atTop (𝓝 0))
    (hM_ge2 : ∀ᶠ n in atTop, 2 ≤ M n)
    (hMt_top : Tendsto (fun n => (M n : ℝ) * t n) atTop atTop) :
    Tendsto (fun n => Fsum (M n) (t n) / (𝒞        (1 / t n) / (t n) ^ 2))
      atTop (𝓝 ((3 / 4 : ℝ) * ζ3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hR_ev1 : ∀ᶠ R : ℕ in atTop, |altCubeSum R - (3 / 4 : ℝ) * ζ3| < ε / 4 := by
    have h := (Metric.tendsto_atTop.mp tendsto_altCubeSum) (ε / 4) (by linarith)
    rcases h with ⟨R0, hR0⟩
    filter_upwards [eventually_ge_atTop R0] with R hR
    simpa [𝓮           ] using hR0 R hR
  have hR_ev2 : ∀ᶠ R : ℕ in atTop, (1 : ℝ) / ((R : ℝ) + 1) ^ 3 < ε / 4 := by
    have hlim : Tendsto (fun R : ℕ => (1 : ℝ) / ((R : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℕ => ((R : ℝ) + 1) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop h1
    exact hlim.eventually (gt_mem_nhds (by linarith))
  have hR_ex : ∃ R : ℕ, 1 ≤ R ∧ |altCubeSum R - (3 / 4 : ℝ) * ζ3| < ε / 4 ∧
      (1 : ℝ) / ((R : ℝ) + 1) ^ 3 < ε / 4 :=
    ((eventually_ge_atTop 1).and (hR_ev1.and hR_ev2)).exists
  rcases hR_ex with ⟨R, hR1, hR_alt, hR_tail⟩
  have hlog_top : Tendsto (fun n => 𝒞        (1 / t n)) atTop atTop := by
    have hinv : Tendsto (fun n => 1 / t n) atTop atTop := by
      have ht_nhds : Tendsto t atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero ht_pos
      simpa [one_div, 𝓵                ] using tendsto_inv_nhdsGT_zero.comp ht_nhds
    exact 𝓯.comp                      hinv
  have h1_ev : ∀ᶠ n in atTop, ((R : ℝ) * (𝒞        (R : ℝ) + 3) + 3) / 𝒞        (1 / t n) < ε / 4 :=
    (tendsto_const_nhds.div_atTop hlog_top).eventually (gt_mem_nhds (by linarith))
  have h2_ev : ∀ᶠ n in atTop, 6 * (R : ℝ) / ((M n : ℝ) * t n) < ε / 4 :=
    (tendsto_const_nhds.div_atTop hMt_top).eventually (gt_mem_nhds (by linarith))
  have h3_ev : ∀ᶠ n in atTop, t n ≤ 1 / 2 :=
    ht_zero.eventually (ge_mem_nhds (by norm_num))
  have h4_ev : ∀ᶠ n in atTop, 12 ≤ (M n : ℝ) * t n :=
    hMt_top.eventually (eventually_ge_atTop 12)
  have h5_ev : ∀ᶠ n in atTop, 1 ≤ 𝒞        (1 / t n) :=
    hlog_top.eventually (eventually_ge_atTop 1)
  have hall := ht_pos.and (hM_ge2.and (h1_ev.and (h2_ev.and (h3_ev.and (h4_ev.and h5_ev)))))
  rcases 𝓨.mp                       hall with ⟨N0, hN0⟩
  refine ⟨N0, fun n hn => ?_⟩
  rcases hN0 n hn with ⟨ht0, hM2, h1, h2, ht1, hMt, hlog1⟩
  rw [𝓮           ]
  have hden_pos : 0 < 𝒞        (1 / t n) / (t n) ^ 2 := div_pos (by linarith) (pow_pos ht0 2)
  have hmb := Fsum_master_bound (M n) R hM2 hR1 ht0 ht1 hMt
  have hdiv_mb : |Fsum (M n) (t n) / (𝒞        (1 / t n) / (t n) ^ 2) - altCubeSum R| ≤
      ((R : ℝ) * (𝒞        (R : ℝ) + 3) + 3) / 𝒞        (1 / t n) +
        6 * (R : ℝ) / ((M n : ℝ) * t n) + 1 / ((R : ℝ) + 1) ^ 3 := by
    have hrew1 : Fsum (M n) (t n) / (𝒞        (1 / t n) / (t n) ^ 2) - altCubeSum R =
        (Fsum (M n) (t n) - altCubeSum R * 𝒞        (1 / t n) / (t n) ^ 2) /
          (𝒞        (1 / t n) / (t n) ^ 2) := by
      field_simp [ne_of_gt hden_pos, ne_of_gt ht0, ne_of_gt (by linarith : 0 < 𝒞        (1 / t n))]
    rw [hrew1, abs_div, abs_of_pos hden_pos]
    have hdiv := div_le_div_of_nonneg_right hmb (le_of_lt hden_pos)
    have hrew2 : (((R : ℝ) * (𝒞        (R : ℝ) + 3) + 3) +
          (6 * (R : ℝ) / ((M n : ℝ) * t n) + 1 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t n)) /
          (t n) ^ 2 / (𝒞        (1 / t n) / (t n) ^ 2) =
        ((R : ℝ) * (𝒞        (R : ℝ) + 3) + 3) / 𝒞        (1 / t n) +
          6 * (R : ℝ) / ((M n : ℝ) * t n) + 1 / ((R : ℝ) + 1) ^ 3 := by
      field_simp [ne_of_gt ht0, ne_of_gt (by linarith : 0 < 𝒞        (1 / t n))]
      ring
    linarith
  have htri := abs_sub_le (Fsum (M n) (t n) / (𝒞        (1 / t n) / (t n) ^ 2))
    (altCubeSum R) ((3 / 4 : ℝ) * ζ3)
  linarith

lemma tendsto_μsum_div {M : ℕ → ℕ} {t : ℕ → ℝ}
    (ht_pos : ∀ᶠ n in atTop, 0 < t n)
    (ht_zero : Tendsto t atTop (𝓝 0))
    (hM_ge2 : ∀ᶠ n in atTop, 2 ≤ M n)
    (hMt_top : Tendsto (fun n => (M n : ℝ) * t n) atTop atTop) :
    Tendsto (fun n => μsum (M n) (t n) / (𝒞        (1 / t n) / (t n) ^ 3))
      atTop (𝓝 ((3 / 2 : ℝ) * ζ3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hR_ev1 : ∀ᶠ R : ℕ in atTop, |2 * altCubeSum R - (3 / 2 : ℝ) * ζ3| < ε / 4 := by
    have hlim : Tendsto (fun R : ℕ => 2 * altCubeSum R) atTop (𝓝 ((3 / 2 : ℝ) * ζ3)) := by
      have h := tendsto_altCubeSum.const_mul 2
      rwa [show 2 * ((3 / 4 : ℝ) * ζ3) = (3 / 2 : ℝ) * ζ3 by ring] at h
    rcases (Metric.tendsto_atTop.mp hlim) (ε / 4) (by linarith) with ⟨R0, hR0⟩
    filter_upwards [eventually_ge_atTop R0] with R hR
    simpa [𝓮           ] using hR0 R hR
  have hR_ev2 : ∀ᶠ R : ℕ in atTop, (2 : ℝ) / ((R : ℝ) + 1) ^ 3 < ε / 4 := by
    have hlim : Tendsto (fun R : ℕ => (2 : ℝ) / ((R : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℕ => ((R : ℝ) + 1) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop h1
    exact hlim.eventually (gt_mem_nhds (by linarith))
  have hR_ex : ∃ R : ℕ, 1 ≤ R ∧ |2 * altCubeSum R - (3 / 2 : ℝ) * ζ3| < ε / 4 ∧
      (2 : ℝ) / ((R : ℝ) + 1) ^ 3 < ε / 4 :=
    ((eventually_ge_atTop 1).and (hR_ev1.and hR_ev2)).exists
  rcases hR_ex with ⟨R, hR1, hR_alt, hR_tail⟩
  have hlog_top : Tendsto (fun n => 𝒞        (1 / t n)) atTop atTop := by
    have hinv : Tendsto (fun n => 1 / t n) atTop atTop := by
      have ht_nhds : Tendsto t atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero ht_pos
      simpa [one_div, 𝓵                ] using tendsto_inv_nhdsGT_zero.comp ht_nhds
    exact 𝓯.comp                      hinv
  have h1_ev : ∀ᶠ n in atTop, ((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + 101) / 𝒞        (1 / t n) < ε / 4 :=
    (tendsto_const_nhds.div_atTop hlog_top).eventually (gt_mem_nhds (by linarith))
  have h2_ev : ∀ᶠ n in atTop, 216 * (R : ℝ) / ((M n : ℝ) * t n) < ε / 4 :=
    (tendsto_const_nhds.div_atTop hMt_top).eventually (gt_mem_nhds (by linarith))
  have h3_ev : ∀ᶠ n in atTop, t n ≤ 1 / 2 :=
    ht_zero.eventually (ge_mem_nhds (by norm_num))
  have h4_ev : ∀ᶠ n in atTop, 216 ≤ (M n : ℝ) * t n :=
    hMt_top.eventually (eventually_ge_atTop 216)
  have h5_ev : ∀ᶠ n in atTop, 1 ≤ 𝒞        (1 / t n) :=
    hlog_top.eventually (eventually_ge_atTop 1)
  have hall := ht_pos.and (hM_ge2.and (h1_ev.and (h2_ev.and (h3_ev.and (h4_ev.and h5_ev)))))
  rcases 𝓨.mp                       hall with ⟨N0, hN0⟩
  refine ⟨N0, fun n hn => ?_⟩
  rcases hN0 n hn with ⟨ht0, hM2, h1, h2, ht1, hMt, hlog1⟩
  rw [𝓮           ]
  have hden_pos : 0 < 𝒞        (1 / t n) / (t n) ^ 3 := div_pos (by linarith) (pow_pos ht0 3)
  have hmb := μsum_master_bound (M n) R hM2 hR1 ht0 ht1 hMt
  have hdiv_mb : |μsum (M n) (t n) / (𝒞        (1 / t n) / (t n) ^ 3) - 2 * altCubeSum R| ≤
      ((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + 101) / 𝒞        (1 / t n) +
        216 * (R : ℝ) / ((M n : ℝ) * t n) + 2 / ((R : ℝ) + 1) ^ 3 := by
    have hrew1 : μsum (M n) (t n) / (𝒞        (1 / t n) / (t n) ^ 3) - 2 * altCubeSum R =
        (μsum (M n) (t n) - 2 * altCubeSum R * 𝒞        (1 / t n) / (t n) ^ 3) /
          (𝒞        (1 / t n) / (t n) ^ 3) := by
      field_simp [ne_of_gt hden_pos, ne_of_gt ht0, ne_of_gt (by linarith : 0 < 𝒞        (1 / t n))]
    rw [hrew1, abs_div, abs_of_pos hden_pos]
    have hdiv := div_le_div_of_nonneg_right hmb (le_of_lt hden_pos)
    have hrew2 : (((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + 101) +
          (216 * (R : ℝ) / ((M n : ℝ) * t n) + 2 / ((R : ℝ) + 1) ^ 3) * 𝒞        (1 / t n)) /
          (t n) ^ 3 / (𝒞        (1 / t n) / (t n) ^ 3) =
        ((R : ℝ) * (2 * 𝒞        (R : ℝ) + 101) + 101) / 𝒞        (1 / t n) +
          216 * (R : ℝ) / ((M n : ℝ) * t n) + 2 / ((R : ℝ) + 1) ^ 3 := by
      field_simp [ne_of_gt ht0, ne_of_gt (by linarith : 0 < 𝒞        (1 / t n))]
      ring
    linarith
  have htri := abs_sub_le (μsum (M n) (t n) / (𝒞        (1 / t n) / (t n) ^ 3))
    (2 * altCubeSum R) ((3 / 2 : ℝ) * ζ3)
  linarith

lemma tendsto_Fsum_mul_t0_div {M : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hM_ge2 : ∀ᶠ n in atTop, 2 ≤ M n)
    (hMt_top : Tendsto (fun n => (M n : ℝ) * t0 n) atTop atTop) :
    Tendsto (fun n => Fsum (M n) (c * t0 n) / ((n : ℝ) * t0 n))
      atTop (𝓝 (1 / (2 * c ^ 2))) := by
  have ht_pos : ∀ᶠ n in atTop, 0 < c * t0 n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact mul_pos hc (t0_pos hn)
  have ht_zero : Tendsto (fun n => c * t0 n) atTop (𝓝 0) := by
    simpa using tendsto_t0_zero.const_mul c
  have hMt_c : Tendsto (fun n => (M n : ℝ) * (c * t0 n)) atTop atTop := by
    have h := hMt_top.const_mul_atTop hc
    refine h.congr (fun n => by ring)
  have hF := tendsto_Fsum_div ht_pos ht_zero hM_ge2 hMt_c
  have hlog := tendsto_log_inv_mul_t0_div_log hc
  have hprod := (hF.mul hlog).mul_const (2 / (c ^ 2 * ζ3))
  have hlim : (3 / 4 : ℝ) * ζ3 * (1 / 3 : ℝ) * (2 / (c ^ 2 * ζ3)) = 1 / (2 * c ^ 2) := by
    have hz := ne_of_gt zeta3_pos
    have hc0 := ne_of_gt hc
    field_simp [hz, hc0]; ring
  rw [hlim] at hprod
  have hlog_inv_pos : ∀ᶠ n in atTop, 0 < 𝒞        (1 / (c * t0 n)) := by
    have ht_half : ∀ᶠ n in atTop, c * t0 n < 1 := ht_zero.eventually (gt_mem_nhds one_pos)
    filter_upwards [ht_pos, ht_half] with n h1 h2
    exact 𝓐            (by rw [lt_div_iff₀ h1]; linarith)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hlog_inv_pos] with n hn hlinv
  have ht := ne_of_gt (t0_pos hn)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog0 : 𝒞        (n : ℝ) ≠ 0 := ne_of_gt (𝓐            (by exact_mod_cast (by omega : 1 < n)))
  have hcube := t0_cube hn
  have hhz := ne_of_gt zeta3_pos
  have hc0 := ne_of_gt hc
  have hli := ne_of_gt hlinv
  have hnt3 : (n : ℝ) * (t0 n) ^ 3 = (1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) := by
    rw [hcube]; field_simp [hn0]
  field_simp [ht, hn0, hlog0, hhz, hc0, hli]
  linear_combination (2 * Fsum (M n) (c * t0 n)) * hnt3

lemma tendsto_μsum_mul_t0_div {M : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hM_ge2 : ∀ᶠ n in atTop, 2 ≤ M n)
    (hMt_top : Tendsto (fun n => (M n : ℝ) * t0 n) atTop atTop) :
    Tendsto (fun n => μsum (M n) (c * t0 n) / (n : ℝ))
      atTop (𝓝 (1 / c ^ 3)) := by
  have ht_pos : ∀ᶠ n in atTop, 0 < c * t0 n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact mul_pos hc (t0_pos hn)
  have ht_zero : Tendsto (fun n => c * t0 n) atTop (𝓝 0) := by
    simpa using tendsto_t0_zero.const_mul c
  have hMt_c : Tendsto (fun n => (M n : ℝ) * (c * t0 n)) atTop atTop := by
    have h := hMt_top.const_mul_atTop hc
    refine h.congr (fun n => by ring)
  have hμ := tendsto_μsum_div ht_pos ht_zero hM_ge2 hMt_c
  have hlog := tendsto_log_inv_mul_t0_div_log hc
  have hprod := (hμ.mul hlog).mul_const (2 / (c ^ 3 * ζ3))
  have hlim : (3 / 2 : ℝ) * ζ3 * (1 / 3 : ℝ) * (2 / (c ^ 3 * ζ3)) = 1 / c ^ 3 := by
    have hz := ne_of_gt zeta3_pos
    have hc0 := ne_of_gt hc
    field_simp [hz, hc0]
  rw [hlim] at hprod
  have hlog_inv_pos : ∀ᶠ n in atTop, 0 < 𝒞        (1 / (c * t0 n)) := by
    have ht_half : ∀ᶠ n in atTop, c * t0 n < 1 := ht_zero.eventually (gt_mem_nhds one_pos)
    filter_upwards [ht_pos, ht_half] with n h1 h2
    exact 𝓐            (by rw [lt_div_iff₀ h1]; linarith)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hlog_inv_pos] with n hn hlinv
  have ht := ne_of_gt (t0_pos hn)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog0 : 𝒞        (n : ℝ) ≠ 0 := ne_of_gt (𝓐            (by exact_mod_cast (by omega : 1 < n)))
  have hcube := t0_cube hn
  have hhz := ne_of_gt zeta3_pos
  have hc0 := ne_of_gt hc
  have hli := ne_of_gt hlinv
  have hnt3 : (n : ℝ) * (t0 n) ^ 3 = (1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) := by
    rw [hcube]; field_simp [hn0]
  field_simp [ht, hn0, hlog0, hhz, hc0, hli]
  linear_combination (2 * μsum (M n) (c * t0 n)) * hnt3

lemma Fsum_antitone (M : ℕ) {t1 t2 : ℝ} (hle : t1 ≤ t2) :
    Fsum M t2 ≤ Fsum M t1 := by
  dsimp [Fsum]
  refine 𝒬                 (fun m _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply 𝒶               (by linarith [𝒱            (-(m : ℝ) * t2)])
  have : 𝒜        (-(m : ℝ) * t2) ≤ 𝒜        (-(m : ℝ) * t1) :=
    𝓜.mpr               (by nlinarith [𝒵               (α := ℝ) m])
  linarith

lemma continuous_μsum (M : ℕ) : Continuous (μsum M) := by
  unfold μsum
  refine continuous_finsetSum _ (fun m _ => ?_)
  refine continuous_const.mul ?_
  refine Continuous.div (𝓁.comp                   (continuous_const.mul continuous_id))
    (continuous_const.add (𝓁.comp                   (continuous_const.mul continuous_id))) ?_
  intro x
  linarith [𝒱            (-(m : ℝ) * x)]

noncomputable def Kseq (n : ℕ) : ℕ := 𝔓         ((n : ℝ) ^ ((1 : ℝ) / 4))
noncomputable def Mseq (n : ℕ) : ℕ := 𝔓         ((n : ℝ) ^ ((7 : ℝ) / 20))

lemma tendsto_rpow_nat_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
  (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop

lemma tendsto_Mseq_mul_t0 :
    Tendsto (fun n : ℕ => (Mseq n : ℝ) * t0 n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 60)) atTop atTop :=
    (tendsto_rpow_nat_atTop (by norm_num)).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop 1000] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ 𝒞        (n : ℝ) := by
    have : 𝒜        1 ≤ (n : ℝ) := by
      have : (n : ℝ) ≥ 1000 := by exact_mod_cast hn
      linarith [𝓹                 ]
    rw [𝔖                      hn_pos]; exact this
  have hhalf_z : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) := by
    have hz1 := zeta3_gt_one
    nlinarith
  have ht0_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ t0 n := by
    dsimp [t0]
    have hbase : (1 / 2 : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hhalf_z (le_of_lt hn_pos)
    have hrpow : ((1 / 2 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) ≤
        ((1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) :=
      𝓻                 (by positivity) hbase (by norm_num)
    have hsplit : ((1 / 2 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) =
        (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [div_eq_mul_inv, 𝓸             (by norm_num) (by positivity),
        𝔏             (le_of_lt hn_pos), ← 𝔪             (le_of_lt hn_pos)]
      congr 2; ring
    have h12 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) := by
      have : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) :=
        𝓾                                (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    rw [hsplit] at hrpow
    have hpos_np : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := 𝔁                (le_of_lt hn_pos) _
    nlinarith
  have hM_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (Mseq n : ℝ) := by
    have hfl := 𝓏                    ((n : ℝ) ^ ((7 : ℝ) / 20))
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := by
      have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (2 : ℝ) ^ (20 : ℝ) ≤ (n : ℝ) ^ (7 : ℝ) := by
        have : (2 : ℝ) ^ (20 : ℕ) ≤ (1000 : ℝ) ^ (7 : ℕ) := by norm_num
        have h7 : (1000 : ℝ) ^ (7 : ℕ) ≤ (n : ℝ) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) h1000 7
        simpa [𝓋                ] using le_trans this h7
      have h20 : ((2 : ℝ) ^ (20 : ℝ)) ^ ((1 : ℝ) / 20) ≤ ((n : ℝ) ^ (7 : ℝ)) ^ ((1 : ℝ) / 20) :=
        𝓻                 (by positivity) hpow (by norm_num)
      rw [← 𝓑             (by norm_num), ← 𝓑             (le_of_lt hn_pos)] at h20
      norm_num at h20
      exact h20
    dsimp [Mseq]; linarith
  have hprod : (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 60) =
      ((1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)) := by
    have hexp : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(1 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 60) := by
      rw [← 𝓈             hn_pos]; norm_num
    linarith [show ((1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)) =
      (1 / 4 : ℝ) * ((n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(1 : ℝ) / 3)) by ring]
  rw [hprod]
  exact mul_le_mul hM_ge ht0_ge (by positivity) (by positivity)

lemma tendsto_n_mul_t0 :
    Tendsto (fun n : ℕ => (n : ℝ) * t0 n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_Mseq_mul_t0
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hM_le : (Mseq n : ℝ) ≤ (n : ℝ) := by
    have hfl : (Mseq n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := 𝓀            (by positivity)
    have hpow : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) ^ (1 : ℝ) :=
      𝓇                                hn_ge1 (by norm_num)
    simpa using le_trans hfl hpow
  exact mul_le_mul_of_nonneg_right hM_le (le_of_lt (t0_pos hn))

lemma eventually_KM_bounds :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Kseq n ∧ Kseq n < Mseq n ∧ Mseq n ≤ n ∧ 2 ≤ Mseq n := by
  have h1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    (tendsto_rpow_nat_atTop (by norm_num)).eventually (eventually_ge_atTop 2)
  have h2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
    (tendsto_rpow_nat_atTop (by norm_num)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 10, h1, h2] with n hn h14 h110
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hK1 : 1 ≤ Kseq n := by
    dsimp [Kseq]
    exact Nat.le_floor (by linarith)
  have hdiff : (n : ℝ) ^ ((1 : ℝ) / 4) + 2 ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := by
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((7 : ℝ) / 20) := by
      rw [← 𝓈             hn_pos]; norm_num
    nlinarith
  have hKM : Kseq n < Mseq n := by
    have hK_le : (Kseq n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := 𝓀            (by positivity)
    have hM_gt : (n : ℝ) ^ ((7 : ℝ) / 20) - 1 < (Mseq n : ℝ) := by
      dsimp [Mseq]
      linarith [𝓏                    ((n : ℝ) ^ ((7 : ℝ) / 20))]
    have hlt : (Kseq n : ℝ) < (Mseq n : ℝ) := by linarith
    exact_mod_cast hlt
  have hMn : Mseq n ≤ n := by
    have hM_le : (Mseq n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := 𝓀            (by positivity)
    have hpow : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) := by
      simpa using 𝓇                                hn_ge1 (by norm_num : (7 : ℝ) / 20 ≤ 1)
    exact_mod_cast le_trans hM_le hpow
  exact ⟨hK1, hKM, hMn, by omega⟩

lemma eventually_Mseq_sq_le_S_cap :
    ∀ᶠ n : ℕ in atTop, (Mseq n : ℝ) ^ 2 ≤ (S_cap (Kseq n) : ℝ) / 2 := by
  have h1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    (tendsto_rpow_nat_atTop (by norm_num)).eventually (eventually_ge_atTop 2)
  have h2 : ∀ᶠ n : ℕ in atTop, (48 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) :=
    (tendsto_rpow_nat_atTop (by norm_num)).eventually (eventually_ge_atTop 48)
  filter_upwards [eventually_ge_atTop 10, h1, h2] with n hn h14 h120
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM2 : (Mseq n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((7 : ℝ) / 10) := by
    have hfl : (Mseq n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := 𝓀            (by positivity)
    have hsq := pow_le_pow_left₀ (𝒵               _) hfl 2
    rw [← 𝓋                 ((n : ℝ) ^ _), ← 𝓑             (le_of_lt hn_pos)] at hsq
    norm_num at hsq; exact hsq
  have hK_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (Kseq n : ℝ) := by
    have hfl := 𝓏                    ((n : ℝ) ^ ((1 : ℝ) / 4))
    dsimp [Kseq]; linarith
  have hK3 : (1 / 8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (Kseq n : ℝ) ^ 3 := by
    have hcube := pow_le_pow_left₀ (by positivity) hK_ge 3
    have hrhs : ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 = (1 / 8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [mul_pow, ← 𝓋                 ((n : ℝ) ^ _), ← 𝓑             (le_of_lt hn_pos)]
      norm_num
    linarith
  have hS_ge : (1 / 48 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (S_cap (Kseq n) : ℝ) / 2 := by
    linarith [cube_le_three_S_cap (Kseq n)]
  have hmul : (n : ℝ) ^ ((7 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 20) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← 𝓈             hn_pos]; norm_num
  have hpos710 : 0 ≤ (n : ℝ) ^ ((7 : ℝ) / 10) := 𝔁                (le_of_lt hn_pos) _
  nlinarith

lemma tendsto_S_cap_div_n :
    Tendsto (fun n : ℕ => (S_cap (Kseq n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ => (1 + 𝒞        (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_nat_atTop (by norm_num))
    have h2 := tendsto_log_div_rpow_nat ((1 : ℝ) / 4) (by norm_num)
    simpa [add_div] using h1.add h2
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with n; positivity
  · filter_upwards [eventually_KM_bounds, eventually_ge_atTop 3] with n ⟨hK1, _, _, _⟩ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hK_le_n : (Kseq n : ℝ) ≤ (n : ℝ) := by
      have hfl : (Kseq n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := 𝓀            (by positivity)
      have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) := by
        simpa using 𝓇                                hn_ge1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      exact le_trans hfl hpow
    have hK3 : (Kseq n : ℝ) ^ 3 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      have hfl : (Kseq n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := 𝓀            (by positivity)
      have hcube := pow_le_pow_left₀ (𝒵               _) hfl 3
      rw [← 𝓋                 ((n : ℝ) ^ _), ← 𝓑             (le_of_lt hn_pos)] at hcube
      norm_num at hcube; exact hcube
    have hlogK : 𝒞        (Kseq n : ℝ) ≤ 𝒞        (n : ℝ) :=
      𝒶               (by exact_mod_cast hK1) hK_le_n
    have hS : (S_cap (Kseq n) : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (1 + 𝒞        (n : ℝ)) := by
      have h1 := S_cap_le (Kseq n) hK1
      have hlog0 : 0 ≤ 1 + 𝒞        (Kseq n : ℝ) := by
        have : 0 ≤ 𝒞        (Kseq n : ℝ) := 𝒴               (by exact_mod_cast hK1)
        linarith
      calc (S_cap (Kseq n) : ℝ)
          ≤ (Kseq n : ℝ) ^ 3 * (1 + 𝒞        (Kseq n : ℝ)) := h1
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (1 + 𝒞        (n : ℝ)) :=
            mul_le_mul hK3 (by linarith) hlog0 (by positivity)
    have hdiv_eq : (n : ℝ) ^ ((3 : ℝ) / 4) * (1 + 𝒞        (n : ℝ)) / (n : ℝ) =
        (1 + 𝒞        (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (𝒻                    hn_pos _)
      have hmul : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) := by
        rw [← 𝓈             hn_pos]; norm_num
      rw [div_eq_div_iff (ne_of_gt hn_pos) hne]
      linear_combination (1 + 𝒞        (n : ℝ)) * hmul
    rw [← hdiv_eq]
    exact div_le_div_of_nonneg_right hS (le_of_lt hn_pos)

lemma tendsto_lower_errors_zero :
    Tendsto (fun n : ℕ =>
      ((Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) +
        (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1)) / ((n : ℝ) * t0 n))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ =>
      2 * (1 + 𝒞        (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 6) +
      2 * (2 * 𝒞        (n : ℝ) + 1) / (n : ℝ) ^ ((19 : ℝ) / 60)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * ((1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 6) +
        𝒞        (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 6))) atTop (𝓝 0) := by
      have ha : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_nat_atTop (by norm_num : (0 : ℝ) < 1 / 6))
      have hb := tendsto_log_div_rpow_nat ((1 : ℝ) / 6) (by norm_num)
      have h := (ha.add hb).const_mul 2
      rwa [add_zero, mul_zero] at h
    have h2 : Tendsto (fun n : ℕ => 2 * (2 * (𝒞        (n : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 60)) +
        (1 : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 60))) atTop (𝓝 0) := by
      have ha := (tendsto_log_div_rpow_nat ((19 : ℝ) / 60) (by norm_num)).const_mul 2
      have hb : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 60)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_nat_atTop (by norm_num : (0 : ℝ) < 19 / 60))
      have h := (ha.add hb).const_mul 2
      rwa [mul_zero, add_zero, mul_zero] at h
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr (fun n => by ring)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_KM_bounds, eventually_ge_atTop 3] with n ⟨hK1, _, _, _⟩ hn
    have h1 : 0 ≤ 𝒞        (Kseq n : ℝ) := 𝒴               (by exact_mod_cast hK1)
    have h2 : 0 ≤ 𝒞        ((Mseq n : ℝ) ^ 2 + 1) := 𝒴               (by nlinarith)
    have ht := t0_pos hn
    positivity
  · filter_upwards [eventually_KM_bounds, eventually_ge_atTop 1000] with n ⟨hK1, _, hMn, _⟩ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog1 : 1 ≤ 𝒞        (n : ℝ) := by
      have : 𝒜        1 ≤ (n : ℝ) := by
        have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [𝓹                 ]
      rw [𝔖                      hn_pos]; exact this
    have hnt0_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) * t0 n := by
      have hhalf_z : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) := by
        nlinarith [zeta3_gt_one]
      have ht0_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ t0 n := by
        dsimp [t0]
        have hbase : (1 / 2 : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) * ζ3 * 𝒞        (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right hhalf_z (le_of_lt hn_pos)
        have hrpow := 𝓻                 (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hsplit : ((1 / 2 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) =
            (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [div_eq_mul_inv, 𝓸             (by norm_num) (by positivity),
            𝔏             (le_of_lt hn_pos), ← 𝔪             (le_of_lt hn_pos)]
          congr 2; ring
        have h12 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) := by
          simpa using 𝓾                                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (1 : ℝ) / 3 ≤ 1)
        rw [hsplit] at hrpow
        nlinarith [𝔁                (le_of_lt hn_pos) (-(1 : ℝ) / 3)]
      have hmul : (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)) = (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        have : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
          conv_lhs => arg 1; rw [← 𝓷             (n : ℝ)]
          rw [← 𝓈             hn_pos]; norm_num
        linarith
      nlinarith
    have hK2 : (Kseq n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hfl : (Kseq n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := 𝓀            (by positivity)
      have hsq := pow_le_pow_left₀ (𝒵               _) hfl 2
      rw [← 𝓋                 ((n : ℝ) ^ _), ← 𝓑             (le_of_lt hn_pos)] at hsq
      norm_num at hsq; exact hsq
    have hlogK : 𝒞        (Kseq n : ℝ) ≤ 𝒞        (n : ℝ) := by
      have hKn : (Kseq n : ℝ) ≤ (n : ℝ) := by
        have hfl : (Kseq n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := 𝓀            (by positivity)
        have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) := by
          simpa using 𝓇                                hn_ge1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
        exact le_trans hfl hpow
      exact 𝒶               (by exact_mod_cast hK1) hKn
    have hM_le : (Mseq n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := 𝓀            (by positivity)
    have hlogM : 𝒞        ((Mseq n : ℝ) ^ 2 + 1) ≤ 2 * 𝒞        (n : ℝ) + 1 := by
      have hMn_r : (Mseq n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
      have hle : (Mseq n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
      have h1 : 𝒞        ((Mseq n : ℝ) ^ 2 + 1) ≤ 𝒞        (2 * (n : ℝ) ^ 2) :=
        𝒶               (by positivity) hle
      rw [𝓠            (by norm_num) (by positivity), 𝔔           ] at h1
      have hlog2 : 𝒞        2 ≤ 1 := by linarith [𝓃                          (by norm_num : (0 : ℝ) < 2)]
      push_cast at h1; linarith
    have hnum1 : (Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (1 + 𝒞        (n : ℝ)) := by
      have hlog0 : 0 ≤ 1 + 𝒞        (Kseq n : ℝ) := by
        linarith [𝒴               (by exact_mod_cast hK1 : (1 : ℝ) ≤ Kseq n)]
      exact mul_le_mul hK2 (by linarith) hlog0 (by positivity)
    have hnum2 : (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1) ≤
        (n : ℝ) ^ ((7 : ℝ) / 20) * (2 * 𝒞        (n : ℝ) + 1) := by
      have hlog0 : 0 ≤ 𝒞        ((Mseq n : ℝ) ^ 2 + 1) := 𝒴               (by nlinarith)
      exact mul_le_mul hM_le hlogM hlog0 (by positivity)
    have hdiv1 : (n : ℝ) ^ ((1 : ℝ) / 2) * (1 + 𝒞        (n : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) =
        2 * (1 + 𝒞        (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 6) := by
      have hne1 : (n : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := ne_of_gt (𝒻                    hn_pos _)
      have hne2 : (n : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := ne_of_gt (𝒻                    hn_pos _)
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← 𝓈             hn_pos]; norm_num
      rw [div_eq_div_iff (by positivity) hne2]
      linear_combination (1 + 𝒞        (n : ℝ)) * hmul
    have hdiv2 : (n : ℝ) ^ ((7 : ℝ) / 20) * (2 * 𝒞        (n : ℝ) + 1) / ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) =
        2 * (2 * 𝒞        (n : ℝ) + 1) / (n : ℝ) ^ ((19 : ℝ) / 60) := by
      have hne1 : (n : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := ne_of_gt (𝒻                    hn_pos _)
      have hne2 : (n : ℝ) ^ ((19 : ℝ) / 60) ≠ 0 := ne_of_gt (𝒻                    hn_pos _)
      have hmul : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((19 : ℝ) / 60) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← 𝓈             hn_pos]; norm_num
      rw [div_eq_div_iff (by positivity) hne2]
      linear_combination (2 * 𝒞        (n : ℝ) + 1) * hmul
    calc ((Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) +
            (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1)) / ((n : ℝ) * t0 n)
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 2) * (1 + 𝒞        (n : ℝ)) +
            (n : ℝ) ^ ((7 : ℝ) / 20) * (2 * 𝒞        (n : ℝ) + 1)) /
            ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
          have hnum_nn : 0 ≤ (Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) +
              (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1) := by
            have h1 : 0 ≤ 𝒞        (Kseq n : ℝ) := 𝒴               (by exact_mod_cast hK1)
            have h2 : 0 ≤ 𝒞        ((Mseq n : ℝ) ^ 2 + 1) := 𝒴               (by nlinarith)
            positivity
          calc _ ≤ ((Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) +
                  (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1)) /
                  ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
                div_le_div_of_nonneg_left hnum_nn (by positivity) hnt0_ge
            _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (1 + 𝒞        (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 6) +
          2 * (2 * 𝒞        (n : ℝ) + 1) / (n : ℝ) ^ ((19 : ℝ) / 60) := by
          rw [add_div, hdiv1, hdiv2]

lemma main_proof :
    Asymptotics.IsEquivalent 𝕔           
      (fun n : ℕ => 𝒞        (OMA.S_oeis_a280541.a n : ℝ)) L := by
  have hL_ne : ∀ᶠ n : ℕ in atTop, L n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact ne_of_gt (L_pos hn)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hL_ne, Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound: eventually Real.log (a n) / L n < 1 + ε
  have hub_ev : ∀ᶠ n : ℕ in atTop, 𝒞        (OMA.S_oeis_a280541.a n : ℝ) / L n < 1 + ε := by
    have hF := tendsto_Fsum_mul_t0_div (M := id) (c := 1) one_pos
      (eventually_ge_atTop 2) tendsto_n_mul_t0
    have hlim : Tendsto (fun n : ℕ => (2 / 3 : ℝ) * (1 + Fsum n (1 * t0 n) / ((n : ℝ) * t0 n)))
        atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hF).const_mul (2 / 3 : ℝ)
      have h1 : (2 / 3 : ℝ) * (1 + 1 / (2 * (1 : ℝ) ^ 2)) = 1 := by norm_num
      rwa [h1] at h
    filter_upwards [eventually_ge_atTop 3, hlim.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with n hn hlt
    have hL_eq := L_eq_three_halves_mul_n_t0 hn
    have hL_p := L_pos hn
    have hle := log_a_le n (t0_pos hn)
    have hrhs : ((n : ℝ) * t0 n + Fsum n (t0 n)) / L n =
        (2 / 3 : ℝ) * (1 + Fsum n (1 * t0 n) / ((n : ℝ) * t0 n)) := by
      rw [hL_eq, one_mul]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have ht0_ne := ne_of_gt (t0_pos hn)
      field_simp [hn0, ht0_ne]
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hL_p)
    linarith
  -- Lower bound: eventually 1 - ε < Real.log (a n) / L n
  set δ := min (ε / 4) (1 / 4 : ℝ)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  have hM_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ Mseq n := by
    filter_upwards [eventually_KM_bounds] with n h; exact h.2.2.2
  have hμ_minus : Tendsto (fun n : ℕ => μsum (Mseq n) ((1 - δ) * t0 n) / (n : ℝ))
      atTop (𝓝 (1 / (1 - δ) ^ 3)) :=
    tendsto_μsum_mul_t0_div h1m_pos hM_ge2 tendsto_Mseq_mul_t0
  have hμ_plus : Tendsto (fun n : ℕ => μsum (Mseq n) ((1 + δ) * t0 n) / (n : ℝ))
      atTop (𝓝 (1 / (1 + δ) ^ 3)) :=
    tendsto_μsum_mul_t0_div h1p_pos hM_ge2 tendsto_Mseq_mul_t0
  have hF_plus : Tendsto (fun n : ℕ => Fsum (Mseq n) ((1 + δ) * t0 n) / ((n : ℝ) * t0 n))
      atTop (𝓝 (1 / (2 * (1 + δ) ^ 2))) :=
    tendsto_Fsum_mul_t0_div h1p_pos hM_ge2 tendsto_Mseq_mul_t0
  have h1m_gt : (1 : ℝ) < 1 / (1 - δ) ^ 3 := by
    rw [one_lt_div (pow_pos h1m_pos 3)]
    have hlt1 : 1 - δ < 1 := by linarith
    have : (1 - δ) ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hlt1 (le_of_lt h1m_pos) (by norm_num)
    linarith
  have h1p_lt : 1 / (1 + δ) ^ 3 < (1 : ℝ) := by
    rw [div_lt_one (pow_pos h1p_pos 3)]
    have hgt1 : 1 < 1 + δ := by linarith
    have : 1 ^ 3 < (1 + δ) ^ 3 := pow_lt_pow_left₀ hgt1 (by norm_num) (by norm_num)
    linarith
  have hIVT_hi : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) - (S_cap (Kseq n) : ℝ) / 2 ≤
        μsum (Mseq n) ((1 - δ) * t0 n) - μsum (Kseq n) ((1 - δ) * t0 n) := by
    have hlim : Tendsto (fun n : ℕ => μsum (Mseq n) ((1 - δ) * t0 n) / (n : ℝ) -
        (S_cap (Kseq n) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (1 - δ) ^ 3 - 0)) :=
      hμ_minus.sub tendsto_S_cap_div_n
    rw [sub_zero] at hlim
    filter_upwards [eventually_ge_atTop 3, hlim.eventually (lt_mem_nhds h1m_gt)] with n hn hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul : (n : ℝ) < μsum (Mseq n) ((1 - δ) * t0 n) - (S_cap (Kseq n) : ℝ) := by
      have hsub : (1 : ℝ) < (μsum (Mseq n) ((1 - δ) * t0 n) - (S_cap (Kseq n) : ℝ)) / (n : ℝ) := by
        rw [sub_div]; exact hgt
      have := (lt_div_iff₀ hn_pos).mp hsub
      linarith
    have hμK := μsum_le_S_cap (Kseq n) ((1 - δ) * t0 n)
    have hS0 : (0 : ℝ) ≤ (S_cap (Kseq n) : ℝ) := 𝒵               _
    linarith
  have hIVT_lo : ∀ᶠ n : ℕ in atTop,
      μsum (Mseq n) ((1 + δ) * t0 n) - μsum (Kseq n) ((1 + δ) * t0 n) ≤
        (n : ℝ) - (S_cap (Kseq n) : ℝ) / 2 := by
    have hlim : Tendsto (fun n : ℕ => μsum (Mseq n) ((1 + δ) * t0 n) / (n : ℝ) +
        (1 / 2 : ℝ) * ((S_cap (Kseq n) : ℝ) / (n : ℝ))) atTop (𝓝 (1 / (1 + δ) ^ 3 + (1 / 2 : ℝ) * 0)) :=
      hμ_plus.add (tendsto_S_cap_div_n.const_mul (1 / 2 : ℝ))
    rw [mul_zero, add_zero] at hlim
    filter_upwards [eventually_ge_atTop 3, hlim.eventually (gt_mem_nhds h1p_lt)] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul : μsum (Mseq n) ((1 + δ) * t0 n) + (S_cap (Kseq n) : ℝ) / 2 < (n : ℝ) := by
      have h1 : (μsum (Mseq n) ((1 + δ) * t0 n) + (S_cap (Kseq n) : ℝ) / 2) / (n : ℝ) < 1 := by
        have heq : (μsum (Mseq n) ((1 + δ) * t0 n) + (S_cap (Kseq n) : ℝ) / 2) / (n : ℝ) =
            μsum (Mseq n) ((1 + δ) * t0 n) / (n : ℝ) + (1 / 2 : ℝ) * ((S_cap (Kseq n) : ℝ) / (n : ℝ)) := by ring
        linarith
      exact (div_lt_one hn_pos).mp h1
    have hμK0 : 0 ≤ μsum (Kseq n) ((1 + δ) * t0 n) := by
      dsimp [μsum]; refine 𝓓                 (fun m _ => by positivity)
    linarith
  have hlb_lim : Tendsto (fun n : ℕ =>
      (2 / 3 : ℝ) * ((1 - δ) - (1 + δ) * ((S_cap (Kseq n) : ℝ) / (n : ℝ)) +
        Fsum (Mseq n) ((1 + δ) * t0 n) / ((n : ℝ) * t0 n) -
        ((Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) +
          (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1)) / ((n : ℝ) * t0 n)))
      atTop (𝓝 ((2 / 3 : ℝ) * ((1 - δ) + 1 / (2 * (1 + δ) ^ 2)))) := by
    have h1 := (((tendsto_const_nhds (x := 1 - δ)).sub (tendsto_S_cap_div_n.const_mul (1 + δ))).add hF_plus).sub
      tendsto_lower_errors_zero
    have h2 := h1.const_mul (2 / 3 : ℝ)
    have heq : (2 / 3 : ℝ) * (1 - δ - (1 + δ) * 0 + 1 / (2 * (1 + δ) ^ 2) - 0) =
        (2 / 3 : ℝ) * ((1 - δ) + 1 / (2 * (1 + δ) ^ 2)) := by ring
    rwa [heq] at h2
  have hlb_gt : 1 - ε < (2 / 3 : ℝ) * ((1 - δ) + 1 / (2 * (1 + δ) ^ 2)) := by
    have hinv : 1 - 2 * δ ≤ 1 / (1 + δ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos h1p_pos 2)]
      nlinarith [sq_nonneg δ]
    have hcalc : 1 - 2 * δ ≤ (2 / 3 : ℝ) * ((1 - δ) + 1 / (2 * (1 + δ) ^ 2)) := by
      have : 1 / (2 * (1 + δ) ^ 2) = (1 / 2 : ℝ) * (1 / (1 + δ) ^ 2) := by
        field_simp [ne_of_gt h1p_pos]
      linarith
    linarith
  have hlb_ev : ∀ᶠ n : ℕ in atTop, 1 - ε < 𝒞        (OMA.S_oeis_a280541.a n : ℝ) / L n := by
    filter_upwards [eventually_ge_atTop 3, eventually_KM_bounds, eventually_Mseq_sq_le_S_cap,
      hIVT_hi, hIVT_lo, hlb_lim.eventually (lt_mem_nhds hlb_gt)] with n hn ⟨hK1, hKM, hMn, _⟩ hM2 hhi hlo hlim_gt
    have ht0p := t0_pos hn
    have hle_t : (1 - δ) * t0 n ≤ (1 + δ) * t0 n := by nlinarith
    have hcont : ContinuousOn (fun t => μsum (Mseq n) t - μsum (Kseq n) t)
        (Set.Icc ((1 - δ) * t0 n) ((1 + δ) * t0 n)) :=
      ((continuous_μsum (Mseq n)).sub (continuous_μsum (Kseq n))).continuousOn
    have hmem : (n : ℝ) - (S_cap (Kseq n) : ℝ) / 2 ∈
        Set.Icc (μsum (Mseq n) ((1 + δ) * t0 n) - μsum (Kseq n) ((1 + δ) * t0 n))
          (μsum (Mseq n) ((1 - δ) * t0 n) - μsum (Kseq n) ((1 - δ) * t0 n)) := ⟨hlo, hhi⟩
    rcases intermediate_value_Icc' hle_t hcont hmem with ⟨tn, ⟨htn_lo, htn_hi⟩, htn_eq⟩
    have htn_pos : 0 < tn := lt_of_lt_of_le (mul_pos h1m_pos ht0p) htn_lo
    have hlow := log_a_lower_from_t hK1 hKM hMn htn_pos htn_eq hM2
    have hF_mono : Fsum (Mseq n) ((1 + δ) * t0 n) ≤ Fsum (Mseq n) tn := Fsum_antitone (Mseq n) htn_hi
    have hFK := Fsum_K_le (Kseq n) hK1 htn_pos
    have hntn : ((1 - δ) * (n : ℝ) - (1 + δ) * (S_cap (Kseq n) : ℝ)) * t0 n ≤
        ((n : ℝ) - (S_cap (Kseq n) : ℝ)) * tn := by
      have h1 : (1 - δ) * (n : ℝ) * t0 n ≤ (n : ℝ) * tn := by nlinarith [𝒵               (α := ℝ) n]
      have h2 : (S_cap (Kseq n) : ℝ) * tn ≤ (1 + δ) * (S_cap (Kseq n) : ℝ) * t0 n := by
        nlinarith [𝒵               (α := ℝ) (S_cap (Kseq n))]
      linarith
    have hcomb : ((1 - δ) * (n : ℝ) - (1 + δ) * (S_cap (Kseq n) : ℝ)) * t0 n +
          Fsum (Mseq n) ((1 + δ) * t0 n) -
          ((Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) +
            (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1)) ≤
        𝒞        (OMA.S_oeis_a280541.a n : ℝ) := by linarith
    have hL_p := L_pos hn
    have hL_eq := L_eq_three_halves_mul_n_t0 hn
    have hdiv_eq : (((1 - δ) * (n : ℝ) - (1 + δ) * (S_cap (Kseq n) : ℝ)) * t0 n +
          Fsum (Mseq n) ((1 + δ) * t0 n) -
          ((Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) +
            (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1))) / L n =
        (2 / 3 : ℝ) * ((1 - δ) - (1 + δ) * ((S_cap (Kseq n) : ℝ) / (n : ℝ)) +
          Fsum (Mseq n) ((1 + δ) * t0 n) / ((n : ℝ) * t0 n) -
          ((Kseq n : ℝ) ^ 2 * (1 + 𝒞        (Kseq n : ℝ)) +
            (Mseq n : ℝ) * 𝒞        ((Mseq n : ℝ) ^ 2 + 1)) / ((n : ℝ) * t0 n)) := by
      rw [hL_eq]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have ht0_ne := ne_of_gt ht0p
      field_simp [hn0, ht0_ne]
    have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hL_p)
    linarith
  rcases 𝓨.mp                       (hub_ev.and hlb_ev) with ⟨N0, hN0⟩
  refine ⟨N0, fun n hn => ?_⟩
  rcases hN0 n hn with ⟨hub, hlb⟩
  rw [𝓮           , abs_lt, Pi.div_apply]
  constructor <;> linarith

end A280541Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a280541.main :=
  A280541Proof.main_proof
