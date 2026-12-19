import OMAStatements.S_oeis_a035363
open Complex renaming Gamma_ofReal → 𝓘,betaIntegral → 𝓴,ofReal_cpow → 𝓷,ofReal_re → 𝓺,reCLM → 𝔅,re → 𝔦,ofReal_mul → 𝔧,ofReal_im → 𝔨,mul_re → 𝔩,betaIntegral_convergent → 𝔪,Gamma_mul_Gamma_eq_betaIntegral → 𝔫
open Filter renaming atTop → 𝒥,eventually_atTop → 𝓰,tendsto_sub_atTop_nat → 𝔴,tendsto_id → 𝔵,tendsto_atTop_mono → 𝔶
open Filter.Eventually renaming of_forall → 𝒬
open Filter.Tendsto renaming div → 𝓫
open Finset renaming range → 𝒢,prod_range_succ → 𝒩,prod_congr → 𝒲,sum_congr → 𝒷,sum_range_succ' → 𝓀,sum_insert → 𝓃,induction_on → 𝓆,mul_sum → 𝓊,sum_range_succ → 𝓍,prod_nonneg → 𝓎,mem_insert_of_mem → 𝓐,prod_mul_distrib → 𝓑,sum_add_distrib → 𝓓,mem_insert_self → 𝓔,prod_range_one → 𝓗,mem_range → 𝓧,prod_range_succ' → 𝓯,sum_range_zero → 𝓳,sum_eq_single → 𝓶,prod_insert → 𝓹,sum_le_sum → 𝓽,sum_const → 𝓿,prod_pow → 𝔂,mem_univ → 𝔃,univ → 𝔬,sum_nonneg → 𝔭,sum_eq_zero → 𝔮,prod_range_zero → 𝔯,mem_insert → 𝔰,le_sup → 𝔱,card_univ → 𝔲,card_range → 𝔳
open Fintype renaming card → 𝒿,ofFinite → 𝓼,sum_unique → 𝔤,card_le_of_injective → 𝔥
open Function renaming comp_apply → 𝒰,support → 𝔢,Injective → 𝔣
open Int renaming cast_add → 𝒸,cast_sub → 𝓋,cast_one → 𝓌,cast_neg → 𝓩,cast_natCast → 𝓪,cast_ofNat → 𝓮,cast_mul → 𝓸
open MeasureTheory renaming setIntegral_congr_fun → 𝒳,integral_image_eq_integral_abs_deriv_smul → 𝒶,integral_const_mul → 𝓇,setIntegral_univ → 𝓛,Integrable → 𝓣,setIntegral_union → 𝔑,integral_mono → 𝔒,integral_comp_mul_left_Ioi → 𝔓,integral_Ioc_eq_integral_Ioo → 𝔔,integral_Iic_eq_integral_Iio → 𝔖
open Multiset renaming count → 𝒾,replicate → 𝓈,count_replicate → 𝓏,count_replicate_self → 𝓢,sum_replicate → 𝓬,mem_replicate → 𝓭,sum_add → 𝔚,sum → 𝔛,mem_add → 𝔜,le_sum_of_mem → 𝔞,count_eq_zero → 𝔟,count_add → 𝔡
open Nat renaming Partition → 𝒹,add_sub_cancel → 𝓉,card_eq_fintype_card → 𝓒,even_or_odd → 𝓙,card → 𝓨,lt_two_pow_self → 𝓾,succ_le_of_lt → 𝔄,succ_ne_zero → 𝔇,sub_zero → 𝔎,cast_one → 𝔏,cast_add → 𝔐,zero_le → 𝔗,le_refl → 𝔘
open Real renaming exp → 𝒜,sqrt → 𝒞,Gamma → 𝒦,exp_pos → 𝒪,exp_add → 𝒯,exp_lt_one_iff → 𝒱,norm_eq_abs → 𝒴,exp_nat_mul → 𝒵,pi_pos → 𝒻,sq_sqrt → 𝒽,sqrt_sq → 𝓁,exp_le_exp → 𝓂,pi_gt_three → 𝓅,dist_eq → 𝓖,Gamma_pos_of_pos → 𝓚,sqrt_mul → 𝓜,mul_self_sqrt → 𝓠,sqrt_eq_rpow → 𝓥,rpow_natCast → 𝓦,sqrt_pos → 𝓱,exp_neg → 𝓵,sqrt_lt_sqrt → 𝔀,sqrt_le_sqrt → 𝔁,sqrt_div → 𝔈,rpow_neg → 𝔉,rpow_mul → 𝔊,exp_zero → 𝔍,tsum_exp_neg_mul_int_sq → 𝔷,sqrt_sq_eq_abs → 𝔸,sqrt_one → 𝔹,sin_pi_div_four → 𝔾,rpow_one → 𝕀,rpow_add → 𝕁,add_one_le_exp → 𝕂,Gamma_one_half_eq → 𝕃,Gamma_mul_Gamma_one_sub → 𝕄
open Set renaming mem_image → 𝓲,mem_Ioi → 𝓻,InjOn → 𝔙


/-!
# Proof of OEIS A035363

Evaluates `∑' n : ℕ, (a n : ℝ) / Real.exp ((n : ℝ) * Real.pi)` where `a n` counts partitions
of `n` into even parts, using Euler's partition generating function at `r = Real.exp (-2 * Real.pi)`
and the exact Dedekind eta evaluation via 2D lattice theta functions, the Gauss AGM / Landen
transformation, and the Jacobi triple product.
-/

open OMA.S_oeis_a035363

/-!
Part 1: 2D Lattice Theta Functions and AGM Identities
-/

private noncomputable def qVal : ℝ := 𝒜        (-Real.pi)

private noncomputable def th3 (c : ℝ) : ℝ :=
  ∑' n : ℤ, 𝒜        (-c * (n : ℝ) ^ 2)

private noncomputable def th4 (c : ℝ) : ℝ :=
  ∑' n : ℤ, (-1 : ℝ) ^ n.natAbs * 𝒜        (-c * (n : ℝ) ^ 2)

private noncomputable def th2 (c : ℝ) : ℝ :=
  ∑' n : ℤ, 𝒜        (-c * ((n : ℝ) + 1 / 2) ^ 2)

private def evenOddIntEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr ((m - 1) / 2)
  left_inv x := by
    rcases x with n | n
    · dsimp only [Sum.elim_inl]
      split_ifs
      · congr 1; omega
      · omega
    · dsimp only [Sum.elim_inr]
      split_ifs
      · omega
      · congr 1; omega
  right_inv m := by
    dsimp only
    split_ifs <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private def parityPairEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨u, v⟩ | ⟨u, v⟩
    · dsimp only [Sum.elim_inl]
      split_ifs
      · congr 1; ext <;> dsimp only <;> omega
      · omega
    · dsimp only [Sum.elim_inr]
      split_ifs
      · omega
      · congr 1; ext <;> dsimp only <;> omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    dsimp only
    split_ifs <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> ext <;> dsimp only <;> omega

private def intSplitZeroEquiv : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl (Sum.inl ()) => 0
    | Sum.inl (Sum.inr n) => (n : ℤ) + 1
    | Sum.inr n => -((n : ℤ) + 1)
  invFun m :=
    if m = 0 then Sum.inl (Sum.inl ())
    else if 0 < m then Sum.inl (Sum.inr (m - 1).toNat)
    else Sum.inr (-m - 1).toNat
  left_inv x := by
    rcases x with (⟨⟩ | n) | n
    · simp
    · dsimp only
      split_ifs
      · omega
      · congr 2; omega
      · omega
    · dsimp only
      split_ifs
      · omega
      · omega
      · congr 1; omega
  right_inv m := by
    dsimp only
    split_ifs <;> dsimp only <;> omega

private lemma tsum_int_split_zero {f : ℤ → ℝ} (hf : Summable f) :
    (∑' m : ℤ, f m) = f 0 + ∑' n : ℕ, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
  have hsum := (intSplitZeroEquiv.summable_iff (f := f)).mpr hf
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  have h1a := h1.comp_injective Sum.inl_injective
  have h1b := h1.comp_injective Sum.inr_injective
  rw [← intSplitZeroEquiv.tsum_eq]
  change (∑' x : (Unit ⊕ ℕ) ⊕ ℕ, (f ∘ intSplitZeroEquiv) x) = _
  rw [h1.tsum_sum h2]
  change (∑' x : Unit ⊕ ℕ, ((f ∘ intSplitZeroEquiv) ∘ Sum.inl) x) + _ = _
  rw [h1a.tsum_sum h1b]
  have h0 : (∑' u : Unit, ((f ∘ intSplitZeroEquiv) ∘ Sum.inl) (Sum.inl u)) = f 0 := by
    rw [tsum_fintype, 𝔤                 ]
    rfl
  rw [h0, add_assoc]
  congr 1
  exact (h1b.tsum_add h2).symm

private lemma even_natAbs_iff (a : ℤ) : Even a.natAbs ↔ Even a := by
  rw [Nat.even_iff, Int.even_iff]
  omega

private lemma neg_one_pow_natAbs_mul (a b : ℤ) :
    (-1 : ℝ) ^ a.natAbs * (-1 : ℝ) ^ b.natAbs = (-1 : ℝ) ^ (a + b).natAbs := by
  rw [← pow_add]
  have hpar : Even (a.natAbs + b.natAbs) ↔ Even (a + b).natAbs := by
    rw [Nat.even_add, even_natAbs_iff, even_natAbs_iff, even_natAbs_iff, Int.even_add]
  rcases 𝓙               (a.natAbs + b.natAbs) with h | h
  · rw [h.neg_one_pow, (hpar.mp h).neg_one_pow]
  · have h2 : Odd (a + b).natAbs := by
      rcases 𝓙               (a + b).natAbs with he | ho
      · exact absurd (hpar.mpr he) (Nat.not_even_iff_odd.mpr h)
      · exact ho
    rw [h.neg_one_pow, h2.neg_one_pow]

private lemma neg_one_pow_natAbs_neg (a : ℤ) :
    (-1 : ℝ) ^ (-a).natAbs = (-1 : ℝ) ^ a.natAbs := by
  rw [Int.natAbs_neg]

private lemma neg_one_pow_natAbs_two_mul (u : ℤ) :
    (-1 : ℝ) ^ (2 * u).natAbs = 1 := by
  have he : Even (2 * u).natAbs := by
    rw [even_natAbs_iff]
    exact even_two_mul u
  exact he.neg_one_pow

private lemma neg_one_pow_natAbs_two_mul_add_one (u : ℤ) :
    (-1 : ℝ) ^ (2 * u + 1).natAbs = -1 := by
  have ho : Odd (2 * u + 1).natAbs := by
    rcases 𝓙               (2 * u + 1).natAbs with he | ho
    · rw [even_natAbs_iff] at he
      rcases he with ⟨k, hk⟩
      omega
    · exact ho
  exact ho.neg_one_pow

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => 𝒜        (-c * (n : ℝ) ^ 2) := by
  have hr0 : 0 ≤ 𝒜        (-c) := (𝒪            _).le
  have hr1 : 𝒜        (-c) < 1 := 𝒱.mpr                   (by linarith)
  have hnat : Summable fun m : ℕ => 𝒜        (-c * (m : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => (𝒪            _).le) (fun m => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      cases m with
      | zero => norm_num
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
    calc
      𝒜        (-c * (m : ℝ) ^ 2) ≤ 𝒜        (-c * (m : ℝ)) :=
        𝓂.mpr               (by nlinarith)
      _ = 𝒜        ((m : ℕ) * (-c)) := by congr 1; ring
      _ = (𝒜        (-c)) ^ m := 𝒵                (-c) m
  have hneg : Summable fun m : ℕ => 𝒜        (-c * ((-m : ℤ) : ℝ) ^ 2) := by
    simpa only [𝓩           , 𝓪               , neg_sq] using hnat
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hnat, hneg⟩

private lemma summable_th3 {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => 𝒜        (-c * (n : ℝ) ^ 2) :=
  summable_exp_neg_mul_int_sq hc

private lemma summable_th4 {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => (-1 : ℝ) ^ n.natAbs * 𝒜        (-c * (n : ℝ) ^ 2) := by
  refine ((summable_th3 hc).norm.congr fun n => ?_).of_norm
  simp only [𝒴               , abs_mul, abs_neg_one_pow, one_mul]

private lemma summable_th2 {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => 𝒜        (-c * ((n : ℝ) + 1 / 2) ^ 2) := by
  have h := summable_exp_neg_mul_int_sq (by linarith : (0 : ℝ) < c / 4)
  have hsum := (evenOddIntEquiv.summable_iff).mpr h
  refine (hsum.comp_injective Sum.inr_injective).congr fun n => ?_
  simp only [𝒰                  , evenOddIntEquiv, Equiv.coe_fn_mk, Sum.elim_inr, 𝒸           ,
    𝓸           , 𝓮             , 𝓌           ]
  congr 1
  ring

private lemma summable_prod_of_norm {f g : ℤ → ℝ}
    (hf : Summable fun x => ‖f x‖) (hg : Summable fun y => ‖g y‖) :
    Summable fun p : ℤ × ℤ => f p.1 * g p.2 := by
  have hnorm : Summable fun p : ℤ × ℤ => ‖f p.1 * g p.2‖ := by
    have hprod : Summable fun p : ℤ × ℤ => ‖f p.1‖ * ‖g p.2‖ := by
      refine (summable_prod_of_nonneg fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)).mpr ?_
      refine ⟨fun x => hg.mul_left ‖f x‖, ?_⟩
      simp only [tsum_mul_left]
      exact hf.mul_right (∑' y, ‖g y‖)
    refine hprod.congr fun p => ?_
    rw [norm_mul]
  exact hnorm.of_norm

private lemma tsum_mul_tsum_eq_tsum_prod {f g : ℤ → ℝ}
    (hf : Summable fun x => ‖f x‖) (hg : Summable fun y => ‖g y‖) :
    (∑' x : ℤ, f x) * (∑' y : ℤ, g y) = ∑' p : ℤ × ℤ, f p.1 * g p.2 := by
  have hp := summable_prod_of_norm hf hg
  rw [hp.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]

private lemma th3_sq_eq {c : ℝ} (hc : 0 < c) :
    th3 c ^ 2 = th3 (2 * c) ^ 2 + th2 (2 * c) ^ 2 := by
  have h3 := summable_th3 hc
  have hprod : Summable fun p : ℤ × ℤ =>
      𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    have hp := summable_prod_of_norm h3.norm h3.norm
    refine hp.congr fun p => ?_
    rw [← 𝒯           ]
    congr 1
    ring
  have hL : th3 c ^ 2 = ∑' p : ℤ × ℤ, 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [sq, th3, tsum_mul_tsum_eq_tsum_prod h3.norm h3.norm]
    refine tsum_congr fun p => ?_
    rw [← 𝒯           ]
    congr 1
    ring
  have hsum := (parityPairEquiv.summable_iff (f := fun p : ℤ × ℤ =>
    𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))).mpr hprod
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  rw [hL, ← parityPairEquiv.tsum_eq]
  change (∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ),
    ((fun p : ℤ × ℤ => 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘ parityPairEquiv) x) = _
  rw [h1.tsum_sum h2]
  have h2c : 0 < 2 * c := by linarith
  have hA := summable_th3 h2c
  have hB := summable_th2 h2c
  congr 1
  · rw [sq, th3, tsum_mul_tsum_eq_tsum_prod hA.norm hA.norm]
    refine tsum_congr fun p => ?_
    simp only [𝒰                  , parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      𝒸           , 𝓋           , ← 𝒯           ]
    congr 1
    ring
  · rw [sq, th2, tsum_mul_tsum_eq_tsum_prod hB.norm hB.norm]
    refine tsum_congr fun p => ?_
    simp only [𝒰                  , parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
      𝒸           , 𝓋           , 𝓌           , ← 𝒯           ]
    congr 1
    ring

private lemma th4_sq_eq {c : ℝ} (hc : 0 < c) :
    th4 c ^ 2 = th3 (2 * c) ^ 2 - th2 (2 * c) ^ 2 := by
  have h4n : Summable fun n : ℤ => ‖(-1 : ℝ) ^ n.natAbs * 𝒜        (-c * (n : ℝ) ^ 2)‖ := by
    refine (summable_th3 hc).congr fun n => ?_
    simp only [𝒴               , abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (𝒪            _)]
  have hp := summable_prod_of_norm h4n h4n
  have hprod : Summable fun p : ℤ × ℤ =>
      (-1 : ℝ) ^ (p.1 + p.2).natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    refine hp.congr fun p => ?_
    calc
      (-1 : ℝ) ^ p.1.natAbs * 𝒜        (-c * (p.1 : ℝ) ^ 2) *
          ((-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * (p.2 : ℝ) ^ 2))
          = ((-1 : ℝ) ^ p.1.natAbs * (-1 : ℝ) ^ p.2.natAbs) *
              (𝒜        (-c * (p.1 : ℝ) ^ 2) * 𝒜        (-c * (p.2 : ℝ) ^ 2)) := by ring
      _ = (-1 : ℝ) ^ (p.1 + p.2).natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            rw [neg_one_pow_natAbs_mul, ← 𝒯           ]
            congr 2
            ring
  have hL : th4 c ^ 2 = ∑' p : ℤ × ℤ,
      (-1 : ℝ) ^ (p.1 + p.2).natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [sq, th4, tsum_mul_tsum_eq_tsum_prod h4n h4n]
    refine tsum_congr fun p => ?_
    calc
      (-1 : ℝ) ^ p.1.natAbs * 𝒜        (-c * (p.1 : ℝ) ^ 2) *
          ((-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * (p.2 : ℝ) ^ 2))
          = ((-1 : ℝ) ^ p.1.natAbs * (-1 : ℝ) ^ p.2.natAbs) *
              (𝒜        (-c * (p.1 : ℝ) ^ 2) * 𝒜        (-c * (p.2 : ℝ) ^ 2)) := by ring
      _ = (-1 : ℝ) ^ (p.1 + p.2).natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            rw [neg_one_pow_natAbs_mul, ← 𝒯           ]
            congr 2
            ring
  have hsum := (parityPairEquiv.summable_iff (f := fun p : ℤ × ℤ =>
    (-1 : ℝ) ^ (p.1 + p.2).natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))).mpr hprod
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  rw [hL, ← parityPairEquiv.tsum_eq]
  change (∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ),
    ((fun p : ℤ × ℤ =>
      (-1 : ℝ) ^ (p.1 + p.2).natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
      parityPairEquiv) x) = _
  rw [h1.tsum_sum h2, sub_eq_add_neg]
  have h2c : 0 < 2 * c := by linarith
  have hA := summable_th3 h2c
  have hB := summable_th2 h2c
  congr 1
  · rw [sq, th3, tsum_mul_tsum_eq_tsum_prod hA.norm hA.norm]
    refine tsum_congr fun p => ?_
    simp only [𝒰                  , parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      𝒸           , 𝓋           , ← 𝒯           ]
    have hadd : p.1 + p.2 + (p.1 - p.2) = 2 * p.1 := by ring
    rw [hadd, neg_one_pow_natAbs_two_mul, one_mul]
    congr 1
    ring
  · rw [sq, th2, tsum_mul_tsum_eq_tsum_prod hB.norm hB.norm, ← tsum_neg]
    refine tsum_congr fun p => ?_
    simp only [𝒰                  , parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
      𝒸           , 𝓋           , 𝓌           , ← 𝒯           ]
    have hadd : p.1 + p.2 + 1 + (p.1 - p.2) = 2 * p.1 + 1 := by ring
    rw [hadd, neg_one_pow_natAbs_two_mul_add_one, neg_one_mul]
    congr 2
    ring

private lemma th3_mul_th4_eq {c : ℝ} (hc : 0 < c) :
    th3 c * th4 c = th4 (2 * c) ^ 2 := by
  have h3 := summable_th3 hc
  have h4n : Summable fun n : ℤ => ‖(-1 : ℝ) ^ n.natAbs * 𝒜        (-c * (n : ℝ) ^ 2)‖ := by
    refine h3.congr fun n => ?_
    simp only [𝒴               , abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (𝒪            _)]
  have hp := summable_prod_of_norm h3.norm h4n
  have hprod : Summable fun p : ℤ × ℤ =>
      (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    refine hp.congr fun p => ?_
    calc
      𝒜        (-c * (p.1 : ℝ) ^ 2) *
          ((-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * (p.2 : ℝ) ^ 2))
          = (-1 : ℝ) ^ p.2.natAbs *
              (𝒜        (-c * (p.1 : ℝ) ^ 2) * 𝒜        (-c * (p.2 : ℝ) ^ 2)) := by ring
      _ = (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            rw [← 𝒯           ]
            congr 2
            ring
  have hL : th3 c * th4 c = ∑' p : ℤ × ℤ,
      (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [th3, th4, tsum_mul_tsum_eq_tsum_prod h3.norm h4n]
    refine tsum_congr fun p => ?_
    calc
      𝒜        (-c * (p.1 : ℝ) ^ 2) *
          ((-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * (p.2 : ℝ) ^ 2))
          = (-1 : ℝ) ^ p.2.natAbs *
              (𝒜        (-c * (p.1 : ℝ) ^ 2) * 𝒜        (-c * (p.2 : ℝ) ^ 2)) := by ring
      _ = (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            rw [← 𝒯           ]
            congr 2
            ring
  have hsum := (parityPairEquiv.summable_iff (f := fun p : ℤ × ℤ =>
    (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))).mpr hprod
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  rw [hL, ← parityPairEquiv.tsum_eq]
  change (∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ),
    ((fun p : ℤ × ℤ =>
      (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
      parityPairEquiv) x) = _
  rw [h1.tsum_sum h2]
  have h2c : 0 < 2 * c := by linarith
  have hA4n : Summable fun n : ℤ => ‖(-1 : ℝ) ^ n.natAbs * 𝒜        (-(2 * c) * (n : ℝ) ^ 2)‖ := by
    refine (summable_th3 h2c).congr fun n => ?_
    simp only [𝒴               , abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (𝒪            _)]
  have hpart1 : (∑' p : ℤ × ℤ,
      ((fun p : ℤ × ℤ => (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
        parityPairEquiv) (Sum.inl p)) = th4 (2 * c) ^ 2 := by
    rw [sq, th4, tsum_mul_tsum_eq_tsum_prod hA4n hA4n]
    refine tsum_congr fun p => ?_
    simp only [𝒰                  , parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      𝒸           , 𝓋           ]
    calc
      (-1 : ℝ) ^ (p.1 - p.2).natAbs * 𝒜        (-c * ((p.1 + p.2 : ℝ) ^ 2 + (p.1 - p.2 : ℝ) ^ 2))
          = ((-1 : ℝ) ^ p.1.natAbs * (-1 : ℝ) ^ (-p.2).natAbs) *
              𝒜        (-(2 * c) * (p.1 : ℝ) ^ 2 + -(2 * c) * (p.2 : ℝ) ^ 2) := by
            rw [neg_one_pow_natAbs_mul, sub_eq_add_neg]
            congr 2
            ring
      _ = (-1 : ℝ) ^ p.1.natAbs * 𝒜        (-(2 * c) * (p.1 : ℝ) ^ 2) *
            ((-1 : ℝ) ^ p.2.natAbs * 𝒜        (-(2 * c) * (p.2 : ℝ) ^ 2)) := by
            rw [neg_one_pow_natAbs_neg, 𝒯           ]
            ring
  have hpart2 : (∑' p : ℤ × ℤ,
      ((fun p : ℤ × ℤ => (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
        parityPairEquiv) (Sum.inr p)) = 0 := by
    let inv : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1, -1 - p.2)
        invFun := fun p => (p.1, -1 - p.2)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (by dsimp only; omega)
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by dsimp only; omega) }
    set S := ∑' p : ℤ × ℤ,
      ((fun p : ℤ × ℤ => (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
        parityPairEquiv) (Sum.inr p)
    have hneg : S = -S := by
      calc
        S = ∑' p : ℤ × ℤ,
              ((fun p : ℤ × ℤ =>
                (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
                parityPairEquiv) (Sum.inr (inv p)) := (inv.tsum_eq _).symm
        _ = ∑' p : ℤ × ℤ,
              -(((fun p : ℤ × ℤ =>
                (-1 : ℝ) ^ p.2.natAbs * 𝒜        (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) ∘
                parityPairEquiv) (Sum.inr p)) := by
              refine tsum_congr fun ⟨u, v⟩ => ?_
              simp only [𝒰                  , parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inr, inv,
                𝒸           , 𝓋           , 𝓩           , 𝓌           ]
              have hsign : (-1 : ℝ) ^ (u - (-1 - v)).natAbs = -((-1 : ℝ) ^ (u - v).natAbs) := by
                have heq : u - (-1 - v) = (u - v) + (2 * v + 1) := by ring
                rw [heq, ← neg_one_pow_natAbs_mul, neg_one_pow_natAbs_two_mul_add_one]
                ring
              rw [hsign]
              have hexp :
                  -c * ((u + (-1 - v) + 1 : ℝ) ^ 2 + (u - (-1 - v) : ℝ) ^ 2) =
                    -c * ((u + v + 1 : ℝ) ^ 2 + (u - v : ℝ) ^ 2) := by ring
              rw [hexp]
              ring
        _ = -S := tsum_neg
    linarith
  rw [hpart1, hpart2, add_zero]

private lemma th2_sq_eq {c : ℝ} (hc : 0 < c) :
    th2 c ^ 2 = 2 * th3 (2 * c) * th2 (2 * c) := by
  have h2 := summable_th2 hc
  have hp := summable_prod_of_norm h2.norm h2.norm
  have hprod : Summable fun p : ℤ × ℤ =>
      𝒜        (-c * (((p.1 : ℝ) + 1 / 2) ^ 2 + ((p.2 : ℝ) + 1 / 2) ^ 2)) := by
    refine hp.congr fun p => ?_
    rw [← 𝒯           ]
    congr 1
    ring
  have hL : th2 c ^ 2 = ∑' p : ℤ × ℤ,
      𝒜        (-c * (((p.1 : ℝ) + 1 / 2) ^ 2 + ((p.2 : ℝ) + 1 / 2) ^ 2)) := by
    rw [sq, th2, tsum_mul_tsum_eq_tsum_prod h2.norm h2.norm]
    refine tsum_congr fun p => ?_
    rw [← 𝒯           ]
    congr 1
    ring
  have hsum := (parityPairEquiv.summable_iff (f := fun p : ℤ × ℤ =>
    𝒜        (-c * (((p.1 : ℝ) + 1 / 2) ^ 2 + ((p.2 : ℝ) + 1 / 2) ^ 2)))).mpr hprod
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2' := hsum.comp_injective Sum.inr_injective
  rw [hL, ← parityPairEquiv.tsum_eq]
  change (∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ),
    ((fun p : ℤ × ℤ =>
      𝒜        (-c * (((p.1 : ℝ) + 1 / 2) ^ 2 + ((p.2 : ℝ) + 1 / 2) ^ 2))) ∘
      parityPairEquiv) x) = _
  rw [h1.tsum_sum h2']
  have h2c : 0 < 2 * c := by linarith
  have hA := summable_th3 h2c
  have hB := summable_th2 h2c
  have hpart1 : (∑' p : ℤ × ℤ,
      ((fun p : ℤ × ℤ =>
        𝒜        (-c * (((p.1 : ℝ) + 1 / 2) ^ 2 + ((p.2 : ℝ) + 1 / 2) ^ 2))) ∘
        parityPairEquiv) (Sum.inl p)) = th2 (2 * c) * th3 (2 * c) := by
    rw [th2, th3, tsum_mul_tsum_eq_tsum_prod hB.norm hA.norm]
    refine tsum_congr fun p => ?_
    simp only [𝒰                  , parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      𝒸           , 𝓋           , ← 𝒯           ]
    congr 1
    ring
  have hpart2 : (∑' p : ℤ × ℤ,
      ((fun p : ℤ × ℤ =>
        𝒜        (-c * (((p.1 : ℝ) + 1 / 2) ^ 2 + ((p.2 : ℝ) + 1 / 2) ^ 2))) ∘
        parityPairEquiv) (Sum.inr p)) = th3 (2 * c) * th2 (2 * c) := by
    let shift : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1 + 1, p.2)
        invFun := fun p => (p.1 - 1, p.2)
        left_inv := fun ⟨_, _⟩ => Prod.ext (by dsimp only; omega) rfl
        right_inv := fun ⟨_, _⟩ => Prod.ext (by dsimp only; omega) rfl }
    rw [th3, th2, tsum_mul_tsum_eq_tsum_prod hA.norm hB.norm]
    conv_rhs => rw [← shift.tsum_eq]
    refine tsum_congr fun ⟨u, v⟩ => ?_
    dsimp only [𝒰                  , parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inr, shift]
    rw [← 𝒯           ]
    push_cast
    congr 1
    ring
  rw [hpart1, hpart2]
  ring

private lemma th3_agm {c : ℝ} (hc : 0 < c) :
    (th3 c ^ 2 + th4 c ^ 2) / 2 = th3 (2 * c) ^ 2 := by
  rw [th3_sq_eq hc, th4_sq_eq hc]
  ring

private lemma th3_split_zero {c : ℝ} (hc : 0 < c) :
    th3 c = 1 + 2 * ∑' n : ℕ, 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [th3, tsum_int_split_zero (summable_th3 hc), ← tsum_mul_left]
  have h0 : 𝒜        (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [𝓩           , 𝒸           , 𝓪               , 𝓌           , neg_sq,
    𝔐           , 𝔏           ]
  ring

private lemma th4_split_zero {c : ℝ} (hc : 0 < c) :
    th4 c = 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [th4, tsum_int_split_zero (summable_th4 hc), ← tsum_mul_left]
  have h0 : (-1 : ℝ) ^ (0 : ℤ).natAbs * 𝒜        (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  have hna1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have hna2 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
  rw [hna1, hna2]
  simp only [𝓩           , 𝒸           , 𝓪               , 𝓌           , neg_sq,
    𝔐           , 𝔏           ]
  ring

private lemma summable_exp_neg_succ_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hsum := (intSplitZeroEquiv.summable_iff (f := fun m : ℤ =>
    𝒜        (-c * (m : ℝ) ^ 2))).mpr (summable_th3 hc)
  refine ((hsum.comp_injective Sum.inl_injective).comp_injective Sum.inr_injective).congr fun n => ?_
  simp [intSplitZeroEquiv]

private lemma tsum_exp_neg_succ_sq_le {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      𝒜        (-c) / (1 - 𝒜        (-c)) := by
  have hr0 : 0 ≤ 𝒜        (-c) := (𝒪            _).le
  have hr1 : 𝒜        (-c) < 1 := 𝒱.mpr                   (by linarith)
  have hgeom : Summable fun n : ℕ => 𝒜        (-c) * (𝒜        (-c)) ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∑' n : ℕ, 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑' n : ℕ, 𝒜        (-c) * (𝒜        (-c)) ^ n := by
    refine (summable_exp_neg_succ_sq hc).tsum_le_tsum (fun n => ?_) hgeom
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    calc
      𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 𝒜        (-c * ((n + 1 : ℕ) : ℝ)) :=
        𝓂.mpr               (by nlinarith)
      _ = 𝒜        (((n + 1 : ℕ) : ℝ) * (-c)) := by congr 1; ring
      _ = (𝒜        (-c)) ^ (n + 1) := 𝒵                (-c) (n + 1)
      _ = 𝒜        (-c) * (𝒜        (-c)) ^ n := by rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at hle
  simpa only [div_eq_mul_inv] using hle

private lemma th3_sub_one_abs_le {c : ℝ} (hc : 0 < c) :
    |th3 c - 1| ≤ 2 * (𝒜        (-c) / (1 - 𝒜        (-c))) := by
  rw [th3_split_zero hc, add_sub_cancel_left]
  have hnn : 0 ≤ ∑' n : ℕ, 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    tsum_nonneg fun _ => (𝒪            _).le
  rw [abs_of_nonneg (by linarith)]
  linarith [tsum_exp_neg_succ_sq_le hc]

private lemma th4_sub_one_abs_le {c : ℝ} (hc : 0 < c) :
    |th4 c - 1| ≤ 2 * (𝒜        (-c) / (1 - 𝒜        (-c))) := by
  rw [th4_split_zero hc, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum : Summable fun n : ℕ =>
      ‖(-1 : ℝ) ^ (n + 1) * 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2)‖ := by
    refine (summable_exp_neg_succ_sq hc).congr fun n => ?_
    simp only [𝒴               , abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (𝒪            _)]
  have hle : |∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2)| ≤
      ∑' n : ℕ, 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    calc
      |∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2)|
          = ‖∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2)‖ := rfl
      _ ≤ ∑' n : ℕ, ‖(-1 : ℝ) ^ (n + 1) * 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2)‖ :=
            norm_tsum_le_tsum_norm hsum
      _ = ∑' n : ℕ, 𝒜        (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
            refine tsum_congr fun n => ?_
            simp only [𝒴               , abs_mul, abs_neg_one_pow, one_mul,
              abs_of_pos (𝒪            _)]
  linarith [tsum_exp_neg_succ_sq_le hc]

private lemma exp_neg_two_le_quarter : 𝒜        (-2 : ℝ) ≤ 1 / 4 := by
  have he1 : (2 : ℝ) ≤ 𝒜        1 := by linarith [𝕂                   (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ 𝒜        2 := by
    have h2 : 𝒜        2 = 𝒜        1 * 𝒜        1 := by
      rw [← 𝒯           ]
      norm_num
    rw [h2]
    nlinarith
  rw [𝓵           ]
  have hpos : 0 < 𝒜        2 := 𝒪            2
  rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
  linarith

private lemma th4_pos_of_two_le {c : ℝ} (hc : 2 ≤ c) : 0 < th4 c := by
  have hc0 : 0 < c := by linarith
  have hr : 𝒜        (-c) ≤ 1 / 4 :=
    le_trans (𝓂.mpr               (by linarith)) exp_neg_two_le_quarter
  have h1r : 3 / 4 ≤ 1 - 𝒜        (-c) := by linarith
  have hdiv : 𝒜        (-c) / (1 - 𝒜        (-c)) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - 𝒜        (-c))]
    linarith
  have habs := th4_sub_one_abs_le hc0
  rw [abs_le] at habs
  linarith

private lemma th3_pos {c : ℝ} (hc : 0 < c) : 0 < th3 c := by
  have hge : 𝒜        (-c * ((0 : ℤ) : ℝ) ^ 2) ≤ th3 c :=
    (summable_th3 hc).le_tsum 0 fun _ _ => (𝒪            _).le
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    𝔍            ] at hge
  linarith

private lemma th2_pos {c : ℝ} (hc : 0 < c) : 0 < th2 c := by
  have hge : 𝒜        (-c * (((0 : ℤ) : ℝ) + 1 / 2) ^ 2) ≤ th2 c :=
    (summable_th2 hc).le_tsum 0 fun _ _ => (𝒪            _).le
  linarith [𝒪            (-c * (((0 : ℤ) : ℝ) + 1 / 2) ^ 2)]

private lemma th4_le_th3 {c : ℝ} (hc : 0 < c) : th4 c ≤ th3 c := by
  refine (summable_th4 hc).tsum_le_tsum (fun n => ?_) (summable_th3 hc)
  have hle : (-1 : ℝ) ^ n.natAbs ≤ 1 := by
    rcases 𝓙               n.natAbs with h | h
    · rw [h.neg_one_pow]
    · rw [h.neg_one_pow]; norm_num
  nlinarith [𝒪            (-c * (n : ℝ) ^ 2)]

private lemma th3_half_pi_eq_add :
    th3 (Real.pi / 2) = th3 (2 * Real.pi) + th2 (2 * Real.pi) := by
  have hhc : 0 < Real.pi / 2 := by positivity
  have hsum := (evenOddIntEquiv.summable_iff (f := fun m : ℤ =>
    𝒜        (-(Real.pi / 2) * (m : ℝ) ^ 2))).mpr (summable_th3 hhc)
  have h1 := hsum.comp_injective Sum.inl_injective
  have h2 := hsum.comp_injective Sum.inr_injective
  rw [th3, ← evenOddIntEquiv.tsum_eq]
  change (∑' x : ℤ ⊕ ℤ,
    ((fun m : ℤ => 𝒜        (-(Real.pi / 2) * (m : ℝ) ^ 2)) ∘ evenOddIntEquiv) x) = _
  rw [h1.tsum_sum h2, th3, th2]
  congr 1
  · refine tsum_congr fun n => ?_
    simp only [𝒰                  , evenOddIntEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
      𝓸           , 𝓮             ]
    congr 1
    ring
  · refine tsum_congr fun n => ?_
    simp only [𝒰                  , evenOddIntEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
      𝒸           , 𝓸           , 𝓮             , 𝓌           ]
    congr 1
    ring

private lemma th2_two_pi_eq :
    th2 (2 * Real.pi) = (𝒞         2 - 1) * th3 (2 * Real.pi) := by
  have hpois := 𝔷                            (by norm_num : (0 : ℝ) < 2)
  have hL : (∑' n : ℤ, 𝒜        (-Real.pi * 2 * (n : ℝ) ^ 2)) = th3 (2 * Real.pi) := by
    rw [th3]
    refine tsum_congr fun n => ?_
    congr 1
    ring
  have hR : (∑' n : ℤ, 𝒜        (-Real.pi / 2 * (n : ℝ) ^ 2)) = th3 (Real.pi / 2) := by
    rw [th3]
    refine tsum_congr fun n => ?_
    congr 1
    ring
  rw [hL, hR, ← 𝓥                 2, th3_half_pi_eq_add] at hpois
  have hsq : 𝒞         2 ≠ 0 := by positivity
  have hmul : 𝒞         2 * th3 (2 * Real.pi) = th3 (2 * Real.pi) + th2 (2 * Real.pi) := by
    calc
      𝒞         2 * th3 (2 * Real.pi)
          = 𝒞         2 * (1 / 𝒞         2 * (th3 (2 * Real.pi) + th2 (2 * Real.pi))) := by
              rw [← hpois]
      _ = (𝒞         2 * (1 / 𝒞         2)) * (th3 (2 * Real.pi) + th2 (2 * Real.pi)) := by ring
      _ = 1 * (th3 (2 * Real.pi) + th2 (2 * Real.pi)) := by rw [mul_one_div_cancel hsq]
      _ = th3 (2 * Real.pi) + th2 (2 * Real.pi) := one_mul _
  linarith

private lemma th3_pi_sq_eq_sqrt_two_mul_th4_pi_sq :
    th3 Real.pi ^ 2 = 𝒞         2 * th4 Real.pi ^ 2 := by
  have hpi : 0 < Real.pi := 𝒻          
  have h3 := th3_sq_eq hpi
  have h4 := th4_sq_eq hpi
  have hr := th2_two_pi_eq
  have hs2 : 𝒞         2 ^ 2 = 2 := 𝒽            (by norm_num)
  have hnum : (1 : ℝ) + (𝒞         2 - 1) ^ 2 = 𝒞         2 * (1 - (𝒞         2 - 1) ^ 2) := by
    have hL : (1 : ℝ) + (𝒞         2 - 1) ^ 2 = 4 - 2 * 𝒞         2 := by nlinarith [hs2]
    have hR1 : (1 : ℝ) - (𝒞         2 - 1) ^ 2 = 2 * 𝒞         2 - 2 := by nlinarith [hs2]
    rw [hL, hR1]
    nlinarith [hs2]
  rw [h3, h4, hr]
  calc
    th3 (2 * Real.pi) ^ 2 + ((𝒞         2 - 1) * th3 (2 * Real.pi)) ^ 2
        = (1 + (𝒞         2 - 1) ^ 2) * th3 (2 * Real.pi) ^ 2 := by ring
    _ = 𝒞         2 * (1 - (𝒞         2 - 1) ^ 2) * th3 (2 * Real.pi) ^ 2 := by rw [hnum]
    _ = 𝒞         2 * (th3 (2 * Real.pi) ^ 2 - ((𝒞         2 - 1) * th3 (2 * Real.pi)) ^ 2) := by
          ring

private lemma th2_pi_eq_th4_pi : th2 Real.pi = th4 Real.pi := by
  have hpi : 0 < Real.pi := 𝒻          
  have h2 := th2_sq_eq hpi
  have h4 := th4_sq_eq hpi
  have hr := th2_two_pi_eq
  have hs2 : 𝒞         2 ^ 2 = 2 := 𝒽            (by norm_num)
  have hsq : th2 Real.pi ^ 2 = th4 Real.pi ^ 2 := by
    rw [h2, h4, hr]
    nlinarith
  have h2p : 0 ≤ th2 Real.pi := (th2_pos hpi).le
  have h4p : 0 ≤ th4 Real.pi := (th4_pos_of_two_le (by linarith [𝓅               ])).le
  exact (sq_eq_sq₀ h2p h4p).mp hsq

/-!
Part 2: Gauss AGM Integral, Landen Transformation, and Beta Integral
-/

private noncomputable def ellInt (a b x : ℝ) : ℝ :=
  1 / 𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2))

private noncomputable def J (a b : ℝ) : ℝ :=
  ∫ x : ℝ, ellInt a b x

private lemma ellInt_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 < ellInt a b x := by
  rw [ellInt]
  positivity

private lemma ellInt_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (ellInt a b) := by
  refine continuous_const.div ?_ (fun x => by positivity)
  exact ((continuous_pow 2 |>.add continuous_const).mul
    (continuous_pow 2 |>.add continuous_const)).sqrt

private lemma ellInt_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    𝓣                        (ellInt a b) := by
  let m : ℝ := min (min a b) 1
  have hm : 0 < m := lt_min (lt_min ha hb) one_pos
  have hma : m ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmb : m ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm1 : m ≤ 1 := min_le_right _ _
  have hdom : 𝓣                        (fun x : ℝ => (1 / m ^ 2) * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (1 / m ^ 2)
  refine hdom.mono' (ellInt_continuous ha hb).aestronglyMeasurable ?_
  refine 𝒬                           fun x => ?_
  rw [𝒴               , abs_of_pos (ellInt_pos ha hb x), ellInt]
  have h1 : m ^ 2 * (1 + x ^ 2) ≤ x ^ 2 + a ^ 2 := by
    have hm2 : m ^ 2 ≤ 1 := by nlinarith
    have hma2 : m ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith [sq_nonneg x]
  have h2 : m ^ 2 * (1 + x ^ 2) ≤ x ^ 2 + b ^ 2 := by
    have hm2 : m ^ 2 ≤ 1 := by nlinarith
    have hmb2 : m ^ 2 ≤ b ^ 2 := by nlinarith
    nlinarith [sq_nonneg x]
  have hprod : (m ^ 2 * (1 + x ^ 2)) ^ 2 ≤ (x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) := by
    rw [sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hsqrt : m ^ 2 * (1 + x ^ 2) ≤ 𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
    calc
      m ^ 2 * (1 + x ^ 2) = 𝒞         ((m ^ 2 * (1 + x ^ 2)) ^ 2) :=
        (𝓁            (by positivity)).symm
      _ ≤ 𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := 𝔁                 hprod
  have hrhs : (1 / m ^ 2) * (1 + x ^ 2)⁻¹ = 1 / (m ^ 2 * (1 + x ^ 2)) := by
    rw [one_div, one_div, mul_inv]
  rw [hrhs]
  exact one_div_le_one_div_of_le (by positivity) hsqrt

private lemma J_eq_two_mul_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    J a b = 2 * ∫ x in Set.Ioi (0 : ℝ), ellInt a b x := by
  have hint := ellInt_integrable ha hb
  have huniv : J a b = ∫ x in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), ellInt a b x := by
    rw [Set.Iic_union_Ioi, 𝓛                             , J]
  rw [huniv, 𝔑                               (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint.integrableOn hint.integrableOn, 𝔖                                         ]
  have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y
    simp only [𝓲            , 𝓻          , Set.mem_Iio]
    constructor
    · rintro ⟨x, hx, rfl⟩; linarith
    · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
  have hneg : ∫ x in Set.Iio (0 : ℝ), ellInt a b x = ∫ x in Set.Ioi (0 : ℝ), ellInt a b x := by
    rw [← himg, 𝒶                                                       measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    refine 𝒳                                   measurableSet_Ioi fun x _ => ?_
    simp only [abs_neg, abs_one, one_smul, ellInt, neg_sq]
  rw [hneg]
  ring

private lemma J_landen {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    J ((a + b) / 2) (𝒞         (a * b)) = J a b := by
  set A : ℝ := (a + b) / 2
  set B : ℝ := 𝒞         (a * b)
  let f : ℝ → ℝ := fun x => (x - a * b / x) / 2
  let f' : ℝ → ℝ := fun x => (1 + a * b / x ^ 2) / 2
  have himg : f '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext u
    simp only [𝓲            , 𝓻          , Set.mem_univ, iff_true]
    let r : ℝ := 𝒞         (u ^ 2 + a * b)
    have hr2 : r ^ 2 = u ^ 2 + a * b := 𝒽            (by positivity)
    have hrpos : 0 < r := 𝓱.mpr             (by positivity)
    have hxpos : 0 < u + r := by
      have hab : 0 < a * b := mul_pos ha hb
      have hlt : u ^ 2 < r ^ 2 := by linarith
      have habs : |u| < r := by
        rw [← 𝔸                  , ← 𝓁            hrpos.le]
        exact 𝔀                 (sq_nonneg u) hlt
      linarith [neg_le_abs u]
    refine ⟨u + r, hxpos, ?_⟩
    dsimp only [f]
    have hdiv : a * b / (u + r) = r - u := by
      rw [div_eq_iff hxpos.ne']
      nlinarith
    rw [hdiv]
    ring
  have hinj : 𝔙         f (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    dsimp only [f] at hxy
    have h1 : x - a * b / x = y - a * b / y := by linarith
    have h2 : (x - a * b / x) * (x * y) = (y - a * b / y) * (x * y) := by rw [h1]
    have hl : (x - a * b / x) * (x * y) = x ^ 2 * y - a * b * y := by
      calc
        (x - a * b / x) * (x * y) = x * (x * y) - (a * b / x * x) * y := by ring
        _ = x ^ 2 * y - a * b * y := by rw [div_mul_cancel₀ _ hx'.ne']; ring
    have hr : (y - a * b / y) * (x * y) = y ^ 2 * x - a * b * x := by
      calc
        (y - a * b / y) * (x * y) = y * (x * y) - (a * b / y * y) * x := by ring
        _ = y ^ 2 * x - a * b * x := by rw [div_mul_cancel₀ _ hy'.ne']; ring
    rw [hl, hr] at h2
    have hfac : (x - y) * (x * y + a * b) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hsub | hpos
    · linarith
    · exfalso; nlinarith [mul_pos hx' hy', mul_pos ha hb]
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Set.Ioi (0 : ℝ)) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt (fun t : ℝ => t - a * b * t⁻¹) (1 - a * b * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_id x).sub ((hasDerivAt_inv hx0).const_mul (a * b))
    have h2 : HasDerivAt f ((1 - a * b * (-(x ^ 2)⁻¹)) / 2) x := by
      have heq : f = fun t => (t - a * b * t⁻¹) / 2 := by
        ext t
        show (t - a * b / t) / 2 = (t - a * b * t⁻¹) / 2
        rw [div_eq_mul_inv (a * b) t]
      rw [heq]
      exact h1.div_const 2
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    dsimp only [f']
    rw [div_eq_mul_inv (a * b) (x ^ 2)]
    ring
  have hsub : J A B = ∫ x in Set.Ioi (0 : ℝ), |f' x| • ellInt A B (f x) := by
    rw [J, ← 𝓛                             , ← himg]
    exact 𝒶                                                       measurableSet_Ioi hderiv hinj
      (ellInt A B)
  rw [hsub, J_eq_two_mul_Ioi ha hb, ← 𝓇                               ]
  refine 𝒳                                   measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  have hfp : 0 < f' x := by dsimp only [f']; positivity
  rw [smul_eq_mul, abs_of_pos hfp, ellInt, ellInt]
  have hf'eq : f' x = (x ^ 2 + a * b) / (2 * x ^ 2) := by
    dsimp only [f']
    rw [eq_div_iff (by positivity : 2 * x ^ 2 ≠ 0)]
    calc
      (1 + a * b / x ^ 2) / 2 * (2 * x ^ 2) = x ^ 2 + a * b / x ^ 2 * x ^ 2 := by ring
      _ = x ^ 2 + a * b := by rw [div_mul_cancel₀ _ (by positivity)]
  have hA2 : f x ^ 2 + A ^ 2 = (x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) / (4 * x ^ 2) := by
    dsimp only [f, A]
    rw [eq_div_iff (by positivity : 4 * x ^ 2 ≠ 0)]
    have hinv : a * b / x * x = a * b := div_mul_cancel₀ _ hx'.ne'
    calc
      (((x - a * b / x) / 2) ^ 2 + ((a + b) / 2) ^ 2) * (4 * x ^ 2)
          = (x ^ 2 - 2 * x * (a * b / x * x) / x + (a * b / x * x) ^ 2 / x ^ 2) * x ^ 2 +
              (a + b) ^ 2 * x ^ 2 := by
            rw [hinv]
            calc
              (((x - a * b / x) / 2) ^ 2 + ((a + b) / 2) ^ 2) * (4 * x ^ 2)
                  = (x ^ 2 - 2 * x * (a * b / x) + (a * b / x) ^ 2) * x ^ 2 +
                      (a + b) ^ 2 * x ^ 2 := by ring
              _ = (x ^ 2 - 2 * x * (a * b) / x + (a * b) ^ 2 / x ^ 2) * x ^ 2 +
                      (a + b) ^ 2 * x ^ 2 := by
                    congr 2; ring
      _ = x ^ 4 - 2 * a * b * x ^ 2 + (a * b) ^ 2 + (a + b) ^ 2 * x ^ 2 := by
            rw [hinv]
            have h3 : (2 * x * (a * b) / x) * x ^ 2 = 2 * a * b * x ^ 2 := by
              calc
                (2 * x * (a * b) / x) * x ^ 2 = (2 * (a * b)) * (x / x) * x ^ 2 := by ring
                _ = 2 * a * b * x ^ 2 := by rw [div_self hx'.ne']; ring
            have h4 : ((a * b) ^ 2 / x ^ 2) * x ^ 2 = (a * b) ^ 2 :=
              div_mul_cancel₀ _ (by positivity)
            linear_combination -h3 + h4
      _ = (x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) := by ring
  have hB2 : f x ^ 2 + B ^ 2 = ((x ^ 2 + a * b) / (2 * x)) ^ 2 := by
    dsimp only [f, B]
    rw [𝒽            (by positivity)]
    have hinv : a * b / x * x = a * b := div_mul_cancel₀ _ hx'.ne'
    have h4x : (4 * x ^ 2 : ℝ) ≠ 0 := by positivity
    refine mul_right_cancel₀ h4x ?_
    have hL : (((x - a * b / x) / 2) ^ 2 + a * b) * (4 * x ^ 2) =
        x ^ 4 + 2 * a * b * x ^ 2 + (a * b) ^ 2 := by
      calc
        (((x - a * b / x) / 2) ^ 2 + a * b) * (4 * x ^ 2)
            = x ^ 4 - 2 * x ^ 2 * (a * b / x * x) + (a * b / x * x) ^ 2 + 4 * a * b * x ^ 2 := by
                ring
        _ = x ^ 4 + 2 * a * b * x ^ 2 + (a * b) ^ 2 := by rw [hinv]; ring
    have hR : ((x ^ 2 + a * b) / (2 * x)) ^ 2 * (4 * x ^ 2) =
        x ^ 4 + 2 * a * b * x ^ 2 + (a * b) ^ 2 := by
      have hsq : ((x ^ 2 + a * b) / (2 * x)) ^ 2 = (x ^ 2 + a * b) ^ 2 / (4 * x ^ 2) := by
        rw [div_pow]
        congr 1
        ring
      rw [hsq, div_mul_cancel₀ _ h4x]
      ring
    linarith
  have hsqrt :
      𝒞         ((f x ^ 2 + A ^ 2) * (f x ^ 2 + B ^ 2)) =
        𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) * ((x ^ 2 + a * b) / (4 * x ^ 2)) := by
    rw [hA2, hB2, 𝓜             (by positivity), 𝓁            (by positivity),
      𝔈             (by positivity)]
    have h4x : 𝒞         (4 * x ^ 2) = 2 * x := by
      have heq : 4 * x ^ 2 = (2 * x) ^ 2 := by ring
      rw [heq, 𝓁            (by positivity)]
    rw [h4x]
    ring
  rw [hf'eq, hsqrt]
  have hd1 : 𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) ≠ 0 := by positivity
  have hd2 : x ^ 2 + a * b ≠ 0 := by positivity
  have hd3 : (4 * x ^ 2 : ℝ) ≠ 0 := by positivity
  have hden : 𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) * ((x ^ 2 + a * b) / (4 * x ^ 2)) ≠ 0 :=
    mul_ne_zero hd1 (div_ne_zero hd2 hd3)
  rw [mul_one_div, mul_one_div, div_eq_div_iff hden hd1]
  calc
    (x ^ 2 + a * b) / (2 * x ^ 2) * 𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2))
        = (2 * ((x ^ 2 + a * b) / (4 * x ^ 2))) *
            𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
          congr 1
          rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
          ring
    _ = 2 * (𝒞         ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) * ((x ^ 2 + a * b) / (4 * x ^ 2))) := by
          ring

private lemma J_scale {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    J (c * a) (c * b) = c⁻¹ * J a b := by
  rw [J_eq_two_mul_Ioi (mul_pos hc ha) (mul_pos hc hb), J_eq_two_mul_Ioi ha hb]
  have hcomp := 𝔓                                        (ellInt (c * a) (c * b)) (0 : ℝ) hc
  rw [mul_zero, smul_eq_mul] at hcomp
  have hpt : ∫ x in Set.Ioi (0 : ℝ), ellInt (c * a) (c * b) (c * x) =
      (c ^ 2)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), ellInt a b x := by
    rw [← 𝓇                               ]
    refine 𝒳                                   measurableSet_Ioi fun x _ => ?_
    simp only [ellInt]
    have hfac : ((c * x) ^ 2 + (c * a) ^ 2) * ((c * x) ^ 2 + (c * b) ^ 2) =
        (c ^ 2) ^ 2 * ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by ring
    rw [hfac, 𝓜             (by positivity), 𝓁            (by positivity), one_div,
      mul_inv, one_div]
  rw [hpt] at hcomp
  have hI : ∫ x in Set.Ioi (0 : ℝ), ellInt (c * a) (c * b) x =
      c⁻¹ * ∫ x in Set.Ioi (0 : ℝ), ellInt a b x := by
    have h1 := congrArg (fun t => c * t) hcomp.symm
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
    rw [h1, ← mul_assoc, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hI]
  ring

private lemma J_one_one : J 1 1 = Real.pi := by
  have heq : ellInt 1 1 = fun x : ℝ => (1 + x ^ 2)⁻¹ := by
    ext x
    simp only [ellInt, one_pow]
    rw [← sq, 𝓁            (by positivity), one_div, add_comm]
  rw [J, heq, integral_univ_inv_one_add_sq]

private lemma J_diag {c : ℝ} (hc : 0 < c) : J c c = Real.pi / c := by
  have h := J_scale (a := 1) (b := 1) (c := c) one_pos one_pos hc
  rw [mul_one, J_one_one] at h
  rw [div_eq_inv_mul]
  exact h

private lemma J_le_of_le {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : J a₂ b₂ ≤ J a₁ b₁ := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  refine 𝔒                           (ellInt_integrable ha₂ hb₂) (ellInt_integrable ha₁ hb₁) ?_
  intro x
  simp only [ellInt]
  refine one_div_le_one_div_of_le (by positivity) (𝔁                 ?_)
  have h1 : x ^ 2 + a₁ ^ 2 ≤ x ^ 2 + a₂ ^ 2 := by nlinarith
  have h2 : x ^ 2 + b₁ ^ 2 ≤ x ^ 2 + b₂ ^ 2 := by nlinarith
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma J_theta_iter (n : ℕ) :
    J (th3 (2 ^ n * Real.pi) ^ 2) (th4 (2 ^ n * Real.pi) ^ 2) =
      J (th3 Real.pi ^ 2) (th4 Real.pi ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set c : ℝ := 2 ^ n * Real.pi
    have hc2 : 2 ≤ c := by
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith [𝓅               ]
    have hc0 : 0 < c := by linarith
    have h3p : 0 < th3 c := th3_pos hc0
    have h4p : 0 < th4 c := th4_pos_of_two_le hc2
    have h2n : (2 : ℝ) ^ (n + 1) * Real.pi = 2 * c := by
      dsimp only [c]; rw [pow_succ]; ring
    rw [h2n, ← th3_agm hc0]
    have hgm : th4 (2 * c) ^ 2 = 𝒞         (th3 c ^ 2 * th4 c ^ 2) := by
      rw [← th3_mul_th4_eq hc0, ← mul_pow, 𝓁            (mul_pos h3p h4p).le]
    rw [hgm, J_landen (sq_pos_of_pos h3p) (sq_pos_of_pos h4p), ih]

private lemma tendsto_th3_iter :
    Filter.Tendsto (fun n : ℕ => th3 (2 ^ n * Real.pi)) 𝒥            (nhds 1) := by
  have hexp : Filter.Tendsto (fun n : ℕ => 𝒜        (-(2 ^ n * Real.pi))) 𝒥            (nhds 0) := by
    have hq0 : 0 ≤ qVal := (𝒪            _).le
    have hq1 : qVal < 1 := 𝒱.mpr                   (by linarith [𝒻          ])
    have hpow : Filter.Tendsto (fun n : ℕ => qVal ^ n) 𝒥            (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    refine squeeze_zero (fun n => (𝒪            _).le) (fun n => ?_) hpow
    have hge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (𝓾                   (n := n)).le
    calc
      𝒜        (-(2 ^ n * Real.pi)) ≤ 𝒜        (-((n : ℝ) * Real.pi)) :=
        𝓂.mpr               (by nlinarith [𝒻          ])
      _ = 𝒜        ((n : ℕ) * (-Real.pi)) := by congr 1; ring
      _ = qVal ^ n := 𝒵                (-Real.pi) n
  have hbound : Filter.Tendsto
      (fun n : ℕ => 2 * (𝒜        (-(2 ^ n * Real.pi)) / (1 - 𝒜        (-(2 ^ n * Real.pi)))))
      𝒥            (nhds 0) := by
    have h0 : (2 : ℝ) * ((0 : ℝ) / (1 - 0)) = 0 := by norm_num
    rw [← h0]
    exact (hexp.div (tendsto_const_nhds.sub hexp) (by norm_num)).const_mul 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hbound
  rcases hbound ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hc0 : 0 < 2 ^ n * Real.pi := by positivity
  have h1 := th3_sub_one_abs_le hc0
  have h2 := hN n hn
  rw [𝓖           , sub_zero] at h2
  have hnn : 0 ≤ 2 * (𝒜        (-(2 ^ n * Real.pi)) / (1 - 𝒜        (-(2 ^ n * Real.pi)))) := by
    have hlt : 𝒜        (-(2 ^ n * Real.pi)) < 1 := 𝒱.mpr                   (by linarith)
    positivity
  rw [abs_of_nonneg hnn] at h2
  rw [𝓖           ]
  linarith

private lemma tendsto_th4_iter :
    Filter.Tendsto (fun n : ℕ => th4 (2 ^ n * Real.pi)) 𝒥            (nhds 1) := by
  have hexp : Filter.Tendsto (fun n : ℕ => 𝒜        (-(2 ^ n * Real.pi))) 𝒥            (nhds 0) := by
    have hq0 : 0 ≤ qVal := (𝒪            _).le
    have hq1 : qVal < 1 := 𝒱.mpr                   (by linarith [𝒻          ])
    have hpow : Filter.Tendsto (fun n : ℕ => qVal ^ n) 𝒥            (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    refine squeeze_zero (fun n => (𝒪            _).le) (fun n => ?_) hpow
    have hge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (𝓾                   (n := n)).le
    calc
      𝒜        (-(2 ^ n * Real.pi)) ≤ 𝒜        (-((n : ℝ) * Real.pi)) :=
        𝓂.mpr               (by nlinarith [𝒻          ])
      _ = 𝒜        ((n : ℕ) * (-Real.pi)) := by congr 1; ring
      _ = qVal ^ n := 𝒵                (-Real.pi) n
  have hbound : Filter.Tendsto
      (fun n : ℕ => 2 * (𝒜        (-(2 ^ n * Real.pi)) / (1 - 𝒜        (-(2 ^ n * Real.pi)))))
      𝒥            (nhds 0) := by
    have h0 : (2 : ℝ) * ((0 : ℝ) / (1 - 0)) = 0 := by norm_num
    rw [← h0]
    exact (hexp.div (tendsto_const_nhds.sub hexp) (by norm_num)).const_mul 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hbound
  rcases hbound ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hc0 : 0 < 2 ^ n * Real.pi := by positivity
  have h1 := th4_sub_one_abs_le hc0
  have h2 := hN n hn
  rw [𝓖           , sub_zero] at h2
  have hnn : 0 ≤ 2 * (𝒜        (-(2 ^ n * Real.pi)) / (1 - 𝒜        (-(2 ^ n * Real.pi)))) := by
    have hlt : 𝒜        (-(2 ^ n * Real.pi)) < 1 := 𝒱.mpr                   (by linarith)
    positivity
  rw [abs_of_nonneg hnn] at h2
  rw [𝓖           ]
  linarith

private lemma J_theta_pi_eq_pi :
    J (th3 Real.pi ^ 2) (th4 Real.pi ^ 2) = Real.pi := by
  have hlo : ∀ n : ℕ, Real.pi / th3 (2 ^ n * Real.pi) ^ 2 ≤
      J (th3 Real.pi ^ 2) (th4 Real.pi ^ 2) := by
    intro n
    set c : ℝ := 2 ^ n * Real.pi
    have hc2 : 2 ≤ c := by
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith [𝓅               ]
    have hc0 : 0 < c := by linarith
    have h3p : 0 < th3 c := th3_pos hc0
    have h4p : 0 < th4 c := th4_pos_of_two_le hc2
    have hle : th4 c ^ 2 ≤ th3 c ^ 2 := by nlinarith [th4_le_th3 hc0]
    rw [← J_theta_iter n, ← J_diag (sq_pos_of_pos h3p)]
    exact J_le_of_le (sq_pos_of_pos h3p) (sq_pos_of_pos h4p) le_rfl hle
  have hhi : ∀ n : ℕ, J (th3 Real.pi ^ 2) (th4 Real.pi ^ 2) ≤
      Real.pi / th4 (2 ^ n * Real.pi) ^ 2 := by
    intro n
    set c : ℝ := 2 ^ n * Real.pi
    have hc2 : 2 ≤ c := by
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith [𝓅               ]
    have hc0 : 0 < c := by linarith
    have h3p : 0 < th3 c := th3_pos hc0
    have h4p : 0 < th4 c := th4_pos_of_two_le hc2
    have hle : th4 c ^ 2 ≤ th3 c ^ 2 := by nlinarith [th4_le_th3 hc0]
    rw [← J_theta_iter n, ← J_diag (sq_pos_of_pos h4p)]
    exact J_le_of_le (sq_pos_of_pos h4p) (sq_pos_of_pos h4p) hle le_rfl
  have htlo : Filter.Tendsto (fun n : ℕ => Real.pi / th3 (2 ^ n * Real.pi) ^ 2)
      𝒥            (nhds Real.pi) := by
    have h : Filter.Tendsto (fun n : ℕ => Real.pi / th3 (2 ^ n * Real.pi) ^ 2)
        𝒥            (nhds (Real.pi / (1 : ℝ) ^ 2)) :=
      𝓫                  tendsto_const_nhds (tendsto_th3_iter.pow 2) (by norm_num)
    simpa only [one_pow, div_one] using h
  have hthi : Filter.Tendsto (fun n : ℕ => Real.pi / th4 (2 ^ n * Real.pi) ^ 2)
      𝒥            (nhds Real.pi) := by
    have h : Filter.Tendsto (fun n : ℕ => Real.pi / th4 (2 ^ n * Real.pi) ^ 2)
        𝒥            (nhds (Real.pi / (1 : ℝ) ^ 2)) :=
      𝓫                  tendsto_const_nhds (tendsto_th4_iter.pow 2) (by norm_num)
    simpa only [one_pow, div_one] using h
  have h1 : Real.pi ≤ J (th3 Real.pi ^ 2) (th4 Real.pi ^ 2) :=
    le_of_tendsto_of_tendsto htlo tendsto_const_nhds (𝒬                           hlo)
  have h2 : J (th3 Real.pi ^ 2) (th4 Real.pi ^ 2) ≤ Real.pi :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hthi (𝒬                           hhi)
  linarith

private lemma beta_real_eq :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) =
      𝒦          (1 / 4) * 𝒦          (1 / 2) / 𝒦          (3 / 4) := by
  have hu : 0 < ((1 / 4 : ℝ) : ℂ).re := by norm_num
  have hv : 0 < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  have hconv := 𝔪                               hu hv
  have hbg := 𝔫                                       hu hv
  have hsum : ((1 / 4 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
  rw [hsum, 𝓘                   , 𝓘                   , 𝓘                   ] at hbg
  have hre := congrArg 𝔦          hbg
  simp only [𝔩             , 𝓺                , 𝔨                , mul_zero, zero_mul, sub_zero] at hre
  have hbi : (𝓴                    ((1 / 4 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)).re =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    rw [𝓴                   , intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcomm := 𝔅.integral_comp_comm             hconv.1
    change 𝔅             _ = _
    rw [← hcomm, 𝔔                                         ]
    refine 𝒳                                   measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have he1 : ((1 / 4 : ℝ) : ℂ) - 1 = ((-(3 / 4 : ℝ) : ℝ) : ℂ) := by norm_num
    have he2 : ((1 / 2 : ℝ) : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    have h1t : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
    change ((t : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * (1 - (t : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) - 1)).re = _
    rw [he1, he2, h1t, ← 𝓷                   ht0, ← 𝓷                   ht1,
      ← 𝔧                 , 𝓺                ]
  rw [hbi] at hre
  have hg34 : 𝒦          (3 / 4) ≠ 0 := (𝓚                     (by norm_num)).ne'
  rw [eq_div_iff hg34, mul_comm]
  exact hre.symm

private lemma beta_real_eq_J :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) =
      𝒞         2 * J 1 (1 / 𝒞         2) := by
  let f : ℝ → ℝ := fun x => 1 / (1 + x ^ 2) ^ 2
  let f' : ℝ → ℝ := fun x => -4 * x / (1 + x ^ 2) ^ 3
  have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [𝓲            , 𝓻          , Set.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp only [f]
      have hgt : 1 < (1 + x ^ 2) ^ 2 := by nlinarith [sq_pos_of_pos hx]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr hgt⟩
    · rintro ⟨ht0, ht1⟩
      have hsqt0 : 0 < 𝒞         t := 𝓱.mpr             ht0
      have hsqt1 : 𝒞         t < 1 := by
        rw [← 𝔹            ]
        exact 𝔀                 ht0.le ht1
      have hinv1 : 1 < 1 / 𝒞         t := (one_lt_div hsqt0).mpr hsqt1
      let x : ℝ := 𝒞         (1 / 𝒞         t - 1)
      have hxpos : 0 < x := 𝓱.mpr             (by linarith)
      refine ⟨x, hxpos, ?_⟩
      dsimp only [f, x]
      rw [𝒽            (by linarith)]
      have h1 : 1 + (1 / 𝒞         t - 1) = 1 / 𝒞         t := by ring
      rw [h1, one_div_pow, 𝒽            ht0.le, one_div_one_div]
  have hinj : 𝔙         f (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    dsimp only [f] at hxy
    have hsq : (1 + x ^ 2) ^ 2 = (1 + y ^ 2) ^ 2 := by
      have h1 := congrArg Inv.inv hxy
      simpa only [one_div, inv_inv] using h1
    have h1 : 1 + x ^ 2 = 1 + y ^ 2 := (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have h2 : x ^ 2 = y ^ 2 := by linarith
    exact (sq_eq_sq₀ hx'.le hy'.le).mp h2
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Set.Ioi (0 : ℝ)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => (1 + u ^ 2) ^ 2) (2 * (1 + x ^ 2) ^ 1 * (2 * x)) x := by
      have hbase : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * x) x := by
        have hp := (hasDerivAt_pow 2 x).const_add (1 : ℝ)
        refine hp.congr_deriv ?_
        norm_num
      exact hbase.pow 2
    have h2 : HasDerivAt f (-(2 * (1 + x ^ 2) ^ 1 * (2 * x)) / ((1 + x ^ 2) ^ 2) ^ 2) x := by
      have heq : f = fun u => ((1 + u ^ 2) ^ 2)⁻¹ := by
        ext u; dsimp only [f]; rw [one_div]
      rw [heq]
      exact h1.inv (by positivity)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    dsimp only [f']
    have hp : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [← himg, 𝒶                                                       measurableSet_Ioi hderiv hinj]
  have hpt : ∫ x in Set.Ioi (0 : ℝ),
      |f' x| • (f x ^ (-(3 / 4 : ℝ)) * (1 - f x) ^ (-(1 / 2 : ℝ))) =
      ∫ x in Set.Ioi (0 : ℝ), 4 * ellInt (𝒞         2) 1 x := by
    refine 𝒳                                   measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := hx
    set u : ℝ := 1 + x ^ 2
    have hu : 0 < u := by positivity
    have hf'abs : |f' x| = 4 * x / u ^ 3 := by
      dsimp only [f', u]
      have hneg : -4 * x / (1 + x ^ 2) ^ 3 = -(4 * x / (1 + x ^ 2) ^ 3) := by ring
      rw [hneg, abs_neg, abs_of_pos (by positivity)]
    have hfx1 : f x ^ (-(3 / 4 : ℝ)) = u * 𝒞         u := by
      dsimp only [f, u]
      rw [one_div, ← 𝓦                 (1 + x ^ 2) 2, ← 𝔉             hu.le,
        ← 𝔊             hu.le]
      have hexp : (-((2 : ℕ) : ℝ)) * -(3 / 4 : ℝ) = (1 : ℝ) + 1 / 2 := by norm_num
      rw [hexp, 𝕁             hu, 𝕀            , ← 𝓥                ]
    have h1mf : 1 - f x = x ^ 2 * (x ^ 2 + 2) / u ^ 2 := by
      dsimp only [f, u]
      rw [eq_div_iff (by positivity : (1 + x ^ 2) ^ 2 ≠ 0)]
      calc
        (1 - 1 / (1 + x ^ 2) ^ 2) * (1 + x ^ 2) ^ 2
            = (1 + x ^ 2) ^ 2 - 1 / (1 + x ^ 2) ^ 2 * (1 + x ^ 2) ^ 2 := by ring
        _ = (1 + x ^ 2) ^ 2 - 1 := by rw [div_mul_cancel₀ _ (by positivity)]
        _ = x ^ 2 * (x ^ 2 + 2) := by ring
    have hfx2 : (1 - f x) ^ (-(1 / 2 : ℝ)) = u / (x * 𝒞         (x ^ 2 + 2)) := by
      rw [h1mf, 𝔉             (by positivity), ← 𝓥                ,
        𝔈             (by positivity), 𝓜             (by positivity),
        𝓁            hx'.le, 𝓁            hu.le, inv_div]
    rw [smul_eq_mul, hf'abs, hfx1, hfx2, ellInt]
    have hsq2 : 𝒞         2 ^ 2 = 2 := 𝒽            (by norm_num)
    rw [hsq2, one_pow, 𝓜             (by positivity)]
    have hu_eq : x ^ 2 + 1 = u := by dsimp only [u]; ring
    rw [hu_eq]
    have hsu : 𝒞         u ≠ 0 := by positivity
    have hs2 : 𝒞         (x ^ 2 + 2) ≠ 0 := by positivity
    have hden1 : u ^ 3 * (x * 𝒞         (x ^ 2 + 2)) ≠ 0 := by positivity
    have hden2 : 𝒞         (x ^ 2 + 2) * 𝒞         u ≠ 0 := by positivity
    calc
      4 * x / u ^ 3 * (u * 𝒞         u * (u / (x * 𝒞         (x ^ 2 + 2))))
          = 4 * x * u ^ 2 * 𝒞         u / (u ^ 3 * (x * 𝒞         (x ^ 2 + 2))) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
      _ = 4 / (𝒞         (x ^ 2 + 2) * 𝒞         u) := by
            rw [div_eq_div_iff hden1 hden2]
            have hsq : 𝒞         u * 𝒞         u = u := 𝓠                  hu.le
            calc
              4 * x * u ^ 2 * 𝒞         u * (𝒞         (x ^ 2 + 2) * 𝒞         u)
                  = 4 * x * u ^ 2 * (𝒞         u * 𝒞         u) * 𝒞         (x ^ 2 + 2) := by ring
              _ = 4 * (u ^ 3 * (x * 𝒞         (x ^ 2 + 2))) := by rw [hsq]; ring
      _ = 4 * (1 / (𝒞         (x ^ 2 + 2) * 𝒞         u)) := by ring
  rw [hpt, 𝓇                               ]
  have hJ2 := J_eq_two_mul_Ioi (a := 𝒞         2) (b := 1) (by positivity) one_pos
  have hsc := J_scale (a := 1) (b := 1 / 𝒞         2) (c := 𝒞         2)
    one_pos (by positivity) (by positivity)
  have hmul : 𝒞         2 * (1 / 𝒞         2) = 1 :=
    mul_one_div_cancel (by positivity : 𝒞         2 ≠ 0)
  rw [mul_one, hmul] at hsc
  have hsq2 : 𝒞         2 * 𝒞         2 = 2 := 𝓠                  (by norm_num)
  calc
    4 * ∫ x in Set.Ioi (0 : ℝ), ellInt (𝒞         2) 1 x
        = 2 * J (𝒞         2) 1 := by linarith
    _ = 2 * ((𝒞         2)⁻¹ * J 1 (1 / 𝒞         2)) := by rw [hsc]
    _ = (2 * (𝒞         2)⁻¹) * J 1 (1 / 𝒞         2) := by ring
    _ = 𝒞         2 * J 1 (1 / 𝒞         2) := by
          congr 1
          calc
            2 * (𝒞         2)⁻¹ = (𝒞         2 * 𝒞         2) * (𝒞         2)⁻¹ := by rw [hsq2]
            _ = 𝒞         2 * (𝒞         2 * (𝒞         2)⁻¹) := by ring
            _ = 𝒞         2 := by
                  rw [mul_inv_cancel₀ (by positivity : 𝒞         2 ≠ 0), mul_one]

private lemma J_one_inv_sqrt_two :
    J 1 (1 / 𝒞         2) = Real.pi * 𝒞         Real.pi / 𝒦          (3 / 4) ^ 2 := by
  have h1 := beta_real_eq
  have h2 := beta_real_eq_J
  rw [h2] at h1
  have href := 𝕄                            (1 / 4 : ℝ)
  have hsub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hmul : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
  rw [hsub, hmul, 𝔾                   ] at href
  have hsq2 : 𝒞         2 ≠ 0 := by positivity
  have hg34 : 𝒦          (3 / 4) ≠ 0 := (𝓚                     (by norm_num)).ne'
  have hg14 : 𝒦          (1 / 4) = 𝒞         2 * Real.pi / 𝒦          (3 / 4) := by
    have hdiv : Real.pi / (𝒞         2 / 2) = 𝒞         2 * Real.pi := by
      rw [div_eq_iff (by positivity : 𝒞         2 / 2 ≠ 0)]
      have hs : 𝒞         2 * 𝒞         2 = 2 := 𝓠                  (by norm_num)
      calc
        Real.pi = Real.pi * (2 / 2) := by norm_num
        _ = 𝒞         2 * Real.pi * (𝒞         2 / 2) := by
              calc
                Real.pi * (2 / 2) = Real.pi * (𝒞         2 * 𝒞         2 / 2) := by rw [hs]
                _ = 𝒞         2 * Real.pi * (𝒞         2 / 2) := by ring
    rw [hdiv] at href
    rw [eq_div_iff hg34]
    exact href
  rw [hg14, 𝕃                     ] at h1
  have hrhs : 𝒞         2 * Real.pi / 𝒦          (3 / 4) * 𝒞         Real.pi / 𝒦          (3 / 4) =
      𝒞         2 * (Real.pi * 𝒞         Real.pi / 𝒦          (3 / 4) ^ 2) := by
    rw [mul_div_right_comm, div_div, ← sq]
    ring
  rw [hrhs] at h1
  exact mul_left_cancel₀ hsq2 h1

private lemma th3_pi_sq_eq_gamma :
    th3 Real.pi ^ 2 = 𝒞         Real.pi / 𝒦          (3 / 4) ^ 2 := by
  have h3p : 0 < th3 Real.pi ^ 2 := sq_pos_of_pos (th3_pos 𝒻          )
  have h4eq : th4 Real.pi ^ 2 = th3 Real.pi ^ 2 * (1 / 𝒞         2) := by
    have h := th3_pi_sq_eq_sqrt_two_mul_th4_pi_sq
    rw [mul_one_div, eq_div_iff (by positivity : 𝒞         2 ≠ 0)]
    linarith
  have hsc := J_scale (a := 1) (b := 1 / 𝒞         2) (c := th3 Real.pi ^ 2)
    one_pos (by positivity) h3p
  rw [mul_one, ← h4eq, J_theta_pi_eq_pi, J_one_inv_sqrt_two] at hsc
  have hmul := congrArg (fun t => th3 Real.pi ^ 2 * t) hsc
  rw [← mul_assoc, mul_inv_cancel₀ h3p.ne', one_mul] at hmul
  have hpi : Real.pi ≠ 0 := 𝒻.ne'          
  refine mul_left_cancel₀ hpi ?_
  calc
    Real.pi * th3 Real.pi ^ 2 = th3 Real.pi ^ 2 * Real.pi := by ring
    _ = Real.pi * 𝒞         Real.pi / 𝒦          (3 / 4) ^ 2 := hmul
    _ = Real.pi * (𝒞         Real.pi / 𝒦          (3 / 4) ^ 2) := by ring

/-!
Part 3: Elementary Direct-Induction Jacobi Triple Product
-/

private noncomputable def jtpProd (q z : ℝ) (N : ℕ) : ℝ :=
  (∏ j ∈ 𝒢            N, (1 - q ^ (2 * (j + 1)))) *
    (∏ k ∈ 𝒢            N, (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1)))

private def jtpA (q : ℝ) (N n : ℕ) : ℝ :=
  ∏ j ∈ 𝒢            (N - n), (1 - q ^ (2 * (N + n + 1 + j)))

private def jtpB (q : ℝ) (N n : ℕ) : ℝ :=
  ∏ j ∈ 𝒢            n, (1 - q ^ (2 * (N - j)))

private def jtpCoeff (q : ℝ) (N n : ℕ) : ℝ :=
  if n ≤ N then jtpA q N n * jtpB q N n else 0

private noncomputable def symTerm (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => z ^ (n + 1) + (z⁻¹) ^ (n + 1)

private lemma jtpA_step_lo (q : ℝ) (N n : ℕ) (hn : n < N) :
    jtpA q N n = (1 - q ^ (2 * (N + n + 1))) * jtpA q N (n + 1) := by
  dsimp only [jtpA]
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  rw [hsub, 𝓯                      ]
  simp only [Nat.add_zero]
  rw [mul_comm]
  congr 1
  refine 𝒲                 rfl fun j _ => ?_
  congr 2
  omega

private lemma jtpA_step_hi (q : ℝ) (N n : ℕ) (hn : n < N) :
    jtpA q (N + 1) n = jtpA q N (n + 1) * (1 - q ^ (4 * N + 2)) * (1 - q ^ (4 * N + 4)) := by
  dsimp only [jtpA]
  have hsub : N + 1 - n = (N - (n + 1)) + 2 := by omega
  rw [hsub, 𝒩                     , 𝒩                     ]
  congr 2
  · refine 𝒲                 rfl fun j _ => ?_
    congr 2
    omega
  · congr 2; omega
  · congr 2; omega

private lemma jtpB_step_lo (q : ℝ) (N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    jtpB q N n = jtpB q N (n - 1) * (1 - q ^ (2 * (N - n + 1))) := by
  dsimp only [jtpB]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub]
  rw [𝒩                     ]
  have hexp : 2 * (N - (n - 1)) = 2 * (N - n + 1) := by omega
  rw [hexp]

private lemma jtpB_step_succN (q : ℝ) (N n : ℕ) (hn : 1 ≤ n) :
    jtpB q (N + 1) n = (1 - q ^ (2 * N + 2)) * jtpB q N (n - 1) := by
  dsimp only [jtpB]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub]
  rw [𝓯                      ]
  simp only [𝔎           ]
  rw [mul_comm]
  have h1 : 2 * (N + 1) = 2 * N + 2 := by omega
  rw [h1]
  congr 1
  refine 𝒲                 rfl fun j _ => ?_
  have h2 : 2 * (N + 1 - (j + 1)) = 2 * (N - j) := by omega
  rw [h2]

private lemma jtpCoeff_step_zero (q : ℝ) (N : ℕ) :
    (1 - q ^ (2 * N + 2)) *
        ((1 + q ^ (4 * N + 2)) * (jtpCoeff q N 0 * q ^ (0 ^ 2)) +
          2 * q ^ (2 * N + 1) * (jtpCoeff q N 1 * q ^ (1 ^ 2))) =
      jtpCoeff q (N + 1) 0 * q ^ (0 ^ 2) := by
  cases N with
  | zero =>
    have hno : ¬ (1 ≤ 0) := by omega
    have h01 : 0 ≤ 1 := by omega
    simp only [jtpCoeff, 𝔘          , hno, h01, ↓reduceIte, jtpA, jtpB, 𝔎           ,
      𝔯                     ]
    rw [𝓗                    ]
    ring
  | succ M =>
    have h0 : 0 ≤ M + 1 := 𝔗           _
    have h1 : 1 ≤ M + 1 := by omega
    have h0' : 0 ≤ M + 2 := 𝔗           _
    simp only [jtpCoeff, h0, h1, h0', ↓reduceIte]
    have hA0 := jtpA_step_lo q (M + 1) 0 (by omega)
    have hA1 := jtpA_step_hi q (M + 1) 0 (by omega)
    have hB0 : jtpB q (M + 1) 0 = 1 := by simp [jtpB]
    have hB0' : jtpB q (M + 2) 0 = 1 := by simp [jtpB]
    have hB1 : jtpB q (M + 1) 1 = 1 - q ^ (2 * (M + 1)) := by
      simp [jtpB]
    rw [hA0, hA1, hB0, hB0', hB1]
    set X : ℝ := q ^ (2 * (M + 1))
    set Q : ℝ := q ^ 2
    have h1a : q ^ (2 * (M + 1 + 0 + 1)) = Q * X := by
      dsimp only [X, Q]; rw [← pow_add]; congr 1; omega
    have h1b : q ^ (2 * (M + 1) + 2) = Q * X := by
      dsimp only [X, Q]; rw [← pow_add]; congr 1; omega
    have h1c : q ^ (4 * (M + 1) + 2) = Q * X ^ 2 := by
      dsimp only [X, Q]; rw [← pow_mul, ← pow_add]; congr 1; omega
    have h1d : q ^ (4 * (M + 1) + 4) = Q ^ 2 * X ^ 2 := by
      dsimp only [X, Q]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have h1e : q ^ (2 * (M + 1) + 1) * q ^ (1 ^ 2) = Q * X := by
      dsimp only [X, Q]; rw [← pow_add, ← pow_add]; congr 1; omega
    have h0sq : q ^ (0 ^ 2) = 1 := by norm_num
    rw [h0sq, h1a, h1b, h1c, h1d]
    calc
      (1 - Q * X) * ((1 + Q * X ^ 2) * ((1 - Q * X) * jtpA q (M + 1) 1 * 1 * 1) +
          2 * q ^ (2 * (M + 1) + 1) * (jtpA q (M + 1) 1 * (1 - X) * q ^ (1 ^ 2)))
          = (1 - Q * X) * ((1 + Q * X ^ 2) * (1 - Q * X) +
              2 * (q ^ (2 * (M + 1) + 1) * q ^ (1 ^ 2)) * (1 - X)) * jtpA q (M + 1) 1 := by ring
      _ = (1 - Q * X) * ((1 + Q * X ^ 2) * (1 - Q * X) + 2 * (Q * X) * (1 - X)) *
            jtpA q (M + 1) 1 := by rw [h1e]
      _ = jtpA q (M + 1) 1 * (1 - Q * X ^ 2) * (1 - Q ^ 2 * X ^ 2) * 1 * 1 := by ring

private lemma jtpCoeff_step_pos (q : ℝ) (N m : ℕ) (hm : m ≤ N) :
    (1 - q ^ (2 * N + 2)) *
        ((1 + q ^ (4 * N + 2)) * (jtpCoeff q N (m + 1) * q ^ ((m + 1) ^ 2)) +
          q ^ (2 * N + 1) * (jtpCoeff q N m * q ^ (m ^ 2)) +
          q ^ (2 * N + 1) * (jtpCoeff q N (m + 2) * q ^ ((m + 2) ^ 2))) =
      jtpCoeff q (N + 1) (m + 1) * q ^ ((m + 1) ^ 2) := by
  have hleN1 : m + 1 ≤ N + 1 := by omega
  rcases eq_or_lt_of_le hm with rfl | hlt
  · have hno1 : ¬ (m + 1 ≤ m) := by omega
    have hno2 : ¬ (m + 2 ≤ m) := by omega
    simp only [jtpCoeff, 𝔘          , hno1, hno2, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    have hA1 : jtpA q m m = 1 := by simp [jtpA]
    have hA2 : jtpA q (m + 1) (m + 1) = 1 := by simp [jtpA]
    have hB := jtpB_step_succN q m (m + 1) (by omega)
    rw [hA1, hA2, hB, 𝓉                 ]
    have hexp : q ^ (2 * m + 1) * q ^ (m ^ 2) = q ^ ((m + 1) ^ 2) := by
      rw [← pow_add]; congr 1; ring
    calc
      (1 - q ^ (2 * m + 2)) * (q ^ (2 * m + 1) * (1 * jtpB q m m * q ^ (m ^ 2)))
          = (1 - q ^ (2 * m + 2)) * jtpB q m m * (q ^ (2 * m + 1) * q ^ (m ^ 2)) := by ring
      _ = 1 * ((1 - q ^ (2 * m + 2)) * jtpB q m m) * q ^ ((m + 1) ^ 2) := by rw [hexp]; ring
  · rcases eq_or_lt_of_le (𝔄                 hlt) with heq | hlt2
    · have hmN : m + 1 = N := heq
      have hno2 : ¬ (m + 2 ≤ N) := by omega
      simp only [jtpCoeff, hm, 𝔄                 hlt, hno2, hleN1, ↓reduceIte,
        zero_mul, mul_zero, add_zero]
      have hAn : jtpA q N (m + 1) = 1 := by rw [hmN]; simp [jtpA]
      have hAm : jtpA q N m = 1 - q ^ (4 * N) := by
        dsimp only [jtpA]
        have hs : N - m = 1 := by omega
        rw [hs, 𝓗                    ]
        congr 2; omega
      have hAn1 : jtpA q (N + 1) (m + 1) = 1 - q ^ (4 * N + 4) := by
        dsimp only [jtpA]
        have hs : N + 1 - (m + 1) = 1 := by omega
        rw [hs, 𝓗                    ]
        congr 2; omega
      have hBn : jtpB q N (m + 1) = jtpB q N m * (1 - q ^ 2) := by
        have h := jtpB_step_lo q N (m + 1) (by omega) (by omega)
        rw [𝓉                 ] at h
        rw [h]
        congr 3; omega
      have hBn1 : jtpB q (N + 1) (m + 1) = (1 - q ^ (2 * N + 2)) * jtpB q N m := by
        have h := jtpB_step_succN q N (m + 1) (by omega)
        rw [𝓉                 ] at h
        exact h
      rw [hAn, hAm, hAn1, hBn, hBn1]
      have hexp : q ^ (2 * N + 1) * q ^ (m ^ 2) = q ^ 2 * q ^ ((m + 1) ^ 2) := by
        rw [← pow_add, ← pow_add]; congr 1
        have hN : N = m + 1 := hmN.symm
        rw [hN]; ring
      have h42 : q ^ (4 * N + 2) = q ^ 2 * q ^ (4 * N) := by
        rw [← pow_add]; congr 1; omega
      have h44 : q ^ (4 * N + 4) = q ^ 2 * (q ^ 2 * q ^ (4 * N)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h42, h44]
      calc
        (1 - q ^ (2 * N + 2)) *
            ((1 + q ^ 2 * q ^ (4 * N)) * (1 * (jtpB q N m * (1 - q ^ 2)) * q ^ ((m + 1) ^ 2)) +
              q ^ (2 * N + 1) * ((1 - q ^ (4 * N)) * jtpB q N m * q ^ (m ^ 2)))
            = (1 - q ^ (2 * N + 2)) * jtpB q N m *
                ((1 + q ^ 2 * q ^ (4 * N)) * (1 - q ^ 2) * q ^ ((m + 1) ^ 2) +
                  (1 - q ^ (4 * N)) * (q ^ (2 * N + 1) * q ^ (m ^ 2))) := by ring
        _ = (1 - q ^ (2 * N + 2)) * jtpB q N m *
              ((1 + q ^ 2 * q ^ (4 * N)) * (1 - q ^ 2) * q ^ ((m + 1) ^ 2) +
                (1 - q ^ (4 * N)) * (q ^ 2 * q ^ ((m + 1) ^ 2))) := by rw [hexp]
        _ = (1 - q ^ 2 * (q ^ 2 * q ^ (4 * N))) * ((1 - q ^ (2 * N + 2)) * jtpB q N m) *
              q ^ ((m + 1) ^ 2) := by ring
    · have hle1 : m + 1 ≤ N := by omega
      have hle2 : m + 2 ≤ N := by omega
      simp only [jtpCoeff, hm, hle1, hle2, hleN1, ↓reduceIte]
      have hAn := jtpA_step_lo q N (m + 1) hlt2
      have hAm := jtpA_step_lo q N m hlt
      rw [hAn] at hAm
      have hAn1 := jtpA_step_hi q N (m + 1) hlt2
      have hBn := jtpB_step_lo q N (m + 1) (by omega) hle1
      rw [𝓉                 ] at hBn
      have hBn2 := jtpB_step_lo q N (m + 2) (by omega) hle2
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub2, hBn] at hBn2
      have hBn1 := jtpB_step_succN q N (m + 1) (by omega)
      rw [𝓉                 ] at hBn1
      rw [hAm, hAn, hAn1, hBn2, hBn, hBn1]
      set X : ℝ := q ^ (2 * (N - (m + 1)))
      set Y : ℝ := q ^ (2 * (m + 1))
      set Q : ℝ := q ^ 2
      have he1 : q ^ (2 * (N - (m + 2) + 1)) = X := by
        dsimp only [X]; congr 1; omega
      have he2 : q ^ (2 * (N - (m + 1) + 1)) = Q * X := by
        dsimp only [X, Q]; rw [← pow_add]; congr 1; omega
      have he3 : q ^ (2 * (N + m + 1)) = X * Y ^ 2 := by
        dsimp only [X, Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
      have he4 : q ^ (2 * (N + (m + 1) + 1)) = Q * X * Y ^ 2 := by
        dsimp only [X, Y, Q]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have he5 : q ^ (4 * N + 2) = Q * X ^ 2 * Y ^ 2 := by
        dsimp only [X, Y, Q]; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have he6 : q ^ (4 * N + 4) = Q ^ 2 * X ^ 2 * Y ^ 2 := by
        dsimp only [X, Y, Q]; rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; omega
      have hm_exp : q ^ (2 * N + 1) * q ^ (m ^ 2) = Q * X * q ^ ((m + 1) ^ 2) := by
        dsimp only [X, Q]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1
        have h1 : N = (N - (m + 1)) + (m + 1) := by omega
        calc
          2 * N + 1 + m ^ 2 = 2 * ((N - (m + 1)) + (m + 1)) + 1 + m ^ 2 := by rw [← h1]
          _ = 2 + 2 * (N - (m + 1)) + (m + 1) ^ 2 := by ring
      have hp_exp : q ^ (2 * N + 1) * q ^ ((m + 2) ^ 2) = Q * X * Y ^ 2 * q ^ ((m + 1) ^ 2) := by
        dsimp only [X, Y, Q]; rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        have h1 : N = (N - (m + 1)) + (m + 1) := by omega
        calc
          2 * N + 1 + (m + 2) ^ 2 = 2 * ((N - (m + 1)) + (m + 1)) + 1 + (m + 2) ^ 2 := by rw [← h1]
          _ = 2 + 2 * (N - (m + 1)) + 2 * (m + 1) * 2 + (m + 1) ^ 2 := by ring
      rw [he1, he2, he3, he4, he5, he6]
      set P : ℝ := (1 - q ^ (2 * N + 2)) * jtpA q N (m + 2) * jtpB q N m
      calc
        (1 - q ^ (2 * N + 2)) *
            ((1 + Q * X ^ 2 * Y ^ 2) *
                ((1 - Q * X * Y ^ 2) * jtpA q N (m + 2) * (jtpB q N m * (1 - Q * X)) *
                  q ^ ((m + 1) ^ 2)) +
              q ^ (2 * N + 1) *
                ((1 - X * Y ^ 2) * ((1 - Q * X * Y ^ 2) * jtpA q N (m + 2)) * jtpB q N m *
                  q ^ (m ^ 2)) +
              q ^ (2 * N + 1) *
                (jtpA q N (m + 2) * (jtpB q N m * (1 - Q * X) * (1 - X)) * q ^ ((m + 2) ^ 2)))
            = P * ((1 + Q * X ^ 2 * Y ^ 2) * (1 - Q * X * Y ^ 2) * (1 - Q * X) * q ^ ((m + 1) ^ 2) +
                (1 - X * Y ^ 2) * (1 - Q * X * Y ^ 2) * (q ^ (2 * N + 1) * q ^ (m ^ 2)) +
                (1 - Q * X) * (1 - X) * (q ^ (2 * N + 1) * q ^ ((m + 2) ^ 2))) := by
              dsimp only [P]; ring
        _ = P * ((1 + Q * X ^ 2 * Y ^ 2) * (1 - Q * X * Y ^ 2) * (1 - Q * X) * q ^ ((m + 1) ^ 2) +
              (1 - X * Y ^ 2) * (1 - Q * X * Y ^ 2) * (Q * X * q ^ ((m + 1) ^ 2)) +
              (1 - Q * X) * (1 - X) * (Q * X * Y ^ 2 * q ^ ((m + 1) ^ 2))) := by
              rw [hm_exp, hp_exp]
        _ = jtpA q N (m + 2) * (1 - Q * X ^ 2 * Y ^ 2) * (1 - Q ^ 2 * X ^ 2 * Y ^ 2) *
              ((1 - q ^ (2 * N + 2)) * jtpB q N m) * q ^ ((m + 1) ^ 2) := by
              dsimp only [P]; ring

private lemma symTerm_mul_add_inv {z : ℝ} (hz : z ≠ 0) (k : ℕ) :
    (z + z⁻¹) * symTerm z (k + 1) =
      symTerm z (k + 2) + (if k = 0 then 2 else 1) * symTerm z k := by
  cases k with
  | zero =>
    simp only [symTerm, Nat.zero_add, pow_one, ↓reduceIte, mul_one]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    calc
      (z + z⁻¹) * (z + z⁻¹) = z ^ 2 + (z⁻¹) ^ 2 + 2 * (z * z⁻¹) := by ring
      _ = z ^ 2 + (z⁻¹) ^ 2 + 2 := by rw [hzz]; ring
  | succ j =>
    simp only [symTerm, 𝔇               , ↓reduceIte, one_mul]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    calc
      (z + z⁻¹) * (z ^ (j + 2) + (z⁻¹) ^ (j + 2))
          = (z ^ (j + 3) + (z⁻¹) ^ (j + 3)) +
              (z * z⁻¹) * (z ^ (j + 1) + (z⁻¹) ^ (j + 1)) := by
            rw [pow_succ, pow_succ, pow_succ, pow_succ]
            ring
      _ = (z ^ (j + 3) + (z⁻¹) ^ (j + 3)) + (z ^ (j + 1) + (z⁻¹) ^ (j + 1)) := by
            rw [hzz, one_mul]

private lemma sum_mul_add_inv {z : ℝ} (hz : z ≠ 0) (f : ℕ → ℝ) (N : ℕ)
    (hf1 : f (N + 1) = 0) (hf2 : f (N + 2) = 0) :
    (z + z⁻¹) * ∑ n ∈ 𝒢            (N + 1), f n * symTerm z n =
      2 * f 1 * symTerm z 0 +
        ∑ m ∈ 𝒢            (N + 1), (f m + f (m + 2)) * symTerm z (m + 1) := by
  rw [𝓀                     , mul_add, 𝓊             ]
  have h0 : (z + z⁻¹) * (f 0 * symTerm z 0) = f 0 * symTerm z 1 := by
    simp only [symTerm, mul_one]
    ring
  rw [h0]
  have hsplit : ∑ k ∈ 𝒢            N, (z + z⁻¹) * (f (k + 1) * symTerm z (k + 1)) =
      (∑ k ∈ 𝒢            N, f (k + 1) * symTerm z (k + 2)) +
      (∑ k ∈ 𝒢            N, f (k + 1) * ((if k = 0 then 2 else 1) * symTerm z k)) := by
    rw [← 𝓓                     ]
    refine 𝒷                rfl fun k _ => ?_
    calc
      (z + z⁻¹) * (f (k + 1) * symTerm z (k + 1))
          = f (k + 1) * ((z + z⁻¹) * symTerm z (k + 1)) := by ring
      _ = f (k + 1) * (symTerm z (k + 2) + (if k = 0 then 2 else 1) * symTerm z k) := by
            rw [symTerm_mul_add_inv hz k]
      _ = f (k + 1) * symTerm z (k + 2) +
            f (k + 1) * ((if k = 0 then 2 else 1) * symTerm z k) := by ring
  rw [hsplit]
  have hup : (∑ k ∈ 𝒢            N, f (k + 1) * symTerm z (k + 2)) + f 0 * symTerm z 1 =
      ∑ m ∈ 𝒢            (N + 1), f m * symTerm z (m + 1) := by
    rw [𝓀                     ]
  have hdn : ∑ k ∈ 𝒢            N, f (k + 1) * ((if k = 0 then 2 else 1) * symTerm z k) =
      2 * f 1 * symTerm z 0 + ∑ m ∈ 𝒢            (N + 1), f (m + 2) * symTerm z (m + 1) := by
    cases N with
    | zero =>
      rw [𝓳                    , 𝓍                    , 𝓳                    , zero_add]
      have hf1' : f 1 = 0 := hf1
      have hf2' : f 2 = 0 := hf2
      rw [hf1', hf2']
      ring
    | succ M =>
      rw [𝓀                     ]
      simp only [↓reduceIte, 𝔇               , one_mul]
      rw [add_comm]
      congr 1
      · ring
      · rw [𝓍                    , 𝓍                    , hf1, hf2, zero_mul, zero_mul,
          add_zero, add_zero]
  have hcomb : ∑ m ∈ 𝒢            (N + 1), (f m + f (m + 2)) * symTerm z (m + 1) =
      (∑ m ∈ 𝒢            (N + 1), f m * symTerm z (m + 1)) +
      (∑ m ∈ 𝒢            (N + 1), f (m + 2) * symTerm z (m + 1)) := by
    rw [← 𝓓                     ]
    refine 𝒷                rfl fun m _ => by ring
  linarith

private lemma jtpProd_eq_sum {q z : ℝ} (hz : z ≠ 0) (N : ℕ) :
    jtpProd q z N = ∑ n ∈ 𝒢            (N + 1), jtpCoeff q N n * symTerm z n * q ^ (n ^ 2) := by
  induction N with
  | zero =>
    simp [jtpProd, jtpCoeff, jtpA, jtpB, symTerm]
  | succ N ih =>
    have hstep : jtpProd q z (N + 1) =
        (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹)) *
          jtpProd q z N := by
      dsimp only [jtpProd]
      rw [𝒩                     , 𝒩                     ]
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      have hfac : (1 + z * q ^ (2 * N + 1)) * (1 + z⁻¹ * q ^ (2 * N + 1)) =
          (1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹) := by
        have hq : q ^ (2 * N + 1) * q ^ (2 * N + 1) = q ^ (4 * N + 2) := by
          rw [← pow_add]; congr 1; omega
        calc
          (1 + z * q ^ (2 * N + 1)) * (1 + z⁻¹ * q ^ (2 * N + 1))
              = 1 + (z * z⁻¹) * (q ^ (2 * N + 1) * q ^ (2 * N + 1)) +
                  q ^ (2 * N + 1) * (z + z⁻¹) := by ring
          _ = (1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹) := by rw [hzz, hq]; ring
      have h2n : 2 * (N + 1) = 2 * N + 2 := by omega
      rw [hfac, h2n]
      ring
    set f : ℕ → ℝ := fun n => jtpCoeff q N n * q ^ (n ^ 2)
    have hf1 : f (N + 1) = 0 := by simp [f, jtpCoeff]
    have hf2 : f (N + 2) = 0 := by simp [f, jtpCoeff]
    have hih : jtpProd q z N = ∑ n ∈ 𝒢            (N + 1), f n * symTerm z n := by
      rw [ih]
      refine 𝒷                rfl fun n _ => by dsimp only [f]; ring
    have hS1 : (1 + q ^ (4 * N + 2)) * ∑ n ∈ 𝒢            (N + 1), f n * symTerm z n =
        (1 + q ^ (4 * N + 2)) * f 0 * symTerm z 0 +
          ∑ m ∈ 𝒢            (N + 1), (1 + q ^ (4 * N + 2)) * f (m + 1) * symTerm z (m + 1) := by
      have hext : ∑ n ∈ 𝒢            (N + 1), f n * symTerm z n =
          ∑ n ∈ 𝒢            (N + 2), f n * symTerm z n := by
        symm
        rw [𝓍                    , hf1, zero_mul, add_zero]
      rw [hext, 𝓀                     , mul_add, 𝓊             , add_comm]
      congr 1
      · ring
      · refine 𝒷                rfl fun m _ => by ring
    have hS2 := sum_mul_add_inv hz f N hf1 hf2
    rw [hstep, hih]
    have hexpand :
        (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹)) *
            ∑ n ∈ 𝒢            (N + 1), f n * symTerm z n =
          (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) * f 0 + 2 * q ^ (2 * N + 1) * f 1) *
              symTerm z 0 +
            ∑ m ∈ 𝒢            (N + 1),
              (1 - q ^ (2 * N + 2)) *
                ((1 + q ^ (4 * N + 2)) * f (m + 1) + q ^ (2 * N + 1) * f m +
                  q ^ (2 * N + 1) * f (m + 2)) * symTerm z (m + 1) := by
      calc
        (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) + q ^ (2 * N + 1) * (z + z⁻¹)) *
              ∑ n ∈ 𝒢            (N + 1), f n * symTerm z n
            = (1 - q ^ (2 * N + 2)) *
                ((1 + q ^ (4 * N + 2)) * ∑ n ∈ 𝒢            (N + 1), f n * symTerm z n +
                  q ^ (2 * N + 1) *
                    ((z + z⁻¹) * ∑ n ∈ 𝒢            (N + 1), f n * symTerm z n)) := by ring
        _ = (1 - q ^ (2 * N + 2)) *
              ((1 + q ^ (4 * N + 2)) * f 0 * symTerm z 0 +
                  ∑ m ∈ 𝒢            (N + 1),
                    (1 + q ^ (4 * N + 2)) * f (m + 1) * symTerm z (m + 1) +
                q ^ (2 * N + 1) *
                  (2 * f 1 * symTerm z 0 +
                    ∑ m ∈ 𝒢            (N + 1), (f m + f (m + 2)) * symTerm z (m + 1))) := by
              rw [hS1, hS2]
        _ = (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) * f 0 + 2 * q ^ (2 * N + 1) * f 1) *
                symTerm z 0 +
              ((1 - q ^ (2 * N + 2)) *
                ∑ m ∈ 𝒢            (N + 1), (1 + q ^ (4 * N + 2)) * f (m + 1) * symTerm z (m + 1) +
               (1 - q ^ (2 * N + 2)) * q ^ (2 * N + 1) *
                ∑ m ∈ 𝒢            (N + 1), (f m + f (m + 2)) * symTerm z (m + 1)) := by ring
        _ = (1 - q ^ (2 * N + 2)) * ((1 + q ^ (4 * N + 2)) * f 0 + 2 * q ^ (2 * N + 1) * f 1) *
                symTerm z 0 +
              ∑ m ∈ 𝒢            (N + 1),
                (1 - q ^ (2 * N + 2)) *
                  ((1 + q ^ (4 * N + 2)) * f (m + 1) + q ^ (2 * N + 1) * f m +
                    q ^ (2 * N + 1) * f (m + 2)) * symTerm z (m + 1) := by
              congr 1
              rw [𝓊             , 𝓊             , ← 𝓓                     ]
              refine 𝒷                rfl fun m _ => by ring
    rw [hexpand]
    conv_rhs => rw [𝓀                     , add_comm]
    congr 1
    · have h0 := jtpCoeff_step_zero q N
      dsimp only [f]
      rw [h0]
      ring
    · refine 𝒷                rfl fun m hm => ?_
      have hmle : m ≤ N := Nat.lt_succ_iff.mp (𝓧.mp                hm)
      have hp := jtpCoeff_step_pos q N m hmle
      dsimp only [f]
      rw [hp]
      ring

private lemma one_sub_sum_le_prod (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using 𝓆                   with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (𝓔                      a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (𝓐                        hi)
    have hih := ih hfs
    rw [𝓃                 ha, 𝓹                  ha]
    have h1a : 0 ≤ 1 - f a := by linarith
    have hs0 : 0 ≤ ∑ i ∈ s, f i := 𝔭                 fun i hi => (hfs i hi).1
    nlinarith

private lemma prod_one_sub_le_one (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ 1 := by
  classical
  induction s using 𝓆                   with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (𝓔                      a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (𝓐                        hi)
    have hih := ih hfs
    have hnn : 0 ≤ ∏ i ∈ s, (1 - f i) := 𝓎                  fun i hi => by linarith [(hfs i hi).2]
    rw [𝓹                  ha]
    nlinarith

private lemma jtpCoeff_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N n : ℕ) :
    0 ≤ jtpCoeff q N n ∧ jtpCoeff q N n ≤ 1 := by
  dsimp only [jtpCoeff]
  split_ifs with h
  · have hA0 : 0 ≤ jtpA q N n := 𝓎                  fun j _ => by
      have hle : q ^ (2 * (N + n + 1 + j)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      linarith
    have hA1 : jtpA q N n ≤ 1 := prod_one_sub_le_one _ _ fun j _ =>
      ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩
    have hB0 : 0 ≤ jtpB q N n := 𝓎                  fun j _ => by
      have hle : q ^ (2 * (N - j)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      linarith
    have hB1 : jtpB q N n ≤ 1 := prod_one_sub_le_one _ _ fun j _ =>
      ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩
    exact ⟨mul_nonneg hA0 hB0, by nlinarith⟩
  · exact ⟨le_rfl, by norm_num⟩

private lemma tendsto_jtpCoeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Filter.Tendsto (fun N : ℕ => jtpCoeff q N n) 𝒥            (nhds 1) := by
  have hq2_0 : 0 ≤ q ^ 2 := by positivity
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  have hA : Filter.Tendsto (fun N : ℕ => jtpA q N n) 𝒥            (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - (q ^ 2) ^ N / (1 - q ^ 2))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa only [zero_div, sub_zero] using
        tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hq2_0 hq2_1).div_const (1 - q ^ 2))
    · refine 𝒬                           fun N => ?_
      have hbern := one_sub_sum_le_prod (𝒢            (N - n))
        (fun j => q ^ (2 * (N + n + 1 + j)))
        (fun j _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩)
      have hsum : ∑ j ∈ 𝒢            (N - n), q ^ (2 * (N + n + 1 + j)) ≤
          (q ^ 2) ^ N / (1 - q ^ 2) := by
        calc
          ∑ j ∈ 𝒢            (N - n), q ^ (2 * (N + n + 1 + j))
              ≤ ∑ j ∈ 𝒢            (N - n), (q ^ 2) ^ N * (q ^ 2) ^ j := by
                refine 𝓽                 fun j _ => ?_
                rw [← pow_add, ← pow_mul]
                exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
          _ = (q ^ 2) ^ N * ∑ j ∈ 𝒢            (N - n), (q ^ 2) ^ j := by
                rw [← 𝓊             ]
          _ ≤ (q ^ 2) ^ N * (∑' j : ℕ, (q ^ 2) ^ j) := by
                exact mul_le_mul_of_nonneg_left
                  ((summable_geometric_of_lt_one hq2_0 hq2_1).sum_le_tsum _
                    (fun _ _ => by positivity)) (by positivity)
          _ = (q ^ 2) ^ N / (1 - q ^ 2) := by
                rw [tsum_geometric_of_lt_one hq2_0 hq2_1, div_eq_mul_inv]
      dsimp only [jtpA]
      linarith
    · refine 𝒬                           fun N => ?_
      exact prod_one_sub_le_one _ _ fun j _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩
  have hB : Filter.Tendsto (fun N : ℕ => jtpB q N n) 𝒥            (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - (n : ℝ) * (q ^ 2) ^ (N - n))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have hshift : Filter.Tendsto (fun N : ℕ => (q ^ 2) ^ (N - n)) 𝒥            (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq2_0 hq2_1).comp
          (𝔴                            n)
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (hshift.const_mul (n : ℝ))
    · refine 𝓰.mpr                       ⟨n, fun N hN => ?_⟩
      have hbern := one_sub_sum_le_prod (𝒢            n)
        (fun j => q ^ (2 * (N - j)))
        (fun j _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩)
      have hsum : ∑ j ∈ 𝒢            n, q ^ (2 * (N - j)) ≤ (n : ℝ) * (q ^ 2) ^ (N - n) := by
        calc
          ∑ j ∈ 𝒢            n, q ^ (2 * (N - j))
              ≤ ∑ _j ∈ 𝒢            n, (q ^ 2) ^ (N - n) := by
                refine 𝓽                 fun j hj => ?_
                have hjn : j < n := 𝓧.mp                hj
                rw [← pow_mul]
                exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
          _ = (n : ℝ) * (q ^ 2) ^ (N - n) := by
                rw [𝓿               , 𝔳                , nsmul_eq_mul]
      dsimp only [jtpB]
      linarith
    · refine 𝒬                           fun N => ?_
      exact prod_one_sub_le_one _ _ fun j _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩
  have hmul : Filter.Tendsto (fun N : ℕ => jtpA q N n * jtpB q N n) 𝒥            (nhds 1) := by
    simpa only [mul_one] using hA.mul hB
  refine hmul.congr' (𝓰.mpr                       ⟨n, fun N hN => ?_⟩)
  simp only [jtpCoeff, hN, ↓reduceIte]

private lemma summable_symTerm_mul_pow_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    Summable fun n : ℕ => |symTerm z n| * q ^ (n ^ 2) := by
  let M : ℝ := max |z| |z⁻¹| + 1
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    linarith [le_max_left |z| |z⁻¹|, abs_nonneg z]
  have hM0 : 0 < M := by linarith
  have hbound : ∀ n : ℕ, |symTerm z n| ≤ 2 * M ^ n := by
    intro n
    cases n with
    | zero => simp [symTerm]
    | succ k =>
      dsimp only [symTerm]
      have h1 : |z| ≤ M := by dsimp only [M]; linarith [le_max_left |z| |z⁻¹|]
      have h2 : |z⁻¹| ≤ M := by dsimp only [M]; linarith [le_max_right |z| |z⁻¹|]
      calc
        |z ^ (k + 1) + (z⁻¹) ^ (k + 1)| ≤ |z ^ (k + 1)| + |(z⁻¹) ^ (k + 1)| := abs_add_le _ _
        _ = |z| ^ (k + 1) + |z⁻¹| ^ (k + 1) := by rw [abs_pow, abs_pow]
        _ ≤ M ^ (k + 1) + M ^ (k + 1) := by
              exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 _)
                (pow_le_pow_left₀ (abs_nonneg _) h2 _)
        _ = 2 * M ^ (k + 1) := by ring
  have ht : Filter.Tendsto (fun n : ℕ => M * q ^ n) 𝒥            (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul M
  rw [Metric.tendsto_atTop] at ht
  rcases ht (1 / 2) (by norm_num) with ⟨N0, hN0⟩
  rw [← summable_nat_add_iff N0]
  have hgeom : Summable fun k : ℕ => 2 * (1 / 2 : ℝ) ^ (k + N0) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective N0)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hk := hN0 (k + N0) (Nat.le_add_left N0 k)
  rw [𝓖           , sub_zero, abs_of_pos (by positivity)] at hk
  calc
    |symTerm z (k + N0)| * q ^ ((k + N0) ^ 2)
        ≤ 2 * M ^ (k + N0) * q ^ ((k + N0) ^ 2) :=
          mul_le_mul_of_nonneg_right (hbound (k + N0)) (by positivity)
    _ = 2 * (M * q ^ (k + N0)) ^ (k + N0) := by
          rw [mul_pow, ← pow_mul, sq]
          ring
    _ ≤ 2 * (1 / 2 : ℝ) ^ (k + N0) := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hk.le _) (by norm_num)

private lemma jtp_tendsto {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : z ≠ 0) :
    Filter.Tendsto (jtpProd q z) 𝒥           
      (nhds (∑' n : ℕ, symTerm z n * q ^ (n ^ 2))) := by
  have heq : jtpProd q z = fun N : ℕ => ∑' n : ℕ, jtpCoeff q N n * symTerm z n * q ^ (n ^ 2) := by
    ext N
    rw [jtpProd_eq_sum hz N]
    refine (tsum_eq_sum (s := 𝒢            (N + 1)) fun n hn => ?_).symm
    have hgt : ¬ (n ≤ N) := by
      simp only [𝓧               , not_lt] at hn
      omega
    simp only [jtpCoeff, hgt, ↓reduceIte, zero_mul]
  rw [heq]
  refine tendsto_tsum_of_dominated_convergence (summable_symTerm_mul_pow_sq hq0 hq1 z)
    (fun n => ?_) (𝒬                           fun N n => ?_)
  · simpa only [one_mul] using
      ((tendsto_jtpCoeff hq0 hq1 n).mul_const (symTerm z n)).mul_const (q ^ (n ^ 2))
  · have hb := jtpCoeff_bounds hq0 hq1 N n
    rw [𝒴               , abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_pos (pow_pos hq0 _)]
    have hnn : 0 ≤ |symTerm z n| * q ^ (n ^ 2) := by positivity
    calc
      jtpCoeff q N n * |symTerm z n| * q ^ (n ^ 2)
          = jtpCoeff q N n * (|symTerm z n| * q ^ (n ^ 2)) := by ring
      _ ≤ 1 * (|symTerm z n| * q ^ (n ^ 2)) := mul_le_mul_of_nonneg_right hb.2 hnn
      _ = |symTerm z n| * q ^ (n ^ 2) := one_mul _

/-!
Part 4: Euler Pentagonal Formula, Product Identities, and Final Evaluation
-/

private def phiProd (q : ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ 𝒢            N, (1 - q ^ (k + 1))

private noncomputable def phiLim (q : ℝ) : ℝ :=
  ⨅ N : ℕ, phiProd q N

private lemma phiProd_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    0 ≤ phiProd q N := by
  refine 𝓎                  fun k _ => ?_
  linarith [pow_le_one₀ hq0 hq1 (n := k + 1)]

private lemma phiProd_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Antitone (phiProd q) := by
  refine antitone_nat_of_succ_le fun N => ?_
  dsimp only [phiProd]
  rw [𝒩                     ]
  have h0 : 0 ≤ phiProd q N := phiProd_nonneg hq0 hq1 N
  have h1 : 1 - q ^ (N + 1) ≤ 1 := by linarith [pow_nonneg hq0 (N + 1)]
  dsimp only [phiProd] at h0
  nlinarith

private lemma tendsto_phiProd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Filter.Tendsto (phiProd q) 𝒥            (nhds (phiLim q)) :=
  tendsto_atTop_ciInf (phiProd_antitone hq0 hq1) ⟨0, by rintro _ ⟨N, rfl⟩; exact phiProd_nonneg hq0 hq1 N⟩

private lemma phiLim_pos {q : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2) :
    0 < phiLim q := by
  have hq1 : q < 1 := by linarith
  have hlow : ∀ N : ℕ, 1 - q / (1 - q) ≤ phiProd q N := by
    intro N
    have hbern := one_sub_sum_le_prod (𝒢            N) (fun k => q ^ (k + 1))
      (fun k _ => ⟨by positivity, pow_le_one₀ hq0.le hq1.le⟩)
    have hsum : ∑ k ∈ 𝒢            N, q ^ (k + 1) ≤ q / (1 - q) := by
      calc
        ∑ k ∈ 𝒢            N, q ^ (k + 1)
            = q * ∑ k ∈ 𝒢            N, q ^ k := by
              rw [𝓊             ]
              refine 𝒷                rfl fun k _ => by rw [pow_succ']
        _ ≤ q * ∑' k : ℕ, q ^ k :=
              mul_le_mul_of_nonneg_left
                ((summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ (fun _ _ => by positivity))
                hq0.le
        _ = q / (1 - q) := by
              rw [tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
    dsimp only [phiProd]
    linarith
  have hle : 1 - q / (1 - q) ≤ phiLim q :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_phiProd hq0.le hq1.le)
      (𝒬                           hlow)
  have hpos : 0 < 1 - q / (1 - q) := by
    have hdiv : q / (1 - q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  linarith

private lemma phiProd_two_mul (q : ℝ) (N : ℕ) :
    phiProd q (2 * N) = (∏ k ∈ 𝒢            N, (1 - q ^ (2 * k + 1))) * phiProd (q ^ 2) N := by
  induction N with
  | zero => simp [phiProd]
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 2 := by omega
    dsimp only [phiProd] at ih ⊢
    rw [h2, 𝒩                     , 𝒩                     , ih,
      𝒩                     , 𝒩                     ]
    have hp : (q ^ 2) ^ (N + 1) = q ^ (2 * N + 2) := by
      have he : 2 * (N + 1) = 2 * N + 2 := by omega
      rw [← pow_mul, he]
    rw [hp]
    ring

private lemma symTerm_tsum_one {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, symTerm 1 n * (𝒜        (-c)) ^ (n ^ 2)) = th3 c := by
  have hq0 : 0 < 𝒜        (-c) := 𝒪            _
  have hq1 : 𝒜        (-c) < 1 := 𝒱.mpr                   (by linarith)
  have hs : Summable fun n : ℕ => symTerm 1 n * (𝒜        (-c)) ^ (n ^ 2) := by
    refine ((summable_symTerm_mul_pow_sq hq0 hq1 1).congr fun n => ?_).of_norm
    rw [𝒴               , abs_mul, abs_of_pos (pow_pos hq0 _)]
  rw [hs.tsum_eq_zero_add, th3_split_zero hc, ← tsum_mul_left]
  have h0 : symTerm 1 0 * (𝒜        (-c)) ^ (0 ^ 2) = 1 := by simp [symTerm]
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [symTerm, one_pow, inv_one, ← 𝒵               ]
  have hexp : (((n + 1) ^ 2 : ℕ) : ℝ) * (-c) = -c * ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [hexp]
  ring

private lemma symTerm_tsum_neg_one {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, symTerm (-1) n * (𝒜        (-c)) ^ (n ^ 2)) = th4 c := by
  have hq0 : 0 < 𝒜        (-c) := 𝒪            _
  have hq1 : 𝒜        (-c) < 1 := 𝒱.mpr                   (by linarith)
  have hs : Summable fun n : ℕ => symTerm (-1) n * (𝒜        (-c)) ^ (n ^ 2) := by
    refine ((summable_symTerm_mul_pow_sq hq0 hq1 (-1)).congr fun n => ?_).of_norm
    rw [𝒴               , abs_mul, abs_of_pos (pow_pos hq0 _)]
  rw [hs.tsum_eq_zero_add, th4_split_zero hc, ← tsum_mul_left]
  have h0 : symTerm (-1) 0 * (𝒜        (-c)) ^ (0 ^ 2) = 1 := by simp [symTerm]
  rw [h0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [symTerm, inv_neg, inv_one, ← 𝒵               ]
  have hexp : (((n + 1) ^ 2 : ℕ) : ℝ) * (-c) = -c * ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [hexp]
  ring

private lemma symTerm_tsum_q {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, symTerm (𝒜        (-c)) n * (𝒜        (-c)) ^ (n ^ 2)) =
      𝒜        (c / 4) * th2 c := by
  have hq0 : 0 < 𝒜        (-c) := 𝒪            _
  have hq1 : 𝒜        (-c) < 1 := 𝒱.mpr                   (by linarith)
  have hs_sym : Summable fun n : ℕ => symTerm (𝒜        (-c)) n * (𝒜        (-c)) ^ (n ^ 2) := by
    refine ((summable_symTerm_mul_pow_sq hq0 hq1 (𝒜        (-c))).congr fun n => ?_).of_norm
    rw [𝒴               , abs_mul, abs_of_pos (pow_pos hq0 _)]
  have hrhs : 𝒜        (c / 4) * th2 c =
      ∑' m : ℤ, 𝒜        (-c * ((m : ℝ) ^ 2 + (m : ℝ))) := by
    rw [th2, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← 𝒯           ]
    congr 1
    ring
  rw [hrhs]
  have hs_int : Summable fun m : ℤ => 𝒜        (-c * ((m : ℝ) ^ 2 + (m : ℝ))) := by
    refine ((summable_th2 hc).mul_left (𝒜        (c / 4))).congr fun m => ?_
    rw [← 𝒯           ]
    congr 1
    ring
  rw [tsum_int_split_zero hs_int, hs_sym.tsum_eq_zero_add]
  have h0 : 𝒜        (-c * (((0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) : ℝ))) = 1 := by simp
  have hsym0 : symTerm (𝒜        (-c)) 0 * (𝒜        (-c)) ^ (0 ^ 2) = 1 := by simp [symTerm]
  rw [h0, hsym0]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [symTerm, add_mul, ← 𝓵           , neg_neg, ← 𝒵               , ← 𝒯           ]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

private lemma prod_one_add_even_shift (q : ℝ) (N : ℕ) :
    (1 + q ^ (2 * N)) * (∏ k ∈ 𝒢            N, (1 + q ^ (2 * k))) =
      2 * ∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [𝒩                     , 𝒩                     ]
    have h2n : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [h2n]
    calc
      (1 + q ^ (2 * N + 2)) * ((∏ k ∈ 𝒢            N, (1 + q ^ (2 * k))) * (1 + q ^ (2 * N)))
          = (1 + q ^ (2 * N + 2)) *
              ((1 + q ^ (2 * N)) * ∏ k ∈ 𝒢            N, (1 + q ^ (2 * k))) := by ring
      _ = (1 + q ^ (2 * N + 2)) * (2 * ∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2))) := by rw [ih]
      _ = 2 * ((∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2))) * (1 + q ^ (2 * N + 2))) := by ring

private lemma phiLim_cube_eq {c : ℝ} (hc : 2 ≤ c) :
    𝒜        (c / 4) * th2 c * th3 c * th4 c = 2 * phiLim (𝒜        (-c) ^ 2) ^ 3 := by
  set q : ℝ := 𝒜        (-c)
  set r : ℝ := q ^ 2
  have hc0 : 0 < c := by linarith
  have hq0 : 0 < q := 𝒪            _
  have hq1 : q < 1 := 𝒱.mpr                   (by linarith)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; nlinarith
  have hfin : ∀ N : ℕ,
      (1 + q ^ (2 * N)) * jtpProd q q N * jtpProd q 1 N * jtpProd q (-1) N * phiProd r N ^ 2 =
        2 * phiProd r N ^ 3 * phiProd r (2 * N) ^ 2 := by
    intro N
    have hphi_r : ∏ j ∈ 𝒢            N, (1 - q ^ (2 * (j + 1))) = phiProd r N := by
      dsimp only [phiProd, r]
      refine 𝒲                 rfl fun j _ => by rw [← pow_mul]
    have hj_q : (1 + q ^ (2 * N)) * jtpProd q q N =
        2 * phiProd r N * (∏ k ∈ 𝒢            N, (1 + r ^ (k + 1))) ^ 2 := by
      dsimp only [jtpProd]
      rw [hphi_r, 𝓑                      ]
      have h1 : ∏ k ∈ 𝒢            N, (1 + q * q ^ (2 * k + 1)) =
          ∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2)) := by
        refine 𝒲                 rfl fun k _ => ?_
        rw [← pow_succ']
      have h2 : ∏ k ∈ 𝒢            N, (1 + q⁻¹ * q ^ (2 * k + 1)) =
          ∏ k ∈ 𝒢            N, (1 + q ^ (2 * k)) := by
        refine 𝒲                 rfl fun k _ => ?_
        have hinv : q⁻¹ * q ^ (2 * k + 1) = q ^ (2 * k) := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
        rw [hinv]
      have h3 : ∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2)) =
          ∏ k ∈ 𝒢            N, (1 + r ^ (k + 1)) := by
        dsimp only [r]
        refine 𝒲                 rfl fun k _ => ?_
        have he : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [← pow_mul, he]
      rw [h1, h2]
      calc
        (1 + q ^ (2 * N)) *
            (phiProd r N * ((∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2))) *
              (∏ k ∈ 𝒢            N, (1 + q ^ (2 * k)))))
            = phiProd r N * (∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2))) *
                ((1 + q ^ (2 * N)) * ∏ k ∈ 𝒢            N, (1 + q ^ (2 * k))) := by ring
        _ = phiProd r N * (∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2))) *
              (2 * ∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 2))) := by
                rw [prod_one_add_even_shift]
        _ = 2 * phiProd r N * (∏ k ∈ 𝒢            N, (1 + r ^ (k + 1))) ^ 2 := by
              rw [h3]; ring
    have hj_1m1 : jtpProd q 1 N * jtpProd q (-1) N =
        phiProd r N ^ 2 * (∏ k ∈ 𝒢            N, (1 - r ^ (2 * k + 1))) ^ 2 := by
      dsimp only [jtpProd]
      rw [hphi_r]
      have h1 : ∏ k ∈ 𝒢            N,
          (1 + 1 * q ^ (2 * k + 1)) * (1 + (1 : ℝ)⁻¹ * q ^ (2 * k + 1)) =
          (∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 1))) ^ 2 := by
        rw [← 𝔂              ]
        refine 𝒲                 rfl fun k _ => by norm_num; ring
      have h2 : ∏ k ∈ 𝒢            N,
          (1 + (-1 : ℝ) * q ^ (2 * k + 1)) * (1 + (-1 : ℝ)⁻¹ * q ^ (2 * k + 1)) =
          (∏ k ∈ 𝒢            N, (1 - q ^ (2 * k + 1))) ^ 2 := by
        rw [← 𝔂              ]
        refine 𝒲                 rfl fun k _ => by norm_num; ring
      have h3 : (∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 1))) *
          (∏ k ∈ 𝒢            N, (1 - q ^ (2 * k + 1))) =
          ∏ k ∈ 𝒢            N, (1 - r ^ (2 * k + 1)) := by
        rw [← 𝓑                      ]
        refine 𝒲                 rfl fun k _ => ?_
        have hp : q ^ (2 * k + 1) * q ^ (2 * k + 1) = r ^ (2 * k + 1) := by
          dsimp only [r]; rw [← pow_add, ← pow_mul]; congr 1; omega
        calc
          (1 + q ^ (2 * k + 1)) * (1 - q ^ (2 * k + 1))
              = 1 - q ^ (2 * k + 1) * q ^ (2 * k + 1) := by ring
          _ = 1 - r ^ (2 * k + 1) := by rw [hp]
      rw [h1, h2]
      calc
        phiProd r N * (∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 1))) ^ 2 *
            (phiProd r N * (∏ k ∈ 𝒢            N, (1 - q ^ (2 * k + 1))) ^ 2)
            = phiProd r N ^ 2 *
                ((∏ k ∈ 𝒢            N, (1 + q ^ (2 * k + 1))) *
                  (∏ k ∈ 𝒢            N, (1 - q ^ (2 * k + 1)))) ^ 2 := by ring
        _ = phiProd r N ^ 2 * (∏ k ∈ 𝒢            N, (1 - r ^ (2 * k + 1))) ^ 2 := by rw [h3]
    have hmerge : phiProd r N * (∏ k ∈ 𝒢            N, (1 + r ^ (k + 1))) *
        (∏ k ∈ 𝒢            N, (1 - r ^ (2 * k + 1))) = phiProd r (2 * N) := by
      rw [phiProd_two_mul r N]
      have hprod : phiProd r N * (∏ k ∈ 𝒢            N, (1 + r ^ (k + 1))) = phiProd (r ^ 2) N := by
        dsimp only [phiProd]
        rw [← 𝓑                      ]
        refine 𝒲                 rfl fun k _ => ?_
        have hp : r ^ (k + 1) * r ^ (k + 1) = (r ^ 2) ^ (k + 1) := by
          rw [← mul_pow, sq]
        calc
          (1 - r ^ (k + 1)) * (1 + r ^ (k + 1)) = 1 - r ^ (k + 1) * r ^ (k + 1) := by ring
          _ = 1 - (r ^ 2) ^ (k + 1) := by rw [hp]
      rw [hprod, mul_comm]
    calc
      (1 + q ^ (2 * N)) * jtpProd q q N * jtpProd q 1 N * jtpProd q (-1) N * phiProd r N ^ 2
          = ((1 + q ^ (2 * N)) * jtpProd q q N) * (jtpProd q 1 N * jtpProd q (-1) N) *
              phiProd r N ^ 2 := by ring
      _ = (2 * phiProd r N * (∏ k ∈ 𝒢            N, (1 + r ^ (k + 1))) ^ 2) *
            (phiProd r N ^ 2 * (∏ k ∈ 𝒢            N, (1 - r ^ (2 * k + 1))) ^ 2) *
            phiProd r N ^ 2 := by rw [hj_q, hj_1m1]
      _ = 2 * phiProd r N ^ 3 *
            (phiProd r N * (∏ k ∈ 𝒢            N, (1 + r ^ (k + 1))) *
              (∏ k ∈ 𝒢            N, (1 - r ^ (2 * k + 1)))) ^ 2 := by ring
      _ = 2 * phiProd r N ^ 3 * phiProd r (2 * N) ^ 2 := by rw [hmerge]
  have ht1 : Filter.Tendsto (fun N : ℕ => 1 + q ^ (2 * N)) 𝒥            (nhds 1) := by
    have hpow : Filter.Tendsto (fun N : ℕ => r ^ N) 𝒥            (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have hadd : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + r ^ N) 𝒥            (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hpow
    refine hadd.congr fun N => ?_
    dsimp only [r]
    rw [← pow_mul]
  have ht2 : Filter.Tendsto (jtpProd q q) 𝒥            (nhds (𝒜        (c / 4) * th2 c)) := by
    rw [← symTerm_tsum_q hc0]
    exact jtp_tendsto hq0 hq1 hq0.ne'
  have ht3 : Filter.Tendsto (jtpProd q 1) 𝒥            (nhds (th3 c)) := by
    rw [← symTerm_tsum_one hc0]
    exact jtp_tendsto hq0 hq1 one_ne_zero
  have ht4 : Filter.Tendsto (jtpProd q (-1)) 𝒥            (nhds (th4 c)) := by
    rw [← symTerm_tsum_neg_one hc0]
    exact jtp_tendsto hq0 hq1 (by norm_num)
  have ht5 : Filter.Tendsto (phiProd r) 𝒥            (nhds (phiLim r)) :=
    tendsto_phiProd hr0.le hr1.le
  have hsub : Filter.Tendsto (fun N : ℕ => 2 * N) 𝒥            𝒥            :=
    𝔶                         (fun N => by omega : ∀ N, N ≤ 2 * N) 𝔵                
  have ht6 : Filter.Tendsto (fun N : ℕ => phiProd r (2 * N)) 𝒥            (nhds (phiLim r)) :=
    ht5.comp hsub
  have htL := (((ht1.mul ht2).mul ht3).mul ht4).mul (ht5.pow 2)
  have htR := ((ht5.pow 3).const_mul 2).mul (ht6.pow 2)
  have heq :
      (fun N : ℕ => (1 + q ^ (2 * N)) * jtpProd q q N * jtpProd q 1 N * jtpProd q (-1) N *
        phiProd r N ^ 2) =
      fun N : ℕ => 2 * phiProd r N ^ 3 * phiProd r (2 * N) ^ 2 := funext hfin
  rw [heq] at htL
  have hlim := tendsto_nhds_unique htL htR
  have hr_half : r < 1 / 2 := by
    have hq_le : q ≤ 1 / 4 :=
      le_trans (𝓂.mpr               (by linarith)) exp_neg_two_le_quarter
    dsimp only [r]
    nlinarith
  have hphi_pos : 0 < phiLim r := phiLim_pos hr0 hr_half
  have hphi2_ne : phiLim r ^ 2 ≠ 0 := (sq_pos_of_pos hphi_pos).ne'
  refine mul_right_cancel₀ hphi2_ne ?_
  calc
    𝒜        (c / 4) * th2 c * th3 c * th4 c * phiLim r ^ 2
        = 1 * (𝒜        (c / 4) * th2 c) * th3 c * th4 c * phiLim r ^ 2 := by ring
    _ = 2 * phiLim r ^ 3 * phiLim r ^ 2 := hlim


/-!
Part 5: Euler Partition Generating Function and Final Evaluation
-/

private def partWeight (N : ℕ) (f : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, f i * (i.1 + 1)

private def finSnocEquiv (N : ℕ) : (Fin N → ℕ) × ℕ ≃ (Fin (N + 1) → ℕ) where
  toFun p i := if h : i.1 < N then p.1 ⟨i.1, h⟩ else p.2
  invFun g := (fun i => g ⟨i.1, by omega⟩, g ⟨N, by omega⟩)
  left_inv p := by
    rcases p with ⟨f, c⟩
    ext i
    · simp [i.2]
    · simp
  right_inv g := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      omega

private lemma partWeight_finSnocEquiv (N : ℕ) (p : (Fin N → ℕ) × ℕ) :
    partWeight (N + 1) (finSnocEquiv N p) = partWeight N p.1 + p.2 * (N + 1) := by
  dsimp only [partWeight]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine 𝒷                rfl fun i _ => ?_
    simp [finSnocEquiv, i.2]
  · simp [finSnocEquiv]

private lemma hasSum_pow_partWeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    HasSum (fun f : Fin N → ℕ => r ^ partWeight N f) (phiProd r N)⁻¹ := by
  induction N with
  | zero =>
    have h1 : (fun f : Fin 0 → ℕ => r ^ partWeight 0 f) = fun _ => (1 : ℝ) := by
      ext f
      simp [partWeight]
    rw [h1]
    simp [phiProd]
  | succ N ih =>
    have hrN0 : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 (N + 1)
    have hrN1 : r ^ (N + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
    have hgeom : HasSum (fun c : ℕ => (r ^ (N + 1)) ^ c) (1 - r ^ (N + 1))⁻¹ :=
      hasSum_geometric_of_lt_one hrN0 hrN1
    have hprod : Summable fun p : (Fin N → ℕ) × ℕ =>
        r ^ partWeight N p.1 * (r ^ (N + 1)) ^ p.2 := by
      refine (summable_prod_of_nonneg fun p =>
        mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hrN0 _)).mpr ?_
      refine ⟨fun f => hgeom.summable.mul_left (r ^ partWeight N f), ?_⟩
      have hts : (fun f : Fin N → ℕ => ∑' c : ℕ, r ^ partWeight N f * (r ^ (N + 1)) ^ c) =
          fun f => r ^ partWeight N f * (1 - r ^ (N + 1))⁻¹ := by
        ext f
        rw [tsum_mul_left, hgeom.tsum_eq]
      rw [hts]
      exact ih.summable.mul_right (1 - r ^ (N + 1))⁻¹
    have htsum : ∑' p : (Fin N → ℕ) × ℕ, r ^ partWeight N p.1 * (r ^ (N + 1)) ^ p.2 =
        (phiProd r (N + 1))⁻¹ := by
      rw [hprod.tsum_prod]
      have hts : (fun f : Fin N → ℕ => ∑' c : ℕ, r ^ partWeight N f * (r ^ (N + 1)) ^ c) =
          fun f => r ^ partWeight N f * (1 - r ^ (N + 1))⁻¹ := by
        ext f
        rw [tsum_mul_left, hgeom.tsum_eq]
      rw [hts, tsum_mul_right, ih.tsum_eq]
      dsimp only [phiProd]
      rw [𝒩                     , mul_inv]
    have hprod_hs : HasSum (fun p : (Fin N → ℕ) × ℕ =>
        r ^ partWeight N p.1 * (r ^ (N + 1)) ^ p.2) (phiProd r (N + 1))⁻¹ := by
      rw [← htsum]
      exact hprod.hasSum
    refine (finSnocEquiv N).hasSum_iff.mp ?_
    refine hprod_hs.congr_fun fun p => ?_
    dsimp only [𝒰                  ]
    rw [partWeight_finSnocEquiv, pow_add, mul_comm p.2 (N + 1), pow_mul]

private lemma mem_finset_sum_multiset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Multiset ℕ) (x : ℕ) :
    x ∈ ∑ i ∈ s, g i ↔ ∃ i ∈ s, x ∈ g i := by
  induction s using 𝓆                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓃                 ha, 𝔜               , ih]
    constructor
    · rintro (hx | ⟨i, hi, hx⟩)
      · exact ⟨a, 𝓔                      a s, hx⟩
      · exact ⟨i, 𝓐                        hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      rcases 𝔰.mp                 hi with rfl | hi
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi, hx⟩

private lemma count_finset_sum_multiset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Multiset ℕ) (x : ℕ) :
    𝒾              x (∑ i ∈ s, g i) = ∑ i ∈ s, 𝒾              x (g i) := by
  induction s using 𝓆                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓃                 ha, 𝓃                 ha, 𝔡                 , ih]

private lemma sum_finset_sum_multiset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Multiset ℕ) :
    (∑ i ∈ s, g i).sum = ∑ i ∈ s, (g i).sum := by
  induction s using 𝓆                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓃                 ha, 𝓃                 ha, 𝔚               , ih]

private abbrev RestrPart (N m : ℕ) :=
  {p : 𝒹             m // ∀ x ∈ p.parts, x ≤ N}

private lemma multiset_eq_sum_replicate {N m : ℕ} (p : RestrPart N m) :
    (∑ i : Fin N, 𝓈                  (𝒾              (i.1 + 1) p.1.parts) (i.1 + 1)) =
      p.1.parts := by
  ext x
  rw [count_finset_sum_multiset]
  by_cases hx : 1 ≤ x ∧ x ≤ N
  · have hmem : (⟨x - 1, by omega⟩ : Fin N) ∈ (𝔬           : Finset (Fin N)) := 𝔃               _
    rw [𝓶                    (⟨x - 1, by omega⟩ : Fin N)]
    · have hx1 : (x - 1) + 1 = x := by omega
      rw [hx1, 𝓢                            ]
    · intro i _ hi
      have hne : i.1 + 1 ≠ x := by
        intro heq
        apply hi
        ext
        dsimp only
        omega
      rw [𝓏                       , if_neg hne]
    · intro hnot
      exact absurd hmem hnot
  · have hzero : ∑ i : Fin N, 𝒾              x
        (𝓈                  (𝒾              (i.1 + 1) p.1.parts) (i.1 + 1)) = 0 := by
      refine 𝔮                  fun i _ => ?_
      have hne : i.1 + 1 ≠ x := by omega
      rw [𝓏                       , if_neg hne]
    rw [hzero]
    symm
    rw [𝔟                     ]
    intro hxm
    have hpos := p.1.parts_pos hxm
    have hle := p.2 x hxm
    omega

private def partWeightEquivRestrPart (N m : ℕ) :
    {f : Fin N → ℕ // partWeight N f = m} ≃ RestrPart N m where
  toFun f :=
    ⟨{ parts := ∑ i : Fin N, 𝓈                  (f.1 i) (i.1 + 1)
       parts_pos := by
         intro x hx
         rw [mem_finset_sum_multiset] at hx
         rcases hx with ⟨i, _, hi⟩
         rw [𝓭                     ] at hi
         omega
       parts_sum := by
         rw [sum_finset_sum_multiset]
         have hrep : ∀ i : Fin N, (𝓈                  (f.1 i) (i.1 + 1)).sum = f.1 i * (i.1 + 1) := by
           intro i
           simp [𝓬                     , smul_eq_mul]
         simp_rw [hrep]
         exact f.2 },
     by
       intro x hx
       rw [mem_finset_sum_multiset] at hx
       rcases hx with ⟨i, _, hi⟩
       rw [𝓭                     ] at hi
       omega⟩
  invFun p :=
    ⟨fun i => 𝒾              (i.1 + 1) p.1.parts, by
      dsimp only [partWeight]
      have hsum := congrArg 𝔛            (multiset_eq_sum_replicate p)
      rw [sum_finset_sum_multiset, p.1.parts_sum] at hsum
      have hrep : ∀ i : Fin N,
          (𝓈                  (𝒾              (i.1 + 1) p.1.parts) (i.1 + 1)).sum =
            𝒾              (i.1 + 1) p.1.parts * (i.1 + 1) := by
        intro i
        simp [𝓬                     , smul_eq_mul]
      simp_rw [hrep] at hsum
      exact hsum⟩
  left_inv f := by
    ext j
    dsimp only
    rw [count_finset_sum_multiset]
    rw [𝓶                    j]
    · rw [𝓢                            ]
    · intro i _ hi
      have hne : i.1 + 1 ≠ j.1 + 1 := by
        intro heq
        apply hi
        exact Fin.ext (by omega)
      rw [𝓏                       , if_neg hne]
    · intro hnot
      exact absurd (𝔃               j) hnot
  right_inv p := by
    ext1
    ext1
    exact multiset_eq_sum_replicate p

private lemma hasSum_restrPart {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    HasSum (fun m : ℕ => (𝓨        (RestrPart N m) : ℝ) * r ^ m) (phiProd r N)⁻¹ := by
  have hs := hasSum_pow_partWeight hr0 hr1 N
  have hsig := (Equiv.sigmaFiberEquiv (partWeight N)).hasSum_iff.mpr hs
  refine hsig.sigma fun m => ?_
  refine (partWeightEquivRestrPart N m).symm.hasSum_iff.mp ?_
  have : Finite (RestrPart N m) := Subtype.finite
  let _ : Fintype (RestrPart N m) := 𝓼                (RestrPart N m)
  have hfin := hasSum_fintype (fun _ : RestrPart N m => r ^ m)
  have hsum : (∑ _ : RestrPart N m, r ^ m) = (𝓨        (RestrPart N m) : ℝ) * r ^ m := by
    rw [𝓿               , 𝔲               , nsmul_eq_mul, ← 𝓒                       ]
  rw [hsum] at hfin
  refine hfin.congr_fun fun p => ?_
  dsimp only [𝒰                  ]
  rw [Equiv.sigmaFiberEquiv_apply, ((partWeightEquivRestrPart N m).symm p).2]

private lemma card_restrPart_le (N m : ℕ) :
    𝓨        (RestrPart N m) ≤ 𝒿            (𝒹             m) := by
  have : Finite (RestrPart N m) := Subtype.finite
  let _ : Fintype (RestrPart N m) := 𝓼                (RestrPart N m)
  rw [𝓒                       ]
  exact 𝔥                            Subtype.val Subtype.val_injective

private lemma card_restrPart_eq_of_le {N m : ℕ} (hm : m ≤ N) :
    𝓨        (RestrPart N m) = 𝒿            (𝒹             m) := by
  rw [← 𝓒                       ]
  exact Nat.card_congr
    { toFun := Subtype.val
      invFun := fun p => ⟨p, fun x hx => le_trans (𝔞                      hx) (by rw [p.parts_sum]; exact hm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma tsum_partition_eq_inv_phiLim {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    (∑' m : ℕ, (𝒿            (𝒹             m) : ℝ) * r ^ m) = (phiLim r)⁻¹ := by
  have hr1 : r < 1 := by linarith
  have hphi_pos : 0 < phiLim r := phiLim_pos hr0 hrhalf
  have hbound : ∀ s : Finset ℕ,
      ∑ m ∈ s, (𝒿            (𝒹             m) : ℝ) * r ^ m ≤ (phiLim r)⁻¹ := by
    intro s
    set N : ℕ := s.sup id
    have hhs := hasSum_restrPart hr0.le hr1 N
    have heq : ∑ m ∈ s, (𝒿            (𝒹             m) : ℝ) * r ^ m =
        ∑ m ∈ s, (𝓨        (RestrPart N m) : ℝ) * r ^ m := by
      refine 𝒷                rfl fun m hm => ?_
      have hle : m ≤ N := 𝔱             (f := id) hm
      rw [card_restrPart_eq_of_le hle]
    have hsum_le : ∑ m ∈ s, (𝓨        (RestrPart N m) : ℝ) * r ^ m ≤ (phiProd r N)⁻¹ := by
      rw [← hhs.tsum_eq]
      exact hhs.summable.sum_le_tsum s (fun _ _ => by positivity)
    have hphi_le : phiLim r ≤ phiProd r N :=
      ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact phiProd_nonneg hr0.le hr1.le k⟩ N
    have hinv_le : (phiProd r N)⁻¹ ≤ (phiLim r)⁻¹ :=
      inv_anti₀ hphi_pos hphi_le
    linarith
  have hsumm : Summable fun m : ℕ => (𝒿            (𝒹             m) : ℝ) * r ^ m :=
    summable_of_sum_le (fun _ => by positivity) hbound
  have hle_inv : (∑' m : ℕ, (𝒿            (𝒹             m) : ℝ) * r ^ m) ≤ (phiLim r)⁻¹ :=
    hsumm.tsum_le_of_sum_le hbound
  have hge_inv : (phiLim r)⁻¹ ≤ ∑' m : ℕ, (𝒿            (𝒹             m) : ℝ) * r ^ m := by
    have htend : Filter.Tendsto (fun N : ℕ => (phiProd r N)⁻¹) 𝒥            (nhds (phiLim r)⁻¹) :=
      (tendsto_phiProd hr0.le hr1.le).inv₀ hphi_pos.ne'
    refine le_of_tendsto htend (𝒬                           fun N => ?_)
    have hhs := hasSum_restrPart hr0.le hr1 N
    rw [← hhs.tsum_eq]
    refine hhs.summable.tsum_le_tsum (fun m => ?_) hsumm
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_restrPart_le N m)) (pow_nonneg hr0.le m)
  linarith

private lemma tsum_a_div_exp_eq_tsum_partition :
    (∑' n : ℕ, (a n : ℝ) / 𝒜        ((n : ℝ) * Real.pi)) =
      ∑' m : ℕ, (𝒿            (𝒹             m) : ℝ) * (qVal ^ 2) ^ m := by
  have hinj : 𝔣                  (fun m : ℕ => 2 * m) := fun m1 m2 h => by
    dsimp only at h
    omega
  have hsupp : 𝔢                (fun n : ℕ => (a n : ℝ) / 𝒜        ((n : ℝ) * Real.pi)) ⊆
      Set.range (fun m : ℕ => 2 * m) := by
    intro n hn
    have hev : Even n := by
      by_contra hodd
      apply hn
      simp [a, hodd]
    rcases hev with ⟨m, rfl⟩
    exact ⟨m, by dsimp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m => ?_
  have hev : Even (2 * m) := even_two_mul m
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [a, if_pos hev, hdiv, div_eq_mul_inv, ← 𝓵           ]
  congr 1
  dsimp only [qVal]
  rw [← 𝒵               , ← 𝒵               ]
  congr 1
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a035363.main := by
  rw [tsum_a_div_exp_eq_tsum_partition]
  set r : ℝ := qVal ^ 2
  have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [𝓅               ]
  have hq0 : 0 < qVal := 𝒪            _
  have hq_le : qVal ≤ 1 / 4 :=
    le_trans (𝓂.mpr               (by linarith [𝓅               ])) exp_neg_two_le_quarter
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hrhalf : r < 1 / 2 := by dsimp only [r]; nlinarith
  rw [tsum_partition_eq_inv_phiLim hr0 hrhalf]
  set M : ℝ := phiLim r
  set T : ℝ := 𝒜        (-Real.pi / 12) * 𝒞         2 * 𝒦          (3 / 4) / Real.pi ^ (1 / 4 : ℝ)
  have hMpos : 0 < M := phiLim_pos hr0 hrhalf
  have hg34 : 0 < 𝒦          (3 / 4) := 𝓚                     (by norm_num)
  have hTpos : 0 < T := by
    dsimp only [T]
    have hpi : 0 < Real.pi := 𝒻          
    positivity
  have hcube : 𝒜        (Real.pi / 4) * th2 Real.pi * th3 Real.pi * th4 Real.pi = 2 * M ^ 3 :=
    phiLim_cube_eq hpi2
  have h24 : th2 Real.pi = th4 Real.pi := th2_pi_eq_th4_pi
  have h34 : th3 Real.pi ^ 2 = 𝒞         2 * th4 Real.pi ^ 2 := th3_pi_sq_eq_sqrt_two_mul_th4_pi_sq
  have h3g : th3 Real.pi ^ 2 = 𝒞         Real.pi / 𝒦          (3 / 4) ^ 2 := th3_pi_sq_eq_gamma
  have hM6 : 8 * M ^ 6 = 𝒜        (Real.pi / 2) * (th3 Real.pi ^ 2) ^ 3 := by
    have hs2 : 𝒞         2 ^ 2 = 2 := 𝒽            (by norm_num)
    have h4 : (th3 Real.pi ^ 2) ^ 2 = 2 * th4 Real.pi ^ 4 := by
      calc
        (th3 Real.pi ^ 2) ^ 2 = (𝒞         2 * th4 Real.pi ^ 2) ^ 2 := by rw [h34]
        _ = 𝒞         2 ^ 2 * th4 Real.pi ^ 4 := by ring
        _ = 2 * th4 Real.pi ^ 4 := by rw [hs2]
    have he : 𝒜        (Real.pi / 4) ^ 2 = 𝒜        (Real.pi / 2) := by
      rw [sq, ← 𝒯           ]; congr 1; ring
    calc
      8 * M ^ 6 = 2 * (2 * M ^ 3) ^ 2 := by ring
      _ = 2 * (𝒜        (Real.pi / 4) * th2 Real.pi * th3 Real.pi * th4 Real.pi) ^ 2 := by
            rw [← hcube]
      _ = 𝒜        (Real.pi / 4) ^ 2 * th3 Real.pi ^ 2 * (2 * th4 Real.pi ^ 4) := by
            rw [h24]; ring
      _ = 𝒜        (Real.pi / 2) * th3 Real.pi ^ 2 * (th3 Real.pi ^ 2) ^ 2 := by rw [he, h4]
      _ = 𝒜        (Real.pi / 2) * (th3 Real.pi ^ 2) ^ 3 := by ring
  have hM12 : 64 * M ^ 12 = 𝒜        Real.pi * Real.pi ^ 3 / 𝒦          (3 / 4) ^ 12 := by
    have he : 𝒜        (Real.pi / 2) ^ 2 = 𝒜        Real.pi := by
      rw [sq, ← 𝒯           ]; congr 1; ring
    have hsp : 𝒞         Real.pi ^ 6 = Real.pi ^ 3 := by
      calc
        𝒞         Real.pi ^ 6 = (𝒞         Real.pi ^ 2) ^ 3 := by ring
        _ = Real.pi ^ 3 := by rw [𝒽            𝒻.le          ]
    calc
      64 * M ^ 12 = (8 * M ^ 6) ^ 2 := by ring
      _ = 𝒜        (Real.pi / 2) ^ 2 * (th3 Real.pi ^ 2) ^ 6 := by rw [hM6]; ring
      _ = 𝒜        Real.pi * (𝒞         Real.pi / 𝒦          (3 / 4) ^ 2) ^ 6 := by rw [he, h3g]
      _ = 𝒜        Real.pi * 𝒞         Real.pi ^ 6 / 𝒦          (3 / 4) ^ 12 := by
            rw [div_pow]; ring
      _ = 𝒜        Real.pi * Real.pi ^ 3 / 𝒦          (3 / 4) ^ 12 := by rw [hsp]
  have hT12 : T ^ 12 = 64 * 𝒜        (-Real.pi) * 𝒦          (3 / 4) ^ 12 / Real.pi ^ 3 := by
    dsimp only [T]
    have hexp : 𝒜        (-Real.pi / 12) ^ 12 = 𝒜        (-Real.pi) := by
      rw [← 𝒵               ]; congr 1; push_cast; ring
    have hs2 : 𝒞         2 ^ 12 = 64 := by
      calc
        𝒞         2 ^ 12 = (𝒞         2 ^ 2) ^ 6 := by ring
        _ = 2 ^ 6 := by rw [𝒽            (by norm_num)]
        _ = 64 := by norm_num
    have hpi3 : (Real.pi ^ (1 / 4 : ℝ)) ^ 12 = Real.pi ^ 3 := by
      rw [← 𝓦                , ← 𝔊             𝒻.le          ]
      have he : (1 / 4 : ℝ) * (12 : ℕ) = (3 : ℕ) := by norm_num
      rw [he, 𝓦                ]
    rw [div_pow, mul_pow, mul_pow, hexp, hs2, hpi3]
    ring
  have hMT12 : (M * T) ^ 12 = 1 := by
    have hpi_ne : Real.pi ^ 3 ≠ 0 := by positivity
    have hg_ne : 𝒦          (3 / 4) ^ 12 ≠ 0 := by positivity
    have hexp_mul : 𝒜        Real.pi * 𝒜        (-Real.pi) = 1 := by
      rw [← 𝒯           , add_neg_cancel, 𝔍            ]
    have hM12' : 64 * M ^ 12 * 𝒦          (3 / 4) ^ 12 = 𝒜        Real.pi * Real.pi ^ 3 := by
      rw [hM12, div_mul_cancel₀ _ hg_ne]
    have hT12' : T ^ 12 * Real.pi ^ 3 = 64 * 𝒜        (-Real.pi) * 𝒦          (3 / 4) ^ 12 := by
      rw [hT12, div_mul_cancel₀ _ hpi_ne]
    have hprod : (64 * M ^ 12 * 𝒦          (3 / 4) ^ 12) * (T ^ 12 * Real.pi ^ 3) =
        (𝒜        Real.pi * Real.pi ^ 3) * (64 * 𝒜        (-Real.pi) * 𝒦          (3 / 4) ^ 12) :=
      congrArg₂ (· * ·) hM12' hT12'
    have hmul_ne : 64 * 𝒦          (3 / 4) ^ 12 * Real.pi ^ 3 ≠ 0 := by positivity
    refine mul_right_cancel₀ hmul_ne ?_
    calc
      (M * T) ^ 12 * (64 * 𝒦          (3 / 4) ^ 12 * Real.pi ^ 3)
          = (64 * M ^ 12 * 𝒦          (3 / 4) ^ 12) * (T ^ 12 * Real.pi ^ 3) := by ring
      _ = (𝒜        Real.pi * Real.pi ^ 3) * (64 * 𝒜        (-Real.pi) * 𝒦          (3 / 4) ^ 12) := hprod
      _ = (𝒜        Real.pi * 𝒜        (-Real.pi)) * (64 * 𝒦          (3 / 4) ^ 12 * Real.pi ^ 3) := by ring
      _ = 1 * (64 * 𝒦          (3 / 4) ^ 12 * Real.pi ^ 3) := by rw [hexp_mul]
  have hMT : M * T = 1 := by
    have h1 : (M * T) ^ 12 = (1 : ℝ) ^ 12 := by rw [hMT12, one_pow]
    exact (pow_left_inj₀ (mul_pos hMpos hTpos).le zero_le_one (by norm_num : (12 : ℕ) ≠ 0)).mp h1
  exact inv_eq_of_mul_eq_one_right hMT
