import OMAReductions.R_opg_covering_designs_R1
open Finset renaming mem_filter → 𝒢,sum_congr → 𝒥,mem_powersetCard → 𝒩,sum_le_sum → 𝒬,mem_erase → 𝒯,mem_powerset → 𝒱,card_le_card → 𝒲,sum_const → 𝒳,card_erase_of_mem → 𝒴,disjoint_left → 𝒵,filter_subset → 𝒶,sum_add_distrib → 𝒷,mul_sum → 𝒸,mem_inter → 𝒹,card_powersetCard → 𝒻,mem_sdiff → 𝒽,card_biUnion_le → 𝒿,mem_biUnion → 𝓀,card_filter → 𝓁,univ → 𝓂,sdiff_subset → 𝓆,subset_univ → 𝓈,sum_sub_distrib → 𝓉,card_univ → 𝓋,sum_comm → 𝓌,card_insert_of_notMem → 𝓍,sum_mul → 𝓎,sum_nonneg → 𝓑,card_pos → 𝓒,erase_subset → 𝓗,erase_insert → 𝓘,sum_eq_zero → 𝓚,sum_insert → 𝓛,sum_filter → 𝓜,card_union_add_card_inter → 𝓠,mem_union → 𝓥,mem_image → 𝓦,eq_of_subset_of_card_le → 𝓨,filter_subset_filter → 𝓪,card_sdiff_of_subset → 𝓫,mem_union_right → 𝓮,inter_eq_right → 𝓰,card_union_le → 𝓲,add_sum_erase → 𝓳,union_subset → 𝓴,subset_sdiff → 𝓵,induction_on → 𝓶,mem_product → 𝓸,union_subset_iff → 𝔉,sum_union → 𝔊,sum_subset → 𝔍,sum_product' → 𝔎,sum_nonpos → 𝔏,sum_mul_sq_le_sq_mul_sq → 𝔐,sum_lt_sum → 𝔑,sum_le_sum_of_subset_of_nonneg → 𝔒,sum_image → 𝔓,sum_filter_add_sum_filter_not → 𝔔,subset_union_right → 𝔖,subset_union_left → 𝔗,subset_iff → 𝔘,ssubset_iff_of_subset → 𝔙,singleton_subset_iff → 𝔚,sdiff_union_of_subset → 𝔛,powerset_insert → 𝔜,powersetCard_mono → 𝔞,notMem_empty → 𝔟,mem_univ → 𝔡,mem_union_left → 𝔢,mem_map → 𝔣,mem_insert_self → 𝔤,mem_attach → 𝔥,inter_biUnion → 𝔦,filter_mem_eq_inter → 𝔧,exists_superset_card_eq → 𝔨,erase_insert_of_ne → 𝔩,disjoint_union_right → 𝔪,disjoint_singleton_right → 𝔫,card_union_of_disjoint → 𝔬,card_sdiff_add_card_eq_card → 𝔭,card_product → 𝔮,card_map → 𝔯,card_lt_card → 𝔰,card_image_le → 𝔱,card_empty → 𝔲,card_bij → 𝔳,card_attach → 𝔴,biUnion_insert → 𝔵
open Finset.Subset renaming rfl → 𝓖
open Fintype renaming card_fin → 𝓊,card → 𝔈
open Nat renaming cast_nonneg → 𝒪,cast_le → 𝒾,choose_succ_succ → 𝓅,cast_sub → 𝓇,choose_pos → 𝓐,le_of_succ_le → 𝓩,ceil → 𝓬,sub_le → 𝓭,cast_zero → 𝓯,sub_eq_zero_of_le → 𝓷,mul_le_mul_right → 𝓹,lt_floor_add_one → 𝓺,sub_add_cancel → 𝓼,mul_le_mul → 𝓿,sub_self → 𝔃,zero_le → 𝔄,sInf_le → 𝔅
open Real renaming exp → 𝒜,sqrt → 𝒦,log → 𝒰,exp_pos → 𝓃,rpow → 𝓏,exp_neg → 𝓓,exp_le_exp → 𝓔,add_one_le_exp → 𝓙,exp_add → 𝓢,sqrt_le_sqrt → 𝓣,rpow_le_rpow_of_exponent_le → 𝓧,tendsto_log_atTop → 𝓱,mul_self_sqrt → 𝓻,exp_nat_mul → 𝓽,sqrt_mul → 𝓾,sqrt_sq → 𝔀,sq_sqrt → 𝔁,exp_log → 𝔂,tendsto_pow_log_div_mul_add_atTop → 𝔶,sqrt_nonneg → 𝔷,sqrt_ne_zero' → 𝔸,sqrt_le_iff → 𝔹,sqrt_div → 𝔾,rpow_zero → 𝕀,rpow_pos_of_pos → 𝕁,rpow_neg_one → 𝕂,log_nonneg → 𝕃,log_le_log → 𝕄,log_exp → 𝕆,le_sqrt_of_sq_le → 𝕊,exp_zero → 𝕌,exp_one_lt_d9 → 𝕍,exp_le_one_iff → 𝕎


-- Parent proof proofs/opg-covering-designs.lean by @AkiRA-COM-FP (PR #22669) reused below (OMA.solution renamed OMA.reusedParent).

namespace CoveringDesignsProof

open Filter
open scoped Topology BigOperators

/-! ### Elementary Real and Combinatorial Inequalities -/

lemma one_sub_mul_le_pow_real {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hmul : (1 - (m : ℝ) * p) * (1 - p) ≤ (1 - p) ^ m * (1 - p) :=
      mul_le_mul_of_nonneg_right ih h1p
    have hsq : 0 ≤ (m : ℝ) * p ^ 2 := mul_nonneg (𝒪               m) (sq_nonneg p)
    push_cast
    rw [pow_succ]
    linarith

lemma pow_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℕ) :
    (1 - p) ^ a ≤ (1 - p) ^ b + p * ((b - a : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · have hsub : b - a = 0 := 𝓷                     h
    rw [hsub]
    simp only [𝓯            , mul_zero, add_zero]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) h
  · have hab : a ≤ b := le_of_not_ge h
    have hadd : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
    have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
    have hpow_le : (1 - p) ^ a ≤ 1 := pow_le_one₀ h1p0 h1p1
    have hpow_ge : 1 - ((b - a : ℕ) : ℝ) * p ≤ (1 - p) ^ (b - a) :=
      one_sub_mul_le_pow_real hp0 hp1 (b - a)
    have hprod : (1 - p) ^ a * (1 - (1 - p) ^ (b - a)) ≤ ((b - a : ℕ) : ℝ) * p := by
      have h1 : 0 ≤ (1 - p) ^ a := pow_nonneg h1p0 a
      have h2 : 0 ≤ 1 - (1 - p) ^ (b - a) := sub_nonneg.mpr (pow_le_one₀ h1p0 h1p1)
      calc
        (1 - p) ^ a * (1 - (1 - p) ^ (b - a))
            ≤ 1 * (1 - (1 - p) ^ (b - a)) := mul_le_mul_of_nonneg_right hpow_le h2
        _ ≤ ((b - a : ℕ) : ℝ) * p := by linarith
    have hpow_b : (1 - p) ^ b = (1 - p) ^ a * (1 - p) ^ (b - a) := by
      conv_lhs => rw [hadd, pow_add]
    linarith

lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    𝒜        (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - 𝒜        (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-1 + t + 𝒜        (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + t) t := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hadd := hsub.add hsq
      have hEq : (0 - 1 : ℝ) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = -1 + t := by norm_num
      rwa [hEq] at hadd
    have h2 : HasDerivAt (fun t : ℝ => 𝒜        (-t)) (-𝒜        (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
    have hsub := h1.sub h2
    have hEq : (-1 + t) - (-𝒜        (-t)) = -1 + t + 𝒜        (-t) := by ring
    rwa [hEq] at hsub
  have hnonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ (-1 + t + 𝒜        (-t)) := by
    intro t _
    have := 𝓙                   (-t)
    linarith
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        exact hnonneg t (interior_subset ht))
  have hf0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at hf0
  norm_num at hf0
  linarith

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    𝒜        (-(2 * x)) ≤ 1 - x := by
  have h := exp_neg_le_one_sub_add_half_sq (by linarith : 0 ≤ 2 * x)
  nlinarith

lemma exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    𝒜        (-x) ≤ 1 - x / 2 := by
  have h := exp_neg_le_one_sub_add_half_sq hx0
  nlinarith

lemma card_biUnion_ge_sum_sub_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (F : α → Finset β) :
    ∑ a ∈ I, (F a).card ≤
      (I.biUnion F).card + ∑ a ∈ I, ∑ b ∈ I.erase a, (F a ∩ F b).card := by
  induction I using 𝓶                   with
  | empty => simp
  | @insert a I ha ih =>
    rw [𝓛                 ha, 𝔵                    ]
    have hunion := 𝓠                                (F a) (I.biUnion F)
    have hinter : (F a ∩ I.biUnion F).card ≤ ∑ b ∈ I, (F a ∩ F b).card := by
      rw [𝔦                   ]
      exact 𝒿                     
    have hsum1 : ∑ x ∈ insert a I, ∑ b ∈ (insert a I).erase x, (F x ∩ F b).card =
        (∑ b ∈ I, (F a ∩ F b).card) +
          ∑ x ∈ I, ((F x ∩ F a).card + ∑ b ∈ I.erase x, (F x ∩ F b).card) := by
      rw [𝓛                 ha, 𝓘                   ha]
      congr 1
      refine 𝒥                rfl fun x hx => ?_
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      rw [𝔩                         hxa.symm, 𝓛                 (by simp [𝒯               , ha])]
    have hsum2 : ∑ x ∈ I, ((F x ∩ F a).card + ∑ b ∈ I.erase x, (F x ∩ F b).card) =
        (∑ x ∈ I, (F x ∩ F a).card) + ∑ x ∈ I, ∑ b ∈ I.erase x, (F x ∩ F b).card :=
      𝒷                     
    omega

/-! ### Finite Bernoulli Expectation on `E.powerset` -/

noncomputable def bernoulliWeight {β : Type*} (E : Finset β) (p : ℝ) (M : Finset β) : ℝ :=
  p ^ M.card * (1 - p) ^ (E.card - M.card)

noncomputable def bernoulliExp {β : Type*} (E : Finset β) (p : ℝ) (f : Finset β → ℝ) : ℝ :=
  ∑ M ∈ E.powerset, bernoulliWeight E p M * f M

lemma bernoulliWeight_nonneg {β : Type*} (E : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Finset β) : 0 ≤ bernoulliWeight E p M :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

lemma sum_bernoulliWeight {β : Type*} [DecidableEq β] (E : Finset β) (p : ℝ) :
    ∑ M ∈ E.powerset, bernoulliWeight E p M = 1 := by
  induction E using 𝓶                   with
  | empty => simp [bernoulliWeight]
  | @insert e E he ih =>
    rw [𝔜                     , 𝔊               ]
    · have h1 : ∑ M ∈ E.powerset, bernoulliWeight (insert e E) p M =
          (1 - p) * ∑ M ∈ E.powerset, bernoulliWeight E p M := by
        rw [𝒸             ]
        refine 𝒥                rfl fun M hM => ?_
        have hMc : M.card ≤ E.card := 𝒲                   (𝒱.mp                   hM)
        rw [bernoulliWeight, bernoulliWeight, 𝓍                            he]
        rw [Nat.succ_sub hMc, pow_succ]
        ring
      have h2 : ∑ M ∈ E.powerset.image (insert e), bernoulliWeight (insert e E) p M =
          p * ∑ M ∈ E.powerset, bernoulliWeight E p M := by
        rw [𝔓               ]
        · rw [𝒸             ]
          refine 𝒥                rfl fun M hM => ?_
          have heM : e ∉ M := fun h => he (𝒱.mp                   hM h)
          rw [bernoulliWeight, bernoulliWeight, 𝓍                            he,
            𝓍                            heM, Nat.succ_sub_succ, pow_succ]
          ring
        · intro M1 hM1 M2 hM2 hEq
          have he1 : e ∉ M1 := fun h => he (𝒱.mp                   hM1 h)
          have he2 : e ∉ M2 := fun h => he (𝒱.mp                   hM2 h)
          have := congrArg (fun S => S.erase e) hEq
          simpa [𝓘                   he1, 𝓘                   he2] using this
      rw [h1, h2, ih]
      ring
    · rw [𝒵                   ]
      intro M hM1 hM2
      rcases 𝓦.mp                hM2 with ⟨M', _, rfl⟩
      exact he (𝒱.mp                   hM1 (𝔤                      e M'))

lemma bernoulliExp_const {β : Type*} [DecidableEq β] (E : Finset β) (p c : ℝ) :
    bernoulliExp E p (fun _ => c) = c := by
  simp [bernoulliExp, ← 𝓎             , sum_bernoulliWeight]

lemma bernoulliExp_add {β : Type*} (E : Finset β) (p : ℝ) (f g : Finset β → ℝ) :
    bernoulliExp E p (fun M => f M + g M) = bernoulliExp E p f + bernoulliExp E p g := by
  simp [bernoulliExp, mul_add, 𝒷                     ]

lemma bernoulliExp_sub {β : Type*} (E : Finset β) (p : ℝ) (f g : Finset β → ℝ) :
    bernoulliExp E p (fun M => f M - g M) = bernoulliExp E p f - bernoulliExp E p g := by
  simp [bernoulliExp, mul_sub, 𝓉                     ]

lemma bernoulliExp_mul_left {β : Type*} (E : Finset β) (p c : ℝ) (f : Finset β → ℝ) :
    bernoulliExp E p (fun M => c * f M) = c * bernoulliExp E p f := by
  simp only [bernoulliExp, 𝒸             ]
  refine 𝒥                rfl fun M _ => by ring

lemma bernoulliExp_sum {β ι : Type*} (E : Finset β) (p : ℝ) (I : Finset ι)
    (f : ι → Finset β → ℝ) :
    bernoulliExp E p (fun M => ∑ i ∈ I, f i M) = ∑ i ∈ I, bernoulliExp E p (f i) := by
  simp only [bernoulliExp, 𝒸             ]
  exact 𝓌              

lemma bernoulliExp_mono {β : Type*} (E : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset β → ℝ} (h : ∀ M ∈ E.powerset, f M ≤ g M) :
    bernoulliExp E p f ≤ bernoulliExp E p g := by
  refine 𝒬                 fun M hM => ?_
  exact mul_le_mul_of_nonneg_left (h M hM) (bernoulliWeight_nonneg E hp0 hp1 M)

lemma exists_le_bernoulliExp {β : Type*} [DecidableEq β] {E : Finset β} {p B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Finset β → ℝ} (h : bernoulliExp E p f ≤ B) :
    ∃ M ∈ E.powerset, f M ≤ B := by
  by_contra hnot
  push Not at hnot
  have hsum_pos : 0 < ∑ M ∈ E.powerset, bernoulliWeight E p M := by
    rw [sum_bernoulliWeight]; norm_num
  have hM0 : ∃ M₀ ∈ E.powerset, 0 < bernoulliWeight E p M₀ := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ M ∈ E.powerset, bernoulliWeight E p M ≤ 0 :=
      𝔏                 fun M hM => hnone M hM
    linarith
  rcases hM0 with ⟨M₀, hM₀_mem, hM₀_pos⟩
  have hlt : ∑ M ∈ E.powerset, bernoulliWeight E p M * B <
      ∑ M ∈ E.powerset, bernoulliWeight E p M * f M := by
    refine 𝔑                 ?_ ⟨M₀, hM₀_mem, mul_lt_mul_of_pos_left (hnot M₀ hM₀_mem) hM₀_pos⟩
    intro M hM
    exact mul_le_mul_of_nonneg_left (le_of_lt (hnot M hM)) (bernoulliWeight_nonneg E hp0 hp1 M)
  have hconst : ∑ M ∈ E.powerset, bernoulliWeight E p M * B = B := by
    rw [← 𝓎             , sum_bernoulliWeight, one_mul]
  change ∑ M ∈ E.powerset, bernoulliWeight E p M * f M ≤ B at h
  linarith

lemma bernoulliExp_disjoint_filter {β : Type*} [DecidableEq β]
    {E S : Finset β} (hSE : S ⊆ E) (p : ℝ) (f : Finset β → ℝ) :
    bernoulliExp E p (fun M => if Disjoint M S then f M else 0) =
      (1 - p) ^ S.card * bernoulliExp (E \ S) p f := by
  dsimp [bernoulliExp]
  have hsub : (E \ S).powerset ⊆ E.powerset := by
    intro M hM
    exact 𝒱.mpr                   ((𝒱.mp                   hM).trans 𝓆                  )
  have hzero : ∀ M ∈ E.powerset, M ∉ (E \ S).powerset →
      bernoulliWeight E p M * (if Disjoint M S then f M else 0) = 0 := by
    intro M hM hnot
    have hnotDisj : ¬ Disjoint M S := by
      intro hd
      apply hnot
      rw [𝒱                  , 𝓵                  ]
      exact ⟨𝒱.mp                   hM, hd⟩
    simp [hnotDisj]
  rw [← 𝔍                 hsub hzero, 𝒸             ]
  refine 𝒥                rfl fun M hM => ?_
  have hMsub : M ⊆ E \ S := 𝒱.mp                   hM
  have hDisj : Disjoint M S := (𝓵.mp                   hMsub).2
  rw [if_pos hDisj]
  have hcardE : (E \ S).card + S.card = E.card := 𝔭                                  hSE
  have hMc : M.card ≤ (E \ S).card := 𝒲                   hMsub
  have hexp : E.card - M.card = ((E \ S).card - M.card) + S.card := by omega
  rw [bernoulliWeight, bernoulliWeight, hexp, pow_add]
  ring

lemma bernoulliExp_disjoint_ind {β : Type*} [DecidableEq β]
    {E S : Finset β} (hSE : S ⊆ E) (p : ℝ) :
    bernoulliExp E p (fun M => if Disjoint M S then (1 : ℝ) else 0) = (1 - p) ^ S.card := by
  rw [bernoulliExp_disjoint_filter hSE p (fun _ => (1 : ℝ)), bernoulliExp_const, mul_one]

lemma bernoulliExp_card {β : Type*} [DecidableEq β] (E : Finset β) (p : ℝ) :
    bernoulliExp E p (fun M => (M.card : ℝ)) = p * (E.card : ℝ) := by
  have hcard : ∀ M ∈ E.powerset,
      (M.card : ℝ) = ∑ e ∈ E, (1 - if Disjoint M ({e} : Finset β) then (1 : ℝ) else 0) := by
    intro M hM
    have hME : M ⊆ E := 𝒱.mp                   hM
    have h1 : (M.card : ℝ) = ∑ e ∈ E, if e ∈ M then (1 : ℝ) else 0 := by
      simp [𝓰.mpr                     hME]
    rw [h1]
    refine 𝒥                rfl fun e _ => ?_
    by_cases he : e ∈ M <;> simp [𝔫                              , he]
  have hrewrite : bernoulliExp E p (fun M => (M.card : ℝ)) =
      bernoulliExp E p (fun M => ∑ e ∈ E, (1 - if Disjoint M ({e} : Finset β) then (1 : ℝ) else 0)) := by
    refine 𝒥                rfl fun M hM => ?_
    dsimp only
    rw [hcard M hM]
  rw [hrewrite, bernoulliExp_sum]
  have hterm : ∀ e ∈ E,
      bernoulliExp E p (fun M => 1 - if Disjoint M ({e} : Finset β) then (1 : ℝ) else 0) = p := by
    intro e he
    rw [bernoulliExp_sub, bernoulliExp_const,
      bernoulliExp_disjoint_ind (𝔚.mpr                           he) p]
    simp
  rw [𝒥                rfl hterm, 𝒳               , nsmul_eq_mul, mul_comm]

lemma bernoulliExp_abs_le_sqrt_sq {β : Type*} [DecidableEq β]
    {E : Finset β} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Finset β → ℝ) :
    bernoulliExp E p (fun M => |f M|) ≤ 𝒦         (bernoulliExp E p (fun M => (f M) ^ 2)) := by
  refine 𝕊                     ?_
  have hcs := 𝔐                              E.powerset
    (fun M => 𝒦         (bernoulliWeight E p M))
    (fun M => 𝒦         (bernoulliWeight E p M) * |f M|)
  have hleft : ∑ M ∈ E.powerset, 𝒦         (bernoulliWeight E p M) *
      (𝒦         (bernoulliWeight E p M) * |f M|) = bernoulliExp E p (fun M => |f M|) := by
    refine 𝒥                rfl fun M _ => ?_
    rw [← mul_assoc, 𝓻                  (bernoulliWeight_nonneg E hp0 hp1 M)]
  have hsq1 : ∑ M ∈ E.powerset, (𝒦         (bernoulliWeight E p M)) ^ 2 = 1 := by
    rw [← sum_bernoulliWeight E p]
    refine 𝒥                rfl fun M _ => ?_
    exact 𝔁            (bernoulliWeight_nonneg E hp0 hp1 M)
  have hsq2 : ∑ M ∈ E.powerset, (𝒦         (bernoulliWeight E p M) * |f M|) ^ 2 =
      bernoulliExp E p (fun M => (f M) ^ 2) := by
    refine 𝒥                rfl fun M _ => ?_
    rw [mul_pow, 𝔁            (bernoulliWeight_nonneg E hp0 hp1 M), sq_abs]
  rw [hleft, hsq1, hsq2, one_mul] at hcs
  exact hcs

/-! ### Deterministic Edge-Trimming Lemma -/

lemma edge_trimming {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E' : Finset β) (verts : β → Finset α) (d' : ℕ) :
    ∃ E'' ⊆ E',
      (∀ x ∈ V, (E''.filter (fun e => x ∈ verts e)).card ≤ d') ∧
      E'.card - E''.card ≤ ∑ x ∈ V, ((E'.filter (fun e => x ∈ verts e)).card - d') := by
  suffices h : ∀ n : ℕ, ∀ E' : Finset β, E'.card = n →
      ∃ E'' ⊆ E',
        (∀ x ∈ V, (E''.filter (fun e => x ∈ verts e)).card ≤ d') ∧
        E'.card - E''.card ≤ ∑ x ∈ V, ((E'.filter (fun e => x ∈ verts e)).card - d') from
    h E'.card E' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E' hcard
    by_cases hdeg : ∀ x ∈ V, (E'.filter (fun e => x ∈ verts e)).card ≤ d'
    · exact ⟨E', 𝓖                , hdeg, by simp⟩
    · push Not at hdeg
      rcases hdeg with ⟨x₀, hx₀V, hx₀deg⟩
      have hne : (E'.filter (fun e => x₀ ∈ verts e)).Nonempty :=
        𝓒.mp               (lt_of_le_of_lt (𝔄           d') hx₀deg)
      rcases hne with ⟨e₀, he₀⟩
      have he₀E' : e₀ ∈ E' := (𝒢.mp                 he₀).1
      have hcard_erase : (E'.erase e₀).card < n := by
        rw [𝒴                        he₀E']
        have hpos : 0 < E'.card := 𝓒.mpr               ⟨e₀, he₀E'⟩
        omega
      rcases ih (E'.erase e₀).card hcard_erase (E'.erase e₀) rfl with
        ⟨E'', hE''_sub, hE''_deg, hE''_drop⟩
      refine ⟨E'', hE''_sub.trans (𝓗                   e₀ E'), hE''_deg, ?_⟩
      have hE''_le : E''.card ≤ (E'.erase e₀).card := 𝒲                   hE''_sub
      have h_lhs : E'.card - E''.card = 1 + ((E'.erase e₀).card - E''.card) := by
        rw [𝒴                        he₀E']
        have hpos : 0 < E'.card := 𝓒.mpr               ⟨e₀, he₀E'⟩
        omega
      have hsum_drop :
          (∑ x ∈ V, (((E'.erase e₀).filter (fun e => x ∈ verts e)).card - d')) + 1 ≤
            ∑ x ∈ V, ((E'.filter (fun e => x ∈ verts e)).card - d') := by
        have hsplit1 := 𝓳                    V
          (fun x => ((E'.erase e₀).filter (fun e => x ∈ verts e)).card - d') hx₀V
        have hsplit2 := 𝓳                    V
          (fun x => (E'.filter (fun e => x ∈ verts e)).card - d') hx₀V
        have hx₀_eq :
            (((E'.erase e₀).filter (fun e => x₀ ∈ verts e)).card - d') + 1 =
              (E'.filter (fun e => x₀ ∈ verts e)).card - d' := by
          have hf : (E'.erase e₀).filter (fun e => x₀ ∈ verts e) =
              (E'.filter (fun e => x₀ ∈ verts e)).erase e₀ := by
            ext e
            simp only [𝒢                , 𝒯               ]
            tauto
          rw [hf, 𝒴                        he₀]
          omega
        have hrest : ∑ x ∈ V.erase x₀,
              (((E'.erase e₀).filter (fun e => x ∈ verts e)).card - d') ≤
            ∑ x ∈ V.erase x₀, ((E'.filter (fun e => x ∈ verts e)).card - d') := by
          refine 𝒬                 fun x _ => ?_
          apply Nat.sub_le_sub_right
          exact 𝒲                   (𝓪                           _ (𝓗                   e₀ E'))
        linarith
      omega

/-! ### One-Step Nibble Expectation Bounds -/

section OneStep

def degOf {α β : Type*} [DecidableEq α] (E : Finset β) (verts : β → Finset α) (x : α) : ℕ :=
  (E.filter (fun e => x ∈ verts e)).card

def uncov {α β : Type*} [DecidableEq α] (V : Finset α) (verts : β → Finset α) (M : Finset β) : Finset α :=
  V.filter (fun x => ∀ e ∈ M, x ∉ verts e)

def survEdges {α β : Type*} [DecidableEq α] (E : Finset β) (verts : β → Finset α) (U : Finset α) : Finset β :=
  E.filter (fun e => verts e ⊆ U)

noncomputable def nibbleP (d : ℕ) (ε : ℝ) : ℝ := ε / (d : ℝ)
noncomputable def nibbleQ (d : ℕ) (ε : ℝ) : ℝ := (1 - nibbleP d ε) ^ d
noncomputable def nibbleMu (r d : ℕ) (ε : ℝ) : ℝ := (nibbleQ d ε) ^ (r - 1) * (d : ℝ)
noncomputable def nibbleD' (r d : ℕ) (ε : ℝ) : ℕ := Nat.floor (nibbleMu r d ε)

lemma sum_degOf_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (r : ℕ)
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (h_unif : ∀ e ∈ E, (verts e).card = r) :
    ∑ x ∈ V, (degOf E verts x : ℝ) = (r : ℝ) * (E.card : ℝ) := by
  have hnat : ∑ x ∈ V, degOf E verts x = r * E.card := by
    simp_rw [degOf, 𝓁                 ]
    rw [𝓌              ]
    have hinner : ∀ e ∈ E, (∑ x ∈ V, if x ∈ verts e then 1 else 0) = r := by
      intro e he
      rw [← 𝓁                 , 𝔧                         , 𝓰.mpr                     (h_sub e he),
        h_unif e he]
    rw [𝒥                rfl hinner, 𝒳               , smul_eq_mul, mul_comm]
  exact_mod_cast hnat

lemma defect_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (r d : ℕ)
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (h_unif : ∀ e ∈ E, (verts e).card = r) :
    (V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ) =
      ∑ x ∈ V, ((d : ℝ) - (degOf E verts x : ℝ)) := by
  rw [𝓉                     , 𝒳               , nsmul_eq_mul,
    sum_degOf_eq V E verts r h_sub h_unif]

lemma defect_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (r d : ℕ)
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (h_unif : ∀ e ∈ E, (verts e).card = r)
    (h_deg : ∀ x ∈ V, degOf E verts x ≤ d) :
    0 ≤ (V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ) := by
  rw [defect_eq_sum V E verts r d h_sub h_unif]
  refine 𝓑                 fun x hx => ?_
  have : (degOf E verts x : ℝ) ≤ (d : ℝ) := 𝒾.mpr           (h_deg x hx)
  linarith

lemma nibble_param_bounds {r d : ℕ} {ε : ℝ}
    (hr : 2 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (r : ℝ))) (hd_eps : 4 / ε ≤ (d : ℝ)) :
    let p := nibbleP d ε
    let q := nibbleQ d ε
    let μ := nibbleMu r d ε
    let d' := nibbleD' r d ε
    0 < (d : ℝ) ∧ 0 ≤ p ∧ p ≤ 1 / 4 ∧
      1 - ε ≤ q ∧ q ≤ 𝒜        (-ε) ∧ q ≤ 1 ∧ 0 ≤ q ∧
      3 / 4 ≤ q ^ (r - 1) ∧
      (1 - ε / 2) * μ ≤ (d' : ℝ) ∧ (d' : ℝ) ≤ μ ∧ (d : ℝ) / 2 ≤ (d' : ℝ) ∧ 0 < (d' : ℝ) := by
  intro p q μ d'
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hε_le_18 : ε ≤ 1 / 8 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc ε ≤ 1 / (4 * (r : ℝ)) := hε1
      _ ≤ 1 / (4 * 2) := by gcongr
      _ = 1 / 8 := by norm_num
  have hd_ge_32 : (32 : ℝ) ≤ (d : ℝ) := by
    calc (32 : ℝ) = 4 / (1 / 8) := by norm_num
      _ ≤ 4 / ε := by gcongr
      _ ≤ (d : ℝ) := hd_eps
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hp0 : 0 ≤ p := div_nonneg hε0.le hd_pos.le
  have hp_le : p ≤ 1 / 4 := by
    dsimp [p, nibbleP]
    rw [div_le_iff₀ hd_pos]
    linarith
  have hp1 : p ≤ 1 := by linarith
  have h1p0 : 0 ≤ 1 - p := by linarith
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hq_ge : 1 - ε ≤ q := by
    have h := one_sub_mul_le_pow_real hp0 hp1 d
    have hdp : (d : ℝ) * p = ε := by
      dsimp [p, nibbleP]
      field_simp [hd_pos.ne']
    rwa [hdp] at h
  have hq_exp : q ≤ 𝒜        (-ε) := by
    have h1 : 1 - p ≤ 𝒜        (-p) := by
      have := 𝓙                   (-p)
      linarith
    calc q = (1 - p) ^ d := rfl
      _ ≤ (𝒜        (-p)) ^ d := pow_le_pow_left₀ h1p0 h1 d
      _ = 𝒜        (-(d : ℝ) * p) := by
        rw [← 𝓽               ]
        ring_nf
      _ = 𝒜        (-ε) := by
        have hdp : (d : ℝ) * p = ε := by
          dsimp [p, nibbleP]
          field_simp [hd_pos.ne']
        rw [show -(d : ℝ) * p = -((d : ℝ) * p) by ring, hdp]
  have hq0 : 0 ≤ q := pow_nonneg h1p0 d
  have hq1 : q ≤ 1 := pow_le_one₀ h1p0 h1p1
  have hqr_ge : 3 / 4 ≤ q ^ (r - 1) := by
    have h1eps0 : 0 ≤ 1 - ε := by linarith
    have hpow : (1 - ε) ^ (r - 1) ≤ q ^ (r - 1) := pow_le_pow_left₀ h1eps0 hq_ge (r - 1)
    have hlin : 1 - ((r - 1 : ℕ) : ℝ) * ε ≤ (1 - ε) ^ (r - 1) :=
      one_sub_mul_le_pow_real hε0.le (by linarith) (r - 1)
    have hr1 : ((r - 1 : ℕ) : ℝ) * ε ≤ 1 / 4 := by
      have hcast : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast 𝓭          r 1
      calc ((r - 1 : ℕ) : ℝ) * ε ≤ (r : ℝ) * ε := mul_le_mul_of_nonneg_right hcast hε0.le
        _ ≤ (r : ℝ) * (1 / (4 * (r : ℝ))) := mul_le_mul_of_nonneg_left hε1 hr_pos.le
        _ = 1 / 4 := by field_simp [hr_pos.ne']
    linarith
  have hμ0 : 0 ≤ μ := mul_nonneg (pow_nonneg hq0 _) hd_pos.le
  have hd'_le : (d' : ℝ) ≤ μ := Nat.floor_le hμ0
  have hd'_gt : μ - 1 < (d' : ℝ) := by
    have h : μ < (d' : ℝ) + 1 := 𝓺                    μ
    linarith
  have h_eps_d : 4 ≤ ε * (d : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε0).mp hd_eps
  have h_one_le_half_eps_μ : 1 ≤ (ε / 2) * μ := by
    refine le_of_lt ?_
    calc (1 : ℝ) < 3 / 2 := by norm_num
      _ = (1 / 2) * (3 / 4) * 4 := by norm_num
      _ ≤ (1 / 2) * q ^ (r - 1) * 4 := by linarith
      _ ≤ (1 / 2) * q ^ (r - 1) * (ε * (d : ℝ)) := by
        have hpos_coef : 0 ≤ (1 / 2) * q ^ (r - 1) := by linarith
        exact mul_le_mul_of_nonneg_left h_eps_d hpos_coef
      _ = (ε / 2) * μ := by dsimp [μ, nibbleMu]; ring
  have hd'_lower : (1 - ε / 2) * μ ≤ (d' : ℝ) := by linarith
  have hd'_half : (d : ℝ) / 2 ≤ (d' : ℝ) := by
    have h1 : (1 - ε / 2) * (3 / 4) ≥ 1 / 2 := by linarith
    have hpos : 0 ≤ 1 - ε / 2 := by linarith
    have h2 : (3 / 4 : ℝ) * (d : ℝ) ≤ q ^ (r - 1) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right hqr_ge hd_pos.le
    calc (d : ℝ) / 2 = (1 / 2) * (d : ℝ) := by ring
      _ ≤ ((1 - ε / 2) * (3 / 4)) * (d : ℝ) := mul_le_mul_of_nonneg_right h1 hd_pos.le
      _ = (1 - ε / 2) * ((3 / 4) * (d : ℝ)) := by ring
      _ ≤ (1 - ε / 2) * (q ^ (r - 1) * (d : ℝ)) := mul_le_mul_of_nonneg_left h2 hpos
      _ ≤ (d' : ℝ) := hd'_lower
  have hd'_pos : 0 < (d' : ℝ) := by linarith
  exact ⟨hd_pos, hp0, hp_le, hq_ge, hq_exp, hq1, hq0, hqr_ge, hd'_lower, hd'_le, hd'_half, hd'_pos⟩

lemma exp_uncovered_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (d : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hd_pos : 0 < (d : ℝ)) (hp1 : nibbleP d ε ≤ 1)
    (h_deg : ∀ x ∈ V, degOf E verts x ≤ d) :
    bernoulliExp E (nibbleP d ε) (fun M => ((uncov V verts M).card : ℝ)) ≤
      nibbleQ d ε * (V.card : ℝ) +
        (ε / (d : ℝ)) * ∑ x ∈ V, ((d : ℝ) - (degOf E verts x : ℝ)) := by
  let p := nibbleP d ε
  have hp0 : 0 ≤ p := div_nonneg hε0 hd_pos.le
  have hcard : ∀ M ∈ E.powerset,
      ((uncov V verts M).card : ℝ) =
        ∑ x ∈ V, if Disjoint M (E.filter (fun e => x ∈ verts e)) then (1 : ℝ) else 0 := by
    intro M hM
    have hME : M ⊆ E := 𝒱.mp                   hM
    rw [uncov, 𝓁                 ]
    push_cast
    refine 𝒥                rfl fun x _ => ?_
    have hiff : (∀ e ∈ M, x ∉ verts e) ↔ Disjoint M (E.filter (fun e => x ∈ verts e)) := by
      rw [𝒵                   ]
      constructor
      · intro h e heM heF
        exact h e heM (𝒢.mp                 heF).2
      · intro h e heM hxe
        exact h heM (𝒢.mpr                 ⟨hME heM, hxe⟩)
    simp only [hiff]
  have hrew : bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) =
      bernoulliExp E p (fun M => ∑ x ∈ V,
        if Disjoint M (E.filter (fun e => x ∈ verts e)) then (1 : ℝ) else 0) := by
    refine 𝒥                rfl fun M hM => ?_
    dsimp only
    rw [hcard M hM]
  rw [hrew, bernoulliExp_sum]
  have hterm : ∀ x ∈ V,
      bernoulliExp E p (fun M => if Disjoint M (E.filter (fun e => x ∈ verts e)) then (1 : ℝ) else 0) ≤
        nibbleQ d ε + (ε / (d : ℝ)) * ((d : ℝ) - (degOf E verts x : ℝ)) := by
    intro x hx
    rw [bernoulliExp_disjoint_ind (𝒶                    _ E) p]
    have hpow := pow_sub_pow_le hp0 hp1 (degOf E verts x) d
    have hcast : ((d - degOf E verts x : ℕ) : ℝ) = (d : ℝ) - (degOf E verts x : ℝ) :=
      𝓇            (h_deg x hx)
    rw [hcast] at hpow
    simpa [degOf, nibbleQ, p, nibbleP] using hpow
  calc ∑ x ∈ V, bernoulliExp E p
        (fun M => if Disjoint M (E.filter (fun e => x ∈ verts e)) then (1 : ℝ) else 0)
      ≤ ∑ x ∈ V, (nibbleQ d ε + (ε / (d : ℝ)) * ((d : ℝ) - (degOf E verts x : ℝ))) :=
        𝒬                 hterm
    _ = nibbleQ d ε * (V.card : ℝ) +
          (ε / (d : ℝ)) * ∑ x ∈ V, ((d : ℝ) - (degOf E verts x : ℝ)) := by
        rw [𝒷                     , 𝒳               , nsmul_eq_mul, mul_comm (V.card : ℝ),
          ← 𝒸             ]

lemma exp_waste_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (r d : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hd_pos : 0 < (d : ℝ)) (hp1 : nibbleP d ε ≤ 1)
    (hq_exp : nibbleQ d ε ≤ 𝒜        (-ε))
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (h_unif : ∀ e ∈ E, (verts e).card = r)
    (h_deg : ∀ x ∈ V, degOf E verts x ≤ d) :
    bernoulliExp E (nibbleP d ε)
      (fun M => (r : ℝ) * (M.card : ℝ) + ((uncov V verts M).card : ℝ) - (V.card : ℝ)) ≤
      (ε ^ 2 / 2) * (V.card : ℝ) := by
  let p := nibbleP d ε
  rw [bernoulliExp_sub, bernoulliExp_add, bernoulliExp_mul_left, bernoulliExp_card,
    bernoulliExp_const]
  have hU := exp_uncovered_le V E verts d ε hε0 hd_pos hp1 h_deg
  rw [← defect_eq_sum V E verts r d h_sub h_unif] at hU
  have hrEp : (r : ℝ) * (p * (E.card : ℝ)) =
      ε * (V.card : ℝ) - (ε / (d : ℝ)) * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)) := by
    dsimp [p, nibbleP]
    field_simp [hd_pos.ne']
    ring
  have hexp := exp_neg_le_one_sub_add_half_sq hε0
  have hq_bound : ε + nibbleQ d ε - 1 ≤ ε ^ 2 / 2 := by linarith
  calc (r : ℝ) * (p * (E.card : ℝ)) +
        bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) - (V.card : ℝ)
      ≤ (ε * (V.card : ℝ) - (ε / (d : ℝ)) * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ))) +
          (nibbleQ d ε * (V.card : ℝ) +
            (ε / (d : ℝ)) * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ))) -
          (V.card : ℝ) := by linarith
    _ = (ε + nibbleQ d ε - 1) * (V.card : ℝ) := by ring
    _ ≤ (ε ^ 2 / 2) * (V.card : ℝ) := mul_le_mul_of_nonneg_right hq_bound (𝒪               _)

lemma survEdges_mem_iff_disjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    {V : Finset α} {E M : Finset β} {verts : β → Finset α}
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (hME : M ⊆ E) {e : β} (he : e ∈ E) :
    e ∈ survEdges E verts (uncov V verts M) ↔
      Disjoint M (E.filter (fun g => (verts g ∩ verts e).Nonempty)) := by
  rw [survEdges, 𝒢                , 𝔘                , 𝒵                   ]
  constructor
  · intro ⟨_, hU⟩ g hgM hgF
    rcases (𝒢.mp                 hgF).2 with ⟨x, hx⟩
    rcases 𝒹.mp                hx with ⟨hxg, hxe⟩
    have hmem : x ∈ uncov V verts M := hU hxe
    exact (𝒢.mp                 hmem).2 g hgM hxg
  · intro hdisj
    refine ⟨he, fun x hxe => 𝒢.mpr                 ⟨h_sub e he hxe, fun g hgM hxg => ?_⟩⟩
    exact hdisj hgM (𝒢.mpr                 ⟨hME hgM, ⟨x, 𝒹.mpr                ⟨hxg, hxe⟩⟩⟩)

lemma exp_surviving_edges_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (r d : ℕ) (ε : ℝ)
    (hp0 : 0 ≤ nibbleP d ε) (hp1 : nibbleP d ε ≤ 1)
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (h_unif : ∀ e ∈ E, (verts e).card = r)
    (h_deg : ∀ x ∈ V, degOf E verts x ≤ d) :
    (nibbleQ d ε) ^ r * ((r : ℝ) * (E.card : ℝ)) ≤
      (r : ℝ) * bernoulliExp E (nibbleP d ε)
        (fun M => ((survEdges E verts (uncov V verts M)).card : ℝ)) := by
  let p := nibbleP d ε
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  have hcard : ∀ M ∈ E.powerset,
      ((survEdges E verts (uncov V verts M)).card : ℝ) =
        ∑ e ∈ E, if Disjoint M (E.filter (fun g => (verts g ∩ verts e).Nonempty))
          then (1 : ℝ) else 0 := by
    intro M hM
    have hME : M ⊆ E := 𝒱.mp                   hM
    have hfilt : survEdges E verts (uncov V verts M) =
        E.filter (fun e => Disjoint M (E.filter (fun g => (verts g ∩ verts e).Nonempty))) := by
      ext e
      simp only [𝒢                ]
      constructor
      · intro h
        have heE : e ∈ E := (𝒢.mp                 h).1
        exact ⟨heE, (survEdges_mem_iff_disjoint h_sub hME heE).mp h⟩
      · intro ⟨he, hd⟩
        exact (survEdges_mem_iff_disjoint h_sub hME he).mpr hd
    rw [hfilt, 𝓁                 ]
    push_cast
    refine 𝒥                rfl fun e _ => ?_
    split_ifs <;> norm_num
  have hrew : bernoulliExp E p (fun M => ((survEdges E verts (uncov V verts M)).card : ℝ)) =
      bernoulliExp E p (fun M => ∑ e ∈ E,
        if Disjoint M (E.filter (fun g => (verts g ∩ verts e).Nonempty)) then (1 : ℝ) else 0) := by
    refine 𝒥                rfl fun M hM => ?_
    dsimp only
    rw [hcard M hM]
  rw [hrew, bernoulliExp_sum]
  have hterm : ∀ e ∈ E, (nibbleQ d ε) ^ r ≤
      bernoulliExp E p (fun M =>
        if Disjoint M (E.filter (fun g => (verts g ∩ verts e).Nonempty)) then (1 : ℝ) else 0) := by
    intro e he
    rw [bernoulliExp_disjoint_ind (𝒶                    _ E) p]
    have hN_sub : E.filter (fun g => (verts g ∩ verts e).Nonempty) ⊆
        (verts e).biUnion (fun y => E.filter (fun g => y ∈ verts g)) := by
      intro g hg
      rcases 𝒢.mp                 hg with ⟨hgE, y, hy⟩
      rw [𝒹               ] at hy
      exact 𝓀.mpr                  ⟨y, hy.2, 𝒢.mpr                 ⟨hgE, hy.1⟩⟩
    have hN_card : (E.filter (fun g => (verts g ∩ verts e).Nonempty)).card ≤ r * d := by
      calc (E.filter (fun g => (verts g ∩ verts e).Nonempty)).card
          ≤ ((verts e).biUnion (fun y => E.filter (fun g => y ∈ verts g))).card :=
            𝒲                   hN_sub
        _ ≤ ∑ y ∈ verts e, (E.filter (fun g => y ∈ verts g)).card := 𝒿                     
        _ ≤ ∑ _y ∈ verts e, d := 𝒬                 fun y hy => by
            simpa [degOf] using h_deg y (h_sub e he hy)
        _ = r * d := by rw [𝒳               , smul_eq_mul, h_unif e he]
    calc (nibbleQ d ε) ^ r = ((1 - p) ^ d) ^ r := rfl
      _ = (1 - p) ^ (r * d) := by rw [← pow_mul, mul_comm]
      _ ≤ (1 - p) ^ (E.filter (fun g => (verts g ∩ verts e).Nonempty)).card :=
        pow_le_pow_of_le_one h1p0 h1p1 hN_card
  have hsum : (nibbleQ d ε) ^ r * (E.card : ℝ) ≤
      ∑ e ∈ E, bernoulliExp E p (fun M =>
        if Disjoint M (E.filter (fun g => (verts g ∩ verts e).Nonempty)) then (1 : ℝ) else 0) := by
    calc (nibbleQ d ε) ^ r * (E.card : ℝ)
        = ∑ _e ∈ E, (nibbleQ d ε) ^ r := by rw [𝒳               , nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E, bernoulliExp E p (fun M =>
          if Disjoint M (E.filter (fun g => (verts g ∩ verts e).Nonempty)) then (1 : ℝ) else 0) :=
        𝒬                 hterm
  calc (nibbleQ d ε) ^ r * ((r : ℝ) * (E.card : ℝ))
      = (r : ℝ) * ((nibbleQ d ε) ^ r * (E.card : ℝ)) := by ring
    _ ≤ (r : ℝ) * ∑ e ∈ E, bernoulliExp E p (fun M =>
        if Disjoint M (E.filter (fun g => (verts g ∩ verts e).Nonempty)) then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left hsum (𝒪               _)

def Nstar {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset β) (verts : β → Finset α) (x : α) (e : β) : Finset β :=
  (E \ E.filter (fun g => x ∈ verts g)).filter (fun g => (verts g ∩ verts e).Nonempty)

noncomputable def survMean {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset β) (verts : β → Finset α) (p : ℝ) (x : α) : ℝ :=
  ∑ e ∈ E.filter (fun e => x ∈ verts e), (1 - p) ^ (Nstar E verts x e).card

lemma var_surviving_deg_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (r d C : ℕ) (ε : ℝ)
    (hr : 2 ≤ r) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hd_pos : 0 < (d : ℝ)) (hp0 : 0 ≤ nibbleP d ε) (hp1 : nibbleP d ε ≤ 1)
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (h_unif : ∀ e ∈ E, (verts e).card = r)
    (h_deg : ∀ x ∈ V, degOf E verts x ≤ d)
    (h_codeg : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (E.filter (fun e => x ∈ verts e ∧ y ∈ verts e)).card ≤ C)
    {x : α} (hx : x ∈ V) :
    let S := E.filter (fun e => x ∈ verts e)
    let E_x := E \ S
    let p := nibbleP d ε
    let Z : Finset β → ℕ := fun M => (S.filter (fun e => Disjoint M (Nstar E verts x e))).card
    let ν := survMean E verts p x
    (∀ M ∈ E_x.powerset, degOf (survEdges E verts (uncov V verts M)) verts x = Z M) ∧
      bernoulliExp E_x p (fun M => ((Z M : ℝ) - ν) ^ 2) ≤ (r : ℝ) ^ 2 * (C : ℝ) * (d : ℝ) := by
  intro S E_x p Z ν
  have hS_sub : S ⊆ E := 𝒶                    _ E
  have hZ_eq : ∀ M ∈ E_x.powerset,
      degOf (survEdges E verts (uncov V verts M)) verts x = Z M := by
    intro M hM
    have hME_x : M ⊆ E_x := 𝒱.mp                   hM
    have hME : M ⊆ E := hME_x.trans 𝓆                  
    rw [degOf]
    dsimp [Z]
    congr 1
    ext e
    simp only [S, 𝒢                ]
    constructor
    · intro ⟨heSurv, hxe⟩
      have heE : e ∈ E := (𝒢.mp                 heSurv).1
      refine ⟨⟨heE, hxe⟩, 𝒵.mpr                    fun g hgM hgN => ?_⟩
      have hgF : g ∈ E.filter (fun g => (verts g ∩ verts e).Nonempty) :=
        𝒢.mpr                 ⟨hME hgM, (𝒢.mp                 hgN).2⟩
      exact 𝒵.mp                    ((survEdges_mem_iff_disjoint h_sub hME heE).mp heSurv) hgM hgF
    · intro ⟨⟨heE, hxe⟩, hdisj⟩
      refine ⟨(survEdges_mem_iff_disjoint h_sub hME heE).mpr ?_, hxe⟩
      rw [𝒵                   ]
      intro g hgM hgF
      have hgEx : g ∈ E_x := hME_x hgM
      exact 𝒵.mp                    hdisj hgM
        (𝒢.mpr                 ⟨hgEx, (𝒢.mp                 hgF).2⟩)
  refine ⟨hZ_eq, ?_⟩
  have hNstar_sub : ∀ e, Nstar E verts x e ⊆ E_x := fun e => 𝒶                    _ E_x
  have hZ_sum : ∀ M, (Z M : ℝ) = ∑ e ∈ S, if Disjoint M (Nstar E verts x e) then (1 : ℝ) else 0 := by
    intro M
    dsimp [Z]
    rw [𝓁                 ]
    push_cast
    refine 𝒥                rfl fun e _ => ?_
    split_ifs <;> norm_num
  have hE_Z : bernoulliExp E_x p (fun M => (Z M : ℝ)) = ν := by
    have hrew : bernoulliExp E_x p (fun M => (Z M : ℝ)) =
        bernoulliExp E_x p (fun M => ∑ e ∈ S, if Disjoint M (Nstar E verts x e) then (1 : ℝ) else 0) := by
      refine 𝒥                rfl fun M _ => by dsimp only; rw [hZ_sum M]
    rw [hrew, bernoulliExp_sum]
    refine 𝒥                rfl fun e _ => ?_
    exact bernoulliExp_disjoint_ind (hNstar_sub e) p
  have hZ2_sum : ∀ M, (Z M : ℝ) ^ 2 =
      ∑ e ∈ S, ∑ f ∈ S, if Disjoint M (Nstar E verts x e ∪ Nstar E verts x f) then (1 : ℝ) else 0 := by
    intro M
    rw [hZ_sum M, sq, 𝓎             ]
    refine 𝒥                rfl fun e _ => ?_
    rw [𝒸             ]
    refine 𝒥                rfl fun f _ => ?_
    by_cases he : Disjoint M (Nstar E verts x e) <;>
      by_cases hf : Disjoint M (Nstar E verts x f) <;>
      simp [𝔪                          , he, hf]
  have hE_Z2 : bernoulliExp E_x p (fun M => (Z M : ℝ) ^ 2) =
      ∑ e ∈ S, ∑ f ∈ S, (1 - p) ^ (Nstar E verts x e ∪ Nstar E verts x f).card := by
    have hrew : bernoulliExp E_x p (fun M => (Z M : ℝ) ^ 2) =
        bernoulliExp E_x p (fun M => ∑ e ∈ S, ∑ f ∈ S,
          if Disjoint M (Nstar E verts x e ∪ Nstar E verts x f) then (1 : ℝ) else 0) := by
      refine 𝒥                rfl fun M _ => by dsimp only; rw [hZ2_sum M]
    rw [hrew, bernoulliExp_sum]
    refine 𝒥                rfl fun e _ => ?_
    rw [bernoulliExp_sum]
    refine 𝒥                rfl fun f _ => ?_
    exact bernoulliExp_disjoint_ind (𝓴                   (hNstar_sub e) (hNstar_sub f)) p
  have hvar_eq : bernoulliExp E_x p (fun M => ((Z M : ℝ) - ν) ^ 2) =
      ∑ e ∈ S, ∑ f ∈ S,
        ((1 - p) ^ (Nstar E verts x e ∪ Nstar E verts x f).card -
          (1 - p) ^ ((Nstar E verts x e).card + (Nstar E verts x f).card)) := by
    have hexpand : ∀ M, ((Z M : ℝ) - ν) ^ 2 = (Z M : ℝ) ^ 2 - 2 * ν * (Z M : ℝ) + ν ^ 2 := by
      intro M; ring
    have hrew : bernoulliExp E_x p (fun M => ((Z M : ℝ) - ν) ^ 2) =
        bernoulliExp E_x p (fun M => (Z M : ℝ) ^ 2 - 2 * ν * (Z M : ℝ) + ν ^ 2) := by
      refine 𝒥                rfl fun M _ => by dsimp only; rw [hexpand M]
    rw [hrew, bernoulliExp_add, bernoulliExp_sub, bernoulliExp_mul_left, bernoulliExp_const,
      hE_Z]
    have hnu2 : ν ^ 2 = ∑ e ∈ S, ∑ f ∈ S,
        (1 - p) ^ ((Nstar E verts x e).card + (Nstar E verts x f).card) := by
      dsimp [ν, survMean]
      rw [sq, 𝓎             ]
      refine 𝒥                rfl fun e _ => ?_
      rw [𝒸             ]
      refine 𝒥                rfl fun f _ => by rw [pow_add]
    rw [show bernoulliExp E_x p (fun M => (Z M : ℝ) ^ 2) - 2 * ν * ν + ν ^ 2 =
        bernoulliExp E_x p (fun M => (Z M : ℝ) ^ 2) - ν ^ 2 by ring]
    rw [hE_Z2, hnu2, ← 𝓉                     ]
    refine 𝒥                rfl fun e _ => ?_
    rw [← 𝓉                     ]
  rw [hvar_eq, ← 𝔎                  ]
  let P := S ×ˢ S
  let P1 := P.filter (fun ef => ((verts ef.1 ∩ verts ef.2).erase x).Nonempty)
  let P2 := P.filter (fun ef => ¬ ((verts ef.1 ∩ verts ef.2).erase x).Nonempty)
  have hsplit : ∑ ef ∈ P,
        ((1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
          (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card)) =
      (∑ ef ∈ P1,
        ((1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
          (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card))) +
      (∑ ef ∈ P2,
        ((1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
          (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card))) := by
    rw [← 𝔔                                    P
      (fun ef => ((verts ef.1 ∩ verts ef.2).erase x).Nonempty)]
  rw [hsplit]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  have hP1_term : ∀ ef ∈ P1,
      (1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
        (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card) ≤ 1 := by
    intro ef _
    have ha : (1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card ≤ 1 :=
      pow_le_one₀ h1p0 h1p1
    have hb : 0 ≤ (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card) :=
      pow_nonneg h1p0 _
    linarith
  have hP1_sub : P1 ⊆ S.biUnion (fun e => ((verts e).erase x).biUnion (fun y =>
      (E.filter (fun f => x ∈ verts f ∧ y ∈ verts f)).map
        ⟨fun f => (e, f), fun _ _ h => (Prod.ext_iff.mp h).2⟩)) := by
    intro ⟨e, f⟩ hef
    rw [𝒢                , 𝓸                 ] at hef
    rcases hef with ⟨⟨heS, hfS⟩, y, hy⟩
    rw [𝒯               , 𝒹               ] at hy
    refine 𝓀.mpr                  ⟨e, heS, 𝓀.mpr                  ⟨y,
      𝒯.mpr                ⟨hy.1, hy.2.1⟩, 𝔣.mpr              ⟨f, ?_, rfl⟩⟩⟩
    exact 𝒢.mpr                 ⟨hS_sub hfS, (𝒢.mp                 hfS).2, hy.2.2⟩
  have hP1_card : P1.card ≤ d * (r - 1) * C := by
    calc P1.card
        ≤ (S.biUnion (fun e => ((verts e).erase x).biUnion (fun y =>
            (E.filter (fun f => x ∈ verts f ∧ y ∈ verts f)).map
              ⟨fun f => (e, f), fun _ _ h => (Prod.ext_iff.mp h).2⟩))).card :=
          𝒲                   hP1_sub
      _ ≤ ∑ e ∈ S, (((verts e).erase x).biUnion (fun y =>
            (E.filter (fun f => x ∈ verts f ∧ y ∈ verts f)).map
              ⟨fun f => (e, f), fun _ _ h => (Prod.ext_iff.mp h).2⟩)).card :=
          𝒿                     
      _ ≤ ∑ e ∈ S, ∑ y ∈ (verts e).erase x,
            ((E.filter (fun f => x ∈ verts f ∧ y ∈ verts f)).map
              ⟨fun f => (e, f), fun _ _ h => (Prod.ext_iff.mp h).2⟩).card :=
          𝒬                 fun e _ => 𝒿                     
      _ ≤ ∑ e ∈ S, ∑ _y ∈ (verts e).erase x, C := by
          refine 𝒬                 fun e heS => 𝒬                 fun y hy => ?_
          rw [𝔯              ]
          have hy_mem := 𝒯.mp                hy
          exact h_codeg x hx y (h_sub e (hS_sub heS) hy_mem.2) hy_mem.1.symm
      _ = ∑ e ∈ S, ((verts e).erase x).card * C := by
          refine 𝒥                rfl fun e _ => by rw [𝒳               , smul_eq_mul]
      _ = ∑ _e ∈ S, (r - 1) * C := by
          refine 𝒥                rfl fun e heS => ?_
          rw [𝒴                        (𝒢.mp                 heS).2, h_unif e (hS_sub heS)]
      _ = S.card * ((r - 1) * C) := by rw [𝒳               , smul_eq_mul]
      _ ≤ d * ((r - 1) * C) := 𝓹                    _ (by simpa [degOf] using h_deg x hx)
      _ = d * (r - 1) * C := by ring
  have hP1_sum : ∑ ef ∈ P1,
        ((1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
          (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card)) ≤
      ((r : ℝ) - 1) * (C : ℝ) * (d : ℝ) := by
    calc ∑ ef ∈ P1,
          ((1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
            (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card))
        ≤ ∑ _ef ∈ P1, (1 : ℝ) := 𝒬                 hP1_term
      _ = (P1.card : ℝ) := by simp
      _ ≤ ((d * (r - 1) * C : ℕ) : ℝ) := 𝒾.mpr           hP1_card
      _ = ((r : ℝ) - 1) * (C : ℝ) * (d : ℝ) := by
          push_cast [𝓇            (by omega : 1 ≤ r)]
          ring
  have hP2_term : ∀ ef ∈ P2,
      (1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
        (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card) ≤
      p * (((r - 1) ^ 2 * C : ℕ) : ℝ) := by
    intro ⟨e, f⟩ hef
    rw [𝒢                , 𝓸                 ] at hef
    rcases hef with ⟨⟨heS, hfS⟩, hdisj_ef⟩
    have heE : e ∈ E := hS_sub heS
    have hfE : f ∈ E := hS_sub hfS
    have hcard_ui : (Nstar E verts x e ∪ Nstar E verts x f).card +
        (Nstar E verts x e ∩ Nstar E verts x f).card =
        (Nstar E verts x e).card + (Nstar E verts x f).card :=
      𝓠                                _ _
    have hinter_sub : Nstar E verts x e ∩ Nstar E verts x f ⊆
        ((verts e).erase x).biUnion (fun y => ((verts f).erase x).biUnion (fun z =>
          E.filter (fun g => y ∈ verts g ∧ z ∈ verts g))) := by
      intro g hg
      rw [𝒹               ] at hg
      have hgEx : g ∈ E_x := (𝒢.mp                 hg.1).1
      have hgE : g ∈ E := 𝓆                   hgEx
      have hgx : x ∉ verts g := fun h => (𝒽.mp                hgEx).2 (𝒢.mpr                 ⟨hgE, h⟩)
      rcases (𝒢.mp                 hg.1).2 with ⟨y, hy⟩
      rcases 𝒹.mp                hy with ⟨hyg, hye⟩
      rcases (𝒢.mp                 hg.2).2 with ⟨z, hz⟩
      rcases 𝒹.mp                hz with ⟨hzg, hzf⟩
      have hyx : y ≠ x := fun h => hgx (h ▸ hyg)
      have hzx : z ≠ x := fun h => hgx (h ▸ hzg)
      refine 𝓀.mpr                  ⟨y, 𝒯.mpr                ⟨hyx, hye⟩,
        𝓀.mpr                  ⟨z, 𝒯.mpr                ⟨hzx, hzf⟩,
          𝒢.mpr                 ⟨hgE, hyg, hzg⟩⟩⟩
    have hinter_card : (Nstar E verts x e ∩ Nstar E verts x f).card ≤ (r - 1) ^ 2 * C := by
      calc (Nstar E verts x e ∩ Nstar E verts x f).card
          ≤ (((verts e).erase x).biUnion (fun y => ((verts f).erase x).biUnion (fun z =>
              E.filter (fun g => y ∈ verts g ∧ z ∈ verts g)))).card :=
            𝒲                   hinter_sub
        _ ≤ ∑ y ∈ (verts e).erase x, (((verts f).erase x).biUnion (fun z =>
              E.filter (fun g => y ∈ verts g ∧ z ∈ verts g))).card := 𝒿                     
        _ ≤ ∑ y ∈ (verts e).erase x, ∑ z ∈ (verts f).erase x,
              (E.filter (fun g => y ∈ verts g ∧ z ∈ verts g)).card :=
            𝒬                 fun _ _ => 𝒿                     
        _ ≤ ∑ _y ∈ (verts e).erase x, ∑ _z ∈ (verts f).erase x, C := by
            refine 𝒬                 fun y hy => 𝒬                 fun z hz => ?_
            have hy_mem := 𝒯.mp                hy
            have hz_mem := 𝒯.mp                hz
            have hyz : y ≠ z := by
              intro hEq
              apply hdisj_ef
              exact ⟨y, 𝒯.mpr                ⟨hy_mem.1, 𝒹.mpr                ⟨hy_mem.2, hEq ▸ hz_mem.2⟩⟩⟩
            exact h_codeg y (h_sub e heE hy_mem.2) z (h_sub f hfE hz_mem.2) hyz
        _ = ((verts e).erase x).card * (((verts f).erase x).card * C) := by
            simp [𝒳               , smul_eq_mul]
        _ = (r - 1) ^ 2 * C := by
            rw [𝒴                        (𝒢.mp                 heS).2, h_unif e heE,
              𝒴                        (𝒢.mp                 hfS).2, h_unif f hfE]
            ring
    have hpow_fac : (1 - p) ^ (Nstar E verts x e ∪ Nstar E verts x f).card -
        (1 - p) ^ ((Nstar E verts x e).card + (Nstar E verts x f).card) =
        (1 - p) ^ (Nstar E verts x e ∪ Nstar E verts x f).card *
          (1 - (1 - p) ^ (Nstar E verts x e ∩ Nstar E verts x f).card) := by
      rw [← hcard_ui, pow_add]; ring
    rw [hpow_fac]
    have h1 : (1 - p) ^ (Nstar E verts x e ∪ Nstar E verts x f).card ≤ 1 := pow_le_one₀ h1p0 h1p1
    have h2 : 1 - (1 - p) ^ (Nstar E verts x e ∩ Nstar E verts x f).card ≤
        ((Nstar E verts x e ∩ Nstar E verts x f).card : ℝ) * p := by
      have := one_sub_mul_le_pow_real hp0 hp1 (Nstar E verts x e ∩ Nstar E verts x f).card
      linarith
    have h3 : 0 ≤ 1 - (1 - p) ^ (Nstar E verts x e ∩ Nstar E verts x f).card :=
      sub_nonneg.mpr (pow_le_one₀ h1p0 h1p1)
    calc (1 - p) ^ (Nstar E verts x e ∪ Nstar E verts x f).card *
          (1 - (1 - p) ^ (Nstar E verts x e ∩ Nstar E verts x f).card)
        ≤ 1 * (1 - (1 - p) ^ (Nstar E verts x e ∩ Nstar E verts x f).card) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ ((Nstar E verts x e ∩ Nstar E verts x f).card : ℝ) * p := by linarith
      _ ≤ (((r - 1) ^ 2 * C : ℕ) : ℝ) * p :=
          mul_le_mul_of_nonneg_right (𝒾.mpr           hinter_card) hp0
      _ = p * (((r - 1) ^ 2 * C : ℕ) : ℝ) := by ring
  have hP2_card : P2.card ≤ d * d := by
    calc P2.card ≤ P.card := 𝒲                   (𝒶                    _ P)
      _ = S.card * S.card := 𝔮                   S S
      _ ≤ d * d := 𝓿              (by simpa [degOf] using h_deg x hx)
          (by simpa [degOf] using h_deg x hx)
  have hP2_sum : ∑ ef ∈ P2,
        ((1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
          (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card)) ≤
      ε * ((r : ℝ) - 1) ^ 2 * (C : ℝ) * (d : ℝ) := by
    calc ∑ ef ∈ P2,
          ((1 - p) ^ (Nstar E verts x ef.1 ∪ Nstar E verts x ef.2).card -
            (1 - p) ^ ((Nstar E verts x ef.1).card + (Nstar E verts x ef.2).card))
        ≤ ∑ _ef ∈ P2, (p * (((r - 1) ^ 2 * C : ℕ) : ℝ)) := 𝒬                 hP2_term
      _ = (P2.card : ℝ) * (p * (((r - 1) ^ 2 * C : ℕ) : ℝ)) := by
          rw [𝒳               , nsmul_eq_mul]
      _ ≤ ((d * d : ℕ) : ℝ) * (p * (((r - 1) ^ 2 * C : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (𝒾.mpr           hP2_card) ?_
          exact mul_nonneg hp0 (𝒪               _)
      _ = ε * ((r : ℝ) - 1) ^ 2 * (C : ℝ) * (d : ℝ) := by
          push_cast [𝓇            (by omega : 1 ≤ r)]
          dsimp [p, nibbleP]
          field_simp [hd_pos.ne']
  have hcomb : ((r : ℝ) - 1) * (C : ℝ) * (d : ℝ) +
      ε * ((r : ℝ) - 1) ^ 2 * (C : ℝ) * (d : ℝ) ≤ (r : ℝ) ^ 2 * (C : ℝ) * (d : ℝ) := by
    have hr1_0 : 0 ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      linarith
    have hCd0 : 0 ≤ (C : ℝ) * (d : ℝ) := mul_nonneg (𝒪               _) hd_pos.le
    have hcoef : ((r : ℝ) - 1) + ε * ((r : ℝ) - 1) ^ 2 ≤ (r : ℝ) ^ 2 := by
      have h1 : ε * ((r : ℝ) - 1) ^ 2 ≤ 1 * ((r : ℝ) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)
      nlinarith
    calc ((r : ℝ) - 1) * (C : ℝ) * (d : ℝ) + ε * ((r : ℝ) - 1) ^ 2 * (C : ℝ) * (d : ℝ)
        = (((r : ℝ) - 1) + ε * ((r : ℝ) - 1) ^ 2) * ((C : ℝ) * (d : ℝ)) := by ring
      _ ≤ (r : ℝ) ^ 2 * ((C : ℝ) * (d : ℝ)) := mul_le_mul_of_nonneg_right hcoef hCd0
      _ = (r : ℝ) ^ 2 * (C : ℝ) * (d : ℝ) := by ring
  linarith

lemma sum_mean_excess_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (r d C : ℕ) (ε : ℝ)
    (hr : 2 ≤ r) (_hε0 : 0 ≤ ε) (hd_pos : 0 < (d : ℝ)) (hp0 : 0 ≤ nibbleP d ε) (hp1 : nibbleP d ε ≤ 1)
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (h_unif : ∀ e ∈ E, (verts e).card = r)
    (h_deg : ∀ x ∈ V, degOf E verts x ≤ d)
    (h_codeg : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (E.filter (fun e => x ∈ verts e ∧ y ∈ verts e)).card ≤ C) :
    let p := nibbleP d ε
    let μ := nibbleMu r d ε
    ∑ x ∈ V, max (survMean E verts p x - μ) 0 ≤
      ((r : ℝ) - 1) * ε * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)) +
        ε * (r : ℝ) ^ 2 * (C : ℝ) * (V.card : ℝ) := by
  intro p μ
  have h1 : ∀ x ∈ V,
      max (survMean E verts p x - μ) 0 ≤
        p * (∑ e ∈ E.filter (fun e => x ∈ verts e),
          ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
          ε * (r : ℝ) ^ 2 * (C : ℝ) := by
    intro x hx
    let S := E.filter (fun e => x ∈ verts e)
    let E_x := E \ S
    have hS_sub : S ⊆ E := 𝒶                    _ E
    have h_edge : ∀ e ∈ S,
        (1 - p) ^ (Nstar E verts x e).card ≤
          (nibbleQ d ε) ^ (r - 1) +
            p * ((∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
              (r : ℝ) ^ 2 * (C : ℝ)) := by
      intro e heS
      have heE : e ∈ E := hS_sub heS
      have hxe : x ∈ verts e := (𝒢.mp                 heS).2
      have hNstar_eq : Nstar E verts x e =
          ((verts e).erase x).biUnion (fun y => E_x.filter (fun g => y ∈ verts g)) := by
        ext g
        simp only [Nstar, 𝒢                , 𝓀                 , 𝒯               , E_x, S]
        constructor
        · intro ⟨hgEx, y, hy⟩
          rcases 𝒹.mp                hy with ⟨hyg, hye⟩
          have hgE : g ∈ E := 𝓆                   hgEx
          have hgx : x ∉ verts g := fun h =>
            (𝒽.mp                hgEx).2 (𝒢.mpr                 ⟨hgE, h⟩)
          have hyx : y ≠ x := fun h => hgx (h ▸ hyg)
          exact ⟨y, ⟨hyx, hye⟩, hgEx, hyg⟩
        · intro ⟨y, ⟨_, hye⟩, hgEx, hyg⟩
          exact ⟨hgEx, ⟨y, 𝒹.mpr                ⟨hyg, hye⟩⟩⟩
      have hbi := card_biUnion_ge_sum_sub_pairs ((verts e).erase x)
        (fun y => E_x.filter (fun g => y ∈ verts g))
      rw [← hNstar_eq] at hbi
      have h_pair_sum : ∑ y ∈ (verts e).erase x, ∑ z ∈ ((verts e).erase x).erase y,
            (E_x.filter (fun g => y ∈ verts g) ∩ E_x.filter (fun g => z ∈ verts g)).card ≤
          (r - 1) * (r - 2) * C := by
        calc ∑ y ∈ (verts e).erase x, ∑ z ∈ ((verts e).erase x).erase y,
              (E_x.filter (fun g => y ∈ verts g) ∩ E_x.filter (fun g => z ∈ verts g)).card
            ≤ ∑ y ∈ (verts e).erase x, ∑ z ∈ ((verts e).erase x).erase y, C := by
              refine 𝒬                 fun y hy => 𝒬                 fun z hz => ?_
              have hyz : y ≠ z := (𝒯.mp                hz).1.symm
              have hyV : y ∈ V := h_sub e heE (𝒯.mp                hy).2
              have hzV : z ∈ V := h_sub e heE (𝒯.mp                (𝒯.mp                hz).2).2
              have hsub_yz : E_x.filter (fun g => y ∈ verts g) ∩ E_x.filter (fun g => z ∈ verts g) ⊆
                  E.filter (fun g => y ∈ verts g ∧ z ∈ verts g) := by
                intro g hg
                rw [𝒹               ] at hg
                exact 𝒢.mpr                
                  ⟨𝓆                   (𝒢.mp                 hg.1).1,
                    (𝒢.mp                 hg.1).2, (𝒢.mp                 hg.2).2⟩
              exact (𝒲                   hsub_yz).trans (h_codeg y hyV z hzV hyz)
          _ = ∑ y ∈ (verts e).erase x, (((verts e).erase x).erase y).card * C := by
              refine 𝒥                rfl fun y _ => by rw [𝒳               , smul_eq_mul]
          _ = ∑ _y ∈ (verts e).erase x, (r - 2) * C := by
              refine 𝒥                rfl fun y hy => ?_
              rw [𝒴                        hy, 𝒴                        hxe, h_unif e heE]
              congr 1
          _ = (r - 1) * (r - 2) * C := by
              rw [𝒳               , smul_eq_mul, 𝒴                        hxe, h_unif e heE]
              ring
      have h_deg_sum : ∑ y ∈ (verts e).erase x, degOf E verts y ≤
          (∑ y ∈ (verts e).erase x, (E_x.filter (fun g => y ∈ verts g)).card) + (r - 1) * C := by
        have hterm_deg : ∀ y ∈ (verts e).erase x,
            degOf E verts y ≤ (E_x.filter (fun g => y ∈ verts g)).card + C := by
          intro y hy
          have hyx : y ≠ x := (𝒯.mp                hy).1
          have hyV : y ∈ V := h_sub e heE (𝒯.mp                hy).2
          have hsub_y : E.filter (fun g => y ∈ verts g) ⊆
              E_x.filter (fun g => y ∈ verts g) ∪ E.filter (fun g => x ∈ verts g ∧ y ∈ verts g) := by
            intro g hg
            rcases 𝒢.mp                 hg with ⟨hgE, hyg⟩
            rw [𝓥               ]
            by_cases hgx : x ∈ verts g
            · right; exact 𝒢.mpr                 ⟨hgE, hgx, hyg⟩
            · left
              exact 𝒢.mpr                
                ⟨𝒽.mpr                ⟨hgE, fun h => hgx (𝒢.mp                 h).2⟩, hyg⟩
          calc degOf E verts y
              = (E.filter (fun g => y ∈ verts g)).card := rfl
            _ ≤ (E_x.filter (fun g => y ∈ verts g) ∪
                  E.filter (fun g => x ∈ verts g ∧ y ∈ verts g)).card := 𝒲                   hsub_y
            _ ≤ (E_x.filter (fun g => y ∈ verts g)).card +
                  (E.filter (fun g => x ∈ verts g ∧ y ∈ verts g)).card := 𝓲                    _ _
            _ ≤ (E_x.filter (fun g => y ∈ verts g)).card + C :=
                Nat.add_le_add_left (h_codeg x hx y hyV hyx.symm) _
        calc ∑ y ∈ (verts e).erase x, degOf E verts y
            ≤ ∑ y ∈ (verts e).erase x, ((E_x.filter (fun g => y ∈ verts g)).card + C) :=
              𝒬                 hterm_deg
          _ = (∑ y ∈ (verts e).erase x, (E_x.filter (fun g => y ∈ verts g)).card) +
                ((verts e).erase x).card * C := by
              rw [𝒷                     , 𝒳               , smul_eq_mul]
          _ = (∑ y ∈ (verts e).erase x, (E_x.filter (fun g => y ∈ verts g)).card) + (r - 1) * C := by
              rw [𝒴                        hxe, h_unif e heE]
      have h_sub_bound : ((r - 1) * d - (Nstar E verts x e).card : ℕ) ≤
          (∑ y ∈ (verts e).erase x, (d - degOf E verts y)) + r ^ 2 * C := by
        have h_card_erase : ((verts e).erase x).card = r - 1 := by
          rw [𝒴                        hxe, h_unif e heE]
        have h_sum_d : ∑ _y ∈ (verts e).erase x, d = (r - 1) * d := by
          rw [𝒳               , smul_eq_mul, h_card_erase]
        have h_sum_sub : ∑ y ∈ (verts e).erase x, (d - degOf E verts y) +
            ∑ y ∈ (verts e).erase x, degOf E verts y = (r - 1) * d := by
          rw [← 𝒷                     ]
          calc ∑ y ∈ (verts e).erase x, (d - degOf E verts y + degOf E verts y)
              = ∑ _y ∈ (verts e).erase x, d := by
                refine 𝒥                rfl fun y hy => ?_
                exact 𝓼                  (h_deg y (h_sub e heE (𝒯.mp                hy).2))
            _ = (r - 1) * d := h_sum_d
        have h_C_ineq : (r - 1) * C + (r - 1) * (r - 2) * C ≤ r ^ 2 * C := by
          have h1 : r - 1 + (r - 1) * (r - 2) ≤ r ^ 2 := by
            have hmul : r - 1 + (r - 1) * (r - 2) = (r - 1) * (r - 1) := by
              have : 1 + (r - 2) = r - 1 := by omega
              calc r - 1 + (r - 1) * (r - 2) = (r - 1) * (1 + (r - 2)) := by ring
                _ = (r - 1) * (r - 1) := by rw [this]
            calc r - 1 + (r - 1) * (r - 2) = (r - 1) * (r - 1) := hmul
              _ ≤ r * r := 𝓿              (𝓭          r 1) (𝓭          r 1)
              _ = r ^ 2 := by ring
          calc (r - 1) * C + (r - 1) * (r - 2) * C
              = ((r - 1) + (r - 1) * (r - 2)) * C := by ring
            _ ≤ r ^ 2 * C := 𝓹                    C h1
        omega
      have hpow := pow_sub_pow_le hp0 hp1 (Nstar E verts x e).card ((r - 1) * d)
      have hpow_q : (1 - p) ^ ((r - 1) * d) = (nibbleQ d ε) ^ (r - 1) := by
        dsimp [nibbleQ, p]
        rw [← pow_mul, mul_comm]
      have hcast_le : (((r - 1) * d - (Nstar E verts x e).card : ℕ) : ℝ) ≤
          (∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) + (r : ℝ) ^ 2 * (C : ℝ) := by
        have hnat_le := 𝒾           (α := ℝ).mpr h_sub_bound
        push_cast at hnat_le
        have hsum_cast : (∑ y ∈ (verts e).erase x, ((d - degOf E verts y : ℕ) : ℝ)) =
            ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ)) := by
          refine 𝒥                rfl fun y hy => ?_
          exact 𝓇            (h_deg y (h_sub e heE (𝒯.mp                hy).2))
        linarith
      calc (1 - p) ^ (Nstar E verts x e).card
          ≤ (nibbleQ d ε) ^ (r - 1) + p * (((r - 1) * d - (Nstar E verts x e).card : ℕ) : ℝ) := by
            rwa [hpow_q] at hpow
        _ ≤ (nibbleQ d ε) ^ (r - 1) +
              p * ((∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
                (r : ℝ) ^ 2 * (C : ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hcast_le hp0)
    have hsum_S : survMean E verts p x ≤
        (S.card : ℝ) * (nibbleQ d ε) ^ (r - 1) +
          p * (∑ e ∈ S, ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
          p * (S.card : ℝ) * (r : ℝ) ^ 2 * (C : ℝ) := by
      calc survMean E verts p x
          = ∑ e ∈ S, (1 - p) ^ (Nstar E verts x e).card := rfl
        _ ≤ ∑ e ∈ S, ((nibbleQ d ε) ^ (r - 1) +
              p * ((∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
                (r : ℝ) ^ 2 * (C : ℝ))) := 𝒬                 h_edge
        _ = (S.card : ℝ) * (nibbleQ d ε) ^ (r - 1) +
              p * (∑ e ∈ S, ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
              p * (S.card : ℝ) * (r : ℝ) ^ 2 * (C : ℝ) := by
            simp only [𝒷                     , 𝒳               , nsmul_eq_mul, ← 𝒸             ]
            ring
    have hS_le_d : (S.card : ℝ) ≤ (d : ℝ) := 𝒾.mpr           (by simpa [degOf] using h_deg x hx)
    have hS_q : (S.card : ℝ) * (nibbleQ d ε) ^ (r - 1) ≤ μ := by
      dsimp [μ, nibbleMu]
      rw [mul_comm (nibbleQ d ε ^ (r - 1)) (d : ℝ)]
      exact mul_le_mul_of_nonneg_right hS_le_d (pow_nonneg (pow_nonneg (sub_nonneg.mpr hp1) d) _)
    have hpS : p * (S.card : ℝ) ≤ ε := by
      calc p * (S.card : ℝ) ≤ p * (d : ℝ) := mul_le_mul_of_nonneg_left hS_le_d hp0
        _ = ε := by dsimp [p, nibbleP]; field_simp [hd_pos.ne']
    have hC_term : p * (S.card : ℝ) * (r : ℝ) ^ 2 * (C : ℝ) ≤ ε * (r : ℝ) ^ 2 * (C : ℝ) := by
      have h0 : 0 ≤ (r : ℝ) ^ 2 * (C : ℝ) := by positivity
      calc p * (S.card : ℝ) * (r : ℝ) ^ 2 * (C : ℝ)
          = (p * (S.card : ℝ)) * ((r : ℝ) ^ 2 * (C : ℝ)) := by ring
        _ ≤ ε * ((r : ℝ) ^ 2 * (C : ℝ)) := mul_le_mul_of_nonneg_right hpS h0
        _ = ε * (r : ℝ) ^ 2 * (C : ℝ) := by ring
    have hrhs_nonneg : 0 ≤
        p * (∑ e ∈ S, ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
          ε * (r : ℝ) ^ 2 * (C : ℝ) := by
      have hsum_nn : 0 ≤ ∑ e ∈ S, ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ)) := by
        refine 𝓑                 fun e heS => 𝓑                 fun y hy => ?_
        have := 𝒾           (α := ℝ).mpr (h_deg y (h_sub e (hS_sub heS) (𝒯.mp                hy).2))
        linarith
      exact add_nonneg (mul_nonneg hp0 hsum_nn) (by positivity)
    exact max_le (by linarith) hrhs_nonneg
  have hsum1 : ∑ x ∈ V, max (survMean E verts p x - μ) 0 ≤
      p * (∑ x ∈ V, ∑ e ∈ E.filter (fun e => x ∈ verts e),
        ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
      ε * (r : ℝ) ^ 2 * (C : ℝ) * (V.card : ℝ) := by
    calc ∑ x ∈ V, max (survMean E verts p x - μ) 0
        ≤ ∑ x ∈ V, (p * (∑ e ∈ E.filter (fun e => x ∈ verts e),
            ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
            ε * (r : ℝ) ^ 2 * (C : ℝ)) := 𝒬                 h1
      _ = p * (∑ x ∈ V, ∑ e ∈ E.filter (fun e => x ∈ verts e),
            ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
          ε * (r : ℝ) ^ 2 * (C : ℝ) * (V.card : ℝ) := by
          rw [𝒷                     , 𝒳               , nsmul_eq_mul, ← 𝒸             ]
          ring
  have htriple : ∑ x ∈ V, ∑ e ∈ E.filter (fun e => x ∈ verts e),
        ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ)) ≤
      ((r : ℝ) - 1) * (d : ℝ) * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)) := by
    have hrew_x : ∀ x ∈ V, ∑ e ∈ E.filter (fun e => x ∈ verts e),
          ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ)) =
        ∑ e ∈ E, ∑ y ∈ V,
          if x ∈ verts e ∧ y ∈ (verts e).erase x then ((d : ℝ) - (degOf E verts y : ℝ)) else 0 := by
      intro x _
      rw [𝓜                ]
      refine 𝒥                rfl fun e heE => ?_
      have hsub_y : (verts e).erase x ⊆ V := (𝓗                   x (verts e)).trans (h_sub e heE)
      by_cases hxe : x ∈ verts e
      · rw [if_pos hxe]
        have hfe : V.filter (fun y => y ∈ (verts e).erase x) = (verts e).erase x := by
          ext y; simp only [𝒢                ]; exact ⟨fun h => h.2, fun hy => ⟨hsub_y hy, hy⟩⟩
        conv_lhs => rw [← hfe]
        rw [𝓜                ]
        refine 𝒥                rfl fun y _ => by simp [hxe]
      · rw [if_neg hxe]
        symm
        exact 𝓚                  fun y _ => by simp [hxe]
    rw [𝒥                rfl hrew_x, 𝓌              ]
    have hrew_swap : ∑ e ∈ E, ∑ x ∈ V, ∑ y ∈ V,
          (if x ∈ verts e ∧ y ∈ (verts e).erase x then ((d : ℝ) - (degOf E verts y : ℝ)) else 0) =
        ∑ y ∈ V, ((d : ℝ) - (degOf E verts y : ℝ)) *
          ∑ e ∈ E, ∑ x ∈ V, if x ∈ verts e ∧ y ∈ (verts e).erase x then (1 : ℝ) else 0 := by
      have h1 : ∀ e ∈ E, ∑ x ∈ V, ∑ y ∈ V,
            (if x ∈ verts e ∧ y ∈ (verts e).erase x then ((d : ℝ) - (degOf E verts y : ℝ)) else 0) =
          ∑ y ∈ V, ∑ x ∈ V,
            (if x ∈ verts e ∧ y ∈ (verts e).erase x then ((d : ℝ) - (degOf E verts y : ℝ)) else 0) :=
        fun _ _ => 𝓌              
      rw [𝒥                rfl h1, 𝓌              ]
      refine 𝒥                rfl fun y _ => ?_
      rw [𝒸             ]
      refine 𝒥                rfl fun e _ => ?_
      rw [𝒸             ]
      refine 𝒥                rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hrew_swap, defect_eq_sum V E verts r d h_sub h_unif, 𝒸             ]
    refine 𝒬                 fun y hy => ?_
    have hy_nonneg : 0 ≤ (d : ℝ) - (degOf E verts y : ℝ) := by
      have := 𝒾           (α := ℝ).mpr (h_deg y hy)
      linarith
    have hcount : ∑ e ∈ E, ∑ x ∈ V, (if x ∈ verts e ∧ y ∈ (verts e).erase x then (1 : ℝ) else 0) ≤
        ((r : ℝ) - 1) * (d : ℝ) := by
      have hinner : ∀ e ∈ E,
          ∑ x ∈ V, (if x ∈ verts e ∧ y ∈ (verts e).erase x then (1 : ℝ) else 0) ≤
            if y ∈ verts e then ((r : ℝ) - 1) else 0 := by
        intro e heE
        by_cases hye : y ∈ verts e
        · rw [if_pos hye]
          refine le_of_eq ?_
          have hcond : ∀ x ∈ V, (x ∈ verts e ∧ y ∈ (verts e).erase x) ↔ x ∈ (verts e).erase y := by
            intro x _
            simp only [𝒯               ]
            tauto
          calc ∑ x ∈ V, (if x ∈ verts e ∧ y ∈ (verts e).erase x then (1 : ℝ) else 0)
              = ∑ x ∈ V, (if x ∈ (verts e).erase y then (1 : ℝ) else 0) := by
                refine 𝒥                rfl fun x hx => ?_
                by_cases h1 : x ∈ verts e ∧ y ∈ (verts e).erase x
                · rw [if_pos h1, if_pos ((hcond x hx).mp h1)]
                · rw [if_neg h1, if_neg (mt (hcond x hx).mpr h1)]
            _ = ((V.filter (fun x => x ∈ (verts e).erase y)).card : ℝ) := by
                rw [𝓁                 ]; push_cast; rfl
            _ = (((verts e).erase y).card : ℝ) := by
                congr 2
                ext x
                simp only [𝒢                ]
                exact ⟨fun h => h.2, fun hx => ⟨h_sub e heE (𝒯.mp                hx).2, hx⟩⟩
            _ = (r : ℝ) - 1 := by
                rw [𝒴                        hye, h_unif e heE,
                  𝓇            (by omega : 1 ≤ r)]
                norm_num
        · rw [if_neg hye]
          refine le_of_eq ?_
          refine 𝓚                  fun x _ => ?_
          rw [if_neg]
          intro h
          exact hye (𝒯.mp                h.2).2
      calc ∑ e ∈ E, ∑ x ∈ V, (if x ∈ verts e ∧ y ∈ (verts e).erase x then (1 : ℝ) else 0)
          ≤ ∑ e ∈ E, (if y ∈ verts e then ((r : ℝ) - 1) else 0) := 𝒬                 hinner
        _ = (degOf E verts y : ℝ) * ((r : ℝ) - 1) := by
            rw [degOf, 𝓁                 ]
            push_cast
            rw [𝓎             ]
            refine 𝒥                rfl fun e _ => ?_
            split_ifs <;> ring
        _ ≤ (d : ℝ) * ((r : ℝ) - 1) := by
            have hr1_0 : 0 ≤ (r : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
              linarith
            exact mul_le_mul_of_nonneg_right (𝒾.mpr           (h_deg y hy)) hr1_0
        _ = ((r : ℝ) - 1) * (d : ℝ) := by ring
    calc ((d : ℝ) - (degOf E verts y : ℝ)) *
          ∑ e ∈ E, ∑ x ∈ V, (if x ∈ verts e ∧ y ∈ (verts e).erase x then (1 : ℝ) else 0)
        ≤ ((d : ℝ) - (degOf E verts y : ℝ)) * (((r : ℝ) - 1) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hcount hy_nonneg
      _ = ((r : ℝ) - 1) * (d : ℝ) * ((d : ℝ) - (degOf E verts y : ℝ)) := by ring
  calc ∑ x ∈ V, max (survMean E verts p x - μ) 0
      ≤ p * (∑ x ∈ V, ∑ e ∈ E.filter (fun e => x ∈ verts e),
          ∑ y ∈ (verts e).erase x, ((d : ℝ) - (degOf E verts y : ℝ))) +
          ε * (r : ℝ) ^ 2 * (C : ℝ) * (V.card : ℝ) := hsum1
    _ ≤ p * (((r : ℝ) - 1) * (d : ℝ) * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ))) +
          ε * (r : ℝ) ^ 2 * (C : ℝ) * (V.card : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left htriple hp0) le_rfl
    _ = ((r : ℝ) - 1) * ε * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)) +
          ε * (r : ℝ) ^ 2 * (C : ℝ) * (V.card : ℝ) := by
        dsimp [p, nibbleP]
        field_simp [hd_pos.ne']

lemma nibble_D_coef_le {r d : ℕ} {ε : ℝ}
    (hr : 2 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (r : ℝ))) (hd_eps : 4 / ε ≤ (d : ℝ)) :
    let q := nibbleQ d ε
    let d' := nibbleD' r d ε
    (q ^ (r - 1) * (1 + ε) + (r : ℝ) * ((r : ℝ) - 1) * ε) / (d' : ℝ) ≤
      (1 + 5 * (r : ℝ) ^ 2 * ε) / (d : ℝ) := by
  intro q d'
  let μ := nibbleMu r d ε
  rcases nibble_param_bounds hr hε0 hε1 hd_eps with
    ⟨hd_pos, _, _, _, _, _, _, hqr_ge, hd'_lower, _, _, hd'_pos⟩
  have hε_le_18 : ε ≤ 1 / 8 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc ε ≤ 1 / (4 * (r : ℝ)) := hε1
      _ ≤ 1 / (4 * 2) := by gcongr
      _ = 1 / 8 := by norm_num
  have h1_eps_pos : 0 < 1 - ε / 2 := by linarith
  have h_inv_1eps : 1 / (1 - ε / 2) ≤ 1 + ε := by
    rw [div_le_iff₀ h1_eps_pos]
    nlinarith [sq_nonneg ε]
  have hnum2 : (r : ℝ) * ((r : ℝ) - 1) * ε ≤ q ^ (r - 1) * (2 * (r : ℝ) ^ 2 * ε) := by
    have hr2 : (r : ℝ) * ((r : ℝ) - 1) ≤ (r : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (r : ℝ) := 𝒪               _
      nlinarith
    have hq_half : (1 / 2 : ℝ) ≤ q ^ (r - 1) := by linarith
    calc (r : ℝ) * ((r : ℝ) - 1) * ε ≤ (r : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_right hr2 hε0.le
      _ = (1 / 2) * (2 * (r : ℝ) ^ 2 * ε) := by ring
      _ ≤ q ^ (r - 1) * (2 * (r : ℝ) ^ 2 * ε) :=
          mul_le_mul_of_nonneg_right hq_half (by positivity)
  have hnum_tot : q ^ (r - 1) * (1 + ε) + (r : ℝ) * ((r : ℝ) - 1) * ε ≤
      q ^ (r - 1) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε) := by linarith
  have hden_pos : 0 < (1 - ε / 2) * μ := mul_pos h1_eps_pos (by
    dsimp [μ, nibbleMu]
    exact mul_pos (by linarith) hd_pos)
  have hdiv1 : (q ^ (r - 1) * (1 + ε) + (r : ℝ) * ((r : ℝ) - 1) * ε) / (d' : ℝ) ≤
      (q ^ (r - 1) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε)) / ((1 - ε / 2) * μ) := by
    calc _ ≤ (q ^ (r - 1) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε)) / (d' : ℝ) :=
          div_le_div_of_nonneg_right hnum_tot hd'_pos.le
      _ ≤ (q ^ (r - 1) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε)) / ((1 - ε / 2) * μ) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hd'_lower
  have hqr_ne : q ^ (r - 1) ≠ 0 := ne_of_gt (by linarith)
  have hsimp : (q ^ (r - 1) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε)) / ((1 - ε / 2) * μ) =
      (1 / (1 - ε / 2)) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε) / (d : ℝ) := by
    dsimp [μ, nibbleMu, q]
    field_simp [hqr_ne, h1_eps_pos.ne', hd_pos.ne']
  have hprod : (1 / (1 - ε / 2)) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε) ≤ 1 + 5 * (r : ℝ) ^ 2 * ε := by
    have h1 : (1 / (1 - ε / 2)) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε) ≤
        (1 + ε) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε) :=
      mul_le_mul_of_nonneg_right h_inv_1eps (by positivity)
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr2_sq : 4 ≤ (r : ℝ) ^ 2 := by nlinarith
    have h_extra : (1 + 2 * (r : ℝ) ^ 2) * ε ≤ 2 * (r : ℝ) ^ 2 := by
      calc (1 + 2 * (r : ℝ) ^ 2) * ε ≤ (3 * (r : ℝ) ^ 2) * (1 / 8) :=
            mul_le_mul (by linarith) hε_le_18 hε0.le (by positivity)
        _ ≤ 2 * (r : ℝ) ^ 2 := by linarith
    have h2_le_r2 : 2 * ε ≤ (r : ℝ) ^ 2 * ε := by nlinarith
    have h2 : (1 + ε) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε) ≤ 1 + 5 * (r : ℝ) ^ 2 * ε := by
      calc (1 + ε) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε)
          = 1 + (1 + 2 * (r : ℝ) ^ 2) * ε + ε + ε * ((1 + 2 * (r : ℝ) ^ 2) * ε) := by ring
        _ ≤ 1 + (1 + 2 * (r : ℝ) ^ 2) * ε + ε + ε * (2 * (r : ℝ) ^ 2) := by gcongr
        _ = 1 + 2 * ε + 4 * (r : ℝ) ^ 2 * ε := by ring
        _ ≤ 1 + (r : ℝ) ^ 2 * ε + 4 * (r : ℝ) ^ 2 * ε := by linarith
        _ = 1 + 5 * (r : ℝ) ^ 2 * ε := by ring
    linarith
  calc _ ≤ (1 / (1 - ε / 2)) * (1 + (1 + 2 * (r : ℝ) ^ 2) * ε) / (d : ℝ) := hdiv1.trans_eq hsimp
    _ ≤ (1 + 5 * (r : ℝ) ^ 2 * ε) / (d : ℝ) := div_le_div_of_nonneg_right hprod hd_pos.le

lemma nibble_V_coef_le {r d C : ℕ} {ε : ℝ}
    (hr : 2 ≤ r) (hC : 1 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (r : ℝ)))
    (hd_eps : 4 / ε ≤ (d : ℝ)) (hd_C : (C : ℝ) ≤ (d : ℝ)) :
    let d' := nibbleD' r d ε
    ((r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) + ε * (r : ℝ) ^ 3 * (C : ℝ) + (r : ℝ)) / (d' : ℝ) ≤
      12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) := by
  intro d'
  rcases nibble_param_bounds hr hε0 hε1 hd_eps with
    ⟨hd_pos, _, _, _, _, _, _, _, _, _, hd'_half, hd'_pos⟩
  have hε_le_1 : ε ≤ 1 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc ε ≤ 1 / (4 * (r : ℝ)) := hε1
      _ ≤ 1 / (4 * 2) := by gcongr
      _ ≤ 1 := by norm_num
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hC_le_sqrt : (C : ℝ) ≤ 𝒦         ((C : ℝ) * (d : ℝ)) := by
    conv_lhs => rw [← 𝔀            (by linarith : (0 : ℝ) ≤ (C : ℝ))]
    apply 𝓣                
    calc (C : ℝ) ^ 2 = (C : ℝ) * (C : ℝ) := by ring
      _ ≤ (C : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd_C (by linarith)
  have h1_le_sqrt : (1 : ℝ) ≤ 𝒦         ((C : ℝ) * (d : ℝ)) := by linarith
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnum_le : (r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) +
      ε * (r : ℝ) ^ 3 * (C : ℝ) + (r : ℝ) ≤
      6 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ)) := by
    have h_t1 : (r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) ≤
        (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ)) := by
      have : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (𝔷                _)
    have h_t2 : ε * (r : ℝ) ^ 3 * (C : ℝ) ≤ (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ)) := by
      calc ε * (r : ℝ) ^ 3 * (C : ℝ) ≤ 1 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hε_le_1 (by positivity))
              hC_le_sqrt (by positivity) (by positivity)
        _ = (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ)) := by ring
    have h_t3 : (r : ℝ) ≤ (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ)) := by
      have : (r : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith
      nlinarith
    linarith
  have hd2_pos : 0 < (d : ℝ) / 2 := by linarith
  have hdiv_le : ((r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) +
      ε * (r : ℝ) ^ 3 * (C : ℝ) + (r : ℝ)) / (d' : ℝ) ≤
      (6 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ))) / ((d : ℝ) / 2) := by
    calc _ ≤ (6 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ))) / (d' : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hd'_pos.le
      _ ≤ (6 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ))) / ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) hd2_pos hd'_half
  have hsqrt_div : 𝒦         ((C : ℝ) * (d : ℝ)) / (d : ℝ) = 𝒦         ((C : ℝ) / (d : ℝ)) := by
    rw [𝔾             (by positivity), div_eq_div_iff hd_pos.ne' (𝔸.mpr                  hd_pos)]
    rw [𝓾             (by positivity), mul_assoc, 𝓻                  hd_pos.le]
  calc _ ≤ (6 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) * (d : ℝ))) / ((d : ℝ) / 2) := hdiv_le
    _ = 12 * (r : ℝ) ^ 3 * (𝒦         ((C : ℝ) * (d : ℝ)) / (d : ℝ)) := by ring
    _ = 12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) := by rw [hsqrt_div]

lemma exp_next_defect_div_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset β) (verts : β → Finset α) (r d C : ℕ) (ε : ℝ)
    (hr : 2 ≤ r) (hC : 1 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (r : ℝ)))
    (hd_eps : 4 / ε ≤ (d : ℝ)) (hd_C : (C : ℝ) ≤ (d : ℝ))
    (h_sub : ∀ e ∈ E, verts e ⊆ V) (h_unif : ∀ e ∈ E, (verts e).card = r)
    (h_deg : ∀ x ∈ V, degOf E verts x ≤ d)
    (h_codeg : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (E.filter (fun e => x ∈ verts e ∧ y ∈ verts e)).card ≤ C) :
    let p := nibbleP d ε
    let d' := nibbleD' r d ε
    let D := (V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)
    ∃ E'' : Finset β → Finset β,
      (∀ M ∈ E.powerset, E'' M ⊆ survEdges E verts (uncov V verts M)) ∧
      (∀ M ∈ E.powerset, ∀ x ∈ uncov V verts M, degOf (E'' M) verts x ≤ d') ∧
      bernoulliExp E p
        (fun M => (((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)) / (d' : ℝ)) ≤
        (1 + 5 * (r : ℝ) ^ 2 * ε) * (D / (d : ℝ)) +
          12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) * (V.card : ℝ) := by
  intro p d' D
  let μ := nibbleMu r d ε
  let q := nibbleQ d ε
  have hparams := nibble_param_bounds hr hε0 hε1 hd_eps
  rcases hparams with ⟨hd_pos, hp0, hp_le, _, _, hq1, hq0, _, _, hd'_le, _, hd'_pos⟩
  have hp1 : p ≤ 1 := by linarith
  have hε_le_1 : ε ≤ 1 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc ε ≤ 1 / (4 * (r : ℝ)) := hε1
      _ ≤ 1 / (4 * 2) := by gcongr
      _ ≤ 1 := by norm_num
  have htrim : ∀ M : Finset β, ∃ E_t ⊆ survEdges E verts (uncov V verts M),
      (∀ x ∈ uncov V verts M, degOf E_t verts x ≤ d') ∧
      (survEdges E verts (uncov V verts M)).card - E_t.card ≤
        ∑ x ∈ uncov V verts M, (degOf (survEdges E verts (uncov V verts M)) verts x - d') :=
    fun M => edge_trimming (uncov V verts M) (survEdges E verts (uncov V verts M)) verts d'
  let E'' : Finset β → Finset β := fun M => Classical.choose (htrim M)
  have hE''_sub : ∀ M ∈ E.powerset, E'' M ⊆ survEdges E verts (uncov V verts M) :=
    fun M _ => (Classical.choose_spec (htrim M)).1
  have hE''_deg : ∀ M ∈ E.powerset, ∀ x ∈ uncov V verts M, degOf (E'' M) verts x ≤ d' :=
    fun M _ => (Classical.choose_spec (htrim M)).2.1
  have hE''_drop : ∀ M, (survEdges E verts (uncov V verts M)).card - (E'' M).card ≤
      ∑ x ∈ uncov V verts M, (degOf (survEdges E verts (uncov V verts M)) verts x - d') :=
    fun M => (Classical.choose_spec (htrim M)).2.2
  refine ⟨E'', hE''_sub, hE''_deg, ?_⟩
  have h_pt : ∀ M ∈ E.powerset,
      ((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ) ≤
        ((uncov V verts M).card : ℝ) * μ -
          (r : ℝ) * ((survEdges E verts (uncov V verts M)).card : ℝ) +
          (r : ℝ) * (∑ x ∈ V,
            (if Disjoint M (E.filter (fun e => x ∈ verts e))
              then |((degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x)|
              else 0)) +
          (r : ℝ) * (∑ x ∈ V, max (survMean E verts p x - μ) 0) +
          (r : ℝ) * (V.card : ℝ) := by
    intro M hM
    have hME : M ⊆ E := 𝒱.mp                   hM
    have hE''_card_le : (E'' M).card ≤ (survEdges E verts (uncov V verts M)).card :=
      𝒲                   (hE''_sub M hM)
    have hdrop_real : ((survEdges E verts (uncov V verts M)).card : ℝ) - ((E'' M).card : ℝ) ≤
        ∑ x ∈ uncov V verts M,
          ((|((degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x)| +
            max (survMean E verts p x - μ) 0) + 1) := by
      have hcast_drop : ((survEdges E verts (uncov V verts M)).card : ℝ) - ((E'' M).card : ℝ) =
          (((survEdges E verts (uncov V verts M)).card - (E'' M).card : ℕ) : ℝ) :=
        (𝓇            hE''_card_le).symm
      rw [hcast_drop]
      calc (((survEdges E verts (uncov V verts M)).card - (E'' M).card : ℕ) : ℝ)
          ≤ ((∑ x ∈ uncov V verts M,
              (degOf (survEdges E verts (uncov V verts M)) verts x - d') : ℕ) : ℝ) :=
            𝒾.mpr           (hE''_drop M)
        _ = ∑ x ∈ uncov V verts M, ((degOf (survEdges E verts (uncov V verts M)) verts x - d' : ℕ) : ℝ) := by
            push_cast; rfl
        _ ≤ ∑ x ∈ uncov V verts M,
              ((|((degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x)| +
                max (survMean E verts p x - μ) 0) + 1) := by
            refine 𝒬                 fun x _ => ?_
            have hμ_le : μ - (d' : ℝ) ≤ 1 := by
              have h := 𝓺                    μ
              change μ < (d' : ℝ) + 1 at h
              linarith
            have h_rhs_nn : 0 ≤ |((degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) -
                survMean E verts p x)| + max (survMean E verts p x - μ) 0 + 1 := by
              positivity
            by_cases hle : degOf (survEdges E verts (uncov V verts M)) verts x ≤ d'
            · rw [𝓷                     hle, 𝓯            ]
              exact h_rhs_nn
            · have hlt : d' ≤ degOf (survEdges E verts (uncov V verts M)) verts x := by omega
              rw [𝓇            hlt]
              have habs : (degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x ≤
                  |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x| :=
                le_abs_self _
              have hmax : survMean E verts p x - μ ≤ max (survMean E verts p x - μ) 0 :=
                le_max_left _ _
              linarith
    have hU_sub_V : uncov V verts M ⊆ V := 𝒶                    _ V
    have h_abs_sum : ∑ x ∈ uncov V verts M,
          |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x| =
        ∑ x ∈ V, if Disjoint M (E.filter (fun e => x ∈ verts e))
          then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
          else 0 := by
      rw [← 𝓜                ]
      congr 1
      ext x
      simp only [uncov, 𝒢                , 𝒵                   ]
      constructor
      · intro ⟨hxV, hxM⟩
        refine ⟨hxV, fun e heM heF => hxM e heM heF.2⟩
      · intro ⟨hxV, hdisj⟩
        refine ⟨hxV, fun e heM hxe => hdisj heM ⟨hME heM, hxe⟩⟩
    have h_max_sum : ∑ x ∈ uncov V verts M, max (survMean E verts p x - μ) 0 ≤
        ∑ x ∈ V, max (survMean E verts p x - μ) 0 :=
      𝔒                                     hU_sub_V fun _ _ _ => le_max_right _ _
    have h_one_sum : ∑ _x ∈ uncov V verts M, (1 : ℝ) ≤ (V.card : ℝ) := by
      rw [𝒳               , nsmul_eq_mul, mul_one]
      exact 𝒾.mpr           (𝒲                   hU_sub_V)
    have h_split_sum : ∑ x ∈ uncov V verts M,
          ((|(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x| +
            max (survMean E verts p x - μ) 0) + 1) =
        (∑ x ∈ uncov V verts M,
          |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|) +
        (∑ x ∈ uncov V verts M, max (survMean E verts p x - μ) 0) +
        (∑ _x ∈ uncov V verts M, (1 : ℝ)) := by
      rw [𝒷                     , 𝒷                     ]
    have hU_μ : ((uncov V verts M).card : ℝ) * (d' : ℝ) ≤ ((uncov V verts M).card : ℝ) * μ :=
      mul_le_mul_of_nonneg_left hd'_le (𝒪               _)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := 𝒪               _
    have h_r_drop : (r : ℝ) * ((survEdges E verts (uncov V verts M)).card : ℝ) -
        (r : ℝ) * ((E'' M).card : ℝ) ≤
        (r : ℝ) * (∑ x ∈ V, if Disjoint M (E.filter (fun e => x ∈ verts e))
          then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
          else 0) +
        (r : ℝ) * (∑ x ∈ V, max (survMean E verts p x - μ) 0) + (r : ℝ) * (V.card : ℝ) := by
      have h1 : ((survEdges E verts (uncov V verts M)).card : ℝ) - ((E'' M).card : ℝ) ≤
          (∑ x ∈ V, if Disjoint M (E.filter (fun e => x ∈ verts e))
            then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
            else 0) +
          (∑ x ∈ V, max (survMean E verts p x - μ) 0) + (V.card : ℝ) := by
        linarith
      calc (r : ℝ) * ((survEdges E verts (uncov V verts M)).card : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)
          = (r : ℝ) * (((survEdges E verts (uncov V verts M)).card : ℝ) - ((E'' M).card : ℝ)) := by ring
        _ ≤ (r : ℝ) * ((∑ x ∈ V, if Disjoint M (E.filter (fun e => x ∈ verts e))
            then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
            else 0) +
            (∑ x ∈ V, max (survMean E verts p x - μ) 0) + (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hr0
        _ = _ := by ring
    linarith
  have hExp_pt : bernoulliExp E p
      (fun M => ((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)) ≤
      μ * bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) -
      (r : ℝ) * bernoulliExp E p (fun M => ((survEdges E verts (uncov V verts M)).card : ℝ)) +
      (r : ℝ) * ∑ x ∈ V, bernoulliExp E p (fun M =>
        if Disjoint M (E.filter (fun e => x ∈ verts e))
          then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
          else 0) +
      (r : ℝ) * (∑ x ∈ V, max (survMean E verts p x - μ) 0) + (r : ℝ) * (V.card : ℝ) := by
    calc bernoulliExp E p
          (fun M => ((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ))
        ≤ bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ) * μ -
            (r : ℝ) * ((survEdges E verts (uncov V verts M)).card : ℝ) +
            (r : ℝ) * (∑ x ∈ V,
              (if Disjoint M (E.filter (fun e => x ∈ verts e))
                then |((degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x)|
                else 0)) +
            (r : ℝ) * (∑ x ∈ V, max (survMean E verts p x - μ) 0) +
            (r : ℝ) * (V.card : ℝ)) := bernoulliExp_mono E hp0 hp1 h_pt
      _ = μ * bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) -
          (r : ℝ) * bernoulliExp E p (fun M => ((survEdges E verts (uncov V verts M)).card : ℝ)) +
          (r : ℝ) * ∑ x ∈ V, bernoulliExp E p (fun M =>
            if Disjoint M (E.filter (fun e => x ∈ verts e))
              then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
              else 0) +
          (r : ℝ) * (∑ x ∈ V, max (survMean E verts p x - μ) 0) + (r : ℝ) * (V.card : ℝ) := by
          have hswap : bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ) * μ) =
              μ * bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) := by
            have hrew : bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ) * μ) =
                bernoulliExp E p (fun M => μ * ((uncov V verts M).card : ℝ)) := by
              refine 𝒥                rfl fun M _ => by dsimp only; ring
            rw [hrew, bernoulliExp_mul_left]
          rw [bernoulliExp_add, bernoulliExp_add, bernoulliExp_add, bernoulliExp_sub,
            bernoulliExp_mul_left, bernoulliExp_mul_left, bernoulliExp_sum,
            bernoulliExp_const, bernoulliExp_const, hswap]
  have h_main_diff : μ * bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) -
      (r : ℝ) * bernoulliExp E p (fun M => ((survEdges E verts (uncov V verts M)).card : ℝ)) ≤
      (q ^ (r - 1) * (1 + ε)) * D := by
    have hU := exp_uncovered_le V E verts d ε hε0.le hd_pos hp1 h_deg
    rw [← defect_eq_sum V E verts r d h_sub h_unif] at hU
    have hE' := exp_surviving_edges_ge V E verts r d ε hp0 hp1 h_sub h_unif h_deg
    have hμ0 : 0 ≤ μ := mul_nonneg (pow_nonneg hq0 _) hd_pos.le
    have hμU : μ * bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) ≤
        μ * (q * (V.card : ℝ) + (ε / (d : ℝ)) * D) :=
      mul_le_mul_of_nonneg_left hU hμ0
    have h_alg : μ * (q * (V.card : ℝ) + (ε / (d : ℝ)) * D) - q ^ r * ((r : ℝ) * (E.card : ℝ)) =
        (q ^ r + q ^ (r - 1) * ε) * D := by
      have hr_ge1 : 1 ≤ r := by omega
      have hqr : q ^ (r - 1) * q = q ^ r := by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      dsimp [μ, nibbleMu, D]
      calc q ^ (r - 1) * (d : ℝ) * (q * (V.card : ℝ) + ε / (d : ℝ) * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ))) -
            q ^ r * ((r : ℝ) * (E.card : ℝ))
          = (q ^ (r - 1) * q) * (V.card : ℝ) * (d : ℝ) +
              q ^ (r - 1) * ε * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)) -
              q ^ r * ((r : ℝ) * (E.card : ℝ)) := by
            field_simp [hd_pos.ne']
        _ = q ^ r * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)) +
              q ^ (r - 1) * ε * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)) := by
            rw [hqr]; ring
        _ = (q ^ r + q ^ (r - 1) * ε) * ((V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)) := by ring
    have hD0 : 0 ≤ D := defect_nonneg V E verts r d h_sub h_unif h_deg
    have hq_r : q ^ r ≤ q ^ (r - 1) := by
      have hr_ge1 : 1 ≤ r := by omega
      calc q ^ r = q ^ (r - 1) * q := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        _ ≤ q ^ (r - 1) * 1 := mul_le_mul_of_nonneg_left hq1 (pow_nonneg hq0 _)
        _ = q ^ (r - 1) := mul_one _
    have hcoef_le : q ^ r + q ^ (r - 1) * ε ≤ q ^ (r - 1) * (1 + ε) := by linarith
    calc μ * bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) -
          (r : ℝ) * bernoulliExp E p (fun M => ((survEdges E verts (uncov V verts M)).card : ℝ))
        ≤ μ * (q * (V.card : ℝ) + (ε / (d : ℝ)) * D) - q ^ r * ((r : ℝ) * (E.card : ℝ)) := by
          linarith
      _ = (q ^ r + q ^ (r - 1) * ε) * D := h_alg
      _ ≤ (q ^ (r - 1) * (1 + ε)) * D := mul_le_mul_of_nonneg_right hcoef_le hD0
  have h_var_sum : ∑ x ∈ V, bernoulliExp E p (fun M =>
        if Disjoint M (E.filter (fun e => x ∈ verts e))
          then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
          else 0) ≤
      (r : ℝ) * 𝒦         ((C : ℝ) * (d : ℝ)) * (V.card : ℝ) := by
    have hterm : ∀ x ∈ V, bernoulliExp E p (fun M =>
          if Disjoint M (E.filter (fun e => x ∈ verts e))
            then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
            else 0) ≤
        (r : ℝ) * 𝒦         ((C : ℝ) * (d : ℝ)) := by
      intro x hx
      let S := E.filter (fun e => x ∈ verts e)
      let E_x := E \ S
      have hS_sub : S ⊆ E := 𝒶                    _ E
      rw [bernoulliExp_disjoint_filter hS_sub p]
      have hvar := var_surviving_deg_le V E verts r d C ε hr hε0.le hε_le_1 hd_pos hp0 hp1
        h_sub h_unif h_deg h_codeg hx
      have h_eq_E_x : bernoulliExp E_x p (fun M =>
            |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|) =
          bernoulliExp E_x p (fun M =>
            |((S.filter (fun e => Disjoint M (Nstar E verts x e))).card : ℝ) - survMean E verts p x|) := by
        refine 𝒥                rfl fun M hM => ?_
        dsimp only
        rw [hvar.1 M hM]
      rw [h_eq_E_x]
      have hcs := bernoulliExp_abs_le_sqrt_sq (E := E_x) hp0 hp1
        (fun M => ((S.filter (fun e => Disjoint M (Nstar E verts x e))).card : ℝ) - survMean E verts p x)
      have hsqrt_le : 𝒦         (bernoulliExp E_x p (fun M =>
            (((S.filter (fun e => Disjoint M (Nstar E verts x e))).card : ℝ) - survMean E verts p x) ^ 2)) ≤
          (r : ℝ) * 𝒦         ((C : ℝ) * (d : ℝ)) := by
        calc 𝒦         (bernoulliExp E_x p (fun M =>
              (((S.filter (fun e => Disjoint M (Nstar E verts x e))).card : ℝ) - survMean E verts p x) ^ 2))
            ≤ 𝒦         ((r : ℝ) ^ 2 * (C : ℝ) * (d : ℝ)) := 𝓣                 hvar.2
          _ = (r : ℝ) * 𝒦         ((C : ℝ) * (d : ℝ)) := by
              rw [mul_assoc, 𝓾             (sq_nonneg _), 𝔀            (𝒪               _)]
      have h1pS : (1 - p) ^ S.card ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)
      have h0_cs : 0 ≤ bernoulliExp E_x p (fun M =>
            |((S.filter (fun e => Disjoint M (Nstar E verts x e))).card : ℝ) - survMean E verts p x|) := by
        refine 𝓑                 fun M _ => ?_
        exact mul_nonneg (bernoulliWeight_nonneg E_x hp0 hp1 M) (abs_nonneg _)
      calc (1 - p) ^ S.card * bernoulliExp E_x p (fun M =>
            |((S.filter (fun e => Disjoint M (Nstar E verts x e))).card : ℝ) - survMean E verts p x|)
          ≤ 1 * bernoulliExp E_x p (fun M =>
            |((S.filter (fun e => Disjoint M (Nstar E verts x e))).card : ℝ) - survMean E verts p x|) :=
            mul_le_mul_of_nonneg_right h1pS h0_cs
        _ ≤ (r : ℝ) * 𝒦         ((C : ℝ) * (d : ℝ)) := by linarith
    calc ∑ x ∈ V, bernoulliExp E p (fun M =>
          if Disjoint M (E.filter (fun e => x ∈ verts e))
            then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
            else 0)
        ≤ ∑ _x ∈ V, (r : ℝ) * 𝒦         ((C : ℝ) * (d : ℝ)) := 𝒬                 hterm
      _ = (r : ℝ) * 𝒦         ((C : ℝ) * (d : ℝ)) * (V.card : ℝ) := by
          rw [𝒳               , nsmul_eq_mul, mul_comm]
  have hexcess := sum_mean_excess_le V E verts r d C ε hr hε0.le hd_pos hp0 hp1
    h_sub h_unif h_deg h_codeg
  have h_var_r : (r : ℝ) * ∑ x ∈ V, bernoulliExp E p (fun M =>
        if Disjoint M (E.filter (fun e => x ∈ verts e))
          then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
          else 0) ≤
      (r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) * (V.card : ℝ) := by
    calc (r : ℝ) * _ ≤ (r : ℝ) * ((r : ℝ) * 𝒦         ((C : ℝ) * (d : ℝ)) * (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h_var_sum (𝒪               _)
      _ = (r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) * (V.card : ℝ) := by ring
  have h_exc_r : (r : ℝ) * (∑ x ∈ V, max (survMean E verts p x - μ) 0) ≤
      (r : ℝ) * ((r : ℝ) - 1) * ε * D + ε * (r : ℝ) ^ 3 * (C : ℝ) * (V.card : ℝ) := by
    calc (r : ℝ) * _ ≤ (r : ℝ) * (((r : ℝ) - 1) * ε * D + ε * (r : ℝ) ^ 2 * (C : ℝ) * (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hexcess (𝒪               _)
      _ = (r : ℝ) * ((r : ℝ) - 1) * ε * D + ε * (r : ℝ) ^ 3 * (C : ℝ) * (V.card : ℝ) := by ring
  have h_unscaled : bernoulliExp E p
      (fun M => ((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)) ≤
      (q ^ (r - 1) * (1 + ε) + (r : ℝ) * ((r : ℝ) - 1) * ε) * D +
        ((r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) +
          ε * (r : ℝ) ^ 3 * (C : ℝ) + (r : ℝ)) * (V.card : ℝ) := by
    calc bernoulliExp E p
          (fun M => ((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ))
        ≤ μ * bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) -
          (r : ℝ) * bernoulliExp E p (fun M => ((survEdges E verts (uncov V verts M)).card : ℝ)) +
          (r : ℝ) * ∑ x ∈ V, bernoulliExp E p (fun M =>
            if Disjoint M (E.filter (fun e => x ∈ verts e))
              then |(degOf (survEdges E verts (uncov V verts M)) verts x : ℝ) - survMean E verts p x|
              else 0) +
          (r : ℝ) * (∑ x ∈ V, max (survMean E verts p x - μ) 0) + (r : ℝ) * (V.card : ℝ) := hExp_pt
      _ ≤ (q ^ (r - 1) * (1 + ε)) * D +
          (r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) * (V.card : ℝ) +
          ((r : ℝ) * ((r : ℝ) - 1) * ε * D + ε * (r : ℝ) ^ 3 * (C : ℝ) * (V.card : ℝ)) +
          (r : ℝ) * (V.card : ℝ) := add_le_add (add_le_add (add_le_add h_main_diff h_var_r) h_exc_r) le_rfl
      _ = (q ^ (r - 1) * (1 + ε) + (r : ℝ) * ((r : ℝ) - 1) * ε) * D +
          ((r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) +
            ε * (r : ℝ) ^ 3 * (C : ℝ) + (r : ℝ)) * (V.card : ℝ) := by ring
  have h_div_rew : bernoulliExp E p
      (fun M => (((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)) / (d' : ℝ)) =
      (1 / (d' : ℝ)) * bernoulliExp E p
        (fun M => ((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)) := by
    rw [← bernoulliExp_mul_left]
    refine 𝒥                rfl fun M _ => ?_
    dsimp only
    ring
  rw [h_div_rew]
  have hD0 : 0 ≤ D := defect_nonneg V E verts r d h_sub h_unif h_deg
  have h_D_coef := nibble_D_coef_le hr hε0 hε1 hd_eps
  have h_V_coef := nibble_V_coef_le hr hC hε0 hε1 hd_eps hd_C
  calc (1 / (d' : ℝ)) * bernoulliExp E p
        (fun M => ((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ))
      ≤ (1 / (d' : ℝ)) * ((q ^ (r - 1) * (1 + ε) + (r : ℝ) * ((r : ℝ) - 1) * ε) * D +
          ((r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) +
            ε * (r : ℝ) ^ 3 * (C : ℝ) + (r : ℝ)) * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_left h_unscaled (by positivity)
    _ = ((q ^ (r - 1) * (1 + ε) + (r : ℝ) * ((r : ℝ) - 1) * ε) / (d' : ℝ)) * D +
        (((r : ℝ) ^ 2 * 𝒦         ((C : ℝ) * (d : ℝ)) +
          ε * (r : ℝ) ^ 3 * (C : ℝ) + (r : ℝ)) / (d' : ℝ)) * (V.card : ℝ) := by ring
    _ ≤ ((1 + 5 * (r : ℝ) ^ 2 * ε) / (d : ℝ)) * D +
        (12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ))) * (V.card : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right h_D_coef hD0)
          (mul_le_mul_of_nonneg_right h_V_coef (𝒪               _))
    _ = (1 + 5 * (r : ℝ) ^ 2 * ε) * (D / (d : ℝ)) +
        12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) * (V.card : ℝ) := by ring

end OneStep

/-! ### Backwards Nibble Induction and Recurrence Bounds -/

section MultiStep

noncomputable def Δseq (r Δ₀ : ℕ) (ε : ℝ) : ℕ → ℕ
  | 0 => Δ₀
  | i + 1 => nibbleD' r (Δseq r Δ₀ ε i) ε

noncomputable def ABseq (r : ℕ) (ε γ : ℝ) : ℕ → ℝ × ℝ
  | 0 => ((r : ℝ) - 1, 0)
  | m + 1 =>
    let prev := ABseq r ε γ m
    (ε ^ 2 / 2 + 𝒜        (-ε) * prev.1 + γ * prev.2,
     ε * prev.1 + (1 + 5 * (r : ℝ) ^ 2 * ε) * prev.2)

lemma ABseq_nonneg {r : ℕ} {ε γ : ℝ} (hr : 1 ≤ r) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (m : ℕ) :
    0 ≤ (ABseq r ε γ m).1 ∧ 0 ≤ (ABseq r ε γ m).2 := by
  induction m with
  | zero =>
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    simp [ABseq, sub_nonneg.mpr hr1]
  | succ m ih =>
    rcases ih with ⟨hA, hB⟩
    dsimp [ABseq]
    refine ⟨?_, ?_⟩
    · positivity
    · positivity

lemma nibble_induction {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V₀ : Finset α) (E₀ : Finset β) (verts : β → Finset α)
    (r Δ₀ C s : ℕ) (ε γ : ℝ)
    (hr : 2 ≤ r) (hC : 1 ≤ C) (hΔ₀ : 1 ≤ Δ₀)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (r : ℝ))) (hγ0 : 0 ≤ γ)
    (hΔ_lower : ∀ i < s, 4 / ε ≤ (Δseq r Δ₀ ε i : ℝ) ∧ (C : ℝ) ≤ (Δseq r Δ₀ ε i : ℝ))
    (hγ_ge : ∀ i < s, 12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (Δseq r Δ₀ ε i : ℝ)) ≤ γ)
    (_h_sub₀ : ∀ e ∈ E₀, verts e ⊆ V₀)
    (h_unif₀ : ∀ e ∈ E₀, (verts e).card = r)
    (h_reg₀ : ∀ x ∈ V₀, degOf E₀ verts x = Δ₀)
    (h_codeg₀ : ∀ x ∈ V₀, ∀ y ∈ V₀, x ≠ y →
      (E₀.filter (fun e => x ∈ verts e ∧ y ∈ verts e)).card ≤ C) :
    ∀ m ≤ s, ∀ V ⊆ V₀, ∀ E ⊆ E₀,
      (∀ e ∈ E, verts e ⊆ V) →
      (∀ x ∈ V, degOf E verts x ≤ Δseq r Δ₀ ε (s - m)) →
      ∃ 𝒞 ⊆ E₀,
        (∀ x ∈ V, ∃ e ∈ 𝒞, x ∈ verts e) ∧
        (r : ℝ) * (𝒞.card : ℝ) - (V.card : ℝ) ≤
          (ABseq r ε γ m).1 * (V.card : ℝ) +
            (ABseq r ε γ m).2 *
              (((V.card : ℝ) * (Δseq r Δ₀ ε (s - m) : ℝ) - (r : ℝ) * (E.card : ℝ)) /
                (Δseq r Δ₀ ε (s - m) : ℝ)) := by
  intro m hm
  induction m with
  | zero =>
    intro V hVV₀ _ _ _ _
    have hcover : ∀ x ∈ V, ∃ e ∈ E₀, x ∈ verts e := by
      intro x hxV
      have hdeg_pos : 0 < (E₀.filter (fun e => x ∈ verts e)).card := by
        have := h_reg₀ x (hVV₀ hxV)
        rw [degOf] at this
        omega
      rcases 𝓒.mp               hdeg_pos with ⟨e, he⟩
      exact ⟨e, (𝒢.mp                 he).1, (𝒢.mp                 he).2⟩
    choose pick hpickE₀ hpick_mem using hcover
    let 𝒞 : Finset β := V.attach.image (fun x => pick x.1 x.2)
    refine ⟨𝒞, ?_, ?_, ?_⟩
    · intro e he
      rcases 𝓦.mp                he with ⟨x, _, rfl⟩
      exact hpickE₀ x.1 x.2
    · intro x hxV
      exact ⟨pick x hxV, 𝓦.mpr                ⟨⟨x, hxV⟩, 𝔥                 V _, rfl⟩,
        hpick_mem x hxV⟩
    · have hcard : 𝒞.card ≤ V.card := by
        calc 𝒞.card ≤ V.attach.card := 𝔱                   
          _ = V.card := 𝔴                 
      have hcard_r : (𝒞.card : ℝ) ≤ (V.card : ℝ) := 𝒾.mpr           hcard
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := 𝒪               _
      simp only [ABseq, zero_mul, add_zero]
      calc (r : ℝ) * (𝒞.card : ℝ) - (V.card : ℝ)
          ≤ (r : ℝ) * (V.card : ℝ) - (V.card : ℝ) := by linarith [mul_le_mul_of_nonneg_left hcard_r hr0]
        _ = ((r : ℝ) - 1) * (V.card : ℝ) := by ring
  | succ m ih =>
    intro V hVV₀ E hEE₀ h_sub h_deg
    have hm_le : m ≤ s := 𝓩                 hm
    let i := s - (m + 1)
    have hi_lt : i < s := by omega
    have hsm : s - m = i + 1 := by omega
    let d := Δseq r Δ₀ ε i
    let d' := Δseq r Δ₀ ε (i + 1)
    have hd'_def : d' = nibbleD' r d ε := rfl
    have hΔi := hΔ_lower i hi_lt
    have hd_eps : 4 / ε ≤ (d : ℝ) := hΔi.1
    have hd_C : (C : ℝ) ≤ (d : ℝ) := hΔi.2
    have h_unif : ∀ e ∈ E, (verts e).card = r := fun e he => h_unif₀ e (hEE₀ he)
    have h_deg' : ∀ x ∈ V, degOf E verts x ≤ d := by
      intro x hx
      simpa [i] using h_deg x hx
    have h_codeg : ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
        (E.filter (fun e => x ∈ verts e ∧ y ∈ verts e)).card ≤ C := by
      intro x hx y hy hxy
      exact (𝒲                   (𝓪                           _ hEE₀)).trans
        (h_codeg₀ x (hVV₀ hx) y (hVV₀ hy) hxy)
    have hparams := nibble_param_bounds hr hε0 hε1 hd_eps
    rcases hparams with ⟨hd_pos, hp0, hp_le, _, hq_exp, _, _, _, _, _, _, _⟩
    have hp1 : nibbleP d ε ≤ 1 := by linarith
    rcases exp_next_defect_div_le V E verts r d C ε hr hC hε0 hε1 hd_eps hd_C
        h_sub h_unif h_deg' h_codeg with ⟨E'', hE''_sub, hE''_deg, h_exp_D'⟩
    have hIH_M : ∀ M ∈ E.powerset, ∃ 𝒞' ⊆ E₀,
        (∀ x ∈ uncov V verts M, ∃ e ∈ 𝒞', x ∈ verts e) ∧
        (r : ℝ) * (𝒞'.card : ℝ) - ((uncov V verts M).card : ℝ) ≤
          (ABseq r ε γ m).1 * ((uncov V verts M).card : ℝ) +
            (ABseq r ε γ m).2 *
              ((((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)) /
                (d' : ℝ)) := by
      intro M hM
      have hU_sub : uncov V verts M ⊆ V₀ := (𝒶                    _ V).trans hVV₀
      have hE''_E₀ : E'' M ⊆ E₀ :=
        ((hE''_sub M hM).trans (𝒶                    _ E)).trans hEE₀
      have hE''_verts : ∀ e ∈ E'' M, verts e ⊆ uncov V verts M := by
        intro e he
        exact (𝒢.mp                 (hE''_sub M hM he)).2
      have hE''_deg' : ∀ x ∈ uncov V verts M, degOf (E'' M) verts x ≤ Δseq r Δ₀ ε (s - m) := by
        intro x hx
        rw [hsm]
        exact hE''_deg M hM x hx
      simpa [d', hsm] using ih hm_le (uncov V verts M) hU_sub (E'' M) hE''_E₀ hE''_verts hE''_deg'
    let 𝒞' : Finset β → Finset β := fun M =>
      if hM : M ∈ E.powerset then Classical.choose (hIH_M M hM) else ∅
    let 𝒞 : Finset β → Finset β := fun M => M ∪ 𝒞' M
    have hAB_nn := ABseq_nonneg (r := r) (ε := ε) (γ := γ) (by omega : 1 ≤ r) hε0.le hγ0 m
    have h_pt : ∀ M ∈ E.powerset,
        (r : ℝ) * ((𝒞 M).card : ℝ) - (V.card : ℝ) ≤
          ((r : ℝ) * (M.card : ℝ) + ((uncov V verts M).card : ℝ) - (V.card : ℝ)) +
            (ABseq r ε γ m).1 * ((uncov V verts M).card : ℝ) +
            (ABseq r ε γ m).2 *
              ((((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)) /
                (d' : ℝ)) := by
      intro M hM
      have hspec := Classical.choose_spec (hIH_M M hM)
      have h𝒞'_eq : 𝒞' M = Classical.choose (hIH_M M hM) := dif_pos hM
      rw [← h𝒞'_eq] at hspec
      have hcard_le : ((𝒞 M).card : ℝ) ≤ (M.card : ℝ) + ((𝒞' M).card : ℝ) := by
        exact_mod_cast 𝓲                    M (𝒞' M)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := 𝒪               _
      have hr_mul : (r : ℝ) * ((𝒞 M).card : ℝ) ≤ (r : ℝ) * (M.card : ℝ) + (r : ℝ) * ((𝒞' M).card : ℝ) := by
        calc (r : ℝ) * ((𝒞 M).card : ℝ) ≤ (r : ℝ) * ((M.card : ℝ) + ((𝒞' M).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard_le hr0
          _ = (r : ℝ) * (M.card : ℝ) + (r : ℝ) * ((𝒞' M).card : ℝ) := by ring
      linarith [hspec.2.2]
    let p := nibbleP d ε
    let D := (V.card : ℝ) * (d : ℝ) - (r : ℝ) * (E.card : ℝ)
    have hExp_𝒞 : bernoulliExp E p (fun M => (r : ℝ) * ((𝒞 M).card : ℝ) - (V.card : ℝ)) ≤
        (ABseq r ε γ (m + 1)).1 * (V.card : ℝ) + (ABseq r ε γ (m + 1)).2 * (D / (d : ℝ)) := by
      have hm_exp := bernoulliExp_mono E hp0 hp1 h_pt
      rw [bernoulliExp_add, bernoulliExp_add, bernoulliExp_mul_left, bernoulliExp_mul_left] at hm_exp
      have hwaste := exp_waste_le V E verts r d ε hε0.le hd_pos hp1 hq_exp h_sub h_unif h_deg'
      have hU := exp_uncovered_le V E verts d ε hε0.le hd_pos hp1 h_deg'
      rw [← defect_eq_sum V E verts r d h_sub h_unif] at hU
      have hU_exp : bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) ≤
          𝒜        (-ε) * (V.card : ℝ) + ε * (D / (d : ℝ)) := by
        have hqV : nibbleQ d ε * (V.card : ℝ) ≤ 𝒜        (-ε) * (V.card : ℝ) :=
          mul_le_mul_of_nonneg_right hq_exp (𝒪               _)
        have hrew : (ε / (d : ℝ)) * D = ε * (D / (d : ℝ)) := by ring
        linarith
      have h_Am : (ABseq r ε γ m).1 * bernoulliExp E p (fun M => ((uncov V verts M).card : ℝ)) ≤
          (ABseq r ε γ m).1 * (𝒜        (-ε) * (V.card : ℝ) + ε * (D / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hU_exp hAB_nn.1
      have h_Bm : (ABseq r ε γ m).2 * bernoulliExp E p
          (fun M => (((uncov V verts M).card : ℝ) * (d' : ℝ) - (r : ℝ) * ((E'' M).card : ℝ)) / (d' : ℝ)) ≤
          (ABseq r ε γ m).2 * ((1 + 5 * (r : ℝ) ^ 2 * ε) * (D / (d : ℝ)) +
            12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa [d', hd'_def] using h_exp_D') hAB_nn.2
      have h_γB : (ABseq r ε γ m).2 * (12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) * (V.card : ℝ)) ≤
          γ * (ABseq r ε γ m).2 * (V.card : ℝ) := by
        have h1 : 12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) ≤ γ := hγ_ge i hi_lt
        have h2 : 12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) * (V.card : ℝ) ≤ γ * (V.card : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (𝒪               _)
        calc (ABseq r ε γ m).2 * (12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) * (V.card : ℝ))
            ≤ (ABseq r ε γ m).2 * (γ * (V.card : ℝ)) := mul_le_mul_of_nonneg_left h2 hAB_nn.2
          _ = γ * (ABseq r ε γ m).2 * (V.card : ℝ) := by ring
      dsimp [ABseq]
      calc bernoulliExp E p (fun M => (r : ℝ) * ((𝒞 M).card : ℝ) - (V.card : ℝ))
          ≤ (ε ^ 2 / 2) * (V.card : ℝ) +
              (ABseq r ε γ m).1 * (𝒜        (-ε) * (V.card : ℝ) + ε * (D / (d : ℝ))) +
              (ABseq r ε γ m).2 * ((1 + 5 * (r : ℝ) ^ 2 * ε) * (D / (d : ℝ)) +
                12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (d : ℝ)) * (V.card : ℝ)) := by linarith
        _ ≤ (ε ^ 2 / 2) * (V.card : ℝ) +
              (ABseq r ε γ m).1 * (𝒜        (-ε) * (V.card : ℝ) + ε * (D / (d : ℝ))) +
              ((ABseq r ε γ m).2 * ((1 + 5 * (r : ℝ) ^ 2 * ε) * (D / (d : ℝ))) +
                γ * (ABseq r ε γ m).2 * (V.card : ℝ)) := by linarith
        _ = (ε ^ 2 / 2 + 𝒜        (-ε) * (ABseq r ε γ m).1 + γ * (ABseq r ε γ m).2) * (V.card : ℝ) +
              (ε * (ABseq r ε γ m).1 + (1 + 5 * (r : ℝ) ^ 2 * ε) * (ABseq r ε γ m).2) * (D / (d : ℝ)) := by
            ring
    rcases exists_le_bernoulliExp hp0 hp1 hExp_𝒞 with ⟨M, hM, hM_bound⟩
    have hspec := Classical.choose_spec (hIH_M M hM)
    have h𝒞'_eq : 𝒞' M = Classical.choose (hIH_M M hM) := dif_pos hM
    rw [← h𝒞'_eq] at hspec
    refine ⟨𝒞 M, 𝓴                   ((𝒱.mp                   hM).trans hEE₀) hspec.1, ?_, ?_⟩
    · intro x hxV
      by_cases hxU : x ∈ uncov V verts M
      · rcases hspec.2.1 x hxU with ⟨e, he, hxe⟩
        exact ⟨e, 𝓮                      _ he, hxe⟩
      · simp only [uncov, 𝒢                , not_and, not_forall, not_not] at hxU
        rcases hxU hxV with ⟨e, heM, hxe⟩
        exact ⟨e, 𝔢                     _ heM, hxe⟩
    · simpa [i, D, d] using hM_bound

lemma nibble_AB_bounds {r s : ℕ} {ε γ : ℝ}
    (hr : 2 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (r : ℝ))) (hγ0 : 0 ≤ γ)
    (hγ_small : γ * (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) ≤ ε ^ 2 / 2) :
    ∀ m ≤ s,
      (ABseq r ε γ m).1 ≤ 𝒜        (-((m : ℝ) * ε)) * ((r : ℝ) - 1) + 2 * ε ∧
      (ABseq r ε γ m).2 + (r : ℝ) ≤ (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((m : ℝ) * ε)) := by
  intro m hm
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hε_le_18 : ε ≤ 1 / 8 := by
    calc ε ≤ 1 / (4 * (r : ℝ)) := hε1
      _ ≤ 1 / (4 * 2) := by gcongr
      _ = 1 / 8 := by norm_num
  have hε_le_1 : ε ≤ 1 := by linarith
  induction m with
  | zero =>
    simp only [ABseq, 𝓯            , zero_mul, mul_zero, neg_zero, 𝕌            , one_mul, zero_add]
    constructor <;> linarith
  | succ m ih =>
    have hm_le : m ≤ s := 𝓩                 hm
    rcases ih hm_le with ⟨hA, hB⟩
    have hAB_nn := ABseq_nonneg (r := r) (ε := ε) (γ := γ) (by omega : 1 ≤ r) hε0.le hγ0 m
    have hms : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hm_le
    have h_exp_B : 𝒜        (6 * (r : ℝ) ^ 2 * ((m : ℝ) * ε)) ≤
        𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) := by
      apply 𝓔.mpr              
      have : 0 ≤ 6 * (r : ℝ) ^ 2 * ε := by positivity
      calc 6 * (r : ℝ) ^ 2 * ((m : ℝ) * ε) = (6 * (r : ℝ) ^ 2 * ε) * (m : ℝ) := by ring
        _ ≤ (6 * (r : ℝ) ^ 2 * ε) * (s : ℝ) := mul_le_mul_of_nonneg_left hms this
        _ = 6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε) := by ring
    have hBm_le : (ABseq r ε γ m).2 ≤ (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) := by
      have : (ABseq r ε γ m).2 ≤ (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((m : ℝ) * ε)) := by linarith
      calc (ABseq r ε γ m).2 ≤ (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((m : ℝ) * ε)) := this
        _ ≤ (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) :=
            mul_le_mul_of_nonneg_left h_exp_B (by linarith)
    have hγB : γ * (ABseq r ε γ m).2 ≤ ε ^ 2 / 2 := by
      calc γ * (ABseq r ε γ m).2 ≤ γ * ((r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε))) :=
            mul_le_mul_of_nonneg_left hBm_le hγ0
        _ = γ * (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) := by ring
        _ ≤ ε ^ 2 / 2 := hγ_small
    have hexp_eps : 𝒜        (-ε) ≤ 1 - ε / 2 := exp_neg_le_one_sub_half hε0.le hε_le_1
    have h_exp_A : 𝒜        (-ε) * (ABseq r ε γ m).1 ≤
        𝒜        (-(((m + 1 : ℕ) : ℝ) * ε)) * ((r : ℝ) - 1) + 2 * ε - ε ^ 2 := by
      have hexp0 : 0 ≤ 𝒜        (-ε) := (𝓃            _).le
      have h1 : 𝒜        (-ε) * (ABseq r ε γ m).1 ≤
          𝒜        (-ε) * (𝒜        (-((m : ℝ) * ε)) * ((r : ℝ) - 1) + 2 * ε) :=
        mul_le_mul_of_nonneg_left hA hexp0
      have h2 : 𝒜        (-ε) * 𝒜        (-((m : ℝ) * ε)) =
          𝒜        (-(((m + 1 : ℕ) : ℝ) * ε)) := by
        rw [← 𝓢           ]
        congr 1
        push_cast
        ring
      have h3 : 𝒜        (-ε) * (2 * ε) ≤ (1 - ε / 2) * (2 * ε) :=
        mul_le_mul_of_nonneg_right hexp_eps (by positivity)
      calc 𝒜        (-ε) * (ABseq r ε γ m).1
          ≤ 𝒜        (-ε) * 𝒜        (-((m : ℝ) * ε)) * ((r : ℝ) - 1) +
              𝒜        (-ε) * (2 * ε) := by linarith
        _ = 𝒜        (-(((m + 1 : ℕ) : ℝ) * ε)) * ((r : ℝ) - 1) + 𝒜        (-ε) * (2 * ε) := by
              rw [h2]
        _ ≤ 𝒜        (-(((m + 1 : ℕ) : ℝ) * ε)) * ((r : ℝ) - 1) + (1 - ε / 2) * (2 * ε) := by
              linarith
        _ = 𝒜        (-(((m + 1 : ℕ) : ℝ) * ε)) * ((r : ℝ) - 1) + 2 * ε - ε ^ 2 := by ring
    have hA_le_r : (ABseq r ε γ m).1 ≤ (r : ℝ) := by
      have h_exp1 : 𝒜        (-((m : ℝ) * ε)) ≤ 1 := by
        rw [𝕎                  ]
        have : 0 ≤ (m : ℝ) * ε := mul_nonneg (𝒪               _) hε0.le
        linarith
      have hr1 : 0 ≤ (r : ℝ) - 1 := by linarith
      calc (ABseq r ε γ m).1 ≤ 𝒜        (-((m : ℝ) * ε)) * ((r : ℝ) - 1) + 2 * ε := hA
        _ ≤ 1 * ((r : ℝ) - 1) + 2 * (1 / 8) := by
            gcongr
        _ ≤ (r : ℝ) := by linarith
    have hB_next : (ABseq r ε γ (m + 1)).2 + (r : ℝ) ≤
        (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ε)) := by
      have h_step : (ABseq r ε γ (m + 1)).2 + (r : ℝ) ≤
          (1 + 6 * (r : ℝ) ^ 2 * ε) * ((ABseq r ε γ m).2 + (r : ℝ)) := by
        dsimp [ABseq]
        have hεA : ε * (ABseq r ε γ m).1 ≤ ε * (r : ℝ) := mul_le_mul_of_nonneg_left hA_le_r hε0.le
        have hr_sq : (r : ℝ) ≤ 6 * (r : ℝ) ^ 3 := by nlinarith
        have h_extra1 : 0 ≤ (r : ℝ) ^ 2 * ε * (ABseq r ε γ m).2 :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hε0.le) hAB_nn.2
        have h_extra2 : ε * (r : ℝ) ≤ 6 * (r : ℝ) ^ 3 * ε := by
          have := mul_le_mul_of_nonneg_right hr_sq hε0.le
          linarith
        calc ε * (ABseq r ε γ m).1 + (1 + 5 * (r : ℝ) ^ 2 * ε) * (ABseq r ε γ m).2 + (r : ℝ)
            ≤ ε * (r : ℝ) + (1 + 5 * (r : ℝ) ^ 2 * ε) * (ABseq r ε γ m).2 + (r : ℝ) := by linarith
          _ ≤ 6 * (r : ℝ) ^ 3 * ε + (1 + 5 * (r : ℝ) ^ 2 * ε) * (ABseq r ε γ m).2 + (r : ℝ) := by linarith
          _ ≤ 6 * (r : ℝ) ^ 3 * ε + (1 + 5 * (r : ℝ) ^ 2 * ε) * (ABseq r ε γ m).2 +
                (r : ℝ) + (r : ℝ) ^ 2 * ε * (ABseq r ε γ m).2 := by linarith
          _ = (1 + 6 * (r : ℝ) ^ 2 * ε) * ((ABseq r ε γ m).2 + (r : ℝ)) := by ring
      have hexp_step : 1 + 6 * (r : ℝ) ^ 2 * ε ≤ 𝒜        (6 * (r : ℝ) ^ 2 * ε) := by
        have := 𝓙                   (6 * (r : ℝ) ^ 2 * ε)
        linarith
      calc (ABseq r ε γ (m + 1)).2 + (r : ℝ)
          ≤ (1 + 6 * (r : ℝ) ^ 2 * ε) * ((ABseq r ε γ m).2 + (r : ℝ)) := h_step
        _ ≤ 𝒜        (6 * (r : ℝ) ^ 2 * ε) * ((r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((m : ℝ) * ε))) := by
            refine mul_le_mul hexp_step hB (add_nonneg hAB_nn.2 (𝒪               _)) (𝓃            _).le
        _ = (r : ℝ) * (𝒜        (6 * (r : ℝ) ^ 2 * ε) * 𝒜        (6 * (r : ℝ) ^ 2 * ((m : ℝ) * ε))) := by ring
        _ = (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * ε)) := by
            congr 1
            rw [← 𝓢           ]
            congr 1
            push_cast
            ring
    refine ⟨?_, hB_next⟩
    dsimp [ABseq]
    linarith

lemma nibble_delta_lower {r Δ₀ s : ℕ} {ε : ℝ}
    (hr : 2 ≤ r) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (r : ℝ)))
    (h_low : ∀ i < s, 4 / ε ≤ 𝒜        (-(2 * (r : ℝ) * (i : ℝ) * ε)) * (Δ₀ : ℝ)) :
    ∀ i ≤ s, 𝒜        (-(2 * (r : ℝ) * (i : ℝ) * ε)) * (Δ₀ : ℝ) ≤ (Δseq r Δ₀ ε i : ℝ) := by
  intro i hi
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hε_le_1 : ε ≤ 1 := by
    calc ε ≤ 1 / (4 * (r : ℝ)) := hε1
      _ ≤ 1 / (4 * 2) := by gcongr
      _ ≤ 1 := by norm_num
  induction i with
  | zero =>
    simp [Δseq]
  | succ i ih =>
    have hi_lt : i < s := by omega
    have h_ih := ih (𝓩                 hi)
    have h_d_eps : 4 / ε ≤ (Δseq r Δ₀ ε i : ℝ) := (h_low i hi_lt).trans h_ih
    have hparams := nibble_param_bounds hr hε0 hε1 h_d_eps
    rcases hparams with ⟨_, _, _, hq_ge, _, _, _, _, hd'_lower, _, _, _⟩
    have hqr_lin : 1 - ((r - 1 : ℕ) : ℝ) * ε ≤ (nibbleQ (Δseq r Δ₀ ε i) ε) ^ (r - 1) := by
      have h1eps0 : 0 ≤ 1 - ε := by linarith
      calc 1 - ((r - 1 : ℕ) : ℝ) * ε ≤ (1 - ε) ^ (r - 1) :=
            one_sub_mul_le_pow_real hε0.le hε_le_1 (r - 1)
        _ ≤ (nibbleQ (Δseq r Δ₀ ε i) ε) ^ (r - 1) := pow_le_pow_left₀ h1eps0 hq_ge (r - 1)
    have h_1r_eps : 1 - (r : ℝ) * ε ≤ (1 - ε / 2) * (nibbleQ (Δseq r Δ₀ ε i) ε) ^ (r - 1) := by
      have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        push_cast [𝓇            (by omega : 1 ≤ r)]
        rfl
      have h1_pos : 0 ≤ 1 - ε / 2 := by linarith
      have hprod : 1 - (r : ℝ) * ε ≤ (1 - ε / 2) * (1 - ((r - 1 : ℕ) : ℝ) * ε) := by
        rw [hr1_cast]
        have : 0 ≤ ((r : ℝ) - 1) * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        nlinarith
      calc 1 - (r : ℝ) * ε ≤ (1 - ε / 2) * (1 - ((r - 1 : ℕ) : ℝ) * ε) := hprod
        _ ≤ (1 - ε / 2) * (nibbleQ (Δseq r Δ₀ ε i) ε) ^ (r - 1) :=
            mul_le_mul_of_nonneg_left hqr_lin h1_pos
    have h_r_eps_half : (r : ℝ) * ε ≤ 1 / 2 := by
      rw [mul_comm]
      calc ε * (r : ℝ) ≤ (1 / (4 * (r : ℝ))) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hε1 (𝒪               _)
        _ = 1 / 4 := by field_simp [(by positivity : (r : ℝ) ≠ 0)]
        _ ≤ 1 / 2 := by norm_num
    have h_exp_r : 𝒜        (-(2 * ((r : ℝ) * ε))) ≤ 1 - (r : ℝ) * ε :=
      exp_neg_two_mul_le_one_sub (by positivity) h_r_eps_half
    have h_d'_step : 𝒜        (-(2 * ((r : ℝ) * ε))) * (Δseq r Δ₀ ε i : ℝ) ≤
        (Δseq r Δ₀ ε (i + 1) : ℝ) := by
      have hd_nn : 0 ≤ (Δseq r Δ₀ ε i : ℝ) := 𝒪               _
      calc 𝒜        (-(2 * ((r : ℝ) * ε))) * (Δseq r Δ₀ ε i : ℝ)
          ≤ (1 - (r : ℝ) * ε) * (Δseq r Δ₀ ε i : ℝ) := mul_le_mul_of_nonneg_right h_exp_r hd_nn
        _ ≤ ((1 - ε / 2) * (nibbleQ (Δseq r Δ₀ ε i) ε) ^ (r - 1)) * (Δseq r Δ₀ ε i : ℝ) :=
            mul_le_mul_of_nonneg_right h_1r_eps hd_nn
        _ = (1 - ε / 2) * nibbleMu r (Δseq r Δ₀ ε i) ε := by
            dsimp [nibbleMu]; ring
        _ ≤ (nibbleD' r (Δseq r Δ₀ ε i) ε : ℝ) := hd'_lower
        _ = (Δseq r Δ₀ ε (i + 1) : ℝ) := rfl
    calc 𝒜        (-(2 * (r : ℝ) * (((i + 1 : ℕ) : ℝ)) * ε)) * (Δ₀ : ℝ)
        = 𝒜        (-(2 * ((r : ℝ) * ε))) *
            (𝒜        (-(2 * (r : ℝ) * (i : ℝ) * ε)) * (Δ₀ : ℝ)) := by
          rw [← mul_assoc, ← 𝓢           ]
          congr 2
          push_cast
          ring
      _ ≤ 𝒜        (-(2 * ((r : ℝ) * ε))) * (Δseq r Δ₀ ε i : ℝ) :=
          mul_le_mul_of_nonneg_left h_ih (𝓃            _).le
      _ ≤ (Δseq r Δ₀ ε (i + 1) : ℝ) := h_d'_step

lemma hypergraph_covering_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V₀ : Finset α) (E₀ : Finset β) (verts : β → Finset α)
    (r Δ₀ C : ℕ) (ε : ℝ)
    (hr : 2 ≤ r) (hC : 1 ≤ C) (hΔ₀ : 1 ≤ Δ₀)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (r : ℝ)))
    (h_sub₀ : ∀ e ∈ E₀, verts e ⊆ V₀)
    (h_unif₀ : ∀ e ∈ E₀, (verts e).card = r)
    (h_reg₀ : ∀ x ∈ V₀, degOf E₀ verts x = Δ₀)
    (h_codeg₀ : ∀ x ∈ V₀, ∀ y ∈ V₀, x ≠ y →
      (E₀.filter (fun e => x ∈ verts e ∧ y ∈ verts e)).card ≤ C)
    (hΔ_big : let s := 𝓬        (𝒰        (1 / ε) / ε)
      4 / ε ≤ 𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))
    (hC_big : let s := 𝓬        (𝒰        (1 / ε) / ε)
      (C : ℝ) ≤ 𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))
    (hγ_big : let s := 𝓬        (𝒰        (1 / ε) / ε)
      12 * (r : ℝ) ^ 3 *
        𝒦         ((C : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))) *
        (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) ≤ ε ^ 2 / 2) :
    ∃ 𝒞 ⊆ E₀,
      (∀ x ∈ V₀, ∃ e ∈ 𝒞, x ∈ verts e) ∧
      (r : ℝ) * (𝒞.card : ℝ) ≤ (1 + ((r : ℝ) + 1) * ε) * (V₀.card : ℝ) := by
  let s := 𝓬        (𝒰        (1 / ε) / ε)
  let tailΔ := 𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ)
  let γ := 12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / tailΔ)
  have hγ0 : 0 ≤ γ := by positivity
  have h_exp_mono : ∀ i < s, tailΔ ≤ 𝒜        (-(2 * (r : ℝ) * (i : ℝ) * ε)) * (Δ₀ : ℝ) := by
    intro i hi
    have his : (i : ℝ) ≤ (s : ℝ) := by exact_mod_cast hi.le
    have hle : -(2 * (r : ℝ) * ((s : ℝ) * ε)) ≤ -(2 * (r : ℝ) * (i : ℝ) * ε) := by
      have : 0 ≤ 2 * (r : ℝ) * ε := by positivity
      calc -(2 * (r : ℝ) * ((s : ℝ) * ε)) = -(2 * (r : ℝ) * ε) * (s : ℝ) := by ring
        _ ≤ -(2 * (r : ℝ) * ε) * (i : ℝ) := by nlinarith
        _ = -(2 * (r : ℝ) * (i : ℝ) * ε) := by ring
    exact mul_le_mul_of_nonneg_right (𝓔.mpr               hle) (𝒪               _)
  have h_low_seq : ∀ i < s, 4 / ε ≤ 𝒜        (-(2 * (r : ℝ) * (i : ℝ) * ε)) * (Δ₀ : ℝ) :=
    fun i hi => hΔ_big.trans (h_exp_mono i hi)
  have h_delta_seq := nibble_delta_lower hr hε0 hε1 h_low_seq
  have hΔ_lower : ∀ i < s, 4 / ε ≤ (Δseq r Δ₀ ε i : ℝ) ∧ (C : ℝ) ≤ (Δseq r Δ₀ ε i : ℝ) := by
    intro i hi
    have h1 := h_delta_seq i hi.le
    exact ⟨hΔ_big.trans ((h_exp_mono i hi).trans h1), hC_big.trans ((h_exp_mono i hi).trans h1)⟩
  have hγ_ge : ∀ i < s, 12 * (r : ℝ) ^ 3 * 𝒦         ((C : ℝ) / (Δseq r Δ₀ ε i : ℝ)) ≤ γ := by
    intro i hi
    have htail_pos : 0 < tailΔ := by
      have : 0 < 4 / ε := by positivity
      linarith
    have htail_le : tailΔ ≤ (Δseq r Δ₀ ε i : ℝ) := (h_exp_mono i hi).trans (h_delta_seq i hi.le)
    refine mul_le_mul_of_nonneg_left (𝓣                 ?_) (by positivity)
    exact div_le_div_of_nonneg_left (𝒪               _) htail_pos htail_le
  have h_deg_top : ∀ x ∈ V₀, degOf E₀ verts x ≤ Δseq r Δ₀ ε (s - s) := by
    intro x hx
    rw [𝔃           , Δseq, h_reg₀ x hx]
  rcases nibble_induction V₀ E₀ verts r Δ₀ C s ε γ hr hC hΔ₀ hε0 hε1 hγ0
      hΔ_lower hγ_ge h_sub₀ h_unif₀ h_reg₀ h_codeg₀ s le_rfl V₀ 𝓖                
      E₀ 𝓖                 h_sub₀ h_deg_top with ⟨𝒞, h𝒞_sub, h𝒞_cov, h𝒞_bound⟩
  have hD0 : (V₀.card : ℝ) * (Δseq r Δ₀ ε (s - s) : ℝ) - (r : ℝ) * (E₀.card : ℝ) = 0 := by
    rw [𝔃           , Δseq, defect_eq_sum V₀ E₀ verts r Δ₀ h_sub₀ h_unif₀]
    refine 𝓚                  fun x hx => ?_
    rw [h_reg₀ x hx, sub_self]
  rw [hD0, zero_div, mul_zero, add_zero] at h𝒞_bound
  have hAB := nibble_AB_bounds hr hε0 hε1 hγ0 hγ_big s le_rfl
  have hs_ge : 𝒰        (1 / ε) ≤ (s : ℝ) * ε := by
    have hceil := Nat.le_ceil (𝒰        (1 / ε) / ε)
    change 𝒰        (1 / ε) / ε ≤ (s : ℝ) at hceil
    exact (div_le_iff₀ hε0).mp hceil
  have hexp_s : 𝒜        (-((s : ℝ) * ε)) ≤ ε := by
    have h1 : 𝒜        (-((s : ℝ) * ε)) ≤ 𝒜        (-𝒰        (1 / ε)) :=
      𝓔.mpr               (by linarith)
    have h2 : 𝒜        (-𝒰        (1 / ε)) = ε := by
      rw [𝓓           , 𝔂            (by positivity), inv_div, div_one]
    exact h1.trans_eq h2
  have hA_bound : (ABseq r ε γ s).1 ≤ ((r : ℝ) + 1) * ε := by
    have hr1 : 0 ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      linarith
    calc (ABseq r ε γ s).1 ≤ 𝒜        (-((s : ℝ) * ε)) * ((r : ℝ) - 1) + 2 * ε := hAB.1
      _ ≤ ε * ((r : ℝ) - 1) + 2 * ε :=
          add_le_add (mul_le_mul_of_nonneg_right hexp_s hr1) le_rfl
      _ = ((r : ℝ) + 1) * ε := by ring
  refine ⟨𝒞, h𝒞_sub, h𝒞_cov, ?_⟩
  have hV_mul : (ABseq r ε γ s).1 * (V₀.card : ℝ) ≤ ((r : ℝ) + 1) * ε * (V₀.card : ℝ) :=
    mul_le_mul_of_nonneg_right hA_bound (𝒪               _)
  linarith

end MultiStep

/-! ### Covering Design Instantiation and Asymptotics -/

section CoveringDesign

lemma card_powersetCard_superset {v k : ℕ} (S : Finset (Fin v)) (hS : S.card ≤ k) :
    ((𝓂.powersetCard           k).filter (fun B => S ⊆ B)).card =
      (v - S.card).choose (k - S.card) := by
  have hbij : ((𝓂           \ S).powersetCard (k - S.card)).card =
      ((𝓂.powersetCard           k).filter (fun B => S ⊆ B)).card := by
    refine 𝔳               (fun A _ => A ∪ S) ?_ ?_ ?_
    · intro A hA
      rw [𝒩                      ] at hA
      have hdisj : Disjoint A S := 𝒵.mpr                    fun x hxA hxS =>
        (𝒽.mp                (hA.1 hxA)).2 hxS
      rw [𝒢                , 𝒩                      ]
      refine ⟨⟨𝓈                  _, ?_⟩, 𝔖                        ⟩
      rw [𝔬                             hdisj, hA.2, 𝓼                  hS]
    · intro A₁ hA₁ A₂ hA₂ hEq
      rw [𝒩                      ] at hA₁ hA₂
      have hd1 : Disjoint A₁ S := 𝒵.mpr                    fun x hxA hxS =>
        (𝒽.mp                (hA₁.1 hxA)).2 hxS
      have hd2 : Disjoint A₂ S := 𝒵.mpr                    fun x hxA hxS =>
        (𝒽.mp                (hA₂.1 hxA)).2 hxS
      have hs1 : (A₁ ∪ S) \ S = A₁ := by
        ext x
        simp only [𝒽               , 𝓥               ]
        exact ⟨fun ⟨h, hxS⟩ => h.resolve_right hxS,
          fun hx => ⟨Or.inl hx, fun hxS => 𝒵.mp                    hd1 hx hxS⟩⟩
      have hs2 : (A₂ ∪ S) \ S = A₂ := by
        ext x
        simp only [𝒽               , 𝓥               ]
        exact ⟨fun ⟨h, hxS⟩ => h.resolve_right hxS,
          fun hx => ⟨Or.inl hx, fun hxS => 𝒵.mp                    hd2 hx hxS⟩⟩
      rw [← hs1, hEq, hs2]
    · intro B hB
      rw [𝒢                , 𝒩                      ] at hB
      refine ⟨B \ S, 𝒩.mpr                       ⟨?_, ?_⟩, 𝔛                            hB.2⟩
      · intro x hx
        exact 𝒽.mpr                ⟨𝔡               _, (𝒽.mp                hx).2⟩
      · rw [𝓫                           hB.2, hB.1.2]
  rw [← hbij, 𝒻                       , 𝓫                           (𝓈                  S),
    𝓋               , 𝓊               ]

lemma two_le_choose_of_lt : ∀ {k t : ℕ}, 1 ≤ t → t < k → 2 ≤ k.choose t
  | 0, _, _, htk => by omega
  | k + 1, t, ht1, htk => by
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      simp only [Nat.choose_one_right]
      omega
    · by_cases ht_eqk : t = k
      · subst ht_eqk
        simp only [Nat.choose_succ_self_right]
        omega
      · have htk' : t < k := by omega
        have ht_ge1 : 1 ≤ t := ht1
        have ih := two_le_choose_of_lt ht_ge1 htk'
        have ht_pos : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rcases ht_pos with ⟨t', rfl⟩
        rw [𝓅                   ]
        change 2 ≤ k.choose t' + k.choose (t' + 1)
        omega

lemma choose_le_choose_of_diff_eq (d : ℕ) :
    ∀ a b : ℕ, a ≤ b → (d + a).choose a ≤ (d + b).choose b
  | 0, 0, _ => le_rfl
  | _ + 1, 0, hab => by omega
  | a, b + 1, hab => by
    by_cases heq : a = b + 1
    · subst heq; exact le_rfl
    · have hab' : a ≤ b := by omega
      have ih := choose_le_choose_of_diff_eq d a b hab'
      have hsucc : (d + (b + 1)).choose (b + 1) = (d + b).choose b + (d + b).choose (b + 1) := by
        rw [show d + (b + 1) = (d + b) + 1 by omega]
        exact 𝓅                    (d + b) b
      omega

lemma n_le_choose_of_lt : ∀ n a : ℕ, 1 ≤ a → a < n → n ≤ n.choose a
  | 0, _, _, han => by omega
  | n + 1, a, ha1, han => by
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      simp
    · by_cases ha_eqn : a = n
      · subst ha_eqn
        simp
      · have han' : a < n := by omega
        have ih := n_le_choose_of_lt n a ha1 han'
        have ha_pos : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rcases ha_pos with ⟨a', rfl⟩
        rw [𝓅                   ]
        have hpos : 0 < n.choose a' := 𝓐              (by omega)
        change n + 1 ≤ n.choose a' + n.choose (a' + 1)
        omega

lemma succ_mul_choose_eq_mul_succ :
    ∀ n j : ℕ, (n + 1) * n.choose j = (j + 1) * (n + 1).choose (j + 1)
  | 0, 0 => by simp
  | 0, j + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]
  | n + 1, 0 => by simp
  | n + 1, j + 1 => by
    have ih1 := succ_mul_choose_eq_mul_succ n j
    have ih2 := succ_mul_choose_eq_mul_succ n (j + 1)
    rw [𝓅                    (n + 1) (j + 1)]
    have hsum : (n + 1).choose (j + 1) = n.choose j + n.choose (j + 1) :=
      𝓅                    n j
    calc (n + 1 + 1) * (n + 1).choose (j + 1)
        = (n + 1) * (n + 1).choose (j + 1) + (n + 1).choose (j + 1) := by ring
      _ = (n + 1) * n.choose j + (n + 1) * n.choose (j + 1) + (n + 1).choose (j + 1) := by
          rw [hsum]; ring
      _ = (j + 1) * (n + 1).choose (j + 1) + (j + 1 + 1) * (n + 1).choose (j + 2) +
            (n + 1).choose (j + 1) := by rw [ih1, ih2]
      _ = (j + 1 + 1) * ((n + 1).choose (j + 1) + (n + 1).choose (j + 2)) := by ring

lemma covering_binoms {v k t : ℕ} (ht1 : 1 ≤ t) (htk : t < k) (hv : 2 * k ≤ v) :
    let Δ₀ := (v - t).choose (k - t)
    let C := (v - t - 1).choose (k - t - 1)
    1 ≤ C ∧ C ≤ Δ₀ ∧ (v : ℝ) / 2 ≤ (Δ₀ : ℝ) ∧ (C : ℝ) / (Δ₀ : ℝ) ≤ 2 * (k : ℝ) / (v : ℝ) := by
  intro Δ₀ C
  have hC1 : 1 ≤ C := 𝓐              (by omega)
  have hCΔ : C ≤ Δ₀ := by
    have h1 : v - t - 1 = (v - k) + (k - t - 1) := by omega
    have h2 : v - t = (v - k) + (k - t) := by omega
    dsimp [C, Δ₀]
    rw [h1, h2]
    exact choose_le_choose_of_diff_eq (v - k) (k - t - 1) (k - t) (by omega)
  have hvt_le_Δ : v - t ≤ Δ₀ := n_le_choose_of_lt (v - t) (k - t) (by omega) (by omega)
  have hv2_le_vt : (v : ℝ) / 2 ≤ ((v - t : ℕ) : ℝ) := by
    have hnat : v ≤ 2 * (v - t) := by omega
    have hr : (v : ℝ) ≤ 2 * ((v - t : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hv2_le_Δ : (v : ℝ) / 2 ≤ (Δ₀ : ℝ) := by
    have : ((v - t : ℕ) : ℝ) ≤ (Δ₀ : ℝ) := 𝒾.mpr           hvt_le_Δ
    linarith
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have : 0 < v := by omega
    exact_mod_cast this
  have hΔ_pos : (0 : ℝ) < (Δ₀ : ℝ) := by linarith
  have hvt_pos : (0 : ℝ) < ((v - t : ℕ) : ℝ) := by linarith
  have hratio_nat : (v - t) * C = (k - t) * Δ₀ := by
    have h := succ_mul_choose_eq_mul_succ (v - t - 1) (k - t - 1)
    have h1 : v - t - 1 + 1 = v - t := by omega
    have h2 : k - t - 1 + 1 = k - t := by omega
    rwa [h1, h2] at h
  have hratio_real : ((v - t : ℕ) : ℝ) * (C : ℝ) = ((k - t : ℕ) : ℝ) * (Δ₀ : ℝ) := by
    exact_mod_cast hratio_nat
  have hC_div : (C : ℝ) / (Δ₀ : ℝ) ≤ 2 * (k : ℝ) / (v : ℝ) := by
    have heq : (C : ℝ) / (Δ₀ : ℝ) = ((k - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ) := by
      rw [div_eq_div_iff hΔ_pos.ne' hvt_pos.ne']
      linarith
    have hkt_le : ((k - t : ℕ) : ℝ) ≤ (k : ℝ) := 𝒾.mpr           (𝓭          k t)
    calc (C : ℝ) / (Δ₀ : ℝ) = ((k - t : ℕ) : ℝ) / ((v - t : ℕ) : ℝ) := heq
      _ ≤ (k : ℝ) / ((v : ℝ) / 2) := div_le_div₀ (𝒪               _) hkt_le (by linarith) hv2_le_vt
      _ = 2 * (k : ℝ) / (v : ℝ) := by ring
  exact ⟨hC1, hCΔ, hv2_le_Δ, hC_div⟩

lemma coveringDensity_upper_bound :
    ∀ k t : ℕ, 1 ≤ t → t < k →
      ∃ (C : ℝ) (N : ℕ), 0 < C ∧ max k 2 ≤ N ∧
        ∀ v : ℕ, N ≤ v →
          OMA.S_opg_covering_designs.coveringDensity v k t ≤
            1 + C * 𝓏         (𝒰        (v : ℝ)) (-(1 / ((k.choose t : ℝ) - 1))) := by
  intro k t ht1 htk
  let r := k.choose t
  have hr2 : 2 ≤ r := two_le_choose_of_lt ht1 htk
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  let expPow : ℝ := -(1 / ((r : ℝ) - 1))
  have hexpPow_neg : expPow < 0 := by
    dsimp [expPow]
    exact neg_lt_zero.mpr (one_div_pos.mpr hr1_pos)
  have hexpPow_ge : -1 ≤ expPow := by
    dsimp [expPow]
    have : (1 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have : 1 / ((r : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ this hr1_pos.le
    linarith
  let epsFn : ℕ → ℝ := fun v => 𝓏         (𝒰        (v : ℝ)) expPow
  have hlog_atTop : Tendsto (fun v : ℕ => 𝒰        (v : ℝ)) atTop atTop :=
    𝓱.comp                      tendsto_natCast_atTop_atTop
  have heps_tendsto : Tendsto epsFn atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos one_pos hr1_pos)).comp hlog_atTop
  have hev_eps : ∀ᶠ v : ℕ in atTop, epsFn v ≤ 1 / (4 * (r : ℝ)) :=
    heps_tendsto.eventually (Iic_mem_nhds (by positivity))
  let P : ℕ := 2 * (6 * r ^ 2 + r + 2)
  have hlog_div : Tendsto (fun v : ℕ => (𝒰        (v : ℝ)) ^ P / (v : ℝ)) atTop (𝓝 0) := by
    have h := (𝔶                                      1 0 P one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  let K₀ : ℝ :=
    8 * 𝒜        (2 * (r : ℝ)) +
    2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) +
    2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) * (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2)) ^ 2
  have hK₀_pos : 0 < K₀ := by positivity
  have hev_K₀ : ∀ᶠ v : ℕ in atTop, (𝒰        (v : ℝ)) ^ P / (v : ℝ) ≤ K₀⁻¹ :=
    hlog_div.eventually (Iic_mem_nhds (inv_pos.mpr hK₀_pos))
  have hev_all : ∀ᶠ v : ℕ in atTop,
      max (2 * k) 3 ≤ v ∧ epsFn v ≤ 1 / (4 * (r : ℝ)) ∧ (𝒰        (v : ℝ)) ^ P / (v : ℝ) ≤ K₀⁻¹ :=
    (eventually_ge_atTop (max (2 * k) 3)).and (hev_eps.and hev_K₀)
  rcases eventually_atTop.mp hev_all with ⟨N, hN⟩
  have hN_ge : max k 2 ≤ N := by
    have hNN := hN N le_rfl
    omega
  refine ⟨(r : ℝ) + 1, N, by positivity, hN_ge, ?_⟩
  intro v hvN
  rcases hN v hvN with ⟨hv_base, hv_eps_le, hv_K₀⟩
  have hv_k2 : 2 * k ≤ v := le_trans (le_max_left _ _) hv_base
  have hv3 : 3 ≤ v := le_trans (le_max_right _ _) hv_base
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have : 0 < v := by omega
    exact_mod_cast this
  have hlog_ge1 : 1 ≤ 𝒰        (v : ℝ) := by
    have h3v : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
    have hexp1 : 𝒜        1 < (3 : ℝ) := 𝕍.trans                  (by norm_num)
    have hexp_le : 𝒜        1 ≤ (v : ℝ) := by linarith
    calc (1 : ℝ) = 𝒰        (𝒜        1) := (𝕆            1).symm
      _ ≤ 𝒰        (v : ℝ) := 𝕄               (𝓃            1) hexp_le
  have hlog_pos : 0 < 𝒰        (v : ℝ) := by linarith
  let ε := epsFn v
  have hε0 : 0 < ε := 𝕁                    hlog_pos expPow
  have hε_le1 : ε ≤ 1 := by
    calc ε = 𝓏         (𝒰        (v : ℝ)) expPow := rfl
      _ ≤ 𝓏         (𝒰        (v : ℝ)) 0 := 𝓧                                hlog_ge1 hexpPow_neg.le
      _ = 1 := 𝕀              _
  have h_invlog_le_ε : (𝒰        (v : ℝ))⁻¹ ≤ ε := by
    calc (𝒰        (v : ℝ))⁻¹ = 𝓏         (𝒰        (v : ℝ)) (-1) := (𝕂                 _).symm
      _ ≤ 𝓏         (𝒰        (v : ℝ)) expPow := 𝓧                                hlog_ge1 hexpPow_ge
  have h_K₀_mul : K₀ ≤ ε ^ P * (v : ℝ) := by
    have h_inv_pow : (𝒰        (v : ℝ) ^ P)⁻¹ ≤ ε ^ P := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hlog_pos.le) h_invlog_le_ε P
    have h_v_div : K₀ ≤ (v : ℝ) / (𝒰        (v : ℝ)) ^ P := by
      have hdiv_pos : 0 < (𝒰        (v : ℝ)) ^ P / (v : ℝ) := div_pos (pow_pos hlog_pos P) hv_pos
      have h1 := inv_anti₀ hdiv_pos hv_K₀
      simpa [inv_div] using h1
    calc K₀ ≤ (v : ℝ) / (𝒰        (v : ℝ)) ^ P := h_v_div
      _ = (𝒰        (v : ℝ) ^ P)⁻¹ * (v : ℝ) := by ring
      _ ≤ ε ^ P * (v : ℝ) := mul_le_mul_of_nonneg_right h_inv_pow hv_pos.le
  have h_t1 : 8 * 𝒜        (2 * (r : ℝ)) ≤ K₀ := by
    have : 0 ≤ 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) := by positivity
    have : 0 ≤ 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) *
        (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2)) ^ 2 := by positivity
    dsimp [K₀]
    linarith
  have h_t2 : 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) ≤ K₀ := by
    have : 0 ≤ 8 * 𝒜        (2 * (r : ℝ)) := by positivity
    have : 0 ≤ 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) *
        (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2)) ^ 2 := by positivity
    dsimp [K₀]
    linarith
  have h_t3 : 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) *
      (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2)) ^ 2 ≤ K₀ := by
    have : 0 ≤ 8 * 𝒜        (2 * (r : ℝ)) := by positivity
    have : 0 ≤ 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) := by positivity
    dsimp [K₀]
    linarith
  have h_eps_pow_le : ∀ m : ℕ, m ≤ P → ε ^ P ≤ ε ^ m := fun m hm =>
    pow_le_pow_of_le_one hε0.le hε_le1 hm
  have h_P_ge1 : 2 * r + 1 ≤ P := by dsimp [P]; omega
  have h_P_ge0 : 2 * r ≤ P := by dsimp [P]; omega
  let Δ₀ := (v - t).choose (k - t)
  let C_codeg := (v - t - 1).choose (k - t - 1)
  rcases covering_binoms ht1 htk hv_k2 with ⟨hC_pos, _, hv2_Δ, hC_div_Δ⟩
  have hΔ₀_pos : 1 ≤ Δ₀ := le_trans hC_pos (by
    have h1 : v - t - 1 = (v - k) + (k - t - 1) := by omega
    have h2 : v - t = (v - k) + (k - t) := by omega
    dsimp [C_codeg, Δ₀]; rw [h1, h2]
    exact choose_le_choose_of_diff_eq (v - k) (k - t - 1) (k - t) (by omega))
  let s := 𝓬        (𝒰        (1 / ε) / ε)
  have h_s_eps : (s : ℝ) * ε ≤ 𝒰        (1 / ε) + 1 := by
    have hε_le_18 : ε ≤ 1 / 8 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      calc ε ≤ 1 / (4 * (r : ℝ)) := hv_eps_le
        _ ≤ 1 / (4 * 2) := by gcongr
        _ = 1 / 8 := by norm_num
    have hlog_inv_pos : 0 ≤ 𝒰        (1 / ε) := 𝕃               (by
      rw [le_div_iff₀ hε0]; linarith)
    have hs_lt : (s : ℝ) < 𝒰        (1 / ε) / ε + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog_inv_pos hε0.le)
    calc (s : ℝ) * ε ≤ (𝒰        (1 / ε) / ε + 1) * ε :=
          mul_le_mul_of_nonneg_right hs_lt.le hε0.le
      _ = 𝒰        (1 / ε) + ε := by field_simp [hε0.ne']
      _ ≤ 𝒰        (1 / ε) + 1 := by linarith
  have h_exp_bound : ∀ M : ℕ, 𝒜        ((M : ℝ) * ((s : ℝ) * ε)) ≤
      𝒜        (M : ℝ) * ε ^ (-(M : ℤ)) := by
    intro M
    have h1 : (M : ℝ) * ((s : ℝ) * ε) ≤ (M : ℝ) * (𝒰        (1 / ε) + 1) :=
      mul_le_mul_of_nonneg_left h_s_eps (𝒪               M)
    calc 𝒜        ((M : ℝ) * ((s : ℝ) * ε))
        ≤ 𝒜        ((M : ℝ) * (𝒰        (1 / ε) + 1)) := 𝓔.mpr               h1
      _ = 𝒜        (M : ℝ) * 𝒜        ((M : ℝ) * 𝒰        (1 / ε)) := by
          rw [← 𝓢           ]; congr 1; ring
      _ = 𝒜        (M : ℝ) * (𝒜        (𝒰        (1 / ε))) ^ M := by
          congr 1; rw [𝓽               ]
      _ = 𝒜        (M : ℝ) * (1 / ε) ^ M := by
          rw [𝔂            (by positivity)]
      _ = 𝒜        (M : ℝ) * ε ^ (-(M : ℤ)) := by
          rw [one_div, inv_pow, zpow_neg, zpow_natCast]
  have h_tail_lower : 𝒜        (-(2 * (r : ℝ))) * ε ^ (2 * r) ≤
      𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) := by
    have hb := h_exp_bound (2 * r)
    have hpos : 0 < 𝒜        ((2 * r : ℕ) * ((s : ℝ) * ε)) := 𝓃            _
    have hinv := inv_anti₀ hpos hb
    have hlhs : (𝒜        ((2 * r : ℕ) * ((s : ℝ) * ε)))⁻¹ =
        𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) := by
      rw [← 𝓓           ]
      congr 1
      push_cast
      ring
    have hrhs : (𝒜        ((2 * r : ℕ) : ℝ) * ε ^ (-((2 * r : ℕ) : ℤ)))⁻¹ =
        𝒜        (-(2 * (r : ℝ))) * ε ^ (2 * r) := by
      rw [mul_inv, ← 𝓓           , zpow_neg, zpow_natCast, inv_inv]
      push_cast
      rfl
    rwa [hlhs, hrhs] at hinv
  have hΔ_big : 4 / ε ≤ 𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ) := by
    have h8 : 8 * 𝒜        (2 * (r : ℝ)) ≤ ε ^ (2 * r + 1) * (v : ℝ) := by
      calc 8 * 𝒜        (2 * (r : ℝ)) ≤ K₀ := h_t1
        _ ≤ ε ^ P * (v : ℝ) := h_K₀_mul
        _ ≤ ε ^ (2 * r + 1) * (v : ℝ) :=
            mul_le_mul_of_nonneg_right (h_eps_pow_le (2 * r + 1) h_P_ge1) hv_pos.le
    have h_lower_v : 4 / ε ≤ 𝒜        (-(2 * (r : ℝ))) * ε ^ (2 * r) * ((v : ℝ) / 2) := by
      rw [div_le_iff₀ hε0]
      calc (4 : ℝ) = (8 * 𝒜        (2 * (r : ℝ))) * (𝒜        (-(2 * (r : ℝ))) / 2) := by
            rw [𝓓           ]; field_simp [(𝓃            _).ne']; norm_num
        _ ≤ (ε ^ (2 * r + 1) * (v : ℝ)) * (𝒜        (-(2 * (r : ℝ))) / 2) :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = 𝒜        (-(2 * (r : ℝ))) * ε ^ (2 * r) * ((v : ℝ) / 2) * ε := by
            rw [pow_succ]; ring
    calc 4 / ε ≤ 𝒜        (-(2 * (r : ℝ))) * ε ^ (2 * r) * ((v : ℝ) / 2) := h_lower_v
      _ ≤ 𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ) :=
          mul_le_mul h_tail_lower hv2_Δ (by positivity) (𝓃            _).le
  have hC_ratio_le : (C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ)) ≤
      (2 * (k : ℝ) * 𝒜        (2 * (r : ℝ))) / (ε ^ (2 * r) * (v : ℝ)) := by
    have htail_pos : 0 < 𝒜        (-(2 * (r : ℝ))) * ε ^ (2 * r) := by positivity
    calc (C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))
        = ((C_codeg : ℝ) / (Δ₀ : ℝ)) / 𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) := by ring
      _ ≤ (2 * (k : ℝ) / (v : ℝ)) / (𝒜        (-(2 * (r : ℝ))) * ε ^ (2 * r)) :=
          div_le_div₀ (by positivity) hC_div_Δ htail_pos h_tail_lower
      _ = (2 * (k : ℝ) * 𝒜        (2 * (r : ℝ))) / (ε ^ (2 * r) * (v : ℝ)) := by
          rw [𝓓           ]; field_simp [(𝓃            _).ne', hv_pos.ne', hε0.ne']
  have hC_big : (C_codeg : ℝ) ≤ 𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ) := by
    have h2k : 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) ≤ ε ^ (2 * r) * (v : ℝ) := by
      calc 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) ≤ K₀ := h_t2
        _ ≤ ε ^ P * (v : ℝ) := h_K₀_mul
        _ ≤ ε ^ (2 * r) * (v : ℝ) :=
            mul_le_mul_of_nonneg_right (h_eps_pow_le (2 * r) h_P_ge0) hv_pos.le
    have hratio_le1 : (C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ)) ≤ 1 := by
      calc _ ≤ (2 * (k : ℝ) * 𝒜        (2 * (r : ℝ))) / (ε ^ (2 * r) * (v : ℝ)) := hC_ratio_le
        _ ≤ 1 := (div_le_one (by positivity)).mpr h2k
    have hden_pos : 0 < 𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ) := by
      have : 0 < 4 / ε := by positivity
      linarith
    exact (div_le_one hden_pos).mp hratio_le1
  have hγ_big : 12 * (r : ℝ) ^ 3 *
      𝒦         ((C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))) *
      (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) ≤ ε ^ 2 / 2 := by
    have h6_exp : 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) ≤
        𝒜        (6 * (r : ℝ) ^ 2) * ε ^ (-((6 * r ^ 2 : ℕ) : ℤ)) := by
      have hb := h_exp_bound (6 * r ^ 2)
      push_cast at hb
      exact hb
    have h_sqrt_target :
        𝒦         ((C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))) ≤
          ε ^ (6 * r ^ 2 + 2) / (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2)) := by
      refine 𝔹.mpr                ⟨by positivity, ?_⟩
      have h_sq_ineq : 2 * (k : ℝ) * 𝒜        (2 * (r : ℝ)) *
          (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2)) ^ 2 ≤ ε ^ P * (v : ℝ) :=
        h_t3.trans h_K₀_mul
      have h_pow_split : ε ^ P = ε ^ (2 * r) * (ε ^ (6 * r ^ 2 + 2)) ^ 2 := by
        dsimp [P]
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [h_pow_split] at h_sq_ineq
      calc (C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))
          ≤ (2 * (k : ℝ) * 𝒜        (2 * (r : ℝ))) / (ε ^ (2 * r) * (v : ℝ)) := hC_ratio_le
        _ ≤ (ε ^ (6 * r ^ 2 + 2) / (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2))) ^ 2 := by
            rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have h_prod : 12 * (r : ℝ) ^ 3 *
        𝒦         ((C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))) *
        (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) ≤
        12 * (r : ℝ) ^ 4 * (ε ^ (6 * r ^ 2 + 2) / (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2))) *
          (𝒜        (6 * (r : ℝ) ^ 2) * ε ^ (-((6 * r ^ 2 : ℕ) : ℤ))) := by
      calc 12 * (r : ℝ) ^ 3 *
            𝒦         ((C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ))) *
            (r : ℝ) * 𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε))
          = (12 * (r : ℝ) ^ 4 *
              𝒦         ((C_codeg : ℝ) / (𝒜        (-(2 * (r : ℝ) * ((s : ℝ) * ε))) * (Δ₀ : ℝ)))) *
              𝒜        (6 * (r : ℝ) ^ 2 * ((s : ℝ) * ε)) := by ring
        _ ≤ (12 * (r : ℝ) ^ 4 *
              (ε ^ (6 * r ^ 2 + 2) / (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2)))) *
              (𝒜        (6 * (r : ℝ) ^ 2) * ε ^ (-((6 * r ^ 2 : ℕ) : ℤ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h_sqrt_target (by positivity))
              h6_exp (𝓃            _).le (by positivity)
    have h_simp : 12 * (r : ℝ) ^ 4 *
        (ε ^ (6 * r ^ 2 + 2) / (24 * (r : ℝ) ^ 4 * 𝒜        (6 * (r : ℝ) ^ 2))) *
        (𝒜        (6 * (r : ℝ) ^ 2) * ε ^ (-((6 * r ^ 2 : ℕ) : ℤ))) = ε ^ 2 / 2 := by
      rw [zpow_neg, zpow_natCast, pow_add]
      field_simp [hr_pos.ne', (𝓃            (6 * (r : ℝ) ^ 2)).ne', hε0.ne']
      ring
    exact h_prod.trans_eq h_simp
  let V₀ : Finset (Finset (Fin v)) := 𝓂.powersetCard           t
  let E₀ : Finset (Finset (Fin v)) := 𝓂.powersetCard           k
  let verts : Finset (Fin v) → Finset (Finset (Fin v)) := fun B => B.powersetCard t
  have h_sub₀ : ∀ B ∈ E₀, verts B ⊆ V₀ := fun B _ =>
    𝔞                        (𝓈                  B)
  have h_unif₀ : ∀ B ∈ E₀, (verts B).card = r := by
    intro B hB
    rw [𝒻                       , (𝒩.mp                       hB).2]
  have h_reg₀ : ∀ T ∈ V₀, degOf E₀ verts T = Δ₀ := by
    intro T hT
    have hTcard : T.card = t := (𝒩.mp                       hT).2
    have hfilt : E₀.filter (fun B => T ∈ verts B) = E₀.filter (fun B => T ⊆ B) := by
      ext B
      simp only [𝒢                , verts, 𝒩                      ]
      exact ⟨fun ⟨hB, hTB, _⟩ => ⟨hB, hTB⟩, fun ⟨hB, hTB⟩ => ⟨hB, hTB, hTcard⟩⟩
    rw [degOf, hfilt, card_powersetCard_superset T (by omega), hTcard]
  have h_codeg₀ : ∀ T₁ ∈ V₀, ∀ T₂ ∈ V₀, T₁ ≠ T₂ →
      (E₀.filter (fun B => T₁ ∈ verts B ∧ T₂ ∈ verts B)).card ≤ C_codeg := by
    intro T₁ hT₁ T₂ hT₂ hne
    have h1c : T₁.card = t := (𝒩.mp                       hT₁).2
    have h2c : T₂.card = t := (𝒩.mp                       hT₂).2
    have hfilt : E₀.filter (fun B => T₁ ∈ verts B ∧ T₂ ∈ verts B) =
        E₀.filter (fun B => T₁ ∪ T₂ ⊆ B) := by
      ext B
      simp only [𝒢                , verts, 𝒩                      , 𝔉                      ]
      tauto
    rw [hfilt]
    have hcard_ge : t + 1 ≤ (T₁ ∪ T₂).card := by
      have hssub : T₁ ⊂ T₁ ∪ T₂ := by
        rw [𝔙                            𝔗                       ]
        by_contra hnot
        push Not at hnot
        have hsub21 : T₂ ⊆ T₁ := fun x hx =>
          hnot x (𝓮                      _ hx)
        exact hne (𝓨                              hsub21 (by omega)).symm
      have := 𝔰                   hssub
      omega
    by_cases hle : (T₁ ∪ T₂).card ≤ k
    · rw [card_powersetCard_superset (T₁ ∪ T₂) hle]
      have h1 : v - (T₁ ∪ T₂).card = (v - k) + (k - (T₁ ∪ T₂).card) := by omega
      have h2 : v - t - 1 = (v - k) + (k - t - 1) := by omega
      dsimp [C_codeg]
      rw [h1, h2]
      exact choose_le_choose_of_diff_eq (v - k) (k - (T₁ ∪ T₂).card) (k - t - 1) (by omega)
    · have h_empty : E₀.filter (fun B => T₁ ∪ T₂ ⊆ B) = ∅ := by
        ext B
        simp only [𝒢                , 𝔟                  , iff_false, not_and, E₀,
          𝒩                      ]
        intro hB hsub
        have := 𝒲                   hsub
        omega
      rw [h_empty, 𝔲                ]
      exact 𝔄           _
  rcases hypergraph_covering_bound V₀ E₀ verts r Δ₀ C_codeg ε hr2 hC_pos hΔ₀_pos hε0
      hv_eps_le h_sub₀ h_unif₀ h_reg₀ h_codeg₀ hΔ_big hC_big hγ_big with
    ⟨𝒞, h𝒞_sub, h𝒞_cov, h𝒞_bound⟩
  have hIsCov : OMA.S_opg_covering_designs.IsCovering v k t 𝒞 := by
    refine ⟨?_, ?_⟩
    · intro B hB
      exact (𝒩.mp                       (h𝒞_sub hB)).2
    · intro T hT
      have hTV₀ : T ∈ V₀ := 𝒩.mpr                       ⟨𝓈                  T, hT⟩
      rcases h𝒞_cov T hTV₀ with ⟨B, hB𝒞, hTB⟩
      exact ⟨B, hB𝒞, (𝒩.mp                       hTB).1⟩
  have hcov_le : OMA.S_opg_covering_designs.coveringNumber v k t ≤ 𝒞.card :=
    𝔅           ⟨𝒞, rfl, hIsCov⟩
  have hV₀_card : V₀.card = v.choose t := by
    rw [𝒻                       , 𝓋               , 𝓊               ]
  have hvt_pos : (0 : ℝ) < (v.choose t : ℝ) := by
    exact_mod_cast 𝓐              (by omega : t ≤ v)
  rw [OMA.S_opg_covering_designs.coveringDensity]
  calc (OMA.S_opg_covering_designs.coveringNumber v k t : ℝ) * (k.choose t : ℝ) / (v.choose t : ℝ)
      ≤ ((𝒞.card : ℝ) * (r : ℝ)) / (v.choose t : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hvt_pos.le
        exact mul_le_mul_of_nonneg_right (𝒾.mpr           hcov_le) (𝒪               _)
    _ = ((r : ℝ) * (𝒞.card : ℝ)) / (v.choose t : ℝ) := by ring
    _ ≤ ((1 + ((r : ℝ) + 1) * ε) * (V₀.card : ℝ)) / (v.choose t : ℝ) :=
        div_le_div_of_nonneg_right h𝒞_bound hvt_pos.le
    _ = 1 + ((r : ℝ) + 1) * ε := by
        rw [hV₀_card]
        field_simp [hvt_pos.ne']

lemma isCovering_powersetCard {v k t : ℕ} (htk : t ≤ k) (hkv : k ≤ v) :
    OMA.S_opg_covering_designs.IsCovering v k t
      ((𝓂           : Finset (Fin v)).powersetCard k) := by
  refine ⟨fun B hB => (𝒩.mp                       hB).2, fun T hT => ?_⟩
  have hle : T.card ≤ k := by omega
  have hkv' : k ≤ 𝔈            (Fin v) := by simpa using hkv
  rcases 𝔨                              hle hkv' with ⟨B, hTB, hBk⟩
  exact ⟨B, 𝒩.mpr                       ⟨𝓈                  B, hBk⟩, hTB⟩

lemma one_le_coveringDensity {v k t : ℕ} (htk : t ≤ k) (hkv : k ≤ v) :
    1 ≤ OMA.S_opg_covering_designs.coveringDensity v k t := by
  have hne : {size : ℕ | ∃ blocks : Finset (Finset (Fin v)),
      blocks.card = size ∧ OMA.S_opg_covering_designs.IsCovering v k t blocks}.Nonempty :=
    ⟨_, _, rfl, isCovering_powersetCard htk hkv⟩
  rcases Nat.sInf_mem hne with ⟨blocks, hcard, hcov⟩
  change blocks.card = OMA.S_opg_covering_designs.coveringNumber v k t at hcard
  have hsub : (𝓂           : Finset (Fin v)).powersetCard t ⊆
      blocks.biUnion (fun B => B.powersetCard t) := by
    intro T hT
    have hTt : T.card = t := (𝒩.mp                       hT).2
    rcases hcov.2 T hTt with ⟨B, hB, hTB⟩
    exact 𝓀.mpr                  ⟨B, hB, 𝒩.mpr                       ⟨hTB, hTt⟩⟩
  have hcard_le : v.choose t ≤ OMA.S_opg_covering_designs.coveringNumber v k t * k.choose t := by
    calc v.choose t = ((𝓂           : Finset (Fin v)).powersetCard t).card := by
          rw [𝒻                       , 𝓋               , 𝓊               ]
      _ ≤ (blocks.biUnion (fun B => B.powersetCard t)).card := 𝒲                   hsub
      _ ≤ ∑ B ∈ blocks, (B.powersetCard t).card := 𝒿                     
      _ = ∑ _B ∈ blocks, k.choose t := by
          refine 𝒥                rfl fun B hB => ?_
          rw [𝒻                       , hcov.1 B hB]
      _ = blocks.card * k.choose t := by rw [𝒳               , smul_eq_mul]
      _ = OMA.S_opg_covering_designs.coveringNumber v k t * k.choose t := by rw [hcard]
  have hvt_pos : (0 : ℝ) < (v.choose t : ℝ) := by
    exact_mod_cast 𝓐              (by omega : t ≤ v)
  have hr_le : (v.choose t : ℝ) ≤
      (OMA.S_opg_covering_designs.coveringNumber v k t : ℝ) * (k.choose t : ℝ) := by
    exact_mod_cast hcard_le
  rw [OMA.S_opg_covering_designs.coveringDensity, le_div_iff₀ hvt_pos, one_mul]
  exact hr_le

lemma coveringDensity_eq_one_of_eq {v k : ℕ} (hkv : k ≤ v) :
    OMA.S_opg_covering_designs.coveringDensity v k k = 1 := by
  have hne : {size : ℕ | ∃ blocks : Finset (Finset (Fin v)),
      blocks.card = size ∧ OMA.S_opg_covering_designs.IsCovering v k k blocks}.Nonempty :=
    ⟨_, _, rfl, isCovering_powersetCard le_rfl hkv⟩
  have h_le : OMA.S_opg_covering_designs.coveringNumber v k k ≤ v.choose k := by
    calc OMA.S_opg_covering_designs.coveringNumber v k k
        ≤ ((𝓂           : Finset (Fin v)).powersetCard k).card :=
          𝔅           ⟨_, rfl, isCovering_powersetCard le_rfl hkv⟩
      _ = v.choose k := by rw [𝒻                       , 𝓋               , 𝓊               ]
  have h_ge : v.choose k ≤ OMA.S_opg_covering_designs.coveringNumber v k k := by
    refine le_csInf hne ?_
    rintro size ⟨blocks, rfl, hcov⟩
    have hsub : (𝓂           : Finset (Fin v)).powersetCard k ⊆ blocks := by
      intro T hT
      have hTk : T.card = k := (𝒩.mp                       hT).2
      rcases hcov.2 T hTk with ⟨B, hB, hTB⟩
      have hBk : B.card = k := hcov.1 B hB
      have hEq : T = B := 𝓨                              hTB (by omega)
      exact hEq ▸ hB
    calc v.choose k = ((𝓂           : Finset (Fin v)).powersetCard k).card := by
          rw [𝒻                       , 𝓋               , 𝓊               ]
      _ ≤ blocks.card := 𝒲                   hsub
  have hnum : OMA.S_opg_covering_designs.coveringNumber v k k = v.choose k := le_antisymm h_le h_ge
  have hvk_pos : (0 : ℝ) < (v.choose k : ℝ) := by
    exact_mod_cast 𝓐              hkv
  rw [OMA.S_opg_covering_designs.coveringDensity, hnum, Nat.choose_self]
  field_simp [hvk_pos.ne']
  norm_num

lemma coveringDensity_tendsto_one :
    ∀ k t : ℕ, 1 ≤ t → t ≤ k →
      Tendsto (fun v : ℕ => OMA.S_opg_covering_designs.coveringDensity v k t) atTop (𝓝 1) := by
  intro k t ht1 htk
  rcases eq_or_lt_of_le htk with rfl | hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with v hv
    exact (coveringDensity_eq_one_of_eq hv).symm
  · rcases coveringDensity_upper_bound k t ht1 hlt with ⟨C, N, _, _, hbound⟩
    have hr2 : 2 ≤ k.choose t := two_le_choose_of_lt ht1 hlt
    have hr1_pos : (0 : ℝ) < (k.choose t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k.choose t : ℝ) := by exact_mod_cast hr2
      linarith
    have hlog : Tendsto (fun v : ℕ => 𝒰        (v : ℝ)) atTop atTop :=
      𝓱.comp                      tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun v : ℕ =>
        𝓏         (𝒰        (v : ℝ)) (-(1 / ((k.choose t : ℝ) - 1)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (div_pos one_pos hr1_pos)).comp hlog
    have h_upper_tendsto : Tendsto (fun v : ℕ =>
        1 + C * 𝓏         (𝒰        (v : ℝ)) (-(1 / ((k.choose t : ℝ) - 1)))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hrpow)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto ?_ ?_
    · filter_upwards [eventually_ge_atTop k] with v hv
      exact one_le_coveringDensity htk hv
    · filter_upwards [eventually_ge_atTop N] with v hv
      exact hbound v hv

end CoveringDesign

end CoveringDesignsProof

theorem OMA.reusedParent : type_of% @OMA.S_opg_covering_designs.main :=
  ⟨CoveringDesignsProof.coveringDensity_tendsto_one,
   CoveringDesignsProof.coveringDensity_upper_bound⟩

-- Step opg-covering-designs.R1.H2 (reduction by @Ciphore): H2 is the second component of the original
-- conjunction, which the parent proof above proves (CoveringDesignsProof.coveringDensity_upper_bound).
theorem OMA.solution : OMA.R_opg_covering_designs_R1.H2 := OMA.reusedParent.2
