import OMAReductions.R_Erdos101_erdos_101_R22
open Finset renaming mem_filter → 𝒞,mem_image → 𝒢,mem_powerset → 𝒥,mem_insert_self → 𝒦,mem_insert → 𝒩,mem_insert_of_mem → 𝒪,filter_subset → 𝒬,mem_of_mem_erase → 𝒯,ne_of_mem_erase → 𝒰,mem_offDiag → 𝒱,mem_singleton → 𝒲,mem_erase → 𝒳,mem_union → 𝒴,card_union_of_disjoint → 𝒵,erase_eq_of_notMem → 𝒶,erase_insert → 𝒷,mem_singleton_self → 𝒹,disjoint_filter → 𝒻,mem_coe → 𝒽,sum_congr → 𝒾,insert_erase → 𝒿,mem_image_of_mem → 𝓁,sum_const → 𝓂,card_bij → 𝓅,insert_subset_insert → 𝓆,notMem_empty → 𝓉,le_max' → 𝓊,sum_add_distrib → 𝓋,not_nonempty_iff_eq_empty → 𝓌,eq_of_subset_of_card_le → 𝓍,subset_insert → 𝓎,card_pos → 𝓏,card_insert_of_notMem → 𝓐,notMem_erase → 𝓒,card_le_card → 𝓓,card_filter → 𝓖,sdiff_sdiff_eq_self → 𝓗,card_pair → 𝓘,sdiff_subset → 𝓙,induction_on → 𝓚,erase_subset → 𝓛,card_eq_zero → 𝓜,card_eq_two → 𝓠,card_eq_one → 𝓢,card_empty → 𝓣,sum_union → 𝓥,max'_mem → 𝓧,filter_mem_eq_inter → 𝓪,card_image_of_injOn → 𝓫,filter_true_of_mem → 𝓬,card_erase_of_mem → 𝓭,mem_union_right → 𝓮,mem_union_left → 𝓯,inter_eq_right → 𝓰,card_singleton → 𝓱,insert_subset → 𝓲,filter_insert → 𝓳,disjoint_left → 𝓴,one_lt_card → 𝓵,sum_le_sum → 𝓶,sum_filter → 𝓷,mem_sdiff → 𝓹,mem_range → 𝓺,sum_comm → 𝓻,ext_iff → 𝓽,union_subset → 𝔄,union_sdiff_of_subset → 𝔅,sum_empty → 𝔇,sum_bij → 𝔈,subset_singleton_iff → 𝔉,subset_empty → 𝔊,strongInductionOn → 𝔍,pair_comm → 𝔎,not_nonempty_empty → 𝔏,mul_sum → 𝔐,inter_eq_left → 𝔑,finite_toSet → 𝔒,exists_subset_card_eq → 𝔓,exists_min_image → 𝔔,erase_ssubset → 𝔖,empty_ne_singleton → 𝔗,disjoint_sdiff → 𝔘,coe_empty → 𝔙,card_sdiff → 𝔚,card_range → 𝔛
open Polynomial renaming C → 𝓩,X → 𝓸,mem_roots → 𝔁
open Set renaming mem_ofPred_eq → 𝒸,mem_singleton_iff → 𝓇,finite_singleton → 𝓈,ncard_coe_finset → 𝓑,mem_biUnion → 𝓔,infinite_univ → 𝓦,finite_empty → 𝓨,mem_inter_iff → 𝓼,Ioo_infinite → 𝓾,InjOn → 𝔀
open Set.Finite renaming mem_toFinset → 𝓀,biUnion → 𝓃


/-!
# Melchior's Inequality (`3 + t₄(S) ≤ t₂(S)`) for `Erdos101.erdos_101.R22.H1`

Zero-topology proof via moment-curve affine duality and chamber/wall combinatorics in `ℝ²`.
-/

namespace OMA.P_Erdos101_erdos_101_R22_H1

noncomputable section
open EuclideanGeometry
open scoped Classical Finset BigOperators

-- A line is `(a, b, c) : ℝ × ℝ × ℝ` representing `a * x + b * y + c = 0`.
abbrev Line := ℝ × ℝ × ℝ

def evalL (ℓ : Line) (v : ℝ × ℝ) : ℝ := ℓ.1 * v.1 + ℓ.2.1 * v.2 + ℓ.2.2

def evalLin (ℓ : Line) (d : ℝ × ℝ) : ℝ := ℓ.1 * d.1 + ℓ.2.1 * d.2

def crossL (ℓ₁ ℓ₂ : Line) : ℝ := ℓ₁.1 * ℓ₂.2.1 - ℓ₁.2.1 * ℓ₂.1

def interL (ℓ₁ ℓ₂ : Line) : ℝ × ℝ :=
  let Δ := crossL ℓ₁ ℓ₂
  ((ℓ₁.2.1 * ℓ₂.2.2 - ℓ₂.2.1 * ℓ₁.2.2) / Δ, (ℓ₂.1 * ℓ₁.2.2 - ℓ₁.1 * ℓ₂.2.2) / Δ)

lemma evalL_interL_left {ℓ₁ ℓ₂ : Line} (h : crossL ℓ₁ ℓ₂ ≠ 0) :
    evalL ℓ₁ (interL ℓ₁ ℓ₂) = 0 := by
  simp only [evalL, interL]
  field_simp [h]
  simp only [crossL]; ring

lemma evalL_interL_right {ℓ₁ ℓ₂ : Line} (h : crossL ℓ₁ ℓ₂ ≠ 0) :
    evalL ℓ₂ (interL ℓ₁ ℓ₂) = 0 := by
  simp only [evalL, interL]
  field_simp [h]
  simp only [crossL]; ring

lemma eq_interL_of_evalL_zero {ℓ₁ ℓ₂ : Line} {v : ℝ × ℝ} (h : crossL ℓ₁ ℓ₂ ≠ 0)
    (h1 : evalL ℓ₁ v = 0) (h2 : evalL ℓ₂ v = 0) : v = interL ℓ₁ ℓ₂ := by
  simp only [evalL] at h1 h2
  apply Prod.ext <;> (simp only [interL]; rw [eq_div_iff h]; simp only [crossL])
  · linear_combination ℓ₂.2.1 * h1 - ℓ₁.2.1 * h2
  · linear_combination (-ℓ₂.1) * h1 + ℓ₁.1 * h2

-- Moment-curve dual line for point p ∈ ℝ² with parameter t : ℝ
def dualLine (t : ℝ) (p : ℝ²) : Line := (-t * p 0 + p 1, -t ^ 2 * p 0 + 1, p 0)

lemma crossL_dualLine (t : ℝ) (p q : ℝ²) :
    crossL (dualLine t p) (dualLine t q) =
      (p 1 - q 1) + t * (q 0 - p 0) + t ^ 2 * (p 0 * q 1 - p 1 * q 0) := by
  simp only [crossL, dualLine]; ring

lemma evalL_interL_dualLine (t : ℝ) (p q r : ℝ²)
    (h : crossL (dualLine t p) (dualLine t q) ≠ 0) :
    evalL (dualLine t r) (interL (dualLine t p) (dualLine t q)) =
      ((p 0 * q 1 - p 1 * q 0) + (q 0 * r 1 - q 1 * r 0) + (r 0 * p 1 - r 1 * p 0)) /
        crossL (dualLine t p) (dualLine t q) := by
  simp only [evalL, interL]
  field_simp [h]
  simp only [crossL, dualLine]; ring

-- Collinearity in ℝ² equals 2D determinant zero
lemma mem_line_iff_det_zero {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔
      (p 0 * q 1 - p 1 * q 0) + (q 0 * r 1 - q 1 * r 0) + (r 0 * p 1 - r 1 * p 0) = 0 := by
  constructor
  · intro hr
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
    rw [← hs, AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    have hneq : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hpq
      ext i; match i with
      | 0 => linarith [h0.1]
      | 1 => linarith [h0.2]
    have hex : ∃ s : ℝ, r 0 - p 0 = s * (q 0 - p 0) ∧ r 1 - p 1 = s * (q 1 - p 1) := by
      rcases hneq with h0 | h1
      · refine ⟨(r 0 - p 0) / (q 0 - p 0), by field_simp [h0], ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff h0]; linarith
      · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_, by field_simp [h1]⟩
        rw [div_mul_eq_mul_div, eq_div_iff h1]; linarith
    obtain ⟨s, hs0, hs1⟩ := hex
    have hreq : r = AffineMap.lineMap p q s := by
      rw [AffineMap.lineMap_apply_module]
      ext i; match i with
      | 0 => simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      | 1 => simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    rw [hreq]; exact AffineMap.lineMap_mem_affineSpan_pair s p q

-- Pick parameter t : ℝ avoiding all parallelisms and zero-normal degeneracies
lemma exists_good_dual_param (S : Finset ℝ²) :
    ∃ t : ℝ,
      (∀ p ∈ S, (dualLine t p).1 ≠ 0 ∨ (dualLine t p).2.1 ≠ 0) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → crossL (dualLine t p) (dualLine t q) ≠ 0) := by
  -- For each bad condition, there are at most 2 real roots of a nonzero quadratic!
  have fin_roots : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      {t : ℝ | a + b * t + c * t ^ 2 = 0}.Finite := by
    intro a b c hne
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · have ha : a ≠ 0 := by tauto
        refine 𝓨.subset                ?_
        intro t ht; simp only [𝒸                , hc, hb] at ht; exfalso; apply ha; linarith
      · refine (𝓈                    (-a / b)).subset ?_
        intro t ht
        simp only [𝒸                , hc] at ht
        simp only [𝓇                    ]
        rw [eq_div_iff hb]; linarith
    · -- At most 2 roots of quadratic
      have hsub : {t : ℝ | a + b * t + c * t ^ 2 = 0} ⊆
          (𝓩            a + 𝓩            b * 𝓸            + 𝓩            c * 𝓸            ^ 2).roots.toFinset := by
        intro t ht
        simp only [𝒸                ] at ht
        rw [𝒽             , Multiset.mem_toFinset, 𝔁                   ]
        · simp [ht]
        · intro hpoly
          have hcoeff := congr_arg (fun P : Polynomial ℝ => P.coeff 2) hpoly
          simp at hcoeff
          exact hc hcoeff
      exact (𝔒                   _).subset hsub
  have hbad1 : (⋃ p ∈ (S : Set ℝ²), {t : ℝ | -t ^ 2 * p 0 + 1 = 0}).Finite := by
    refine 𝓃                  S.finite_toSet (fun p _ => ?_)
    have h1 : {t : ℝ | -t ^ 2 * p 0 + 1 = 0} = {t : ℝ | 1 + 0 * t + (-p 0) * t ^ 2 = 0} := by
      ext t; simp only [𝒸                ]; constructor <;> intro h <;> linarith
    rw [h1]; exact fin_roots 1 0 (-p 0) (Or.inl one_ne_zero)
  have hbad2 : (⋃ pq ∈ (S.offDiag : Set (ℝ² × ℝ²)),
      {t : ℝ | crossL (dualLine t pq.1) (dualLine t pq.2) = 0}).Finite := by
    refine 𝓃                  S.offDiag.finite_toSet (fun pq hpq => ?_)
    have hne : pq.1 ≠ pq.2 := (𝒱.mp                  hpq).2.2
    have hnz : pq.1 1 - pq.2 1 ≠ 0 ∨ pq.2 0 - pq.1 0 ≠ 0 ∨ pq.1 0 * pq.2 1 - pq.1 1 * pq.2 0 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hne
      ext i; match i with
      | 0 => linarith [h0.2.1]
      | 1 => linarith [h0.1]
    have heq : {t : ℝ | crossL (dualLine t pq.1) (dualLine t pq.2) = 0} =
        {t : ℝ | (pq.1 1 - pq.2 1) + (pq.2 0 - pq.1 0) * t + (pq.1 0 * pq.2 1 - pq.1 1 * pq.2 0) * t ^ 2 = 0} := by
      ext t; simp only [𝒸                , crossL_dualLine]; constructor <;> intro h <;> linarith
    rw [heq]; exact fin_roots _ _ _ hnz
  have hbad : ( (⋃ p ∈ (S : Set ℝ²), {t : ℝ | -t ^ 2 * p 0 + 1 = 0}) ∪
      (⋃ pq ∈ (S.offDiag : Set (ℝ² × ℝ²)), {t : ℝ | crossL (dualLine t pq.1) (dualLine t pq.2) = 0}) ).Finite :=
    hbad1.union hbad2
  obtain ⟨t, -, ht⟩ := (𝓦                 (α := ℝ)).exists_notMem_finset hbad.toFinset
  refine ⟨t, ?_, ?_⟩
  · intro p hp
    right
    intro h0
    apply ht
    rw [𝓀                      ]
    left
    exact 𝓔               hp (by simpa [dualLine] using h0)
  · intro p hp q hq hpq h0
    apply ht
    rw [𝓀                      ]
    right
    exact Set.mem_iUnion₂.mpr ⟨(p, q), 𝒱.mpr                  ⟨hp, hq, hpq⟩, h0⟩

-- =========================================================================
-- Combinatorial Chambers and Walls for a Pairwise-Nonparallel Arrangement
-- =========================================================================

def sgnC (C : Finset Line) (ℓ : Line) : ℝ := if ℓ ∈ C then 1 else -1

lemma sgnC_mem {C : Finset Line} {ℓ : Line} (h : ℓ ∈ C) : sgnC C ℓ = 1 := if_pos h
lemma sgnC_notMem {C : Finset Line} {ℓ : Line} (h : ℓ ∉ C) : sgnC C ℓ = -1 := if_neg h

def inReg (𝒜 C : Finset Line) (x : ℝ × ℝ) : Prop :=
  ∀ ℓ ∈ 𝒜, 0 < sgnC C ℓ * evalL ℓ x

def inCone (𝒜 C : Finset Line) (d : ℝ × ℝ) : Prop :=
  ∀ ℓ ∈ 𝒜, 0 < sgnC C ℓ * evalLin ℓ d

def chambers (𝒜 : Finset Line) : Finset (Finset Line) :=
  𝒜.powerset.filter (fun C => ∃ x : ℝ × ℝ, inReg 𝒜 C x)

def asymp (𝒜 : Finset Line) : Finset (Finset Line) :=
  𝒜.powerset.filter (fun C => ∃ d : ℝ × ℝ, inCone 𝒜 C d)

def flipC (C : Finset Line) (ℓ : Line) : Finset Line :=
  if ℓ ∈ C then C.erase ℓ else insert ℓ C

def walls (𝒜 C : Finset Line) : Finset Line :=
  𝒜.filter (fun ℓ => flipC C ℓ ∈ chambers 𝒜)

def verts (𝒜 : Finset Line) : Finset (ℝ × ℝ) :=
  𝒜.offDiag.image (fun p => interL p.1 p.2)

def mult (𝒜 : Finset Line) (v : ℝ × ℝ) : ℕ :=
  (𝒜.filter (fun ℓ => evalL ℓ v = 0)).card

def lineVerts (𝒜 : Finset Line) (ℓ : Line) : Finset (ℝ × ℝ) :=
  (𝒜.erase ℓ).image (fun ℓ' => interL ℓ ℓ')

lemma flipC_flipC (C : Finset Line) (ℓ : Line) : flipC (flipC C ℓ) ℓ = C := by
  by_cases h : ℓ ∈ C
  · simp [flipC, h, 𝒿                   h]
  · simp [flipC, h, 𝒷                   h]

lemma flipC_subset {𝒜 C : Finset Line} {ℓ : Line} (hC : C ⊆ 𝒜) (hℓ : ℓ ∈ 𝒜) :
    flipC C ℓ ⊆ 𝒜 := by
  by_cases h : ℓ ∈ C
  · simp only [flipC, h, ↓reduceIte]; exact (𝓛                   ℓ C).trans hC
  · simp only [flipC, h, ↓reduceIte]; exact 𝓲                    hℓ hC

lemma sgnC_flipC_eq {C : Finset Line} {ℓ ℓ' : Line} (hne : ℓ' ≠ ℓ) :
    sgnC (flipC C ℓ) ℓ' = sgnC C ℓ' := by
  by_cases h : ℓ ∈ C
  · simp [flipC, h, sgnC, hne]
  · simp [flipC, h, sgnC, hne]

lemma sgnC_flipC_self (C : Finset Line) (ℓ : Line) :
    sgnC (flipC C ℓ) ℓ = -sgnC C ℓ := by
  by_cases h : ℓ ∈ C
  · simp [flipC, h, sgnC]
  · simp [flipC, h, sgnC]

lemma evalL_add_smul (ℓ : Line) (x : ℝ × ℝ) (d1 d2 t : ℝ) :
    evalL ℓ (x.1 + t * d1, x.2 + t * d2) = evalL ℓ x + t * evalLin ℓ (d1, d2) := by
  simp only [evalL, evalLin]; ring

lemma evalL_combo (ℓ : Line) (x y : ℝ × ℝ) (t : ℝ) :
    evalL ℓ ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) =
      (1 - t) * evalL ℓ x + t * evalL ℓ y := by
  simp only [evalL]; ring

-- Small perturbation preserves finitely many strict inequalities
lemma exists_pos_perturb (𝒜 : Finset Line) (f : Line → ℝ) (g : Line → ℝ)
    (hf : ∀ ℓ ∈ 𝒜, 0 < f ℓ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ ∈ 𝒜, 0 < f ℓ + ε * g ℓ := by
  induction 𝒜 using 𝓚                   with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε1, hε1, h1⟩ := ih (fun ℓ hℓ => hf ℓ (𝒪                        hℓ))
    have hfa : 0 < f a := hf a (𝒦                      a s)
    let ε2 : ℝ := if g a < 0 then min ε1 (f a / (2 * (-g a))) else ε1
    have hε2_pos : 0 < ε2 := by
      dsimp only [ε2]
      split_ifs with hga
      · exact lt_min hε1 (div_pos hfa (by linarith))
      · exact hε1
    have hε2_le : ε2 ≤ ε1 := by
      dsimp only [ε2]; split_ifs; exact min_le_left _ _; exact le_refl _
    refine ⟨ε2, hε2_pos, ?_⟩
    intro ℓ hℓ
    rcases 𝒩.mp                 hℓ with hℓa | hℓs
    · rw [hℓa]
      dsimp only [ε2]
      split_ifs with hga
      · have hle : min ε1 (f a / (2 * -g a)) ≤ f a / (2 * -g a) := min_le_right _ _
        have hmul : min ε1 (f a / (2 * -g a)) * (-g a) ≤ f a / 2 := by
          have hstep := mul_le_mul_of_nonneg_right hle (show 0 ≤ -g a by linarith)
          have heq : f a / (2 * -g a) * -g a = f a / 2 := by
            rw [← div_div, div_mul_cancel₀ _ (show -g a ≠ 0 by linarith)]
          linarith
        linarith
      · have hge : 0 ≤ g a := not_lt.mp hga
        nlinarith
    · have hℓ1 := h1 ℓ hℓs
      have hfℓ := hf ℓ (𝒪                        hℓs)
      by_cases hg : 0 ≤ g ℓ
      · nlinarith
      · nlinarith

lemma asymp_subset_chambers (𝒜 : Finset Line) : asymp 𝒜 ⊆ chambers 𝒜 := by
  intro C hC
  have hpow := (𝒞.mp                 hC).1
  obtain ⟨d, hd⟩ := (𝒞.mp                 hC).2
  refine 𝒞.mpr                 ⟨hpow, ?_⟩
  obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb 𝒜
    (fun ℓ => sgnC C ℓ * evalLin ℓ d) (fun ℓ => sgnC C ℓ * ℓ.2.2) hd
  refine ⟨((1 / ε) * d.1, (1 / ε) * d.2), fun ℓ hℓ => ?_⟩
  have h1 := hpert ℓ hℓ
  have heq : sgnC C ℓ * evalL ℓ ((1 / ε) * d.1, (1 / ε) * d.2) =
      (1 / ε) * (sgnC C ℓ * evalLin ℓ d + ε * (sgnC C ℓ * ℓ.2.2)) := by
    simp only [evalL, evalLin]; field_simp [ne_of_gt hε]
  rw [heq]; exact mul_pos (by positivity) h1

-- 1D interval count: for any finite T : Finset ℝ, there are exactly T.card + 1 cut sets {t ∈ T | t < s} (s ∉ T)
def cuts1D (T : Finset ℝ) : Finset (Finset ℝ) :=
  T.powerset.filter (fun I => ∃ s : ℝ, s ∉ T ∧ I = T.filter (· < s))

lemma exists_cut1D_of_le (T : Finset ℝ) :
    ∀ j ≤ T.card, ∃ s : ℝ, s ∉ T ∧ (T.filter (· < s)).card = j := by
  induction T using 𝔍                        with
  | _ T ih =>
    intro j hj
    by_cases hne : T.Nonempty
    · set m := T.max' hne
      have hm : m ∈ T := 𝓧               T hne
      by_cases hjm : j = T.card
      · refine ⟨m + 1, ?_, ?_⟩
        · intro hmem; linarith [𝓊              T (m + 1) hmem]
        · have heq : T.filter (· < m + 1) = T :=
            𝓬                         (fun x hx => by linarith [𝓊              T x hx])
          rw [heq, hjm]
      · set T' := T.erase m
        have hss : T' ⊂ T := 𝔖                    hm
        have hcard' : T'.card = T.card - 1 := 𝓭                        hm
        by_cases hj' : j = T'.card
        · -- Pick s strictly between max(T') (if nonempty) and m
          by_cases hne' : T'.Nonempty
          · set m' := T'.max' hne'
            have hm'lt : m' < m :=
              lt_of_le_of_ne (𝓊              T m' (𝒯                       (𝓧               T' hne')))
                (𝒰                      (𝓧               T' hne'))
            refine ⟨(m' + m) / 2, ?_, ?_⟩
            · intro hmem
              by_cases hxm : (m' + m) / 2 = m
              · linarith
              · have := 𝓊              T' ((m' + m) / 2) (𝒳.mpr                ⟨hxm, hmem⟩)
                linarith
            · have heq : T.filter (· < (m' + m) / 2) = T' := by
                ext x
                simp only [T', 𝒞                , 𝒳               ]
                constructor
                · rintro ⟨hxT, hxlt⟩
                  exact ⟨by intro hxm; subst hxm; linarith, hxT⟩
                · rintro ⟨hxm, hxT⟩
                  have := 𝓊              T' x (𝒳.mpr                ⟨hxm, hxT⟩)
                  exact ⟨hxT, by linarith⟩
              rw [heq, hj']
          · have hT'e : T' = ∅ := 𝓌.mp                                hne'
            refine ⟨m - 1, ?_, ?_⟩
            · intro hmem
              have : m - 1 = m := by
                by_contra hne1
                have h1 : m - 1 ∈ T' := 𝒳.mpr                ⟨hne1, hmem⟩
                rw [hT'e] at h1; exact 𝓉                   _ h1
              linarith
            · have heq : T.filter (· < m - 1) = ∅ := by
                ext x; simp only [𝒞                , 𝓉                  , iff_false, not_and]
                intro hxT
                have hxm : x = m := by
                  by_contra hne1
                  have h1 : x ∈ T' := 𝒳.mpr                ⟨hne1, hxT⟩
                  rw [hT'e] at h1; exact 𝓉                   _ h1
                linarith
              rw [heq, 𝓣                , hj', hT'e, 𝓣                ]
        · obtain ⟨s, hsT', hscard⟩ := ih T' hss j (by omega)
          have hsm : s < m := by
            by_contra hge
            have hge' : m ≤ s := not_lt.mp hge
            have heq : T'.filter (· < s) = T' :=
              𝓬                         (fun x hx => lt_of_lt_of_le
                (lt_of_le_of_ne (𝓊              T x (𝒯                       hx)) (𝒰                      hx)) hge')
            rw [heq] at hscard
            omega
          refine ⟨s, fun hmem => hsT' (𝒳.mpr                ⟨ne_of_lt hsm, hmem⟩), ?_⟩
          have heq : T.filter (· < s) = T'.filter (· < s) := by
            ext x; simp only [T', 𝒞                , 𝒳               ]
            constructor
            · rintro ⟨hxT, hxlt⟩; exact ⟨⟨ne_of_lt (lt_trans hxlt hsm), hxT⟩, hxlt⟩
            · rintro ⟨⟨_, hxT⟩, hxlt⟩; exact ⟨hxT, hxlt⟩
          rw [heq, hscard]
    · have hTe : T = ∅ := 𝓌.mp                                hne
      subst hTe
      refine ⟨0, by simp, ?_⟩
      simp at hj; simp [hj]

lemma card_cuts1D (T : Finset ℝ) : (cuts1D T).card = T.card + 1 := by
  rw [← 𝔛                 (T.card + 1)]
  refine 𝓅               (fun I _ => I.card) ?_ ?_ ?_
  · intro I hI
    have hsub := 𝒥.mp                   (𝒞.mp                 hI).1
    exact 𝓺.mpr                (Nat.lt_succ_of_le (𝓓                   hsub))
  · intro I1 hI1 I2 hI2 hcard
    obtain ⟨s1, _, rfl⟩ := (𝒞.mp                 hI1).2
    obtain ⟨s2, _, rfl⟩ := (𝒞.mp                 hI2).2
    rcases le_total s1 s2 with hle | hle
    · exact 𝓍                             
        (fun x hx => 𝒞.mpr                 ⟨(𝒞.mp                 hx).1, lt_of_lt_of_le (𝒞.mp                 hx).2 hle⟩)
        (le_of_eq hcard.symm)
    · exact (𝓍                             
        (fun x hx => 𝒞.mpr                 ⟨(𝒞.mp                 hx).1, lt_of_lt_of_le (𝒞.mp                 hx).2 hle⟩)
        (le_of_eq hcard)).symm
  · intro j hj
    obtain ⟨s, hs, hscard⟩ := exists_cut1D_of_le T j (Nat.lt_succ_iff.mp (𝓺.mp                hj))
    refine ⟨T.filter (· < s), 𝒞.mpr                 ⟨𝒥.mpr                   (𝒬                    _ _), s, hs, rfl⟩, hscard⟩

-- Parameterization of a single line ℓ = (a, b, c) with a^2 + b^2 > 0
def lineOrig (ℓ : Line) : ℝ × ℝ :=
  let d := ℓ.1 ^ 2 + ℓ.2.1 ^ 2
  (-ℓ.2.2 * ℓ.1 / d, -ℓ.2.2 * ℓ.2.1 / d)

def lineDir (ℓ : Line) : ℝ × ℝ := (-ℓ.2.1, ℓ.1)

def linePt (ℓ : Line) (t : ℝ) : ℝ × ℝ :=
  ((lineOrig ℓ).1 + t * (lineDir ℓ).1, (lineOrig ℓ).2 + t * (lineDir ℓ).2)

lemma norm_sq_pos {ℓ : Line} (h : ℓ.1 ≠ 0 ∨ ℓ.2.1 ≠ 0) : 0 < ℓ.1 ^ 2 + ℓ.2.1 ^ 2 := by
  rcases h with h1 | h2
  · have : 0 < ℓ.1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg ℓ.2.1]
  · have : 0 < ℓ.2.1 ^ 2 := sq_pos_of_ne_zero h2
    nlinarith [sq_nonneg ℓ.1]

lemma evalL_linePt_self {ℓ : Line} (h : ℓ.1 ≠ 0 ∨ ℓ.2.1 ≠ 0) (t : ℝ) :
    evalL ℓ (linePt ℓ t) = 0 := by
  have hd : ℓ.1 ^ 2 + ℓ.2.1 ^ 2 ≠ 0 := ne_of_gt (norm_sq_pos h)
  simp only [evalL, linePt, lineOrig, lineDir]
  field_simp [hd]; ring

lemma evalL_linePt_other (ℓ ℓ' : Line) (t : ℝ) :
    evalL ℓ' (linePt ℓ t) = evalL ℓ' (lineOrig ℓ) + t * crossL ℓ ℓ' := by
  simp only [evalL, linePt, lineOrig, lineDir, crossL]; ring

lemma exists_linePt_of_evalL_zero {ℓ : Line} (h : ℓ.1 ≠ 0 ∨ ℓ.2.1 ≠ 0)
    {x : ℝ × ℝ} (hx : evalL ℓ x = 0) : ∃ t : ℝ, linePt ℓ t = x := by
  have hd : ℓ.1 ^ 2 + ℓ.2.1 ^ 2 ≠ 0 := ne_of_gt (norm_sq_pos h)
  refine ⟨(-ℓ.2.1 * x.1 + ℓ.1 * x.2) / (ℓ.1 ^ 2 + ℓ.2.1 ^ 2), ?_⟩
  simp only [evalL] at hx
  apply Prod.ext
  · simp only [linePt, lineOrig, lineDir]; field_simp [hd]; linear_combination -ℓ.1 * hx
  · simp only [linePt, lineOrig, lineDir]; field_simp [hd]; linear_combination -ℓ.2.1 * hx

lemma linePt_inj {ℓ : Line} (h : ℓ.1 ≠ 0 ∨ ℓ.2.1 ≠ 0) : Function.Injective (linePt ℓ) := by
  intro t1 t2 heq
  have h1 := congr_arg Prod.fst heq
  have h2 := congr_arg Prod.snd heq
  simp only [linePt, lineDir] at h1 h2
  have hd := ne_of_gt (norm_sq_pos h)
  have : (t1 - t2) * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) = 0 := by
    linear_combination (-ℓ.2.1) * h1 + ℓ.1 * h2
  linarith [(mul_eq_zero.mp this).resolve_right hd]

def interParam (ℓ ℓ' : Line) : ℝ := -evalL ℓ' (lineOrig ℓ) / crossL ℓ ℓ'

lemma linePt_interParam {ℓ ℓ' : Line} (hℓ : ℓ.1 ≠ 0 ∨ ℓ.2.1 ≠ 0) (hc : crossL ℓ ℓ' ≠ 0) :
    linePt ℓ (interParam ℓ ℓ') = interL ℓ ℓ' := by
  apply eq_interL_of_evalL_zero hc (evalL_linePt_self hℓ _)
  rw [evalL_linePt_other]
  simp only [interParam]
  field_simp [hc]; ring

lemma evalL_linePt_eq_mul_sub {ℓ ℓ' : Line} (hc : crossL ℓ ℓ' ≠ 0) (t : ℝ) :
    evalL ℓ' (linePt ℓ t) = (t - interParam ℓ ℓ') * crossL ℓ ℓ' := by
  rw [evalL_linePt_other]
  simp only [interParam]
  field_simp [hc]; ring

-- Key bijection: chambers of 𝒜 split by ℓ (i.e. ℓ ∈ C and C.erase ℓ ∈ chambers 𝒜)
-- have cardinality equal to (lineVerts 𝒜 ℓ).card + 1!
lemma card_chambers_split_by_line (𝒜 : Finset Line) (ℓ : Line) (hℓ : ℓ ∈ 𝒜)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0) :
    ((chambers 𝒜).filter (fun C => ℓ ∈ C ∧ C.erase ℓ ∈ chambers 𝒜)).card =
      (lineVerts 𝒜 ℓ).card + 1 := by
  set T : Finset ℝ := (𝒜.erase ℓ).image (fun ℓ' => interParam ℓ ℓ')
  have hTcard : T.card = (lineVerts 𝒜 ℓ).card := by
    refine 𝓅               (fun t _ => linePt ℓ t) ?_ ?_ ?_
    · intro t ht
      obtain ⟨ℓ', hℓ', rfl⟩ := 𝒢.mp                ht
      have hne : ℓ ≠ ℓ' := (𝒰                      hℓ').symm
      rw [linePt_interParam (hnz ℓ hℓ) (hnp ℓ hℓ ℓ' (𝒯                       hℓ') hne)]
      exact 𝒢.mpr                ⟨ℓ', hℓ', rfl⟩
    · intro t1 _ t2 _ h; exact linePt_inj (hnz ℓ hℓ) h
    · intro v hv
      obtain ⟨ℓ', hℓ', rfl⟩ := 𝒢.mp                hv
      have hne : ℓ ≠ ℓ' := (𝒰                      hℓ').symm
      exact ⟨interParam ℓ ℓ', 𝒢.mpr                ⟨ℓ', hℓ', rfl⟩,
        linePt_interParam (hnz ℓ hℓ) (hnp ℓ hℓ ℓ' (𝒯                       hℓ') hne)⟩
  rw [← hTcard, ← card_cuts1D T]
  -- Bijection between split chambers C and cuts I ∈ cuts1D T
  let patOfCut : Finset ℝ → Finset Line := fun I =>
    insert ℓ ((𝒜.erase ℓ).filter (fun ℓ' =>
      (0 < crossL ℓ ℓ' ∧ interParam ℓ ℓ' ∈ I) ∨ (crossL ℓ ℓ' < 0 ∧ interParam ℓ ℓ' ∉ I)))
  have hpat_spec : ∀ s : ℝ, s ∉ T →
      let I := T.filter (· < s)
      ∀ ℓ' ∈ 𝒜.erase ℓ, 0 < sgnC (patOfCut I) ℓ' * evalL ℓ' (linePt ℓ s) := by
    intro s hs I ℓ' hℓ'
    have hne : ℓ ≠ ℓ' := (𝒰                      hℓ').symm
    have hc : crossL ℓ ℓ' ≠ 0 := hnp ℓ hℓ ℓ' (𝒯                       hℓ') hne
    have htT : interParam ℓ ℓ' ∈ T := 𝒢.mpr                ⟨ℓ', hℓ', rfl⟩
    have hts : interParam ℓ ℓ' ≠ s := fun h => hs (h ▸ htT)
    rw [evalL_linePt_eq_mul_sub hc]
    have hmem_iff : ℓ' ∈ patOfCut I ↔
        (0 < crossL ℓ ℓ' ∧ interParam ℓ ℓ' < s) ∨ (crossL ℓ ℓ' < 0 ∧ ¬ interParam ℓ ℓ' < s) := by
      simp only [patOfCut, I, 𝒩                , 𝒞                , hne.symm, false_or, hℓ', true_and, htT]
    by_cases hmem : ℓ' ∈ patOfCut I
    · rw [sgnC_mem hmem, one_mul]
      rcases hmem_iff.mp hmem with ⟨hpos, hlt⟩ | ⟨hneg, hge⟩
      · exact mul_pos (by linarith) hpos
      · have hgt : s < interParam ℓ ℓ' := lt_of_le_of_ne (not_lt.mp hge) hts.symm
        exact mul_pos_of_neg_of_neg (by linarith) hneg
    · rw [sgnC_notMem hmem]
      have hnot := mt hmem_iff.mpr hmem
      push Not at hnot
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · have hlt : interParam ℓ ℓ' < s := hnot.2 hneg
        nlinarith
      · have hgt : s < interParam ℓ ℓ' := lt_of_le_of_ne (hnot.1 hpos) hts.symm
        nlinarith
  refine (𝓅               (fun I _ => patOfCut I) ?_ ?_ ?_).symm
  · intro I hI
    obtain ⟨s, hs, rfl⟩ := (𝒞.mp                 hI).2
    have hsub : patOfCut (T.filter (· < s)) ⊆ 𝒜 :=
      𝓲                    hℓ ((𝒬                    _ _).trans (𝓛                   _ _))
    have hnorm := norm_sq_pos (hnz ℓ hℓ)
    -- Perturb linePt ℓ s along +(ℓ.1, ℓ.2.1) and -(ℓ.1, ℓ.2.1)
    obtain ⟨ε1, hε1, hp1⟩ := exists_pos_perturb (𝒜.erase ℓ)
      (fun ℓ' => sgnC (patOfCut (T.filter (· < s))) ℓ' * evalL ℓ' (linePt ℓ s))
      (fun ℓ' => sgnC (patOfCut (T.filter (· < s))) ℓ' * evalLin ℓ' (ℓ.1, ℓ.2.1))
      (hpat_spec s hs)
    obtain ⟨ε2, hε2, hp2⟩ := exists_pos_perturb (𝒜.erase ℓ)
      (fun ℓ' => sgnC (patOfCut (T.filter (· < s))) ℓ' * evalL ℓ' (linePt ℓ s))
      (fun ℓ' => sgnC (patOfCut (T.filter (· < s))) ℓ' * evalLin ℓ' (-ℓ.1, -ℓ.2.1))
      (hpat_spec s hs)
    have hC_in : patOfCut (T.filter (· < s)) ∈ chambers 𝒜 := by
      refine 𝒞.mpr                 ⟨𝒥.mpr                   hsub,
        ((linePt ℓ s).1 + ε1 * ℓ.1, (linePt ℓ s).2 + ε1 * ℓ.2.1), ?_⟩
      intro ℓ' hℓ'
      by_cases heq : ℓ' = ℓ
      · rw [heq, sgnC_mem (𝒦                      _ _), one_mul, evalL_add_smul, evalL_linePt_self (hnz ℓ hℓ)]
        simp only [evalLin, zero_add]
        have : ℓ.1 * ℓ.1 + ℓ.2.1 * ℓ.2.1 = ℓ.1 ^ 2 + ℓ.2.1 ^ 2 := by ring
        rw [this]; exact mul_pos hε1 hnorm
      · have h1 := hp1 ℓ' (𝒳.mpr                ⟨heq, hℓ'⟩)
        rw [evalL_add_smul]; linarith
    have hCer_in : (patOfCut (T.filter (· < s))).erase ℓ ∈ chambers 𝒜 := by
      refine 𝒞.mpr                 ⟨𝒥.mpr                   ((𝓛                   _ _).trans hsub),
        ((linePt ℓ s).1 + ε2 * (-ℓ.1), (linePt ℓ s).2 + ε2 * (-ℓ.2.1)), ?_⟩
      intro ℓ' hℓ'
      by_cases heq : ℓ' = ℓ
      · rw [heq, sgnC_notMem (𝓒                   _ _), evalL_add_smul, evalL_linePt_self (hnz ℓ hℓ)]
        simp only [evalLin, zero_add]
        have : -1 * (ε2 * (ℓ.1 * -ℓ.1 + ℓ.2.1 * -ℓ.2.1)) = ε2 * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) := by ring
        rw [this]; exact mul_pos hε2 hnorm
      · have h1 := hp2 ℓ' (𝒳.mpr                ⟨heq, hℓ'⟩)
        have hsgn : sgnC ((patOfCut (T.filter (· < s))).erase ℓ) ℓ' = sgnC (patOfCut (T.filter (· < s))) ℓ' := by
          simp [sgnC, heq]
        rw [hsgn, evalL_add_smul]; linarith
    exact 𝒞.mpr                 ⟨hC_in, 𝒦                      _ _, hCer_in⟩
  · intro I1 hI1 I2 hI2 heq
    have hI1sub := 𝒥.mp                   (𝒞.mp                 hI1).1
    have hI2sub := 𝒥.mp                   (𝒞.mp                 hI2).1
    ext t
    by_cases ht : t ∈ T
    · obtain ⟨ℓ', hℓ', rfl⟩ := 𝒢.mp                ht
      have hne : ℓ ≠ ℓ' := (𝒰                      hℓ').symm
      have hc : crossL ℓ ℓ' ≠ 0 := hnp ℓ hℓ ℓ' (𝒯                       hℓ') hne
      have hm := 𝓽.mp              heq ℓ'
      simp only [patOfCut, 𝒩                , 𝒞                , hne.symm, false_or, hℓ', true_and] at hm
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · have hnotpos : ¬ 0 < crossL ℓ ℓ' := not_lt.mpr (le_of_lt hneg)
        simp only [hnotpos, false_and, false_or, hneg, true_and] at hm
        tauto
      · have hnotneg : ¬ crossL ℓ ℓ' < 0 := not_lt.mpr (le_of_lt hpos)
        simp only [hpos, true_and, hnotneg, false_and, or_false] at hm
        exact hm
    · exact ⟨fun h => absurd (hI1sub h) ht, fun h => absurd (hI2sub h) ht⟩
  · intro C hC
    have hCch := (𝒞.mp                 hC).1
    have hℓC := (𝒞.mp                 hC).2.1
    have hCer := (𝒞.mp                 hC).2.2
    have hCsub := 𝒥.mp                   (𝒞.mp                 hCch).1
    obtain ⟨x, hx⟩ := (𝒞.mp                 hCch).2
    obtain ⟨y, hy⟩ := (𝒞.mp                 hCer).2
    have hxℓ : 0 < evalL ℓ x := by simpa [sgnC_mem hℓC] using hx ℓ hℓ
    have hyℓ : evalL ℓ y < 0 := by
      have := hy ℓ hℓ
      rw [sgnC_notMem (𝓒                   _ _)] at this; linarith
    let lam : ℝ := evalL ℓ x / (evalL ℓ x - evalL ℓ y)
    have hlam0 : 0 < lam := div_pos hxℓ (by linarith)
    have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let z : ℝ × ℝ := ((1 - lam) * x.1 + lam * y.1, (1 - lam) * x.2 + lam * y.2)
    have hzℓ : evalL ℓ z = 0 := by
      rw [evalL_combo]; dsimp only [lam]; field_simp [show evalL ℓ x - evalL ℓ y ≠ 0 by linarith]; ring
    obtain ⟨s, hs⟩ := exists_linePt_of_evalL_zero (hnz ℓ hℓ) hzℓ
    have hz_other : ∀ ℓ' ∈ 𝒜.erase ℓ, 0 < sgnC C ℓ' * evalL ℓ' (linePt ℓ s) := by
      intro ℓ' hℓ'
      have hne : ℓ' ≠ ℓ := 𝒰                      hℓ'
      have h1 := hx ℓ' (𝒯                       hℓ')
      have h2 := hy ℓ' (𝒯                       hℓ')
      have hsgn : sgnC (C.erase ℓ) ℓ' = sgnC C ℓ' := by simp [sgnC, hne]
      rw [hsgn] at h2
      rw [hs, evalL_combo]
      have : sgnC C ℓ' * ((1 - lam) * evalL ℓ' x + lam * evalL ℓ' y) =
          (1 - lam) * (sgnC C ℓ' * evalL ℓ' x) + lam * (sgnC C ℓ' * evalL ℓ' y) := by ring
      rw [this]; nlinarith
    have hsT : s ∉ T := by
      intro hs_mem
      obtain ⟨ℓ', hℓ', hs_eq⟩ := 𝒢.mp                hs_mem
      have hc : crossL ℓ ℓ' ≠ 0 := hnp ℓ hℓ ℓ' (𝒯                       hℓ') (𝒰                      hℓ').symm
      have h0 := hz_other ℓ' hℓ'
      rw [evalL_linePt_eq_mul_sub hc, hs_eq] at h0
      simp at h0
    refine ⟨T.filter (· < s),
      𝒞.mpr                 ⟨𝒥.mpr                   (𝒬                    _ _), s, hsT, rfl⟩, ?_⟩
    ext ℓ'
    by_cases hℓ' : ℓ' = ℓ
    · subst hℓ'; simp [patOfCut, hℓC]
    · by_cases hmemA : ℓ' ∈ 𝒜
      · have h1 := hpat_spec s hsT ℓ' (𝒳.mpr                ⟨hℓ', hmemA⟩)
        have h2 := hz_other ℓ' (𝒳.mpr                ⟨hℓ', hmemA⟩)
        by_cases hc1 : ℓ' ∈ patOfCut (T.filter (· < s)) <;> by_cases hc2 : ℓ' ∈ C
        · simp [hc1, hc2]
        · rw [sgnC_mem hc1] at h1; rw [sgnC_notMem hc2] at h2; linarith
        · rw [sgnC_notMem hc1] at h1; rw [sgnC_mem hc2] at h2; linarith
        · simp [hc1, hc2]
      · have hnot1 : ℓ' ∉ patOfCut (T.filter (· < s)) := by
          simp only [patOfCut, 𝒩                , 𝒞                , 𝒳               , hℓ', hmemA]; tauto
        have hnot2 : ℓ' ∉ C := fun h => hmemA (hCsub h)
        simp [hnot1, hnot2]

-- Total wall incidence sum = 2 * (|𝒜| + ∑_{v ∈ verts 𝒜} mult 𝒜 v)
lemma sum_walls_eq (𝒜 : Finset Line)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0) :
    ∑ C ∈ chambers 𝒜, (walls 𝒜 C).card =
      2 * (𝒜.card + ∑ v ∈ verts 𝒜, mult 𝒜 v) := by
  have hswap : ∑ C ∈ chambers 𝒜, (walls 𝒜 C).card =
      ∑ ℓ ∈ 𝒜, ((chambers 𝒜).filter (fun C => flipC C ℓ ∈ chambers 𝒜)).card := by
    have h1 : ∀ C ∈ chambers 𝒜, (walls 𝒜 C).card =
        ∑ ℓ ∈ 𝒜, if flipC C ℓ ∈ chambers 𝒜 then 1 else 0 := by
      intro C _; rw [walls, 𝓖                 ]
    rw [𝒾                rfl h1, 𝓻              ]
    apply 𝒾                rfl; intro ℓ _; rw [𝓖                 ]
  have hper_line : ∀ ℓ ∈ 𝒜,
      ((chambers 𝒜).filter (fun C => flipC C ℓ ∈ chambers 𝒜)).card =
        2 * ((lineVerts 𝒜 ℓ).card + 1) := by
    intro ℓ hℓ
    set S_in := (chambers 𝒜).filter (fun C => ℓ ∈ C ∧ C.erase ℓ ∈ chambers 𝒜)
    set S_out := (chambers 𝒜).filter (fun C => ℓ ∉ C ∧ insert ℓ C ∈ chambers 𝒜)
    have hdisj : Disjoint S_in S_out := by
      rw [𝒻                     ]; intro C _ h1 h2; exact h2.1 h1.1
    have hunion : S_in ∪ S_out = (chambers 𝒜).filter (fun C => flipC C ℓ ∈ chambers 𝒜) := by
      ext C
      rw [𝒴               , 𝒞                , 𝒞                , 𝒞                ]
      by_cases h : ℓ ∈ C <;> simp [flipC, h]
    have hbij : S_in.card = S_out.card := by
      refine 𝓅               (fun C _ => C.erase ℓ) ?_ ?_ ?_
      · intro C hC
        have h1 := 𝒞.mp                 hC
        exact 𝒞.mpr                 ⟨h1.2.2, 𝓒                   _ _, by rw [𝒿                   h1.2.1]; exact h1.1⟩
      · intro C1 hC1 C2 hC2 heq
        have h1 := (𝒞.mp                 hC1).2.1
        have h2 := (𝒞.mp                 hC2).2.1
        rw [← 𝒿                   h1, ← 𝒿                   h2, heq]
      · intro C hC
        have h1 := 𝒞.mp                 hC
        exact ⟨insert ℓ C, 𝒞.mpr                 ⟨h1.2.2, 𝒦                      _ _, by rw [𝒷                   h1.2.1]; exact h1.1⟩,
          𝒷                   h1.2.1⟩
    rw [← hunion, 𝒵                             hdisj, ← hbij, card_chambers_split_by_line 𝒜 ℓ hℓ hnz hnp]
    ring
  have hsum_lv : ∑ ℓ ∈ 𝒜, (lineVerts 𝒜 ℓ).card = ∑ v ∈ verts 𝒜, mult 𝒜 v := by
    have h1 : ∀ ℓ ∈ 𝒜, (lineVerts 𝒜 ℓ).card =
        ∑ v ∈ verts 𝒜, if evalL ℓ v = 0 then 1 else 0 := by
      intro ℓ hℓ
      rw [← 𝓖                 ]
      congr 1; ext v
      simp only [lineVerts, verts, 𝒢               , 𝒞                , 𝒳               , 𝒱                 ]
      constructor
      · rintro ⟨ℓ', ⟨hne, hℓ'A⟩, rfl⟩
        exact ⟨⟨(ℓ, ℓ'), ⟨hℓ, hℓ'A, hne.symm⟩, rfl⟩,
          evalL_interL_left (hnp ℓ hℓ ℓ' hℓ'A hne.symm)⟩
      · rintro ⟨⟨⟨m1, m2⟩, ⟨hm1, hm2, hne⟩, rfl⟩, heval⟩
        have hm10 := evalL_interL_left (hnp m1 hm1 m2 hm2 hne)
        have hm20 := evalL_interL_right (hnp m1 hm1 m2 hm2 hne)
        by_cases h1 : ℓ = m1
        · exact ⟨m2, ⟨h1 ▸ hne.symm, hm2⟩, by rw [h1]⟩
        · exact ⟨m1, ⟨Ne.symm h1, hm1⟩,
            (eq_interL_of_evalL_zero (hnp ℓ hℓ m1 hm1 h1) heval hm10).symm⟩
    rw [𝒾                rfl h1, 𝓻              ]
    apply 𝒾                rfl; intro v _; rw [mult, 𝓖                 ]
  rw [hswap, 𝒾                rfl hper_line, ← 𝔐             , 𝓋                     ,
      𝓂               , smul_eq_mul, mul_one, hsum_lv]
  ring

-- Euler chamber count: |chambers 𝒜| = 1 + |𝒜| + ∑_{v ∈ verts 𝒜} (mult 𝒜 v - 1)
lemma card_chambers_eq (𝒜 : Finset Line)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0) :
    (chambers 𝒜).card = 1 + 𝒜.card + ∑ v ∈ verts 𝒜, (mult 𝒜 v - 1) := by
  induction 𝒜 using 𝓚                   with
  | empty =>
    have hch : chambers ∅ = {∅} := by
      ext C; simp only [chambers, 𝒞                , 𝒥                  , 𝔊                  ,
        𝒲                   , inReg, 𝓉                  , IsEmpty.forall_iff, implies_true, exists_const, and_true]
    rw [hch, 𝓱                    , 𝓣                ]
    have hve : verts ∅ = ∅ := by simp [verts]
    rw [hve, 𝔇               ]
    norm_num
  | insert ℓ s hℓs ih =>
    have hnz_s : ∀ m ∈ s, m.1 ≠ 0 ∨ m.2.1 ≠ 0 := fun m hm => hnz m (𝒪                        hm)
    have hnp_s : ∀ m1 ∈ s, ∀ m2 ∈ s, m1 ≠ m2 → crossL m1 m2 ≠ 0 :=
      fun m1 h1 m2 h2 => hnp m1 (𝒪                        h1) m2 (𝒪                        h2)
    have hih := ih hnz_s hnp_s
    set 𝒜' := insert ℓ s
    -- Partition chambers 𝒜' into (ℓ ∈ C) and (ℓ ∉ C), map via C ↦ C.erase ℓ into chambers s
    have hmap_in : ∀ C ∈ chambers 𝒜', C.erase ℓ ∈ chambers s := by
      intro C hC
      have hsub := 𝒥.mp                   (𝒞.mp                 hC).1
      obtain ⟨x, hx⟩ := (𝒞.mp                 hC).2
      refine 𝒞.mpr                 ⟨𝒥.mpr                   (by
        intro m hm
        have hm' := hsub (𝒯                       hm)
        exact (𝒩.mp                 hm').resolve_left (𝒰                      hm)), x, ?_⟩
      intro m hm
      have hne : m ≠ ℓ := fun h => hℓs (h ▸ hm)
      have hsgn : sgnC (C.erase ℓ) m = sgnC C m := by simp [sgnC, hne]
      rw [hsgn]; exact hx m (𝒪                        hm)
    -- Every C ∈ chambers s has either C ∈ chambers 𝒜' or insert ℓ C ∈ chambers 𝒜'
    have hcover : ∀ C ∈ chambers s, C ∈ chambers 𝒜' ∨ insert ℓ C ∈ chambers 𝒜' := by
      intro C hC
      have hsub := 𝒥.mp                   (𝒞.mp                 hC).1
      obtain ⟨x, hx⟩ := (𝒞.mp                 hC).2
      have hℓC : ℓ ∉ C := fun h => hℓs (hsub h)
      obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb s
        (fun m => sgnC C m * evalL m x) (fun m => sgnC C m * evalLin m (ℓ.1, ℓ.2.1)) hx
      by_cases hval : evalL ℓ x < 0
      · left
        refine 𝒞.mpr                 ⟨𝒥.mpr                   (hsub.trans (𝓎                    _ _)), x, ?_⟩
        intro m hm
        rcases 𝒩.mp                 hm with rfl | hms
        · rw [sgnC_notMem hℓC]; linarith
        · exact hx m hms
      · right
        have hge : 0 ≤ evalL ℓ x := not_lt.mp hval
        refine 𝒞.mpr                 ⟨𝒥.mpr                   (𝓆                           ℓ hsub),
          (x.1 + ε * ℓ.1, x.2 + ε * ℓ.2.1), ?_⟩
        intro m hm
        rcases 𝒩.mp                 hm with hmℓ | hms
        · rw [hmℓ, sgnC_mem (𝒦                      _ _), one_mul, evalL_add_smul]
          simp only [evalLin]
          have hnorm := norm_sq_pos (hnz ℓ (𝒦                      _ _))
          have : ℓ.1 * ℓ.1 + ℓ.2.1 * ℓ.2.1 = ℓ.1 ^ 2 + ℓ.2.1 ^ 2 := by ring
          rw [this]; nlinarith
        · have hne : m ≠ ℓ := fun h => hℓs (h ▸ hms)
          have hsgn : sgnC (insert ℓ C) m = sgnC C m := by simp [sgnC, hne]
          rw [hsgn, evalL_add_smul]; linarith [hpert m hms]
    -- Count: |chambers 𝒜'| = |chambers s| + |{C ∈ chambers 𝒜' | ℓ ∈ C ∧ C.erase ℓ ∈ chambers 𝒜'}|
    have hch_step : (chambers 𝒜').card = (chambers s).card +
        ((chambers 𝒜').filter (fun C => ℓ ∈ C ∧ C.erase ℓ ∈ chambers 𝒜')).card := by
      set A1 := (chambers 𝒜').filter (fun C => ℓ ∉ C)
      set A2 := (chambers 𝒜').filter (fun C => ℓ ∈ C ∧ C.erase ℓ ∉ chambers 𝒜')
      set A3 := (chambers 𝒜').filter (fun C => ℓ ∈ C ∧ C.erase ℓ ∈ chambers 𝒜')
      have hpart : (chambers 𝒜').card = A1.card + A2.card + A3.card := by
        have hu12 : A1 ∪ A2 = (chambers 𝒜').filter (fun C => ℓ ∉ C ∨ (ℓ ∈ C ∧ C.erase ℓ ∉ chambers 𝒜')) := by
          ext C; simp only [A1, A2, 𝒴               , 𝒞                ]; tauto
        have hd12 : Disjoint A1 A2 := by rw [𝒻                     ]; intro C _ h1 h2; exact h1 h2.1
        have hd123 : Disjoint (A1 ∪ A2) A3 := by
          rw [hu12, 𝒻                     ]; intro C _ h1 h2; rcases h1 with h | ⟨_, h⟩ <;> tauto
        have hu123 : (A1 ∪ A2) ∪ A3 = chambers 𝒜' := by
          ext C; simp only [hu12, A3, 𝒴               , 𝒞                ]; tauto
        rw [← hu123, 𝒵                             hd123, 𝒵                             hd12]
      have hA12_eq : A1.card + A2.card = (chambers s).card := by
        rw [← 𝒵                             (by rw [𝒻                     ]; intro C _ h1 h2; exact h1 h2.1 : Disjoint A1 A2)]
        refine 𝓅               (fun C _ => C.erase ℓ) ?_ ?_ ?_
        · intro C hC
          rcases 𝒴.mp                hC with h1 | h2
          · exact hmap_in C (𝒞.mp                 h1).1
          · exact hmap_in C (𝒞.mp                 h2).1
        · intro C1 hC1 C2 hC2 heq
          rcases 𝒴.mp                hC1 with h1 | h1 <;> rcases 𝒴.mp                hC2 with h2 | h2
          · have e1 : C1.erase ℓ = C1 := 𝒶                         (𝒞.mp                 h1).2
            have e2 : C2.erase ℓ = C2 := 𝒶                         (𝒞.mp                 h2).2
            rw [← e1, ← e2, heq]
          · exfalso
            have e1 : C1.erase ℓ = C1 := 𝒶                         (𝒞.mp                 h1).2
            rw [e1] at heq
            exact (𝒞.mp                 h2).2.2 (heq ▸ (𝒞.mp                 h1).1)
          · exfalso
            have e2 : C2.erase ℓ = C2 := 𝒶                         (𝒞.mp                 h2).2
            rw [e2] at heq
            exact (𝒞.mp                 h1).2.2 (heq.symm ▸ (𝒞.mp                 h2).1)
          · rw [← 𝒿                   (𝒞.mp                 h1).2.1,
                ← 𝒿                   (𝒞.mp                 h2).2.1, heq]
        · intro C hC
          have hℓC : ℓ ∉ C := fun h => hℓs (𝒥.mp                   (𝒞.mp                 hC).1 h)
          by_cases hCin : C ∈ chambers 𝒜'
          · exact ⟨C, 𝓯                     _ (𝒞.mpr                 ⟨hCin, hℓC⟩), 𝒶                         hℓC⟩
          · have hCins := (hcover C hC).resolve_left hCin
            exact ⟨insert ℓ C, 𝓮                      _
              (𝒞.mpr                 ⟨hCins, 𝒦                      _ _, by rwa [𝒷                   hℓC]⟩),
              𝒷                   hℓC⟩
      omega
    -- Vertex multiplicity increment: ∑_{v ∈ verts 𝒜'} (mult 𝒜' v - 1) = ∑_{v ∈ verts s} (mult s v - 1) + (lineVerts 𝒜' ℓ).card
    have hv_step : ∑ v ∈ verts 𝒜', (mult 𝒜' v - 1) =
        (∑ v ∈ verts s, (mult s v - 1)) + (lineVerts 𝒜' ℓ).card := by
      have hsub_v : verts s ⊆ verts 𝒜' := by
        intro v hv
        obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := 𝒢.mp                hv
        have hm' := 𝒱.mp                  hm
        exact 𝒢.mpr                ⟨(m1, m2), 𝒱.mpr                 
          ⟨𝒪                        hm'.1, 𝒪                        hm'.2.1, hm'.2.2⟩, rfl⟩
      have hlv_sub : lineVerts 𝒜' ℓ ⊆ verts 𝒜' := by
        intro v hv
        obtain ⟨m, hm, rfl⟩ := 𝒢.mp                hv
        exact 𝒢.mpr                ⟨(ℓ, m), 𝒱.mpr                 
          ⟨𝒦                      _ _, 𝒯                       hm, (𝒰                      hm).symm⟩, rfl⟩
      have hunion_v : verts 𝒜' = verts s ∪ lineVerts 𝒜' ℓ := by
        apply Finset.Subset.antisymm _ (𝔄                   hsub_v hlv_sub)
        intro v hv
        obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := 𝒢.mp                hv
        have hm' := 𝒱.mp                  hm
        rw [𝒴               ]
        by_cases h1 : m1 = ℓ
        · right; subst h1
          exact 𝒢.mpr                ⟨m2, 𝒳.mpr                ⟨hm'.2.2.symm, hm'.2.1⟩, rfl⟩
        · by_cases h2 : m2 = ℓ
          · right; subst h2
            refine 𝒢.mpr                ⟨m1, 𝒳.mpr                ⟨hm'.2.2, hm'.1⟩, ?_⟩
            exact eq_interL_of_evalL_zero (hnp m1 hm'.1 m2 hm'.2.1 hm'.2.2)
              (evalL_interL_right (hnp m2 hm'.2.1 m1 hm'.1 hm'.2.2.symm))
              (evalL_interL_left (hnp m2 hm'.2.1 m1 hm'.1 hm'.2.2.symm))
          · left
            exact 𝒢.mpr                ⟨(m1, m2), 𝒱.mpr                 
              ⟨(𝒩.mp                 hm'.1).resolve_left h1,
               (𝒩.mp                 hm'.2.1).resolve_left h2, hm'.2.2⟩, rfl⟩
      have hlv_eval : ∀ v ∈ verts 𝒜', v ∈ lineVerts 𝒜' ℓ ↔ evalL ℓ v = 0 := by
        intro v hv
        constructor
        · intro h
          obtain ⟨m, hm, rfl⟩ := 𝒢.mp                h
          exact evalL_interL_left (hnp ℓ (𝒦                      _ _) m (𝒯                       hm) (𝒰                      hm).symm)
        · intro heval
          obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := 𝒢.mp                hv
          have hm' := 𝒱.mp                  hm
          by_cases h1 : m1 = ℓ
          · subst h1; exact 𝒢.mpr                ⟨m2, 𝒳.mpr                ⟨hm'.2.2.symm, hm'.2.1⟩, rfl⟩
          · refine 𝒢.mpr                ⟨m1, 𝒳.mpr                ⟨h1, hm'.1⟩, ?_⟩
            exact (eq_interL_of_evalL_zero (hnp ℓ (𝒦                      _ _) m1 hm'.1 (Ne.symm h1))
              heval (evalL_interL_left (hnp m1 hm'.1 m2 hm'.2.1 hm'.2.2))).symm
      have hmult_rel : ∀ v ∈ verts 𝒜',
          mult 𝒜' v - 1 = (if v ∈ verts s then mult s v - 1 else 0) + (if v ∈ lineVerts 𝒜' ℓ then 1 else 0) := by
        intro v hv
        by_cases hlv : v ∈ lineVerts 𝒜' ℓ
        · have heval : evalL ℓ v = 0 := (hlv_eval v hv).mp hlv
          have hmult_eq : mult 𝒜' v = mult s v + 1 := by
            simp only [mult, 𝒜', 𝓳                   , heval, ↓reduceIte]
            rw [𝓐                            (fun h => hℓs (𝒞.mp                 h).1)]
          by_cases hvs : v ∈ verts s
          · have hge2 : 2 ≤ mult s v := by
              obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := 𝒢.mp                hvs
              have hm' := 𝒱.mp                  hm
              have hsub2 : ({m1, m2} : Finset Line) ⊆ s.filter (fun m => evalL m (interL m1 m2) = 0) := by
                intro m hm2
                simp only [𝒩                , 𝒲                   ] at hm2
                rcases hm2 with hm2 | hm2
                · rw [hm2]; exact 𝒞.mpr                 ⟨hm'.1, evalL_interL_left (hnp_s m1 hm'.1 m2 hm'.2.1 hm'.2.2)⟩
                · rw [hm2]; exact 𝒞.mpr                 ⟨hm'.2.1, evalL_interL_right (hnp_s m1 hm'.1 m2 hm'.2.1 hm'.2.2)⟩
              have hc2 : ({m1, m2} : Finset Line).card = 2 := 𝓘                hm'.2.2
              exact hc2 ▸ 𝓓                   hsub2
            simp only [hlv, hvs, ↓reduceIte]; omega
          · -- New vertex on ℓ: meets s in exactly 1 line, so mult s v = 1, mult 𝒜' v = 2!
            have hle1 : mult s v ≤ 1 := by
              by_contra hgt
              have hge2 : 1 < (s.filter (fun m => evalL m v = 0)).card := by
                change 1 < mult s v; omega
              obtain ⟨m1, hm1, m2, hm2, hne⟩ := 𝓵.mp                  hge2
              have h1 := 𝒞.mp                 hm1
              have h2 := 𝒞.mp                 hm2
              apply hvs
              exact 𝒢.mpr                ⟨(m1, m2), 𝒱.mpr                  ⟨h1.1, h2.1, hne⟩,
                (eq_interL_of_evalL_zero (hnp_s m1 h1.1 m2 h2.1 hne) h1.2 h2.2).symm⟩
            have hge1 : 1 ≤ mult s v := by
              obtain ⟨m, hm, rfl⟩ := 𝒢.mp                hlv
              have hms : m ∈ s := (𝒩.mp                 (𝒯                       hm)).resolve_left (𝒰                      hm)
              have hmem : m ∈ s.filter (fun m' => evalL m' (interL ℓ m) = 0) :=
                𝒞.mpr                 ⟨hms, evalL_interL_right (hnp ℓ (𝒦                      _ _) m (𝒯                       hm) (𝒰                      hm).symm)⟩
              exact 𝓏.mpr               ⟨m, hmem⟩
            simp only [hlv, hvs, ↓reduceIte]; omega
        · have hvs : v ∈ verts s := (𝒴.mp                (hunion_v ▸ hv)).resolve_right hlv
          have hne0 : evalL ℓ v ≠ 0 := fun h => hlv ((hlv_eval v hv).mpr h)
          have hmult_eq : mult 𝒜' v = mult s v := by
            simp only [mult, 𝒜', 𝓳                   , hne0, ↓reduceIte]
          simp only [hlv, hvs, ↓reduceIte, hmult_eq]; omega
      rw [𝒾                rfl hmult_rel, 𝓋                     , ← 𝓷                , ← 𝓷                ]
      have hf1 : (verts 𝒜').filter (fun v => v ∈ verts s) = verts s :=
        𝓪.trans                          (𝓰.mpr                     hsub_v)
      have hf2 : (verts 𝒜').filter (fun v => v ∈ lineVerts 𝒜' ℓ) = lineVerts 𝒜' ℓ :=
        𝓪.trans                          (𝓰.mpr                     hlv_sub)
      rw [hf1, hf2, 𝓂               , smul_eq_mul, mul_one]
    rw [hch_step, card_chambers_split_by_line 𝒜' ℓ (𝒦                      _ _) hnz hnp,
        hih, 𝓐                            hℓs, hv_step]
    omega

-- Count of asymptotic chambers: |asymp 𝒜| = 2 * |𝒜| for nonempty 𝒜
lemma card_asymp_eq (𝒜 : Finset Line) (hne : 𝒜.Nonempty)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0) :
    (asymp 𝒜).card = 2 * 𝒜.card := by
  induction 𝒜 using 𝓚                   with
  | empty => exact absurd hne 𝔏                        
  | insert ℓ s hℓs ih =>
    by_cases hsne : s.Nonempty
    · have hnz_s : ∀ m ∈ s, m.1 ≠ 0 ∨ m.2.1 ≠ 0 := fun m hm => hnz m (𝒪                        hm)
      have hnp_s : ∀ m1 ∈ s, ∀ m2 ∈ s, m1 ≠ m2 → crossL m1 m2 ≠ 0 :=
        fun m1 h1 m2 h2 => hnp m1 (𝒪                        h1) m2 (𝒪                        h2)
      have hih := ih hsne hnz_s hnp_s
      set 𝒜' := insert ℓ s
      -- Exactly 2 chambers of asymp s are split by ℓ: those containing d+ = (-ℓ.2.1, ℓ.1) and d- = (ℓ.2.1, -ℓ.1)
      let Cpos : Finset Line := s.filter (fun m => 0 < crossL ℓ m)
      let Cneg : Finset Line := s.filter (fun m => crossL ℓ m < 0)
      have hCne : Cpos ≠ Cneg := by
        obtain ⟨m0, hm0⟩ := hsne
        have hc : crossL ℓ m0 ≠ 0 := hnp ℓ (𝒦                      _ _) m0 (𝒪                        hm0) (fun h => hℓs (h ▸ hm0))
        intro heq
        have hm := 𝓽.mp              heq m0
        simp only [Cpos, Cneg, 𝒞                , hm0, true_and] at hm
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · linarith [hm.mpr hlt]
        · linarith [hm.mp hgt]
      have hsplit_eq : (asymp 𝒜').filter (fun C => ℓ ∈ C ∧ C.erase ℓ ∈ asymp 𝒜') = {insert ℓ Cpos, insert ℓ Cneg} := by
        ext C
        simp only [𝒞                , 𝒩                , 𝒲                   ]
        constructor
        · rintro ⟨hC, hℓC, hCer⟩
          have hCsub := 𝒥.mp                   (𝒞.mp                 hC).1
          obtain ⟨d1, hd1⟩ := (𝒞.mp                 hC).2
          obtain ⟨d2, hd2⟩ := (𝒞.mp                 hCer).2
          have hd1ℓ : 0 < evalLin ℓ d1 := by simpa [sgnC_mem hℓC] using hd1 ℓ (𝒦                      _ _)
          have hd2ℓ : evalLin ℓ d2 < 0 := by
            have := hd2 ℓ (𝒦                      _ _)
            rw [sgnC_notMem (𝓒                   _ _)] at this; linarith
          let lam := evalLin ℓ d1 / (evalLin ℓ d1 - evalLin ℓ d2)
          have hlam0 : 0 < lam := div_pos hd1ℓ (by linarith)
          have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          let d0 : ℝ × ℝ := ((1 - lam) * d1.1 + lam * d2.1, (1 - lam) * d1.2 + lam * d2.2)
          have hd0ℓ : evalLin ℓ d0 = 0 := by
            have hcomb : evalLin ℓ d0 = (1 - lam) * evalLin ℓ d1 + lam * evalLin ℓ d2 := by
              simp only [evalLin, d0]; ring
            rw [hcomb]; dsimp only [lam]; field_simp [show evalLin ℓ d1 - evalLin ℓ d2 ≠ 0 by linarith]; ring
          have hd0_other : ∀ m ∈ s, 0 < sgnC C m * evalLin m d0 := by
            intro m hm
            have hne : m ≠ ℓ := fun h => hℓs (h ▸ hm)
            have h1 := hd1 m (𝒪                        hm)
            have h2 := hd2 m (𝒪                        hm)
            have hsgn : sgnC (C.erase ℓ) m = sgnC C m := by simp [sgnC, hne]
            rw [hsgn] at h2
            have heq : evalLin m d0 = (1 - lam) * evalLin m d1 + lam * evalLin m d2 := by
              simp only [evalLin, d0]; ring
            rw [heq]; nlinarith
          -- d0 is a nonzero scalar multiple of (-ℓ.2.1, ℓ.1)!
          have hnorm := norm_sq_pos (hnz ℓ (𝒦                      _ _))
          let t : ℝ := (-ℓ.2.1 * d0.1 + ℓ.1 * d0.2) / (ℓ.1 ^ 2 + ℓ.2.1 ^ 2)
          have hd0_eq : d0 = (t * (-ℓ.2.1), t * ℓ.1) := by
            have hd0ℓ' : ℓ.1 * d0.1 + ℓ.2.1 * d0.2 = 0 := hd0ℓ
            apply Prod.ext
            · dsimp only [t]; field_simp [ne_of_gt hnorm]; linear_combination ℓ.1 * hd0ℓ'
            · dsimp only [t]; field_simp [ne_of_gt hnorm]; linear_combination ℓ.2.1 * hd0ℓ'
          have ht_ne : t ≠ 0 := by
            intro ht0
            obtain ⟨m0, hm0⟩ := hsne
            have h0 := hd0_other m0 hm0
            rw [hd0_eq, ht0] at h0; simp [evalLin] at h0
          have heval_t : ∀ m, evalLin m d0 = t * crossL ℓ m := by
            intro m; rw [hd0_eq]; simp only [evalLin, crossL]; ring
          rcases lt_or_gt_of_ne ht_ne with htneg | htpos
          · right
            ext m
            by_cases hmℓ : m = ℓ
            · subst hmℓ; simp [hℓC]
            · by_cases hms : m ∈ s
              · have h1 := hd0_other m hms; rw [heval_t] at h1
                simp only [Cneg, 𝒩                , 𝒞                , hmℓ, false_or, hms, true_and]
                constructor
                · intro hmC; rw [sgnC_mem hmC] at h1; nlinarith
                · intro hneg; by_contra hnot; rw [sgnC_notMem hnot] at h1; nlinarith
              · have hnotC : m ∉ C := fun h => by
                  rcases 𝒩.mp                 (hCsub h) with rfl | h'
                  · exact hmℓ rfl
                  · exact hms h'
                simp [Cneg, hmℓ, hms, hnotC]
          · left
            ext m
            by_cases hmℓ : m = ℓ
            · subst hmℓ; simp [hℓC]
            · by_cases hms : m ∈ s
              · have h1 := hd0_other m hms; rw [heval_t] at h1
                simp only [Cpos, 𝒩                , 𝒞                , hmℓ, false_or, hms, true_and]
                constructor
                · intro hmC; rw [sgnC_mem hmC] at h1; nlinarith
                · intro hpos; by_contra hnot; rw [sgnC_notMem hnot] at h1; nlinarith
              · have hnotC : m ∉ C := fun h => by
                  rcases 𝒩.mp                 (hCsub h) with rfl | h'
                  · exact hmℓ rfl
                  · exact hms h'
                simp [Cpos, hmℓ, hms, hnotC]
        · rintro (rfl | rfl)
          · have hsub : insert ℓ Cpos ⊆ 𝒜' := 𝓆                           ℓ (𝒬                    _ _)
            have hℓC : ℓ ∉ Cpos := fun h => hℓs (𝒬                    _ _ h)
            have hd0 : ∀ m ∈ s, 0 < sgnC Cpos m * evalLin m (-ℓ.2.1, ℓ.1) := by
              intro m hm
              have heq : evalLin m (-ℓ.2.1, ℓ.1) = crossL ℓ m := by simp only [evalLin, crossL]; ring
              rw [heq]
              have hc := hnp ℓ (𝒦                      _ _) m (𝒪                        hm) (fun h => hℓs (h ▸ hm))
              by_cases hpos : 0 < crossL ℓ m
              · rw [sgnC_mem (𝒞.mpr                 ⟨hm, hpos⟩)]; linarith
              · rw [sgnC_notMem (by simp [Cpos, hpos])]; rcases lt_or_gt_of_ne hc with h | h <;> linarith
            obtain ⟨ε1, hε1, hp1⟩ := exists_pos_perturb s
              (fun m => sgnC Cpos m * evalLin m (-ℓ.2.1, ℓ.1))
              (fun m => sgnC Cpos m * evalLin m (ℓ.1, ℓ.2.1)) hd0
            obtain ⟨ε2, hε2, hp2⟩ := exists_pos_perturb s
              (fun m => sgnC Cpos m * evalLin m (-ℓ.2.1, ℓ.1))
              (fun m => sgnC Cpos m * evalLin m (-ℓ.1, -ℓ.2.1)) hd0
            have hnorm := norm_sq_pos (hnz ℓ (𝒦                      _ _))
            refine ⟨𝒞.mpr                 ⟨𝒥.mpr                   hsub,
              (-ℓ.2.1 + ε1 * ℓ.1, ℓ.1 + ε1 * ℓ.2.1), fun m hm => ?_⟩,
              𝒦                      _ _, ?_⟩
            · rcases 𝒩.mp                 hm with hmℓ | hms
              · rw [hmℓ, sgnC_mem (𝒦                      _ _), one_mul]
                have : evalLin ℓ (-ℓ.2.1 + ε1 * ℓ.1, ℓ.1 + ε1 * ℓ.2.1) = ε1 * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) := by
                  simp only [evalLin]; ring
                rw [this]; exact mul_pos hε1 hnorm
              · have hne : m ≠ ℓ := fun h => hℓs (h ▸ hms)
                have hsgn : sgnC (insert ℓ Cpos) m = sgnC Cpos m := by simp [sgnC, hne]
                have heq : evalLin m (-ℓ.2.1 + ε1 * ℓ.1, ℓ.1 + ε1 * ℓ.2.1) =
                    evalLin m (-ℓ.2.1, ℓ.1) + ε1 * evalLin m (ℓ.1, ℓ.2.1) := by simp only [evalLin]; ring
                rw [hsgn, heq]; linarith [hp1 m hms]
            · rw [𝒷                   hℓC]
              refine 𝒞.mpr                 ⟨𝒥.mpr                   ((𝒬                    _ _).trans (𝓎                    _ _)),
                (-ℓ.2.1 + ε2 * (-ℓ.1), ℓ.1 + ε2 * (-ℓ.2.1)), fun m hm => ?_⟩
              rcases 𝒩.mp                 hm with hmℓ | hms
              · rw [hmℓ, sgnC_notMem hℓC]
                have : -1 * evalLin ℓ (-ℓ.2.1 + ε2 * -ℓ.1, ℓ.1 + ε2 * -ℓ.2.1) = ε2 * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) := by
                  simp only [evalLin]; ring
                rw [this]; exact mul_pos hε2 hnorm
              · have heq : evalLin m (-ℓ.2.1 + ε2 * -ℓ.1, ℓ.1 + ε2 * -ℓ.2.1) =
                    evalLin m (-ℓ.2.1, ℓ.1) + ε2 * evalLin m (-ℓ.1, -ℓ.2.1) := by simp only [evalLin]; ring
                rw [heq]; linarith [hp2 m hms]
          · have hsub : insert ℓ Cneg ⊆ 𝒜' := 𝓆                           ℓ (𝒬                    _ _)
            have hℓC : ℓ ∉ Cneg := fun h => hℓs (𝒬                    _ _ h)
            have hd0 : ∀ m ∈ s, 0 < sgnC Cneg m * evalLin m (ℓ.2.1, -ℓ.1) := by
              intro m hm
              have heq : evalLin m (ℓ.2.1, -ℓ.1) = -crossL ℓ m := by simp only [evalLin, crossL]; ring
              rw [heq]
              have hc := hnp ℓ (𝒦                      _ _) m (𝒪                        hm) (fun h => hℓs (h ▸ hm))
              by_cases hneg : crossL ℓ m < 0
              · rw [sgnC_mem (𝒞.mpr                 ⟨hm, hneg⟩)]; linarith
              · rw [sgnC_notMem (by simp [Cneg, hneg])]; rcases lt_or_gt_of_ne hc with h | h <;> linarith
            obtain ⟨ε1, hε1, hp1⟩ := exists_pos_perturb s
              (fun m => sgnC Cneg m * evalLin m (ℓ.2.1, -ℓ.1))
              (fun m => sgnC Cneg m * evalLin m (ℓ.1, ℓ.2.1)) hd0
            obtain ⟨ε2, hε2, hp2⟩ := exists_pos_perturb s
              (fun m => sgnC Cneg m * evalLin m (ℓ.2.1, -ℓ.1))
              (fun m => sgnC Cneg m * evalLin m (-ℓ.1, -ℓ.2.1)) hd0
            have hnorm := norm_sq_pos (hnz ℓ (𝒦                      _ _))
            refine ⟨𝒞.mpr                 ⟨𝒥.mpr                   hsub,
              (ℓ.2.1 + ε1 * ℓ.1, -ℓ.1 + ε1 * ℓ.2.1), fun m hm => ?_⟩,
              𝒦                      _ _, ?_⟩
            · rcases 𝒩.mp                 hm with hmℓ | hms
              · rw [hmℓ, sgnC_mem (𝒦                      _ _), one_mul]
                have : evalLin ℓ (ℓ.2.1 + ε1 * ℓ.1, -ℓ.1 + ε1 * ℓ.2.1) = ε1 * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) := by
                  simp only [evalLin]; ring
                rw [this]; exact mul_pos hε1 hnorm
              · have hne : m ≠ ℓ := fun h => hℓs (h ▸ hms)
                have hsgn : sgnC (insert ℓ Cneg) m = sgnC Cneg m := by simp [sgnC, hne]
                have heq : evalLin m (ℓ.2.1 + ε1 * ℓ.1, -ℓ.1 + ε1 * ℓ.2.1) =
                    evalLin m (ℓ.2.1, -ℓ.1) + ε1 * evalLin m (ℓ.1, ℓ.2.1) := by simp only [evalLin]; ring
                rw [hsgn, heq]; linarith [hp1 m hms]
            · rw [𝒷                   hℓC]
              refine 𝒞.mpr                 ⟨𝒥.mpr                   ((𝒬                    _ _).trans (𝓎                    _ _)),
                (ℓ.2.1 + ε2 * (-ℓ.1), -ℓ.1 + ε2 * (-ℓ.2.1)), fun m hm => ?_⟩
              rcases 𝒩.mp                 hm with hmℓ | hms
              · rw [hmℓ, sgnC_notMem hℓC]
                have : -1 * evalLin ℓ (ℓ.2.1 + ε2 * -ℓ.1, -ℓ.1 + ε2 * -ℓ.2.1) = ε2 * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) := by
                  simp only [evalLin]; ring
                rw [this]; exact mul_pos hε2 hnorm
              · have heq : evalLin m (ℓ.2.1 + ε2 * -ℓ.1, -ℓ.1 + ε2 * -ℓ.2.1) =
                    evalLin m (ℓ.2.1, -ℓ.1) + ε2 * evalLin m (-ℓ.1, -ℓ.2.1) := by simp only [evalLin]; ring
                rw [heq]; linarith [hp2 m hms]
      -- Same counting argument as card_chambers_eq: |asymp 𝒜'| = |asymp s| + 2
      have hmap_in : ∀ C ∈ asymp 𝒜', C.erase ℓ ∈ asymp s := by
        intro C hC
        have hsub := 𝒥.mp                   (𝒞.mp                 hC).1
        obtain ⟨d, hd⟩ := (𝒞.mp                 hC).2
        refine 𝒞.mpr                 ⟨𝒥.mpr                   (fun m hm =>
          (𝒩.mp                 (hsub (𝒯                       hm))).resolve_left (𝒰                      hm)), d, ?_⟩
        intro m hm
        have hne : m ≠ ℓ := fun h => hℓs (h ▸ hm)
        have hsgn : sgnC (C.erase ℓ) m = sgnC C m := by simp [sgnC, hne]
        rw [hsgn]; exact hd m (𝒪                        hm)
      have hcover : ∀ C ∈ asymp s, C ∈ asymp 𝒜' ∨ insert ℓ C ∈ asymp 𝒜' := by
        intro C hC
        have hsub := 𝒥.mp                   (𝒞.mp                 hC).1
        obtain ⟨d, hd⟩ := (𝒞.mp                 hC).2
        have hℓC : ℓ ∉ C := fun h => hℓs (hsub h)
        obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb s
          (fun m => sgnC C m * evalLin m d) (fun m => sgnC C m * evalLin m (ℓ.1, ℓ.2.1)) hd
        by_cases hval : evalLin ℓ d < 0
        · left
          refine 𝒞.mpr                 ⟨𝒥.mpr                   (hsub.trans (𝓎                    _ _)), d, fun m hm => ?_⟩
          rcases 𝒩.mp                 hm with rfl | hms
          · rw [sgnC_notMem hℓC]; linarith
          · exact hd m hms
        · right
          have hge : 0 ≤ evalLin ℓ d := not_lt.mp hval
          refine 𝒞.mpr                 ⟨𝒥.mpr                   (𝓆                           ℓ hsub),
            (d.1 + ε * ℓ.1, d.2 + ε * ℓ.2.1), fun m hm => ?_⟩
          rcases 𝒩.mp                 hm with hmℓ | hms
          · rw [hmℓ, sgnC_mem (𝒦                      _ _), one_mul]
            have hnorm := norm_sq_pos (hnz ℓ (𝒦                      _ _))
            have : evalLin ℓ (d.1 + ε * ℓ.1, d.2 + ε * ℓ.2.1) = evalLin ℓ d + ε * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) := by
              simp only [evalLin]; ring
            rw [this]; nlinarith
          · have hne : m ≠ ℓ := fun h => hℓs (h ▸ hms)
            have hsgn : sgnC (insert ℓ C) m = sgnC C m := by simp [sgnC, hne]
            have heq : evalLin m (d.1 + ε * ℓ.1, d.2 + ε * ℓ.2.1) = evalLin m d + ε * evalLin m (ℓ.1, ℓ.2.1) := by
              simp only [evalLin]; ring
            rw [hsgn, heq]; linarith [hpert m hms]
      set A1 := (asymp 𝒜').filter (fun C => ℓ ∉ C)
      set A2 := (asymp 𝒜').filter (fun C => ℓ ∈ C ∧ C.erase ℓ ∉ asymp 𝒜')
      set A3 := (asymp 𝒜').filter (fun C => ℓ ∈ C ∧ C.erase ℓ ∈ asymp 𝒜')
      have hpart : (asymp 𝒜').card = A1.card + A2.card + A3.card := by
        have hu12 : A1 ∪ A2 = (asymp 𝒜').filter (fun C => ℓ ∉ C ∨ (ℓ ∈ C ∧ C.erase ℓ ∉ asymp 𝒜')) := by
          ext C; simp only [A1, A2, 𝒴               , 𝒞                ]; tauto
        have hd12 : Disjoint A1 A2 := by rw [𝒻                     ]; intro C _ h1 h2; exact h1 h2.1
        have hd123 : Disjoint (A1 ∪ A2) A3 := by
          rw [hu12, 𝒻                     ]; intro C _ h1 h2; rcases h1 with h | ⟨_, h⟩ <;> tauto
        have hu123 : (A1 ∪ A2) ∪ A3 = asymp 𝒜' := by
          ext C; simp only [hu12, A3, 𝒴               , 𝒞                ]; tauto
        rw [← hu123, 𝒵                             hd123, 𝒵                             hd12]
      have hA12_eq : A1.card + A2.card = (asymp s).card := by
        rw [← 𝒵                             (by rw [𝒻                     ]; intro C _ h1 h2; exact h1 h2.1 : Disjoint A1 A2)]
        refine 𝓅               (fun C _ => C.erase ℓ) ?_ ?_ ?_
        · intro C hC
          rcases 𝒴.mp                hC with h1 | h2
          · exact hmap_in C (𝒞.mp                 h1).1
          · exact hmap_in C (𝒞.mp                 h2).1
        · intro C1 hC1 C2 hC2 heq
          rcases 𝒴.mp                hC1 with h1 | h1 <;> rcases 𝒴.mp                hC2 with h2 | h2
          · rw [← 𝒶                         (𝒞.mp                 h1).2,
                ← 𝒶                         (𝒞.mp                 h2).2, heq]
          · exfalso; rw [𝒶                         (𝒞.mp                 h1).2] at heq
            exact (𝒞.mp                 h2).2.2 (heq ▸ (𝒞.mp                 h1).1)
          · exfalso; rw [𝒶                         (𝒞.mp                 h2).2] at heq
            exact (𝒞.mp                 h1).2.2 (heq.symm ▸ (𝒞.mp                 h2).1)
          · rw [← 𝒿                   (𝒞.mp                 h1).2.1,
                ← 𝒿                   (𝒞.mp                 h2).2.1, heq]
        · intro C hC
          have hℓC : ℓ ∉ C := fun h => hℓs (𝒥.mp                   (𝒞.mp                 hC).1 h)
          by_cases hCin : C ∈ asymp 𝒜'
          · exact ⟨C, 𝓯                     _ (𝒞.mpr                 ⟨hCin, hℓC⟩), 𝒶                         hℓC⟩
          · have hCins := (hcover C hC).resolve_left hCin
            exact ⟨insert ℓ C, 𝓮                      _
              (𝒞.mpr                 ⟨hCins, 𝒦                      _ _, by rwa [𝒷                   hℓC]⟩),
              𝒷                   hℓC⟩
      have hA3_card : A3.card = 2 := by
        rw [hsplit_eq, 𝓘               ]
        intro heq
        apply hCne
        have h1 : (insert ℓ Cpos).erase ℓ = Cpos := 𝒷                   (fun h => hℓs (𝒬                    _ _ h))
        have h2 : (insert ℓ Cneg).erase ℓ = Cneg := 𝒷                   (fun h => hℓs (𝒬                    _ _ h))
        rw [← h1, ← h2, heq]
      rw [hpart, hA12_eq, hA3_card, hih, 𝓐                            hℓs]
      ring
    · have hse : s = ∅ := 𝓌.mp                                hsne
      subst hse
      have hnorm := norm_sq_pos (hnz ℓ (𝒹                         _))
      have hasymp1 : asymp {ℓ} = {∅, {ℓ}} := by
        ext C
        simp only [asymp, 𝒞                , 𝒥                  , 𝔉                          ,
          𝒩                , 𝒲                   ]
        constructor
        · rintro ⟨h, _⟩; exact h
        · rintro (rfl | rfl)
          · refine ⟨Or.inl rfl, (-ℓ.1, -ℓ.2.1), fun m hm => ?_⟩
            rw [𝒲.mp                    hm, sgnC_notMem (𝓉                   _)]
            have : -1 * evalLin ℓ (-ℓ.1, -ℓ.2.1) = ℓ.1 ^ 2 + ℓ.2.1 ^ 2 := by simp only [evalLin]; ring
            rw [this]; exact hnorm
          · refine ⟨Or.inr rfl, (ℓ.1, ℓ.2.1), fun m hm => ?_⟩
            rw [𝒲.mp                    hm, sgnC_mem (𝒹                         _), one_mul]
            have : evalLin ℓ (ℓ.1, ℓ.2.1) = ℓ.1 ^ 2 + ℓ.2.1 ^ 2 := by simp only [evalLin]; ring
            rw [this]; exact hnorm
      change (asymp {ℓ}).card = 2 * ({ℓ} : Finset Line).card
      rw [hasymp1, 𝓘                (𝔗                         ℓ), 𝓱                    ]

-- =========================================================================
-- Redundancy Elimination & Wall Lower Bounds
-- =========================================================================

-- Perturb y inside an open neighborhood so that the ray { (1-t) x + t y' | t > 0 }
-- avoids every v ∈ V (when x ∉ V)!
lemma exists_perturb_avoid_verts (_𝒜 : Finset Line) (x y : ℝ × ℝ) (V : Finset (ℝ × ℝ))
    (hx : x ∉ V)
    (W : Finset Line) (hWy : ∀ ℓ ∈ W, 0 < evalL ℓ y) :
    ∃ y' : ℝ × ℝ,
      (∀ ℓ ∈ W, 0 < evalL ℓ y') ∧
      ∀ v ∈ V, ∀ t : ℝ, 0 < t →
        ((1 - t) * x.1 + t * y'.1, (1 - t) * x.2 + t * y'.2) ≠ v := by
  -- Pick direction u = (1, s) not parallel to (v - x) for any v ∈ V, and not parallel to (y - x)!
  -- For fixed u with u ≠ 0, each v ∈ V hits {(1-t)x + t(y + ε u) | t > 0} for at most ONE ε ∈ ℝ!
  -- Because cross(y - x + ε u, v - x) = 0 ⇔ cross(y - x, v - x) + ε * cross(u, v - x) = 0!
  have hu : ∃ s : ℝ, ∀ v ∈ V, (v.2 - x.2) - s * (v.1 - x.1) ≠ 0 := by
    have hbad : (⋃ v ∈ (V : Set (ℝ × ℝ)), {s : ℝ | (v.2 - x.2) - s * (v.1 - x.1) = 0}).Finite := by
      refine 𝓃                  V.finite_toSet (fun v hv => ?_)
      have hvx : v ≠ x := fun h => hx (h ▸ hv)
      by_cases h1 : v.1 - x.1 = 0
      · have h2 : v.2 - x.2 ≠ 0 := by
          intro h2; apply hvx; apply Prod.ext <;> linarith
        refine 𝓨.subset                (fun s hs => ?_)
        simp only [𝒸                , h1] at hs; exfalso; apply h2; linarith
      · refine (𝓈                    ((v.2 - x.2) / (v.1 - x.1))).subset (fun s hs => ?_)
        simp only [𝒸                ] at hs
        simp only [𝓇                    ]
        rw [eq_div_iff h1]; linarith
    obtain ⟨s, -, hs⟩ := (𝓦                 (α := ℝ)).exists_notMem_finset hbad.toFinset
    refine ⟨s, fun v hv h0 => hs ?_⟩
    rw [𝓀                      ]
    exact 𝓔               hv h0
  obtain ⟨s, hs⟩ := hu
  -- Find ε0 > 0 such that ∀ ε ∈ (0, ε0), ∀ ℓ ∈ W, evalL ℓ (y + ε (1, s)) > 0
  obtain ⟨ε0, hε0, hpert⟩ := exists_pos_perturb W (fun ℓ => evalL ℓ y) (fun ℓ => evalLin ℓ (1, s)) hWy
  -- The set of bad ε where cross(y - x + ε (1, s), v - x) = 0 for some v ∈ V is finite!
  have hbad_eps : (⋃ v ∈ (V : Set (ℝ × ℝ)),
      {ε : ℝ | ((y.1 + ε * 1) - x.1) * (v.2 - x.2) - ((y.2 + ε * s) - x.2) * (v.1 - x.1) = 0}).Finite := by
    refine 𝓃                  V.finite_toSet (fun v hv => ?_)
    have hcoef : (v.2 - x.2) - s * (v.1 - x.1) ≠ 0 := hs v hv
    refine (𝓈                    (-((y.1 - x.1) * (v.2 - x.2) - (y.2 - x.2) * (v.1 - x.1)) /
      ((v.2 - x.2) - s * (v.1 - x.1)))).subset (fun ε hε => ?_)
    simp only [𝒸                ] at hε
    simp only [𝓇                    ]
    rw [eq_div_iff hcoef]; linarith
  -- Since (0, ε0) is infinite, pick ε ∈ (0, ε0) avoiding hbad_eps!
  have hinf : (Set.Ioo (0 : ℝ) ε0).Infinite := 𝓾                hε0
  obtain ⟨ε, hεIoo, hεgood⟩ := hinf.exists_notMem_finset hbad_eps.toFinset
  refine ⟨(y.1 + ε * 1, y.2 + ε * s), ?_, ?_⟩
  · intro ℓ hℓ
    rw [evalL_add_smul]
    have h1 := hWy ℓ hℓ
    have h2 := hpert ℓ hℓ
    have hlt := hεIoo.2
    have hgt := hεIoo.1
    by_cases hg : 0 ≤ evalLin ℓ (1, s)
    · nlinarith
    · nlinarith
  · intro v hv t ht heq
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg Prod.snd heq
    have hcross : ((y.1 + ε * 1) - x.1) * (v.2 - x.2) - ((y.2 + ε * s) - x.2) * (v.1 - x.1) = 0 := by
      have hmul : t * (((y.1 + ε * 1) - x.1) * (v.2 - x.2) - ((y.2 + ε * s) - x.2) * (v.1 - x.1)) = 0 := by
        linear_combination (v.2 - x.2) * h1 - (v.1 - x.1) * h2
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht)
    apply hεgood
    rw [𝓀                      ]
    exact 𝓔               hv hcross

-- Redundancy Elimination: any point satisfying the wall inequalities of C lies in R(C)!
lemma inReg_of_walls (𝒜 C : Finset Line)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0)
    (hC : C ∈ chambers 𝒜)
    (y : ℝ × ℝ) (hWy : ∀ ℓ ∈ walls 𝒜 C, 0 < sgnC C ℓ * evalL ℓ y) :
    inReg 𝒜 C y := by
  have hCsub := 𝒥.mp                   (𝒞.mp                 hC).1
  obtain ⟨x, hx⟩ := (𝒞.mp                 hC).2
  by_contra hnot
  simp only [inReg, not_forall, not_lt] at hnot
  obtain ⟨q, hqA, hqy⟩ := hnot
  -- First perturb y slightly so that sgnC C q * evalL q y1 < 0 strictly while keeping walls strict!
  have hex_y1 : ∃ y1 : ℝ × ℝ, (∀ ℓ ∈ walls 𝒜 C, 0 < sgnC C ℓ * evalL ℓ y1) ∧
      sgnC C q * evalL q y1 < 0 := by
    by_cases hlt : sgnC C q * evalL q y < 0
    · exact ⟨y, hWy, hlt⟩
    · have heq0 : evalL q y = 0 := by
        have hmul0 : sgnC C q * evalL q y = 0 := le_antisymm hqy (not_lt.mp hlt)
        by_cases hqC : q ∈ C
        · rw [sgnC_mem hqC, one_mul] at hmul0; exact hmul0
        · rw [sgnC_notMem hqC] at hmul0; linarith
      let d : ℝ × ℝ := (-sgnC C q * q.1, -sgnC C q * q.2.1)
      obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb (walls 𝒜 C)
        (fun ℓ => sgnC C ℓ * evalL ℓ y) (fun ℓ => sgnC C ℓ * evalLin ℓ d) hWy
      refine ⟨(y.1 + ε * d.1, y.2 + ε * d.2), ?_, ?_⟩
      · intro ℓ hℓ; rw [evalL_add_smul]; linarith [hpert ℓ hℓ]
      · rw [evalL_add_smul, heq0, zero_add]
        have hnorm := norm_sq_pos (hnz q hqA)
        have hsgn2 : sgnC C q * sgnC C q = 1 := by by_cases hqC : q ∈ C <;> simp [sgnC, hqC]
        have hcalc : sgnC C q * (ε * evalLin q d) = -ε * (q.1 ^ 2 + q.2.1 ^ 2) := by
          simp only [evalLin, d]
          linear_combination (-ε * (q.1 ^ 2 + q.2.1 ^ 2)) * hsgn2
        rw [hcalc]; nlinarith
  obtain ⟨y1, hWy1, hqy1⟩ := hex_y1
  -- Perturb y1 slightly so the open ray from x through y' avoids verts 𝒜, keeping signed W and signed (-q) positive!
  have hx_notV : x ∉ verts 𝒜 := by
    intro hxV
    obtain ⟨⟨m1, m2⟩, hm, hx_eq⟩ := 𝒢.mp                hxV
    have hm' := 𝒱.mp                  hm
    have h0 := hx m1 hm'.1
    rw [← hx_eq, evalL_interL_left (hnp m1 hm'.1 m2 hm'.2.1 hm'.2.2)] at h0
    simp at h0
  let signedLine : Line → ℝ → Line := fun ℓ s => (s * ℓ.1, s * ℓ.2.1, s * ℓ.2.2)
  have heval_signed : ∀ ℓ s p, evalL (signedLine ℓ s) p = s * evalL ℓ p := by
    intro ℓ s p; simp only [evalL, signedLine]; ring
  let Wsigned : Finset Line := insert (signedLine q (-sgnC C q))
    ((walls 𝒜 C).image (fun ℓ => signedLine ℓ (sgnC C ℓ)))
  have hWsigned : ∀ m ∈ Wsigned, 0 < evalL m y1 := by
    intro m hm
    rcases 𝒩.mp                 hm with rfl | hm'
    · rw [heval_signed]; linarith
    · obtain ⟨ℓ, hℓ, rfl⟩ := 𝒢.mp                hm'
      rw [heval_signed]; exact hWy1 ℓ hℓ
  obtain ⟨y', hWy', havoid⟩ := exists_perturb_avoid_verts 𝒜 x y1 (verts 𝒜) hx_notV Wsigned hWsigned
  have hWy'_orig : ∀ ℓ ∈ walls 𝒜 C, 0 < sgnC C ℓ * evalL ℓ y' := by
    intro ℓ hℓ
    have := hWy' (signedLine ℓ (sgnC C ℓ)) (𝒪                        (𝒢.mpr                ⟨ℓ, hℓ, rfl⟩))
    rwa [heval_signed] at this
  have hqy' : sgnC C q * evalL q y' < 0 := by
    have := hWy' (signedLine q (-sgnC C q)) (𝒦                      _ _)
    rw [heval_signed] at this; linarith
  -- Consider all lines ℓ ∈ 𝒜 crossed strictly between x and y'
  let crossSet : Finset Line := 𝒜.filter (fun ℓ => sgnC C ℓ * evalL ℓ y' < 0)
  have hcross_ne : crossSet.Nonempty := ⟨q, 𝒞.mpr                 ⟨hqA, hqy'⟩⟩
  let hitT : Line → ℝ := fun ℓ => evalL ℓ x / (evalL ℓ x - evalL ℓ y')
  obtain ⟨ℓstar, hℓstar_mem, hℓstar_min⟩ := 𝔔                       crossSet hitT hcross_ne
  have hℓstarA : ℓstar ∈ 𝒜 := (𝒞.mp                 hℓstar_mem).1
  have hℓstar_neg : sgnC C ℓstar * evalL ℓstar y' < 0 := (𝒞.mp                 hℓstar_mem).2
  have hℓstar_pos : 0 < sgnC C ℓstar * evalL ℓstar x := hx ℓstar hℓstarA
  have hdenom_ne : evalL ℓstar x - evalL ℓstar y' ≠ 0 := by
    intro h0
    have heq : evalL ℓstar x = evalL ℓstar y' := sub_eq_zero.mp h0
    rw [heq] at hℓstar_pos; linarith
  have htstar_pos : 0 < hitT ℓstar := by
    dsimp only [hitT]
    by_cases hCℓ : ℓstar ∈ C
    · rw [sgnC_mem hCℓ, one_mul] at hℓstar_pos hℓstar_neg
      exact div_pos hℓstar_pos (by linarith)
    · rw [sgnC_notMem hCℓ] at hℓstar_pos hℓstar_neg
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have htstar_lt1 : hitT ℓstar < 1 := by
    dsimp only [hitT]
    by_cases hCℓ : ℓstar ∈ C
    · rw [sgnC_mem hCℓ, one_mul] at hℓstar_pos hℓstar_neg
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · rw [sgnC_notMem hCℓ] at hℓstar_pos hℓstar_neg
      rw [div_lt_iff_of_neg (by linarith)]; linarith
  set tstar := hitT ℓstar
  let z : ℝ × ℝ := ((1 - tstar) * x.1 + tstar * y'.1, (1 - tstar) * x.2 + tstar * y'.2)
  have hz_star : evalL ℓstar z = 0 := by
    rw [evalL_combo]; dsimp only [tstar, hitT]; field_simp [hdenom_ne]; ring
  -- For every OTHER line m ∈ 𝒜.erase ℓstar, sgnC C m * evalL m z > 0!
  have hz_other : ∀ m ∈ 𝒜.erase ℓstar, 0 < sgnC C m * evalL m z := by
    intro m hm
    have hmA := 𝒯                       hm
    have hmne := 𝒰                      hm
    have hmx := hx m hmA
    have hmz_ne0 : evalL m z ≠ 0 := by
      intro hm0
      have hz_eq : z = interL ℓstar m :=
        eq_interL_of_evalL_zero (hnp ℓstar hℓstarA m hmA hmne.symm) hz_star hm0
      have hv_mem : interL ℓstar m ∈ verts 𝒜 :=
        𝒢.mpr                ⟨(ℓstar, m), 𝒱.mpr                  ⟨hℓstarA, hmA, hmne.symm⟩, rfl⟩
      exact havoid (interL ℓstar m) hv_mem tstar htstar_pos hz_eq
    have hmz_nonneg : 0 ≤ sgnC C m * evalL m z := by
      rw [evalL_combo]
      have hlin : sgnC C m * ((1 - tstar) * evalL m x + tstar * evalL m y') =
          (1 - tstar) * (sgnC C m * evalL m x) + tstar * (sgnC C m * evalL m y') := by ring
      rw [hlin]
      by_cases hmneg : sgnC C m * evalL m y' < 0
      · have hle : tstar ≤ hitT m := hℓstar_min m (𝒞.mpr                 ⟨hmA, hmneg⟩)
        -- Since tstar ≤ hitT m, linear interpolation at tstar is ≥ 0!
        have hpos_diff : 0 < sgnC C m * evalL m x - sgnC C m * evalL m y' := by linarith
        have hhit_eq : hitT m = (sgnC C m * evalL m x) / (sgnC C m * evalL m x - sgnC C m * evalL m y') := by
          dsimp only [hitT]
          by_cases hmC : m ∈ C
          · simp [sgnC_mem hmC]
          · simp only [sgnC_notMem hmC]
            rw [sgnC_notMem hmC] at hmx hmneg
            have hne1 : evalL m x - evalL m y' ≠ 0 := by linarith
            have hne2 : -1 * evalL m x - -1 * evalL m y' ≠ 0 := by linarith
            rw [div_eq_div_iff hne1 hne2]; ring
        rw [hhit_eq, le_div_iff₀ hpos_diff] at hle
        nlinarith
      · have hmge : 0 ≤ sgnC C m * evalL m y' := not_lt.mp hmneg
        nlinarith
    have hne0 : sgnC C m * evalL m z ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with hs | he
      · by_cases hmC : m ∈ C <;> simp [sgnC, hmC] at hs
      · exact hmz_ne0 he
    exact lt_of_le_of_ne hmz_nonneg hne0.symm
  -- Perturb z slightly into flipC C ℓstar to prove ℓstar ∈ walls 𝒜 C!
  let nvec : ℝ × ℝ := (-sgnC C ℓstar * ℓstar.1, -sgnC C ℓstar * ℓstar.2.1)
  obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb (𝒜.erase ℓstar)
    (fun m => sgnC C m * evalL m z) (fun m => sgnC C m * evalLin m nvec) hz_other
  have hflip_in : flipC C ℓstar ∈ chambers 𝒜 := by
    refine 𝒞.mpr                 ⟨𝒥.mpr                   (flipC_subset hCsub hℓstarA),
      (z.1 + ε * nvec.1, z.2 + ε * nvec.2), fun m hm => ?_⟩
    by_cases hmeq : m = ℓstar
    · rw [hmeq, sgnC_flipC_self, evalL_add_smul, hz_star, zero_add]
      have hnorm := norm_sq_pos (hnz ℓstar hℓstarA)
      have hsgn2 : sgnC C ℓstar * sgnC C ℓstar = 1 := by by_cases hCℓ : ℓstar ∈ C <;> simp [sgnC, hCℓ]
      have hcalc : -sgnC C ℓstar * (ε * evalLin ℓstar (nvec.1, nvec.2)) = ε * (ℓstar.1 ^ 2 + ℓstar.2.1 ^ 2) := by
        simp only [evalLin, nvec]
        linear_combination (ε * (ℓstar.1 ^ 2 + ℓstar.2.1 ^ 2)) * hsgn2
      rw [hcalc]; exact mul_pos hε hnorm
    · rw [sgnC_flipC_eq hmeq, evalL_add_smul]
      linarith [hpert m (𝒳.mpr                ⟨hmeq, hm⟩)]
  have hwall : ℓstar ∈ walls 𝒜 C := 𝒞.mpr                 ⟨hℓstarA, hflip_in⟩
  have hpos' := hWy'_orig ℓstar hwall
  linarith

-- Non-asymptotic (bounded) chambers have at least 3 walls
lemma three_le_walls_of_not_asymp (𝒜 C : Finset Line)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0)
    (hC : C ∈ chambers 𝒜) (hnot : C ∉ asymp 𝒜) :
    3 ≤ (walls 𝒜 C).card := by
  have hCsub := 𝒥.mp                   (𝒞.mp                 hC).1
  obtain ⟨x, hx⟩ := (𝒞.mp                 hC).2
  by_contra hlt
  have hle2 : (walls 𝒜 C).card ≤ 2 := by omega
  -- Any ≤ 2 pairwise nonparallel linear functionals admit d with ∀ ℓ ∈ walls 𝒜 C, 0 < sgnC C ℓ * evalLin ℓ d!
  have hex_d : ∃ d : ℝ × ℝ, ∀ ℓ ∈ walls 𝒜 C, 0 < sgnC C ℓ * evalLin ℓ d := by
    have hcases : (walls 𝒜 C).card = 0 ∨ (walls 𝒜 C).card = 1 ∨ (walls 𝒜 C).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [𝓜.mp                   h0]; exact ⟨(1, 0), by simp⟩
    · obtain ⟨ℓ, hℓeq⟩ := 𝓢.mp                  h1
      have hℓA : ℓ ∈ 𝒜 := (𝒬                    _ _) (hℓeq ▸ 𝒹                         ℓ)
      refine ⟨(sgnC C ℓ * ℓ.1, sgnC C ℓ * ℓ.2.1), fun m hm => ?_⟩
      rw [hℓeq, 𝒲                   ] at hm; rw [hm]
      have hnorm := norm_sq_pos (hnz ℓ hℓA)
      have hsgn2 : sgnC C ℓ * sgnC C ℓ = 1 := by by_cases hCℓ : ℓ ∈ C <;> simp [sgnC, hCℓ]
      have hcalc : sgnC C ℓ * evalLin ℓ (sgnC C ℓ * ℓ.1, sgnC C ℓ * ℓ.2.1) = ℓ.1 ^ 2 + ℓ.2.1 ^ 2 := by
        simp only [evalLin]; linear_combination (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) * hsgn2
      rw [hcalc]; exact hnorm
    · obtain ⟨ℓ1, ℓ2, hne, h12eq⟩ := 𝓠.mp                  h2
      have hℓ1A : ℓ1 ∈ 𝒜 := (𝒬                    _ _) (h12eq ▸ 𝒦                      _ _)
      have hℓ2A : ℓ2 ∈ 𝒜 := (𝒬                    _ _) (h12eq ▸ 𝒪                        (𝒹                         _))
      have hc := hnp ℓ1 hℓ1A ℓ2 hℓ2A hne
      let s1 := sgnC C ℓ1
      let s2 := sgnC C ℓ2
      let d : ℝ × ℝ := ((s1 * ℓ2.2.1 - s2 * ℓ1.2.1) / crossL ℓ1 ℓ2,
                        (-s1 * ℓ2.1 + s2 * ℓ1.1) / crossL ℓ1 ℓ2)
      refine ⟨d, fun m hm => ?_⟩
      rw [h12eq] at hm
      simp only [𝒩                , 𝒲                   ] at hm
      rcases hm with hm1 | hm2
      · rw [hm1]
        have hs1 : s1 * s1 = 1 := by by_cases h : ℓ1 ∈ C <;> simp [s1, sgnC, h]
        have hcalc : evalLin ℓ1 d = s1 := by
          simp only [evalLin, d]; field_simp [hc]; simp only [crossL]; ring
        change 0 < s1 * evalLin ℓ1 d
        rw [hcalc, hs1]; norm_num
      · rw [hm2]
        have hs2 : s2 * s2 = 1 := by by_cases h : ℓ2 ∈ C <;> simp [s2, sgnC, h]
        have hcalc : evalLin ℓ2 d = s2 := by
          simp only [evalLin, d]; field_simp [hc]; simp only [crossL]; ring
        change 0 < s2 * evalLin ℓ2 d
        rw [hcalc, hs2]; norm_num
  obtain ⟨d, hd⟩ := hex_d
  -- Perturb d slightly to d' so that ∀ ℓ ∈ 𝒜, evalLin ℓ d' ≠ 0 while keeping walls strict!
  have hd'_exists : ∃ d' : ℝ × ℝ, (∀ ℓ ∈ walls 𝒜 C, 0 < sgnC C ℓ * evalLin ℓ d') ∧
      (∀ ℓ ∈ 𝒜, evalLin ℓ d' ≠ 0) := by
    -- Pick u = (1, s) with evalLin ℓ u ≠ 0 for all ℓ ∈ 𝒜
    have hu : ∃ s : ℝ, ∀ ℓ ∈ 𝒜, ℓ.1 + s * ℓ.2.1 ≠ 0 := by
      have hbad : (⋃ ℓ ∈ (𝒜 : Set Line), {s : ℝ | ℓ.1 + s * ℓ.2.1 = 0}).Finite := by
        refine 𝓃                  𝒜.finite_toSet (fun ℓ hℓ => ?_)
        by_cases h2 : ℓ.2.1 = 0
        · have h1 : ℓ.1 ≠ 0 := (hnz ℓ hℓ).resolve_right (not_not.mpr h2)
          refine 𝓨.subset                (fun s hs => ?_)
          simp only [𝒸                , h2] at hs; exfalso; apply h1; linarith
        · refine (𝓈                    (-ℓ.1 / ℓ.2.1)).subset (fun s hs => ?_)
          simp only [𝒸                ] at hs; simp only [𝓇                    ]
          rw [eq_div_iff h2]; linarith
      obtain ⟨s, -, hs⟩ := (𝓦                 (α := ℝ)).exists_notMem_finset hbad.toFinset
      refine ⟨s, fun ℓ hℓ h0 => hs ?_⟩
      rw [𝓀                      ]; exact 𝓔               hℓ h0
    obtain ⟨s, hs⟩ := hu
    obtain ⟨ε0, hε0, hpert⟩ := exists_pos_perturb (walls 𝒜 C)
      (fun ℓ => sgnC C ℓ * evalLin ℓ d) (fun ℓ => sgnC C ℓ * evalLin ℓ (1, s)) hd
    have hbad_eps : (⋃ ℓ ∈ (𝒜 : Set Line), {ε : ℝ | evalLin ℓ d + ε * (ℓ.1 + s * ℓ.2.1) = 0}).Finite := by
      refine 𝓃                  𝒜.finite_toSet (fun ℓ hℓ => ?_)
      have hc := hs ℓ hℓ
      refine (𝓈                    (-evalLin ℓ d / (ℓ.1 + s * ℓ.2.1))).subset (fun ε hε => ?_)
      simp only [𝒸                ] at hε; simp only [𝓇                    ]
      rw [eq_div_iff hc]; linarith
    obtain ⟨ε, hεIoo, hεgood⟩ := (𝓾                hε0).exists_notMem_finset hbad_eps.toFinset
    refine ⟨(d.1 + ε * 1, d.2 + ε * s), ?_, ?_⟩
    · intro ℓ hℓ
      have heq : evalLin ℓ (d.1 + ε * 1, d.2 + ε * s) = evalLin ℓ d + ε * evalLin ℓ (1, s) := by
        simp only [evalLin]; ring
      rw [heq]
      have h1 := hd ℓ hℓ; have h2 := hpert ℓ hℓ
      have hgt := hεIoo.1; have hlt := hεIoo.2
      by_cases hg : 0 ≤ sgnC C ℓ * evalLin ℓ (1, s) <;> nlinarith
    · intro ℓ hℓ h0
      apply hεgood; rw [𝓀                      ]
      refine 𝓔               hℓ ?_
      simp only [𝒸                ]
      simp only [evalLin] at h0 ⊢; linarith
  obtain ⟨d', hd'W, hd'nz⟩ := hd'_exists
  -- Now for EVERY t > 0, x + t • d' satisfies all wall inequalities, hence lies in R(C) by inReg_of_walls!
  have hray : ∀ t : ℝ, 0 < t → inReg 𝒜 C (x.1 + t * d'.1, x.2 + t * d'.2) := by
    intro t ht
    apply inReg_of_walls 𝒜 C hnz hnp hC
    intro ℓ hℓ
    rw [evalL_add_smul]
    have h1 := hx ℓ ((𝒬                    _ _) hℓ)
    have h2 := hd'W ℓ hℓ
    nlinarith
  -- Therefore ∀ ℓ ∈ 𝒜, sgnC C ℓ * evalLin ℓ d' > 0, contradicting hnot!
  apply hnot
  refine 𝒞.mpr                 ⟨𝒥.mpr                   hCsub, d', fun ℓ hℓ => ?_⟩
  have hge : 0 ≤ sgnC C ℓ * evalLin ℓ d' := by
    by_contra hneg
    have hlt' : sgnC C ℓ * evalLin ℓ d' < 0 := not_le.mp hneg
    let t : ℝ := (sgnC C ℓ * evalL ℓ x) / (-(sgnC C ℓ * evalLin ℓ d')) + 1
    have ht : 0 < t := by
      dsimp only [t]
      have h1 := hx ℓ hℓ
      have : 0 < (sgnC C ℓ * evalL ℓ x) / (-(sgnC C ℓ * evalLin ℓ d')) := div_pos h1 (by linarith)
      linarith
    have hpos := hray t ht ℓ hℓ
    rw [evalL_add_smul] at hpos
    have hcalc : sgnC C ℓ * (evalL ℓ x + t * evalLin ℓ d') =
        sgnC C ℓ * evalL ℓ x + t * (sgnC C ℓ * evalLin ℓ d') := by ring
    rw [hcalc] at hpos
    have hne_den : sgnC C ℓ * evalLin ℓ d' ≠ 0 := ne_of_lt hlt'
    have hsimp : t * (sgnC C ℓ * evalLin ℓ d') = -(sgnC C ℓ * evalL ℓ x) + sgnC C ℓ * evalLin ℓ d' := by
      dsimp only [t]
      rw [add_mul, one_mul, div_neg, neg_mul, div_mul_cancel₀ _ hne_den]
    linarith
  have hne0 : sgnC C ℓ * evalLin ℓ d' ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with hs | he
    · by_cases hCℓ : ℓ ∈ C <;> simp [sgnC, hCℓ] at hs
    · exact hd'nz ℓ hℓ he
  exact lt_of_le_of_ne hge hne0.symm

-- Every asymptotic chamber has at least 2 walls when |𝒜| ≥ 2
lemma two_le_walls_of_asymp (𝒜 C : Finset Line)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0)
    (hcard2 : 2 ≤ 𝒜.card)
    (hC : C ∈ asymp 𝒜) :
    2 ≤ (walls 𝒜 C).card := by
  have hCch : C ∈ chambers 𝒜 := asymp_subset_chambers 𝒜 hC
  obtain ⟨x, hx⟩ := (𝒞.mp                 hCch).2
  by_contra hlt
  have hle1 : (walls 𝒜 C).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · -- 0 walls: every point y ∈ ℝ² lies in R(C), impossible since 𝒜 is nonempty!
    obtain ⟨ℓ, hℓA⟩ := 𝓏.mp               (by omega : 0 < 𝒜.card)
    have hnorm := norm_sq_pos (hnz ℓ hℓA)
    -- Pick y on ℓ: evalL ℓ (lineOrig ℓ) = 0, contradicting inReg 𝒜 C (lineOrig ℓ)!
    have hreg := inReg_of_walls 𝒜 C hnz hnp hCch (lineOrig ℓ) (by rw [𝓜.mp                   h0]; simp)
    have hpos := hreg ℓ hℓA
    have hzero : evalL ℓ (lineOrig ℓ) = 0 := by simpa [linePt] using evalL_linePt_self (hnz ℓ hℓA) 0
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · -- 1 wall {ℓ}: pick any OTHER line m ∈ 𝒜 \ {ℓ}, pick y on m with sgnC C ℓ * evalL ℓ y > 0!
    obtain ⟨ℓ, hℓeq⟩ := 𝓢.mp                  h1
    have hℓA : ℓ ∈ 𝒜 := (𝒬                    _ _) (hℓeq ▸ 𝒹                         ℓ)
    have hcard_er : 0 < (𝒜.erase ℓ).card := by rw [𝓭                        hℓA]; omega
    obtain ⟨m, hm⟩ := 𝓏.mp               hcard_er
    have hmA := 𝒯                       hm
    have hne : m ≠ ℓ := 𝒰                      hm
    have hc : crossL m ℓ ≠ 0 := hnp m hmA ℓ hℓA hne
    -- Choose t so that evalL ℓ (linePt m t) = sgnC C ℓ (so sgnC C ℓ * evalL ℓ (linePt m t) = 1 > 0!)
    let t : ℝ := interParam m ℓ + sgnC C ℓ / crossL m ℓ
    have hreg := inReg_of_walls 𝒜 C hnz hnp hCch (linePt m t) (fun w hw => by
      rw [hℓeq, 𝒲                   ] at hw; rw [hw]
      rw [evalL_linePt_eq_mul_sub hc]
      have hsub : t - interParam m ℓ = sgnC C ℓ / crossL m ℓ := by dsimp only [t]; ring
      rw [hsub, div_mul_cancel₀ _ hc]
      by_cases hCℓ : ℓ ∈ C <;> simp [sgnC, hCℓ])
    have hpos := hreg m hmA
    rw [evalL_linePt_self (hnz m hmA), mul_zero] at hpos
    exact lt_irrefl 0 hpos

-- For any non-concurrent arrangement (|𝒜| ≥ 3), every antipodal pair (C, 𝒜 \ C) in asymp 𝒜
-- has (walls 𝒜 C).card + (walls 𝒜 (𝒜 \ C)).card ≥ 5!
lemma five_le_walls_add_compl (𝒜 C : Finset Line)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0)
    (hnc : ¬ ∃ v : ℝ × ℝ, ∀ m ∈ 𝒜, evalL m v = 0)
    (hcard2 : 2 ≤ 𝒜.card)
    (hC : C ∈ asymp 𝒜) :
    5 ≤ (walls 𝒜 C).card + (walls 𝒜 (𝒜 \ C)).card := by
  have hCsub := 𝒥.mp                   (𝒞.mp                 hC).1
  obtain ⟨dC, hdC⟩ := (𝒞.mp                 hC).2
  have hCneg : 𝒜 \ C ∈ asymp 𝒜 := by
    refine 𝒞.mpr                 ⟨𝒥.mpr                   𝓙                  , (-dC.1, -dC.2), fun ℓ hℓ => ?_⟩
    have hsgn : sgnC (𝒜 \ C) ℓ = -sgnC C ℓ := by
      by_cases h : ℓ ∈ C <;> simp [sgnC, h, hℓ]
    have hev : evalLin ℓ (-dC.1, -dC.2) = -evalLin ℓ dC := by simp only [evalLin]; ring
    rw [hsgn, hev]; linarith [hdC ℓ hℓ]
  have hge1 := two_le_walls_of_asymp 𝒜 C hnz hnp hcard2 hC
  have hge2 := two_le_walls_of_asymp 𝒜 (𝒜 \ C) hnz hnp hcard2 hCneg
  by_contra hlt
  have hw1 : (walls 𝒜 C).card = 2 := by omega
  have hw2 : (walls 𝒜 (𝒜 \ C)).card = 2 := by omega
  obtain ⟨ℓ1, ℓ2, hne12, hW1eq⟩ := 𝓠.mp                  hw1
  have hℓ1A : ℓ1 ∈ 𝒜 := (𝒬                    _ _) (hW1eq ▸ 𝒦                      _ _)
  have hℓ2A : ℓ2 ∈ 𝒜 := (𝒬                    _ _) (hW1eq ▸ 𝒪                        (𝒹                         _))
  have hCch : C ∈ chambers 𝒜 := asymp_subset_chambers 𝒜 hC
  have hCneg_ch : 𝒜 \ C ∈ chambers 𝒜 := asymp_subset_chambers 𝒜 hCneg
  -- Helper: any direction d satisfying wall inequalities of C satisfies sgnC C m * evalLin m d ≥ 0 for all m ∈ 𝒜
  have hcone_dom : ∀ (D : Finset Line), D ∈ chambers 𝒜 →
      ∀ d : ℝ × ℝ, (∀ ℓ ∈ walls 𝒜 D, 0 < sgnC D ℓ * evalLin ℓ d) →
      ∀ m ∈ 𝒜, 0 ≤ sgnC D m * evalLin m d := by
    intro D hD d hdW m hmA
    obtain ⟨xD, hxD⟩ := (𝒞.mp                 hD).2
    by_contra hneg
    have hlt' : sgnC D m * evalLin m d < 0 := not_le.mp hneg
    let t : ℝ := (sgnC D m * evalL m xD) / (-(sgnC D m * evalLin m d)) + 1
    have ht : 0 < t := by
      dsimp only [t]
      have : 0 < (sgnC D m * evalL m xD) / (-(sgnC D m * evalLin m d)) := div_pos (hxD m hmA) (by linarith)
      linarith
    have hreg := inReg_of_walls 𝒜 D hnz hnp hD (xD.1 + t * d.1, xD.2 + t * d.2) (fun ℓ hℓ => by
      rw [evalL_add_smul]; have h1 := hxD ℓ ((𝒬                    _ _) hℓ); have h2 := hdW ℓ hℓ; nlinarith)
    have hpos := hreg m hmA
    rw [evalL_add_smul] at hpos
    have hcalc : sgnC D m * (evalL m xD + t * evalLin m d) =
        sgnC D m * evalL m xD + t * (sgnC D m * evalLin m d) := by ring
    rw [hcalc] at hpos
    have hne_den : sgnC D m * evalLin m d ≠ 0 := ne_of_lt hlt'
    have hsimp : t * (sgnC D m * evalLin m d) = -(sgnC D m * evalL m xD) + sgnC D m * evalLin m d := by
      dsimp only [t]
      rw [add_mul, one_mul, div_neg, neg_mul, div_mul_cancel₀ _ hne_den]
    linarith
  -- Step 1: Prove walls 𝒜 C ⊆ walls 𝒜 (𝒜 \ C), hence walls 𝒜 (𝒜 \ C) = {ℓ1, ℓ2}!
  have hWsub : walls 𝒜 C ⊆ walls 𝒜 (𝒜 \ C) := by
    intro ℓ hℓ
    by_contra hnotW2
    have hℓA : ℓ ∈ 𝒜 := (𝒬                    _ _) hℓ
    -- Let ℓother be the other wall of C
    have hex_other : ∃ ℓo ∈ walls 𝒜 C, ℓo ≠ ℓ ∧ walls 𝒜 C = {ℓ, ℓo} := by
      rw [hW1eq] at hℓ
      rcases 𝒩.mp                 hℓ with rfl | h2
      · exact ⟨ℓ2, hW1eq ▸ 𝒪                        (𝒹                         _), hne12.symm, hW1eq⟩
      · rw [𝒲                   ] at h2; subst h2
        exact ⟨ℓ1, hW1eq ▸ 𝒦                      _ _, hne12, by rw [hW1eq, 𝔎               ]⟩
    obtain ⟨ℓo, hℓoW, hne_o, hWeq⟩ := hex_other
    have hℓoA : ℓo ∈ 𝒜 := (𝒬                    _ _) hℓoW
    have hc_o := hnp ℓ hℓA ℓo hℓoA hne_o.symm
    -- Pick d0 with evalLin ℓ d0 = 0 and sgnC C ℓo * evalLin ℓo d0 > 0!
    let sgn0 : ℝ := if 0 < sgnC C ℓo * crossL ℓ ℓo then 1 else -1
    let d0 : ℝ × ℝ := (sgn0 * (-ℓ.2.1), sgn0 * ℓ.1)
    have hd0_ℓ : evalLin ℓ d0 = 0 := by simp only [evalLin, d0]; ring
    have hd0_other : 0 < sgnC C ℓo * evalLin ℓo d0 := by
      have hev : evalLin ℓo d0 = sgn0 * crossL ℓ ℓo := by simp only [evalLin, d0, crossL]; ring
      rw [hev]
      have hne0 : sgnC C ℓo * crossL ℓ ℓo ≠ 0 := by
        intro h0; rcases mul_eq_zero.mp h0 with hs | hcr
        · by_cases h : ℓo ∈ C <;> simp [sgnC, h] at hs
        · exact hc_o hcr
      dsimp only [sgn0]
      split_ifs with hpos
      · linarith
      · rcases lt_or_gt_of_ne hne0 with hlt' | hgt' <;> linarith
    -- For every m ∈ walls 𝒜 (𝒜 \ C), m ≠ ℓ, and sgnC C m * evalLin m d0 > 0!
    have hd0_W2 : ∀ m ∈ walls 𝒜 (𝒜 \ C), 0 < sgnC C m * evalLin m d0 := by
      intro m hmW2
      have hmA : m ∈ 𝒜 := (𝒬                    _ _) hmW2
      have hmne : m ≠ ℓ := fun h => hnotW2 (h ▸ hmW2)
      -- Approximate d0 by d0 + ε • nℓ inside Cone(C) to get sgnC C m * evalLin m d0 ≥ 0
      let nℓ : ℝ × ℝ := (sgnC C ℓ * ℓ.1, sgnC C ℓ * ℓ.2.1)
      have hge0 : 0 ≤ sgnC C m * evalLin m d0 := by
        by_contra hneg
        have hlt' : sgnC C m * evalLin m d0 < 0 := not_le.mp hneg
        obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb ({ℓo} : Finset Line)
          (fun w => sgnC C w * evalLin w d0) (fun w => sgnC C w * evalLin w nℓ)
          (fun w hw => by rw [𝒲.mp                    hw]; exact hd0_other)
        -- Also make ε small enough that sgnC C m * (evalLin m d0 + ε * evalLin m nℓ) < 0!
        let ε' : ℝ := if 0 < sgnC C m * evalLin m nℓ
            then min ε (-(sgnC C m * evalLin m d0) / (2 * (sgnC C m * evalLin m nℓ)))
            else ε
        have hε'_pos : 0 < ε' := by
          dsimp only [ε']; split_ifs with hp
          · exact lt_min hε (div_pos (by linarith) (by linarith))
          · exact hε
        have hε'_le : ε' ≤ ε := by dsimp only [ε']; split_ifs; exact min_le_left _ _; exact le_refl _
        let d1 : ℝ × ℝ := (d0.1 + ε' * nℓ.1, d0.2 + ε' * nℓ.2)
        have hd1W : ∀ w ∈ walls 𝒜 C, 0 < sgnC C w * evalLin w d1 := by
          intro w hw
          rw [hWeq] at hw; simp only [𝒩                , 𝒲                   ] at hw
          rcases hw with hw1 | hw2
          · rw [hw1]
            have hev : evalLin ℓ d1 = ε' * evalLin ℓ nℓ := by simp only [evalLin, d1, d0]; ring
            rw [hev]
            have hnorm := norm_sq_pos (hnz ℓ hℓA)
            have hsgn2 : sgnC C ℓ * sgnC C ℓ = 1 := by by_cases h : ℓ ∈ C <;> simp [sgnC, h]
            have hcalc : sgnC C ℓ * (ε' * evalLin ℓ nℓ) = ε' * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) := by
              simp only [evalLin, nℓ]; linear_combination (ε' * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2)) * hsgn2
            rw [hcalc]; exact mul_pos hε'_pos hnorm
          · rw [hw2]
            have hev : evalLin ℓo d1 = evalLin ℓo d0 + ε' * evalLin ℓo nℓ := by simp only [evalLin, d1]; ring
            rw [hev]
            have h1 := hpert ℓo (𝒹                         _)
            by_cases hg : 0 ≤ sgnC C ℓo * evalLin ℓo nℓ <;> nlinarith
        have hm_ge := hcone_dom C hCch d1 hd1W m hmA
        have hev : evalLin m d1 = evalLin m d0 + ε' * evalLin m nℓ := by simp only [evalLin, d1]; ring
        rw [hev] at hm_ge
        dsimp only [ε'] at hm_ge
        split_ifs at hm_ge with hp
        · have hle : min ε (-(sgnC C m * evalLin m d0) / (2 * (sgnC C m * evalLin m nℓ))) ≤
              -(sgnC C m * evalLin m d0) / (2 * (sgnC C m * evalLin m nℓ)) := min_le_right _ _
          have hmul : min ε (-(sgnC C m * evalLin m d0) / (2 * (sgnC C m * evalLin m nℓ))) *
              (sgnC C m * evalLin m nℓ) ≤ -(sgnC C m * evalLin m d0) / 2 := by
            have := mul_le_mul_of_nonneg_right hle (le_of_lt hp)
            have heq : -(sgnC C m * evalLin m d0) / (2 * (sgnC C m * evalLin m nℓ)) *
                (sgnC C m * evalLin m nℓ) = -(sgnC C m * evalLin m d0) / 2 := by
              rw [← div_div, div_mul_cancel₀ _ (ne_of_gt hp)]
            linarith
          nlinarith
        · nlinarith
      have hne0 : sgnC C m * evalLin m d0 ≠ 0 := by
        intro h0; rcases mul_eq_zero.mp h0 with hs | he
        · by_cases h : m ∈ C <;> simp [sgnC, h] at hs
        · have hev : evalLin m d0 = sgn0 * crossL ℓ m := by simp only [evalLin, d0, crossL]; ring
          rw [hev] at he
          rcases mul_eq_zero.mp he with hs0 | hcr
          · dsimp only [sgn0] at hs0; split_ifs at hs0 <;> norm_num at hs0
          · exact hnp ℓ hℓA m hmA hmne.symm hcr
      exact lt_of_le_of_ne hge0 hne0.symm
    -- Now perturb d0 slightly to the WRONG side of ℓ (`-nℓ`) while keeping all m ∈ walls 𝒜 (𝒜 \ C) strict!
    let neg_nℓ : ℝ × ℝ := (-sgnC C ℓ * ℓ.1, -sgnC C ℓ * ℓ.2.1)
    obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb (walls 𝒜 (𝒜 \ C))
      (fun m => sgnC C m * evalLin m d0) (fun m => sgnC C m * evalLin m neg_nℓ) hd0_W2
    let d1 : ℝ × ℝ := (d0.1 + ε * neg_nℓ.1, d0.2 + ε * neg_nℓ.2)
    have hd1_W2 : ∀ m ∈ walls 𝒜 (𝒜 \ C), 0 < sgnC (𝒜 \ C) m * evalLin m (-d1.1, -d1.2) := by
      intro m hmW2
      have hmA : m ∈ 𝒜 := (𝒬                    _ _) hmW2
      have hsgn : sgnC (𝒜 \ C) m = -sgnC C m := by by_cases h : m ∈ C <;> simp [sgnC, h, hmA]
      have hev : evalLin m (-d1.1, -d1.2) = -(evalLin m d0 + ε * evalLin m neg_nℓ) := by
        simp only [evalLin, d1]; ring
      rw [hsgn, hev]; linarith [hpert m hmW2]
    have hdom := hcone_dom (𝒜 \ C) hCneg_ch (-d1.1, -d1.2) hd1_W2 ℓ hℓA
    have hsgn : sgnC (𝒜 \ C) ℓ = -sgnC C ℓ := by by_cases h : ℓ ∈ C <;> simp [sgnC, h, hℓA]
    have hev : evalLin ℓ (-d1.1, -d1.2) = -(ε * evalLin ℓ neg_nℓ) := by
      simp only [evalLin, d1, d0]; ring
    rw [hsgn, hev] at hdom
    have hnorm := norm_sq_pos (hnz ℓ hℓA)
    have hsgn2 : sgnC C ℓ * sgnC C ℓ = 1 := by by_cases h : ℓ ∈ C <;> simp [sgnC, h]
    have hcalc : -sgnC C ℓ * -(ε * evalLin ℓ neg_nℓ) = -ε * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2) := by
      simp only [evalLin, neg_nℓ]; linear_combination (-ε * (ℓ.1 ^ 2 + ℓ.2.1 ^ 2)) * hsgn2
    rw [hcalc] at hdom
    nlinarith
  have hW_eq : walls 𝒜 (𝒜 \ C) = {ℓ1, ℓ2} := by
    rw [← hW1eq]
    exact (𝓍                              hWsub (by omega)).symm
  -- Step 2: Let v = interL ℓ1 ℓ2! Show evalL m v = 0 for EVERY m ∈ 𝒜, contradicting hnc!
  have hc12 := hnp ℓ1 hℓ1A ℓ2 hℓ2A hne12
  set v : ℝ × ℝ := interL ℓ1 ℓ2
  have hv1 : evalL ℓ1 v = 0 := evalL_interL_left hc12
  have hv2 : evalL ℓ2 v = 0 := evalL_interL_right hc12
  apply hnc
  refine ⟨v, fun m hmA => ?_⟩
  -- For every ε > 0, v + ε • dC ∈ R(C) and v - ε • dC ∈ R(𝒜 \ C)!
  have hge : 0 ≤ sgnC C m * evalL m v := by
    by_contra hneg
    have hlt' : sgnC C m * evalL m v < 0 := not_le.mp hneg
    let ε : ℝ := if 0 < sgnC C m * evalLin m dC
        then -(sgnC C m * evalL m v) / (2 * (sgnC C m * evalLin m dC)) else 1
    have hε : 0 < ε := by
      dsimp only [ε]; split_ifs with hp
      · exact div_pos (by linarith) (by linarith)
      · exact one_pos
    have hreg := inReg_of_walls 𝒜 C hnz hnp hCch (v.1 + ε * dC.1, v.2 + ε * dC.2) (fun ℓ hℓ => by
      rw [hW1eq] at hℓ; simp only [𝒩                , 𝒲                   ] at hℓ
      rcases hℓ with hℓ1 | hℓ2
      · rw [hℓ1, evalL_add_smul, hv1, zero_add]; have h1 := hdC ℓ1 hℓ1A; nlinarith
      · rw [hℓ2, evalL_add_smul, hv2, zero_add]; have h2 := hdC ℓ2 hℓ2A; nlinarith)
    have hpos := hreg m hmA
    rw [evalL_add_smul] at hpos
    dsimp only [ε] at hpos
    split_ifs at hpos with hp
    · have hcalc : sgnC C m * (evalL m v + -(sgnC C m * evalL m v) / (2 * (sgnC C m * evalLin m dC)) * evalLin m dC) =
          (sgnC C m * evalL m v) / 2 := by
        have hstep : -(sgnC C m * evalL m v) / (2 * (sgnC C m * evalLin m dC)) * (sgnC C m * evalLin m dC) =
            -(sgnC C m * evalL m v) / 2 := by
          rw [← div_div, div_mul_cancel₀ _ (ne_of_gt hp)]
        linarith
      rw [hcalc] at hpos; linarith
    · nlinarith
  have hle : sgnC C m * evalL m v ≤ 0 := by
    by_contra hpos'
    have hgt' : 0 < sgnC C m * evalL m v := not_le.mp hpos'
    have hlin_pos : 0 < sgnC C m * evalLin m dC := hdC m hmA
    let ε : ℝ := (sgnC C m * evalL m v) / (2 * (sgnC C m * evalLin m dC))
    have hε : 0 < ε := div_pos hgt' (by linarith)
    have hreg := inReg_of_walls 𝒜 (𝒜 \ C) hnz hnp hCneg_ch (v.1 + ε * (-dC.1), v.2 + ε * (-dC.2)) (fun ℓ hℓ => by
      rw [hW_eq] at hℓ; simp only [𝒩                , 𝒲                   ] at hℓ
      rcases hℓ with hℓ1 | hℓ2
      · rw [hℓ1]
        have hsgn : sgnC (𝒜 \ C) ℓ1 = -sgnC C ℓ1 := by by_cases h : ℓ1 ∈ C <;> simp [sgnC, h, hℓ1A]
        rw [hsgn, evalL_add_smul, hv1, zero_add]
        have hev : evalLin ℓ1 (-dC.1, -dC.2) = -evalLin ℓ1 dC := by simp only [evalLin]; ring
        rw [hev]; have h1 := hdC ℓ1 hℓ1A; nlinarith
      · rw [hℓ2]
        have hsgn : sgnC (𝒜 \ C) ℓ2 = -sgnC C ℓ2 := by by_cases h : ℓ2 ∈ C <;> simp [sgnC, h, hℓ2A]
        rw [hsgn, evalL_add_smul, hv2, zero_add]
        have hev : evalLin ℓ2 (-dC.1, -dC.2) = -evalLin ℓ2 dC := by simp only [evalLin]; ring
        rw [hev]; have h2 := hdC ℓ2 hℓ2A; nlinarith)
    have hpos := hreg m hmA
    have hsgn : sgnC (𝒜 \ C) m = -sgnC C m := by by_cases h : m ∈ C <;> simp [sgnC, h, hmA]
    have hev : evalLin m (-dC.1, -dC.2) = -evalLin m dC := by simp only [evalLin]; ring
    rw [hsgn, evalL_add_smul, hev] at hpos
    have hstep : ε * (sgnC C m * evalLin m dC) = (sgnC C m * evalL m v) / 2 := by
      dsimp only [ε]; rw [← div_div, div_mul_cancel₀ _ (ne_of_gt hlin_pos)]
    have hcalc : -sgnC C m * (evalL m v + ε * -evalLin m dC) = -(sgnC C m * evalL m v) / 2 := by
      linarith
    rw [hcalc] at hpos; linarith
  have hzero : sgnC C m * evalL m v = 0 := le_antisymm hle hge
  rcases mul_eq_zero.mp hzero with hs | he
  · by_cases h : m ∈ C <;> simp [sgnC, h] at hs
  · exact he

-- =========================================================================
-- Melchior's Inequality for Arrangements and Point Sets
-- =========================================================================

theorem melchior_arrangement (𝒜 : Finset Line)
    (hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0)
    (hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0)
    (hnc : ¬ ∃ v : ℝ × ℝ, ∀ m ∈ 𝒜, evalL m v = 0)
    (hcard2 : 2 ≤ 𝒜.card) :
    3 + ∑ v ∈ verts 𝒜, mult 𝒜 v ≤ 3 * (verts 𝒜).card := by
  have hsum_w := sum_walls_eq 𝒜 hnz hnp
  have hch_card := card_chambers_eq 𝒜 hnz hnp
  have hasymp_card := card_asymp_eq 𝒜 (𝓏.mp               (by omega)) hnz hnp
  have hasymp_sub := asymp_subset_chambers 𝒜
  -- Split ∑_{C ∈ chambers 𝒜} walls into asymp 𝒜 and chambers 𝒜 \ asymp 𝒜
  have hsplit : ∑ C ∈ chambers 𝒜, (walls 𝒜 C).card =
      (∑ C ∈ asymp 𝒜, (walls 𝒜 C).card) + (∑ C ∈ chambers 𝒜 \ asymp 𝒜, (walls 𝒜 C).card) := by
    rw [← 𝓥                𝔘                    , 𝔅                            hasymp_sub]
  -- Lower bound on bounded chambers: ≥ 3 * (|chambers 𝒜| - |asymp 𝒜|)
  have hbd_le : 3 * ((chambers 𝒜).card - (asymp 𝒜).card) ≤ ∑ C ∈ chambers 𝒜 \ asymp 𝒜, (walls 𝒜 C).card := by
    calc 3 * ((chambers 𝒜).card - (asymp 𝒜).card)
        = 3 * (chambers 𝒜 \ asymp 𝒜).card := by rw [𝔚                , 𝔑.mpr                    hasymp_sub]
      _ = ∑ _C ∈ chambers 𝒜 \ asymp 𝒜, 3 := by rw [𝓂               , smul_eq_mul]; ring
      _ ≤ ∑ C ∈ chambers 𝒜 \ asymp 𝒜, (walls 𝒜 C).card := by
          apply 𝓶                
          intro C hC
          exact three_le_walls_of_not_asymp 𝒜 C hnz hnp (𝓹.mp                hC).1 (𝓹.mp                hC).2
  -- Lower bound on asymptotic chambers: 2 * ∑_{C ∈ asymp 𝒜} walls ≥ 5 * |asymp 𝒜| = 10 * |𝒜|!
  have hasymp_le : 5 * 𝒜.card ≤ ∑ C ∈ asymp 𝒜, (walls 𝒜 C).card := by
    have hinv : ∑ C ∈ asymp 𝒜, (walls 𝒜 (𝒜 \ C)).card = ∑ C ∈ asymp 𝒜, (walls 𝒜 C).card := by
      refine 𝔈              (fun C _ => 𝒜 \ C) ?_ ?_ ?_ ?_
      · intro C hC
        obtain ⟨d, hd⟩ := (𝒞.mp                 hC).2
        refine 𝒞.mpr                 ⟨𝒥.mpr                   𝓙                  , (-d.1, -d.2), fun ℓ hℓ => ?_⟩
        have hsgn : sgnC (𝒜 \ C) ℓ = -sgnC C ℓ := by by_cases h : ℓ ∈ C <;> simp [sgnC, h, hℓ]
        have hev : evalLin ℓ (-d.1, -d.2) = -evalLin ℓ d := by simp only [evalLin]; ring
        rw [hsgn, hev]; linarith [hd ℓ hℓ]
      · intro C1 hC1 C2 hC2 heq
        have h1 := 𝒥.mp                   (𝒞.mp                 hC1).1
        have h2 := 𝒥.mp                   (𝒞.mp                 hC2).1
        rw [← 𝓗                          h1, ← 𝓗                          h2, heq]
      · intro C hC
        have hsub := 𝒥.mp                   (𝒞.mp                 hC).1
        obtain ⟨d, hd⟩ := (𝒞.mp                 hC).2
        refine ⟨𝒜 \ C, 𝒞.mpr                 ⟨𝒥.mpr                   𝓙                  , (-d.1, -d.2), fun ℓ hℓ => ?_⟩,
          𝓗                          hsub⟩
        have hsgn : sgnC (𝒜 \ C) ℓ = -sgnC C ℓ := by by_cases h : ℓ ∈ C <;> simp [sgnC, h, hℓ]
        have hev : evalLin ℓ (-d.1, -d.2) = -evalLin ℓ d := by simp only [evalLin]; ring
        rw [hsgn, hev]; linarith [hd ℓ hℓ]
      · intro _ _; rfl
    have h2sum : 5 * (asymp 𝒜).card ≤ 2 * ∑ C ∈ asymp 𝒜, (walls 𝒜 C).card := by
      calc 5 * (asymp 𝒜).card = ∑ _C ∈ asymp 𝒜, 5 := by rw [𝓂               , smul_eq_mul]; ring
        _ ≤ ∑ C ∈ asymp 𝒜, ((walls 𝒜 C).card + (walls 𝒜 (𝒜 \ C)).card) :=
            𝓶                 (fun C hC => five_le_walls_add_compl 𝒜 C hnz hnp hnc hcard2 hC)
        _ = (∑ C ∈ asymp 𝒜, (walls 𝒜 C).card) + (∑ C ∈ asymp 𝒜, (walls 𝒜 (𝒜 \ C)).card) :=
            𝓋                     
        _ = 2 * ∑ C ∈ asymp 𝒜, (walls 𝒜 C).card := by rw [hinv]; ring
    rw [hasymp_card] at h2sum
    omega
  -- Also ∑_{v ∈ verts 𝒜} (mult 𝒜 v - 1) + (verts 𝒜).card = ∑_{v ∈ verts 𝒜} mult 𝒜 v (since every v ∈ verts 𝒜 has mult ≥ 2)
  have hv_sum : (∑ v ∈ verts 𝒜, (mult 𝒜 v - 1)) + (verts 𝒜).card = ∑ v ∈ verts 𝒜, mult 𝒜 v := by
    have h1 : ∀ v ∈ verts 𝒜, 1 ≤ mult 𝒜 v := by
      intro v hv
      obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := 𝒢.mp                hv
      have hm' := 𝒱.mp                  hm
      exact 𝓏.mpr               ⟨m1, 𝒞.mpr                 ⟨hm'.1, evalL_interL_left (hnp m1 hm'.1 m2 hm'.2.1 hm'.2.2)⟩⟩
    calc (∑ v ∈ verts 𝒜, (mult 𝒜 v - 1)) + (verts 𝒜).card
        = ∑ v ∈ verts 𝒜, ((mult 𝒜 v - 1) + 1) := by rw [𝓋                     , 𝓂               , smul_eq_mul, mul_one]
      _ = ∑ v ∈ verts 𝒜, mult 𝒜 v := 𝒾                rfl (fun v hv => Nat.sub_add_cancel (h1 v hv))
  have hasymp_le_ch : (asymp 𝒜).card ≤ (chambers 𝒜).card := 𝓓                   hasymp_sub
  omega

-- Finally, deduce Melchior's inequality `3 + t₄(S) ≤ t₂(S)` for five-free non-collinear `S : Finset ℝ²`!
theorem solution_aux : OMA.R_Erdos101_erdos_101_R22.H1 := by
  intro S hnoncol hfive
  have hS3 : 3 ≤ S.card := by
    by_contra hlt
    apply hnoncol
    have hle2 : S.card ≤ 2 := by omega
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
    · rw [𝓜.mp                   h0, 𝔙               ]; exact collinear_empty ℝ ℝ²
    · obtain ⟨p, rfl⟩ := 𝓢.mp                  h1; simp [collinear_singleton]
    · obtain ⟨p, q, _, rfl⟩ := 𝓠.mp                  h2; simp [collinear_pair]
  obtain ⟨t, hnz_t, hnp_t⟩ := exists_good_dual_param S
  set 𝒜 : Finset Line := S.image (dualLine t)
  have hinj_dual : 𝔀         (dualLine t) (S : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hne
    have hc := hnp_t p hp q hq hne
    rw [heq] at hc
    exact hc (by simp only [crossL]; ring)
  have h𝒜_card : 𝒜.card = S.card := 𝓫                          hinj_dual
  have hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0 := by
    intro m hm; obtain ⟨p, hp, rfl⟩ := 𝒢.mp                hm; exact hnz_t p hp
  have hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0 := by
    intro m1 hm1 m2 hm2 hne
    obtain ⟨p, hp, rfl⟩ := 𝒢.mp                hm1
    obtain ⟨q, hq, rfl⟩ := 𝒢.mp                hm2
    exact hnp_t p hp q hq (fun h => hne (by rw [h]))
  have hnc : ¬ ∃ v : ℝ × ℝ, ∀ m ∈ 𝒜, evalL m v = 0 := by
    rintro ⟨v, hv⟩
    apply hnoncol
    obtain ⟨p, hp, q, hq, hpq⟩ := 𝓵.mp                  (by omega : 1 < S.card)
    have hv_eq : v = interL (dualLine t p) (dualLine t q) :=
      eq_interL_of_evalL_zero (hnp_t p hp q hq hpq)
        (hv _ (𝓁                       _ hp)) (hv _ (𝓁                       _ hq))
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q - p, fun r hr => ?_⟩
    have hrS : r ∈ S := 𝒽.mp              hr
    have h0 : evalL (dualLine t r) (interL (dualLine t p) (dualLine t q)) = 0 :=
      hv_eq ▸ hv _ (𝓁                       _ hrS)
    rw [evalL_interL_dualLine t p q r (hnp_t p hp q hq hpq), div_eq_zero_iff] at h0
    have hdet : (p 0 * q 1 - p 1 * q 0) + (q 0 * r 1 - q 1 * r 0) + (r 0 * p 1 - r 1 * p 0) = 0 :=
      h0.resolve_right (hnp_t p hp q hq hpq)
    have hrL : r ∈ line[ℝ, p, q] := (mem_line_iff_det_zero hpq).mpr hdet
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrL
    refine ⟨s, ?_⟩
    rw [← hs, AffineMap.lineMap_apply_module]
    ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hmel := melchior_arrangement 𝒜 hnz hnp hnc (by rw [h𝒜_card]; omega)
  let Sv : (ℝ × ℝ) → Finset ℝ² := fun v => S.filter (fun r => evalL (dualLine t r) v = 0)
  let lineOfV : (ℝ × ℝ) → AffineSubspace ℝ ℝ² := fun v => affineSpan ℝ (Sv v : Set ℝ²)
  have hmult_eq_Sv : ∀ v : ℝ × ℝ, mult 𝒜 v = (Sv v).card := by
    intro v
    symm
    refine 𝓅               (fun r _ => dualLine t r) ?_ ?_ ?_
    · intro r hr
      exact 𝒞.mpr                 ⟨𝓁                       _ (𝒞.mp                 hr).1, (𝒞.mp                 hr).2⟩
    · intro r1 hr1 r2 hr2 heq
      exact hinj_dual (𝒞.mp                 hr1).1 (𝒞.mp                 hr2).1 heq
    · intro m hm
      obtain ⟨r, hrS, rfl⟩ := 𝒢.mp                (𝒞.mp                 hm).1
      exact ⟨r, 𝒞.mpr                 ⟨hrS, (𝒞.mp                 hm).2⟩, rfl⟩
  have hSv_inter : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      Sv (interL (dualLine t p) (dualLine t q)) = S.filter (fun r => r ∈ line[ℝ, p, q]) := by
    intro p hp q hq hpq
    ext r
    simp only [Sv, 𝒞                ]
    constructor
    · rintro ⟨hrS, hev⟩
      refine ⟨hrS, (mem_line_iff_det_zero hpq).mpr ?_⟩
      rw [evalL_interL_dualLine t p q r (hnp_t p hp q hq hpq), div_eq_zero_iff] at hev
      exact hev.resolve_right (hnp_t p hp q hq hpq)
    · rintro ⟨hrS, hrL⟩
      refine ⟨hrS, ?_⟩
      rw [evalL_interL_dualLine t p q r (hnp_t p hp q hq hpq), (mem_line_iff_det_zero hpq).mp hrL, zero_div]
  have hlineOfV_inter : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      lineOfV (interL (dualLine t p) (dualLine t q)) = line[ℝ, p, q] := by
    intro p hp q hq hpq
    simp only [lineOfV, hSv_inter p hp q hq hpq]
    apply le_antisymm
    · exact affineSpan_le.mpr (fun r hr => (𝒞.mp                 (𝒽.mp              hr)).2)
    · refine affineSpan_le.mpr (Set.pair_subset ?_ ?_)
      · exact subset_affineSpan ℝ _ (𝒽.mpr              (𝒞.mpr                 ⟨hp, left_mem_affineSpan_pair ℝ p q⟩))
      · exact subset_affineSpan ℝ _ (𝒽.mpr              (𝒞.mpr                 ⟨hq, right_mem_affineSpan_pair ℝ p q⟩))
  -- Every vertex v ∈ verts 𝒜 has 2 ≤ mult 𝒜 v ≤ 4
  have hmult_bounds : ∀ v ∈ verts 𝒜, 2 ≤ mult 𝒜 v ∧ mult 𝒜 v ≤ 4 := by
    intro v hv
    obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := 𝒢.mp                hv
    have hm' := 𝒱.mp                  hm
    obtain ⟨p, hp, rfl⟩ := 𝒢.mp                hm'.1
    obtain ⟨q, hq, rfl⟩ := 𝒢.mp                hm'.2.1
    have hpq : p ≠ q := fun h => hm'.2.2 (by rw [h])
    rw [hmult_eq_Sv, hSv_inter p hp q hq hpq]
    constructor
    · have hsub2 : ({p, q} : Finset ℝ²) ⊆ S.filter (fun r => r ∈ line[ℝ, p, q]) := by
        intro r hr; simp only [𝒩                , 𝒲                   ] at hr
        rcases hr with hr1 | hr2
        · rw [hr1]; exact 𝒞.mpr                 ⟨hp, left_mem_affineSpan_pair ℝ p q⟩
        · rw [hr2]; exact 𝒞.mpr                 ⟨hq, right_mem_affineSpan_pair ℝ p q⟩
      have h2 := 𝓓                   hsub2
      rw [𝓘                hpq] at h2
      exact h2
    · by_contra hgt
      have hge5 : 5 ≤ (S.filter (fun r => r ∈ line[ℝ, p, q])).card := by omega
      obtain ⟨T5, hT5sub, hT5card⟩ := 𝔓                            hge5
      have hT5S : (T5 : Set ℝ²) ⊆ (S : Set ℝ²) := fun r hr => 𝒽.mpr              (𝒞.mp                 (hT5sub hr)).1
      have hT5col : Collinear ℝ (T5 : Set ℝ²) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨p, q - p, fun r hr => ?_⟩
        have hrL := (𝒞.mp                 (hT5sub (𝒽.mp              hr))).2
        obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrL
        refine ⟨s, ?_⟩
        rw [← hs, AffineMap.lineMap_apply_module]
        ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      exact hfive (T5 : Set ℝ²) hT5S T5.finite_toSet (by rw [𝓑                   , hT5card]) hT5col
  -- For any k, ((verts 𝒜).filter (fun v => mult 𝒜 v = k)).card = (linesWithPointsFor k (S : Set ℝ²)).ncard
  have hncard_eq : ∀ k : ℕ, 2 ≤ k →
      ((verts 𝒜).filter (fun v => mult 𝒜 v = k)).card = (linesWithPointsFor k (S : Set ℝ²)).ncard := by
    intro k hk
    set Vk := (verts 𝒜).filter (fun v => mult 𝒜 v = k)
    have himg : ((Vk.image lineOfV : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
        linesWithPointsFor k (S : Set ℝ²) := by
      ext L
      rw [𝒽             , 𝒢               ]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hvV := (𝒞.mp                 hv).1
        have hvm := (𝒞.mp                 hv).2
        obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := 𝒢.mp                hvV
        have hm' := 𝒱.mp                  hm
        obtain ⟨p, hp, rfl⟩ := 𝒢.mp                hm'.1
        obtain ⟨q, hq, rfl⟩ := 𝒢.mp                hm'.2.1
        have hpq : p ≠ q := fun h => hm'.2.2 (by rw [h])
        rw [hlineOfV_inter p hp q hq hpq]
        refine ⟨⟨p, 𝒽.mpr              hp, q, 𝒽.mpr              hq, hpq, rfl⟩, ?_⟩
        have hset_eq : (line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²) = ((S.filter (fun r => r ∈ line[ℝ, p, q]) : Finset ℝ²) : Set ℝ²) := by
          ext r; simp only [𝓼                , SetLike.mem_coe, 𝒞                ]; tauto
        rw [hset_eq, 𝓑                   , ← hSv_inter p hp q hq hpq, ← hmult_eq_Sv, hvm]
      · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hncard⟩
        have hpS : p ∈ S := 𝒽.mp              hp
        have hqS : q ∈ S := 𝒽.mp              hq
        set v := interL (dualLine t p) (dualLine t q)
        have hne_dual : dualLine t p ≠ dualLine t q := fun h => hpq (hinj_dual hpS hqS h)
        have hvV : v ∈ verts 𝒜 := 𝒢.mpr               
          ⟨(dualLine t p, dualLine t q), 𝒱.mpr                 
            ⟨𝓁                       _ hpS, 𝓁                       _ hqS, hne_dual⟩, rfl⟩
        have hvm : mult 𝒜 v = k := by
          rw [hmult_eq_Sv, hSv_inter p hpS q hqS hpq]
          have hset_eq : (line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²) = ((S.filter (fun r => r ∈ line[ℝ, p, q]) : Finset ℝ²) : Set ℝ²) := by
            ext r; simp only [𝓼                , SetLike.mem_coe, 𝒞                ]; tauto
          rw [hset_eq, 𝓑                   ] at hncard
          exact hncard
        exact ⟨v, 𝒞.mpr                 ⟨hvV, hvm⟩, hlineOfV_inter p hpS q hqS hpq⟩
    have hinj_L : 𝔀         lineOfV (Vk : Set (ℝ × ℝ)) := by
      intro v1 hv1 v2 hv2 heq
      have hv1V := (𝒞.mp                 hv1).1
      have hv2V := (𝒞.mp                 hv2).1
      obtain ⟨⟨m1, m2⟩, hm1, rfl⟩ := 𝒢.mp                hv1V
      have hm1' := 𝒱.mp                  hm1
      obtain ⟨p1, hp1, rfl⟩ := 𝒢.mp                hm1'.1
      obtain ⟨q1, hq1, rfl⟩ := 𝒢.mp                hm1'.2.1
      have hpq1 : p1 ≠ q1 := fun h => hm1'.2.2 (by rw [h])
      obtain ⟨⟨n1, n2⟩, hm2, rfl⟩ := 𝒢.mp                hv2V
      have hm2' := 𝒱.mp                  hm2
      obtain ⟨p2, hp2, rfl⟩ := 𝒢.mp                hm2'.1
      obtain ⟨q2, hq2, rfl⟩ := 𝒢.mp                hm2'.2.1
      have hpq2 : p2 ≠ q2 := fun h => hm2'.2.2 (by rw [h])
      rw [hlineOfV_inter p1 hp1 q1 hq1 hpq1, hlineOfV_inter p2 hp2 q2 hq2 hpq2] at heq
      have hp1_in : p1 ∈ line[ℝ, p2, q2] := heq ▸ left_mem_affineSpan_pair ℝ p1 q1
      have hq1_in : q1 ∈ line[ℝ, p2, q2] := heq ▸ right_mem_affineSpan_pair ℝ p1 q1
      have h1 : evalL (dualLine t p1) (interL (dualLine t p2) (dualLine t q2)) = 0 := by
        rw [evalL_interL_dualLine t p2 q2 p1 (hnp_t p2 hp2 q2 hq2 hpq2), (mem_line_iff_det_zero hpq2).mp hp1_in, zero_div]
      have h2 : evalL (dualLine t q1) (interL (dualLine t p2) (dualLine t q2)) = 0 := by
        rw [evalL_interL_dualLine t p2 q2 q1 (hnp_t p2 hp2 q2 hq2 hpq2), (mem_line_iff_det_zero hpq2).mp hq1_in, zero_div]
      exact (eq_interL_of_evalL_zero (hnp_t p1 hp1 q1 hq1 hpq1) h1 h2).symm
    rw [← himg, 𝓑                   , 𝓫                          hinj_L]
  -- Partition verts 𝒜 into mult = 2, 3, 4
  set V2 := (verts 𝒜).filter (fun v => mult 𝒜 v = 2)
  set V3 := (verts 𝒜).filter (fun v => mult 𝒜 v = 3)
  set V4 := (verts 𝒜).filter (fun v => mult 𝒜 v = 4)
  have hpart_card : (verts 𝒜).card = V2.card + V3.card + V4.card := by
    have hd23 : Disjoint V2 V3 := by rw [𝒻                     ]; intro _ _ h1 h2; omega
    have hd234 : Disjoint (V2 ∪ V3) V4 := by
      rw [𝓴                   ]; intro v hv1 hv2
      have h4 := (𝒞.mp                 hv2).2
      rcases 𝒴.mp                hv1 with h2 | h3
      · have := (𝒞.mp                 h2).2; omega
      · have := (𝒞.mp                 h3).2; omega
    have hunion : (V2 ∪ V3) ∪ V4 = verts 𝒜 := by
      ext v
      simp only [V2, V3, V4, 𝒴               , 𝒞                ]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv
        have hb := hmult_bounds v hv
        have hcases : mult 𝒜 v = 2 ∨ mult 𝒜 v = 3 ∨ mult 𝒜 v = 4 := by omega
        rcases hcases with h | h | h
        · left; left; exact ⟨hv, h⟩
        · left; right; exact ⟨hv, h⟩
        · right; exact ⟨hv, h⟩
    rw [← hunion, 𝒵                             hd234, 𝒵                             hd23]
  have hpart_sum : ∑ v ∈ verts 𝒜, mult 𝒜 v = 2 * V2.card + 3 * V3.card + 4 * V4.card := by
    have hd23 : Disjoint V2 V3 := by rw [𝒻                     ]; intro _ _ h1 h2; omega
    have hd234 : Disjoint (V2 ∪ V3) V4 := by
      rw [𝓴                   ]; intro v hv1 hv2
      have h4 := (𝒞.mp                 hv2).2
      rcases 𝒴.mp                hv1 with h2 | h3
      · have := (𝒞.mp                 h2).2; omega
      · have := (𝒞.mp                 h3).2; omega
    have hunion : (V2 ∪ V3) ∪ V4 = verts 𝒜 := by
      ext v
      simp only [V2, V3, V4, 𝒴               , 𝒞                ]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv
        have hb := hmult_bounds v hv
        have hcases : mult 𝒜 v = 2 ∨ mult 𝒜 v = 3 ∨ mult 𝒜 v = 4 := by omega
        rcases hcases with h | h | h
        · left; left; exact ⟨hv, h⟩
        · left; right; exact ⟨hv, h⟩
        · right; exact ⟨hv, h⟩
    rw [← hunion, 𝓥                hd234, 𝓥                hd23]
    have s2 : ∑ v ∈ V2, mult 𝒜 v = 2 * V2.card := by
      rw [𝒾                rfl (fun v hv => (𝒞.mp                 hv).2), 𝓂               , smul_eq_mul]; ring
    have s3 : ∑ v ∈ V3, mult 𝒜 v = 3 * V3.card := by
      rw [𝒾                rfl (fun v hv => (𝒞.mp                 hv).2), 𝓂               , smul_eq_mul]; ring
    have s4 : ∑ v ∈ V4, mult 𝒜 v = 4 * V4.card := by
      rw [𝒾                rfl (fun v hv => (𝒞.mp                 hv).2), 𝓂               , smul_eq_mul]; ring
    rw [s2, s3, s4]
  rw [← hncard_eq 4 (by norm_num), ← hncard_eq 2 (by norm_num)]
  change 3 + V4.card ≤ V2.card
  omega

end

end OMA.P_Erdos101_erdos_101_R22_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22.H1 :=
  OMA.P_Erdos101_erdos_101_R22_H1.solution_aux
