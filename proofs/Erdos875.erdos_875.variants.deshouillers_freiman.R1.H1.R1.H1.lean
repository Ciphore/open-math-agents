import OMAReductions.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1
import Mathlib
open Finset renaming powersetCard → 𝒜,range → 𝒞,mem_filter → 𝒢,image → 𝒥,mem_image → 𝒦,filter → 𝒩,mem_range → 𝒯,card_le_card → 𝒰,card_union_of_disjoint → 𝒱,mem_sdiff → 𝒲,mem_powersetCard → 𝒳,exists_subset_card_eq → 𝒴,Ico → 𝒶,card_insert_of_notMem → 𝒷,disjoint_left → 𝒸,card_image_of_injOn → 𝒹,sum_le_sum → 𝒻,union_subset → 𝒽,card_union_le → 𝒾,mem_coe → 𝓀,mem_union → 𝓁,mem_insert → 𝓂,card_range → 𝓃,card_erase_of_mem → 𝓆,mem_product → 𝓇,filter_subset → 𝓈,mem_of_mem_erase → 𝓉,mem_Ico → 𝓊,card_pos → 𝓌,image_subset_image → 𝓍,sum_union → 𝓎,card_image_of_injective → 𝓏,coe_subset → 𝓐,sum_add_distrib → 𝓑,sum_const → 𝓒,mem_inter → 𝓓,mem_erase → 𝓔,card_sdiff_add_card_eq_card → 𝓖,biUnion_subset → 𝓗,card_image_le → 𝓘,card_le_card_of_injOn → 𝓛,mem_union_left → 𝓜,mem_image_of_mem → 𝓠,sum_insert → 𝓢,mem_union_right → 𝓥,card_sdiff_add_card_inter → 𝓦,Ico_subset_Ico → 𝓧,sum_singleton → 𝓨,single_le_sum → 𝓩,add_sum_erase → 𝓪,sdiff_subset → 𝓫,card_biUnion → 𝓬,mul_sum → 𝓭,mem_Icc → 𝓮,add_mem_add → 𝓯,sum_le_card_nsmul → 𝓱,min'_mem → 𝓴,sum_range_succ → 𝓶,min'_le → 𝓹,sum_range_add → 𝓺,mem_singleton → 𝓻,card_product → 𝓼,Icc → 𝔀,sum_congr → 𝔄,card_le_mul_card_image → 𝔈,sum_pair → 𝔉,powersetCard_nonempty → 𝔊,card_sdiff_of_subset → 𝔍,sdiff_subset_sdiff → 𝔐,nonempty_range_iff → 𝔑,card_nsmul_le_sum → 𝔓,induction_on_max → 𝔔,exists_min_image → 𝔖,mem_insert_self → 𝔘,sum_erase_add → 𝔞,insert_erase → 𝔤,erase_subset → 𝔥,empty_subset → 𝔦,card_eq_zero → 𝔧,mem_biUnion → 𝔪,card_eq_one → 𝔫,card_empty → 𝔭,sum_sdiff → 𝔯,sum_image → 𝔰,sum_empty → 𝔱,card_pair → 𝔲,mem_add → 𝔹,union_subset_union → 𝕗,union_assoc → 𝕘,sum_sub_distrib → 𝕙,sum_range_succ' → 𝕚,sum_nat_mod → 𝕛,sum_lt_sum_of_nonempty → 𝕜,sum_filter → 𝕝,sum_Ico_eq_sum_range → 𝕞,sum_Ico_eq_sub → 𝕟,subset_insert → 𝕠,subset_image_iff → 𝕡,singleton_subset_iff → 𝕢,singleton_inj → 𝕣,sdiff_inter_self_left → 𝕤,sdiff_eq_empty_iff_subset → 𝕥,range_orderEmbOfFin → 𝕦,range_eq_Ico → 𝕧,range_add_one → 𝕨,pred_card_le_card_erase → 𝕩,powersetCard_mono → 𝕪,powersetCard_eq_empty → 𝕫,orderEmbOfFin_mem → 𝕬,nonempty_iff_ne_empty → 𝕭,ne_of_mem_erase → 𝕮,mem_zero → 𝕯,mem_singleton_self → 𝕰,mem_insert_of_mem → 𝕱,max'_mem → 𝕲,le_max' → 𝕳,inter_subset_left → 𝕴,inter_comm → 𝕵,insert_subset_insert → 𝕶,image_insert → 𝕷,image_congr → 𝕸,gcd_eq_zero_iff → 𝕹,gcd_dvd → 𝕺,exists_max_image → 𝕻,eq_of_subset_of_card_le → 𝕼,dvd_sum → 𝕽,dvd_gcd → 𝕾,card_singleton → 𝕿,card_eq_two → 𝖀,card_eq_sum_card_fiberwise → 𝖁,card_biUnion_le_card_mul → 𝖂,card_biUnion_le → 𝖃
open Function renaming Injective → 𝔜
open Int renaming toNat_of_nonneg → 𝓚,gcdB → 𝓳,card_Icc → 𝔇,emod_add_mul_ediv → 𝔩,natCast_nonneg → 𝔵,emod_lt_of_pos → 𝔶,natCast_dvd → 𝕂,emod_nonneg → 𝕃,gcdA → 𝕔
open Nat renaming mul_le_mul_right → 𝒪,mul_le_mul_left → 𝒬,zero_le → 𝒿,mul_le_mul → 𝓅,mul_comm → 𝓋,add_le_add_right → 𝓙,exists_eq_add_of_le → 𝓣,succ_mul → 𝓰,le_mul_of_pos_right → 𝓵,card_Ico → 𝓷,dvd_of_mod_eq_zero → 𝓸,mul_add → 𝓽,mul_div_le → 𝓾,lt_mul_div_succ → 𝔁,div_mul_le_self → 𝔂,modEq_iff_dvd' → 𝔃,mul_zero → 𝔅,sub_mod_eq_zero_of_mod_eq → 𝔎,div_add_mod → 𝔏,mul_lt_mul_of_pos_right → 𝔒,le_of_mul_le_mul_left → 𝔗,strong_induction_on → 𝔙,gcd_pos_of_pos_left → 𝔚,add_sub_cancel_left → 𝔛,cast_sub → 𝔟,card_Icc → 𝔡,mod_eq_zero_of_dvd → 𝔢,le_mul_of_pos_left → 𝔣,le_div_iff_mul_le → 𝔨,mul_pos → 𝔬,pow_le_pow_left → 𝔮,eq_zero_or_pos → 𝔳,cast_injective → 𝔴,lt_trichotomy → 𝔷,gcd_dvd_right → 𝔸,le_induction → 𝔾,mul_mod_mod → 𝕀,le_add_left → 𝕁,add_le_add → 𝕄,mul_assoc → 𝕆,le_of_dvd → 𝕊,zero_mul → 𝕌,mul_succ → 𝕍,lt_or_ge → 𝕎,le_total → 𝕏,sub_mul → 𝕐,mod_mod → 𝕒,mod_lt → 𝕓
open Set renaming disjoint_left → 𝓲,InjOn → 𝓿


section
namespace OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ q : ℕ, 1 ≤ q ∧ ∃ B : Finset ℕ, B ⊆ A ∧ 10 ^ 6 * (A.card - B.card) ≤ A.card ∧
      (∀ a ∈ B, ∀ b ∈ B, a % q = b % q) ∧
      ∀ κ : ℕ, 1 ≤ κ → κ + q ≤ B.card → ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ B → T₂ ⊆ B →
        T₁.card = κ → T₂.card = κ + q → ∑ x ∈ T₁, x < ∑ x ∈ T₂, x

def H2 : Prop :=
  ∀ (B : Finset ℕ) (r : ℕ), r ≤ B.card →
    r * (B.card - r) + 1 ≤ ((B.powersetCard r).image (fun T => ∑ x ∈ T, x)).card

lemma enum (S : Finset ℕ) :
    ∃ e : ℕ → ℕ, (∀ i, i + 1 < S.card → e i < e (i + 1)) ∧ (∀ i, i < S.card → e i ∈ S) ∧
      (∀ z ∈ S, ∃ i, i < S.card ∧ e i = z) ∧
      (∀ i j, i < S.card → j < S.card → (e i < e j ↔ i < j)) ∧
      (∀ i, i < S.card → (S.filter (· < e i)).card = i) ∧
      (∀ i, i < S.card → (S.filter (e i < ·)).card = S.card - 1 - i) := by
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → ℕ, ∀ i (h : i < S.card), a i = S.orderEmbOfFin rfl ⟨i, h⟩ :=
    ⟨fun i => if h : i < S.card then (S.orderEmbOfFin rfl ⟨i, h⟩ : ℕ) else 0,
      fun i h => by simp [h]⟩
  have hlt : ∀ i j, i < S.card → j < S.card → (a i < a j ↔ i < j) := by
    intro i j hi hj
    rw [hadef i hi, hadef j hj]
    exact (S.orderEmbOfFin rfl).lt_iff_lt
  have hinj : ∀ i, i < S.card → ∀ j, j < S.card → a i = a j → i = j := by
    intro i hi j hj hij
    rcases 𝔷                 i j with h | h | h
    · have := (hlt i j hi hj).mpr h; omega
    · exact h
    · have := (hlt j i hj hi).mpr h; omega
  have hmem : ∀ i, i < S.card → a i ∈ S := by
    intro i hi
    rw [hadef i hi]
    exact 𝕬                        S rfl ⟨i, hi⟩
  have hsurj : ∀ z ∈ S, ∃ i, i < S.card ∧ a i = z := by
    intro z hz
    have hr : z ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [𝕦                         ]
      exact hz
    obtain ⟨⟨i, hi⟩, rfl⟩ := hr
    exact ⟨i, hi, hadef i hi⟩
  refine ⟨a, fun i hi => (hlt i (i + 1) (by omega) hi).mpr (Nat.lt_succ_self i), hmem, hsurj,
    hlt, ?_, ?_⟩
  · intro i0 hi0
    have hfx : S.filter (· < a i0) = (𝒞            i0).image a := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz1, hz2⟩ := 𝒢.mp                 hz
        obtain ⟨i, hi, rfl⟩ := hsurj z hz1
        exact 𝒦.mpr                ⟨i, 𝒯.mpr                ((hlt i i0 hi hi0).mp hz2), rfl⟩
      · intro hz
        obtain ⟨i, hi, rfl⟩ := 𝒦.mp                hz
        have hi' := 𝒯.mp                hi
        exact 𝒢.mpr                 ⟨hmem i (by omega), (hlt i i0 (by omega) hi0).mpr hi'⟩
    rw [hfx, 𝒹                          (fun i hi j hj hij =>
      hinj i (by have := 𝒯.mp                hi; omega) j
        (by have := 𝒯.mp                hj; omega) hij), 𝓃                ]
  · intro j0 hj0
    have hfy : S.filter (a j0 < ·) = (𝒶          (j0 + 1) S.card).image a := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz1, hz2⟩ := 𝒢.mp                 hz
        obtain ⟨i, hi, rfl⟩ := hsurj z hz1
        exact 𝒦.mpr                ⟨i, 𝓊.mpr              ⟨(hlt j0 i hj0 hi).mp hz2, hi⟩, rfl⟩
      · intro hz
        obtain ⟨i, hi, rfl⟩ := 𝒦.mp                hz
        have hi' := 𝓊.mp              hi
        exact 𝒢.mpr                 ⟨hmem i hi'.2, (hlt j0 i hj0 hi'.2).mpr (by omega)⟩
    rw [hfy, 𝒹                          (fun i hi j hj hij =>
      hinj i (𝓊.mp              hi).2 j (𝓊.mp              hj).2 hij), 𝓷           ]
    omega

lemma sum_mod {q β : ℕ} {T : Finset ℕ} (h : ∀ x ∈ T, x % q = β % q) :
    (∑ x ∈ T, x) % q = (T.card * β) % q := by
  rw [𝕛                 , 𝔄                rfl h, 𝓒               , smul_eq_mul, ← 𝕀              ,
    𝕒          ]
  rw [𝕀              ]

lemma sumq (m : ℕ) : ∀ t, t ≤ m →
    6 * ∑ s ∈ range t, (s + 1) * (m - (s + 1)) + t * (t + 1) * (2 * t + 1) =
      3 * m * (t * (t + 1)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have := ih (by omega)
    rw [𝓶                    ]
    obtain ⟨d, rfl⟩ : ∃ d, m = t + 1 + d := ⟨m - (t + 1), by omega⟩
    rw [show t + 1 + d - (t + 1) = d by omega]
    nlinarith

lemma class_count (hH2 : H2) {A B : Finset ℕ} {N q a b0 : ℕ}
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hBA : B ⊆ A) (hmod : ∀ x ∈ B, x % q = b0 % q) (ha : a ∈ A) (hab : a % q ≠ b0 % q) :
    2 * ∑ s ∈ range B.card, ((s + 1) * (B.card - (s + 1)) + 1) ≤ (B.card + 1) * N := by
  have haB : a ∉ B := fun h => hab (hmod a h)
  have no_eq : ∀ T T' : Finset ℕ, T ⊆ B → T' ⊆ B → 1 ≤ T.card → 1 ≤ T'.card →
      T.card ≠ T'.card → ∑ x ∈ T, x ≠ ∑ x ∈ T', x :=
    fun T T' hT hT' h1 h2 h3 => hadm T T' (hT.trans hBA) (hT'.trans hBA) h1 h2 h3
  have no_eq_a : ∀ T T' : Finset ℕ, T ⊆ B → T' ⊆ B → 1 ≤ T.card →
      ∑ x ∈ T, x ≠ ∑ x ∈ T', x + a := by
    intro T T' hT hT' h1 heq
    have haT' : a ∉ T' := fun h => haB (hT' h)
    by_cases hc : T.card = T'.card + 1
    · have e1 := sum_mod (T := T) (fun x hx => hmod x (hT hx))
      have e2 := sum_mod (T := T') (fun x hx => hmod x (hT' hx))
      have e3 : (T'.card * b0 + b0) % q = (T'.card * b0 + a) % q := by
        have : (∑ x ∈ T', x + a) % q = (T'.card * b0 + a) % q := Nat.ModEq.add_right a e2
        rw [← this, ← heq, e1, hc]
        ring_nf
      have e4 : b0 % q = a % q := Nat.ModEq.add_left_cancel' (T'.card * b0) e3
      exact hab e4.symm
    · refine hadm T (insert a T') (hT.trans hBA) ?_ h1 ?_ ?_ ?_
      · intro z hz
        rcases 𝓂.mp                 hz with rfl | hz
        · exact ha
        · exact hBA (hT' hz)
      · rw [𝒷                            haT']; omega
      · rw [𝒷                            haT']; exact hc
      · rw [𝓢                 haT', heq, Nat.add_comm]
  have hmemS : ∀ (s x : ℕ), x ∈ (B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x) →
      ∃ T : Finset ℕ, T ⊆ B ∧ T.card = s + 1 ∧ ∑ z ∈ T, z = x := by
    intro s x hx
    obtain ⟨T, hT, rfl⟩ := 𝒦.mp                hx
    obtain ⟨h1, h2⟩ := 𝒳.mp                       hT
    exact ⟨T, h1, h2, rfl⟩
  have hinja : 𝔜                  (fun x : ℕ => x + a) := fun x y h => by
    simp only at h; omega
  have hdin : ∀ s, Disjoint ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x))
      (((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x)).image (fun x => x + a)) := by
    intro s
    refine 𝒸.mpr                    fun x hx hx2 => ?_
    obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s x hx
    obtain ⟨y, hy, hy2⟩ := 𝒦.mp                hx2
    obtain ⟨T', hT'1, hT'2, rfl⟩ := hmemS s y hy
    exact no_eq_a T T' hT1 hT'1 (by omega) hy2.symm
  have hVcard : ∀ s, s < B.card → 2 * ((s + 1) * (B.card - (s + 1)) + 1) ≤
      ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x) ∪
        ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x)).image (fun x => x + a)).card := by
    intro s hs
    rw [𝒱                             (hdin s), 𝓏                              _ hinja]
    have := hH2 B (s + 1) (by omega)
    omega
  have hVsub : ∀ s ∈ range B.card,
      (B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x) ∪
        ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x)).image (fun x => x + a) ⊆
      𝔀          1 ((B.card + 1) * N) := by
    intro s hs x hx
    have hs' := 𝒯.mp                hs
    have hbound : ∀ T : Finset ℕ, T ⊆ B → T.card = s + 1 →
        1 ≤ ∑ z ∈ T, z ∧ ∑ z ∈ T, z ≤ B.card * N := by
      intro T hT hc
      obtain ⟨z0, hz0⟩ := 𝓌.mp               (show 0 < T.card by omega)
      refine ⟨(hA z0 (hBA (hT hz0))).1.trans
        (𝓩                    (f := fun z => z) (fun _ _ => 𝒿           _) hz0), ?_⟩
      calc ∑ z ∈ T, z ≤ ∑ _z ∈ T, N := 𝒻                 fun z hz => (hA z (hBA (hT hz))).2
        _ = T.card * N := by simp
        _ ≤ B.card * N := 𝒪                    N (by omega)
    rcases 𝓁.mp                hx with hx | hx
    · obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s x hx
      have := hbound T hT1 hT2
      exact 𝓮.mpr              ⟨this.1, by nlinarith [this.2]⟩
    · obtain ⟨y, hy, rfl⟩ := 𝒦.mp                hx
      obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s y hy
      have := hbound T hT1 hT2
      have haN := (hA a ha).2
      exact 𝓮.mpr              ⟨by omega, by nlinarith [this.2]⟩
  have hdisj : (range B.card : Set ℕ).PairwiseDisjoint (fun s =>
      (B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x) ∪
        ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x)).image (fun x => x + a)) := by
    intro s _ s' _ hss
    refine 𝒸.mpr                    fun x hx hx2 => ?_
    rcases 𝓁.mp                hx with hx | hx <;> rcases 𝓁.mp                hx2 with hx2 | hx2
    · obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s x hx
      obtain ⟨T', hT'1, hT'2, hT'3⟩ := hmemS s' _ hx2
      exact no_eq T' T hT'1 hT1 (by omega) (by omega) (by omega) hT'3
    · obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s x hx
      obtain ⟨y, hy, hy2⟩ := 𝒦.mp                hx2
      obtain ⟨T', hT'1, hT'2, rfl⟩ := hmemS s' y hy
      exact no_eq_a T T' hT1 hT'1 (by omega) hy2.symm
    · obtain ⟨y, hy, rfl⟩ := 𝒦.mp                hx
      obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s y hy
      obtain ⟨T', hT'1, hT'2, hT'3⟩ := hmemS s' _ hx2
      exact no_eq_a T' T hT'1 hT1 (by omega) hT'3
    · obtain ⟨y, hy, rfl⟩ := 𝒦.mp                hx
      obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s y hy
      obtain ⟨y', hy', hy2⟩ := 𝒦.mp                hx2
      obtain ⟨T', hT'1, hT'2, rfl⟩ := hmemS s' y' hy'
      exact no_eq T' T hT'1 hT1 (by omega) (by omega) (by omega) (hinja hy2)
  have hbi := 𝒰                   (𝓗.mpr                     hVsub)
  rw [𝓬                   hdisj, 𝔡           ] at hbi
  calc 2 * ∑ s ∈ range B.card, ((s + 1) * (B.card - (s + 1)) + 1)
      = ∑ s ∈ range B.card, 2 * ((s + 1) * (B.card - (s + 1)) + 1) := by rw [𝓭             ]
    _ ≤ _ := 𝒻                 fun s hs => hVcard s (𝒯.mp                hs)
    _ ≤ (B.card + 1) * N := by omega

lemma growq {n q : ℕ} {b : ℕ → ℕ} (hb : ∀ i, i + 1 < n → b i + q ≤ b (i + 1)) :
    ∀ i j, i ≤ j → j < n → b i + q * (j - i) ≤ b j := by
  intro i j hij
  induction j, hij using 𝔾                with
  | base => intro _; simp
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hb j hj
    have h3 : j + 1 - i = (j - i) + 1 := by omega
    rw [h3, 𝓽          , Nat.mul_one]
    omega

lemma sum_id : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.sum_id := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.sum_id

lemma alg2 (τ' κ' q θ c N Wd R k : ℕ) (hθ : θ ≤ 1) (hR : 2 * R + q = q * q)
    (hk : k = 2 * (τ' + 1 + κ') + q + θ + c)
    (h1 : κ' * (κ' + q + θ) + (τ' + 1) * (Wd + τ') + q * (τ' + 1 + κ' + θ) + R < N)
    (h4N : 4 * N ≤ k * (k + 3)) :
    4 * ((τ' + 1) * (Wd - (2 * κ' + q + θ + 1))) ≤ 2 * (k * c) + 5 * k := by
  rcases 𝕏            Wd (2 * κ' + q + θ + 1) with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · obtain ⟨E, rfl⟩ := 𝓣                       h
    rw [𝔛                      ]
    have hθ2 : θ * θ ≤ 1 := by
      have : θ = 0 ∨ θ = 1 := by omega
      rcases this with rfl | rfl <;> simp
    subst hk
    nlinarith [𝒿           (q * κ'), 𝒿           (q * τ'), 𝒿           (c * c),
      𝒿           (c * κ'), 𝒿           (c * τ'), 𝒿           (c * q), 𝒿           (q * θ),
      𝒿           (c * θ)]

lemma dense_of_ord (hH2 : H2) {A B : Finset ℕ} {N q : ℕ}
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (h4N : 4 * N ≤ A.card * (A.card + 3)) (hk : 10 ^ 8 ≤ A.card) (hq : 1 ≤ q)
    (hBA : B ⊆ A) (hc : 10 ^ 6 * (A.card - B.card) ≤ A.card)
    (hmodB : ∀ a ∈ B, ∀ b ∈ B, a % q = b % q)
    (hord : ∀ κ : ℕ, 1 ≤ κ → κ + q ≤ B.card → ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ B → T₂ ⊆ B →
      T₁.card = κ → T₂.card = κ + q → ∑ x ∈ T₁, x < ∑ x ∈ T₂, x) :
    ∃ u r : ℕ, 100 * u ≤ A.card ∧ 32 * r ≤ u ∧ (∀ a ∈ A, ∀ b ∈ A, a % q = b % q) ∧
      ∃ x ∈ A, ∃ y ∈ A, (A.filter (· < x)).card = u ∧ (A.filter (y < ·)).card = u ∧
        y ≤ x + q * (A.card - 2 * u - 1 + r) := by
  have hmk : B.card ≤ A.card := 𝒰                   hBA
  obtain ⟨b, hb1, hbmem, hbsurj, hblt, hbf1, hbf2⟩ := enum B
  obtain ⟨a, ha1, hamem, hasurj, halt, haf1, haf2⟩ := enum A
  set k := A.card with hkdef
  set m := B.card with hmdef
  obtain ⟨m1, hm1⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
  have h99 : 99 * k ≤ 100 * m1 := by omega
  have hkk : 10 ^ 8 * k ≤ k * k := 𝒪                    k hk
  have hmod0 : ∀ x ∈ B, x % q = b 0 % q := fun x hx => hmodB x hx (b 0) (hbmem 0 (by omega))
  
  have hall : ∀ x ∈ A, x % q = b 0 % q := by
    intro x hx
    by_contra hne
    have h1 := class_count hH2 hA hadm hBA hmod0 hx hne
    have h2 := sumq m m le_rfl
    rw [← hmdef] at h1
    rw [𝓑                     , 𝓒               , 𝓃                , smul_eq_mul] at h1
    rw [hm1] at h1 h2
    have h3 : (m1 + 2) * ((m1 + 1) * m1) ≤ (m1 + 2) * (3 * N) := by nlinarith
    have h4 := 𝔗                         h3 (by omega)
    nlinarith
  
  have hbstep : ∀ i, i + 1 < m → b i + q ≤ b (i + 1) := by
    intro i hi
    have h1 := hb1 i hi
    have h2 := hmodB (b (i + 1)) (hbmem _ hi) (b i) (hbmem _ (by omega))
    have h3 := 𝔎                             h2
    have h4 := 𝕊             (by omega) (𝓸                      h3)
    omega
  have hgq := growq hbstep
  have hbN : ∀ i, i < m → b i ≤ N := fun i hi => (hA _ (hBA (hbmem i hi))).2
  have hq3 : 3 * q ≤ k := by
    have h1 := hgq 0 (m - 1) (𝒿           _) (by omega)
    have h2 := hbN (m - 1) (by omega)
    rw [show m - 1 - 0 = m1 by omega] at h1
    by_contra hcon
    have h3 : (k + 1) * m1 ≤ 3 * q * m1 := 𝒪                    _ (by omega)
    nlinarith
  
  set c := k - m with hcdef
  obtain ⟨κ, θ, hκ, hθ⟩ : ∃ κ θ, 2 * κ + q + θ = m ∧ θ ≤ 1 :=
    ⟨(m - q) / 2, m - q - 2 * ((m - q) / 2), by omega, by omega⟩
  set r0 := Nat.sqrt (16 * k * (2 * c + 5)) with hr0
  have hr0a : 16 * k * (2 * c + 5) < (r0 + 1) * (r0 + 1) := Nat.lt_succ_sqrt _
  have hr0b : r0 * r0 ≤ 16 * k * (2 * c + 5) := Nat.sqrt_le _
  have hr0c : 150 * r0 ≤ k := by
    by_contra hcon
    have h1 : k + 1 ≤ 150 * r0 := by omega
    have h2 := 𝓅              h1 h1
    nlinarith
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = 62 * c + 2 + r0 := ⟨_, rfl⟩
  have hτκ : τ' + 1 ≤ κ := by omega
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ = τ' + 1 + κ' := ⟨κ - (τ' + 1), by omega⟩
  have hXτ : 16 * k * (2 * c + 5) < (τ' + 1) * (τ' + 1) :=
    lt_of_lt_of_le hr0a (𝓅              (by omega) (by omega))
  
  have hres : (b (m - (τ' + 1)) - b τ') % q = 0 :=
    𝔎                             (hmodB _ (hbmem _ (by omega)) _ (hbmem _ (by omega)))
  have hXY := hgq τ' (m - (τ' + 1)) (by omega) (by omega)
  obtain ⟨Wd, hWd⟩ : ∃ Wd, b (m - (τ' + 1)) = b τ' + q * Wd :=
    ⟨(b (m - (τ' + 1)) - b τ') / q, by
      rw [Nat.mul_div_cancel' (𝓸                      hres)]; omega⟩
  
  have hinjb : ∀ i, i < m → ∀ j, j < m → b i = b j → i = j := by
    intro i hi j hj hij
    rcases 𝔷                 i j with h | h | h
    · have := (hblt i j hi hj).mpr h; omega
    · exact h
    · have := (hblt j i hj hi).mpr h; omega
  have himg : ∀ K : Finset ℕ, K ⊆ range m → (K.image b ⊆ B ∧ (K.image b).card = K.card ∧
      ∑ z ∈ K.image b, z = ∑ i ∈ K, b i) := by
    intro K hK
    have hinjK : ∀ i ∈ K, ∀ j ∈ K, b i = b j → i = j := fun i hi j hj hij =>
      hinjb i (𝒯.mp                (hK hi)) j (𝒯.mp                (hK hj)) hij
    refine ⟨?_, 𝒹                          hinjK, 𝔰                hinjK⟩
    intro z hz
    obtain ⟨i, hi, rfl⟩ := 𝒦.mp                hz
    exact hbmem i (𝒯.mp                (hK hi))
  obtain ⟨hT1a, hT1b, hT1c⟩ := himg (𝒶          (m - κ) m) (fun i hi =>
    𝒯.mpr                (𝓊.mp              hi).2)
  obtain ⟨hT2a, hT2b, hT2c⟩ := himg (range (κ + q)) (fun i hi =>
    𝒯.mpr                (by have := 𝒯.mp                hi; omega))
  have hO := hord κ (by omega) (by omega) _ _ hT1a hT2a
    (by rw [hT1b, 𝓷           ]; omega) (by rw [hT2b, 𝓃                ])
  rw [hT1c, hT2c, 𝕞                          , show m - (m - κ) = κ by omega] at hO
  
  have e1 := 𝓺                    (fun i => b (m - κ + i)) κ' (τ' + 1)
  rw [show κ' + (τ' + 1) = κ by omega] at e1
  have e2 := 𝓺                    b κ q
  have e3 := 𝓺                    b (τ' + 1) κ'
  rw [show τ' + 1 + κ' = κ by omega] at e3
  have t1 : ∑ i ∈ range (τ' + 1), (b i + (q * Wd + q * τ')) ≤
      ∑ i ∈ range (τ' + 1), b (m - κ + (κ' + i)) :=
    𝒻                 fun i hi => by
      have hi' := 𝒯.mp                hi
      have g1 := hgq i τ' (by omega) (by omega)
      have g2 := hgq (m - (τ' + 1)) (m - κ + (κ' + i)) (by omega) (by omega)
      rw [show m - κ + (κ' + i) - (m - (τ' + 1)) = i by omega] at g2
      have g3 : q * (τ' - i) + q * i = q * τ' := by rw [← 𝓽          ]; congr 1; omega
      omega
  have t2 : ∑ i ∈ range κ', (b (τ' + 1 + i) + q * (κ' + q + θ)) ≤
      ∑ i ∈ range κ', b (m - κ + i) :=
    𝒻                 fun i hi => by
      have hi' := 𝒯.mp                hi
      have g1 := hgq (τ' + 1 + i) (m - κ + i) (by omega) (by omega)
      rw [show m - κ + i - (τ' + 1 + i) = κ' + q + θ by omega] at g1
      exact g1
  have t3 : ∑ l ∈ range q, (b (κ + l) + q * ((τ' + 1 + κ' + θ) + (q - 1 - l))) ≤
      ∑ _l ∈ range q, N :=
    𝒻                 fun l hl => by
      have hl' := 𝒯.mp                hl
      have g1 := hgq (κ + l) (m - 1) (by omega) (by omega)
      rw [show m - 1 - (κ + l) = (τ' + 1 + κ' + θ) + (q - 1 - l) by omega] at g1
      have := hbN (m - 1) (by omega)
      omega
  rw [𝓑                     , 𝓒               , 𝓃                , smul_eq_mul] at t1 t2
  rw [𝓑                     , ← 𝓭             , 𝓑                     , 𝓒               ,
    𝓒               , 𝓃                , smul_eq_mul, smul_eq_mul] at t3
  have hR := sum_id q
  have hI : q * (κ' * (κ' + q + θ) + (τ' + 1) * (Wd + τ') + q * (τ' + 1 + κ' + θ) +
      ∑ l ∈ range q, (q - 1 - l)) < q * N := by
    have x1 : q * (κ' * (κ' + q + θ) + (τ' + 1) * (Wd + τ') + q * (τ' + 1 + κ' + θ) +
        ∑ l ∈ range q, (q - 1 - l)) =
        κ' * (q * (κ' + q + θ)) + (τ' + 1) * (q * Wd + q * τ') +
          q * (q * (τ' + 1 + κ' + θ) + ∑ l ∈ range q, (q - 1 - l)) := by ring
    rw [x1]
    omega
  have hI' := Nat.lt_of_mul_lt_mul_left hI
  have hkeq : k = 2 * (τ' + 1 + κ') + q + θ + c := by omega
  have hE := alg2 τ' κ' q θ c N Wd _ k hθ hR hkeq hI' h4N
  
  obtain ⟨E, hEdef⟩ : ∃ E, E = Wd - (2 * κ' + q + θ + 1) := ⟨_, rfl⟩
  rw [← hEdef] at hE
  have h64 : 64 * E < τ' + 1 := by
    by_contra hcon
    have h1 : (τ' + 1) * (τ' + 1) ≤ (τ' + 1) * (64 * E) := 𝒬                   _ (by omega)
    have h2 : (τ' + 1) * (64 * E) = 16 * (4 * ((τ' + 1) * E)) := by ring
    have h3 : 16 * k * (2 * c + 5) = 16 * (2 * (k * c) + 5 * k) := by ring
    omega
  refine ⟨τ' + c, E + c, by omega, by omega, fun x hx y hy => by
    rw [hall x hx, hall y hy], a (τ' + c), hamem _ (by omega), a (k - 1 - (τ' + c)),
    hamem _ (by omega), haf1 _ (by omega), ?_, ?_⟩
  · rw [haf2 _ (by omega)]; omega
  · 
    have hsd : (A \ B).card = c := by
      have := 𝓖                                  hBA
      omega
    have hlow : b τ' ≤ a (τ' + c) := by
      by_contra hcon
      have hsub : insert (a (τ' + c)) (A.filter (· < a (τ' + c))) ⊆
          B.filter (· < b τ') ∪ (A \ B) := by
        intro z hz
        have hzA : z ∈ A ∧ z < b τ' := by
          rcases 𝓂.mp                 hz with rfl | hz
          · exact ⟨hamem _ (by omega), by omega⟩
          · have := 𝒢.mp                 hz
            exact ⟨this.1, by have := this.2; omega⟩
        by_cases hzB : z ∈ B
        · exact 𝓜                     _ (𝒢.mpr                 ⟨hzB, hzA.2⟩)
        · exact 𝓥                      _ (𝒲.mpr                ⟨hzA.1, hzB⟩)
      have h1 := 𝒰                   hsub
      have h2 := 𝒾                    (B.filter (· < b τ')) (A \ B)
      rw [𝒷                            (by simp), haf1 _ (by omega)] at h1
      rw [hbf1 _ (by omega), hsd] at h2
      omega
    have hhigh : a (k - 1 - (τ' + c)) ≤ b (m - (τ' + 1)) := by
      by_contra hcon
      have hsub : insert (a (k - 1 - (τ' + c))) (A.filter (a (k - 1 - (τ' + c)) < ·)) ⊆
          B.filter (b (m - (τ' + 1)) < ·) ∪ (A \ B) := by
        intro z hz
        have hzA : z ∈ A ∧ b (m - (τ' + 1)) < z := by
          rcases 𝓂.mp                 hz with rfl | hz
          · exact ⟨hamem _ (by omega), by omega⟩
          · have := 𝒢.mp                 hz
            exact ⟨this.1, by have := this.2; omega⟩
        by_cases hzB : z ∈ B
        · exact 𝓜                     _ (𝒢.mpr                 ⟨hzB, hzA.2⟩)
        · exact 𝓥                      _ (𝒲.mpr                ⟨hzA.1, hzB⟩)
      have h1 := 𝒰                   hsub
      have h2 := 𝒾                    (B.filter (b (m - (τ' + 1)) < ·)) (A \ B)
      rw [𝒷                            (by simp), haf2 _ (by omega)] at h1
      rw [hbf2 _ (by omega), hsd] at h2
      omega
    have hW : Wd ≤ k - 2 * (τ' + c) - 1 + (E + c) := by omega
    have := 𝒬                   q hW
    omega

theorem main : H1 → H2 → OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.H1 := by
  intro hOrd hRS
  obtain ⟨N₀, hN₀⟩ := hOrd
  refine ⟨max N₀ (10 ^ 16), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 10 ^ 16 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 10 ^ 8 ≤ A.card := by
    by_contra hc
    have h1 : A.card * (A.card + 3) ≤ (10 ^ 8 - 1) * (10 ^ 8 - 1 + 3) :=
      𝓅              (by omega) (by omega)
    norm_num at h1 hN2
    omega
  obtain ⟨q, hq, B, hBA, hc, hmodB, hord⟩ := hN₀ N hN1 A hA hadm h4N
  have hA' : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := fun x hx => hA (𝓀.mpr              hx)
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact 𝓲.mp                 (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, 𝓐.mpr                 h1, rfl, rfl⟩ ⟨T₂, 𝓐.mpr                 h2, rfl, heq.symm⟩
  obtain ⟨u, r, hu, hr, hall, x, hx, y, hy, hxc, hyc, hxy⟩ :=
    dense_of_ord hRS hA' hadmF h4N hk hq hBA hc hmodB hord
  exact ⟨q, u, r, hq, hu, hr, hall, x, hx, y, hy, hxc, hyc, hxy⟩

end OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1
end

section
namespace OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ C : Finset ℕ, C ⊆ A ∧ ∃ x0 δ : ℕ, C.card = A.card / (4 * 10 ^ 6) ∧ 1 ≤ δ ∧
      ∀ j : ℕ, 10 ^ 8 * j < C.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ C ∧ T.card = 2 * (C.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * δ

def H2 : Prop :=
  ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N

lemma sum_mod : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.sum_mod := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.sum_mod

lemma sep {A C : Finset ℕ} {t x0 δ J : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (ht : 1 ≤ t)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T ⊆ A ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {X Y : Finset ℕ} (hX : X ⊆ A \ C) (hY : Y ⊆ A \ C) (hne : X.card ≠ Y.card)
    {i : ℕ} (hi : i < J) : ∑ x ∈ Y, x ≠ ∑ x ∈ X, x + i * δ := by
  intro heq
  obtain ⟨T, hTC, hTA, hTc, hTs⟩ := habs i hi
  obtain ⟨T', hT'C, hT'A, hT'c, hT's⟩ := habs 0 (by omega)
  have hd : ∀ {T Z : Finset ℕ}, T ⊆ C → Z ⊆ A \ C → Disjoint T Z := by
    intro T Z h1 h2
    exact 𝒸.mpr                    fun z hz hz2 => (𝒲.mp                (h2 hz2)).2 (h1 hz)
  have hsubA : ∀ {Z : Finset ℕ}, Z ⊆ A \ C → Z ⊆ A := fun h z hz => (𝒲.mp                (h hz)).1
  refine hadm (T ∪ X) (T' ∪ Y) (𝒽                   hTA (hsubA hX))
    (𝒽                   hT'A (hsubA hY)) ?_ ?_ ?_ ?_
  · rw [𝒱                             (hd hTC hX)]; omega
  · rw [𝒱                             (hd hT'C hY)]; omega
  · rw [𝒱                             (hd hTC hX), 𝒱                             (hd hT'C hY)]
    omega
  · rw [𝓎                (hd hTC hX), 𝓎                (hd hT'C hY), hTs, hT's, heq]
    ring

lemma ord_class {A C : Finset ℕ} {t x0 δ J : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hpos : ∀ x ∈ A, 1 ≤ x) (ht : 1 ≤ t) (hδ : 1 ≤ δ)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T ⊆ A ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {B : Finset ℕ} (hB : B ⊆ A \ C) {c : ℕ} (hcl : ∀ y ∈ B, y % δ = c % δ)
    (hdiam : ∀ y ∈ B, ∀ y' ∈ B, y' ≤ y + J * δ)
    {κ x : ℕ} (hκ : 1 ≤ κ) (hx : 1 ≤ x) (hxc : δ ∣ x * c)
    {U V : Finset ℕ} (hU : U ⊆ B) (hV : V ⊆ B) (hUc : U.card = κ) (hVc : V.card = κ + x) :
    ∑ y ∈ U, y < ∑ y ∈ V, y := by
  have hBA : ∀ y ∈ B, 1 ≤ y := fun y hy => hpos y (𝒲.mp                (hB hy)).1
  have hresV : (∑ y ∈ V, y) % δ = (κ * c) % δ := by
    rw [sum_mod (fun y hy => hcl y (hV hy)), hVc, Nat.add_mul, Nat.add_mod,
      𝔢                      hxc, Nat.add_zero, 𝕒          ]
  have key : ∀ n, ∀ W : Finset ℕ, W ⊆ B → W.card = κ → (U \ W).card = n →
      ∑ y ∈ W, y < ∑ y ∈ V, y → ∑ y ∈ U, y < ∑ y ∈ V, y := by
    intro n
    induction n with
    | zero =>
      intro W hW hWc hn hlt
      have hUW : U ⊆ W := 𝕥.mp                                (𝔧.mp                   hn)
      have : U = W := 𝕼                              hUW (by omega)
      rw [this]; exact hlt
    | succ n ih =>
      intro W hW hWc hn hlt
      obtain ⟨b, hb⟩ := 𝓌.mp               (show 0 < (U \ W).card by omega)
      obtain ⟨hbU, hbW⟩ := 𝒲.mp                hb
      have hWU : (W \ U).card = (U \ W).card := by
        have h1 := 𝓦                                W U
        have h2 := 𝓦                                U W
        rw [𝕵                ] at h2
        omega
      obtain ⟨a, ha⟩ := 𝓌.mp               (show 0 < (W \ U).card by omega)
      obtain ⟨haW, haU⟩ := 𝒲.mp                ha
      have hbe : b ∉ W.erase a := fun h => hbW (𝓉                       h)
      have hW'sub : insert b (W.erase a) ⊆ B := by
        intro z hz
        rcases 𝓂.mp                 hz with rfl | hz
        · exact hU hbU
        · exact hW (𝓉                       hz)
      have hW'c : (insert b (W.erase a)).card = κ := by
        rw [𝒷                            hbe, 𝓆                        haW]; omega
      have hW's : ∑ y ∈ insert b (W.erase a), y + a = ∑ y ∈ W, y + b := by
        rw [𝓢                 hbe]
        have := 𝔞                    W (fun y => y) haW
        omega
      have hn' : (U \ insert b (W.erase a)).card = n := by
        have : U \ insert b (W.erase a) = (U \ W).erase b := by
          ext z
          simp only [𝒲               , 𝓂                , 𝓔               , not_or, not_and]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h2, h1, fun h4 => ?_⟩
            exact h3 (fun h5 => haU (h5 ▸ h1)) h4
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h2, h1, fun _ h5 => h3 h5⟩
        rw [this, 𝓆                        hb]; omega
      by_cases hlt' : ∑ y ∈ insert b (W.erase a), y < ∑ y ∈ V, y
      · exact ih _ hW'sub hW'c hn' hlt'
      · exfalso
        have hba := hdiam a (hW haW) b (hU hbU)
        have hres : (∑ y ∈ insert b (W.erase a), y) % δ = (κ * c) % δ := by
          rw [sum_mod (fun y hy => hcl y (hW'sub hy)), hW'c]
        have hdvd : δ ∣ ∑ y ∈ insert b (W.erase a), y - ∑ y ∈ V, y :=
          (𝔃                  (by omega)).mp (hresV.trans hres.symm)
        obtain ⟨i, hi⟩ := hdvd
        have hiJ : i < J := by
          by_contra hcon
          have := 𝒬                   δ (Nat.le_of_not_lt hcon)
          rw [𝓋            δ J] at this
          omega
        refine sep hadm ht habs (X := V) (Y := insert b (W.erase a)) (hV.trans hB)
          (hW'sub.trans hB) (by omega) hiJ ?_
        rw [𝓋            i δ, ← hi]; omega
  obtain ⟨W, hWV, hWc⟩ := 𝒴                            (show κ ≤ V.card by omega)
  have hlt : ∑ y ∈ W, y < ∑ y ∈ V, y := by
    have h1 := 𝔯                (f := fun y => y) hWV
    obtain ⟨z, hz⟩ := 𝓌.mp               (show 0 < (V \ W).card by
      have := 𝓖                                  hWV; omega)
    have h2 : 1 ≤ ∑ y ∈ V \ W, y :=
      (hBA z (hV (𝒲.mp                hz).1)).trans
        (𝓩                    (f := fun y => y) (fun _ _ => 𝒿           _) hz)
    omega
  exact key _ W (hWV.trans hV) hWc rfl hlt

lemma log_half {h δ : ℕ} (hh : 1 ≤ h) (h2 : 2 * h ≤ δ) : Nat.log 2 h + 1 ≤ Nat.log 2 δ := by
  rw [← Nat.log_mul_base (by norm_num) (by omega)]
  exact Nat.log_mono_right (by omega)

section L7

variable {A : Finset ℕ} {N s ρ η Jst nst Cmax tmax : ℕ}

lemma main_lemma
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hρ : 1 ≤ ρ) (hNJ : N ≤ ρ * Jst) (hJ8 : 8 ≤ Jst)
    (hη1 : 1 ≤ η) (hη : 8 * (16 * ρ * ρ + 1) * η ≤ Jst)
    (hn1 : (N / η + 1) * (2 * ρ) * (4 * (2 * ρ) * ρ * (16 * ρ * ρ + 1)) + 2 * ρ ≤ nst)
    (hts : tmax + 2 * ρ ≤ s) (hsk : s + 4 * ρ + Cmax ≤ A.card)
    (hkn : 2 * ρ * nst + Cmax < A.card)
    
    (hFew : ∀ (C : Finset ℕ) (t x0 δ J : ℕ), C ⊆ A → 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      N ≤ ρ * J → t + 1 ≤ s → s + 2 * ρ ≤ (A \ C).card →
      ((A \ C).image (· % δ)).card < 2 * ρ)
    (hSmall : ∀ (C : Finset ℕ) (t x0 δ J e₁ e₂ : ℕ), C ⊆ A → 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      N ≤ ρ * J → t + 2 * ρ ≤ s → s + 4 * ρ ≤ (A \ C).card →
      e₁ ∈ A \ C → e₂ ∈ A \ C → e₁ % δ ≠ e₂ % δ →
      2 * ρ - 1 ≤ ((A \ C).filter (fun y => y % δ = e₁ % δ)).card →
      2 * ρ - 1 ≤ ((A \ C).filter (fun y => y % δ = e₂ % δ)).card →
      δ < 2 * ρ * Nat.gcd δ (max e₁ e₂ - min e₁ e₂))
    
    (hMerge : ∀ (C : Finset ℕ) (t x0 δ J : ℕ) (E₁ E₂ : Finset ℕ) (e₁ e₂ h o w : ℕ), 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      E₁ ⊆ A \ C → E₂ ⊆ A \ C → (∀ y ∈ E₁, y % δ = e₁ % δ) → (∀ y ∈ E₂, y % δ = e₂ % δ) →
      e₁ % δ ≠ e₂ % δ → h = Nat.gcd δ (max e₁ e₂ - min e₁ e₂) → δ = o * h →
      E₁.card = o - 1 → E₂.card = o - 1 →
      (∀ y ∈ E₁ ∪ E₂, ∀ y' ∈ E₁ ∪ E₂, y' ≤ y + w) → (o - 1) * w ≤ (J - 1) * δ →
      ∃ x0' : ℕ, ∀ j, j < ((J - 1) * δ - (o - 1) * w) / h →
        ∃ T : Finset ℕ, T ⊆ C ∪ E₁ ∪ E₂ ∧ T.card = t + (o - 1) ∧ ∑ x ∈ T, x = x0' + j * h)
    (hMsize : ∀ (δ J h o w : ℕ), δ = o * h → 1 ≤ h → 4 * ((o - 1) * w) ≤ J * δ → 8 ≤ J →
      2 ≤ o → J ≤ ((J - 1) * δ - (o - 1) * w) / h)
    
    (hHeavy : ∀ (C : Finset ℕ) (t x0 δ J nc : ℕ), C ⊆ A → 1 ≤ t → 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      N ≤ ρ * J → 8 * (16 * ρ * ρ + 1) * η ≤ J → ((A \ C).image (· % δ)).card ≤ nc →
      ∃ H : Finset ℕ, H ⊆ A \ C ∧ (∀ y ∈ H, ∀ y' ∈ H, 4 * y' ≤ 4 * y + J) ∧
        ((A \ C) \ H).card ≤ (N / η + 1) * nc * (δ * (16 * ρ * ρ + 1))) :
    ∀ δ : ℕ, ∀ (C : Finset ℕ) (t x0 J : ℕ), C ⊆ A → 1 ≤ t → 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      Jst ≤ J → C.card + 2 * (2 * ρ) * Nat.log 2 δ ≤ Cmax → t + 2 * ρ * Nat.log 2 δ ≤ tmax →
      ∃ q : ℕ, 1 ≤ q ∧ ∃ B : Finset ℕ, B ⊆ A ∧
        (A \ B).card ≤ Cmax + 2 * ρ * nst +
          (N / η + 1) * (2 * ρ) * (4 * (2 * ρ) * ρ * (16 * ρ * ρ + 1)) ∧
        (∀ a ∈ B, ∀ b ∈ B, a % q = b % q) ∧
        ∀ κ : ℕ, 1 ≤ κ → ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B → U.card = κ → V.card = κ + q →
          ∑ y ∈ U, y < ∑ y ∈ V, y := by
  intro δ
  induction δ using 𝔙                       with
  | _ δ ih =>
    intro C t x0 J hC ht hδ habs hJ hCm htm
    have hNJ' : N ≤ ρ * J := hNJ.trans (𝒬                   ρ hJ)
    have hηJ : 8 * (16 * ρ * ρ + 1) * η ≤ J := hη.trans hJ
    have hDcard : (A \ C).card + C.card = A.card := 𝓖                                  hC
    have habs' : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T ⊆ A ∧ T.card = t ∧
        ∑ x ∈ T, x = x0 + j * δ := fun j hj => by
      obtain ⟨T, h1, h2, h3⟩ := habs j hj
      exact ⟨T, h1, h1.trans hC, h2, h3⟩
    have hfew := hFew C t x0 δ J hC hδ habs hNJ' (by omega) (by omega)
    obtain ⟨H, hHD, hHdiam, hHc⟩ := hHeavy C t x0 δ J (2 * ρ) hC ht hδ habs hNJ' hηJ hfew.le
    
    have hK3 : δ ≤ 4 * (2 * ρ) * ρ → ((A \ C) \ H).card ≤
        (N / η + 1) * (2 * ρ) * (4 * (2 * ρ) * ρ * (16 * ρ * ρ + 1)) := fun hδΔ =>
      hHc.trans (𝒬                   _ (𝒪                    _ hδΔ))
    by_cases hcase : ∃ e₁ ∈ A \ C, ∃ e₂ ∈ A \ C, e₁ % δ ≠ e₂ % δ ∧
        nst ≤ ((A \ C).filter (fun y => y % δ = e₁ % δ)).card ∧
        nst ≤ ((A \ C).filter (fun y => y % δ = e₂ % δ)).card
    · 
      obtain ⟨e₁, he₁, e₂, he₂, hne, hb₁, hb₂⟩ := hcase
      obtain ⟨h, hh⟩ : ∃ h, h = Nat.gcd δ (max e₁ e₂ - min e₁ e₂) := ⟨_, rfl⟩
      have hhδ : h ∣ δ := hh ▸ Nat.gcd_dvd_left _ _
      have hh1 : 1 ≤ h := Nat.pos_of_dvd_of_pos hhδ hδ
      obtain ⟨o, ho⟩ : ∃ o, δ = o * h := by
        obtain ⟨o, ho⟩ := hhδ
        exact ⟨o, by rw [ho, 𝓋           ]⟩
      have hsm := hSmall C t x0 δ J e₁ e₂ hC hδ habs hNJ' (by omega) (by omega) he₁ he₂ hne
        (by omega) (by omega)
      rw [← hh] at hsm
      have hoK : o < 2 * ρ := by
        rw [ho] at hsm
        exact Nat.lt_of_mul_lt_mul_right hsm
      have ho2 : 2 ≤ o := by
        by_contra hcon
        have ho1 : o = 1 := by
          rcases 𝕎            o 1 with h0 | h0
          · have : o = 0 := by omega
            rw [this] at ho; omega
          · omega
        rw [ho1, Nat.one_mul] at ho
        have hdvd : δ ∣ max e₁ e₂ - min e₁ e₂ := by
          rw [ho, hh]; exact 𝔸                 _ _
        rcases 𝕏            e₁ e₂ with hle | hle
        · rw [max_eq_right hle, min_eq_left hle] at hdvd
          exact hne ((𝔃                  hle).mpr hdvd)
        · rw [max_eq_left hle, min_eq_right hle] at hdvd
          exact hne ((𝔃                  hle).mpr hdvd).symm
      
      have hsel : ∃ (E₁ E₂ : Finset ℕ) (w : ℕ), E₁ ⊆ A \ C ∧ E₂ ⊆ A \ C ∧
          (∀ y ∈ E₁, y % δ = e₁ % δ) ∧ (∀ y ∈ E₂, y % δ = e₂ % δ) ∧
          E₁.card = o - 1 ∧ E₂.card = o - 1 ∧
          (∀ y ∈ E₁ ∪ E₂, ∀ y' ∈ E₁ ∪ E₂, y' ≤ y + w) ∧ 4 * ((o - 1) * w) ≤ J * δ := by
        by_cases hbig : 4 * ((2 * ρ) * N) ≤ J * δ
        · obtain ⟨E₁, hE₁, hc₁⟩ := 𝒴                           
            (show o - 1 ≤ ((A \ C).filter (fun y => y % δ = e₁ % δ)).card by omega)
          obtain ⟨E₂, hE₂, hc₂⟩ := 𝒴                           
            (show o - 1 ≤ ((A \ C).filter (fun y => y % δ = e₂ % δ)).card by omega)
          refine ⟨E₁, E₂, N, fun y hy => (𝒢.mp                 (hE₁ hy)).1,
            fun y hy => (𝒢.mp                 (hE₂ hy)).1,
            fun y hy => (𝒢.mp                 (hE₁ hy)).2,
            fun y hy => (𝒢.mp                 (hE₂ hy)).2, hc₁, hc₂, ?_, ?_⟩
          · intro y _ y' hy'
            have hy'A : y' ∈ A := by
              rcases 𝓁.mp                hy' with h' | h'
              · exact (𝒲.mp                (𝒢.mp                 (hE₁ h')).1).1
              · exact (𝒲.mp                (𝒢.mp                 (hE₂ h')).1).1
            have := (hAN y' hy'A).2
            omega
          · have : (o - 1) * N ≤ (2 * ρ) * N := 𝒪                    N (by omega)
            omega
        · 
          have hδΔ : δ ≤ 4 * (2 * ρ) * ρ := by
            by_contra hcon
            have h1 : 4 * (2 * ρ) * ρ * J ≤ δ * J := 𝒪                    J (by omega)
            have h2 : 4 * (2 * ρ) * N ≤ 4 * (2 * ρ) * (ρ * J) := 𝒬                   _ hNJ'
            have h3 : 4 * (2 * ρ) * (ρ * J) = 4 * (2 * ρ) * ρ * J := by ring
            have h4 : δ * J = J * δ := 𝓋            _ _
            have h5 : 4 * ((2 * ρ) * N) = 4 * (2 * ρ) * N := by ring
            omega
          have hk3 := hK3 hδΔ
          have hcl : ∀ e : ℕ, nst ≤ ((A \ C).filter (fun y => y % δ = e % δ)).card →
              o - 1 ≤ (((A \ C).filter (fun y => y % δ = e % δ)) ∩ H).card := by
            intro e hbe
            have h1 := 𝓦                                ((A \ C).filter (fun y => y % δ = e % δ)) H
            have h2 : (((A \ C).filter (fun y => y % δ = e % δ)) \ H).card ≤ ((A \ C) \ H).card :=
              𝒰                   (𝔐                         (𝓈                    _ _) subset_rfl)
            omega
          obtain ⟨E₁, hE₁, hc₁⟩ := 𝒴                            (hcl e₁ hb₁)
          obtain ⟨E₂, hE₂, hc₂⟩ := 𝒴                            (hcl e₂ hb₂)
          have hEH : ∀ y ∈ E₁ ∪ E₂, y ∈ H := by
            intro y hy
            rcases 𝓁.mp                hy with h' | h'
            · exact (𝓓.mp                (hE₁ h')).2
            · exact (𝓓.mp                (hE₂ h')).2
          refine ⟨E₁, E₂, J / 4,
            fun y hy => (𝒢.mp                 (𝓓.mp                (hE₁ hy)).1).1,
            fun y hy => (𝒢.mp                 (𝓓.mp                (hE₂ hy)).1).1,
            fun y hy => (𝒢.mp                 (𝓓.mp                (hE₁ hy)).1).2,
            fun y hy => (𝒢.mp                 (𝓓.mp                (hE₂ hy)).1).2, hc₁, hc₂, ?_, ?_⟩
          · intro y hy y' hy'
            have := hHdiam y (hEH y hy) y' (hEH y' hy')
            omega
          · have hoδ : o ≤ δ := by rw [ho]; exact 𝓵                       o hh1
            have h1 : (o - 1) * (J / 4) ≤ δ * (J / 4) := 𝒪                    _ (by omega)
            have h2 : 4 * (δ * (J / 4)) ≤ J * δ := by
              have e1 := 𝒬                   δ (𝓾              J 4)
              have e2 : 4 * (δ * (J / 4)) = δ * (4 * (J / 4)) := by ring
              have e3 : δ * J = J * δ := 𝓋            _ _
              omega
            omega
      obtain ⟨E₁, E₂, w, hE₁, hE₂, hr₁, hr₂, hc₁, hc₂, hw, hw4⟩ := hsel
      have hJ1 : (o - 1) * w ≤ (J - 1) * δ := by
        have h1 : 8 * ((J - 1) * δ) ≥ 7 * (J * δ) := by
          obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          have e1 : 7 * δ ≤ J' * δ := 𝒪                    δ (by omega)
          have e2 : (J' + 1) * δ = J' * δ + δ := by ring
          omega
        omega
      obtain ⟨x0', habsN⟩ := hMerge C t x0 δ J E₁ E₂ e₁ e₂ h o w hδ habs hE₁ hE₂ hr₁ hr₂ hne hh ho
        hc₁ hc₂ hw hJ1
      have hsize := hMsize δ J h o w ho hh1 hw4 (by omega) ho2
      have hsubA : ∀ {Z : Finset ℕ}, Z ⊆ A \ C → Z ⊆ A :=
        fun hZ z hz => (𝒲.mp                (hZ hz)).1
      have hC' : C ∪ E₁ ∪ E₂ ⊆ A :=
        𝒽                   (𝒽                   hC (hsubA hE₁)) (hsubA hE₂)
      have hC'card : (C ∪ E₁ ∪ E₂).card ≤ C.card + 2 * (o - 1) := by
        have h1 := 𝒾                    (C ∪ E₁) E₂
        have h2 := 𝒾                    C E₁
        omega
      have h2h : 2 * h ≤ δ := by rw [ho]; exact 𝒪                    h ho2
      have hlog := log_half hh1 h2h
      have hmul1 : 2 * (2 * ρ) * (Nat.log 2 h + 1) ≤ 2 * (2 * ρ) * Nat.log 2 δ :=
        𝒬                   _ hlog
      have hmul2 : 2 * ρ * (Nat.log 2 h + 1) ≤ 2 * ρ * Nat.log 2 δ := 𝒬                   _ hlog
      exact ih h (by omega) (C ∪ E₁ ∪ E₂) (t + (o - 1)) x0'
        (((J - 1) * δ - (o - 1) * w) / h) hC' (by omega) hh1 habsN (by omega)
        (by rw [𝓽          ] at hmul1; omega) (by rw [𝓽          ] at hmul2; omega)
    · 
      push Not at hcase
      have hex : ∃ e ∈ A \ C, nst ≤ ((A \ C).filter (fun y => y % δ = e % δ)).card := by
        by_contra hcon
        push Not at hcon
        have h1 := 𝔈                             (f := fun y => y % δ) (A \ C) nst (by
          intro r hr
          obtain ⟨e, he, rfl⟩ := 𝒦.mp                hr
          exact (hcon e he).le)
        have h2 : nst * ((A \ C).image (· % δ)).card ≤ nst * (2 * ρ) :=
          𝒬                   _ hfew.le
        have h3 : nst * (2 * ρ) = 2 * ρ * nst := 𝓋            _ _
        omega
      obtain ⟨e, he, hbe⟩ := hex
      
      have hother : ((A \ C).filter (fun y => ¬ y % δ = e % δ)).card ≤ nst * (2 * ρ) := by
        have h1 := 𝔈                             (f := fun y => y % δ)
          ((A \ C).filter (fun y => ¬ y % δ = e % δ)) nst (by
          intro r hr
          obtain ⟨e', he', rfl⟩ := 𝒦.mp                hr
          obtain ⟨he'D, he'ne⟩ := 𝒢.mp                 he'
          by_contra hcon
          have hbig' : nst ≤ ((A \ C).filter (fun y => y % δ = e' % δ)).card := by
            refine le_trans (Nat.le_of_not_le hcon) (𝒰                   ?_)
            intro y hy
            obtain ⟨hy1, hy2⟩ := 𝒢.mp                 hy
            exact 𝒢.mpr                 ⟨(𝒢.mp                 hy1).1, hy2⟩
          have := hcase e he e' he'D (fun h => he'ne h.symm) hbe
          omega)
        have h2 : (((A \ C).filter (fun y => ¬ y % δ = e % δ)).image (fun y => y % δ)).card ≤
            ((A \ C).image (· % δ)).card :=
          𝒰                   (𝓍                         (𝓈                    _ _))
        have h3 : nst * (((A \ C).filter (fun y => ¬ y % δ = e % δ)).image
            (fun y => y % δ)).card ≤ nst * (2 * ρ) := 𝒬                   _ (by omega)
        omega
      
      have hfin : ∃ B : Finset ℕ, B ⊆ (A \ C).filter (fun y => y % δ = e % δ) ∧
          (∀ y ∈ B, ∀ y' ∈ B, y' ≤ y + J * δ) ∧
          (((A \ C).filter (fun y => y % δ = e % δ)) \ B).card ≤
            (N / η + 1) * (2 * ρ) * (4 * (2 * ρ) * ρ * (16 * ρ * ρ + 1)) := by
        by_cases hbig : N ≤ J * δ
        · refine ⟨_, subset_rfl, ?_, by simp⟩
          intro y _ y' hy'
          have := (hAN y' (𝒲.mp                (𝒢.mp                 hy').1).1).2
          omega
        · have hδΔ : δ ≤ 4 * (2 * ρ) * ρ := by
            by_contra hcon
            have h0 : ρ ≤ 4 * (2 * ρ) * ρ := 𝔣                      ρ (by omega)
            have h1 : ρ * J ≤ δ * J := 𝒪                    J (by omega)
            have h4 : δ * J = J * δ := 𝓋            _ _
            omega
          refine ⟨((A \ C).filter (fun y => y % δ = e % δ)) ∩ H, 𝕴                       , ?_, ?_⟩
          · intro y hy y' hy'
            have := hHdiam y (𝓓.mp                hy).2 y' (𝓓.mp                hy').2
            have h1 : J ≤ J * δ := 𝓵                       J hδ
            omega
          · rw [𝕤                           ]
            exact (𝒰                   (𝔐                         (𝓈                    _ _)
              subset_rfl)).trans (hK3 hδΔ)
      obtain ⟨B, hB1, hBdiam, hBc⟩ := hfin
      have hBD : B ⊆ A \ C := hB1.trans (𝓈                    _ _)
      refine ⟨δ, hδ, B, fun y hy => (𝒲.mp                (hBD hy)).1, ?_, ?_, ?_⟩
      · have hsub : A \ B ⊆ C ∪ ((A \ C).filter (fun y => ¬ y % δ = e % δ)) ∪
            (((A \ C).filter (fun y => y % δ = e % δ)) \ B) := by
          intro y hy
          obtain ⟨hyA, hyB⟩ := 𝒲.mp                hy
          by_cases hyC : y ∈ C
          · exact 𝓜                     _ (𝓜                     _ hyC)
          · by_cases hye : y % δ = e % δ
            · exact 𝓥                      _ (𝒲.mpr               
                ⟨𝒢.mpr                 ⟨𝒲.mpr                ⟨hyA, hyC⟩, hye⟩, hyB⟩)
            · exact 𝓜                     _ (𝓥                      _
                (𝒢.mpr                 ⟨𝒲.mpr                ⟨hyA, hyC⟩, hye⟩))
        have h1 := 𝒰                   hsub
        have h2 := 𝒾                    (C ∪ ((A \ C).filter (fun y => ¬ y % δ = e % δ)))
          (((A \ C).filter (fun y => y % δ = e % δ)) \ B)
        have h3 := 𝒾                    C ((A \ C).filter (fun y => ¬ y % δ = e % δ))
        have h4 : nst * (2 * ρ) = 2 * ρ * nst := 𝓋            _ _
        omega
      · intro a ha b hb
        rw [(𝒢.mp                 (hB1 ha)).2, (𝒢.mp                 (hB1 hb)).2]
      · intro κ hκ U V hU hV hUc hVc
        exact ord_class hadm (fun x hx => (hAN x hx).1) ht hδ habs' hBD
          (fun y hy => (𝒢.mp                 (hB1 hy)).2) hBdiam hκ hδ (Dvd.intro _ rfl)
          hU hV hUc hVc

end L7

lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
  intro m hm
  induction m, hm using 𝔾                with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

lemma log_small {Q k : ℕ} (hQ : Q * Q ≤ k) (hk : 16 ≤ k) : Q * Nat.log 2 k ≤ k := by
  have hm : Nat.log 2 k * Nat.log 2 k ≤ k := by
    rcases 𝕎            (Nat.log 2 k) 4 with h | h
    · have : Nat.log 2 k * Nat.log 2 k ≤ 3 * 3 := 𝓅              (by omega) (by omega)
      omega
    · exact (sq_le_two_pow _ h).trans (Nat.pow_log_le_self 2 (by omega))
  have h1 : (Q * Nat.log 2 k) * (Q * Nat.log 2 k) ≤ k * k := by
    calc (Q * Nat.log 2 k) * (Q * Nat.log 2 k)
        = (Q * Q) * (Nat.log 2 k * Nat.log 2 k) := by ring
      _ ≤ k * k := 𝓅              hQ hm
  exact Nat.mul_self_le_mul_self_iff.mp h1

namespace OMA.DF.Merge

lemma sum_mod (R : Finset ℕ) (δ e : ℕ) (h : ∀ y ∈ R, y % δ = e % δ) :
    (δ : ℤ) ∣ ((∑ y ∈ R, y : ℕ) : ℤ) - R.card * e := by
  have hrw : ((∑ y ∈ R, y : ℕ) : ℤ) - R.card * e = ∑ y ∈ R, ((y : ℤ) - e) := by
    rw [𝕙                     , 𝓒               , nsmul_eq_mul]
    push_cast
    ring
  rw [hrw]
  refine 𝕽              fun y hy => ?_
  have h1 : (δ : ℤ) ∣ (e : ℤ) - y := (Nat.modEq_iff_dvd).mp (h y hy)
  exact (dvd_sub_comm).mp h1

lemma mix {E₁ E₂ : Finset ℕ} {δ e₁ e₂ n r : ℕ}
    (h₁ : ∀ y ∈ E₁, y % δ = e₁ % δ) (h₂ : ∀ y ∈ E₂, y % δ = e₂ % δ) (hne : e₁ % δ ≠ e₂ % δ)
    (hr : r ≤ n) (hc₁ : n - r ≤ E₁.card) (hc₂ : r ≤ E₂.card) :
    ∃ Z : Finset ℕ, Z ⊆ E₁ ∪ E₂ ∧ Z.card = n ∧
      (δ : ℤ) ∣ ((∑ y ∈ Z, y : ℕ) : ℤ) - (n * e₁ + r * ((e₂ : ℤ) - e₁)) := by
  obtain ⟨R₁, hR₁, hR₁c⟩ := 𝒴                            hc₁
  obtain ⟨R₂, hR₂, hR₂c⟩ := 𝒴                            hc₂
  have hdisj : Disjoint R₁ R₂ := by
    refine 𝒸.mpr                    fun y hy1 hy2 => hne ?_
    rw [← h₁ y (hR₁ hy1), ← h₂ y (hR₂ hy2)]
  refine ⟨R₁ ∪ R₂, 𝕗                         hR₁ hR₂, ?_, ?_⟩
  · rw [𝒱                             hdisj, hR₁c, hR₂c]
    omega
  · have d1 := sum_mod R₁ δ e₁ (fun y hy => h₁ y (hR₁ hy))
    have d2 := sum_mod R₂ δ e₂ (fun y hy => h₂ y (hR₂ hy))
    rw [hR₁c, 𝔟            hr] at d1
    rw [hR₂c] at d2
    have d3 := dvd_add d1 d2
    rw [𝓎                hdisj]
    have e : ((∑ y ∈ R₁, y + ∑ y ∈ R₂, y : ℕ) : ℤ) - (n * e₁ + r * ((e₂ : ℤ) - e₁)) =
        ((∑ y ∈ R₁, y : ℕ) : ℤ) - ((n : ℤ) - r) * e₁ + (((∑ y ∈ R₂, y : ℕ) : ℤ) - r * e₂) := by
      push_cast
      ring
    rw [e]
    exact d3

lemma natAbs_sub (e₁ e₂ : ℕ) : ((e₂ : ℤ) - e₁).natAbs = max e₁ e₂ - min e₁ e₂ := by
  rcases le_total e₁ e₂ with h | h
  · rw [max_eq_right h, min_eq_left h]
    omega
  · rw [max_eq_left h, min_eq_right h]
    omega

lemma bez {δ o h : ℕ} {g : ℤ} (ho : δ = o * h) (hh : h = Nat.gcd δ g.natAbs) (hδ : 1 ≤ δ)
    {m : ℤ} (hm : (h : ℤ) ∣ m) : ∃ r : ℕ, r < o ∧ (δ : ℤ) ∣ m - r * g := by
  have ho0 : 0 < o := by
    rcases 𝔳                  o with h0 | h0
    · rw [h0, 𝕌           ] at ho
      omega
    · exact h0
  obtain ⟨m', rfl⟩ := hm
  have hgd : (h : ℤ) ∣ g := by
    rw [hh]
    exact 𝕂.mpr               (𝔸                 _ _)
  obtain ⟨g'', hg⟩ := hgd
  have hbez : (h : ℤ) = δ * 𝕔        δ g + g * 𝓳        δ g := by
    rw [← Int.gcd_eq_gcd_ab (δ : ℤ) g, hh]
    simp [Int.gcd]
  have hδ' : (δ : ℤ) = o * h := by exact_mod_cast ho
  have hoZ : (0 : ℤ) < o := by exact_mod_cast ho0
  have hq := 𝔩                     (m' * 𝓳        δ g) (o : ℤ)
  have hr0 := 𝕃               (m' * 𝓳        δ g) (ne_of_gt hoZ)
  have hr1 := 𝔶                  (m' * 𝓳        δ g) hoZ
  refine ⟨((m' * 𝓳        δ g) % (o : ℤ)).toNat, by omega,
    ⟨𝕔        δ g * m' + g'' * ((m' * 𝓳        δ g) / (o : ℤ)), ?_⟩⟩
  rw [𝓚                   hr0]
  linear_combination m' * hbez - g * hq + (o * ((m' * 𝓳        δ g) / (o : ℤ))) * hg -
    (g'' * ((m' * 𝓳        δ g) / (o : ℤ))) * hδ'

theorem merge {A C : Finset ℕ} {t x0 δ J : ℕ} (hδ : 1 ≤ δ)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {E₁ E₂ : Finset ℕ} (hE₁ : E₁ ⊆ A \ C) (hE₂ : E₂ ⊆ A \ C) {e₁ e₂ : ℕ}
    (h₁ : ∀ y ∈ E₁, y % δ = e₁ % δ) (h₂ : ∀ y ∈ E₂, y % δ = e₂ % δ) (hne : e₁ % δ ≠ e₂ % δ)
    {h o w : ℕ} (hh : h = Nat.gcd δ (max e₁ e₂ - min e₁ e₂)) (ho : δ = o * h)
    (hc₁ : E₁.card = o - 1) (hc₂ : E₂.card = o - 1)
    (hw : ∀ y ∈ E₁ ∪ E₂, ∀ y' ∈ E₁ ∪ E₂, y' ≤ y + w) (hJ : (o - 1) * w ≤ (J - 1) * δ) :
    ∃ x0' : ℕ, ∀ j, j < ((J - 1) * δ - (o - 1) * w) / h →
      ∃ T : Finset ℕ, T ⊆ C ∪ E₁ ∪ E₂ ∧ T.card = t + (o - 1) ∧ ∑ x ∈ T, x = x0' + j * h := by
  have hh' : h = Nat.gcd δ ((e₂ : ℤ) - e₁).natAbs := by rw [natAbs_sub]; exact hh
  have hh0 : 0 < h := by
    rw [hh]
    exact 𝔚                       _ (by omega)
  obtain ⟨n, hn⟩ : ∃ n, o - 1 = n := ⟨_, rfl⟩
  rw [hn] at hc₁ hc₂ hJ ⊢
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ E₁ ∪ E₂, m ≤ y ∧ y ≤ m + w := by
    rcases (E₁ ∪ E₂).eq_empty_or_nonempty with he | hne'
    · exact ⟨0, by simp [he]⟩
    · exact ⟨(E₁ ∪ E₂).min' hne', fun y hy =>
        ⟨𝓹              _ _ hy, hw _ (𝓴               _ _) y hy⟩⟩
  have hwin : ∀ Z : Finset ℕ, Z ⊆ E₁ ∪ E₂ → Z.card = n →
      n * m ≤ ∑ y ∈ Z, y ∧ ∑ y ∈ Z, y ≤ n * m + n * w := by
    intro Z hZ hc
    constructor
    · have := 𝔓                        Z (fun y => y) m (fun y hy => (hm y (hZ hy)).1)
      rw [hc, smul_eq_mul] at this
      exact this
    · have := 𝓱                        Z (fun y => y) (m + w) (fun y hy => (hm y (hZ hy)).2)
      rw [hc, smul_eq_mul, 𝓽          ] at this
      exact this
  obtain ⟨lo, hlo⟩ : ∃ lo, x0 + n * m + n * w = lo := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ((x0 : ℤ) + n * e₁ - lo) % (h : ℤ) = ε := ⟨_, rfl⟩
  have hhZ : (0 : ℤ) < h := by exact_mod_cast hh0
  have hε0 : 0 ≤ ε := by rw [← hε]; exact 𝕃               _ (ne_of_gt hhZ)
  have hε1 : ε < h := by rw [← hε]; exact 𝔶                  _ hhZ
  have hεdiv := 𝔩                     ((x0 : ℤ) + n * e₁ - lo) (h : ℤ)
  rw [hε] at hεdiv
  refine ⟨lo + ε.toNat, fun j hj => ?_⟩
  have hεn : ((ε.toNat : ℕ) : ℤ) = ε := 𝓚                   hε0
  have hεlt : ε.toNat < h := by omega
  
  have hcls : (h : ℤ) ∣ ((lo + ε.toNat + j * h : ℕ) : ℤ) - ((x0 : ℤ) + n * e₁) :=
    ⟨(j : ℤ) - ((x0 : ℤ) + n * e₁ - lo) / (h : ℤ), by
      push_cast
      rw [hεn]
      linear_combination hεdiv⟩
  obtain ⟨r, hr, hrdvd⟩ := bez ho hh' hδ hcls
  obtain ⟨Z, hZ, hZc, hZdvd⟩ := mix (n := n) (r := r) h₁ h₂ hne (by omega) (by omega) (by omega)
  have hZw := hwin Z hZ hZc
  have hdvdZ : (δ : ℤ) ∣ ((lo + ε.toNat + j * h : ℕ) : ℤ) - ((x0 + ∑ y ∈ Z, y : ℕ) : ℤ) := by
    have := dvd_sub hrdvd hZdvd
    have e : ((lo + ε.toNat + j * h : ℕ) : ℤ) - ((x0 + ∑ y ∈ Z, y : ℕ) : ℤ) =
        ((lo + ε.toNat + j * h : ℕ) : ℤ) - ((x0 : ℤ) + n * e₁) - r * ((e₂ : ℤ) - e₁) -
          (((∑ y ∈ Z, y : ℕ) : ℤ) - (n * e₁ + r * ((e₂ : ℤ) - e₁))) := by
      push_cast
      ring
    rw [e]
    exact this
  have hlow : x0 + ∑ y ∈ Z, y ≤ lo + ε.toNat + j * h := by
    have := hZw.2
    have : 0 ≤ j * h := 𝒿           _
    omega
  have hJ' : ((J - 1) * δ - n * w) / h * h ≤ (J - 1) * δ - n * w := 𝔂                   _ _
  have hjh : (j + 1) * h ≤ ((J - 1) * δ - n * w) / h * h := 𝒪                    h hj
  rw [𝓰           ] at hjh
  have hup : lo + ε.toNat + j * h ≤ x0 + ∑ y ∈ Z, y + (J - 1) * δ := by
    have := hZw.1
    omega
  have hdvdN : δ ∣ lo + ε.toNat + j * h - (x0 + ∑ y ∈ Z, y) := by
    have := hdvdZ
    rw [← 𝔟            hlow] at this
    exact Int.natCast_dvd_natCast.mp this
  obtain ⟨i, hi⟩ := hdvdN
  have hJpos : 1 ≤ J := by
    by_contra hJ0
    have hJz : J - 1 = 0 := by omega
    rw [hJz, 𝕌           , Nat.zero_sub, Nat.zero_div] at hj
    omega
  have hiJ : i < J := by
    have h1 : δ * i ≤ (J - 1) * δ := by omega
    rw [𝓋           ] at h1
    have := Nat.le_of_mul_le_mul_right h1 (by omega : 0 < δ)
    omega
  obtain ⟨T, hTC, hTc, hTs⟩ := habs i hiJ
  have hdisj : Disjoint T Z := by
    refine 𝒸.mpr                    fun y hyT hyZ => ?_
    have hyE : y ∈ A \ C := 𝒽                   hE₁ hE₂ (hZ hyZ)
    exact (𝒲.mp                hyE).2 (hTC hyT)
  refine ⟨T ∪ Z, ?_, ?_, ?_⟩
  · intro y hy
    rw [𝕘                 , 𝓁               ]
    rcases 𝓁.mp                hy with hy' | hy'
    · exact Or.inl (hTC hy')
    · exact Or.inr (hZ hy')
  · rw [𝒱                             hdisj, hTc, hZc]
  · rw [𝓎                hdisj, hTs]
    have : i * δ = δ * i := 𝓋            _ _
    omega

theorem merge_size {δ J h o w : ℕ} (hδ : 1 ≤ δ) (ho : δ = o * h)
    (hw : 4 * ((o - 1) * w) ≤ J * δ) (hJ : 8 ≤ J) (ho2 : 2 ≤ o) :
    J ≤ ((J - 1) * δ - (o - 1) * w) / h := by
  have hh0 : 0 < h := by
    rcases 𝔳                  h with h0 | h0
    · rw [h0, 𝔅           ] at ho
      omega
    · exact h0
  rw [𝔨                     hh0]
  obtain ⟨W, hW⟩ : ∃ W, (o - 1) * w = W := ⟨_, rfl⟩
  rw [hW] at hw ⊢
  have h1 : (J - 1) * δ + δ = J * δ := by
    have : J = (J - 1) + 1 := by omega
    conv_rhs => rw [this, 𝓰           ]
  have h2 : 2 * h ≤ δ := by
    rw [ho]
    exact 𝒪                    h ho2
  have h3 : 8 * δ ≤ J * δ := 𝒪                    δ hJ
  have h4 : J * (2 * h) ≤ J * δ := 𝒬                   J h2
  have h5 : J * (2 * h) = 2 * (J * h) := by ring
  omega

end OMA.DF.Merge

namespace OMA.DF.Count

lemma sum_mod : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.sum_mod := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.sum_mod

lemma mix : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.mix := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.mix

lemma natAbs_sub : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.natAbs_sub := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.natAbs_sub

theorem count {A C : Finset ℕ} {t x0 δ J N s ρ z : ℕ} (hδ : 1 ≤ δ) (hC : C ⊆ A)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hs : ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N) (hN : N ≤ ρ * J)
    (𝒵 : Finset (Finset ℕ)) (hZ : ∀ Z ∈ 𝒵, Z ⊆ A \ C ∧ Z.card = z)
    (hsep : ∀ Z ∈ 𝒵, ∀ Z' ∈ 𝒵, Z ≠ Z' → ∀ i, i < J → ∑ x ∈ Z, x ≠ ∑ x ∈ Z', x + i * δ)
    (htz : t + z ≤ s) (hpad : s - t - z + (𝒵.biUnion id).card ≤ (A \ C).card) :
    𝒵.card < 2 * ρ := by
  have hU : 𝒵.biUnion id ⊆ A \ C := 𝓗.mpr                     fun Z hZm => (hZ Z hZm).1
  obtain ⟨W, hW, hWc⟩ := 𝒴                            (s := (A \ C) \ 𝒵.biUnion id)
    (n := s - t - z) (by rw [𝔍                           hU]; omega)
  choose! Tf hTf using habs
  have hcard : 𝒵.card * J ≤ ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card := by
    have h := 𝓛                            (s := 𝒵 ×ˢ 𝒞            J)
      (t := (A.powersetCard s).image (fun T => ∑ x ∈ T, x))
      (fun p : Finset ℕ × ℕ => x0 + p.2 * δ + ∑ x ∈ p.1, x + ∑ x ∈ W, x) (by
        intro p hp
        rw [𝓀             , 𝓇                 , 𝒯               ] at hp
        obtain ⟨hT1, hT2, hT3⟩ := hTf p.2 hp.2
        obtain ⟨hZ1, hZ2⟩ := hZ p.1 hp.1
        have hd1 : Disjoint (Tf p.2) p.1 := by
          refine 𝒸.mpr                    fun y hyT hyZ => ?_
          exact (𝒲.mp                (hZ1 hyZ)).2 (hT1 hyT)
        have hd2 : Disjoint (Tf p.2 ∪ p.1) W := by
          refine 𝒸.mpr                    fun y hy hyW => ?_
          have hyW' := 𝒲.mp                (hW hyW)
          rcases 𝓁.mp                hy with hy' | hy'
          · exact (𝒲.mp                hyW'.1).2 (hT1 hy')
          · exact hyW'.2 (𝔪.mpr                  ⟨p.1, hp.1, hy'⟩)
        refine 𝓀.mpr              (𝒦.mpr                ⟨Tf p.2 ∪ p.1 ∪ W,
          𝒳.mpr                       ⟨?_, ?_⟩, ?_⟩)
        · refine 𝒽                   (𝒽                   (hT1.trans hC)
            (hZ1.trans 𝓫                  )) ?_
          exact (hW.trans 𝓫                  ).trans 𝓫                  
        · rw [𝒱                             hd2, 𝒱                             hd1, hT2, hZ2,
            hWc]
          omega
        · rw [𝓎                hd2, 𝓎                hd1, hT3]) (by
        intro p hp p' hp' hpp
        rw [𝓀             , 𝓇                 , 𝒯               ] at hp hp'
        dsimp only at hpp
        by_cases hZZ : p.1 = p'.1
        · refine Prod.ext hZZ ?_
          rw [hZZ] at hpp
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < δ) (by omega)
        · exfalso
          rcases le_total p.2 p'.2 with hle | hle
          · have h1 : p.2 * δ ≤ p'.2 * δ := 𝒪                    δ hle
            refine hsep p.1 hp.1 p'.1 hp'.1 hZZ (p'.2 - p.2) (by omega) ?_
            rw [𝕐          ]
            omega
          · have h1 : p'.2 * δ ≤ p.2 * δ := 𝒪                    δ hle
            refine hsep p'.1 hp'.1 p.1 hp.1 (Ne.symm hZZ) (p.2 - p'.2) (by omega) ?_
            rw [𝕐          ]
            omega)
    rw [𝓼                  , 𝓃                ] at h
    exact h
  by_contra hcon
  have h1 : 2 * ρ * J ≤ 𝒵.card * J := 𝒪                    J (by omega)
  have h2 : 2 * N ≤ 2 * (ρ * J) := 𝒬                   2 hN
  have h3 : 2 * ρ * J = 2 * (ρ * J) := 𝕆             _ _ _
  omega

theorem few_classes {A C : Finset ℕ} {t x0 δ J N s ρ : ℕ} (hC : C ⊆ A)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hs : ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N) (hN : N ≤ ρ * J)
    (hδ : 1 ≤ δ) (ht1 : t + 1 ≤ s) (hbig : s + 2 * ρ ≤ (A \ C).card) :
    ((A \ C).image (· % δ)).card < 2 * ρ := by
  by_contra hcon
  obtain ⟨I, hI, hIc⟩ := 𝒴                            (by omega :
    2 * ρ ≤ ((A \ C).image (· % δ)).card)
  have hrep : ∀ c ∈ I, ∃ a, a ∈ A \ C ∧ a % δ = c := by
    intro c hc
    obtain ⟨a, ha, hac⟩ := 𝒦.mp                (hI hc)
    exact ⟨a, ha, hac⟩
  choose! a ha using hrep
  have hinj : 𝓿         (fun c => ({a c} : Finset ℕ)) (I : Set ℕ) := by
    intro c hc c' hc' hcc
    have h1 : a c = a c' := 𝕣.mp                    hcc
    rw [← (ha c hc).2, ← (ha c' hc').2, h1]
  have hcard : (I.image (fun c => ({a c} : Finset ℕ))).card = 2 * ρ := by
    rw [𝒹                          hinj, hIc]
  have hunion : ((I.image (fun c => ({a c} : Finset ℕ))).biUnion id).card ≤ 2 * ρ := by
    refine 𝖃.trans                      ?_
    rw [← hcard]
    refine (𝓱                        _ _ 1 ?_).trans (by simp)
    intro Z hZ
    obtain ⟨c, _, rfl⟩ := 𝒦.mp                hZ
    simp
  have hlt := count (z := 1) hδ hC habs hs hN (I.image (fun c => ({a c} : Finset ℕ))) (by
      intro Z hZ
      obtain ⟨c, hc, rfl⟩ := 𝒦.mp                hZ
      exact ⟨𝕢.mpr                           (ha c hc).1, 𝕿                     _⟩) (by
      intro Z hZ Z' hZ' hne i _ heq
      obtain ⟨c, hc, rfl⟩ := 𝒦.mp                hZ
      obtain ⟨c', hc', rfl⟩ := 𝒦.mp                hZ'
      rw [𝓨                   , 𝓨                   ] at heq
      apply hne
      have h1 : a c % δ = a c' % δ := by rw [heq, Nat.add_mul_mod_self_right]
      rw [(ha c hc).2, (ha c' hc').2] at h1
      rw [h1]) (by omega) (by omega)
  omega

lemma incong {δ K : ℕ} {g : ℤ} (hδ : 1 ≤ δ) (hK : K * Nat.gcd δ g.natAbs ≤ δ) {r r' : ℕ}
    (hr : r < K) (hr' : r' < K) (hd : (δ : ℤ) ∣ ((r : ℤ) - r') * g) : r = r' := by
  by_contra hne
  have h1 : δ ∣ ((r : ℤ) - r').natAbs * g.natAbs := by
    rw [← Int.natAbs_mul]
    exact 𝕂.mp               hd
  have h2 : δ ∣ ((r : ℤ) - r').natAbs * δ := Dvd.intro_left _ rfl
  have h3 := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left, Nat.gcd_comm] at h3
  have hd0 : 0 < ((r : ℤ) - r').natAbs := by omega
  have hdK : ((r : ℤ) - r').natAbs < K := by omega
  have hh0 : 0 < Nat.gcd δ g.natAbs := 𝔚                       _ (by omega)
  have h4 := 𝕊             (𝔬           hd0 hh0) h3
  have h5 : ((r : ℤ) - r').natAbs * Nat.gcd δ g.natAbs < K * Nat.gcd δ g.natAbs :=
    𝔒                           hdK hh0
  omega

theorem small_order {A C : Finset ℕ} {t x0 δ J N s ρ : ℕ} (hC : C ⊆ A)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hs : ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N) (hN : N ≤ ρ * J)
    (hδ : 1 ≤ δ) (htK : t + 2 * ρ ≤ s) (hbig : s + 4 * ρ ≤ (A \ C).card)
    {e₁ e₂ : ℕ} (he₁ : e₁ ∈ A \ C) (he₂ : e₂ ∈ A \ C) (hne : e₁ % δ ≠ e₂ % δ)
    (hn₁ : 2 * ρ - 1 ≤ ((A \ C).filter (fun y => y % δ = e₁ % δ)).card)
    (hn₂ : 2 * ρ - 1 ≤ ((A \ C).filter (fun y => y % δ = e₂ % δ)).card) :
    δ < 2 * ρ * Nat.gcd δ (max e₁ e₂ - min e₁ e₂) := by
  have _h1 := he₁
  have _h2 := he₂
  by_contra hcon
  rw [← natAbs_sub] at hcon
  have hK : 2 * ρ * Nat.gcd δ ((e₂ : ℤ) - e₁).natAbs ≤ δ := by omega
  obtain ⟨F₁, hF₁, hF₁c⟩ := 𝒴                            hn₁
  obtain ⟨F₂, hF₂, hF₂c⟩ := 𝒴                            hn₂
  have hF₁A : F₁ ⊆ A \ C := hF₁.trans (𝓈                    _ _)
  have hF₂A : F₂ ⊆ A \ C := hF₂.trans (𝓈                    _ _)
  have hm₁ : ∀ y ∈ F₁, y % δ = e₁ % δ := fun y hy => (𝒢.mp                 (hF₁ hy)).2
  have hm₂ : ∀ y ∈ F₂, y % δ = e₂ % δ := fun y hy => (𝒢.mp                 (hF₂ hy)).2
  have key : ∀ r, r < 2 * ρ → ∃ Z : Finset ℕ, Z ⊆ F₁ ∪ F₂ ∧ Z.card = 2 * ρ - 1 ∧
      (δ : ℤ) ∣ ((∑ y ∈ Z, y : ℕ) : ℤ) -
        (((2 * ρ - 1 : ℕ) : ℤ) * e₁ + r * ((e₂ : ℤ) - e₁)) := by
    intro r hr
    exact mix (n := 2 * ρ - 1) (r := r) hm₁ hm₂ hne (by omega) (by omega) (by omega)
  choose! Zf hZf using key
  have hdiff : ∀ r, r < 2 * ρ → ∀ r', r' < 2 * ρ →
      (δ : ℤ) ∣ ((∑ y ∈ Zf r, y : ℕ) : ℤ) - ((∑ y ∈ Zf r', y : ℕ) : ℤ) → r = r' := by
    intro r hr r' hr' hd
    refine incong hδ hK hr hr' ?_
    have h3 := dvd_sub (dvd_sub hd (hZf r hr).2.2) (dvd_neg.mpr (hZf r' hr').2.2)
    have e : ((r : ℤ) - r') * ((e₂ : ℤ) - e₁) =
        ((∑ y ∈ Zf r, y : ℕ) : ℤ) - ((∑ y ∈ Zf r', y : ℕ) : ℤ) -
          (((∑ y ∈ Zf r, y : ℕ) : ℤ) -
            (((2 * ρ - 1 : ℕ) : ℤ) * e₁ + r * ((e₂ : ℤ) - e₁))) -
          -(((∑ y ∈ Zf r', y : ℕ) : ℤ) -
            (((2 * ρ - 1 : ℕ) : ℤ) * e₁ + r' * ((e₂ : ℤ) - e₁))) := by ring
    rw [e]
    exact h3
  have hinj : 𝓿         Zf ((𝒞            (2 * ρ) : Finset ℕ) : Set ℕ) := by
    intro r hr r' hr' hrr
    rw [𝓀             , 𝒯               ] at hr hr'
    refine hdiff r hr r' hr' ?_
    rw [hrr, sub_self]
    exact dvd_zero _
  have hcard : ((𝒞            (2 * ρ)).image Zf).card = 2 * ρ := by
    rw [𝒹                          hinj, 𝓃                ]
  have hunion : (((𝒞            (2 * ρ)).image Zf).biUnion id).card ≤ 2 * (2 * ρ - 1) := by
    have hsub : ((𝒞            (2 * ρ)).image Zf).biUnion id ⊆ F₁ ∪ F₂ := by
      refine 𝓗.mpr                     fun Z hZ => ?_
      obtain ⟨r, hr, rfl⟩ := 𝒦.mp                hZ
      exact (hZf r (𝒯.mp                hr)).1
    have := (𝒰                   hsub).trans (𝒾                    F₁ F₂)
    omega
  have hlt := count (z := 2 * ρ - 1) hδ hC habs hs hN ((𝒞            (2 * ρ)).image Zf) (by
      intro Z hZ
      obtain ⟨r, hr, rfl⟩ := 𝒦.mp                hZ
      have h := hZf r (𝒯.mp                hr)
      exact ⟨h.1.trans (𝒽                   hF₁A hF₂A), h.2.1⟩) (by
      intro Z hZ Z' hZ' hneZ i _ heq
      obtain ⟨r, hr, rfl⟩ := 𝒦.mp                hZ
      obtain ⟨r', hr', rfl⟩ := 𝒦.mp                hZ'
      apply hneZ
      have hrr : r = r' := by
        refine hdiff r (𝒯.mp                hr) r' (𝒯.mp                hr') ⟨(i : ℤ), ?_⟩
        rw [heq]
        push_cast
        ring
      rw [hrr]) (by omega) (by omega)
  omega

end OMA.DF.Count

namespace OMA.DF.Heavy

lemma sum_mod : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.sum_mod := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.sum_mod

lemma sum_dvd {δ c : ℕ} {T : Finset ℕ} (h : ∀ x ∈ T, x % δ = c % δ) (hT : δ ∣ T.card) :
    δ ∣ ∑ x ∈ T, x := by
  apply 𝓸                     
  rw [sum_mod h]
  exact 𝔢                      (Dvd.dvd.mul_right hT c)

lemma sum_ge {T : Finset ℕ} {p : ℕ} (h : ∀ x ∈ T, p ≤ x) : T.card * p ≤ ∑ x ∈ T, x := by
  have h1 := 𝔓                        T (fun x => x) p h
  rw [smul_eq_mul] at h1
  exact h1

lemma sum_le {T : Finset ℕ} {q : ℕ} (h : ∀ x ∈ T, x ≤ q) : ∑ x ∈ T, x ≤ T.card * q := by
  have h1 := 𝓱                        T (fun x => x) q h
  rw [smul_eq_mul] at h1
  exact h1

lemma sep {A C : Finset ℕ} {t x0 δ J : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hC : C ⊆ A) (ht : 1 ≤ t)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {X Y : Finset ℕ} (hX : X ⊆ A \ C) (hY : Y ⊆ A \ C) (hne : X.card ≠ Y.card)
    {i : ℕ} (hi : i < J) : ∑ x ∈ Y, x ≠ ∑ x ∈ X, x + i * δ := by
  intro heq
  obtain ⟨T, hTC, hTc, hTs⟩ := habs i hi
  obtain ⟨T', hT'C, hT'c, hT's⟩ := habs 0 (by omega)
  have hd : ∀ {T Z : Finset ℕ}, T ⊆ C → Z ⊆ A \ C → Disjoint T Z := by
    intro T Z h1 h2
    exact 𝒸.mpr                    fun z hz hz2 => (𝒲.mp                (h2 hz2)).2 (h1 hz)
  have hsubA : ∀ {Z : Finset ℕ}, Z ⊆ A \ C → Z ⊆ A := fun h z hz => (𝒲.mp                (h hz)).1
  refine hadm (T ∪ X) (T' ∪ Y) (𝒽                   (hTC.trans hC) (hsubA hX))
    (𝒽                   (hT'C.trans hC) (hsubA hY)) ?_ ?_ ?_ ?_
  · rw [𝒱                             (hd hTC hX)]; omega
  · rw [𝒱                             (hd hT'C hY)]; omega
  · rw [𝒱                             (hd hTC hX), 𝒱                             (hd hT'C hY)]
    omega
  · rw [𝓎                (hd hTC hX), 𝓎                (hd hT'C hY), hTs, hT's, heq]
    ring

lemma sep_mult {A C : Finset ℕ} {t x0 δ J : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hC : C ⊆ A) (ht : 1 ≤ t)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {X Y : Finset ℕ} (hX : X ⊆ A \ C) (hY : Y ⊆ A \ C) (hne : X.card ≠ Y.card)
    (hdX : δ ∣ ∑ x ∈ X, x) (hdY : δ ∣ ∑ x ∈ Y, x) :
    ∑ x ∈ X, x + J * δ ≤ ∑ x ∈ Y, x ∨ ∑ x ∈ Y, x + J * δ ≤ ∑ x ∈ X, x := by
  obtain ⟨u, hu⟩ := hdX
  obtain ⟨v, hv⟩ := hdY
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  rw [hu, hv] at hc1 hc2
  rcases le_total u v with h | h
  · obtain ⟨w, hw⟩ := 𝓣                       h
    have hi : w < J := by
      by_contra hge
      rw [not_lt] at hge
      have h1 := 𝒬                   δ hge
      rw [hw] at hc1
      nlinarith
    refine sep hadm hC ht habs hX hY hne hi ?_
    rw [hu, hv, hw]
    ring
  · obtain ⟨w, hw⟩ := 𝓣                       h
    have hi : w < J := by
      by_contra hge
      rw [not_lt] at hge
      have h1 := 𝒬                   δ hge
      rw [hw] at hc2
      nlinarith
    refine sep hadm hC ht habs hY hX (Ne.symm hne) hi ?_
    rw [hu, hv, hw]
    ring

lemma dirichlet (p₁ p₂ M : ℕ) (hp : 0 < p₁) (hM : 0 < M) :
    ∃ a b : ℤ, 1 ≤ b ∧ b ≤ M ∧ ((M : ℤ) + 1) * |b * p₂ - a * p₁| ≤ p₁ := by
  obtain ⟨j, k, hk0, hkM, hle⟩ := Real.exists_int_int_abs_mul_sub_le ((p₂ : ℝ) / p₁) hM
  refine ⟨j, k, by omega, hkM, ?_⟩
  have hp' : (0 : ℝ) < p₁ := by exact_mod_cast hp
  have hM' : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have e : (k : ℝ) * p₂ - j * p₁ = (k * ((p₂ : ℝ) / p₁) - j) * p₁ := by
    field_simp
  have h1 : ((M : ℝ) + 1) * |(k : ℝ) * p₂ - j * p₁| ≤ p₁ := by
    rw [e, abs_mul, abs_of_pos hp']
    have h2 : |(k : ℝ) * ((p₂ : ℝ) / p₁) - j| * p₁ ≤ 1 / ((M : ℝ) + 1) * p₁ :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hp')
    have h3 : ((M : ℝ) + 1) * (|(k : ℝ) * ((p₂ : ℝ) / p₁) - j| * p₁) ≤
        ((M : ℝ) + 1) * (1 / ((M : ℝ) + 1) * p₁) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hM')
    have h4 : ((M : ℝ) + 1) * (1 / ((M : ℝ) + 1) * p₁) = p₁ := by
      field_simp
    linarith
  exact_mod_cast h1

theorem localize {A C : Finset ℕ} {t x0 δ J N ρ η : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hC : C ⊆ A) (hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (ht : 1 ≤ t) (hδ : 1 ≤ δ)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hρ : 1 ≤ ρ) (hN : N ≤ ρ * J) (hη : 8 * (16 * ρ * ρ + 1) * η ≤ J)
    {F₁ F₂ : Finset ℕ} (hF₁ : F₁ ⊆ A \ C) (hF₂ : F₂ ⊆ A \ C) {c₁ c₂ : ℕ}
    (h₁ : ∀ y ∈ F₁, y % δ = c₁ % δ) (h₂ : ∀ y ∈ F₂, y % δ = c₂ % δ)
    (hd₁ : ∀ y ∈ F₁, ∀ y' ∈ F₁, y' ≤ y + η) (hd₂ : ∀ y ∈ F₂, ∀ y' ∈ F₂, y' ≤ y + η)
    (hn₁ : δ * (16 * ρ * ρ + 1) ≤ F₁.card) (hn₂ : δ * (16 * ρ * ρ + 1) ≤ F₂.card) :
    ∀ y₁ ∈ F₁, ∀ y₂ ∈ F₂, 8 * y₂ ≤ 8 * y₁ + J + 8 * η := by
  intro y₁ hy₁ y₂ hy₂
  classical
  obtain ⟨Am, hAm⟩ : ∃ Am, Am = 16 * ρ * ρ + 1 := ⟨_, rfl⟩
  rw [← hAm] at hη hn₁ hn₂
  have hAm17 : 17 ≤ Am := by
    rw [hAm]
    nlinarith [𝓅              hρ hρ]
  have hne₁ : F₁.Nonempty := ⟨y₁, hy₁⟩
  have hne₂ : F₂.Nonempty := ⟨y₂, hy₂⟩
  obtain ⟨p₁, hp₁e⟩ : ∃ p, p = F₁.min' hne₁ := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂e⟩ : ∃ p, p = F₂.min' hne₂ := ⟨_, rfl⟩
  have hp₁F : p₁ ∈ F₁ := by rw [hp₁e]; exact 𝓴               _ _
  have hp₂F : p₂ ∈ F₂ := by rw [hp₂e]; exact 𝓴               _ _
  have hp₁min : ∀ y ∈ F₁, p₁ ≤ y := by
    intro y hy
    have h := 𝓹              F₁ y hy
    rw [← hp₁e] at h
    exact h
  have hp₂min : ∀ y ∈ F₂, p₂ ≤ y := by
    intro y hy
    have h := 𝓹              F₂ y hy
    rw [← hp₂e] at h
    exact h
  have hy1 := hp₁min y₁ hy₁
  have hy2 := hd₂ p₂ hp₂F y₂ hy₂
  by_cases hle : p₂ ≤ p₁
  · omega
  rw [not_le] at hle
  suffices hs : 8 * p₂ ≤ 8 * p₁ + J by omega
  by_contra hfar
  rw [not_le] at hfar
  have hp₁pos := (hAN p₁ (𝒲.1                (hF₁ hp₁F)).1).1
  have hp₁N := (hAN p₁ (𝒲.1                (hF₁ hp₁F)).1).2
  have hp₂N := (hAN p₂ (𝒲.1                (hF₂ hp₂F)).1).2
  have hJ1 : 1 ≤ J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    rw [hJ0, 𝔅           ] at hN
    omega
  have hη17 : 8 * 17 * η ≤ J :=
    le_trans (𝒪                    η (𝒬                   8 hAm17)) hη
  have hAmη : 8 * (Am * η) ≤ J := by
    rw [← 𝕆            ]
    exact hη
  have hδAm : δ ≤ δ * Am := 𝓵                       δ (by omega)
  
  have hF1 : J ≤ p₁ + η := by
    obtain ⟨Y, hYF, hYc⟩ := 𝒴                            (le_trans hδAm hn₁)
    have hdY : δ ∣ ∑ x ∈ Y, x :=
      sum_dvd (fun x hx => h₁ x (hYF hx)) (by rw [hYc])
    have hsep := sep_mult hadm hC ht habs (X := ∅) (Y := Y) (𝔦                   _)
      (hYF.trans hF₁) (by rw [𝔭                , hYc]; omega)
      (by rw [𝔱               ]; exact dvd_zero _) hdY
    have hub : ∑ x ∈ Y, x ≤ Y.card * (p₁ + η) :=
      sum_le (fun x hx => hd₁ p₁ hp₁F x (hYF hx))
    rw [hYc] at hub
    rw [𝔱               ] at hsep
    have hJδ : 1 * 1 ≤ J * δ := 𝓅              hJ1 hδ
    rcases hsep with h | h
    · have h3 : δ * J ≤ δ * (p₁ + η) := by
        rw [𝓋            δ J]
        linarith only [h, hub]
      exact 𝔗                         h3 (by omega)
    · exfalso
      have h5 : J * δ ≤ 0 := le_trans (𝕁               _ _) h
      omega
  
  obtain ⟨a, b, hb1, hbM, hD⟩ := dirichlet p₁ p₂ (8 * ρ) hp₁pos (by omega)
  obtain ⟨D, hDe⟩ : ∃ D : ℤ, D = b * p₂ - a * p₁ := ⟨_, rfl⟩
  rw [← hDe] at hD
  push_cast at hD hbM
  have habsD := abs_nonneg D
  have hDle := le_abs_self D
  have hDneg := neg_abs_le D
  have zρ : (1 : ℤ) ≤ ρ := by exact_mod_cast hρ
  have zp₁ : (1 : ℤ) ≤ p₁ := by exact_mod_cast hp₁pos
  have zle : (p₁ : ℤ) < p₂ := by exact_mod_cast hle
  have zp₁N : (p₁ : ℤ) ≤ N := by exact_mod_cast hp₁N
  have zp₂N : (p₂ : ℤ) ≤ N := by exact_mod_cast hp₂N
  have zN : (N : ℤ) ≤ ρ * J := by exact_mod_cast hN
  have zF1 : (J : ℤ) ≤ p₁ + η := by exact_mod_cast hF1
  have zη : 8 * 17 * (η : ℤ) ≤ J := by exact_mod_cast hη17
  have zAmη : 8 * ((Am : ℤ) * η) ≤ J := by exact_mod_cast hAmη
  have zfar : 8 * (p₁ : ℤ) + J < 8 * p₂ := by exact_mod_cast hfar
  have zAm : (Am : ℤ) = 16 * ρ * ρ + 1 := by exact_mod_cast hAm
  have zJ : (1 : ℤ) ≤ J := by exact_mod_cast hJ1
  have zη0 : (0 : ℤ) ≤ η := by positivity
  have zδ : (0 : ℤ) < δ := by exact_mod_cast hδ
  have hρD : (0 : ℤ) ≤ ρ * |D| := mul_nonneg (by linarith only [zρ]) habsD
  have hF3 : 8 * |D| ≤ J := by
    have h1 : (ρ : ℤ) * (8 * |D|) ≤ ρ * J := by linarith only [hD, zp₁N, zN, habsD, hρD]
    exact le_of_mul_le_mul_left h1 (by linarith only [zρ])
  have hF4 : b ≤ a := by
    by_contra hlt
    rw [not_le] at hlt
    have ha1 : a ≤ b - 1 := by omega
    have hp0 : (0 : ℤ) ≤ p₁ := by linarith only [zp₁]
    have hb0 : (0 : ℤ) ≤ b := by linarith only [hb1]
    have hp12 : (p₁ : ℤ) ≤ p₂ := le_of_lt zle
    have h1 : a * (p₁ : ℤ) ≤ (b - 1) * p₁ := mul_le_mul_of_nonneg_right ha1 hp0
    have h2 : b * (p₁ : ℤ) ≤ b * p₂ := mul_le_mul_of_nonneg_left hp12 hb0
    have h3 : (p₁ : ℤ) ≤ D := by rw [hDe]; linarith only [h1, h2]
    have h3' : (p₁ : ℤ) ≤ |D| := le_trans h3 hDle
    have hρ0 : (0 : ℤ) ≤ ρ := by linarith only [zρ]
    have h4 : (ρ : ℤ) * p₁ ≤ ρ * |D| := mul_le_mul_of_nonneg_left h3' hρ0
    have h5 : (1 : ℤ) * 1 ≤ ρ * p₁ := mul_le_mul zρ zp₁ (by norm_num) hρ0
    linarith only [hD, h4, h5, h3', habsD]
  have hF5 : a ≤ Am := by
    have h1 : b * (p₂ : ℤ) ≤ (8 * ρ) * N := mul_le_mul hbM zp₂N (by positivity) (by positivity)
    have h2 : (ρ : ℤ) * N ≤ ρ * (ρ * J) := mul_le_mul_of_nonneg_left zN (by positivity)
    have h3 : (J : ℤ) ≤ 2 * p₁ := by linarith only [zF1, zη, zη0]
    have h4 : (ρ : ℤ) * ρ * J ≤ ρ * ρ * (2 * p₁) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : |D| ≤ p₁ := by linarith only [hD, hρD, habsD]
    have h6 : a * (p₁ : ℤ) ≤ Am * p₁ := by
      rw [zAm]
      have h7 : a * (p₁ : ℤ) = b * p₂ - D := by rw [hDe]; ring
      linarith only [h7, hDneg, h1, h2, h4, h5]
    exact le_of_mul_le_mul_right h6 (by linarith only [zp₁])
  by_cases hab : a = b
  · 
    have h1 : D = b * ((p₂ : ℤ) - p₁) := by rw [hDe, hab]; ring
    have h2 : (p₂ : ℤ) - p₁ ≤ D := by
      rw [h1]
      have h3 : 1 * ((p₂ : ℤ) - p₁) ≤ b * ((p₂ : ℤ) - p₁) :=
        mul_le_mul_of_nonneg_right hb1 (by linarith only [zle])
      linarith only [h3]
    linarith only [h2, hDle, hF3, zfar]
  · 
    have hlt : b < a := lt_of_le_of_ne hF4 (Ne.symm hab)
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (a' : ℤ) = a := ⟨a.toNat, 𝓚                   (by linarith only [hb1, hF4])⟩
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, (b' : ℤ) = b := ⟨b.toNat, 𝓚                   (by linarith only [hb1])⟩
    have ha'Am : a' ≤ Am := by
      have h : (a' : ℤ) ≤ Am := by rw [ha']; exact hF5
      exact_mod_cast h
    have hb'Am : b' ≤ Am := by
      have h : (b' : ℤ) ≤ Am := by rw [hb']; linarith only [hlt, hF5]
      exact_mod_cast h
    obtain ⟨X, hXF, hXc⟩ :=
      𝒴                            (le_trans (𝒬                   δ ha'Am) hn₁)
    obtain ⟨Y, hYF, hYc⟩ :=
      𝒴                            (le_trans (𝒬                   δ hb'Am) hn₂)
    have hdX : δ ∣ ∑ x ∈ X, x :=
      sum_dvd (fun x hx => h₁ x (hXF hx)) (by rw [hXc]; exact Dvd.intro _ rfl)
    have hdY : δ ∣ ∑ x ∈ Y, x :=
      sum_dvd (fun x hx => h₂ x (hYF hx)) (by rw [hYc]; exact Dvd.intro _ rfl)
    have hne : X.card ≠ Y.card := by
      rw [hXc, hYc]
      intro h
      have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < δ) h
      apply hab
      rw [← ha', ← hb', h1]
    have hbη : b * (η : ℤ) ≤ Am * η := mul_le_mul_of_nonneg_right (by linarith only [hlt, hF5]) zη0
    have haη : a * (η : ℤ) ≤ Am * η := mul_le_mul_of_nonneg_right hF5 zη0
    rcases sep_mult hadm hC ht habs (hXF.trans hF₁) (hYF.trans hF₂) hne hdX hdY with h | h
    · have hlb : X.card * p₁ ≤ ∑ x ∈ X, x := sum_ge (fun x hx => hp₁min x (hXF hx))
      have hub : ∑ x ∈ Y, x ≤ Y.card * (p₂ + η) :=
        sum_le (fun x hx => hd₂ p₂ hp₂F x (hYF hx))
      rw [hXc] at hlb
      rw [hYc] at hub
      have hnat : δ * a' * p₁ + J * δ ≤ δ * b' * (p₂ + η) := by linarith only [h, hlb, hub]
      have hz : (δ : ℤ) * a * p₁ + J * δ ≤ δ * b * (p₂ + η) := by
        rw [← ha', ← hb']
        exact_mod_cast hnat
      have hz2 : (δ : ℤ) * J ≤ δ * (D + b * η) := by
        rw [hDe]
        linarith only [hz]
      have hz3 : (J : ℤ) ≤ D + b * η := le_of_mul_le_mul_left hz2 zδ
      linarith only [hz3, hbη, zAmη, hF3, hDle, zJ]
    · have hlb : Y.card * p₂ ≤ ∑ x ∈ Y, x := sum_ge (fun x hx => hp₂min x (hYF hx))
      have hub : ∑ x ∈ X, x ≤ X.card * (p₁ + η) :=
        sum_le (fun x hx => hd₁ p₁ hp₁F x (hXF hx))
      rw [hYc] at hlb
      rw [hXc] at hub
      have hnat : δ * b' * p₂ + J * δ ≤ δ * a' * (p₁ + η) := by linarith only [h, hlb, hub]
      have hz : (δ : ℤ) * b * p₂ + J * δ ≤ δ * a * (p₁ + η) := by
        rw [← ha', ← hb']
        exact_mod_cast hnat
      have hz2 : (δ : ℤ) * J ≤ δ * (-D + a * η) := by
        rw [hDe]
        linarith only [hz]
      have hz3 : (J : ℤ) ≤ -D + a * η := le_of_mul_le_mul_left hz2 zδ
      linarith only [hz3, haη, zAmη, hF3, hDneg, zJ]

theorem heavy {A C : Finset ℕ} {t x0 δ J N ρ η nc : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hC : C ⊆ A) (hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (ht : 1 ≤ t) (hδ : 1 ≤ δ)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hρ : 1 ≤ ρ) (hN : N ≤ ρ * J) (hη1 : 1 ≤ η) (hη : 8 * (16 * ρ * ρ + 1) * η ≤ J)
    (hnc : ((A \ C).image (· % δ)).card ≤ nc) :
    ∃ H : Finset ℕ, H ⊆ A \ C ∧ (∀ y ∈ H, ∀ y' ∈ H, 4 * y' ≤ 4 * y + J) ∧
      ((A \ C) \ H).card ≤ (N / η + 1) * nc * (δ * (16 * ρ * ρ + 1)) := by
  classical
  obtain ⟨fib, hfib⟩ : ∃ fib : ℕ → Finset ℕ, ∀ y, fib y =
      (A \ C).filter (fun y' => y' / η = y / η ∧ y' % δ = y % δ) := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H =
      (A \ C).filter (fun y => δ * (16 * ρ * ρ + 1) ≤ (fib y).card) := ⟨_, rfl⟩
  have hfibsub : ∀ y, fib y ⊆ A \ C := by
    intro y
    rw [hfib]
    exact 𝓈                    _ _
  have hfibcl : ∀ y, ∀ z ∈ fib y, z % δ = y % δ := by
    intro y z hz
    rw [hfib] at hz
    exact (𝒢.1                 hz).2.2
  have hfibself : ∀ y ∈ A \ C, y ∈ fib y := by
    intro y hy
    rw [hfib]
    exact 𝒢.2                 ⟨hy, rfl, rfl⟩
  have hfibdiam : ∀ y, ∀ z ∈ fib y, ∀ z' ∈ fib y, z' ≤ z + η := by
    intro y z hz z' hz'
    rw [hfib] at hz hz'
    have h1 := (𝒢.1                 hz).2.1
    have h2 := (𝒢.1                 hz').2.1
    have e1 := 𝔏               z η
    have e2 := 𝔏               z' η
    rw [h1] at e1
    rw [h2] at e2
    have hm := 𝕓          z' (show 0 < η by omega)
    have hz0 := 𝒿           (z % η)
    linarith only [e1, e2, hm, hz0]
  refine ⟨H, by rw [hH]; exact 𝓈                    _ _, ?_, ?_⟩
  · intro y hy y' hy'
    rw [hH] at hy hy'
    obtain ⟨hyD, hyc⟩ := 𝒢.1                 hy
    obtain ⟨hy'D, hy'c⟩ := 𝒢.1                 hy'
    have hloc := localize hadm hC hAN ht hδ habs hρ hN hη (hfibsub y) (hfibsub y')
      (hfibcl y) (hfibcl y') (hfibdiam y) (hfibdiam y') hyc hy'c
      y (hfibself y hyD) y' (hfibself y' hy'D)
    have h8 : 8 * 1 * η ≤ 8 * (16 * ρ * ρ + 1) * η :=
      𝒪                    η (𝒬                   8 (𝕁               1 _))
    omega
  · obtain ⟨g, hg⟩ : ∃ g : ℕ × ℕ → Finset ℕ, ∀ p, g p =
        ((A \ C) \ H).filter (fun y => y / η = p.1 ∧ y % δ = p.2) := ⟨_, fun _ => rfl⟩
    have hsub : (A \ C) \ H ⊆
        (𝒞            (N / η + 1) ×ˢ (A \ C).image (· % δ)).biUnion g := by
      intro y hy
      have hyD := (𝒲.1                hy).1
      have hyN := (hAN y (𝒲.1                hyD).1).2
      refine 𝔪.2                  ⟨(y / η, y % δ), 𝓇.2                 
        ⟨𝒯.2                (Nat.lt_succ_of_le (Nat.div_le_div_right hyN)),
          𝓠                       _ hyD⟩, ?_⟩
      rw [hg]
      exact 𝒢.2                 ⟨hy, rfl, rfl⟩
    have hgcard : ∀ p ∈ 𝒞            (N / η + 1) ×ˢ (A \ C).image (· % δ),
        (g p).card ≤ δ * (16 * ρ * ρ + 1) := by
      intro p _
      by_cases hemp : g p = ∅
      · rw [hemp, 𝔭                ]
        exact 𝒿           _
      · obtain ⟨y, hy⟩ := 𝕭.2                            hemp
        rw [hg] at hy
        obtain ⟨hyDH, hy1, hy2⟩ := 𝒢.1                 hy
        obtain ⟨hyD, hyH⟩ := 𝒲.1                hyDH
        have hlt : (fib y).card < δ * (16 * ρ * ρ + 1) := by
          by_contra h
          apply hyH
          rw [hH]
          exact 𝒢.2                 ⟨hyD, not_lt.1 h⟩
        have hgsub : g p ⊆ fib y := by
          intro z hz
          rw [hg] at hz
          obtain ⟨hzDH, hz1, hz2⟩ := 𝒢.1                 hz
          rw [hfib]
          exact 𝒢.2                 ⟨(𝒲.1                hzDH).1, by rw [hz1, hy1],
            by rw [hz2, hy2]⟩
        exact le_trans (𝒰                   hgsub) (le_of_lt hlt)
    have h1 := 𝒰                   hsub
    have h2 := 𝖂                               _ g _ hgcard
    have h3 : (𝒞            (N / η + 1) ×ˢ (A \ C).image (· % δ)).card ≤ (N / η + 1) * nc := by
      rw [𝓼                  , 𝓃                ]
      exact 𝒬                   _ hnc
    exact le_trans h1 (le_trans h2 (𝒪                    _ h3))

end OMA.DF.Heavy

set_option maxRecDepth 8000 in
 
lemma ord_final {A : Finset ℕ} {N : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (h4N : 4 * N ≤ A.card * (A.card + 3))
    (hk : 10 ^ 210 ≤ A.card)
    {C₀ : Finset ℕ} {x0 δ₀ : ℕ} (hC₀ : C₀ ⊆ A) (hC₀c : C₀.card = A.card / (4 * 10 ^ 6))
    (hδ₀ : 1 ≤ δ₀)
    (habs₀ : ∀ j : ℕ, 10 ^ 8 * j < C₀.card ^ 2 →
      ∃ T : Finset ℕ, T ⊆ C₀ ∧ T.card = 2 * (C₀.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * δ₀)
    {s : ℕ} (hs1 : A.card ≤ 10 * s) (hs2 : 4 * s ≤ 3 * A.card)
    (hs : ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ B : Finset ℕ, B ⊆ A ∧ 10 ^ 6 * (A.card - B.card) ≤ A.card ∧
      (∀ a ∈ B, ∀ b ∈ B, a % q = b % q) ∧
      ∀ κ : ℕ, 1 ≤ κ → κ + q ≤ B.card → ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ B → T₂ ⊆ B →
        T₁.card = κ → T₂.card = κ + q → ∑ x ∈ T₁, x < ∑ x ∈ T₂, x := by
  obtain ⟨L, hL⟩ : ∃ L, L = C₀.card := ⟨_, rfl⟩
  rw [← hL] at hC₀c habs₀
  have hL1 : 4 * 10 ^ 6 * L ≤ A.card := by rw [hC₀c]; exact 𝓾              _ _
  have hL2 : A.card < 4 * 10 ^ 6 * (L + 1) := by
    rw [hC₀c]; exact 𝔁                   _ (by norm_num)
  have hL3 : 10 ^ 203 ≤ L := by omega
  obtain ⟨J, hJdef⟩ : ∃ J, J = L ^ 2 / 10 ^ 8 := ⟨_, rfl⟩
  have hLL : 10 ^ 203 * 10 ^ 203 ≤ L * L := 𝓅              hL3 hL3
  have hsqL : L ^ 2 = L * L := sq L
  have hJ1 : 10 ^ 8 * J ≤ L * L := by rw [hJdef, hsqL]; exact 𝓾              _ _
  have hJ2 : L * L < 10 ^ 8 * (J + 1) := by
    rw [hJdef, hsqL]; exact 𝔁                   _ (by norm_num)
  have hJbig : 10 ^ 397 ≤ J := by omega
  have habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C₀ ∧ T.card = 2 * (L / 10 ^ 6) ∧
      ∑ x ∈ T, x = x0 + j * δ₀ := fun j hj => habs₀ j (by rw [hsqL]; omega)
  have hk5 : A.card ≤ 4010000 * L := by omega
  have hk6 : A.card + 3 ≤ 4020000 * L := by omega
  have hmul : A.card * (A.card + 3) ≤ (4010000 * L) * (4020000 * L) := 𝓅              hk5 hk6
  have hmul2 : (4010000 * L) * (4020000 * L) = 16120200000000 * (L * L) := by ring
  have hNJ : N ≤ 10 ^ 21 * J := by omega
  obtain ⟨η, hηdef⟩ : ∃ η, η = J / (8 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) := ⟨_, rfl⟩
  have hη : 8 * (16 * 10 ^ 21 * 10 ^ 21 + 1) * η ≤ J := by rw [hηdef]; exact 𝓾              _ _
  have hη2 : J < 8 * (16 * 10 ^ 21 * 10 ^ 21 + 1) * (η + 1) := by
    rw [hηdef]; exact 𝔁                   _ (by norm_num)
  have hη1 : 1 ≤ η := by omega
  have hX : N / η ≤ 16 * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1) := by
    apply Nat.div_le_of_le_mul
    omega
  have hK3 : (N / η + 1) * (2 * 10 ^ 21) *
      (4 * (2 * 10 ^ 21) * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) + 2 * 10 ^ 21 ≤ 10 ^ 175 := by
    have h1 : (N / η + 1) * (2 * 10 ^ 21) *
        (4 * (2 * 10 ^ 21) * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) ≤
        (16 * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1) + 1) * (2 * 10 ^ 21) *
        (4 * (2 * 10 ^ 21) * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) :=
      𝒪                    _ (𝒪                    _ (by omega))
    have h2 : (16 * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1) + 1) * (2 * 10 ^ 21) *
        (4 * (2 * 10 ^ 21) * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) + 2 * 10 ^ 21 ≤ 10 ^ 175 := by
      norm_num
    exact le_trans (𝓙                    h1 _) h2
  have hlog := log_small (Q := 10 ^ 40) (k := A.card)
    (le_trans (by norm_num) hk) (le_trans (by norm_num) hk)
  
  have hlogδ : Nat.log 2 δ₀ < 3 * (Nat.log 2 A.card + 1) := by
    obtain ⟨T, hTC, hTc, hTs⟩ := habs (J - 1) (by omega)
    have h1 : ∑ x ∈ T, x ≤ T.card * N := by
      calc ∑ x ∈ T, x ≤ ∑ _x ∈ T, N := 𝒻                 fun x hx => (hAN x (hC₀ (hTC hx))).2
        _ = T.card * N := by simp
    have h2 : δ₀ ≤ (J - 1) * δ₀ := 𝔣                      _ (by omega)
    have h3 : T.card ≤ A.card := 𝒰                   (hTC.trans hC₀)
    have h4 : N ≤ A.card * A.card := by
      have : A.card * (A.card + 3) ≤ A.card * (4 * A.card) := 𝒬                   _ (by omega)
      have e : A.card * (4 * A.card) = 4 * (A.card * A.card) := by ring
      omega
    have h5 : δ₀ ≤ A.card ^ 3 := by
      calc δ₀ ≤ ∑ x ∈ T, x := by omega
        _ ≤ T.card * N := h1
        _ ≤ A.card * (A.card * A.card) := 𝓅              h3 h4
        _ = A.card ^ 3 := by ring
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.log 2 A.card + 1 := ⟨_, rfl⟩
    have e1 : A.card < 2 ^ m := by rw [hm]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have e2 : A.card ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left e1 (by norm_num)
    have e3 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, 𝓋           ]
    rw [e3] at e2
    rw [← hm]
    exact Nat.log_lt_of_lt_pow (Nat.ne_of_gt hδ₀) (lt_of_le_of_lt h5 e2)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Nat.log 2 A.card + 1 := ⟨_, rfl⟩
  rw [← hlam] at hlogδ
  have hnum : (2 : ℕ) * 10 ^ 21 * 10 ^ 175 = 2 * 10 ^ 196 := by norm_num
  obtain ⟨q, hq, B, hBA, hBc, hBcl, hBord⟩ := main_lemma (A := A) (N := N) (s := s)
    (ρ := 10 ^ 21) (η := η) (Jst := J) (nst := 10 ^ 175)
    (Cmax := L + 12 * 10 ^ 21 * lam) (tmax := 2 * (L / 10 ^ 6) + 6 * 10 ^ 21 * lam)
    hadm hAN (by norm_num) hNJ (by omega) hη1 hη hK3 (by omega) (by omega) (by omega)
    (fun C t x0 δ J hC hδ habs hN ht1 hbig =>
      OMA.DF.Count.few_classes hC habs hs hN hδ ht1 hbig)
    (fun C t x0 δ J e₁ e₂ hC hδ habs hN htK hbig he₁ he₂ hne hn₁ hn₂ =>
      OMA.DF.Count.small_order hC habs hs hN hδ htK hbig he₁ he₂ hne hn₁ hn₂)
    (fun C t x0 δ J E₁ E₂ e₁ e₂ h o w hδ habs hE₁ hE₂ h₁ h₂ hne hh ho hc₁ hc₂ hw hJ =>
      OMA.DF.Merge.merge hδ habs hE₁ hE₂ h₁ h₂ hne hh ho hc₁ hc₂ hw hJ)
    (fun δ J h o w ho hh1 hw hJ ho2 =>
      OMA.DF.Merge.merge_size (by rw [ho]; exact 𝔬           (by omega) hh1) ho hw hJ ho2)
    (fun C t x0 δ J nc hC ht hδ habs hN hη' hnc =>
      OMA.DF.Heavy.heavy hadm hC hAN ht hδ habs (by norm_num) hN hη1 hη' hnc)
    δ₀ C₀ (2 * (L / 10 ^ 6)) x0 J hC₀ (by omega) hδ₀ habs le_rfl (by omega) (by omega)
  refine ⟨q, hq, B, hBA, ?_, hBcl, fun κ hκ _ T₁ T₂ h1 h2 c1 c2 => hBord κ hκ T₁ T₂ h1 h2 c1 c2⟩
  have hcard := 𝓖                                  hBA
  omega

theorem main : H1 → H2 → OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.H1 := by
  intro hAbs hSS
  obtain ⟨N₁, hN₁⟩ := hAbs
  obtain ⟨N₂, hN₂⟩ := hSS
  refine ⟨max (max N₁ N₂) (10 ^ 210 * 10 ^ 210), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 10 ^ 210 * 10 ^ 210 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 10 ^ 210 ≤ A.card := by
    have hQ : 4 ≤ 10 ^ 210 := by norm_num
    generalize (10 : ℕ) ^ 210 = Q at hN3 hQ ⊢
    by_contra hc
    have h1 : A.card * (A.card + 3) ≤ Q * (2 * Q) := 𝓅              (by omega) (by omega)
    have h2 : Q * (2 * Q) = 2 * (Q * Q) := by ring
    have h3 : 1 ≤ Q * Q := 𝔬           (by omega) (by omega)
    omega
  have hA' : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := fun x hx => hA (𝓀.mpr              hx)
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact 𝓲.mp                 (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, 𝓐.mpr                 h1, rfl, rfl⟩ ⟨T₂, 𝓐.mpr                 h2, rfl, heq.symm⟩
  obtain ⟨C, hC, x0, δ, hCc, hδ, habs⟩ := hN₁ N hN1 A hA hadm h4N
  obtain ⟨s, hs1, hs2, hs⟩ := hN₂ N hN2 A hA hadm h4N
  exact ord_final hadmF hA' h4N hk hC hCc hδ habs hs1 hs2 hs

end OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1
end

section
namespace CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1
section
namespace OMA.DF.Prop2

open Finset

lemma packing {A : Finset ℕ} {N : ℕ} (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (I : Finset ℕ) (t : ℕ) (hI : ∀ s ∈ I, 1 ≤ s ∧ s ≤ t) :
    ∑ s ∈ I, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s A))).card ≤ t * N := by
  have hS_sub : ∀ r ∈ I, (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   r A)) ⊆ 𝔀          1 (t * N) := by
    intro r hr s hs
    have hr' := hI r hr
    obtain ⟨T, hT, rfl⟩ := 𝒦.mp                hs
    rw [𝒳                      ] at hT
    have hTne : T.Nonempty := 𝓌.mp               (by omega)
    obtain ⟨x₀, hx₀⟩ := hTne
    have h1 : 1 ≤ ∑ x ∈ T, x := by
      have hx1 : 1 ≤ x₀ := (hsub (𝓀.mpr              (hT.1 hx₀))).1
      exact le_trans hx1 (𝓩                    (f := fun x => x) (fun _ _ => 𝒿           _) hx₀)
    have h2 : ∑ x ∈ T, x ≤ t * N := calc
      ∑ x ∈ T, x ≤ ∑ _x ∈ T, N :=
        𝒻                 fun x hx => (hsub (𝓀.mpr              (hT.1 hx))).2
      _ = T.card * N := by simp
      _ = r * N := by rw [hT.2]
      _ ≤ t * N := 𝒪                    N hr'.2
    exact 𝓮.mpr              ⟨h1, h2⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint (fun r => (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   r A))) := by
    intro r hr s hs hrs
    have hr' := hI r hr
    have hs' := hI s hs
    refine 𝒸.mpr                    fun x hxr hxs => ?_
    obtain ⟨T₁, hT₁, rfl⟩ := 𝒦.mp                hxr
    obtain ⟨T₂, hT₂, hsum⟩ := 𝒦.mp                hxs
    rw [𝒳                      ] at hT₁ hT₂
    exact hadm T₁ T₂ hT₁.1 hT₂.1 (by omega) (by omega) (by rw [hT₁.2, hT₂.2]; exact hrs)
      hsum.symm
  rw [← 𝓬                   hdisj]
  calc (I.biUnion (fun r => (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   r A)))).card
    _ ≤ (𝔀          1 (t * N)).card := 𝒰                   (𝓗.mpr                     hS_sub)
    _ = t * N := by simp

lemma sum_range_quad (K : ℤ) (t : ℕ) :
    6 * ∑ s ∈ 𝒞            (t + 1), ((s : ℤ) * (K - s)) =
      3 * K * t * (t + 1) - t * (t + 1) * (2 * t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [𝓶                    , mul_add, ih]
    push_cast
    ring

lemma sum_Ico_quad (q : ℕ) (hq : 1 ≤ q) :
    6 * ∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1), ((s : ℤ) * (20 * (q : ℤ) - s)) =
      6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6 := by
  rw [𝕟                     _ (by omega : 2 * q + 2 ≤ 15 * q + 1), mul_sub,
    sum_range_quad, sum_range_quad]
  push_cast
  ring

theorem prop1_explicit {N : ℕ} (hN : 10 ^ 8 ≤ N) {A : Finset ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hcard : 9604 * N ≤ 2500 * A.card ^ 2) :
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 144 * (s * (A.card - s)) := by
  by_contra hcon
  have hall : ∀ s : ℕ, A.card ≤ 10 * s → 4 * s ≤ 3 * A.card →
      144 * (s * (A.card - s)) ≤ 100 * ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s A))).card := by
    intro s h1 h2
    by_contra h3
    exact hcon ⟨s, h1, h2, not_le.mp h3⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card = k := ⟨_, rfl⟩
  rw [hk] at hall hcard
  obtain ⟨q, hq⟩ : ∃ q, k / 20 = q := ⟨_, rfl⟩
  have hk1 : 20 * q ≤ k := by omega
  have hk2 : k ≤ 20 * q + 19 := by omega
  have hklarge : 14020 ≤ k := by
    by_contra hlt
    have hlt' : k ≤ 14019 := by omega
    have : k ^ 2 ≤ 14019 ^ 2 := 𝔮                   hlt' 2
    omega
  have hq700 : 700 ≤ q := by omega
  have hpack := packing hsub hadm (𝒶          (2 * q + 2) (15 * q + 1)) (15 * q) (by
    intro s hs
    rw [𝓊             ] at hs
    omega)
  have hterm : ∀ s ∈ 𝒶          (2 * q + 2) (15 * q + 1),
      144 * (s * (20 * q - s)) ≤ 100 * ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s A))).card := by
    intro s hs
    rw [𝓊             ] at hs
    refine le_trans ?_ (hall s (by omega) (by omega))
    exact 𝒬                   144 (𝒬                   s (by omega))
  have hsum : 144 * ∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1), (s * (20 * q - s)) ≤
      100 * (15 * q * N) := by
    calc 144 * ∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1), (s * (20 * q - s))
        = ∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1), 144 * (s * (20 * q - s)) :=
          𝓭              _ _ _
      _ ≤ ∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1), 100 * ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s A))).card :=
          𝒻                 hterm
      _ = 100 * ∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1), ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s A))).card :=
          (𝓭              _ _ _).symm
      _ ≤ 100 * (15 * q * N) := 𝒬                   100 hpack
  have hcast : ((∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1), (s * (20 * q - s)) : ℕ) : ℤ) =
      ∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1), ((s : ℤ) * (20 * (q : ℤ) - s)) := by
    rw [Nat.cast_sum]
    refine 𝔄                rfl fun s hs => ?_
    rw [𝓊             ] at hs
    rw [Nat.cast_mul, 𝔟            (by omega)]
    push_cast
    ring
  have hquad := sum_Ico_quad q (by omega)
  have hsumZ : (144 : ℤ) * ∑ s ∈ 𝒶          (2 * q + 2) (15 * q + 1),
      ((s : ℤ) * (20 * (q : ℤ) - s)) ≤ 100 * (15 * q * N) := by
    rw [← hcast]
    exact_mod_cast hsum
  have hcardZ : (9604 : ℤ) * N ≤ 2500 * (k : ℤ) ^ 2 := by exact_mod_cast hcard
  have hk2Z : (k : ℤ) ≤ 20 * q + 19 := by exact_mod_cast hk2
  have hqZ : (700 : ℤ) ≤ q := by exact_mod_cast hq700
  have hNZ : (0 : ℤ) ≤ N := 𝔵                  N
  have hkZ : (0 : ℤ) ≤ k := 𝔵                  k
  have h1 : (144 : ℤ) * (6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6) ≤
      9000 * q * N := by
    rw [← hquad]
    linarith
  have hksq : (k : ℤ) ^ 2 ≤ (20 * (q : ℤ) + 19) ^ 2 := by nlinarith
  have h2 : (9604 : ℤ) * (9000 * q * N) ≤ 9000 * q * (2500 * (20 * (q : ℤ) + 19) ^ 2) := by
    have hq0 : (0 : ℤ) ≤ 9000 * q := by linarith
    have : (9604 : ℤ) * N ≤ 2500 * (20 * (q : ℤ) + 19) ^ 2 := by linarith
    nlinarith
  have h3 : (9604 : ℤ) * (144 * (6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6)) ≤
      9000 * q * (2500 * (20 * (q : ℤ) + 19) ^ 2) := by linarith
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
  have hq3 : 700 * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by nlinarith
  nlinarith

lemma sums_mono {C C' : Finset ℕ} (h : C ⊆ C') (s : ℕ) : (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s C)) ⊆ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s C')) :=
  𝓍                         (𝕪                        h)

lemma exists_enum (A : Finset ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ A = (𝒞            A.card).image f := by
  induction A using 𝔔                       with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a A hmax ih =>
    obtain ⟨f, hf, hA⟩ := ih
    have ha : a ∉ A := fun h => (hmax a h).false
    have hfA : ∀ i, i < A.card → f i < a := by
      intro i hi
      apply hmax
      rw [hA]
      exact 𝓠                       f (𝒯.mpr                hi)
    refine ⟨fun i => if i < A.card then f i else a + (i - A.card), ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact hf hij
      · have := hfA i h1
        omega
      · omega
      · omega
    · rw [𝒷                            ha, 𝕨                   , 𝕷                  ]
      have e1 : (if A.card < A.card then f A.card else a + (A.card - A.card)) = a := by simp
      have e2 : (𝒞            A.card).image
          (fun i => if i < A.card then f i else a + (i - A.card)) =
          (𝒞            A.card).image f := by
        refine 𝕸                  fun i hi => ?_
        have hi' : i < A.card := 𝒯.mp                hi
        simp [hi']
      rw [e1, e2, ← hA]

lemma bottom_le {f : ℕ → ℕ} (hf : Monotone f) : ∀ (s : ℕ) (U : Finset ℕ) (i : ℕ),
    U.card = s → (∀ u ∈ U, i ≤ u) → ∑ j ∈ 𝒞            s, f (i + j) ≤ ∑ u ∈ U, f u := by
  intro s
  induction s with
  | zero => intro U i _ _; simp
  | succ s ih =>
    intro U i hU hlow
    have hne : U.Nonempty := 𝓌.mp               (by omega)
    have hmem := 𝕲               U hne
    have hsub : U ⊆ 𝔀          i (U.max' hne) := fun u hu =>
      𝓮.mpr              ⟨hlow u hu, 𝕳              U u hu⟩
    have hc := 𝒰                   hsub
    rw [𝔡           , hU] at hc
    have h1 : f (i + s) ≤ f (U.max' hne) := hf (by omega)
    have h2 := ih (U.erase (U.max' hne)) i (by rw [𝓆                        hmem, hU]; rfl)
      (fun u hu => hlow u (𝓉                       hu))
    rw [𝓶                    , ← 𝓪                    U f hmem]
    omega

lemma top_ge {f : ℕ → ℕ} (hf : Monotone f) : ∀ (s : ℕ) (U : Finset ℕ) (e : ℕ),
    U.card = s → (∀ u ∈ U, u < e) → ∑ u ∈ U, f u ≤ ∑ j ∈ 𝒞            s, f (e - s + j) := by
  intro s
  induction s with
  | zero => intro U e hU _; simp [𝔧.mp                   hU]
  | succ s ih =>
    intro U e hU hup
    have hne : U.Nonempty := 𝓌.mp               (by omega)
    have hmem := 𝓴               U hne
    have hsub : U ⊆ 𝒶          (U.min' hne) e := fun u hu =>
      𝓊.mpr              ⟨𝓹              U u hu, hup u hu⟩
    have hc := 𝒰                   hsub
    rw [𝓷           , hU] at hc
    have h1 : f (U.min' hne) ≤ f (e - (s + 1) + 0) := hf (by omega)
    have h2 := ih (U.erase (U.min' hne)) e (by rw [𝓆                        hmem, hU]; rfl)
      (fun u hu => hup u (𝓉                       hu))
    have h3 : ∑ j ∈ 𝒞            s, f (e - (s + 1) + (j + 1)) =
        ∑ j ∈ 𝒞            s, f (e - s + j) :=
      𝔄                rfl fun j _ => by
        have : e - (s + 1) + (j + 1) = e - s + j := by omega
        rw [this]
    rw [𝕚                     , h3, ← 𝓪                    U f hmem]
    omega

lemma sums_blk_bounds {f : ℕ → ℕ} (hf : StrictMono f) {i m s x : ℕ}
    (hx : x ∈ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          i (i + m))))))) :
    ∑ j ∈ 𝒞            s, f (i + j) ≤ x ∧ x ≤ ∑ j ∈ 𝒞            s, f (i + m - s + j) := by
  obtain ⟨T, hT, rfl⟩ := 𝒦.mp                hx
  rw [𝒳                      ] at hT
  obtain ⟨U, hU, rfl⟩ := 𝕡.mp                       hT.1
  have hcard : U.card = s := by
    rw [← hT.2, 𝓏                              U hf.injective]
  rw [𝔰                (fun _ _ _ _ h => hf.injective h)]
  exact ⟨bottom_le hf.monotone s U i hcard (fun u hu => (𝓊.mp              (hU hu)).1),
    top_ge hf.monotone s U (i + m) hcard (fun u hu => (𝓊.mp              (hU hu)).2)⟩

lemma shift_le {f : ℕ → ℕ} (hf : Monotone f) {a b : ℕ} (h : a ≤ b) (s : ℕ) :
    ∑ j ∈ 𝒞            s, f (a + j) ≤ ∑ j ∈ 𝒞            s, f (b + j) :=
  𝒻                 fun j _ => hf (by omega)

lemma shift_lt {f : ℕ → ℕ} (hf : StrictMono f) {a b : ℕ} (h : a < b) {s : ℕ} (hs : 0 < s) :
    ∑ j ∈ 𝒞            s, f (a + j) < ∑ j ∈ 𝒞            s, f (b + j) :=
  𝕜                             (𝔑.mpr                         (by omega))
    fun j _ => hf (by omega)

lemma compl_card (C : Finset ℕ) (s t : ℕ) (h : C.card = s + t) :
    ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   t C))).card ≤ ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s C))).card := by
  have hsub : (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   t C)) ⊆ ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s C))).image (fun x => (∑ c ∈ C, c) - x) := by
    intro y hy
    obtain ⟨T, hT, rfl⟩ := 𝒦.mp                hy
    rw [𝒳                      ] at hT
    refine 𝒦.mpr                ⟨∑ x ∈ C \ T, x, 𝒦.mpr                ⟨C \ T, ?_, rfl⟩, ?_⟩
    · rw [𝒳                      ]
      refine ⟨𝓫                  , ?_⟩
      rw [𝔍                           hT.1, h, hT.2]
      omega
    · have := 𝔯                (f := fun x => x) hT.1
      omega
  exact (𝒰                   hsub).trans 𝓘                   

lemma exists_small (n : ℕ) (g : ℕ → ℕ) (X : ℕ) (hn : 0 < n)
    (h : ∑ l ∈ 𝒞            n, g l ≤ X) : ∃ l, l < n ∧ n * g l ≤ X := by
  obtain ⟨l, hl, hmin⟩ := 𝔖                       (𝒞            n) g
    (𝔑.mpr                         (by omega))
  refine ⟨l, 𝒯.mp                hl, le_trans ?_ h⟩
  calc n * g l = ∑ _l' ∈ 𝒞            n, g l := by simp
    _ ≤ ∑ l' ∈ 𝒞            n, g l' := 𝒻                 hmin

lemma almost_disjoint_count {f : ℕ → ℕ} (hf : StrictMono f) (s n k : ℕ)
    (hk : 4 * n + s ≤ k) :
    ∑ l ∈ 𝒞            n, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          (4 * l) ((4 * l) + (s + 4)))))))).card ≤
      ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          0 (0 + k))))))).card + n := by
  set D : ℕ → Finset ℕ := fun l => ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          (4 * l) ((4 * l) + (s + 4)))))))).erase
    (∑ j ∈ 𝒞            s, f (4 * l + (s + 4) - s + j)) with hD
  have key : ∀ l l', l < l' → Disjoint (D l) (D l') := by
    intro l l' hll
    refine 𝒸.mpr                    fun x hx hx' => ?_
    rw [hD] at hx hx'
    dsimp only at hx hx'
    have h1 := (sums_blk_bounds hf (𝓉                       hx)).2
    have h1' := 𝕮                      hx
    have h2 := (sums_blk_bounds hf (𝓉                       hx')).1
    have h3 := shift_le hf.monotone (by omega : 4 * l + (s + 4) - s ≤ 4 * l') s
    omega
  have hdisj : ((𝒞            n : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro l _ l' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key l l' h
    · exact (key l' l h).symm
  have hsub : (𝒞            n).biUnion D ⊆ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          0 (0 + k)))))) := by
    refine 𝓗.mpr                     fun l hl => ?_
    have hl' := 𝒯.mp                hl
    refine (𝔥                   _ _).trans (sums_mono ?_ s)
    refine 𝓍                         (𝓧                     (𝒿           _) (by omega))
  have hcard := 𝒰                   hsub
  rw [𝓬                   hdisj] at hcard
  calc ∑ l ∈ 𝒞            n, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          (4 * l) ((4 * l) + (s + 4)))))))).card
      ≤ ∑ l ∈ 𝒞            n, ((D l).card + 1) :=
        𝒻                 fun l _ => by
          have := 𝕩                              (s := (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          (4 * l) ((4 * l) + (s + 4))))))))
            (a := ∑ j ∈ 𝒞            s, f (4 * l + (s + 4) - s + j))
          rw [hD]
          dsimp only
          omega
    _ = ∑ l ∈ 𝒞            n, (D l).card + n := by
        rw [𝓑                     ]
        simp
    _ ≤ ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          0 (0 + k))))))).card + n := 𝓙                    hcard n

lemma disjoint_count {f : ℕ → ℕ} (hf : StrictMono f) (i L M : ℕ) (hL : 4 ≤ L) :
    ∑ m ∈ 𝒞            M, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (i + m * L) ((i + m * L) + L))))))).card ≤
      ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          i (i + (M * L)))))))).card := by
  have key : ∀ m m', m < m' → Disjoint ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (i + m * L) ((i + m * L) + L)))))))
      ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (i + m' * L) ((i + m' * L) + L))))))) := by
    intro m m' hmm
    refine 𝒸.mpr                    fun x hx hx' => ?_
    have h1 := (sums_blk_bounds hf hx).2
    have h2 := (sums_blk_bounds hf hx').1
    have h4 : (m + 1) * L ≤ m' * L := 𝒪                    L hmm
    rw [𝓰           ] at h4
    have h3 := shift_lt hf (by omega : i + m * L + L - 4 < i + m' * L) (by omega : 0 < 4)
    omega
  have hdisj : ((𝒞            M : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (i + m * L) ((i + m * L) + L))))))) := by
    intro m _ m' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m m' h
    · exact (key m' m h).symm
  have hsub : (𝒞            M).biUnion (fun m => (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (i + m * L) ((i + m * L) + L))))))) ⊆
      (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          i (i + (M * L))))))) := by
    refine 𝓗.mpr                     fun m hm => ?_
    have hm' := 𝒯.mp                hm
    have h4 : (m + 1) * L ≤ M * L := 𝒪                    L hm'
    rw [𝓰           ] at h4
    refine sums_mono ?_ 4
    exact 𝓍                         (𝓧                     (by omega) (by omega))
  have hcard := 𝒰                   hsub
  rw [𝓬                   hdisj] at hcard
  exact hcard

theorem prop2_core (A : Finset ℕ) (s L : ℕ) (hk : 8000 ≤ A.card) (h1 : A.card ≤ 10 * s)
    (h2 : 4 * s ≤ 3 * A.card)
    (h3 : 100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card <
      144 * (s * (A.card - s)))
    (hL1 : 1 ≤ L) (hL : 2000 * L ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L := by
  by_cases hL4 : L < 4
  · obtain ⟨B, hB, hBc⟩ := 𝒴                            (by omega : L ≤ A.card)
    refine ⟨B, hB, hBc, ?_⟩
    have : B.powersetCard 4 = ∅ := 𝕫.mpr                            (by omega)
    rw [this]
    simp
    omega
  obtain ⟨f, hf, hA⟩ := exists_enum A
  obtain ⟨k, hkdef⟩ : ∃ k, A.card = k := ⟨_, rfl⟩
  rw [hkdef] at hk h1 h2 h3 hL hA
  have hA' : A = (𝒥            f (𝒶          0 (0 + k))) := by
    rw [hA, 𝕧                  ]
    rw [Nat.zero_add]
  obtain ⟨n, hn⟩ : ∃ n, (k - s) / 4 = n := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, (s + 4) / L = M := ⟨_, rfl⟩
  have hn1 : 4 * n ≤ k - s := by omega
  have hn2 : k - s ≤ 4 * n + 3 := by omega
  have hn3 : 499 ≤ n := by omega
  have hML : M * L ≤ s + 4 := by
    rw [← hM]
    exact 𝔂                   _ _
  have hML2 : s + 4 < M * L + L := by
    rw [← hM]
    have := 𝔏               (s + 4) L
    have hmod := 𝕓          (s + 4) (by omega : 0 < L)
    have e : (s + 4) / L * L = L * ((s + 4) / L) := 𝓋            _ _
    omega
  have hM1 : 0 < M := by
    rw [← hM]
    exact Nat.div_pos (by omega) (by omega)
  
  have hcount := almost_disjoint_count hf s n k (by omega)
  have hcompl : ∑ l ∈ 𝒞            n, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (4 * l) ((4 * l) + (s + 4)))))))).card ≤
      ∑ l ∈ 𝒞            n, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s ((𝒥            f (𝒶          (4 * l) ((4 * l) + (s + 4)))))))).card := by
    refine 𝒻                 fun l _ => compl_card _ s 4 ?_
    rw [𝓏                              _ hf.injective, 𝓷           ]
    omega
  obtain ⟨l, hl, hlc⟩ := exists_small n _ _ (by omega) (hcompl.trans hcount)
  
  have hcount2 := disjoint_count hf (4 * l) L M (by omega)
  have hsub2 : (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (4 * l) ((4 * l) + (M * L))))))) ⊆ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (4 * l) ((4 * l) + (s + 4))))))) :=
    sums_mono (𝓍                         (𝓧                     (le_refl _) (by omega))) 4
  obtain ⟨m, hm, hmc⟩ := exists_small M _ _ hM1
    (hcount2.trans (𝒰                   hsub2))
  have h4 : (m + 1) * L ≤ M * L := 𝒪                    L hm
  rw [𝓰           ] at h4
  refine ⟨(𝒥            f (𝒶          (4 * l + m * L) ((4 * l + m * L) + L))), ?_, ?_, ?_⟩
  · rw [hA']
    exact 𝓍                         (𝓧                     (𝒿           _) (by omega))
  · rw [𝓏                              _ hf.injective, 𝓷           ]
    omega
  · rw [← hA'] at hlc
    obtain ⟨X, hX⟩ : ∃ X, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s A))).card = X := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (4 * l) ((4 * l) + (s + 4)))))))).card = c := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c', ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 ((𝒥            f (𝒶          (4 * l + m * L) ((4 * l + m * L) + L))))))).card = c' := ⟨_, rfl⟩
    change 100 * ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   s A))).card < _ at h3
    rw [hX] at h3 hlc
    rw [hc] at hlc hmc
    rw [hc'] at hmc ⊢
    by_contra hcon
    have hcon' : 58 * L ≤ 10 * c' := by omega
    have ha : M * (58 * L) ≤ M * (10 * c') := 𝒬                   M hcon'
    have hb : 58 * (M * L) ≤ 10 * c := by nlinarith
    have hb2 : 5771 * s + 29000 ≤ 1000 * c := by omega
    have hsD : s * (k - s) ≤ s * (4 * n + 3) := 𝒬                   s hn2
    have hd : n * (5771 * s + 29000) ≤ n * (1000 * c) := 𝒬                   n hb2
    have he : 499 * s ≤ n * s := 𝒪                    s hn3
    nlinarith

theorem prop2_explicit {N : ℕ} (hN : 10 ^ 8 ≤ N) {A : Finset ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hcard : 9604 * N ≤ 2500 * A.card ^ 2) {L : ℕ} (hL1 : 1 ≤ L) (hL : 2000 * L ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L := by
  obtain ⟨s, h1, h2, h3⟩ := prop1_explicit hN hsub hadm hcard
  have hk : 8000 ≤ A.card := by
    by_contra hlt
    have hlt' : A.card ≤ 7999 := by omega
    have : A.card ^ 2 ≤ 7999 ^ 2 := 𝔮                   hlt' 2
    omega
  exact prop2_core A s L hk h1 h2 h3 hL1 hL

theorem prop2 : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    (∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x) →
    9604 * N ≤ 2500 * A.card ^ 2 →
    ∀ L : ℕ, 1 ≤ L → 2000 * L ≤ A.card →
      ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
        10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L :=
  ⟨10 ^ 8, fun _ hN _ hsub hadm hcard _ hL1 hL => prop2_explicit hN hsub hadm hcard hL1 hL⟩

end OMA.DF.Prop2

namespace OMA.Freiman3k4

open Finset
open scoped Pointwise

lemma pigeon (B : Finset ℤ) (lo hi : ℤ) (hle : lo ≤ hi) (hB : ∀ x ∈ B, lo ≤ x ∧ x ≤ hi)
    (hcard : hi - lo + 1 < 2 * (B.card : ℤ)) : lo + hi ∈ B + B := by
  classical
  have h1 : B ⊆ Icc lo hi := fun x hx => mem_Icc.2 (hB x hx)
  have h2 : B.image (fun x => lo + hi - x) ⊆ Icc lo hi := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := hB x hx
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have h3 : (B.image (fun x => lo + hi - x)).card = B.card :=
    card_image_of_injective _ (fun x y h => by
      have h' : lo + hi - x = lo + hi - y := h
      omega)
  have h4 : (Icc lo hi).card < B.card + (B.image (fun x => lo + hi - x)).card := by
    have hI := 𝔇            lo hi
    omega
  obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card h1 h2 h4
  obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
  obtain ⟨x, hx, hxz⟩ := mem_image.1 hz2
  exact mem_add.2 ⟨z, hz1, x, hx, by omega⟩

lemma count_succ (A : Finset ℤ) (u s : ℤ) (hs : s ∈ A) (hus : u < s)
    (hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t) :
    (A.filter (fun a => a ≤ s)).card = (A.filter (fun a => a ≤ u)).card + 1 := by
  have h : A.filter (fun a => a ≤ s) = insert s (A.filter (fun a => a ≤ u)) := by
    ext t
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hgap t h1 with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl (le_antisymm h2 h)
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hs, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [h, card_insert_of_notMem]
  simp only [mem_filter, not_and, not_le]
  intro _
  exact hus

lemma count_pred (A : Finset ℤ) (u s : ℤ) (hu : u ∈ A) (hus : u < s)
    (hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t) :
    (A.filter (fun a => u ≤ a)).card = (A.filter (fun a => s ≤ a)).card + 1 := by
  have h : A.filter (fun a => u ≤ a) = insert u (A.filter (fun a => s ≤ a)) := by
    ext t
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hgap t h1 with h | h
      · exact Or.inl (le_antisymm h h2)
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hu, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [h, card_insert_of_notMem]
  simp only [mem_filter, not_and, not_le]
  intro _
  exact hus

lemma count_ge (A : Finset ℤ) (x : ℤ) (hx : x ∈ A) :
    (A.filter (fun a => a ≤ x)).card + (A.filter (fun a => x ≤ a)).card = A.card + 1 := by
  have h1 : A.filter (fun a => x ≤ a) = insert x (A.filter (fun a => ¬ a ≤ x)) := by
    ext t
    simp only [mem_filter, mem_insert, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hx, le_rfl⟩
      · exact ⟨h1, le_of_lt h2⟩
  have h2 : x ∉ A.filter (fun a => ¬ a ≤ x) := by simp
  rw [h1, card_insert_of_notMem h2]
  have h3 := card_filter_add_card_filter_not (s := A) (fun a => a ≤ x)
  omega

lemma descent (A : Finset ℤ) (x x' v : ℤ) (hx : x ∈ A) (hx' : x' ∈ A)
    (h1 : v < x - 2 * ((A.filter (fun a => a ≤ x)).card : ℤ))
    (h2 : x' - 2 * ((A.filter (fun a => a ≤ x')).card : ℤ) ≤ v) (hlt : x < x') :
    ∃ u ∈ A, u + 1 ∈ A ∧ x ≤ u ∧ u + 1 ≤ x' ∧
      u - 2 * ((A.filter (fun a => a ≤ u)).card : ℤ) = v + 1 ∧
      (u + 1) - 2 * ((A.filter (fun a => a ≤ u + 1)).card : ℤ) = v := by
  classical
  have hxP : x ∈ A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ)) :=
    mem_filter.2 ⟨hx, le_of_lt hlt, h1⟩
  have hPne : (A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ))).Nonempty :=
    ⟨x, hxP⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ))).max' hPne :=
    ⟨_, rfl⟩
  have huP := max'_mem _ hPne
  rw [← hu] at huP
  obtain ⟨huA, hux', huv⟩ := mem_filter.1 huP
  have hxu : x ≤ u := by rw [hu]; exact le_max' _ _ hxP
  have hune : u ≠ x' := by
    intro e
    rw [e] at huv
    omega
  have hult : u < x' := lt_of_le_of_ne hux' hune
  have hQne : (A.filter (fun t => u < t)).Nonempty := ⟨x', mem_filter.2 ⟨hx', hult⟩⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (A.filter (fun t => u < t)).min' hQne := ⟨_, rfl⟩
  have hsQ := min'_mem _ hQne
  rw [← hs] at hsQ
  obtain ⟨hsA, hus⟩ := mem_filter.1 hsQ
  have hsx' : s ≤ x' := by rw [hs]; exact min'_le _ _ (mem_filter.2 ⟨hx', hult⟩)
  have hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t := by
    intro t ht
    by_cases h : t ≤ u
    · exact Or.inl h
    · right
      rw [hs]
      exact min'_le _ _ (mem_filter.2 ⟨ht, not_le.1 h⟩)
  have hcs := count_succ A u s hsA hus hgap
  have hsnot : ¬ (v < s - 2 * ((A.filter (fun a => a ≤ s)).card : ℤ)) := by
    intro h
    have : s ≤ u := by
      rw [hu]
      exact le_max' _ _ (mem_filter.2 ⟨hsA, hsx', h⟩)
    omega
  have hs1 : s = u + 1 := by omega
  rw [hs1] at hsA hcs hsnot hsx'
  exact ⟨u, huA, hsA, hxu, hsx', by omega, by omega⟩

lemma easy_bound (A : Finset ℤ) (a0 M : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hmin : ∀ x ∈ A, a0 ≤ x) (hmax : ∀ x ∈ A, x ≤ M)
    (hw : M - a0 + 3 ≤ 2 * (A.card : ℤ)) :
    M - a0 + (A.card : ℤ) ≤ ((A + A).card : ℤ) := by
  classical
  have key : ∀ t, a0 ≤ t → t ≤ M → t ∉ A → a0 + t ∈ A + A ∨ t + M ∈ A + A := by
    intro t h1 h2 ht
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have e1 : 2 * ((A.filter (fun a => a ≤ t)).card : ℤ) ≤ t - a0 + 1 := by
      by_contra hlt
      rw [not_le] at hlt
      have := pigeon (A.filter (fun a => a ≤ t)) a0 t h1
        (fun x hx => ⟨hmin x (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩) hlt
      exact hc1 (add_subset_add (filter_subset _ _) (filter_subset _ _) this)
    have e2 : 2 * ((A.filter (fun a => ¬ a ≤ t)).card : ℤ) ≤ M - t + 1 := by
      by_contra hlt
      rw [not_le] at hlt
      have := pigeon (A.filter (fun a => ¬ a ≤ t)) t M h2
        (fun x hx => ⟨by have := (mem_filter.1 hx).2; omega, hmax x (mem_filter.1 hx).1⟩) hlt
      exact hc2 (add_subset_add (filter_subset _ _) (filter_subset _ _) this)
    have e3 := card_filter_add_card_filter_not (s := A) (fun a => a ≤ t)
    omega
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ, ∀ t, f t = if a0 + t ∈ A + A then a0 + t else t + M :=
    ⟨_, fun _ => rfl⟩
  have h00 : a0 + a0 ∈ A + A := add_mem_add ha0 ha0
  have hfmem : ∀ t ∈ Icc a0 M, f t ∈ A + A := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_Icc.1 ht
    by_cases h : a0 + t ∈ A + A
    · rw [hf, if_pos h]; exact h
    · rw [hf, if_neg h]
      by_cases hA : t ∈ A
      · exact absurd (add_mem_add ha0 hA) h
      · rcases key t h1 h2 hA with h' | h'
        · exact absurd h' h
        · exact h'
  have hfinj : 𝓿         f (Icc a0 M : Finset ℤ) := by
    intro t ht t' ht' hEq
    have ht1 := mem_Icc.1 (mem_coe.1 ht)
    have ht1' := mem_Icc.1 (mem_coe.1 ht')
    by_cases h : a0 + t ∈ A + A <;> by_cases h' : a0 + t' ∈ A + A
    · rw [hf, hf, if_pos h, if_pos h'] at hEq; omega
    · rw [hf, hf, if_pos h, if_neg h'] at hEq
      have : t' ≠ a0 := fun e => h' (e ▸ h00)
      omega
    · rw [hf, hf, if_neg h, if_pos h'] at hEq
      have : t ≠ a0 := fun e => h (e ▸ h00)
      omega
    · rw [hf, hf, if_neg h, if_neg h'] at hEq; omega
  have hdisj : Disjoint ((Icc a0 M).image f) ((A.erase a0).image (fun x => x + M)) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz1
    obtain ⟨x, hx, hxe⟩ := mem_image.1 hz2
    have ht1 := mem_Icc.1 ht
    have hxA := (mem_erase.1 hx).2
    have hxne := (mem_erase.1 hx).1
    have := hmin x hxA
    by_cases h : a0 + t ∈ A + A
    · rw [hf, if_pos h] at hxe; omega
    · rw [hf, if_neg h] at hxe
      have hxt : t = x := by omega
      exact h (hxt ▸ add_mem_add ha0 hxA)
  have hsub : (Icc a0 M).image f ∪ (A.erase a0).image (fun x => x + M) ⊆ A + A := by
    apply union_subset
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
      exact hfmem t ht
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact add_mem_add (mem_erase.1 hx).2 hM
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hfinj,
    card_image_of_injective _ (add_left_injective M), card_erase_of_mem ha0, 𝔇           ] at hc
  have hle : a0 ≤ M := hmin M hM
  have hpos : 1 ≤ A.card := card_pos.2 ⟨a0, ha0⟩
  omega

lemma dense_low (L : Finset ℤ) (a0 : ℤ) (hmin : ∀ x ∈ L, a0 ≤ x)
    (hd : ∀ x ∈ L, x ≠ a0 → x - a0 + 3 ≤ 2 * ((L.filter (fun a => a ≤ x)).card : ℤ))
    (r : ℤ) (hr0 : 0 ≤ r) (hr : r + 2 ≤ 2 * (L.card : ℤ)) : 2 * a0 + r ∈ L + L := by
  classical
  have hB : ∀ x ∈ L.filter (fun a => a ≤ a0 + r), a0 ≤ x ∧ x ≤ a0 + r :=
    fun x hx => ⟨hmin x (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  have hcard : (a0 + r) - a0 + 1 < 2 * ((L.filter (fun a => a ≤ a0 + r)).card : ℤ) := by
    by_cases hall : ∀ x ∈ L, x ≤ a0 + r
    · have h : L.filter (fun a => a ≤ a0 + r) = L := filter_true_of_mem hall
      rw [h]; omega
    · push Not at hall
      obtain ⟨x0, hx0, hx0r⟩ := hall
      have hQne : (L.filter (fun t => a0 + r < t)).Nonempty :=
        ⟨x0, mem_filter.2 ⟨hx0, hx0r⟩⟩
      obtain ⟨s, hs⟩ : ∃ s, s = (L.filter (fun t => a0 + r < t)).min' hQne := ⟨_, rfl⟩
      have hsQ := min'_mem _ hQne
      rw [← hs] at hsQ
      obtain ⟨hsL, hsr⟩ := mem_filter.1 hsQ
      have hgap : ∀ t ∈ L, t ≤ a0 + r ∨ s ≤ t := by
        intro t ht
        by_cases h : t ≤ a0 + r
        · exact Or.inl h
        · right
          rw [hs]
          exact min'_le _ _ (mem_filter.2 ⟨ht, not_le.1 h⟩)
      have hcs := count_succ L (a0 + r) s hsL hsr hgap
      have := hd s hsL (by omega)
      omega
  have h := pigeon _ a0 (a0 + r) (by omega) hB hcard
  have h2 : a0 + (a0 + r) = 2 * a0 + r := by ring
  rw [h2] at h
  exact add_subset_add (filter_subset _ _) (filter_subset _ _) h

lemma dense_high (U : Finset ℤ) (M : ℤ) (hmax : ∀ x ∈ U, x ≤ M)
    (hd : ∀ x ∈ U, x ≠ M → M - x + 3 ≤ 2 * ((U.filter (fun a => x ≤ a)).card : ℤ))
    (r : ℤ) (hr0 : 0 ≤ r) (hr : r + 2 ≤ 2 * (U.card : ℤ)) : 2 * M - r ∈ U + U := by
  classical
  have hB : ∀ x ∈ U.filter (fun a => M - r ≤ a), M - r ≤ x ∧ x ≤ M :=
    fun x hx => ⟨(mem_filter.1 hx).2, hmax x (mem_filter.1 hx).1⟩
  have hcard : M - (M - r) + 1 < 2 * ((U.filter (fun a => M - r ≤ a)).card : ℤ) := by
    by_cases hall : ∀ x ∈ U, M - r ≤ x
    · have h : U.filter (fun a => M - r ≤ a) = U := filter_true_of_mem hall
      rw [h]; omega
    · push Not at hall
      obtain ⟨x0, hx0, hx0r⟩ := hall
      have hQne : (U.filter (fun t => t < M - r)).Nonempty :=
        ⟨x0, mem_filter.2 ⟨hx0, hx0r⟩⟩
      obtain ⟨s, hs⟩ : ∃ s, s = (U.filter (fun t => t < M - r)).max' hQne := ⟨_, rfl⟩
      have hsQ := max'_mem _ hQne
      rw [← hs] at hsQ
      obtain ⟨hsU, hsr⟩ := mem_filter.1 hsQ
      have hgap : ∀ t ∈ U, t ≤ s ∨ M - r ≤ t := by
        intro t ht
        by_cases h : M - r ≤ t
        · exact Or.inr h
        · left
          have hle := le_max' (U.filter (fun t => t < M - r)) t
            (mem_filter.2 ⟨ht, not_le.1 h⟩)
          rw [← hs] at hle
          exact hle
      have hcs := count_pred U s (M - r) hsU hsr hgap
      have hsM : s ≠ M := by omega
      have := hd s hsU hsM
      omega
  have h := pigeon _ (M - r) M (by omega) hB hcard
  have h2 : M - r + M = 2 * M - r := by ring
  rw [h2] at h
  exact add_subset_add (filter_subset _ _) (filter_subset _ _) h

lemma jump (A : Finset ℤ) (a0 M s : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hmin : ∀ x ∈ A, a0 ≤ x) (hmax : ∀ x ∈ A, x ≤ M) (hs1 : a0 ≤ s) (hs2 : s < M)
    (hw : 2 * (A.card : ℤ) ≤ M - a0 + 3)
    (hlow : ∀ x ∈ A, a0 < x → x ≤ s →
      x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ))
    (hhigh : ∀ x ∈ A, s < x → x < M →
      M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 ≤ x + 2 * (A.card : ℤ)) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = A.filter (fun a => a ≤ s) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = A.filter (fun a => ¬ a ≤ s) := ⟨_, rfl⟩
  have hLU : L.card + U.card = A.card := by
    rw [hL, hU]; exact card_filter_add_card_filter_not _
  have ha0L : a0 ∈ L := by rw [hL]; exact mem_filter.2 ⟨ha0, hs1⟩
  have hMU : M ∈ U := by rw [hU]; exact mem_filter.2 ⟨hM, not_le.2 hs2⟩
  have hLA : L ⊆ A := by rw [hL]; exact filter_subset _ _
  have hUA : U ⊆ A := by rw [hU]; exact filter_subset _ _
  have hLs : ∀ x ∈ L, x ≤ s := fun x hx => by rw [hL] at hx; exact (mem_filter.1 hx).2
  have hUs : ∀ x ∈ U, s < x := fun x hx => by rw [hU] at hx; exact not_le.1 (mem_filter.1 hx).2
  have hl1 : 1 ≤ L.card := card_pos.2 ⟨a0, ha0L⟩
  have hu1 : 1 ≤ U.card := card_pos.2 ⟨M, hMU⟩
  have hcL : ∀ x ∈ L, L.filter (fun a => a ≤ x) = A.filter (fun a => a ≤ x) := by
    intro x hx
    have hxs := hLs x hx
    rw [hL]
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hcU : ∀ x ∈ U, U.filter (fun a => x ≤ a) = A.filter (fun a => x ≤ a) := by
    intro x hx
    have hxs := hUs x hx
    rw [hU]
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hLsmall : ∀ x ∈ L, x + 2 * (U.card : ℤ) < M + 2 := by
    intro x hx
    have hxA := hLA hx
    have hxs := hLs x hx
    rcases eq_or_lt_of_le (hmin x hxA) with h | h
    · omega
    · have h1 := hlow x hxA h hxs
      have h2 : (A.filter (fun a => a ≤ x)).card ≤ L.card := by
        rw [← hcL x hx]; exact card_le_card (filter_subset _ _)
      omega
  have hUbig : ∀ y ∈ U, a0 + 2 * (L.card : ℤ) < y + 2 := by
    intro y hy
    have hyA := hUA hy
    have hys := hUs y hy
    rcases eq_or_lt_of_le (hmax y hyA) with h | h
    · omega
    · have h1 := hhigh y hyA hys h
      have h2 : (A.filter (fun a => y ≤ a)).card ≤ U.card := by
        rw [← hcU y hy]; exact card_le_card (filter_subset _ _)
      have h3 := count_ge A y hyA
      omega
  have hdL : ∀ r : ℤ, 0 ≤ r → r + 2 ≤ 2 * (L.card : ℤ) → 2 * a0 + r ∈ L + L := by
    intro r hr0 hr
    refine dense_low L a0 (fun x hx => hmin x (hLA hx)) ?_ r hr0 hr
    intro x hx hne
    rw [hcL x hx]
    have hxA := hLA hx
    have := hlow x hxA (lt_of_le_of_ne (hmin x hxA) (Ne.symm hne)) (hLs x hx)
    omega
  have hdU : ∀ r : ℤ, 0 ≤ r → r + 2 ≤ 2 * (U.card : ℤ) → 2 * M - r ∈ U + U := by
    intro r hr0 hr
    refine dense_high U M (fun x hx => hmax x (hUA hx)) ?_ r hr0 hr
    intro x hx hne
    rw [hcU x hx]
    have hxA := hUA hx
    have := hhigh x hxA (hUs x hx) (lt_of_le_of_ne (hmax x hxA) hne)
    have h3 := count_ge A x hxA
    omega
  have hLLA : L + L ⊆ A + A := add_subset_add hLA hLA
  have hUUA : U + U ⊆ A + A := add_subset_add hUA hUA
  have hLUA : L + U ⊆ A + A := add_subset_add hLA hUA
  have hI1 : Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ⊆ A + A := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Icc.1 hz
    have h := hdL (z - 2 * a0) (by omega) (by omega)
    have e : 2 * a0 + (z - 2 * a0) = z := by ring
    rw [e] at h
    exact hLLA h
  have hI3 : Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M) ⊆ A + A := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Icc.1 hz
    have h := hdU (2 * M - z) (by omega) (by omega)
    have e : 2 * M - (2 * M - z) = z := by ring
    rw [e] at h
    exact hUUA h
  have hmid : ∀ z ∈ L + U,
      2 * a0 + 2 * (L.card : ℤ) - 2 < z ∧ z < 2 * M - 2 * (U.card : ℤ) + 2 := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    have h1 := hLsmall x hx
    have h2 := hUbig y hy
    have h3 := hmin x (hLA hx)
    have h4 := hmax y (hUA hy)
    constructor <;> omega
  have hd12 : Disjoint (Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2)) (L + U) := by
    rw [disjoint_left]
    intro z hz1 hz2
    have h1 := (mem_Icc.1 hz1).2
    have h2 := (hmid z hz2).1
    omega
  have hd3 : Disjoint (Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ∪ (L + U))
      (Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M)) := by
    rw [disjoint_left]
    intro z hz1 hz2
    have h3 := (mem_Icc.1 hz2).1
    rcases mem_union.1 hz1 with h | h
    · have h1 := (mem_Icc.1 h).2
      have h2 := hmin M hM
      omega
    · have h2 := (hmid z h).2
      omega
  have hsub : Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ∪ (L + U) ∪
      Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M) ⊆ A + A :=
    union_subset (union_subset hI1 hLUA) hI3
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd3, card_union_of_disjoint hd12, 𝔇           , 𝔇           ] at hc
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := L) (t := U)
    ⟨a0, ha0L⟩ ⟨M, hMU⟩
  omega

lemma overlap_fwd (A : Finset ℤ) (y q : ℤ) (hyq : y < q)
    (hgap : ∀ a ∈ A, a ≤ 2 * y - q ∨ a = y ∨ q ≤ a) :
    ((A.filter (fun a => a ≤ q) + A.filter (fun a => a ≤ q)) ∩
      (A.filter (fun a => y ≤ a) + A.filter (fun a => y ≤ a))).card ≤ 3 := by
  have hsub : ((A.filter (fun a => a ≤ q) + A.filter (fun a => a ≤ q)) ∩
      (A.filter (fun a => y ≤ a) + A.filter (fun a => y ≤ a))) ⊆
      ({2 * y, y + q, 2 * q} : Finset ℤ) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hz1
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_add.1 hz2
    obtain ⟨haA, haq⟩ := mem_filter.1 ha
    obtain ⟨hbA, hbq⟩ := mem_filter.1 hb
    obtain ⟨hcA, hcy⟩ := mem_filter.1 hc
    obtain ⟨hdA, hdy⟩ := mem_filter.1 hd
    simp only [mem_insert, mem_singleton]
    rcases hgap a haA with h1 | h1 | h1 <;> rcases hgap b hbA with h2 | h2 | h2 <;> omega
  exact (card_le_card hsub).trans card_le_three

lemma overlap_bwd (A : Finset ℤ) (p y : ℤ) (hpy : p < y)
    (hgap : ∀ a ∈ A, a ≤ p ∨ a = y ∨ 2 * y - p ≤ a) :
    ((A.filter (fun a => a ≤ y) + A.filter (fun a => a ≤ y)) ∩
      (A.filter (fun a => p ≤ a) + A.filter (fun a => p ≤ a))).card ≤ 3 := by
  have hsub : ((A.filter (fun a => a ≤ y) + A.filter (fun a => a ≤ y)) ∩
      (A.filter (fun a => p ≤ a) + A.filter (fun a => p ≤ a))) ⊆
      ({2 * p, p + y, 2 * y} : Finset ℤ) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hz1
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_add.1 hz2
    obtain ⟨haA, haq⟩ := mem_filter.1 ha
    obtain ⟨hbA, hbq⟩ := mem_filter.1 hb
    obtain ⟨hcA, hcy⟩ := mem_filter.1 hc
    obtain ⟨hdA, hdy⟩ := mem_filter.1 hd
    simp only [mem_insert, mem_singleton]
    rcases hgap c hcA with h1 | h1 | h1 <;> rcases hgap d hdA with h2 | h2 | h2 <;> omega
  exact (card_le_card hsub).trans card_le_three

lemma split_finish (A L U : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hL : L ⊆ A) (hU : U ⊆ A) (hcard : L.card + U.card = A.card + 2)
    (hLlt : L.card < A.card) (hUlt : U.card < A.card)
    (hGL : ∀ d : ℤ, (∀ x ∈ L, ∀ y ∈ L, d ∣ x - y) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ U, ∀ y ∈ U, d ∣ x - y) → IsUnit d)
    (hTL : ∃ x ∈ L, ∃ y ∈ L, 2 * (L.card : ℤ) ≤ y - x + 3)
    (hTU : ∃ x ∈ U, ∃ y ∈ U, 2 * (U.card : ℤ) ≤ y - x + 3)
    (hov : ((L + L) ∩ (U + U)).card ≤ 3) : 3 * A.card ≤ (A + A).card + 3 := by
  have h1 := IH L hLlt hGL hTL
  have h2 := IH U hUlt hGU hTU
  have h3 := card_union_add_card_inter (L + L) (U + U)
  have h4 : ((L + L) ∪ (U + U)).card ≤ (A + A).card :=
    card_le_card (union_subset (add_subset_add hL hL) (add_subset_add hU hU))
  omega

lemma split_fwd (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (a0 M y q : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hy : y ∈ A) (hq : q ∈ A) (hyq : y < q)
    (hgap : ∀ a ∈ A, a ≤ 2 * y - q ∨ a = y ∨ q ≤ a) (hy0 : a0 < y) (hqM : q < M)
    (hGL : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => a ≤ q), ∀ z ∈ A.filter (fun a => a ≤ q),
      d ∣ x - z) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => y ≤ a), ∀ z ∈ A.filter (fun a => y ≤ a),
      d ∣ x - z) → IsUnit d)
    (hq3 : a0 + 2 * ((A.filter (fun a => a ≤ q)).card : ℤ) ≤ q + 3)
    (hy3 : y + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1) :
    3 * A.card ≤ (A + A).card + 3 := by
  have hcs := count_succ A y q hq hyq (fun t ht => by
    rcases hgap t ht with h | h | h <;> omega)
  have hcg := count_ge A y hy
  refine split_finish A (A.filter (fun a => a ≤ q)) (A.filter (fun a => y ≤ a)) IH
    (filter_subset _ _) (filter_subset _ _) (by omega) ?_ ?_ hGL hGU ?_ ?_
    (overlap_fwd A y q hyq hgap)
  · exact card_lt_card (filter_ssubset.2 ⟨M, hM, not_le.2 hqM⟩)
  · exact card_lt_card (filter_ssubset.2 ⟨a0, ha0, not_le.2 hy0⟩)
  · exact ⟨a0, mem_filter.2 ⟨ha0, by omega⟩, q, mem_filter.2 ⟨hq, le_rfl⟩, by omega⟩
  · exact ⟨y, mem_filter.2 ⟨hy, le_rfl⟩, M, mem_filter.2 ⟨hM, by omega⟩, by omega⟩

lemma split_bwd (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (a0 M p y : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hp : p ∈ A) (hy : y ∈ A) (hpy : p < y)
    (hgap : ∀ a ∈ A, a ≤ p ∨ a = y ∨ 2 * y - p ≤ a) (hp0 : a0 < p) (hyM : y < M)
    (hGL : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => a ≤ y), ∀ z ∈ A.filter (fun a => a ≤ y),
      d ∣ x - z) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => p ≤ a), ∀ z ∈ A.filter (fun a => p ≤ a),
      d ∣ x - z) → IsUnit d)
    (hy3 : a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) ≤ y + 3)
    (hp3 : p + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ p)).card : ℤ) + 1) :
    3 * A.card ≤ (A + A).card + 3 := by
  have hcs := count_succ A p y hy hpy (fun t ht => by
    rcases hgap t ht with h | h | h <;> omega)
  have hcg := count_ge A p hp
  refine split_finish A (A.filter (fun a => a ≤ y)) (A.filter (fun a => p ≤ a)) IH
    (filter_subset _ _) (filter_subset _ _) (by omega) ?_ ?_ hGL hGU ?_ ?_
    (overlap_bwd A p y hpy hgap)
  · exact card_lt_card (filter_ssubset.2 ⟨M, hM, not_le.2 hyM⟩)
  · exact card_lt_card (filter_ssubset.2 ⟨a0, ha0, not_le.2 hp0⟩)
  · exact ⟨a0, mem_filter.2 ⟨ha0, by omega⟩, y, mem_filter.2 ⟨hy, le_rfl⟩, by omega⟩
  · exact ⟨p, mem_filter.2 ⟨hp, le_rfl⟩, M, mem_filter.2 ⟨hM, by omega⟩, by omega⟩

lemma gen_of_adjacent (X : Finset ℤ) (u : ℤ) (hu : u ∈ X) (hu1 : u + 1 ∈ X) :
    ∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d := by
  intro d hd
  have h := hd (u + 1) hu1 u hu
  have e : u + 1 - u = 1 := by ring
  rw [e] at h
  exact isUnit_of_dvd_one h

lemma remove_max (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hgen : ∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d)
    (M M' : ℤ) (hM : M ∈ A) (hM' : M' ∈ A) (hM'lt : M' < M)
    (hmax' : ∀ x ∈ A, x ≠ M → x ≤ M') (hk : 3 ≤ A.card)
    (hyp : ¬ (∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase M, ∃ y ∈ A.erase M, 2 * ((A.erase M).card : ℤ) ≤ y - x + 3) ∧
        (M' + 2 ≤ M ∨ M - 2 ∉ A))) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  have hBA : A.erase M ⊆ A := erase_subset _ _
  have hBc : (A.erase M).card + 1 = A.card := card_erase_add_one hM
  have hM'B : M' ∈ A.erase M := mem_erase.2 ⟨ne_of_lt hM'lt, hM'⟩
  have hBle : ∀ x ∈ A.erase M, x ≤ M' :=
    fun x hx => hmax' x (mem_erase.1 hx).2 (mem_erase.1 hx).1
  by_cases hG : ∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d
  · rcases hyp with h | ⟨hT, hD⟩
    · exact absurd hG h
    have hIH := IH (A.erase M) (by omega) hG hT
    have hthird : ∃ p ∈ A.erase M, p < M' ∧ M + p ∉ A.erase M + A.erase M := by
      by_cases hDD : M' + 2 ≤ M
      · have hne : ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hall : ∀ b ∈ A.erase M, (M - M') ∣ M - b := by
            intro b hb
            by_contra hn
            have hmem : b ∈ (A.erase M).filter (fun b => ¬ (M - M') ∣ M - b) :=
              mem_filter.2 ⟨hb, hn⟩
            rw [hemp] at hmem
            exact absurd hmem (notMem_empty _)
          have hallA : ∀ b ∈ A, (M - M') ∣ M - b := by
            intro b hb
            by_cases hbM : b = M
            · rw [hbM, sub_self]; exact dvd_zero _
            · exact hall b (mem_erase.2 ⟨hbM, hb⟩)
          have hu := hgen (M - M') (fun x hx y hy => by
            have h1 := hallA x hx
            have h2 := hallA y hy
            have e : x - y = (M - y) - (M - x) := by ring
            rw [e]
            exact dvd_sub h2 h1)
          rcases Int.isUnit_iff.1 hu with h | h <;> omega
        obtain ⟨p, hp⟩ : ∃ p, p =
            ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)).max' hne := ⟨_, rfl⟩
        have hpF := max'_mem _ hne
        rw [← hp] at hpF
        obtain ⟨hpB, hpnd⟩ := mem_filter.1 hpF
        have hbig : ∀ u ∈ A.erase M, p < u → (M - M') ∣ M - u := by
          intro u hu hpu
          by_contra hn
          have hle := le_max' ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)) u
            (mem_filter.2 ⟨hu, hn⟩)
          rw [← hp] at hle
          omega
        have hpM' : p ≠ M' := by
          intro e
          rw [e] at hpnd
          exact hpnd (dvd_refl _)
        refine ⟨p, hpB, lt_of_le_of_ne (hBle p hpB) hpM', ?_⟩
        intro hmem
        obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hmem
        have h1 := hBle u hu
        have h2 := hBle v hv
        have hdu := hbig u hu (by omega)
        have hdv := hbig v hv (by omega)
        apply hpnd
        have e : M - p = (M - u) + (M - v) := by omega
        rw [e]
        exact dvd_add hdu hdv
      · have hD2 : M - 2 ∉ A := hD.resolve_left hDD
        have hne : ((A.erase M).erase M').Nonempty := by
          rw [← card_pos, card_erase_of_mem hM'B]
          omega
        obtain ⟨p, hp⟩ : ∃ p, p = ((A.erase M).erase M').max' hne := ⟨_, rfl⟩
        have hpF := max'_mem _ hne
        rw [← hp] at hpF
        have hpB := (mem_erase.1 hpF).2
        have hpne := (mem_erase.1 hpF).1
        have hbig : ∀ u ∈ A.erase M, p < u → u = M' := by
          intro u hu hpu
          by_contra hn
          have hle := le_max' ((A.erase M).erase M') u (mem_erase.2 ⟨hn, hu⟩)
          rw [← hp] at hle
          omega
        refine ⟨p, hpB, lt_of_le_of_ne (hBle p hpB) hpne, ?_⟩
        intro hmem
        obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hmem
        have h1 := hBle u hu
        have h2 := hBle v hv
        have hdu := hbig u hu (by omega)
        have hdv := hbig v hv (by omega)
        apply hD2
        have e : M - 2 = p := by omega
        rw [e]
        exact hBA hpB
    obtain ⟨p, hpB, hpM', hpnot⟩ := hthird
    have hsub : insert (M + M) (insert (M + M') (insert (M + p) (A.erase M + A.erase M))) ⊆
        A + A := by
      intro z hz
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM'
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM (hBA hpB)
      · exact add_subset_add hBA hBA hz
    have hBBle : ∀ z ∈ A.erase M + A.erase M, z ≤ M' + M' := by
      intro z hz
      obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hz
      have h1 := hBle u hu
      have h2 := hBle v hv
      omega
    have hn1 : M + M' ∉ insert (M + p) (A.erase M + A.erase M) := by
      intro h
      rcases mem_insert.1 h with h | h
      · omega
      · have h1 := hBBle _ h
        omega
    have hn2 : M + M ∉ insert (M + M') (insert (M + p) (A.erase M + A.erase M)) := by
      intro h
      rcases mem_insert.1 h with h | h
      · omega
      rcases mem_insert.1 h with h | h
      · omega
      · have h1 := hBBle _ h
        omega
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hn2, card_insert_of_notMem hn1, card_insert_of_notMem hpnot] at hc
    omega
  · push Not at hG
    obtain ⟨d, hd, hdu⟩ := hG
    have hdisj : Disjoint (A.erase M + A.erase M) ((A.erase M).image (fun b => M + b)) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hz1
      obtain ⟨b, hb, hbz⟩ := mem_image.1 hz2
      apply hdu
      have hMd : ∀ b' ∈ A.erase M, d ∣ M - b' := by
        intro b' hb'
        have e : M - b' = (u - b') + (v - b) := by omega
        rw [e]
        exact dvd_add (hd u hu b' hb') (hd v hv b hb)
      apply hgen
      intro x hx y hy
      by_cases hxM : x = M <;> by_cases hyM : y = M
      · rw [hxM, hyM, sub_self]; exact dvd_zero _
      · rw [hxM]; exact hMd y (mem_erase.2 ⟨hyM, hy⟩)
      · rw [hyM]
        have h1 := hMd x (mem_erase.2 ⟨hxM, hx⟩)
        have e : x - M = -(M - x) := by ring
        rw [e]
        exact (dvd_neg).2 h1
      · exact hd x (mem_erase.2 ⟨hxM, hx⟩) y (mem_erase.2 ⟨hyM, hy⟩)
    have hsub : insert (M + M)
        ((A.erase M + A.erase M) ∪ (A.erase M).image (fun b => M + b)) ⊆ A + A := by
      intro z hz
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM
      rcases mem_union.1 hz with hz | hz
      · exact add_subset_add hBA hBA hz
      · obtain ⟨b, hb, hbz⟩ := mem_image.1 hz
        rw [← hbz]
        exact add_mem_add hM (hBA hb)
    have hn : M + M ∉ (A.erase M + A.erase M) ∪ (A.erase M).image (fun b => M + b) := by
      intro h
      rcases mem_union.1 h with h | h
      · obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 h
        have h1 := hBle u hu
        have h2 := hBle v hv
        omega
      · obtain ⟨b, hb, hbz⟩ := mem_image.1 h
        have h1 := hBle b hb
        omega
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hn, card_union_of_disjoint hdisj,
      card_image_of_injective _ (add_right_injective M)] at hc
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := A.erase M)
      (t := A.erase M) ⟨M', hM'B⟩ ⟨M', hM'B⟩
    omega

lemma neg_sumset_card (A : Finset ℤ) :
    (A.image (fun x => -x) + A.image (fun x => -x)).card = (A + A).card := by
  have h : A.image (fun x => -x) + A.image (fun x => -x) = (A + A).image (fun x => -x) := by
    ext z
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨-x, ⟨x, hx, rfl⟩, -y, ⟨y, hy, rfl⟩, by ring⟩
  rw [h, card_image_of_injective _ neg_injective]

lemma gen_neg (B : Finset ℤ)
    (h : ∀ d : ℤ, (∀ x ∈ B, ∀ y ∈ B, d ∣ x - y) → IsUnit d) :
    ∀ d : ℤ, (∀ x ∈ B.image (fun x => -x), ∀ y ∈ B.image (fun x => -x), d ∣ x - y) →
      IsUnit d := by
  intro d hd
  apply h d
  intro x hx y hy
  have h1 := hd (-x) (mem_image_of_mem _ hx) (-y) (mem_image_of_mem _ hy)
  have e : x - y = -(-x - -y) := by ring
  rw [e]
  exact (dvd_neg).2 h1

lemma gen_of_neg (B : Finset ℤ)
    (h : ∀ d : ℤ, (∀ x ∈ B.image (fun x => -x), ∀ y ∈ B.image (fun x => -x), d ∣ x - y) →
      IsUnit d) :
    ∀ d : ℤ, (∀ x ∈ B, ∀ y ∈ B, d ∣ x - y) → IsUnit d := by
  intro d hd
  apply h d
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
  have h1 := hd x' hx' y' hy'
  have e : -x' - -y' = -(x' - y') := by ring
  rw [e]
  exact (dvd_neg).2 h1

lemma remove_min (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hgen : ∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d)
    (a0 a1 : ℤ) (ha0 : a0 ∈ A) (ha1 : a1 ∈ A) (ha1lt : a0 < a1)
    (hmin' : ∀ x ∈ A, x ≠ a0 → a1 ≤ x) (hk : 3 ≤ A.card)
    (hyp : ¬ (∀ d : ℤ, (∀ x ∈ A.erase a0, ∀ y ∈ A.erase a0, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0, 2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) ∧
        (a0 + 2 ≤ a1 ∨ a0 + 2 ∉ A))) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  have hcard : (A.image (fun x => -x)).card = A.card :=
    card_image_of_injective _ neg_injective
  have hE : (A.image (fun x => -x)).erase (-a0) = (A.erase a0).image (fun x => -x) := by
    ext z
    simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨h1, x, hx, rfl⟩
      exact ⟨x, ⟨fun e => h1 (by rw [e]), hx⟩, rfl⟩
    · rintro ⟨x, ⟨h1, hx⟩, rfl⟩
      exact ⟨fun e => h1 (neg_injective e), x, hx, rfl⟩
  have hEc : ((A.erase a0).image (fun x => -x)).card = (A.erase a0).card :=
    card_image_of_injective _ neg_injective
  have key := remove_max (A.image (fun x => -x))
    (fun X hX => IH X (by omega)) (gen_neg A hgen) (-a0) (-a1)
    (mem_image_of_mem _ ha0) (mem_image_of_mem _ ha1) (by omega)
    (by
      intro x hx hne
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      have h1 := hmin' x' hx' (fun e => hne (by rw [e]))
      omega)
    (by omega)
    (by
      rw [hE, hEc]
      rcases hyp with h | ⟨⟨x, hx, y, hy, hxy⟩, hD⟩
      · left
        intro hG
        exact h (gen_of_neg _ hG)
      · right
        refine ⟨⟨-y, mem_image_of_mem _ hy, -x, mem_image_of_mem _ hx, by omega⟩, ?_⟩
        rcases hD with h | h
        · left; omega
        · right
          intro hmem
          obtain ⟨x', hx', hx'e⟩ := mem_image.1 hmem
          have e : x' = a0 + 2 := by omega
          rw [e] at hx'
          exact h hx')
  rw [neg_sumset_card, hcard] at key
  exact key

theorem core : ∀ n : ℕ, ∀ A : Finset ℤ, A.card = n →
    (∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d) →
    (∃ x ∈ A, ∃ y ∈ A, 2 * (A.card : ℤ) ≤ y - x + 3) →
    3 * A.card ≤ (A + A).card + 3 := by
  intro n
  induction n using 𝔙                       with
  | _ n ih =>
  intro A hn hgen hthr
  classical
  have IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3 := by
    intro X hX
    exact ih X.card (by omega) X rfl
  have hk2 : 2 ≤ A.card := by
    by_contra hlt
    have h1 : A.card ≤ 1 := by omega
    have h0 := hgen 0 (fun x hx y hy => by
      rw [card_le_one.1 h1 x hx y hy, sub_self])
    exact not_isUnit_zero h0
  have hne : A.Nonempty := card_pos.1 (by omega)
  by_cases hk3 : A.card < 3
  · have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := A) (t := A) hne hne
    omega
  have hk : 3 ≤ A.card := by omega
  obtain ⟨a0, ha0e⟩ : ∃ a0, a0 = A.min' hne := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = A.max' hne := ⟨_, rfl⟩
  have ha0 : a0 ∈ A := by rw [ha0e]; exact min'_mem _ _
  have hM : M ∈ A := by rw [hMe]; exact max'_mem _ _
  have hmin : ∀ x ∈ A, a0 ≤ x := by
    intro x hx
    have h := min'_le A x hx
    rw [← ha0e] at h
    exact h
  have hmax : ∀ x ∈ A, x ≤ M := by
    intro x hx
    have h := le_max' A x hx
    rw [← hMe] at h
    exact h
  have hw : 2 * (A.card : ℤ) ≤ M - a0 + 3 := by
    obtain ⟨x, hx, y, hy, h⟩ := hthr
    have h1 := hmin x hx
    have h2 := hmax y hy
    omega
  have ha0M : a0 < M := by omega
  have hBne : (A.erase M).Nonempty := by
    rw [← card_pos, card_erase_of_mem hM]; omega
  obtain ⟨M', hM'e⟩ : ∃ M', M' = (A.erase M).max' hBne := ⟨_, rfl⟩
  have hM'B : M' ∈ A.erase M := by rw [hM'e]; exact max'_mem _ _
  have hM'A := (mem_erase.1 hM'B).2
  have hM'lt : M' < M := lt_of_le_of_ne (hmax M' hM'A) (mem_erase.1 hM'B).1
  have hmax' : ∀ x ∈ A, x ≠ M → x ≤ M' := by
    intro x hx hne'
    have h := le_max' (A.erase M) x (mem_erase.2 ⟨hne', hx⟩)
    rw [← hM'e] at h
    exact h
  have hB'ne : (A.erase a0).Nonempty := by
    rw [← card_pos, card_erase_of_mem ha0]; omega
  obtain ⟨a1, ha1e⟩ : ∃ a1, a1 = (A.erase a0).min' hB'ne := ⟨_, rfl⟩
  have ha1B : a1 ∈ A.erase a0 := by rw [ha1e]; exact min'_mem _ _
  have ha1A := (mem_erase.1 ha1B).2
  have ha1lt : a0 < a1 := lt_of_le_of_ne (hmin a1 ha1A) (Ne.symm (mem_erase.1 ha1B).1)
  have hmin' : ∀ x ∈ A, x ≠ a0 → a1 ≤ x := by
    intro x hx hne'
    have h := min'_le (A.erase a0) x (mem_erase.2 ⟨hne', hx⟩)
    rw [← ha1e] at h
    exact h
  by_cases hC1 : ¬ (∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase M, ∃ y ∈ A.erase M, 2 * ((A.erase M).card : ℤ) ≤ y - x + 3) ∧
        (M' + 2 ≤ M ∨ M - 2 ∉ A))
  · exact remove_max A IH hgen M M' hM hM'A hM'lt hmax' hk hC1
  by_cases hC1' : ¬ (∀ d : ℤ, (∀ x ∈ A.erase a0, ∀ y ∈ A.erase a0, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0, 2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) ∧
        (a0 + 2 ≤ a1 ∨ a0 + 2 ∉ A))
  · exact remove_min A IH hgen a0 a1 ha0 ha1A ha1lt hmin' hk hC1'
  rw [not_or, not_not] at hC1 hC1'
  obtain ⟨hGB, hTB⟩ := hC1
  obtain ⟨hGB', hTB'⟩ := hC1'
  have hcM : (A.filter (fun a => a ≤ M)).card = A.card := by
    rw [filter_true_of_mem hmax]
  have hca0 : (A.filter (fun a => a ≤ a0)).card = 1 := by
    have h : A.filter (fun a => a ≤ a0) = {a0} := by
      ext t
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact le_antisymm h2 (hmin t h1)
      · intro h
        rw [h]
        exact ⟨ha0, le_rfl⟩
    rw [h, card_singleton]
  have hcM' := count_succ A M' M hM hM'lt (fun t ht => by
    by_cases h : t = M
    · exact Or.inr (le_of_eq h.symm)
    · exact Or.inl (hmax' t ht h))
  have hca1 := count_succ A a0 a1 ha1A ha1lt (fun t ht => by
    by_cases h : t = a0
    · exact Or.inl (le_of_eq h)
    · exact Or.inr (hmin' t ht h))
  by_cases hC3 : ∃ x ∈ A, x + 1 ∈ A ∧ a0 < x ∧ x + 1 < M ∧
      x + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 ∧ a0 + 2 * ((A.filter (fun a => a ≤ (x + 1))).card : ℤ) ≤ x + 1 + 3
  · obtain ⟨x, hx, hx1, hxa, hxM, h1, h2⟩ := hC3
    exact split_fwd A IH a0 M x (x + 1) ha0 hM hx hx1 (by omega) (fun a _ => by omega)
      hxa hxM
      (gen_of_adjacent _ x (mem_filter.2 ⟨hx, by omega⟩) (mem_filter.2 ⟨hx1, le_rfl⟩))
      (gen_of_adjacent _ x (mem_filter.2 ⟨hx, le_rfl⟩) (mem_filter.2 ⟨hx1, by omega⟩))
      h2 h1
  have noC3 : ∀ x ∈ A, x + 1 ∈ A → a0 < x → x + 1 < M →
      x + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 → a0 + 2 * ((A.filter (fun a => a ≤ (x + 1))).card : ℤ) ≤ x + 1 + 3 → False :=
    fun x hx hx1 h1 h2 h3 h4 => hC3 ⟨x, hx, hx1, h1, h2, h3, h4⟩
  by_cases hmid : ∃ y ∈ A, a0 < y ∧ y < M ∧ a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) < y + 3 ∧
      y + 2 * (A.card : ℤ) < M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1
  · obtain ⟨y, hy, hya, hyM, hy1, hy2⟩ := hmid
    have hTop : M - 1 ∈ A := by
      by_contra hno
      have hnT : ¬ (∃ x ∈ A.erase M, ∃ y ∈ A.erase M,
          2 * ((A.erase M).card : ℤ) ≤ y - x + 3) := by
        intro hT
        apply hTB
        refine ⟨hT, ?_⟩
        by_contra hcon
        rw [not_or, not_not, not_le] at hcon
        have e : M' = M - 1 := by omega
        rw [e] at hM'A
        exact hno hM'A
      have hlow : M' - 2 * ((A.filter (fun a => a ≤ M')).card : ℤ) ≤ a0 - 3 := by
        by_contra hgt
        apply hnT
        exact ⟨a0, mem_erase.2 ⟨ne_of_lt ha0M, ha0⟩, M', hM'B, by
          rw [card_erase_of_mem hM]; omega⟩
      have hyM' : y < M' := by
        rcases eq_or_lt_of_le (hmax' y hy (ne_of_lt hyM)) with e | e
        · rw [e] at hy1; omega
        · exact e
      obtain ⟨u, hu, hu1, hyu, hu1M', e1, e2⟩ :=
        descent A y M' (a0 - 3) hy hM'A (by omega) hlow hyM'
      exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
    have hBot : a0 + 1 ∈ A := by
      by_contra hno
      have hnT : ¬ (∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0,
          2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) := by
        intro hT
        apply hTB'
        refine ⟨hT, ?_⟩
        by_contra hcon
        rw [not_or, not_not, not_le] at hcon
        have e : a1 = a0 + 1 := by omega
        rw [e] at ha1A
        exact hno ha1A
      have hhigh : M - 2 * (A.card : ℤ) + 1 < a1 - 2 * ((A.filter (fun a => a ≤ a1)).card : ℤ) := by
        by_contra hle
        apply hnT
        exact ⟨a1, ha1B, M, mem_erase.2 ⟨ne_of_gt ha0M, hM⟩, by
          rw [card_erase_of_mem ha0]; omega⟩
      have ha1y : a1 < y := by
        rcases eq_or_lt_of_le (hmin' y hy (ne_of_gt hya)) with e | e
        · rw [← e] at hy2; omega
        · exact e
      obtain ⟨u, hu, hu1, ha1u, hu1y, e1, e2⟩ :=
        descent A a1 y (M - 2 * (A.card : ℤ)) ha1A hy (by omega) (by omega) ha1y
      exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
    have hcM1 := count_succ A (M - 1) M hM (by omega) (fun t ht => by
      have h := hmax t ht
      omega)
    have hyM1 : y < M - 1 := by
      rcases eq_or_lt_of_le (show y ≤ M - 1 by omega) with e | e
      · rw [e] at hy2; omega
      · exact e
    have hca01 := count_succ A a0 (a0 + 1) hBot (by omega) (fun t ht => by
      have h := hmin t ht
      omega)
    have hya1 : a0 + 1 < y := by
      rcases eq_or_lt_of_le (show a0 + 1 ≤ y by omega) with e | e
      · rw [← e] at hy1; omega
      · exact e
    have hPne : (A.filter (fun t => t < y)).Nonempty := ⟨a0, mem_filter.2 ⟨ha0, hya⟩⟩
    have hQne : (A.filter (fun t => y < t)).Nonempty := ⟨M, mem_filter.2 ⟨hM, hyM⟩⟩
    obtain ⟨p, hp⟩ : ∃ p, p = (A.filter (fun t => t < y)).max' hPne := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (A.filter (fun t => y < t)).min' hQne := ⟨_, rfl⟩
    have hpF := max'_mem _ hPne
    rw [← hp] at hpF
    have hqF := min'_mem _ hQne
    rw [← hq] at hqF
    obtain ⟨hpA, hpy⟩ := mem_filter.1 hpF
    obtain ⟨hqA, hyq⟩ := mem_filter.1 hqF
    have hpmax : ∀ t ∈ A, t < y → t ≤ p := by
      intro t ht h
      have hle := le_max' (A.filter (fun t => t < y)) t (mem_filter.2 ⟨ht, h⟩)
      rw [← hp] at hle
      exact hle
    have hqmin : ∀ t ∈ A, y < t → q ≤ t := by
      intro t ht h
      have hle := min'_le (A.filter (fun t => y < t)) t (mem_filter.2 ⟨ht, h⟩)
      rw [← hq] at hle
      exact hle
    have hp1 : a0 + 1 ≤ p := hpmax _ hBot hya1
    have hq1 : q ≤ M - 1 := hqmin _ hTop hyM1
    have hcyp := count_succ A p y hy hpy (fun t ht => by
      by_cases h : t < y
      · exact Or.inl (hpmax t ht h)
      · exact Or.inr (not_lt.1 h))
    have hcqy := count_succ A y q hqA hyq (fun t ht => by
      by_cases h : y < t
      · exact Or.inr (hqmin t ht h)
      · exact Or.inl (not_lt.1 h))
    by_cases hdir : q - y ≤ y - p
    · refine split_fwd A IH a0 M y q ha0 hM hy hqA hyq ?_ hya (by omega) ?_ ?_
        (by omega) (by omega)
      · intro a ha
        rcases lt_trichotomy a y with h | h | h
        · left
          have h1 := hpmax a ha h
          omega
        · right; left; exact h
        · right; right; exact hqmin a ha h
      · exact gen_of_adjacent _ a0 (mem_filter.2 ⟨ha0, by omega⟩)
          (mem_filter.2 ⟨hBot, by omega⟩)
      · exact gen_of_adjacent _ (M - 1) (mem_filter.2 ⟨hTop, by omega⟩)
          (mem_filter.2 ⟨by rw [sub_add_cancel]; exact hM, by omega⟩)
    · refine split_bwd A IH a0 M p y ha0 hM hpA hy hpy ?_ (by omega) hyM ?_ ?_
        (by omega) (by omega)
      · intro a ha
        rcases lt_trichotomy a y with h | h | h
        · left; exact hpmax a ha h
        · right; left; exact h
        · right; right
          have h1 := hqmin a ha h
          omega
      · exact gen_of_adjacent _ a0 (mem_filter.2 ⟨ha0, by omega⟩)
          (mem_filter.2 ⟨hBot, by omega⟩)
      · exact gen_of_adjacent _ (M - 1) (mem_filter.2 ⟨hTop, by omega⟩)
          (mem_filter.2 ⟨by rw [sub_add_cancel]; exact hM, by omega⟩)
  have hnomid : ∀ y ∈ A, a0 < y → y < M →
      y + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) ∨ M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1 ≤ y + 2 * (A.card : ℤ) := by
    intro y hy h1 h2
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact hmid ⟨y, hy, h1, h2, hcon.1, hcon.2⟩
  have hSne : (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))).Nonempty :=
    ⟨a0, mem_filter.2 ⟨ha0, Or.inl rfl⟩⟩
  obtain ⟨s, hs⟩ : ∃ s, s =
      (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))).max' hSne := ⟨_, rfl⟩
  have hsF := max'_mem _ hSne
  rw [← hs] at hsF
  obtain ⟨hsA, hsP⟩ := mem_filter.1 hsF
  have hsmax : ∀ t ∈ A, t < M → t + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ t)).card : ℤ) → t ≤ s := by
    intro t ht h1 h2
    have hle := le_max' (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))) t
      (mem_filter.2 ⟨ht, Or.inr ⟨h1, h2⟩⟩)
    rw [← hs] at hle
    exact hle
  have hs1 : a0 ≤ s := hmin s hsA
  have hs2 : s < M := by
    rcases hsP with h | h
    · omega
    · exact h.1
  refine jump A a0 M s ha0 hM hmin hmax hs1 hs2 hw ?_ ?_
  · intro x hx hxa hxs
    by_contra hnl
    have hslow : s + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ s)).card : ℤ) := by
      rcases hsP with h | h
      · omega
      · exact h.2
    have hxs' : x < s := by
      rcases eq_or_lt_of_le hxs with e | e
      · exfalso
        rw [← e] at hslow
        exact hnl hslow
      · exact e
    have hxhigh := (hnomid x hx hxa (by omega)).resolve_left hnl
    obtain ⟨u, hu, hu1, hxu, hu1s, e1, e2⟩ :=
      descent A x s (a0 - 3) hx hsA (by omega) (by omega) hxs'
    exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
  · intro x hx hsx hxM
    rcases hnomid x hx (by omega) hxM with h | h
    · have h1 := hsmax x hx hxM h
      omega
    · exact h

theorem freiman_3k4_int_min (S : Finset ℤ) (b : ℕ) (hb : b + 3 ≤ S.card)
    (h : (S + S).card ≤ 2 * S.card - 1 + b) (a : ℤ) (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x) :
    ∃ d : ℤ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = S.gcd (fun x => x - a) := ⟨_, rfl⟩
  have hgdvd : ∀ x ∈ S, g ∣ x - a := by
    intro x hx
    rw [hg]
    exact 𝕺              hx
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, 𝕹                     ] at h0
    have hc : S.card ≤ 1 := card_le_one.2 (fun x hx y hy => by
      have h1 : x - a = 0 := h0 x hx
      have h2 : y - a = 0 := h0 y hy
      omega)
    omega
  obtain ⟨e, he⟩ : ∃ e, e = |g| := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by rw [he]; exact Int.one_le_abs hg0
  have he0 : e ≠ 0 := by omega
  have hedvd : ∀ x ∈ S, e ∣ x - a := by
    intro x hx
    rw [he]
    exact (abs_dvd g _).2 (hgdvd x hx)
  have hrep : ∀ x ∈ S, e * ((x - a) / e) = x - a :=
    fun x hx => Int.mul_ediv_cancel' (hedvd x hx)
  obtain ⟨T, hT⟩ : ∃ T, T = S.image (fun x => (x - a) / e) := ⟨_, rfl⟩
  have hmemT : ∀ x ∈ S, (x - a) / e ∈ T := by
    intro x hx
    rw [hT]
    exact mem_image_of_mem _ hx
  have hTcard : T.card = S.card := by
    rw [hT]
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hxy' : (x - a) / e = (y - a) / e := hxy
    have h1 := hrep x hx
    have h2 := hrep y hy
    rw [hxy'] at h1
    linarith
  have hsum : (S + S).card = (T + T).card := by
    have hST : S + S = (T + T).image (fun t => 2 * a + e * t) := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.1 hz
        refine mem_image.2 ⟨(x - a) / e + (y - a) / e,
          add_mem_add (hmemT x hx) (hmemT y hy), ?_⟩
        have h1 := hrep x hx
        have h2 := hrep y hy
        rw [← hxy, mul_add, h1, h2]
        ring
      · intro hz
        obtain ⟨t, ht, htz⟩ := mem_image.1 hz
        obtain ⟨t1, ht1, t2, ht2, ht12⟩ := mem_add.1 ht
        rw [hT] at ht1 ht2
        obtain ⟨x, hx, hxt⟩ := mem_image.1 ht1
        obtain ⟨y, hy, hyt⟩ := mem_image.1 ht2
        have h1 := hrep x hx
        have h2 := hrep y hy
        have e2 : z = x + y := by
          rw [← htz, ← ht12, ← hxt, ← hyt, mul_add, h1, h2]
          ring
        rw [e2]
        exact add_mem_add hx hy
    rw [hST]
    apply card_image_of_injective
    intro t1 t2 h12
    have h3 : e * t1 = e * t2 := by
      have h4 : 2 * a + e * t1 = 2 * a + e * t2 := h12
      linarith
    exact mul_left_cancel₀ he0 h3
  have h0T : (0 : ℤ) ∈ T := by
    have h1 := hmemT a ha
    rw [sub_self, Int.zero_ediv] at h1
    exact h1
  have hTnonneg : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    rw [hT] at ht
    obtain ⟨x, hx, hxt⟩ := mem_image.1 ht
    rw [← hxt]
    have h1 := hmin x hx
    exact Int.ediv_nonneg (by omega) (by omega)
  have hGenT : ∀ d : ℤ, (∀ x ∈ T, ∀ y ∈ T, d ∣ x - y) → IsUnit d := by
    intro d hd
    have h1 : e * d ∣ g := by
      rw [hg]
      apply 𝕾             
      intro x hx
      have h2 := hd _ (hmemT x hx) 0 h0T
      rw [sub_zero] at h2
      have h3 := mul_dvd_mul_left e h2
      rw [hrep x hx] at h3
      exact h3
    have h2 : e * d ∣ e * 1 := by
      rw [mul_one, he]
      exact (dvd_abs _ _).2 (by rw [← he]; exact h1)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left he0).1 h2)
  have hTne : T.Nonempty := ⟨0, h0T⟩
  obtain ⟨m, hm⟩ : ∃ m, m = T.max' hTne := ⟨_, rfl⟩
  have hmT : m ∈ T := by rw [hm]; exact max'_mem _ _
  have hTle : ∀ t ∈ T, t ≤ m := by
    intro t ht
    have hle := le_max' T t ht
    rw [← hm] at hle
    exact hle
  by_cases hbig : 2 * (T.card : ℤ) ≤ m - 0 + 3
  · have hcore := core T.card T rfl hGenT ⟨0, h0T, m, hmT, hbig⟩
    omega
  · have hE := easy_bound T 0 m h0T hmT hTnonneg hTle (by omega)
    refine ⟨e, he1, fun x hx => ⟨((x - a) / e).toNat, ?_, ?_⟩⟩
    · have h1 := hTle _ (hmemT x hx)
      have h2 := hTnonneg _ (hmemT x hx)
      omega
    · have h2 := hTnonneg _ (hmemT x hx)
      have h1 := hrep x hx
      rw [𝓚                   h2, mul_comm, h1]
      ring

theorem freiman_3k4 (S : Finset ℕ) (b : ℕ) (hb : b + 3 ≤ S.card)
    (h : (S + S).card ≤ 2 * S.card - 1 + b) :
    ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d := by
  classical
  have hne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = S.image (fun n : ℕ => (n : ℤ)) := ⟨_, rfl⟩
  have hcard : T.card = S.card := by
    rw [hT]
    exact card_image_of_injective _ 𝔴                 
  have hsum : (T + T).card = (S + S).card := by
    have hTT : T + T = (S + S).image (fun n : ℕ => (n : ℤ)) := by
      rw [hT]
      ext z
      simp only [mem_add, mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by push_cast; ring⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, by push_cast; ring⟩
    rw [hTT]
    exact card_image_of_injective _ 𝔴                 
  have ha : ((S.min' hne : ℕ) : ℤ) ∈ T := by
    rw [hT]
    exact mem_image_of_mem _ (min'_mem _ _)
  have hmin : ∀ x ∈ T, ((S.min' hne : ℕ) : ℤ) ≤ x := by
    intro x hx
    rw [hT] at hx
    obtain ⟨n, hn, hnx⟩ := mem_image.1 hx
    rw [← hnx]
    exact_mod_cast min'_le _ _ hn
  obtain ⟨d, hd1, hd⟩ := freiman_3k4_int_min T b (by omega) (by omega) _ ha hmin
  refine ⟨S.min' hne, d.toNat, by omega, fun x hx => ?_⟩
  obtain ⟨j, hj, hxj⟩ := hd (x : ℤ) (by rw [hT]; exact mem_image_of_mem _ hx)
  refine ⟨j, by omega, ?_⟩
  have hdn : ((d.toNat : ℕ) : ℤ) = d := 𝓚                   (by omega)
  have hcast : ((x : ℕ) : ℤ) = ((S.min' hne + j * d.toNat : ℕ) : ℤ) := by
    push_cast
    rw [hdn]
    exact hxj
  exact_mod_cast hcast

end OMA.Freiman3k4

namespace OMA.DF.Prop4

open Finset
open scoped Pointwise

theorem card_sumset_le_gen {α : Type*} [AddCancelCommMonoid α] [DecidableEq α] (B : Finset α) :
    ((B ×ˢ B).image (fun p => p.1 + p.2)).card ≤
      3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
  classical
  by_cases h2 : ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂
  · obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := h2
    set B' := (B.erase b₁).erase b₂ with hB'
    set P := (B'.powersetCard 2).image (fun T => ∑ x ∈ T, x) with hP
    have hsub : (B ×ˢ B).image (fun p => p.1 + p.2) ⊆
        (B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪ B.image (fun x => x + x) ∪ P := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := 𝒦.mp                hz
      rw [𝓇                 ] at hxy
      obtain ⟨hx, hy⟩ := hxy
      simp only [𝓁               , 𝒦               ]
      by_cases hx1 : x = b₁
      · exact Or.inl (Or.inl (Or.inl ⟨y, hy, by rw [hx1]⟩))
      by_cases hx2 : x = b₂
      · exact Or.inl (Or.inl (Or.inr ⟨y, hy, by rw [hx2]⟩))
      by_cases hy1 : y = b₁
      · exact Or.inl (Or.inl (Or.inl ⟨x, hx, by rw [hy1, add_comm]⟩))
      by_cases hy2 : y = b₂
      · exact Or.inl (Or.inl (Or.inr ⟨x, hx, by rw [hy2, add_comm]⟩))
      by_cases hxy : x = y
      · exact Or.inl (Or.inr ⟨x, hx, by rw [hxy]⟩)
      · refine Or.inr (𝒦.mpr                ⟨{x, y}, ?_, 𝔉               hxy⟩)
        rw [𝒳                      ]
        refine ⟨?_, 𝔲                hxy⟩
        intro w hw
        rw [𝓂                , 𝓻                   ] at hw
        rw [hB', 𝓔               , 𝓔               ]
        rcases hw with rfl | rfl
        · exact ⟨hx2, hx1, hx⟩
        · exact ⟨hy2, hy1, hy⟩
    have hP4 : P.card ≤ ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
      have hinj : 𝔜                  (fun z : α => b₁ + b₂ + z) := fun u v h => add_left_cancel h
      rw [← 𝓏                              P hinj]
      apply 𝒰                  
      intro z hz
      obtain ⟨w, hw, rfl⟩ := 𝒦.mp                hz
      obtain ⟨T, hT, rfl⟩ := 𝒦.mp                hw
      rw [𝒳                      ] at hT
      have hT1 : b₁ ∉ T := fun h => by
        have := hT.1 h
        rw [hB', 𝓔               , 𝓔               ] at this
        exact this.2.1 rfl
      have hT2 : b₂ ∉ T := fun h => by
        have := hT.1 h
        rw [hB', 𝓔               ] at this
        exact this.1 rfl
      have hT2' : b₂ ∉ insert b₁ T := by
        rw [𝓂                ]
        rintro (h | h)
        · exact hne h.symm
        · exact hT2 h
      refine 𝒦.mpr                ⟨insert b₂ (insert b₁ T), ?_, ?_⟩
      · rw [𝒳                      ]
        refine ⟨?_, ?_⟩
        · intro w hw
          rw [𝓂                , 𝓂                ] at hw
          rcases hw with rfl | rfl | hw
          · exact hb₂
          · exact hb₁
          · have := hT.1 hw
            rw [hB', 𝓔               , 𝓔               ] at this
            exact this.2.2
        · rw [𝒷                            hT2', 𝒷                            hT1, hT.2]
      · rw [𝓢                 hT2', 𝓢                 hT1]
        simp only [add_assoc, add_left_comm b₂ b₁]
    calc ((B ×ˢ B).image (fun p => p.1 + p.2)).card
        ≤ ((B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪
            B.image (fun x => x + x) ∪ P).card := 𝒰                   hsub
      _ ≤ ((B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪
            B.image (fun x => x + x)).card + P.card := 𝒾                    _ _
      _ ≤ (B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)).card +
            (B.image (fun x => x + x)).card + P.card :=
          𝓙                    (𝒾                    _ _) _
      _ ≤ (B.image (fun x => b₁ + x)).card + (B.image (fun x => b₂ + x)).card +
            (B.image (fun x => x + x)).card + P.card :=
          𝓙                    (𝓙                    (𝒾                    _ _) _) _
      _ ≤ B.card + B.card + B.card + P.card :=
          𝓙                    (𝕄              (𝕄              𝓘                   
            𝓘                   ) 𝓘                   ) _
      _ ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by omega
  · have hall : ∀ x ∈ B, ∀ y ∈ B, x = y := by
      intro x hx y hy
      by_contra hxy
      exact h2 ⟨x, hx, y, hy, hxy⟩
    have hsub : (B ×ˢ B).image (fun p => p.1 + p.2) ⊆ B.image (fun x => x + x) := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := 𝒦.mp                hz
      rw [𝓇                 ] at hxy
      exact 𝒦.mpr                ⟨x, hxy.1, by rw [hall x hxy.1 y hxy.2]⟩
    calc ((B ×ˢ B).image (fun p => p.1 + p.2)).card
        ≤ (B.image (fun x => x + x)).card := 𝒰                   hsub
      _ ≤ B.card := 𝓘                   
      _ ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by omega

open scoped Pointwise in
 
theorem card_add_self_le_gen {α : Type*} [AddCancelCommMonoid α] [DecidableEq α] (B : Finset α) :
    (B + B).card ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
  have h : B + B = (B ×ˢ B).image (fun p => p.1 + p.2) := by
    ext z
    simp only [𝔹             , 𝒦               , 𝓇                 , Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  rw [h]
  exact card_sumset_le_gen B

lemma exists_pair_sum {I : Finset ℕ} {l z : ℕ} (hI : ∀ i ∈ I, i < l) (hz1 : l ≤ z + 1)
    (hz2 : z + 2 ≤ 2 * I.card) : ∃ i ∈ I, ∃ i' ∈ I, i + i' = z := by
  by_contra hcon
  have hinj : 𝓿         (fun i => z - i) (I : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hI x hx
    have h2 := hI y hy
    dsimp only at hxy
    omega
  have hdisj : Disjoint I (I.image (fun i => z - i)) := by
    refine 𝒸.mpr                    fun i hi hi2 => ?_
    obtain ⟨i', hi', rfl⟩ := 𝒦.mp                hi2
    have h2 := hI i' hi'
    exact hcon ⟨z - i', hi, i', hi', by omega⟩
  have hsub : I ∪ I.image (fun i => z - i) ⊆ 𝒞            (z + 1) := by
    intro x hx
    rw [𝒯               ]
    rcases 𝓁.mp                hx with h | h
    · have := hI x h
      omega
    · obtain ⟨i', _, rfl⟩ := 𝒦.mp                h
      omega
  have hcard := 𝒰                   hsub
  rw [𝒱                             hdisj, 𝒹                          hinj,
    𝓃                ] at hcard
  omega

section progression

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

lemma two_mem {S : Finset α} {a d : α} {l : ℕ}
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) {z : ℕ} (hz1 : l ≤ z + 1)
    (hz2 : z + 2 ≤ 2 * S.card) : 2 • a + z • d ∈ S + S := by
  classical
  set I := (𝒞            l).filter (fun i => a + i • d ∈ S) with hIdef
  have hcard : S.card ≤ I.card := by
    have hsub : S ⊆ I.image (fun i => a + i • d) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := hS x hx
      exact 𝒦.mpr                ⟨i, 𝒢.mpr                 ⟨𝒯.mpr                hi, hx⟩, rfl⟩
    exact (𝒰                   hsub).trans 𝓘                   
  have hI : ∀ i ∈ I, i < l := fun i hi => 𝒯.mp                (𝒢.mp                 hi).1
  obtain ⟨i, hi, i', hi', hsum⟩ := exists_pair_sum hI hz1 (by omega)
  have h1 : a + i • d ∈ S := (𝒢.mp                 hi).2
  have h2 : a + i' • d ∈ S := (𝒢.mp                 hi').2
  have h3 : 2 • a + z • d = (a + i • d) + (a + i' • d) := by
    rw [← hsum, add_nsmul, two_nsmul]
    abel
  rw [h3]
  exact 𝓯                  h1 h2

lemma even_mem {S : Finset α} {a d : α} {l : ℕ}
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) (hl1 : 1 ≤ l) (hl : l + 1 ≤ 2 * S.card)
    (m : ℕ) : ∀ j : ℕ, j ≤ m * (2 * S.card - 1 - l) →
      (2 * m) • a + (m * (l - 1) + j) • d ∈ (2 * m) • S := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ m ih =>
    intro j hj
    have hsplit : ∃ j1 j2 : ℕ, j = j1 + j2 ∧ j1 ≤ m * (2 * S.card - 1 - l) ∧
        j2 ≤ 2 * S.card - 1 - l := by
      rw [𝓰           ] at hj
      by_cases hc : j ≤ m * (2 * S.card - 1 - l)
      · exact ⟨j, 0, by omega, hc, 𝒿           _⟩
      · exact ⟨m * (2 * S.card - 1 - l), j - m * (2 * S.card - 1 - l), by omega, le_refl _,
          by omega⟩
    obtain ⟨j1, j2, rfl, hj1, hj2⟩ := hsplit
    have h1 := ih j1 hj1
    have h2 : 2 • a + (l - 1 + j2) • d ∈ S + S := two_mem hS (by omega) (by omega)
    have e1 : (2 * (m + 1)) • S = (2 * m) • S + (S + S) := by
      rw [𝕍           , add_nsmul, two_nsmul]
    have e2 : (2 * (m + 1)) • a + ((m + 1) * (l - 1) + (j1 + j2)) • d =
        ((2 * m) • a + (m * (l - 1) + j1) • d) + (2 • a + (l - 1 + j2) • d) := by
      have e3 : (m + 1) * (l - 1) + (j1 + j2) = (m * (l - 1) + j1) + (l - 1 + j2) := by ring
      rw [e3, 𝕍           , add_nsmul, add_nsmul]
      abel
    rw [e1, e2]
    exact 𝓯                  h1 h2

lemma nsmul_nonempty {S : Finset α} (hne : S.Nonempty) (h : ℕ) : (h • S).Nonempty := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [succ_nsmul]
    exact ih.add hne

theorem exists_progression {S : Finset α} {a d : α} {l : ℕ} (hne : S.Nonempty)
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) (h : ℕ) :
    ∃ x₀ : α, ∀ j : ℕ, j ≤ (h / 2) * (2 * S.card - 1 - l) → x₀ + j • d ∈ h • S := by
  by_cases hl : l + 1 ≤ 2 * S.card
  · have hl1 : 1 ≤ l := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i, hi, _⟩ := hS x hx
      omega
    rcases Nat.even_or_odd' h with ⟨m, rfl | rfl⟩
    · refine ⟨(2 * m) • a + (m * (l - 1)) • d, fun j hj => ?_⟩
      have hm : 2 * m / 2 = m := by omega
      rw [hm] at hj
      have := even_mem hS hl1 hl m j hj
      rw [add_nsmul, ← add_assoc] at this
      exact this
    · obtain ⟨s, hs⟩ := hne
      refine ⟨((2 * m) • a + (m * (l - 1)) • d) + s, fun j hj => ?_⟩
      have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm] at hj
      have h1 := even_mem hS hl1 hl m j hj
      have e : ((2 * m) • a + (m * (l - 1)) • d) + s + j • d =
          ((2 * m) • a + (m * (l - 1) + j) • d) + s := by
        rw [add_nsmul]
        abel
      rw [e, succ_nsmul]
      exact 𝓯                  h1 hs
  · obtain ⟨x, hx⟩ := nsmul_nonempty hne h
    refine ⟨x, fun j hj => ?_⟩
    have h0 : 2 * S.card - 1 - l = 0 := by omega
    rw [h0, 𝔅           ] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hx

end progression

lemma exists_enum : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.exists_enum := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.exists_enum

lemma pair_eq {T T' : Finset ℕ} (hT : T.card = 2) (hT' : T'.card = 2)
    (hs : ∑ y ∈ T, y = ∑ y ∈ T', y) {a : ℕ} (ha : a ∈ T) (ha' : a ∈ T') : T = T' := by
  obtain ⟨b, hb⟩ := 𝔫.mp                 
    (by rw [𝓆                        ha, hT] : (T.erase a).card = 1)
  obtain ⟨b', hb'⟩ := 𝔫.mp                 
    (by rw [𝓆                        ha', hT'] : (T'.erase a).card = 1)
  have h1 : a + ∑ y ∈ T.erase a, y = ∑ y ∈ T, y := 𝓪                    T (fun y => y) ha
  have h2 : a + ∑ y ∈ T'.erase a, y = ∑ y ∈ T', y := 𝓪                    T' (fun y => y) ha'
  rw [hb, 𝓨                   ] at h1
  rw [hb', 𝓨                   ] at h2
  have hbb : b = b' := by omega
  rw [← 𝔤                   ha, ← 𝔤                   ha', hb, hb', hbb]

lemma greedy (B G : Finset ℕ) (x : ℕ) (h : G.card < ((𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒜                   2 B))).card) :
    ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 ∧ ∑ y ∈ T, y = x ∧ Disjoint T G := by
  by_contra hcon
  have hall : ∀ T ∈ (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒜                   2 B)), ∃ a, a ∈ T ∧ a ∈ G := by
    intro T hT
    rw [𝒢                , 𝒳                      ] at hT
    by_contra hno
    exact hcon ⟨T, hT.1.1, hT.1.2, hT.2, 𝒸.mpr                    fun a ha hG => hno ⟨a, ha, hG⟩⟩
  choose! g hg using hall
  have hle : ((𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒜                   2 B))).card ≤ G.card := by
    refine 𝓛                            g (fun T hT => (hg T hT).2) ?_
    intro T hT T' hT' hgg
    have hT1 := hT
    have hT1' := hT'
    rw [𝓀             , 𝒢                , 𝒳                      ] at hT1 hT1'
    refine pair_eq hT1.1.2 hT1'.1.2 (by rw [hT1.2, hT1'.2]) (hg T hT).1 ?_
    rw [hgg]
    exact (hg T' hT').1
  omega

lemma hfold_distinct (B : Finset ℕ) (v : ℕ) : ∀ h : ℕ, 2 * h ≤ v + 2 →
    ∀ x ∈ h • (𝒩             (fun xx : ℕ => v < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 B)).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B))), ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * h ∧ ∑ y ∈ T, y = x := by
  intro h
  induction h with
  | zero =>
    intro _ x hx
    rw [zero_nsmul, 𝕯              ] at hx
    exact ⟨∅, 𝔦                   _, by simp, by simp [hx]⟩
  | succ h ih =>
    intro hh x hx
    rw [succ_nsmul, 𝔹             ] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨T, hTB, hTc, rfl⟩ := ih (by omega) y hy
    have hz2 := (𝒢.mp                 hz).2
    obtain ⟨T2, h2B, h2c, rfl, hdis⟩ := greedy B T z (by omega)
    refine ⟨T ∪ T2, 𝒽                   hTB h2B, ?_, ?_⟩
    · rw [𝒱                             hdis.symm, hTc, h2c]
      omega
    · rw [𝓎                hdis.symm]

lemma sumset_le (B : Finset ℕ) (v : ℕ) (hv : 2 ≤ v) :
    ((𝒩             (fun xx : ℕ => v < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 B)).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B))) + (𝒩             (fun xx : ℕ => v < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 B)).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B)))).card ≤ ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 B))).card := by
  refine 𝒰                   fun x hx => ?_
  rw [← two_nsmul] at hx
  obtain ⟨T, hTB, hTc, hTs⟩ := hfold_distinct B v 2 (by omega) x hx
  exact 𝒦.mpr                ⟨T, 𝒳.mpr                       ⟨hTB, hTc⟩, hTs⟩

lemma pairs_sub (B : Finset ℕ) : (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B)) ⊆ B + B := by
  intro x hx
  obtain ⟨T, hT, rfl⟩ := 𝒦.mp                hx
  rw [𝒳                      ] at hT
  obtain ⟨p, q, hpq, rfl⟩ := 𝖀.mp                  hT.2
  rw [𝔉               hpq]
  exact 𝓯                  (hT.1 (𝔘                      _ _))
    (hT.1 (𝕱                        (𝕰                         _)))

lemma wall_card (L u : ℕ) : (L - u) * u ≤ ((𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))).card := by
  have h := 𝓛                            (s := 𝒞            (L - u) ×ˢ 𝒞            u)
    (t := (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))) (fun q : ℕ × ℕ => (q.1, q.1 + 1 + q.2)) (by
      intro q hq
      rw [𝓀             , 𝓇                 , 𝒯               , 𝒯               ] at hq
      rw [𝓀             , 𝒢                , 𝓇                 , 𝒯               ,
        𝒯               ]
      dsimp only
      omega) (by
      intro q hq q' hq' hqq
      rw [Prod.mk.injEq] at hqq
      exact Prod.ext hqq.1 (by omega))
  rw [𝓼                  , 𝓃                , 𝓃                ] at h
  exact h

lemma nest {f : ℕ → ℕ} (hf : StrictMono f) {q q' : ℕ × ℕ}
    (h : f q.1 + f q.2 = f q'.1 + f q'.2) (hlt : q.1 < q'.1) : q'.2 < q.2 := by
  have := hf hlt
  exact hf.lt_iff_lt.mp (by omega)

lemma nest0 {f : ℕ → ℕ} (hf : StrictMono f) {q q' : ℕ × ℕ}
    (h : f q.1 + f q.2 = f q'.1 + f q'.2) (heq : q.1 = q'.1) : q = q' := by
  refine Prod.ext heq (hf.injective ?_)
  rw [heq] at h
  omega

lemma fib_card {f : ℕ → ℕ} (hf : StrictMono f) (L u x : ℕ) :
    2 * ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).card ≤ u + 1 := by
  rcases ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).eq_empty_or_nonempty with he | hne
  · rw [he]
    simp
  have hmem : ∀ q ∈ (𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))), q.1 < q.2 ∧ q.2 ≤ q.1 + u ∧ f q.1 + f q.2 = x := by
    intro q hq
    have h1 := 𝒢.mp                 hq
    have h2 := (𝒢.mp                 h1.1).2
    exact ⟨h2.1, h2.2, h1.2⟩
  have hsum : ∀ q ∈ (𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))), ∀ q' ∈ (𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))),
      f q.1 + f q.2 = f q'.1 + f q'.2 := by
    intro q hq q' hq'
    rw [(hmem q hq).2.2, (hmem q' hq').2.2]
  obtain ⟨p0, hp0, hmin⟩ := 𝔖                       ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))) (fun q => q.1) hne
  have hbd : ∀ q ∈ (𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))), p0.1 ≤ q.1 ∧ q.2 ≤ p0.2 := by
    intro q hq
    refine ⟨hmin q hq, ?_⟩
    rcases eq_or_lt_of_le (hmin q hq) with h | h
    · rw [nest0 hf (hsum p0 hp0 q hq) h]
    · exact (nest hf (hsum p0 hp0 q hq) h).le
  have hinj1 : 𝓿         (fun q : ℕ × ℕ => q.1) (((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq q' hq' h
    exact nest0 hf (hsum q hq q' hq') h
  have hinj2 : 𝓿         (fun q : ℕ × ℕ => q.2) (((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq q' hq' h
    dsimp only at h
    rcases lt_trichotomy q.1 q'.1 with h1 | h1 | h1
    · have := nest hf (hsum q hq q' hq') h1
      omega
    · exact nest0 hf (hsum q hq q' hq') h1
    · have := nest hf (hsum q' hq' q hq) h1
      omega
  have hdisj : Disjoint (((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).image (fun q : ℕ × ℕ => q.1))
      (((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).image (fun q : ℕ × ℕ => q.2)) := by
    refine 𝒸.mpr                    fun i hi hi' => ?_
    obtain ⟨q, hq, rfl⟩ := 𝒦.mp                hi
    obtain ⟨q', hq', hqq⟩ := 𝒦.mp                hi'
    have h1 := (hmem q hq).1
    have h2 := (hmem q' hq').1
    have := nest hf (hsum q' hq' q hq) (by omega)
    omega
  have hsub : ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).image (fun q : ℕ × ℕ => q.1) ∪
      ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).image (fun q : ℕ × ℕ => q.2) ⊆ 𝔀          p0.1 (p0.1 + u) := by
    intro i hi
    rw [𝓮             ]
    have h0 := hmem p0 hp0
    rcases 𝓁.mp                hi with h | h
    · obtain ⟨q, hq, rfl⟩ := 𝒦.mp                h
      have h1 := hbd q hq
      have h2 := hmem q hq
      omega
    · obtain ⟨q, hq, rfl⟩ := 𝒦.mp                h
      have h1 := hbd q hq
      have h2 := hmem q hq
      omega
  have hcard := 𝒰                   hsub
  rw [𝒱                             hdisj, 𝒹                          hinj1,
    𝒹                          hinj2, 𝔡           ] at hcard
  omega

lemma pair_mem {f : ℕ → ℕ} (hf : StrictMono f) {L u : ℕ} {q : ℕ × ℕ} (hq : q ∈ (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))) :
    ({f q.1, f q.2} : Finset ℕ) ∈ 𝒜                   2 ((𝒞            L).image f) ∧
      ∑ y ∈ ({f q.1, f q.2} : Finset ℕ), y = f q.1 + f q.2 := by
  have h1 := 𝒢.mp                 hq
  have h2 := 𝓇.mp                  h1.1
  have hne : f q.1 ≠ f q.2 := hf.injective.ne (by omega)
  refine ⟨𝒳.mpr                       ⟨?_, 𝔲                hne⟩, 𝔉               hne⟩
  intro y hy
  rw [𝓂                , 𝓻                   ] at hy
  rcases hy with rfl | rfl
  · exact 𝓠                       f h2.1
  · exact 𝓠                       f h2.2

lemma fib_le_reps {f : ℕ → ℕ} (hf : StrictMono f) (L u x : ℕ) :
    ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).card ≤ ((𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒜                   2 ((𝒞            L).image f)))).card := by
  refine 𝓛                            (fun q : ℕ × ℕ => ({f q.1, f q.2} : Finset ℕ)) ?_ ?_
  · intro q hq
    have h1 := 𝒢.mp                 hq
    have h2 := pair_mem hf h1.1
    exact 𝓀.mpr              (𝒢.mpr                 ⟨h2.1, by rw [h2.2]; exact h1.2⟩)
  · intro q hq q' hq' hqq
    have h1 := 𝒢.mp                 hq
    have h1' := 𝒢.mp                 hq'
    have h2 := (𝒢.mp                 h1.1).2
    have h2' := (𝒢.mp                 h1'.1).2
    have hsum : f q.1 + f q.2 = f q'.1 + f q'.2 := by rw [h1.2, h1'.2]
    have hin : f q.1 ∈ ({f q'.1, f q'.2} : Finset ℕ) := by
      have hqq' : ({f q.1, f q.2} : Finset ℕ) = {f q'.1, f q'.2} := hqq
      rw [← hqq']
      exact 𝔘                      _ _
    rw [𝓂                , 𝓻                   ] at hin
    rcases hin with h | h
    · exact nest0 hf hsum (hf.injective h)
    · have h3 : q.1 = q'.2 := hf.injective h
      have := nest hf hsum.symm (by omega : q'.1 < q.1)
      omega

lemma count {f : ℕ → ℕ} (hf : StrictMono f) (L u v : ℕ) :
    2 * ((L - u) * u) ≤ ((𝒩             (fun xx : ℕ => v < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 ((𝒞            L).image f))).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f))))).card * (u + 1) +
      2 * v * ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f)))).card := by
  have hW := wall_card L u
  have hfw : ((𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))).card = ∑ x ∈ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f))), ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).card :=
    𝖁                                 (f := fun q : ℕ × ℕ => f q.1 + f q.2) (by
      intro q hq
      have h2 := pair_mem hf (𝓀.mp              hq)
      exact 𝓀.mpr              (𝒦.mpr                ⟨_, h2.1, h2.2⟩))
  have hterm : ∀ x ∈ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f))), 2 * ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).card ≤
      (if v < ((𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒜                   2 ((𝒞            L).image f)))).card then u + 1 else 0) + 2 * v := by
    intro x _
    split_ifs with hc
    · have := fib_card hf L u x
      omega
    · have := fib_le_reps hf L u x
      omega
  have hsumite : ∑ x ∈ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f))),
      (if v < ((𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒜                   2 ((𝒞            L).image f)))).card then u + 1 else 0) =
      ((𝒩             (fun xx : ℕ => v < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 ((𝒞            L).image f))).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f))))).card * (u + 1) := by
    rw [← 𝕝                , 𝓒               , smul_eq_mul]
  calc 2 * ((L - u) * u) ≤ 2 * ((𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L))).card := 𝒬                   2 hW
    _ = ∑ x ∈ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f))), 2 * ((𝒩             (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒩             (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞            L ×ˢ 𝒞            L)))).card := by
        rw [hfw, 𝓭             ]
    _ ≤ ∑ x ∈ (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f))),
          ((if v < ((𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒜                   2 ((𝒞            L).image f)))).card then u + 1 else 0) + 2 * v) :=
        𝒻                 hterm
    _ = ((𝒩             (fun xx : ℕ => v < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 ((𝒞            L).image f))).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f))))).card * (u + 1) +
          2 * v * ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 ((𝒞            L).image f)))).card := by
        rw [𝓑                     , hsumite, 𝓒               , smul_eq_mul]
        ring

lemma arith1 {L u w n X : ℕ} (hL : 10000000 ≤ L) (hu : L / 1000 = u) (hw : L / 1000000 = w)
    (hX : 10 * X ≤ 88 * L) (hc : 2 * ((L - u) * u) ≤ n * (u + 1) + 2 * (2 * w) * X) :
    196 * L ≤ 100 * n := by
  by_contra hcon
  have hn : 100 * n ≤ 196 * L := by omega
  have hu1 : 1000 * u ≤ L := by omega
  have hu2 : L ≤ 1000 * u + 999 := by omega
  have hw1 : 1000000 * w ≤ L := by omega
  have hu3 : 10000 ≤ u := by omega
  have s1 : w * (10 * X) ≤ w * (88 * L) := 𝒬                   w hX
  have s2 : 1000000 * w * L ≤ L * L := 𝒪                    L hw1
  have s3 : L * L ≤ L * (1000 * u + 999) := 𝒬                   L hu2
  have s4 : 999 * L * u ≤ 1000 * (L - u) * u := 𝒪                    u (by omega)
  have s5 : 100 * n * (u + 1) ≤ 196 * L * (u + 1) := 𝒪                    _ hn
  have s6 : 10000 * L ≤ u * L := 𝒪                    L hu3
  nlinarith

lemma arith3 {L w m j : ℕ} (hL : 10000000 ≤ L) (hw : L / 1000000 = w)
    (hm : 8 * L ≤ 100 * m + 200) (hj : 100000000 * j < L * L) : j ≤ (w / 2) * m := by
  obtain ⟨c, hc⟩ : ∃ c, w / 2 = c := ⟨_, rfl⟩
  rw [hc]
  have hc1 : L ≤ 2000000 * c + 1999999 := by omega
  have hc2 : 2000000 * c ≤ L := by omega
  have t1 : c * (8 * L) ≤ c * (100 * m + 200) := 𝒬                   c hm
  have t2 : L * (8 * L) ≤ (2000000 * c + 1999999) * (8 * L) := 𝒪                    _ hc1
  have t4 : 10000000 * L ≤ L * L := 𝒪                    L hL
  have : L * L ≤ 100000000 * (c * m) := by nlinarith
  omega

theorem prop4_explicit
    (hF : ∀ (S : Finset ℕ) (b : ℕ), b + 3 ≤ S.card → (S + S).card ≤ 2 * S.card - 1 + b →
      ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d)
    (B : Finset ℕ) (hL : 10 ^ 7 ≤ B.card)
    (h4 : 10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card) :
    ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
      ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d := by
  obtain ⟨f, hf, hB⟩ := exists_enum B
  have h33 := card_add_self_le_gen B
  obtain ⟨L, hLdef⟩ : ∃ L, B.card = L := ⟨_, rfl⟩
  rw [hLdef] at hL h4 hB h33 ⊢
  have e6 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
  have e7 : (10 : ℕ) ^ 7 = 10000000 := by norm_num
  have e8 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
  rw [e7] at hL
  rw [e6, e8]
  obtain ⟨u, hu⟩ : ∃ u, L / 1000 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, L / 1000000 = w := ⟨_, rfl⟩
  have hcount := count hf L u (2 * w)
  rw [← hB] at hcount
  have hQ := 𝒰                   (pairs_sub B)
  have hD := sumset_le B (2 * w) (by omega)
  obtain ⟨F, hFdef⟩ : ∃ F, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   4 B))).card = F := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X, ((𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B))).card = X := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, ((𝒩             (fun xx : ℕ => (2 * w) < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 B)).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B)))).card = n := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, ((𝒩             (fun xx : ℕ => (2 * w) < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 B)).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B))) + (𝒩             (fun xx : ℕ => (2 * w) < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 B)).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B)))).card = D := ⟨_, rfl⟩
  rw [hFdef] at h4 h33 hD
  rw [hXdef] at hQ hcount
  rw [hn] at hcount
  rw [hDdef] at hD
  have hn196 : 196 * L ≤ 100 * n := arith1 hL hu hw (by omega) hcount
  obtain ⟨b, hb⟩ : ∃ b, D + 1 - 2 * n = b := ⟨_, rfl⟩
  obtain ⟨a, d, hd, hAP⟩ := hF ((𝒩             (fun xx : ℕ => (2 * w) < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 B)).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B)))) b (by rw [hn]; omega) (by rw [hDdef, hn]; omega)
  have hne : ((𝒩             (fun xx : ℕ => (2 * w) < (𝒩             (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒜                   2 B)).card) (𝒥            (fun T => ∑ x ∈ T, x) (𝒜                   2 B)))).Nonempty := 𝓌.mp               (by omega)
  obtain ⟨x₀, hx₀⟩ := exists_progression (a := a) (d := d) (l := n + b) hne (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := hAP x hx
    rw [hn] at hj
    exact ⟨j, hj, by rw [smul_eq_mul]⟩) w
  rw [hn] at hx₀
  refine ⟨x₀, d, hd, fun j hj => ?_⟩
  rw [pow_two] at hj
  have hjle : j ≤ (w / 2) * (2 * n - 1 - (n + b)) := arith3 hL hw (by omega) hj
  have hmem := hx₀ j hjle
  rw [smul_eq_mul] at hmem
  rw [hw]
  exact hfold_distinct B (2 * w) w (by omega) _ hmem

theorem prop4
    (hF : ∀ (S : Finset ℕ) (b : ℕ), b + 3 ≤ S.card → (S + S).card ≤ 2 * S.card - 1 + b →
      ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d) :
    ∃ L₀ : ℕ, ∀ B : Finset ℕ, L₀ ≤ B.card →
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card →
      ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d :=
  ⟨10 ^ 7, fun B hL h4 => prop4_explicit hF B hL h4⟩

theorem prop4_unconditional :
    ∃ L₀ : ℕ, ∀ B : Finset ℕ, L₀ ≤ B.card →
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card →
      ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d :=
  prop4 OMA.Freiman3k4.freiman_3k4

end OMA.DF.Prop4

namespace OMA.P_Erdos875_DF_AbsorberInput

theorem absorber_input : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ C : Finset ℕ, C ⊆ A ∧ ∃ x0 δ : ℕ, C.card = A.card / (4 * 10 ^ 6) ∧ 1 ≤ δ ∧
      ∀ j : ℕ, 10 ^ 8 * j < C.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ C ∧ T.card = 2 * (C.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * δ := by
  obtain ⟨N₂, hN₂⟩ := OMA.DF.Prop2.prop2
  obtain ⟨L₀, hL₀⟩ := OMA.DF.Prop4.prop4_unconditional
  refine ⟨max N₂ ((4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : (4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 4 * 10 ^ 6 * (L₀ + 1) + 100 ≤ A.card := by
    by_contra hc
    have h0 : A.card + 3 ≤ 4 * (4 * 10 ^ 6 * (L₀ + 1) + 100) := by omega
    have h1 : A.card * (A.card + 3) ≤
        (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) :=
      𝓅              (by omega) h0
    have h2 : (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) =
        4 * (4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2 := by ring
    have h3 : A.card * (A.card + 3) < (4 * 10 ^ 6 * (L₀ + 1) + 100) * (A.card + 3) :=
      𝔒                           (by omega) (by omega)
    have h4 : (4 * 10 ^ 6 * (L₀ + 1) + 100) * (A.card + 3) ≤
        (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) :=
      𝒬                   _ h0
    omega
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact 𝓲.mp                 (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, 𝓐.mpr                 h1, rfl, rfl⟩ ⟨T₂, 𝓐.mpr                 h2, rfl, heq.symm⟩
  have hkk : 100 * A.card ≤ A.card * A.card := 𝒪                    _ (by omega)
  have hexp : A.card * (A.card + 3) = A.card * A.card + 3 * A.card := by ring
  have hsq : A.card ^ 2 = A.card * A.card := sq _
  have hL : L₀ + 1 ≤ A.card / (4 * 10 ^ 6) := by
    rw [𝔨                     (by norm_num)]; omega
  have hL2 : 2000 * (A.card / (4 * 10 ^ 6)) ≤ A.card := by
    have := 𝔂                   A.card (4 * 10 ^ 6)
    omega
  obtain ⟨B, hBA, hBc, hB4⟩ := hN₂ N hN1 A hA hadmF (by rw [hsq]; omega)
    (A.card / (4 * 10 ^ 6)) (by omega) hL2
  obtain ⟨x0, d, hd, hP⟩ := hL₀ B (by omega) (by rw [hBc]; omega)
  exact ⟨B, hBA, x0, d, hBc, hd, hP⟩

end OMA.P_Erdos875_DF_AbsorberInput

theorem _root_.OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Erdos875_DF_AbsorberInput.absorber_input
end
end CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1
end

section
namespace CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H2
section
namespace OMA.DF.Prop1

open Finset

lemma packing : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.packing := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.packing

lemma sum_range_quad : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.sum_range_quad := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.sum_range_quad

lemma sum_Ico_quad : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.sum_Ico_quad := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.sum_Ico_quad

theorem prop1_explicit : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.prop1_explicit := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.prop1_explicit

theorem prop1 : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    (∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x) →
    9604 * N ≤ 2500 * A.card ^ 2 →
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 144 * (s * (A.card - s)) :=
  ⟨10 ^ 8, fun _ hN _ hsub hadm hcard => prop1_explicit hN hsub hadm hcard⟩

end OMA.DF.Prop1

namespace OMA.P_Erdos875_DF_SmallSumset

theorem small_sumset : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N := by
  obtain ⟨N₁, hN₁⟩ := OMA.DF.Prop1.prop1
  refine ⟨max N₁ (10 ^ 6), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 10 ^ 6 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 100 ≤ A.card := by
    by_contra hc
    have h1 : A.card * (A.card + 3) ≤ 99 * (99 + 3) := 𝓅              (by omega) (by omega)
    omega
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact 𝓲.mp                 (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, 𝓐.mpr                 h1, rfl, rfl⟩ ⟨T₂, 𝓐.mpr                 h2, rfl, heq.symm⟩
  have hkk : 100 * A.card ≤ A.card * A.card := 𝒪                    _ hk
  have hexp : A.card * (A.card + 3) = A.card * A.card + 3 * A.card := by ring
  have hsq : A.card ^ 2 = A.card * A.card := sq _
  obtain ⟨s, hs1, hs2, hs3⟩ := hN₁ N hN1 A hA hadmF (by rw [hsq]; omega)
  have hstr := OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.straus_bound hA hadm
  refine ⟨s, hs1, hs2, ?_⟩
  have hsk : 4 * (s * (A.card - s)) ≤ A.card * A.card := by
    obtain ⟨d, hd⟩ : ∃ d, A.card = s + d := ⟨A.card - s, by omega⟩
    rw [hd, 𝔛                      ]
    nlinarith [sq_nonneg ((s : ℤ) - d)]
  omega

end OMA.P_Erdos875_DF_SmallSumset

theorem _root_.OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos875_DF_SmallSumset.small_sumset
end
end CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H2
end

section
theorem OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.H1 :=
  OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.main OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1 OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H2
end

section
namespace CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H2
section
theorem OMA.e875_sums (B : Finset ℕ) : ∀ r : ℕ, r ≤ B.card →
    r * (B.card - r) + 1 ≤ ((B.powersetCard r).image (fun T => ∑ x ∈ T, x)).card := by
  classical
  induction B using 𝔔                       with
  | empty =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    simp
  | insert M s hM ih =>
    intro r hr
    have hMs : M ∉ s := fun h => lt_irrefl _ (hM M h)
    rw [𝒷                            hMs] at hr ⊢
    by_cases hrs : r ≤ s.card
    · obtain ⟨d, hd⟩ := 𝓣                       hrs
      have ih' := ih r hrs
      obtain ⟨T', hT', hmax⟩ := 𝕻                       (s.powersetCard r)
        (fun T => ∑ x ∈ T, x) (𝔊.mpr                            hrs)
      rw [𝒳                      ] at hT'
      have hle : ∀ t ∈ T', t ≤ ∑ x ∈ T', x := fun t ht =>
        𝓩                    (f := fun x => x) (fun _ _ => 𝒿           _) ht
      have hJ : (T'.image (fun t => (∑ x ∈ T', x) - t + M)).card = r := by
        rw [𝒹                         , hT'.2]
        intro a ha b hb hab
        have h1 := hle a ha
        have h2 := hle b hb
        have hab' : (∑ x ∈ T', x) - a + M = (∑ x ∈ T', x) - b + M := hab
        omega
      have hdisj : Disjoint ((s.powersetCard r).image (fun T => ∑ x ∈ T, x))
          (T'.image (fun t => (∑ x ∈ T', x) - t + M)) := by
        rw [𝒸                   ]
        intro v hv hv'
        obtain ⟨T, hT, rfl⟩ := 𝒦.mp                hv
        obtain ⟨t, ht, he⟩ := 𝒦.mp                hv'
        have h1 : ∑ x ∈ T, x ≤ ∑ x ∈ T', x := hmax T hT
        have h2 := hle t ht
        have h3 := hM t (hT'.1 ht)
        have he' : (∑ x ∈ T', x) - t + M = ∑ x ∈ T, x := he
        omega
      have hsub : ((s.powersetCard r).image (fun T => ∑ x ∈ T, x)) ∪
          (T'.image (fun t => (∑ x ∈ T', x) - t + M)) ⊆
          ((insert M s).powersetCard r).image (fun T => ∑ x ∈ T, x) := by
        intro v hv
        rcases 𝓁.mp                hv with hv | hv
        · obtain ⟨T, hT, rfl⟩ := 𝒦.mp                hv
          rw [𝒳                      ] at hT
          exact 𝒦.mpr                ⟨T, 𝒳.mpr                      
            ⟨hT.1.trans (𝕠                    _ _), hT.2⟩, rfl⟩
        · obtain ⟨t, ht, rfl⟩ := 𝒦.mp                hv
          have hMe : M ∉ T'.erase t := fun h => hMs (hT'.1 (𝓉                       h))
          refine 𝒦.mpr                ⟨insert M (T'.erase t), 𝒳.mpr                       ⟨?_, ?_⟩, ?_⟩
          · exact 𝕶                           _ ((𝔥                   _ _).trans hT'.1)
          · rw [𝒷                            hMe, 𝓆                        ht, hT'.2]
            have : 0 < T'.card := 𝓌.mpr               ⟨t, ht⟩
            omega
          · show ∑ x ∈ insert M (T'.erase t), x = (∑ x ∈ T', x) - t + M
            rw [𝓢                 hMe]
            have h5 : ∑ x ∈ T'.erase t, x + t = ∑ x ∈ T', x :=
              𝔞                    T' (fun x => x) ht
            omega
      have hc := 𝒰                   hsub
      rw [𝒱                             hdisj, hJ] at hc
      have e1 : s.card + 1 - r = d + 1 := by omega
      have e2 : s.card - r = d := by omega
      rw [e1]
      rw [e2] at ih'
      have : r * (d + 1) = r * d + r := by ring
      omega
    · have hr' : r = s.card + 1 := by omega
      have hne : ((insert M s).powersetCard r).Nonempty :=
        𝔊.mpr                            (by rw [𝒷                            hMs]; omega)
      have := 𝓌.mpr               (hne.image (fun T => ∑ x ∈ T, x))
      rw [hr'] at this ⊢
      simp only [Nat.sub_self, 𝔅           ]
      omega

theorem _root_.OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H2 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.H2 := by
  intro B r hr
  exact OMA.e875_sums B r hr
end
end CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H2
end

section
theorem OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.H1 :=
  OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.main OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1 OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H2
end


theorem OMA.solution : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.H1 :=
  OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1
