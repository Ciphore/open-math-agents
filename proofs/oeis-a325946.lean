import OMAStatements.S_oeis_a325946
open Finset renaming mem_filter → 𝒜,mem_singleton → 𝒞,mem_insert → 𝒢,mem_product → 𝒥,mem_Icc → 𝒦,le_sup' → 𝒩,inf'_le → 𝒪,card_union_of_disjoint → 𝒬,mem_coe → 𝒯,card_insert_of_notMem → 𝒰,mem_image → 𝒴,mem_sdiff → 𝒶,card_le_card → 𝒸,mem_union → 𝒻,mem_range → 𝒿,subset_insert → 𝓂,disjoint_left → 𝓃,eq_of_subset_of_card_le → 𝓅,card_nbij' → 𝓆,card_pos → 𝓈,Icc → 𝓉,mem_of_mem_erase → 𝓊,range → 𝓋,mem_offDiag → 𝓍,exists_mem_eq_sup' → 𝓎,exists_mem_eq_inf' → 𝓏,sum_congr → 𝓐,card_filter → 𝓒,ne_of_mem_erase → 𝓔,card_filter_le → 𝓘,card_image_of_injective → 𝓙,filter_subset → 𝓚,sup'_le → 𝓜,le_inf' → 𝓠,sup'_insert → 𝓢,inf'_insert → 𝓣,exists_min_image → 𝓦,notMem_empty → 𝓨,not_nonempty_iff_eq_empty → 𝓪,card_sdiff_of_subset → 𝓬,mem_Ioo → 𝓯,card_erase_of_mem → 𝓰,disjoint_filter → 𝓱,card_singleton → 𝓳,filter_insert → 𝓵,offDiag_card → 𝓸,notMem_erase → 𝓹,filter_union → 𝓺,sum_product → 𝔀,sum_insert → 𝔁,Ioo → 𝔍,union_sdiff_of_subset → 𝔑,sum_union → 𝔒,sum_add_distrib → 𝔓,ssubset_iff_of_subset → 𝔔,mem_erase → 𝔖,insert_erase → 𝔗,image_subset_image → 𝔘,exists_max_image → 𝔙,disjoint_sdiff → 𝔚,card_range → 𝔛,card_product → 𝔜,card_pair → 𝔞,card_lt_card → 𝔟,card_image_of_injOn → 𝔡,card_image_le → 𝔢,card_erase_add_one → 𝔣,card_eq_zero → 𝔤,card → 𝔥
open Int renaming toNat_of_nonneg → 𝒽,card_Icc → 𝓥
open List renaming getElem_append_right → 𝒱,getElem_append_left → 𝒲,head_eq_getElem_zero → 𝒳,length_append → 𝒵,getLast_eq_getElem → 𝒷,length_pos_of_ne_nil → 𝒾,getElem_mem → 𝓁,append_assoc → 𝓇,getElem_map → 𝓑,getElem_range → 𝓓,getElem_take → 𝓖,getElem_drop → 𝓗,mem_map → 𝓛,getElem_cons_succ → 𝓧,mem_cons_self → 𝓩,mem_append → 𝓭,length_map → 𝓮,getElem_cons_zero → 𝓴,take_append_drop → 𝓷,mem_of_mem_take → 𝓻,mem_of_mem_drop → 𝓼,mem_iff_getElem → 𝓽,mem_cons_of_mem → 𝓾,getElem_reverse → 𝓿,filter_append → 𝔂,length_range → 𝔄,foldr_cons → 𝔅,mem_range → 𝔇,mem_cons → 𝔊,range → 𝔏,range_succ → 𝔦,not_mem_nil → 𝔧,nil_append → 𝔨,mem_reverse → 𝔩,mem_filter → 𝔪,length_reverse → 𝔫,length_pos_iff → 𝔬,length_nil → 𝔭,length_eq_zero_iff → 𝔮,length_drop → 𝔯,length → 𝔰,head_reverse → 𝔱,head_map → 𝔲,head_append_of_ne_nil → 𝔳,getLast_reverse → 𝔴,getLast_map → 𝔵,getLast_cons → 𝔶,getLast_append_of_ne_nil → 𝔷,filter_map → 𝔸,filter_eq_nil_iff → 𝔹,filter_congr → 𝔾,drop_drop → 𝕀,append_nil → 𝕁
open Nat renaming even_mul_succ_self → 𝒹,mul_div_cancel' → 𝓀,pow_le_pow_left → 𝓌,lt_wfRel → 𝓫,find_spec → 𝓲,find_min → 𝓶,add_sub_cancel → 𝔃,find → 𝔈,cast → 𝔉


open OMA.S_oeis_a325946

namespace OMA.P_oeis_a325946

/-! ## Section 1: Basic Graph Quantities and Four-Direction Decomposition -/

private lemma kingGraph_adj_iff (u v : ℤ × ℤ) :
    kingGraph.Adj u v ↔ u ≠ v ∧ |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1 :=
  Iff.rfl

private noncomputable def dirAdjSet (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  letI := Classical.decRel kingGraph.Adj
  (S ×ˢ S).filter fun p => kingGraph.Adj p.1 p.2

private noncomputable def deg (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : ℕ :=
  letI := Classical.decRel kingGraph.Adj
  (S.filter fun u => kingGraph.Adj v u).card

private noncomputable def eDir (d : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : ℕ :=
  (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∈ S).card

private noncomputable def eH (S : Finset (ℤ × ℤ)) : ℕ := eDir (1, 0) S
private noncomputable def eV (S : Finset (ℤ × ℤ)) : ℕ := eDir (0, 1) S
private noncomputable def eD1 (S : Finset (ℤ × ℤ)) : ℕ := eDir (1, 1) S
private noncomputable def eD2 (S : Finset (ℤ × ℤ)) : ℕ := eDir (1, -1) S

private noncomputable def M (S : Finset (ℤ × ℤ)) : ℕ :=
  4 * S.card - intercardinalAdjCount S

private lemma eDir_neg (d : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    eDir (-d.1, -d.2) S = eDir d S := by
  unfold eDir
  refine 𝓆                 (fun v => (v.1 - d.1, v.2 - d.2)) (fun v => (v.1 + d.1, v.2 + d.2))
    ?_ ?_ ?_ ?_
  · intro v hv
    simp only [𝒯             , 𝒜                ] at hv ⊢
    refine ⟨?_, ?_⟩
    · simpa [sub_eq_add_neg] using hv.2
    · have : (v.1 - d.1 + d.1, v.2 - d.2 + d.2) = v := by ext <;> ring
      simpa [this] using hv.1
  · intro v hv
    simp only [𝒯             , 𝒜                ] at hv ⊢
    refine ⟨hv.2, ?_⟩
    have : (v.1 + d.1 + -d.1, v.2 + d.2 + -d.2) = v := by ext <;> ring
    simpa [this] using hv.1
  · intro v _
    ext <;> ring
  · intro v _
    ext <;> ring

private def eightDirs : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)}

private lemma mem_eightDirs_iff (d : ℤ × ℤ) :
    d ∈ eightDirs ↔ d ≠ (0, 0) ∧ |d.1| ≤ 1 ∧ |d.2| ≤ 1 := by
  rcases d with ⟨dx, dy⟩
  simp only [eightDirs, 𝒢                , 𝒞                   , Prod.mk.injEq, ne_eq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · rintro ⟨hne, h1, h2⟩
    have hx : dx = -1 ∨ dx = 0 ∨ dx = 1 := by
      rw [abs_le] at h1; omega
    have hy : dy = -1 ∨ dy = 0 ∨ dy = 1 := by
      rw [abs_le] at h2; omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals simp_all

private lemma kingGraph_adj_iff_exists_dir (u v : ℤ × ℤ) :
    kingGraph.Adj u v ↔ ∃ d ∈ eightDirs, v = (u.1 + d.1, u.2 + d.2) := by
  rw [kingGraph_adj_iff]
  constructor
  · rintro ⟨hne, h1, h2⟩
    refine ⟨(v.1 - u.1, v.2 - u.2), ?_, ?_⟩
    · rw [mem_eightDirs_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        apply hne
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · rw [abs_sub_comm]; exact h1
      · rw [abs_sub_comm]; exact h2
    · ext <;> ring
  · rintro ⟨d, hd, rfl⟩
    rw [mem_eightDirs_iff] at hd
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      apply hd.1
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      ext <;> dsimp only <;> omega
    · have : u.1 - (u.1 + d.1) = -d.1 := by ring
      rw [this, abs_neg]; exact hd.2.1
    · have : u.2 - (u.2 + d.2) = -d.2 := by ring
      rw [this, abs_neg]; exact hd.2.2

private lemma dirAdjSet_card_eq_sum_eDir (S : Finset (ℤ × ℤ)) :
    (dirAdjSet S).card = ∑ d ∈ eightDirs, eDir d S := by
  classical
  have hbi : (dirAdjSet S).card =
      ((eightDirs ×ˢ S).filter fun p => (p.2.1 + p.1.1, p.2.2 + p.1.2) ∈ S).card := by
    refine 𝓆                
      (fun p => ((p.2.1 - p.1.1, p.2.2 - p.1.2), p.1))
      (fun q => (q.2, (q.2.1 + q.1.1, q.2.2 + q.1.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝒯             , dirAdjSet, 𝒜                , 𝒥                 ] at hp ⊢
      rcases hp with ⟨⟨hp1, hp2⟩, hadj⟩
      rw [kingGraph_adj_iff_exists_dir] at hadj
      rcases hadj with ⟨d, hd, hveq⟩
      have hd' : (p.2.1 - p.1.1, p.2.2 - p.1.2) = d := by
        rw [hveq]; ext <;> ring
      refine ⟨⟨by rw [hd']; exact hd, hp1⟩, ?_⟩
      have : (p.1.1 + (p.2.1 - p.1.1), p.1.2 + (p.2.2 - p.1.2)) = p.2 := by ext <;> ring
      simpa [this] using hp2
    · intro q hq
      simp only [𝒯             , dirAdjSet, 𝒜                , 𝒥                 ] at hq ⊢
      rcases hq with ⟨⟨hd, hv⟩, hmem⟩
      refine ⟨⟨hv, hmem⟩, ?_⟩
      rw [kingGraph_adj_iff_exists_dir]
      exact ⟨q.1, hd, rfl⟩
    · intro p _
      ext <;> simp
    · intro q _
      ext <;> simp
  rw [hbi]
  have hsum :
      ((eightDirs ×ˢ S).filter fun p => (p.2.1 + p.1.1, p.2.2 + p.1.2) ∈ S).card =
        ∑ d ∈ eightDirs, (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∈ S).card := by
    rw [𝓒                 , 𝔀                 ]
    refine 𝓐                rfl fun d _ => ?_
    rw [𝓒                 ]
  exact hsum

private lemma dirAdjSet_card_eq_two_mul (S : Finset (ℤ × ℤ)) :
    (dirAdjSet S).card = 2 * (eH S + eV S + eD1 S + eD2 S) := by
  rw [dirAdjSet_card_eq_sum_eDir]
  have h8 : ∑ d ∈ eightDirs, eDir d S =
      eDir (1, 0) S + eDir (-1, 0) S + eDir (0, 1) S + eDir (0, -1) S +
      eDir (1, 1) S + eDir (-1, -1) S + eDir (1, -1) S + eDir (-1, 1) S := by
    unfold eightDirs
    simp [𝔁                , add_assoc]
  rw [h8]
  have h1 := eDir_neg (1, 0) S
  have h2 := eDir_neg (0, 1) S
  have h3 := eDir_neg (1, 1) S
  have h4 := eDir_neg (1, -1) S
  simp only [neg_neg, neg_zero] at h1 h2 h3 h4
  unfold eH eV eD1 eD2
  omega

private lemma intercardinalAdjCount_eq_sum (S : Finset (ℤ × ℤ)) :
    intercardinalAdjCount S = eH S + eV S + eD1 S + eD2 S := by
  have hdef : intercardinalAdjCount S = (dirAdjSet S).card / 2 := rfl
  rw [hdef, dirAdjSet_card_eq_two_mul]
  omega

private lemma two_mul_intercardinalAdjCount (S : Finset (ℤ × ℤ)) :
    2 * intercardinalAdjCount S = (dirAdjSet S).card := by
  rw [intercardinalAdjCount_eq_sum, dirAdjSet_card_eq_two_mul]

private lemma dirAdjSet_card_eq_sum_deg (S : Finset (ℤ × ℤ)) :
    (dirAdjSet S).card = ∑ v ∈ S, deg S v := by
  classical
  unfold dirAdjSet deg
  rw [𝓒                 , 𝔀                 ]
  refine 𝓐                rfl fun v _ => ?_
  rw [𝓒                 ]

private lemma two_mul_adj_eq_sum_deg (S : Finset (ℤ × ℤ)) :
    2 * intercardinalAdjCount S = ∑ v ∈ S, deg S v := by
  rw [two_mul_intercardinalAdjCount, dirAdjSet_card_eq_sum_deg]

private lemma eDir_le_card (d : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : eDir d S ≤ S.card :=
  𝓘                     _ _

private lemma intercardinalAdjCount_le_four_mul (S : Finset (ℤ × ℤ)) :
    intercardinalAdjCount S ≤ 4 * S.card := by
  rw [intercardinalAdjCount_eq_sum]
  have h1 := eDir_le_card (1, 0) S
  have h2 := eDir_le_card (0, 1) S
  have h3 := eDir_le_card (1, 1) S
  have h4 := eDir_le_card (1, -1) S
  unfold eH eV eD1 eD2
  omega

private lemma M_eq_sum_sub (S : Finset (ℤ × ℤ)) :
    M S = (S.card - eH S) + (S.card - eV S) + (S.card - eD1 S) + (S.card - eD2 S) := by
  unfold M
  rw [intercardinalAdjCount_eq_sum]
  have h1 := eDir_le_card (1, 0) S
  have h2 := eDir_le_card (0, 1) S
  have h3 := eDir_le_card (1, 1) S
  have h4 := eDir_le_card (1, -1) S
  unfold eH eV eD1 eD2 at *
  omega

private lemma deg_eq_filter_eightDirs (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) :
    deg S v = (eightDirs.filter fun d => (v.1 + d.1, v.2 + d.2) ∈ S).card := by
  classical
  unfold deg
  refine 𝓆                
    (fun u => (u.1 - v.1, u.2 - v.2))
    (fun d => (v.1 + d.1, v.2 + d.2)) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [𝒯             , 𝒜                ] at hu ⊢
    rw [kingGraph_adj_iff_exists_dir] at hu
    rcases hu with ⟨huS, d, hd, hEq⟩
    have hd' : (u.1 - v.1, u.2 - v.2) = d := by rw [hEq]; ext <;> ring
    refine ⟨by rw [hd']; exact hd, ?_⟩
    have : (v.1 + (u.1 - v.1), v.2 + (u.2 - v.2)) = u := by ext <;> ring
    simpa [this] using huS
  · intro d hd
    simp only [𝒯             , 𝒜                ] at hd ⊢
    refine ⟨hd.2, ?_⟩
    rw [kingGraph_adj_iff_exists_dir]
    exact ⟨d, hd.1, rfl⟩
  · intro u _
    ext <;> ring
  · intro d _
    ext <;> ring

private lemma deg_le_eight (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : deg S v ≤ 8 := by
  rw [deg_eq_filter_eightDirs]
  have hcard : eightDirs.card = 8 := by decide
  calc (eightDirs.filter _).card ≤ eightDirs.card := 𝓘                     _ _
    _ = 8 := hcard

private lemma deg_insert_of_ne (S : Finset (ℤ × ℤ)) {u v : ℤ × ℤ} (hv : v ∉ S) :
    letI := Classical.decRel kingGraph.Adj
    deg (insert v S) u = deg S u + if kingGraph.Adj u v then 1 else 0 := by
  letI := Classical.decRel kingGraph.Adj
  unfold deg
  rw [𝓵                   ]
  split_ifs with h
  · rw [𝒰                           ]
    simp [hv]
  · rfl

private lemma intercardinalAdjCount_insert (S : Finset (ℤ × ℤ)) {v : ℤ × ℤ} (hv : v ∉ S) :
    intercardinalAdjCount (insert v S) = intercardinalAdjCount S + deg S v := by
  letI := Classical.decRel kingGraph.Adj
  have h2 : 2 * intercardinalAdjCount (insert v S) = 2 * intercardinalAdjCount S + 2 * deg S v := by
    rw [two_mul_adj_eq_sum_deg, two_mul_adj_eq_sum_deg, 𝔁                 hv]
    have hvdeg : deg (insert v S) v = deg S v := by
      unfold deg
      rw [𝓵                   ]
      have hnl : ¬ kingGraph.Adj v v := kingGraph.loopless.irrefl v
      simp [hnl]
    rw [hvdeg]
    have hsum : ∑ u ∈ S, deg (insert v S) u = ∑ u ∈ S, deg S u + deg S v := by
      have h1 : ∑ u ∈ S, deg (insert v S) u =
          ∑ u ∈ S, (deg S u + if kingGraph.Adj u v then 1 else 0) :=
        𝓐                rfl fun u _ => deg_insert_of_ne S hv
      rw [h1, 𝔓                     ]
      congr 1
      unfold deg
      rw [𝓒                 ]
      refine 𝓐                rfl fun u _ => ?_
      have hsym : kingGraph.Adj u v ↔ kingGraph.Adj v u :=
        ⟨fun h => kingGraph.symm.symm _ _ h, fun h => kingGraph.symm.symm _ _ h⟩
      simp [hsym]
    omega
  omega

private lemma intercardinalAdjCount_erase (S : Finset (ℤ × ℤ)) {v : ℤ × ℤ} (hv : v ∈ S) :
    intercardinalAdjCount S = intercardinalAdjCount (S.erase v) + deg S v := by
  have hins : insert v (S.erase v) = S := 𝔗                   hv
  have hnot : v ∉ S.erase v := 𝓹                   v S
  have h1 := intercardinalAdjCount_insert (S.erase v) hnot
  rw [hins] at h1
  have hd : deg (S.erase v) v = deg S v := by
    classical
    unfold deg
    congr 1
    ext u
    simp only [𝒜                , 𝔖               ]
    constructor
    · rintro ⟨⟨_, huS⟩, hadj⟩; exact ⟨huS, hadj⟩
    · rintro ⟨huS, hadj⟩; exact ⟨⟨fun h => kingGraph.loopless.irrefl v (h ▸ hadj), huS⟩, hadj⟩
  omega

private lemma M_insert_le (S : Finset (ℤ × ℤ)) {v : ℤ × ℤ} (hv : v ∉ S) (hd : 4 ≤ deg S v) :
    M (insert v S) ≤ M S := by
  unfold M
  rw [𝒰                            hv, intercardinalAdjCount_insert S hv]
  have hle := intercardinalAdjCount_le_four_mul S
  omega

private lemma M_erase_add (S : Finset (ℤ × ℤ)) {v : ℤ × ℤ} (hv : v ∈ S) (hd : deg S v ≤ 3) :
    M S = M (S.erase v) + (4 - deg S v) := by
  unfold M
  have hcard : S.card = (S.erase v).card + 1 := (𝔣                         hv).symm
  have hadj := intercardinalAdjCount_erase S hv
  have hle := intercardinalAdjCount_le_four_mul (S.erase v)
  omega

private lemma intercardinalAdjCount_union_disjoint {S₁ S₂ : Finset (ℤ × ℤ)}
    (hdisj : Disjoint S₁ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ kingGraph.Adj u v) :
    intercardinalAdjCount (S₁ ∪ S₂) = intercardinalAdjCount S₁ + intercardinalAdjCount S₂ := by
  classical
  have h2 : 2 * intercardinalAdjCount (S₁ ∪ S₂) =
      2 * intercardinalAdjCount S₁ + 2 * intercardinalAdjCount S₂ := by
    rw [two_mul_adj_eq_sum_deg, two_mul_adj_eq_sum_deg, two_mul_adj_eq_sum_deg,
      𝔒                hdisj]
    congr 1
    · refine 𝓐                rfl fun u hu => ?_
      unfold deg
      congr 1
      ext w
      simp only [𝒜                , 𝒻               ]
      constructor
      · rintro ⟨hw | hw, hadj⟩
        · exact ⟨hw, hadj⟩
        · exact absurd hadj (hno u hu w hw)
      · rintro ⟨hw, hadj⟩; exact ⟨Or.inl hw, hadj⟩
    · refine 𝓐                rfl fun v hv => ?_
      unfold deg
      congr 1
      ext w
      simp only [𝒜                , 𝒻               ]
      constructor
      · rintro ⟨hw | hw, hadj⟩
        · exact absurd (kingGraph.symm.symm _ _ hadj) (hno w hw v hv)
        · exact ⟨hw, hadj⟩
      · rintro ⟨hw, hadj⟩; exact ⟨Or.inr hw, hadj⟩
  omega

private lemma M_union_disjoint {S₁ S₂ : Finset (ℤ × ℤ)}
    (hdisj : Disjoint S₁ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ kingGraph.Adj u v) :
    M (S₁ ∪ S₂) = M S₁ + M S₂ := by
  unfold M
  rw [𝒬                             hdisj, intercardinalAdjCount_union_disjoint hdisj hno]
  have h1 := intercardinalAdjCount_le_four_mul S₁
  have h2 := intercardinalAdjCount_le_four_mul S₂
  omega

/-! ## Section 2: Projection Lower Bound on `M(S)` -/

private lemma card_image_le_sub_eDir (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ)
    (f g : ℤ × ℤ → ℤ)
    (hf : ∀ v, f (v.1 + d.1, v.2 + d.2) = f v)
    (hg : ∀ v, g v < g (v.1 + d.1, v.2 + d.2)) :
    (S.image f).card ≤ S.card - eDir d S := by
  classical
  have hsub : S.card - eDir d S = (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∉ S).card := by
    unfold eDir
    have hsum : (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∈ S).card +
        (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∉ S).card = S.card := by
      rw [← 𝒬                             (𝓱.mpr                      fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext v
      simp only [𝒻               , 𝒜                ]
      tauto
    omega
  rw [hsub]
  -- For each k ∈ S.image f, pick a vertex in the fiber maximizing g; its +d shift is not in S.
  have hex : ∀ k ∈ S.image f, ∃ v ∈ S.filter (fun v => (v.1 + d.1, v.2 + d.2) ∉ S), f v = k := by
    intro k hk
    have hne : (S.filter fun v => f v = k).Nonempty := by
      rcases 𝒴.mp                hk with ⟨v, hv, rfl⟩
      exact ⟨v, 𝒜.mpr                 ⟨hv, rfl⟩⟩
    obtain ⟨v, hv, hvmax⟩ := 𝔙                       (S.filter fun v => f v = k) g hne
    simp only [𝒜                ] at hv
    refine ⟨v, 𝒜.mpr                 ⟨hv.1, ?_⟩, hv.2⟩
    intro hmem
    have hmem' : (v.1 + d.1, v.2 + d.2) ∈ S.filter (fun u => f u = k) :=
      𝒜.mpr                 ⟨hmem, by rw [hf, hv.2]⟩
    have hle := hvmax _ hmem'
    exact absurd (hg v) (not_lt_of_ge hle)
  have hinj : (S.image f) ⊆ (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∉ S).image f := by
    intro k hk
    rcases hex k hk with ⟨v, hv, rfl⟩
    exact 𝒴.mpr                ⟨v, hv, rfl⟩
  calc (S.image f).card
      ≤ ((S.filter fun v => (v.1 + d.1, v.2 + d.2) ∉ S).image f).card := 𝒸                   hinj
    _ ≤ (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∉ S).card := 𝔢                   

private lemma proj_bound_M (S : Finset (ℤ × ℤ)) :
    (S.image Prod.fst).card + (S.image Prod.snd).card +
      (S.image fun v => v.1 - v.2).card + (S.image fun v => v.1 + v.2).card ≤ M S := by
  rw [M_eq_sum_sub]
  have hV : (S.image Prod.fst).card ≤ S.card - eV S :=
    card_image_le_sub_eDir S (0, 1) Prod.fst Prod.snd (fun v => by simp) (fun v => by simp)
  have hH : (S.image Prod.snd).card ≤ S.card - eH S :=
    card_image_le_sub_eDir S (1, 0) Prod.snd Prod.fst (fun v => by simp) (fun v => by simp)
  have hD1 : (S.image fun v => v.1 - v.2).card ≤ S.card - eD1 S :=
    card_image_le_sub_eDir S (1, 1) (fun v => v.1 - v.2) Prod.fst
      (fun v => by dsimp; ring) (fun v => by simp)
  have hD2 : (S.image fun v => v.1 + v.2).card ≤ S.card - eD2 S :=
    card_image_le_sub_eDir S (1, -1) (fun v => v.1 + v.2) Prod.fst
      (fun v => by dsimp; ring) (fun v => by simp)
  omega

private lemma four_le_M_of_nonempty {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) : 4 ≤ M S := by
  have h := proj_bound_M S
  have h1 : 1 ≤ (S.image Prod.fst).card := 𝓈.mpr               (hS.image _)
  have h2 : 1 ≤ (S.image Prod.snd).card := 𝓈.mpr               (hS.image _)
  have h3 : 1 ≤ (S.image fun v => v.1 - v.2).card := 𝓈.mpr               (hS.image _)
  have h4 : 1 ≤ (S.image fun v => v.1 + v.2).card := 𝓈.mpr               (hS.image _)
  omega

/-! ## Section 3: Base Cases `|S| ≤ 5` -/

private lemma two_mul_adj_le_offDiag (S : Finset (ℤ × ℤ)) :
    2 * intercardinalAdjCount S ≤ S.card * (S.card - 1) := by
  rw [two_mul_intercardinalAdjCount]
  have hsub : dirAdjSet S ⊆ S.offDiag := by
    intro p hp
    simp only [dirAdjSet, 𝒜                , 𝒥                 , 𝓍                 ] at hp ⊢
    exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
  calc (dirAdjSet S).card ≤ S.offDiag.card := 𝒸                   hsub
    _ = S.card * S.card - S.card := 𝓸                   S
    _ = S.card * (S.card - 1) := by
      cases hc : S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]

private lemma adj_le_eight_of_card_five {S : Finset (ℤ × ℤ)} (hcard : S.card = 5) :
    intercardinalAdjCount S ≤ 8 := by
  classical
  by_contra hgt
  push_neg at hgt
  have hdir : 18 ≤ (dirAdjSet S).card := by
    have := two_mul_intercardinalAdjCount S; omega
  have hoff : S.offDiag.card = 20 := by
    rw [𝓸                  , hcard]
  have hsub : dirAdjSet S ⊆ S.offDiag := by
    intro p hp
    simp only [dirAdjSet, 𝒜                , 𝒥                 , 𝓍                 ] at hp ⊢
    exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
  have hnonadj_card : (S.offDiag \ dirAdjSet S).card ≤ 2 := by
    have := 𝓬                           hsub
    omega
  -- Find a vertex v ∈ S such that T = S.erase v is a 4-clique.
  have hclique : ∃ v ∈ S, ∀ a ∈ S.erase v, ∀ b ∈ S.erase v, a ≠ b → kingGraph.Adj a b := by
    by_cases hempty : (S.offDiag \ dirAdjSet S).Nonempty
    · obtain ⟨⟨u, v⟩, huv⟩ := hempty
      have huv_off : (u, v) ∈ S.offDiag := (𝒶.mp                huv).1
      have huv_not : (u, v) ∉ dirAdjSet S := (𝒶.mp                huv).2
      simp only [𝓍                 ] at huv_off
      have hvu_mem : (v, u) ∈ S.offDiag \ dirAdjSet S := by
        rw [𝒶               , 𝓍                 ]
        refine ⟨⟨huv_off.2.1, huv_off.1, huv_off.2.2.symm⟩, ?_⟩
        intro hmem
        apply huv_not
        simp only [dirAdjSet, 𝒜                , 𝒥                 ] at hmem ⊢
        exact ⟨⟨hmem.1.2, hmem.1.1⟩, kingGraph.symm.symm _ _ hmem.2⟩
      have hne_pair : (u, v) ≠ (v, u) := by
        intro h; exact huv_off.2.2 (congrArg Prod.fst h)
      have htwo : {(u, v), (v, u)} ⊆ S.offDiag \ dirAdjSet S := by
        intro x hx
        simp only [𝒢                , 𝒞                   ] at hx
        rcases hx with rfl | rfl
        · exact huv
        · exact hvu_mem
      have hpair_card : ({(u, v), (v, u)} : Finset _).card = 2 := 𝔞                hne_pair
      have heq_sdiff : {(u, v), (v, u)} = S.offDiag \ dirAdjSet S :=
        𝓅                              htwo (by omega)
      refine ⟨v, huv_off.2.1, ?_⟩
      intro a ha b hb hab
      have haS := 𝓊                       ha
      have hbS := 𝓊                       hb
      have hav := 𝓔                      ha
      have hbv := 𝓔                      hb
      by_contra hna
      have hab_sdiff : (a, b) ∈ S.offDiag \ dirAdjSet S := by
        rw [𝒶               , 𝓍                 ]
        refine ⟨⟨haS, hbS, hab⟩, ?_⟩
        intro hmem
        simp only [dirAdjSet, 𝒜                ] at hmem
        exact hna hmem.2
      rw [← heq_sdiff, 𝒢                , 𝒞                   ] at hab_sdiff
      rcases hab_sdiff with h | h
      · exact hbv (congrArg Prod.snd h)
      · exact hav (congrArg Prod.fst h)
    · rw [𝓪                               ] at hempty
      have hSne : S.Nonempty := 𝓈.mp               (by omega)
      obtain ⟨v, hv⟩ := hSne
      refine ⟨v, hv, ?_⟩
      intro a ha b hb hab
      have haS := 𝓊                       ha
      have hbS := 𝓊                       hb
      by_contra hna
      have hab_sdiff : (a, b) ∈ S.offDiag \ dirAdjSet S := by
        rw [𝒶               , 𝓍                 ]
        refine ⟨⟨haS, hbS, hab⟩, ?_⟩
        intro hmem
        simp only [dirAdjSet, 𝒜                ] at hmem
        exact hna hmem.2
      rw [hempty] at hab_sdiff
      exact 𝓨                   _ hab_sdiff
  obtain ⟨v, hvS, hTclique⟩ := hclique
  set T := S.erase v
  have hTcard : T.card = 4 := by rw [𝓰                        hvS, hcard]
  have hTne : T.Nonempty := 𝓈.mp               (by omega)
  obtain ⟨px, hpxT, hpxmin⟩ := 𝓦                       T Prod.fst hTne
  obtain ⟨py, hpyT, hpymin⟩ := 𝓦                       T Prod.snd hTne
  set x0 := px.1
  set y0 := py.2
  set Q : Finset (ℤ × ℤ) := {(x0, y0), (x0 + 1, y0), (x0, y0 + 1), (x0 + 1, y0 + 1)}
  have hTQ : T ⊆ Q := by
    intro t ht
    have hx_ge : x0 ≤ t.1 := hpxmin t ht
    have hy_ge : y0 ≤ t.2 := hpymin t ht
    have hx_le : t.1 ≤ x0 + 1 := by
      by_cases heq : t = px
      · subst heq; omega
      · have hadj := hTclique t ht px hpxT heq
        rw [kingGraph_adj_iff] at hadj
        have := (abs_le.mp hadj.2.1).2; omega
    have hy_le : t.2 ≤ y0 + 1 := by
      by_cases heq : t = py
      · subst heq; omega
      · have hadj := hTclique t ht py hpyT heq
        rw [kingGraph_adj_iff] at hadj
        have := (abs_le.mp hadj.2.2).2; omega
    simp only [Q, 𝒢                , 𝒞                   ]
    rcases t with ⟨tx, ty⟩
    have hx_cases : tx = x0 ∨ tx = x0 + 1 := by omega
    have hy_cases : ty = y0 ∨ ty = y0 + 1 := by omega
    rcases hx_cases with rfl | rfl <;> rcases hy_cases with rfl | rfl <;> simp
  have hQcard : Q.card = 4 := by
    simp only [Q]
    rw [𝒰                           , 𝒰                           ,
      𝒰                           , 𝓳                    ]
    all_goals simp only [𝒢                , 𝒞                   , Prod.mk.injEq]; omega
  have hTeqQ : T = Q := 𝓅                              hTQ (by omega)
  have hv_notQ : v ∉ Q := by rw [← hTeqQ]; exact 𝓹                   v S
  -- Since v ∉ Q, at least one coordinate is outside [x0, x0+1] or [y0, y0+1],
  -- so v is non-adjacent to at least two vertices w₁ ≠ w₂ of Q = T.
  have htwo_non : ∃ w₁ ∈ T, ∃ w₂ ∈ T, w₁ ≠ w₂ ∧ ¬ kingGraph.Adj v w₁ ∧ ¬ kingGraph.Adj v w₂ := by
    have hcases : v.1 < x0 ∨ x0 + 1 < v.1 ∨ v.2 < y0 ∨ y0 + 1 < v.2 := by
      by_contra h
      push_neg at h
      apply hv_notQ
      simp only [Q, 𝒢                , 𝒞                   ]
      rcases v with ⟨vx, vy⟩
      have hx : vx = x0 ∨ vx = x0 + 1 := by omega
      have hy : vy = y0 ∨ vy = y0 + 1 := by omega
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    rw [hTeqQ]
    rcases hcases with h | h | h | h
    · refine ⟨(x0 + 1, y0), by simp [Q], (x0 + 1, y0 + 1), by simp [Q], by simp, ?_, ?_⟩ <;>
        (rw [kingGraph_adj_iff]; rintro ⟨_, h1, _⟩; rw [abs_le] at h1; omega)
    · refine ⟨(x0, y0), by simp [Q], (x0, y0 + 1), by simp [Q], by simp, ?_, ?_⟩ <;>
        (rw [kingGraph_adj_iff]; rintro ⟨_, h1, _⟩; rw [abs_le] at h1; omega)
    · refine ⟨(x0, y0 + 1), by simp [Q], (x0 + 1, y0 + 1), by simp [Q], by simp, ?_, ?_⟩ <;>
        (rw [kingGraph_adj_iff]; rintro ⟨_, _, h2⟩; rw [abs_le] at h2; omega)
    · refine ⟨(x0, y0), by simp [Q], (x0 + 1, y0), by simp [Q], by simp, ?_, ?_⟩ <;>
        (rw [kingGraph_adj_iff]; rintro ⟨_, _, h2⟩; rw [abs_le] at h2; omega)
  obtain ⟨w₁, hw₁T, w₂, hw₂T, hwne, hna₁, hna₂⟩ := htwo_non
  have hw₁S := 𝓊                       hw₁T
  have hw₂S := 𝓊                       hw₂T
  have hvw₁ : v ≠ w₁ := (𝓔                      hw₁T).symm
  have hvw₂ : v ≠ w₂ := (𝓔                      hw₂T).symm
  set bad4 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := {(v, w₁), (w₁, v), (v, w₂), (w₂, v)}
  have hbad4_sub : bad4 ⊆ S.offDiag \ dirAdjSet S := by
    intro p hp
    simp only [bad4, 𝒢                , 𝒞                   ] at hp
    rw [𝒶               , 𝓍                 ]
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨⟨hvS, hw₁S, hvw₁⟩, fun h => hna₁ (𝒜.mp                 h).2⟩
    · refine ⟨⟨hw₁S, hvS, hvw₁.symm⟩, fun h => hna₁ (kingGraph.symm.symm _ _ (𝒜.mp                 h).2)⟩
    · refine ⟨⟨hvS, hw₂S, hvw₂⟩, fun h => hna₂ (𝒜.mp                 h).2⟩
    · refine ⟨⟨hw₂S, hvS, hvw₂.symm⟩, fun h => hna₂ (kingGraph.symm.symm _ _ (𝒜.mp                 h).2)⟩
  have hbad4_card : bad4.card = 4 := by
    simp only [bad4]
    rw [𝒰                           , 𝒰                           ,
      𝒰                           , 𝓳                    ]
    · simp only [𝒞                   , Prod.mk.injEq]
      rintro ⟨h1, _⟩; exact hvw₂ h1
    · simp only [𝒢                , 𝒞                   , Prod.mk.injEq]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hvw₁.symm h1
      · exact hwne h1
    · simp only [𝒢                , 𝒞                   , Prod.mk.injEq]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hvw₁ h1
      · exact hwne h2
      · exact hvw₂ h1
  have := 𝒸                   hbad4_sub
  omega

private lemma sq_M_ge_of_card_le_five {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (hc : S.card ≤ 5) :
    28 * S.card ≤ M S ^ 2 + 12 := by
  have hpos : 1 ≤ S.card := 𝓈.mpr               hS
  have hcho := two_mul_adj_le_offDiag S
  unfold M
  interval_cases h : S.card
  · have : intercardinalAdjCount S = 0 := by omega
    rw [this]; norm_num
  · have : intercardinalAdjCount S ≤ 1 := by omega
    have hM : 7 ≤ 4 * 2 - intercardinalAdjCount S := by omega
    nlinarith
  · have : intercardinalAdjCount S ≤ 3 := by omega
    have hM : 9 ≤ 4 * 3 - intercardinalAdjCount S := by omega
    nlinarith
  · have : intercardinalAdjCount S ≤ 6 := by omega
    have hM : 10 ≤ 4 * 4 - intercardinalAdjCount S := by omega
    nlinarith
  · have : intercardinalAdjCount S ≤ 8 := adj_le_eight_of_card_five h
    have hM : 12 ≤ 4 * 5 - intercardinalAdjCount S := by omega
    nlinarith

/-! ## Section 4: Octagonal Hull and 4-Neighbor Closure Properties -/

private noncomputable def octHull (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) : Finset (ℤ × ℤ) :=
  let xmin := S.inf' hS Prod.fst
  let xmax := S.sup' hS Prod.fst
  let ymin := S.inf' hS Prod.snd
  let ymax := S.sup' hS Prod.snd
  let umin := S.inf' hS fun v => v.1 - v.2
  let umax := S.sup' hS fun v => v.1 - v.2
  let vmin := S.inf' hS fun v => v.1 + v.2
  let vmax := S.sup' hS fun v => v.1 + v.2
  (𝓉          xmin xmax ×ˢ 𝓉          ymin ymax).filter fun v =>
    umin ≤ v.1 - v.2 ∧ v.1 - v.2 ≤ umax ∧ vmin ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ vmax

private lemma subset_octHull (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) :
    S ⊆ octHull S hS := by
  intro v hv
  simp only [octHull, 𝒜                , 𝒥                 , 𝒦             ]
  refine ⟨⟨⟨𝒪              _ hv, 𝒩              _ hv⟩,
    ⟨𝒪              _ hv, 𝒩              _ hv⟩⟩,
    𝒪              (f := fun v : ℤ × ℤ => v.1 - v.2) hv,
    𝒩              (f := fun v : ℤ × ℤ => v.1 - v.2) hv,
    𝒪              (f := fun v : ℤ × ℤ => v.1 + v.2) hv,
    𝒩              (f := fun v : ℤ × ℤ => v.1 + v.2) hv⟩

private lemma deg_le_three_of_dir_filter {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    (P : ℤ × ℤ → Prop) [DecidablePred P]
    (hP : ∀ d ∈ eightDirs, (v.1 + d.1, v.2 + d.2) ∈ S → P d)
    (hcard : (eightDirs.filter P).card ≤ 3) :
    deg S v ≤ 3 := by
  classical
  rw [deg_eq_filter_eightDirs]
  have hsub : (eightDirs.filter fun d => (v.1 + d.1, v.2 + d.2) ∈ S) ⊆ eightDirs.filter P := by
    intro d hd
    simp only [𝒜                ] at hd ⊢
    exact ⟨hd.1, hP d hd.1 hd.2⟩
  exact le_trans (𝒸                   hsub) hcard

private lemma mem_octHull_of_four_le_deg {S : Finset (ℤ × ℤ)} (hS : S.Nonempty)
    {v : ℤ × ℤ} (hd : 4 ≤ deg S v) : v ∈ octHull S hS := by
  simp only [octHull, 𝒜                , 𝒥                 , 𝒦             ]
  have hxmin : S.inf' hS Prod.fst ≤ v.1 := by
    by_contra hlt; push_neg at hlt
    have h3 : deg S v ≤ 3 := deg_le_three_of_dir_filter (fun d => d.1 = 1) (fun d hd hmem => by
      have hge : S.inf' hS Prod.fst ≤ v.1 + d.1 := 𝒪              Prod.fst hmem
      rw [mem_eightDirs_iff] at hd; rw [abs_le] at hd; omega) (by decide)
    omega
  have hxmax : v.1 ≤ S.sup' hS Prod.fst := by
    by_contra hlt; push_neg at hlt
    have h3 : deg S v ≤ 3 := deg_le_three_of_dir_filter (fun d => d.1 = -1) (fun d hd hmem => by
      have hle : v.1 + d.1 ≤ S.sup' hS Prod.fst := 𝒩              Prod.fst hmem
      rw [mem_eightDirs_iff] at hd; rw [abs_le] at hd; omega) (by decide)
    omega
  have hymin : S.inf' hS Prod.snd ≤ v.2 := by
    by_contra hlt; push_neg at hlt
    have h3 : deg S v ≤ 3 := deg_le_three_of_dir_filter (fun d => d.2 = 1) (fun d hd hmem => by
      have hge : S.inf' hS Prod.snd ≤ v.2 + d.2 := 𝒪              Prod.snd hmem
      rw [mem_eightDirs_iff] at hd; have := abs_le.mp hd.2.2; omega) (by decide)
    omega
  have hymax : v.2 ≤ S.sup' hS Prod.snd := by
    by_contra hlt; push_neg at hlt
    have h3 : deg S v ≤ 3 := deg_le_three_of_dir_filter (fun d => d.2 = -1) (fun d hd hmem => by
      have hle : v.2 + d.2 ≤ S.sup' hS Prod.snd := 𝒩              Prod.snd hmem
      rw [mem_eightDirs_iff] at hd; have := abs_le.mp hd.2.2; omega) (by decide)
    omega
  have humin : S.inf' hS (fun u => u.1 - u.2) ≤ v.1 - v.2 := by
    by_contra hlt; push_neg at hlt
    have h3 : deg S v ≤ 3 := deg_le_three_of_dir_filter (fun d => 1 ≤ d.1 - d.2) (fun d _ hmem => by
      have hge : S.inf' hS (fun u => u.1 - u.2) ≤ (v.1 + d.1) - (v.2 + d.2) :=
        𝒪              (f := fun u : ℤ × ℤ => u.1 - u.2) hmem
      omega) (by decide)
    omega
  have humax : v.1 - v.2 ≤ S.sup' hS (fun u => u.1 - u.2) := by
    by_contra hlt; push_neg at hlt
    have h3 : deg S v ≤ 3 := deg_le_three_of_dir_filter (fun d => d.1 - d.2 ≤ -1) (fun d _ hmem => by
      have hle : (v.1 + d.1) - (v.2 + d.2) ≤ S.sup' hS (fun u => u.1 - u.2) :=
        𝒩              (f := fun u : ℤ × ℤ => u.1 - u.2) hmem
      omega) (by decide)
    omega
  have hvmin : S.inf' hS (fun u => u.1 + u.2) ≤ v.1 + v.2 := by
    by_contra hlt; push_neg at hlt
    have h3 : deg S v ≤ 3 := deg_le_three_of_dir_filter (fun d => 1 ≤ d.1 + d.2) (fun d _ hmem => by
      have hge : S.inf' hS (fun u => u.1 + u.2) ≤ (v.1 + d.1) + (v.2 + d.2) :=
        𝒪              (f := fun u : ℤ × ℤ => u.1 + u.2) hmem
      omega) (by decide)
    omega
  have hvmax : v.1 + v.2 ≤ S.sup' hS (fun u => u.1 + u.2) := by
    by_contra hlt; push_neg at hlt
    have h3 : deg S v ≤ 3 := deg_le_three_of_dir_filter (fun d => d.1 + d.2 ≤ -1) (fun d _ hmem => by
      have hle : (v.1 + d.1) + (v.2 + d.2) ≤ S.sup' hS (fun u => u.1 + u.2) :=
        𝒩              (f := fun u : ℤ × ℤ => u.1 + u.2) hmem
      omega) (by decide)
    omega
  exact ⟨⟨⟨hxmin, hxmax⟩, ⟨hymin, hymax⟩⟩, humin, humax, hvmin, hvmax⟩

private lemma octHull_insert_of_mem {S : Finset (ℤ × ℤ)} (hS : S.Nonempty)
    {v : ℤ × ℤ} (hv : v ∈ octHull S hS) :
    octHull (insert v S) (hS.mono (𝓂                    v S)) = octHull S hS := by
  simp only [octHull, 𝒜                , 𝒥                 , 𝒦             ] at hv ⊢
  rcases hv with ⟨⟨⟨hxmin, hxmax⟩, ⟨hymin, hymax⟩⟩, humin, humax, hvmin, hvmax⟩
  have h1 : (insert v S).inf' (hS.mono (𝓂                    v S)) Prod.fst = S.inf' hS Prod.fst := by
    rw [𝓣                  (H := hS)]; exact inf_eq_right.mpr hxmin
  have h2 : (insert v S).sup' (hS.mono (𝓂                    v S)) Prod.fst = S.sup' hS Prod.fst := by
    rw [𝓢                  (H := hS)]; exact sup_eq_right.mpr hxmax
  have h3 : (insert v S).inf' (hS.mono (𝓂                    v S)) Prod.snd = S.inf' hS Prod.snd := by
    rw [𝓣                  (H := hS)]; exact inf_eq_right.mpr hymin
  have h4 : (insert v S).sup' (hS.mono (𝓂                    v S)) Prod.snd = S.sup' hS Prod.snd := by
    rw [𝓢                  (H := hS)]; exact sup_eq_right.mpr hymax
  have h5 : (insert v S).inf' (hS.mono (𝓂                    v S)) (fun u => u.1 - u.2) = S.inf' hS (fun u => u.1 - u.2) := by
    rw [𝓣                  (H := hS)]; exact inf_eq_right.mpr humin
  have h6 : (insert v S).sup' (hS.mono (𝓂                    v S)) (fun u => u.1 - u.2) = S.sup' hS (fun u => u.1 - u.2) := by
    rw [𝓢                  (H := hS)]; exact sup_eq_right.mpr humax
  have h7 : (insert v S).inf' (hS.mono (𝓂                    v S)) (fun u => u.1 + u.2) = S.inf' hS (fun u => u.1 + u.2) := by
    rw [𝓣                  (H := hS)]; exact inf_eq_right.mpr hvmin
  have h8 : (insert v S).sup' (hS.mono (𝓂                    v S)) (fun u => u.1 + u.2) = S.sup' hS (fun u => u.1 + u.2) := by
    rw [𝓢                  (H := hS)]; exact sup_eq_right.mpr hvmax
  simp only [h1, h2, h3, h4, h5, h6, h7, h8]

/-! ## Section 5: Structure Theorem for 8-Connected 4-Stable Sets (Pillar 3) -/

private def IsStable (S : Finset (ℤ × ℤ)) : Prop :=
  (∀ v ∈ S, 4 ≤ deg S v) ∧ (∀ v ∉ S, deg S v ≤ 3)

private lemma deg_ge_of_subset_neighbors {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    (T : Finset (ℤ × ℤ)) (hT : ∀ u ∈ T, u ∈ S ∧ kingGraph.Adj v u) :
    T.card ≤ deg S v := by
  classical
  unfold deg
  refine 𝒸                   fun u hu => 𝒜.mpr                 (hT u hu)

/-- If `v ∈ S` has `4 ≤ deg S v` and a set `F` of 4 directions all land outside `S`,
then every remaining direction in `eightDirs \ F` must land in `S`. -/
private lemma mem_of_four_missing {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    (hdeg : 4 ≤ deg S v)
    (F : Finset (ℤ × ℤ)) (hFsub : F ⊆ eightDirs) (hFcard : F.card = 4)
    (hFmiss : ∀ d ∈ F, (v.1 + d.1, v.2 + d.2) ∉ S)
    {d : ℤ × ℤ} (hd : d ∈ eightDirs) (hdF : d ∉ F) :
    (v.1 + d.1, v.2 + d.2) ∈ S := by
  classical
  rw [deg_eq_filter_eightDirs] at hdeg
  have hsub : (eightDirs.filter fun e => (v.1 + e.1, v.2 + e.2) ∈ S) ⊆ eightDirs \ F := by
    intro e he
    simp only [𝒜                , 𝒶               ] at he ⊢
    exact ⟨he.1, fun heF => hFmiss e heF he.2⟩
  have hscard : (eightDirs \ F).card = 4 := by
    have h8 : eightDirs.card = 8 := by decide
    rw [𝓬                           hFsub, h8, hFcard]
  have heq : (eightDirs.filter fun e => (v.1 + e.1, v.2 + e.2) ∈ S) = eightDirs \ F :=
    𝓅                              hsub (by omega)
  have hmem : d ∈ eightDirs.filter (fun e => (v.1 + e.1, v.2 + e.2) ∈ S) := by
    rw [heq]; exact 𝒶.mpr                ⟨hd, hdF⟩
  exact (𝒜.mp                 hmem).2

/-- If `w ∉ S` has `deg S w ≤ 3` and a set `H` of 3 directions all land in `S`,
then every remaining direction in `eightDirs \ H` must land outside `S`. -/
private lemma notMem_of_three_present {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ}
    (hdeg : deg S w ≤ 3)
    (H : Finset (ℤ × ℤ)) (hHsub : H ⊆ eightDirs) (hHcard : H.card = 3)
    (hHhit : ∀ d ∈ H, (w.1 + d.1, w.2 + d.2) ∈ S)
    {d : ℤ × ℤ} (hd : d ∈ eightDirs) (hdH : d ∉ H) :
    (w.1 + d.1, w.2 + d.2) ∉ S := by
  classical
  rw [deg_eq_filter_eightDirs] at hdeg
  have hsub : H ⊆ eightDirs.filter (fun e => (w.1 + e.1, w.2 + e.2) ∈ S) := by
    intro e he
    exact 𝒜.mpr                 ⟨hHsub he, hHhit e he⟩
  have heq : H = eightDirs.filter (fun e => (w.1 + e.1, w.2 + e.2) ∈ S) :=
    𝓅                              hsub (by omega)
  intro hmem
  have : d ∈ H := by rw [heq]; exact 𝒜.mpr                 ⟨hd, hmem⟩
  exact hdH this

private lemma not_four_present {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ}
    (hdeg : deg S w ≤ 3)
    (H : Finset (ℤ × ℤ)) (hHsub : H ⊆ eightDirs) (hHcard : H.card = 4)
    (hHhit : ∀ d ∈ H, (w.1 + d.1, w.2 + d.2) ∈ S) : False := by
  classical
  rw [deg_eq_filter_eightDirs] at hdeg
  have hsub : H ⊆ eightDirs.filter (fun e => (w.1 + e.1, w.2 + e.2) ∈ S) :=
    fun e he => 𝒜.mpr                 ⟨hHsub he, hHhit e he⟩
  have := 𝒸                   hsub
  omega

/-- No height-1 arch in a 4-stable set. -/
private lemma no_height_one_arch {S : Finset (ℤ × ℤ)} (hStab : IsStable S)
    {xL xR y : ℤ} (hL : (xL, y) ∈ S) (hR : (xR, y) ∈ S) (hlt : xL < xR)
    (htop : ∀ x, xL + 1 ≤ x → x ≤ xR - 1 → (x, y + 1) ∈ S) :
    ∀ x, xL ≤ x → x ≤ xR → (x, y) ∈ S := by
  by_contra h
  push_neg at h
  -- Let x* be the smallest x in (xL, xR) with (x, y) ∉ S.
  have hex : (𝔍          xL xR |>.filter fun x => (x, y) ∉ S).Nonempty := by
    rcases h with ⟨x, hx1, hx2, hxnot⟩
    have hne1 : x ≠ xL := fun heq => hxnot (heq ▸ hL)
    have hne2 : x ≠ xR := fun heq => hxnot (heq ▸ hR)
    exact ⟨x, 𝒜.mpr                 ⟨𝓯.mpr              ⟨by omega, by omega⟩, hxnot⟩⟩
  obtain ⟨x, hxmem, hxmin⟩ := 𝓦                       _ id hex
  simp only [𝒜                , 𝓯             ] at hxmem
  rcases hxmem with ⟨⟨hxgt, hxlt⟩, hxnot⟩
  have hprev : (x - 1, y) ∈ S := by
    by_cases h1 : x - 1 = xL
    · rw [h1]; exact hL
    · by_contra hnot
      have hm : x - 1 ∈ (𝔍          xL xR).filter (fun z => (z, y) ∉ S) :=
        𝒜.mpr                 ⟨𝓯.mpr              ⟨by omega, by omega⟩, hnot⟩
      have := hxmin (x - 1) hm
      dsimp at this; omega
  have htop_x : (x, y + 1) ∈ S := htop x (by omega) (by omega)
  have hdeg_x : deg S (x, y) ≤ 3 := hStab.2 (x, y) hxnot
  by_cases hleft : xL + 1 < x
  · have htop_xm : (x - 1, y + 1) ∈ S := htop (x - 1) (by omega) (by omega)
    by_cases hright : x < xR - 1
    · have htop_xp : (x + 1, y + 1) ∈ S := htop (x + 1) (by omega) (by omega)
      refine not_four_present hdeg_x {(-1, 0), (-1, 1), (0, 1), (1, 1)} (by decide) (by decide) ?_
      intro d hd
      simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simpa [sub_eq_add_neg]
    · have hxR : x + 1 = xR := by omega
      have hnext : (x + 1, y) ∈ S := hxR ▸ hR
      refine not_four_present hdeg_x {(-1, 0), (1, 0), (-1, 1), (0, 1)} (by decide) (by decide) ?_
      intro d hd
      simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simpa [sub_eq_add_neg]
  · -- x = xL + 1
    have hx_eq : x = xL + 1 := by omega
    -- (x, y) has 3 neighbors in S not among {(-1, 1), (-1, -1), (0, -1)}
    have hmiss3 : ∀ d ∈ ({(-1, 1), (-1, -1), (0, -1)} : Finset (ℤ × ℤ)),
        (x + d.1, y + d.2) ∉ S := by
      by_cases hright : x < xR - 1
      · have htop_xp : (x + 1, y + 1) ∈ S := htop (x + 1) (by omega) (by omega)
        intro d hd
        refine notMem_of_three_present hdeg_x {(-1, 0), (0, 1), (1, 1)}
          (by decide) (by decide) ?_ ?_ ?_
        · intro e he
          simp only [𝒢                , 𝒞                   ] at he
          rcases he with rfl | rfl | rfl <;> simpa [sub_eq_add_neg]
        · revert d hd; decide
        · revert d hd; decide
      · have hxR : x + 1 = xR := by omega
        have hnext : (x + 1, y) ∈ S := hxR ▸ hR
        intro d hd
        refine notMem_of_three_present hdeg_x {(-1, 0), (0, 1), (1, 0)}
          (by decide) (by decide) ?_ ?_ ?_
        · intro e he
          simp only [𝒢                , 𝒞                   ] at he
          rcases he with rfl | rfl | rfl <;> simpa [sub_eq_add_neg]
        · revert d hd; decide
        · revert d hd; decide
    have hm1 : (xL, y + 1) ∉ S := by
      have := hmiss3 (-1, 1) (by decide)
      have h1 : x + -1 = xL := by omega
      simpa [h1] using this
    have hm2 : (xL, y - 1) ∉ S := by
      have := hmiss3 (-1, -1) (by decide)
      have h1 : x + -1 = xL := by omega
      have h2 : y + -1 = y - 1 := by ring
      simpa [h1, h2] using this
    have hm3 : (xL + 1, y - 1) ∉ S := by
      have := hmiss3 (0, -1) (by decide)
      have h1 : x + 0 = xL + 1 := by omega
      have h2 : y + -1 = y - 1 := by ring
      simpa [h1, h2] using this
    have hm4 : (xL + 1, y) ∉ S := hx_eq ▸ hxnot
    -- Now (xL, y) ∈ S has 4 missing neighbors {(0, 1), (1, 0), (1, -1), (0, -1)},
    -- so (-1, 1) and (-1, 0) must be in S!
    have hdeg_L : 4 ≤ deg S (xL, y) := hStab.1 (xL, y) hL
    have hFmiss : ∀ d ∈ ({(0, 1), (1, 0), (1, -1), (0, -1)} : Finset (ℤ × ℤ)),
        (xL + d.1, y + d.2) ∉ S := by
      intro d hd
      simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simpa [sub_eq_add_neg]
    have hLm1 : (xL - 1, y + 1) ∈ S := by
      have := mem_of_four_missing hdeg_L {(0, 1), (1, 0), (1, -1), (0, -1)}
        (by decide) (by decide) hFmiss (d := (-1, 1)) (by decide) (by decide)
      simpa [sub_eq_add_neg] using this
    have hLm0 : (xL - 1, y) ∈ S := by
      have := mem_of_four_missing hdeg_L {(0, 1), (1, 0), (1, -1), (0, -1)}
        (by decide) (by decide) hFmiss (d := (-1, 0)) (by decide) (by decide)
      simpa [sub_eq_add_neg] using this
    -- Now (xL, y + 1) ∉ S has 4 neighbors in S: (xL-1, y+1), (xL-1, y), (xL, y), (xL+1, y+1)
    have hdeg_top : deg S (xL, y + 1) ≤ 3 := hStab.2 (xL, y + 1) hm1
    refine not_four_present hdeg_top {(-1, 0), (-1, -1), (0, -1), (1, 0)} (by decide) (by decide) ?_
    intro d hd
    simp only [𝒢                , 𝒞                   ] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simpa [sub_eq_add_neg] using hLm1
    · have : y + 1 + -1 = y := by ring
      simpa [sub_eq_add_neg, this] using hLm0
    · have : y + 1 + -1 = y := by ring
      simpa [this] using hL
    · simpa [hx_eq] using htop_x

/-! ### Symmetries of `ℤ × ℤ` preserving `kingGraph`, `IsPolyplet`, and `IsStable` -/

private lemma kingGraph_adj_flipY (u v : ℤ × ℤ) :
    kingGraph.Adj (u.1, -u.2) (v.1, -v.2) ↔ kingGraph.Adj u v := by
  simp only [kingGraph_adj_iff, ne_eq, Prod.mk.injEq]
  have h1 : |-u.2 - -v.2| = |u.2 - v.2| := by
    have : -u.2 - -v.2 = -(u.2 - v.2) := by ring
    rw [this, abs_neg]
  rw [h1]
  constructor
  · rintro ⟨hne, h1, h2⟩
    refine ⟨fun heq => hne ⟨congrArg Prod.fst heq, by rw [congrArg Prod.snd heq]⟩, h1, h2⟩
  · rintro ⟨hne, h1, h2⟩
    refine ⟨fun ⟨hx, hy⟩ => hne (Prod.ext hx (by omega)), h1, h2⟩

private lemma kingGraph_adj_flipX (u v : ℤ × ℤ) :
    kingGraph.Adj (-u.1, u.2) (-v.1, v.2) ↔ kingGraph.Adj u v := by
  simp only [kingGraph_adj_iff, ne_eq, Prod.mk.injEq]
  have h1 : |-u.1 - -v.1| = |u.1 - v.1| := by
    have : -u.1 - -v.1 = -(u.1 - v.1) := by ring
    rw [this, abs_neg]
  rw [h1]
  constructor
  · rintro ⟨hne, h1, h2⟩
    refine ⟨fun heq => hne ⟨by rw [congrArg Prod.fst heq], congrArg Prod.snd heq⟩, h1, h2⟩
  · rintro ⟨hne, h1, h2⟩
    refine ⟨fun ⟨hx, hy⟩ => hne (Prod.ext (by omega) hy), h1, h2⟩

private lemma isStable_image_involution {S : Finset (ℤ × ℤ)} (hStab : IsStable S)
    (φ : ℤ × ℤ → ℤ × ℤ) (hinv : ∀ v, φ (φ v) = v)
    (hadj : ∀ u v, kingGraph.Adj (φ u) (φ v) ↔ kingGraph.Adj u v) :
    IsStable (S.image φ) := by
  classical
  have hmem : ∀ v, v ∈ S.image φ ↔ φ v ∈ S := by
    intro v
    constructor
    · rintro hv
      rcases 𝒴.mp                hv with ⟨u, hu, rfl⟩
      simpa [hinv] using hu
    · intro hv
      exact 𝒴.mpr                ⟨φ v, hv, hinv v⟩
  have hdeg : ∀ v, deg (S.image φ) v = deg S (φ v) := by
    intro v
    unfold deg
    refine 𝓆                 φ φ ?_ ?_ (fun u _ => hinv u) (fun u _ => hinv u)
    · intro u hu
      simp only [𝒯             , 𝒜                ] at hu ⊢
      exact ⟨(hmem u).mp hu.1, (hadj v u).mpr hu.2⟩
    · intro u hu
      simp only [𝒯             , 𝒜                ] at hu ⊢
      refine ⟨(hmem (φ u)).mpr (by simpa [hinv] using hu.1), ?_⟩
      exact (hadj v (φ u)).mp (by simpa [hinv] using hu.2)
  constructor
  · intro v hv; rw [hdeg]; exact hStab.1 _ ((hmem v).mp hv)
  · intro v hv; rw [hdeg]; exact hStab.2 _ (fun hm => hv ((hmem v).mpr hm))

private lemma isStable_flipY {S : Finset (ℤ × ℤ)} (hStab : IsStable S) :
    IsStable (S.image fun v => (v.1, -v.2)) :=
  isStable_image_involution hStab (fun v => (v.1, -v.2))
    (fun v => by ext <;> simp) kingGraph_adj_flipY

private lemma isStable_flipX {S : Finset (ℤ × ℤ)} (hStab : IsStable S) :
    IsStable (S.image fun v => (-v.1, v.2)) :=
  isStable_image_involution hStab (fun v => (-v.1, v.2))
    (fun v => by ext <;> simp) kingGraph_adj_flipX

/-! ### Helper for King-Chains (`List (ℤ × ℤ)`) -/

private def IsKingChain (S : Finset (ℤ × ℤ)) (L : List (ℤ × ℤ)) : Prop :=
  L ≠ [] ∧ (∀ v ∈ L, v ∈ S) ∧
    ∀ i (hi : i + 1 < L.length), kingGraph.Adj (L[i]'(by omega)) (L[i + 1]'hi)

private lemma exists_kingChain_of_walk {S : Finset (ℤ × ℤ)}
    {a b : (S : Set (ℤ × ℤ))} (w : (kingGraph.induce (S : Set (ℤ × ℤ))).Walk a b) :
    ∃ L : List (ℤ × ℤ), IsKingChain S L ∧
      ∃ hne : L ≠ [], L.head hne = a.1 ∧ L.getLast hne = b.1 := by
  induction w with
  | nil =>
    rename_i a
    refine ⟨[a.1], ⟨by simp, by simp [a.2], by intro i hi; simp at hi⟩, by simp, rfl, rfl⟩
  | @cons a b c hadj w' ih =>
    obtain ⟨L, ⟨hLne, hLmem, hLadj⟩, _, hhead, hlast⟩ := ih
    refine ⟨a.1 :: L, ⟨by simp, ?_, ?_⟩, by simp, rfl, ?_⟩
    · intro x hx
      simp only [𝔊            ] at hx
      rcases hx with rfl | hx
      · exact a.2
      · exact hLmem x hx
    · intro i hi
      cases i with
      | zero =>
        simp only [𝓴                     , 𝓧                     ]
        have h0 : L[0]'(𝒾                         hLne) = b.1 := by
          rw [← 𝒳                        ]; exact hhead
        rw [h0]
        exact hadj
      | succ j =>
        simp only [𝓧                     ]
        exact hLadj j (by simp at hi; omega)
    · rw [𝔶                 hLne]
      exact hlast

private lemma exists_kingChain_of_polyplet {S : Finset (ℤ × ℤ)} (hPoly : IsPolyplet S)
    {u v : ℤ × ℤ} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ L : List (ℤ × ℤ), IsKingChain S L ∧
      ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
  obtain ⟨w⟩ := hPoly.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact exists_kingChain_of_walk w

/-- Along a king-chain, every integer between the `f`-values of its endpoints is hit
whenever `f` changes by at most `1` per step. -/
private lemma kingChain_intermediate {S : Finset (ℤ × ℤ)} {L : List (ℤ × ℤ)}
    (hL : IsKingChain S L) (f : ℤ × ℤ → ℤ)
    (hf : ∀ u v, kingGraph.Adj u v → |f u - f v| ≤ 1)
    {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (hab : a ≤ b)
    (k : ℤ) (hk1 : min (f (L[a]'ha)) (f (L[b]'hb)) ≤ k)
    (hk2 : k ≤ max (f (L[a]'ha)) (f (L[b]'hb))) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ ∃ hi : i < L.length, f (L[i]'hi) = k := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [min_self, max_self] at hk1 hk2
    exact ⟨0, le_rfl, le_rfl, hb, by omega⟩
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq
      simp only [min_self, max_self] at hk1 hk2
      exact ⟨b + 1, le_rfl, le_rfl, hb, by omega⟩
    · have hab' : a ≤ b := by omega
      have hb' : b < L.length := by omega
      have hstep := hf _ _ (hL.2.2 b hb)
      rw [abs_le] at hstep
      by_cases hhit : f (L[b + 1]'hb) = k
      · exact ⟨b + 1, by omega, le_rfl, hb, hhit⟩
      · have hk1' : min (f (L[a]'ha)) (f (L[b]'hb')) ≤ k := by
          simp only [min_le_iff] at hk1 ⊢
          rcases hk1 with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        have hk2' : k ≤ max (f (L[a]'ha)) (f (L[b]'hb')) := by
          simp only [le_max_iff] at hk2 ⊢
          rcases hk2 with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        obtain ⟨i, hi1, hi2, hi3, hfi⟩ := ih hb' hab' hk1' hk2'
        exact ⟨i, hi1, by omega, hi3, hfi⟩

/-- Horizontal segment from `(x₁, y)` to `(x₂, y)` as a list. -/
private def horizSeg (x₁ x₂ y : ℤ) : List (ℤ × ℤ) :=
  if x₁ ≤ x₂ then
    (𝔏          ((x₂ - x₁).toNat + 1)).map fun (k : ℕ) => (x₁ + (k : ℤ), y)
  else
    (𝔏          ((x₁ - x₂).toNat + 1)).map fun (k : ℕ) => (x₁ - (k : ℤ), y)

private lemma horizSeg_ne_nil (x₁ x₂ y : ℤ) : horizSeg x₁ x₂ y ≠ [] := by
  unfold horizSeg
  split_ifs <;> simp [𝔦              ]

private lemma horizSeg_head (x₁ x₂ y : ℤ) :
    (horizSeg x₁ x₂ y).head (horizSeg_ne_nil x₁ x₂ y) = (x₁, y) := by
  rw [𝒳                        ]
  unfold horizSeg
  split_ifs <;> simp only [𝓑               , 𝓓                 , Nat.cast_zero, add_zero, sub_zero]

private lemma horizSeg_getLast (x₁ x₂ y : ℤ) :
    (horizSeg x₁ x₂ y).getLast (horizSeg_ne_nil x₁ x₂ y) = (x₂, y) := by
  rw [𝒷                      ]
  unfold horizSeg
  split_ifs with h
  · simp only [𝓮              , 𝔄                , 𝔃                 , 𝓑               ,
      𝓓                 ]
    have hnn : ((x₂ - x₁).toNat : ℤ) = x₂ - x₁ := 𝒽                   (by omega)
    ext
    · dsimp only; omega
    · rfl
  · simp only [𝓮              , 𝔄                , 𝔃                 , 𝓑               ,
      𝓓                 ]
    have hnn : ((x₁ - x₂).toNat : ℤ) = x₁ - x₂ := 𝒽                   (by omega)
    ext
    · dsimp only; omega
    · rfl

private lemma horizSeg_mem (x₁ x₂ y : ℤ) {v : ℤ × ℤ} (hv : v ∈ horizSeg x₁ x₂ y) :
    v.2 = y ∧ min x₁ x₂ ≤ v.1 ∧ v.1 ≤ max x₁ x₂ := by
  unfold horizSeg at hv
  split_ifs at hv with h
  · simp only [𝓛           , 𝔇             ] at hv
    rcases hv with ⟨k, hk, rfl⟩
    have hnn : ((x₂ - x₁).toNat : ℤ) = x₂ - x₁ := 𝒽                   (by omega)
    have hkle : (k : ℤ) ≤ x₂ - x₁ := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [min_eq_left h]; dsimp only; omega
    · rw [max_eq_right h]; dsimp only; omega
  · simp only [𝓛           , 𝔇             ] at hv
    rcases hv with ⟨k, hk, rfl⟩
    have hnn : ((x₁ - x₂).toNat : ℤ) = x₁ - x₂ := 𝒽                   (by omega)
    have hkle : (k : ℤ) ≤ x₁ - x₂ := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [min_eq_right (le_of_not_ge h)]; dsimp only; omega
    · rw [max_eq_left (le_of_not_ge h)]; dsimp only; omega

private lemma horizSeg_adj (x₁ x₂ y : ℤ) (i : ℕ) (hi : i + 1 < (horizSeg x₁ x₂ y).length) :
    kingGraph.Adj ((horizSeg x₁ x₂ y)[i]'(by omega)) ((horizSeg x₁ x₂ y)[i + 1]'hi) := by
  unfold horizSeg at hi ⊢
  split_ifs at hi ⊢ with h
  · simp only [𝓑               , 𝓓                 , kingGraph_adj_iff, ne_eq, Prod.mk.injEq]
    refine ⟨by rintro ⟨h1, _⟩; omega, ?_, by simp⟩
    have h1 : (x₁ + (i : ℤ)) - (x₁ + ((i + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
    rw [h1]; norm_num
  · simp only [𝓑               , 𝓓                 , kingGraph_adj_iff, ne_eq, Prod.mk.injEq]
    refine ⟨by rintro ⟨h1, _⟩; omega, ?_, by simp⟩
    have h1 : (x₁ - (i : ℤ)) - (x₁ - ((i + 1 : ℕ) : ℤ)) = 1 := by push_cast; ring
    rw [h1]; norm_num

private def chainMaxDev (y0 : ℤ) (L : List (ℤ × ℤ)) : ℕ :=
  L.foldr (fun v acc => max (v.2 - y0).natAbs acc) 0

private def chainCountMax (y0 : ℤ) (L : List (ℤ × ℤ)) : ℕ :=
  (L.filter fun v => (v.2 - y0).natAbs == chainMaxDev y0 L).length

private lemma le_chainMaxDev {y0 : ℤ} {L : List (ℤ × ℤ)} {v : ℤ × ℤ} (hv : v ∈ L) :
    (v.2 - y0).natAbs ≤ chainMaxDev y0 L := by
  induction L with
  | nil => simp at hv
  | cons a t ih =>
    simp only [𝔊            ] at hv
    simp only [chainMaxDev, 𝔅              ]
    rcases hv with rfl | hv
    · exact le_max_left _ _
    · exact le_trans (ih hv) (le_max_right _ _)

private lemma chainMaxDev_le {y0 : ℤ} {L : List (ℤ × ℤ)} {m : ℕ}
    (hm : ∀ v ∈ L, (v.2 - y0).natAbs ≤ m) :
    chainMaxDev y0 L ≤ m := by
  induction L with
  | nil => simp [chainMaxDev]
  | cons a t ih =>
    simp only [chainMaxDev, 𝔅              ]
    exact max_le (hm a (𝓩                  ..))
      (ih fun v hv => hm v (𝓾                    _ hv))

private lemma exists_mem_chainMaxDev {y0 : ℤ} {L : List (ℤ × ℤ)} (hL : L ≠ []) :
    ∃ v ∈ L, (v.2 - y0).natAbs = chainMaxDev y0 L := by
  induction L with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, 𝓩                  .., by simp [chainMaxDev]⟩
    | cons b t' =>
      obtain ⟨v, hv, hveq⟩ := ih (by simp)
      have hcons : chainMaxDev y0 (a :: b :: t') = max (a.2 - y0).natAbs (chainMaxDev y0 (b :: t')) := rfl
      rw [hcons]
      by_cases hle : (a.2 - y0).natAbs ≤ chainMaxDev y0 (b :: t')
      · rw [max_eq_right hle]
        exact ⟨v, 𝓾                    _ hv, hveq⟩
      · push_neg at hle
        rw [max_eq_left hle.le]
        exact ⟨a, 𝓩                  .., rfl⟩

/-- Shortcutting a positive-side peak (`y = y0 + H`, `H ≥ 1`) of a king-chain in a 4-stable set
produces a king-chain with the same endpoints and strictly smaller `(chainMaxDev, chainCountMax)`. -/
private lemma shortcut_top_peak {S : Finset (ℤ × ℤ)} (hStab : IsStable S)
    {L : List (ℤ × ℤ)} (hL : IsKingChain S L)
    (hlastY : (L.getLast hL.1).2 = (L.head hL.1).2)
    (hHpos : 1 ≤ chainMaxDev (L.head hL.1).2 L)
    (htop : ∃ v ∈ L, v.2 = (L.head hL.1).2 + (chainMaxDev (L.head hL.1).2 L : ℤ)) :
    ∃ Lnew : List (ℤ × ℤ), ∃ hLnew : IsKingChain S Lnew,
      Lnew.head hLnew.1 = L.head hL.1 ∧
      Lnew.getLast hLnew.1 = L.getLast hL.1 ∧
      Prod.Lex (· < ·) (· < ·)
        (chainMaxDev (L.head hL.1).2 Lnew, chainCountMax (L.head hL.1).2 Lnew)
        (chainMaxDev (L.head hL.1).2 L, chainCountMax (L.head hL.1).2 L) := by
  classical
  set y0 := (L.head hL.1).2
  set H := chainMaxDev y0 L
  have hHpos' : 1 ≤ H := hHpos
  have hex_idx : ∃ a : ℕ, ∃ ha : a < L.length, (L[a]'ha).2 = y0 + H := by
    obtain ⟨vp, hvp_mem, hvp_y⟩ := htop
    obtain ⟨a, ha, hEq⟩ := 𝓽.mp                    hvp_mem
    exact ⟨a, ha, hEq ▸ hvp_y⟩
  let a := 𝔈        hex_idx
  obtain ⟨ha_lt, ha_y⟩ := 𝓲             hex_idx
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have h0eq : L[a]'ha_lt = L.head hL.1 := by simp [ha0, 𝒳                        ]
    have : y0 = y0 + (H : ℤ) := by rw [← ha_y, h0eq]
    omega
  have ha_prev_lt : a - 1 < L.length := by omega
  have ha_prev_y : (L[a - 1]'ha_prev_lt).2 = y0 + H - 1 := by
    have hadj := hL.2.2 (a - 1) (by omega)
    have hstep := abs_le.mp ((kingGraph_adj_iff _ _).mp hadj |>.2.2)
    have hleH : ((L[a - 1]'ha_prev_lt).2 - y0).natAbs ≤ H := le_chainMaxDev (𝓁                ha_prev_lt)
    have hneH : (L[a - 1]'ha_prev_lt).2 ≠ y0 + H := fun heq =>
      𝓶            hex_idx (m := a - 1) (by omega) ⟨ha_prev_lt, heq⟩
    have hIdx : L[a - 1 + 1]'(by omega) = L[a]'ha_lt := by congr 1; omega
    rw [hIdx, ha_y] at hstep
    omega
  have hex_after : ∃ k : ℕ, ∃ hk : k < L.length, a < k ∧ (L[k]'hk).2 ≠ y0 + H := by
    refine ⟨L.length - 1, by omega, ?_, ?_⟩
    · by_contra hge
      have hEq : a = L.length - 1 := by omega
      have hlasteq : L[a]'ha_lt = L.getLast hL.1 := by simp [hEq, 𝒷                      ]
      rw [hlasteq, hlastY] at ha_y
      omega
    · rw [← 𝒷                       hL.1, hlastY]; omega
  let k := 𝔈        hex_after
  obtain ⟨hk_lt, ha_lt_k, hk_ne⟩ := 𝓲             hex_after
  have hb_y : ∀ j (hj : j < L.length), a ≤ j → j < k → (L[j]'hj).2 = y0 + H := by
    intro j hj hj1 hj2
    by_contra hne
    by_cases hja : j = a
    · exact hne (hja ▸ ha_y)
    · exact 𝓶            hex_after hj2 ⟨hj, by omega, hne⟩
  have hk_y : (L[k]'hk_lt).2 = y0 + H - 1 := by
    have hadj := hL.2.2 (k - 1) (by omega)
    have hstep := abs_le.mp ((kingGraph_adj_iff _ _).mp hadj |>.2.2)
    have hleH : ((L[k]'hk_lt).2 - y0).natAbs ≤ H := le_chainMaxDev (𝓁                hk_lt)
    have hk_ne' : (L[k]'hk_lt).2 ≠ y0 + H := hk_ne
    have hprev_y := hb_y (k - 1) (by omega) (by omega) (by omega)
    have hIdx : L[k - 1 + 1]'(by omega) = L[k]'hk_lt := by congr 1; omega
    have hstep' : -1 ≤ (y0 + H) - (L[k]'hk_lt).2 ∧ (y0 + H) - (L[k]'hk_lt).2 ≤ 1 := by
      simpa only [hIdx, hprev_y] using hstep
    omega
  set u := L[a - 1]'ha_prev_lt
  set w := L[k]'hk_lt
  have hseg_in : ∀ z : ℤ, min u.1 w.1 ≤ z → z ≤ max u.1 w.1 → (z, y0 + H - 1) ∈ S := by
    have hu_mem : (u.1, y0 + H - 1) ∈ S := by
      have : (u.1, y0 + H - 1) = u := Prod.ext rfl ha_prev_y.symm
      rw [this]; exact hL.2.1 _ (𝓁                ha_prev_lt)
    have hw_mem : (w.1, y0 + H - 1) ∈ S := by
      have : (w.1, y0 + H - 1) = w := Prod.ext rfl hk_y.symm
      rw [this]; exact hL.2.1 _ (𝓁                hk_lt)
    by_cases huw : u.1 = w.1
    · intro z hz1 hz2
      have : z = u.1 := by simp [huw] at hz1 hz2; omega
      rw [this]; exact hu_mem
    · have htop_all : ∀ z : ℤ, min u.1 w.1 + 1 ≤ z → z ≤ max u.1 w.1 - 1 → (z, y0 + H) ∈ S := by
        intro z hz1 hz2
        have hadj1 := abs_le.mp ((kingGraph_adj_iff _ _).mp (hL.2.2 (a - 1) (by omega)) |>.2.1)
        have hadj2 := abs_le.mp ((kingGraph_adj_iff _ _).mp (hL.2.2 (k - 1) (by omega)) |>.2.1)
        have hIdx1 : L[a - 1 + 1]'(by omega) = L[a]'ha_lt := by congr 1; omega
        have hIdx2 : L[k - 1 + 1]'(by omega) = L[k]'hk_lt := by congr 1; omega
        rw [hIdx1] at hadj1; rw [hIdx2] at hadj2
        have hu1 : (L[a - 1]'ha_prev_lt).1 = u.1 := rfl
        have hw1 : (L[k]'hk_lt).1 = w.1 := rfl
        rw [hu1] at hadj1; rw [hw1] at hadj2
        have hz_lo : min (L[a]'ha_lt).1 (L[k - 1]'(by omega)).1 ≤ z := by
          rw [min_le_iff]
          by_cases hle : u.1 ≤ w.1
          · rw [min_eq_left hle] at hz1; exact Or.inl (by omega)
          · rw [min_eq_right (le_of_not_ge hle)] at hz1; exact Or.inr (by omega)
        have hz_hi : z ≤ max (L[a]'ha_lt).1 (L[k - 1]'(by omega)).1 := by
          rw [le_max_iff]
          by_cases hle : u.1 ≤ w.1
          · rw [max_eq_right hle] at hz2; exact Or.inr (by omega)
          · rw [max_eq_left (le_of_not_ge hle)] at hz2; exact Or.inl (by omega)
        obtain ⟨j, hj1, hj2, hjlt, hxj⟩ := kingChain_intermediate hL Prod.fst
          (fun p q hadj => (kingGraph_adj_iff p q).mp hadj |>.2.1)
          ha_lt (by omega : k - 1 < L.length) (by omega) z hz_lo hz_hi
        have hyj := hb_y j hjlt hj1 (by omega)
        have hpeq : (z, y0 + H) = L[j]'hjlt := Prod.ext hxj.symm hyj.symm
        rw [hpeq]; exact hL.2.1 _ (𝓁                hjlt)
      have hyplus : (y0 + (H : ℤ) - 1) + 1 = y0 + H := by ring
      rcases lt_or_gt_of_ne huw with hlt | hgt
      · intro z hz1 hz2
        rw [min_eq_left hlt.le] at hz1; rw [max_eq_right hlt.le] at hz2
        exact no_height_one_arch hStab hu_mem hw_mem hlt
          (fun t ht1 ht2 => by
            have hpt : (t, y0 + (H : ℤ) - 1 + 1) = (t, y0 + H) := Prod.ext rfl hyplus
            rw [hpt]
            exact htop_all t (by rw [min_eq_left hlt.le]; omega) (by rw [max_eq_right hlt.le]; omega))
          z hz1 hz2
      · intro z hz1 hz2
        rw [min_eq_right hgt.le] at hz1; rw [max_eq_left hgt.le] at hz2
        exact no_height_one_arch hStab hw_mem hu_mem hgt
          (fun t ht1 ht2 => by
            have hpt : (t, y0 + (H : ℤ) - 1 + 1) = (t, y0 + H) := Prod.ext rfl hyplus
            rw [hpt]
            exact htop_all t (by rw [min_eq_right hgt.le]; omega) (by rw [max_eq_left hgt.le]; omega))
          z hz1 hz2
  set seg := horizSeg u.1 w.1 (y0 + H - 1)
  set pref := L.take (a - 1)
  set suff := L.drop (k + 1)
  set Lnew := pref ++ seg ++ suff
  have hseg_ne : seg ≠ [] := horizSeg_ne_nil _ _ _
  have hseg_pos : 0 < seg.length := 𝒾                         hseg_ne
  have hseg_first : seg[0]'hseg_pos = u := by
    rw [← 𝒳                         hseg_ne, horizSeg_head]
    exact Prod.ext rfl ha_prev_y.symm
  have hseg_last : seg[seg.length - 1]'(by omega) = w := by
    rw [← 𝒷                       hseg_ne, horizSeg_getLast]
    exact Prod.ext rfl hk_y.symm
  have hLnew_len : Lnew.length = pref.length + seg.length + suff.length := by
    simp only [Lnew, 𝒵                 ]
  have hLnew_ne : Lnew ≠ [] := by
    intro h; have := congrArg 𝔰           h; rw [hLnew_len, 𝔭              ] at this; omega
  have hpref_len : pref.length = a - 1 := by simp [pref]; omega
  have hsuff_len : suff.length = L.length - (k + 1) := by simp [suff]
  have hLnew_mem : ∀ v ∈ Lnew, v ∈ S := by
    intro v hv
    simp only [Lnew, 𝓭              ] at hv
    rcases hv with (hv | hv) | hv
    · exact hL.2.1 v (𝓻                    hv)
    · obtain ⟨hvy, hv1, hv2⟩ := horizSeg_mem _ _ _ hv
      have : v = (v.1, y0 + H - 1) := Prod.ext rfl hvy
      rw [this]; exact hseg_in v.1 hv1 hv2
    · exact hL.2.1 v (𝓼                    hv)
  have hLnew_adj : ∀ i (hi : i + 1 < Lnew.length),
      kingGraph.Adj (Lnew[i]'(by omega)) (Lnew[i + 1]'hi) := by
    intro i hi
    by_cases h1 : i + 1 < pref.length
    · have heq1 : Lnew[i]'(by omega) = L[i]'(by omega) := by
        simp only [Lnew, 𝓇                , 𝒲                        (by omega : i < pref.length),
          pref, 𝓖                ]
      have heq2 : Lnew[i + 1]'hi = L[i + 1]'(by omega) := by
        simp only [Lnew, 𝓇                , 𝒲                        h1, pref, 𝓖                ]
      rw [heq1, heq2]; exact hL.2.2 i (by omega)
    · by_cases h2 : i + 1 = pref.length
      · have heq1 : Lnew[i]'(by omega) = L[a - 2]'(by omega) := by
          simp only [Lnew, 𝓇                , 𝒲                        (by omega : i < pref.length),
            pref, 𝓖                ]
          congr 1; omega
        have heq2 : Lnew[i + 1]'hi = u := by
          simp only [Lnew, 𝓇                ]
          rw [𝒱                         (by omega : pref.length ≤ i + 1)]
          rw [𝒲                        (by omega : i + 1 - pref.length < seg.length)]
          have hz : i + 1 - pref.length = 0 := by omega
          simp only [hz]; exact hseg_first
        rw [heq1, heq2]
        have := hL.2.2 (a - 2) (by omega)
        have hIdx : L[a - 2 + 1]'(by omega) = u := by simp only [u]; congr 1; omega
        rw [hIdx] at this; exact this
      · by_cases h3 : i + 1 < pref.length + seg.length
        · have heq1 : Lnew[i]'(by omega) = seg[i - pref.length]'(by omega) := by
            simp only [Lnew, 𝓇                ]
            rw [𝒱                         (by omega), 𝒲                        (by omega)]
          have heq2 : Lnew[i + 1]'hi = seg[i - pref.length + 1]'(by omega) := by
            simp only [Lnew, 𝓇                ]
            rw [𝒱                         (by omega), 𝒲                        (by omega)]
            congr 1; omega
          rw [heq1, heq2]
          exact horizSeg_adj u.1 w.1 (y0 + H - 1) (i - pref.length)
            (show i - pref.length + 1 < seg.length by omega)
        · by_cases h4 : i + 1 = pref.length + seg.length
          · have heq1 : Lnew[i]'(by omega) = w := by
              simp only [Lnew, 𝓇                ]
              rw [𝒱                         (by omega), 𝒲                        (by omega)]
              have hlastidx : i - pref.length = seg.length - 1 := by omega
              simp only [hlastidx]; exact hseg_last
            have heq2 : Lnew[i + 1]'hi = L[k + 1]'(by omega) := by
              simp only [Lnew]
              rw [𝒱                         (by rw [𝒵                 ]; omega)]
              have hz : i + 1 - (pref ++ seg).length = 0 := by rw [𝒵                 ]; omega
              simp only [hz, suff, 𝓗                , Nat.add_zero]
            rw [heq1, heq2]
            exact hL.2.2 k (by omega)
          · have heq1 : Lnew[i]'(by omega) = L[k + 1 + (i - (pref.length + seg.length))]'(by omega) := by
              simp only [Lnew]
              rw [𝒱                         (by rw [𝒵                 ]; omega)]
              simp only [suff, 𝓗                , 𝒵                 ]
            have heq2 : Lnew[i + 1]'hi = L[k + 1 + (i - (pref.length + seg.length)) + 1]'(by omega) := by
              simp only [Lnew]
              rw [𝒱                         (by rw [𝒵                 ]; omega)]
              simp only [suff, 𝓗                , 𝒵                 ]
              congr 1; omega
            rw [heq1, heq2]
            exact hL.2.2 _ (by omega)
  have hLnew : IsKingChain S Lnew := ⟨hLnew_ne, hLnew_mem, hLnew_adj⟩
  have hLnew_head : Lnew.head hLnew_ne = L.head hL.1 := by
    rw [𝒳                        , 𝒳                        ]
    by_cases ha1 : a = 1
    · have hp0 : pref = [] := by simp [pref, ha1]
      simp only [Lnew, hp0, 𝔨              ]
      rw [𝒲                        hseg_pos, hseg_first]
      simp only [u, ha1]
    · have hp_pos : 0 < pref.length := by omega
      simp only [Lnew, 𝓇                , 𝒲                        hp_pos, pref, 𝓖                ]
  have hLnew_last : Lnew.getLast hLnew_ne = L.getLast hL.1 := by
    rw [𝒷                      , 𝒷                      ]
    by_cases hk_last : k = L.length - 1
    · have hs0 : suff = [] := by simp [suff]; omega
      simp only [Lnew, hs0, 𝕁              ]
      rw [𝒱                         (by rw [𝒵                 ]; omega)]
      have hidx : (pref ++ seg).length - 1 - pref.length = seg.length - 1 := by
        rw [𝒵                 ]; omega
      simp only [hidx, hseg_last, w, hk_last]
    · have hs_pos : 0 < suff.length := by omega
      simp only [Lnew]
      rw [𝒱                         (by rw [hLnew_len, 𝒵                 ]; omega)]
      simp only [suff, 𝓗                , 𝒵                 , 𝔯               ]
      congr 1; omega
  have hmax_le : chainMaxDev y0 Lnew ≤ H := by
    apply chainMaxDev_le
    intro v hv
    simp only [Lnew, 𝓭              ] at hv
    rcases hv with (hv | hv) | hv
    · exact le_chainMaxDev (𝓻                    hv)
    · obtain ⟨hvy, _, _⟩ := horizSeg_mem _ _ _ hv
      rw [hvy]
      have : y0 + (H : ℤ) - 1 - y0 = (H : ℤ) - 1 := by ring
      rw [this]; omega
    · exact le_chainMaxDev (𝓼                    hv)
  refine ⟨Lnew, hLnew, hLnew_head, hLnew_last, ?_⟩
  by_cases hlt : chainMaxDev y0 Lnew < H
  · exact Prod.Lex.left _ _ hlt
  · have heqH : chainMaxDev y0 Lnew = H := by omega
    rw [heqH]
    refine Prod.Lex.right _ ?_
    unfold chainCountMax
    rw [heqH]
    set f := fun v : ℤ × ℤ => (v.2 - y0).natAbs == H
    have hseg0 : (seg.filter f).length = 0 := by
      rw [𝔮                      , 𝔹                     ]
      intro v hv
      obtain ⟨hvy, _, _⟩ := horizSeg_mem _ _ _ hv
      simp only [f, hvy, beq_iff_eq]
      have : y0 + (H : ℤ) - 1 - y0 = (H : ℤ) - 1 := by ring
      rw [this]; omega
    have hLnew_cnt : (Lnew.filter f).length = (pref.filter f).length + (suff.filter f).length := by
      simp only [Lnew, 𝔂                 , 𝒵                 , hseg0, add_zero]
    set mid := (L.drop (a - 1)).take (k + 1 - (a - 1))
    have hsplit : L = pref ++ mid ++ suff := by
      have h1 : L = L.take (a - 1) ++ L.drop (a - 1) := (𝓷                     _ _).symm
      have h2 : L.drop (a - 1) = mid ++ (L.drop (a - 1)).drop (k + 1 - (a - 1)) :=
        (𝓷                     _ _).symm
      have h3 : (L.drop (a - 1)).drop (k + 1 - (a - 1)) = L.drop (k + 1) := by
        rw [𝕀             ]; congr 1; omega
      rw [h3] at h2
      rw [𝓇                , ← h2]
      exact h1
    have hmid_pos : 0 < (mid.filter f).length := by
      rw [𝔬                  ]
      intro hemp
      have ha_in_mid : L[a]'ha_lt ∈ mid := by
        rw [𝓽                   ]
        refine ⟨1, ?_, ?_⟩
        · simp [mid]; omega
        · simp only [mid, 𝓖                , 𝓗                ]
          congr 1; omega
      have hfa : f (L[a]'ha_lt) = true := by
        simp only [f, beq_iff_eq]
        rw [ha_y]
        have : y0 + (H : ℤ) - y0 = (H : ℤ) := by ring
        rw [this]; exact Int.natAbs_natCast H
      have : L[a]'ha_lt ∈ mid.filter f := 𝔪.mpr               ⟨ha_in_mid, hfa⟩
      rw [hemp] at this
      exact 𝔧                this
    have hL_cnt : (L.filter f).length =
        (pref.filter f).length + (mid.filter f).length + (suff.filter f).length := by
      conv_lhs => rw [hsplit]
      simp only [𝔂                 , 𝒵                 ]
    omega

/-- Horizontal convexity of any 8-connected 4-stable set. -/
private lemma horiz_convex {S : Finset (ℤ × ℤ)} (hPoly : IsPolyplet S) (hStab : IsStable S) :
    ∀ x₁ x₂ x y : ℤ, (x₁, y) ∈ S → (x₂, y) ∈ S → x₁ ≤ x → x ≤ x₂ → (x, y) ∈ S := by
  have hmain : ∀ (p : ℕ × ℕ), ∀ (S' : Finset (ℤ × ℤ)), IsStable S' →
      ∀ (L : List (ℤ × ℤ)) (hL : IsKingChain S' L),
      let y0 := (L.head hL.1).2
      (chainMaxDev y0 L, chainCountMax y0 L) = p →
      (L.getLast hL.1).2 = y0 →
      ∀ x : ℤ, min (L.head hL.1).1 (L.getLast hL.1).1 ≤ x →
        x ≤ max (L.head hL.1).1 (L.getLast hL.1).1 → (x, y0) ∈ S' := by
    intro p
    have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
      WellFounded.prod_lex 𝓫.wf            𝓫.wf           
    induction p using hwf.induction with
    | h p ih =>
      intro S' hStab' L hL y0 hp hlastY x hx1 hx2
      set H := chainMaxDev y0 L
      by_cases hH0 : H = 0
      · have hlen : 0 < L.length := 𝒾                         hL.1
        have hhead0 : L[0]'hlen = L.head hL.1 := (𝒳                         hL.1).symm
        have hlast0 : L[L.length - 1]'(by omega) = L.getLast hL.1 :=
          (𝒷                       hL.1).symm
        have hmid := kingChain_intermediate hL Prod.fst
          (fun u v hadj => (kingGraph_adj_iff u v).mp hadj |>.2.1)
          (a := 0) (b := L.length - 1) hlen (by omega) (by omega) x
          (by rw [hhead0, hlast0]; exact hx1) (by rw [hhead0, hlast0]; exact hx2)
        obtain ⟨i, _, _, hi, hxi⟩ := hmid
        have hmem : L[i]'hi ∈ S' := hL.2.1 _ (𝓁                hi)
        have hyi : (L[i]'hi).2 = y0 := by
          have hle := le_chainMaxDev (y0 := y0) (𝓁                hi)
          have : (L[i]'hi).2 - y0 = 0 := Int.natAbs_eq_zero.mp (by omega)
          omega
        have heq : (x, y0) = L[i]'hi := Prod.ext hxi.symm hyi.symm
        rw [heq]; exact hmem
      · obtain ⟨vpeak, hvpeak_mem, hvpeak_eq⟩ := exists_mem_chainMaxDev (y0 := y0) hL.1
        have hpeak_cases : vpeak.2 = y0 + (H : ℤ) ∨ vpeak.2 = y0 - (H : ℤ) := by omega
        rcases hpeak_cases with hpos | hneg
        · obtain ⟨Lnew, hLnew, hhead, hlast, hlex⟩ :=
            shortcut_top_peak hStab' hL hlastY (show 1 ≤ H by omega) ⟨vpeak, hvpeak_mem, hpos⟩
          have hres := ih _ (hp ▸ hlex) S' hStab' Lnew hLnew (by rw [hhead])
            (by rw [hlast, hhead]; exact hlastY) x
            (by rw [hhead, hlast]; exact hx1) (by rw [hhead, hlast]; exact hx2)
          simpa [hhead] using hres
        · set Sf := S'.image fun v => (v.1, -v.2)
          set Lf := L.map fun v => (v.1, -v.2)
          have hLf_ne : Lf ≠ [] := by simp [Lf, hL.1]
          have hLf : IsKingChain Sf Lf := by
            refine ⟨hLf_ne, ?_, ?_⟩
            · intro v hv
              simp only [Lf, 𝓛           ] at hv
              rcases hv with ⟨u, hu, rfl⟩
              exact 𝒴.mpr                ⟨u, hL.2.1 u hu, rfl⟩
            · intro i hi
              simp only [Lf, 𝓑               ]
              rw [kingGraph_adj_flipY]
              exact hL.2.2 i (by simp [Lf] at hi; exact hi)
          have hLf_head : Lf.head hLf_ne = ((L.head hL.1).1, -y0) := by
            simp [Lf, y0, 𝔲            ]
          have hLf_last : Lf.getLast hLf_ne = ((L.getLast hL.1).1, -y0) := by
            simp [Lf, 𝔵               , hlastY]
          have hdev_eq : ∀ u : ℤ × ℤ, (-u.2 - -y0).natAbs = (u.2 - y0).natAbs := by
            intro u
            have : -u.2 - -y0 = -(u.2 - y0) := by ring
            rw [this, Int.natAbs_neg]
          have hH_f : chainMaxDev (-y0) Lf = H := by
            apply le_antisymm
            · apply chainMaxDev_le
              intro v hv
              simp only [Lf, 𝓛           ] at hv
              rcases hv with ⟨u, hu, rfl⟩
              rw [hdev_eq]
              exact le_chainMaxDev hu
            · have : ((vpeak.1, -vpeak.2).2 - -y0).natAbs ≤ chainMaxDev (-y0) Lf :=
                le_chainMaxDev (𝓛.mpr            ⟨vpeak, hvpeak_mem, rfl⟩)
              dsimp at this
              rw [hdev_eq, hvpeak_eq] at this
              exact this
          have hC_f : chainCountMax (-y0) Lf = chainCountMax y0 L := by
            unfold chainCountMax
            rw [hH_f]
            change ((L.map fun v => (v.1, -v.2)).filter fun v => (v.2 - -y0).natAbs == H).length =
              (L.filter fun v => (v.2 - y0).natAbs == H).length
            rw [𝔸              , 𝓮              ]
            congr 1
            refine 𝔾                 fun u _ => ?_
            simp only [Function.comp, hdev_eq]
          obtain ⟨Lnew, hLnew, hhead, hlast, hlex⟩ :=
            shortcut_top_peak (isStable_flipY hStab') hLf (by rw [hLf_last, hLf_head])
              (by rw [hLf_head]; dsimp only; rw [hH_f]; omega)
              ⟨(vpeak.1, -vpeak.2), 𝓛.mpr            ⟨vpeak, hvpeak_mem, rfl⟩, by
                rw [hLf_head]; dsimp only; rw [hH_f]; omega⟩
          have hlex' : Prod.Lex (· < ·) (· < ·)
              (chainMaxDev (Lnew.head hLnew.1).2 Lnew, chainCountMax (Lnew.head hLnew.1).2 Lnew) p := by
            rw [hhead]
            rw [hLf_head] at hlex ⊢
            dsimp only at hlex ⊢
            rw [hH_f, hC_f] at hlex
            exact hp ▸ hlex
          have hres := ih _ hlex' Sf (isStable_flipY hStab') Lnew hLnew rfl
            (by rw [hlast, hhead, hLf_last, hLf_head]) x
            (by rw [hhead, hlast, hLf_head, hLf_last]; exact hx1)
            (by rw [hhead, hlast, hLf_head, hLf_last]; exact hx2)
          rw [hhead, hLf_head] at hres
          simp only [Sf, 𝒴               ] at hres
          rcases hres with ⟨u, hu, heq⟩
          have : u = (x, y0) := by
            simp only [Prod.mk.injEq] at heq
            ext <;> dsimp only <;> omega
          rw [← this]; exact hu
  intro x₁ x₂ x y h1 h2 hx1 hx2
  obtain ⟨L, hL, _, hhead, hlast⟩ := exists_kingChain_of_polyplet hPoly h1 h2
  have hres := hmain _ S hStab L hL rfl (by rw [hlast, hhead]) x
    (by rw [hhead, hlast]; simp only [min_le_iff]; exact Or.inl hx1)
    (by rw [hhead, hlast]; simp only [le_max_iff]; exact Or.inr hx2)
  simpa [hhead] using hres

/-- No isolated cell in any row of a 4-stable set. -/
private lemma no_isolated_in_row {S : Finset (ℤ × ℤ)} (hStab : IsStable S)
    {x y : ℤ} (hxy : (x, y) ∈ S) : (x - 1, y) ∈ S ∨ (x + 1, y) ∈ S := by
  classical
  by_contra h
  push_neg at h
  rcases h with ⟨hL_not, hR_not⟩
  set fL : Finset (ℤ × ℤ) := {(-1, 1), (-1, -1)}
  set fM : Finset (ℤ × ℤ) := {(0, 1), (0, -1)}
  set fR : Finset (ℤ × ℤ) := {(1, 1), (1, -1)}
  let cL := (fL.filter fun d => (x + d.1, y + d.2) ∈ S).card
  let cM := (fM.filter fun d => (x + d.1, y + d.2) ∈ S).card
  let cR := (fR.filter fun d => (x + d.1, y + d.2) ∈ S).card
  have hdeg : 4 ≤ deg S (x, y) := hStab.1 (x, y) hxy
  have hsum : deg S (x, y) = cL + cM + cR := by
    rw [deg_eq_filter_eightDirs]
    have hsplit : eightDirs.filter (fun d => (x + d.1, y + d.2) ∈ S) =
        fL.filter (fun d => (x + d.1, y + d.2) ∈ S) ∪
        fM.filter (fun d => (x + d.1, y + d.2) ∈ S) ∪
        fR.filter (fun d => (x + d.1, y + d.2) ∈ S) := by
      ext d
      simp only [𝒻               , 𝒜                , eightDirs, fL, fM, fR,
        𝒢                , 𝒞                   ]
      constructor
      · rintro ⟨hd, hm⟩
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simpa using hm) hR_not
        · exact absurd (by simpa [sub_eq_add_neg] using hm) hL_not
        · exact Or.inl (Or.inr ⟨Or.inl rfl, hm⟩)
        · exact Or.inl (Or.inr ⟨Or.inr rfl, hm⟩)
        · exact Or.inr ⟨Or.inl rfl, hm⟩
        · exact Or.inl (Or.inl ⟨Or.inr rfl, hm⟩)
        · exact Or.inr ⟨Or.inr rfl, hm⟩
        · exact Or.inl (Or.inl ⟨Or.inl rfl, hm⟩)
      · rintro ((⟨hd, hm⟩ | ⟨hd, hm⟩) | ⟨hd, hm⟩)
        · rcases hd with rfl | rfl <;> exact ⟨by simp, hm⟩
        · rcases hd with rfl | rfl <;> exact ⟨by simp, hm⟩
        · rcases hd with rfl | rfl <;> exact ⟨by simp, hm⟩
    rw [hsplit, 𝒬                            , 𝒬                            ]
    · simp only [𝓃                   , 𝒜                , fL, fM, 𝒢                ,
        𝒞                   ]
      rintro d ⟨rfl | rfl, _⟩ ⟨h1 | h1, _⟩ <;> simp at h1
    · simp only [𝓃                   , 𝒻               , 𝒜                , fL, fM, fR,
        𝒢                , 𝒞                   ]
      rintro d (⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩) ⟨h1 | h1, _⟩ <;> simp at h1
  -- (x - 1, y) ∉ S sees (x, y) plus cL + cM neighbors!
  have hLM : cL + cM ≤ 2 := by
    have hdegL : deg S (x - 1, y) ≤ 3 := hStab.2 (x - 1, y) hL_not
    rw [deg_eq_filter_eightDirs] at hdegL
    let img := ((fL ∪ fM).filter fun d => (x + d.1, y + d.2) ∈ S).image
      (fun d : ℤ × ℤ => (d.1 + 1, d.2))
    have hsub : insert (1, 0) img ⊆ eightDirs.filter (fun d => (x - 1 + d.1, y + d.2) ∈ S) := by
      intro e he
      simp only [𝒢                , img, 𝒴               , 𝒜                , 𝒻               ] at he
      rw [𝒜                ]
      rcases he with rfl | ⟨d, ⟨hd, hm⟩, rfl⟩
      · refine ⟨by decide, ?_⟩; simpa using hxy
      · simp only [fL, fM, 𝒢                , 𝒞                   ] at hd
        rcases hd with (rfl | rfl) | (rfl | rfl)
        · refine ⟨by decide, ?_⟩; convert hm using 2 <;> ring
        · refine ⟨by decide, ?_⟩; convert hm using 2 <;> ring
        · refine ⟨by decide, ?_⟩; convert hm using 2 <;> ring
        · refine ⟨by decide, ?_⟩; convert hm using 2 <;> ring
    have hnot10 : (1, 0) ∉ img := by
      simp only [img, 𝒴               , 𝒜                , 𝒻               , fL, fM,
        𝒢                , 𝒞                   , Prod.mk.injEq]
      rintro ⟨d, ⟨(rfl | rfl) | (rfl | rfl), _⟩, _, h2⟩ <;> omega
    have hinj : img.card = ((fL ∪ fM).filter fun d => (x + d.1, y + d.2) ∈ S).card := by
      refine 𝓙                              _ fun a b hab => ?_
      simp only [Prod.mk.injEq] at hab; ext <;> omega
    have hcard_un : ((fL ∪ fM).filter fun d => (x + d.1, y + d.2) ∈ S).card = cL + cM := by
      rw [𝓺                  , 𝒬                            ]
      simp only [𝓃                   , 𝒜                , fL, fM, 𝒢                , 𝒞                   ]
      rintro d ⟨rfl | rfl, _⟩ ⟨h1 | h1, _⟩ <;> simp at h1
    have hle := le_trans (𝒸                   hsub) hdegL
    rw [𝒰                            hnot10, hinj, hcard_un] at hle
    omega
  -- Symmetrically, (x + 1, y) ∉ S sees (x, y) plus cR + cM neighbors!
  have hRM : cR + cM ≤ 2 := by
    have hdegR : deg S (x + 1, y) ≤ 3 := hStab.2 (x + 1, y) hR_not
    rw [deg_eq_filter_eightDirs] at hdegR
    let img := ((fR ∪ fM).filter fun d => (x + d.1, y + d.2) ∈ S).image
      (fun d : ℤ × ℤ => (d.1 - 1, d.2))
    have hsub : insert (-1, 0) img ⊆ eightDirs.filter (fun d => (x + 1 + d.1, y + d.2) ∈ S) := by
      intro e he
      simp only [𝒢                , img, 𝒴               , 𝒜                , 𝒻               ] at he
      rw [𝒜                ]
      rcases he with rfl | ⟨d, ⟨hd, hm⟩, rfl⟩
      · refine ⟨by decide, ?_⟩; simpa using hxy
      · simp only [fR, fM, 𝒢                , 𝒞                   ] at hd
        rcases hd with (rfl | rfl) | (rfl | rfl)
        · refine ⟨by decide, ?_⟩
          have h1 : x + 1 + (1 - 1) = x + 1 := by ring
          simpa [h1] using hm
        · refine ⟨by decide, ?_⟩
          have h1 : x + 1 + (1 - 1) = x + 1 := by ring
          simpa [h1] using hm
        · refine ⟨by decide, ?_⟩
          have h1 : x + 1 + (0 - 1) = x + 0 := by ring
          simpa [h1] using hm
        · refine ⟨by decide, ?_⟩
          have h1 : x + 1 + (0 - 1) = x + 0 := by ring
          simpa [h1] using hm
    have hnot : (-1, 0) ∉ img := by
      simp only [img, 𝒴               , 𝒜                , 𝒻               , fR, fM,
        𝒢                , 𝒞                   , Prod.mk.injEq]
      rintro ⟨d, ⟨(rfl | rfl) | (rfl | rfl), _⟩, _, h2⟩ <;> omega
    have hinj : img.card = ((fR ∪ fM).filter fun d => (x + d.1, y + d.2) ∈ S).card := by
      refine 𝓙                              _ fun a b hab => ?_
      simp only [Prod.mk.injEq] at hab; ext <;> omega
    have hcard_un : ((fR ∪ fM).filter fun d => (x + d.1, y + d.2) ∈ S).card = cR + cM := by
      rw [𝓺                  , 𝒬                            ]
      simp only [𝓃                   , 𝒜                , fR, fM, 𝒢                , 𝒞                   ]
      rintro d ⟨rfl | rfl, _⟩ ⟨h1 | h1, _⟩ <;> simp at h1
    have hle := le_trans (𝒸                   hsub) hdegR
    rw [𝒰                            hnot, hinj, hcard_un] at hle
    omega
  have hcL_le : cL ≤ 2 := le_trans (𝓘                     _ _) (by decide)
  have hcR_le : cR ≤ 2 := le_trans (𝓘                     _ _) (by decide)
  have hcM0 : cM = 0 := by omega
  have hcL2 : cL = 2 := by omega
  have hcR2 : cR = 2 := by omega
  have hfL_all : ∀ d ∈ fL, (x + d.1, y + d.2) ∈ S := by
    have hfL2 : fL.card = 2 := by decide
    have heq : fL.filter (fun d => (x + d.1, y + d.2) ∈ S) = fL :=
      𝓅                              (𝓚                    _ _) (by omega)
    intro d hd; rw [← heq] at hd; exact (𝒜.mp                 hd).2
  have hfR_all : ∀ d ∈ fR, (x + d.1, y + d.2) ∈ S := by
    have hfR2 : fR.card = 2 := by decide
    have heq : fR.filter (fun d => (x + d.1, y + d.2) ∈ S) = fR :=
      𝓅                              (𝓚                    _ _) (by omega)
    intro d hd; rw [← heq] at hd; exact (𝒜.mp                 hd).2
  have hfM_none : ∀ d ∈ fM, (x + d.1, y + d.2) ∉ S := by
    have hemp : fM.filter (fun d => (x + d.1, y + d.2) ∈ S) = ∅ := 𝔤.mp                   hcM0
    intro d hd hm
    have : d ∈ fM.filter (fun d => (x + d.1, y + d.2) ∈ S) := 𝒜.mpr                 ⟨hd, hm⟩
    rw [hemp] at this; exact 𝓨                   _ this
  have h11 : (x + 1, y + 1) ∈ S := hfR_all (1, 1) (by decide)
  have h1m1 : (x + 1, y - 1) ∈ S := by simpa [sub_eq_add_neg] using hfR_all (1, -1) (by decide)
  have hm11 : (x - 1, y + 1) ∈ S := by simpa [sub_eq_add_neg] using hfL_all (-1, 1) (by decide)
  have h01 : (x, y + 1) ∉ S := by simpa using hfM_none (0, 1) (by decide)
  -- (x, y + 1) ∉ S has 3 neighbors (x-1, y+1), (x+1, y+1), (x, y) in S, so (x, y+2) and (x+1, y+2) ∉ S!
  have hdeg01 : deg S (x, y + 1) ≤ 3 := hStab.2 (x, y + 1) h01
  have h02 : (x, y + 2) ∉ S := by
    have := notMem_of_three_present hdeg01 {(-1, 0), (1, 0), (0, -1)} (by decide) (by decide)
      (fun d hd => by
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl
        · simpa [sub_eq_add_neg] using hm11
        · simpa using h11
        · have h1 : y + 1 + -1 = y := by ring
          simpa [h1] using hxy)
      (d := (0, 1)) (by decide) (by decide)
    have h1 : y + 1 + 1 = y + 2 := by ring
    simpa [h1] using this
  have h12 : (x + 1, y + 2) ∉ S := by
    have := notMem_of_three_present hdeg01 {(-1, 0), (1, 0), (0, -1)} (by decide) (by decide)
      (fun d hd => by
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl
        · simpa [sub_eq_add_neg] using hm11
        · simpa using h11
        · have h1 : y + 1 + -1 = y := by ring
          simpa [h1] using hxy)
      (d := (1, 1)) (by decide) (by decide)
    have h1 : y + 1 + 1 = y + 2 := by ring
    simpa [h1] using this
  -- Now (x + 1, y + 1) ∈ S has 4 missing neighbors: (-1, 0), (0, -1), (-1, 1), (0, 1),
  -- so (1, 0) and (1, -1) must be in S!
  have hdeg11 : 4 ≤ deg S (x + 1, y + 1) := hStab.1 (x + 1, y + 1) h11
  have hFmiss : ∀ d ∈ ({(-1, 0), (0, -1), (-1, 1), (0, 1)} : Finset (ℤ × ℤ)),
      (x + 1 + d.1, y + 1 + d.2) ∉ S := by
    intro d hd
    simp only [𝒢                , 𝒞                   ] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simpa using h01
    · simpa using hR_not
    · have : x + 1 + -1 = x := by ring
      have : y + 1 + 1 = y + 2 := by ring
      simpa [*] using h02
    · have : y + 1 + 1 = y + 2 := by ring
      simpa [*] using h12
  have h21 : (x + 2, y + 1) ∈ S := by
    have := mem_of_four_missing hdeg11 {(-1, 0), (0, -1), (-1, 1), (0, 1)}
      (by decide) (by decide) hFmiss (d := (1, 0)) (by decide) (by decide)
    have h1 : x + 1 + 1 = x + 2 := by ring
    simpa [h1] using this
  have h20 : (x + 2, y) ∈ S := by
    have := mem_of_four_missing hdeg11 {(-1, 0), (0, -1), (-1, 1), (0, 1)}
      (by decide) (by decide) hFmiss (d := (1, -1)) (by decide) (by decide)
    have h1 : x + 1 + 1 = x + 2 := by ring
    have h2 : y + 1 + -1 = y := by ring
    simpa [h1, h2] using this
  -- Now (x + 1, y) ∉ S has 4 neighbors in S: (-1, 0), (0, 1), (1, 1), (1, 0) -> contradiction!
  refine not_four_present (hStab.2 (x + 1, y) hR_not)
    {(-1, 0), (0, 1), (1, 1), (1, 0)} (by decide) (by decide) ?_
  intro d hd
  simp only [𝒢                , 𝒞                   ] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simpa using hxy
  · simpa using h11
  · have h1 : x + 1 + 1 = x + 2 := by ring
    simpa [h1] using h21
  · have h1 : x + 1 + 1 = x + 2 := by ring
    simpa [h1] using h20

/-- Every 8-connected 4-stable set equals its octagonal hull and is 4-connected
(adjacent rows overlap in at least one column). -/
private lemma int_mono_of_step (g : ℤ → ℤ) {y₁ y₂ : ℤ} (hle : y₁ ≤ y₂)
    (hstep : ∀ t, y₁ ≤ t → t < y₂ → g t ≤ g (t + 1)) : g y₁ ≤ g y₂ := by
  have hk : ∃ k : ℕ, y₂ = y₁ + k := ⟨(y₂ - y₁).toNat, by omega⟩
  obtain ⟨k, rfl⟩ := hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) (fun t ht1 ht2 => hstep t ht1 (by omega))
    have hs := hstep (y₁ + k) (by omega) (by omega)
    have heq : y₁ + (k : ℤ) + 1 = y₁ + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hs
    omega

private lemma int_const_of_step (g : ℤ → ℤ) {y₁ y₂ : ℤ} (hle : y₁ ≤ y₂)
    (hstep : ∀ t, y₁ ≤ t → t < y₂ → g (t + 1) = g t) : g y₂ = g y₁ := by
  have h1 := int_mono_of_step g hle (fun t ht1 ht2 => by rw [hstep t ht1 ht2])
  have h2 := int_mono_of_step (fun t => -g t) hle (fun t ht1 ht2 => by simp [hstep t ht1 ht2])
  omega

/-- Every 8-connected 4-stable set equals its octagonal hull and is 4-connected
(adjacent rows overlap in at least one column). -/
private lemma stable_polyplet_eq_octHull {S : Finset (ℤ × ℤ)} (hPoly : IsPolyplet S)
    (hStab : IsStable S) (hS : S.Nonempty) :
    S = octHull S hS ∧
    (∀ y, S.inf' hS Prod.snd ≤ y → y < S.sup' hS Prod.snd →
      ∃ x, (x, y) ∈ S ∧ (x, y + 1) ∈ S) := by
  set ymin := S.inf' hS Prod.snd
  set ymax := S.sup' hS Prod.snd
  set xmin := S.inf' hS Prod.fst
  set xmax := S.sup' hS Prod.fst
  set umin := S.inf' hS fun v => v.1 - v.2
  set umax := S.sup' hS fun v => v.1 - v.2
  set vmin := S.inf' hS fun v => v.1 + v.2
  set vmax := S.sup' hS fun v => v.1 + v.2
  have hrow_ne : ∀ y, ymin ≤ y → y ≤ ymax → (S.filter fun v => v.2 = y).Nonempty := by
    intro y hy1 hy2
    obtain ⟨vlo, hvlo, hvlo_eq⟩ := 𝓏                         hS Prod.snd
    obtain ⟨vhi, hvhi, hvhi_eq⟩ := 𝓎                         hS Prod.snd
    obtain ⟨L, hL, _, hhead, hlast⟩ := exists_kingChain_of_polyplet hPoly hvlo hvhi
    have hlen : 0 < L.length := 𝒾                         hL.1
    have h0 : L[0]'hlen = vlo := by rw [← 𝒳                        ]; exact hhead
    have hl : L[L.length - 1]'(by omega) = vhi := by rw [← 𝒷                      ]; exact hlast
    obtain ⟨i, _, _, hi, hyi⟩ := kingChain_intermediate hL Prod.snd
      (fun u v hadj => (kingGraph_adj_iff u v).mp hadj |>.2.2)
      (a := 0) (b := L.length - 1) hlen (by omega) (by omega) y
      (by rw [h0, hl, ← hvlo_eq, ← hvhi_eq]; simp only [min_le_iff]; exact Or.inl hy1)
      (by rw [h0, hl, ← hvlo_eq, ← hvhi_eq]; simp only [le_max_iff]; exact Or.inr hy2)
    exact ⟨L[i]'hi, 𝒜.mpr                 ⟨hL.2.1 _ (𝓁                hi), hyi⟩⟩
  let Lf : ℤ → ℤ := fun y =>
    if h : ymin ≤ y ∧ y ≤ ymax then (S.filter fun v => v.2 = y).inf' (hrow_ne y h.1 h.2) Prod.fst else 0
  let Rf : ℤ → ℤ := fun y =>
    if h : ymin ≤ y ∧ y ≤ ymax then (S.filter fun v => v.2 = y).sup' (hrow_ne y h.1 h.2) Prod.fst else 0
  have hL_mem : ∀ y, ymin ≤ y → y ≤ ymax → (Lf y, y) ∈ S := by
    intro y h1 h2
    have hdef : Lf y = (S.filter fun v => v.2 = y).inf' (hrow_ne y h1 h2) Prod.fst := dif_pos ⟨h1, h2⟩
    rw [hdef]
    obtain ⟨v, hv, heq⟩ := 𝓏                         (hrow_ne y h1 h2) Prod.fst
    simp only [𝒜                ] at hv
    have : ((S.filter fun v => v.2 = y).inf' (hrow_ne y h1 h2) Prod.fst, y) = v :=
      Prod.ext heq hv.2.symm
    rw [this]; exact hv.1
  have hR_mem : ∀ y, ymin ≤ y → y ≤ ymax → (Rf y, y) ∈ S := by
    intro y h1 h2
    have hdef : Rf y = (S.filter fun v => v.2 = y).sup' (hrow_ne y h1 h2) Prod.fst := dif_pos ⟨h1, h2⟩
    rw [hdef]
    obtain ⟨v, hv, heq⟩ := 𝓎                         (hrow_ne y h1 h2) Prod.fst
    simp only [𝒜                ] at hv
    have : ((S.filter fun v => v.2 = y).sup' (hrow_ne y h1 h2) Prod.fst, y) = v :=
      Prod.ext heq hv.2.symm
    rw [this]; exact hv.1
  have hmem_iff : ∀ x y, ymin ≤ y → y ≤ ymax → ((x, y) ∈ S ↔ Lf y ≤ x ∧ x ≤ Rf y) := by
    intro x y h1 h2
    have hLdef : Lf y = (S.filter fun v => v.2 = y).inf' (hrow_ne y h1 h2) Prod.fst := dif_pos ⟨h1, h2⟩
    have hRdef : Rf y = (S.filter fun v => v.2 = y).sup' (hrow_ne y h1 h2) Prod.fst := dif_pos ⟨h1, h2⟩
    constructor
    · intro hxy
      have hf : (x, y) ∈ S.filter (fun v => v.2 = y) := 𝒜.mpr                 ⟨hxy, rfl⟩
      rw [hLdef, hRdef]
      exact ⟨𝒪              Prod.fst hf, 𝒩              Prod.fst hf⟩
    · rintro ⟨hx1, hx2⟩
      exact horiz_convex hPoly hStab (Lf y) (Rf y) x y (hL_mem y h1 h2) (hR_mem y h1 h2) hx1 hx2
  have hL_lt_R : ∀ y, ymin ≤ y → y ≤ ymax → Lf y < Rf y := by
    intro y h1 h2
    have hLxy := hL_mem y h1 h2
    have hle : Lf y ≤ Rf y := ((hmem_iff _ y h1 h2).mp hLxy).2
    rcases no_isolated_in_row hStab hLxy with hm | hp
    · have := ((hmem_iff _ y h1 h2).mp hm).1; omega
    · have := ((hmem_iff _ y h1 h2).mp hp).2; omega
  have hrows_touch : ∀ y, ymin ≤ y → y < ymax →
      Lf y - 1 ≤ Rf (y + 1) ∧ Lf (y + 1) - 1 ≤ Rf y := by
    intro y h1 h2
    obtain ⟨L, hL, _, hhead, hlast⟩ := exists_kingChain_of_polyplet hPoly
      (hL_mem y h1 (by omega)) (hL_mem (y + 1) (by omega) (by omega))
    have hlen : 0 < L.length := 𝒾                         hL.1
    have hex : ∃ i, ∃ hi : i < L.length, y < (L[i]'hi).2 := by
      refine ⟨L.length - 1, by omega, ?_⟩
      rw [← 𝒷                       hL.1, hlast]; dsimp; omega
    classical
    let i := 𝔈        hex
    obtain ⟨hi, hiy⟩ := 𝓲             hex
    have hipos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have : L[i]'hi = L.head hL.1 := by simp [hi0, 𝒳                        ]
      rw [this, hhead] at hiy; dsimp at hiy; omega
    have hprev_le : (L[i - 1]'(by omega)).2 ≤ y := by
      by_contra hgt; push_neg at hgt
      exact 𝓶            hex (m := i - 1) (by omega) ⟨by omega, hgt⟩
    have hadj := hL.2.2 (i - 1) (by omega)
    have hstep := (kingGraph_adj_iff _ _).mp hadj
    have hIdx : L[i - 1 + 1]'(by omega) = L[i]'hi := by congr 1; omega
    rw [hIdx] at hstep
    set v1 := L[i - 1]'(by omega)
    set v2 := L[i]'hi
    have hxstep := abs_le.mp hstep.2.1
    have hystep := abs_le.mp hstep.2.2
    have hpy : v1.2 = y := by omega
    have hiy' : v2.2 = y + 1 := by omega
    have hm1 : (v1.1, y) ∈ S := by
      have : (v1.1, y) = v1 := Prod.ext rfl hpy.symm
      rw [this]; exact hL.2.1 _ (𝓁                _)
    have hm2 : (v2.1, y + 1) ∈ S := by
      have : (v2.1, y + 1) = v2 := Prod.ext rfl hiy'.symm
      rw [this]; exact hL.2.1 _ (𝓁                _)
    have hb1 := (hmem_iff _ y h1 (by omega)).mp hm1
    have hb2 := (hmem_iff _ (y + 1) (by omega) (by omega)).mp hm2
    omega
  have hL_step_down : ∀ y, ymin ≤ y → y < ymax → Lf y - 1 ≤ Lf (y + 1) := by
    intro y h1 h2
    by_contra hlt; push_neg at hlt
    set x0 := Lf y - 1
    have hx0_not : (x0, y) ∉ S := fun hm => by have := ((hmem_iff x0 y h1 (by omega)).mp hm).1; omega
    have hx0p_in : (x0 + 1, y) ∈ S := by
      have h' : x0 + 1 = Lf y := by omega
      rw [h']; exact hL_mem y h1 (by omega)
    have htouch := (hrows_touch y h1 h2).1
    by_cases hRge : x0 + 1 ≤ Rf (y + 1)
    · refine not_four_present (hStab.2 (x0, y) hx0_not)
        {(-1, 1), (0, 1), (1, 1), (1, 0)} (by decide) (by decide) ?_
      intro d hd
      simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · simpa using hx0p_in
    · have hReq : Rf (y + 1) = x0 := by omega
      have hhit3 : ∀ d ∈ ({(-1, 1), (0, 1), (1, 0)} : Finset (ℤ × ℤ)), (x0 + d.1, y + d.2) ∈ S := by
        intro d hd
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl
        · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
        · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
        · simpa using hx0p_in
      have hm0m : (x0, y - 1) ∉ S := by
        simpa [sub_eq_add_neg] using notMem_of_three_present (hStab.2 (x0, y) hx0_not)
          {(-1, 1), (0, 1), (1, 0)} (by decide) (by decide) hhit3 (d := (0, -1)) (by decide) (by decide)
      have hm1m : (x0 + 1, y - 1) ∉ S := by
        simpa [sub_eq_add_neg] using notMem_of_three_present (hStab.2 (x0, y) hx0_not)
          {(-1, 1), (0, 1), (1, 0)} (by decide) (by decide) hhit3 (d := (1, -1)) (by decide) (by decide)
      have hmiss5 : ∀ d ∈ ({(-1, 0), (0, 1), (1, 1), (-1, -1), (0, -1)} : Finset (ℤ × ℤ)),
          (x0 + 1 + d.1, y + d.2) ∉ S := by
        intro d hd
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · simpa using hx0_not
        · intro hm; have := ((hmem_iff _ (y + 1) (by omega) (by omega)).mp hm).2; omega
        · intro hm; have := ((hmem_iff _ (y + 1) (by omega) (by omega)).mp hm).2; omega
        · have h1' : x0 + 1 + -1 = x0 := by ring
          have h2' : y + -1 = y - 1 := by ring
          simpa [h1', h2'] using hm0m
        · have h2' : y + -1 = y - 1 := by ring
          simpa [h2'] using hm1m
      have hdeg := hStab.1 (x0 + 1, y) hx0p_in
      rw [deg_eq_filter_eightDirs] at hdeg
      dsimp only at hdeg
      have hsub : eightDirs.filter (fun d => (x0 + 1 + d.1, y + d.2) ∈ S) ⊆
          eightDirs \ {(-1, 0), (0, 1), (1, 1), (-1, -1), (0, -1)} := by
        intro d hd; simp only [𝒜                , 𝒶               ] at hd ⊢
        exact ⟨hd.1, fun hF => hmiss5 d hF hd.2⟩
      have h3 : (eightDirs \ {(-1, 0), (0, 1), (1, 1), (-1, -1), (0, -1)}).card = 3 := by decide
      have := 𝒸                   hsub; omega
  have hL_step_up : ∀ y, ymin ≤ y → y < ymax → Lf (y + 1) - 1 ≤ Lf y := by
    intro y h1 h2
    by_contra hlt; push_neg at hlt
    set x0 := Lf (y + 1) - 1
    have hx0_not : (x0, y + 1) ∉ S := fun hm => by
      have := ((hmem_iff x0 (y + 1) (by omega) (by omega)).mp hm).1; omega
    have hx0p_in : (x0 + 1, y + 1) ∈ S := by
      have h' : x0 + 1 = Lf (y + 1) := by omega
      rw [h']; exact hL_mem (y + 1) (by omega) (by omega)
    have htouch := (hrows_touch y h1 h2).2
    have hy1m : y + 1 + -1 = y := by ring
    by_cases hRge : x0 + 1 ≤ Rf y
    · refine not_four_present (hStab.2 (x0, y + 1) hx0_not)
        {(-1, -1), (0, -1), (1, -1), (1, 0)} (by decide) (by decide) ?_
      intro d hd
      simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · simpa using hx0p_in
    · have hReq : Rf y = x0 := by omega
      have hhit3 : ∀ d ∈ ({(-1, -1), (0, -1), (1, 0)} : Finset (ℤ × ℤ)),
          (x0 + d.1, y + 1 + d.2) ∈ S := by
        intro d hd
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl
        · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
        · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
        · simpa using hx0p_in
      have hy2 : y + 1 + 1 = y + 2 := by ring
      have hm0p : (x0, y + 2) ∉ S := by
        simpa [hy2] using notMem_of_three_present (hStab.2 (x0, y + 1) hx0_not)
          {(-1, -1), (0, -1), (1, 0)} (by decide) (by decide) hhit3 (d := (0, 1)) (by decide) (by decide)
      have hm1p : (x0 + 1, y + 2) ∉ S := by
        simpa [hy2] using notMem_of_three_present (hStab.2 (x0, y + 1) hx0_not)
          {(-1, -1), (0, -1), (1, 0)} (by decide) (by decide) hhit3 (d := (1, 1)) (by decide) (by decide)
      have hmiss5 : ∀ d ∈ ({(-1, 0), (0, -1), (1, -1), (-1, 1), (0, 1)} : Finset (ℤ × ℤ)),
          (x0 + 1 + d.1, y + 1 + d.2) ∉ S := by
        intro d hd
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · simpa using hx0_not
        · rw [hy1m]; intro hm; have := ((hmem_iff _ y h1 (by omega)).mp hm).2; omega
        · rw [hy1m]; intro hm; have := ((hmem_iff _ y h1 (by omega)).mp hm).2; omega
        · have hx1 : x0 + 1 + -1 = x0 := by ring
          simpa [hx1, hy2] using hm0p
        · simpa [hy2] using hm1p
      have hdeg := hStab.1 (x0 + 1, y + 1) hx0p_in
      rw [deg_eq_filter_eightDirs] at hdeg
      dsimp only at hdeg
      have hsub : eightDirs.filter (fun d => (x0 + 1 + d.1, y + 1 + d.2) ∈ S) ⊆
          eightDirs \ {(-1, 0), (0, -1), (1, -1), (-1, 1), (0, 1)} := by
        intro d hd; simp only [𝒜                , 𝒶               ] at hd ⊢
        exact ⟨hd.1, fun hF => hmiss5 d hF hd.2⟩
      have h3 : (eightDirs \ {(-1, 0), (0, -1), (1, -1), (-1, 1), (0, 1)}).card = 3 := by decide
      have := 𝒸                   hsub; omega
  have hR_step_up : ∀ y, ymin ≤ y → y < ymax → Rf (y + 1) ≤ Rf y + 1 := by
    intro y h1 h2
    by_contra hgt; push_neg at hgt
    set x0 := Rf y + 1
    have hx0_not : (x0, y) ∉ S := fun hm => by have := ((hmem_iff x0 y h1 (by omega)).mp hm).2; omega
    have hx0m_in : (x0 - 1, y) ∈ S := by
      have h' : x0 - 1 = Rf y := by omega
      rw [h']; exact hR_mem y h1 (by omega)
    have htouch := (hrows_touch y h1 h2).2
    by_cases hLle : Lf (y + 1) ≤ x0 - 1
    · refine not_four_present (hStab.2 (x0, y) hx0_not)
        {(-1, 1), (0, 1), (1, 1), (-1, 0)} (by decide) (by decide) ?_
      intro d hd
      simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · simpa [sub_eq_add_neg] using hx0m_in
    · have hLeq : Lf (y + 1) = x0 := by omega
      have hhit3 : ∀ d ∈ ({(0, 1), (1, 1), (-1, 0)} : Finset (ℤ × ℤ)), (x0 + d.1, y + d.2) ∈ S := by
        intro d hd
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl
        · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
        · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
        · simpa [sub_eq_add_neg] using hx0m_in
      have hm0m : (x0, y - 1) ∉ S := by
        simpa [sub_eq_add_neg] using notMem_of_three_present (hStab.2 (x0, y) hx0_not)
          {(0, 1), (1, 1), (-1, 0)} (by decide) (by decide) hhit3 (d := (0, -1)) (by decide) (by decide)
      have hm1m : (x0 - 1, y - 1) ∉ S := by
        simpa [sub_eq_add_neg] using notMem_of_three_present (hStab.2 (x0, y) hx0_not)
          {(0, 1), (1, 1), (-1, 0)} (by decide) (by decide) hhit3 (d := (-1, -1)) (by decide) (by decide)
      have hmiss5 : ∀ d ∈ ({(1, 0), (0, 1), (-1, 1), (1, -1), (0, -1)} : Finset (ℤ × ℤ)),
          (x0 - 1 + d.1, y + d.2) ∉ S := by
        intro d hd
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · simpa using hx0_not
        · intro hm; have := ((hmem_iff _ (y + 1) (by omega) (by omega)).mp hm).1; omega
        · intro hm; have := ((hmem_iff _ (y + 1) (by omega) (by omega)).mp hm).1; omega
        · have hx1 : x0 - 1 + 1 = x0 := by ring
          have hy1 : y + -1 = y - 1 := by ring
          simpa [hx1, hy1] using hm0m
        · have hy1 : y + -1 = y - 1 := by ring
          simpa [hy1] using hm1m
      have hdeg := hStab.1 (x0 - 1, y) hx0m_in
      rw [deg_eq_filter_eightDirs] at hdeg
      dsimp only at hdeg
      have hsub : eightDirs.filter (fun d => (x0 - 1 + d.1, y + d.2) ∈ S) ⊆
          eightDirs \ {(1, 0), (0, 1), (-1, 1), (1, -1), (0, -1)} := by
        intro d hd; simp only [𝒜                , 𝒶               ] at hd ⊢
        exact ⟨hd.1, fun hF => hmiss5 d hF hd.2⟩
      have h3 : (eightDirs \ {(1, 0), (0, 1), (-1, 1), (1, -1), (0, -1)}).card = 3 := by decide
      have := 𝒸                   hsub; omega
  have hR_step_down : ∀ y, ymin ≤ y → y < ymax → Rf y ≤ Rf (y + 1) + 1 := by
    intro y h1 h2
    by_contra hgt; push_neg at hgt
    set x0 := Rf (y + 1) + 1
    have hx0_not : (x0, y + 1) ∉ S := fun hm => by
      have := ((hmem_iff x0 (y + 1) (by omega) (by omega)).mp hm).2; omega
    have hx0m_in : (x0 - 1, y + 1) ∈ S := by
      have h' : x0 - 1 = Rf (y + 1) := by omega
      rw [h']; exact hR_mem (y + 1) (by omega) (by omega)
    have htouch := (hrows_touch y h1 h2).1
    have hy1m : y + 1 + -1 = y := by ring
    by_cases hLle : Lf y ≤ x0 - 1
    · refine not_four_present (hStab.2 (x0, y + 1) hx0_not)
        {(-1, -1), (0, -1), (1, -1), (-1, 0)} (by decide) (by decide) ?_
      intro d hd
      simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · simpa [sub_eq_add_neg] using hx0m_in
    · have hLeq : Lf y = x0 := by omega
      have hhit3 : ∀ d ∈ ({(0, -1), (1, -1), (-1, 0)} : Finset (ℤ × ℤ)),
          (x0 + d.1, y + 1 + d.2) ∈ S := by
        intro d hd
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl
        · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
        · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
        · simpa [sub_eq_add_neg] using hx0m_in
      have hy2 : y + 1 + 1 = y + 2 := by ring
      have hm0p : (x0, y + 2) ∉ S := by
        simpa [hy2] using notMem_of_three_present (hStab.2 (x0, y + 1) hx0_not)
          {(0, -1), (1, -1), (-1, 0)} (by decide) (by decide) hhit3 (d := (0, 1)) (by decide) (by decide)
      have hm1p : (x0 - 1, y + 2) ∉ S := by
        simpa [hy2, sub_eq_add_neg] using notMem_of_three_present (hStab.2 (x0, y + 1) hx0_not)
          {(0, -1), (1, -1), (-1, 0)} (by decide) (by decide) hhit3 (d := (-1, 1)) (by decide) (by decide)
      have hmiss5 : ∀ d ∈ ({(1, 0), (0, -1), (-1, -1), (1, 1), (0, 1)} : Finset (ℤ × ℤ)),
          (x0 - 1 + d.1, y + 1 + d.2) ∉ S := by
        intro d hd
        simp only [𝒢                , 𝒞                   ] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · simpa using hx0_not
        · rw [hy1m]; intro hm; have := ((hmem_iff _ y h1 (by omega)).mp hm).1; omega
        · rw [hy1m]; intro hm; have := ((hmem_iff _ y h1 (by omega)).mp hm).1; omega
        · have hx1 : x0 - 1 + 1 = x0 := by ring
          simpa [hx1, hy2] using hm0p
        · simpa [hy2] using hm1p
      have hdeg := hStab.1 (x0 - 1, y + 1) hx0m_in
      rw [deg_eq_filter_eightDirs] at hdeg
      dsimp only at hdeg
      have hsub : eightDirs.filter (fun d => (x0 - 1 + d.1, y + 1 + d.2) ∈ S) ⊆
          eightDirs \ {(1, 0), (0, -1), (-1, -1), (1, 1), (0, 1)} := by
        intro d hd; simp only [𝒜                , 𝒶               ] at hd ⊢
        exact ⟨hd.1, fun hF => hmiss5 d hF hd.2⟩
      have h3 : (eightDirs \ {(1, 0), (0, -1), (-1, -1), (1, 1), (0, 1)}).card = 3 := by decide
      have := 𝒸                   hsub; omega
  have hL_conv : ∀ y, ymin ≤ y → y + 2 ≤ ymax → Lf (y + 1) - Lf y ≤ Lf (y + 2) - Lf (y + 1) := by
    intro y h1 h2
    have hs1 := hL_step_down y h1 (by omega)
    have hs2 := hL_step_up y h1 (by omega)
    have hs3 : Lf (y + 1) - 1 ≤ Lf (y + 2) := by
      have := hL_step_down (y + 1) (by omega) (by omega)
      rwa [show y + 1 + 1 = y + 2 from by ring] at this
    have hs4 : Lf (y + 2) - 1 ≤ Lf (y + 1) := by
      have := hL_step_up (y + 1) (by omega) (by omega)
      rwa [show y + 1 + 1 = y + 2 from by ring] at this
    have hlt0 := hL_lt_R y h1 (by omega)
    have hlt1 := hL_lt_R (y + 1) (by omega) (by omega)
    have hlt2 := hL_lt_R (y + 2) (by omega) h2
    have hy1m : y + 1 + -1 = y := by ring
    have hy2 : y + 1 + 1 = y + 2 := by ring
    by_contra hgt; push_neg at hgt
    set l0 := Lf y; set l1 := Lf (y + 1); set l2 := Lf (y + 2)
    have hcases : (l1 = l0 + 1 ∧ l2 = l0 + 1) ∨ (l1 = l0 ∧ l2 = l0 - 1) ∨ (l1 = l0 + 1 ∧ l2 = l0) := by
      omega
    rcases hcases with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · have hnot : (l0, y + 1) ∉ S := fun hm => by
        have := ((hmem_iff l0 (y + 1) (by omega) (by omega)).mp hm).1; omega
      refine not_four_present (hStab.2 (l0, y + 1) hnot)
        {(0, -1), (1, -1), (1, 0), (1, 1)} (by decide) (by decide) ?_
      intro d hd; simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [add_zero]; exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy2]; exact (hmem_iff _ (y + 2) (by omega) h2).mpr ⟨by omega, by omega⟩
    · have hnot : (l0 - 1, y + 1) ∉ S := fun hm => by
        have := ((hmem_iff (l0 - 1) (y + 1) (by omega) (by omega)).mp hm).1; omega
      refine not_four_present (hStab.2 (l0 - 1, y + 1) hnot)
        {(0, 1), (1, 1), (1, 0), (1, -1)} (by decide) (by decide) ?_
      intro d hd; simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hy2]; exact (hmem_iff _ (y + 2) (by omega) h2).mpr ⟨by omega, by omega⟩
      · rw [hy2]; exact (hmem_iff _ (y + 2) (by omega) h2).mpr ⟨by omega, by omega⟩
      · rw [add_zero]; exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
    · have hnot : (l0, y + 1) ∉ S := fun hm => by
        have := ((hmem_iff l0 (y + 1) (by omega) (by omega)).mp hm).1; omega
      refine not_four_present (hStab.2 (l0, y + 1) hnot)
        {(0, -1), (1, -1), (1, 0), (0, 1)} (by decide) (by decide) ?_
      intro d hd; simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [add_zero]; exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy2]; exact (hmem_iff _ (y + 2) (by omega) h2).mpr ⟨by omega, by omega⟩
  have hR_conc : ∀ y, ymin ≤ y → y + 2 ≤ ymax → Rf (y + 2) - Rf (y + 1) ≤ Rf (y + 1) - Rf y := by
    intro y h1 h2
    have hs1 := hR_step_up y h1 (by omega)
    have hs2 := hR_step_down y h1 (by omega)
    have hs3 : Rf (y + 2) ≤ Rf (y + 1) + 1 := by
      have := hR_step_up (y + 1) (by omega) (by omega)
      rwa [show y + 1 + 1 = y + 2 from by ring] at this
    have hs4 : Rf (y + 1) ≤ Rf (y + 2) + 1 := by
      have := hR_step_down (y + 1) (by omega) (by omega)
      rwa [show y + 1 + 1 = y + 2 from by ring] at this
    have hlt0 := hL_lt_R y h1 (by omega)
    have hlt1 := hL_lt_R (y + 1) (by omega) (by omega)
    have hlt2 := hL_lt_R (y + 2) (by omega) h2
    have hy1m : y + 1 + -1 = y := by ring
    have hy2 : y + 1 + 1 = y + 2 := by ring
    by_contra hgt; push_neg at hgt
    set r0 := Rf y; set r1 := Rf (y + 1); set r2 := Rf (y + 2)
    have hcases : (r1 = r0 - 1 ∧ r2 = r0 - 1) ∨ (r1 = r0 ∧ r2 = r0 + 1) ∨ (r1 = r0 - 1 ∧ r2 = r0) := by
      omega
    rcases hcases with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · have hnot : (r0, y + 1) ∉ S := fun hm => by
        have := ((hmem_iff r0 (y + 1) (by omega) (by omega)).mp hm).2; omega
      refine not_four_present (hStab.2 (r0, y + 1) hnot)
        {(0, -1), (-1, -1), (-1, 0), (-1, 1)} (by decide) (by decide) ?_
      intro d hd; simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [add_zero]; exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy2]; exact (hmem_iff _ (y + 2) (by omega) h2).mpr ⟨by omega, by omega⟩
    · have hnot : (r0 + 1, y + 1) ∉ S := fun hm => by
        have := ((hmem_iff (r0 + 1) (y + 1) (by omega) (by omega)).mp hm).2; omega
      refine not_four_present (hStab.2 (r0 + 1, y + 1) hnot)
        {(0, 1), (-1, 1), (-1, 0), (-1, -1)} (by decide) (by decide) ?_
      intro d hd; simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hy2]; exact (hmem_iff _ (y + 2) (by omega) h2).mpr ⟨by omega, by omega⟩
      · rw [hy2]; exact (hmem_iff _ (y + 2) (by omega) h2).mpr ⟨by omega, by omega⟩
      · rw [add_zero]; exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
    · have hnot : (r0, y + 1) ∉ S := fun hm => by
        have := ((hmem_iff r0 (y + 1) (by omega) (by omega)).mp hm).2; omega
      refine not_four_present (hStab.2 (r0, y + 1) hnot)
        {(0, -1), (-1, -1), (-1, 0), (0, 1)} (by decide) (by decide) ?_
      intro d hd; simp only [𝒢                , 𝒞                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy1m]; exact (hmem_iff _ y h1 (by omega)).mpr ⟨by omega, by omega⟩
      · rw [add_zero]; exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
      · rw [hy2]; exact (hmem_iff _ (y + 2) (by omega) h2).mpr ⟨by omega, by omega⟩
  have hL_diff_mono : ∀ y₁ y₂, ymin ≤ y₁ → y₂ < ymax → y₁ ≤ y₂ →
      Lf (y₁ + 1) - Lf y₁ ≤ Lf (y₂ + 1) - Lf y₂ := by
    intro y₁ y₂ h1 h2 hle
    exact int_mono_of_step (fun t => Lf (t + 1) - Lf t) hle (fun t ht1 ht2 => by
      have := hL_conv t (by omega) (by omega)
      rwa [show t + 1 + 1 = t + 2 from by ring])
  have hR_diff_anti : ∀ y₁ y₂, ymin ≤ y₁ → y₂ < ymax → y₁ ≤ y₂ →
      Rf (y₂ + 1) - Rf y₂ ≤ Rf (y₁ + 1) - Rf y₁ := by
    intro y₁ y₂ h1 h2 hle
    have := int_mono_of_step (fun t => -(Rf (t + 1) - Rf t)) hle (fun t ht1 ht2 => by
      have h := hR_conc t (by omega) (by omega)
      rw [show t + 1 + 1 = t + 2 from by ring]; omega)
    omega
  constructor
  · apply Finset.Subset.antisymm (subset_octHull S hS)
    intro v hv
    simp only [octHull, 𝒜                , 𝒥                 , 𝒦             ] at hv
    rcases hv with ⟨⟨⟨hvx1, hvx2⟩, ⟨hvy1, hvy2⟩⟩, hvu1, hvu2, hvv1, hvv2⟩
    rw [show v = (v.1, v.2) from rfl, hmem_iff v.1 v.2 hvy1 hvy2]
    constructor
    · by_cases hneg : ∃ t, ymin ≤ t ∧ t < ymax ∧ v.2 ≤ t ∧ Lf (t + 1) - Lf t = -1
      · obtain ⟨t0, ht01, ht02, hv2t0, ht0eq⟩ := hneg
        have hvmin_eq : Lf v.2 + v.2 ≤ vmin := by
          apply 𝓠             ; intro w hw
          have hw1 : ymin ≤ w.2 := 𝒪              Prod.snd hw
          have hw2 : w.2 ≤ ymax := 𝒩              Prod.snd hw
          have hwx : Lf w.2 ≤ w.1 := ((hmem_iff w.1 w.2 hw1 hw2).mp hw).1
          by_cases hcmp : v.2 ≤ w.2
          · have := int_mono_of_step (fun t => Lf t + t) hcmp (fun t ht1 ht2 => by
              have := hL_step_down t (by omega) (by omega); omega)
            omega
          · have := int_const_of_step (fun t => Lf t + t) (show w.2 ≤ v.2 by omega) (fun t ht1 ht2 => by
              have hm := hL_diff_mono t t0 (by omega) ht02 (by omega)
              have hs := hL_step_down t (by omega) (by omega); omega)
            omega
        omega
      · by_cases hpos : ∃ t, ymin ≤ t ∧ t < ymax ∧ t < v.2 ∧ Lf (t + 1) - Lf t = 1
        · obtain ⟨t0, ht01, ht02, ht0v2, ht0eq⟩ := hpos
          have humin_eq : Lf v.2 - v.2 ≤ umin := by
            apply 𝓠             ; intro w hw
            have hw1 : ymin ≤ w.2 := 𝒪              Prod.snd hw
            have hw2 : w.2 ≤ ymax := 𝒩              Prod.snd hw
            have hwx : Lf w.2 ≤ w.1 := ((hmem_iff w.1 w.2 hw1 hw2).mp hw).1
            by_cases hcmp : w.2 ≤ v.2
            · have := int_mono_of_step (fun t => -(Lf t - t)) hcmp (fun t ht1 ht2 => by
                have := hL_step_up t (by omega) (by omega); omega)
              omega
            · have := int_const_of_step (fun t => Lf t - t) (show v.2 ≤ w.2 by omega) (fun t ht1 ht2 => by
                have hm := hL_diff_mono t0 t ht01 (by omega) (by omega)
                have hs := hL_step_up t (by omega) (by omega); omega)
              omega
          omega
        · have hxmin_eq : Lf v.2 ≤ xmin := by
            apply 𝓠             ; intro w hw
            have hw1 : ymin ≤ w.2 := 𝒪              Prod.snd hw
            have hw2 : w.2 ≤ ymax := 𝒩              Prod.snd hw
            have hwx : Lf w.2 ≤ w.1 := ((hmem_iff w.1 w.2 hw1 hw2).mp hw).1
            by_cases hcmp : v.2 ≤ w.2
            · have := int_mono_of_step Lf hcmp (fun t ht1 ht2 => by
                have hs := hL_step_down t (by omega) (by omega)
                by_contra hlt; exact hneg ⟨t, by omega, by omega, ht1, by omega⟩)
              omega
            · have := int_mono_of_step (fun t => -Lf t) (show w.2 ≤ v.2 by omega) (fun t ht1 ht2 => by
                have hs := hL_step_up t (by omega) (by omega)
                by_contra hgt; exact hpos ⟨t, by omega, by omega, ht2, by omega⟩)
              omega
          omega
    · by_cases hneg : ∃ t, ymin ≤ t ∧ t < ymax ∧ t < v.2 ∧ Rf (t + 1) - Rf t = -1
      · obtain ⟨t0, ht01, ht02, ht0v2, ht0eq⟩ := hneg
        have hvmax_eq : vmax ≤ Rf v.2 + v.2 := by
          apply 𝓜             ; intro w hw
          have hw1 : ymin ≤ w.2 := 𝒪              Prod.snd hw
          have hw2 : w.2 ≤ ymax := 𝒩              Prod.snd hw
          have hwx : w.1 ≤ Rf w.2 := ((hmem_iff w.1 w.2 hw1 hw2).mp hw).2
          by_cases hcmp : w.2 ≤ v.2
          · have hmono := int_mono_of_step (fun t => Rf t + t) hcmp (fun t ht1 ht2 => by
              have := hR_step_down t (by omega) (by omega); omega)
            omega
          · have := int_const_of_step (fun t => Rf t + t) (show v.2 ≤ w.2 by omega) (fun t ht1 ht2 => by
              have hm := hR_diff_anti t0 t ht01 (by omega) (by omega)
              have hs := hR_step_down t (by omega) (by omega); omega)
            omega
        omega
      · by_cases hpos : ∃ t, ymin ≤ t ∧ t < ymax ∧ v.2 ≤ t ∧ Rf (t + 1) - Rf t = 1
        · obtain ⟨t0, ht01, ht02, hv2t0, ht0eq⟩ := hpos
          have humax_eq : umax ≤ Rf v.2 - v.2 := by
            apply 𝓜             ; intro w hw
            have hw1 : ymin ≤ w.2 := 𝒪              Prod.snd hw
            have hw2 : w.2 ≤ ymax := 𝒩              Prod.snd hw
            have hwx : w.1 ≤ Rf w.2 := ((hmem_iff w.1 w.2 hw1 hw2).mp hw).2
            by_cases hcmp : v.2 ≤ w.2
            · have hmono := int_mono_of_step (fun t => -(Rf t - t)) hcmp (fun t ht1 ht2 => by
                have := hR_step_up t (by omega) (by omega); omega)
              omega
            · have := int_const_of_step (fun t => Rf t - t) (show w.2 ≤ v.2 by omega) (fun t ht1 ht2 => by
                have hm := hR_diff_anti t t0 (by omega) ht02 (by omega)
                have hs := hR_step_up t (by omega) (by omega); omega)
              omega
          omega
        · have hxmax_eq : xmax ≤ Rf v.2 := by
            apply 𝓜             ; intro w hw
            have hw1 : ymin ≤ w.2 := 𝒪              Prod.snd hw
            have hw2 : w.2 ≤ ymax := 𝒩              Prod.snd hw
            have hwx : w.1 ≤ Rf w.2 := ((hmem_iff w.1 w.2 hw1 hw2).mp hw).2
            by_cases hcmp : v.2 ≤ w.2
            · have := int_mono_of_step (fun t => -Rf t) hcmp (fun t ht1 ht2 => by
                have hs := hR_step_up t (by omega) (by omega)
                by_contra hgt; exact hpos ⟨t, by omega, by omega, ht1, by omega⟩)
              omega
            · have := int_mono_of_step Rf (show w.2 ≤ v.2 by omega) (fun t ht1 ht2 => by
                have hs := hR_step_down t (by omega) (by omega)
                by_contra hlt; exact hneg ⟨t, by omega, by omega, ht2, by omega⟩)
              omega
          omega
  · intro y h1 h2
    have hlt0 := hL_lt_R y h1 (by omega)
    have hlt1 := hL_lt_R (y + 1) (by omega) (by omega)
    have hs1 := hL_step_down y h1 h2
    have hs2 := hL_step_up y h1 h2
    refine ⟨max (Lf y) (Lf (y + 1)), ?_, ?_⟩
    · exact (hmem_iff _ y h1 (by omega)).mpr ⟨le_max_left _ _, max_le (by omega) (by omega)⟩
    · exact (hmem_iff _ (y + 1) (by omega) (by omega)).mpr ⟨le_max_right _ _, max_le (by omega) (by omega)⟩

/-! ## Section 6: Discrete Octagon Inequality (Pillar 4) -/

/-- Exact cardinality of a discrete triangle `{(x, y) ∈ [0, s-1]² : x + y < s}`. -/
private lemma card_corner_triangle (s : ℕ) :
    ((𝓋            s ×ˢ 𝓋            s).filter fun p => p.1 + p.2 < s).card = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsplit :
        ((𝓋            (s + 1) ×ˢ 𝓋            (s + 1)).filter fun p => p.1 + p.2 < s + 1) =
        ((𝓋            s ×ˢ 𝓋            s).filter fun p => p.1 + p.2 < s) ∪
        ((𝓋            (s + 1)).image fun i => (i, s - i)) := by
      ext ⟨x, y⟩
      simp only [𝒻               , 𝒜                , 𝒥                 , 𝒿               ,
        𝒴               , Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hlt⟩
        by_cases hsum : x + y < s
        · exact Or.inl ⟨⟨by omega, by omega⟩, hsum⟩
        · exact Or.inr ⟨x, by omega, rfl, by omega⟩
      · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint
        ((𝓋            s ×ˢ 𝓋            s).filter fun p => p.1 + p.2 < s)
        ((𝓋            (s + 1)).image fun i => (i, s - i)) := by
      simp only [𝓃                   , 𝒜                , 𝒴               , 𝒿               ]
      rintro ⟨x, y⟩ ⟨_, hlt⟩ ⟨i, hi, heq⟩
      simp only [Prod.mk.injEq] at heq
      omega
    have himg : ((𝓋            (s + 1)).image fun i => (i, s - i)).card = s + 1 := by
      rw [𝓙                              _ (fun a b h => congrArg Prod.fst h), 𝔛                ]
    rw [hsplit, 𝒬                             hdisj, ih, himg]
    have h2 : 2 ∣ s * (s + 1) := (𝒹                      s).two_dvd
    have h2' : 2 ∣ (s + 1) * (s + 1 + 1) := (𝒹                      (s + 1)).two_dvd
    have hm1 : 2 * (s * (s + 1) / 2) = s * (s + 1) := 𝓀                   h2
    have hm2 : 2 * ((s + 1) * (s + 1 + 1) / 2) = (s + 1) * (s + 1 + 1) := 𝓀                   h2'
    nlinarith

/-- Exact cardinality of a 4-strip intersection `H` normalized to `[0, a-1] × [0, b-1]`,
given non-overlapping corner cuts `s₁, s₂, s₃, s₄`. -/
private lemma card_discrete_octagon (a b s₁ s₂ s₃ s₄ : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h14 : s₁ + s₄ ≤ a - 1) (h32 : s₃ + s₂ ≤ a - 1)
    (h13 : s₁ + s₃ ≤ b - 1) (h42 : s₄ + s₂ ≤ b - 1)
    (h12 : s₁ + s₂ ≤ a + b - 2) (h34 : s₃ + s₄ ≤ a + b - 2) :
    ((𝓉          (0 : ℤ) (a - 1) ×ˢ 𝓉          (0 : ℤ) (b - 1)).filter fun v =>
      (s₁ : ℤ) ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ (a : ℤ) + b - 2 - s₂ ∧
      (s₃ : ℤ) - ((b : ℤ) - 1) ≤ v.1 - v.2 ∧ v.1 - v.2 ≤ (a : ℤ) - 1 - s₄).card =
    a * b - s₁ * (s₁ + 1) / 2 - s₂ * (s₂ + 1) / 2 - s₃ * (s₃ + 1) / 2 - s₄ * (s₄ + 1) / 2 := by
  set R : Finset (ℤ × ℤ) := 𝓉          (0 : ℤ) (a - 1) ×ˢ 𝓉          (0 : ℤ) (b - 1)
  set H := R.filter fun v =>
    (s₁ : ℤ) ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ (a : ℤ) + b - 2 - s₂ ∧
    (s₃ : ℤ) - ((b : ℤ) - 1) ≤ v.1 - v.2 ∧ v.1 - v.2 ≤ (a : ℤ) - 1 - s₄
  set T₁ := R.filter fun v => v.1 + v.2 < (s₁ : ℤ)
  set T₂ := R.filter fun v => (a : ℤ) + b - 2 - s₂ < v.1 + v.2
  set T₃ := R.filter fun v => v.1 - v.2 < (s₃ : ℤ) - ((b : ℤ) - 1)
  set T₄ := R.filter fun v => (a : ℤ) - 1 - s₄ < v.1 - v.2
  have hRcard : R.card = a * b := by
    simp only [R, 𝔜                  , 𝓥           ]
    have h1 : ((a : ℤ) - 1 + 1 - 0).toNat = a := by omega
    have h2 : ((b : ℤ) - 1 + 1 - 0).toNat = b := by omega
    rw [h1, h2]
  have hT₁_card : T₁.card = s₁ * (s₁ + 1) / 2 := by
    rw [← card_corner_triangle s₁]
    refine 𝓆                 (fun v => (v.1.toNat, v.2.toNat)) (fun p => ((p.1 : ℤ), (p.2 : ℤ)))
      ?_ ?_ ?_ ?_
    · intro v hv
      simp only [𝒯             , T₁, R, 𝒜                , 𝒥                 , 𝒦             ,
        𝒿               ] at hv ⊢
      omega
    · intro p hp
      simp only [𝒯             , T₁, R, 𝒜                , 𝒥                 , 𝒦             ,
        𝒿               ] at hp ⊢
      omega
    · intro v hv
      simp only [𝒯             , T₁, R, 𝒜                , 𝒥                 , 𝒦             ] at hv
      ext <;> dsimp only <;> omega
    · intro p _
      ext <;> simp
  have hT₂_card : T₂.card = s₂ * (s₂ + 1) / 2 := by
    rw [← card_corner_triangle s₂]
    refine 𝓆                
      (fun v => (((a : ℤ) - 1 - v.1).toNat, ((b : ℤ) - 1 - v.2).toNat))
      (fun p => ((a : ℤ) - 1 - p.1, (b : ℤ) - 1 - p.2)) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [𝒯             , T₂, R, 𝒜                , 𝒥                 , 𝒦             ,
        𝒿               ] at hv ⊢
      omega
    · intro p hp
      simp only [𝒯             , T₂, R, 𝒜                , 𝒥                 , 𝒦             ,
        𝒿               ] at hp ⊢
      omega
    · intro v hv
      simp only [𝒯             , T₂, R, 𝒜                , 𝒥                 , 𝒦             ] at hv
      ext <;> dsimp only <;> omega
    · intro p hp
      simp only [𝒯             , 𝒜                , 𝒥                 , 𝒿               ] at hp
      ext <;> dsimp only <;> omega
  have hT₃_card : T₃.card = s₃ * (s₃ + 1) / 2 := by
    rw [← card_corner_triangle s₃]
    refine 𝓆                
      (fun v => (v.1.toNat, ((b : ℤ) - 1 - v.2).toNat))
      (fun p => ((p.1 : ℤ), (b : ℤ) - 1 - p.2)) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [𝒯             , T₃, R, 𝒜                , 𝒥                 , 𝒦             ,
        𝒿               ] at hv ⊢
      omega
    · intro p hp
      simp only [𝒯             , T₃, R, 𝒜                , 𝒥                 , 𝒦             ,
        𝒿               ] at hp ⊢
      omega
    · intro v hv
      simp only [𝒯             , T₃, R, 𝒜                , 𝒥                 , 𝒦             ] at hv
      ext <;> dsimp only <;> omega
    · intro p hp
      simp only [𝒯             , 𝒜                , 𝒥                 , 𝒿               ] at hp
      ext <;> dsimp only <;> omega
  have hT₄_card : T₄.card = s₄ * (s₄ + 1) / 2 := by
    rw [← card_corner_triangle s₄]
    refine 𝓆                
      (fun v => (((a : ℤ) - 1 - v.1).toNat, v.2.toNat))
      (fun p => ((a : ℤ) - 1 - p.1, (p.2 : ℤ))) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [𝒯             , T₄, R, 𝒜                , 𝒥                 , 𝒦             ,
        𝒿               ] at hv ⊢
      omega
    · intro p hp
      simp only [𝒯             , T₄, R, 𝒜                , 𝒥                 , 𝒦             ,
        𝒿               ] at hp ⊢
      omega
    · intro v hv
      simp only [𝒯             , T₄, R, 𝒜                , 𝒥                 , 𝒦             ] at hv
      ext <;> dsimp only <;> omega
    · intro p hp
      simp only [𝒯             , 𝒜                , 𝒥                 , 𝒿               ] at hp
      ext <;> dsimp only <;> omega
  have hpart : R = H ∪ T₁ ∪ T₂ ∪ T₃ ∪ T₄ := by
    ext v
    simp only [𝒻               , H, T₁, T₂, T₃, T₄, 𝒜                ]
    constructor
    · intro hvR
      by_cases h1 : v.1 + v.2 < (s₁ : ℤ)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hvR, h1⟩)))
      · by_cases h2 : (a : ℤ) + b - 2 - s₂ < v.1 + v.2
        · exact Or.inl (Or.inl (Or.inr ⟨hvR, h2⟩))
        · by_cases h3 : v.1 - v.2 < (s₃ : ℤ) - ((b : ℤ) - 1)
          · exact Or.inl (Or.inr ⟨hvR, h3⟩)
          · by_cases h4 : (a : ℤ) - 1 - s₄ < v.1 - v.2
            · exact Or.inr ⟨hvR, h4⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hvR, by omega, by omega, by omega, by omega⟩)))
    · rintro ((((⟨hvR, _⟩ | ⟨hvR, _⟩) | ⟨hvR, _⟩) | ⟨hvR, _⟩) | ⟨hvR, _⟩) <;> exact hvR
  have hd_H1 : Disjoint H T₁ := by
    simp only [𝓃                   , H, T₁, 𝒜                ]; intro v hv1 hv2; omega
  have hd_H2 : Disjoint (H ∪ T₁) T₂ := by
    simp only [𝓃                   , 𝒻               , H, T₁, T₂, 𝒜                ]
    rintro v (hv | hv) hv2 <;> omega
  have hd_H3 : Disjoint (H ∪ T₁ ∪ T₂) T₃ := by
    simp only [𝓃                   , 𝒻               , H, T₁, T₂, T₃, R, 𝒜                ,
      𝒥                 , 𝒦             ]
    rintro v ((hv | hv) | hv) hv3 <;> omega
  have hd_H4 : Disjoint (H ∪ T₁ ∪ T₂ ∪ T₃) T₄ := by
    simp only [𝓃                   , 𝒻               , H, T₁, T₂, T₃, T₄, R, 𝒜                ,
      𝒥                 , 𝒦             ]
    rintro v (((hv | hv) | hv) | hv) hv4 <;> omega
  have hsum := congrArg 𝔥           hpart
  rw [hRcard, 𝒬                             hd_H4, 𝒬                             hd_H3,
    𝒬                             hd_H2, 𝒬                             hd_H1,
    hT₁_card, hT₂_card, hT₃_card, hT₄_card] at hsum
  omega

/-- Pure algebraic heart of Pillar 4: for any non-overlapping discrete octagon parameters,
`28 * card ≤ (a + b + c + d)^2 + 12`. -/
private lemma octagon_algebra (a b s₁ s₂ s₃ s₄ : ℕ)
    (ha : 1 ≤ a)
    (h12 : s₁ + s₂ ≤ a + b - 1) (h34 : s₃ + s₄ ≤ a + b - 1)
    (hcard : s₁ * (s₁ + 1) / 2 + s₂ * (s₂ + 1) / 2 + s₃ * (s₃ + 1) / 2 + s₄ * (s₄ + 1) / 2 ≤ a * b) :
    let c := a + b - 1 - (s₃ + s₄)
    let d := a + b - 1 - (s₁ + s₂)
    let n := a * b - s₁ * (s₁ + 1) / 2 - s₂ * (s₂ + 1) / 2 - s₃ * (s₃ + 1) / 2 - s₄ * (s₄ + 1) / 2
    28 * n ≤ (a + b + c + d) ^ 2 + 12 := by
  intro c d n
  have h2_1 : 2 * (s₁ * (s₁ + 1) / 2) = s₁ * (s₁ + 1) :=
    𝓀                   (𝒹                      s₁).two_dvd
  have h2_2 : 2 * (s₂ * (s₂ + 1) / 2) = s₂ * (s₂ + 1) :=
    𝓀                   (𝒹                      s₂).two_dvd
  have h2_3 : 2 * (s₃ * (s₃ + 1) / 2) = s₃ * (s₃ + 1) :=
    𝓀                   (𝒹                      s₃).two_dvd
  have h2_4 : 2 * (s₄ * (s₄ + 1) / 2) = s₄ * (s₄ + 1) :=
    𝓀                   (𝒹                      s₄).two_dvd
  suffices hZ : (28 * (n : ℤ)) ≤ ((a + b + c + d : ℕ) : ℤ) ^ 2 + 12 by exact_mod_cast hZ
  set A : ℤ := (a : ℤ)
  set B : ℤ := (b : ℤ)
  set S1 : ℤ := (s₁ : ℤ)
  set S2 : ℤ := (s₂ : ℤ)
  set S3 : ℤ := (s₃ : ℤ)
  set S4 : ℤ := (s₄ : ℤ)
  have h2n : 2 * (n : ℤ) = 2 * A * B - S1 * (S1 + 1) - S2 * (S2 + 1) - S3 * (S3 + 1) - S4 * (S4 + 1) := by
    have h1 : 2 * n = 2 * (a * b) - (s₁ * (s₁ + 1) + s₂ * (s₂ + 1) + s₃ * (s₃ + 1) + s₄ * (s₄ + 1)) := by
      omega
    have h2le : s₁ * (s₁ + 1) + s₂ * (s₂ + 1) + s₃ * (s₃ + 1) + s₄ * (s₄ + 1) ≤ 2 * (a * b) := by omega
    have h1z : ((2 * n : ℕ) : ℤ) = ((2 * (a * b) - (s₁ * (s₁ + 1) + s₂ * (s₂ + 1) + s₃ * (s₃ + 1) + s₄ * (s₄ + 1)) : ℕ) : ℤ) :=
      congrArg 𝔉        h1
    rw [Nat.cast_sub h2le] at h1z
    push_cast at h1z
    linarith
  have hL : ((a + b + c + d : ℕ) : ℤ) = 3 * (A + B) - 2 - (S1 + S2) - (S3 + S4) := by
    have hcc : (c : ℤ) = A + B - 1 - (S3 + S4) := by
      have : c + (s₃ + s₄) + 1 = a + b := by omega
      have hcz := congrArg (𝔉        (R := ℤ)) this
      push_cast at hcz; linarith
    have hdd : (d : ℤ) = A + B - 1 - (S1 + S2) := by
      have : d + (s₁ + s₂) + 1 = a + b := by omega
      have hdz := congrArg (𝔉        (R := ℤ)) this
      push_cast at hdz; linarith
    push_cast; linarith
  set P : ℤ := S1 + S2
  set Q : ℤ := S3 + S4
  set al : ℤ := S1 - S2
  set be : ℤ := S3 - S4
  have hid : 2 * (((a + b + c + d : ℕ) : ℤ) ^ 2 + 12 - 28 * (n : ℤ)) =
      (2 * (A + B) - 3 * (P + Q) - 6) ^ 2 + 14 * (A - B) ^ 2 + 7 * (P - Q) ^ 2 +
      14 * al ^ 2 + 14 * be ^ 2 - 4 := by
    have h14 : 2 * (28 * (n : ℤ)) = 28 * (2 * (n : ℤ)) := by ring
    rw [hL, mul_sub, mul_add, h14, h2n]
    simp only [P, Q, al, be]
    ring
  suffices hnonneg : 0 ≤ 2 * (((a + b + c + d : ℕ) : ℤ) ^ 2 + 12 - 28 * (n : ℤ)) by linarith
  rw [hid]
  have hsq_pos : ∀ z : ℤ, z ≠ 0 → 1 ≤ z ^ 2 := fun z hz => by
    have : z ≤ -1 ∨ 1 ≤ z := by omega
    rcases this with h | h <;> nlinarith only [h]
  by_cases hAB : A - B ≠ 0
  · linarith [hsq_pos _ hAB, sq_nonneg (2 * (A + B) - 3 * (P + Q) - 6), sq_nonneg (P - Q),
      sq_nonneg al, sq_nonneg be]
  · by_cases hPQ : P - Q ≠ 0
    · linarith [hsq_pos _ hPQ, sq_nonneg (2 * (A + B) - 3 * (P + Q) - 6), sq_nonneg (A - B),
        sq_nonneg al, sq_nonneg be]
    · by_cases hal : al ≠ 0
      · linarith [hsq_pos _ hal, sq_nonneg (2 * (A + B) - 3 * (P + Q) - 6), sq_nonneg (A - B),
          sq_nonneg (P - Q), sq_nonneg be]
      · by_cases hbe : be ≠ 0
        · linarith [hsq_pos _ hbe, sq_nonneg (2 * (A + B) - 3 * (P + Q) - 6), sq_nonneg (A - B),
            sq_nonneg (P - Q), sq_nonneg al]
        · push Not at hAB hPQ hal hbe
          have hS12 : S1 = S2 := by omega
          have hS34 : S3 = S4 := by omega
          have hS24 : S2 = S4 := by omega
          have hmod : 2 * (A + B) - 3 * (P + Q) - 6 = 4 * (A - 3 * S1 - 1) - 2 := by omega
          have hsq4 : 4 ≤ (2 * (A + B) - 3 * (P + Q) - 6) ^ 2 := by
            rw [hmod]
            set t := A - 3 * S1 - 1
            have : t ≤ 0 ∨ 1 ≤ t := by omega
            rcases this with ht | ht <;> nlinarith only [ht]
          linarith [hsq4, sq_nonneg (A - B), sq_nonneg (P - Q), sq_nonneg al, sq_nonneg be]

/-- If a set `S` is 4-connected in the sense that rows are intervals and adjacent rows overlap,
then all four projections `x`, `y`, `x - y`, `x + y` are full contiguous intervals. -/
private lemma four_proj_eq_Icc {S : Finset (ℤ × ℤ)} (hS : S.Nonempty)
    (hH : S = octHull S hS)
    (hoverlap : ∀ y, S.inf' hS Prod.snd ≤ y → y < S.sup' hS Prod.snd →
      ∃ x, (x, y) ∈ S ∧ (x, y + 1) ∈ S) :
    (S.image Prod.fst).card = (S.sup' hS Prod.fst - S.inf' hS Prod.fst + 1).toNat ∧
    (S.image Prod.snd).card = (S.sup' hS Prod.snd - S.inf' hS Prod.snd + 1).toNat ∧
    (S.image fun v => v.1 - v.2).card =
      (S.sup' hS (fun v => v.1 - v.2) - S.inf' hS (fun v => v.1 - v.2) + 1).toNat ∧
    (S.image fun v => v.1 + v.2).card =
      (S.sup' hS (fun v => v.1 + v.2) - S.inf' hS (fun v => v.1 + v.2) + 1).toNat := by
  -- Every row of `octHull S hS` is horizontally convex!
  have hrow_conv : ∀ x₁ x₂ x y, (x₁, y) ∈ S → (x₂, y) ∈ S → x₁ ≤ x → x ≤ x₂ → (x, y) ∈ S := by
    intro x₁ x₂ x y h1 h2 hx1 hx2
    rw [hH] at h1 h2 ⊢
    simp only [octHull, 𝒜                , 𝒥                 , 𝒦             ] at h1 h2 ⊢
    omega
  -- Prove 4-connectedness (orthogonal walk between any two elements of S)!
  have horth_step : ∀ u v : ℤ × ℤ, u ∈ S → v ∈ S →
      ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ w ∈ L, w ∈ S) ∧
        (∀ i (hi : i + 1 < L.length),
          |(L[i]'(by omega)).1 - (L[i + 1]'hi).1| + |(L[i]'(by omega)).2 - (L[i + 1]'hi).2| ≤ 1) ∧
        (∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v) := by
    -- Helper: connect two points on the same row via `horizSeg`.
    have hsame_row : ∀ u v : ℤ × ℤ, u ∈ S → v ∈ S → u.2 = v.2 →
        ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ w ∈ L, w ∈ S) ∧
          (∀ i (hi : i + 1 < L.length),
            |(L[i]'(by omega)).1 - (L[i + 1]'hi).1| + |(L[i]'(by omega)).2 - (L[i + 1]'hi).2| ≤ 1) ∧
          (∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v) := by
      intro u v hu hv huy
      refine ⟨horizSeg u.1 v.1 u.2, horizSeg_ne_nil _ _ _, ?_, ?_, horizSeg_ne_nil _ _ _, ?_, ?_⟩
      · intro w hw
        obtain ⟨hwy, hw1, hw2⟩ := horizSeg_mem _ _ _ hw
        have : w = (w.1, u.2) := Prod.ext rfl hwy
        rw [this]
        by_cases hle : u.1 ≤ v.1
        · exact hrow_conv u.1 v.1 w.1 u.2 hu (by rw [huy]; exact hv)
            (by rw [min_eq_left hle] at hw1; exact hw1) (by rw [max_eq_right hle] at hw2; exact hw2)
        · exact hrow_conv v.1 u.1 w.1 u.2 (by rw [huy]; exact hv) hu
            (by rw [min_eq_right (le_of_not_ge hle)] at hw1; exact hw1)
            (by rw [max_eq_left (le_of_not_ge hle)] at hw2; exact hw2)
      · intro i hi
        have hadj := horizSeg_adj u.1 v.1 u.2 i hi
        have hy1 : ((horizSeg u.1 v.1 u.2)[i]'(by omega)).2 = u.2 :=
          (horizSeg_mem _ _ _ (𝓁                (by omega))).1
        have hy2 : ((horizSeg u.1 v.1 u.2)[i + 1]'hi).2 = u.2 :=
          (horizSeg_mem _ _ _ (𝓁                hi)).1
        rw [hy1, hy2, sub_self, abs_zero, add_zero]
        exact (kingGraph_adj_iff _ _).mp hadj |>.2.1
      · rw [horizSeg_head]
      · rw [horizSeg_getLast, huy]
    -- Helper: concatenate two 4-chains sharing an endpoint `m`.
    have hconcat : ∀ {u m v : ℤ × ℤ} {L₁ L₂ : List (ℤ × ℤ)},
        (∀ w ∈ L₁, w ∈ S) → (∀ w ∈ L₂, w ∈ S) →
        (∀ i (hi : i + 1 < L₁.length),
          |(L₁[i]'(by omega)).1 - (L₁[i + 1]'hi).1| + |(L₁[i]'(by omega)).2 - (L₁[i + 1]'hi).2| ≤ 1) →
        (∀ i (hi : i + 1 < L₂.length),
          |(L₂[i]'(by omega)).1 - (L₂[i + 1]'hi).1| + |(L₂[i]'(by omega)).2 - (L₂[i + 1]'hi).2| ≤ 1) →
        ∀ (h1 : L₁ ≠ []) (h2 : L₂ ≠ []),
        L₁.head h1 = u → L₁.getLast h1 = m → L₂.head h2 = m → L₂.getLast h2 = v →
        ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ w ∈ L, w ∈ S) ∧
          (∀ i (hi : i + 1 < L.length),
            |(L[i]'(by omega)).1 - (L[i + 1]'hi).1| + |(L[i]'(by omega)).2 - (L[i + 1]'hi).2| ≤ 1) ∧
          (∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v) := by
      intro u m v L₁ L₂ hm1 hm2 ha1 ha2 h1 h2 hh1 hl1 hh2 hl2
      have hne : L₁ ++ L₂ ≠ [] := by simp [h1]
      refine ⟨L₁ ++ L₂, hne, ?_, ?_, hne, ?_, ?_⟩
      · intro w hw; simp only [𝓭              ] at hw; rcases hw with hw | hw
        · exact hm1 w hw
        · exact hm2 w hw
      · intro i hi
        by_cases hlt : i + 1 < L₁.length
        · rw [𝒲                        (by omega), 𝒲                        hlt]
          exact ha1 i hlt
        · by_cases heq : i + 1 = L₁.length
          · rw [𝒲                        (by omega), 𝒱                         (by omega)]
            have hlast1 : L₁[i]'(by omega) = m := by
              have hi1 : i = L₁.length - 1 := by omega
              simp only [hi1, ← 𝒷                       h1]; exact hl1
            have hhead2 : L₂[i + 1 - L₁.length]'(by rw [𝒵                 ] at hi; omega) = m := by
              have hi2 : i + 1 - L₁.length = 0 := by omega
              simp only [hi2, ← 𝒳                         h2]; exact hh2
            rw [hlast1, hhead2, sub_self, sub_self, abs_zero, add_zero]
            norm_num
          · rw [𝒱                         (by omega), 𝒱                         (by omega)]
            have hidx : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
            simp only [hidx]
            exact ha2 (i - L₁.length) (by rw [𝒵                 ] at hi; omega)
      · rw [𝔳                          h1]; exact hh1
      · rw [𝔷                             hne h2]; exact hl2
    -- Prove by induction on `(v.2 - u.2).natAbs` for `u.2 ≤ v.2`, and by reversing if `v.2 < u.2`.
    have hup : ∀ (d : ℕ) (u v : ℤ × ℤ), u ∈ S → v ∈ S → v.2 = u.2 + d →
        ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ w ∈ L, w ∈ S) ∧
          (∀ i (hi : i + 1 < L.length),
            |(L[i]'(by omega)).1 - (L[i + 1]'hi).1| + |(L[i]'(by omega)).2 - (L[i + 1]'hi).2| ≤ 1) ∧
          (∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v) := by
      intro d
      induction d with
      | zero =>
        intro u v hu hv heq
        exact hsame_row u v hu hv (by omega)
      | succ d ih =>
        intro u v hu hv heq
        have hy1 : S.inf' hS Prod.snd ≤ u.2 := 𝒪              Prod.snd hu
        have hy2 : u.2 < S.sup' hS Prod.snd := by
          have := 𝒩              Prod.snd hv; omega
        obtain ⟨x, hx1, hx2⟩ := hoverlap u.2 hy1 hy2
        obtain ⟨L₁, hL1ne, hL1m, hL1a, _, hL1h, hL1l⟩ := hsame_row u (x, u.2) hu hx1 rfl
        have hstep_list : ∃ L₂ : List (ℤ × ℤ), L₂ ≠ [] ∧ (∀ w ∈ L₂, w ∈ S) ∧
            (∀ i (hi : i + 1 < L₂.length),
              |(L₂[i]'(by omega)).1 - (L₂[i + 1]'hi).1| + |(L₂[i]'(by omega)).2 - (L₂[i + 1]'hi).2| ≤ 1) ∧
            (∃ hne : L₂ ≠ [], L₂.head hne = (x, u.2) ∧ L₂.getLast hne = (x, u.2 + 1)) := by
          refine ⟨[(x, u.2), (x, u.2 + 1)], by simp, by simp [hx1, hx2], ?_, by simp, rfl, rfl⟩
          intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [𝓴                     , 𝓧                     , sub_self, abs_zero, zero_add]
          have : u.2 - (u.2 + 1) = -1 := by ring
          rw [this]; norm_num
        obtain ⟨L₂, hL2ne, hL2m, hL2a, _, hL2h, hL2l⟩ := hstep_list
        obtain ⟨L₃, hL3ne, hL3m, hL3a, _, hL3h, hL3l⟩ := ih (x, u.2 + 1) v hx2 hv (by push_cast at heq ⊢; omega)
        obtain ⟨L12, hL12ne, hL12m, hL12a, _, hL12h, hL12l⟩ :=
          hconcat hL1m hL2m hL1a hL2a hL1ne hL2ne hL1h hL1l hL2h hL2l
        exact hconcat hL12m hL3m hL12a hL3a hL12ne hL3ne hL12h hL12l hL3h hL3l
    intro u v hu hv
    by_cases hle : u.2 ≤ v.2
    · exact hup (v.2 - u.2).toNat u v hu hv (by omega)
    · obtain ⟨L, hLne, hLm, hLa, _, hLh, hLl⟩ := hup (u.2 - v.2).toNat v u hv hu (by omega)
      have hrev_ne : L.reverse ≠ [] := by simp [hLne]
      refine ⟨L.reverse, hrev_ne, fun w hw => hLm w (𝔩.mp                hw), ?_, hrev_ne, ?_, ?_⟩
      · intro i hi
        rw [𝔫                  ] at hi
        rw [𝓿                   , 𝓿                   ]
        have hstep := hLa (L.length - 1 - (i + 1)) (by omega)
        have hLidx : L[L.length - 1 - (i + 1) + 1]'(by omega) = L[L.length - 1 - i]'(by omega) := by
          congr 1; omega
        rw [hLidx] at hstep
        rw [abs_sub_comm, abs_sub_comm (a := (L[L.length - 1 - i]'(by omega)).2)]
        exact hstep
      · rw [𝔱                ]; exact hLl
      · rw [𝔴                   ]; exact hLh
  -- General intermediate value lemma for any 1-Lipschitz function on a 4-connected set!
  have hproj_Icc : ∀ (f : ℤ × ℤ → ℤ),
      (∀ u v : ℤ × ℤ, |u.1 - v.1| + |u.2 - v.2| ≤ 1 → |f u - f v| ≤ 1) →
      (S.image f).card = (S.sup' hS f - S.inf' hS f + 1).toNat := by
    intro f hf
    have heq : S.image f = 𝓉          (S.inf' hS f) (S.sup' hS f) := by
      ext k
      simp only [𝒴               , 𝒦             ]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨𝒪              f hv, 𝒩              f hv⟩
      · rintro ⟨hk1, hk2⟩
        obtain ⟨u, hu, hueq⟩ := 𝓏                         hS f
        obtain ⟨v, hv, hveq⟩ := 𝓎                         hS f
        obtain ⟨L, hLne, hLm, hLa, _, hLh, hLl⟩ := horth_step u v hu hv
        -- Induction along L to find an element hitting k!
        have hhit : ∀ (b : ℕ) (hb : b < L.length),
            f (L[0]'(𝒾                         hLne)) ≤ k → k ≤ f (L[b]'hb) →
            ∃ i, ∃ hi : i < L.length, f (L[i]'hi) = k := by
          intro b
          induction b with
          | zero => intro hb h1 h2; exact ⟨0, hb, by omega⟩
          | succ b ih =>
            intro hb h1 h2
            by_cases hEq : f (L[b + 1]'hb) = k
            · exact ⟨b + 1, hb, hEq⟩
            · have hstep := hf _ _ (hLa b hb)
              rw [abs_le] at hstep
              exact ih (by omega) h1 (by omega)
        have h0 : L[0]'(𝒾                         hLne) = u := by
          rw [← 𝒳                        ]; exact hLh
        have hl : L[L.length - 1]'(by have := 𝒾                         hLne; omega) = v := by
          rw [← 𝒷                      ]; exact hLl
        obtain ⟨i, hi, hfi⟩ := hhit (L.length - 1) (by have := 𝒾                         hLne; omega)
          (by rw [h0, ← hueq]; exact hk1) (by rw [hl, ← hveq]; exact hk2)
        exact ⟨L[i]'hi, hLm _ (𝓁                hi), hfi⟩
    rw [heq, 𝓥           ]
    congr 1; ring
  refine ⟨hproj_Icc Prod.fst ?_, hproj_Icc Prod.snd ?_,
    hproj_Icc (fun v => v.1 - v.2) ?_, hproj_Icc (fun v => v.1 + v.2) ?_⟩
  · intro u v h; have := abs_nonneg (u.2 - v.2); omega
  · intro u v h; have := abs_nonneg (u.1 - v.1); omega
  · intro u v h
    have : (u.1 - u.2) - (v.1 - v.2) = (u.1 - v.1) - (u.2 - v.2) := by ring
    rw [this]
    exact le_trans (abs_sub _ _) h
  · intro u v h
    have : (u.1 + u.2) - (v.1 + v.2) = (u.1 - v.1) + (u.2 - v.2) := by ring
    rw [this]
    exact le_trans (abs_add_le _ _) h

/-- Pillar 3 + Pillar 4 combined: every 8-connected 4-stable set satisfies `28 * |S| ≤ M(S)^2 + 12`. -/
private lemma sq_M_ge_of_stable_polyplet {S : Finset (ℤ × ℤ)} (hPoly : IsPolyplet S)
    (hStab : IsStable S) (hS : S.Nonempty) :
    28 * S.card ≤ M S ^ 2 + 12 := by
  obtain ⟨hH, hoverlap⟩ := stable_polyplet_eq_octHull hPoly hStab hS
  obtain ⟨hPx, hPy, hPu, hPv⟩ := four_proj_eq_Icc hS hH hoverlap
  set xmin := S.inf' hS Prod.fst
  set xmax := S.sup' hS Prod.fst
  set ymin := S.inf' hS Prod.snd
  set ymax := S.sup' hS Prod.snd
  set umin := S.inf' hS fun v => v.1 - v.2
  set umax := S.sup' hS fun v => v.1 - v.2
  set vmin := S.inf' hS fun v => v.1 + v.2
  set vmax := S.sup' hS fun v => v.1 + v.2
  have hxmin_le : xmin ≤ xmax := by
    obtain ⟨v, hv⟩ := hS; exact le_trans (𝒪              Prod.fst hv) (𝒩              Prod.fst hv)
  have hymin_le : ymin ≤ ymax := by
    obtain ⟨v, hv⟩ := hS; exact le_trans (𝒪              Prod.snd hv) (𝒩              Prod.snd hv)
  have humin_le : umin ≤ umax := by
    obtain ⟨v, hv⟩ := hS
    exact le_trans (𝒪              (f := fun v : ℤ × ℤ => v.1 - v.2) hv)
      (𝒩              (f := fun v : ℤ × ℤ => v.1 - v.2) hv)
  have hvmin_le : vmin ≤ vmax := by
    obtain ⟨v, hv⟩ := hS
    exact le_trans (𝒪              (f := fun v : ℤ × ℤ => v.1 + v.2) hv)
      (𝒩              (f := fun v : ℤ × ℤ => v.1 + v.2) hv)
  set a : ℕ := (xmax - xmin + 1).toNat
  set b : ℕ := (ymax - ymin + 1).toNat
  -- Corner cut sizes s1, s2, s3, s4 ≥ 0
  have hs1_nn : 0 ≤ vmin - (xmin + ymin) := by
    have : xmin + ymin ≤ vmin := by
      apply 𝓠             ; intro v hv
      have := 𝒪              Prod.fst hv; have := 𝒪              Prod.snd hv; omega
    omega
  have hs2_nn : 0 ≤ (xmax + ymax) - vmax := by
    have : vmax ≤ xmax + ymax := by
      apply 𝓜             ; intro v hv
      have := 𝒩              Prod.fst hv; have := 𝒩              Prod.snd hv; omega
    omega
  have hs3_nn : 0 ≤ umin - (xmin - ymax) := by
    have : xmin - ymax ≤ umin := by
      apply 𝓠             ; intro v hv
      have := 𝒪              Prod.fst hv; have := 𝒩              Prod.snd hv; omega
    omega
  have hs4_nn : 0 ≤ (xmax - ymin) - umax := by
    have : umax ≤ xmax - ymin := by
      apply 𝓜             ; intro v hv
      have := 𝒩              Prod.fst hv; have := 𝒪              Prod.snd hv; omega
    omega
  set s₁ : ℕ := (vmin - (xmin + ymin)).toNat
  set s₂ : ℕ := ((xmax + ymax) - vmax).toNat
  set s₃ : ℕ := (umin - (xmin - ymax)).toNat
  set s₄ : ℕ := ((xmax - ymin) - umax).toNat
  -- Non-overlap inequalities from the 4 boundary witnesses of S!
  obtain ⟨v_bot, hv_bot, hbot_eq⟩ := 𝓏                         hS Prod.snd
  obtain ⟨v_top, hv_top, htop_eq⟩ := 𝓎                         hS Prod.snd
  obtain ⟨v_left, hv_left, hleft_eq⟩ := 𝓏                         hS Prod.fst
  obtain ⟨v_right, hv_right, hright_eq⟩ := 𝓎                         hS Prod.fst
  have ha_eq : (a : ℤ) = xmax - xmin + 1 := 𝒽                   (by omega)
  have hb_eq : (b : ℤ) = ymax - ymin + 1 := 𝒽                   (by omega)
  have hs1_eq : (s₁ : ℤ) = vmin - (xmin + ymin) := 𝒽                   hs1_nn
  have hs2_eq : (s₂ : ℤ) = (xmax + ymax) - vmax := 𝒽                   hs2_nn
  have hs3_eq : (s₃ : ℤ) = umin - (xmin - ymax) := 𝒽                   hs3_nn
  have hs4_eq : (s₄ : ℤ) = (xmax - ymin) - umax := 𝒽                   hs4_nn
  have h14 : s₁ + s₄ ≤ a - 1 := by
    have h1 := 𝒪              (f := fun v : ℤ × ℤ => v.1 + v.2) hv_bot
    have h2 := 𝒩              (f := fun v : ℤ × ℤ => v.1 - v.2) hv_bot
    omega
  have h32 : s₃ + s₂ ≤ a - 1 := by
    have h1 := 𝒪              (f := fun v : ℤ × ℤ => v.1 - v.2) hv_top
    have h2 := 𝒩              (f := fun v : ℤ × ℤ => v.1 + v.2) hv_top
    omega
  have h13 : s₁ + s₃ ≤ b - 1 := by
    have h1 := 𝒪              (f := fun v : ℤ × ℤ => v.1 + v.2) hv_left
    have h2 := 𝒪              (f := fun v : ℤ × ℤ => v.1 - v.2) hv_left
    omega
  have h42 : s₄ + s₂ ≤ b - 1 := by
    have h1 := 𝒩              (f := fun v : ℤ × ℤ => v.1 - v.2) hv_right
    have h2 := 𝒩              (f := fun v : ℤ × ℤ => v.1 + v.2) hv_right
    omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have h12 : s₁ + s₂ ≤ a + b - 2 := by omega
  have h34 : s₃ + s₄ ≤ a + b - 2 := by omega
  -- S has the same cardinality as the shifted normalized octagon!
  have hScard : S.card =
      a * b - s₁ * (s₁ + 1) / 2 - s₂ * (s₂ + 1) / 2 - s₃ * (s₃ + 1) / 2 - s₄ * (s₄ + 1) / 2 := by
    rw [← card_discrete_octagon a b s₁ s₂ s₃ s₄ ha1 hb1 h14 h32 h13 h42 h12 h34]
    rw [hH]
    refine 𝓆                 (fun v => (v.1 - xmin, v.2 - ymin)) (fun v => (v.1 + xmin, v.2 + ymin))
      ?_ ?_ ?_ ?_
    · intro v hv
      simp only [𝒯             , octHull, 𝒜                , 𝒥                 , 𝒦             ] at hv ⊢
      rcases hv with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6, h7, h8⟩
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega, by omega⟩
    · intro v hv
      simp only [𝒯             , octHull, 𝒜                , 𝒥                 , 𝒦             ] at hv ⊢
      rcases hv with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6, h7, h8⟩
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega, by omega⟩
    · intro v _; ext <;> dsimp only <;> ring
    · intro v _; ext <;> dsimp only <;> ring
  have hc_eq : (S.image fun v => v.1 - v.2).card = a + b - 1 - (s₃ + s₄) := by
    rw [hPu]
    have : ((umax - umin + 1).toNat : ℤ) = umax - umin + 1 := 𝒽                   (by omega)
    omega
  have hd_eq : (S.image fun v => v.1 + v.2).card = a + b - 1 - (s₁ + s₂) := by
    rw [hPv]
    have : ((vmax - vmin + 1).toNat : ℤ) = vmax - vmin + 1 := 𝒽                   (by omega)
    omega
  have hM_ge : a + b + (a + b - 1 - (s₃ + s₄)) + (a + b - 1 - (s₁ + s₂)) ≤ M S := by
    have hp := proj_bound_M S
    rw [hPx, hPy, hc_eq, hd_eq] at hp
    exact hp
  have hsum_le : s₁ * (s₁ + 1) / 2 + s₂ * (s₂ + 1) / 2 + s₃ * (s₃ + 1) / 2 + s₄ * (s₄ + 1) / 2 ≤ a * b := by
    -- Follows from the disjoint partition inside `a * b`!
    have h2_1 : 2 * (s₁ * (s₁ + 1) / 2) = s₁ * (s₁ + 1) :=
      𝓀                   (𝒹                      s₁).two_dvd
    have h2_2 : 2 * (s₂ * (s₂ + 1) / 2) = s₂ * (s₂ + 1) :=
      𝓀                   (𝒹                      s₂).two_dvd
    have h2_3 : 2 * (s₃ * (s₃ + 1) / 2) = s₃ * (s₃ + 1) :=
      𝓀                   (𝒹                      s₃).two_dvd
    have h2_4 : 2 * (s₄ * (s₄ + 1) / 2) = s₄ * (s₄ + 1) :=
      𝓀                   (𝒹                      s₄).two_dvd
    have hpos : 0 < S.card := 𝓈.mpr               hS
    rw [hScard] at hpos
    omega
  have halg := octagon_algebra a b s₁ s₂ s₃ s₄ ha1 (by omega) (by omega) hsum_le
  dsimp at halg
  rw [← hScard] at halg
  have hsq_le : (a + b + (a + b - 1 - (s₃ + s₄)) + (a + b - 1 - (s₁ + s₂))) ^ 2 ≤ M S ^ 2 :=
    𝓌                   hM_ge 2
  omega

/-! ## Section 7: Universal Upper Bound by Well-Founded Induction -/

private theorem sq_M_ge_all (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) :
    28 * S.card ≤ M S ^ 2 + 12 := by
  have hmain : ∀ (p : ℕ × ℕ), ∀ (T : Finset (ℤ × ℤ)) (hT : T.Nonempty),
      (M T, (octHull T hT \ T).card) = p → 28 * T.card ≤ M T ^ 2 + 12 := by
    intro p
    have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
      WellFounded.prod_lex 𝓫.wf            𝓫.wf           
    induction p using hwf.induction with
    | h p ih =>
      intro T hT hp
      by_cases hc5 : T.card ≤ 5
      · exact sq_M_ge_of_card_le_five hT hc5
      · push_neg at hc5
        by_cases hconn : IsPolyplet T
        · by_cases hadd : ∃ v ∉ T, 4 ≤ deg T v
          · obtain ⟨v, hvnot, hvdeg⟩ := hadd
            set T' := insert v T
            have hT' : T'.Nonempty := hT.mono (𝓂                    v T)
            have hv_hull : v ∈ octHull T hT := mem_octHull_of_four_le_deg hT hvdeg
            have hhull_eq : octHull T' hT' = octHull T hT := octHull_insert_of_mem hT hv_hull
            have hMle : M T' ≤ M T := M_insert_le T hvnot hvdeg
            have hsdiff_lt : (octHull T' hT' \ T').card < (octHull T hT \ T).card := by
              rw [hhull_eq]
              have hsub : octHull T hT \ T' ⊂ octHull T hT \ T := by
                rw [𝔔                           ]
                · refine ⟨v, 𝒶.mpr                ⟨hv_hull, hvnot⟩, ?_⟩
                  simp [T']
                · intro u hu
                  simp only [T', 𝒶               , 𝒢                , not_or] at hu ⊢
                  exact ⟨hu.1, hu.2.2⟩
              exact 𝔟                   hsub
            have hlex : Prod.Lex (· < ·) (· < ·) (M T', (octHull T' hT' \ T').card) p := by
              rw [← hp]
              rcases lt_or_eq_of_le hMle with hlt | heq
              · exact Prod.Lex.left _ _ hlt
              · rw [heq]; exact Prod.Lex.right _ hsdiff_lt
            have hres := ih _ hlex T' hT' rfl
            rw [𝒰                            hvnot] at hres
            have hsq : M T' ^ 2 ≤ M T ^ 2 := 𝓌                   hMle 2
            omega
          · push_neg at hadd
            by_cases hdel : ∃ v ∈ T, deg T v ≤ 3
            · obtain ⟨v, hvT, hvdeg⟩ := hdel
              set T' := T.erase v
              have hT'card : T'.card = T.card - 1 := 𝓰                        hvT
              have hT'ne : T'.Nonempty := 𝓈.mp               (by omega)
              have hMeq : M T = M T' + (4 - deg T v) := M_erase_add T hvT hvdeg
              have hMlt : M T' < M T := by omega
              have hlex : Prod.Lex (· < ·) (· < ·) (M T', (octHull T' hT'ne \ T').card) p := by
                rw [← hp]; exact Prod.Lex.left _ _ hMlt
              have hres := ih _ hlex T' hT'ne rfl
              -- Since T'.card ≥ 5, check 5, 6, and ≥ 7!
              have hM1 : M T' + 1 ≤ M T := by omega
              by_cases hc'5 : T'.card = 5
              · have h12 : 12 ≤ M T' := by
                  by_contra hlt; push_neg at hlt
                  have : M T' ^ 2 ≤ 11 ^ 2 := 𝓌                   (by omega) 2
                  omega
                have : 13 ≤ M T := by omega
                have : 13 ^ 2 ≤ M T ^ 2 := 𝓌                   this 2
                omega
              · by_cases hc'6 : T'.card = 6
                · have h13 : 13 ≤ M T' := by
                    by_contra hlt; push_neg at hlt
                    have : M T' ^ 2 ≤ 12 ^ 2 := 𝓌                   (by omega) 2
                    omega
                  have : 14 ≤ M T := by omega
                  have : 14 ^ 2 ≤ M T ^ 2 := 𝓌                   this 2
                  omega
                · have h7 : 7 ≤ T'.card := by omega
                  have h14 : 14 ≤ M T' := by
                    by_contra hlt; push_neg at hlt
                    have : M T' ^ 2 ≤ 13 ^ 2 := 𝓌                   (by omega) 2
                    omega
                  have hTc : T.card = T'.card + 1 := by omega
                  rw [hTc]
                  nlinarith
            · push_neg at hdel
              -- T is 8-connected and 4-stable!
              exact sq_M_ge_of_stable_polyplet hconn
                ⟨fun v hv => Nat.succ_le_of_lt (hdel v hv), fun v hv => Nat.le_of_lt_succ (hadd v hv)⟩ hT
        · -- T is disconnected: split into connected component T₁ of some v₀ ∈ T and T₂ = T \ T₁!
          classical
          obtain ⟨v0, hv0⟩ := hT
          set G := kingGraph.induce (T : Set (ℤ × ℤ))
          set T₁ := T.filter fun u => ∃ hu : u ∈ T, G.Reachable ⟨v0, hv0⟩ ⟨u, hu⟩
          set T₂ := T \ T₁
          have hT₁_ne : T₁.Nonempty := ⟨v0, 𝒜.mpr                 ⟨hv0, hv0, SimpleGraph.Reachable.refl _⟩⟩
          have hT₂_ne : T₂.Nonempty := by
            by_contra hemp
            rw [𝓪                               ] at hemp
            apply hconn
            haveI : Nonempty (T : Set (ℤ × ℤ)) := ⟨⟨v0, hv0⟩⟩
            refine SimpleGraph.Connected.mk fun a b => ?_
            have hreach : ∀ x : (T : Set (ℤ × ℤ)), G.Reachable ⟨v0, hv0⟩ x := by
              intro x
              have hx1 : x.1 ∈ T₁ := by
                by_contra hnot
                have : x.1 ∈ T₂ := 𝒶.mpr                ⟨x.2, hnot⟩
                rw [hemp] at this; exact 𝓨                   _ this
              obtain ⟨_, _, hr⟩ := 𝒜.mp                 hx1
              exact hr
            exact (hreach a).symm.trans (hreach b)
          have hdisj : Disjoint T₁ T₂ := 𝔚                    
          have hunion : T₁ ∪ T₂ = T := 𝔑                            (𝓚                    _ _)
          have hno : ∀ u ∈ T₁, ∀ v ∈ T₂, ¬ kingGraph.Adj u v := by
            intro u hu v hv hadj
            obtain ⟨huT, _, hru⟩ := 𝒜.mp                 hu
            obtain ⟨hvT, hvnot⟩ := 𝒶.mp                hv
            apply hvnot
            refine 𝒜.mpr                 ⟨hvT, hvT, hru.trans ?_⟩
            exact SimpleGraph.Adj.reachable hadj
          have hMeq : M T = M T₁ + M T₂ := by
            rw [← hunion]; exact M_union_disjoint hdisj hno
          have hM1ge : 4 ≤ M T₁ := four_le_M_of_nonempty hT₁_ne
          have hM2ge : 4 ≤ M T₂ := four_le_M_of_nonempty hT₂_ne
          have hres1 := ih _ (by rw [← hp]; exact Prod.Lex.left _ _ (by omega)) T₁ hT₁_ne rfl
          have hres2 := ih _ (by rw [← hp]; exact Prod.Lex.left _ _ (by omega)) T₂ hT₂_ne rfl
          have hcard : T.card = T₁.card + T₂.card := by
            rw [← hunion, 𝒬                             hdisj]
          nlinarith
  exact hmain _ S hS rfl

/-! ## Section 8: Regular Octagon Construction (Lower Bound) and Main Theorem -/

private noncomputable def regularOctagon (p : ℕ) : Finset (ℤ × ℤ) :=
  let m : ℤ := 3 * (p : ℤ) - 3
  (𝓉          0 m ×ˢ 𝓉          0 m).filter fun v =>
    (p : ℤ) - 1 ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ 5 * (p : ℤ) - 5 ∧
    -(2 * (p : ℤ) - 2) ≤ v.1 - v.2 ∧ v.1 - v.2 ≤ 2 * (p : ℤ) - 2

private lemma regularOctagon_card (p : ℕ) (hp : 1 ≤ p) :
    (regularOctagon p).card = 7 * p ^ 2 + 4 - 10 * p := by
  have heq : regularOctagon p =
      (𝓉          (0 : ℤ) ((3 * p - 2 : ℕ) - 1) ×ˢ 𝓉          (0 : ℤ) ((3 * p - 2 : ℕ) - 1)).filter
        fun v =>
          ((p - 1 : ℕ) : ℤ) ≤ v.1 + v.2 ∧
          v.1 + v.2 ≤ ((3 * p - 2 : ℕ) : ℤ) + ((3 * p - 2 : ℕ) : ℤ) - 2 - ((p - 1 : ℕ) : ℤ) ∧
          ((p - 1 : ℕ) : ℤ) - (((3 * p - 2 : ℕ) : ℤ) - 1) ≤ v.1 - v.2 ∧
          v.1 - v.2 ≤ ((3 * p - 2 : ℕ) : ℤ) - 1 - ((p - 1 : ℕ) : ℤ) := by
    have h3p : ((3 * p - 2 : ℕ) : ℤ) = 3 * (p : ℤ) - 2 := by omega
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    ext v
    simp only [regularOctagon, 𝒜                , 𝒥                 , 𝒦             , h3p, hp1]
    constructor <;> intro h <;> omega
  have ha : 1 ≤ 3 * p - 2 := by omega
  have h14 : (p - 1) + (p - 1) ≤ (3 * p - 2) - 1 := by omega
  have h12 : (p - 1) + (p - 1) ≤ (3 * p - 2) + (3 * p - 2) - 2 := by omega
  have hoct := card_discrete_octagon (3 * p - 2) (3 * p - 2) (p - 1) (p - 1) (p - 1) (p - 1)
    ha ha h14 h14 h14 h14 h12 h12
  rw [heq, hoct]
  have h2 : 2 * ((p - 1) * (p - 1 + 1) / 2) = (p - 1) * p := by
    have h := 𝓀                   (𝒹                      (p - 1)).two_dvd
    have hp1 : p - 1 + 1 = p := by omega
    calc 2 * ((p - 1) * (p - 1 + 1) / 2) = (p - 1) * (p - 1 + 1) := h
      _ = (p - 1) * p := by rw [hp1]
  have hsq : (3 * p - 2) * (3 * p - 2) + 12 * p = 9 * p ^ 2 + 4 := by
    zify [show 2 ≤ 3 * p by omega]
    ring
  have hmul : (p - 1) * p + p = p ^ 2 := by
    zify [hp]
    ring
  have h7 : 10 * p ≤ 7 * p ^ 2 + 4 := by nlinarith only [hp]
  omega

private lemma regularOctagon_isPolyplet (p : ℕ) (hp : 1 ≤ p) :
    IsPolyplet (regularOctagon p) := by
  set S := regularOctagon p
  set c : ℤ × ℤ := ((p : ℤ) - 1, (p : ℤ) - 1)
  have hc : c ∈ S := by
    simp only [S, regularOctagon, c, 𝒜                , 𝒥                 , 𝒦             ]
    omega
  haveI : Nonempty (S : Set (ℤ × ℤ)) := ⟨⟨c, hc⟩⟩
  -- Redo cleanly with strong induction on `(v.1 - c.1).natAbs + (v.2 - c.2).natAbs`:
  have hreach_c : ∀ (k : ℕ) (v : ℤ × ℤ) (hv : v ∈ S),
      (v.1 - c.1).natAbs + (v.2 - c.2).natAbs ≤ k →
      (kingGraph.induce (S : Set (ℤ × ℤ))).Reachable ⟨v, hv⟩ ⟨c, hc⟩ := by
    intro k
    induction k with
    | zero =>
      intro v hv hk
      have heq : v = c := by ext <;> omega
      subst heq; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro v hv hk
      by_cases hvc : v = c
      · subst hvc; exact SimpleGraph.Reachable.refl _
      · have hv' := hv
        simp only [S, regularOctagon, c, 𝒜                , 𝒥                 , 𝒦             ] at hv'
        let sx : ℤ := if v.1 < c.1 then 1 else if c.1 < v.1 then -1 else 0
        let sy : ℤ := if v.2 < c.2 then 1 else if c.2 < v.2 then -1 else 0
        set w : ℤ × ℤ := (v.1 + sx, v.2 + sy)
        have hw : w ∈ S := by
          simp only [S, regularOctagon, w, sx, sy, c, 𝒜                , 𝒥                 ,
            𝒦             ]
          split_ifs <;> omega
        have hadj : kingGraph.Adj v w := by
          rw [kingGraph_adj_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            apply hvc
            have hx := congrArg Prod.fst heq
            have hy := congrArg Prod.snd heq
            simp only [w, sx, sy, c] at hx hy
            ext
            · simp only [c]; split_ifs at hx <;> omega
            · simp only [c]; split_ifs at hy <;> omega
          · simp only [w, sx, c]; split_ifs <;> norm_num
          · simp only [w, sy, c]; split_ifs <;> norm_num
        have hdist : (w.1 - c.1).natAbs + (w.2 - c.2).natAbs ≤ k := by
          have hne : v.1 ≠ c.1 ∨ v.2 ≠ c.2 := by
            by_contra h; push_neg at h; exact hvc (Prod.ext h.1 h.2)
          simp only [w, sx, sy, c] at hk hne ⊢
          split_ifs <;> omega
        have hadj_ind : (kingGraph.induce (S : Set (ℤ × ℤ))).Adj ⟨v, hv⟩ ⟨w, hw⟩ := hadj
        exact (SimpleGraph.Adj.reachable hadj_ind).trans (ih w hw hdist)
  refine SimpleGraph.Connected.mk fun a b =>
    (hreach_c _ a.1 a.2 le_rfl).trans (hreach_c _ b.1 b.2 le_rfl).symm

/-- Exact count of missing edges in direction `d` when every `f`-fiber is a contiguous `d`-run. -/
private lemma card_sub_eDir_eq_card_image (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ)
    (f g : ℤ × ℤ → ℤ)
    (hf : ∀ v, f (v.1 + d.1, v.2 + d.2) = f v)
    (hg : ∀ v, g v < g (v.1 + d.1, v.2 + d.2))
    (huniq : ∀ u ∈ S, ∀ v ∈ S, f u = f v →
      (u.1 + d.1, u.2 + d.2) ∉ S → (v.1 + d.1, v.2 + d.2) ∉ S → u = v) :
    S.card - eDir d S = (S.image f).card := by
  classical
  have hle := card_image_le_sub_eDir S d f g hf hg
  have hsub : S.card - eDir d S = (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∉ S).card := by
    unfold eDir
    have hsum : (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∈ S).card +
        (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∉ S).card = S.card := by
      rw [← 𝒬                             (𝓱.mpr                      fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext v
      simp only [𝒻               , 𝒜                ]
      tauto
    omega
  rw [hsub] at hle ⊢
  apply le_antisymm _ hle
  have hinj : Set.InjOn f (S.filter fun v => (v.1 + d.1, v.2 + d.2) ∉ S) := by
    intro u hu v hv hfeq
    simp only [𝒯             , 𝒜                ] at hu hv
    exact huniq u hu.1 v hv.1 hfeq hu.2 hv.2
  rw [← 𝔡                          hinj]
  exact 𝒸                   (𝔘                         (𝓚                    _ _))

private lemma regularOctagon_adjCount (p : ℕ) (hp : 1 ≤ p) :
    intercardinalAdjCount (regularOctagon p) = 28 * p ^ 2 + 26 - 54 * p := by
  set S := regularOctagon p
  have hH_eq : S.card - eH S = 3 * p - 2 := by
    unfold eH
    rw [card_sub_eDir_eq_card_image S (1, 0) Prod.snd Prod.fst (fun _ => by simp) (fun _ => by simp)]
    · have himg : S.image Prod.snd = 𝓉          (0 : ℤ) (3 * (p : ℤ) - 3) := by
        ext y
        simp only [S, regularOctagon, 𝒴               , 𝒜                , 𝒥                 ,
          𝒦             ]
        constructor
        · rintro ⟨v, ⟨⟨_, hy⟩, _⟩, rfl⟩; exact hy
        · intro hy
          refine ⟨(max ((p : ℤ) - 1 - y) (max 0 (y - (2 * (p : ℤ) - 2))), y), ?_, rfl⟩
          omega
      rw [himg, 𝓥           ]; omega
    · intro u hu v hv hfeq hun hvn
      simp only [S, regularOctagon, 𝒜                , 𝒥                 , 𝒦             ] at hu hv hun hvn
      ext <;> omega
  have hV_eq : S.card - eV S = 3 * p - 2 := by
    unfold eV
    rw [card_sub_eDir_eq_card_image S (0, 1) Prod.fst Prod.snd (fun _ => by simp) (fun _ => by simp)]
    · have himg : S.image Prod.fst = 𝓉          (0 : ℤ) (3 * (p : ℤ) - 3) := by
        ext x
        simp only [S, regularOctagon, 𝒴               , 𝒜                , 𝒥                 ,
          𝒦             ]
        constructor
        · rintro ⟨v, ⟨⟨hx, _⟩, _⟩, rfl⟩; exact hx
        · intro hx
          refine ⟨(x, max ((p : ℤ) - 1 - x) (max 0 (x - (2 * (p : ℤ) - 2)))), ?_, rfl⟩
          omega
      rw [himg, 𝓥           ]; omega
    · intro u hu v hv hfeq hun hvn
      simp only [S, regularOctagon, 𝒜                , 𝒥                 , 𝒦             ] at hu hv hun hvn
      ext <;> omega
  have hD1_eq : S.card - eD1 S = 4 * p - 3 := by
    unfold eD1
    rw [card_sub_eDir_eq_card_image S (1, 1) (fun v => v.1 - v.2) Prod.fst
      (fun v => by dsimp; ring) (fun _ => by simp)]
    · have himg : S.image (fun v => v.1 - v.2) = 𝓉          (-(2 * (p : ℤ) - 2)) (2 * (p : ℤ) - 2) := by
        ext u
        simp only [S, regularOctagon, 𝒴               , 𝒜                , 𝒥                 ,
          𝒦             ]
        constructor
        · rintro ⟨v, ⟨_, _, _, hu1, hu2⟩, rfl⟩; exact ⟨hu1, hu2⟩
        · intro hu
          -- Pick y = (p - 1) - u / 2? Even simpler: pick x = max 0 u + ((p - 1) - |u|/2)
          -- Wait: for any u in [-(2p-2), 2p-2], we need y ∈ [0, 3p-3], y+u ∈ [0, 3p-3], p-1 ≤ 2y+u ≤ 5p-5!
          -- Take y = ((3 * p - 3) - u) / 2!
          set y : ℤ := (3 * (p : ℤ) - 3 - u) / 2
          refine ⟨(y + u, y), ?_, by ring⟩
          omega
      rw [himg, 𝓥           ]; omega
    · intro u hu v hv hfeq hun hvn
      simp only [S, regularOctagon, 𝒜                , 𝒥                 , 𝒦             ] at hu hv hun hvn
      ext <;> omega
  have hD2_eq : S.card - eD2 S = 4 * p - 3 := by
    unfold eD2
    rw [card_sub_eDir_eq_card_image S (1, -1) (fun v => v.1 + v.2) Prod.fst
      (fun v => by dsimp; ring) (fun _ => by simp)]
    · have himg : S.image (fun v => v.1 + v.2) = 𝓉          ((p : ℤ) - 1) (5 * (p : ℤ) - 5) := by
        ext s
        simp only [S, regularOctagon, 𝒴               , 𝒜                , 𝒥                 ,
          𝒦             ]
        constructor
        · rintro ⟨v, ⟨_, hs1, hs2, _, _⟩, rfl⟩; exact ⟨hs1, hs2⟩
        · intro hs
          -- Take x = s / 2, y = s - s / 2!
          set x : ℤ := s / 2
          refine ⟨(x, s - x), ?_, by ring⟩
          omega
      rw [himg, 𝓥           ]; omega
    · intro u hu v hv hfeq hun hvn
      simp only [S, regularOctagon, 𝒜                , 𝒥                 , 𝒦             ] at hu hv hun hvn
      ext <;> omega
  have hM_eq : M S = 14 * p - 10 := by
    rw [M_eq_sum_sub, hH_eq, hV_eq, hD1_eq, hD2_eq]
    omega
  have hcard := regularOctagon_card p hp
  have hle := intercardinalAdjCount_le_four_mul S
  unfold M at hM_eq
  have h1 : 10 * p ≤ 7 * p ^ 2 + 4 := by nlinarith
  have h2 : 54 * p ≤ 28 * p ^ 2 + 26 := by nlinarith
  zify [hle, h1, h2, show 10 ≤ 14 * p by omega] at hM_eq hcard ⊢
  linarith

theorem main_proof :
    ∀ p : ℕ, 1 ≤ p →
      maxIntercardinalAdj (7 * p ^ 2 + 4 - 10 * p) = 28 * p ^ 2 + 26 - 54 * p := by
  intro p hp
  unfold maxIntercardinalAdj
  set n := 7 * p ^ 2 + 4 - 10 * p
  set target := 28 * p ^ 2 + 26 - 54 * p
  set A : Set ℕ := {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsPolyplet S ∧ S.card = n ∧ intercardinalAdjCount S = k}
  have hmem : target ∈ A :=
    ⟨regularOctagon p, regularOctagon_isPolyplet p hp, regularOctagon_card p hp,
      regularOctagon_adjCount p hp⟩
  have hupper : ∀ k ∈ A, k ≤ target := by
    rintro k ⟨S, hPoly, hScard, rfl⟩
    have hSne : S.Nonempty := by
      have : 1 ≤ n := by
        have h1 : 10 * p + 1 ≤ 7 * p ^ 2 + 4 := by nlinarith
        dsimp only [n]; omega
      exact 𝓈.mp               (by omega)
    have hsq := sq_M_ge_all S hSne
    rw [hScard] at hsq
    have h28 : 28 * n = (14 * p - 10) ^ 2 + 12 := by
      have h1 : 10 * p ≤ 7 * p ^ 2 + 4 := by nlinarith
      have h2 : 10 ≤ 14 * p := by omega
      dsimp only [n]
      zify [h1, h2]
      ring
    have hMge : 14 * p - 10 ≤ M S := by
      by_contra hlt; push_neg at hlt
      have : M S ^ 2 < (14 * p - 10) ^ 2 := by nlinarith
      omega
    have hle4 := intercardinalAdjCount_le_four_mul S
    unfold M at hMge
    rw [hScard] at hMge hle4
    have h1 : 10 * p ≤ 7 * p ^ 2 + 4 := by nlinarith
    have h2 : 54 * p ≤ 28 * p ^ 2 + 26 := by nlinarith
    have h3 : 10 ≤ 14 * p := by omega
    zify [hle4, h1, h2, h3] at hMge ⊢
    omega
  apply le_antisymm
  · exact csSup_le ⟨target, hmem⟩ hupper
  · exact le_csSup ⟨target, hupper⟩ hmem

end OMA.P_oeis_a325946

theorem OMA.solution : type_of% @OMA.S_oeis_a325946.main :=
  OMA.P_oeis_a325946.main_proof
