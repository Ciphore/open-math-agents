import OMAReductions.R_arxiv_2610_34772_R1
open Bool renaming false_eq_true → 𝓠,eq_false_iff → 𝖋
open Finite renaming injective_iff_bijective → 𝓿
open Finset renaming univ → 𝒜,mem_filter → 𝒞,mem_univ → 𝒢,Icc → 𝒥,sum_congr → 𝒪,mem_Icc → 𝒸,prod_congr → 𝒹,sum_fiberwise_of_maps_to → 𝒻,range → 𝒽,mul_sum → 𝒾,mem_insert → 𝓂,sum_const → 𝓈,mem_range → 𝓉,prod_insert → 𝓌,sum_insert → 𝓏,sum_nbij' → 𝓑,sum_singleton → 𝓓,mem_coe → 𝓙,prod_const → 𝓢,prod_mul_distrib → 𝓨,sum_mul → 𝓮,mem_singleton → 𝓰,induction_on → 𝓳,card_eq_sum_card_fiberwise → 𝓹,sum_filter → 𝓺,card_empty → 𝓻,prod_ne_zero_iff → 𝔅,mem_image_of_mem → 𝔇,sum_range_succ → 𝔉,mul_prod_erase → 𝔊,sum_eq_single → 𝔐,add_sum_erase → 𝔑,card_le_univ → 𝔓,mem_product → 𝔘,mem_image → 𝔛,mem_erase → 𝔜,card_univ → 𝔞,card_nbij → 𝔟,sum_subtype → 𝕗,sum_subset → 𝕘,sum_sub_distrib → 𝕙,sum_range_sub' → 𝕚,sum_range_sub → 𝕛,sum_product' → 𝕜,sum_neg_distrib → 𝕝,sum_image → 𝕞,sum_eq_zero_iff → 𝕟,sum_eq_zero → 𝕠,sum_empty → 𝕡,sum_comm → 𝕢,sum_add_distrib → 𝕣,prod_subtype → 𝕤,prod_inv_distrib → 𝕥,prod_filter_mul_prod_filter_not → 𝕦,prod_fiberwise_of_maps_to → 𝕧,powersetCard_self → 𝕨,powersetCard → 𝕩,mem_insert_of_mem → 𝕪,filter_subset → 𝕫,eq_of_subset_of_card_le → 𝕬,eq_empty_iff_forall_notMem → 𝕭,card_pos → 𝕮,card_image_of_injective → 𝕯
open Fintype renaming card → 𝒯,card_fin → 𝒵,card_subtype → 𝓁,card_subtype_compl → 𝓇,card_congr → 𝓴,card_perm → 𝓸,card_coe → 𝓼,equivOfCardEq → 𝔈,sum_sigma → 𝔗,prod_sum → 𝕊,equivFin → 𝕌,card_unique → 𝕍,card_subtype_le → 𝕎,card_pos_iff → 𝕏,card_pi → 𝕐,card_le_one_iff_subsingleton → 𝕒,card_le_of_injective → 𝕓,card_eq_zero_iff → 𝕔,card_eq_zero → 𝕕,card_embedding_eq → 𝕖
open Function renaming minimalPeriod → 𝒦,iterate_eq_iterate_iff_of_lt_minimalPeriod → 𝒳,iterate_succ_apply' → 𝒴,Injective → 𝒶,isPeriodicPt_minimalPeriod → 𝒿,IsPeriodicPt → 𝓐,comp_apply → 𝓖,iterate_zero_apply → 𝓘,IsFixedPt → 𝔏,Bijective → 𝕆
open List renaming ofFn → 𝒲,mem_toFinset → 𝒷,toFinset_card_of_nodup → 𝓀,getElem_ofFn → 𝓃,formPerm_apply_of_notMem → 𝓅,flatten_cons → 𝓆,mem_cons_of_mem → 𝓊,countP_append → 𝓍,eq_nil_of_length_eq_zero → 𝓗,formPerm_apply_getElem → 𝓚,mem_cons_self → 𝓜,reverseRecOn → 𝓥,map_cons → 𝓦,getElem_append_left → 𝓧,ext_getElem → 𝓩,cons_ne_nil → 𝓪,getElem_cons_succ → 𝓬,count_cons → 𝓭,countP_eq_length → 𝓯,ofFn_succ → 𝓱,countP_eq_zero → 𝓶,mem_cons → 𝓷,reverse → 𝓾,length_ofFn → 𝔁,nodup_ofFn → 𝔃,map_congr_left → 𝔙,length_append → 𝔚,mem_reverse → 𝔢,countP_cons → 𝔣,cons_append → 𝔤,sum_cons → 𝔥,mem_ofFn → 𝔦,mem_map → 𝔧,length → 𝔫,support_formPerm_of_nodup → 𝕰,reverse_eq_nil_iff → 𝕱,perm_append_singleton → 𝕲,ofFn_injective → 𝕳,ofFn_eq_map → 𝕴,nodup_finRange → 𝕵,nodup_cons → 𝕶,mem_nil_iff → 𝕷,map_reverse → 𝕸,map_map → 𝕹,map_id' → 𝕺,length_singleton → 𝕻,length_pos_of_ne_nil → 𝕼,length_map → 𝕽,isCycle_formPerm → 𝕾,getLast_singleton → 𝕿,getLast_eq_getElem → 𝖀,getLast? → 𝖁,getElem_mem → 𝖂,flatten_nil → 𝖃,finRange → 𝖄,filter_map → 𝖅,dropLast_append_getLast → 𝖆,count_eq_countP → 𝖇,countP_nil → 𝖈,countP_eq_length_filter → 𝖉,append_cancel_right → 𝖊
open List.Perm renaming refl → 𝔀
open Multiset renaming card → 𝒬,induction_on → 𝓫,prod_cons → 𝓲,map_cons → 𝓵,prod_eq_zero_iff → 𝔂,card_cons → 𝔎,mem_map → 𝔔,map_add → 𝔖,sum_cons → 𝔰,sum_add → 𝔱,singleton_add → 𝔲,replicate_zero → 𝔳,replicate_one → 𝔴,replicate_add → 𝔵,prod_zero → 𝔶,prod_sum → 𝔷,prod_singleton → 𝔸,prod_add → 𝔹,mem_cons_self → 𝔾,mem_cons_of_mem → 𝕀,map_zero → 𝕁,map_singleton → 𝕂,card_replicate → 𝕃,card_add → 𝕄
open MvPolynomial renaming C → 𝒩,X → 𝒰,psumPart → 𝒱,esymm → 𝓒,psum → 𝔄,esymmPart → 𝔭
open Nat renaming succ_eq_add_one → 𝓋,sub_add_cancel → 𝓎,mod_eq_of_lt → 𝓔,succ_pos → 𝓛,strong_induction_on → 𝔍,factorial_succ → 𝔡,sub_self → 𝔨,mod_self → 𝔩,card_Icc → 𝔪,mul_pos → 𝔬,mod_lt → 𝔮
open Nat.Partition renaming indiscrete → 𝓽
open Polynomial renaming X → 𝓣,eval → 𝔒


-- Credit: @dynamicwebpaige

/-!
# Elementary positivity for single-column normalized modified Macdonald polynomials

Proof of `OMA.R_arxiv_2610_34772_R1.H1`: for every single-column Young diagram `μ`
(`2 ≤ μ.card` and `μ.rowLen 0 ≤ 1`, i.e. `μ = (1^n)`) and every `k > 0`, there exist
power-sum coefficients `a : n.Partition → Coeff` and non-negative integer polynomials
`b : n.Partition → Polynomial ℕ` satisfying both identities of Conjecture 1.1.

Proof structure:
1. Single-column combinatorics: every cell lies in column `0`, `Attacks` is empty so `inv f = 0`,
   and reversing the column turns `maj f` into the classical word major index `listMaj`.
2. Orbit expansion and stabilizer swap: for any `σ : Equiv.Perm (Fin n)`, expanding
   `psumPart (permPartition σ)` over `σ`-invariant functions `g : Fin n → Fin n` yields a
   unified master identity powering both equations.
3. Equation 2 (Newton-Girard for `e_n`): specializing to `φ σ = sign σ` kills every non-injective
   `g` by a transposition involution and leaves `n! * e_n`.
4. Equation 1 (Cycle index + MacMahon `q`-multinomial theorem):
   - Specializing to `φ σ = ∏_{r ∈ σ.partition.parts} (1 - t^r)⁻¹` factors the stabilizer sum
     across fibers `g⁻¹(i)`.
   - The cycle-index sum over `Equiv.Perm (Fin m)` evaluates to `m! * ∏_{j=1}^m (1 - t^j)⁻¹`
     by a cycle-of-0 decomposition and an elementary telescoping recurrence.
   - Foata's block-rotation bijection matches `listMaj` with `listInv` on each content class,
     and `listInv` satisfies the telescoping `q`-multinomial recurrence.
-/

open scoped BigOperators
open OMA.S_arxiv_2610_34772 OMA.R_arxiv_2610_34772_R1

section BasicAlgebra

private lemma q_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) : q ^ m - 1 ≠ 0 := by
  intro h
  have hmap : algebraMap (Polynomial ℚ) (RatFunc ℚ) (𝓣            ^ m - 1) = 0 := by
    rw [map_sub, map_pow, map_one, RatFunc.algebraMap_X]
    exact h
  have hpoly : (𝓣            : Polynomial ℚ) ^ m - 1 = 0 :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by simpa using hmap)
  have hev := congrArg (𝔒               (0 : ℚ)) hpoly
  simp [zero_pow hm.ne'] at hev

private lemma one_sub_t_pow_ne_zero {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    (1 : Coeff) - (q ^ k) ^ r ≠ 0 := by
  have hkr : 0 < k * r := 𝔬           hk hr
  have hne : q ^ (k * r) - 1 ≠ 0 := q_pow_sub_one_ne_zero hkr
  intro h
  apply hne
  rw [pow_mul]
  have h1 : (q ^ k) ^ r = 1 := sub_eq_zero.mp h |>.symm
  rw [h1, sub_self]

private lemma plethysticFactor_ne_zero {n k : ℕ} (hk : 0 < k) (ν : n.Partition) :
    plethysticFactor k ν ≠ 0 := by
  unfold plethysticFactor
  intro h0
  rw [𝔂                        , 𝔔               ] at h0
  obtain ⟨r, hr, hr0⟩ := h0
  exact q_pow_sub_one_ne_zero (𝔬           hk (ν.parts_pos hr)) hr0

private lemma prod_map_inv_eq {α : Type*} (s : Multiset α) (f : α → Coeff) :
    (s.map fun r => (f r)⁻¹).prod = (s.map f).prod⁻¹ := by
  induction s using 𝓫                     with
  | empty => simp
  | cons a t ih =>
    simp [ih, mul_comm]

private lemma plethysticFactor_eq_neg_one_pow_mul {n k : ℕ} (ν : n.Partition) :
    plethysticFactor k ν =
      (-1 : Coeff) ^ (𝒬             ν.parts) * (ν.parts.map fun r => 1 - (q ^ k) ^ r).prod := by
  unfold plethysticFactor
  have hfun : (fun r : ℕ => q ^ (k * r) - 1) = fun r => (-1 : Coeff) * (1 - (q ^ k) ^ r) := by
    funext r
    rw [pow_mul]
    ring
  rw [hfun]
  induction ν.parts using 𝓫                     with
  | empty => simp
  | cons a t ih =>
    rw [𝓵                , 𝓲                 , 𝓵                , 𝓲                 ,
      𝔎                 , ih, pow_succ]
    ring

private lemma prod_Icc_t_sub_one (n k : ℕ) :
    (∏ j ∈ 𝒥          1 n, ((q ^ k) ^ j - 1)) =
      (-1 : Coeff) ^ n * ∏ j ∈ 𝒥          1 n, (1 - (q ^ k) ^ j) := by
  have hterm : ∀ j ∈ 𝒥          1 n, ((q ^ k) ^ j - 1) = (-1 : Coeff) * (1 - (q ^ k) ^ j) := by
    intro j _
    ring
  rw [𝒹                 rfl hterm, 𝓨                      , 𝓢                , 𝔪           ]
  simp

private lemma multiset_card_le_sum_of_pos (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    𝒬             s ≤ s.sum := by
  induction s using 𝓫                     with
  | empty => simp
  | cons a t ih =>
    have ha : 0 < a := hs a (𝔾                      a t)
    have ht : 𝒬             t ≤ t.sum := ih (fun x hx => hs x (𝕀                        hx))
    simp only [𝔎                 , 𝔰                ]
    omega

private lemma partition_parts_card_le {n : ℕ} (ν : n.Partition) :
    𝒬             ν.parts ≤ n := by
  calc 𝒬             ν.parts ≤ ν.parts.sum := multiset_card_le_sum_of_pos ν.parts (fun _ h => ν.parts_pos h)
    _ = n := ν.parts_sum

private lemma neg_one_pow_cancel {n c : ℕ} (hc : c ≤ n) :
    (-1 : Coeff) ^ (n - c) * ((-1 : Coeff) ^ n / (-1 : Coeff) ^ c) = 1 := by
  have hn : (-1 : Coeff) ^ n = (-1 : Coeff) ^ (n - c) * (-1 : Coeff) ^ c := by
    rw [← pow_add, 𝓎                  hc]
  have hcne : (-1 : Coeff) ^ c ≠ 0 := pow_ne_zero c (by norm_num)
  rw [hn, mul_div_cancel_right₀ _ hcne, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma coefficientValue_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℕ) :
    coefficientValue (∏ j ∈ s, f j) = ∏ j ∈ s, coefficientValue (f j) := by
  induction s using 𝓳                   with
  | empty => simp [coefficientValue]
  | @insert a s ha ih =>
    rw [𝓌                  ha, 𝓌                  ha, ← ih]
    unfold coefficientValue
    exact Polynomial.eval₂_mul _ _

private lemma mul_coefficientValue_prod_geom (n k : ℕ) :
    (q - 1) ^ n *
      coefficientValue (∏ j ∈ 𝒥          1 n, ∑ m ∈ 𝒽            (k * j), 𝓣            ^ m) =
      ∏ j ∈ 𝒥          1 n, ((q ^ k) ^ j - 1) := by
  rw [coefficientValue_finset_prod]
  have hqpow : (q - 1) ^ n = ∏ _j ∈ 𝒥          1 n, (q - 1) := by
    rw [𝓢                , 𝔪           ]
    simp
  rw [hqpow, ← 𝓨                      ]
  refine 𝒹                 rfl fun j _ => ?_
  rw [mul_coefficientValue_geom_sum, pow_mul]

private lemma prod_Icc_one_sub_ne_zero {k m : ℕ} (hk : 0 < k) :
    (∏ j ∈ 𝒥          1 m, ((1 : Coeff) - (q ^ k) ^ j)) ≠ 0 := by
  rw [𝔅                      ]
  intro j hj
  rw [𝒸             ] at hj
  exact one_sub_t_pow_ne_zero hk (by omega)

end BasicAlgebra

section SingleColumn

private def listMaj {α : Type*} [LinearOrder α] (l : List α) : ℕ :=
  ∑ i ∈ 𝒽            (l.length - 1),
    if h : i + 1 < l.length then
      if l[i + 1] < l[i]'(by omega) then i + 1 else 0
    else 0

private lemma listMaj_nil {α : Type*} [LinearOrder α] : listMaj ([] : List α) = 0 := by
  simp [listMaj]

private lemma listMaj_singleton {α : Type*} [LinearOrder α] (x : α) : listMaj [x] = 0 := by
  simp [listMaj]

private lemma listMaj_append_singleton {α : Type*} [LinearOrder α] (l : List α) (hl : l ≠ [])
    (x : α) :
    listMaj (l ++ [x]) = listMaj l + if x < l.getLast hl then l.length else 0 := by
  unfold listMaj
  have hlen : (l ++ [x]).length - 1 = l.length := by simp
  have hpos : 0 < l.length := 𝕼                         hl
  have hsplit : 𝒽            ((l ++ [x]).length - 1) = 𝒽            ((l.length - 1) + 1) := by
    rw [hlen, 𝓎                  hpos]
  rw [hsplit, 𝔉                    ]
  congr 1
  · refine 𝒪                rfl fun i hi => ?_
    rw [𝓉               ] at hi
    have hi1 : i + 1 < l.length := by omega
    have hi1' : i + 1 < (l ++ [x]).length := by simp; omega
    have hi0 : i < l.length := by omega
    rw [dif_pos hi1', dif_pos hi1]
    rw [𝓧                        hi1, 𝓧                        hi0]
  · have hlast_lt : (l.length - 1) + 1 < (l ++ [x]).length := by simp; omega
    rw [dif_pos hlast_lt]
    have hx_get : (l ++ [x])[(l.length - 1) + 1]'hlast_lt = x := by
      have hidx : (l.length - 1) + 1 = l.length := by omega
      simp [hidx]
    have hprev_get : (l ++ [x])[l.length - 1]'(by omega) = l.getLast hl := by
      rw [𝓧                        (by omega), 𝖀                      ]
    rw [hx_get, hprev_get]
    have hidx : (l.length - 1) + 1 = l.length := by omega
    simp [hidx]

private lemma cell_snd_eq_zero {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) {c : ℕ × ℕ}
    (hc : c ∈ μ.cells) : c.2 = 0 := by
  have h1 : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have h2 : μ.rowLen c.1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 c.1 (Nat.zero_le c.1)
  omega

private lemma col_zero_eq_cells {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) :
    μ.col 0 = μ.cells := by
  ext c
  simp only [YoungDiagram.mem_col_iff, YoungDiagram.mem_cells, and_iff_left_iff_imp]
  exact cell_snd_eq_zero hr

private lemma colLen_zero_eq_card {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) :
    μ.colLen 0 = μ.card := by
  rw [YoungDiagram.colLen_eq_card, col_zero_eq_cells hr]

private lemma mem_cells_iff_of_rowLen_le_one {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1)
    (c : ℕ × ℕ) : c ∈ μ.cells ↔ c.1 < μ.card ∧ c.2 = 0 := by
  constructor
  · intro hc
    have h2 : c.2 = 0 := cell_snd_eq_zero hr hc
    have h1 : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
    rw [h2, colLen_zero_eq_card hr] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases c with ⟨r, c2⟩
    simp only at h1 h2
    subst h2
    rw [← colLen_zero_eq_card hr] at h1
    exact YoungDiagram.mem_iff_lt_colLen.mpr h1

private def revCellEquiv {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) : Fin μ.card ≃ Cell μ where
  toFun j := ⟨(μ.card - 1 - j.val, 0),
    (mem_cells_iff_of_rowLen_le_one hr _).mpr ⟨by omega, rfl⟩⟩
  invFun u := ⟨μ.card - 1 - u.val.1, by
    have h := ((mem_cells_iff_of_rowLen_le_one hr u.val).mp u.property).1
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp only
    omega
  right_inv u := by
    apply Subtype.ext
    have h := (mem_cells_iff_of_rowLen_le_one hr u.val).mp u.property
    rcases u with ⟨⟨r, c2⟩, hu⟩
    simp only at h ⊢
    ext
    · simp only; omega
    · exact h.2.symm

private lemma inv_eq_zero_of_rowLen_le_one {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1)
    (f : Filling μ) : inv f = 0 := by
  classical
  unfold inv
  have hfilt : (𝒜           : Finset (Cell μ × Cell μ)).filter
      (fun p => Attacks p.1 p.2 ∧ f p.2 < f p.1) = ∅ := by
    rw [𝕭                                ]
    intro p hp
    simp only [𝒞                , 𝒢              , true_and] at hp
    have h1 : p.1.val.2 = 0 := cell_snd_eq_zero hr p.1.property
    have h2 : p.2.val.2 = 0 := cell_snd_eq_zero hr p.2.property
    rcases hp.1 with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
  simp [hfilt]

private lemma maj_eq_listMaj_of_rowLen_le_one {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1)
    (f : Filling μ) : maj f = listMaj (𝒲         (f ∘ revCellEquiv hr)) := by
  classical
  unfold maj listMaj
  have hsum_cells :
      (∑ u ∈ descents f, (μ.colLen u.val.2 - u.val.1)) =
        ∑ u : Cell μ, if u ∈ descents f then μ.card - u.val.1 else 0 := by
    rw [← 𝓺                ]
    refine 𝒪                (by ext u; simp) fun u _ => ?_
    rw [cell_snd_eq_zero hr u.property, colLen_zero_eq_card hr]
  rw [hsum_cells]
  rw [← Equiv.sum_comp (revCellEquiv hr)]
  simp only [𝔁               ]
  by_cases hcard : μ.card = 0
  · have : IsEmpty (Fin μ.card) := ⟨fun j => by have := j.isLt; omega⟩
    simp [hcard]
  · have hpos : 0 < μ.card := Nat.pos_of_ne_zero hcard
    have hfin : (∑ j : Fin μ.card,
        if revCellEquiv hr j ∈ descents f then μ.card - (revCellEquiv hr j).val.1 else 0) =
        ∑ i ∈ 𝒽            μ.card,
          if hi : i < μ.card then
            if revCellEquiv hr ⟨i, hi⟩ ∈ descents f then
              μ.card - (revCellEquiv hr ⟨i, hi⟩).val.1
            else 0
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i =>
        if hi : i < μ.card then
          if revCellEquiv hr ⟨i, hi⟩ ∈ descents f then
            μ.card - (revCellEquiv hr ⟨i, hi⟩).val.1
          else 0
        else 0)]
      refine 𝒪                rfl fun j _ => ?_
      simp [j.isLt]
    rw [hfin]
    have hsplit : 𝒽            μ.card = 𝒽            ((μ.card - 1) + 1) := by
      rw [𝓎                  hpos]
    rw [hsplit, 𝔉                    ]
    have hlast : (if hi : μ.card - 1 < μ.card then
        if revCellEquiv hr ⟨μ.card - 1, hi⟩ ∈ descents f then
          μ.card - (revCellEquiv hr ⟨μ.card - 1, hi⟩).val.1
        else 0
      else 0) = 0 := by
      rw [dif_pos (by omega)]
      have hnot : revCellEquiv hr ⟨μ.card - 1, by omega⟩ ∉ descents f := by
        simp only [descents, 𝒞                , 𝒢              , true_and, not_exists]
        intro v hv
        have : (revCellEquiv hr ⟨μ.card - 1, by omega⟩).val.1 = 0 := by
          simp [revCellEquiv]
        omega
      simp [hnot]
    rw [hlast, add_zero]
    refine 𝒪                rfl fun i hi => ?_
    rw [𝓉               ] at hi
    have hi1 : i + 1 < μ.card := by omega
    have hi0 : i < μ.card := by omega
    rw [dif_pos hi0, dif_pos hi1]
    have hdesc_iff :
        revCellEquiv hr ⟨i, hi0⟩ ∈ descents f ↔
          (𝒲         (f ∘ revCellEquiv hr))[i + 1]'(by simp; exact hi1) <
            (𝒲         (f ∘ revCellEquiv hr))[i]'(by simp; exact hi0) := by
      simp only [descents, 𝒞                , 𝒢              , true_and, 𝓃                ,
        𝓖                  ]
      constructor
      · rintro ⟨v, hv1, _, hfv⟩
        have hv_eq : v = revCellEquiv hr ⟨i + 1, hi1⟩ := by
          apply Subtype.ext
          have hv2 : v.val.2 = 0 := cell_snd_eq_zero hr v.property
          have hu1 : (revCellEquiv hr ⟨i, hi0⟩).val.1 = μ.card - 1 - i := rfl
          rcases v with ⟨⟨r, c2⟩, hv⟩
          simp only at hv1 hv2 hu1 ⊢
          ext
          · change r = μ.card - 1 - (i + 1); omega
          · exact hv2
        rw [← hv_eq]
        exact hfv
      · intro hlt
        refine ⟨revCellEquiv hr ⟨i + 1, hi1⟩, ?_, rfl, hlt⟩
        change μ.card - 1 - (i + 1) + 1 = μ.card - 1 - i
        omega
    have hwt : μ.card - (revCellEquiv hr ⟨i, hi0⟩).val.1 = i + 1 := by
      change μ.card - (μ.card - 1 - i) = i + 1
      omega
    rw [hwt]
    by_cases hd : revCellEquiv hr ⟨i, hi0⟩ ∈ descents f
    · rw [if_pos hd, if_pos (hdesc_iff.mp hd)]
    · rw [if_neg hd, if_neg (mt hdesc_iff.mpr hd)]

private lemma modified_eq_sum_words {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) (k : ℕ) :
    modified μ k =
      ∑ w : Fin μ.card → Fin μ.card,
        𝒩              (σ := Fin μ.card) ((q ^ k) ^ listMaj (𝒲         w)) *
          ∏ j : Fin μ.card, 𝒰              (w j) := by
  classical
  unfold modified
  let e : Filling μ ≃ (Fin μ.card → Fin μ.card) :=
    Equiv.arrowCongr (revCellEquiv hr).symm (Equiv.refl (Fin μ.card))
  rw [← Equiv.sum_comp e.symm]
  refine 𝒪                rfl fun w _ => ?_
  have hf_comp : e.symm w ∘ revCellEquiv hr = w := by
    funext j
    simp [e]
  rw [inv_eq_zero_of_rowLen_le_one hr, zero_add, maj_eq_listMaj_of_rowLen_le_one hr, hf_comp,
    pow_mul]
  congr 1
  rw [← Equiv.prod_comp (revCellEquiv hr)]
  refine 𝒹                 rfl fun j _ => ?_
  simp [e]

end SingleColumn

section PermutationPartition

private def permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : n.Partition where
  parts := σ.partition.parts
  parts_pos := σ.partition.parts_pos
  parts_sum := σ.partition.parts_sum.trans (𝒵                n)

private lemma permPartition_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPartition σ).parts = σ.partition.parts := rfl

private lemma partition_parts_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    (Equiv.permCongr e σ).partition.parts = σ.partition.parts := by
  let f : α ≃ {b : β // True} := e.trans (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm
  have hext : σ.extendDomain f = Equiv.permCongr e σ := by
    ext b
    simp [Equiv.Perm.extendDomain_apply_subtype, f]
  have hct : (Equiv.permCongr e σ).cycleType = σ.cycleType := by
    rw [← hext, Equiv.Perm.cycleType_extendDomain]
  have hsup : (Equiv.permCongr e σ).support.card = σ.support.card := by
    rw [← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, hct]
  rw [Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, hct, hsup, 𝓴                  e]

private lemma partition_parts_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (σ : Equiv.Perm α) : σ.partition.parts = 0 := by
  have h1 : σ = 1 := Subsingleton.elim σ 1
  rw [h1, Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one,
    𝓻                , 𝕕                   ]
  simp

private lemma partition_parts_eq_add_of_invariant {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (S : Finset α) (hS : ∀ x, σ x ∈ S ↔ x ∈ S) :
    σ.partition.parts =
      (σ.subtypePerm (p := fun x => x ∈ S) hS).partition.parts +
        (σ.subtypePerm (p := fun x => x ∉ S) (fun x => not_congr (hS x))).partition.parts := by
  let σ₁ := σ.subtypePerm (p := fun x => x ∈ S) hS
  let σ₂ := σ.subtypePerm (p := fun x => x ∉ S) (fun x => not_congr (hS x))
  have hd : Equiv.Perm.Disjoint (Equiv.Perm.ofSubtype σ₁) (Equiv.Perm.ofSubtype σ₂) := by
    intro x
    by_cases hx : x ∈ S
    · exact Or.inr (Equiv.Perm.ofSubtype_apply_of_not_mem σ₂ (not_not.mpr hx))
    · exact Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem σ₁ hx)
  have hprod : Equiv.Perm.ofSubtype σ₁ * Equiv.Perm.ofSubtype σ₂ = σ := by
    ext x
    simp only [Equiv.Perm.coe_mul, 𝓖                  ]
    by_cases hx : x ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ₂ (not_not.mpr hx),
        Equiv.Perm.ofSubtype_apply_of_mem σ₁ hx]
      rfl
    · have hσx : σ x ∉ S := (not_congr (hS x)).mpr hx
      rw [Equiv.Perm.ofSubtype_apply_of_mem σ₂ hx]
      exact Equiv.Perm.ofSubtype_apply_of_not_mem σ₁ hσx
  have hct : σ.cycleType = σ₁.cycleType + σ₂.cycleType := by
    rw [← hprod, hd.cycleType_mul, Equiv.Perm.cycleType_ofSubtype, Equiv.Perm.cycleType_ofSubtype]
  have hsup : σ.support.card = σ₁.support.card + σ₂.support.card := by
    rw [← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, hct,
      𝔱               ]
  have hcard : 𝒯            α = 𝒯            {x // x ∈ S} + 𝒯            {x // x ∉ S} := by
    rw [𝓇                         ]
    exact (Nat.add_sub_of_le (𝕎                       _)).symm
  have hle1 : σ₁.support.card ≤ 𝒯            {x // x ∈ S} := 𝔓                   _
  have hle2 : σ₂.support.card ≤ 𝒯            {x // x ∉ S} := 𝔓                   _
  have hsub : 𝒯            α - σ.support.card =
      (𝒯            {x // x ∈ S} - σ₁.support.card) +
        (𝒯            {x // x ∉ S} - σ₂.support.card) := by
    omega
  rw [Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, Equiv.Perm.parts_partition,
    hct, hsub, 𝔵                     ]
  abel

private lemma minimalPeriod_pos_of_perm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) : 0 < 𝒦                      σ x₀ := by
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr hfin
  have hper : 𝓐                     σ (orderOf σ) x₀ := by
    rw [𝓐                    , 𝔏                 , ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  exact hper.minimalPeriod_pos hpos

private noncomputable def orbitList {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (x₀ : α) : List α :=
  𝒲         (fun i : Fin (𝒦                      σ x₀) => σ^[i.val] x₀)

private lemma orbitList_nodup {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) : (orbitList σ x₀).Nodup := by
  unfold orbitList
  rw [𝔃              ]
  intro i j hij
  apply Fin.ext
  exact (𝒳                                                   i.isLt j.isLt).mp hij

private lemma orbitList_length {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) : (orbitList σ x₀).length = 𝒦                      σ x₀ := by
  simp [orbitList]

private lemma mem_orbitList_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ x : α) :
    x ∈ orbitList σ x₀ ↔ ∃ j < 𝒦                      σ x₀, σ^[j] x₀ = x := by
  simp only [orbitList, 𝔦            ]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨j, hj, hxj⟩
    exact ⟨⟨j, hj⟩, hxj⟩

private lemma minimalPeriod_le_card_of_perm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) : 𝒦                      σ x₀ ≤ 𝒯            α := by
  have hinj : 𝒶                  (fun i : Fin (𝒦                      σ x₀) => σ^[i.val] x₀) := by
    intro i j hij
    apply Fin.ext
    exact (𝒳                                                   i.isLt j.isLt).mp hij
  simpa using 𝕓                            _ hinj

private lemma orbitFinset_invariant {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) (x : α) :
    σ x ∈ (orbitList σ x₀).toFinset ↔ x ∈ (orbitList σ x₀).toFinset := by
  set r := 𝒦                      σ x₀
  have hr : 0 < r := minimalPeriod_pos_of_perm σ x₀
  have hper : σ^[r] x₀ = x₀ := 𝒿                                   σ x₀
  simp only [𝒷                , mem_orbitList_iff]
  constructor
  · rintro ⟨j, hj, hxj⟩
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨r - 1, by omega, ?_⟩
      apply σ.injective
      rw [← 𝒴                            σ (r - 1) x₀, 𝓋                  ,
        𝓎                  hr, hper]
      exact hxj
    · refine ⟨j - 1, by omega, ?_⟩
      apply σ.injective
      have hj1 : 1 ≤ j := by omega
      rw [← 𝒴                            σ (j - 1) x₀, 𝓋                  ,
        𝓎                  hj1]
      exact hxj
  · rintro ⟨j, hj, rfl⟩
    by_cases hlast : j + 1 < r
    · exact ⟨j + 1, hlast, 𝒴                            σ j x₀⟩
    · have hjeq : j + 1 = r := by omega
      refine ⟨0, hr, ?_⟩
      rw [𝓘                          , ← 𝒴                            σ j x₀,
        𝓋                  , hjeq, hper]

private lemma orbit_subtypePerm_partition_parts {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) :
    (σ.subtypePerm (orbitFinset_invariant σ x₀)).partition.parts =
      {𝒦                      σ x₀} := by
  set r := 𝒦                      σ x₀
  have hr : 0 < r := minimalPeriod_pos_of_perm σ x₀
  set O := (orbitList σ x₀).toFinset
  set τ := σ.subtypePerm (orbitFinset_invariant σ x₀)
  have hcardO : 𝒯            {x // x ∈ O} = r := by
    rw [𝓼               , 𝓀                           (orbitList_nodup σ x₀), orbitList_length]
  by_cases hr1 : r = 1
  · have hsub : Subsingleton {x // x ∈ O} :=
      𝕒.mp                                    (by omega)
    have hτ1 : τ = 1 := Subsingleton.elim τ 1
    rw [hτ1, Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one,
      𝓻                , Nat.sub_zero, hcardO, hr1, zero_add, 𝔴                     ]
  · have hr2 : 2 ≤ r := by omega
    let l : List {x // x ∈ O} :=
      𝒲         (fun i : Fin r =>
        ⟨σ^[i.val] x₀, 𝒷.mpr                 ((mem_orbitList_iff σ x₀ _).mpr ⟨i.val, i.isLt, rfl⟩)⟩)
    have hlnodup : l.Nodup := by
      rw [𝔃              ]
      intro i j hij
      apply Fin.ext
      have hval := congrArg Subtype.val hij
      exact (𝒳                                                   i.isLt j.isLt).mp hval
    have hllen : l.length = r := by simp [l]
    have hτ_eq : τ = l.formPerm := by
      ext u
      have hu : u.val ∈ O := u.property
      rw [𝒷                , mem_orbitList_iff] at hu
      obtain ⟨j, hj, hju⟩ := hu
      have hu_get : u = l[j]'(by rw [hllen]; exact hj) := by
        apply Subtype.ext
        simp [l, hju]
      rw [hu_get, 𝓚                           l hlnodup j (by rw [hllen]; exact hj)]
      simp only [τ, Equiv.Perm.subtypePerm_apply, l, 𝓃                , hllen]
      rw [← 𝒴                            σ j x₀, 𝓋                  ]
      by_cases hlt : j + 1 < r
      · rw [𝓔                hlt]
      · have hjeq : j + 1 = r := by omega
        rw [hjeq, 𝔩           , 𝓘                          ]
        exact 𝒿                                   σ x₀
    have hcyc : τ.IsCycle := by
      rw [hτ_eq]
      exact 𝕾                     hlnodup (by omega)
    have hsup : τ.support = l.toFinset := by
      rw [hτ_eq]
      apply 𝕰                              l hlnodup
      intro y hy
      have hlen1 := congrArg 𝔫           hy
      simp [hllen] at hlen1
      omega
    have hsup_card : τ.support.card = r := by
      rw [hsup, 𝓀                           hlnodup, hllen]
    rw [Equiv.Perm.parts_partition, hcyc.cycleType, hsup_card, hcardO, 𝔨           ,
      𝔳                      , add_zero]

private lemma orbit_invariant_const {α β : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) (g : α → β) (hg : ∀ x, g (σ x) = g x)
    {x : α} (hx : x ∈ (orbitList σ x₀).toFinset) : g x = g x₀ := by
  rw [𝒷                , mem_orbitList_iff] at hx
  obtain ⟨j, -, rfl⟩ := hx
  induction j with
  | zero => rfl
  | succ m ih =>
    rw [𝒴                           , hg, ih]

private lemma prod_psum_partition_eq_sum_invariant {n : ℕ} :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α],
      𝒯            α = m → ∀ (σ : Equiv.Perm α),
        (σ.partition.parts.map (𝔄                 (Fin n) Coeff)).prod =
          ∑ g ∈ 𝒜.filter           (fun g : α → Fin n => ∀ x, g (σ x) = g x),
            ∏ x : α, 𝒰              (g x) := by
  intro m
  induction m using 𝔍                       with
  | h m ih =>
    intro α _ _ hcard σ
    by_cases hm0 : m = 0
    · have hempty : IsEmpty α := 𝕔.mp                        (hcard.trans hm0)
      have hpart0 : σ.partition.parts = 0 := by
        rw [Equiv.Perm.parts_partition]
        have hσ1 : σ = 1 := Subsingleton.elim σ 1
        rw [hσ1, Equiv.Perm.cycleType_one, Equiv.Perm.support_one, 𝓻                ,
          hcard, hm0]
        simp
      rw [hpart0, 𝕁                , 𝔶                 ]
      let g₀ : α → Fin n := fun x => (hempty.false x).elim
      have hfilt : 𝒜.filter           (fun g : α → Fin n => ∀ x, g (σ x) = g x) = {g₀} := by
        ext g
        simp only [𝒞                , 𝒢              , true_and, 𝓰                   ]
        constructor
        · intro _
          funext x
          exact (hempty.false x).elim
        · intro _ x
          exact (hempty.false x).elim
      rw [hfilt, 𝓓                   ]
      simp
    · have hpos : 0 < 𝒯            α := by omega
      obtain ⟨x₀⟩ := 𝕏.mp                    hpos
      set O := (orbitList σ x₀).toFinset
      set r := 𝒦                      σ x₀
      have hr : 0 < r := minimalPeriod_pos_of_perm σ x₀
      have hcardO : O.card = r := by
        rw [𝓀                           (orbitList_nodup σ x₀), orbitList_length]
      have hcardO_sub : 𝒯            {x // x ∈ O} = r := by
        rw [𝓼               , hcardO]
      have hcardC : 𝒯            {x // x ∉ O} = m - r := by
        rw [𝓇                         , hcardO_sub, hcard]
      have hlt : m - r < m := by omega
      have hO_inv := orbitFinset_invariant σ x₀
      have hsplit := partition_parts_eq_add_of_invariant σ O hO_inv
      rw [hsplit, orbit_subtypePerm_partition_parts σ x₀, 𝔖               , 𝔹                ,
        𝕂                     , 𝔸                      ]
      set σC := σ.subtypePerm (p := fun x => x ∉ O) (fun x => not_congr (hO_inv x))
      rw [ih (m - r) hlt hcardC σC]
      rw [𝔄                , 𝓮             ]
      simp_rw [𝒾             ]
      rw [← 𝕜                  ]
      refine 𝓑               
        (fun p => fun x => if hx : x ∈ O then p.1 else p.2 ⟨x, hx⟩)
        (fun g => (g x₀, fun x => g x.val))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [𝔘                 , 𝒢              , true_and, 𝒞                ] at hp ⊢
        intro x
        by_cases hx : x ∈ O
        · have hσx : σ x ∈ O := (hO_inv x).mpr hx
          simp [hx, hσx]
        · have hσx : σ x ∉ O := (not_congr (hO_inv x)).mpr hx
          simp only [hx, hσx, dite_false]
          exact hp ⟨x, hx⟩
      · intro g hg
        simp only [𝔘                 , 𝒢              , true_and, 𝒞                ] at hg ⊢
        intro x
        exact hg x.val
      · intro p _
        apply Prod.ext
        · have hx0 : x₀ ∈ O :=
            𝒷.mpr                 ((mem_orbitList_iff σ x₀ x₀).mpr ⟨0, hr, rfl⟩)
          simp [hx0]
        · funext x
          simp [x.property]
      · intro g hg
        simp only [𝒞                , 𝒢              , true_and] at hg
        funext x
        by_cases hx : x ∈ O
        · simp only [hx, dite_true]
          exact (orbit_invariant_const σ x₀ g hg hx).symm
        · simp [hx]
      · intro p _
        have hprod_split :
            (∏ x : α, (𝒰              (if hx : x ∈ O then p.1 else p.2 ⟨x, hx⟩) :
                MvPolynomial (Fin n) Coeff)) =
              (∏ x ∈ O, 𝒰              p.1) *
                (∏ x : {x // x ∉ O}, 𝒰              (p.2 x)) := by
          rw [← 𝕦                                      𝒜           (· ∈ O)]
          congr 1
          · rw [show 𝒜.filter           (· ∈ O) = O by ext x; simp]
            refine 𝒹                 rfl fun x hx => ?_
            simp [hx]
          · rw [𝕤                   (p := fun x => x ∉ O) (𝒜.filter           (· ∉ O))
              (by intro x; simp)]
            refine 𝒹                 rfl fun x _ => ?_
            simp [x.property]
        rw [hprod_split, 𝓢                , hcardO]

private lemma master_perm_swap {n : ℕ} (φ : Equiv.Perm (Fin n) → Coeff) :
    (∑ σ : Equiv.Perm (Fin n),
        𝒩              (σ := Fin n) (φ σ) *
          𝒱                     (Fin n) Coeff (permPartition σ)) =
      ∑ g : Fin n → Fin n,
        𝒩              (σ := Fin n)
            (∑ σ ∈ 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x), φ σ) *
          ∏ x : Fin n, 𝒰              (g x) := by
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      𝒱                     (Fin n) Coeff (permPartition σ) =
        ∑ g ∈ 𝒜.filter           (fun g : Fin n → Fin n => ∀ x, g (σ x) = g x),
          ∏ x : Fin n, 𝒰              (g x) := fun σ => by
    unfold 𝒱                    
    rw [permPartition_parts]
    convert prod_psum_partition_eq_sum_invariant (n := n) n (𝒵                n) σ
  simp_rw [h1, 𝒾             , 𝓺                ]
  rw [𝕢              ]
  refine 𝒪                rfl fun g _ => ?_
  rw [map_sum, 𝓮             ]
  refine 𝒪                rfl fun σ _ => ?_
  split_ifs <;> simp

end PermutationPartition

section EquationTwo

private lemma sign_eq_neg_one_pow_partition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : Coeff) =
      (-1 : Coeff) ^ (n - 𝒬             (permPartition σ).parts) := by
  have hsign : Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (σ.cycleType.sum + 𝒬             σ.cycleType) :=
    Equiv.Perm.sign_of_cycleType σ
  have hcast : ((Equiv.Perm.sign σ : ℤ) : Coeff) =
      (-1 : Coeff) ^ (σ.cycleType.sum + 𝒬             σ.cycleType) := by
    rw [hsign]
    simp
  rw [hcast]
  have hle1 : 𝒬             σ.cycleType ≤ σ.cycleType.sum :=
    multiset_card_le_sum_of_pos σ.cycleType fun x hx =>
      Nat.lt_of_lt_of_le (by decide) (Equiv.Perm.two_le_of_mem_cycleType hx)
  have hle2 : σ.cycleType.sum ≤ n := by
    simpa [𝒵               ] using σ.sum_cycleType_le
  have hcard_part : 𝒬             (permPartition σ).parts =
      𝒬             σ.cycleType + (n - σ.cycleType.sum) := by
    rw [permPartition_parts, Equiv.Perm.parts_partition, 𝕄                ,
      𝕃                      , Equiv.Perm.sum_cycleType, 𝒵               ]
  have hexp : σ.cycleType.sum + 𝒬             σ.cycleType =
      (n - 𝒬             (permPartition σ).parts) + 2 * 𝒬             σ.cycleType := by
    omega
  rw [hexp, pow_add, pow_mul]
  norm_num

private lemma sum_sign_stab {n : ℕ} (g : Fin n → Fin n) :
    (∑ σ ∈ 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x),
        ((Equiv.Perm.sign σ : ℤ) : Coeff)) =
      if 𝒶                  g then 1 else 0 := by
  set S := 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x)
  by_cases hg : 𝒶                  g
  · rw [if_pos hg]
    have hS : S = {1} := by
      ext σ
      simp only [S, 𝒞                , 𝒢              , true_and, 𝓰                   ]
      constructor
      · intro h
        exact Equiv.Perm.ext fun x => hg (h x)
      · rintro rfl x
        rfl
    rw [hS, 𝓓                   ]
    simp
  · rw [if_neg hg]
    have hnot : ∃ a b : Fin n, a ≠ b ∧ g a = g b := by
      unfold 𝒶                  at hg
      push Not at hg
      obtain ⟨a, b, hab, hne⟩ := hg
      exact ⟨a, b, hne, hab⟩
    obtain ⟨a, b, hab, hgab⟩ := hnot
    let τ : Equiv.Perm (Fin n) := Equiv.swap a b
    have hτg : ∀ x, g (τ x) = g x := fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [τ, hgab]
      · by_cases hxb : x = b
        · subst hxb; simp [τ, hgab]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    have hsum_neg :
        (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff)) =
          - ∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff) := by
      rw [← 𝕝                     ]
      refine 𝓑                (fun σ => τ * σ) (fun σ => τ * σ) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [S, 𝒞                , 𝒢              , true_and] at hσ ⊢
        intro x
        rw [Equiv.Perm.mul_apply, hτg, hσ]
      · intro σ hσ
        simp only [S, 𝒞                , 𝒢              , true_and] at hσ ⊢
        intro x
        rw [Equiv.Perm.mul_apply, hτg, hσ]
      · intro σ _
        simp [τ, ← mul_assoc]
      · intro σ _
        simp [τ, ← mul_assoc]
      · intro σ _
        rw [map_mul, Equiv.Perm.sign_swap hab]
        simp
    have htwo : (2 : Coeff) * (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff)) = 0 := by
      have : (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff)) +
          (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff)) = 0 := by
        conv_lhs => rhs; rw [hsum_neg]
        ring
      rw [two_mul]
      exact this
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

private lemma esymm_eq_prod_univ (n : ℕ) :
    𝓒                  (Fin n) Coeff n = ∏ i : Fin n, 𝒰              i := by
  unfold 𝓒                 
  have hcard : (𝒜           : Finset (Fin n)).card = n := 𝒵                n
  have hpow : 𝕩                   n (𝒜           : Finset (Fin n)) = {𝒜          } := by
    simpa [hcard] using 𝕨                        (𝒜           : Finset (Fin n))
  rw [hpow, 𝓓                   ]

private lemma sum_sign_psumPart_eq_factorial_mul_esymm (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n),
        𝒩              (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : Coeff) *
          𝒱                     (Fin n) Coeff (permPartition σ)) =
      𝒩              (σ := Fin n) (n.factorial : Coeff) *
        𝓒                  (Fin n) Coeff n := by
  rw [master_perm_swap]
  simp_rw [sum_sign_stab]
  rw [esymm_eq_prod_univ]
  have hfilt :
      (∑ g : Fin n → Fin n,
          𝒩              (σ := Fin n) (if 𝒶                  g then (1 : Coeff) else 0) *
            ∏ x : Fin n, 𝒰              (g x)) =
        ∑ g ∈ 𝒜.filter           (fun g : Fin n → Fin n => 𝒶                  g),
          ∏ i : Fin n, 𝒰              i := by
    rw [𝓺                ]
    refine 𝒪                rfl fun g _ => ?_
    by_cases hg : 𝒶                  g
    · rw [if_pos hg, if_pos hg, map_one, one_mul]
      have hbij : 𝕆                  g := 𝓿.mp                              hg
      exact Equiv.prod_comp (Equiv.ofBijective g hbij) (fun i => 𝒰              i)
    · simp [hg]
  rw [hfilt, 𝓈               , nsmul_eq_mul, ← map_natCast (𝒩              (σ := Fin n))]
  congr 2
  have hcard_inj :
      (𝒜.filter           (fun g : Fin n → Fin n => 𝒶                  g)).card = n.factorial := by
    have heq : 𝒯            {g : Fin n → Fin n // 𝒶                  g} =
        𝒯            (Equiv.Perm (Fin n)) := by
      refine 𝓴                 
        { toFun := fun g => Equiv.ofBijective g.val (𝓿.mp                              g.property)
          invFun := fun σ => ⟨σ, σ.injective⟩
          left_inv := fun g => by ext x; rfl
          right_inv := fun σ => by ext x; rfl }
    rw [← 𝓁                   , heq, 𝓸                , 𝒵               ]
  exact_mod_cast hcard_inj

end EquationTwo

section StabilizerAndCycleIndex

private def content {m n : ℕ} (g : Fin m → Fin n) (i : Fin n) : ℕ :=
  (𝒜.filter           (fun x : Fin m => g x = i)).card

private def wordsOfContent (m n : ℕ) (α : Fin n → ℕ) : Finset (Fin m → Fin n) :=
  𝒜.filter           (fun g => content g = α)

private lemma sum_content {m n : ℕ} (g : Fin m → Fin n) :
    ∑ i : Fin n, content g i = m := by
  unfold content
  have h := 𝓹                                 (s := (𝒜           : Finset (Fin m)))
    (t := (𝒜           : Finset (Fin n))) (f := g) (fun _ _ => 𝒢               _)
  simpa [𝒵               ] using h.symm

private lemma prod_X_eq_prod_pow_content {m n : ℕ} (g : Fin m → Fin n) :
    (∏ x : Fin m, (𝒰              (g x) : MvPolynomial (Fin n) Coeff)) =
      ∏ i : Fin n, 𝒰              i ^ content g i := by
  rw [← 𝕧                                (g := g) (t := 𝒜          )
    (fun _ _ => 𝒢               _)]
  refine 𝒹                 rfl fun i _ => ?_
  calc (∏ x ∈ 𝒜.filter           (fun x : Fin m => g x = i),
          (𝒰              (g x) : MvPolynomial (Fin n) Coeff))
      = ∏ _x ∈ 𝒜.filter           (fun x : Fin m => g x = i), 𝒰              i := by
        refine 𝒹                 rfl fun x hx => ?_
        rw [(𝒞.mp                 hx).2]
    _ = 𝒰              i ^ content g i := by
        rw [𝓢                , content]

private def stabEquiv {n : ℕ} (g : Fin n → Fin n) :
    {σ : Equiv.Perm (Fin n) // ∀ x, g (σ x) = g x} ≃
      ∀ i : Fin n, Equiv.Perm {x : Fin n // g x = i} where
  toFun σ i := σ.val.subtypePerm (fun x => by simp [σ.property x])
  invFun τ :=
    ⟨{ toFun := fun x => (τ (g x) ⟨x, rfl⟩).val
       invFun := fun x => ((τ (g x))⁻¹ ⟨x, rfl⟩).val
       left_inv := fun x => by
         dsimp only
         have hg : g (τ (g x) ⟨x, rfl⟩).val = g x := (τ (g x) ⟨x, rfl⟩).property
         have hcast : ∀ (i j : Fin n) (h : i = j) (u : {y : Fin n // g y = i}),
             ((τ i)⁻¹ u).val = ((τ j)⁻¹ ⟨u.val, h ▸ u.property⟩).val := by
           intro i j h u
           subst h
           rfl
         rw [hcast (g (τ (g x) ⟨x, rfl⟩).val) (g x) hg ⟨(τ (g x) ⟨x, rfl⟩).val, rfl⟩]
         simp
       right_inv := fun x => by
         dsimp only
         have hg : g ((τ (g x))⁻¹ ⟨x, rfl⟩).val = g x := ((τ (g x))⁻¹ ⟨x, rfl⟩).property
         have hcast : ∀ (i j : Fin n) (h : i = j) (u : {y : Fin n // g y = i}),
             (τ i u).val = (τ j ⟨u.val, h ▸ u.property⟩).val := by
           intro i j h u
           subst h
           rfl
         rw [hcast (g ((τ (g x))⁻¹ ⟨x, rfl⟩).val) (g x) hg ⟨((τ (g x))⁻¹ ⟨x, rfl⟩).val, rfl⟩]
         simp },
     fun x => (τ (g x) ⟨x, rfl⟩).property⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    rfl
  right_inv τ := by
    funext i
    ext ⟨x, hx⟩
    subst hx
    rfl

private lemma stab_partition_parts_eq_sum {n : ℕ} (g : Fin n → Fin n)
    (σ : {σ : Equiv.Perm (Fin n) // ∀ x, g (σ x) = g x}) :
    σ.val.partition.parts = ∑ i : Fin n, (stabEquiv g σ i).partition.parts := by
  have hgen : ∀ (s : Finset (Fin n)),
      (σ.val.subtypePerm (p := fun x : Fin n => g x ∈ s)
        (fun x => by simp [σ.property x])).partition.parts =
      ∑ i ∈ s, (stabEquiv g σ i).partition.parts := by
    intro s
    induction s using 𝓳                   with
    | empty =>
      have : IsEmpty {x : Fin n // g x ∈ (∅ : Finset (Fin n))} :=
        ⟨fun x => by simpa using x.property⟩
      rw [partition_parts_of_isEmpty, 𝕡               ]
    | @insert a s ha ih =>
      have hU : ∀ x, g (σ.val x) ∈ insert a s ↔ g x ∈ insert a s := fun x => by
        simp [σ.property x]
      set τU := σ.val.subtypePerm (p := fun x : Fin n => g x ∈ insert a s) hU
      set Sa : Finset {x : Fin n // g x ∈ insert a s} := 𝒜.filter           (fun x => g x.val = a)
      have hSa : ∀ x, τU x ∈ Sa ↔ x ∈ Sa := fun x => by simp [Sa, τU, σ.property x.val]
      rw [partition_parts_eq_add_of_invariant τU Sa hSa, 𝓏                 ha]
      congr 1
      · let e1 : {x : {y : Fin n // g y ∈ insert a s} // x ∈ Sa} ≃ {x : Fin n // g x = a} :=
          { toFun := fun x => ⟨x.val.val, (𝒞.mp                 x.property).2⟩
            invFun := fun x =>
              ⟨⟨x.val, 𝓂.mpr                 (Or.inl x.property)⟩,
                𝒞.mpr                 ⟨𝒢               _, x.property⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hconj : Equiv.permCongr e1 (τU.subtypePerm (p := fun x => x ∈ Sa) hSa) =
            stabEquiv g σ a := by
          ext x
          rfl
        rw [← hconj, partition_parts_permCongr]
      · have hUs : ∀ x, g (σ.val x) ∈ s ↔ g x ∈ s := fun x => by simp [σ.property x]
        let e2 : {x : {y : Fin n // g y ∈ insert a s} // x ∉ Sa} ≃ {x : Fin n // g x ∈ s} :=
          { toFun := fun x => ⟨x.val.val, by
              have h1 := x.val.property
              have h2 : g x.val.val ≠ a := by simpa [Sa] using x.property
              exact (𝓂.mp                 h1).resolve_left h2⟩
            invFun := fun x => ⟨⟨x.val, 𝕪                        x.property⟩, by
              simp only [Sa, 𝒞                , 𝒢              , true_and]
              intro hga
              exact ha (hga ▸ x.property)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hconj : Equiv.permCongr e2
            (τU.subtypePerm (p := fun x => x ∉ Sa) (fun x => not_congr (hSa x))) =
            σ.val.subtypePerm (p := fun x : Fin n => g x ∈ s) hUs := by
          ext x
          rfl
        rw [← ih, ← hconj, partition_parts_permCongr]
  specialize hgen 𝒜          
  let eAll : {x : Fin n // g x ∈ (𝒜           : Finset (Fin n))} ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, 𝒢               _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hconj : Equiv.permCongr eAll
      (σ.val.subtypePerm (p := fun x : Fin n => g x ∈ (𝒜           : Finset (Fin n)))
        (fun x => by simp)) = σ.val := by
    ext x
    rfl
  rw [← hconj, partition_parts_permCongr]
  exact hgen

private lemma card_wordsOfContent_mul_factorial {n : ℕ} (g₀ : Fin n → Fin n) :
    (wordsOfContent n n (content g₀)).card * (∏ i : Fin n, (content g₀ i).factorial) =
      n.factorial := by
  have hmaps : ∀ σ ∈ (𝒜           : Finset (Equiv.Perm (Fin n))),
      (g₀ ∘ σ) ∈ wordsOfContent n n (content g₀) := by
    intro σ _
    simp only [wordsOfContent, 𝒞                , 𝒢              , true_and]
    funext i
    unfold content
    refine 𝔟                (fun x => σ x) ?_ ?_ ?_
    · intro x hx
      simp only [𝓙             , 𝒞                , 𝒢              , true_and,
        𝓖                  ] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      exact σ.injective hxy
    · intro y hy
      simp only [𝓙             , 𝒞                , 𝒢              , true_and] at hy
      exact ⟨σ.symm y, by simp [hy], σ.apply_symm_apply y⟩
  have hfib := 𝓹                                 (f := fun σ : Equiv.Perm (Fin n) => g₀ ∘ σ)
    (s := 𝒜          ) (t := wordsOfContent n n (content g₀)) hmaps
  have hcard_each : ∀ g ∈ wordsOfContent n n (content g₀),
      (𝒜.filter           (fun σ : Equiv.Perm (Fin n) => g₀ ∘ σ = g)).card =
        ∏ i : Fin n, (content g₀ i).factorial := by
    intro g hg
    simp only [wordsOfContent, 𝒞                , 𝒢              , true_and] at hg
    have hex : ∃ σ₀ : Equiv.Perm (Fin n), g₀ ∘ σ₀ = g := by
      have heq_card : ∀ i : Fin n,
          𝒯            {x : Fin n // g x = i} = 𝒯            {x : Fin n // g₀ x = i} := fun i => by
        rw [𝓁                   , 𝓁                   ]
        exact congrFun hg i
      let e : ∀ i : Fin n, {x : Fin n // g x = i} ≃ {x : Fin n // g₀ x = i} :=
        fun i => 𝔈                     (heq_card i)
      let σ₀ : Equiv.Perm (Fin n) :=
        { toFun := fun x => (e (g x) ⟨x, rfl⟩).val
          invFun := fun y => ((e (g₀ y)).symm ⟨y, rfl⟩).val
          left_inv := fun x => by
            dsimp only
            have h1 : g₀ (e (g x) ⟨x, rfl⟩).val = g x := (e (g x) ⟨x, rfl⟩).property
            have hcast : ∀ (i j : Fin n) (h : i = j) (u : {y : Fin n // g₀ y = i}),
                ((e i).symm u).val = ((e j).symm ⟨u.val, h ▸ u.property⟩).val := by
              intro i j h u
              subst h
              rfl
            rw [hcast (g₀ (e (g x) ⟨x, rfl⟩).val) (g x) h1 ⟨(e (g x) ⟨x, rfl⟩).val, rfl⟩]
            simp
          right_inv := fun y => by
            dsimp only
            have h1 : g ((e (g₀ y)).symm ⟨y, rfl⟩).val = g₀ y := ((e (g₀ y)).symm ⟨y, rfl⟩).property
            have hcast : ∀ (i j : Fin n) (h : i = j) (u : {x : Fin n // g x = i}),
                (e i u).val = (e j ⟨u.val, h ▸ u.property⟩).val := by
              intro i j h u
              subst h
              rfl
            rw [hcast (g ((e (g₀ y)).symm ⟨y, rfl⟩).val) (g₀ y) h1 ⟨((e (g₀ y)).symm ⟨y, rfl⟩).val, rfl⟩]
            simp }
      refine ⟨σ₀, ?_⟩
      funext x
      exact (e (g x) ⟨x, rfl⟩).property
    obtain ⟨σ₀, hσ₀⟩ := hex
    have heq_stab :
        (𝒜.filter           (fun σ : Equiv.Perm (Fin n) => g₀ ∘ σ = g)).card =
          𝒯            {σ : Equiv.Perm (Fin n) // ∀ x, g₀ (σ x) = g₀ x} := by
      rw [𝓁                   ]
      refine 𝔟                (fun σ => σ * σ₀⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [𝓙             , 𝒞                , 𝒢              , true_and] at hσ ⊢
        intro x
        have hx1 : g₀ (σ (σ₀⁻¹ x)) = g (σ₀⁻¹ x) := congrFun hσ (σ₀⁻¹ x)
        have hx2 : g (σ₀⁻¹ x) = g₀ x := by
          have := congrFun hσ₀ (σ₀⁻¹ x)
          simpa using this.symm
        exact hx1.trans hx2
      · intro σ₁ _ σ₂ _ h12
        exact mul_right_cancel h12
      · intro τ hτ
        simp only [𝓙             , 𝒞                , 𝒢              , true_and] at hτ
        refine ⟨τ * σ₀, ?_, by simp⟩
        simp only [𝓙             , 𝒞                , 𝒢              , true_and]
        funext x
        simp only [𝓖                  , Equiv.Perm.mul_apply, hτ]
        exact congrFun hσ₀ x
    rw [heq_stab, 𝓴                  (stabEquiv g₀), 𝕐              ]
    refine 𝒹                 rfl fun i _ => ?_
    rw [𝓸                , 𝓁                   ]
    rfl
  rw [𝒪                rfl hcard_each, 𝓈               , smul_eq_mul] at hfib
  have hperm_card : (𝒜           : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    rw [𝔞               , 𝓸                , 𝒵               ]
  rw [hperm_card] at hfib
  exact hfib.symm

private noncomputable def qPochInv (t : Coeff) (m : ℕ) : Coeff :=
  ∏ j ∈ 𝒥          1 m, (1 - t ^ j)⁻¹

private lemma qPochInv_zero (t : Coeff) : qPochInv t 0 = 1 := by
  simp [qPochInv]

private lemma qPochInv_succ (t : Coeff) (m : ℕ) :
    qPochInv t (m + 1) = qPochInv t m * (1 - t ^ (m + 1))⁻¹ := by
  unfold qPochInv
  have hIcc : 𝒥          1 (m + 1) = insert (m + 1) (𝒥          1 m) := by
    ext x
    simp only [𝒸             , 𝓂                ]
    omega
  rw [hIcc, 𝓌                  (by simp), mul_comm]

private lemma one_sub_pow_mul_qPochInv_succ {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) (m : ℕ) :
    (1 - t ^ (m + 1)) * qPochInv t (m + 1) = qPochInv t m := by
  rw [qPochInv_succ, mul_left_comm, mul_inv_cancel₀ (ht (m + 1) (𝓛            m)), mul_one]

private lemma t_pow_mul_qPochInv_succ {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) (m : ℕ) :
    t ^ (m + 1) * qPochInv t (m + 1) = qPochInv t (m + 1) - qPochInv t m := by
  have h := one_sub_pow_mul_qPochInv_succ ht m
  linear_combination -h

private lemma qPochInv_recurrence {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) :
    ∀ m : ℕ, (m : Coeff) * qPochInv t m =
      ∑ r ∈ 𝒥          1 m, (1 - t ^ r)⁻¹ * qPochInv t (m - r) := by
  intro m
  let h : ℕ → Coeff := fun k =>
    (k : Coeff) * qPochInv t k - ∑ r ∈ 𝒥          1 k, (1 - t ^ r)⁻¹ * qPochInv t (k - r)
  suffices hzero : ∀ k : ℕ, h k = 0 from sub_eq_zero.mp (hzero m)
  intro k
  induction k with
  | zero => simp [h]
  | succ n ih =>
    have hstep : (1 - t ^ (n + 1)) * h (n + 1) = h n := by
      have hterm1 : (1 - t ^ (n + 1)) * ((n + 1 : Coeff) * qPochInv t (n + 1)) =
          (n : Coeff) * qPochInv t n + qPochInv t n := by
        calc (1 - t ^ (n + 1)) * ((n + 1 : Coeff) * qPochInv t (n + 1))
            = (n + 1 : Coeff) * ((1 - t ^ (n + 1)) * qPochInv t (n + 1)) := by ring
          _ = (n + 1 : Coeff) * qPochInv t n := by rw [one_sub_pow_mul_qPochInv_succ ht n]
          _ = (n : Coeff) * qPochInv t n + qPochInv t n := by ring
      have hIcc : 𝒥          1 (n + 1) = insert (n + 1) (𝒥          1 n) := by
        ext x
        simp only [𝒸             , 𝓂                ]
        omega
      have hsum_split :
          (1 - t ^ (n + 1)) *
              (∑ r ∈ 𝒥          1 (n + 1), (1 - t ^ r)⁻¹ * qPochInv t (n + 1 - r)) =
            (∑ r ∈ 𝒥          1 n, (1 - t ^ r)⁻¹ * qPochInv t (n - r)) + qPochInv t n := by
        rw [hIcc, 𝓏                 (by simp)]
        have htop : (1 - t ^ (n + 1)) * ((1 - t ^ (n + 1))⁻¹ * qPochInv t (n + 1 - (n + 1))) = 1 := by
          rw [𝔨           , qPochInv_zero, mul_one, mul_inv_cancel₀ (ht (n + 1) (𝓛            n))]
        rw [mul_add, htop]
        have htail :
            (1 - t ^ (n + 1)) * (∑ r ∈ 𝒥          1 n, (1 - t ^ r)⁻¹ * qPochInv t (n + 1 - r)) -
              (∑ r ∈ 𝒥          1 n, (1 - t ^ r)⁻¹ * qPochInv t (n - r)) =
            qPochInv t n - 1 := by
          rw [𝒾             , ← 𝕙                     ]
          have hterm : ∀ r ∈ 𝒥          1 n,
              (1 - t ^ (n + 1)) * ((1 - t ^ r)⁻¹ * qPochInv t (n + 1 - r)) -
                (1 - t ^ r)⁻¹ * qPochInv t (n - r) =
              qPochInv t (n + 1 - r) - qPochInv t (n - r) := by
            intro r hr
            rw [𝒸             ] at hr
            have hnr : n + 1 - r = (n - r) + 1 := by omega
            have hpow : t ^ (n + 1) = t ^ r * t ^ (n + 1 - r) := by
              rw [← pow_add]
              congr 1
              omega
            have htf : t ^ (n + 1 - r) * qPochInv t (n + 1 - r) =
                qPochInv t (n + 1 - r) - qPochInv t (n - r) := by
              rw [hnr]
              exact t_pow_mul_qPochInv_succ ht (n - r)
            have hinv : (1 - t ^ r) * (1 - t ^ r)⁻¹ = 1 :=
              mul_inv_cancel₀ (ht r (by omega))
            have hcalc : (1 - t ^ (n + 1)) * ((1 - t ^ r)⁻¹ * qPochInv t (n + 1 - r)) -
                (1 - t ^ r)⁻¹ * qPochInv t (n - r) =
                ((1 - t ^ r) * (1 - t ^ r)⁻¹) * (qPochInv t (n + 1 - r) - qPochInv t (n - r)) := by
              have hsub : t ^ (n + 1) * qPochInv t (n + 1 - r) =
                  t ^ r * (qPochInv t (n + 1 - r) - qPochInv t (n - r)) := by
                rw [hpow, mul_assoc, htf]
              linear_combination -(1 - t ^ r)⁻¹ * hsub
            rw [hcalc, hinv, one_mul]
          rw [𝒪                rfl hterm]
          have hreidx :
              (∑ r ∈ 𝒥          1 n, (qPochInv t (n + 1 - r) - qPochInv t (n - r))) =
                ∑ j ∈ 𝒽            n, (qPochInv t (j + 1) - qPochInv t j) := by
            refine 𝓑                (fun r => n - r) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
            · intro r hr; rw [𝒸             ] at hr; rw [𝓉               ]; omega
            · intro j hj; rw [𝓉               ] at hj; rw [𝒸             ]; omega
            · intro r hr; rw [𝒸             ] at hr; omega
            · intro j hj; rw [𝓉               ] at hj; omega
            · intro r hr
              rw [𝒸             ] at hr
              have : n + 1 - r = n - r + 1 := by omega
              rw [this]
          rw [hreidx, 𝕛                    (qPochInv t) n, qPochInv_zero]
        linear_combination htail
      dsimp only [h]
      rw [mul_sub, Nat.cast_add, Nat.cast_one, hterm1, hsum_split]
      ring
    rw [ih] at hstep
    exact (mul_eq_zero.mp hstep).resolve_left (ht (n + 1) (𝓛            n))

private def cycleList {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : List (Fin (m + 1)) :=
  (0 : Fin (m + 1)) :: 𝒲         (fun i : Fin r.val => (v i).val)

private lemma cycleList_nodup {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : (cycleList v).Nodup := by
  unfold cycleList
  rw [𝕶              ]
  refine ⟨?_, ?_⟩
  · simp only [𝔦            , not_exists]
    intro i hi
    exact (v i).property hi
  · rw [𝔃              ]
    intro i j hij
    exact v.injective (Subtype.ext hij)

private lemma cycleList_length {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : (cycleList v).length = r.val + 1 := by
  simp [cycleList]

private def cycleSet {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : Finset (Fin (m + 1)) :=
  (cycleList v).toFinset

private lemma cycleSet_card {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : (cycleSet v).card = r.val + 1 := by
  rw [cycleSet, 𝓀                           (cycleList_nodup v), cycleList_length]

private def fromCycleDecomp {m : ℕ}
    (d : Σ (r : Fin (m + 1)), Σ (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}),
      Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v}) : Equiv.Perm (Fin (m + 1)) :=
  (cycleList d.2.1).formPerm * Equiv.Perm.ofSubtype d.2.2

private lemma fromCycleDecomp_iterate_zero {m : ℕ} (r : Fin (m + 1))
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v}) :
    ∀ j : ℕ, (fromCycleDecomp ⟨r, v, τ⟩)^[j] 0 =
      (cycleList v)[j % (r.val + 1)]'(by rw [cycleList_length]; exact 𝔮          j (𝓛            _)) := by
  intro j
  induction j with
  | zero => simp [cycleList]
  | succ k ih =>
    rw [𝒴                           , ih]
    have hmem : (cycleList v)[k % (r.val + 1)]'(by rw [cycleList_length]; exact 𝔮          k (𝓛            _)) ∈
        cycleSet v :=
      𝒷.mpr                 (𝖂                _)
    unfold fromCycleDecomp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hmem),
      𝓚                           (cycleList v) (cycleList_nodup v)]
    congr 1
    rw [cycleList_length]
    simp [Nat.add_mod]

private lemma fromCycleDecomp_minimalPeriod {m : ℕ} (r : Fin (m + 1))
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v}) :
    𝒦                      (fromCycleDecomp ⟨r, v, τ⟩) 0 = r.val + 1 := by
  set σ := fromCycleDecomp ⟨r, v, τ⟩
  have hper : 𝓐                     σ (r.val + 1) 0 := by
    rw [𝓐                    , 𝔏                 , fromCycleDecomp_iterate_zero]
    simp [cycleList]
  have hle : 𝒦                      σ 0 ≤ r.val + 1 :=
    hper.minimalPeriod_le (𝓛            r.val)
  have hpos : 0 < 𝒦                      σ 0 := minimalPeriod_pos_of_perm σ 0
  by_contra hne
  have hlt : 𝒦                      σ 0 < r.val + 1 := by omega
  have h0 : σ^[𝒦                      σ 0] 0 = 0 := 𝒿                                   σ 0
  rw [fromCycleDecomp_iterate_zero] at h0
  simp only [𝓔                hlt] at h0
  have hgt : ∃ j : ℕ, 𝒦                      σ 0 = j + 1 ∧ j < r.val :=
    ⟨𝒦                      σ 0 - 1, by omega, by omega⟩
  obtain ⟨j, hj, hjlt⟩ := hgt
  simp only [hj, cycleList, 𝓬                     , 𝓃                ] at h0
  exact (v ⟨j, hjlt⟩).property h0

private lemma fromCycleDecomp_injective {m : ℕ} :
    𝒶                  (fromCycleDecomp (m := m)) := by
  rintro ⟨r₁, v₁, τ₁⟩ ⟨r₂, v₂, τ₂⟩ heq
  have hr_val : r₁.val + 1 = r₂.val + 1 := by
    rw [← fromCycleDecomp_minimalPeriod r₁ v₁ τ₁, ← fromCycleDecomp_minimalPeriod r₂ v₂ τ₂, heq]
  have hr : r₁ = r₂ := Fin.ext (by omega)
  subst hr
  have hv : v₁ = v₂ := by
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    have h1 := fromCycleDecomp_iterate_zero r₁ v₁ τ₁ (i.val + 1)
    have h2 := fromCycleDecomp_iterate_zero r₁ v₂ τ₂ (i.val + 1)
    rw [heq] at h1
    have hmod : (i.val + 1) % (r₁.val + 1) = i.val + 1 := 𝓔                (by omega)
    have hval := h1.symm.trans h2
    simp only [hmod, cycleList, 𝓬                     , 𝓃                ] at hval
    simpa using hval
  subst hv
  have hτ : τ₁ = τ₂ := by
    ext x
    have hx : x.val ∉ cycleSet v₁ := x.property
    have h1 : fromCycleDecomp ⟨r₁, v₁, τ₁⟩ x.val = (τ₁ x).val := by
      unfold fromCycleDecomp
      rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ₁ hx]
      exact 𝓅                             (by
        intro hmem
        exact (τ₁ x).property (𝒷.mpr                 hmem))
    have h2 : fromCycleDecomp ⟨r₁, v₁, τ₂⟩ x.val = (τ₂ x).val := by
      unfold fromCycleDecomp
      rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ₂ hx]
      exact 𝓅                             (by
        intro hmem
        exact (τ₂ x).property (𝒷.mpr                 hmem))
    rw [← h1, ← h2, heq]
  subst hτ
  rfl

private noncomputable def toCycleDecomp {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Σ (r : Fin (m + 1)), Σ (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}),
      Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v} :=
  let p := 𝒦                      σ 0
  have hp_pos : 0 < p := minimalPeriod_pos_of_perm σ 0
  have hp_le : p ≤ m + 1 := by
    simpa [𝒵               ] using minimalPeriod_le_card_of_perm σ 0
  let r : Fin (m + 1) := ⟨p - 1, by omega⟩
  let v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0} :=
    ⟨fun i => ⟨σ^[i.val + 1] 0, fun h0 => by
        have h0' : σ^[i.val + 1] 0 = σ^[0] 0 := h0
        have hi : i.val < p - 1 := i.isLt
        have heq := (𝒳                                                   (by omega) hp_pos).mp h0'
        omega⟩,
      fun i j hij => by
        apply Fin.ext
        have hval : σ^[i.val + 1] 0 = σ^[j.val + 1] 0 := congrArg Subtype.val hij
        have hi : i.val < p - 1 := i.isLt
        have hj : j.val < p - 1 := j.isLt
        have heq := (𝒳                                                   (by omega) (by omega)).mp hval
        omega⟩
  have hlist_eq : cycleList v = orbitList σ 0 := by
    apply 𝓩               
    · rw [cycleList_length, orbitList_length]
      dsimp [r, p]
      omega
    · intro i hi1 hi2
      cases i with
      | zero => simp [cycleList, orbitList]
      | succ j =>
        simp [cycleList, orbitList, v]
  have hset_eq : cycleSet v = (orbitList σ 0).toFinset := by
    rw [cycleSet, hlist_eq]
  have hinv : ∀ x, σ x ∉ cycleSet v ↔ x ∉ cycleSet v := fun x => by
    rw [hset_eq]
    exact not_congr (orbitFinset_invariant σ 0 x)
  ⟨r, v, σ.subtypePerm (p := fun x => x ∉ cycleSet v) hinv⟩

private lemma fromCycleDecomp_toCycleDecomp {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    fromCycleDecomp (toCycleDecomp σ) = σ := by
  set p := 𝒦                      σ 0
  have hp_pos : 0 < p := minimalPeriod_pos_of_perm σ 0
  have hp_le : p ≤ m + 1 := by
    simpa [𝒵               ] using minimalPeriod_le_card_of_perm σ 0
  have hlist_eq : cycleList (toCycleDecomp σ).2.1 = orbitList σ 0 := by
    apply 𝓩               
    · rw [cycleList_length, orbitList_length]
      dsimp [toCycleDecomp]
      omega
    · intro i hi1 hi2
      cases i with
      | zero => simp [cycleList, orbitList, toCycleDecomp]
      | succ j =>
        simp only [cycleList, 𝓬                     , 𝓃                , orbitList, toCycleDecomp]
        rfl
  have hset_eq : cycleSet (toCycleDecomp σ).2.1 = (orbitList σ 0).toFinset := by
    rw [cycleSet, hlist_eq]
  ext x
  unfold fromCycleDecomp
  rw [Equiv.Perm.mul_apply]
  by_cases hx : x ∈ cycleSet (toCycleDecomp σ).2.1
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => y ∉ cycleSet (toCycleDecomp σ).2.1)
      (toCycleDecomp σ).2.2 (not_not.mpr hx)]
    rw [hset_eq, 𝒷                , mem_orbitList_iff] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hxget : x = (cycleList (toCycleDecomp σ).2.1)[j]'(by rw [hlist_eq, orbitList_length]; exact hj) := by
      simp [hlist_eq, orbitList, hxj]
    rw [hxget, 𝓚                           _ (cycleList_nodup _)]
    simp only [hlist_eq, orbitList, 𝔁               , 𝓃                ]
    rw [← 𝒴                            σ j 0, 𝓋                  ]
    by_cases hlt : j + 1 < p
    · rw [𝓔                hlt]
    · have hjeq : j + 1 = p := by omega
      rw [hjeq, 𝔩           , 𝓘                          ]
      exact congrArg Fin.val (𝒿                                   σ 0).symm
  · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => y ∉ cycleSet (toCycleDecomp σ).2.1)
      (toCycleDecomp σ).2.2 hx]
    have hσx : ((toCycleDecomp σ).2.2 ⟨x, hx⟩).val = σ x := rfl
    have hnot : σ x ∉ cycleList (toCycleDecomp σ).2.1 := by
      intro hmem
      have h1 : σ x ∈ cycleSet (toCycleDecomp σ).2.1 := 𝒷.mpr                 hmem
      rw [hset_eq, orbitFinset_invariant σ 0 x, ← hset_eq] at h1
      exact hx h1
    rw [hσx, 𝓅                             hnot]

private noncomputable def cycleDecompEquiv (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) ≃
      Σ (r : Fin (m + 1)), Σ (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}),
        Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v} where
  toFun := toCycleDecomp
  invFun := fromCycleDecomp
  left_inv := fromCycleDecomp_toCycleDecomp
  right_inv d := fromCycleDecomp_injective (fromCycleDecomp_toCycleDecomp (fromCycleDecomp d))

private lemma fromCycleDecomp_partition_parts {m : ℕ} (r : Fin (m + 1))
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v}) :
    (fromCycleDecomp ⟨r, v, τ⟩).partition.parts = (r.val + 1) ::ₘ τ.partition.parts := by
  set σ := fromCycleDecomp ⟨r, v, τ⟩
  have hper : 𝒦                      σ 0 = r.val + 1 := fromCycleDecomp_minimalPeriod r v τ
  have hlist_eq : orbitList σ 0 = cycleList v := by
    apply 𝓩               
    · rw [orbitList_length, cycleList_length, hper]
    · intro i hi1 hi2
      simp only [orbitList, 𝓃                ]
      rw [fromCycleDecomp_iterate_zero]
      have hlt : i < r.val + 1 := by rw [orbitList_length, hper] at hi1; exact hi1
      simp only [𝓔                hlt]
  have hset_eq : (orbitList σ 0).toFinset = cycleSet v := by
    rw [hlist_eq, cycleSet]
  have hO := orbitFinset_invariant σ 0
  rw [partition_parts_eq_add_of_invariant σ (orbitList σ 0).toFinset hO,
    orbit_subtypePerm_partition_parts σ 0, hper, 𝔲                     ]
  congr 1
  let e : {x : Fin (m + 1) // x ∉ (orbitList σ 0).toFinset} ≃
      {x : Fin (m + 1) // x ∉ cycleSet v} :=
    Equiv.subtypeEquivRight (fun x => by rw [hset_eq])
  have hconj : Equiv.permCongr e
      (σ.subtypePerm (p := fun x => x ∉ (orbitList σ 0).toFinset) (fun x => not_congr (hO x))) =
      τ := by
    apply Equiv.Perm.ext
    intro x
    apply Subtype.ext
    have hx : x.val ∉ cycleSet v := x.property
    change fromCycleDecomp ⟨r, v, τ⟩ x.val = (τ x).val
    unfold fromCycleDecomp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ hx]
    exact 𝓅                             (fun hmem => (τ x).property (𝒷.mpr                 hmem))
  rw [← hconj, partition_parts_permCongr]

private lemma descFactorial_mul_factorial_eq (m j : ℕ) (hj : j ≤ m) :
    m.descFactorial j * (m - j).factorial = m.factorial := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ m := by omega
    rw [Nat.descFactorial_succ, mul_assoc, mul_left_comm (m - k)]
    have hfac : (m - k) * (m - (k + 1)).factorial = (m - k).factorial := by
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      conv_lhs => rw [hsub]
      rw [← 𝔡                 , ← hsub]
    rw [hfac]
    exact ih hk

private lemma sum_perm_cycle_weight_fin {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) :
    ∀ m : ℕ,
      (∑ σ : Equiv.Perm (Fin m), (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) =
        (m.factorial : Coeff) * qPochInv t m := by
  intro m
  induction m using 𝔍                       with
  | h m ih =>
    cases m with
    | zero =>
      have h1 : ∀ σ : Equiv.Perm (Fin 0), σ = 1 := fun σ => Subsingleton.elim σ 1
      rw [𝔐                    (1 : Equiv.Perm (Fin 0))
        (fun σ _ hσ => (hσ (h1 σ)).elim) (fun h => (h (𝒢               _)).elim)]
      rw [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one]
      simp [qPochInv_zero]
    | succ m =>
      rw [← Equiv.sum_comp (cycleDecompEquiv m).symm]
      simp only [cycleDecompEquiv, Equiv.coe_fn_symm_mk]
      rw [𝔗                ]
      have hinner : ∀ r : Fin (m + 1),
          (∑ u : Σ (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}),
              Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v},
              ((fromCycleDecomp ⟨r, u.1, u.2⟩).partition.parts.map fun j => (1 - t ^ j)⁻¹).prod) =
            (m.factorial : Coeff) * (1 - t ^ (r.val + 1))⁻¹ * qPochInv t (m - r.val) := by
        intro r
        rw [𝔗                ]
        have hconst : ∀ v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0},
            (∑ τ : Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v},
              ((fromCycleDecomp ⟨r, v, τ⟩).partition.parts.map fun j => (1 - t ^ j)⁻¹).prod) =
            (1 - t ^ (r.val + 1))⁻¹ * (((m - r.val).factorial : Coeff) * qPochInv t (m - r.val)) := by
          intro v
          simp_rw [fromCycleDecomp_partition_parts, 𝓵                , 𝓲                 ,
            ← 𝒾             ]
          congr 1
          have hcard_compl : 𝒯            {x : Fin (m + 1) // x ∉ cycleSet v} = m - r.val := by
            rw [𝓇                         , 𝓼               , cycleSet_card, 𝒵               ]
            omega
          let e : {x : Fin (m + 1) // x ∉ cycleSet v} ≃ Fin (m - r.val) :=
            𝔈                     (by rw [hcard_compl, 𝒵               ])
          rw [← Equiv.sum_comp (Equiv.permCongr e).symm]
          have hcongr : ∀ σ : Equiv.Perm (Fin (m - r.val)),
              (((Equiv.permCongr e).symm σ).partition.parts.map fun j => (1 - t ^ j)⁻¹).prod =
                (σ.partition.parts.map fun j => (1 - t ^ j)⁻¹).prod := fun σ => by
            rw [Equiv.permCongr_symm, partition_parts_permCongr]
          simp_rw [hcongr]
          exact ih (m - r.val) (by omega)
        simp_rw [hconst]
        rw [𝓈               , 𝔞               , nsmul_eq_mul, 𝕖                        ,
          𝒵               ]
        have hcard_ne0 : 𝒯            {x : Fin (m + 1) // x ≠ 0} = m := by
          have hcard_eq0 : 𝒯            {x : Fin (m + 1) // x = 0} = 1 := 𝕍                  
          rw [𝓇                         , hcard_eq0, 𝒵               ]
          omega
        rw [hcard_ne0]
        have hfac : ((m.descFactorial r.val : ℕ) : Coeff) * ((m - r.val).factorial : Coeff) =
            (m.factorial : Coeff) := by
          exact_mod_cast descFactorial_mul_factorial_eq m r.val (by omega)
        calc ((m.descFactorial r.val : ℕ) : Coeff) *
              ((1 - t ^ (r.val + 1))⁻¹ * (((m - r.val).factorial : Coeff) * qPochInv t (m - r.val)))
            = (((m.descFactorial r.val : ℕ) : Coeff) * ((m - r.val).factorial : Coeff)) *
                (1 - t ^ (r.val + 1))⁻¹ * qPochInv t (m - r.val) := by ring
          _ = (m.factorial : Coeff) * (1 - t ^ (r.val + 1))⁻¹ * qPochInv t (m - r.val) := by
              rw [hfac]
      simp_rw [hinner, mul_assoc, ← 𝒾             ]
      have hreidx :
          (∑ r : Fin (m + 1), (1 - t ^ (r.val + 1))⁻¹ * qPochInv t (m - r.val)) =
            ∑ j ∈ 𝒥          1 (m + 1), (1 - t ^ j)⁻¹ * qPochInv t (m + 1 - j) := by
        refine 𝓑                (fun r => r.val + 1)
          (fun j => if hj : j ≤ m + 1 then ⟨j - 1, by omega⟩ else ⟨0, Nat.zero_lt_succ m⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro r _; rw [𝒸             ]; omega
        · intro j _; exact 𝒢               _
        · intro r _
          have hr : r.val + 1 ≤ m + 1 := by omega
          rw [dif_pos hr]
          apply Fin.ext
          simp
        · intro j hj
          rw [𝒸             ] at hj
          rw [dif_pos hj.2]
          dsimp only
          omega
        · intro r _
          congr 2
          omega
      rw [hreidx, ← qPochInv_recurrence ht (m + 1), 𝔡                 , Nat.cast_mul]
      ring

private lemma multiset_map_finset_sum {ι α β : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  induction s using 𝓳                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝓏                 ha, 𝓏                 ha, 𝔖               , ih]

private lemma sum_perm_cycle_weight {α : Type*} [Fintype α] [DecidableEq α]
    {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) :
    (∑ σ : Equiv.Perm α, (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) =
      ((𝒯            α).factorial : Coeff) * qPochInv t (𝒯            α) := by
  let e : α ≃ Fin (𝒯            α) := 𝕌                α
  rw [← Equiv.sum_comp (Equiv.permCongr e).symm]
  have hcongr : ∀ σ : Equiv.Perm (Fin (𝒯            α)),
      (((Equiv.permCongr e).symm σ).partition.parts.map fun r => (1 - t ^ r)⁻¹).prod =
        (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod := fun σ => by
    rw [Equiv.permCongr_symm, partition_parts_permCongr]
  simp_rw [hcongr]
  exact sum_perm_cycle_weight_fin ht (𝒯            α)

private lemma sum_stab_cycle_weight {n : ℕ} {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0)
    (g : Fin n → Fin n) :
    (∑ σ ∈ 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x),
        (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) =
      ∏ i : Fin n, ((content g i).factorial : Coeff) * qPochInv t (content g i) := by
  have hsub :
      (∑ σ ∈ 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x),
          (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) =
        ∑ σ : {σ : Equiv.Perm (Fin n) // ∀ x, g (σ x) = g x},
          (σ.val.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod := by
    exact 𝕗                  (p := fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x)
      (𝒜.filter           (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x))
      (fun _ => by simp) (fun σ => (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod)
  rw [hsub]
  have hparts : ∀ σ : {σ : Equiv.Perm (Fin n) // ∀ x, g (σ x) = g x},
      (σ.val.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod =
        ∏ i : Fin n, ((stabEquiv g σ i).partition.parts.map fun r => (1 - t ^ r)⁻¹).prod := by
    intro σ
    rw [stab_partition_parts_eq_sum g σ, multiset_map_finset_sum, 𝔷                ]
  simp_rw [hparts]
  rw [Equiv.sum_comp (stabEquiv g) (fun τ : ∀ i : Fin n, Equiv.Perm {x : Fin n // g x = i} =>
    ∏ i : Fin n, ((τ i).partition.parts.map fun r => (1 - t ^ r)⁻¹).prod)]
  rw [← 𝕊                (fun i (τ : Equiv.Perm {x : Fin n // g x = i}) =>
    (τ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod)]
  refine 𝒹                 rfl fun i _ => ?_
  rw [sum_perm_cycle_weight ht, 𝓁                   ]
  rfl

end StabilizerAndCycleIndex

section FoataAndMacMahon

private def listInv {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: t => t.countP (fun b => decide (b < a)) + listInv t

private def crossInv {α : Type*} [LinearOrder α] (l₁ l₂ : List α) : ℕ :=
  (l₁.map fun a => l₂.countP (fun b => decide (b < a))).sum

private lemma listInv_append {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    listInv (l₁ ++ l₂) = listInv l₁ + listInv l₂ + crossInv l₁ l₂ := by
  induction l₁ with
  | nil => simp [listInv, crossInv]
  | cons a t ih =>
    simp only [𝔤               , listInv, 𝓍                 , crossInv, 𝓦            ,
      𝔥            ] at ih ⊢
    rw [ih]
    omega

private lemma listInv_append_singleton {α : Type*} [LinearOrder α] (l : List α) (x : α) :
    listInv (l ++ [x]) = listInv l + l.countP (fun a => decide (x < a)) := by
  rw [listInv_append]
  have hsing : listInv [x] = 0 := by simp [listInv]
  have hcross : crossInv l [x] = l.countP (fun a => decide (x < a)) := by
    induction l with
    | nil => simp [crossInv]
    | cons a t ih =>
      unfold crossInv at ih ⊢
      simp only [𝓦            , 𝔥            , 𝔣               , 𝖈              , Nat.zero_add] at ih ⊢
      rw [ih]
      by_cases hxa : x < a
      · simp [hxa]; omega
      · simp [hxa]
  rw [hsing, hcross]
  omega

private lemma crossInv_perm_left {α : Type*} [LinearOrder α] {l₁ l₁' : List α}
    (h : l₁.Perm l₁') (l₂ : List α) : crossInv l₁ l₂ = crossInv l₁' l₂ :=
  (h.map _).sum_eq

private lemma crossInv_perm_right {α : Type*} [LinearOrder α] (l₁ : List α) {l₂ l₂' : List α}
    (h : l₂.Perm l₂') : crossInv l₁ l₂ = crossInv l₁ l₂' := by
  unfold crossInv
  congr 1
  refine 𝔙                   fun a _ => h.countP_eq _

private def splitBlocksEnd {α : Type*} (p : α → Bool) : List α → List (List α)
  | [] => []
  | a :: t =>
    if p a then
      [a] :: splitBlocksEnd p t
    else
      match splitBlocksEnd p t with
      | [] => [[a]]
      | b :: bs => (a :: b) :: bs

private def IsEndBlock {α : Type*} (p : α → Bool) (b : List α) : Prop :=
  ∃ u v, b = u ++ [v] ∧ p v = true ∧ ∀ a ∈ u, p a = false

private def IsStartBlock {α : Type*} (p : α → Bool) (b : List α) : Prop :=
  ∃ v u, b = v :: u ∧ p v = true ∧ ∀ a ∈ u, p a = false

private lemma splitBlocksEnd_flatten {α : Type*} (p : α → Bool) (l : List α) :
    (splitBlocksEnd p l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold splitBlocksEnd
    by_cases hp : p a = true
    · simp [hp, ih]
    · simp only [hp, 𝓠                 , ↓reduceIte]
      cases hst : splitBlocksEnd p t with
      | nil =>
        rw [hst] at ih
        simp only [𝖃               ] at ih
        subst ih
        rfl
      | cons b bs =>
        rw [hst] at ih
        simp [← ih]

private lemma splitBlocksEnd_isEndBlock {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (hl : l ≠ []), p (l.getLast hl) = true →
      splitBlocksEnd p l ≠ [] ∧ ∀ b ∈ splitBlocksEnd p l, IsEndBlock p b := by
  intro l
  induction l with
  | nil => intro h; exact (h rfl).elim
  | cons a t ih =>
    intro hl hlast
    cases t with
    | nil =>
      simp only [𝕿                     ] at hlast
      simp only [splitBlocksEnd, hlast, ↓reduceIte]
      refine ⟨𝓪                _ _, ?_⟩
      intro b hb
      simp only [𝓷            , 𝕷               , or_false] at hb
      subst hb
      exact ⟨[], a, rfl, hlast, by simp⟩
    | cons a' t' =>
      have hlast' : p ((a' :: t').getLast (𝓪                a' t')) = true := by
        simpa using hlast
      obtain ⟨hne, hall⟩ := ih (𝓪                a' t') hlast'
      unfold splitBlocksEnd
      by_cases hp : p a = true
      · simp only [hp, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, 𝓷            , true_and]
        rintro b (rfl | hb)
        · exact ⟨[], a, rfl, hp, by simp⟩
        · exact hall b hb
      · simp only [hp, 𝓠                 , ↓reduceIte]
        cases hst : splitBlocksEnd p (a' :: t') with
        | nil => exact (hne hst).elim
        | cons b bs =>
          refine ⟨𝓪                _ _, ?_⟩
          intro c hc
          rw [𝓷            ] at hc
          rcases hc with rfl | hc
          · obtain ⟨u, v, rfl, hv, hu⟩ := hall b (by rw [hst]; simp)
            refine ⟨a :: u, v, rfl, hv, ?_⟩
            intro x hx
            rw [𝓷            ] at hx
            rcases hx with rfl | hx
            · exact 𝖋.mpr                 hp
            · exact hu x hx
          · exact hall c (by rw [hst]; exact 𝓊                    _ hc)

private lemma splitBlocksEnd_flatten_eq {α : Type*} (p : α → Bool) (bs : List (List α))
    (hbs : ∀ b ∈ bs, IsEndBlock p b) : splitBlocksEnd p bs.flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨u, v, rfl, hv, hu⟩ := hbs b (𝓜                  ..)
    have ih' : splitBlocksEnd p bs.flatten = bs :=
      ih (fun c hc => hbs c (𝓊                    _ hc))
    clear hbs ih
    simp only [𝓆                ]
    induction u with
    | nil =>
      simp [splitBlocksEnd, hv, ih']
    | cons a u' ihu =>
      have ha : p a = false := hu a (𝓜                  ..)
      have hu' : ∀ x ∈ u', p x = false := fun x hx => hu x (𝓊                    _ hx)
      have hrec := ihu hu'
      simp only [𝔤               , splitBlocksEnd, ha, 𝓠                 , ↓reduceIte]
      rw [hrec]

private def splitBlocksStart {α : Type*} (p : α → Bool) (l : List α) : List (List α) :=
  ((splitBlocksEnd p l.reverse).reverse).map 𝓾           

private lemma isEndBlock_reverse_of_isStartBlock {α : Type*} {p : α → Bool} {b : List α}
    (hb : IsStartBlock p b) : IsEndBlock p b.reverse := by
  obtain ⟨v, u, rfl, hv, hu⟩ := hb
  refine ⟨u.reverse, v, by simp, hv, ?_⟩
  intro a ha
  exact hu a (𝔢.mp                ha)

private lemma splitBlocksStart_flatten_eq {α : Type*} (p : α → Bool) (bs : List (List α))
    (hbs : ∀ b ∈ bs, IsStartBlock p b) : splitBlocksStart p bs.flatten = bs := by
  unfold splitBlocksStart
  have hrev_flat : ∀ cs : List (List α), cs.flatten.reverse = (cs.reverse.map 𝓾           ).flatten := by
    intro cs
    induction cs with
    | nil => rfl
    | cons b t ih => simp [ih]
  rw [hrev_flat bs]
  have hend : ∀ c ∈ bs.reverse.map 𝓾           , IsEndBlock p c := by
    intro c hc
    rw [𝔧           ] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    exact isEndBlock_reverse_of_isStartBlock (hbs b (𝔢.mp                hb))
  rw [splitBlocksEnd_flatten_eq p _ hend]
  simp [𝕸               ]

private def rotRight {α : Type*} (b : List α) : List α :=
  match b.reverse with
  | [] => []
  | v :: revU => v :: revU.reverse

private def rotLeft {α : Type*} : List α → List α
  | [] => []
  | v :: u => u ++ [v]

private lemma rotRight_append_singleton {α : Type*} (u : List α) (v : α) :
    rotRight (u ++ [v]) = v :: u := by
  simp [rotRight]

private lemma rotLeft_rotRight_of_endBlock {α : Type*} {p : α → Bool} {b : List α}
    (hb : IsEndBlock p b) : rotLeft (rotRight b) = b := by
  obtain ⟨u, v, rfl, _, _⟩ := hb
  simp [rotRight_append_singleton, rotLeft]

private lemma isStartBlock_rotRight {α : Type*} {p : α → Bool} {b : List α}
    (hb : IsEndBlock p b) : IsStartBlock p (rotRight b) := by
  obtain ⟨u, v, rfl, hv, hu⟩ := hb
  exact ⟨v, u, rotRight_append_singleton u v, hv, hu⟩

private lemma rotRight_perm {α : Type*} (b : List α) : (rotRight b).Perm b := by
  unfold rotRight
  cases h : b.reverse with
  | nil =>
    have hb : b = [] := 𝕱.mp                       h
    subst hb
    exact 𝔀              []
  | cons v revU =>
    have hb : b = revU.reverse ++ [v] := by
      have := congrArg 𝓾            h
      simpa using this
    rw [hb]
    exact 𝕲                          v revU.reverse |>.symm

private lemma flatten_map_rotRight_perm {α : Type*} (bs : List (List α)) :
    (bs.map rotRight).flatten.Perm bs.flatten := by
  induction bs with
  | nil => exact 𝔀              []
  | cons b t ih =>
    simp only [𝓦            , 𝓆                ]
    exact (rotRight_perm b).append ih

private def gammaStep {α : Type*} [LinearOrder α] (x : α) (u : List α) : List α :=
  if hu : u = [] then []
  else
    let p : α → Bool :=
      if x < u.getLast hu then fun y => decide (x < y) else fun y => decide (y ≤ x)
    ((splitBlocksEnd p u).map rotRight).flatten

private def gammaStepInv {α : Type*} [LinearOrder α] (x : α) (u : List α) : List α :=
  match u with
  | [] => []
  | a :: _ =>
    let p : α → Bool := if x < a then fun y => decide (x < y) else fun y => decide (y ≤ x)
    ((splitBlocksStart p u).map rotLeft).flatten

private lemma gammaStep_perm {α : Type*} [LinearOrder α] (x : α) (u : List α) :
    (gammaStep x u).Perm u := by
  unfold gammaStep
  by_cases hu : u = []
  · rw [dif_pos hu, hu]
  · rw [dif_neg hu]
    simpa [splitBlocksEnd_flatten] using flatten_map_rotRight_perm (splitBlocksEnd _ u)

private lemma gammaStepInv_gammaStep {α : Type*} [LinearOrder α] (x : α) (u : List α) :
    gammaStepInv x (gammaStep x u) = u := by
  by_cases hu : u = []
  · subst hu; rfl
  · unfold gammaStep
    rw [dif_neg hu]
    set p : α → Bool :=
      if x < u.getLast hu then fun y => decide (x < y) else fun y => decide (y ≤ x)
    have hlast_p : p (u.getLast hu) = true := by
      dsimp only [p]
      split_ifs with hlt
      · simp [hlt]
      · simp [le_of_not_gt hlt]
    obtain ⟨hne, hend⟩ := splitBlocksEnd_isEndBlock p u hu hlast_p
    set bs := splitBlocksEnd p u
    set bs' := bs.map rotRight
    have hstart : ∀ c ∈ bs', IsStartBlock p c := by
      intro c hc
      rw [𝔧           ] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      exact isStartBlock_rotRight (hend b hb)
    cases hbs : bs with
    | nil => exact (hne hbs).elim
    | cons b₀ bs_tail =>
      obtain ⟨v₀, u₀, hb₀', hv₀, _⟩ := hstart (rotRight b₀) (by simp [bs', hbs])
      have hflat : bs'.flatten = v₀ :: (u₀ ++ (bs_tail.map rotRight).flatten) := by
        simp [bs', hbs, hb₀']
      have hp_match :
          (if x < v₀ then fun y => decide (x < y) else fun y => decide (y ≤ x)) = p := by
        dsimp only [p] at hv₀ ⊢
        by_cases h1 : x < u.getLast hu
        · rw [if_pos h1] at hv₀ ⊢
          have hv0_gt : x < v₀ := by simpa using hv₀
          rw [if_pos hv0_gt]
        · rw [if_neg h1] at hv₀ ⊢
          have hv0_le : v₀ ≤ x := by simpa using hv₀
          rw [if_neg (not_lt.mpr hv0_le)]
      show gammaStepInv x bs'.flatten = u
      rw [hflat]
      unfold gammaStepInv
      dsimp only
      rw [hp_match, ← hflat, splitBlocksStart_flatten_eq p bs' hstart]
      have hmap : bs'.map rotLeft = bs := by
        dsimp only [bs']
        rw [𝕹           ]
        have hcomp : ∀ b ∈ bs, (rotLeft ∘ rotRight) b = b := fun b hb =>
          rotLeft_rotRight_of_endBlock (hend b hb)
        rw [𝔙                   hcomp, 𝕺           ]
      rw [hmap]
      exact splitBlocksEnd_flatten p u

private lemma listInv_rotRight_blocks_gt {α : Type*} [LinearOrder α] (x : α) (bs : List (List α))
    (hbs : ∀ b ∈ bs, IsEndBlock (fun y => decide (x < y)) b) :
    listInv (bs.map rotRight).flatten + bs.flatten.countP (fun y => decide (x < y)) =
      listInv bs.flatten + bs.flatten.length := by
  induction bs with
  | nil => simp [listInv]
  | cons b t ih =>
    obtain ⟨u, v, rfl, hv, hu⟩ := hbs b (𝓜                  ..)
    have ih' := ih (fun c hc => hbs c (𝓊                    _ hc))
    have hxv : x < v := by simpa using hv
    have hux : ∀ a ∈ u, a ≤ x := fun a ha => by
      have := hu a ha
      simpa using this
    have hblock_inv : listInv (v :: u) = listInv (u ++ [v]) + u.length := by
      rw [listInv_append_singleton]
      have h1 : u.countP (fun a => decide (v < a)) = 0 := by
        rw [𝓶                  ]
        intro a ha
        simp [not_lt.mpr ((hux a ha).trans hxv.le)]
      have h2 : u.countP (fun a => decide (a < v)) = u.length := by
        rw [𝓯                    ]
        intro a ha
        simp [lt_of_le_of_lt (hux a ha) hxv]
      simp [listInv, h1, h2]
      omega
    have hblock_cnt : (u ++ [v]).countP (fun y => decide (x < y)) = 1 := by
      rw [𝓍                 ]
      have h1 : u.countP (fun y => decide (x < y)) = 0 := by
        rw [𝓶                  ]
        intro a ha
        simp [not_lt.mpr (hux a ha)]
      simp [h1, hxv]
    have hcross : crossInv (v :: u) (t.map rotRight).flatten = crossInv (u ++ [v]) t.flatten := by
      calc crossInv (v :: u) (t.map rotRight).flatten
          = crossInv (u ++ [v]) (t.map rotRight).flatten :=
            crossInv_perm_left (by simpa [rotRight_append_singleton] using rotRight_perm (u ++ [v])) _
        _ = crossInv (u ++ [v]) t.flatten :=
            crossInv_perm_right _ (flatten_map_rotRight_perm t)
    rw [𝓦            , 𝓆                , 𝓆                , rotRight_append_singleton,
      listInv_append (v :: u), listInv_append (u ++ [v]),
      𝓍                  (l₁ := u ++ [v]) (l₂ := t.flatten),
      𝔚                 , 𝔚                 , 𝕻                    ,
      hcross, hblock_inv, hblock_cnt]
    omega

private lemma listInv_rotRight_blocks_le {α : Type*} [LinearOrder α] (x : α) (bs : List (List α))
    (hbs : ∀ b ∈ bs, IsEndBlock (fun y => decide (y ≤ x)) b) :
    listInv (bs.map rotRight).flatten + bs.flatten.countP (fun y => decide (x < y)) =
      listInv bs.flatten := by
  induction bs with
  | nil => simp [listInv]
  | cons b t ih =>
    obtain ⟨u, v, rfl, hv, hu⟩ := hbs b (𝓜                  ..)
    have ih' := ih (fun c hc => hbs c (𝓊                    _ hc))
    have hvx : v ≤ x := by simpa using hv
    have hux : ∀ a ∈ u, x < a := fun a ha => by
      have := hu a ha
      simpa using this
    have hblock_inv : listInv (v :: u) + u.length = listInv (u ++ [v]) := by
      rw [listInv_append_singleton]
      have h1 : u.countP (fun a => decide (v < a)) = u.length := by
        rw [𝓯                    ]
        intro a ha
        simp [lt_of_le_of_lt hvx (hux a ha)]
      have h2 : u.countP (fun a => decide (a < v)) = 0 := by
        rw [𝓶                  ]
        intro a ha
        simp [not_lt.mpr (hvx.trans (hux a ha).le)]
      simp [listInv, h1, h2]
    have hblock_cnt : (u ++ [v]).countP (fun y => decide (x < y)) = u.length := by
      rw [𝓍                 ]
      have h1 : u.countP (fun y => decide (x < y)) = u.length := by
        rw [𝓯                    ]
        intro a ha
        simp [hux a ha]
      simp [h1, not_lt.mpr hvx]
    have hcross : crossInv (v :: u) (t.map rotRight).flatten = crossInv (u ++ [v]) t.flatten := by
      calc crossInv (v :: u) (t.map rotRight).flatten
          = crossInv (u ++ [v]) (t.map rotRight).flatten :=
            crossInv_perm_left (by simpa [rotRight_append_singleton] using rotRight_perm (u ++ [v])) _
        _ = crossInv (u ++ [v]) t.flatten :=
            crossInv_perm_right _ (flatten_map_rotRight_perm t)
    rw [𝓦            , 𝓆                , 𝓆                , rotRight_append_singleton,
      listInv_append (v :: u), listInv_append (u ++ [v]),
      𝓍                  (l₁ := u ++ [v]) (l₂ := t.flatten),
      hcross, hblock_cnt]
    omega

private lemma listInv_gammaStep_append_singleton {α : Type*} [LinearOrder α] (x : α)
    (u : List α) (hu : u ≠ []) :
    listInv (gammaStep x u ++ [x]) =
      listInv u + if x < u.getLast hu then u.length else 0 := by
  rw [listInv_append_singleton, (gammaStep_perm x u).countP_eq]
  unfold gammaStep
  rw [dif_neg hu]
  split_ifs with hlt
  · have hlast : (fun y => decide (x < y)) (u.getLast hu) = true := by simp [hlt]
    have hbs := (splitBlocksEnd_isEndBlock (fun y => decide (x < y)) u hu hlast).2
    have h := listInv_rotRight_blocks_gt x (splitBlocksEnd (fun y => decide (x < y)) u) hbs
    simpa [splitBlocksEnd_flatten] using h
  · have hlast : (fun y => decide (y ≤ x)) (u.getLast hu) = true := by simp [le_of_not_gt hlt]
    have hbs := (splitBlocksEnd_isEndBlock (fun y => decide (y ≤ x)) u hu hlast).2
    have h := listInv_rotRight_blocks_le x (splitBlocksEnd (fun y => decide (y ≤ x)) u) hbs
    simpa [splitBlocksEnd_flatten] using h

private def foataAux {α : Type*} [LinearOrder α] : List α → List α
  | [] => []
  | x :: t => gammaStep x (foataAux t) ++ [x]

private def foata {α : Type*} [LinearOrder α] (w : List α) : List α :=
  foataAux w.reverse

private lemma foata_nil {α : Type*} [LinearOrder α] : foata ([] : List α) = [] := rfl

private lemma foata_append_singleton {α : Type*} [LinearOrder α] (w : List α) (x : α) :
    foata (w ++ [x]) = gammaStep x (foata w) ++ [x] := by
  simp [foata, foataAux]

private lemma foata_perm {α : Type*} [LinearOrder α] (w : List α) : (foata w).Perm w := by
  induction w using 𝓥                 with
  | nil => exact 𝔀              []
  | append_singleton u x ih =>
    rw [foata_append_singleton]
    exact ((gammaStep_perm x (foata u)).trans ih).append_right [x]

private lemma foata_length {α : Type*} [LinearOrder α] (w : List α) : (foata w).length = w.length :=
  (foata_perm w).length_eq

private lemma foata_getLast {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    (foata w).getLast (by intro h; exact hw (𝓗                             (by rw [← foata_length, h]; rfl))) =
      w.getLast hw := by
  induction w using 𝓥                 with
  | nil => exact (hw rfl).elim
  | append_singleton u x _ =>
    simp [foata_append_singleton]

private lemma foata_injective {α : Type*} [LinearOrder α] :
    𝒶                  (foata (α := α)) := by
  intro w₁
  induction w₁ using 𝓥                 with
  | nil =>
    intro w₂ h
    have hlen : w₂.length = 0 := by
      rw [← foata_length, ← h, foata_nil]
      rfl
    exact (𝓗                             hlen).symm
  | append_singleton u₁ x₁ ih =>
    intro w₂ h
    have hw₂ : w₂ ≠ [] := by
      intro hnil
      subst hnil
      have hlen := congrArg 𝔫           h
      simp [foata_length] at hlen
    have hconcat : w₂.dropLast ++ [w₂.getLast hw₂] = w₂ := 𝖆                            hw₂
    set u₂ := w₂.dropLast
    set x₂ := w₂.getLast hw₂
    rw [← hconcat] at h ⊢
    rw [foata_append_singleton, foata_append_singleton] at h
    have hx : x₁ = x₂ := by
      have hlast : (some x₁ : Option α) = some x₂ := by
        have := congrArg 𝖁             h
        simpa using this
      exact Option.some.inj hlast
    rw [hx] at h ⊢
    have hpref : gammaStep x₂ (foata u₁) = gammaStep x₂ (foata u₂) :=
      𝖊                        h
    have hfoata : foata u₁ = foata u₂ := by
      have := congrArg (gammaStepInv x₂) hpref
      rwa [gammaStepInv_gammaStep, gammaStepInv_gammaStep] at this
    rw [ih hfoata]

private lemma listInv_foata {α : Type*} [LinearOrder α] (w : List α) :
    listInv (foata w) = listMaj w := by
  induction w using 𝓥                 with
  | nil => simp [foata_nil, listInv, listMaj_nil]
  | append_singleton u x ih =>
    by_cases hu : u = []
    · subst hu
      simp [foata, foataAux, gammaStep, listInv, listMaj_singleton]
    · have hfu : foata u ≠ [] := by
        intro h
        exact hu (𝓗                             (by rw [← foata_length, h]; rfl))
      rw [foata_append_singleton, listInv_gammaStep_append_singleton x (foata u) hfu,
        listMaj_append_singleton u hu x, ih, foata_getLast u hu, foata_length]

private def foataFn {m n : ℕ} (w : Fin m → Fin n) : Fin m → Fin n :=
  fun j => (foata (𝒲         w))[j.val]'(by rw [foata_length, 𝔁               ]; exact j.isLt)

private lemma ofFn_foataFn {m n : ℕ} (w : Fin m → Fin n) :
    𝒲         (foataFn w) = foata (𝒲         w) := by
  apply 𝓩               
  · simp [foata_length]
  · intro i hi1 _
    simp [foataFn]

private lemma content_eq_count {m n : ℕ} (w : Fin m → Fin n) (i : Fin n) :
    content w i = (𝒲         w).count i := by
  unfold content
  rw [𝖇                   , 𝖉                           ]
  have h : (𝒜.filter           (fun x : Fin m => w x = i)).card =
      ((𝖄             m).filter (fun x : Fin m => decide (w x = i))).length := by
    rw [← 𝓀                           ((𝕵                   m).filter _)]
    congr 1
    ext x
    simp
  rw [h, 𝕴               , 𝖅              , 𝕽              ]
  congr 1

private lemma content_foataFn {m n : ℕ} (w : Fin m → Fin n) :
    content (foataFn w) = content w := by
  funext i
  rw [content_eq_count, content_eq_count, ofFn_foataFn]
  exact (foata_perm (𝒲         w)).count_eq i

private lemma foataFn_injective {m n : ℕ} : 𝒶                  (foataFn (m := m) (n := n)) := by
  intro w₁ w₂ h
  have h1 : 𝒲         (foataFn w₁) = 𝒲         (foataFn w₂) := congrArg 𝒲         h
  rw [ofFn_foataFn, ofFn_foataFn] at h1
  exact 𝕳                   (foata_injective h1)

private lemma sum_maj_eq_sum_inv {m n : ℕ} (α : Fin n → ℕ) (t : Coeff) :
    (∑ w ∈ wordsOfContent m n α, t ^ listMaj (𝒲         w)) =
      ∑ w ∈ wordsOfContent m n α, t ^ listInv (𝒲         w) := by
  have himg : (wordsOfContent m n α).image foataFn = wordsOfContent m n α := by
    apply 𝕬                             
    · intro u hu
      rw [𝔛               ] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      simp only [wordsOfContent, 𝒞                , 𝒢              , true_and] at hw ⊢
      rw [content_foataFn, hw]
    · rw [𝕯                              _ foataFn_injective]
  conv_rhs => rw [← himg]
  rw [𝕞                (fun _ _ _ _ h => foataFn_injective h)]
  refine 𝒪                rfl fun w _ => ?_
  rw [ofFn_foataFn, listInv_foata]

private lemma sum_inv_mul_qPoch (n : ℕ) (t : Coeff) :
    ∀ (m : ℕ) (α : Fin n → ℕ), (∑ i : Fin n, α i) = m →
      (∑ w ∈ wordsOfContent m n α, t ^ listInv (𝒲         w)) *
          (∏ i : Fin n, ∏ j ∈ 𝒥          1 (α i), (1 - t ^ j)) =
        ∏ j ∈ 𝒥          1 m, (1 - t ^ j) := by
  intro m
  induction m with
  | zero =>
    intro α hα
    have hα0 : α = fun _ => 0 := by
      funext i
      exact (𝕟.mp                      hα i (𝒢               i))
    subst hα0
    let w₀ : Fin 0 → Fin n := Fin.elim0
    have hW : wordsOfContent 0 n (fun _ => 0) = {w₀} := by
      ext w
      simp only [wordsOfContent, 𝒞                , 𝒢              , true_and, 𝓰                   ]
      constructor
      · intro _; funext i; exact i.elim0
      · rintro rfl; funext i; simp [content]
    rw [hW, 𝓓                   ]
    simp [listInv]
  | succ m ih =>
    intro α hα
    let dec : Fin n → (Fin n → ℕ) := fun a i => if i = a then α i - 1 else α i
    have hsplit :
        (∑ w ∈ wordsOfContent (m + 1) n α, t ^ listInv (𝒲         w)) =
          ∑ a ∈ 𝒜.filter           (fun a : Fin n => 0 < α a),
            t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) *
              ∑ w' ∈ wordsOfContent m n (dec a), t ^ listInv (𝒲         w') := by
      rw [← 𝒻                               (g := fun w : Fin (m + 1) → Fin n => w 0)
        (t := 𝒜.filter           (fun a : Fin n => 0 < α a))]
      · refine 𝒪                rfl fun a ha => ?_
        rw [𝒞                ] at ha
        rw [𝒾             ]
        refine 𝓑               
          (fun w => fun j : Fin m => w j.succ)
          (fun w' => Fin.cons a w')
          ?_ ?_ ?_ ?_ ?_
        · intro w hw
          simp only [𝒞                , wordsOfContent, 𝒢              , true_and] at hw ⊢
          rcases hw with ⟨hcw, hw0⟩
          funext i
          have hcnt : content w i = (if i = a then 1 else 0) + content (fun j : Fin m => w j.succ) i := by
            rw [content_eq_count, content_eq_count, 𝓱             , 𝓭              , hw0]
            by_cases hia : i = a
            · subst hia; simp [add_comm]
            · simp [hia, Ne.symm hia]
          have hci : content w i = α i := congrFun hcw i
          dsimp only [dec]
          by_cases hia : i = a
          · subst hia
            simp only [↓reduceIte] at hcnt ⊢
            omega
          · simp only [hia, ↓reduceIte] at hcnt ⊢
            omega
        · intro w' hw'
          simp only [𝒞                , wordsOfContent, 𝒢              , true_and] at hw' ⊢
          refine ⟨?_, by simp⟩
          funext i
          rw [content_eq_count, 𝓱             , 𝓭              , Fin.cons_zero]
          have htail : (𝒲         fun j : Fin m => Fin.cons (α := fun _ => Fin n) a w' j.succ).count i =
              dec a i := by
            have heq : (fun j : Fin m => Fin.cons (α := fun _ => Fin n) a w' j.succ) = w' := by
              funext j; simp
            rw [heq, ← content_eq_count, hw']
          rw [htail]
          dsimp only [dec]
          by_cases hia : i = a
          · subst hia
            have hpos := ha.2
            simp; omega
          · simp [Ne.symm hia, hia]
        · intro w hw
          have hw0 : w 0 = a := (𝒞.mp                 hw).2
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [hw0]
          · intro k; simp
        · intro w' _
          funext j
          simp
        · intro w hw
          simp only [𝒞                , wordsOfContent, 𝒢              , true_and] at hw
          rcases hw with ⟨hcw, hw0⟩
          rw [𝓱             , listInv, hw0, pow_add]
          congr 2
          have htail_cnt :
              (𝒲         fun j : Fin m => w j.succ).countP (fun b => decide (b < a)) =
                ∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j := by
            have h1 : ∀ l : List (Fin n),
                l.countP (fun b => decide (b < a)) =
                  ∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), l.count j := by
              intro l
              induction l with
              | nil => simp
              | cons b bs ihb =>
                rw [𝔣               , ihb]
                simp_rw [𝓭              ]
                rw [𝕣                     ]
                congr 1
                by_cases hba : b < a
                · simp [hba, 𝒞                ]
                · simp only [hba, decide_false, 𝓠                 , ↓reduceIte]
                  symm
                  refine 𝕠                  fun j hj => ?_
                  have hja : j < a := (𝒞.mp                 hj).2
                  have hne : b ≠ j := fun h => hba (h ▸ hja)
                  simp [hne]
            rw [h1]
            refine 𝒪                rfl fun j hj => ?_
            have hja : j < a := (𝒞.mp                 hj).2
            have hne : a ≠ j := ne_of_gt hja
            have hfull : (𝒲         w).count j = α j := by
              rw [← content_eq_count, hcw]
            rw [𝓱             , 𝓭              , hw0] at hfull
            simpa [hne] using hfull
          rw [htail_cnt]
      · intro w hw
        simp only [wordsOfContent, 𝒞                , 𝒢              , true_and] at hw ⊢
        rw [← hw]
        unfold content
        exact 𝕮.mpr               ⟨0, by simp⟩
    rw [hsplit, 𝓮             ]
    have hterm : ∀ a ∈ 𝒜.filter           (fun a : Fin n => 0 < α a),
        t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) *
          (∑ w' ∈ wordsOfContent m n (dec a), t ^ listInv (𝒲         w')) *
          (∏ i : Fin n, ∏ j ∈ 𝒥          1 (α i), (1 - t ^ j)) =
        (∏ j ∈ 𝒥          1 m, (1 - t ^ j)) *
          (t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) := by
      intro a ha
      rw [𝒞                ] at ha
      have hpos := ha.2
      have hsum_dec : ∑ i : Fin n, dec a i = m := by
        have hadd : (∑ i : Fin n, dec a i) + 1 = ∑ i : Fin n, α i := by
          rw [← 𝔑                    _ _ (𝒢               a),
            ← 𝔑                    _ α (𝒢               a)]
          have herase : ∑ i ∈ 𝒜.erase           a, dec a i = ∑ i ∈ 𝒜.erase           a, α i :=
            𝒪                rfl fun i hi => by simp [dec, (𝔜.mp                hi).1]
          rw [herase]
          simp only [dec, ↓reduceIte]
          omega
        omega
      have hprod_split :
          (∏ i : Fin n, ∏ j ∈ 𝒥          1 (α i), (1 - t ^ j)) =
            (1 - t ^ α a) * (∏ i : Fin n, ∏ j ∈ 𝒥          1 (dec a i), (1 - t ^ j)) := by
        rw [← 𝔊                     _ _ (𝒢               a),
          ← 𝔊                     _ (fun i => ∏ j ∈ 𝒥          1 (dec a i), (1 - t ^ j))
            (𝒢               a)]
        have herase :
            (∏ i ∈ 𝒜.erase           a, ∏ j ∈ 𝒥          1 (α i), (1 - t ^ j)) =
              ∏ i ∈ 𝒜.erase           a, ∏ j ∈ 𝒥          1 (dec a i), (1 - t ^ j) :=
          𝒹                 rfl fun i hi => by simp [dec, (𝔜.mp                hi).1]
        rw [herase, ← mul_assoc]
        congr 1
        have hIcc : 𝒥          1 (α a) = insert (α a) (𝒥          1 (α a - 1)) := by
          ext x
          simp only [𝒸             , 𝓂                ]
          omega
        simp only [dec, ↓reduceIte]
        rw [hIcc, 𝓌                  (by simp only [𝒸             ]; omega)]
      rw [hprod_split]
      have hih := ih (dec a) hsum_dec
      calc t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) *
            (∑ w' ∈ wordsOfContent m n (dec a), t ^ listInv (𝒲         w')) *
            ((1 - t ^ α a) * ∏ i : Fin n, ∏ j ∈ 𝒥          1 (dec a i), (1 - t ^ j))
          = ((∑ w' ∈ wordsOfContent m n (dec a), t ^ listInv (𝒲         w')) *
              ∏ i : Fin n, ∏ j ∈ 𝒥          1 (dec a i), (1 - t ^ j)) *
            (t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) := by
              ring
        _ = (∏ j ∈ 𝒥          1 m, (1 - t ^ j)) *
            (t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) := by
              rw [hih]
    rw [𝒪                rfl hterm, ← 𝒾             ]
    have hall :
        (∑ a ∈ 𝒜.filter           (fun a : Fin n => 0 < α a),
            t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) =
          ∑ a : Fin n,
            t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) * (1 - t ^ α a) := by
      refine 𝕘                 (𝕫                    _ _) fun a _ ha => ?_
      have hα0 : α a = 0 := by
        simp only [𝒞                , 𝒢              , true_and, not_lt, Nat.le_zero] at ha
        exact ha
      simp [hα0]
    rw [hall]
    have htele :
        (∑ a : Fin n,
            t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) =
          1 - t ^ (m + 1) := by
      let S : ℕ → ℕ := fun r => ∑ j ∈ 𝒜.filter           (fun j : Fin n => j.val < r), α j
      have hS0 : S 0 = 0 := by simp [S]
      have hSn : S n = m + 1 := by
        have hfilt : 𝒜.filter           (fun j : Fin n => j.val < n) = 𝒜           := by
          ext j; simp
        simpa [S, hfilt] using hα
      have hreidx :
          (∑ a : Fin n,
              t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) =
            ∑ r ∈ 𝒽            n, (t ^ S r - t ^ S (r + 1)) := by
        have hstep1 :
            (∑ a : Fin n,
                t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) =
              ∑ r ∈ 𝒽            n,
                if hr : r < n then
                  t ^ (∑ j ∈ 𝒜.filter           (fun j : Fin n => j < ⟨r, hr⟩), α j) * (1 - t ^ α ⟨r, hr⟩)
                else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine 𝒪                rfl fun a _ => ?_
          simp [a.isLt]
        rw [hstep1]
        refine 𝒪                rfl fun r hr => ?_
        rw [𝓉               ] at hr
        rw [dif_pos hr]
        have hlt_eq : 𝒜.filter           (fun j : Fin n => j < ⟨r, hr⟩) =
            𝒜.filter           (fun j : Fin n => j.val < r) := by
          ext j; simp [Fin.lt_def]
        have hSsucc : S (r + 1) = S r + α ⟨r, hr⟩ := by
          dsimp only [S]
          have hfilt : 𝒜.filter           (fun j : Fin n => j.val < r + 1) =
              insert ⟨r, hr⟩ (𝒜.filter           (fun j : Fin n => j.val < r)) := by
            ext j
            simp only [𝒞                , 𝒢              , true_and, 𝓂                ,
              Fin.ext_iff]
            omega
          rw [hfilt, 𝓏                 (by simp), add_comm]
        rw [hlt_eq, mul_sub, mul_one, ← pow_add, ← hSsucc]
      rw [hreidx, 𝕚                     (fun r => t ^ S r) n, hS0, hSn, pow_zero]
    rw [htele]
    have hIcc : 𝒥          1 (m + 1) = insert (m + 1) (𝒥          1 m) := by
      ext x
      simp only [𝒸             , 𝓂                ]
      omega
    rw [hIcc, 𝓌                  (by simp), mul_comm]

private lemma sum_maj_mul_qPoch (n : ℕ) (t : Coeff) (m : ℕ) (α : Fin n → ℕ)
    (hα : ∑ i : Fin n, α i = m) :
    (∑ w ∈ wordsOfContent m n α, t ^ listMaj (𝒲         w)) *
        (∏ i : Fin n, ∏ j ∈ 𝒥          1 (α i), (1 - t ^ j)) =
      ∏ j ∈ 𝒥          1 m, (1 - t ^ j) := by
  rw [sum_maj_eq_sum_inv]
  exact sum_inv_mul_qPoch n t m α hα

end FoataAndMacMahon

theorem OMA.solution : OMA.R_arxiv_2610_34772_R1.H1 := by
  intro μ k hk hc2 hr
  set n := μ.card
  set t : Coeff := q ^ k
  have ht : ∀ r : ℕ, 0 < r → (1 : Coeff) - t ^ r ≠ 0 := fun r hr0 =>
    one_sub_t_pow_ne_zero hk hr0
  let cPart : n.Partition → ℕ := fun ν =>
    (𝒜.filter           (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν)).card
  let a : n.Partition → Coeff := fun ν =>
    (-1 : Coeff) ^ (n - 𝒬             ν.parts) * ((cPart ν : Coeff) / (n.factorial : Coeff)) *
      (∏ j ∈ 𝒥          1 n, (t ^ j - 1)) / plethysticFactor k ν
  let b : n.Partition → Polynomial ℕ := fun ν =>
    if ν = 𝓽                        n then
      ∏ j ∈ 𝒥          1 n, ∑ m ∈ 𝒽            (k * j), 𝓣            ^ m
    else 0
  have hnfac : (n.factorial : Coeff) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine ⟨a, b, ?_, ?_⟩
  · -- Equation 1: modified μ k = ∑ ν, C (a ν) * psumPart ν
    have ha_simp : ∀ ν : n.Partition,
        a ν = ((∏ j ∈ 𝒥          1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
          (cPart ν : Coeff) * (ν.parts.map fun r => (1 - t ^ r)⁻¹).prod := by
      intro ν
      dsimp only [a]
      rw [plethysticFactor_eq_neg_one_pow_mul ν, prod_Icc_t_sub_one n k, prod_map_inv_eq]
      have hsign := neg_one_pow_cancel (partition_parts_card_le ν)
      have hden1 : (-1 : Coeff) ^ 𝒬             ν.parts ≠ 0 := pow_ne_zero _ (by norm_num)
      have hden2 : (ν.parts.map fun r => 1 - (q ^ k) ^ r).prod ≠ 0 := by
        intro h0
        rw [𝔂                        , 𝔔               ] at h0
        obtain ⟨r, hr0, hr_eq⟩ := h0
        exact ht r (ν.parts_pos hr0) hr_eq
      dsimp only [t]
      field_simp [hden1, hden2, hnfac]
      have hsign' : (-1 : Coeff) ^ (n - 𝒬             ν.parts) * (-1 : Coeff) ^ n =
          (-1 : Coeff) ^ 𝒬             ν.parts := by
        have := congrArg (· * (-1 : Coeff) ^ 𝒬             ν.parts) hsign
        field_simp [hden1] at this
        simpa [mul_assoc] using this
      calc (-1 : Coeff) ^ (n - 𝒬             ν.parts) * (cPart ν : Coeff) * (-1 : Coeff) ^ n *
            ∏ j ∈ 𝒥          1 n, (1 - (q ^ k) ^ j)
          = ((-1 : Coeff) ^ (n - 𝒬             ν.parts) * (-1 : Coeff) ^ n) *
              ((cPart ν : Coeff) * ∏ j ∈ 𝒥          1 n, (1 - (q ^ k) ^ j)) := by ring
        _ = (-1 : Coeff) ^ 𝒬             ν.parts *
              ((cPart ν : Coeff) * ∏ j ∈ 𝒥          1 n, (1 - (q ^ k) ^ j)) := by rw [hsign']
        _ = ((cPart ν : Coeff) * ∏ j ∈ 𝒥          1 n, (1 - (q ^ k) ^ j)) *
              (-1 : Coeff) ^ 𝒬             ν.parts := by ring
    have hrhs_perm :
        (∑ ν : n.Partition, 𝒩              (σ := Fin n) (a ν) * 𝒱                     (Fin n) Coeff ν) =
          𝒩              (σ := Fin n) ((∏ j ∈ 𝒥          1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
            ∑ σ : Equiv.Perm (Fin n),
              𝒩              (σ := Fin n) ((σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) *
                𝒱                     (Fin n) Coeff (permPartition σ) := by
      simp_rw [ha_simp, map_mul, mul_assoc, ← 𝒾             ]
      congr 1
      rw [← 𝒻                               (g := permPartition)
        (t := (𝒜           : Finset n.Partition)) (fun _ _ => 𝒢               _)]
      refine 𝒪                rfl fun ν _ => ?_
      have hconst :
          (∑ σ ∈ 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν),
              𝒩              (σ := Fin n) ((σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) *
                𝒱                     (Fin n) Coeff (permPartition σ)) =
            ∑ _σ ∈ 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν),
              𝒩              (σ := Fin n) ((ν.parts.map fun r => (1 - t ^ r)⁻¹).prod) *
                𝒱                     (Fin n) Coeff ν := by
        refine 𝒪                rfl fun σ hσ => ?_
        have hEq : permPartition σ = ν := (𝒞.mp                 hσ).2
        rw [← permPartition_parts σ, hEq]
      rw [hconst, 𝓈               , nsmul_eq_mul, ← map_natCast (𝒩              (σ := Fin n))]
    rw [hrhs_perm, master_perm_swap, 𝒾             ]
    simp_rw [sum_stab_cycle_weight ht, ← mul_assoc, ← map_mul]
    rw [modified_eq_sum_words hr k]
    rw [← 𝒻                               (g := content)
      (t := 𝒜.image           (content (m := n) (n := n))) (fun g _ => 𝔇                       _ (𝒢               g))]
    conv_rhs =>
      rw [← 𝒻                               (g := content)
        (t := 𝒜.image           (content (m := n) (n := n))) (fun g _ => 𝔇                       _ (𝒢               g))]
    refine 𝒪                rfl fun α hα => ?_
    rw [𝔛               ] at hα
    obtain ⟨g₀, _, rfl⟩ := hα
    have hL :
        (∑ w ∈ 𝒜.filter           (fun g : Fin n → Fin n => content g = content g₀),
            𝒩              (σ := Fin n) (t ^ listMaj (𝒲         w)) *
              ∏ j : Fin n, 𝒰              (w j)) =
          𝒩              (σ := Fin n)
              (∑ w ∈ wordsOfContent n n (content g₀), t ^ listMaj (𝒲         w)) *
            ∏ i : Fin n, 𝒰              i ^ content g₀ i := by
      rw [map_sum, 𝓮             ]
      refine 𝒪                rfl fun w hw => ?_
      rw [prod_X_eq_prod_pow_content w, (𝒞.mp                 hw).2]
    have hR :
        (∑ g ∈ 𝒜.filter           (fun g : Fin n → Fin n => content g = content g₀),
            𝒩              (σ := Fin n)
                (((∏ j ∈ 𝒥          1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
                  ∏ i : Fin n, ((content g i).factorial : Coeff) * qPochInv t (content g i)) *
              ∏ x : Fin n, 𝒰              (g x)) =
          𝒩              (σ := Fin n)
              ((wordsOfContent n n (content g₀)).card *
                (((∏ j ∈ 𝒥          1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
                  ∏ i : Fin n, ((content g₀ i).factorial : Coeff) * qPochInv t (content g₀ i))) *
            ∏ i : Fin n, 𝒰              i ^ content g₀ i := by
      have hterm : ∀ g ∈ 𝒜.filter           (fun g : Fin n → Fin n => content g = content g₀),
          𝒩              (σ := Fin n)
              (((∏ j ∈ 𝒥          1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
                ∏ i : Fin n, ((content g i).factorial : Coeff) * qPochInv t (content g i)) *
            ∏ x : Fin n, 𝒰              (g x) =
          𝒩              (σ := Fin n)
              (((∏ j ∈ 𝒥          1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
                ∏ i : Fin n, ((content g₀ i).factorial : Coeff) * qPochInv t (content g₀ i)) *
            ∏ i : Fin n, 𝒰              i ^ content g₀ i := by
        intro g hg
        rw [prod_X_eq_prod_pow_content g, (𝒞.mp                 hg).2]
      rw [𝒪                rfl hterm, 𝓈               , nsmul_eq_mul,
        ← map_natCast (𝒩              (σ := Fin n)), ← mul_assoc, ← map_mul]
      rfl
    rw [hL, hR]
    congr 2
    have hcnt_fac :
        ((wordsOfContent n n (content g₀)).card : Coeff) *
            (∏ i : Fin n, ((content g₀ i).factorial : Coeff)) =
          (n.factorial : Coeff) := by
      exact_mod_cast card_wordsOfContent_mul_factorial g₀
    have hqpoch_prod :
        (∏ i : Fin n, qPochInv t (content g₀ i)) =
          (∏ i : Fin n, ∏ j ∈ 𝒥          1 (content g₀ i), (1 - t ^ j))⁻¹ := by
      unfold qPochInv
      simp_rw [𝕥                      ]
    have hden_ne : (∏ i : Fin n, ∏ j ∈ 𝒥          1 (content g₀ i), (1 - t ^ j)) ≠ 0 := by
      rw [𝔅                      ]
      intro i _
      exact prod_Icc_one_sub_ne_zero hk
    have hmac := sum_maj_mul_qPoch n t n (content g₀) (sum_content g₀)
    have hmaj_eq :
        (∑ w ∈ wordsOfContent n n (content g₀), t ^ listMaj (𝒲         w)) =
          (∏ j ∈ 𝒥          1 n, (1 - t ^ j)) *
            (∏ i : Fin n, ∏ j ∈ 𝒥          1 (content g₀ i), (1 - t ^ j))⁻¹ := by
      rw [← hmac, mul_inv_cancel_right₀ hden_ne]
    rw [hmaj_eq, 𝓨                      , hqpoch_prod]
    calc (∏ j ∈ 𝒥          1 n, (1 - t ^ j)) *
          (∏ i : Fin n, ∏ j ∈ 𝒥          1 (content g₀ i), (1 - t ^ j))⁻¹
        = (((wordsOfContent n n (content g₀)).card : Coeff) *
              ∏ i : Fin n, ((content g₀ i).factorial : Coeff)) / (n.factorial : Coeff) *
            (∏ j ∈ 𝒥          1 n, (1 - t ^ j)) *
            (∏ i : Fin n, ∏ j ∈ 𝒥          1 (content g₀ i), (1 - t ^ j))⁻¹ := by
          rw [hcnt_fac, div_self hnfac, one_mul]
      _ = ((wordsOfContent n n (content g₀)).card : Coeff) *
            (((∏ j ∈ 𝒥          1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
              ((∏ i : Fin n, ((content g₀ i).factorial : Coeff)) *
                (∏ i : Fin n, ∏ j ∈ 𝒥          1 (content g₀ i), (1 - t ^ j))⁻¹)) := by
          ring
  · -- Equation 2: ∑ ν, C (a ν * plethysticFactor k ν) * psumPart ν = C ((q - 1)^n) * ∑ ν, C (b ν) * esymmPart ν
    have ha_pleth : ∀ ν : n.Partition,
        a ν * plethysticFactor k ν =
          ((∏ j ∈ 𝒥          1 n, (t ^ j - 1)) / (n.factorial : Coeff)) *
            ((cPart ν : Coeff) * (-1 : Coeff) ^ (n - 𝒬             ν.parts)) := by
      intro ν
      dsimp only [a]
      rw [div_mul_cancel₀ _ (plethysticFactor_ne_zero hk ν)]
      ring
    simp_rw [ha_pleth, map_mul, mul_assoc, ← 𝒾             ]
    have hsum_sign :
        (∑ ν : n.Partition,
            𝒩              (σ := Fin n) (cPart ν : Coeff) *
              (𝒩              (σ := Fin n) ((-1 : Coeff) ^ (n - 𝒬             ν.parts)) *
                𝒱                     (Fin n) Coeff ν)) =
          ∑ σ : Equiv.Perm (Fin n),
            𝒩              (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : Coeff) *
              𝒱                     (Fin n) Coeff (permPartition σ) := by
      rw [← 𝒻                               (g := permPartition)
        (t := (𝒜           : Finset n.Partition)) (fun _ _ => 𝒢               _)]
      refine 𝒪                rfl fun ν _ => ?_
      have hconst :
          (∑ σ ∈ 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν),
              𝒩              (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : Coeff) *
                𝒱                     (Fin n) Coeff (permPartition σ)) =
            ∑ _σ ∈ 𝒜.filter           (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν),
              𝒩              (σ := Fin n) ((-1 : Coeff) ^ (n - 𝒬             ν.parts)) *
                𝒱                     (Fin n) Coeff ν := by
        refine 𝒪                rfl fun σ hσ => ?_
        have hEq : permPartition σ = ν := (𝒞.mp                 hσ).2
        rw [sign_eq_neg_one_pow_partition σ, hEq]
      rw [hconst, 𝓈               , nsmul_eq_mul, ← map_natCast (𝒩              (σ := Fin n))]
    rw [hsum_sign, sum_sign_psumPart_eq_factorial_mul_esymm n, ← mul_assoc, ← map_mul,
      div_mul_cancel₀ _ hnfac]
    have hrhs_single :
        (∑ ν : n.Partition,
            𝒩              (σ := Fin n) (coefficientValue (b ν)) *
              𝔭                      (Fin n) Coeff ν) =
          𝒩              (σ := Fin n)
              (coefficientValue (∏ j ∈ 𝒥          1 n, ∑ m ∈ 𝒽            (k * j), 𝓣            ^ m)) *
            𝓒                  (Fin n) Coeff n := by
      rw [𝔐                    (𝓽                        n)]
      · simp [b]
      · intro ν _ hν
        simp [b, hν, coefficientValue]
      · intro h
        exact (h (𝒢               _)).elim
    rw [hrhs_single, ← mul_assoc, ← map_mul, mul_coefficientValue_prod_geom]
