import OMAStatements.S_mo_415664
open Finite renaming injective_iff_bijective → 𝓮
open Finset renaming mem_filter → 𝒜,univ → 𝒞,mem_univ → 𝒢,sum_congr → 𝒩,prod_congr → 𝒯,sum_eq_zero → 𝒱,sum_eq_single → 𝒳,prod_ne_zero_iff → 𝒴,mem_erase → 𝒷,sum_add_distrib → 𝒸,prod_mul_distrib → 𝒹,prod_bij → 𝒽,single_le_sum → 𝒾,mem_sigma → 𝒿,disjoint_left → 𝓁,mem_image → 𝓃,card_image_of_injective → 𝓅,cons → 𝓆,mem_singleton → 𝓇,mem_cons_self → 𝓈,sum_bij → 𝓊,mul_prod_erase → 𝓋,prod_sigma' → 𝓌,mul_sum → 𝓍,sum_filter_add_sum_filter_not → 𝓎,range → 𝓑,sum_subset → 𝓒,mem_union → 𝓖,mem_range → 𝓗,prod_inv_distrib → 𝓘,mem_cons_of_mem → 𝓚,prod_union → 𝓠,prod_image → 𝓡,subset_univ → 𝓧,sum_mul → 𝓩,mem_insert → 𝓪,mem_attach → 𝓫,card_univ → 𝓭,add_sum_erase → 𝓰,card_bij → 𝓱,card_le_card → 𝓲,sum_le_sum → 𝓵,sum_filter → 𝓶,mem_cons → 𝓸,card_singleton → 𝓼,prod_eq_zero → 𝓾,eq_empty_iff_forall_notMem → 𝔁,prod_const → 𝔂,card_range → 𝔃,card_empty → 𝔄,sum_image → 𝔈,sum_comm → 𝔊,prod_div_distrib → 𝔒,cons_induction → 𝔗,sum_singleton → 𝔙,filter_subset → 𝔚,sum_product' → 𝔜,mem_biUnion → 𝔞,sum_insert → 𝔡,prod_empty → 𝔢,card_sigma → 𝔣,prod_cons → 𝔤,prod_pow → 𝔧,univ_nonempty → 𝕩,sum_union → 𝕪,sum_sub_distrib → 𝕫,sum_range_one → 𝕬,sum_pair → 𝕭,sum_neg_distrib → 𝕮,sum_ite_eq' → 𝕯,sum_biUnion → 𝕰,subset_cons → 𝕱,smul_sum → 𝕲,singleton_nonempty → 𝕳,prod_pair → 𝕴,prod_filter_mul_prod_filter_not → 𝕵,prod_eq_one → 𝕶,prod_const_one → 𝕷,mem_product → 𝕸,mem_powerset → 𝕹,mem_Ioi → 𝕺,insert_nonempty → 𝕻,card_erase_of_mem → 𝕼,card_biUnion → 𝕽,Ioi → 𝕾
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝒪,antidiagonal → 𝒰
open Fintype renaming card_fin → 𝓢,sum_option → 𝓿,card_option → 𝔘,sum_sum_type → 𝕟,prod_sum_type → 𝕠,prod_option → 𝕡,card_fun → 𝕢
open Function renaming Injective → 𝒲,comp_apply → 𝒻
open Int renaming cast_sum → 𝓜,units_eq_one_or → 𝓥,natCast_nonneg → 𝓨,cast_mul → 𝓳,cast_injective → 𝔇,castRingHom → 𝔭,cast_zero → 𝔮
open List renaming ofFn → 𝔔,get_eq_getElem → 𝔟,getElem_ofFn → 𝔦,length_ofFn → 𝔪
open Matrix renaming of → 𝓽,det → 𝔀,of_apply → 𝔥,vandermonde_apply → 𝕣,vandermonde → 𝕤,det_vandermonde → 𝕥,det_permute' → 𝕦,det_permute → 𝕧,det_apply → 𝕨
open MvPolynomial renaming coeff → 𝒥,X → 𝒦,rename → 𝒵,coeff_monomial → 𝒶,coeff_homogeneousComponent → 𝓀,coeff_mul → 𝓉,homogeneousComponent → 𝓏,coeff_X → 𝓐,coeff_smul → 𝓓,coeff_sum → 𝓔,monomial → 𝓙,smul_monomial → 𝓛,coeff_zero → 𝓣,C → 𝓷,aeval_X → 𝔏,aeval → 𝔑,ringHom_ext → 𝔳,rename_monomial → 𝔴,rename_injective → 𝔵,rename_X → 𝔶,renameEquiv → 𝔷,optionEquivLeft_X_some → 𝔸,optionEquivLeft_X_none → 𝔹,optionEquivLeft → 𝔾,monomial_eq → 𝕀,isHomogeneous_zero → 𝕁,induction_on' → 𝕂,coeff_one → 𝕄,coeff_neg → 𝕆,coeff_monomial_mul' → 𝕊,coeff_coe → 𝕌,coeff_C → 𝕍,algHom_ext → 𝕏,X_ne_zero → 𝕐
open Nat renaming zero_le → 𝓂,eq_zero_of_le_zero → 𝓬,sub_add_cancel → 𝓴,strong_induction_on → 𝓹,pos_of_ne_zero → 𝔅,lt_succ_iff → 𝔐,sub_zero → 𝔛,lt_of_succ_le → 𝔨,add_sub_of_le → 𝔩,zero_lt_succ → 𝔫,le_of_not_lt → 𝔬,ne_of_gt → 𝔯,cast_sum → 𝔰,le_succ → 𝔲
open Option renaming some_injective → 𝓻
open Polynomial renaming X → 𝓦,C → 𝓯,coeff_eq_zero_of_degree_lt → 𝓺,finsetSum_coeff → 𝔉,coeff_C_mul → 𝔎,IsRoot → 𝔖,leadingCoeff → 𝕓,eval_prod → 𝕔,evalRingHom → 𝕕,eval → 𝕖,dvd_iff_isRoot → 𝕗,degree_sub_le → 𝕘,degree_prod_le → 𝕙,degree_one_le → 𝕚,degree_mul_le → 𝕛,degree_X_pow → 𝕜,degree_X_le → 𝕝,degree_C_le → 𝕞


namespace OMA.P_mo_415664

open OMA.S_mo_415664
open scoped BigOperators

/-! ### Section 1: Young Diagram helpers -/

lemma q0 {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) : c.1 < μ.card := by
  have hsub : (𝓑            (c.1 + 1)).image (fun i => (i, 0)) ⊆ μ.cells := by
    intro x hx
    rcases 𝓃.mp                hx with ⟨i, hi, rfl⟩
    exact μ.up_left_mem (𝔐.mp               (𝓗.mp                hi)) (𝓂           c.2) hc
  have hcard := 𝓲                   hsub
  rw [𝓅                              _ (fun a b h => by simpa using h), 𝔃                ] at hcard
  exact 𝔨                 hcard

lemma q1 {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) : c.2 < μ.card := by
  have hsub : (𝓑            (c.2 + 1)).image (fun j => (0, j)) ⊆ μ.cells := by
    intro x hx
    rcases 𝓃.mp                hx with ⟨j, hj, rfl⟩
    exact μ.up_left_mem (𝓂           c.1) (𝔐.mp               (𝓗.mp                hj)) hc
  have hcard := 𝓲                   hsub
  rw [𝓅                              _ (fun a b h => by simpa using h), 𝔃                ] at hcard
  exact 𝔨                 hcard

lemma q2 {k : ℕ} {μ : YoungDiagram} :
    μ ∈ diagramsOfCard k ↔ μ.card = k := by
  classical
  unfold diagramsOfCard
  simp only [𝓃               , 𝓫                , true_and, Subtype.exists, 𝒜                ,
    𝕹                  ]
  constructor
  · rintro ⟨s, ⟨_, hcard, _⟩, rfl⟩
    exact hcard
  · intro hcard
    refine ⟨μ.cells, ⟨?_, hcard, fun c hc a ha b hb => μ.up_left_mem ha hb hc⟩, ?_⟩
    · intro c hc
      rw [𝕸                 , 𝓗               , 𝓗               , ← hcard]
      exact ⟨q0 hc, q1 hc⟩
    · ext c; rfl

lemma q3 {μ : YoungDiagram} {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra h
  have h0 : (i, 0) ∈ μ := μ.mem_iff_lt_rowLen.mpr (𝔅                  h)
  have hlt : i < μ.colLen 0 := μ.mem_iff_lt_colLen.mp h0
  omega

lemma q4 {μ : YoungDiagram} {n : ℕ} :
    μ.colLen 0 ≤ n ↔ ∀ i ≥ n, μ.rowLen i = 0 := by
  constructor
  · intro h i hi
    exact q3 (h.trans hi)
  · intro h
    by_contra hlt
    push Not at hlt
    have hmem : (n, 0) ∈ μ := μ.mem_iff_lt_colLen.mpr hlt
    have hpos : 0 < μ.rowLen n := μ.mem_iff_lt_rowLen.mp hmem
    have h0 := h n le_rfl
    omega

lemma q5 {μ : YoungDiagram} {n : ℕ} (hn : μ.colLen 0 ≤ n) :
    μ.card = ∑ i : Fin n, μ.rowLen i.1 := by
  have hpart : μ.cells = (𝒞           : Finset (Fin n)).biUnion (fun i => μ.row i.1) := by
    ext ⟨a, b⟩
    simp only [YoungDiagram.mem_cells, 𝔞                 , 𝒢              , true_and,
      YoungDiagram.mem_row_iff]
    constructor
    · intro hab
      have ha : a < μ.colLen 0 := μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (𝓂           b) hab)
      exact ⟨⟨a, ha.trans_le hn⟩, hab, rfl⟩
    · rintro ⟨i, hab, _⟩
      exact hab
  have hdisj : Set.PairwiseDisjoint (↑(𝒞           : Finset (Fin n))) (fun i : Fin n => μ.row i.1) := by
    intro i _ j _ hij
    change Disjoint (μ.row i.1) (μ.row j.1)
    rw [𝓁                   ]
    intro c hci hcj
    have h1 := (YoungDiagram.mem_row_iff.mp hci).2
    have h2 := (YoungDiagram.mem_row_iff.mp hcj).2
    exact hij (Fin.ext (h1.symm.trans h2))
  calc μ.card = μ.cells.card := rfl
    _ = ((𝒞           : Finset (Fin n)).biUnion (fun i => μ.row i.1)).card := by rw [hpart]
    _ = ∑ i : Fin n, (μ.row i.1).card := 𝕽                   hdisj
    _ = ∑ i : Fin n, μ.rowLen i.1 := by
        refine 𝒩                rfl fun i _ => (μ.rowLen_eq_card).symm

/-- Staircase shift `δ_n(i) = n - 1 - i`. -/
def q6 (n : ℕ) (i : Fin n) : ℕ := n - 1 - i.1

/-- `μ + δ_n` as a function `Fin n → ℕ`. -/
def q7 (n : ℕ) (μ : YoungDiagram) (i : Fin n) : ℕ :=
  μ.rowLen i.1 + q6 n i

lemma q8 (n : ℕ) (μ : YoungDiagram) : StrictAnti (q7 n μ) := by
  intro i j hij
  dsimp [q7, q6]
  have hrow : μ.rowLen j.1 ≤ μ.rowLen i.1 := μ.rowLen_anti i.1 j.1 (le_of_lt hij)
  omega

lemma q9 {n : ℕ} {e : Fin n → ℕ} (he : StrictAnti e) :
    ∀ a b : Fin n, a ≤ b → b.1 - a.1 ≤ e a - e b := by
  have hrec : ∀ d : ℕ, ∀ a b : Fin n, b.1 = a.1 + d → d ≤ e a - e b := by
    intro d
    induction d with
    | zero => intros; omega
    | succ d ih =>
      intro a b hb
      have ha1 : a.1 + 1 < n := by omega
      let a' : Fin n := ⟨a.1 + 1, ha1⟩
      have h1 : e a' < e a := he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1))
      have h2 : d ≤ e a' - e b := ih a' b (by show b.1 = (a.1 + 1) + d; omega)
      have h3 : e b ≤ e a' := by
        have hle : a' ≤ b := Fin.mk_le_mk.mpr (by omega)
        exact he.antitone hle
      omega
  intro a b hab
  exact hrec (b.1 - a.1) a b (by omega)

lemma q10 {n : ℕ} {e : Fin n → ℕ} (he : StrictAnti e) :
    ∃! μ : YoungDiagram, μ.colLen 0 ≤ n ∧ q7 n μ = e := by
  have hge : ∀ i : Fin n, q6 n i ≤ e i := by
    intro i
    by_cases hn : n = 0
    · subst hn; exact i.elim0
    · let last : Fin n := ⟨n - 1, by omega⟩
      have hgap := q9 he i last (Fin.mk_le_mk.mpr (by omega))
      dsimp [q6, last] at hgap ⊢
      omega
  let w : List ℕ := 𝔔         (fun i : Fin n => e i - q6 n i)
  have hw_anti : ∀ i j : Fin n, i ≤ j → e j - q6 n j ≤ e i - q6 n i := by
    intro i j hij
    have hgap := q9 he i j hij
    have hle : e j ≤ e i := he.antitone hij
    have h1 := hge i
    have h2 := hge j
    have hij' : i.1 ≤ j.1 := hij
    have hi' : i.1 < n := i.2
    have hj' : j.1 < n := j.2
    dsimp [q6] at h1 h2 ⊢
    omega
  have hw_sorted : w.SortedGE := by
    intro a b hab
    have hlen : w.length = n := by simp [w]
    simp only [𝔟                  , w, 𝔦                ]
    exact hw_anti ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (Fin.mk_le_mk.mpr hab)
  let μ : YoungDiagram := YoungDiagram.ofRowLens w hw_sorted
  have hrow_lt : ∀ i : Fin n, μ.rowLen i.1 = e i - q6 n i := by
    intro i
    have hlen : i.1 < w.length := by simp [w]
    have h1 := YoungDiagram.rowLen_ofRowLens (w := w) (hw := hw_sorted) ⟨i.1, hlen⟩
    simpa [μ, w] using h1
  have hcol : μ.colLen 0 ≤ n := by
    rw [q4]
    intro i hi
    by_contra hne
    have hmem : (i, 0) ∈ μ := μ.mem_iff_lt_rowLen.mpr (𝔅                  hne)
    rw [YoungDiagram.mem_ofRowLens] at hmem
    rcases hmem with ⟨hlt, _⟩
    simp only [w, 𝔪               ] at hlt
    omega
  refine ⟨μ, ⟨hcol, ?_⟩, ?_⟩
  · funext i
    dsimp [q7]
    rw [hrow_lt i]
    exact 𝓴                  (hge i)
  · rintro μ' ⟨hcol', hsh'⟩
    ext ⟨i, j⟩
    change (i, j) ∈ μ' ↔ (i, j) ∈ μ
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < n
    · have h1 : μ'.rowLen i + q6 n ⟨i, hi⟩ = e ⟨i, hi⟩ := congrFun hsh' ⟨i, hi⟩
      have h2 : μ.rowLen i = e ⟨i, hi⟩ - q6 n ⟨i, hi⟩ := hrow_lt ⟨i, hi⟩
      have heq : μ'.rowLen i = μ.rowLen i := by omega
      rw [heq]
    · have h1 : μ'.rowLen i = 0 := q3 (hcol'.trans (𝔬                hi))
      have h2 : μ.rowLen i = 0 := q3 (hcol.trans (𝔬                hi))
      rw [h1, h2]

/-! ### Section 2: Alternants, Vandermonde, and Schur Polynomials -/

lemma q11 (n : ℕ) (α : Fin n → ℕ) :
    alternant n α =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (𝒦              i : MvPolynomial (Fin n) ℤ) ^ α (σ i) := by
  unfold alternant
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) _).symm.trans ?_
  refine 𝒩                rfl fun σ _ => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  exact (Equiv.prod_comp σ (fun i => (𝒦              (σ⁻¹ i) : MvPolynomial (Fin n) ℤ) ^ α i)).symm.trans
    (𝒯                 rfl fun i _ => by simp)

lemma q12 (n : ℕ) (α : Fin n → ℕ) :
    alternant n α = 𝔀          (𝓽         fun i j : Fin n => (𝒦              i : MvPolynomial (Fin n) ℤ) ^ α j) := by
  rw [𝕨               ]
  unfold alternant
  refine 𝒩                rfl fun σ _ => ?_
  simp only [𝔥              , Units.smul_def]

lemma q13 (n : ℕ) :
    vandermonde n = alternant n (q6 n) := by
  rw [q12]
  let rev : Equiv.Perm (Fin n) := Fin.revPerm
  let v : Fin n → MvPolynomial (Fin n) ℤ := fun j => 𝒦              j
  have h1 : 𝔀          (𝓽         fun i j : Fin n => v i ^ q6 n j) =
      𝔀          (𝕤                  (v ∘ rev)) := by
    have hperm : 𝔀          (𝓽         fun i j : Fin n => v i ^ q6 n j) =
        𝔀          (𝓽         fun i j : Fin n => v (rev i) ^ q6 n (rev j)) := by
      have hsub : (𝓽         fun i j : Fin n => v (rev i) ^ q6 n (rev j)) =
          ((𝓽         fun i j : Fin n => v i ^ q6 n j).submatrix rev id).submatrix id rev := rfl
      rw [hsub, 𝕦                  , 𝕧                 ]
      rw [← mul_assoc]
      have hsq : ((Equiv.Perm.sign rev : ℤˣ) : ℤ) * ((Equiv.Perm.sign rev : ℤˣ) : ℤ) = 1 := by
        rcases 𝓥                   (Equiv.Perm.sign rev) with h | h <;> simp [h]
      have hsq' : (((Equiv.Perm.sign rev : ℤˣ) : ℤ) : MvPolynomial (Fin n) ℤ) *
          (((Equiv.Perm.sign rev : ℤˣ) : ℤ) : MvPolynomial (Fin n) ℤ) = 1 := by
        exact_mod_cast hsq
      rw [hsq', one_mul]
    rw [hperm]
    congr 1
    ext i j
    simp only [𝔥              , 𝕣                       , 𝒻                  , rev, Fin.revPerm_apply,
      q6, Fin.val_rev]
    have hj : j.1 < n := j.2
    have hsub : n - 1 - (n - (j.1 + 1)) = j.1 := by omega
    rw [hsub]
  rw [h1, 𝕥                     ]
  unfold vandermonde
  symm
  calc ∏ i : Fin n, ∏ j ∈ 𝕾          i, ((v ∘ rev) j - (v ∘ rev) i)
      = ∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j), (v (rev j) - v (rev i)) := by
        refine 𝒯                 rfl fun i _ => 𝒯                 ?_ fun _ _ => rfl
        ext j; simp [𝕺             ]
    _ = ∏ a : Fin n, ∏ b ∈ 𝒞.filter           (fun b : Fin n => b < a), (v b - v a) := by
        refine (𝒯                 rfl fun i _ => ?_).trans
          (Equiv.prod_comp rev (fun a => ∏ b ∈ 𝒞.filter           (fun b : Fin n => b < a), (v b - v a)))
        refine 𝒽               (fun j _ => rev j) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [𝒜                , 𝒢              , true_and] at hj ⊢
          show (rev j).1 < (rev i).1
          simp only [rev, Fin.revPerm_apply, Fin.val_rev]
          omega
        · intro j₁ _ j₂ _ h; exact rev.injective h
        · intro b hb
          refine ⟨rev b, ?_, by simp [rev]⟩
          simp only [𝒜                , 𝒢              , true_and] at hb ⊢
          have hb' : b.1 < (rev i).1 := hb
          simp only [rev, Fin.revPerm_apply, Fin.val_rev] at hb'
          show i.1 < (rev b).1
          simp only [rev, Fin.revPerm_apply, Fin.val_rev]
          have := i.2
          have := b.2
          omega
        · intro j _; rfl
    _ = ∏ b : Fin n, ∏ a ∈ 𝒞.filter           (fun a : Fin n => b < a), (v b - v a) := by
        rw [𝓌                 , 𝓌                 ]
        refine 𝒽               (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [𝒿               , 𝒢              , 𝒜                , true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
        · intro q hq
          refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [𝒿               , 𝒢              , 𝒜                , true_and] at hq ⊢
          exact hq
        · intro _ _; rfl

lemma q14 {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (𝒦              i - 𝒦              j : MvPolynomial (Fin n) ℤ) ≠ 0 := by
  intro hsub
  have hEq : (𝒦              i : MvPolynomial (Fin n) ℤ) = 𝒦              j := sub_eq_zero.mp hsub
  have hc := congrArg (𝒥                  (Finsupp.single i 1)) hEq
  rw [𝓐                   , 𝓐                   ] at hc
  have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
    intro h
    have := congrArg (fun f => f j) h
    simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij.symm] at this
  simp [hne] at hc

lemma q15 (n : ℕ) : vandermonde n ≠ 0 := by
  unfold vandermonde
  rw [𝒴                      ]
  intro i _
  rw [𝒴                      ]
  intro j hj
  simp only [𝒜                , 𝒢              , true_and] at hj
  exact q14 (ne_of_lt hj)

lemma q16 (n : ℕ) (α : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) :
    𝒵                   τ (alternant n α) = (Equiv.Perm.sign τ : ℤ) • alternant n α := by
  unfold alternant
  rw [map_sum, 𝕲              ]
  refine (Equiv.sum_comp (Equiv.mulLeft τ⁻¹) _).symm.trans ?_
  refine 𝒩                rfl fun σ _ => ?_
  change 𝒵                   τ ((Equiv.Perm.sign (τ⁻¹ * σ) : ℤ) • ∏ i : Fin n, 𝒦              ((τ⁻¹ * σ) i) ^ α i) =
    (Equiv.Perm.sign τ : ℤ) • ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, 𝒦              (σ i) ^ α i)
  simp only [map_zsmul, map_prod, map_pow, 𝔶                    , Equiv.Perm.mul_apply, smul_smul]
  have hτ : ∀ i, τ (τ⁻¹ (σ i)) = σ i := fun i => τ.apply_symm_apply (σ i)
  simp_rw [hτ]
  congr 1
  rw [map_mul, Equiv.Perm.sign_inv]
  simp only [Units.val_mul]

lemma q17 (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    𝒵                   τ (vandermonde n) = (Equiv.Perm.sign τ : ℤ) • vandermonde n := by
  rw [q13, q16]

/-- A polynomial `P` is alternating if `rename τ P = sign τ • P` for all `τ`. -/
def q18 {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), 𝒵                   τ P = (Equiv.Perm.sign τ : ℤ) • P

lemma q19 (n : ℕ) (α : Fin n → ℕ) : q18 (alternant n α) :=
  q16 n α

/-- Evaluation homomorphism replacing `X i` with `X j` and fixing all other variables. -/
noncomputable def q20 {n : ℕ} (i j : Fin n) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  𝔑                  (fun k => if k = i then 𝒦              j else 𝒦              k)

lemma q21 {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {P : MvPolynomial (Fin n) ℤ} (hP : q20 i j P = 0) :
    (𝒦              i - 𝒦              j : MvPolynomial (Fin n) ℤ) ∣ P := by
  let e : Option {k : Fin n // k ≠ i} ≃ Fin n := Equiv.optionSubtypeNe i
  let φ : MvPolynomial (Fin n) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {k : Fin n // k ≠ i} ℤ) :=
    (𝔷                        ℤ e.symm).trans (𝔾                            ℤ {k : Fin n // k ≠ i})
  let j' : {k : Fin n // k ≠ i} := ⟨j, hij.symm⟩
  have hφ_Xi : φ (𝒦              i) = 𝓦            := by
    have he : e.symm i = none := e.symm_apply_eq.mpr rfl
    simp [φ, he, 𝔹                                  ]
  have hφ_Xk : ∀ k : {k : Fin n // k ≠ i}, φ (𝒦              k.1) = 𝓯            (𝒦              k) := by
    intro k
    have he : e.symm k.1 = some k := e.symm_apply_eq.mpr rfl
    simp [φ, he, 𝔸                                  ]
  have hφ_Xj : φ (𝒦              j) = 𝓯            (𝒦              j') := hφ_Xk j'
  have hroot : 𝔖                 (φ P) (𝒦              j') := by
    rw [𝔖                ]
    have hinj : 𝒲                  (𝒵                   (R := ℤ) (Subtype.val : {k : Fin n // k ≠ i} → Fin n)) :=
      𝔵                             _ Subtype.val_injective
    apply hinj
    rw [map_zero]
    let evalHom : Polynomial (MvPolynomial {k : Fin n // k ≠ i} ℤ) →+* MvPolynomial {k : Fin n // k ≠ i} ℤ :=
      𝕕                      (𝒦              j')
    let ψ₁ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℤ :=
      (𝒵                   (Subtype.val : {k : Fin n // k ≠ i} → Fin n)).toRingHom.comp
        (evalHom.comp φ.toAlgHom.toRingHom)
    have hψ : ψ₁ = (q20 i j).toRingHom := by
      apply 𝔳                       
      · intro c
        rw [show (𝓷              c : MvPolynomial (Fin n) ℤ) = (c : MvPolynomial (Fin n) ℤ) from map_intCast 𝓷              c]
        rw [map_intCast, map_intCast]
      · intro k
        by_cases hk : k = i
        · subst hk
          change 𝒵                   Subtype.val (evalHom (φ (𝒦              k))) = _
          rw [hφ_Xi]
          simp [evalHom, q20, j']
        · change 𝒵                   Subtype.val (evalHom (φ (𝒦              k))) = _
          have h1 := hφ_Xk ⟨k, hk⟩
          rw [h1]
          simp [evalHom, q20, hk]
    have hval : 𝒵                   Subtype.val (𝕖               (𝒦              j') (φ P)) = ψ₁ P := rfl
    rw [hval, hψ]
    exact hP
  rcases 𝕗.mpr                         hroot with ⟨q, hq⟩
  refine ⟨φ.symm q, ?_⟩
  apply φ.injective
  rw [map_mul, map_sub, hφ_Xi, hφ_Xj, φ.apply_symm_apply, hq]

lemma q22 {n : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : q18 P) {i j : Fin n} (hij : i ≠ j) :
    q20 i j P = 0 := by
  have hcomp : (q20 i j).comp (𝒵                   (Equiv.swap i j)) = q20 i j := by
    apply 𝕏                      
    intro k
    by_cases hki : k = i
    · subst hki; simp [q20, Equiv.swap_apply_left]
    · by_cases hkj : k = j
      · subst hkj; simp [q20, Equiv.swap_apply_right]
      · simp [q20, Equiv.swap_apply_of_ne_of_ne hki hkj, hki]
  have h1 : q20 i j (𝒵                   (Equiv.swap i j) P) = q20 i j P :=
    AlgHom.congr_fun hcomp P
  rw [hP (Equiv.swap i j), Equiv.Perm.sign_swap hij] at h1
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, map_neg] at h1
  have h2 : q20 i j P + q20 i j P = 0 := by
    calc q20 i j P + q20 i j P
        = -(q20 i j P) + q20 i j P := by rw [h1]
      _ = 0 := neg_add_cancel _
  have h3 : (𝓷              (2 : ℤ)) * q20 i j P = 0 := by
    rw [show (𝓷              (2 : ℤ)) = 1 + 1 by norm_num, add_mul, one_mul]
    exact h2
  rcases mul_eq_zero.mp h3 with hC | h0
  · exfalso
    have hc := congrArg (𝒥                  0) hC
    rw [𝕍                   , if_pos rfl, 𝓣                      ] at hc
    omega
  · exact h0

lemma q23 {n : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : q18 P) :
    vandermonde n ∣ P := by
  let pairs : Finset (Fin n × Fin n) := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  have hvand : vandermonde n = ∏ p ∈ pairs, (𝒦              p.1 - 𝒦              p.2) := by
    unfold vandermonde
    rw [𝓌                 ]
    refine 𝒽               (fun q _ => (q.1, q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [𝒿               , 𝒢              , 𝒜                , true_and] at hq
      simp [pairs, hq]
    · intro q₁ _ q₂ _ h
      cases q₁; cases q₂; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · intro p hp
      simp only [pairs, 𝒜                , 𝒢              , true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
    · intro _ _; rfl
  rw [hvand]
  have hind : ∀ S : Finset (Fin n × Fin n), S ⊆ pairs →
      (∏ p ∈ S, (𝒦              p.1 - 𝒦              p.2 : MvPolynomial (Fin n) ℤ)) ∣ P := by
    intro S
    induction S using 𝔗                     with
    | empty => intro _; simp
    | cons a s has ih =>
      intro hsub
      have ha : a ∈ pairs := hsub (𝓈                    a s)
      have hs : s ⊆ pairs := (𝕱                  _).trans hsub
      rcases ih hs with ⟨R, hR⟩
      have ha_lt : a.1 < a.2 := (𝒜.mp                 ha).2
      have hcollP : q20 a.1 a.2 P = 0 :=
        q22 hP (ne_of_lt ha_lt)
      rw [hR, map_mul, map_prod] at hcollP
      have hQne : (∏ p ∈ s, q20 a.1 a.2 (𝒦              p.1 - 𝒦              p.2)) ≠ 0 := by
        rw [𝒴                      ]
        intro p hp
        have hp_lt : p.1 < p.2 := (𝒜.mp                 (hs hp)).2
        have hpa : p ≠ a := fun h => has (h ▸ hp)
        rw [map_sub]
        have hne_idx : (if p.1 = a.1 then a.2 else p.1) ≠ (if p.2 = a.1 then a.2 else p.2) := by
          split_ifs with h1 h2
          · omega
          · intro heq; exact hpa (Prod.ext h1 heq.symm)
          · intro heq; omega
          · exact ne_of_lt hp_lt
        have h1 : q20 a.1 a.2 (𝒦              p.1) =
            𝒦              (if p.1 = a.1 then a.2 else p.1) := by
          simp only [q20, 𝔏                   ]; split_ifs <;> rfl
        have h2 : q20 a.1 a.2 (𝒦              p.2) =
            𝒦              (if p.2 = a.1 then a.2 else p.2) := by
          simp only [q20, 𝔏                   ]; split_ifs <;> rfl
        rw [h1, h2]
        exact q14 hne_idx
      have hcollR : q20 a.1 a.2 R = 0 := (mul_eq_zero.mp hcollP).resolve_left hQne
      rcases q21 (ne_of_lt ha_lt) hcollR with ⟨R', hR'⟩
      refine ⟨R', ?_⟩
      rw [𝔤               , hR, hR']
      ring
  exact hind pairs Finset.Subset.rfl

lemma q24 {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    schurPoly n μ * vandermonde n = alternant n (q7 n μ) := by
  classical
  unfold schurPoly
  rw [if_pos hμ]
  have hex : ∃ p : MvPolynomial (Fin n) ℤ, p * vandermonde n = alternant n (q7 n μ) := by
    rcases q23 (q19 n (q7 n μ)) with ⟨p, hp⟩
    exact ⟨p, by rw [mul_comm, ← hp]⟩
  change (if h : ∃ p : MvPolynomial (Fin n) ℤ, p * vandermonde n = alternant n (q7 n μ)
    then Classical.choose h else 0) * vandermonde n = alternant n (q7 n μ)
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma q25 {n : ℕ} {μ : YoungDiagram} (hμ : n < μ.colLen 0) :
    schurPoly n μ = 0 := by
  unfold schurPoly
  rw [if_neg (not_le.mpr hμ)]

lemma q26 (n : ℕ) (μ : YoungDiagram) (τ : Equiv.Perm (Fin n)) :
    𝒵                   τ (schurPoly n μ) = schurPoly n μ := by
  by_cases hμ : μ.colLen 0 ≤ n
  · apply mul_right_cancel₀ (q15 n)
    have h1 := congrArg (𝒵                   τ) (q24 hμ)
    rw [map_mul, q17, q16, ← q24 hμ] at h1
    rw [mul_smul_comm] at h1
    have h2 : ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • (𝒵                   τ (schurPoly n μ) * vandermonde n) =
        ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • (schurPoly n μ * vandermonde n) := h1
    have h3 := congrArg (fun x => ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • x) h2
    simp only [smul_smul] at h3
    have hsq : ((Equiv.Perm.sign τ : ℤˣ) : ℤ) * ((Equiv.Perm.sign τ : ℤˣ) : ℤ) = 1 := by
      rcases 𝓥                   (Equiv.Perm.sign τ) with h | h <;> simp [h]
    simpa [hsq] using h3
  · rw [q25 (not_le.mp hμ), map_zero]

/-- Convert `α : Fin n → ℕ` to a finitely supported exponent `Fin n →₀ ℕ`. -/
noncomputable def q27 {n : ℕ} (α : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

@[simp]
lemma q28 {n : ℕ} (α : Fin n → ℕ) (i : Fin n) : q27 α i = α i := rfl

lemma q29 {n : ℕ} (α : Fin n → ℕ) :
    (∏ i : Fin n, (𝒦              i : MvPolynomial (Fin n) ℤ) ^ α i) =
      𝓙                     (q27 α) 1 := by
  rw [𝕀                       , map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

lemma q30 {n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n → ℕ) :
    (∏ i : Fin n, (𝒦              (σ i) : MvPolynomial (Fin n) ℤ) ^ α i) =
      𝓙                     (q27 (α ∘ σ.symm)) 1 := by
  have h1 : (∏ i : Fin n, (𝒦              (σ i) : MvPolynomial (Fin n) ℤ) ^ α i) =
      ∏ j : Fin n, (𝒦              j : MvPolynomial (Fin n) ℤ) ^ α (σ.symm j) := by
    refine (𝒯                 rfl fun i _ => by simp).trans
      (Equiv.prod_comp σ (fun j => (𝒦              j : MvPolynomial (Fin n) ℤ) ^ α (σ.symm j)))
  rw [h1, q29]
  rfl

lemma q31 {n : ℕ} {ρ : Equiv.Perm (Fin n)} (hρ : StrictMono ρ) : ρ = 1 := by
  have hle : ∀ m : ℕ, ∀ k : Fin n, k.1 = m → k.1 ≤ (ρ k).1 := by
    intro m
    induction m using 𝓹                       with
    | h m ih =>
      intro k hk
      by_contra hlt
      push Not at hlt
      have h1 : (ρ (ρ k)).1 < (ρ k).1 := hρ (Fin.mk_lt_mk.mpr hlt)
      have h2 : (ρ k).1 ≤ (ρ (ρ k)).1 := ih (ρ k).1 (hk ▸ hlt) (ρ k) rfl
      omega
  have hle' : ∀ k : Fin n, k ≤ ρ k := fun k => Fin.mk_le_mk.mpr (hle k.1 k rfl)
  have hge' : ∀ k : Fin n, ρ k ≤ k := by
    intro k
    have h := hle' (ρ k)
    -- Wait: sum over Fin n or use `ρ.symm`: `ρ.symm` is also strictly monotone!
    have hsymm : StrictMono ρ.symm := fun a b hab => by
      by_contra hle_ab
      push Not at hle_ab
      have hba : ρ (ρ.symm b) ≤ ρ (ρ.symm a) := hρ.monotone hle_ab
      simp only [Equiv.apply_symm_apply] at hba
      exact not_lt.mpr hba hab
    have hle_symm : ∀ m : ℕ, ∀ x : Fin n, x.1 = m → x.1 ≤ (ρ.symm x).1 := by
      intro m
      induction m using 𝓹                       with
      | h m ih =>
        intro x hx
        by_contra hlt
        push Not at hlt
        have h1 : (ρ.symm (ρ.symm x)).1 < (ρ.symm x).1 := hsymm (Fin.mk_lt_mk.mpr hlt)
        have h2 : (ρ.symm x).1 ≤ (ρ.symm (ρ.symm x)).1 := ih (ρ.symm x).1 (hx ▸ hlt) (ρ.symm x) rfl
        omega
    have h2 : (ρ k).1 ≤ (ρ.symm (ρ k)).1 := hle_symm (ρ k).1 (ρ k) rfl
    simpa using h2
  ext k
  exact congrArg Fin.val (le_antisymm (hge' k) (hle' k))

lemma q32 {n : ℕ} {α : Fin n → ℕ} (f : Fin n →₀ ℕ) :
    𝒥                  f (alternant n α) =
      ∑ σ : Equiv.Perm (Fin n), if q27 (α ∘ σ.symm) = f then (Equiv.Perm.sign σ : ℤ) else 0 := by
  unfold alternant
  rw [𝓔                     ]
  refine 𝒩                rfl fun σ _ => ?_
  rw [q30, 𝓛                         , smul_eq_mul, mul_one,
    𝒶                          ]

lemma q33 {n : ℕ} {α β : Fin n → ℕ}
    (hα : StrictAnti α) (hβ : StrictAnti β) :
    𝒥                  (q27 β) (alternant n α) = if α = β then 1 else 0 := by
  rw [q32]
  by_cases h : α = β
  · subst h
    rw [if_pos rfl, 𝒳                    (1 : Equiv.Perm (Fin n))]
    · have h1 : q27 (α ∘ ⇑(Equiv.symm (1 : Equiv.Perm (Fin n)))) = q27 α := rfl
      rw [if_pos h1]; simp
    · intro σ _ hσ
      rw [if_neg]
      intro heq
      have hfun : α ∘ σ.symm = α := Finsupp.equivFunOnFinite.symm.injective heq
      have hσ1 : σ.symm = 1 := by
        ext i
        exact congrArg Fin.val (hα.injective (congrFun hfun i))
      exact hσ (inv_eq_one.mp hσ1)
    · intro h1; exact absurd (𝒢               1) h1
  · rw [if_neg h]
    refine 𝒱                  fun σ _ => ?_
    rw [if_neg]
    intro heq
    have hfun : α ∘ σ.symm = β := Finsupp.equivFunOnFinite.symm.injective heq
    have hmono : StrictMono σ.symm := fun i j hij => by
      have h1 : β j < β i := hβ hij
      rw [← hfun] at h1
      exact hα.lt_iff_gt.mp h1
    have hσ1 : σ.symm = 1 := q31 hmono
    rw [hσ1] at hfun
    exact h hfun

lemma q34 {n : ℕ} (τ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℤ)
    (f : Fin n →₀ ℕ) :
    𝒥                  f (𝒵                   τ P) =
      𝒥                  (q27 (fun i => f (τ i))) P := by
  induction P using 𝕂                          with
  | monomial e a =>
    rw [𝔴                           , 𝒶                          , 𝒶                          ]
    have hiff : Finsupp.mapDomain τ e = f ↔ e = q27 (fun i => f (τ i)) := by
      constructor
      · intro h
        ext i
        rw [q28, ← h, Finsupp.mapDomain_apply τ.injective]
      · intro h
        ext j
        rw [h, Finsupp.mapDomain_equiv_apply]
        simp
    by_cases h1 : Finsupp.mapDomain τ e = f
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
  | add p q hp hq =>
    simp [map_add, hp, hq]

lemma q35 {n : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : q18 P) {f : Fin n →₀ ℕ} (hf : ¬ 𝒲                  f) :
    𝒥                  f P = 0 := by
  unfold 𝒲                  at hf
  push Not at hf
  rcases hf with ⟨i, j, hij_eq, hij_ne⟩
  have h1 := congrArg (𝒥                  f) (hP (Equiv.swap i j))
  rw [q34, Equiv.Perm.sign_swap hij_ne] at h1
  have hf_eq : q27 (fun k => f (Equiv.swap i j k)) = f := by
    ext k
    rw [q28]
    by_cases hki : k = i
    · subst hki; simp [hij_eq]
    · by_cases hkj : k = j
      · subst hkj; simp [hij_eq]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hf_eq] at h1
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, 𝕆                     ] at h1
  omega

lemma q36 {n : ℕ} {f : Fin n → ℕ} (hf : 𝒲                  f) :
    ∃ σ : Equiv.Perm (Fin n), StrictAnti (f ∘ σ) := by
  let S : Finset ℕ := 𝒞.image           f
  have hcard : S.card = n := by
    rw [𝓅                              _ hf, 𝓭               , 𝓢               ]
  let e : Fin n ≃o S := S.orderIsoOfFin hcard
  have hmem : ∀ i : Fin n, (e (Fin.rev i) : ℕ) ∈ S := fun i => (e (Fin.rev i)).2
  let g : Fin n → Fin n := fun i =>
    (𝓃.mp                (hmem i)).choose
  have hg_spec : ∀ i : Fin n, f (g i) = (e (Fin.rev i) : ℕ) := fun i =>
    (𝓃.mp                (hmem i)).choose_spec.2
  have hg_inj : 𝒲                  g := by
    intro i j hij
    have h1 : (e (Fin.rev i) : ℕ) = (e (Fin.rev j) : ℕ) := by
      rw [← hg_spec i, ← hg_spec j, hij]
    have h2 : e (Fin.rev i) = e (Fin.rev j) := Subtype.ext h1
    exact Fin.rev_injective (e.injective h2)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (𝓮.mp                              hg_inj)
  refine ⟨σ, fun i j hij => ?_⟩
  change f (g j) < f (g i)
  rw [hg_spec i, hg_spec j]
  have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
  exact e.strictMono hrev

lemma q37 {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : q18 P)
    (S : Finset YoungDiagram)
    (hS : ∀ μ : YoungDiagram, μ.colLen 0 ≤ n →
      𝒥                  (q27 (q7 n μ)) P ≠ 0 → μ ∈ S)
    (hS_col : ∀ μ ∈ S, μ.colLen 0 ≤ n) :
    P = ∑ μ ∈ S, 𝒥                  (q27 (q7 n μ)) P • alternant n (q7 n μ) := by
  classical
  ext f
  rw [𝓔                     ]
  by_cases hf : 𝒲                  f
  · rcases q36 hf with ⟨σ, hσ⟩
    rcases q10 hσ with ⟨μ₀, ⟨hcol₀, hsh₀⟩, huniq⟩
    have hf_eq : q27 (q7 n μ₀ ∘ σ.symm) = f := by
      ext i
      rw [q28, 𝒻                  , hsh₀]
      simp
    have hPf : 𝒥                  f P =
        (Equiv.Perm.sign σ : ℤ) * 𝒥                  (q27 (q7 n μ₀)) P := by
      have h5 := congrArg (𝒥                  f) (hP σ)
      rw [q34, 𝓓                      , smul_eq_mul] at h5
      have h6 : q27 (fun i => f (σ i)) = q27 (q7 n μ₀) := by
        ext i; exact (congrFun hsh₀ i).symm
      rw [h6] at h5
      have hsq : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
        rcases 𝓥                   (Equiv.Perm.sign σ) with h | h <;> simp [h]
      calc 𝒥                  f P
          = 1 * 𝒥                  f P := (one_mul _).symm
        _ = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * 𝒥                  f P) := by
          rw [← mul_assoc, hsq]
        _ = (Equiv.Perm.sign σ : ℤ) * 𝒥                  (q27 (q7 n μ₀)) P := by rw [← h5]
    have hterm : ∀ μ : YoungDiagram, μ.colLen 0 ≤ n →
        𝒥                  f (alternant n (q7 n μ)) =
          if μ = μ₀ then (Equiv.Perm.sign σ : ℤ) else 0 := by
      intro μ hcol
      rw [q32]
      by_cases hμ : μ = μ₀
      · subst hμ
        rw [if_pos rfl, 𝒳                    σ]
        · rw [if_pos hf_eq]
        · intro τ _ hτ
          rw [if_neg]
          intro heq
          have hfun : q7 n μ ∘ τ.symm = q7 n μ ∘ σ.symm :=
            Finsupp.equivFunOnFinite.symm.injective (heq.trans hf_eq.symm)
          have hτσ : τ.symm = σ.symm := by
            ext i
            exact congrArg Fin.val ((q8 n μ).injective (congrFun hfun i))
          exact hτ (inv_injective hτσ)
        · intro h; exact absurd (𝒢               σ) h
      · rw [if_neg hμ]
        refine 𝒱                  fun τ _ => ?_
        rw [if_neg]
        intro heq
        have hfun : ∀ k, q7 n μ (τ.symm k) = f k := fun k =>
          congrArg (fun g : Fin n →₀ ℕ => g k) heq
        have hfun2 : q7 n μ ∘ (τ.symm * σ) = q7 n μ₀ := by
          ext i
          change q7 n μ (τ.symm (σ i)) = q7 n μ₀ i
          rw [hfun (σ i)]
          exact (congrFun hsh₀ i).symm
        have hmono : StrictMono (τ.symm * σ) := fun a b hab => by
          have hlt : q7 n μ₀ b < q7 n μ₀ a := q8 n μ₀ hab
          rw [← hfun2] at hlt
          exact (q8 n μ).lt_iff_gt.mp hlt
        have hperm1 : τ.symm * σ = 1 := q31 hmono
        rw [hperm1] at hfun2
        have hsh_eq : q7 n μ = f ∘ σ := by
          rw [← hsh₀]; exact hfun2
        exact hμ (huniq μ ⟨hcol, hsh_eq⟩)
    have hsum : (∑ μ ∈ S, 𝒥                  f (𝒥                  (q27 (q7 n μ)) P • alternant n (q7 n μ))) =
        ∑ μ ∈ S, if μ = μ₀ then (Equiv.Perm.sign σ : ℤ) * 𝒥                  (q27 (q7 n μ₀)) P else 0 := by
      refine 𝒩                rfl fun μ hμ => ?_
      rw [𝓓                      , smul_eq_mul, hterm μ (hS_col μ hμ)]
      split_ifs with heq
      · subst heq; ring
      · ring
    rw [hsum, 𝕯                 ]
    by_cases hmem : μ₀ ∈ S
    · rw [if_pos hmem, hPf]
    · rw [if_neg hmem, hPf]
      have h0 : 𝒥                  (q27 (q7 n μ₀)) P = 0 := by
        by_contra hne
        exact hmem (hS μ₀ hcol₀ hne)
      rw [h0, mul_zero]
  · rw [q35 hP hf]
    symm
    refine 𝒱                  fun μ _ => ?_
    rw [𝓓                      , smul_eq_mul,
      q35 (q19 n (q7 n μ)) hf,
      mul_zero]

lemma q38 {n : ℕ} (f : Fin n →₀ ℕ) :
    (Finsupp.weight (1 : Fin n → ℕ) f : ℕ) = ∑ i : Fin n, f i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

lemma q39 {n : ℕ} (f : Fin n →₀ ℕ) :
    Finsupp.degree f = (Finsupp.weight (1 : Fin n → ℕ) f : ℕ) := by
  rw [Finsupp.degree_eq_sum, q38]

lemma q40 (n : ℕ) (α : Fin n → ℕ) :
    (alternant n α).IsHomogeneous (∑ i : Fin n, α i) := by
  unfold alternant
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [q30, 𝓛                         , smul_eq_mul, mul_one]
  intro e he
  rw [𝒶                          ] at he
  split_ifs at he with h
  · subst h
    rw [q38]
    exact Equiv.sum_comp σ.symm α
  · exact absurd rfl he

lemma q41 (n : ℕ) :
    (vandermonde n).IsHomogeneous (∑ i : Fin n, q6 n i) := by
  rw [q13]
  exact q40 n (q6 n)

lemma q42 {n : ℕ} {P Q : MvPolynomial (Fin n) ℤ} {dP dQ : ℕ}
    (hQ : Q.IsHomogeneous dQ) (hQne : Q ≠ 0) (hPQ : (P * Q).IsHomogeneous (dP + dQ)) :
    P.IsHomogeneous dP := by
  intro e he
  have hcomp : ∀ k : ℕ, k ≠ dP → 𝓏                                 k P = 0 := by
    intro k hk
    by_contra hkne
    have hmul_comp : ∀ m : ℕ, 𝓏                                 (m + dQ) (P * Q) =
        𝓏                                 m P * Q := by
      intro m
      ext f
      rw [𝓀                                      ]
      by_cases hf : Finsupp.degree f = m + dQ
      · rw [if_pos hf, 𝓉                     , 𝓉                     ]
        refine 𝒩                rfl fun ab hab => ?_
        rw [𝒪                                      ] at hab
        by_cases hQb : 𝒥                  ab.2 Q = 0
        · simp [hQb]
        · have hb_deg : Finsupp.degree ab.2 = dQ := by rw [q39]; exact hQ hQb
          have ha_deg : Finsupp.degree ab.1 = m := by
            have hadd : Finsupp.degree ab.1 + Finsupp.degree ab.2 = m + dQ := by
              rw [← map_add, hab, hf]
            omega
          rw [𝓀                                      , if_pos ha_deg]
      · rw [if_neg hf]
        symm
        rw [𝓉                     ]
        refine 𝒱                  fun ab hab => ?_
        rw [𝒪                                      ] at hab
        by_cases hQb : 𝒥                  ab.2 Q = 0
        · simp [hQb]
        · have hb_deg : Finsupp.degree ab.2 = dQ := by rw [q39]; exact hQ hQb
          rw [𝓀                                      ]
          have hne_a : Finsupp.degree ab.1 ≠ m := by
            intro ha
            apply hf
            rw [← hab, map_add, ha, hb_deg]
          rw [if_neg hne_a, zero_mul]
    have h0 : 𝓏                                 (k + dQ) (P * Q) = 0 := by
      ext f
      rw [𝓀                                      , 𝓣                      ]
      split_ifs with hf
      · by_contra hne0
        have hdeg : Finsupp.degree f = dP + dQ := by rw [q39]; exact hPQ hne0
        omega
      · rfl
    rw [hmul_comp k] at h0
    exact (mul_eq_zero.mp h0).elim hkne hQne
  by_contra hne
  have hne' : Finsupp.degree e ≠ dP := by rwa [q39]
  have h0 := hcomp (Finsupp.degree e) hne'
  have hc := congrArg (𝒥                  e) h0
  rw [𝓀                                      , if_pos rfl, 𝓣                      ] at hc
  exact he hc

lemma q43 (n : ℕ) (μ : YoungDiagram) :
    (schurPoly n μ).IsHomogeneous μ.card := by
  by_cases hμ : μ.colLen 0 ≤ n
  · refine q42 (q41 n) (q15 n) ?_
    rw [q24 hμ]
    have hdeg : μ.card + ∑ i : Fin n, q6 n i = ∑ i : Fin n, q7 n μ i := by
      rw [q5 hμ, ← 𝒸                     ]
      rfl
    rw [hdeg]
    exact q40 n (q7 n μ)
  · rw [q25 (not_le.mp hμ)]
    exact 𝕁                               _ _ _

/-- Evaluation map setting the last variable `X (Fin.last n)` to `0` and keeping `X i.castSucc`. -/
noncomputable def q44 (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  𝔑                  (Fin.lastCases 0 𝒦             )

lemma q45 (n : ℕ) (i : Fin n) :
    q44 n (𝒦              i.castSucc) = 𝒦              i := by
  simp [q44]

lemma q46 (n : ℕ) :
    q44 n (𝒦              (Fin.last n)) = 0 := by
  simp [q44]

lemma q47 (n : ℕ) :
    q44 n (vandermonde (n + 1)) =
      (∏ i : Fin n, 𝒦              i) * vandermonde n := by
  unfold vandermonde
  rw [map_prod, Fin.prod_univ_castSucc]
  -- For `i = Fin.last n`, there is no `j > Fin.last n`, so that product is 1.
  have hlast : (𝒞.filter           fun j : Fin (n + 1) => Fin.last n < j) = ∅ := by
    ext j; simp [not_lt.mpr (Fin.le_last j)]
  rw [hlast, 𝔢                , map_one, mul_one]
  -- For each `i : Fin n`, split `j > i.castSucc` into `j = Fin.last n` and `j = k.castSucc` (`k > i`)
  have hsplit : ∀ i : Fin n,
      q44 n (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => i.castSucc < j),
        (𝒦              i.castSucc - 𝒦              j)) =
      𝒦              i *
        ∏ k ∈ 𝒞.filter           (fun k : Fin n => i < k), (𝒦              i - 𝒦              k) := by
    intro i
    have hmem : Fin.last n ∈ 𝒞.filter           (fun j : Fin (n + 1) => i.castSucc < j) := by
      simp [Fin.castSucc_lt_last]
    rw [← 𝓋                     _ _ hmem, map_mul, map_sub, q45,
      q46, sub_zero, map_prod]
    congr 1
    refine 𝒽               (fun j hj => ⟨j.1, by
      have hne : j ≠ Fin.last n := (𝒷.mp                hj).1
      have hlt := j.2
      have : j.1 ≠ n := fun h => hne (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [𝒷               , 𝒜                , 𝒢              , true_and] at hj ⊢
      exact hj.2
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro k hk
      simp only [𝒜                , 𝒢              , true_and] at hk
      refine ⟨k.castSucc, ?_, by ext; rfl⟩
      simp only [𝒷               , 𝒜                , 𝒢              , true_and]
      exact ⟨Fin.castSucc_ne_last k, Fin.castSucc_lt_castSucc_iff.mpr hk⟩
    · intro j hj
      have hj_eq : j = (⟨j.1, by
          have hne : j ≠ Fin.last n := (𝒷.mp                hj).1
          have hlt := j.2
          have : j.1 ≠ n := fun h => hne (Fin.ext h)
          omega⟩ : Fin n).castSucc := by ext; rfl
      conv_lhs => rw [hj_eq]
      rw [map_sub, q45, q45]
  simp_rw [hsplit, 𝒹                      ]

/-- Extend a permutation of `Fin n` to `Fin (n + 1)` by fixing `Fin.last n`. -/
def q48 {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun τ :=
    { toFun := Fin.lastCases (Fin.last n) (fun i => (τ i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i => (τ.symm i).castSucc)
      left_inv := fun x => by
        refine Fin.lastCases ?_ (fun i => ?_) x
        · simp
        · simp
      right_inv := fun x => by
        refine Fin.lastCases ?_ (fun i => ?_) x
        · simp
        · simp }
  map_one' := by
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x <;> simp
  map_mul' τ₁ τ₂ := by
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x <;> simp

lemma q49 {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    q48 τ i.castSucc = (τ i).castSucc := by
  simp [q48]

lemma q50 {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    q48 τ (Fin.last n) = Fin.last n := by
  simp [q48]

lemma q51 {n : ℕ} : 𝒲                  (q48 (n := n)) := by
  intro τ₁ τ₂ h
  ext i
  have hi := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ i.castSucc) h
  have hi' : τ₁ i = τ₂ i := by simpa [q49] using hi
  exact congrArg Fin.val hi'

lemma q52 {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (q48 τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ x y hxy ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    have hswap : q48 (Equiv.swap x y) = Equiv.swap x.castSucc y.castSucc := by
      ext z
      refine Fin.lastCases ?_ (fun i => ?_) z
      · rw [q50, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last x).symm (Fin.castSucc_ne_last y).symm]
      · rw [q49]
        by_cases hix : i = x
        · subst hix; simp
        · by_cases hiy : i = y
          · subst hiy; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hix hiy,
              Equiv.swap_apply_of_ne_of_ne (fun h => hix (Fin.castSucc_injective _ h))
                (fun h => hiy (Fin.castSucc_injective _ h))]
    rw [hswap, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (fun h => hxy (Fin.castSucc_injective _ h))]

lemma q53 (n : ℕ) (μ : YoungDiagram) :
    q44 n (alternant (n + 1) (q7 (n + 1) μ)) =
      if μ.colLen 0 ≤ n then
        (∏ i : Fin n, 𝒦              i) * alternant n (q7 n μ)
      else 0 := by
  by_cases hμ : μ.colLen 0 ≤ n
  · rw [if_pos hμ]
    have hlast0 : q7 (n + 1) μ (Fin.last n) = 0 := by
      dsimp [q7, q6]
      rw [q3 hμ]
      omega
    have hpos : ∀ i : Fin n, 0 < q7 (n + 1) μ i.castSucc := by
      intro i; dsimp [q7, q6]; omega
    unfold alternant
    rw [map_sum, 𝓍             ]
    let stay : Finset (Equiv.Perm (Fin (n + 1))) :=
      𝒞.filter           fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n) = Fin.last n
    have hzero : ∀ σ ∈ 𝒞          , σ ∉ stay →
        q44 n ((Equiv.Perm.sign σ : ℤ) •
          ∏ i : Fin (n + 1), 𝒦              (σ i) ^ q7 (n + 1) μ i) = 0 := by
      intro σ _ hσ
      simp only [stay, 𝒜                , 𝒢              , true_and] at hσ
      rw [map_zsmul, map_prod]
      have hex : ∃ i : Fin n, σ i.castSucc = Fin.last n := by
        let j := σ.symm (Fin.last n)
        have hσj : σ j = Fin.last n := σ.apply_symm_apply _
        have hjne : j ≠ Fin.last n := by
          intro h; rw [h] at hσj; exact hσ hσj
        refine ⟨⟨j.1, by have := j.2; have : j.1 ≠ n := fun h => hjne (Fin.ext h); omega⟩, ?_⟩
        have hj : (⟨j.1, by have := j.2; have : j.1 ≠ n := fun h => hjne (Fin.ext h); omega⟩ : Fin n).castSucc = j := by
          ext; rfl
        rw [hj]; simp [j]
      rcases hex with ⟨i, hi⟩
      have hprod0 : (∏ k : Fin (n + 1), q44 n (𝒦              (σ k) ^ q7 (n + 1) μ k)) = 0 := by
        refine 𝓾                   (𝒢               i.castSucc) ?_
        rw [map_pow, hi, q46, zero_pow (𝔯            (hpos i))]
      rw [hprod0, smul_zero]
    rw [← 𝓒                 (𝓧                  stay) hzero]
    symm
    refine 𝓊              (fun τ _ => q48 τ) ?_ ?_ ?_ ?_
    · intro τ _
      simp [stay, q50]
    · intro τ₁ _ τ₂ _ h
      exact q51 h
    · intro σ hσ
      simp only [stay, 𝒜                , 𝒢              , true_and] at hσ
      have hne_last : ∀ i : Fin n, σ i.castSucc ≠ Fin.last n := fun i h =>
        Fin.castSucc_ne_last i (σ.injective (h.trans hσ.symm))
      have hne_last_symm : ∀ i : Fin n, σ.symm i.castSucc ≠ Fin.last n := fun i h =>
        Fin.castSucc_ne_last i (σ.symm.injective (h.trans (σ.symm_apply_eq.mpr hσ.symm).symm))
      let τ : Equiv.Perm (Fin n) :=
        { toFun := fun i => ⟨(σ i.castSucc).1, by
            have hlt := (σ i.castSucc).2
            have hne : (σ i.castSucc).1 ≠ n := fun h => hne_last i (Fin.ext h)
            omega⟩
          invFun := fun i => ⟨(σ.symm i.castSucc).1, by
            have hlt := (σ.symm i.castSucc).2
            have hne : (σ.symm i.castSucc).1 ≠ n := fun h => hne_last_symm i (Fin.ext h)
            omega⟩
          left_inv := fun i => by
            ext
            dsimp
            rw [Equiv.symm_apply_apply]
            rfl
          right_inv := fun i => by
            ext
            dsimp
            rw [Equiv.apply_symm_apply]
            rfl }
      refine ⟨τ, 𝒢               _, ?_⟩
      ext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · rw [q50, hσ]
      · rw [q49]; rfl
    · intro τ _
      rw [q52, map_zsmul, mul_smul_comm]
      congr 1
      rw [map_prod, Fin.prod_univ_castSucc, q50, hlast0, pow_zero, map_one, mul_one]
      have hpermX : (∏ i : Fin n, (𝒦              i : MvPolynomial (Fin n) ℤ)) =
          ∏ i : Fin n, 𝒦              (τ i) :=
        (Equiv.prod_comp τ (fun j => (𝒦              j : MvPolynomial (Fin n) ℤ))).symm
      rw [hpermX, ← 𝒹                      ]
      refine 𝒯                 rfl fun i _ => ?_
      rw [q49, map_pow, q45]
      have hexp : q7 (n + 1) μ i.castSucc = q7 n μ i + 1 := by
        dsimp [q7, q6]
        have := i.2
        omega
      rw [hexp, pow_succ, mul_comm]
  · rw [if_neg hμ]
    have hpos : ∀ i : Fin (n + 1), 0 < q7 (n + 1) μ i := by
      intro i
      dsimp [q7, q6]
      by_cases hi : i.1 = n
      · rw [hi]
        have hlt : n < μ.colLen 0 := not_le.mp hμ
        have hmem : (n, 0) ∈ μ := μ.mem_iff_lt_colLen.mpr hlt
        have := μ.mem_iff_lt_rowLen.mp hmem
        omega
      · have := i.2; omega
    unfold alternant
    rw [map_sum]
    refine 𝒱                  fun σ _ => ?_
    rw [map_zsmul, map_prod]
    have hprod0 : (∏ i : Fin (n + 1), q44 n (𝒦              (σ i) ^ q7 (n + 1) μ i)) = 0 := by
      refine 𝓾                   (𝒢               (σ.symm (Fin.last n))) ?_
      rw [map_pow, Equiv.apply_symm_apply, q46,
        zero_pow (𝔯            (hpos _))]
    rw [hprod0, smul_zero]

lemma q54 (n : ℕ) : (∏ i : Fin n, (𝒦              i : MvPolynomial (Fin n) ℤ)) ≠ 0 := by
  rw [𝒴                      ]
  intro i _
  exact 𝕐                      i

lemma q55 (n : ℕ) (μ : YoungDiagram) :
    q44 n (schurPoly (n + 1) μ) = schurPoly n μ := by
  by_cases h1 : μ.colLen 0 ≤ n + 1
  · have hm := congrArg (q44 n) (q24 h1)
    rw [map_mul, q47, q53] at hm
    by_cases h0 : μ.colLen 0 ≤ n
    · rw [if_pos h0, ← q24 h0] at hm
      have hne : (∏ i : Fin n, (𝒦              i : MvPolynomial (Fin n) ℤ)) * vandermonde n ≠ 0 :=
        mul_ne_zero (q54 n) (q15 n)
      apply mul_right_cancel₀ hne
      calc q44 n (schurPoly (n + 1) μ) * ((∏ i : Fin n, 𝒦              i) * vandermonde n)
          = (∏ i : Fin n, 𝒦              i) * (schurPoly n μ * vandermonde n) := hm
        _ = schurPoly n μ * ((∏ i : Fin n, 𝒦              i) * vandermonde n) := by ring
    · rw [if_neg h0] at hm
      rw [q25 (not_le.mp h0)]
      have hne : (∏ i : Fin n, (𝒦              i : MvPolynomial (Fin n) ℤ)) * vandermonde n ≠ 0 :=
        mul_ne_zero (q54 n) (q15 n)
      exact (mul_eq_zero.mp hm).resolve_right hne
  · have h0 : n < μ.colLen 0 := by omega
    rw [q25 (not_le.mp h1), q25 h0, map_zero]

lemma q56 (n : ℕ) (lam : YoungDiagram) (α : Fin n → ℕ) :
    q18 (schurPoly n lam * alternant n α) := by
  intro τ
  rw [map_mul, q26, q16, mul_smul_comm]

/-- For `mu.colLen 0 ≤ n`, `s_λ * s_μ` expands with `coeff (q7 n ν) (s_λ * a_{μ + δ_n})`. -/
lemma q57 {n : ℕ} {lam mu : YoungDiagram} (hmu : mu.colLen 0 ≤ n) :
    schurPoly n lam * schurPoly n mu =
      ∑ nu ∈ diagramsOfCard (lam.card + mu.card),
        𝒥                  (q27 (q7 n nu))
          (schurPoly n lam * alternant n (q7 n mu)) • schurPoly n nu := by
  classical
  apply mul_right_cancel₀ (q15 n)
  rw [mul_assoc, q24 hmu, 𝓩             ]
  have hP_alt : q18 (schurPoly n lam * alternant n (q7 n mu)) :=
    q56 n lam (q7 n mu)
  have hP_hom : (schurPoly n lam * alternant n (q7 n mu)).IsHomogeneous
      (lam.card + mu.card + ∑ i : Fin n, q6 n i) := by
    have hdeg : mu.card + ∑ i : Fin n, q6 n i = ∑ i : Fin n, q7 n mu i := by
      rw [q5 hmu, ← 𝒸                     ]; rfl
    rw [add_assoc, hdeg]
    exact (q43 n lam).mul (q40 n (q7 n mu))
  let S : Finset YoungDiagram :=
    (diagramsOfCard (lam.card + mu.card)).filter (fun nu => nu.colLen 0 ≤ n)
  have hS : ∀ nu : YoungDiagram, nu.colLen 0 ≤ n →
      𝒥                  (q27 (q7 n nu))
        (schurPoly n lam * alternant n (q7 n mu)) ≠ 0 → nu ∈ S := by
    intro nu hnu hne
    rw [𝒜                , q2]
    refine ⟨?_, hnu⟩
    have hwt := hP_hom hne
    rw [q38] at hwt
    simp only [q28] at hwt
    have hsum : (∑ i : Fin n, q7 n nu i) = nu.card + ∑ i : Fin n, q6 n i := by
      rw [q5 hnu, ← 𝒸                     ]; rfl
    omega
  have hexp := q37 hP_alt S hS (fun nu hnu => (𝒜.mp                 hnu).2)
  have hsum_eq : (∑ nu ∈ diagramsOfCard (lam.card + mu.card),
      𝒥                  (q27 (q7 n nu))
        (schurPoly n lam * alternant n (q7 n mu)) • schurPoly n nu * vandermonde n) =
      ∑ nu ∈ S, 𝒥                  (q27 (q7 n nu))
        (schurPoly n lam * alternant n (q7 n mu)) • alternant n (q7 n nu) := by
    rw [← 𝓎                                    (diagramsOfCard (lam.card + mu.card))
      (fun nu => nu.colLen 0 ≤ n)]
    have hrest : (∑ nu ∈ (diagramsOfCard (lam.card + mu.card)).filter (fun nu => ¬ nu.colLen 0 ≤ n),
        𝒥                  (q27 (q7 n nu))
          (schurPoly n lam * alternant n (q7 n mu)) • schurPoly n nu * vandermonde n) = 0 := by
      refine 𝒱                  fun nu hnu => ?_
      have hgt : n < nu.colLen 0 := not_le.mp (𝒜.mp                 hnu).2
      rw [q25 hgt, smul_zero, zero_mul]
    rw [hrest, add_zero]
    refine 𝒩                rfl fun nu hnu => ?_
    have hle : nu.colLen 0 ≤ n := (𝒜.mp                 hnu).2
    rw [smul_mul_assoc, q24 hle]
  exact hexp.trans hsum_eq.symm

lemma q58 (n : ℕ) (S : Finset YoungDiagram)
    (hS : ∀ μ ∈ S, μ.colLen 0 ≤ n) (c : YoungDiagram → ℤ)
    (hsum : ∑ μ ∈ S, c μ • schurPoly n μ = 0) :
    ∀ μ ∈ S, c μ = 0 := by
  intro μ hμ
  have h1 := congrArg (fun p => 𝒥                  (q27 (q7 n μ)) (p * vandermonde n)) hsum
  rw [zero_mul, 𝓣                      , 𝓩             , 𝓔                     ] at h1
  have h2 : (∑ ν ∈ S, 𝒥                  (q27 (q7 n μ)) (c ν • schurPoly n ν * vandermonde n)) = c μ := by
    rw [𝒳                    μ]
    · rw [smul_mul_assoc, q24 (hS μ hμ), 𝓓                      , smul_eq_mul,
        q33 (q8 n μ) (q8 n μ),
        if_pos rfl, mul_one]
    · intro ν hν hne
      rw [smul_mul_assoc, q24 (hS ν hν), 𝓓                      , smul_eq_mul,
        q33 (q8 n ν) (q8 n μ)]
      have hne_sh : q7 n ν ≠ q7 n μ := by
        intro heq
        rcases q10 (q8 n μ) with ⟨_, _, huniq⟩
        have h1' := huniq ν ⟨hS ν hν, heq⟩
        have h2' := huniq μ ⟨hS μ hμ, rfl⟩
        exact hne (h1'.trans h2'.symm)
      rw [if_neg hne_sh, mul_zero]
    · intro hnot; exact absurd hμ hnot
  rw [h2] at h1
  exact h1

lemma q59 {n : ℕ} {lam mu nu : YoungDiagram}
    (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n) :
    𝒥                  (q27 (q7 (n + 1) nu))
      (schurPoly (n + 1) lam * alternant (n + 1) (q7 (n + 1) mu)) =
    𝒥                  (q27 (q7 n nu))
      (schurPoly n lam * alternant n (q7 n mu)) := by
  -- Use `q57` at `n + 1`, apply `q44 n`, and compare with `n`!
  have hmu1 : mu.colLen 0 ≤ n + 1 := hmu.trans (𝔲           n)
  have h_n1 := congrArg (q44 n) (q57 (lam := lam) hmu1)
  rw [map_mul, q55, q55, map_sum] at h_n1
  simp_rw [map_zsmul, q55] at h_n1
  have h_n := q57 (lam := lam) hmu
  -- Also check `nu.card = lam.card + mu.card` vs `≠`!
  by_cases hcard : nu.card = lam.card + mu.card
  · have hdiff : ∑ τ ∈ (diagramsOfCard (lam.card + mu.card)).filter (fun τ => τ.colLen 0 ≤ n),
        (𝒥                  (q27 (q7 (n + 1) τ))
          (schurPoly (n + 1) lam * alternant (n + 1) (q7 (n + 1) mu)) -
        𝒥                  (q27 (q7 n τ))
          (schurPoly n lam * alternant n (q7 n mu))) • schurPoly n τ = 0 := by
      have hclean : ∀ f : YoungDiagram → ℤ,
          (∑ τ ∈ diagramsOfCard (lam.card + mu.card), f τ • schurPoly n τ) =
          ∑ τ ∈ (diagramsOfCard (lam.card + mu.card)).filter (fun τ => τ.colLen 0 ≤ n),
            f τ • schurPoly n τ := by
        intro f
        rw [← 𝓎                                    (diagramsOfCard (lam.card + mu.card))
          (fun τ => τ.colLen 0 ≤ n)]
        have h0 : (∑ τ ∈ (diagramsOfCard (lam.card + mu.card)).filter (fun τ => ¬ τ.colLen 0 ≤ n),
            f τ • schurPoly n τ) = 0 :=
          𝒱                  fun τ hτ => by
            rw [q25 (not_le.mp (𝒜.mp                 hτ).2), smul_zero]
        rw [h0, add_zero]
      have heq : (∑ τ ∈ (diagramsOfCard (lam.card + mu.card)).filter (fun τ => τ.colLen 0 ≤ n),
          𝒥                  (q27 (q7 (n + 1) τ))
            (schurPoly (n + 1) lam * alternant (n + 1) (q7 (n + 1) mu)) • schurPoly n τ) =
          ∑ τ ∈ (diagramsOfCard (lam.card + mu.card)).filter (fun τ => τ.colLen 0 ≤ n),
          𝒥                  (q27 (q7 n τ))
            (schurPoly n lam * alternant n (q7 n mu)) • schurPoly n τ := by
        rw [← hclean, ← hclean, ← h_n1, h_n]
      simp_rw [sub_smul, 𝕫                     , heq, sub_self]
    have h0 := q58 n _ (fun τ hτ => (𝒜.mp                 hτ).2) _ hdiff
      nu (𝒜.mpr                 ⟨q2.mpr hcard, hnu⟩)
    exact sub_eq_zero.mp h0
  · -- Both coefficients are 0 by homogeneity!
    have hzero : ∀ m : ℕ, mu.colLen 0 ≤ m → nu.colLen 0 ≤ m →
        𝒥                  (q27 (q7 m nu))
          (schurPoly m lam * alternant m (q7 m mu)) = 0 := by
      intro m hm hnm
      by_contra hne
      have hhom : (schurPoly m lam * alternant m (q7 m mu)).IsHomogeneous
          (lam.card + mu.card + ∑ i : Fin m, q6 m i) := by
        have hdeg : mu.card + ∑ i : Fin m, q6 m i = ∑ i : Fin m, q7 m mu i := by
          rw [q5 hm, ← 𝒸                     ]; rfl
        rw [add_assoc, hdeg]
        exact (q43 m lam).mul (q40 m (q7 m mu))
      have hwt := hhom hne
      rw [q38] at hwt
      simp only [q28] at hwt
      have hsum : (∑ i : Fin m, q7 m nu i) = nu.card + ∑ i : Fin m, q6 m i := by
        rw [q5 hnm, ← 𝒸                     ]; rfl
      omega
    rw [hzero (n + 1) hmu1 (hnu.trans (𝔲           n)), hzero n hmu hnu]

lemma q60 {m n : ℕ} {lam mu nu : YoungDiagram}
    (hmn : m ≤ n) (hmu : mu.colLen 0 ≤ m) (hnu : nu.colLen 0 ≤ m) :
    𝒥                  (q27 (q7 n nu))
      (schurPoly n lam * alternant n (q7 n mu)) =
    𝒥                  (q27 (q7 m nu))
      (schurPoly m lam * alternant m (q7 m mu)) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := 𝓬                      hmn
    subst hm0; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmk : m ≤ k := 𝔐.mp               hlt
      rw [q59 (hmu.trans hmk) (hnu.trans hmk), ih hmk]

lemma q61 {n : ℕ} {lam mu nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n) :
    lrCoeff lam mu nu =
      𝒥                  (q27 (q7 n nu))
        (schurPoly n lam * alternant n (q7 n mu)) := by
  unfold lrCoeff
  let m := max (lam.colLen 0) (max (mu.colLen 0) (nu.colLen 0))
  have hmn : m ≤ n := max_le hlam (max_le hmu hnu)
  have hm_mu : mu.colLen 0 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_nu : nu.colLen 0 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  exact (q60 hmn hm_mu hm_nu).symm

lemma q62 (lam mu nu : YoungDiagram) : lrCoeff lam mu nu = lrCoeff mu lam nu := by
  let n := max (lam.colLen 0) (max (mu.colLen 0) (nu.colLen 0))
  have hlam : lam.colLen 0 ≤ n := le_max_left _ _
  have hmu : mu.colLen 0 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnu : nu.colLen 0 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [q61 hlam hmu hnu, q61 hmu hlam hnu]
  have heq : schurPoly n lam * alternant n (q7 n mu) =
      schurPoly n mu * alternant n (q7 n lam) := by
    rw [← q24 hmu, ← q24 hlam]
    ring
  rw [heq]

lemma q63 (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  have hsub : μ.col 0 ⊆ μ.cells := 𝔚                    _ _
  have hcard := 𝓲                   hsub
  rwa [← μ.colLen_eq_card] at hcard

lemma q64 (n : ℕ) (lam mu : YoungDiagram) :
    schurPoly n lam * schurPoly n mu =
      ∑ nu ∈ diagramsOfCard (lam.card + mu.card), lrCoeff lam mu nu • schurPoly n nu := by
  have hlarge : ∀ N : ℕ, lam.colLen 0 ≤ N → mu.colLen 0 ≤ N → lam.card + mu.card ≤ N →
      schurPoly N lam * schurPoly N mu =
        ∑ nu ∈ diagramsOfCard (lam.card + mu.card), lrCoeff lam mu nu • schurPoly N nu := by
    intro N hlam hmu hcard
    rw [q57 hmu]
    refine 𝒩                rfl fun nu hnu => ?_
    have hnu_col : nu.colLen 0 ≤ N := (q63 nu).trans ((q2.mp hnu).le.trans hcard)
    rw [q61 hlam hmu hnu_col]
  have hdrop : ∀ m : ℕ,
      (schurPoly (m + 1) lam * schurPoly (m + 1) mu =
        ∑ nu ∈ diagramsOfCard (lam.card + mu.card), lrCoeff lam mu nu • schurPoly (m + 1) nu) →
      schurPoly m lam * schurPoly m mu =
        ∑ nu ∈ diagramsOfCard (lam.card + mu.card), lrCoeff lam mu nu • schurPoly m nu := by
    intro m hm
    have h := congrArg (q44 m) hm
    rw [map_mul, q55, q55, map_sum] at h
    simp_rw [map_zsmul, q55] at h
    exact h
  let N := max n (max (lam.colLen 0) (max (mu.colLen 0) (lam.card + mu.card)))
  have hN : schurPoly N lam * schurPoly N mu =
      ∑ nu ∈ diagramsOfCard (lam.card + mu.card), lrCoeff lam mu nu • schurPoly N nu :=
    hlarge N (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hrec : ∀ d : ℕ, ∀ m : ℕ, m + d = N →
      schurPoly m lam * schurPoly m mu =
        ∑ nu ∈ diagramsOfCard (lam.card + mu.card), lrCoeff lam mu nu • schurPoly m nu := by
    intro d
    induction d with
    | zero => intro m hm; rw [add_zero] at hm; subst hm; exact hN
    | succ d ih =>
      intro m hm
      exact hdrop m (ih (m + 1) (by omega))
  exact hrec (N - n) n (𝔩                 (le_max_left _ _))

lemma q65 (lam mu nu : YoungDiagram) (hne : lrCoeff lam mu nu ≠ 0) :
    lam.card + mu.card = nu.card ∧ lam.colLen 0 ≤ nu.colLen 0 ∧ mu.colLen 0 ≤ nu.colLen 0 := by
  let n := max (lam.colLen 0) (max (mu.colLen 0) (nu.colLen 0))
  have hlam : lam.colLen 0 ≤ n := le_max_left _ _
  have hmu : mu.colLen 0 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnu : nu.colLen 0 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hcard : lam.card + mu.card = nu.card := by
    rw [q61 hlam hmu hnu] at hne
    have hhom : (schurPoly n lam * alternant n (q7 n mu)).IsHomogeneous
        (lam.card + mu.card + ∑ i : Fin n, q6 n i) := by
      have hdeg : mu.card + ∑ i : Fin n, q6 n i = ∑ i : Fin n, q7 n mu i := by
        rw [q5 hmu, ← 𝒸                     ]; rfl
      rw [add_assoc, hdeg]
      exact (q43 n lam).mul (q40 n (q7 n mu))
    have hwt := hhom hne
    rw [q38] at hwt
    simp only [q28] at hwt
    have hsum : (∑ i : Fin n, q7 n nu i) = nu.card + ∑ i : Fin n, q6 n i := by
      rw [q5 hnu, ← 𝒸                     ]; rfl
    omega
  have hcol : ∀ a b c : YoungDiagram, lrCoeff a b c ≠ 0 → a.card + b.card = c.card →
      a.colLen 0 ≤ c.colLen 0 := by
    intro a b c habc hcab
    by_contra hlt
    push Not at hlt
    have hm := q64 (c.colLen 0) a b
    rw [q25 hlt, zero_mul] at hm
    have hfilt : ∑ τ ∈ (diagramsOfCard (a.card + b.card)).filter (fun τ => τ.colLen 0 ≤ c.colLen 0),
        lrCoeff a b τ • schurPoly (c.colLen 0) τ = 0 := by
      rw [← 𝓎                                    (diagramsOfCard (a.card + b.card))
        (fun τ => τ.colLen 0 ≤ c.colLen 0)] at hm
      have hrest : (∑ τ ∈ (diagramsOfCard (a.card + b.card)).filter (fun τ => ¬ τ.colLen 0 ≤ c.colLen 0),
          lrCoeff a b τ • schurPoly (c.colLen 0) τ) = 0 :=
        𝒱                  fun τ hτ => by
          rw [q25 (not_le.mp (𝒜.mp                 hτ).2), smul_zero]
      rw [hrest, add_zero] at hm
      exact hm.symm
    have h0 := q58 (c.colLen 0) _ (fun τ hτ => (𝒜.mp                 hτ).2)
      _ hfilt c (𝒜.mpr                 ⟨q2.mpr hcab.symm, le_rfl⟩)
    exact habc h0
  exact ⟨hcard, hcol lam mu nu hne hcard,
    hcol mu lam nu (by rwa [q62]) (by omega)⟩

/-! ### Section 4: Same-Durfee-square universality (Part 3) -/

/-- Add `k` columns to the first `k` rows of a Young diagram `μ` (assuming `μ.colLen 0 ≤ k`). -/
lemma q66 (k : ℕ) (μ : YoungDiagram) :
    (𝔔         (fun i : Fin k => μ.rowLen i.1 + k)).SortedGE := by
  intro a b hab
  simp only [𝔟                  , 𝔦                ]
  exact Nat.add_le_add_right (μ.rowLen_anti a.1 b.1 hab) k

def q67 (k : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLens (𝔔         (fun i : Fin k => μ.rowLen i.1 + k))
    (q66 k μ)

lemma q68 (k : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (q67 k μ).rowLen i = if i < k then μ.rowLen i + k else 0 := by
  split_ifs with hi
  · unfold q67
    have h1 := YoungDiagram.rowLen_ofRowLens
      (w := 𝔔         (fun j : Fin k => μ.rowLen j.1 + k))
      (hw := q66 k μ)
      ⟨i, by simp [hi]⟩
    simpa using h1
  · by_contra hne
    have hmem : (i, 0) ∈ q67 k μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (𝔅                  hne)
    unfold q67 at hmem
    rw [YoungDiagram.mem_ofRowLens] at hmem
    rcases hmem with ⟨hlt, _⟩
    simp only [𝔪               ] at hlt
    omega

lemma q69 (k : ℕ) (μ : YoungDiagram) :
    (q67 k μ).colLen 0 = k := by
  apply le_antisymm
  · rw [q4]
    intro i hi
    rw [q68, if_neg (not_lt.mpr hi)]
  · by_cases hk : k = 0
    · omega
    · have hmem : (k - 1, 0) ∈ q67 k μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen, q68, if_pos (by omega)]
        omega
      have hlt : k - 1 < (q67 k μ).colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega

lemma q70 (k : ℕ) (μ : YoungDiagram) :
    durfeeSquare (q67 k μ) = k := by
  unfold durfeeSquare
  have hset : ((q67 k μ).cells.filter fun c => c.1 = c.2) =
      (𝓑            k).image (fun i => (i, i)) := by
    ext ⟨a, b⟩
    simp only [𝒜                , YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      q68, 𝓃               , 𝓗               ]
    constructor
    · rintro ⟨hlt, rfl⟩
      split_ifs at hlt with ha
      · exact ⟨a, ha, rfl⟩
      · omega
    · rintro ⟨i, hi, hpair⟩
      cases hpair
      refine ⟨?_, rfl⟩
      rw [if_pos hi]
      omega
  rw [hset, 𝓅                              _ (fun a b h => by simpa using h), 𝔃                ]

lemma q71 (k : ℕ) {lam nu : YoungDiagram} (h : lam ≤ nu) :
    q67 k lam ≤ q67 k nu := by
  intro ⟨i, j⟩ hij
  rw [YoungDiagram.mem_iff_lt_rowLen, q68] at hij ⊢
  split_ifs at hij ⊢ with hi
  · have hrow : lam.rowLen i ≤ nu.rowLen i := by
      by_cases h0 : lam.rowLen i = 0
      · omega
      · have hmem : (i, lam.rowLen i - 1) ∈ lam := by
          rw [YoungDiagram.mem_iff_lt_rowLen]; omega
        have hmem' := YoungDiagram.mem_iff_lt_rowLen.mp (h hmem)
        omega
    omega
  · omega

lemma q72 (k : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ k) :
    schurPoly k (q67 k μ) =
      (∏ i : Fin k, (𝒦              i : MvPolynomial (Fin k) ℤ)) ^ k * schurPoly k μ := by
  apply mul_right_cancel₀ (q15 k)
  rw [q24 (le_of_eq (q69 k μ)), mul_assoc,
    q24 hμ]
  unfold alternant
  rw [𝓍             ]
  refine 𝒩                rfl fun σ _ => ?_
  rw [mul_smul_comm]
  congr 1
  have hprod : (∏ i : Fin k, (𝒦              i : MvPolynomial (Fin k) ℤ)) ^ k =
      ∏ i : Fin k, 𝒦              (σ i) ^ k := by
    rw [← 𝔧              ]
    exact (Equiv.prod_comp σ (fun j => (𝒦              j : MvPolynomial (Fin k) ℤ) ^ k)).symm
  rw [hprod, ← 𝒹                      ]
  refine 𝒯                 rfl fun i _ => ?_
  rw [← pow_add]
  congr 1
  dsimp [q7, q6]
  rw [q68, if_pos i.2]
  omega

lemma q73 (lam nu : YoungDiagram) :
    ∃ sigma rho : YoungDiagram,
      durfeeSquare sigma = durfeeSquare rho ∧
      (lam ≤ nu → sigma ≤ rho) ∧
      (∀ mu : YoungDiagram, lrCoeff sigma mu rho = lrCoeff lam mu nu) := by
  let k := max (lam.colLen 0) (nu.colLen 0)
  have hlam : lam.colLen 0 ≤ k := le_max_left _ _
  have hnu : nu.colLen 0 ≤ k := le_max_right _ _
  refine ⟨q67 k lam, q67 k nu, ?_, q71 k, ?_⟩
  · rw [q70, q70]
  · intro mu
    by_cases hmu : mu.colLen 0 ≤ k
    · rw [q61 (le_of_eq (q69 k lam)) hmu
        (le_of_eq (q69 k nu)),
        q61 hlam hmu hnu,
        q72 k lam hlam, mul_assoc]
      have hmon : (∏ i : Fin k, (𝒦              i : MvPolynomial (Fin k) ℤ)) ^ k =
          𝓙                     (q27 (fun _ => k)) 1 := by
        rw [← 𝔧              , q29]
      have hexp : q27 (q7 k (q67 k nu)) =
          q27 (fun _ => k) + q27 (q7 k nu) := by
        ext i
        simp only [Finsupp.add_apply, q28, q7, q6, q68,
          if_pos i.2]
        omega
      rw [hmon, hexp, 𝕊                               , if_pos le_self_add, one_mul, add_tsub_cancel_left]
    · have hmu_gt : k < mu.colLen 0 := not_le.mp hmu
      have h1 : lrCoeff (q67 k lam) mu (q67 k nu) = 0 := by
        by_contra hne
        have hsup := (q65 _ _ _ hne).2.2
        rw [q69] at hsup
        omega
      have h2 : lrCoeff lam mu nu = 0 := by
        by_contra hne
        have hsup := (q65 _ _ _ hne).2.2
        omega
      rw [h1, h2]

/-! ### Section 3: Lagrange Interpolation, Littlewood's Identity, and Part 2 -/

/-- Lagrange interpolation identity powering the inductive step of Littlewood's identity:
for distinct nonzero `x_0, ..., x_{n-1}` in a field `F` with `x_i ≠ -1`,
`∑_k (1 - x_k) ∏_{j ≠ k} (x_j (1 - x_k x_j) / (x_j - x_k)) = 1 - ∏_j x_j`. -/
lemma q74 {F : Type*} [Field F] {n : ℕ} (x : Fin n → F)
    (hinj : 𝒲                  x) (hx0 : ∀ i, x i ≠ 0) (hx1 : ∀ i, x i ≠ -1) :
    ∑ k : Fin n, (1 - x k) * ∏ j ∈ 𝒞.erase           k, (x j * (1 - x k * x j) / (x j - x k)) =
      1 - ∏ j : Fin n, x j := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    let ι := Option (Option (Fin (m + 1)))
    let v : ι → F
      | none => 0
      | some none => -1
      | some (some i) => x i
    have hv_inj : 𝒲                  v := by
      rintro (a | a | a) (b | b | b) h
      · rfl
      · exfalso; dsimp [v] at h
        have : (1 : F) = 0 := by linear_combination h
        exact one_ne_zero this
      · exfalso; dsimp [v] at h; exact hx0 b h.symm
      · exfalso; dsimp [v] at h
        have : (1 : F) = 0 := by linear_combination -h
        exact one_ne_zero this
      · rfl
      · exfalso; dsimp [v] at h; exact hx1 b h.symm
      · exfalso; dsimp [v] at h; exact hx0 a h
      · exfalso; dsimp [v] at h; exact hx1 a h
      · exact congrArg (some ∘ some) (hinj h)
    let P : Polynomial F := ∏ j : Fin (m + 1), (1 - 𝓯            (x j) * 𝓦           )
    have hP_deg : P.degree ≤ (m + 1 : ℕ) := by
      refine (𝕙                         _ _).trans ?_
      have hle : ∀ j : Fin (m + 1),
          (1 - 𝓯            (x j) * 𝓦           ).degree ≤ (1 : WithBot ℕ) := fun j => by
        refine (𝕘                        _ _).trans (max_le ?_ ?_)
        · exact 𝕚.trans                        (by norm_num)
        · exact (𝕛                        _ _).trans (by
            simpa using add_le_add (𝕞                      (a := x j)) (𝕝                      (R := F)))
      calc ∑ j : Fin (m + 1), (1 - 𝓯            (x j) * 𝓦           ).degree
          ≤ ∑ _j : Fin (m + 1), (1 : WithBot ℕ) :=
            𝓵                 (f := fun j : Fin (m + 1) => (1 - 𝓯            (x j) * 𝓦           ).degree)
              fun j _ => hle j
        _ = (m + 1 : ℕ) := by simp
    have hcard : (𝒞           : Finset ι).card = m + 3 := by
      simp [ι, 𝔘                  , 𝓢               ]
    have hP_lt : P.degree < (𝒞           : Finset ι).card := by
      rw [hcard]
      exact lt_of_le_of_lt hP_deg (by norm_cast; omega)
    have hinterp := Lagrange.eq_interpolate (s := 𝒞          ) (v := v) hv_inj.injOn hP_lt
    have hcoeff0 : P.coeff (m + 2) = 0 := by
      refine 𝓺                                     ?_
      exact lt_of_le_of_lt hP_deg (by norm_cast; omega)
    have hsum0 : ∑ r : ι, P.eval (v r) * (∏ s ∈ 𝒞.erase           r, (v r - v s))⁻¹ = 0 := by
      have h1 := congrArg (fun q : Polynomial F => q.coeff (m + 2)) hinterp
      rw [hcoeff0, Lagrange.interpolate_apply, 𝔉                         ] at h1
      symm
      convert h1 using 2 with r
      rw [𝔎                     ]
      congr 1
      have hnd : (Lagrange.basis 𝒞           v r).natDegree = m + 2 := by
        rw [Lagrange.natDegree_basis hv_inj.injOn (𝒢               r), hcard]; rfl
      rw [← hnd, ← 𝕓                      ,
        Lagrange.leadingCoeff_basis hv_inj.injOn (𝒢               r)]
    -- Split `∑ r : ι` into `none`, `some none`, and `some (some k)`
    rw [𝓿                 , 𝓿                 ] at hsum0
    have hP_eval : ∀ t : F, P.eval t = ∏ j : Fin (m + 1), (1 - x j * t) := fun t => by
      simp [P, 𝕔                   ]
    let prodX : F := ∏ j : Fin (m + 1), x j
    have hprodX_ne : prodX ≠ 0 := 𝒴.mpr                       fun j _ => hx0 j
    -- Term 1: r = none (v r = 0)
    have hterm_none : P.eval (v none) * (∏ s ∈ 𝒞.erase           (none : ι), (v none - v s))⁻¹ =
        ((-1 : F) ^ (m + 1) * prodX)⁻¹ := by
      rw [show v none = 0 from rfl, hP_eval]
      simp only [mul_zero, sub_zero, 𝕷                    , one_mul]
      congr 1
      have herase : 𝒞.erase           (none : ι) =
          𝒞.image           (some : Option (Fin (m + 1)) → ι) := by
        ext r; cases r <;> simp
      rw [herase, 𝓡                 (fun _ _ _ _ h => 𝓻                     _ h),
        𝕡                  ]
      have h1 : (0 : F) - v (some none) = 1 := by dsimp [v]; ring
      rw [h1, one_mul]
      calc ∏ j : Fin (m + 1), ((0 : F) - x j)
          = ∏ j : Fin (m + 1), (-1 : F) * x j := 𝒯                 rfl fun j _ => by ring
        _ = (-1 : F) ^ (m + 1) * prodX := by rw [𝒹                      ]; simp [prodX]
    -- Term 2: r = some none (v r = -1)
    have hterm_snone : P.eval (v (some none)) *
        (∏ s ∈ 𝒞.erase           (some none : ι), (v (some none) - v s))⁻¹ =
        -((-1 : F) ^ (m + 1)) := by
      rw [show v (some none) = -1 from rfl, hP_eval]
      have hnum : (∏ j : Fin (m + 1), (1 - x j * (-1))) = ∏ j : Fin (m + 1), (1 + x j) :=
        𝒯                 rfl fun j _ => by ring
      rw [hnum]
      have hden : (∏ s ∈ 𝒞.erase           (some none : ι), (-1 - v s)) =
          (-1 : F) * ((-1 : F) ^ (m + 1) * ∏ j : Fin (m + 1), (1 + x j)) := by
        have hmem : (none : ι) ∈ 𝒞.erase           (some none : ι) := by simp
        rw [← 𝓋                     _ _ hmem]
        have h0 : (-1 : F) - v none = -1 := by dsimp [v]; ring
        rw [h0]
        congr 1
        have herase2 : (𝒞.erase           (some none : ι)).erase none =
            𝒞.image           (fun j : Fin (m + 1) => some (some j)) := by
          ext r; rcases r with _ | _ | j <;> simp
        rw [herase2, 𝓡                 (fun _ _ _ _ h => by simpa using h)]
        calc ∏ j : Fin (m + 1), (-1 - x j)
            = ∏ j : Fin (m + 1), (-1 : F) * (1 + x j) := 𝒯                 rfl fun j _ => by ring
          _ = (-1 : F) ^ (m + 1) * ∏ j : Fin (m + 1), (1 + x j) := by
              rw [𝒹                      ]; simp
      rw [hden]
      have h1x : (∏ j : Fin (m + 1), (1 + x j)) ≠ 0 := by
        rw [𝒴                      ]
        intro j _ h0
        exact hx1 j (by linear_combination h0)
      have hpow_ne : ((-1 : F) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h1x, hpow_ne]
      rw [← pow_mul]
      have hev : Even ((m + 1) * 2) := ⟨m + 1, by ring⟩
      rw [hev.neg_one_pow]
    -- Term 3: r = some (some k) (v r = x k)
    have hterm_k : ∀ k : Fin (m + 1),
        P.eval (v (some (some k))) *
          (∏ s ∈ 𝒞.erase           (some (some k) : ι), (v (some (some k)) - v s))⁻¹ =
        -((-1 : F) ^ (m + 1) * prodX)⁻¹ *
          ((1 - x k) * ∏ j ∈ 𝒞.erase           k, (x j * (1 - x k * x j) / (x j - x k))) := by
      intro k
      rw [show v (some (some k)) = x k from rfl, hP_eval]
      have hnum : (∏ j : Fin (m + 1), (1 - x j * x k)) =
          (1 - x k) * (1 + x k) * ∏ j ∈ 𝒞.erase           k, (1 - x k * x j) := by
        rw [← 𝓋                     _ _ (𝒢               k)]
        have hsq : 1 - x k * x k = (1 - x k) * (1 + x k) := by ring
        rw [hsq]
        congr 1
        exact 𝒯                 rfl fun j _ => by ring
      have hden : (∏ s ∈ 𝒞.erase           (some (some k) : ι), (x k - v s)) =
          x k * (1 + x k) * ((-1 : F) ^ m * ∏ j ∈ 𝒞.erase           k, (x j - x k)) := by
        have hmem1 : (none : ι) ∈ 𝒞.erase           (some (some k) : ι) := by simp
        rw [← 𝓋                     _ _ hmem1]
        have hmem2 : (some none : ι) ∈ (𝒞.erase           (some (some k) : ι)).erase none := by simp
        rw [← 𝓋                     _ _ hmem2]
        have h0 : x k - v none = x k := by dsimp [v]; ring
        have h1 : x k - v (some none) = 1 + x k := by dsimp [v]; ring
        rw [h0, h1, ← mul_assoc]
        congr 1
        have herase3 : ((𝒞.erase           (some (some k) : ι)).erase none).erase (some none) =
            (𝒞.erase           k).image (fun j : Fin (m + 1) => some (some j)) := by
          ext r; rcases r with _ | _ | j <;> simp
        rw [herase3, 𝓡                 (fun _ _ _ _ h => by simpa using h)]
        calc ∏ j ∈ 𝒞.erase           k, (x k - x j)
            = ∏ j ∈ 𝒞.erase           k, (-1 : F) * (x j - x k) :=
              𝒯                 rfl fun j _ => by ring
          _ = (-1 : F) ^ m * ∏ j ∈ 𝒞.erase           k, (x j - x k) := by
              rw [𝒹                      , 𝔂                , 𝕼                        (𝒢               k),
                𝓭               , 𝓢               ]
              simp
      have hprodX_k : prodX = x k * ∏ j ∈ 𝒞.erase           k, x j :=
        (𝓋                     _ _ (𝒢               k)).symm
      have hxk_ne : x k ≠ 0 := hx0 k
      have h1xk_ne : 1 + x k ≠ 0 := fun h0 => hx1 k (by linear_combination h0)
      have hdiff_ne : (∏ j ∈ 𝒞.erase           k, (x j - x k)) ≠ 0 := by
        rw [𝒴                      ]
        intro j hj h0
        have hne : j ≠ k := (𝒷.mp                hj).1
        exact hne (hinj (sub_eq_zero.mp h0))
      have hpow_ne : (-1 : F) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hnum, hden, hprodX_k]
      simp only [𝔒                      , 𝒹                      ]
      have hpow_succ : (-1 : F) ^ (m + 1) = (-1 : F) * (-1 : F) ^ m := by ring
      rw [hpow_succ]
      have hrest_ne : (∏ j ∈ 𝒞.erase           k, x j) ≠ 0 :=
        𝒴.mpr                       fun j _ => hx0 j
      field_simp [hxk_ne, h1xk_ne, hdiff_ne, hpow_ne, hrest_ne]
    rw [hterm_none, hterm_snone] at hsum0
    have hsum_k : (∑ i : Fin (m + 1),
        P.eval (v (some (some i))) *
          (∏ s ∈ 𝒞.erase           (some (some i) : ι), (v (some (some i)) - v s))⁻¹) =
        -((-1 : F) ^ (m + 1) * prodX)⁻¹ *
          ∑ k : Fin (m + 1), (1 - x k) * ∏ j ∈ 𝒞.erase           k, (x j * (1 - x k * x j) / (x j - x k)) := by
      rw [𝓍             ]
      exact 𝒩                rfl fun k _ => hterm_k k
    rw [hsum_k] at hsum0
    have hfactor_ne : (-1 : F) ^ (m + 1) * prodX ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hprodX_ne
    have hmul := congrArg (fun t : F => ((-1 : F) ^ (m + 1) * prodX) * t) hsum0
    simp only [mul_zero, mul_add, mul_neg, mul_inv_cancel₀ hfactor_ne] at hmul
    have hsq : (-1 : F) ^ (m + 1) * (-1 : F) ^ (m + 1) = 1 := by
      rw [← pow_add]
      have hev : Even ((m + 1) + (m + 1)) := ⟨m + 1, rfl⟩
      exact hev.neg_one_pow
    have hmid : (-1 : F) ^ (m + 1) * prodX * (-1 : F) ^ (m + 1) = prodX := by
      calc (-1 : F) ^ (m + 1) * prodX * (-1 : F) ^ (m + 1)
          = ((-1 : F) ^ (m + 1) * (-1 : F) ^ (m + 1)) * prodX := by ring
        _ = prodX := by rw [hsq, one_mul]
    have hlast : (-1 : F) ^ (m + 1) * prodX *
        (-((-1 : F) ^ (m + 1) * prodX)⁻¹ *
          ∑ k : Fin (m + 1), (1 - x k) * ∏ j ∈ 𝒞.erase           k, (x j * (1 - x k * x j) / (x j - x k))) =
        -(∑ k : Fin (m + 1), (1 - x k) * ∏ j ∈ 𝒞.erase           k, (x j * (1 - x k * x j) / (x j - x k))) := by
      rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hfactor_ne, one_mul]
    rw [hmid, hlast] at hmul
    linear_combination -hmul

/-- Cyclic permutation sending `Fin.last n ↦ k` and `i.castSucc ↦ k.succAbove i`. -/
noncomputable def q75 {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.lastCases k (fun i => k.succAbove i))
    (𝓮.mp                              fun a b hab => by
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact absurd hab.symm (Fin.succAbove_ne k j)
      | cast i =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact absurd hab (Fin.succAbove_ne k i)
        | cast j =>
          simp only [Fin.lastCases_castSucc] at hab
          exact congrArg Fin.castSucc (Fin.succAbove_right_injective hab))

lemma q76 {n : ℕ} (k : Fin (n + 1)) :
    q75 k (Fin.last n) = k := by
  simp [q75]

lemma q77 {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    q75 k i.castSucc = k.succAbove i := by
  simp [q75]

lemma q78 {n : ℕ} (k : Fin (n + 1)) :
    (Equiv.Perm.sign (q75 k) : ℤ) = (-1 : ℤ) ^ (n - k.1) := by
  induction k using Fin.reverseInduction with
  | last =>
    have h1 : q75 (Fin.last n) = 1 := by
      ext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [q75]
      · simp [q75, Fin.succAbove_last]
    rw [h1, map_one]
    simp
  | cast i ih =>
    have hstep : q75 i.castSucc =
        Equiv.swap i.castSucc i.succ * q75 i.succ := by
      ext x
      refine Fin.lastCases ?_ (fun j => ?_) x
      · rw [Equiv.Perm.mul_apply, q76, q76,
          Equiv.swap_apply_right]
      · rw [Equiv.Perm.mul_apply, q77, q77]
        by_cases hji : j < i
        · have h1 : i.castSucc.succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hji)
          have h2 : i.succ.succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hji) (Fin.castSucc_lt_succ (i := i)))
          rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
          · intro h; have := Fin.castSucc_injective _ h; omega
          · intro h; have : j.1 = i.1 + 1 := congrArg Fin.val h; omega
        · by_cases hjeq : j = i
          · subst hjeq
            have h1 : j.castSucc.succAbove j = j.succ :=
              Fin.succAbove_of_le_castSucc _ _ le_rfl
            have h2 : j.succ.succAbove j = j.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := j))
            rw [h1, h2, Equiv.swap_apply_left]
          · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hji) (Ne.symm hjeq)
            have h1 : i.castSucc.succAbove j = j.succ :=
              Fin.succAbove_of_le_castSucc _ _ (le_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hgt))
            have h2 : i.succ.succAbove j = j.succ :=
              Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
            rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
            · intro h; have : j.1 + 1 = i.1 := congrArg Fin.val h; omega
            · intro h; have : j.1 + 1 = i.1 + 1 := congrArg Fin.val h; omega
    have hne : i.castSucc ≠ i.succ := ne_of_lt (Fin.castSucc_lt_succ (i := i))
    rw [hstep, map_mul, Equiv.Perm.sign_swap hne]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, ih]
    have hi : i.1 < n := i.2
    have hexp : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
    change (-1 : ℤ) * (-1 : ℤ) ^ (n - (i.1 + 1)) = (-1 : ℤ) ^ (n - i.1)
    rw [hexp, pow_succ, mul_comm]

/-- Rational function form of Littlewood's identity over any field `F`. -/
lemma q79 {F : Type*} [Field F] :
    ∀ (n : ℕ) (x : Fin n → F),
      𝒲                  x →
      (∀ i, x i ≠ 0) →
      (∀ i, x i ≠ -1) →
      (∀ s : Finset (Fin n), s.Nonempty → ∏ i ∈ s, x i ≠ 1) →
      ∑ w : Equiv.Perm (Fin n), (Equiv.Perm.sign w : F) *
        (∏ i : Fin n, x (w i) ^ (n - 1 - i.1)) /
        (∏ i : Fin n, (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin n => j ≤ i), x (w j))) =
      (∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j), (x i - x j)) /
        ((∏ i : Fin n, (1 - x i)) *
          ∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j), (1 - x i * x j))
  | 0, x, _, _, _, _ => by simp
  | n + 1, x, hinj, hx0, hx1, hprod1 => by
    classical
    -- Group `w : Perm (Fin (n + 1))` by `k = w (Fin.last n)` via `q75 k * q48 τ`!
    have hbij : ∀ (f : Equiv.Perm (Fin (n + 1)) → F),
        ∑ w : Equiv.Perm (Fin (n + 1)), f w =
          ∑ k : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n), f (q75 k * q48 τ) := by
      intro f
      rw [← 𝔜                  ]
      symm
      refine 𝓊              (fun p _ => q75 p.1 * q48 p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact 𝒢               _
      · rintro ⟨k₁, τ₁⟩ _ ⟨k₂, τ₂⟩ _ h
        have hk : k₁ = k₂ := by
          have h1 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) h
          simpa [q76, q50] using h1
        subst hk
        have hτ : q48 τ₁ = q48 τ₂ := mul_left_cancel h
        exact Prod.ext rfl (q51 hτ)
      · intro w _
        let k := w (Fin.last n)
        let σ := (q75 k)⁻¹ * w
        have hσ_last : σ (Fin.last n) = Fin.last n := by
          dsimp [σ]
          exact (q75 k).symm_apply_eq.mpr (q76 k).symm
        have hne_last : ∀ i : Fin n, σ i.castSucc ≠ Fin.last n := fun i h =>
          Fin.castSucc_ne_last i (σ.injective (h.trans hσ_last.symm))
        have hne_last_symm : ∀ i : Fin n, σ.symm i.castSucc ≠ Fin.last n := fun i h =>
          Fin.castSucc_ne_last i (σ.symm.injective (h.trans (σ.symm_apply_eq.mpr hσ_last.symm).symm))
        let τ : Equiv.Perm (Fin n) :=
          { toFun := fun i => ⟨(σ i.castSucc).1, by
              have hlt := (σ i.castSucc).2
              have hne : (σ i.castSucc).1 ≠ n := fun h => hne_last i (Fin.ext h)
              omega⟩
            invFun := fun i => ⟨(σ.symm i.castSucc).1, by
              have hlt := (σ.symm i.castSucc).2
              have hne : (σ.symm i.castSucc).1 ≠ n := fun h => hne_last_symm i (Fin.ext h)
              omega⟩
            left_inv := fun i => by ext; dsimp; rw [Equiv.symm_apply_apply]; rfl
            right_inv := fun i => by ext; dsimp; rw [Equiv.apply_symm_apply]; rfl }
        have hτ_eq : q48 τ = σ := by
          ext y
          refine Fin.lastCases ?_ (fun i => ?_) y
          · rw [q50, hσ_last]
          · rw [q49]; rfl
        refine ⟨(k, τ), 𝒢               _, ?_⟩
        rw [hτ_eq]
        dsimp [σ]
        exact mul_inv_cancel_left _ _
      · intro _ _; rfl
    rw [hbij]
    have hlast_den : ∀ w : Equiv.Perm (Fin (n + 1)),
        (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => j ≤ Fin.last n), x (w j)) =
          1 - ∏ j : Fin (n + 1), x j := fun w => by
      congr 1
      have hall : 𝒞.filter           (fun j : Fin (n + 1) => j ≤ Fin.last n) = 𝒞           := by
        ext j; simp [Fin.le_last]
      rw [hall]
      exact Equiv.prod_comp w x
    have hterm_rewrite : ∀ (k : Fin (n + 1)),
        (∑ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign (q75 k * q48 τ) : F) *
            (∏ i : Fin (n + 1), x ((q75 k * q48 τ) i) ^ (n - i.1)) /
            (∏ i : Fin (n + 1),
              (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => j ≤ i),
                x ((q75 k * q48 τ) j)))) =
        ((-1 : F) ^ (n - k.1) * (∏ j ∈ 𝒞.erase           k, x j) / (1 - ∏ j : Fin (n + 1), x j)) *
          ∑ τ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign τ : F) *
              (∏ i : Fin n, x (k.succAbove (τ i)) ^ (n - 1 - i.1)) /
              (∏ i : Fin n,
                (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin n => j ≤ i),
                  x (k.succAbove (τ j)))) := by
      intro k
      rw [𝓍             ]
      refine 𝒩                rfl fun τ _ => ?_
      let w := q75 k * q48 τ
      have hw_cast : ∀ i : Fin n, w i.castSucc = k.succAbove (τ i) := fun i => by
        dsimp [w]; rw [q49, q77]
      have hw_sign : (Equiv.Perm.sign w : F) = (-1 : F) ^ (n - k.1) * (Equiv.Perm.sign τ : F) := by
        dsimp [w]
        rw [map_mul, q52, Units.val_mul, 𝓳           , q78]
        push_cast
        rfl
      have hnum : (∏ i : Fin (n + 1), x (w i) ^ (n - i.1)) =
          (∏ j ∈ 𝒞.erase           k, x j) * ∏ i : Fin n, x (k.succAbove (τ i)) ^ (n - 1 - i.1) := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        have hpermX : (∏ j ∈ 𝒞.erase           k, x j) = ∏ i : Fin n, x (k.succAbove (τ i)) := by
          have h1 : (∏ j ∈ 𝒞.erase           k, x j) = ∏ i : Fin n, x (k.succAbove i) := by
            symm
            refine 𝒽               (fun i _ => k.succAbove i) ?_ ?_ ?_ ?_
            · intro i _; exact 𝒷.mpr                ⟨Fin.succAbove_ne k i, 𝒢               _⟩
            · intro i₁ _ i₂ _ h; exact Fin.succAbove_right_injective h
            · intro j hj
              rcases Fin.exists_succAbove_eq (𝒷.mp                hj).1 with ⟨i, hi⟩
              exact ⟨i, 𝒢               _, hi⟩
            · intro _ _; rfl
          rw [h1]
          exact (Equiv.prod_comp τ (fun i => x (k.succAbove i))).symm
        rw [hpermX, ← 𝒹                      ]
        refine 𝒯                 rfl fun i _ => ?_
        rw [hw_cast i]
        have hi : i.1 < n := i.2
        have hexp : n - i.1 = (n - 1 - i.1) + 1 := by omega
        change x (k.succAbove (τ i)) ^ (n - i.1) = _
        rw [hexp, pow_succ, mul_comm]
      have hden : (∏ i : Fin (n + 1),
            (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => j ≤ i), x (w j))) =
          (1 - ∏ j : Fin (n + 1), x j) *
            ∏ i : Fin n, (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin n => j ≤ i), x (k.succAbove (τ j))) := by
        rw [Fin.prod_univ_castSucc, hlast_den w, mul_comm]
        congr 1
        refine 𝒯                 rfl fun i _ => ?_
        congr 1
        refine 𝒽               (fun j hj => ⟨j.1, by
            have hle : j ≤ i.castSucc := (𝒜.mp                 hj).2
            have hi := i.2
            have : j.1 ≤ i.1 := hle
            omega⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [𝒜                , 𝒢              , true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · intro j hj
          simp only [𝒜                , 𝒢              , true_and] at hj
          refine ⟨j.castSucc, by simp [Fin.castSucc_le_castSucc_iff.mpr hj], by ext; rfl⟩
        · intro j hj
          have hj_eq : j = (⟨j.1, by
              have hle : j ≤ i.castSucc := (𝒜.mp                 hj).2
              have hi := i.2
              have : j.1 ≤ i.1 := hle
              omega⟩ : Fin n).castSucc := by ext; rfl
          conv_lhs => rw [hj_eq]
          rw [hw_cast]
      dsimp only [w] at hw_sign hnum hden
      rw [hw_sign, hnum, hden, div_mul_div_comm]
      ring
    -- Apply induction hypothesis to `x ∘ k.succAbove` for each `k`!
    have hIH : ∀ k : Fin (n + 1),
        (∑ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign τ : F) *
            (∏ i : Fin n, x (k.succAbove (τ i)) ^ (n - 1 - i.1)) /
            (∏ i : Fin n,
              (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin n => j ≤ i),
                x (k.succAbove (τ j))))) =
        (∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j),
            (x (k.succAbove i) - x (k.succAbove j))) /
          ((∏ i : Fin n, (1 - x (k.succAbove i))) *
            ∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j),
              (1 - x (k.succAbove i) * x (k.succAbove j))) := by
      intro k
      refine q79 n (x ∘ k.succAbove)
        (hinj.comp Fin.succAbove_right_injective)
        (fun i => hx0 _) (fun i => hx1 _) (fun s hs => ?_)
      change ∏ i ∈ s, x (k.succAbove i) ≠ 1
      have himg : ∏ i ∈ s, x (k.succAbove i) = ∏ j ∈ s.image k.succAbove, x j :=
        (𝓡                 (fun _ _ _ _ h => Fin.succAbove_right_injective h)).symm
      rw [himg]
      exact hprod1 _ (hs.image _)
    -- Simplify the sum over `k` and compare with RHS using `q74`!
    have hgoal_rw : (∑ k : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign (q75 k * q48 τ) : F) *
          (∏ i : Fin (n + 1), x ((q75 k * q48 τ) i) ^ (n + 1 - 1 - i.1)) /
          (∏ i : Fin (n + 1),
            (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => j ≤ i),
              x ((q75 k * q48 τ) j)))) =
        ∑ k : Fin (n + 1),
          ((-1 : F) ^ (n - k.1) * (∏ j ∈ 𝒞.erase           k, x j) / (1 - ∏ j : Fin (n + 1), x j)) *
            ((∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j),
                (x (k.succAbove i) - x (k.succAbove j))) /
              ((∏ i : Fin n, (1 - x (k.succAbove i))) *
                ∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j),
                  (1 - x (k.succAbove i) * x (k.succAbove j)))) := by
      refine 𝒩                rfl fun k _ => ?_
      have hsub_eq : (n + 1 - 1) = n := Nat.add_sub_cancel n 1
      simp_rw [hsub_eq]
      rw [hterm_rewrite k, hIH k]
    rw [hgoal_rw]
    let numAll : F := ∏ i : Fin (n + 1), ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => i < j), (x i - x j)
    let den1All : F := ∏ i : Fin (n + 1), (1 - x i)
    let den2All : F := ∏ i : Fin (n + 1), ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => i < j), (1 - x i * x j)
    have hden1_ne : den1All ≠ 0 := 𝒴.mpr                       fun i _ h0 =>
      hprod1 {i} (𝕳                         i) (by simpa using (sub_eq_zero.mp h0).symm)
    have hden2_ne : den2All ≠ 0 := 𝒴.mpr                       fun i _ =>
      𝒴.mpr                       fun j hj h0 => by
        have hij : i < j := (𝒜.mp                 hj).2
        have hne : i ≠ j := ne_of_lt hij
        have h2 : ∏ t ∈ ({i, j} : Finset (Fin (n + 1))), x t = 1 := by
          rw [𝕴                hne]
          exact (sub_eq_zero.mp h0).symm
        exact hprod1 {i, j} (𝕻                      i {j}) h2
    have hprodAll_ne : 1 - ∏ j : Fin (n + 1), x j ≠ 0 := fun h0 =>
      hprod1 𝒞           𝕩                    (sub_eq_zero.mp h0).symm
    -- Relate the `succAbove k` products to the full products `numAll`, `den1All`, `den2All`!
    have hpair_split : ∀ (g : Fin (n + 1) → Fin (n + 1) → F) (k : Fin (n + 1)),
        (∏ i : Fin (n + 1), ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => i < j), g i j) =
        (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => j < k), g j k) *
        (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), g k j) *
        (∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j), g (k.succAbove i) (k.succAbove j)) := by
      intro g k
      let P := (𝒞           : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p => p.1 < p.2)
      have hP_eq : ∀ (h : Fin (n + 1) → Fin (n + 1) → F),
          (∏ i : Fin (n + 1), ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => i < j), h i j) =
            ∏ p ∈ P, h p.1 p.2 := fun h => by
        rw [𝓌                 ]
        refine 𝒽               (fun q _ => (q.1, q.2)) ?_ ?_ ?_ ?_
        · intro q hq; simp only [𝒿               , 𝒢              , 𝒜                , true_and] at hq
          simp [P, hq]
        · intro q₁ _ q₂ _ heq; cases q₁; cases q₂; simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩; rfl
        · intro p hp; simp only [P, 𝒜                , 𝒢              , true_and] at hp
          exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
        · intro _ _; rfl
      rw [hP_eq g]
      let P1 := P.filter (fun p => p.2 = k)
      let P2 := P.filter (fun p => p.1 = k)
      let P3 := P.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k)
      have hP_part : P = P1 ∪ (P2 ∪ P3) := by
        ext ⟨a, b⟩
        simp only [P, P1, P2, P3, 𝓖               , 𝒜                , 𝒢              , true_and]
        constructor
        · intro hab
          by_cases hb : b = k
          · exact Or.inl ⟨hab, hb⟩
          · by_cases ha : a = k
            · exact Or.inr (Or.inl ⟨hab, ha⟩)
            · exact Or.inr (Or.inr ⟨hab, ha, hb⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj1 : Disjoint P1 (P2 ∪ P3) := by
        rw [𝓁                   ]
        intro ⟨a, b⟩ h1 h23
        simp only [P, P1, P2, P3, 𝓖               , 𝒜                , 𝒢              , true_and] at h1 h23
        rcases h23 with ⟨hab, rfl⟩ | ⟨_, _, hne⟩
        · exact (ne_of_lt h1.1) h1.2.symm
        · exact hne h1.2
      have hdisj2 : Disjoint P2 P3 := by
        rw [𝓁                   ]
        intro ⟨a, b⟩ h2 h3
        simp only [P, P2, P3, 𝒜                , 𝒢              , true_and] at h2 h3
        exact h3.2.1 h2.2
      rw [hP_part, 𝓠                 hdisj1, 𝓠                 hdisj2, ← mul_assoc]
      congr 1
      · congr 1
        · refine 𝒽               (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp; simp only [P, P1, 𝒜                , 𝒢              , true_and] at hp ⊢
            rw [← hp.2]; exact hp.1
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [P, P1, 𝒜                , 𝒢              , true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
          · intro j hj; simp only [𝒜                , 𝒢              , true_and] at hj
            exact ⟨(j, k), by simp [P, P1, hj], rfl⟩
          · intro p hp; simp only [P, P1, 𝒜                , 𝒢              , true_and] at hp
            rw [hp.2]
        · refine 𝒽               (fun p _ => p.2) ?_ ?_ ?_ ?_
          · intro p hp; simp only [P, P2, 𝒜                , 𝒢              , true_and] at hp ⊢
            rw [← hp.2]; exact hp.1
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [P, P2, 𝒜                , 𝒢              , true_and] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
          · intro j hj; simp only [𝒜                , 𝒢              , true_and] at hj
            exact ⟨(k, j), by simp [P, P2, hj], rfl⟩
          · intro p hp; simp only [P, P2, 𝒜                , 𝒢              , true_and] at hp
            rw [hp.2]
      · rw [𝓌                 ]
        symm
        refine 𝒽               (fun q _ => (k.succAbove q.1, k.succAbove q.2)) ?_ ?_ ?_ ?_
        · intro q hq
          simp only [𝒿               , 𝒢              , 𝒜                , true_and] at hq
          simp only [P, P3, 𝒜                , 𝒢              , true_and]
          exact ⟨Fin.succAbove_lt_succAbove_iff.mpr hq, Fin.succAbove_ne k q.1, Fin.succAbove_ne k q.2⟩
        · intro q₁ _ q₂ _ h
          simp only [Prod.mk.injEq] at h
          have h1 := Fin.succAbove_right_injective h.1
          have h2 := Fin.succAbove_right_injective h.2
          cases q₁; cases q₂; dsimp at h1 h2; subst h1; subst h2; rfl
        · intro p hp
          simp only [P, P3, 𝒜                , 𝒢              , true_and] at hp
          rcases Fin.exists_succAbove_eq hp.2.1 with ⟨a, ha⟩
          rcases Fin.exists_succAbove_eq hp.2.2 with ⟨b, hb⟩
          have hab : a < b := by
            rw [← Fin.succAbove_lt_succAbove_iff (p := k), ha, hb]
            exact hp.1
          refine ⟨⟨a, b⟩, by simp [hab], Prod.ext ha hb⟩
        · intro _ _; rfl
    have hterm_ratio : ∀ k : Fin (n + 1),
        ((-1 : F) ^ (n - k.1) * (∏ j ∈ 𝒞.erase           k, x j) / (1 - ∏ j : Fin (n + 1), x j)) *
          ((∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j),
              (x (k.succAbove i) - x (k.succAbove j))) /
            ((∏ i : Fin n, (1 - x (k.succAbove i))) *
              ∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j),
                (1 - x (k.succAbove i) * x (k.succAbove j)))) =
        (numAll / (den1All * den2All)) / (1 - ∏ j : Fin (n + 1), x j) *
          ((1 - x k) * ∏ j ∈ 𝒞.erase           k, (x j * (1 - x k * x j) / (x j - x k))) := by
      intro k
      have hnum_s := hpair_split (fun a b => x a - x b) k
      have hden2_s := hpair_split (fun a b => 1 - x a * x b) k
      have hden1_s : den1All = (1 - x k) * ∏ i : Fin n, (1 - x (k.succAbove i)) :=
        Fin.prod_univ_succAbove (fun i => 1 - x i) k
      -- Combine `< k` and `> k` into `erase k`!
      have herase_split : ∀ (f : Fin (n + 1) → F),
          (∏ j ∈ 𝒞.erase           k, f j) =
            (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => j < k), f j) *
            (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), f j) := fun f => by
        have hu : 𝒞.erase           k =
            𝒞.filter           (fun j : Fin (n + 1) => j < k) ∪
            𝒞.filter           (fun j : Fin (n + 1) => k < j) := by
          ext j; simp only [𝒷               , 𝒢              , and_true, 𝓖               ,
            𝒜                , true_and]
          exact ne_iff_lt_or_gt
        have hd : Disjoint (𝒞.filter           (fun j : Fin (n + 1) => j < k))
            (𝒞.filter           (fun j : Fin (n + 1) => k < j)) := by
          rw [𝓁                   ]; intro j h1 h2
          simp only [𝒜                , 𝒢              , true_and] at h1 h2
          exact not_lt.mpr (le_of_lt h1) h2
        rw [hu, 𝓠                 hd]
      have hden2_k :
          (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => j < k), (1 - x j * x k)) *
          (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), (1 - x k * x j)) =
          ∏ j ∈ 𝒞.erase           k, (1 - x k * x j) := by
        rw [herase_split]
        congr 1
        exact 𝒯                 rfl fun j _ => by ring
      have hnum_k :
          (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => j < k), (x j - x k)) *
          (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), (x k - x j)) =
          (-1 : F) ^ (n - k.1) * ∏ j ∈ 𝒞.erase           k, (x j - x k) := by
        rw [herase_split]
        have hgt_card : (𝒞.filter           (fun j : Fin (n + 1) => k < j)).card = n - k.1 := by
          have hbij_gt : 𝒞.filter           (fun j : Fin (n + 1) => k < j) =
              (𝒞           : Finset (Fin (n - k.1))).image (fun t => ⟨k.1 + 1 + t.1, by have := t.2; omega⟩) := by
            ext j
            simp only [𝒜                , 𝒢              , true_and, 𝓃               ]
            constructor
            · intro hlt
              refine ⟨⟨j.1 - k.1 - 1, by have := j.2; omega⟩, Fin.ext ?_⟩
              show k.1 + 1 + (j.1 - k.1 - 1) = j.1
              have : k.1 < j.1 := hlt
              omega
            · rintro ⟨t, rfl⟩
              show k.1 < k.1 + 1 + t.1; omega
          rw [hbij_gt, 𝓅                              _ (fun a b h => by
            have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)),
            𝓭               , 𝓢               ]
        have hneg : (∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), (x k - x j)) =
            (-1 : F) ^ (n - k.1) * ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), (x j - x k) := by
          calc ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), (x k - x j)
              = ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), (-1 : F) * (x j - x k) :=
                𝒯                 rfl fun j _ => by ring
            _ = (-1 : F) ^ (n - k.1) * ∏ j ∈ 𝒞.filter           (fun j : Fin (n + 1) => k < j), (x j - x k) := by
                rw [𝒹                      , 𝔂                , hgt_card]
        rw [hneg]; ring
      -- Check nonzeros for `field_simp`
      have hden1_sub_ne : (∏ i : Fin n, (1 - x (k.succAbove i))) ≠ 0 := by
        intro h0; rw [hden1_s, h0, mul_zero] at hden1_ne; exact hden1_ne rfl
      have hden2_sub_ne : (∏ i : Fin n, ∏ j ∈ 𝒞.filter           (fun j : Fin n => i < j),
          (1 - x (k.succAbove i) * x (k.succAbove j))) ≠ 0 := by
        intro h0
        have hne := hden2_ne
        dsimp only [den2All] at hne
        rw [hden2_s, h0, mul_zero] at hne
        exact hne rfl
      have hdiff_k_ne : (∏ j ∈ 𝒞.erase           k, (x j - x k)) ≠ 0 :=
        𝒴.mpr                       fun j hj h0 =>
          (𝒷.mp                hj).1 (hinj (sub_eq_zero.mp h0))
      have hpow_sq : (-1 : F) ^ (n - k.1) * (-1 : F) ^ (n - k.1) = 1 := by
        rw [← pow_add]
        have hev : Even ((n - k.1) + (n - k.1)) := ⟨n - k.1, rfl⟩
        exact hev.neg_one_pow
      rw [hden1_s]
      change _ = (numAll / (((1 - x k) * ∏ i : Fin n, (1 - x (k.succAbove i))) * den2All)) /
          (1 - ∏ j : Fin (n + 1), x j) *
          ((1 - x k) * ∏ j ∈ 𝒞.erase           k, (x j * (1 - x k * x j) / (x j - x k)))
      have h1xk_ne : (1 - x k) ≠ 0 := fun h0 => by
        rw [hden1_s, h0, zero_mul] at hden1_ne; exact hden1_ne rfl
      dsimp only [numAll, den2All]
      rw [hnum_s, hnum_k, hden2_s, hden2_k]
      simp only [𝔒                      , 𝒹                      ]
      have hden2_k_ne : (∏ j ∈ 𝒞.erase           k, (1 - x k * x j)) ≠ 0 := by
        intro h0
        have hne := hden2_ne
        dsimp only [den2All] at hne
        rw [hden2_s, hden2_k, h0, zero_mul] at hne
        exact hne rfl
      field_simp [h1xk_ne, hden1_sub_ne, hden2_sub_ne, hden2_k_ne, hdiff_k_ne, hprodAll_ne]
    simp_rw [hterm_ratio]
    rw [← 𝓍             , q74 x hinj hx0 hx1, div_mul_cancel₀ _ hprodAll_ne]

/-- The geometric power series `(1 - x^d)⁻¹ = ∑_{k ≥ 0} x^{k d}` in `MvPowerSeries (Fin N) ℚ`. -/
noncomputable def q80 {N : ℕ} (d : Fin N →₀ ℕ) : MvPowerSeries (Fin N) ℚ :=
  open Classical in
  fun e => if ∃ k : ℕ, k • d = e then 1 else 0

lemma q81 {N : ℕ} (d e : Fin N →₀ ℕ) :
    MvPowerSeries.coeff e (q80 d) =
      @ite ℚ (∃ k : ℕ, k • d = e) (Classical.propDecidable _) 1 0 := rfl

lemma q82 {N : ℕ} {d : Fin N →₀ ℕ} (hd : d ≠ 0) :
    (1 - MvPowerSeries.monomial d (1 : ℚ)) * q80 d = 1 := by
  classical
  ext e
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_one]
  rw [q81, q81]
  by_cases he : e = 0
  · subst he
    rw [if_pos rfl, if_pos ⟨0, zero_smul _ _⟩]
    have hnotle : ¬ d ≤ 0 := fun h => hd (le_antisymm h (bot_le))
    rw [if_neg hnotle, sub_zero]
  · rw [if_neg he]
    by_cases hex : ∃ k : ℕ, k • d = e
    · rcases hex with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0; rw [zero_smul] at hk; exact he hk.symm
      have hdle : d ≤ e := by
        rw [← hk]
        calc d = 1 • d := (one_smul ℕ d).symm
          _ ≤ k • d := by
            intro i; simp only [Finsupp.smul_apply, smul_eq_mul]
            exact Nat.mul_le_mul_right _ hk_pos
      have hsub_ex : ∃ m : ℕ, m • d = e - d := by
        refine ⟨k - 1, ?_⟩
        ext i
        have hi := congrArg (fun f : Fin N →₀ ℕ => f i) hk
        simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul] at hi ⊢
        rw [← hi, Nat.sub_mul, one_mul]
      rw [if_pos ⟨k, hk⟩, if_pos hdle, one_mul, if_pos hsub_ex, sub_self]
    · rw [if_neg hex]
      split_ifs with hdle hsub_ex
      · exfalso
        rcases hsub_ex with ⟨m, hm⟩
        apply hex
        refine ⟨m + 1, ?_⟩
        rw [add_smul, one_smul, hm]
        exact tsub_add_cancel_of_le hdle
      · simp
      · simp

lemma q83 {N : ℕ} {d : Fin N →₀ ℕ} (hd : d ≠ 0) : 0 < Finsupp.degree d := by
  by_contra h0
  have hd0 : Finsupp.degree d = 0 := by omega
  rw [Finsupp.degree_eq_sum] at hd0
  apply hd
  ext i
  exact 𝓬                      ((𝒾                    (f := fun j => d j) (fun _ _ => 𝓂           _) (𝒢               i)).trans_eq hd0)

lemma q84 {N : ℕ} (k : ℕ) (d : Fin N →₀ ℕ) :
    Finsupp.degree (k • d) = k * Finsupp.degree d := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, 𝓍             ]
  refine 𝒩                rfl fun i _ => by simp

lemma q85 {N : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (d : ι → (Fin N →₀ ℕ)) (hd : ∀ i ∈ s, d i ≠ 0)
    (e : Fin N →₀ ℕ) (B : ℕ) (hB : Finsupp.degree e ≤ B) :
    MvPowerSeries.coeff e (∏ i ∈ s, q80 (d i)) =
      ((𝒞.filter           fun c : s → Fin (B + 1) =>
        ∑ i : s, (c i).1 • d i.1 = e).card : ℚ) := by
  classical
  induction s using 𝔗                     generalizing e with
  | empty =>
    rw [𝔢                , MvPowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he
      rw [if_pos rfl]
      have hcard : (𝒞.filter           fun c : (∅ : Finset ι) → Fin (B + 1) =>
          ∑ i : (∅ : Finset ι), (c i).1 • d i.1 = 0).card = 1 := by
        have hfilt : (𝒞.filter           fun c : (∅ : Finset ι) → Fin (B + 1) =>
            ∑ i : (∅ : Finset ι), (c i).1 • d i.1 = 0) = 𝒞           := by
          ext c; simp
        rw [hfilt, 𝓭               , 𝕢               ]
        simp
      rw [hcard]; norm_num
    · rw [if_neg he]
      have hfilt : (𝒞.filter           fun c : (∅ : Finset ι) → Fin (B + 1) =>
          ∑ i : (∅ : Finset ι), (c i).1 • d i.1 = e) = ∅ := by
        ext c; simp [Ne.symm he]
      rw [hfilt, 𝔄                ]; norm_num
  | cons a s has ih =>
    rw [𝔤               , MvPowerSeries.coeff_mul]
    have hda : d a ≠ 0 := hd a (𝓈                    a s)
    have hds : ∀ i ∈ s, d i ≠ 0 := fun i hi => hd i (𝓚                      hi)
    have hda_pos : 0 < Finsupp.degree (d a) := q83 hda
    -- Express the antidiagonal sum as a sum over `k : Fin (B + 1)` with `k • d a ≤ e`
    let goodK : Finset (Fin (B + 1)) := 𝒞.filter           fun k : Fin (B + 1) => k.1 • d a ≤ e
    have hsum_eq : (∑ ab ∈ 𝒰                                   e,
        MvPowerSeries.coeff ab.1 (q80 (d a)) *
        MvPowerSeries.coeff ab.2 (∏ i ∈ s, q80 (d i))) =
        ∑ k ∈ goodK, MvPowerSeries.coeff (e - k.1 • d a) (∏ i ∈ s, q80 (d i)) := by
      have hsub : (𝒰                                   e).filter (fun ab => ∃ k : ℕ, k • d a = ab.1) ⊆
          𝒰                                   e :=
        𝔚                    _ _
      rw [← 𝓒                 hsub]
      · refine 𝓊              (fun ab hab =>
          let hk := (𝒜.mp                 hab).2
          let k := hk.choose
          ⟨k, by
            have hkeq : k • d a = ab.1 := hk.choose_spec
            have hadd : ab.1 + ab.2 = e := 𝒪.mp                                       (𝒜.mp                 hab).1
            have hdeg1 : Finsupp.degree ab.1 ≤ Finsupp.degree e := by
              rw [← hadd, map_add]; omega
            have hdegk : k * Finsupp.degree (d a) = Finsupp.degree ab.1 := by
              rw [← hkeq, q84]
            have : k ≤ k * Finsupp.degree (d a) := Nat.le_mul_of_pos_right k hda_pos
            omega⟩) ?_ ?_ ?_ ?_
        · intro ab hab
          simp only [goodK, 𝒜                , 𝒢              , true_and]
          have hadd : ab.1 + ab.2 = e := 𝒪.mp                                       (𝒜.mp                 hab).1
          rw [(𝒜.mp                 hab).2.choose_spec, ← hadd]
          exact le_self_add
        · intro ab₁ hab₁ ab₂ hab₂ h
          have hk_eq : (𝒜.mp                 hab₁).2.choose = (𝒜.mp                 hab₂).2.choose :=
            congrArg Fin.val h
          have h1 : ab₁.1 = ab₂.1 := by
            rw [← (𝒜.mp                 hab₁).2.choose_spec, ← (𝒜.mp                 hab₂).2.choose_spec, hk_eq]
          have hadd1 : ab₁.1 + ab₁.2 = e := 𝒪.mp                                       (𝒜.mp                 hab₁).1
          have hadd2 : ab₂.1 + ab₂.2 = e := 𝒪.mp                                       (𝒜.mp                 hab₂).1
          have h2 : ab₁.2 = ab₂.2 := add_left_cancel (h1 ▸ hadd1.trans hadd2.symm)
          exact Prod.ext h1 h2
        · intro k hk
          have hkle : k.1 • d a ≤ e := (𝒜.mp                 hk).2
          refine ⟨(k.1 • d a, e - k.1 • d a), ?_, ?_⟩
          · rw [𝒜                , 𝒪                                      ]
            exact ⟨add_tsub_cancel_of_le hkle, ⟨k.1, rfl⟩⟩
          · ext
            dsimp
            have hspec := (⟨k.1, rfl⟩ : ∃ m : ℕ, m • d a = k.1 • d a).choose_spec
            have hdeg := congrArg Finsupp.degree hspec
            rw [q84, q84] at hdeg
            exact Nat.eq_of_mul_eq_mul_right hda_pos hdeg
        · intro ab hab
          have hk := (𝒜.mp                 hab).2
          rw [q81, if_pos hk, one_mul]
          congr 1
          have hadd : ab.1 + ab.2 = e := 𝒪.mp                                       (𝒜.mp                 hab).1
          dsimp
          rw [hk.choose_spec, ← hadd, add_tsub_cancel_left]
      · intro ab _ hnot
        simp only [𝒜                ] at hnot
        rw [q81, if_neg (fun h => hnot ⟨by assumption, h⟩), zero_mul]
    rw [hsum_eq]
    have hih_k : ∀ k ∈ goodK,
        MvPowerSeries.coeff (e - k.1 • d a) (∏ i ∈ s, q80 (d i)) =
          ((𝒞.filter           fun c' : s → Fin (B + 1) =>
            ∑ i : s, (c' i).1 • d i.1 = e - k.1 • d a).card : ℚ) := by
      intro k hk
      have hkle : k.1 • d a ≤ e := (𝒜.mp                 hk).2
      have hdeg_le : Finsupp.degree (e - k.1 • d a) ≤ B := by
        have hadd : k.1 • d a + (e - k.1 • d a) = e := add_tsub_cancel_of_le hkle
        have hdadd : Finsupp.degree (k.1 • d a) + Finsupp.degree (e - k.1 • d a) = Finsupp.degree e := by
          rw [← map_add, hadd]
        omega
      exact ih hds (e - k.1 • d a) hdeg_le
    rw [𝒩                rfl hih_k, ← 𝔰           ]
    congr 1
    -- Biject `Σ k ∈ goodK, {c' : s → Fin (B+1) | ∑ c' • d = e - k • d a}` with `{c : cons a s → Fin (B+1) | ∑ c • d = e}`!
    rw [← 𝔣                ]
    symm
    refine 𝓱              
      (fun c hc =>
        ⟨c ⟨a, 𝓈                    a s⟩, fun i => c ⟨i.1, 𝓚                      i.2⟩⟩)
      ?_ ?_ ?_
    · intro c hc
      have hsum_c : ∑ i : 𝓆           a s has, (c i).1 • d i.1 = e := (𝒜.mp                 hc).2
      have hsplit_c : (c ⟨a, 𝓈                    a s⟩).1 • d a +
          ∑ i : s, (c ⟨i.1, 𝓚                      i.2⟩).1 • d i.1 = e := by
        rw [← hsum_c]
        have hattach : ∑ i : 𝓆           a s has, (c i).1 • d i.1 =
            ∑ i ∈ (𝓆           a s has).attach, (c i).1 • d i.1 := rfl
        rw [hattach]
        have hmem_a : (⟨a, 𝓈                    a s⟩ : 𝓆           a s has) ∈ (𝓆           a s has).attach :=
          𝓫                 _ _
        rw [← 𝓰                    _ _ hmem_a]
        congr 1
        refine 𝓊              (fun (i : {x // x ∈ s}) _ =>
            (⟨i.1, 𝓚                      i.2⟩ : {x // x ∈ 𝓆           a s has})) ?_ ?_ ?_ ?_
        · intro i _
          refine 𝒷.mpr                ⟨?_, 𝓫                 _ _⟩
          intro heq
          have h1 : i.1 = a := congrArg (Subtype.val : {x // x ∈ 𝓆           a s has} → ι) heq
          exact has (h1 ▸ i.2)
        · intro i₁ _ i₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ 𝓆           a s has} → ι) h)
        · intro j hj
          have hjne : j.1 ≠ a := fun h => (𝒷.mp                hj).1 (Subtype.ext h)
          have hjs : j.1 ∈ s := (𝓸.mp               j.2).resolve_left hjne
          exact ⟨⟨j.1, hjs⟩, 𝒢               _, Subtype.ext rfl⟩
        · intro _ _; rfl
      rw [𝒿               , 𝒜                , 𝒜                ]
      refine ⟨⟨𝒢               _, by rw [← hsplit_c]; exact le_self_add⟩,
        𝒢               _, ?_⟩
      rw [← hsplit_c, add_tsub_cancel_left]
    · intro c₁ _ c₂ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      funext ⟨x, hx⟩
      rcases 𝓸.mp               hx with rfl | hxs
      · exact h.1
      · exact congrFun h.2 ⟨x, hxs⟩
    · intro p hp
      rw [𝒿               , 𝒜                , 𝒜                ] at hp
      rcases hp with ⟨⟨_, hkle⟩, ⟨_, hsum'⟩⟩
      let c : 𝓆           a s has → Fin (B + 1) := fun i =>
        if hi : i.1 = a then p.1 else p.2 ⟨i.1, (𝓸.mp               i.2).resolve_left hi⟩
      refine ⟨c, ?_, ?_⟩
      · rw [𝒜                ]
        refine ⟨𝒢               _, ?_⟩
        have hmem_a : (⟨a, 𝓈                    a s⟩ : 𝓆           a s has) ∈ (𝓆           a s has).attach :=
          𝓫                 _ _
        change ∑ i ∈ (𝓆           a s has).attach, (c i).1 • d i.1 = e
        rw [← 𝓰                    _ _ hmem_a]
        have hhead : c ⟨a, 𝓈                    a s⟩ = p.1 := by simp [c]
        rw [hhead]
        have htail : (∑ i ∈ (𝓆           a s has).attach.erase ⟨a, 𝓈                    a s⟩, (c i).1 • d i.1) =
            ∑ i : s, (p.2 i).1 • d i.1 := by
          symm
          refine 𝓊              (fun (i : {x // x ∈ s}) _ =>
              (⟨i.1, 𝓚                      i.2⟩ : {x // x ∈ 𝓆           a s has})) ?_ ?_ ?_ ?_
          · intro i _
            refine 𝒷.mpr                ⟨?_, 𝓫                 _ _⟩
            intro h
            have h1 : i.1 = a := congrArg (Subtype.val : {x // x ∈ 𝓆           a s has} → ι) h
            exact has (h1 ▸ i.2)
          · intro i₁ _ i₂ _ h
            exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ 𝓆           a s has} → ι) h)
          · intro j hj
            have hjne : j.1 ≠ a := fun h => (𝒷.mp                hj).1 (Subtype.ext h)
            exact ⟨⟨j.1, (𝓸.mp               j.2).resolve_left hjne⟩, 𝒢               _, Subtype.ext rfl⟩
          · intro i _
            have hne : i.1 ≠ a := fun h => has (h ▸ i.2)
            simp [c, hne]
        rw [htail, hsum', add_tsub_cancel_of_le hkle]
      · refine Sigma.ext (by simp [c]) (heq_of_eq ?_)
        funext i
        have hne : i.1 ≠ a := fun h => has (h ▸ i.2)
        simp [c, hne]

/-- The symmetric-matrix generating series `∏_i (1 - X_i)⁻¹ ∏_{i < j} (1 - X_i X_j)⁻¹`. -/
noncomputable def q86 (N : ℕ) : MvPowerSeries (Fin N) ℚ :=
  (∏ i : Fin N, q80 (Finsupp.single i 1)) *
    ∏ i : Fin N, ∏ j ∈ 𝒞.filter           (fun j : Fin N => i < j),
      q80 (Finsupp.single i 1 + Finsupp.single j 1)

lemma q87 {N : ℕ} (M : Fin N → Fin N → ℕ) (hM : ∀ i j, M i j = M j i) (i : Fin N) :
    ∑ j : Fin N, M i j =
      M i i + ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        M p.1.1 p.1.2 * ((if p.1.1 = i then 1 else 0) + (if p.1.2 = i then 1 else 0)) := by
  classical
  have h1 : (∑ p : {p : Fin N × Fin N // p.1 < p.2},
      M p.1.1 p.1.2 * ((if p.1.1 = i then 1 else 0) + (if p.1.2 = i then 1 else 0))) =
      (∑ p : {p : Fin N × Fin N // p.1 < p.2}, if p.1.1 = i then M p.1.1 p.1.2 else 0) +
      (∑ p : {p : Fin N × Fin N // p.1 < p.2}, if p.1.2 = i then M p.1.1 p.1.2 else 0) := by
    rw [← 𝒸                     ]
    refine 𝒩                rfl fun p _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hgt : (∑ p : {p : Fin N × Fin N // p.1 < p.2}, if p.1.1 = i then M p.1.1 p.1.2 else 0) =
      ∑ j ∈ 𝒞.filter           (fun j : Fin N => i < j), M i j := by
    rw [← 𝓶                ]
    refine 𝓊              (fun p _ => p.1.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp ⊢
      rw [← hp]; exact p.2
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [𝒜                , 𝒢              , true_and] at hp₁ hp₂
      exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h)
    · intro j hj
      simp only [𝒜                , 𝒢              , true_and] at hj
      exact ⟨⟨(i, j), hj⟩, by simp, rfl⟩
    · intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp
      rw [hp]
  have hlt : (∑ p : {p : Fin N × Fin N // p.1 < p.2}, if p.1.2 = i then M p.1.1 p.1.2 else 0) =
      ∑ j ∈ 𝒞.filter           (fun j : Fin N => j < i), M i j := by
    rw [← 𝓶                ]
    refine 𝓊              (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp ⊢
      rw [← hp]; exact p.2
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [𝒜                , 𝒢              , true_and] at hp₁ hp₂
      exact Subtype.ext (Prod.ext h (hp₁.trans hp₂.symm))
    · intro j hj
      simp only [𝒜                , 𝒢              , true_and] at hj
      exact ⟨⟨(j, i), hj⟩, by simp, rfl⟩
    · intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp
      rw [hp, hM]
  rw [hgt, hlt]
  rw [← 𝓰                    _ _ (𝒢               i)]
  congr 1
  have hu : 𝒞.erase           i =
      𝒞.filter           (fun j : Fin N => i < j) ∪
      𝒞.filter           (fun j : Fin N => j < i) := by
    ext j
    simp only [𝒷               , 𝒢              , and_true, 𝓖               ,
      𝒜                , true_and]
    exact ne_iff_lt_or_gt.trans or_comm
  have hd : Disjoint (𝒞.filter           (fun j : Fin N => i < j))
      (𝒞.filter           (fun j : Fin N => j < i)) := by
    rw [𝓁                   ]; intro j h1 h2
    simp only [𝒜                , 𝒢              , true_and] at h1 h2
    exact not_lt.mpr (le_of_lt h1) h2
  rw [hu, 𝕪                hd]

lemma q88 (N : ℕ) (e : Fin N →₀ ℕ) :
    MvPowerSeries.coeff e (q86 N) = (symNatMatCount N (fun i => (e i : ℤ)) : ℚ) := by
  classical
  let ι := Fin N ⊕ {p : Fin N × Fin N // p.1 < p.2}
  let d : ι → (Fin N →₀ ℕ)
    | Sum.inl i => Finsupp.single i 1
    | Sum.inr p => Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1
  have hprod_eq : q86 N = ∏ x : ι, q80 (d x) := by
    rw [𝕠                    ]
    unfold q86
    congr 1
    rw [𝓌                 ]
    symm
    refine 𝒽               (fun p _ => ⟨p.1.1, p.1.2⟩) ?_ ?_ ?_ ?_
    · intro p _; simp [p.2]
    · intro p₁ _ p₂ _ h
      cases p₁ with | mk ab₁ h₁ =>
      cases p₂ with | mk ab₂ h₂ =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
    · intro q hq
      simp only [𝒿               , 𝒢              , 𝒜                , true_and] at hq
      exact ⟨⟨(q.1, q.2), hq⟩, 𝒢               _, rfl⟩
    · intro _ _; rfl
  have hd_ne : ∀ x ∈ (𝒞           : Finset ι), d x ≠ 0 := by
    rintro (i | ⟨⟨i, j⟩, _⟩) _ h0
    · have := congrArg (fun f : Fin N →₀ ℕ => f i) h0; simp [d] at this
    · have := congrArg (fun f : Fin N →₀ ℕ => f i) h0; simp [d] at this
  let B := ∑ i : Fin N, ((e i : ℤ)).toNat
  have hB : Finsupp.degree e ≤ B := by
    rw [Finsupp.degree_eq_sum]
    exact le_of_eq (𝒩                rfl fun i _ => by simp)
  rw [hprod_eq, q85 𝒞           d hd_ne e B hB]
  unfold symNatMatCount
  rw [if_pos (fun i => 𝓨                  (e i))]
  congr 1
  let U : Finset ι := 𝒞          
  let toMat : (U → Fin (B + 1)) → (Fin N → Fin N → Fin (B + 1)) :=
    fun c i j =>
      if hij : i < j then c ⟨Sum.inr ⟨(i, j), hij⟩, 𝒢               _⟩
      else if hji : j < i then c ⟨Sum.inr ⟨(j, i), hji⟩, 𝒢               _⟩
      else c ⟨Sum.inl i, 𝒢               _⟩
  have htoMat_sym : ∀ c i j, toMat c i j = toMat c j i := by
    intro c i j
    dsimp [toMat]
    by_cases hij : i < j
    · have hji : ¬ j < i := not_lt.mpr (le_of_lt hij)
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji]
      · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst heq; simp
  have htoMat_sum : ∀ (c : U → Fin (B + 1)) (i : Fin N),
      ∑ j : Fin N, (toMat c i j).1 =
        (∑ x : U, (c x).1 • d x.1) i := by
    intro c i
    rw [q87 (fun a b => (toMat c a b).1) (fun a b => congrArg Fin.val (htoMat_sym c a b)) i]
    rw [Finsupp.finsetSum_apply]
    have hsplit_univ : (∑ x : U, ((c x).1 • d x.1) i) =
        ∑ x : ι, ((c ⟨x, 𝒢               _⟩).1 • d x) i := by
      refine 𝓊              (fun x _ => x.1) (fun _ _ => 𝒢               _)
        (fun _ _ _ _ h => Subtype.ext h) (fun x _ => ⟨⟨x, 𝒢               _⟩, 𝒢               _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit_univ, 𝕟                   ]
    congr 1
    · rw [𝒳                    i]
      · simp [toMat, d]
      · intro j _ hji; simp [d, Finsupp.single_eq_of_ne hji.symm]
      · intro h; exact absurd (𝒢               i) h
    · refine 𝒩                rfl fun p _ => ?_
      have hp : p.1.1 < p.1.2 := p.2
      simp only [toMat, dif_pos hp, d, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
        Finsupp.single_apply]
  refine 𝓱               (fun c _ => toMat c) ?_ ?_ ?_
  · intro c hc
    have hsum_c : ∑ x : U, (c x).1 • d x.1 = e := (𝒜.mp                 hc).2
    rw [𝒜                ]
    refine ⟨𝒢               _, htoMat_sym c, fun i => ?_⟩
    rw [htoMat_sum c i, hsum_c]
    simp
  · intro c₁ _ c₂ _ h
    funext ⟨x, hx⟩
    rcases x with i | ⟨⟨i, j⟩, hij⟩
    · have hi := congrArg (fun M : Fin N → Fin N → Fin (B + 1) => M i i) h
      simpa [toMat] using hi
    · have hij' := congrArg (fun M : Fin N → Fin N → Fin (B + 1) => M i j) h
      simpa [toMat, dif_pos hij] using hij'
  · intro M hM
    rcases (𝒜.mp                 hM).2 with ⟨hMsym, hMsum⟩
    let c : U → Fin (B + 1) := fun x =>
      match x.1 with
      | Sum.inl i => M i i
      | Sum.inr p => M p.1.1 p.1.2
    have hc_mat : toMat c = M := by
      funext i j
      dsimp [toMat, c]
      split_ifs with hij hji
      · rfl
      · exact hMsym j i
      · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst heq; rfl
    refine ⟨c, ?_, hc_mat⟩
    rw [𝒜                ]
    refine ⟨𝒢               _, ?_⟩
    ext i
    rw [← htoMat_sum c i, hc_mat]
    simpa using hMsum i

/-- For `w : Perm (Fin N)`, the staircase power series
`∏_i X_{w i}^{N-1-i} * ∏_i (1 - ∏_{j ≤ i} X_{w j})⁻¹`. -/
noncomputable def q89 (N : ℕ) (w : Equiv.Perm (Fin N)) : MvPowerSeries (Fin N) ℚ :=
  MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) 1 *
    ∏ i : Fin N, q80 (q27 fun j : Fin N => if w.symm j ≤ i then 1 else 0)

lemma q90 (N : ℕ) (w : Equiv.Perm (Fin N)) (e : Fin N →₀ ℕ) :
    MvPowerSeries.coeff e (q89 N w) =
      @ite ℚ (StrictAnti (fun k : Fin N => e (w k))) (Classical.propDecidable _) 1 0 := by
  classical
  unfold q89
  rw [MvPowerSeries.coeff_monomial_mul]
  let d : Fin N → (Fin N →₀ ℕ) := fun i => q27 (fun j : Fin N => if w.symm j ≤ i then 1 else 0)
  have hd_ne : ∀ i ∈ (𝒞           : Finset (Fin N)), d i ≠ 0 := by
    intro i _ h0
    have := congrArg (fun f : Fin N →₀ ℕ => f (w i)) h0
    simp [d] at this
  by_cases hanti : StrictAnti (fun k : Fin N => e (w k))
  · rw [if_pos hanti]
    have hle_delta : q27 (q6 N ∘ w.symm) ≤ e := by
      intro j
      rw [q28, 𝒻                  ]
      have hge : ∀ k : Fin N, q6 N k ≤ e (w k) := by
        intro k
        by_cases hN : N = 0
        · subst hN; exact k.elim0
        · let last : Fin N := ⟨N - 1, by omega⟩
          have hgap := q9 hanti k last (Fin.mk_le_mk.mpr (by omega))
          dsimp [q6, last] at hgap ⊢
          omega
      simpa using hge (w.symm j)
    rw [if_pos hle_delta, one_mul]
    let e' := e - q27 (q6 N ∘ w.symm)
    let B := Finsupp.degree e'
    rw [q85 𝒞           d hd_ne e' B le_rfl]
    -- Show there is a UNIQUE `c : Finset.univ → Fin (B + 1)` with `∑ i, c i • d i = e'`!
    have hval_e' : ∀ k : Fin N, e' (w k) = e (w k) - q6 N k := by
      intro k; simp [e']
    have he'_anti : Antitone (fun k : Fin N => e' (w k)) := by
      intro a b hab
      dsimp only
      rw [hval_e' a, hval_e' b]
      have hgap := q9 hanti a b hab
      have hle : e (w b) ≤ e (w a) := hanti.antitone hab
      have ha : q6 N a ≤ e (w a) := by
        have := hle_delta (w a); simpa using this
      have hb : q6 N b ≤ e (w b) := by
        have := hle_delta (w b); simpa using this
      have hab' : a.1 ≤ b.1 := hab
      have ha' : a.1 < N := a.2
      have hb' : b.1 < N := b.2
      dsimp [q6] at ha hb ⊢
      omega
    -- Explicit unique solution `c₀ i = e'(w i) - e'(w (i+1))` (and `e'(w (N-1))` for last)!
    have hbound : ∀ k : Fin N, e' (w k) ≤ B := by
      intro k
      dsimp [B]
      rw [Finsupp.degree_eq_sum]
      exact 𝒾                    (f := fun j => e' j) (fun _ _ => 𝓂           _) (𝒢               (w k))
    let UF : Finset (Fin N) := 𝒞          
    let c₀Val : Fin N → ℕ := fun i =>
      if h : i.1 + 1 < N then e' (w i) - e' (w ⟨i.1 + 1, h⟩) else e' (w i)
    let c₀ : UF → Fin (B + 1) := fun i =>
      ⟨c₀Val i.1, by
        have hb := hbound i.1
        dsimp [c₀Val]
        split_ifs <;> omega⟩
    have hsum_c_at : ∀ (c : UF → Fin (B + 1)) (k : Fin N),
        (∑ i : UF, (c i).1 • d i.1) (w k) =
          ∑ i ∈ 𝒞.filter           (fun i : Fin N => k ≤ i), (c ⟨i, 𝒢               _⟩).1 := by
      intro c k
      rw [Finsupp.finsetSum_apply]
      have h1 : (∑ i : UF, ((c i).1 • d i.1) (w k)) =
          ∑ i : Fin N, if k ≤ i then (c ⟨i, 𝒢               _⟩).1 else 0 := by
        refine 𝓊              (fun i _ => i.1) (fun _ _ => 𝒢               _)
          (fun _ _ _ _ h => Subtype.ext h) (fun i _ => ⟨⟨i, 𝒢               _⟩, 𝒢               _, rfl⟩)
          (fun i _ => ?_)
        simp [d]
      rw [h1, 𝓶                ]
    have hc₀_mem : ∑ i : UF, (c₀ i).1 • d i.1 = e' := by
      ext j
      rw [← w.apply_symm_apply j, hsum_c_at c₀ (w.symm j)]
      have htele : ∀ m : ℕ, ∀ k : Fin N, N - 1 - k.1 = m →
          ∑ i ∈ 𝒞.filter           (fun i : Fin N => k ≤ i), c₀Val i = e' (w k) := by
        intro m
        induction m with
        | zero =>
          intro k hk
          have hsing : 𝒞.filter           (fun i : Fin N => k ≤ i) = {k} := by
            ext i; simp only [𝒜                , 𝒢              , true_and, 𝓇                   ]
            constructor
            · intro hle; have := i.2; have := k.2; exact Fin.ext (by have : k.1 ≤ i.1 := hle; omega)
            · rintro rfl; exact le_rfl
          rw [hsing, 𝔙                   ]
          dsimp [c₀Val]
          have hnot : ¬ k.1 + 1 < N := by have := k.2; omega
          rw [dif_neg hnot]
        | succ m ih =>
          intro k hk
          have hk1 : k.1 + 1 < N := by omega
          let k' : Fin N := ⟨k.1 + 1, hk1⟩
          have hsplit : 𝒞.filter           (fun i : Fin N => k ≤ i) =
              insert k (𝒞.filter           (fun i : Fin N => k' ≤ i)) := by
            ext i
            simp only [𝒜                , 𝒢              , true_and, 𝓪                ]
            constructor
            · intro hle
              by_cases hik : i = k
              · exact Or.inl hik
              · right; show k.1 + 1 ≤ i.1
                have : k.1 ≤ i.1 := hle
                have : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
                omega
            · rintro (rfl | hle)
              · exact le_rfl
              · exact le_trans (Fin.mk_le_mk.mpr (by omega)) hle
          have hnotmem : k ∉ 𝒞.filter           (fun i : Fin N => k' ≤ i) := by
            simp only [𝒜                , 𝒢              , true_and]
            intro hle; have : k.1 + 1 ≤ k.1 := hle; omega
          rw [hsplit, 𝔡                 hnotmem, ih k' (by dsimp [k']; omega)]
          dsimp [c₀Val]
          rw [dif_pos hk1]
          have hle : e' (w k') ≤ e' (w k) := he'_anti (Fin.mk_le_mk.mpr (by omega))
          exact 𝓴                  hle
      exact htele (N - 1 - (w.symm j).1) (w.symm j) rfl
    have hsing : (𝒞.filter           fun c : UF → Fin (B + 1) =>
        ∑ i : UF, (c i).1 • d i.1 = e') = {c₀} := by
      ext c
      simp only [𝒜                , 𝒢              , true_and, 𝓇                   ]
      constructor
      · intro hc
        funext ⟨k, _⟩
        ext
        change (c ⟨k, 𝒢               _⟩).1 = c₀Val k
        have hk_sum := congrArg (fun f : Fin N →₀ ℕ => f (w k)) hc
        rw [hsum_c_at c k] at hk_sum
        dsimp [c₀Val]
        by_cases hk1 : k.1 + 1 < N
        · rw [dif_pos hk1]
          let k' : Fin N := ⟨k.1 + 1, hk1⟩
          have hk'_sum := congrArg (fun f : Fin N →₀ ℕ => f (w k')) hc
          rw [hsum_c_at c k'] at hk'_sum
          have hsplit : 𝒞.filter           (fun i : Fin N => k ≤ i) =
              insert k (𝒞.filter           (fun i : Fin N => k' ≤ i)) := by
            ext i
            simp only [𝒜                , 𝒢              , true_and, 𝓪                ]
            constructor
            · intro hle
              by_cases hik : i = k
              · exact Or.inl hik
              · right; show k.1 + 1 ≤ i.1
                have : k.1 ≤ i.1 := hle
                have : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
                omega
            · rintro (rfl | hle)
              · exact le_rfl
              · exact le_trans (Fin.mk_le_mk.mpr (by omega)) hle
          have hnotmem : k ∉ 𝒞.filter           (fun i : Fin N => k' ≤ i) := by
            simp only [𝒜                , 𝒢              , true_and]
            intro hle; have : k.1 + 1 ≤ k.1 := hle; omega
          rw [hsplit, 𝔡                 hnotmem, hk'_sum] at hk_sum
          have hle : e' (w k') ≤ e' (w k) := he'_anti (Fin.mk_le_mk.mpr (by omega))
          dsimp [k'] at hk_sum hle
          omega
        · rw [dif_neg hk1]
          have hsingk : 𝒞.filter           (fun i : Fin N => k ≤ i) = {k} := by
            ext i; simp only [𝒜                , 𝒢              , true_and, 𝓇                   ]
            constructor
            · intro hle; have := i.2; have := k.2; exact Fin.ext (by have : k.1 ≤ i.1 := hle; omega)
            · rintro rfl; exact le_rfl
          rw [hsingk, 𝔙                   ] at hk_sum
          exact hk_sum
      · rintro rfl; exact hc₀_mem
    rw [hsing, 𝓼                    ]; norm_num
  · rw [if_neg hanti]
    split_ifs with hle_delta
    · rw [one_mul]
      let e' := e - q27 (q6 N ∘ w.symm)
      let B := Finsupp.degree e'
      rw [q85 𝒞           d hd_ne e' B le_rfl]
      -- If any `c` had `∑ c • d = e'`, then `e' ∘ w` would be antitone, so `e ∘ w = e' ∘ w + q6 N` would be strictly antitone!
      let UF : Finset (Fin N) := 𝒞          
      have hempty : (𝒞.filter           fun c : UF → Fin (B + 1) =>
          ∑ i : UF, (c i).1 • d i.1 = e') = ∅ := by
        rw [𝔁                                ]
        intro c hc
        have hsum_c : ∑ i : UF, (c i).1 • d i.1 = e' :=
          (𝒜.mp                 hc).2
        apply hanti
        intro a b hab
        have ha_eq : e (w a) = e' (w a) + q6 N a := by
          have h1 := hle_delta (w a); simp only [q28, 𝒻                  , Equiv.symm_apply_apply] at h1
          simp [e', 𝓴                  h1]
        have hb_eq : e (w b) = e' (w b) + q6 N b := by
          have h1 := hle_delta (w b); simp only [q28, 𝒻                  , Equiv.symm_apply_apply] at h1
          simp [e', 𝓴                  h1]
        have he'_le : e' (w b) ≤ e' (w a) := by
          rw [← hsum_c, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
          refine 𝓵                 fun i _ => ?_
          simp only [d, Finsupp.smul_apply, q28, Equiv.symm_apply_apply, smul_eq_mul]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ((le_of_lt hab).trans h1)
          · exact 𝓂           _
          · exact le_rfl
        have hda : q6 N b < q6 N a := by
          dsimp [q6]; have := a.2; have := b.2; have : a.1 < b.1 := hab; omega
        change e (w b) < e (w a)
        omega
      rw [hempty, 𝔄                ]; norm_num
    · rfl

/-- The sum of all alternants `∑_{ℓ(μ) ≤ N} a_{μ + δ_N}` in `MvPowerSeries (Fin N) ℚ`. -/
noncomputable def q91 (N : ℕ) : MvPowerSeries (Fin N) ℚ :=
  ∑ w : Equiv.Perm (Fin N), (Equiv.Perm.sign w : ℚ) • q89 N w

/-- Embedding `MvPolynomial (Fin N) ℤ →+* MvPowerSeries (Fin N) ℚ`. -/
noncomputable def q92 (N : ℕ) : MvPolynomial (Fin N) ℤ →+* MvPowerSeries (Fin N) ℚ :=
  (MvPowerSeries.map (𝔭               ℚ)).comp MvPolynomial.coeToMvPowerSeries.ringHom

lemma q93 (N : ℕ) (P : MvPolynomial (Fin N) ℤ) (e : Fin N →₀ ℕ) :
    MvPowerSeries.coeff e (q92 N P) = ((𝒥                  e P : ℤ) : ℚ) := by
  simp [q92, MvPowerSeries.coeff_map, 𝕌                     ]

lemma q94 (N : ℕ) (i : Fin N) :
    q92 N (𝒦              i) = MvPowerSeries.X i := by
  ext e
  rw [q93, 𝓐                   , MvPowerSeries.coeff_X]
  by_cases h : e = Finsupp.single i 1
  · subst h; simp
  · simp [h, Ne.symm h]

lemma q95 {N : ℕ} (α : Fin N → ℕ) :
    (∏ i : Fin N, (MvPowerSeries.X i : MvPowerSeries (Fin N) ℚ) ^ α i) =
      MvPowerSeries.monomial (q27 α) 1 := by
  have h1 := congrArg (q92 N) (q29 α)
  rw [map_prod] at h1
  simp_rw [map_pow, q94] at h1
  rw [h1]
  ext e
  rw [q93, 𝒶                          , MvPowerSeries.coeff_monomial]
  by_cases h : e = q27 α
  · subst h; simp
  · simp [h, Ne.symm h]

lemma q96 (N : ℕ) :
    q91 N = q92 N (vandermonde N) * q86 N := by
  let F := FractionRing (MvPowerSeries (Fin N) ℚ)
  let ι : MvPowerSeries (Fin N) ℚ →+* F := algebraMap (MvPowerSeries (Fin N) ℚ) F
  have hι_inj : 𝒲                  ι := IsFractionRing.injective _ _
  apply hι_inj
  let x : Fin N → F := fun i => ι (MvPowerSeries.X i)
  have hx_inj : 𝒲                  x := by
    intro i j hij
    have hX : (MvPowerSeries.X i : MvPowerSeries (Fin N) ℚ) = MvPowerSeries.X j := hι_inj hij
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) hX
    rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X] at hc
    by_contra hne
    have hne_s : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
      intro h; have := congrArg (fun f => f j) h
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at this
    rw [if_neg hne_s.symm] at hc
    simp at hc
  have hx0 : ∀ i : Fin N, x i ≠ 0 := by
    intro i h0
    have hX : (MvPowerSeries.X i : MvPowerSeries (Fin N) ℚ) = 0 := hι_inj (h0.trans (map_zero ι).symm)
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) hX
    simp [MvPowerSeries.coeff_X] at hc
  have hx1 : ∀ i : Fin N, x i ≠ -1 := by
    intro i h1
    have hX : (MvPowerSeries.X i : MvPowerSeries (Fin N) ℚ) = -1 := hι_inj (h1.trans (map_neg ι 1 ▸ map_one ι ▸ rfl))
    have hc := congrArg MvPowerSeries.constantCoeff hX
    simp [MvPowerSeries.constantCoeff_X] at hc
  have hprod1 : ∀ s : Finset (Fin N), s.Nonempty → ∏ i ∈ s, x i ≠ 1 := by
    intro s hs h1
    have hX : (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries (Fin N) ℚ)) = 1 :=
      hι_inj (by rw [map_prod, map_one]; exact h1)
    have hc := congrArg MvPowerSeries.constantCoeff hX
    rw [map_prod, map_one] at hc
    rcases hs with ⟨i, hi⟩
    have h0 : (∏ j ∈ s, MvPowerSeries.constantCoeff (MvPowerSeries.X j : MvPowerSeries (Fin N) ℚ)) = 0 :=
      𝓾                   hi (MvPowerSeries.constantCoeff_X i)
    rw [h0] at hc
    exact zero_ne_one hc
  have hgeom_inv : ∀ d : Fin N →₀ ℕ, d ≠ 0 →
      ι (q80 d) = (1 - ι (MvPowerSeries.monomial d 1))⁻¹ := by
    intro d hd
    have hmul : (1 - ι (MvPowerSeries.monomial d 1)) * ι (q80 d) = 1 := by
      rw [← map_one ι, ← map_sub, ← map_mul, q82 hd, map_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hrat := q79 N x hx_inj hx0 hx1 hprod1
  -- Identify `ι (q91 N)` with LHS of `hrat`!
  have hlhs : ι (q91 N) =
      ∑ w : Equiv.Perm (Fin N), (Equiv.Perm.sign w : F) *
        (∏ i : Fin N, x (w i) ^ (N - 1 - i.1)) /
        (∏ i : Fin N, (1 - ∏ j ∈ 𝒞.filter           (fun j : Fin N => j ≤ i), x (w j))) := by
    unfold q91
    rw [map_sum]
    refine 𝒩                rfl fun w _ => ?_
    have hsmul : ι ((Equiv.Perm.sign w : ℚ) • q89 N w) =
        (Equiv.Perm.sign w : F) * ι (q89 N w) := by
      rcases 𝓥                   (Equiv.Perm.sign w) with h | h
      · simp [h]
      · simp [h]; ring
    rw [hsmul, mul_div_assoc]
    congr 1
    unfold q89
    rw [map_mul, map_prod, div_eq_mul_inv, ← 𝓘                      ]
    congr 1
    · have hnum : (MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) (1 : ℚ)) =
          ∏ i : Fin N, (MvPowerSeries.X (w i) : MvPowerSeries (Fin N) ℚ) ^ (N - 1 - i.1) := by
        rw [← q95 (q6 N ∘ w.symm)]
        exact (Equiv.prod_comp w (fun j => (MvPowerSeries.X j : MvPowerSeries (Fin N) ℚ) ^ q6 N (w.symm j))).symm.trans
          (𝒯                 rfl fun i _ => by simp [q6])
      rw [hnum, map_prod]
      refine 𝒯                 rfl fun i _ => by rw [map_pow]
    · refine 𝒯                 rfl fun i _ => ?_
      let d_i : Fin N →₀ ℕ := q27 (fun j : Fin N => if w.symm j ≤ i then 1 else 0)
      have hdi_ne : d_i ≠ 0 := by
        intro h0
        have := congrArg (fun f : Fin N →₀ ℕ => f (w i)) h0
        simp [d_i] at this
      rw [hgeom_inv d_i hdi_ne]
      congr 2
      have hprod_d : MvPowerSeries.monomial d_i (1 : ℚ) =
          ∏ j ∈ 𝒞.filter           (fun j : Fin N => j ≤ i), (MvPowerSeries.X (w j) : MvPowerSeries (Fin N) ℚ) := by
        rw [← q95 (fun j : Fin N => if w.symm j ≤ i then 1 else 0)]
        have h1 : (∏ j : Fin N, (MvPowerSeries.X j : MvPowerSeries (Fin N) ℚ) ^ (if w.symm j ≤ i then 1 else 0)) =
            ∏ j : Fin N, (MvPowerSeries.X (w j) : MvPowerSeries (Fin N) ℚ) ^ (if j ≤ i then 1 else 0) := by
          exact (Equiv.prod_comp w (fun j => (MvPowerSeries.X j : MvPowerSeries (Fin N) ℚ) ^ (if w.symm j ≤ i then 1 else 0))).symm.trans
            (𝒯                 rfl fun j _ => by simp)
        rw [h1, ← 𝕵                                      𝒞           (fun j : Fin N => j ≤ i)]
        have htrue : (∏ j ∈ 𝒞.filter           (fun j : Fin N => j ≤ i),
            (MvPowerSeries.X (w j) : MvPowerSeries (Fin N) ℚ) ^ (if j ≤ i then 1 else 0)) =
            ∏ j ∈ 𝒞.filter           (fun j : Fin N => j ≤ i), MvPowerSeries.X (w j) :=
          𝒯                 rfl fun j hj => by rw [if_pos (𝒜.mp                 hj).2, pow_one]
        have hfalse : (∏ j ∈ 𝒞.filter           (fun j : Fin N => ¬ j ≤ i),
            (MvPowerSeries.X (w j) : MvPowerSeries (Fin N) ℚ) ^ (if j ≤ i then 1 else 0)) = 1 :=
          𝕶                  fun j hj => by rw [if_neg (𝒜.mp                 hj).2, pow_zero]
        rw [htrue, hfalse, mul_one]
      rw [hprod_d, map_prod]
  -- Identify `ι (q92 N (vandermonde N) * q86 N)` with RHS of `hrat`!
  have hrhs : ι (q92 N (vandermonde N) * q86 N) =
      (∏ i : Fin N, ∏ j ∈ 𝒞.filter           (fun j : Fin N => i < j), (x i - x j)) /
        ((∏ i : Fin N, (1 - x i)) *
          ∏ i : Fin N, ∏ j ∈ 𝒞.filter           (fun j : Fin N => i < j), (1 - x i * x j)) := by
    rw [map_mul, div_eq_mul_inv]
    congr 1
    · unfold vandermonde
      rw [map_prod, map_prod]
      refine 𝒯                 rfl fun i _ => ?_
      rw [map_prod, map_prod]
      refine 𝒯                 rfl fun j _ => ?_
      rw [map_sub, map_sub, q94, q94]
    · unfold q86
      rw [map_mul, mul_inv, map_prod, ← 𝓘                      ]
      congr 1
      · refine 𝒯                 rfl fun i _ => ?_
        have hne : (Finsupp.single i 1 : Fin N →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
        rw [hgeom_inv _ hne]
        congr 2
      · rw [map_prod, ← 𝓘                      ]
        refine 𝒯                 rfl fun i _ => ?_
        rw [map_prod, ← 𝓘                      ]
        refine 𝒯                 rfl fun j _ => ?_
        have hne : (Finsupp.single i 1 + Finsupp.single j 1 : Fin N →₀ ℕ) ≠ 0 := by
          intro h0; have := congrArg (fun f : Fin N →₀ ℕ => f i) h0; simp at this
        rw [hgeom_inv _ hne]
        congr 2
        have hXX : MvPowerSeries.monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : ℚ) =
            MvPowerSeries.X i * MvPowerSeries.X j := by
          rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
        rw [hXX, map_mul]
  rw [hlhs, hrhs, hrat]

lemma q97 (N D : ℕ) (e : Fin N →₀ ℕ)
    (hdeg : Finsupp.degree e = D + ∑ i : Fin N, q6 N i) :
    MvPowerSeries.coeff e (q91 N) =
      ((∑ μ ∈ (diagramsOfCard D).filter (fun μ => μ.colLen 0 ≤ N),
        𝒥                  e (alternant N (q7 N μ)) : ℤ) : ℚ) := by
  classical
  unfold q91
  rw [map_sum]
  by_cases hinj : 𝒲                  e
  · rcases q36 hinj with ⟨σ, hσ⟩
    rcases q10 hσ with ⟨μ₀, ⟨hcol₀, hsh₀⟩, huniq⟩
    have hcard₀ : μ₀.card = D := by
      have h1 : Finsupp.degree e = ∑ i : Fin N, e (σ i) := by
        rw [Finsupp.degree_eq_sum]
        exact (Equiv.sum_comp σ (fun j => e j)).symm
      have h2 : (∑ i : Fin N, e (σ i)) = μ₀.card + ∑ i : Fin N, q6 N i := by
        rw [q5 hcol₀, ← 𝒸                     ]
        refine 𝒩                rfl fun i _ => (congrFun hsh₀ i).symm
      omega
    have hlhs : (∑ w : Equiv.Perm (Fin N), MvPowerSeries.coeff e ((Equiv.Perm.sign w : ℚ) • q89 N w)) =
        (Equiv.Perm.sign σ : ℚ) := by
      rw [𝒳                    σ]
      · have hσ' : StrictAnti (fun k => e (σ k)) := hσ
        rw [map_smul, q90, if_pos hσ', smul_eq_mul, mul_one]
      · intro w _ hw
        rw [map_smul, q90, if_neg]
        · rw [smul_eq_mul, mul_zero]
        · intro hanti
          have hmono : StrictMono (σ.symm * w) := fun a b hab => by
            have hlt : e (w b) < e (w a) := hanti hab
            have h1 : (e ∘ σ) (σ.symm (w b)) < (e ∘ σ) (σ.symm (w a)) := by simpa using hlt
            exact hσ.lt_iff_gt.mp h1
          have h1 : σ.symm * w = 1 := q31 hmono
          have hwσ : w = σ := by
            have hc : σ * σ.symm = 1 := mul_inv_cancel σ
            calc w = (σ * σ.symm) * w := by rw [hc, one_mul]
              _ = σ * (σ.symm * w) := mul_assoc _ _ _
              _ = σ := by rw [h1, mul_one]
          exact hw hwσ
      · intro h; exact absurd (𝒢               σ) h
    have hrhs : (∑ μ ∈ (diagramsOfCard D).filter (fun μ => μ.colLen 0 ≤ N),
        𝒥                  e (alternant N (q7 N μ))) = (Equiv.Perm.sign σ : ℤ) := by
      rw [𝒳                    μ₀]
      · rw [q32, 𝒳                    σ]
        · have heq : q27 (q7 N μ₀ ∘ σ.symm) = e := by
            ext j; rw [q28, 𝒻                  , hsh₀]; simp
          rw [if_pos heq]
        · intro τ _ hτ
          rw [if_neg]
          intro heq
          have hfun : q7 N μ₀ ∘ τ.symm = q7 N μ₀ ∘ σ.symm := by
            ext j
            have h1 := congrArg (fun g : Fin N →₀ ℕ => g j) heq
            have h2 := congrFun hsh₀ (σ.symm j)
            simp only [q28, 𝒻                  , Equiv.apply_symm_apply] at h1 h2 ⊢
            exact h1.trans h2.symm
          have hτσ : τ.symm = σ.symm := by
            ext i; exact congrArg Fin.val ((q8 N μ₀).injective (congrFun hfun i))
          exact hτ (inv_injective hτσ)
        · intro h; exact absurd (𝒢               σ) h
      · intro μ hμ hne
        have hcol := (𝒜.mp                 hμ).2
        rw [q32]
        refine 𝒱                  fun τ _ => ?_
        rw [if_neg]
        intro heq
        have hfun : ∀ k, q7 N μ (τ.symm k) = e k := fun k =>
          congrArg (fun g : Fin N →₀ ℕ => g k) heq
        have hfun2 : q7 N μ ∘ (τ.symm * σ) = q7 N μ₀ := by
          ext i
          change q7 N μ (τ.symm (σ i)) = q7 N μ₀ i
          rw [hfun (σ i)]
          exact (congrFun hsh₀ i).symm
        have hmono : StrictMono (τ.symm * σ) := fun a b hab => by
          have hlt : q7 N μ₀ b < q7 N μ₀ a := q8 N μ₀ hab
          rw [← hfun2] at hlt
          exact (q8 N μ).lt_iff_gt.mp hlt
        have h1 : τ.symm * σ = 1 := q31 hmono
        rw [h1] at hfun2
        exact hne (huniq μ ⟨hcol, by rw [← hsh₀]; exact hfun2⟩)
      · intro hnot
        exact absurd (𝒜.mpr                 ⟨q2.mpr hcard₀, hcol₀⟩) hnot
    rw [hlhs, hrhs]
  · have hlhs : (∑ w : Equiv.Perm (Fin N), MvPowerSeries.coeff e ((Equiv.Perm.sign w : ℚ) • q89 N w)) = 0 := by
      refine 𝒱                  fun w _ => ?_
      rw [map_smul, q90, if_neg, smul_eq_mul, mul_zero]
      intro hanti
      apply hinj
      intro a b hab
      have h1 : (e ∘ w) (w.symm a) = (e ∘ w) (w.symm b) := by simpa using hab
      exact w.symm.injective (hanti.injective h1)
    have hrhs : (∑ μ ∈ (diagramsOfCard D).filter (fun μ => μ.colLen 0 ≤ N),
        𝒥                  e (alternant N (q7 N μ))) = 0 := by
      refine 𝒱                  fun μ _ => ?_
      exact q35 (q19 N (q7 N μ)) hinj
    rw [hlhs, hrhs, 𝔮            ]

lemma q98 (N : ℕ) (e : Fin N →₀ ℕ)
    (hlt : Finsupp.degree e < ∑ i : Fin N, q6 N i) :
    MvPowerSeries.coeff e (q91 N) = 0 := by
  classical
  unfold q91
  rw [map_sum]
  refine 𝒱                  fun w _ => ?_
  rw [map_smul, q90, if_neg, smul_eq_mul, mul_zero]
  intro hanti
  have hge : ∀ k : Fin N, q6 N k ≤ e (w k) := by
    intro k
    by_cases hN : N = 0
    · subst hN; exact k.elim0
    · let last : Fin N := ⟨N - 1, by omega⟩
      have hgap := q9 hanti k last (Fin.mk_le_mk.mpr (by omega))
      dsimp [q6, last] at hgap ⊢
      omega
  have hsum : ∑ i : Fin N, q6 N i ≤ Finsupp.degree e := by
    rw [Finsupp.degree_eq_sum]
    rw [← Equiv.sum_comp w (fun j => e j)]
    exact 𝓵                 fun i _ => hge i
  omega

/-- Part 2: Exact alternating symmetric-matrix formula for `∑_μ c_{λμ}^ν`. -/
lemma q99 (lam nu : YoungDiagram) (N : ℕ)
    (hlam : lam.colLen 0 ≤ N) (hnu : nu.colLen 0 ≤ N) :
    ∑ mu ∈ diagramsOfCard (nu.card - lam.card), lrCoeff lam mu nu =
      ∑ w : Equiv.Perm (Fin N),
        (Equiv.Perm.sign w : ℤ) *
          (symNatMatCount N (fun i : Fin N =>
            ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
            ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ)) : ℤ) := by
  classical
  apply 𝔇                  (α := ℚ)
  rw [𝓜           , 𝓜           ]
  have hps := congrArg (fun S => MvPowerSeries.coeff (q27 (q7 N nu)) (q92 N (schurPoly N lam) * S))
    (q96 N)
  -- Evaluate RHS of `hps`
  have hrhs : MvPowerSeries.coeff (q27 (q7 N nu))
      (q92 N (schurPoly N lam) * (q92 N (vandermonde N) * q86 N)) =
      ∑ w : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign w : ℤ) *
          (symNatMatCount N (fun i : Fin N =>
            ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
            ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ)) : ℤ) : ℤ) : ℚ) := by
    rw [← mul_assoc, ← map_mul, q24 hlam, q11,
      map_sum, 𝓩             , map_sum]
    refine 𝒩                rfl fun w _ => ?_
    rw [q29 (α := fun i => q7 N lam (w i)), 𝓛                         ,
      smul_eq_mul, mul_one]
    have hmon : q92 N (𝓙                     (q27 (fun i => q7 N lam (w i))) (Equiv.Perm.sign w : ℤ)) =
        MvPowerSeries.monomial (q27 (fun i => q7 N lam (w i))) (Equiv.Perm.sign w : ℚ) := by
      ext f
      rw [q93, 𝒶                          , MvPowerSeries.coeff_monomial]
      by_cases h : f = q27 (fun i => q7 N lam (w i))
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hmon, MvPowerSeries.coeff_monomial_mul]
    by_cases hle : q27 (fun i => q7 N lam (w i)) ≤ q27 (q7 N nu)
    · rw [if_pos hle, q88]
      have hnonneg : ∀ i : Fin N, 0 ≤ ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
          ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ) := by
        intro i
        have hi : q7 N lam (w i) ≤ q7 N nu i := hle i
        dsimp [q7, q6] at hi
        omega
      have hfun_eq : (fun i : Fin N => (((q27 (q7 N nu) - q27 (fun j => q7 N lam (w j))) i : ℕ) : ℤ)) =
          (fun i : Fin N => ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
            ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ)) := by
        funext i
        have hi : q7 N lam (w i) ≤ q7 N nu i := hle i
        simp only [Finsupp.tsub_apply, q28]
        dsimp [q7, q6] at hi ⊢
        omega
      rw [hfun_eq]
      push_cast
      rfl
    · rw [if_neg hle]
      have hnotnonneg : ¬ ∀ i : Fin N, 0 ≤ ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
          ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ) := by
        intro hall
        apply hle
        intro i
        have := hall i
        simp only [q28, q7, q6]
        omega
      unfold symNatMatCount
      rw [if_neg hnotnonneg]
      simp
  -- Evaluate LHS of `hps`
  have hlhs : MvPowerSeries.coeff (q27 (q7 N nu))
      (q92 N (schurPoly N lam) * q91 N) =
      ∑ mu ∈ diagramsOfCard (nu.card - lam.card), (lrCoeff lam mu nu : ℚ) := by
    rw [MvPowerSeries.coeff_mul]
    have hdeg_nu : Finsupp.degree (q27 (q7 N nu)) = nu.card + ∑ i : Fin N, q6 N i := by
      rw [Finsupp.degree_eq_sum, q5 hnu, ← 𝒸                     ]
      rfl
    by_cases hcard : lam.card ≤ nu.card
    · -- Every nonzero term `(a, b)` in the antidiagonal has `deg a = lam.card` and `deg b = (nu.card - lam.card) + ∑ q6`!
      have hterm : ∀ ab ∈ 𝒰                                   (q27 (q7 N nu)),
          MvPowerSeries.coeff ab.1 (q92 N (schurPoly N lam)) * MvPowerSeries.coeff ab.2 (q91 N) =
          MvPowerSeries.coeff ab.1 (q92 N (schurPoly N lam)) *
            ((∑ mu ∈ (diagramsOfCard (nu.card - lam.card)).filter (fun mu => mu.colLen 0 ≤ N),
              𝒥                  ab.2 (alternant N (q7 N mu)) : ℤ) : ℚ) := by
        intro ab hab
        rw [q93]
        by_cases h0 : 𝒥                  ab.1 (schurPoly N lam) = 0
        · simp [h0]
        · congr 1
          have hdeg_a : Finsupp.degree ab.1 = lam.card := by
            rw [q39]; exact q43 N lam h0
          have hadd : ab.1 + ab.2 = q27 (q7 N nu) := 𝒪.mp                                       hab
          have hdeg_b : Finsupp.degree ab.2 = (nu.card - lam.card) + ∑ i : Fin N, q6 N i := by
            have hdadd : Finsupp.degree ab.1 + Finsupp.degree ab.2 = Finsupp.degree (q27 (q7 N nu)) := by
              rw [← map_add, hadd]
            omega
          exact q97 N (nu.card - lam.card) ab.2 hdeg_b
      rw [𝒩                rfl hterm]
      have hswap : (∑ ab ∈ 𝒰                                   (q27 (q7 N nu)),
          MvPowerSeries.coeff ab.1 (q92 N (schurPoly N lam)) *
            ((∑ mu ∈ (diagramsOfCard (nu.card - lam.card)).filter (fun mu => mu.colLen 0 ≤ N),
              𝒥                  ab.2 (alternant N (q7 N mu)) : ℤ) : ℚ)) =
          ∑ mu ∈ (diagramsOfCard (nu.card - lam.card)).filter (fun mu => mu.colLen 0 ≤ N),
            ((𝒥                  (q27 (q7 N nu))
              (schurPoly N lam * alternant N (q7 N mu)) : ℤ) : ℚ) := by
        simp_rw [𝓜           , 𝓍             ]
        rw [𝔊              ]
        refine 𝒩                rfl fun mu _ => ?_
        rw [𝓉                     , 𝓜           ]
        refine 𝒩                rfl fun ab _ => ?_
        rw [q93, 𝓳           ]
      rw [hswap]
      rw [← 𝓎                                    (diagramsOfCard (nu.card - lam.card))
        (fun mu => mu.colLen 0 ≤ N)]
      have hrest : (∑ mu ∈ (diagramsOfCard (nu.card - lam.card)).filter (fun mu => ¬ mu.colLen 0 ≤ N),
          (lrCoeff lam mu nu : ℚ)) = 0 := by
        refine 𝒱                  fun mu hmu => ?_
        have hgt : N < mu.colLen 0 := not_le.mp (𝒜.mp                 hmu).2
        have h0 : lrCoeff lam mu nu = 0 := by
          by_contra hne
          have := (q65 _ _ _ hne).2.2
          omega
        simp [h0]
      rw [hrest, add_zero]
      refine 𝒩                rfl fun mu hmu => ?_
      rw [q61 hlam (𝒜.mp                 hmu).2 hnu]
    · -- `nu.card < lam.card`: both sides are 0!
      have hlhs0 : (∑ ab ∈ 𝒰                                   (q27 (q7 N nu)),
          MvPowerSeries.coeff ab.1 (q92 N (schurPoly N lam)) * MvPowerSeries.coeff ab.2 (q91 N)) = 0 := by
        refine 𝒱                  fun ab hab => ?_
        rw [q93]
        by_cases h0 : 𝒥                  ab.1 (schurPoly N lam) = 0
        · simp [h0]
        · have hdeg_a : Finsupp.degree ab.1 = lam.card := by
            rw [q39]; exact q43 N lam h0
          have hadd : ab.1 + ab.2 = q27 (q7 N nu) := 𝒪.mp                                       hab
          have hdeg_b : Finsupp.degree ab.2 < ∑ i : Fin N, q6 N i := by
            have hdadd : Finsupp.degree ab.1 + Finsupp.degree ab.2 = Finsupp.degree (q27 (q7 N nu)) := by
              rw [← map_add, hadd]
            omega
          rw [q98 N ab.2 hdeg_b, mul_zero]
      have hrhs0 : (∑ mu ∈ diagramsOfCard (nu.card - lam.card), (lrCoeff lam mu nu : ℚ)) = 0 := by
        refine 𝒱                  fun mu _ => ?_
        have h0 : lrCoeff lam mu nu = 0 := by
          by_contra hne
          have := (q65 _ _ _ hne).1
          omega
        simp [h0]
      rw [hlhs0, hrhs0]
  rw [← hlhs, hps, hrhs]

/-! ### Section 5: Durfee square 1 (Hooks) — Part 4 -/

lemma q100 {μ : YoungDiagram} (h : durfeeSquare μ = 1) :
    1 ≤ μ.rowLen 0 ∧ 1 ≤ μ.colLen 0 ∧ ∀ i : ℕ, 1 ≤ i → i < μ.colLen 0 → μ.rowLen i = 1 := by
  have hmem00 : (0, 0) ∈ μ := by
    by_contra hnot
    have hempty : (μ.cells.filter fun c => c.1 = c.2) = ∅ := by
      rw [𝔁                                ]
      intro c hc
      rw [𝒜                , YoungDiagram.mem_cells] at hc
      exact hnot (μ.up_left_mem (𝓂           c.1) (𝓂           c.2) hc.1)
    unfold durfeeSquare at h
    rw [hempty, 𝔄                ] at h
    omega
  have hnot11 : (1, 1) ∉ μ := by
    intro h11
    have hsub : ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)) ⊆ μ.cells.filter (fun c => c.1 = c.2) := by
      intro c hc
      simp only [𝓪                , 𝓇                   ] at hc
      rcases hc with rfl | rfl <;> simp [hmem00, h11]
    have hcard := 𝓲                   hsub
    have hpair : ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)).card = 2 := by decide
    unfold durfeeSquare at h
    omega
  refine ⟨μ.mem_iff_lt_rowLen.mp hmem00, μ.mem_iff_lt_colLen.mp hmem00, fun i hi1 hi => ?_⟩
  have hpos : 0 < μ.rowLen i := μ.mem_iff_lt_rowLen.mp (μ.mem_iff_lt_colLen.mpr hi)
  have hle1 : μ.rowLen i ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hmem_i1 : (i, 1) ∈ μ := μ.mem_iff_lt_rowLen.mpr hgt
    exact hnot11 (μ.up_left_mem hi1 le_rfl hmem_i1)
  omega

/-- Complete homogeneous symmetric polynomial `h_k(x_0, ..., x_{s-1})`. -/
noncomputable def q101 (s k : ℕ) : MvPolynomial (Fin s) ℤ :=
  ∑ e ∈ 𝒞.filter           (fun e : Fin s → Fin (k + 1) => ∑ i : Fin s, (e i).1 = k),
    𝓙                     (q27 fun i => (e i).1) 1

lemma q102 (s k : ℕ) (f : Fin s →₀ ℕ) :
    𝒥                  f (q101 s k) = if Finsupp.degree f = k then 1 else 0 := by
  classical
  unfold q101
  rw [𝓔                     ]
  by_cases hdeg : Finsupp.degree f = k
  · rw [if_pos hdeg]
    have hle : ∀ i : Fin s, f i < k + 1 := fun i => by
      have h1 : f i ≤ Finsupp.degree f := by
        rw [Finsupp.degree_eq_sum]
        exact 𝒾                    (f := fun j => f j) (fun _ _ => 𝓂           _) (𝒢               i)
      omega
    let e₀ : Fin s → Fin (k + 1) := fun i => ⟨f i, hle i⟩
    have he₀_mem : e₀ ∈ 𝒞.filter           (fun e : Fin s → Fin (k + 1) => ∑ i : Fin s, (e i).1 = k) := by
      rw [𝒜                ]
      refine ⟨𝒢               _, ?_⟩
      simpa [e₀, ← Finsupp.degree_eq_sum] using hdeg
    rw [𝒳                    e₀]
    · rw [𝒶                          , if_pos]
      ext i; rfl
    · intro e _ hne
      rw [𝒶                          , if_neg]
      intro heq
      apply hne
      funext i
      ext
      exact congrArg (fun g : Fin s →₀ ℕ => g i) heq
    · intro hnot; exact absurd he₀_mem hnot
  · rw [if_neg hdeg]
    refine 𝒱                  fun e he => ?_
    rw [𝒶                          , if_neg]
    intro heq
    have hsum : ∑ i : Fin s, (e i).1 = k := (𝒜.mp                 he).2
    apply hdeg
    rw [← heq, Finsupp.degree_eq_sum]
    exact hsum

lemma q103 (s k : ℕ) :
    (q101 s k).IsHomogeneous k := by
  intro f hf
  rw [q102] at hf
  split_ifs at hf with hdeg
  · rw [← q39]; exact hdeg
  · exact absurd rfl hf

lemma q104 (s : ℕ) : q101 s 0 = 1 := by
  ext f
  rw [q102, 𝕄                     ]
  by_cases hf : f = 0
  · subst hf; simp [Finsupp.degree_eq_sum]
  · have hpos : 0 < Finsupp.degree f := q83 hf
    rw [if_neg (by omega), if_neg (Ne.symm hf)]

lemma q105 (s : ℕ) : q101 s 1 = ∑ j : Fin s, 𝒦              j := by
  ext f
  rw [q102, 𝓔                     ]
  by_cases hdeg : Finsupp.degree f = 1
  · rw [if_pos hdeg]
    have hex : ∃ j : Fin s, f = Finsupp.single j 1 := by
      have hne : f ≠ 0 := by
        intro h0; subst h0; simp [Finsupp.degree_eq_sum] at hdeg
      have hpos_ex : ∃ j : Fin s, 0 < f j := by
        by_contra hall; push Not at hall
        apply hne; ext j; exact 𝓬                      (hall j)
      rcases hpos_ex with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [Finsupp.degree_eq_sum, ← 𝓰                    _ _ (𝒢               j)] at hdeg
      have hfj : f j = 1 := by omega
      have hrest : ∑ k ∈ 𝒞.erase           j, f k = 0 := by omega
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [hfj]
      · simp only [Finsupp.single_eq_of_ne hkj]
        exact 𝓬                      ((𝒾                    (f := fun i => f i)
          (fun _ _ => 𝓂           _) (𝒷.mpr                ⟨hkj, 𝒢               k⟩)).trans_eq hrest)
    rcases hex with ⟨j, rfl⟩
    rw [𝒳                    j]
    · simp [𝓐                   ]
    · intro k _ hkj
      rw [𝓐                   , if_neg]
      intro h; have := congrArg (fun g : Fin s →₀ ℕ => g k) h
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hkj] at this
    · intro h; exact absurd (𝒢               j) h
  · rw [if_neg hdeg]
    symm
    refine 𝒱                  fun j _ => ?_
    rw [𝓐                   , if_neg]
    intro h
    apply hdeg
    rw [← h, Finsupp.degree_eq_sum]
    simp [Finsupp.single_apply]

/-- Lagrange interpolation identity for `h_k * Δ = a_{(k+m, m-1, ..., 0)}`:
`∑_k x_k^m / ((1 - x_k) ∏_{j ≠ k} (x_k - x_j)) = 1 / ∏_j (1 - x_j)`. -/
lemma q106 {F : Type*} [Field F] {m : ℕ} (x : Fin (m + 1) → F)
    (hinj : 𝒲                  x) (hx1 : ∀ i, x i ≠ 1) :
    ∑ k : Fin (m + 1), x k ^ m / ((1 - x k) * ∏ j ∈ 𝒞.erase           k, (x k - x j)) =
      (∏ j : Fin (m + 1), (1 - x j))⁻¹ := by
  classical
  let ι := Option (Fin (m + 1))
  let v : ι → F
    | none => 1
    | some i => x i
  have hv_inj : 𝒲                  v := by
    rintro (a | a) (b | b) h
    · rfl
    · exfalso; exact hx1 b h.symm
    · exfalso; exact hx1 a h
    · exact congrArg some (hinj h)
  let P : Polynomial F := 𝓦            ^ m
  have hcard : (𝒞           : Finset ι).card = m + 2 := by
    simp [ι, 𝔘                  , 𝓢               ]
  have hP_deg : P.degree ≤ (m : ℕ) := by
    rw [show P = 𝓦            ^ m from rfl, 𝕜                      ]
  have hP_lt : P.degree < (𝒞           : Finset ι).card := by
    rw [hcard]; exact lt_of_le_of_lt hP_deg (by norm_cast; omega)
  have hinterp := Lagrange.eq_interpolate (s := 𝒞          ) (v := v) hv_inj.injOn hP_lt
  have hcoeff0 : P.coeff (m + 1) = 0 :=
    𝓺                                     (lt_of_le_of_lt hP_deg (by norm_cast; omega))
  have hsum0 : ∑ r : ι, P.eval (v r) * (∏ s ∈ 𝒞.erase           r, (v r - v s))⁻¹ = 0 := by
    have h1 := congrArg (fun q : Polynomial F => q.coeff (m + 1)) hinterp
    rw [hcoeff0, Lagrange.interpolate_apply, 𝔉                         ] at h1
    symm
    convert h1 using 2 with r
    rw [𝔎                     ]
    congr 1
    have hnd : (Lagrange.basis 𝒞           v r).natDegree = m + 1 := by
      rw [Lagrange.natDegree_basis hv_inj.injOn (𝒢               r), hcard]; rfl
    have hlead : (Lagrange.basis 𝒞           v r).coeff (m + 1) =
        (∏ s ∈ 𝒞.erase           r, (v r - v s))⁻¹ := by
      calc (Lagrange.basis 𝒞           v r).coeff (m + 1)
          = (Lagrange.basis 𝒞           v r).coeff (Lagrange.basis 𝒞           v r).natDegree := by
              congr 1; exact hnd.symm
        _ = (Lagrange.basis 𝒞           v r).leadingCoeff := rfl
        _ = (∏ s ∈ 𝒞.erase           r, (v r - v s))⁻¹ :=
              Lagrange.leadingCoeff_basis hv_inj.injOn (𝒢               r)
    exact hlead.symm
  rw [𝓿                 ] at hsum0
  have hnone : P.eval (v none) * (∏ s ∈ 𝒞.erase           (none : ι), (v none - v s))⁻¹ =
      (∏ j : Fin (m + 1), (1 - x j))⁻¹ := by
    rw [show v none = 1 from rfl, show P.eval 1 = 1 from by simp [P], one_mul]
    congr 1
    have herase : 𝒞.erase           (none : ι) = 𝒞.image           (some : Fin (m + 1) → ι) := by
      ext r; cases r <;> simp
    rw [herase, 𝓡                 (fun _ _ _ _ h => 𝓻                     _ h)]
  have hsome : ∀ k : Fin (m + 1),
      P.eval (v (some k)) * (∏ s ∈ 𝒞.erase           (some k : ι), (v (some k) - v s))⁻¹ =
        -(x k ^ m / ((1 - x k) * ∏ j ∈ 𝒞.erase           k, (x k - x j))) := by
    intro k
    rw [show v (some k) = x k from rfl, show P.eval (x k) = x k ^ m from by simp [P]]
    have hden : (∏ s ∈ 𝒞.erase           (some k : ι), (x k - v s)) =
        -(1 - x k) * ∏ j ∈ 𝒞.erase           k, (x k - x j) := by
      have hmem : (none : ι) ∈ 𝒞.erase           (some k : ι) := by simp
      rw [← 𝓋                     _ _ hmem]
      have h0 : x k - v none = -(1 - x k) := by dsimp [v]; ring
      rw [h0]
      congr 1
      have herase : (𝒞.erase           (some k : ι)).erase none =
          (𝒞.erase           k).image (some : Fin (m + 1) → ι) := by
        ext r; cases r <;> simp
      rw [herase, 𝓡                 (fun _ _ _ _ h => 𝓻                     _ h)]
    rw [hden, div_eq_mul_inv, neg_mul, inv_neg, mul_neg]
  rw [hnone] at hsum0
  have hsum_k : (∑ k : Fin (m + 1), P.eval (v (some k)) *
      (∏ s ∈ 𝒞.erase           (some k : ι), (v (some k) - v s))⁻¹) =
      -(∑ k : Fin (m + 1), x k ^ m / ((1 - x k) * ∏ j ∈ 𝒞.erase           k, (x k - x j))) := by
    rw [← 𝕮                     ]
    exact 𝒩                rfl fun k _ => hsome k
  rw [hsum_k] at hsum0
  linear_combination -hsum0

/-- Extend a permutation of `Fin m` to `Fin (m + 1)` by fixing `0`. -/
def q107 {m : ℕ} : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) where
  toFun τ :=
    { toFun := Fin.cases 0 (fun i => (τ i).succ)
      invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
      left_inv := fun x => by refine Fin.cases ?_ (fun i => ?_) x <;> simp
      right_inv := fun x => by refine Fin.cases ?_ (fun i => ?_) x <;> simp }
  map_one' := by ext x; refine Fin.cases ?_ (fun i => ?_) x <;> simp
  map_mul' τ₁ τ₂ := by ext x; refine Fin.cases ?_ (fun i => ?_) x <;> simp

lemma q108 {m : ℕ} (τ : Equiv.Perm (Fin m)) : q107 τ 0 = 0 := by
  simp [q107]

lemma q109 {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    q107 τ i.succ = (τ i).succ := by
  simp [q107]

lemma q110 {m : ℕ} : 𝒲                  (q107 (m := m)) := by
  intro τ₁ τ₂ h
  ext i
  have hi := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ i.succ) h
  have hi' : τ₁ i = τ₂ i := by simpa [q109] using hi
  exact congrArg Fin.val hi'

lemma q111 {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (q107 τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ x y hxy ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    have hswap : q107 (Equiv.swap x y) = Equiv.swap x.succ y.succ := by
      ext z
      refine Fin.cases ?_ (fun i => ?_) z
      · rw [q108, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
      · rw [q109]
        by_cases hix : i = x
        · subst hix; simp
        · by_cases hiy : i = y
          · subst hiy; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hix hiy,
              Equiv.swap_apply_of_ne_of_ne (fun h => hix (Fin.succ_injective _ h))
                (fun h => hiy (Fin.succ_injective _ h))]
    rw [hswap, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (fun h => hxy (Fin.succ_injective _ h))]

/-- Cyclic permutation sending `0 ↦ k` and `i.succ ↦ k.succAbove i`. -/
noncomputable def q112 {m : ℕ} (k : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases k (fun i => k.succAbove i))
    (𝓮.mp                              fun a b hab => by
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (Fin.succAbove_ne k j)
      | succ i =>
        induction b using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (Fin.succAbove_ne k i)
        | succ j =>
          simp only [Fin.cases_succ] at hab
          exact congrArg Fin.succ (Fin.succAbove_right_injective hab))

lemma q113 {m : ℕ} (k : Fin (m + 1)) : q112 k 0 = k := by
  simp [q112]

lemma q114 {m : ℕ} (k : Fin (m + 1)) (i : Fin m) :
    q112 k i.succ = k.succAbove i := by
  simp [q112]

lemma q115 {m : ℕ} (k : Fin (m + 1)) :
    (Equiv.Perm.sign (q112 k) : ℤ) = (-1 : ℤ) ^ k.1 := by
  induction k using Fin.induction with
  | zero =>
    have h1 : q112 (0 : Fin (m + 1)) = 1 := by
      ext x
      refine Fin.cases ?_ (fun i => ?_) x
      · simp [q112]
      · simp [q112]
    rw [h1, map_one]
    simp
  | succ i ih =>
    have hstep : q112 i.succ =
        Equiv.swap i.castSucc i.succ * q112 i.castSucc := by
      ext x
      refine Fin.cases ?_ (fun j => ?_) x
      · rw [Equiv.Perm.mul_apply, q113, q113,
          Equiv.swap_apply_left]
      · rw [Equiv.Perm.mul_apply, q114, q114]
        by_cases hji : j < i
        · have h1 : i.succ.succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hji) (Fin.castSucc_lt_succ (i := i)))
          have h2 : i.castSucc.succAbove j = j.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hji)
          rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
          · intro h; have := Fin.castSucc_injective _ h; omega
          · intro h; have : j.1 = i.1 + 1 := congrArg Fin.val h; omega
        · by_cases hjeq : j = i
          · subst hjeq
            have h1 : j.succ.succAbove j = j.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := j))
            have h2 : j.castSucc.succAbove j = j.succ :=
              Fin.succAbove_of_le_castSucc _ _ le_rfl
            rw [h1, h2, Equiv.swap_apply_right]
          · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hji) (Ne.symm hjeq)
            have h1 : i.succ.succAbove j = j.succ :=
              Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
            have h2 : i.castSucc.succAbove j = j.succ :=
              Fin.succAbove_of_le_castSucc _ _ (le_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hgt))
            rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
            · intro h; have : j.1 + 1 = i.1 := congrArg Fin.val h; omega
            · intro h; have : j.1 + 1 = i.1 + 1 := congrArg Fin.val h; omega
    have hne : i.castSucc ≠ i.succ := ne_of_lt (Fin.castSucc_lt_succ (i := i))
    rw [hstep, map_mul, Equiv.Perm.sign_swap hne]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, ih]
    change (-1 : ℤ) * (-1 : ℤ) ^ i.1 = (-1 : ℤ) ^ (i.1 + 1)
    rw [pow_succ, mul_comm]

lemma q116 (s : ℕ) (e : Fin s →₀ ℕ) :
    MvPowerSeries.coeff e (∏ i : Fin s, q80 (Finsupp.single i 1)) = 1 := by
  classical
  let d : Fin s → (Fin s →₀ ℕ) := fun i => Finsupp.single i 1
  have hd : ∀ i ∈ (𝒞           : Finset (Fin s)), d i ≠ 0 := fun i _ =>
    Finsupp.single_ne_zero.mpr one_ne_zero
  let B := Finsupp.degree e
  rw [q85 𝒞           d hd e B le_rfl]
  let U : Finset (Fin s) := 𝒞          
  have hle : ∀ i : Fin s, e i < B + 1 := fun i => by
    have h1 : e i ≤ B := by
      dsimp [B]; rw [Finsupp.degree_eq_sum]
      exact 𝒾                    (f := fun j => e j) (fun _ _ => 𝓂           _) (𝒢               i)
    omega
  let c₀ : U → Fin (B + 1) := fun i => ⟨e i.1, hle i.1⟩
  have hsing : (𝒞.filter           fun c : U → Fin (B + 1) =>
      ∑ i : U, (c i).1 • d i.1 = e) = {c₀} := by
    ext c
    simp only [𝒜                , 𝒢              , true_and, 𝓇                   ]
    constructor
    · intro hc
      funext ⟨i, _⟩
      ext
      have hi := congrArg (fun g : Fin s →₀ ℕ => g i) hc
      rw [Finsupp.finsetSum_apply] at hi
      have hsum_i : (∑ j : U, ((c j).1 • d j.1) i) = (c ⟨i, 𝒢               _⟩).1 := by
        rw [𝒳                    ⟨i, 𝒢               _⟩]
        · simp [d]
        · intro j _ hji
          have hne : j.1 ≠ i := fun h => hji (Subtype.ext h)
          simp [d, Finsupp.single_eq_of_ne hne.symm]
        · intro h; exact absurd (𝒢               _) h
      rw [hsum_i] at hi
      exact hi
    · rintro rfl
      ext i
      rw [Finsupp.finsetSum_apply, 𝒳                    ⟨i, 𝒢               _⟩]
      · simp [c₀, d]
      · intro j _ hji
        have hne : j.1 ≠ i := fun h => hji (Subtype.ext h)
        simp [d, Finsupp.single_eq_of_ne hne.symm]
      · intro h; exact absurd (𝒢               _) h
  rw [hsing, 𝓼                    ]; norm_num

/-- Fundamental Pieri identity: `h_k * Δ_{m+1} = a_{(k+m, m-1, ..., 0)}`. -/
lemma q117 (m k : ℕ) :
    q101 (m + 1) k * vandermonde (m + 1) =
      alternant (m + 1) (fun i => (if i.1 = 0 then k else 0) + q6 (m + 1) i) := by
  classical
  -- Step 1: prove the generating-series identity in `MvPowerSeries (Fin (m + 1)) ℚ`:
  -- `(∏ j, (1 - X_j)⁻¹) * Δ_{m+1} = ∑ w : Perm (Fin (m + 1)), sign w * (1 - X_{w 0})⁻¹ * X^{w(δ_{m+1})}`
  let N := m + 1
  have hgen : (∏ j : Fin N, q80 (Finsupp.single j 1)) * q92 N (vandermonde N) =
      ∑ w : Equiv.Perm (Fin N), (Equiv.Perm.sign w : ℚ) •
        (q80 (Finsupp.single (w 0) 1) *
          MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) 1) := by
    let F := FractionRing (MvPowerSeries (Fin N) ℚ)
    let ι : MvPowerSeries (Fin N) ℚ →+* F := algebraMap (MvPowerSeries (Fin N) ℚ) F
    have hι_inj : 𝒲                  ι := IsFractionRing.injective _ _
    apply hι_inj
    let x : Fin N → F := fun i => ι (MvPowerSeries.X i)
    have hx_inj : 𝒲                  x := by
      intro i j hij
      have hX : (MvPowerSeries.X i : MvPowerSeries (Fin N) ℚ) = MvPowerSeries.X j := hι_inj hij
      have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) hX
      rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X] at hc
      by_contra hne
      have hne_s : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
        intro h; have := congrArg (fun f => f j) h
        simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at this
      rw [if_neg hne_s.symm] at hc; simp at hc
    have hx1 : ∀ i : Fin N, x i ≠ 1 := by
      intro i h1
      have hX : (MvPowerSeries.X i : MvPowerSeries (Fin N) ℚ) = 1 := hι_inj (h1.trans (map_one ι).symm)
      have hc := congrArg MvPowerSeries.constantCoeff hX
      simp [MvPowerSeries.constantCoeff_X] at hc
    have hgeom_inv : ∀ i : Fin N, ι (q80 (Finsupp.single i 1)) = (1 - x i)⁻¹ := by
      intro i
      have hne : (Finsupp.single i 1 : Fin N →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have hmul : (1 - x i) * ι (q80 (Finsupp.single i 1)) = 1 := by
        have hX : MvPowerSeries.monomial (Finsupp.single i 1) (1 : ℚ) = MvPowerSeries.X i := rfl
        dsimp only [x]
        rw [← hX, ← map_one ι, ← map_sub, ← map_mul, q82 hne, map_one]
      exact eq_inv_of_mul_eq_one_right hmul
    -- Compute Vandermonde image in `F`
    have hvand_F : ι (q92 N (vandermonde N)) =
        ∏ i : Fin N, ∏ j ∈ 𝒞.filter           (fun j : Fin N => i < j), (x i - x j) := by
      unfold vandermonde
      rw [map_prod, map_prod]
      refine 𝒯                 rfl fun i _ => ?_
      rw [map_prod, map_prod]
      refine 𝒯                 rfl fun j _ => ?_
      rw [map_sub, map_sub, q94, q94]
    -- Also express `Δ_m(x ∘ r.succAbove)` as alternant sum over `Perm (Fin m)`!
    have hvand_m_alt : ∀ r : Fin N,
        (∏ i : Fin m, ∏ j ∈ 𝒞.filter           (fun j : Fin m => i < j),
            (x (r.succAbove i) - x (r.succAbove j))) =
          ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : F) *
            ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1) := by
      intro r
      let ev : MvPolynomial (Fin m) ℤ →+* F := MvPolynomial.eval₂Hom (𝔭               F) (x ∘ r.succAbove)
      have hev := congrArg ev (q13 m)
      have hlhs : ev (vandermonde m) =
          ∏ i : Fin m, ∏ j ∈ 𝒞.filter           (fun j : Fin m => i < j),
            (x (r.succAbove i) - x (r.succAbove j)) := by
        unfold vandermonde
        rw [map_prod]
        refine 𝒯                 rfl fun i _ => ?_
        rw [map_prod]
        refine 𝒯                 rfl fun j _ => ?_
        simp [ev]
      have hrhs : ev (alternant m (q6 m)) =
          ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : F) *
            ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1) := by
        unfold alternant
        rw [map_sum]
        refine 𝒩                rfl fun τ _ => ?_
        rw [map_zsmul, zsmul_eq_mul, map_prod]
        congr 1
        refine 𝒯                 rfl fun i _ => by simp [ev, q6]
      rw [← hlhs, ← hrhs, hev]
    -- Split `Δ_N(x)` for a given `r : Fin N`: `Δ_N(x) = (-1)^r * (∏_{j ≠ r} (x r - x j)) * Δ_m(x ∘ r.succAbove)`
    have hvand_split : ∀ r : Fin N,
        (∏ i : Fin N, ∏ j ∈ 𝒞.filter           (fun j : Fin N => i < j), (x i - x j)) =
          (-1 : F) ^ r.1 * (∏ j ∈ 𝒞.erase           r, (x r - x j)) *
            ∏ i : Fin m, ∏ j ∈ 𝒞.filter           (fun j : Fin m => i < j),
              (x (r.succAbove i) - x (r.succAbove j)) := by
      intro r
      -- Same pair partition as in `q79`!
      let P := (𝒞           : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
      have hP_eq : (∏ i : Fin N, ∏ j ∈ 𝒞.filter           (fun j : Fin N => i < j), (x i - x j)) =
          ∏ p ∈ P, (x p.1 - x p.2) := by
        rw [𝓌                 ]
        refine 𝒽               (fun q _ => (q.1, q.2))
          (fun q hq => by simp only [𝒿               , 𝒢              , 𝒜                , true_and] at hq; simp [P, hq])
          (fun q₁ _ q₂ _ h => by cases q₁; cases q₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
          (fun p hp => by simp only [P, 𝒜                , 𝒢              , true_and] at hp; exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩)
          (fun _ _ => rfl)
      rw [hP_eq]
      let P1 := P.filter (fun p => p.2 = r)
      let P2 := P.filter (fun p => p.1 = r)
      let P3 := P.filter (fun p => p.1 ≠ r ∧ p.2 ≠ r)
      have hP_part : P = P1 ∪ (P2 ∪ P3) := by
        ext ⟨a, b⟩
        simp only [P, P1, P2, P3, 𝓖               , 𝒜                , 𝒢              , true_and]
        constructor
        · intro hab
          by_cases hb : b = r
          · exact Or.inl ⟨hab, hb⟩
          · by_cases ha : a = r
            · exact Or.inr (Or.inl ⟨hab, ha⟩)
            · exact Or.inr (Or.inr ⟨hab, ha, hb⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj1 : Disjoint P1 (P2 ∪ P3) := by
        rw [𝓁                   ]; intro ⟨a, b⟩ h1 h23
        simp only [P, P1, P2, P3, 𝓖               , 𝒜                , 𝒢              , true_and] at h1 h23
        rcases h23 with ⟨_, rfl⟩ | ⟨_, _, hne⟩
        · exact (ne_of_lt h1.1) h1.2.symm
        · exact hne h1.2
      have hdisj2 : Disjoint P2 P3 := by
        rw [𝓁                   ]; intro ⟨a, b⟩ h2 h3
        simp only [P, P2, P3, 𝒜                , 𝒢              , true_and] at h2 h3
        exact h3.2.1 h2.2
      rw [hP_part, 𝓠                 hdisj1, 𝓠                 hdisj2, ← mul_assoc]
      congr 1
      · have h1 : (∏ p ∈ P1, (x p.1 - x p.2)) = ∏ j ∈ 𝒞.filter           (fun j : Fin N => j < r), (x j - x r) := by
          refine 𝒽               (fun p _ => p.1)
            (fun p hp => by simp only [P, P1, 𝒜                , 𝒢              , true_and] at hp ⊢; rw [← hp.2]; exact hp.1)
            (fun p₁ hp₁ p₂ hp₂ h => by simp only [P, P1, 𝒜                , 𝒢              , true_and] at hp₁ hp₂; exact Prod.ext h (hp₁.2.trans hp₂.2.symm))
            (fun j hj => by simp only [𝒜                , 𝒢              , true_and] at hj; exact ⟨(j, r), by simp [P, P1, hj], rfl⟩)
            (fun p hp => by simp only [P, P1, 𝒜                , 𝒢              , true_and] at hp; rw [hp.2])
        have h2 : (∏ p ∈ P2, (x p.1 - x p.2)) = ∏ j ∈ 𝒞.filter           (fun j : Fin N => r < j), (x r - x j) := by
          refine 𝒽               (fun p _ => p.2)
            (fun p hp => by simp only [P, P2, 𝒜                , 𝒢              , true_and] at hp ⊢; rw [← hp.2]; exact hp.1)
            (fun p₁ hp₁ p₂ hp₂ h => by simp only [P, P2, 𝒜                , 𝒢              , true_and] at hp₁ hp₂; exact Prod.ext (hp₁.2.trans hp₂.2.symm) h)
            (fun j hj => by simp only [𝒜                , 𝒢              , true_and] at hj; exact ⟨(r, j), by simp [P, P2, hj], rfl⟩)
            (fun p hp => by simp only [P, P2, 𝒜                , 𝒢              , true_and] at hp; rw [hp.2])
        have hlt_card : (𝒞.filter           (fun j : Fin N => j < r)).card = r.1 := by
          have hbij : 𝒞.filter           (fun j : Fin N => j < r) =
              (𝒞           : Finset (Fin r.1)).image (fun t => ⟨t.1, lt_trans t.2 r.2⟩) := by
            ext j; simp only [𝒜                , 𝒢              , true_and, 𝓃               ]
            constructor
            · intro hlt; exact ⟨⟨j.1, hlt⟩, Fin.ext rfl⟩
            · rintro ⟨t, rfl⟩; exact t.2
          have hinj_f : 𝒲                  (fun t : Fin r.1 => (⟨t.1, lt_trans t.2 r.2⟩ : Fin N)) :=
            fun a b h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
          rw [hbij, 𝓅                              _ hinj_f,
            𝓭               , 𝓢               ]
        have hneg : (∏ j ∈ 𝒞.filter           (fun j : Fin N => j < r), (x j - x r)) =
            (-1 : F) ^ r.1 * ∏ j ∈ 𝒞.filter           (fun j : Fin N => j < r), (x r - x j) := by
          calc ∏ j ∈ 𝒞.filter           (fun j : Fin N => j < r), (x j - x r)
              = ∏ j ∈ 𝒞.filter           (fun j : Fin N => j < r), (-1 : F) * (x r - x j) :=
                𝒯                 rfl fun j _ => by ring
            _ = (-1 : F) ^ r.1 * ∏ j ∈ 𝒞.filter           (fun j : Fin N => j < r), (x r - x j) := by
                rw [𝒹                      , 𝔂                , hlt_card]
        have herase : 𝒞.erase           r =
            𝒞.filter           (fun j : Fin N => j < r) ∪ 𝒞.filter           (fun j : Fin N => r < j) := by
          ext j; simp only [𝒷               , 𝒢              , and_true, 𝓖               ,
            𝒜                , true_and]; exact ne_iff_lt_or_gt
        have hdisj_er : Disjoint (𝒞.filter           (fun j : Fin N => j < r))
            (𝒞.filter           (fun j : Fin N => r < j)) := by
          rw [𝓁                   ]; intro j ha hb
          simp only [𝒜                , 𝒢              , true_and] at ha hb
          exact not_lt.mpr (le_of_lt ha) hb
        rw [h1, h2, hneg, herase, 𝓠                 hdisj_er, mul_assoc]
      · rw [𝓌                 ]
        symm
        refine 𝒽               (fun q _ => (r.succAbove q.1, r.succAbove q.2)) ?_ ?_ ?_ ?_
        · intro q hq
          simp only [𝒿               , 𝒢              , 𝒜                , true_and] at hq
          simp only [P, P3, 𝒜                , 𝒢              , true_and]
          exact ⟨Fin.succAbove_lt_succAbove_iff.mpr hq, Fin.succAbove_ne r q.1, Fin.succAbove_ne r q.2⟩
        · intro q₁ _ q₂ _ h
          simp only [Prod.mk.injEq] at h
          have h1 := Fin.succAbove_right_injective h.1
          have h2 := Fin.succAbove_right_injective h.2
          cases q₁; cases q₂; dsimp at h1 h2; subst h1; subst h2; rfl
        · intro p hp
          simp only [P, P3, 𝒜                , 𝒢              , true_and] at hp
          rcases Fin.exists_succAbove_eq hp.2.1 with ⟨a, ha⟩
          rcases Fin.exists_succAbove_eq hp.2.2 with ⟨b, hb⟩
          have hab : a < b := by rw [← Fin.succAbove_lt_succAbove_iff (p := r), ha, hb]; exact hp.1
          exact ⟨⟨a, b⟩, by simp [hab], Prod.ext ha hb⟩
        · intro _ _; rfl
    -- Now compute LHS in `F` using `q106` and match with RHS!
    rw [map_mul, map_prod, hvand_F]
    have hprod_geom : (∏ j : Fin N, ι (q80 (Finsupp.single j 1))) =
        (∏ j : Fin N, (1 - x j))⁻¹ := by
      rw [← 𝓘                      ]
      exact 𝒯                 rfl fun j _ => hgeom_inv j
    rw [hprod_geom, ← q106 x hx_inj hx1, 𝓩             ]
    have hterm_r : ∀ r : Fin N,
        x r ^ m / ((1 - x r) * ∏ j ∈ 𝒞.erase           r, (x r - x j)) *
          (∏ i : Fin N, ∏ j ∈ 𝒞.filter           (fun j : Fin N => i < j), (x i - x j)) =
        ∑ τ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign (q112 r * q107 τ) : F) *
            ((1 - x r)⁻¹ * (x r ^ m * ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1))) := by
      intro r
      have hdiff_ne : (∏ j ∈ 𝒞.erase           r, (x r - x j)) ≠ 0 :=
        𝒴.mpr                       fun j hj h0 => (𝒷.mp                hj).1 (hx_inj (sub_eq_zero.mp h0)).symm
      have h1xr_ne : 1 - x r ≠ 0 := fun h0 => hx1 r (sub_eq_zero.mp h0).symm
      rw [hvand_split r, hvand_m_alt r]
      have hcancel : x r ^ m / ((1 - x r) * ∏ j ∈ 𝒞.erase           r, (x r - x j)) *
          ((-1 : F) ^ r.1 * (∏ j ∈ 𝒞.erase           r, (x r - x j)) *
            ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : F) * ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1)) =
          (-1 : F) ^ r.1 * (1 - x r)⁻¹ * x r ^ m *
            ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : F) * ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1) := by
        rw [div_eq_mul_inv, mul_inv]
        calc x r ^ m * ((1 - x r)⁻¹ * (∏ j ∈ 𝒞.erase           r, (x r - x j))⁻¹) *
              ((-1 : F) ^ r.1 * (∏ j ∈ 𝒞.erase           r, (x r - x j)) *
                ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : F) * ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1))
            = (-1 : F) ^ r.1 * (1 - x r)⁻¹ * x r ^ m *
                ((∏ j ∈ 𝒞.erase           r, (x r - x j))⁻¹ * (∏ j ∈ 𝒞.erase           r, (x r - x j))) *
                ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : F) * ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1) := by ring
          _ = (-1 : F) ^ r.1 * (1 - x r)⁻¹ * x r ^ m *
                ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : F) * ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1) := by
              rw [inv_mul_cancel₀ hdiff_ne, mul_one]
      rw [hcancel, 𝓍             ]
      refine 𝒩                rfl fun τ _ => ?_
      rw [map_mul, q111, Units.val_mul, 𝓳           , q115]
      push_cast
      ring
    rw [𝒩                rfl fun r _ => hterm_r r]
    -- Reassemble `∑ r, ∑ τ` into `∑ w : Perm (Fin N)`!
    rw [map_sum]
    have hbij : ∀ (f : Equiv.Perm (Fin N) → F),
        (∑ r : Fin N, ∑ τ : Equiv.Perm (Fin m), f (q112 r * q107 τ)) =
          ∑ w : Equiv.Perm (Fin N), f w := by
      intro f
      rw [← 𝔜                  ]
      refine 𝓊              (fun p _ => q112 p.1 * q107 p.2)
        (fun _ _ => 𝒢               _) ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨r₁, τ₁⟩ _ ⟨r₂, τ₂⟩ _ h
        have hr : r₁ = r₂ := by
          have h1 := congrArg (fun σ : Equiv.Perm (Fin N) => σ 0) h
          simpa [q113, q108] using h1
        subst hr
        exact Prod.ext rfl (q110 (mul_left_cancel h))
      · intro w _
        let r := w 0
        let σ := (q112 r)⁻¹ * w
        have hσ0 : σ 0 = 0 := (q112 r).symm_apply_eq.mpr (q113 r).symm
        have hne0 : ∀ i : Fin m, σ i.succ ≠ 0 := fun i h =>
          Fin.succ_ne_zero i (σ.injective (h.trans hσ0.symm))
        have hne0s : ∀ i : Fin m, σ.symm i.succ ≠ 0 := fun i h =>
          Fin.succ_ne_zero i (σ.symm.injective (h.trans (σ.symm_apply_eq.mpr hσ0.symm).symm))
        let τ : Equiv.Perm (Fin m) :=
          { toFun := fun i => (σ i.succ).pred (hne0 i)
            invFun := fun i => (σ.symm i.succ).pred (hne0s i)
            left_inv := fun i => Fin.succ_injective _ (by simp [Fin.succ_pred])
            right_inv := fun i => Fin.succ_injective _ (by simp [Fin.succ_pred]) }
        have hτ_eq : q107 τ = σ := by
          ext y
          refine Fin.cases ?_ (fun i => ?_) y
          · rw [q108, hσ0]
          · rw [q109]; dsimp [τ]
            have hne : (σ i.succ).1 ≠ 0 := fun h0 => hne0 i (Fin.ext h0)
            omega
        refine ⟨(r, τ), 𝒢               _, ?_⟩
        rw [hτ_eq]; dsimp [σ]; exact mul_inv_cancel_left _ _
    have hmatch : ∀ (r : Fin N) (τ : Equiv.Perm (Fin m)),
        (Equiv.Perm.sign (q112 r * q107 τ) : F) *
          ((1 - x r)⁻¹ * (x r ^ m * ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1))) =
        ι ((Equiv.Perm.sign (q112 r * q107 τ) : ℚ) •
          (q80 (Finsupp.single ((q112 r * q107 τ) 0) 1) *
            MvPowerSeries.monomial (q27 (q6 N ∘ (q112 r * q107 τ).symm)) 1)) := by
      intro r τ
      let w := q112 r * q107 τ
      have hw0 : w 0 = r := by dsimp [w]; rw [q108, q113]
      have hw_succ : ∀ i : Fin m, w i.succ = r.succAbove (τ i) := fun i => by
        dsimp [w]; rw [q109, q114]
      have hsmul : ι ((Equiv.Perm.sign w : ℚ) • (q80 (Finsupp.single (w 0) 1) *
            MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) 1)) =
          (Equiv.Perm.sign w : F) * (ι (q80 (Finsupp.single (w 0) 1)) *
            ι (MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) 1)) := by
        rw [← map_mul]
        rcases 𝓥                   (Equiv.Perm.sign w) with h | h
        · simp [h]
        · simp [h]; ring
      rw [hsmul, hw0, hgeom_inv r]
      congr 2
      have hmon : MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) (1 : ℚ) =
          ∏ i : Fin N, (MvPowerSeries.X (w i) : MvPowerSeries (Fin N) ℚ) ^ q6 N i := by
        rw [← q95 (q6 N ∘ w.symm)]
        exact (Equiv.prod_comp w (fun j => (MvPowerSeries.X j : MvPowerSeries (Fin N) ℚ) ^ q6 N (w.symm j))).symm.trans
          (𝒯                 rfl fun i _ => by simp)
      rw [hmon, map_prod, Fin.prod_univ_succ, map_pow, hw0]
      have hd0 : q6 N 0 = m := rfl
      rw [hd0]
      congr 1
      refine 𝒯                 rfl fun i _ => ?_
      rw [map_pow, hw_succ i]
      have hds : q6 N i.succ = m - 1 - i.1 := by dsimp [q6, N]; omega
      rw [hds]
    calc (∑ r : Fin N, ∑ τ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign (q112 r * q107 τ) : F) *
              ((1 - x r)⁻¹ * (x r ^ m * ∏ i : Fin m, x (r.succAbove (τ i)) ^ (m - 1 - i.1))))
        = ∑ r : Fin N, ∑ τ : Equiv.Perm (Fin m),
            ι ((Equiv.Perm.sign (q112 r * q107 τ) : ℚ) •
              (q80 (Finsupp.single ((q112 r * q107 τ) 0) 1) *
                MvPowerSeries.monomial (q27 (q6 N ∘ (q112 r * q107 τ).symm)) 1)) :=
          𝒩                rfl fun r _ => 𝒩                rfl fun τ _ => hmatch r τ
      _ = ∑ w : Equiv.Perm (Fin N),
            ι ((Equiv.Perm.sign w : ℚ) •
              (q80 (Finsupp.single (w 0) 1) *
                MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) 1)) :=
          hbij (fun w => ι ((Equiv.Perm.sign w : ℚ) •
              (q80 (Finsupp.single (w 0) 1) *
                MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) 1)))
  -- Step 2: compare coefficients of any `e : Fin N →₀ ℕ`!
  ext e
  by_cases hdeg : Finsupp.degree e = k + ∑ i : Fin N, q6 N i
  · apply 𝔇                  (α := ℚ)
    have hcoeff := congrArg (MvPowerSeries.coeff e) hgen
    have hlhs : MvPowerSeries.coeff e ((∏ j : Fin N, q80 (Finsupp.single j 1)) * q92 N (vandermonde N)) =
        ((𝒥                  e (q101 N k * vandermonde N) : ℤ) : ℚ) := by
      rw [MvPowerSeries.coeff_mul, 𝓉                     , 𝓜           ]
      refine 𝒩                rfl fun ab hab => ?_
      rw [q116, q93, one_mul, 𝓳           , q102]
      by_cases hv : 𝒥                  ab.2 (vandermonde N) = 0
      · simp [hv]
      · have hb : Finsupp.degree ab.2 = ∑ i : Fin N, q6 N i := by
          rw [q39]; exact q41 N hv
        have hadd : ab.1 + ab.2 = e := 𝒪.mp                                       hab
        have ha : Finsupp.degree ab.1 = k := by
          have := congrArg Finsupp.degree hadd; rw [map_add, hb, hdeg] at this; omega
        rw [if_pos ha]; simp
    have hrhs : MvPowerSeries.coeff e (∑ w : Equiv.Perm (Fin N), (Equiv.Perm.sign w : ℚ) •
          (q80 (Finsupp.single (w 0) 1) *
            MvPowerSeries.monomial (q27 (q6 N ∘ w.symm)) 1)) =
        ((𝒥                  e (alternant N (fun i => (if i.1 = 0 then k else 0) + q6 N i)) : ℤ) : ℚ) := by
      rw [map_sum, q32, 𝓜           ]
      refine 𝒩                rfl fun w _ => ?_
      rw [map_smul, MvPowerSeries.coeff_mul_monomial, q81]
      have hiff : (q27 (q6 N ∘ w.symm) ≤ e ∧ ∃ r : ℕ, r • Finsupp.single (w 0) 1 = e - q27 (q6 N ∘ w.symm)) ↔
          q27 ((fun i => (if i.1 = 0 then k else 0) + q6 N i) ∘ w.symm) = e := by
        constructor
        · rintro ⟨hle, r, hr⟩
          have hdeg_delta : Finsupp.degree (q27 (q6 N ∘ w.symm)) = ∑ i : Fin N, q6 N i := by
            rw [Finsupp.degree_eq_sum]; exact Equiv.sum_comp w.symm (q6 N)
          have hr_eq : r = k := by
            have hadd : (e - q27 (q6 N ∘ w.symm)) + q27 (q6 N ∘ w.symm) = e := tsub_add_cancel_of_le hle
            have hd := congrArg Finsupp.degree hadd
            rw [map_add, ← hr, q84, hdeg_delta, hdeg] at hd
            have hs : Finsupp.degree (Finsupp.single (w 0) 1 : Fin N →₀ ℕ) = 1 := by
              rw [Finsupp.degree_eq_sum]; simp
            rw [hs, mul_one] at hd; omega
          rw [hr_eq] at hr
          have hsum_e : e = k • Finsupp.single (w 0) 1 + q27 (q6 N ∘ w.symm) := by
            rw [hr, tsub_add_cancel_of_le hle]
          ext j
          rw [hsum_e, Finsupp.add_apply, Finsupp.smul_apply, q28, q28, 𝒻                  ]
          by_cases hj : j = w 0
          · subst hj; simp
          · have hne0 : (w.symm j).1 ≠ 0 := by
              intro h0; apply hj
              have : w.symm j = 0 := Fin.ext h0
              simpa using congrArg w this
            simp [hne0, Finsupp.single_eq_of_ne hj]
        · intro heq
          have hsum_e : e = k • Finsupp.single (w 0) 1 + q27 (q6 N ∘ w.symm) := by
            rw [← heq]
            ext j
            rw [Finsupp.add_apply, Finsupp.smul_apply, q28, q28, 𝒻                  ]
            by_cases hj : j = w 0
            · subst hj; simp
            · have hne0 : (w.symm j).1 ≠ 0 := by
                intro h0; apply hj
                have : w.symm j = 0 := Fin.ext h0
                simpa using congrArg w this
              simp [hne0, Finsupp.single_eq_of_ne hj]
          refine ⟨by rw [hsum_e]; exact le_add_self, k, ?_⟩
          rw [hsum_e, add_tsub_cancel_right]
      by_cases hcond : q27 ((fun i => (if i.1 = 0 then k else 0) + q6 N i) ∘ w.symm) = e
      · rcases hiff.mpr hcond with ⟨hle, hex⟩
        rw [if_pos hle, if_pos hex, if_pos hcond]; simp
      · rw [if_neg hcond]
        split_ifs with hle hex
        · exact absurd (hiff.mp ⟨hle, hex⟩) hcond
        · simp
        · simp
    rw [← hlhs, hcoeff, hrhs]
  · -- Both sides are homogeneous of degree `k + ∑ q6`, so both have coeff 0 at `e`!
    have h1 : 𝒥                  e (q101 N k * vandermonde N) = 0 := by
      by_contra hne
      have hhom := (q103 N k).mul (q41 N)
      have := hhom hne; rw [← q39] at this; exact hdeg this
    have h2 : 𝒥                  e (alternant N (fun i => (if i.1 = 0 then k else 0) + q6 N i)) = 0 := by
      by_contra hne
      have hhom := q40 N (fun i => (if i.1 = 0 then k else 0) + q6 N i)
      have hsum : (∑ i : Fin N, ((if i.1 = 0 then k else 0) + q6 N i)) = k + ∑ i : Fin N, q6 N i := by
        rw [𝒸                     ]
        congr 1
        rw [𝒳                    (0 : Fin N)]
        · simp
        · intro i _ hi0; rw [if_neg (fun h => hi0 (Fin.ext (by simpa using h)))]
        · intro h; exact absurd (𝒢               0) h
      have := hhom hne; rw [← q39, hsum] at this; exact hdeg this
    rw [h1, h2]

/-- Evaluation of `coeff_{(s, s-1, ..., 1)} (h_k * q91 s)` for `s = m + 1`. -/
lemma q118 (m k : ℕ) :
    MvPowerSeries.coeff (q27 fun i : Fin (m + 1) => m + 1 - i.1)
      (q92 (m + 1) (q101 (m + 1) k) * q91 (m + 1)) =
      if k ≤ 1 then 1 else 0 := by
  classical
  let s := m + 1
  let tgt : Fin s →₀ ℕ := q27 (fun i : Fin s => s - i.1)
  have htgt_anti : StrictAnti (fun i : Fin s => tgt i) := fun a b hab => by
    simp only [tgt, q28]; have := a.2; have := b.2; have : a.1 < b.1 := hab; omega
  have htgt_deg : Finsupp.degree tgt = s + ∑ i : Fin s, q6 s i := by
    rw [Finsupp.degree_eq_sum]
    calc ∑ i : Fin s, (s - i.1)
        = ∑ i : Fin s, (1 + q6 s i) := 𝒩                rfl fun i _ => by dsimp [q6, s]; have := i.2; omega
      _ = s + ∑ i : Fin s, q6 s i := by rw [𝒸                     ]; simp [s]
  have hcoeff_allAlt_strictAnti : ∀ e : Fin s →₀ ℕ, StrictAnti (fun i : Fin s => e i) →
      MvPowerSeries.coeff e (q91 s) = 1 := by
    intro e he
    unfold q91
    rw [map_sum, 𝒳                    (1 : Equiv.Perm (Fin s))]
    · have he1 : StrictAnti (fun k : Fin s => e ((1 : Equiv.Perm (Fin s)) k)) := he
      rw [map_smul, q90, if_pos he1]; simp
    · intro w _ hw
      rw [map_smul, q90, if_neg]
      · simp
      · intro hanti
        have hmono : StrictMono w := fun a b hab => he.lt_iff_gt.mp (hanti hab)
        exact hw (q31 hmono)
    · intro h; exact absurd (𝒢               1) h
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · -- k = 0
    have hk : k = 0 := by omega
    subst hk
    rw [if_pos (by omega), q104, map_one, one_mul]
    exact hcoeff_allAlt_strictAnti tgt htgt_anti
  · -- k = 1
    rw [if_pos le_rfl, q105, map_sum, 𝓩             , map_sum]
    rw [𝒳                    (Fin.last m)]
    · rw [q94]
      have hX : (MvPowerSeries.X (Fin.last m) : MvPowerSeries (Fin s) ℚ) =
          MvPowerSeries.monomial (Finsupp.single (Fin.last m) 1) 1 := rfl
      rw [hX, MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single (Fin.last m) 1 ≤ tgt := by
        intro i
        by_cases hi : i = Fin.last m
        · subst hi; simp only [Finsupp.single_eq_same, tgt, q28, Fin.val_last, s]; omega
        · simp [Finsupp.single_eq_of_ne hi]
      rw [if_pos hle, one_mul]
      refine hcoeff_allAlt_strictAnti _ (fun a b hab => ?_)
      simp only [Finsupp.tsub_apply, q28]
      by_cases ha : a = Fin.last m
      · exfalso; subst ha; exact not_lt.mpr (Fin.le_last b) hab
      · have ha0 : (Finsupp.single (Fin.last m) 1 : Fin s →₀ ℕ) a = 0 :=
          Finsupp.single_eq_of_ne ha
        rw [ha0, 𝔛           ]
        by_cases hb : b = Fin.last m
        · subst hb
          simp only [Finsupp.single_eq_same, Fin.val_last, s]
          have : a.1 ≠ m := fun h => ha (Fin.ext h)
          have := a.2
          omega
        · have hb0 : (Finsupp.single (Fin.last m) 1 : Fin s →₀ ℕ) b = 0 :=
            Finsupp.single_eq_of_ne hb
          rw [hb0, 𝔛           ]
          have := a.2; have := b.2; have : a.1 < b.1 := hab; omega
    · intro j _ hj
      rw [q94]
      have hX : (MvPowerSeries.X j : MvPowerSeries (Fin s) ℚ) =
          MvPowerSeries.monomial (Finsupp.single j 1) 1 := rfl
      rw [hX, MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single j 1 ≤ tgt := by
        intro i
        by_cases hi : i = j
        · subst hi; simp only [Finsupp.single_eq_same, tgt, q28, s]; have := i.2; omega
        · simp [Finsupp.single_eq_of_ne hi]
      rw [if_pos hle, one_mul]
      -- `tgt - single j 1` has equal entries at `j` and `j + 1`, so NOT injective!
      have hj_lt : j.1 + 1 < s := by
        have := j.2; have : j.1 ≠ m := fun h => hj (Fin.ext h); omega
      let j' : Fin s := ⟨j.1 + 1, hj_lt⟩
      let e₁ : Fin s →₀ ℕ := tgt - Finsupp.single j 1
      have hnotinj : ¬ 𝒲                  (fun i : Fin s => e₁ i) := by
        intro hinj
        have heq : e₁ j = e₁ j' := by
          simp only [e₁, Finsupp.tsub_apply, tgt, q28, Finsupp.single_eq_same]
          have hne : j' ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j'] at this; omega
          rw [Finsupp.single_eq_of_ne hne, 𝔛           ]
          dsimp [j']; omega
        have := congrArg Fin.val (hinj heq); dsimp [j'] at this; omega
      change MvPowerSeries.coeff e₁ (q91 s) = 0
      unfold q91
      rw [map_sum]
      refine 𝒱                  fun w _ => ?_
      rw [map_smul, q90, if_neg, smul_eq_mul, mul_zero]
      intro hanti
      apply hnotinj
      intro a b hab
      have h1 : (fun i : Fin s => e₁ (w i)) (w.symm a) = (fun i : Fin s => e₁ (w i)) (w.symm b) := by
        simpa using hab
      exact w.symm.injective (hanti.injective h1)
    · intro h; exact absurd (𝒢               _) h
  · -- k ≥ 2
    rw [if_neg (by omega), MvPowerSeries.coeff_mul]
    by_cases hks : k ≤ s
    · -- Express via `q101 s k * alternant s (q7 s μ)` for `|μ| = s - k`!
      have hterm : ∀ ab ∈ 𝒰                                   tgt,
          MvPowerSeries.coeff ab.1 (q92 s (q101 s k)) * MvPowerSeries.coeff ab.2 (q91 s) =
          MvPowerSeries.coeff ab.1 (q92 s (q101 s k)) *
            ((∑ μ ∈ (diagramsOfCard (s - k)).filter (fun μ => μ.colLen 0 ≤ s),
              𝒥                  ab.2 (alternant s (q7 s μ)) : ℤ) : ℚ) := by
        intro ab hab
        rw [q93]
        by_cases h0 : 𝒥                  ab.1 (q101 s k) = 0
        · simp [h0]
        · congr 1
          have hdeg_a : Finsupp.degree ab.1 = k := by
            rw [q39]; exact q103 s k h0
          have hadd : ab.1 + ab.2 = tgt := 𝒪.mp                                       hab
          have hdeg_b : Finsupp.degree ab.2 = (s - k) + ∑ i : Fin s, q6 s i := by
            have := congrArg Finsupp.degree hadd; rw [map_add, hdeg_a, htgt_deg] at this; omega
          exact q97 s (s - k) ab.2 hdeg_b
      rw [𝒩                rfl hterm]
      simp_rw [𝓜           , 𝓍             ]
      rw [𝔊              ]
      refine 𝒱                  fun μ hμ => ?_
      have hμ_col : μ.colLen 0 ≤ s := (𝒜.mp                 hμ).2
      have hsum_mul : (∑ ab ∈ 𝒰                                   tgt,
          MvPowerSeries.coeff ab.1 (q92 s (q101 s k)) *
            ((𝒥                  ab.2 (alternant s (q7 s μ)) : ℤ) : ℚ)) =
          ((𝒥                  tgt (q101 s k * alternant s (q7 s μ)) : ℤ) : ℚ) := by
        rw [𝓉                     , 𝓜           ]
        refine 𝒩                rfl fun ab _ => by rw [q93, 𝓳           ]
      rw [hsum_mul]
      -- Rewrite `h_k * a_{μ+δ} = s_μ * (h_k * Δ) = s_μ * a_{(k+m, m-1, ..., 0)}`
      have hprod : q101 s k * alternant s (q7 s μ) =
          schurPoly s μ * alternant s (fun i => (if i.1 = 0 then k else 0) + q6 s i) := by
        rw [← q24 hμ_col, ← q117 m k]
        ring
      rw [hprod, 𝓉                     ]
      have hzero : (∑ ab ∈ 𝒰                                   tgt,
          𝒥                  ab.1 (schurPoly s μ) *
            𝒥                  ab.2 (alternant s (fun i => (if i.1 = 0 then k else 0) + q6 s i))) = 0 := by
        refine 𝒱                  fun ab hab => ?_
        have hadd : ab.1 + ab.2 = tgt := 𝒪.mp                                       hab
        have h0 : 𝒥                  ab.2 (alternant s (fun i => (if i.1 = 0 then k else 0) + q6 s i)) = 0 := by
          rw [q32]
          refine 𝒱                  fun σ _ => ?_
          rw [if_neg]
          intro heq
          have hcoord := congrArg (fun g : Fin s →₀ ℕ => g (σ 0)) heq
          simp only [q28, 𝒻                  , Equiv.symm_apply_apply] at hcoord
          have hsum_coord := congrArg (fun g : Fin s →₀ ℕ => g (σ 0)) hadd
          simp only [Finsupp.add_apply, tgt, q28] at hsum_coord
          have hd0 : q6 s 0 = m := rfl
          rw [Fin.val_zero, if_pos rfl, hd0] at hcoord
          omega
        rw [h0, mul_zero]
      rw [hzero, 𝔮            ]
    · -- k > s: every nonzero `a` has deg `k > s`, so `deg b < ∑ q6`!
      refine 𝒱                  fun ab hab => ?_
      rw [q93]
      by_cases h0 : 𝒥                  ab.1 (q101 s k) = 0
      · dsimp only [s] at h0; simp [h0]
      · have hdeg_a : Finsupp.degree ab.1 = k := by
          rw [q39]; exact q103 s k h0
        have hadd : ab.1 + ab.2 = tgt := 𝒪.mp                                       hab
        have hdeg_b : Finsupp.degree ab.2 < ∑ i : Fin s, q6 s i := by
          have := congrArg Finsupp.degree hadd; rw [map_add, hdeg_a, htgt_deg] at this; omega
        rw [q98 s ab.2 hdeg_b, mul_zero]

/-- Deleting zero rows/columns from `symNatMatCount` via an embedding `Fin k ↪ Fin N`. -/
lemma q119 {k N : ℕ} (emb : Fin k ↪ Fin N) (r : Fin N → ℤ)
    (hzero : ∀ i : Fin N, (∀ a : Fin k, emb a ≠ i) → r i = 0) :
    symNatMatCount N r = symNatMatCount k (r ∘ emb) := by
  classical
  unfold symNatMatCount
  have hiff : (∀ i : Fin N, 0 ≤ r i) ↔ (∀ a : Fin k, 0 ≤ (r ∘ emb) a) := by
    constructor
    · intro h a; exact h (emb a)
    · intro h i
      by_cases hex : ∃ a : Fin k, emb a = i
      · rcases hex with ⟨a, rfl⟩; exact h a
      · push Not at hex; rw [hzero i hex]
  by_cases hpos : ∀ a : Fin k, 0 ≤ (r ∘ emb) a
  · rw [if_pos (hiff.mpr hpos), if_pos hpos]
    have hBeq : (∑ i : Fin N, (r i).toNat) = ∑ a : Fin k, ((r ∘ emb) a).toNat := by
      have himg : (∑ a : Fin k, ((r ∘ emb) a).toNat) =
          ∑ i ∈ 𝒞.image           emb, (r i).toNat :=
        (𝔈                (f := fun i : Fin N => (r i).toNat) (fun _ _ _ _ h => emb.injective h)).symm
      rw [himg]
      symm
      refine 𝓒                 (𝓧                  _) fun i _ hnot => ?_
      have h0 : r i = 0 := hzero i fun a ha => hnot (𝓃.mpr                ⟨a, 𝒢               a, ha⟩)
      simp [h0]
    let B := ∑ a : Fin k, ((r ∘ emb) a).toNat
    have hBeq' : (∑ i : Fin N, (r i).toNat) = B := hBeq
    rw [hBeq']
    refine 𝓱               (fun M _ a b => M (emb a) (emb b)) ?_ ?_ ?_
    · intro M hM
      rcases (𝒜.mp                 hM).2 with ⟨hMsym, hMsum⟩
      rw [𝒜                ]
      refine ⟨𝒢               _, fun a b => hMsym (emb a) (emb b), fun a => ?_⟩
      have hrow_zero : ∀ j : Fin N, (∀ b : Fin k, emb b ≠ j) → (M (emb a) j).1 = 0 := by
        intro j hj
        have hcol := hMsum j
        rw [hzero j hj] at hcol
        have hle : (M j (emb a)).1 ≤ ∑ t : Fin N, (M j t).1 :=
          𝒾                    (f := fun t => (M j t).1) (fun _ _ => 𝓂           _) (𝒢               (emb a))
        rw [hMsym (emb a) j]
        omega
      have hsum_img : (∑ b : Fin k, (M (emb a) (emb b)).1) =
          ∑ j ∈ 𝒞.image           emb, (M (emb a) j).1 :=
        (𝔈                (f := fun j : Fin N => (M (emb a) j).1) (fun _ _ _ _ h => emb.injective h)).symm
      rw [hsum_img, 𝓒                 (𝓧                  _) (fun j _ hnot =>
        hrow_zero j (fun b hb => hnot (𝓃.mpr                ⟨b, 𝒢               b, hb⟩)))]
      exact hMsum (emb a)
    · intro M₁ hM₁ M₂ hM₂ h
      rcases (𝒜.mp                 hM₁).2 with ⟨hM₁sym, hM₁sum⟩
      rcases (𝒜.mp                 hM₂).2 with ⟨hM₂sym, hM₂sum⟩
      have hzero_entry : ∀ (M : Fin N → Fin N → Fin (B + 1)),
          (∀ i j, M i j = M j i) → (∀ i, ∑ j, (M i j).1 = (r i).toNat) →
          ∀ i j, ((∀ a, emb a ≠ i) ∨ (∀ b, emb b ≠ j)) → (M i j).1 = 0 := by
        intro M hsym hsum i j hor
        rcases hor with hi | hj
        · have h1 := hsum i; rw [hzero i hi] at h1
          have hle := 𝒾                    (f := fun t => (M i t).1) (fun _ _ => 𝓂           _) (𝒢               j)
          omega
        · have h1 := hsum j; rw [hzero j hj] at h1
          have hle := 𝒾                    (f := fun t => (M j t).1) (fun _ _ => 𝓂           _) (𝒢               i)
          rw [hsym i j]; omega
      funext i j
      by_cases hi : ∃ a, emb a = i
      · by_cases hj : ∃ b, emb b = j
        · rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩
          exact congrArg (fun f : Fin k → Fin k → Fin (B + 1) => f a b) h
        · push Not at hj
          ext
          rw [hzero_entry M₁ hM₁sym hM₁sum i j (Or.inr hj),
            hzero_entry M₂ hM₂sym hM₂sum i j (Or.inr hj)]
      · push Not at hi
        ext
        rw [hzero_entry M₁ hM₁sym hM₁sum i j (Or.inl hi),
          hzero_entry M₂ hM₂sym hM₂sum i j (Or.inl hi)]
    · intro M hM
      rcases (𝒜.mp                 hM).2 with ⟨hMsym, hMsum⟩
      let M' : Fin N → Fin N → Fin (B + 1) := fun i j =>
        if hi : ∃ a, emb a = i then
          if hj : ∃ b, emb b = j then M hi.choose hj.choose else ⟨0, 𝔫                B⟩
        else ⟨0, 𝔫                B⟩
      refine ⟨M', ?_, ?_⟩
      · rw [𝒜                ]
        refine ⟨𝒢               _, ?_, ?_⟩
        · intro i j
          dsimp [M']
          by_cases hi : ∃ a, emb a = i <;> by_cases hj : ∃ b, emb b = j
          · simp [hi, hj, hMsym]
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]
        · intro i
          by_cases hi : ∃ a, emb a = i
          · rcases hi with ⟨a, rfl⟩
            have hsum_sub : (∑ j : Fin N, (M' (emb a) j).1) =
                ∑ j ∈ 𝒞.image           emb, (M' (emb a) j).1 := by
              symm
              refine 𝓒                 (𝓧                  _) fun j _ hnot => ?_
              have hnotex : ¬ ∃ b, emb b = j := fun ⟨b, hb⟩ => hnot (𝓃.mpr                ⟨b, 𝒢               b, hb⟩)
              simp [M', hnotex]
            rw [hsum_sub, 𝔈                (fun _ _ _ _ h => emb.injective h)]
            have hterm : ∀ b : Fin k, (M' (emb a) (emb b)).1 = (M a b).1 := fun b => by
              have ha : ∃ x, emb x = emb a := ⟨a, rfl⟩
              have hb : ∃ x, emb x = emb b := ⟨b, rfl⟩
              have hca : ha.choose = a := emb.injective ha.choose_spec
              have hcb : hb.choose = b := emb.injective hb.choose_spec
              simp only [M', dif_pos ha, dif_pos hb, hca, hcb]
            simp_rw [hterm]
            exact hMsum a
          · push Not at hi
            have hnotex : ¬ ∃ a, emb a = i := fun ⟨a, ha⟩ => hi a ha
            rw [hzero i hi]
            simp [M', hnotex]
      · funext a b
        have ha : ∃ x, emb x = emb a := ⟨a, rfl⟩
        have hb : ∃ x, emb x = emb b := ⟨b, rfl⟩
        have hca : ha.choose = a := emb.injective ha.choose_spec
        have hcb : hb.choose = b := emb.injective hb.choose_spec
        simp only [M', dif_pos ha, dif_pos hb, hca, hcb]
  · rw [if_neg (mt hiff.mp hpos), if_neg hpos]

/-- Splitting off row/col `0` of a symmetric `(s + 1) × (s + 1)` matrix with row sums `(r, e_0, ..., e_{s-1})`. -/
lemma q120 (s r : ℕ) (e : Fin s →₀ ℕ) :
    (symNatMatCount (s + 1) (Fin.cases (r : ℤ) (fun i : Fin s => (e i : ℤ))) : ℚ) =
      ∑ k ∈ 𝓑            (r + 1),
        MvPowerSeries.coeff e (q92 s (q101 s k) * q86 s) := by
  classical
  -- Expand RHS: `∑_{k ≤ r} ∑_{a + b = e, deg a = k} symNatMatCount s b = ∑_{a ≤ e, deg a ≤ r} symNatMatCount s (e - a)`!
  have hrhs : (∑ k ∈ 𝓑            (r + 1),
        MvPowerSeries.coeff e (q92 s (q101 s k) * q86 s)) =
      ∑ ab ∈ (𝒰                                   e).filter (fun ab => Finsupp.degree ab.1 ≤ r),
        (symNatMatCount s (fun i => (ab.2 i : ℤ)) : ℚ) := by
    have h1 : ∀ k ∈ 𝓑            (r + 1),
        MvPowerSeries.coeff e (q92 s (q101 s k) * q86 s) =
        ∑ ab ∈ (𝒰                                   e).filter (fun ab => Finsupp.degree ab.1 = k),
          (symNatMatCount s (fun i => (ab.2 i : ℤ)) : ℚ) := by
      intro k _
      rw [MvPowerSeries.coeff_mul, 𝓶                ]
      refine 𝒩                rfl fun ab _ => ?_
      rw [q93, q102, q88]
      split_ifs <;> simp
    rw [𝒩                rfl h1, ← 𝕰                 ]
    · congr 1
      ext ab
      simp only [𝔞                 , 𝓗               , 𝒜                ]
      constructor
      · rintro ⟨k, hk, hab, hdeg⟩; exact ⟨hab, by omega⟩
      · rintro ⟨hab, hle⟩; exact ⟨Finsupp.degree ab.1, by omega, hab, rfl⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [𝓁                   ]; intro ab h1 h2
      have := (𝒜.mp                 h1).2
      have := (𝒜.mp                 h2).2
      omega
  rw [hrhs, ← 𝔰           ]
  congr 1
  -- Biject symmetric `(s+1)×(s+1)` matrices `M` with pairs `⟨(a, e - a), M_sub⟩` where `a i = M 0 i.succ`!
  have hnonneg : ∀ i : Fin (s + 1), 0 ≤ Fin.cases (motive := fun _ => ℤ) (r : ℤ) (fun j : Fin s => (e j : ℤ)) i :=
    fun i => Fin.cases (motive := fun x => 0 ≤ Fin.cases (motive := fun _ => ℤ) (r : ℤ) (fun j : Fin s => (e j : ℤ)) x)
      (𝓨                  r) (fun j => 𝓨                  (e j)) i
  unfold symNatMatCount
  rw [if_pos hnonneg]
  dsimp only
  let B := ∑ i : Fin (s + 1), (Fin.cases (motive := fun _ => ℤ) (r : ℤ) (fun j : Fin s => (e j : ℤ)) i).toNat
  have hB_eq : B = r + ∑ j : Fin s, e j := by
    dsimp [B]
    rw [Fin.sum_univ_succ]
    simp
  have hrhs_unfold : (∑ ab ∈ (𝒰                                   e).filter (fun ab => Finsupp.degree ab.1 ≤ r),
      if ∀ i : Fin s, 0 ≤ (ab.2 i : ℤ) then
        (𝒞.filter           fun M : Fin s → Fin s → Fin ((∑ i : Fin s, ((ab.2 i : ℤ)).toNat) + 1) =>
          (∀ i j, M i j = M j i) ∧ ∀ i, ∑ j, (M i j).1 = ((ab.2 i : ℤ)).toNat).card
      else 0) =
      ∑ ab ∈ (𝒰                                   e).filter (fun ab => Finsupp.degree ab.1 ≤ r),
        (𝒞.filter           fun M : Fin s → Fin s → Fin (B + 1) =>
          (∀ i j, M i j = M j i) ∧ ∀ i, ∑ j, (M i j).1 = ab.2 i).card := by
    refine 𝒩                rfl fun ab hab => ?_
    rw [if_pos (fun i => 𝓨                  (ab.2 i))]
    have hadd : ab.1 + ab.2 = e := 𝒪.mp                                       (𝒜.mp                 hab).1
    have hB_ge : (∑ i : Fin s, ab.2 i) ≤ B := by
      rw [hB_eq]
      have hle : ∑ i : Fin s, ab.2 i ≤ ∑ i : Fin s, e i := 𝓵                 fun i _ => by
        have := congrArg (fun g : Fin s →₀ ℕ => g i) hadd; simp at this; omega
      omega
    refine 𝓱               (fun M _ i j => ⟨(M i j).1, lt_of_lt_of_le (M i j).2 (by
      have heq : (∑ i : Fin s, ((ab.2 i : ℤ)).toNat) = ∑ i : Fin s, ab.2 i := by simp
      omega)⟩) ?_ ?_ ?_
    · intro M hM
      rcases (𝒜.mp                 hM).2 with ⟨hsym, hsum⟩
      rw [𝒜                ]
      refine ⟨𝒢               _, fun i j => Fin.ext (show (M i j).1 = (M j i).1 from congrArg Fin.val (hsym i j)), fun i => ?_⟩
      simpa using hsum i
    · intro M₁ _ M₂ _ h
      funext i j; ext; exact congrArg (fun f : Fin s → Fin s → Fin (B + 1) => (f i j).1) h
    · intro M hM
      rcases (𝒜.mp                 hM).2 with ⟨hsym, hsum⟩
      have hlt : ∀ i j : Fin s, (M i j).1 < (∑ t : Fin s, ((ab.2 t : ℤ)).toNat) + 1 := fun i j => by
        have h1 : (M i j).1 ≤ ab.2 i := by
          have := 𝒾                    (f := fun k => (M i k).1) (fun _ _ => 𝓂           _) (𝒢               j)
          rw [hsum i] at this; exact this
        have h2 : ab.2 i ≤ ∑ t : Fin s, ab.2 t :=
          𝒾                    (f := fun t => ab.2 t) (fun _ _ => 𝓂           _) (𝒢               i)
        have h3 : (∑ t : Fin s, ((ab.2 t : ℤ)).toNat) = ∑ t : Fin s, ab.2 t := by simp
        omega
      refine ⟨fun i j => ⟨(M i j).1, hlt i j⟩, ?_, by funext i j; ext; rfl⟩
      rw [𝒜                ]
      refine ⟨𝒢               _, fun i j => Fin.ext (show (M i j).1 = (M j i).1 from congrArg Fin.val (hsym i j)), fun i => ?_⟩
      simpa using hsum i
  rw [hrhs_unfold, ← 𝔣                ]
  refine 𝓱              
    (fun M _ => ⟨(q27 fun i : Fin s => (M 0 i.succ).1, e - q27 fun i : Fin s => (M 0 i.succ).1),
      fun i j => M i.succ j.succ⟩)
    ?_ ?_ ?_
  · intro M hM
    rcases (𝒜.mp                 hM).2 with ⟨hsym, hsum⟩
    have hrow0 : (M 0 0).1 + ∑ j : Fin s, (M 0 j.succ).1 = r := by
      have := hsum 0; rw [Fin.sum_univ_succ] at this; simpa using this
    have hrow_s : ∀ i : Fin s, (M i.succ 0).1 + ∑ j : Fin s, (M i.succ j.succ).1 = e i := by
      intro i; have := hsum i.succ; rw [Fin.sum_univ_succ] at this; simpa using this
    have hle_e : q27 (fun i : Fin s => (M 0 i.succ).1) ≤ e := fun i => by
      have hi := hrow_s i; rw [hsym i.succ 0] at hi; simp only [q28]; omega
    rw [𝒿               , 𝒜                , 𝒪                                      , 𝒜                ]
    refine ⟨⟨add_tsub_cancel_of_le hle_e, ?_⟩, 𝒢               _,
      fun i j => hsym i.succ j.succ, fun i => ?_⟩
    · rw [Finsupp.degree_eq_sum]; simp only [q28]; omega
    · have hi := hrow_s i; rw [hsym i.succ 0] at hi; simp only [Finsupp.tsub_apply, q28]; omega
  · intro M₁ hM₁ M₂ hM₂ h
    rcases (𝒜.mp                 hM₁).2 with ⟨h1sym, h1sum⟩
    rcases (𝒜.mp                 hM₂).2 with ⟨h2sym, h2sum⟩
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨⟨ha, _⟩, hsub⟩
    have h0j : ∀ j : Fin s, M₁ 0 j.succ = M₂ 0 j.succ := fun j =>
      Fin.ext (congrArg (fun g : Fin s →₀ ℕ => g j) ha)
    have h00 : M₁ 0 0 = M₂ 0 0 := by
      have h1 := h1sum 0; have h2 := h2sum 0
      rw [Fin.sum_univ_succ] at h1 h2
      have hsums : (∑ j : Fin s, (M₁ 0 j.succ).1) = ∑ j : Fin s, (M₂ 0 j.succ).1 :=
        𝒩                rfl fun j _ => congrArg Fin.val (h0j j)
      ext; omega
    funext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact h00
    · exact h0j b
    · rw [h1sym a.succ 0, h2sym a.succ 0]; exact h0j a
    · exact congrArg (fun f : Fin s → Fin s → Fin (B + 1) => f a b) hsub
  · rintro ⟨⟨a, b⟩, Msub⟩ hp
    rw [𝒿               , 𝒜                , 𝒪                                      , 𝒜                ] at hp
    rcases hp with ⟨⟨hadd, hdeg_a⟩, ⟨_, hsym, hsum⟩⟩
    dsimp only at hadd hdeg_a hsym hsum
    have ha_sum : ∑ j : Fin s, a j ≤ r := by rwa [Finsupp.degree_eq_sum] at hdeg_a
    have h00_lt : r - ∑ j : Fin s, a j < B + 1 := by rw [hB_eq]; omega
    have ha_lt : ∀ j : Fin s, a j < B + 1 := fun j => by
      have h1 : a j ≤ ∑ i : Fin s, a i :=
        𝒾                    (f := fun i => a i) (fun _ _ => 𝓂           _) (𝒢               j)
      rw [hB_eq]; omega
    let M : Fin (s + 1) → Fin (s + 1) → Fin (B + 1) :=
      Fin.cases (Fin.cases ⟨r - ∑ j : Fin s, a j, h00_lt⟩ (fun j => ⟨a j, ha_lt j⟩))
        (fun i => Fin.cases ⟨a i, ha_lt i⟩ (fun j => Msub i j))
    refine ⟨M, ?_, ?_⟩
    · rw [𝒜                ]
      refine ⟨𝒢               _, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j <;> simp [M, hsym]
      · intro i
        refine Fin.cases ?_ (fun x => ?_) i
        · rw [Fin.sum_univ_succ]; simp [M]; omega
        · rw [Fin.sum_univ_succ]; simp [M, hsum x]
          have := congrArg (fun g : Fin s →₀ ℕ => g x) hadd; simp at this; exact this
    · refine Sigma.ext (Prod.ext ?_ ?_) (heq_of_eq ?_)
      · ext i; simp [M]
      · ext i
        have := congrArg (fun g : Fin s →₀ ℕ => g i) hadd
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, q28, M, Fin.cases_zero, Fin.cases_succ] at this ⊢
        omega
      · funext i j; simp [M]

/-- Extend a permutation `π : Perm (Fin s)` to `Fin N` (where `m + s = N`) by acting on `{m, ..., N - 1}`
and fixing `{0, ..., m - 1}`. -/
def q121 {m s N : ℕ} (hN : m + s = N) : Equiv.Perm (Fin s) →* Equiv.Perm (Fin N) where
  toFun π :=
    { toFun := fun i =>
        if h : i.1 < m then i
        else ⟨m + (π ⟨i.1 - m, by omega⟩).1, by have := (π ⟨i.1 - m, by omega⟩).2; omega⟩
      invFun := fun i =>
        if h : i.1 < m then i
        else ⟨m + (π.symm ⟨i.1 - m, by omega⟩).1, by have := (π.symm ⟨i.1 - m, by omega⟩).2; omega⟩
      left_inv := fun i => by
        by_cases h : i.1 < m
        · simp [h]
        · have hnot : ¬ m + (π ⟨i.1 - m, by omega⟩).1 < m := by omega
          simp only [h, hnot, dite_false]
          ext
          have hsub : (⟨m + (π ⟨i.1 - m, by omega⟩).1 - m, by have := (π ⟨i.1 - m, by omega⟩).2; omega⟩ : Fin s) =
              π ⟨i.1 - m, by omega⟩ := Fin.ext (show m + (π ⟨i.1 - m, by omega⟩).1 - m = (π ⟨i.1 - m, by omega⟩).1 by omega)
          dsimp
          rw [hsub, Equiv.symm_apply_apply]
          dsimp; omega
      right_inv := fun i => by
        by_cases h : i.1 < m
        · simp [h]
        · have hnot : ¬ m + (π.symm ⟨i.1 - m, by omega⟩).1 < m := by omega
          simp only [h, hnot, dite_false]
          ext
          have hsub : (⟨m + (π.symm ⟨i.1 - m, by omega⟩).1 - m, by have := (π.symm ⟨i.1 - m, by omega⟩).2; omega⟩ : Fin s) =
              π.symm ⟨i.1 - m, by omega⟩ := Fin.ext (show m + (π.symm ⟨i.1 - m, by omega⟩).1 - m = (π.symm ⟨i.1 - m, by omega⟩).1 by omega)
          dsimp
          rw [hsub, Equiv.apply_symm_apply]
          dsimp; omega }
  map_one' := by
    ext i
    change (if h : i.1 < m then i else ⟨m + ((1 : Equiv.Perm (Fin s)) ⟨i.1 - m, by omega⟩).1, _⟩).1 = i.1
    by_cases h : i.1 < m
    · simp [h]
    · simp only [h, dite_false, Equiv.Perm.coe_one, id_eq]; omega
  map_mul' π₁ π₂ := by
    ext i
    simp only [Equiv.Perm.coe_mul, 𝒻                  , Equiv.coe_fn_mk]
    by_cases h : i.1 < m
    · simp [h]
    · have hnot : ¬ m + (π₂ ⟨i.1 - m, by omega⟩).1 < m := by omega
      simp only [h, dite_false]
      rw [dif_neg hnot]
      dsimp only
      have hsub : (⟨m + (π₂ ⟨i.1 - m, by omega⟩).1 - m, by have := (π₂ ⟨i.1 - m, by omega⟩).2; omega⟩ : Fin s) =
          π₂ ⟨i.1 - m, by omega⟩ := Fin.ext (show m + (π₂ ⟨i.1 - m, by omega⟩).1 - m = (π₂ ⟨i.1 - m, by omega⟩).1 by omega)
      rw [hsub]

lemma q122 {m s N : ℕ} (hN : m + s = N) (π : Equiv.Perm (Fin s)) :
    Equiv.Perm.sign (q121 hN π) = Equiv.Perm.sign π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ x y hxy ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    let x' : Fin N := ⟨m + x.1, by have := x.2; omega⟩
    let y' : Fin N := ⟨m + y.1, by have := y.2; omega⟩
    have hne' : x' ≠ y' := fun h => hxy (Fin.ext (by have := congrArg Fin.val h; dsimp [x', y'] at this; omega))
    have hswap : q121 hN (Equiv.swap x y) = Equiv.swap x' y' := by
      ext z
      by_cases hz : z.1 < m
      · have hzx : z ≠ x' := fun h => by have := congrArg Fin.val h; dsimp [x'] at this; omega
        have hzy : z ≠ y' := fun h => by have := congrArg Fin.val h; dsimp [y'] at this; omega
        simp [q121, hz, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      · simp only [q121, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, hz, dite_false]
        by_cases hzx : z = x'
        · subst hzx
          have heq : (⟨m + x.1 - m, by have := x.2; omega⟩ : Fin s) = x := Fin.ext (show m + x.1 - m = x.1 by omega)
          dsimp [x', y']
          rw [heq, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hzy : z = y'
          · subst hzy
            have heq : (⟨m + y.1 - m, by have := y.2; omega⟩ : Fin s) = y := Fin.ext (show m + y.1 - m = y.1 by omega)
            dsimp [x', y']
            rw [heq, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have hnx : (⟨z.1 - m, by omega⟩ : Fin s) ≠ x := fun h => hzx (Fin.ext (by have := congrArg Fin.val h; dsimp [x'] at this ⊢; omega))
            have hny : (⟨z.1 - m, by omega⟩ : Fin s) ≠ y := fun h => hzy (Fin.ext (by have := congrArg Fin.val h; dsimp [y'] at this ⊢; omega))
            rw [Equiv.swap_apply_of_ne_of_ne hnx hny, Equiv.swap_apply_of_ne_of_ne hzx hzy]
            dsimp; omega
    rw [hswap, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hne']

/-- Part 4: Exact evaluation for Durfee square `1` (hooks). -/
lemma q123 (lam nu : YoungDiagram) (hle : lam ≤ nu)
    (hlam1 : durfeeSquare lam = 1) (hnu1 : durfeeSquare nu = 1) :
    ∑ mu ∈ diagramsOfCard (nu.card - lam.card), lrCoeff lam mu nu =
      if lam.rowLen 0 < nu.rowLen 0 ∧ lam.colLen 0 < nu.colLen 0 then 2 else 1 := by
  classical
  rcases q100 hlam1 with ⟨hlam_r0, hlam_c0, hlam_rows⟩
  rcases q100 hnu1 with ⟨hnu_r0, hnu_c0, hnu_rows⟩
  have hcol_le : lam.colLen 0 ≤ nu.colLen 0 := by
    have hmem : (lam.colLen 0 - 1, 0) ∈ lam := by
      rw [YoungDiagram.mem_iff_lt_colLen]; omega
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp (hle hmem)
    omega
  have hrow0_le : lam.rowLen 0 ≤ nu.rowLen 0 := by
    have hmem : (0, lam.rowLen 0 - 1) ∈ lam := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp (hle hmem)
    omega
  let N := nu.colLen 0
  let m := lam.colLen 0
  let r := nu.rowLen 0 - lam.rowLen 0
  let s := N - m
  have hms : m + s = N := 𝔩                 hcol_le
  rw [q99 lam nu N hcol_le le_rfl]
  -- Define the fixed-prefix subgroup `goodW = {w : Perm (Fin N) | ∀ i, i.1 < m → w i = i}`
  let goodW : Finset (Equiv.Perm (Fin N)) := 𝒞.filter           fun w => ∀ i : Fin N, i.1 < m → w i = i
  have hvanish : ∀ w ∈ 𝒞          , w ∉ goodW →
      (Equiv.Perm.sign w : ℤ) *
        (symNatMatCount N (fun i : Fin N =>
          ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
          ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ)) : ℤ) = 0 := by
    intro w _ hw
    simp only [goodW, 𝒜                , 𝒢              , true_and] at hw
    have hnotnonneg : ¬ ∀ i : Fin N, 0 ≤ ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
        ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ) := by
      intro hall
      apply hw
      have hind : ∀ t : ℕ, t < m → ∀ i : Fin N, i.1 = t → w i = i := by
        intro t
        induction t using 𝓹                       with
        | h t ih =>
          intro htm i hit
          let j := w.symm i
          have hj_bound : ((lam.rowLen (w j).1 + (N - 1 - (w j).1) : ℕ) : ℤ) ≤
              ((nu.rowLen j.1 + (N - 1 - j.1) : ℕ) : ℤ) := by
            have := hall j; omega
          simp only [j, Equiv.apply_symm_apply] at hj_bound
          by_cases ht0 : t = 0
          · have hi0 : i.1 = 0 := by omega
            by_contra hne
            have hj_ne0 : j.1 ≠ 0 := by
              intro hj0
              have : j = i := Fin.ext (hj0.trans hi0.symm)
              apply hne
              calc w i = w j := by rw [this]
                _ = i := w.apply_symm_apply i
            have hj_pos : 1 ≤ j.1 := by omega
            have hnu_j : nu.rowLen j.1 = 1 := hnu_rows j.1 hj_pos j.2
            rw [hi0, hnu_j] at hj_bound
            omega
          · have hj_ge : t ≤ j.1 := by
              by_contra hlt
              push Not at hlt
              have hjfix : w j = j := ih j.1 hlt (by omega) j rfl
              have heq : j = i := hjfix.symm.trans (w.apply_symm_apply i)
              have : j.1 = t := by rw [heq, hit]
              omega
            by_cases hjeq : j.1 = t
            · have : j = i := Fin.ext (hjeq.trans hit.symm)
              calc w i = w j := by rw [this]
                _ = i := w.apply_symm_apply i
            · have hj_gt : t < j.1 := by omega
              have hj_pos : 1 ≤ j.1 := by omega
              have ht_pos : 1 ≤ t := by omega
              have hnu_j : nu.rowLen j.1 = 1 := hnu_rows j.1 hj_pos j.2
              have hlam_i : lam.rowLen i.1 = 1 := hlam_rows i.1 (by omega) (by omega)
              rw [hnu_j, hlam_i] at hj_bound
              omega
      intro i him
      exact hind i.1 him i rfl
    unfold symNatMatCount
    rw [if_neg hnotnonneg]
    simp
  rw [← 𝓒                 (𝓧                  goodW) hvanish]
  -- Reindex `goodW` by `π : Perm (Fin s)` via `q121 hms`!
  have hsum_pi : (∑ w ∈ goodW, (Equiv.Perm.sign w : ℤ) *
        (symNatMatCount N (fun i : Fin N =>
          ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
          ((lam.rowLen (w i).1 + (N - 1 - (w i).1) : ℕ) : ℤ)) : ℤ)) =
      ∑ π : Equiv.Perm (Fin s), (Equiv.Perm.sign π : ℤ) *
        (symNatMatCount (s + 1) (Fin.cases (r : ℤ) (fun i : Fin s =>
          ((s - i.1 : ℕ) : ℤ) - ((s - 1 - (π i).1 : ℕ) : ℤ))) : ℤ) := by
    symm
    refine 𝓊              (fun π _ => q121 hms π) ?_ ?_ ?_ ?_
    · intro π _
      rw [𝒜                ]
      refine ⟨𝒢               _, fun i hi => ?_⟩
      simp [q121, hi]
    · intro π₁ _ π₂ _ h
      ext i
      have h1 := congrArg (fun σ : Equiv.Perm (Fin N) => (σ ⟨m + i.1, by have := i.2; omega⟩).1) h
      have hnot : ¬ m + i.1 < m := by omega
      simp only [q121, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, hnot, dite_false] at h1
      have hsub : (⟨m + i.1 - m, by have := i.2; omega⟩ : Fin s) = i :=
        Fin.ext (show m + i.1 - m = i.1 by omega)
      rw [hsub] at h1
      omega
    · intro w hw
      have hfix : ∀ i : Fin N, i.1 < m → w i = i := (𝒜.mp                 hw).2
      have hge_m : ∀ i : Fin N, m ≤ i.1 → m ≤ (w i).1 := by
        intro i hi
        by_contra hlt; push Not at hlt
        have := hfix (w i) hlt
        have heq := w.injective this
        omega
      have hge_m_s : ∀ i : Fin N, m ≤ i.1 → m ≤ (w.symm i).1 := by
        intro i hi
        by_contra hlt; push Not at hlt
        have := hfix (w.symm i) hlt
        rw [Equiv.apply_symm_apply] at this
        omega
      let π : Equiv.Perm (Fin s) :=
        { toFun := fun i => ⟨(w ⟨m + i.1, by have := i.2; omega⟩).1 - m, by
            have := i.2; have := (w ⟨m + i.1, by have := i.2; omega⟩).2; omega⟩
          invFun := fun i => ⟨(w.symm ⟨m + i.1, by have := i.2; omega⟩).1 - m, by
            have := i.2; have := (w.symm ⟨m + i.1, by have := i.2; omega⟩).2; omega⟩
          left_inv := fun i => by
            ext; dsimp
            have h1 := hge_m ⟨m + i.1, by have := i.2; omega⟩ (by dsimp; omega)
            have hcast : (⟨m + ((w ⟨m + i.1, by have := i.2; omega⟩).1 - m), by
              have := (w ⟨m + i.1, by have := i.2; omega⟩).2; omega⟩ : Fin N) =
                w ⟨m + i.1, by have := i.2; omega⟩ :=
              Fin.ext (show m + ((w ⟨m + i.1, by have := i.2; omega⟩).1 - m) = (w ⟨m + i.1, by have := i.2; omega⟩).1 by omega)
            rw [hcast, Equiv.symm_apply_apply]; dsimp; omega
          right_inv := fun i => by
            ext; dsimp
            have h1 := hge_m_s ⟨m + i.1, by have := i.2; omega⟩ (by dsimp; omega)
            have hcast : (⟨m + ((w.symm ⟨m + i.1, by have := i.2; omega⟩).1 - m), by
              have := (w.symm ⟨m + i.1, by have := i.2; omega⟩).2; omega⟩ : Fin N) =
                w.symm ⟨m + i.1, by have := i.2; omega⟩ :=
              Fin.ext (show m + ((w.symm ⟨m + i.1, by have := i.2; omega⟩).1 - m) = (w.symm ⟨m + i.1, by have := i.2; omega⟩).1 by omega)
            rw [hcast, Equiv.apply_symm_apply]; dsimp; omega }
      refine ⟨π, 𝒢               _, ?_⟩
      ext i
      by_cases hi : i.1 < m
      · simp [q121, hi, hfix i hi]
      · simp only [q121, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, hi, dite_false]
        dsimp [π]
        have hcast : (⟨m + (i.1 - m), by have := i.2; omega⟩ : Fin N) = i :=
          Fin.ext (show m + (i.1 - m) = i.1 by omega)
        rw [hcast]
        have h1 := hge_m i (by omega)
        omega
    · intro π _
      rw [q122]
      congr 2
      -- Apply `q119` with `emb : Fin (s + 1) ↪ Fin N` sending `0 ↦ 0` and `k.succ ↦ m + k`!
      let emb : Fin (s + 1) ↪ Fin N :=
        ⟨Fin.cases (motive := fun _ => Fin N) ⟨0, by omega⟩ (fun k : Fin s => ⟨m + k.1, by have := k.2; omega⟩), by
          intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => rfl
            | succ y =>
              simp only [Fin.cases_zero, Fin.cases_succ] at hab
              have hval := congrArg Fin.val hab; dsimp at hval; omega
          | succ x =>
            induction b using Fin.cases with
            | zero =>
              simp only [Fin.cases_zero, Fin.cases_succ] at hab
              have hval := congrArg Fin.val hab; dsimp at hval; omega
            | succ y =>
              simp only [Fin.cases_succ] at hab
              have hval := congrArg Fin.val hab; dsimp at hval
              exact congrArg Fin.succ (Fin.ext (by omega))⟩
      have hemb0 : emb 0 = ⟨0, by omega⟩ := rfl
      have hemb_succ : ∀ k : Fin s, emb k.succ = ⟨m + k.1, by have := k.2; omega⟩ := fun _ => rfl
      have hzero : ∀ i : Fin N, (∀ a : Fin (s + 1), emb a ≠ i) →
          ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
          ((lam.rowLen (q121 hms π i).1 + (N - 1 - (q121 hms π i).1) : ℕ) : ℤ) = 0 := by
        intro i hi
        have hi_ne0 : i.1 ≠ 0 := fun h0 => hi 0 (by rw [hemb0]; exact Fin.ext h0.symm)
        have hi_ltm : i.1 < m := by
          by_contra hge
          apply hi (Fin.succ ⟨i.1 - m, by have := i.2; omega⟩)
          rw [hemb_succ]; exact Fin.ext (show m + (i.1 - m) = i.1 by omega)
        have hfix_i : q121 hms π i = i := by simp [q121, hi_ltm]
        rw [hfix_i, hnu_rows i.1 (by omega) i.2, hlam_rows i.1 (by omega) hi_ltm, sub_self]
      have hrest := q119 emb
        (fun i : Fin N => ((nu.rowLen i.1 + (N - 1 - i.1) : ℕ) : ℤ) -
          ((lam.rowLen (q121 hms π i).1 + (N - 1 - (q121 hms π i).1) : ℕ) : ℤ))
        hzero
      rw [hrest]
      congr 1
      funext a
      refine Fin.cases ?_ (fun k => ?_) a
      · have h0_ltm : (0 : ℕ) < m := by omega
        have hfix0 : q121 hms π ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [q121, h0_ltm]
        simp only [𝒻                  , Fin.cases_zero]
        rw [hemb0, hfix0]
        dsimp [r]; omega
      · have hnot : ¬ m + k.1 < m := by omega
        simp only [𝒻                  , Fin.cases_succ]
        rw [hemb_succ]
        have heval : q121 hms π ⟨m + k.1, by have := k.2; omega⟩ =
            ⟨m + (π k).1, by have := (π k).2; omega⟩ := by
          ext
          simp only [q121, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, hnot, dite_false]
          have hsub : (⟨m + k.1 - m, by have := k.2; omega⟩ : Fin s) = k :=
            Fin.ext (show m + k.1 - m = k.1 by omega)
          rw [hsub]
        rw [heval]
        dsimp only
        have hnu_k : nu.rowLen (m + k.1) = 1 := hnu_rows (m + k.1) (by omega) (by omega)
        have hlam_k : lam.rowLen (m + (π k).1) = 0 := q3 (by omega)
        rw [hnu_k, hlam_k]
        have := k.2; have := (π k).2
        omega
  rw [hsum_pi]
  -- Split into `s = 0` vs `s = m' + 1`!
  cases hs_eq : s with
  | zero =>
    have hcond : ¬ (lam.rowLen 0 < nu.rowLen 0 ∧ lam.colLen 0 < nu.colLen 0) := by
      intro ⟨_, hc⟩; dsimp [s, N, m] at hs_eq; omega
    rw [if_neg hcond]
    have hperm : (∑ π : Equiv.Perm (Fin 0), (Equiv.Perm.sign π : ℤ) *
        (symNatMatCount 1 (Fin.cases (r : ℤ) (fun i : Fin 0 => ((0 - i.1 : ℕ) : ℤ) - ((0 - 1 - (π i).1 : ℕ) : ℤ))) : ℤ)) =
        (symNatMatCount 1 (fun _ => (r : ℤ)) : ℤ) := by
      rw [𝒳                    (1 : Equiv.Perm (Fin 0))]
      · simp only [map_one, Units.val_one, one_mul]
        congr 2; funext i; refine Fin.cases rfl (fun j => j.elim0) i
      · intro π _ hπ; exfalso; apply hπ; ext i; exact i.elim0
      · intro h; exact absurd (𝒢               1) h
    rw [hperm]
    unfold symNatMatCount
    rw [if_pos (fun _ => 𝓨                  r)]
    have hsing : (𝒞.filter           fun M : Fin 1 → Fin 1 → Fin ((∑ _ : Fin 1, ((r : ℤ)).toNat) + 1) =>
        (∀ i j, M i j = M j i) ∧ ∀ i, ∑ j, (M i j).1 = ((r : ℤ)).toNat) =
        {fun _ _ => ⟨r, by simp⟩} := by
      ext M
      simp only [𝒜                , 𝒢              , true_and, 𝓇                   ]
      constructor
      · rintro ⟨_, hsum⟩
        funext i j
        have hi : i = 0 := Fin.eq_zero i
        have hj : j = 0 := Fin.eq_zero j
        subst hi; subst hj
        ext; simpa using hsum 0
      · rintro rfl; exact ⟨fun _ _ => rfl, fun _ => by simp⟩
    dsimp only
    rw [hsing, 𝓼                    ]; rfl
  | succ m' =>
    -- Now `s = m' + 1 ≥ 1`! Cast to `ℚ` and use `q120` + `q96`!
    apply 𝔇                  (α := ℚ)
    rw [𝓜           ]
    let tgt : Fin (m' + 1) →₀ ℕ := q27 (fun i : Fin (m' + 1) => m' + 1 - i.1)
    have hsum_q : (∑ π : Equiv.Perm (Fin (m' + 1)),
          (((Equiv.Perm.sign π : ℤ) *
            (symNatMatCount (m' + 1 + 1) (Fin.cases (motive := fun _ => ℤ) (r : ℤ) (fun i : Fin (m' + 1) =>
              ((m' + 1 - i.1 : ℕ) : ℤ) - ((m' + 1 - 1 - (π i).1 : ℕ) : ℤ))) : ℤ) : ℤ) : ℚ)) =
        ∑ k ∈ 𝓑            (r + 1),
          MvPowerSeries.coeff tgt (q92 (m' + 1) (q101 (m' + 1) k) * q91 (m' + 1)) := by
      have hterm_pi : ∀ π : Equiv.Perm (Fin (m' + 1)),
          (((Equiv.Perm.sign π : ℤ) *
            (symNatMatCount (m' + 1 + 1) (Fin.cases (motive := fun _ => ℤ) (r : ℤ) (fun i : Fin (m' + 1) =>
              ((m' + 1 - i.1 : ℕ) : ℤ) - ((m' + 1 - 1 - (π i).1 : ℕ) : ℤ))) : ℤ) : ℤ) : ℚ) =
          ∑ k ∈ 𝓑            (r + 1),
            MvPowerSeries.coeff tgt
              (MvPowerSeries.monomial (q27 fun i => q6 (m' + 1) (π i)) (Equiv.Perm.sign π : ℚ) *
                (q92 (m' + 1) (q101 (m' + 1) k) * q86 (m' + 1))) := by
        intro π
        rw [𝓳           , Int.cast_natCast]
        by_cases hle_pi : q27 (fun i => q6 (m' + 1) (π i)) ≤ tgt
        · have he_eq : (Fin.cases (motive := fun _ => ℤ) (r : ℤ) (fun i : Fin (m' + 1) =>
              ((m' + 1 - i.1 : ℕ) : ℤ) - ((m' + 1 - 1 - (π i).1 : ℕ) : ℤ))) =
              Fin.cases (motive := fun _ => ℤ) (r : ℤ) (fun i : Fin (m' + 1) =>
                (((tgt - q27 (fun j => q6 (m' + 1) (π j))) i : ℕ) : ℤ)) := by
            funext a
            refine Fin.cases rfl (fun i => ?_) a
            have hi : q6 (m' + 1) (π i) ≤ tgt i := hle_pi i
            simp only [Fin.cases_succ, Finsupp.tsub_apply, tgt, q28, q6] at hi ⊢
            omega
          rw [he_eq, q120, 𝓍             ]
          refine 𝒩                rfl fun k _ => ?_
          rw [MvPowerSeries.coeff_monomial_mul, if_pos hle_pi]
        · have hnot : ¬ ∀ a : Fin (m' + 1 + 1), 0 ≤ Fin.cases (motive := fun _ => ℤ) (r : ℤ) (fun i : Fin (m' + 1) =>
              ((m' + 1 - i.1 : ℕ) : ℤ) - ((m' + 1 - 1 - (π i).1 : ℕ) : ℤ)) a := by
            intro hall; apply hle_pi; intro i
            have h1 := hall i.succ
            simp only [Fin.cases_succ] at h1
            simp only [tgt, q28, q6]
            omega
          unfold symNatMatCount
          rw [if_neg hnot]
          simp only [Nat.cast_zero, mul_zero]
          symm
          refine 𝒱                  fun k _ => ?_
          rw [MvPowerSeries.coeff_monomial_mul, if_neg hle_pi]
      rw [𝒩                rfl fun π _ => hterm_pi π, 𝔊              ]
      refine 𝒩                rfl fun k _ => ?_
      rw [← map_sum, ← 𝓩             , q96 (m' + 1)]
      congr 1
      have hvand_sum : (∑ π : Equiv.Perm (Fin (m' + 1)),
            MvPowerSeries.monomial (q27 fun i => q6 (m' + 1) (π i)) (Equiv.Perm.sign π : ℚ)) =
          q92 (m' + 1) (vandermonde (m' + 1)) := by
        rw [q13, q11, map_sum]
        refine 𝒩                rfl fun π _ => ?_
        rw [q29 (α := fun i => q6 (m' + 1) (π i)), 𝓛                         ,
          smul_eq_mul, mul_one]
        ext f
        rw [q93, 𝒶                          , MvPowerSeries.coeff_monomial]
        by_cases h : f = q27 (fun i => q6 (m' + 1) (π i))
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hvand_sum]
      ring
    rw [hsum_q, 𝒩                rfl fun k _ => q118 m' k]
    by_cases hr0 : r = 0
    · have hcond : ¬ (lam.rowLen 0 < nu.rowLen 0 ∧ lam.colLen 0 < nu.colLen 0) := by
        intro ⟨hr, _⟩; dsimp [r] at hr0; omega
      rw [if_neg hcond, hr0, 𝕬                   ]
      norm_num
    · have hcond : lam.rowLen 0 < nu.rowLen 0 ∧ lam.colLen 0 < nu.colLen 0 := by
        dsimp [r, s, N, m] at hr0 hs_eq; omega
      rw [if_pos hcond]
      have hge1 : 1 ≤ r := by omega
      have hsum2 : (∑ k ∈ 𝓑            (r + 1), if k ≤ 1 then (1 : ℚ) else 0) = 2 := by
        have hsub : ({0, 1} : Finset ℕ) ⊆ 𝓑            (r + 1) := by
          intro x hx; simp only [𝓪                , 𝓇                   ] at hx
          rw [𝓗               ]; omega
        rw [← 𝓒                 hsub]
        · rw [𝕭               (by decide : (0 : ℕ) ≠ 1)]; norm_num
        · intro x _ hnot
          simp only [𝓪                , 𝓇                   , not_or] at hnot
          rw [if_neg (by omega)]
      rw [hsum2]; norm_num

end OMA.P_mo_415664

theorem OMA.solution : type_of% @OMA.S_mo_415664.main :=
  ⟨OMA.P_mo_415664.q64,
   OMA.P_mo_415664.q65,
   OMA.P_mo_415664.q99,
   OMA.P_mo_415664.q73,
   OMA.P_mo_415664.q123⟩
