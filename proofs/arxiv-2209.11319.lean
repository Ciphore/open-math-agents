import OMAStatements.S_arxiv_2209_11319
open Finset renaming mem_filter → 𝒜,univ → 𝒝,mem_univ → 𝒞,mem_sdiff → 𝒡,sum_const → 𝒢,sum_le_sum → 𝒣,mem_erase → 𝒤,disjoint_left → 𝒥,mem_biUnion → 𝒦,mem_union_left → 𝒨,sum_congr → 𝒩,card_sdiff_add_card_eq_card → 𝒪,mem_union_right → 𝒭,card_biUnion → 𝒯,range → 𝒰,mem_powersetCard → 𝒲,card_union_le → 𝒳,card_le_card → 𝒴,card_bij → 𝒸,mem_image → 𝒹,filter_subset → 𝒺,card_erase_add_one → 𝒻,card_univ → 𝒼,add_sum_erase → 𝒾,card_filter_le → 𝒿,card_erase_of_mem → 𝓀,notMem_empty → 𝓄,mem_sigma → 𝓅,mem_range → 𝓆,card_le_two → 𝓇,card_filter → 𝓈,mul_sum → 𝓉,card_sigma → 𝓊,card_eq_zero → 𝓋,sum_mul → 𝓎,insert_erase → 𝓓,sum_eq_zero → 𝓖,sum_add_distrib → 𝓗,mem_insert → 𝓙,card_sdiff_of_subset → 𝓚,single_le_sum → 𝓛,mem_union → 𝓜,card_powersetCard → 𝓥,subset_univ → 𝓦,prod_mul_distrib → 𝓧,mem_map → 𝓩,prod_congr → 𝓪,mem_insert_self → 𝓫,mul_prod_erase → 𝓯,mem_singleton → 𝓰,card_insert_of_notMem → 𝓱,sdiff_subset → 𝓳,erase_insert → 𝓴,Ico → 𝓶,filter_eq_empty_iff → 𝓷,erase_subset_erase → 𝓸,prod_const → 𝓹,sum_comm → 𝓾,subset_sdiff → 𝔁,prod_le_prod → 𝔂,erase_subset → 𝔃,card_le_univ → 𝔄,mem_product → 𝔆,eq_empty_iff_forall_notMem → 𝔈,not_nonempty_iff_eq_empty → 𝔉,sum_union → 𝔌,sum_empty → 𝔍,mem_inter → 𝔎,card_image_of_injective → 𝔏,card_fin → 𝔐,sum_range_add_sum_Ico → 𝔑,card_le_card_of_injOn → 𝔒,sum_le_sum_of_subset → 𝔓,prod_pow_eq_pow_sum → 𝔔,abs_sum_le_sum_abs → 𝔕,mem_image_of_mem → 𝔖,exists_max_image → 𝔗,sum_sub_distrib → 𝔛,prod_coe_sort → 𝔞,sum_ite_eq' → 𝔡,sum_biUnion → 𝔢,sum_nonneg → 𝔦,prod_union → 𝔧,prod_pos → 𝔪,card_map → 𝔫,mem_coe → 𝔬,mem_Ico → 𝔭,le_sup → 𝔮,union_sdiff_of_subset → 𝔿,sum_le_sum_of_subset_of_nonneg → 𝕀,sum_insert → 𝕁,sum_bij → 𝕂,range_mono → 𝕃,prod_insert → 𝕄,prod_eq_one → 𝕅,prod_bij → 𝕆,notMem_erase → 𝕇,mem_insert_of_mem → 𝕈,mem_Icc → 𝕉,induction_on → 𝕊,eq_empty_or_nonempty → 𝕌,disjoint_sdiff → 𝕍,card_product → 𝕎,card_pos → 𝕏,card_pair → 𝕐,card_eq_sum_ones → 𝕑,card_biUnion_le → 𝕒,biUnion_empty → 𝕓,Icc → 𝕔
open Fintype renaming mem_piFinset → 𝒽,card_fin → 𝓒,card_piFinset → 𝓘,piFinset → 𝓭,card_coe → 𝓮,card → 𝔇,sum_prod_type → 𝔙,equivOfCardEq → 𝔚,prod_prod_type → 𝔸,card_prod → 𝔹,card_pi → 𝔺,card_equiv → 𝔾
open Function renaming update → 𝒵,onFun → 𝒶,Involutive → 𝓑,Injective → 𝓵,Bijective → 𝔝,RightInverse → 𝔶,LeftInverse → 𝔷
open Nat renaming mul_le_mul_right → 𝒠,mul_le_mul_left → 𝒧,cast_nonneg → 𝒬,le_of_mul_le_mul_left → 𝒱,pow_le_pow_left → 𝒷,factorial_mul_pow_le_factorial → 𝓁,exists_eq_add_of_le → 𝓃,zero_le → 𝓌,pow_add → 𝓍,le_div_iff_mul_le → 𝓏,add_le_add_right → 𝓐,add_le_add → 𝓔,pow_pos → 𝓠,mul_le_mul → 𝓡,mul_div_le → 𝓢,div_add_mod → 𝓨,cast_sub → 𝓬,mul_pow → 𝓲,add_one_mul_choose_eq → 𝓺,mul_pos → 𝓻,le_succ → 𝓼,factorial_pos → 𝓽,mod_lt → 𝓿,lt_succ_iff → 𝔀,choose_mul_factorial_mul_factorial → 𝔅,sub_add_cancel → 𝔊,factorial_succ → 𝔋,eq_of_mul_eq_mul_left → 𝔘,factorial → 𝔜,sub_eq_zero_of_le → 𝔟,pow_mul → 𝔣,pow_le_pow_right → 𝔥,add_le_add_left → 𝔨,eq_zero_or_pos → 𝔩,pow_succ' → 𝔯,cast_sum → 𝔰,cast_mul → 𝔱,sub_le → 𝔴,cast → 𝔵
open Real renaming exp → 𝓂,one_le_exp → 𝕕,exp_pos → 𝕖,exp_neg → 𝕗,exp_bound → 𝕘,dist_eq → 𝕙
open Set renaming PairwiseDisjoint → 𝓣,ncard_coe_finset → 𝔤


open Filter
open scoped BigOperators Topology

namespace OMA.P_arxiv_2209_11319

open OMA.S_arxiv_2209_11319

/-! ## Section 1: Basic finite sets, pair-transitivity, and exact expectation -/

section BasicDefs

/-- Finite set of all perfect matchings of `K_{r × c}`. -/
noncomputable def NAll (r c : ℕ) : Finset (Partners r c) := by
  classical exact 𝒝.filter           IsMatching

/-- Number of vertices where `f` agrees with `M`. -/
noncomputable def agreeVerts {r c : ℕ} (M f : Partners r c) : ℕ := by
  classical exact (𝒝.filter           fun v : Vertex r c => f v = M v).card

/-- Matchings sharing exactly `k` edges (`2 * k` vertices) with `M`. -/
noncomputable def NK {r c : ℕ} (M : Partners r c) (k : ℕ) : Finset (Partners r c) := by
  classical exact (NAll r c).filter fun f => agreeVerts M f = 2 * k

private lemma mem_NAll {r c : ℕ} {f : Partners r c} :
    f ∈ NAll r c ↔ IsMatching f := by
  classical simp [NAll]

private lemma mem_NK {r c : ℕ} {M f : Partners r c} {k : ℕ} :
    f ∈ NK M k ↔ IsMatching f ∧ agreeVerts M f = 2 * k := by
  classical simp [NK, NAll]

private lemma NAll_card_eq_ncard (r c : ℕ) :
    (NAll r c).card = {f : Partners r c | IsMatching f}.ncard := by
  classical
  rw [← 𝔤                    (NAll r c)]
  congr 1
  ext f
  simp [NAll]

private lemma NK_zero_card_eq_ncard {r c : ℕ} (M : Partners r c) :
    (NK M 0).card = {f : Partners r c | IsMatching f ∧ ∀ v, f v ≠ M v}.ncard := by
  classical
  rw [← 𝔤                    (NK M 0)]
  congr 1
  ext f
  simp only [𝔬             , mem_NK, Set.mem_ofPred_eq, mul_zero, agreeVerts,
    𝓋                  , 𝓷                         , 𝒞              , true_implies]

private lemma avoidance_eq_div {r c : ℕ} (M : Partners r c) :
    avoidance M = ((NK M 0).card : ℝ) / ((NAll r c).card : ℝ) := by
  rw [avoidance, NK_zero_card_eq_ncard, NAll_card_eq_ncard]

private lemma matching_ne_self {r c : ℕ} {f : Partners r c} (hf : IsMatching f) (v : Vertex r c) :
    f v ≠ v := by
  intro h
  exact hf.2 v (congrArg Prod.fst h)

private lemma matching_bijective {r c : ℕ} {f : Partners r c} (hf : IsMatching f) :
    𝔝                  f :=
  hf.1.bijective

private lemma matching_injective {r c : ℕ} {f : Partners r c} (hf : IsMatching f) :
    𝓵                  f :=
  hf.1.injective

private lemma agreeVerts_even {r c : ℕ} {M f : Partners r c}
    (hM : IsMatching M) (hf : IsMatching f) : Even (agreeVerts M f) := by
  classical
  let S : Finset (Vertex r c) := 𝒝.filter           fun v => f v = M v
  change Even S.card
  have hS_inv : ∀ v ∈ S, M v ∈ S := by
    intro v hv
    have hfv : f v = M v := (𝒜.mp                 hv).2
    refine 𝒜.mpr                 ⟨𝒞               _, ?_⟩
    have h1 : f (M v) = v := by rw [← hfv, hf.1 v]
    rw [h1, hM.1 v]
  -- Partition `S` into unordered pairs `{v, M v}` via an involution with no fixed points.
  have hcard : ∀ (A : Finset (Vertex r c)),
      (∀ v ∈ A, M v ∈ A) → Even A.card := by
    intro A
    induction hsz : A.card using Nat.strong_induction_on generalizing A with
    | _ m ih =>
      intro hclosed
      rcases 𝕌                           A with rfl | ⟨v, hv⟩
      · rw [← hsz]; exact ⟨0, by simp⟩
      · have hMv : M v ∈ A := hclosed v hv
        have hne : M v ≠ v := matching_ne_self hM v
        let A' := (A.erase v).erase (M v)
        have hA'_closed : ∀ x ∈ A', M x ∈ A' := by
          intro x hx
          have hx1 := 𝒤.mp                hx
          have hx2 := 𝒤.mp                hx1.2
          refine 𝒤.mpr                ⟨?_, 𝒤.mpr                ⟨?_, hclosed x hx2.2⟩⟩
          · intro h; exact hx2.1 (matching_injective hM h)
          · intro h; exact hx1.1 (by rw [← h, hM.1 x])
        have hA'_card : A'.card + 2 = A.card := by
          have h1 : M v ∈ A.erase v := 𝒤.mpr                ⟨hne, hMv⟩
          have h2 : A'.card + 1 = (A.erase v).card := 𝒻                         h1
          have h3 : (A.erase v).card + 1 = A.card := 𝒻                         hv
          omega
        obtain ⟨k, hk⟩ := ih A'.card (by omega) A' rfl hA'_closed
        exact ⟨k + 1, by omega⟩
  exact hcard S hS_inv

private lemma agreeVerts_le {r c : ℕ} (M f : Partners r c) :
    agreeVerts M f ≤ r * c := by
  classical
  calc
    agreeVerts M f ≤ (𝒝           : Finset (Vertex r c)).card := 𝒿                     _ _
    _ = r * c := by simp [Vertex]

private lemma NAll_card_eq_sum_NK {r c n : ℕ} (hrc : r * c = 2 * n)
    {M : Partners r c} (hM : IsMatching M) :
    (NAll r c).card = ∑ k ∈ 𝒰            (n + 1), (NK M k).card := by
  classical
  have hpart : NAll r c = (𝒰            (n + 1)).biUnion (NK M) := by
    ext f
    simp only [𝒦                 , 𝓆               , mem_NAll, mem_NK]
    constructor
    · intro hf
      obtain ⟨k, hk⟩ := agreeVerts_even hM hf
      have hle : agreeVerts M f ≤ 2 * n := hrc ▸ agreeVerts_le M f
      exact ⟨k, by omega, hf, by omega⟩
    · rintro ⟨_, _, hf, _⟩; exact hf
  have hdisj : 𝓣                    (𝒰            (n + 1) : Set ℕ) (NK M) := by
    intro k₁ _ k₂ _ hne
    rw [𝒶             , 𝒥                   ]
    intro f h1 h2
    have e1 := (mem_NK.mp h1).2
    have e2 := (mem_NK.mp h2).2
    exact hne (by omega)
  rw [hpart, 𝒯                   hdisj]

private lemma sum_agreeVerts_eq_two_mul_sum_NK {r c n : ℕ} (hrc : r * c = 2 * n)
    {M : Partners r c} (hM : IsMatching M) :
    ∑ f ∈ NAll r c, agreeVerts M f = 2 * ∑ k ∈ 𝒰            (n + 1), k * (NK M k).card := by
  classical
  have hpart : NAll r c = (𝒰            (n + 1)).biUnion (NK M) := by
    ext f
    simp only [𝒦                 , 𝓆               , mem_NAll, mem_NK]
    constructor
    · intro hf
      obtain ⟨k, hk⟩ := agreeVerts_even hM hf
      have hle : agreeVerts M f ≤ 2 * n := hrc ▸ agreeVerts_le M f
      exact ⟨k, by omega, hf, by omega⟩
    · rintro ⟨_, _, hf, _⟩; exact hf
  have hdisj : 𝓣                    (𝒰            (n + 1) : Set ℕ) (NK M) := by
    intro k₁ _ k₂ _ hne
    rw [𝒶             , 𝒥                   ]
    intro f h1 h2
    have e1 := (mem_NK.mp h1).2
    have e2 := (mem_NK.mp h2).2
    exact hne (by omega)
  rw [hpart, 𝔢                  hdisj, 𝓉             ]
  refine 𝒩                rfl fun k _ => ?_
  have hconst : ∑ f ∈ NK M k, agreeVerts M f = ∑ _f ∈ NK M k, (2 * k) :=
    𝒩                rfl fun f hf => (mem_NK.mp hf).2
  rw [hconst, 𝒢               , smul_eq_mul]
  ring

/-- Given two ordered pairs of distinct elements in `Fin r`, there is a permutation mapping the
first pair to the second. -/
private lemma exists_perm_pair {r : ℕ} {a b a' b' : Fin r} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin r), σ a = a' ∧ σ b = b' := by
  let σ₁ := Equiv.swap a a'
  let b₁ := σ₁ b
  have hb₁ : b₁ ≠ a' := by
    intro h
    exact hab (σ₁.injective ((Equiv.swap_apply_left a a').trans h.symm))
  let σ := Equiv.swap b₁ b' * σ₁
  refine ⟨σ, ?_, ?_⟩
  · change Equiv.swap b₁ b' (σ₁ a) = a'
    rw [Equiv.swap_apply_left a a']
    exact Equiv.swap_apply_of_ne_of_ne hb₁.symm hab'
  · change Equiv.swap b₁ b' b₁ = b'
    exact Equiv.swap_apply_left b₁ b'

/-- Pair-transitivity of `K_{r × c}`: the number of matchings sending `u` to `v` is the same for
every pair `(u, v)` with `u.1 ≠ v.1`. -/
private lemma card_matchings_pair_eq {r c : ℕ} {u v u' v' : Vertex r c}
    (huv : u.1 ≠ v.1) (huv' : u'.1 ≠ v'.1) :
    ((NAll r c).filter fun f => f u = v).card = ((NAll r c).filter fun f => f u' = v').card := by
  classical
  obtain ⟨σ, hσu, hσv⟩ := exists_perm_pair huv huv'
  let τ_col : Fin r → Equiv.Perm (Fin c) := fun i =>
    if i = u.1 then Equiv.swap u.2 u'.2
    else if i = v.1 then Equiv.swap v.2 v'.2
    else Equiv.refl _
  let τ : Equiv.Perm (Vertex r c) :=
    { toFun := fun w => (σ w.1, τ_col w.1 w.2)
      invFun := fun w => (σ.symm w.1, (τ_col (σ.symm w.1)).symm w.2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  have hτ_fst : ∀ w : Vertex r c, (τ w).1 = σ w.1 := fun _ => rfl
  have hτu : τ u = u' := by
    apply Prod.ext
    · exact hσu
    · change τ_col u.1 u.2 = u'.2
      simp [τ_col]
  have hτv : τ v = v' := by
    apply Prod.ext
    · exact hσv
    · change τ_col v.1 v.2 = v'.2
      simp [τ_col, huv.symm]
  let conj (f : Partners r c) : Partners r c := fun w => τ (f (τ.symm w))
  refine 𝒸               (fun f _ => conj f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfM, hfuv⟩ := 𝒜.mp                 hf
    rw [mem_NAll] at hfM
    rw [𝒜                , mem_NAll]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro w; simp [conj, hfM.1 (τ.symm w)]
    · intro w
      change σ (f (τ.symm w)).1 ≠ w.1
      intro heq
      have h1 : (f (τ.symm w)).1 = σ.symm w.1 := by
        rw [← heq, σ.symm_apply_apply]
      have h2 : (τ.symm w).1 = σ.symm w.1 := rfl
      exact hfM.2 (τ.symm w) (h1.trans h2.symm)
    · change τ (f (τ.symm u')) = v'
      have : τ.symm u' = u := τ.symm_apply_eq.mpr hτu.symm
      rw [this, hfuv, hτv]
  · intro f₁ _ f₂ _ hEq
    funext w
    have := congrFun hEq (τ w)
    simp only [conj, Equiv.symm_apply_apply] at this
    exact τ.injective this
  · intro g hg
    obtain ⟨hgM, hguv⟩ := 𝒜.mp                 hg
    rw [mem_NAll] at hgM
    let f : Partners r c := fun w => τ.symm (g (τ w))
    refine ⟨f, ?_, ?_⟩
    · rw [𝒜                , mem_NAll]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro w; simp [f, hgM.1 (τ w)]
      · intro w
        change σ.symm (g (τ w)).1 ≠ w.1
        intro heq
        have h1 : (g (τ w)).1 = σ w.1 := by
          rw [← heq, σ.apply_symm_apply]
        exact hgM.2 (τ w) h1
      · change τ.symm (g (τ u)) = v
        rw [hτu, hguv]
        exact τ.symm_apply_eq.mpr hτv.symm
    · funext w; simp [conj, f]

/-- Exact double-counting expectation identity in `ℕ`:
`2 * (r - 1) * ∑ k, k * |NK M k| = r * |NAll r c|`. -/
private lemma exact_expectation_nat {r c n : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) (hrc : r * c = 2 * n)
    {M : Partners r c} (hM : IsMatching M) :
    2 * (r - 1) * ∑ k ∈ 𝒰            (n + 1), k * (NK M k).card = r * (NAll r c).card := by
  classical
  let v0 : Vertex r c := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let w0 : Vertex r c := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hvw0 : v0.1 ≠ w0.1 := by intro h; have := congrArg Fin.val h; dsimp [v0, w0] at this; omega
  let m0 : ℕ := ((NAll r c).filter fun f => f v0 = w0).card
  have hpair : ∀ u v : Vertex r c, u.1 ≠ v.1 →
      ((NAll r c).filter fun f => f u = v).card = m0 := fun u v huv =>
    card_matchings_pair_eq huv hvw0
  -- Sum 1: over all ordered pairs `(u, v)` with `u.1 ≠ v.1`
  let Pairs : Finset (Vertex r c × Vertex r c) :=
    𝒝.filter           fun p => p.1.1 ≠ p.2.1
  have hPairs_card : Pairs.card = r * c * ((r - 1) * c) := by
    have hfiber : ∀ u : Vertex r c,
        (𝒝.filter           fun v : Vertex r c => u.1 ≠ v.1).card = (r - 1) * c := by
      intro u
      have hEq : (𝒝.filter           fun v : Vertex r c => u.1 ≠ v.1) =
          (𝒝.erase           u.1) ×ˢ (𝒝           : Finset (Fin c)) := by
        ext v; simp [ne_comm]
      rw [hEq, 𝕎                  , 𝓀                        (𝒞               _),
        𝔐              , 𝔐              ]
    have hsum : Pairs.card = ∑ u : Vertex r c,
        (𝒝.filter           fun v : Vertex r c => u.1 ≠ v.1).card := by
      rw [𝕑                      ]
      have : Pairs = 𝒝.biUnion           (fun u : Vertex r c =>
          (𝒝.filter           fun v : Vertex r c => u.1 ≠ v.1).map
            ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨u, v⟩
        simp only [Pairs, 𝒜                , 𝒞              , true_and, 𝒦                 ,
          𝓩             ]
        constructor
        · intro h; exact ⟨u, v, h, rfl⟩
        · rintro ⟨u', v', h, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact h
      rw [this, 𝔢                 ]
      · refine 𝒩                rfl fun u _ => by simp
      · intro u₁ _ u₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro p h1 h2
        simp only [𝓩             , 𝒜                ] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, hEq⟩ := h2
        exact hne (Prod.mk.inj hEq).1.symm
    rw [hsum]
    simp_rw [hfiber]
    rw [𝒢               , 𝒼               , smul_eq_mul]
    simp [Vertex]
  have htotal1 : ∑ f ∈ NAll r c, (Pairs.filter fun p => f p.1 = p.2).card =
      r * c * (NAll r c).card := by
    have hconst : ∀ f ∈ NAll r c, (Pairs.filter fun p => f p.1 = p.2).card = r * c := by
      intro f hf
      rw [mem_NAll] at hf
      have hbij : (Pairs.filter fun p => f p.1 = p.2).card =
          (𝒝           : Finset (Vertex r c)).card := by
        symm
        refine 𝒸               (fun u _ => (u, f u)) ?_ ?_ ?_
        · intro u _
          exact 𝒜.mpr                
            ⟨𝒜.mpr                 ⟨𝒞               _, (hf.2 u).symm⟩, rfl⟩
        · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp
          obtain ⟨_, hfp⟩ := 𝒜.mp                 hp
          exact ⟨p.1, 𝒞               _, Prod.ext rfl hfp⟩
      rw [hbij]; simp [Vertex]
    rw [𝒩                rfl hconst, 𝒢               , smul_eq_mul, mul_comm]
  have htotal2 : ∑ f ∈ NAll r c, (Pairs.filter fun p => f p.1 = p.2).card =
      Pairs.card * m0 := by
    simp_rw [𝓈                 ]
    rw [𝓾              ]
    have hconst : ∀ p ∈ Pairs, (∑ f ∈ NAll r c, if f p.1 = p.2 then 1 else 0) = m0 := by
      intro p hp
      rw [← 𝓈                 ]
      exact hpair p.1 p.2 (𝒜.mp                 hp).2
    rw [𝒩                rfl hconst, 𝒢               , smul_eq_mul]
  have hm0_rel : (r - 1) * c * m0 = (NAll r c).card := by
    have h1 : r * c * ((r - 1) * c) * m0 = r * c * (NAll r c).card := by
      rw [← hPairs_card, ← htotal2, htotal1]
    have hrc_pos : 0 < r * c := 𝓻           (by omega) (by omega)
    exact 𝔘                         hrc_pos (by linarith)
  -- Sum 2: over `(u, M u)`
  have hsumM : ∑ f ∈ NAll r c, agreeVerts M f = r * c * m0 := by
    simp only [agreeVerts, 𝓈                 ]
    rw [𝓾              ]
    have hconst : ∀ u : Vertex r c, (∑ f ∈ NAll r c, if f u = M u then 1 else 0) = m0 := by
      intro u
      rw [← 𝓈                 ]
      exact hpair u (M u) (hM.2 u).symm
    rw [𝒩                rfl (fun u _ => hconst u), 𝒢               , 𝒼               , smul_eq_mul]
    simp [Vertex]
  rw [sum_agreeVerts_eq_two_mul_sum_NK hrc hM] at hsumM
  have hmul : c * (2 * (r - 1) * ∑ k ∈ 𝒰            (n + 1), k * (NK M k).card) =
      c * (r * (NAll r c).card) := by
    calc
      c * (2 * (r - 1) * ∑ k ∈ 𝒰            (n + 1), k * (NK M k).card)
          = (r - 1) * c * (2 * ∑ k ∈ 𝒰            (n + 1), k * (NK M k).card) := by ring
      _ = (r - 1) * c * (r * c * m0) := by rw [hsumM]
      _ = c * (r * ((r - 1) * c * m0)) := by ring
      _ = c * (r * (NAll r c).card) := by rw [hm0_rel]
  exact 𝔘                         (by omega) hmul

/-- Elementary Markov tail bound in `ℕ`: for any `K < n`,
`(K + 1) * ∑_{k = K+1}^n |NK M k| ≤ |NAll r c|`. -/
private lemma markov_tail_nat {r c n : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) (hrc : r * c = 2 * n)
    {M : Partners r c} (hM : IsMatching M) (K : ℕ) :
    (K + 1) * ((NAll r c).card - ∑ k ∈ 𝒰            (K + 1), (NK M k).card) ≤
      (NAll r c).card := by
  have hexp := exact_expectation_nat hr hc hrc hM
  have hle_all : ∑ k ∈ 𝒰            (n + 1), k * (NK M k).card ≤ (NAll r c).card := by
    have h2 : r ≤ 2 * (r - 1) := by omega
    have h3 : r * (NAll r c).card ≤ 2 * (r - 1) * (NAll r c).card :=
      𝒠                    _ h2
    have hpos : 0 < 2 * (r - 1) := by omega
    exact 𝒱                         (hexp.symm ▸ h3) hpos
  by_cases hKn : K ≤ n
  · have hsum_split :
        ∑ k ∈ 𝒰            (n + 1), (NK M k).card =
          (∑ k ∈ 𝒰            (K + 1), (NK M k).card) +
          ∑ k ∈ 𝓶          (K + 1) (n + 1), (NK M k).card := by
      rw [← 𝔑                            _ (by omega : K + 1 ≤ n + 1)]
    have hdiff : (NAll r c).card - ∑ k ∈ 𝒰            (K + 1), (NK M k).card =
        ∑ k ∈ 𝓶          (K + 1) (n + 1), (NK M k).card := by
      rw [NAll_card_eq_sum_NK hrc hM, hsum_split]
      omega
    rw [hdiff, 𝓉             ]
    calc
      ∑ k ∈ 𝓶          (K + 1) (n + 1), (K + 1) * (NK M k).card
          ≤ ∑ k ∈ 𝓶          (K + 1) (n + 1), k * (NK M k).card :=
            𝒣                 fun k hk =>
              𝒠                    _ (𝔭.mp              hk).1
      _ ≤ ∑ k ∈ 𝒰            (n + 1), k * (NK M k).card := by
            rw [← 𝔑                            _ (by omega : K + 1 ≤ n + 1)]
            exact Nat.le_add_left _ _
      _ ≤ (NAll r c).card := hle_all
  · have hsub : 𝒰            (n + 1) ⊆ 𝒰            (K + 1) :=
      𝕃                 (by omega)
    have hle : (NAll r c).card ≤ ∑ k ∈ 𝒰            (K + 1), (NK M k).card := by
      rw [NAll_card_eq_sum_NK hrc hM]
      exact 𝔓                           hsub
    have : (NAll r c).card - ∑ k ∈ 𝒰            (K + 1), (NK M k).card = 0 :=
      𝔟                     hle
    rw [this, mul_zero]
    exact 𝓌           _

end BasicDefs

/-! ## Section 2: Three-edge switching bijection (Regime A and Regime B) -/

section SwitchBijection

/-- Forward 3-edge switch replacing `{x, P x}, {y, P y}, {z, P z}` with
`{x, P y}, {y, P z}, {z, P x}`. -/
def fwdSwitch {r c : ℕ} (P : Partners r c) (x y z : Vertex r c) (v : Vertex r c) : Vertex r c :=
  if v = x then P y
  else if v = P y then x
  else if v = y then P z
  else if v = P z then y
  else if v = z then P x
  else if v = P x then z
  else P v

/-- Backward 3-edge switch replacing `{x, Q x}, {y, Q y}, {z, Q z}` with
`{x, Q z}, {y, Q x}, {z, Q y}`. -/
def bwdSwitch {r c : ℕ} (Q : Partners r c) (x y z : Vertex r c) (v : Vertex r c) : Vertex r c :=
  if v = x then Q z
  else if v = Q z then x
  else if v = y then Q x
  else if v = Q x then y
  else if v = z then Q y
  else if v = Q y then z
  else Q v

/-- Six vertices are pairwise distinct. -/
def SixDistinct {α : Type*} (a₁ a₂ a₃ a₄ a₅ a₆ : α) : Prop :=
  (a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₁ ≠ a₅ ∧ a₁ ≠ a₆) ∧
  (a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₂ ≠ a₅ ∧ a₂ ≠ a₆) ∧
  (a₃ ≠ a₄ ∧ a₃ ≠ a₅ ∧ a₃ ≠ a₆) ∧
  (a₄ ≠ a₅ ∧ a₄ ≠ a₆) ∧
  (a₅ ≠ a₆)

private lemma fwdSwitch_involutive {r c : ℕ} {P : Partners r c} {x y z : Vertex r c}
    (hP : 𝓑                   P) (h6 : SixDistinct x (P x) y (P y) z (P z)) :
    𝓑                   (fwdSwitch P x y z) := by
  unfold SixDistinct at h6
  rcases h6 with ⟨⟨hxPx, hxy, hxPy, hxz, hxPz⟩, ⟨hPxy, hPxPy, hPxz, hPxPz⟩,
    ⟨hyPy, hyz, hyPz⟩, ⟨hPyz, hPyPz⟩, hzPz⟩
  intro v
  unfold fwdSwitch
  by_cases h1 : v = x
  · subst h1; simp [hxPy.symm]
  · by_cases h2 : v = P y
    · subst h2; simp [hxPy.symm]
    · by_cases h3 : v = y
      · subst h3; simp [hxy.symm, hyPy, hyPz.symm, hPyPz.symm, hxPz.symm]
      · by_cases h4 : v = P z
        · subst h4; simp [hxPz.symm, hPyPz.symm, hyPz.symm, hxy.symm, hyPy]
        · by_cases h5 : v = z
          · subst h5; simp [hxz.symm, hPyz.symm, hyz.symm, hzPz, hxPx.symm, hPxPy, hPxy, hPxPz]
          · by_cases h6v : v = P x
            · subst h6v; simp [hxPx.symm, hPxPy, hPxy, hPxPz, hPxz, hxz.symm, hPyz.symm, hyz.symm, hzPz]
            · have hPv1 : P v ≠ x := fun h => h6v (by rw [← hP v, h])
              have hPv2 : P v ≠ P y := fun h => h3 (hP.injective h)
              have hPv3 : P v ≠ y := fun h => h2 (by rw [← hP v, h])
              have hPv4 : P v ≠ P z := fun h => h5 (hP.injective h)
              have hPv5 : P v ≠ z := fun h => h4 (by rw [← hP v, h])
              have hPv6 : P v ≠ P x := fun h => h1 (hP.injective h)
              simp [h1, h2, h3, h4, h5, h6v, hPv1, hPv2, hPv3, hPv4, hPv5, hPv6, hP v]

private lemma bwdSwitch_involutive {r c : ℕ} {Q : Partners r c} {x y z : Vertex r c}
    (hQ : 𝓑                   Q) (h6 : SixDistinct x (Q x) y (Q y) z (Q z)) :
    𝓑                   (bwdSwitch Q x y z) := by
  unfold SixDistinct at h6
  rcases h6 with ⟨⟨hxQx, hxy, hxQy, hxz, hxQz⟩, ⟨hQxy, hQxQy, hQxz, hQxQz⟩,
    ⟨hyQy, hyz, hyQz⟩, ⟨hQyz, hQyQz⟩, hzQz⟩
  intro v
  unfold bwdSwitch
  by_cases h1 : v = x
  · subst h1; simp [hxQz.symm]
  · by_cases h2 : v = Q z
    · subst h2; simp [hxQz.symm]
    · by_cases h3 : v = y
      · subst h3; simp [hxy.symm, hyQz, hQxy, hxQx.symm, hQxQz]
      · by_cases h4 : v = Q x
        · subst h4; simp [hxQx.symm, hQxQz, hQxy, hxy.symm, hyQz]
        · by_cases h5 : v = z
          · subst h5; simp [hxz.symm, hzQz, hyz.symm, hQxz.symm, hxQy.symm, hQyQz, hyQy.symm, hQxQy.symm]
          · by_cases h6v : v = Q y
            · subst h6v; simp [hxQy.symm, hQyQz, hyQy.symm, hQxQy.symm, hQyz, hxz.symm, hzQz, hyz.symm, hQxz.symm]
            · have hQv1 : Q v ≠ x := fun h => h4 (by rw [← hQ v, h])
              have hQv2 : Q v ≠ Q z := fun h => h5 (hQ.injective h)
              have hQv3 : Q v ≠ y := fun h => h6v (by rw [← hQ v, h])
              have hQv4 : Q v ≠ Q x := fun h => h1 (hQ.injective h)
              have hQv5 : Q v ≠ z := fun h => h2 (by rw [← hQ v, h])
              have hQv6 : Q v ≠ Q y := fun h => h3 (hQ.injective h)
              simp [h1, h2, h3, h4, h5, h6v, hQv1, hQv2, hQv3, hQv4, hQv5, hQv6, hQ v]

private lemma bwdSwitch_fwdSwitch {r c : ℕ} {P : Partners r c} {x y z : Vertex r c}
    (hP : 𝓑                   P) (h6 : SixDistinct x (P x) y (P y) z (P z)) :
    bwdSwitch (fwdSwitch P x y z) x y z = P := by
  unfold SixDistinct at h6
  rcases h6 with ⟨⟨hxPx, hxy, hxPy, hxz, hxPz⟩, ⟨hPxy, hPxPy, hPxz, hPxPz⟩,
    ⟨hyPy, hyz, hyPz⟩, ⟨hPyz, hPyPz⟩, hzPz⟩
  have hQx : fwdSwitch P x y z x = P y := by simp [fwdSwitch]
  have hQy : fwdSwitch P x y z y = P z := by simp [fwdSwitch, hxy.symm, hyPy]
  have hQz : fwdSwitch P x y z z = P x := by
    simp [fwdSwitch, hxz.symm, hPyz.symm, hyz.symm, hzPz]
  funext v
  unfold bwdSwitch
  rw [hQx, hQy, hQz]
  by_cases h1 : v = x
  · subst h1; simp
  · by_cases h2 : v = P x
    · subst h2; simp [hxPx.symm, hP x]
    · by_cases h3 : v = y
      · subst h3; simp [hxy.symm, hPxy.symm]
      · by_cases h4 : v = P y
        · subst h4; simp [hxPy.symm, hPxPy.symm, hyPy.symm, hP y]
        · by_cases h5 : v = z
          · subst h5; simp [hxz.symm, hPxz.symm, hyz.symm, hPyz.symm]
          · by_cases h6v : v = P z
            · subst h6v; simp [hxPz.symm, hPxPz.symm, hyPz.symm, hPyPz.symm, hzPz.symm, hP z]
            · simp [h1, h2, h3, h4, h5, h6v, fwdSwitch]

private lemma fwdSwitch_bwdSwitch {r c : ℕ} {Q : Partners r c} {x y z : Vertex r c}
    (hQ : 𝓑                   Q) (h6 : SixDistinct x (Q x) y (Q y) z (Q z)) :
    fwdSwitch (bwdSwitch Q x y z) x y z = Q := by
  unfold SixDistinct at h6
  rcases h6 with ⟨⟨hxQx, hxy, hxQy, hxz, hxQz⟩, ⟨hQxy, hQxQy, hQxz, hQxQz⟩,
    ⟨hyQy, hyz, hyQz⟩, ⟨hQyz, hQyQz⟩, hzQz⟩
  have hPx : bwdSwitch Q x y z x = Q z := by simp [bwdSwitch]
  have hPy : bwdSwitch Q x y z y = Q x := by simp [bwdSwitch, hxy.symm, hyQz]
  have hPz : bwdSwitch Q x y z z = Q y := by
    simp [bwdSwitch, hxz.symm, hzQz, hyz.symm, hQxz.symm]
  funext v
  unfold fwdSwitch
  rw [hPx, hPy, hPz]
  by_cases h1 : v = x
  · subst h1; simp
  · by_cases h2 : v = Q x
    · subst h2; simp [hxQx.symm, hQ x]
    · by_cases h3 : v = y
      · subst h3; simp [hxy.symm, hQxy.symm]
      · by_cases h4 : v = Q y
        · subst h4; simp [hxQy.symm, hQxQy.symm, hyQy.symm, hQ y]
        · by_cases h5 : v = z
          · subst h5; simp [hxz.symm, hQxz.symm, hyz.symm, hQyz.symm]
          · by_cases h6v : v = Q z
            · subst h6v; simp [hxQz.symm, hQxQz.symm, hyQz.symm, hQyQz.symm, hzQz.symm, hQ z]
            · simp [h1, h2, h3, h4, h5, h6v, bwdSwitch]

/-- Forward good triple for switching from `N_k` to `N_{k-1}` (with optional extra predicate
`extra x y z`, e.g., `True` for large `r` or `x.1 = y.1 ∧ x.1 = z.1` for fixed `r`). -/
def GoodTriple {r c : ℕ} (M : Partners r c) (extra : Vertex r c → Vertex r c → Vertex r c → Prop)
    (P : Partners r c) (x y z : Vertex r c) : Prop :=
  SixDistinct x (P x) y (P y) z (P z) ∧
  (P y).1 ≠ x.1 ∧ (P z).1 ≠ y.1 ∧ (P x).1 ≠ z.1 ∧
  P x = M x ∧ P y ≠ M y ∧ P z ≠ M z ∧ P z ≠ M y ∧
  extra x y z

/-- Reverse good triple for switching from `N_{k-1}` to `N_k`. -/
def RevGoodTriple {r c : ℕ} (M : Partners r c)
    (extra : Vertex r c → Vertex r c → Vertex r c → Prop)
    (Q : Partners r c) (x y z : Vertex r c) : Prop :=
  SixDistinct x (Q x) y (Q y) z (Q z) ∧
  (Q x).1 ≠ y.1 ∧ (Q y).1 ≠ z.1 ∧
  Q z = M x ∧ Q x ≠ M x ∧ Q y ≠ M y ∧ Q x ≠ M y ∧ Q y ≠ M z ∧
  extra x y z

private lemma fwdSwitch_preserves_matching {r c : ℕ} {M P : Partners r c}
    {extra : Vertex r c → Vertex r c → Vertex r c → Prop} {x y z : Vertex r c}
    (hP : IsMatching P) (hg : GoodTriple M extra P x y z) :
    IsMatching (fwdSwitch P x y z) := by
  refine ⟨fwdSwitch_involutive hP.1 hg.1, fun v => ?_⟩
  rcases hg with ⟨_, hPy_x, hPz_y, hPx_z, _, _, _, _, _⟩
  unfold fwdSwitch
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1; exact hPy_x
  · subst h2; exact hPy_x.symm
  · subst h3; exact hPz_y
  · subst h4; exact hPz_y.symm
  · subst h5; exact hPx_z
  · subst h6; exact hPx_z.symm
  · exact hP.2 v

private lemma bwdSwitch_preserves_matching {r c : ℕ} {M Q : Partners r c}
    {extra : Vertex r c → Vertex r c → Vertex r c → Prop} {x y z : Vertex r c}
    (hM : IsMatching M) (hQ : IsMatching Q) (hrg : RevGoodTriple M extra Q x y z) :
    IsMatching (bwdSwitch Q x y z) := by
  refine ⟨bwdSwitch_involutive hQ.1 hrg.1, fun v => ?_⟩
  rcases hrg with ⟨_, hQx_y, hQy_z, hQz_Mx, _, _, _, _, _⟩
  have hQz_x : (Q z).1 ≠ x.1 := hQz_Mx ▸ hM.2 x
  unfold bwdSwitch
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1; exact hQz_x
  · subst h2; exact hQz_x.symm
  · subst h3; exact hQx_y
  · subst h4; exact hQx_y.symm
  · subst h5; exact hQy_z
  · subst h6; exact hQy_z.symm
  · exact hQ.2 v

private lemma fwdSwitch_agreeVerts {r c : ℕ} {M P : Partners r c}
    {extra : Vertex r c → Vertex r c → Vertex r c → Prop} {x y z : Vertex r c}
    (hM : IsMatching M) (hP : IsMatching P) (hg : GoodTriple M extra P x y z) :
    agreeVerts M (fwdSwitch P x y z) + 2 = agreeVerts M P := by
  classical
  rcases hg with ⟨h6, _, _, _, hPxMx, hPyMy, hPzMz, hPzMy, _⟩
  unfold SixDistinct at h6
  rcases h6 with ⟨⟨hxPx, hxy, hxPy, hxz, hxPz⟩, ⟨hPxy, hPxPy, hPxz, hPxPz⟩,
    ⟨hyPy, hyz, hyPz⟩, ⟨hPyz, hPyPz⟩, hzPz⟩
  let Q := fwdSwitch P x y z
  have hQx : Q x = P y := by simp [Q, fwdSwitch]
  have hQPy : Q (P y) = x := by simp [Q, fwdSwitch, hxPy.symm]
  have hQy : Q y = P z := by simp [Q, fwdSwitch, hxy.symm, hyPy]
  have hQPz : Q (P z) = y := by simp [Q, fwdSwitch, hxPz.symm, hPyPz.symm, hyPz.symm]
  have hQz : Q z = P x := by simp [Q, fwdSwitch, hxz.symm, hPyz.symm, hyz.symm, hzPz]
  have hQPx : Q (P x) = z := by
    simp [Q, fwdSwitch, hxPx.symm, hPxPy, hPxy, hPxPz, hPxz]
  have hMPx : M (P x) = x := by rw [hPxMx, hM.1 x]
  -- Exactly `x` and `P x` are removed from `{v | P v = M v}`, and none of the 6 vertices are added.
  have hS_eq :
      (𝒝.filter           fun v => Q v = M v) =
        ((𝒝.filter           fun v => P v = M v).erase x).erase (P x) := by
    ext v
    simp only [𝒜                , 𝒞              , true_and, 𝒤               ]
    by_cases h1 : v = x
    · subst h1; simp [hQx, ← hPxMx, hPxPy.symm]
    · by_cases h2 : v = P x
      · subst h2; simp [hQPx, hMPx, hxz.symm]
      · by_cases h3 : v = y
        · subst h3; simp [hQy, hPzMy, hPyMy, h1, h2]
        · by_cases h4 : v = P y
          · rw [h4]
            have hMPy_x : x ≠ M (P y) := fun h => hPxPy (by rw [hPxMx, h, hM.1])
            have hMPy_y : P (P y) ≠ M (P y) := fun h => by
              rw [hP.1 y] at h
              have h' := congrArg M h
              rw [hM.1] at h'
              exact hPyMy h'.symm
            simp [hQPy, hMPy_x, hMPy_y, h4 ▸ h1, h4 ▸ h2]
          · by_cases h5 : v = z
            · rw [h5]
              have hPxMz : P x ≠ M z := fun h => hxz (by rw [← hMPx, h, hM.1])
              simp [hQz, hPxMz, hPzMz, h5 ▸ h1, h5 ▸ h2]
            · by_cases h6v : v = P z
              · rw [h6v]
                have hyMPz : y ≠ M (P z) := fun h => hPzMy (by rw [h, hM.1])
                have hMPz_z : P (P z) ≠ M (P z) := fun h => by
                  rw [hP.1 z] at h
                  have h' := congrArg M h
                  rw [hM.1] at h'
                  exact hPzMz h'.symm
                simp [hQPz, hyMPz, hMPz_z, h6v ▸ h1, h6v ▸ h2]
              · have hQv : Q v = P v := by simp [Q, fwdSwitch, h1, h2, h3, h4, h5, h6v]
                simp [hQv, h1, h2]
  change (𝒝.filter           fun v => Q v = M v).card + 2 =
    (𝒝.filter           fun v => P v = M v).card
  rw [hS_eq]
  have hx_mem : x ∈ 𝒝.filter           fun v => P v = M v :=
    𝒜.mpr                 ⟨𝒞               _, hPxMx⟩
  have hPx_mem : P x ∈ (𝒝.filter           fun v => P v = M v).erase x :=
    𝒤.mpr                ⟨hxPx.symm, 𝒜.mpr                 ⟨𝒞               _, by rw [hP.1 x, hMPx]⟩⟩
  have h1 := 𝒻                         hPx_mem
  have h2 := 𝒻                         hx_mem
  omega

private lemma goodTriple_to_revGood {r c : ℕ} {M P : Partners r c}
    {extra : Vertex r c → Vertex r c → Vertex r c → Prop} {x y z : Vertex r c}
    (hP : IsMatching P) (hg : GoodTriple M extra P x y z) :
    RevGoodTriple M extra (fwdSwitch P x y z) x y z := by
  rcases hg with ⟨h6, _, _, _, hPxMx, hPyMy, hPzMz, hPzMy, hextra⟩
  unfold SixDistinct at h6
  rcases h6 with ⟨⟨hxPx, hxy, hxPy, hxz, hxPz⟩, ⟨hPxy, hPxPy, hPxz, hPxPz⟩,
    ⟨hyPy, hyz, hyPz⟩, ⟨hPyz, hPyPz⟩, hzPz⟩
  have hQx : fwdSwitch P x y z x = P y := by simp [fwdSwitch]
  have hQy : fwdSwitch P x y z y = P z := by simp [fwdSwitch, hxy.symm, hyPy]
  have hQz : fwdSwitch P x y z z = P x := by
    simp [fwdSwitch, hxz.symm, hPyz.symm, hyz.symm, hzPz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hextra⟩
  · rw [hQx, hQy, hQz]
    unfold SixDistinct
    exact ⟨⟨hxPy, hxy, hxPz, hxz, hxPx⟩, ⟨hyPy.symm, hPyPz, hPyz, hPxPy.symm⟩,
      ⟨hyPz, hyz, hPxy.symm⟩, ⟨hzPz.symm, hPxPz.symm⟩, hPxz.symm⟩
  · rw [hQx]; exact hP.2 y
  · rw [hQy]; exact hP.2 z
  · rw [hQz]; exact hPxMx
  · rw [hQx, ← hPxMx]; exact hPxPy.symm
  · rw [hQy]; exact hPzMy
  · rw [hQx]; exact hPyMy
  · rw [hQy]; exact hPzMz

private lemma revGood_to_goodTriple {r c : ℕ} {M Q : Partners r c}
    {extra : Vertex r c → Vertex r c → Vertex r c → Prop} {x y z : Vertex r c}
    (hQ : IsMatching Q) (hrg : RevGoodTriple M extra Q x y z) :
    GoodTriple M extra (bwdSwitch Q x y z) x y z := by
  rcases hrg with ⟨h6, _, _, hQzMx, _, hQyMy, hQxMy, hQyMz, hextra⟩
  unfold SixDistinct at h6
  rcases h6 with ⟨⟨hxQx, hxy, hxQy, hxz, hxQz⟩, ⟨hQxy, hQxQy, hQxz, hQxQz⟩,
    ⟨hyQy, hyz, hyQz⟩, ⟨hQyz, hQyQz⟩, hzQz⟩
  have hPx : bwdSwitch Q x y z x = Q z := by simp [bwdSwitch]
  have hPy : bwdSwitch Q x y z y = Q x := by simp [bwdSwitch, hxy.symm, hyQz]
  have hPz : bwdSwitch Q x y z z = Q y := by
    simp [bwdSwitch, hxz.symm, hzQz, hyz.symm, hQxz.symm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hextra⟩
  · rw [hPx, hPy, hPz]
    unfold SixDistinct
    exact ⟨⟨hxQz, hxy, hxQx, hxz, hxQy⟩, ⟨hyQz.symm, hQxQz.symm, hzQz.symm, hQyQz.symm⟩,
      ⟨hQxy.symm, hyz, hyQy⟩, ⟨hQxz, hQxQy⟩, hQyz.symm⟩
  · rw [hPy]; exact hQ.2 x
  · rw [hPz]; exact hQ.2 y
  · rw [hPx]; exact hQ.2 z
  · rw [hPx]; exact hQzMx
  · rw [hPy]; exact hQxMy
  · rw [hPz]; exact hQyMz
  · rw [hPz]; exact hQyMy

open Classical in
/-- Exact switching double-counting identity for any predicate `extra x y z`. -/
private lemma switch_double_count {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    (extra : Vertex r c → Vertex r c → Vertex r c → Prop) (k : ℕ) (hk : 1 ≤ k) :
    ∑ P ∈ NK M k,
      (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
        GoodTriple M extra P t.1 t.2.1 t.2.2).card =
    ∑ Q ∈ NK M (k - 1),
      (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
        RevGoodTriple M extra Q t.1 t.2.1 t.2.2).card := by
  classical
  let A := (NK M k).sigma fun P => 𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
    GoodTriple M extra P t.1 t.2.1 t.2.2
  let B := (NK M (k - 1)).sigma fun Q => 𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
    RevGoodTriple M extra Q t.1 t.2.1 t.2.2
  have hAcard : A.card = ∑ P ∈ NK M k,
      (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
        GoodTriple M extra P t.1 t.2.1 t.2.2).card := 𝓊                 _ _
  have hBcard : B.card = ∑ Q ∈ NK M (k - 1),
      (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
        RevGoodTriple M extra Q t.1 t.2.1 t.2.2).card := 𝓊                 _ _
  rw [← hAcard, ← hBcard]
  refine 𝒸               (fun s _ => ⟨fwdSwitch s.1 s.2.1 s.2.2.1 s.2.2.2, s.2⟩) ?_ ?_ ?_
  · rintro ⟨P, t⟩ hs
    simp only [A, 𝓅               , 𝒜                , 𝒞              , true_and] at hs
    obtain ⟨hPk, hg⟩ := hs
    obtain ⟨hPM, hPag⟩ := mem_NK.mp hPk
    have hQM : IsMatching (fwdSwitch P t.1 t.2.1 t.2.2) := fwdSwitch_preserves_matching hPM hg
    have hQag : agreeVerts M (fwdSwitch P t.1 t.2.1 t.2.2) = 2 * (k - 1) := by
      have h := fwdSwitch_agreeVerts hM hPM hg
      rw [hPag] at h
      omega
    have hrg : RevGoodTriple M extra (fwdSwitch P t.1 t.2.1 t.2.2) t.1 t.2.1 t.2.2 :=
      goodTriple_to_revGood hPM hg
    simp only [B, 𝓅               , 𝒜                , 𝒞              , true_and]
    exact ⟨mem_NK.mpr ⟨hQM, hQag⟩, hrg⟩
  · rintro ⟨P₁, t₁⟩ hs₁ ⟨P₂, t₂⟩ hs₂ hEq
    simp only [A, 𝓅               , 𝒜                , 𝒞              , true_and] at hs₁ hs₂
    have ht : t₁ = t₂ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    subst ht
    have hsw : fwdSwitch P₁ t₁.1 t₁.2.1 t₁.2.2 = fwdSwitch P₂ t₁.1 t₁.2.1 t₁.2.2 :=
      congrArg Sigma.fst hEq
    have h1 := bwdSwitch_fwdSwitch (mem_NK.mp hs₁.1).1.1 hs₁.2.1
    have h2 := bwdSwitch_fwdSwitch (mem_NK.mp hs₂.1).1.1 hs₂.2.1
    have hP : P₁ = P₂ := by rw [← h1, hsw, h2]
    subst hP; rfl
  · rintro ⟨Q, t⟩ hs
    simp only [B, 𝓅               , 𝒜                , 𝒞              , true_and] at hs
    obtain ⟨hQk, hrg⟩ := hs
    obtain ⟨hQM, hQag⟩ := mem_NK.mp hQk
    let P := bwdSwitch Q t.1 t.2.1 t.2.2
    have hPM : IsMatching P := bwdSwitch_preserves_matching hM hQM hrg
    have hg : GoodTriple M extra P t.1 t.2.1 t.2.2 := revGood_to_goodTriple hQM hrg
    have hfwd : fwdSwitch P t.1 t.2.1 t.2.2 = Q := fwdSwitch_bwdSwitch hQM.1 hrg.1
    have hPag : agreeVerts M P = 2 * k := by
      have h := fwdSwitch_agreeVerts hM hPM hg
      rw [hfwd, hQag] at h
      omega
    refine ⟨⟨P, t⟩, ?_, ?_⟩
    · simp only [A, 𝓅               , 𝒜                , 𝒞              , true_and]
      exact ⟨mem_NK.mpr ⟨hPM, hPag⟩, hg⟩
    · simp only [hfwd]

/-- Helper: in `Vertex r c`, the number of vertices with first coordinate equal to `i` is `c`. -/
private lemma card_part_eq (r c : ℕ) (i : Fin r) :
    (𝒝.filter           fun v : Vertex r c => v.1 = i).card = c := by
  have hEq : (𝒝.filter           fun v : Vertex r c => v.1 = i) =
      𝒝.image           (fun j : Fin c => (i, j)) := by
    ext v; simp [Prod.ext_iff, eq_comm]
  have hinj : 𝓵                  (fun j : Fin c => (i, j)) := fun a b h => (Prod.mk.inj h).2
  rw [hEq, 𝔏                              𝒝           hinj, 𝔐              ]

/-- Helper: under any bijection `f : Vertex r c → Vertex r c`, at most `c` vertices satisfy
`(f v).1 = i`. -/
private lemma card_preimage_part_eq {r c : ℕ} {f : Vertex r c → Vertex r c}
    (hf : 𝔝                  f) (i : Fin r) :
    (𝒝.filter           fun v : Vertex r c => (f v).1 = i).card = c := by
  have hbij : (𝒝.filter           fun v : Vertex r c => (f v).1 = i).card =
      (𝒝.filter           fun w : Vertex r c => w.1 = i).card := by
    refine 𝒸               (fun v _ => f v) ?_ ?_ ?_
    · intro v hv; exact 𝒜.mpr                 ⟨𝒞               _, (𝒜.mp                 hv).2⟩
    · intro v₁ _ v₂ _ h; exact hf.1 h
    · intro w hw
      obtain ⟨v, rfl⟩ := hf.2 w
      exact ⟨v, 𝒜.mpr                 ⟨𝒞               _, (𝒜.mp                 hw).2⟩, rfl⟩
  rw [hbij, card_part_eq]

/-- Regime A (large `r`) double-counting bounds for `|NK M k|` vs `|NK M (k - 1)|`. -/
private lemma large_r_ratio_bounds {r c n : ℕ} (hrc : r * c = 2 * n)
    {M : Partners r c} (hM : IsMatching M) {k : ℕ} (hk : 1 ≤ k) :
    (2 * n - 2 * k) * (2 * n - 2 * k - 2 * c - 6) * (NK M (k - 1)).card ≤
      2 * k * (2 * n) ^ 2 * (NK M k).card ∧
    2 * k * (2 * n - 2 * k - 2 * c - 3) ^ 2 * (NK M k).card ≤
      (2 * n) ^ 2 * (NK M (k - 1)).card := by
  classical
  let ex : Vertex r c → Vertex r c → Vertex r c → Prop := fun _ _ _ => True
  have hdc := switch_double_count hM ex k hk
  -- Count good triples per `P ∈ NK M k`
  have hP_bounds : ∀ P ∈ NK M k,
      2 * k * (2 * n - 2 * k - 2 * c - 3) ^ 2 ≤
        (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          GoodTriple M ex P t.1 t.2.1 t.2.2).card ∧
      (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          GoodTriple M ex P t.1 t.2.1 t.2.2).card ≤
        2 * k * (2 * n) ^ 2 := by
    intro P hP
    obtain ⟨hPM, hPag⟩ := mem_NK.mp hP
    let X : Finset (Vertex r c) := 𝒝.filter           fun x => P x = M x
    have hXcard : X.card = 2 * k := hPag
    let Y (x : Vertex r c) : Finset (Vertex r c) :=
      𝒝.filter           fun y => P y ≠ M y ∧ (P y).1 ≠ x.1
    let Z (x y : Vertex r c) : Finset (Vertex r c) :=
      𝒝.filter           fun z =>
        P z ≠ M z ∧ z ≠ y ∧ z ≠ P y ∧ (P z).1 ≠ y.1 ∧ z.1 ≠ (P x).1 ∧ P z ≠ M y
    have hYcard : ∀ x, 2 * n - 2 * k - c ≤ (Y x).card ∧ (Y x).card ≤ 2 * n := by
      intro x
      constructor
      · have hcomp : (𝒝           : Finset (Vertex r c)) \ Y x ⊆
            X ∪ (𝒝.filter           fun y => (P y).1 = x.1) := by
          intro y hy
          have hnot : ¬ (P y ≠ M y ∧ (P y).1 ≠ x.1) := by simpa [Y] using hy
          by_cases h1 : P y = M y
          · exact 𝒨                     _ (𝒜.mpr                 ⟨𝒞               _, h1⟩)
          · push Not at hnot
            exact 𝒭                      _ (𝒜.mpr                 ⟨𝒞               _, hnot h1⟩)
        have hbad : ((𝒝           : Finset (Vertex r c)) \ Y x).card ≤ 2 * k + c := by
          calc
            ((𝒝           : Finset (Vertex r c)) \ Y x).card
                ≤ (X ∪ (𝒝.filter           fun y => (P y).1 = x.1)).card :=
                  𝒴                   hcomp
            _ ≤ X.card + (𝒝.filter           fun y => (P y).1 = x.1).card :=
                  𝒳                    _ _
            _ = 2 * k + c := by rw [hXcard, card_preimage_part_eq (matching_bijective hPM) x.1]
        have hsplit := 𝒪                                  (𝓦                  (Y x))
        have huniv : (𝒝           : Finset (Vertex r c)).card = 2 * n := by simp [Vertex, hrc]
        omega
      · calc
          (Y x).card ≤ (𝒝           : Finset (Vertex r c)).card := 𝔄                   _
          _ = 2 * n := by simp [Vertex, hrc]
    have hZcard : ∀ x y, 2 * n - 2 * k - 2 * c - 3 ≤ (Z x y).card ∧ (Z x y).card ≤ 2 * n := by
      intro x y
      constructor
      · let B1 : Finset (Vertex r c) := X
        let B2 : Finset (Vertex r c) := {y, P y, P (M y)}
        let B3 : Finset (Vertex r c) := 𝒝.filter           fun z => (P z).1 = y.1
        let B4 : Finset (Vertex r c) := 𝒝.filter           fun z => z.1 = (P x).1
        have hcomp : (𝒝           : Finset (Vertex r c)) \ Z x y ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
          intro z hz
          have hnot : ¬ (P z ≠ M z ∧ z ≠ y ∧ z ≠ P y ∧ (P z).1 ≠ y.1 ∧ z.1 ≠ (P x).1 ∧
              P z ≠ M y) := by simpa [Z] using hz
          by_cases h1 : P z = M z
          · exact 𝒨                     _ (𝒨                     _ (𝒨                     _
              (𝒜.mpr                 ⟨𝒞               _, h1⟩)))
          · by_cases h2 : z = y
            · exact 𝒨                     _ (𝒨                     _ (𝒭                      _
                (by simp [B2, h2])))
            · by_cases h3 : z = P y
              · exact 𝒨                     _ (𝒨                     _ (𝒭                      _
                  (by simp [B2, h3])))
              · by_cases h4 : (P z).1 = y.1
                · exact 𝒨                     _ (𝒭                      _
                    (𝒜.mpr                 ⟨𝒞               _, h4⟩))
                · by_cases h5 : z.1 = (P x).1
                  · exact 𝒭                      _
                      (𝒜.mpr                 ⟨𝒞               _, h5⟩)
                  · have h6 : P z = M y := by
                      by_contra hc; exact hnot ⟨h1, h2, h3, h4, h5, hc⟩
                    have hzeq : z = P (M y) := by rw [← h6, hPM.1 z]
                    exact 𝒨                     _ (𝒨                     _
                      (𝒭                      _ (by simp [B2, hzeq])))
        have hB2 : B2.card ≤ 3 := by
          calc
            B2.card ≤ ({y} : Finset _).card + ({P y, P (M y)} : Finset _).card :=
              𝒳                    {y} {P y, P (M y)}
            _ ≤ 1 + 2 := 𝓔              (by simp) 𝓇                 
            _ = 3 := rfl
        have hbad : ((𝒝           : Finset (Vertex r c)) \ Z x y).card ≤ 2 * k + 2 * c + 3 := by
          calc
            ((𝒝           : Finset (Vertex r c)) \ Z x y).card
                ≤ (B1 ∪ B2 ∪ B3 ∪ B4).card := 𝒴                   hcomp
            _ ≤ (B1 ∪ B2 ∪ B3).card + B4.card := 𝒳                    _ _
            _ ≤ ((B1 ∪ B2).card + B3.card) + B4.card :=
                𝓐                    (𝒳                    _ _) _
            _ ≤ ((B1.card + B2.card) + B3.card) + B4.card :=
                𝓐                    (𝓐                    (𝒳                    _ _) _) _
            _ ≤ 2 * k + 2 * c + 3 := by
                rw [hXcard, card_preimage_part_eq (matching_bijective hPM) y.1, card_part_eq]; omega
        have hsplit := 𝒪                                  (𝓦                  (Z x y))
        have huniv : (𝒝           : Finset (Vertex r c)).card = 2 * n := by simp [Vertex, hrc]
        omega
      · calc
          (Z x y).card ≤ (𝒝           : Finset (Vertex r c)).card := 𝔄                   _
          _ = 2 * n := by simp [Vertex, hrc]
    -- Exact characterization of `GoodTriple M ex P x y z` as `x ∈ X ∧ y ∈ Y x ∧ z ∈ Z x y`
    have hiff : ∀ t : Vertex r c × Vertex r c × Vertex r c,
        GoodTriple M ex P t.1 t.2.1 t.2.2 ↔ t.1 ∈ X ∧ t.2.1 ∈ Y t.1 ∧ t.2.2 ∈ Z t.1 t.2.1 := by
      rintro ⟨x, y, z⟩
      constructor
      · rintro ⟨h6, hPy_x, hPz_y, hPx_z, hPxMx, hPyMy, hPzMz, hPzMy, _⟩
        unfold SixDistinct at h6
        rcases h6 with ⟨_, _, ⟨_, hyz, _⟩, ⟨hPyz, _⟩, _⟩
        refine ⟨𝒜.mpr                 ⟨𝒞               _, hPxMx⟩,
          𝒜.mpr                 ⟨𝒞               _, hPyMy, hPy_x⟩,
          𝒜.mpr                 ⟨𝒞               _, hPzMz, hyz.symm, hPyz.symm, hPz_y,
            hPx_z.symm, hPzMy⟩⟩
      · rintro ⟨hx, hy, hz⟩
        have hPxMx : P x = M x := (𝒜.mp                 hx).2
        obtain ⟨hPyMy, hPy_x⟩ := (𝒜.mp                 hy).2
        obtain ⟨hPzMz, hzy, hzPy, hPz_y, hz_Px, hPzMy⟩ := (𝒜.mp                 hz).2
        have hMPx : M (P x) = x := by rw [hPxMx, hM.1 x]
        have hPPx : P (P x) = M (P x) := by rw [hPM.1 x, hMPx]
        have hxy : x ≠ y := fun h => hPyMy (h ▸ hPxMx)
        have hPxy : P x ≠ y := fun h => hPyMy (h ▸ hPPx)
        have hxPy : x ≠ P y := fun h => hPxy (by rw [h, hPM.1 y])
        have hPxPy : P x ≠ P y := fun h => hxy (matching_injective hPM h)
        have hxz : x ≠ z := fun h => hPzMz (h ▸ hPxMx)
        have hPxz : P x ≠ z := fun h => hPzMz (h ▸ hPPx)
        have hxPz : x ≠ P z := fun h => hPxz (by rw [h, hPM.1 z])
        have hPxPz : P x ≠ P z := fun h => hxz (matching_injective hPM h)
        have hyPz : y ≠ P z := fun h => hzPy (by rw [h, hPM.1 z])
        have hPyPz : P y ≠ P z := fun h => hzy (matching_injective hPM h).symm
        refine ⟨?_, hPy_x, hPz_y, hz_Px.symm, hPxMx, hPyMy, hPzMz, hPzMy, trivial⟩
        unfold SixDistinct
        exact ⟨⟨(matching_ne_self hPM x).symm, hxy, hxPy, hxz, hxPz⟩, ⟨hPxy, hPxPy, hPxz, hPxPz⟩,
          ⟨(matching_ne_self hPM y).symm, hzy.symm, hyPz⟩, ⟨hzPy.symm, hPyPz⟩, (matching_ne_self hPM z).symm⟩
    have hcard_eq :
        (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          GoodTriple M ex P t.1 t.2.1 t.2.2).card =
        ∑ x ∈ X, ∑ y ∈ Y x, (Z x y).card := by
      let S := X.sigma fun x => (Y x).sigma fun y => Z x y
      have hbij :
          (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            GoodTriple M ex P t.1 t.2.1 t.2.2).card = S.card := by
        refine 𝒸               (fun t _ => ⟨t.1, ⟨t.2.1, t.2.2⟩⟩) ?_ ?_ ?_
        · intro t ht
          have h := (hiff t).mp (𝒜.mp                 ht).2
          simp [S, h]
        · intro t₁ _ t₂ _ h
          have h1 : t₁.1 = t₂.1 := congrArg Sigma.fst h
          rcases t₁ with ⟨x₁, y₁, z₁⟩; rcases t₂ with ⟨x₂, y₂, z₂⟩
          dsimp at h1; subst h1
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          have h3 : y₁ = y₂ := congrArg Sigma.fst h2
          subst h3
          have h4 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
          subst h4; rfl
        · intro s hs
          simp only [S, 𝓅               ] at hs
          refine ⟨(s.1, s.2.1, s.2.2), 𝒜.mpr                 ⟨𝒞               _,
            (hiff _).mpr ⟨hs.1, hs.2.1, hs.2.2⟩⟩, rfl⟩
      rw [hbij, 𝓊                ]
      refine 𝒩                rfl fun x _ => 𝓊                 _ _
    rw [hcard_eq]
    constructor
    · calc
        2 * k * (2 * n - 2 * k - 2 * c - 3) ^ 2
            = X.card * ((2 * n - 2 * k - 2 * c - 3) * (2 * n - 2 * k - 2 * c - 3)) := by
              rw [hXcard, sq]
        _ = ∑ _x ∈ X, (2 * n - 2 * k - 2 * c - 3) * (2 * n - 2 * k - 2 * c - 3) := by
              rw [𝒢               , smul_eq_mul]
        _ ≤ ∑ x ∈ X, (Y x).card * (2 * n - 2 * k - 2 * c - 3) := by
              refine 𝒣                 fun x _ => 𝒠                    _ ?_
              have := (hYcard x).1; omega
        _ = ∑ x ∈ X, ∑ _y ∈ Y x, (2 * n - 2 * k - 2 * c - 3) := by
              refine 𝒩                rfl fun x _ => by rw [𝒢               , smul_eq_mul]
        _ ≤ ∑ x ∈ X, ∑ y ∈ Y x, (Z x y).card :=
              𝒣                 fun x _ => 𝒣                 fun y _ => (hZcard x y).1
    · calc
        ∑ x ∈ X, ∑ y ∈ Y x, (Z x y).card
            ≤ ∑ x ∈ X, ∑ _y ∈ Y x, (2 * n) :=
              𝒣                 fun x _ => 𝒣                 fun y _ => (hZcard x y).2
        _ = ∑ x ∈ X, (Y x).card * (2 * n) := by
              refine 𝒩                rfl fun x _ => by rw [𝒢               , smul_eq_mul]
        _ ≤ ∑ _x ∈ X, (2 * n) * (2 * n) :=
              𝒣                 fun x _ => 𝒠                    _ (hYcard x).2
        _ = 2 * k * (2 * n) ^ 2 := by rw [𝒢               , hXcard, smul_eq_mul, sq]
  -- Count reverse-good triples per `Q ∈ NK M (k - 1)`
  have hQ_bounds : ∀ Q ∈ NK M (k - 1),
      (2 * n - 2 * k) * (2 * n - 2 * k - 2 * c - 6) ≤
        (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card ∧
      (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card ≤
        (2 * n) ^ 2 := by
    intro Q hQ
    obtain ⟨hQM, hQag⟩ := mem_NK.mp hQ
    let X : Finset (Vertex r c) := 𝒝.filter           fun x => Q x ≠ M x
    have hXcard : 2 * n - 2 * k ≤ X.card ∧ X.card ≤ 2 * n := by
      have hcomp : (𝒝           : Finset (Vertex r c)) \ X =
          𝒝.filter           fun x => Q x = M x := by
        ext x; simp [X]
      have hsplit := 𝒪                                  (𝓦                  X)
      have huniv : (𝒝           : Finset (Vertex r c)).card = 2 * n := by simp [Vertex, hrc]
      have hdiff : ((𝒝           : Finset (Vertex r c)) \ X).card = 2 * (k - 1) := by
        rw [hcomp]; exact hQag
      omega
    let Y (x : Vertex r c) : Finset (Vertex r c) :=
      let z := Q (M x)
      𝒝.filter           fun y =>
        Q y ≠ M y ∧ y ≠ x ∧ y ≠ Q x ∧ y ≠ z ∧ y ≠ Q z ∧
        Q x ≠ M y ∧ Q y ≠ M z ∧ (Q x).1 ≠ y.1 ∧ (Q y).1 ≠ z.1
    have hYcard : ∀ x, 2 * n - 2 * k - 2 * c - 6 ≤ (Y x).card ∧ (Y x).card ≤ 2 * n := by
      intro x
      let z := Q (M x)
      constructor
      · let B1 : Finset (Vertex r c) := 𝒝.filter           fun y => Q y = M y
        let B2 : Finset (Vertex r c) := {x, Q x, z, Q z, M (Q x), Q (M z)}
        let B3 : Finset (Vertex r c) := 𝒝.filter           fun y => y.1 = (Q x).1
        let B4 : Finset (Vertex r c) := 𝒝.filter           fun y => (Q y).1 = z.1
        have hcomp : (𝒝           : Finset (Vertex r c)) \ Y x ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
          intro y hy
          have hnot : ¬ (Q y ≠ M y ∧ y ≠ x ∧ y ≠ Q x ∧ y ≠ z ∧ y ≠ Q z ∧
              Q x ≠ M y ∧ Q y ≠ M z ∧ (Q x).1 ≠ y.1 ∧ (Q y).1 ≠ z.1) := by simpa [Y, z] using hy
          by_cases h1 : Q y = M y
          · exact 𝒨                     _ (𝒨                     _ (𝒨                     _
              (𝒜.mpr                 ⟨𝒞               _, h1⟩)))
          · by_cases h2 : y = x ∨ y = Q x ∨ y = z ∨ y = Q z
            · exact 𝒨                     _ (𝒨                     _ (𝒭                      _
                (by rcases h2 with rfl | rfl | rfl | rfl <;> simp [B2])))
            · push Not at h2
              by_cases h3 : Q x = M y
              · have : y = M (Q x) := by rw [h3, hM.1 y]
                exact 𝒨                     _ (𝒨                     _ (𝒭                      _
                  (by simp [B2, this])))
              · by_cases h4 : Q y = M z
                · have : y = Q (M z) := by rw [← h4, hQM.1 y]
                  exact 𝒨                     _ (𝒨                     _ (𝒭                      _
                    (by simp [B2, this])))
                · by_cases h5 : y.1 = (Q x).1
                  · exact 𝒨                     _ (𝒭                      _
                      (𝒜.mpr                 ⟨𝒞               _, h5⟩))
                  · have h6 : (Q y).1 = z.1 := by
                      by_contra hc
                      exact hnot ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3, h4, Ne.symm h5, hc⟩
                    exact 𝒭                      _
                      (𝒜.mpr                 ⟨𝒞               _, h6⟩)
        have hB2 : B2.card ≤ 6 := by
          have : B2 = {x, Q x} ∪ ({z, Q z} ∪ {M (Q x), Q (M z)}) := by
            ext u; simp only [B2, 𝓜               , 𝓙                , 𝓰                   ]; tauto
          rw [this]
          calc
            ({x, Q x} ∪ ({z, Q z} ∪ {M (Q x), Q (M z)}) : Finset _).card
                ≤ ({x, Q x} : Finset _).card + (({z, Q z} ∪ {M (Q x), Q (M z)}) : Finset _).card :=
                  𝒳                    _ _
            _ ≤ 2 + (({z, Q z} : Finset _).card + ({M (Q x), Q (M z)} : Finset _).card) :=
                  𝓔              𝓇                  (𝒳                    _ _)
            _ ≤ 2 + (2 + 2) := 𝔨                   (𝓔              𝓇                  𝓇                 ) _
            _ = 6 := rfl
        have hbad : ((𝒝           : Finset (Vertex r c)) \ Y x).card ≤ 2 * k + 2 * c + 6 := by
          calc
            ((𝒝           : Finset (Vertex r c)) \ Y x).card
                ≤ (B1 ∪ B2 ∪ B3 ∪ B4).card := 𝒴                   hcomp
            _ ≤ (B1 ∪ B2 ∪ B3).card + B4.card := 𝒳                    _ _
            _ ≤ ((B1 ∪ B2).card + B3.card) + B4.card :=
                𝓐                    (𝒳                    _ _) _
            _ ≤ ((B1.card + B2.card) + B3.card) + B4.card :=
                𝓐                    (𝓐                    (𝒳                    _ _) _) _
            _ ≤ 2 * k + 2 * c + 6 := by
                have hB1 : B1.card = 2 * (k - 1) := hQag
                rw [hB1, card_part_eq, card_preimage_part_eq (matching_bijective hQM) z.1]
                omega
        have hsplit := 𝒪                                  (𝓦                  (Y x))
        have huniv : (𝒝           : Finset (Vertex r c)).card = 2 * n := by simp [Vertex, hrc]
        omega
      · calc
          (Y x).card ≤ (𝒝           : Finset (Vertex r c)).card := 𝔄                   _
          _ = 2 * n := by simp [Vertex, hrc]
    have hiff : ∀ t : Vertex r c × Vertex r c × Vertex r c,
        RevGoodTriple M ex Q t.1 t.2.1 t.2.2 ↔
          t.1 ∈ X ∧ t.2.1 ∈ Y t.1 ∧ t.2.2 = Q (M t.1) := by
      rintro ⟨x, y, z⟩
      dsimp only
      constructor
      · rintro ⟨h6, hQx_y, hQy_z, hQzMx, hQxMx, hQyMy, hQxMy, hQyMz, _⟩
        have hzEq : z = Q (M x) := by rw [← hQzMx, hQM.1 z]
        unfold SixDistinct at h6
        rcases h6 with ⟨⟨_, hxy, _, _, _⟩, ⟨hQxy, _, _, _⟩, ⟨_, hyz, hyQz⟩, _, _⟩
        refine ⟨𝒜.mpr                 ⟨𝒞               _, hQxMx⟩,
          𝒜.mpr                 ⟨𝒞               _, hQyMy, hxy.symm, hQxy.symm,
            hzEq ▸ hyz, hzEq ▸ hyQz, hQxMy, hzEq ▸ hQyMz, hQx_y, hzEq ▸ hQy_z⟩, hzEq⟩
      · rintro ⟨hx, hy, rfl⟩
        have hQxMx : Q x ≠ M x := (𝒜.mp                 hx).2
        obtain ⟨hQyMy, hyx, hyQx, hyz, hyQz, hQxMy, hQyMz, hQx_y, hQy_z⟩ :=
          (𝒜.mp                 hy).2
        have hQzMx : Q (Q (M x)) = M x := hQM.1 (M x)
        have hxz : x ≠ Q (M x) := fun h => hQxMx (by conv_lhs => rw [h]; rw [hQM.1])
        have hxQz : x ≠ Q (Q (M x)) := by rw [hQzMx]; exact (matching_ne_self hM x).symm
        have hQxz : Q x ≠ Q (M x) := fun h => matching_ne_self hM x (matching_injective hQM h).symm
        have hQxQz : Q x ≠ Q (Q (M x)) := by rw [hQzMx]; exact hQxMx
        have hxQy : x ≠ Q y := fun h => hyQx (by rw [h, hQM.1 y])
        have hQxQy : Q x ≠ Q y := fun h => hyx (matching_injective hQM h).symm
        have hQyz : Q y ≠ Q (M x) := fun h => hyQz (by rw [← h, hQM.1 y])
        have hQyQz : Q y ≠ Q (Q (M x)) := fun h => hyz (matching_injective hQM h)
        refine ⟨?_, hQx_y, hQy_z, hQzMx, hQxMx, hQyMy, hQxMy, hQyMz, trivial⟩
        unfold SixDistinct
        exact ⟨⟨(matching_ne_self hQM x).symm, hyx.symm, hxQy, hxz, hxQz⟩,
          ⟨hyQx.symm, hQxQy, hQxz, hQxQz⟩,
          ⟨(matching_ne_self hQM y).symm, hyz, hyQz⟩,
          ⟨hQyz, hQyQz⟩, (matching_ne_self hQM (Q (M x))).symm⟩
    have hcard_eq :
        (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card = ∑ x ∈ X, (Y x).card := by
      let S := X.sigma Y
      have hbij :
          (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card = S.card := by
        refine 𝒸               (fun t _ => ⟨t.1, t.2.1⟩) ?_ ?_ ?_
        · intro t ht
          have h := (hiff t).mp (𝒜.mp                 ht).2
          simp [S, h.1, h.2.1]
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := (hiff t₁).mp (𝒜.mp                 ht₁).2
          have h2 := (hiff t₂).mp (𝒜.mp                 ht₂).2
          rcases t₁ with ⟨x₁, y₁, z₁⟩; rcases t₂ with ⟨x₂, y₂, z₂⟩
          have hx : x₁ = x₂ := congrArg Sigma.fst h
          subst hx
          have hy : y₁ = y₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          subst hy
          have hz : z₁ = z₂ := h1.2.2.trans h2.2.2.symm
          subst hz; rfl
        · intro s hs
          simp only [S, 𝓅               ] at hs
          refine ⟨(s.1, s.2, Q (M s.1)), 𝒜.mpr                 ⟨𝒞               _,
            (hiff _).mpr ⟨hs.1, hs.2, rfl⟩⟩, rfl⟩
      rw [hbij, 𝓊                ]
    rw [hcard_eq]
    constructor
    · calc
        (2 * n - 2 * k) * (2 * n - 2 * k - 2 * c - 6)
            ≤ X.card * (2 * n - 2 * k - 2 * c - 6) := 𝒠                    _ hXcard.1
        _ = ∑ _x ∈ X, (2 * n - 2 * k - 2 * c - 6) := by rw [𝒢               , smul_eq_mul]
        _ ≤ ∑ x ∈ X, (Y x).card := 𝒣                 fun x _ => (hYcard x).1
    · calc
        ∑ x ∈ X, (Y x).card ≤ ∑ _x ∈ X, (2 * n) := 𝒣                 fun x _ => (hYcard x).2
        _ = X.card * (2 * n) := by rw [𝒢               , smul_eq_mul]
        _ ≤ (2 * n) * (2 * n) := 𝒠                    _ hXcard.2
        _ = (2 * n) ^ 2 := by rw [sq]
  -- Combine lower/upper sums via `hdc`
  constructor
  · calc
      (2 * n - 2 * k) * (2 * n - 2 * k - 2 * c - 6) * (NK M (k - 1)).card
          = ∑ _Q ∈ NK M (k - 1), (2 * n - 2 * k) * (2 * n - 2 * k - 2 * c - 6) := by
            rw [𝒢               , smul_eq_mul, mul_comm]
      _ ≤ ∑ Q ∈ NK M (k - 1), (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card :=
            𝒣                 fun Q hQ => (hQ_bounds Q hQ).1
      _ = ∑ P ∈ NK M k, (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            GoodTriple M ex P t.1 t.2.1 t.2.2).card := hdc.symm
      _ ≤ ∑ _P ∈ NK M k, 2 * k * (2 * n) ^ 2 :=
            𝒣                 fun P hP => (hP_bounds P hP).2
      _ = 2 * k * (2 * n) ^ 2 * (NK M k).card := by
            rw [𝒢               , smul_eq_mul, mul_comm]
  · calc
      2 * k * (2 * n - 2 * k - 2 * c - 3) ^ 2 * (NK M k).card
          = ∑ _P ∈ NK M k, 2 * k * (2 * n - 2 * k - 2 * c - 3) ^ 2 := by
            rw [𝒢               , smul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ NK M k, (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            GoodTriple M ex P t.1 t.2.1 t.2.2).card :=
            𝒣                 fun P hP => (hP_bounds P hP).1
      _ = ∑ Q ∈ NK M (k - 1), (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card := hdc
      _ ≤ ∑ _Q ∈ NK M (k - 1), (2 * n) ^ 2 :=
            𝒣                 fun Q hQ => (hQ_bounds Q hQ).2
      _ = (2 * n) ^ 2 * (NK M (k - 1)).card := by
            rw [𝒢               , smul_eq_mul, mul_comm]

/-- Number of vertices `x` such that `Q (M x)` lies in the same part as `x`. -/
noncomputable def returnCount {r c : ℕ} (M Q : Partners r c) : ℕ := by
  classical exact (𝒝.filter           fun x : Vertex r c => (Q (M x)).1 = x.1).card

/-- Regime B (fixed `r`) double-counting bounds given a good subset `F ⊆ NK M (k - 1)` on which
`lo ≤ returnCount M Q ≤ hi`. -/
private lemma small_r_ratio_bounds {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    {k : ℕ} (hk : 1 ≤ k) (F : Finset (Partners r c)) (hFsub : F ⊆ NK M (k - 1))
    (lo hi : ℕ) (hFret : ∀ Q ∈ F, lo ≤ returnCount M Q ∧ returnCount M Q ≤ hi) :
    (lo - 2 * k) * (c - 2 * k - 6) * F.card ≤ 2 * k * c ^ 2 * (NK M k).card ∧
    2 * k * (c - 2 * k - 3) ^ 2 * (NK M k).card ≤
      hi * c * F.card + (r * c) * c * (NK M (k - 1) \ F).card := by
  classical
  let ex : Vertex r c → Vertex r c → Vertex r c → Prop := fun x y z => x.1 = y.1 ∧ x.1 = z.1
  have hdc := switch_double_count hM ex k hk
  have hP_bounds : ∀ P ∈ NK M k,
      2 * k * (c - 2 * k - 3) ^ 2 ≤
        (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          GoodTriple M ex P t.1 t.2.1 t.2.2).card ∧
      (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          GoodTriple M ex P t.1 t.2.1 t.2.2).card ≤
        2 * k * c ^ 2 := by
    intro P hP
    obtain ⟨hPM, hPag⟩ := mem_NK.mp hP
    let X : Finset (Vertex r c) := 𝒝.filter           fun x => P x = M x
    have hXcard : X.card = 2 * k := hPag
    let Part (i : Fin r) : Finset (Vertex r c) := 𝒝.filter           fun v => v.1 = i
    let Y (x : Vertex r c) : Finset (Vertex r c) := (Part x.1).filter fun y => P y ≠ M y
    let Z (x y : Vertex r c) : Finset (Vertex r c) :=
      (Part x.1).filter fun z => P z ≠ M z ∧ z ≠ y ∧ z ≠ P y ∧ P z ≠ M y
    have hYcard : ∀ x, c - 2 * k ≤ (Y x).card ∧ (Y x).card ≤ c := by
      intro x
      constructor
      · have hcomp : Part x.1 \ Y x ⊆ X := by
          intro y hy
          have h1 := (𝒡.mp                hy).1
          have h2 := (𝒡.mp                hy).2
          simp only [Y, 𝒜                , h1, true_and, not_not] at h2
          exact 𝒜.mpr                 ⟨𝒞               _, h2⟩
        have hbad : (Part x.1 \ Y x).card ≤ 2 * k := hXcard ▸ 𝒴                   hcomp
        have hsplit := 𝒪                                  (𝒺                    (fun y => P y ≠ M y) (Part x.1))
        change (Part x.1 \ Y x).card + (Y x).card = (Part x.1).card at hsplit
        have hPcard : (Part x.1).card = c := card_part_eq r c x.1
        omega
      · calc
          (Y x).card ≤ (Part x.1).card := 𝒿                     _ _
          _ = c := card_part_eq r c x.1
    have hZcard : ∀ x y, c - 2 * k - 3 ≤ (Z x y).card ∧ (Z x y).card ≤ c := by
      intro x y
      constructor
      · let B2 : Finset (Vertex r c) := {y, P y, P (M y)}
        have hcomp : Part x.1 \ Z x y ⊆ X ∪ B2 := by
          intro z hz
          have hzP := (𝒡.mp                hz).1
          have hnot := (𝒡.mp                hz).2
          simp only [Z, 𝒜                , hzP, true_and] at hnot
          by_cases h1 : P z = M z
          · exact 𝒨                     _ (𝒜.mpr                 ⟨𝒞               _, h1⟩)
          · by_cases h2 : z = y
            · exact 𝒭                      _ (by simp [B2, h2])
            · by_cases h3 : z = P y
              · exact 𝒭                      _ (by simp [B2, h3])
              · have h4 : P z = M y := by by_contra hc; exact hnot ⟨h1, h2, h3, hc⟩
                have : z = P (M y) := by rw [← h4, hPM.1 z]
                exact 𝒭                      _ (by simp [B2, this])
        have hB2 : B2.card ≤ 3 := by
          calc
            B2.card ≤ ({y} : Finset _).card + ({P y, P (M y)} : Finset _).card :=
              𝒳                    {y} {P y, P (M y)}
            _ ≤ 1 + 2 := 𝓔              (by simp) 𝓇                 
            _ = 3 := rfl
        have hbad : (Part x.1 \ Z x y).card ≤ 2 * k + 3 := by
          calc
            (Part x.1 \ Z x y).card ≤ (X ∪ B2).card := 𝒴                   hcomp
            _ ≤ X.card + B2.card := 𝒳                    _ _
            _ ≤ 2 * k + 3 := by rw [hXcard]; omega
        have hsplit : (Part x.1 \ Z x y).card + (Z x y).card = (Part x.1).card :=
          𝒪                                  (𝒺                    _ (Part x.1))
        have hPcard : (Part x.1).card = c := card_part_eq r c x.1
        omega
      · calc
          (Z x y).card ≤ (Part x.1).card := 𝒿                     _ _
          _ = c := card_part_eq r c x.1
    have hiff : ∀ t : Vertex r c × Vertex r c × Vertex r c,
        GoodTriple M ex P t.1 t.2.1 t.2.2 ↔ t.1 ∈ X ∧ t.2.1 ∈ Y t.1 ∧ t.2.2 ∈ Z t.1 t.2.1 := by
      rintro ⟨x, y, z⟩
      constructor
      · rintro ⟨h6, _, _, _, hPxMx, hPyMy, hPzMz, hPzMy, hxy1, hxz1⟩
        unfold SixDistinct at h6
        rcases h6 with ⟨_, _, ⟨_, hyz, _⟩, ⟨hPyz, _⟩, _⟩
        refine ⟨𝒜.mpr                 ⟨𝒞               _, hPxMx⟩,
          𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒞               _, hxy1.symm⟩, hPyMy⟩,
          𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒞               _, hxz1.symm⟩,
            hPzMz, hyz.symm, hPyz.symm, hPzMy⟩⟩
      · rintro ⟨hx, hy, hz⟩
        have hPxMx : P x = M x := (𝒜.mp                 hx).2
        have hy1 : y.1 = x.1 := (𝒜.mp                 (𝒜.mp                 hy).1).2
        have hPyMy : P y ≠ M y := (𝒜.mp                 hy).2
        have hz1 : z.1 = x.1 := (𝒜.mp                 (𝒜.mp                 hz).1).2
        obtain ⟨hPzMz, hzy, hzPy, hPzMy⟩ := (𝒜.mp                 hz).2
        have hPy_x : (P y).1 ≠ x.1 := hy1 ▸ hPM.2 y
        have hPz_y : (P z).1 ≠ y.1 := by rw [hy1, ← hz1]; exact hPM.2 z
        have hPx_z : (P x).1 ≠ z.1 := by rw [hz1]; exact hPM.2 x
        have hMPx : M (P x) = x := by rw [hPxMx, hM.1 x]
        have hPPx : P (P x) = M (P x) := by rw [hPM.1 x, hMPx]
        have hxy : x ≠ y := fun h => hPyMy (h ▸ hPxMx)
        have hPxy : P x ≠ y := fun h => hPyMy (h ▸ hPPx)
        have hxPy : x ≠ P y := fun h => hPxy (by rw [h, hPM.1 y])
        have hPxPy : P x ≠ P y := fun h => hxy (matching_injective hPM h)
        have hxz : x ≠ z := fun h => hPzMz (h ▸ hPxMx)
        have hPxz : P x ≠ z := fun h => hPzMz (h ▸ hPPx)
        have hxPz : x ≠ P z := fun h => hPxz (by rw [h, hPM.1 z])
        have hPxPz : P x ≠ P z := fun h => hxz (matching_injective hPM h)
        have hyPz : y ≠ P z := fun h => hzPy (by rw [h, hPM.1 z])
        have hPyPz : P y ≠ P z := fun h => hzy (matching_injective hPM h).symm
        refine ⟨?_, hPy_x, hPz_y, hPx_z, hPxMx, hPyMy, hPzMz, hPzMy, hy1.symm, hz1.symm⟩
        unfold SixDistinct
        exact ⟨⟨(matching_ne_self hPM x).symm, hxy, hxPy, hxz, hxPz⟩, ⟨hPxy, hPxPy, hPxz, hPxPz⟩,
          ⟨(matching_ne_self hPM y).symm, hzy.symm, hyPz⟩, ⟨hzPy.symm, hPyPz⟩, (matching_ne_self hPM z).symm⟩
    have hcard_eq :
        (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          GoodTriple M ex P t.1 t.2.1 t.2.2).card = ∑ x ∈ X, ∑ y ∈ Y x, (Z x y).card := by
      let S := X.sigma fun x => (Y x).sigma fun y => Z x y
      have hbij :
          (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            GoodTriple M ex P t.1 t.2.1 t.2.2).card = S.card := by
        refine 𝒸               (fun t _ => ⟨t.1, ⟨t.2.1, t.2.2⟩⟩) ?_ ?_ ?_
        · intro t ht
          have h := (hiff t).mp (𝒜.mp                 ht).2
          simp [S, h]
        · intro t₁ _ t₂ _ h
          rcases t₁ with ⟨x₁, y₁, z₁⟩; rcases t₂ with ⟨x₂, y₂, z₂⟩
          have h1 : x₁ = x₂ := congrArg Sigma.fst h
          subst h1
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          have h3 : y₁ = y₂ := congrArg Sigma.fst h2
          subst h3
          have h4 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
          subst h4; rfl
        · intro s hs
          simp only [S, 𝓅               ] at hs
          refine ⟨(s.1, s.2.1, s.2.2), 𝒜.mpr                 ⟨𝒞               _,
            (hiff _).mpr ⟨hs.1, hs.2.1, hs.2.2⟩⟩, rfl⟩
      rw [hbij, 𝓊                ]
      refine 𝒩                rfl fun x _ => 𝓊                 _ _
    rw [hcard_eq]
    constructor
    · calc
        2 * k * (c - 2 * k - 3) ^ 2
            = X.card * ((c - 2 * k - 3) * (c - 2 * k - 3)) := by rw [hXcard, sq]
        _ = ∑ _x ∈ X, (c - 2 * k - 3) * (c - 2 * k - 3) := by rw [𝒢               , smul_eq_mul]
        _ ≤ ∑ x ∈ X, (Y x).card * (c - 2 * k - 3) := by
              refine 𝒣                 fun x _ => 𝒠                    _ ?_
              have := (hYcard x).1; omega
        _ = ∑ x ∈ X, ∑ _y ∈ Y x, (c - 2 * k - 3) := by
              refine 𝒩                rfl fun x _ => by rw [𝒢               , smul_eq_mul]
        _ ≤ ∑ x ∈ X, ∑ y ∈ Y x, (Z x y).card :=
              𝒣                 fun x _ => 𝒣                 fun y _ => (hZcard x y).1
    · calc
        ∑ x ∈ X, ∑ y ∈ Y x, (Z x y).card
            ≤ ∑ x ∈ X, ∑ _y ∈ Y x, c :=
              𝒣                 fun x _ => 𝒣                 fun y _ => (hZcard x y).2
        _ = ∑ x ∈ X, (Y x).card * c := by
              refine 𝒩                rfl fun x _ => by rw [𝒢               , smul_eq_mul]
        _ ≤ ∑ _x ∈ X, c * c :=
              𝒣                 fun x _ => 𝒠                    _ (hYcard x).2
        _ = 2 * k * c ^ 2 := by rw [𝒢               , hXcard, smul_eq_mul, sq]
  -- Count reverse-good triples per `Q ∈ NK M (k - 1)`
  have hQ_general : ∀ Q ∈ NK M (k - 1),
      (returnCount M Q - 2 * k) * (c - 2 * k - 6) ≤
        (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card ∧
      (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card ≤
        returnCount M Q * c := by
    intro Q hQ
    obtain ⟨hQM, hQag⟩ := mem_NK.mp hQ
    let Ret : Finset (Vertex r c) := 𝒝.filter           fun x => (Q (M x)).1 = x.1
    let X : Finset (Vertex r c) := Ret.filter fun x => Q x ≠ M x
    have hXcard : returnCount M Q - 2 * k ≤ X.card ∧ X.card ≤ returnCount M Q := by
      have hcomp : Ret \ X ⊆ 𝒝.filter           fun x => Q x = M x := by
        intro x hx
        have h1 := (𝒡.mp                hx).1
        have h2 := (𝒡.mp                hx).2
        simp only [X, 𝒜                , h1, true_and, not_not] at h2
        exact 𝒜.mpr                 ⟨𝒞               _, h2⟩
      have hbad : (Ret \ X).card ≤ 2 * (k - 1) := hQag ▸ 𝒴                   hcomp
      have hsplit : (Ret \ X).card + X.card = Ret.card :=
        𝒪                                  (𝒺                    _ Ret)
      have hRet : Ret.card = returnCount M Q := rfl
      omega
    let Part (i : Fin r) : Finset (Vertex r c) := 𝒝.filter           fun v => v.1 = i
    let Y (x : Vertex r c) : Finset (Vertex r c) :=
      let z := Q (M x)
      (Part x.1).filter fun y =>
        Q y ≠ M y ∧ y ≠ x ∧ y ≠ Q x ∧ y ≠ z ∧ y ≠ Q z ∧ Q x ≠ M y ∧ Q y ≠ M z
    have hYcard : ∀ x, c - 2 * k - 6 ≤ (Y x).card ∧ (Y x).card ≤ c := by
      intro x
      let z := Q (M x)
      constructor
      · let B1 : Finset (Vertex r c) := 𝒝.filter           fun y => Q y = M y
        let B2 : Finset (Vertex r c) := {x, Q x, z, Q z, M (Q x), Q (M z)}
        have hcomp : Part x.1 \ Y x ⊆ B1 ∪ B2 := by
          intro y hy
          have hyP := (𝒡.mp                hy).1
          have hnot := (𝒡.mp                hy).2
          simp only [Y, 𝒜                , hyP, true_and] at hnot
          by_cases h1 : Q y = M y
          · exact 𝒨                     _ (𝒜.mpr                 ⟨𝒞               _, h1⟩)
          · by_cases h2 : y = x ∨ y = Q x ∨ y = z ∨ y = Q z
            · exact 𝒭                      _ (by rcases h2 with rfl | rfl | rfl | rfl <;> simp [B2])
            · push Not at h2
              by_cases h3 : Q x = M y
              · have : y = M (Q x) := by rw [h3, hM.1 y]
                exact 𝒭                      _ (by simp [B2, this])
              · have h4 : Q y = M z := by
                  by_contra hc; exact hnot ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3, hc⟩
                have : y = Q (M z) := by rw [← h4, hQM.1 y]
                exact 𝒭                      _ (by simp [B2, this])
        have hB2 : B2.card ≤ 6 := by
          have : B2 = {x, Q x} ∪ ({z, Q z} ∪ {M (Q x), Q (M z)}) := by
            ext u; simp only [B2, 𝓜               , 𝓙                , 𝓰                   ]; tauto
          rw [this]
          calc
            ({x, Q x} ∪ ({z, Q z} ∪ {M (Q x), Q (M z)}) : Finset _).card
                ≤ ({x, Q x} : Finset _).card + (({z, Q z} ∪ {M (Q x), Q (M z)}) : Finset _).card :=
                  𝒳                    _ _
            _ ≤ 2 + (({z, Q z} : Finset _).card + ({M (Q x), Q (M z)} : Finset _).card) :=
                  𝓔              𝓇                  (𝒳                    _ _)
            _ ≤ 2 + (2 + 2) :=
                  𝔨                   (𝓔              𝓇                  𝓇                 ) _
            _ = 6 := rfl
        have hbad : (Part x.1 \ Y x).card ≤ 2 * k + 6 := by
          calc
            (Part x.1 \ Y x).card ≤ (B1 ∪ B2).card := 𝒴                   hcomp
            _ ≤ B1.card + B2.card := 𝒳                    _ _
            _ ≤ 2 * k + 6 := by have hB1 : B1.card = 2 * (k - 1) := hQag; omega
        have hsplit : (Part x.1 \ Y x).card + (Y x).card = (Part x.1).card :=
          𝒪                                  (𝒺                    _ (Part x.1))
        have hPcard : (Part x.1).card = c := card_part_eq r c x.1
        omega
      · calc
          (Y x).card ≤ (Part x.1).card := 𝒿                     _ _
          _ = c := card_part_eq r c x.1
    have hiff : ∀ t : Vertex r c × Vertex r c × Vertex r c,
        RevGoodTriple M ex Q t.1 t.2.1 t.2.2 ↔
          t.1 ∈ X ∧ t.2.1 ∈ Y t.1 ∧ t.2.2 = Q (M t.1) := by
      rintro ⟨x, y, z⟩
      dsimp only
      constructor
      · rintro ⟨h6, _, _, hQzMx, hQxMx, hQyMy, hQxMy, hQyMz, hxy1, hxz1⟩
        have hzEq : z = Q (M x) := by rw [← hQzMx, hQM.1 z]
        unfold SixDistinct at h6
        rcases h6 with ⟨⟨_, hxy, _, _, _⟩, ⟨hQxy, _, _, _⟩, ⟨_, hyz, hyQz⟩, _, _⟩
        refine ⟨𝒜.mpr                
            ⟨𝒜.mpr                 ⟨𝒞               _, hzEq ▸ hxz1.symm⟩, hQxMx⟩,
          𝒜.mpr                
            ⟨𝒜.mpr                 ⟨𝒞               _, hxy1.symm⟩,
              hQyMy, hxy.symm, hQxy.symm, hzEq ▸ hyz, hzEq ▸ hyQz, hQxMy, hzEq ▸ hQyMz⟩, hzEq⟩
      · rintro ⟨hx, hy, rfl⟩
        have hret : (Q (M x)).1 = x.1 := (𝒜.mp                 (𝒜.mp                 hx).1).2
        have hQxMx : Q x ≠ M x := (𝒜.mp                 hx).2
        have hy1 : y.1 = x.1 := (𝒜.mp                 (𝒜.mp                 hy).1).2
        obtain ⟨hQyMy, hyx, hyQx, hyz, hyQz, hQxMy, hQyMz⟩ := (𝒜.mp                 hy).2
        have hQzMx : Q (Q (M x)) = M x := hQM.1 (M x)
        have hQx_y : (Q x).1 ≠ y.1 := hy1 ▸ hQM.2 x
        have hQy_z : (Q y).1 ≠ (Q (M x)).1 := by rw [hret, ← hy1]; exact hQM.2 y
        have hxz : x ≠ Q (M x) := fun h => hQxMx (by conv_lhs => rw [h]; rw [hQM.1])
        have hxQz : x ≠ Q (Q (M x)) := by rw [hQzMx]; exact (matching_ne_self hM x).symm
        have hQxz : Q x ≠ Q (M x) := fun h => matching_ne_self hM x (matching_injective hQM h).symm
        have hQxQz : Q x ≠ Q (Q (M x)) := by rw [hQzMx]; exact hQxMx
        have hxQy : x ≠ Q y := fun h => hyQx (by rw [h, hQM.1 y])
        have hQxQy : Q x ≠ Q y := fun h => hyx (matching_injective hQM h).symm
        have hQyz : Q y ≠ Q (M x) := fun h => hyQz (by rw [← h, hQM.1 y])
        have hQyQz : Q y ≠ Q (Q (M x)) := fun h => hyz (matching_injective hQM h)
        refine ⟨?_, hQx_y, hQy_z, hQzMx, hQxMx, hQyMy, hQxMy, hQyMz, hy1.symm, hret.symm⟩
        unfold SixDistinct
        exact ⟨⟨(matching_ne_self hQM x).symm, hyx.symm, hxQy, hxz, hxQz⟩,
          ⟨hyQx.symm, hQxQy, hQxz, hQxQz⟩,
          ⟨(matching_ne_self hQM y).symm, hyz, hyQz⟩,
          ⟨hQyz, hQyQz⟩, (matching_ne_self hQM (Q (M x))).symm⟩
    have hcard_eq :
        (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
          RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card = ∑ x ∈ X, (Y x).card := by
      let S := X.sigma Y
      have hbij :
          (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card = S.card := by
        refine 𝒸               (fun t _ => ⟨t.1, t.2.1⟩) ?_ ?_ ?_
        · intro t ht
          have h := (hiff t).mp (𝒜.mp                 ht).2
          simp [S, h.1, h.2.1]
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := (hiff t₁).mp (𝒜.mp                 ht₁).2
          have h2 := (hiff t₂).mp (𝒜.mp                 ht₂).2
          rcases t₁ with ⟨x₁, y₁, z₁⟩; rcases t₂ with ⟨x₂, y₂, z₂⟩
          have hx : x₁ = x₂ := congrArg Sigma.fst h
          subst hx
          have hy : y₁ = y₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          subst hy
          have hz : z₁ = z₂ := h1.2.2.trans h2.2.2.symm
          subst hz; rfl
        · intro s hs
          simp only [S, 𝓅               ] at hs
          refine ⟨(s.1, s.2, Q (M s.1)), 𝒜.mpr                 ⟨𝒞               _,
            (hiff _).mpr ⟨hs.1, hs.2, rfl⟩⟩, rfl⟩
      rw [hbij, 𝓊                ]
    rw [hcard_eq]
    constructor
    · calc
        (returnCount M Q - 2 * k) * (c - 2 * k - 6)
            ≤ X.card * (c - 2 * k - 6) := 𝒠                    _ hXcard.1
        _ = ∑ _x ∈ X, (c - 2 * k - 6) := by rw [𝒢               , smul_eq_mul]
        _ ≤ ∑ x ∈ X, (Y x).card := 𝒣                 fun x _ => (hYcard x).1
    · calc
        ∑ x ∈ X, (Y x).card ≤ ∑ _x ∈ X, c := 𝒣                 fun x _ => (hYcard x).2
        _ = X.card * c := by rw [𝒢               , smul_eq_mul]
        _ ≤ returnCount M Q * c := 𝒠                    _ hXcard.2
  have hret_le_rc : ∀ Q : Partners r c, returnCount M Q ≤ r * c := fun Q => by
    calc
      returnCount M Q ≤ (𝒝           : Finset (Vertex r c)).card := 𝒿                     _ _
      _ = r * c := by simp [Vertex]
  constructor
  · calc
      (lo - 2 * k) * (c - 2 * k - 6) * F.card
          = ∑ _Q ∈ F, (lo - 2 * k) * (c - 2 * k - 6) := by
            rw [𝒢               , smul_eq_mul, mul_comm]
      _ ≤ ∑ Q ∈ F, (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card := by
            refine 𝒣                 fun Q hQ => ?_
            have h1 := (hQ_general Q (hFsub hQ)).1
            have h2 := (hFret Q hQ).1
            exact le_trans (𝒠                    _ (Nat.sub_le_sub_right h2 _)) h1
      _ ≤ ∑ Q ∈ NK M (k - 1), (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card :=
            𝔓                           hFsub
      _ = ∑ P ∈ NK M k, (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            GoodTriple M ex P t.1 t.2.1 t.2.2).card := hdc.symm
      _ ≤ ∑ _P ∈ NK M k, 2 * k * c ^ 2 := 𝒣                 fun P hP => (hP_bounds P hP).2
      _ = 2 * k * c ^ 2 * (NK M k).card := by rw [𝒢               , smul_eq_mul, mul_comm]
  · have hsplitQ : NK M (k - 1) = F ∪ (NK M (k - 1) \ F) := (𝔿                            hFsub).symm
    have hdisjQ : Disjoint F (NK M (k - 1) \ F) := 𝕍                    
    calc
      2 * k * (c - 2 * k - 3) ^ 2 * (NK M k).card
          = ∑ _P ∈ NK M k, 2 * k * (c - 2 * k - 3) ^ 2 := by
            rw [𝒢               , smul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ NK M k, (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            GoodTriple M ex P t.1 t.2.1 t.2.2).card :=
            𝒣                 fun P hP => (hP_bounds P hP).1
      _ = ∑ Q ∈ NK M (k - 1), (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card := hdc
      _ = (∑ Q ∈ F, (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card) +
          (∑ Q ∈ NK M (k - 1) \ F, (𝒝.filter           fun t : Vertex r c × Vertex r c × Vertex r c =>
            RevGoodTriple M ex Q t.1 t.2.1 t.2.2).card) := by
            conv_lhs => rw [hsplitQ]
            rw [𝔌                hdisjQ]
      _ ≤ (∑ _Q ∈ F, hi * c) + (∑ _Q ∈ NK M (k - 1) \ F, r * c * c) := by
            refine 𝓔              (𝒣                 fun Q hQ => ?_) (𝒣                 fun Q hQ => ?_)
            · exact le_trans (hQ_general Q (hFsub hQ)).2
                (𝒠                    _ (hFret Q hQ).2)
            · exact le_trans (hQ_general Q (𝒡.mp                hQ).1).2
                (𝒠                    _ (hret_le_rc Q))
      _ = hi * c * F.card + r * c * c * (NK M (k - 1) \ F).card := by
            simp only [𝒢               , smul_eq_mul, mul_comm]

/-- For `r = 2`, every matching `Q` deterministically has `returnCount M Q = 2 * c`. -/
private lemma returnCount_eq_two_mul_of_r_eq_two {c : ℕ} {M Q : Partners 2 c}
    (hM : IsMatching M) (hQ : IsMatching Q) :
    returnCount M Q = 2 * c := by
  classical
  have hall : ∀ x : Vertex 2 c, (Q (M x)).1 = x.1 := by
    intro x
    have h1 := hM.2 x
    have h2 := hQ.2 (M x)
    have hx : x.1.val < 2 := x.1.isLt
    have hm : (M x).1.val < 2 := (M x).1.isLt
    have hq : (Q (M x)).1.val < 2 := (Q (M x)).1.isLt
    exact Fin.ext (by
      have h1' : (M x).1.val ≠ x.1.val := fun h => h1 (Fin.ext h)
      have h2' : (Q (M x)).1.val ≠ (M x).1.val := fun h => h2 (Fin.ext h)
      omega)
  have hEq : (𝒝.filter           fun x : Vertex 2 c => (Q (M x)).1 = x.1) = 𝒝           := by
    ext x; simp [hall x]
  change (𝒝.filter           fun x : Vertex 2 c => (Q (M x)).1 = x.1).card = 2 * c
  rw [hEq]
  simp [Vertex]

end SwitchBijection

/-! ## Section 3: Pure-integer hypergeometric Chebyshev bound -/

section HypergeometricChebyshev

private lemma card_powersetCard_mem {α : Type*} [DecidableEq α]
    (s : Finset α) {x : α} (hx : x ∈ s) (m : ℕ) (hm : 1 ≤ m) :
    ((s.powersetCard m).filter fun T => x ∈ T).card = (s.card - 1).choose (m - 1) := by
  have hbij : ((s.powersetCard m).filter fun T => x ∈ T).card =
      ((s.erase x).powersetCard (m - 1)).card := by
    refine 𝒸               (fun T _ => T.erase x) ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTm, hxT⟩ := 𝒜.mp                 hT
      obtain ⟨hTsub, hTcard⟩ := 𝒲.mp                       hTm
      refine 𝒲.mpr                       ⟨𝓸                         x hTsub, ?_⟩
      have := 𝒻                         hxT; omega
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hx1 := (𝒜.mp                 hT₁).2
      have hx2 := (𝒜.mp                 hT₂).2
      rw [← 𝓓                   hx1, ← 𝓓                   hx2, hEq]
    · intro U hU
      obtain ⟨hUsub, hUcard⟩ := 𝒲.mp                       hU
      have hxU : x ∉ U := fun h => (𝒤.mp                (hUsub h)).1 rfl
      refine ⟨insert x U, ?_, 𝓴                   hxU⟩
      rw [𝒜                , 𝒲                      ]
      refine ⟨⟨?_, ?_⟩, 𝓫                      x U⟩
      · intro y hy
        rcases 𝓙.mp                 hy with rfl | hyU
        · exact hx
        · exact 𝔃                   x s (hUsub hyU)
      · rw [𝓱                            hxU, hUcard]; omega
  rw [hbij, 𝓥                       , 𝓀                        hx]

private lemma card_powersetCard_mem_two {α : Type*} [DecidableEq α]
    (s : Finset α) {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (m : ℕ) (hm : 2 ≤ m) :
    ((s.powersetCard m).filter fun T => x ∈ T ∧ y ∈ T).card = (s.card - 2).choose (m - 2) := by
  have hbij : ((s.powersetCard m).filter fun T => x ∈ T ∧ y ∈ T).card =
      (((s.erase x).erase y).powersetCard (m - 2)).card := by
    refine 𝒸               (fun T _ => (T.erase x).erase y) ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTm, hxT, hyT⟩ := 𝒜.mp                 hT
      obtain ⟨hTsub, hTcard⟩ := 𝒲.mp                       hTm
      refine 𝒲.mpr                      
        ⟨𝓸                         y (𝓸                         x hTsub), ?_⟩
      have hyT' : y ∈ T.erase x := 𝒤.mpr                ⟨hxy.symm, hyT⟩
      have h1 := 𝒻                         hyT'
      have h2 := 𝒻                         hxT
      omega
    · intro T₁ hT₁ T₂ hT₂ hEq
      obtain ⟨_, hx1, hy1⟩ := 𝒜.mp                 hT₁
      obtain ⟨_, hx2, hy2⟩ := 𝒜.mp                 hT₂
      have hy1' : y ∈ T₁.erase x := 𝒤.mpr                ⟨hxy.symm, hy1⟩
      have hy2' : y ∈ T₂.erase x := 𝒤.mpr                ⟨hxy.symm, hy2⟩
      have hT12 : T₁.erase x = T₂.erase x := by
        rw [← 𝓓                   hy1', ← 𝓓                   hy2', hEq]
      rw [← 𝓓                   hx1, ← 𝓓                   hx2, hT12]
    · intro U hU
      obtain ⟨hUsub, hUcard⟩ := 𝒲.mp                       hU
      have hyU : y ∉ U := fun h => (𝒤.mp                (hUsub h)).1 rfl
      have hxU : x ∉ U := fun h => (𝒤.mp                (𝒤.mp                (hUsub h)).2).1 rfl
      have hxins : x ∉ insert y U := by simp [hxy, hxU]
      refine ⟨insert x (insert y U), ?_, ?_⟩
      · rw [𝒜                , 𝒲                      ]
        refine ⟨⟨?_, ?_⟩, 𝓫                      _ _,
          𝕈                        (𝓫                      _ _)⟩
        · intro z hz
          rcases 𝓙.mp                 hz with rfl | hz'
          · exact hx
          · rcases 𝓙.mp                 hz' with rfl | hzU
            · exact hy
            · exact 𝔃                   x s (𝔃                   y (s.erase x) (hUsub hzU))
        · rw [𝓱                            hxins, 𝓱                            hyU, hUcard]
          omega
      · rw [𝓴                   hxins, 𝓴                   hyU]
  have hy_mem : y ∈ s.erase x := 𝒤.mpr                ⟨hxy.symm, hy⟩
  rw [hbij, 𝓥                       , 𝓀                        hy_mem, 𝓀                        hx,
    Nat.sub_sub]

/-- Pure-integer hypergeometric Chebyshev bound:
for `A ⊆ s`, `2 ≤ s.card`, `m ≤ s.card`, and any `d : ℕ`:
`# {T ∈ powersetCard m s | d * s.card < |s.card * |A ∩ T| - |A| * m|} * d^2 ≤ s.card * C(|s|, m)`. -/
private lemma hypergeometric_chebyshev {α : Type*} [DecidableEq α]
    (s A : Finset α) (hAs : A ⊆ s) (hs2 : 2 ≤ s.card) {m : ℕ} (hms : m ≤ s.card) (d : ℕ) :
    ((s.powersetCard m).filter fun T =>
      ((d * s.card : ℕ) : ℤ) < |((s.card * (A ∩ T).card : ℕ) : ℤ) - ((A.card * m : ℕ) : ℤ)|).card
      * d ^ 2 ≤ s.card * s.card.choose m := by
  set N := s.card
  set a := A.card
  have haN : a ≤ N := 𝒴                   hAs
  -- First moment: `N * ∑ |A ∩ T| = a * m * C(N, m)`
  have hM1 : N * ∑ T ∈ s.powersetCard m, (A ∩ T).card = a * m * N.choose m := by
    have h1 : ∑ T ∈ s.powersetCard m, (A ∩ T).card =
        ∑ x ∈ A, ((s.powersetCard m).filter fun T => x ∈ T).card := by
      have : ∀ T : Finset α, (A ∩ T).card = ∑ x ∈ A, if x ∈ T then 1 else 0 := by
        intro T
        rw [← 𝓈                 ]
        congr 1
      simp_rw [this]
      rw [𝓾              ]
      refine 𝒩                rfl fun x _ => by rw [𝓈                 ]
    rw [h1]
    rcases 𝔩                  m with rfl | hmpos
    · have h0 : ∀ x ∈ A, ((s.powersetCard 0).filter fun T => x ∈ T).card = 0 := by
        intro x _
        rw [𝓋                  , 𝓷                         ]
        intro T hT
        have hT0 : T = ∅ := 𝓋.mp                   (𝒲.mp                       hT).2
        rw [hT0]; exact 𝓄                   x
      rw [𝓖                  h0]; simp
    · have hconst : ∀ x ∈ A, ((s.powersetCard m).filter fun T => x ∈ T).card =
          (N - 1).choose (m - 1) := fun x hx => card_powersetCard_mem s (hAs hx) m hmpos
      rw [𝒩                rfl hconst, 𝒢               , smul_eq_mul]
      have hch : N * (N - 1).choose (m - 1) = m * N.choose m := by
        have h := 𝓺                         (N - 1) (m - 1)
        have hN1 : N - 1 + 1 = N := by omega
        have hm1 : m - 1 + 1 = m := by omega
        rw [hN1, hm1] at h
        linarith
      calc
        N * (a * (N - 1).choose (m - 1)) = a * (N * (N - 1).choose (m - 1)) := by ring
        _ = a * (m * N.choose m) := by rw [hch]
        _ = a * m * N.choose m := by ring
  -- Second factorial moment: `N * (N - 1) * ∑ |A ∩ T| * (|A ∩ T| - 1) = a * (a - 1) * m * (m - 1) * C(N, m)`
  have hM2 : N * (N - 1) * ∑ T ∈ s.powersetCard m, (A ∩ T).card * ((A ∩ T).card - 1) =
      a * (a - 1) * m * (m - 1) * N.choose m := by
    let PairsA : Finset (α × α) := (A ×ˢ A).filter fun p => p.1 ≠ p.2
    have hPairsA : PairsA.card = a * (a - 1) := by
      have h1 : PairsA = A.biUnion fun x => (A.erase x).map
          ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩
        simp only [PairsA, 𝒜                , 𝔆                 , 𝒦                 ,
          𝓩             , 𝒤               ]
        constructor
        · rintro ⟨⟨hx, hy⟩, hne⟩; exact ⟨x, hx, y, ⟨hne.symm, hy⟩, rfl⟩
        · rintro ⟨x', hx', y', ⟨hne, hy'⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨⟨hx', hy'⟩, hne.symm⟩
      rw [h1, 𝒯                  ]
      · have hconst : ∀ x ∈ A, ((A.erase x).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩).card = a - 1 := by
          intro x hx; rw [𝔫              , 𝓀                        hx]
        rw [𝒩                rfl hconst, 𝒢               , smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro p h1 h2
        simp only [𝓩             ] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hEq⟩ := h2
        exact hne (Prod.mk.inj hEq).1.symm
    have h2 : ∑ T ∈ s.powersetCard m, (A ∩ T).card * ((A ∩ T).card - 1) =
        ∑ p ∈ PairsA, ((s.powersetCard m).filter fun T => p.1 ∈ T ∧ p.2 ∈ T).card := by
      have hterm : ∀ T : Finset α, (A ∩ T).card * ((A ∩ T).card - 1) =
          ∑ p ∈ PairsA, if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0 := by
        intro T
        rw [← 𝓈                 ]
        let U := A ∩ T
        have hEq : (PairsA.filter fun p => p.1 ∈ T ∧ p.2 ∈ T) =
            U.biUnion fun x => (U.erase x).map
              ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
          ext ⟨x, y⟩
          simp only [PairsA, U, 𝒜                , 𝔆                 , 𝒦                 ,
            𝓩             , 𝒤               , 𝔎               ]
          constructor
          · rintro ⟨⟨⟨hxA, hyA⟩, hne⟩, hxT, hyT⟩
            exact ⟨x, ⟨hxA, hxT⟩, y, ⟨hne.symm, hyA, hyT⟩, rfl⟩
          · rintro ⟨x', ⟨hxA, hxT⟩, y', ⟨hne, hyA, hyT⟩, hEq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact ⟨⟨⟨hxA, hyA⟩, hne.symm⟩, hxT, hyT⟩
        rw [hEq, 𝒯                  ]
        · have hc : ∀ x ∈ U, ((U.erase x).map
              ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩).card = U.card - 1 := by
            intro x hx; rw [𝔫              , 𝓀                        hx]
          rw [𝒩                rfl hc, 𝒢               , smul_eq_mul]
        · intro x₁ _ x₂ _ hne
          rw [𝒶             , 𝒥                   ]
          intro p h1 h2
          simp only [𝓩             ] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hEq⟩ := h2
          exact hne (Prod.mk.inj hEq).1.symm
      simp_rw [hterm]
      rw [𝓾              ]
      refine 𝒩                rfl fun p _ => by rw [𝓈                 ]
    rw [h2]
    by_cases hm2 : 2 ≤ m
    · have hconst : ∀ p ∈ PairsA, ((s.powersetCard m).filter fun T => p.1 ∈ T ∧ p.2 ∈ T).card =
          (N - 2).choose (m - 2) := by
        intro p hp
        obtain ⟨hpA, hne⟩ := 𝒜.mp                 hp
        obtain ⟨h1, h2⟩ := 𝔆.mp                  hpA
        exact card_powersetCard_mem_two s (hAs h1) (hAs h2) hne m hm2
      rw [𝒩                rfl hconst, 𝒢               , hPairsA, smul_eq_mul]
      have hch1 : N * (N - 1).choose (m - 1) = m * N.choose m := by
        have h := 𝓺                         (N - 1) (m - 1)
        have hN1 : N - 1 + 1 = N := by omega
        have hm1 : m - 1 + 1 = m := by omega
        rw [hN1, hm1] at h; linarith
      have hch2 : (N - 1) * (N - 2).choose (m - 2) = (m - 1) * (N - 1).choose (m - 1) := by
        have h := 𝓺                         (N - 2) (m - 2)
        have hN2 : N - 2 + 1 = N - 1 := by omega
        have hm2' : m - 2 + 1 = m - 1 := by omega
        rw [hN2, hm2'] at h; linarith
      calc
        N * (N - 1) * (a * (a - 1) * (N - 2).choose (m - 2))
            = a * (a - 1) * (N * ((N - 1) * (N - 2).choose (m - 2))) := by ring
        _ = a * (a - 1) * ((m - 1) * (N * (N - 1).choose (m - 1))) := by rw [hch2]; ring
        _ = a * (a - 1) * ((m - 1) * (m * N.choose m)) := by rw [hch1]
        _ = a * (a - 1) * m * (m - 1) * N.choose m := by ring
    · have hzero : ∀ p ∈ PairsA, ((s.powersetCard m).filter fun T => p.1 ∈ T ∧ p.2 ∈ T).card = 0 := by
        intro p hp
        have hne := (𝒜.mp                 hp).2
        rw [𝓋                  , 𝓷                         ]
        intro T hT ⟨h1, h2⟩
        have hpair : ({p.1, p.2} : Finset α) ⊆ T := by
          intro z hz; rcases 𝓙.mp                 hz with rfl | hz'
          · exact h1
          · rw [𝓰.mp                    hz']; exact h2
        have hcard : 2 ≤ T.card := by
          calc
            2 = ({p.1, p.2} : Finset α).card := (𝕐                hne).symm
            _ ≤ T.card := 𝒴                   hpair
        have := (𝒲.mp                       hT).2
        omega
      rw [𝓖                  hzero]
      have hm01 : m * (m - 1) = 0 := by
        cases m with
        | zero => simp
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; simp
      have : a * (a - 1) * m * (m - 1) * N.choose m = a * (a - 1) * (m * (m - 1)) * N.choose m := by ring
      rw [this, hm01]; simp
  -- Exact integer variance identity:
  -- `(N - 1) * ∑ (N * |A ∩ T| - a * m)^2 = a * m * (N - a) * (N - m) * C(N, m)`
  have hvar : ((N - 1 : ℕ) : ℤ) *
      ∑ T ∈ s.powersetCard m, (((N * (A ∩ T).card : ℕ) : ℤ) - ((a * m : ℕ) : ℤ)) ^ 2 =
      ((a * m * (N - a) * (N - m) * N.choose m : ℕ) : ℤ) := by
    have hsq : ∀ T ∈ s.powersetCard m,
        (((N * (A ∩ T).card : ℕ) : ℤ) - ((a * m : ℕ) : ℤ)) ^ 2 =
          (N : ℤ) ^ 2 * (((A ∩ T).card * ((A ∩ T).card - 1) : ℕ) : ℤ) +
          ((N : ℤ) ^ 2 - 2 * (N : ℤ) * (a : ℤ) * (m : ℤ)) * ((A ∩ T).card : ℤ) +
          ((a : ℤ) * (m : ℤ)) ^ 2 := by
      intro T _
      have hy : (((A ∩ T).card * ((A ∩ T).card - 1) : ℕ) : ℤ) =
          ((A ∩ T).card : ℤ) ^ 2 - ((A ∩ T).card : ℤ) := by
        cases h : (A ∩ T).card with
        | zero => simp
        | succ k => push_cast; ring
      rw [hy]; push_cast; ring
    rw [𝒩                rfl hsq]
    simp only [𝓗                     , ← 𝓉             , 𝒢               ,
      𝓥                       ]
    have hM1z : (N : ℤ) * ∑ T ∈ s.powersetCard m, ((A ∩ T).card : ℤ) =
        (a : ℤ) * (m : ℤ) * (N.choose m : ℤ) := by
      have := congrArg (𝔵        (R := ℤ)) hM1
      push_cast at this; exact this
    have hM2z : (N : ℤ) * ((N - 1 : ℕ) : ℤ) *
        ∑ T ∈ s.powersetCard m, (((A ∩ T).card * ((A ∩ T).card - 1) : ℕ) : ℤ) =
        (a : ℤ) * ((a - 1 : ℕ) : ℤ) * (m : ℤ) * ((m - 1 : ℕ) : ℤ) * (N.choose m : ℤ) := by
      have := congrArg (𝔵        (R := ℤ)) hM2
      push_cast at this; exact this
    have hNm1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    have hNa : ((N - a : ℕ) : ℤ) = (N : ℤ) - (a : ℤ) := by omega
    have hNm : ((N - m : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) := by omega
    have hAterm : (a : ℤ) * ((a - 1 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
      cases a with
      | zero => simp
      | succ k => push_cast; ring
    have hMterm : (m : ℤ) * ((m - 1 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      cases m with
      | zero => simp
      | succ k => push_cast; ring
    set S1 : ℤ := ∑ T ∈ s.powersetCard m, ((A ∩ T).card : ℤ)
    set S2 : ℤ := ∑ T ∈ s.powersetCard m, (((A ∩ T).card * ((A ∩ T).card - 1) : ℕ) : ℤ)
    push_cast
    rw [hNa, hNm]
    have hStep1 : ((N - 1 : ℕ) : ℤ) * ((N : ℤ) ^ 2 * S2) =
        (N : ℤ) * ((a : ℤ) * ((a : ℤ) - 1) * (m : ℤ) * ((m : ℤ) - 1) * (N.choose m : ℤ)) := by
      have hL : ((N - 1 : ℕ) : ℤ) * ((N : ℤ) ^ 2 * S2) =
          (N : ℤ) * ((N : ℤ) * ((N - 1 : ℕ) : ℤ) * S2) := by ring
      rw [hL, hM2z, hAterm]
      have hM' : (a : ℤ) * ((a : ℤ) - 1) * (m : ℤ) * ((m - 1 : ℕ) : ℤ) =
          (a : ℤ) * ((a : ℤ) - 1) * ((m : ℤ) * ((m - 1 : ℕ) : ℤ)) := by ring
      rw [hM', hMterm]; ring
    have hStep2 : ((N - 1 : ℕ) : ℤ) * (((N : ℤ) ^ 2 - 2 * (N : ℤ) * (a : ℤ) * (m : ℤ)) * S1) =
        ((N : ℤ) - 1) * ((N : ℤ) - 2 * (a : ℤ) * (m : ℤ)) * ((a : ℤ) * (m : ℤ) * (N.choose m : ℤ)) := by
      have hL : ((N - 1 : ℕ) : ℤ) * (((N : ℤ) ^ 2 - 2 * (N : ℤ) * (a : ℤ) * (m : ℤ)) * S1) =
          ((N - 1 : ℕ) : ℤ) * ((N : ℤ) - 2 * (a : ℤ) * (m : ℤ)) * ((N : ℤ) * S1) := by ring
      rw [hL, hM1z, hNm1]
    calc
      ((N - 1 : ℕ) : ℤ) * ((N : ℤ) ^ 2 * S2 +
          ((N : ℤ) ^ 2 - 2 * (N : ℤ) * (a : ℤ) * (m : ℤ)) * S1 +
          (N.choose m : ℤ) * ((a : ℤ) * (m : ℤ)) ^ 2)
          = ((N - 1 : ℕ) : ℤ) * ((N : ℤ) ^ 2 * S2) +
            ((N - 1 : ℕ) : ℤ) * (((N : ℤ) ^ 2 - 2 * (N : ℤ) * (a : ℤ) * (m : ℤ)) * S1) +
            ((N - 1 : ℕ) : ℤ) * ((N.choose m : ℤ) * ((a : ℤ) * (m : ℤ)) ^ 2) := by ring
      _ = (N : ℤ) * ((a : ℤ) * ((a : ℤ) - 1) * (m : ℤ) * ((m : ℤ) - 1) * (N.choose m : ℤ)) +
          ((N : ℤ) - 1) * ((N : ℤ) - 2 * (a : ℤ) * (m : ℤ)) * ((a : ℤ) * (m : ℤ) * (N.choose m : ℤ)) +
          ((N : ℤ) - 1) * ((N.choose m : ℤ) * ((a : ℤ) * (m : ℤ)) ^ 2) := by
          rw [hStep1, hStep2, hNm1]
      _ = (a : ℤ) * (m : ℤ) * ((N : ℤ) - (a : ℤ)) * ((N : ℤ) - (m : ℤ)) * (N.choose m : ℤ) := by
          ring
  have hprod_le : a * m * (N - a) * (N - m) ≤ N ^ 3 * (N - 1) := by
    have h1 : 4 * (a * (N - a)) ≤ N * N := by
      have : (2 * (a : ℤ) - (N : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
      have hNa : ((N - a : ℕ) : ℤ) = (N : ℤ) - (a : ℤ) := by omega
      zify; rw [hNa]; nlinarith
    have h2 : 4 * (m * (N - m)) ≤ N * N := by
      have : (2 * (m : ℤ) - (N : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
      have hNm : ((N - m : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) := by omega
      zify; rw [hNm]; nlinarith
    have h3 : 16 * (a * m * (N - a) * (N - m)) ≤ N ^ 4 := by
      calc
        16 * (a * m * (N - a) * (N - m)) = (4 * (a * (N - a))) * (4 * (m * (N - m))) := by ring
        _ ≤ (N * N) * (N * N) := 𝓡              h1 h2
        _ = N ^ 4 := by ring
    have h4 : N ^ 4 ≤ 16 * (N ^ 3 * (N - 1)) := by
      have hN16 : N ≤ 16 * (N - 1) := by omega
      calc
        N ^ 4 = N ^ 3 * N := by ring
        _ ≤ N ^ 3 * (16 * (N - 1)) := 𝒧                   _ hN16
        _ = 16 * (N ^ 3 * (N - 1)) := by ring
    omega
  have hsum_le :
      ∑ T ∈ s.powersetCard m, (((N * (A ∩ T).card : ℕ) : ℤ) - ((a * m : ℕ) : ℤ)) ^ 2 ≤
        ((N ^ 3 * N.choose m : ℕ) : ℤ) := by
    have hmul : ((N - 1 : ℕ) : ℤ) *
        ∑ T ∈ s.powersetCard m, (((N * (A ∩ T).card : ℕ) : ℤ) - ((a * m : ℕ) : ℤ)) ^ 2 ≤
        ((N - 1 : ℕ) : ℤ) * ((N ^ 3 * N.choose m : ℕ) : ℤ) := by
      rw [hvar]
      have hnat : a * m * (N - a) * (N - m) * N.choose m ≤ (N - 1) * (N ^ 3 * N.choose m) := by
        calc
          a * m * (N - a) * (N - m) * N.choose m
              ≤ N ^ 3 * (N - 1) * N.choose m := 𝒠                    _ hprod_le
          _ = (N - 1) * (N ^ 3 * N.choose m) := by ring
      exact_mod_cast hnat
    have hpos : (0 : ℤ) < ((N - 1 : ℕ) : ℤ) := by omega
    exact le_of_mul_le_mul_left hmul hpos
  let Bad := (s.powersetCard m).filter fun T =>
    ((d * N : ℕ) : ℤ) < |((N * (A ∩ T).card : ℕ) : ℤ) - ((a * m : ℕ) : ℤ)|
  have hbad_z : (Bad.card : ℤ) * ((d * N : ℕ) : ℤ) ^ 2 ≤ ((N ^ 3 * N.choose m : ℕ) : ℤ) := by
    calc
      (Bad.card : ℤ) * ((d * N : ℕ) : ℤ) ^ 2
          = ∑ _T ∈ Bad, ((d * N : ℕ) : ℤ) ^ 2 := by rw [𝒢               , nsmul_eq_mul]
      _ ≤ ∑ T ∈ Bad, (((N * (A ∩ T).card : ℕ) : ℤ) - ((a * m : ℕ) : ℤ)) ^ 2 := by
            refine 𝒣                 fun T hT => ?_
            have hlt := (𝒜.mp                 hT).2
            have h0 : (0 : ℤ) ≤ ((d * N : ℕ) : ℤ) := 𝒬               _
            have hsq_le : ((d * N : ℕ) : ℤ) ^ 2 ≤
                |((N * (A ∩ T).card : ℕ) : ℤ) - ((a * m : ℕ) : ℤ)| ^ 2 := by
              nlinarith
            simpa [sq_abs] using hsq_le
      _ ≤ ∑ T ∈ s.powersetCard m, (((N * (A ∩ T).card : ℕ) : ℤ) - ((a * m : ℕ) : ℤ)) ^ 2 :=
            𝕀                                     (𝒺                    _ _)
              fun _ _ _ => sq_nonneg _
      _ ≤ ((N ^ 3 * N.choose m : ℕ) : ℤ) := hsum_le
  have hbad_nat : Bad.card * (d * N) ^ 2 ≤ N ^ 3 * N.choose m := by exact_mod_cast hbad_z
  have hN2 : 0 < N ^ 2 := by positivity
  exact 𝒱                         (by
    calc
      N ^ 2 * (Bad.card * d ^ 2) = Bad.card * (d * N) ^ 2 := by ring
      _ ≤ N ^ 3 * N.choose m := hbad_nat
      _ = N ^ 2 * (N * N.choose m) := by ring) hN2

end HypergeometricChebyshev

/-! ## Section 4: Balanced matchings, ordered partitions, and derangement transfer (fixed `r ≥ 3`) -/

section BalancedMatchings

open Classical
open scoped Nat

/-! ### Part 4.1: Existence of a balanced symmetric degree-realizing matrix -/

/-- Any degree sequence `d : Fin r → ℕ` with even sum `2 * S` and `∀ i, d i ≤ S` is realized
by a zero-diagonal symmetric `ℕ`-matrix `m`. -/
private lemma exists_mat_of_degrees (r : ℕ) :
    ∀ (S : ℕ) (d : Fin r → ℕ), (∑ i : Fin r, d i = 2 * S) → (∀ i, d i ≤ S) →
      ∃ m : Fin r → Fin r → ℕ,
        (∀ i, m i i = 0) ∧ (∀ i j, m i j = m j i) ∧ (∀ i, ∑ j : Fin r, m i j = d i) := by
  intro S
  induction S with
  | zero =>
    intro d hsum _
    have hd0 : ∀ i : Fin r, d i = 0 := fun i => by
      have hle : d i ≤ ∑ j : Fin r, d j := 𝓛                    (fun _ _ => 𝓌           _) (𝒞               i)
      omega
    exact ⟨fun _ _ => 0, fun _ => rfl, fun _ _ => rfl, fun i => by simp [hd0 i]⟩
  | succ S ih =>
    intro d hsum hle
    have hne : (𝒝           : Finset (Fin r)).Nonempty := by
      by_contra hempty
      rw [𝔉                               ] at hempty
      rw [hempty, 𝔍               ] at hsum
      omega
    obtain ⟨i₁, _, hi₁_max⟩ := 𝔗                       𝒝           d hne
    have hi₁_pos : 1 ≤ d i₁ := by
      by_contra h0
      have hall0 : ∀ j : Fin r, d j = 0 := fun j => by
        have := hi₁_max j (𝒞               j); omega
      have : ∑ j : Fin r, d j = 0 := 𝓖                  fun j _ => hall0 j
      omega
    have hsum_er1 : d i₁ + ∑ j ∈ 𝒝.erase           i₁, d j = 2 * (S + 1) := by
      rw [𝒾                    𝒝           d (𝒞               i₁), hsum]
    have hne2 : (𝒝.erase           i₁).Nonempty := by
      by_contra hempty
      rw [𝔉                               ] at hempty
      rw [hempty, 𝔍               ] at hsum_er1
      have := hle i₁
      omega
    obtain ⟨i₂, hi₂_mem, hi₂_max⟩ := 𝔗                       (𝒝.erase           i₁) d hne2
    have hi₂_ne : i₂ ≠ i₁ := (𝒤.mp                hi₂_mem).1
    have hi₂_pos : 1 ≤ d i₂ := by
      by_contra h0
      have hall0 : ∀ j ∈ 𝒝.erase           i₁, d j = 0 := fun j hj => by
        have := hi₂_max j hj; omega
      have h0sum : ∑ j ∈ 𝒝.erase           i₁, d j = 0 := 𝓖                  hall0
      have := hle i₁
      omega
    let d' : Fin r → ℕ := fun i => if i = i₁ ∨ i = i₂ then d i - 1 else d i
    have hsum' : ∑ i : Fin r, d' i = 2 * S := by
      have h1 : d' i₁ + ∑ j ∈ 𝒝.erase           i₁, d' j = ∑ j : Fin r, d' j :=
        𝒾                    𝒝           d' (𝒞               i₁)
      have h2 : d' i₂ + ∑ j ∈ (𝒝.erase           i₁).erase i₂, d' j =
          ∑ j ∈ 𝒝.erase           i₁, d' j :=
        𝒾                    (𝒝.erase           i₁) d' hi₂_mem
      have h3 : d i₂ + ∑ j ∈ (𝒝.erase           i₁).erase i₂, d j =
          ∑ j ∈ 𝒝.erase           i₁, d j :=
        𝒾                    (𝒝.erase           i₁) d hi₂_mem
      have heq_rest : ∑ j ∈ (𝒝.erase           i₁).erase i₂, d' j =
          ∑ j ∈ (𝒝.erase           i₁).erase i₂, d j := by
        refine 𝒩                rfl fun j hj => ?_
        have hj2 : j ≠ i₂ := (𝒤.mp                hj).1
        have hj1 : j ≠ i₁ := (𝒤.mp                (𝒤.mp                hj).2).1
        simp [d', hj1, hj2]
      have hd'1 : d' i₁ = d i₁ - 1 := by simp [d']
      have hd'2 : d' i₂ = d i₂ - 1 := by simp [d']
      omega
    have hle' : ∀ i : Fin r, d' i ≤ S := by
      intro i
      by_cases h1 : i = i₁
      · subst h1; simp only [d', true_or, ↓reduceIte]; have := hle i; omega
      · by_cases h2 : i = i₂
        · subst h2; simp only [d', or_true, ↓reduceIte]; have := hle i; omega
        · simp only [d', h1, h2, or_self, ↓reduceIte]
          have hi_er1 : i ∈ 𝒝.erase           i₁ := 𝒤.mpr                ⟨h1, 𝒞               i⟩
          have hi_er2 : i ∈ (𝒝.erase           i₁).erase i₂ := 𝒤.mpr                ⟨h2, hi_er1⟩
          have hdi_le_i2 : d i ≤ d i₂ := hi₂_max i hi_er1
          have hdi2_le_i1 : d i₂ ≤ d i₁ := hi₁_max i₂ (𝒞               i₂)
          have h3 : d i₂ + ∑ j ∈ (𝒝.erase           i₁).erase i₂, d j =
              ∑ j ∈ 𝒝.erase           i₁, d j :=
            𝒾                    (𝒝.erase           i₁) d hi₂_mem
          have hsingle : d i ≤ ∑ j ∈ (𝒝.erase           i₁).erase i₂, d j :=
            𝓛                    (fun _ _ => 𝓌           _) hi_er2
          omega
    obtain ⟨m', hm'_diag, hm'_symm, hm'_row⟩ := ih d' hsum' hle'
    let m : Fin r → Fin r → ℕ := fun i j =>
      m' i j + if (i = i₁ ∧ j = i₂) ∨ (i = i₂ ∧ j = i₁) then 1 else 0
    refine ⟨m, ?_, ?_, ?_⟩
    · intro i
      simp only [m, hm'_diag i, zero_add]
      split_ifs with h
      · rcases h with ⟨rfl, h2⟩ | ⟨rfl, h1⟩
        · exact absurd h2.symm hi₂_ne
        · exact absurd h1 hi₂_ne
      · rfl
    · intro i j
      simp only [m, hm'_symm i j]
      congr 1
      by_cases h : (i = i₁ ∧ j = i₂) ∨ (i = i₂ ∧ j = i₁)
      · have h' : (j = i₁ ∧ i = i₂) ∨ (j = i₂ ∧ i = i₁) := by tauto
        simp [h, h']
      · have h' : ¬ ((j = i₁ ∧ i = i₂) ∨ (j = i₂ ∧ i = i₁)) := by tauto
        simp [h, h']
    · intro i
      simp only [m, 𝓗                     , hm'_row i]
      by_cases h1 : i = i₁
      · subst h1
        have hsum1 : ∑ j : Fin r, (if (i = i ∧ j = i₂) ∨ (i = i₂ ∧ j = i) then 1 else 0) = 1 := by
          have : ∀ j : Fin r, (if (i = i ∧ j = i₂) ∨ (i = i₂ ∧ j = i) then 1 else 0) =
              if j = i₂ then 1 else 0 := fun j => by
            by_cases hj : j = i₂ <;> simp [hj, hi₂_ne.symm]
          rw [𝒩                rfl fun j _ => this j]
          rw [𝔡                 , if_pos (𝒞               _)]
        rw [hsum1]
        have hd'1 : d' i = d i - 1 := by simp [d']
        omega
      · by_cases h2 : i = i₂
        · subst h2
          have hsum2 : ∑ j : Fin r, (if (i = i₁ ∧ j = i) ∨ (i = i ∧ j = i₁) then 1 else 0) = 1 := by
            have : ∀ j : Fin r, (if (i = i₁ ∧ j = i) ∨ (i = i ∧ j = i₁) then 1 else 0) =
                if j = i₁ then 1 else 0 := fun j => by
              by_cases hj : j = i₁ <;> simp [hj, hi₂_ne]
            rw [𝒩                rfl fun j _ => this j]
            rw [𝔡                 , if_pos (𝒞               _)]
          rw [hsum2]
          have hd'2 : d' i = d i - 1 := by simp [d']
          omega
        · have hsum0 : ∑ j : Fin r, (if (i = i₁ ∧ j = i₂) ∨ (i = i₂ ∧ j = i₁) then 1 else 0) = 0 :=
            𝓖                  fun j _ => by simp [h1, h2]
          rw [hsum0]; simp [d', h1, h2]

/-- Existence of a balanced zero-diagonal symmetric matrix realizing near-equal part sizes `v`. -/
private lemma exists_balanced_mat {r : ℕ} (hr : 3 ≤ r) (v : Fin r → ℕ) (c D : ℕ)
    (heven : Even (∑ i : Fin r, v i))
    (hlo : ∀ i, c - D ≤ v i) (hhi : ∀ i, v i ≤ c)
    (hc : (r + 1) * (2 * D + 3) ≤ c) :
    ∃ m : Fin r → Fin r → ℕ,
      (∀ i, m i i = 0) ∧ (∀ i j, m i j = m j i) ∧ (∀ i, ∑ j : Fin r, m i j = v i) ∧
      (∀ i j, i ≠ j →
        c / (r - 1) ≤ m i j + (2 * D + 3) * r ∧ m i j ≤ c / (r - 1) + (2 * D + 3) * r) := by
  have hr1_pos : 0 < r - 1 := by omega
  let q := c / (r - 1) - (2 * D + 2)
  have hdiv_ge : 2 * D + 2 ≤ c / (r - 1) := by
    rw [𝓏                     hr1_pos]
    have h1 : (2 * D + 2) * (r - 1) ≤ (r + 1) * (2 * D + 3) := by
      zify [show 1 ≤ r by omega]; nlinarith
    omega
  have hdiv_mod : (r - 1) * (c / (r - 1)) + c % (r - 1) = c := 𝓨               c (r - 1)
  have hmod_lt : c % (r - 1) < r - 1 := 𝓿          c hr1_pos
  have hq_eq : q * (r - 1) + (2 * D + 2) * (r - 1) + c % (r - 1) = c := by
    have h1 : (q + (2 * D + 2)) * (r - 1) = (r - 1) * (c / (r - 1)) := by
      have : q + (2 * D + 2) = c / (r - 1) := 𝔊                  hdiv_ge
      rw [this, mul_comm]
    linarith [add_mul q (2 * D + 2) (r - 1)]
  have hq_le_v : ∀ i, q * (r - 1) ≤ v i := fun i => by
    have h1 := hlo i
    have h2 : D ≤ (2 * D + 2) * (r - 1) := by nlinarith
    omega
  let d : Fin r → ℕ := fun i => v i - q * (r - 1)
  have hd_add : ∀ i, d i + q * (r - 1) = v i := fun i => 𝔊                  (hq_le_v i)
  have hd_lo : ∀ i, (2 * D + 2) * (r - 1) - D ≤ d i := fun i => by
    have h1 := hlo i
    have h2 := hd_add i
    omega
  have hd_hi : ∀ i, d i ≤ (2 * D + 2) * (r - 1) + (r - 2) := fun i => by
    have h1 := hhi i
    have h2 := hd_add i
    omega
  have hsum_d_add : (∑ i : Fin r, d i) + r * (q * (r - 1)) = ∑ i : Fin r, v i := by
    calc
      (∑ i : Fin r, d i) + r * (q * (r - 1))
          = (∑ i : Fin r, d i) + ∑ _i : Fin r, q * (r - 1) := by
            rw [𝒢               , 𝒼               , 𝓒               , smul_eq_mul]
      _ = ∑ i : Fin r, (d i + q * (r - 1)) := (𝓗                     ).symm
      _ = ∑ i : Fin r, v i := 𝒩                rfl fun i _ => hd_add i
  have heven_r : Even (r * (r - 1)) := by
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (r - 1), ?_⟩; rw [ht]; ring
    · refine ⟨r * t, ?_⟩
      have : r - 1 = 2 * t := by omega
      rw [this]; ring
  have heven_d : Even (∑ i : Fin r, d i) := by
    rcases heven with ⟨a, ha⟩
    rcases heven_r with ⟨b, hb⟩
    have hmul_eq : r * (q * (r - 1)) = q * b + q * b := by
      calc
        r * (q * (r - 1)) = q * (r * (r - 1)) := by ring
        _ = q * (b + b) := by rw [hb]
        _ = q * b + q * b := by ring
    refine ⟨a - q * b, ?_⟩
    omega
  rcases heven_d with ⟨S, hS⟩
  have hsum_d : ∑ i : Fin r, d i = 2 * S := by omega
  have hle_S : ∀ i, d i ≤ S := by
    intro i
    have hsum_ge : r * ((2 * D + 2) * (r - 1) - D) ≤ ∑ j : Fin r, d j := by
      calc
        r * ((2 * D + 2) * (r - 1) - D)
            = ∑ _j : Fin r, ((2 * D + 2) * (r - 1) - D) := by
              rw [𝒢               , 𝒼               , 𝓒               , smul_eq_mul]
        _ ≤ ∑ j : Fin r, d j := 𝒣                 fun j _ => hd_lo j
    have hdi := hd_hi i
    have hD_le : D ≤ (2 * D + 2) * (r - 1) := by nlinarith
    have h2di : 2 * d i ≤ r * ((2 * D + 2) * (r - 1) - D) := by
      have hrZ : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      have hDZ : (0 : ℤ) ≤ (D : ℤ) := 𝒬               D
      zify [hD_le, show 1 ≤ r by omega, show 2 ≤ r by omega] at hdi ⊢
      have hDcoeff : (0 : ℤ) ≤ 2 * ((r : ℤ) - 2) * ((r : ℤ) - 1) - (r : ℤ) := by nlinarith
      nlinarith [mul_nonneg hDcoeff hDZ, sq_nonneg ((r : ℤ) - 2)]
    omega
  obtain ⟨m_res, hm_diag, hm_symm, hm_row⟩ := exists_mat_of_degrees r S d hsum_d hle_S
  let m : Fin r → Fin r → ℕ := fun i j => if i = j then 0 else q + m_res i j
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro i; simp [m]
  · intro i j
    by_cases h : i = j
    · subst h; simp [m]
    · simp [m, h, Ne.symm h, hm_symm i j]
  · intro i
    have h1 : ∑ j : Fin r, m i j = ∑ j ∈ 𝒝.erase           i, (q + m_res i j) := by
      rw [← 𝒾                    𝒝           (m i) (𝒞               i)]
      have hmi : m i i = 0 := by simp [m]
      rw [hmi, zero_add]
      refine 𝒩                rfl fun j hj => ?_
      have hne : i ≠ j := (𝒤.mp                hj).1.symm
      simp [m, hne]
    rw [h1, 𝓗                     , 𝒢               ,
      𝓀                        (𝒞               i), 𝒼               , 𝓒               , smul_eq_mul]
    have h2 : ∑ j ∈ 𝒝.erase           i, m_res i j = d i := by
      have := 𝒾                    𝒝           (m_res i) (𝒞               i)
      rw [hm_diag i, zero_add, hm_row i] at this
      exact this
    rw [h2, mul_comm, add_comm]
    exact hd_add i
  · intro i j hij
    have hm_eq : m i j = q + m_res i j := by simp [m, hij]
    rw [hm_eq]
    have hres_le : m_res i j ≤ d i := by
      rw [← hm_row i]
      exact 𝓛                    (fun _ _ => 𝓌           _) (𝒞               j)
    have hdi := hd_hi i
    constructor
    · have : 2 * D + 2 ≤ (2 * D + 3) * r := by nlinarith
      omega
    · have : (2 * D + 2) * (r - 1) + (r - 2) ≤ (2 * D + 3) * r + (2 * D + 2) := by
        zify [show 1 ≤ r by omega, show 2 ≤ r by omega]; nlinarith
      omega

/-! ### Part 4.2: Pure-`ℕ` factorial deviation & binomial exponential-vs-polynomial bounds -/

private lemma factorial_add_le_mul_pow : ∀ (t x : ℕ), (x + t)! ≤ x ! * (x + t) ^ t
  | 0, x => by simp
  | t + 1, x => by
    have ih := factorial_add_le_mul_pow t x
    have hpow : (x + t) ^ t ≤ (x + (t + 1)) ^ t := 𝒷                   (by omega) t
    calc
      (x + (t + 1))! = (x + t + 1) * (x + t)! := by rw [← Nat.add_assoc, 𝔋                 ]
      _ ≤ (x + t + 1) * (x ! * (x + t) ^ t) := 𝒧                   _ ih
      _ ≤ (x + t + 1) * (x ! * (x + (t + 1)) ^ t) :=
          𝒧                   _ (𝒧                   _ hpow)
      _ = x ! * (x + (t + 1)) ^ (t + 1) := by rw [Nat.pow_succ]; ring

private lemma factorial_mul_pow_ge (m₀ x : ℕ) : m₀ ! * m₀ ^ x ≤ x ! * m₀ ^ m₀ := by
  rcases le_total m₀ x with h | h
  · obtain ⟨t, rfl⟩ := 𝓃                       h
    have h1 : m₀ ! * m₀ ^ t ≤ (m₀ + t)! :=
      le_trans (𝒧                   _ (𝒷                   (𝓼           m₀) t))
        𝓁                                 
    calc
      m₀ ! * m₀ ^ (m₀ + t) = (m₀ ! * m₀ ^ t) * m₀ ^ m₀ := by rw [𝓍          ]; ring
      _ ≤ (m₀ + t)! * m₀ ^ m₀ := 𝒠                    _ h1
  · obtain ⟨t, rfl⟩ := 𝓃                       h
    have h1 : (x + t)! ≤ x ! * (x + t) ^ t := factorial_add_le_mul_pow t x
    calc
      (x + t)! * (x + t) ^ x ≤ (x ! * (x + t) ^ t) * (x + t) ^ x := 𝒠                    _ h1
      _ = x ! * (x + t) ^ (x + t) := by rw [𝓍          ]; ring

private lemma factorial_mul_pow_ge_dev (m₀ x δ : ℕ) (hδm : 2 * δ ≤ m₀)
    (hdev : m₀ + 2 * δ ≤ x ∨ x + 2 * δ ≤ m₀) :
    m₀ ! * m₀ ^ x * (m₀ + δ) ^ δ ≤ x ! * m₀ ^ m₀ * m₀ ^ δ := by
  rcases 𝔩                  δ with rfl | hδpos
  · simpa using factorial_mul_pow_ge m₀ x
  have hm₀_pos : 0 < m₀ := by omega
  rcases hdev with hhi | hlo
  · obtain ⟨s, rfl⟩ := 𝓃                       hhi
    have h1 : m₀ ! * m₀ ^ δ ≤ (m₀ + δ)! :=
      le_trans (𝒧                   _ (𝒷                   (𝓼           m₀) δ))
        𝓁                                 
    have h2 : (m₀ + δ)! * (m₀ + δ) ^ δ ≤ (m₀ + 2 * δ)! := by
      have h' := 𝓁                                  (m := m₀ + δ) (n := δ)
      have heq : m₀ + δ + δ = m₀ + 2 * δ := by omega
      rw [heq] at h'
      exact le_trans (𝒧                   _ (𝒷                   (𝓼           _) δ)) h'
    have h3 : (m₀ + 2 * δ)! * m₀ ^ s ≤ (m₀ + 2 * δ + s)! :=
      le_trans (𝒧                   _ (𝒷                   (by omega) s))
        𝓁                                 
    have hcomb : m₀ ! * m₀ ^ δ * (m₀ + δ) ^ δ * m₀ ^ s ≤ (m₀ + 2 * δ + s)! := by
      calc
        m₀ ! * m₀ ^ δ * (m₀ + δ) ^ δ * m₀ ^ s
            ≤ (m₀ + δ)! * (m₀ + δ) ^ δ * m₀ ^ s :=
              𝒠                    _ (𝒠                    _ h1)
        _ ≤ (m₀ + 2 * δ)! * m₀ ^ s := 𝒠                    _ h2
        _ ≤ (m₀ + 2 * δ + s)! := h3
    calc
      m₀ ! * m₀ ^ (m₀ + 2 * δ + s) * (m₀ + δ) ^ δ
          = (m₀ ! * m₀ ^ δ * (m₀ + δ) ^ δ * m₀ ^ s) * (m₀ ^ m₀ * m₀ ^ δ) := by
            have : m₀ + 2 * δ + s = δ + s + (m₀ + δ) := by omega
            rw [this, 𝓍          , 𝓍          , 𝓍          ]; ring
      _ ≤ (m₀ + 2 * δ + s)! * (m₀ ^ m₀ * m₀ ^ δ) := 𝒠                    _ hcomb
      _ = (m₀ + 2 * δ + s)! * m₀ ^ m₀ * m₀ ^ δ := by ring
  · obtain ⟨s, rfl⟩ := 𝓃                       hlo
    have h1 : (x + δ)! ≤ x ! * (x + δ) ^ δ := factorial_add_le_mul_pow δ x
    have h2 : (x + δ + (δ + s))! ≤ (x + δ)! * (x + 2 * δ + s) ^ (δ + s) := by
      have h' := factorial_add_le_mul_pow (δ + s) (x + δ)
      have heq : x + δ + (δ + s) = x + 2 * δ + s := by omega
      rw [heq]; exact heq ▸ h'
    have hxδ_le : x + δ ≤ (x + 2 * δ + s) - δ := by omega
    have h3 : (x + 2 * δ + s)! ≤ x ! * ((x + 2 * δ + s) - δ) ^ δ * (x + 2 * δ + s) ^ (δ + s) := by
      have heq : x + δ + (δ + s) = x + 2 * δ + s := by omega
      conv_lhs => rw [← heq]
      calc
        (x + δ + (δ + s))! ≤ (x + δ)! * (x + 2 * δ + s) ^ (δ + s) := h2
        _ ≤ (x ! * (x + δ) ^ δ) * (x + 2 * δ + s) ^ (δ + s) := 𝒠                    _ h1
        _ ≤ (x ! * ((x + 2 * δ + s) - δ) ^ δ) * (x + 2 * δ + s) ^ (δ + s) :=
            𝒠                    _ (𝒧                   _ (𝒷                   hxδ_le δ))
    set M := x + 2 * δ + s
    have hdiff_mul : (M - δ) * (M + δ) ≤ M * M := by
      have hδM : δ ≤ M := by omega
      zify [hδM]
      nlinarith
    have hpow_mul : (M - δ) ^ δ * (M + δ) ^ δ ≤ M ^ δ * M ^ δ := by
      rw [← 𝓲          , ← 𝓲          ]
      exact 𝒷                   hdiff_mul δ
    have hmul : M ^ δ * (M ! * M ^ x * (M + δ) ^ δ) ≤ M ^ δ * (x ! * M ^ M * M ^ δ) := by
      calc
        M ^ δ * (M ! * M ^ x * (M + δ) ^ δ)
            = M ! * M ^ (x + δ) * (M + δ) ^ δ := by rw [𝓍          ]; ring
        _ ≤ (x ! * (M - δ) ^ δ * M ^ (δ + s)) * M ^ (x + δ) * (M + δ) ^ δ :=
            𝒠                    _ (𝒠                    _ h3)
        _ = x ! * M ^ M * ((M - δ) ^ δ * (M + δ) ^ δ) := by
            have heq : δ + s + (x + δ) = M := by omega
            rw [← heq, 𝓍          ]; ring
        _ ≤ x ! * M ^ M * (M ^ δ * M ^ δ) := 𝒧                   _ hpow_mul
        _ = M ^ δ * (x ! * M ^ M * M ^ δ) := by ring
    exact 𝒱                         hmul (𝓠           hm₀_pos)

private lemma factorial_mul_pow_le_bal (m₀ y B : ℕ) (hBm : 2 * B ≤ m₀)
    (hlo : m₀ ≤ y + B) (hhi : y ≤ m₀ + B) :
    y ! * m₀ ^ m₀ ≤ m₀ ! * m₀ ^ y * 2 ^ B := by
  rcases le_total m₀ y with h | h
  · obtain ⟨t, rfl⟩ := 𝓃                       h
    have htB : t ≤ B := by omega
    have h1 : (m₀ + t)! ≤ m₀ ! * (m₀ + t) ^ t := factorial_add_le_mul_pow t m₀
    have h2 : m₀ + t ≤ 2 * m₀ := by omega
    have h3 : (m₀ + t) ^ t ≤ 2 ^ B * m₀ ^ t := by
      calc
        (m₀ + t) ^ t ≤ (2 * m₀) ^ t := 𝒷                   h2 t
        _ = 2 ^ t * m₀ ^ t := 𝓲           2 m₀ t
        _ ≤ 2 ^ B * m₀ ^ t := 𝒠                    _ (𝔥                    (by omega) htB)
    calc
      (m₀ + t)! * m₀ ^ m₀ ≤ (m₀ ! * (2 ^ B * m₀ ^ t)) * m₀ ^ m₀ :=
          𝒠                    _ (le_trans h1 (𝒧                   _ h3))
      _ = m₀ ! * m₀ ^ (m₀ + t) * 2 ^ B := by rw [𝓍          ]; ring
  · obtain ⟨t, rfl⟩ := 𝓃                       h
    have htB : t ≤ B := by omega
    have h2y : y + t ≤ 2 * (y + 1) := by omega
    have h1 : y ! * (y + 1) ^ t ≤ (y + t)! := 𝓁                                 
    have h2 : (y + t) ^ t ≤ 2 ^ B * (y + 1) ^ t := by
      calc
        (y + t) ^ t ≤ (2 * (y + 1)) ^ t := 𝒷                   h2y t
        _ = 2 ^ t * (y + 1) ^ t := 𝓲           2 (y + 1) t
        _ ≤ 2 ^ B * (y + 1) ^ t := 𝒠                    _ (𝔥                    (by omega) htB)
    calc
      y ! * (y + t) ^ (y + t) = y ! * (y + t) ^ t * (y + t) ^ y := by rw [𝓍          ]; ring
      _ ≤ y ! * (2 ^ B * (y + 1) ^ t) * (y + t) ^ y :=
          𝒠                    _ (𝒧                   _ h2)
      _ = (y ! * (y + 1) ^ t) * (y + t) ^ y * 2 ^ B := by ring
      _ ≤ (y + t)! * (y + t) ^ y * 2 ^ B :=
          𝒠                    _ (𝒠                    _ h1)

private lemma sub_pow_le_descFactorial : ∀ (k n : ℕ), (n - k) ^ k ≤ n.descFactorial k
  | 0, _ => by simp
  | k + 1, n => by
    rw [Nat.descFactorial_succ, 𝔯            ]
    have ih := sub_pow_le_descFactorial k n
    have h1 : n - (k + 1) ≤ n - k := by omega
    exact 𝓡              h1 (le_trans (𝒷                   h1 k) ih)

/-- Pure-`ℕ` binomial lower bound showing `(m₀ + δ)^δ / m₀^δ` dominates `K * (c + 1)^T * 2^(T*B)`
once `δ ≥ c / A` and `c` is sufficiently large. -/
private lemma binomial_beats_poly (T B K A : ℕ) (hA : 1 ≤ A) :
    ∃ C₁ : ℕ, ∀ c m₀ δ : ℕ, C₁ ≤ c → 1 ≤ m₀ → m₀ ≤ c + 1 → c / A ≤ δ →
      K * (c + 1) ^ T * 2 ^ (T * B) * m₀ ^ δ ≤ (m₀ + δ) ^ δ := by
  let M_const := K * 2 ^ (T * B) * (T + 1)! * (4 * A) ^ (2 * (T + 1))
  refine ⟨max (4 * A * (T + 2)) M_const, fun c m₀ δ hc hm0 hm0_le hδ => ?_⟩
  have hc1 : 4 * A * (T + 2) ≤ c := le_trans (le_max_left _ _) hc
  have hc2 : M_const ≤ c := le_trans (le_max_right _ _) hc
  have hδ_ge : 4 * (T + 2) ≤ δ := by
    have : 4 * (T + 2) ≤ c / A := by
      rw [𝓏                     hA]; nlinarith
    omega
  have hT1_le_δ : T + 1 ≤ δ := by omega
  have h4Aδ : c + 1 ≤ 4 * A * δ := by
    have hdiv := 𝓨               c A
    have hmod := 𝓿          c hA
    nlinarith
  have h4Aδ' : c + 1 ≤ 4 * A * (δ - (T + 1)) := by
    have hdiv := 𝓨               c A
    have hmod := 𝓿          c hA
    have hsub : 2 * (δ - (T + 1)) ≥ δ := by omega
    nlinarith
  -- Single binomial term `j = T + 1` in `(m₀ + δ)^δ`
  have hbinom : m₀ ^ (δ - (T + 1)) * δ ^ (T + 1) * δ.choose (T + 1) ≤ (m₀ + δ) ^ δ := by
    rw [add_pow]
    have hmem : T + 1 ∈ 𝒰            (δ + 1) := 𝓆.mpr                (by omega)
    have hterm := 𝓛                    (f := fun j => m₀ ^ j * δ ^ (δ - j) * δ.choose j)
      (fun _ _ => 𝓌           _) (𝓆.mpr                (show δ - (T + 1) < δ + 1 by omega))
    have hsub : δ - (δ - (T + 1)) = T + 1 := by omega
    have hsymm : δ.choose (δ - (T + 1)) = δ.choose (T + 1) := Nat.choose_symm hT1_le_δ
    simpa [hsub, hsymm] using hterm
  have hdesc : (δ - (T + 1)) ^ (T + 1) ≤ (T + 1)! * δ.choose (T + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact sub_pow_le_descFactorial (T + 1) δ
  have hpow_step :
      (4 * A) ^ (2 * (T + 1)) * (K * (c + 1) ^ T * 2 ^ (T * B) * (T + 1)! * m₀ ^ (T + 1)) ≤
      (4 * A) ^ (2 * (T + 1)) * (δ ^ (T + 1) * (δ - (T + 1)) ^ (T + 1)) := by
    calc
      (4 * A) ^ (2 * (T + 1)) * (K * (c + 1) ^ T * 2 ^ (T * B) * (T + 1)! * m₀ ^ (T + 1))
          = M_const * (c + 1) ^ T * m₀ ^ (T + 1) := by dsimp [M_const]; ring
      _ ≤ (c + 1) * (c + 1) ^ T * (c + 1) ^ (T + 1) :=
          𝓡              (𝒠                    _ (by omega)) (𝒷                   hm0_le _)
      _ = (c + 1) ^ (T + 1) * (c + 1) ^ (T + 1) := by rw [𝔯            ]
      _ ≤ (4 * A * δ) ^ (T + 1) * (4 * A * (δ - (T + 1))) ^ (T + 1) :=
          𝓡              (𝒷                   h4Aδ _) (𝒷                   h4Aδ' _)
      _ = (4 * A) ^ (2 * (T + 1)) * (δ ^ (T + 1) * (δ - (T + 1)) ^ (T + 1)) := by
          rw [𝓲          , 𝓲          , two_mul, 𝓍          ]; ring
  have hcancel1 : K * (c + 1) ^ T * 2 ^ (T * B) * (T + 1)! * m₀ ^ (T + 1) ≤
      δ ^ (T + 1) * (δ - (T + 1)) ^ (T + 1) :=
    𝒱                         hpow_step (𝓠           (by omega))
  have hfinal : ((T + 1)! * m₀ ^ (T + 1)) * (K * (c + 1) ^ T * 2 ^ (T * B) * m₀ ^ δ) ≤
      ((T + 1)! * m₀ ^ (T + 1)) * (m₀ + δ) ^ δ := by
    calc
      ((T + 1)! * m₀ ^ (T + 1)) * (K * (c + 1) ^ T * 2 ^ (T * B) * m₀ ^ δ)
          = m₀ ^ δ * (K * (c + 1) ^ T * 2 ^ (T * B) * (T + 1)! * m₀ ^ (T + 1)) := by ring
      _ ≤ m₀ ^ δ * (δ ^ (T + 1) * (δ - (T + 1)) ^ (T + 1)) := 𝒧                   _ hcancel1
      _ ≤ m₀ ^ δ * (δ ^ (T + 1) * ((T + 1)! * δ.choose (T + 1))) :=
          𝒧                   _ (𝒧                   _ hdesc)
      _ = ((T + 1)! * m₀ ^ (T + 1)) * (m₀ ^ (δ - (T + 1)) * δ ^ (T + 1) * δ.choose (T + 1)) := by
          have heq : m₀ ^ (T + 1) * m₀ ^ (δ - (T + 1)) = m₀ ^ δ := by
            rw [← 𝓍          , Nat.add_sub_of_le hT1_le_δ]
          calc
            m₀ ^ δ * (δ ^ (T + 1) * ((T + 1)! * δ.choose (T + 1)))
                = (T + 1)! * m₀ ^ δ * (δ ^ (T + 1) * δ.choose (T + 1)) := by ring
            _ = (T + 1)! * (m₀ ^ (T + 1) * m₀ ^ (δ - (T + 1))) * (δ ^ (T + 1) * δ.choose (T + 1)) := by
                rw [heq]
            _ = ((T + 1)! * m₀ ^ (T + 1)) * (m₀ ^ (δ - (T + 1)) * δ ^ (T + 1) * δ.choose (T + 1)) := by
                ring
      _ ≤ ((T + 1)! * m₀ ^ (T + 1)) * (m₀ + δ) ^ δ := 𝒧                   _ hbinom
  exact 𝒱                         hfinal (𝓻           (𝓽                 _) (𝓠           hm0))

/-! ### Part 4.3: Ordered partitions, exact slice/matrix counts, uniform marginals, and derangements -/

/-- Ordered partitions of a finite set `s` indexed by `ι ⊆ Fin r` with prescribed block sizes `sz`. -/
private noncomputable def OrdPart {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (ι : Finset (Fin r)) (s : Finset α) (sz : Fin r → ℕ) : Finset (Fin r → Finset α) :=
  𝒝.filter           fun P =>
    (∀ j, j ∉ ι → P j = ∅) ∧
    (∀ j ∈ ι, P j ⊆ s) ∧
    (∀ j₁ ∈ ι, ∀ j₂ ∈ ι, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
    ι.biUnion P = s ∧
    (∀ j ∈ ι, (P j).card = sz j)

/-- Bijection peeling off block `a ∈ ι` from `OrdPart ι s sz`. -/
private lemma card_ordPart_filter_eq {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (ι : Finset (Fin r)) (s : Finset α) (sz : Fin r → ℕ) {a : Fin r} (ha : a ∈ ι)
    {T : Finset α} (hT : T ∈ s.powersetCard (sz a)) :
    ((OrdPart ι s sz).filter fun P => P a = T).card =
      (OrdPart (ι.erase a) (s \ T) sz).card := by
  obtain ⟨hTsub, hTcard⟩ := 𝒲.mp                       hT
  refine 𝒸               (fun P _ => 𝒵               P a ∅) ?_ ?_ ?_
  · intro P hP
    obtain ⟨hPmem, hPa⟩ := 𝒜.mp                 hP
    obtain ⟨hzero, hsub, hdisj, hunion, hcard⟩ := (𝒜.mp                 hPmem).2
    refine 𝒜.mpr                 ⟨𝒞               _, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hja : j = a
      · subst hja; simp
      · have hj' : j ∉ ι := fun h => hj (𝒤.mpr                ⟨hja, h⟩)
        simp [𝒵              , hja, hzero j hj']
    · intro j hj
      obtain ⟨hja, hjι⟩ := 𝒤.mp                hj
      simp only [𝒵              , hja, ↓reduceDIte]
      refine 𝔁.mpr                   ⟨hsub j hjι, ?_⟩
      rw [← hPa]
      exact hdisj j hjι a ha hja
    · intro j₁ hj₁ j₂ hj₂ hne
      obtain ⟨hj₁a, hj₁ι⟩ := 𝒤.mp                hj₁
      obtain ⟨hj₂a, hj₂ι⟩ := 𝒤.mp                hj₂
      simp only [𝒵              , hj₁a, hj₂a, ↓reduceDIte]
      exact hdisj j₁ hj₁ι j₂ hj₂ι hne
    · ext x
      simp only [𝒦                 , 𝒤               , 𝒡               ]
      constructor
      · rintro ⟨j, ⟨hja, hjι⟩, hxj⟩
        simp only [𝒵              , hja, ↓reduceDIte] at hxj
        refine ⟨hsub j hjι hxj, ?_⟩
        intro hxT
        rw [← hPa] at hxT
        exact 𝒥.mp                    (hdisj j hjι a ha hja) hxj hxT
      · rintro ⟨hxs, hxT⟩
        rw [← hunion] at hxs
        obtain ⟨j, hjι, hxj⟩ := 𝒦.mp                  hxs
        have hja : j ≠ a := by rintro rfl; exact hxT (hPa ▸ hxj)
        exact ⟨j, ⟨hja, hjι⟩, by simp [𝒵              , hja, hxj]⟩
    · intro j hj
      obtain ⟨hja, hjι⟩ := 𝒤.mp                hj
      simp [𝒵              , hja, hcard j hjι]
  · intro P₁ hP₁ P₂ hP₂ hEq
    have hPa1 : P₁ a = T := (𝒜.mp                 hP₁).2
    have hPa2 : P₂ a = T := (𝒜.mp                 hP₂).2
    ext j x
    by_cases hja : j = a
    · subst hja; rw [hPa1, hPa2]
    · have h := congrFun hEq j
      simp only [𝒵              , hja, ↓reduceDIte] at h
      rw [h]
  · intro Q hQ
    obtain ⟨hzero, hsub, hdisj, hunion, hcard⟩ := (𝒜.mp                 hQ).2
    refine ⟨𝒵               Q a T, ?_, ?_⟩
    · refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒞               _, ?_, ?_, ?_, ?_, ?_⟩,
        by simp⟩
      · intro j hj
        have hja : j ≠ a := fun h => hj (h ▸ ha)
        have hjer : j ∉ ι.erase a := fun h => hj (𝒤.mp                h).2
        simp [𝒵              , hja, hzero j hjer]
      · intro j hj
        by_cases hja : j = a
        · subst hja; simpa using hTsub
        · simp only [𝒵              , hja, ↓reduceDIte]
          exact Finset.Subset.trans (hsub j (𝒤.mpr                ⟨hja, hj⟩)) 𝓳                  
      · intro j₁ hj₁ j₂ hj₂ hne
        by_cases h1 : j₁ = a
        · subst h1
          have h2 : j₂ ≠ j₁ := hne.symm
          simp only [𝒵              , ↓reduceDIte, h2]
          exact (𝔁.mp                   (hsub j₂ (𝒤.mpr                ⟨h2, hj₂⟩))).2.symm
        · by_cases h2 : j₂ = a
          · subst h2
            simp only [𝒵              , h1, ↓reduceDIte]
            exact (𝔁.mp                   (hsub j₁ (𝒤.mpr                ⟨h1, hj₁⟩))).2
          · simp only [𝒵              , h1, h2, ↓reduceDIte]
            exact hdisj j₁ (𝒤.mpr                ⟨h1, hj₁⟩) j₂ (𝒤.mpr                ⟨h2, hj₂⟩) hne
      · ext x
        simp only [𝒦                 ]
        constructor
        · rintro ⟨j, hjι, hxj⟩
          by_cases hja : j = a
          · subst hja; simp only [𝒵              , ↓reduceDIte] at hxj; exact hTsub hxj
          · simp only [𝒵              , hja, ↓reduceDIte] at hxj
            exact 𝓳                   (hsub j (𝒤.mpr                ⟨hja, hjι⟩) hxj)
        · intro hxs
          by_cases hxT : x ∈ T
          · exact ⟨a, ha, by simp [hxT]⟩
          · have hxsdiff : x ∈ s \ T := 𝒡.mpr                ⟨hxs, hxT⟩
            rw [← hunion] at hxsdiff
            obtain ⟨j, hjer, hxj⟩ := 𝒦.mp                  hxsdiff
            obtain ⟨hja, hjι⟩ := 𝒤.mp                hjer
            exact ⟨j, hjι, by simp [𝒵              , hja, hxj]⟩
      · intro j hj
        by_cases hja : j = a
        · subst hja; simpa using hTcard
        · simp [𝒵              , hja, hcard j (𝒤.mpr                ⟨hja, hj⟩)]
    · ext j x
      by_cases hja : j = a
      · subst hja; simp [hzero j (𝕇                   j ι)]
      · simp [𝒵              , hja]

/-- Exact multinomial cardinality of `OrdPart ι s sz`:
`(OrdPart ι s sz).card * ∏ j ∈ ι, (sz j)! = s.card!`. -/
private lemma card_ordPart {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} :
    ∀ (ι : Finset (Fin r)) (s : Finset α) (sz : Fin r → ℕ),
      (∑ j ∈ ι, sz j = s.card) →
      (OrdPart ι s sz).card * ∏ j ∈ ι, (sz j)! = s.card ! := by
  intro ι
  refine 𝕊                   ι ?_ ?_
  · intro s sz hsum
    simp only [𝔍               ] at hsum
    have hs0 : s = ∅ := 𝓋.mp                   hsum.symm
    subst hs0
    have huniq : OrdPart (∅ : Finset (Fin r)) (∅ : Finset α) sz = {fun _ => ∅} := by
      ext P
      simp only [OrdPart, 𝒜                , 𝒞              , true_and, 𝓄                  ,
        not_false_eq_true, IsEmpty.forall_iff, 𝕓                   , 𝓰                   ]
      exact ⟨fun h => funext fun j => h.1 j trivial, fun h => by rw [h]; simp⟩
    rw [huniq]
    simp
  · intro a ι ha ih s sz hsum
    have ha_mem : a ∈ insert a ι := 𝓫                      a ι
    have herase : (insert a ι).erase a = ι := 𝓴                   ha
    have hsum' : sz a + ∑ j ∈ ι, sz j = s.card := by
      rwa [𝕁                 ha] at hsum
    have hsza_le : sz a ≤ s.card := by omega
    have hcard_sum : (OrdPart (insert a ι) s sz).card =
        ∑ T ∈ s.powersetCard (sz a), ((OrdPart (insert a ι) s sz).filter fun P => P a = T).card := by
      rw [← 𝒯                  ]
      · congr 1
        ext P
        simp only [𝒦                 , 𝒜                , 𝒲                      ]
        constructor
        · intro hP
          obtain ⟨_, hsub, _, _, hcard⟩ := (𝒜.mp                 hP).2
          exact ⟨P a, ⟨hsub a ha_mem, hcard a ha_mem⟩, hP, rfl⟩
        · rintro ⟨_, _, hP, _⟩; exact hP
      · intro T₁ _ T₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro P h1 h2
        exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
    have hprod_split : ∏ j ∈ insert a ι, (sz j)! = (sz a)! * ∏ j ∈ ι, (sz j)! :=
      𝕄                  ha
    rw [hcard_sum, hprod_split]
    calc
      (∑ T ∈ s.powersetCard (sz a), ((OrdPart (insert a ι) s sz).filter fun P => P a = T).card) *
          ((sz a)! * ∏ j ∈ ι, (sz j)!)
          = (sz a)! * ∑ T ∈ s.powersetCard (sz a),
              ((OrdPart (insert a ι) s sz).filter fun P => P a = T).card * ∏ j ∈ ι, (sz j)! := by
            rw [𝓉             , 𝓎             ]
            refine 𝒩                rfl fun T _ => by ring
      _ = (sz a)! * ∑ T ∈ s.powersetCard (sz a), (s.card - sz a)! := by
            congr 1
            refine 𝒩                rfl fun T hT => ?_
            rw [card_ordPart_filter_eq (insert a ι) s sz ha_mem hT, herase]
            obtain ⟨hTsub, hTcard⟩ := 𝒲.mp                       hT
            have hscard : (s \ T).card = s.card - sz a := by
              rw [𝓚                           hTsub, hTcard]
            exact hscard ▸ ih (s \ T) sz (by omega)
      _ = (sz a)! * (s.card.choose (sz a) * (s.card - sz a)!) := by
            rw [𝒢               , 𝓥                       , smul_eq_mul]
      _ = s.card.choose (sz a) * (sz a)! * (s.card - sz a)! := by ring
      _ = s.card ! := 𝔅                                      hsza_le

/-- Exact uniform marginal of block `a ∈ ι` in `OrdPart ι s sz`. -/
private lemma ordPart_uniform_marginal {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (ι : Finset (Fin r)) (s : Finset α) (sz : Fin r → ℕ)
    (hsum : ∑ j ∈ ι, sz j = s.card) {a : Fin r} (ha : a ∈ ι)
    {T : Finset α} (hT : T ∈ s.powersetCard (sz a)) :
    ((OrdPart ι s sz).filter fun P => P a = T).card * s.card.choose (sz a) =
      (OrdPart ι s sz).card := by
  obtain ⟨hTsub, hTcard⟩ := 𝒲.mp                       hT
  have hsza_le : sz a ≤ s.card := by
    rw [← hTcard]; exact 𝒴                   hTsub
  have hprod_pos : 0 < ∏ j ∈ ι, (sz j)! :=
    𝔪               fun j _ => 𝓽                 _
  have hprod_split : (sz a)! * ∏ j ∈ ι.erase a, (sz j)! = ∏ j ∈ ι, (sz j)! :=
    𝓯                     ι (fun j => (sz j)!) ha
  have hsum_er : ∑ j ∈ ι.erase a, sz j = (s \ T).card := by
    have h1 := 𝒾                    ι sz ha
    rw [𝓚                           hTsub, hTcard]; omega
  have hsub := card_ordPart (ι.erase a) (s \ T) sz hsum_er
  have hfull := card_ordPart ι s sz hsum
  have hscard : (s \ T).card = s.card - sz a := by rw [𝓚                           hTsub, hTcard]
  have hmul :
      (((OrdPart ι s sz).filter fun P => P a = T).card * s.card.choose (sz a)) *
        ∏ j ∈ ι, (sz j)! = (OrdPart ι s sz).card * ∏ j ∈ ι, (sz j)! := by
    conv_lhs => rw [card_ordPart_filter_eq ι s sz ha hT, ← hprod_split]
    calc
      (OrdPart (ι.erase a) (s \ T) sz).card * s.card.choose (sz a) *
          ((sz a)! * ∏ j ∈ ι.erase a, (sz j)!)
          = s.card.choose (sz a) * (sz a)! *
              ((OrdPart (ι.erase a) (s \ T) sz).card * ∏ j ∈ ι.erase a, (sz j)!) := by ring
      _ = s.card.choose (sz a) * (sz a)! * (s.card - sz a)! := by rw [hsub, hscard]
      _ = s.card ! := 𝔅                                      hsza_le
      _ = (OrdPart ι s sz).card * ∏ j ∈ ι, (sz j)! := hfull.symm
  exact Nat.eq_of_mul_eq_mul_right hprod_pos hmul

private lemma mem_OrdPart_univ {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {s : Finset α} {sz : Fin r → ℕ} {P : Fin r → Finset α} :
    P ∈ OrdPart 𝒝           s sz ↔
      (∀ j, P j ⊆ s) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
      𝒝.biUnion           P = s ∧
      (∀ j, (P j).card = sz j) := by
  simp [OrdPart]

/-- Derangement lower bound: `3 * numDerangements N ≥ N! + 3` for all `N ≥ 4`. -/
private lemma three_mul_numDerangements_ge : ∀ N : ℕ, 4 ≤ N → N ! + 3 ≤ 3 * numDerangements N := by
  intro N hN
  obtain ⟨t, rfl⟩ := 𝓃                       hN
  induction t with
  | zero => decide
  | succ t ih =>
    have hstep := numDerangements_succ (4 + t)
    have hih : (((4 + t)! + 3 : ℕ) : ℤ) ≤ ((3 * numDerangements (4 + t) : ℕ) : ℤ) := by
      exact_mod_cast ih (by omega)
    have hpow : (-1 : ℤ) ^ (4 + t) ≤ 1 := by
      rcases neg_one_pow_eq_or ℤ (4 + t) with h | h
      · rw [h]
      · rw [h]; norm_num
    have hge_z : (((4 + (t + 1))! + 3 : ℕ) : ℤ) ≤ ((3 * numDerangements (4 + (t + 1)) : ℕ) : ℤ) := by
      have heq : 4 + (t + 1) = (4 + t) + 1 := by omega
      rw [heq]
      push_cast [𝔋                 ] at hih hstep ⊢
      rw [hstep]
      have ht_nonneg : (0 : ℤ) ≤ (t : ℤ) := 𝒬               t
      nlinarith
    exact_mod_cast hge_z

/-- Extending a partial injection from `A` to `B` (`|A| = |B|`) shows that at least
`numDerangements |A|` bijections `A ≃ B` avoid a given injective function `M`. -/
private lemma card_equiv_avoid_inj_ge_derangements {α : Type*} [DecidableEq α]
    (A B : Finset α) (hcard : A.card = B.card) (M : α → α) (hMinj : 𝓵                  M) :
    numDerangements A.card ≤
      (𝒝.filter           fun e : {x // x ∈ A} ≃ {y // y ∈ B} => ∀ x, (e x).1 ≠ M x.1).card := by
  let A₀ : Finset α := A.filter fun x => M x ∈ B
  let B₀ : Finset α := A₀.image M
  have hB₀_sub : B₀ ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := 𝒹.mp                hy
    exact (𝒜.mp                 hx).2
  have hAB₀ : A₀.card = B₀.card := (𝔏                              A₀ hMinj).symm
  have hcomp_card : (A \ A₀).card = (B \ B₀).card := by
    have h1 : (A \ A₀).card + A₀.card = A.card :=
      𝒪                                  (𝒺                    (fun x => M x ∈ B) A)
    have h2 : (B \ B₀).card + B₀.card = B.card := 𝒪                                  hB₀_sub
    omega
  have hcomp_fintype : 𝔇            {x // x ∈ A \ A₀} = 𝔇            {y // y ∈ B \ B₀} := by
    simpa only [𝓮               ] using hcomp_card
  let ψ : {x // x ∈ A \ A₀} ≃ {y // y ∈ B \ B₀} := 𝔚                     hcomp_fintype
  -- Glue `M` on `A₀` with `ψ` on `A \ A₀` to get a bijection `phi : A ≃ B`
  have hB₀_inv : ∀ y ∈ B₀, ∃ x ∈ A₀, M x = y := fun y hy => 𝒹.mp                hy
  let phi_to : {x // x ∈ A} → {y // y ∈ B} := fun x =>
    if hx : x.1 ∈ A₀ then ⟨M x.1, (𝒜.mp                 hx).2⟩
    else ⟨(ψ ⟨x.1, 𝒡.mpr                ⟨x.2, hx⟩⟩).1,
      (𝒡.mp                (ψ ⟨x.1, 𝒡.mpr                ⟨x.2, hx⟩⟩).2).1⟩
  let phi_inv : {y // y ∈ B} → {x // x ∈ A} := fun y =>
    if hy : y.1 ∈ B₀ then
      ⟨(hB₀_inv y.1 hy).choose, (𝒜.mp                 (hB₀_inv y.1 hy).choose_spec.1).1⟩
    else ⟨(ψ.symm ⟨y.1, 𝒡.mpr                ⟨y.2, hy⟩⟩).1,
      (𝒡.mp                (ψ.symm ⟨y.1, 𝒡.mpr                ⟨y.2, hy⟩⟩).2).1⟩
  have hphi_left : 𝔷                    phi_inv phi_to := by
    intro x
    ext
    by_cases hx : x.1 ∈ A₀
    · have hMx : M x.1 ∈ B₀ := 𝔖                       M hx
      simp only [phi_to, hx, ↓reduceDIte, phi_inv, hMx]
      exact hMinj (hB₀_inv (M x.1) hMx).choose_spec.2
    · have hψ_not : (ψ ⟨x.1, 𝒡.mpr                ⟨x.2, hx⟩⟩).1 ∉ B₀ :=
        (𝒡.mp                (ψ ⟨x.1, 𝒡.mpr                ⟨x.2, hx⟩⟩).2).2
      simp only [phi_to, hx, ↓reduceDIte, phi_inv, hψ_not]
      exact congrArg Subtype.val (ψ.symm_apply_apply ⟨x.1, 𝒡.mpr                ⟨x.2, hx⟩⟩)
  have hphi_right : 𝔶                     phi_inv phi_to := by
    intro y
    ext
    by_cases hy : y.1 ∈ B₀
    · have hch := (hB₀_inv y.1 hy).choose_spec
      simp only [phi_inv, hy, ↓reduceDIte, phi_to, hch.1]
      exact hch.2
    · have hψ_not : (ψ.symm ⟨y.1, 𝒡.mpr                ⟨y.2, hy⟩⟩).1 ∉ A₀ :=
        (𝒡.mp                (ψ.symm ⟨y.1, 𝒡.mpr                ⟨y.2, hy⟩⟩).2).2
      simp only [phi_inv, hy, ↓reduceDIte, phi_to, hψ_not]
      exact congrArg Subtype.val (ψ.apply_symm_apply ⟨y.1, 𝒡.mpr                ⟨y.2, hy⟩⟩)
  let phi : {x // x ∈ A} ≃ {y // y ∈ B} := ⟨phi_to, phi_inv, hphi_left, hphi_right⟩
  have hphi_on_A₀ : ∀ x : {x // x ∈ A}, M x.1 ∈ B → (phi x).1 = M x.1 := by
    intro x hMx
    have hxA₀ : x.1 ∈ A₀ := 𝒜.mpr                 ⟨x.2, hMx⟩
    simp [phi, phi_to, hxA₀]
  have hder_card : (𝒝           : Finset (derangements {x // x ∈ A})).card =
      numDerangements A.card := by
    rw [𝒼               , card_derangements_eq_numDerangements, 𝓮               ]
  rw [← hder_card]
  refine 𝔒                            (fun d : derangements {x // x ∈ A} => d.1.trans phi) ?_ ?_
  · intro d _
    refine 𝒜.mpr                 ⟨𝒞               _, fun x hEq => ?_⟩
    have hMxB : M x.1 ∈ B := hEq ▸ (phi (d.1 x)).2
    have hphix : (phi x).1 = M x.1 := hphi_on_A₀ x hMxB
    have hphieq : phi (d.1 x) = phi x := Subtype.ext (by simpa [Equiv.trans_apply] using hEq.trans hphix.symm)
    exact d.2 x (phi.injective hphieq)
  · intro d₁ _ d₂ _ hEq
    ext x
    have h := congrArg (fun e : {x // x ∈ A} ≃ {y // y ∈ B} => e x) hEq
    exact congrArg Subtype.val (phi.injective h)

/-- Set of unordered pairs `(i, j)` with `i < j` in `Fin r`. -/
private def UpperPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  𝒝.filter           fun p => p.1 < p.2

/-- For a fixed `M`-closed `U`, the matchings agreeing with `M` on `U`. -/
private noncomputable def SubMatching {r c : ℕ} (M : Partners r c) (U : Finset (Vertex r c)) :
    Finset (Partners r c) :=
  𝒝.filter           fun f => IsMatching f ∧ ∀ v ∈ U, f v = M v

/-- Matchings in `SubMatching M U` that avoid `M` outside `U` (i.e. agree with `M` on exactly `U`). -/
private noncomputable def FiberU {r c : ℕ} (M : Partners r c) (U : Finset (Vertex r c)) :
    Finset (Partners r c) :=
  (SubMatching M U).filter fun f => ∀ v, v ∉ U → f v ≠ M v

/-- Vertices in part `i` outside `U`. -/
private def PartV {r c : ℕ} (U : Finset (Vertex r c)) (i : Fin r) : Finset (Vertex r c) :=
  (𝒝           \ U).filter fun v => v.1 = i

/-- Vertices in `PartV U i` matched by `f` into part `j`. -/
private def sliceOf {r c : ℕ} (U : Finset (Vertex r c)) (f : Partners r c) (i j : Fin r) :
    Finset (Vertex r c) :=
  (PartV U i).filter fun v => (f v).1 = j

/-- Count matrix of `f` outside `U`. -/
private def matOf {r c : ℕ} (U : Finset (Vertex r c)) (f : Partners r c) (i j : Fin r) : ℕ :=
  (sliceOf U f i j).card

/-- Predicate that a family `S : Fin r → Fin r → Finset (Vertex r c)` is a valid slice structure
for `Finset.univ \ U`. -/
private def ValidSlice {r c : ℕ} (U : Finset (Vertex r c))
    (S : Fin r → Fin r → Finset (Vertex r c)) : Prop :=
  (∀ i j, S i j ⊆ PartV U i) ∧
  (∀ i, S i i = ∅) ∧
  (∀ i j₁ j₂, j₁ ≠ j₂ → Disjoint (S i j₁) (S i j₂)) ∧
  (∀ i, 𝒝.biUnion           (S i) = PartV U i) ∧
  (∀ i j, (S i j).card = (S j i).card)

/-- Predicate that a matrix `m : Fin r → Fin r → ℕ` is a valid degree-realizing matrix for `PartV U`. -/
private def ValidMat {r c : ℕ} (U : Finset (Vertex r c)) (m : Fin r → Fin r → ℕ) : Prop :=
  (∀ i, m i i = 0) ∧
  (∀ i j, m i j = m j i) ∧
  (∀ i, ∑ j : Fin r, m i j = (PartV U i).card)

private lemma subMatching_preserves_notMem {r c : ℕ} {M : Partners r c} (_hM : IsMatching M)
    {U : Finset (Vertex r c)} (hUcl : ∀ v ∈ U, M v ∈ U)
    {f : Partners r c} (hf : f ∈ SubMatching M U) {v : Vertex r c} (hv : v ∉ U) :
    f v ∉ U := by
  obtain ⟨hfM, hfU⟩ := (𝒜.mp                 hf).2
  intro hfv
  have h1 : f (f v) = M (f v) := hfU (f v) hfv
  rw [hfM.1 v] at h1
  exact hv (h1 ▸ hUcl (f v) hfv)

private lemma sliceOf_valid {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    {U : Finset (Vertex r c)} (hUcl : ∀ v ∈ U, M v ∈ U)
    {f : Partners r c} (hf : f ∈ SubMatching M U) :
    ValidSlice U (sliceOf U f) := by
  obtain ⟨hfM, _⟩ := (𝒜.mp                 hf).2
  refine ⟨fun i j => 𝒺                    _ _, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [𝔈                                ]
    intro v hv
    obtain ⟨hvP, hfv⟩ := 𝒜.mp                 hv
    have hv1 : v.1 = i := (𝒜.mp                 hvP).2
    exact hfM.2 v (hfv.trans hv1.symm)
  · intro i j₁ j₂ hne
    rw [𝒥                   ]
    intro v h1 h2
    exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
  · intro i
    ext v
    simp only [𝒦                 , 𝒞              , true_and, sliceOf, 𝒜                ]
    exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨(f v).1, hv, rfl⟩⟩
  · intro i j
    refine 𝒸               (fun v _ => f v) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvP, hfvj⟩ := 𝒜.mp                 hv
      obtain ⟨hvV, hvi⟩ := 𝒜.mp                 hvP
      have hvnotU : v ∉ U := (𝒡.mp                hvV).2
      have hfvnotU : f v ∉ U := subMatching_preserves_notMem hM hUcl hf hvnotU
      refine 𝒜.mpr                
        ⟨𝒜.mpr                 ⟨𝒡.mpr                ⟨𝒞               _, hfvnotU⟩, hfvj⟩, ?_⟩
      rw [hfM.1 v]; exact hvi
    · intro v₁ _ v₂ _ h; exact matching_injective hfM h
    · intro w hw
      obtain ⟨hwP, hfwi⟩ := 𝒜.mp                 hw
      obtain ⟨hwV, hwj⟩ := 𝒜.mp                 hwP
      have hwnotU : w ∉ U := (𝒡.mp                hwV).2
      have hfwnotU : f w ∉ U := subMatching_preserves_notMem hM hUcl hf hwnotU
      refine ⟨f w, ?_, hfM.1 w⟩
      refine 𝒜.mpr                
        ⟨𝒜.mpr                 ⟨𝒡.mpr                ⟨𝒞               _, hfwnotU⟩, hfwi⟩, ?_⟩
      rw [hfM.1 w]; exact hwj

private lemma matOf_valid {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    {U : Finset (Vertex r c)} (hUcl : ∀ v ∈ U, M v ∈ U)
    {f : Partners r c} (hf : f ∈ SubMatching M U) :
    ValidMat U (matOf U f) := by
  obtain ⟨_, hdiag, hdisj, hunion, hcard⟩ := sliceOf_valid hM hUcl hf
  refine ⟨fun i => by simp [matOf, hdiag i], fun i j => hcard i j, fun i => ?_⟩
  rw [← hunion i, 𝒯                  ]
  · rfl
  · intro j₁ _ j₂ _ hne; exact hdisj i j₁ j₂ hne

/-- Exact count of matchings in `SubMatching M U` (and in `FiberU M U`) realizing a fixed `ValidSlice S`. -/
private lemma card_subMatching_and_fiber_of_slice {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    {U : Finset (Vertex r c)} (hUcl : ∀ v ∈ U, M v ∈ U)
    {S : Fin r → Fin r → Finset (Vertex r c)} (hS : ValidSlice U S) :
    ((SubMatching M U).filter fun f => sliceOf U f = S).card =
      ∏ p ∈ UpperPairs r, ((S p.1 p.2).card)! ∧
    ((FiberU M U).filter fun f => sliceOf U f = S).card =
      ∏ p ∈ UpperPairs r,
        (𝒝.filter           fun e : {x // x ∈ S p.1 p.2} ≃ {y // y ∈ S p.2 p.1} =>
          ∀ x, (e x).1 ≠ M x.1).card := by
  obtain ⟨hSsub, hSdiag, hSdisj, hSunion, hScard⟩ := hS
  -- Helper: unique partner-part index `j` of any `v ∉ U`
  have huniq_j : ∀ v : Vertex r c, v ∉ U → ∃! j : Fin r, v ∈ S v.1 j := by
    intro v hv
    have hvP : v ∈ PartV U v.1 := 𝒜.mpr                 ⟨𝒡.mpr                ⟨𝒞               _, hv⟩, rfl⟩
    rw [← hSunion v.1] at hvP
    obtain ⟨j, _, hvj⟩ := 𝒦.mp                  hvP
    refine ⟨j, hvj, fun j' hvj' => ?_⟩
    by_contra hne
    exact 𝒥.mp                    (hSdisj v.1 j' j hne) hvj' hvj
  -- Product type of bijections on upper pairs
  let E := ∀ p : {p : Fin r × Fin r // p ∈ UpperPairs r},
    {x // x ∈ S p.1.1 p.1.2} ≃ {y // y ∈ S p.1.2 p.1.1}
  -- Reconstruct `f : Partners r c` from `σ : E`
  let build : E → Partners r c := fun σ v =>
    if hv : v ∈ U then M v
    else
      let j := (huniq_j v hv).choose
      let hvj : v ∈ S v.1 j := (huniq_j v hv).choose_spec.1
      if hlt : v.1 < j then
        (σ ⟨(v.1, j), 𝒜.mpr                 ⟨𝒞               _, hlt⟩⟩ ⟨v, hvj⟩).1
      else
        have hgt : j < v.1 := by
          have hne : v.1 ≠ j := fun h => by
            rw [← h, hSdiag] at hvj; exact 𝓄                   v hvj
          exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        ((σ ⟨(j, v.1), 𝒜.mpr                 ⟨𝒞               _, hgt⟩⟩).symm ⟨v, hvj⟩).1
  have hbuild_mem : ∀ σ : E, ∀ i j : Fin r, ∀ v (hv : v ∈ S i j),
      build σ v ∈ S j i ∧
      (∀ hlt : i < j, build σ v = (σ ⟨(i, j), 𝒜.mpr                 ⟨𝒞               _, hlt⟩⟩ ⟨v, hv⟩).1) ∧
      (∀ hgt : j < i, build σ v = ((σ ⟨(j, i), 𝒜.mpr                 ⟨𝒞               _, hgt⟩⟩).symm ⟨v, hv⟩).1) := by
    intro σ i j v hv
    have hvP : v ∈ PartV U i := hSsub i j hv
    have hvV : v ∉ U := (𝒡.mp                (𝒜.mp                 hvP).1).2
    have hvi : v.1 = i := (𝒜.mp                 hvP).2
    have hch : (huniq_j v hvV).choose = j :=
      ((huniq_j v hvV).choose_spec.2 j (hvi.symm ▸ hv)).symm
    have hsub_lt : ∀ {a j₁ j₂ : Fin r} (h : j₁ = j₂) (h1 : a < j₁) (h2 : a < j₂)
        (hv1 : v ∈ S a j₁) (hv2 : v ∈ S a j₂),
        (σ ⟨(a, j₁), 𝒜.mpr                 ⟨𝒞               _, h1⟩⟩ ⟨v, hv1⟩).1 =
        (σ ⟨(a, j₂), 𝒜.mpr                 ⟨𝒞               _, h2⟩⟩ ⟨v, hv2⟩).1 := by
      rintro a j₁ _ rfl _ _ _ _; rfl
    have hsub_gt : ∀ {a j₁ j₂ : Fin r} (h : j₁ = j₂) (h1 : j₁ < a) (h2 : j₂ < a)
        (hv1 : v ∈ S a j₁) (hv2 : v ∈ S a j₂),
        ((σ ⟨(j₁, a), 𝒜.mpr                 ⟨𝒞               _, h1⟩⟩).symm ⟨v, hv1⟩).1 =
        ((σ ⟨(j₂, a), 𝒜.mpr                 ⟨𝒞               _, h2⟩⟩).symm ⟨v, hv2⟩).1 := by
      rintro a j₁ _ rfl _ _ _ _; rfl
    have hbuild_eq : ∀ hlt : i < j,
        build σ v = (σ ⟨(i, j), 𝒜.mpr                 ⟨𝒞               _, hlt⟩⟩ ⟨v, hv⟩).1 := by
      intro hlt
      subst hvi
      simp only [build, hvV, ↓reduceDIte]
      have hlt' : v.1 < (huniq_j v hvV).choose := hch ▸ hlt
      simp only [hlt', ↓reduceDIte]
      exact hsub_lt hch hlt' hlt _ hv
    have hbuild_eq_gt : ∀ hgt : j < i,
        build σ v = ((σ ⟨(j, i), 𝒜.mpr                 ⟨𝒞               _, hgt⟩⟩).symm ⟨v, hv⟩).1 := by
      intro hgt
      subst hvi
      simp only [build, hvV, ↓reduceDIte]
      have hnlt : ¬ v.1 < (huniq_j v hvV).choose := by rw [hch]; exact not_lt.mpr (le_of_lt hgt)
      simp only [hnlt, ↓reduceDIte]
      exact hsub_gt hch (by rw [hch]; exact hgt) hgt _ hv
    have hne : i ≠ j := by
      rintro rfl; rw [hSdiag] at hv; exact 𝓄                   v hv
    refine ⟨?_, hbuild_eq, hbuild_eq_gt⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hbuild_eq hlt]; exact (σ _ _).2
    · rw [hbuild_eq_gt hgt]; exact ((σ _).symm _).2
  have hbuild_sub : ∀ σ : E, build σ ∈ SubMatching M U ∧ sliceOf U (build σ) = S := by
    intro σ
    have hU : ∀ v ∈ U, build σ v = M v := fun v hv => by simp [build, hv]
    have hmatch : IsMatching (build σ) := by
      constructor
      · intro v
        by_cases hv : v ∈ U
        · rw [hU v hv, hU (M v) (hUcl v hv), hM.1 v]
        · obtain ⟨j, hvj⟩ : ∃ j, v ∈ S v.1 j := ⟨_, (huniq_j v hv).choose_spec.1⟩
          have hne : v.1 ≠ j := fun h => by rw [← h, hSdiag] at hvj; exact 𝓄                   v hvj
          obtain ⟨hmem, hlt_eq, hgt_eq⟩ := hbuild_mem σ v.1 j v hvj
          obtain ⟨_, hlt_eq2, hgt_eq2⟩ := hbuild_mem σ j v.1 (build σ v) hmem
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hgt_eq2 hlt]
            have hsub : (⟨build σ v, hmem⟩ : {y // y ∈ S j v.1}) =
                σ ⟨(v.1, j), 𝒜.mpr                 ⟨𝒞               _, hlt⟩⟩ ⟨v, hvj⟩ :=
              Subtype.ext (hlt_eq hlt)
            rw [hsub, Equiv.symm_apply_apply]
          · rw [hlt_eq2 hgt]
            have hsub : (⟨build σ v, hmem⟩ : {y // y ∈ S j v.1}) =
                (σ ⟨(j, v.1), 𝒜.mpr                 ⟨𝒞               _, hgt⟩⟩).symm ⟨v, hvj⟩ :=
              Subtype.ext (hgt_eq hgt)
            rw [hsub, Equiv.apply_symm_apply]
      · intro v
        by_cases hv : v ∈ U
        · rw [hU v hv]; exact hM.2 v
        · obtain ⟨j, hvj⟩ : ∃ j, v ∈ S v.1 j := ⟨_, (huniq_j v hv).choose_spec.1⟩
          have hne : v.1 ≠ j := fun h => by rw [← h, hSdiag] at hvj; exact 𝓄                   v hvj
          have hmem := (hbuild_mem σ v.1 j v hvj).1
          have h1 : (build σ v).1 = j := (𝒜.mp                 (hSsub j v.1 hmem)).2
          intro hEq; exact hne (h1.symm.trans hEq).symm
    refine ⟨𝒜.mpr                 ⟨𝒞               _, hmatch, hU⟩, ?_⟩
    funext i j
    ext v
    simp only [sliceOf, 𝒜                ]
    constructor
    · rintro ⟨hvP, hfvj⟩
      have hvV : v ∉ U := (𝒡.mp                (𝒜.mp                 hvP).1).2
      have hvi : v.1 = i := (𝒜.mp                 hvP).2
      obtain ⟨j', hvj'⟩ : ∃ j', v ∈ S i j' :=
        ⟨(huniq_j v hvV).choose, by rw [← hvi]; exact (huniq_j v hvV).choose_spec.1⟩
      have hmem := (hbuild_mem σ i j' v hvj').1
      have h1 : (build σ v).1 = j' := (𝒜.mp                 (hSsub j' i hmem)).2
      have : j' = j := h1.symm.trans hfvj
      exact this ▸ hvj'
    · intro hv
      refine ⟨hSsub i j hv, ?_⟩
      exact (𝒜.mp                 (hSsub j i (hbuild_mem σ i j v hv).1)).2
  have hbuild_inj : 𝓵                  build := by
    intro σ₁ σ₂ hEq
    funext ⟨⟨i, j⟩, hij⟩
    refine Equiv.ext fun ⟨v, hv⟩ => Subtype.ext ?_
    have hlt : i < j := (𝒜.mp                 hij).2
    have h1 := (hbuild_mem σ₁ i j v hv).2.1 hlt
    have h2 := (hbuild_mem σ₂ i j v hv).2.1 hlt
    rw [← h1, ← h2, hEq]
  have hbuild_surj : ∀ f ∈ (SubMatching M U).filter fun f => sliceOf U f = S,
      ∃ σ : E, build σ = f := by
    intro f hf
    obtain ⟨hfSub, hfS⟩ := 𝒜.mp                 hf
    obtain ⟨hfM, hfU⟩ := (𝒜.mp                 hfSub).2
    have hmap : ∀ i j : Fin r, ∀ v ∈ S i j, f v ∈ S j i := by
      intro i j v hv
      rw [← hfS] at hv ⊢
      obtain ⟨hvP, hfvj⟩ := 𝒜.mp                 hv
      obtain ⟨hvV, hvi⟩ := 𝒜.mp                 hvP
      have hfvnotU := subMatching_preserves_notMem hM hUcl hfSub (𝒡.mp                hvV).2
      refine 𝒜.mpr                
        ⟨𝒜.mpr                 ⟨𝒡.mpr                ⟨𝒞               _, hfvnotU⟩, hfvj⟩, ?_⟩
      rw [hfM.1 v]; exact hvi
    let σ : E := fun p =>
      ⟨fun x => ⟨f x.1, hmap p.1.1 p.1.2 x.1 x.2⟩,
       fun y => ⟨f y.1, hmap p.1.2 p.1.1 y.1 y.2⟩,
       fun x => Subtype.ext (hfM.1 x.1),
       fun y => Subtype.ext (hfM.1 y.1)⟩
    refine ⟨σ, ?_⟩
    funext v
    by_cases hv : v ∈ U
    · simp [build, hv, hfU v hv]
    · obtain ⟨j, hvj⟩ : ∃ j, v ∈ S v.1 j := ⟨_, (huniq_j v hv).choose_spec.1⟩
      have hne : v.1 ≠ j := fun h => by rw [← h, hSdiag] at hvj; exact 𝓄                   v hvj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hbuild_mem σ v.1 j v hvj).2.1 hlt
      · exact (hbuild_mem σ v.1 j v hvj).2.2 hgt
  -- Characterize `build σ ∈ FiberU M U`
  have hbuild_fiber : ∀ σ : E,
      build σ ∈ FiberU M U ↔ ∀ p : {p : Fin r × Fin r // p ∈ UpperPairs r},
        ∀ x : {x // x ∈ S p.1.1 p.1.2}, (σ p x).1 ≠ M x.1 := by
    intro σ
    have hsub := (hbuild_sub σ).1
    simp only [FiberU, 𝒜                , hsub, true_and]
    constructor
    · intro havoid ⟨⟨i, j⟩, hij⟩ ⟨v, hv⟩
      have hlt : i < j := (𝒜.mp                 hij).2
      have hvV : v ∉ U := (𝒡.mp                (𝒜.mp                 (hSsub i j hv)).1).2
      rw [← (hbuild_mem σ i j v hv).2.1 hlt]
      exact havoid v hvV
    · intro havoid v hv
      obtain ⟨j, hvj⟩ : ∃ j, v ∈ S v.1 j := ⟨_, (huniq_j v hv).choose_spec.1⟩
      have hne : v.1 ≠ j := fun h => by rw [← h, hSdiag] at hvj; exact 𝓄                   v hvj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [(hbuild_mem σ v.1 j v hvj).2.1 hlt]
        exact havoid ⟨(v.1, j), 𝒜.mpr                 ⟨𝒞               _, hlt⟩⟩ ⟨v, hvj⟩
      · intro hEq
        let w := build σ v
        have hwmem : w ∈ S j v.1 := (hbuild_mem σ v.1 j v hvj).1
        have hwbuild : build σ w = v := (𝒜.mp                 hsub).2.1.1 v
        have hMw : M w = v := by rw [show w = M v from hEq, hM.1 v]
        have h1 : (σ ⟨(j, v.1), 𝒜.mpr                 ⟨𝒞               _, hgt⟩⟩ ⟨w, hwmem⟩).1 = M w := by
          rw [← (hbuild_mem σ j v.1 w hwmem).2.1 hgt, hwbuild, hMw]
        exact havoid ⟨(j, v.1), 𝒜.mpr                 ⟨𝒞               _, hgt⟩⟩ ⟨w, hwmem⟩ h1
  -- Both cardinality formulas follow directly from `build`
  constructor
  · have hbij : ((SubMatching M U).filter fun f => sliceOf U f = S).card =
        (𝒝           : Finset E).card := by
      symm
      refine 𝒸               (fun σ _ => build σ) ?_ ?_ ?_
      · intro σ _; exact 𝒜.mpr                 (hbuild_sub σ)
      · intro σ₁ _ σ₂ _ h; exact hbuild_inj h
      · intro f hf; obtain ⟨σ, rfl⟩ := hbuild_surj f hf; exact ⟨σ, 𝒞               _, rfl⟩
    rw [hbij, 𝒼               , 𝔺              ]
    rw [← 𝔞                    (UpperPairs r)]
    refine 𝓪                 rfl fun p _ => ?_
    have hcard_eq : 𝔇            {x // x ∈ S p.1.1 p.1.2} = 𝔇            {y // y ∈ S p.1.2 p.1.1} := by
      simpa only [𝓮               ] using hScard p.1.1 p.1.2
    rw [𝔾                  (𝔚                     hcard_eq), 𝓮               ]
  · let GoodE : Finset E := 𝓭                fun p : {p : Fin r × Fin r // p ∈ UpperPairs r} =>
      𝒝.filter           fun e : {x // x ∈ S p.1.1 p.1.2} ≃ {y // y ∈ S p.1.2 p.1.1} =>
        ∀ x, (e x).1 ≠ M x.1
    have hbij : ((FiberU M U).filter fun f => sliceOf U f = S).card = GoodE.card := by
      symm
      refine 𝒸               (fun σ _ => build σ) ?_ ?_ ?_
      · intro σ hσ
        dsimp only [GoodE] at hσ
        rw [𝒽                   ] at hσ
        have hσ' : ∀ p x, (σ p x).1 ≠ M x.1 := fun p => (𝒜.mp                 (hσ p)).2
        exact 𝒜.mpr                 ⟨(hbuild_fiber σ).mpr hσ', (hbuild_sub σ).2⟩
      · intro σ₁ _ σ₂ _ h; exact hbuild_inj h
      · intro f hf
        obtain ⟨hfFib, hfS⟩ := 𝒜.mp                 hf
        have hfSub : f ∈ SubMatching M U := (𝒜.mp                 hfFib).1
        obtain ⟨σ, rfl⟩ := hbuild_surj f (𝒜.mpr                 ⟨hfSub, hfS⟩)
        refine ⟨σ, ?_, rfl⟩
        dsimp only [GoodE]
        rw [𝒽                   ]
        intro p
        exact 𝒜.mpr                 ⟨𝒞               _, (hbuild_fiber σ).mp hfFib p⟩
    rw [hbij, 𝓘                    ]
    rw [← 𝔞                    (UpperPairs r)]

/-- Product of factorials over all ordered pairs equals the square of the product over `UpperPairs r`. -/
private lemma prod_mat_factorial_sq {r : ℕ} (m : Fin r → Fin r → ℕ)
    (hdiag : ∀ i, m i i = 0) (hsymm : ∀ i j, m i j = m j i) :
    (∏ i : Fin r, ∏ j : Fin r, (m i j)!) = (∏ p ∈ UpperPairs r, (m p.1 p.2)!) ^ 2 := by
  have h1 : ∏ i : Fin r, ∏ j : Fin r, (m i j)! = ∏ p : Fin r × Fin r, (m p.1 p.2)! :=
    (𝔸                      (fun p : Fin r × Fin r => (m p.1 p.2)!)).symm
  rw [h1]
  let Lower := (𝒝           : Finset (Fin r × Fin r)).filter fun p => p.2 < p.1
  let Diag := (𝒝           : Finset (Fin r × Fin r)).filter fun p => p.1 = p.2
  have hpart : (𝒝           : Finset (Fin r × Fin r)) = UpperPairs r ∪ (Lower ∪ Diag) := by
    ext ⟨i, j⟩
    simp only [𝒞              , 𝓜               , UpperPairs, Lower, Diag, 𝒜                ,
      true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint (UpperPairs r) (Lower ∪ Diag) := by
    rw [𝒥                   ]
    intro p hp1 hp2
    simp only [UpperPairs, Lower, Diag, 𝓜               , 𝒜                , 𝒞              ,
      true_and] at hp1 hp2
    rcases hp2 with h | h
    · exact lt_asymm hp1 h
    · exact ne_of_lt hp1 h
  have hd2 : Disjoint Lower Diag := by
    rw [𝒥                   ]
    intro p hp1 hp2
    simp only [Lower, Diag, 𝒜                , 𝒞              , true_and] at hp1 hp2
    exact ne_of_gt hp1 hp2
  have hdiag_prod : ∏ p ∈ Diag, (m p.1 p.2)! = 1 :=
    𝕅                  fun p hp => by
      have heq : p.1 = p.2 := (𝒜.mp                 hp).2
      rw [heq, hdiag, Nat.factorial_zero]
  have hlower_prod : ∏ p ∈ Lower, (m p.1 p.2)! = ∏ p ∈ UpperPairs r, (m p.1 p.2)! := by
    refine 𝕆               (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Lower, UpperPairs, 𝒜                , 𝒞              , true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h2 h1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [Lower, UpperPairs, 𝒜                , 𝒞              , true_and] at hp ⊢
      exact hp
    · intro p _; exact congrArg 𝔜             (hsymm p.1 p.2)
  rw [hpart, 𝔧                 hd1, 𝔧                 hd2, hdiag_prod, mul_one, hlower_prod, sq]

/-- Exact pure-`ℕ` cardinality of `{f ∈ SubMatching M U | matOf U f = m}` for any `ValidMat U m`. -/
private lemma card_subMatching_of_mat {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    {U : Finset (Vertex r c)} (hUcl : ∀ v ∈ U, M v ∈ U)
    {m : Fin r → Fin r → ℕ} (hm : ValidMat U m) :
    ((SubMatching M U).filter fun f => matOf U f = m).card *
      (∏ p ∈ UpperPairs r, (m p.1 p.2)!) =
      ∏ i : Fin r, ((PartV U i).card)! := by
  obtain ⟨hmdiag, hmsymm, hmrow⟩ := hm
  let SlicesM : Finset (Fin r → Fin r → Finset (Vertex r c)) :=
    𝓭                fun i : Fin r => OrdPart 𝒝           (PartV U i) (m i)
  have hSlices_valid : ∀ S ∈ SlicesM, ValidSlice U S ∧ ∀ i j, (S i j).card = m i j := by
    intro S hS
    rw [𝒽                   ] at hS
    have hS' := fun i => mem_OrdPart_univ.mp (hS i)
    refine ⟨⟨fun i j => (hS' i).1 j, fun i => ?_, fun i j₁ j₂ hne => (hS' i).2.1 j₁ j₂ hne,
      fun i => (hS' i).2.2.1, fun i j => by rw [(hS' i).2.2.2 j, (hS' j).2.2.2 i, hmsymm i j]⟩,
      fun i j => (hS' i).2.2.2 j⟩
    exact 𝓋.mp                   ((hS' i).2.2.2 i ▸ hmdiag i)
  have hpart : ((SubMatching M U).filter fun f => matOf U f = m).card =
      ∑ S ∈ SlicesM, ((SubMatching M U).filter fun f => sliceOf U f = S).card := by
    rw [← 𝒯                  ]
    · congr 1
      ext f
      simp only [𝒦                 , 𝒜                ]
      constructor
      · rintro ⟨hfSub, hfm⟩
        refine ⟨sliceOf U f, ?_, hfSub, rfl⟩
        obtain ⟨hSsub, _, hSdisj, hSunion, _⟩ := sliceOf_valid hM hUcl hfSub
        rw [𝒽                   ]
        intro i
        exact mem_OrdPart_univ.mpr ⟨hSsub i, hSdisj i, hSunion i, fun j => congrFun (congrFun hfm i) j⟩
      · rintro ⟨S, hS, hfSub, hfS⟩
        refine ⟨hfSub, ?_⟩
        funext i j
        simp only [matOf, hfS]
        exact (hSlices_valid S hS).2 i j
    · intro S₁ _ S₂ _ hne
      rw [𝒶             , 𝒥                   ]
      intro f h1 h2
      exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
  have hsum_eval : ∑ S ∈ SlicesM, ((SubMatching M U).filter fun f => sliceOf U f = S).card =
      SlicesM.card * ∏ p ∈ UpperPairs r, (m p.1 p.2)! := by
    have hconst : ∀ S ∈ SlicesM,
        ((SubMatching M U).filter fun f => sliceOf U f = S).card =
          ∏ p ∈ UpperPairs r, (m p.1 p.2)! := by
      intro S hS
      obtain ⟨hSv, hSc⟩ := hSlices_valid S hS
      rw [(card_subMatching_and_fiber_of_slice hM hUcl hSv).1]
      exact 𝓪                 rfl fun p _ => congrArg 𝔜             (hSc p.1 p.2)
    rw [𝒩                rfl hconst, 𝒢               , smul_eq_mul]
  rw [hpart, hsum_eval, mul_assoc, ← sq, ← prod_mat_factorial_sq m hmdiag hmsymm]
  rw [𝓘                    , ← 𝓧                      ]
  refine 𝓪                 rfl fun i _ => card_ordPart 𝒝           (PartV U i) (m i) (hmrow i)

/-- Exact uniform marginal of `sliceOf U f i₀ j₀` conditioned on `matOf U f = m`. -/
private lemma slice_uniform_marginal_bad {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    {U : Finset (Vertex r c)} (hUcl : ∀ v ∈ U, M v ∈ U)
    {m : Fin r → Fin r → ℕ} (hm : ValidMat U m)
    (i₀ j₀ : Fin r) (BadT : Finset (Vertex r c) → Prop) :
    ((SubMatching M U).filter fun f => matOf U f = m ∧ BadT (sliceOf U f i₀ j₀)).card *
      (PartV U i₀).card.choose (m i₀ j₀) =
    (((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT).card *
      ((SubMatching M U).filter fun f => matOf U f = m).card := by
  obtain ⟨hmdiag, hmsymm, hmrow⟩ := hm
  let SlicesM : Finset (Fin r → Fin r → Finset (Vertex r c)) :=
    𝓭                fun i : Fin r => OrdPart 𝒝           (PartV U i) (m i)
  have hSlices_valid : ∀ S ∈ SlicesM, ValidSlice U S ∧ ∀ i j, (S i j).card = m i j := by
    intro S hS
    rw [𝒽                   ] at hS
    have hS' := fun i => mem_OrdPart_univ.mp (hS i)
    refine ⟨⟨fun i j => (hS' i).1 j, fun i => 𝓋.mp                   ((hS' i).2.2.2 i ▸ hmdiag i),
      fun i j₁ j₂ hne => (hS' i).2.1 j₁ j₂ hne, fun i => (hS' i).2.2.1,
      fun i j => by rw [(hS' i).2.2.2 j, (hS' j).2.2.2 i, hmsymm i j]⟩,
      fun i j => (hS' i).2.2.2 j⟩
  let W := ∏ p ∈ UpperPairs r, (m p.1 p.2)!
  have hconst_slice : ∀ S ∈ SlicesM,
      ((SubMatching M U).filter fun f => sliceOf U f = S).card = W := by
    intro S hS
    obtain ⟨hSv, hSc⟩ := hSlices_valid S hS
    rw [(card_subMatching_and_fiber_of_slice hM hUcl hSv).1]
    exact 𝓪                 rfl fun p _ => congrArg 𝔜             (hSc p.1 p.2)
  have htotal_mat : ((SubMatching M U).filter fun f => matOf U f = m).card = SlicesM.card * W := by
    have hsum : SlicesM.card * W =
        ∑ S ∈ SlicesM, ((SubMatching M U).filter fun f => sliceOf U f = S).card := by
      rw [𝒩                rfl hconst_slice, 𝒢               , smul_eq_mul]
    rw [hsum, ← 𝒯                  ]
    · congr 1
      ext f
      simp only [𝒦                 , 𝒜                ]
      constructor
      · rintro ⟨hfSub, hfm⟩
        refine ⟨sliceOf U f, ?_, hfSub, rfl⟩
        obtain ⟨hSsub, _, hSdisj, hSunion, _⟩ := sliceOf_valid hM hUcl hfSub
        rw [𝒽                   ]
        intro i
        exact mem_OrdPart_univ.mpr ⟨hSsub i, hSdisj i, hSunion i, fun j => congrFun (congrFun hfm i) j⟩
      · rintro ⟨S, hS, hfSub, hfS⟩
        exact ⟨hfSub, by funext i j; simp only [matOf, hfS]; exact (hSlices_valid S hS).2 i j⟩
    · intro S₁ _ S₂ _ hne
      rw [𝒶             , 𝒥                   ]
      intro f h1 h2
      exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
  have hbad_mat : ((SubMatching M U).filter fun f => matOf U f = m ∧ BadT (sliceOf U f i₀ j₀)).card =
      (SlicesM.filter fun S => BadT (S i₀ j₀)).card * W := by
    have hsum : (SlicesM.filter fun S => BadT (S i₀ j₀)).card * W =
        ∑ S ∈ SlicesM.filter fun S => BadT (S i₀ j₀),
          ((SubMatching M U).filter fun f => sliceOf U f = S).card := by
      rw [𝒩                rfl fun S hS => hconst_slice S (𝒜.mp                 hS).1,
        𝒢               , smul_eq_mul]
    rw [hsum, ← 𝒯                  ]
    · congr 1
      ext f
      simp only [𝒦                 , 𝒜                ]
      constructor
      · rintro ⟨hfSub, hfm, hbad⟩
        refine ⟨sliceOf U f, ⟨?_, hbad⟩, hfSub, rfl⟩
        obtain ⟨hSsub, _, hSdisj, hSunion, _⟩ := sliceOf_valid hM hUcl hfSub
        rw [𝒽                   ]
        intro i
        exact mem_OrdPart_univ.mpr ⟨hSsub i, hSdisj i, hSunion i, fun j => congrFun (congrFun hfm i) j⟩
      · rintro ⟨S, ⟨hS, hbad⟩, hfSub, hfS⟩
        refine ⟨hfSub, ?_, hfS ▸ hbad⟩
        funext i j; simp only [matOf, hfS]; exact (hSlices_valid S hS).2 i j
    · intro S₁ _ S₂ _ hne
      rw [𝒶             , 𝒥                   ]
      intro f h1 h2
      exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
  -- Factor `SlicesM.filter (BadT (S i₀ j₀))` as a `piFinset` where only factor `i₀` is filtered
  have hpi_bad : (SlicesM.filter fun S => BadT (S i₀ j₀)).card =
      ((OrdPart 𝒝           (PartV U i₀) (m i₀)).filter fun P => BadT (P j₀)).card *
        ∏ i ∈ 𝒝.erase           i₀, (OrdPart 𝒝           (PartV U i) (m i)).card := by
    let g : Fin r → Finset (Fin r → Finset (Vertex r c)) := fun i =>
      if i = i₀ then (OrdPart 𝒝           (PartV U i) (m i)).filter fun P => BadT (P j₀)
      else OrdPart 𝒝           (PartV U i) (m i)
    have hEq : SlicesM.filter (fun S => BadT (S i₀ j₀)) = 𝓭                g := by
      ext S
      simp only [SlicesM, g, 𝒜                , 𝒽                   ]
      constructor
      · rintro ⟨hS, hbad⟩ i
        by_cases hi : i = i₀
        · subst hi; simp [hS i, hbad]
        · simp [hi, hS i]
      · intro hS
        refine ⟨fun i => ?_, ?_⟩
        · have hi := hS i
          by_cases h : i = i₀
          · subst h; simp only [↓reduceIte, 𝒜                ] at hi; exact hi.1
          · simpa [h] using hi
        · have hi0 := hS i₀
          simp only [↓reduceIte, 𝒜                ] at hi0
          exact hi0.2
    rw [hEq, 𝓘                    , ← 𝓯                     𝒝           _ (𝒞               i₀)]
    simp only [g, ↓reduceIte]
    congr 1
    refine 𝓪                 rfl fun i hi => by
      have hne : i ≠ i₀ := (𝒤.mp                hi).1
      simp [hne]
  have hord_bad :
      ((OrdPart 𝒝           (PartV U i₀) (m i₀)).filter fun P => BadT (P j₀)).card *
        (PartV U i₀).card.choose (m i₀ j₀) =
      (((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT).card *
        (OrdPart 𝒝           (PartV U i₀) (m i₀)).card := by
    have hpart_bad :
        ((OrdPart 𝒝           (PartV U i₀) (m i₀)).filter fun P => BadT (P j₀)).card =
        ∑ T ∈ ((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT,
          ((OrdPart 𝒝           (PartV U i₀) (m i₀)).filter fun P => P j₀ = T).card := by
      rw [← 𝒯                  ]
      · congr 1
        ext P
        simp only [𝒦                 , 𝒜                , 𝒲                      ]
        constructor
        · rintro ⟨hP, hbad⟩
          obtain ⟨hsub, _, _, hcard⟩ := mem_OrdPart_univ.mp hP
          exact ⟨P j₀, ⟨⟨hsub j₀, hcard j₀⟩, hbad⟩, hP, rfl⟩
        · rintro ⟨T, ⟨_, hbad⟩, hP, hPj⟩
          exact ⟨hP, hPj ▸ hbad⟩
      · intro T₁ _ T₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro P h1 h2
        exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
    rw [hpart_bad, 𝓎             ]
    have hconst : ∀ T ∈ ((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT,
        ((OrdPart 𝒝           (PartV U i₀) (m i₀)).filter fun P => P j₀ = T).card *
          (PartV U i₀).card.choose (m i₀ j₀) =
        (OrdPart 𝒝           (PartV U i₀) (m i₀)).card := fun T hT =>
      ordPart_uniform_marginal 𝒝           (PartV U i₀) (m i₀) (hmrow i₀) (𝒞               j₀)
        (𝒜.mp                 hT).1
    rw [𝒩                rfl hconst, 𝒢               , smul_eq_mul]
  have hpi_full : SlicesM.card =
      (OrdPart 𝒝           (PartV U i₀) (m i₀)).card *
        ∏ i ∈ 𝒝.erase           i₀, (OrdPart 𝒝           (PartV U i) (m i)).card := by
    rw [𝓘                    , ← 𝓯                     𝒝           _ (𝒞               i₀)]
  rw [hbad_mat, htotal_mat, hpi_bad, hpi_full]
  calc
    ((OrdPart 𝒝           (PartV U i₀) (m i₀)).filter fun P => BadT (P j₀)).card *
        (∏ i ∈ 𝒝.erase           i₀, (OrdPart 𝒝           (PartV U i) (m i)).card) * W *
        (PartV U i₀).card.choose (m i₀ j₀)
        = (((OrdPart 𝒝           (PartV U i₀) (m i₀)).filter fun P => BadT (P j₀)).card *
            (PartV U i₀).card.choose (m i₀ j₀)) *
          ((∏ i ∈ 𝒝.erase           i₀, (OrdPart 𝒝           (PartV U i) (m i)).card) * W) := by
          ring
    _ = (((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT).card *
          (OrdPart 𝒝           (PartV U i₀) (m i₀)).card *
          ((∏ i ∈ 𝒝.erase           i₀, (OrdPart 𝒝           (PartV U i) (m i)).card) * W) := by
          rw [hord_bad]
    _ = (((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT).card *
          ((OrdPart 𝒝           (PartV U i₀) (m i₀)).card *
            (∏ i ∈ 𝒝.erase           i₀, (OrdPart 𝒝           (PartV U i) (m i)).card) * W) := by
          ring

/-- Hypergeometric Chebyshev bound lifted to `{f ∈ SubMatching M U | matOf U f = m}`. -/
private lemma subMatching_mat_chebyshev {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    {U : Finset (Vertex r c)} (hUcl : ∀ v ∈ U, M v ∈ U)
    {m : Fin r → Fin r → ℕ} (hm : ValidMat U m)
    (i₀ j₀ : Fin r) (A : Finset (Vertex r c)) (hAsub : A ⊆ PartV U i₀)
    (hv2 : 2 ≤ (PartV U i₀).card) (d : ℕ) :
    ((SubMatching M U).filter fun f => matOf U f = m ∧
      ((d * (PartV U i₀).card : ℕ) : ℤ) <
        |(((PartV U i₀).card * (A ∩ sliceOf U f i₀ j₀).card : ℕ) : ℤ) -
          ((A.card * m i₀ j₀ : ℕ) : ℤ)|).card * d ^ 2 ≤
    (PartV U i₀).card * ((SubMatching M U).filter fun f => matOf U f = m).card := by
  have hmle : m i₀ j₀ ≤ (PartV U i₀).card := by
    rw [← hm.2.2 i₀]
    exact 𝓛                    (fun _ _ => 𝓌           _) (𝒞               j₀)
  have hch_pos : 0 < (PartV U i₀).card.choose (m i₀ j₀) := Nat.choose_pos hmle
  let BadT : Finset (Vertex r c) → Prop := fun T =>
    ((d * (PartV U i₀).card : ℕ) : ℤ) <
      |(((PartV U i₀).card * (A ∩ T).card : ℕ) : ℤ) - ((A.card * m i₀ j₀ : ℕ) : ℤ)|
  have hunif' :
      ((SubMatching M U).filter fun f => matOf U f = m ∧ BadT (sliceOf U f i₀ j₀)).card *
        (PartV U i₀).card.choose (m i₀ j₀) =
      (((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT).card *
        ((SubMatching M U).filter fun f => matOf U f = m).card := by
    convert slice_uniform_marginal_bad hM hUcl hm i₀ j₀ BadT
  have hcheb : (((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT).card * d ^ 2 ≤
      (PartV U i₀).card * (PartV U i₀).card.choose (m i₀ j₀) := by
    convert hypergeometric_chebyshev (PartV U i₀) A hAsub hv2 hmle d
  have hmul : (PartV U i₀).card.choose (m i₀ j₀) *
      (((SubMatching M U).filter fun f => matOf U f = m ∧ BadT (sliceOf U f i₀ j₀)).card * d ^ 2) ≤
      (PartV U i₀).card.choose (m i₀ j₀) *
      ((PartV U i₀).card * ((SubMatching M U).filter fun f => matOf U f = m).card) := by
    calc
      (PartV U i₀).card.choose (m i₀ j₀) *
          (((SubMatching M U).filter fun f => matOf U f = m ∧ BadT (sliceOf U f i₀ j₀)).card * d ^ 2)
          = (((SubMatching M U).filter fun f => matOf U f = m ∧ BadT (sliceOf U f i₀ j₀)).card *
              (PartV U i₀).card.choose (m i₀ j₀)) * d ^ 2 := by ring
      _ = (((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT).card *
            ((SubMatching M U).filter fun f => matOf U f = m).card * d ^ 2 := by rw [hunif']
      _ = ((((PartV U i₀).powersetCard (m i₀ j₀)).filter BadT).card * d ^ 2) *
            ((SubMatching M U).filter fun f => matOf U f = m).card := by ring
      _ ≤ ((PartV U i₀).card * (PartV U i₀).card.choose (m i₀ j₀)) *
            ((SubMatching M U).filter fun f => matOf U f = m).card :=
          𝒠                    _ hcheb
      _ = (PartV U i₀).card.choose (m i₀ j₀) *
            ((PartV U i₀).card * ((SubMatching M U).filter fun f => matOf U f = m).card) := by ring
  exact 𝒱                         hmul hch_pos

/-! ### Part 4.4: Fiber-wise and global good-subset construction (`exists_good_F`) -/

/-- Exact decomposition of `returnCount M f` for `f ∈ SubMatching M U` in terms of `sliceOf U f`. -/
private lemma returnCount_eq_sum_inter {r c : ℕ} {M : Partners r c} (hM : IsMatching M)
    {U : Finset (Vertex r c)} (hUcl : ∀ v ∈ U, M v ∈ U)
    {f : Partners r c} (hf : f ∈ SubMatching M U) :
    returnCount M f = U.card +
      ∑ i : Fin r, ∑ j : Fin r,
        (((PartV U i).filter fun v => (M v).1 = j) ∩ sliceOf U f i j).card := by
  obtain ⟨_, hfU⟩ := (𝒜.mp                 hf).2
  let Ret : Finset (Vertex r c) := 𝒝.filter           fun x => (f (M x)).1 = x.1
  have hRet_eq : returnCount M f = Ret.card := by
    unfold returnCount; congr 1
  have hU_sub : U ⊆ Ret := by
    intro x hx
    refine 𝒜.mpr                 ⟨𝒞               _, ?_⟩
    rw [hfU (M x) (hUcl x hx), hM.1 x]
  have hsplit : (Ret \ U).card + U.card = Ret.card := 𝒪                                  hU_sub
  have hM_notU : ∀ v : Vertex r c, v ∉ U → M v ∉ U := fun v hv hMv =>
    hv (by rw [← hM.1 v]; exact hUcl (M v) hMv)
  have hbij : (Ret \ U).card =
      ((𝒝           \ U).filter fun y => (f y).1 = (M y).1).card := by
    refine 𝒸               (fun x _ => M x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxRet, hxU⟩ := 𝒡.mp                hx
      have hret : (f (M x)).1 = x.1 := (𝒜.mp                 hxRet).2
      refine 𝒜.mpr                 ⟨𝒡.mpr                ⟨𝒞               _, hM_notU x hxU⟩, ?_⟩
      rw [hM.1 x]; exact hret
    · intro x₁ _ x₂ _ h; exact matching_injective hM h
    · intro y hy
      obtain ⟨hyV, hfy⟩ := 𝒜.mp                 hy
      have hyU : y ∉ U := (𝒡.mp                hyV).2
      refine ⟨M y, ?_, hM.1 y⟩
      refine 𝒡.mpr                ⟨𝒜.mpr                 ⟨𝒞               _, ?_⟩, hM_notU y hyU⟩
      rw [hM.1 y]; exact hfy
  have hpart : ((𝒝           \ U).filter fun y => (f y).1 = (M y).1) =
      𝒝.biUnion           fun p : Fin r × Fin r =>
        ((PartV U p.1).filter fun v => (M v).1 = p.2) ∩ sliceOf U f p.1 p.2 := by
    ext y
    simp only [𝒜                , 𝒦                 , 𝒞              , true_and, 𝔎               ,
      PartV, sliceOf]
    constructor
    · rintro ⟨hyV, hfy⟩
      exact ⟨(y.1, (M y).1), ⟨⟨hyV, rfl⟩, rfl⟩, ⟨hyV, rfl⟩, hfy⟩
    · rintro ⟨⟨i, j⟩, ⟨⟨hyV, hyi⟩, hMyj⟩, _, hfyj⟩
      exact ⟨hyV, hfyj.trans hMyj.symm⟩
  have hsum : ((𝒝           \ U).filter fun y => (f y).1 = (M y).1).card =
      ∑ i : Fin r, ∑ j : Fin r,
        (((PartV U i).filter fun v => (M v).1 = j) ∩ sliceOf U f i j).card := by
    rw [hpart, 𝒯                  , 𝔙                    ]
    intro p₁ _ p₂ _ hne
    rw [𝒶             , 𝒥                   ]
    intro v h1 h2
    simp only [𝔎               , 𝒜                , PartV, sliceOf] at h1 h2
    exact hne (Prod.ext (h1.1.1.2.symm.trans h2.1.1.2) (h1.1.2.symm.trans h2.1.2))
  omega

/-- Product-level factorial comparison between a balanced matrix `m_bal` and an unbalanced matrix
`m_unbal` having the same total edge sum over `UpperPairs r`. -/
private lemma prod_factorial_balanced_vs_unbalanced {r : ℕ}
    (m_bal m_unbal : Fin r → Fin r → ℕ)
    (hsum : ∑ p ∈ UpperPairs r, m_bal p.1 p.2 = ∑ p ∈ UpperPairs r, m_unbal p.1 p.2)
    (m₀ B δ : ℕ) (hm₀ : 1 ≤ m₀) (hBm : 2 * B ≤ m₀) (hδm : 2 * δ ≤ m₀)
    (hbal : ∀ p ∈ UpperPairs r, m₀ ≤ m_bal p.1 p.2 + B ∧ m_bal p.1 p.2 ≤ m₀ + B)
    (hdev : ∃ p₀ ∈ UpperPairs r,
      m₀ + 2 * δ ≤ m_unbal p₀.1 p₀.2 ∨ m_unbal p₀.1 p₀.2 + 2 * δ ≤ m₀) :
    (∏ p ∈ UpperPairs r, (m_bal p.1 p.2)!) * (m₀ + δ) ^ δ ≤
      (∏ p ∈ UpperPairs r, (m_unbal p.1 p.2)!) * 2 ^ ((UpperPairs r).card * B) * m₀ ^ δ := by
  set T := (UpperPairs r).card
  set S_tot := ∑ p ∈ UpperPairs r, m_bal p.1 p.2
  have hupper :
      (∏ p ∈ UpperPairs r, (m_bal p.1 p.2)!) * m₀ ^ (T * m₀) ≤
      (m₀ !) ^ T * m₀ ^ S_tot * 2 ^ (T * B) := by
    have hprod := 𝔂                   (fun _ _ => 𝓌           _) fun p hp =>
      factorial_mul_pow_le_bal m₀ (m_bal p.1 p.2) B hBm (hbal p hp).1 (hbal p hp).2
    simp only [𝓧                      , 𝓹                , 𝔔                         ] at hprod
    have heq1 : (m₀ ^ m₀) ^ T = m₀ ^ (T * m₀) := by rw [← 𝔣          , mul_comm]
    have heq2 : (2 ^ B) ^ T = 2 ^ (T * B) := by rw [← 𝔣          , mul_comm]
    simpa [T, S_tot, heq1, heq2] using hprod
  obtain ⟨p₀, hp₀, hp₀_dev⟩ := hdev
  have hlower :
      (m₀ !) ^ T * m₀ ^ S_tot * (m₀ + δ) ^ δ ≤
      (∏ p ∈ UpperPairs r, (m_unbal p.1 p.2)!) * m₀ ^ (T * m₀) * m₀ ^ δ := by
    have hrest := 𝔂                   (fun _ _ => 𝓌           _) fun p (_ : p ∈ (UpperPairs r).erase p₀) =>
      factorial_mul_pow_ge m₀ (m_unbal p.1 p.2)
    have hat := factorial_mul_pow_ge_dev m₀ (m_unbal p₀.1 p₀.2) δ hδm hp₀_dev
    have hcomb := 𝓡              hat hrest
    simp only [𝓧                      , 𝓹                , 𝔔                         ] at hcomb
    have hcard_er : ((UpperPairs r).erase p₀).card + 1 = T := 𝒻                         hp₀
    have hsum_er : m_unbal p₀.1 p₀.2 + ∑ p ∈ (UpperPairs r).erase p₀, m_unbal p.1 p.2 = S_tot := by
      rw [𝒾                    (UpperPairs r) (fun p => m_unbal p.1 p.2) hp₀, ← hsum]
    have hprod_unbal :
        (m_unbal p₀.1 p₀.2)! * ∏ p ∈ (UpperPairs r).erase p₀, (m_unbal p.1 p.2)! =
        ∏ p ∈ UpperPairs r, (m_unbal p.1 p.2)! :=
      𝓯                     (UpperPairs r) (fun p => (m_unbal p.1 p.2)!) hp₀
    have hpow_fac : m₀ ! * (m₀ !) ^ ((UpperPairs r).erase p₀).card = (m₀ !) ^ T := by
      rw [← pow_succ', hcard_er]
    have hpow_sum :
        m₀ ^ m_unbal p₀.1 p₀.2 * m₀ ^ ∑ p ∈ (UpperPairs r).erase p₀, m_unbal p.1 p.2 =
        m₀ ^ S_tot := by
      rw [← 𝓍          , hsum_er]
    have hpow_m0 : m₀ ^ m₀ * (m₀ ^ m₀) ^ ((UpperPairs r).erase p₀).card = m₀ ^ (T * m₀) := by
      rw [← pow_succ', hcard_er, ← 𝔣          , mul_comm]
    calc
      (m₀ !) ^ T * m₀ ^ S_tot * (m₀ + δ) ^ δ
          = (m₀ ! * m₀ ^ m_unbal p₀.1 p₀.2 * (m₀ + δ) ^ δ) *
            ((m₀ !) ^ ((UpperPairs r).erase p₀).card *
              m₀ ^ ∑ p ∈ (UpperPairs r).erase p₀, m_unbal p.1 p.2) := by
            rw [← hpow_fac, ← hpow_sum]; ring
      _ ≤ ((m_unbal p₀.1 p₀.2)! * m₀ ^ m₀ * m₀ ^ δ) *
            ((∏ p ∈ (UpperPairs r).erase p₀, (m_unbal p.1 p.2)!) *
              (m₀ ^ m₀) ^ ((UpperPairs r).erase p₀).card) := hcomb
      _ = ((m_unbal p₀.1 p₀.2)! * ∏ p ∈ (UpperPairs r).erase p₀, (m_unbal p.1 p.2)!) *
            (m₀ ^ m₀ * (m₀ ^ m₀) ^ ((UpperPairs r).erase p₀).card) * m₀ ^ δ := by ring
      _ = (∏ p ∈ UpperPairs r, (m_unbal p.1 p.2)!) * m₀ ^ (T * m₀) * m₀ ^ δ := by
            rw [hprod_unbal, hpow_m0]
  have hpos : 0 < (m₀ !) ^ T * m₀ ^ S_tot * m₀ ^ (T * m₀) :=
    𝓻           (𝓻           (𝓠           (𝓽                 _)) (𝓠           hm₀)) (𝓠           hm₀)
  have hchain :
      ((m₀ !) ^ T * m₀ ^ S_tot * m₀ ^ (T * m₀)) *
        ((∏ p ∈ UpperPairs r, (m_bal p.1 p.2)!) * (m₀ + δ) ^ δ) ≤
      ((m₀ !) ^ T * m₀ ^ S_tot * m₀ ^ (T * m₀)) *
        ((∏ p ∈ UpperPairs r, (m_unbal p.1 p.2)!) * 2 ^ (T * B) * m₀ ^ δ) := by
    calc
      ((m₀ !) ^ T * m₀ ^ S_tot * m₀ ^ (T * m₀)) *
          ((∏ p ∈ UpperPairs r, (m_bal p.1 p.2)!) * (m₀ + δ) ^ δ)
          = ((∏ p ∈ UpperPairs r, (m_bal p.1 p.2)!) * m₀ ^ (T * m₀)) *
            ((m₀ !) ^ T * m₀ ^ S_tot * (m₀ + δ) ^ δ) := by ring
      _ ≤ ((m₀ !) ^ T * m₀ ^ S_tot * 2 ^ (T * B)) *
            ((∏ p ∈ UpperPairs r, (m_unbal p.1 p.2)!) * m₀ ^ (T * m₀) * m₀ ^ δ) :=
            𝓡              hupper hlower
      _ = ((m₀ !) ^ T * m₀ ^ S_tot * m₀ ^ (T * m₀)) *
            ((∏ p ∈ UpperPairs r, (m_unbal p.1 p.2)!) * 2 ^ (T * B) * m₀ ^ δ) := by ring
  exact 𝒱                         hchain hpos

/-- Sum over `UpperPairs r` of any `ValidMat U m` equals half of `∑ i, (PartV U i).card`. -/
private lemma two_mul_sum_upperPairs {r : ℕ} (m : Fin r → Fin r → ℕ)
    (hdiag : ∀ i, m i i = 0) (hsymm : ∀ i j, m i j = m j i) :
    2 * ∑ p ∈ UpperPairs r, m p.1 p.2 = ∑ i : Fin r, ∑ j : Fin r, m i j := by
  have h1 : ∑ i : Fin r, ∑ j : Fin r, m i j = ∑ p : Fin r × Fin r, m p.1 p.2 :=
    (𝔙                     (fun p : Fin r × Fin r => m p.1 p.2)).symm
  rw [h1]
  let Lower := (𝒝           : Finset (Fin r × Fin r)).filter fun p => p.2 < p.1
  let Diag := (𝒝           : Finset (Fin r × Fin r)).filter fun p => p.1 = p.2
  have hpart : (𝒝           : Finset (Fin r × Fin r)) = UpperPairs r ∪ (Lower ∪ Diag) := by
    ext ⟨i, j⟩
    simp only [𝒞              , 𝓜               , UpperPairs, Lower, Diag, 𝒜                ,
      true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint (UpperPairs r) (Lower ∪ Diag) := by
    rw [𝒥                   ]
    intro p hp1 hp2
    simp only [UpperPairs, Lower, Diag, 𝓜               , 𝒜                , 𝒞              ,
      true_and] at hp1 hp2
    rcases hp2 with h | h
    · exact lt_asymm hp1 h
    · exact ne_of_lt hp1 h
  have hd2 : Disjoint Lower Diag := by
    rw [𝒥                   ]
    intro p hp1 hp2
    simp only [Lower, Diag, 𝒜                , 𝒞              , true_and] at hp1 hp2
    exact ne_of_gt hp1 hp2
  have hdiag_sum : ∑ p ∈ Diag, m p.1 p.2 = 0 :=
    𝓖                  fun p hp => by
      have heq : p.1 = p.2 := (𝒜.mp                 hp).2
      rw [heq, hdiag]
  have hlower_sum : ∑ p ∈ Lower, m p.1 p.2 = ∑ p ∈ UpperPairs r, m p.1 p.2 := by
    refine 𝕂              (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Lower, UpperPairs, 𝒜                , 𝒞              , true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h2 h1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [Lower, UpperPairs, 𝒜                , 𝒞              , true_and] at hp ⊢
      exact hp
    · intro p _; exact hsymm p.1 p.2
  rw [hpart, 𝔌                hd1, 𝔌                hd2, hdiag_sum, add_zero, hlower_sum, two_mul]

/-- Fiber-wise good-subset theorem for fixed `r ≥ 3`, `k ≥ 1`, `L ≥ 1`, `D ≥ 1`. -/
private lemma exists_good_F_fiber (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 1 ≤ k)
    (L D : ℕ) (hL : 1 ≤ L) (hD : 1 ≤ D) :
    ∃ C₀ : ℕ, ∀ c : ℕ, C₀ ≤ c → Even (r * c) →
      ∀ M : Partners r c, IsMatching M →
      ∀ U : Finset (Vertex r c), (∀ v ∈ U, M v ∈ U) → U.card = 2 * (k - 1) →
        ∃ F_U : Finset (Partners r c), F_U ⊆ FiberU M U ∧
          (∀ Q ∈ F_U, r * c / (r - 1) - c / L ≤ returnCount M Q ∧
            returnCount M Q ≤ r * c / (r - 1) + c / L + 1) ∧
          D * (FiberU M U \ F_U).card ≤ (FiberU M U).card := by
  let T := (UpperPairs r).card
  let D_mat := 2 * (k - 1)
  let B := (2 * D_mat + 3) * r
  let K₁ := 2 * D * 3 ^ T
  let K_mat := 2 * K₁
  let A := 16 * L * r
  have hA : 1 ≤ A := by
    change 1 ≤ 16 * L * r
    have h1 : 1 ≤ L * r := 𝓻           hL (by omega)
    calc
      1 ≤ 1 * 1 := le_refl 1
      _ ≤ 16 * (L * r) := 𝓡              (by omega) h1
      _ = 16 * L * r := by ring
  obtain ⟨C₁, hC₁⟩ := binomial_beats_poly T B K_mat A hA
  let C_alg := max (max C₁ ((r + 1) * (2 * D_mat + 3) + 2))
    (max ((r - 1) * (2 * B + 16) + 16 * r)
      (max (128 * K_mat * L ^ 2 * r ^ 6 + 8 * L * r ^ 2 + 1)
        (16 * L * (2 * k + r + 4))))
  refine ⟨C_alg, fun c hc heven_rc M hM U hUcl hUcard => ?_⟩
  have hr1_pos : 0 < r - 1 := by omega
  have hc_C1 : C₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc_mat : (r + 1) * (2 * D_mat + 3) + 2 ≤ c :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc_B : (r - 1) * (2 * B + 16) + 16 * r ≤ c :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc_cheb : 128 * K_mat * L ^ 2 * r ^ 6 + 8 * L * r ^ 2 + 1 ≤ c :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hc_dev : 16 * L * (2 * k + r + 4) ≤ c :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  let m₀ := c / (r - 1)
  let δ := c / A
  let d := c / (4 * L * r * r)
  have hm₀_ge : 2 * B + 16 ≤ m₀ := by
    rw [𝓏                     hr1_pos]
    have : (2 * B + 16) * (r - 1) = (r - 1) * (2 * B + 16) := mul_comm _ _
    omega
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hm₀_le : m₀ ≤ c + 1 := le_trans (Nat.div_le_self c (r - 1)) (𝓼           c)
  have hBm : 2 * B ≤ m₀ := by omega
  have hδ_le_m0 : 4 * δ ≤ m₀ := by
    have h1 : 4 * (c / A) * (r - 1) ≤ c := by
      have hmul : 4 * (r - 1) ≤ A := by
        have h16 : 16 * r ≤ 16 * L * r := by
          calc
            16 * r = 16 * 1 * r := by ring
            _ ≤ 16 * L * r := 𝒠                    r (𝒧                   16 hL)
        change 4 * (r - 1) ≤ 16 * L * r
        omega
      calc
        4 * (c / A) * (r - 1) = (4 * (r - 1)) * (c / A) := by ring
        _ ≤ A * (c / A) := 𝒠                    _ hmul
        _ ≤ c := 𝓢              c A
    rw [𝓏                     hr1_pos]
    exact h1
  have hδm : 2 * δ ≤ m₀ := by omega
  have hm₀_minus_2δ : 4 ≤ m₀ - 2 * δ := by omega
  -- Part sizes `PartV U i`
  have hv_bounds : ∀ i : Fin r, c - D_mat ≤ (PartV U i).card ∧ (PartV U i).card ≤ c := by
    intro i
    let FullPart : Finset (Vertex r c) := 𝒝.filter           fun v => v.1 = i
    have hFull : FullPart.card = c := card_part_eq r c i
    have hsub : PartV U i ⊆ FullPart := fun v hv =>
      𝒜.mpr                 ⟨𝒞               _, (𝒜.mp                 hv).2⟩
    have hdiff_sub : FullPart \ PartV U i ⊆ U := by
      intro v hv
      obtain ⟨hvF, hvP⟩ := 𝒡.mp                hv
      have hvi : v.1 = i := (𝒜.mp                 hvF).2
      by_contra hvU
      exact hvP (𝒜.mpr                 ⟨𝒡.mpr                ⟨𝒞               _, hvU⟩, hvi⟩)
    have hdiff_le : (FullPart \ PartV U i).card ≤ D_mat :=
      le_trans (𝒴                   hdiff_sub) (le_of_eq hUcard)
    have hsplit := 𝒪                                  hsub
    omega
  have hv_ge2 : ∀ i : Fin r, 2 ≤ (PartV U i).card := fun i => by
    have h1 := (hv_bounds i).1
    have h2 : D_mat + 2 ≤ c := by
      have h3 : 1 * (2 * D_mat + 3) ≤ (r + 1) * (2 * D_mat + 3) :=
        𝒠                    _ (by omega)
      omega
    omega
  have hsum_v : ∑ i : Fin r, (PartV U i).card = r * c - 2 * (k - 1) := by
    have hpart : (𝒝           \ U : Finset (Vertex r c)) =
        𝒝.biUnion           (PartV U) := by
      ext v; simp [PartV]
    have hcard_u : (𝒝.biUnion           (PartV U)).card = ∑ i : Fin r, (PartV U i).card := by
      refine 𝒯                   fun i₁ _ i₂ _ hne => ?_
      rw [𝒶             , 𝒥                   ]
      intro v h1 h2
      exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
    rw [← hcard_u, ← hpart, 𝓚                           (𝓦                  U), hUcard]
    simp [Vertex]
  have heven_v : Even (∑ i : Fin r, (PartV U i).card) := by
    rw [hsum_v]
    rcases heven_rc with ⟨t, ht⟩
    refine ⟨t - (k - 1), ?_⟩
    have hrc_ge : 2 * (k - 1) ≤ r * c := by
      have h1 : 1 * (2 * D_mat + 3) ≤ (r + 1) * (2 * D_mat + 3) :=
        𝒠                    _ (by omega)
      have h2 : D_mat ≤ c := by omega
      have h3 : 1 * c ≤ r * c := 𝒠                    c (by omega)
      change D_mat ≤ r * c
      omega
    omega
  -- Existence of a balanced valid matrix `m_star`
  obtain ⟨m_star, hms_diag, hms_symm, hms_row, hms_bal⟩ :=
    exists_balanced_mat hr (fun i => (PartV U i).card) c D_mat heven_v
      (fun i => (hv_bounds i).1) (fun i => (hv_bounds i).2) (by omega)
  have hms_valid : ValidMat U m_star := ⟨hms_diag, hms_symm, hms_row⟩
  -- Define balanced matrices and good slices
  let BalancedMat : (Fin r → Fin r → ℕ) → Prop := fun m =>
    ∀ i j : Fin r, i ≠ j → m₀ ≤ m i j + 2 * δ ∧ m i j ≤ m₀ + 2 * δ
  let M_ij (i j : Fin r) : Finset (Vertex r c) := (PartV U i).filter fun v => (M v).1 = j
  let ChebGood (S : Fin r → Fin r → Finset (Vertex r c)) : Prop :=
    ∀ i j : Fin r,
      |(((PartV U i).card * (M_ij i j ∩ S i j).card : ℕ) : ℤ) -
        (((M_ij i j).card * (S i j).card : ℕ) : ℤ)| ≤ ((d * (PartV U i).card : ℕ) : ℤ)
  let GoodSlice (S : Fin r → Fin r → Finset (Vertex r c)) : Prop :=
    BalancedMat (fun i j => (S i j).card) ∧ ChebGood S
  let G_U : Finset (Partners r c) := (SubMatching M U).filter fun f => GoodSlice (sliceOf U f)
  let F_U : Finset (Partners r c) := (FiberU M U).filter fun f => GoodSlice (sliceOf U f)
  -- Step 1: Every `Q ∈ F_U` satisfies the `returnCount` window
  have hF_ret : ∀ Q ∈ F_U,
      r * c / (r - 1) - c / L ≤ returnCount M Q ∧
      returnCount M Q ≤ r * c / (r - 1) + c / L + 1 := by
    intro Q hQ
    obtain ⟨hQFib, hQbal, hQcheb⟩ := 𝒜.mp                 hQ
    have hQSub : Q ∈ SubMatching M U := (𝒜.mp                 hQFib).1
    have hret_sum := returnCount_eq_sum_inter hM hUcl hQSub
    have hrow_dev : ∀ i : Fin r,
        |((∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) - (m₀ : ℤ)| ≤
          ((r * d + 2 * δ : ℕ) : ℤ) := by
      intro i
      set vi := (PartV U i).card
      have hvi_pos : (0 : ℤ) < (vi : ℤ) := by
        have := hv_ge2 i; omega
      have hsum_a : ∑ j : Fin r, (M_ij i j).card = vi := by
        have hpart : PartV U i = 𝒝.biUnion           (M_ij i) := by
          ext v
          simp only [𝒦                 , 𝒞              , true_and, M_ij, 𝒜                ]
          exact ⟨fun hv => ⟨(M v).1, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
        have hcard_u : (𝒝.biUnion           (M_ij i)).card = ∑ j : Fin r, (M_ij i j).card := by
          refine 𝒯                   fun j₁ _ j₂ _ hne => ?_
          rw [𝒶             , 𝒥                   ]
          intro v h1 h2
          exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
        rw [← hcard_u, ← hpart]
      have hsum_a_z : ∑ j : Fin r, ((M_ij i j).card : ℤ) = (vi : ℤ) := by exact_mod_cast hsum_a
      have hterm : ∀ j : Fin r,
          |(((vi * (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
              (((M_ij i j).card * m₀ : ℕ) : ℤ))| ≤
          ((d * vi : ℕ) : ℤ) + (((M_ij i j).card * (2 * δ) : ℕ) : ℤ) := by
        intro j
        have h1 := hQcheb i j
        have h2 : |(((M_ij i j).card * (sliceOf U Q i j).card : ℕ) : ℤ) -
            (((M_ij i j).card * m₀ : ℕ) : ℤ)| ≤ (((M_ij i j).card * (2 * δ) : ℕ) : ℤ) := by
          by_cases hij : i = j
          · subst hij
            have hMii : M_ij i i = ∅ := by
              rw [𝔈                                ]
              intro v hv
              obtain ⟨hvP, hMv⟩ := 𝒜.mp                 hv
              have hv1 : v.1 = i := (𝒜.mp                 hvP).2
              exact hM.2 v (hMv.trans hv1.symm)
            simp [hMii]
          · obtain ⟨hb1, hb2⟩ := hQbal i j hij
            have hb1z : (m₀ : ℤ) ≤ ((sliceOf U Q i j).card : ℤ) + ((2 * δ : ℕ) : ℤ) := by
              exact_mod_cast hb1
            have hb2z : ((sliceOf U Q i j).card : ℤ) ≤ (m₀ : ℤ) + ((2 * δ : ℕ) : ℤ) := by
              exact_mod_cast hb2
            have hdiff : |(((sliceOf U Q i j).card : ℤ) - (m₀ : ℤ))| ≤ ((2 * δ : ℕ) : ℤ) := by
              rw [abs_le]; constructor <;> linarith only [hb1z, hb2z]
            have hfac : (((M_ij i j).card * (sliceOf U Q i j).card : ℕ) : ℤ) -
                (((M_ij i j).card * m₀ : ℕ) : ℤ) =
                ((M_ij i j).card : ℤ) * (((sliceOf U Q i j).card : ℤ) - (m₀ : ℤ)) := by
              push_cast; ring
            rw [hfac, abs_mul, abs_of_nonneg (𝒬               _)]
            have hmul := mul_le_mul_of_nonneg_left hdiff (𝒬               ((M_ij i j).card))
            simpa [𝔱           ] using hmul
        calc
          |(((vi * (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
              (((M_ij i j).card * m₀ : ℕ) : ℤ))|
              = |((((vi * (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
                    (((M_ij i j).card * (sliceOf U Q i j).card : ℕ) : ℤ)) +
                  ((((M_ij i j).card * (sliceOf U Q i j).card : ℕ) : ℤ) -
                    (((M_ij i j).card * m₀ : ℕ) : ℤ)))| := by ring_nf
          _ ≤ |(((vi * (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
                  (((M_ij i j).card * (sliceOf U Q i j).card : ℕ) : ℤ))| +
              |((((M_ij i j).card * (sliceOf U Q i j).card : ℕ) : ℤ) -
                  (((M_ij i j).card * m₀ : ℕ) : ℤ))| := abs_add_le _ _
          _ ≤ ((d * vi : ℕ) : ℤ) + (((M_ij i j).card * (2 * δ) : ℕ) : ℤ) := add_le_add h1 h2
      have hsum_abs :
          |(vi : ℤ) * (((∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) - (m₀ : ℤ))| ≤
          (vi : ℤ) * ((r * d + 2 * δ : ℕ) : ℤ) := by
        have hlhs :
            (vi : ℤ) * (((∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) - (m₀ : ℤ)) =
            ∑ j : Fin r, ((((vi * (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
              (((M_ij i j).card * m₀ : ℕ) : ℤ))) := by
          rw [𝔛                     ]
          push_cast
          rw [← 𝓉             , ← 𝓎             , hsum_a_z]
          ring
        rw [hlhs]
        calc
          |∑ j : Fin r, ((((vi * (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
              (((M_ij i j).card * m₀ : ℕ) : ℤ)))|
              ≤ ∑ j : Fin r, |(((vi * (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
                  (((M_ij i j).card * m₀ : ℕ) : ℤ))| := 𝔕                         _ _
          _ ≤ ∑ j : Fin r, (((d * vi : ℕ) : ℤ) + (((M_ij i j).card * (2 * δ) : ℕ) : ℤ)) :=
              𝒣                 fun j _ => hterm j
          _ = (vi : ℤ) * ((r * d + 2 * δ : ℕ) : ℤ) := by
              rw [𝓗                     , 𝒢               , 𝒼               , 𝓒               ,
                nsmul_eq_mul]
              push_cast
              rw [← 𝓎             , hsum_a_z]
              ring
      rw [abs_mul, abs_of_pos hvi_pos] at hsum_abs
      exact le_of_mul_le_mul_left hsum_abs hvi_pos
    -- Sum `hrow_dev` over all `i : Fin r`
    have htot_abs :
        |((∑ i : Fin r, ∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
          ((r * m₀ : ℕ) : ℤ)| ≤ ((r * (r * d + 2 * δ) : ℕ) : ℤ) := by
      have hlhs :
          ((∑ i : Fin r, ∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) -
            ((r * m₀ : ℕ) : ℤ) =
          ∑ i : Fin r, (((∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) - (m₀ : ℤ)) := by
        rw [𝔛                     , 𝒢               , 𝒼               , 𝓒               ,
          nsmul_eq_mul]
        push_cast; rfl
      rw [hlhs]
      calc
        |∑ i : Fin r, (((∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) - (m₀ : ℤ))|
            ≤ ∑ i : Fin r, |((∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℕ) : ℤ) - (m₀ : ℤ)| :=
            𝔕                         _ _
        _ ≤ ∑ _i : Fin r, ((r * d + 2 * δ : ℕ) : ℤ) := 𝒣                 fun i _ => hrow_dev i
        _ = ((r * (r * d + 2 * δ) : ℕ) : ℤ) := by
            rw [𝒢               , 𝒼               , 𝓒               , nsmul_eq_mul]; push_cast; rfl
    -- Compare `r * m₀` with `r * c / (r - 1)`
    have hrm0_lo : r * m₀ ≤ r * c / (r - 1) := by
      rw [𝓏                     hr1_pos]
      calc
        r * m₀ * (r - 1) = r * ((r - 1) * (c / (r - 1))) := by ring
        _ ≤ r * c := 𝒧                   r (𝓢              c (r - 1))
    have hrm0_hi : r * c / (r - 1) ≤ r * m₀ + r := by
      have hdiv : (r - 1) * m₀ + c % (r - 1) = c := 𝓨               c (r - 1)
      have hmod := 𝓿          c hr1_pos
      have hrc_lt : r * c < (r - 1) * (r * m₀ + r) := by
        have h1 : c < (r - 1) * (m₀ + 1) := by nlinarith only [hdiv, hmod]
        calc
          r * c < r * ((r - 1) * (m₀ + 1)) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
          _ = (r - 1) * (r * m₀ + r) := by ring
      have hdiv2 := 𝓢              (r * c) (r - 1)
      nlinarith only [hrc_lt, hdiv2, hr1_pos]
    -- Bound the error terms by `c / L`
    have hd_bound : 4 * L * (r * r * d) ≤ c := by
      calc
        4 * L * (r * r * d) = (4 * L * r * r) * (c / (4 * L * r * r)) := by ring
        _ ≤ c := 𝓢              c (4 * L * r * r)
    have hδ_bound : 8 * L * (2 * r * δ) ≤ c := by
      calc
        8 * L * (2 * r * δ) = A * (c / A) := by dsimp [A, δ]; ring
        _ ≤ c := 𝓢              c A
    have herr_le : U.card + r + r * (r * d + 2 * δ) ≤ c / L := by
      have h1 : 4 * L * (U.card + r + 1) ≤ c := by
        rw [hUcard]
        have hle : 4 * L * (2 * (k - 1) + r + 1) ≤ 16 * L * (2 * k + r + 4) := by
          have : 2 * (k - 1) + r + 1 ≤ 4 * (2 * k + r + 4) := by omega
          calc
            4 * L * (2 * (k - 1) + r + 1) ≤ 4 * L * (4 * (2 * k + r + 4)) :=
              𝒧                   _ this
            _ = 16 * L * (2 * k + r + 4) := by ring
        exact le_trans hle hc_dev
      have hLmul : L * (U.card + r + r * (r * d + 2 * δ)) ≤ c := by
        have h4 : 4 * (L * (U.card + r + r * (r * d + 2 * δ))) ≤ 4 * c := by
          have hexp : 4 * (L * (U.card + r + r * (r * d + 2 * δ))) =
              4 * L * (U.card + r) + 4 * L * (r * r * d) + 2 * (2 * L * (2 * r * δ)) := by ring
          have h2 : 4 * L * (U.card + r) ≤ c := by
            have : U.card + r ≤ U.card + r + 1 := 𝓼           _
            exact le_trans (𝒧                   _ this) h1
          have h3 : 4 * (L * (2 * r * δ)) ≤ c := by
            have : 4 * (L * (2 * r * δ)) ≤ 8 * L * (2 * r * δ) := by
              have : 4 * (L * (2 * r * δ)) + 4 * (L * (2 * r * δ)) = 8 * L * (2 * r * δ) := by ring
              omega
            exact le_trans this hδ_bound
          nlinarith only [hexp, h2, hd_bound, h3]
        omega
      rw [𝓏                     hL, mul_comm]
      exact hLmul
    rw [abs_le] at htot_abs
    have htot1 : (r * m₀ : ℤ) - (r * (r * d + 2 * δ) : ℤ) ≤
        (∑ i : Fin r, ∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℤ) := by
      push_cast at htot_abs; linarith
    have htot2 : (∑ i : Fin r, ∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℤ) ≤
        (r * m₀ : ℤ) + (r * (r * d + 2 * δ) : ℤ) := by
      push_cast at htot_abs; linarith
    have hret_z : (returnCount M Q : ℤ) = (U.card : ℤ) +
        (∑ i : Fin r, ∑ j : Fin r, (M_ij i j ∩ sliceOf U Q i j).card : ℤ) := by
      exact_mod_cast hret_sum
    have hrm0_lo_z : (r * m₀ : ℤ) ≤ ((r * c / (r - 1) : ℕ) : ℤ) := by exact_mod_cast hrm0_lo
    have hrm0_hi_z : ((r * c / (r - 1) : ℕ) : ℤ) ≤ (r * m₀ : ℤ) + (r : ℤ) := by exact_mod_cast hrm0_hi
    have herr_le_z : (U.card : ℤ) + (r : ℤ) + (r * (r * d + 2 * δ) : ℤ) ≤ ((c / L : ℕ) : ℤ) := by
      exact_mod_cast herr_le
    constructor
    · have h1 : ((r * c / (r - 1) : ℕ) : ℤ) - ((c / L : ℕ) : ℤ) ≤ (returnCount M Q : ℤ) := by
        linarith only [hret_z, htot1, hrm0_hi_z, herr_le_z]
      have h2 : ((r * c / (r - 1) - c / L : ℕ) : ℤ) ≤ (returnCount M Q : ℤ) := by
        by_cases hle : c / L ≤ r * c / (r - 1)
        · rw [𝓬            hle]; exact h1
        · rw [𝔟                     (le_of_not_ge hle)]; exact 𝒬               _
      exact_mod_cast h2
    · have h1 : (returnCount M Q : ℤ) ≤ ((r * c / (r - 1) : ℕ) : ℤ) + ((c / L : ℕ) : ℤ) + 1 := by
        linarith only [hret_z, htot2, hrm0_lo_z, herr_le_z]
      exact_mod_cast h1
  -- Step 2: Unbalanced matrices fraction in `SubMatching M U`
  let AllMats : Finset (Fin r → Fin r → ℕ) := (SubMatching M U).image (matOf U)
  let UnbalMats : Finset (Fin r → Fin r → ℕ) := AllMats.filter fun m => ¬ BalancedMat m
  have hUnbal_card : UnbalMats.card ≤ (c + 1) ^ T := by
    let Box := 𝓭                fun _ : {p : Fin r × Fin r // p ∈ UpperPairs r} => 𝒰            (c + 1)
    have hBox_card : Box.card = (c + 1) ^ T := by
      rw [𝓘                    , 𝓹                , 𝒼               , 𝓮               ]
      simp [T]
    rw [← hBox_card]
    refine 𝔒                            (fun m p => m p.1.1 p.1.2) ?_ ?_
    · intro m hm
      obtain ⟨f, hfSub, rfl⟩ := 𝒹.mp                (𝒜.mp                 hm).1
      rw [𝔬             , 𝒽                   ]
      intro p
      rw [𝓆               ]
      have hle : matOf U f p.1.1 p.1.2 ≤ (PartV U p.1.1).card := 𝒿                     _ _
      have hvc := (hv_bounds p.1.1).2
      exact Nat.lt_succ_of_le (le_trans hle hvc)
    · intro m₁ hm₁ m₂ hm₂ hEq
      obtain ⟨f₁, hf₁, rfl⟩ := 𝒹.mp                (𝒜.mp                 hm₁).1
      obtain ⟨f₂, hf₂, rfl⟩ := 𝒹.mp                (𝒜.mp                 hm₂).1
      have hv1 := matOf_valid hM hUcl hf₁
      have hv2 := matOf_valid hM hUcl hf₂
      funext i j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact congrFun hEq ⟨(i, j), 𝒜.mpr                 ⟨𝒞               _, hlt⟩⟩
      · rw [hv1.1 i, hv2.1 i]
      · rw [hv1.2.1 i j, hv2.2.1 i j]
        exact congrFun hEq ⟨(j, i), 𝒜.mpr                 ⟨𝒞               _, hgt⟩⟩
  have hUnbal_each : ∀ m ∈ UnbalMats,
      ((SubMatching M U).filter fun f => matOf U f = m).card * (m₀ + δ) ^ δ ≤
      (SubMatching M U).card * 2 ^ (T * B) * m₀ ^ δ := by
    intro m hm
    obtain ⟨hmAll, hmNotBal⟩ := 𝒜.mp                 hm
    obtain ⟨f0, hf0, rfl⟩ := 𝒹.mp                hmAll
    have hm_valid : ValidMat U (matOf U f0) := matOf_valid hM hUcl hf0
    have hdev : ∃ p₀ ∈ UpperPairs r,
        m₀ + 2 * δ ≤ matOf U f0 p₀.1 p₀.2 ∨ matOf U f0 p₀.1 p₀.2 + 2 * δ ≤ m₀ := by
      simp only [BalancedMat, not_forall] at hmNotBal
      obtain ⟨i, j, hij, hnot⟩ := hmNotBal
      have hbad : matOf U f0 i j + 2 * δ < m₀ ∨ m₀ + 2 * δ < matOf U f0 i j := by
        rcases not_and_or.mp hnot with h1 | h2
        · exact Or.inl (lt_of_not_ge h1)
        · exact Or.inr (lt_of_not_ge h2)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨(i, j), 𝒜.mpr                 ⟨𝒞               _, hlt⟩, ?_⟩
        rcases hbad with h1 | h2
        · exact Or.inr (le_of_lt h1)
        · exact Or.inl (le_of_lt h2)
      · refine ⟨(j, i), 𝒜.mpr                 ⟨𝒞               _, hgt⟩, ?_⟩
        rw [hm_valid.2.1 j i]
        rcases hbad with h1 | h2
        · exact Or.inr (le_of_lt h1)
        · exact Or.inl (le_of_lt h2)
    have hsum_eq : ∑ p ∈ UpperPairs r, m_star p.1 p.2 =
        ∑ p ∈ UpperPairs r, matOf U f0 p.1 p.2 := by
      have h1 := two_mul_sum_upperPairs m_star hms_diag hms_symm
      have h2 := two_mul_sum_upperPairs (matOf U f0) hm_valid.1 hm_valid.2.1
      have h3 : ∑ i : Fin r, ∑ j : Fin r, m_star i j =
          ∑ i : Fin r, ∑ j : Fin r, matOf U f0 i j := by
        refine 𝒩                rfl fun i _ => by rw [hms_row i, hm_valid.2.2 i]
      omega
    have hprod_cmp := prod_factorial_balanced_vs_unbalanced m_star (matOf U f0) hsum_eq m₀ B δ
      hm₀_pos hBm hδm (fun p hp => hms_bal p.1 p.2 (ne_of_lt (𝒜.mp                 hp).2)) hdev
    have hcnt_m := card_subMatching_of_mat hM hUcl hm_valid
    have hcnt_s := card_subMatching_of_mat hM hUcl hms_valid
    have hcnt_eq :
        ((SubMatching M U).filter fun f => matOf U f = matOf U f0).card *
          (∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)!) =
        ((SubMatching M U).filter fun f => matOf U f = m_star).card *
          (∏ p ∈ UpperPairs r, (m_star p.1 p.2)!) := hcnt_m.trans hcnt_s.symm
    have hprod_pos : 0 < ∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)! :=
      𝔪               fun _ _ => 𝓽                 _
    have hs_le : ((SubMatching M U).filter fun f => matOf U f = m_star).card ≤
        (SubMatching M U).card := 𝒿                     _ _
    have hmul : (∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)!) *
        (((SubMatching M U).filter fun f => matOf U f = matOf U f0).card * (m₀ + δ) ^ δ) ≤
        (∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)!) *
        ((SubMatching M U).card * 2 ^ (T * B) * m₀ ^ δ) := by
      calc
        (∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)!) *
            (((SubMatching M U).filter fun f => matOf U f = matOf U f0).card * (m₀ + δ) ^ δ)
            = (((SubMatching M U).filter fun f => matOf U f = matOf U f0).card *
                (∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)!)) * (m₀ + δ) ^ δ := by ring
        _ = ((SubMatching M U).filter fun f => matOf U f = m_star).card *
              ((∏ p ∈ UpperPairs r, (m_star p.1 p.2)!) * (m₀ + δ) ^ δ) := by
              rw [hcnt_eq]; ring
        _ ≤ ((SubMatching M U).filter fun f => matOf U f = m_star).card *
              ((∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)!) * 2 ^ (T * B) * m₀ ^ δ) :=
              𝒧                   _ hprod_cmp
        _ ≤ (SubMatching M U).card *
              ((∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)!) * 2 ^ (T * B) * m₀ ^ δ) :=
              𝒠                    _ hs_le
        _ = (∏ p ∈ UpperPairs r, (matOf U f0 p.1 p.2)!) *
              ((SubMatching M U).card * 2 ^ (T * B) * m₀ ^ δ) := by ring
    exact 𝒱                         hmul hprod_pos
  have hUnbal_sub :
      K_mat * ((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card ≤
      (SubMatching M U).card := by
    have hpart : ((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card =
        ∑ m ∈ UnbalMats, ((SubMatching M U).filter fun f => matOf U f = m).card := by
      rw [← 𝒯                  ]
      · congr 1
        ext f
        simp only [𝒦                 , 𝒜                , UnbalMats, AllMats, 𝒹               ]
        exact ⟨fun ⟨hf, hnb⟩ => ⟨matOf U f, ⟨⟨f, hf, rfl⟩, hnb⟩, hf, rfl⟩,
          fun ⟨_, ⟨_, hnb⟩, hf, heq⟩ => ⟨hf, heq ▸ hnb⟩⟩
      · intro m₁ _ m₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro f h1 h2
        exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
    have hsum_le :
        ((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card * (m₀ + δ) ^ δ ≤
        (c + 1) ^ T * 2 ^ (T * B) * m₀ ^ δ * (SubMatching M U).card := by
      rw [hpart, 𝓎             ]
      calc
        ∑ m ∈ UnbalMats, ((SubMatching M U).filter fun f => matOf U f = m).card * (m₀ + δ) ^ δ
            ≤ ∑ _m ∈ UnbalMats, (SubMatching M U).card * 2 ^ (T * B) * m₀ ^ δ :=
              𝒣                 fun m hm => hUnbal_each m hm
        _ = UnbalMats.card * ((SubMatching M U).card * 2 ^ (T * B) * m₀ ^ δ) := by
              rw [𝒢               , smul_eq_mul]
        _ ≤ (c + 1) ^ T * ((SubMatching M U).card * 2 ^ (T * B) * m₀ ^ δ) :=
              𝒠                    _ hUnbal_card
        _ = (c + 1) ^ T * 2 ^ (T * B) * m₀ ^ δ * (SubMatching M U).card := by ring
    have hbeat := hC₁ c m₀ δ hc_C1 hm₀_pos hm₀_le (le_refl _)
    have hpos : 0 < (m₀ + δ) ^ δ := 𝓠           (by omega)
    have hmul : (m₀ + δ) ^ δ *
        (K_mat * ((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card) ≤
        (m₀ + δ) ^ δ * (SubMatching M U).card := by
      calc
        (m₀ + δ) ^ δ *
            (K_mat * ((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card)
            = K_mat * (((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card *
                (m₀ + δ) ^ δ) := by ring
        _ ≤ K_mat * ((c + 1) ^ T * 2 ^ (T * B) * m₀ ^ δ * (SubMatching M U).card) :=
            𝒧                   _ hsum_le
        _ = (K_mat * (c + 1) ^ T * 2 ^ (T * B) * m₀ ^ δ) * (SubMatching M U).card := by ring
        _ ≤ (m₀ + δ) ^ δ * (SubMatching M U).card := 𝒠                    _ hbeat
    exact 𝒱                         hmul hpos
  -- Step 3: Chebyshev-bad fraction in `SubMatching M U`
  have hCheb_sub :
      K_mat * ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card ≤
      (SubMatching M U).card := by
    have hpart_mat :
        ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card =
        ∑ m ∈ AllMats, ((SubMatching M U).filter fun f => matOf U f = m ∧ ¬ ChebGood (sliceOf U f)).card := by
      rw [← 𝒯                  ]
      · congr 1
        ext f
        simp only [𝒦                 , 𝒜                , AllMats, 𝒹               ]
        exact ⟨fun ⟨hf, hnb⟩ => ⟨matOf U f, ⟨f, hf, rfl⟩, hf, rfl, hnb⟩,
          fun ⟨_, _, hf, _, hnb⟩ => ⟨hf, hnb⟩⟩
      · intro m₁ _ m₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro f h1 h2
        exact hne ((𝒜.mp                 h1).2.1.symm.trans (𝒜.mp                 h2).2.1)
    have hper_mat : ∀ m ∈ AllMats,
        ((SubMatching M U).filter fun f => matOf U f = m ∧ ¬ ChebGood (sliceOf U f)).card * d ^ 2 ≤
        r * r * c * ((SubMatching M U).filter fun f => matOf U f = m).card := by
      intro m hm
      obtain ⟨f0, hf0, rfl⟩ := 𝒹.mp                hm
      have hm_valid := matOf_valid hM hUcl hf0
      have hcov : ((SubMatching M U).filter fun f => matOf U f = matOf U f0 ∧ ¬ ChebGood (sliceOf U f)) ⊆
          𝒝.biUnion           fun p : Fin r × Fin r =>
            (SubMatching M U).filter fun f => matOf U f = matOf U f0 ∧
              ((d * (PartV U p.1).card : ℕ) : ℤ) <
                |(((PartV U p.1).card * (M_ij p.1 p.2 ∩ sliceOf U f p.1 p.2).card : ℕ) : ℤ) -
                  (((M_ij p.1 p.2).card * matOf U f0 p.1 p.2 : ℕ) : ℤ)| := by
        intro f hf
        obtain ⟨hfSub, hfm, hnc⟩ := 𝒜.mp                 hf
        simp only [ChebGood, not_forall, not_le] at hnc
        obtain ⟨i, j, hij⟩ := hnc
        refine 𝒦.mpr                  ⟨(i, j), 𝒞               _,
          𝒜.mpr                 ⟨hfSub, hfm, ?_⟩⟩
        have hmat_ij : (sliceOf U f i j).card = matOf U f0 i j := congrFun (congrFun hfm i) j
        simpa only [hmat_ij] using hij
      calc
        ((SubMatching M U).filter fun f => matOf U f = matOf U f0 ∧ ¬ ChebGood (sliceOf U f)).card * d ^ 2
            ≤ (∑ p : Fin r × Fin r,
                ((SubMatching M U).filter fun f => matOf U f = matOf U f0 ∧
                  ((d * (PartV U p.1).card : ℕ) : ℤ) <
                    |(((PartV U p.1).card * (M_ij p.1 p.2 ∩ sliceOf U f p.1 p.2).card : ℕ) : ℤ) -
                      (((M_ij p.1 p.2).card * matOf U f0 p.1 p.2 : ℕ) : ℤ)|).card) * d ^ 2 :=
              𝒠                    _ (le_trans (𝒴                   hcov) 𝕒                     )
        _ = ∑ p : Fin r × Fin r,
              ((SubMatching M U).filter fun f => matOf U f = matOf U f0 ∧
                ((d * (PartV U p.1).card : ℕ) : ℤ) <
                  |(((PartV U p.1).card * (M_ij p.1 p.2 ∩ sliceOf U f p.1 p.2).card : ℕ) : ℤ) -
                    (((M_ij p.1 p.2).card * matOf U f0 p.1 p.2 : ℕ) : ℤ)|).card * d ^ 2 :=
              𝓎              _ _ _
        _ ≤ ∑ _p : Fin r × Fin r, c * ((SubMatching M U).filter fun f => matOf U f = matOf U f0).card := by
              refine 𝒣                 fun p _ => ?_
              have hch := subMatching_mat_chebyshev hM hUcl hm_valid p.1 p.2 (M_ij p.1 p.2)
                (𝒺                    _ _) (hv_ge2 p.1) d
              exact le_trans hch (𝒠                    _ (hv_bounds p.1).2)
        _ = r * r * c * ((SubMatching M U).filter fun f => matOf U f = matOf U f0).card := by
              rw [𝒢               , 𝒼               , 𝔹                , 𝓒               ,
                smul_eq_mul]; ring
    have hsum_all : ∑ m ∈ AllMats, ((SubMatching M U).filter fun f => matOf U f = m).card =
        (SubMatching M U).card := by
      rw [← 𝒯                  ]
      · congr 1
        ext f
        simp only [𝒦                 , 𝒜                , AllMats, 𝒹               ]
        exact ⟨fun ⟨_, _, hf, _⟩ => hf, fun hf => ⟨matOf U f, ⟨f, hf, rfl⟩, hf, rfl⟩⟩
      · intro m₁ _ m₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro f h1 h2
        exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
    have hcheb_tot :
        ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card * d ^ 2 ≤
        r * r * c * (SubMatching M U).card := by
      rw [hpart_mat, 𝓎             ]
      calc
        ∑ m ∈ AllMats, ((SubMatching M U).filter fun f => matOf U f = m ∧ ¬ ChebGood (sliceOf U f)).card * d ^ 2
            ≤ ∑ m ∈ AllMats, r * r * c * ((SubMatching M U).filter fun f => matOf U f = m).card :=
              𝒣                 fun m hm => hper_mat m hm
        _ = r * r * c * ∑ m ∈ AllMats, ((SubMatching M U).filter fun f => matOf U f = m).card :=
              (𝓉              _ _ _).symm
        _ = r * r * c * (SubMatching M U).card := by rw [hsum_all]
    have hd_sq : K_mat * r * r * c ≤ d ^ 2 := by
      have hdiv : (4 * L * r * r) * d + c % (4 * L * r * r) = c := 𝓨               c (4 * L * r * r)
      have hmod := 𝓿          c (show 0 < 4 * L * r * r by positivity)
      have h8d : c ≤ 8 * L * r * r * d := by
        have hge : 8 * L * r * r ≤ c := by
          have : 8 * L * r * r = 8 * L * r ^ 2 := by ring
          linarith only [this, hc_cheb, 𝓌           (128 * K_mat * L ^ 2 * r ^ 6)]
        nlinarith only [hdiv, hmod, hge]
      have hsq : c ^ 2 ≤ (8 * L * r * r) ^ 2 * d ^ 2 := by
        calc
          c ^ 2 ≤ (8 * L * r * r * d) ^ 2 := 𝒷                   h8d 2
          _ = (8 * L * r * r) ^ 2 * d ^ 2 := 𝓲           _ _ 2
      have hmul : (8 * L * r * r) ^ 2 * (K_mat * r * r * c) ≤ (8 * L * r * r) ^ 2 * d ^ 2 := by
        have h1 : (8 * L * r * r) ^ 2 * (K_mat * r * r) ≤ c := by
          have heq : (8 * L * r * r) ^ 2 * (K_mat * r * r) = 64 * (K_mat * L ^ 2 * r ^ 6) := by ring
          have heq2 : 128 * K_mat * L ^ 2 * r ^ 6 = 128 * (K_mat * L ^ 2 * r ^ 6) := by ring
          linarith only [heq, heq2, hc_cheb, 𝓌           (K_mat * L ^ 2 * r ^ 6),
            𝓌           (8 * L * r ^ 2)]
        calc
          (8 * L * r * r) ^ 2 * (K_mat * r * r * c)
              = ((8 * L * r * r) ^ 2 * (K_mat * r * r)) * c := by ring
          _ ≤ c * c := 𝒠                    c h1
          _ = c ^ 2 := (sq c).symm
          _ ≤ (8 * L * r * r) ^ 2 * d ^ 2 := hsq
      exact 𝒱                         hmul (by positivity)
    have hd_pos : 0 < d ^ 2 := by
      have h1 : 0 < K_mat := by
        have : 0 < 3 ^ T := 𝓠           (by omega)
        change 0 < 2 * (2 * D * 3 ^ T)
        positivity
      have h2 : 0 < r := by omega
      have h3 : 0 < c := by omega
      have : 0 < K_mat * r * r * c := by positivity
      omega
    have hmul : d ^ 2 * (K_mat * ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card) ≤
        d ^ 2 * (SubMatching M U).card := by
      calc
        d ^ 2 * (K_mat * ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card)
            = K_mat * (((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card * d ^ 2) := by ring
        _ ≤ K_mat * (r * r * c * (SubMatching M U).card) := 𝒧                   _ hcheb_tot
        _ = (K_mat * r * r * c) * (SubMatching M U).card := by ring
        _ ≤ d ^ 2 * (SubMatching M U).card := 𝒠                    _ hd_sq
    exact 𝒱                         hmul hd_pos
  -- Step 4: Combine bad sets in `SubMatching M U` and transfer to `FiberU M U` via derangements
  have hbad_sub : K₁ * (SubMatching M U \ G_U).card ≤ (SubMatching M U).card := by
    have hcov : SubMatching M U \ G_U ⊆
        ((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)) ∪
        ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)) := by
      intro f hf
      obtain ⟨hfSub, hfG⟩ := 𝒡.mp                hf
      simp only [G_U, 𝒜                , hfSub, true_and, GoodSlice] at hfG
      by_cases hb : BalancedMat (matOf U f)
      · exact 𝒭                      _ (𝒜.mpr                 ⟨hfSub, fun hc => hfG ⟨hb, hc⟩⟩)
      · exact 𝒨                     _ (𝒜.mpr                 ⟨hfSub, hb⟩)
    have hcard_le : (SubMatching M U \ G_U).card ≤
        ((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card +
        ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card :=
      le_trans (𝒴                   hcov) (𝒳                    _ _)
    have h2 : K_mat * (SubMatching M U \ G_U).card ≤ 2 * (SubMatching M U).card := by
      calc
        K_mat * (SubMatching M U \ G_U).card
            ≤ K_mat * (((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card +
                ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card) :=
              𝒧                   _ hcard_le
        _ = K_mat * ((SubMatching M U).filter fun f => ¬ BalancedMat (matOf U f)).card +
            K_mat * ((SubMatching M U).filter fun f => ¬ ChebGood (sliceOf U f)).card :=
              Nat.mul_add _ _ _
        _ ≤ (SubMatching M U).card + (SubMatching M U).card := 𝓔              hUnbal_sub hCheb_sub
        _ = 2 * (SubMatching M U).card := (two_mul _).symm
    have h2' : 2 * (K₁ * (SubMatching M U \ G_U).card) ≤ 2 * (SubMatching M U).card := by
      simpa only [K_mat, mul_assoc] using h2
    exact 𝒱                         h2' (by omega)
  have hGU_bound : D * 3 ^ T * (SubMatching M U \ G_U).card ≤ G_U.card := by
    have hsplit : (SubMatching M U \ G_U).card + G_U.card = (SubMatching M U).card :=
      𝒪                                  (𝒺                    _ _)
    have h3T_ge1 : 1 ≤ 3 ^ T := Nat.one_le_pow _ _ (by omega)
    have hK1_ge2 : 2 ≤ K₁ := by
      have h1 : 1 ≤ D * 3 ^ T := 𝓻           hD h3T_ge1
      change 2 ≤ 2 * D * 3 ^ T
      nlinarith only [h1]
    have hSub_le_2G : (SubMatching M U).card ≤ 2 * G_U.card := by
      have h2b : 2 * (SubMatching M U \ G_U).card ≤ (SubMatching M U).card :=
        le_trans (𝒠                    _ hK1_ge2) hbad_sub
      omega
    have h2 : 2 * (D * 3 ^ T * (SubMatching M U \ G_U).card) ≤ 2 * G_U.card := by
      calc
        2 * (D * 3 ^ T * (SubMatching M U \ G_U).card)
            = K₁ * (SubMatching M U \ G_U).card := by dsimp [K₁]; ring
        _ ≤ (SubMatching M U).card := hbad_sub
        _ ≤ 2 * G_U.card := hSub_le_2G
    omega
  -- Derangement transfer on every good slice `S ∈ G_U.image (sliceOf U)`
  have hG_le_3T_F : G_U.card ≤ 3 ^ T * F_U.card := by
    let GoodSlices := G_U.image (sliceOf U)
    have hG_part : G_U.card =
        ∑ S ∈ GoodSlices, ((SubMatching M U).filter fun f => sliceOf U f = S).card := by
      rw [← 𝒯                  ]
      · congr 1
        ext f
        simp only [𝒦                 , 𝒜                , GoodSlices, 𝒹               , G_U]
        exact ⟨fun ⟨hfSub, hgood⟩ => ⟨sliceOf U f, ⟨f, ⟨hfSub, hgood⟩, rfl⟩, hfSub, rfl⟩,
          fun ⟨_, ⟨f', ⟨_, hgood⟩, hfS'⟩, hfSub, hfS⟩ => ⟨hfSub, by rw [hfS, ← hfS']; exact hgood⟩⟩
      · intro S₁ _ S₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro f h1 h2
        exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
    have hF_part : F_U.card =
        ∑ S ∈ GoodSlices, ((FiberU M U).filter fun f => sliceOf U f = S).card := by
      rw [← 𝒯                  ]
      · congr 1
        ext f
        simp only [𝒦                 , 𝒜                , GoodSlices, 𝒹               , F_U, G_U]
        constructor
        · rintro ⟨hfFib, hgood⟩
          have hfSub : f ∈ SubMatching M U := (𝒜.mp                 hfFib).1
          exact ⟨sliceOf U f, ⟨f, ⟨hfSub, hgood⟩, rfl⟩, hfFib, rfl⟩
        · rintro ⟨_, ⟨f', ⟨_, hgood⟩, hfS'⟩, hfFib, hfS⟩
          exact ⟨hfFib, by rw [hfS, ← hfS']; exact hgood⟩
      · intro S₁ _ S₂ _ hne
        rw [𝒶             , 𝒥                   ]
        intro f h1 h2
        exact hne ((𝒜.mp                 h1).2.symm.trans (𝒜.mp                 h2).2)
    rw [hG_part, hF_part, 𝓉             ]
    refine 𝒣                 fun S hS => ?_
    obtain ⟨f0, hf0, rfl⟩ := 𝒹.mp                hS
    obtain ⟨hf0Sub, hf0Bal, _⟩ := 𝒜.mp                 hf0
    have hSv : ValidSlice U (sliceOf U f0) := sliceOf_valid hM hUcl hf0Sub
    obtain ⟨hcntSub, hcntFib⟩ := card_subMatching_and_fiber_of_slice hM hUcl hSv
    rw [hcntSub, hcntFib]
    have h3T : 3 ^ T = ∏ _p ∈ UpperPairs r, 3 := by rw [𝓹                ]
    rw [h3T, ← 𝓧                      ]
    refine 𝔂                   (fun _ _ => 𝓌           _) fun p hp => ?_
    have hp_ne : p.1 ≠ p.2 := ne_of_lt (𝒜.mp                 hp).2
    have hge4 : 4 ≤ (sliceOf U f0 p.1 p.2).card := by
      have h1 := (hf0Bal p.1 p.2 hp_ne).1
      have h2 : 4 + 2 * δ ≤ m₀ := by
        have hsub : m₀ - 2 * δ + 2 * δ = m₀ := 𝔊                  hδm
        linarith only [hm₀_minus_2δ, hsub]
      linarith only [h1, h2]
    have hder1 : ((sliceOf U f0 p.1 p.2).card)! ≤ 3 * numDerangements (sliceOf U f0 p.1 p.2).card := by
      have := three_mul_numDerangements_ge _ hge4; omega
    have hder2 := card_equiv_avoid_inj_ge_derangements (sliceOf U f0 p.1 p.2) (sliceOf U f0 p.2 p.1)
      (hSv.2.2.2.2 p.1 p.2) M (matching_injective hM)
    exact le_trans hder1 (𝒧                   3 hder2)
  -- Final 3-line transfer to `FiberU M U`
  have hFib_bad_sub : FiberU M U \ F_U ⊆ SubMatching M U \ G_U := by
    intro f hf
    obtain ⟨hfFib, hfF⟩ := 𝒡.mp                hf
    have hfSub : f ∈ SubMatching M U := (𝒜.mp                 hfFib).1
    refine 𝒡.mpr                ⟨hfSub, fun hfG => hfF ?_⟩
    exact 𝒜.mpr                 ⟨hfFib, (𝒜.mp                 hfG).2⟩
  have hFib_mul : 3 ^ T * (D * (FiberU M U \ F_U).card) ≤ 3 ^ T * (FiberU M U).card := by
    calc
      3 ^ T * (D * (FiberU M U \ F_U).card)
          = D * 3 ^ T * (FiberU M U \ F_U).card := by ring
      _ ≤ D * 3 ^ T * (SubMatching M U \ G_U).card :=
          𝒧                   _ (𝒴                   hFib_bad_sub)
      _ ≤ G_U.card := hGU_bound
      _ ≤ 3 ^ T * F_U.card := hG_le_3T_F
      _ ≤ 3 ^ T * (FiberU M U).card := 𝒧                   _ (𝒿                     _ _)
  exact ⟨F_U, 𝒺                    _ _, hF_ret,
    𝒱                         hFib_mul (𝓠           (by omega))⟩

/-- Global good-subset existence in `NK M (k - 1)` for fixed `r ≥ 3`, `k ≥ 1`, `L ≥ 1`, `D ≥ 1`. -/
private lemma exists_good_F (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 1 ≤ k)
    (L D : ℕ) (hL : 1 ≤ L) (hD : 1 ≤ D) :
    ∃ C₀ : ℕ, ∀ c : ℕ, C₀ ≤ c → Even (r * c) →
      ∀ M : Partners r c, IsMatching M →
        ∃ F : Finset (Partners r c), F ⊆ NK M (k - 1) ∧
          (∀ Q ∈ F, r * c / (r - 1) - c / L ≤ returnCount M Q ∧
            returnCount M Q ≤ r * c / (r - 1) + c / L + 1) ∧
          D * (NK M (k - 1) \ F).card ≤ (NK M (k - 1)).card := by
  obtain ⟨C₀, hC₀⟩ := exists_good_F_fiber r hr k hk L D hL hD
  refine ⟨C₀, fun c hc heven_rc M hM => ?_⟩
  let agreeSet : Partners r c → Finset (Vertex r c) := fun Q =>
    𝒝.filter           fun v => Q v = M v
  let ValidU : Finset (Finset (Vertex r c)) := (NK M (k - 1)).image agreeSet
  have hValidU_props : ∀ U ∈ ValidU, (∀ v ∈ U, M v ∈ U) ∧ U.card = 2 * (k - 1) := by
    intro U hU
    obtain ⟨Q, hQ, rfl⟩ := 𝒹.mp                hU
    obtain ⟨hQM, hQag⟩ := mem_NK.mp hQ
    refine ⟨fun v hv => ?_, hQag⟩
    have hvEq : Q v = M v := (𝒜.mp                 hv).2
    refine 𝒜.mpr                 ⟨𝒞               _, ?_⟩
    rw [← hvEq, hQM.1 v, hvEq, hM.1 v]
  have hFiber_sub : ∀ U ∈ ValidU, FiberU M U ⊆ NK M (k - 1) := by
    intro U hU Q hQ
    obtain ⟨hQSub, hQavoid⟩ := 𝒜.mp                 hQ
    obtain ⟨hQM, hQU⟩ := (𝒜.mp                 hQSub).2
    have hEq : agreeSet Q = U := by
      ext v
      simp only [agreeSet, 𝒜                , 𝒞              , true_and]
      exact ⟨fun h => by by_contra hvU; exact hQavoid v hvU h, fun hvU => hQU v hvU⟩
    exact mem_NK.mpr ⟨hQM, by change (agreeSet Q).card = 2 * (k - 1); rw [hEq]; exact (hValidU_props U hU).2⟩
  have hNK_part : NK M (k - 1) = ValidU.biUnion (FiberU M) := by
    ext Q
    simp only [𝒦                 ]
    constructor
    · intro hQ
      refine ⟨agreeSet Q, 𝔖                       agreeSet hQ, ?_⟩
      obtain ⟨hQM, _⟩ := mem_NK.mp hQ
      refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒞               _, hQM, fun v hv =>
        (𝒜.mp                 hv).2⟩, fun v hv => by
        simpa [agreeSet] using hv⟩
    · rintro ⟨U, hU, hQ⟩
      exact hFiber_sub U hU hQ
  have hFiber_disj : 𝓣                    (ValidU : Set (Finset (Vertex r c))) (FiberU M) := by
    intro U₁ _ U₂ _ hne
    rw [𝒶             , 𝒥                   ]
    intro Q h1 h2
    have heq1 : agreeSet Q = U₁ := by
      obtain ⟨hSub, havoid⟩ := 𝒜.mp                 h1
      ext v
      simp only [agreeSet, 𝒜                , 𝒞              , true_and]
      exact ⟨fun h => by by_contra hv; exact havoid v hv h, fun hv => (𝒜.mp                 hSub).2.2 v hv⟩
    have heq2 : agreeSet Q = U₂ := by
      obtain ⟨hSub, havoid⟩ := 𝒜.mp                 h2
      ext v
      simp only [agreeSet, 𝒜                , 𝒞              , true_and]
      exact ⟨fun h => by by_contra hv; exact havoid v hv h, fun hv => (𝒜.mp                 hSub).2.2 v hv⟩
    exact hne (heq1.symm.trans heq2)
  -- Pick `F_U` for each `U ∈ ValidU`
  let F_choice : Finset (Vertex r c) → Finset (Partners r c) := fun U =>
    if hU : U ∈ ValidU then
      (hC₀ c hc heven_rc M hM U (hValidU_props U hU).1 (hValidU_props U hU).2).choose
    else ∅
  have hF_spec : ∀ U ∈ ValidU,
      F_choice U ⊆ FiberU M U ∧
      (∀ Q ∈ F_choice U, r * c / (r - 1) - c / L ≤ returnCount M Q ∧
        returnCount M Q ≤ r * c / (r - 1) + c / L + 1) ∧
      D * (FiberU M U \ F_choice U).card ≤ (FiberU M U).card := by
    intro U hU
    simpa [F_choice, hU] using
      (hC₀ c hc heven_rc M hM U (hValidU_props U hU).1 (hValidU_props U hU).2).choose_spec
  let F := ValidU.biUnion F_choice
  refine ⟨F, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨U, hU, hQF⟩ := 𝒦.mp                  hQ
    exact hFiber_sub U hU ((hF_spec U hU).1 hQF)
  · intro Q hQ
    obtain ⟨U, hU, hQF⟩ := 𝒦.mp                  hQ
    exact (hF_spec U hU).2.1 Q hQF
  · have hsdiff_eq : NK M (k - 1) \ F = ValidU.biUnion fun U => FiberU M U \ F_choice U := by
      ext Q
      simp only [𝒡               , 𝒦                 , F]
      constructor
      · rintro ⟨hQ, hnotF⟩
        rw [hNK_part] at hQ
        obtain ⟨U, hU, hQFib⟩ := 𝒦.mp                  hQ
        exact ⟨U, hU, hQFib, fun hQF => hnotF ⟨U, hU, hQF⟩⟩
      · rintro ⟨U, hU, hQFib, hnotFU⟩
        refine ⟨hFiber_sub U hU hQFib, ?_⟩
        rintro ⟨U', hU', hQFU'⟩
        have hQFib' : Q ∈ FiberU M U' := (hF_spec U' hU').1 hQFU'
        have hUU' : U = U' := by
          by_contra hne
          exact 𝒥.mp                    (hFiber_disj hU hU' hne) hQFib hQFib'
        subst hUU'
        exact hnotFU hQFU'
    have hsdiff_disj : 𝓣                    (ValidU : Set (Finset (Vertex r c)))
        (fun U => FiberU M U \ F_choice U) := by
      intro U₁ hU₁ U₂ hU₂ hne
      exact (hFiber_disj hU₁ hU₂ hne).mono 𝓳                   𝓳                  
    rw [hsdiff_eq, 𝒯                   hsdiff_disj, 𝓉             ]
    conv_rhs => rw [hNK_part, 𝒯                   hFiber_disj]
    exact 𝒣                 fun U hU => (hF_spec U hU).2.2

end BalancedMatchings

/-! ## Section 5: Ratio-to-asymptotic pinch and regime assembly -/

section PinchFromRatios

open scoped Nat

/-- Elementary Bernoulli lower bound: `1 - n * x ≤ (1 - x) ^ n` for `0 ≤ x ≤ 1`. -/
private lemma one_sub_mul_le_pow_aux :
    ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 → 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0, _, _, _ => by simp
  | n + 1, x, hx0, hx1 => by
    have ih := one_sub_mul_le_pow_aux n hx0 hx1
    have h0 : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h0
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (𝒬               n) (sq_nonneg x)
    push_cast
    rw [pow_succ]
    nlinarith

/-- Elementary upper bound: `(1 + x) ^ n ≤ 1 + 2 * n * x` for `0 ≤ x` with `n * x ≤ 1 / 2`. -/
private lemma pow_one_add_le_aux :
    ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → (n : ℝ) * x ≤ 1 / 2 → (1 + x) ^ n ≤ 1 + 2 * (n : ℝ) * x
  | 0, _, _, _ => by simp
  | n + 1, x, hx0, hnx => by
    have hnx' : (n : ℝ) * x ≤ 1 / 2 := by
      push_cast at hnx; nlinarith
    have ih := pow_one_add_le_aux n hx0 hnx'
    have h0 : 0 ≤ 1 + x := by linarith
    have hmul : (1 + x) ^ n * (1 + x) ≤ (1 + 2 * (n : ℝ) * x) * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h0
    push_cast
    rw [pow_succ]
    nlinarith

/-- Core pinch: if `|NK M k| / |NK M (k - 1)|` stays within `(1 ± η) * (α / k)` for `1 ≤ k ≤ K`,
where `K` and `η` are chosen from `ε > 0`, then `|avoidance M / predicted r - 1| ≤ ε`. -/
private lemma pinch_from_ratios {r c n : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) (hrc : r * c = 2 * n)
    {M : Partners r c} (hM : IsMatching M)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK1 : 1 ≤ K)
    (hK_inv : 1 / ((K + 1 : ℕ) : ℝ) ≤ min (ε / 40) (1 / 10))
    (hRat : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      let α : ℝ := (r : ℝ) / (2 * (r : ℝ) - 2)
      let η : ℝ := min (ε / 40) (1 / 10) / (2 * (K : ℝ))
      (1 - η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ) ≤ ((NK M k).card : ℝ) ∧
      ((NK M k).card : ℝ) ≤ (1 + η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) :
    |avoidance M / predicted r - 1| ≤ ε := by
  set u : ℝ := min (ε / 40) (1 / 10)
  set α : ℝ := (r : ℝ) / (2 * (r : ℝ) - 2)
  set η : ℝ := u / (2 * (K : ℝ))
  have hu_pos : 0 < u := lt_min (by linarith) (by norm_num)
  have hu_le_eps : u ≤ ε / 40 := min_le_left _ _
  have hu_le_tenth : u ≤ 1 / 10 := min_le_right _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_pos : 0 < α := by
    dsimp [α]; exact div_pos (by linarith) (by linarith)
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by linarith)]; linarith
  have hη_pos : 0 < η := div_pos hu_pos (by linarith)
  have hKη : (K : ℝ) * η = u / 2 := by
    dsimp [η]; field_simp
  have hη_le1 : η ≤ 1 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    nlinarith
  -- Step 1: Inductively bound `|NK M k|` in terms of `|NK M 0|` for `0 ≤ k ≤ K`
  have hNK_bounds : ∀ k : ℕ, k ≤ K →
      (1 - η) ^ k * (α ^ k / ((k ! : ℕ) : ℝ)) * ((NK M 0).card : ℝ) ≤ ((NK M k).card : ℝ) ∧
      ((NK M k).card : ℝ) ≤ (1 + η) ^ k * (α ^ k / ((k ! : ℕ) : ℝ)) * ((NK M 0).card : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨hlo_prev, hhi_prev⟩ := ih (by omega)
      obtain ⟨hlo_step, hhi_step⟩ := hRat (k + 1) (by omega) hk
      have hfac_eq : (((k + 1)! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k ! : ℕ) : ℝ) := by
        rw [𝔋                 ]; push_cast; rfl
      have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1m_nonneg : 0 ≤ 1 - η := by linarith
      have h1p_nonneg : 0 ≤ 1 + η := by linarith
      have hcoef_nonneg : 0 ≤ (1 - η) * (α / ((k + 1 : ℕ) : ℝ)) :=
        mul_nonneg h1m_nonneg (div_nonneg (le_of_lt hα_pos) (le_of_lt hkp))
      have hcoefp_nonneg : 0 ≤ (1 + η) * (α / ((k + 1 : ℕ) : ℝ)) :=
        mul_nonneg h1p_nonneg (div_nonneg (le_of_lt hα_pos) (le_of_lt hkp))
      simp only [Nat.add_sub_cancel] at hlo_step hhi_step
      constructor
      · calc
          (1 - η) ^ (k + 1) * (α ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) * ((NK M 0).card : ℝ)
              = (1 - η) * (α / ((k + 1 : ℕ) : ℝ)) *
                ((1 - η) ^ k * (α ^ k / ((k ! : ℕ) : ℝ)) * ((NK M 0).card : ℝ)) := by
                rw [pow_succ, pow_succ, hfac_eq]; field_simp
          _ ≤ (1 - η) * (α / ((k + 1 : ℕ) : ℝ)) * ((NK M k).card : ℝ) :=
                mul_le_mul_of_nonneg_left hlo_prev hcoef_nonneg
          _ ≤ ((NK M (k + 1)).card : ℝ) := hlo_step
      · calc
          ((NK M (k + 1)).card : ℝ)
              ≤ (1 + η) * (α / ((k + 1 : ℕ) : ℝ)) * ((NK M k).card : ℝ) := hhi_step
          _ ≤ (1 + η) * (α / ((k + 1 : ℕ) : ℝ)) *
                ((1 + η) ^ k * (α ^ k / ((k ! : ℕ) : ℝ)) * ((NK M 0).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hhi_prev hcoefp_nonneg
          _ = (1 + η) ^ (k + 1) * (α ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) * ((NK M 0).card : ℝ) := by
                rw [pow_succ, pow_succ, hfac_eq]; field_simp
  -- Step 2: Sum over `k ∈ Finset.range (K + 1)`
  set S_K : ℝ := ∑ k ∈ 𝒰            (K + 1), α ^ k / ((k ! : ℕ) : ℝ)
  set T_K : ℝ := ∑ k ∈ 𝒰            (K + 1), ((NK M k).card : ℝ)
  set N0 : ℝ := ((NK M 0).card : ℝ)
  set Ntot : ℝ := ((NAll r c).card : ℝ)
  have hN0_nonneg : 0 ≤ N0 := 𝒬               _
  have hNtot_pos : 0 < Ntot := by
    have hM_mem : M ∈ NAll r c := mem_NAll.mpr hM
    have hcard_pos : 0 < (NAll r c).card := 𝕏.mpr               ⟨M, hM_mem⟩
    dsimp [Ntot]; exact_mod_cast hcard_pos
  have hpow_lo : 1 - u ≤ (1 - η) ^ K := by
    have := one_sub_mul_le_pow_aux K (le_of_lt hη_pos) hη_le1
    linarith
  have hpow_hi : (1 + η) ^ K ≤ 1 + u := by
    have := pow_one_add_le_aux K (le_of_lt hη_pos) (by linarith)
    linarith
  have hTK_lo : (1 - u) * S_K * N0 ≤ T_K := by
    calc
      (1 - u) * S_K * N0
          ≤ (1 - η) ^ K * S_K * N0 := by
            have hS_nonneg : 0 ≤ S_K := 𝔦                 fun k _ =>
              div_nonneg (pow_nonneg (le_of_lt hα_pos) k) (𝒬               _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_lo hS_nonneg) hN0_nonneg
      _ = ∑ k ∈ 𝒰            (K + 1), (1 - η) ^ K * (α ^ k / ((k ! : ℕ) : ℝ)) * N0 := by
            dsimp [S_K]; rw [𝓉             , 𝓎             ]
      _ ≤ ∑ k ∈ 𝒰            (K + 1), (1 - η) ^ k * (α ^ k / ((k ! : ℕ) : ℝ)) * N0 := by
            refine 𝒣                 fun k hk => ?_
            have hkK : k ≤ K := 𝔀.mp               (𝓆.mp                hk)
            have hpow_dec : (1 - η) ^ K ≤ (1 - η) ^ k :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hkK
            have hterm_nonneg : 0 ≤ α ^ k / ((k ! : ℕ) : ℝ) :=
              div_nonneg (pow_nonneg (le_of_lt hα_pos) k) (𝒬               _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_dec hterm_nonneg) hN0_nonneg
      _ ≤ T_K := 𝒣                 fun k hk =>
            (hNK_bounds k (𝔀.mp               (𝓆.mp                hk))).1
  have hTK_hi : T_K ≤ (1 + u) * S_K * N0 := by
    calc
      T_K ≤ ∑ k ∈ 𝒰            (K + 1), (1 + η) ^ k * (α ^ k / ((k ! : ℕ) : ℝ)) * N0 :=
            𝒣                 fun k hk =>
              (hNK_bounds k (𝔀.mp               (𝓆.mp                hk))).2
      _ ≤ ∑ k ∈ 𝒰            (K + 1), (1 + η) ^ K * (α ^ k / ((k ! : ℕ) : ℝ)) * N0 := by
            refine 𝒣                 fun k hk => ?_
            have hkK : k ≤ K := 𝔀.mp               (𝓆.mp                hk)
            have hpow_inc : (1 + η) ^ k ≤ (1 + η) ^ K :=
              pow_le_pow_right₀ (by linarith) hkK
            have hterm_nonneg : 0 ≤ α ^ k / ((k ! : ℕ) : ℝ) :=
              div_nonneg (pow_nonneg (le_of_lt hα_pos) k) (𝒬               _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_inc hterm_nonneg) hN0_nonneg
      _ = (1 + η) ^ K * S_K * N0 := by
            dsimp [S_K]; rw [𝓉             , 𝓎             ]
      _ ≤ (1 + u) * S_K * N0 := by
            have hS_nonneg : 0 ≤ S_K := 𝔦                 fun k _ =>
              div_nonneg (pow_nonneg (le_of_lt hα_pos) k) (𝒬               _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_hi hS_nonneg) hN0_nonneg
  -- Step 3: Compare `T_K` with `Ntot` using `NAll_card_eq_sum_NK` and `markov_tail_nat`
  have hTK_le_Ntot_nat : ∑ k ∈ 𝒰            (K + 1), (NK M k).card ≤ (NAll r c).card := by
    have hdisj : 𝓣                    (𝒰            (K + 1) : Set ℕ) (NK M) := by
      intro k₁ _ k₂ _ hne
      rw [𝒶             , 𝒥                   ]
      intro f h1 h2
      have e1 := (mem_NK.mp h1).2
      have e2 := (mem_NK.mp h2).2
      omega
    have hsub : (𝒰            (K + 1)).biUnion (NK M) ⊆ NAll r c := by
      intro f hf
      obtain ⟨_, _, hfk⟩ := 𝒦.mp                  hf
      exact mem_NAll.mpr (mem_NK.mp hfk).1
    rw [← 𝒯                   hdisj]
    exact 𝒴                   hsub
  have hTK_le_Ntot : T_K ≤ Ntot := by
    dsimp [T_K, Ntot]
    rw [← 𝔰           ]
    exact_mod_cast hTK_le_Ntot_nat
  have hTK_ge_tail : (1 - u) * Ntot ≤ T_K := by
    have hmt := markov_tail_nat hr hc hrc hM K
    have hmt_r : ((K + 1 : ℕ) : ℝ) * (Ntot - T_K) ≤ Ntot := by
      have hcast : (((K + 1) * ((NAll r c).card - ∑ k ∈ 𝒰            (K + 1), (NK M k).card) : ℕ) : ℝ) ≤
          ((NAll r c).card : ℝ) := by exact_mod_cast hmt
      rw [𝔱           , 𝓬            hTK_le_Ntot_nat, 𝔰           ] at hcast
      exact hcast
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hdiff : Ntot - T_K ≤ (1 / ((K + 1 : ℕ) : ℝ)) * Ntot := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hK1_pos, mul_comm]
      exact hmt_r
    have hdiff2 : Ntot - T_K ≤ u * Ntot :=
      le_trans hdiff (mul_le_mul_of_nonneg_right hK_inv (le_of_lt hNtot_pos))
    linarith
  -- Step 4: Compare `S_K` with `Real.exp α` via `Real.exp_bound`
  have hSK_err : |𝓂        α - S_K| ≤ 2 * u := by
    have habs_α : |α| ≤ 1 := by rw [abs_of_pos hα_pos]; exact hα_le1
    have hbound := 𝕘              habs_α (show 0 < K + 1 by omega)
    have hpow1 : |α| ^ (K + 1) ≤ 1 := pow_le_one₀ (abs_nonneg α) habs_α
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hfac_ge : ((K + 1 : ℕ) : ℝ) ≤ (((K + 1)! : ℕ) : ℝ) := by
      exact_mod_cast Nat.self_le_factorial (K + 1)
    have hfac_pos : (0 : ℝ) < (((K + 1)! : ℕ) : ℝ) := by positivity
    have hfrac : (((K + 1).succ : ℕ) : ℝ) / ((((K + 1)! : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ)) ≤
        2 / ((K + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hfac_pos hK1_pos) hK1_pos]
      have hsucc : (((K + 1).succ : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hK1_ge1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K + 1 by omega)
      nlinarith
    have hstep1 : |α| ^ (K + 1) *
        ((((K + 1).succ : ℕ) : ℝ) / ((((K + 1)! : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ))) ≤
        2 * u := by
      calc
        |α| ^ (K + 1) * ((((K + 1).succ : ℕ) : ℝ) / ((((K + 1)! : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ)))
            ≤ 1 * (2 / ((K + 1 : ℕ) : ℝ)) := by
              refine mul_le_mul hpow1 hfrac (div_nonneg (𝒬               _)
                (mul_nonneg (le_of_lt hfac_pos) (le_of_lt hK1_pos))) zero_le_one
        _ = 2 * (1 / ((K + 1 : ℕ) : ℝ)) := by ring
        _ ≤ 2 * u := by linarith
    exact le_trans hbound hstep1
  -- Step 5: Assemble the exact pinch on `avoidance M / predicted r = (N0 / Ntot) * Real.exp α`
  have hexp_ge1 : 1 ≤ 𝓂        α := 𝕕               (le_of_lt hα_pos)
  have hexp_pos : 0 < 𝓂        α := 𝕖            α
  have hSK_lo : 𝓂        α * (1 - 2 * u) ≤ S_K := by
    have h1 := (abs_le.mp hSK_err).2
    nlinarith only [h1, hexp_ge1, hu_pos]
  have hSK_hi : S_K ≤ 𝓂        α * (1 + 2 * u) := by
    have h1 := (abs_le.mp hSK_err).1
    nlinarith only [h1, hexp_ge1, hu_pos]
  have hratio_eq : avoidance M / predicted r = (N0 / Ntot) * 𝓂        α := by
    rw [avoidance_eq_div, predicted, show -(r : ℝ) / (2 * (r : ℝ) - 2) = -α by dsimp [α]; ring,
      𝕗           , div_inv_eq_mul]
  rw [hratio_eq, abs_le]
  constructor
  · -- Lower bound: `1 - ε ≤ (N0 / Ntot) * Real.exp α`
    have h1 : (1 - u) * Ntot ≤ (1 + u) * (𝓂        α * (1 + 2 * u)) * N0 := by
      calc
        (1 - u) * Ntot ≤ T_K := hTK_ge_tail
        _ ≤ (1 + u) * S_K * N0 := hTK_hi
        _ ≤ (1 + u) * (𝓂        α * (1 + 2 * u)) * N0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSK_hi (by linarith only [hu_pos])) hN0_nonneg
    have h2 : (1 - 5 * u) * ((1 + u) * (1 + 2 * u)) ≤ 1 - u := by
      nlinarith only [hu_pos, hu_le_tenth, mul_nonneg (sq_nonneg u) (le_of_lt hu_pos)]
    have h3 : (1 - 5 * u) * Ntot ≤ N0 * 𝓂        α := by
      have hden_pos : 0 < (1 + u) * (1 + 2 * u) := by nlinarith only [hu_pos]
      have hmul : ((1 + u) * (1 + 2 * u)) * ((1 - 5 * u) * Ntot) ≤
          ((1 + u) * (1 + 2 * u)) * (N0 * 𝓂        α) := by
        calc
          ((1 + u) * (1 + 2 * u)) * ((1 - 5 * u) * Ntot)
              = ((1 - 5 * u) * ((1 + u) * (1 + 2 * u))) * Ntot := by ring
          _ ≤ (1 - u) * Ntot := mul_le_mul_of_nonneg_right h2 (le_of_lt hNtot_pos)
          _ ≤ (1 + u) * (𝓂        α * (1 + 2 * u)) * N0 := h1
          _ = ((1 + u) * (1 + 2 * u)) * (N0 * 𝓂        α) := by ring
      exact le_of_mul_le_mul_left hmul hden_pos
    have h4 : 1 - 5 * u ≤ (N0 / Ntot) * 𝓂        α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hNtot_pos]
      linarith only [h3]
    linarith only [h4, hu_le_eps, hu_pos]
  · -- Upper bound: `(N0 / Ntot) * Real.exp α ≤ 1 + ε`
    have h1 : (1 - u) * (𝓂        α * (1 - 2 * u)) * N0 ≤ Ntot := by
      calc
        (1 - u) * (𝓂        α * (1 - 2 * u)) * N0
            ≤ (1 - u) * S_K * N0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSK_lo (by linarith only [hu_le_tenth])) hN0_nonneg
        _ ≤ T_K := hTK_lo
        _ ≤ Ntot := hTK_le_Ntot
    have h2 : 1 ≤ (1 - 3 * u) * (1 + 6 * u) := by nlinarith only [hu_pos, hu_le_tenth]
    have h3 : (1 - 3 * u) * (N0 * 𝓂        α) ≤ Ntot := by
      have hprod : 1 - 3 * u ≤ (1 - u) * (1 - 2 * u) := by nlinarith only [hu_pos]
      have hN0e : 0 ≤ N0 * 𝓂        α := mul_nonneg hN0_nonneg (le_of_lt hexp_pos)
      have hstep : (1 - 3 * u) * (N0 * 𝓂        α) ≤
          ((1 - u) * (1 - 2 * u)) * (N0 * 𝓂        α) :=
        mul_le_mul_of_nonneg_right hprod hN0e
      linarith only [hstep, h1]
    have h4 : (N0 / Ntot) * 𝓂        α ≤ 1 + 6 * u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNtot_pos]
      have hpos : 0 < 1 - 3 * u := by linarith only [hu_le_tenth]
      have hmul : (1 - 3 * u) * (N0 * 𝓂        α) ≤ (1 - 3 * u) * ((1 + 6 * u) * Ntot) := by
        calc
          (1 - 3 * u) * (N0 * 𝓂        α) ≤ Ntot := h3
          _ = 1 * Ntot := (one_mul Ntot).symm
          _ ≤ ((1 - 3 * u) * (1 + 6 * u)) * Ntot :=
              mul_le_mul_of_nonneg_right h2 (le_of_lt hNtot_pos)
          _ = (1 - 3 * u) * ((1 + 6 * u) * Ntot) := by ring
      exact le_of_mul_le_mul_left hmul hpos
    linarith only [h4, hu_le_eps, hu_pos]

/-- Regime A: uniform convergence for all sufficiently large `r ≥ R₀` and `n ≥ N_large`. -/
private lemma regime_large_r {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ N_large : ℕ, 2 ≤ R₀ ∧
      ∀ n r c : ℕ, N_large ≤ n → R₀ ≤ r → 1 ≤ c → r * c = 2 * n →
        ∀ M : Partners r c, IsMatching M →
          |avoidance M / predicted r - 1| ≤ ε := by
  set u : ℝ := min (ε / 40) (1 / 10)
  have hu_pos : 0 < u := lt_min (by linarith) (by norm_num)
  have hu_le : u ≤ 1 / 10 := min_le_right _ _
  obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / u)
  let K : ℕ := max 1 K0
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_inv : 1 / ((K + 1 : ℕ) : ℝ) ≤ u := by
    have hK_gt : 1 / u < ((K + 1 : ℕ) : ℝ) := by
      have : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 K0
      push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hu_pos).mp hK_gt
    linarith
  set η : ℝ := u / (2 * (K : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hη_pos : 0 < η := div_pos hu_pos (by linarith)
  have hη_le : η ≤ 1 / 20 := by
    have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    dsimp [η]; rw [div_le_iff₀ (by linarith only [hK_pos])]; nlinarith only [hu_le, hKge1]
  obtain ⟨R1, hR1⟩ := exists_nat_gt (8 / η)
  let R₀ : ℕ := max 4 R1
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((16 * (K : ℝ) + 48) / η)
  let N_large : ℕ := max (K + 10) N1
  refine ⟨R₀, N_large, le_trans (by omega) (le_max_left 4 R1), fun n r c hn hr hc hrc M hM => ?_⟩
  have hr4 : 4 ≤ r := le_trans (le_max_left 4 R1) hr
  have hr_gt : 8 / η < (r : ℝ) := lt_of_lt_of_le hR1 (by exact_mod_cast le_trans (le_max_right 4 R1) hr)
  have hn_gt : (16 * (K : ℝ) + 48) / η < (n : ℝ) :=
    lt_of_lt_of_le hN1 (by exact_mod_cast le_trans (le_max_right (K + 10) N1) hn)
  refine pinch_from_ratios (by omega) hc hrc hM hε hK1 hK_inv fun k hk1 hkK => ?_
  dsimp only
  set α : ℝ := (r : ℝ) / (2 * (r : ℝ) - 2)
  have hsw := large_r_ratio_bounds hrc hM hk1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h1_r : 1 / (r : ℝ) < η / 8 := by
    rw [div_lt_iff₀ hr_pos]
    have := (div_lt_iff₀ hη_pos).mp hr_gt
    linarith only [this]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by have := le_trans (le_max_left (K + 10) N1) hn; omega
    exact_mod_cast this
  have h2n_pos : (0 : ℝ) < (2 * (n : ℝ)) := by linarith only [hn_pos]
  have hrc_r : (r : ℝ) * (c : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hrc
  have hc_div : (2 * (c : ℝ)) / (2 * (n : ℝ)) < η / 4 := by
    have hmul : (2 * (c : ℝ)) / (2 * (n : ℝ)) = 2 * (1 / (r : ℝ)) := by
      have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
      have h2n_ne : (2 * (n : ℝ)) ≠ 0 := ne_of_gt h2n_pos
      rw [div_eq_iff h2n_ne, ← hrc_r]
      calc
        2 * (c : ℝ) = 2 * (c : ℝ) * ((r : ℝ) / (r : ℝ)) := by rw [div_self hr_ne, mul_one]
        _ = 2 * (1 / (r : ℝ)) * ((r : ℝ) * (c : ℝ)) := by ring
    rw [hmul]; linarith only [h1_r]
  have hk_div : (2 * (k : ℝ) + 6) / (2 * (n : ℝ)) < η / 8 := by
    have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
    have h1 := (div_lt_iff₀ hη_pos).mp hn_gt
    rw [div_lt_iff₀ h2n_pos]
    linarith only [hk_le, h1]
  have h2c_le : 2 * k + 2 * c + 6 ≤ 2 * n := by
    have ha := (div_lt_iff₀ h2n_pos).mp hc_div
    have hb := (div_lt_iff₀ h2n_pos).mp hk_div
    have h2 : 2 * (c : ℝ) + (2 * (k : ℝ) + 6) < 2 * (n : ℝ) := by
      nlinarith only [ha, hb, hη_le, h2n_pos]
    have h3 : ((2 * k + 2 * c + 6 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; linarith only [h2]
    exact le_of_lt (by exact_mod_cast h3)
  have hsub1_ge : (1 - η / 8) * (2 * (n : ℝ)) ≤ ((2 * n - 2 * k : ℕ) : ℝ) := by
    rw [𝓬            (by omega)]
    push_cast
    have hb := (div_lt_iff₀ h2n_pos).mp hk_div
    linarith only [hb]
  have hsub2_ge : (1 - 3 * η / 8) * (2 * (n : ℝ)) ≤ ((2 * n - 2 * k - 2 * c - 6 : ℕ) : ℝ) := by
    have hsub_eq : 2 * n - 2 * k - 2 * c - 6 = 2 * n - (2 * k + 2 * c + 6) := by omega
    rw [hsub_eq, 𝓬            h2c_le]
    push_cast
    have ha := (div_lt_iff₀ h2n_pos).mp hc_div
    have hb := (div_lt_iff₀ h2n_pos).mp hk_div
    linarith only [ha, hb]
  have hsub3_ge : (1 - 3 * η / 8) * (2 * (n : ℝ)) ≤ ((2 * n - 2 * k - 2 * c - 3 : ℕ) : ℝ) := by
    have hle : 2 * n - 2 * k - 2 * c - 6 ≤ 2 * n - 2 * k - 2 * c - 3 := by omega
    exact le_trans hsub2_ge (by exact_mod_cast hle)
  have hr_ratio_ge : (1 - η / 8) * α ≤ 1 / 2 := by
    have hr4_r : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    have hr1_pos : (0 : ℝ) < 2 * (r : ℝ) - 2 := by linarith only [hr4_r]
    have h1 := (div_lt_iff₀ hr_pos).mp h1_r
    dsimp [α]
    rw [mul_div_assoc', div_le_iff₀ hr1_pos]
    nlinarith only [h1, hr4_r, hη_pos]
  have hhalf_le_α : (1 / 2 : ℝ) ≤ α := by
    have hr4_r : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    have hr1_pos : (0 : ℝ) < 2 * (r : ℝ) - 2 := by linarith only [hr4_r]
    dsimp [α]; rw [le_div_iff₀ hr1_pos]; linarith only [hr4_r]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  constructor
  · -- Lower ratio bound from `hsw.1`
    have hsw1 : (((2 * n - 2 * k : ℕ) : ℝ)) * (((2 * n - 2 * k - 2 * c - 6 : ℕ) : ℝ)) *
        ((NK M (k - 1)).card : ℝ) ≤ (2 * (k : ℝ)) * (2 * (n : ℝ)) ^ 2 * ((NK M k).card : ℝ) := by
      exact_mod_cast hsw.1
    have hprod_ge : ((1 - η / 8) * (1 - 3 * η / 8)) * (2 * (n : ℝ)) ^ 2 ≤
        ((2 * n - 2 * k : ℕ) : ℝ) * ((2 * n - 2 * k - 2 * c - 6 : ℕ) : ℝ) := by
      have hmul := mul_le_mul hsub1_ge hsub2_ge (by nlinarith only [hη_le, h2n_pos]) (𝒬               _)
      linarith only [hmul]
    have hcoef_ge : (1 - η) * α ≤ (1 / 2) * ((1 - η / 8) * (1 - 3 * η / 8)) := by
      have hα_pos : 0 < α := by linarith only [hhalf_le_α]
      have hstep1 : (1 - η) ≤ (1 - η / 8) * ((1 - η / 8) * (1 - 3 * η / 8)) := by
        nlinarith only [hη_pos, hη_le, mul_nonneg (sq_nonneg η) (le_of_lt hη_pos)]
      have hstep2 : (1 - η) * α ≤ ((1 - η / 8) * α) * ((1 - η / 8) * (1 - 3 * η / 8)) := by
        have h := mul_le_mul_of_nonneg_right hstep1 (le_of_lt hα_pos)
        linarith only [h]
      have hpos : 0 ≤ (1 - η / 8) * (1 - 3 * η / 8) := by nlinarith only [hη_le]
      exact le_trans hstep2 (mul_le_mul_of_nonneg_right hr_ratio_ge hpos)
    have hmul_kn : 0 < (2 * (k : ℝ)) * (2 * (n : ℝ)) ^ 2 :=
      mul_pos (by linarith only [hk_pos]) (sq_pos_of_pos h2n_pos)
    have hmain : (2 * (k : ℝ)) * (2 * (n : ℝ)) ^ 2 *
        ((1 - η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) ≤
        (2 * (k : ℝ)) * (2 * (n : ℝ)) ^ 2 * ((NK M k).card : ℝ) := by
      have h1 : (2 * (k : ℝ)) * (2 * (n : ℝ)) ^ 2 *
          ((1 - η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) =
          (2 * ((1 - η) * α)) * (2 * (n : ℝ)) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
        have hkdiv : (k : ℝ) * (α / (k : ℝ)) = α := mul_div_cancel₀ α hk_ne
        calc
          (2 * (k : ℝ)) * (2 * (n : ℝ)) ^ 2 *
              ((1 - η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ))
              = 2 * (1 - η) * ((k : ℝ) * (α / (k : ℝ))) * (2 * (n : ℝ)) ^ 2 *
                ((NK M (k - 1)).card : ℝ) := by ring
          _ = (2 * ((1 - η) * α)) * (2 * (n : ℝ)) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
              rw [hkdiv]; ring
      rw [h1]
      have h2 : 2 * ((1 - η) * α) * (2 * (n : ℝ)) ^ 2 ≤
          ((2 * n - 2 * k : ℕ) : ℝ) * ((2 * n - 2 * k - 2 * c - 6 : ℕ) : ℝ) := by
        have hstep := mul_le_mul_of_nonneg_right (by linarith only [hcoef_ge] :
          2 * ((1 - η) * α) ≤ (1 - η / 8) * (1 - 3 * η / 8)) (sq_nonneg (2 * (n : ℝ)))
        exact le_trans hstep hprod_ge
      exact le_trans (mul_le_mul_of_nonneg_right h2 (𝒬               _)) hsw1
    exact le_of_mul_le_mul_left hmain hmul_kn
  · -- Upper ratio bound from `hsw.2`
    have hsw2 : (2 * (k : ℝ)) * (((2 * n - 2 * k - 2 * c - 3 : ℕ) : ℝ)) ^ 2 *
        ((NK M k).card : ℝ) ≤ (2 * (n : ℝ)) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
      exact_mod_cast hsw.2
    have hsq_ge : (1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2 ≤
        (((2 * n - 2 * k - 2 * c - 3 : ℕ) : ℝ)) ^ 2 := by
      have hmul := mul_le_mul hsub3_ge hsub3_ge (by nlinarith only [hη_le, h2n_pos]) (𝒬               _)
      linarith only [hmul]
    have hden_pos : 0 < (2 * (k : ℝ)) * ((1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2) :=
      mul_pos (by linarith only [hk_pos])
        (mul_pos (sq_pos_of_pos (by linarith only [hη_le])) (sq_pos_of_pos h2n_pos))
    have hmain : (2 * (k : ℝ)) * ((1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2) *
        ((NK M k).card : ℝ) ≤
        (2 * (k : ℝ)) * ((1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2) *
        ((1 + η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) := by
      have hL : (2 * (k : ℝ)) * ((1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2) * ((NK M k).card : ℝ) ≤
          (2 * (n : ℝ)) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
        have hstep : (2 * (k : ℝ)) * ((1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2) *
            ((NK M k).card : ℝ) ≤
            (2 * (k : ℝ)) * (((2 * n - 2 * k - 2 * c - 3 : ℕ) : ℝ)) ^ 2 * ((NK M k).card : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_ge (by linarith only [hk_pos]))
            (𝒬               _)
        exact le_trans hstep hsw2
      have hR : (2 * (n : ℝ)) ^ 2 * ((NK M (k - 1)).card : ℝ) ≤
          (2 * (k : ℝ)) * ((1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2) *
          ((1 + η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) := by
        have heq : (2 * (k : ℝ)) * ((1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2) *
            ((1 + η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) =
            ((2 * α) * ((1 - 3 * η / 8) ^ 2 * (1 + η))) * (2 * (n : ℝ)) ^ 2 *
            ((NK M (k - 1)).card : ℝ) := by
          have hkdiv : (k : ℝ) * (α / (k : ℝ)) = α := mul_div_cancel₀ α hk_ne
          calc
            (2 * (k : ℝ)) * ((1 - 3 * η / 8) ^ 2 * (2 * (n : ℝ)) ^ 2) *
                ((1 + η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ))
                = 2 * ((k : ℝ) * (α / (k : ℝ))) * ((1 - 3 * η / 8) ^ 2 * (1 + η)) *
                  (2 * (n : ℝ)) ^ 2 * ((NK M (k - 1)).card : ℝ) := by ring
            _ = ((2 * α) * ((1 - 3 * η / 8) ^ 2 * (1 + η))) * (2 * (n : ℝ)) ^ 2 *
                ((NK M (k - 1)).card : ℝ) := by rw [hkdiv]
        rw [heq]
        have h1 : 1 ≤ (1 - 3 * η / 8) ^ 2 * (1 + η) := by
          nlinarith only [hη_pos, hη_le, mul_nonneg (sq_nonneg η) (le_of_lt hη_pos)]
        have h2 : 1 ≤ (2 * α) * ((1 - 3 * η / 8) ^ 2 * (1 + η)) := by
          nlinarith only [h1, hhalf_le_α]
        have hnonneg : 0 ≤ (2 * (n : ℝ)) ^ 2 * ((NK M (k - 1)).card : ℝ) :=
          mul_nonneg (sq_nonneg _) (𝒬               _)
        have h3 := mul_le_mul_of_nonneg_right h2 hnonneg
        linarith only [h3]
      exact le_trans hL hR
    exact le_of_mul_le_mul_left hmain hden_pos

/-- Regime B: convergence for any fixed `r ≥ 2` (`r = 2` deterministically, `r ≥ 3` via `exists_good_F`). -/
private lemma regime_fixed_r (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N_r : ℕ, ∀ n c : ℕ, N_r ≤ n → 1 ≤ c → r * c = 2 * n →
      ∀ M : Partners r c, IsMatching M →
        |avoidance M / predicted r - 1| ≤ ε := by
  set u : ℝ := min (ε / 40) (1 / 10)
  have hu_pos : 0 < u := lt_min (by linarith) (by norm_num)
  have hu_le : u ≤ 1 / 10 := min_le_right _ _
  obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / u)
  let K : ℕ := max 1 K0
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_inv : 1 / ((K + 1 : ℕ) : ℝ) ≤ u := by
    have hK_gt : 1 / u < ((K + 1 : ℕ) : ℝ) := by
      have : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 K0
      push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hu_pos).mp hK_gt
    linarith
  set η : ℝ := u / (2 * (K : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hη_pos : 0 < η := div_pos hu_pos (by linarith)
  have hη_le : η ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    dsimp [η]; rw [div_le_iff₀ (by linarith)]; nlinarith
  -- Choose `L` and `D` so `1 / L ≤ η / 8` and `r / D ≤ η / 8`
  obtain ⟨L0, hL0⟩ := exists_nat_gt (8 / η)
  let L : ℕ := max 1 L0
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_inv : 1 / (L : ℝ) < η / 8 := by
    have hL_gt : 8 / η < (L : ℝ) := lt_of_lt_of_le hL0 (by exact_mod_cast le_max_right 1 L0)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    rw [div_lt_iff₀ hL_pos]
    have := (div_lt_iff₀ hη_pos).mp hL_gt
    linarith
  obtain ⟨D0, hD0⟩ := exists_nat_gt (8 * (r : ℝ) / η)
  let D : ℕ := max 1 D0
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_inv : (r : ℝ) / (D : ℝ) < η / 8 := by
    have hD_gt : 8 * (r : ℝ) / η < (D : ℝ) := lt_of_lt_of_le hD0 (by exact_mod_cast le_max_right 1 D0)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    rw [div_lt_iff₀ hD_pos]
    have := (div_lt_iff₀ hη_pos).mp hD_gt
    linarith
  have h1D_inv : 1 / (D : ℝ) < η / 8 := by
    have h1 : (1 : ℝ) / (D : ℝ) ≤ (r : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ r by omega)) (𝒬               D)
    linarith
  -- Obtain uniform `C_good` across all `k ∈ Finset.Icc 1 K` (works for both `r = 2` and `r ≥ 3`)
  have hex_good : ∃ C_good : ℕ, ∀ c : ℕ, C_good ≤ c → Even (r * c) →
      ∀ M : Partners r c, IsMatching M →
      ∀ k : ℕ, 1 ≤ k → k ≤ K →
        ∃ F : Finset (Partners r c), F ⊆ NK M (k - 1) ∧
          (∀ Q ∈ F, r * c / (r - 1) - c / L ≤ returnCount M Q ∧
            returnCount M Q ≤ r * c / (r - 1) + c / L + 1) ∧
          D * (NK M (k - 1) \ F).card ≤ (NK M (k - 1)).card := by
    by_cases hr2 : r = 2
    · subst hr2
      refine ⟨0, fun c _ _ M hM k _ _ => ⟨NK M (k - 1), Finset.Subset.refl _, fun Q hQ => ?_, by simp⟩⟩
      have hret := returnCount_eq_two_mul_of_r_eq_two hM (mem_NK.mp hQ).1
      rw [hret]
      have : 2 * c / (2 - 1) = 2 * c := by simp
      rw [this]
      exact ⟨𝔴          _ _, le_trans (Nat.le_add_right _ _) (𝓼           _)⟩
    · have hr3 : 3 ≤ r := by omega
      let C_of : ℕ → ℕ := fun k =>
        if hk : 1 ≤ k then (exists_good_F r hr3 k hk L D hL1 hD1).choose else 0
      refine ⟨(𝕔          1 K).sup C_of, fun c hc heven M hM k hk1 hkK => ?_⟩
      have hCk : C_of k ≤ c := le_trans (𝔮             (𝕉.mpr              ⟨hk1, hkK⟩)) hc
      have hspec := (exists_good_F r hr3 k hk1 L D hL1 hD1).choose_spec
      simp only [C_of, hk1, ↓reduceDIte] at hCk
      exact hspec c hCk heven M hM
  obtain ⟨C_good, hC_good⟩ := hex_good
  obtain ⟨C_alg0, hC_alg0⟩ := exists_nat_gt ((16 * (K : ℝ) + 64) / η)
  let C_req : ℕ := max C_good (max (2 * K + 10) C_alg0)
  refine ⟨r * C_req, fun n c hn hc hrc M hM => ?_⟩
  have hc_req : C_req ≤ c := by
    have : r * C_req ≤ r * c := by omega
    exact 𝒱                         this (by omega)
  have hc_good : C_good ≤ c := le_trans (le_max_left _ _) hc_req
  have hc_K : 2 * K + 10 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc_req
  have hc_alg : (16 * (K : ℝ) + 64) / η < (c : ℝ) :=
    lt_of_lt_of_le hC_alg0 (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc_req)
  have heven_rc : Even (r * c) := ⟨n, by omega⟩
  refine pinch_from_ratios hr hc hrc hM hε hK1 hK_inv fun k hk1 hkK => ?_
  dsimp only
  set α : ℝ := (r : ℝ) / (2 * (r : ℝ) - 2)
  obtain ⟨F, hFsub, hFret, hFbad⟩ := hC_good c hc_good heven_rc M hM k hk1 hkK
  set lo := r * c / (r - 1) - c / L
  set hi := r * c / (r - 1) + c / L + 1
  have hsw := small_r_ratio_bounds hM hk1 F hFsub lo hi hFret
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
  have h2α : 2 * α = (r : ℝ) / ((r - 1 : ℕ) : ℝ) := by
    have hr_ge : 1 ≤ r := by omega
    dsimp [α]; rw [𝓬            hr_ge]; push_cast; field_simp
  have h2α_ge1 : 1 ≤ 2 * α := by
    rw [h2α, one_le_div hr1_pos]
    have : r - 1 ≤ r := 𝔴          r 1
    exact_mod_cast this
  have hF_card_ge : (1 - η / 8) * ((NK M (k - 1)).card : ℝ) ≤ (F.card : ℝ) := by
    have hsplit : (NK M (k - 1) \ F).card + F.card = (NK M (k - 1)).card :=
      𝒪                                  hFsub
    have hbad_r : (D : ℝ) * ((NK M (k - 1) \ F).card : ℝ) ≤ ((NK M (k - 1)).card : ℝ) := by
      exact_mod_cast hFbad
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hbad_div : ((NK M (k - 1) \ F).card : ℝ) ≤ (1 / (D : ℝ)) * ((NK M (k - 1)).card : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hD_pos, mul_comm]; exact hbad_r
    have hbad_η : ((NK M (k - 1) \ F).card : ℝ) ≤ (η / 8) * ((NK M (k - 1)).card : ℝ) :=
      le_trans hbad_div (mul_le_mul_of_nonneg_right (le_of_lt h1D_inv) (𝒬               _))
    have hsplit_r : ((NK M (k - 1) \ F).card : ℝ) + (F.card : ℝ) = ((NK M (k - 1)).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hbad_r_bound : (r : ℝ) * ((NK M (k - 1) \ F).card : ℝ) ≤
      (η / 8) * ((NK M (k - 1)).card : ℝ) := by
    have hbad_r : (D : ℝ) * ((NK M (k - 1) \ F).card : ℝ) ≤ ((NK M (k - 1)).card : ℝ) := by
      exact_mod_cast hFbad
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have h1 : (r : ℝ) * ((NK M (k - 1) \ F).card : ℝ) ≤
        ((r : ℝ) / (D : ℝ)) * ((NK M (k - 1)).card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hD_pos]
      have := mul_le_mul_of_nonneg_left hbad_r (𝒬               (α := ℝ) r)
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_of_lt hD_inv) (𝒬               _))
  -- Bounds on `r * c / (r - 1)` and `c / L` in `ℝ`
  have hrc_div_lo : (2 * α) * (c : ℝ) - 1 ≤ ((r * c / (r - 1) : ℕ) : ℝ) := by
    have hdiv := 𝓨               (r * c) (r - 1)
    have hmod := 𝓿          (r * c) (show 0 < r - 1 by omega)
    have h1 : (r : ℝ) * (c : ℝ) < ((r - 1 : ℕ) : ℝ) * (((r * c / (r - 1) : ℕ) : ℝ) + 1) := by
      have hnat : r * c < (r - 1) * (r * c / (r - 1) + 1) := by nlinarith only [hdiv, hmod]
      exact_mod_cast hnat
    rw [h2α, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hr1_pos]
    linarith
  have hrc_div_hi : ((r * c / (r - 1) : ℕ) : ℝ) ≤ (2 * α) * (c : ℝ) := by
    have h1 : ((r - 1 : ℕ) : ℝ) * ((r * c / (r - 1) : ℕ) : ℝ) ≤ (r : ℝ) * (c : ℝ) := by
      exact_mod_cast 𝓢              (r * c) (r - 1)
    rw [h2α, div_mul_eq_mul_div, le_div_iff₀ hr1_pos]
    linarith
  have hcL_hi : ((c / L : ℕ) : ℝ) ≤ (η / 8) * (c : ℝ) := by
    have h1 : (L : ℝ) * ((c / L : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast 𝓢              c L
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have h2 : ((c / L : ℕ) : ℝ) ≤ (1 / (L : ℝ)) * (c : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hL_pos, mul_comm]; exact h1
    exact le_trans h2 (mul_le_mul_of_nonneg_right (le_of_lt hL_inv) (le_of_lt hc_pos))
  have hk_c : (2 * (k : ℝ) + 6) ≤ (η / 8) * (c : ℝ) := by
    have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
    have h1 := (div_lt_iff₀ hη_pos).mp hc_alg
    nlinarith only [hk_le, h1]
  have hlo_ge : (2 * α) * (1 - η / 4) * (c : ℝ) ≤ ((lo - 2 * k : ℕ) : ℝ) := by
    have hlo_sub : (2 * α) * (c : ℝ) - 1 - (η / 8) * (c : ℝ) - (2 * (k : ℝ)) ≤
        ((r * c / (r - 1) : ℕ) : ℝ) - ((c / L : ℕ) : ℝ) - (2 * (k : ℝ)) := by
      linarith only [hrc_div_lo, hcL_hi]
    have hpos_r : (2 * α) * (1 - η / 4) * (c : ℝ) ≤
        ((r * c / (r - 1) : ℕ) : ℝ) - ((c / L : ℕ) : ℝ) - (2 * (k : ℝ)) := by
      have h1 : (η / 4) * (c : ℝ) ≤ (2 * α) * (η / 4) * (c : ℝ) := by
        have hnn : 0 ≤ (η / 4) * (c : ℝ) := mul_nonneg (by linarith only [hη_pos]) (le_of_lt hc_pos)
        nlinarith only [h2α_ge1, hnn]
      linarith only [hlo_sub, hk_c, h1]
    have hnat_ge : c / L + 2 * k ≤ r * c / (r - 1) := by
      have hpos : (0 : ℝ) ≤ ((r * c / (r - 1) : ℕ) : ℝ) - ((c / L : ℕ) : ℝ) - (2 * (k : ℝ)) := by
        have h0 : 0 ≤ (2 * α) * (1 - η / 4) * (c : ℝ) :=
          mul_nonneg (mul_nonneg (by linarith only [h2α_ge1]) (by linarith only [hη_le])) (le_of_lt hc_pos)
        linarith only [hpos_r, h0]
      have hle_r : (((c / L + 2 * k : ℕ) : ℝ)) ≤ ((r * c / (r - 1) : ℕ) : ℝ) := by
        push_cast; linarith only [hpos]
      exact_mod_cast hle_r
    have heq : lo - 2 * k = r * c / (r - 1) - (c / L + 2 * k) := by dsimp [lo]; omega
    rw [heq, 𝓬            hnat_ge]
    push_cast
    linarith only [hpos_r]
  have hc6_ge : (1 - η / 8) * (c : ℝ) ≤ ((c - 2 * k - 6 : ℕ) : ℝ) := by
    have hsub : c - 2 * k - 6 = c - (2 * k + 6) := by omega
    rw [hsub, 𝓬            (by omega)]
    push_cast; linarith only [hk_c]
  have hc3_ge : (1 - η / 8) * (c : ℝ) ≤ ((c - 2 * k - 3 : ℕ) : ℝ) := by
    have : c - 2 * k - 6 ≤ c - 2 * k - 3 := by omega
    exact le_trans hc6_ge (by exact_mod_cast this)
  have hhi_le : (hi : ℝ) ≤ (2 * α) * (1 + η / 4) * (c : ℝ) := by
    have h1 : (hi : ℝ) = ((r * c / (r - 1) : ℕ) : ℝ) + ((c / L : ℕ) : ℝ) + 1 := by
      dsimp [hi]; push_cast; ring
    rw [h1]
    have h2 : (1 : ℝ) ≤ (η / 8) * (c : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := 𝒬               k
      linarith only [hk_c, hk0]
    have h3 : (η / 4) * (c : ℝ) ≤ (2 * α) * (η / 4) * (c : ℝ) := by
      have hnn : 0 ≤ (η / 4) * (c : ℝ) := mul_nonneg (by linarith only [hη_pos]) (le_of_lt hc_pos)
      nlinarith only [h2α_ge1, hnn]
    linarith only [hrc_div_hi, hcL_hi, h2, h3]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  constructor
  · -- Lower bound from `hsw.1`
    have hsw1 : ((lo - 2 * k : ℕ) : ℝ) * ((c - 2 * k - 6 : ℕ) : ℝ) * (F.card : ℝ) ≤
        (2 * (k : ℝ)) * (c : ℝ) ^ 2 * ((NK M k).card : ℝ) := by
      exact_mod_cast hsw.1
    have hprod_ge : ((2 * α) * (1 - η / 4) * (1 - η / 8)) * (c : ℝ) ^ 2 ≤
        ((lo - 2 * k : ℕ) : ℝ) * ((c - 2 * k - 6 : ℕ) : ℝ) := by
      have hmul := mul_le_mul hlo_ge hc6_ge (by nlinarith only [hη_le, hc_pos]) (𝒬               _)
      linarith only [hmul]
    have hfull_ge : ((2 * α) * (1 - η)) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) ≤
        ((lo - 2 * k : ℕ) : ℝ) * ((c - 2 * k - 6 : ℕ) : ℝ) * (F.card : ℝ) := by
      have h1 : (1 - η) ≤ (1 - η / 4) * (1 - η / 8) * (1 - η / 8) := by
        nlinarith only [hη_pos, hη_le, mul_nonneg (sq_nonneg η) (le_of_lt hη_pos)]
      have h2 : ((2 * α) * (1 - η / 4) * (1 - η / 8)) * (c : ℝ) ^ 2 *
          ((1 - η / 8) * ((NK M (k - 1)).card : ℝ)) ≤
          ((lo - 2 * k : ℕ) : ℝ) * ((c - 2 * k - 6 : ℕ) : ℝ) * (F.card : ℝ) :=
        mul_le_mul hprod_ge hF_card_ge
          (mul_nonneg (by linarith only [hη_le]) (𝒬               _))
          (mul_nonneg (𝒬               _) (𝒬               _))
      have h3 : ((2 * α) * (1 - η)) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) ≤
          ((2 * α) * (1 - η / 4) * (1 - η / 8)) * (c : ℝ) ^ 2 *
          ((1 - η / 8) * ((NK M (k - 1)).card : ℝ)) := by
        have hnn : 0 ≤ (2 * α) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) :=
          mul_nonneg (mul_nonneg (by linarith only [h2α_ge1]) (sq_nonneg _)) (𝒬               _)
        have hstep := mul_le_mul_of_nonneg_right h1 hnn
        linarith only [hstep]
      exact le_trans h3 h2
    have hmul_kc : 0 < (2 * (k : ℝ)) * (c : ℝ) ^ 2 := by positivity
    have hmain : (2 * (k : ℝ)) * (c : ℝ) ^ 2 *
        ((1 - η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) ≤
        (2 * (k : ℝ)) * (c : ℝ) ^ 2 * ((NK M k).card : ℝ) := by
      have heq : (2 * (k : ℝ)) * (c : ℝ) ^ 2 *
          ((1 - η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) =
          ((2 * α) * (1 - η)) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) := by field_simp
      rw [heq]
      exact le_trans hfull_ge hsw1
    exact le_of_mul_le_mul_left hmain hmul_kc
  · -- Upper bound from `hsw.2`
    have hsw2 : (2 * (k : ℝ)) * ((c - 2 * k - 3 : ℕ) : ℝ) ^ 2 * ((NK M k).card : ℝ) ≤
        (hi : ℝ) * (c : ℝ) * (F.card : ℝ) +
        (r : ℝ) * (c : ℝ) * (c : ℝ) * ((NK M (k - 1) \ F).card : ℝ) := by
      exact_mod_cast hsw.2
    have hF_le : (F.card : ℝ) ≤ ((NK M (k - 1)).card : ℝ) := by
      exact_mod_cast 𝒴                   hFsub
    have hrhs_le : (hi : ℝ) * (c : ℝ) * (F.card : ℝ) +
        (r : ℝ) * (c : ℝ) * (c : ℝ) * ((NK M (k - 1) \ F).card : ℝ) ≤
        ((2 * α) * (1 + 3 * η / 8)) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
      have h1 : (hi : ℝ) * (c : ℝ) * (F.card : ℝ) ≤
          (2 * α) * (1 + η / 4) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
        have ha : (hi : ℝ) * (c : ℝ) ≤ (2 * α) * (1 + η / 4) * (c : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hhi_le (le_of_lt hc_pos)
          linarith only [this]
        have hnn : 0 ≤ (2 * α) * (1 + η / 4) * (c : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith only [h2α_ge1]) (by linarith only [hη_pos])) (sq_nonneg _)
        exact mul_le_mul ha hF_le (𝒬               _) hnn
      have h2 : (r : ℝ) * (c : ℝ) * (c : ℝ) * ((NK M (k - 1) \ F).card : ℝ) ≤
          (η / 8) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
        have hstep : (r : ℝ) * (c : ℝ) * (c : ℝ) * ((NK M (k - 1) \ F).card : ℝ) =
            (c : ℝ) ^ 2 * ((r : ℝ) * ((NK M (k - 1) \ F).card : ℝ)) := by ring
        rw [hstep]
        have := mul_le_mul_of_nonneg_left hbad_r_bound (sq_nonneg (c : ℝ))
        linarith only [this]
      have h3 : (η / 8) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) ≤
          (2 * α) * (η / 8) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
        have hnn : 0 ≤ (η / 8) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) :=
          mul_nonneg (mul_nonneg (by linarith only [hη_pos]) (sq_nonneg _)) (𝒬               _)
        have := mul_le_mul_of_nonneg_right h2α_ge1 hnn
        linarith only [this]
      linarith only [h1, h2, h3]
    have hsq_ge : (1 - η / 8) ^ 2 * (c : ℝ) ^ 2 ≤ ((c - 2 * k - 3 : ℕ) : ℝ) ^ 2 := by
      have hmul := mul_le_mul hc3_ge hc3_ge (by nlinarith only [hη_le, hc_pos]) (𝒬               _)
      linarith only [hmul]
    have hden_pos : 0 < (2 * (k : ℝ)) * ((1 - η / 8) ^ 2 * (c : ℝ) ^ 2) := by
      have : 0 < (1 - η / 8) ^ 2 := by nlinarith only [hη_le]
      positivity
    have hmain : (2 * (k : ℝ)) * ((1 - η / 8) ^ 2 * (c : ℝ) ^ 2) * ((NK M k).card : ℝ) ≤
        (2 * (k : ℝ)) * ((1 - η / 8) ^ 2 * (c : ℝ) ^ 2) *
        ((1 + η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) := by
      have hL : (2 * (k : ℝ)) * ((1 - η / 8) ^ 2 * (c : ℝ) ^ 2) * ((NK M k).card : ℝ) ≤
          ((2 * α) * (1 + 3 * η / 8)) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) := by
        have hstep : (2 * (k : ℝ)) * ((1 - η / 8) ^ 2 * (c : ℝ) ^ 2) * ((NK M k).card : ℝ) ≤
            (2 * (k : ℝ)) * ((c - 2 * k - 3 : ℕ) : ℝ) ^ 2 * ((NK M k).card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_ge (by linarith only [hk_pos]))
            (𝒬               _)
        exact le_trans (le_trans hstep hsw2) hrhs_le
      have hR : ((2 * α) * (1 + 3 * η / 8)) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) ≤
          (2 * (k : ℝ)) * ((1 - η / 8) ^ 2 * (c : ℝ) ^ 2) *
          ((1 + η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) := by
        have heq : (2 * (k : ℝ)) * ((1 - η / 8) ^ 2 * (c : ℝ) ^ 2) *
            ((1 + η) * (α / (k : ℝ)) * ((NK M (k - 1)).card : ℝ)) =
            ((2 * α) * ((1 - η / 8) ^ 2 * (1 + η))) * (c : ℝ) ^ 2 *
            ((NK M (k - 1)).card : ℝ) := by field_simp
        rw [heq]
        have h1 : 1 + 3 * η / 8 ≤ (1 - η / 8) ^ 2 * (1 + η) := by
          nlinarith only [hη_pos, hη_le, mul_nonneg (sq_nonneg η) (le_of_lt hη_pos)]
        have hnn : 0 ≤ (2 * α) * (c : ℝ) ^ 2 * ((NK M (k - 1)).card : ℝ) :=
          mul_nonneg (mul_nonneg (by linarith only [h2α_ge1]) (sq_nonneg _)) (𝒬               _)
        have hstep := mul_le_mul_of_nonneg_right h1 hnn
        linarith only [hstep]
      exact le_trans hL hR
    exact le_of_mul_le_mul_left hmain hden_pos

end PinchFromRatios

/-! ## Section 6: Main theorem -/

private theorem main_proof :
    ∀ r : ℕ → ℕ, (∀ n, 2 ≤ r n ∧ r n ∣ 2 * n) →
      ∀ M : (n : ℕ) → Partners (r n) (2 * n / r n),
        (∀ n, IsMatching (M n)) →
        Tendsto (fun n => avoidance (M n) / predicted (r n)) atTop (𝓝 1) := by
  intro r hr M hM
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨R₀, N_large, _, hlarge⟩ := regime_large_r hε2
  let N_of : ℕ → ℕ := fun r₀ =>
    if hr₀ : 2 ≤ r₀ then (regime_fixed_r r₀ hr₀ hε2).choose else 0
  let N₀ : ℕ := max 1 (max N_large ((𝓶          2 R₀).sup N_of))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_large : N_large ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_sup : (𝓶          2 R₀).sup N_of ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hrn2 : 2 ≤ r n := (hr n).1
  have hrc : r n * (2 * n / r n) = 2 * n := Nat.mul_div_cancel' (hr n).2
  have hc1 : 1 ≤ 2 * n / r n := by
    by_contra h0
    have hz : 2 * n / r n = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [hz, mul_zero] at hrc
    omega
  have hdist : |avoidance (M n) / predicted (r n) - 1| ≤ ε / 2 := by
    by_cases hR : R₀ ≤ r n
    · exact hlarge n (r n) (2 * n / r n) hn_large hR hc1 hrc (M n) (hM n)
    · have hmem : r n ∈ 𝓶          2 R₀ := 𝔭.mpr              ⟨hrn2, lt_of_not_ge hR⟩
      have hNr : N_of (r n) ≤ n := le_trans (𝔮             hmem) hn_sup
      have hspec := (regime_fixed_r (r n) hrn2 hε2).choose_spec
      simp only [N_of, hrn2, ↓reduceDIte] at hNr
      exact hspec n (2 * n / r n) hNr hc1 hrc (M n) (hM n)
  rw [𝕙           ]
  linarith

end OMA.P_arxiv_2209_11319

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_11319.main :=
  OMA.P_arxiv_2209_11319.main_proof

