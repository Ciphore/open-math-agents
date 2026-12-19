import OMAStatements.S_arxiv_1904_06426
open Complex renaming ofRealHom → 𝓍,ofRealHom_eq_coe → 𝓎,ofReal → 𝓩,normSq_ofReal → 𝓶,ofReal_re → 𝓿,ofReal_im → 𝔀,star_def → 𝔄,re_ofNat → 𝔅,im_ofNat → 𝔇,conj_re → 𝔏,conj_im → 𝔐,ofReal_zero → 𝔰,mul_re → 𝔱,mul_im → 𝔲,ext → 𝔳
open Finset renaming mem_filter → 𝒜,univ → 𝒞,mem_univ → 𝒢,mem_singleton → 𝒥,disjoint_left → 𝒦,mem_union → 𝒪,prod_congr → 𝒬,mem_insert → 𝒯,prod_const → 𝒱,prod_union → 𝒲,card_union_of_disjoint → 𝒳,card_univ → 𝒸,sum_congr → 𝒻,sum_ite_eq' → 𝒾,sum_sub_distrib → 𝒿,sum_neg_distrib → 𝓀,prod_pow_eq_pow_sum → 𝓃,mul_sum → 𝓉,prod_insert → 𝓌,sum_union → 𝓏,sum_const → 𝓐,prod_pair → 𝓑,mem_range → 𝓒,prod_mul_distrib → 𝓔,sum_add_distrib → 𝓖,card_bij → 𝓗,card_singleton → 𝓘,card → 𝓙,sum_bij → 𝓚,range → 𝓳,induction_on → 𝓽,sum_attach → 𝔂,prod_empty → 𝔃,mem_image → 𝔊,mem_erase → 𝔍,card_pair → 𝔎,sum_pair → 𝔓,prod_pos → 𝔔,prod_bij → 𝔖,mem_Ioo → 𝔙,sum_range_id_mul_two → 𝔾,sum_le_sum → 𝕀,sum_filter → 𝕁,sum_eq_zero_iff_of_nonneg → 𝕂,sum_eq_zero → 𝕃,sum_apply → 𝕄,prod_subset → 𝕆,mem_attach → 𝕊,image → 𝕌,disjoint_filter → 𝕍,card_range → 𝕎,card_image_of_injective → 𝕏,card_erase_of_mem → 𝕐,add_sum_erase → 𝕒,Ioo → 𝕓
open Fintype renaming card_fin → 𝒵,linearIndependent_iff → 𝒽,not_linearIndependent_iff → 𝔯
open Function renaming Injective → 𝓹,Bijective → 𝔮
open Int renaming cast_ofNat → 𝓜,cast_one → 𝓧,cast_sub → 𝓺,cast_mul → 𝓻,cast_zero → 𝔞,cast_neg → 𝔡
open List renaming length_cons → 𝔘,zipWith → 𝔜,zipWith_cons_cons → 𝕖,reverse → 𝕗,map_reverse → 𝕘,map_cons → 𝕙,map_congr_left → 𝕚,cons_append → 𝕛
open Matrix renaming reindex → 𝒴,det_reindex_self → 𝓈,det_of_isUpperTriangular → 𝓣,mul_apply → 𝓦,det_transpose → 𝓸,det_diagonal → 𝓼,det_fin_two → 𝓾,map_apply → 𝔈,det_apply → 𝔉,diagonal → 𝔒,det_mul → 𝔗,transpose_apply → 𝔴,mulVec → 𝔵,exists_mulVec_eq_zero_iff → 𝔶,diagonal_mul → 𝔷,diagonal_apply → 𝔸,det_one → 𝔹
open Nat renaming le_sub_one_of_lt → 𝔁,pos_of_ne_zero → 𝔑,cast_lt → 𝔢
open Polynomial renaming coeff_C_mul → 𝒩,degreeLT → 𝒶,coeff_X_pow_mul' → 𝒷,coeff_sub → 𝒹,finsetSum_coeff → 𝓁,map_mul → 𝓅,coeff_X_pow → 𝓇,map_X → 𝓊,map_pow → 𝓋,coeff_smul → 𝓓,map_one → 𝓛,coeff_C_mul_X_pow → 𝓠,coeff_X_mul_zero → 𝓢,degreeLTEquiv → 𝓨,mem_degreeLT → 𝓪,degree_C_le → 𝓬,coeff_X_mul → 𝓭,coeff_zero → 𝓮,map_ofNat → 𝓯,coeff_map → 𝓰,coeff_add → 𝓱,map_neg → 𝓴,map_add → 𝓵,map_sub → 𝔣,map_prod → 𝔤,map_C → 𝔥,degree_sub_le → 𝔦,degree_prod_le → 𝔧,degree_mul_le → 𝔨,degree_X → 𝔩,coeff_eq_zero_of_natDegree_lt → 𝔪,coeff_eq_zero_of_degree_lt → 𝔫
open Rat renaming castHom → 𝓫,cast → 𝔬
open Real renaming sqrt → 𝒰,sqrt_sq_eq_abs → 𝓆,sqrt_sq → 𝓥,sqrt_pos → 𝓲,sq_sqrt → 𝓷,sqrt_div → 𝔛,sqrt_mul → 𝕔,sqrt_le_sqrt → 𝕕
open Set renaming range → 𝓂,range_comp → 𝔚


-- Problem: Weights, Weyl-equivariant maps and a rank conjecture
-- Upstream: formal-conjectures statements/arxiv-1904.06426.lean:0 (declaration OMA.S_arxiv_1904_06426.main)
-- Credit: @LiJiaHua1024
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators
open Polynomial Matrix Filter Topology
open OMA.S_arxiv_1904_06426

namespace Arxiv190406426Disproof

/-! ### Part 1: Type A_{n-1} root system (polymorphic in n ≥ 1) -/

section TypeA

variable (n : ℕ)

abbrev Idx : Type := { p : Fin n × Fin n // p.1 ≠ p.2 }

def H : Submodule ℝ (Fin n → ℝ) where
  carrier := { v | ∑ i : Fin n, v i = 0 }
  add_mem' {u v} hu hv := by
    change ∑ i : Fin n, (u i + v i) = 0
    rw [𝓖                     , show ∑ i, u i = 0 from hu, show ∑ i, v i = 0 from hv, add_zero]
  zero_mem' := by
    change ∑ i : Fin n, (0 : ℝ) = 0
    simp
  smul_mem' c {v} hv := by
    change ∑ i : Fin n, c * v i = 0
    rw [← 𝓉             , show ∑ i, v i = 0 from hv, mul_zero]

def dotPair : H n →ₗ[ℝ] H n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ∑ i : Fin n, u.1 i * v.1 i)
    (fun u₁ u₂ v => by simp only [Submodule.coe_add, Pi.add_apply, add_mul, 𝓖                     ])
    (fun c u v => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← 𝓉             ])
    (fun u v₁ v₂ => by simp only [Submodule.coe_add, Pi.add_apply, mul_add, 𝓖                     ])
    (fun c u v => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [𝓉             ]
      refine 𝒻                rfl fun i _ => ?_
      ring)

lemma dotPair_apply (u v : H n) : dotPair n u v = ∑ i : Fin n, u.1 i * v.1 i := rfl

lemma dotPair_symm (u v : H n) : dotPair n u v = dotPair n v u := by
  simp only [dotPair_apply, mul_comm]

lemma dotPair_self_eq_zero (u : H n) (hu : dotPair n u u = 0) : u = 0 := by
  ext i
  have hnn : ∀ j ∈ (𝒞           : Finset (Fin n)), 0 ≤ u.1 j * u.1 j := fun j _ => mul_self_nonneg _
  have hzero := (𝕂                                hnn).mp hu i (𝒢               i)
  exact mul_self_eq_zero.mp hzero

lemma dotPair_bijective : 𝔮                  (dotPair n) := by
  have hinj : 𝓹                  (dotPair n) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : dotPair n u u = 0 := by
      have := LinearMap.congr_fun hu u
      simpa using this
    exact dotPair_self_eq_zero n u h0
  have hfin : Module.finrank ℝ (H n) = Module.finrank ℝ (Module.Dual ℝ (H n)) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := H n)).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

instance instIsPerfPairDotPair : (dotPair n).IsPerfPair where
  bijective_left := dotPair_bijective n
  bijective_right := by
    have hflip : (dotPair n).flip = dotPair n := by
      ext u v
      exact dotPair_symm n v u
    rw [hflip]
    exact dotPair_bijective n

def rootVec (p : Idx n) : H n :=
  ⟨fun i => (if i = p.1.1 then (1 : ℝ) else 0) - (if i = p.1.2 then 1 else 0), by
    change ∑ i : Fin n, ((if i = p.1.1 then (1 : ℝ) else 0) - (if i = p.1.2 then 1 else 0)) = 0
    simp only [𝒿                     , 𝒾                 , 𝒢              , ↓reduceIte, sub_self]⟩

@[simp]
lemma dotPair_rootVec (p : Idx n) (v : H n) :
    dotPair n (rootVec n p) v = v.1 p.1.1 - v.1 p.1.2 := by
  simp only [dotPair_apply, rootVec, sub_mul, ite_mul, one_mul, zero_mul,
    𝒿                     , 𝒾                 , 𝒢              , ↓reduceIte]

@[simp]
lemma dotPair_self_rootVec (v : H n) (p : Idx n) :
    dotPair n v (rootVec n p) = v.1 p.1.1 - v.1 p.1.2 := by
  rw [dotPair_symm, dotPair_rootVec]

lemma rootVec_injective : 𝓹                  (rootVec n) := by
  intro p q hpq
  have h1 : (rootVec n p).1 p.1.1 = (rootVec n q).1 p.1.1 := congrArg (fun v : H n => v.1 p.1.1) hpq
  have h2 : (rootVec n p).1 p.1.2 = (rootVec n q).1 p.1.2 := congrArg (fun v : H n => v.1 p.1.2) hpq
  simp only [rootVec, ↓reduceIte, p.2.symm, p.2, sub_zero, zero_sub] at h1 h2
  have hp1 : p.1.1 = q.1.1 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h1
    split_ifs at h1 <;> norm_num at h1
  have hp2 : p.1.2 = q.1.2 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h2
    split_ifs at h2 <;> norm_num at h2
  exact Subtype.ext (Prod.ext hp1 hp2)

def pairPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Idx n) where
  toFun p := ⟨(σ p.1.1, σ p.1.2), fun h => p.2 (σ.injective h)⟩
  invFun p := ⟨(σ.symm p.1.1, σ.symm p.1.2), fun h => p.2 (σ.symm.injective h)⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma pairPerm_one : pairPerm n (1 : Equiv.Perm (Fin n)) = 1 := by
  ext p <;> rfl

lemma pairPerm_mul (σ τ : Equiv.Perm (Fin n)) :
    pairPerm n (σ * τ) = pairPerm n σ * pairPerm n τ := by
  ext p <;> rfl

lemma pairPerm_inv (σ : Equiv.Perm (Fin n)) : pairPerm n σ⁻¹ = (pairPerm n σ)⁻¹ := by
  ext p <;> rfl

def reflPerm (p : Idx n) : Equiv.Perm (Idx n) := pairPerm n (Equiv.swap p.1.1 p.1.2)

lemma reflectionPerm_root_eq (p q : Idx n) :
    rootVec n q - dotPair n (rootVec n q) (rootVec n p) • rootVec n p =
      rootVec n (reflPerm n p q) := by
  ext i
  rw [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dotPair_rootVec]
  change ((if i = q.1.1 then (1 : ℝ) else 0) - (if i = q.1.2 then 1 else 0)) -
      (((if q.1.1 = p.1.1 then 1 else 0) - (if q.1.1 = p.1.2 then 1 else 0)) -
        ((if q.1.2 = p.1.1 then 1 else 0) - (if q.1.2 = p.1.2 then 1 else 0))) *
        ((if i = p.1.1 then 1 else 0) - (if i = p.1.2 then 1 else 0)) =
    (if i = Equiv.swap p.1.1 p.1.2 q.1.1 then 1 else 0) -
      (if i = Equiv.swap p.1.1 p.1.2 q.1.2 then 1 else 0)
  have hp : p.1.1 ≠ p.1.2 := p.2
  have hswap (x : Fin n) :
      (if i = Equiv.swap p.1.1 p.1.2 x then (1 : ℝ) else 0) =
      (if i = x then 1 else 0) - ((if x = p.1.1 then 1 else 0) - (if x = p.1.2 then 1 else 0)) *
        ((if i = p.1.1 then 1 else 0) - (if i = p.1.2 then 1 else 0)) := by
    by_cases hx1 : x = p.1.1
    · subst hx1
      rw [Equiv.swap_apply_left]
      by_cases hi1 : i = p.1.1 <;> by_cases hi2 : i = p.1.2 <;>
        simp [hi1, hi2, hp, hp.symm]
    · by_cases hx2 : x = p.1.2
      · subst hx2
        rw [Equiv.swap_apply_right]
        by_cases hi1 : i = p.1.1 <;> by_cases hi2 : i = p.1.2 <;>
          simp [hi1, hi2, hp, hp.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        simp [hx1, hx2]
  rw [hswap q.1.1, hswap q.1.2]
  ring

def typeAPairing : RootPairing (Idx n) ℝ (H n) (H n) where
  toLinearMap := dotPair n
  isPerfPair_toLinearMap := instIsPerfPairDotPair n
  root := ⟨rootVec n, rootVec_injective n⟩
  coroot := ⟨rootVec n, rootVec_injective n⟩
  root_coroot_two p := by
    change dotPair n (rootVec n p) (rootVec n p) = 2
    rw [dotPair_rootVec]
    simp only [rootVec, ↓reduceIte, p.2, p.2.symm]
    ring
  reflectionPerm := reflPerm n
  reflectionPerm_root p q := by
    change rootVec n q - dotPair n (rootVec n q) (rootVec n p) • rootVec n p =
      rootVec n (reflPerm n p q)
    exact reflectionPerm_root_eq n p q
  reflectionPerm_coroot p q := by
    change rootVec n q - dotPair n (rootVec n p) (rootVec n q) • rootVec n p =
      rootVec n (reflPerm n p q)
    rw [dotPair_symm]
    exact reflectionPerm_root_eq n p q

lemma span_rootVec_eq_top [NeZero n] : Submodule.span ℝ (𝓂         (rootVec n)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i ∈ (𝒞           : Finset (Fin n)).attach,
      if h : i.1 ≠ 0 then v.1 i.1 • rootVec n ⟨(i.1, 0), h⟩ else 0 := by
    ext j
    simp only [Submodule.coe_sum, 𝕄               ]
    by_cases hj : j = 0
    · subst hj
      have hsum : ∑ i ∈ (𝒞           : Finset (Fin n)).attach,
          (if h : i.1 ≠ 0 then v.1 i.1 • rootVec n ⟨(i.1, 0), h⟩ else 0).1 0
          = ∑ i : Fin n, if i ≠ 0 then -v.1 i else 0 := by
        rw [← 𝔂                 (s := 𝒞          )]
        refine 𝒻                rfl fun i _ => ?_
        by_cases hi : i.1 ≠ 0
        · simp [hi, rootVec, hi.symm]
        · simp [hi]
      rw [hsum]
      have htot : ∑ i : Fin n, v.1 i = 0 := v.2
      have hsplit := 𝕒                    (𝒞           : Finset (Fin n)) (fun i => v.1 i)
        (𝒢               (0 : Fin n))
      have h1 : ∑ i : Fin n, (if i ≠ 0 then -v.1 i else 0) =
          - ∑ i ∈ 𝒞.erase           (0 : Fin n), v.1 i := by
        rw [← 𝓀                     , ← 𝕁                ]
        refine 𝒻                ?_ (fun _ _ => rfl)
        ext x
        simp
      rw [h1]
      linarith
    · have hsum : ∑ i ∈ (𝒞           : Finset (Fin n)).attach,
          (if h : i.1 ≠ 0 then v.1 i.1 • rootVec n ⟨(i.1, 0), h⟩ else 0).1 j
          = ∑ i : Fin n, if i = j then v.1 i else 0 := by
        rw [← 𝔂                 (s := 𝒞          )]
        refine 𝒻                rfl fun i _ => ?_
        by_cases hi : i.1 ≠ 0
        · by_cases hij : i.1 = j
          · subst hij
            simp [hi, rootVec]
          · simp [hi, hij, Ne.symm hij, hj, rootVec]
        · have hij : i.1 ≠ j := by
            push Not at hi
            rw [hi]
            exact Ne.symm hj
          simp [hi, hij]
      rw [hsum, 𝒾                 ]
      exact (if_pos (𝒢               j)).symm
  rw [hv]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i.1 ≠ 0
  · rw [dif_pos hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(i.1, 0), hi⟩, rfl⟩)
  · rw [dif_neg hi]
    exact Submodule.zero_mem _

instance instIsRootSystemTypeA [NeZero n] : (typeAPairing n).IsRootSystem where
  span_root_eq_top := span_rootVec_eq_top n
  span_coroot_eq_top := span_rootVec_eq_top n

instance instIsReducedTypeA : (typeAPairing n).IsReduced where
  eq_or_eq_neg p q hdep := by
    rw [𝔯                                ] at hdep
    rcases hdep with ⟨f, hsum, ⟨i₀, hi₀⟩⟩
    have hcomb : f 0 • rootVec n p + f 1 • rootVec n q = 0 := by
      simpa [Fin.sum_univ_two, typeAPairing] using hsum
    have h01 : f 0 ≠ 0 ∨ f 1 ≠ 0 := by
      fin_cases i₀
      · exact Or.inl hi₀
      · exact Or.inr hi₀
    have hcoeff : ∀ k : Fin n, f 0 * (rootVec n p).1 k + f 1 * (rootVec n q).1 k = 0 := by
      intro k
      have := congrArg (fun v : H n => v.1 k) hcomb
      simpa using this
    have hne : f 0 ≠ 0 ∧ f 1 ≠ 0 := by
      rcases h01 with h0 | h1
      · refine ⟨h0, fun h1 => ?_⟩
        have hp := hcoeff p.1.1
        simp [h1, rootVec, p.2] at hp
        exact h0 hp
      · refine ⟨fun h0 => ?_, h1⟩
        have hq := hcoeff q.1.1
        simp [h0, rootVec, q.2] at hq
        exact h1 hq
    have hmem1 : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 := by
      by_contra h
      push Not at h
      have hp := hcoeff p.1.1
      simp [rootVec, p.2, h.1, h.2] at hp
      exact hne.1 hp
    have hmem2 : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2 := by
      by_contra h
      push Not at h
      have hp := hcoeff p.1.2
      simp [rootVec, p.2.symm, h.1, h.2] at hp
      exact hne.1 hp
    rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
    · exact absurd (h11.trans h21.symm) p.2
    · left
      change rootVec n p = rootVec n q
      exact congrArg (rootVec n) (Subtype.ext (Prod.ext h11 h22))
    · right
      change rootVec n p = -rootVec n q
      ext k
      simp only [Submodule.coe_neg, Pi.neg_apply, rootVec, h12, h21]
      ring
    · exact absurd (h12.trans h22.symm) p.2

instance instIsCrystallographicTypeA : (typeAPairing n).IsCrystallographic where
  exists_value p q := by
    refine ⟨(if p.1.1 = q.1.1 then 1 else 0) - (if p.1.1 = q.1.2 then 1 else 0) -
      ((if p.1.2 = q.1.1 then 1 else 0) - (if p.1.2 = q.1.2 then 1 else 0)), ?_⟩
    change ((_ : ℤ) : ℝ) = dotPair n (rootVec n p) (rootVec n q)
    rw [dotPair_rootVec]
    simp only [rootVec, 𝓺           , Int.cast_ite, 𝓧           , 𝔞            ]

/-! ### Part 2: Regular coweight z, fundamental weight ω₁, Weyl group reduction -/

noncomputable def zVec : H n :=
  ⟨fun i => ((n : ℝ) - 1) / 2 - (i.val : ℝ), by
    change ∑ i : Fin n, (((n : ℝ) - 1) / 2 - (i.val : ℝ)) = 0
    rw [𝒿                     , 𝓐               , 𝒸               , 𝒵               , nsmul_eq_mul]
    have hsum : ∑ i : Fin n, (i.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat : (2 : ℕ) * ∑ i : Fin n, i.val = n * (n - 1) := by
        have h1 : ∑ i : Fin n, i.val = ∑ i ∈ 𝓳            n, i :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ => k) n
        rw [h1, mul_comm, 𝔾                          ]
      have hr : (2 : ℝ) * ∑ i : Fin n, (i.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rcases n with _ | m
        · simp
        · have := congrArg (fun k : ℕ => (k : ℝ)) hnat
          push_cast at this
          simpa using this
      linarith
    rw [hsum]
    ring⟩

lemma dotPair_rootVec_zVec (p : Idx n) :
    (typeAPairing n).toLinearMap ((typeAPairing n).root p) (zVec n) =
      (p.1.2.val : ℝ) - (p.1.1.val : ℝ) := by
  change dotPair n (rootVec n p) (zVec n) = (p.1.2.val : ℝ) - (p.1.1.val : ℝ)
  rw [dotPair_rootVec]
  simp only [zVec]
  ring

lemma root_zVec_ne_zero (p : Idx n) :
    (typeAPairing n).toLinearMap ((typeAPairing n).root p) (zVec n) ≠ 0 := by
  rw [dotPair_rootVec_zVec]
  intro h
  have hEq : (p.1.2.val : ℝ) = (p.1.1.val : ℝ) := sub_eq_zero.mp h
  exact p.2 (Fin.ext (Nat.cast_injective hEq).symm)

lemma root_zVec_pos_iff (p : Idx n) :
    0 < (typeAPairing n).toLinearMap ((typeAPairing n).root p) (zVec n) ↔ p.1.1 < p.1.2 := by
  rw [dotPair_rootVec_zVec, sub_pos, 𝔢          ]
  rfl

noncomputable def weightVec [NeZero n] : H n :=
  ⟨fun i => (if i = 0 then (1 : ℝ) else 0) - (1 : ℝ) / (n : ℝ), by
    change ∑ i : Fin n, ((if i = 0 then (1 : ℝ) else 0) - (1 : ℝ) / (n : ℝ)) = 0
    rw [𝒿                     , 𝒾                 , 𝓐               , 𝒸               ,
      𝒵               , nsmul_eq_mul]
    simp only [𝒢              , ↓reduceIte]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [hn]
    ring⟩

def mult [NeZero n] (p : Idx n) : ℕ := if p.1.1 = 0 then 1 else 0

lemma weight_coroot_eq_mult [NeZero n] (p : Idx n)
    (hp : 0 < (typeAPairing n).toLinearMap ((typeAPairing n).root p) (zVec n)) :
    (typeAPairing n).toLinearMap (weightVec n) ((typeAPairing n).coroot p) = (mult n p : ℝ) := by
  have hlt : p.1.1 < p.1.2 := (root_zVec_pos_iff n p).mp hp
  have hne2 : p.1.2 ≠ 0 := by
    intro h0
    rw [h0] at hlt
    exact Nat.not_lt_zero _ hlt
  change dotPair n (weightVec n) (rootVec n p) = (mult n p : ℝ)
  rw [dotPair_self_rootVec]
  simp only [weightVec, mult, hne2, ↓reduceIte]
  split_ifs <;> norm_num

lemma weylGroup_indexEquiv_eq_pairPerm (g : (typeAPairing n).weylGroup) :
    ∃ σ : Equiv.Perm (Fin n), g.val.indexEquiv = pairPerm n σ := by
  have hg : g.val ∈ (typeAPairing n).weylGroup := g.2
  change g.val ∈ Subgroup.closure (𝓂         (RootPairing.Equiv.reflection (typeAPairing n))) at hg
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ σ : Equiv.Perm (Fin n), x.indexEquiv = pairPerm n σ)
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨p, rfl⟩
    exact ⟨Equiv.swap p.1.1 p.1.2, RootPairing.Equiv.reflection_indexEquiv (typeAPairing n) p⟩
  · refine ⟨1, ?_⟩
    rw [pairPerm_one]
    exact RootPairing.Hom.indexEquiv_one (typeAPairing n)
  · rintro x y _ _ ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, ?_⟩
    rw [pairPerm_mul]
    apply Equiv.ext
    intro p
    have hm := congrFun (RootPairing.Hom.indexEquiv_mul (typeAPairing n) x.toHom y.toHom) p
    change (x.toHom * y.toHom).indexEquiv p = (pairPerm n σ * pairPerm n τ) p
    rw [hm]
    simp [hσ, hτ, Equiv.Perm.mul_apply]
  · rintro x _ ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    rw [pairPerm_inv]
    have hi := RootPairing.Equiv.indexEquiv_inv (P := typeAPairing n) x
    change (x⁻¹).toHom.indexEquiv = (pairPerm n σ)⁻¹
    rw [hi]
    exact congrArg Inv.inv hσ

noncomputable def vertexPoly (lift : Idx n → ℂ × ℂ) (k : Fin n) : Polynomial ℂ :=
  ∏ p ∈ 𝒞.filter           (fun p : Idx n => p.1.1 = k), (C (lift p).1 * X - C (lift p).2)

lemma column_eq_vertexPoly [NeZero n] (lift : Idx n → ℂ × ℂ) (g : (typeAPairing n).weylGroup)
    (σ : Equiv.Perm (Fin n)) (hσ : g.val.indexEquiv = pairPerm n σ) :
    column (typeAPairing n) (zVec n) (mult n) lift g = vertexPoly n lift (σ 0) := by
  unfold column vertexPoly
  have hsub : 𝒞.filter           (fun p : Idx n => p.1.1 = 0) ⊆
      𝒞.filter          
        (fun p : Idx n => 0 < (typeAPairing n).toLinearMap ((typeAPairing n).root p) (zVec n)) := by
    intro p hp
    simp only [𝒜                , 𝒢              , true_and] at hp ⊢
    rw [root_zVec_pos_iff, hp]
    have hne : p.1.2 ≠ 0 := by rw [← hp]; exact p.2.symm
    exact 𝔑                  (fun h => hne (Fin.ext h))
  rw [← 𝕆                  hsub]
  · refine 𝔖               (fun p _ => pairPerm n σ p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp ⊢
      change σ p.1.1 = σ 0
      rw [hp]
    · intro p₁ _ p₂ _ h
      exact (pairPerm n σ).injective h
    · intro q hq
      simp only [𝒜                , 𝒢              , true_and] at hq
      refine ⟨(pairPerm n σ).symm q, ?_, by simp⟩
      simp only [𝒜                , 𝒢              , true_and]
      change σ.symm q.1.1 = 0
      rw [hq, Equiv.symm_apply_apply]
    · intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp
      simp only [mult, hp, ↓reduceIte, pow_one, hσ]
  · intro p _ hp0
    simp only [𝒜                , 𝒢              , true_and] at hp0
    simp only [mult, hp0, ↓reduceIte, pow_zero]

lemma range_column_eq_range_vertexPoly [NeZero n] (lift : Idx n → ℂ × ℂ) :
    𝓂         (column (typeAPairing n) (zVec n) (mult n) lift) = 𝓂         (vertexPoly n lift) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    rcases weylGroup_indexEquiv_eq_pairPerm n g with ⟨σ, hσ⟩
    exact ⟨σ 0, (column_eq_vertexPoly n lift g σ hσ).symm⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk
      refine ⟨1, ?_⟩
      have h1 : (1 : (typeAPairing n).weylGroup).val.indexEquiv = pairPerm n 1 := by
        rw [pairPerm_one]
        exact RootPairing.Hom.indexEquiv_one (typeAPairing n)
      simpa using column_eq_vertexPoly n lift 1 1 h1
    · let p₀ : Idx n := ⟨(0, k), Ne.symm hk⟩
      let g : (typeAPairing n).weylGroup := RootPairing.weylGroup.ofIdx (typeAPairing n) p₀
      refine ⟨g, ?_⟩
      have hg : g.val.indexEquiv = pairPerm n (Equiv.swap 0 k) :=
        RootPairing.Equiv.reflection_indexEquiv (typeAPairing n) p₀
      simpa [Equiv.swap_apply_left] using column_eq_vertexPoly n lift g (Equiv.swap 0 k) hg

/-! ### Part 3: Coefficient matrix, collinear rank = n, singular matrix implies rank < n -/

noncomputable def coeffMatrix (lift : Idx n → ℂ × ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun k j => (vertexPoly n lift k).coeff j.val

lemma card_filter_fst_eq (k : Fin n) :
    (𝒞.filter           (fun p : Idx n => p.1.1 = k)).card = n - 1 := by
  have hbij : (𝒞.filter           (fun p : Idx n => p.1.1 = k)).card =
      (𝒞.erase           k : Finset (Fin n)).card := by
    refine 𝓗               (fun p _ => p.1.2) ?_ ?_ ?_
    · intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp
      exact 𝔍.mpr                ⟨by rw [← hp]; exact p.2.symm, 𝒢               _⟩
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [𝒜                , 𝒢              , true_and] at hp₁ hp₂
      exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h)
    · intro j hj
      rw [𝔍               ] at hj
      exact ⟨⟨(k, j), hj.1.symm⟩, by simp, rfl⟩
  rw [hbij, 𝕐                        (𝒢               k), 𝒸               , 𝒵               ]

lemma vertexPoly_mem_degreeLT [NeZero n] (lift : Idx n → ℂ × ℂ) (k : Fin n) :
    vertexPoly n lift k ∈ 𝒶                   ℂ n := by
  rw [𝓪                      ]
  have hpos : 0 < n := 𝔑                  (NeZero.ne n)
  unfold vertexPoly
  calc (∏ p ∈ 𝒞.filter           (fun p : Idx n => p.1.1 = k),
          (C (lift p).1 * X - C (lift p).2)).degree
      ≤ ∑ p ∈ 𝒞.filter           (fun p : Idx n => p.1.1 = k),
          (C (lift p).1 * X - C (lift p).2).degree := 𝔧                         _ _
    _ ≤ ∑ _p ∈ 𝒞.filter           (fun p : Idx n => p.1.1 = k), (1 : WithBot ℕ) := by
        refine 𝕀                 fun p _ => ?_
        calc (C (lift p).1 * X - C (lift p).2).degree
            ≤ max (C (lift p).1 * X).degree (C (lift p).2).degree := 𝔦                        _ _
          _ ≤ max ((C (lift p).1).degree + X.degree) (C (lift p).2).degree :=
              max_le_max_right _ (𝔨                        _ _)
          _ ≤ 1 := by
              refine max_le ?_ (𝓬.trans                      (by decide))
              calc (C (lift p).1).degree + X.degree
                  ≤ 0 + 1 := add_le_add 𝓬                      (by simp [𝔩                  ])
                _ = 1 := by norm_num
    _ = ((n - 1 : ℕ) : WithBot ℕ) := by
        rw [𝓐               , card_filter_fst_eq]
        exact nsmul_one (n - 1)
    _ < (n : WithBot ℕ) := by
        exact_mod_cast Nat.sub_lt hpos Nat.one_pos

lemma vertexPoly_collinear (k : Fin n) :
    vertexPoly n (collinearLift (typeAPairing n) (zVec n)) k =
      (-1 : Polynomial ℂ) ^ k.val * X ^ (n - 1 - k.val) := by
  unfold vertexPoly
  have hpart : 𝒞.filter           (fun p : Idx n => p.1.1 = k) =
      (𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ k < p.1.2)) ∪
      (𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ p.1.2 < k)) := by
    ext p
    simp only [𝒜                , 𝒢              , true_and, 𝒪               ]
    constructor
    · intro hp
      have hne : k ≠ p.1.2 := by rw [← hp]; exact p.2
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint
      (𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ k < p.1.2))
      (𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ p.1.2 < k)) := by
    rw [𝕍                     ]
    intro p _ h1 h2
    exact lt_asymm h1.2 h2.2
  rw [hpart, 𝒲                 hdisj]
  have hgt : ∏ p ∈ 𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ k < p.1.2),
      (C (collinearLift (typeAPairing n) (zVec n) p).1 * X -
        C (collinearLift (typeAPairing n) (zVec n) p).2)
      = X ^ (n - 1 - k.val) := by
    have hterm : ∀ p ∈ 𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ k < p.1.2),
        (C (collinearLift (typeAPairing n) (zVec n) p).1 * X -
          C (collinearLift (typeAPairing n) (zVec n) p).2) = X := by
      intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp
      have hpos : 0 < (typeAPairing n).toLinearMap ((typeAPairing n).root p) (zVec n) := by
        rw [root_zVec_pos_iff, hp.1]
        exact hp.2
      simp [collinearLift, hpos]
    rw [𝒬                 rfl hterm, 𝒱                ]
    congr 1
    have hcard : (𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ k < p.1.2)).card =
        (𝒞.filter           (fun j : Fin n => k < j)).card := by
      refine 𝓗               (fun p _ => p.1.2) ?_ ?_ ?_
      · intro p hp; simp only [𝒜                , 𝒢              , true_and] at hp ⊢; exact hp.2
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [𝒜                , 𝒢              , true_and] at hp₁ hp₂
        exact Subtype.ext (Prod.ext (hp₁.1.trans hp₂.1.symm) h)
      · intro j hj
        simp only [𝒜                , 𝒢              , true_and] at hj
        exact ⟨⟨(k, j), ne_of_lt hj⟩, by simp [hj], rfl⟩
    rw [hcard]
    have hcard2 : (𝒞.filter           (fun j : Fin n => k < j)).card =
        (𝕓          k.val n).card := by
      refine 𝓗               (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [𝒜                , 𝒢              , true_and] at hj
        exact 𝔙.mpr              ⟨hj, j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro m hm
        rw [𝔙             ] at hm
        exact ⟨⟨m, hm.2⟩, 𝒜.mpr                 ⟨𝒢               _, hm.1⟩, rfl⟩
    rw [hcard2, Nat.card_Ioo]
    omega
  have hlt : ∏ p ∈ 𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ p.1.2 < k),
      (C (collinearLift (typeAPairing n) (zVec n) p).1 * X -
        C (collinearLift (typeAPairing n) (zVec n) p).2)
      = (-1 : Polynomial ℂ) ^ k.val := by
    have hterm : ∀ p ∈ 𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ p.1.2 < k),
        (C (collinearLift (typeAPairing n) (zVec n) p).1 * X -
          C (collinearLift (typeAPairing n) (zVec n) p).2) = -1 := by
      intro p hp
      simp only [𝒜                , 𝒢              , true_and] at hp
      have hnpos : ¬ (0 < (typeAPairing n).toLinearMap ((typeAPairing n).root p) (zVec n)) := by
        rw [root_zVec_pos_iff, hp.1]
        exact not_lt.mpr (le_of_lt hp.2)
      simp [collinearLift, hnpos]
    rw [𝒬                 rfl hterm, 𝒱                ]
    congr 1
    have hcard : (𝒞.filter           (fun p : Idx n => p.1.1 = k ∧ p.1.2 < k)).card =
        (𝓳            k.val).card := by
      refine 𝓗               (fun p _ => p.1.2.val) ?_ ?_ ?_
      · intro p hp
        simp only [𝒜                , 𝒢              , true_and] at hp
        exact 𝓒.mpr                hp.2
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [𝒜                , 𝒢              , true_and] at hp₁ hp₂
        exact Subtype.ext (Prod.ext (hp₁.1.trans hp₂.1.symm) (Fin.ext h))
      · intro m hm
        rw [𝓒               ] at hm
        exact ⟨⟨(k, ⟨m, lt_trans hm k.isLt⟩), ne_of_gt hm⟩,
          𝒜.mpr                 ⟨𝒢               _, rfl, hm⟩, rfl⟩
    rw [hcard, 𝕎                ]
  rw [hgt, hlt, mul_comm]

lemma collinearRank_eq_n [NeZero n] :
    columnRank (typeAPairing n) (zVec n) (mult n) (collinearLift (typeAPairing n) (zVec n)) = n := by
  unfold columnRank
  rw [range_column_eq_range_vertexPoly]
  have hli : LinearIndependent ℂ (vertexPoly n (collinearLift (typeAPairing n) (zVec n))) := by
    rw [𝒽                            ]
    intro f hf k
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (n - 1 - k.val)) hf
    rw [𝓁                         , 𝓮                    ] at hcoeff
    have hsingle : ∀ i : Fin n,
        (f i • vertexPoly n (collinearLift (typeAPairing n) (zVec n)) i).coeff (n - 1 - k.val) =
          if i = k then f k * (-1 : ℂ) ^ k.val else 0 := by
      intro i
      rw [vertexPoly_collinear n i, 𝓓                    , smul_eq_mul]
      have hpow : ((-1 : Polynomial ℂ) ^ i.val * X ^ (n - 1 - i.val)).coeff (n - 1 - k.val) =
          if n - 1 - k.val = n - 1 - i.val then (-1 : ℂ) ^ i.val else 0 := by
        rw [show (-1 : Polynomial ℂ) ^ i.val = C ((-1 : ℂ) ^ i.val) by simp,
          𝓠                           ]
      rw [hpow]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : n - 1 - k.val ≠ n - 1 - i.val := by
          intro h
          have hi : i.val ≤ n - 1 := 𝔁                    i.isLt
          have hk : k.val ≤ n - 1 := 𝔁                    k.isLt
          exact hik (Fin.ext (by omega))
        simp [hik, hne]
    simp_rw [hsingle] at hcoeff
    rw [𝒾                 ] at hcoeff
    simp only [𝒢              , ↓reduceIte] at hcoeff
    have hpow_ne : (-1 : ℂ) ^ k.val ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hcoeff).resolve_right hpow_ne
  rw [finrank_span_eq_card hli, 𝒵               ]

lemma columnRank_lt_of_det_eq_zero [NeZero n] (lift : Idx n → ℂ × ℂ)
    (hdet : (coeffMatrix n lift).det = 0) :
    columnRank (typeAPairing n) (zVec n) (mult n) lift < n := by
  unfold columnRank
  rw [range_column_eq_range_vertexPoly]
  have hdetT : (coeffMatrix n lift)ᵀ.det = 0 := by rw [𝓸                   , hdet]
  obtain ⟨v, hv_ne, hv_mul⟩ := 𝔶.mpr                                hdetT
  have hlin : ∑ k : Fin n, v k • vertexPoly n lift k = 0 := by
    ext m
    rw [𝓁                         , 𝓮                    ]
    by_cases hm : m < n
    · have hrow := congrFun hv_mul ⟨m, hm⟩
      simp only [𝔵            , dotProduct, 𝔴                     , Pi.zero_apply, coeffMatrix] at hrow
      simpa only [𝓓                    , smul_eq_mul, mul_comm] using hrow
    · refine 𝕃                  fun k _ => ?_
      rw [𝓓                    , smul_eq_mul]
      have hdeg := vertexPoly_mem_degreeLT n lift k
      rw [𝓪                      ] at hdeg
      have h0 : (vertexPoly n lift k).coeff m = 0 :=
        𝔫                                     (lt_of_lt_of_le hdeg (by exact_mod_cast le_of_not_gt hm))
      rw [h0, mul_zero]
  have hnotli : ¬ LinearIndependent ℂ (vertexPoly n lift) := by
    intro hli
    have hzero := 𝒽.mp                             hli v hlin
    exact hv_ne (funext hzero)
  have hle : Module.finrank ℂ (Submodule.span ℂ (𝓂         (vertexPoly n lift))) ≤ n := by
    have hsub : Submodule.span ℂ (𝓂         (vertexPoly n lift)) ≤ 𝒶                   ℂ n := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact vertexPoly_mem_degreeLT n lift k
    calc Module.finrank ℂ (Submodule.span ℂ (𝓂         (vertexPoly n lift)))
        ≤ Module.finrank ℂ (𝒶                   ℂ n) := Submodule.finrank_mono hsub
      _ = n := by
          rw [LinearEquiv.finrank_eq (𝓨                        ℂ n), Module.finrank_fin_fun]
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hnotli
  let e : 𝒶                   ℂ n ≃ₗ[ℂ] (Fin n → ℂ) := 𝓨                        ℂ n
  let vec : Fin n → (Fin n → ℂ) := fun k => e ⟨vertexPoly n lift k, vertexPoly_mem_degreeLT n lift k⟩
  have hspan_top : Submodule.span ℂ (𝓂         vec) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    have himg : Submodule.span ℂ (𝓂         vec) =
        (Submodule.span ℂ (𝓂         (fun k => (⟨vertexPoly n lift k, vertexPoly_mem_degreeLT n lift k⟩ :
          𝒶                   ℂ n)))).map e.toLinearMap := by
      rw [Submodule.map_span, ← 𝔚             ]
      rfl
    rw [himg, LinearEquiv.finrank_map_eq]
    have himg2 : (Submodule.span ℂ (𝓂         (fun k =>
        (⟨vertexPoly n lift k, vertexPoly_mem_degreeLT n lift k⟩ : 𝒶                   ℂ n)))).map
        (𝒶                   ℂ n).subtype =
        Submodule.span ℂ (𝓂         (vertexPoly n lift)) := by
      rw [Submodule.map_span, ← 𝔚             ]
      rfl
    rw [← himg2, Submodule.finrank_map_subtype_eq] at heq
    exact heq
  have hli_vec : LinearIndependent ℂ vec :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_top.symm)
      (by rw [𝒵               , Module.finrank_fin_fun])
  rw [𝒽                            ]
  intro f hf
  refine 𝒽.mp                             hli_vec f ?_
  have h0 : ∑ k : Fin n, f k • (⟨vertexPoly n lift k, vertexPoly_mem_degreeLT n lift k⟩ :
      𝒶                   ℂ n) = 0 := by
    apply Subtype.ext
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hf
  have he0 := congrArg e h0
  rw [map_sum, map_zero] at he0
  simpa only [vec, map_smul] using he0

end TypeA

/-! ### Part 4: Pure integer recurrence & exact rational block-triangular determinant -/

def polyMulInt (p : List ℤ) (u v : ℤ) : List ℤ :=
  let a := (0 :: p).map (fun c => u * c)
  let b := (p ++ [0]).map (fun c => -(v * c))
  𝔜            (· + ·) a b

def polyPowMulInt (p : List ℤ) (u v : ℤ) : ℕ → List ℤ
  | 0 => p
  | k + 1 => polyPowMulInt (polyMulInt p u v) u v k

def pAList : List ℤ :=
  polyPowMulInt (polyMulInt (polyPowMulInt [1] 15 1 45) 13 (-15)) 5 9 30

def pBList : List ℤ :=
  polyPowMulInt (polyMulInt (polyPowMulInt [1] 10 3 45) 15 13) 1 1 30

def elimLeftList (c0 c1 c2 : ℤ) : ℕ → List ℤ → List ℤ
  | 0, l => l
  | k + 1, x0 :: x1 :: x2 :: rest =>
      elimLeftList c0 c1 c2 k ((c0 * x1 - x0 * c1) :: (c0 * x2 - x0 * c2) :: rest.map (c0 * ·))
  | _ + 1, l => l

def elimRightRev (d2 d1 d0 : ℤ) : ℕ → List ℤ → List ℤ
  | 0, l => l
  | k + 1, x0 :: x1 :: x2 :: rest =>
      elimRightRev d2 d1 d0 k ((d2 * x1 - x0 * d1) :: (d2 * x2 - x0 * d0) :: rest.map (d2 * ·))
  | _ + 1, l => l

def reducePairInt (p : List ℤ) : ℤ × ℤ :=
  let l1 := elimLeftList 150 55 3 45 p
  let l2 := (elimRightRev 9 14 5 30 l1.reverse).reverse
  match l2 with
  | [v0, v1] => (v0, v1)
  | _ => (0, 0)

def det2Int : ℤ :=
  let a := reducePairInt pAList
  let b := reducePairInt pBList
  a.1 * b.2 - a.2 * b.1

lemma det2Int_eq : det2Int =
    (reducePairInt pAList).1 * (reducePairInt pBList).2 -
    (reducePairInt pAList).2 * (reducePairInt pBList).1 := rfl

set_option maxRecDepth 8192 in
lemma det2Int_neg : det2Int < 0 := by decide

set_option maxRecDepth 8192 in
lemma pAList_len : pAList.length = 77 := by decide

set_option maxRecDepth 8192 in
lemma pBList_len : pBList.length = 77 := by decide

noncomputable def listToPoly : List ℤ → Polynomial ℚ
  | [] => 0
  | c :: rest => C (c : ℚ) + X * listToPoly rest

lemma listToPoly_map_mul (c : ℤ) (l : List ℤ) :
    listToPoly (l.map (c * ·)) = C (c : ℚ) * listToPoly l := by
  induction l with
  | nil => simp [listToPoly]
  | cons x xs ih =>
    simp only [𝕙            , listToPoly, ih, 𝓻           , map_mul]
    ring

lemma listToPoly_append_zero (l : List ℤ) : listToPoly (l ++ [0]) = listToPoly l := by
  induction l with
  | nil => simp [listToPoly]
  | cons x xs ih => simp [listToPoly, ih]

lemma listToPoly_zipWith_add (l₁ l₂ : List ℤ) (h : l₁.length = l₂.length) :
    listToPoly (𝔜            (· + ·) l₁ l₂) = listToPoly l₁ + listToPoly l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [listToPoly]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [𝔘               , Nat.succ.injEq] at h
      simp only [𝕖                     , listToPoly, ih ys h, Int.cast_add, map_add]
      ring

lemma listToPoly_polyMulInt (l : List ℤ) (u v : ℤ) :
    listToPoly (polyMulInt l u v) = listToPoly l * (C (u : ℚ) * X - C (v : ℚ)) := by
  unfold polyMulInt
  rw [listToPoly_zipWith_add]
  · have h1 : listToPoly ((0 :: l).map (fun c => u * c)) = C (u : ℚ) * X * listToPoly l := by
      rw [listToPoly_map_mul]
      simp only [listToPoly, 𝔞            , map_zero, zero_add]
      ring
    have h2 : listToPoly ((l ++ [0]).map (fun c => -(v * c))) = -(C (v : ℚ) * listToPoly l) := by
      have heq : (l ++ [0]).map (fun c => -(v * c)) = (l ++ [0]).map ((-v) * ·) := by
        refine 𝕚                   fun c _ => by ring
      rw [heq, listToPoly_map_mul, listToPoly_append_zero]
      simp only [𝔡           , map_neg]
      ring
    rw [h1, h2]
    ring
  · simp

lemma listToPoly_polyPowMulInt (l : List ℤ) (u v : ℤ) (k : ℕ) :
    listToPoly (polyPowMulInt l u v k) = listToPoly l * (C (u : ℚ) * X - C (v : ℚ)) ^ k := by
  induction k generalizing l with
  | zero => simp [polyPowMulInt]
  | succ k ih =>
    simp only [polyPowMulInt, ih, listToPoly_polyMulInt]
    ring

noncomputable def qLowPoly : Polynomial ℚ := C 150 + C 55 * X + C 3 * X ^ 2
noncomputable def qHighPoly : Polynomial ℚ := C 5 + C 14 * X + C 9 * X ^ 2
noncomputable def pAPoly : Polynomial ℚ :=
  (C 15 * X - C 1) ^ 45 * (C 13 * X - C (-15)) * (C 5 * X - C 9) ^ 30
noncomputable def pBPoly : Polynomial ℚ :=
  (C 10 * X - C 3) ^ 45 * (C 15 * X - C 13) * (C 1 * X - C 1) ^ 30

lemma listToPoly_pAList : listToPoly pAList = pAPoly := by
  unfold pAList pAPoly
  rw [listToPoly_polyPowMulInt, listToPoly_polyMulInt, listToPoly_polyPowMulInt]
  simp only [listToPoly, 𝓧           , map_one, mul_zero, add_zero, one_mul]
  norm_num

lemma listToPoly_pBList : listToPoly pBList = pBPoly := by
  unfold pBList pBPoly
  rw [listToPoly_polyPowMulInt, listToPoly_polyMulInt, listToPoly_polyPowMulInt]
  simp only [listToPoly, 𝓧           , map_one, mul_zero, add_zero, one_mul]
  norm_num

lemma elimLeftList_spec (c0 c1 c2 : ℤ) (m : ℕ) (l : List ℤ) (hlen : m + 2 ≤ l.length) :
    (elimLeftList c0 c1 c2 m l).length + m = l.length ∧
    ∃ α : Fin m → ℚ,
      X ^ m * listToPoly (elimLeftList c0 c1 c2 m l) =
        C ((c0 : ℚ) ^ m) * listToPoly l -
          ∑ k : Fin m, C (α k) * X ^ k.val * (C (c0 : ℚ) + C (c1 : ℚ) * X + C (c2 : ℚ) * X ^ 2) := by
  induction m generalizing l with
  | zero =>
    refine ⟨by simp [elimLeftList], fun k => Fin.elim0 k, by simp [elimLeftList]⟩
  | succ m ih =>
    rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · let l' : List ℤ := (c0 * x1 - x0 * c1) :: (c0 * x2 - x0 * c2) :: rest.map (c0 * ·)
      have hl' : l'.length = rest.length + 2 := by simp [l']
      have hlen' : m + 2 ≤ l'.length := by simp [l'] at hlen ⊢; omega
      obtain ⟨hL, α', hpoly'⟩ := ih l' hlen'
      have hlen_goal : (elimLeftList c0 c1 c2 (m + 1) (x0 :: x1 :: x2 :: rest)).length + (m + 1) =
          (x0 :: x1 :: x2 :: rest).length := by
        change (elimLeftList c0 c1 c2 m l').length + (m + 1) = rest.length + 3
        omega
      refine ⟨hlen_goal, ?_⟩
      have hstep : X * listToPoly l' =
          C (c0 : ℚ) * listToPoly (x0 :: x1 :: x2 :: rest) -
            C (x0 : ℚ) * (C (c0 : ℚ) + C (c1 : ℚ) * X + C (c2 : ℚ) * X ^ 2) := by
        simp only [l', listToPoly, listToPoly_map_mul, 𝓺           , 𝓻           , map_sub, map_mul]
        ring
      refine ⟨Fin.cons ((c0 : ℚ) ^ m * (x0 : ℚ)) α', ?_⟩
      change X ^ (m + 1) * listToPoly (elimLeftList c0 c1 c2 m l') = _
      have hpow_eq : X ^ (m + 1) * listToPoly (elimLeftList c0 c1 c2 m l') =
          X * (X ^ m * listToPoly (elimLeftList c0 c1 c2 m l')) := by rw [pow_succ]; ring
      rw [hpow_eq, hpoly', mul_sub, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
      have hmul : X * (C ((c0 : ℚ) ^ m) * listToPoly l') = C ((c0 : ℚ) ^ m) * (X * listToPoly l') := by ring
      rw [hmul, hstep, 𝓉             ]
      have hsum : ∑ i : Fin m, X * (C (α' i) * X ^ i.val * (C (c0 : ℚ) + C (c1 : ℚ) * X + C (c2 : ℚ) * X ^ 2)) =
          ∑ i : Fin m, C (α' i) * X ^ (i.val + 1) * (C (c0 : ℚ) + C (c1 : ℚ) * X + C (c2 : ℚ) * X ^ 2) := by
        refine 𝒻                rfl fun i _ => ?_
        rw [pow_succ]
        ring
      rw [hsum]
      simp only [pow_succ, map_mul]
      ring

lemma listToPoly_reverse_step (l : List ℤ) (a : ℤ) :
    listToPoly (l ++ [a]) = listToPoly l + C (a : ℚ) * X ^ l.length := by
  induction l with
  | nil => simp [listToPoly]
  | cons x xs ih =>
    simp only [𝕛               , listToPoly, ih, 𝔘               , pow_succ]
    ring

lemma elimRightRev_spec (d2 d1 d0 : ℤ) (m : ℕ) (l : List ℤ) (hlen : m + 2 ≤ l.length) :
    (elimRightRev d2 d1 d0 m l.reverse).reverse.length + m = l.length ∧
    ∃ β : Fin m → ℚ,
      listToPoly (elimRightRev d2 d1 d0 m l.reverse).reverse =
        C ((d2 : ℚ) ^ m) * listToPoly l -
          ∑ j : Fin m, C (β j) * X ^ (l.length - m - 2 + j.val) *
            (C (d0 : ℚ) + C (d1 : ℚ) * X + C (d2 : ℚ) * X ^ 2) := by
  induction m generalizing l with
  | zero =>
    refine ⟨by simp [elimRightRev], fun j => Fin.elim0 j, by simp [elimRightRev]⟩
  | succ m ih =>
    have hrev : m + 3 ≤ l.reverse.length := by simpa using hlen
    rcases hr : l.reverse with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
    · rw [hr] at hrev; simp at hrev
    · rw [hr] at hrev; simp at hrev
    · rw [hr] at hrev; simp at hrev
    · have hl_eq : l = rest.reverse ++ [x2, x1, x0] := by
        have := congrArg 𝕗            hr
        simpa using this
      let l' : List ℤ := rest.reverse.map (d2 * ·) ++ [d2 * x2 - x0 * d0, d2 * x1 - x0 * d1]
      have hl'_rev : l'.reverse = (d2 * x1 - x0 * d1) :: (d2 * x2 - x0 * d0) :: rest.map (d2 * ·) := by
        simp [l', 𝕘               ]
      have hl'_len : l'.length = rest.length + 2 := by simp [l']
      have hl_len : l.length = rest.length + 3 := by rw [hl_eq]; simp
      have hlen' : m + 2 ≤ l'.length := by omega
      obtain ⟨hL, β', hpoly'⟩ := ih l' hlen'
      have hstep : listToPoly l' =
          C (d2 : ℚ) * listToPoly l -
            C (x0 : ℚ) * X ^ rest.length * (C (d0 : ℚ) + C (d1 : ℚ) * X + C (d2 : ℚ) * X ^ 2) := by
        rw [hl_eq]
        have h1 : listToPoly (rest.reverse ++ [x2, x1, x0]) =
            listToPoly rest.reverse + C (x2 : ℚ) * X ^ rest.length +
              C (x1 : ℚ) * X ^ (rest.length + 1) + C (x0 : ℚ) * X ^ (rest.length + 2) := by
          have ha : rest.reverse ++ [x2, x1, x0] = ((rest.reverse ++ [x2]) ++ [x1]) ++ [x0] := by simp
          rw [ha, listToPoly_reverse_step, listToPoly_reverse_step, listToPoly_reverse_step]
          simp [add_assoc]
        have h2 : listToPoly l' =
            C (d2 : ℚ) * listToPoly rest.reverse + C ((d2 * x2 - x0 * d0 : ℤ) : ℚ) * X ^ rest.length +
              C ((d2 * x1 - x0 * d1 : ℤ) : ℚ) * X ^ (rest.length + 1) := by
          have ha : l' = (rest.reverse.map (d2 * ·) ++ [d2 * x2 - x0 * d0]) ++ [d2 * x1 - x0 * d1] := by
            simp [l']
          rw [ha, listToPoly_reverse_step, listToPoly_reverse_step, listToPoly_map_mul]
          simp [add_assoc]
        rw [h1, h2]
        simp only [𝓺           , 𝓻           , map_sub, map_mul, pow_succ]
        ring
      have helim : elimRightRev d2 d1 d0 (m + 1) (x0 :: x1 :: x2 :: rest) =
          elimRightRev d2 d1 d0 m l'.reverse := by
        rw [elimRightRev, hl'_rev]
      rw [helim]
      refine ⟨by omega, ?_⟩
      refine ⟨Fin.snoc β' ((d2 : ℚ) ^ m * (x0 : ℚ)), ?_⟩
      rw [hpoly', hstep, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      have hexp1 : ∀ j : Fin m, l'.length - m - 2 + j.val = l.length - (m + 1) - 2 + j.val := by
        intro j; omega
      have hexp2 : l.length - (m + 1) - 2 + m = rest.length := by omega
      simp_rw [hexp1, hexp2]
      simp only [pow_succ, map_mul]
      ring

lemma reducePairInt_spec (l : List ℤ) (hl : l.length = 77) :
    ∃ (α : Fin 45 → ℚ) (β : Fin 30 → ℚ),
      C ((reducePairInt l).1 : ℚ) * X ^ 45 + C ((reducePairInt l).2 : ℚ) * X ^ 46 =
        C ((150 : ℚ) ^ 45 * (9 : ℚ) ^ 30) * listToPoly l -
          ∑ k : Fin 45, C (α k) * X ^ k.val * qLowPoly -
          ∑ j : Fin 30, C (β j) * X ^ (45 + j.val) * qHighPoly := by
  obtain ⟨hL1, α1, hpoly1⟩ := elimLeftList_spec 150 55 3 45 l (by omega)
  let l1 := elimLeftList 150 55 3 45 l
  have hl1 : l1.length = 32 := by
    have : l1.length + 45 = l.length := hL1
    omega
  obtain ⟨hL2, β1, hpoly2⟩ := elimRightRev_spec 9 14 5 30 l1 (by omega)
  let l2 := (elimRightRev 9 14 5 30 l1.reverse).reverse
  have hl2 : l2.length = 2 := by
    have : l2.length + 30 = l1.length := hL2
    omega
  rcases h2 : l2 with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩
  · rw [h2] at hl2; simp at hl2
  · rw [h2] at hl2; simp at hl2
  · have hpair : reducePairInt l = (v0, v1) := by
      unfold reducePairInt
      dsimp only
      rw [show (elimRightRev 9 14 5 30 (elimLeftList 150 55 3 45 l).reverse).reverse = [v0, v1] from h2]
    rw [hpair]
    refine ⟨fun k => (9 : ℚ) ^ 30 * α1 k, β1, ?_⟩
    have hX : X ^ 45 * listToPoly l2 = C (v0 : ℚ) * X ^ 45 + C (v1 : ℚ) * X ^ 46 := by
      rw [h2]
      simp only [listToPoly, mul_zero, add_zero]
      ring
    rw [← hX]
    change X ^ 45 * listToPoly l2 = _
    rw [hpoly2, mul_sub]
    have hpoly2' : X ^ 45 * (C (((9 : ℤ) : ℚ) ^ 30) * listToPoly l1) =
        C ((9 : ℚ) ^ 30) * (X ^ 45 * listToPoly l1) := by
      rw [𝓜             ]
      ring
    rw [hpoly2', hpoly1, mul_sub, 𝓉             , 𝓉             ]
    have hsum1 : ∑ k : Fin 45, C ((9 : ℚ) ^ 30) *
        (C (α1 k) * X ^ k.val * (C ((150 : ℤ) : ℚ) + C ((55 : ℤ) : ℚ) * X + C ((3 : ℤ) : ℚ) * X ^ 2)) =
        ∑ k : Fin 45, C ((9 : ℚ) ^ 30 * α1 k) * X ^ k.val * qLowPoly := by
      refine 𝒻                rfl fun k _ => ?_
      simp only [qLowPoly, map_mul, 𝓜             ]
      ring
    have hsum2 : ∑ j : Fin 30, X ^ 45 *
        (C (β1 j) * X ^ (l1.length - 30 - 2 + j.val) *
          (C ((5 : ℤ) : ℚ) + C ((14 : ℤ) : ℚ) * X + C ((9 : ℤ) : ℚ) * X ^ 2)) =
        ∑ j : Fin 30, C (β1 j) * X ^ (45 + j.val) * qHighPoly := by
      refine 𝒻                rfl fun j _ => ?_
      have hexp : l1.length - 30 - 2 + j.val = j.val := by omega
      rw [hexp, pow_add]
      simp only [qHighPoly, 𝓜             ]
      ring
    rw [hsum1, hsum2]
    simp only [map_mul, 𝓜             ]
    ring
  · rw [h2] at hl2; simp at hl2

noncomputable def ratRowPoly (k : Fin 77) : Polynomial ℚ :=
  if k.val < 45 then (-1 : Polynomial ℚ) ^ (74 - k.val) * X ^ k.val * qLowPoly
  else if k.val = 45 then pAPoly
  else if k.val = 46 then pBPoly
  else (-1 : Polynomial ℚ) ^ (29 - (k.val - 47)) * X ^ (k.val - 2) * qHighPoly

noncomputable def R : Matrix (Fin 77) (Fin 77) ℚ :=
  fun k j => (ratRowPoly k).coeff j.val

lemma finset_image_eq_univ_fin2 {α : Type*} [Fintype α] (f : α → Fin 2)
    (h0 : ∃ a, f a = 0) (h1 : ∃ a, f a = 1) :
    𝕌            f 𝒞           = 𝒞           := by
  ext x
  simp only [𝔊               , 𝒢              , true_and, iff_true]
  fin_cases x
  · exact h0
  · exact h1

lemma R_det_pos : 0 < R.det := by
  obtain ⟨αA, βA, hA⟩ := reducePairInt_spec pAList pAList_len
  obtain ⟨αB, βB, hB⟩ := reducePairInt_spec pBList pBList_len
  rw [listToPoly_pAList] at hA
  rw [listToPoly_pBList] at hB
  let sc : ℚ := (150 : ℚ) ^ 45 * (9 : ℚ) ^ 30
  have hsc_pos : 0 < sc := by positivity
  let E : Matrix (Fin 77) (Fin 77) ℚ := fun i j =>
    if hi : i.val = 45 then
      if j.val = 45 then sc
      else if hj1 : j.val < 45 then -((-1 : ℚ) ^ (74 - j.val) * αA ⟨j.val, hj1⟩)
      else if hj2 : 47 ≤ j.val then -((-1 : ℚ) ^ (29 - (j.val - 47)) * βA ⟨j.val - 47, by omega⟩)
      else 0
    else if i.val = 46 then
      if j.val = 46 then sc
      else if hj1 : j.val < 45 then -((-1 : ℚ) ^ (74 - j.val) * αB ⟨j.val, hj1⟩)
      else if hj2 : 47 ≤ j.val then -((-1 : ℚ) ^ (29 - (j.val - 47)) * βB ⟨j.val - 47, by omega⟩)
      else 0
    else if i = j then 1 else 0
  let blk0 : Fin 77 → Fin 2 := fun i => if i.val = 45 ∨ i.val = 46 then 0 else 1
  have hE_bt : E.BlockTriangular blk0 := by
    intro i j hij
    have hi : ¬(i.val = 45 ∨ i.val = 46) := by
      by_contra h
      simp [blk0, h] at hij
    have hj : j.val = 45 ∨ j.val = 46 := by
      by_contra h
      simp [blk0, h, hi] at hij
    have hne : i ≠ j := by
      intro h; subst h; exact hi hj
    simp only [E]
    have hi1 : i.val ≠ 45 := fun h => hi (Or.inl h)
    have hi2 : i.val ≠ 46 := fun h => hi (Or.inr h)
    simp [hi1, hi2, hne]
  have hE_det : E.det = sc ^ 2 := by
    rw [hE_bt.det, finset_image_eq_univ_fin2 blk0 ⟨⟨45, by omega⟩, by simp [blk0]⟩
      ⟨⟨0, by omega⟩, by simp [blk0]⟩, Fin.prod_univ_two]
    have hdet1 : (E.toSquareBlock blk0 1).det = 1 := by
      have hid : E.toSquareBlock blk0 1 = 1 := by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        have hi' : ¬(i.val = 45 ∨ i.val = 46) := by
          simp only [blk0] at hi
          by_contra h; simp [h] at hi
        have hi1 : i.val ≠ 45 := fun h => hi' (Or.inl h)
        have hi2 : i.val ≠ 46 := fun h => hi' (Or.inr h)
        change E i j = if (⟨i, hi⟩ : { a // blk0 a = 1 }) = ⟨j, hj⟩ then 1 else 0
        simp only [Subtype.mk.injEq, E, hi1, hi2, ↓reduceDIte, ↓reduceIte]
      rw [hid, 𝔹             ]
    have hdet0 : (E.toSquareBlock blk0 0).det = sc ^ 2 := by
      let e2 : Fin 2 ≃ { i : Fin 77 // blk0 i = 0 } :=
        { toFun := fun t => if t = 0 then ⟨⟨45, by omega⟩, by simp [blk0]⟩ else ⟨⟨46, by omega⟩, by simp [blk0]⟩
          invFun := fun i => if i.1.val = 45 then 0 else 1
          left_inv := fun t => by fin_cases t <;> simp
          right_inv := fun ⟨i, hi⟩ => by
            simp only [blk0] at hi
            have h4546 : i.val = 45 ∨ i.val = 46 := by
              by_contra h; simp [h] at hi
            rcases h4546 with h | h <;> ext <;> simp [h] }
      rw [← 𝓈                       e2.symm, 𝓾                 ]
      have h00 : (𝒴              e2.symm e2.symm (E.toSquareBlock blk0 0)) 0 0 = sc := by
        change E ⟨45, by omega⟩ ⟨45, by omega⟩ = sc; simp [E]
      have h11 : (𝒴              e2.symm e2.symm (E.toSquareBlock blk0 0)) 1 1 = sc := by
        change E ⟨46, by omega⟩ ⟨46, by omega⟩ = sc; simp [E]
      have h01 : (𝒴              e2.symm e2.symm (E.toSquareBlock blk0 0)) 0 1 = 0 := by
        change E ⟨45, by omega⟩ ⟨46, by omega⟩ = 0; simp [E]
      have h10 : (𝒴              e2.symm e2.symm (E.toSquareBlock blk0 0)) 1 0 = 0 := by
        change E ⟨46, by omega⟩ ⟨45, by omega⟩ = 0; simp [E]
      rw [h00, h11, h01, h10]
      ring
    rw [hdet0, hdet1, mul_one]
  have hER_rowA : ∀ j : Fin 77, (E * R) ⟨45, by omega⟩ j =
      if j.val = 45 then ((reducePairInt pAList).1 : ℚ)
      else if j.val = 46 then ((reducePairInt pAList).2 : ℚ) else 0 := by
    intro j
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff j.val) hA
    simp only [𝓱                   , 𝒹                   ,
      𝓁                         , 𝒩                     ] at hcoeff
    have hlhs : (E * R) ⟨45, by omega⟩ j =
        sc * pAPoly.coeff j.val -
          ∑ k : Fin 45, (αA k * (X ^ k.val * qLowPoly).coeff j.val) -
          ∑ t : Fin 30, (βA t * (X ^ (45 + t.val) * qHighPoly).coeff j.val) := by
      rw [𝓦               ]
      have hsplit : (𝒞           : Finset (Fin 77)) =
          (𝒞.filter           (fun k : Fin 77 => k.val < 45)) ∪
          ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)) ∪
          (𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val)) := by
        ext k; simp only [𝒢              , 𝒪               , 𝒜                ,
          𝒯                , 𝒥                   , true_and, true_iff, Fin.ext_iff]
        omega
      rw [hsplit, 𝓏               , 𝓏               ]
      · have hmid : ∑ k ∈ ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)),
            E ⟨45, by omega⟩ k * R k j = sc * pAPoly.coeff j.val := by
          rw [𝔓               (by decide)]
          simp [E, R, ratRowPoly, sc]
        have hlow : ∑ k ∈ 𝒞.filter           (fun k : Fin 77 => k.val < 45),
            E ⟨45, by omega⟩ k * R k j =
            - ∑ k : Fin 45, αA k * (X ^ k.val * qLowPoly).coeff j.val := by
          rw [← 𝓀                     ]
          refine 𝓚              (fun k hk => ⟨k.val, (𝒜.mp                 hk).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact 𝒢               _
          · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro k _; exact ⟨⟨k.val, by omega⟩, by simp [k.isLt], by ext; rfl⟩
          · intro k hk
            have hkA : k.val < 45 := (𝒜.mp                 hk).2
            have hneA : k.val ≠ 45 := by omega
            simp only [E, R, ratRowPoly, ↓reduceDIte, hneA, ↓reduceIte, hkA]
            have hneg : ((-1 : Polynomial ℚ) ^ (74 - k.val) * X ^ k.val * qLowPoly).coeff j.val =
                (-1 : ℚ) ^ (74 - k.val) * (X ^ k.val * qLowPoly).coeff j.val := by
              rw [mul_assoc, show (-1 : Polynomial ℚ) ^ (74 - k.val) = C ((-1 : ℚ) ^ (74 - k.val)) by simp,
                𝒩                     ]
            rw [hneg]
            have hsq : (-1 : ℚ) ^ (74 - k.val) * (-1 : ℚ) ^ (74 - k.val) = 1 := by
              rw [← mul_pow]; norm_num
            calc -((-1 : ℚ) ^ (74 - k.val) * αA ⟨k.val, hkA⟩) *
                  ((-1 : ℚ) ^ (74 - k.val) * (X ^ k.val * qLowPoly).coeff j.val)
                = -(((-1 : ℚ) ^ (74 - k.val) * (-1 : ℚ) ^ (74 - k.val)) *
                    (αA ⟨k.val, hkA⟩ * (X ^ k.val * qLowPoly).coeff j.val)) := by ring
              _ = -(αA ⟨k.val, hkA⟩ * (X ^ k.val * qLowPoly).coeff j.val) := by rw [hsq, one_mul]
        have hhigh : ∑ k ∈ 𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val),
            E ⟨45, by omega⟩ k * R k j =
            - ∑ t : Fin 30, βA t * (X ^ (45 + t.val) * qHighPoly).coeff j.val := by
          rw [← 𝓀                     ]
          refine 𝓚              (fun k hk => ⟨k.val - 47, by have := (𝒜.mp                 hk).2; omega⟩)
            ?_ ?_ ?_ ?_
          · intro _ _; exact 𝒢               _
          · intro k₁ hk₁ k₂ hk₂ h
            have h1 := (𝒜.mp                 hk₁).2
            have h2 := (𝒜.mp                 hk₂).2
            have hv : k₁.val - 47 = k₂.val - 47 := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨47 + t.val, by omega⟩, by simp, by ext; simp⟩
          · intro k hk
            have hkB : 47 ≤ k.val := (𝒜.mp                 hk).2
            have hne1 : k.val ≠ 45 := by omega
            have hne2 : ¬(k.val < 45) := by omega
            have hne3 : k.val ≠ 46 := by omega
            simp only [E, R, ratRowPoly, ↓reduceDIte, hne1, hne2, hne3, hkB, ↓reduceIte]
            have hneg : ((-1 : Polynomial ℚ) ^ (29 - (k.val - 47)) * X ^ (k.val - 2) * qHighPoly).coeff j.val =
                (-1 : ℚ) ^ (29 - (k.val - 47)) * (X ^ (45 + (k.val - 47)) * qHighPoly).coeff j.val := by
              have hexp : k.val - 2 = 45 + (k.val - 47) := by omega
              rw [hexp, mul_assoc,
                show (-1 : Polynomial ℚ) ^ (29 - (k.val - 47)) = C ((-1 : ℚ) ^ (29 - (k.val - 47))) by simp,
                𝒩                     ]
            rw [hneg]
            have hsq : (-1 : ℚ) ^ (29 - (k.val - 47)) * (-1 : ℚ) ^ (29 - (k.val - 47)) = 1 := by
              rw [← mul_pow]; norm_num
            calc -((-1 : ℚ) ^ (29 - (k.val - 47)) * βA ⟨k.val - 47, by omega⟩) *
                  ((-1 : ℚ) ^ (29 - (k.val - 47)) * (X ^ (45 + (k.val - 47)) * qHighPoly).coeff j.val)
                = -(((-1 : ℚ) ^ (29 - (k.val - 47)) * (-1 : ℚ) ^ (29 - (k.val - 47))) *
                    (βA ⟨k.val - 47, by omega⟩ * (X ^ (45 + (k.val - 47)) * qHighPoly).coeff j.val)) := by ring
              _ = -(βA ⟨k.val - 47, by omega⟩ * (X ^ (45 + (k.val - 47)) * qHighPoly).coeff j.val) := by
                  rw [hsq, one_mul]
        rw [hmid, hlow, hhigh]
        ring
      · rw [𝒦                   ]; intro k hk1 hk2
        simp only [𝒜                , 𝒢              , true_and, 𝒯                ,
          𝒥                   , Fin.ext_iff] at hk1 hk2; omega
      · rw [𝒦                   ]; intro k hk1 hk2
        simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒯                ,
          𝒥                   , Fin.ext_iff] at hk1 hk2; omega
    rw [hlhs]
    have hcoeff' : ((reducePairInt pAList).1 : ℚ) * (X ^ 45 : Polynomial ℚ).coeff j.val +
        ((reducePairInt pAList).2 : ℚ) * (X ^ 46 : Polynomial ℚ).coeff j.val =
        sc * pAPoly.coeff j.val -
          ∑ k : Fin 45, (αA k * (X ^ k.val * qLowPoly).coeff j.val) -
          ∑ t : Fin 30, (βA t * (X ^ (45 + t.val) * qHighPoly).coeff j.val) := by
      simpa only [sc, mul_assoc, 𝒩                     ] using hcoeff
    rw [← hcoeff', 𝓇                     , 𝓇                     ]
    by_cases h45 : j.val = 45
    · simp [h45]
    · by_cases h46 : j.val = 46 <;> simp [h45, h46]
  have hER_rowB : ∀ j : Fin 77, (E * R) ⟨46, by omega⟩ j =
      if j.val = 45 then ((reducePairInt pBList).1 : ℚ)
      else if j.val = 46 then ((reducePairInt pBList).2 : ℚ) else 0 := by
    intro j
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff j.val) hB
    simp only [𝓱                   , 𝒹                   ,
      𝓁                         , 𝒩                     ] at hcoeff
    have hlhs : (E * R) ⟨46, by omega⟩ j =
        sc * pBPoly.coeff j.val -
          ∑ k : Fin 45, (αB k * (X ^ k.val * qLowPoly).coeff j.val) -
          ∑ t : Fin 30, (βB t * (X ^ (45 + t.val) * qHighPoly).coeff j.val) := by
      rw [𝓦               ]
      have hsplit : (𝒞           : Finset (Fin 77)) =
          (𝒞.filter           (fun k : Fin 77 => k.val < 45)) ∪
          ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)) ∪
          (𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val)) := by
        ext k; simp only [𝒢              , 𝒪               , 𝒜                ,
          𝒯                , 𝒥                   , true_and, true_iff, Fin.ext_iff]
        omega
      rw [hsplit, 𝓏               , 𝓏               ]
      · have hmid : ∑ k ∈ ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)),
            E ⟨46, by omega⟩ k * R k j = sc * pBPoly.coeff j.val := by
          rw [𝔓               (by decide)]
          simp [E, R, ratRowPoly, sc]
        have hlow : ∑ k ∈ 𝒞.filter           (fun k : Fin 77 => k.val < 45),
            E ⟨46, by omega⟩ k * R k j =
            - ∑ k : Fin 45, αB k * (X ^ k.val * qLowPoly).coeff j.val := by
          rw [← 𝓀                     ]
          refine 𝓚              (fun k hk => ⟨k.val, (𝒜.mp                 hk).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact 𝒢               _
          · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro k _; exact ⟨⟨k.val, by omega⟩, by simp [k.isLt], by ext; rfl⟩
          · intro k hk
            have hkA : k.val < 45 := (𝒜.mp                 hk).2
            have hneA1 : k.val ≠ 46 := by omega
            simp only [E, R, ratRowPoly, ↓reduceDIte, hneA1, ↓reduceIte, hkA]
            have hneg : ((-1 : Polynomial ℚ) ^ (74 - k.val) * X ^ k.val * qLowPoly).coeff j.val =
                (-1 : ℚ) ^ (74 - k.val) * (X ^ k.val * qLowPoly).coeff j.val := by
              rw [mul_assoc, show (-1 : Polynomial ℚ) ^ (74 - k.val) = C ((-1 : ℚ) ^ (74 - k.val)) by simp,
                𝒩                     ]
            rw [hneg]
            have hsq : (-1 : ℚ) ^ (74 - k.val) * (-1 : ℚ) ^ (74 - k.val) = 1 := by
              rw [← mul_pow]; norm_num
            calc -((-1 : ℚ) ^ (74 - k.val) * αB ⟨k.val, hkA⟩) *
                  ((-1 : ℚ) ^ (74 - k.val) * (X ^ k.val * qLowPoly).coeff j.val)
                = -(((-1 : ℚ) ^ (74 - k.val) * (-1 : ℚ) ^ (74 - k.val)) *
                    (αB ⟨k.val, hkA⟩ * (X ^ k.val * qLowPoly).coeff j.val)) := by ring
              _ = -(αB ⟨k.val, hkA⟩ * (X ^ k.val * qLowPoly).coeff j.val) := by rw [hsq, one_mul]
        have hhigh : ∑ k ∈ 𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val),
            E ⟨46, by omega⟩ k * R k j =
            - ∑ t : Fin 30, βB t * (X ^ (45 + t.val) * qHighPoly).coeff j.val := by
          rw [← 𝓀                     ]
          refine 𝓚              (fun k hk => ⟨k.val - 47, by have := (𝒜.mp                 hk).2; omega⟩)
            ?_ ?_ ?_ ?_
          · intro _ _; exact 𝒢               _
          · intro k₁ hk₁ k₂ hk₂ h
            have h1 := (𝒜.mp                 hk₁).2
            have h2 := (𝒜.mp                 hk₂).2
            have hv : k₁.val - 47 = k₂.val - 47 := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨47 + t.val, by omega⟩, by simp, by ext; simp⟩
          · intro k hk
            have hkB : 47 ≤ k.val := (𝒜.mp                 hk).2
            have hne1 : k.val ≠ 45 := by omega
            have hne2 : ¬(k.val < 45) := by omega
            have hne3 : k.val ≠ 46 := by omega
            simp only [E, R, ratRowPoly, ↓reduceDIte, hne1, hne2, hne3, hkB, ↓reduceIte]
            have hneg : ((-1 : Polynomial ℚ) ^ (29 - (k.val - 47)) * X ^ (k.val - 2) * qHighPoly).coeff j.val =
                (-1 : ℚ) ^ (29 - (k.val - 47)) * (X ^ (45 + (k.val - 47)) * qHighPoly).coeff j.val := by
              have hexp : k.val - 2 = 45 + (k.val - 47) := by omega
              rw [hexp, mul_assoc,
                show (-1 : Polynomial ℚ) ^ (29 - (k.val - 47)) = C ((-1 : ℚ) ^ (29 - (k.val - 47))) by simp,
                𝒩                     ]
            rw [hneg]
            have hsq : (-1 : ℚ) ^ (29 - (k.val - 47)) * (-1 : ℚ) ^ (29 - (k.val - 47)) = 1 := by
              rw [← mul_pow]; norm_num
            calc -((-1 : ℚ) ^ (29 - (k.val - 47)) * βB ⟨k.val - 47, by omega⟩) *
                  ((-1 : ℚ) ^ (29 - (k.val - 47)) * (X ^ (45 + (k.val - 47)) * qHighPoly).coeff j.val)
                = -(((-1 : ℚ) ^ (29 - (k.val - 47)) * (-1 : ℚ) ^ (29 - (k.val - 47))) *
                    (βB ⟨k.val - 47, by omega⟩ * (X ^ (45 + (k.val - 47)) * qHighPoly).coeff j.val)) := by ring
              _ = -(βB ⟨k.val - 47, by omega⟩ * (X ^ (45 + (k.val - 47)) * qHighPoly).coeff j.val) := by
                  rw [hsq, one_mul]
        rw [hmid, hlow, hhigh]
        ring
      · rw [𝒦                   ]; intro k hk1 hk2
        simp only [𝒜                , 𝒢              , true_and, 𝒯                ,
          𝒥                   , Fin.ext_iff] at hk1 hk2; omega
      · rw [𝒦                   ]; intro k hk1 hk2
        simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒯                ,
          𝒥                   , Fin.ext_iff] at hk1 hk2; omega
    rw [hlhs]
    have hcoeff' : ((reducePairInt pBList).1 : ℚ) * (X ^ 45 : Polynomial ℚ).coeff j.val +
        ((reducePairInt pBList).2 : ℚ) * (X ^ 46 : Polynomial ℚ).coeff j.val =
        sc * pBPoly.coeff j.val -
          ∑ k : Fin 45, (αB k * (X ^ k.val * qLowPoly).coeff j.val) -
          ∑ t : Fin 30, (βB t * (X ^ (45 + t.val) * qHighPoly).coeff j.val) := by
      simpa only [sc, mul_assoc, 𝒩                     ] using hcoeff
    rw [← hcoeff', 𝓇                     , 𝓇                     ]
    by_cases h45 : j.val = 45
    · simp [h45]
    · by_cases h46 : j.val = 46 <;> simp [h45, h46]
  have hER_other : ∀ i j : Fin 77, i.val ≠ 45 → i.val ≠ 46 → (E * R) i j = R i j := by
    intro i j hi1 hi2
    rw [𝓦               ]
    have hterm : ∀ k : Fin 77, E i k * R k j = if k = i then R i j else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [E, hi1, hi2]
      · simp [E, hi1, hi2, hki, Ne.symm hki]
    simp_rw [hterm]
    rw [𝒾                 ]
    simp
  let blk1 : Fin 77 → Fin 2 := fun i => if i.val = 45 ∨ i.val = 46 then 1 else 0
  have hER_bt : (E * R).BlockTriangular blk1 := by
    intro i j hij
    have hi : i.val = 45 ∨ i.val = 46 := by
      by_contra h; simp [blk1, h] at hij
    have hj : ¬(j.val = 45 ∨ j.val = 46) := by
      by_contra h; simp [blk1, h, hi] at hij
    rcases hi with h45 | h46
    · have hi' : i = ⟨45, by omega⟩ := Fin.ext h45
      rw [hi', hER_rowA]
      have h1 : j.val ≠ 45 := fun h => hj (Or.inl h)
      have h2 : j.val ≠ 46 := fun h => hj (Or.inr h)
      simp [h1, h2]
    · have hi' : i = ⟨46, by omega⟩ := Fin.ext h46
      rw [hi', hER_rowB]
      have h1 : j.val ≠ 45 := fun h => hj (Or.inl h)
      have h2 : j.val ≠ 46 := fun h => hj (Or.inr h)
      simp [h1, h2]
  have hER_det : (E * R).det =
      ((E * R).toSquareBlock blk1 0).det * (det2Int : ℚ) := by
    rw [hER_bt.det, finset_image_eq_univ_fin2 blk1 ⟨⟨0, by omega⟩, by simp [blk1]⟩
      ⟨⟨45, by omega⟩, by simp [blk1]⟩, Fin.prod_univ_two]
    refine congrArg (((E * R).toSquareBlock blk1 0).det * ·) ?_
    let e2 : Fin 2 ≃ { i : Fin 77 // blk1 i = 1 } :=
      { toFun := fun t => if t = 0 then ⟨⟨45, by omega⟩, by simp [blk1]⟩ else ⟨⟨46, by omega⟩, by simp [blk1]⟩
        invFun := fun i => if i.1.val = 45 then 0 else 1
        left_inv := fun t => by fin_cases t <;> simp
        right_inv := fun ⟨i, hi⟩ => by
          simp only [blk1] at hi
          have h4546 : i.val = 45 ∨ i.val = 46 := by
            by_contra h; simp [h] at hi
          rcases h4546 with h | h <;> ext <;> simp [h] }
    rw [← 𝓈                       e2.symm, 𝓾                 ]
    have h00 : (𝒴              e2.symm e2.symm ((E * R).toSquareBlock blk1 1)) 0 0 =
        ((reducePairInt pAList).1 : ℚ) := by
      change (E * R) ⟨45, by omega⟩ ⟨45, by omega⟩ = _; rw [hER_rowA]; simp
    have h01 : (𝒴              e2.symm e2.symm ((E * R).toSquareBlock blk1 1)) 0 1 =
        ((reducePairInt pAList).2 : ℚ) := by
      change (E * R) ⟨45, by omega⟩ ⟨46, by omega⟩ = _; rw [hER_rowA]; simp
    have h10 : (𝒴              e2.symm e2.symm ((E * R).toSquareBlock blk1 1)) 1 0 =
        ((reducePairInt pBList).1 : ℚ) := by
      change (E * R) ⟨46, by omega⟩ ⟨45, by omega⟩ = _; rw [hER_rowB]; simp
    have h11 : (𝒴              e2.symm e2.symm ((E * R).toSquareBlock blk1 1)) 1 1 =
        ((reducePairInt pBList).2 : ℚ) := by
      change (E * R) ⟨46, by omega⟩ ⟨46, by omega⟩ = _; rw [hER_rowB]; simp
    rw [h00, h01, h10, h11, det2Int_eq]
    push_cast
    rfl
  have hblk0_neg : ((E * R).toSquareBlock blk1 0).det < 0 := by
    let M0 := (E * R).toSquareBlock blk1 0
    let blk2 : { i : Fin 77 // blk1 i = 0 } → Fin 2 := fun i => if i.1.val < 45 then 0 else 1
    have hM0_bt : M0.BlockTriangular blk2 := by
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hi1 : ¬(i.val < 45) := by by_contra h; simp [blk2, h] at hij
      have hj0 : j.val < 45 := by by_contra h; simp [blk2, h, hi1] at hij
      have hi45 : i.val ≠ 45 := by intro h; simp [blk1, h] at hi
      have hi46 : i.val ≠ 46 := by intro h; simp [blk1, h] at hi
      change (E * R) i j = 0
      rw [hER_other i j hi45 hi46]
      simp only [R, ratRowPoly, hi1, hi45, hi46, ↓reduceIte]
      rw [mul_assoc, show (-1 : Polynomial ℚ) ^ (29 - (i.val - 47)) =
        C ((-1 : ℚ) ^ (29 - (i.val - 47))) by simp, 𝒩                     ,
        𝒷                          ]
      have hlt : j.val < i.val - 2 := by omega
      simp [not_le.mpr hlt]
    rw [hM0_bt.det, finset_image_eq_univ_fin2 blk2
      ⟨⟨⟨0, by omega⟩, by simp [blk1]⟩, by simp [blk2]⟩
      ⟨⟨⟨47, by omega⟩, by simp [blk1]⟩, by simp [blk2]⟩, Fin.prod_univ_two]
    have hlow_pos : 0 < (M0.toSquareBlock blk2 0).det := by
      let eL : Fin 45 ≃ { x : { i : Fin 77 // blk1 i = 0 } // blk2 x = 0 } :=
        { toFun := fun k => ⟨⟨⟨k.val, by omega⟩, by simp [blk1]; omega⟩, by simp [blk2, k.isLt]⟩
          invFun := fun x => ⟨x.1.1.val, by
            have := x.2; simp only [blk2] at this; by_contra h; simp [h] at this⟩
          left_inv := fun k => by ext; rfl
          right_inv := fun x => by ext; rfl }
      rw [← 𝓈                       eL.symm]
      have hut : (𝒴              eL.symm eL.symm (M0.toSquareBlock blk2 0)).BlockTriangular id := by
        intro i j hij
        have hi := i.isLt
        change (E * R) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0
        rw [hER_other _ _ (by dsimp; omega) (by dsimp; omega)]
        simp only [R, ratRowPoly, hi, ↓reduceIte]
        rw [mul_assoc, show (-1 : Polynomial ℚ) ^ (74 - i.val) = C ((-1 : ℚ) ^ (74 - i.val)) by simp,
          𝒩                     , 𝒷                          ]
        have hlt : j.val < i.val := hij
        simp [not_le.mpr hlt]
      rw [𝓣                               hut]
      have hdiag : ∀ k : Fin 45, 𝒴              eL.symm eL.symm (M0.toSquareBlock blk2 0) k k =
          (-1 : ℚ) ^ (74 - k.val) * 150 := by
        intro k
        have hk := k.isLt
        change (E * R) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ = _
        rw [hER_other _ _ (by dsimp; omega) (by dsimp; omega)]
        simp only [R, ratRowPoly, hk, ↓reduceIte]
        rw [mul_assoc, show (-1 : Polynomial ℚ) ^ (74 - k.val) = C ((-1 : ℚ) ^ (74 - k.val)) by simp,
          𝒩                     , 𝒷                          , if_pos le_rfl, Nat.sub_self]
        simp [qLowPoly]
      simp_rw [hdiag]
      rw [𝓔                      , 𝒱                , 𝒸               , 𝒵               ]
      have hsign : (∏ k : Fin 45, (-1 : ℚ) ^ (74 - k.val)) = 1 := by
        rw [𝓃                         ]
        have hsum : ∑ k : Fin 45, (74 - k.val) = 2340 := by decide
        rw [hsum]; norm_num
      rw [hsign, one_mul]
      positivity
    have hhigh_neg : (M0.toSquareBlock blk2 1).det < 0 := by
      let eH : Fin 30 ≃ { x : { i : Fin 77 // blk1 i = 0 } // blk2 x = 1 } :=
        { toFun := fun j => ⟨⟨⟨47 + j.val, by omega⟩, by simp [blk1]; omega⟩, by simp [blk2]; omega⟩
          invFun := fun x => ⟨x.1.1.val - 47, by
            have h1 := x.1.2; have h2 := x.2
            simp only [blk1] at h1; simp only [blk2] at h2
            have hneA : x.1.1.val ≠ 45 := by intro h; simp [h] at h1
            have hneA1 : x.1.1.val ≠ 46 := by intro h; simp [h] at h1
            have hge : ¬(x.1.1.val < 45) := by intro h; simp [h] at h2
            omega⟩
          left_inv := fun j => by ext; simp
          right_inv := fun x => by
            have h1 := x.1.2; have h2 := x.2
            simp only [blk1] at h1; simp only [blk2] at h2
            have hneA : x.1.1.val ≠ 45 := by intro h; simp [h] at h1
            have hneA1 : x.1.1.val ≠ 46 := by intro h; simp [h] at h1
            have hge : ¬(x.1.1.val < 45) := by intro h; simp [h] at h2
            ext; simp; omega }
      rw [← 𝓈                       eH.symm, ← 𝓸                   ]
      have hutT : (𝒴              eH.symm eH.symm (M0.toSquareBlock blk2 1))ᵀ.BlockTriangular id := by
        intro i j hij
        have hgt : j.val < i.val := hij
        have hj := j.isLt
        change (E * R) ⟨47 + j.val, by omega⟩ ⟨47 + i.val, by omega⟩ = 0
        rw [hER_other _ _ (by dsimp; omega) (by dsimp; omega)]
        simp only [R, ratRowPoly, show ¬(47 + j.val < 45) by omega, show 47 + j.val ≠ 45 by omega,
          show 47 + j.val ≠ 46 by omega, ↓reduceIte]
        rw [mul_assoc, show (-1 : Polynomial ℚ) ^ (29 - (47 + j.val - 47)) =
          C ((-1 : ℚ) ^ (29 - (47 + j.val - 47))) by simp, 𝒩                     ,
          𝒷                          ]
        have hle : 47 + j.val - 2 ≤ 47 + i.val := by omega
        rw [if_pos hle]
        have hdeg : 2 < 47 + i.val - (47 + j.val - 2) := by omega
        have hqdeg : qHighPoly.natDegree ≤ 2 := by
          unfold qHighPoly
          compute_degree!
        rw [𝔪                                        (lt_of_le_of_lt hqdeg hdeg), mul_zero]
      rw [𝓣                               hutT]
      have hdiag : ∀ j : Fin 30, (𝒴              eH.symm eH.symm (M0.toSquareBlock blk2 1))ᵀ j j =
          (-1 : ℚ) ^ (29 - j.val) * 9 := by
        intro j
        have hj := j.isLt
        change (E * R) ⟨47 + j.val, by omega⟩ ⟨47 + j.val, by omega⟩ = _
        rw [hER_other _ _ (by dsimp; omega) (by dsimp; omega)]
        simp only [R, ratRowPoly, show ¬(47 + j.val < 45) by omega, show 47 + j.val ≠ 45 by omega,
          show 47 + j.val ≠ 46 by omega, ↓reduceIte]
        rw [mul_assoc, show (-1 : Polynomial ℚ) ^ (29 - (47 + j.val - 47)) =
          C ((-1 : ℚ) ^ (29 - (47 + j.val - 47))) by simp, 𝒩                     ,
          𝒷                          , if_pos (by omega)]
        have hsub1 : 47 + j.val - 47 = j.val := by omega
        have hsub2 : 47 + j.val - (47 + j.val - 2) = 2 := by omega
        rw [hsub1, hsub2]
        simp [qHighPoly]
      simp_rw [hdiag]
      rw [𝓔                      , 𝒱                , 𝒸               , 𝒵               ]
      have hsign : (∏ j : Fin 30, (-1 : ℚ) ^ (29 - j.val)) = -1 := by
        rw [𝓃                         ]
        have hsum : ∑ j : Fin 30, (29 - j.val) = 435 := by decide
        rw [hsum]; norm_num
      rw [hsign]
      have h9 : (0 : ℚ) < (9 : ℚ) ^ 30 := by positivity
      linarith
    exact mul_neg_of_pos_of_neg hlow_pos hhigh_neg
  have hmul_pos : 0 < (E * R).det := by
    rw [hER_det]
    have hdet2 : (det2Int : ℚ) < 0 := by exact_mod_cast det2Int_neg
    exact mul_pos_of_neg_of_neg hblk0_neg hdet2
  rw [𝔗             , hE_det] at hmul_pos
  exact pos_of_mul_pos_right hmul_pos (sq_nonneg sc)

/-! ### Part 5: Continuous planar family, Hopf lift, ε → 0⁺ limit, IVT, and disproof -/

def xCoeff (i : Fin 77) : ℝ :=
  if i.val = 45 then 45 else if i.val = 46 then 240 else 0

def zPt (ε : ℝ) (i : Fin 77) : ℝ :=
  if i.val < 45 then ε * (i.val : ℝ)
  else if i.val = 45 then 336
  else if i.val = 46 then 364
  else 364 + ε * ((i.val - 46 : ℕ) : ℝ)

def zLim (i : Fin 77) : ℝ :=
  if i.val < 45 then 0
  else if i.val = 45 then 336
  else 364

lemma zPt_strictMono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : StrictMono (zPt ε) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  unfold zPt
  by_cases hi1 : i.val < 45
  · rw [if_pos hi1]
    by_cases hj1 : j.val < 45
    · rw [if_pos hj1]
      exact mul_lt_mul_of_pos_left (𝔢.mpr           hijv) hε0
    · rw [if_neg hj1]
      have hi_lt : ε * (i.val : ℝ) < 45 := by
        have h1 : (i.val : ℝ) < 45 := by exact_mod_cast hi1
        nlinarith
      by_cases hj45 : j.val = 45
      · rw [if_pos hj45]; linarith
      · rw [if_neg hj45]
        by_cases hj46 : j.val = 46
        · rw [if_pos hj46]; linarith
        · rw [if_neg hj46]
          have hpos : 0 ≤ ε * ((j.val - 46 : ℕ) : ℝ) := by positivity
          linarith
  · rw [if_neg hi1]
    have hj1 : ¬(j.val < 45) := by omega
    rw [if_neg hj1]
    by_cases hi45 : i.val = 45
    · rw [if_pos hi45]
      have hj45 : j.val ≠ 45 := by omega
      rw [if_neg hj45]
      by_cases hj46 : j.val = 46
      · rw [if_pos hj46]; norm_num
      · rw [if_neg hj46]
        have hpos : 0 ≤ ε * ((j.val - 46 : ℕ) : ℝ) := by positivity
        linarith
    · rw [if_neg hi45]
      have hj45 : j.val ≠ 45 := by omega
      rw [if_neg hj45]
      by_cases hi46 : i.val = 46
      · rw [if_pos hi46]
        have hj46 : j.val ≠ 46 := by omega
        rw [if_neg hj46]
        have hge : 1 ≤ j.val - 46 := by omega
        have hgeR : (1 : ℝ) ≤ ((j.val - 46 : ℕ) : ℝ) := by exact_mod_cast hge
        nlinarith
      · rw [if_neg hi46]
        have hj46 : j.val ≠ 46 := by omega
        rw [if_neg hj46]
        have hlt : i.val - 46 < j.val - 46 := by omega
        have hltR : ((i.val - 46 : ℕ) : ℝ) < ((j.val - 46 : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith

lemma zPt_ne {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (p : Idx 77) :
    zPt ε p.1.1 - zPt ε p.1.2 ≠ 0 := by
  intro h
  have heq : zPt ε p.1.1 = zPt ε p.1.2 := sub_eq_zero.mp h
  exact p.2 ((zPt_strictMono hε0 hε1).injective heq)

noncomputable def center77 (v : Fin 77 → ℝ) : H 77 :=
  ⟨fun i => v i - (∑ k : Fin 77, v k) / 77, by
    change ∑ i : Fin 77, (v i - (∑ k : Fin 77, v k) / 77) = 0
    rw [𝒿                     , 𝓐               , 𝒸               , 𝒵               , nsmul_eq_mul]
    ring⟩

lemma dotPair_rootVec_center77 (p : Idx 77) (v : Fin 77 → ℝ) :
    (typeAPairing 77).toLinearMap ((typeAPairing 77).root p) (center77 v) = v p.1.1 - v p.1.2 := by
  change dotPair 77 (rootVec 77 p) (center77 v) = v p.1.1 - v p.1.2
  rw [dotPair_rootVec]
  simp only [center77]
  ring

noncomputable def xFamily (ε t : ℝ) : Fin 3 → H 77
  | ⟨0, _⟩ => center77 (fun i => t * xCoeff i)
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => center77 (zPt ε)

lemma rootCoordinates_xFamily (ε t : ℝ) (p : Idx 77) :
    rootCoordinates (typeAPairing 77) (xFamily ε t) p =
      fun k : Fin 3 =>
        if k = 0 then t * (xCoeff p.1.1 - xCoeff p.1.2)
        else if k = 1 then 0
        else zPt ε p.1.1 - zPt ε p.1.2 := by
  ext k
  fin_cases k
  · simp [rootCoordinates, xFamily, dotPair_rootVec_center77]
    ring
  · simp [rootCoordinates, xFamily]
  · simp [rootCoordinates, xFamily, dotPair_rootVec_center77]

lemma rootCoordinates_xFamily_ne_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ) (p : Idx 77) :
    rootCoordinates (typeAPairing 77) (xFamily ε t) p ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  rw [rootCoordinates_xFamily] at h2
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.zero_apply] at h2
  exact zPt_ne hε0 hε1 p h2

def sgnXInt (i j : Fin 77) : ℤ :=
  if (if i.val = 45 then (45 : ℤ) else if i.val = 46 then 240 else 0) <
     (if j.val = 45 then (45 : ℤ) else if j.val = 46 then 240 else 0)
  then -1 else 1

def sgnX (p : Idx 77) : ℝ := (sgnXInt p.1.1 p.1.2 : ℝ)

lemma sgnX_sq (p : Idx 77) : (sgnX p) ^ 2 = 1 := by
  unfold sgnX sgnXInt
  split_ifs <;> norm_num

lemma sgnX_mul_abs {t : ℝ} (ht : 0 ≤ t) (p : Idx 77) :
    sgnX p * |t * (xCoeff p.1.1 - xCoeff p.1.2)| = t * (xCoeff p.1.1 - xCoeff p.1.2) := by
  unfold sgnX sgnXInt xCoeff
  split_ifs <;>
  · try omega
    try simp only [𝔡           , 𝓧           ]
    try (rw [abs_of_nonneg (by nlinarith)]; ring)
    try (rw [abs_of_nonpos (by nlinarith)]; ring)

noncomputable def realLift (ε t : ℝ) (p : Idx 77) : ℝ × ℝ :=
  let dx := t * (xCoeff p.1.1 - xCoeff p.1.2)
  let dz := zPt ε p.1.1 - zPt ε p.1.2
  let r := 𝒰         (dx ^ 2 + dz ^ 2)
  (𝒰         ((1 + dz / r) / 2), sgnX p * 𝒰         ((1 - dz / r) / 2))

noncomputable def cplxLift (ε t : ℝ) (p : Idx 77) : ℂ × ℂ :=
  ((realLift ε t p).1, (realLift ε t p).2)

lemma cplxLift_isHopfLift {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℝ} (ht : 0 ≤ t) (p : Idx 77) :
    IsHopfLift (rootCoordinates (typeAPairing 77) (xFamily ε t) p) (cplxLift ε t p) := by
  rw [rootCoordinates_xFamily]
  set dx : ℝ := t * (xCoeff p.1.1 - xCoeff p.1.2)
  set dz : ℝ := zPt ε p.1.1 - zPt ε p.1.2
  have hdz_ne : dz ≠ 0 := zPt_ne hε0 hε1 p
  have hsum_sq : ∑ k : Fin 3, (if k = 0 then dx else if k = 1 then (0 : ℝ) else dz) ^ 2 =
      dx ^ 2 + dz ^ 2 := by
    rw [Fin.sum_univ_three]
    simp
  have hrad_pos : 0 < dx ^ 2 + dz ^ 2 := by positivity
  set r : ℝ := 𝒰         (dx ^ 2 + dz ^ 2)
  have hr_pos : 0 < r := 𝓲.mpr             hrad_pos
  have hr_sq : r ^ 2 = dx ^ 2 + dz ^ 2 := 𝓷            hrad_pos.le
  have hdz_le : |dz| ≤ r := by
    rw [← 𝓆                  ]
    exact 𝕕                 (by nlinarith)
  have hdz_div_le : |dz / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    exact hdz_le
  have h1p : 0 ≤ (1 + dz / r) / 2 := by
    have := neg_abs_le (dz / r); linarith
  have h1m : 0 ≤ (1 - dz / r) / 2 := by
    have := le_abs_self (dz / r); linarith
  have hu_sq : (𝒰         ((1 + dz / r) / 2)) ^ 2 = (1 + dz / r) / 2 := 𝓷            h1p
  have hv_sq : (sgnX p * 𝒰         ((1 - dz / r) / 2)) ^ 2 = (1 - dz / r) / 2 := by
    rw [mul_pow, sgnX_sq, one_mul, 𝓷            h1m]
  unfold IsHopfLift
  simp only [hsum_sq, Fin.isValue, ↓reduceIte, Fin.reduceEq, cplxLift, realLift]
  refine ⟨?_, ?_, ?_⟩
  · simp only [𝓶                    ]
    have : 𝒰         ((1 + dz / r) / 2) * 𝒰         ((1 + dz / r) / 2) +
        sgnX p * 𝒰         ((1 - dz / r) / 2) * (sgnX p * 𝒰         ((1 - dz / r) / 2)) =
        (𝒰         ((1 + dz / r) / 2)) ^ 2 + (sgnX p * 𝒰         ((1 - dz / r) / 2)) ^ 2 := by ring
    rw [this, hu_sq, hv_sq]
    ring
  · apply 𝔳          
    · simp only [𝔱             , 𝔅               , 𝔇               , 𝓿                ,
        𝔀                , 𝔄               , 𝔏              , 𝔐              , mul_zero, sub_zero,
        neg_zero]
      have hprod : 2 * 𝒰         ((1 + dz / r) / 2) * (sgnX p * 𝒰         ((1 - dz / r) / 2)) =
          sgnX p * (2 * 𝒰         (((1 + dz / r) / 2) * ((1 - dz / r) / 2))) := by
        rw [𝕔             h1p]; ring
      rw [hprod]
      have hrad : ((1 + dz / r) / 2) * ((1 - dz / r) / 2) = (dx / (2 * r)) ^ 2 := by
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp [hr_ne]
        nlinarith [hr_sq]
      rw [hrad, 𝓆                  , abs_div, abs_of_pos (by positivity : 0 < 2 * r)]
      have hmul : sgnX p * (2 * (|dx| / (2 * r))) = (sgnX p * |dx|) / r := by ring
      rw [hmul, sgnX_mul_abs ht p]
    · simp only [𝔲             , 𝔅               , 𝔇               , 𝓿                ,
        𝔀                , 𝔄               , 𝔏              , 𝔐              , mul_zero,
        neg_zero, zero_div]
      ring
  · simp only [𝓶                    ]
    have : 𝒰         ((1 + dz / r) / 2) * 𝒰         ((1 + dz / r) / 2) -
        sgnX p * 𝒰         ((1 - dz / r) / 2) * (sgnX p * 𝒰         ((1 - dz / r) / 2)) =
        (𝒰         ((1 + dz / r) / 2)) ^ 2 - (sgnX p * 𝒰         ((1 - dz / r) / 2)) ^ 2 := by ring
    rw [this, hu_sq, hv_sq]
    ring

noncomputable def realVertexPoly' (L : Idx 77 → ℝ × ℝ) (k : Fin 77) : Polynomial ℝ :=
  ∏ j : Fin 77,
    if h : k = j then 1
    else
      let q := L ⟨(k, j), h⟩
      C q.1 * X - C q.2

noncomputable def realCoeffMatrix (L : Idx 77 → ℝ × ℝ) : Matrix (Fin 77) (Fin 77) ℝ :=
  fun k m => (realVertexPoly' L k).coeff m.val

lemma realVertexPoly'_map_complex_gen (n : ℕ) (L : Idx n → ℝ × ℝ) (k : Fin n) :
    (∏ j : Fin n, if h : k = j then (1 : Polynomial ℝ)
      else C (L ⟨(k, j), h⟩).1 * X - C (L ⟨(k, j), h⟩).2).map 𝓍                 =
      vertexPoly n (fun p => ((L p).1, (L p).2)) k := by
  unfold vertexPoly
  rw [𝔤                  ]
  have hsplit : (𝒞           : Finset (Fin n)) = insert k (𝒞.filter           (· ≠ k)) := by
    ext j; by_cases h : j = k <;> simp [h]
  nth_rw 1 [hsplit]
  rw [𝓌                  (by simp)]
  simp only [↓reduceDIte, 𝓛                 , one_mul]
  refine 𝔖               (fun j hj => (⟨(k, j), (𝒜.mp                 hj).2.symm⟩ : Idx n))
    ?_ ?_ ?_ ?_
  · intro j _; simp
  · intro j₁ _ j₂ _ h
    simpa using congrArg (fun x : Idx n => x.1.2) h
  · intro p hp
    have hp1 : p.1.1 = k := (𝒜.mp                 hp).2
    refine ⟨p.1.2, 𝒜.mpr                 ⟨𝒢               _, fun h => p.2 (hp1.trans h.symm)⟩, ?_⟩
    exact Subtype.ext (Prod.ext hp1.symm rfl)
  · intro j hj
    have hne : k ≠ j := (𝒜.mp                 hj).2.symm
    simp only [hne, ↓reduceDIte, 𝔣                 , 𝓅                 , 𝔥               ,
      𝓊               , 𝓎                       ]

lemma realVertexPoly'_map_complex (L : Idx 77 → ℝ × ℝ) (k : Fin 77) :
    (realVertexPoly' L k).map 𝓍                 =
      vertexPoly 77 (fun p => ((L p).1, (L p).2)) k :=
  realVertexPoly'_map_complex_gen 77 L k

lemma coeffMatrix_cplxLift (L : Idx 77 → ℝ × ℝ) :
    coeffMatrix 77 (fun p => ((L p).1, (L p).2)) =
      (realCoeffMatrix L).map 𝓩              := by
  ext k m
  simp only [coeffMatrix, 𝔈               , realCoeffMatrix]
  rw [← realVertexPoly'_map_complex L k, 𝓰                   , 𝓎                       ]

lemma continuous_realLift {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (p : Idx 77) :
    Continuous (fun t : ℝ => realLift ε t p) := by
  unfold realLift
  have hdx : Continuous (fun t : ℝ => t * (xCoeff p.1.1 - xCoeff p.1.2)) :=
    continuous_id.mul continuous_const
  have hr : Continuous (fun t : ℝ => 𝒰         ((t * (xCoeff p.1.1 - xCoeff p.1.2)) ^ 2 +
      (zPt ε p.1.1 - zPt ε p.1.2) ^ 2)) :=
    ((hdx.pow 2).add continuous_const).sqrt
  have hr_ne : ∀ t : ℝ, 𝒰         ((t * (xCoeff p.1.1 - xCoeff p.1.2)) ^ 2 +
      (zPt ε p.1.1 - zPt ε p.1.2) ^ 2) ≠ 0 := by
    intro t
    have hdz := zPt_ne hε0 hε1 p
    exact (𝓲.mpr             (by positivity)).ne'
  have hdiv : Continuous (fun t : ℝ => (zPt ε p.1.1 - zPt ε p.1.2) /
      𝒰         ((t * (xCoeff p.1.1 - xCoeff p.1.2)) ^ 2 + (zPt ε p.1.1 - zPt ε p.1.2) ^ 2)) :=
    continuous_const.div hr hr_ne
  exact Continuous.prodMk
    (((continuous_const.add hdiv).div_const 2).sqrt)
    (continuous_const.mul (((continuous_const.sub hdiv).div_const 2).sqrt))

lemma continuous_coeff_realVertexPoly' {α : Type*} [TopologicalSpace α]
    (L : α → Idx 77 → ℝ × ℝ) (hL : ∀ p, Continuous (fun a => L a p)) (k : Fin 77) (m : ℕ) :
    Continuous (fun a => (realVertexPoly' (L a) k).coeff m) := by
  have hgen : ∀ (S : Finset (Fin 77)) (m : ℕ),
      Continuous (fun a => (∏ j ∈ S, if h : k = j then (1 : Polynomial ℝ)
        else C (L a ⟨(k, j), h⟩).1 * X - C (L a ⟨(k, j), h⟩).2).coeff m) := by
    intro S
    induction S using 𝓽                   with
    | empty =>
      intro m
      simp only [𝔃                ]
      exact continuous_const
    | @insert j S hj ih =>
      intro m
      simp_rw [𝓌                  hj]
      by_cases hkj : k = j
      · simp_rw [dif_pos hkj, one_mul]
        exact ih m
      · simp_rw [dif_neg hkj]
        have h1 : Continuous (fun a => (L a ⟨(k, j), hkj⟩).1) := (hL _).fst
        have h2 : Continuous (fun a => (L a ⟨(k, j), hkj⟩).2) := (hL _).snd
        cases m with
        | zero =>
          have hstep : ∀ a, ((C (L a ⟨(k, j), hkj⟩).1 * X - C (L a ⟨(k, j), hkj⟩).2) *
              ∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                else C (L a ⟨(k, x), h⟩).1 * X - C (L a ⟨(k, x), h⟩).2).coeff 0 =
              -((L a ⟨(k, j), hkj⟩).2 *
                (∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                  else C (L a ⟨(k, x), h⟩).1 * X - C (L a ⟨(k, x), h⟩).2).coeff 0) := by
            intro a
            rw [sub_mul, 𝒹                   , mul_assoc, 𝒩                     ,
              𝓢                          , mul_zero, zero_sub, 𝒩                     ]
          simp_rw [hstep]
          exact (h2.mul (ih 0)).neg
        | succ m' =>
          have hstep : ∀ a, ((C (L a ⟨(k, j), hkj⟩).1 * X - C (L a ⟨(k, j), hkj⟩).2) *
              ∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                else C (L a ⟨(k, x), h⟩).1 * X - C (L a ⟨(k, x), h⟩).2).coeff (m' + 1) =
              (L a ⟨(k, j), hkj⟩).1 *
                (∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                  else C (L a ⟨(k, x), h⟩).1 * X - C (L a ⟨(k, x), h⟩).2).coeff m' -
              (L a ⟨(k, j), hkj⟩).2 *
                (∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                  else C (L a ⟨(k, x), h⟩).1 * X - C (L a ⟨(k, x), h⟩).2).coeff (m' + 1) := by
            intro a
            rw [sub_mul, 𝒹                   , mul_assoc, 𝒩                     ,
              𝓭                     , 𝒩                     ]
          simp_rw [hstep]
          exact (h1.mul (ih m')).sub (h2.mul (ih (m' + 1)))
  exact hgen 𝒞           m

lemma continuous_matrix_det_gen {α ι : Type*} [TopologicalSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℝ) (hM : ∀ i j, Continuous (fun a => M a i j)) :
    Continuous (fun a => (M a).det) := by
  simp_rw [𝔉               ]
  refine continuous_finsetSum _ fun σ _ => ?_
  refine Continuous.smul continuous_const ?_
  exact continuous_finsetProd _ fun i _ => hM (σ i) i

lemma continuous_det_realCoeffMatrix {α : Type*} [TopologicalSpace α]
    (L : α → Idx 77 → ℝ × ℝ) (hL : ∀ p, Continuous (fun a => L a p)) :
    Continuous (fun a => (realCoeffMatrix (L a)).det) :=
  continuous_matrix_det_gen (fun a => realCoeffMatrix (L a))
    (fun k m => continuous_coeff_realVertexPoly' L hL k m.val)

lemma card_filter_lt_fin77 (m : Fin 77) :
    (𝒞.filter           (fun j : Fin 77 => j < m)).card = m.val := by
  have : 𝒞.filter           (fun j : Fin 77 => j < m) =
      (𝓳            m.val).attach.image
        (fun x => (⟨x.1, lt_trans (𝓒.mp                x.2) m.isLt⟩ : Fin 77)) := by
    ext j
    simp only [𝒜                , 𝒢              , true_and, 𝔊               ,
      𝕊                , Subtype.exists, 𝓒               , Fin.ext_iff, Fin.lt_def]
    constructor
    · intro h; exact ⟨j.val, h, rfl⟩
    · rintro ⟨a, ha, haj⟩; rw [← haj]; exact ha
  rw [this, 𝕏                             ]
  · simp
  · intro a b hab; exact Subtype.ext (by simpa using congrArg Fin.val hab)

lemma det_realLift_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (realCoeffMatrix (realLift ε 0)).det = -1 := by
  have hdiag_poly : ∀ k : Fin 77,
      realVertexPoly' (realLift ε 0) k =
        C (∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), (- (sgnXInt k j : ℝ))) * X ^ k.val := by
    intro k
    unfold realVertexPoly'
    have hfac : ∀ j : Fin 77,
        (if h : k = j then (1 : Polynomial ℝ)
          else C (realLift ε 0 ⟨(k, j), h⟩).1 * X - C (realLift ε 0 ⟨(k, j), h⟩).2) =
        if j < k then X
        else if k < j then C (- (sgnXInt k j : ℝ))
        else 1 := by
      intro j
      by_cases hkj : k = j
      · subst hkj; simp
      · simp only [hkj, ↓reduceDIte]
        have hlt_or_gt : j < k ∨ k < j := lt_or_gt_of_ne (Ne.symm hkj)
        rcases hlt_or_gt with hjk | hkj'
        · have hdz : 0 < zPt ε k - zPt ε j := sub_pos.mpr (zPt_strictMono hε0 hε1 hjk)
          simp only [hjk, ↓reduceIte, realLift, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_add, 𝓥            hdz.le, div_self hdz.ne']
          norm_num
        · have hdz : zPt ε k - zPt ε j < 0 := sub_neg.mpr (zPt_strictMono hε0 hε1 hkj')
          have hnot : ¬(j < k) := not_lt.mpr hkj'.le
          have hsq : 𝒰         ((zPt ε k - zPt ε j) ^ 2) = -(zPt ε k - zPt ε j) := by
            rw [𝓆                  , abs_of_neg hdz]
          have hdiv : (zPt ε k - zPt ε j) / (-(zPt ε k - zPt ε j)) = -1 := by
            have hne : zPt ε k - zPt ε j ≠ 0 := hdz.ne
            field_simp [hne]
          simp only [hnot, hkj', ↓reduceIte, realLift, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_add, hsq, hdiv, sgnX]
          norm_num
    simp_rw [hfac]
    have hsplit : (𝒞           : Finset (Fin 77)) =
        (𝒞.filter           (fun j : Fin 77 => j < k)) ∪
        {k} ∪
        (𝒞.filter           (fun j : Fin 77 => k < j)) := by
      ext j
      simp only [𝒢              , 𝒪               , 𝒜                , 𝒥                   ,
        true_and, true_iff]
      rcases lt_trichotomy j k with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    nth_rw 1 [hsplit]
    rw [𝒲                , 𝒲                ]
    · have h1 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j < k),
          (if j < k then (X : Polynomial ℝ) else if k < j then C (-(sgnXInt k j : ℝ)) else 1) =
          X ^ k.val := by
        calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j < k),
              (if j < k then (X : Polynomial ℝ) else if k < j then C (-(sgnXInt k j : ℝ)) else 1)
            = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => j < k), (X : Polynomial ℝ) :=
                𝒬                 rfl fun j hj => by simp [(𝒜.mp                 hj).2]
          _ = X ^ k.val := by rw [𝒱                , card_filter_lt_fin77 k]
      have h2 : ∏ j ∈ ({k} : Finset (Fin 77)),
          (if j < k then (X : Polynomial ℝ) else if k < j then C (-(sgnXInt k j : ℝ)) else 1) = 1 := by
        simp
      have h3 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j),
          (if j < k then (X : Polynomial ℝ) else if k < j then C (-(sgnXInt k j : ℝ)) else 1) =
          C (∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), -(sgnXInt k j : ℝ)) := by
        calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j),
              (if j < k then (X : Polynomial ℝ) else if k < j then C (-(sgnXInt k j : ℝ)) else 1)
            = ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), C (-(sgnXInt k j : ℝ)) :=
                𝒬                 rfl fun j hj => by
                  have h := (𝒜.mp                 hj).2
                  simp [h, not_lt.mpr h.le]
          _ = C (∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), -(sgnXInt k j : ℝ)) :=
                (map_prod C _ _).symm
      rw [h1, h2, h3, mul_one, mul_comm]
    · rw [𝒦                   ]; intro j h1 h2
      simp only [𝒜                , 𝒢              , true_and, 𝒥                   ] at h1 h2
      exact absurd h2 (ne_of_lt h1)
    · rw [𝒦                   ]; intro j h1 h2
      simp only [𝒪               , 𝒜                , 𝒢              , true_and,
        𝒥                   ] at h1 h2
      rcases h1 with h1 | rfl
      · exact lt_asymm h1 h2
      · exact lt_irrefl _ h2
  have hM : realCoeffMatrix (realLift ε 0) =
      𝔒               (fun k : Fin 77 =>
        ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), (-(sgnXInt k j : ℝ))) := by
    ext k m
    simp only [realCoeffMatrix, hdiag_poly k, 𝓠                           , 𝔸                    ]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hv : m.val ≠ k.val := fun h => hkm (Fin.ext h.symm)
      simp [hkm, hv]
  rw [hM, 𝓼                  ]
  -- Evaluate the product of (-sgnXInt k j) over all k < j by row
  have hrow : ∀ k : Fin 77,
      (∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), (-(sgnXInt k j : ℝ))) =
        if k.val < 45 then (-1 : ℝ) ^ (74 - k.val)
        else if k.val = 45 then 1
        else if k.val = 46 then 1
        else (-1 : ℝ) ^ (76 - k.val) := by
    intro k
    have hcard_gt : (𝒞.filter           (fun j : Fin 77 => k < j)).card = 76 - k.val := by
      have hsub : (𝒞           : Finset (Fin 77)) =
          (𝒞.filter           (fun j : Fin 77 => j < k)) ∪ {k} ∪
          (𝒞.filter           (fun j : Fin 77 => k < j)) := by
        ext j; simp only [𝒢              , 𝒪               , 𝒜                ,
          𝒥                   , true_and, true_iff, Fin.ext_iff, Fin.lt_def]; omega
      have hc := congrArg 𝓙           hsub
      rw [𝒸               , 𝒵               , 𝒳                            ,
        𝒳                            , card_filter_lt_fin77 k, 𝓘                    ] at hc
      · have := k.isLt; omega
      · rw [𝒦                   ]; intro j a b
        simp only [𝒜                , 𝒢              , true_and, 𝒥                   ,
          Fin.ext_iff, Fin.lt_def] at a b; omega
      · rw [𝒦                   ]; intro j a b
        simp only [𝒪               , 𝒜                , 𝒢              , true_and,
          𝒥                   , Fin.ext_iff, Fin.lt_def] at a b; omega
    by_cases hk1 : k.val < 45
    · rw [if_pos hk1]
      have hsplit : 𝒞.filter           (fun j : Fin 77 => k < j) =
          ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)) ∪
          (𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val ≠ 45 ∧ j.val ≠ 46)) := by
        ext j; simp only [𝒜                , 𝒢              , true_and, 𝒪               ,
          𝒯                , 𝒥                   , Fin.ext_iff, Fin.lt_def]; omega
      have hdisj : Disjoint ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77))
          (𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val ≠ 45 ∧ j.val ≠ 46)) := by
        rw [𝒦                   ]; intro j a b
        simp only [𝒯                , 𝒥                   , 𝒜                , 𝒢              ,
          true_and, Fin.ext_iff] at a b; omega
      rw [hsplit, 𝒲                 hdisj]
      have hpair : ∏ j ∈ ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)),
          (-(sgnXInt k j : ℝ)) = 1 := by
        rw [𝓑                (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        simp [sgnXInt, show k.val ≠ 45 by omega, show k.val ≠ 46 by omega]
      have hrest : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val ≠ 45 ∧ j.val ≠ 46),
          (-(sgnXInt k j : ℝ)) = (-1 : ℝ) ^ (74 - k.val) := by
        calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val ≠ 45 ∧ j.val ≠ 46),
              (-(sgnXInt k j : ℝ))
            = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val ≠ 45 ∧ j.val ≠ 46), (-1 : ℝ) :=
                𝒬                 rfl fun j hj => by
                  have ⟨_, h45, h46⟩ := (𝒜.mp                 hj).2
                  simp [sgnXInt, h45, h46, show k.val ≠ 45 by omega, show k.val ≠ 46 by omega]
          _ = (-1 : ℝ) ^ (74 - k.val) := by
                rw [𝒱                ]
                have hc := congrArg 𝓙           hsplit
                rw [hcard_gt, 𝒳                             hdisj,
                  𝔎                (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at hc
                congr 1; omega
      rw [hpair, hrest, one_mul]
    · rw [if_neg hk1]
      by_cases hk45 : k.val = 45
      · rw [if_pos hk45]
        have hsplit : 𝒞.filter           (fun j : Fin 77 => k < j) =
            ({⟨46, by omega⟩} : Finset (Fin 77)) ∪
            (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val)) := by
          ext j; simp only [𝒜                , 𝒢              , true_and, 𝒪               ,
            𝒥                   , Fin.ext_iff, Fin.lt_def]; omega
        have hdisj : Disjoint ({⟨46, by omega⟩} : Finset (Fin 77))
            (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val)) := by
          rw [𝒦                   ]; intro j a b
          simp only [𝒥                   , 𝒜                , 𝒢              , true_and,
            Fin.ext_iff] at a b; omega
        rw [hsplit, 𝒲                 hdisj]
        have h46 : ∏ j ∈ ({⟨46, by omega⟩} : Finset (Fin 77)), (-(sgnXInt k j : ℝ)) = 1 := by
          simp [sgnXInt, hk45]
        have hge : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val), (-(sgnXInt k j : ℝ)) = 1 := by
          calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val), (-(sgnXInt k j : ℝ))
              = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val), (-1 : ℝ) :=
                  𝒬                 rfl fun j hj => by
                    have h := (𝒜.mp                 hj).2
                    simp [sgnXInt, hk45, show j.val ≠ 45 by omega, show j.val ≠ 46 by omega]
            _ = (-1 : ℝ) ^ 30 := by
                  rw [𝒱                ]
                  have hc : (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val)).card = 30 := by decide
                  rw [hc]
            _ = 1 := by norm_num
        rw [h46, hge, one_mul]
      · rw [if_neg hk45]
        by_cases hk46 : k.val = 46
        · rw [if_pos hk46]
          calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), (-(sgnXInt k j : ℝ))
              = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), (-1 : ℝ) :=
                  𝒬                 rfl fun j hj => by
                    have h := Fin.lt_def.mp (𝒜.mp                 hj).2
                    simp [sgnXInt, hk46, show j.val ≠ 45 by omega, show j.val ≠ 46 by omega]
            _ = (-1 : ℝ) ^ (76 - k.val) := by rw [𝒱                , hcard_gt]
            _ = 1 := by rw [hk46]; norm_num
        · rw [if_neg hk46]
          calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), (-(sgnXInt k j : ℝ))
              = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), (-1 : ℝ) :=
                  𝒬                 rfl fun j hj => by
                    have h := Fin.lt_def.mp (𝒜.mp                 hj).2
                    simp [sgnXInt, hk45, hk46, show j.val ≠ 45 by omega, show j.val ≠ 46 by omega]
            _ = (-1 : ℝ) ^ (76 - k.val) := by rw [𝒱                , hcard_gt]
  simp_rw [hrow]
  have hsplit : (𝒞           : Finset (Fin 77)) =
      (𝒞.filter           (fun k : Fin 77 => k.val < 45)) ∪
      ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)) ∪
      (𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val)) := by
    ext k; simp only [𝒢              , 𝒪               , 𝒜                , 𝒯                ,
      𝒥                   , true_and, true_iff, Fin.ext_iff]; omega
  rw [hsplit, 𝒲                , 𝒲                ]
  · have h1 : ∏ k ∈ 𝒞.filter           (fun k : Fin 77 => k.val < 45),
        (if k.val < 45 then (-1 : ℝ) ^ (74 - k.val) else if k.val = 45 then 1
          else if k.val = 46 then 1 else (-1 : ℝ) ^ (76 - k.val)) = 1 := by
      calc ∏ k ∈ 𝒞.filter           (fun k : Fin 77 => k.val < 45),
            (if k.val < 45 then (-1 : ℝ) ^ (74 - k.val) else if k.val = 45 then 1
              else if k.val = 46 then 1 else (-1 : ℝ) ^ (76 - k.val))
          = ∏ k ∈ 𝒞.filter           (fun k : Fin 77 => k.val < 45), (-1 : ℝ) ^ (74 - k.val) :=
              𝒬                 rfl fun k hk => by simp [(𝒜.mp                 hk).2]
        _ = (-1 : ℝ) ^ (∑ k ∈ 𝒞.filter           (fun k : Fin 77 => k.val < 45), (74 - k.val)) :=
              𝓃                          _ _ _
        _ = (-1 : ℝ) ^ 2340 := by
              have hs : ∑ k ∈ 𝒞.filter           (fun k : Fin 77 => k.val < 45), (74 - k.val) = 2340 := by decide
              rw [hs]
        _ = 1 := by norm_num
    have h2 : ∏ k ∈ ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)),
        (if k.val < 45 then (-1 : ℝ) ^ (74 - k.val) else if k.val = 45 then 1
          else if k.val = 46 then 1 else (-1 : ℝ) ^ (76 - k.val)) = 1 := by
      rw [𝓑                (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      norm_num
    have h3 : ∏ k ∈ 𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val),
        (if k.val < 45 then (-1 : ℝ) ^ (74 - k.val) else if k.val = 45 then 1
          else if k.val = 46 then 1 else (-1 : ℝ) ^ (76 - k.val)) = -1 := by
      calc ∏ k ∈ 𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val),
            (if k.val < 45 then (-1 : ℝ) ^ (74 - k.val) else if k.val = 45 then 1
              else if k.val = 46 then 1 else (-1 : ℝ) ^ (76 - k.val))
          = ∏ k ∈ 𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val), (-1 : ℝ) ^ (76 - k.val) :=
              𝒬                 rfl fun k hk => by
                have h := (𝒜.mp                 hk).2
                simp [show ¬(k.val < 45) by omega, show k.val ≠ 45 by omega, show k.val ≠ 46 by omega]
        _ = (-1 : ℝ) ^ (∑ k ∈ 𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val), (76 - k.val)) :=
              𝓃                          _ _ _
        _ = (-1 : ℝ) ^ 435 := by
              have hs : ∑ k ∈ 𝒞.filter           (fun k : Fin 77 => 47 ≤ k.val), (76 - k.val) = 435 := by decide
              rw [hs]
        _ = -1 := by norm_num
    rw [h1, h2, h3]; norm_num
  · rw [𝒦                   ]; intro k a b
    simp only [𝒜                , 𝒢              , true_and, 𝒯                ,
      𝒥                   , Fin.ext_iff] at a b; omega
  · rw [𝒦                   ]; intro k a b
    simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒯                ,
      𝒥                   , Fin.ext_iff] at a b; omega

lemma half_angle_pyth {dx dz c u v sgn : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (hdx : dx = c * (2 * u * v)) (hdz : dz = c * (u ^ 2 - v ^ 2))
    (hsgn : sgn * |v| = v) (huv : 0 < u ^ 2 + v ^ 2) :
    let r := 𝒰         (dx ^ 2 + dz ^ 2)
    𝒰         ((1 + dz / r) / 2) = u / 𝒰         (u ^ 2 + v ^ 2) ∧
    sgn * 𝒰         ((1 - dz / r) / 2) = v / 𝒰         (u ^ 2 + v ^ 2) := by
  have hsq : dx ^ 2 + dz ^ 2 = (c * (u ^ 2 + v ^ 2)) ^ 2 := by
    rw [hdx, hdz]; ring
  have hr : 𝒰         (dx ^ 2 + dz ^ 2) = c * (u ^ 2 + v ^ 2) := by
    rw [hsq, 𝓥            (by positivity)]
  have hc_ne : c ≠ 0 := hc.ne'
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := huv.ne'
  constructor
  · rw [hr, hdz]
    have h1 : (1 + c * (u ^ 2 - v ^ 2) / (c * (u ^ 2 + v ^ 2))) / 2 = u ^ 2 / (u ^ 2 + v ^ 2) := by
      field_simp [hc_ne, huv_ne]; ring
    rw [h1, 𝔛             (sq_nonneg u), 𝓥            hu]
  · rw [hr, hdz]
    have h2 : (1 - c * (u ^ 2 - v ^ 2) / (c * (u ^ 2 + v ^ 2))) / 2 = v ^ 2 / (u ^ 2 + v ^ 2) := by
      field_simp [hc_ne, huv_ne]; ring
    rw [h2, 𝔛             (sq_nonneg v), 𝓆                  , ← mul_div_assoc, hsgn]

def limUV (i j : Fin 77) : ℝ × ℝ :=
  if i.val < 45 then
    if j.val = 45 then (1, -15)
    else if j.val = 46 then (3, -10)
    else if i < j then (0, 1) else (1, 0)
  else if i.val = 45 then
    if j.val < 45 then (15, 1)
    else if j.val = 46 then (13, -15)
    else (5, 9)
  else if i.val = 46 then
    if j.val < 45 then (10, 3)
    else if j.val = 45 then (15, 13)
    else (1, 1)
  else
    if j.val = 45 then (9, -5)
    else if j.val = 46 then (1, -1)
    else if i < j then (0, 1) else (1, 0)

noncomputable def limNorm (i j : Fin 77) : ℝ :=
  𝒰         ((limUV i j).1 ^ 2 + (limUV i j).2 ^ 2)

noncomputable def limLift (p : Idx 77) : ℝ × ℝ :=
  ((limUV p.1.1 p.1.2).1 / limNorm p.1.1 p.1.2,
   (limUV p.1.1 p.1.2).2 / limNorm p.1.1 p.1.2)

lemma limNorm_pos (i j : Fin 77) : 0 < limNorm i j := by
  unfold limNorm limUV
  split_ifs <;> positivity

lemma tendsto_realLift_one (p : Idx 77) :
    Filter.Tendsto (fun ε : ℝ => realLift ε 1 p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (limLift p)) := by
  have hz_tend : ∀ k : Fin 77, Filter.Tendsto (fun ε : ℝ => zPt ε k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (zLim k)) := by
    intro k
    unfold zPt zLim
    split_ifs
    · have : Filter.Tendsto (fun ε : ℝ => ε * (k.val : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (k.val : ℝ))) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using this
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · have : Filter.Tendsto (fun ε : ℝ => 364 + ε * ((k.val - 46 : ℕ) : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (364 + 0 * ((k.val - 46 : ℕ) : ℝ))) :=
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using this
  have hnonaxial : ∀ (c u v : ℝ), 0 < c → 0 ≤ u → 0 < u ^ 2 + v ^ 2 →
      xCoeff p.1.1 - xCoeff p.1.2 = c * (2 * u * v) →
      zLim p.1.1 - zLim p.1.2 = c * (u ^ 2 - v ^ 2) →
      sgnX p * |v| = v →
      limUV p.1.1 p.1.2 = (u, v) →
      Filter.Tendsto (fun ε : ℝ => realLift ε 1 p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (limLift p)) := by
    intro c u v hc hu huv hdx hdz hsgn hlim
    have hdz_t : Filter.Tendsto (fun ε : ℝ => zPt ε p.1.1 - zPt ε p.1.2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (zLim p.1.1 - zLim p.1.2)) :=
      (hz_tend p.1.1).sub (hz_tend p.1.2)
    have hr_lim_pos : 0 < (xCoeff p.1.1 - xCoeff p.1.2) ^ 2 + (zLim p.1.1 - zLim p.1.2) ^ 2 := by
      rw [hdx, hdz]
      have : (c * (2 * u * v)) ^ 2 + (c * (u ^ 2 - v ^ 2)) ^ 2 = (c * (u ^ 2 + v ^ 2)) ^ 2 := by ring
      rw [this]; positivity
    have hr_t : Filter.Tendsto (fun ε : ℝ => 𝒰         ((1 * (xCoeff p.1.1 - xCoeff p.1.2)) ^ 2 +
        (zPt ε p.1.1 - zPt ε p.1.2) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (𝒰         ((xCoeff p.1.1 - xCoeff p.1.2) ^ 2 + (zLim p.1.1 - zLim p.1.2) ^ 2))) := by
      simpa only [one_mul] using ((tendsto_const_nhds.add (hdz_t.pow 2)).sqrt)
    have hdiv_t := hdz_t.div hr_t (𝓲.mpr             hr_lim_pos).ne'
    have h1_t : Filter.Tendsto (fun ε : ℝ => (realLift ε 1 p).1)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (𝒰         ((1 + (zLim p.1.1 - zLim p.1.2) /
          𝒰         ((xCoeff p.1.1 - xCoeff p.1.2) ^ 2 + (zLim p.1.1 - zLim p.1.2) ^ 2)) / 2))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add hdiv_t).div_const 2).sqrt
    have h2_t : Filter.Tendsto (fun ε : ℝ => (realLift ε 1 p).2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sgnX p * 𝒰         ((1 - (zLim p.1.1 - zLim p.1.2) /
          𝒰         ((xCoeff p.1.1 - xCoeff p.1.2) ^ 2 + (zLim p.1.1 - zLim p.1.2) ^ 2)) / 2))) :=
      (tendsto_const_nhds (x := sgnX p)).mul
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_t).div_const 2).sqrt)
    have hpair := h1_t.prodMk_nhds h2_t
    obtain ⟨h1, h2⟩ := half_angle_pyth hc hu hdx hdz hsgn huv
    have hlim_eq : (𝒰         ((1 + (zLim p.1.1 - zLim p.1.2) /
          𝒰         ((xCoeff p.1.1 - xCoeff p.1.2) ^ 2 + (zLim p.1.1 - zLim p.1.2) ^ 2)) / 2),
        sgnX p * 𝒰         ((1 - (zLim p.1.1 - zLim p.1.2) /
          𝒰         ((xCoeff p.1.1 - xCoeff p.1.2) ^ 2 + (zLim p.1.1 - zLim p.1.2) ^ 2)) / 2)) =
        limLift p := by
      simp only [limLift, limNorm, hlim, h1, h2]
    rw [hlim_eq] at hpair
    exact hpair
  have haxial : xCoeff p.1.1 = xCoeff p.1.2 →
      (if p.1.1 < p.1.2 then ((0 : ℝ), (1 : ℝ)) else (1, 0)) = limLift p →
      Filter.Tendsto (fun ε : ℝ => realLift ε 1 p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (limLift p)) := by
    intro hx hlim
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), realLift ε 1 p = limLift p := by
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hmem] with ε hε
      rw [← hlim]
      unfold realLift
      rw [hx, sub_self, mul_zero]
      have hsgn1 : sgnX p = 1 := by
        unfold sgnX sgnXInt
        unfold xCoeff at hx
        split_ifs at hx ⊢ <;> first | omega | linarith | norm_num
      rcases lt_or_gt_of_ne p.2 with hlt | hgt
      · have hdz : zPt ε p.1.1 - zPt ε p.1.2 < 0 := sub_neg.mpr (zPt_strictMono hε.1 hε.2 hlt)
        have hsq : 𝒰         ((zPt ε p.1.1 - zPt ε p.1.2) ^ 2) = -(zPt ε p.1.1 - zPt ε p.1.2) := by
          rw [𝓆                  , abs_of_neg hdz]
        have hdiv : (zPt ε p.1.1 - zPt ε p.1.2) / (-(zPt ε p.1.1 - zPt ε p.1.2)) = -1 := by
          have hne := hdz.ne; field_simp [hne]
        simp only [hlt, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, hsq, hdiv, hsgn1]
        norm_num
      · have hdz : 0 < zPt ε p.1.1 - zPt ε p.1.2 := sub_pos.mpr (zPt_strictMono hε.1 hε.2 hgt)
        have hnot : ¬(p.1.1 < p.1.2) := not_lt.mpr hgt.le
        simp only [hnot, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, 𝓥            hdz.le, div_self hdz.ne']
        norm_num
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hne : p.1.1 ≠ p.1.2 := p.2
  by_cases hi1 : p.1.1.val < 45
  · by_cases hj45 : p.1.2.val = 45
    · exact hnonaxial (3 / 2) 1 (-15) (by norm_num) (by norm_num) (by norm_num)
        (by simp [xCoeff, hj45, show p.1.1.val ≠ 45 by omega, show p.1.1.val ≠ 46 by omega]; norm_num)
        (by simp [zLim, hi1, hj45]; norm_num)
        (by simp [sgnX, sgnXInt, hj45, show p.1.1.val ≠ 45 by omega, show p.1.1.val ≠ 46 by omega])
        (by simp [limUV, hi1, hj45])
    · by_cases hj46 : p.1.2.val = 46
      · exact hnonaxial 4 3 (-10) (by norm_num) (by norm_num) (by norm_num)
          (by simp [xCoeff, hj46, show p.1.1.val ≠ 45 by omega, show p.1.1.val ≠ 46 by omega]; norm_num)
          (by simp [zLim, hi1, hj46]; norm_num)
          (by simp [sgnX, sgnXInt, hj46, show p.1.1.val ≠ 45 by omega, show p.1.1.val ≠ 46 by omega])
          (by simp [limUV, hi1, hj46])
      · exact haxial
          (by simp [xCoeff, hj45, hj46, show p.1.1.val ≠ 45 by omega, show p.1.1.val ≠ 46 by omega])
          (by unfold limLift limNorm limUV; simp only [hi1, hj45, hj46, ↓reduceIte]; split_ifs <;> norm_num)
  · by_cases hi45 : p.1.1.val = 45
    · by_cases hj1 : p.1.2.val < 45
      · exact hnonaxial (3 / 2) 15 1 (by norm_num) (by norm_num) (by norm_num)
          (by simp [xCoeff, hi45, show p.1.2.val ≠ 45 by omega, show p.1.2.val ≠ 46 by omega]; norm_num)
          (by simp [zLim, hi45, hj1]; norm_num)
          (by simp [sgnX, sgnXInt, hi45, show p.1.2.val ≠ 45 by omega, show p.1.2.val ≠ 46 by omega])
          (by simp [limUV, hi45, hj1])
      · by_cases hj46 : p.1.2.val = 46
        · exact hnonaxial (1 / 2) 13 (-15) (by norm_num) (by norm_num) (by norm_num)
            (by simp [xCoeff, hi45, hj46]; norm_num)
            (by simp [zLim, hi45, hj46]; norm_num)
            (by simp [sgnX, sgnXInt, hi45, hj46])
            (by simp [limUV, hi45, hj46])
        · have hj45 : p.1.2.val ≠ 45 := fun h => hne (Fin.ext (hi45.trans h.symm))
          exact hnonaxial (1 / 2) 5 9 (by norm_num) (by norm_num) (by norm_num)
            (by simp [xCoeff, hi45, hj45, hj46]; norm_num)
            (by simp [zLim, hi45, hj1, hj45]; norm_num)
            (by simp [sgnX, sgnXInt, hi45, hj45, hj46])
            (by simp [limUV, hi45, hj1, hj46])
    · by_cases hi46 : p.1.1.val = 46
      · by_cases hj1 : p.1.2.val < 45
        · exact hnonaxial 4 10 3 (by norm_num) (by norm_num) (by norm_num)
            (by simp [xCoeff, hi46, show p.1.2.val ≠ 45 by omega, show p.1.2.val ≠ 46 by omega]; norm_num)
            (by simp [zLim, hi46, hj1]; norm_num)
            (by simp [sgnX, sgnXInt, hi46, show p.1.2.val ≠ 45 by omega, show p.1.2.val ≠ 46 by omega])
            (by simp [limUV, hi46, hj1])
        · by_cases hj45 : p.1.2.val = 45
          · exact hnonaxial (1 / 2) 15 13 (by norm_num) (by norm_num) (by norm_num)
              (by simp [xCoeff, hi46, hj45]; norm_num)
              (by simp [zLim, hi46, hj45]; norm_num)
              (by simp [sgnX, sgnXInt, hi46, hj45])
              (by simp [limUV, hi46, hj45])
          · have hj46 : p.1.2.val ≠ 46 := fun h => hne (Fin.ext (hi46.trans h.symm))
            exact hnonaxial 120 1 1 (by norm_num) (by norm_num) (by norm_num)
              (by simp [xCoeff, hi46, hj45, hj46]; norm_num)
              (by simp [zLim, hi46, hj1, hj45])
              (by simp [sgnX, sgnXInt, hi46, hj45, hj46])
              (by simp [limUV, hi46, hj1, hj45])
      · by_cases hj45 : p.1.2.val = 45
        · exact hnonaxial (1 / 2) 9 (-5) (by norm_num) (by norm_num) (by norm_num)
            (by simp [xCoeff, hi45, hi46, hj45]; norm_num)
            (by simp [zLim, hi1, hi45, hj45]; norm_num)
            (by simp [sgnX, sgnXInt, hi45, hi46, hj45])
            (by simp [limUV, hi1, hi45, hi46, hj45])
        · by_cases hj46 : p.1.2.val = 46
          · exact hnonaxial 120 1 (-1) (by norm_num) (by norm_num) (by norm_num)
              (by simp [xCoeff, hi45, hi46, hj46]; norm_num)
              (by simp [zLim, hi1, hi45, hj46])
              (by simp [sgnX, sgnXInt, hi45, hi46, hj46])
              (by simp [limUV, hi1, hi45, hi46, hj46])
          · exact haxial
              (by simp [xCoeff, hi45, hi46, hj45, hj46])
              (by unfold limLift limNorm limUV; simp only [hi1, hi45, hi46, hj45, hj46, ↓reduceIte]; split_ifs <;> norm_num)

noncomputable def rowScale (k : Fin 77) : ℝ :=
  ∏ j ∈ 𝒞.filter           (· ≠ k), (limNorm k j)⁻¹

lemma rowScale_pos (k : Fin 77) : 0 < rowScale k :=
  𝔔               fun j _ => inv_pos.mpr (limNorm_pos k j)

lemma realVertexPoly'_limLift (k : Fin 77) :
    realVertexPoly' limLift k = C (rowScale k) * (ratRowPoly k).map (𝓫           ℝ) := by
  have hfactor : realVertexPoly' limLift k =
      C (rowScale k) * ∏ j ∈ 𝒞.filter           (· ≠ k),
        (C (limUV k j).1 * X - C (limUV k j).2) := by
    unfold realVertexPoly' rowScale
    have hsplit : (𝒞           : Finset (Fin 77)) = insert k (𝒞.filter           (· ≠ k)) := by
      ext j; by_cases h : j = k <;> simp [h]
    nth_rw 1 [hsplit]
    rw [𝓌                  (by simp)]
    simp only [↓reduceDIte, one_mul, map_prod, ← 𝓔                      ]
    refine 𝒬                 rfl fun j hj => ?_
    have hne : k ≠ j := (𝒜.mp                 hj).2.symm
    simp only [hne, ↓reduceDIte, limLift]
    rw [div_eq_inv_mul, div_eq_inv_mul, map_mul, map_mul]
    ring
  rw [hfactor]
  congr 1
  have hcard_lt45 : (𝒞.filter           (fun j : Fin 77 => j.val < 45)).card = 45 := by decide
  have hcard_ge47 : (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val)).card = 30 := by decide
  have hne4546 : (⟨45, by omega⟩ : Fin 77) ≠ ⟨46, by omega⟩ := by decide
  by_cases hk1 : k.val < 45
  · have hsplit : 𝒞.filter           (· ≠ k) =
        (𝒞.filter           (fun j : Fin 77 => j < k)) ∪
        (𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val < 45)) ∪
        ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)) ∪
        (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val)) := by
      ext j
      simp only [𝒜                , 𝒢              , true_and, 𝒪               , 𝒯                ,
        𝒥                   , Fin.ext_iff, Fin.lt_def]
      omega
    rw [hsplit, 𝒲                , 𝒲                , 𝒲                ]
    · have h1 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j < k),
          (C (limUV k j).1 * X - C (limUV k j).2) = X ^ k.val := by
        calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j < k),
              (C (limUV k j).1 * X - C (limUV k j).2)
            = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => j < k), (X : Polynomial ℝ) :=
                𝒬                 rfl fun j hj => by
                  have h := (𝒜.mp                 hj).2
                  have hj45 : j.val ≠ 45 := by have := Fin.lt_def.mp h; omega
                  have hj46 : j.val ≠ 46 := by have := Fin.lt_def.mp h; omega
                  have hnot : ¬(k < j) := not_lt.mpr h.le
                  simp [limUV, hk1, hj45, hj46, hnot]
          _ = X ^ k.val := by rw [𝒱                , card_filter_lt_fin77 k]
      have h2 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val < 45),
          (C (limUV k j).1 * X - C (limUV k j).2) = (-1 : Polynomial ℝ) ^ (44 - k.val) := by
        calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val < 45),
              (C (limUV k j).1 * X - C (limUV k j).2)
            = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val < 45), (-1 : Polynomial ℝ) :=
                𝒬                 rfl fun j hj => by
                  have ⟨h1, h2⟩ := (𝒜.mp                 hj).2
                  have hj45 : j.val ≠ 45 := by omega
                  have hj46 : j.val ≠ 46 := by omega
                  simp [limUV, hk1, hj45, hj46, h1]
          _ = (-1 : Polynomial ℝ) ^ (44 - k.val) := by
                rw [𝒱                ]
                have hcard : (𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val < 45)).card = 44 - k.val := by
                  have hsub : 𝒞.filter           (fun j : Fin 77 => j.val < 45) =
                      (𝒞.filter           (fun j : Fin 77 => j < k)) ∪ {k} ∪
                      (𝒞.filter           (fun j : Fin 77 => k < j ∧ j.val < 45)) := by
                    ext j; simp only [𝒜                , 𝒢              , true_and, 𝒪               ,
                      𝒥                   , Fin.ext_iff, Fin.lt_def]; omega
                  have hc := congrArg 𝓙           hsub
                  rw [hcard_lt45, 𝒳                            , 𝒳                            ,
                    card_filter_lt_fin77 k, 𝓘                    ] at hc
                  · omega
                  · rw [𝒦                   ]; intro j a b
                    simp only [𝒜                , 𝒢              , true_and, 𝒥                   ,
                      Fin.ext_iff, Fin.lt_def] at a b; omega
                  · rw [𝒦                   ]; intro j a b
                    simp only [𝒪               , 𝒜                , 𝒢              , true_and,
                      𝒥                   , Fin.ext_iff, Fin.lt_def] at a b; omega
                rw [hcard]
      have h3 : ∏ j ∈ ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)),
          (C (limUV k j).1 * X - C (limUV k j).2) = qLowPoly.map (𝓫           ℝ) := by
        rw [𝓑                hne4546]
        simp only [limUV, hk1, ↓reduceIte, show (46 : ℕ) ≠ 45 by omega, qLowPoly, 𝓵                 ,
          𝓅                 , 𝓊               , 𝓋                 ,
          map_neg, map_one, map_ofNat, 𝓯                   ]
        ring
      have h4 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val),
          (C (limUV k j).1 * X - C (limUV k j).2) = (-1 : Polynomial ℝ) ^ 30 := by
        calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val),
              (C (limUV k j).1 * X - C (limUV k j).2)
            = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val), (-1 : Polynomial ℝ) :=
                𝒬                 rfl fun j hj => by
                  have h := (𝒜.mp                 hj).2
                  have hj45 : j.val ≠ 45 := by omega
                  have hj46 : j.val ≠ 46 := by omega
                  have hlt : k < j := Fin.lt_def.mpr (by omega)
                  simp [limUV, hk1, hj45, hj46, hlt]
          _ = (-1 : Polynomial ℝ) ^ 30 := by rw [𝒱                , hcard_ge47]
      rw [h1, h2, h3, h4]
      simp only [ratRowPoly, hk1, ↓reduceIte, 𝓅                 , 𝓋                 ,
        𝓴                 , 𝓛                 , 𝓊               ]
      have hexp : 74 - k.val = (44 - k.val) + 30 := by omega
      rw [hexp, pow_add]
      ring
    · rw [𝒦                   ]; intro j a b
      simp only [𝒜                , 𝒢              , true_and, Fin.lt_def] at a b; omega
    · rw [𝒦                   ]; intro j a b
      simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒯                ,
        𝒥                   , Fin.ext_iff, Fin.lt_def] at a b; omega
    · rw [𝒦                   ]; intro j a b
      simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒯                ,
        𝒥                   , Fin.ext_iff, Fin.lt_def] at a b; omega
  · by_cases hk45 : k.val = 45
    · have hsplit : 𝒞.filter           (· ≠ k) =
          (𝒞.filter           (fun j : Fin 77 => j.val < 45)) ∪
          ({⟨46, by omega⟩} : Finset (Fin 77)) ∪
          (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val)) := by
        ext j; simp only [𝒜                , 𝒢              , true_and, 𝒪               ,
          𝒥                   , Fin.ext_iff]; omega
      rw [hsplit, 𝒲                , 𝒲                ]
      · have h1 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45),
            (C (limUV k j).1 * X - C (limUV k j).2) = (C 15 * X - C 1) ^ 45 := by
          calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45),
                (C (limUV k j).1 * X - C (limUV k j).2)
              = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45), (C 15 * X - C 1 : Polynomial ℝ) :=
                  𝒬                 rfl fun j hj => by simp [limUV, hk45, (𝒜.mp                 hj).2]
            _ = (C 15 * X - C 1) ^ 45 := by rw [𝒱                , hcard_lt45]
        have h2 : ∏ j ∈ ({⟨46, by omega⟩} : Finset (Fin 77)),
            (C (limUV k j).1 * X - C (limUV k j).2) = C 13 * X - C (-15) := by
          simp [limUV, hk45]
        have h3 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val),
            (C (limUV k j).1 * X - C (limUV k j).2) = (C 5 * X - C 9) ^ 30 := by
          calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val),
                (C (limUV k j).1 * X - C (limUV k j).2)
              = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val), (C 5 * X - C 9 : Polynomial ℝ) :=
                  𝒬                 rfl fun j hj => by
                    have h := (𝒜.mp                 hj).2
                    simp [limUV, hk45, show ¬(j.val < 45) by omega, show j.val ≠ 46 by omega]
            _ = (C 5 * X - C 9) ^ 30 := by rw [𝒱                , hcard_ge47]
        rw [h1, h2, h3]
        simp [ratRowPoly, hk45, pAPoly]
      · rw [𝒦                   ]; intro j a b
        simp only [𝒜                , 𝒢              , true_and, 𝒥                   , Fin.ext_iff] at a b; omega
      · rw [𝒦                   ]; intro j a b
        simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒥                   ,
          Fin.ext_iff] at a b; omega
    · by_cases hk46 : k.val = 46
      · have hsplit : 𝒞.filter           (· ≠ k) =
            (𝒞.filter           (fun j : Fin 77 => j.val < 45)) ∪
            ({⟨45, by omega⟩} : Finset (Fin 77)) ∪
            (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val)) := by
          ext j; simp only [𝒜                , 𝒢              , true_and, 𝒪               ,
            𝒥                   , Fin.ext_iff]; omega
        rw [hsplit, 𝒲                , 𝒲                ]
        · have h1 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45),
              (C (limUV k j).1 * X - C (limUV k j).2) = (C 10 * X - C 3) ^ 45 := by
            calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45),
                  (C (limUV k j).1 * X - C (limUV k j).2)
                = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45), (C 10 * X - C 3 : Polynomial ℝ) :=
                    𝒬                 rfl fun j hj => by simp [limUV, hk46, (𝒜.mp                 hj).2]
              _ = (C 10 * X - C 3) ^ 45 := by rw [𝒱                , hcard_lt45]
          have h2 : ∏ j ∈ ({⟨45, by omega⟩} : Finset (Fin 77)),
              (C (limUV k j).1 * X - C (limUV k j).2) = C 15 * X - C 13 := by
            simp [limUV, hk46]
          have h3 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val),
              (C (limUV k j).1 * X - C (limUV k j).2) = (C 1 * X - C 1) ^ 30 := by
            calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val),
                  (C (limUV k j).1 * X - C (limUV k j).2)
                = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val), (C 1 * X - C 1 : Polynomial ℝ) :=
                    𝒬                 rfl fun j hj => by
                      have h := (𝒜.mp                 hj).2
                      simp [limUV, hk46, show ¬(j.val < 45) by omega, show j.val ≠ 45 by omega]
              _ = (C 1 * X - C 1) ^ 30 := by rw [𝒱                , hcard_ge47]
          rw [h1, h2, h3]
          simp [ratRowPoly, hk46, pBPoly]
        · rw [𝒦                   ]; intro j a b
          simp only [𝒜                , 𝒢              , true_and, 𝒥                   , Fin.ext_iff] at a b; omega
        · rw [𝒦                   ]; intro j a b
          simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒥                   ,
            Fin.ext_iff] at a b; omega
      · have hk47 : 47 ≤ k.val := by omega
        have hsplit : 𝒞.filter           (· ≠ k) =
            (𝒞.filter           (fun j : Fin 77 => j.val < 45)) ∪
            ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)) ∪
            (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val ∧ j < k)) ∪
            (𝒞.filter           (fun j : Fin 77 => k < j)) := by
          ext j
          simp only [𝒜                , 𝒢              , true_and, 𝒪               , 𝒯                ,
            𝒥                   , Fin.ext_iff, Fin.lt_def]
          omega
        rw [hsplit, 𝒲                , 𝒲                , 𝒲                ]
        · have h1 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45),
              (C (limUV k j).1 * X - C (limUV k j).2) = X ^ 45 := by
            calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45),
                  (C (limUV k j).1 * X - C (limUV k j).2)
                = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => j.val < 45), (X : Polynomial ℝ) :=
                    𝒬                 rfl fun j hj => by
                      have h := (𝒜.mp                 hj).2
                      have hj45 : j.val ≠ 45 := by omega
                      have hj46 : j.val ≠ 46 := by omega
                      have hnot : ¬(k < j) := by rw [Fin.lt_def]; omega
                      simp [limUV, hk1, hk45, hk46, hj45, hj46, hnot]
              _ = X ^ 45 := by rw [𝒱                , hcard_lt45]
          have h2 : ∏ j ∈ ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)),
              (C (limUV k j).1 * X - C (limUV k j).2) = qHighPoly.map (𝓫           ℝ) := by
            rw [𝓑                hne4546]
            simp only [limUV, hk1, hk45, hk46, ↓reduceIte, show (46 : ℕ) ≠ 45 by omega, qHighPoly,
              𝓵                 , 𝓅                 , 𝓊               ,
              𝓋                 , map_neg, map_one, map_ofNat, 𝓯                   ]
            ring
          have h3 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val ∧ j < k),
              (C (limUV k j).1 * X - C (limUV k j).2) = X ^ (k.val - 47) := by
            calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val ∧ j < k),
                  (C (limUV k j).1 * X - C (limUV k j).2)
                = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val ∧ j < k), (X : Polynomial ℝ) :=
                    𝒬                 rfl fun j hj => by
                      have ⟨h1, h2⟩ := (𝒜.mp                 hj).2
                      have hj45 : j.val ≠ 45 := by omega
                      have hj46 : j.val ≠ 46 := by omega
                      have hnot : ¬(k < j) := not_lt.mpr h2.le
                      simp [limUV, hk1, hk45, hk46, hj45, hj46, hnot]
              _ = X ^ (k.val - 47) := by
                    rw [𝒱                ]
                    have hcard : (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val ∧ j < k)).card = k.val - 47 := by
                      have hsub : 𝒞.filter           (fun j : Fin 77 => j < k) =
                          (𝒞.filter           (fun j : Fin 77 => j.val < 45)) ∪
                          ({⟨45, by omega⟩, ⟨46, by omega⟩} : Finset (Fin 77)) ∪
                          (𝒞.filter           (fun j : Fin 77 => 47 ≤ j.val ∧ j < k)) := by
                        ext j; simp only [𝒜                , 𝒢              , true_and, 𝒪               ,
                          𝒯                , 𝒥                   , Fin.ext_iff, Fin.lt_def]; omega
                      have hc := congrArg 𝓙           hsub
                      rw [card_filter_lt_fin77 k, 𝒳                            ,
                        𝒳                            , hcard_lt45, 𝔎                hne4546] at hc
                      · omega
                      · rw [𝒦                   ]; intro j a b
                        simp only [𝒜                , 𝒢              , true_and, 𝒯                ,
                          𝒥                   , Fin.ext_iff] at a b; omega
                      · rw [𝒦                   ]; intro j a b
                        simp only [𝒪               , 𝒜                , 𝒢              , true_and,
                          𝒯                , 𝒥                   , Fin.ext_iff] at a b; omega
                    rw [hcard]
          have h4 : ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j),
              (C (limUV k j).1 * X - C (limUV k j).2) = (-1 : Polynomial ℝ) ^ (29 - (k.val - 47)) := by
            calc ∏ j ∈ 𝒞.filter           (fun j : Fin 77 => k < j),
                  (C (limUV k j).1 * X - C (limUV k j).2)
                = ∏ _j ∈ 𝒞.filter           (fun j : Fin 77 => k < j), (-1 : Polynomial ℝ) :=
                    𝒬                 rfl fun j hj => by
                      have h := (𝒜.mp                 hj).2
                      have hj45 : j.val ≠ 45 := by have := Fin.lt_def.mp h; omega
                      have hj46 : j.val ≠ 46 := by have := Fin.lt_def.mp h; omega
                      simp [limUV, hk1, hk45, hk46, hj45, hj46, h]
              _ = (-1 : Polynomial ℝ) ^ (29 - (k.val - 47)) := by
                    rw [𝒱                ]
                    have hcard : (𝒞.filter           (fun j : Fin 77 => k < j)).card = 29 - (k.val - 47) := by
                      have hsub : (𝒞           : Finset (Fin 77)) =
                          (𝒞.filter           (fun j : Fin 77 => j < k)) ∪ {k} ∪
                          (𝒞.filter           (fun j : Fin 77 => k < j)) := by
                        ext j; simp only [𝒢              , 𝒪               , 𝒜                ,
                          𝒥                   , true_and, true_iff, Fin.ext_iff, Fin.lt_def]; omega
                      have hc := congrArg 𝓙           hsub
                      rw [𝒸               , 𝒵               , 𝒳                            ,
                        𝒳                            , card_filter_lt_fin77 k, 𝓘                    ] at hc
                      · have := k.isLt; omega
                      · rw [𝒦                   ]; intro j a b
                        simp only [𝒜                , 𝒢              , true_and, 𝒥                   ,
                          Fin.ext_iff, Fin.lt_def] at a b; omega
                      · rw [𝒦                   ]; intro j a b
                        simp only [𝒪               , 𝒜                , 𝒢              , true_and,
                          𝒥                   , Fin.ext_iff, Fin.lt_def] at a b; omega
                    rw [hcard]
          rw [h1, h2, h3, h4]
          simp only [ratRowPoly, hk1, hk45, hk46, ↓reduceIte, 𝓅                 , 𝓋                 ,
            𝓴                 , 𝓛                 , 𝓊               ]
          have hexp : k.val - 2 = 45 + (k.val - 47) := by omega
          rw [hexp, pow_add]
          ring
        · rw [𝒦                   ]; intro j a b
          simp only [𝒜                , 𝒢              , true_and, 𝒯                ,
            𝒥                   , Fin.ext_iff] at a b; omega
        · rw [𝒦                   ]; intro j a b
          simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒯                ,
            𝒥                   , Fin.ext_iff] at a b; omega
        · rw [𝒦                   ]; intro j a b
          simp only [𝒪               , 𝒜                , 𝒢              , true_and, 𝒯                ,
            𝒥                   , Fin.ext_iff, Fin.lt_def] at a b; omega

lemma det_limLift_pos : 0 < (realCoeffMatrix limLift).det := by
  have hM : realCoeffMatrix limLift =
      𝔒               rowScale * R.map (𝔬        : ℚ → ℝ) := by
    ext k j
    simp only [realCoeffMatrix, realVertexPoly'_limLift, 𝒩                     ,
      𝓰                   , Rat.coe_castHom, 𝔷                  , 𝔈               , R]
  rw [hM, 𝔗             , 𝓼                  ]
  have hRmap : (R.map (𝔬        : ℚ → ℝ)).det = (R.det : ℝ) := by
    have := RingHom.map_det (𝓫           ℝ) R
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [hRmap]
  have h1 : 0 < ∏ k : Fin 77, rowScale k := 𝔔               fun k _ => rowScale_pos k
  have h2 : (0 : ℝ) < (R.det : ℝ) := by exact_mod_cast R_det_pos
  exact mul_pos h1 h2

lemma tendsto_coeff_realVertexPoly' {α : Type*} {f : Filter α}
    (L : α → Idx 77 → ℝ × ℝ) (L0 : Idx 77 → ℝ × ℝ)
    (hL : ∀ p, Filter.Tendsto (fun a => L a p) f (nhds (L0 p))) (k : Fin 77) (m : ℕ) :
    Filter.Tendsto (fun a => (realVertexPoly' (L a) k).coeff m) f
      (nhds ((realVertexPoly' L0 k).coeff m)) := by
  have hgen : ∀ (S : Finset (Fin 77)) (m : ℕ),
      Filter.Tendsto (fun a => (∏ j ∈ S, if h : k = j then (1 : Polynomial ℝ)
        else C (L a ⟨(k, j), h⟩).1 * X - C (L a ⟨(k, j), h⟩).2).coeff m) f
        (nhds ((∏ j ∈ S, if h : k = j then (1 : Polynomial ℝ)
          else C (L0 ⟨(k, j), h⟩).1 * X - C (L0 ⟨(k, j), h⟩).2).coeff m)) := by
    intro S
    induction S using 𝓽                   with
    | empty =>
      intro m
      simp only [𝔃                ]
      exact tendsto_const_nhds
    | @insert j S hj ih =>
      intro m
      simp_rw [𝓌                  hj]
      by_cases hkj : k = j
      · simp_rw [dif_pos hkj, one_mul]
        exact ih m
      · simp_rw [dif_neg hkj]
        have h1 : Filter.Tendsto (fun a => (L a ⟨(k, j), hkj⟩).1) f (nhds (L0 ⟨(k, j), hkj⟩).1) :=
          (continuous_fst.tendsto _).comp (hL _)
        have h2 : Filter.Tendsto (fun a => (L a ⟨(k, j), hkj⟩).2) f (nhds (L0 ⟨(k, j), hkj⟩).2) :=
          (continuous_snd.tendsto _).comp (hL _)
        cases m with
        | zero =>
          have hstep : ∀ (M : Idx 77 → ℝ × ℝ), ((C (M ⟨(k, j), hkj⟩).1 * X - C (M ⟨(k, j), hkj⟩).2) *
              ∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                else C (M ⟨(k, x), h⟩).1 * X - C (M ⟨(k, x), h⟩).2).coeff 0 =
              -((M ⟨(k, j), hkj⟩).2 *
                (∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                  else C (M ⟨(k, x), h⟩).1 * X - C (M ⟨(k, x), h⟩).2).coeff 0) := by
            intro M
            rw [sub_mul, 𝒹                   , mul_assoc, 𝒩                     ,
              𝓢                          , mul_zero, zero_sub, 𝒩                     ]
          simp_rw [hstep]
          exact (h2.mul (ih 0)).neg
        | succ m' =>
          have hstep : ∀ (M : Idx 77 → ℝ × ℝ), ((C (M ⟨(k, j), hkj⟩).1 * X - C (M ⟨(k, j), hkj⟩).2) *
              ∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                else C (M ⟨(k, x), h⟩).1 * X - C (M ⟨(k, x), h⟩).2).coeff (m' + 1) =
              (M ⟨(k, j), hkj⟩).1 *
                (∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                  else C (M ⟨(k, x), h⟩).1 * X - C (M ⟨(k, x), h⟩).2).coeff m' -
              (M ⟨(k, j), hkj⟩).2 *
                (∏ x ∈ S, if h : k = x then (1 : Polynomial ℝ)
                  else C (M ⟨(k, x), h⟩).1 * X - C (M ⟨(k, x), h⟩).2).coeff (m' + 1) := by
            intro M
            rw [sub_mul, 𝒹                   , mul_assoc, 𝒩                     ,
              𝓭                     , 𝒩                     ]
          simp_rw [hstep]
          exact (h1.mul (ih m')).sub (h2.mul (ih (m' + 1)))
  exact hgen 𝒞           m

lemma tendsto_matrix_det_gen {α ι : Type*} {f : Filter α} [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℝ) (M0 : Matrix ι ι ℝ)
    (hM : ∀ i j, Filter.Tendsto (fun a => M a i j) f (nhds (M0 i j))) :
    Filter.Tendsto (fun a => (M a).det) f (nhds M0.det) := by
  simp_rw [𝔉               ]
  refine tendsto_finsetSum _ fun σ _ => ?_
  refine Filter.Tendsto.const_smul ?_ _
  exact tendsto_finsetProd _ fun i _ => hM (σ i) i

lemma exists_zero_det_point :
    ∃ ε t : ℝ, 0 < ε ∧ ε < 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ (realCoeffMatrix (realLift ε t)).det = 0 := by
  have htend_det : Filter.Tendsto (fun ε : ℝ => (realCoeffMatrix (realLift ε 1)).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (realCoeffMatrix limLift).det) :=
    tendsto_matrix_det_gen (fun ε => realCoeffMatrix (realLift ε 1)) (realCoeffMatrix limLift)
      (fun k m => tendsto_coeff_realVertexPoly' (fun ε => realLift ε 1) limLift tendsto_realLift_one k m.val)
  have hev_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < (realCoeffMatrix (realLift ε 1)).det :=
    htend_det.eventually (Ioi_mem_nhds det_limLift_pos)
  have hev_Ioo : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε, ⟨hε_pos, hε_lt1⟩, hdet1_pos⟩ := (hev_Ioo.and hev_pos).exists
  have hcont_t : ContinuousOn (fun t : ℝ => (realCoeffMatrix (realLift ε t)).det) (Set.Icc 0 1) :=
    (continuous_det_realCoeffMatrix (fun t => realLift ε t) (continuous_realLift hε_pos hε_lt1)).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((realCoeffMatrix (realLift ε 0)).det)
      ((realCoeffMatrix (realLift ε 1)).det) := by
    rw [det_realLift_zero hε_pos hε_lt1]
    exact ⟨by norm_num, hdet1_pos.le⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hdet_zero⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont_t h0_mem
  exact ⟨ε, t, hε_pos, hε_lt1, ht0, ht1, hdet_zero⟩

end Arxiv190406426Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_06426.main) := by
  intro hmain
  obtain ⟨ε, t, hε0, hε1, ht0, _, hdet_zero⟩ := Arxiv190406426Disproof.exists_zero_det_point
  have hle := hmain
    (Arxiv190406426Disproof.Idx 77)
    (Arxiv190406426Disproof.H 77)
    (Arxiv190406426Disproof.H 77)
    (Arxiv190406426Disproof.typeAPairing 77)
    (Arxiv190406426Disproof.zVec 77)
    (Arxiv190406426Disproof.weightVec 77)
    (Arxiv190406426Disproof.mult 77)
    (Arxiv190406426Disproof.root_zVec_ne_zero 77)
    (Arxiv190406426Disproof.weight_coroot_eq_mult 77)
    (Arxiv190406426Disproof.xFamily ε t)
    (Arxiv190406426Disproof.cplxLift ε t)
    (Arxiv190406426Disproof.rootCoordinates_xFamily_ne_zero hε0 hε1 t)
    (Arxiv190406426Disproof.cplxLift_isHopfLift hε0 hε1 ht0)
  have hcol : OMA.S_arxiv_1904_06426.columnRank
      (Arxiv190406426Disproof.typeAPairing 77)
      (Arxiv190406426Disproof.zVec 77)
      (Arxiv190406426Disproof.mult 77)
      (OMA.S_arxiv_1904_06426.collinearLift
        (Arxiv190406426Disproof.typeAPairing 77)
        (Arxiv190406426Disproof.zVec 77)) = 77 :=
    Arxiv190406426Disproof.collinearRank_eq_n 77
  have hcdet : (Arxiv190406426Disproof.coeffMatrix 77 (Arxiv190406426Disproof.cplxLift ε t)).det = 0 := by
    change (Arxiv190406426Disproof.coeffMatrix 77
      (fun p => ((Arxiv190406426Disproof.realLift ε t p).1,
                 (Arxiv190406426Disproof.realLift ε t p).2))).det = 0
    rw [Arxiv190406426Disproof.coeffMatrix_cplxLift]
    have hmap : ((Arxiv190406426Disproof.realCoeffMatrix
        (Arxiv190406426Disproof.realLift ε t)).map 𝓩             ).det =
        ((Arxiv190406426Disproof.realCoeffMatrix
          (Arxiv190406426Disproof.realLift ε t)).det : ℂ) := by
      have := RingHom.map_det 𝓍                
        (Arxiv190406426Disproof.realCoeffMatrix (Arxiv190406426Disproof.realLift ε t))
      have hfn : (⇑𝓍                 : ℝ → ℂ) = 𝓩              := funext 𝓎                       
      simpa [RingHom.mapMatrix_apply, hfn] using this.symm
    rw [hmap, hdet_zero, 𝔰                  ]
  have hlt := Arxiv190406426Disproof.columnRank_lt_of_det_eq_zero 77
    (Arxiv190406426Disproof.cplxLift ε t) hcdet
  omega
