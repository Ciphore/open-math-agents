import FormalConjectures.ErdosProblems.«578»
open ENNReal renaming toReal_pow → 𝔃,toReal_sum → 𝔱,toReal_mul → 𝔲,tendsto_ofReal → 𝔳,ofReal_toReal → 𝔴,ofReal_one → 𝔵
open Filter renaming atTop → 𝓧,Tendsto → 𝓲
open Filter.Eventually renaming of_forall → 𝓛
open Finset renaming mem_filter → 𝒜,range → 𝒞,sum_congr → 𝒢,univ → 𝒦,sum_le_sum → 𝒩,mem_biUnion → 𝒬,mem_range → 𝒯,mem_powerset → 𝒱,mem_image → 𝒲,mem_univ → 𝒴,mem_sdiff → 𝒵,mem_powersetCard → 𝒶,disjoint_left → 𝒸,sum_le_sum_of_subset_of_nonneg → 𝒻,mul_sum → 𝒽,filter_subset → 𝒿,prod_div_distrib → 𝓀,sum_filter_add_sum_filter_not → 𝓁,card_univ → 𝓃,prod_pos → 𝓆,prod_mul_distrib → 𝓉,sum_filter → 𝓊,sum_fiberwise_of_maps_to → 𝓋,sum_comm → 𝓍,card_le_card_of_injOn → 𝓎,card_le_univ → 𝓏,card_le_card → 𝓐,card_biUnion → 𝓑,mem_map → 𝓓,sum_const → 𝓗,sum_tsub_distrib → 𝓘,sum_mul → 𝓙,card_filter_powersetCard_subset → 𝓚,prod_const → 𝓨,mem_union → 𝓬,mem_sigma → 𝓭,card_image_of_injective → 𝓮,card_union_of_disjoint → 𝓰,prod_pow_eq_pow_sum → 𝓳,inter_subset_left → 𝓵,card_powersetCard → 𝓶,not_disjoint_iff → 𝓹,card_image_iff → 𝓻,union_subset → 𝔀,prod_one_add → 𝔁,prod_le_prod → 𝔂,sum_eq_zero → 𝔈,card_eq_one → 𝔉,sum_subset → 𝔐,card_sigma → 𝔑,card_sdiff → 𝔒,card_equiv → 𝔓,ext_iff → 𝔙,union_subset_iff → 𝔶,sum_product → 𝔷,sum_nonneg → 𝔸,sum_insert → 𝔹,sum_image → 𝔾,sum_fiberwise → 𝕀,sum_eq_single → 𝕁,sum_empty → 𝕂,sum_div → 𝕃,sum_boole → 𝕄,sum_biUnion → 𝕆,sum_attach → 𝕊,subset_inter → 𝕌,subset_insert → 𝕍,sdiff_union_of_subset → 𝕎,sdiff_empty → 𝕏,range_mono → 𝕐,prod_range_add → 𝕒,prod_congr → 𝕓,not_nonempty_iff_eq_empty → 𝕔,mem_toList → 𝕕,mem_sym2_iff → 𝕖,mem_product → 𝕗,mem_inter → 𝕘,mem_insert_self → 𝕙,mem_compl → 𝕚,mem_coe → 𝕛,map_map → 𝕜,map_inter → 𝕝,inter_univ → 𝕞,inter_subset_right → 𝕟,insert_subset → 𝕠,filter_filter → 𝕡,ext → 𝕢,erase → 𝕣,eq_univ_of_card → 𝕤,coe_filter → 𝕥,card_union_le → 𝕦,card_union → 𝕧,card_sdiff_of_subset → 𝕨,card_range → 𝕩,card_pos → 𝕪,card_map → 𝕫,card_filter_le → 𝕬,card_eq_sum_card_fiberwise → 𝕭,card_bij' → 𝕮,card_biUnion_le → 𝕯,card_attach → 𝕰
open Fintype renaming card → 𝒥,card_sigma → 𝓒,ofFinite → 𝓔,card_coe → 𝓖,one_lt_card_iff_nontrivial → 𝓥,card_fin → 𝓪,card_pi → 𝓯,card_pos_iff → 𝓺,card_prod → 𝔅,card_perm → 𝔇,card_pos → 𝔏,card_subtype_le → 𝔫,card_subtype_compl → 𝔬,card_le_of_injective → 𝔭,card_fun → 𝔮,card_congr → 𝔯,card_compl_set → 𝔰
open Function renaming Injective → 𝓢,comp_def → 𝓿,update → 𝔎,comp_apply → 𝔪
open List renaming mem_map → 𝓼,mem_toFinset → 𝔖,toFinset_append → 𝖉,mem_cons → 𝖊,get_of_mem → 𝖋
open MeasureTheory renaming measure_ne_top → 𝔣,measureReal_le_one → 𝔤,measureReal_def → 𝔥
open Nat renaming choose → 𝒪,card_eq_fintype_card → 𝒳,cast_sub → 𝒷,factorial_mul_descFactorial → 𝒹,sub_pos_of_lt → 𝒾,cast_nonneg → 𝓂,factorial → 𝓅,card → 𝓈,choose_pos → 𝓌,descFactorial_pos → 𝓜,sub_le_sub_right → 𝓣,pow_le_pow_left → 𝓦,sub_add_cancel → 𝓩,descFactorial_eq_prod_range → 𝓱,sub_le → 𝓷,one_lt_pow → 𝓸,mul_comm → 𝓽,cast_mul → 𝓾,le_div_iff_mul_le → 𝔄,pow_le_pow_right → 𝔊,choose_two_right → 𝔍,floor_le_of_le → 𝔔,lt_succ_iff → 𝔞,cast_choose → 𝔟,floor_le → 𝔢,sub_sub → 𝔧,mul_pos → 𝔨
open Real renaming exp → 𝒰,sqrt → 𝓇,log → 𝓠,exp_pos → 𝓫,exp_nat_mul → 𝔘,exp_le_exp → 𝔜,exp_add → 𝔡,tendsto_exp_atBot → 𝕲,summable_pow_div_factorial → 𝕳,sqrt_one → 𝕴,sqrt_lt' → 𝕵,sqrt_le_sqrt → 𝕶,sq_sqrt → 𝕷,rpow_pos_of_pos → 𝕸,rpow_natCast → 𝕹,rpow_mul_natCast → 𝕺,rpow_le_rpow_of_exponent_ge → 𝕻,rpow_def_of_pos → 𝕼,pi_gt_three → 𝕽,one_sub_le_exp_neg → 𝕾,one_le_sqrt → 𝕿,norm_eq_abs → 𝖀,log_neg → 𝖁,log_le_sub_one_of_pos → 𝖂,log_inv → 𝖃,exp_zero → 𝖄,exp_one_lt_three → 𝖅,exp_log → 𝖆,continuous_exp → 𝖇,add_one_le_exp → 𝖈
open Set renaming ncard_eq_toFinset_card' → 𝓴,mem_ofPred_eq → 𝔗,mem_toFinset → 𝔛


/-!
# Riordan's hypercube containment theorem

The finite overlap and uniform-layer arguments and the cube isomorphism adapt
the merged proof of Erdos578.erdos_578 at commit 5675217d (PR 1126).
Its overlap argument is adapted from plby/lean-proofs,
src/latest/ErdosProblems/Erdos578.lean. The mathematical argument originates
in Oliver Riordan, Spanning subgraphs of random graphs (2000).

The certificate estimate is generalized to density above 1/4. The fixed-layer
bound is then transferred to the binomial model using the edge-count weights.
-/

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

/-- The vertices of the `d`-dimensional discrete cube. -/
abbrev CubeVertex (d : ℕ) := Fin d → ZMod 2

local instance twoNeZero : NeZero (2 : ℕ) := Nat.instNeZeroSucc

/-- The `d`-dimensional cube: two bit vectors are adjacent when they differ
in exactly one coordinate. -/
abbrev cubeGraph (d : ℕ) : SimpleGraph (CubeVertex d) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h ↦ by simpa [hammingDist_comm] using h⟩
  loopless := ⟨fun x h ↦ by simp [hammingDist] at h⟩

theorem card_cubeVertex (d : ℕ) : 𝒥            (CubeVertex d) = 2 ^ d := by
  simp [CubeVertex]

/-- The neighbours of a cube vertex are obtained by flipping one coordinate. -/
theorem cube_neighborFinset (d : ℕ) (v : CubeVertex d) :
    (cubeGraph d).neighborFinset v =
      𝒦.image           (fun i ↦ 𝔎               v i (v i + 1)) := by
  ext w
  simp only [mem_neighborFinset, 𝒲               , 𝒴              , true_and]
  constructor <;> intro h <;> simp_all +decide only [hammingDist, ne_eq]
  · obtain ⟨i, hi⟩ := 𝔉.mp                  h
    use i
    ext j
    by_cases hj : j = i <;> simp_all +decide [𝔙             ]
    · cases Fin.exists_fin_two.mp ⟨v i, rfl⟩ <;>
        cases Fin.exists_fin_two.mp ⟨w i, rfl⟩ <;>
        specialize hi i <;> simp_all +decide [ZMod]
    · specialize hi j
      aesop
  · obtain ⟨i, rfl⟩ := h
    rw [𝔉                 ]
    use i
    ext j
    by_cases hj : j = i <;> simp +decide [hj]

theorem cube_degree (d : ℕ) (v : CubeVertex d) : (cubeGraph d).degree v = d := by
  rw [SimpleGraph.degree, cube_neighborFinset, 𝓮                             ]
  · simp
  · intro i j h
    replace h := congr_fun h i
    by_cases hij : i = j <;> simp_all +decide

/-- `Q_d` has `d * 2^(d-1)` edges. -/
theorem cube_card_edges (d : ℕ) :
    (cubeGraph d).edgeFinset.card = d * 2 ^ (d - 1) := by
  have hdeg : ∀ v : CubeVertex d, (cubeGraph d).degree v = d := cube_degree d
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (cubeGraph d)
  simp_all +decide [mul_comm]
  cases d <;> simp_all +decide [pow_succ']
  linarith

/-- The finite universe of possible edges on a labelled vertex type. -/
def allEdges (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset

theorem card_allEdges (V : Type*) [Fintype V] [DecidableEq V] :
    (allEdges V).card = (𝒥            V).choose 2 := by
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- Convert a finite set of unordered pairs into the graph having precisely
its nondiagonal pairs as edges. -/
def graphOfEdges {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (S : Set (Sym2 V))

noncomputable instance graphOfEdgesEdgeSetFintype {V : Type*} [Fintype V]
    [DecidableEq V] (S : Finset (Sym2 V)) : Fintype (graphOfEdges S).edgeSet :=
  𝓔                _

/-- Relabel a finite edge set by a permutation of its vertices. -/
def permutedEdges {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm V) (S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  S.map σ.toEmbedding.sym2Map

@[simp] theorem card_permutedEdges {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm V) (S : Finset (Sym2 V)) :
    (permutedEdges σ S).card = S.card := by
  simp [permutedEdges]

/-- The edge set of the cube after a relabelling of all vertices. -/
def cubePattern (d : ℕ) (σ : Equiv.Perm (CubeVertex d)) :
    Finset (Sym2 (CubeVertex d)) :=
  permutedEdges σ (cubeGraph d).edgeFinset

@[simp] theorem card_cubePattern (d : ℕ) (σ : Equiv.Perm (CubeVertex d)) :
    (cubePattern d σ).card = d * 2 ^ (d - 1) := by
  simp [cubePattern, cube_card_edges]

theorem cubePattern_subset_allEdges (d : ℕ) (σ : Equiv.Perm (CubeVertex d)) :
    cubePattern d σ ⊆ allEdges (CubeVertex d) := by
  intro e he
  rw [cubePattern, permutedEdges, 𝓓             ] at he
  obtain ⟨e', he', rfl⟩ := he
  rw [allEdges, SimpleGraph.mem_edgeFinset]
  have hnd : ¬e'.IsDiag := by
    have := (cubeGraph d).not_isDiag_of_mem_edgeSet
      (SimpleGraph.mem_edgeFinset.mp he')
    exact this
  simpa [SimpleGraph.edgeSet_top, Sym2.isDiag_map σ.injective] using hnd

/-- Number of relabellings of the cube whose required edges all lie in `S`. -/
noncomputable def copyMultiplicity (d : ℕ)
    (S : Finset (Sym2 (CubeVertex d))) : ℕ := by
  classical
  exact ((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter
    fun σ ↦ cubePattern d σ ⊆ S).card

/-- A positive relabelling count gives an actual (not necessarily induced)
copy of the cube in the graph represented by `S`. -/
theorem cube_isContained_graphOfEdges_of_copyMultiplicity_pos (d : ℕ)
    {S : Finset (Sym2 (CubeVertex d))} (hpos : 0 < copyMultiplicity d S) :
    cubeGraph d ⊑ graphOfEdges S := by
  classical
  rw [copyMultiplicity, 𝕪              ] at hpos
  obtain ⟨σ, hσ⟩ := hpos
  simp only [𝒜                , 𝒴              , true_and] at hσ
  refine ⟨{ toHom :=
              { toFun := σ
                map_rel' := ?_ }
            injective' := σ.injective }⟩
  intro x y hxy
  rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj]
  constructor
  · have he : s(x, y) ∈ (cubeGraph d).edgeFinset := by simpa using hxy
    have hmap : s(σ x, σ y) ∈ cubePattern d σ := by
      rw [cubePattern, permutedEdges, 𝓓             ]
      exact ⟨s(x, y), he, by simp⟩
    exact hσ hmap
  · exact σ.injective.ne ((cubeGraph d).ne_of_adj hxy)

/-- The uniform `M`-edge sample space on the cube's labelled vertex set. -/
def fixedEdgeSamples (d M : ℕ) :
    Finset (Finset (Sym2 (CubeVertex d))) :=
  (allEdges (CubeVertex d)).powersetCard M

@[simp] theorem card_fixedEdgeSamples (d M : ℕ) :
    (fixedEdgeSamples d M).card =
      𝒪          ((2 ^ d).choose 2) M := by
  simp [fixedEdgeSamples, 𝓶                       , card_allEdges]

/-- Double-counting incidences between fixed-size samples and relabelled
cubes gives the exact first moment. -/
theorem sum_copyMultiplicity (d M : ℕ)
    (hM : d * 2 ^ (d - 1) ≤ M) :
    (∑ S ∈ fixedEdgeSamples d M, copyMultiplicity d S) =
      𝒥            (Equiv.Perm (CubeVertex d)) *
        𝒪          ((2 ^ d).choose 2 - d * 2 ^ (d - 1))
          (M - d * 2 ^ (d - 1)) := by
  classical
  let P : Finset (Equiv.Perm (CubeVertex d)) := 𝒦          
  have hcard (σ : Equiv.Perm (CubeVertex d)) :
      ((fixedEdgeSamples d M).filter fun S ↦ cubePattern d σ ⊆ S).card =
        𝒪          ((2 ^ d).choose 2 - d * 2 ^ (d - 1))
          (M - d * 2 ^ (d - 1)) := by
    rw [fixedEdgeSamples]
    simpa [card_allEdges, card_cubeVertex] using
      𝓚                                     
        (cubePattern d σ) (allEdges (CubeVertex d)) M
        (cubePattern_subset_allEdges d σ) (by simpa using hM)
  calc
    (∑ S ∈ fixedEdgeSamples d M, copyMultiplicity d S) =
        ∑ S ∈ fixedEdgeSamples d M,
          ∑ σ ∈ P, if cubePattern d σ ⊆ S then 1 else 0 := by
            apply 𝒢                rfl
            intro S hS
            simp [copyMultiplicity, P]
    _ = ∑ σ ∈ P, ∑ S ∈ fixedEdgeSamples d M,
          if cubePattern d σ ⊆ S then 1 else 0 := by
            exact 𝓍              
    _ = ∑ σ ∈ P,
          ((fixedEdgeSamples d M).filter fun S ↦ cubePattern d σ ⊆ S).card := by
            apply 𝒢                rfl
            intro σ hσ
            simp
    _ = _ := by simp [hcard, P]

/-- Exact second moment in the uniform `M`-edge model.  A pair of relabelled
cubes is present precisely when the union of its two edge patterns is
contained in the sample. -/
theorem sum_sq_copyMultiplicity (d M : ℕ)
    (hM : 2 * (d * 2 ^ (d - 1)) ≤ M) :
    (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S) ^ 2) =
      ∑ σ : Equiv.Perm (CubeVertex d),
        ∑ τ : Equiv.Perm (CubeVertex d),
          𝒪         
            ((2 ^ d).choose 2 - (cubePattern d σ ∪ cubePattern d τ).card)
            (M - (cubePattern d σ ∪ cubePattern d τ).card) := by
  classical
  let P : Finset (Equiv.Perm (CubeVertex d)) := 𝒦          
  have hunion_sub (σ τ : Equiv.Perm (CubeVertex d)) :
      cubePattern d σ ∪ cubePattern d τ ⊆ allEdges (CubeVertex d) :=
    𝔀                   (cubePattern_subset_allEdges d σ)
      (cubePattern_subset_allEdges d τ)
  have hunion_card (σ τ : Equiv.Perm (CubeVertex d)) :
      (cubePattern d σ ∪ cubePattern d τ).card ≤ M := by
    calc
      (cubePattern d σ ∪ cubePattern d τ).card ≤
          (cubePattern d σ).card + (cubePattern d τ).card :=
        𝕦                    (cubePattern d σ) (cubePattern d τ)
      _ = 2 * (d * 2 ^ (d - 1)) := by simp [two_mul]
      _ ≤ M := hM
  have hcard (σ τ : Equiv.Perm (CubeVertex d)) :
      ((fixedEdgeSamples d M).filter fun S ↦
          cubePattern d σ ∪ cubePattern d τ ⊆ S).card =
        𝒪         
          ((2 ^ d).choose 2 - (cubePattern d σ ∪ cubePattern d τ).card)
          (M - (cubePattern d σ ∪ cubePattern d τ).card) := by
    rw [fixedEdgeSamples]
    simpa [card_allEdges, card_cubeVertex] using
      𝓚                                     
        (cubePattern d σ ∪ cubePattern d τ) (allEdges (CubeVertex d)) M
        (hunion_sub σ τ) (hunion_card σ τ)
  have hsq (S : Finset (Sym2 (CubeVertex d))) :
      (copyMultiplicity d S) ^ 2 =
        ∑ σ ∈ P, ∑ τ ∈ P,
          if cubePattern d σ ⊆ S ∧ cubePattern d τ ⊆ S then 1 else 0 := by
    let A : Equiv.Perm (CubeVertex d) → Prop := fun σ ↦ cubePattern d σ ⊆ S
    have hinner (σ : Equiv.Perm (CubeVertex d)) :
        (∑ τ ∈ P, if A σ ∧ A τ then 1 else 0) =
          if A σ then (P.filter A).card else 0 := by
      by_cases hσ : A σ
      · simpa [hσ] using (𝕄                (R := ℕ) A P)
      · simp [hσ]
    change (P.filter A).card ^ 2 =
      ∑ σ ∈ P, ∑ τ ∈ P, if A σ ∧ A τ then 1 else 0
    simp_rw [hinner]
    rw [← 𝓊                 A]
    simp [pow_two]
  calc
    (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S) ^ 2) =
        ∑ S ∈ fixedEdgeSamples d M,
          ∑ σ ∈ P, ∑ τ ∈ P,
            if cubePattern d σ ⊆ S ∧ cubePattern d τ ⊆ S then 1 else 0 := by
              apply 𝒢                rfl
              intro S hS
              exact hsq S
    _ = ∑ σ ∈ P, ∑ τ ∈ P, ∑ S ∈ fixedEdgeSamples d M,
          if cubePattern d σ ⊆ S ∧ cubePattern d τ ⊆ S then 1 else 0 := by
            rw [𝓍              ]
            apply 𝒢                rfl
            intro σ hσ
            rw [𝓍              ]
    _ = ∑ σ ∈ P, ∑ τ ∈ P,
          ((fixedEdgeSamples d M).filter fun S ↦
            cubePattern d σ ∪ cubePattern d τ ⊆ S).card := by
              apply 𝒢                rfl
              intro σ hσ
              apply 𝒢                rfl
              intro τ hτ
              simp [𝔶                      ]
    _ = _ := by simp [hcard, P]

/- ## The finite second-moment inequality -/

/-- Cauchy--Schwarz restricted to the positive support of a natural-valued
counting function. -/
theorem sq_sum_natCast_le_card_pos_mul_sum_sq
    {ι : Type*} (S : Finset ι) (R : ι → ℕ) :
    (∑ i ∈ S, (R i : ℝ)) ^ 2 ≤
      ((S.filter fun i ↦ 0 < R i).card : ℝ) *
        ∑ i ∈ S, (R i : ℝ) ^ 2 := by
  classical
  let T := S.filter fun i ↦ 0 < R i
  have hsum : (∑ i ∈ T, (R i : ℝ)) = ∑ i ∈ S, (R i : ℝ) := by
    apply 𝔐                 (𝒿                    _ _)
    intro i hiS hiT
    simp only [𝒜                , hiS, true_and, not_lt] at hiT
    have hi : R i = 0 := by omega
    simp [hi]
  have hsumSq : (∑ i ∈ T, (R i : ℝ) ^ 2) =
      ∑ i ∈ S, (R i : ℝ) ^ 2 := by
    apply 𝔐                 (𝒿                    _ _)
    intro i hiS hiT
    simp only [𝒜                , hiS, true_and, not_lt] at hiT
    have hi : R i = 0 := by omega
    simp [hi]
  calc
    (∑ i ∈ S, (R i : ℝ)) ^ 2 = (∑ i ∈ T, (R i : ℝ)) ^ 2 := by rw [hsum]
    _ ≤ (T.card : ℝ) * ∑ i ∈ T, (R i : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = ((S.filter fun i ↦ 0 < R i).card : ℝ) *
        ∑ i ∈ S, (R i : ℝ) ^ 2 := by rw [hsumSq]

/-- The number of fixed-size edge samples which contain a cube. -/
noncomputable def fixedSuccessCount (d M : ℕ) : ℕ := by
  classical
  exact ((fixedEdgeSamples d M).filter fun S ↦
    cubeGraph d ⊑ graphOfEdges S).card

/-- Success probability in the uniform `M`-edge model. -/
noncomputable def fixedSuccessProbability (d M : ℕ) : ℝ :=
  (fixedSuccessCount d M : ℝ) / (fixedEdgeSamples d M).card

theorem fixedSuccessProbability_le_one (d M : ℕ)
    (hsamples : 0 < (fixedEdgeSamples d M).card) :
    fixedSuccessProbability d M ≤ 1 := by
  classical
  rw [fixedSuccessProbability, div_le_one (by exact_mod_cast hsamples)]
  unfold fixedSuccessCount
  exact_mod_cast
    (𝕬                     (s := fixedEdgeSamples d M)
      (p := fun S ↦ cubeGraph d ⊑ graphOfEdges S))

theorem positive_copyMultiplicity_card_le_fixedSuccessCount (d M : ℕ) :
    ((fixedEdgeSamples d M).filter fun S ↦ 0 < copyMultiplicity d S).card ≤
      fixedSuccessCount d M := by
  classical
  unfold fixedSuccessCount
  apply 𝓐                  
  intro S hS
  simp only [𝒜                ] at hS ⊢
  exact ⟨hS.1, cube_isContained_graphOfEdges_of_copyMultiplicity_pos d hS.2⟩

/-- Finite Paley--Zygmund: the normalized first and second moments give a
lower bound for the success probability in the uniform layer. -/
theorem moment_ratio_le_fixedSuccessProbability (d M : ℕ)
    (hsamples : 0 < (fixedEdgeSamples d M).card)
    (hsecond : 0 < ∑ S ∈ fixedEdgeSamples d M,
      (copyMultiplicity d S : ℝ) ^ 2) :
    (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S : ℝ)) ^ 2 /
        ((fixedEdgeSamples d M).card *
          ∑ S ∈ fixedEdgeSamples d M,
            (copyMultiplicity d S : ℝ) ^ 2) ≤
      fixedSuccessProbability d M := by
  classical
  let A : ℝ := ((fixedEdgeSamples d M).card : ℝ)
  let B : ℝ := ∑ S ∈ fixedEdgeSamples d M,
    (copyMultiplicity d S : ℝ) ^ 2
  have hA : 0 < A := by
    change 0 < ((fixedEdgeSamples d M).card : ℝ)
    exact_mod_cast hsamples
  have hAB : 0 < A * B := mul_pos hA hsecond
  have hcs := sq_sum_natCast_le_card_pos_mul_sum_sq
    (fixedEdgeSamples d M) (copyMultiplicity d)
  have hdiv :
      (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S : ℝ)) ^ 2 /
          (A * B) ≤
        (((fixedEdgeSamples d M).filter fun S ↦
          0 < copyMultiplicity d S).card : ℝ) / A := by
    rw [div_le_div_iff₀ hAB hA]
    simpa [A, B, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hcs (le_of_lt hA)
  calc
    _ ≤ (((fixedEdgeSamples d M).filter fun S ↦
          0 < copyMultiplicity d S).card : ℝ) / A := by
      simpa [A, B] using hdiv
    _ ≤ (fixedSuccessCount d M : ℝ) / A := by
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast positive_copyMultiplicity_card_le_fixedSuccessCount d M)
        (le_of_lt hA)
    _ = fixedSuccessProbability d M := by
      simp [fixedSuccessProbability, A]

/- ## Exact overlap generating function -/

/-- The number of common edges of two labelled cube copies. -/
def overlapCard (d : ℕ) (σ τ : Equiv.Perm (CubeVertex d)) : ℕ :=
  (cubePattern d σ ∩ cubePattern d τ).card

theorem card_union_cubePattern (d : ℕ)
    (σ τ : Equiv.Perm (CubeVertex d)) :
    (cubePattern d σ ∪ cubePattern d τ).card =
      2 * (d * 2 ^ (d - 1)) - overlapCard d σ τ := by
  rw [𝕧                ]
  simp [overlapCard, two_mul]

theorem permutedEdges_mul {V : Type*} [DecidableEq V]
    (σ τ : Equiv.Perm V) (S : Finset (Sym2 V)) :
    permutedEdges (σ * τ) S = permutedEdges σ (permutedEdges τ S) := by
  simp only [permutedEdges, 𝕜             ]
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp

@[simp] theorem permutedEdges_one {V : Type*} [DecidableEq V]
    (S : Finset (Sym2 V)) :
    permutedEdges (1 : Equiv.Perm V) S = S := by
  ext e
  simp [permutedEdges]

theorem permutedEdges_inter {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm V) (S T : Finset (Sym2 V)) :
    permutedEdges σ (S ∩ T) = permutedEdges σ S ∩ permutedEdges σ T := by
  exact 𝕝                S T

@[simp] theorem cubePattern_one (d : ℕ) :
    cubePattern d (1 : Equiv.Perm (CubeVertex d)) = (cubeGraph d).edgeFinset := by
  simp [cubePattern]

theorem overlapCard_eq_relative (d : ℕ)
    (σ τ : Equiv.Perm (CubeVertex d)) :
    overlapCard d σ τ = overlapCard d 1 (σ⁻¹ * τ) := by
  rw [overlapCard, overlapCard]
  rw [← card_permutedEdges σ⁻¹]
  rw [permutedEdges_inter, cubePattern, cubePattern,
    ← permutedEdges_mul, ← permutedEdges_mul]
  simp [cubePattern]

theorem sum_overlap_pow_independent (d : ℕ)
    (σ : Equiv.Perm (CubeVertex d)) (c : ℝ) :
    (∑ τ : Equiv.Perm (CubeVertex d), c ^ overlapCard d σ τ) =
      ∑ τ : Equiv.Perm (CubeVertex d), c ^ overlapCard d 1 τ := by
  calc
    (∑ τ : Equiv.Perm (CubeVertex d), c ^ overlapCard d σ τ) =
        ∑ τ : Equiv.Perm (CubeVertex d),
          c ^ overlapCard d 1 ((Equiv.mulLeft σ⁻¹) τ) := by
            apply 𝒢                rfl
            intro τ hτ
            rw [overlapCard_eq_relative]
            rfl
    _ = _ := Equiv.sum_comp (Equiv.mulLeft σ⁻¹)
      (fun τ ↦ c ^ overlapCard d 1 τ)

/-- Finite binomial expansion of the overlap weight.  It is important that
`F` is merely a chosen subgraph of the common edge set, rather than the
entire intersection. -/
theorem sum_overlap_pow_eq_subgraph_sum (d : ℕ)
    (σ : Equiv.Perm (CubeVertex d)) (a : ℝ) :
    (∑ τ : Equiv.Perm (CubeVertex d),
        (1 + a) ^ overlapCard d σ τ) =
      ∑ F ∈ (cubePattern d σ).powerset,
        a ^ F.card *
          (((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter
            fun τ ↦ F ⊆ cubePattern d τ).card : ℝ) := by
  classical
  let P : Finset (Equiv.Perm (CubeVertex d)) := 𝒦          
  have hexpand (τ : Equiv.Perm (CubeVertex d)) :
      (1 + a) ^ overlapCard d σ τ =
        ∑ F ∈ (cubePattern d σ).powerset,
          if F ⊆ cubePattern d τ then a ^ F.card else 0 := by
    calc
      (1 + a) ^ overlapCard d σ τ =
          ∏ _e ∈ cubePattern d σ ∩ cubePattern d τ, (1 + a) := by
            simp [overlapCard]
      _ = ∑ F ∈ (cubePattern d σ ∩ cubePattern d τ).powerset,
          a ^ F.card := by
            rw [𝔁                  ]
            apply 𝒢                rfl
            intro F hF
            simp
      _ = ∑ F ∈ (cubePattern d σ).powerset,
          if F ⊆ cubePattern d τ then a ^ F.card else 0 := by
            rw [← 𝓊                 (fun F ↦ F ⊆ cubePattern d τ)]
            have hfilter :
                ((cubePattern d σ).powerset.filter fun F ↦
                    F ⊆ cubePattern d τ) =
                  (cubePattern d σ ∩ cubePattern d τ).powerset := by
              ext F
              simp only [𝒜                , 𝒱                  ]
              constructor
              · rintro ⟨hFσ, hFτ⟩
                exact 𝕌                   hFσ hFτ
              · intro hF
                exact ⟨hF.trans 𝓵                       ,
                  hF.trans 𝕟                        ⟩
            rw [hfilter]
  calc
    (∑ τ : Equiv.Perm (CubeVertex d),
        (1 + a) ^ overlapCard d σ τ) =
      ∑ τ ∈ P, ∑ F ∈ (cubePattern d σ).powerset,
        if F ⊆ cubePattern d τ then a ^ F.card else 0 := by
          apply 𝒢                rfl
          intro τ hτ
          exact hexpand τ
    _ = ∑ F ∈ (cubePattern d σ).powerset, ∑ τ ∈ P,
        if F ⊆ cubePattern d τ then a ^ F.card else 0 := by
          exact 𝓍              
    _ = ∑ F ∈ (cubePattern d σ).powerset,
        a ^ F.card *
          ((P.filter fun τ ↦ F ⊆ cubePattern d τ).card : ℝ) := by
          apply 𝒢                rfl
          intro F hF
          rw [← 𝓊                 (fun τ ↦ F ⊆ cubePattern d τ)]
          simp [mul_comm]
    _ = _ := by rfl

/- ### Deleting isolated common edges -/

/-- The vertices incident with at least one edge of `F`. -/
def edgeSupport {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) : Finset V :=
  F.biUnion Sym2.toFinset

/-- An edge is an isolated component of `F` when it is disjoint from every
other edge of `F`. -/
def IsIsolatedEdge {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  e ∈ F ∧ ∀ f ∈ F, f ≠ e → Disjoint e.toFinset f.toFinset

noncomputable def isolatedEdges {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact F.filter (IsIsolatedEdge F)

/-- The overlap core obtained by deleting all isolated-edge components. -/
noncomputable def overlapCore {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact F \ isolatedEdges F

theorem isolatedEdges_subset {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) : isolatedEdges F ⊆ F := by
  classical
  exact 𝒿                    _ _

theorem overlapCore_union_isolatedEdges {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    overlapCore F ∪ isolatedEdges F = F := by
  classical
  rw [overlapCore, 𝕎                            (isolatedEdges_subset F)]

theorem disjoint_overlapCore_isolatedEdges {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    Disjoint (overlapCore F) (isolatedEdges F) := by
  classical
  rw [𝒸                   ]
  intro e he he'
  exact (𝒵.mp                he).2 he'

theorem isolatedEdges_pairwiseDisjoint {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    ((isolatedEdges F : Finset (Sym2 V)) : Set (Sym2 V)).PairwiseDisjoint
      Sym2.toFinset := by
  classical
  intro e he f hf hef
  simp only [isolatedEdges, 𝕛             , 𝒜                ] at he hf
  exact he.2.2 f hf.1 hef.symm

theorem edgeSupport_disjoint_core_isolated {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    Disjoint (edgeSupport (overlapCore F)) (edgeSupport (isolatedEdges F)) := by
  classical
  rw [𝒸                   ]
  intro v hvCore hvIso
  simp only [edgeSupport, 𝒬                 ] at hvCore hvIso
  obtain ⟨e, heCore, hve⟩ := hvCore
  obtain ⟨f, hfIso, hvf⟩ := hvIso
  have hef : e ≠ f := by
    intro h
    subst f
    exact 𝒸.mp                    (disjoint_overlapCore_isolatedEdges F) heCore hfIso
  have hf := (𝒜.mp                 hfIso).2.2 e
    ((𝒵.mp                heCore).1) hef
  exact (𝒸.mp                    hf) hvf hve

theorem edgeSupport_isolatedEdges_card {V : Type*} [DecidableEq V]
    {F : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ F, ¬e.IsDiag) :
    (edgeSupport (isolatedEdges F)).card = 2 * (isolatedEdges F).card := by
  classical
  rw [edgeSupport, 𝓑                   (isolatedEdges_pairwiseDisjoint F)]
  calc
    (∑ e ∈ isolatedEdges F, e.toFinset.card) =
        ∑ _e ∈ isolatedEdges F, 2 := by
          apply 𝒢                rfl
          intro e he
          rw [Sym2.card_toFinset_of_not_isDiag]
          exact hdiag e (isolatedEdges_subset F he)
    _ = 2 * (isolatedEdges F).card := by simp [mul_comm]

/- ## Asymptotic arithmetic for the cube -/

theorem pow_half_le_sqrt_pow {cMax : ℝ} (hC : 1 ≤ cMax) (m : ℕ) :
    cMax ^ (m / 2) ≤ (𝓇         cMax) ^ m := by
  have hsqrt : 1 ≤ 𝓇         cMax := by
    rw [← 𝕴            ]
    exact 𝕶                 hC
  calc
    cMax ^ (m / 2) = (𝓇         cMax) ^ (2 * (m / 2)) := by
      rw [pow_mul, 𝕷            (zero_le_one.trans hC)]
    _ ≤ _ := pow_le_pow_right₀ hsqrt (by omega)

/- ## Fixed-layer inclusion probabilities -/

/-- The probability that `k` prescribed edges occur in an `M`-edge subset
of an `N`-edge universe, written as a falling product. -/
noncomputable def fallingProbability (N M k : ℕ) : ℝ :=
  ∏ i ∈ 𝒞            k,
    ((M - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)

theorem choose_ratio_eq_fallingProbability {N M k : ℕ}
    (hkM : k ≤ M) (hMN : M ≤ N) :
    (𝒪          (N - k) (M - k) : ℝ) / 𝒪          N M =
      fallingProbability N M k := by
  have hMkNk : M - k ≤ N - k := 𝓣                    hMN k
  have hMN' : N - M = (N - k) - (M - k) := by omega
  rw [𝔟               ℝ hMkNk, 𝔟               ℝ hMN]
  rw [hMN']
  have hMfac : (M.factorial : ℝ) =
      ((M - k).factorial : ℝ) * (M.descFactorial k : ℝ) := by
    norm_cast
    exact (𝒹                               hkM).symm
  have hNfac : (N.factorial : ℝ) =
      ((N - k).factorial : ℝ) * (N.descFactorial k : ℝ) := by
    norm_cast
    exact (𝒹                               (hkM.trans hMN)).symm
  rw [hMfac, hNfac]
  field_simp
  rw [𝓱                              , 𝓱                              ]
  simp only [Nat.cast_prod]
  rw [← 𝓀                      ]
  rfl

theorem fallingProbability_add (N M k j : ℕ) :
    fallingProbability N M (k + j) =
      fallingProbability N M k *
        fallingProbability (N - k) (M - k) j := by
  simp [fallingProbability, 𝕒                    , 𝔧          ,
    div_eq_mul_inv]

/-- The factor recovered when `j` common edges reduce a union of size `k`
to size `k-j`. -/
noncomputable def recoveryProbability (N M k j : ℕ) : ℝ :=
  ∏ i ∈ 𝒞            j,
    ((N - ((k - j) + i) : ℕ) : ℝ) /
      ((M - ((k - j) + i) : ℕ) : ℝ)

theorem fallingProbability_sub_eq_mul_recovery {N M k j : ℕ}
    (hj : j ≤ k) (hkM : k ≤ M) (hMN : M ≤ N) :
    fallingProbability N M (k - j) =
      fallingProbability N M k * recoveryProbability N M k j := by
  have hq : k - j + j = k := 𝓩                  hj
  have hpos :
      0 < fallingProbability (N - (k - j)) (M - (k - j)) j := by
    apply 𝓆              
    intro i hi
    simp only [𝒯               ] at hi
    apply div_pos <;> norm_cast <;> omega
  have hadd := fallingProbability_add N M (k - j) j
  rw [hq] at hadd
  have hinv :
      (fallingProbability (N - (k - j)) (M - (k - j)) j)⁻¹ =
        recoveryProbability N M k j := by
    rw [fallingProbability, recoveryProbability, 𝓀                      ,
      inv_div]
    rw [← 𝓀                      ]
    apply 𝕓                 rfl
    intro i hi
    congr 2 <;> omega
  rw [← hinv]
  calc
    fallingProbability N M (k - j) =
        fallingProbability N M (k - j) * 1 := by ring
    _ = fallingProbability N M (k - j) *
        (fallingProbability (N - (k - j)) (M - (k - j)) j *
          (fallingProbability (N - (k - j))
            (M - (k - j)) j)⁻¹) := by
              rw [mul_inv_cancel₀ (ne_of_gt hpos)]
    _ = fallingProbability N M k *
        (fallingProbability (N - (k - j))
          (M - (k - j)) j)⁻¹ := by
            rw [hadd]
            ring

theorem sub_div_sub_le_sub_div_sub {N M k r : ℕ}
    (hrk : r ≤ k) (hkM : k < M) (hMN : M ≤ N) :
    ((N - r : ℕ) : ℝ) / (M - r : ℕ) ≤
      ((N - k : ℕ) : ℝ) / (M - k : ℕ) := by
  have hrM : r ≤ M := hrk.trans hkM.le
  have hrN : r ≤ N := hrM.trans hMN
  have hkN : k ≤ N := hkM.le.trans hMN
  have hden : (0 : ℝ) < (M - r : ℕ) := by
    exact_mod_cast 𝒾                 (hrk.trans_lt hkM)
  have hden' : (0 : ℝ) < (M - k : ℕ) := by
    exact_mod_cast 𝒾                 hkM
  rw [div_le_div_iff₀ hden hden']
  rw [𝒷            hrN, 𝒷            hkM.le, 𝒷            hkN,
    𝒷            hrM]
  have hMNreal : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hrkreal : (r : ℝ) ≤ k := by exact_mod_cast hrk
  nlinarith [mul_nonneg (sub_nonneg.mpr hMNreal)
    (sub_nonneg.mpr hrkreal)]

theorem recoveryProbability_le_pow {N M k j : ℕ}
    (hj : j ≤ k) (hkM : k < M) (hMN : M ≤ N) :
    recoveryProbability N M k j ≤
      (((N - k : ℕ) : ℝ) / (M - k : ℕ)) ^ j := by
  rw [recoveryProbability]
  have hconst :
      (∏ _i ∈ 𝒞            j,
        ((N - k : ℕ) : ℝ) / (M - k : ℕ)) =
      (((N - k : ℕ) : ℝ) / (M - k : ℕ)) ^ j := by
        simp [div_pow]
  rw [← hconst]
  apply 𝔂                  
  · intro i hi
    positivity
  · intro i hi
    simp only [𝒯               ] at hi
    apply sub_div_sub_le_sub_div_sub
    · omega
    · exact hkM
    · exact hMN

/-- The part of the normalized second moment which is independent of the
number of common edges. -/
noncomputable def backgroundProbability (N M e : ℕ) : ℝ :=
  fallingProbability N M (2 * e) / (fallingProbability N M e) ^ 2

noncomputable def backgroundProduct (N M e : ℕ) : ℝ :=
  ∏ i ∈ 𝒞            e,
    (((M - e - i : ℕ) : ℝ) * ((N - i : ℕ) : ℝ)) /
      (((N - e - i : ℕ) : ℝ) * ((M - i : ℕ) : ℝ))

theorem backgroundProbability_eq_product {N M e : ℕ}
    (h2eM : 2 * e ≤ M) (hMN : M ≤ N) :
    backgroundProbability N M e = backgroundProduct N M e := by
  have heM : e ≤ M := by omega
  have heN : e ≤ N := heM.trans hMN
  have hp : 0 < fallingProbability N M e := by
    apply 𝓆              
    intro i hi
    simp only [𝒯               ] at hi
    apply div_pos <;> norm_cast <;> omega
  rw [backgroundProbability, show 2 * e = e + e by omega,
    fallingProbability_add]
  rw [pow_two]
  field_simp
  rw [fallingProbability, fallingProbability, backgroundProduct,
    𝓀                      , 𝓀                      ]
  simp only [𝔧          ]
  have hprod :
      (∏ i ∈ 𝒞            e,
        (((M - (e + i) : ℕ) : ℝ) * ((N - i : ℕ) : ℝ)) /
          (((N - (e + i) : ℕ) : ℝ) * ((M - i : ℕ) : ℝ))) =
        ((∏ i ∈ 𝒞            e, ((M - (e + i) : ℕ) : ℝ)) *
          ∏ i ∈ 𝒞            e, ((N - i : ℕ) : ℝ)) /
          ((∏ i ∈ 𝒞            e, ((N - (e + i) : ℕ) : ℝ)) *
          ∏ i ∈ 𝒞            e, ((M - i : ℕ) : ℝ)) := by
            rw [𝓀                      , 𝓉                      ,
              𝓉                      ]
  have hM2 : 0 < (∏ i ∈ 𝒞            e,
      ((M - (e + i) : ℕ) : ℝ)) := by
    apply 𝓆              
    intro i hi
    simp only [𝒯               ] at hi
    exact_mod_cast 𝒾                 (by omega : e + i < M)
  have hN2 : 0 < (∏ i ∈ 𝒞            e,
      ((N - (e + i) : ℕ) : ℝ)) := by
    apply 𝓆              
    intro i hi
    simp only [𝒯               ] at hi
    exact_mod_cast 𝒾                 (by omega : e + i < N)
  have hM1 : 0 < (∏ i ∈ 𝒞            e,
      ((M - i : ℕ) : ℝ)) := by
    apply 𝓆              
    intro i hi
    simp only [𝒯               ] at hi
    exact_mod_cast 𝒾                 (by omega : i < M)
  have hN1 : 0 < (∏ i ∈ 𝒞            e,
      ((N - i : ℕ) : ℝ)) := by
    apply 𝓆              
    intro i hi
    simp only [𝒯               ] at hi
    exact_mod_cast 𝒾                 (by omega : i < N)
  rw [hprod]
  field_simp [ne_of_gt hM2, ne_of_gt hN2, ne_of_gt hM1, ne_of_gt hN1]

/-- Exact finite form of the negative exponential in Riordan's uniform-model
second moment. -/
theorem backgroundProduct_le_exp {N M e : ℕ}
    (he : 0 < e) (h2eM : 2 * e ≤ M) (hMN : M ≤ N) :
    backgroundProduct N M e ≤
      𝒰        (-((e : ℝ) ^ 2 * (N - M : ℕ) /
        ((N : ℝ) * M))) := by
  have hM : 0 < M := by omega
  have hN : 0 < N := hM.trans_le hMN
  let x₀ : ℝ := (e : ℝ) * (N - M : ℕ) / ((N : ℝ) * M)
  rw [backgroundProduct]
  calc
    (∏ i ∈ 𝒞            e,
      (((M - e - i : ℕ) : ℝ) * ((N - i : ℕ) : ℝ)) /
        (((N - e - i : ℕ) : ℝ) * ((M - i : ℕ) : ℝ))) ≤
        ∏ _i ∈ 𝒞            e, 𝒰        (-x₀) := by
          apply 𝔂                  
          · intro i hi
            exact div_nonneg
              (mul_nonneg (𝓂               _) (𝓂               _))
              (mul_nonneg (𝓂               _) (𝓂               _))
          · intro i hi
            simp only [𝒯               ] at hi
            have heiM : e + i < M := by omega
            have heiN : e + i < N := heiM.trans_le hMN
            have hiM : i < M := by omega
            have hiN : i < N := hiM.trans_le hMN
            let xi : ℝ := (e : ℝ) * (N - M : ℕ) /
              (((N - e - i : ℕ) : ℝ) * (M - i : ℕ))
            have hden :
                0 < (((N - e - i : ℕ) : ℝ) * (M - i : ℕ)) :=
              mul_pos (by exact_mod_cast (show 0 < N - e - i by omega))
                (by exact_mod_cast 𝒾                 hiM)
            have hden₀ : 0 < (N : ℝ) * M := by positivity
            have hden_le :
                (((N - e - i : ℕ) : ℝ) * (M - i : ℕ)) ≤
                  (N : ℝ) * M := by
              gcongr <;> omega
            have hx₀_nonneg : 0 ≤ (e : ℝ) * (N - M : ℕ) := by
              positivity
            have hx : x₀ ≤ xi := by
              dsimp [x₀, xi]
              exact (div_le_div_iff₀ hden₀ hden).2
                (mul_le_mul_of_nonneg_left hden_le hx₀_nonneg)
            have hfactor :
                (((M - e - i : ℕ) : ℝ) * ((N - i : ℕ) : ℝ)) /
                    (((N - e - i : ℕ) : ℝ) * ((M - i : ℕ) : ℝ)) =
                  1 - xi := by
              dsimp [xi]
              rw [div_eq_iff (ne_of_gt hden), sub_mul, one_mul,
                div_mul_cancel₀ _ (ne_of_gt hden)]
              rw [𝒷            (by omega : i ≤ M - e),
                𝒷            (by omega : e ≤ M),
                𝒷            (by omega : i ≤ M),
                𝒷            (by omega : i ≤ N - e),
                𝒷            (by omega : e ≤ N),
                𝒷            (by omega : i ≤ N),
                𝒷            hMN]
              ring
            rw [hfactor]
            exact (𝕾                       xi).trans
              (𝔜.mpr               (neg_le_neg hx))
    _ = 𝒰        (-((e : ℝ) ^ 2 * (N - M : ℕ) /
        ((N : ℝ) * M))) := by
      rw [𝓨                , 𝕩                , ← 𝔘               ]
      congr 1
      dsimp [x₀]
      ring

/- ## The comparison layer -/

/-- Number of possible edges on the `2^d` labelled vertices. -/
def ambientEdgeCount (d : ℕ) : ℕ := (2 ^ d).choose 2

/-- Number of edges of the spanning cube. -/
def cubeEdgeCount (d : ℕ) : ℕ := d * 2 ^ (d - 1)

lemma two_mul_cubeEdgeCount (d : ℕ) :
    2 * cubeEdgeCount d = d * 2 ^ d := by
  cases d with
  | zero => simp [cubeEdgeCount]
  | succ d => simp [cubeEdgeCount, pow_succ]; ring

lemma ambientEdgeCount_eq_mul {d : ℕ} (hd : 0 < d) :
    ambientEdgeCount d = 2 ^ (d - 1) * (2 ^ d - 1) := by
  rw [ambientEdgeCount, 𝔍                   ]
  have hpow : 2 ^ d = 2 ^ (d - 1) * 2 := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  calc
    (2 ^ d * (2 ^ d - 1)) / 2 =
        (2 ^ (d - 1) * 2 * (2 ^ d - 1)) / 2 := by rw [hpow]
    _ = 2 * (2 ^ (d - 1) * (2 ^ d - 1)) / 2 := by ring_nf
    _ = _ := by simp

/- ## Monotonicity between uniform edge-count layers -/

noncomputable def upwardLayer [DecidableEq α]
    (U : Finset α) (P : Finset α → Prop) (k : ℕ) :
    Finset (Finset α) := by
  classical
  exact (U.powersetCard k).filter P

noncomputable def upPairs [DecidableEq α]
    (U : Finset α) (P : Finset α → Prop) (k : ℕ) :=
  (upwardLayer U P k).sigma fun S => U \ S

noncomputable def downPairs [DecidableEq α]
    (U : Finset α) (P : Finset α → Prop) (k : ℕ) :=
  (upwardLayer U P (k + 1)).sigma fun T => T

theorem card_upPairs [DecidableEq α] (U : Finset α) (P : Finset α → Prop)
    {k : ℕ} (_hk : k ≤ U.card) :
    (upPairs U P k).card = (upwardLayer U P k).card * (U.card - k) := by
  classical
  rw [upPairs, 𝔑                ]
  calc
    (∑ S ∈ upwardLayer U P k, (U \ S).card) =
        ∑ _S ∈ upwardLayer U P k, (U.card - k) := by
          apply 𝒢                rfl
          intro S hS
          have hSpow := (𝒜.mp                 hS).1
          have hsub := (𝒶.mp                       hSpow).1
          have hcard := (𝒶.mp                       hSpow).2
          rw [𝕨                           hsub, hcard]
    _ = _ := by simp

theorem card_downPairs [DecidableEq α] (U : Finset α) (P : Finset α → Prop)
    (k : ℕ) :
    (downPairs U P k).card = (upwardLayer U P (k + 1)).card * (k + 1) := by
  classical
  rw [downPairs, 𝔑                ]
  calc
    (∑ T ∈ upwardLayer U P (k + 1), T.card) =
        ∑ _T ∈ upwardLayer U P (k + 1), (k + 1) := by
          apply 𝒢                rfl
          intro T hT
          exact (𝒶.mp                       (𝒜.mp                 hT).1).2
    _ = _ := by simp

theorem upwardLayer_mul_card_sub_le_succ
    [DecidableEq α] (U : Finset α) (P : Finset α → Prop)
    (hP : ∀ ⦃S T : Finset α⦄, S ⊆ T → P S → P T)
    {k : ℕ} (hk : k < U.card) :
    (upwardLayer U P k).card * (U.card - k) ≤
      (upwardLayer U P (k + 1)).card * (k + 1) := by
  classical
  let f : ((_S : Finset α) × α) → ((_T : Finset α) × α) :=
    fun x => ⟨insert x.2 x.1, x.2⟩
  have hmaps : Set.MapsTo f (upPairs U P k) (downPairs U P k) := by
    intro x hx
    change x ∈ upPairs U P k at hx
    change f x ∈ downPairs U P k
    rw [upPairs, 𝓭               ] at hx
    rw [downPairs, 𝓭               ]
    rcases x with ⟨S, e⟩
    dsimp [f]
    simp only [upwardLayer, 𝒜                ,
      𝒶                      , 𝒵               ] at hx ⊢
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact 𝕠                    hx.2.1 hx.1.1.1
    · simp [hx.1.1.2, hx.2.2]
    · exact hP (𝕍                    _ _) hx.1.2
    · exact 𝕙                      _ _
  have hinj : Set.InjOn f (upPairs U P k) := by
    intro x hx y hy heq
    change x ∈ upPairs U P k at hx
    change y ∈ upPairs U P k at hy
    rw [upPairs, 𝓭               ] at hx hy
    rcases x with ⟨S, e⟩
    rcases y with ⟨T, f'⟩
    dsimp [f] at heq
    simp only [upwardLayer, 𝒜                ,
      𝒶                      , 𝒵               ] at hx hy
    have hef : e = f' := by exact congr_arg Sigma.snd heq
    subst f'
    have hST : insert e S = insert e T := by exact congr_arg Sigma.fst heq
    have herase := congr_arg (𝕣            · e) hST
    simp [hx.2.2, hy.2.2] at herase
    subst T
    rfl
  have hcard := 𝓎                            f hmaps hinj
  rw [card_upPairs U P hk.le, card_downPairs] at hcard
  exact hcard

noncomputable def upwardLayerProbability [DecidableEq α]
    (U : Finset α) (P : Finset α → Prop) (k : ℕ) : ℝ :=
  (upwardLayer U P k).card / 𝒪          U.card k

theorem upwardLayerProbability_le_succ
    [DecidableEq α] (U : Finset α) (P : Finset α → Prop)
    (hP : ∀ ⦃S T : Finset α⦄, S ⊆ T → P S → P T)
    {k : ℕ} (hk : k < U.card) :
    upwardLayerProbability U P k ≤ upwardLayerProbability U P (k + 1) := by
  classical
  have hcount := upwardLayer_mul_card_sub_le_succ U P hP hk
  have hchoose := Nat.choose_succ_right_eq U.card k
  have hC : (0 : ℝ) < 𝒪          U.card k := by
    exact_mod_cast 𝓌              hk.le
  have hD : (0 : ℝ) < 𝒪          U.card (k + 1) := by
    exact_mod_cast 𝓌              hk
  have hx : (0 : ℝ) < ((U.card - k : ℕ) : ℝ) := by
    exact_mod_cast 𝒾                 hk
  have hcount' :
      ((upwardLayer U P k).card : ℝ) * ((U.card - k : ℕ) : ℝ) ≤
        ((upwardLayer U P (k + 1)).card : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hchoose' :
      (𝒪          U.card (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (𝒪          U.card k : ℝ) * ((U.card - k : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  rw [upwardLayerProbability, upwardLayerProbability,
    div_le_div_iff₀ hC hD]
  calc
    ((upwardLayer U P k).card : ℝ) * 𝒪          U.card (k + 1) =
        (((upwardLayer U P k).card : ℝ) * ((U.card - k : ℕ) : ℝ)) *
          (𝒪          U.card (k + 1) : ℝ) / ((U.card - k : ℕ) : ℝ) := by
            field_simp
    _ ≤ (((upwardLayer U P (k + 1)).card : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          (𝒪          U.card (k + 1) : ℝ) / ((U.card - k : ℕ) : ℝ) := by
            gcongr
    _ = ((upwardLayer U P (k + 1)).card : ℝ) *
          𝒪          U.card k := by
            rw [mul_assoc, mul_comm ((k + 1 : ℕ) : ℝ), hchoose']
            field_simp

theorem upwardLayerProbability_mono
    [DecidableEq α] (U : Finset α) (P : Finset α → Prop)
    (hP : ∀ ⦃S T : Finset α⦄, S ⊆ T → P S → P T)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ U.card) :
    upwardLayerProbability U P k ≤ upwardLayerProbability U P l := by
  classical
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
      exact ih (Nat.le_of_succ_le hl) |>.trans
        (upwardLayerProbability_le_succ U P hP (Nat.lt_of_succ_le hl))

theorem graphOfEdges_mono {V : Type*} [DecidableEq V]
    {S T : Finset (Sym2 V)} (hST : S ⊆ T) :
    graphOfEdges S ≤ graphOfEdges T := by
  intro v w hvw
  rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj] at hvw ⊢
  exact ⟨hST hvw.1, hvw.2⟩

theorem cubeEvent_mono (d : ℕ) {S T : Finset (Sym2 (CubeVertex d))}
    (hST : S ⊆ T) (hS : cubeGraph d ⊑ graphOfEdges S) :
    cubeGraph d ⊑ graphOfEdges T :=
  hS.mono_right (graphOfEdges_mono hST)

theorem fixedSuccessProbability_eq_upwardLayerProbability (d M : ℕ) :
    fixedSuccessProbability d M =
      upwardLayerProbability (allEdges (CubeVertex d))
        (fun S => cubeGraph d ⊑ graphOfEdges S) M := by
  classical
  simp only [fixedSuccessProbability, upwardLayerProbability,
    fixedSuccessCount, upwardLayer, fixedEdgeSamples, card_allEdges,
    card_cubeVertex, 𝓶                       ]

theorem fixedSuccessProbability_mono (d : ℕ) {M K : ℕ}
    (hMK : M ≤ K) (hK : K ≤ ambientEdgeCount d) :
    fixedSuccessProbability d M ≤ fixedSuccessProbability d K := by
  classical
  rw [fixedSuccessProbability_eq_upwardLayerProbability,
    fixedSuccessProbability_eq_upwardLayerProbability]
  apply upwardLayerProbability_mono
  · intro S T hST hS
    exact cubeEvent_mono d hST hS
  · exact hMK
  · simpa [ambientEdgeCount, card_allEdges, card_cubeVertex] using hK

/- ## Exact transfer from graphs to edge subsets -/

noncomputable def finiteEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact (allEdges V).filter fun e => e ∈ G.edgeSet

theorem finiteEdges_subset_allEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : finiteEdges G ⊆ allEdges V := by
  classical
  exact 𝒿                    _ _

theorem graphOfEdges_finiteEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : graphOfEdges (finiteEdges G) = G := by
  classical
  ext v w
  simp only [graphOfEdges, finiteEdges, allEdges, edgeFinset_top, Set.toFinset_compl,
    𝕥                , 𝕚               , 𝔛               , Sym2.mem_diagSet, fromEdgeSet_adj,
    𝔗                , Sym2.mk_isDiag_iff, mem_edgeSet, ne_eq]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩

theorem finiteEdges_graphOfEdges {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Sym2 V)} (hS : S ⊆ allEdges V) :
    finiteEdges (graphOfEdges S) = S := by
  classical
  ext e
  simp only [finiteEdges, 𝒜                ]
  constructor
  · rintro ⟨heAll, heGraph⟩
    have hpair : e ∈ S ∧ ¬e.IsDiag := by
      simpa [graphOfEdges] using heGraph
    exact hpair.1
  · intro he
    have hnd : ¬e.IsDiag := by
      have htop := hS he
      simpa [allEdges, SimpleGraph.mem_edgeFinset,
        SimpleGraph.edgeSet_top] using htop
    exact ⟨hS he, by simp [graphOfEdges, he, hnd]⟩

/- ## Reduction of the uniform-layer second moment to an overlap average -/

/-- The normalized second moment of the labelled cube-copy count in one
uniform edge-count layer. -/
noncomputable def fixedMomentRatio (d M : ℕ) : ℝ :=
  ((fixedEdgeSamples d M).card : ℝ) *
      (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S : ℝ) ^ 2) /
    (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S : ℝ)) ^ 2

theorem one_le_fixedMomentRatio (d M : ℕ)
    (hfirst : 0 < ∑ S ∈ fixedEdgeSamples d M,
      (copyMultiplicity d S : ℝ)) :
    1 ≤ fixedMomentRatio d M := by
  rw [fixedMomentRatio, le_div_iff₀ (sq_pos_of_pos hfirst)]
  simpa [mul_comm] using
    (sq_sum_le_card_mul_sum_sq (s := fixedEdgeSamples d M)
      (f := fun S ↦ (copyMultiplicity d S : ℝ)))

theorem one_div_fixedMomentRatio_le_fixedSuccessProbability (d M : ℕ)
    (hsamples : 0 < (fixedEdgeSamples d M).card)
    (hfirst : 0 < ∑ S ∈ fixedEdgeSamples d M,
      (copyMultiplicity d S : ℝ))
    (hsecond : 0 < ∑ S ∈ fixedEdgeSamples d M,
      (copyMultiplicity d S : ℝ) ^ 2) :
    1 / fixedMomentRatio d M ≤ fixedSuccessProbability d M := by
  have hA : (0 : ℝ) < (fixedEdgeSamples d M).card := by
    exact_mod_cast hsamples
  have hid :
      1 / fixedMomentRatio d M =
        (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S : ℝ)) ^ 2 /
          ((fixedEdgeSamples d M).card *
            ∑ S ∈ fixedEdgeSamples d M,
              (copyMultiplicity d S : ℝ) ^ 2) := by
    rw [fixedMomentRatio]
    field_simp
  rw [hid]
  exact moment_ratio_le_fixedSuccessProbability d M hsamples hsecond

/-- The exponential overlap moment of two independently and uniformly
relabelled cube copies. -/
noncomputable def overlapAverage (d : ℕ) (c : ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (CubeVertex d),
      ∑ τ : Equiv.Perm (CubeVertex d), c ^ overlapCard d σ τ) /
    (𝒥            (Equiv.Perm (CubeVertex d)) : ℝ) ^ 2

/-- Exact finite reduction of the fixed-layer second moment.  The first
factor is the overlap-independent background product; each recovered common
edge costs at most the displayed factor in the overlap generating function. -/
theorem fixedMomentRatio_le_background_mul_overlapAverage
    (d M : ℕ)
    (he : 0 < d * 2 ^ (d - 1))
    (h2eM : 2 * (d * 2 ^ (d - 1)) < M)
    (hMN : M ≤ (2 ^ d).choose 2) :
    fixedMomentRatio d M ≤
      backgroundProbability ((2 ^ d).choose 2) M (d * 2 ^ (d - 1)) *
        overlapAverage d
          ((((2 ^ d).choose 2 - 2 * (d * 2 ^ (d - 1)) : ℕ) : ℝ) /
            (M - 2 * (d * 2 ^ (d - 1)) : ℕ)) := by
  classical
  let N := (2 ^ d).choose 2
  let e := d * 2 ^ (d - 1)
  let P := 𝒥            (Equiv.Perm (CubeVertex d))
  let p₁ := fallingProbability N M e
  let c : ℝ := ((N - 2 * e : ℕ) : ℝ) / (M - 2 * e : ℕ)
  have heM : e ≤ M := by omega
  have heN : e ≤ N := heM.trans hMN
  have h2eN : 2 * e ≤ N := h2eM.le.trans hMN
  have hMNchoose : 0 < 𝒪          N M := 𝓌              hMN
  have hP : 0 < P := 𝔏               
  have hp₁ : 0 < p₁ := by
    dsimp [p₁]
    apply 𝓆              
    intro i hi
    simp only [𝒯               ] at hi
    apply div_pos <;> norm_cast <;> omega
  have hfirstNat := sum_copyMultiplicity d M heM
  have hfirst :
      (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S : ℝ)) =
        (P : ℝ) * 𝒪          (N - e) (M - e) := by
    dsimp [P, N, e]
    exact_mod_cast hfirstNat
  have hchooseOne :
      (𝒪          (N - e) (M - e) : ℝ) =
        𝒪          N M * p₁ := by
    have h := choose_ratio_eq_fallingProbability heM hMN
    dsimp [p₁] at h ⊢
    rw [div_eq_iff (by positivity : (𝒪          N M : ℝ) ≠ 0)] at h
    nlinarith
  have hsecondNat := sum_sq_copyMultiplicity d M h2eM.le
  have hsecond :
      (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S : ℝ) ^ 2) =
        (𝒪          N M : ℝ) *
          ∑ σ : Equiv.Perm (CubeVertex d),
            ∑ τ : Equiv.Perm (CubeVertex d),
              fallingProbability N M (2 * e - overlapCard d σ τ) := by
    have hcast :
        (∑ S ∈ fixedEdgeSamples d M, (copyMultiplicity d S : ℝ) ^ 2) =
          ∑ σ : Equiv.Perm (CubeVertex d),
            ∑ τ : Equiv.Perm (CubeVertex d),
              (𝒪         
                (N - (cubePattern d σ ∪ cubePattern d τ).card)
                (M - (cubePattern d σ ∪ cubePattern d τ).card) : ℝ) := by
      exact_mod_cast hsecondNat
    rw [hcast]
    rw [𝒽             ]
    apply 𝒢                rfl
    intro σ hσ
    rw [𝒽             ]
    apply 𝒢                rfl
    intro τ hτ
    rw [card_union_cubePattern]
    have hunionM : 2 * e - overlapCard d σ τ ≤ M := by omega
    have hunionN : 2 * e - overlapCard d σ τ ≤ N :=
      hunionM.trans hMN
    have h := choose_ratio_eq_fallingProbability hunionM hMN
    rw [div_eq_iff (by positivity : (𝒪          N M : ℝ) ≠ 0)] at h
    simpa [N, e, mul_comm] using h
  have hoverlap_le (σ τ : Equiv.Perm (CubeVertex d)) :
      fallingProbability N M (2 * e - overlapCard d σ τ) ≤
        fallingProbability N M (2 * e) * c ^ overlapCard d σ τ := by
    have hj : overlapCard d σ τ ≤ 2 * e := by
      calc
        overlapCard d σ τ ≤ (cubePattern d σ).card :=
          𝓐                   𝓵                       
        _ = e := card_cubePattern d σ
        _ ≤ 2 * e := by omega
    rw [fallingProbability_sub_eq_mul_recovery hj h2eM.le hMN]
    exact mul_le_mul_of_nonneg_left
      (recoveryProbability_le_pow hj (by omega) hMN)
      (le_of_lt (by
        dsimp [fallingProbability]
        apply 𝓆              
        intro i hi
        simp only [𝒯               ] at hi
        apply div_pos <;> norm_cast <;> omega))
  rw [fixedMomentRatio, overlapAverage]
  rw [card_fixedEdgeSamples, hfirst, hchooseOne, hsecond]
  dsimp [N, e, P, p₁, c] at *
  have hsum :
      (∑ σ : Equiv.Perm (CubeVertex d),
        ∑ τ : Equiv.Perm (CubeVertex d),
          fallingProbability ((2 ^ d).choose 2) M
            (2 * (d * 2 ^ (d - 1)) - overlapCard d σ τ)) ≤
        fallingProbability ((2 ^ d).choose 2) M
            (2 * (d * 2 ^ (d - 1))) *
          ∑ σ : Equiv.Perm (CubeVertex d),
            ∑ τ : Equiv.Perm (CubeVertex d),
              ((((2 ^ d).choose 2 - 2 * (d * 2 ^ (d - 1)) : ℕ) : ℝ) /
                (M - 2 * (d * 2 ^ (d - 1)) : ℕ)) ^ overlapCard d σ τ := by
    rw [𝒽             ]
    apply 𝒩                
    intro σ hσ
    rw [𝒽             ]
    exact 𝒩                 fun τ hτ ↦ hoverlap_le σ τ
  have hbg :
      fallingProbability ((2 ^ d).choose 2) M
          (2 * (d * 2 ^ (d - 1))) /
        fallingProbability ((2 ^ d).choose 2) M (d * 2 ^ (d - 1)) ^ 2 =
      backgroundProbability ((2 ^ d).choose 2) M (d * 2 ^ (d - 1)) := rfl
  have hchoosepos : (0 : ℝ) < 𝒪          ((2 ^ d).choose 2) M := by
    exact_mod_cast hMNchoose
  have hPpos : (0 : ℝ) < 𝒥            (Equiv.Perm (CubeVertex d)) := by
    exact_mod_cast hP
  calc
    ((𝒪          ((2 ^ d).choose 2) M : ℝ) *
          ((𝒪          ((2 ^ d).choose 2) M : ℝ) *
            ∑ σ : Equiv.Perm (CubeVertex d),
              ∑ τ : Equiv.Perm (CubeVertex d),
                fallingProbability ((2 ^ d).choose 2) M
                  (2 * (d * 2 ^ (d - 1)) - overlapCard d σ τ))) /
        ((𝒥            (Equiv.Perm (CubeVertex d)) : ℝ) *
          ((𝒪          ((2 ^ d).choose 2) M : ℝ) *
            fallingProbability ((2 ^ d).choose 2) M (d * 2 ^ (d - 1)))) ^ 2 =
      (∑ σ : Equiv.Perm (CubeVertex d),
        ∑ τ : Equiv.Perm (CubeVertex d),
          fallingProbability ((2 ^ d).choose 2) M
            (2 * (d * 2 ^ (d - 1)) - overlapCard d σ τ)) /
        ((𝒥            (Equiv.Perm (CubeVertex d)) : ℝ) ^ 2 *
          fallingProbability ((2 ^ d).choose 2) M (d * 2 ^ (d - 1)) ^ 2) := by
            field_simp
    _ ≤ (fallingProbability ((2 ^ d).choose 2) M
              (2 * (d * 2 ^ (d - 1))) *
            ∑ σ : Equiv.Perm (CubeVertex d),
              ∑ τ : Equiv.Perm (CubeVertex d),
                ((((2 ^ d).choose 2 - 2 * (d * 2 ^ (d - 1)) : ℕ) : ℝ) /
                  (M - 2 * (d * 2 ^ (d - 1)) : ℕ)) ^ overlapCard d σ τ) /
        ((𝒥            (Equiv.Perm (CubeVertex d)) : ℝ) ^ 2 *
          fallingProbability ((2 ^ d).choose 2) M (d * 2 ^ (d - 1)) ^ 2) := by
            exact div_le_div_of_nonneg_right hsum (by positivity)
    _ = _ := by
      rw [mul_div_assoc, ← hbg]
      field_simp

/- ## Encoding walks in the cube -/

theorem walk_cons_intermediate_eq {V : Type*} {G : SimpleGraph V}
    {u v w z : V} (huw : G.Adj u w) (huz : G.Adj u z)
    (p : G.Walk w v) (q : G.Walk z v)
    (h : Walk.cons huw p = Walk.cons huz q) : w = z := by
  have hs := congr_arg (fun r : G.Walk u v => r.support) h
  simp only [Walk.support_cons] at hs
  have htail : p.support = q.support := (List.cons.inj hs).2
  calc
    w = p.support.head p.support_ne_nil := p.head_support.symm
    _ = q.support.head q.support_ne_nil := by simp [htail]
    _ = z := q.head_support

/-- A length-`l` cube walk from a fixed start has `d ^ l` possible endpoints
and paths in total. -/
theorem sum_card_finsetWalkLength_cube (d l : ℕ) (u : CubeVertex d) :
    (∑ v : CubeVertex d, ((cubeGraph d).finsetWalkLength l u v).card) = d ^ l := by
  induction l generalizing u with
  | zero =>
      classical
      rw [𝕁                    u]
      · simp [SimpleGraph.finsetWalkLength]
      · intro v hv hvu
        simp [SimpleGraph.finsetWalkLength, Ne.symm hvu]
      · simp
  | succ l ih =>
      simp only [SimpleGraph.finsetWalkLength]
      calc
        (∑ v : CubeVertex d,
            ((𝒦.biUnion           fun w : (cubeGraph d).neighborSet u =>
              ((cubeGraph d).finsetWalkLength l w v).map
                ⟨fun p => Walk.cons w.property p, fun _ _ h => by
                  cases h
                  rfl⟩)).card) =
            ∑ v : CubeVertex d, ∑ w : (cubeGraph d).neighborSet u,
              ((cubeGraph d).finsetWalkLength l w v).card := by
                apply 𝒢                rfl
                intro v hv
                rw [𝓑                  ]
                · simp
                · intro w hw z hz hwz
                  change Disjoint
                    (((cubeGraph d).finsetWalkLength l (w : CubeVertex d) v).map
                      ⟨fun p => Walk.cons (show (cubeGraph d).Adj u w from w.property) p,
                        fun _ _ h => by cases h; rfl⟩)
                    (((cubeGraph d).finsetWalkLength l (z : CubeVertex d) v).map
                      ⟨fun p => Walk.cons (show (cubeGraph d).Adj u z from z.property) p,
                        fun _ _ h => by cases h; rfl⟩)
                  rw [𝒸                   ]
                  intro p hp hp'
                  simp only [𝓓             ] at hp hp'
                  obtain ⟨p₁, hp₁, h₁⟩ := hp
                  obtain ⟨p₂, hp₂, h₂⟩ := hp'
                  subst p
                  have hfirst : (z : CubeVertex d) = (w : CubeVertex d) :=
                    walk_cons_intermediate_eq _ _ _ _ h₂
                  exact hwz (Subtype.ext hfirst.symm)
        _ = ∑ w : (cubeGraph d).neighborSet u,
              ∑ v : CubeVertex d,
                ((cubeGraph d).finsetWalkLength l w v).card := by
              rw [𝓍              ]
        _ = ∑ _w : (cubeGraph d).neighborSet u, d ^ l := by
              apply 𝒢                rfl
              intro w hw
              exact ih w
        _ = d ^ (l + 1) := by
              rw [𝓗               , 𝓃               ]
              rw [SimpleGraph.card_neighborSet_eq_degree, cube_degree]
              simp [pow_succ, 𝓽           ]

/- ## Closed covering walks in connected graphs -/

theorem connected_exists_covering_closedWalk :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V),
      𝒥            V = n → G.Connected →
        ∃ u : V, ∃ p : G.Walk u u,
          p.support.toFinset = 𝒦           ∧ p.length = 2 * (n - 1) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro V _ _ G hcard hconn
      have hnpos : 0 < n := by
        rw [← hcard]
        exact 𝓺.mpr                    hconn.nonempty
      by_cases hn : n = 1
      · let u : V := Classical.choice hconn.nonempty
        refine ⟨u, .nil, ?_, by simp [hn]⟩
        apply 𝕤                     
        simpa using (hcard.trans hn).symm
      · have hn2 : 2 ≤ n := by omega
        let : Nontrivial V := 𝓥.mp                                  (by omega)
        obtain ⟨v, hvconn⟩ :=
          hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
        obtain ⟨z, hzv⟩ := exists_ne v
        have hne : v ≠ z := Ne.symm hzv
        have hdeg : 0 < G.degree v :=
          (hconn.preconnected v z).degree_pos_left hne
        obtain ⟨w, hw⟩ := G.degree_pos_iff_nonempty.mp hdeg
        have hwAdj : G.Adj v w := hw
        let V' : Set V := ({v} : Set V)ᶜ
        have hcard' : 𝒥            V' = n - 1 := by
          change 𝒥            ↑(({v} : Set V)ᶜ) = n - 1
          rw [𝔰                      ({v} : Set V)]
          simp [hcard]
        obtain ⟨u', p', hp'supp, hp'len⟩ :=
          ih (n - 1) (by omega) V' (G.induce ({v} : Set V)ᶜ) hcard' hvconn
        have hwne : w ≠ v := hw.ne.symm
        let w' : V' := ⟨w, by simp [V', hwne]⟩
        have hwmem : w' ∈ p'.support := by
          have : w' ∈ p'.support.toFinset := by simp [hp'supp]
          simpa using this
        let pr := p'.rotate w' hwmem
        let q : G.Walk (w : V) w :=
          pr.map (Embedding.induce _).toHom
        let excursion : G.Walk (w : V) w :=
          hwAdj.symm.toWalk.append hwAdj.toWalk
        let p : G.Walk (w : V) w := excursion.append q
        refine ⟨w, p, ?_, ?_⟩
        · ext x
          simp only [p, Walk.support_append, 𝖉                   ,
            𝓬               , 𝒴              , iff_true]
          by_cases hx : x = v
          · subst x
            left
            simp [excursion]
          · by_cases hxw : x = w
            · subst x
              left
              simp [excursion]
            · right
              have hx' : (⟨x, by simpa [V'] using hx⟩ : V') ∈ pr.support := by
                rw [Walk.mem_support_rotate_iff]
                have : (⟨x, by simpa [V'] using hx⟩ : V') ∈ p'.support.toFinset := by
                  simp [hp'supp]
                simpa using this
              have hxq : x ∈ q.support := by
                change x ∈ (pr.map (Embedding.induce _).toHom).support
                rw [Walk.support_map]
                exact 𝓼.mpr           
                  ⟨(⟨x, by simpa [V'] using hx⟩ : V'), hx', rfl⟩
              have hcons : w :: q.support.tail = q.support := by
                simp
              rw [← hcons] at hxq
              simpa only [𝔖                ] using
                (𝖊.mp             hxq).resolve_left hxw
        · have hqLen : q.length = p'.length := by
            change (pr.map (Embedding.induce _).toHom).length = p'.length
            rw [Walk.length_map]
            simp [pr]
          have hexcLen : excursion.length = 2 := by
            change (hwAdj.symm.toWalk.append hwAdj.toWalk).length = 2
            simp
          change (excursion.append q).length = 2 * (n - 1)
          rw [Walk.length_append, hexcLen, hqLen, hp'len]
          omega

/- ## Finite certificates for component-covering walks -/

/-- A cube walk of a prescribed length, with both endpoints bundled. -/
abbrev CubeWalkLength (d l : ℕ) :=
  Σ u : CubeVertex d, Σ v : CubeVertex d,
    {p : (cubeGraph d).Walk u v // p.length = l}

theorem card_cubeWalkLength (d l : ℕ) :
    𝒥            (CubeWalkLength d l) = 2 ^ d * d ^ l := by
  classical
  rw [𝓒                 ]
  calc
    (∑ u : CubeVertex d,
        𝒥            (Σ v : CubeVertex d,
          {p : (cubeGraph d).Walk u v // p.length = l})) =
      ∑ u : CubeVertex d, ∑ v : CubeVertex d,
        ((cubeGraph d).finsetWalkLength l u v).card := by
          apply 𝒢                rfl
          intro u hu
          rw [𝓒                 ]
          apply 𝒢                rfl
          intro v hv
          exact (SimpleGraph.card_set_walk_length_eq (cubeGraph d) u v l)
    _ = ∑ _u : CubeVertex d, d ^ l := by
      apply 𝒢                rfl
      intro u hu
      exact sum_card_finsetWalkLength_cube d l u
    _ = 2 ^ d * d ^ l := by simp

/-- The walk tuple associated with one integer composition. -/
abbrev CubeWalkTuple (d r : ℕ) (c : Composition r) :=
  ∀ i : Fin c.length, CubeWalkLength d (2 * c.blocksFun i)

theorem card_cubeWalkTuple (d r : ℕ) (c : Composition r) :
    𝒥            (CubeWalkTuple d r c) =
      (2 ^ d) ^ c.length * d ^ (2 * r) := by
  classical
  rw [𝓯              ]
  simp_rw [card_cubeWalkLength]
  rw [𝓉                      , 𝓨                , 𝓃               ,
    𝓳                         ]
  simp only [𝓪               ]
  congr 1
  rw [← 𝒽             , c.sum_blocksFun]

/-- All component-covering certificates with total rank `r` and exactly
`k` components. -/
abbrev CubeWalkCoverCertificate (d r k : ℕ) :=
  Σ c : {c : Composition r // c.length = k}, CubeWalkTuple d r c.1

theorem card_cubeWalkCoverCertificate_le (d r k : ℕ) :
    𝒥            (CubeWalkCoverCertificate d r k) ≤
      2 ^ r * (2 ^ d) ^ k * d ^ (2 * r) := by
  classical
  let C : ℕ := (2 ^ d) ^ k * d ^ (2 * r)
  calc
    𝒥            (CubeWalkCoverCertificate d r k) =
        ∑ c : {c : Composition r // c.length = k},
          𝒥            (CubeWalkTuple d r c.1) := by
            rw [𝓒                 ]
    _ = ∑ _c : {c : Composition r // c.length = k}, C := by
      apply 𝒢                rfl
      intro c hc
      rw [card_cubeWalkTuple, c.property]
    _ = 𝒥            {c : Composition r // c.length = k} * C := by
      simp [mul_comm]
    _ ≤ 𝒥            (Composition r) * C := by
      gcongr
      exact 𝔫                       _
    _ ≤ 2 ^ r * C := by
      gcongr
      rw [composition_card]
      exact 𝔊                    (by omega) (𝓷          r 1)
    _ = _ := by simp [C, mul_assoc]

end OMA578Riordan

/- ## Exact permutation fibers for an overlap edge set -/

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

/-- If `F` is carried into the cube by `σ`, restricting `σ` to the
vertices touched by `F` gives a copy of the graph induced by `F`. -/
noncomputable def permutationCopyOfSubset (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (σ : Equiv.Perm (CubeVertex d))
    (hσ : F ⊆ cubePattern d σ⁻¹) :
    SimpleGraph.Copy
      ((graphOfEdges F).induce (edgeSupport F : Set (CubeVertex d)))
      (cubeGraph d) where
  toHom :=
    { toFun := fun x => σ x.1
      map_rel' := by
        intro x y hxy
        have heF : s(x.1, y.1) ∈ F := by
          rw [SimpleGraph.induce_adj] at hxy
          rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj] at hxy
          exact hxy.1
        have hePerm : s(x.1, y.1) ∈ cubePattern d σ⁻¹ := hσ heF
        have heMap : s(σ x.1, σ y.1) ∈
            permutedEdges σ (cubePattern d σ⁻¹) := by
          rw [permutedEdges, 𝓓             ]
          exact ⟨s(x.1, y.1), hePerm, by simp⟩
        rw [cubePattern, ← permutedEdges_mul] at heMap
        simpa using heMap }
  injective' := fun x y h => Subtype.ext (σ.injective h)

/-- Inversion is a bijection between the two convenient orientations of
the containment condition. -/
theorem card_perms_subset_cubePattern_eq_inverse (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) :
    ((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ =>
        F ⊆ cubePattern d σ).card =
      ((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ =>
        F ⊆ cubePattern d σ⁻¹).card := by
  classical
  let e : Equiv.Perm (Equiv.Perm (CubeVertex d)) :=
    { toFun := fun σ => σ⁻¹
      invFun := fun σ => σ⁻¹
      left_inv := inv_inv
      right_inv := inv_inv }
  apply 𝔓                 e
  intro σ
  simp [e]

end OMA578Riordan

/- Integrated from CopyBound578.lean -/

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable instance connectedComponentVertexFintype
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : Fintype c :=
  𝓔                c

def connectedComponentEquivSupp {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : c ≃ c.supp where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _x := rfl
  right_inv _x := rfl

theorem sum_card_connectedComponent_supp {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ c : G.ConnectedComponent, 𝒥            c) = 𝒥            V := by
  classical
  have hpair :
      ((𝒦           : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
        (fun c => c.supp.toFinset) := by
    intro c hc c' hc' hcc'
    exact Set.disjoint_toFinset.mpr
      (SimpleGraph.pairwise_disjoint_supp_connectedComponent G hcc')
  have hunion :
      (𝒦           : Finset G.ConnectedComponent).biUnion
        (fun c => c.supp.toFinset) = (𝒦           : Finset V) := by
    ext v
    simp only [𝒬                 , 𝒴              , 𝔛               ,
      true_and]
    exact ⟨fun _ => trivial, fun _ =>
      ⟨G.connectedComponentMk v, ConnectedComponent.connectedComponentMk_mem⟩⟩
  calc
    (∑ c : G.ConnectedComponent, 𝒥            c) =
        ∑ c : G.ConnectedComponent, c.supp.toFinset.card := by
          apply 𝒢                rfl
          intro c hc
          exact (𝔯                  (connectedComponentEquivSupp c)).trans
            ((Set.fintypeCard_eq_ncard c.supp).trans
              (𝓴                           c.supp))
    _ = ((𝒦           : Finset G.ConnectedComponent).biUnion
        fun c => c.supp.toFinset).card :=
      (𝓑                   hpair).symm
    _ = 𝒥            V := by rw [hunion, 𝓃               ]

end OMA578Riordan

/- Integrated from PermFiber578.lean -/

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem card_perms_fixing_finset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    ((𝒦           : Finset (Equiv.Perm α)).filter fun σ =>
        ∀ x ∈ S, σ x = x).card = 𝓅             (𝒥            α - S.card) := by
  classical
  let T : Finset (Equiv.Perm α) :=
    (𝒦           : Finset (Equiv.Perm {x : α // x ∉ S})).image
      Equiv.Perm.ofSubtype
  have hT : T =
      (𝒦           : Finset (Equiv.Perm α)).filter fun σ =>
        ∀ x ∈ S, σ x = x := by
    ext σ
    simp only [T, 𝒲               , 𝒴              , true_and,
      𝒜                ]
    constructor
    · rintro ⟨τ, rfl⟩ x hx
      exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa)
    · intro hfix
      have hsupp : (σ.support : Set α) ⊆ {x | x ∉ S} := by
        intro x hx
        simpa only [𝔗                ] using fun hxS =>
          (Equiv.Perm.mem_support.mp hx) (hfix x hxS)
      rw [← Equiv.Perm.mem_range_ofSubtype_iff] at hsupp
      obtain ⟨τ, hτ⟩ := hsupp
      exact ⟨τ, hτ⟩
  rw [← hT]
  rw [𝓻.mpr                     Equiv.Perm.ofSubtype_injective.injOn,
    𝓃               , 𝔇                ]
  congr 1
  rw [𝔬                         ]
  simp

theorem card_perms_agreeing_on_finset {α : Type*} [Fintype α]
    [DecidableEq α] (S : Finset α) (σ₀ : Equiv.Perm α) :
    ((𝒦           : Finset (Equiv.Perm α)).filter fun σ =>
        ∀ x ∈ S, σ x = σ₀ x).card = 𝓅             (𝒥            α - S.card) := by
  classical
  let e : Equiv.Perm α ≃ Equiv.Perm α := Equiv.mulLeft σ₀⁻¹
  have he (σ : Equiv.Perm α) :
      (∀ x ∈ S, σ x = σ₀ x) ↔
        ∀ x ∈ S, e σ x = x := by
    constructor
    · intro h x hx
      simp [e, h x hx]
    · intro h x hx
      have hx' := h x hx
      simpa [e] using congr_arg σ₀ hx'
  calc
    ((𝒦           : Finset (Equiv.Perm α)).filter fun σ =>
        ∀ x ∈ S, σ x = σ₀ x).card =
      ((𝒦           : Finset (Equiv.Perm α)).filter fun σ =>
        ∀ x ∈ S, e σ x = x).card := by
          congr 1
          ext σ
          simp only [𝒜                , 𝒴              , true_and]
          exact he σ
    _ = ((𝒦           : Finset (Equiv.Perm α)).filter fun τ =>
        ∀ x ∈ S, τ x = x).card := by
          apply 𝔓                 e
          intro σ
          simp only [𝒜                , 𝒴              , true_and]
    _ = _ := card_perms_fixing_finset S

end OMA578Riordan

/- Integrated from Components578.lean -/

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable def ambientSetFinset {V : Type*} [Fintype V]
    (S : Set V) : Finset V := by
  classical
  exact 𝒦.filter           fun v => v ∈ S

@[simp] theorem mem_ambientSetFinset {V : Type*} [Fintype V]
    {S : Set V} {v : V} : v ∈ ambientSetFinset S ↔ v ∈ S := by
  classical
  simp [ambientSetFinset]

theorem support_graphOfEdges_eq_edgeSupport {V : Type*} [Fintype V]
    [DecidableEq V] {F : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ F, ¬e.IsDiag) :
    ambientSetFinset (graphOfEdges F).support = edgeSupport F := by
  classical
  ext v
  simp only [mem_ambientSetFinset, edgeSupport, 𝒬                 ]
  constructor
  · intro hv
    rw [SimpleGraph.mem_support] at hv
    obtain ⟨w, hvw⟩ := hv
    rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj] at hvw
    exact ⟨s(v, w), hvw.1, by simp [Sym2.mem_toFinset]⟩
  · rintro ⟨e, heF, hve⟩
    rw [Sym2.mem_toFinset, Sym2.mem_iff_exists] at hve
    obtain ⟨w, rfl⟩ := hve
    rw [SimpleGraph.mem_support]
    refine ⟨w, ?_⟩
    rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj]
    exact ⟨heF, by simpa using hdiag s(v, w) heF⟩

noncomputable def supportComponents {V : Type*} [Fintype V]
    [DecidableEq V] (F : Finset (Sym2 V)) :
    Finset (graphOfEdges F).ConnectedComponent := by
  classical
  exact (edgeSupport F).image (graphOfEdges F).connectedComponentMk

theorem supportComponent_supp_subset_edgeSupport {V : Type*} [Fintype V]
    [DecidableEq V] {F : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ F, ¬e.IsDiag)
    {c : (graphOfEdges F).ConnectedComponent} (hc : c ∈ supportComponents F) :
    ambientSetFinset c.supp ⊆ edgeSupport F := by
  classical
  rw [supportComponents, 𝒲               ] at hc
  obtain ⟨v, hvF, rfl⟩ := hc
  intro x hx
  have hvSupport : v ∈ (graphOfEdges F).support := by
    rw [← mem_ambientSetFinset, support_graphOfEdges_eq_edgeSupport hdiag]
    exact hvF
  have hxreach : (graphOfEdges F).Reachable x v := by
    simpa only [mem_ambientSetFinset, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq] using hx
  have hxSupport : x ∈ (graphOfEdges F).support := by
    by_cases hxv : x = v
    · simpa [hxv] using hvSupport
    · exact SimpleGraph.mem_support_of_reachable hxv hxreach
  rw [← mem_ambientSetFinset,
    support_graphOfEdges_eq_edgeSupport hdiag] at hxSupport
  exact hxSupport

theorem biUnion_supportComponents_eq_edgeSupport {V : Type*} [Fintype V]
    [DecidableEq V] {F : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ F, ¬e.IsDiag) :
    (supportComponents F).biUnion (fun c => ambientSetFinset c.supp) =
      edgeSupport F := by
  classical
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [𝒬                 ] at hv
    obtain ⟨c, hc, hvc⟩ := hv
    exact supportComponent_supp_subset_edgeSupport hdiag hc hvc
  · intro v hv
    simp only [𝒬                 ]
    refine ⟨(graphOfEdges F).connectedComponentMk v, ?_, ?_⟩
    · rw [supportComponents, 𝒲               ]
      exact ⟨v, hv, rfl⟩
    · rw [mem_ambientSetFinset]
      exact ConnectedComponent.connectedComponentMk_mem

theorem supportComponents_pairwiseDisjoint {V : Type*} [Fintype V]
    [DecidableEq V] (F : Finset (Sym2 V)) :
    ((supportComponents F : Finset (graphOfEdges F).ConnectedComponent) :
      Set (graphOfEdges F).ConnectedComponent).PairwiseDisjoint
        (fun c => ambientSetFinset c.supp) := by
  classical
  intro c hc c' hc' hcc'
  change Disjoint (ambientSetFinset c.supp) (ambientSetFinset c'.supp)
  rw [𝒸                   ]
  intro v hvc hvc'
  rw [mem_ambientSetFinset] at hvc hvc'
  exact Set.disjoint_left.mp
    (SimpleGraph.pairwise_disjoint_supp_connectedComponent (graphOfEdges F) hcc')
      hvc hvc'

theorem sum_card_supportComponents {V : Type*} [Fintype V]
    [DecidableEq V] {F : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ F, ¬e.IsDiag) :
    (∑ c ∈ supportComponents F, (ambientSetFinset c.supp).card) =
      (edgeSupport F).card := by
  classical
  rw [← 𝓑                   (supportComponents_pairwiseDisjoint F),
    biUnion_supportComponents_eq_edgeSupport hdiag]

theorem supportComponent_connected_in_cube (d : ℕ)
    {F : Finset (Sym2 (CubeVertex d))}
    (hF : F ⊆ (cubeGraph d).edgeFinset)
    {c : (graphOfEdges F).ConnectedComponent} :
    ((cubeGraph d).induce c.supp).Connected := by
  classical
  have hgraph : graphOfEdges F ≤ cubeGraph d := by
    intro v w hvw
    rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj] at hvw
    exact SimpleGraph.mem_edgeFinset.mp (hF hvw.1)
  exact c.connected_toSimpleGraph.mono fun v w hvw => hgraph hvw

theorem card_union_sym2_toFinset_eq_three {V : Type*} [DecidableEq V]
    {e f : Sym2 V} (he : ¬e.IsDiag) (hf : ¬f.IsDiag) (hef : e ≠ f)
    (hinter : ¬Disjoint e.toFinset f.toFinset) :
    (e.toFinset ∪ f.toFinset).card = 3 := by
  classical
  obtain ⟨x, hxe, hxf⟩ := 𝓹.mp                       hinter
  rw [Sym2.mem_toFinset, Sym2.mem_iff_exists] at hxe hxf
  obtain ⟨y, rfl⟩ := hxe
  obtain ⟨z, rfl⟩ := hxf
  have hxy : x ≠ y := by simpa using he
  have hxz : x ≠ z := by simpa using hf
  have hyz : y ≠ z := by
    intro h
    subst z
    exact hef rfl
  rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq]
  simp [hxy, hxz, hyz]

theorem edge_toFinset_subset_component {V : Type*} [Fintype V]
    [DecidableEq V] {F : Finset (Sym2 V)}
    {c : (graphOfEdges F).ConnectedComponent} {e : Sym2 V} {v : V}
    (heF : e ∈ F) (heDiag : ¬e.IsDiag)
    (hve : v ∈ e.toFinset) (hvc : v ∈ c.supp) :
    e.toFinset ⊆ ambientSetFinset c.supp := by
  classical
  rw [Sym2.mem_toFinset, Sym2.mem_iff_exists] at hve
  obtain ⟨w, rfl⟩ := hve
  intro x hx
  simp only [mem_ambientSetFinset]
  have hx' : x = v ∨ x = w := by
    simpa [Sym2.toFinset_mk_eq] using hx
  rcases hx' with hxv | hxw
  · simpa [hxv] using hvc
  · have hvx : (graphOfEdges F).Adj v x := by
      rw [hxw]
      rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj]
      exact ⟨heF, by simpa using heDiag⟩
    exact (c.mem_supp_congr_adj hvx).mp hvc

theorem overlapCore_hasNoIsolatedEdge {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) {e : Sym2 V} (he : e ∈ overlapCore F) :
    ¬IsIsolatedEdge (overlapCore F) e := by
  classical
  have heF : e ∈ F := (𝒵.mp                he).1
  have hnotIsoF : ¬IsIsolatedEdge F e := by
    intro heIso
    exact (𝒵.mp                he).2
      (𝒜.mpr                 ⟨heF, heIso⟩)
  intro heIsoCore
  have hex : ∃ f ∈ F, f ≠ e ∧ ¬Disjoint e.toFinset f.toFinset := by
    unfold IsIsolatedEdge at hnotIsoF
    push Not at hnotIsoF
    exact hnotIsoF heF
  obtain ⟨f, hfF, hfe, hndis⟩ := hex
  have hfNotIso : f ∉ isolatedEdges F := by
    intro hfIso
    have hfprop := (𝒜.mp                 hfIso).2
    exact hndis (hfprop.2 e heF hfe.symm).symm
  have hfCore : f ∈ overlapCore F := 𝒵.mpr                ⟨hfF, hfNotIso⟩
  exact hndis (heIsoCore.2 f hfCore hfe)

end OMA578Riordan

/- Integrated from Density578.lean -/

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem cube_induce_degree_le (d : ℕ) (S : Finset (CubeVertex d))
    (v : S) : ((cubeGraph d).induce (S : Set (CubeVertex d))).degree v ≤ d := by
  classical
  let f :
      ((cubeGraph d).induce (S : Set (CubeVertex d))).neighborSet v →
        (cubeGraph d).neighborSet (v : CubeVertex d) :=
    fun w => ⟨w.1.1, w.2⟩
  calc
    ((cubeGraph d).induce (S : Set (CubeVertex d))).degree v =
        𝒥           
          (((cubeGraph d).induce (S : Set (CubeVertex d))).neighborSet v) := by
            rw [SimpleGraph.card_neighborSet_eq_degree]
    _ ≤ 𝒥            ((cubeGraph d).neighborSet (v : CubeVertex d)) :=
      𝔭                            f (fun x y h => by
        have hval : (x.1.1 : CubeVertex d) = y.1.1 :=
          congr_arg
            (fun z : (cubeGraph d).neighborSet (v : CubeVertex d) =>
              (z : CubeVertex d)) h
        exact Subtype.ext (Subtype.ext hval))
    _ = (cubeGraph d).degree (v : CubeVertex d) :=
      SimpleGraph.card_neighborSet_eq_degree _ _
    _ = d := cube_degree d v

/-- A deliberately elementary version of the cube-density estimate used in
Riordan's overlap argument.  The two inputs are only the maximum-degree
bound and the complete-graph bound. -/
theorem two_mul_card_edges_induce_cube_le (d : ℕ)
    (S : Finset (CubeVertex d)) (hS : 3 ≤ S.card) :
    2 * ((cubeGraph d).induce (S : Set (CubeVertex d))).edgeFinset.card ≤
      (d + 4) * (S.card - 2) := by
  classical
  let H := (cubeGraph d).induce (S : Set (CubeVertex d))
  have hcard : 𝒥            S = S.card := 𝓖                _
  have hdeg : 2 * H.edgeFinset.card ≤ d * S.card := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    calc
      (∑ v : S, H.degree v) ≤ ∑ _v : S, d := by
        exact 𝒩                 fun v _ => cube_induce_degree_le d S v
      _ = d * S.card := by simp [mul_comm]
  have hcomplete : 2 * H.edgeFinset.card ≤ S.card * (S.card - 1) := by
    calc
      2 * H.edgeFinset.card ≤ 2 * (𝒥            S).choose 2 := by
        gcongr
        exact H.card_edgeFinset_le_card_choose_two
      _ = S.card * (S.card - 1) := by
        rw [hcard, mul_comm 2, 𝔍                   ,
          Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self S.card)]
  have hsub_two : S.card - 2 + 2 = S.card := 𝓩                  (by omega)
  have hsub_one : S.card - 1 + 1 = S.card := 𝓩                  (by omega)
  by_cases hsmall : d + 4 ≤ 2 * S.card
  · exact hdeg.trans (by nlinarith)
  · exact hcomplete.trans (by nlinarith)

end OMA578Riordan

/- Integrated from CoverFamily578.lean -/

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem connectedCubeSet_exists_covering_walk (d : ℕ)
    (S : Finset (CubeVertex d))
    (hconn : ((cubeGraph d).induce (S : Set (CubeVertex d))).Connected) :
    ∃ z : CubeWalkLength d (2 * (S.card - 1)),
      z.2.2.1.support.toFinset = S := by
  classical
  have hcardSubtype : 𝒥            S = S.card := 𝓖                S
  obtain ⟨u, p, hpsupp, hplen⟩ :=
    connected_exists_covering_closedWalk S.card S
      ((cubeGraph d).induce (S : Set (CubeVertex d))) hcardSubtype hconn
  let q : (cubeGraph d).Walk (u : CubeVertex d) u :=
    p.map (Embedding.induce _).toHom
  have hqlen : q.length = 2 * (S.card - 1) := by
    change (p.map (Embedding.induce _).toHom).length = _
    rw [Walk.length_map]
    exact hplen
  have hqsupp : q.support.toFinset = S := by
    ext x
    change x ∈ (p.map (Embedding.induce _).toHom).support.toFinset ↔ x ∈ S
    rw [Walk.support_map]
    simp only [𝔖                , 𝓼           ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact y.property
    · intro hx
      let y : S := ⟨x, hx⟩
      have hy : y ∈ p.support := by
        have : y ∈ p.support.toFinset := by rw [hpsupp]; simp
        simpa using this
      exact ⟨y, hy, rfl⟩
  exact ⟨⟨u, u, ⟨q, hqlen⟩⟩, hqsupp⟩

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

/-- The graph carried by an overlap edge set after discarding ambient
vertices which do not meet an overlap edge. -/
noncomputable def overlapSupportGraph (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) :
    SimpleGraph (edgeSupport F) :=
  (graphOfEdges F).induce (edgeSupport F : Set (CubeVertex d))

/-- Number of nontrivial connected components of an overlap edge set. -/
noncomputable def overlapComponentCount (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) : ℕ :=
  𝓈        (overlapSupportGraph d F).ConnectedComponent

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

def cubeStep (d : ℕ) (v : CubeVertex d) (i : Fin d) : CubeVertex d :=
  𝔎               v i (v i + 1)

theorem cubeStep_injective (d : ℕ) (v : CubeVertex d) :
    𝓢                  (cubeStep d v) := by
  intro i j h
  replace h := congr_fun h i
  by_cases hij : i = j <;> simp_all +decide [cubeStep]

theorem cubeStep_step (d : ℕ) (v : CubeVertex d) (i : Fin d) :
    cubeStep d (cubeStep d v i) i = v := by
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have htwo' : (1 + 1 : ZMod 2) = 0 := by
    change (2 : ZMod 2) = 0
    exact htwo
  ext j
  by_cases hji : j = i
  · subst j
    simpa [cubeStep, add_assoc] using htwo'
  · simp [cubeStep, hji]

noncomputable def cubeStepCoordinate (d : ℕ) {x y : CubeVertex d}
    (h : (cubeGraph d).Adj x y) : Fin d := by
  classical
  have hy : y ∈ (cubeGraph d).neighborFinset x := by simpa using h
  rw [cube_neighborFinset] at hy
  exact Classical.choose (𝒲.mp                hy)

theorem cubeStepCoordinate_spec (d : ℕ) {x y : CubeVertex d}
    (h : (cubeGraph d).Adj x y) :
    cubeStep d x (cubeStepCoordinate d h) = y := by
  classical
  have hy : y ∈ (cubeGraph d).neighborFinset x := by simpa using h
  rw [cube_neighborFinset] at hy
  exact (Classical.choose_spec (𝒲.mp                hy)).2

theorem cubeStepCoordinate_unique (d : ℕ) {x y : CubeVertex d}
    (h : (cubeGraph d).Adj x y) {i : Fin d}
    (hi : cubeStep d x i = y) : cubeStepCoordinate d h = i := by
  apply cubeStep_injective d x
  rw [cubeStepCoordinate_spec, hi]

theorem cubeStepCoordinate_symm (d : ℕ) {x y : CubeVertex d}
    (h : (cubeGraph d).Adj x y) :
    cubeStepCoordinate d h.symm = cubeStepCoordinate d h := by
  apply cubeStepCoordinate_unique d h.symm
  let i := cubeStepCoordinate d h
  have hxy : cubeStep d x i = y := cubeStepCoordinate_spec d h
  calc
    cubeStep d y i = cubeStep d (cubeStep d x i) i := by rw [hxy]
    _ = x := cubeStep_step d x i

theorem cube_adj_second_eq_of_first_eq_coordinate_eq (d : ℕ)
    {x y x' y' : CubeVertex d}
    (h : (cubeGraph d).Adj x y) (h' : (cubeGraph d).Adj x' y')
    (hx : x = x')
    (hc : cubeStepCoordinate d h = cubeStepCoordinate d h') : y = y' := by
  subst x'
  calc
    y = cubeStep d x (cubeStepCoordinate d h) :=
      (cubeStepCoordinate_spec d h).symm
    _ = cubeStep d x (cubeStepCoordinate d h') :=
      congrArg (cubeStep d x) hc
    _ = y' := cubeStepCoordinate_spec d h'

theorem copy_eq_along_walk {V : Type*} {G T : SimpleGraph V}
    (hTG : T ≤ G) (d : ℕ)
    (f g : SimpleGraph.Copy G (cubeGraph d))
    {u v : V} (p : T.Walk u v)
    (hcoord : ∀ {x y : V} (hxy : T.Adj x y),
      cubeStepCoordinate d (f.toHom.map_rel (hTG hxy)) =
        cubeStepCoordinate d (g.toHom.map_rel (hTG hxy)))
    (hu : f u = g u) : f v = g v := by
  induction p with
  | nil => exact hu
  | @cons u w v huw p ih =>
      apply ih
      exact cube_adj_second_eq_of_first_eq_coordinate_eq d
        (f.toHom.map_rel (hTG huw)) (g.toHom.map_rel (hTG huw)) hu
        (hcoord huw)

theorem cubeStepCoordinate_eq_of_edge_eq (d : ℕ)
    {x y x' y' : CubeVertex d}
    (h : (cubeGraph d).Adj x y) (h' : (cubeGraph d).Adj x' y')
    (he : s(x, y) = s(x', y')) :
    cubeStepCoordinate d h = cubeStepCoordinate d h' := by
  have hep : (x, y) = (x', y') ∨ (x, y) = (x', y').swap :=
    Sym2.mk_eq_mk_iff.mp he
  rcases hep with he | he
  · cases he
    rfl
  · have hxy : x = y' := congrArg Prod.fst he
    have hyx : y = x' := congrArg Prod.snd he
    subst y'
    subst x'
    exact (cubeStepCoordinate_symm d h).symm

noncomputable def componentSpanningTree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) : SimpleGraph c :=
  Classical.choose c.connected_toSimpleGraph.exists_isTree_le

theorem componentSpanningTree_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) :
    componentSpanningTree G c ≤ c.toSimpleGraph :=
  (Classical.choose_spec c.connected_toSimpleGraph.exists_isTree_le).1

theorem componentSpanningTree_isTree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) :
    (componentSpanningTree G c).IsTree :=
  (Classical.choose_spec c.connected_toSimpleGraph.exists_isTree_le).2

noncomputable def componentRoot {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : c :=
  ⟨Classical.choose c.nonempty_supp, Classical.choose_spec c.nonempty_supp⟩

theorem treeEdgeAdj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent)
    (e : (componentSpanningTree G c).edgeSet) :
    (componentSpanningTree G c).Adj e.1.out.1 e.1.out.2 := by
  rw [← (componentSpanningTree G c).mem_edgeSet]
  have hout : s(e.1.out.1, e.1.out.2) = e.1 := by
    exact e.1.out_eq
  rw [hout]
  exact e.2

noncomputable def copyOnComponent {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (f : SimpleGraph.Copy G (cubeGraph d))
    (c : G.ConnectedComponent) :
    SimpleGraph.Copy c.toSimpleGraph (cubeGraph d) where
  toHom := f.toHom.comp c.toSimpleGraph_hom
  injective' := f.injective.comp Subtype.val_injective

noncomputable instance componentSpanningTreeEdgeSetFintype
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) :
    Fintype (componentSpanningTree G c).edgeSet := 𝓔                _

abbrev SharpCopyCode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :=
  ∀ c : G.ConnectedComponent,
    CubeVertex d × ((componentSpanningTree G c).edgeSet → Fin d)

noncomputable def sharpCopyCode {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (f : SimpleGraph.Copy G (cubeGraph d)) : SharpCopyCode G d :=
  fun c =>
    ⟨f (componentRoot c).1, fun e =>
      cubeStepCoordinate d
        ((copyOnComponent G d f c).toHom.map_rel
          (componentSpanningTree_le G c (treeEdgeAdj G c e)))⟩

theorem sharpCopyCode_coordinate_eq {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (f g : SimpleGraph.Copy G (cubeGraph d))
    (hfg : sharpCopyCode G d f = sharpCopyCode G d g)
    (c : G.ConnectedComponent) {x y : c}
    (hxy : (componentSpanningTree G c).Adj x y) :
    cubeStepCoordinate d
        ((copyOnComponent G d f c).toHom.map_rel
          (componentSpanningTree_le G c hxy)) =
      cubeStepCoordinate d
        ((copyOnComponent G d g c).toHom.map_rel
          (componentSpanningTree_le G c hxy)) := by
  classical
  let e : (componentSpanningTree G c).edgeSet :=
    ⟨s(x, y), by simpa using hxy⟩
  have hfun : (sharpCopyCode G d f c).2 =
      (sharpCopyCode G d g c).2 :=
    congrArg Prod.snd (congrFun hfg c)
  have heq := congrFun hfun e
  have hout : s(e.1.out.1, e.1.out.2) = s(x, y) := by
    exact e.1.out_eq
  have hfedge :
      s((copyOnComponent G d f c) e.1.out.1,
          (copyOnComponent G d f c) e.1.out.2) =
        s((copyOnComponent G d f c) x,
          (copyOnComponent G d f c) y) := by
    simpa using congrArg (Sym2.map (copyOnComponent G d f c)) hout
  have hgedge :
      s((copyOnComponent G d g c) e.1.out.1,
          (copyOnComponent G d g c) e.1.out.2) =
        s((copyOnComponent G d g c) x,
          (copyOnComponent G d g c) y) := by
    simpa using congrArg (Sym2.map (copyOnComponent G d g c)) hout
  have hfcoord := cubeStepCoordinate_eq_of_edge_eq d
    ((copyOnComponent G d f c).toHom.map_rel
      (componentSpanningTree_le G c (treeEdgeAdj G c e)))
    ((copyOnComponent G d f c).toHom.map_rel
      (componentSpanningTree_le G c hxy)) hfedge
  have hgcoord := cubeStepCoordinate_eq_of_edge_eq d
    ((copyOnComponent G d g c).toHom.map_rel
      (componentSpanningTree_le G c (treeEdgeAdj G c e)))
    ((copyOnComponent G d g c).toHom.map_rel
      (componentSpanningTree_le G c hxy)) hgedge
  exact hfcoord.symm.trans (heq.trans hgcoord)

theorem sharpCopyCode_injective {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    𝓢                  (sharpCopyCode G d) := by
  classical
  intro f g hfg
  apply SimpleGraph.Copy.ext
  intro v
  let c := G.connectedComponentMk v
  let x : c := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  have hreach : (componentSpanningTree G c).Reachable (componentRoot c) x :=
    (componentSpanningTree_isTree G c).connected.preconnected _ _
  let p : (componentSpanningTree G c).Walk (componentRoot c) x :=
    Classical.choice hreach
  have hroot : (copyOnComponent G d f c) (componentRoot c) =
      (copyOnComponent G d g c) (componentRoot c) := by
    exact congrArg Prod.fst (congrFun hfg c)
  have hx := copy_eq_along_walk (componentSpanningTree_le G c) d
    (copyOnComponent G d f c) (copyOnComponent G d g c) p
    (fun hxy => sharpCopyCode_coordinate_eq G d f g hfg c hxy) hroot
  exact hx

theorem card_componentSpanningTree_edgeSet {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) :
    𝒥            (componentSpanningTree G c).edgeSet = 𝒥            c - 1 := by
  have htree := (componentSpanningTree_isTree G c).card_edgeFinset
  rw [(componentSpanningTree G c).edgeFinset_card] at htree
  omega

theorem sharpCopyCode_finite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    Finite (SharpCopyCode G d) := by
  unfold SharpCopyCode
  infer_instance

theorem natCard_SharpCopyCode {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    𝓈        (SharpCopyCode G d) =
      (2 ^ d) ^ 𝓈        G.ConnectedComponent *
        d ^ (𝒥            V - 𝓈        G.ConnectedComponent) := by
  classical
  let : Fintype (SharpCopyCode G d) := by
    exact Pi.instFintype
  rw [𝒳                       ]
  unfold SharpCopyCode
  rw [𝓯              ]
  simp_rw [𝔅                , card_cubeVertex, 𝔮               ,
    𝓪               , card_componentSpanningTree_edgeSet]
  rw [𝓉                      , 𝓨                , 𝓃               ]
  rw [𝓳                         ]
  congr 1
  · rw [𝒳                       ]
  · congr 1
    have htsub := 𝓘                      
      (𝒦           : Finset G.ConnectedComponent)
      (f := fun c => 𝒥            c) (g := fun _ => 1)
      (by
        intro c hc
        obtain ⟨v, hv⟩ := c.nonempty_supp
        exact 𝓺.mpr                    ⟨⟨v, hv⟩⟩)
    calc
      (∑ i : G.ConnectedComponent, (𝒥            i - 1)) =
          (∑ i : G.ConnectedComponent, 𝒥            i) -
            ∑ _i : G.ConnectedComponent, 1 := by simpa using htsub
      _ = _ := by
        rw [sum_card_connectedComponent_supp]
        simp [𝒳                       ]

theorem natCard_copy_le_cube_tree_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) :
    𝓈        (SimpleGraph.Copy G (cubeGraph d)) ≤
      (2 ^ d) ^ 𝓈        G.ConnectedComponent *
        d ^ (𝒥            V - 𝓈        G.ConnectedComponent) := by
  classical
  let : Finite (SharpCopyCode G d) := sharpCopyCode_finite G d
  rw [← natCard_SharpCopyCode G d]
  exact Nat.card_le_card_of_injective (sharpCopyCode G d)
    (sharpCopyCode_injective G d)

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem pow_le_nine_pow_mul_descFactorial {n s : ℕ}
    (hn : 0 < n) (hs : s ≤ n) :
    (n : ℝ) ^ s ≤ 9 ^ s * (n.descFactorial s : ℝ) := by
  by_cases hsmall : 2 * s ≤ n
  · have hhalf : n ≤ 2 * (n + 1 - s) := by omega
    have hpowNat : n ^ s ≤ 2 ^ s * (n + 1 - s) ^ s := by
      rw [← mul_pow]
      exact 𝓦                   hhalf s
    have hdescNat := n.pow_sub_le_descFactorial s
    have hmainNat : n ^ s ≤ 9 ^ s * n.descFactorial s := by
      calc
        n ^ s ≤ 2 ^ s * (n + 1 - s) ^ s := hpowNat
        _ ≤ 9 ^ s * n.descFactorial s := by gcongr; omega
    exact_mod_cast hmainNat
  · have hn2s : n ≤ 2 * s := by omega
    have hsqrt : (1 : ℝ) ≤ 𝓇         (2 * Real.pi * n) := by
      rw [𝕿               ]
      have hpi : (3 : ℝ) < Real.pi := 𝕽               
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hbase : 0 ≤ (n : ℝ) / 𝒰        1 := by positivity
    have hfactorialLower :
        ((n : ℝ) / 𝒰        1) ^ n ≤ (n.factorial : ℝ) := by
      exact (le_mul_of_one_le_left (pow_nonneg hbase n) hsqrt).trans
        (Stirling.le_factorial_stirling n)
    have hexp : 𝒰        1 ≤ (3 : ℝ) := 𝖅.le                    
    have hremainingNat : (n - s).factorial ≤ n ^ (n - s) :=
      (n - s).factorial_le_pow.trans
        (𝓦                   (𝓷          n s) (n - s))
    have hremaining : ((n - s).factorial : ℝ) ≤ (n : ℝ) ^ (n - s) := by
      exact_mod_cast hremainingNat
    have hfacIdentity :
        ((n - s).factorial : ℝ) * (n.descFactorial s : ℝ) =
          (n.factorial : ℝ) := by
      exact_mod_cast 𝒹                               hs
    have hnexp : (n : ℝ) ^ n ≤
        (3 : ℝ) ^ n * (n : ℝ) ^ (n - s) *
          (n.descFactorial s : ℝ) := by
      calc
        (n : ℝ) ^ n = (𝒰        1) ^ n *
            (((n : ℝ) / 𝒰        1) ^ n) := by
              rw [div_pow]
              field_simp
        _ ≤ (𝒰        1) ^ n * (n.factorial : ℝ) := by gcongr
        _ ≤ (3 : ℝ) ^ n * (n.factorial : ℝ) := by gcongr
        _ = (3 : ℝ) ^ n * ((n - s).factorial : ℝ) *
            (n.descFactorial s : ℝ) := by rw [← hfacIdentity]; ring
        _ ≤ (3 : ℝ) ^ n * (n : ℝ) ^ (n - s) *
            (n.descFactorial s : ℝ) := by gcongr
    have hcancel : (n : ℝ) ^ s ≤
        (3 : ℝ) ^ n * (n.descFactorial s : ℝ) := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hpowpos : (0 : ℝ) < (n : ℝ) ^ (n - s) := pow_pos hnpos _
      have hpowEq : (n : ℝ) ^ n =
          (n : ℝ) ^ (n - s) * (n : ℝ) ^ s := by
        rw [← pow_add]
        congr 1
        omega
      have hmul : (n : ℝ) ^ (n - s) * (n : ℝ) ^ s ≤
          (n : ℝ) ^ (n - s) *
            ((3 : ℝ) ^ n * (n.descFactorial s : ℝ)) := by
        rw [← hpowEq]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hnexp
      exact le_of_mul_le_mul_left hmul hpowpos
    have hthreeNine : (3 : ℝ) ^ n ≤ 9 ^ s := by
      calc
        (3 : ℝ) ^ n ≤ 3 ^ (2 * s) := by gcongr; norm_num
        _ = 9 ^ s := by rw [pow_mul]; norm_num
    exact hcancel.trans (mul_le_mul_of_nonneg_right hthreeNine (by positivity))

theorem rooted_factorial_ratio_le {n s k : ℕ}
    (hn : 0 < n) (hs : s ≤ n) (hk : k ≤ s)
    (hs2 : s ≤ 2 * (s - k)) :
    (n : ℝ) ^ k * ((n - s).factorial : ℝ) /
        (n.factorial : ℝ) ≤
      ((81 : ℝ) / n) ^ (s - k) := by
  have hdescPosNat : 0 < n.descFactorial s :=
    𝓜.mpr                     hs
  have hdescPos : (0 : ℝ) < n.descFactorial s := by
    exact_mod_cast hdescPosNat
  have hremainPos : (0 : ℝ) < (n - s).factorial := by positivity
  have hfac : ((n - s).factorial : ℝ) * (n.descFactorial s : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast 𝒹                               hs
  have hratio :
      (n : ℝ) ^ k * ((n - s).factorial : ℝ) /
          (n.factorial : ℝ) =
        (n : ℝ) ^ k / (n.descFactorial s : ℝ) := by
    rw [← hfac]
    field_simp
  rw [hratio, div_pow]
  have hpow := pow_le_nine_pow_mul_descFactorial hn hs
  have hpowSplit : (n : ℝ) ^ s =
      (n : ℝ) ^ k * (n : ℝ) ^ (s - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : (n : ℝ) ^ k / (n.descFactorial s : ℝ) ≤
      (9 : ℝ) ^ s / (n : ℝ) ^ (s - k) := by
    rw [div_le_div_iff₀ hdescPos (pow_pos hnR _)]
    rw [hpowSplit] at hpow
    nlinarith [pow_pos hnR k]
  have hnine : (9 : ℝ) ^ s ≤ 81 ^ (s - k) := by
    calc
      (9 : ℝ) ^ s ≤ 9 ^ (2 * (s - k)) := by gcongr; norm_num
      _ = 81 ^ (s - k) := by rw [pow_mul]; norm_num
  exact hbase.trans (by
    apply div_le_div_of_nonneg_right hnine
    positivity)

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem overlapSupportGraph_component_card_two_le (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hF : F ⊆ (cubeGraph d).edgeFinset)
    (c : (overlapSupportGraph d F).ConnectedComponent) :
    2 ≤ 𝒥            c := by
  classical
  obtain ⟨x, hxc⟩ := c.nonempty_supp
  have hxSupport : x.1 ∈ edgeSupport F := x.2
  simp only [edgeSupport, 𝒬                 ] at hxSupport
  obtain ⟨e, heF, hxe⟩ := hxSupport
  rw [Sym2.mem_toFinset, Sym2.mem_iff_exists] at hxe
  obtain ⟨y, hey⟩ := hxe
  subst e
  have hcube : (cubeGraph d).Adj x.1 y :=
    SimpleGraph.mem_edgeFinset.mp (hF heF)
  have hySupport : y ∈ edgeSupport F := by
    simp only [edgeSupport, 𝒬                 ]
    exact ⟨s(x.1, y), heF, by simp [Sym2.mem_toFinset]⟩
  let yS : edgeSupport F := ⟨y, hySupport⟩
  have hxy : (overlapSupportGraph d F).Adj x yS := by
    rw [overlapSupportGraph, SimpleGraph.induce_adj]
    rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj]
    exact ⟨heF, hcube.ne⟩
  have hyc : yS ∈ c.supp := (c.mem_supp_congr_adj hxy).mp hxc
  let xc : c := ⟨x, hxc⟩
  let yc : c := ⟨yS, hyc⟩
  have hxyne : xc ≠ yc := by
    intro h
    have hval : x.1 = y := congrArg (fun z : c => z.1.1) h
    exact hcube.ne hval
  exact (𝓥.mpr                                  ⟨⟨xc, yc, hxyne⟩⟩)

theorem two_mul_overlapComponentCount_le_support_card (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hF : F ⊆ (cubeGraph d).edgeFinset) :
    2 * overlapComponentCount d F ≤ (edgeSupport F).card := by
  classical
  let H := overlapSupportGraph d F
  have hsum : (∑ c : H.ConnectedComponent, 𝒥            c) =
      (edgeSupport F).card := by
    rw [sum_card_connectedComponent_supp]
    exact 𝓖                _
  calc
    2 * overlapComponentCount d F =
      ∑ _c : H.ConnectedComponent, 2 := by
      simp [overlapComponentCount, H, 𝒳                       , 𝓽           ]
    _ ≤ ∑ c : H.ConnectedComponent, 𝒥            c := by
      exact 𝒩                 fun c _ =>
        overlapSupportGraph_component_card_two_le d F hF c
    _ = _ := hsum

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

def overlapSupportHom (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) :
    overlapSupportGraph d F →g graphOfEdges F where
  toFun := fun x => x.1
  map_rel' := by
    intro x y hxy
    exact hxy

noncomputable def overlapSupportComponentMap (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) :
    (overlapSupportGraph d F).ConnectedComponent →
      (graphOfEdges F).ConnectedComponent :=
  fun c => c.map (overlapSupportHom d F)

theorem overlapSupportComponentMap_mem (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (c : (overlapSupportGraph d F).ConnectedComponent) :
    overlapSupportComponentMap d F c ∈ supportComponents F := by
  classical
  induction c using ConnectedComponent.ind with
  | _ x =>
      rw [overlapSupportComponentMap, ConnectedComponent.map_mk,
        supportComponents, 𝒲               ]
      exact ⟨x.1, x.2, rfl⟩

theorem overlapSupportComponentMap_injective (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hdiag : ∀ e ∈ F, ¬e.IsDiag) :
    𝓢                  (overlapSupportComponentMap d F) := by
  classical
  intro c c' hcc'
  induction c, c' using ConnectedComponent.ind₂ with
  | _ x y =>
      simp only [overlapSupportComponentMap, ConnectedComponent.map_mk] at hcc'
      rw [ConnectedComponent.eq] at hcc' ⊢
      apply hcc'.elim
      intro p
      have hpall : ∀ z ∈ p.support, z ∈ edgeSupport F := by
        intro z hz
        by_cases hp : p.Nil
        · have hpSupp : p.support = [x.1] := Walk.nil_iff_support_eq.mp hp
          have hzEq : z = x.1 := by simpa [hpSupp] using hz
          simp [hzEq]
        · have hzSupp : z ∈ (graphOfEdges F).support :=
            mem_support_of_mem_walk_support p hp hz
          rw [← mem_ambientSetFinset,
            support_graphOfEdges_eq_edgeSupport hdiag] at hzSupp
          exact hzSupp
      have q := p.induce (edgeSupport F : Set (CubeVertex d)) hpall
      refine ⟨q.copy ?_ ?_⟩
      · apply Subtype.ext
        rfl
      · apply Subtype.ext
        rfl

noncomputable def mappedSupportComponents (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) :
    Finset (graphOfEdges F).ConnectedComponent := by
  classical
  exact (𝒦           :
    Finset (overlapSupportGraph d F).ConnectedComponent).image
      (overlapSupportComponentMap d F)

theorem image_overlapSupportComponentMap_eq_supportComponents (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) :
    mappedSupportComponents d F = supportComponents F := by
  classical
  rw [mappedSupportComponents]
  ext c
  simp only [𝒲               , 𝒴              , true_and]
  constructor
  · rintro ⟨c', rfl⟩
    exact overlapSupportComponentMap_mem d F c'
  · intro hc
    rw [supportComponents, 𝒲               ] at hc
    obtain ⟨v, hv, rfl⟩ := hc
    let x : edgeSupport F := ⟨v, hv⟩
    refine ⟨(overlapSupportGraph d F).connectedComponentMk x, ?_⟩
    simp only [overlapSupportComponentMap, ConnectedComponent.map_mk]
    rw [ConnectedComponent.eq]
    exact Reachable.refl v

theorem card_supportComponents_eq_overlapComponentCount (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hdiag : ∀ e ∈ F, ¬e.IsDiag) :
    (supportComponents F).card = overlapComponentCount d F := by
  classical
  rw [← image_overlapSupportComponentMap_eq_supportComponents]
  rw [mappedSupportComponents]
  rw [𝓮                              _
    (overlapSupportComponentMap_injective d F hdiag)]
  simp [overlapComponentCount, 𝒳                       ]

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

/-- The two-permutation overlap average reduces to a single relative
permutation, and then to the finite subgraph expansion. -/
theorem overlapAverage_eq_normalized_subgraph_sum (d : ℕ) (a : ℝ) :
    overlapAverage d (1 + a) =
      (∑ F ∈ (cubeGraph d).edgeFinset.powerset,
        a ^ F.card *
          (((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter
            fun σ ↦ F ⊆ cubePattern d σ).card : ℝ)) /
        𝒥            (Equiv.Perm (CubeVertex d)) := by
  classical
  let P := 𝒥            (Equiv.Perm (CubeVertex d))
  have hP : (P : ℝ) ≠ 0 := by positivity
  have hrow (σ : Equiv.Perm (CubeVertex d)) :
      (∑ τ : Equiv.Perm (CubeVertex d),
          (1 + a) ^ overlapCard d σ τ) =
        ∑ F ∈ (cubeGraph d).edgeFinset.powerset,
          a ^ F.card *
            (((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter
              fun τ ↦ F ⊆ cubePattern d τ).card : ℝ) := by
    rw [sum_overlap_pow_independent d σ]
    simpa using sum_overlap_pow_eq_subgraph_sum d 1 a
  rw [overlapAverage]
  simp_rw [hrow]
  simp only [𝓗               , 𝓃               , nsmul_eq_mul]
  field_simp

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem edgeSupport_union {V : Type*} [DecidableEq V]
    (F K : Finset (Sym2 V)) :
    edgeSupport (F ∪ K) = edgeSupport F ∪ edgeSupport K := by
  classical
  ext v
  simp only [edgeSupport, 𝒬                 , 𝓬               ]
  aesop

theorem edgeSupport_eq_core_union_isolated {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    edgeSupport F =
      edgeSupport (overlapCore F) ∪ edgeSupport (isolatedEdges F) := by
  rw [← edgeSupport_union, overlapCore_union_isolatedEdges]

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem edgeSupport_card_eq_core_add_twice_isolated
    {V : Type*} [Finite V] [DecidableEq V]
    (F : Finset (Sym2 V)) (hdiag : ∀ e ∈ F, ¬e.IsDiag) :
    (edgeSupport F).card = (edgeSupport (overlapCore F)).card +
      2 * (isolatedEdges F).card := by
  let := 𝓔                V
  rw [edgeSupport_eq_core_union_isolated,
    𝓰                             (edgeSupport_disjoint_core_isolated F),
    edgeSupport_isolatedEdges_card hdiag]

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable def certificateBlockSupport {d r k : ℕ}
    (z : CubeWalkCoverCertificate d r k)
    (i : Fin z.1.1.1.length) : Finset (CubeVertex d) := by
  classical
  exact (z.2 i).2.2.1.support.toFinset

def GoodCoreCertificate {d r k : ℕ}
    (z : CubeWalkCoverCertificate d r k) : Prop :=
  ∀ i : Fin z.1.1.1.length,
    (certificateBlockSupport z i).card = z.1.1.blocksFun i + 1 ∧
      3 ≤ (certificateBlockSupport z i).card

noncomputable def ambientInducedEdges (d : ℕ)
    (S : Finset (CubeVertex d)) : Finset (Sym2 (CubeVertex d)) := by
  classical
  exact (cubeGraph d).edgeFinset ∩ S.sym2

theorem ambientInducedEdges_eq_map (d : ℕ)
    (S : Finset (CubeVertex d)) :
    ambientInducedEdges d S =
      ((cubeGraph d).induce (S : Set (CubeVertex d))).edgeFinset.map
        (Function.Embedding.subtype
          (fun x ↦ x ∈ (S : Set (CubeVertex d)))).sym2Map := by
  classical
  aesop (add simp [ambientInducedEdges, 𝔙             , Sym2.exists,
    Sym2.forall, SimpleGraph.adj_comm, hammingDist_comm])

theorem card_ambientInducedEdges (d : ℕ)
    (S : Finset (CubeVertex d)) :
    (ambientInducedEdges d S).card =
      ((cubeGraph d).induce (S : Set (CubeVertex d))).edgeFinset.card := by
  classical
  rw [ambientInducedEdges_eq_map]
  apply 𝕫              

theorem mem_ambientInducedEdges_iff (d : ℕ)
    (S : Finset (CubeVertex d)) (e : Sym2 (CubeVertex d)) :
    e ∈ ambientInducedEdges d S ↔
      e ∈ (cubeGraph d).edgeFinset ∧ e.toFinset ⊆ S := by
  classical
  simp only [ambientInducedEdges, 𝕘               , 𝕖                  ]
  constructor
  · rintro ⟨he, hs⟩
    refine ⟨he, ?_⟩
    intro x hx
    exact hs x (by simpa [Sym2.mem_toFinset] using hx)
  · rintro ⟨he, hs⟩
    refine ⟨he, ?_⟩
    intro x hx
    exact hs (by simpa [Sym2.mem_toFinset] using hx)

noncomputable def certificateAllowedEdges {d r k : ℕ}
    (z : CubeWalkCoverCertificate d r k) :
    Finset (Sym2 (CubeVertex d)) := by
  classical
  exact 𝒦.biUnion           fun i : Fin z.1.1.1.length =>
    ambientInducedEdges d (certificateBlockSupport z i)

theorem two_mul_card_certificateAllowedEdges_le {d r k : ℕ}
    (z : CubeWalkCoverCertificate d r k) (hz : GoodCoreCertificate z) :
    2 * (certificateAllowedEdges z).card ≤ (d + 4) * (r - k) := by
  classical
  let c : Composition r := z.1.1
  have hlen : c.length = k := z.1.2
  have hblock (i : Fin c.length) :
      (certificateBlockSupport z i).card = c.blocksFun i + 1 ∧
        3 ≤ (certificateBlockSupport z i).card := hz i
  have hsumSub :
      (∑ i : Fin c.length, ((certificateBlockSupport z i).card - 2)) =
        r - k := by
    have hbi : ∀ i : Fin c.length, 1 ≤ c.blocksFun i := fun i =>
      c.one_le_blocksFun i
    calc
      (∑ i : Fin c.length, ((certificateBlockSupport z i).card - 2)) =
          ∑ i : Fin c.length, (c.blocksFun i - 1) := by
            apply 𝒢                rfl
            intro i hi
            rw [(hblock i).1]
            omega
      _ = (∑ i : Fin c.length, c.blocksFun i) -
          ∑ _i : Fin c.length, 1 := by
            simpa using 𝓘                      
              (𝒦           : Finset (Fin c.length))
              (f := c.blocksFun) (g := fun _ => 1)
              (fun i _ => hbi i)
      _ = r - k := by rw [c.sum_blocksFun]; simp [hlen]
  calc
    2 * (certificateAllowedEdges z).card ≤
        2 * ∑ i : Fin c.length,
          (ambientInducedEdges d (certificateBlockSupport z i)).card := by
      gcongr
      exact 𝕯                     
    _ = ∑ i : Fin c.length,
        2 * (ambientInducedEdges d (certificateBlockSupport z i)).card := by
      simp [𝒽             ]
    _ ≤ ∑ i : Fin c.length,
        (d + 4) * ((certificateBlockSupport z i).card - 2) := by
      apply 𝒩                
      intro i hi
      rw [card_ambientInducedEdges]
      exact two_mul_card_edges_induce_cube_le d _ (hblock i).2
    _ = (d + 4) * (r - k) := by
      rw [← 𝒽             , hsumSub]

theorem supportComponent_card_three_le_of_no_isolated
    {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Sym2 V)}
    (hdiag : ∀ e ∈ F, ¬e.IsDiag)
    (hno : ∀ e ∈ F, ¬IsIsolatedEdge F e)
    {c : (graphOfEdges F).ConnectedComponent}
    (hc : c ∈ supportComponents F) :
    3 ≤ (ambientSetFinset c.supp).card := by
  classical
  rw [supportComponents, 𝒲               ] at hc
  obtain ⟨v, hvSupport, rfl⟩ := hc
  simp only [edgeSupport, 𝒬                 ] at hvSupport
  obtain ⟨e, heF, hve⟩ := hvSupport
  have hediag := hdiag e heF
  have hnotIso := hno e heF
  unfold IsIsolatedEdge at hnotIso
  push Not at hnotIso
  obtain ⟨f, hfF, hfe, hndis⟩ := hnotIso heF
  have hfdiag := hdiag f hfF
  have hvcomp : v ∈ ((graphOfEdges F).connectedComponentMk v).supp :=
    ConnectedComponent.connectedComponentMk_mem
  have heSub := edge_toFinset_subset_component heF hediag hve hvcomp
  obtain ⟨x, hxe, hxf⟩ := 𝓹.mp                       hndis
  have hxcomp : x ∈ ((graphOfEdges F).connectedComponentMk v).supp := by
    exact mem_ambientSetFinset.mp (heSub hxe)
  have hfSub := edge_toFinset_subset_component hfF hfdiag hxf hxcomp
  have hunion : e.toFinset ∪ f.toFinset ⊆
      ambientSetFinset ((graphOfEdges F).connectedComponentMk v).supp :=
    𝔀                   heSub hfSub
  calc
    3 = (e.toFinset ∪ f.toFinset).card :=
      (card_union_sym2_toFinset_eq_three hediag hfdiag hfe.symm hndis).symm
    _ ≤ _ := 𝓐                   hunion

@[simp] theorem coe_ambientSetFinset {V : Type*} [Fintype V]
    (S : Set V) : (ambientSetFinset S : Set V) = S := by
  classical
  ext v
  simp [ambientSetFinset]

/-- A core overlap graph is encoded by a certificate whose individual walk
supports are exactly its nontrivial connected components. -/
theorem core_exists_good_certificate (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hF : F ⊆ (cubeGraph d).edgeFinset)
    (hcore : overlapCore F = F) :
    ∃ z : CubeWalkCoverCertificate d
        ((edgeSupport F).card - overlapComponentCount d F)
        (overlapComponentCount d F),
      GoodCoreCertificate z ∧ F ⊆ certificateAllowedEdges z := by
  classical
  let C := supportComponents F
  let L : List (graphOfEdges F).ConnectedComponent := C.toList
  let s := (edgeSupport F).card
  let k := overlapComponentCount d F
  have hdiag : ∀ e ∈ F, ¬e.IsDiag := fun e he =>
    (cubeGraph d).not_isDiag_of_mem_edgeSet (by
      simpa using SimpleGraph.mem_edgeFinset.mp (hF he))
  have hcardC : C.card = k := by
    exact card_supportComponents_eq_overlapComponentCount d F hdiag
  have hcard3 (c : (graphOfEdges F).ConnectedComponent) (hc : c ∈ C) :
      3 ≤ (ambientSetFinset c.supp).card := by
    apply supportComponent_card_three_le_of_no_isolated hdiag
    · intro e heF' heIso
      have heInIso : e ∈ isolatedEdges F :=
        𝒜.mpr                 ⟨heF', heIso⟩
      have heCore : e ∈ overlapCore F := by simpa [hcore] using heF'
      exact (𝒵.mp                heCore).2 heInIso
    · simpa [C] using hc
  have hsumSub :
      (∑ c ∈ C, ((ambientSetFinset c.supp).card - 1)) = s - k := by
    have hone : ∀ c ∈ C, 1 ≤ (ambientSetFinset c.supp).card := by
      intro c hc
      exact (hcard3 c hc).trans' (by omega)
    calc
      (∑ c ∈ C, ((ambientSetFinset c.supp).card - 1)) =
          (∑ c ∈ C, (ambientSetFinset c.supp).card) -
            ∑ _c ∈ C, 1 := by
              simpa using 𝓘                       C
                (f := fun c => (ambientSetFinset c.supp).card)
                (g := fun _ => 1) hone
      _ = s - k := by
        rw [show (∑ c ∈ C, (ambientSetFinset c.supp).card) = s by
          simpa [C, s] using sum_card_supportComponents hdiag]
        simp [hcardC]
  let blocks : List ℕ :=
    L.map fun c => (ambientSetFinset c.supp).card - 1
  have hblocksPos : ∀ {i}, i ∈ blocks → 0 < i := by
    intro i hi
    simp only [blocks, 𝓼           ] at hi
    obtain ⟨c, hcL, rfl⟩ := hi
    have hcC : c ∈ C := by simpa [L] using hcL
    have := hcard3 c hcC
    omega
  have hblocksSum : blocks.sum = s - k := by
    simpa [blocks, L] using hsumSub
  let comp : Composition (s - k) := ⟨blocks, hblocksPos, hblocksSum⟩
  have hlen : comp.length = k := by
    change blocks.length = k
    simp [blocks, L, hcardC]
  have hblocksLen : comp.length = L.length := by
    change blocks.length = L.length
    simp [blocks]
  have hget (i : Fin comp.length) :
      comp.blocksFun i =
        (ambientSetFinset (L.get (Fin.cast hblocksLen i)).supp).card - 1 := by
    simp [comp, Composition.blocksFun, blocks]
  have hLC (i : Fin comp.length) : L.get (Fin.cast hblocksLen i) ∈ C := by
    have hm := L.get_mem (Fin.cast hblocksLen i)
    have hm' : L.get (Fin.cast hblocksLen i) ∈ C.toList := by
      simpa only [L] using hm
    exact 𝕕.mp                 hm'
  choose w hw using fun i : Fin comp.length =>
    connectedCubeSet_exists_covering_walk d
      (ambientSetFinset (L.get (Fin.cast hblocksLen i)).supp)
      (by
        rw [coe_ambientSetFinset]
        exact supportComponent_connected_in_cube d hF
          (c := L.get (Fin.cast hblocksLen i)))
  let tuple : CubeWalkTuple d (s - k) comp := fun i =>
    ⟨(w i).1, (w i).2.1, ⟨(w i).2.2.1, by
      rw [hget i]
      exact (w i).2.2.2⟩⟩
  let cert : CubeWalkCoverCertificate d (s - k) k :=
    ⟨⟨comp, hlen⟩, tuple⟩
  have hcertBlock (i : Fin comp.length) :
      certificateBlockSupport cert i =
        ambientSetFinset (L.get (Fin.cast hblocksLen i)).supp := by
    change (w i).2.2.1.support.toFinset = _
    exact hw i
  have hgood : GoodCoreCertificate cert := by
    intro i
    have hi3 := hcard3 (L.get (Fin.cast hblocksLen i)) (hLC i)
    rw [hcertBlock i]
    constructor
    · change _ = comp.blocksFun i + 1
      rw [hget i]
      omega
    · exact hi3
  refine ⟨cert, hgood, ?_⟩
  intro e heF'
  let v : CubeVertex d := e.out.1
  have hve : v ∈ e.toFinset := by
    simpa [Sym2.mem_toFinset, v] using e.out_fst_mem
  have hvSupport : v ∈ edgeSupport F := by
    simp only [edgeSupport, 𝒬                 ]
    exact ⟨e, heF', hve⟩
  let c := (graphOfEdges F).connectedComponentMk v
  have hcC : c ∈ C := by
    rw [show C = supportComponents F by rfl, supportComponents,
      𝒲               ]
    exact ⟨v, hvSupport, rfl⟩
  have hcL : c ∈ L := by simpa [L] using hcC
  obtain ⟨j, hj⟩ := 𝖋               hcL
  let i : Fin comp.length := Fin.cast hblocksLen.symm j
  have hci : L.get (Fin.cast hblocksLen i) = c := by
    simpa [i] using hj
  have hvc : v ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
  have heSub : e.toFinset ⊆ ambientSetFinset c.supp :=
    edge_toFinset_subset_component heF' (hdiag e heF') hve hvc
  simp only [certificateAllowedEdges, 𝒬                 ,
    𝒴              , true_and]
  refine ⟨i, mem_ambientInducedEdges_iff d _ e |>.2 ⟨hF heF', ?_⟩⟩
  rw [hcertBlock i, hci]
  exact heSub

noncomputable def coreEdgeSets (d r k : ℕ) :
    Finset (Finset (Sym2 (CubeVertex d))) := by
  classical
  exact (cubeGraph d).edgeFinset.powerset.filter fun F =>
    overlapCore F = F ∧
      (edgeSupport F).card - overlapComponentCount d F = r ∧
      overlapComponentCount d F = k

theorem goodCertificate_exists_congr {d r k r' k' : ℕ}
    {F : Finset (Sym2 (CubeVertex d))}
    (hr : r = r') (hk : k = k')
    (h : ∃ z : CubeWalkCoverCertificate d r k,
      GoodCoreCertificate z ∧ F ⊆ certificateAllowedEdges z) :
    ∃ z : CubeWalkCoverCertificate d r' k',
      GoodCoreCertificate z ∧ F ⊆ certificateAllowedEdges z := by
  subst r'
  subst k'
  exact h

theorem coreCertificate_exists (d r k : ℕ)
    (F : coreEdgeSets d r k) :
    ∃ z : CubeWalkCoverCertificate d r k,
      GoodCoreCertificate z ∧ F.1 ⊆ certificateAllowedEdges z := by
  classical
  have hmem := 𝒜.mp                 F.2
  rcases hmem.2 with ⟨hcore, hr, hk⟩
  exact goodCertificate_exists_congr hr hk
    (core_exists_good_certificate d F.1
      (𝒱.mp                   hmem.1) hcore)

noncomputable def coreCertificateFor (d r k : ℕ)
    (F : coreEdgeSets d r k) : CubeWalkCoverCertificate d r k :=
  Classical.choose (coreCertificate_exists d r k F)

theorem coreCertificateFor_spec (d r k : ℕ)
    (F : coreEdgeSets d r k) :
    GoodCoreCertificate (coreCertificateFor d r k F) ∧
      F.1 ⊆ certificateAllowedEdges (coreCertificateFor d r k F) := by
  classical
  exact Classical.choose_spec (coreCertificate_exists d r k F)

noncomputable def coreCertificateFiber (d r k : ℕ)
    (z : CubeWalkCoverCertificate d r k) :
    Finset (coreEdgeSets d r k) := by
  classical
  exact (coreEdgeSets d r k).attach.filter fun F =>
    coreCertificateFor d r k F = z

noncomputable def coreCertificateFiberValues (d r k : ℕ)
    (z : CubeWalkCoverCertificate d r k) :
    Finset (Finset (Sym2 (CubeVertex d))) := by
  classical
  exact (coreCertificateFiber d r k z).map
      ⟨Subtype.val, Subtype.val_injective⟩

theorem coreCertificateFiberValues_subset (d r k : ℕ)
    (z : CubeWalkCoverCertificate d r k) :
    coreCertificateFiberValues d r k z ⊆
      (certificateAllowedEdges z).powerset := by
  classical
  intro F hF
  rw [coreCertificateFiberValues, 𝓓             ] at hF
  obtain ⟨F', hF', rfl⟩ := hF
  have hcode := (𝒜.mp                 hF').2
  rw [𝒱                  ]
  simpa [hcode] using (coreCertificateFor_spec d r k F').2

theorem sum_coreCertificateFiber_eq (d r k : ℕ) (a : ℝ)
    (z : CubeWalkCoverCertificate d r k) :
    (∑ F ∈ coreCertificateFiber d r k z, a ^ F.1.card) =
      ∑ F ∈ coreCertificateFiberValues d r k z, a ^ F.card := by
  classical
  rw [coreCertificateFiberValues]
  simp

theorem sum_coreCertificateFiber_le (d r k : ℕ) (a : ℝ) {cMax : ℝ}
    (ha : 0 ≤ a) (hc : 1 + a ≤ cMax)
    (z : CubeWalkCoverCertificate d r k) (hz : GoodCoreCertificate z) :
    (∑ F ∈ coreCertificateFiber d r k z, a ^ F.1.card) ≤
      cMax ^ (((d + 4) * (r - k)) / 2) := by
  classical
  rw [sum_coreCertificateFiber_eq]
  calc
    (∑ F ∈ coreCertificateFiberValues d r k z, a ^ F.card) ≤
        ∑ F ∈ (certificateAllowedEdges z).powerset, a ^ F.card := by
      apply 𝒻                                    
      · exact coreCertificateFiberValues_subset d r k z
      · intro F hF hnot
        positivity
    _ = (1 + a) ^ (certificateAllowedEdges z).card := by
      calc
        (∑ F ∈ (certificateAllowedEdges z).powerset, a ^ F.card) =
            ∏ _e ∈ certificateAllowedEdges z, (1 + a) := by
              rw [𝔁                  ]
              apply 𝒢                rfl
              intro F hF
              simp
        _ = _ := by simp
    _ ≤ cMax ^ (certificateAllowedEdges z).card := by
      exact pow_le_pow_left₀ (by positivity) hc _
    _ ≤ cMax ^ (((d + 4) * (r - k)) / 2) := by
      have hdens := two_mul_card_certificateAllowedEdges_le z hz
      apply pow_le_pow_right₀ (by linarith : 1 ≤ cMax)
      exact (𝔄                     (by omega : 0 < 2)).2 (by
        calc
          (certificateAllowedEdges z).card * 2 =
              2 * (certificateAllowedEdges z).card := 𝓽            _ _
          _ ≤ _ := hdens)

theorem sum_coreEdgeSets_weight_le (d r k : ℕ) (a q : ℝ) {cMax : ℝ}
    (ha : 0 ≤ a) (hc : 1 + a ≤ cMax) (hq : 0 ≤ q) :
    (∑ F ∈ coreEdgeSets d r k, a ^ F.card * q ^ r) ≤
      (2 ^ r * (2 ^ d) ^ k * d ^ (2 * r) : ℕ) *
        cMax ^ (((d + 4) * (r - k)) / 2) * q ^ r := by
  classical
  have hc0 : 0 ≤ cMax := by linarith
  have hfiber (z : CubeWalkCoverCertificate d r k) :
      (∑ F ∈ coreCertificateFiber d r k z, a ^ F.1.card) ≤
        cMax ^ (((d + 4) * (r - k)) / 2) := by
    by_cases hz : GoodCoreCertificate z
    · exact sum_coreCertificateFiber_le d r k a ha hc z hz
    · have hempty :
          coreCertificateFiber d r k z = ∅ := by
        ext F
        constructor
        · intro hF
          rw [coreCertificateFiber] at hF
          have hcode := (𝒜.mp                 hF).2
          exact (hz (hcode ▸ (coreCertificateFor_spec d r k F).1)).elim
        · simp
      rw [hempty, 𝕂               ]
      exact pow_nonneg hc0 _
  calc
    (∑ F ∈ coreEdgeSets d r k, a ^ F.card * q ^ r) =
        (∑ F ∈ coreEdgeSets d r k, a ^ F.card) * q ^ r := by
      rw [𝓙             ]
    _ = (∑ F ∈ (coreEdgeSets d r k).attach, a ^ F.1.card) * q ^ r := by
      exact congrArg (fun x : ℝ => x * q ^ r)
        (𝕊                 (coreEdgeSets d r k) (fun F => a ^ F.card)).symm
    _ = (∑ z : CubeWalkCoverCertificate d r k,
          ∑ F ∈ coreCertificateFiber d r k z,
            a ^ F.1.card) * q ^ r := by
      rw [show (∑ z : CubeWalkCoverCertificate d r k,
          ∑ F ∈ coreCertificateFiber d r k z, a ^ F.1.card) =
          ∑ F ∈ (coreEdgeSets d r k).attach, a ^ F.1.card by
        simpa only [coreCertificateFiber] using
          𝕀                    (coreEdgeSets d r k).attach
            (coreCertificateFor d r k) (fun F => a ^ F.1.card)]
    _ ≤ (𝒥            (CubeWalkCoverCertificate d r k) *
          cMax ^ (((d + 4) * (r - k)) / 2)) * q ^ r := by
      gcongr
      calc
        (∑ z : CubeWalkCoverCertificate d r k,
            ∑ F ∈ coreCertificateFiber d r k z,
              a ^ F.1.card) ≤
          ∑ _z : CubeWalkCoverCertificate d r k,
            cMax ^ (((d + 4) * (r - k)) / 2) := by
              exact 𝒩                 fun z _ => hfiber z
        _ = _ := by simp
    _ ≤ ((2 ^ r * (2 ^ d) ^ k * d ^ (2 * r) : ℕ) : ℝ) *
          cMax ^ (((d + 4) * (r - k)) / 2) * q ^ r := by
      gcongr
      exact_mod_cast card_cubeWalkCoverCertificate_le d r k
    _ = _ := by norm_num

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem overlapCore_idem {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) : overlapCore (overlapCore F) = overlapCore F := by
  classical
  have hiso : isolatedEdges (overlapCore F) = ∅ := by
    ext e
    rw [isolatedEdges]
    simp only [𝒜                ]
    constructor
    · rintro ⟨he, hiso⟩
      exact (overlapCore_hasNoIsolatedEdge F he hiso).elim
    · intro he
      simp at he
  rw [overlapCore, hiso, 𝕏                 ]

noncomputable def coreAllEdgeSets (d : ℕ) :
    Finset (Finset (Sym2 (CubeVertex d))) := by
  classical
  exact (cubeGraph d).edgeFinset.powerset.filter fun C => overlapCore C = C

theorem overlapCore_mem_coreAllEdgeSets (d : ℕ)
    {F : Finset (Sym2 (CubeVertex d))}
    (hF : F ⊆ (cubeGraph d).edgeFinset) :
    overlapCore F ∈ coreAllEdgeSets d := by
  classical
  rw [coreAllEdgeSets, 𝒜                ]
  exact ⟨𝒱.mpr                   (fun e he =>
    hF (𝒵.mp                he).1), overlapCore_idem F⟩

theorem isolatedEdges_subset_cube (d : ℕ)
    {F : Finset (Sym2 (CubeVertex d))}
    (hF : F ⊆ (cubeGraph d).edgeFinset) :
    isolatedEdges F ⊆ (cubeGraph d).edgeFinset :=
  (isolatedEdges_subset F).trans hF

theorem card_eq_core_add_isolated {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    F.card = (overlapCore F).card + (isolatedEdges F).card := by
  rw [← 𝓰                             (disjoint_overlapCore_isolatedEdges F),
    overlapCore_union_isolatedEdges]

noncomputable def overlapCoreFiber (d : ℕ)
    (C : Finset (Sym2 (CubeVertex d))) (t : ℕ) :
    Finset (Finset (Sym2 (CubeVertex d))) := by
  classical
  exact (cubeGraph d).edgeFinset.powerset.filter fun F =>
    overlapCore F = C ∧ (isolatedEdges F).card = t

theorem sum_powerset_by_core_isolated (d : ℕ)
    (f : Finset (Sym2 (CubeVertex d)) → ℝ) :
    (∑ F ∈ (cubeGraph d).edgeFinset.powerset, f F) =
      ∑ C ∈ coreAllEdgeSets d,
        ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
          ∑ F ∈ overlapCoreFiber d C t, f F := by
  classical
  let U := (cubeGraph d).edgeFinset.powerset
  let P := coreAllEdgeSets d ×ˢ 𝒞            (cubeEdgeCount d + 1)
  let g : Finset (Sym2 (CubeVertex d)) →
      Finset (Sym2 (CubeVertex d)) × ℕ := fun F =>
    (overlapCore F, (isolatedEdges F).card)
  have hmaps : ∀ F ∈ U, g F ∈ P := by
    intro F hF
    change g F ∈ coreAllEdgeSets d ×ˢ 𝒞            (cubeEdgeCount d + 1)
    rw [𝕗                 ]
    refine ⟨overlapCore_mem_coreAllEdgeSets d (𝒱.mp                   hF), ?_⟩
    rw [𝒯               , 𝔞              ]
    have hsub := isolatedEdges_subset_cube d (𝒱.mp                   hF)
    simpa [cubeEdgeCount, cube_card_edges] using 𝓐                   hsub
  have hfiber (C : Finset (Sym2 (CubeVertex d))) (t : ℕ) :
      U.filter (fun F => g F = (C, t)) = overlapCoreFiber d C t := by
    ext F
    simp [U, g, overlapCoreFiber]
  calc
    (∑ F ∈ (cubeGraph d).edgeFinset.powerset, f F) =
        ∑ F ∈ U, f F := by rfl
    _ = ∑ p ∈ P, ∑ F ∈ U.filter (fun F => g F = p), f F := by
      exact (𝓋                               hmaps f).symm
    _ = ∑ C ∈ coreAllEdgeSets d,
        ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
          ∑ F ∈ overlapCoreFiber d C t, f F := by
      change (∑ p ∈ coreAllEdgeSets d ×ˢ
        𝒞            (cubeEdgeCount d + 1),
          ∑ F ∈ U.filter (fun F => g F = p), f F) = _
      rw [𝔷                 ]
      apply 𝒢                rfl
      intro C hC
      apply 𝒢                rfl
      intro t ht
      rw [hfiber]

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem overlapAverage_eq_sum_normalized_fibers (d : ℕ) (a : ℝ) :
    overlapAverage d (1 + a) =
      ∑ F ∈ (cubeGraph d).edgeFinset.powerset,
        a ^ F.card *
          ((((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter
            fun σ ↦ F ⊆ cubePattern d σ).card : ℝ) /
            𝒥            (Equiv.Perm (CubeVertex d))) := by
  rw [overlapAverage_eq_normalized_subgraph_sum]
  calc
    (∑ F ∈ (cubeGraph d).edgeFinset.powerset,
        a ^ F.card *
          (((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter
            fun σ ↦ F ⊆ cubePattern d σ).card : ℝ)) /
        𝒥            (Equiv.Perm (CubeVertex d)) =
      ∑ F ∈ (cubeGraph d).edgeFinset.powerset,
        (a ^ F.card *
          (((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter
            fun σ ↦ F ⊆ cubePattern d σ).card : ℝ)) /
          𝒥            (Equiv.Perm (CubeVertex d)) := by
            rw [𝕃             ]
    _ = _ := by
      apply 𝒢                rfl
      intro F hF
      ring

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable def coreWeight (d : ℕ) (a : ℝ)
    (C : Finset (Sym2 (CubeVertex d))) : ℝ :=
  a ^ C.card *
    (((2 ^ d : ℕ) : ℝ) ^ overlapComponentCount d C *
      (d : ℝ) ^ ((edgeSupport C).card - overlapComponentCount d C) /
      (((2 ^ d).descFactorial (edgeSupport C).card) : ℕ))

theorem coreWeight_le_rank_weight (d : ℕ) (a : ℝ)
    (ha : 0 ≤ a) {C : Finset (Sym2 (CubeVertex d))}
    (hC : C ∈ coreAllEdgeSets d) :
    coreWeight d a C ≤
      a ^ C.card *
        ((((81 : ℝ) * d) / (2 ^ d : ℕ)) ^
          ((edgeSupport C).card - overlapComponentCount d C)) := by
  classical
  have hmem := 𝒜.mp                 hC
  have hsub := 𝒱.mp                   hmem.1
  let n := 2 ^ d
  let s := (edgeSupport C).card
  let k := overlapComponentCount d C
  let r := s - k
  have hn : 0 < n := by positivity
  have hs : s ≤ n := by
    dsimp [s, n]
    rw [← card_cubeVertex]
    exact 𝓏                   _
  have h2k := two_mul_overlapComponentCount_le_support_card d C hsub
  have hk : k ≤ s := by omega
  have hs2 : s ≤ 2 * r := by omega
  have hratio := rooted_factorial_ratio_le hn hs hk hs2
  have hfac : ((n - s).factorial : ℝ) *
      (n.descFactorial s : ℕ) = (n.factorial : ℕ) := by
    exact_mod_cast 𝒹                               hs
  have hratio' :
      (n : ℝ) ^ k / (n.descFactorial s : ℕ) ≤
        ((81 : ℝ) / n) ^ r := by
    calc
      (n : ℝ) ^ k / (n.descFactorial s : ℕ) =
          (n : ℝ) ^ k * ((n - s).factorial : ℕ) /
            (n.factorial : ℕ) := by
              rw [← hfac]
              field_simp
      _ ≤ _ := hratio
  unfold coreWeight
  dsimp [n, s, k, r] at hratio' ⊢
  calc
    a ^ C.card *
        (((2 ^ d : ℕ) : ℝ) ^ overlapComponentCount d C *
          (d : ℝ) ^ ((edgeSupport C).card - overlapComponentCount d C) /
          ((2 ^ d).descFactorial (edgeSupport C).card : ℕ)) =
      a ^ C.card * (d : ℝ) ^
          ((edgeSupport C).card - overlapComponentCount d C) *
        (((2 ^ d : ℕ) : ℝ) ^ overlapComponentCount d C /
          ((2 ^ d).descFactorial (edgeSupport C).card : ℕ)) := by ring
    _ ≤ a ^ C.card * (d : ℝ) ^
          ((edgeSupport C).card - overlapComponentCount d C) *
        (((81 : ℝ) / (2 ^ d : ℕ)) ^
          ((edgeSupport C).card - overlapComponentCount d C)) := by
      gcongr
    _ = a ^ C.card *
        ((d : ℝ) * ((81 : ℝ) / (2 ^ d : ℕ))) ^
          ((edgeSupport C).card - overlapComponentCount d C) := by
      rw [mul_pow]
      ring
    _ = _ := by congr 2; ring

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable def coreCopyOfPermutation (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (_hF : F ⊆ (cubeGraph d).edgeFinset)
    (a : { σ : Equiv.Perm (CubeVertex d) // F ⊆ cubePattern d σ⁻¹ }) :
    SimpleGraph.Copy (overlapSupportGraph d (overlapCore F)) (cubeGraph d) :=
  permutationCopyOfSubset d (overlapCore F) a.1 (fun _e he =>
    a.2 (𝒵.mp                he).1)

noncomputable def unusedCoreVertices (d : ℕ)
    {F : Finset (Sym2 (CubeVertex d))}
    (f : SimpleGraph.Copy (overlapSupportGraph d (overlapCore F))
      (cubeGraph d)) : Finset (CubeVertex d) := by
  classical
  exact 𝒦           \ 𝒦.image           f

theorem card_unusedCoreVertices (d : ℕ)
    {F : Finset (Sym2 (CubeVertex d))}
    (f : SimpleGraph.Copy (overlapSupportGraph d (overlapCore F))
      (cubeGraph d)) :
    (unusedCoreVertices d f).card =
      2 ^ d - (edgeSupport (overlapCore F)).card := by
  classical
  have himage :
      (𝒦.image           (fun x : edgeSupport (overlapCore F) => f x)).card =
        (edgeSupport (overlapCore F)).card := by
    calc
      (𝒦.image           (fun x : edgeSupport (overlapCore F) => f x)).card =
          (𝒦           : Finset (edgeSupport (overlapCore F))).card := by
            apply 𝓻.mpr                    
            intro x hx y hy hxy
            exact f.injective hxy
      _ = (edgeSupport (overlapCore F)).card := by simp
  rw [unusedCoreVertices, 𝔒                ]
  · simp only [𝕞                ]
    rw [𝓃               , card_cubeVertex, himage]

abbrev CoreIsolatedCode (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) :=
  Σ f : SimpleGraph.Copy (overlapSupportGraph d (overlapCore F))
      (cubeGraph d),
    ∀ _e : isolatedEdges F, (unusedCoreVertices d f) × Fin d

theorem isolatedEndpointAdj (d : ℕ)
    {F : Finset (Sym2 (CubeVertex d))}
    (hF : F ⊆ (cubeGraph d).edgeFinset)
    (a : { σ : Equiv.Perm (CubeVertex d) // F ⊆ cubePattern d σ⁻¹ })
    (e : isolatedEdges F) :
    (cubeGraph d).Adj (a.1 e.1.out.1) (a.1 e.1.out.2) := by
  let x : edgeSupport F := ⟨e.1.out.1, by
    simp only [edgeSupport, 𝒬                 ]
    exact ⟨e.1, isolatedEdges_subset F e.2, by
      simpa [Sym2.mem_toFinset] using e.1.out_fst_mem⟩⟩
  let y : edgeSupport F := ⟨e.1.out.2, by
    simp only [edgeSupport, 𝒬                 ]
    exact ⟨e.1, isolatedEdges_subset F e.2, by
      simpa [Sym2.mem_toFinset] using e.1.out_snd_mem⟩⟩
  have hdiag : ¬e.1.IsDiag :=
    (cubeGraph d).not_isDiag_of_mem_edgeSet (by
      simpa using SimpleGraph.mem_edgeFinset.mp
        (hF (isolatedEdges_subset F e.2)))
  have hxy : (overlapSupportGraph d F).Adj x y := by
    rw [overlapSupportGraph, SimpleGraph.induce_adj]
    rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj]
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := e.1.out_eq
    change s(e.1.out.1, e.1.out.2) ∈ F ∧ e.1.out.1 ≠ e.1.out.2
    rw [hout]
    refine ⟨isolatedEdges_subset F e.2, ?_⟩
    intro heq
    apply hdiag
    rw [← hout]
    simp [heq]
  exact (permutationCopyOfSubset d F a.1 a.2).toHom.map_rel hxy

theorem isolatedEndpoint_unused (d : ℕ)
    {F : Finset (Sym2 (CubeVertex d))}
    (hF : F ⊆ (cubeGraph d).edgeFinset)
    (a : { σ : Equiv.Perm (CubeVertex d) // F ⊆ cubePattern d σ⁻¹ })
    (e : isolatedEdges F) :
    a.1 e.1.out.1 ∈ unusedCoreVertices d (coreCopyOfPermutation d F hF a) := by
  classical
  rw [unusedCoreVertices, 𝒵               ]
  refine ⟨𝒴               _, ?_⟩
  rw [𝒲               ]
  rintro ⟨x, hx, hxe⟩
  have hsource : e.1.out.1 = x.1 := a.1.injective hxe.symm
  have heIsoSupport : e.1.out.1 ∈ edgeSupport (isolatedEdges F) := by
    simp only [edgeSupport, 𝒬                 ]
    exact ⟨e.1, e.2, by simpa [Sym2.mem_toFinset] using e.1.out_fst_mem⟩
  have hxCore : x.1 ∈ edgeSupport (overlapCore F) := x.2
  exact 𝒸.mp                    (edgeSupport_disjoint_core_isolated F)
    hxCore (hsource ▸ heIsoSupport)

noncomputable def coreIsolatedCode (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hF : F ⊆ (cubeGraph d).edgeFinset)
    (a : { σ : Equiv.Perm (CubeVertex d) // F ⊆ cubePattern d σ⁻¹ }) :
    CoreIsolatedCode d F := by
  let f := coreCopyOfPermutation d F hF a
  refine ⟨f, fun e => ⟨⟨a.1 e.1.out.1, ?_⟩,
    cubeStepCoordinate d (isolatedEndpointAdj d hF a e)⟩⟩
  exact isolatedEndpoint_unused d hF a e

noncomputable def coreIsolatedCodeEndpoint {d : ℕ}
    {F : Finset (Sym2 (CubeVertex d))}
    (z : CoreIsolatedCode d F) (e : isolatedEdges F) : CubeVertex d :=
  (z.2 e).1.1

noncomputable def coreIsolatedCodeCoordinate {d : ℕ}
    {F : Finset (Sym2 (CubeVertex d))}
    (z : CoreIsolatedCode d F) (e : isolatedEdges F) : Fin d :=
  (z.2 e).2

theorem coreIsolatedCode_eq_on_edgeSupport (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hF : F ⊆ (cubeGraph d).edgeFinset)
    (a b : { σ : Equiv.Perm (CubeVertex d) // F ⊆ cubePattern d σ⁻¹ })
    (hab : coreIsolatedCode d F hF a = coreIsolatedCode d F hF b) :
    ∀ x ∈ edgeSupport F, a.1 x = b.1 x := by
  classical
  have hcopy : coreCopyOfPermutation d F hF a =
      coreCopyOfPermutation d F hF b := congrArg Sigma.fst hab
  intro x hx
  rw [edgeSupport_eq_core_union_isolated] at hx
  rcases 𝓬.mp                hx with hxCore | hxIso
  · let xC : edgeSupport (overlapCore F) := ⟨x, hxCore⟩
    have hxval := congrArg (fun f : SimpleGraph.Copy
        (overlapSupportGraph d (overlapCore F)) (cubeGraph d) => f xC) hcopy
    exact hxval
  · simp only [edgeSupport, 𝒬                 ] at hxIso
    obtain ⟨e, heIso, hxe⟩ := hxIso
    let eI : isolatedEdges F := ⟨e, heIso⟩
    have hfirst : a.1 e.out.1 = b.1 e.out.1 := by
      exact congrArg (fun z => coreIsolatedCodeEndpoint z eI) hab
    have hcoord :
        cubeStepCoordinate d (isolatedEndpointAdj d hF a eI) =
          cubeStepCoordinate d (isolatedEndpointAdj d hF b eI) := by
      exact congrArg (fun z => coreIsolatedCodeCoordinate z eI) hab
    have hsecond : a.1 e.out.2 = b.1 e.out.2 :=
      cube_adj_second_eq_of_first_eq_coordinate_eq d
        (isolatedEndpointAdj d hF a eI)
        (isolatedEndpointAdj d hF b eI) hfirst hcoord
    have hout : s(e.out.1, e.out.2) = e := e.out_eq
    have hxout : x = e.out.1 ∨ x = e.out.2 := by
      rw [← hout, Sym2.toFinset_mk_eq] at hxe
      simpa [eq_comm] using hxe
    by_cases hx : x = e.out.1
    · simpa [hx] using hfirst
    · have hx2 : x = e.out.2 := hxout.resolve_left hx
      simpa [hx2] using hsecond

theorem natCard_CoreIsolatedCode_le (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d))) :
    𝓈        (CoreIsolatedCode d F) ≤
      (2 ^ d) ^ overlapComponentCount d (overlapCore F) *
        d ^ ((edgeSupport (overlapCore F)).card -
          overlapComponentCount d (overlapCore F)) *
        ((2 ^ d - (edgeSupport (overlapCore F)).card) * d) ^
          (isolatedEdges F).card := by
  classical
  let : Fintype (CoreIsolatedCode d F) := by
    unfold CoreIsolatedCode
    exact Sigma.instFintype
  rw [𝒳                       ]
  change 𝒥            (Σ f : SimpleGraph.Copy
      (overlapSupportGraph d (overlapCore F)) (cubeGraph d),
      ∀ _e : isolatedEdges F, (unusedCoreVertices d f) × Fin d) ≤ _
  rw [𝓒                 ]
  have hterm (f : SimpleGraph.Copy
      (overlapSupportGraph d (overlapCore F)) (cubeGraph d)) :
      𝒥            (∀ _e : isolatedEdges F,
        (unusedCoreVertices d f) × Fin d) =
        ((2 ^ d - (edgeSupport (overlapCore F)).card) * d) ^
          (isolatedEdges F).card := by
    rw [𝓯              ]
    simp_rw [𝔅                , 𝓖               ,
      card_unusedCoreVertices, 𝓪               ]
    simp
  simp_rw [hterm]
  rw [𝓗               , 𝓃               , nsmul_eq_mul]
  have hcopy := natCard_copy_le_cube_tree_bound
    (overlapSupportGraph d (overlapCore F)) d
  rw [𝒳                       ] at hcopy
  exact Nat.mul_le_mul_right _ (by
    simpa [overlapSupportGraph, overlapComponentCount, card_cubeVertex]
      using hcopy)

/-- Sharpened permutation fiber: after the core copy is fixed, the first
endpoint of every isolated edge must lie among the unused target vertices. -/
theorem card_perms_containing_edge_set_le_core_isolated (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hF : F ⊆ (cubeGraph d).edgeFinset) :
    ((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ =>
        F ⊆ cubePattern d σ).card ≤
      (2 ^ d) ^ overlapComponentCount d (overlapCore F) *
        d ^ ((edgeSupport (overlapCore F)).card -
          overlapComponentCount d (overlapCore F)) *
        ((2 ^ d - (edgeSupport (overlapCore F)).card) * d) ^
          (isolatedEdges F).card *
        𝓅             (2 ^ d - ((edgeSupport (overlapCore F)).card +
          2 * (isolatedEdges F).card)) := by
  classical
  let A : Finset (Equiv.Perm (CubeVertex d)) :=
    (𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ =>
      F ⊆ cubePattern d σ⁻¹
  let toEvent (a : A) :
      { σ : Equiv.Perm (CubeVertex d) // F ⊆ cubePattern d σ⁻¹ } :=
    ⟨a.1, (𝒜.mp                 a.2).2⟩
  let φ : A → CoreIsolatedCode d F := fun a =>
    coreIsolatedCode d F hF (toEvent a)
  let : Fintype (CoreIsolatedCode d F) := by
    unfold CoreIsolatedCode
    exact Sigma.instFintype
  have hfiber (z : CoreIsolatedCode d F) :
      (A.attach.filter fun a => φ a = z).card ≤
        𝓅             (2 ^ d - (edgeSupport F).card) := by
    by_cases hne : (A.attach.filter fun a => φ a = z).Nonempty
    · let a := Classical.choose hne
      have ha : a ∈ A.attach.filter fun b => φ b = z :=
        Classical.choose_spec hne
      let E : Finset (Equiv.Perm (CubeVertex d)) :=
        (𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ =>
          ∀ x ∈ edgeSupport F, σ x = a.1 x
      have hsub : (A.attach.filter fun b => φ b = z).card ≤ E.card := by
        apply 𝓎                            (fun b => b.1)
        · intro b hb
          change b.1 ∈ E
          rw [show E =
            (𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ =>
              ∀ x ∈ edgeSupport F, σ x = a.1 x by rfl,
            𝒜                ]
          refine ⟨𝒴               _, ?_⟩
          intro x hx
          have hbcode := (𝒜.mp                 hb).2
          have hacode := (𝒜.mp                 ha).2
          have hcodes : coreIsolatedCode d F hF (toEvent b) =
              coreIsolatedCode d F hF (toEvent a) := hbcode.trans hacode.symm
          exact coreIsolatedCode_eq_on_edgeSupport d F hF
            (toEvent b) (toEvent a) hcodes x hx
        · intro b hb c hc hbc
          exact Subtype.ext hbc
      exact hsub.trans_eq (by
        rw [show E =
            ((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ =>
              ∀ x ∈ edgeSupport F, σ x = a.1 x) by rfl]
        simpa [card_cubeVertex] using
          card_perms_agreeing_on_finset (edgeSupport F) a.1)
    · rw [𝕔.mp                                hne]
      simp
  have hA : A.card ≤ 𝓈        (CoreIsolatedCode d F) *
      𝓅             (2 ^ d - (edgeSupport F).card) := by
    calc
      A.card = A.attach.card := 𝕰.symm                 
      _ = ∑ z : CoreIsolatedCode d F,
          (A.attach.filter fun a => φ a = z).card := by
            exact 𝕭                                
              (s := A.attach)
              (t := (𝒦           : Finset (CoreIsolatedCode d F)))
              (f := φ) (fun a ha => 𝒴               (φ a))
      _ ≤ ∑ _z : CoreIsolatedCode d F,
          𝓅             (2 ^ d - (edgeSupport F).card) := by
            exact 𝒩                 fun z _ => hfiber z
      _ = 𝓈        (CoreIsolatedCode d F) *
          𝓅             (2 ^ d - (edgeSupport F).card) := by
            simp [𝒳                       ]
  have hcode := natCard_CoreIsolatedCode_le d F
  have hdiag : ∀ e ∈ F, ¬e.IsDiag := fun e he =>
    (cubeGraph d).not_isDiag_of_mem_edgeSet (by
      simpa using SimpleGraph.mem_edgeFinset.mp (hF he))
  have hsupp := edgeSupport_card_eq_core_add_twice_isolated F hdiag
  rw [card_perms_subset_cubePattern_eq_inverse d F]
  change A.card ≤ _
  calc
    A.card ≤ 𝓈        (CoreIsolatedCode d F) *
        𝓅             (2 ^ d - (edgeSupport F).card) := hA
    _ ≤ ((2 ^ d) ^ overlapComponentCount d (overlapCore F) *
          d ^ ((edgeSupport (overlapCore F)).card -
            overlapComponentCount d (overlapCore F)) *
          ((2 ^ d - (edgeSupport (overlapCore F)).card) * d) ^
            (isolatedEdges F).card) *
        𝓅             (2 ^ d - (edgeSupport F).card) := by gcongr
    _ = _ := by rw [hsupp]

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable def availableCoreEdges (d : ℕ)
    (C : Finset (Sym2 (CubeVertex d))) :
    Finset (Sym2 (CubeVertex d)) :=
  ambientInducedEdges d (𝒦           \ edgeSupport C)

theorem two_mul_card_availableCoreEdges_le (d : ℕ)
    (C : Finset (Sym2 (CubeVertex d))) :
    2 * (availableCoreEdges d C).card ≤
      d * (2 ^ d - (edgeSupport C).card) := by
  classical
  let S : Finset (CubeVertex d) := 𝒦           \ edgeSupport C
  let H := (cubeGraph d).induce (S : Set (CubeVertex d))
  have hcardS : S.card = 2 ^ d - (edgeSupport C).card := by
    change (𝒦           \ edgeSupport C).card = _
    rw [𝔒                ]
    simp
  have hdeg : 2 * H.edgeFinset.card ≤ d * S.card := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    calc
      (∑ v : S, H.degree v) ≤ ∑ _v : S, d := by
        exact 𝒩                 fun v _ => cube_induce_degree_le d S v
      _ = d * S.card := by simp [mul_comm]
  simpa [availableCoreEdges, S, H, card_ambientInducedEdges, hcardS] using hdeg

theorem isolatedEdges_subset_availableCoreEdges (d : ℕ)
    {F : Finset (Sym2 (CubeVertex d))}
    (hF : F ⊆ (cubeGraph d).edgeFinset) :
    isolatedEdges F ⊆ availableCoreEdges d (overlapCore F) := by
  classical
  intro e heIso
  rw [availableCoreEdges, mem_ambientInducedEdges_iff]
  refine ⟨hF (isolatedEdges_subset F heIso), ?_⟩
  intro x hxe
  rw [𝒵               ]
  refine ⟨𝒴               _, ?_⟩
  intro hxCore
  have hxIso : x ∈ edgeSupport (isolatedEdges F) := by
    simp only [edgeSupport, 𝒬                 ]
    exact ⟨e, heIso, hxe⟩
  exact 𝒸.mp                    (edgeSupport_disjoint_core_isolated F)
    hxCore hxIso

theorem card_overlapCoreFiber_le_available_choose (d : ℕ)
    (C : Finset (Sym2 (CubeVertex d))) (t : ℕ) :
    (overlapCoreFiber d C t).card ≤
      𝒪          (availableCoreEdges d C).card t := by
  classical
  let T := (availableCoreEdges d C).powersetCard t
  have hcardT : T.card = 𝒪          (availableCoreEdges d C).card t := by
    simp [T]
  rw [← hcardT]
  apply 𝓎                            isolatedEdges
  · intro F hFmem
    have hmem := 𝒜.mp                 hFmem
    change isolatedEdges F ∈ (availableCoreEdges d C).powersetCard t
    rw [𝒶                      ]
    refine ⟨?_, hmem.2.2⟩
    simpa [hmem.2.1] using isolatedEdges_subset_availableCoreEdges d
      (𝒱.mp                   hmem.1)
  · intro F hFmem K hKmem heq
    have hFC := (𝒜.mp                 hFmem).2.1
    have hKC := (𝒜.mp                 hKmem).2.1
    calc
      F = overlapCore F ∪ isolatedEdges F :=
        (overlapCore_union_isolatedEdges F).symm
      _ = overlapCore K ∪ isolatedEdges K := by rw [hFC, hKC, heq]
      _ = K := overlapCore_union_isolatedEdges K

noncomputable def sharpCoreIsolatedUpperTerm (d : ℕ) (a : ℝ)
    (C : Finset (Sym2 (CubeVertex d))) (t : ℕ) : ℝ :=
  a ^ (C.card + t) *
    (((2 ^ d : ℕ) : ℝ) ^ overlapComponentCount d C *
      (d : ℝ) ^ ((edgeSupport C).card - overlapComponentCount d C) *
      (((2 ^ d - (edgeSupport C).card) * d : ℕ) : ℝ) ^ t /
      (((2 ^ d).descFactorial ((edgeSupport C).card + 2 * t)) : ℕ))

theorem normalized_permutation_fiber_le_core_isolated_sharp (d : ℕ)
    (F : Finset (Sym2 (CubeVertex d)))
    (hF : F ⊆ (cubeGraph d).edgeFinset) :
    (((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ ↦
        F ⊆ cubePattern d σ).card : ℝ) /
        𝒥            (Equiv.Perm (CubeVertex d)) ≤
      (((2 ^ d : ℕ) : ℝ) ^ overlapComponentCount d (overlapCore F) *
        (d : ℝ) ^ ((edgeSupport (overlapCore F)).card -
          overlapComponentCount d (overlapCore F)) *
        (((2 ^ d - (edgeSupport (overlapCore F)).card) * d : ℕ) : ℝ) ^
          (isolatedEdges F).card /
        (((2 ^ d).descFactorial ((edgeSupport (overlapCore F)).card +
          2 * (isolatedEdges F).card)) : ℕ)) := by
  classical
  let n := 2 ^ d
  let s := (edgeSupport (overlapCore F)).card +
    2 * (isolatedEdges F).card
  have hdiag : ∀ e ∈ F, ¬e.IsDiag := fun e he =>
    (cubeGraph d).not_isDiag_of_mem_edgeSet (by
      simpa using SimpleGraph.mem_edgeFinset.mp (hF he))
  have hsEq : (edgeSupport F).card = s :=
    edgeSupport_card_eq_core_add_twice_isolated F hdiag
  have hsN : s ≤ n := by
    rw [← hsEq]
    dsimp [n]
    rw [← card_cubeVertex]
    exact 𝓏                   _
  have hcount := card_perms_containing_edge_set_le_core_isolated d F hF
  have hperm : 𝒥            (Equiv.Perm (CubeVertex d)) = n.factorial := by
    rw [𝔇                , card_cubeVertex]
  have hfac : (n.factorial : ℝ) =
      ((n - s).factorial : ℝ) * (n.descFactorial s : ℝ) := by
    norm_cast
    exact (𝒹                               hsN).symm
  rw [hperm, hfac]
  calc
    (((((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter fun σ ↦
          F ⊆ cubePattern d σ).card : ℕ) : ℝ) /
        (((n - s).factorial : ℝ) * (n.descFactorial s : ℝ))) ≤
      (((((2 ^ d) ^ overlapComponentCount d (overlapCore F) *
          d ^ ((edgeSupport (overlapCore F)).card -
            overlapComponentCount d (overlapCore F)) *
          ((2 ^ d - (edgeSupport (overlapCore F)).card) * d) ^
            (isolatedEdges F).card) * 𝓅             (n - s) : ℕ) : ℝ) /
        (((n - s).factorial : ℝ) * (n.descFactorial s : ℝ))) := by
          gcongr
    _ = _ := by
      dsimp [n, s]
      push_cast
      field_simp

theorem overlapAverage_le_sum_core_isolated_sharp (d : ℕ) (a : ℝ)
    (ha : 0 ≤ a) :
    overlapAverage d (1 + a) ≤
      ∑ C ∈ coreAllEdgeSets d,
        ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
          (𝒪          (availableCoreEdges d C).card t : ℝ) *
            sharpCoreIsolatedUpperTerm d a C t := by
  classical
  rw [overlapAverage_eq_sum_normalized_fibers]
  calc
    (∑ F ∈ (cubeGraph d).edgeFinset.powerset,
        a ^ F.card *
          ((((𝒦           : Finset (Equiv.Perm (CubeVertex d))).filter
            fun σ ↦ F ⊆ cubePattern d σ).card : ℝ) /
            𝒥            (Equiv.Perm (CubeVertex d)))) ≤
      ∑ F ∈ (cubeGraph d).edgeFinset.powerset,
        sharpCoreIsolatedUpperTerm d a (overlapCore F)
          (isolatedEdges F).card := by
      apply 𝒩                
      intro F hFmem
      have hsub := 𝒱.mp                   hFmem
      have hfiber := normalized_permutation_fiber_le_core_isolated_sharp d F hsub
      rw [sharpCoreIsolatedUpperTerm, ← card_eq_core_add_isolated F]
      exact mul_le_mul_of_nonneg_left hfiber (pow_nonneg ha _)
    _ = ∑ C ∈ coreAllEdgeSets d,
        ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
          ∑ F ∈ overlapCoreFiber d C t,
            sharpCoreIsolatedUpperTerm d a (overlapCore F)
              (isolatedEdges F).card :=
      sum_powerset_by_core_isolated d _
    _ = ∑ C ∈ coreAllEdgeSets d,
        ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
          (overlapCoreFiber d C t).card *
            sharpCoreIsolatedUpperTerm d a C t := by
      apply 𝒢                rfl
      intro C hC
      apply 𝒢                rfl
      intro t ht
      calc
        (∑ F ∈ overlapCoreFiber d C t,
            sharpCoreIsolatedUpperTerm d a (overlapCore F)
              (isolatedEdges F).card) =
            ∑ _F ∈ overlapCoreFiber d C t,
              sharpCoreIsolatedUpperTerm d a C t := by
                apply 𝒢                rfl
                intro F hFmem
                have hmem := (𝒜.mp                 hFmem).2
                rw [hmem.1, hmem.2]
        _ = _ := by simp
    _ ≤ ∑ C ∈ coreAllEdgeSets d,
        ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
          (𝒪          (availableCoreEdges d C).card t : ℝ) *
            sharpCoreIsolatedUpperTerm d a C t := by
      apply 𝒩                
      intro C hC
      apply 𝒩                
      intro t ht
      have hcard := card_overlapCoreFiber_le_available_choose d C t
      have hterm : 0 ≤ sharpCoreIsolatedUpperTerm d a C t := by
        unfold sharpCoreIsolatedUpperTerm
        positivity
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hterm

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable def sharpIsolatedWeight (d : ℕ) (a : ℝ)
    (C : Finset (Sym2 (CubeVertex d))) (t : ℕ) : ℝ :=
  (𝒪          (availableCoreEdges d C).card t : ℝ) * a ^ t *
    (((((2 ^ d - (edgeSupport C).card) * d : ℕ) : ℝ) ^ t) /
      (((2 ^ d - (edgeSupport C).card).descFactorial (2 * t)) : ℕ))

theorem choose_mul_sharpCoreIsolatedUpperTerm_eq (d : ℕ) (a : ℝ)
    (C : Finset (Sym2 (CubeVertex d))) (t : ℕ) :
    (𝒪          (availableCoreEdges d C).card t : ℝ) *
        sharpCoreIsolatedUpperTerm d a C t =
      coreWeight d a C * sharpIsolatedWeight d a C t := by
  let n := 2 ^ d
  let s := (edgeSupport C).card
  have hdescNat := Nat.descFactorial_mul_descFactorial
    (n := n) (k := s) (m := s + 2 * t) (by omega : s ≤ s + 2 * t)
  have hdesc :
      (((n - s).descFactorial (2 * t) : ℕ) : ℝ) *
          (n.descFactorial s : ℕ) =
        (n.descFactorial (s + 2 * t) : ℕ) := by
    exact_mod_cast (by simpa using hdescNat)
  unfold sharpCoreIsolatedUpperTerm coreWeight sharpIsolatedWeight
  dsimp [n, s] at hdesc ⊢
  push_cast
  simp only [div_eq_mul_inv]
  rw [← hdesc, mul_inv]
  ring

theorem choose_cast_le_pow_div_factorial (N t : ℕ) :
    (𝒪          N t : ℝ) ≤ (N : ℝ) ^ t / (t.factorial : ℕ) := by
  have hdesc := Nat.descFactorial_le_pow N t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hdescR : ((t.factorial : ℕ) : ℝ) * 𝒪          N t ≤
      (N : ℝ) ^ t := by exact_mod_cast hdesc
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (t.factorial : ℕ))]
  simpa [mul_comm] using hdescR

theorem sharpIsolatedWeight_le_universal (d : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (C : Finset (Sym2 (CubeVertex d))) (t : ℕ) :
    sharpIsolatedWeight d a C t ≤
      (((81 : ℝ) * a * d ^ 2 / 2) ^ t) / (t.factorial : ℕ) := by
  classical
  let v := 2 ^ d - (edgeSupport C).card
  let E := (availableCoreEdges d C).card
  have h2E : 2 * E ≤ d * v := two_mul_card_availableCoreEdges_le d C
  have hER : (E : ℝ) ≤ (d : ℝ) * v / 2 := by
    have h2ER : (2 : ℝ) * E ≤ (d : ℝ) * v := by exact_mod_cast h2E
    linarith
  have hchoose := choose_cast_le_pow_div_factorial E t
  by_cases ht0 : t = 0
  · subst t
    simp [sharpIsolatedWeight]
  by_cases ht : 2 * t ≤ v
  · have hvpos : 0 < v := by omega
    have hdesc := pow_le_nine_pow_mul_descFactorial hvpos ht
    have hdescPos : (0 : ℝ) < (v.descFactorial (2 * t) : ℕ) := by
      exact_mod_cast 𝓜.mpr                     ht
    unfold sharpIsolatedWeight
    dsimp [E, v] at hchoose hER hdesc hdescPos ⊢
    calc
      (𝒪          (availableCoreEdges d C).card t : ℝ) * a ^ t *
          (((((2 ^ d - (edgeSupport C).card) * d : ℕ) : ℝ) ^ t) /
            (((2 ^ d - (edgeSupport C).card).descFactorial (2 * t)) : ℕ)) ≤
        (((availableCoreEdges d C).card : ℝ) ^ t /
            (t.factorial : ℕ)) * a ^ t *
          (((((2 ^ d - (edgeSupport C).card) * d : ℕ) : ℝ) ^ t) /
            (((2 ^ d - (edgeSupport C).card).descFactorial (2 * t)) : ℕ)) := by
              gcongr
      _ ≤ ((((d : ℝ) *
            (((2 ^ d - (edgeSupport C).card : ℕ) : ℝ)) / 2) ^ t /
            (t.factorial : ℕ)) * a ^ t *
          (((((2 ^ d - (edgeSupport C).card) * d : ℕ) : ℝ) ^ t) /
            (((2 ^ d - (edgeSupport C).card).descFactorial (2 * t)) : ℕ))) := by
              gcongr
      _ ≤ (((81 : ℝ) * a * d ^ 2 / 2) ^ t) /
          (t.factorial : ℕ) := by
        let V : ℝ := ((2 ^ d - (edgeSupport C).card : ℕ) : ℝ)
        let D : ℝ := (t.factorial : ℕ)
        let Q : ℝ :=
          ((2 ^ d - (edgeSupport C).card).descFactorial (2 * t) : ℕ)
        have hD : 0 < D := by dsimp [D]; positivity
        have hQ : 0 < Q := by simpa [Q] using hdescPos
        have h81 : V ^ (2 * t) ≤ (81 : ℝ) ^ t * Q := by
          dsimp [V, Q]
          rw [← show (9 : ℝ) ^ (2 * t) = 81 ^ t by
            rw [pow_mul]; norm_num]
          exact hdesc
        have hbase : 0 ≤ a * (d : ℝ) ^ 2 / 2 := by positivity
        have hnum :
            ((d : ℝ) * V / 2) ^ t * a ^ t * (V * d) ^ t ≤
              ((81 : ℝ) * a * d ^ 2 / 2) ^ t * Q := by
          calc
            ((d : ℝ) * V / 2) ^ t * a ^ t * (V * d) ^ t =
                (a * (d : ℝ) ^ 2 / 2) ^ t * V ^ (2 * t) := by
                  rw [pow_mul]
                  ring
            _ ≤ (a * (d : ℝ) ^ 2 / 2) ^ t *
                ((81 : ℝ) ^ t * Q) :=
              mul_le_mul_of_nonneg_left h81 (pow_nonneg hbase _)
            _ = ((81 : ℝ) * a * d ^ 2 / 2) ^ t * Q := by
              rw [← mul_assoc, ← mul_pow]
              ring
        have hmain : (((d : ℝ) * V / 2) ^ t / D) * a ^ t *
              ((V * d) ^ t / Q) ≤
            ((81 : ℝ) * a * d ^ 2 / 2) ^ t / D := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          calc
            ((d : ℝ) * V / 2) ^ t * D⁻¹ * a ^ t *
                ((V * d) ^ t * Q⁻¹) =
              (((d : ℝ) * V / 2) ^ t * a ^ t * (V * d) ^ t) *
                (D * Q)⁻¹ := by rw [mul_inv]; ring
            _ ≤ (((81 : ℝ) * a * d ^ 2 / 2) ^ t * Q) *
                (D * Q)⁻¹ := mul_le_mul_of_nonneg_right hnum (by positivity)
            _ = ((81 : ℝ) * a * d ^ 2 / 2) ^ t * D⁻¹ := by
              field_simp
        simpa [V, D, Q, 𝓾           ] using hmain
  · have hzero : (v.descFactorial (2 * t) : ℕ) = 0 := by
      rw [Nat.descFactorial_eq_zero_iff_lt]
      omega
    unfold sharpIsolatedWeight
    dsimp [v] at hzero
    rw [hzero]
    simp only [𝓾           , CharP.cast_eq_zero, div_zero, mul_zero, ge_iff_le]
    positivity

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable def isolatedSmallLambda (d : ℕ) (a : ℝ) (T : ℕ) : ℝ :=
  a * (d : ℝ) ^ 2 / 2 *
    ((((2 ^ d : ℕ) : ℝ) / ((2 ^ d - T : ℕ) : ℝ)) ^ 2)

theorem sharpIsolatedWeight_le_small (d : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (C : Finset (Sym2 (CubeVertex d))) (t T : ℕ)
    (hTn : T < 2 ^ d)
    (hsize : (edgeSupport C).card + 2 * t ≤ T) :
    sharpIsolatedWeight d a C t ≤
      (isolatedSmallLambda d a T ^ t) / (t.factorial : ℕ) := by
  classical
  let n := 2 ^ d
  let s := (edgeSupport C).card
  let v := n - s
  let L := n - T
  let E := (availableCoreEdges d C).card
  have hsN : s ≤ n := by
    dsimp [s, n]
    rw [← card_cubeVertex]
    exact 𝓏                   _
  have hv : v = n - s := rfl
  have h2t : 2 * t ≤ v := by omega
  have hLpos : 0 < L := by omega
  have hLv : L ≤ v + 1 - 2 * t := by omega
  have hdescNat := v.pow_sub_le_descFactorial (2 * t)
  have hLpowNat : L ^ (2 * t) ≤ v.descFactorial (2 * t) := by
    exact (𝓦                   hLv (2 * t)).trans hdescNat
  have hdescPos : (0 : ℝ) < (v.descFactorial (2 * t) : ℕ) := by
    exact_mod_cast 𝓜.mpr                     h2t
  have h2E := two_mul_card_availableCoreEdges_le d C
  have hER : (E : ℝ) ≤ (d : ℝ) * v / 2 := by
    have h2ER : (2 : ℝ) * E ≤ (d : ℝ) * v := by
      dsimp [E, v, n, s] at *
      exact_mod_cast h2E
    linarith
  have hchoose := choose_cast_le_pow_div_factorial E t
  have hchoose' : (𝒪          E t : ℝ) ≤
      (((d : ℝ) * v / 2) ^ t) / (t.factorial : ℕ) := by
    calc
      (𝒪          E t : ℝ) ≤ (E : ℝ) ^ t / (t.factorial : ℕ) := hchoose
      _ ≤ (((d : ℝ) * v / 2) ^ t) / (t.factorial : ℕ) := by
        gcongr
  have hvN : (v : ℝ) ≤ n := by exact_mod_cast 𝓷          n s
  have hLposR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hdescLower : (L : ℝ) ^ (2 * t) ≤
      (v.descFactorial (2 * t) : ℕ) := by exact_mod_cast hLpowNat
  unfold sharpIsolatedWeight isolatedSmallLambda
  dsimp [E, v, n, s, L] at hchoose hchoose' hER hdescPos hvN hLposR hdescLower ⊢
  calc
    (𝒪          (availableCoreEdges d C).card t : ℝ) * a ^ t *
        (((((2 ^ d - (edgeSupport C).card) * d : ℕ) : ℝ) ^ t) /
          (((2 ^ d - (edgeSupport C).card).descFactorial (2 * t)) : ℕ)) ≤
      ((((d : ℝ) * ((2 ^ d - (edgeSupport C).card : ℕ) : ℝ) / 2) ^ t /
          (t.factorial : ℕ)) * a ^ t *
        (((((2 ^ d - (edgeSupport C).card) * d : ℕ) : ℝ) ^ t) /
          (((2 ^ d - (edgeSupport C).card).descFactorial (2 * t)) : ℕ))) := by
            gcongr
    _ ≤ ((a * (d : ℝ) ^ 2 / 2 *
          ((((2 ^ d : ℕ) : ℝ) /
            ((2 ^ d - T : ℕ) : ℝ)) ^ 2)) ^ t) /
        (t.factorial : ℕ) := by
      let V : ℝ := ((2 ^ d - (edgeSupport C).card : ℕ) : ℝ)
      let N : ℝ := ((2 ^ d : ℕ) : ℝ)
      let R : ℝ := ((2 ^ d - T : ℕ) : ℝ)
      let D : ℝ := (t.factorial : ℕ)
      let Q : ℝ :=
        ((2 ^ d - (edgeSupport C).card).descFactorial (2 * t) : ℕ)
      have hR : 0 < R := by simpa [R] using hLposR
      have hQ : 0 < Q := by simpa [Q] using hdescPos
      have hVN : V ≤ N := by simpa [V, N] using hvN
      have hRQ : R ^ (2 * t) ≤ Q := by simpa [R, Q] using hdescLower
      have hnum :
          ((d : ℝ) * V / 2) ^ t * a ^ t * (V * d) ^ t ≤
            (a * (d : ℝ) ^ 2 / 2 * (N / R) ^ 2) ^ t * Q := by
        have hbase : 0 ≤ a * (d : ℝ) ^ 2 / 2 := by positivity
        have hVpow : V ^ (2 * t) ≤ N ^ (2 * t) := by gcongr
        have hquot : (N / R) ^ 2 * R ^ 2 = N ^ 2 := by
          field_simp
        calc
          ((d : ℝ) * V / 2) ^ t * a ^ t * (V * d) ^ t =
              (a * (d : ℝ) ^ 2 / 2) ^ t * V ^ (2 * t) := by
                rw [pow_mul]
                ring
          _ ≤ (a * (d : ℝ) ^ 2 / 2) ^ t * N ^ (2 * t) := by gcongr
          _ = (a * (d : ℝ) ^ 2 / 2) ^ t * (N ^ 2) ^ t := by
                rw [pow_mul]
          _ = (a * (d : ℝ) ^ 2 / 2) ^ t *
                (((N / R) ^ 2 * R ^ 2) ^ t) := by rw [hquot]
          _ = (a * (d : ℝ) ^ 2 / 2) ^ t * ((N / R) ^ 2) ^ t *
                (R ^ 2) ^ t := by rw [mul_pow]; ring
          _ = (a * (d : ℝ) ^ 2 / 2 * (N / R) ^ 2) ^ t *
                R ^ (2 * t) := by
                  rw [mul_pow, pow_mul]
          _ ≤ (a * (d : ℝ) ^ 2 / 2 * (N / R) ^ 2) ^ t *
                Q := by gcongr
      have hmain : (((d : ℝ) * V / 2) ^ t / D) * a ^ t *
              ((V * d) ^ t / Q) ≤
            (a * (d : ℝ) ^ 2 / 2 * (N / R) ^ 2) ^ t / D := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc
          ((d : ℝ) * V / 2) ^ t * D⁻¹ * a ^ t *
                ((V * d) ^ t * Q⁻¹) =
              (((d : ℝ) * V / 2) ^ t * a ^ t * (V * d) ^ t) *
                (D * Q)⁻¹ := by rw [mul_inv]; ring
          _ ≤ ((a * (d : ℝ) ^ 2 / 2 * (N / R) ^ 2) ^ t * Q) *
                (D * Q)⁻¹ :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = (a * (d : ℝ) ^ 2 / 2 * (N / R) ^ 2) ^ t * D⁻¹ := by
            field_simp
      simpa [V, N, R, D, Q, 𝓾           ] using hmain

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem three_mul_overlapComponentCount_le_support_card_of_core (d : ℕ)
    {C : Finset (Sym2 (CubeVertex d))}
    (hsub : C ⊆ (cubeGraph d).edgeFinset)
    (hcore : overlapCore C = C) :
    3 * overlapComponentCount d C ≤ (edgeSupport C).card := by
  classical
  have hdiag : ∀ e ∈ C, ¬e.IsDiag := fun e he =>
    (cubeGraph d).not_isDiag_of_mem_edgeSet (by
      simpa using SimpleGraph.mem_edgeFinset.mp (hsub he))
  have hno : ∀ e ∈ C, ¬IsIsolatedEdge C e := by
    intro e he heIso
    have heIso' : e ∈ isolatedEdges C := 𝒜.mpr                 ⟨he, heIso⟩
    have heCore : e ∈ overlapCore C := by simpa [hcore] using he
    exact (𝒵.mp                heCore).2 heIso'
  rw [← card_supportComponents_eq_overlapComponentCount d C hdiag,
    ← sum_card_supportComponents hdiag]
  calc
    3 * (supportComponents C).card =
        ∑ _c ∈ supportComponents C, 3 := by simp [mul_comm]
    _ ≤ ∑ c ∈ supportComponents C,
        (ambientSetFinset c.supp).card := by
      apply 𝒩                
      intro c hc
      exact supportComponent_card_three_le_of_no_isolated hdiag hno hc

noncomputable def coreDefect (d : ℕ)
    (C : Finset (Sym2 (CubeVertex d))) : ℕ :=
  (edgeSupport C).card - 2 * overlapComponentCount d C

noncomputable def coreDefectFiber (d u k : ℕ) :
    Finset (Finset (Sym2 (CubeVertex d))) := by
  classical
  exact (coreAllEdgeSets d).filter fun C =>
    coreDefect d C = u ∧ overlapComponentCount d C = k

theorem coreDefectFiber_eq_coreEdgeSets (d u k : ℕ) :
    coreDefectFiber d u k = coreEdgeSets d (u + k) k := by
  classical
  apply 𝕢         
  intro (C : Finset (Sym2 (CubeVertex d)))
  rw [coreDefectFiber, 𝒜                ]
  simp only [coreAllEdgeSets, coreEdgeSets, 𝒜                ,
    𝒱                  , coreDefect]
  constructor
  · rintro ⟨⟨hsub, hcore⟩, hu, hk⟩
    have h2k := two_mul_overlapComponentCount_le_support_card d C hsub
    refine ⟨hsub, hcore, ?_, hk⟩
    omega
  · rintro ⟨hsub, hcore, hr, hk⟩
    have h2k := two_mul_overlapComponentCount_le_support_card d C hsub
    refine ⟨⟨hsub, hcore⟩, ?_, hk⟩
    omega

theorem coreDefect_le_cubeVertexCard (d : ℕ)
    {C : Finset (Sym2 (CubeVertex d))}
    (_hC : C ∈ coreAllEdgeSets d) : coreDefect d C ≤ 2 ^ d := by
  unfold coreDefect
  exact (𝓷          _ _).trans (by
    rw [← card_cubeVertex]
    exact 𝓏                   _)

theorem component_le_coreDefect (d : ℕ)
    {C : Finset (Sym2 (CubeVertex d))}
    (hC : C ∈ coreAllEdgeSets d) :
    overlapComponentCount d C ≤ coreDefect d C := by
  classical
  have hmem := 𝒜.mp                 hC
  have h3 := three_mul_overlapComponentCount_le_support_card_of_core d
    (𝒱.mp                   hmem.1) hmem.2
  unfold coreDefect
  omega

theorem sum_coreAll_by_defect (d : ℕ)
    (f : Finset (Sym2 (CubeVertex d)) → ℝ) :
    (∑ C ∈ coreAllEdgeSets d, f C) =
      ∑ u ∈ 𝒞            (2 ^ d + 1),
        ∑ k ∈ 𝒞            (u + 1),
          ∑ C ∈ coreDefectFiber d u k, f C := by
  classical
  let P := (𝒞            (2 ^ d + 1)).biUnion fun u =>
    (𝒞            (u + 1)).image fun k => (u, k)
  let g : Finset (Sym2 (CubeVertex d)) → ℕ × ℕ := fun C =>
    (coreDefect d C, overlapComponentCount d C)
  have hmap : ∀ C ∈ coreAllEdgeSets d, g C ∈ P := by
    intro C hC
    simp only [P, 𝒬                 ]
    refine ⟨coreDefect d C, 𝒯.mpr                (by
      have := coreDefect_le_cubeVertexCard d hC
      omega), ?_⟩
    rw [𝒲               ]
    refine ⟨overlapComponentCount d C, 𝒯.mpr                (by
      have := component_le_coreDefect d hC
      omega), rfl⟩
  have hfiber := 𝓋                               hmap f
  rw [← hfiber]
  dsimp [P]
  rw [𝕆                 ]
  · apply 𝒢                rfl
    intro u hu
    rw [𝔾               ]
    · apply 𝒢                rfl
      intro k hk
      change (∑ C ∈ coreAllEdgeSets d with
          (coreDefect d C, overlapComponentCount d C) = (u, k), f C) = _
      congr 1
      ext C
      simp [coreDefectFiber]
    · intro k hk l hl hkl
      exact Prod.mk.inj hkl |>.2
  · intro u hu v hv huv
    apply 𝒸.mpr                   
    intro p hp hp'
    simp only [𝒲               ] at hp hp'
    obtain ⟨k, hk, rfl⟩ := hp
    obtain ⟨l, hl, hEq⟩ := hp'
    exact huv (Prod.mk.inj hEq |>.1.symm)

noncomputable def coreDecay (cMax : ℝ) (d : ℕ) : ℝ :=
  ((162 : ℝ) * d ^ 3) ^ 2 * (𝓇         cMax) ^ (d + 4) /
    ((2 ^ d : ℕ) : ℝ)

theorem core_certificate_bound_le_decay (d u k : ℕ) {cMax : ℝ} (hC : 1 ≤ cMax) (hd : 1 ≤ d)
    (hk : k ≤ u) :
    ((2 ^ (u + k) * (2 ^ d) ^ k * d ^ (2 * (u + k)) : ℕ) : ℝ) *
        cMax ^ (((d + 4) * u) / 2) *
        ((((81 : ℝ) * d) / (2 ^ d : ℕ)) ^ (u + k)) ≤
      coreDecay cMax d ^ u := by
  have hn : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have hA : (1 : ℝ) ≤ (162 : ℝ) * d ^ 3 := by
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hdR 3]
  have hr : u + k ≤ 2 * u := by omega
  have hc0 : 0 ≤ cMax := zero_le_one.trans hC
  have hhalf := pow_half_le_sqrt_pow hC ((d + 4) * u)
  have hpowA : ((162 : ℝ) * d ^ 3) ^ (u + k) ≤
      ((162 : ℝ) * d ^ 3) ^ (2 * u) := by
    exact pow_le_pow_right₀ hA hr
  have heq :
      ((2 ^ (u + k) * (2 ^ d) ^ k * d ^ (2 * (u + k)) : ℕ) : ℝ) *
          ((((81 : ℝ) * d) / (2 ^ d : ℕ)) ^ (u + k)) =
        ((162 : ℝ) * d ^ 3) ^ (u + k) /
          (((2 ^ d : ℕ) : ℝ) ^ u) := by
    let B : ℝ := (2 : ℝ) ^ d
    let A : ℝ := (162 : ℝ) * d ^ 3
    have hB : B ≠ 0 := by dsimp [B]; positivity
    have hnum : (2 : ℝ) ^ (u + k) * (d : ℝ) ^ (2 * (u + k)) *
          ((81 : ℝ) * d) ^ (u + k) = A ^ (u + k) := by
      calc
        (2 : ℝ) ^ (u + k) * (d : ℝ) ^ (2 * (u + k)) *
              ((81 : ℝ) * d) ^ (u + k) =
            (2 : ℝ) ^ (u + k) * ((d : ℝ) ^ 2) ^ (u + k) *
              ((81 : ℝ) * d) ^ (u + k) := by rw [pow_mul]
        _ = ((2 : ℝ) * d ^ 2 * ((81 : ℝ) * d)) ^ (u + k) := by
          rw [mul_pow, mul_pow]
          ring
        _ = A ^ (u + k) := by congr 1; dsimp [A]; ring
    push_cast
    rw [div_pow]
    change (2 : ℝ) ^ (u + k) * B ^ k * (d : ℝ) ^ (2 * (u + k)) *
        (((81 : ℝ) * d) ^ (u + k) / B ^ (u + k)) =
      A ^ (u + k) / B ^ u
    calc
      (2 : ℝ) ^ (u + k) * B ^ k * (d : ℝ) ^ (2 * (u + k)) *
          (((81 : ℝ) * d) ^ (u + k) / B ^ (u + k)) =
        B ^ k *
          ((2 : ℝ) ^ (u + k) * (d : ℝ) ^ (2 * (u + k)) *
            ((81 : ℝ) * d) ^ (u + k)) / B ^ (u + k) := by ring
      _ = B ^ k * A ^ (u + k) / B ^ (u + k) := by rw [hnum]
      _ = A ^ (u + k) / B ^ u := by
        rw [pow_add A, pow_add B]
        field_simp [hB]
  calc
    ((2 ^ (u + k) * (2 ^ d) ^ k * d ^ (2 * (u + k)) : ℕ) : ℝ) *
          cMax ^ (((d + 4) * u) / 2) *
          ((((81 : ℝ) * d) / (2 ^ d : ℕ)) ^ (u + k)) =
      (((2 ^ (u + k) * (2 ^ d) ^ k * d ^ (2 * (u + k)) : ℕ) : ℝ) *
          ((((81 : ℝ) * d) / (2 ^ d : ℕ)) ^ (u + k))) *
        cMax ^ (((d + 4) * u) / 2) := by ring
    _ = ((162 : ℝ) * d ^ 3) ^ (u + k) /
          (((2 ^ d : ℕ) : ℝ) ^ u) *
        cMax ^ (((d + 4) * u) / 2) := by rw [heq]
    _ ≤ ((162 : ℝ) * d ^ 3) ^ (2 * u) /
          (((2 ^ d : ℕ) : ℝ) ^ u) *
        (𝓇         cMax) ^ ((d + 4) * u) := by gcongr
    _ = coreDecay cMax d ^ u := by
      rw [coreDecay, div_pow, pow_mul, pow_mul]
      ring

theorem sum_coreDefectFiber_coreWeight_le (d u k : ℕ) (a : ℝ) {cMax : ℝ}
    (hd : 1 ≤ d) (ha : 0 ≤ a) (hc : 1 + a ≤ cMax) (hk : k ≤ u) :
    (∑ C ∈ coreDefectFiber d u k, coreWeight d a C) ≤
      coreDecay cMax d ^ u := by
  classical
  rw [coreDefectFiber_eq_coreEdgeSets]
  let q : ℝ := (81 * d) / (2 ^ d : ℕ)
  calc
    (∑ C ∈ coreEdgeSets d (u + k) k, coreWeight d a C) ≤
        ∑ C ∈ coreEdgeSets d (u + k) k,
          a ^ C.card * q ^ (u + k) := by
      apply 𝒩                
      intro C hC
      have hmem := 𝒜.mp                 hC
      have hCall : C ∈ coreAllEdgeSets d := by
        rw [coreAllEdgeSets, 𝒜                ]
        exact ⟨hmem.1, hmem.2.1⟩
      have h := coreWeight_le_rank_weight d a ha hCall
      rw [hmem.2.2.1] at h
      simpa [q] using h
    _ ≤ ((2 ^ (u + k) * (2 ^ d) ^ k * d ^ (2 * (u + k)) : ℕ) : ℝ) *
          cMax ^ (((d + 4) * ((u + k) - k)) / 2) * q ^ (u + k) :=
      sum_coreEdgeSets_weight_le d (u + k) k a q ha hc (by positivity)
    _ ≤ coreDecay cMax d ^ u := by
      simp only [Nat.add_sub_cancel, q]
      exact core_certificate_bound_le_decay d u k (by linarith) hd hk

theorem sum_coreAll_coreWeight_le_defect_sum (d : ℕ) (a : ℝ) {cMax : ℝ}
    (hd : 1 ≤ d) (ha : 0 ≤ a) (hc : 1 + a ≤ cMax) :
    (∑ C ∈ coreAllEdgeSets d, coreWeight d a C) ≤
      ∑ u ∈ 𝒞            (2 ^ d + 1),
        (u + 1 : ℝ) * coreDecay cMax d ^ u := by
  rw [sum_coreAll_by_defect]
  apply 𝒩                
  intro u hu
  calc
    (∑ k ∈ 𝒞            (u + 1),
        ∑ C ∈ coreDefectFiber d u k, coreWeight d a C) ≤
      ∑ _k ∈ 𝒞            (u + 1), coreDecay cMax d ^ u := by
        apply 𝒩                
        intro k hk
        exact sum_coreDefectFiber_coreWeight_le d u k a hd ha hc
          (by simpa using 𝒯.mp                hk)
    _ = (u + 1 : ℝ) * coreDecay cMax d ^ u := by simp

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

theorem nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      omega

theorem sum_pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x)
    (s : Finset ℕ) :
    (∑ t ∈ s, x ^ t / (t.factorial : ℕ)) ≤ 𝒰        x := by
  have hs := (𝕳                               x).sum_le_tsum s
    (fun t ht => by positivity)
  rw [(NormedSpace.expSeries_div_hasSum_exp x).tsum_eq] at hs
  simpa [Real.exp_eq_exp_ℝ] using hs

theorem weighted_geometric_range_le_one_add_four_mul {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 4) (N : ℕ) :
    (∑ u ∈ 𝒞            (N + 1), (u + 1 : ℝ) * b ^ u) ≤
      1 + 4 * b := by
  let S := (𝒞            (N + 1)).filter fun u => u ≠ 0
  have hterm (u : ℕ) : (u + 1 : ℝ) * b ^ u ≤ (2 * b) ^ u := by
    calc
      (u + 1 : ℝ) * b ^ u ≤ (2 : ℝ) ^ u * b ^ u := by
        gcongr
        exact_mod_cast nat_succ_le_two_pow u
      _ = (2 * b) ^ u := by rw [mul_pow]
  have hzero : (0 : ℕ) ∈ 𝒞            (N + 1) := by simp
  have hsplit :
      (∑ u ∈ 𝒞            (N + 1), (u + 1 : ℝ) * b ^ u) =
        1 + ∑ u ∈ S, (u + 1 : ℝ) * b ^ u := by
    rw [← 𝓁                                    (𝒞            (N + 1))
      (fun u => u = 0) (fun u => (u + 1 : ℝ) * b ^ u)]
    congr 1
    · simp
  rw [hsplit]
  have htail : (∑ u ∈ S, (u + 1 : ℝ) * b ^ u) ≤ 4 * b := by
    calc
      (∑ u ∈ S, (u + 1 : ℝ) * b ^ u) ≤
          ∑ u ∈ S, (2 * b) ^ u := by
        exact 𝒩                 fun u hu => hterm u
      _ ≤ 4 * b := by
        have hratio0 : 0 ≤ 2 * b := by positivity
        have hratio1 : 2 * b < 1 := by linarith
        have hsum := (summable_geometric_of_lt_one hratio0 hratio1).sum_le_tsum
          (insert 0 S) (fun _ _ => by positivity)
        have h0S : 0 ∉ S := by simp [S]
        rw [𝔹                 h0S,
          tsum_geometric_of_lt_one hratio0 hratio1] at hsum
        norm_num at hsum
        have hfrac : (1 - 2 * b)⁻¹ ≤ 1 + 4 * b := by
          rw [show (1 - 2 * b)⁻¹ = 1 / (1 - 2 * b) by rw [one_div],
            div_le_iff₀ (by linarith : 0 < 1 - 2 * b)]
          nlinarith
        linarith
  linarith

theorem weighted_geometric_tail_le {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 4) (s : Finset ℕ) (L : ℕ)
    (hL : ∀ u ∈ s, L ≤ u) :
    (∑ u ∈ s, (u + 1 : ℝ) * b ^ u) ≤
      4 * ((2 : ℝ) / 3) ^ L := by
  have hterm (u : ℕ) (hu : u ∈ s) :
      (u + 1 : ℝ) * b ^ u ≤
        ((2 : ℝ) / 3) ^ L * ((3 : ℝ) / 4) ^ u := by
    have hgeom : ((2 : ℝ) / 3) ^ u ≤ ((2 : ℝ) / 3) ^ L :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hL u hu)
    calc
      (u + 1 : ℝ) * b ^ u ≤ ((1 : ℝ) / 2) ^ u := by
        calc
          (u + 1 : ℝ) * b ^ u ≤ (2 : ℝ) ^ u * b ^ u := by
            gcongr
            exact_mod_cast nat_succ_le_two_pow u
          _ = ((2 : ℝ) * b) ^ u := by rw [mul_pow]
          _ ≤ ((1 : ℝ) / 2) ^ u := by gcongr; linarith
      _ = ((2 : ℝ) / 3) ^ u * ((3 : ℝ) / 4) ^ u := by
        rw [← mul_pow]
        norm_num
      _ ≤ ((2 : ℝ) / 3) ^ L * ((3 : ℝ) / 4) ^ u := by
        gcongr
  calc
    (∑ u ∈ s, (u + 1 : ℝ) * b ^ u) ≤
        ∑ u ∈ s, ((2 : ℝ) / 3) ^ L * ((3 : ℝ) / 4) ^ u := by
      exact 𝒩                 fun u hu => hterm u hu
    _ = ((2 : ℝ) / 3) ^ L *
        ∑ u ∈ s, ((3 : ℝ) / 4) ^ u := by rw [𝒽             ]
    _ ≤ ((2 : ℝ) / 3) ^ L *
        ∑' u : ℕ, ((3 : ℝ) / 4) ^ u := by
      gcongr
      exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 : ℝ) / 4 < 1)).sum_le_tsum s
          (fun _ _ => by positivity)
    _ = 4 * ((2 : ℝ) / 3) ^ L := by
      rw [tsum_geometric_of_lt_one] <;> norm_num
      ring

theorem pow_le_half_pow_mul_double_pow {x : ℝ} (hx : 0 ≤ x)
    {L t : ℕ} (hLt : L ≤ t) :
    x ^ t ≤ ((1 : ℝ) / 2) ^ L * (2 * x) ^ t := by
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (t - L) := one_le_pow₀ (by norm_num)
  have hid : ((1 : ℝ) / 2) ^ L * (2 * x) ^ t =
      (2 : ℝ) ^ (t - L) * x ^ t := by
    have hpowtwo : (2 : ℝ) ^ t = 2 ^ L * 2 ^ (t - L) := by
      rw [← pow_add]
      congr 1
      omega
    have hcancel : ((1 : ℝ) / 2) ^ L * 2 ^ L = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      ((1 : ℝ) / 2) ^ L * (2 * x) ^ t =
          ((1 : ℝ) / 2) ^ L * 2 ^ t * x ^ t := by
            rw [mul_pow]
            ring
      _ = (((1 : ℝ) / 2) ^ L * 2 ^ L) *
          2 ^ (t - L) * x ^ t := by rw [hpowtwo]; ring
      _ = (2 : ℝ) ^ (t - L) * x ^ t := by rw [hcancel, one_mul]
  rw [hid]
  exact le_mul_of_one_le_left (pow_nonneg hx t) hone

theorem sum_pow_div_factorial_tail_le {x : ℝ} (hx : 0 ≤ x)
    (s : Finset ℕ) (L : ℕ) (hL : ∀ t ∈ s, L ≤ t) :
    (∑ t ∈ s, x ^ t / (t.factorial : ℕ)) ≤
      ((1 : ℝ) / 2) ^ L * 𝒰        (2 * x) := by
  calc
    (∑ t ∈ s, x ^ t / (t.factorial : ℕ)) ≤
        ∑ t ∈ s,
          (((1 : ℝ) / 2) ^ L * (2 * x) ^ t) /
            (t.factorial : ℕ) := by
      apply 𝒩                
      intro t ht
      gcongr
      exact pow_le_half_pow_mul_double_pow hx (hL t ht)
    _ = ((1 : ℝ) / 2) ^ L *
        ∑ t ∈ s, (2 * x) ^ t / (t.factorial : ℕ) := by
      rw [𝒽             ]
      apply 𝒢                rfl
      intro t ht
      ring
    _ ≤ ((1 : ℝ) / 2) ^ L * 𝒰        (2 * x) := by
      gcongr
      exact sum_pow_div_factorial_le_exp (by positivity) s

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph

noncomputable def isolatedFiniteSum (d : ℕ) (a : ℝ)
    (C : Finset (Sym2 (CubeVertex d))) : ℝ :=
  ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
    sharpIsolatedWeight d a C t

noncomputable def universalIsolatedLambda (d : ℕ) (a : ℝ) : ℝ :=
  (81 : ℝ) * a * d ^ 2 / 2

theorem isolatedFiniteSum_le_exp_universal (d : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (C : Finset (Sym2 (CubeVertex d))) :
    isolatedFiniteSum d a C ≤ 𝒰        (universalIsolatedLambda d a) := by
  unfold isolatedFiniteSum
  calc
    (∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
        sharpIsolatedWeight d a C t) ≤
      ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
        universalIsolatedLambda d a ^ t / (t.factorial : ℕ) := by
      apply 𝒩                
      intro t ht
      simpa [universalIsolatedLambda] using
        sharpIsolatedWeight_le_universal d ha C t
    _ ≤ 𝒰        (universalIsolatedLambda d a) :=
      sum_pow_div_factorial_le_exp (by
        unfold universalIsolatedLambda
        positivity) _

theorem isolatedFiniteSum_le_small_add_tail (d : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (C : Finset (Sym2 (CubeVertex d))) (T : ℕ)
    (hTn : T < 2 ^ d)
    (hsmallCore : 2 * (edgeSupport C).card < T) :
    isolatedFiniteSum d a C ≤
      𝒰        (isolatedSmallLambda d a T) +
        ((1 : ℝ) / 2) ^ (T / 4) *
          𝒰        (2 * universalIsolatedLambda d a) := by
  classical
  let R := 𝒞            (cubeEdgeCount d + 1)
  let p : ℕ → Prop := fun t => (edgeSupport C).card + 2 * t ≤ T
  have hsplit := 𝓁                                    R p
    (fun t => sharpIsolatedWeight d a C t)
  change (∑ t ∈ R, sharpIsolatedWeight d a C t) ≤ _
  rw [← hsplit]
  gcongr
  · calc
      (∑ t ∈ R with p t, sharpIsolatedWeight d a C t) ≤
          ∑ t ∈ R with p t,
            isolatedSmallLambda d a T ^ t / (t.factorial : ℕ) := by
        apply 𝒩                
        intro t ht
        exact sharpIsolatedWeight_le_small d ha C t T hTn
          (𝒜.mp                 ht).2
      _ ≤ 𝒰        (isolatedSmallLambda d a T) :=
        sum_pow_div_factorial_le_exp (by
          unfold isolatedSmallLambda
          positivity) _
  · calc
      (∑ t ∈ R with ¬p t, sharpIsolatedWeight d a C t) ≤
          ∑ t ∈ R with ¬p t,
            universalIsolatedLambda d a ^ t / (t.factorial : ℕ) := by
        apply 𝒩                
        intro t ht
        simpa [universalIsolatedLambda] using
          sharpIsolatedWeight_le_universal d ha C t
      _ ≤ ((1 : ℝ) / 2) ^ (T / 4) *
          𝒰        (2 * universalIsolatedLambda d a) := by
        apply sum_pow_div_factorial_tail_le (by
          unfold universalIsolatedLambda
          positivity)
        intro t ht
        have hnot := (𝒜.mp                 ht).2
        dsimp [p] at hnot
        omega

theorem overlapAverage_le_core_isolated (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    overlapAverage d (1 + a) ≤
      ∑ C ∈ coreAllEdgeSets d,
        coreWeight d a C * isolatedFiniteSum d a C := by
  calc
    overlapAverage d (1 + a) ≤
      ∑ C ∈ coreAllEdgeSets d,
        ∑ t ∈ 𝒞            (cubeEdgeCount d + 1),
          (𝒪          (availableCoreEdges d C).card t : ℝ) *
            sharpCoreIsolatedUpperTerm d a C t :=
      overlapAverage_le_sum_core_isolated_sharp d a ha
    _ = ∑ C ∈ coreAllEdgeSets d,
        coreWeight d a C * isolatedFiniteSum d a C := by
      apply 𝒢                rfl
      intro C hC
      rw [isolatedFiniteSum, 𝒽             ]
      apply 𝒢                rfl
      intro t ht
      exact choose_mul_sharpCoreIsolatedUpperTerm_eq d a C t

noncomputable def largeCoreSets (d T : ℕ) :
    Finset (Finset (Sym2 (CubeVertex d))) := by
  classical
  exact (coreAllEdgeSets d).filter fun C =>
    T ≤ 2 * (edgeSupport C).card

theorem core_support_le_three_mul_defect (d : ℕ)
    {C : Finset (Sym2 (CubeVertex d))}
    (hC : C ∈ coreAllEdgeSets d) :
    (edgeSupport C).card ≤ 3 * coreDefect d C := by
  have hk := component_le_coreDefect d hC
  have h2 := two_mul_overlapComponentCount_le_support_card d C (by
    exact 𝒱.mp                   (𝒜.mp                 hC).1)
  unfold coreDefect at hk ⊢
  omega

theorem sum_largeCore_coreWeight_le (d T : ℕ) {a cMax : ℝ}
    (hd : 1 ≤ d) (ha : 0 ≤ a) (hc : 1 + a ≤ cMax)
    (hb : coreDecay cMax d ≤ 1 / 4) :
    (∑ C ∈ largeCoreSets d T, coreWeight d a C) ≤
      4 * ((2 : ℝ) / 3) ^ (T / 6) := by
  classical
  have hb0 : 0 ≤ coreDecay cMax d := by unfold coreDecay; positivity
  let f : Finset (Sym2 (CubeVertex d)) → ℝ := fun C =>
    if T ≤ 2 * (edgeSupport C).card then coreWeight d a C else 0
  have hrewrite :
      (∑ C ∈ largeCoreSets d T, coreWeight d a C) =
        ∑ C ∈ coreAllEdgeSets d, f C := by
    unfold largeCoreSets
    rw [𝓊                ]
  rw [hrewrite, sum_coreAll_by_defect]
  let S := (𝒞            (2 ^ d + 1)).filter fun u => T / 6 ≤ u
  calc
    (∑ u ∈ 𝒞            (2 ^ d + 1),
        ∑ k ∈ 𝒞            (u + 1),
          ∑ C ∈ coreDefectFiber d u k, f C) ≤
      ∑ u ∈ S, (u + 1 : ℝ) * coreDecay cMax d ^ u := by
      dsimp only [S]
      rw [𝓊                ]
      apply 𝒩                
      intro u hu
      split_ifs with hLu
      · calc
          (∑ k ∈ 𝒞            (u + 1),
              ∑ C ∈ coreDefectFiber d u k, f C) ≤
            ∑ k ∈ 𝒞            (u + 1),
              ∑ C ∈ coreDefectFiber d u k, coreWeight d a C := by
            apply 𝒩                
            intro k hk
            apply 𝒩                
            intro C hC
            simp only [f]
            split_ifs
            · exact le_rfl
            · unfold coreWeight
              positivity
          _ ≤ ∑ _k ∈ 𝒞            (u + 1), coreDecay cMax d ^ u := by
            apply 𝒩                
            intro k hk
            exact sum_coreDefectFiber_coreWeight_le d u k a hd ha hc
              (by simpa using 𝒯.mp                hk)
          _ = (u + 1 : ℝ) * coreDecay cMax d ^ u := by simp
      · have hzero : ∀ k ∈ 𝒞            (u + 1),
            (∑ C ∈ coreDefectFiber d u k, f C) = 0 := by
          intro k hk
          apply 𝔈                 
          intro C hC
          have hCcore : C ∈ coreAllEdgeSets d :=
            (𝒜.mp                
              (show C ∈ coreDefectFiber d u k from hC)).1
          have hu : coreDefect d C = u :=
            (𝒜.mp                 hC).2.1
          have hs := core_support_le_three_mul_defect d hCcore
          simp only [f]
          rw [if_neg]
          intro hlarge
          have : T / 6 ≤ u := by omega
          exact hLu this
        rw [𝔈                  hzero]
    _ ≤ 4 * ((2 : ℝ) / 3) ^ (T / 6) := by
      apply weighted_geometric_tail_le hb0 hb S (T / 6)
      intro u hu
      exact (𝒜.mp                 hu).2

theorem overlapAverage_le_three_terms (d T : ℕ) {a cMax : ℝ}
    (hd : 1 ≤ d) (ha : 0 ≤ a) (hc : 1 + a ≤ cMax)
    (hTn : T < 2 ^ d) (hb : coreDecay cMax d ≤ 1 / 4) :
    overlapAverage d (1 + a) ≤
      (4 * ((2 : ℝ) / 3) ^ (T / 6)) *
        𝒰        (universalIsolatedLambda d a) +
      ((1 + 4 * coreDecay cMax d) * 𝒰        (isolatedSmallLambda d a T) +
        2 * (((1 : ℝ) / 2) ^ (T / 4) *
          𝒰        (2 * universalIsolatedLambda d a))) := by
  have hcoreTotal := sum_coreAll_coreWeight_le_defect_sum d a hd ha hc
  have hb0 : 0 ≤ coreDecay cMax d := by unfold coreDecay; positivity
  have hweighted := weighted_geometric_range_le_one_add_four_mul hb0 hb (2 ^ d)
  have hcoreRefined : (∑ C ∈ coreAllEdgeSets d, coreWeight d a C) ≤
      1 + 4 * coreDecay cMax d := hcoreTotal.trans hweighted
  have hcoreTwo : (∑ C ∈ coreAllEdgeSets d, coreWeight d a C) ≤ 2 := by
    calc
      (∑ C ∈ coreAllEdgeSets d, coreWeight d a C) ≤
          1 + 4 * coreDecay cMax d := hcoreRefined
      _ ≤ 2 := by linarith
  have hlarge := sum_largeCore_coreWeight_le d T hd ha hc hb
  calc
    overlapAverage d (1 + a) ≤
        ∑ C ∈ coreAllEdgeSets d,
          coreWeight d a C * isolatedFiniteSum d a C :=
      overlapAverage_le_core_isolated d ha
    _ = (∑ C ∈ largeCoreSets d T,
          coreWeight d a C * isolatedFiniteSum d a C) +
        ∑ C ∈ coreAllEdgeSets d with C ∉ largeCoreSets d T,
          coreWeight d a C * isolatedFiniteSum d a C := by
      let U := coreAllEdgeSets d
      let p : Finset (Sym2 (CubeVertex d)) → Prop := fun C =>
        T ≤ 2 * (edgeSupport C).card
      have hcomp : U.filter (fun C => C ∉ U.filter p) =
          U.filter (fun C => ¬p C) := by
        ext C
        simp only [𝒜                ]
        constructor
        · rintro ⟨hU, hnot⟩
          exact ⟨hU, fun hp => hnot ⟨hU, hp⟩⟩
        · rintro ⟨hU, hnp⟩
          exact ⟨hU, fun hmem => hnp hmem.2⟩
      change (∑ C ∈ U, coreWeight d a C * isolatedFiniteSum d a C) =
        (∑ C ∈ U.filter p, coreWeight d a C * isolatedFiniteSum d a C) +
        ∑ C ∈ U.filter (fun C => C ∉ U.filter p),
          coreWeight d a C * isolatedFiniteSum d a C
      rw [hcomp]
      exact (𝓁                                    U p
        (fun C => coreWeight d a C * isolatedFiniteSum d a C)).symm
    _ ≤ (∑ C ∈ largeCoreSets d T, coreWeight d a C) *
          𝒰        (universalIsolatedLambda d a) +
        (∑ C ∈ coreAllEdgeSets d with C ∉ largeCoreSets d T,
          coreWeight d a C) *
          (𝒰        (isolatedSmallLambda d a T) +
            ((1 : ℝ) / 2) ^ (T / 4) *
              𝒰        (2 * universalIsolatedLambda d a)) := by
      gcongr
      · rw [𝓙             ]
        apply 𝒩                
        intro C hC
        exact mul_le_mul_of_nonneg_left
          (isolatedFiniteSum_le_exp_universal d ha C)
          (by unfold coreWeight; positivity)
      · rw [𝓙             ]
        apply 𝒩                
        intro C hC
        have hcore := (𝒜.mp                 hC).1
        have hnot := (𝒜.mp                 hC).2
        have hsmall : 2 * (edgeSupport C).card < T := by
          simp [largeCoreSets, hcore] at hnot
          omega
        exact mul_le_mul_of_nonneg_left
          (isolatedFiniteSum_le_small_add_tail d ha C T hTn hsmall)
          (by unfold coreWeight; positivity)
    _ ≤ (4 * ((2 : ℝ) / 3) ^ (T / 6)) *
          𝒰        (universalIsolatedLambda d a) +
        ((1 + 4 * coreDecay cMax d) * 𝒰        (isolatedSmallLambda d a T) +
        2 * (((1 : ℝ) / 2) ^ (T / 4) *
              𝒰        (2 * universalIsolatedLambda d a))) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hlarge (𝓫            _).le
      · calc
          (∑ C ∈ coreAllEdgeSets d with C ∉ largeCoreSets d T,
              coreWeight d a C) *
              (𝒰        (isolatedSmallLambda d a T) +
                ((1 : ℝ) / 2) ^ (T / 4) *
                  𝒰        (2 * universalIsolatedLambda d a)) ≤
            (1 + 4 * coreDecay cMax d) *
                𝒰        (isolatedSmallLambda d a T) +
              2 * (((1 : ℝ) / 2) ^ (T / 4) *
                𝒰        (2 * universalIsolatedLambda d a)) := by
            have hsmallMass :
                (∑ C ∈ coreAllEdgeSets d with C ∉ largeCoreSets d T,
                  coreWeight d a C) ≤ 1 + 4 * coreDecay cMax d := by
              calc
                (∑ C ∈ coreAllEdgeSets d with C ∉ largeCoreSets d T,
                    coreWeight d a C) ≤
                  ∑ C ∈ coreAllEdgeSets d, coreWeight d a C := by
                    apply 𝒻                                    
                    · exact 𝒿                    _ _
                    · intro C hC hnot
                      unfold coreWeight
                      positivity
                _ ≤ 1 + 4 * coreDecay cMax d := hcoreRefined
            have hsmallMassTwo :
                (∑ C ∈ coreAllEdgeSets d with C ∉ largeCoreSets d T,
                  coreWeight d a C) ≤ 2 := hcoreTwo.trans' (by
                    apply 𝒻                                    
                    · exact 𝒿                    _ _
                    · intro C hC hnot
                      unfold coreWeight
                      positivity)
            calc
              _ = (∑ C ∈ coreAllEdgeSets d with C ∉ largeCoreSets d T,
                    coreWeight d a C) *
                    𝒰        (isolatedSmallLambda d a T) +
                  (∑ C ∈ coreAllEdgeSets d with C ∉ largeCoreSets d T,
                    coreWeight d a C) *
                    (((1 : ℝ) / 2) ^ (T / 4) *
                      𝒰        (2 * universalIsolatedLambda d a)) := by ring
              _ ≤ _ := add_le_add
                (mul_le_mul_of_nonneg_right hsmallMass (𝓫            _).le)
                (mul_le_mul_of_nonneg_right hsmallMassTwo (by positivity))

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph Topology

theorem polynomial_div_two_pow_tendsto_zero (k : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ k / ((2 ^ d : ℕ) : ℝ))
      atTop (nhds 0) := by
  have h := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt
    (R := ℝ) k (r₁ := (1 : ℝ) / 2) (r₂ := 1) (by norm_num)
  simpa [div_eq_mul_inv] using h.tendsto_div_nhds_zero

theorem cutoff_lt_two_pow_eventually :
    ∀ᶠ d : ℕ in atTop, d ^ 4 < 2 ^ d := by
  have h := polynomial_div_two_pow_tendsto_zero 4
  have hevent : ∀ᶠ x : ℝ in nhds 0, x < 1 :=
    eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h.eventually hevent] with d hd
  have hpow : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  rw [div_lt_one hpow] at hd
  exact_mod_cast hd

theorem cast_cubeEdgeCount {d : ℕ} (_hd : 1 ≤ d) :
    (cubeEdgeCount d : ℝ) = (d : ℝ) * ((2 ^ d : ℕ) : ℝ) / 2 := by
  have h := two_mul_cubeEdgeCount d
  have hR : (2 : ℝ) * cubeEdgeCount d = (d : ℝ) * (2 ^ d : ℕ) := by
    exact_mod_cast h
  linarith

theorem cast_ambientEdgeCount {d : ℕ} (hd : 1 ≤ d) :
    (ambientEdgeCount d : ℝ) =
      ((2 ^ d : ℕ) : ℝ) * (((2 ^ d : ℕ) : ℝ) - 1) / 2 := by
  rw [ambientEdgeCount_eq_mul (by omega)]
  push_cast
  rw [𝒷            (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2 : ℝ) ^ (d - 1) * 2 = 2 ^ d := by
    rw [← pow_succ]
    congr 1
    omega
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← hp]
  ring

end OMA578Riordan

namespace OMA578Riordan

open Filter Function SimpleGraph
open scoped BigOperators SimpleGraph Topology

theorem geometric_cubic_mul_exp_quadratic_tendsto_zero
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (C : ℝ) :
    Tendsto (fun d : ℕ => q ^ (d ^ 3) * 𝒰        (C * (d : ℝ) ^ 2))
      atTop (nhds 0) := by
  have hd : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hd2 : Tendsto (fun d : ℕ => (d : ℝ) ^ 2) atTop atTop :=
    by
      convert hd.atTop_mul_atTop₀ hd using 1
      funext d
      ring
  have hlinear : Tendsto
      (fun d : ℕ => (d : ℝ) * 𝓠        q + C) atTop atBot :=
    tendsto_atBot_add_const_right atTop C
      (hd.atTop_mul_const_of_neg (𝖁            hq0 hq1))
  have harg : Tendsto
      (fun d : ℕ => (d : ℝ) ^ 2 * ((d : ℝ) * 𝓠        q + C))
      atTop atBot := hd2.atTop_mul_atBot₀ hlinear
  have hexp := 𝕲.comp                      harg
  convert hexp using 1
  funext d
  dsimp only [𝔪                  ]
  symm
  rw [show (d : ℝ) ^ 2 * ((d : ℝ) * 𝓠        q + C) =
      ((d ^ 3 : ℕ) : ℝ) * 𝓠        q + C * (d : ℝ) ^ 2 by
        push_cast
        ring]
  rw [𝔡           , 𝔘               , 𝖆            hq0]

theorem cube_le_fourth_div {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    d ^ 3 ≤ d ^ 4 / k := by
  rw [𝔄                     hk]
  calc
    d ^ 3 * k ≤ d ^ 3 * d := Nat.mul_le_mul_left _ hkd
    _ = d ^ 4 := by ring

theorem overlapAverage_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ overlapAverage d c := by
  unfold overlapAverage
  positivity

end OMA578Riordan

namespace OMA578RiordanBridge

open MeasureTheory SimpleGraph unitInterval
open scoped ENNReal

instance mscGraph {V : Type*} [Countable V] : MeasurableSingletonClass (SimpleGraph V) := ⟨fun G => by
  have h : MeasurableSet ((SimpleGraph.Adj) ⁻¹' {G.Adj} : Set (SimpleGraph V)) :=
    measurable_adj (measurableSet_singleton _)
  convert h using 1
  ext H
  simp [SimpleGraph.adj_inj]⟩

/-- `Bool` and `ZMod 2`. -/
def boolZ : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Bit vectors over `Bool` and over `ZMod 2`. -/
def bitEquiv (d : ℕ) : (Fin d → Bool) ≃ OMA578Riordan.CubeVertex d :=
  Equiv.piCongrRight fun _ => boolZ

theorem bitEquiv_ne {d : ℕ} (u v : Fin d → Bool) (i : Fin d) :
    bitEquiv d u i ≠ bitEquiv d v i ↔ u i ≠ v i := by
  simp only [bitEquiv, Equiv.piCongrRight_apply]
  exact boolZ.injective.ne_iff

/-- The two models of the hypercube are isomorphic. -/
def cubeIso (d : ℕ) : hypercube d ≃g OMA578Riordan.cubeGraph d where
  toEquiv := bitEquiv d
  map_rel_iff' := by
    intro u v
    classical
    show hammingDist (bitEquiv d u) (bitEquiv d v) = 1 ↔ _
    unfold hammingDist
    simp only [bitEquiv_ne]
    rfl

/-- A graph is isomorphic to its transport along an equivalence. -/
def transportIso {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : G ≃g e.simpleGraph G where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [Equiv.simpleGraph]

theorem contained_iff (d : ℕ) (G : SimpleGraph (Fin d → Bool)) :
    hypercube d ⊑ G ↔ OMA578Riordan.cubeGraph d ⊑ (bitEquiv d).simpleGraph G := by
  constructor
  · intro h
    exact (cubeIso d).isContained'.trans (h.trans (transportIso (bitEquiv d) G).isContained)
  · intro h
    exact (cubeIso d).isContained.trans (h.trans (transportIso (bitEquiv d) G).isContained')

end OMA578RiordanBridge

namespace OMA578Riordan

open Filter
open scoped Topology

noncomputable def densityLayer (q : ℝ) (d : ℕ) : ℕ :=
  ⌊q * (ambientEdgeCount d : ℝ)⌋₊

theorem densityLayer_le {q : ℝ} (hq : q ≤ 1) (d : ℕ) :
    densityLayer q d ≤ ambientEdgeCount d :=
  𝔔                  (by nlinarith [𝓂               (α := ℝ) (ambientEdgeCount d)])

theorem ambientEdgeCount_atTop :
    Tendsto (fun d => (ambientEdgeCount d : ℝ)) atTop atTop := by
  have h : Tendsto (fun d : ℕ => ((2 ^ d : ℕ) : ℝ)) atTop atTop := by
    push_cast
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [cast_ambientEdgeCount (by omega)]
  have hn : (4 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ^ 2 ≤ (2 : ℕ) ^ d from 𝔊                    (by decide) hd)
  nlinarith [mul_nonneg (show 0 ≤ ((2 ^ d : ℕ) : ℝ) by positivity) (show (0 : ℝ) ≤ _ from sub_nonneg.mpr hn)]

theorem densityLayer_ratio_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun d => (densityLayer q d : ℝ) / ambientEdgeCount d)
      atTop (𝓝 q) := by
  have hpos : ∀ᶠ d in atTop, (0 : ℝ) < ambientEdgeCount d :=
    ambientEdgeCount_atTop.eventually_gt_atTop 0
  have hinv : Tendsto (fun d => (ambientEdgeCount d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ambientEdgeCount_atTop
  have hlo : Tendsto (fun d => q - (ambientEdgeCount d : ℝ)⁻¹) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with d hN
    change q - (ambientEdgeCount d : ℝ)⁻¹ ≤
      (⌊q * (ambientEdgeCount d : ℝ)⌋₊ : ℝ) / ambientEdgeCount d
    rw [le_div_iff₀ hN, sub_mul, inv_mul_cancel₀ hN.ne']
    linarith [Nat.lt_floor_add_one (q * (ambientEdgeCount d : ℝ))]
  · filter_upwards [hpos] with d hN
    rw [div_le_iff₀ hN]
    exact 𝔢            (by positivity)

theorem weightedCubeDensity_tendsto_zero (k : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ k * ((2 * (cubeEdgeCount d : ℝ)) / ambientEdgeCount d))
      atTop (𝓝 0) := by
  have hv : Tendsto (fun d : ℕ => 1 / ((2 ^ d : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using polynomial_div_two_pow_tendsto_zero 0
  have hden : Tendsto (fun d : ℕ => 1 - 1 / ((2 ^ d : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hv
  have h := ((polynomial_div_two_pow_tendsto_zero (k + 1)).const_mul 2).div hden
    (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  change (2 * ((d : ℝ) ^ (k + 1) / ((2 ^ d : ℕ) : ℝ))) /
      (1 - 1 / ((2 ^ d : ℕ) : ℝ)) =
    (d : ℝ) ^ k * ((2 * (cubeEdgeCount d : ℝ)) / ambientEdgeCount d)
  rw [cast_cubeEdgeCount hd, cast_ambientEdgeCount hd, pow_succ]
  have hn : (1 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by
    exact_mod_cast (show (1 : ℕ) < 2 ^ d from 𝓸              (by omega) (by decide))
  have hn0 : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have hdiff := sub_pos.mpr hn
  field_simp [hn0.ne', hdiff.ne']

theorem layer_admissible_eventually {M : ℕ → ℕ} {q : ℝ} (hq : 0 < q)
    (hM : ∀ d, M d ≤ ambientEdgeCount d)
    (hr : Tendsto (fun d => (M d : ℝ) / ambientEdgeCount d) atTop (𝓝 q)) :
    ∀ᶠ d in atTop, 2 * cubeEdgeCount d < M d ∧ M d ≤ ambientEdgeCount d := by
  have hz : Tendsto (fun d => (2 * (cubeEdgeCount d : ℝ)) / ambientEdgeCount d)
      atTop (𝓝 0) := by simpa using weightedCubeDensity_tendsto_zero 0
  have hn := ambientEdgeCount_atTop.eventually_gt_atTop (0 : ℝ)
  filter_upwards [hz.eventually (eventually_lt_nhds (show (0 : ℝ) < q / 2 by positivity)),
    hr.eventually (eventually_gt_nhds (show q / 2 < q by linarith)), hn]
    with d hz' hr' hn'
  have hlt := hz'.trans hr'
  rw [div_lt_div_iff_of_pos_right hn'] at hlt
  exact ⟨by exact_mod_cast hlt, hM d⟩

noncomputable def layerExcess (M : ℕ → ℕ) (d : ℕ) : ℝ :=
  (((ambientEdgeCount d - 2 * cubeEdgeCount d : ℕ) : ℝ) /
      (M d - 2 * cubeEdgeCount d : ℕ)) - 1

noncomputable def layerBackground (M : ℕ → ℕ) (d : ℕ) : ℝ :=
  (cubeEdgeCount d : ℝ) ^ 2 * (ambientEdgeCount d - M d : ℕ) /
    ((ambientEdgeCount d : ℝ) * M d)

theorem layerExcess_tendsto {M : ℕ → ℕ} {q : ℝ} (hq : 0 < q)
    (hM : ∀ d, M d ≤ ambientEdgeCount d)
    (hr : Tendsto (fun d => (M d : ℝ) / ambientEdgeCount d) atTop (𝓝 q)) :
    Tendsto (layerExcess M) atTop (𝓝 (1 / q - 1)) := by
  have hz : Tendsto (fun d => (2 * (cubeEdgeCount d : ℝ)) / ambientEdgeCount d)
      atTop (𝓝 0) := by simpa using weightedCubeDensity_tendsto_zero 0
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).div (hr.sub hz)
    (by simpa using hq.ne')).sub (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [layer_admissible_eventually hq hM hr] with d hd
  obtain ⟨he, hMN⟩ := hd
  have hN : (ambientEdgeCount d : ℝ) ≠ 0 := by
    exact_mod_cast (show ambientEdgeCount d ≠ 0 by omega)
  have hdiff : (M d : ℝ) - 2 * (cubeEdgeCount d : ℝ) ≠ 0 := by
    apply ne_of_gt
    have : (2 * (cubeEdgeCount d : ℝ)) < M d := by exact_mod_cast he
    linarith
  rw [layerExcess, 𝒷            (he.le.trans hMN), 𝒷            he.le]
  push_cast
  change (1 - 2 * (cubeEdgeCount d : ℝ) / ambientEdgeCount d) /
      ((M d : ℝ) / ambientEdgeCount d - 2 * (cubeEdgeCount d : ℝ) / ambientEdgeCount d) - 1 = _
  rw [← sub_div, show (1 : ℝ) - 2 * (cubeEdgeCount d : ℝ) / ambientEdgeCount d =
    ((ambientEdgeCount d : ℝ) - 2 * (cubeEdgeCount d : ℝ)) / ambientEdgeCount d by
      rw [sub_div, div_self hN], div_div_div_cancel_right₀ hN]

end OMA578Riordan

namespace OMA578Riordan

open Filter
open scoped Topology

theorem layerExcess_nonneg {M : ℕ → ℕ} {d : ℕ}
    (he : 2 * cubeEdgeCount d < M d) (hMN : M d ≤ ambientEdgeCount d) :
    0 ≤ layerExcess M d := by
  unfold layerExcess
  rw [sub_nonneg, le_div_iff₀ (by exact_mod_cast (𝒾                 he)), one_mul]
  exact_mod_cast (𝓣                    hMN (2 * cubeEdgeCount d))

theorem layerBackground_identity {M : ℕ → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (he : 2 * cubeEdgeCount d < M d) (hMN : M d ≤ ambientEdgeCount d) :
    layerBackground M d =
      layerExcess M d * (d : ℝ) ^ 2 / 2 *
        ((1 - 2 * (cubeEdgeCount d : ℝ) / M d) / (1 - 1 / ((2 ^ d : ℕ) : ℝ))) := by
  have hM : (0 : ℝ) < M d := by exact_mod_cast (show 0 < M d by omega)
  have hN : (0 : ℝ) < ambientEdgeCount d := by exact_mod_cast (show 0 < ambientEdgeCount d by omega)
  have he' : (2 * (cubeEdgeCount d : ℝ)) < M d := by exact_mod_cast he
  have hsub := sub_pos.mpr he'
  have hn : (1 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by
    exact_mod_cast (show (1 : ℕ) < 2 ^ d from 𝓸              (by omega) (by decide))
  have hn0 := zero_lt_one.trans hn
  have hdiff := sub_pos.mpr hn
  have hA : layerExcess M d * (1 - 2 * (cubeEdgeCount d : ℝ) / M d) =
      ((ambientEdgeCount d : ℝ) - M d) / M d := by
    rw [layerExcess, 𝒷            (he.le.trans hMN), 𝒷            he.le]
    push_cast
    field_simp [hM.ne', hsub.ne']
    <;> ring
  have hscale : (cubeEdgeCount d : ℝ) ^ 2 / ambientEdgeCount d =
      ((d : ℝ) ^ 2 / 2) / (1 - 1 / ((2 ^ d : ℕ) : ℝ)) := by
    rw [cast_cubeEdgeCount hd, cast_ambientEdgeCount hd]
    field_simp [hn0.ne', hdiff.ne']
  calc
    layerBackground M d =
        ((cubeEdgeCount d : ℝ) ^ 2 / ambientEdgeCount d) *
          (((ambientEdgeCount d : ℝ) - M d) / M d) := by
      rw [layerBackground, 𝒷            hMN]
      ring
    _ = _ := by rw [hscale, ← hA]; ring

theorem isolatedSmallLambda_sub_layerBackground_tendsto_zero
    {M : ℕ → ℕ} {q : ℝ} (hq : 0 < q) (hM : ∀ d, M d ≤ ambientEdgeCount d)
    (hr : Tendsto (fun d => (M d : ℝ) / ambientEdgeCount d) atTop (𝓝 q)) :
    Tendsto (fun d => isolatedSmallLambda d (layerExcess M d) (d ^ 4) -
      layerBackground M d) atTop (𝓝 0) := by
  let t (d : ℕ) : ℝ := (d : ℝ) ^ 4 / ((2 ^ d : ℕ) : ℝ)
  let v (d : ℕ) : ℝ := 1 / ((2 ^ d : ℕ) : ℝ)
  let w (d : ℕ) : ℝ := 2 * (cubeEdgeCount d : ℝ) / M d
  have ht : Tendsto t atTop (𝓝 0) := polynomial_div_two_pow_tendsto_zero 4
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa [v] using polynomial_div_two_pow_tendsto_zero 0
  have ht6 : Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * t d) atTop (𝓝 0) := by
    convert polynomial_div_two_pow_tendsto_zero 6 using 1
    funext d
    dsimp [t]
    ring
  have hv2 : Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * v d) atTop (𝓝 0) := by
    simpa [v, div_eq_mul_inv] using polynomial_div_two_pow_tendsto_zero 2
  have hw2 : Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * w d) atTop (𝓝 0) := by
    have h := (weightedCubeDensity_tendsto_zero 2).div hr hq.ne'
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [layer_admissible_eventually hq hM hr] with d hd
    have hN : (ambientEdgeCount d : ℝ) ≠ 0 := by
      exact_mod_cast (show ambientEdgeCount d ≠ 0 by omega)
    have hM0 : (M d : ℝ) ≠ 0 := by exact_mod_cast (show M d ≠ 0 by omega)
    change ((d : ℝ) ^ 2 * (2 * (cubeEdgeCount d : ℝ) / ambientEdgeCount d)) /
      ((M d : ℝ) / ambientEdgeCount d) =
      (d : ℝ) ^ 2 * (2 * (cubeEdgeCount d : ℝ) / M d)
    field_simp [hN, hM0] <;> ring
  have htden : Tendsto (fun d => (1 - t d) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).pow 2
  have hvden : Tendsto (fun d => 1 - v d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hv
  have hfirst : Tendsto (fun d : ℕ => ((d : ℝ) ^ 2 * t d) * (2 - t d) /
      (1 - t d) ^ 2) atTop (𝓝 0) := by
    have h := (ht6.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub ht)).div
      htden (by norm_num : (1 : ℝ) ≠ 0)
    simpa [Pi.div_def] using h
  have hsecond : Tendsto (fun d : ℕ => ((d : ℝ) ^ 2 * w d - (d : ℝ) ^ 2 * v d) /
      (1 - v d)) atTop (𝓝 0) := by
    have h := (hw2.sub hv2).div hvden (by norm_num : (1 : ℝ) ≠ 0)
    simpa [Pi.div_def] using h
  have h := ((layerExcess_tendsto hq hM hr).div_const 2).mul (hfirst.add hsecond)
  simp only [add_zero, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1, cutoff_lt_two_pow_eventually,
    layer_admissible_eventually hq hM hr] with d hd hcut hbounds
  have hn : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
  have hdiff : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) - (d : ℝ) ^ 4 := by
    exact sub_pos.mpr (by exact_mod_cast hcut)
  have ht0 : 0 < 1 - t d := by
    change 0 < 1 - (d : ℝ) ^ 4 / ((2 ^ d : ℕ) : ℝ)
    rw [sub_pos, div_lt_one hn]
    exact_mod_cast hcut
  have hv0 : 0 < 1 - v d := by
    change 0 < 1 - 1 / ((2 ^ d : ℕ) : ℝ)
    rw [sub_pos, div_lt_one hn]
    exact_mod_cast (show (1 : ℕ) < 2 ^ d from 𝓸              (by omega) (by decide))
  have hnorm : ((2 ^ d : ℕ) : ℝ) / (((2 ^ d : ℕ) : ℝ) - (d : ℝ) ^ 4) =
      1 / (1 - t d) := by
    dsimp [t]
    field_simp [hn.ne', hdiff.ne'] <;> ring
  rw [isolatedSmallLambda, 𝒷            hcut.le,
    show ((d ^ 4 : ℕ) : ℝ) = (d : ℝ) ^ 4 by push_cast <;> rfl, hnorm,
    layerBackground_identity hd hbounds.1 hbounds.2]
  change _ = layerExcess M d * (d : ℝ) ^ 2 / 2 * (1 / (1 - t d)) ^ 2 -
    layerExcess M d * (d : ℝ) ^ 2 / 2 * ((1 - w d) / (1 - v d))
  field_simp [ht0.ne', hv0.ne']
  <;> ring

end OMA578Riordan

namespace OMA578Riordan

open Filter
open scoped BigOperators Topology

theorem coreDecay_tendsto_zero {cMax : ℝ} (hC : 1 ≤ cMax) (hC4 : cMax < 4) :
    Tendsto (coreDecay cMax) atTop (𝓝 0) := by
  have hs : 𝓇         cMax < 2 := by
    exact (𝕵             (by norm_num : (0 : ℝ) < 2)).2 (by linarith)
  have hbase : ‖𝓇         cMax / 2‖ < 1 := by
    rw [𝖀               , abs_of_nonneg (by positivity), div_lt_one (by norm_num)]
    exact hs
  have h := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt
    (R := ℝ) 6 (r₁ := 𝓇         cMax / 2) (r₂ := 1) hbase
  have h' : Tendsto (fun d : ℕ => (d : ℝ) ^ 6 * (𝓇         cMax / 2) ^ d)
      atTop (𝓝 0) := by
    simpa using h.tendsto_div_nhds_zero
  convert h'.const_mul ((162 : ℝ) ^ 2 * (𝓇         cMax) ^ 4) using 1
  · funext d
    unfold coreDecay
    push_cast
    rw [pow_add, div_pow]
    ring
  · ring

theorem overlapTail_tendsto_zero {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    {k : ℕ} (hk : 0 < k) {x : ℕ → ℝ}
    (hx : ∀ᶠ d : ℕ in atTop, x d ≤ 243 * (d : ℝ) ^ 2) :
    Tendsto (fun d => b ^ (d ^ 4 / k) * 𝒰        (x d)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (geometric_cubic_mul_exp_quadratic_tendsto_zero hb hb' 243)
    (Eventually.of_forall fun d => by positivity) ?_
  filter_upwards [eventually_ge_atTop k, hx] with d hd hx'
  exact mul_le_mul
    (pow_le_pow_of_le_one hb.le hb'.le (cube_le_fourth_div hk hd))
    (𝔜.mpr               hx') (𝓫            _).le (pow_nonneg hb.le _)

noncomputable def momentEnvelope (M : ℕ → ℕ) (cMax : ℝ) (d : ℕ) : ℝ :=
  4 * (((2 : ℝ) / 3) ^ (d ^ 4 / 6) *
      𝒰        (universalIsolatedLambda d (layerExcess M d) - layerBackground M d)) +
    ((1 + 4 * coreDecay cMax d) *
      𝒰        (isolatedSmallLambda d (layerExcess M d) (d ^ 4) - layerBackground M d) +
    2 * (((1 : ℝ) / 2) ^ (d ^ 4 / 4) *
      𝒰        (2 * universalIsolatedLambda d (layerExcess M d) - layerBackground M d)))

theorem momentEnvelope_tendsto_one {M : ℕ → ℕ} {q cMax : ℝ} (hq : 0 < q)
    (hM : ∀ d, M d ≤ ambientEdgeCount d)
    (hr : Tendsto (fun d => (M d : ℝ) / ambientEdgeCount d) atTop (𝓝 q))
    (hC : 1 ≤ cMax) (hC4 : cMax < 4)
    (ha : ∀ᶠ d in atTop, 1 + layerExcess M d ≤ cMax) :
    Tendsto (momentEnvelope M cMax) atTop (𝓝 1) := by
  have hB (d : ℕ) : 0 ≤ layerBackground M d := by unfold layerBackground; positivity
  have hU : ∀ᶠ d in atTop, layerExcess M d ≤ 3 := by
    filter_upwards [ha] with d hd
    linarith
  have hbig : Tendsto (fun d => ((2 : ℝ) / 3) ^ (d ^ 4 / 6) *
      𝒰        (universalIsolatedLambda d (layerExcess M d) - layerBackground M d))
      atTop (𝓝 0) := by
    apply overlapTail_tendsto_zero (b := (2 : ℝ) / 3)
      (by norm_num) (by norm_num) (k := 6) (by decide)
    filter_upwards [hU] with d hd
    unfold universalIsolatedLambda
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (d : ℝ)), hB d, sq_nonneg (d : ℝ)]
  have hiso : Tendsto (fun d => ((1 : ℝ) / 2) ^ (d ^ 4 / 4) *
      𝒰        (2 * universalIsolatedLambda d (layerExcess M d) - layerBackground M d))
      atTop (𝓝 0) := by
    apply overlapTail_tendsto_zero (b := (1 : ℝ) / 2)
      (by norm_num) (by norm_num) (k := 4) (by decide)
    filter_upwards [hU] with d hd
    unfold universalIsolatedLambda
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (d : ℝ)), hB d]
  have hcore : Tendsto (fun d => 1 + 4 * coreDecay cMax d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((coreDecay_tendsto_zero hC hC4).const_mul 4)
  have hlead : Tendsto (fun d => 𝒰        (isolatedSmallLambda d
      (layerExcess M d) (d ^ 4) - layerBackground M d)) atTop (𝓝 1) := by
    simpa only [𝓿                , 𝖄            ] using
      (𝖇.tendsto                   0).comp
        (isolatedSmallLambda_sub_layerBackground_tendsto_zero hq hM hr)
  unfold momentEnvelope
  simpa only [mul_zero, one_mul, zero_add, add_zero] using
    (hbig.const_mul 4).add ((hcore.mul hlead).add (hiso.const_mul 2))

theorem fixedMomentRatio_le_envelope_eventually {M : ℕ → ℕ} {q cMax : ℝ} (hq : 0 < q)
    (hM : ∀ d, M d ≤ ambientEdgeCount d)
    (hr : Tendsto (fun d => (M d : ℝ) / ambientEdgeCount d) atTop (𝓝 q))
    (hC : 1 ≤ cMax) (hC4 : cMax < 4)
    (hCa : ∀ᶠ d in atTop, 1 + layerExcess M d ≤ cMax) :
    ∀ᶠ d in atTop, fixedMomentRatio d (M d) ≤ momentEnvelope M cMax d := by
  have hdecay := (coreDecay_tendsto_zero hC hC4).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [eventually_ge_atTop 1, layer_admissible_eventually hq hM hr,
    hCa, cutoff_lt_two_pow_eventually, hdecay] with d hd hbounds hc hcut hb
  obtain ⟨heM, hMN⟩ := hbounds
  have he : 0 < cubeEdgeCount d := by
    unfold cubeEdgeCount
    exact 𝔨           (by omega) (pow_pos (by decide) _)
  have ha := layerExcess_nonneg heM hMN
  have hoverlap := overlapAverage_le_three_terms d (d ^ 4) hd ha hc hcut hb
  have hratio : fixedMomentRatio d (M d) ≤
      backgroundProbability (ambientEdgeCount d) (M d) (cubeEdgeCount d) *
        overlapAverage d (1 + layerExcess M d) := by
    have h := fixedMomentRatio_le_background_mul_overlapAverage d (M d) he heM hMN
    have hadd : 1 + layerExcess M d =
        (((ambientEdgeCount d - 2 * cubeEdgeCount d : ℕ) : ℝ) /
          (M d - 2 * cubeEdgeCount d : ℕ)) := by unfold layerExcess; ring
    rwa [hadd]
  have hbg : backgroundProbability (ambientEdgeCount d) (M d) (cubeEdgeCount d) ≤
      𝒰        (-layerBackground M d) := by
    rw [backgroundProbability_eq_product heM.le hMN]
    exact backgroundProduct_le_exp he heM.le hMN
  have hoverlap0 : 0 ≤ overlapAverage d (1 + layerExcess M d) :=
    overlapAverage_nonneg (by linarith)
  refine hratio.trans ((mul_le_mul_of_nonneg_right hbg hoverlap0).trans ?_)
  have h := mul_le_mul_of_nonneg_left hoverlap (𝓫            (-layerBackground M d)).le
  refine h.trans_eq ?_
  unfold momentEnvelope
  simp only [sub_eq_add_neg, 𝔡           ]
  ring

theorem fixedLayer_moments_pos (d L : ℕ)
    (he : cubeEdgeCount d ≤ L) (hLN : L ≤ ambientEdgeCount d) :
    0 < (fixedEdgeSamples d L).card ∧
    0 < (∑ S ∈ fixedEdgeSamples d L, (copyMultiplicity d S : ℝ)) ∧
    0 < (∑ S ∈ fixedEdgeSamples d L, (copyMultiplicity d S : ℝ) ^ 2) := by
  have hcard : 0 < (fixedEdgeSamples d L).card := by
    rw [card_fixedEdgeSamples]
    exact 𝓌              hLN
  have hN : L - cubeEdgeCount d ≤ ambientEdgeCount d - cubeEdgeCount d :=
    𝓣                    hLN _
  have hsum : 0 < ∑ S ∈ fixedEdgeSamples d L, copyMultiplicity d S := by
    rw [sum_copyMultiplicity d L he]
    exact 𝔨           𝔏                (𝓌              hN)
  have hfirst : 0 < ∑ S ∈ fixedEdgeSamples d L, (copyMultiplicity d S : ℝ) := by
    exact_mod_cast hsum
  have hcs := sq_sum_le_card_mul_sum_sq (s := fixedEdgeSamples d L)
    (f := fun S => (copyMultiplicity d S : ℝ))
  exact ⟨hcard, hfirst, pos_of_mul_pos_right ((sq_pos_of_pos hfirst).trans_le hcs)
    (𝓂               _)⟩

theorem fixedSuccessProbability_densityLayer_tendsto_one {q : ℝ}
    (hq : 1 / 4 < q) (hq1 : q ≤ 1) :
    Tendsto (fun d => fixedSuccessProbability d (densityLayer q d)) atTop (𝓝 1) := by
  have hq0 : 0 < q := by linarith
  have hq4 : 1 / q < 4 := (div_lt_iff₀ hq0).2 (by linarith)
  obtain ⟨cMax, hqC, hC4⟩ := exists_between hq4
  have hC : 1 ≤ cMax := ((le_div_iff₀ hq0).2 (by simpa using hq1)).trans hqC.le
  have hM := densityLayer_le hq1
  have hr := densityLayer_ratio_tendsto hq0.le
  have ha : ∀ᶠ d in atTop, 1 + layerExcess (densityLayer q) d ≤ cMax := by
    filter_upwards [(layerExcess_tendsto hq0 hM hr).eventually
      (eventually_le_nhds (show 1 / q - 1 < cMax - 1 by linarith))] with d hd
    linarith
  have hpos : ∀ᶠ d in atTop,
      0 < (fixedEdgeSamples d (densityLayer q d)).card ∧
      0 < (∑ S ∈ fixedEdgeSamples d (densityLayer q d), (copyMultiplicity d S : ℝ)) ∧
      0 < (∑ S ∈ fixedEdgeSamples d (densityLayer q d), (copyMultiplicity d S : ℝ) ^ 2) := by
    filter_upwards [layer_admissible_eventually hq0 hM hr] with d hd
    exact fixedLayer_moments_pos d _ (by omega) hd.2
  have hratio : Tendsto (fun d => fixedMomentRatio d (densityLayer q d)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (momentEnvelope_tendsto_one hq0 hM hr hC hC4 ha)
      (hpos.mono fun d hd => one_le_fixedMomentRatio d _ hd.2.1)
      (fixedMomentRatio_le_envelope_eventually hq0 hM hr hC hC4 ha)
  have hinv : Tendsto (fun d => 1 / fixedMomentRatio d (densityLayer q d)) atTop (𝓝 1) := by
    simpa [one_div] using hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
    (hpos.mono fun d hd => one_div_fixedMomentRatio_le_fixedSuccessProbability d _
      hd.1 hd.2.1 hd.2.2)
    (hpos.mono fun d hd => fixedSuccessProbability_le_one d _ hd.1)

end OMA578Riordan

namespace OMA578RiordanBridge

open Filter unitInterval
open scoped BigOperators Topology

noncomputable def edgeWeight (p : I) (N k : ℕ) : ℝ :=
  (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k)

noncomputable def layerMass (p : I) (N k : ℕ) : ℝ :=
  (N.choose k : ℝ) * edgeWeight p N k

theorem edgeWeight_nonneg (p : I) (N k : ℕ) : 0 ≤ edgeWeight p N k :=
  mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)

theorem layerMass_nonneg (p : I) (N k : ℕ) : 0 ≤ layerMass p N k :=
  mul_nonneg (𝓂               _) (edgeWeight_nonneg p N k)

theorem layerMass_generating (p : I) (N : ℕ) (t : ℝ) :
    (∑ k ∈ 𝒞            (N + 1), layerMass p N k * t ^ k) =
      ((p : ℝ) * t + (1 - (p : ℝ))) ^ N := by
  rw [add_pow]
  apply 𝒢                rfl
  intro k hk
  rw [layerMass, edgeWeight, mul_pow]
  ring

theorem layerMass_sum (p : I) (N : ℕ) :
    (∑ k ∈ 𝒞            (N + 1), layerMass p N k) = 1 := by
  simpa using layerMass_generating p N 1

/-- A tilt below 1 with a strict exponential separation at density q. -/
theorem exists_binomial_tilt (p : I) {q : ℝ} (hq : 0 < q) (hqp : q < p) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (p : ℝ) * t + (1 - (p : ℝ)) < t ^ q := by
  have hp : 0 < (p : ℝ) := hq.trans hqp
  obtain ⟨t, htq, ht1⟩ := exists_between ((div_lt_one hp).2 hqp)
  have ht0 : 0 < t := (div_pos hq hp).trans htq
  have hqtp : q / t < (p : ℝ) := by
    apply (div_lt_iff₀ ht0).2
    have h := (div_lt_iff₀ hp).1 htq
    simpa [mul_comm] using h
  have hlog : 1 - t⁻¹ ≤ 𝓠        t := by
    have h := 𝖂                          (inv_pos.mpr ht0)
    rw [𝖃           ] at h
    linarith
  refine ⟨t, ht0, ht1, ?_⟩
  calc
    (p : ℝ) * t + (1 - (p : ℝ)) < 1 - (q / t) * (1 - t) := by
      nlinarith [mul_pos (sub_pos.mpr hqtp) (sub_pos.mpr ht1)]
    _ = 1 + q * (1 - t⁻¹) := by field_simp; ring
    _ ≤ 1 + q * 𝓠        t := by gcongr
    _ ≤ t ^ q := by
      rw [𝕼                    ht0, mul_comm q]
      linarith [𝖈                   (𝓠        t * q)]

theorem binomial_lowerTail_tendsto_zero (p : I) {q : ℝ} (hq : 0 < q) (hqp : q < p) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ 𝒞            ⌊q * (N : ℝ)⌋₊, layerMass p N k) atTop (𝓝 0) := by
  obtain ⟨t, ht0, ht1, htq⟩ := exists_binomial_tilt p hq hqp
  let b : ℝ := (p : ℝ) * t + (1 - (p : ℝ))
  have hb : 0 ≤ b := add_nonneg (mul_nonneg p.2.1 ht0.le) (sub_nonneg.mpr p.2.2)
  have hrpow : 0 < t ^ q := 𝕸                    ht0 q
  have hR : Tendsto (fun N : ℕ => (b / t ^ q) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hrpow.le) ((div_lt_one hrpow).2 htq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (Eventually.of_forall fun N => 𝔸                 fun k _ => layerMass_nonneg p N k)
    (Eventually.of_forall fun N => ?_)
  have hM : ⌊q * (N : ℝ)⌋₊ ≤ N :=
    𝔔                  (by nlinarith [hqp.le.trans p.2.2, 𝓂               (α := ℝ) N])
  rw [div_pow, le_div_iff₀ (pow_pos hrpow _), 𝓙             ]
  calc
    (∑ k ∈ 𝒞            ⌊q * (N : ℝ)⌋₊, layerMass p N k * (t ^ q) ^ N) ≤
        ∑ k ∈ 𝒞            ⌊q * (N : ℝ)⌋₊, layerMass p N k * t ^ k := by
      apply 𝒩                
      intro k hk
      have hkq : (k : ℝ) ≤ q * N :=
        (Nat.cast_le.mpr (𝒯.mp                hk).le).trans (𝔢            (by positivity))
      apply mul_le_mul_of_nonneg_left _ (layerMass_nonneg p N k)
      rw [← 𝕺                     ht0.le, ← 𝕹                 t k]
      exact 𝕻                                ht0 ht1.le hkq
    _ ≤ ∑ k ∈ 𝒞            (N + 1), layerMass p N k * t ^ k :=
      𝒻                                    
        (𝕐                 (hM.trans (Nat.le_succ N)))
        (fun k _ _ => mul_nonneg (layerMass_nonneg p N k) (pow_nonneg ht0.le _))
    _ = b ^ N := layerMass_generating p N t

end OMA578RiordanBridge

namespace OMA578RiordanBridge

open OMA578Riordan Filter MeasureTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal Topology

theorem ncard_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card :=
  𝓴                           G.edgeSet

theorem finiteEdges_eq_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] : finiteEdges G = G.edgeFinset := by
  classical
  ext e
  simp only [finiteEdges, 𝒜                , allEdges, mem_edgeFinset]
  exact ⟨And.right, fun h => ⟨edgeSet_mono le_top h, h⟩⟩

theorem singleton_real_eq (d : ℕ) (p : I) (G : SimpleGraph (Fin d → Bool)) :
    (binomialRandom (Fin d → Bool) p).real {G} =
      edgeWeight p (ambientEdgeCount d) G.edgeSet.ncard := by
  have hcard : 𝓈        (Fin d → Bool) = 2 ^ d := by
    rw [𝒳                       ]
    simp
  rw [measureReal_def, binomialRandom_singleton, hcard, edgeWeight, ambientEdgeCount,
    𝔲                 , 𝔃                 , 𝔃                 ]
  change (p : ℝ) ^ G.edgeSet.ncard * (σ p : ℝ) ^ ((2 ^ d).choose 2 - G.edgeSet.ncard) = _
  rw [coe_symm_eq]

theorem graphLayer_card (d k : ℕ) (P : SimpleGraph (CubeVertex d) → Prop)
    [DecidablePred P] :
    (𝒦.filter           (fun G : SimpleGraph (Fin d → Bool) =>
      P ((bitEquiv d).simpleGraph G) ∧ G.edgeSet.ncard = k)).card =
      ((fixedEdgeSamples d k).filter (fun S => P (graphOfEdges S))).card := by
  classical
  let E := (bitEquiv d).simpleGraph
  let f (G : SimpleGraph (Fin d → Bool)) := finiteEdges (E G)
  let g (S : Finset (Sym2 (CubeVertex d))) := E.symm (graphOfEdges S)
  have hcard (G : SimpleGraph (Fin d → Bool)) : (f G).card = G.edgeSet.ncard := by
    change (finiteEdges (E G)).card = G.edgeSet.ncard
    rw [ncard_eq_card_edgeFinset, finiteEdges_eq_edgeFinset]
    exact (transportIso (bitEquiv d) G).card_edgeFinset_eq.symm
  have hleft (G) : g (f G) = G := by
    dsimp [g, f]
    rw [graphOfEdges_finiteEdges, Equiv.symm_apply_apply]
  have hright {S} (hS : S ⊆ allEdges (CubeVertex d)) : f (g S) = S := by
    dsimp [g, f]
    rw [Equiv.apply_symm_apply, finiteEdges_graphOfEdges hS]
  refine 𝕮                (fun G _ => f G) (fun S _ => g S) ?_ ?_
    (fun G _ => hleft G) (fun S hS => hright ?_)
  · intro G hG
    have h := (𝒜.mp                 hG).2
    apply 𝒜.mpr                
    constructor
    · rw [fixedEdgeSamples, 𝒶                      , hcard]
      exact ⟨finiteEdges_subset_allEdges (E G), h.2⟩
    · simpa [f, E, graphOfEdges_finiteEdges] using h.1
  · intro S hS
    obtain ⟨hS, hP⟩ := 𝒜.mp                 hS
    rw [fixedEdgeSamples, 𝒶                      ] at hS
    refine 𝒜.mpr                 ⟨𝒴               _, ?_, ?_⟩
    · change P (E (g S))
      simpa only [g, Equiv.apply_symm_apply] using hP
    · rw [← hcard, hright hS.1]
      exact hS.2
  · exact (𝒶.mp                       (𝒜.mp                 hS).1).1

theorem weighted_graph_measure (d : ℕ) (p : I) (P : SimpleGraph (CubeVertex d) → Prop)
    [DecidablePred P] :
    (binomialRandom (Fin d → Bool) p).real {G | P ((bitEquiv d).simpleGraph G)} =
      ∑ k ∈ 𝒞            (ambientEdgeCount d + 1),
        (((fixedEdgeSamples d k).filter (fun S => P (graphOfEdges S))).card : ℝ) *
          edgeWeight p (ambientEdgeCount d) k := by
  classical
  let μ := binomialRandom (Fin d → Bool) p
  let A := 𝒦.filter           (fun G : SimpleGraph (Fin d → Bool) => P ((bitEquiv d).simpleGraph G))
  let N := ambientEdgeCount d
  let k (G : SimpleGraph (Fin d → Bool)) := G.edgeSet.ncard
  have hA : {G | P ((bitEquiv d).simpleGraph G)} = (A : Set (SimpleGraph (Fin d → Bool))) := by
    ext G
    simp [A]
  have hk : ∀ G ∈ A, k G ∈ 𝒞            (N + 1) := by
    intro G _
    rw [𝒯               , 𝔞              ]
    change G.edgeSet.ncard ≤ N
    rw [ncard_eq_card_edgeFinset]
    simpa [N, ambientEdgeCount] using G.card_edgeFinset_le_card_choose_two
  change μ.real _ = _
  rw [hA, measureReal_def, ← sum_measure_singleton, 𝔱                  (fun G _ => by simp)]
  change (∑ G ∈ A, μ.real {G}) = _
  simp_rw [show ∀ G, μ.real {G} = edgeWeight p N (k G) from singleton_real_eq d p]
  rw [← 𝓋                               hk]
  apply 𝒢                rfl
  intro L hL
  calc
    (∑ G ∈ A.filter (fun G => k G = L), edgeWeight p N (k G)) =
        ((A.filter (fun G => k G = L)).card : ℝ) * edgeWeight p N L := by
      rw [← nsmul_eq_mul, ← 𝓗               ]
      apply 𝒢                rfl
      intro G hG
      rw [(𝒜.mp                 hG).2]
    _ = _ := by
      have hc : (A.filter (fun G => k G = L)).card =
          ((fixedEdgeSamples d L).filter (fun S => P (graphOfEdges S))).card := by
        simpa only [A, k, 𝕡                   ] using graphLayer_card d L P
      rw [hc]

theorem fixed_mul_highMass_le (d : ℕ) (p : I) (M : ℕ) (hM : M ≤ ambientEdgeCount d) :
    fixedSuccessProbability d M *
      (1 - ∑ k ∈ 𝒞            M, layerMass p (ambientEdgeCount d) k) ≤
      (binomialRandom (Fin d → Bool) p).real {G | hypercube d ⊑ G} := by
  classical
  let N := ambientEdgeCount d
  have htypes : {G | hypercube d ⊑ G} =
      {G | cubeGraph d ⊑ (bitEquiv d).simpleGraph G} := by
    ext G
    exact contained_iff d G
  rw [htypes, weighted_graph_measure d p (fun H => cubeGraph d ⊑ H)]
  change fixedSuccessProbability d M * (1 - ∑ k ∈ 𝒞            M, layerMass p N k) ≤
    ∑ k ∈ 𝒞            (N + 1), (fixedSuccessCount d k : ℝ) * edgeWeight p N k
  have hsplit : (∑ k ∈ (𝒞            (N + 1)).filter (fun k => M ≤ k), layerMass p N k) +
      (∑ k ∈ 𝒞            M, layerMass p N k) = 1 := by
    have heq : (𝒞            (N + 1)).filter (fun k => ¬ M ≤ k) = 𝒞            M := by
      ext k
      simp only [𝒜                , 𝒯               , not_le]
      omega
    rw [← heq, 𝓁                                   , layerMass_sum]
  rw [← hsplit, add_sub_cancel_right, 𝒽             ]
  calc
    (∑ k ∈ (𝒞            (N + 1)).filter (fun k => M ≤ k),
        fixedSuccessProbability d M * layerMass p N k) ≤
      ∑ k ∈ (𝒞            (N + 1)).filter (fun k => M ≤ k),
        (fixedSuccessCount d k : ℝ) * edgeWeight p N k := by
      apply 𝒩                
      intro k hk
      have hMk := (𝒜.mp                 hk).2
      have hkN : k ≤ N := by have := 𝒯.mp                (𝒜.mp                 hk).1; omega
      have hchoose : (0 : ℝ) < N.choose k := by exact_mod_cast 𝓌              hkN
      have heq : fixedSuccessProbability d k * (N.choose k : ℝ) = fixedSuccessCount d k := by
        rw [fixedSuccessProbability, card_fixedEdgeSamples]
        exact div_mul_cancel₀ _ hchoose.ne'
      rw [layerMass, ← mul_assoc, ← heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (fixedSuccessProbability_mono d hMk hkN) hchoose.le)
        (edgeWeight_nonneg p N k)
    _ ≤ _ := 𝒻                                     (𝒿                    _ _)
      (fun k _ _ => mul_nonneg (𝓂               _) (edgeWeight_nonneg p N k))

end OMA578RiordanBridge

open scoped BigOperators

-- Credit: @MrSeizy
theorem OMA.solution : type_of% @Erdos578.erdos_578.variants.riordan := by
  intro p hp
  obtain ⟨q, hq, hqp⟩ := exists_between hp
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := hqp.le.trans p.2.2
  let prob (d : ℕ) : ℝ :=
    (SimpleGraph.binomialRandom (Fin d → Bool) p).real
      {G | (SimpleGraph.hypercube d).IsContained G}
  have hN : 𝓲              OMA578Riordan.ambientEdgeCount 𝓧            𝓧            :=
    tendsto_natCast_atTop_iff.mp OMA578Riordan.ambientEdgeCount_atTop
  have htail := (OMA578RiordanBridge.binomial_lowerTail_tendsto_zero p hq0 hqp).comp hN
  have hlo := (OMA578Riordan.fixedSuccessProbability_densityLayer_tendsto_one hq hq1).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub htail)
  have hprob : 𝓲              prob 𝓧            (nhds 1) := by
    have hlo' : 𝓲              (fun d =>
        OMA578Riordan.fixedSuccessProbability d (OMA578Riordan.densityLayer q d) *
          (1 - ∑ k ∈ 𝒞            (OMA578Riordan.densityLayer q d),
            OMA578RiordanBridge.layerMass p (OMA578Riordan.ambientEdgeCount d) k))
        𝓧            (nhds 1) := by
      simpa [OMA578Riordan.densityLayer, 𝓿                ] using hlo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' tendsto_const_nhds
      (𝓛                           fun d =>
        OMA578RiordanBridge.fixed_mul_highMass_le d p _ (OMA578Riordan.densityLayer_le hq1 d))
      (𝓛                           fun d => 𝔤                               )
  rw [← 𝔵                 ]
  refine (𝔳                      hprob).congr (fun d => ?_)
  dsimp [prob, 𝔥                            ]
  exact 𝔴                     (𝔣                            _ _)
