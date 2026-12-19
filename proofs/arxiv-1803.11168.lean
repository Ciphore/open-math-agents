import OMAStatements.S_arxiv_1803_11168
import Mathlib
open Complex renaming normSq_eq_conj_mul_self → 𝓇,normSq → 𝓈,ofReal_injective → 𝔅,normSq_nonneg → 𝔏,star_def → 𝕒,ofReal_sum → 𝕓,ofReal_natCast → 𝕔,ofReal → 𝕕,normSq_zero → 𝕖,normSq_pos → 𝕗
open Finite renaming injective_iff_bijective → 𝓓
open Finset renaming sum_congr → 𝒞,univ → 𝒢,mem_univ → 𝒥,mem_filter → 𝒦,prod_mul_distrib → 𝒪,sum_add_distrib → 𝒯,mul_sum → 𝒰,sum_eq_single → 𝒱,prod_congr → 𝒵,card_univ → 𝒶,mem_image → 𝒷,sum_comm → 𝒸,prod_eq_zero → 𝒹,sum_const → 𝒻,sum_eq_zero → 𝒽,card_le_card → 𝒿,card_pos → 𝓀,sum_mul → 𝓅,subset_univ → 𝓆,mem_biUnion → 𝓊,card_filter → 𝓏,mem_image_of_mem → 𝓐,card_image_of_injective → 𝓒,mem_singleton → 𝓗,disjoint_left → 𝓘,sum_le_sum_of_subset → 𝓚,sum_eq_sum_iff_of_le → 𝓛,mem_finsuppAntidiag → 𝓠,sum_le_sum → 𝓦,sum_insert → 𝓧,card_biUnion_le → 𝓫,sum_const_zero → 𝓯,prod_univ_sum → 𝓰,card_filter_add_card_filter_not → 𝓱,Ioi → 𝓵,sum_filter → 𝓸,mem_insert → 𝓹,card_compl → 𝓺,mem_union → 𝓽,eq_of_subset_of_card_le → 𝓿,card_union_of_disjoint → 𝔀,card_add_card_compl → 𝔂,filter_true_of_mem → 𝔄,range → 𝔊,card_image_iff → 𝔓,single_le_sum → 𝔔,filter_subset → 𝔖,card_image_le → 𝔗,sum_subtype → 𝔘,prod_insert → 𝔙,prod_eq_one → 𝔚,card_le_one → 𝔛,card_eq_one → 𝔜,sum_subset → 𝔤,prod_union → 𝔥,prod_const → 𝔦,sum_union → 𝔧,mem_sdiff → 𝔨,mem_compl → 𝔩,card_bij → 𝔪,mem_coe → 𝔬,mem_Ioi → 𝔭,mem_Iio → 𝔮,Iio → 𝔱,union_compl → 𝕹,union_comm → 𝕺,sum_sub_distrib → 𝕻,sum_singleton → 𝕼,sum_range_reflect → 𝕽,sum_pos' → 𝕾,sum_pair → 𝕿,sum_nonneg → 𝖀,sum_mul_sum → 𝖁,sum_le_sum_of_subset_of_nonneg → 𝖂,sum_image → 𝖃,sum_eq_zero_iff → 𝖄,sum_apply → 𝖅,sum_add_sum_compl → 𝖆,prod_pow_eq_pow_sum → 𝖇,prod_image → 𝖈,prod_filter_mul_prod_filter_not → 𝖉,prod_eq_single → 𝖊,prod_empty → 𝖋,prod_comm' → 𝖌,not_nonempty_iff_eq_empty → 𝖍,ne_of_mem_erase → 𝖎,mul_prod_erase → 𝖏,mem_range → 𝖐,mem_erase → 𝖑,induction_on → 𝖒,exists_mem_notMem_of_card_lt_card → 𝖓,eq_univ_of_card → 𝖔,card_sdiff_of_subset → 𝖕,card_ne_zero → 𝖖,card_le_univ → 𝖗,card_le_two → 𝖘,card_le_card_of_injOn → 𝖙,card_insert_of_notMem → 𝖚,card_erase_of_mem → 𝖛,card_eq_sum_card_fiberwise → 𝖜,add_sum_erase → 𝖝
open Fintype renaming card → 𝒜,sum_prod_type → 𝒴,card_le_one_iff_subsingleton → 𝓁,prod_prod_type → 𝓂,card_pos → 𝓋,card_subtype → 𝓖,card_congr → 𝓜,card_perm → 𝓢,piFinset_univ → 𝓭,bijective_iff_injective_and_card → 𝓮,sum_sigma → 𝓶,card_prod → 𝓷,ofFinite → 𝓻,sum_prod_type' → 𝔉,equivFin → 𝔡,card_fin → 𝔢,card_coe → 𝔣,sum_bool → 𝕊,one_lt_card_iff → 𝕌,ofEquiv → 𝕍,exists_ne_of_one_lt_card → 𝕎,card_le_of_injective → 𝕏,card_eq → 𝕐
open Function renaming Injective → 𝒩,Bijective → 𝓳,ne_iff → 𝓼,comp_apply → 𝔒,update_self → 𝕄,update → 𝕆
open Matrix renaming vandermonde → 𝒬,trace → 𝒳,vandermonde_apply → 𝒾,mul_assoc → 𝓃,mul_apply → 𝓉,toLin' → 𝓎,one_apply → 𝓑,single → 𝓔,of_apply → 𝓙,det_vandermonde → 𝓪,of → 𝓲,blockDiagonal'_apply_eq → 𝓾,one_mul → 𝔁,GeneralLinearGroup → 𝔃,trace_toLin'_eq → 𝔎,trace_mul_comm → 𝔐,toLinAlgEquiv' → 𝔑,det_apply' → 𝔟,det_mul → 𝔫,trace_sum → 𝕘,trace_smul → 𝕙,trace_single_eq_of_ne → 𝕚,trace_one → 𝕛,trace_conjTranspose → 𝕜,toLin'_apply → 𝕝,sum_mul → 𝕞,sum_apply → 𝕟,submatrix_apply → 𝕠,smul_apply → 𝕡,single_mul_apply_of_ne → 𝕢,reindex_apply → 𝕣,reindexAlgEquiv → 𝕤,reindex → 𝕥,posSemidef_sum → 𝕦,posSemidef_conjTranspose_mul_self → 𝕧,nonsing_inv_mul → 𝕨,mul_sum → 𝕩,mul_one → 𝕪,mul_nonsing_inv → 𝕫,mulVec_mulVec → 𝕬,isUnit_iff_isUnit_det → 𝕭,diagonal_apply_ne → 𝕮,diagonal → 𝕯,diag_apply → 𝕰,det_vandermonde_ne_zero_iff → 𝕱,det_permute → 𝕲,det_mul_row → 𝕳,det_diagonal → 𝕴,det → 𝕵,blockDiagonal'_apply_ne → 𝕶,blockDiagonal'RingHom → 𝕷,blockDiagonal' → 𝕸
open MvPolynomial renaming aeval → 𝓌,monomial → 𝓨,X → 𝓩,monomial_sum_one → 𝔶,monomial_mul → 𝔷,induction_on' → 𝔸,coeff_sum → 𝔹,coeff_monomial → 𝔾,aeval_C → 𝕀,C_mul_monomial → 𝕁,C → 𝕂
open Nat renaming card_eq_fintype_card → 𝒲,le_of_mul_le_mul_right → 𝓍,card → 𝓣,factorial_succ → 𝓥,le_induction → 𝓬,mul_le_mul_right → 𝓴,mul_lt_mul_of_pos_left → 𝔇,eq_of_mul_eq_mul_right → 𝔈,le_of_mul_le_mul_left → 𝔍,subtype_card → 𝔯,card_congr → 𝔰,lt_or_ge → 𝔲,zero_le → 𝔴,mul_sub → 𝔵,sub_le → 𝕃

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators

section CharTheory
variable {G : Type} [Group G] [Fintype G]

def IsChar (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : G →* 𝔃                         (Fin d) ℂ),
      ∀ g, χ g = 𝒳            (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)

omit [Fintype G] in
lemma isChar_of_matrix {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) :
    IsChar (fun g => 𝒳            (ρ g)) := by
  classical
  let e := 𝔡                ι
  let ρ' : G →* Matrix (Fin (𝒜            ι)) (Fin (𝒜            ι)) ℂ :=
    ((𝕤                      ℂ ℂ e).toAlgHom : _ →* _).comp ρ
  refine ⟨𝒜            ι, ρ'.toHomUnits, fun g => ?_⟩
  simp only [MonoidHom.coe_toHomUnits]
  show 𝒳            (ρ g) = 𝒳            (𝕥              e e (ρ g))
  simp [𝒳           , 𝕣                   , 𝕠                     ]
  exact (Equiv.sum_comp e.symm (fun i => ρ g i i)).symm

omit [Fintype G] in
lemma isChar_of_rep {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : IsChar ρ.character := by
  classical
  let b := Module.finBasis ℂ V
  have := isChar_of_matrix
    (((LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom).comp ρ)
  convert this using 1
  funext g
  exact LinearMap.trace_eq_matrix_trace ℂ b (ρ g)

omit [Fintype G] in
lemma IsChar.exists_rep {χ : G → ℂ} (h : IsChar χ) :
    ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)), ρ.character = χ := by
  obtain ⟨d, ρ, hρ⟩ := h
  refine ⟨d, ((𝔑                     : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] _).toAlgHom : _ →* _).comp
    ((Units.coeHom _).comp ρ), ?_⟩
  funext g
  rw [hρ]
  exact 𝔎                      _

open scoped ComplexOrder in
/-- `χ (g⁻¹) = conj (χ g)`. -/
lemma IsChar.inv {χ : G → ℂ} (h : IsChar χ) (g : G) : χ g⁻¹ = star (χ g) := by
  classical
  obtain ⟨d, ρ, hρ⟩ := h
  let M : G → Matrix (Fin d) (Fin d) ℂ := fun g => (ρ g : Matrix (Fin d) (Fin d) ℂ)
  have hmul : ∀ a b, M (a * b) = M a * M b := fun a b => by simp [M]
  have hone : M 1 = 1 := by simp [M]
  let P : Matrix (Fin d) (Fin d) ℂ := ∑ a, (M a).conjTranspose * M a
  have hpd : P.PosDef := by
    have h1 : ((M 1).conjTranspose * M 1).PosDef := by
      rw [hone]; simpa using Matrix.PosDef.one
    have : P = (M 1).conjTranspose * M 1 +
        ∑ a ∈ 𝒢.erase           1, (M a).conjTranspose * M a := by
      exact (𝖝                    _ (fun a => (M a).conjTranspose * M a)
        (𝒥               (1:G))).symm
    rw [this]
    refine h1.add_posSemidef ?_
    refine 𝕦                     _ fun a _ => 𝕧                                        _
  have hinv : (M g).conjTranspose * P * M g = P := by
    simp only [P, 𝒰             , 𝓅             ]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight g)]
    refine 𝒞                rfl fun a _ => ?_
    simp [hmul, 𝓃               ]
  have hu : IsUnit P.det := (𝕭                            _).1 hpd.isUnit
  have hgg : M g * M g⁻¹ = 1 := by rw [← hmul]; simp [hone]
  have h2 : (M g).conjTranspose * P = P * M g⁻¹ := by
    calc (M g).conjTranspose * P = (M g).conjTranspose * P * (M g * M g⁻¹) := by rw [hgg]; simp
      _ = P * M g⁻¹ := by rw [← 𝓃               , hinv]
  have h3 : (M g).conjTranspose = P * M g⁻¹ * P⁻¹ := by
    rw [← h2, 𝓃               , 𝕫                      _ hu, 𝕪             ]
  rw [hρ, hρ]
  show 𝒳            (M g⁻¹) = star (𝒳            (M g))
  rw [← 𝕜                         , h3, 𝔐                    , ← 𝓃               ,
    𝕨                      _ hu, 𝔁             ]

lemma IsChar.inner_nat {χ ψ : G → ℂ} (h : IsChar χ) (h' : IsChar ψ) :
    ∃ m : ℕ, ∑ g, star (χ g) * ψ g = m * (𝒜            G : ℂ) := by
  obtain ⟨d, ρ, rfl⟩ := h.exists_rep
  obtain ⟨d', σ, rfl⟩ := h'.exists_rep
  have hc : (𝓣        G : ℂ) ≠ 0 := by simp [𝒲                       ]
  let : Invertible (𝓣        G : ℂ) := invertibleOfNonzero hc
  have := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  refine ⟨Module.finrank ℂ (ρ.IntertwiningMap σ), ?_⟩
  rw [← this]
  rw [𝒲                       ] at *
  field_simp
  refine 𝒞                rfl fun g _ => ?_
  rw [h.inv g, mul_comm]

lemma irr_self (χ : IrreducibleCharacter G) :
    ∑ g, star (χ.val g) * χ.val g = (𝒜            G : ℂ) := by
  have h2 := congrArg (𝕕             ) χ.2.2
  rw [𝕔                     ] at h2
  refine Eq.trans ?_ h2
  rw [𝕓                 ]
  refine 𝒞                rfl fun g _ => ?_
  rw [𝓇                              ]; rfl

lemma inner_comm (χ ψ : G → ℂ) :
    ∑ g, star (ψ g) * χ g = star (∑ g, star (χ g) * ψ g) := by
  rw [star_sum]; refine 𝒞                rfl fun g _ => ?_
  simp [mul_comm]

lemma irr_orth {χ ψ : IrreducibleCharacter G} (hne : χ ≠ ψ) :
    ∑ g, star (χ.val g) * ψ.val g = 0 := by
  obtain ⟨m, hm⟩ := IsChar.inner_nat χ.2.1 ψ.2.1
  have hcard : (0:ℝ) < 𝒜            G := by exact_mod_cast 𝓋               
  have hm' : ∑ g, star (ψ.val g) * χ.val g = m * (𝒜            G : ℂ) := by
    rw [inner_comm, hm]; simp
  have key : ((∑ g, 𝓈              (χ.val g - ψ.val g) : ℝ) : ℂ)
      = (((2 - 2 * m) * 𝒜            G : ℝ) : ℂ) := by
    push_cast
    have : ∀ g, ((𝓈              (χ.val g - ψ.val g) : ℝ) : ℂ) =
      star (χ.val g) * χ.val g + star (ψ.val g) * ψ.val g - star (χ.val g) * ψ.val g
        - star (ψ.val g) * χ.val g := fun g => by
      rw [𝓇                              ]
      simp only [map_sub, 𝕒               ]; ring
    simp only [this, 𝕻                     , 𝒯                     , irr_self, hm, hm']
    ring
  have key' := 𝔅                        key
  have hpos : (0:ℝ) < ∑ g, 𝓈              (χ.val g - ψ.val g) := by
    obtain ⟨g, hg⟩ : ∃ g, χ.val g ≠ ψ.val g := by
      by_contra hcon; push Not at hcon
      exact hne (Subtype.ext (funext hcon))
    refine 𝕾               (fun _ _ => 𝔏                     _) ⟨g, 𝒥               _, ?_⟩
    exact 𝕗.2                  (sub_ne_zero.2 hg)
  rw [key'] at hpos
  have : (2 - 2 * (m:ℝ)) > 0 := (mul_pos_iff_of_pos_right hcard).1 hpos
  have hm1 : (m:ℝ) < 1 := by linarith
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast hm1
    omega
  rw [hm, hm0]; simp

lemma irr_of_isIrreducible {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ∃ χ : IrreducibleCharacter G, χ.val = ρ.character := by
  refine ⟨⟨ρ.character, isChar_of_rep ρ, ?_⟩, rfl⟩
  have hc : (𝓣        G : ℂ) ≠ 0 := by simp [𝒲                       ]
  let : Invertible (𝓣        G : ℂ) := invertibleOfNonzero hc
  have := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at this
  apply 𝔅                       
  push_cast
  rw [𝒲                       ] at *
  have h2 : ∑ g, ρ.character g * ρ.character g⁻¹ = 𝒜            G := by
    field_simp at this
    exact this
  rw [← h2]
  refine 𝒞                rfl fun g _ => ?_
  rw [(isChar_of_rep ρ).inv g, mul_comm, 𝓇                              ]; rfl


lemma exists_decomp_aux (n : ℕ) : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
    ∃ L : List (IrreducibleCharacter G), ∀ g, ρ.character g = (L.map (fun χ => χ.val g)).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  by_cases hV : Subsingleton V
  · refine ⟨[], fun g => ?_⟩
    have : ρ g = 0 := Subsingleton.elim _ _
    simp [Representation.character, this]
  rw [not_subsingleton_iff_nontrivial] at hV
  by_cases hirr : ρ.IsIrreducible
  · obtain ⟨χ, hχ⟩ := irr_of_isIrreducible ρ
    exact ⟨[χ], fun g => by simp [hχ]⟩
  have hc : (𝓣        G : ℂ) ≠ 0 := by simp [𝒲                       ]
  have : NeZero (𝓣        G : ℂ) := ⟨hc⟩
  have hnt : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top this
  obtain ⟨U, hU0, hU1⟩ : ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    exact hirr ⟨fun U => or_iff_not_imp_left.2 (hcon U)⟩
  obtain ⟨U', hUU⟩ := exists_isCompl U
  have hcompl : IsCompl U.toSubmodule U'.toSubmodule := by
    constructor
    · rw [disjoint_iff]
      have := hUU.inf_eq_bot
      exact congrArg Subrepresentation.toSubmodule this
    · rw [codisjoint_iff]
      have := hUU.sup_eq_top
      exact congrArg Subrepresentation.toSubmodule this
  have hd := Submodule.finrank_add_eq_of_isCompl hcompl
  have h1 : Module.finrank ℂ U.toSubmodule ≠ 0 := fun h => hU0 (by
    rw [Submodule.finrank_eq_zero] at h
    exact Subrepresentation.toSubmodule_injective h)
  have h2 : Module.finrank ℂ U'.toSubmodule ≠ 0 := fun h => hU1 (by
    rw [Submodule.finrank_eq_zero] at h
    have : U.toSubmodule = ⊤ := by
      have := hcompl.sup_eq_top
      rwa [h, sup_bot_eq] at this
    exact Subrepresentation.toSubmodule_injective this)
  obtain ⟨L1, hL1⟩ := ih _ (by omega) U.toRepresentation rfl
  obtain ⟨L2, hL2⟩ := ih _ (by omega) U'.toRepresentation rfl
  refine ⟨L1 ++ L2, fun g => ?_⟩
  rw [List.map_append, List.sum_append, ← hL1, ← hL2]
  let N : Bool → Submodule ℂ V := fun b => cond b U.toSubmodule U'.toSubmodule
  have hint : DirectSum.IsInternal N := by
    rw [DirectSum.isInternal_submodule_iff_isCompl N (i := true) (j := false) (by simp)
      (by ext x; cases x <;> simp)]
    exact hcompl
  have hmap : ∀ i, Set.MapsTo (ρ g) (N i) (N i) := by
    intro i; cases i
    · exact fun v hv => U'.apply_mem_toSubmodule g hv
    · exact fun v hv => U.apply_mem_toSubmodule g hv
  have := LinearMap.trace_eq_sum_trace_restrict hint hmap
  rw [𝕊               ] at this
  exact this

lemma irr_linearIndependent :
    LinearIndependent ℂ (fun χ : IrreducibleCharacter G => χ.val) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc χ hχ
  have h1 : ∑ g, star (χ.val g) * (∑ ψ ∈ s, c ψ • ψ.val) g = 0 := by rw [hc]; simp
  simp only [𝖅               , Pi.smul_apply, smul_eq_mul, 𝒰             ] at h1
  rw [𝒸              ] at h1
  rw [𝒱                    χ] at h1
  · have : ∑ g, star (χ.val g) * (c χ * χ.val g) = c χ * 𝒜            G := by
      rw [← irr_self χ, 𝒰             ]
      exact 𝒞                rfl fun g _ => by ring
    rw [this] at h1
    simpa using h1
  · intro ψ _ hne
    have : ∑ g, star (χ.val g) * (c ψ * ψ.val g) = c ψ * ∑ g, star (χ.val g) * ψ.val g := by
      rw [𝒰             ]
      exact 𝒞                rfl fun g _ => by ring
    rw [this, irr_orth hne.symm, mul_zero]
  · intro h; exact absurd hχ h

lemma irr_finite : Finite (IrreducibleCharacter G) :=
  irr_linearIndependent.finite

lemma irr_inner_sum [Fintype (IrreducibleCharacter G)] (c : IrreducibleCharacter G → ℂ)
    (χ : IrreducibleCharacter G) :
    ∑ g, star (χ.val g) * (∑ ψ, c ψ * ψ.val g) = c χ * 𝒜            G := by
  simp only [𝒰             ]
  rw [𝒸              , 𝒱                    χ]
  · rw [← irr_self χ, 𝒰             ]
    exact 𝒞                rfl fun g _ => by ring
  · intro ψ _ hne
    have : ∑ g, star (χ.val g) * (c ψ * ψ.val g) = c ψ * ∑ g, star (χ.val g) * ψ.val g := by
      rw [𝒰             ]
      exact 𝒞                rfl fun g _ => by ring
    rw [this, irr_orth hne.symm, mul_zero]
  · simp

lemma IsChar.decomp [Fintype (IrreducibleCharacter G)] {χ : G → ℂ} (h : IsChar χ) :
    ∃ m : IrreducibleCharacter G → ℕ, ∀ g, χ g = ∑ ψ, (m ψ : ℂ) * ψ.val g := by
  classical
  obtain ⟨d, ρ, rfl⟩ := h.exists_rep
  obtain ⟨L, hL⟩ := exists_decomp_aux _ ρ rfl
  refine ⟨fun ψ => L.count ψ, fun g => ?_⟩
  rw [hL]
  clear hL
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, Nat.cast_add, add_mul,
      𝒯                     ]
    rw [add_comm]
    congr 1
    rw [𝒱                    a]
    · simp
    · intro b _ hb
      have : ¬ (a = b) := fun h => hb h.symm
      simp [this]
    · simp

/-- a virtual character of norm one with positive degree is irreducible. -/
lemma virtual_irr {ι : Type} (s : Finset ι) (z : ι → ℤ) (F : ι → G → ℂ)
    (hF : ∀ i ∈ s, IsChar (F i)) (χ : G → ℂ) (hχ : ∀ g, χ g = ∑ i ∈ s, (z i : ℂ) * F i g)
    (hnorm : ∑ g, star (χ g) * χ g = (𝒜            G : ℂ)) (hpos : ∃ m : ℕ, 0 < m ∧ χ 1 = m) :
    ∃ ψ : IrreducibleCharacter G, ψ.val = χ := by
  classical
  have := irr_finite (G := G)
  have : Fintype (IrreducibleCharacter G) := 𝓻                _
  have hcard : (𝒜            G : ℂ) ≠ 0 := by simp
  choose! m hm using fun i (hi : i ∈ s) => (hF i hi).decomp
  let c : IrreducibleCharacter G → ℤ := fun ψ => ∑ i ∈ s, z i * m i ψ
  have hc : ∀ g, χ g = ∑ ψ, (c ψ : ℂ) * ψ.val g := by
    intro g
    rw [hχ]
    simp only [c]
    push_cast
    simp only [𝓅             ]
    rw [𝒸              ]
    refine 𝒞                rfl fun i hi => ?_
    rw [hm i hi g, 𝒰             ]
    exact 𝒞                rfl fun ψ _ => by ring
  have h1 : ∑ ψ, c ψ ^ 2 = 1 := by
    have : ((∑ ψ, c ψ ^ 2 : ℤ) : ℂ) * 𝒜            G = 1 * 𝒜            G := by
      rw [one_mul]
      refine Eq.trans ?_ hnorm
      have : ∀ g, star (χ g) * χ g = ∑ φ, (c φ : ℂ) * (star (φ.val g) * ∑ ψ, (c ψ : ℂ) * ψ.val g) := by
        intro g
        rw [← hc g]
        conv_lhs => rw [show star (χ g) = star (∑ ψ, (c ψ : ℂ) * ψ.val g) from by rw [← hc g]]
        rw [star_sum, 𝓅             ]
        refine 𝒞                rfl fun ψ _ => ?_
        simp; ring
      simp only [this]
      rw [𝒸              ]
      simp only [← 𝒰             , irr_inner_sum]
      push_cast
      rw [𝓅             ]
      exact 𝒞                rfl fun ψ _ => by ring
    have := mul_right_cancel₀ hcard this
    exact_mod_cast this
  obtain ⟨ψ, hψ⟩ : ∃ ψ, c ψ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at h1
  have hother : ∀ φ, φ ≠ ψ → c φ = 0 := by
    intro φ hφ
    by_contra h0
    have h2 : c φ ^ 2 + c ψ ^ 2 ≤ ∑ ψ, c ψ ^ 2 := by
      rw [← 𝕿               (f := fun ψ => c ψ ^ 2) hφ]
      exact 𝖂                                     (𝓆                  _) fun _ _ _ => sq_nonneg _
    have := pow_pos (abs_pos.2 hψ) 2
    have := pow_pos (abs_pos.2 h0) 2
    simp only [sq_abs] at *
    omega
  have hsq : c ψ ^ 2 = 1 := by
    rw [← h1]
    refine (𝒱                    (s := 𝒢          ) (f := fun φ => c φ ^ 2) ψ (fun φ _ h => ?_)
      (fun h => absurd (𝒥               _) h)).symm
    rw [hother φ h]; rfl
  have hχψ : ∀ g, χ g = c ψ * ψ.val g := by
    intro g
    rw [hc]
    exact 𝒱                    ψ (fun φ _ h => by simp [hother φ h]) (by simp)
  refine ⟨ψ, funext fun g => ?_⟩
  have hpm : c ψ = 1 ∨ c ψ = -1 := by
    rcases mul_eq_zero.1 (show (c ψ - 1) * (c ψ + 1) = 0 by linarith) with h | h
    · left; linarith
    · right; linarith
  rcases hpm with h | h
  · rw [hχψ, h]; simp
  · exfalso
    obtain ⟨m, hm0, hm⟩ := hpos
    obtain ⟨⟨d, ρ, hρ⟩, _⟩ := ψ.2
    have h3 := hχψ 1
    rw [h, hm, hρ 1] at h3
    simp at h3
    have : ((m + d : ℕ) : ℂ) = 0 := by push_cast; rw [h3]; ring
    have : m + d = 0 := by exact_mod_cast this
    omega

lemma irr_one (χ : IrreducibleCharacter G) : ∃ d : ℕ, 0 < d ∧ χ.val 1 = d := by
  obtain ⟨⟨d, ρ, hρ⟩, hn⟩ := χ.2
  refine ⟨d, ?_, by rw [hρ]; simp⟩
  rcases Nat.eq_zero_or_pos d with rfl | h
  · exfalso
    have : ∀ g, χ.val g = 0 := fun g => by rw [hρ]; simp [𝒳           ]
    simp only [this, 𝕖                  , 𝓯                    ] at hn
    have : (0:ℝ) < 𝒜            G := by exact_mod_cast 𝓋               
    linarith
  · exact h

lemma irr_regular [DecidableEq G] [Fintype (IrreducibleCharacter G)] (g : G) :
    ∑ χ : IrreducibleCharacter G, χ.val 1 * χ.val g = if g = 1 then (𝒜            G : ℂ) else 0 := by
  have hcard : (𝒜            G : ℂ) ≠ 0 := by simp
  let R : G →* Matrix G G ℂ :=
    { toFun := fun g => 𝓲         fun a b => if a = g * b then 1 else 0
      map_one' := by ext a b; simp [𝓑               ]
      map_mul' := by
        intro x y; ext a b
        simp [𝓉               , mul_assoc] }
  have hR : ∀ g, 𝒳            (R g) = if g = 1 then (𝒜            G : ℂ) else 0 := by
    intro g
    simp only [R, 𝒳           , MonoidHom.coe_mk, OneHom.coe_mk, 𝕰                , 𝓙              ]
    by_cases h : g = 1
    · simp [h]
    · simp [h]
  obtain ⟨m, hm⟩ := (isChar_of_matrix R).decomp
  rw [← hR, hm]
  refine 𝒞                rfl fun χ _ => ?_
  congr 1
  have h1 := irr_inner_sum (fun ψ => (m ψ : ℂ)) χ
  simp only [← hm, hR] at h1
  simp at h1
  obtain ⟨d, _, hd⟩ := irr_one χ
  rw [hd] at h1 ⊢
  simpa using h1

end CharTheory
end OMA.Aux1803

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators

section Schur
variable {H : Type} [Group H] [Fintype H]

def matRep {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℂ) :
    Representation ℂ H (ι → ℂ) :=
  ((𝔑                     : Matrix ι ι ℂ ≃ₐ[ℂ] _).toMulEquiv.toMonoidHom).comp ρ

omit [Fintype H] in
lemma matRep_apply {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℂ) (g : H)
    (v : ι → ℂ) : matRep ρ g v = (ρ g).mulVec v := rfl

omit [Fintype H] in
lemma matRep_char {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℂ) (g : H) :
    (matRep ρ).character g = 𝒳            (ρ g) := 𝔎                      _

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (ρ : H →* Matrix ι ι ℂ) (σ : H →* Matrix κ κ ℂ)

def avgMat (X : Matrix ι κ ℂ) : Matrix ι κ ℂ := ∑ h, ρ h⁻¹ * X * σ h

lemma avgMat_comm (X : Matrix ι κ ℂ) (g : H) : avgMat ρ σ X * σ g = ρ g * avgMat ρ σ X := by
  simp only [avgMat, 𝕞             , 𝕩             ]
  rw [← Equiv.sum_comp (Equiv.mulRight g) (fun h => ρ g * (ρ h⁻¹ * X * σ h))]
  refine 𝒞                rfl fun h _ => ?_
  simp only [Equiv.coe_mulRight, mul_inv_rev, map_mul, 𝓃               ]
  rw [← 𝓃                (ρ g) (ρ g⁻¹), ← map_mul ρ g g⁻¹, mul_inv_cancel, map_one, 𝔁             ]

def interOf (Y : Matrix ι κ ℂ) (hY : ∀ g, Y * σ g = ρ g * Y) :
    (matRep σ).IntertwiningMap (matRep ρ) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (𝓎             Y) (fun g v => by
    simp only [matRep_apply, 𝕝                  , 𝕬                   , hY])

lemma avgMat_entry (p t) (q : ι) (s : κ) :
    avgMat ρ σ (𝓔             q s 1) p t = ∑ h, ρ h⁻¹ p q * σ h s t := by
  simp only [avgMat, 𝕟               ]
  refine 𝒞                rfl fun h _ => ?_
  rw [𝓃               , 𝓉               , 𝒱                    q]
  · simp
  · intro b _ hb
    rw [𝕢                             _ _ _ _ _ hb, mul_zero]
  · simp

lemma finrank_inter : (Module.finrank ℂ ((matRep σ).IntertwiningMap (matRep ρ)) : ℂ) *
    𝒜            H = ∑ g, 𝒳            (ρ g) * 𝒳            (σ g⁻¹) := by
  have hc : (𝓣        H : ℂ) ≠ 0 := by simp [𝒲                       ]
  let _ : Invertible (𝓣        H : ℂ) := invertibleOfNonzero hc
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank (matRep σ) (matRep ρ)]
  simp only [matRep_char]
  rw [𝒲                       ] at *
  field_simp

instance : Module.Finite ℂ ((matRep σ).IntertwiningMap (matRep ρ)) := by
  let f : (matRep σ).IntertwiningMap (matRep ρ) →ₗ[ℂ] ((κ → ℂ) →ₗ[ℂ] (ι → ℂ)) :=
    { toFun := fun x => x.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f (fun a b h => Representation.IntertwiningMap.ext h)

lemma schur_zero (h0 : ∑ g, 𝒳            (ρ g) * 𝒳            (σ g⁻¹) = 0) (p q s t) :
    ∑ h, ρ h⁻¹ p q * σ h s t = 0 := by
  rw [← avgMat_entry]
  rw [← finrank_inter] at h0
  have h1 : Module.finrank ℂ ((matRep σ).IntertwiningMap (matRep ρ)) = 0 := by
    simpa using h0
  have := Module.finrank_zero_iff.1 h1
  have h2 := this.elim (interOf ρ σ _ (avgMat_comm ρ σ (𝓔             q s 1))) 0
  have h3 : 𝓎             (avgMat ρ σ (𝓔             q s 1)) = 0 :=
    congrArg (fun x => x.toLinearMap) h2
  have h4 : avgMat ρ σ (𝓔             q s 1) = 0 := by simpa using h3
  rw [h4]; rfl

lemma schur_one (h0 : ∑ g, 𝒳            (ρ g) * 𝒳            (ρ g⁻¹) = 𝒜            H)
    (p q s t) : ∑ h, ρ h⁻¹ p q * ρ h s t =
      if p = t ∧ q = s then (𝒜            H : ℂ) / 𝒜            ι else 0 := by
  rw [← avgMat_entry]
  rw [← finrank_inter] at h0
  have hH : (𝒜            H : ℂ) ≠ 0 := by simp
  have h1 : Module.finrank ℂ ((matRep ρ).IntertwiningMap (matRep ρ)) = 1 := by
    have : (Module.finrank ℂ ((matRep ρ).IntertwiningMap (matRep ρ)) : ℂ) = 1 :=
      mul_right_cancel₀ hH (by rw [h0, one_mul])
    exact_mod_cast this
  let I1 := interOf ρ ρ 1 (by simp)
  have hne : I1 ≠ 0 := by
    intro h
    have : 𝓎             (1 : Matrix ι ι ℂ) = 0 := congrArg (fun x => x.toLinearMap) h
    have h4 : (1 : Matrix ι ι ℂ) = 0 := 𝓎.injective             (this.trans (map_zero _).symm)
    have := congrFun (congrFun h4 p) p
    simp at this
  set Y := avgMat ρ ρ (𝓔             q s 1) with hY
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' I1 hne).1 h1
    (interOf ρ ρ Y (avgMat_comm ρ ρ _))
  have h3 : c • 𝓎             (1 : Matrix ι ι ℂ) = 𝓎             Y :=
    congrArg (fun x => x.toLinearMap) hc
  rw [← map_smul] at h3
  have h4 : c • (1 : Matrix ι ι ℂ) = Y := 𝓎.injective             h3
  have htr : 𝒳            Y = 𝒜            H * (if q = s then 1 else 0) := by
    rw [hY, avgMat, 𝕘               ]
    have : ∀ h : H, 𝒳            (ρ h⁻¹ * 𝓔             q s (1:ℂ) * ρ h) = if q = s then 1 else 0 := by
      intro h
      rw [𝔐                    , ← 𝓃               , ← map_mul, mul_inv_cancel, map_one,
        𝔁             ]
      by_cases hqs : q = s
      · subst hqs; simp
      · simp [hqs, 𝕚                           ]
    simp [this]
  rw [← h4] at htr ⊢
  have hι : (𝒜            ι : ℂ) ≠ 0 := by
    have : Nonempty ι := ⟨p⟩
    simp
  simp only [𝕙                , 𝕛               , smul_eq_mul] at htr
  have hcval : c = 𝒜            H * (if q = s then 1 else 0) / 𝒜            ι := by
    rw [← htr]; field_simp
  rw [hcval, 𝕡                , 𝓑               ]
  by_cases h5 : p = t <;> by_cases h6 : q = s <;> simp [h5, h6]

/-- block matrix of all irreps -/
lemma exists_blocks (H : Type) [Group H] [Fintype H] [DecidableEq H] :
    ∃ (k : ℕ) (d : Fin k → ℕ) (V : H →* Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ),
      (∀ j, 0 < d j) ∧
      (∀ h p q, p.1 ≠ q.1 → V h p q = 0) ∧
      (∀ p q s t, p.1 = q.1 → s.1 = t.1 → ∑ h, V h⁻¹ p q * V h s t =
        if p = t ∧ q = s then (𝒜            H : ℂ) / d p.1 else 0) ∧
      (∀ h, ∑ p, (d p.1 : ℂ) * V h p p = if h = 1 then (𝒜            H : ℂ) else 0) := by
  have := irr_finite (G := H)
  have : Fintype (IrreducibleCharacter H) := 𝓻                _
  let e := (𝔡                (IrreducibleCharacter H)).symm
  have hex : ∀ j, ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) ℂ), ∀ g, (e j).val g = 𝒳            (ρ g) := by
    intro j
    obtain ⟨d, ρ, hρ⟩ := (e j).2.1
    exact ⟨d, (Units.coeHom _).comp ρ, hρ⟩
  choose d ρ hρ using hex
  have hd1 : ∀ j, (e j).val 1 = d j := fun j => by rw [hρ]; simp
  have hinv : ∀ j g, 𝒳            (ρ j g⁻¹) = star (𝒳            (ρ j g)) := fun j g => by
    rw [← hρ, ← hρ]; exact IsChar.inv (e j).2.1 g
  let V : H →* Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ :=
    ((𝕷                            (fun j => Fin (d j)) ℂ : _ →+* _) : _ →* _).comp
      (MonoidHom.pi ρ)
  have hVa : ∀ h p q, V h p q = 𝕸                     (fun j => ρ j h) p q := fun _ _ _ => rfl
  refine ⟨_, d, V, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨m, hm, hm'⟩ := irr_one (e j)
    rw [hd1] at hm'
    have : d j = m := by exact_mod_cast hm'
    omega
  · rintro h ⟨j, p⟩ ⟨j', q⟩ hne
    rw [hVa]; exact 𝕶                              _ _ _ hne
  · rintro ⟨j, p⟩ ⟨j', q⟩ ⟨l, s⟩ ⟨l', t⟩ h1 h2
    dsimp only at h1 h2
    subst h1 h2
    simp only [hVa, 𝓾                             ]
    by_cases hjl : j = l
    · subst hjl
      rw [schur_one (ρ j)]
      · simp
      · rw [← irr_self (e j)]
        refine 𝒞                rfl fun g _ => ?_
        rw [hinv, ← hρ, mul_comm]
    · rw [schur_zero (ρ j) (ρ l)]
      · rw [if_neg]; rintro ⟨h, _⟩; exact hjl (congrArg Sigma.fst h)
      · rw [← irr_orth (χ := e l) (ψ := e j) (fun h => hjl (e.injective h.symm))]
        refine 𝒞                rfl fun g _ => ?_
        rw [hinv, ← hρ, ← hρ, mul_comm]
  · intro h
    rw [← irr_regular h, 𝓶                , ← e.sum_comp]
    refine 𝒞                rfl fun j _ => ?_
    rw [hd1, hρ, 𝒳           , 𝒰             ]
    refine 𝒞                rfl fun p _ => ?_
    simp [hVa, 𝓾                             ]

end Schur
end OMA.Aux1803

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators

section Words
variable {H : Type} [Group H] {n : ℕ} {L S : Type} [Fintype L] [DecidableEq L]
  (E : H →* Matrix L L ℂ) (κ : L → S)

instance wreathFintype [Fintype H] [DecidableEq H] : Fintype (Wreath H n) :=
  𝕍               _ SemidirectProduct.equivProd.symm

/-- matrix entry of the tensor power representation -/
noncomputable def ent (g : Wreath H n) (u v : Fin n → L) : ℂ :=
  ∏ i, E (g.left i) (u i) (v (g.right.symm i))

lemma sum_prod_fun {R : Type} [CommSemiring R] {X : Type} [Fintype X] (F : Fin n → X → R) :
    ∑ v : Fin n → X, ∏ i, F i (v i) = ∏ i, ∑ l, F i l := by
  classical
  rw [𝓰                   , 𝓭                    ]

lemma ent_one (u v : Fin n → L) : ent E (1 : Wreath H n) u v = if u = v then 1 else 0 := by
  have h0 : ∀ i, (Equiv.symm (1 : Equiv.Perm (Fin n))) i = i := fun _ => rfl
  simp only [ent, h0, SemidirectProduct.one_left, SemidirectProduct.one_right, Pi.one_apply, map_one,
    𝓑               ]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := 𝓼.1               h
    exact 𝒹                   (𝒥               i) (by simpa using hi)

lemma wr_mul_left (g g' : Wreath H n) (i : Fin n) :
    (g * g').left i = g.left i * g'.left (g.right.symm i) := rfl

lemma wr_mul_right (g g' : Wreath H n) : (g * g').right = g.right * g'.right := rfl

lemma ent_mul (g g' : Wreath H n) (u w : Fin n → L) :
    ent E (g * g') u w = ∑ v, ent E g u v * ent E g' v w := by
  have h1 : ∀ v : Fin n → L, ent E g u v * ent E g' v w =
      ∏ i, (E (g.left i) (u i) (v (g.right.symm i)) *
        E (g'.left (g.right.symm i)) (v (g.right.symm i)) (w (g'.right.symm (g.right.symm i)))) := by
    intro v
    rw [𝒪                      , ent, ent,
      Equiv.prod_comp g.right.symm (fun i => E (g'.left i) (v i) (w (g'.right.symm i)))]
  simp only [h1]
  rw [← (Equiv.arrowCongr g.right.symm (Equiv.refl L)).sum_comp]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, 𝔒                  , id]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [sum_prod_fun (fun i l => E (g.left i) (u i) l * E (g'.left (g.right.symm i)) l
    (w (g'.right.symm (g.right.symm i))))]
  simp only [ent, wr_mul_left, map_mul, 𝓉               , wr_mul_right]
  rfl

noncomputable def wt (u : Fin n → L) : S →₀ ℕ := ∑ i, Finsupp.single (κ (u i)) 1

variable {E κ}
lemma wt_eq_of_ent (hκ : ∀ h l l', κ l ≠ κ l' → E h l l' = 0) {g : Wreath H n} {u v : Fin n → L}
    (h : ent E g u v ≠ 0) : wt κ u = wt κ v := by
  unfold wt
  rw [← Equiv.sum_comp g.right.symm (fun i => Finsupp.single (κ (v i)) 1)]
  refine 𝒞                rfl fun i _ => ?_
  congr 1
  by_contra hne
  exact h (𝒹                   (𝒥               i) (hκ _ _ _ hne))

variable (E κ)
noncomputable def PP (g : Wreath H n) : MvPolynomial S ℂ :=
  ∑ u : Fin n → L, 𝓨                     (wt κ u) (ent E g u u)

lemma coeff_PP [DecidableEq S] (g : Wreath H n) (μ : S →₀ ℕ) :
    (PP E κ g).coeff μ = ∑ u : Fin n → L, if wt κ u = μ then ent E g u u else 0 := by
  simp [PP, 𝔹                     , 𝔾                          ]

variable {E κ}
lemma isChar_coeff (hκ : ∀ h l l', κ l ≠ κ l' → E h l l' = 0) (μ : S →₀ ℕ) :
    IsChar (fun g : Wreath H n => (PP E κ g).coeff μ) := by
  classical
  let ρ : Wreath H n →* Matrix {u : Fin n → L // wt κ u = μ} {u : Fin n → L // wt κ u = μ} ℂ :=
    { toFun := fun g => 𝓲         fun u v => ent E g u.1 v.1
      map_one' := by
        ext u v
        simp [ent_one, 𝓑               , Subtype.ext_iff]
      map_mul' := by
        intro g g'
        ext u w
        simp only [𝓙              , 𝓉               , ent_mul]
        refine Eq.trans ?_ (𝔘                  (𝒢.filter           (fun u => wt κ u = μ))
          (by simp) (fun v => ent E g u.1 v * ent E g' v w.1))
        refine (𝔤                 (𝔖                    _ _) ?_).symm
        intro v _ hv
        by_contra hne
        exact hv (by simp [← wt_eq_of_ent hκ (left_ne_zero_of_mul hne), u.2]) }
  have := isChar_of_matrix ρ
  convert this using 1
  funext g
  rw [coeff_PP, ← 𝓸                , 𝒳           ]
  exact (𝔘                  _ (by simp) _)

/-- standard position -/
structure IsStd (g : Wreath H n) (g' : Wreath H (n+1)) : Prop where
  l1 : ∀ i : Fin n, g'.left i.castSucc = g.left i
  l2 : g'.left (Fin.last n) = 1
  r1 : ∀ i : Fin n, g'.right i.castSucc = (g.right i).castSucc
  r2 : g'.right (Fin.last n) = Fin.last n

lemma PP_std {g : Wreath H n} {g' : Wreath H (n+1)} (hs : IsStd g g') :
    PP E κ g' = PP E κ g * ∑ l, 𝓩              (κ l) := by
  have e1 : ∀ i : Fin n, g'.right.symm i.castSucc = (g.right.symm i).castSucc := by
    intro i; rw [Equiv.symm_apply_eq, hs.r1]; simp
  have e2 : g'.right.symm (Fin.last n) = Fin.last n := by
    rw [Equiv.symm_apply_eq, hs.r2]
  rw [PP, ← (Fin.snocEquiv (fun _ : Fin (n+1) => L)).sum_comp, 𝒴                    ,
    𝒸              , PP, 𝓅             ]
  refine 𝒞                rfl fun u _ => ?_
  rw [𝒰             ]
  refine 𝒞                rfl fun l _ => ?_
  have h1 : wt κ (Fin.snoc (α := fun _ => L) u l) = wt κ u + Finsupp.single (κ l) 1 := by
    simp [wt, Fin.sum_univ_castSucc]
  have h2 : ent E g' (Fin.snoc (α := fun _ => L) u l) (Fin.snoc (α := fun _ => L) u l) = ent E g u u := by
    simp [ent, Fin.prod_univ_castSucc, e1, e2, hs.l1, hs.l2]
  show 𝓨                     (wt κ (Fin.snoc (α := fun _ => L) u l)) _ = _
  rw [h1]
  erw [h2]
  rw [𝓩             , 𝔷                        , mul_one]


lemma fiber_sum {R : Type} [CommSemiring R] {Z W : Type} [Fintype Z] [Fintype W] [DecidableEq W]
    (π : Z → W) (c : Z → R)
    (hc : ∀ w, (∑ z, if π z = w then c z else 0) = 1) (F : (Fin n → W) → R) :
    ∑ z : Fin n → Z, (∏ i, c (z i)) * F (fun i => π (z i)) = ∑ w, F w := by
  have h1 : ∀ w : Fin n → W, F w = ∑ z : Fin n → Z, (∏ i, if π (z i) = w i then c (z i) else 0) * F w := by
    intro w
    rw [← 𝓅             , sum_prod_fun (fun i z => if π z = w i then c z else 0)]
    simp [hc]
  rw [𝒞                rfl fun w _ => h1 w, 𝒸              ]
  refine 𝒞                rfl fun z _ => ?_
  rw [𝒱                    (fun i => π (z i))]
  · simp
  · intro w _ hw
    obtain ⟨i, hi⟩ := 𝓼.1               hw
    rw [𝒹                   (𝒥               i) (if_neg (Ne.symm hi)), zero_mul]
  · simp

lemma ent_inv (g : Wreath H n) (u : Fin n → L) :
    ent E g⁻¹ u u = ∏ i, E (g.left i)⁻¹ (u (g.right.symm i)) (u i) := by
  rw [← Equiv.prod_comp g.right]
  simp only [ent, Equiv.symm_apply_apply]
  rfl

end Words

section Burn
variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
  {K : Type} [Fintype K] [DecidableEq K] {d : K → ℕ}
  (V : H →* Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ)
  {A : Type} [Fintype A] [DecidableEq A]

noncomputable def EE : H →* Matrix ((Σ j, Fin (d j)) × A) ((Σ j, Fin (d j)) × A) ℂ where
  toFun h := 𝓲         fun p q => if p.2 = q.2 then V h p.1 q.1 else 0
  map_one' := by
    ext p q
    simp only [map_one, 𝓙              , 𝓑               , Prod.ext_iff]
    by_cases h1 : p.2 = q.2 <;> by_cases h2 : p.1 = q.1 <;> simp [h1, h2]
  map_mul' g h := by
    ext p q
    simp only [map_mul, 𝓙              , 𝓉               , 𝒴                    ]
    simp

def kk (p : (Σ j, Fin (d j)) × A) : K × A := (p.1.1, p.2)

omit [Fintype H] [DecidableEq H] in
lemma EE_apply (h : H) (p q : (Σ j, Fin (d j)) × A) :
    EE V h p q = if p.2 = q.2 then V h p.1 q.1 else 0 := rfl

variable (hV0 : ∀ h p q, p.1 ≠ q.1 → V h p q = 0)
  (hV1 : ∀ p q s t, p.1 = q.1 → s.1 = t.1 → ∑ h, V h⁻¹ p q * V h s t =
        if p = t ∧ q = s then (𝒜            H : ℂ) / d p.1 else 0)

include hV0 in
omit [Fintype H] [DecidableEq H] in
lemma EE_grade (h : H) (p q : (Σ j, Fin (d j)) × A) (hne : kk p ≠ kk q) : EE V h p q = 0 := by
  rw [EE_apply]
  split_ifs with h1
  · refine hV0 _ _ _ fun h2 => hne ?_
    simp [kk, h1, h2]
  · rfl

def ZZ : ((Σ j, Fin (d j)) × A) × ((Σ j, Fin (d j)) × A) → K × A × A :=
  fun z => (z.1.1.1, z.1.2, z.2.2)

noncomputable def cc (z : ((Σ j, Fin (d j)) × A) × ((Σ j, Fin (d j)) × A)) : ℂ :=
  if z.1.1 = z.2.1 then ((d z.1.1.1 : ℂ))⁻¹ else 0

include hV0 hV1 in
lemma EE_schur (l1 l2 l3 l4 : (Σ j, Fin (d j)) × A) :
    ∑ h, EE V h⁻¹ l1 l2 * EE V h l3 l4 =
      if l1.1 = l4.1 ∧ l2.1 = l3.1 ∧ l1.2 = l2.2 ∧ l3.2 = l4.2 ∧ l1.1.1 = l2.1.1 then
        (𝒜            H : ℂ) / d l1.1.1 else 0 := by
  simp only [EE_apply]
  by_cases h1 : l1.2 = l2.2
  swap
  · simp [h1]
  by_cases h2 : l3.2 = l4.2
  swap
  · simp [h2]
  simp only [h1, h2, if_true, true_and]
  by_cases h3 : l1.1.1 = l2.1.1
  swap
  · simp [h3, hV0 _ _ _ h3]
  by_cases h4 : l3.1.1 = l4.1.1
  swap
  · rw [if_neg]
    · simp [hV0 _ _ _ h4]
    · rintro ⟨h5, h6, _⟩
      rw [← h5, ← h6] at h4
      exact h4 h3.symm
  rw [hV1 _ _ _ _ h3 h4]
  simp [h3]

lemma cc_sum (hd : ∀ j, 0 < d j) (w : K × A × A) :
    (∑ z : ((Σ j, Fin (d j)) × A) × ((Σ j, Fin (d j)) × A),
      if ZZ z = w then cc z else 0) = 1 := by
  obtain ⟨j, a, b⟩ := w
  have h0 : (d j : ℂ) ≠ 0 := by have := hd j; exact_mod_cast this.ne'
  rw [𝒴                    ]
  rw [𝒴                    ]
  rw [𝓶                ]
  rw [𝒱                    j]
  · have : ∀ s : Fin (d j), (∑ a', ∑ y : (Σ j, Fin (d j)) × A,
        if ZZ (((⟨j, s⟩ : Σ j, Fin (d j)), a'), y) = (j, a, b) then
          cc (((⟨j, s⟩ : Σ j, Fin (d j)), a'), y) else 0) = (d j : ℂ)⁻¹ := by
      intro s
      rw [𝒱                    a]
      · rw [𝒱                    ((⟨j, s⟩ : Σ j, Fin (d j)), b)]
        · simp [ZZ, cc]
        · rintro ⟨q, b'⟩ _ hne
          by_cases hq : (⟨j, s⟩ : Σ j, Fin (d j)) = q
          · subst hq
            simp at hne
            simp [ZZ, hne]
          · simp [cc, hq]
        · simp
      · intro a' _ ha
        refine 𝒽                  fun y _ => ?_
        simp [ZZ, ha]
      · simp
    simp only [this]
    simp [h0]
  · intro j' _ hj
    refine 𝒽                  fun s _ => 𝒽                  fun a' _ => 𝒽                  fun y _ => ?_
    simp [ZZ, hj]
  · simp

end Burn
end OMA.Aux1803

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators

section Burn2
variable {H : Type} [Group H] {n : ℕ}

lemma aeval_PP {L S : Type} [Fintype L] [DecidableEq L]
    (E : H →* Matrix L L ℂ) (κ : L → S) {R : Type} [CommRing R] [Algebra ℂ R] (x : S → R)
    (g : Wreath H n) : 𝓌                  x (PP E κ g) =
      ∑ u : Fin n → L, algebraMap ℂ R (ent E g u u) * ∏ i, x (κ (u i)) := by
  rw [PP, map_sum]
  refine 𝒞                rfl fun u _ => ?_
  have : 𝓨                     (wt κ u) (ent E g u u) =
      𝕂              (ent E g u u) * ∏ i, (𝓩              (κ (u i)) : MvPolynomial S ℂ) := by
    simp only [𝓩             ]
    rw [← 𝔶                            , 𝕁                          , mul_one]; rfl
  rw [this, map_mul, 𝕀                   , map_prod]
  simp

variable [Fintype H] [DecidableEq H]
  {K : Type} [Fintype K] [DecidableEq K] {d : K → ℕ}
  (V : H →* Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ)
  {A : Type} [Fintype A] [DecidableEq A]
  (hV0 : ∀ h p q, p.1 ≠ q.1 → V h p q = 0)
  (hV1 : ∀ p q s t, p.1 = q.1 → s.1 = t.1 → ∑ h, V h⁻¹ p q * V h s t =
        if p = t ∧ q = s then (𝒜            H : ℂ) / d p.1 else 0)

lemma prod_schur (r : ℂ) (σ : Equiv.Perm (Fin n))
    (z : Fin n → ((Σ j, Fin (d j)) × A) × ((Σ j, Fin (d j)) × A)) :
    (∏ i, if (z (σ.symm i)).1.1 = (z (σ.symm i)).2.1 ∧ (z i).1.1 = (z i).2.1 ∧
        (z (σ.symm i)).1.2 = (z i).1.2 ∧ (z i).2.2 = (z (σ.symm i)).2.2 ∧
        (z (σ.symm i)).1.1.1 = (z i).1.1.1 then r / d (z (σ.symm i)).1.1.1 else 0) =
      if ∀ i, ZZ (z (σ.symm i)) = ZZ (z i) then r ^ n * ∏ i, cc (z i) else 0 := by
  by_cases hA : ∀ i, (z i).1.1 = (z i).2.1
  · by_cases hB : ∀ i, ZZ (z (σ.symm i)) = ZZ (z i)
    · rw [if_pos hB]
      have : ∀ i, (if (z (σ.symm i)).1.1 = (z (σ.symm i)).2.1 ∧ (z i).1.1 = (z i).2.1 ∧
        (z (σ.symm i)).1.2 = (z i).1.2 ∧ (z i).2.2 = (z (σ.symm i)).2.2 ∧
        (z (σ.symm i)).1.1.1 = (z i).1.1.1 then r / d (z (σ.symm i)).1.1.1 else 0) =
          r * cc (z (σ.symm i)) := by
        intro i
        have h := hB i
        simp only [ZZ, Prod.mk.injEq] at h
        rw [if_pos ⟨hA _, hA _, h.2.1, h.2.2.symm, h.1⟩, cc, if_pos (hA _), div_eq_mul_inv]
      rw [𝒵                 rfl fun i _ => this i, 𝒪                      ,
        Equiv.prod_comp σ.symm (fun i => cc (z i))]
      simp
    · rw [if_neg hB]
      push Not at hB
      obtain ⟨i, hi⟩ := hB
      refine 𝒹                   (𝒥               i) (if_neg ?_)
      rintro ⟨_, _, h3, h4, h5⟩
      exact hi (by simp only [ZZ]; rw [h3, h4, h5])
  · push Not at hA
    obtain ⟨i, hi⟩ := hA
    rw [𝒹                   (𝒥               i) (if_neg fun h => hi h.2.1),
      𝒹                   (𝒥               i) (if_neg hi)]
    simp

include hV0 hV1 in
lemma burn (hd : ∀ j, 0 < d j) {R : Type} [CommRing R] [Algebra ℂ R] (x y : K × A → R) :
    ∑ g : Wreath H n, 𝓌                  x (PP (EE V) kk g⁻¹) *
      𝓌                  y (PP (EE V) kk g) =
    algebraMap ℂ R ((𝒜            H : ℂ) ^ n) * ∑ σ : Equiv.Perm (Fin n),
      ∑ w : Fin n → K × A × A, if ∀ i, w (σ.symm i) = w i then
        ∏ i, (x ((w i).1, (w i).2.1) * y ((w i).1, (w i).2.2)) else 0 := by
  rw [← (SemidirectProduct.equivProd (N := Fin n → H) (G := Equiv.Perm (Fin n))
    (φ := wreathAction H n)).symm.sum_comp, 𝒴                    , 𝒸              , 𝒰             ]
  refine 𝒞                rfl fun σ _ => ?_
  have step : ∀ f : Fin n → H,
      𝓌                  x (PP (EE V) kk ((SemidirectProduct.equivProd (N := Fin n → H)
        (G := Equiv.Perm (Fin n)) (φ := wreathAction H n)).symm (f, σ))⁻¹) *
      𝓌                  y (PP (EE V) kk ((SemidirectProduct.equivProd (N := Fin n → H)
        (G := Equiv.Perm (Fin n)) (φ := wreathAction H n)).symm (f, σ))) =
      ∑ z : Fin n → ((Σ j, Fin (d j)) × A) × ((Σ j, Fin (d j)) × A),
        algebraMap ℂ R (∏ i, (EE V (f i)⁻¹ (z (σ.symm i)).1 (z i).1 *
          EE V (f i) (z i).2 (z (σ.symm i)).2)) *
        ∏ i, (x (kk (z i).1) * y (kk (z i).2)) := by
    intro f
    rw [aeval_PP, aeval_PP, 𝖁                 , ← 𝔉                     ,
      ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => (Σ j, Fin (d j)) × A)
        (fun _ => (Σ j, Fin (d j)) × A)).sum_comp]
    refine 𝒞                rfl fun z _ => ?_
    rw [ent_inv, 𝒪                      , 𝒪                      , map_mul]
    simp only [ent, Equiv.arrowProdEquivProdArrow_apply]
    simp only [SemidirectProduct.equivProd]
    simp
    ring
  rw [𝒞                rfl fun f _ => step f, 𝒸              ]
  have step2 : ∀ z : Fin n → ((Σ j, Fin (d j)) × A) × ((Σ j, Fin (d j)) × A),
      (∑ f : Fin n → H, algebraMap ℂ R (∏ i, (EE V (f i)⁻¹ (z (σ.symm i)).1 (z i).1 *
          EE V (f i) (z i).2 (z (σ.symm i)).2)) * ∏ i, (x (kk (z i).1) * y (kk (z i).2))) =
      algebraMap ℂ R ((𝒜            H : ℂ) ^ n) * ((∏ i, algebraMap ℂ R (cc (z i))) *
        (fun w : Fin n → K × A × A => if ∀ i, w (σ.symm i) = w i then
        ∏ i, (x ((w i).1, (w i).2.1) * y ((w i).1, (w i).2.2)) else 0) (fun i => ZZ (z i))) := by
    intro z
    rw [← 𝓅             , ← map_sum, sum_prod_fun (fun i h => EE V h⁻¹ (z (σ.symm i)).1 (z i).1 *
          EE V h (z i).2 (z (σ.symm i)).2)]
    simp only [EE_schur V hV0 hV1]
    rw [prod_schur]
    by_cases hB : ∀ i, ZZ (z (σ.symm i)) = ZZ (z i)
    · rw [if_pos hB]
      simp only [if_pos hB, map_mul, map_prod, mul_assoc]
      by_cases hA : ∀ i, (z i).1.1 = (z i).2.1
      · simp only [ZZ, kk, hA]
      · push Not at hA
        obtain ⟨i, hi⟩ := hA
        rw [𝒹                   (𝒥               i) (by simp [cc, hi])]
        simp
    · rw [if_neg hB]
      simp [if_neg hB]
  rw [𝒞                rfl fun z _ => step2 z, ← 𝒰             ]
  congr 1
  refine fiber_sum ZZ (fun z => algebraMap ℂ R (cc z)) ?_
    (fun w : Fin n → K × A × A => if ∀ i, w (σ.symm i) = w i then
        ∏ i, (x ((w i).1, (w i).2.1) * y ((w i).1, (w i).2.2)) else 0)
  intro w
  rw [← map_one (algebraMap ℂ R), ← cc_sum hd w, map_sum]
  refine 𝒞                rfl fun z _ => ?_
  split_ifs <;> simp

end Burn2

section Count
variable {n : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

lemma exists_perm {w w' : Fin n → Q} (h : ∀ q, (𝒢.filter           (fun i => w i = q)).card =
    (𝒢.filter           (fun i => w' i = q)).card) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, w' (τ i) = w i := by
  have h1 : ∀ q, Nonempty ({i // w i = q} ≃ {i // w' i = q}) := by
    intro q
    rw [← 𝕐              , 𝓖                   , 𝓖                   ]
    exact h q
  let e := fun q => Classical.choice (h1 q)
  refine ⟨(Equiv.sigmaFiberEquiv w).symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv w')), fun i => ?_⟩
  exact (e (w i) ⟨i, rfl⟩).2

noncomputable def cont (w : Fin n → Q) : Q →₀ ℕ := ∑ i, Finsupp.single (w i) 1

lemma cont_apply (w : Fin n → Q) (q : Q) :
    cont w q = (𝒢.filter           (fun i => w i = q)).card := by
  simp only [cont, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [𝓏                 ]

lemma exists_cont (m : Q →₀ ℕ) (hm : ∑ q, m q = n) : ∃ w : Fin n → Q, cont w = m := by
  induction n generalizing m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext q
    have := (𝖄                      (s := 𝒢          ) (f := m)).1 hm q (𝒥               _)
    simp [cont, this]
  | succ n ih =>
    obtain ⟨q, hq⟩ : ∃ q, m q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hm
    have hle : Finsupp.single q 1 ≤ m := by
      rw [Finsupp.single_le_iff]; omega
    have h2 : m = (m - Finsupp.single q 1) + Finsupp.single q 1 := (tsub_add_cancel_of_le hle).symm
    obtain ⟨w, hw⟩ := ih (m - Finsupp.single q 1) (by
      have : ∑ p, m p = ∑ p, (m - Finsupp.single q 1 : Q →₀ ℕ) p + ∑ p, (Finsupp.single q 1 : Q →₀ ℕ) p := by
        rw [← 𝒯                     ]
        refine 𝒞                rfl fun p _ => ?_
        conv_lhs => rw [h2]
        rfl
      rw [hm] at this
      have h3 : ∑ p, (Finsupp.single q 1 : Q →₀ ℕ) p = 1 := by simp [Finsupp.single_apply]
      omega)
    refine ⟨Fin.snoc (α := fun _ => Q) w q, ?_⟩
    rw [h2, ← hw]
    simp [cont, Fin.sum_univ_castSucc]

lemma orbit_count (m : Q →₀ ℕ) (hm : ∑ q, m q = n) :
    ∑ σ : Equiv.Perm (Fin n), ∑ w : Fin n → Q, (if (∀ i, w (σ.symm i) = w i) ∧ cont w = m then 1 else 0)
      = n.factorial := by
  obtain ⟨w0, hw0⟩ := exists_cont m hm
  rw [𝒸              ]
  have h1 : ∀ w : Fin n → Q, (∑ σ : Equiv.Perm (Fin n),
      if (∀ i, w (σ.symm i) = w i) ∧ cont w = m then 1 else 0) =
      ∑ σ : Equiv.Perm (Fin n), if (fun i => w0 (σ i)) = w then 1 else 0 := by
    intro w
    by_cases hw : cont w = m
    · obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), ∀ i, w0 (τ i) = w i := exists_perm (fun q => by
        rw [← cont_apply, ← cont_apply, hw, hw0])
      rw [← Equiv.sum_comp ((Equiv.inv (Equiv.Perm (Fin n))).trans (Equiv.mulLeft τ))
        (fun σ : Equiv.Perm (Fin n) => if (fun i => w0 (σ i)) = w then 1 else 0)]
      refine 𝒞                rfl fun σ _ => ?_
      simp only [hw, and_true, Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft,
        Equiv.Perm.mul_apply, hτ, funext_iff]
      rfl
    · simp only [hw, and_false, if_false]
      rw [𝓯                    ]
      symm
      apply 𝒽                 
      intro σ _
      apply if_neg
      intro h
      apply hw
      rw [← h, ← hw0]
      unfold cont
      exact Equiv.sum_comp σ (fun i => Finsupp.single (w0 i) 1)
  rw [𝒞                rfl fun w _ => h1 w, 𝒸              ]
  simp [𝓢                ]

lemma hh_eq {R : Type} [CommRing R] (q : Q → R) :
    ∑ σ : Equiv.Perm (Fin n), ∑ w : Fin n → Q, (if ∀ i, w (σ.symm i) = w i then ∏ i, q (w i) else 0)
      = (n.factorial : R) * ∑ m ∈ (𝒢           : Finset Q).finsuppAntidiag n, m.prod fun t k => q t ^ k := by
  have h1 : ∀ w : Fin n → Q, cont w ∈ (𝒢           : Finset Q).finsuppAntidiag n := by
    intro w
    rw [𝓠                         ]
    refine ⟨?_, 𝓆                  _⟩
    simp only [cont, Finsupp.finsetSum_apply]
    rw [𝒸              ]
    simp [Finsupp.single_apply]
  have h2 : ∀ w : Fin n → Q, ∏ i, q (w i) = (cont w).prod fun t k => q t ^ k := by
    intro w
    unfold cont
    rw [← Finsupp.prod_finsetSum_index (h := fun t k => q t ^ k) (by simp)
      (by intros; rw [pow_add])]
    simp
  have h3 : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → Q),
      (if ∀ i, w (σ.symm i) = w i then ∏ i, q (w i) else 0) =
      ∑ m ∈ (𝒢           : Finset Q).finsuppAntidiag n,
        ((if (∀ i, w (σ.symm i) = w i) ∧ cont w = m then 1 else 0 : ℕ) : R) *
          m.prod fun t k => q t ^ k := by
    intro σ w
    rw [𝒱                    (cont w)]
    · rw [h2]; by_cases h : ∀ i, w (σ.symm i) = w i <;> simp [h]
    · intro m _ hm
      simp [hm.symm]
    · intro h; exact absurd (h1 w) h
  simp only [h3]
  rw [𝒰             ]
  have : ∀ σ : Equiv.Perm (Fin n), (∑ w : Fin n → Q, ∑ m ∈ (𝒢           : Finset Q).finsuppAntidiag n,
        ((if (∀ i, w (σ.symm i) = w i) ∧ cont w = m then 1 else 0 : ℕ) : R) *
          m.prod fun t k => q t ^ k) = ∑ m ∈ (𝒢           : Finset Q).finsuppAntidiag n, ∑ w : Fin n → Q,
        ((if (∀ i, w (σ.symm i) = w i) ∧ cont w = m then 1 else 0 : ℕ) : R) *
          m.prod fun t k => q t ^ k := fun σ => 𝒸              
  rw [𝒞                rfl fun σ _ => this σ, 𝒸              ]
  refine 𝒞                rfl fun m hm => ?_
  rw [← orbit_count m (𝓠.1                          hm).1]
  push_cast
  simp only [𝓅             ]

end Count
end OMA.Aux1803

namespace OMA.Aux1803
open scoped BigOperators

section Cauchy
open Polynomial in
noncomputable def pb {R : Type} [CommRing R] {N : ℕ} (y : Fin N → R) (b : Fin N) : R[X] :=
  ∏ c ∈ 𝒢.erase           b, (X - C (y c))

open Polynomial in
noncomputable def qb {R : Type} [CommRing R] {N : ℕ} (y : Fin N → R) (b : Fin N) : R[X] :=
  ∏ c ∈ 𝒢.erase           b, (1 - C (y c) * X)

variable {R : Type} [CommRing R] [IsDomain R] {N : ℕ}

open Polynomial in
omit [IsDomain R] in
lemma pb_monic (y : Fin N → R) (b : Fin N) : (pb y b).Monic := monic_prod_X_sub_C _ _

open Polynomial in
lemma pb_natDegree (y : Fin N → R) (b : Fin N) : (pb y b).natDegree = N - 1 := by
  rw [pb, natDegree_prod_of_monic _ _ (fun c _ => monic_X_sub_C _)]
  simp

open Polynomial in
lemma rev_aux (y : Fin N → R) (s : Finset (Fin N)) :
    (∏ c ∈ s, (X - C (y c))).reverse = ∏ c ∈ s, (1 - C (y c) * X) := by
  classical
  induction s using 𝖒                   with
  | empty =>
    simp only [𝖋                ]
    rw [← C_1, reverse_C]
  | insert a s ha ih =>
    rw [𝔙                  ha, 𝔙                  ha, reverse_mul_of_domain, ih]
    congr 1
    have : (X - C (y a)).natDegree = 1 := natDegree_X_sub_C _
    ext i
    rw [coeff_reverse, this]
    rcases i with _ | _ | i
    · rw [show revAt 1 0 = 1 from rfl]
      simp [coeff_X, coeff_C]
    · rw [show revAt 1 (0 + 1) = 0 from rfl]
      simp [coeff_X, coeff_C, coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
      simp [coeff_X, coeff_C, coeff_one]

open Polynomial in
lemma qb_coeff (y : Fin N → R) (b : Fin N) (i : Fin N) :
    (qb y b).coeff i = (pb y b).coeff (Fin.rev i) := by
  rw [qb, ← rev_aux, coeff_reverse]
  have := pb_natDegree y b
  rw [pb] at this
  rw [this, revAt_le (by omega)]
  simp only [pb]
  congr 1
  simp [Fin.val_rev]; omega

open Polynomial in
lemma qb_natDegree (y : Fin N → R) (b : Fin N) : (qb y b).natDegree ≤ N - 1 := by
  rw [qb, ← rev_aux]
  refine (reverse_natDegree_le _).trans ?_
  exact (pb_natDegree y b).le

omit [IsDomain R] in
lemma prod_pairs (y : Fin N → R) : ∏ b, ∏ c ∈ 𝒢.erase           b, (y b - y c) =
    (∏ b : Fin N, ∏ _c ∈ 𝓵          b, (-1 : R)) * (𝒬                  y).det * (𝒬                  y).det := by
  classical
  rw [𝓪                     ]
  have h1 : ∀ b : Fin N, ∏ c ∈ 𝒢.erase           b, (y b - y c) =
      (∏ c ∈ 𝓵          b, (y b - y c)) * ∏ c ∈ 𝔱          b, (y b - y c) := by
    intro b
    rw [← 𝔥                ]
    · refine 𝒵                 ?_ fun _ _ => rfl
      ext c
      simp only [𝖑               , 𝒥              , and_true, 𝓽               , 𝔭             ,
        𝔮             ]
      constructor
      · intro h; exact (lt_or_gt_of_ne h).symm
      · rintro (h | h)
        · exact h.ne'
        · exact h.ne
    · rw [𝓘                   ]
      intro c hc hc'
      simp only [𝔭             , 𝔮             ] at hc hc'
      exact absurd hc (not_lt.2 hc'.le)
  rw [𝒵                 rfl fun b _ => h1 b, 𝒪                      ]
  have h2 : ∏ b : Fin N, ∏ c ∈ 𝔱          b, (y b - y c) = ∏ c : Fin N, ∏ b ∈ 𝓵          c, (y b - y c) :=
    𝖌                 (by simp)
  rw [h2, ← 𝒪                      , ← 𝒪                      , ← 𝒪                      ]
  refine 𝒵                 rfl fun b _ => ?_
  rw [← 𝒪                      , ← 𝒪                      , ← 𝒪                      ]
  refine 𝒵                 rfl fun c _ => ?_
  ring

def cM (x y : Fin N → R) : Matrix (Fin N) (Fin N) R :=
  𝓲         fun a b => ∏ c ∈ 𝒢.erase           b, (1 - x a * y c)

def eps (N : ℕ) : ℤ := (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) *
  ∏ b : Fin N, ∏ _c ∈ 𝓵          b, (-1 : ℤ)

lemma eps_sq (N : ℕ) : eps N = 1 ∨ eps N = -1 := by
  have h1 : IsUnit (eps N) := by
    unfold eps
    refine IsUnit.mul (Units.isUnit _) ?_
    rw [IsUnit.prod_univ_iff]
    intro b
    rw [𝔦                ]
    exact (isUnit_one.neg).pow _
  exact Int.isUnit_iff.1 h1

open Polynomial in
lemma cM_det (x y : Fin N → R) (hy : 𝒩                  y) :
    (cM x y).det = (eps N : R) * (𝒬                  x).det * (𝒬                  y).det := by
  classical
  let P : Matrix (Fin N) (Fin N) R := 𝓲         fun i b => (pb y b).coeff i
  let M : Matrix (Fin N) (Fin N) R := P.submatrix Fin.revPerm id
  have hP : 𝒬                  y * P = 𝕯               fun b => ∏ c ∈ 𝒢.erase           b, (y b - y c) := by
    ext a b
    rw [𝓉               ]
    have hN : 0 < N := a.pos
    have : ∑ i : Fin N, 𝒬                  y a i * P i b = (pb y b).eval (y a) := by
      rw [eval_eq_sum_range' (n := N) (by rw [pb_natDegree]; omega), ← Fin.sum_univ_eq_sum_range
        (fun i => (pb y b).coeff i * y a ^ i)]
      refine 𝒞                rfl fun i _ => ?_
      simp [𝒾                       , P, mul_comm]
    rw [this, pb, eval_prod]
    by_cases hab : a = b
    · subst hab; simp
    · rw [𝕮                        _ hab]
      exact 𝒹                   (i := a) (by simp [hab]) (by simp)
  have hM : 𝒬                  x * M = cM x y := by
    ext a b
    rw [𝓉               ]
    have hN : 0 < N := a.pos
    have : ∑ i : Fin N, 𝒬                  x a i * M i b = (qb y b).eval (x a) := by
      rw [eval_eq_sum_range' (n := N) (by have := qb_natDegree y b; omega), ← Fin.sum_univ_eq_sum_range
        (fun i => (qb y b).coeff i * x a ^ i)]
      refine 𝒞                rfl fun i _ => ?_
      rw [qb_coeff]
      simp [𝒾                       , P, M, mul_comm]
    rw [this, qb, eval_prod, cM, 𝓙              ]
    refine 𝒵                 rfl fun c _ => ?_
    simp [mul_comm (x a)]
  have hdP := congrArg 𝕵          hP
  rw [𝔫             , 𝕴                  , prod_pairs] at hdP
  have hV : (𝒬                  y).det ≠ 0 := 𝕱.2                                  hy
  have hdP' : P.det = (∏ b : Fin N, ∏ _c ∈ 𝓵          b, (-1 : R)) * (𝒬                  y).det := by
    apply mul_left_cancel₀ hV
    rw [hdP]; ring
  have hMd : M.det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) * P.det :=
    𝕲                  _ _
  rw [← hM, 𝔫             , hMd, hdP', eps]
  push_cast
  ring

end Cauchy

section CauchyH
open PowerSeries
variable {R : Type} [CommRing R] [IsDomain R] {N : ℕ} {K : Type} [Fintype K] [DecidableEq K]

noncomputable def gs (q : R) : PowerSeries R := PowerSeries.mk fun n => q ^ n

omit [IsDomain R] in
lemma gs_mul (q : R) : (1 - C q * X) * gs q = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [gs]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp [gs, PowerSeries.coeff_one, pow_succ, mul_comm]

omit [IsDomain R] in
lemma prod_gs {T : Type} [DecidableEq T] (q : T → R) (U S : Finset T) (h : Disjoint U S) :
    (∏ t ∈ U, (1 - C (q t) * X)) * ∏ t ∈ U ∪ S, gs (q t) = ∏ t ∈ S, gs (q t) := by
  rw [𝔥                 h, ← mul_assoc, ← 𝒪                      ]
  simp [gs_mul]

/-- `D` -/
def DD (K : Type) [Fintype K] (N : ℕ) : ℕ := 𝒜            K * ∑ i : Fin N, (i : ℕ)

lemma cauchy_ps (x y : K → Fin N → R) (hy : ∀ j, 𝒩                  (y j)) :
    C (((eps N : R) ^ 𝒜            K) * (∏ j, (𝒬                  (x j)).det) *
      (∏ j, (𝒬                  (y j)).det)) * X ^ (DD K N) *
      ∏ t : K × Fin N × Fin N, gs (x t.1 t.2.1 * y t.1 t.2.2) =
    ∑ τ : K → Equiv.Perm (Fin N), C (∏ j, ((Equiv.Perm.sign (τ j) : ℤ) : R)) *
      ∏ p : K × Fin N, gs (x p.1 (τ p.1 p.2) * y p.1 p.2) := by
  classical
  let x' : K → Fin N → PowerSeries R := fun j a => C (x j a) * X
  let y' : K → Fin N → PowerSeries R := fun j a => C (y j a)
  have hy' : ∀ j, 𝒩                  (y' j) := fun j =>
    (PowerSeries.C_injective (R := R)).comp (hy j)
  have hx1 : ∀ j, (𝒬                  (x' j)).det = X ^ (∑ i : Fin N, (i : ℕ)) * C (𝒬                  (x j)).det := by
    intro j
    have : 𝒬                  (x' j) = 𝓲         fun a b : Fin N => (X : PowerSeries R) ^ (b : ℕ) *
        ((C : R →+* PowerSeries R).mapMatrix (𝒬                  (x j))) a b := by
      ext1 a b
      simp [𝒾                       , x', mul_pow, mul_comm]
    rw [this, 𝕳                 , ← RingHom.map_det, 𝖇                         ]
  have hy1 : ∀ j, (𝒬                  (y' j)).det = C (𝒬                  (y j)).det := by
    intro j
    rw [RingHom.map_det]
    congr 1
    ext1 a b
    simp [𝒾                       , y']
  have hdet : ∏ j, (cM (x' j) (y' j)).det = C (((eps N : R) ^ 𝒜            K) * (∏ j, (𝒬                  (x j)).det) *
      (∏ j, (𝒬                  (y j)).det)) * X ^ (DD K N) := by
    simp only [cM_det _ _ (hy' _), hx1, hy1, 𝒪                      , 𝔦                ,
      𝒶               , map_mul, map_prod, map_pow, map_intCast, DD, ← pow_mul]
    rw [mul_comm (𝒜            K)]
    ring
  rw [← hdet]
  have hexp : ∏ j, (cM (x' j) (y' j)).det = ∑ τ : K → Equiv.Perm (Fin N),
      C (∏ j, ((Equiv.Perm.sign (τ j) : ℤ) : R)) *
        ∏ j, ∏ b, ∏ c ∈ 𝒢.erase           b, (1 - x' j (τ j b) * y' j c) := by
    simp only [𝔟                ]
    rw [𝓰                   , 𝓭                    ]
    refine 𝒞                rfl fun τ _ => ?_
    rw [𝒪                      , map_prod]
    simp [cM]
  rw [hexp, 𝓅             ]
  refine 𝒞                rfl fun τ _ => ?_
  rw [mul_assoc]
  congr 1
  let e : K × Fin N → K × Fin N × Fin N := fun p => (p.1, τ p.1 p.2, p.2)
  have he : 𝒩                  e := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    simp only [e, Prod.mk.injEq] at h
    ext <;> simp [h.1, h.2.2]
  let S : Finset (K × Fin N × Fin N) := 𝒢.image           e
  have hS : ∏ p : K × Fin N, gs (x p.1 (τ p.1 p.2) * y p.1 p.2) =
      ∏ t ∈ S, gs (x t.1 t.2.1 * y t.1 t.2.2) := by
    rw [𝖈                 he.injOn]
  have hU : ∏ j, ∏ b, ∏ c ∈ 𝒢.erase           b, (1 - x' j (τ j b) * y' j c) =
      ∏ t ∈ Sᶜ, (1 - C (x t.1 t.2.1 * y t.1 t.2.2) * X) := by
    have h1 : ∀ j : K, ∀ b : Fin N, ∏ c ∈ 𝒢.erase           b, (1 - x' j (τ j b) * y' j c) =
        ∏ c : Fin N, if c = b then 1 else (1 - C (x j (τ j b) * y j c) * X) := by
      intro j b
      rw [← 𝖏                     𝒢           _ (𝒥               b), if_pos rfl, one_mul]
      refine 𝒵                 rfl fun c hc => ?_
      rw [if_neg (𝖎                      hc)]
      simp only [x', y', map_mul]; ring
    have h2 : ∏ t ∈ Sᶜ, (1 - C (x t.1 t.2.1 * y t.1 t.2.2) * X) =
        ∏ t : K × Fin N × Fin N, if t ∈ S then 1 else (1 - C (x t.1 t.2.1 * y t.1 t.2.2) * X) := by
      rw [← 𝖉                                      𝒢           (fun t => t ∈ S)]
      rw [𝔚                  (s := 𝒢.filter           (fun t => t ∈ S)) (by
        intro t ht; rw [if_pos (𝒦.1                 ht).2]), one_mul]
      refine 𝒵                 (by ext; simp) fun t ht => ?_
      rw [if_neg (𝒦.1                 ht).2]
    rw [h2, 𝓂                     ]
    refine 𝒵                 rfl fun j _ => ?_
    rw [𝓂                     ]
    conv_rhs => rw [← Equiv.prod_comp (τ j)]
    refine 𝒵                 rfl fun b _ => ?_
    rw [h1]
    refine 𝒵                 rfl fun c _ => ?_
    have : (j, τ j b, c) ∈ S ↔ c = b := by
      simp only [S, 𝒷               , 𝒥              , true_and, e, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨j', b'⟩, h1, h2, h3⟩
        simp only at h1 h2 h3
        subst h1 h3
        exact (τ j').injective h2
      · rintro rfl
        exact ⟨(j, c), rfl, rfl, rfl⟩
    simp [this]
  rw [hS, hU]
  have := prod_gs (fun t : K × Fin N × Fin N => x t.1 t.2.1 * y t.1 t.2.2) Sᶜ S disjoint_compl_left
  rw [show Sᶜ ∪ S = 𝒢           from by rw [𝕺                ]; exact 𝕹                  S] at this
  exact this

omit [IsDomain R] in
lemma coeff_prod_gs {T : Type} [Fintype T] [DecidableEq T] (q : T → R) (n : ℕ) :
    coeff n (∏ t : T, gs (q t)) =
      ∑ m ∈ (𝒢           : Finset T).finsuppAntidiag n, m.prod fun t k => q t ^ k := by
  rw [PowerSeries.coeff_prod]
  refine 𝒞                rfl fun m _ => ?_
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [gs]

lemma cauchy_h (x y : K → Fin N → R) (hy : ∀ j, 𝒩                  (y j)) (n : ℕ) :
    ((eps N : R) ^ 𝒜            K) * (∏ j, (𝒬                  (x j)).det) *
      (∏ j, (𝒬                  (y j)).det) *
      (∑ m ∈ (𝒢           : Finset (K × Fin N × Fin N)).finsuppAntidiag n,
        m.prod fun t k => (x t.1 t.2.1 * y t.1 t.2.2) ^ k) =
    ∑ τ : K → Equiv.Perm (Fin N), (∏ j, ((Equiv.Perm.sign (τ j) : ℤ) : R)) *
      ∑ m ∈ (𝒢           : Finset (K × Fin N)).finsuppAntidiag (n + DD K N),
        m.prod fun p k => (x p.1 (τ p.1 p.2) * y p.1 p.2) ^ k := by
  classical
  have := congrArg (coeff (n + DD K N)) (cauchy_ps x y hy)
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, coeff_prod_gs, map_sum] at this
  simp only [PowerSeries.coeff_C_mul, coeff_prod_gs] at this
  exact this

end CauchyH
end OMA.Aux1803

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators
open MvPolynomial

section Schur2
variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}

noncomputable def Del (K : Type) [Fintype K] (N : ℕ) : MvPolynomial (K × Fin N) ℂ :=
  ∏ j, (𝒬                  fun a : Fin N => (X (j, a) : MvPolynomial (K × Fin N) ℂ)).det

noncomputable def l0 (K : Type) [Fintype K] (N : ℕ) : K × Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => (p.2 : ℕ)

def eT (τ : K → Equiv.Perm (Fin N)) : Equiv.Perm (K × Fin N) :=
  Equiv.prodShear (Equiv.refl K) τ

omit [Fintype K] [DecidableEq K] in
lemma eT_apply (τ : K → Equiv.Perm (Fin N)) (p : K × Fin N) : eT τ p = (p.1, τ p.1 p.2) := rfl

def sg (τ : K → Equiv.Perm (Fin N)) : ℤ := ∏ j, (Equiv.Perm.sign (τ j) : ℤ)

def Strict (l : K × Fin N →₀ ℕ) : Prop := ∀ j, StrictMono fun a => l (j, a)

lemma perm_strict {τ : Equiv.Perm (Fin N)} (h : StrictMono τ) : τ = 1 := by
  ext a
  have h1 : ∀ a, a ≤ τ a := fun a => h.le_apply
  have h2 : StrictMono τ.symm := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    have := h.monotone hcon
    simp at this
    exact absurd hab (not_lt.2 this)
  have h3 : τ.symm (τ a) ≥ τ a := h2.le_apply
  simp at h3
  exact congrArg Fin.val (le_antisymm h3 (h1 a))

omit [Fintype K] [DecidableEq K] in
lemma strict_perm {l l' : K × Fin N →₀ ℕ} (hl : Strict l) (hl' : Strict l')
    {τ : K → Equiv.Perm (Fin N)} (h : l'.mapDomain (eT τ) = l) : τ = 1 ∧ l = l' := by
  have h1 : ∀ j a, l (j, τ j a) = l' (j, a) := by
    intro j a
    rw [← h]
    exact Finsupp.mapDomain_apply (eT τ).injective l' (j, a)
  have hτ : τ = 1 := by
    funext j
    refine perm_strict fun a b hab => ?_
    have := hl' j hab
    simp only [← h1] at this
    exact (hl j).lt_iff_lt.1 this
  refine ⟨hτ, ?_⟩
  ext ⟨j, a⟩
  rw [← h1, hτ]; rfl

lemma Del_eq : Del K N = ∑ τ : K → Equiv.Perm (Fin N),
    monomial ((l0 K N).mapDomain (eT τ)) ((sg τ : ℤ) : ℂ) := by
  unfold Del
  simp only [𝔟                , 𝒾                       ]
  rw [𝓰                   , 𝓭                    ]
  refine 𝒞                rfl fun τ _ => ?_
  rw [𝒪                      ]
  have h1 : (monomial ((l0 K N).mapDomain (eT τ)) ((sg τ : ℤ) : ℂ) : MvPolynomial (K × Fin N) ℂ) =
      C ((sg τ : ℤ) : ℂ) * rename (eT τ) (monomial (l0 K N) 1) := by
    rw [rename_monomial, C_mul_monomial, mul_one]
  rw [h1]
  congr 1
  · simp [sg]
  · rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp only [map_mul, map_one, one_mul, map_prod, map_pow, rename_X, eT_apply, C_1]
    rw [𝓂                     ]
    rfl

lemma strict_l0 : Strict (l0 K N) := fun _ _ _ h => h

lemma Del_coeff_l0 : coeff (l0 K N) (Del K N) = 1 := by
  rw [Del_eq, coeff_sum, 𝒱                    1]
  · rw [coeff_monomial, if_pos]
    · simp [sg]
    · have : eT (1 : K → Equiv.Perm (Fin N)) = Equiv.refl _ := by ext p <;> rfl
      rw [this]
      exact Finsupp.mapDomain_id
  · intro τ _ hτ
    rw [coeff_monomial, if_neg]
    intro h
    exact hτ (strict_perm strict_l0 strict_l0 h).1
  · simp

lemma Del_ne : Del K N ≠ 0 := by
  intro h
  have := Del_coeff_l0 (K := K) (N := N)
  rw [h] at this
  simp at this

lemma Del_int (l) : ∃ z : ℤ, coeff l (Del K N) = z := by
  rw [Del_eq, coeff_sum]
  refine ⟨∑ τ : K → Equiv.Perm (Fin N), if (l0 K N).mapDomain (eT τ) = l then sg τ else 0, ?_⟩
  push_cast
  refine 𝒞                rfl fun τ _ => ?_
  rw [coeff_monomial]

lemma sg_mul (τ τ' : K → Equiv.Perm (Fin N)) : sg (τ * τ') = sg τ * sg τ' := by
  simp [sg, 𝒪                      ]

lemma sg_sq (τ : K → Equiv.Perm (Fin N)) : sg τ * sg τ = 1 := by
  rw [sg, ← 𝒪                      ]
  refine 𝔚                  fun j _ => ?_
  rw [← Units.val_mul, Int.units_mul_self]; rfl

lemma Del_rename (τ : K → Equiv.Perm (Fin N)) :
    rename (eT τ) (Del K N) = C ((sg τ : ℤ) : ℂ) * Del K N := by
  rw [Del_eq, map_sum, 𝒰             , ← Equiv.sum_comp (Equiv.mulLeft τ)
    (fun τ' => C ((sg τ : ℤ) : ℂ) * monomial ((l0 K N).mapDomain (eT τ')) ((sg τ' : ℤ) : ℂ))]
  refine 𝒞                rfl fun τ' _ => ?_
  rw [rename_monomial, C_mul_monomial, Equiv.coe_mulLeft, sg_mul]
  have h1 : (l0 K N).mapDomain (eT (τ * τ')) = ((l0 K N).mapDomain (eT τ')).mapDomain (eT τ) := by
    rw [← Finsupp.mapDomain_comp]; rfl
  rw [h1]
  congr 1
  push_cast
  rw [← mul_assoc]
  have := sg_sq τ
  have h2 : ((sg τ : ℤ) : ℂ) * ((sg τ : ℤ) : ℂ) = 1 := by exact_mod_cast this
  rw [h2, one_mul]

variable {H : Type} [Group H] {n : ℕ} {d : K → ℕ}
  (V : H →* Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ)

noncomputable def chi (l : K × Fin N →₀ ℕ) (g : Wreath H n) : ℂ :=
  coeff l (Del K N * PP (EE V) kk g)

variable (hV0 : ∀ h p q, p.1 ≠ q.1 → V h p q = 0)

include hV0 in
lemma PP_rename (τ : K → Equiv.Perm (Fin N)) (g : Wreath H n) :
    rename (eT τ) (PP (EE V) (kk (A := Fin N)) g) = PP (EE V) kk g := by
  let e : ((Σ j, Fin (d j)) × Fin N) ≃ ((Σ j, Fin (d j)) × Fin N) :=
    Equiv.prodShear (Equiv.refl _) (fun p => τ p.1)
  have he : ∀ h p q, EE V h (e p) (e q) = EE V h p q := by
    intro h p q
    by_cases h1 : p.1.1 = q.1.1
    · rw [EE_apply, EE_apply]
      have : (e p).2 = (e q).2 ↔ p.2 = q.2 := by
        show τ p.1.1 p.2 = τ q.1.1 q.2 ↔ _
        rw [h1]; simp
      simp only [this]
      rfl
    · rw [EE_grade V hV0, EE_grade V hV0]
      · intro h2; exact h1 (congrArg Prod.fst h2)
      · intro h2; exact h1 (congrArg Prod.fst h2)
  unfold PP
  rw [map_sum, ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) e)
    (fun u => monomial (wt kk u) (ent (EE V) g u u))]
  refine 𝒞                rfl fun u _ => ?_
  rw [rename_monomial]
  congr 1
  · unfold wt
    simp only [← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
    simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    rfl
  · simp only [ent]
    refine 𝒵                 rfl fun i _ => ?_
    simp only [Equiv.arrowCongr_apply, 𝔒                  , Equiv.refl_symm, Equiv.refl_apply, he]

include hV0 in
lemma chi_perm (τ : K → Equiv.Perm (Fin N)) (l : K × Fin N →₀ ℕ) (g : Wreath H n) :
    chi V (l.mapDomain (eT τ)) g = (sg τ : ℂ) * chi V l g := by
  have h1 : rename (eT τ) (Del K N * PP (EE V) kk g) = C ((sg τ : ℤ) : ℂ) * (Del K N * PP (EE V) kk g) := by
    rw [map_mul, Del_rename, PP_rename V hV0, mul_assoc]
  have h2 := congrArg (coeff (l.mapDomain (eT τ))) h1
  rw [coeff_rename_mapDomain _ (eT τ).injective, coeff_C_mul] at h2
  unfold chi
  rw [h2, ← mul_assoc]
  have h3 : ((sg τ : ℤ) : ℂ) * ((sg τ : ℤ) : ℂ) = 1 := by exact_mod_cast sg_sq τ
  rw [h3, one_mul]

include hV0 in
lemma chi_zero {l : K × Fin N →₀ ℕ} {j : K} {a b : Fin N} (hab : a ≠ b) (h : l (j, a) = l (j, b))
    (g : Wreath H n) : chi V l g = 0 := by
  let τ : K → Equiv.Perm (Fin N) := 𝕆               1 j (Equiv.swap a b)
  have h1 : sg τ = -1 := by
    rw [sg, 𝖊                     j]
    · simp [τ, Equiv.Perm.sign_swap hab]
    · intro j' _ hj; simp [τ, hj]
    · simp
  have h2 : l.mapDomain (eT τ) = l := by
    ext ⟨j', c⟩
    have : (j', c) = eT τ (j', τ j' c) := by
      rw [eT_apply]
      by_cases hj : j' = j
      · subst hj; simp [τ]
      · simp [τ, hj]
    conv_lhs => rw [this]
    rw [Finsupp.mapDomain_apply (eT τ).injective]
    by_cases hj : j' = j
    · subst hj
      simp only [τ, 𝕄                   ]
      rcases eq_or_ne c a with rfl | hca
      · simp [h]
      rcases eq_or_ne c b with rfl | hcb
      · simp [h]
      rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
    · simp [τ, hj]
  have h3 := chi_perm V hV0 τ l g
  rw [h2, h1] at h3
  push_cast at h3
  linear_combination h3 / 2

/-- branching, raw form -/
lemma chi_std {g : Wreath H n} {g' : Wreath H (n+1)} (hs : IsStd g g') (l : K × Fin N →₀ ℕ) :
    chi V l g' = ∑ p : K × Fin N, (d p.1 : ℂ) *
      (if l p = 0 then 0 else chi V (l - Finsupp.single p 1) g) := by
  unfold chi
  rw [PP_std hs, ← mul_assoc]
  have h1 : (∑ q : (Σ j, Fin (d j)) × Fin N, (X (kk q) : MvPolynomial (K × Fin N) ℂ)) =
      ∑ p : K × Fin N, C (d p.1 : ℂ) * X p := by
    rw [𝒴                    , 𝓶                , 𝒴                    ]
    refine 𝒞                rfl fun j _ => ?_
    simp only [kk]
    simp [𝒰             ]
  rw [h1, 𝒰             , coeff_sum]
  refine 𝒞                rfl fun p _ => ?_
  rw [← mul_assoc, mul_comm _ (C _), mul_assoc, coeff_C_mul, coeff_mul_X']
  congr 1
  simp [Finsupp.mem_support_iff]

include hV0 in
lemma chi_isVirtual (l : K × Fin N →₀ ℕ) : ∃ (s : Finset ((K × Fin N →₀ ℕ) × (K × Fin N →₀ ℕ)))
    (z : (K × Fin N →₀ ℕ) × (K × Fin N →₀ ℕ) → ℤ)
    (F : (K × Fin N →₀ ℕ) × (K × Fin N →₀ ℕ) → Wreath H n → ℂ),
    (∀ i ∈ s, IsChar (F i)) ∧ ∀ g, chi V l g = ∑ i ∈ s, (z i : ℂ) * F i g := by
  choose z hz using Del_int (K := K) (N := N)
  refine ⟨Finset.HasAntidiagonal.antidiagonal l, fun i => z i.1, fun i g => coeff i.2 (PP (EE V) kk g), ?_, ?_⟩
  · intro i _
    exact isChar_coeff (EE_grade V hV0) _
  · intro g
    unfold chi
    rw [coeff_mul]
    exact 𝒞                rfl fun i _ => by rw [hz]

variable [Fintype H] [DecidableEq H]

include hV0 in
lemma chi_inv (l : K × Fin N →₀ ℕ) (g : Wreath H n) : chi V l g⁻¹ = star (chi V l g) := by
  obtain ⟨s, z, F, hF, h⟩ := chi_isVirtual (n := n) V hV0 l
  rw [h, h, star_sum]
  refine 𝒞                rfl fun i hi => ?_
  rw [(hF i hi).inv g]; simp

variable (hV1 : ∀ p q s t, p.1 = q.1 → s.1 = t.1 → ∑ h, V h⁻¹ p q * V h s t =
        if p = t ∧ q = s then (𝒜            H : ℂ) / d p.1 else 0)

include hV0 hV1 in
lemma chi_orth (hd : ∀ j, 0 < d j) {l l' : K × Fin N →₀ ℕ} (hl : Strict l) (hl' : Strict l')
    (hsum : ∑ p, l' p = n + DD K N) :
    ((eps N : ℤ) : ℂ) ^ 𝒜            K * ∑ g : Wreath H n, chi V l g⁻¹ * chi V l' g =
      ((𝒜            H : ℂ) ^ n * n.factorial) * if l = l' then 1 else 0 := by
  classical
  let x : K × Fin N → (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)) := fun p => X p
  let y : K × Fin N → (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)) := fun p => C (X p : (MvPolynomial (K × Fin N) ℂ))
  have hx : ∀ p : (MvPolynomial (K × Fin N) ℂ), aeval x p = map (C : ℂ →+* (MvPolynomial (K × Fin N) ℂ)) p := by
    intro p
    have : ((aeval x : (MvPolynomial (K × Fin N) ℂ) →ₐ[ℂ] (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) : (MvPolynomial (K × Fin N) ℂ) →+* (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) = map (C : ℂ →+* (MvPolynomial (K × Fin N) ℂ)) :=
      ringHom_ext (fun r => by simp) (fun i => by simp [x])
    exact RingHom.congr_fun this p
  have hy : ∀ p : (MvPolynomial (K × Fin N) ℂ), aeval y p = (C p : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) := by
    intro p
    have : ((aeval y : (MvPolynomial (K × Fin N) ℂ) →ₐ[ℂ] (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) : (MvPolynomial (K × Fin N) ℂ) →+* (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) = (C : (MvPolynomial (K × Fin N) ℂ) →+* (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) :=
      ringHom_ext (fun r => by simp) (fun i => by simp [y])
    exact RingHom.congr_fun this p
  have hyinj : ∀ j, 𝒩                  (fun a : Fin N => y (j, a)) := by
    intro j a b hab
    have h1 := C_injective _ _ hab
    have h2 := X_injective h1
    simpa using h2
  have hb := burn V hV0 hV1 hd (n := n) x y
  rw [hh_eq (fun t : K × Fin N × Fin N => x (t.1, t.2.1) * y (t.1, t.2.2))] at hb
  have hc := cauchy_h (fun j a => x (j, a)) (fun j a => y (j, a)) hyinj n
  have hDx : ∏ j, (𝒬                  fun a => x (j, a)).det = map (C : ℂ →+* (MvPolynomial (K × Fin N) ℂ)) (Del K N) := by
    rw [Del, map_prod]
    refine 𝒵                 rfl fun j _ => ?_
    rw [RingHom.map_det]
    congr 1
    ext1 a b
    simp [𝒾                       , x]
  have hDy : ∏ j, (𝒬                  fun a => y (j, a)).det = (C (Del K N) : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) := by
    rw [Del, map_prod]
    refine 𝒵                 rfl fun j _ => ?_
    rw [RingHom.map_det]
    congr 1
    ext1 a b
    simp [𝒾                       , y]
  rw [hDx, hDy] at hc
  have hmain : ((eps N : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)))) ^ 𝒜            K * ∑ g : Wreath H n,
      map (C : ℂ →+* (MvPolynomial (K × Fin N) ℂ)) (Del K N * PP (EE V) kk g⁻¹) * C (Del K N * PP (EE V) kk g) =
      algebraMap ℂ (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)) ((𝒜            H : ℂ) ^ n) * ((n.factorial : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) *
        ∑ τ : K → Equiv.Perm (Fin N), (∏ j, ((Equiv.Perm.sign (τ j) : ℤ) : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)))) *
      ∑ m ∈ (𝒢           : Finset (K × Fin N)).finsuppAntidiag (n + DD K N),
        m.prod fun p k => (x (p.1, τ p.1 p.2) * y (p.1, p.2)) ^ k) := by
    rw [← hc]
    have : ∀ g : Wreath H n, map (C : ℂ →+* (MvPolynomial (K × Fin N) ℂ)) (Del K N * PP (EE V) kk g⁻¹) * (C (Del K N * PP (EE V) kk g) : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) =
      (map (C : ℂ →+* (MvPolynomial (K × Fin N) ℂ)) (Del K N) * C (Del K N)) * (aeval x (PP (EE V) kk g⁻¹) * aeval y (PP (EE V) kk g)) := by
      intro g
      rw [hx, hy, map_mul, map_mul]; ring
    rw [𝒞                rfl fun g _ => this g, ← 𝒰             , hb]
    ring
  have hcoef := congrArg (fun p : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)) => coeff l' (coeff l p)) hmain
  beta_reduce at hcoef
  have e1 : ((eps N : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)))) ^ 𝒜            K = C (C (((eps N : ℤ) : ℂ) ^ 𝒜            K)) := by
    simp
  have e2 : algebraMap ℂ (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)) ((𝒜            H : ℂ) ^ n) = C (C ((𝒜            H : ℂ) ^ n)) := rfl
  have e3 : (n.factorial : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))) = C (C (n.factorial : ℂ)) := by simp
  rw [e1, e2, e3, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul] at hcoef
  have e4 : coeff l' (coeff l (∑ g : Wreath H n,
      map (C : ℂ →+* (MvPolynomial (K × Fin N) ℂ)) (Del K N * PP (EE V) kk g⁻¹) * (C (Del K N * PP (EE V) kk g) : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ))))) =
      ∑ g : Wreath H n, chi V l g⁻¹ * chi V l' g := by
    rw [coeff_sum, coeff_sum]
    refine 𝒞                rfl fun g _ => ?_
    rw [mul_comm, coeff_C_mul, coeff_map, mul_comm, coeff_C_mul]
    rfl
  rw [e4] at hcoef
  rw [hcoef, mul_assoc]
  congr 2
  rw [coeff_sum, coeff_sum]
  have e5 : ∀ (τ : K → Equiv.Perm (Fin N)) (m : K × Fin N →₀ ℕ),
      (m.prod fun p k => (x (p.1, τ p.1 p.2) * y (p.1, p.2)) ^ k) =
      monomial (m.mapDomain (eT τ)) (monomial m (1 : ℂ) : (MvPolynomial (K × Fin N) ℂ)) := by
    intro τ m
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [mul_pow, 𝒪                      ]
    have a1 : ∏ p : K × Fin N, x (p.1, τ p.1 p.2) ^ m p = monomial (m.mapDomain (eT τ)) (1 : (MvPolynomial (K × Fin N) ℂ)) := by
      rw [← rename_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      simp only [map_mul, map_prod, map_pow, rename_X, C_1, map_one, one_mul]
      rfl
    have a2 : ∏ p : K × Fin N, y (p.1, p.2) ^ m p = C (monomial m (1 : ℂ) : (MvPolynomial (K × Fin N) ℂ)) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      simp only [map_mul, map_prod, map_pow, C_1, map_one, one_mul]
      rfl
    rw [a1, a2, mul_comm, C_mul_monomial, mul_one]
  have e6 : ∀ τ : K → Equiv.Perm (Fin N), (∏ j, ((Equiv.Perm.sign (τ j) : ℤ) : (MvPolynomial (K × Fin N) (MvPolynomial (K × Fin N) ℂ)))) = C (C ((sg τ : ℤ) : ℂ)) := by
    intro τ; simp [sg]
  simp only [e5, e6, coeff_C_mul, coeff_sum, coeff_monomial]
  have e7 : ∀ (τ : K → Equiv.Perm (Fin N)) (m : K × Fin N →₀ ℕ),
      coeff l' (if m.mapDomain (eT τ) = l then (monomial m (1 : ℂ) : (MvPolynomial (K × Fin N) ℂ)) else 0) =
      if l = l' ∧ τ = 1 ∧ m = l' then 1 else 0 := by
    intro τ m
    by_cases h1 : m.mapDomain (eT τ) = l
    · rw [if_pos h1, coeff_monomial]
      by_cases h2 : m = l'
      · subst h2
        obtain ⟨h3, h4⟩ := strict_perm hl hl' h1
        simp [h3, h4]
      · simp [h2]
    · rw [if_neg h1, if_neg]
      · simp
      · rintro ⟨h2, h3, h4⟩
        apply h1
        subst h3 h4 h2
        have : eT (1 : K → Equiv.Perm (Fin N)) = Equiv.refl _ := by ext p <;> rfl
        rw [this]
        exact Finsupp.mapDomain_id
  simp only [e7]
  by_cases hll : l = l'
  · rw [if_pos hll]
    rw [𝒱                    1]
    · rw [𝒱                    l']
      · simp [hll, sg]
      · intro m _ hm; simp [hm]
      · intro h
        exact absurd (𝓠.2                          ⟨hsum, 𝓆                  _⟩) h
    · intro τ _ hτ; simp [hτ]
    · simp
  · simp [hll]

end Schur2
end OMA.Aux1803

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators
open MvPolynomial

section Schur3
variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {n : ℕ} {d : K → ℕ}
  (V : H →* Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ)
  (hV0 : ∀ h p q, p.1 ≠ q.1 → V h p q = 0)
  (hV1 : ∀ p q s t, p.1 = q.1 → s.1 = t.1 → ∑ h, V h⁻¹ p q * V h s t =
        if p = t ∧ q = s then (𝒜            H : ℂ) / d p.1 else 0)

omit [Group H] in
lemma card_wr [Group H] : 𝒜            (Wreath H n) = 𝒜            H ^ n * n.factorial := by
  rw [𝓜                  (SemidirectProduct.equivProd (N := Fin n → H) (G := Equiv.Perm (Fin n))
    (φ := wreathAction H n))]
  simp [𝓢                ]

include hV0 hV1 in
lemma eps_one (hd : ∀ j, 0 < d j) {l : K × Fin N →₀ ℕ} (hl : Strict l)
    (hsum : ∑ p, l p = n + DD K N) : ((eps N : ℤ) : ℂ) ^ 𝒜            K = 1 := by
  have h := chi_orth V hV0 hV1 hd hl hl hsum
  rw [if_pos rfl, mul_one] at h
  have h1 : ((eps N : ℤ)) ^ 𝒜            K = 1 ∨ ((eps N : ℤ)) ^ 𝒜            K = -1 := by
    rcases eps_sq N with h | h
    · left; rw [h, one_pow]
    · rw [h]; exact neg_one_pow_eq_or ℤ _
  rcases h1 with h1 | h1
  · exact_mod_cast h1
  · exfalso
    have h2 : ((eps N : ℤ) : ℂ) ^ 𝒜            K = -1 := by exact_mod_cast h1
    rw [h2] at h
    have h3 : ∑ g : Wreath H n, chi V l g⁻¹ * chi V l g =
        ((∑ g : Wreath H n, 𝓈              (chi V l g) : ℝ) : ℂ) := by
      push_cast
      refine 𝒞                rfl fun g _ => ?_
      rw [chi_inv V hV0, 𝓇                              ]; rfl
    rw [h3] at h
    have h4 : (-1 : ℝ) * (∑ g : Wreath H n, 𝓈              (chi V l g)) =
        (𝒜            H : ℝ) ^ n * n.factorial := by exact_mod_cast h
    have h5 : 0 ≤ ∑ g : Wreath H n, 𝓈              (chi V l g) :=
      𝖀                 fun _ _ => 𝔏                     _
    have h6 : (0:ℝ) < (𝒜            H : ℝ) ^ n * n.factorial := by
      have : (0:ℝ) < 𝒜            H := by exact_mod_cast 𝓋               
      positivity
    linarith

include hV0 hV1 in
lemma chi_inner (hd : ∀ j, 0 < d j) {l l' : K × Fin N →₀ ℕ} (hl : Strict l) (hl' : Strict l')
    (hsum : ∑ p, l' p = n + DD K N) :
    ∑ g : Wreath H n, star (chi V l g) * chi V l' g =
      (𝒜            (Wreath H n) : ℂ) * if l = l' then 1 else 0 := by
  have h := chi_orth V hV0 hV1 hd hl hl' hsum
  rw [eps_one V hV0 hV1 hd hl' hsum, one_mul] at h
  simp only [chi_inv V hV0] at h
  rw [h, card_wr]
  push_cast
  rfl

omit [Fintype K] [DecidableEq K] in
lemma strict_ge {l : K × Fin N →₀ ℕ} (hl : Strict l) (j : K) (a : Fin N) : (a : ℕ) ≤ l (j, a) := by
  obtain ⟨a, ha⟩ := a
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := ih (by omega)
    have h2 : l (j, ⟨a, by omega⟩) < l (j, ⟨a + 1, ha⟩) := hl j (by simp)
    simp only at h1 h2 ⊢
    omega

omit [DecidableEq K] in
lemma sum_l0 : ∑ p, l0 K N p = DD K N := by
  rw [𝒴                    ]
  simp [l0, DD]

omit [Fintype H] [DecidableEq H] in
lemma PP_zero (g : Wreath H 0) : PP (EE V (A := Fin N)) kk g = 1 := by
  simp [PP, wt, ent]

omit [Fintype H] [DecidableEq H] in
lemma std_one : IsStd (1 : Wreath H n) (1 : Wreath H (n+1)) :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, rfl⟩

omit [Fintype H] [DecidableEq H] in
include hV0 in
lemma chi_pos (hd : ∀ j, 0 < d j) (n : ℕ) : ∀ {l : K × Fin N →₀ ℕ}, Strict l →
    ∑ p, l p = n + DD K N → ∃ m : ℕ, 0 < m ∧ chi V l (1 : Wreath H n) = m := by
  induction n with
  | zero =>
    intro l hl hsum
    have : l = l0 K N := by
      have h1 : ∀ p ∈ 𝒢          , l0 K N p ≤ l p := fun p _ => strict_ge hl p.1 p.2
      have h2 := (𝓛                           h1).1 (by rw [sum_l0, hsum]; simp)
      ext p
      exact (h2 p (𝒥               _)).symm
    refine ⟨1, one_pos, ?_⟩
    rw [chi, PP_zero, mul_one, this, Del_coeff_l0]; simp
  | succ n ih =>
    intro l hl hsum
    rw [chi_std V std_one]
    have hterm : ∀ p : K × Fin N, ∃ m : ℕ, (d p.1 : ℂ) *
      (if l p = 0 then 0 else chi V (l - Finsupp.single p 1) (1 : Wreath H n)) = m ∧
        (Strict (l - Finsupp.single p 1) → l p ≠ 0 → 0 < m) := by
      intro p
      by_cases h0 : l p = 0
      · exact ⟨0, by simp [h0], fun _ h => absurd h0 h⟩
      rw [if_neg h0]
      by_cases hs : Strict (l - Finsupp.single p 1)
      · obtain ⟨m, hm, hm'⟩ := ih hs (by
          have : l = (l - Finsupp.single p 1) + Finsupp.single p 1 :=
            (tsub_add_cancel_of_le (by rw [Finsupp.single_le_iff]; omega)).symm
          have h2 : ∑ q, l q = ∑ q, (l - Finsupp.single p 1 : K × Fin N →₀ ℕ) q + ∑ q, (Finsupp.single p 1 : K × Fin N →₀ ℕ) q := by
            rw [← 𝒯                     ]
            refine 𝒞                rfl fun q _ => ?_
            conv_lhs => rw [this]
            rfl
          have h3 : ∑ q, (Finsupp.single p 1 : K × Fin N →₀ ℕ) q = 1 := by simp [Finsupp.single_apply]
          omega)
        exact ⟨d p.1 * m, by rw [hm']; push_cast; rfl, fun _ _ => Nat.mul_pos (hd _) hm⟩
      · refine ⟨0, ?_, fun h => absurd h hs⟩
        obtain ⟨j, hj⟩ := not_forall.1 hs
        have hni : ¬ 𝒩                  (fun a => (l - Finsupp.single p 1 : K × Fin N →₀ ℕ) (j, a)) := by
          intro hinj
          apply hj
          refine Monotone.strictMono_of_injective ?_ hinj
          intro a b hab
          rcases hab.eq_or_lt with rfl | hab
          · rfl
          have := hl j hab
          simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          simp only at this
          split_ifs <;> omega
        simp only [𝒩                 , not_forall] at hni
        obtain ⟨a, b, h1, h2⟩ := hni
        rw [chi_zero V hV0 h2 h1]; simp
    choose m hm hm' using hterm
    refine ⟨∑ p, m p, ?_, by push_cast; exact 𝒞                rfl fun p _ => hm p⟩
    -- a removable cell
    have hex : ∃ p : K × Fin N, (p.2 : ℕ) < l p := by
      by_contra hcon
      push Not at hcon
      have : ∑ p, l p ≤ ∑ p, l0 K N p := 𝓦                 fun p _ => hcon p
      rw [sum_l0, hsum] at this
      omega
    obtain ⟨⟨j, a⟩, hja⟩ := hex
    let S := 𝒢.filter           fun b : Fin N => (b : ℕ) < l (j, b)
    have hS : S.Nonempty := ⟨a, by simpa [S] using hja⟩
    let b := S.min' hS
    have hb : (b : ℕ) < l (j, b) := (𝒦.1                 (S.min'_mem hS)).2
    have hmin : ∀ c, c < b → l (j, c) = c := by
      intro c hc
      by_contra hne
      have h1 := strict_ge hl j c
      have : c ∈ S := by simp only [S, 𝒦                , 𝒥              , true_and]; omega
      exact absurd (S.min'_le c this) (not_le.2 hc)
    have hst : Strict (l - Finsupp.single (j, b) 1) := by
      intro j' c e hce
      have h1 := hl j' hce
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Prod.mk.injEq]
      simp only at h1
      by_cases hj : j = j'
      · subst hj
        by_cases hbe : b = e
        · subst hbe
          have h2 := hmin c hce
          have h3 : (c : ℕ) < (b : ℕ) := hce
          have : ¬ (b = c) := fun h => absurd hce (by rw [h]; exact lt_irrefl _)
          simp [this]
          omega
        · simp [hbe]
          split_ifs <;> omega
      · simp [hj, h1]
    have := hm' (j, b) hst (by omega)
    exact lt_of_lt_of_le this (𝔔                    (fun _ _ => 𝔴           _) (𝒥               _))

omit [DecidableEq K] in
lemma Del_hom : (Del K N).IsHomogeneous (DD K N) := by
  classical
  rw [Del_eq]
  refine IsHomogeneous.sum _ _ _ fun τ _ => ?_
  refine isHomogeneous_monomial _ ?_
  rw [← sum_l0, Finsupp.degree_eq_sum, ← Equiv.sum_comp (eT τ)]
  exact 𝒞                rfl fun p _ => Finsupp.mapDomain_apply (eT τ).injective _ _

omit [Fintype H] [DecidableEq H] in
lemma PP_hom (g : Wreath H n) : (PP (EE V (A := Fin N)) kk g).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun u _ => ?_
  refine isHomogeneous_monomial _ ?_
  simp [wt, map_sum]

omit [Fintype H] [DecidableEq H] in
lemma chi_deg {l : K × Fin N →₀ ℕ} {g : Wreath H n} (h : chi V l g ≠ 0) : ∑ p, l p = n + DD K N := by
  have h1 := ((Del_hom (K := K) (N := N)).mul (PP_hom (n := n) (N := N) V g)) h
  simp [Finsupp.weight_apply, Finsupp.sum_fintype] at h1
  omega

omit [Fintype H] [DecidableEq H] in
include hV0 in
lemma chi_all_zero [Fintype (Wreath H n)] (ψ : Wreath H n → ℂ)
    (hψ : ∀ l : K × Fin N →₀ ℕ, Strict l → ∑ p, l p = n + DD K N → ∑ g, ψ g * chi V l g = 0)
    (l : K × Fin N →₀ ℕ) : ∑ g, ψ g * chi V l g = 0 := by
  by_cases hinj : ∀ j, 𝒩                  fun a => l (j, a)
  swap
  · push Not at hinj
    obtain ⟨j, hj⟩ := hinj
    simp only [𝒩                 , not_forall] at hj
    obtain ⟨a, b, h1, h2⟩ := hj
    refine 𝒽                  fun g _ => ?_
    rw [chi_zero V hV0 h2 h1, mul_zero]
  by_cases hsum : ∑ p, l p = n + DD K N
  swap
  · refine 𝒽                  fun g _ => ?_
    by_cases h : chi V l g = 0
    · rw [h, mul_zero]
    · exact absurd (chi_deg V h) hsum
  let s : K → Equiv.Perm (Fin N) := fun j => Tuple.sort fun a => l (j, a)
  let l' := l.mapDomain (eT (s⁻¹))
  have hl' : ∀ j a, l' (j, a) = l (j, s j a) := by
    intro j a
    have : (j, a) = eT (s⁻¹) (j, s j a) := by simp [eT_apply]
    simp only [l']
    conv_lhs => rw [this]
    exact Finsupp.mapDomain_apply (eT _).injective _ _
  have hstr : Strict l' := by
    intro j
    have h1 : Monotone fun a => l' (j, a) := by
      simp only [hl']
      exact Tuple.monotone_sort fun a => l (j, a)
    refine h1.strictMono_of_injective ?_
    simp only [hl']
    exact (hinj j).comp (s j).injective
  have h1 := hψ l' hstr (by
    rw [← hsum, 𝒴                    , 𝒴                    ]
    refine 𝒞                rfl fun j _ => ?_
    simp only [hl']
    exact Equiv.sum_comp (s j) fun a => l (j, a))
  simp only [l', chi_perm V hV0] at h1
  have h2 : ((sg s⁻¹ : ℤ) : ℂ) * ∑ g, ψ g * chi V l g = 0 := by
    rw [← h1, 𝒰             ]
    exact 𝒞                rfl fun g _ => by ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have h3 := sg_sq s⁻¹
    have h4 : sg s⁻¹ = 0 := by exact_mod_cast h
    rw [h4] at h3
    simp at h3
  · exact h

include hV0 in
lemma complete (hN : n ≤ N)
    (hreg : ∀ h, ∑ p, (d p.1 : ℂ) * V h p p = if h = 1 then (𝒜            H : ℂ) else 0)
    (ψ : Wreath H n → ℂ)
    (hψ : ∀ l : K × Fin N →₀ ℕ, Strict l → ∑ p, l p = n + DD K N → ∑ g, ψ g * chi V l g = 0) :
    ψ 1 = 0 := by
  classical
  have hall := chi_all_zero V hV0 ψ hψ
  have hQ : ∑ g, C (ψ g) * PP (EE V (A := Fin N)) kk g = 0 := by
    have : Del K N * ∑ g, C (ψ g) * PP (EE V (A := Fin N)) kk g = 0 := by
      ext l
      rw [𝒰             , coeff_sum, coeff_zero, ← hall l]
      refine 𝒞                rfl fun g _ => ?_
      rw [← mul_assoc, mul_comm (Del K N), mul_assoc, coeff_C_mul]
      rfl
    exact (mul_eq_zero.1 this).resolve_left Del_ne
  let x : K × Fin N → MvPolynomial (Fin N) ℂ := fun p => C (d p.1 : ℂ) * X p.2
  have h1 := congrArg (aeval x) hQ
  rw [map_sum, map_zero] at h1
  let ι : Fin n → Fin N := Fin.castLE hN
  have hι : 𝒩                  ι := Fin.castLE_injective hN
  let μ := cont ι
  have h2 := congrArg (coeff μ) h1
  rw [coeff_sum, coeff_zero] at h2
  have hco : ∀ g : Wreath H n, coeff μ (aeval x (PP (EE V) kk g)) =
      ∑ p : Fin n → Σ j, Fin (d j), ∑ a : Fin n → Fin N, if cont a = μ then
        (∏ i, (d (p i).1 : ℂ)) * ∏ i, EE V (g.left i) (p i, a i) (p (g.right.symm i), a (g.right.symm i)) else 0 := by
    intro g
    rw [aeval_PP, coeff_sum, ← 𝔉                     ,
      ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => (Σ j, Fin (d j))) (fun _ => Fin N)).sum_comp]
    refine 𝒞                rfl fun u _ => ?_
    have h3 : ∏ i, x (kk (u i)) = monomial (cont fun i => (u i).2) (∏ i, (d (u i).1.1 : ℂ)) := by
      simp only [x, kk, 𝒪                      ]
      have : ∏ i, (X (u i).2 : MvPolynomial (Fin N) ℂ) = monomial (cont fun i => (u i).2) 1 := by
        simp only [X, cont]
        rw [monomial_sum_one]
      rw [this, ← map_prod, C_mul_monomial, mul_one]
    rw [h3]
    rw [show algebraMap ℂ (MvPolynomial (Fin N) ℂ) (ent (EE V) g u u) = C (ent (EE V) g u u) from rfl,
      C_mul_monomial, coeff_monomial]
    simp only [Equiv.arrowProdEquivProdArrow_apply, ent]
    split_ifs
    · rw [mul_comm]
    · rfl
  have hinj : ∀ a : Fin n → Fin N, cont a = μ → 𝒩                  a := by
    intro a ha i i' hii
    have h3 := DFunLike.congr_fun ha (a i)
    simp only [μ] at h3
    rw [cont_apply, cont_apply] at h3
    have h4 : (𝒢.filter           fun i' => ι i' = a i).card ≤ 1 := by
      rw [𝔛                 ]
      intro x hx y hy
      exact hι ((𝒦.1                 hx).2.trans (𝒦.1                 hy).2.symm)
    rw [← h3, 𝔛                 ] at h4
    exact h4 i (by simp) i' (by simp [hii])
  let cN : ℕ := (𝒢.filter           fun a : Fin n → Fin N => cont a = μ).card
  have hcN : 0 < cN := 𝓀.2               ⟨ι, by simp [μ]⟩
  have hval : ∀ g : Wreath H n, coeff μ (aeval x (PP (EE V) kk g)) =
      if g = 1 then (cN : ℂ) * (𝒜            H : ℂ) ^ n else 0 := by
    intro g
    rw [hco]
    by_cases hσ : g.right = 1
    · have h5 : ∀ (p : Fin n → Σ j, Fin (d j)) (a : Fin n → Fin N),
          ∏ i, EE V (g.left i) (p i, a i) (p (g.right.symm i), a (g.right.symm i)) =
          ∏ i, V (g.left i) (p i) (p i) := by
        intro p a
        rw [hσ]
        refine 𝒵                 rfl fun i _ => ?_
        rw [EE_apply]
        exact if_pos rfl
      simp only [h5]
      have h6 : ∀ p : Fin n → Σ j, Fin (d j), (∑ a : Fin n → Fin N, if cont a = μ then
        (∏ i, (d (p i).1 : ℂ)) * ∏ i, V (g.left i) (p i) (p i) else 0) =
          (cN : ℂ) * ∏ i, ((d (p i).1 : ℂ) * V (g.left i) (p i) (p i)) := by
        intro p
        rw [← 𝓸                , 𝒻               , nsmul_eq_mul, 𝒪                      ]
      simp only [h6]
      rw [← 𝒰             , sum_prod_fun (fun i p => (d p.1 : ℂ) * V (g.left i) p p)]
      simp only [hreg]
      by_cases hf : g.left = 1
      · have : g = 1 := SemidirectProduct.ext hf hσ
        rw [if_pos this, hf]
        simp
      · have : g ≠ 1 := fun h => hf (by rw [h]; rfl)
        rw [if_neg this]
        obtain ⟨i, hi⟩ := 𝓼.1               hf
        rw [𝒹                   (𝒥               i) (if_neg hi), mul_zero]
    · have : g ≠ 1 := fun h => hσ (by rw [h]; rfl)
      rw [if_neg this]
      refine 𝒽                  fun p _ => 𝒽                  fun a _ => ?_
      split_ifs with ha
      · obtain ⟨i, hi⟩ : ∃ i, g.right.symm i ≠ i := by
          by_contra hcon
          push Not at hcon
          apply hσ
          ext i
          have := hcon (g.right i)
          rw [Equiv.symm_apply_apply] at this
          rw [← this]; rfl
        refine mul_eq_zero_of_right _ (𝒹                   (𝒥               i) ?_)
        rw [EE_apply, if_neg]
        intro h
        exact hi (hinj a ha h).symm
      · rfl
  have h3 : ∀ g : Wreath H n, coeff μ (aeval x (C (ψ g) * PP (EE V) kk g)) =
      ψ g * if g = 1 then (cN : ℂ) * (𝒜            H : ℂ) ^ n else 0 := by
    intro g
    rw [← hval, map_mul, aeval_C]
    exact coeff_C_mul _ _ _
  simp only [h3] at h2
  clear_value cN
  simp at h2
  rcases h2 with h | h
  · exact h
  · omega

end Schur3
end OMA.Aux1803

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators
open MvPolynomial

section Diagrams
variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}

lemma yd_row_lt {Y : YoungDiagram} (hY : Y.cells.card ≤ N) {i c : ℕ} (h : (i, c) ∈ Y) : i < N := by
  rw [YoungDiagram.mem_iff_lt_colLen] at h
  have : Y.colLen c ≤ Y.cells.card := by
    rw [YoungDiagram.colLen_eq_card]
    exact 𝒿                   (𝔖                    _ _)
  omega

lemma yd_rowLen_zero {Y : YoungDiagram} (hY : Y.cells.card ≤ N) {i : ℕ} (hi : N ≤ i) :
    Y.rowLen i = 0 := by
  by_contra h
  have : (i, 0) ∈ Y := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
  have := yd_row_lt hY this
  omega

lemma yd_ext {Y Z : YoungDiagram} (h : ∀ i, Y.rowLen i = Z.rowLen i) : Y = Z := by
  ext ⟨i, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h]

lemma yd_card {Y : YoungDiagram} (hY : ∀ i c, (i, c) ∈ Y → i < N) :
    ∑ a : Fin N, Y.rowLen (N - 1 - a) = Y.cells.card := by
  rw [Fin.sum_univ_eq_sum_range (fun a => Y.rowLen (N - 1 - a)), 𝕽                       ]
  rw [𝖜                                 (f := Prod.fst) (t := 𝔊            N)]
  · refine 𝒞                rfl fun i _ => ?_
    rw [YoungDiagram.rowLen_eq_card]
    rfl
  · rintro ⟨i, c⟩ h
    exact 𝔬.2              (𝖐.2                (hY i c h))

noncomputable def ell (N : ℕ) (Y : K → YoungDiagram) : K × Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => (Y p.1).rowLen (N - 1 - p.2) + p.2

omit [DecidableEq K] in
lemma ell_apply (Y : K → YoungDiagram) (j : K) (a : Fin N) :
    ell N Y (j, a) = (Y j).rowLen (N - 1 - a) + a := rfl

omit [DecidableEq K] in
lemma ell_strict (Y : K → YoungDiagram) : Strict (ell N Y) := by
  intro j a b hab
  simp only [ell_apply]
  have := (Y j).rowLen_anti (N - 1 - b) (N - 1 - a) (by have : (a:ℕ) < b := hab; omega)
  have : (a:ℕ) < b := hab
  omega

omit [DecidableEq K] in
lemma ell_row_sum {Y : K → YoungDiagram} {j : K} (hY : (Y j).cells.card ≤ N) :
    ∑ a, ell N Y (j, a) = (Y j).cells.card + ∑ a : Fin N, (a : ℕ) := by
  simp only [ell_apply, 𝒯                     ]
  rw [yd_card fun i c h => yd_row_lt hY h]

omit [DecidableEq K] in
lemma ell_sum {Y : K → YoungDiagram} (hY : ∀ j, (Y j).cells.card ≤ N) :
    ∑ p, ell N Y p = (∑ j, (Y j).cells.card) + DD K N := by
  rw [𝒴                    ]
  rw [𝒞                rfl fun j _ => ell_row_sum (hY j), 𝒯                     ]
  simp [DD]

omit [DecidableEq K] in
lemma ell_inj_row {Y Z : K → YoungDiagram} {j : K} (hY : (Y j).cells.card ≤ N)
    (hZ : (Z j).cells.card ≤ N) (h : ∀ a, ell N Y (j, a) = ell N Z (j, a)) : Y j = Z j := by
  refine yd_ext fun i => ?_
  by_cases hi : N ≤ i
  · rw [yd_rowLen_zero hY hi, yd_rowLen_zero hZ hi]
  · have := h ⟨N - 1 - i, by omega⟩
    simp only [ell_apply] at this
    rw [show N - 1 - (N - 1 - i) = i by omega] at this
    omega

omit [DecidableEq K] in
lemma strict_gap {l : K × Fin N →₀ ℕ} (hl : Strict l) (j : K) {a b : ℕ} (hab : a ≤ b) (hb : b < N) :
    l (j, ⟨a, by omega⟩) + (b - a) ≤ l (j, ⟨b, hb⟩) := by
  induction b, hab using 𝓬                with
  | base => simp
  | succ b hab ih =>
    have h1 := ih (by omega)
    have h2 : l (j, ⟨b, by omega⟩) < l (j, ⟨b + 1, hb⟩) := hl j (by simp)
    omega

omit [DecidableEq K] in
lemma ell_surj {l : K × Fin N →₀ ℕ} (hl : Strict l) : ∃ Y : K → YoungDiagram, ell N Y = l ∧
    ∀ j i c, (i, c) ∈ Y j → i < N := by
  have key : ∀ j, ∃ Y : YoungDiagram, (∀ i c, (i, c) ∈ Y → i < N) ∧
      ∀ a : Fin N, Y.rowLen (N - 1 - a) + a = l (j, a) := by
    intro j
    let f : ℕ → ℕ := fun i => if h : i < N then l (j, ⟨N - 1 - i, by omega⟩) - (N - 1 - i) else 0
    have hf : ∀ i i', i' ≤ i → f i ≤ f i' := by
      intro i i' hi
      simp only [f]
      split_ifs with h1 h2
      · have := strict_gap hl j (a := N - 1 - i) (b := N - 1 - i') (by omega) (by omega)
        omega
      · omega
      · omega
      · omega
    let Y : YoungDiagram :=
      { cells := (𝔊            N).sigma (fun i => 𝔊            (f i)) |>.map
          (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding
        isLowerSet := by
          rintro ⟨i, c⟩ ⟨i', c'⟩ hle h
          obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hle
          simp at h ⊢
          have := hf i i' h1
          omega }
    have hmem : ∀ i c, (i, c) ∈ Y ↔ i < N ∧ c < f i := by
      intro i c
      rw [← YoungDiagram.mem_cells]
      simp [Y]
    refine ⟨Y, fun i c h => ((hmem i c).1 h).1, fun a => ?_⟩
    have hr : Y.rowLen (N - 1 - a) = f (N - 1 - a) := by
      have : ∀ c, c < Y.rowLen (N - 1 - a) ↔ c < f (N - 1 - a) := by
        intro c
        rw [← YoungDiagram.mem_iff_lt_rowLen, hmem]
        have := a.2
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨by omega, h⟩
      have h1 := this (f (N - 1 - a))
      have h2 := this (Y.rowLen (N - 1 - a))
      omega
    rw [hr]
    have ha := a.2
    simp only [f]
    rw [dif_pos (by omega)]
    have h3 := strict_ge hl j a
    have h4 : (⟨N - 1 - (N - 1 - a), by omega⟩ : Fin N) = a := by ext; simp; omega
    rw [h4]
    omega
  choose Y hY1 hY2 using key
  refine ⟨Y, ?_, hY1⟩
  ext ⟨j, a⟩
  exact hY2 j a

omit [DecidableEq K] in
lemma ell_surj' {l : K × Fin N →₀ ℕ} (hl : Strict l) {n : ℕ} (hsum : ∑ p, l p = n + DD K N) :
    ∃ Y : K → YoungDiagram, ell N Y = l ∧ ∑ j, (Y j).cells.card = n := by
  obtain ⟨Y, h1, h2⟩ := ell_surj hl
  refine ⟨Y, h1, ?_⟩
  rw [← h1, 𝒴                    ] at hsum
  simp only [ell_apply, 𝒯                     ] at hsum
  simp only [yd_card (h2 _), DD] at hsum
  simp at hsum
  exact hsum

lemma edge_iff {Y Z : K → YoungDiagram} (hY : ∀ j, (Y j).cells.card ≤ N)
    (hZ : ∀ j, (Z j).cells.card ≤ N) (j : K) :
    ((∀ l, l ≠ j → Y l = Z l) ∧ Y j ≤ Z j ∧ (Z j).cells.card = (Y j).cells.card + 1) ↔
      ∃ a : Fin N, ell N Z = ell N Y + Finsupp.single (j, a) 1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hle : ∀ a : Fin N, ell N Y (j, a) ≤ ell N Z (j, a) := by
      intro a
      simp only [ell_apply]
      have : (Y j).rowLen (N - 1 - a) ≤ (Z j).rowLen (N - 1 - a) := by
        by_contra hcon
        push Not at hcon
        have h4 := h2 (YoungDiagram.mem_iff_lt_rowLen.2 hcon)
        have h5 := YoungDiagram.mem_iff_lt_rowLen.1 h4
        omega
      omega
    have hsum : ∑ a, ell N Z (j, a) = ∑ a, ell N Y (j, a) + 1 := by
      rw [ell_row_sum (hY j), ell_row_sum (hZ j)]; omega
    obtain ⟨a, ha⟩ : ∃ a, ell N Y (j, a) < ell N Z (j, a) := by
      by_contra hcon
      push Not at hcon
      have : ∑ a, ell N Z (j, a) ≤ ∑ a, ell N Y (j, a) := 𝓦                 fun a _ => hcon a
      omega
    refine ⟨a, ?_⟩
    have hle2 : ∀ b ∈ 𝒢          , ell N Y (j, b) + (if b = a then 1 else 0) ≤ ell N Z (j, b) := by
      intro b _
      split_ifs with hb
      · subst hb; omega
      · exact hle b
    have heq := (𝓛                           hle2).1 (by
      rw [𝒯                     , hsum]; simp)
    ext ⟨j', b⟩
    rw [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hj : j' = j
    · subst hj
      have := heq b (𝒥               _)
      rw [← this]
      simp [eq_comm]
    · have : ¬ ((j, a) = (j', b)) := fun h => hj (congrArg Prod.fst h).symm
      rw [if_neg this, add_zero, ell_apply, ell_apply, h1 j' hj]
  · rintro ⟨a, ha⟩
    have hap : ∀ q, ell N Z q = ell N Y q + if (j, a) = q then 1 else 0 := by
      intro q; rw [ha, Finsupp.add_apply, Finsupp.single_apply]
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      refine ell_inj_row (hY l) (hZ l) fun b => ?_
      rw [hap, if_neg fun h => hl (congrArg Prod.fst h).symm, add_zero]
    · rintro ⟨i, c⟩ hic
      have hic' : (i, c) ∈ Y j := hic
      have hi := yd_row_lt (hY j) hic'
      have h1 := hap (j, ⟨N - 1 - i, by omega⟩)
      simp only [ell_apply] at h1
      rw [show N - 1 - (N - 1 - i) = i by omega] at h1
      show (i, c) ∈ Z j
      rw [YoungDiagram.mem_iff_lt_rowLen] at hic' ⊢
      omega
    · have h1 := ell_row_sum (hY j)
      have h2 := ell_row_sum (hZ j)
      simp only [hap, 𝒯                     , h1] at h2
      simp at h2
      omega

end Diagrams

section Stab
variable {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
variable {H : Type} [Group H] {n : ℕ} {d : K → ℕ}
  (V : H →* Matrix (Σ j, Fin (d j)) (Σ j, Fin (d j)) ℂ)

noncomputable def xs (K : Type) (N : ℕ) (p : K × Fin (N+1)) : MvPolynomial (K × Fin N) ℂ :=
  Fin.cases (motive := fun _ => MvPolynomial (K × Fin N) ℂ) 0 (fun a => X (p.1, a)) p.2

lemma xs_zero (j : K) : xs K N (j, 0) = 0 := rfl
lemma xs_succ (j : K) (a : Fin N) : xs K N (j, a.succ) = X (j, a) := rfl

lemma coeff_stab {l : K × Fin (N+1) →₀ ℕ} {l' : K × Fin N →₀ ℕ} (h0 : ∀ j, l (j, 0) = 0)
    (hs : ∀ j a, l (j, Fin.succ a) = l' (j, a)) (p : MvPolynomial (K × Fin (N+1)) ℂ) :
    coeff l p = coeff l' (aeval (xs K N) p) := by
  induction p using 𝔸                          with
  | add p q ihp ihq => rw [map_add, coeff_add, coeff_add, ihp, ihq]
  | monomial m c =>
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), 𝓂                     ]
    simp only [Fin.prod_univ_succ, xs_zero, xs_succ]
    by_cases hm : ∀ j, m (j, 0) = 0
    · let m' : K × Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => m (p.1, p.2.succ)
      have : (algebraMap ℂ (MvPolynomial (K × Fin N) ℂ)) c * ∏ j, (0 ^ m (j, 0) * ∏ a : Fin N, X (j, a) ^ m (j, a.succ)) =
          monomial m' c := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), 𝓂                     ]
        simp [hm, m']
      rw [this, coeff_monomial, coeff_monomial]
      congr 1
      apply propext
      constructor
      · rintro rfl
        ext ⟨j, a⟩
        simp [m', hs]
      · rintro h
        ext ⟨j, a⟩
        refine Fin.cases ?_ (fun a => ?_) a
        · rw [hm, h0]
        · rw [hs, ← h]; rfl
    · push Not at hm
      obtain ⟨j, hj⟩ := hm
      rw [𝒹                   (𝒥               j) (by rw [zero_pow hj, zero_mul]), mul_zero,
        coeff_zero, coeff_monomial, if_neg]
      rintro rfl
      exact hj (h0 j)

omit [DecidableEq K] in
lemma Del_stab : aeval (xs K N) (Del K (N+1)) = (∏ p : K × Fin N, X p) * Del K N := by
  rw [Del, map_prod, 𝓂                     , Del, ← 𝒪                      ]
  refine 𝒵                 rfl fun j _ => ?_
  have : aeval (xs K N) (𝒬                  fun a : Fin (N+1) => (X (j, a) : MvPolynomial (K × Fin (N+1)) ℂ)).det
      = (𝒬                  fun a : Fin (N+1) => xs K N (j, a)).det := by
    rw [AlgHom.map_det]
    congr 1
    ext1 a b
    simp [𝒾                       ]
  rw [this, 𝓪                     , 𝓪                     , Fin.prod_univ_succ]
  simp only [Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, xs_zero, xs_succ, sub_zero]

lemma PP_stab (g : Wreath H n) : aeval (xs K N) (PP (EE V (A := Fin (N+1))) kk g) = PP (EE V (A := Fin N)) kk g := by
  classical
  let x : K × Fin N → MvPolynomial (K × Fin N) ℂ := X
  have h1 : PP (EE V (A := Fin N)) kk g = aeval x (PP (EE V (A := Fin N)) kk g) := by
    simp [x]
  rw [h1, aeval_PP, aeval_PP]
  let em : (Fin n → (Σ j, Fin (d j)) × Fin N) → (Fin n → (Σ j, Fin (d j)) × Fin (N+1)) :=
    fun u i => ((u i).1, (u i).2.succ)
  have hem : 𝒩                  em := by
    intro u v h
    funext i
    have := congrFun h i
    simp only [em, Prod.mk.injEq, Fin.succ_inj] at this
    exact Prod.ext this.1 this.2
  symm
  rw [← 𝔤                 (𝓆                  (𝒢.image           em)), 𝖃                hem.injOn]
  · refine 𝒞                rfl fun u _ => ?_
    congr 2
    simp only [ent, EE_apply, em, Fin.succ_inj]
  · intro u _ hu
    obtain ⟨i, hi⟩ : ∃ i, (u i).2 = 0 := by
      by_contra hcon
      push Not at hcon
      apply hu
      rw [𝒷               ]
      refine ⟨fun i => ((u i).1, (u i).2.pred (hcon i)), 𝒥               _, ?_⟩
      funext i
      simp [em]
    rw [𝒹                   (𝒥               i), mul_zero]
    simp only [kk, hi]
    rfl

lemma chi_stab {Y : K → YoungDiagram} (hY : ∀ j, (Y j).cells.card ≤ N) (g : Wreath H n) :
    chi V (ell (N+1) Y) g = chi V (ell N Y) g := by
  unfold chi
  rw [coeff_stab (l' := ell N Y + Finsupp.equivFunOnFinite.symm (fun _ => 1)), map_mul, Del_stab,
    PP_stab]
  · have : (∏ p : K × Fin N, X p : MvPolynomial (K × Fin N) ℂ) =
        monomial (Finsupp.equivFunOnFinite.symm (fun _ => 1)) 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      simp
    rw [this, mul_assoc, add_comm, coeff_monomial_mul, one_mul]
  · intro j
    rw [ell_apply]
    simp [yd_rowLen_zero (hY j) le_rfl]
  · intro j a
    rw [ell_apply, Finsupp.add_apply, ell_apply]
    simp only [Fin.val_succ, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [show N + 1 - 1 - ((a:ℕ) + 1) = N - 1 - a by omega]
    omega

lemma chi_stab' {Y : K → YoungDiagram} {M : ℕ} (hMN : M ≤ N) (hY : ∀ j, (Y j).cells.card ≤ M) (g : Wreath H n) :
    chi V (ell N Y) g = chi V (ell M Y) g := by
  induction N, hMN using 𝓬                with
  | base => rfl
  | succ N hN ih => rw [chi_stab V (fun j => (hY j).trans hN), ih]

end Stab

section Final
variable {H : Type} [Group H] [Fintype H] [DecidableEq H]

lemma card_le_of_sum {k n : ℕ} (Y : DiagramsAt k n) (j : Fin k) : (Y.1 j).cells.card ≤ n := by
  refine le_trans ?_ Y.2.le
  exact 𝔔                    (f := fun j => (Y.1 j).cells.card) (fun _ _ => 𝔴           _) (𝒥               j)

theorem wreath_irr (H : Type) [Group H] [Fintype H] [DecidableEq H] :
    ∃ (k : ℕ) (d : Fin k → ℕ) (F : ∀ n, DiagramsAt k n ≃ IrreducibleCharacter (Wreath H n)),
      (∀ j, 0 < d j) ∧ ∀ n (s : Wreath H n → Wreath H (n+1)), (∀ g, IsStd g (s g)) →
        ∀ Y Z, ∑ g, star ((F n Y).val g) * (F (n+1) Z).val (s g) =
          (𝒜            (Wreath H n) : ℂ) * diagramEdges d Y Z := by
  classical
  obtain ⟨k, d, V, hd, hV0, hV1, hreg⟩ := exists_blocks H
  have hdsum : ∀ {n : ℕ} (Y : DiagramsAt k n) {N : ℕ}, n ≤ N → ∑ p, ell N Y.1 p = n + DD (Fin k) N := by
    intro n Y N hN
    rw [ell_sum fun j => (card_le_of_sum Y j).trans hN, Y.2]
  have hirr : ∀ n (Y : DiagramsAt k n), ∃ ψ : IrreducibleCharacter (Wreath H n),
      ψ.val = chi V (ell n Y.1) := by
    intro n Y
    obtain ⟨s, z, F, hF, h⟩ := chi_isVirtual (n := n) V hV0 (ell n Y.1)
    refine virtual_irr s z F hF _ h ?_ ?_
    · rw [chi_inner V hV0 hV1 hd (ell_strict _) (ell_strict _) (hdsum Y le_rfl)]
      simp
    · exact chi_pos V hV0 hd n (ell_strict _) (hdsum Y le_rfl)
  choose F hF using hirr
  have hcard : ∀ n, (𝒜            (Wreath H n) : ℂ) ≠ 0 := fun n => by simp
  have hbij : ∀ n, 𝓳                  (F n) := by
    intro n
    constructor
    · intro Y Z h
      have h1 := chi_inner V hV0 hV1 hd (ell_strict Y.1) (ell_strict Z.1) (hdsum Z le_rfl)
      rw [← hF, ← hF, h, irr_self] at h1
      have h2 : ell n Y.1 = ell n Z.1 := by
        by_contra hne
        rw [if_neg hne, mul_zero] at h1
        exact hcard n h1
      apply Subtype.ext
      funext j
      exact ell_inj_row (card_le_of_sum Y j) (card_le_of_sum Z j) fun a => by rw [h2]
    · intro ψ
      by_contra hcon
      push Not at hcon
      have := complete V hV0 (le_refl n) hreg (fun g => star (ψ.val g)) (by
        intro l hl hsum
        obtain ⟨Y, hY, hY2⟩ := ell_surj' hl hsum
        have h1 := irr_orth (hcon ⟨Y, hY2⟩).symm
        rw [hF, hY] at h1
        exact h1)
      obtain ⟨m, hm, hm'⟩ := irr_one ψ
      rw [hm'] at this
      simp at this
      omega
  refine ⟨k, d, fun n => Equiv.ofBijective (F n) (hbij n), hd, ?_⟩
  intro n s hs Y Z
  simp only [Equiv.ofBijective_apply, hF]
  have hYle := card_le_of_sum Y
  have hZle := card_le_of_sum Z
  have h1 : ∀ g : Wreath H n, chi V (ell n Y.1) g = chi V (ell (n+1) Y.1) g := fun g =>
    (chi_stab V hYle g).symm
  simp only [h1, chi_std V (hs _)]
  have h2 : ∀ p : Fin k × Fin (n+1), ∑ g : Wreath H n, star (chi V (ell (n+1) Y.1) g) *
      ((d p.1 : ℂ) * (if ell (n+1) Z.1 p = 0 then 0 else
        chi V (ell (n+1) Z.1 - Finsupp.single p 1) g)) =
      (𝒜            (Wreath H n) : ℂ) * if ell (n+1) Z.1 = ell (n+1) Y.1 + Finsupp.single p 1 then (d p.1 : ℂ) else 0 := by
    intro p
    by_cases h0 : ell (n+1) Z.1 p = 0
    · simp only [if_pos h0, mul_zero, 𝓯                    ]
      rw [if_neg, mul_zero]
      intro h
      rw [h] at h0
      simp at h0
    simp only [if_neg h0]
    have hZ : ell (n+1) Z.1 = (ell (n+1) Z.1 - Finsupp.single p 1) + Finsupp.single p 1 :=
      (tsub_add_cancel_of_le (by rw [Finsupp.single_le_iff]; omega)).symm
    have hiff : ell (n+1) Z.1 = ell (n+1) Y.1 + Finsupp.single p 1 ↔
        ell (n+1) Y.1 = ell (n+1) Z.1 - Finsupp.single p 1 := by
      constructor
      · intro h; rw [h, add_tsub_cancel_right]
      · intro h; rw [h]; exact hZ
    have h3 : ∑ g : Wreath H n, star (chi V (ell (n+1) Y.1) g) *
      ((d p.1 : ℂ) * chi V (ell (n+1) Z.1 - Finsupp.single p 1) g) = (d p.1 : ℂ) *
        ∑ g : Wreath H n, star (chi V (ell (n+1) Y.1) g) * chi V (ell (n+1) Z.1 - Finsupp.single p 1) g := by
      rw [𝒰             ]
      exact 𝒞                rfl fun g _ => by ring
    rw [h3]
    by_cases hst : Strict (ell (n+1) Z.1 - Finsupp.single p 1)
    · rw [chi_inner V hV0 hV1 hd (ell_strict _) hst]
      · simp only [hiff]
        split_ifs <;> ring
      · have h4 := hdsum Z le_rfl
        have h5 : ∑ q, ell (n+1) Z.1 q = ∑ q, (ell (n+1) Z.1 - Finsupp.single p 1 : Fin k × Fin (n+1) →₀ ℕ) q
            + ∑ q, (Finsupp.single p 1 : Fin k × Fin (n+1) →₀ ℕ) q := by
          rw [← 𝒯                     ]
          refine 𝒞                rfl fun q _ => ?_
          conv_lhs => rw [hZ]
          rfl
        have h6 : ∑ q, (Finsupp.single p 1 : Fin k × Fin (n+1) →₀ ℕ) q = 1 := by simp [Finsupp.single_apply]
        omega
    · rw [if_neg (fun h => hst (by rw [← hiff.1 h]; exact ell_strict _)), mul_zero]
      obtain ⟨j, hj⟩ := not_forall.1 hst
      have hni : ¬ 𝒩                  (fun a => (ell (n+1) Z.1 - Finsupp.single p 1 : Fin k × Fin (n+1) →₀ ℕ) (j, a)) := by
        intro hinj
        apply hj
        refine Monotone.strictMono_of_injective ?_ hinj
        intro a b hab
        rcases hab.eq_or_lt with rfl | hab
        · rfl
        have := ell_strict (N := n+1) Z.1 j hab
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        simp only at this
        split_ifs <;> omega
      simp only [𝒩                 , not_forall] at hni
      obtain ⟨a, b, h1, h2⟩ := hni
      simp only [chi_zero V hV0 h2 h1]
      simp
  simp only [𝒰             ]
  rw [𝒸              , 𝒞                rfl fun p _ => h2 p, ← 𝒰             ]
  congr 1
  rw [𝒴                    ]
  unfold diagramEdges
  refine 𝒞                rfl fun j _ => ?_
  have hedge := edge_iff (N := n+1) (fun j => (hYle j).trans (Nat.le_succ n)) hZle j
  by_cases hc : ∃ a : Fin (n+1), ell (n+1) Z.1 = ell (n+1) Y.1 + Finsupp.single (j, a) 1
  · rw [if_pos (hedge.2 hc)]
    obtain ⟨a, ha⟩ := hc
    rw [𝒱                    a]
    · rw [if_pos ha]
    · intro b _ hb
      rw [if_neg]
      intro h
      rw [ha] at h
      have h5 := add_left_cancel h
      have := (Finsupp.single_left_inj one_ne_zero).1 h5
      exact hb (congrArg Prod.snd this).symm
    · simp
  · rw [if_neg (fun h => hc (hedge.1 h))]
    refine 𝒽                  fun a _ => ?_
    rw [if_neg fun h => hc ⟨a, h⟩]

end Final
end OMA.Aux1803

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators

section Abs
open Classical in
lemma sum_fix {K X : Type} [Group K] [Fintype K] [Fintype X] [MulAction K X] :
    ∑ k : K, (𝒢.filter           fun z : X => k • z = z).card =
      ∑ z : X, (𝒢.filter           fun k : K => k • z = z).card := by
  simp only [𝓏                 ]
  exact 𝒸              

open Classical in
lemma stab_orbit {K X : Type} [Group K] [Fintype K] [Fintype X] [MulAction K X] (z : X) :
    (𝒢.filter           fun k : K => k • z = z).card *
      (𝒢.filter           fun w : X => w ∈ MulAction.orbit K z).card = 𝒜            K := by
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K z
  rw [← h, mul_comm]
  congr 1
  · rw [𝓖                   ]
  · rw [← 𝓖                   ]
    exact 𝓜                  (Equiv.refl _)

open Classical in
lemma orbit_sum {K X : Type} [Group K] [Fintype K] [Fintype X] [MulAction K X] (z : X) :
    ∑ w ∈ 𝒢.filter           (fun w : X => w ∈ MulAction.orbit K z),
      (𝒢.filter           fun k : K => k • w = w).card = 𝒜            K := by
  have h1 : ∀ w ∈ 𝒢.filter           (fun w : X => w ∈ MulAction.orbit K z),
      (𝒢.filter           fun k : K => k • w = w).card =
        (𝒢.filter           fun k : K => k • z = z).card := by
    intro w hw
    have hw' : MulAction.orbit K w = MulAction.orbit K z :=
      MulAction.orbit_eq_iff.2 (𝒦.1                 hw).2
    have h2 := stab_orbit (K := K) w
    have h3 := stab_orbit (K := K) z
    rw [hw'] at h2
    rw [← h3] at h2
    refine 𝔈                          ?_ h2
    exact 𝓀.2               ⟨z, by simp⟩
  rw [𝒞                rfl h1, 𝒻               , smul_eq_mul, mul_comm]
  exact stab_orbit z

open Classical in
/-- a group with few points outside one orbit but many orbits fixes all points outside. -/
lemma fix_outside {K X : Type} [Group K] [Fintype K] [Fintype X] [MulAction K X] {a : ℕ}
    (hsum : ∑ k : K, (𝒢.filter           fun z : X => k • z = z).card = (a + 1) * 𝒜            K)
    {S : Finset X} {z0 : X} (hS : ∀ z ∈ S, z ∈ MulAction.orbit K z0)
    (hcard : 𝒜            X ≤ a + S.card) :
    (∀ z, z ∉ MulAction.orbit K z0 → ∀ k : K, k • z = z) ∧
    (𝒢.filter           fun w : X => w ∈ MulAction.orbit K z0).card + a = 𝒜            X := by
  rw [sum_fix] at hsum
  set O := 𝒢.filter           fun w : X => w ∈ MulAction.orbit K z0 with hO
  have hSO : S ⊆ O := fun z hz => by simp [hO, hS z hz]
  have h1 := 𝖆                        O (fun z => (𝒢.filter           fun k : K => k • z = z).card)
  rw [orbit_sum z0, hsum] at h1
  have h2 : ∑ z ∈ Oᶜ, (𝒢.filter           fun k : K => k • z = z).card = a * 𝒜            K := by
    have : (a + 1) * 𝒜            K = 𝒜            K + a * 𝒜            K := by ring
    omega
  have h3 : Oᶜ.card ≤ a := by
    have := 𝒿                   hSO
    have := 𝔂                          O
    omega
  have hle : ∀ z ∈ Oᶜ, (𝒢.filter           fun k : K => k • z = z).card ≤ 𝒜            K :=
    fun z _ => 𝖗                   _
  have h4 := 𝓦                 hle
  rw [h2, 𝒻               , smul_eq_mul] at h4
  have hK : 0 < 𝒜            K := 𝓋               
  have h5 : a ≤ Oᶜ.card := 𝓍                          h4 hK
  have h6 : Oᶜ.card = a := le_antisymm h3 h5
  constructor
  · intro z hz k
    have h7 := (𝓛                           hle).1 (by
      rw [h2, 𝒻               , smul_eq_mul, h6])
    have h8 := h7 z (by simp [hO, hz])
    have h9 := 𝖔                      _ h8
    have : k ∈ (𝒢.filter           fun k : K => k • z = z) := by rw [h9]; simp
    exact (𝒦.1                 this).2
  · have := 𝔂                          O
    omega

open Classical in
lemma fix_outside' {K Γ X : Type} [Group K] [Fintype K] [Group Γ] [Fintype X] [MulAction Γ X] (f : K →* Γ) {a : ℕ}
    (hsum : ∑ k : K, (𝒢.filter           fun z : X => f k • z = z).card = (a + 1) * 𝒜            K)
    {S : Finset X} {z0 : X} (hS : ∀ z ∈ S, ∃ k, f k • z0 = z)
    (hcard : 𝒜            X ≤ a + S.card) :
    (∀ z, (¬ ∃ k, f k • z0 = z) → ∀ k : K, f k • z = z) ∧
    (𝒢.filter           fun w : X => ∃ k, f k • z0 = w).card + a = 𝒜            X := by
  let _ : MulAction K X := MulAction.compHom _ f
  obtain ⟨h1, h2⟩ := fix_outside (K := K) (z0 := z0) hsum hS hcard
  refine ⟨fun z hz k => h1 z hz k, ?_⟩
  rw [← h2]
  congr!

end Abs

section Tower
variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)] (i : ∀ n, G n →* G (n+1)) {r : ℕ}

abbrev Xq (n : ℕ) := G (n+1) ⧸ (i n).range

noncomputable instance xqFintype (n : ℕ) : Fintype (Xq i n) := 𝓻                _

open Classical in
noncomputable def qf : ∀ n, G n → ℕ
  | 0, _ => 0
  | n+1, x => (𝒢.filter           fun z : Xq i n => x • z = z).card

omit [∀ n, Fintype (G n)] in
lemma xq_fix_iff (n : ℕ) (x g : G (n+1)) :
    x • (QuotientGroup.mk g : Xq i n) = QuotientGroup.mk g ↔ ∃ a, i n a = g⁻¹ * x * g := by
  rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, smul_eq_mul, MonoidHom.mem_range]
  simp only [mul_assoc]

lemma induce_one (hi : ∀ n, 𝒩                  (i n)) (n : ℕ) (x : G (n+1)) :
    induce (i n) (fun _ => 1) x = qf i (n+1) x := by
  classical
  have h1 : ∀ g : G (n+1), (∑ a : G n, if g⁻¹ * x * g = i n a then (1:ℂ) else 0) =
      if x • (QuotientGroup.mk g : Xq i n) = QuotientGroup.mk g then 1 else 0 := by
    intro g
    rw [if_congr (xq_fix_iff i n x g) rfl rfl]
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      rw [← ha, 𝒱                    a]
      · simp
      · intro b _ hb
        exact if_neg fun h => hb (hi n h).symm
      · simp
    · refine 𝒽                  fun a _ => if_neg fun ha => h ⟨a, ha.symm⟩
  have h2 : (𝒢.filter           fun g : G (n+1) => x • (QuotientGroup.mk g : Xq i n) = QuotientGroup.mk g).card
      = 𝒜            (G n) * qf i (n+1) x := by
    have h3 := QuotientGroup.card_preimage_mk (i n).range {z : Xq i n | x • z = z}
    have hcG : 𝓣        (G n) = 𝒜            (G n) := 𝒲                       
    rw [𝔰              (MonoidHom.ofInjective (hi n)).toEquiv.symm, hcG] at h3
    rw [qf, ← 𝔯                (p := fun g : G (n+1) => x • (QuotientGroup.mk g : Xq i n) = QuotientGroup.mk g)
      _ (by intro; simp only [𝒦                , 𝒥              , true_and]), ← 𝔯                (p := fun z : Xq i n => x • z = z)
      _ (by intro; simp only [𝒦                , 𝒥              , true_and])]
    exact h3
  have h3 : induce (i n) (fun _ => 1) x = (∑ g : G (n+1), ∑ a : G n, if g⁻¹ * x * g = i n a then (1:ℂ) else 0) / 𝒜            (G n) := by
    unfold induce
    congr!
  rw [h3]
  simp only [h1]
  rw [← 𝓸                , 𝒻               , h2]
  have : (𝒜            (G n) : ℂ) ≠ 0 := by simp
  simp

variable (hcard0 : 𝒜            (G 0) = 1) (hi : ∀ n, 𝒩                  (i n)) (hr : 0 < r)
  (hT : IsDualTower i r)

include hi hT in
lemma qf_step (n : ℕ) (x : G n) : qf i (n+1) (i n x) = r + qf i n x := by
  rcases n with _ | n
  · have := hT.1 (fun _ => 1) (fun _ _ => rfl) x
    rw [induce_one i hi] at this
    simp only [mul_one] at this
    have h : qf i 1 (i 0 x) = r := by exact_mod_cast this
    simpa [qf] using h
  · have := hT.2 n (fun _ => 1) (fun _ _ => rfl) x
    have hc : ((fun _ => 1 : G (n+1) → ℂ) ∘ i n) = fun _ => 1 := rfl
    rw [hc, induce_one i hi, induce_one i hi] at this
    simp only [mul_one] at this
    have h : (qf i (n+1+1) (i (n+1) x) : ℂ) = ((r + qf i (n+1) x : ℕ) : ℂ) := by
      push_cast
      rw [← this]; ring
    exact_mod_cast h

lemma qf_conj (n : ℕ) (g x : G n) : qf i n (g * x * g⁻¹) = qf i n x := by
  rcases n with _ | n
  · rfl
  · unfold qf
    refine 𝔪               (fun z _ => g⁻¹ • z) ?_ ?_ ?_
    · intro z hz
      simp only [𝒦                , 𝒥              , true_and] at hz ⊢
      conv_rhs => rw [← hz]
      simp [smul_smul, mul_assoc]
    · intro a _ b _ h
      exact MulAction.injective g⁻¹ h
    · intro z hz
      simp only [𝒦                , 𝒥              , true_and] at hz
      refine ⟨g • z, ?_, by simp⟩
      simp only [𝒦                , 𝒥              , true_and]
      simp [mul_smul, hz]

lemma qf_pos {n : ℕ} {x : G (n+1)} (h : qf i (n+1) x ≠ 0) : ∃ g y, x = g * i n y * g⁻¹ := by
  unfold qf at h
  obtain ⟨z, hz⟩ := 𝖖.1                   h
  simp only [𝒦                , 𝒥              , true_and] at hz
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨a, ha⟩ := (xq_fix_iff i n x g).1 hz
  exact ⟨g, a, by rw [ha]; group⟩

include hcard0 hi hr hT in
lemma qf_props (n : ℕ) : ∀ x : G n, qf i n x ≤ r * n ∧ r ∣ qf i n x ∧ (qf i n x = r * n → x = 1) := by
  induction n with
  | zero =>
    intro x
    refine ⟨by simp [qf], by simp [qf], fun _ => ?_⟩
    have := 𝓁.1                                    hcard0.le
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro x
    by_cases h : qf i (n+1) x = 0
    · rw [h]
      refine ⟨by simp, by simp, fun h => ?_⟩
      have : 0 < r * (n+1) := by positivity
      omega
    · obtain ⟨g, y, rfl⟩ := qf_pos i h
      rw [qf_conj, qf_step i hi hT]
      obtain ⟨h1, h2, h3⟩ := ih y
      refine ⟨by rw [mul_add, mul_one]; omega, (Dvd.dvd.add (dvd_refl r) h2), fun h4 => ?_⟩
      rw [h3 (by rw [mul_add, mul_one] at h4; omega)]
      simp

include hi hT in
lemma qf_one (n : ℕ) : qf i n 1 = r * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := qf_step i hi hT n 1
    rw [map_one, ih] at this
    rw [this]; ring

include hi hT in
lemma card_Xq (n : ℕ) : 𝒜            (Xq i n) = r * (n+1) := by
  rw [← qf_one i hi hT (n+1), qf]
  simp

include hi hT in
lemma card_G_succ (n : ℕ) : 𝒜            (G (n+1)) = r * (n+1) * 𝒜            (G n) := by
  rw [← card_Xq i hi hT n, ← 𝒲                       , ← 𝒲                       ,
    ← 𝒲                       , Subgroup.card_eq_card_quotient_mul_card_subgroup (i n).range]
  rw [𝔰              (MonoidHom.ofInjective (hi n)).toEquiv.symm]

include hcard0 hi hT in
lemma card_G (n : ℕ) : 𝒜            (G n) = r ^ n * n.factorial := by
  induction n with
  | zero => simpa using hcard0
  | succ n ih => rw [card_G_succ i hi hT, ih, 𝓥                 ]; ring

lemma xq_trans (n : ℕ) (z w : Xq i n) : ∃ g : G (n+1), g • z = w := MulAction.exists_smul_eq _ z w

lemma sum_qf (n : ℕ) : ∑ x : G (n+1), qf i (n+1) x = 𝒜            (G (n+1)) := by
  classical
  have h := sum_fix (K := G (n+1)) (X := Xq i n)
  have h2 := orbit_sum (K := G (n+1)) (X := Xq i n) (QuotientGroup.mk 1)
  have h3 : (𝒢.filter           fun w : Xq i n => w ∈ MulAction.orbit (G (n+1)) (QuotientGroup.mk 1 : Xq i n)) = 𝒢           := by
    ext w
    simp only [𝒦                , 𝒥              , true_and, iff_true]
    exact xq_trans i n _ w
  rw [h3] at h2
  rw [← h2, ← h]
  unfold qf
  congr!

inductive Emb : (n N : ℕ) → (G n →* G N) → Prop
  | refl (n : ℕ) : Emb n n (MonoidHom.id _)
  | step {n N : ℕ} {f : G n →* G N} : Emb n N f → Emb n (N+1) ((i N).comp f)

variable {i}
omit [∀ n, Fintype (G n)] in
lemma Emb.le {n N : ℕ} {f : G n →* G N} (h : Emb i n N f) : n ≤ N := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => omega

omit [∀ n, Fintype (G n)] in
include hi in
lemma Emb.inj {n N : ℕ} {f : G n →* G N} (h : Emb i n N f) : 𝒩                  f := by
  induction h with
  | refl => exact fun _ _ h => h
  | step _ ih => exact (hi _).comp ih

include hi hT in
lemma Emb.q {n N : ℕ} {f : G n →* G N} (h : Emb i n N f) (x : G n) :
    qf i N (f x) = r * (N - n) + qf i n x := by
  induction h with
  | refl => simp
  | step h ih =>
    have := h.le
    rw [MonoidHom.comp_apply, qf_step i hi hT, ih, Nat.succ_sub this, Nat.mul_succ]
    ring

omit [∀ n, Fintype (G n)] in
lemma Emb.down_aux {m N : ℕ} {f : G m →* G N} (h : Emb i m N f) :
    match m, f with
    | 0, _ => True
    | n+1, f => Emb i n N (f.comp (i n)) := by
  induction h with
  | refl =>
    cases m with
    | zero => trivial
    | succ n => exact Emb.step (Emb.refl n)
  | step h ih =>
    cases m with
    | zero => trivial
    | succ n => exact Emb.step ih

omit [∀ n, Fintype (G n)] in
lemma Emb.down {n N : ℕ} {f : G (n+1) →* G N} (h : Emb i (n+1) N f) : Emb i n N (f.comp (i n)) := by
  exact Emb.down_aux h

omit [∀ n, Fintype (G n)] in
lemma Emb.ex {n N : ℕ} (h : n ≤ N) : ∃ f, Emb i n N f := by
  induction N, h using 𝓬                with
  | base => exact ⟨_, Emb.refl n⟩
  | succ N _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨_, Emb.step hf⟩


/-! elements of small support -/

variable (i) in
open Classical in
noncomputable def TT (r : ℕ) (M : ℕ) : Finset (G (M+1)) :=
  𝒢.filter           fun x => x ≠ 1 ∧ r * M ≤ qf i (M+1) x

variable (i) in
open Classical in
noncomputable def mv (M : ℕ) (x : G (M+1)) : Finset (Xq i M) :=
  𝒢.filter           fun z => x • z ≠ z

lemma mem_mv {M : ℕ} {x : G (M+1)} {z : Xq i M} : z ∈ mv i M x ↔ x • z ≠ z := by
  simp [mv]

lemma mem_TT {M : ℕ} {x : G (M+1)} : x ∈ TT i r M ↔ x ≠ 1 ∧ r * M ≤ qf i (M+1) x := by
  simp [TT]

include hi hT in
lemma mv_card (M : ℕ) (x : G (M+1)) : (mv i M x).card + qf i (M+1) x = r * (M+1) := by
  classical
  rw [← card_Xq i hi hT M, qf, mv, add_comm]
  exact 𝓱                                      _

include hcard0 hi hr hT in
lemma mv_card_TT {M : ℕ} {x : G (M+1)} (hx : x ∈ TT i r M) : (mv i M x).card = r := by
  rw [mem_TT] at hx
  have h1 := mv_card hi hT M x
  obtain ⟨h2, ⟨c, hc⟩, h3⟩ := qf_props i hcard0 hi hr hT (M+1) x
  rw [hc] at hx h1 h2 h3
  have h4 : M ≤ c := 𝔍                         hx.2 hr
  have h5 : c ≤ M + 1 := 𝔍                         h2 hr
  have h6 : c ≠ M + 1 := fun h => hx.1 (h3 (by rw [h]))
  have h7 : c = M := by omega
  rw [h7, mul_add, mul_one] at h1
  omega

include hcard0 hi hr hT in
lemma mv_card_le {M : ℕ} {x : G (M+1)} (hx : r * M ≤ qf i (M+1) x) : (mv i M x).card ≤ r := by
  have h1 := mv_card hi hT M x
  rw [mul_add, mul_one] at h1
  omega

lemma TT_conj {M : ℕ} (g : G (M+1)) {x : G (M+1)} (hx : x ∈ TT i r M) : g * x * g⁻¹ ∈ TT i r M := by
  rw [mem_TT] at hx ⊢
  rw [qf_conj]
  refine ⟨fun h => hx.1 ?_, hx.2⟩
  rw [mul_inv_eq_one] at h
  simpa using h

include hi hT in
lemma TT_step {M : ℕ} (y : G (M+1)) : i (M+1) y ∈ TT i r (M+1) ↔ y ∈ TT i r M := by
  rw [mem_TT, mem_TT, qf_step i hi hT]
  have : i (M+1) y = 1 ↔ y = 1 := by
    rw [← (i (M+1)).map_one]; exact (hi _).eq_iff
  rw [Ne, this, mul_add, mul_one]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

open Classical in
include hi hT in
lemma TT_fix_card (M : ℕ) (z : Xq i (M+1)) :
    ((TT i r (M+1)).filter fun x => x • z = z).card = (TT i r M).card := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  symm
  refine 𝔪               (fun y _ => g * i (M+1) y * g⁻¹) ?_ ?_ ?_
  · intro y hy
    rw [𝒦                ]
    refine ⟨TT_conj g ((TT_step hi hT y).2 hy), ?_⟩
    exact (xq_fix_iff i (M+1) _ g).2 ⟨y, by group⟩
  · intro a _ b _ h
    exact hi _ (mul_left_cancel (mul_right_cancel h))
  · intro x hx
    rw [𝒦                ] at hx
    obtain ⟨y, hy⟩ := (xq_fix_iff i (M+1) x g).1 hx.2
    refine ⟨y, ?_, by rw [hy]; group⟩
    rw [← TT_step hi hT, hy]
    have := TT_conj g⁻¹ hx.1
    simpa using this

include hcard0 hi hr hT in
lemma qf_TT {M : ℕ} {x : G (M+1)} (hx : x ∈ TT i r M) : qf i (M+1) x = r * M := by
  have h1 := mv_card hi hT M x
  have h2 := mv_card_TT hcard0 hi hr hT hx
  rw [h2, mul_add, mul_one] at h1
  omega

include hcard0 hi hr hT in
lemma TT_card (M : ℕ) : (TT i r M).card = (M+1) * (r-1) := by
  classical
  induction M with
  | zero =>
    have : TT i r 0 = 𝒢.erase           1 := by
      ext x; simp [mem_TT]
    rw [this, 𝖛                        (𝒥               _), 𝒶               , card_G i hcard0 hi hT]
    simp
  | succ M ih =>
    have h1 : ∑ x ∈ TT i r (M+1), qf i (M+1+1) x = ∑ z : Xq i (M+1), ((TT i r (M+1)).filter fun x => x • z = z).card := by
      simp only [qf, 𝓏                 ]
      exact 𝒸              
    rw [𝒞                rfl fun x hx => qf_TT hcard0 hi hr hT hx,
      𝒞                rfl fun z _ => TT_fix_card hi hT M z, 𝒻               , 𝒻               ,
      𝒶               , card_Xq i hi hT, ih, smul_eq_mul, smul_eq_mul] at h1
    have h2 : 0 < r * (M+1) := by positivity
    apply 𝔈                          h2
    rw [h1]; ring

open Classical in
include hcard0 hi hr hT in
lemma TT_mv_card (M : ℕ) (z : Xq i (M+1)) :
    ((TT i r (M+1)).filter fun x => x • z ≠ z).card = r - 1 := by
  have h1 := 𝓱                                      (s := TT i r (M+1)) (fun x => x • z = z)
  rw [TT_fix_card hi hT, TT_card hcard0 hi hr hT, TT_card hcard0 hi hr hT] at h1
  have : (M + 1 + 1) * (r-1) = (M+1) * (r-1) + (r-1) := by ring
  simp only [ne_eq]
  omega

open Classical in
include hcard0 hi hr hT in
lemma class_card {M : ℕ} {y : G (M+1)} (hy : y ∈ TT i r M) :
    M + 1 ≤ (𝒢.image           fun g => g * y * g⁻¹).card := by
  have h1 : (𝒢           : Finset (Xq i M)) ⊆ (𝒢.image           fun g => g * y * g⁻¹).biUnion (mv i M) := by
    intro z _
    obtain ⟨w, hw⟩ : (mv i M y).Nonempty := 𝓀.1               (by rw [mv_card_TT hcard0 hi hr hT hy]; exact hr)
    obtain ⟨g, hg⟩ := xq_trans i M w z
    rw [𝓊                 ]
    refine ⟨g * y * g⁻¹, 𝓐                       _ (𝒥               _), ?_⟩
    rw [mem_mv] at hw ⊢
    intro h
    apply hw
    rw [← hg, smul_smul] at h
    simp only [inv_mul_cancel_right, mul_smul] at h
    exact MulAction.injective g h
  have h2 := (𝒿                   h1).trans 𝓫                     
  rw [𝒞                rfl (g := fun _ => r), 𝒻               , 𝒶               , card_Xq i hi hT, smul_eq_mul, mul_comm] at h2
  · exact 𝓍                          h2 hr
  · intro x hx
    obtain ⟨g, _, rfl⟩ := 𝒷.1                hx
    exact mv_card_TT hcard0 hi hr hT (TT_conj g hy)

include hcard0 hi hr hT in
lemma TT_block_aux {M : ℕ} (hM : r * r * r < M + 1) {x0 y : G (M+1+1)} (hx0 : x0 ∈ TT i r (M+1))
    (hy : y ∈ TT i r (M+1)) {z w : Xq i (M+1)} (h1 : x0 • z ≠ z) (h2 : x0 • w ≠ w) (h3 : y • w ≠ w) :
    y • z ≠ z := by
  classical
  intro hyz
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨y', hy'⟩ := (xq_fix_iff i (M+1) y g).1 hyz
  have hyT : y' ∈ TT i r M := by
    rw [← TT_step hi hT, hy']
    simpa using TT_conj g⁻¹ hy
  let l : G (M+1) → G (M+1+1) := fun h => g * i (M+1) h * g⁻¹
  have hlz : ∀ h, l h • (QuotientGroup.mk g : Xq i (M+1)) = QuotientGroup.mk g := fun h =>
    (xq_fix_iff i (M+1) _ g).2 ⟨h, by simp only [l]; group⟩
  have hlinv : ∀ h, (l h)⁻¹ = l h⁻¹ := fun h => by simp only [l, map_inv]; group
  let O : Finset (Xq i (M+1)) := 𝒢.image           fun h => l h • w
  have hO : O.card ≤ (r - 1) * r := by
    have hsub : O ⊆ ((TT i r (M+1)).filter fun x => x • (QuotientGroup.mk g : Xq i (M+1)) ≠ QuotientGroup.mk g).biUnion (mv i (M+1)) := by
      intro w1 hw1
      obtain ⟨h, _, rfl⟩ := 𝒷.1                hw1
      rw [𝓊                 ]
      refine ⟨l h * x0 * (l h)⁻¹, ?_, ?_⟩
      · rw [𝒦                ]
        refine ⟨TT_conj _ hx0, fun hcon => h1 ?_⟩
        rw [mul_smul, hlinv, hlz, mul_smul] at hcon
        have h5 : l h • x0 • (QuotientGroup.mk g : Xq i (M+1)) = l h • QuotientGroup.mk g := by
          rw [hlz h]; exact hcon
        exact MulAction.injective (l h) h5
      · rw [mem_mv]
        intro hcon
        apply h2
        rw [smul_smul] at hcon
        simp only [inv_mul_cancel_right, mul_smul] at hcon
        exact MulAction.injective (l h) hcon
    refine (𝒿                   hsub).trans ?_
    refine 𝓫.trans                      ?_
    rw [𝒞                rfl (g := fun _ => r), 𝒻               , smul_eq_mul, TT_mv_card hcard0 hi hr hT]
    intro x hx
    exact mv_card_TT hcard0 hi hr hT (𝒦.1                 hx).1
  let C' : Finset (G (M+1+1)) := (𝒢.image           fun h => h * y' * h⁻¹).image l
  have hC' : M + 1 ≤ C'.card := by
    rw [𝓒                             ]
    · exact class_card hcard0 hi hr hT hyT
    · intro a b hab
      exact hi _ (mul_left_cancel (mul_right_cancel hab))
  have hsub : C' ⊆ O.biUnion fun w1 => (TT i r (M+1)).filter fun x => x • w1 ≠ w1 := by
    intro c hc
    obtain ⟨c1, hc1, rfl⟩ := 𝒷.1                hc
    obtain ⟨h, _, rfl⟩ := 𝒷.1                hc1
    have heq : l (h * y' * h⁻¹) = l h * y * (l h)⁻¹ := by
      simp only [l, map_mul, hy', map_inv]; group
    rw [𝓊                 ]
    refine ⟨l h • w, 𝓐                       _ (𝒥               _), ?_⟩
    rw [𝒦                , heq]
    refine ⟨TT_conj _ hy, fun hcon => h3 ?_⟩
    rw [smul_smul] at hcon
    simp only [inv_mul_cancel_right, mul_smul] at hcon
    exact MulAction.injective (l h) hcon
  have h5 := (𝒿                   hsub).trans 𝓫                     
  simp only [TT_mv_card hcard0 hi hr hT, 𝒻               , smul_eq_mul] at h5
  have h6 : O.card * (r-1) ≤ r * r * r := by
    calc O.card * (r-1) ≤ ((r-1) * r) * (r-1) := 𝓴                    _ hO
      _ ≤ (r * r) * r := Nat.mul_le_mul (𝓴                    _ (𝕃          _ _)) (𝕃          _ _)
  omega

include hcard0 hi hr hT in
/-- supports of two elements of `T` meeting are equal -/
lemma TT_block {M : ℕ} (hM : r * r * r < M + 1) {x y : G (M+1+1)} (hx : x ∈ TT i r (M+1))
    (hy : y ∈ TT i r (M+1)) {z : Xq i (M+1)} (h1 : x • z ≠ z) (h2 : y • z ≠ z) :
    mv i (M+1) x = mv i (M+1) y := by
  ext w
  rw [mem_mv, mem_mv]
  constructor
  · intro h
    exact TT_block_aux hcard0 hi hr hT hM hx hy h h1 h2
  · intro h
    exact TT_block_aux hcard0 hi hr hT hM hy hx h h2 h1

include hcard0 hi hr hT in
lemma TT_prod {M : ℕ} (hM : r * r * r < M + 1) {x y : G (M+1+1)} (hx : x ∈ TT i r (M+1))
    (hy : y ∈ TT i r (M+1)) (hxy : r * (M+1) ≤ qf i (M+1+1) (x * y)) :
    mv i (M+1) x = mv i (M+1) y := by
  classical
  by_contra hne
  have hdis : ∀ z : Xq i (M+1), x • z ≠ z → y • z = z := by
    intro z h1
    by_contra h2
    exact hne (TT_block hcard0 hi hr hT hM hx hy h1 h2)
  have hdis' : ∀ z : Xq i (M+1), y • z ≠ z → x • z = z := by
    intro z h1
    by_contra h2
    exact hne (TT_block hcard0 hi hr hT hM hx hy h2 h1)
  have hsub : mv i (M+1) x ∪ mv i (M+1) y ⊆ mv i (M+1) (x * y) := by
    intro z hz
    rw [𝓽               , mem_mv, mem_mv] at hz
    rw [mem_mv, mul_smul]
    rcases hz with h | h
    · rw [hdis z h]; exact h
    · have h3 : y • (y • z) ≠ y • z := fun h' => h (MulAction.injective y h')
      rw [hdis' _ h3]; exact h
  have h1 := 𝒿                   hsub
  have h2 := mv_card_le hcard0 hi hr hT hxy
  rw [𝔀                            , mv_card_TT hcard0 hi hr hT hx, mv_card_TT hcard0 hi hr hT hy] at h1
  · omega
  · rw [𝓘                   ]
    intro z hz hz'
    rw [mem_mv] at hz hz'
    exact hz' (hdis z hz)


omit [∀ n, Fintype (G n)] in
lemma mv_move {M : ℕ} {x : G (M+1)} {z : Xq i M} (h : x • z ≠ z) : x • (x • z) ≠ x • z :=
  fun h' => h (MulAction.injective x h')

include hi hT in
lemma Emb.TT {n M : ℕ} {f : G (n+1) →* G (M+1)} (h : Emb i (n+1) (M+1) f) {x : G (n+1)}
    (hx : x ∈ TT i r n) : f x ∈ TT i r M := by
  rw [mem_TT] at hx ⊢
  have hle := h.le
  refine ⟨fun h1 => hx.1 (h.inj hi (by rw [h1, map_one])), ?_⟩
  rw [h.q hi hT]
  have : r * M = r * (M + 1 - (n+1)) + r * n := by
    rw [← mul_add]; congr 1; omega
  omega

include hcard0 hi hr hT in
lemma TT_conn {M : ℕ} (hM : r * r * r < M + 1) (n : ℕ) : ∀ {f : G (n+1) →* G (M+1+1)},
    Emb i (n+1) (M+1+1) f → ∀ {x y : G (n+1)}, x ∈ TT i r n → y ∈ TT i r n →
    ∀ {z w : Xq i (M+1)}, f x • z ≠ z → f y • w ≠ w → ∃ k, f k • z = w := by
  classical
  induction n with
  | zero =>
    intro f hf x y hx hy z w hz hw
    have h1 : ∀ u : G 1, u ≠ 1 → u ∈ TT i r 0 := fun u hu => mem_TT.2 ⟨hu, by simp⟩
    have h2 : ∀ u : G 1, r * (M+1) ≤ qf i (M+1+1) (f u) := fun u => by
      rw [hf.q hi hT]
      exact (Nat.le_add_right _ _)
    have h3 : ∀ u : G 1, u ≠ 1 → mv i (M+1) (f u) = mv i (M+1) (f x) := by
      intro u hu
      refine TT_prod hcard0 hi hr hT hM (hf.TT hi hT (h1 u hu)) (hf.TT hi hT hx) ?_
      rw [← map_mul]
      exact h2 _
    have hB : (mv i (M+1) (f x)).card = r := mv_card_TT hcard0 hi hr hT (hf.TT hi hT hx)
    have hzB : z ∈ mv i (M+1) (f x) := mem_mv.2 hz
    have hwB : w ∈ mv i (M+1) (f x) := by
      rw [← h3 y (mem_TT.1 hy).1]; exact mem_mv.2 hw
    have hsub : (𝒢.image           fun u : G 1 => f u • z) ⊆ mv i (M+1) (f x) := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := 𝒷.1                hv
      by_cases hu : u = 1
      · subst hu; simpa using hzB
      · rw [← h3 u hu, mem_mv]
        rw [← h3 u hu, mem_mv] at hzB
        exact mv_move hzB
    have hinj : 𝒩                  fun u : G 1 => f u • z := by
      intro u u' huu
      by_contra hne
      have h4 : u'⁻¹ * u ≠ 1 := fun h => hne (by rw [inv_mul_eq_one] at h; exact h.symm)
      rw [← h3 _ h4, mem_mv] at hzB
      apply hzB
      rw [map_mul, mul_smul]
      simp only at huu
      rw [huu, smul_smul, ← map_mul]
      simp
    have heq := 𝓿                              hsub (by
      rw [𝓒                              _ hinj, hB, 𝒶               , card_G i hcard0 hi hT]
      simp)
    rw [← heq] at hwB
    obtain ⟨u, _, hu⟩ := 𝒷.1                hwB
    exact ⟨u, hu⟩
  | succ n ih =>
    intro f hf x y hx hy z w hz hw
    have key : ∀ x : G (n+1+1), x ∈ TT i r (n+1) → ∃ g x', x = g * i (n+1) x' * g⁻¹ ∧ x' ∈ TT i r n := by
      intro x hx
      have h1 := (mem_TT.1 hx).2
      have h2 : 0 < r * (n+1) := by positivity
      obtain ⟨g, x', hgx⟩ := qf_pos i (x := x) (n := n+1) (by omega)
      refine ⟨g, x', hgx, ?_⟩
      rw [← TT_step hi hT]
      have := TT_conj g⁻¹ hx
      rw [hgx] at this
      simpa [mul_assoc] using this
    obtain ⟨g, x', hgx, hx'⟩ := key x hx
    obtain ⟨h, y', hhy, hy'⟩ := key y hy
    have hzz : (f.comp (i (n+1))) x' • ((f g)⁻¹ • z) ≠ (f g)⁻¹ • z := by
      intro hcon
      apply hz
      rw [hgx, map_mul, map_mul, map_inv, mul_smul, mul_smul]
      rw [MonoidHom.comp_apply] at hcon
      rw [hcon]; simp
    have hww : (f.comp (i (n+1))) y' • ((f h)⁻¹ • w) ≠ (f h)⁻¹ • w := by
      intro hcon
      apply hw
      rw [hhy, map_mul, map_mul, map_inv, mul_smul, mul_smul]
      rw [MonoidHom.comp_apply] at hcon
      rw [hcon]; simp
    obtain ⟨k, hk⟩ := ih hf.down hx' hy' hzz hww
    refine ⟨h * i (n+1) k * g⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul]
    rw [MonoidHom.comp_apply] at hk
    rw [hk]; simp

open Classical in
noncomputable def Fx {n N : ℕ} (f : G n →* G (N+1)) : Finset (Xq i N) :=
  𝒢.filter           fun z => ∀ k, f k • z = z

lemma mem_Fx {n N : ℕ} {f : G n →* G (N+1)} {z : Xq i N} : z ∈ Fx f ↔ ∀ k, f k • z = z := by
  simp [Fx]

include hcard0 hi hr hT in
/-- the main geometric fact for `r ≥ 2` -/
lemma Fx_card (hr2 : 2 ≤ r) {M : ℕ} (hM : r * r * r < M + 1) {n : ℕ} {f : G (n+1) →* G (M+1+1)}
    (hf : Emb i (n+1) (M+1+1) f) : (Fx (i := i) (N := M+1) f).card = r * (M + 1 - n) ∧
      ∀ z w, z ∉ Fx (i := i) (N := M+1) f → w ∉ Fx (i := i) (N := M+1) f → ∃ k, f k • z = w := by
  classical
  have hle := hf.le
  have hsum : ∑ k : G (n+1), (𝒢.filter           fun z : Xq i (M+1) => f k • z = z).card =
      (r * (M+1-n) + 1) * 𝒜            (G (n+1)) := by
    have : ∀ k : G (n+1), (𝒢.filter           fun z : Xq i (M+1) => f k • z = z).card =
        r * (M+1-n) + qf i (n+1) k := by
      intro k
      have h1 := hf.q hi hT k
      rw [show M + 1 + 1 - (n + 1) = M + 1 - n by omega] at h1
      rw [← h1, qf]
    rw [𝒞                rfl fun k _ => this k, 𝒯                     , sum_qf, 𝒻               ,
      𝒶               , smul_eq_mul]
    ring
  let S : Finset (Xq i (M+1)) := (TT i r n).biUnion fun x => mv i (M+1) (f x)
  have hScard : r * (n+1) ≤ S.card := by
    have h1 : ∑ x ∈ TT i r n, (mv i (M+1) (f x)).card ≤ ∑ z ∈ S, (r - 1) := by
      have h2 : ∀ x ∈ TT i r n, (mv i (M+1) (f x)).card = ∑ z ∈ S, if f x • z ≠ z then 1 else 0 := by
        intro x hx
        rw [← 𝓏                 ]
        congr 1
        ext z
        rw [mem_mv, 𝒦                ]
        exact ⟨fun h => ⟨𝓊.2                  ⟨x, hx, mem_mv.2 h⟩, h⟩, fun h => h.2⟩
      rw [𝒞                rfl h2, 𝒸              ]
      refine 𝓦                 fun z _ => ?_
      rw [← 𝓏                 , ← TT_mv_card hcard0 hi hr hT M z]
      refine 𝖙                            f ?_ ((hf.inj hi).injOn)
      intro x hx
      rw [𝔬             , 𝒦                ] at hx ⊢
      exact ⟨hf.TT hi hT hx.1, hx.2⟩
    rw [𝒞                rfl fun x hx => mv_card_TT hcard0 hi hr hT (hf.TT hi hT hx), 𝒻               ,
      𝒻               , TT_card hcard0 hi hr hT, smul_eq_mul, smul_eq_mul] at h1
    refine 𝓍                          (c := r - 1) ?_ (by omega)
    calc r * (n+1) * (r-1) = (n+1) * (r-1) * r := by ring
      _ ≤ _ := h1
  have hSne : S.Nonempty := 𝓀.1               (by
    have : 0 < r * (n+1) := by positivity
    omega)
  obtain ⟨z0, hz0⟩ := hSne
  obtain ⟨x0, hx0, hz0'⟩ := 𝓊.1                  hz0
  rw [mem_mv] at hz0'
  have hS : ∀ z ∈ S, ∃ k, f k • z0 = z := by
    intro z hz
    obtain ⟨x, hx, hz'⟩ := 𝓊.1                  hz
    rw [mem_mv] at hz'
    obtain ⟨k, hk⟩ := TT_conn hcard0 hi hr hT hM n hf hx0 hx hz0' hz'
    exact ⟨k, hk⟩
  have hXc : 𝒜            (Xq i (M+1)) = r * (M + 1 - n) + r * (n+1) := by
    rw [card_Xq i hi hT, ← mul_add]; congr 1; omega
  obtain ⟨h1, h2⟩ := fix_outside' f (by convert hsum) hS (by rw [hXc]; exact Nat.add_le_add_left hScard _)
  have hFx : ∀ z, z ∈ Fx (i := i) (N := M+1) f ↔ ¬ ∃ k, f k • z0 = z := by
    intro z
    rw [mem_Fx]
    constructor
    · rintro hz ⟨k, hk'⟩
      have h3 := hz k⁻¹
      rw [map_inv, ← hk', inv_smul_smul] at h3
      have h4 := hz x0
      rw [← hk', ← h3] at h4
      exact hz0' h4
    · intro hz k
      exact h1 z hz k
  constructor
  · have h3 : Fx (i := i) (N := M+1) f = (𝒢.filter           fun w : Xq i (M+1) => ∃ k, f k • z0 = w)ᶜ := by
      ext z; rw [hFx]; simp
    rw [h3, 𝓺                ]
    refine Nat.sub_eq_of_eq_add ?_
    rw [← h2, add_comm]
    congr!
  · intro z w hz hw
    rw [hFx, not_not] at hz hw
    obtain ⟨k, rfl⟩ := hz
    obtain ⟨k', rfl⟩ := hw
    refine ⟨k' * k⁻¹, ?_⟩
    show f (k' * k⁻¹) • (f k • z0) = f k' • z0
    rw [smul_smul, ← map_mul, inv_mul_cancel_right]

open Classical in
lemma qf_full {n : ℕ} {x : G (n+1)} (h : ∀ z : Xq i n, x • z = z) : qf i (n+1) x = 𝒜            (Xq i n) := by
  rw [qf, 𝔄                         (fun z _ => h z), 𝒶               ]

variable (i) in
def SI (r m : ℕ) : Prop :=
  (r ≤ (Fx (i := i) (i (m+1))).card) ∧ ∃ z : Xq i (m+1), (∀ h, i (m+1) (i m h) • z = z) ∧
    ¬ ∀ h, i (m+1) h • z = z

include hcard0 hi hr hT in
lemma SI_two (hr2 : 2 ≤ r) (m : ℕ) : SI i r m := by
  classical
  obtain ⟨M, hM1, hM2⟩ : ∃ M, r * r * r < M + 1 ∧ m + 2 ≤ M + 1 + 1 :=
    ⟨r * r * r + m, by omega, by omega⟩
  obtain ⟨F, hF⟩ := Emb.ex (i := i) hM2
  have hF1 := hF.down
  obtain ⟨a1, a2⟩ := Fx_card hcard0 hi hr hT hr2 hM1 hF
  obtain ⟨b1, _⟩ := Fx_card hcard0 hi hr hT hr2 hM1 hF1
  have c1 : r * (M + 1 + 1 - m) ≤ (Fx (i := i) (N := M+1) ((F.comp (i (m+1))).comp (i m))).card := by
    rcases m with _ | m
    · have : Fx (i := i) (N := M+1) ((F.comp (i (0+1))).comp (i 0)) = 𝒢           := by
        ext z
        simp only [mem_Fx, 𝒥              , iff_true]
        intro k
        have := 𝓁.1                                    hcard0.le
        rw [Subsingleton.elim k 1]
        simp
      rw [this, 𝒶               , card_Xq i hi hT]
      simp
    · have hc := (Fx_card hcard0 hi hr hT hr2 hM1 hF1.down).1
      rw [hc]
      exact le_of_eq (by congr 1; omega)
  have hsub : Fx (i := i) (N := M+1) F ⊆ Fx (i := i) (N := M+1) (F.comp (i (m+1))) := by
    intro z hz
    rw [mem_Fx] at hz ⊢
    exact fun k => hz _
  have hsub2 : Fx (i := i) (N := M+1) (F.comp (i (m+1))) ⊆ Fx (i := i) (N := M+1) ((F.comp (i (m+1))).comp (i m)) := by
    intro z hz
    rw [mem_Fx] at hz ⊢
    exact fun k => hz _
  have hA : (Fx (i := i) (N := M+1) (F.comp (i (m+1))) \ Fx (i := i) (N := M+1) F).card = r := by
    rw [𝖕                           hsub, a1, b1, ← 𝔵          ]
    rw [show M + 1 - m - (M + 1 - (m+1)) = 1 by omega, mul_one]
  obtain ⟨a, ha⟩ : (Fx (i := i) (N := M+1) (F.comp (i (m+1))) \ Fx (i := i) (N := M+1) F).Nonempty :=
    𝓀.1               (by omega)
  rw [𝔨               ] at ha
  let φ : Xq i (m+1) → Xq i (M+1) := fun z => Quotient.liftOn' z (fun g => F g • a) (by
    intro g g' hgg
    rw [QuotientGroup.leftRel_apply] at hgg
    obtain ⟨k, hk⟩ := hgg
    have h1 := (mem_Fx.1 ha.1) k
    rw [MonoidHom.comp_apply, hk, map_mul, map_inv, mul_smul, inv_smul_eq_iff] at h1
    exact h1.symm)
  have hφ : ∀ (g : G (m+2)) (z : Xq i (m+1)), φ (g • z) = F g • φ z := by
    intro g z
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective z
    show F (g * h) • a = F g • (F h • a)
    rw [map_mul, mul_smul]
  have hφ1 : φ (QuotientGroup.mk 1) = a := by
    show F 1 • a = a
    simp
  have himg : 𝒢.image           φ = (Fx (i := i) (N := M+1) F)ᶜ := by
    ext w
    simp only [𝒷               , 𝒥              , true_and, 𝔩               ]
    constructor
    · rintro ⟨z, rfl⟩ hcon
      obtain ⟨g, rfl⟩ := xq_trans i (m+1) (QuotientGroup.mk 1) z
      rw [hφ, hφ1, mem_Fx] at hcon
      apply ha.2
      rw [mem_Fx]
      have h1 := hcon g⁻¹
      rw [map_inv, inv_smul_smul] at h1
      rw [← h1] at hcon
      exact hcon
    · intro hw
      obtain ⟨k, hk⟩ := a2 a w ha.2 hw
      exact ⟨k • QuotientGroup.mk 1, by rw [hφ, hφ1, hk]⟩
  have hφinj : 𝒩                  φ := by
    have : (𝒢.image           φ).card = (𝒢           : Finset (Xq i (m+1))).card := by
      rw [himg, 𝓺                , a1, card_Xq i hi hT, 𝒶               , card_Xq i hi hT, ← 𝔵          ]
      congr 1; omega
    rw [𝔓                    ] at this
    exact fun x y h => this (by simp) (by simp) h
  constructor
  · have : (Fx (i := i) (N := M+1) (F.comp (i (m+1))) \ Fx (i := i) (N := M+1) F) ⊆ (Fx (i := i) (i (m+1))).image φ := by
      intro w hw
      rw [𝔨               ] at hw
      have h1 : w ∈ 𝒢.image           φ := by rw [himg]; simpa using hw.2
      obtain ⟨z, _, rfl⟩ := 𝒷.1                h1
      refine 𝓐                       _ (mem_Fx.2 fun k => hφinj ?_)
      rw [hφ]
      exact (mem_Fx.1 hw.1) k
    have h1 := (𝒿                   this).trans 𝔗                   
    omega
  · obtain ⟨w, hw1, hw2⟩ : ∃ w ∈ Fx (i := i) (N := M+1) ((F.comp (i (m+1))).comp (i m)), w ∉ Fx (i := i) (N := M+1) (F.comp (i (m+1))) := by
      refine 𝖓                                        ?_
      rw [b1]
      refine lt_of_lt_of_le ?_ c1
      exact 𝔇                          (by omega) hr
    have h1 : w ∈ 𝒢.image           φ := by
      rw [himg]; simpa using fun h => hw2 (hsub h)
    obtain ⟨z, _, rfl⟩ := 𝒷.1                h1
    refine ⟨z, fun h => hφinj ?_, fun hcon => hw2 ?_⟩
    · rw [hφ]; exact mem_Fx.1 hw1 h
    · rw [mem_Fx]
      intro k
      rw [MonoidHom.comp_apply, ← hφ, hcon]

lemma fact_lt {a : ℕ} (ha : 2 ≤ a) {b : ℕ} (hb : 2 ≤ b) : a.factorial * b.factorial < (a + b - 1).factorial := by
  induction b, hb using 𝓬                with
  | base =>
    rw [show a + 2 - 1 = a + 1 by omega, 𝓥                 , mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (by simp [Nat.factorial]; omega) (Nat.factorial_pos _)
  | succ b hb ih =>
    rw [show a + (b+1) - 1 = (a + b - 1) + 1 by omega, 𝓥                 , 𝓥                 ]
    calc a.factorial * ((b+1) * b.factorial) = (b+1) * (a.factorial * b.factorial) := by ring
      _ < (b+1) * (a+b-1).factorial := 𝔇                          ih (by omega)
      _ ≤ _ := 𝓴                    _ (by omega)

include hcard0 hi hT in
lemma SI_one (hr1 : r = 1) (m : ℕ) : SI i r (m+1) := by
  classical
  subst hr1
  have hr : 0 < 1 := one_pos
  let X := Xq i (m+2)
  let p0 : X := QuotientGroup.mk 1
  have hp0 : ∀ h, i (m+2) h • p0 = p0 := fun h => (xq_fix_iff i (m+2) _ 1).2 ⟨h, by simp⟩
  have hXc : 𝒜            X = m + 3 := by
    show 𝒜            (Xq i (m+2)) = _
    rw [card_Xq i hi hT]; ring
  -- fixed by all of `G (m+2)` forces `p0`
  have huniq : ∀ z : X, (∀ h, i (m+2) h • z = z) → z = p0 := by
    intro z hz
    by_contra hne
    let _ : MulAction (G (m+2)) X := MulAction.compHom _ (i (m+2))
    have h1 : ∑ k : G (m+2), (𝒢.filter           fun z : X => k • z = z).card =
        ∑ z : X, (𝒢.filter           fun k : G (m+2) => k • z = z).card := by
      convert sum_fix (K := G (m+2)) (X := X)
    have h2 : ∑ k : G (m+2), (𝒢.filter           fun z : X => k • z = z).card = 2 * 𝒜            (G (m+2)) := by
      have : ∀ k : G (m+2), (𝒢.filter           fun z : X => k • z = z).card = 1 + qf i (m+2) k := by
        intro k
        rw [← qf_step i hi hT, qf]
        apply congrArg
        ext z
        simp only [𝒦                , 𝒥              , true_and]
        rfl
      rw [𝒞                rfl fun k _ => this k, 𝒯                     , sum_qf]
      simp; ring
    rw [h2] at h1
    obtain ⟨w, hw⟩ : ∃ w : X, w ∉ ({p0, z} : Finset X) := by
      by_contra hcon
      push Not at hcon
      have h3 := 𝒿                   (fun x _ => hcon x : (𝒢           : Finset X) ⊆ {p0, z})
      rw [𝒶               , hXc] at h3
      have := 𝖘                  (a := p0) (b := z)
      omega
    simp only [𝓹                , 𝓗                   , not_or] at hw
    have h3 : ∑ x ∈ ({p0, z, w} : Finset X), (𝒢.filter           fun k : G (m+2) => k • x = x).card ≤ 2 * 𝒜            (G (m+2)) := by
      rw [h1]
      exact 𝓚                           (𝓆                  _)
    rw [𝓧                 (by simp; exact ⟨fun h => hne h.symm, fun h => hw.1 h.symm⟩), 𝓧                 (by simp; exact fun h => hw.2 h.symm),
      𝕼                   ] at h3
    have h4 : (𝒢.filter           fun k : G (m+2) => k • p0 = p0).card = 𝒜            (G (m+2)) := by
      rw [← 𝒶               ]
      apply congrArg
      ext k
      simp only [𝒦                , 𝒥              , true_and, iff_true]
      exact hp0 k
    have h5 : (𝒢.filter           fun k : G (m+2) => k • z = z).card = 𝒜            (G (m+2)) := by
      rw [← 𝒶               ]
      apply congrArg
      ext k
      simp only [𝒦                , 𝒥              , true_and, iff_true]
      exact hz k
    have h6 : 0 < (𝒢.filter           fun k : G (m+2) => k • w = w).card :=
      𝓀.2               ⟨1, by simp⟩
    omega
  constructor
  · exact 𝓀.2               ⟨p0, mem_Fx.2 hp0⟩
  let f : G (m+1) →* G (m+3) := (i (m+2)).comp (i (m+1))
  have hf : 𝒩                  f := (hi _).comp (hi _)
  suffices h : ∃ z : X, z ≠ p0 ∧ ∀ k, f k • z = z by
    obtain ⟨z, hz, hz'⟩ := h
    exact ⟨z, hz', fun hcon => hz (huniq z hcon)⟩
  let _ : MulAction (G (m+1)) X := MulAction.compHom _ f
  have hsm : ∀ (k : G (m+1)) (z : X), k • z = f k • z := fun _ _ => rfl
  have hfp0 : ∀ k : G (m+1), k • p0 = p0 := fun k => hp0 _
  by_contra hno
  push Not at hno
  have hfaith : ∀ k : G (m+1), (∀ z : X, k • z = z) → k = 1 := by
    intro k hk
    apply hf
    rw [map_one]
    refine (qf_props i hcard0 hi hr hT (m+3) (f k)).2.2 ?_
    have h1 : qf i (m+3) (f k) = 𝒜            X := by
      exact qf_full hk
    rw [h1, hXc]; ring
  obtain ⟨z0, hz0⟩ : ∃ z0 : X, z0 ≠ p0 := by
    have : 1 < 𝒜            X := by rw [hXc]; omega
    obtain ⟨a, b, hab⟩ := 𝕌.1                       this
    by_cases h : a = p0
    · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, h⟩
  let O : Finset X := 𝒢.filter           fun w => w ∈ MulAction.orbit (G (m+1)) z0
  let U : Finset X := 𝒢.filter           fun w => w ≠ p0 ∧ w ∉ MulAction.orbit (G (m+1)) z0
  have hp0O : p0 ∉ MulAction.orbit (G (m+1)) z0 := by
    rintro ⟨k, hk⟩
    apply hz0
    have hk' : k • z0 = p0 := hk
    rw [← hfp0 k] at hk'
    exact MulAction.injective k hk'
  have hpart : 1 + O.card + U.card = m + 3 := by
    rw [← hXc, ← 𝒶               ]
    have h1 : (𝒢           : Finset X) = insert p0 (O ∪ U) := by
      ext w
      simp only [𝒥              , 𝓹                , 𝓽               , O, U, 𝒦                , true_and, true_iff]
      tauto
    rw [h1, 𝖚                            (by simp [O, U, hp0O]), 𝔀                            ]
    · ring
    · rw [𝓘                   ]
      intro w hw hw'
      exact (𝒦.1                 hw').2.2 (𝒦.1                 hw).2
  have hOinv : ∀ (k : G (m+1)) (w : X), w ∈ O ↔ k • w ∈ O := by
    intro k w
    simp only [O, 𝒦                , 𝒥              , true_and]
    rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
  have hUinv : ∀ (k : G (m+1)) (w : X), w ∈ U ↔ k • w ∈ U := by
    intro k w
    simp only [U, 𝒦                , 𝒥              , true_and]
    rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
    have : w ≠ p0 ↔ k • w ≠ p0 := by
      rw [not_iff_not]
      constructor
      · rintro rfl; exact hfp0 k
      · intro h; rw [← hfp0 k] at h; exact MulAction.injective k h
    rw [this]
  -- each of `O`, `U` has at least two points
  have hone : ∀ (P : Finset X), (∀ (k : G (m+1)) (w : X), w ∈ P ↔ k • w ∈ P) → p0 ∉ P → P.Nonempty → 2 ≤ P.card := by
    intro P hP hpP hne
    by_contra hlt
    have h1 : P.card = 1 := by
      have := 𝓀.2               hne
      omega
    obtain ⟨w, hw⟩ := 𝔜.1                  h1
    obtain ⟨k, hk⟩ := hno w (fun h => hpP (by rw [hw, h]; simp))
    apply hk
    have := (hP k w).1 (by rw [hw]; simp)
    rw [hw] at this
    exact 𝓗.1                    this
  have hO2 : 2 ≤ O.card := hone O hOinv (by simp [O, hp0O]) ⟨z0, by simp [O]⟩
  have hUne : U.Nonempty := by
    by_contra hU
    rw [𝖍                               ] at hU
    have h1 : ∑ k : G (m+1), (𝒢.filter           fun z : X => k • z = z).card =
        ∑ z : X, (𝒢.filter           fun k : G (m+1) => k • z = z).card := by
      convert sum_fix (K := G (m+1)) (X := X)
    have horb : ∑ w ∈ O, (𝒢.filter           fun k : G (m+1) => k • w = w).card = 𝒜            (G (m+1)) := by
      convert orbit_sum (K := G (m+1)) z0
    have h2 : ∑ k : G (m+1), (𝒢.filter           fun z : X => k • z = z).card = 3 * 𝒜            (G (m+1)) := by
      have : ∀ k : G (m+1), (𝒢.filter           fun z : X => k • z = z).card = 1 + (1 + qf i (m+1) k) := by
        intro k
        rw [← qf_step i hi hT, ← qf_step i hi hT, qf]
        apply congrArg
        ext z
        simp only [𝒦                , 𝒥              , true_and]
        rfl
      rw [𝒞                rfl fun k _ => this k, 𝒯                     , 𝒯                     , sum_qf]
      simp; ring
    have h3 : (𝒢           : Finset X) = insert p0 O := by
      ext w
      simp only [𝒥              , 𝓹                , true_iff]
      by_contra hcon
      push Not at hcon
      have : w ∈ U := by
        simp only [U, 𝒦                , 𝒥              , true_and]
        exact ⟨hcon.1, by simpa [O] using hcon.2⟩
      rw [hU] at this
      simp at this
    rw [h2, h3, 𝓧                 (by simp [O, hp0O]), horb] at h1
    have h4 : (𝒢.filter           fun k : G (m+1) => k • p0 = p0).card = 𝒜            (G (m+1)) := by
      rw [𝔄                         (fun k _ => hfp0 k), 𝒶               ]
    have h5 : 0 < 𝒜            (G (m+1)) := 𝓋               
    omega
  have hU2 : 2 ≤ U.card := hone U hUinv (by simp [U]) hUne
  have hlt := fact_lt hO2 hU2
  have hmap : 𝒩                  (fun k : G (m+1) =>
      (((MulAction.toPerm k : Equiv.Perm X).subtypePerm (p := fun w => w ∈ O) (fun w => (hOinv k w).symm),
        (MulAction.toPerm k : Equiv.Perm X).subtypePerm (p := fun w => w ∈ U) (fun w => (hUinv k w).symm)) :
        Equiv.Perm {w // w ∈ O} × Equiv.Perm {w // w ∈ U})) := by
    intro k k' h
    simp only [Prod.mk.injEq] at h
    have h1 : ∀ z : X, k • z = k' • z := by
      intro z
      by_cases hzO : z ∈ O
      · have := DFunLike.congr_fun h.1 ⟨z, hzO⟩
        exact congrArg Subtype.val this
      by_cases hzU : z ∈ U
      · have := DFunLike.congr_fun h.2 ⟨z, hzU⟩
        exact congrArg Subtype.val this
      have : z = p0 := by
        by_contra hcon
        apply hzU
        simp only [U, 𝒦                , 𝒥              , true_and]
        exact ⟨hcon, by simpa [O] using hzO⟩
      rw [this, hfp0, hfp0]
    have h2 := hfaith (k'⁻¹ * k) (fun z => by rw [mul_smul, h1, inv_smul_smul])
    rw [inv_mul_eq_one] at h2
    exact h2.symm
  have hcardle := 𝕏                            _ hmap
  rw [𝓷                , 𝓢                , 𝓢                , 𝔣               , 𝔣               ,
    card_G i hcard0 hi hT] at hcardle
  rw [show O.card + U.card - 1 = m + 1 by omega] at hlt
  simp at hcardle
  omega

end Tower
end OMA.Aux1803

namespace OMA.Aux1803
open OMA.S_arxiv_1803_11168
open scoped BigOperators

section Act
variable {Q : Type} [Group Q] {m : ℕ}

def act (w : Wreath Q m) (p : Q × Fin m) : Q × Fin m := (w.left (w.right p.2) * p.1, w.right p.2)

lemma act_mul (w w' : Wreath Q m) (p : Q × Fin m) : act (w * w') p = act w (act w' p) := by
  simp only [act, wr_mul_left, wr_mul_right, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, mul_assoc]

lemma act_one (p : Q × Fin m) : act (1 : Wreath Q m) p = p := by
  simp [act]

lemma act_right (w : Wreath Q m) (x q : Q) (a : Fin m) :
    act w (x * q, a) = ((act w (x, a)).1 * q, (act w (x, a)).2) := by
  simp [act, mul_assoc]

lemma act_inj {w w' : Wreath Q m} (h : ∀ a, act w (1, a) = act w' (1, a)) : w = w' := by
  have h1 : ∀ a, w.right a = w'.right a := fun a => congrArg Prod.snd (h a)
  have h2 : w.right = w'.right := Equiv.ext h1
  refine SemidirectProduct.ext ?_ h2
  funext c
  have h3 := congrArg Prod.fst (h (w.right.symm c))
  simp only [act, mul_one, ← h2, Equiv.apply_symm_apply] at h3
  exact h3

lemma act_injective (w : Wreath Q m) : 𝒩                  (act w) := by
  intro p p' h
  have := congrArg (act w⁻¹) h
  rwa [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at this

lemma act_trans (p : Q × Fin (m+1)) : ∃ w : Wreath Q (m+1), act w (1, Fin.last m) = p := by
  classical
  refine ⟨⟨fun c => p.1, Equiv.swap (Fin.last m) p.2⟩, ?_⟩
  simp [act]

lemma isStd_of_act {g : Wreath Q m} {g' : Wreath Q (m+1)}
    (h1 : ∀ a, act g' (1, Fin.castSucc a) = ((act g (1, a)).1, (act g (1, a)).2.castSucc))
    (h2 : act g' (1, Fin.last m) = (1, Fin.last m)) : IsStd g g' := by
  have h3 : ∀ a : Fin m, g'.right a.castSucc = (g.right a).castSucc := fun a => congrArg Prod.snd (h1 a)
  have h4 : g'.right (Fin.last m) = Fin.last m := congrArg Prod.snd h2
  refine ⟨fun a => ?_, ?_, h3, h4⟩
  · have := congrArg Prod.fst (h1 (g.right.symm a))
    simp only [act, mul_one, h3, Equiv.apply_symm_apply] at this
    exact this
  · have := congrArg Prod.fst h2
    simp only [act, mul_one, h4] at this
    exact this

lemma IsStd.act_cast {g : Wreath Q m} {g' : Wreath Q (m+1)} (h : IsStd g g') (q : Q) (a : Fin m) :
    act g' (q, a.castSucc) = ((act g (q, a)).1, (act g (q, a)).2.castSucc) := by
  simp only [act, h.r1, h.l1]

lemma IsStd.act_last {g : Wreath Q m} {g' : Wreath Q (m+1)} (h : IsStd g g') (q : Q) :
    act g' (q, Fin.last m) = (q, Fin.last m) := by
  simp only [act, h.r2, h.l2, one_mul]

lemma exists_std {w : Wreath Q (m+1)} (h : act w (1, Fin.last m) = (1, Fin.last m)) :
    ∃ w0 : Wreath Q m, IsStd w0 w := by
  have h1 : w.right (Fin.last m) = Fin.last m := congrArg Prod.snd h
  have hne : ∀ a : Fin m, w.right a.castSucc ≠ Fin.last m := by
    intro a ha
    rw [← h1] at ha
    exact (Fin.castSucc_lt_last a).ne (w.right.injective ha)
  let s : Fin m → Fin m := fun a => (w.right a.castSucc).castPred (hne a)
  have hs : 𝒩                  s := by
    intro a b hab
    have := Fin.castPred_inj.1 hab
    exact Fin.castSucc_injective _ (w.right.injective this)
  refine ⟨⟨fun a => w.left a.castSucc, Equiv.ofBijective s (𝓓.1                              hs)⟩, ?_⟩
  refine isStd_of_act ?_ h
  intro a
  simp [act, s]

/-- recognition of the wreath product -/
lemma recog {Γ Z : Type} [Group Γ] [Fintype Γ] [Fintype Q] [DecidableEq Q] [MulAction Γ Z] (β : Q × Fin m ≃ Z)
    (hfaith : ∀ g : Γ, (∀ z : Z, g • z = z) → g = 1)
    (hcomm : ∀ (g : Γ) (x q : Q) (a : Fin m), β.symm (g • β (x * q, a)) =
      ((β.symm (g • β (x, a))).1 * q, (β.symm (g • β (x, a))).2))
    (hcard : 𝒜            Γ = 𝒜            (Wreath Q m)) :
    ∃ e : Γ ≃* Wreath Q m, ∀ g p, g • β p = β (act (e g) p) := by
  classical
  let T : Γ → Q × Fin m → Q × Fin m := fun g p => β.symm (g • β p)
  have hTβ : ∀ g p, β (T g p) = g • β p := fun g p => by simp [T]
  have hTinj : ∀ g, 𝒩                  (T g) := fun g p p' h => by
    have := congrArg β h
    rw [hTβ, hTβ] at this
    exact β.injective (MulAction.injective g this)
  have hTc : ∀ g x q a, T g (x * q, a) = ((T g (x, a)).1 * q, (T g (x, a)).2) := hcomm
  have hTm : ∀ g h p, T (g * h) p = T g (T h p) := by
    intro g h p
    apply β.injective
    rw [hTβ, hTβ, hTβ, mul_smul]
  have hs : ∀ g, 𝒩                  fun a => (T g (1, a)).2 := by
    intro g a b hab
    have h1 := hTc g 1 ((T g (1, b)).1⁻¹ * (T g (1, a)).1) b
    simp only [mul_inv_cancel_left, one_mul] at h1
    have h2 : T g ((T g (1, b)).1⁻¹ * (T g (1, a)).1, b) = T g (1, a) := by
      rw [h1]
      exact Prod.ext rfl hab.symm
    exact (congrArg Prod.snd (hTinj g h2)).symm
  let e0 : Γ → Wreath Q m := fun g =>
    ⟨fun c => (T g (1, (Equiv.ofBijective _ (𝓓.1                              (hs g))).symm c)).1,
      Equiv.ofBijective _ (𝓓.1                              (hs g))⟩
  have he0 : ∀ g p, act (e0 g) p = T g p := by
    rintro g ⟨x, a⟩
    have := hTc g 1 x a
    rw [one_mul] at this
    rw [this]
    simp only [act, e0, Equiv.symm_apply_apply]
    rfl
  let e1 : Γ →* Wreath Q m := MonoidHom.mk' e0 (by
    intro g h
    apply act_inj
    intro a
    rw [act_mul, he0, he0, he0, hTm])
  have hinj : 𝒩                  e1 := by
    intro g h hgh
    have h1 : ∀ z : Z, g • z = h • z := by
      intro z
      have : T g (β.symm z) = T h (β.symm z) := by
        rw [← he0, ← he0]
        exact congrArg (fun w => act w _) hgh
      have h2 := congrArg β this
      rw [hTβ, hTβ] at h2
      simpa using h2
    have h2 := hfaith (h⁻¹ * g) (fun z => by rw [mul_smul, h1, inv_smul_smul])
    rw [inv_mul_eq_one] at h2
    exact h2.symm
  have hbij : 𝓳                  e1 := (𝓮                                        _).2 ⟨hinj, hcard⟩
  refine ⟨MulEquiv.ofBijective e1 hbij, fun g p => ?_⟩
  rw [← hTβ, ← he0]
  rfl

end Act

section Step
variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)] {i : ∀ n, G n →* G (n+1)} {r : ℕ}
  (hcard0 : 𝒜            (G 0) = 1) (hi : ∀ n, 𝒩                  (i n)) (hr : 0 < r)
  (hT : IsDualTower i r)

variable (i) in
def Compat (m : ℕ) (e0 : G m ≃* Wreath (G 1) m) (e : G (m+1) ≃* Wreath (G 1) (m+1)) : Prop :=
  ∀ h, IsStd (e0 h) (e (i m h))

lemma isStd_unique {Q : Type} [Group Q] {m : ℕ} {g : Wreath Q m} {g' g'' : Wreath Q (m+1)} (h1 : IsStd g g') (h2 : IsStd g g'') : g' = g'' := by
  apply act_inj
  intro a
  refine Fin.lastCases ?_ (fun a => ?_) a
  · rw [h1.act_last, h2.act_last]
  · rw [h1.act_cast, h2.act_cast]

include hcard0 hi hr hT in
lemma step (m : ℕ) (hrm : 2 ≤ r * (m+1)) {e0 : G m ≃* Wreath (G 1) m}
    {e : G (m+1) ≃* Wreath (G 1) (m+1)} (hc : Compat i m e0 e) :
    ∃ e' : G (m+1+1) ≃* Wreath (G 1) (m+1+1), Compat i (m+1) e e' := by
  classical
  have hcQ : 𝒜            (G 1) = r := by
    rw [card_G i hcard0 hi hT]; simp
  have hSI : SI i r m := by
    rcases 𝔲            r 2 with h | h
    · have hr1 : r = 1 := by omega
      rcases m with _ | m
      · rw [hr1] at hrm; omega
      · rw [hr1] at hT ⊢
        exact SI_one hcard0 hi hT rfl m
    · exact SI_two hcard0 hi hr hT h m
  obtain ⟨hA, z, hz1, hz2⟩ := hSI
  set A : Finset (Xq i (m+1)) := Fx (i := i) (i (m+1)) with hAdef
  let a0 : Xq i (m+1) := QuotientGroup.mk 1
  have hfix0 : ∀ g : G (m+1+1), g • a0 = a0 ↔ ∃ h, i (m+1) h = g := by
    intro g
    have := xq_fix_iff i (m+1) g 1
    rw [inv_one, one_mul, mul_one] at this
    exact this
  have ha0 : a0 ∈ A := mem_Fx.2 fun k => (hfix0 _).2 ⟨k, rfl⟩
  have hzA : z ∉ A := fun h => hz2 (mem_Fx.1 h)
  let o : G 1 × Fin (m+1) := (1, Fin.last m)
  -- S1
  have S1 : ∀ g, act (e g) o = o → i (m+1) g • z = z := by
    intro g hg
    obtain ⟨w0, hw0⟩ := exists_std hg
    have h1 := hc (e0.symm w0)
    rw [MulEquiv.apply_symm_apply] at h1
    have h2 := e.injective (isStd_unique hw0 h1)
    rw [h2]
    exact hz1 _
  have S2 : ∀ p : G 1 × Fin (m+1), ∃ g, act (e g) o = p := by
    intro p
    obtain ⟨w, hw⟩ := act_trans p
    exact ⟨e.symm w, by rw [MulEquiv.apply_symm_apply]; exact hw⟩
  choose gg hgg using S2
  let ψ : G 1 × Fin (m+1) → Xq i (m+1) := fun p => i (m+1) (gg p) • z
  have S3 : ∀ g, ψ (act (e g) o) = i (m+1) g • z := by
    intro g
    have h1 := S1 (g⁻¹ * gg (act (e g) o)) (by
      rw [map_mul, act_mul, hgg, ← act_mul, ← map_mul, inv_mul_cancel, map_one, act_one])
    rw [map_mul, mul_smul, map_inv, inv_smul_eq_iff] at h1
    exact h1
  have S3' : ∀ g p, ψ (act (e g) p) = i (m+1) g • ψ p := by
    intro g p
    rw [← hgg p, ← act_mul, ← map_mul, S3, S3, map_mul, mul_smul]
  have hzo : ψ o = z := by
    have := S3 1
    rw [map_one, act_one, map_one, one_smul] at this
    exact this
  -- S4
  have S4 : A.card = r ∧ ∀ w, w ∉ A → ∃ k, i (m+1) k • z = w := by
    let _ : MulAction (G (m+1)) (Xq i (m+1)) := MulAction.compHom _ (i (m+1))
    have h1 : ∑ k : G (m+1), (𝒢.filter           fun w : Xq i (m+1) => k • w = w).card =
        ∑ w : Xq i (m+1), (𝒢.filter           fun k : G (m+1) => k • w = w).card := by
      convert sum_fix (K := G (m+1)) (X := Xq i (m+1))
    have h2 : ∑ k : G (m+1), (𝒢.filter           fun w : Xq i (m+1) => k • w = w).card = (r + 1) * 𝒜            (G (m+1)) := by
      have : ∀ k : G (m+1), (𝒢.filter           fun w : Xq i (m+1) => k • w = w).card = r + qf i (m+1) k := by
        intro k
        rw [← qf_step i hi hT, qf]
        apply congrArg
        ext z
        simp only [𝒦                , 𝒥              , true_and]
        rfl
      rw [𝒞                rfl fun k _ => this k, 𝒯                     , sum_qf]
      simp; ring
    let O : Finset (Xq i (m+1)) := 𝒢.filter           fun w => w ∈ MulAction.orbit (G (m+1)) z
    have h3 : ∑ w ∈ O, (𝒢.filter           fun k : G (m+1) => k • w = w).card = 𝒜            (G (m+1)) := by
      convert orbit_sum (K := G (m+1)) z
    have h4 : ∑ w ∈ A, (𝒢.filter           fun k : G (m+1) => k • w = w).card = A.card * 𝒜            (G (m+1)) := by
      rw [𝒞                rfl (g := fun _ => 𝒜            (G (m+1))), 𝒻               , smul_eq_mul]
      intro w hw
      rw [← 𝒶               ]
      apply congrArg
      ext k
      simp only [𝒦                , 𝒥              , true_and, iff_true]
      exact mem_Fx.1 hw k
    have hdis : Disjoint A O := by
      rw [𝓘                   ]
      intro w hw hw'
      obtain ⟨k, hk⟩ := (𝒦.1                 hw').2
      have hk' : i (m+1) k • z = w := hk
      have h5 := mem_Fx.1 hw k⁻¹
      rw [map_inv, ← hk', inv_smul_smul] at h5
      rw [← hk', ← h5] at hw
      exact hzA hw
    have hK : 0 < 𝒜            (G (m+1)) := 𝓋               
    rw [h2] at h1
    have h5 := 𝓚                           (f := fun w : Xq i (m+1) => (𝒢.filter           fun k : G (m+1) => k • w = w).card) (𝓆                  (A ∪ O))
    rw [𝔧                hdis, h3, h4, ← h1] at h5
    have h6 : A.card ≤ r := by
      refine 𝓍                          (c := 𝒜            (G (m+1))) ?_ hK
      have : (r + 1) * 𝒜            (G (m+1)) = r * 𝒜            (G (m+1)) + 𝒜            (G (m+1)) := by ring
      omega
    have h7 : A.card = r := le_antisymm h6 hA
    refine ⟨h7, fun w hw => ?_⟩
    by_contra hcon
    have hwO : w ∉ O := by
      intro hw'
      obtain ⟨k, hk⟩ := (𝒦.1                 hw').2
      exact hcon ⟨k, hk⟩
    have h8 := 𝓚                           (f := fun w : Xq i (m+1) => (𝒢.filter           fun k : G (m+1) => k • w = w).card) (𝓆                  (insert w (A ∪ O)))
    rw [𝓧                 (by simp [hw, hwO]), 𝔧                hdis, h3, h4, ← h1, h7] at h8
    have h9 : 0 < (𝒢.filter           fun k : G (m+1) => k • w = w).card :=
      𝓀.2               ⟨1, by simp⟩
    have : (r + 1) * 𝒜            (G (m+1)) = r * 𝒜            (G (m+1)) + 𝒜            (G (m+1)) := by ring
    omega
  obtain ⟨hAr, hO⟩ := S4
  have hψA : ∀ p, ψ p ∉ A := by
    intro p hp
    have h5 := mem_Fx.1 hp (gg p)⁻¹
    rw [map_inv, inv_smul_smul] at h5
    rw [← h5] at hp
    exact hzA hp
  have himg : 𝒢.image           ψ = Aᶜ := by
    ext w
    simp only [𝒷               , 𝒥              , true_and, 𝔩               ]
    constructor
    · rintro ⟨p, rfl⟩; exact hψA p
    · intro hw
      obtain ⟨k, hk⟩ := hO w hw
      exact ⟨act (e k) o, by rw [S3, hk]⟩
  have hψinj : 𝒩                  ψ := by
    have : (𝒢.image           ψ).card = (𝒢           : Finset (G 1 × Fin (m+1))).card := by
      rw [himg, 𝓺                , hAr, card_Xq i hi hT, 𝒶               , 𝓷                , hcQ, 𝔢               ]
      rw [mul_add r (m+1) 1, mul_one, Nat.add_sub_cancel]
    rw [𝔓                    ] at this
    exact fun x y h => this (by simp) (by simp) h
  -- S5
  obtain ⟨k, hk⟩ := xq_trans i (m+1) a0 z
  have hstabz : ∀ a ∈ A, ∀ g : G (m+1+1), g • z = z → g • (k • a) = k • a := by
    intro a ha g hg
    have h1 : (k⁻¹ * g * k) • a0 = a0 := by
      rw [mul_smul, mul_smul, hk, hg, ← hk, inv_smul_smul]
    obtain ⟨h, hh⟩ := (hfix0 _).1 h1
    have h2 := mem_Fx.1 ha h
    rw [hh, mul_smul, mul_smul, inv_smul_eq_iff] at h2
    exact h2
  let Nm : Submonoid (G (m+1+1)) :=
    { carrier := {g | ∀ h, ∃ h', i (m+1) h' = g⁻¹ * i (m+1) h * g}
      one_mem' := fun h => ⟨h, by simp⟩
      mul_mem' := by
        intro g g' hg hg' h
        obtain ⟨h1, hh1⟩ := hg h
        obtain ⟨h2, hh2⟩ := hg' h1
        exact ⟨h2, by rw [hh2, hh1]; group⟩ }
  have hNm : ∀ g, g ∈ Nm ↔ g • a0 ∈ A := by
    intro g
    rw [mem_Fx]
    refine forall_congr' fun h => ?_
    show _ ↔ i (m+1) h • (QuotientGroup.mk (g * 1) : Xq i (m+1)) = QuotientGroup.mk (g * 1)
    rw [mul_one, xq_fix_iff]
  have hNminv : ∀ g, g ∈ Nm → g⁻¹ ∈ Nm := by
    intro g hg
    have : g⁻¹ = g ^ (orderOf g - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    rw [this]
    exact Nm.pow_mem hg _
  have hkA : ∀ a ∈ A, k • a ∉ A := by
    intro a ha hka
    obtain ⟨g, hg⟩ := xq_trans i (m+1) a0 a
    rw [← hg] at ha hka
    rw [← hNm] at ha
    rw [smul_smul, ← hNm] at hka
    have h1 := Nm.mul_mem hka (hNminv g ha)
    rw [mul_inv_cancel_right, hNm, hk] at h1
    exact hzA h1
  have S5 : ∀ a ∈ A, ∃ q, ψ (q, Fin.last m) = k • a := by
    intro a ha
    have h1 : k • a ∈ 𝒢.image           ψ := by rw [himg]; simpa using hkA a ha
    obtain ⟨⟨q, b⟩, _, hqb⟩ := 𝒷.1                h1
    have hfixp : ∀ h, act (e (i m h)) (q, b) = (q, b) := by
      intro h
      apply hψinj
      rw [S3', hqb]
      exact hstabz a ha _ (hz1 h)
    rcases 𝔲            r 2 with hr2 | hr2
    · have hA1 : A.card = 1 := by omega
      obtain ⟨a', ha'⟩ := 𝔜.1                  hA1
      have e1 : a = a0 := by
        rw [ha'] at ha ha0
        rw [𝓗.1                    ha, 𝓗.1                    ha0]
      refine ⟨1, ?_⟩
      rw [e1, hk]; exact hzo
    · refine ⟨q, ?_⟩
      rw [← hqb]
      congr 2
      symm
      by_contra hb
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 hb
      obtain ⟨q0, hq0⟩ : ∃ q0 : G 1, q0 ≠ 1 := by
        have : 1 < 𝒜            (G 1) := by omega
        obtain ⟨x, hx⟩ := 𝕎                                this 1
        exact ⟨x, hx⟩
      have h2 := hc (e0.symm ⟨fun _ => q0, 1⟩)
      rw [MulEquiv.apply_symm_apply] at h2
      have h3 := hfixp (e0.symm ⟨fun _ => q0, 1⟩)
      rw [h2.act_cast] at h3
      have h4 := congrArg Prod.fst h3
      simp only [act] at h4
      exact hq0 (by simpa using h4)
  have S6 : ∀ q, ∀ g : G (m+1+1), g • z = z → g • ψ (q, Fin.last m) = ψ (q, Fin.last m) := by
    have hsub : A.image (fun a => k • a) ⊆ (𝒢           : Finset (G 1)).image fun q => ψ (q, Fin.last m) := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := 𝒷.1                hv
      obtain ⟨q, hq⟩ := S5 a ha
      exact 𝒷.2                ⟨q, 𝒥               _, hq⟩
    have heq := 𝓿                              hsub (by
      rw [𝓒                              _ (MulAction.injective k), hAr]
      refine 𝔗.trans                    ?_
      rw [𝒶               , hcQ])
    intro q g hg
    have h1 : ψ (q, Fin.last m) ∈ A.image (fun a => k • a) := by
      rw [heq]; exact 𝓐                       _ (𝒥               q)
    obtain ⟨a, ha, hka⟩ := 𝒷.1                h1
    rw [← hka]
    exact hstabz a ha g hg
  -- S7
  choose tt htt using fun w => xq_trans i (m+1) z w
  let θ : G 1 → Xq i (m+1) → Xq i (m+1) := fun q w => tt w • ψ (q, Fin.last m)
  have hθz : ∀ q (g : G (m+1+1)), θ q (g • z) = g • ψ (q, Fin.last m) := by
    intro q g
    have h1 := S6 q (g⁻¹ * tt (g • z)) (by rw [mul_smul, htt, inv_smul_smul])
    rw [mul_smul, inv_smul_eq_iff] at h1
    exact h1
  have hθg : ∀ q (g : G (m+1+1)) w, θ q (g • w) = g • θ q w := by
    intro q g w
    rw [← htt w, ← mul_smul, hθz, hθz, mul_smul]
  have hθψ : ∀ q x a, θ q (ψ (x, a)) = ψ (x * q, a) := by
    intro q x a
    have h1 := hgg (x, a)
    have h2 := act_right (e (gg (x, a))) 1 q (Fin.last m)
    rw [one_mul] at h2
    have h3 : act (e (gg (x, a))) (1, Fin.last m) = (x, a) := h1
    rw [h3] at h2
    rw [← h2, S3']
    exact hθz q _
  have hθθ : ∀ q q' w, θ q (θ q' w) = θ (q' * q) w := by
    intro q q' w
    rw [← htt w, hθz, hθz, hθg, hθψ]
  -- S8
  let β0 : G 1 × Fin (m+1+1) → Xq i (m+1) := fun p =>
    Fin.lastCases (motive := fun _ => Xq i (m+1)) (θ p.1 a0) (fun a => ψ (p.1, a)) p.2
  have hβl : ∀ q, β0 (q, Fin.last (m+1)) = θ q a0 := fun q => by simp [β0]
  have hβc : ∀ q (a : Fin (m+1)), β0 (q, a.castSucc) = ψ (q, a) := fun q a => by simp [β0]
  have hθβ : ∀ q x a, θ q (β0 (x, a)) = β0 (x * q, a) := by
    intro q x a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [hβl, hβl, hθθ]
    · rw [hβc, hβc, hθψ]
  have hθA : ∀ q, θ q a0 ∈ A := by
    intro q
    refine mem_Fx.2 fun h => ?_
    rw [← hθg, (hfix0 _).2 ⟨h, rfl⟩]
  have hθk : ∀ q, k • θ q a0 = ψ (q, Fin.last m) := by
    intro q
    rw [← hθg, hk]
    have := hθz q 1
    rw [one_smul, one_smul] at this
    exact this
  have hβinj : 𝒩                  β0 := by
    rintro ⟨q, a⟩ ⟨q', a'⟩
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun a' => ?_) a'
    · intro h
      rw [hβl, hβl] at h
      have h1 := congrArg (fun w => k • w) h
      simp only [hθk] at h1
      have h2 := congrArg Prod.fst (hψinj h1)
      simp only at h2
      rw [h2]
    · intro h
      rw [hβl, hβc] at h
      exact absurd (h ▸ hθA q) (hψA _)
    · intro h
      rw [hβl, hβc] at h
      exact absurd (h ▸ hθA q') (hψA _)
    · intro h
      rw [hβc, hβc] at h
      have h2 := hψinj h
      simp only [Prod.mk.injEq] at h2
      rw [h2.1, h2.2]
  have hβbij : 𝓳                  β0 := (𝓮                                        _).2 ⟨hβinj, by
    rw [𝓷                , hcQ, 𝔢               , card_Xq i hi hT]⟩
  let β : G 1 × Fin (m+1+1) ≃ Xq i (m+1) := Equiv.ofBijective β0 hβbij
  have hββ : ∀ p, β p = β0 p := fun _ => rfl
  obtain ⟨e', he'⟩ := recog (Γ := G (m+1+1)) β
    (by
      intro g hg
      refine (qf_props i hcard0 hi hr hT (m+1+1) g).2.2 ?_
      rw [qf_full hg, card_Xq i hi hT])
    (by
      intro g x q a
      rw [Equiv.symm_apply_eq, hββ, hββ, ← hθβ, ← hθβ, ← hθg]
      congr 2
      rw [← hββ, ← hββ, Prod.mk.eta, Equiv.apply_symm_apply])
    (by rw [card_G i hcard0 hi hT, card_wr, hcQ])
  refine ⟨e', fun h => isStd_of_act ?_ ?_⟩
  · intro a
    apply β.injective
    rw [← he', hββ, hββ, hβc, hβc, ← S3']
  · apply β.injective
    rw [← he', hββ, hβl, ← hθg, (hfix0 _).2 ⟨h, rfl⟩]

include hcard0 hi hT in
lemma base : ∃ (e0 : G 0 ≃* Wreath (G 1) 0) (e1 : G 1 ≃* Wreath (G 1) 1), Compat i 0 e0 e1 := by
  have hs : Subsingleton (G 0) := 𝓁.1                                    hcard0.le
  have hs2 : Subsingleton (Wreath (G 1) 0) := by
    constructor
    intro a b
    exact SemidirectProduct.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  let e0 : G 0 ≃* Wreath (G 1) 0 :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }
  let e1 : G 1 ≃* Wreath (G 1) 1 :=
    { toFun := fun g => ⟨fun _ => g, 1⟩
      invFun := fun w => w.left 0
      left_inv := fun _ => rfl
      right_inv := fun w => SemidirectProduct.ext (by funext a; rw [Subsingleton.elim a 0]) (Subsingleton.elim _ _)
      map_mul' := fun a b => SemidirectProduct.ext rfl (Subsingleton.elim _ _) }
  refine ⟨e0, e1, fun h => ?_⟩
  rw [Subsingleton.elim h 1, map_one, map_one, map_one]
  exact std_one

include hcard0 hi hr hT in
lemma step' (m : ℕ) {e0 : G m ≃* Wreath (G 1) m}
    {e : G (m+1) ≃* Wreath (G 1) (m+1)} (hc : Compat i m e0 e) :
    ∃ e' : G (m+1+1) ≃* Wreath (G 1) (m+1+1), Compat i (m+1) e e' := by
  classical
  by_cases h : 2 ≤ r * (m+1)
  · exact step hcard0 hi hr hT m h hc
  have h1 : 0 < r * (m+1) := by positivity
  have h2 : r * (m+1) = 1 := by omega
  have hr1 : r = 1 := Nat.dvd_one.1 ⟨_, h2.symm⟩
  have hm0 : m = 0 := by
    rw [hr1] at h2; omega
  subst hm0 hr1
  have hs : Subsingleton (G 1) := 𝓁.1                                    (by rw [card_G i hcard0 hi hT]; simp)
  have hc1 : 𝒜            (G (0+1+1)) = 2 := by rw [card_G i hcard0 hi hT]; simp
  have hc2 : 𝒜            (Wreath (G 1) (0+1+1)) = 2 := by
    rw [card_wr, card_G i hcard0 hi hT]; simp
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨mulEquivOfPrimeCardEq (p := 2) (by rw [𝒲                       , hc1]) (by rw [𝒲                       , hc2]), fun h => ?_⟩
  have : h = 1 := Subsingleton.elim (α := G 1) _ _
  rw [this, map_one, map_one, map_one]
  exact std_one

include hcard0 hi hr hT in
theorem tower_iso : ∃ e : ∀ n, G n ≃* Wreath (G 1) n, ∀ n, Compat i n (e n) (e (n+1)) := by
  classical
  obtain ⟨e0, e1, h01⟩ := base hcard0 hi hT
  let S : ℕ → Type := fun n => {p : (G n ≃* Wreath (G 1) n) × (G (n+1) ≃* Wreath (G 1) (n+1)) // Compat i n p.1 p.2}
  let nxt : ∀ n, S n → S (n+1) := fun n s =>
    ⟨(s.1.2, Classical.choose (step' hcard0 hi hr hT n s.2)), Classical.choose_spec (step' hcard0 hi hr hT n s.2)⟩
  let s : ∀ n, S n := fun n => Nat.rec ⟨(e0, e1), h01⟩ nxt n
  refine ⟨fun n => (s n).1.1, fun n => ?_⟩
  exact (s n).2

end Step

section Transfer
/-- transfer of irreducible characters along an isomorphism -/
noncomputable def irrEquiv {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B] (e : A ≃* B) :
    IrreducibleCharacter B ≃ IrreducibleCharacter A := by
  have key : ∀ {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B] (e : A ≃* B)
      (χ : IrreducibleCharacter B), (∃ (d : ℕ) (ρ : A →* 𝔃                         (Fin d) ℂ),
      ∀ g, χ.val (e g) = 𝒳            (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)) ∧
    (∑ g : A, 𝓈              (χ.val (e g))) = (𝒜            A : ℝ) := by
    intro A B _ _ _ _ e χ
    obtain ⟨χ, ⟨d, ρ, hρ⟩, h2⟩ := χ
    refine ⟨⟨d, ρ.comp e.toMonoidHom, fun g => hρ _⟩, ?_⟩
    refine (Equiv.sum_comp e.toEquiv (fun g => 𝓈              (χ g))).trans ?_
    rw [h2, 𝓜                  e.toEquiv]
  exact
    { toFun := fun χ => ⟨fun g => χ.val (e g), key e χ⟩
      invFun := fun χ => ⟨fun g => χ.val (e.symm g), key e.symm χ⟩
      left_inv := fun χ => Subtype.ext (by funext g; simp)
      right_inv := fun χ => Subtype.ext (by funext g; simp) }

lemma irrEquiv_val {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B] (e : A ≃* B)
    (χ : IrreducibleCharacter B) (g : A) : (irrEquiv e χ).val g = χ.val (e g) := rfl

end Transfer
end OMA.Aux1803

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_11168.main := by
  intro G _ _ i r hcard0 hi hr hT
  classical
  obtain ⟨e, he⟩ := OMA.Aux1803.tower_iso hcard0 hi hr hT
  obtain ⟨k, d, F, hd, hF⟩ := OMA.Aux1803.wreath_irr (G 1)
  refine ⟨⟨k, d, fun n => ((F n).trans (OMA.Aux1803.irrEquiv (e n))).symm, hd, ?_⟩, ?_, fun n => ⟨e n⟩⟩
  · intro n χ ψ
    obtain ⟨Y, rfl⟩ := ((F n).trans (OMA.Aux1803.irrEquiv (e n))).surjective χ
    obtain ⟨Z, rfl⟩ := ((F (n+1)).trans (OMA.Aux1803.irrEquiv (e (n+1)))).surjective ψ
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have h1 := hF n (fun g => e (n+1) (i n ((e n).symm g))) (fun g => by
      have := he n ((e n).symm g)
      rw [MulEquiv.apply_symm_apply] at this
      exact this) Y Z
    unfold OMA.S_arxiv_1803_11168.branching
    simp only [Equiv.trans_apply, OMA.Aux1803.irrEquiv_val]
    rw [← Equiv.sum_comp (e n).toEquiv] at h1
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulEquiv.symm_apply_apply] at h1
    rw [h1, ← 𝓜                  (e n).toEquiv]
    field_simp
  · rw [OMA.Aux1803.card_G i hcard0 hi hT]; simp

