import OMAStatements.S_mo_331519

namespace OMA.P_mo_331519

open OMA.S_mo_331519

/-! ### Section 1: `eqToTwo` Calculus, Whiskering Slides, and `TwoIso` Combinators -/

private theorem qd {K : MonoidalTwoCat} {A B : K.Obj} (f : K.Hom A B) :
    eqToTwo (rfl : f = f) = K.id2 f := rfl

private theorem ql {K : MonoidalTwoCat} {A B : K.Obj} {f : K.Hom A B} (h : f = f) :
    eqToTwo h = K.id2 f := rfl

private theorem qB {K : MonoidalTwoCat} {A B : K.Obj} {f g h : K.Hom A B}
    (h1 : f = g) (h2 : g = h) :
    K.vcomp (eqToTwo h2) (eqToTwo h1) = eqToTwo (h1.trans h2) := by
  subst h1; subst h2; exact K.id2_vcomp (K.id2 f)

private theorem qA {K : MonoidalTwoCat} {A B : K.Obj}
    {f g h k : K.Hom A B} (h2 : h = k) (h1 : g = h) (α : K.TwoHom f g) :
    K.vcomp (eqToTwo h2) (K.vcomp (eqToTwo h1) α) = K.vcomp (eqToTwo (h1.trans h2)) α := by
  rw [← K.vcomp_assoc, qB]

private theorem zY {K : MonoidalTwoCat} {A B : K.Obj} {f g : K.Hom A B}
    (h : f = g) :
    K.vcomp (eqToTwo h.symm) (eqToTwo h) = K.id2 f := by
  subst h; exact K.id2_vcomp (K.id2 f)

private theorem zH {K : MonoidalTwoCat} {A B : K.Obj} {f g : K.Hom A B}
    (h : f = g) :
    K.vcomp (eqToTwo h) (eqToTwo h.symm) = K.id2 g := by
  subst h; exact K.id2_vcomp (K.id2 f)

private theorem qC {K : MonoidalTwoCat} {A B C : K.Obj}
    (g : K.Hom B C) {f₁ f₂ : K.Hom A B} (h : f₁ = f₂) :
    K.lwhisker g (eqToTwo h) = eqToTwo (congrArg (K.comp1 g) h) := by
  subst h; exact K.lwhisker_id2 g f₁

private theorem qG {K : MonoidalTwoCat} {A B C : K.Obj}
    {g₁ g₂ : K.Hom B C} (h : g₁ = g₂) (f : K.Hom A B) :
    K.rwhisker (eqToTwo h) f = eqToTwo (congrArg (fun k => K.comp1 k f) h) := by
  subst h; exact K.rwhisker_id2 g₁ f

private theorem qP {K : MonoidalTwoCat} {A₁ A₂ B₁ B₂ : K.Obj}
    {f₁ g₁ : K.Hom A₁ B₁} {f₂ g₂ : K.Hom A₂ B₂} (h1 : f₁ = g₁) (h2 : f₂ = g₂) :
    K.tensTwo (eqToTwo h1) (eqToTwo h2) = eqToTwo (congrArg₂ K.tensHom h1 h2) := by
  subst h1; subst h2; exact K.tensTwo_id2 f₁ f₂

private theorem vcomp_eqToTwo_cancel_left {K : MonoidalTwoCat} {A B : K.Obj}
    {f g h : K.Hom A B} (heq : g = h) {α β : K.TwoHom f g}
    (hcomp : K.vcomp (eqToTwo heq) α = K.vcomp (eqToTwo heq) β) : α = β := by
  subst heq
  rw [qd, K.id2_vcomp, K.id2_vcomp] at hcomp
  exact hcomp

private theorem vcomp_eqToTwo_cancel_right {K : MonoidalTwoCat} {A B : K.Obj}
    {f g h : K.Hom A B} (heq : f = g) {α β : K.TwoHom g h}
    (hcomp : K.vcomp α (eqToTwo heq) = K.vcomp β (eqToTwo heq)) : α = β := by
  subst heq
  rw [qd, K.vcomp_id2, K.vcomp_id2] at hcomp
  exact hcomp

private theorem qF {K : MonoidalTwoCat} {A B : K.Obj}
    {f g h : K.Hom A B} (heq : g = h) (α : K.TwoHom f g) (β : K.TwoHom f h) :
    K.vcomp (eqToTwo heq) α = β ↔ α = K.vcomp (eqToTwo heq.symm) β := by
  subst heq
  rw [qd, K.id2_vcomp, K.id2_vcomp]

private theorem qM {K : MonoidalTwoCat} {A B : K.Obj}
    {f g h : K.Hom A B} (heq : f = g) (α : K.TwoHom g h) (β : K.TwoHom f h) :
    K.vcomp α (eqToTwo heq) = β ↔ α = K.vcomp β (eqToTwo heq.symm) := by
  subst heq
  rw [qd, K.vcomp_id2, K.vcomp_id2]

private theorem zG {K : MonoidalTwoCat} {A B : K.Obj} {f₁ f₂ : K.Hom A B}
    (α : K.TwoHom f₁ f₂) :
    K.vcomp (eqToTwo (K.id1_comp1 f₂)) (K.lwhisker (K.id1 B) α) =
    K.vcomp α (eqToTwo (K.id1_comp1 f₁)) :=
  K.lwhisker_id1 α

private theorem zN {K : MonoidalTwoCat} {A B : K.Obj} {g₁ g₂ : K.Hom A B}
    (β : K.TwoHom g₁ g₂) :
    K.vcomp (eqToTwo (K.comp1_id1 g₂)) (K.rwhisker β (K.id1 A)) =
    K.vcomp β (eqToTwo (K.comp1_id1 g₁)) :=
  K.rwhisker_id1 β

private theorem qQ {K : MonoidalTwoCat} {A B C D : K.Obj}
    (h : K.Hom C D) (g : K.Hom B C) {f₁ f₂ : K.Hom A B} (α : K.TwoHom f₁ f₂) :
    K.vcomp (eqToTwo (K.comp1_assoc h g f₂)) (K.lwhisker (K.comp1 h g) α) =
    K.vcomp (K.lwhisker h (K.lwhisker g α)) (eqToTwo (K.comp1_assoc h g f₁)) :=
  K.lwhisker_comp1 h g α

private theorem qe {K : MonoidalTwoCat} {A B C D : K.Obj}
    {h₁ h₂ : K.Hom C D} (γ : K.TwoHom h₁ h₂) (g : K.Hom B C) (f : K.Hom A B) :
    K.vcomp (eqToTwo (K.comp1_assoc h₂ g f)) (K.rwhisker (K.rwhisker γ g) f) =
    K.vcomp (K.rwhisker γ (K.comp1 g f)) (eqToTwo (K.comp1_assoc h₁ g f)) :=
  K.rwhisker_comp1 γ g f

private theorem qV {K : MonoidalTwoCat} {A B C D : K.Obj}
    (h : K.Hom C D) {g₁ g₂ : K.Hom B C} (β : K.TwoHom g₁ g₂) (f : K.Hom A B) :
    K.vcomp (eqToTwo (K.comp1_assoc h g₂ f)) (K.rwhisker (K.lwhisker h β) f) =
    K.vcomp (K.lwhisker h (K.rwhisker β f)) (eqToTwo (K.comp1_assoc h g₁ f)) :=
  K.whisker_assoc h β f

private theorem qk {K : MonoidalTwoCat} {A₁ B₁ C₁ A₂ B₂ C₂ : K.Obj}
    (g₁ : K.Hom B₁ C₁) {f₁ f₁' : K.Hom A₁ B₁} (α₁ : K.TwoHom f₁ f₁')
    (g₂ : K.Hom B₂ C₂) {f₂ f₂' : K.Hom A₂ B₂} (α₂ : K.TwoHom f₂ f₂') :
    K.vcomp (eqToTwo (K.tensHom_comp1 g₁ f₁' g₂ f₂'))
      (K.lwhisker (K.tensHom g₁ g₂) (K.tensTwo α₁ α₂)) =
    K.vcomp (K.tensTwo (K.lwhisker g₁ α₁) (K.lwhisker g₂ α₂))
      (eqToTwo (K.tensHom_comp1 g₁ f₁ g₂ f₂)) :=
  K.tensTwo_lwhisker g₁ α₁ g₂ α₂

private theorem qt {K : MonoidalTwoCat} {A₁ B₁ C₁ A₂ B₂ C₂ : K.Obj}
    {g₁ g₁' : K.Hom B₁ C₁} (β₁ : K.TwoHom g₁ g₁') (f₁ : K.Hom A₁ B₁)
    {g₂ g₂' : K.Hom B₂ C₂} (β₂ : K.TwoHom g₂ g₂') (f₂ : K.Hom A₂ B₂) :
    K.vcomp (eqToTwo (K.tensHom_comp1 g₁' f₁ g₂' f₂))
      (K.rwhisker (K.tensTwo β₁ β₂) (K.tensHom f₁ f₂)) =
    K.vcomp (K.tensTwo (K.rwhisker β₁ f₁) (K.rwhisker β₂ f₂))
      (eqToTwo (K.tensHom_comp1 g₁ f₁ g₂ f₂)) :=
  K.tensTwo_rwhisker β₁ f₁ β₂ f₂

private theorem α_nat2_slide {K : MonoidalTwoCat} {A B C A' B' C' : K.Obj}
    {f₁ f₂ : K.Hom A A'} {g₁ g₂ : K.Hom B B'} {h₁ h₂ : K.Hom C C'}
    (σ : K.TwoHom f₁ f₂) (τ : K.TwoHom g₁ g₂) (υ : K.TwoHom h₁ h₂) :
    K.vcomp (eqToTwo (K.α_nat1 f₂ g₂ h₂))
      (K.lwhisker (K.α A' B' C') (K.tensTwo (K.tensTwo σ τ) υ)) =
    K.vcomp (K.rwhisker (K.tensTwo σ (K.tensTwo τ υ)) (K.α A B C))
      (eqToTwo (K.α_nat1 f₁ g₁ h₁)) :=
  K.α_nat2 σ τ υ

private theorem lu_nat2_slide {K : MonoidalTwoCat} {A B : K.Obj}
    {f₁ f₂ : K.Hom A B} (σ : K.TwoHom f₁ f₂) :
    K.vcomp (eqToTwo (K.lu_nat1 f₂))
      (K.lwhisker (K.lu B) (K.tensTwo (K.id2 (K.id1 K.tensUnit)) σ)) =
    K.vcomp (K.rwhisker σ (K.lu A)) (eqToTwo (K.lu_nat1 f₁)) :=
  K.lu_nat2 σ

private theorem ρ_nat2_slide {K : MonoidalTwoCat} {A B : K.Obj}
    {f₁ f₂ : K.Hom A B} (σ : K.TwoHom f₁ f₂) :
    K.vcomp (eqToTwo (K.ρ_nat1 f₂))
      (K.lwhisker (K.ρ B) (K.tensTwo σ (K.id2 (K.id1 K.tensUnit)))) =
    K.vcomp (K.rwhisker σ (K.ρ A)) (eqToTwo (K.ρ_nat1 f₁)) :=
  K.ρ_nat2 σ

private theorem vcomp_id1_interchange {K : MonoidalTwoCat} {B : K.Obj}
    {g f : K.Hom B B} (β : K.TwoHom g (K.id1 B)) (α : K.TwoHom f (K.id1 B)) :
    K.vcomp β (K.vcomp (eqToTwo (K.comp1_id1 g)) (K.lwhisker g α)) =
    K.vcomp α (K.vcomp (eqToTwo (K.id1_comp1 f)) (K.rwhisker β f)) := by
  have h := congrArg (K.vcomp (eqToTwo (K.id1_comp1 (K.id1 B)))) (K.interchange β α)
  rw [← K.vcomp_assoc, ← K.vcomp_assoc, zG,
    show eqToTwo (K.id1_comp1 (K.id1 B)) = eqToTwo (K.comp1_id1 (K.id1 B)) from rfl,
    zN, K.vcomp_assoc, K.vcomp_assoc] at h
  exact h.symm

private theorem zc {K : MonoidalTwoCat} {A B : K.Obj}
    {g : K.Hom A A} (η : K.TwoHom (K.id1 A) g) {f₁ f₂ : K.Hom B A} (ψ : K.TwoHom f₁ f₂) :
    K.vcomp (K.lwhisker g ψ) (K.vcomp (K.rwhisker η f₁) (eqToTwo (K.id1_comp1 f₁).symm)) =
    K.vcomp (K.rwhisker η f₂) (K.vcomp (eqToTwo (K.id1_comp1 f₂).symm) ψ) := by
  rw [← K.vcomp_assoc, K.interchange η ψ, K.vcomp_assoc]
  congr 1
  rw [← qF (K.id1_comp1 f₂), ← K.vcomp_assoc, zG,
    K.vcomp_assoc, zH, K.vcomp_id2]

private theorem zV {K : MonoidalTwoCat} {A B : K.Obj}
    {g : K.Hom B B} (ε : K.TwoHom g (K.id1 B)) {f₁ f₂ : K.Hom A B} (ψ : K.TwoHom f₁ f₂) :
    K.vcomp (eqToTwo (K.id1_comp1 f₂)) (K.vcomp (K.rwhisker ε f₂) (K.lwhisker g ψ)) =
    K.vcomp ψ (K.vcomp (eqToTwo (K.id1_comp1 f₁)) (K.rwhisker ε f₁)) := by
  rw [← K.interchange ε ψ, ← K.vcomp_assoc, zG, K.vcomp_assoc]

private def qI {K : MonoidalTwoCat} {A B : K.Obj} {f g : K.Hom A B}
    (h : f = g) : TwoIso K f g where
  hom := eqToTwo h
  inv := eqToTwo h.symm
  hom_inv := zH h
  inv_hom := zY h

private def zL {K : MonoidalTwoCat} {A B : K.Obj} {f g : K.Hom A B}
    (e : TwoIso K f g) : TwoIso K g f where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def twoIso_trans {K : MonoidalTwoCat} {A B : K.Obj} {f g h : K.Hom A B}
    (e1 : TwoIso K f g) (e2 : TwoIso K g h) : TwoIso K f h where
  hom := K.vcomp e2.hom e1.hom
  inv := K.vcomp e1.inv e2.inv
  hom_inv := by
    rw [K.vcomp_assoc, ← K.vcomp_assoc e1.hom e1.inv, e1.hom_inv, K.id2_vcomp, e2.hom_inv]
  inv_hom := by
    rw [K.vcomp_assoc, ← K.vcomp_assoc e2.inv e2.hom, e2.inv_hom, K.id2_vcomp, e1.inv_hom]

private def qX {K : MonoidalTwoCat} {A B C : K.Obj}
    (g : K.Hom B C) {f₁ f₂ : K.Hom A B} (e : TwoIso K f₁ f₂) :
    TwoIso K (K.comp1 g f₁) (K.comp1 g f₂) where
  hom := K.lwhisker g e.hom
  inv := K.lwhisker g e.inv
  hom_inv := by rw [← K.lwhisker_vcomp, e.hom_inv, K.lwhisker_id2]
  inv_hom := by rw [← K.lwhisker_vcomp, e.inv_hom, K.lwhisker_id2]

private def qU {K : MonoidalTwoCat} {A B C : K.Obj}
    {g₁ g₂ : K.Hom B C} (e : TwoIso K g₁ g₂) (f : K.Hom A B) :
    TwoIso K (K.comp1 g₁ f) (K.comp1 g₂ f) where
  hom := K.rwhisker e.hom f
  inv := K.rwhisker e.inv f
  hom_inv := by rw [← K.rwhisker_vcomp, e.hom_inv, K.rwhisker_id2]
  inv_hom := by rw [← K.rwhisker_vcomp, e.inv_hom, K.rwhisker_id2]

private def qj {K : MonoidalTwoCat} {A₁ A₂ B₁ B₂ : K.Obj}
    {f₁ g₁ : K.Hom A₁ B₁} {f₂ g₂ : K.Hom A₂ B₂}
    (e1 : TwoIso K f₁ g₁) (e2 : TwoIso K f₂ g₂) :
    TwoIso K (K.tensHom f₁ f₂) (K.tensHom g₁ g₂) where
  hom := K.tensTwo e1.hom e2.hom
  inv := K.tensTwo e1.inv e2.inv
  hom_inv := by rw [← K.tensTwo_vcomp, e1.hom_inv, e2.hom_inv, K.tensTwo_id2]
  inv_hom := by rw [← K.tensTwo_vcomp, e1.inv_hom, e2.inv_hom, K.tensTwo_id2]

private theorem zP {K : MonoidalTwoCat} {A B : K.Obj} {f g : K.Hom A B}
    (e1 e2 : TwoIso K f g) (h : e1.inv = e2.inv) : e1.hom = e2.hom := by
  calc e1.hom = K.vcomp (K.id2 g) e1.hom := (K.id2_vcomp _).symm
    _ = K.vcomp (K.vcomp e2.hom e2.inv) e1.hom := by rw [e2.hom_inv]
    _ = K.vcomp e2.hom (K.vcomp e1.inv e1.hom) := by rw [K.vcomp_assoc, h]
    _ = K.vcomp e2.hom (K.id2 f) := by rw [e1.inv_hom]
    _ = e2.hom := K.vcomp_id2 _

/-! ### Section 2: Adjunction Combinators and the Mate Calculus -/

private def adjIso {K : MonoidalTwoCat} {A B : K.Obj} (f : K.Hom A B) (g : K.Hom B A)
    (hfg : K.comp1 f g = K.id1 B) (hgf : K.comp1 g f = K.id1 A) : Adjunction K f g where
  unit := eqToTwo hgf.symm
  counit := eqToTwo hfg
  left_triangle := by
    rw [qC, qG, qB, qB, qB,
      qB]
    exact qd f
  right_triangle := by
    rw [qG, qC, qB, qB, qB,
      qB]
    exact qd g

private def adjId (K : MonoidalTwoCat) (A : K.Obj) : Adjunction K (K.id1 A) (K.id1 A) :=
  adjIso (K.id1 A) (K.id1 A) (K.id1_comp1 (K.id1 A)) (K.id1_comp1 (K.id1 A))

/-- Mate of a 2-morphism `θ : L1 ⟹ L2` under adjunctions `L1 ⊣ R1` and `L2 ⊣ R2`. -/
private def mate {K : MonoidalTwoCat} {A B : K.Obj} {L1 L2 : K.Hom A B} {R1 R2 : K.Hom B A}
    (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2)
    (θ : K.TwoHom L1 L2) : K.TwoHom R2 R1 :=
  K.vcomp (eqToTwo (K.comp1_id1 R1))
    (K.vcomp (K.lwhisker R1 adj2.counit)
      (K.vcomp (eqToTwo (K.comp1_assoc R1 L2 R2))
        (K.vcomp (K.rwhisker (K.lwhisker R1 θ) R2)
          (K.vcomp (K.rwhisker adj1.unit R2)
            (eqToTwo (K.id1_comp1 R2).symm)))))

/-- Universal characterization of the mate:
`ψ = mate adj1 adj2 θ ↔ adj1.counit • (L1 * ψ) = adj2.counit • (θ * R2)`. -/
private theorem zJ {K : MonoidalTwoCat} {A B : K.Obj} {L1 L2 : K.Hom A B}
    {R1 R2 : K.Hom B A} (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2)
    (θ : K.TwoHom L1 L2) (ψ : K.TwoHom R2 R1) :
    ψ = mate adj1 adj2 θ ↔
    K.vcomp adj1.counit (K.lwhisker L1 ψ) = K.vcomp adj2.counit (K.rwhisker θ R2) := by
  constructor
  · intro hψ
    subst hψ
    unfold mate
    simp only [K.lwhisker_vcomp, qC]
    -- Step 1: pull adj2.counit to the front via vcomp_id1_interchange
    have h1 : K.vcomp adj1.counit
        (K.vcomp (eqToTwo (congrArg (K.comp1 L1) (K.comp1_id1 R1)))
          (K.lwhisker L1 (K.lwhisker R1 adj2.counit))) =
        K.vcomp adj2.counit
          (K.vcomp (eqToTwo (K.id1_comp1 (K.comp1 L2 R2)))
            (K.vcomp (K.rwhisker adj1.counit (K.comp1 L2 R2))
              (eqToTwo (K.comp1_assoc L1 R1 (K.comp1 L2 R2)).symm))) := by
      have ha := (qM (K.comp1_assoc L1 R1 (K.comp1 L2 R2)) _ _).mp
        (qQ L1 R1 adj2.counit).symm
      rw [ha]
      have hmid : K.vcomp adj1.counit
          (K.vcomp (eqToTwo (congrArg (K.comp1 L1) (K.comp1_id1 R1)))
            (eqToTwo (K.comp1_assoc L1 R1 (K.id1 B)))) =
          K.vcomp adj1.counit (eqToTwo (K.comp1_id1 (K.comp1 L1 R1))) := by
        rw [qB]
      simp only [K.vcomp_assoc]
      rw [← K.vcomp_assoc (eqToTwo (congrArg (K.comp1 L1) (K.comp1_id1 R1))), qB]
      rw [← K.vcomp_assoc adj1.counit, ← K.vcomp_assoc (K.vcomp adj1.counit _),
        K.vcomp_assoc adj1.counit, vcomp_id1_interchange adj1.counit adj2.counit]
      simp only [K.vcomp_assoc]
    rw [← K.vcomp_assoc adj1.counit, ← K.vcomp_assoc (K.vcomp adj1.counit _),
      K.vcomp_assoc adj1.counit, h1]
    simp only [K.vcomp_assoc]
    congr 1
    -- Step 2: slide adj1.counit past θ
    have h2 : K.vcomp (eqToTwo (K.id1_comp1 (K.comp1 L2 R2)))
        (K.vcomp (K.rwhisker adj1.counit (K.comp1 L2 R2))
          (K.vcomp (eqToTwo (K.comp1_assoc L1 R1 (K.comp1 L2 R2)).symm)
            (K.vcomp (eqToTwo (congrArg (K.comp1 L1) (K.comp1_assoc R1 L2 R2)))
              (K.lwhisker L1 (K.rwhisker (K.lwhisker R1 θ) R2))))) =
        K.vcomp (K.rwhisker θ R2)
          (K.vcomp (eqToTwo (K.id1_comp1 (K.comp1 L1 R2)))
            (K.vcomp (K.rwhisker adj1.counit (K.comp1 L1 R2))
              (eqToTwo (by rw [K.comp1_assoc, K.comp1_assoc] :
                K.comp1 L1 (K.comp1 (K.comp1 R1 L1) R2) =
                K.comp1 (K.comp1 L1 R1) (K.comp1 L1 R2))))) := by
      have hlc' := congrArg (fun t => K.rwhisker t R2) (qQ L1 R1 θ)
      simp only [K.rwhisker_vcomp, qG] at hlc'
      have hwa1 := qV L1 (K.lwhisker R1 θ) R2
      have hwa2 := qV (K.comp1 L1 R1) θ R2
      have hstep : K.vcomp (eqToTwo (K.comp1_assoc L1 R1 (K.comp1 L2 R2)).symm)
          (K.vcomp (eqToTwo (congrArg (K.comp1 L1) (K.comp1_assoc R1 L2 R2)))
            (K.lwhisker L1 (K.rwhisker (K.lwhisker R1 θ) R2))) =
          K.vcomp (K.lwhisker (K.comp1 L1 R1) (K.rwhisker θ R2))
            (eqToTwo (by rw [K.comp1_assoc, K.comp1_assoc])) := by
        rw [← K.vcomp_assoc, qB]
        have hwa1' := (qM (K.comp1_assoc L1 (K.comp1 R1 L1) R2) _ _).mp hwa1.symm
        rw [hwa1']
        have hchain : K.vcomp (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) L2 R2))
            (K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k R2) (K.comp1_assoc L1 R1 L2).symm))
              (K.rwhisker (K.lwhisker L1 (K.lwhisker R1 θ)) R2)) =
            K.vcomp (K.lwhisker (K.comp1 L1 R1) (K.rwhisker θ R2))
              (K.vcomp (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) L1 R2))
                (eqToTwo (congrArg (fun k => K.comp1 k R2) (K.comp1_assoc L1 R1 L1).symm))) := by
          have hlc'' : K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k R2) (K.comp1_assoc L1 R1 L2).symm))
              (K.rwhisker (K.lwhisker L1 (K.lwhisker R1 θ)) R2) =
              K.vcomp (K.rwhisker (K.lwhisker (K.comp1 L1 R1) θ) R2)
                (eqToTwo (congrArg (fun k => K.comp1 k R2) (K.comp1_assoc L1 R1 L1).symm)) := by
            rw [qF, ← K.vcomp_assoc, hlc', K.vcomp_assoc, zH,
              K.vcomp_id2]
          rw [hlc'', ← K.vcomp_assoc, hwa2, K.vcomp_assoc]
        have hmerge : K.vcomp (eqToTwo ((congrArg (K.comp1 L1) (K.comp1_assoc R1 L2 R2)).trans
              (K.comp1_assoc L1 R1 (K.comp1 L2 R2)).symm))
            (eqToTwo (K.comp1_assoc L1 (K.comp1 R1 L2) R2)) =
          K.vcomp (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) L2 R2))
            (eqToTwo (congrArg (fun k => K.comp1 k R2) (K.comp1_assoc L1 R1 L2).symm)) := by
          rw [qB, qB]
        simp only [K.vcomp_assoc]
        rw [← K.vcomp_assoc (eqToTwo ((congrArg (K.comp1 L1) (K.comp1_assoc R1 L2 R2)).trans
            (K.comp1_assoc L1 R1 (K.comp1 L2 R2)).symm)), hmerge]
        simp only [K.vcomp_assoc]
        rw [← K.vcomp_assoc (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) L2 R2)),
          ← K.vcomp_assoc (K.vcomp (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) L2 R2)) _),
          K.vcomp_assoc (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) L2 R2)), hchain]
        simp only [K.vcomp_assoc, qB]
      rw [hstep]
      rw [← K.vcomp_assoc (K.rwhisker adj1.counit (K.comp1 L2 R2)),
        ← K.vcomp_assoc (eqToTwo (K.id1_comp1 (K.comp1 L2 R2))),
        zV adj1.counit (K.rwhisker θ R2)]
      simp only [K.vcomp_assoc]
    have h2_app : K.vcomp (eqToTwo (K.id1_comp1 (K.comp1 L2 R2)))
        (K.vcomp (K.rwhisker adj1.counit (K.comp1 L2 R2))
          (K.vcomp (eqToTwo (K.comp1_assoc L1 R1 (K.comp1 L2 R2)).symm)
            (K.vcomp (eqToTwo (congrArg (K.comp1 L1) (K.comp1_assoc R1 L2 R2)))
              (K.vcomp (K.lwhisker L1 (K.rwhisker (K.lwhisker R1 θ) R2))
                (K.vcomp (K.lwhisker L1 (K.rwhisker adj1.unit R2))
                  (eqToTwo (congrArg (K.comp1 L1) (K.id1_comp1 R2).symm))))))) =
        K.vcomp (K.rwhisker θ R2)
          (K.vcomp (eqToTwo (K.id1_comp1 (K.comp1 L1 R2)))
            (K.vcomp (K.rwhisker adj1.counit (K.comp1 L1 R2))
              (K.vcomp (eqToTwo (by rw [K.comp1_assoc, K.comp1_assoc]))
                (K.vcomp (K.lwhisker L1 (K.rwhisker adj1.unit R2))
                  (eqToTwo (congrArg (K.comp1 L1) (K.id1_comp1 R2).symm)))))) := by
      have := congrArg (fun t => K.vcomp t (K.vcomp (K.lwhisker L1 (K.rwhisker adj1.unit R2))
        (eqToTwo (congrArg (K.comp1 L1) (K.id1_comp1 R2).symm)))) h2
      simp only [K.vcomp_assoc] at this
      exact this
    rw [h2_app]
    -- Step 3: apply adj1.left_triangle right-whiskered by R2
    suffices hmid : K.vcomp (eqToTwo (K.id1_comp1 (K.comp1 L1 R2)))
        (K.vcomp (K.rwhisker adj1.counit (K.comp1 L1 R2))
          (K.vcomp (eqToTwo (by rw [K.comp1_assoc, K.comp1_assoc]))
            (K.vcomp (K.lwhisker L1 (K.rwhisker adj1.unit R2))
              (eqToTwo (congrArg (K.comp1 L1) (K.id1_comp1 R2).symm))))) =
        K.id2 (K.comp1 L1 R2) by
      rw [hmid, K.vcomp_id2]
    have htri := congrArg (fun t => K.rwhisker t R2) adj1.left_triangle
    simp only [K.rwhisker_vcomp, qG, K.rwhisker_id2] at htri
    have hrc := qe adj1.counit L1 R2
    have hwa := qV L1 adj1.unit R2
    rw [← htri]
    have hwa' : K.vcomp (eqToTwo (K.comp1_assoc L1 (K.comp1 R1 L1) R2).symm)
        (K.lwhisker L1 (K.rwhisker adj1.unit R2)) =
        K.vcomp (K.rwhisker (K.lwhisker L1 adj1.unit) R2)
          (eqToTwo (K.comp1_assoc L1 (K.id1 A) R2).symm) := by
      rw [qF, ← K.vcomp_assoc, hwa, K.vcomp_assoc, zH, K.vcomp_id2]
    have hfactor : eqToTwo (by rw [K.comp1_assoc, K.comp1_assoc] :
          K.comp1 L1 (K.comp1 (K.comp1 R1 L1) R2) =
          K.comp1 (K.comp1 L1 R1) (K.comp1 L1 R2)) =
        K.vcomp (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) L1 R2))
          (K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k R2) (K.comp1_assoc L1 R1 L1).symm))
            (eqToTwo (K.comp1_assoc L1 (K.comp1 R1 L1) R2).symm)) := by
      rw [qB, qB]
    rw [hfactor]
    simp only [K.vcomp_assoc]
    rw [← K.vcomp_assoc (K.rwhisker adj1.counit (K.comp1 L1 R2)), ← hrc,
      K.vcomp_assoc, ← K.vcomp_assoc (eqToTwo (K.id1_comp1 (K.comp1 L1 R2))), qB]
    congr 3
    rw [← K.vcomp_assoc, hwa', K.vcomp_assoc, qB]
  · intro heq
    have hR := congrArg (K.lwhisker R1) heq
    rw [K.lwhisker_vcomp, K.lwhisker_vcomp] at hR
    have hR2 := congrArg (fun t =>
      K.vcomp (eqToTwo (K.comp1_id1 R1))
        (K.vcomp t
          (K.vcomp (eqToTwo (K.comp1_assoc R1 L1 R2))
            (K.vcomp (K.rwhisker adj1.unit R2) (eqToTwo (K.id1_comp1 R2).symm))))) hR
    have hrhs : K.vcomp (eqToTwo (K.comp1_id1 R1))
        (K.vcomp (K.vcomp (K.lwhisker R1 adj2.counit) (K.lwhisker R1 (K.rwhisker θ R2)))
          (K.vcomp (eqToTwo (K.comp1_assoc R1 L1 R2))
            (K.vcomp (K.rwhisker adj1.unit R2) (eqToTwo (K.id1_comp1 R2).symm)))) =
        mate adj1 adj2 θ := by
      unfold mate
      simp only [K.vcomp_assoc]
      congr 2
      rw [← K.vcomp_assoc (K.lwhisker R1 (K.rwhisker θ R2)), ← qV R1 θ R2,
        K.vcomp_assoc]
    have hlhs : K.vcomp (eqToTwo (K.comp1_id1 R1))
        (K.vcomp (K.vcomp (K.lwhisker R1 adj1.counit) (K.lwhisker R1 (K.lwhisker L1 ψ)))
          (K.vcomp (eqToTwo (K.comp1_assoc R1 L1 R2))
            (K.vcomp (K.rwhisker adj1.unit R2) (eqToTwo (K.id1_comp1 R2).symm)))) =
        ψ := by
      rw [K.vcomp_assoc (K.lwhisker R1 adj1.counit),
        ← K.vcomp_assoc (K.lwhisker R1 (K.lwhisker L1 ψ)),
        ← qQ R1 L1 ψ,
        K.vcomp_assoc,
        zc adj1.unit ψ]
      have htri : K.vcomp
          (K.vcomp (eqToTwo (K.comp1_id1 R1))
            (K.vcomp (K.lwhisker R1 adj1.counit)
              (K.vcomp (eqToTwo (K.comp1_assoc R1 L1 R1))
                (K.vcomp (K.rwhisker adj1.unit R1) (eqToTwo (K.id1_comp1 R1).symm)))))
          ψ = ψ := by
        rw [adj1.right_triangle, K.id2_vcomp]
      simp only [K.vcomp_assoc] at htri
      exact htri
    rw [← hlhs, hR2, hrhs]

private theorem mate_id {K : MonoidalTwoCat} {A B : K.Obj} {L : K.Hom A B} {R : K.Hom B A}
    (adj : Adjunction K L R) :
    mate adj adj (K.id2 L) = K.id2 R := by
  symm
  rw [zJ]
  rw [K.lwhisker_id2, K.rwhisker_id2, K.vcomp_id2]

private theorem qn {K : MonoidalTwoCat} {A B : K.Obj}
    {L1 L2 L3 : K.Hom A B} {R1 R2 R3 : K.Hom B A}
    (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2) (adj3 : Adjunction K L3 R3)
    (θ2 : K.TwoHom L2 L3) (θ1 : K.TwoHom L1 L2) :
    mate adj1 adj3 (K.vcomp θ2 θ1) = K.vcomp (mate adj1 adj2 θ1) (mate adj2 adj3 θ2) := by
  symm
  rw [zJ]
  rw [K.lwhisker_vcomp, ← K.vcomp_assoc, (zJ adj1 adj2 θ1 _).mp rfl,
    K.vcomp_assoc, ← K.interchange θ1 (mate adj2 adj3 θ2), ← K.vcomp_assoc,
    (zJ adj2 adj3 θ2 _).mp rfl, K.vcomp_assoc, ← K.rwhisker_vcomp]

private def mateIso {K : MonoidalTwoCat} {A B : K.Obj}
    {L1 L2 : K.Hom A B} {R1 R2 : K.Hom B A}
    (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2)
    (e : TwoIso K L1 L2) : TwoIso K R2 R1 where
  hom := mate adj1 adj2 e.hom
  inv := mate adj2 adj1 e.inv
  hom_inv := by rw [← qn, e.inv_hom, mate_id]
  inv_hom := by rw [← qn, e.hom_inv, mate_id]

private theorem zR {K : MonoidalTwoCat} {A B C : K.Obj}
    {L1 : K.Hom A B} {R1 : K.Hom B A} (adj1 : Adjunction K L1 R1)
    {f g : K.Hom C B} (σ : K.TwoHom f g) :
    K.vcomp (eqToTwo (K.id1_comp1 g))
      (K.vcomp (K.rwhisker adj1.counit g)
        (K.vcomp (eqToTwo (K.comp1_assoc L1 R1 g).symm)
          (K.lwhisker L1 (K.lwhisker R1 σ)))) =
    K.vcomp σ
      (K.vcomp (eqToTwo (K.id1_comp1 f))
        (K.vcomp (K.rwhisker adj1.counit f)
          (eqToTwo (K.comp1_assoc L1 R1 f).symm))) := by
  have ha := (qM (K.comp1_assoc L1 R1 f) _ _).mp (qQ L1 R1 σ).symm
  rw [ha]
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (eqToTwo (K.comp1_assoc L1 R1 g).symm), zY, K.id2_vcomp]
  rw [← K.vcomp_assoc (K.rwhisker adj1.counit g), ← K.vcomp_assoc (eqToTwo (K.id1_comp1 g)),
    zV adj1.counit σ]
  simp only [K.vcomp_assoc]

private def adjTens {K : MonoidalTwoCat} {A1 B1 A2 B2 : K.Obj}
    {L1 : K.Hom A1 B1} {R1 : K.Hom B1 A1} {L2 : K.Hom A2 B2} {R2 : K.Hom B2 A2}
    (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2) :
    Adjunction K (K.tensHom L1 L2) (K.tensHom R1 R2) where
  unit :=
    K.vcomp (eqToTwo (K.tensHom_comp1 R1 L1 R2 L2).symm)
      (K.vcomp (K.tensTwo adj1.unit adj2.unit) (eqToTwo (K.tensHom_id1 A1 A2).symm))
  counit :=
    K.vcomp (eqToTwo (K.tensHom_id1 B1 B2))
      (K.vcomp (K.tensTwo adj1.counit adj2.counit) (eqToTwo (K.tensHom_comp1 L1 R1 L2 R2)))
  left_triangle := by
    simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC, K.vcomp_assoc]
    have h1 := qt adj1.counit L1 adj2.counit L2
    have h2 := qk L1 adj1.unit L2 adj2.unit
    have h1' : K.rwhisker (K.tensTwo adj1.counit adj2.counit) (K.tensHom L1 L2) =
        K.vcomp (eqToTwo (K.tensHom_comp1 (K.id1 B1) L1 (K.id1 B2) L2).symm)
          (K.vcomp (K.tensTwo (K.rwhisker adj1.counit L1) (K.rwhisker adj2.counit L2))
            (eqToTwo (K.tensHom_comp1 (K.comp1 L1 R1) L1 (K.comp1 L2 R2) L2))) := by
      exact (qF (K.tensHom_comp1 _ _ _ _) _ _).mp h1
    have h2' : K.lwhisker (K.tensHom L1 L2) (K.tensTwo adj1.unit adj2.unit) =
        K.vcomp (eqToTwo (K.tensHom_comp1 L1 (K.comp1 R1 L1) L2 (K.comp1 R2 L2)).symm)
          (K.vcomp (K.tensTwo (K.lwhisker L1 adj1.unit) (K.lwhisker L2 adj2.unit))
            (eqToTwo (K.tensHom_comp1 L1 (K.id1 A1) L2 (K.id1 A2)))) := by
      exact (qF (K.tensHom_comp1 _ _ _ _) _ _).mp h2
    rw [h1', h2']
    simp only [K.vcomp_assoc]
    have hm1 : K.vcomp (eqToTwo (K.id1_comp1 (K.tensHom L1 L2)))
        (K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k (K.tensHom L1 L2)) (K.tensHom_id1 B1 B2)))
          (eqToTwo (K.tensHom_comp1 (K.id1 B1) L1 (K.id1 B2) L2).symm)) =
        K.tensTwo (eqToTwo (K.id1_comp1 L1)) (eqToTwo (K.id1_comp1 L2)) := by
      rw [qB, qB, qP]
    have hm2 : K.vcomp (eqToTwo (K.tensHom_comp1 (K.comp1 L1 R1) L1 (K.comp1 L2 R2) L2))
        (K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k (K.tensHom L1 L2)) (K.tensHom_comp1 L1 R1 L2 R2)))
          (K.vcomp (eqToTwo (K.comp1_assoc (K.tensHom L1 L2) (K.tensHom R1 R2) (K.tensHom L1 L2)).symm)
            (K.vcomp (eqToTwo (congrArg (K.comp1 (K.tensHom L1 L2)) (K.tensHom_comp1 R1 L1 R2 L2).symm))
              (eqToTwo (K.tensHom_comp1 L1 (K.comp1 R1 L1) L2 (K.comp1 R2 L2)).symm)))) =
        K.tensTwo (eqToTwo (K.comp1_assoc L1 R1 L1).symm) (eqToTwo (K.comp1_assoc L2 R2 L2).symm) := by
      rw [qB, qB, qB, qB, qP]
    have hm3 : K.vcomp (eqToTwo (K.tensHom_comp1 L1 (K.id1 A1) L2 (K.id1 A2)))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.tensHom L1 L2)) (K.tensHom_id1 A1 A2).symm))
          (eqToTwo (K.comp1_id1 (K.tensHom L1 L2)).symm)) =
        K.tensTwo (eqToTwo (K.comp1_id1 L1).symm) (eqToTwo (K.comp1_id1 L2).symm) := by
      rw [qB, qB, qP]
    have hcomb := congrArg₂ K.tensTwo adj1.left_triangle adj2.left_triangle
    rw [K.tensTwo_id2] at hcomb
    simp only [K.tensTwo_vcomp] at hcomb
    rw [← hm1, ← hm2, ← hm3] at hcomb
    simp only [K.vcomp_assoc] at hcomb
    exact hcomb
  right_triangle := by
    simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC, K.vcomp_assoc]
    have h1 := qk R1 adj1.counit R2 adj2.counit
    have h2 := qt adj1.unit R1 adj2.unit R2
    have h1' : K.lwhisker (K.tensHom R1 R2) (K.tensTwo adj1.counit adj2.counit) =
        K.vcomp (eqToTwo (K.tensHom_comp1 R1 (K.id1 B1) R2 (K.id1 B2)).symm)
          (K.vcomp (K.tensTwo (K.lwhisker R1 adj1.counit) (K.lwhisker R2 adj2.counit))
            (eqToTwo (K.tensHom_comp1 R1 (K.comp1 L1 R1) R2 (K.comp1 L2 R2)))) := by
      exact (qF (K.tensHom_comp1 _ _ _ _) _ _).mp h1
    have h2' : K.rwhisker (K.tensTwo adj1.unit adj2.unit) (K.tensHom R1 R2) =
        K.vcomp (eqToTwo (K.tensHom_comp1 (K.comp1 R1 L1) R1 (K.comp1 R2 L2) R2).symm)
          (K.vcomp (K.tensTwo (K.rwhisker adj1.unit R1) (K.rwhisker adj2.unit R2))
            (eqToTwo (K.tensHom_comp1 (K.id1 A1) R1 (K.id1 A2) R2))) := by
      exact (qF (K.tensHom_comp1 _ _ _ _) _ _).mp h2
    rw [h1', h2']
    simp only [K.vcomp_assoc]
    have hm1 : K.vcomp (eqToTwo (K.comp1_id1 (K.tensHom R1 R2)))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.tensHom R1 R2)) (K.tensHom_id1 B1 B2)))
          (eqToTwo (K.tensHom_comp1 R1 (K.id1 B1) R2 (K.id1 B2)).symm)) =
        K.tensTwo (eqToTwo (K.comp1_id1 R1)) (eqToTwo (K.comp1_id1 R2)) := by
      rw [qB, qB, qP]
    have hm2 : K.vcomp (eqToTwo (K.tensHom_comp1 R1 (K.comp1 L1 R1) R2 (K.comp1 L2 R2)))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.tensHom R1 R2)) (K.tensHom_comp1 L1 R1 L2 R2)))
          (K.vcomp (eqToTwo (K.comp1_assoc (K.tensHom R1 R2) (K.tensHom L1 L2) (K.tensHom R1 R2)))
            (K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k (K.tensHom R1 R2)) (K.tensHom_comp1 R1 L1 R2 L2).symm))
              (eqToTwo (K.tensHom_comp1 (K.comp1 R1 L1) R1 (K.comp1 R2 L2) R2).symm)))) =
        K.tensTwo (eqToTwo (K.comp1_assoc R1 L1 R1)) (eqToTwo (K.comp1_assoc R2 L2 R2)) := by
      rw [qB, qB, qB, qB, qP]
    have hm3 : K.vcomp (eqToTwo (K.tensHom_comp1 (K.id1 A1) R1 (K.id1 A2) R2))
        (K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k (K.tensHom R1 R2)) (K.tensHom_id1 A1 A2).symm))
          (eqToTwo (K.id1_comp1 (K.tensHom R1 R2)).symm)) =
        K.tensTwo (eqToTwo (K.id1_comp1 R1).symm) (eqToTwo (K.id1_comp1 R2).symm) := by
      rw [qB, qB, qP]
    have hcomb := congrArg₂ K.tensTwo adj1.right_triangle adj2.right_triangle
    rw [K.tensTwo_id2] at hcomb
    simp only [K.tensTwo_vcomp] at hcomb
    rw [← hm1, ← hm2, ← hm3] at hcomb
    simp only [K.vcomp_assoc] at hcomb
    exact hcomb

private theorem zd {K : MonoidalTwoCat} {A1 B1 A2 B2 : K.Obj}
    {L1 L1' : K.Hom A1 B1} {R1 R1' : K.Hom B1 A1}
    {L2 L2' : K.Hom A2 B2} {R2 R2' : K.Hom B2 A2}
    (adj1 : Adjunction K L1 R1) (adj1' : Adjunction K L1' R1')
    (adj2 : Adjunction K L2 R2) (adj2' : Adjunction K L2' R2')
    (θ1 : K.TwoHom L1 L1') (θ2 : K.TwoHom L2 L2') :
    mate (adjTens adj1 adj2) (adjTens adj1' adj2') (K.tensTwo θ1 θ2) =
    K.tensTwo (mate adj1 adj1' θ1) (mate adj2 adj2' θ2) := by
  symm
  rw [zJ]
  unfold adjTens
  dsimp only
  simp only [K.vcomp_assoc]
  rw [qk, qt]
  rw [← K.vcomp_assoc (K.tensTwo adj1.counit adj2.counit),
    ← K.vcomp_assoc (K.tensTwo adj1'.counit adj2'.counit),
    ← K.tensTwo_vcomp, ← K.tensTwo_vcomp,
    (zJ adj1 adj1' θ1 _).mp rfl, (zJ adj2 adj2' θ2 _).mp rfl]

private def adjComp {K : MonoidalTwoCat} {A B C : K.Obj}
    {L1 : K.Hom A B} {R1 : K.Hom B A} {L2 : K.Hom B C} {R2 : K.Hom C B}
    (adj2 : Adjunction K L2 R2) (adj1 : Adjunction K L1 R1) :
    Adjunction K (K.comp1 L2 L1) (K.comp1 R1 R2) where
  unit :=
    K.vcomp (eqToTwo (K.comp1_assoc R1 R2 (K.comp1 L2 L1)).symm)
      (K.vcomp (K.lwhisker R1 (eqToTwo (K.comp1_assoc R2 L2 L1)))
        (K.vcomp (K.lwhisker R1 (K.rwhisker adj2.unit L1))
          (K.vcomp (K.lwhisker R1 (eqToTwo (K.id1_comp1 L1).symm)) adj1.unit)))
  counit :=
    K.vcomp adj2.counit
      (K.vcomp (K.lwhisker L2 (eqToTwo (K.id1_comp1 R2)))
        (K.vcomp (K.lwhisker L2 (K.rwhisker adj1.counit R2))
          (K.vcomp (K.lwhisker L2 (eqToTwo (K.comp1_assoc L1 R1 R2).symm))
            (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 R2))))))
  left_triangle := by
    simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
      K.vcomp_assoc, qB, qA]
    have hL2_unit : K.lwhisker (K.comp1 L2 L1) adj1.unit =
        K.vcomp (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 L1)).symm)
          (K.vcomp (K.lwhisker L2 (K.lwhisker L1 adj1.unit))
            (eqToTwo (K.comp1_assoc L2 L1 (K.id1 A)))) :=
      (qF (K.comp1_assoc L2 L1 (K.comp1 R1 L1)) _ _).mp (qQ L2 L1 adj1.unit)
    have hL2_u2 : K.lwhisker (K.comp1 L2 L1) (K.lwhisker R1 (K.rwhisker adj2.unit L1)) =
        K.vcomp (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 (K.comp1 (K.comp1 R2 L2) L1))).symm)
          (K.vcomp (K.lwhisker L2 (K.lwhisker L1 (K.lwhisker R1 (K.rwhisker adj2.unit L1))))
            (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 (K.comp1 (K.id1 B) L1))))) :=
      (qF (K.comp1_assoc L2 L1 _) _ _).mp
        (qQ L2 L1 (K.lwhisker R1 (K.rwhisker adj2.unit L1)))
    have hR_c1 : K.rwhisker (K.lwhisker L2 (K.rwhisker adj1.counit R2)) (K.comp1 L2 L1) =
        K.vcomp (eqToTwo (K.comp1_assoc L2 (K.comp1 (K.id1 B) R2) (K.comp1 L2 L1)).symm)
          (K.vcomp (K.lwhisker L2 (K.rwhisker (K.rwhisker adj1.counit R2) (K.comp1 L2 L1)))
            (eqToTwo (K.comp1_assoc L2 (K.comp1 (K.comp1 L1 R1) R2) (K.comp1 L2 L1)))) :=
      (qF (K.comp1_assoc L2 _ _) _ _).mp
        (qV L2 (K.rwhisker adj1.counit R2) (K.comp1 L2 L1))
    have hR_c1' : K.rwhisker (K.rwhisker adj1.counit R2) (K.comp1 L2 L1) =
        K.vcomp (eqToTwo (K.comp1_assoc (K.id1 B) R2 (K.comp1 L2 L1)).symm)
          (K.vcomp (K.rwhisker adj1.counit (K.comp1 R2 (K.comp1 L2 L1)))
            (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) R2 (K.comp1 L2 L1)))) :=
      (qF (K.comp1_assoc (K.id1 B) R2 (K.comp1 L2 L1)) _ _).mp
        (qe adj1.counit R2 (K.comp1 L2 L1))
    rw [hL2_unit, hL2_u2, hR_c1, hR_c1']
    simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
    have hinner : K.vcomp (eqToTwo (K.id1_comp1 (K.comp1 R2 (K.comp1 L2 L1))))
        (K.vcomp (K.rwhisker adj1.counit (K.comp1 R2 (K.comp1 L2 L1)))
          (K.vcomp (eqToTwo (K.comp1_assoc L1 R1 (K.comp1 R2 (K.comp1 L2 L1))).symm)
            (K.vcomp (K.lwhisker L1 (K.lwhisker R1 (eqToTwo (K.comp1_assoc R2 L2 L1))))
              (K.vcomp (K.lwhisker L1 (K.lwhisker R1 (K.rwhisker adj2.unit L1)))
                (K.vcomp (K.lwhisker L1 (K.lwhisker R1 (eqToTwo (K.id1_comp1 L1).symm)))
                  (K.vcomp (K.lwhisker L1 adj1.unit) (eqToTwo (K.comp1_id1 L1).symm))))))) =
        K.vcomp (eqToTwo (K.comp1_assoc R2 L2 L1))
          (K.vcomp (K.rwhisker adj2.unit L1) (eqToTwo (K.id1_comp1 L1).symm)) := by
      have hslide := zR adj1
        (K.vcomp (eqToTwo (K.comp1_assoc R2 L2 L1))
          (K.vcomp (K.rwhisker adj2.unit L1) (eqToTwo (K.id1_comp1 L1).symm)))
      simp only [K.lwhisker_vcomp, K.vcomp_assoc] at hslide
      have happ := congrArg (fun t => K.vcomp t (K.vcomp (K.lwhisker L1 adj1.unit) (eqToTwo (K.comp1_id1 L1).symm))) hslide
      simp only [K.vcomp_assoc] at happ
      rw [happ, adj1.left_triangle, K.vcomp_id2]
    have hL2_inner := congrArg (K.lwhisker L2) hinner
    simp only [K.lwhisker_vcomp, qC, qA] at hL2_inner
    -- Split the prefix eqToTwo to expose hL2_inner
    have hsplit : eqToTwo (by rw [K.comp1_assoc, K.id1_comp1] :
          K.comp1 L2 (K.comp1 (K.id1 B) (K.comp1 R2 (K.comp1 L2 L1))) =
          K.comp1 (K.comp1 L2 R2) (K.comp1 L2 L1)) =
        K.vcomp (eqToTwo (K.comp1_assoc L2 R2 (K.comp1 L2 L1)).symm)
          (eqToTwo (congrArg (K.comp1 L2) (K.id1_comp1 (K.comp1 R2 (K.comp1 L2 L1))))) := by
      rw [qB]
    rw [hsplit, K.vcomp_assoc, hL2_inner]
    simp only [qA]
    have htri2 := congrArg (fun t => K.rwhisker t L1) adj2.left_triangle
    simp only [K.rwhisker_vcomp, qG, K.rwhisker_id2] at htri2
    have hrc2' : K.rwhisker adj2.counit (K.comp1 L2 L1) =
        K.vcomp (eqToTwo (K.comp1_assoc (K.id1 C) L2 L1))
          (K.vcomp (K.rwhisker (K.rwhisker adj2.counit L2) L1)
            (eqToTwo (K.comp1_assoc (K.comp1 L2 R2) L2 L1).symm)) :=
      ((qM (K.comp1_assoc (K.comp1 L2 R2) L2 L1) _ _).mp
        (qe adj2.counit L2 L1).symm).trans (K.vcomp_assoc _ _ _)
    have hwa2' : K.lwhisker L2 (K.rwhisker adj2.unit L1) =
        K.vcomp (eqToTwo (K.comp1_assoc L2 (K.comp1 R2 L2) L1))
          (K.vcomp (K.rwhisker (K.lwhisker L2 adj2.unit) L1)
            (eqToTwo (K.comp1_assoc L2 (K.id1 B) L1).symm)) :=
      ((qM (K.comp1_assoc L2 (K.id1 B) L1) _ _).mp
        (qV L2 adj2.unit L1).symm).trans (K.vcomp_assoc _ _ _)
    rw [hrc2', hwa2', ← htri2]
    simp only [K.vcomp_assoc, qB, qA]
  right_triangle := by
    simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
      K.vcomp_assoc, qB, qA]
    have hR1_c2 : K.lwhisker (K.comp1 R1 R2) adj2.counit =
        K.vcomp (eqToTwo (K.comp1_assoc R1 R2 (K.id1 C)).symm)
          (K.vcomp (K.lwhisker R1 (K.lwhisker R2 adj2.counit))
            (eqToTwo (K.comp1_assoc R1 R2 (K.comp1 L2 R2)))) :=
      (qF (K.comp1_assoc R1 R2 (K.id1 C)) _ _).mp (qQ R1 R2 adj2.counit)
    have hR1_c1 : K.lwhisker (K.comp1 R1 R2) (K.lwhisker L2 (K.rwhisker adj1.counit R2)) =
        K.vcomp (eqToTwo (K.comp1_assoc R1 R2 (K.comp1 L2 (K.comp1 (K.id1 B) R2))).symm)
          (K.vcomp (K.lwhisker R1 (K.lwhisker R2 (K.lwhisker L2 (K.rwhisker adj1.counit R2))))
            (eqToTwo (K.comp1_assoc R1 R2 (K.comp1 L2 (K.comp1 (K.comp1 L1 R1) R2))))) :=
      (qF (K.comp1_assoc R1 R2 _) _ _).mp
        (qQ R1 R2 (K.lwhisker L2 (K.rwhisker adj1.counit R2)))
    have hR2_u2 : K.rwhisker (K.lwhisker R1 (K.rwhisker adj2.unit L1)) (K.comp1 R1 R2) =
        K.vcomp (eqToTwo (K.comp1_assoc R1 (K.comp1 (K.comp1 R2 L2) L1) (K.comp1 R1 R2)).symm)
          (K.vcomp (K.lwhisker R1 (K.rwhisker (K.rwhisker adj2.unit L1) (K.comp1 R1 R2)))
            (eqToTwo (K.comp1_assoc R1 (K.comp1 (K.id1 B) L1) (K.comp1 R1 R2)))) :=
      (qF (K.comp1_assoc R1 _ _) _ _).mp
        (qV R1 (K.rwhisker adj2.unit L1) (K.comp1 R1 R2))
    have hR2_u2' : K.rwhisker (K.rwhisker adj2.unit L1) (K.comp1 R1 R2) =
        K.vcomp (eqToTwo (K.comp1_assoc (K.comp1 R2 L2) L1 (K.comp1 R1 R2)).symm)
          (K.vcomp (K.rwhisker adj2.unit (K.comp1 L1 (K.comp1 R1 R2)))
            (eqToTwo (K.comp1_assoc (K.id1 B) L1 (K.comp1 R1 R2)))) :=
      (qF (K.comp1_assoc (K.comp1 R2 L2) L1 (K.comp1 R1 R2)) _ _).mp
        (qe adj2.unit L1 (K.comp1 R1 R2))
    rw [hR1_c2, hR1_c1, hR2_u2, hR2_u2']
    simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
    let σ := K.vcomp (eqToTwo (K.id1_comp1 R2))
      (K.vcomp (K.rwhisker adj1.counit R2) (eqToTwo (K.comp1_assoc L1 R1 R2).symm))
    have hinner : K.vcomp (eqToTwo (K.comp1_id1 R2))
        (K.vcomp (K.lwhisker R2 adj2.counit)
          (K.vcomp (K.lwhisker R2 (K.lwhisker L2 σ))
            (K.vcomp (eqToTwo (K.comp1_assoc R2 L2 (K.comp1 L1 (K.comp1 R1 R2))))
              (K.vcomp (K.rwhisker adj2.unit (K.comp1 L1 (K.comp1 R1 R2)))
                (eqToTwo (K.id1_comp1 (K.comp1 L1 (K.comp1 R1 R2))).symm))))) = σ := by
      have hlc' : K.vcomp (K.lwhisker R2 (K.lwhisker L2 σ))
          (eqToTwo (K.comp1_assoc R2 L2 (K.comp1 L1 (K.comp1 R1 R2)))) =
          K.vcomp (eqToTwo (K.comp1_assoc R2 L2 R2)) (K.lwhisker (K.comp1 R2 L2) σ) :=
        (qQ R2 L2 σ).symm
      rw [← K.vcomp_assoc (K.lwhisker R2 (K.lwhisker L2 σ)), hlc', K.vcomp_assoc,
        zc adj2.unit σ]
      have htri2' : K.vcomp
          (K.vcomp (eqToTwo (K.comp1_id1 R2))
            (K.vcomp (K.lwhisker R2 adj2.counit)
              (K.vcomp (eqToTwo (K.comp1_assoc R2 L2 R2))
                (K.vcomp (K.rwhisker adj2.unit R2) (eqToTwo (K.id1_comp1 R2).symm))))) σ = σ := by
        rw [adj2.right_triangle, K.id2_vcomp]
      simp only [K.vcomp_assoc] at htri2'
      exact htri2'
    have hR1_inner := congrArg (K.lwhisker R1) hinner
    simp only [σ, K.lwhisker_vcomp, qC, K.vcomp_assoc, qA] at hR1_inner
    -- Simpler: split the eqToTwo before adj1.unit!
    have hsplit_top : eqToTwo (by rw [K.comp1_id1] :
          K.comp1 R1 (K.comp1 R2 (K.id1 C)) = K.comp1 R1 R2) =
        eqToTwo (congrArg (K.comp1 R1) (K.comp1_id1 R2)) := rfl
    have hsplit_bot : eqToTwo (by rw [K.comp1_assoc, K.id1_comp1] :
          K.comp1 (K.comp1 R1 L1) (K.comp1 R1 R2) =
          K.comp1 R1 (K.comp1 (K.id1 B) (K.comp1 L1 (K.comp1 R1 R2)))) =
        K.vcomp (eqToTwo (congrArg (K.comp1 R1) (K.id1_comp1 (K.comp1 L1 (K.comp1 R1 R2))).symm))
          (eqToTwo (K.comp1_assoc R1 L1 (K.comp1 R1 R2))) := by
      rw [qB]
    rw [hsplit_top, hsplit_bot]
    simp only [K.vcomp_assoc]
    have hR1_inner' := congrArg (fun t => K.vcomp t
      (K.vcomp (eqToTwo (K.comp1_assoc R1 L1 (K.comp1 R1 R2)))
        (K.vcomp (K.rwhisker adj1.unit (K.comp1 R1 R2))
          (eqToTwo (K.id1_comp1 (K.comp1 R1 R2)).symm)))) hR1_inner
    simp only [K.vcomp_assoc] at hR1_inner'
    rw [hR1_inner']
    simp only [qA]
    have htri1 := congrArg (fun t => K.rwhisker t R2) adj1.right_triangle
    simp only [K.rwhisker_vcomp, qG, K.rwhisker_id2] at htri1
    have hwa1' : K.lwhisker R1 (K.rwhisker adj1.counit R2) =
        K.vcomp (eqToTwo (K.comp1_assoc R1 (K.id1 B) R2))
          (K.vcomp (K.rwhisker (K.lwhisker R1 adj1.counit) R2)
            (eqToTwo (K.comp1_assoc R1 (K.comp1 L1 R1) R2).symm)) :=
      ((qM (K.comp1_assoc R1 (K.comp1 L1 R1) R2) _ _).mp
        (qV R1 adj1.counit R2).symm).trans (K.vcomp_assoc _ _ _)
    have hrc1' : K.rwhisker adj1.unit (K.comp1 R1 R2) =
        K.vcomp (eqToTwo (K.comp1_assoc (K.comp1 R1 L1) R1 R2))
          (K.vcomp (K.rwhisker (K.rwhisker adj1.unit R1) R2)
            (eqToTwo (K.comp1_assoc (K.id1 A) R1 R2).symm)) :=
      ((qM (K.comp1_assoc (K.id1 A) R1 R2) _ _).mp
        (qe adj1.unit R1 R2).symm).trans (K.vcomp_assoc _ _ _)
    rw [hwa1', hrc1', ← htri1]
    simp only [K.vcomp_assoc, qB, qA]

private theorem zA {K : MonoidalTwoCat} {A B C : K.Obj}
    {L1 L1' : K.Hom A B} {R1 R1' : K.Hom B A} {L2 : K.Hom B C} {R2 : K.Hom C B}
    (adj2 : Adjunction K L2 R2) (adj1 : Adjunction K L1 R1) (adj1' : Adjunction K L1' R1')
    (θ : K.TwoHom L1 L1') :
    mate (adjComp adj2 adj1) (adjComp adj2 adj1') (K.lwhisker L2 θ) =
    K.rwhisker (mate adj1 adj1' θ) R2 := by
  symm
  rw [zJ]
  unfold adjComp
  dsimp only
  simp only [K.vcomp_assoc]
  have hl1 : K.lwhisker (K.comp1 L2 L1) (K.rwhisker (mate adj1 adj1' θ) R2) =
      K.vcomp (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 R2)).symm)
        (K.vcomp (K.lwhisker L2 (K.lwhisker L1 (K.rwhisker (mate adj1 adj1' θ) R2)))
          (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1' R2)))) :=
    (qF (K.comp1_assoc L2 L1 (K.comp1 R1 R2)) _ _).mp
      (qQ L2 L1 (K.rwhisker (mate adj1 adj1' θ) R2))
  have hl2 : K.lwhisker L1 (K.rwhisker (mate adj1 adj1' θ) R2) =
      K.vcomp (eqToTwo (K.comp1_assoc L1 R1 R2))
        (K.vcomp (K.rwhisker (K.lwhisker L1 (mate adj1 adj1' θ)) R2)
          (eqToTwo (K.comp1_assoc L1 R1' R2).symm)) :=
    ((qM (K.comp1_assoc L1 R1' R2) _ _).mp
      (qV L1 (mate adj1 adj1' θ) R2).symm).trans (K.vcomp_assoc _ _ _)
  have hr1 : K.rwhisker (K.lwhisker L2 θ) (K.comp1 R1' R2) =
      K.vcomp (eqToTwo (K.comp1_assoc L2 L1' (K.comp1 R1' R2)).symm)
        (K.vcomp (K.lwhisker L2 (K.rwhisker θ (K.comp1 R1' R2)))
          (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1' R2)))) :=
    (qF (K.comp1_assoc L2 L1' (K.comp1 R1' R2)) _ _).mp
      (qV L2 θ (K.comp1 R1' R2))
  have hr2 : K.rwhisker θ (K.comp1 R1' R2) =
      K.vcomp (eqToTwo (K.comp1_assoc L1' R1' R2))
        (K.vcomp (K.rwhisker (K.rwhisker θ R1') R2)
          (eqToTwo (K.comp1_assoc L1 R1' R2).symm)) :=
    ((qM (K.comp1_assoc L1 R1' R2) _ _).mp
      (qe θ R1' R2).symm).trans (K.vcomp_assoc _ _ _)
  rw [hl1, hl2, hr1, hr2]
  simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qA,
    qB, ql, K.id2_vcomp]
  congr 2
  rw [← K.vcomp_assoc (K.lwhisker L2 (K.rwhisker adj1.counit R2)),
    ← K.lwhisker_vcomp, ← K.rwhisker_vcomp,
    (zJ adj1 adj1' θ _).mp rfl, K.rwhisker_vcomp, K.lwhisker_vcomp, K.vcomp_assoc]

private theorem zM {K : MonoidalTwoCat} {A B C : K.Obj}
    {L1 : K.Hom A B} {R1 : K.Hom B A} {L2 L2' : K.Hom B C} {R2 R2' : K.Hom C B}
    (adj2 : Adjunction K L2 R2) (adj2' : Adjunction K L2' R2') (adj1 : Adjunction K L1 R1)
    (θ : K.TwoHom L2 L2') :
    mate (adjComp adj2 adj1) (adjComp adj2' adj1) (K.rwhisker θ L1) =
    K.lwhisker R1 (mate adj2 adj2' θ) := by
  symm
  rw [zJ]
  unfold adjComp
  dsimp only
  simp only [K.vcomp_assoc]
  have hl : K.lwhisker (K.comp1 L2 L1) (K.lwhisker R1 (mate adj2 adj2' θ)) =
      K.vcomp (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 R2)).symm)
        (K.vcomp (K.lwhisker L2 (K.lwhisker L1 (K.lwhisker R1 (mate adj2 adj2' θ))))
          (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 R2')))) :=
    (qF (K.comp1_assoc L2 L1 (K.comp1 R1 R2)) _ _).mp
      (qQ L2 L1 (K.lwhisker R1 (mate adj2 adj2' θ)))
  rw [hl]
  simp only [qC, qA]
  have hslide := congrArg (K.lwhisker L2) (zR adj1 (mate adj2 adj2' θ))
  simp only [K.lwhisker_vcomp, qC] at hslide
  have hslide' := congrArg (fun t => K.vcomp t (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 R2')))) hslide
  simp only [K.vcomp_assoc] at hslide'
  rw [hslide']
  rw [← K.vcomp_assoc adj2.counit, (zJ adj2 adj2' θ _).mp rfl, K.vcomp_assoc]
  congr 1
  -- Now slide `K.rwhisker θ R2'` past `K.lwhisker L2 σ`
  let σ := K.vcomp (eqToTwo (K.id1_comp1 R2'))
    (K.vcomp (K.rwhisker adj1.counit R2') (eqToTwo (K.comp1_assoc L1 R1 R2').symm))
  have hint : K.vcomp (K.rwhisker θ R2') (K.lwhisker L2 σ) =
      K.vcomp (K.lwhisker L2' σ) (K.rwhisker θ (K.comp1 L1 (K.comp1 R1 R2'))) :=
    (K.interchange θ σ).symm
  have hre : K.rwhisker θ (K.comp1 L1 (K.comp1 R1 R2')) =
      K.vcomp (eqToTwo (K.comp1_assoc L2' L1 (K.comp1 R1 R2')))
        (K.vcomp (K.rwhisker (K.rwhisker θ L1) (K.comp1 R1 R2'))
          (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 R2')).symm)) :=
    ((qM (K.comp1_assoc L2 L1 (K.comp1 R1 R2')) _ _).mp
      (qe θ L1 (K.comp1 R1 R2')).symm).trans (K.vcomp_assoc _ _ _)
  have hint' := congrArg (fun t => K.vcomp t (eqToTwo (K.comp1_assoc L2 L1 (K.comp1 R1 R2')))) hint
  simp only [σ, K.lwhisker_vcomp, qC, K.vcomp_assoc] at hint'
  rw [hint', hre]
  simp only [K.vcomp_assoc, qA, qB, ql, K.vcomp_id2]

/-- Two adjunctions `L1 ⊣ R1` and `L2 ⊣ R2` are compatible across equalities `hL : L1 = L2`
and `hR : R1 = R2` iff the mate of `eqToTwo hL` is `eqToTwo hR.symm`. -/
private def qY {K : MonoidalTwoCat} {A B : K.Obj}
    {L1 L2 : K.Hom A B} {R1 R2 : K.Hom B A}
    (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2)
    (hL : L1 = L2) (hR : R1 = R2) : Prop :=
  mate adj1 adj2 (eqToTwo hL) = eqToTwo hR.symm

private theorem qs {K : MonoidalTwoCat} {A B : K.Obj}
    {L1 L2 : K.Hom A B} {R1 R2 : K.Hom B A}
    (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2)
    (hL : L1 = L2) (hR : R1 = R2) :
    qY adj1 adj2 hL hR ↔
    K.vcomp adj1.counit (eqToTwo (congrArg (K.comp1 L1) hR.symm)) =
    K.vcomp adj2.counit (eqToTwo (congrArg (fun k => K.comp1 k R2) hL)) := by
  unfold qY
  rw [eq_comm, zJ, qC, qG]

private theorem qJ {K : MonoidalTwoCat} {A B : K.Obj}
    {L : K.Hom A B} {R : K.Hom B A} (adj : Adjunction K L R) :
    qY adj adj rfl rfl := by
  unfold qY; simp only [ql, mate_id]

private theorem qN {K : MonoidalTwoCat} {A B : K.Obj}
    {L1 L2 : K.Hom A B} {R1 R2 : K.Hom B A}
    {adj1 : Adjunction K L1 R1} {adj2 : Adjunction K L2 R2}
    {hL : L1 = L2} {hR : R1 = R2}
    (h : qY adj1 adj2 hL hR) :
    qY adj2 adj1 hL.symm hR.symm := by
  rw [qs] at h ⊢
  have h1 := congrArg (fun t => K.vcomp t (eqToTwo (by rw [hL, hR] : K.comp1 L2 R1 = K.comp1 L1 R2))) h
  simp only [K.vcomp_assoc, qB] at h1
  exact h1.symm

private theorem qE {K : MonoidalTwoCat} {A B : K.Obj}
    {L1 L2 L3 : K.Hom A B} {R1 R2 R3 : K.Hom B A}
    {adj1 : Adjunction K L1 R1} {adj2 : Adjunction K L2 R2} {adj3 : Adjunction K L3 R3}
    {hL1 : L1 = L2} {hL2 : L2 = L3} {hR1 : R1 = R2} {hR2 : R2 = R3}
    (h1 : qY adj1 adj2 hL1 hR1) (h2 : qY adj2 adj3 hL2 hR2) :
    qY adj1 adj3 (hL1.trans hL2) (hR1.trans hR2) := by
  unfold qY at h1 h2 ⊢
  rw [← qB hL1 hL2, qn adj1 adj2 adj3, h1, h2, qB]

private theorem qm {K : MonoidalTwoCat} {A1 B1 A2 B2 : K.Obj}
    {L1 L1' : K.Hom A1 B1} {R1 R1' : K.Hom B1 A1}
    {L2 L2' : K.Hom A2 B2} {R2 R2' : K.Hom B2 A2}
    {adj1 : Adjunction K L1 R1} {adj1' : Adjunction K L1' R1'}
    {adj2 : Adjunction K L2 R2} {adj2' : Adjunction K L2' R2'}
    {hL1 : L1 = L1'} {hR1 : R1 = R1'} {hL2 : L2 = L2'} {hR2 : R2 = R2'}
    (h1 : qY adj1 adj1' hL1 hR1) (h2 : qY adj2 adj2' hL2 hR2) :
    qY (adjTens adj1 adj2) (adjTens adj1' adj2')
      (congrArg₂ K.tensHom hL1 hL2) (congrArg₂ K.tensHom hR1 hR2) := by
  unfold qY at h1 h2 ⊢
  rw [← qP hL1 hL2, zd, h1, h2, qP]

private theorem qO {K : MonoidalTwoCat} {A B C : K.Obj}
    {L1 L1' : K.Hom A B} {R1 R1' : K.Hom B A}
    {L2 L2' : K.Hom B C} {R2 R2' : K.Hom C B}
    {adj2 : Adjunction K L2 R2} {adj2' : Adjunction K L2' R2'}
    {adj1 : Adjunction K L1 R1} {adj1' : Adjunction K L1' R1'}
    {hL2 : L2 = L2'} {hR2 : R2 = R2'} {hL1 : L1 = L1'} {hR1 : R1 = R1'}
    (h2 : qY adj2 adj2' hL2 hR2) (h1 : qY adj1 adj1' hL1 hR1) :
    qY (adjComp adj2 adj1) (adjComp adj2' adj1')
      (congrArg₂ K.comp1 hL2 hL1) (congrArg₂ K.comp1 hR1 hR2) := by
  unfold qY at h1 h2 ⊢
  have hsplit : eqToTwo (congrArg₂ K.comp1 hL2 hL1) =
      K.vcomp (K.lwhisker L2' (eqToTwo hL1)) (K.rwhisker (eqToTwo hL2) L1) := by
    rw [qC, qG, qB]
  rw [hsplit, qn (adjComp adj2 adj1) (adjComp adj2' adj1) (adjComp adj2' adj1'),
    zM, zA, h2, h1, qC, qG, qB]

private theorem qi {K : MonoidalTwoCat} {A B : K.Obj}
    {L : K.Hom A B} {R : K.Hom B A} (adj : Adjunction K L R) :
    qY (adjComp (adjId K B) adj) adj (K.id1_comp1 L) (K.comp1_id1 R) := by
  rw [qs]
  unfold adjComp adjId adjIso
  dsimp only
  simp only [qC, K.vcomp_assoc, qB, qA]
  have h1 := zG (K.rwhisker adj.counit (K.id1 B))
  have h2 := zN adj.counit
  have h1' : K.vcomp (eqToTwo (K.id1_comp1 (K.comp1 (K.id1 B) (K.id1 B))))
      (K.lwhisker (K.id1 B) (K.rwhisker adj.counit (K.id1 B))) =
      K.vcomp (K.rwhisker adj.counit (K.id1 B))
        (eqToTwo (K.id1_comp1 (K.comp1 (K.comp1 L R) (K.id1 B)))) := h1
  have hsplit : eqToTwo (by rw [K.id1_comp1, K.id1_comp1] :
        K.comp1 (K.id1 B) (K.comp1 (K.id1 B) (K.id1 B)) = K.id1 B) =
      K.vcomp (eqToTwo (K.id1_comp1 (K.id1 B)))
        (eqToTwo (K.id1_comp1 (K.comp1 (K.id1 B) (K.id1 B)))) := by
    rw [qB]
  rw [hsplit, K.vcomp_assoc, ← K.vcomp_assoc (eqToTwo (K.id1_comp1 (K.comp1 (K.id1 B) (K.id1 B)))),
    h1', K.vcomp_assoc]
  rw [← K.vcomp_assoc (eqToTwo (K.id1_comp1 (K.id1 B))), h2, K.vcomp_assoc]
  simp only [qB]

private theorem zO {K : MonoidalTwoCat} {A B : K.Obj}
    {L : K.Hom A B} {R : K.Hom B A} (adj : Adjunction K L R) :
    qY (adjComp adj (adjId K A)) adj (K.comp1_id1 L) (K.id1_comp1 R) := by
  rw [qs]
  unfold adjComp adjId adjIso
  dsimp only
  simp only [qG, qC, K.vcomp_assoc, qB]

private theorem zZ {K : MonoidalTwoCat} (A B : K.Obj) :
    qY (adjTens (adjId K A) (adjId K B)) (adjId K (K.tensObj A B))
      (K.tensHom_id1 A B) (K.tensHom_id1 A B) := by
  rw [qs]
  unfold adjTens adjId adjIso
  dsimp only
  rw [qP]
  simp only [qB]

private theorem qK {K : MonoidalTwoCat} {A B C D : K.Obj}
    {L1 : K.Hom A B} {R1 : K.Hom B A}
    {L2 : K.Hom B C} {R2 : K.Hom C B}
    {L3 : K.Hom C D} {R3 : K.Hom D C}
    (adj3 : Adjunction K L3 R3) (adj2 : Adjunction K L2 R2) (adj1 : Adjunction K L1 R1) :
    qY (adjComp (adjComp adj3 adj2) adj1) (adjComp adj3 (adjComp adj2 adj1))
      (K.comp1_assoc L3 L2 L1) (K.comp1_assoc R1 R2 R3).symm := by
  rw [qs]
  unfold adjComp
  dsimp only
  simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
    K.vcomp_assoc, qB, qA]
  have h2 : K.rwhisker (K.lwhisker L2 (K.rwhisker adj1.counit R2)) R3 =
      K.vcomp (eqToTwo (K.comp1_assoc L2 (K.comp1 (K.id1 B) R2) R3).symm)
        (K.vcomp (K.lwhisker L2 (K.rwhisker (K.rwhisker adj1.counit R2) R3))
          (eqToTwo (K.comp1_assoc L2 (K.comp1 (K.comp1 L1 R1) R2) R3))) :=
    (qF (K.comp1_assoc L2 _ _) _ _).mp
      (qV L2 (K.rwhisker adj1.counit R2) R3)
  have h3 : K.rwhisker (K.rwhisker adj1.counit R2) R3 =
      K.vcomp (eqToTwo (K.comp1_assoc (K.id1 B) R2 R3).symm)
        (K.vcomp (K.rwhisker adj1.counit (K.comp1 R2 R3))
          (eqToTwo (K.comp1_assoc (K.comp1 L1 R1) R2 R3))) :=
    (qF (K.comp1_assoc (K.id1 B) R2 R3) _ _).mp
      (qe adj1.counit R2 R3)
  have h4 : K.lwhisker (K.comp1 L3 L2) (K.rwhisker adj1.counit (K.comp1 R2 R3)) =
      K.vcomp (eqToTwo (K.comp1_assoc L3 L2 (K.comp1 (K.id1 B) (K.comp1 R2 R3))).symm)
        (K.vcomp (K.lwhisker L3 (K.lwhisker L2 (K.rwhisker adj1.counit (K.comp1 R2 R3))))
          (eqToTwo (K.comp1_assoc L3 L2 (K.comp1 (K.comp1 L1 R1) (K.comp1 R2 R3))))) :=
    (qF (K.comp1_assoc L3 L2 _) _ _).mp
      (qQ L3 L2 (K.rwhisker adj1.counit (K.comp1 R2 R3)))
  rw [h2, h3, h4]
  simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]

private theorem qg {K : MonoidalTwoCat}
    {A1 B1 C1 A2 B2 C2 : K.Obj}
    {L1 : K.Hom A1 B1} {R1 : K.Hom B1 A1} {M1 : K.Hom B1 C1} {S1 : K.Hom C1 B1}
    {L2 : K.Hom A2 B2} {R2 : K.Hom B2 A2} {M2 : K.Hom B2 C2} {S2 : K.Hom C2 B2}
    (adjM1 : Adjunction K M1 S1) (adjL1 : Adjunction K L1 R1)
    (adjM2 : Adjunction K M2 S2) (adjL2 : Adjunction K L2 R2) :
    qY
      (adjComp (adjTens adjM1 adjM2) (adjTens adjL1 adjL2))
      (adjTens (adjComp adjM1 adjL1) (adjComp adjM2 adjL2))
      (K.tensHom_comp1 M1 L1 M2 L2) (K.tensHom_comp1 R1 S1 R2 S2) := by
  rw [qs]
  unfold adjComp adjTens
  dsimp only
  simp only [K.lwhisker_vcomp, K.rwhisker_vcomp, qC, qG,
    K.vcomp_assoc, qB, qA]
  have h1 : K.rwhisker (K.tensTwo adjL1.counit adjL2.counit) (K.tensHom S1 S2) =
      K.vcomp (eqToTwo (K.tensHom_comp1 (K.id1 B1) S1 (K.id1 B2) S2).symm)
        (K.vcomp (K.tensTwo (K.rwhisker adjL1.counit S1) (K.rwhisker adjL2.counit S2))
          (eqToTwo (K.tensHom_comp1 (K.comp1 L1 R1) S1 (K.comp1 L2 R2) S2))) :=
    (qF (K.tensHom_comp1 _ _ _ _) _ _).mp
      (qt adjL1.counit S1 adjL2.counit S2)
  have h2 : K.lwhisker (K.tensHom M1 M2)
      (K.tensTwo (K.rwhisker adjL1.counit S1) (K.rwhisker adjL2.counit S2)) =
      K.vcomp (eqToTwo (K.tensHom_comp1 M1 (K.comp1 (K.id1 B1) S1) M2 (K.comp1 (K.id1 B2) S2)).symm)
        (K.vcomp (K.tensTwo (K.lwhisker M1 (K.rwhisker adjL1.counit S1))
                            (K.lwhisker M2 (K.rwhisker adjL2.counit S2)))
          (eqToTwo (K.tensHom_comp1 M1 (K.comp1 (K.comp1 L1 R1) S1) M2 (K.comp1 (K.comp1 L2 R2) S2)))) :=
    (qF (K.tensHom_comp1 _ _ _ _) _ _).mp
      (qk M1 (K.rwhisker adjL1.counit S1) M2 (K.rwhisker adjL2.counit S2))
  rw [h1]
  simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qA]
  rw [h2]
  simp only [K.vcomp_assoc, qB, qA]
  simp only [K.tensTwo_vcomp, qP, K.vcomp_assoc, qB]

private theorem zS {K : MonoidalTwoCat} {A B : K.Obj}
    {f1 f2 : K.Hom A B} {g1 g2 : K.Hom B A}
    (hfg1 : K.comp1 f1 g1 = K.id1 B) (hgf1 : K.comp1 g1 f1 = K.id1 A)
    (hfg2 : K.comp1 f2 g2 = K.id1 B) (hgf2 : K.comp1 g2 f2 = K.id1 A)
    (hL : f1 = f2) (hR : g1 = g2) :
    qY (adjIso f1 g1 hfg1 hgf1) (adjIso f2 g2 hfg2 hgf2) hL hR := by
  rw [qs]
  unfold adjIso
  dsimp only
  simp only [qB]

private theorem qu {K : MonoidalTwoCat} {A B C : K.Obj}
    {f1 : K.Hom A B} {g1 : K.Hom B A} {f2 : K.Hom B C} {g2 : K.Hom C B}
    (hfg1 : K.comp1 f1 g1 = K.id1 B) (hgf1 : K.comp1 g1 f1 = K.id1 A)
    (hfg2 : K.comp1 f2 g2 = K.id1 C) (hgf2 : K.comp1 g2 f2 = K.id1 B) :
    qY (adjComp (adjIso f2 g2 hfg2 hgf2) (adjIso f1 g1 hfg1 hgf1))
      (adjIso (K.comp1 f2 f1) (K.comp1 g1 g2)
        (by rw [K.comp1_assoc, ← K.comp1_assoc f1, hfg1, K.id1_comp1, hfg2])
        (by rw [K.comp1_assoc, ← K.comp1_assoc g2, hgf2, K.id1_comp1, hgf1]))
      rfl rfl := by
  rw [qs]
  unfold adjComp adjIso
  dsimp only
  simp only [qG, qC, qB]

private theorem zI {K : MonoidalTwoCat} {A1 B1 A2 B2 : K.Obj}
    {f1 : K.Hom A1 B1} {g1 : K.Hom B1 A1} {f2 : K.Hom A2 B2} {g2 : K.Hom B2 A2}
    (hfg1 : K.comp1 f1 g1 = K.id1 B1) (hgf1 : K.comp1 g1 f1 = K.id1 A1)
    (hfg2 : K.comp1 f2 g2 = K.id1 B2) (hgf2 : K.comp1 g2 f2 = K.id1 A2) :
    qY (adjTens (adjIso f1 g1 hfg1 hgf1) (adjIso f2 g2 hfg2 hgf2))
      (adjIso (K.tensHom f1 f2) (K.tensHom g1 g2)
        (by rw [K.tensHom_comp1, hfg1, hfg2, K.tensHom_id1])
        (by rw [K.tensHom_comp1, hgf1, hgf2, K.tensHom_id1]))
      rfl rfl := by
  rw [qs]
  unfold adjTens adjIso
  dsimp only
  rw [qP]
  simp only [qB]

private theorem rwhisker_eq_id1 {K : MonoidalTwoCat} {A B : K.Obj}
    {g₁ g₂ : K.Hom A B} (β : K.TwoHom g₁ g₂) {f : K.Hom A A} (hf : f = K.id1 A) :
    K.rwhisker β f =
    K.vcomp (eqToTwo (by rw [hf, K.comp1_id1] : K.comp1 g₂ f = g₂).symm)
      (K.vcomp β (eqToTwo (by rw [hf, K.comp1_id1] : K.comp1 g₁ f = g₁))) := by
  subst hf
  exact (qF (K.comp1_id1 g₂) _ _).mp (zN β)

private theorem adjCompat_α_nat {K : MonoidalTwoCat} {A B C A' B' C' : K.Obj}
    {L1 : K.Hom A A'} {R1 : K.Hom A' A}
    {L2 : K.Hom B B'} {R2 : K.Hom B' B}
    {L3 : K.Hom C C'} {R3 : K.Hom C' C}
    (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2) (adj3 : Adjunction K L3 R3) :
    qY
      (adjComp (adjIso (K.α A' B' C') (K.αInv A' B' C') (K.α_αInv _ _ _) (K.αInv_α _ _ _))
        (adjTens (adjTens adj1 adj2) adj3))
      (adjComp (adjTens adj1 (adjTens adj2 adj3))
        (adjIso (K.α A B C) (K.αInv A B C) (K.α_αInv _ _ _) (K.αInv_α _ _ _)))
      (K.α_nat1 L1 L2 L3)
      (by
        have h := congrArg (fun k => K.comp1 (K.αInv A B C) (K.comp1 k (K.αInv A' B' C')))
          (K.α_nat1 R1 R2 R3).symm
        simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
        rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
        exact h.symm) := by
  rw [qs]
  unfold adjComp adjTens adjIso
  dsimp only
  simp only [K.lwhisker_vcomp, K.rwhisker_vcomp, qC, qG,
    K.vcomp_assoc, qB, qA]
  have hnat : K.vcomp (eqToTwo (K.α_nat1 (K.id1 A') (K.id1 B') (K.id1 C')))
      (K.lwhisker (K.α A' B' C') (K.tensTwo (K.tensTwo adj1.counit adj2.counit) adj3.counit)) =
    K.vcomp (K.rwhisker (K.tensTwo adj1.counit (K.tensTwo adj2.counit adj3.counit)) (K.α A' B' C'))
      (eqToTwo (K.α_nat1 (K.comp1 L1 R1) (K.comp1 L2 R2) (K.comp1 L3 R3))) :=
    K.α_nat2 adj1.counit adj2.counit adj3.counit
  have hnatR := congrArg (fun t => K.rwhisker t (K.αInv A' B' C')) hnat
  simp only [K.rwhisker_vcomp, qG] at hnatR
  have hwa : K.rwhisker (K.lwhisker (K.α A' B' C')
        (K.tensTwo (K.tensTwo adj1.counit adj2.counit) adj3.counit)) (K.αInv A' B' C') =
      K.vcomp (eqToTwo (K.comp1_assoc (K.α A' B' C') _ (K.αInv A' B' C')).symm)
        (K.vcomp (K.lwhisker (K.α A' B' C')
            (K.rwhisker (K.tensTwo (K.tensTwo adj1.counit adj2.counit) adj3.counit) (K.αInv A' B' C')))
          (eqToTwo (K.comp1_assoc (K.α A' B' C') _ (K.αInv A' B' C')))) :=
    (qF (K.comp1_assoc (K.α A' B' C') _ _) _ _).mp
      (qV (K.α A' B' C') (K.tensTwo (K.tensTwo adj1.counit adj2.counit) adj3.counit) (K.αInv A' B' C'))
  have hrc : K.rwhisker (K.rwhisker (K.tensTwo adj1.counit (K.tensTwo adj2.counit adj3.counit)) (K.α A' B' C'))
        (K.αInv A' B' C') =
      K.vcomp (eqToTwo (K.comp1_assoc _ (K.α A' B' C') (K.αInv A' B' C')).symm)
        (K.vcomp (K.rwhisker (K.tensTwo adj1.counit (K.tensTwo adj2.counit adj3.counit))
            (K.comp1 (K.α A' B' C') (K.αInv A' B' C')))
          (eqToTwo (K.comp1_assoc _ (K.α A' B' C') (K.αInv A' B' C')))) :=
    (qF (K.comp1_assoc _ (K.α A' B' C') (K.αInv A' B' C')) _ _).mp
      (qe (K.tensTwo adj1.counit (K.tensTwo adj2.counit adj3.counit)) (K.α A' B' C') (K.αInv A' B' C'))
  rw [hwa, hrc, rwhisker_eq_id1 _ (K.α_αInv A' B' C')] at hnatR
  simp only [K.vcomp_assoc, qB, qA] at hnatR
  have htop : K.comp1 (K.comp1 (K.tensHom (K.id1 A') (K.tensHom (K.id1 B') (K.id1 C')))
        (K.α A' B' C')) (K.αInv A' B' C') =
      K.id1 (K.tensObj A' (K.tensObj B' C')) := by
    rw [K.comp1_assoc, K.α_αInv, K.comp1_id1, K.tensHom_id1, K.tensHom_id1]
  have hbot : K.comp1 (K.comp1 (K.α A' B' C') (K.tensHom (K.tensHom L1 L2) L3))
        (K.comp1 (K.αInv A B C) (K.tensHom R1 (K.tensHom R2 R3))) =
      K.comp1 (K.comp1 (K.α A' B' C')
        (K.tensHom (K.tensHom (K.comp1 L1 R1) (K.comp1 L2 R2)) (K.comp1 L3 R3)))
        (K.αInv A' B' C') := by
    rw [K.α_nat1, K.comp1_assoc, ← K.comp1_assoc (K.α A B C), K.α_αInv, K.id1_comp1,
      K.tensHom_comp1, K.tensHom_comp1, K.α_nat1, K.comp1_assoc, K.α_αInv, K.comp1_id1]
  have hextract := congrArg (fun t => K.vcomp (eqToTwo htop) (K.vcomp t (eqToTwo hbot))) hnatR
  simp only [K.vcomp_assoc, qB, qA] at hextract
  have hl_tens : K.tensTwo
      (K.vcomp (eqToTwo (K.tensHom_id1 A' B'))
        (K.vcomp (K.tensTwo adj1.counit adj2.counit) (eqToTwo (K.tensHom_comp1 L1 R1 L2 R2))))
      adj3.counit =
      K.vcomp (eqToTwo (congrArg (fun k => K.tensHom k (K.id1 C')) (K.tensHom_id1 A' B')))
        (K.vcomp (K.tensTwo (K.tensTwo adj1.counit adj2.counit) adj3.counit)
          (eqToTwo (congrArg (fun k => K.tensHom k (K.comp1 L3 R3)) (K.tensHom_comp1 L1 R1 L2 R2)))) := by
    rw [← qP (K.tensHom_id1 A' B') rfl, ← qP (K.tensHom_comp1 L1 R1 L2 R2) rfl,
      ← K.tensTwo_vcomp, ← K.tensTwo_vcomp]; simp only [qd, K.id2_vcomp, K.vcomp_id2]
  have hr_tens : K.tensTwo adj1.counit
      (K.vcomp (eqToTwo (K.tensHom_id1 B' C'))
        (K.vcomp (K.tensTwo adj2.counit adj3.counit) (eqToTwo (K.tensHom_comp1 L2 R2 L3 R3)))) =
      K.vcomp (eqToTwo (congrArg (K.tensHom (K.id1 A')) (K.tensHom_id1 B' C')))
        (K.vcomp (K.tensTwo adj1.counit (K.tensTwo adj2.counit adj3.counit))
          (eqToTwo (congrArg (K.tensHom (K.comp1 L1 R1)) (K.tensHom_comp1 L2 R2 L3 R3)))) := by
    rw [← qP rfl (K.tensHom_id1 B' C'), ← qP rfl (K.tensHom_comp1 L2 R2 L3 R3),
      ← K.tensTwo_vcomp, ← K.tensTwo_vcomp]; simp only [qd, K.id2_vcomp, K.vcomp_id2]
  rw [hl_tens, hr_tens]
  simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
    K.vcomp_assoc, qB, qA]
  exact hextract

private theorem adjCompat_αInv_nat {K : MonoidalTwoCat} {A B C A' B' C' : K.Obj}
    {L1 : K.Hom A A'} {R1 : K.Hom A' A}
    {L2 : K.Hom B B'} {R2 : K.Hom B' B}
    {L3 : K.Hom C C'} {R3 : K.Hom C' C}
    (adj1 : Adjunction K L1 R1) (adj2 : Adjunction K L2 R2) (adj3 : Adjunction K L3 R3) :
    qY
      (adjComp (adjIso (K.αInv A' B' C') (K.α A' B' C') (K.αInv_α _ _ _) (K.α_αInv _ _ _))
        (adjTens adj1 (adjTens adj2 adj3)))
      (adjComp (adjTens (adjTens adj1 adj2) adj3)
        (adjIso (K.αInv A B C) (K.α A B C) (K.αInv_α _ _ _) (K.α_αInv _ _ _)))
      (by
        have h := congrArg (fun k => K.comp1 (K.αInv A' B' C') (K.comp1 k (K.αInv A B C)))
          (K.α_nat1 L1 L2 L3)
        simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
        rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
        exact h.symm)
      (K.α_nat1 R1 R2 R3).symm := by
  let aL := adjIso (K.αInv A' B' C') (K.α A' B' C') (K.αInv_α _ _ _) (K.α_αInv _ _ _)
  let aR := adjIso (K.αInv A B C) (K.α A B C) (K.αInv_α _ _ _) (K.α_αInv _ _ _)
  let bL := adjIso (K.α A' B' C') (K.αInv A' B' C') (K.α_αInv _ _ _) (K.αInv_α _ _ _)
  let bR := adjIso (K.α A B C) (K.αInv A B C) (K.α_αInv _ _ _) (K.αInv_α _ _ _)
  let t1 := adjTens adj1 (adjTens adj2 adj3)
  let t2 := adjTens (adjTens adj1 adj2) adj3
  -- Sandwich adjCompat_α_nat with aL on left and aR on right
  have hmid := qN (adjCompat_α_nat adj1 adj2 adj3)
  have h1 : qY (adjComp aL t1) (adjComp (adjComp aL t1) (adjComp bR aR)) _ _ :=
    qN (qE
      (qO (qJ (adjComp aL t1))
        (qE (qu _ _ _ _)
          (zS _ _ _ _ (K.α_αInv A B C) (K.α_αInv A B C))))
      (zO (adjComp aL t1)))
  have h2 : qY (adjComp (adjComp aL t1) (adjComp bR aR))
      (adjComp (adjComp aL (adjComp t1 bR)) aR) _ _ :=
    qE (qN (qK (adjComp aL t1) bR aR))
      (qO (qK aL t1 bR) (qJ aR))
  have h3 : qY (adjComp (adjComp aL (adjComp t1 bR)) aR)
      (adjComp (adjComp aL (adjComp bL t2)) aR) _ _ :=
    qO (qO (qJ aL) hmid) (qJ aR)
  have h4 : qY (adjComp (adjComp aL (adjComp bL t2)) aR)
      (adjComp t2 aR) _ _ :=
    qO
      (qE (qN (qK aL bL t2))
        (qE
          (qO
            (qE (qu _ _ _ _)
              (zS _ _ _ _ (K.αInv_α A' B' C') (K.αInv_α A' B' C')))
            (qJ t2))
          (qi t2)))
      (qJ aR)
  exact qE h1 (qE h2 (qE h3 h4))

/-! ### Section 3: Doctrinal Adjunction — Turning a Coalgebra into an Algebra -/

private def qH {K : MonoidalTwoCat} {A B : K.Obj} {f g h : K.Hom A B}
    (e2 : TwoIso K g h) (e1 : TwoIso K f g) : TwoIso K f h where
  hom := K.vcomp e2.hom e1.hom
  inv := K.vcomp e1.inv e2.inv
  hom_inv := by
    rw [K.vcomp_assoc, ← K.vcomp_assoc e1.hom, e1.hom_inv, K.id2_vcomp, e2.hom_inv]
  inv_hom := by
    rw [K.vcomp_assoc, ← K.vcomp_assoc e2.inv, e2.inv_hom, K.id2_vcomp, e1.inv_hom]

private def qr {K : MonoidalTwoCat} {A B : K.Obj} (f : K.Hom A B) :
    TwoIso K f f where
  hom := K.id2 f
  inv := K.id2 f
  hom_inv := K.id2_vcomp (K.id2 f)
  inv_hom := K.id2_vcomp (K.id2 f)

private def qR {K : MonoidalTwoCat} {C : K.Obj} (coalg : PseudoCoalgebra K C) :
    TwoIso K
      (K.comp1 (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ)) coalg.Δ)
      (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ) :=
  qH
    (qI (by rw [← K.comp1_assoc, K.αInv_α, K.id1_comp1]))
    (qH
      (qX (K.αInv C C C) ⟨coalg.coassoc.inv, coalg.coassoc.hom, coalg.coassoc.inv_hom, coalg.coassoc.hom_inv⟩)
      (qI (K.comp1_assoc (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)))

private def zE {K : MonoidalTwoCat} {C : K.Obj} (coalg : PseudoCoalgebra K C) :
    TwoIso K (K.luInv C) (K.comp1 (K.tensHom coalg.ε (K.id1 C)) coalg.Δ) :=
  qH
    (qI (by rw [← K.comp1_assoc, K.luInv_lu, K.id1_comp1]))
    (qH
      (qX (K.luInv C) ⟨coalg.counitL.inv, coalg.counitL.hom, coalg.counitL.inv_hom, coalg.counitL.hom_inv⟩)
      (qI (K.comp1_id1 (K.luInv C)).symm))

private def zD {K : MonoidalTwoCat} {C : K.Obj} (coalg : PseudoCoalgebra K C) :
    TwoIso K (K.ρInv C) (K.comp1 (K.tensHom (K.id1 C) coalg.ε) coalg.Δ) :=
  qH
    (qI (by rw [← K.comp1_assoc, K.ρInv_ρ, K.id1_comp1]))
    (qH
      (qX (K.ρInv C) ⟨coalg.counitR.inv, coalg.counitR.hom, coalg.counitR.inv_hom, coalg.counitR.hom_inv⟩)
      (qI (K.comp1_id1 (K.ρInv C)).symm))

private def qq {K : MonoidalTwoCat} {C : K.Obj} (coalg : PseudoCoalgebra K C)
    {m : K.Hom (K.tensObj C C) C} (adjΔ : Adjunction K coalg.Δ m) :
    TwoIso K
      (K.comp1 m (K.tensHom m (K.id1 C)))
      (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C))) :=
  mateIso
    (adjComp (adjComp (adjIso (K.αInv C C C) (K.α C C C) (K.αInv_α _ _ _) (K.α_αInv _ _ _))
      (adjTens (adjId K C) adjΔ)) adjΔ)
    (adjComp (adjTens adjΔ (adjId K C)) adjΔ)
    (qR coalg)

private def zf {K : MonoidalTwoCat} {C : K.Obj} (coalg : PseudoCoalgebra K C)
    {m : K.Hom (K.tensObj C C) C} {u : K.Hom K.tensUnit C}
    (adjΔ : Adjunction K coalg.Δ m) (adjε : Adjunction K coalg.ε u) :
    TwoIso K (K.comp1 m (K.tensHom u (K.id1 C))) (K.lu C) :=
  mateIso
    (adjIso (K.luInv C) (K.lu C) (K.luInv_lu C) (K.lu_luInv C))
    (adjComp (adjTens adjε (adjId K C)) adjΔ)
    (zE coalg)

private def ze {K : MonoidalTwoCat} {C : K.Obj} (coalg : PseudoCoalgebra K C)
    {m : K.Hom (K.tensObj C C) C} {u : K.Hom K.tensUnit C}
    (adjΔ : Adjunction K coalg.Δ m) (adjε : Adjunction K coalg.ε u) :
    TwoIso K (K.comp1 m (K.tensHom (K.id1 C) u)) (K.ρ C) :=
  mateIso
    (adjIso (K.ρInv C) (K.ρ C) (K.ρInv_ρ C) (K.ρ_ρInv C))
    (adjComp (adjTens (adjId K C) adjε) adjΔ)
    (zD coalg)

private theorem algC_triangle {K : MonoidalTwoCat} {C : K.Obj} (coalg : PseudoCoalgebra K C)
    {m : K.Hom (K.tensObj C C) C} {u : K.Hom K.tensUnit C}
    (adjΔ : Adjunction K coalg.Δ m) (adjε : Adjunction K coalg.ε u) :
    K.vcomp
      (eqToTwo (by rw [K.triangle1 C C]))
      (K.vcomp
        (K.lwhisker m (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) (zf coalg adjΔ adjε).hom) (K.α C K.tensUnit C)))
        (K.vcomp
          (eqToTwo (by
            rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m)]
            rw [K.α_nat1 (K.id1 C) u (K.id1 C)]
            rw [← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom u (K.id1 C)))]
            rw [K.tensHom_comp1, K.id1_comp1]))
          (K.rwhisker (qq coalg adjΔ).hom (K.tensHom (K.tensHom (K.id1 C) u) (K.id1 C))))) =
    K.vcomp
      (K.lwhisker m (K.tensTwo (ze coalg adjΔ adjε).hom (K.id2 (K.id1 C))))
      (eqToTwo (by rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1])) := by
  let aId := adjId K C
  let aαInv := adjIso (K.αInv C C C) (K.α C C C) (K.αInv_α _ _ _) (K.α_αInv _ _ _)
  let aαUInv := adjIso (K.αInv C K.tensUnit C) (K.α C K.tensUnit C) (K.αInv_α _ _ _) (K.α_αInv _ _ _)
  let aLuInv := adjIso (K.luInv C) (K.lu C) (K.luInv_lu C) (K.lu_luInv C)
  let aρInv := adjIso (K.ρInv C) (K.ρ C) (K.ρInv_ρ C) (K.ρ_ρInv C)
  let aL_assoc := adjComp (adjTens adjΔ aId) adjΔ
  let aR_assoc := adjComp (adjComp aαInv (adjTens aId adjΔ)) adjΔ
  let aL_uL := adjComp (adjTens adjε aId) adjΔ
  let aL_uR := adjComp (adjTens aId adjε) adjΔ
  let aIns := adjTens (adjTens aId adjε) aId
  -- Build TwoIsos for LHS and RHS and pass to inverses
  let lhsIso :=
    qH (qI (by rw [K.triangle1 C C]))
      (qH
        (qX m (qU (qj (qr (K.id1 C)) (zf coalg adjΔ adjε)) (K.α C K.tensUnit C)))
        (qH
          (qI (by
            rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m)]
            rw [K.α_nat1 (K.id1 C) u (K.id1 C)]
            rw [← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom u (K.id1 C)))]
            rw [K.tensHom_comp1, K.id1_comp1]))
          (qU (qq coalg adjΔ) (K.tensHom (K.tensHom (K.id1 C) u) (K.id1 C)))))
  let rhsIso :=
    qH
      (qX m (qj (ze coalg adjΔ adjε) (qr (K.id1 C))))
      (qI (show K.comp1 (K.comp1 m (K.tensHom m (K.id1 C))) (K.tensHom (K.tensHom (K.id1 C) u) (K.id1 C)) =
          K.comp1 m (K.tensHom (K.comp1 m (K.tensHom (K.id1 C) u)) (K.id1 C)) by
        rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]))
  apply zP lhsIso rhsIso
  dsimp only [lhsIso, rhsIso, qH, qI, qX, qU,
    qj, qr, qq, zf, ze, mateIso]
  -- Adjunctions at the 6 vertices of the triangle diagram
  let adjT0 := adjComp aIns aL_assoc
  let adjT1 := adjComp aIns aR_assoc
  let adjT2 := adjComp (adjComp aαUInv (adjTens aId aL_uL)) adjΔ
  let adjT3 := adjComp (adjComp aαUInv (adjTens aId aLuInv)) adjΔ
  let adjT4 := adjComp (adjTens aρInv aId) adjΔ
  let adjT5 := adjComp (adjTens aL_uR aId) adjΔ
  have hρ_eq : K.tensHom (K.ρInv C) (K.id1 C) =
      K.comp1 (K.αInv C K.tensUnit C) (K.tensHom (K.id1 C) (K.luInv C)) := by
    have h1 := congrArg (fun k =>
      K.comp1 (K.αInv C K.tensUnit C)
        (K.comp1 (K.tensHom (K.id1 C) (K.luInv C))
          (K.comp1 k (K.tensHom (K.ρInv C) (K.id1 C))))) (K.triangle1 C C)
    rw [K.tensHom_comp1, K.ρ_ρInv, K.id1_comp1, K.tensHom_id1, K.comp1_id1] at h1
    rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.luInv C)),
      ← K.comp1_assoc (K.tensHom (K.id1 C) (K.luInv C)),
      K.tensHom_comp1, K.id1_comp1, K.luInv_lu, K.tensHom_id1, K.id1_comp1,
      ← K.comp1_assoc (K.αInv C K.tensUnit C), K.αInv_α, K.id1_comp1] at h1
    exact h1
  -- AdjCompat for the three eqToTwo transitions
  have hc12 := qE
    (qN (qK aIns (adjComp aαInv (adjTens aId adjΔ)) adjΔ))
    (qO
      (qE (qN (qK aIns aαInv (adjTens aId adjΔ)))
        (qE
          (qO (qN (adjCompat_αInv_nat aId adjε aId)) (qJ (adjTens aId adjΔ)))
          (qE (qK aαUInv (adjTens aId (adjTens adjε aId)) (adjTens aId adjΔ))
            (qO (qJ aαUInv)
              (qE (qg aId aId (adjTens adjε aId) adjΔ)
                (qm (qi aId) (qJ aL_uL)))))))
      (qJ adjΔ))
  have hc34 := qO
    (qE
      (qO (qJ aαUInv)
        (zI (K.id1_comp1 (K.id1 C)) (K.id1_comp1 (K.id1 C)) (K.luInv_lu C) (K.lu_luInv C)))
      (qE (qu _ _ (K.αInv_α C K.tensUnit C) (K.α_αInv C K.tensUnit C))
        (qE (zS _ _ _ _ hρ_eq.symm (K.triangle1 C C))
          (qN (zI (K.ρInv_ρ C) (K.ρ_ρInv C) (K.id1_comp1 (K.id1 C)) (K.id1_comp1 (K.id1 C)))))))
    (qJ adjΔ)
  have hc05 := qE
    (qN (qK aIns (adjTens adjΔ aId) adjΔ))
    (qO
      (qE (qg (adjTens aId adjε) adjΔ aId aId)
        (qm (qJ aL_uR) (qi aId)))
      (qJ adjΔ))
  -- Rewrite each factor of LHS and RHS into `mate` explicitly (fast, zero unification search)
  have hf1 : K.rwhisker (mate aL_assoc aR_assoc (qR coalg).inv)
        (K.tensHom (K.tensHom (K.id1 C) u) (K.id1 C)) =
      mate adjT0 adjT1 (K.lwhisker (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C)) (qR coalg).inv) :=
    (zA aIns aL_assoc aR_assoc (qR coalg).inv).symm
  have hf2 : K.lwhisker m
        (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) (mate aL_uL aLuInv (zE coalg).inv))
          (K.α C K.tensUnit C)) =
      mate adjT2 adjT3
        (K.rwhisker (K.lwhisker (K.αInv C K.tensUnit C)
          (K.tensTwo (K.id2 (K.id1 C)) (zE coalg).inv)) coalg.Δ) := by
    rw [← mate_id aId, ← zd aId aId aL_uL aLuInv (K.id2 (K.id1 C)) (zE coalg).inv,
      ← zA aαUInv (adjTens aId aL_uL) (adjTens aId aLuInv),
      ← zM (adjComp aαUInv (adjTens aId aL_uL)) (adjComp aαUInv (adjTens aId aLuInv)) adjΔ,
      mate_id]
  have hf3 : K.lwhisker m
        (K.tensTwo (mate aL_uR aρInv (zD coalg).inv) (K.id2 (K.id1 C))) =
      mate adjT5 adjT4
        (K.rwhisker (K.tensTwo (zD coalg).inv (K.id2 (K.id1 C))) coalg.Δ) := by
    rw [← mate_id aId, ← zd aL_uR aρInv aId aId (zD coalg).inv (K.id2 (K.id1 C)),
      ← zM (adjTens aL_uR aId) (adjTens aρInv aId) adjΔ,
      mate_id]
  change K.vcomp (K.vcomp (K.vcomp (K.rwhisker (mate aL_assoc aR_assoc (qR coalg).inv) _) (eqToTwo _))
      (K.lwhisker m (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) (mate aL_uL aLuInv (zE coalg).inv)) _)))
      (eqToTwo _) =
    K.vcomp (eqToTwo _) (K.lwhisker m (K.tensTwo (mate aL_uR aρInv (zD coalg).inv) _))
  rw [hf1, hf2, hf3]
  have he1 : eqToTwo (show K.comp1 (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
        (K.tensHom (K.tensHom (K.id1 C) u) (K.id1 C)) =
        K.comp1 m (K.comp1 (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom u (K.id1 C)))) (K.α C K.tensUnit C)) by
          rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m), K.α_nat1 (K.id1 C) u (K.id1 C),
            ← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom u (K.id1 C))),
            K.tensHom_comp1, K.id1_comp1]).symm =
      mate adjT1 adjT2 (eqToTwo _) := hc12.symm
  have he2 : eqToTwo (show K.comp1 m (K.comp1 (K.tensHom (K.id1 C) (K.lu C)) (K.α C K.tensUnit C)) =
        K.comp1 m (K.tensHom (K.ρ C) (K.id1 C)) by rw [K.triangle1 C C]).symm =
      mate adjT3 adjT4 (eqToTwo _) := hc34.symm
  have he3 : eqToTwo (show K.comp1 (K.comp1 m (K.tensHom m (K.id1 C)))
        (K.tensHom (K.tensHom (K.id1 C) u) (K.id1 C)) =
        K.comp1 m (K.tensHom (K.comp1 m (K.tensHom (K.id1 C) u)) (K.id1 C)) by
          rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]).symm =
      mate adjT0 adjT5 (eqToTwo _) := hc05.symm
  rw [he1, he2, he3]
  rw [← qn adjT0 adjT1 adjT2, ← qn adjT0 adjT2 adjT3,
    ← qn adjT0 adjT3 adjT4, ← qn adjT0 adjT5 adjT4]
  apply congrArg (mate adjT0 adjT4)
  -- Now we are purely in coalg: left-whisker coalg.triangle by K.tensHom (K.ρInv C) (K.id1 C)!
  dsimp only [qR, zE, zD,
    qH, qI, qX]
  have htriL := congrArg (K.lwhisker (K.tensHom (K.ρInv C) (K.id1 C))) coalg.triangle
  simp only [K.lwhisker_vcomp, qC] at htriL
  -- Simplify RHS of htriL
  have hrhs_slide : K.lwhisker (K.tensHom (K.ρInv C) (K.id1 C))
      (K.rwhisker (K.tensTwo coalg.counitR.hom (K.id2 (K.id1 C))) coalg.Δ) =
      K.vcomp (eqToTwo (K.comp1_assoc (K.tensHom (K.ρInv C) (K.id1 C)) (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
        (K.vcomp (K.rwhisker (K.lwhisker (K.tensHom (K.ρInv C) (K.id1 C))
            (K.tensTwo coalg.counitR.hom (K.id2 (K.id1 C)))) coalg.Δ)
          (eqToTwo (K.comp1_assoc (K.tensHom (K.ρInv C) (K.id1 C)) _ coalg.Δ).symm)) :=
    ((qM (K.comp1_assoc _ _ _) _ _).mp
      (qV (K.tensHom (K.ρInv C) (K.id1 C))
        (K.tensTwo coalg.counitR.hom (K.id2 (K.id1 C))) coalg.Δ).symm).trans (K.vcomp_assoc _ _ _)
  have hrhs_tens : K.lwhisker (K.tensHom (K.ρInv C) (K.id1 C))
      (K.tensTwo coalg.counitR.hom (K.id2 (K.id1 C))) =
      K.vcomp (eqToTwo (K.tensHom_comp1 (K.ρInv C) (K.id1 C) (K.id1 C) (K.id1 C)).symm)
        (K.vcomp (K.tensTwo (K.lwhisker (K.ρInv C) coalg.counitR.hom) (K.lwhisker (K.id1 C) (K.id2 (K.id1 C))))
          (eqToTwo (K.tensHom_comp1 (K.ρInv C) (K.comp1 (K.ρ C) (K.comp1 (K.tensHom (K.id1 C) coalg.ε) coalg.Δ)) (K.id1 C) (K.id1 C)))) :=
    (qF (K.tensHom_comp1 _ _ _ _) _ _).mp
      (qk (K.ρInv C) coalg.counitR.hom (K.id1 C) (K.id2 (K.id1 C)))
  have hlhs_1 : K.lwhisker (K.tensHom (K.ρInv C) (K.id1 C))
      (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) coalg.counitL.hom) coalg.Δ) =
      K.vcomp (eqToTwo (by
          rw [hρ_eq, K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) (K.luInv C)),
            K.tensHom_comp1, K.id1_comp1]))
        (K.vcomp (K.lwhisker (K.αInv C K.tensUnit C)
          (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) (K.lwhisker (K.luInv C) coalg.counitL.hom)) coalg.Δ))
          (eqToTwo (by
            rw [hρ_eq, K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) (K.luInv C)),
              K.tensHom_comp1, K.id1_comp1]))) := by
    have hch0 : K.lwhisker (K.tensHom (K.ρInv C) (K.id1 C))
        (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) coalg.counitL.hom) coalg.Δ) =
        K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k _) hρ_eq.symm))
          (K.vcomp (K.lwhisker (K.comp1 (K.αInv C K.tensUnit C) (K.tensHom (K.id1 C) (K.luInv C)))
              (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) coalg.counitL.hom) coalg.Δ))
            (eqToTwo (congrArg (fun k => K.comp1 k _) hρ_eq))) := by
      generalize hρ_eq = heq
      revert heq
      generalize K.tensHom (K.ρInv C) (K.id1 C) = k
      rintro rfl
      simp only [qd, K.id2_vcomp, K.vcomp_id2]
    rw [hch0]
    have s1 := (qF (K.comp1_assoc _ _ _) _ _).mp
      (qQ (K.αInv C K.tensUnit C) (K.tensHom (K.id1 C) (K.luInv C))
        (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) coalg.counitL.hom) coalg.Δ))
    have s2 := (qM (K.comp1_assoc _ _ _) _ _).mp
      (qV (K.tensHom (K.id1 C) (K.luInv C))
        (K.tensTwo (K.id2 (K.id1 C)) coalg.counitL.hom) coalg.Δ).symm
    have s3 := (qF (K.tensHom_comp1 _ _ _ _) _ _).mp
      (qk (K.id1 C) (K.id2 (K.id1 C)) (K.luInv C) coalg.counitL.hom)
    rw [s1, s2, s3]
    simp only [K.lwhisker_id2, K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
      K.vcomp_assoc, qB, qA]
    have hch : K.tensTwo (K.id2 (K.comp1 (K.id1 C) (K.id1 C))) (K.lwhisker (K.luInv C) coalg.counitL.hom) =
        K.vcomp (eqToTwo (congrArg (fun k => K.tensHom k (K.comp1 (K.luInv C) (K.id1 C))) (K.id1_comp1 (K.id1 C)).symm))
          (K.vcomp (K.tensTwo (K.id2 (K.id1 C)) (K.lwhisker (K.luInv C) coalg.counitL.hom))
            (eqToTwo (congrArg (fun k => K.tensHom k _) (K.id1_comp1 (K.id1 C))))) := by
      rw [← qP (K.id1_comp1 (K.id1 C)).symm rfl,
        ← qP (K.id1_comp1 (K.id1 C)) rfl,
        ← K.tensTwo_vcomp, ← K.tensTwo_vcomp]
      simp only [qd, K.id2_vcomp, K.vcomp_id2, qB]
    rw [hch]
    simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
      K.vcomp_assoc, qB, qA]
  have hcomp : K.comp1 (K.comp1 (K.tensHom (K.ρInv C) (K.id1 C)) (K.tensHom (K.id1 C) (K.lu C)))
      (K.tensHom (K.id1 C) (K.tensHom coalg.ε (K.id1 C))) =
      K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C)) (K.αInv C C C) := by
    rw [hρ_eq, K.comp1_assoc (K.αInv C K.tensUnit C), K.tensHom_comp1, K.id1_comp1, K.luInv_lu, K.tensHom_id1, K.comp1_id1]
    have h := congrArg (fun k => K.comp1 (K.αInv C K.tensUnit C) (K.comp1 k (K.αInv C C C)))
      (K.α_nat1 (K.id1 C) coalg.ε (K.id1 C))
    simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
    rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
    exact h.symm
  have hlhs_2 : K.lwhisker (K.tensHom (K.ρInv C) (K.id1 C))
      (K.lwhisker (K.tensHom (K.id1 C) (K.lu C))
        (K.lwhisker (K.tensHom (K.id1 C) (K.tensHom coalg.ε (K.id1 C))) coalg.coassoc.hom)) =
      K.vcomp (eqToTwo (show
            K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C))
              (K.comp1 (K.αInv C C C) (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) =
            K.comp1 (K.tensHom (K.ρInv C) (K.id1 C))
              (K.comp1 (K.tensHom (K.id1 C) (K.lu C))
                (K.comp1 (K.tensHom (K.id1 C) (K.tensHom coalg.ε (K.id1 C)))
                  (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ))) by
            rw [← K.comp1_assoc, ← K.comp1_assoc, ← hcomp, K.comp1_assoc, K.comp1_assoc, K.comp1_assoc]))
        (K.vcomp (K.lwhisker (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C))
            (K.lwhisker (K.αInv C C C) coalg.coassoc.hom))
          (eqToTwo (show
            K.comp1 (K.tensHom (K.ρInv C) (K.id1 C))
              (K.comp1 (K.tensHom (K.id1 C) (K.lu C))
                (K.comp1 (K.tensHom (K.id1 C) (K.tensHom coalg.ε (K.id1 C)))
                  (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ)))) =
            K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C))
              (K.comp1 (K.αInv C C C)
                (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ))) by
            rw [← K.comp1_assoc, ← K.comp1_assoc, hcomp, K.comp1_assoc]))) := by
    have s1 := (qM (K.comp1_assoc _ _ _) _ _).mp
      (qQ (K.tensHom (K.ρInv C) (K.id1 C)) (K.tensHom (K.id1 C) (K.lu C))
        (K.lwhisker (K.tensHom (K.id1 C) (K.tensHom coalg.ε (K.id1 C))) coalg.coassoc.hom)).symm
    have s2 := (qM (K.comp1_assoc _ _ _) _ _).mp
      (qQ (K.comp1 (K.tensHom (K.ρInv C) (K.id1 C)) (K.tensHom (K.id1 C) (K.lu C)))
        (K.tensHom (K.id1 C) (K.tensHom coalg.ε (K.id1 C))) coalg.coassoc.hom).symm
    have s3 := (qF (K.comp1_assoc _ _ _) _ _).mp
      (qQ (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C)) (K.αInv C C C) coalg.coassoc.hom)
    rw [s1, s2]
    have hch : K.lwhisker (K.comp1 (K.comp1 (K.tensHom (K.ρInv C) (K.id1 C)) (K.tensHom (K.id1 C) (K.lu C)))
        (K.tensHom (K.id1 C) (K.tensHom coalg.ε (K.id1 C)))) coalg.coassoc.hom =
        K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k _) hcomp.symm))
          (K.vcomp (K.lwhisker (K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C)) (K.αInv C C C)) coalg.coassoc.hom)
            (eqToTwo (congrArg (fun k => K.comp1 k _) hcomp))) := by
      generalize hcomp = heq
      revert heq
      generalize K.comp1 (K.comp1 (K.tensHom (K.ρInv C) (K.id1 C)) (K.tensHom (K.id1 C) (K.lu C)))
        (K.tensHom (K.id1 C) (K.tensHom coalg.ε (K.id1 C))) = f
      rintro rfl
      simp only [qd, K.id2_vcomp, K.vcomp_id2]
    rw [hch, s3]
    simp only [K.vcomp_assoc, qB, qA]
  have hrhs_ch : K.tensTwo (K.lwhisker (K.ρInv C) coalg.counitR.hom) (K.id2 (K.comp1 (K.id1 C) (K.id1 C))) =
      K.vcomp (eqToTwo (congrArg (fun k => K.tensHom (K.comp1 (K.ρInv C) (K.id1 C)) k) (K.id1_comp1 (K.id1 C)).symm))
        (K.vcomp (K.tensTwo (K.lwhisker (K.ρInv C) coalg.counitR.hom) (K.id2 (K.id1 C)))
          (eqToTwo (congrArg (fun k => K.tensHom _ k) (K.id1_comp1 (K.id1 C))))) := by
    rw [← qP rfl (K.id1_comp1 (K.id1 C)).symm,
      ← qP rfl (K.id1_comp1 (K.id1 C)),
      ← K.tensTwo_vcomp, ← K.tensTwo_vcomp]
    simp only [qd, K.id2_vcomp, K.vcomp_id2, qB]
  rw [hrhs_slide, hrhs_tens, hlhs_1, hlhs_2] at htriL
  simp only [K.lwhisker_id2] at htriL
  rw [hrhs_ch] at htriL
  simp only [K.rwhisker_vcomp, qG, K.vcomp_assoc, qB,
    qA] at htriL
  have hlu_eq : K.comp1 (K.luInv C) (K.comp1 (K.lu C) (K.comp1 (K.tensHom coalg.ε (K.id1 C)) coalg.Δ)) =
      K.comp1 (K.tensHom coalg.ε (K.id1 C)) coalg.Δ := by
    rw [← K.comp1_assoc, K.luInv_lu, K.id1_comp1]
  have hρ_eq' : K.comp1 (K.ρInv C) (K.comp1 (K.ρ C) (K.comp1 (K.tensHom (K.id1 C) coalg.ε) coalg.Δ)) =
      K.comp1 (K.tensHom (K.id1 C) coalg.ε) coalg.Δ := by
    rw [← K.comp1_assoc, K.ρInv_ρ, K.id1_comp1]
  have hgoal_L1 : K.tensTwo (K.id2 (K.id1 C))
      (K.vcomp (eqToTwo (K.comp1_id1 (K.luInv C)))
        (K.vcomp (K.lwhisker (K.luInv C) coalg.counitL.hom) (eqToTwo hlu_eq.symm))) =
      K.vcomp (eqToTwo (congrArg (K.tensHom (K.id1 C)) (K.comp1_id1 (K.luInv C))))
        (K.vcomp (K.tensTwo (K.id2 (K.id1 C)) (K.lwhisker (K.luInv C) coalg.counitL.hom))
          (eqToTwo (congrArg (K.tensHom (K.id1 C)) hlu_eq.symm))) := by
    rw [← qP rfl (K.comp1_id1 (K.luInv C)),
      ← qP rfl hlu_eq.symm,
      ← K.tensTwo_vcomp, ← K.tensTwo_vcomp, qd, K.id2_vcomp, K.vcomp_id2]
  have hgoal_R1 : K.tensTwo
      (K.vcomp (eqToTwo (K.comp1_id1 (K.ρInv C)))
        (K.vcomp (K.lwhisker (K.ρInv C) coalg.counitR.hom) (eqToTwo hρ_eq'.symm)))
      (K.id2 (K.id1 C)) =
      K.vcomp (eqToTwo (congrArg (fun k => K.tensHom k (K.id1 C)) (K.comp1_id1 (K.ρInv C))))
        (K.vcomp (K.tensTwo (K.lwhisker (K.ρInv C) coalg.counitR.hom) (K.id2 (K.id1 C)))
          (eqToTwo (congrArg (fun k => K.tensHom k (K.id1 C)) hρ_eq'.symm))) := by
    rw [← qP (K.comp1_id1 (K.ρInv C)) rfl,
      ← qP hρ_eq'.symm rfl,
      ← K.tensTwo_vcomp, ← K.tensTwo_vcomp, qd, K.id2_vcomp, K.vcomp_id2]
  have htriL' := congrArg (fun t =>
    K.vcomp (eqToTwo (show
        K.comp1 (K.tensHom (K.ρInv C) (K.id1 C)) (K.comp1 (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ) =
        K.comp1 (K.tensHom (K.ρInv C) (K.id1 C)) coalg.Δ by
        rw [K.tensHom_id1, K.id1_comp1]))
      (K.vcomp t (eqToTwo (show
        K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C))
          (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ) =
        K.comp1 (K.tensHom (K.ρInv C) (K.id1 C))
          (K.comp1 (K.tensHom (K.ρ C) (K.id1 C))
            (K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.ε) (K.id1 C))
              (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ))) by
        rw [← K.comp1_assoc (K.tensHom (K.ρInv C) (K.id1 C)),
          K.tensHom_comp1, K.ρInv_ρ, K.id1_comp1, K.tensHom_id1, K.id1_comp1])))) htriL
  simp only [K.vcomp_assoc, qB, qA] at htriL'
  simp only [K.vcomp_assoc]
  rw [hgoal_L1, hgoal_R1]
  simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
    K.vcomp_assoc, qB, qA]
  have hrew1 : K.rwhisker (K.lwhisker (K.αInv C K.tensUnit C)
      (K.tensTwo (K.id2 (K.id1 C)) (K.lwhisker (K.luInv C) coalg.counitL.hom))) coalg.Δ =
      K.vcomp (eqToTwo (K.comp1_assoc _ _ _).symm)
        (K.vcomp (K.lwhisker (K.αInv C K.tensUnit C)
          (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) (K.lwhisker (K.luInv C) coalg.counitL.hom)) coalg.Δ))
          (eqToTwo (K.comp1_assoc _ _ _))) :=
    (qF (K.comp1_assoc _ _ _) _ _).mp
      (qV (K.αInv C K.tensUnit C)
        (K.tensTwo (K.id2 (K.id1 C)) (K.lwhisker (K.luInv C) coalg.counitL.hom)) coalg.Δ)
  rw [hrew1]
  simp only [K.vcomp_assoc, qA]
  exact htriL'

private lemma qw {K : MonoidalTwoCat} {A B D : K.Obj}
    {h1 h2 : K.Hom B D} (heq : h1 = h2) {f g : K.Hom A B} (α : K.TwoHom f g) :
    K.lwhisker h1 α =
      K.vcomp (eqToTwo (congrArg (fun k => K.comp1 k g) heq.symm))
        (K.vcomp (K.lwhisker h2 α)
          (eqToTwo (congrArg (fun k => K.comp1 k f) heq))) := by
  subst heq
  simp only [qd, K.id2_vcomp, K.vcomp_id2]

private lemma qT {K : MonoidalTwoCat} {A B C D : K.Obj}
    (h : K.Hom C D) (g : K.Hom B C) {f1 f2 : K.Hom A B} (α : K.TwoHom f1 f2) :
    K.lwhisker (K.comp1 h g) α =
      K.vcomp (eqToTwo (K.comp1_assoc h g f2).symm)
        (K.vcomp (K.lwhisker h (K.lwhisker g α)) (eqToTwo (K.comp1_assoc h g f1))) :=
  (qF (K.comp1_assoc h g f2) _ _).mp (qQ h g α)

private lemma qh {K : MonoidalTwoCat} {A B C D : K.Obj}
    (h : K.Hom C D) (g : K.Hom B C) {f1 f2 : K.Hom A B} (α : K.TwoHom f1 f2) :
    K.lwhisker h (K.lwhisker g α) =
      K.vcomp (eqToTwo (K.comp1_assoc h g f2))
        (K.vcomp (K.lwhisker (K.comp1 h g) α) (eqToTwo (K.comp1_assoc h g f1).symm)) :=
  ((qM (K.comp1_assoc h g f1) _ _).mp (qQ h g α).symm).trans (K.vcomp_assoc _ _ _)

private lemma qf {K : MonoidalTwoCat} {A B C D : K.Obj}
    (h : K.Hom C D) {g1 g2 : K.Hom B C} (β : K.TwoHom g1 g2) (f : K.Hom A B) :
    K.lwhisker h (K.rwhisker β f) =
      K.vcomp (eqToTwo (K.comp1_assoc h g2 f))
        (K.vcomp (K.rwhisker (K.lwhisker h β) f) (eqToTwo (K.comp1_assoc h g1 f).symm)) :=
  ((qM (K.comp1_assoc h g1 f) _ _).mp (qV h β f).symm).trans (K.vcomp_assoc _ _ _)

private lemma qb {K : MonoidalTwoCat} {A1 A2 B1 B2 C1 C2 : K.Obj}
    (h1 : K.Hom B1 C1) {f1 g1 : K.Hom A1 B1} (α1 : K.TwoHom f1 g1)
    (h2 : K.Hom B2 C2) {f2 g2 : K.Hom A2 B2} (α2 : K.TwoHom f2 g2) :
    K.lwhisker (K.tensHom h1 h2) (K.tensTwo α1 α2) =
      K.vcomp (eqToTwo (K.tensHom_comp1 h1 g1 h2 g2).symm)
        (K.vcomp (K.tensTwo (K.lwhisker h1 α1) (K.lwhisker h2 α2))
          (eqToTwo (K.tensHom_comp1 h1 f1 h2 f2))) :=
  (qF (K.tensHom_comp1 h1 g1 h2 g2) _ _).mp (qk h1 α1 h2 α2)

private lemma qW {K : MonoidalTwoCat} {A1 B1 A2 B2 : K.Obj}
    {f1 g1 : K.Hom A1 B1} (h : f1 = g1) {f2 g2 : K.Hom A2 B2} (β : K.TwoHom f2 g2) :
    K.tensTwo (K.id2 f1) β =
      K.vcomp (eqToTwo (congrArg (fun k => K.tensHom k g2) h.symm))
        (K.vcomp (K.tensTwo (K.id2 g1) β)
          (eqToTwo (congrArg (fun k => K.tensHom k f2) h))) := by
  subst h
  simp only [qd, K.id2_vcomp, K.vcomp_id2]

private lemma qS {K : MonoidalTwoCat} {A1 B1 A2 B2 : K.Obj}
    {f1 g1 : K.Hom A1 B1} (α : K.TwoHom f1 g1) {f2 g2 : K.Hom A2 B2} (h : f2 = g2) :
    K.tensTwo α (K.id2 f2) =
      K.vcomp (eqToTwo (congrArg (fun k => K.tensHom g1 k) h.symm))
        (K.vcomp (K.tensTwo α (K.id2 g2))
          (eqToTwo (congrArg (fun k => K.tensHom f1 k) h))) := by
  subst h
  simp only [qd, K.id2_vcomp, K.vcomp_id2]

private lemma algC_pentagon {K : MonoidalTwoCat} {C : K.Obj}
    (coalg : PseudoCoalgebra K C)
    {m : K.Hom (K.tensObj C C) C}
    (adjΔ : Adjunction K coalg.Δ m) :
    K.vcomp
      (eqToTwo (show
          K.comp1 (K.comp1 m (K.tensHom (K.id1 C) (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))))
            (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
          K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
            (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
              (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) by
          rw [← K.pentagon1 C C C C]
          rw [K.comp1_assoc m, ← K.comp1_assoc (K.tensHom (K.id1 C) m)
          (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]
          rw [K.tensHom_comp1, K.id1_comp1]
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom (K.id1 C) m)))
          (K.tensHom (K.id1 C) (K.α C C C))]
          rw [K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
      (K.vcomp
        (K.rwhisker (K.lwhisker m (K.tensTwo (K.id2 (K.id1 C)) (qq coalg adjΔ).hom))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))))
        (K.vcomp
          (eqToTwo (by
          simp only [K.comp1_assoc]
          congr 1
          rw [← K.comp1_assoc (K.α C C C), K.α_nat1 (K.id1 C) m (K.id1 C),
          K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) m), K.tensHom_comp1, K.id1_comp1]))
          (K.vcomp
            (K.rwhisker (qq coalg adjΔ).hom
              (K.comp1 (K.tensHom (K.tensHom (K.id1 C) m) (K.id1 C))
                (K.tensHom (K.α C C C) (K.id1 C))))
            (K.vcomp
              (eqToTwo (by
          rw [K.comp1_assoc m, ← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1, K.id1_comp1,
          K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
              (K.vcomp
                (K.lwhisker m (K.tensTwo (qq coalg adjΔ).hom (K.id2 (K.id1 C))))
                (eqToTwo (show
          K.comp1 m (K.comp1 (K.tensHom m (K.id1 C)) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C))) =
          K.comp1 m (K.tensHom (K.comp1 m (K.tensHom m (K.id1 C))) (K.id1 C)) by
          rw [K.tensHom_comp1, K.id1_comp1]))))))) =
    K.vcomp
      (eqToTwo (by
          rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m)]
          rw [← K.comp1_assoc (K.α C C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m)]
          rw [K.α_nat1 (K.id1 C) (K.id1 C) m]
          rw [K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]))
      (K.vcomp
        (K.rwhisker (qq coalg adjΔ).hom
          (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)))
        (K.vcomp
          (eqToTwo (by
          simp only [K.comp1_assoc]
          congr 1
          rw [K.α_nat1 m (K.id1 C) (K.id1 C), ← K.comp1_assoc (K.tensHom (K.id1 C) m),
          K.tensHom_comp1, K.id1_comp1, K.tensHom_id1, K.comp1_id1]
          rw [← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1,
          K.comp1_id1, K.id1_comp1]))
          (K.vcomp
            (K.rwhisker (qq coalg adjΔ).hom (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C)))
            (eqToTwo (by
          rw [K.comp1_assoc]))))) := by
  let aId := adjId K C
  let aα := adjIso (K.αInv C C C) (K.α C C C) (K.αInv_α C C C) (K.α_αInv C C C)
  let aαL := adjIso (K.αInv (K.tensObj C C) C C) (K.α (K.tensObj C C) C C)
    (K.αInv_α (K.tensObj C C) C C) (K.α_αInv (K.tensObj C C) C C)
  let aαM := adjIso (K.αInv C (K.tensObj C C) C) (K.α C (K.tensObj C C) C)
    (K.αInv_α C (K.tensObj C C) C) (K.α_αInv C (K.tensObj C C) C)
  let aαR := adjIso (K.αInv C C (K.tensObj C C)) (K.α C C (K.tensObj C C))
    (K.αInv_α C C (K.tensObj C C)) (K.α_αInv C C (K.tensObj C C))
  let aL := adjComp (adjTens adjΔ aId) adjΔ
  let aR := adjComp (adjComp aα (adjTens aId adjΔ)) adjΔ
  let aMid := adjComp (adjTens aα aId) (adjTens (adjTens aId adjΔ) aId)
  let aBot := adjComp (adjTens aα aId) aαM
  let aR1 := adjTens (adjTens adjΔ aId) aId
  let aR2 := adjComp aαL (adjTens (adjTens aId aId) adjΔ)
  let lhsIso :=
    qH (qI (show
        K.comp1 (K.comp1 m (K.tensHom (K.id1 C) (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
        K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
          (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
            (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) by
        rw [← K.pentagon1 C C C C, K.comp1_assoc m,
          ← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m)),
          K.tensHom_comp1, K.id1_comp1,
          ← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom (K.id1 C) m))) (K.tensHom (K.id1 C) (K.α C C C)),
          K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
      (qH
        (qU (qX m (qj (qr (K.id1 C)) (qq coalg adjΔ)))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))))
        (qH (qI (by
            simp only [K.comp1_assoc]
            congr 1
            rw [← K.comp1_assoc (K.α C C C), K.α_nat1 (K.id1 C) m (K.id1 C),
              K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) m), K.tensHom_comp1, K.id1_comp1]))
          (qH
            (qU (qq coalg adjΔ)
              (K.comp1 (K.tensHom (K.tensHom (K.id1 C) m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))))
            (qH (qI (by
                rw [K.comp1_assoc m, ← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1, K.id1_comp1,
                  K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
              (qH
                (qX m (qj (qq coalg adjΔ) (qr (K.id1 C))))
                (qI (show
                  K.comp1 m (K.comp1 (K.tensHom m (K.id1 C)) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C))) =
                  K.comp1 m (K.tensHom (K.comp1 m (K.tensHom m (K.id1 C))) (K.id1 C)) by
                  rw [K.tensHom_comp1, K.id1_comp1])))))))
  let rhsIso :=
    qH (qI (by
        rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m),
          ← K.comp1_assoc (K.α C C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m),
          K.α_nat1 (K.id1 C) (K.id1 C) m, K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]))
      (qH
        (qU (qq coalg adjΔ)
          (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)))
        (qH (qI (by
            simp only [K.comp1_assoc]
            congr 1
            rw [K.α_nat1 m (K.id1 C) (K.id1 C), ← K.comp1_assoc (K.tensHom (K.id1 C) m),
              K.tensHom_comp1, K.id1_comp1, K.tensHom_id1, K.comp1_id1,
              ← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1, K.comp1_id1, K.id1_comp1]))
          (qH
            (qU (qq coalg adjΔ) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C)))
            (qI (by rw [K.comp1_assoc])))))
  apply zP lhsIso rhsIso
  dsimp only [lhsIso, rhsIso, qH, qI, qX, qU,
    qj, qr, qq, mateIso]
  let adjP0 := adjComp (adjTens aL aId) adjΔ
  let adjP1 := adjComp (adjTens aR aId) adjΔ
  let adjP2 := adjComp aMid aL
  let adjP3 := adjComp aMid aR
  let adjP4 := adjComp aBot (adjComp (adjTens aId aL) adjΔ)
  let adjP5 := adjComp aBot (adjComp (adjTens aId aR) adjΔ)
  let adjQ0 := adjComp aR1 aL
  let adjQ1 := adjComp aR1 aR
  let adjQ2 := adjComp aR2 aL
  let adjQ3 := adjComp aR2 aR
  have hpentInv : K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)) =
      K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
        (K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.αInv C C C))) := by
    have h := congrArg (fun k =>
      K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
        (K.comp1 (K.αInv C (K.tensObj C C) C)
          (K.comp1 (K.tensHom (K.id1 C) (K.αInv C C C))
            (K.comp1 k (K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)))))))
      (K.pentagon1 C C C C)
    have hl : K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
        (K.comp1 (K.αInv C (K.tensObj C C) C)
          (K.comp1 (K.tensHom (K.id1 C) (K.αInv C C C))
            (K.comp1 (K.comp1 (K.tensHom (K.id1 C) (K.α C C C))
                (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))))
              (K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)))))) =
        K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)) := by
      simp only [← K.comp1_assoc]
      rw [K.comp1_assoc (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C)),
        K.tensHom_comp1, K.id1_comp1, K.αInv_α, K.tensHom_id1, K.comp1_id1,
        K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)), K.αInv_α, K.comp1_id1,
        K.tensHom_comp1, K.αInv_α, K.id1_comp1, K.tensHom_id1, K.id1_comp1]
    have hr : K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
        (K.comp1 (K.αInv C (K.tensObj C C) C)
          (K.comp1 (K.tensHom (K.id1 C) (K.αInv C C C))
            (K.comp1 (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C))
              (K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)))))) =
        K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
          (K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.αInv C C C))) := by
      rw [K.comp1_assoc (K.α C C (K.tensObj C C)), ← K.comp1_assoc (K.α (K.tensObj C C) C C),
        K.α_αInv, K.id1_comp1, K.α_αInv, K.comp1_id1]
    rw [hl, hr] at h
    exact h
  -- Left-adjoint 1-morphism equalities for AdjCompat bridges
  have hL_Q0_P0 : K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C)) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ) =
      K.comp1 (K.tensHom (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ) (K.id1 C)) coalg.Δ := by
    rw [← K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]
  have hL_P1_P2 : K.comp1 (K.tensHom (K.comp1 (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ)) coalg.Δ) (K.id1 C)) coalg.Δ =
      K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)))
        (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ) := by
    rw [← K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.tensHom_comp1, K.id1_comp1]
  have hL_P3_P4 : K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)))
        (K.comp1 (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ)) coalg.Δ) =
      K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
        (K.comp1 (K.tensHom (K.id1 C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ)) coalg.Δ) := by
    simp only [← K.comp1_assoc]
    congr 1
    rw [K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)),
      K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C))]
    have hnat : K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)) (K.αInv C C C) =
        K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))) := by
      have h := congrArg (fun k => K.comp1 (K.αInv C (K.tensObj C C) C) (K.comp1 k (K.αInv C C C)))
        (K.α_nat1 (K.id1 C) coalg.Δ (K.id1 C))
      simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
      rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
      exact h
    rw [hnat, K.comp1_assoc (K.αInv C (K.tensObj C C) C), K.tensHom_comp1, K.id1_comp1,
      ← K.comp1_assoc]
  have hL_Q1_Q2 : K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C))
        (K.comp1 (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ)) coalg.Δ) =
      K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
        (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ) := by
    have hnat : K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C)) (K.αInv C C C) =
        K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom coalg.Δ (K.tensHom (K.id1 C) (K.id1 C))) := by
      have h := congrArg (fun k => K.comp1 (K.αInv (K.tensObj C C) C C) (K.comp1 k (K.αInv C C C)))
        (K.α_nat1 coalg.Δ (K.id1 C) (K.id1 C))
      simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
      rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
      exact h
    rw [← K.comp1_assoc, ← K.comp1_assoc, hnat, K.comp1_assoc, K.comp1_assoc,
      K.comp1_assoc (K.αInv (K.tensObj C C) C C)]
    congr 1
    rw [← K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ),
      K.tensHom_comp1, K.tensHom_comp1, K.tensHom_id1, K.comp1_id1, K.id1_comp1]
  have hL_P5_Q3 : K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
        (K.comp1 (K.tensHom (K.id1 C) (K.comp1 (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ)) coalg.Δ)) coalg.Δ) =
      K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
        (K.comp1 (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ)) coalg.Δ) := by
    have hnat : K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ) (K.αInv C C C) =
        K.comp1 (K.αInv C C (K.tensObj C C)) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ)) := by
      have h := congrArg (fun k => K.comp1 (K.αInv C C (K.tensObj C C)) (K.comp1 k (K.αInv C C C)))
        (K.α_nat1 (K.id1 C) (K.id1 C) coalg.Δ)
      simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
      rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
      exact h
    simp only [K.comp1_assoc]
    rw [← K.comp1_assoc (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ), hnat,
      K.comp1_assoc (K.αInv C C (K.tensObj C C)),
      ← K.comp1_assoc (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)), hpentInv]
    simp only [K.comp1_assoc]
    congr 2
    rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.αInv C C C)), K.tensHom_comp1, K.id1_comp1,
      ← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ))),
      K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]
  -- AdjCompat bridges
  have hc_Q0_P0 : qY adjQ0 adjP0 (by rw [← K.comp1_assoc, K.tensHom_comp1, K.id1_comp1])
      (by rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]) :=
    qE
      (qN (qK aR1 (adjTens adjΔ aId) adjΔ))
      (qO
        (qE (qg (adjTens adjΔ aId) adjΔ aId aId)
          (qm (qJ aL) (qi aId)))
        (qJ adjΔ))
  have hc_P1_P2 : qY adjP1 adjP2
      (by rw [← K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.tensHom_comp1, K.id1_comp1])
      (by rw [K.comp1_assoc m, ← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1, K.id1_comp1,
        K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]) :=
    qE
      (qO
        (qE
          (qm (qJ aR) (qN (qi aId)))
          (qN (qg (adjComp aα (adjTens aId adjΔ)) adjΔ aId aId)))
        (qJ adjΔ))
      (qE
        (qK (adjTens (adjComp aα (adjTens aId adjΔ)) aId) (adjTens adjΔ aId) adjΔ)
        (qO
          (qE
            (qm (qJ (adjComp aα (adjTens aId adjΔ))) (qN (qi aId)))
            (qN (qg aα (adjTens aId adjΔ) aId aId)))
          (qJ aL)))
  have hc_P3_P4 : qY adjP3 adjP4
      (by
        simp only [← K.comp1_assoc]
        congr 1
        rw [K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)),
          K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C))]
        have hnat : K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)) (K.αInv C C C) =
            K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))) := by
          have h := congrArg (fun k => K.comp1 (K.αInv C (K.tensObj C C) C) (K.comp1 k (K.αInv C C C)))
            (K.α_nat1 (K.id1 C) coalg.Δ (K.id1 C))
          simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
          rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
          exact h
        rw [hnat, K.comp1_assoc (K.αInv C (K.tensObj C C) C), K.tensHom_comp1, K.id1_comp1,
          ← K.comp1_assoc])
      (by
        simp only [K.comp1_assoc]
        congr 1
        rw [← K.comp1_assoc (K.α C C C), K.α_nat1 (K.id1 C) m (K.id1 C),
          K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) m), K.tensHom_comp1, K.id1_comp1]) := by
    have hstep1 := qK (adjTens aα aId) (adjTens (adjTens aId adjΔ) aId) aR
    have hstep2 := qN (qK (adjTens (adjTens aId adjΔ) aId) (adjComp aα (adjTens aId adjΔ)) adjΔ)
    have hstep3 := qN (qK (adjTens (adjTens aId adjΔ) aId) aα (adjTens aId adjΔ))
    have hnat := qN (adjCompat_αInv_nat aId adjΔ aId)
    have hfold := qE
      (qK aαM (adjTens aId (adjTens adjΔ aId)) (adjTens aId adjΔ))
      (qO (qJ aαM)
        (qE (qg aId aId (adjTens adjΔ aId) adjΔ)
          (qm (qi aId) (qJ aL))))
    have hmid := qE hstep2
      (qO (qE hstep3 (qE (qO hnat (qJ (adjTens aId adjΔ))) hfold))
        (qJ adjΔ))
    exact qE hstep1
      (qE (qO (qJ (adjTens aα aId)) hmid)
        (qE (qO (qJ (adjTens aα aId))
            (qK aαM (adjTens aId aL) adjΔ))
          (qN (qK (adjTens aα aId) aαM (adjComp (adjTens aId aL) adjΔ)))))
  have hc_Q1_Q2 : qY adjQ1 adjQ2
      (by
        have hnat : K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C)) (K.αInv C C C) =
            K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom coalg.Δ (K.tensHom (K.id1 C) (K.id1 C))) := by
          have h := congrArg (fun k => K.comp1 (K.αInv (K.tensObj C C) C C) (K.comp1 k (K.αInv C C C)))
            (K.α_nat1 coalg.Δ (K.id1 C) (K.id1 C))
          simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
          rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
          exact h
        rw [← K.comp1_assoc, ← K.comp1_assoc, hnat, K.comp1_assoc, K.comp1_assoc,
          K.comp1_assoc (K.αInv (K.tensObj C C) C C)]
        congr 1
        rw [← K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ),
          K.tensHom_comp1, K.tensHom_comp1, K.tensHom_id1, K.comp1_id1, K.id1_comp1])
      (by
        simp only [K.comp1_assoc]
        congr 1
        rw [K.α_nat1 m (K.id1 C) (K.id1 C), ← K.comp1_assoc (K.tensHom (K.id1 C) m),
          K.tensHom_comp1, K.id1_comp1, K.tensHom_id1, K.comp1_id1,
          ← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1, K.comp1_id1, K.id1_comp1]) := by
    have h1 := qN (qK aR1 (adjComp aα (adjTens aId adjΔ)) adjΔ)
    have h2 := qN (qK aR1 aα (adjTens aId adjΔ))
    have hnat := qN (adjCompat_αInv_nat adjΔ aId aId)
    have hinter : qY
        (adjComp (adjTens adjΔ (adjTens aId aId)) (adjTens aId adjΔ))
        (adjComp (adjTens (adjTens aId aId) adjΔ) (adjTens adjΔ aId))
        (by rw [K.tensHom_comp1, K.tensHom_comp1, K.tensHom_id1, K.comp1_id1, K.id1_comp1])
        (by rw [K.tensHom_comp1, K.tensHom_comp1, K.tensHom_id1, K.id1_comp1, K.comp1_id1]) :=
      qE
        (qO (qm (qJ adjΔ) (zZ C C)) (qJ (adjTens aId adjΔ)))
        (qE
          (qg adjΔ aId (adjId K (K.tensObj C C)) adjΔ)
          (qE
            (qm (qE (zO adjΔ) (qN (qi adjΔ)))
              (qE (qi adjΔ) (qN (zO adjΔ))))
            (qE
              (qN (qg (adjId K (K.tensObj C C)) adjΔ adjΔ aId))
              (qO (qm (qN (zZ C C)) (qJ adjΔ))
                (qJ (adjTens adjΔ aId))))))
    exact qE h1
      (qE
        (qO
          (qE h2
            (qE (qO hnat (qJ (adjTens aId adjΔ)))
              (qE (qK aαL (adjTens adjΔ (adjTens aId aId)) (adjTens aId adjΔ))
                (qE (qO (qJ aαL) hinter)
                  (qN (qK aαL (adjTens (adjTens aId aId) adjΔ) (adjTens adjΔ aId)))))))
          (qJ adjΔ))
        (qK aR2 (adjTens adjΔ aId) adjΔ))
  have hc_P5_Q3 : qY adjP5 adjQ3
      (by
        have hnat : K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ) (K.αInv C C C) =
            K.comp1 (K.αInv C C (K.tensObj C C)) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ)) := by
          have h := congrArg (fun k => K.comp1 (K.αInv C C (K.tensObj C C)) (K.comp1 k (K.αInv C C C)))
            (K.α_nat1 (K.id1 C) (K.id1 C) coalg.Δ)
          simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
          rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
          exact h
        simp only [K.comp1_assoc]
        rw [← K.comp1_assoc (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ), hnat,
          K.comp1_assoc (K.αInv C C (K.tensObj C C)),
          ← K.comp1_assoc (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)), hpentInv]
        simp only [K.comp1_assoc]
        congr 2
        rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.αInv C C C)), K.tensHom_comp1, K.id1_comp1,
          ← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ))),
          K.tensHom_comp1, K.id1_comp1, K.comp1_assoc])
      (by
        have hL : K.comp1 (K.comp1 m (K.tensHom (K.id1 C) (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))))
            (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
            K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
              (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
                (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) := by
          rw [← K.pentagon1 C C C C, K.comp1_assoc m,
            ← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m)),
            K.tensHom_comp1, K.id1_comp1,
            ← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom (K.id1 C) m))) (K.tensHom (K.id1 C) (K.α C C C)),
            K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]
        have hR : K.comp1 (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
            (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)) =
            K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
              (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
                (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) := by
          rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m),
            ← K.comp1_assoc (K.α C C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m),
            K.α_nat1 (K.id1 C) (K.id1 C) m, K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]
        exact hL.trans hR.symm) := by
    have hP5_un : qY adjP5
        (adjComp (adjComp (adjTens aα aId) (adjComp aαM (adjTens aId aα)))
          (adjComp (adjTens aId (adjTens aId adjΔ)) (adjComp (adjTens aId adjΔ) adjΔ)))
        (by
          simp only [K.comp1_assoc]
          congr 2
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.αInv C C C)), K.tensHom_comp1, K.id1_comp1,
            ← K.comp1_assoc (K.tensHom (K.id1 C) _), K.tensHom_comp1, K.id1_comp1, K.comp1_assoc])
        (by
          simp only [K.comp1_assoc]
          congr 1
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m)),
            K.tensHom_comp1, K.id1_comp1,
            ← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom (K.id1 C) m))),
            K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]) := by
      have hu1 := qE
        (qm (qN (qi aId)) (qJ aR))
        (qN (qg aId aId (adjComp aα (adjTens aId adjΔ)) adjΔ))
      have hu2 := qE
        (qm (qN (qi aId)) (qJ (adjComp aα (adjTens aId adjΔ))))
        (qN (qg aId aId aα (adjTens aId adjΔ)))
      have hu := qE
        (qO (qE hu1 (qO hu2 (qJ (adjTens aId adjΔ)))) (qJ adjΔ))
        (qE
          (qK (adjComp (adjTens aId aα) (adjTens aId (adjTens aId adjΔ))) (adjTens aId adjΔ) adjΔ)
          (qK (adjTens aId aα) (adjTens aId (adjTens aId adjΔ)) (adjComp (adjTens aId adjΔ) adjΔ)))
      exact qE (qO (qJ aBot) hu)
        (qE
          (qN (qK aBot (adjTens aId aα) (adjComp (adjTens aId (adjTens aId adjΔ)) (adjComp (adjTens aId adjΔ) adjΔ))))
          (qO (qK (adjTens aα aId) aαM (adjTens aId aα)) (qJ _)))
    have hpent_adj : qY
        (adjComp (adjTens aα aId) (adjComp aαM (adjTens aId aα)))
        (adjComp aαL aαR)
        hpentInv.symm ((K.comp1_assoc _ _ _).trans (K.pentagon1 C C C C)) := by
      have h1 := zI (K.αInv_α C C C) (K.α_αInv C C C) (K.id1_comp1 (K.id1 C)) (K.id1_comp1 (K.id1 C))
      have h2 := zI (K.id1_comp1 (K.id1 C)) (K.id1_comp1 (K.id1 C)) (K.αInv_α C C C) (K.α_αInv C C C)
      have h3 := qu
        (f1 := K.tensHom (K.id1 C) (K.αInv C C C)) (g1 := K.tensHom (K.id1 C) (K.α C C C))
        (f2 := K.αInv C (K.tensObj C C) C) (g2 := K.α C (K.tensObj C C) C)
        (by rw [K.tensHom_comp1, K.id1_comp1, K.αInv_α, K.tensHom_id1])
        (by rw [K.tensHom_comp1, K.id1_comp1, K.α_αInv, K.tensHom_id1])
        (K.αInv_α C (K.tensObj C C) C) (K.α_αInv C (K.tensObj C C) C)
      have h4 := qu
        (f1 := K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.αInv C C C)))
        (g1 := K.comp1 (K.tensHom (K.id1 C) (K.α C C C)) (K.α C (K.tensObj C C) C))
        (f2 := K.tensHom (K.αInv C C C) (K.id1 C)) (g2 := K.tensHom (K.α C C C) (K.id1 C))
        (by rw [K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) (K.αInv C C C)),
              K.tensHom_comp1, K.id1_comp1, K.αInv_α, K.tensHom_id1, K.id1_comp1, K.αInv_α])
        (by rw [K.comp1_assoc, ← K.comp1_assoc (K.α C (K.tensObj C C) C),
              K.α_αInv, K.id1_comp1, K.tensHom_comp1, K.id1_comp1, K.α_αInv, K.tensHom_id1])
        (by rw [K.tensHom_comp1, K.αInv_α, K.id1_comp1, K.tensHom_id1])
        (by rw [K.tensHom_comp1, K.α_αInv, K.id1_comp1, K.tensHom_id1])
      have h5 := qu
        (f1 := K.αInv C C (K.tensObj C C)) (g1 := K.α C C (K.tensObj C C))
        (f2 := K.αInv (K.tensObj C C) C C) (g2 := K.α (K.tensObj C C) C C)
        (K.αInv_α C C (K.tensObj C C)) (K.α_αInv C C (K.tensObj C C))
        (K.αInv_α (K.tensObj C C) C C) (K.α_αInv (K.tensObj C C) C C)
      have hfg2 : K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)))
          (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)) =
          K.id1 (K.tensObj (K.tensObj (K.tensObj C C) C) C) := by
        rw [K.comp1_assoc, ← K.comp1_assoc (K.αInv C C (K.tensObj C C)), K.αInv_α, K.id1_comp1, K.αInv_α]
      have hgf2 : K.comp1 (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C))
          (K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C))) =
          K.id1 (K.tensObj C (K.tensObj C (K.tensObj C C))) := by
        rw [K.comp1_assoc, ← K.comp1_assoc (K.α (K.tensObj C C) C C), K.α_αInv, K.id1_comp1, K.α_αInv]
      have hfg1 : K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
            (K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.αInv C C C))))
          (K.comp1 (K.comp1 (K.tensHom (K.id1 C) (K.α C C C)) (K.α C (K.tensObj C C) C))
            (K.tensHom (K.α C C C) (K.id1 C))) =
          K.id1 (K.tensObj (K.tensObj (K.tensObj C C) C) C) := by
        rw [← hpentInv, K.comp1_assoc _ _ (K.tensHom (K.α C C C) (K.id1 C)), K.pentagon1 C C C C]
        exact hfg2
      have hgf1 : K.comp1 (K.comp1 (K.comp1 (K.tensHom (K.id1 C) (K.α C C C)) (K.α C (K.tensObj C C) C))
            (K.tensHom (K.α C C C) (K.id1 C)))
          (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
            (K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.αInv C C C)))) =
          K.id1 (K.tensObj C (K.tensObj C (K.tensObj C C))) := by
        rw [← hpentInv, K.comp1_assoc _ _ (K.tensHom (K.α C C C) (K.id1 C)), K.pentagon1 C C C C]
        exact hgf2
      have h6 := zS
        (f1 := K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C))
          (K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.αInv C C C))))
        (g1 := K.comp1 (K.comp1 (K.tensHom (K.id1 C) (K.α C C C)) (K.α C (K.tensObj C C) C))
          (K.tensHom (K.α C C C) (K.id1 C)))
        (f2 := K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C)))
        (g2 := K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C))
        hfg1 hgf1 hfg2 hgf2 hpentInv.symm ((K.comp1_assoc _ _ _).trans (K.pentagon1 C C C C))
      exact qE
        (qO h1 (qE (qO (qJ aαM) h2) h3))
        (qE h4 (qE h6 (qN h5)))
    have hQ3_un : qY
        (adjComp (adjComp aαL aαR) (adjComp (adjTens aId (adjTens aId adjΔ)) (adjComp (adjTens aId adjΔ) adjΔ)))
        adjQ3
        (by
          have hnat : K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ) (K.αInv C C C) =
              K.comp1 (K.αInv C C (K.tensObj C C)) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ)) := by
            have h := congrArg (fun k => K.comp1 (K.αInv C C (K.tensObj C C)) (K.comp1 k (K.αInv C C C)))
              (K.α_nat1 (K.id1 C) (K.id1 C) coalg.Δ)
            simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
            rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
            exact h
          simp only [K.comp1_assoc]
          congr 1
          rw [← K.comp1_assoc (K.αInv C C (K.tensObj C C)), ← hnat, K.comp1_assoc])
        (by
          simp only [K.comp1_assoc]
          congr 1
          rw [← K.comp1_assoc (K.α C C C), K.α_nat1 (K.id1 C) (K.id1 C) m, K.comp1_assoc]) := by
      have hnat := adjCompat_αInv_nat aId aId adjΔ
      exact qE
        (qK aαL aαR (adjComp (adjTens aId (adjTens aId adjΔ)) (adjComp (adjTens aId adjΔ) adjΔ)))
        (qE
          (qO (qJ aαL)
            (qE
              (qN (qK aαR (adjTens aId (adjTens aId adjΔ)) (adjComp (adjTens aId adjΔ) adjΔ)))
              (qE
                (qO hnat (qJ (adjComp (adjTens aId adjΔ) adjΔ)))
                (qE
                  (qK (adjTens (adjTens aId aId) adjΔ) aα (adjComp (adjTens aId adjΔ) adjΔ))
                  (qO (qJ (adjTens (adjTens aId aId) adjΔ))
                    (qN (qK aα (adjTens aId adjΔ) adjΔ)))))))
          (qN (qK aαL (adjTens (adjTens aId aId) adjΔ) aR)))
    exact qE hP5_un (qE (qO hpent_adj (qJ _)) hQ3_un)
  -- Rewrite all 5 factors as `mate`
  have hfL1 : K.lwhisker m (K.tensTwo (mate aL aR (qR coalg).inv) (K.id2 (K.id1 C))) =
      mate adjP0 adjP1 (K.rwhisker (K.tensTwo (qR coalg).inv (K.id2 (K.id1 C))) coalg.Δ) := by
    rw [← mate_id aId, ← zd aL aR aId aId (qR coalg).inv (K.id2 (K.id1 C)),
      ← zM (adjTens aL aId) (adjTens aR aId) adjΔ, mate_id]
  have hfL2 : K.rwhisker (mate aL aR (qR coalg).inv)
        (K.comp1 (K.tensHom (K.tensHom (K.id1 C) m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))) =
      mate adjP2 adjP3
        (K.lwhisker (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)))
          (qR coalg).inv) :=
    (zA aMid aL aR (qR coalg).inv).symm
  have hfL3 : K.rwhisker (K.lwhisker m (K.tensTwo (K.id2 (K.id1 C)) (mate aL aR (qR coalg).inv)))
        (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
      mate adjP4 adjP5
        (K.lwhisker (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
          (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) (qR coalg).inv) coalg.Δ)) := by
    rw [← mate_id aId, ← zd aId aId aL aR (K.id2 (K.id1 C)) (qR coalg).inv,
      ← zM (adjTens aId aL) (adjTens aId aR) adjΔ,
      ← zA aBot (adjComp (adjTens aId aL) adjΔ) (adjComp (adjTens aId aR) adjΔ), mate_id]
  have hfR1 : K.rwhisker (mate aL aR (qR coalg).inv) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C)) =
      mate adjQ0 adjQ1 (K.lwhisker (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C)) (qR coalg).inv) :=
    (zA aR1 aL aR (qR coalg).inv).symm
  have hfR2 : K.rwhisker (mate aL aR (qR coalg).inv)
        (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)) =
      mate adjQ2 adjQ3
        (K.lwhisker (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
          (qR coalg).inv) :=
    (zA aR2 aL aR (qR coalg).inv).symm
  -- Normalize LHS and RHS eqToTwo chains and convert to mates
  rw [hfL1, hfL2, hfL3, hfR1, hfR2]
  -- Move the outer eqToTwo on LHS/RHS to bridge adjQ0 → adjQ3
  have he_Q0_P0 : eqToTwo (show K.comp1 m (K.comp1 (K.tensHom m (K.id1 C)) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C))) =
        K.comp1 m (K.tensHom (K.comp1 m (K.tensHom m (K.id1 C))) (K.id1 C)) by
          rw [K.tensHom_comp1, K.id1_comp1]).symm =
      K.vcomp
        (eqToTwo (show K.comp1 m (K.comp1 (K.tensHom m (K.id1 C)) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C))) =
          K.comp1 (K.comp1 m (K.tensHom m (K.id1 C))) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C)) by
          rw [K.comp1_assoc]).symm)
        (mate adjQ0 adjP0 (eqToTwo hL_Q0_P0)) := by
    rw [hc_Q0_P0, qB]
  have he_P1_P2 : eqToTwo (show
        K.comp1 m (K.tensHom (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C))) (K.id1 C)) =
        K.comp1 (K.comp1 m (K.tensHom m (K.id1 C)))
          (K.comp1 (K.tensHom (K.tensHom (K.id1 C) m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))) by
        rw [K.comp1_assoc m, ← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1, K.id1_comp1,
          K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]).symm =
      mate adjP1 adjP2 (eqToTwo hL_P1_P2) := hc_P1_P2.symm
  have he_P3_P4 : eqToTwo (show
        K.comp1 (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
          (K.comp1 (K.tensHom (K.tensHom (K.id1 C) m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))) =
        K.comp1 (K.comp1 m (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom m (K.id1 C)))))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) by
        simp only [K.comp1_assoc]
        congr 1
        rw [← K.comp1_assoc (K.α C C C), K.α_nat1 (K.id1 C) m (K.id1 C),
          K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) m), K.tensHom_comp1, K.id1_comp1]).symm =
      mate adjP3 adjP4 (eqToTwo hL_P3_P4) := hc_P3_P4.symm
  have he_Q1_Q2 : eqToTwo (show
        K.comp1 (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
          (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C)) =
        K.comp1 (K.comp1 m (K.tensHom m (K.id1 C)))
          (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)) by
        simp only [K.comp1_assoc]
        congr 1
        rw [K.α_nat1 m (K.id1 C) (K.id1 C), ← K.comp1_assoc (K.tensHom (K.id1 C) m),
          K.tensHom_comp1, K.id1_comp1, K.tensHom_id1, K.comp1_id1,
          ← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1, K.comp1_id1, K.id1_comp1]).symm =
      mate adjQ1 adjQ2 (eqToTwo hL_Q1_Q2) := hc_Q1_Q2.symm
  have hR_P5_Q3 :
      K.comp1 (K.comp1 m (K.tensHom (K.id1 C) (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))))
        (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
      K.comp1 (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
        (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)) := by
    have hL : K.comp1 (K.comp1 m (K.tensHom (K.id1 C) (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))))
        (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
        K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
          (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
            (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) := by
      rw [← K.pentagon1 C C C C, K.comp1_assoc m,
        ← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m)),
        K.tensHom_comp1, K.id1_comp1,
        ← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom (K.id1 C) m))) (K.tensHom (K.id1 C) (K.α C C C)),
        K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]
    have hR : K.comp1 (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
        (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)) =
        K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
          (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
            (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) := by
      rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m),
        ← K.comp1_assoc (K.α C C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m),
        K.α_nat1 (K.id1 C) (K.id1 C) m, K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]
    exact hL.trans hR.symm
  have he_P5_Q3 : eqToTwo hR_P5_Q3.symm = mate adjP5 adjQ3 (eqToTwo hL_P5_Q3) := hc_P5_Q3.symm
  -- Cancel the common outermost domain/codomain eqToTwo on both sides!
  have hgoal_red :
      K.vcomp (K.vcomp (K.vcomp (K.vcomp (K.vcomp (K.vcomp
        (mate adjQ0 adjP0 (eqToTwo hL_Q0_P0))
        (mate adjP0 adjP1 (K.rwhisker (K.tensTwo (qR coalg).inv (K.id2 (K.id1 C))) coalg.Δ)))
        (mate adjP1 adjP2 (eqToTwo hL_P1_P2)))
        (mate adjP2 adjP3 (K.lwhisker (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C))) (qR coalg).inv)))
        (mate adjP3 adjP4 (eqToTwo hL_P3_P4)))
        (mate adjP4 adjP5 (K.lwhisker (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
          (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) (qR coalg).inv) coalg.Δ))))
        (mate adjP5 adjQ3 (eqToTwo hL_P5_Q3)) =
      K.vcomp (K.vcomp
        (mate adjQ0 adjQ1 (K.lwhisker (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C)) (qR coalg).inv))
        (mate adjQ1 adjQ2 (eqToTwo hL_Q1_Q2)))
        (mate adjQ2 adjQ3 (K.lwhisker (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ)) (qR coalg).inv)) := by
    rw [← qn adjQ0 adjP0 adjP1, ← qn adjQ0 adjP1 adjP2,
      ← qn adjQ0 adjP2 adjP3, ← qn adjQ0 adjP3 adjP4,
      ← qn adjQ0 adjP4 adjP5, ← qn adjQ0 adjP5 adjQ3,
      ← qn adjQ0 adjQ1 adjQ2, ← qn adjQ0 adjQ2 adjQ3]
    apply congrArg (mate adjQ0 adjQ3)
    -- Pure coalgebra pentagon! Left-whisker coalg.pentagon by αL⁻¹ ∘ αR⁻¹
    dsimp only [qR, qH, qI, qX]
    let hP := K.comp1 (K.αInv (K.tensObj C C) C C) (K.αInv C C (K.tensObj C C))
    have hpentL := congrArg (K.lwhisker hP) coalg.pentagon
    simp only [K.lwhisker_vcomp, qC] at hpentL
    -- Rewrite LHS of hpentL (3 coassoc.hom terms)
    -- Term L1: lwhisker hP (rwhisker (tensTwo id coassoc.hom) Δ)
    have hL1 : K.lwhisker hP (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) coalg.coassoc.hom) coalg.Δ) =
        K.vcomp (eqToTwo (show
            K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
              (K.comp1 (K.tensHom (K.id1 C) (K.comp1 (K.αInv C C C) (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ))) coalg.Δ) =
            K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) coalg.Δ) by
            dsimp only [hP]
            rw [hpentInv]
            simp only [K.comp1_assoc]
            congr 2
            rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.αInv C C C)), K.tensHom_comp1, K.id1_comp1]))
          (K.vcomp
            (K.lwhisker (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
              (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) (K.lwhisker (K.αInv C C C) coalg.coassoc.hom)) coalg.Δ))
            (eqToTwo (show
              K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ))) coalg.Δ) =
              K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C))
                (K.comp1 (K.tensHom (K.id1 C) (K.comp1 (K.αInv C C C) (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ)))) coalg.Δ) by
              dsimp only [hP]
              rw [hpentInv, K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)),
                K.comp1_assoc (K.αInv C (K.tensObj C C) C),
                ← K.comp1_assoc (K.tensHom (K.id1 C) (K.αInv C C C)), K.tensHom_comp1, K.id1_comp1,
                ← K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C))]))) := by
      rw [qw hpentInv, qT, qT,
        qf, qb]
      simp only [K.lwhisker_id2]
      rw [qW (K.id1_comp1 (K.id1 C))]
      simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
        K.vcomp_assoc, qB, qA]
      rw [qh (K.tensHom (K.αInv C C C) (K.id1 C)) (K.αInv C (K.tensObj C C) C)]
      simp only [K.vcomp_assoc, qB, qA]
    -- Term L2: lwhisker hP (lwhisker (1⊗α) (lwhisker (1⊗(Δ⊗1)) coassoc.hom))
    have hcompL2 : K.comp1 (K.comp1 hP (K.tensHom (K.id1 C) (K.α C C C)))
          (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))) =
        K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)))
          (K.αInv C C C) := by
      dsimp only [hP]
      rw [hpentInv, K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)),
        K.comp1_assoc (K.αInv C (K.tensObj C C) C), K.tensHom_comp1, K.id1_comp1, K.αInv_α,
        K.tensHom_id1, K.comp1_id1, K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C))]
      have hnat : K.comp1 (K.αInv C (K.tensObj C C) C) (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))) =
          K.comp1 (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)) (K.αInv C C C) := by
        have h := congrArg (fun k => K.comp1 (K.αInv C (K.tensObj C C) C) (K.comp1 k (K.αInv C C C)))
          (K.α_nat1 (K.id1 C) coalg.Δ (K.id1 C))
        simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
        rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
        exact h.symm
      rw [hnat, ← K.comp1_assoc]
    have hL2 : K.lwhisker hP (K.lwhisker (K.tensHom (K.id1 C) (K.α C C C))
          (K.lwhisker (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))) coalg.coassoc.hom)) =
        K.vcomp (eqToTwo (show
            K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)))
              (K.comp1 (K.αInv C C C) (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) =
            K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.α C C C))
              (K.comp1 (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C)))
                (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ))) by
            rw [← K.comp1_assoc, ← K.comp1_assoc, ← hcompL2, K.comp1_assoc, K.comp1_assoc, K.comp1_assoc]))
          (K.vcomp
            (K.lwhisker (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)))
              (K.lwhisker (K.αInv C C C) coalg.coassoc.hom))
            (eqToTwo (show
              K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.α C C C))
                (K.comp1 (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C)))
                  (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ)))) =
              K.comp1 (K.comp1 (K.tensHom (K.αInv C C C) (K.id1 C)) (K.tensHom (K.tensHom (K.id1 C) coalg.Δ) (K.id1 C)))
                (K.comp1 (K.αInv C C C) (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ))) by
              rw [← K.comp1_assoc, ← K.comp1_assoc, hcompL2, K.comp1_assoc]))) := by
      rw [qh hP (K.tensHom (K.id1 C) (K.α C C C)),
        qh (K.comp1 hP (K.tensHom (K.id1 C) (K.α C C C))) (K.tensHom (K.id1 C) (K.tensHom coalg.Δ (K.id1 C))),
        qw hcompL2, qT]
      simp only [K.vcomp_assoc, qB, qA]
    -- Term L3: lwhisker hP (lwhisker (1⊗α) (lwhisker αM (rwhisker (tensTwo coassoc.hom id) Δ)))
    have hcompL3 : K.comp1 (K.comp1 hP (K.tensHom (K.id1 C) (K.α C C C))) (K.α C (K.tensObj C C) C) =
        K.tensHom (K.αInv C C C) (K.id1 C) := by
      dsimp only [hP]
      rw [hpentInv, K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)),
        K.comp1_assoc (K.αInv C (K.tensObj C C) C), K.tensHom_comp1, K.id1_comp1, K.αInv_α,
        K.tensHom_id1, K.comp1_id1, K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)),
        K.αInv_α, K.comp1_id1]
    have hL3 : K.lwhisker hP (K.lwhisker (K.tensHom (K.id1 C) (K.α C C C))
          (K.lwhisker (K.α C (K.tensObj C C) C) (K.rwhisker (K.tensTwo coalg.coassoc.hom (K.id2 (K.id1 C))) coalg.Δ))) =
        K.vcomp (eqToTwo (show
            K.comp1 (K.tensHom (K.comp1 (K.αInv C C C) (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) (K.id1 C)) coalg.Δ =
            K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.α C C C))
              (K.comp1 (K.α C (K.tensObj C C) C)
                (K.comp1 (K.tensHom (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ) (K.id1 C)) coalg.Δ))) by
            rw [← K.comp1_assoc hP, ← K.comp1_assoc (K.comp1 hP _), hcompL3,
              ← K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)), K.tensHom_comp1, K.id1_comp1]))
          (K.vcomp
            (K.rwhisker (K.tensTwo (K.lwhisker (K.αInv C C C) coalg.coassoc.hom) (K.id2 (K.id1 C))) coalg.Δ)
            (eqToTwo (show
              K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.α C C C))
                (K.comp1 (K.α C (K.tensObj C C) C)
                  (K.comp1 (K.tensHom (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ)) (K.id1 C)) coalg.Δ))) =
              K.comp1 (K.tensHom (K.comp1 (K.αInv C C C) (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ))) (K.id1 C)) coalg.Δ by
              rw [← K.comp1_assoc hP, ← K.comp1_assoc (K.comp1 hP _), hcompL3,
                ← K.comp1_assoc (K.tensHom (K.αInv C C C) (K.id1 C)), K.tensHom_comp1, K.id1_comp1]))) := by
      rw [qh hP (K.tensHom (K.id1 C) (K.α C C C)),
        qh (K.comp1 hP (K.tensHom (K.id1 C) (K.α C C C))) (K.α C (K.tensObj C C) C),
        qw hcompL3, qf, qb]
      simp only [K.lwhisker_id2]
      rw [qS _ (K.id1_comp1 (K.id1 C))]
      simp only [K.rwhisker_vcomp, qG, K.vcomp_assoc, qB, qA]
    -- Term R1: lwhisker hP (lwhisker (1⊗(1⊗Δ)) coassoc.hom)
    have hcompR1 : K.comp1 hP (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ)) =
        K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
          (K.αInv C C C) := by
      dsimp only [hP]
      rw [K.comp1_assoc]
      have hnat : K.comp1 (K.αInv C C (K.tensObj C C)) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ)) =
          K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ) (K.αInv C C C) := by
        have h := congrArg (fun k => K.comp1 (K.αInv C C (K.tensObj C C)) (K.comp1 k (K.αInv C C C)))
          (K.α_nat1 (K.id1 C) (K.id1 C) coalg.Δ)
        simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
        rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
        exact h.symm
      rw [hnat, ← K.comp1_assoc]
    have hR1 : K.lwhisker hP (K.lwhisker (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ)) coalg.coassoc.hom) =
        K.vcomp (eqToTwo (show
            K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
              (K.comp1 (K.αInv C C C) (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) =
            K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ))
              (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) by
            rw [← K.comp1_assoc, ← hcompR1, K.comp1_assoc]))
          (K.vcomp
            (K.lwhisker (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
              (K.lwhisker (K.αInv C C C) coalg.coassoc.hom))
            (eqToTwo (show
              K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ))
                (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ))) =
              K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
                (K.comp1 (K.αInv C C C) (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ))) by
              rw [← K.comp1_assoc, hcompR1, K.comp1_assoc]))) := by
      rw [qh hP (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ)),
        qw hcompR1, qT]
      simp only [K.vcomp_assoc, qB, qA]
    -- Term R2: lwhisker hP (lwhisker αR (lwhisker (Δ⊗(1⊗1)) coassoc.hom))
    have hcompR2 : K.comp1 (K.comp1 hP (K.α C C (K.tensObj C C))) (K.tensHom coalg.Δ (K.tensHom (K.id1 C) (K.id1 C))) =
        K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C)) (K.αInv C C C) := by
      dsimp only [hP]
      rw [K.comp1_assoc (K.αInv (K.tensObj C C) C C), K.αInv_α, K.comp1_id1]
      have hnat : K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom coalg.Δ (K.tensHom (K.id1 C) (K.id1 C))) =
          K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C)) (K.αInv C C C) := by
        have h := congrArg (fun k => K.comp1 (K.αInv (K.tensObj C C) C C) (K.comp1 k (K.αInv C C C)))
          (K.α_nat1 coalg.Δ (K.id1 C) (K.id1 C))
        simp only [← K.comp1_assoc, K.αInv_α, K.id1_comp1] at h
        rw [K.comp1_assoc, K.comp1_assoc, K.α_αInv, K.comp1_id1] at h
        exact h.symm
      exact hnat
    have hR2 : K.lwhisker hP (K.lwhisker (K.α C C (K.tensObj C C))
          (K.lwhisker (K.tensHom coalg.Δ (K.tensHom (K.id1 C) (K.id1 C))) coalg.coassoc.hom)) =
        K.vcomp (eqToTwo (show
            K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C))
              (K.comp1 (K.αInv C C C) (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) =
            K.comp1 hP (K.comp1 (K.α C C (K.tensObj C C))
              (K.comp1 (K.tensHom coalg.Δ (K.tensHom (K.id1 C) (K.id1 C)))
                (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ))) by
            rw [← K.comp1_assoc, ← K.comp1_assoc, ← hcompR2, K.comp1_assoc, K.comp1_assoc, K.comp1_assoc]))
          (K.vcomp
            (K.lwhisker (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C))
              (K.lwhisker (K.αInv C C C) coalg.coassoc.hom))
            (eqToTwo (show
              K.comp1 hP (K.comp1 (K.α C C (K.tensObj C C))
                (K.comp1 (K.tensHom coalg.Δ (K.tensHom (K.id1 C) (K.id1 C)))
                  (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ)))) =
              K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C))
                (K.comp1 (K.αInv C C C) (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ))) by
              rw [← K.comp1_assoc, ← K.comp1_assoc, hcompR2, K.comp1_assoc]))) := by
      rw [qh hP (K.α C C (K.tensObj C C)),
        qh (K.comp1 hP (K.α C C (K.tensObj C C))) (K.tensHom coalg.Δ (K.tensHom (K.id1 C) (K.id1 C))),
        qw hcompR2, qT]
      simp only [K.vcomp_assoc, qB, qA]
    rw [hL1, hL2, hL3, hR1, hR2] at hpentL
    simp only [K.vcomp_assoc, qB, qA] at hpentL
    -- Conjugate hpentL on both ends to match goal endpoints
    have hpentL' := congrArg (fun t =>
      K.vcomp (eqToTwo (show
          K.comp1 hP (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) coalg.Δ))
            (K.comp1 (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ)) =
          K.comp1 (K.comp1 (K.αInv (K.tensObj C C) C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) coalg.Δ))
            (K.comp1 (K.comp1 (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ)) coalg.Δ) by
          rw [← K.comp1_assoc, hcompR1, K.comp1_assoc, ← K.comp1_assoc (K.αInv C C C)]))
        (K.vcomp t (eqToTwo (show
          K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C))
            (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ) =
          K.comp1 hP (K.comp1 (K.α C C (K.tensObj C C))
            (K.comp1 (K.α (K.tensObj C C) C C)
              (K.comp1 (K.tensHom (K.tensHom coalg.Δ (K.id1 C)) (K.id1 C))
                (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ)))) by
          dsimp only [hP]
          rw [K.comp1_assoc (K.αInv (K.tensObj C C) C C), ← K.comp1_assoc (K.αInv C C (K.tensObj C C)),
            K.αInv_α, K.id1_comp1, ← K.comp1_assoc (K.αInv (K.tensObj C C) C C), K.αInv_α, K.id1_comp1])))) hpentL
    simp only [K.vcomp_assoc, qB, qA] at hpentL'
    -- Unfold the goal's coassocShifted.inv inside tensTwo
    have hα_eq : K.comp1 (K.αInv C C C) (K.comp1 (K.α C C C) (K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ)) =
        K.comp1 (K.tensHom coalg.Δ (K.id1 C)) coalg.Δ := by
      rw [← K.comp1_assoc, K.αInv_α, K.id1_comp1]
    have hg1 : K.tensTwo (K.id2 (K.id1 C))
        (K.vcomp (K.vcomp (eqToTwo (K.comp1_assoc (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ).symm)
            (K.lwhisker (K.αInv C C C) coalg.coassoc.hom)) (eqToTwo hα_eq.symm)) =
        K.vcomp (eqToTwo (congrArg (K.tensHom (K.id1 C)) (K.comp1_assoc (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ).symm))
          (K.vcomp (K.tensTwo (K.id2 (K.id1 C)) (K.lwhisker (K.αInv C C C) coalg.coassoc.hom))
            (eqToTwo (congrArg (K.tensHom (K.id1 C)) hα_eq.symm))) := by
      rw [K.vcomp_assoc, ← qP rfl (K.comp1_assoc (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ).symm,
        ← qP rfl hα_eq.symm, ← K.tensTwo_vcomp, ← K.tensTwo_vcomp]
      simp only [qd, K.id2_vcomp]
    have hg2 : K.tensTwo
        (K.vcomp (K.vcomp (eqToTwo (K.comp1_assoc (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ).symm)
            (K.lwhisker (K.αInv C C C) coalg.coassoc.hom)) (eqToTwo hα_eq.symm))
        (K.id2 (K.id1 C)) =
        K.vcomp (eqToTwo (congrArg (fun k => K.tensHom k (K.id1 C)) (K.comp1_assoc (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ).symm))
          (K.vcomp (K.tensTwo (K.lwhisker (K.αInv C C C) coalg.coassoc.hom) (K.id2 (K.id1 C)))
            (eqToTwo (congrArg (fun k => K.tensHom k (K.id1 C)) hα_eq.symm))) := by
      rw [K.vcomp_assoc, ← qP (K.comp1_assoc (K.αInv C C C) (K.tensHom (K.id1 C) coalg.Δ) coalg.Δ).symm rfl,
        ← qP hα_eq.symm rfl, ← K.tensTwo_vcomp, ← K.tensTwo_vcomp]
      simp only [qd, K.id2_vcomp]
    rw [hg1, hg2]
    simp only [K.rwhisker_vcomp, K.lwhisker_vcomp, qG, qC,
      K.vcomp_assoc, qB, qA]
    exact hpentL'
  -- Now tie hgoal_red back to the original goal by re-attaching the outer domain/codomain eqToTwo
  rw [he_Q0_P0, he_P1_P2, he_P3_P4, he_Q1_Q2]
  have hcod : eqToTwo (show
        K.comp1 (K.comp1 m (K.tensHom (K.id1 C) (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
        K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
          (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
            (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) by
        rw [← K.pentagon1 C C C C, K.comp1_assoc m,
          ← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m)),
          K.tensHom_comp1, K.id1_comp1,
          ← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom (K.id1 C) m))) (K.tensHom (K.id1 C) (K.α C C C)),
          K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]).symm =
      K.vcomp (mate adjP5 adjQ3 (eqToTwo hL_P5_Q3))
        (eqToTwo (show
          K.comp1 (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
            (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)) =
          K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
            (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
              (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) by
          rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m),
            ← K.comp1_assoc (K.α C C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m),
            K.α_nat1 (K.id1 C) (K.id1 C) m, K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]).symm) := by
    rw [← he_P5_Q3, qB]
  rw [hcod]
  have hfin2 := congrArg (fun t =>
    K.vcomp
      (K.vcomp (eqToTwo (show
          K.comp1 m (K.comp1 (K.tensHom m (K.id1 C)) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C))) =
          K.comp1 (K.comp1 m (K.tensHom m (K.id1 C))) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C)) by
          rw [K.comp1_assoc]).symm) t)
      (eqToTwo (show
        K.comp1 (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
          (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)) =
        K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
          (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
            (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) by
        rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m),
          ← K.comp1_assoc (K.α C C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m),
          K.α_nat1 (K.id1 C) (K.id1 C) m, K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]).symm)) hgoal_red
  simp only [K.vcomp_assoc] at hfin2 ⊢
  exact hfin2

private def coalgebraToAlgebra {K : MonoidalTwoCat} {C : K.Obj}
    (coalg : PseudoCoalgebra K C)
    {m : K.Hom (K.tensObj C C) C} {u : K.Hom K.tensUnit C}
    (adjΔ : Adjunction K coalg.Δ m) (adjε : Adjunction K coalg.ε u) :
    PseudoAlgebra K C where
  m := m
  u := u
  assoc := qq coalg adjΔ
  unitL := zf coalg adjΔ adjε
  unitR := ze coalg adjΔ adjε
  pentagon := algC_pentagon coalg adjΔ
  triangle := algC_triangle coalg adjΔ adjε


/-! ### Section 4: Full-Subcategory Reflection (`reflectAlgebra`) -/

private lemma qv {K : MonoidalTwoCat} {D C X : K.Obj}
    {ι : K.Hom D C} (ff : FullyFaithfulData K ι) {f g : K.Hom X D}
    {σ₁ σ₂ : K.TwoHom f g} (h : K.lwhisker ι σ₁ = K.lwhisker ι σ₂) :
    σ₁ = σ₂ := by
  have h' := congrArg ff.reflect h
  rwa [ff.reflect_lwhisker, ff.reflect_lwhisker] at h'

private def zK {K : MonoidalTwoCat} {D C X : K.Obj}
    {ι : K.Hom D C} (ff : FullyFaithfulData K ι) {f g : K.Hom X D}
    (τ : TwoIso K (K.comp1 ι f) (K.comp1 ι g)) : TwoIso K f g where
  hom := ff.reflect τ.hom
  inv := ff.reflect τ.inv
  hom_inv := by
    apply qv ff
    rw [K.lwhisker_vcomp, ff.lwhisker_reflect, ff.lwhisker_reflect, τ.hom_inv, K.lwhisker_id2]
  inv_hom := by
    apply qv ff
    rw [K.lwhisker_vcomp, ff.lwhisker_reflect, ff.lwhisker_reflect, τ.inv_hom, K.lwhisker_id2]

private lemma conj_twoIso {K : MonoidalTwoCat} {A B C : K.Obj}
    {h1 h2 : K.Hom B C} (iso : TwoIso K h1 h2) {f g : K.Hom A B} (α : K.TwoHom f g) :
    K.lwhisker h1 α =
      K.vcomp (K.rwhisker iso.inv g) (K.vcomp (K.lwhisker h2 α) (K.rwhisker iso.hom f)) := by
  rw [← K.vcomp_assoc, ← K.interchange iso.inv α, K.vcomp_assoc, ← K.rwhisker_vcomp,
    iso.inv_hom, K.rwhisker_id2, K.vcomp_id2]

private lemma qo {K : MonoidalTwoCat} {A B C D : K.Obj}
    {h1 h2 : K.Hom C D} (γ : K.TwoHom h1 h2) (g : K.Hom B C) (f : K.Hom A B) :
    K.rwhisker γ (K.comp1 g f) =
      K.vcomp (eqToTwo (K.comp1_assoc h2 g f))
        (K.vcomp (K.rwhisker (K.rwhisker γ g) f) (eqToTwo (K.comp1_assoc h1 g f).symm)) := by
  have h := (qM (K.comp1_assoc h1 g f) _ _).mp (qe γ g f).symm
  simpa [K.vcomp_assoc] using h

private lemma qc {K : MonoidalTwoCat} {A B C D : K.Obj}
    {h1 h2 : K.Hom C D} (γ : K.TwoHom h1 h2) (g : K.Hom B C) (f : K.Hom A B) :
    K.rwhisker (K.rwhisker γ g) f =
      K.vcomp (eqToTwo (K.comp1_assoc h2 g f).symm)
        (K.vcomp (K.rwhisker γ (K.comp1 g f)) (eqToTwo (K.comp1_assoc h1 g f))) := by
  exact (qF (K.comp1_assoc h2 g f) _ _).mp (qe γ g f)

private lemma qZ {K : MonoidalTwoCat} {A B C D : K.Obj}
    (h : K.Hom C D) {g1 g2 : K.Hom B C} (β : K.TwoHom g1 g2) (f : K.Hom A B) :
    K.rwhisker (K.lwhisker h β) f =
      K.vcomp (eqToTwo (K.comp1_assoc h g2 f).symm)
        (K.vcomp (K.lwhisker h (K.rwhisker β f)) (eqToTwo (K.comp1_assoc h g1 f))) :=
  (qF (K.comp1_assoc h g2 f) _ _).mp (qV h β f)

private lemma qa {K : MonoidalTwoCat} {A1 A2 B1 B2 C1 C2 : K.Obj}
    {g1 g1' : K.Hom B1 C1} (β1 : K.TwoHom g1 g1') (f1 : K.Hom A1 B1)
    {g2 g2' : K.Hom B2 C2} (β2 : K.TwoHom g2 g2') (f2 : K.Hom A2 B2) :
    K.rwhisker (K.tensTwo β1 β2) (K.tensHom f1 f2) =
      K.vcomp (eqToTwo (K.tensHom_comp1 g1' f1 g2' f2).symm)
        (K.vcomp (K.tensTwo (K.rwhisker β1 f1) (K.rwhisker β2 f2))
          (eqToTwo (K.tensHom_comp1 g1 f1 g2 f2))) := by
  exact (qF (K.tensHom_comp1 g1' f1 g2' f2) _ _).mp
    (qt β1 f1 β2 f2)

private lemma qL {K : MonoidalTwoCat} {A B D : K.Obj}
    {f1 f2 : K.Hom B D} (α : K.TwoHom f1 f2) {g1 g2 : K.Hom A B} (heq : g1 = g2) :
    K.rwhisker α g1 =
      K.vcomp (eqToTwo (congrArg (K.comp1 f2) heq.symm))
        (K.vcomp (K.rwhisker α g2) (eqToTwo (congrArg (K.comp1 f1) heq))) := by
  subst heq; simp only [qd, K.id2_vcomp, K.vcomp_id2]

private lemma α_nat2_eq {K : MonoidalTwoCat} {A B C A' B' C' : K.Obj}
    {f1 f2 : K.Hom A A'} {g1 g2 : K.Hom B B'} {h1 h2 : K.Hom C C'}
    (σ : K.TwoHom f1 f2) (τ : K.TwoHom g1 g2) (υ : K.TwoHom h1 h2) :
    K.rwhisker (K.tensTwo σ (K.tensTwo τ υ)) (K.α A B C) =
      K.vcomp (eqToTwo (K.α_nat1 f2 g2 h2))
        (K.vcomp (K.lwhisker (K.α A' B' C') (K.tensTwo (K.tensTwo σ τ) υ))
          (eqToTwo (K.α_nat1 f1 g1 h1).symm)) := by
  have h := (qM (K.α_nat1 f1 g1 h1) _ _).mp (α_nat2_slide σ τ υ).symm
  simpa [K.vcomp_assoc] using h

private def qp {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (mD : K.Hom (K.tensObj D D) D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι))) :
    TwoIso K
      (K.comp1 ι (K.comp1 mD (K.tensHom mD (K.id1 D))))
      (K.comp1 ι (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))) :=
  qH
    (qI (K.comp1_assoc ι mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))))
    (qH
      (qU (zL pm) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))
      (qH
        (qI (by
          rw [K.comp1_assoc algC.m, ← K.comp1_assoc (K.tensHom ι ι) (K.tensHom (K.id1 D) mD)]
          rw [K.tensHom_comp1, K.comp1_id1]))
        (qH
          (qX algC.m
            (qU (qj (qr ι) (zL pm)) (K.α D D D)))
          (qH
            (qI (by
              rw [K.comp1_assoc algC.m, K.comp1_assoc (K.tensHom (K.id1 C) algC.m)]
              rw [K.α_nat1 ι ι ι]
              rw [← K.comp1_assoc (K.tensHom (K.id1 C) algC.m) (K.tensHom ι (K.tensHom ι ι))]
              rw [K.tensHom_comp1, K.id1_comp1]))
            (qH
              (qU algC.assoc (K.tensHom (K.tensHom ι ι) ι))
              (qH
                (qI (by
                  rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]))
                (qH
                  (qX algC.m (qj pm (qr ι)))
                  (qH
                    (qI (by
                      rw [K.tensHom_comp1, K.comp1_id1]))
                    (qH
                      (qI (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom mD (K.id1 D))))
                      (qH
                        (qU pm (K.tensHom mD (K.id1 D)))
                        (qI (K.comp1_assoc ι mD (K.tensHom mD (K.id1 D))).symm)))))))))))

private def qx {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (ff : FullyFaithfulData K ι)
    (mD : K.Hom (K.tensObj D D) D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι))) :
    TwoIso K
      (K.comp1 mD (K.tensHom mD (K.id1 D)))
      (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) :=
  zK ff (qp algC ι mD pm)

private def zU {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (mD : K.Hom (K.tensObj D D) D) (uD : K.Hom K.tensUnit D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι)))
    (pu : TwoIso K (K.comp1 ι uD) algC.u) :
    TwoIso K
      (K.comp1 ι (K.comp1 mD (K.tensHom uD (K.id1 D))))
      (K.comp1 ι (K.lu D)) :=
  qH
    (qI (K.lu_nat1 ι))
    (qH
      (qU algC.unitL (K.tensHom (K.id1 K.tensUnit) ι))
      (qH
        (qI (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.comp1_id1, K.id1_comp1]))
        (qH
          (qX algC.m (qj pu (qr ι)))
          (qH
            (qI (by
              rw [K.tensHom_comp1, K.comp1_id1]))
            (qH
              (qI (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom uD (K.id1 D))))
              (qH
                (qU pm (K.tensHom uD (K.id1 D)))
                (qI (K.comp1_assoc ι mD (K.tensHom uD (K.id1 D))).symm)))))))

private def zX {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (ff : FullyFaithfulData K ι)
    (mD : K.Hom (K.tensObj D D) D) (uD : K.Hom K.tensUnit D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι)))
    (pu : TwoIso K (K.comp1 ι uD) algC.u) :
    TwoIso K (K.comp1 mD (K.tensHom uD (K.id1 D))) (K.lu D) :=
  zK ff (zU algC ι mD uD pm pu)

private def zT {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (mD : K.Hom (K.tensObj D D) D) (uD : K.Hom K.tensUnit D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι)))
    (pu : TwoIso K (K.comp1 ι uD) algC.u) :
    TwoIso K
      (K.comp1 ι (K.comp1 mD (K.tensHom (K.id1 D) uD)))
      (K.comp1 ι (K.ρ D)) :=
  qH
    (qI (K.ρ_nat1 ι))
    (qH
      (qU algC.unitR (K.tensHom ι (K.id1 K.tensUnit)))
      (qH
        (qI (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.comp1_id1]))
        (qH
          (qX algC.m (qj (qr ι) pu))
          (qH
            (qI (by
              rw [K.tensHom_comp1, K.comp1_id1]))
            (qH
              (qI (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom (K.id1 D) uD)))
              (qH
                (qU pm (K.tensHom (K.id1 D) uD))
                (qI (K.comp1_assoc ι mD (K.tensHom (K.id1 D) uD)).symm)))))))

private def zW {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (ff : FullyFaithfulData K ι)
    (mD : K.Hom (K.tensObj D D) D) (uD : K.Hom K.tensUnit D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι)))
    (pu : TwoIso K (K.comp1 ι uD) algC.u) :
    TwoIso K (K.comp1 mD (K.tensHom (K.id1 D) uD)) (K.ρ D) :=
  zK ff (zT algC ι mD uD pm pu)

private lemma algD_triangle {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (ff : FullyFaithfulData K ι)
    (mD : K.Hom (K.tensObj D D) D) (uD : K.Hom K.tensUnit D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι)))
    (pu : TwoIso K (K.comp1 ι uD) algC.u) :
    K.vcomp
      (eqToTwo (by rw [K.triangle1 D D]))
      (K.vcomp
        (K.lwhisker mD (K.rwhisker (K.tensTwo (K.id2 (K.id1 D)) (zX algC ι ff mD uD pm pu).hom) (K.α D K.tensUnit D)))
        (K.vcomp
          (eqToTwo (by
            rw [K.comp1_assoc mD, K.comp1_assoc (K.tensHom (K.id1 D) mD)]
            rw [K.α_nat1 (K.id1 D) uD (K.id1 D)]
            rw [← K.comp1_assoc (K.tensHom (K.id1 D) mD) (K.tensHom (K.id1 D) (K.tensHom uD (K.id1 D)))]
            rw [K.tensHom_comp1, K.id1_comp1]))
          (K.rwhisker (qx algC ι ff mD pm).hom (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))) =
    K.vcomp
      (K.lwhisker mD (K.tensTwo (zW algC ι ff mD uD pm pu).hom (K.id2 (K.id1 D))))
      (eqToTwo (by rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1])) := by
  apply qv ff
  -- Expand lwhisker ι on both sides
  simp only [K.lwhisker_vcomp, qC]
  -- Helper: lwhisker ι (lwhisker mD σ) conjugated via pm
  have hconj : ∀ {X : K.Obj} {f g : K.Hom X (K.tensObj D D)} (σ : K.TwoHom f g),
      K.lwhisker ι (K.lwhisker mD σ) =
        K.vcomp (eqToTwo (K.comp1_assoc ι mD g))
          (K.vcomp (K.rwhisker pm.inv g)
            (K.vcomp (eqToTwo (K.comp1_assoc algC.m (K.tensHom ι ι) g).symm)
              (K.vcomp (K.lwhisker algC.m (K.lwhisker (K.tensHom ι ι) σ))
                (K.vcomp (eqToTwo (K.comp1_assoc algC.m (K.tensHom ι ι) f))
                  (K.vcomp (K.rwhisker pm.hom f) (eqToTwo (K.comp1_assoc ι mD f).symm)))))) := by
    intro X f g σ
    rw [qh, conj_twoIso pm σ, qT]
    simp only [K.vcomp_assoc]
  -- 1. Expand the RHS: lwhisker ι (lwhisker mD (tensTwo unitR.hom (id2 (id1 D))))
  have hR_inner : K.lwhisker (K.tensHom ι ι)
      (K.tensTwo (zW algC ι ff mD uD pm pu).hom (K.id2 (K.id1 D))) =
      K.vcomp (eqToTwo (by rw [K.tensHom_comp1, K.comp1_id1, K.ρ_nat1 ι]))
        (K.vcomp (K.tensTwo (K.rwhisker algC.unitR.hom (K.tensHom ι (K.id1 K.tensUnit))) (K.id2 ι))
          (K.vcomp (eqToTwo (by rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.comp1_id1]))
            (K.vcomp (K.tensTwo (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pu.hom)) (K.id2 ι))
              (K.vcomp (eqToTwo (by rw [K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]))
                (K.vcomp (K.tensTwo (K.rwhisker pm.hom (K.tensHom (K.id1 D) uD)) (K.id2 ι))
                  (eqToTwo (by rw [K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]))))))) := by
    rw [qb]
    have huR : K.lwhisker ι (zW algC ι ff mD uD pm pu).hom =
        (zT algC ι mD uD pm pu).hom := ff.lwhisker_reflect _
    rw [huR, K.lwhisker_id2]
    dsimp only [zT, qH, qI, qU, qX,
      qj, qr]
    have hsplit : ∀ {X Y Z : K.Obj} {f1 f2 f3 : K.Hom X Y} {g : K.Hom Z C}
        (β : K.TwoHom f2 f3) (α : K.TwoHom f1 f2),
        K.tensTwo (K.vcomp β α) (K.id2 g) =
          K.vcomp (K.tensTwo β (K.id2 g)) (K.tensTwo α (K.id2 g)) := by
      intro X Y Z f1 f2 f3 g β α
      rw [← K.tensTwo_vcomp, K.id2_vcomp]
    simp only [hsplit]
    have hteq : ∀ {X Y Z : K.Obj} {f1 f2 : K.Hom X Y} (h : f1 = f2) (g : K.Hom Z C),
        K.tensTwo (eqToTwo h) (K.id2 g) = eqToTwo (congrArg (fun k => K.tensHom k g) h) := by
      intro X Y Z f1 f2 h g; subst h; rw [qd, K.tensTwo_id2, qd]
    simp only [hteq]
    rw [qS (K.rwhisker algC.unitR.hom _) (K.comp1_id1 ι),
      qS (K.lwhisker algC.m _) (K.comp1_id1 ι),
      qS (K.rwhisker pm.hom _) (K.comp1_id1 ι)]
    simp only [K.vcomp_assoc, qB, qA]
  -- 2. Expand the LHS upper part: lwhisker ι (lwhisker mD (rwhisker (tensTwo (id2 (id1 D)) unitL.hom) α))
  have hL_top_inner : K.lwhisker (K.tensHom ι ι)
      (K.rwhisker (K.tensTwo (K.id2 (K.id1 D)) (zX algC ι ff mD uD pm pu).hom) (K.α D K.tensUnit D)) =
      K.vcomp (eqToTwo (by rw [← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1, K.lu_nat1 ι]))
        (K.vcomp (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker algC.unitL.hom (K.tensHom (K.id1 K.tensUnit) ι))) (K.α D K.tensUnit D))
          (K.vcomp (eqToTwo (by rw [K.comp1_assoc, K.tensHom_comp1, K.comp1_id1, K.id1_comp1]))
            (K.vcomp (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo pu.hom (K.id2 ι)))) (K.α D K.tensUnit D))
              (K.vcomp (eqToTwo (by rw [K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]))
                (K.vcomp (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker pm.hom (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D))
                  (eqToTwo (by rw [← K.comp1_assoc (K.tensHom ι ι), K.tensHom_comp1, K.comp1_id1, K.comp1_assoc]))))))) := by
    rw [qf, qb]
    have huL : K.lwhisker ι (zX algC ι ff mD uD pm pu).hom =
        (zU algC ι mD uD pm pu).hom := ff.lwhisker_reflect _
    rw [huL, K.lwhisker_id2]
    dsimp only [zU, qH, qI, qU, qX,
      qj, qr]
    have hsplitL : ∀ {X Y Z : K.Obj} {g : K.Hom Z C} {f1 f2 f3 : K.Hom X Y}
        (β : K.TwoHom f2 f3) (α : K.TwoHom f1 f2),
        K.tensTwo (K.id2 g) (K.vcomp β α) =
          K.vcomp (K.tensTwo (K.id2 g) β) (K.tensTwo (K.id2 g) α) := by
      intro X Y Z g f1 f2 f3 β α
      rw [← K.tensTwo_vcomp, K.id2_vcomp]
    have hteqL : ∀ {X Y Z : K.Obj} {f1 f2 : K.Hom X Y} (h : f1 = f2) (g : K.Hom Z C),
        K.tensTwo (K.id2 g) (eqToTwo h) = eqToTwo (congrArg (K.tensHom g) h) := by
      intro X Y Z f1 f2 h g; subst h; rw [qd, K.tensTwo_id2, qd]
    simp only [hsplitL, hteqL, K.rwhisker_vcomp, qG]
    rw [qW (K.comp1_id1 ι) (K.rwhisker algC.unitL.hom _),
      qW (K.comp1_id1 ι) (K.lwhisker algC.m _),
      qW (K.comp1_id1 ι) (K.rwhisker pm.hom _)]
    simp only [K.rwhisker_vcomp, qG, K.vcomp_assoc, qB, qA]
  -- 3. Expand the LHS bottom part: lwhisker ι (rwhisker assoc.hom ((1⊗uD)⊗1))
  have hL_bot : K.lwhisker ι (K.rwhisker (qx algC ι ff mD pm).hom
      (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))) =
      K.vcomp (eqToTwo (by simp only [K.comp1_assoc]))
        (K.vcomp (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))
          (K.vcomp (eqToTwo (by
            simp only [K.comp1_assoc]
            congr 1
            rw [← K.comp1_assoc (K.tensHom ι ι) (K.tensHom (K.id1 D) mD),
              K.tensHom_comp1, K.comp1_id1]))
            (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv)
                (K.comp1 (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D)))))
              (K.vcomp (eqToTwo (by
                simp only [K.comp1_assoc]
                congr 1
                rw [← K.comp1_assoc (K.α C C C), K.α_nat1 ι ι ι,
                  K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) algC.m) (K.tensHom ι (K.tensHom ι ι)),
                  K.tensHom_comp1, K.id1_comp1]))
                (K.vcomp (K.rwhisker algC.assoc.hom
                    (K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))
                  (K.vcomp (eqToTwo (by
                    simp only [K.comp1_assoc]
                    congr 1
                    rw [← K.comp1_assoc (K.tensHom algC.m (K.id1 C)) (K.tensHom (K.tensHom ι ι) ι),
                      K.tensHom_comp1 algC.m (K.tensHom ι ι) (K.id1 C) ι, K.id1_comp1]))
                    (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 ι))
                        (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))
                      (K.vcomp (eqToTwo (by
                        simp only [K.comp1_assoc]
                        congr 1
                        rw [← K.comp1_assoc (K.tensHom ι ι), K.tensHom_comp1, K.comp1_id1]))
                        (K.vcomp (K.rwhisker pm.hom (K.comp1 (K.tensHom mD (K.id1 D)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))
                          (eqToTwo (by simp only [K.comp1_assoc]))))))))))) := by
    rw [qf]
    have ha : K.lwhisker ι (qx algC ι ff mD pm).hom =
        (qp algC ι mD pm).hom := ff.lwhisker_reflect _
    rw [ha]
    dsimp only [qp, qH, qI, qU, qX,
      qj, qr, zL]
    simp only [K.rwhisker_vcomp, qG]
    rw [qc pm.inv _ _,
      qZ algC.m _ _,
      qc (K.tensTwo (K.id2 ι) pm.inv) _ _,
      qc algC.assoc.hom _ _,
      qZ algC.m _ _,
      qc pm.hom _ _]
    simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
  -- Now substitute hconj, hR_inner, hL_top_inner, hL_bot into both sides
  rw [hconj, hconj, hR_inner, hL_top_inner, hL_bot]
  simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
  -- Step A: On LHS, cancel the adjacent pm.hom and pm.inv between hconj and hL_bot!
  have heq_pm1 : K.comp1 (K.tensHom (K.id1 D) (K.comp1 mD (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D) =
      K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D)) := by
    rw [K.comp1_assoc (K.tensHom (K.id1 D) mD), K.α_nat1 (K.id1 D) uD (K.id1 D),
      ← K.comp1_assoc (K.tensHom (K.id1 D) mD) (K.tensHom (K.id1 D) (K.tensHom uD (K.id1 D))),
      K.tensHom_comp1, K.id1_comp1]
  have hcancel_pm1 : K.vcomp
      (K.rwhisker pm.hom (K.comp1 (K.tensHom (K.id1 D) (K.comp1 mD (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D)))
      (K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) heq_pm1.symm))
        (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))) =
      eqToTwo (congrArg (K.comp1 (K.comp1 algC.m (K.tensHom ι ι))) heq_pm1.symm) := by
    rw [qL pm.hom heq_pm1]
    simp only [K.vcomp_assoc, qA]
    rw [ql, K.id2_vcomp, ← K.rwhisker_vcomp, pm.hom_inv, K.rwhisker_id2, K.vcomp_id2]
  -- Step B: On LHS, cancel (1_ι ⊗ pm.hom) and (1_ι ⊗ pm.inv) inside lwhisker algC.m!
  have hαu : K.comp1 (K.tensHom (K.id1 D) (K.tensHom uD (K.id1 D))) (K.α D K.tensUnit D) =
      K.comp1 (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D)) :=
    (K.α_nat1 (K.id1 D) uD (K.id1 D)).symm
  have heq_pm2_L : K.comp1 (K.tensHom ι (K.comp1 ι mD)) (K.comp1 (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))) =
      K.comp1 (K.tensHom ι (K.comp1 (K.comp1 ι mD) (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D) := by
    rw [← hαu, ← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]
  have heq_pm2_R : K.comp1 (K.tensHom ι (K.comp1 algC.m (K.tensHom ι ι))) (K.comp1 (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))) =
      K.comp1 (K.tensHom ι (K.comp1 (K.comp1 algC.m (K.tensHom ι ι)) (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D) := by
    rw [← hαu, ← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]
  have hcancel_pm2 : K.vcomp
      (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker pm.hom (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D)))
      (K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) heq_pm2_L))
        (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv)
          (K.comp1 (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D)))))) =
      eqToTwo (congrArg (K.comp1 algC.m) heq_pm2_R) := by
    have h1 : K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker pm.hom (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D) =
        K.vcomp (eqToTwo (by rw [← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]))
          (K.vcomp (K.rwhisker (K.tensTwo (K.id2 ι) pm.hom)
              (K.comp1 (K.tensHom (K.id1 D) (K.tensHom uD (K.id1 D))) (K.α D K.tensUnit D)))
            (eqToTwo (by rw [← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]))) := by
      have h2 := qo (K.tensTwo (K.id2 ι) pm.hom) (K.tensHom (K.id1 D) (K.tensHom uD (K.id1 D))) (K.α D K.tensUnit D)
      rw [qa, K.rwhisker_id2, qW (K.comp1_id1 ι) (K.rwhisker pm.hom _)] at h2
      simp only [K.rwhisker_vcomp, qG, K.vcomp_assoc, qB, qA] at h2
      have h3 := (qF _ _ _).mp h2.symm
      have h4 := (qM _ _ _).mp h3
      simpa only [K.vcomp_assoc, qB, qA] using h4
    rw [h1, qL (K.tensTwo (K.id2 ι) pm.hom) hαu]
    simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
    rw [ql, K.id2_vcomp,
      ← K.lwhisker_vcomp, ← K.rwhisker_vcomp, ← K.tensTwo_vcomp, K.id2_vcomp, pm.hom_inv,
      K.tensTwo_id2, K.rwhisker_id2, K.lwhisker_id2, K.vcomp_id2]
  -- Actually let's use `calc` or `rw` directly with `← K.vcomp_assoc`!
  -- First, normalize the outer pm.inv and pm.hom on both sides so we can strip them!
  have houter_top : K.rwhisker pm.inv (K.comp1 (K.tensHom (K.id1 D) (K.lu D)) (K.α D K.tensUnit D)) =
      K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) (K.triangle1 D D).symm))
        (K.vcomp (K.rwhisker pm.inv (K.tensHom (K.ρ D) (K.id1 D)))
          (eqToTwo (congrArg (K.comp1 (K.comp1 algC.m (K.tensHom ι ι))) (K.triangle1 D D)))) :=
    qL pm.inv (K.triangle1 D D)
  have houter_bot : K.rwhisker pm.hom (K.comp1 (K.tensHom mD (K.id1 D)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))) =
      K.vcomp (eqToTwo (by rw [K.tensHom_comp1, K.id1_comp1]))
        (K.vcomp (K.rwhisker pm.hom (K.tensHom (K.comp1 mD (K.tensHom (K.id1 D) uD)) (K.id1 D)))
          (eqToTwo (by rw [K.tensHom_comp1, K.id1_comp1]))) :=
    qL pm.hom (by rw [K.tensHom_comp1, K.id1_comp1])
  -- Also rewrite the bottom `lwhisker algC.m (rwhisker (tensTwo pm.hom (id2 ι)) ((1⊗uD)⊗1))` to match RHS's `lwhisker algC.m (tensTwo (rwhisker pm.hom (1⊗uD)) (id2 ι))`
  have hbot_pm : K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D)) =
      K.vcomp (eqToTwo (by rw [K.tensHom_comp1, K.comp1_id1]))
        (K.vcomp (K.tensTwo (K.rwhisker pm.hom (K.tensHom (K.id1 D) uD)) (K.id2 ι))
          (eqToTwo (by rw [K.tensHom_comp1, K.comp1_id1]))) := by
    rw [qa, K.rwhisker_id2, qS (K.rwhisker pm.hom _) (K.comp1_id1 ι)]
    simp only [K.vcomp_assoc, qB, qA]
  -- Now the core! Push `(1_ι ⊗ (algC.m ◁ (pu.hom ⊗ 1_ι))) ▷ α` past `algC.assoc.hom ▷ ((ι⊗ι)⊗ι) ▷ ((1⊗uD)⊗1)`!
  -- Wait: use `algC.triangle` directly!
  have htriC := congrArg (fun σ => K.rwhisker σ (K.tensHom (K.tensHom ι (K.id1 K.tensUnit)) ι)) algC.triangle
  simp only [K.rwhisker_vcomp, qG] at htriC
  -- Interchange `algC.assoc.hom` with `tensTwo (tensTwo (id2 ι) pu.hom) (id2 ι)`!
  have hint_pu_e1 :
      K.comp1 (K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
        (K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))) =
      K.comp1 algC.m (K.comp1 (K.tensHom ι (K.comp1 algC.m (K.tensHom (K.comp1 ι uD) ι))) (K.α D K.tensUnit D)) := by
    simp only [K.comp1_assoc]
    congr 1
    rw [← K.comp1_assoc (K.α C C C), K.α_nat1 ι ι ι, K.comp1_assoc, ← hαu,
      ← K.comp1_assoc (K.tensHom ι (K.tensHom ι ι)), K.tensHom_comp1, K.comp1_id1,
      K.tensHom_comp1, K.comp1_id1, ← K.comp1_assoc (K.tensHom (K.id1 C) algC.m),
      K.tensHom_comp1, K.id1_comp1]
  have hint_pu_e2 :
      K.comp1 (K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
        (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.u) (K.id1 C))
          (K.tensHom (K.tensHom ι (K.id1 K.tensUnit)) ι)) =
      K.comp1 algC.m (K.comp1 (K.tensHom ι (K.comp1 algC.m (K.tensHom algC.u ι))) (K.α D K.tensUnit D)) := by
    simp only [K.comp1_assoc]
    congr 1
    rw [← K.comp1_assoc (K.α C C C), K.α_nat1 (K.id1 C) algC.u (K.id1 C),
      K.comp1_assoc, K.α_nat1 ι (K.id1 K.tensUnit) ι,
      ← K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom algC.u (K.id1 C))),
      K.tensHom_comp1, K.id1_comp1, K.tensHom_comp1, K.comp1_id1, K.id1_comp1,
      ← K.comp1_assoc (K.tensHom (K.id1 C) algC.m), K.tensHom_comp1, K.id1_comp1]
  have hint_pu_e3 :
      K.comp1 algC.m (K.tensHom (K.comp1 algC.m (K.tensHom ι algC.u)) ι) =
      K.comp1 (K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
        (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.u) (K.id1 C))
          (K.tensHom (K.tensHom ι (K.id1 K.tensUnit)) ι)) := by
    rw [K.comp1_assoc, K.tensHom_comp1, K.tensHom_comp1, K.id1_comp1,
      K.tensHom_comp1, K.id1_comp1, K.comp1_id1]
  have hint_pu_e4 :
      K.comp1 (K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
        (K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))) =
      K.comp1 algC.m (K.tensHom (K.comp1 algC.m (K.tensHom ι (K.comp1 ι uD))) ι) := by
    rw [K.comp1_assoc, K.tensHom_comp1, K.tensHom_comp1, K.comp1_id1,
      K.tensHom_comp1, K.id1_comp1, K.comp1_id1]
  have hint_pu : K.vcomp
      (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo pu.hom (K.id2 ι)))) (K.α D K.tensUnit D)))
      (K.vcomp (eqToTwo hint_pu_e1)
        (K.rwhisker algC.assoc.hom (K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))) =
      K.vcomp (eqToTwo hint_pu_e2)
        (K.vcomp (K.rwhisker algC.assoc.hom (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.u) (K.id1 C))
            (K.tensHom (K.tensHom ι (K.id1 K.tensUnit)) ι)))
          (K.vcomp (eqToTwo hint_pu_e3)
            (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pu.hom)) (K.id2 ι)))
              (eqToTwo hint_pu_e4)))) := by
    have hi := K.interchange algC.assoc.hom (K.tensTwo (K.tensTwo (K.id2 ι) pu.hom) (K.id2 ι))
    have hhiL : K.lwhisker (K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
        (K.tensTwo (K.tensTwo (K.id2 ι) pu.hom) (K.id2 ι)) =
        K.vcomp (eqToTwo (by
            rw [K.comp1_assoc algC.m, K.comp1_assoc (K.tensHom (K.id1 C) algC.m),
              K.α_nat1 ι algC.u ι,
              ← K.comp1_assoc (K.tensHom (K.id1 C) algC.m), K.tensHom_comp1, K.id1_comp1]))
          (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo pu.hom (K.id2 ι)))) (K.α D K.tensUnit D)))
            (eqToTwo (by
              rw [K.comp1_assoc algC.m, K.comp1_assoc (K.tensHom (K.id1 C) algC.m),
                K.α_nat1 ι (K.comp1 ι uD) ι,
                ← K.comp1_assoc (K.tensHom (K.id1 C) algC.m), K.tensHom_comp1, K.id1_comp1]))) := by
      rw [qT, qT]
      have hα := (qF (K.α_nat1 ι algC.u ι) _ _).mp (α_nat2_slide (K.id2 ι) pu.hom (K.id2 ι))
      rw [hα]
      simp only [K.lwhisker_vcomp, qC]
      rw [qf (K.tensHom (K.id1 C) algC.m) _ _, qb,
        K.lwhisker_id2, qW (K.id1_comp1 ι) (K.lwhisker algC.m _)]
      simp only [K.rwhisker_vcomp, qG, K.lwhisker_vcomp, qC,
        K.vcomp_assoc, qB, qA]
    have hhiR : K.lwhisker (K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
        (K.tensTwo (K.tensTwo (K.id2 ι) pu.hom) (K.id2 ι)) =
        K.vcomp (eqToTwo (by
            rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]))
          (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pu.hom)) (K.id2 ι)))
            (eqToTwo (by
              rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]))) := by
      rw [qT, qb, K.lwhisker_id2,
        qS (K.lwhisker algC.m _) (K.id1_comp1 ι)]
      simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
    rw [hhiL, hhiR] at hi
    rw [qL algC.assoc.hom (show K.tensHom (K.tensHom ι (K.comp1 ι uD)) ι =
        K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D)) by
          rw [K.tensHom_comp1, K.tensHom_comp1, K.comp1_id1]),
      qL algC.assoc.hom (show K.tensHom (K.tensHom ι algC.u) ι =
        K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.u) (K.id1 C))
          (K.tensHom (K.tensHom ι (K.id1 K.tensUnit)) ι) by
          rw [K.tensHom_comp1, K.tensHom_comp1, K.id1_comp1, K.comp1_id1])] at hi
    simp only [K.vcomp_assoc, qA] at hi
    have hres := (qF _ _ _).mp hi
    rw [← K.vcomp_assoc (K.lwhisker algC.m _),
      ← K.vcomp_assoc (K.vcomp (K.lwhisker algC.m _) _)] at hres
    have hres2 := (qM _ _ _).mp hres
    simpa only [K.vcomp_assoc, qB, qA] using hres2
  -- Now also relate the two unitor terms in htriC to our terms!
  have huL_match : K.rwhisker (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) algC.unitL.hom) (K.α C K.tensUnit C)))
      (K.tensHom (K.tensHom ι (K.id1 K.tensUnit)) ι) =
      K.vcomp (eqToTwo (by
          rw [K.comp1_assoc algC.m, K.comp1_assoc (K.tensHom (K.id1 C) (K.lu C)),
            K.α_nat1 ι (K.id1 K.tensUnit) ι,
            ← K.comp1_assoc (K.tensHom (K.id1 C) (K.lu C)), K.tensHom_comp1, K.id1_comp1,
            K.lu_nat1 ι, ← K.comp1_id1 ι, ← K.tensHom_comp1, K.comp1_id1]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker algC.unitL.hom (K.tensHom (K.id1 K.tensUnit) ι))) (K.α D K.tensUnit D)))
          (eqToTwo (by
            rw [K.comp1_assoc algC.m, K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 algC.m (K.tensHom algC.u (K.id1 C)))),
              K.α_nat1 ι (K.id1 K.tensUnit) ι,
              ← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 algC.m (K.tensHom algC.u (K.id1 C)))),
              K.tensHom_comp1, K.id1_comp1]))) := by
    rw [qZ, qc,
      qL (K.tensTwo (K.id2 (K.id1 C)) algC.unitL.hom) (K.α_nat1 ι (K.id1 K.tensUnit) ι),
      qo, qa, K.rwhisker_id2,
      qW (K.id1_comp1 ι) (K.rwhisker algC.unitL.hom _)]
    simp only [K.rwhisker_vcomp, qG, K.lwhisker_vcomp, qC,
      K.vcomp_assoc, qB, qA]
  have huR_match : K.rwhisker (K.lwhisker algC.m (K.tensTwo algC.unitR.hom (K.id2 (K.id1 C))))
      (K.tensHom (K.tensHom ι (K.id1 K.tensUnit)) ι) =
      K.vcomp (eqToTwo (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.ρ_nat1 ι]))
        (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.rwhisker algC.unitR.hom (K.tensHom ι (K.id1 K.tensUnit))) (K.id2 ι)))
          (eqToTwo (by
            rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]))) := by
    rw [qZ, qa, K.rwhisker_id2,
      qS (K.rwhisker algC.unitR.hom _) (K.id1_comp1 ι)]
    simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
  rw [huL_match, huR_match, qc algC.assoc.hom _ _] at htriC
  simp only [K.vcomp_assoc, qB, qA] at htriC
  -- Put everything together!
  -- On LHS: rewrite houter_top, houter_bot, hbot_pm, cancel hcancel_pm1, hcancel_pm2, apply hint_pu, then htriC!
  rw [houter_top, houter_bot, hbot_pm]
  simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
  -- Cancel pm1
  -- Use associative regrouping to apply hcancel_pm1, hcancel_pm2, hint_pu, htriC
  -- Specifically, apply hcancel_pm1 inside LHS:
  have hcancel_pm1_rest : ∀ {h_start : K.Hom (K.tensObj (K.tensObj D K.tensUnit) D) C}
      (rest : K.TwoHom h_start (K.comp1 (K.comp1 algC.m (K.tensHom ι ι))
        (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))
          (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))),
      K.vcomp
        (K.rwhisker pm.hom (K.comp1 (K.tensHom (K.id1 D) (K.comp1 mD (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D)))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) heq_pm1.symm))
          (K.vcomp (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))
            rest)) =
      K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 algC.m (K.tensHom ι ι))) heq_pm1.symm)) rest := by
    intro h_start rest
    have h := congrArg (fun x => K.vcomp x rest) hcancel_pm1
    simpa only [K.vcomp_assoc, qB, qA] using h
  have hcancel_pm2_rest : ∀ {h_start : K.Hom (K.tensObj (K.tensObj D K.tensUnit) D) C}
      (rest : K.TwoHom h_start (K.comp1 algC.m
        (K.comp1 (K.tensHom ι (K.comp1 algC.m (K.tensHom ι ι)))
          (K.comp1 (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D)))))),
      K.vcomp
        (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker pm.hom (K.tensHom uD (K.id1 D)))) (K.α D K.tensUnit D)))
        (K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) heq_pm2_L))
          (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv)
            (K.comp1 (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D)))))
            rest)) =
      K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) (by rw [heq_pm2_R, K.comp1_assoc algC.m]))) rest := by
    intro h_start rest
    have h := congrArg (fun x => K.vcomp x rest) hcancel_pm2
    simpa only [K.vcomp_assoc, qB, qA] using h
  have hmid :
      K.vcomp
        (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker algC.unitL.hom (K.tensHom (K.id1 K.tensUnit) ι))) (K.α D K.tensUnit D)))
        (K.vcomp (eqToTwo (by
            rw [K.comp1_assoc algC.m, K.tensHom_comp1, K.comp1_id1, K.id1_comp1]))
          (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo pu.hom (K.id2 ι)))) (K.α D K.tensUnit D)))
            (K.vcomp (eqToTwo hint_pu_e1)
              (K.rwhisker algC.assoc.hom (K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))))) =
      K.vcomp (eqToTwo (by
          rw [K.lu_nat1 ι, K.ρ_nat1 ι]
          congr 1
          calc K.tensHom (K.comp1 ι (K.ρ D)) ι
              = K.tensHom (K.comp1 ι (K.ρ D)) (K.comp1 ι (K.id1 D)) := by rw [K.comp1_id1]
            _ = K.comp1 (K.tensHom ι ι) (K.tensHom (K.ρ D) (K.id1 D)) := (K.tensHom_comp1 _ _ _ _).symm
            _ = K.comp1 (K.tensHom ι ι) (K.comp1 (K.tensHom (K.id1 D) (K.lu D)) (K.α D K.tensUnit D)) := by rw [K.triangle1 D D]
            _ = K.comp1 (K.tensHom ι (K.comp1 ι (K.lu D))) (K.α D K.tensUnit D) := by
                rw [← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]))
        (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.rwhisker algC.unitR.hom (K.tensHom ι (K.id1 K.tensUnit))) (K.id2 ι)))
          (K.vcomp (eqToTwo (by
              rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.comp1_id1]))
            (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pu.hom)) (K.id2 ι)))
              (eqToTwo hint_pu_e4)))) := by
    rw [hint_pu]
    simp only [qA]
    have htriC' := (qF _ _ _).mp htriC
    rw [← K.vcomp_assoc (K.lwhisker algC.m _),
      ← K.vcomp_assoc (K.vcomp (K.lwhisker algC.m _) _)] at htriC'
    have htriC2 := (qM _ _ _).mp htriC'
    have htriC'' := congrArg (fun x => K.vcomp x
      (K.vcomp (eqToTwo hint_pu_e3)
        (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pu.hom)) (K.id2 ι)))
          (eqToTwo hint_pu_e4)))) htriC2
    simpa only [K.vcomp_assoc, qB, qA] using htriC''
  have hmid_rest : ∀ {h_start : K.Hom (K.tensObj (K.tensObj D K.tensUnit) D) C}
      (rest : K.TwoHom h_start (K.comp1 (K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
        (K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))),
      K.vcomp
        (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker algC.unitL.hom (K.tensHom (K.id1 K.tensUnit) ι))) (K.α D K.tensUnit D)))
        (K.vcomp (eqToTwo (by
            rw [K.comp1_assoc algC.m, K.tensHom_comp1, K.comp1_id1, K.id1_comp1]))
          (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo pu.hom (K.id2 ι)))) (K.α D K.tensUnit D)))
            (K.vcomp (eqToTwo hint_pu_e1)
              (K.vcomp (K.rwhisker algC.assoc.hom (K.comp1 (K.tensHom (K.tensHom ι ι) ι) (K.tensHom (K.tensHom (K.id1 D) uD) (K.id1 D))))
                rest)))) =
      K.vcomp (eqToTwo (by
          rw [K.lu_nat1 ι, K.ρ_nat1 ι]
          congr 1
          calc K.tensHom (K.comp1 ι (K.ρ D)) ι
              = K.tensHom (K.comp1 ι (K.ρ D)) (K.comp1 ι (K.id1 D)) := by rw [K.comp1_id1]
            _ = K.comp1 (K.tensHom ι ι) (K.tensHom (K.ρ D) (K.id1 D)) := (K.tensHom_comp1 _ _ _ _).symm
            _ = K.comp1 (K.tensHom ι ι) (K.comp1 (K.tensHom (K.id1 D) (K.lu D)) (K.α D K.tensUnit D)) := by rw [K.triangle1 D D]
            _ = K.comp1 (K.tensHom ι (K.comp1 ι (K.lu D))) (K.α D K.tensUnit D) := by
                rw [← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]))
        (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.rwhisker algC.unitR.hom (K.tensHom ι (K.id1 K.tensUnit))) (K.id2 ι)))
          (K.vcomp (eqToTwo (by
              rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.comp1_id1]))
            (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pu.hom)) (K.id2 ι)))
              (K.vcomp (eqToTwo hint_pu_e4) rest)))) := by
    intro h_start rest
    have h := congrArg (fun x => K.vcomp x rest) hmid
    simpa only [K.vcomp_assoc, qB, qA] using h
  rw [hcancel_pm1_rest]
  simp only [qA]
  rw [hcancel_pm2_rest]
  simp only [qA]
  rw [hmid_rest]
  simp only [qA]

private lemma qD {K : MonoidalTwoCat}
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ W : K.Obj}
    (g₁ : K.Hom Y₁ Z₁) (g₂ : K.Hom Y₂ Z₂)
    (f₁ : K.Hom X₁ Y₁) (f₂ : K.Hom X₂ Y₂)
    (h : K.Hom W (K.tensObj X₁ X₂)) :
    K.comp1 (K.tensHom g₁ g₂) (K.comp1 (K.tensHom f₁ f₂) h) =
    K.comp1 (K.tensHom (K.comp1 g₁ f₁) (K.comp1 g₂ f₂)) h := by
  rw [← K.comp1_assoc, K.tensHom_comp1]

private lemma comp1_α_nat1_assoc {K : MonoidalTwoCat}
    {X Y Z X' Y' Z' W : K.Obj}
    (f : K.Hom X X') (g : K.Hom Y Y') (h : K.Hom Z Z')
    (k : K.Hom W (K.tensObj (K.tensObj X Y) Z)) :
    K.comp1 (K.α X' Y' Z') (K.comp1 (K.tensHom (K.tensHom f g) h) k) =
    K.comp1 (K.tensHom f (K.tensHom g h)) (K.comp1 (K.α X Y Z) k) := by
  rw [← K.comp1_assoc, K.α_nat1, K.comp1_assoc]

private lemma comp1_pentagon1_assoc {K : MonoidalTwoCat} {W X Y Z V : K.Obj}
    (k : K.Hom V (K.tensObj (K.tensObj (K.tensObj W X) Y) Z)) :
    K.comp1 (K.tensHom (K.id1 W) (K.α X Y Z))
      (K.comp1 (K.α W (K.tensObj X Y) Z) (K.comp1 (K.tensHom (K.α W X Y) (K.id1 Z)) k)) =
    K.comp1 (K.α W X (K.tensObj Y Z)) (K.comp1 (K.α (K.tensObj W X) Y Z) k) := by
  rw [← K.comp1_assoc (K.α W (K.tensObj X Y) Z), ← K.comp1_assoc (K.tensHom (K.id1 W) (K.α X Y Z)),
    K.pentagon1, K.comp1_assoc]

private lemma comp1_α_nat1_id_left_assoc {K : MonoidalTwoCat} {X Y Z Z' W : K.Obj}
    (h : K.Hom Z Z') (k : K.Hom W (K.tensObj (K.tensObj X Y) Z)) :
    K.comp1 (K.α X Y Z') (K.comp1 (K.tensHom (K.id1 (K.tensObj X Y)) h) k) =
    K.comp1 (K.tensHom (K.id1 X) (K.tensHom (K.id1 Y) h)) (K.comp1 (K.α X Y Z) k) := by
  rw [← K.tensHom_id1 X Y, comp1_α_nat1_assoc]

private lemma tensHom_comp1_α_left {K : MonoidalTwoCat} {A B X Y Z W : K.Obj}
    (f : K.Hom (K.tensObj X (K.tensObj Y Z)) A) (g : K.Hom W B) :
    K.tensHom (K.comp1 f (K.α X Y Z)) g =
    K.comp1 (K.tensHom f g) (K.tensHom (K.α X Y Z) (K.id1 W)) := by
  rw [K.tensHom_comp1, K.comp1_id1]

private lemma tensHom_comp1_α_right {K : MonoidalTwoCat} {A B X Y Z W : K.Obj}
    (f : K.Hom W A) (g : K.Hom (K.tensObj X (K.tensObj Y Z)) B) :
    K.tensHom f (K.comp1 g (K.α X Y Z)) =
    K.comp1 (K.tensHom f g) (K.tensHom (K.id1 W) (K.α X Y Z)) := by
  rw [K.tensHom_comp1, K.comp1_id1]

private lemma tensHom_comp1_comp1_α_right {K : MonoidalTwoCat} {A B C' X Y Z W : K.Obj}
    (f : K.Hom W A) (g₁ : K.Hom B C') (g₂ : K.Hom (K.tensObj X (K.tensObj Y Z)) B) :
    K.tensHom f (K.comp1 g₁ (K.comp1 g₂ (K.α X Y Z))) =
    K.comp1 (K.tensHom f (K.comp1 g₁ g₂)) (K.tensHom (K.id1 W) (K.α X Y Z)) := by
  rw [K.tensHom_comp1, K.comp1_id1, K.comp1_assoc]

private lemma zh {K : MonoidalTwoCat} {A B : K.Obj} {f₁ f₂ : K.Hom A B}
    (α : K.TwoHom f₁ f₂) :
    K.lwhisker (K.id1 B) α =
    K.vcomp (eqToTwo (K.id1_comp1 f₂).symm) (K.vcomp α (eqToTwo (K.id1_comp1 f₁))) := by
  exact (qF (K.id1_comp1 f₂) _ _).mp (K.lwhisker_id1 α)

private lemma zg {K : MonoidalTwoCat} {A B : K.Obj} {g₁ g₂ : K.Hom A B}
    (β : K.TwoHom g₁ g₂) :
    K.rwhisker β (K.id1 A) =
    K.vcomp (eqToTwo (K.comp1_id1 g₂).symm) (K.vcomp β (eqToTwo (K.comp1_id1 g₁))) := by
  exact (qF (K.comp1_id1 g₂) _ _).mp (K.rwhisker_id1 β)

private lemma α_nat2_lwhisker_eq {K : MonoidalTwoCat} {A B C A' B' C' : K.Obj}
    {f1 f2 : K.Hom A A'} {g1 g2 : K.Hom B B'} {h1 h2 : K.Hom C C'}
    (σ : K.TwoHom f1 f2) (τ : K.TwoHom g1 g2) (υ : K.TwoHom h1 h2) :
    K.lwhisker (K.α A' B' C') (K.tensTwo (K.tensTwo σ τ) υ) =
      K.vcomp (eqToTwo (K.α_nat1 f2 g2 h2).symm)
        (K.vcomp (K.rwhisker (K.tensTwo σ (K.tensTwo τ υ)) (K.α A B C))
          (eqToTwo (K.α_nat1 f1 g1 h1))) := by
  exact (qF (K.α_nat1 f2 g2 h2) _ _).mp (α_nat2_slide σ τ υ)

private lemma zF {K : MonoidalTwoCat} {X₁ Y₁ X₂ Y₂ : K.Obj}
    (f : K.Hom X₁ Y₁) {g₁ g₂ g₃ : K.Hom X₂ Y₂}
    (τ : K.TwoHom g₂ g₃) (σ : K.TwoHom g₁ g₂) :
    K.tensTwo (K.id2 f) (K.vcomp τ σ) =
    K.vcomp (K.tensTwo (K.id2 f) τ) (K.tensTwo (K.id2 f) σ) := by
  rw [← K.tensTwo_vcomp, K.id2_vcomp]

private lemma zB {K : MonoidalTwoCat} {X₁ Y₁ X₂ Y₂ : K.Obj}
    {g₁ g₂ g₃ : K.Hom X₁ Y₁} (τ : K.TwoHom g₂ g₃) (σ : K.TwoHom g₁ g₂)
    (f : K.Hom X₂ Y₂) :
    K.tensTwo (K.vcomp τ σ) (K.id2 f) =
    K.vcomp (K.tensTwo τ (K.id2 f)) (K.tensTwo σ (K.id2 f)) := by
  rw [← K.tensTwo_vcomp, K.id2_vcomp]

private lemma qz {K : MonoidalTwoCat} {X₁ Y₁ X₂ Y₂ : K.Obj}
    (f : K.Hom X₁ Y₁) {g₁ g₂ : K.Hom X₂ Y₂} (h : g₁ = g₂) :
    K.tensTwo (K.id2 f) (eqToTwo h) = eqToTwo (congrArg (K.tensHom f) h) := by
  subst h
  exact K.tensTwo_id2 f g₁

private lemma qy {K : MonoidalTwoCat} {X₁ Y₁ X₂ Y₂ : K.Obj}
    {g₁ g₂ : K.Hom X₁ Y₁} (h : g₁ = g₂) (f : K.Hom X₂ Y₂) :
    K.tensTwo (eqToTwo h) (K.id2 f) = eqToTwo (congrArg (fun x => K.tensHom x f) h) := by
  subst h
  exact K.tensTwo_id2 g₁ f

section AlgDPentagonHom1

private lemma algD_pent_hint_mid_cancel {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (mD : K.Hom (K.tensObj D D) D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι))) :
    let ι2 : K.Hom (K.tensObj D D) (K.tensObj C C) := K.tensHom ι ι
    let ι3 : K.Hom (K.tensObj (K.tensObj D D) D) (K.tensObj (K.tensObj C C) C) := K.tensHom ι2 ι
    let ι4 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj (K.tensObj C C) C) C) := K.tensHom ι3 ι
    let α_top : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj D (K.tensObj (K.tensObj D D) D)) :=
      K.comp1 (K.α D (K.tensObj D D) D) (K.tensHom (K.α D D D) (K.id1 D))
    let g_L2 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.comp1 (K.tensHom (K.tensHom (K.id1 D) mD) (K.id1 D)) (K.tensHom (K.α D D D) (K.id1 D))
    let _g_R1 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.comp1 (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD) (K.α (K.tensObj D D) D D)
    let _g_R2 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D)
    ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
    (rest : K.TwoHom h_start (K.comp1 algC.m (K.tensHom (K.comp1 algC.m (K.comp1 (K.tensHom ι (K.comp1 algC.m ι2)) (K.α D D D))) ι))),
    K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo pm.hom (K.id2 ι)))) α_top))
      (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1, qD]; rw [tensHom_comp1_α_left]; simp only [comp1_α_nat1_assoc]; simp +zetaDelta only [K.id1_comp1, qD]))
        (K.vcomp (K.rwhisker algC.assoc.hom (K.comp1 ι3 g_L2))
          (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1, qD]))
            (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.α D D D))) (K.id2 ι)))
              rest)))) =
    K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1, qD, K.α_nat1]; rw [tensHom_comp1_α_left]; simp only [comp1_α_nat1_assoc]; simp +zetaDelta only [K.id1_comp1, qD]))
      (K.vcomp (K.rwhisker algC.assoc.hom
          (K.comp1 (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))) ι4))
        (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1, qD, K.α_nat1]))
          rest)) := by
  intro ι2 ι3 ι4 α_top g_L2 _g_R1 _g_R2 h_start rest
  have hi := congrArg (fun x => K.rwhisker x (K.tensHom (K.α D D D) (K.id1 D)))
    (K.interchange algC.assoc.hom (K.tensTwo (K.tensTwo (K.id2 ι) pm.hom) (K.id2 ι)))
  simp only [K.rwhisker_vcomp, qc] at hi
  -- Rewrite LHS top of hi to (1d)
  have hhiL : K.rwhisker (K.lwhisker (K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
      (K.tensTwo (K.tensTwo (K.id2 ι) pm.hom) (K.id2 ι))) (K.tensHom (K.α D D D) (K.id1 D)) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, K.α_nat1]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo pm.hom (K.id2 ι)))) α_top))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, K.α_nat1]))) := by
    rw [qT, qT, α_nat2_lwhisker_eq (K.id2 ι) pm.hom (K.id2 ι)]
    simp only [K.lwhisker_vcomp, qC, qf]
    rw [qb, K.lwhisker_id2,
      qW (K.id1_comp1 ι) (K.lwhisker algC.m (K.tensTwo pm.hom (K.id2 ι)))]
    simp only [α_top, K.lwhisker_vcomp, qC, K.rwhisker_vcomp, qG,
      qZ, qc, K.vcomp_assoc, qB, qA]
  -- Rewrite RHS bottom of hi to match (3b)'s inverse
  have hhiR : K.rwhisker (K.lwhisker (K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
      (K.tensTwo (K.tensTwo (K.id2 ι) pm.hom) (K.id2 ι))) (K.tensHom (K.α D D D) (K.id1 D)) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1]))
        (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.hom) (K.α D D D))) (K.id2 ι)))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1]))) := by
    rw [qT, qb, K.lwhisker_id2,
      qS _ (K.id1_comp1 ι)]
    simp only [K.lwhisker_vcomp, qC, K.rwhisker_vcomp, qG,
      qZ]
    rw [qa, K.rwhisker_id2,
      qS _ (K.comp1_id1 ι), qZ]
    simp only [zB, qy, K.lwhisker_vcomp, qC,
      K.vcomp_assoc, qB, qA]
  rw [hhiL, hhiR] at hi
  rw [qL algC.assoc.hom (show K.comp1 (K.tensHom (K.tensHom ι (K.comp1 ι mD)) ι) (K.tensHom (K.α D D D) (K.id1 D)) =
        K.comp1 ι3 g_L2 by
          simp +zetaDelta only [K.id1_comp1, K.comp1_id1, K.tensHom_comp1, qD]),
    qL algC.assoc.hom (show K.comp1 (K.tensHom (K.tensHom ι (K.comp1 algC.m ι2)) ι) (K.tensHom (K.α D D D) (K.id1 D)) =
        K.comp1 (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))) ι4 by
          simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1, qD, K.α_nat1])] at hi
  simp only [K.vcomp_assoc, qB, qA] at hi
  have h1 := (qF _ _ _).mp hi
  rw [← K.vcomp_assoc (K.lwhisker algC.m _),
    ← K.vcomp_assoc (K.vcomp (K.lwhisker algC.m _) _)] at h1
  have h2 := (qM _ _ _).mp h1
  -- Compose on the right with (3b) and cancel pm.hom / pm.inv!
  have h3 := congrArg (fun x => K.vcomp x
    (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1, qD]))
      (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.α D D D))) (K.id2 ι)))
        rest))) h2
  simp only [K.vcomp_assoc, qB, qA, ql, K.id2_vcomp] at h3
  have hcancel_pm_mid :
      K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.hom) (K.α D D D))) (K.id2 ι)))
        (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.α D D D))) (K.id2 ι))) =
      K.id2 _ := by
    rw [← K.lwhisker_vcomp, ← K.tensTwo_vcomp, K.id2_vcomp, ← K.lwhisker_vcomp,
      ← K.rwhisker_vcomp, ← K.tensTwo_vcomp, K.id2_vcomp, pm.hom_inv,
      K.tensTwo_id2, K.rwhisker_id2, K.lwhisker_id2, K.tensTwo_id2, K.lwhisker_id2]
  rw [← K.vcomp_assoc (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.hom) (K.α D D D))) (K.id2 ι))),
    hcancel_pm_mid, K.id2_vcomp] at h3
  simpa only [K.vcomp_assoc, qB, qA] using h3

private lemma algD_pent_hint_disj {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (mD : K.Hom (K.tensObj D D) D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι))) :
    let ι2 : K.Hom (K.tensObj D D) (K.tensObj C C) := K.tensHom ι ι
    let ι3 : K.Hom (K.tensObj (K.tensObj D D) D) (K.tensObj (K.tensObj C C) C) := K.tensHom ι2 ι
    let _ι4 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj (K.tensObj C C) C) C) := K.tensHom ι3 ι
    let _α_top : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj D (K.tensObj (K.tensObj D D) D)) :=
      K.comp1 (K.α D (K.tensObj D D) D) (K.tensHom (K.α D D D) (K.id1 D))
    let _g_L2 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.comp1 (K.tensHom (K.tensHom (K.id1 D) mD) (K.id1 D)) (K.tensHom (K.α D D D) (K.id1 D))
    let g_R1 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.comp1 (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD) (K.α (K.tensObj D D) D D)
    let g_R2 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D)
    ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
    (rest : K.TwoHom h_start (K.comp1 algC.m (K.comp1 (K.tensHom ι (K.comp1 algC.m ι2)) (K.comp1 (K.α D D D) g_R2)))),
    K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) g_R1))
      (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD, K.α_nat1]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.comp1 (K.α D D D) g_R2))) rest)) =
    K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD]))
      (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 (K.comp1 algC.m ι2)) pm.inv) (K.α (K.tensObj D D) D D)))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 (K.comp1 algC.m ι2))) (K.α (K.tensObj D D) D D)))
          (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD, K.α_nat1]))
            rest))) := by
  intro ι2 ι3 _ι4 _α_top _g_L2 g_R1 g_R2 h_start rest
  have hL1 : K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) g_R1 =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD]))
        (K.vcomp (K.rwhisker (K.tensTwo pm.hom (K.id2 (K.comp1 ι mD))) (K.α (K.tensObj D D) D D))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD]))) := by
    dsimp only [g_R1]
    rw [qo, qa, K.rwhisker_id2,
      qL pm.hom (K.tensHom_id1 D D), zg]
    simp only [zB, qy, K.rwhisker_vcomp, qG,
      K.vcomp_assoc, qB, qA]
  have hL2 : K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.comp1 (K.α D D D) g_R2) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD, K.α_nat1]))
        (K.vcomp (K.rwhisker (K.tensTwo (K.id2 (K.comp1 ι mD)) pm.inv) (K.α (K.tensObj D D) D D))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD, K.α_nat1]))) := by
    dsimp only [g_R2]
    rw [qL (K.tensTwo (K.id2 ι) pm.inv) (K.α_nat1 mD (K.id1 D) (K.id1 D)),
      qo, qa, K.rwhisker_id2,
      qL pm.inv (K.tensHom_id1 D D), zg]
    simp only [zF, qz, K.rwhisker_vcomp, qG,
      K.vcomp_assoc, qB, qA]
  have hswap : K.vcomp (K.tensTwo pm.hom (K.id2 (K.comp1 ι mD))) (K.tensTwo (K.id2 (K.comp1 ι mD)) pm.inv) =
      K.vcomp (K.tensTwo (K.id2 (K.comp1 algC.m ι2)) pm.inv) (K.tensTwo pm.hom (K.id2 (K.comp1 algC.m ι2))) := by
    rw [← K.tensTwo_vcomp, ← K.tensTwo_vcomp, K.vcomp_id2, K.id2_vcomp, K.id2_vcomp, K.vcomp_id2]
  have hc : K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) g_R1))
      (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD, K.α_nat1]))
        (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.comp1 (K.α D D D) g_R2)))) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 (K.comp1 algC.m ι2)) pm.inv) (K.α (K.tensObj D D) D D)))
          (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 (K.comp1 algC.m ι2))) (K.α (K.tensObj D D) D D)))
            (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_id1, qD, K.α_nat1])))) := by
    rw [hL1, hL2]
    simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qA, ql, K.id2_vcomp]
    rw [← K.vcomp_assoc (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom _) _)),
      ← K.lwhisker_vcomp, ← K.rwhisker_vcomp, hswap, K.rwhisker_vcomp, K.lwhisker_vcomp]
    simp only [K.vcomp_assoc]
  have h := congrArg (fun x => K.vcomp x rest) hc
  simpa only [K.vcomp_assoc, qB, qA] using h

private lemma algD_pent_hint_R1 {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (mD : K.Hom (K.tensObj D D) D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι))) :
    let ι2 : K.Hom (K.tensObj D D) (K.tensObj C C) := K.tensHom ι ι
    let ι3 : K.Hom (K.tensObj (K.tensObj D D) D) (K.tensObj (K.tensObj C C) C) := K.tensHom ι2 ι
    let ι4 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj (K.tensObj C C) C) C) := K.tensHom ι3 ι
    let α_top : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj D (K.tensObj (K.tensObj D D) D)) :=
      K.comp1 (K.α D (K.tensObj D D) D) (K.tensHom (K.α D D D) (K.id1 D))
    let _g_L2 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.comp1 (K.tensHom (K.tensHom (K.id1 D) mD) (K.id1 D)) (K.tensHom (K.α D D D) (K.id1 D))
    let g_R1 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.comp1 (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD) (K.α (K.tensObj D D) D D)
    let _g_R2 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D)
    ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
    (rest : K.TwoHom h_start (K.comp1 algC.m (K.comp1 (K.tensHom (K.comp1 algC.m ι2) (K.comp1 algC.m ι2)) (K.α (K.tensObj D D) D D)))),
    K.vcomp (K.rwhisker algC.assoc.hom (K.comp1 ι3 g_R1))
      (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_id1, qD]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 (K.comp1 algC.m ι2)) pm.inv) (K.α (K.tensObj D D) D D))) rest)) =
    K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_id1, qD, comp1_α_nat1_assoc]; rw [tensHom_comp1_comp1_α_right]; simp only [K.comp1_assoc, K.pentagon1]))
      (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.α D D D)))) α_top))
        (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_id1, qD, K.α_nat1, comp1_α_nat1_assoc]; rw [tensHom_comp1_comp1_α_right]; simp only [K.comp1_assoc, K.pentagon1]))
          (K.vcomp (K.rwhisker algC.assoc.hom
              (K.comp1 (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) algC.m) (K.α (K.tensObj C C) C C)) ι4))
            (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_id1, qD, K.α_nat1]))
              rest)))) := by
  intro ι2 ι3 ι4 α_top _g_L2 g_R1 _g_R2 h_start rest
  have hi := congrArg (fun x => K.rwhisker x (K.α (K.tensObj D D) D D))
    (K.interchange algC.assoc.hom (K.tensTwo (K.tensTwo (K.id2 ι) (K.id2 ι)) pm.inv))
  simp only [K.rwhisker_vcomp, qc] at hi
  have hhiL : K.rwhisker (K.lwhisker (K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
      (K.tensTwo (K.tensTwo (K.id2 ι) (K.id2 ι)) pm.inv)) (K.α (K.tensObj D D) D D) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, K.α_nat1]; rw [tensHom_comp1_comp1_α_right]; simp only [K.comp1_assoc, K.pentagon1]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.α D D D)))) α_top))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, K.α_nat1]; rw [tensHom_comp1_comp1_α_right]; simp only [K.comp1_assoc, K.pentagon1]))) := by
    rw [qT, qT, α_nat2_lwhisker_eq (K.id2 ι) (K.id2 ι) pm.inv]
    simp only [K.lwhisker_vcomp, qC, qf]
    rw [qb, K.lwhisker_id2,
      qW (K.id1_comp1 ι) (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pm.inv))]
    simp only [K.lwhisker_vcomp, qC, K.rwhisker_vcomp, qG,
      qZ, qc]
    rw [qL (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pm.inv))) (K.pentagon1 D D D D).symm,
      qo, qa, K.rwhisker_id2,
      qW (K.comp1_id1 ι), qZ]
    simp only [α_top, zF, qz, K.lwhisker_vcomp, qC,
      K.rwhisker_vcomp, qG, K.vcomp_assoc, qB, qA]
  have hhiR : K.rwhisker (K.lwhisker (K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
      (K.tensTwo (K.tensTwo (K.id2 ι) (K.id2 ι)) pm.inv)) (K.α (K.tensObj D D) D D) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 (K.comp1 algC.m ι2)) pm.inv) (K.α (K.tensObj D D) D D)))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))) := by
    rw [qT, qb, K.tensTwo_id2, K.lwhisker_id2, zh]
    simp only [ι2, zF, qz, K.lwhisker_vcomp, qC,
      K.rwhisker_vcomp, qG, qZ, K.vcomp_assoc, qB,
      qA]
  rw [hhiL, hhiR] at hi
  rw [qL algC.assoc.hom (show K.comp1 (K.tensHom ι2 (K.comp1 ι mD)) (K.α (K.tensObj D D) D D) =
        K.comp1 ι3 g_R1 by
          dsimp only [g_R1, ι3, ι2]
          rw [← K.comp1_assoc, K.tensHom_comp1, K.tensHom_id1, K.comp1_id1]),
    qL algC.assoc.hom (show K.comp1 (K.tensHom ι2 (K.comp1 algC.m ι2)) (K.α (K.tensObj D D) D D) =
        K.comp1 (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) algC.m) (K.α (K.tensObj C C) C C)) ι4 by
          simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_id1, qD, K.α_nat1])] at hi
  simp only [K.vcomp_assoc, qB, qA] at hi
  have hi_sym := hi.symm
  have h1 := (qF _ _ _).mp hi_sym
  rw [← K.vcomp_assoc (K.rwhisker algC.assoc.hom _),
    ← K.vcomp_assoc (K.vcomp (K.rwhisker algC.assoc.hom _) _)] at h1
  have h2 := (qM _ _ _).mp h1
  have h3 := congrArg (fun x => K.vcomp x rest) h2
  simpa only [K.vcomp_assoc, qB, qA] using h3

private lemma algD_pent_hint_R2 {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (mD : K.Hom (K.tensObj D D) D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι))) :
    let ι2 : K.Hom (K.tensObj D D) (K.tensObj C C) := K.tensHom ι ι
    let ι3 : K.Hom (K.tensObj (K.tensObj D D) D) (K.tensObj (K.tensObj C C) C) := K.tensHom ι2 ι
    let ι4 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj (K.tensObj C C) C) C) := K.tensHom ι3 ι
    let _α_top : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj D (K.tensObj (K.tensObj D D) D)) :=
      K.comp1 (K.α D (K.tensObj D D) D) (K.tensHom (K.α D D D) (K.id1 D))
    let _g_L2 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.comp1 (K.tensHom (K.tensHom (K.id1 D) mD) (K.id1 D)) (K.tensHom (K.α D D D) (K.id1 D))
    let _g_R1 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.comp1 (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD) (K.α (K.tensObj D D) D D)
    let g_R2 : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) (K.tensObj (K.tensObj D D) D) :=
      K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D)
    ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
    (rest : K.TwoHom h_start (K.comp1 (K.comp1 algC.m (K.tensHom algC.m (K.id1 C))) (K.comp1 ι3 g_R2))),
    K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 (K.comp1 algC.m ι2))) (K.α (K.tensObj D D) D D)))
      (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1, qD, K.α_nat1]))
        (K.vcomp (K.rwhisker algC.assoc.hom (K.comp1 ι3 g_R2)) rest)) =
    K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1, qD, K.α_nat1]))
      (K.vcomp (K.rwhisker algC.assoc.hom (K.comp1 (K.tensHom (K.tensHom algC.m (K.id1 C)) (K.id1 C)) ι4))
        (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))
          (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.tensTwo pm.hom (K.id2 ι))) (K.id2 ι)))
            (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1]))
              rest)))) := by
  intro ι2 ι3 ι4 _α_top _g_L2 _g_R1 g_R2 h_start rest
  have hi := K.interchange algC.assoc.hom (K.tensTwo (K.tensTwo pm.hom (K.id2 ι)) (K.id2 ι))
  have hhiL : K.lwhisker (K.comp1 algC.m (K.comp1 (K.tensHom (K.id1 C) algC.m) (K.α C C C)))
      (K.tensTwo (K.tensTwo pm.hom (K.id2 ι)) (K.id2 ι)) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, K.α_nat1]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 (K.comp1 algC.m ι2))) (K.α (K.tensObj D D) D D)))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, K.α_nat1]))) := by
    rw [qT, qT, α_nat2_lwhisker_eq pm.hom (K.id2 ι) (K.id2 ι)]
    simp only [K.lwhisker_vcomp, qC, qf]
    rw [qb, K.tensTwo_id2, K.lwhisker_id2, zh]
    simp only [ι2, zB, qy, K.lwhisker_vcomp, qC,
      K.rwhisker_vcomp, qG, qZ, K.vcomp_assoc, qB,
      qA]
  have hhiR : K.lwhisker (K.comp1 algC.m (K.tensHom algC.m (K.id1 C)))
      (K.tensTwo (K.tensTwo pm.hom (K.id2 ι)) (K.id2 ι)) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))
        (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.lwhisker algC.m (K.tensTwo pm.hom (K.id2 ι))) (K.id2 ι)))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))) := by
    rw [qT, qb, K.lwhisker_id2,
      qS _ (K.id1_comp1 ι)]
    simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
  rw [hhiL, hhiR] at hi
  rw [qL algC.assoc.hom (show K.tensHom (K.tensHom (K.comp1 ι mD) ι) ι = K.comp1 ι3 g_R2 by
        dsimp only [g_R2, ι3, ι2]
        rw [K.tensHom_comp1, K.comp1_id1, K.tensHom_comp1, K.comp1_id1]),
    qL algC.assoc.hom (show K.tensHom (K.tensHom (K.comp1 algC.m ι2) ι) ι =
        K.comp1 (K.tensHom (K.tensHom algC.m (K.id1 C)) (K.id1 C)) ι4 by
        dsimp only [ι4, ι3, ι2]
        rw [K.tensHom_comp1, K.id1_comp1, K.tensHom_comp1, K.id1_comp1])] at hi
  simp only [K.vcomp_assoc, qA] at hi
  have h1 := (qF _ _ _).mp hi
  rw [← K.vcomp_assoc (K.lwhisker algC.m _),
    ← K.vcomp_assoc (K.vcomp (K.lwhisker algC.m _) _)] at h1
  have h2 := (qM _ _ _).mp h1
  have h3 := congrArg (fun x => K.vcomp x rest) h2
  simpa only [K.vcomp_assoc, qB, qA] using h3

private lemma algD_pentagon {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C) (ff : FullyFaithfulData K ι)
    (mD : K.Hom (K.tensObj D D) D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι))) :
    K.vcomp
      (eqToTwo (show
          K.comp1 (K.comp1 mD (K.tensHom (K.id1 D) (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))))
            (K.comp1 (K.α D (K.tensObj D D) D) (K.tensHom (K.α D D D) (K.id1 D))) =
          K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD)
            (K.comp1 (K.tensHom (K.id1 D) (K.tensHom (K.id1 D) mD))
              (K.comp1 (K.α D D (K.tensObj D D)) (K.α (K.tensObj D D) D D)))) by
          rw [← K.pentagon1 D D D D]
          rw [K.comp1_assoc mD, ← K.comp1_assoc (K.tensHom (K.id1 D) mD)
          (K.tensHom (K.id1 D) (K.tensHom (K.id1 D) mD))]
          rw [K.tensHom_comp1, K.id1_comp1]
          rw [← K.comp1_assoc (K.tensHom (K.id1 D) (K.comp1 mD (K.tensHom (K.id1 D) mD)))
          (K.tensHom (K.id1 D) (K.α D D D))]
          rw [K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
      (K.vcomp
        (K.rwhisker (K.lwhisker mD (K.tensTwo (K.id2 (K.id1 D)) (qx algC ι ff mD pm).hom))
          (K.comp1 (K.α D (K.tensObj D D) D) (K.tensHom (K.α D D D) (K.id1 D))))
        (K.vcomp
          (eqToTwo (by
          simp only [K.comp1_assoc]
          congr 1
          rw [← K.comp1_assoc (K.α D D D), K.α_nat1 (K.id1 D) mD (K.id1 D),
          K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 D) mD), K.tensHom_comp1, K.id1_comp1]))
          (K.vcomp
            (K.rwhisker (qx algC ι ff mD pm).hom
              (K.comp1 (K.tensHom (K.tensHom (K.id1 D) mD) (K.id1 D))
                (K.tensHom (K.α D D D) (K.id1 D))))
            (K.vcomp
              (eqToTwo (by
          rw [K.comp1_assoc mD, ← K.comp1_assoc (K.tensHom mD (K.id1 D)), K.tensHom_comp1, K.id1_comp1,
          K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
              (K.vcomp
                (K.lwhisker mD (K.tensTwo (qx algC ι ff mD pm).hom (K.id2 (K.id1 D))))
                (eqToTwo (show
          K.comp1 mD (K.comp1 (K.tensHom mD (K.id1 D)) (K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D))) =
          K.comp1 mD (K.tensHom (K.comp1 mD (K.tensHom mD (K.id1 D))) (K.id1 D)) by
          rw [K.tensHom_comp1, K.id1_comp1]))))))) =
    K.vcomp
      (eqToTwo (by
          rw [K.comp1_assoc mD, K.comp1_assoc (K.tensHom (K.id1 D) mD)]
          rw [← K.comp1_assoc (K.α D D D) (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD)]
          rw [K.α_nat1 (K.id1 D) (K.id1 D) mD]
          rw [K.comp1_assoc (K.tensHom (K.id1 D) (K.tensHom (K.id1 D) mD))]))
      (K.vcomp
        (K.rwhisker (qx algC ι ff mD pm).hom
          (K.comp1 (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD) (K.α (K.tensObj D D) D D)))
        (K.vcomp
          (eqToTwo (by
          simp only [K.comp1_assoc]
          congr 1
          rw [K.α_nat1 mD (K.id1 D) (K.id1 D), ← K.comp1_assoc (K.tensHom (K.id1 D) mD),
          K.tensHom_comp1, K.id1_comp1, K.tensHom_id1, K.comp1_id1]
          rw [← K.comp1_assoc (K.tensHom mD (K.id1 D)), K.tensHom_comp1,
          K.comp1_id1, K.id1_comp1]))
          (K.vcomp
            (K.rwhisker (qx algC ι ff mD pm).hom (K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D)))
            (eqToTwo (by
          rw [K.comp1_assoc]))))) := by
  apply qv ff
  let ι2 := K.tensHom ι ι
  let ι3 := K.tensHom ι2 ι
  let ι4 := K.tensHom ι3 ι
  let aD := (qx algC ι ff mD pm).hom
  let α_top := K.comp1 (K.α D (K.tensObj D D) D) (K.tensHom (K.α D D D) (K.id1 D))
  let g_L2 := K.comp1 (K.tensHom (K.tensHom (K.id1 D) mD) (K.id1 D)) (K.tensHom (K.α D D D) (K.id1 D))
  let g_R1 := K.comp1 (K.tensHom (K.tensHom (K.id1 D) (K.id1 D)) mD) (K.α (K.tensObj D D) D D)
  let g_R2 := K.tensHom (K.tensHom mD (K.id1 D)) (K.id1 D)
  have haD_spec : K.lwhisker ι aD = (qp algC ι mD pm).hom := by
    exact ff.lwhisker_reflect (qp algC ι mD pm).hom
  have hconj : ∀ {X : K.Obj} {f g : K.Hom X (K.tensObj D D)} (σ : K.TwoHom f g),
      K.lwhisker ι (K.lwhisker mD σ) =
      K.vcomp (eqToTwo (K.comp1_assoc ι mD g))
        (K.vcomp (K.rwhisker pm.inv g)
          (K.vcomp (eqToTwo (K.comp1_assoc algC.m ι2 g).symm)
            (K.vcomp (K.lwhisker algC.m (K.lwhisker ι2 σ))
              (K.vcomp (eqToTwo (K.comp1_assoc algC.m ι2 f))
                (K.vcomp (K.rwhisker pm.hom f) (eqToTwo (K.comp1_assoc ι mD f).symm)))))) := by
    intro X f g σ
    have h1 := K.interchange pm.hom σ
    have h2 := congrArg (fun x => K.vcomp (eqToTwo (K.comp1_assoc ι mD g))
      (K.vcomp (K.rwhisker pm.inv g) x)) h1
    have hL : K.vcomp (eqToTwo (K.comp1_assoc ι mD g))
        (K.vcomp (K.rwhisker pm.inv g)
          (K.vcomp (K.rwhisker pm.hom g) (K.lwhisker (K.comp1 ι mD) σ))) =
        K.vcomp (K.lwhisker ι (K.lwhisker mD σ)) (eqToTwo (K.comp1_assoc ι mD f)) := by
      rw [← K.vcomp_assoc (K.rwhisker pm.inv g), ← K.rwhisker_vcomp, pm.inv_hom,
        K.rwhisker_id2, K.id2_vcomp, qT,
        ← K.vcomp_assoc (eqToTwo _), qB, ql, K.id2_vcomp]
    rw [hL, qT] at h2
    have h3 := (qM _ _ _).mp h2.symm
    simpa only [K.vcomp_assoc, qB, qA] using h3
  -- Expand K.lwhisker ι on both sides
  simp only [K.lwhisker_vcomp, qC]
  -- Helper to expand K.lwhisker ι (K.rwhisker aD h) for any h
  have hrw_aD : ∀ {X : K.Obj} (h : K.Hom X (K.tensObj (K.tensObj D D) D)),
      K.lwhisker ι (K.rwhisker aD h) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc]))
        (K.vcomp (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) h))
          (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, qD]))
            (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.comp1 (K.α D D D) h)))
              (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, comp1_α_nat1_assoc]))
                (K.vcomp (K.rwhisker algC.assoc.hom (K.comp1 ι3 h))
                  (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD]))
                    (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) h))
                      (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, qD]))
                        (K.vcomp (K.rwhisker pm.hom (K.comp1 (K.tensHom mD (K.id1 D)) h))
                          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc]))))))))))) := by
    intro X h
    rw [qf, haD_spec]
    dsimp only [qp, qH, qI, qU, qX,
      qj, zL, qr]
    simp only [ι3, ι2, K.rwhisker_vcomp, qG, qc, qZ,
      K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
  -- Expand L1 inner: K.lwhisker ι2 (K.tensTwo (K.id2 (K.id1 D)) aD)
  have hL1_inner : K.lwhisker ι2 (K.tensTwo (K.id2 (K.id1 D)) aD) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_comp1]))
        (K.vcomp (K.tensTwo (K.id2 ι) (K.rwhisker pm.inv (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))))
          (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, qD]))
            (K.vcomp (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.α D D D))))
              (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, K.α_nat1]))
                (K.vcomp (K.tensTwo (K.id2 ι) (K.rwhisker algC.assoc.hom ι3))
                  (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))
                    (K.vcomp (K.tensTwo (K.id2 ι) (K.lwhisker algC.m (K.tensTwo pm.hom (K.id2 ι))))
                      (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_comp1]))
                        (K.vcomp (K.tensTwo (K.id2 ι) (K.rwhisker pm.hom (K.tensHom mD (K.id1 D))))
                          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_comp1]))))))))))) := by
    rw [qb, K.lwhisker_id2, haD_spec]
    dsimp only [qp, qH, qI, qU, qX,
      qj, zL, qr]
    rw [qW (K.comp1_id1 ι)]
    simp only [ι3, ι2, zF, qz, K.vcomp_assoc, qB, qA]
  -- Expand L3 inner: K.lwhisker ι2 (K.tensTwo aD (K.id2 (K.id1 D)))
  have hL3_inner : K.lwhisker ι2 (K.tensTwo aD (K.id2 (K.id1 D))) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_comp1]))
        (K.vcomp (K.tensTwo (K.rwhisker pm.inv (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) (K.id2 ι))
          (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, qD]))
            (K.vcomp (K.tensTwo (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.α D D D))) (K.id2 ι))
              (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, qD, K.α_nat1]))
                (K.vcomp (K.tensTwo (K.rwhisker algC.assoc.hom ι3) (K.id2 ι))
                  (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))
                    (K.vcomp (K.tensTwo (K.lwhisker algC.m (K.tensTwo pm.hom (K.id2 ι))) (K.id2 ι))
                      (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_comp1]))
                        (K.vcomp (K.tensTwo (K.rwhisker pm.hom (K.tensHom mD (K.id1 D))) (K.id2 ι))
                          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_comp1]))))))))))) := by
    rw [qb, K.lwhisker_id2, haD_spec]
    dsimp only [qp, qH, qI, qU, qX,
      qj, zL, qr]
    rw [qS _ (K.comp1_id1 ι)]
    simp only [ι3, ι2, zB, qy, K.vcomp_assoc, qB, qA]
  -- Expand L1, L2, L3, R1, R2
  rw [qf, hconj (K.tensTwo (K.id2 (K.id1 D)) aD), hL1_inner,
    hrw_aD g_L2, hconj (K.tensTwo aD (K.id2 (K.id1 D))), hL3_inner,
    hrw_aD g_R1, hrw_aD g_R2]
  simp only [K.lwhisker_vcomp, qC, K.rwhisker_vcomp, qG,
    qc, qZ,
    K.vcomp_assoc, qB, qA]
  -- Step A: Cancel the 4 adjacent pm.hom/pm.inv pairs on LHS
  -- Pair 1 (L1 outer pm.hom with L2 outer pm.inv):
  have heq_p1 : K.comp1 (K.tensHom (K.id1 D) (K.comp1 mD (K.tensHom mD (K.id1 D)))) α_top =
      K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_L2 := by
    dsimp only [α_top, g_L2]
    simp only [K.comp1_assoc]
    rw [← K.comp1_assoc (K.α D D D), K.α_nat1 (K.id1 D) mD (K.id1 D),
      K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 D) mD), K.tensHom_comp1, K.id1_comp1]
  have hcancel_p1 : ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
      (rest : K.TwoHom h_start (K.comp1 (K.comp1 algC.m ι2) (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_L2))),
      K.vcomp (K.rwhisker pm.hom (K.comp1 (K.tensHom (K.id1 D) (K.comp1 mD (K.tensHom mD (K.id1 D)))) α_top))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) heq_p1.symm))
          (K.vcomp (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_L2)) rest)) =
      K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 algC.m ι2)) heq_p1.symm)) rest := by
    intro h_start rest
    have hc : K.vcomp (K.rwhisker pm.hom (K.comp1 (K.tensHom (K.id1 D) (K.comp1 mD (K.tensHom mD (K.id1 D)))) α_top))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) heq_p1.symm))
          (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_L2))) =
        eqToTwo (congrArg (K.comp1 (K.comp1 algC.m ι2)) heq_p1.symm) := by
      rw [qL pm.hom heq_p1]
      simp only [K.vcomp_assoc, qA, ql, K.id2_vcomp]
      rw [← K.rwhisker_vcomp, pm.hom_inv, K.rwhisker_id2]
      rw [K.vcomp_id2]
    have h := congrArg (fun x => K.vcomp x rest) hc
    simpa only [K.vcomp_assoc, qB, qA] using h
  -- Pair 2 (L1e with L2b):
  have hα_L2 : K.comp1 (K.tensHom (K.id1 D) (K.tensHom mD (K.id1 D))) α_top = K.comp1 (K.α D D D) g_L2 := by
    dsimp only [α_top, g_L2]
    rw [← K.comp1_assoc (K.tensHom (K.id1 D) (K.tensHom mD (K.id1 D))),
      ← K.α_nat1 (K.id1 D) mD (K.id1 D), K.comp1_assoc]
  have heq_p2_L : K.comp1 (K.tensHom ι (K.comp1 ι mD)) (K.comp1 (K.α D D D) g_L2) =
      K.comp1 (K.tensHom ι (K.comp1 (K.comp1 ι mD) (K.tensHom mD (K.id1 D)))) α_top := by
    rw [← hα_L2, ← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]
  have heq_p2_R : K.comp1 (K.tensHom ι (K.comp1 algC.m ι2)) (K.comp1 (K.α D D D) g_L2) =
      K.comp1 (K.tensHom ι (K.comp1 (K.comp1 algC.m ι2) (K.tensHom mD (K.id1 D)))) α_top := by
    rw [← hα_L2, ← K.comp1_assoc, K.tensHom_comp1, K.comp1_id1]
  have hcancel_p2 : ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
      (rest : K.TwoHom h_start (K.comp1 algC.m (K.comp1 (K.tensHom ι (K.comp1 algC.m ι2)) (K.comp1 (K.α D D D) g_L2)))),
      K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker pm.hom (K.tensHom mD (K.id1 D)))) α_top))
        (K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) heq_p2_L))
          (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.comp1 (K.α D D D) g_L2))) rest)) =
      K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) heq_p2_R)) rest := by
    intro h_start rest
    have h1 : K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker pm.hom (K.tensHom mD (K.id1 D)))) α_top =
        K.vcomp (eqToTwo heq_p2_R)
          (K.vcomp (K.rwhisker (K.tensTwo (K.id2 ι) pm.hom) (K.comp1 (K.α D D D) g_L2))
            (eqToTwo heq_p2_L.symm)) := by
      rw [qL (K.tensTwo (K.id2 ι) pm.hom) hα_L2.symm,
        qo (K.tensTwo (K.id2 ι) pm.hom), qa, K.rwhisker_id2,
        qW (K.comp1_id1 ι) (K.rwhisker pm.hom _)]
      simp only [K.rwhisker_vcomp, qG, K.vcomp_assoc, qB,
        qA, ql, K.id2_vcomp, K.vcomp_id2]
    have hc : K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker pm.hom (K.tensHom mD (K.id1 D)))) α_top))
        (K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) heq_p2_L))
          (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.comp1 (K.α D D D) g_L2)))) =
        eqToTwo (congrArg (K.comp1 algC.m) heq_p2_R) := by
      rw [h1]
      simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qA, ql, K.id2_vcomp]
      rw [← K.lwhisker_vcomp, ← K.rwhisker_vcomp, ← K.tensTwo_vcomp, K.id2_vcomp, pm.hom_inv,
        K.tensTwo_id2, K.rwhisker_id2, K.lwhisker_id2]
      rw [K.vcomp_id2]
    have h := congrArg (fun x => K.vcomp x rest) hc
    simpa only [K.vcomp_assoc, qB, qA] using h
  -- Pair 3 (L2e with L3 outer pm.inv):
  have heq_p3 : K.comp1 (K.tensHom mD (K.id1 D)) g_L2 =
      K.tensHom (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) (K.id1 D) := by
    dsimp only [g_L2]
    rw [← K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]
  have hcancel_p3 : ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
      (rest : K.TwoHom h_start (K.comp1 (K.comp1 algC.m ι2)
        (K.tensHom (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) (K.id1 D)))),
      K.vcomp (K.rwhisker pm.hom (K.comp1 (K.tensHom mD (K.id1 D)) g_L2))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) heq_p3.symm))
          (K.vcomp (K.rwhisker pm.inv (K.tensHom (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) (K.id1 D))) rest)) =
      K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 algC.m ι2)) heq_p3.symm)) rest := by
    intro h_start rest
    have hc : K.vcomp (K.rwhisker pm.hom (K.comp1 (K.tensHom mD (K.id1 D)) g_L2))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) heq_p3.symm))
          (K.rwhisker pm.inv (K.tensHom (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) (K.id1 D)))) =
        eqToTwo (congrArg (K.comp1 (K.comp1 algC.m ι2)) heq_p3.symm) := by
      rw [qL pm.hom heq_p3]
      simp only [K.vcomp_assoc, qA, ql, K.id2_vcomp]
      rw [← K.rwhisker_vcomp, pm.hom_inv, K.rwhisker_id2]
      rw [K.vcomp_id2]
    have h := congrArg (fun x => K.vcomp x rest) hc
    simpa only [K.vcomp_assoc, qB, qA] using h
  -- Pair 4 (L2d with L3a):
  have heq_p4_L : K.comp1 (K.tensHom (K.comp1 ι mD) ι) g_L2 =
      K.tensHom (K.comp1 (K.comp1 ι mD) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) ι := by
    dsimp only [g_L2]
    rw [K.tensHom_comp1, K.id1_comp1, K.tensHom_comp1, K.comp1_id1]
  have heq_p4_R : K.comp1 (K.tensHom (K.comp1 algC.m ι2) ι) g_L2 =
      K.tensHom (K.comp1 (K.comp1 algC.m ι2) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) ι := by
    dsimp only [g_L2]
    rw [K.tensHom_comp1, K.id1_comp1, K.tensHom_comp1, K.comp1_id1]
  have hcancel_p4 : ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
      (rest : K.TwoHom h_start (K.comp1 algC.m
        (K.tensHom (K.comp1 (K.comp1 algC.m ι2) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) ι))),
      K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) g_L2))
        (K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) heq_p4_L.symm))
          (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.rwhisker pm.inv (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) (K.id2 ι))) rest)) =
      K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) heq_p4_R.symm)) rest := by
    intro h_start rest
    have h1 : K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) g_L2 =
        K.vcomp (eqToTwo heq_p4_R.symm)
          (K.vcomp (K.tensTwo (K.rwhisker pm.hom (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) (K.id2 ι))
            (eqToTwo heq_p4_L)) := by
      have hg : g_L2 = K.tensHom (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) (K.id1 D) := by
        dsimp only [g_L2]; rw [K.tensHom_comp1, K.id1_comp1]
      rw [qL (K.tensTwo pm.hom (K.id2 ι)) hg,
        qa, K.rwhisker_id2, qS _ (K.comp1_id1 ι)]
      simp only [K.vcomp_assoc, qB, qA]
    have hc : K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) g_L2))
        (K.vcomp (eqToTwo (congrArg (K.comp1 algC.m) heq_p4_L.symm))
          (K.lwhisker algC.m (K.tensTwo (K.rwhisker pm.inv (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) (K.id2 ι)))) =
        eqToTwo (congrArg (K.comp1 algC.m) heq_p4_R.symm) := by
      rw [h1]
      simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qA, ql, K.id2_vcomp]
      rw [← K.lwhisker_vcomp, ← K.tensTwo_vcomp, K.id2_vcomp, ← K.rwhisker_vcomp, pm.hom_inv,
        K.rwhisker_id2, K.tensTwo_id2, K.lwhisker_id2]
      rw [K.vcomp_id2]
    have h := congrArg (fun x => K.vcomp x rest) hc
    simpa only [K.vcomp_assoc, qB, qA] using h
  -- Pair R (R1e with R2a on RHS):
  have heq_pR : K.comp1 (K.tensHom mD (K.id1 D)) g_R1 =
      K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_R2 := by
    dsimp only [g_R1, g_R2]
    simp only [K.comp1_assoc]
    rw [K.α_nat1 mD (K.id1 D) (K.id1 D), ← K.comp1_assoc (K.tensHom (K.id1 D) mD),
      K.tensHom_comp1, K.id1_comp1, K.tensHom_id1, K.comp1_id1,
      ← K.comp1_assoc (K.tensHom mD (K.id1 D)), K.tensHom_comp1, K.comp1_id1, K.id1_comp1]
  have hcancel_pR : ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
      (rest : K.TwoHom h_start (K.comp1 (K.comp1 algC.m ι2) (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_R2))),
      K.vcomp (K.rwhisker pm.hom (K.comp1 (K.tensHom mD (K.id1 D)) g_R1))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) heq_pR.symm))
          (K.vcomp (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_R2)) rest)) =
      K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 algC.m ι2)) heq_pR.symm)) rest := by
    intro h_start rest
    have hc : K.vcomp (K.rwhisker pm.hom (K.comp1 (K.tensHom mD (K.id1 D)) g_R1))
        (K.vcomp (eqToTwo (congrArg (K.comp1 (K.comp1 ι mD)) heq_pR.symm))
          (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_R2))) =
        eqToTwo (congrArg (K.comp1 (K.comp1 algC.m ι2)) heq_pR.symm) := by
      rw [qL pm.hom heq_pR]
      simp only [K.vcomp_assoc, qA, ql, K.id2_vcomp]
      rw [← K.rwhisker_vcomp, pm.hom_inv, K.rwhisker_id2]
      rw [K.vcomp_id2]
    have h := congrArg (fun x => K.vcomp x rest) hc
    simpa only [K.vcomp_assoc, qB, qA] using h
  -- Apply the 5 cancellations immediately!
  rw [hcancel_p1]
  simp only [qA]
  rw [hcancel_p2]
  simp only [qA]
  rw [hcancel_p3]
  simp only [qA]
  rw [hcancel_p4]
  simp only [qA]
  rw [hcancel_pR]
  simp only [qA]
  -- Step B: Interchange (1d) past (2c) on LHS, then cancel with (3b)!
  rw [algD_pent_hint_mid_cancel algC ι mD pm]
  simp only [qA]
  -- Step C: On RHS, interchange R1d and R2b, then slide R2b up past R1c and R1d down past R2c!
  -- C1: Disjoint slots R1d and R2b
  rw [algD_pent_hint_disj algC ι mD pm]
  simp only [qA]
  -- C2: Slide R2b up past R1c (slot 3 pm.inv past algC.assoc.hom)
  rw [algD_pent_hint_R1 algC ι mD pm]
  simp only [qA]
  -- C3: Slide R1d down past R2c (slot 1 pm.hom past algC.assoc.hom)
  rw [algD_pent_hint_R2 algC ι mD pm]
  simp only [qA]
  -- Step D: Match the 2 outer top terms and 2 outer bottom terms, and apply algC.pentagon in the middle!
  -- Outer top 1: pm.inv
  have htop1_eq : K.comp1 (K.tensHom (K.id1 D) (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))) α_top =
      K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_R1 := by
    simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_id1, qD, comp1_α_nat1_id_left_assoc]; rw [tensHom_comp1_comp1_α_right]; simp only [K.comp1_assoc, K.pentagon1]
  have htop1 : K.rwhisker pm.inv (K.comp1 (K.tensHom (K.id1 D) (K.comp1 mD (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))) α_top) =
      K.vcomp (eqToTwo (by rw [htop1_eq]))
        (K.vcomp (K.rwhisker pm.inv (K.comp1 (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)) g_R1))
          (eqToTwo (by rw [htop1_eq]))) := by
    rw [qL pm.inv htop1_eq]
  -- Outer top 2: (1a) = R1b
  have hα_R1 : K.comp1 (K.tensHom (K.id1 D) (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D))) α_top =
      K.comp1 (K.α D D D) g_R1 := by
    simp +zetaDelta only [K.tensHom_id1, comp1_α_nat1_id_left_assoc]; rw [tensHom_comp1_α_right]; simp only [K.comp1_assoc, K.pentagon1]
  have htop2 : K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker pm.inv (K.comp1 (K.tensHom (K.id1 D) mD) (K.α D D D)))) α_top =
      K.vcomp (eqToTwo (by simp only [← hα_R1, K.comp1_assoc, qD, K.comp1_id1]))
        (K.vcomp (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.comp1 (K.α D D D) g_R1))
          (eqToTwo (by simp only [← hα_R1, K.comp1_assoc, qD, K.comp1_id1]))) := by
    rw [qL (K.tensTwo (K.id2 ι) pm.inv) hα_R1.symm,
      qo (K.tensTwo (K.id2 ι) pm.inv), qa, K.rwhisker_id2,
      qW (K.comp1_id1 ι)]
    simp only [K.rwhisker_vcomp, qG, K.vcomp_assoc, qB, qA, qd, K.id2_vcomp, K.vcomp_id2]
  -- Outer bottom 2: (3e) = R2d
  have hbot2 : K.rwhisker (K.tensTwo pm.hom (K.id2 ι)) g_R2 =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_comp1]))
        (K.vcomp (K.tensTwo (K.rwhisker pm.hom (K.tensHom mD (K.id1 D))) (K.id2 ι))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.comp1_id1, K.tensHom_comp1]))) := by
    dsimp only [g_R2]
    rw [qa, K.rwhisker_id2, qS _ (K.comp1_id1 ι)]
    simp only [K.vcomp_assoc, qB, qA]
  -- Outer bottom 1: pm.hom
  have hbot1 : K.rwhisker pm.hom (K.comp1 (K.tensHom mD (K.id1 D)) g_R2) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.comp1_id1, K.tensHom_comp1]))
        (K.vcomp (K.rwhisker pm.hom (K.tensHom (K.comp1 mD (K.tensHom mD (K.id1 D))) (K.id1 D)))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))) := by
    rw [qL pm.hom (show K.comp1 (K.tensHom mD (K.id1 D)) g_R2 =
        K.tensHom (K.comp1 mD (K.tensHom mD (K.id1 D))) (K.id1 D) by
          dsimp only [g_R2]
          rw [K.tensHom_comp1, K.id1_comp1])]
  rw [htop1, htop2, hbot2, hbot1]
  simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
  -- Now the ONLY difference between LHS and RHS is algC.pentagon rwhiskered by ι4!
  have hpentC := congrArg (fun σ => K.rwhisker σ ι4) algC.pentagon
  simp only [K.rwhisker_vcomp, qG, qc] at hpentC
  -- Rewrite L1_C and L3_C in hpentC to match our exact terms!
  have hα4 : K.comp1 (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) ι4 =
      K.comp1 (K.tensHom ι ι3) α_top := by
    simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1, K.α_nat1]; rw [tensHom_comp1_α_left]; simp only [comp1_α_nat1_assoc]
  have hL1C_match : K.rwhisker (K.lwhisker algC.m (K.tensTwo (K.id2 (K.id1 C)) algC.assoc.hom))
      (K.comp1 (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) ι4) =
      K.vcomp (eqToTwo (by rw [hα4]; simp only [K.comp1_assoc, qD, K.id1_comp1]))
        (K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker algC.assoc.hom ι3)) α_top))
          (eqToTwo (by rw [hα4]; simp only [K.comp1_assoc, qD, K.id1_comp1]))) := by
    rw [qZ, qL (K.tensTwo (K.id2 (K.id1 C)) algC.assoc.hom) hα4,
      qo, qa, K.rwhisker_id2,
      qW (K.id1_comp1 ι)]
    simp only [K.rwhisker_vcomp, qG, K.lwhisker_vcomp, qC,
      K.vcomp_assoc, qB, qA]
  have hL3C_match : K.rwhisker (K.lwhisker algC.m (K.tensTwo algC.assoc.hom (K.id2 (K.id1 C)))) ι4 =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1, qD, K.α_nat1]))
        (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.rwhisker algC.assoc.hom ι3) (K.id2 ι)))
          (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))) := by
    dsimp only [ι4]
    rw [qZ, qa, K.rwhisker_id2,
      qS _ (K.id1_comp1 ι)]
    simp only [K.lwhisker_vcomp, qC, K.vcomp_assoc, qB, qA]
  rw [hL1C_match, hL3C_match] at hpentC
  simp only [K.vcomp_assoc, qB, qA] at hpentC
  have hpentC' := (qF _ _ _).mp hpentC
  rw [← K.vcomp_assoc (K.lwhisker algC.m _),
    ← K.vcomp_assoc (K.vcomp (K.lwhisker algC.m _) _),
    ← K.vcomp_assoc (K.vcomp (K.vcomp (K.lwhisker algC.m _) _) _),
    ← K.vcomp_assoc (K.vcomp (K.vcomp (K.vcomp (K.lwhisker algC.m _) _) _) _)] at hpentC'
  have hpentC2 := (qM _ _ _).mp hpentC'
  have hpent_rest : ∀ {h_start : K.Hom (K.tensObj (K.tensObj (K.tensObj D D) D) D) C}
      (rest : K.TwoHom h_start (K.comp1 algC.m (K.tensHom (K.comp1 (K.comp1 algC.m (K.tensHom algC.m (K.id1 C))) ι3) ι))),
      K.vcomp (K.lwhisker algC.m (K.rwhisker (K.tensTwo (K.id2 ι) (K.rwhisker algC.assoc.hom ι3)) α_top))
        (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1, qD, K.α_nat1]; rw [tensHom_comp1_α_left]; simp only [comp1_α_nat1_assoc]; simp +zetaDelta only [K.id1_comp1, qD]))
          (K.vcomp (K.rwhisker algC.assoc.hom
              (K.comp1 (K.comp1 (K.tensHom (K.tensHom (K.id1 C) algC.m) (K.id1 C)) (K.tensHom (K.α C C C) (K.id1 C))) ι4))
            (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1, qD, K.α_nat1]))
              (K.vcomp (K.lwhisker algC.m (K.tensTwo (K.rwhisker algC.assoc.hom ι3) (K.id2 ι))) rest)))) =
      K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_id1, qD, K.α_nat1, comp1_α_nat1_assoc]; rw [tensHom_comp1_comp1_α_right]; simp only [K.comp1_assoc, K.pentagon1]))
        (K.vcomp (K.rwhisker algC.assoc.hom
            (K.comp1 (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) algC.m) (K.α (K.tensObj C C) C C)) ι4))
          (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_id1, K.tensHom_comp1, qD, K.α_nat1]))
            (K.vcomp (K.rwhisker algC.assoc.hom (K.comp1 (K.tensHom (K.tensHom algC.m (K.id1 C)) (K.id1 C)) ι4))
              (K.vcomp (eqToTwo (by simp +zetaDelta only [K.comp1_assoc, K.id1_comp1, K.tensHom_comp1]))
                rest)))) := by
    intro h_start rest
    have h := congrArg (fun x => K.vcomp x rest) hpentC2
    simpa only [K.vcomp_assoc, qB, qA] using h
  rw [hpent_rest]
  simp only [qA, α_top, ι4, ι3, ι2]

end AlgDPentagonHom1

private abbrev zC {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C) (ff : FullyFaithfulData K ι)
    (mD : K.Hom (K.tensObj D D) D) (uD : K.Hom K.tensUnit D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι)))
    (pu : TwoIso K (K.comp1 ι uD) algC.u) : PseudoAlgebra K D where
  m := mD
  u := uD
  assoc := qx algC ι ff mD pm
  unitL := zX algC ι ff mD uD pm pu
  unitR := zW algC ι ff mD uD pm pu
  pentagon := algD_pentagon algC ι ff mD pm
  triangle := algD_triangle algC ι ff mD uD pm pu

private lemma zQ {K : MonoidalTwoCat} {D C : K.Obj}
    (algC : PseudoAlgebra K C) (ι : K.Hom D C) (ff : FullyFaithfulData K ι)
    (mD : K.Hom (K.tensObj D D) D) (uD : K.Hom K.tensUnit D)
    (pm : TwoIso K (K.comp1 ι mD) (K.comp1 algC.m (K.tensHom ι ι)))
    (pu : TwoIso K (K.comp1 ι uD) algC.u) :
    IsStrongAlgMorphism K (zC algC ι ff mD uD pm pu) algC ι pm pu := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [zC, qx, zK]
    rw [ff.lwhisker_reflect]
    dsimp only [qp, qH, qI, qU, qX,
      qj, zL, qr]
    simp only [qA, ql, K.id2_vcomp]
  · dsimp only [zC, zX, zK]
    rw [ff.lwhisker_reflect]
    rfl
  · dsimp only [zC, zW, zK]
    rw [ff.lwhisker_reflect]
    rfl

/-! ### Section 5: Concrete Separating Witness (`RelCo`) -/

private inductive BaseObj : Type
  | unit : BaseObj
  | int : BaseObj
  | nat : BaseObj
  | prod : BaseObj → BaseObj → BaseObj

private abbrev BaseObj.carrier : BaseObj → Type
  | .unit => Unit
  | .int => Int
  | .nat => Nat
  | .prod X Y => X.carrier × Y.carrier

private abbrev BaseObj.le : (X : BaseObj) → X.carrier → X.carrier → Prop
  | .unit => fun _ _ => True
  | .int => fun a b => a ≤ b
  | .nat => fun a b => a ≤ b
  | .prod X Y => fun p q => X.le p.1 q.1 ∧ Y.le p.2 q.2

private abbrev RelCo : MonoidalTwoCat where
  Obj := BaseObj
  Hom X Y := X.carrier → Y.carrier → Prop
  TwoHom R S := PLift (∀ x y, S x y → R x y)
  id1 X := fun x y => x = y
  comp1 S R := fun x z => ∃ y, R x y ∧ S y z
  comp1_assoc h g f := by
    funext x w
    apply propext
    constructor
    · rintro ⟨y, hxy, z, hyz, hzw⟩; exact ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
    · rintro ⟨z, ⟨y, hxy, hyz⟩, hzw⟩; exact ⟨y, hxy, z, hyz, hzw⟩
  id1_comp1 f := by
    funext x y; apply propext
    constructor
    · rintro ⟨z, hxz, rfl⟩; exact hxz
    · intro h; exact ⟨y, h, rfl⟩
  comp1_id1 f := by
    funext x y; apply propext
    constructor
    · rintro ⟨z, rfl, hzy⟩; exact hzy
    · intro h; exact ⟨x, rfl, h⟩
  id2 _ := ⟨fun _ _ h => h⟩
  vcomp β α := ⟨fun x y h => α.down x y (β.down x y h)⟩
  vcomp_assoc _ _ _ := rfl
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  lwhisker g := fun α => ⟨fun x z ⟨y, hxy, hyz⟩ => ⟨y, α.down x y hxy, hyz⟩⟩
  rwhisker := fun β f => ⟨fun x z ⟨y, hxy, hyz⟩ => ⟨y, hxy, β.down y z hyz⟩⟩
  lwhisker_id2 _ _ := rfl
  lwhisker_vcomp := by intros; rfl
  rwhisker_id2 _ _ := rfl
  rwhisker_vcomp _ _ _ := rfl
  interchange _ _ := rfl
  lwhisker_id1 _ := rfl
  rwhisker_id1 _ := rfl
  lwhisker_comp1 := by intros; rfl
  rwhisker_comp1 _ _ _ := rfl
  whisker_assoc := by intros; rfl
  tensObj X Y := .prod X Y
  tensUnit := .unit
  tensHom R S := fun p q => R p.1 q.1 ∧ S p.2 q.2
  tensTwo α β := ⟨fun p q ⟨h1, h2⟩ => ⟨α.down _ _ h1, β.down _ _ h2⟩⟩
  tensHom_id1 X Y := by
    funext p q; apply propext
    exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  tensHom_comp1 g1 f1 g2 f2 := by
    funext p r; apply propext
    constructor
    · rintro ⟨⟨q1, q2⟩, ⟨hf1, hf2⟩, ⟨hg1, hg2⟩⟩; exact ⟨⟨q1, hf1, hg1⟩, ⟨q2, hf2, hg2⟩⟩
    · rintro ⟨⟨q1, hf1, hg1⟩, ⟨q2, hf2, hg2⟩⟩; exact ⟨(q1, q2), ⟨hf1, hf2⟩, ⟨hg1, hg2⟩⟩
  tensTwo_id2 _ _ := rfl
  tensTwo_vcomp _ _ _ _ := rfl
  tensTwo_lwhisker := by intros; rfl
  tensTwo_rwhisker := by intros; rfl
  α _ _ _ := fun p q => p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2
  αInv _ _ _ := fun p q => p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2
  α_αInv _ _ _ := by
    funext p q; apply propext
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨h1, h2, h3⟩, ⟨k1, k2, k3⟩⟩
      exact Prod.ext (h1.trans k1) (Prod.ext (h2.trans k2) (h3.trans k3))
    · rintro rfl; exact ⟨((p.1, p.2.1), p.2.2), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  αInv_α _ _ _ := by
    funext p q; apply propext
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨h1, h2, h3⟩, ⟨k1, k2, k3⟩⟩
      exact Prod.ext (Prod.ext (h1.trans k1) (h2.trans k2)) (h3.trans k3)
    · rintro rfl; exact ⟨(p.1.1, p.1.2, p.2), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  lu _ := fun p q => p.2 = q
  luInv _ := fun p q => p = q.2
  lu_luInv _ := by
    funext p q; apply propext
    constructor
    · rintro ⟨⟨_, b⟩, h1, h2⟩; exact h1.trans h2
    · rintro rfl; exact ⟨((), p), rfl, rfl⟩
  luInv_lu _ := by
    funext p q; apply propext
    constructor
    · rintro ⟨b, h1, h2⟩; exact Prod.ext rfl (h1.trans h2)
    · rintro rfl; exact ⟨p.2, rfl, rfl⟩
  ρ _ := fun p q => p.1 = q
  ρInv _ := fun p q => p = q.1
  ρ_ρInv _ := by
    funext p q; apply propext
    constructor
    · rintro ⟨⟨a, _⟩, h1, h2⟩; exact h1.trans h2
    · rintro rfl; exact ⟨(p, ()), rfl, rfl⟩
  ρInv_ρ _ := by
    funext p q; apply propext
    constructor
    · rintro ⟨a, h1, h2⟩; exact Prod.ext (h1.trans h2) rfl
    · rintro rfl; exact ⟨p.1, rfl, rfl⟩
  α_nat1 f g h := by
    funext p q; apply propext
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨⟨hf, hg⟩, hh⟩, ⟨rfl, rfl, rfl⟩⟩
      exact ⟨(p.1.1, p.1.2, p.2), ⟨rfl, rfl, rfl⟩, ⟨hf, hg, hh⟩⟩
    · rintro ⟨⟨a, b, c⟩, ⟨rfl, rfl, rfl⟩, ⟨hf, hg, hh⟩⟩
      exact ⟨((q.1, q.2.1), q.2.2), ⟨⟨hf, hg⟩, hh⟩, ⟨rfl, rfl, rfl⟩⟩
  α_nat2 _ _ _ := rfl
  lu_nat1 f := by
    funext p q; apply propext
    constructor
    · rintro ⟨⟨u, b⟩, ⟨_, hf⟩, rfl⟩; exact ⟨p.2, rfl, hf⟩
    · rintro ⟨a, rfl, hf⟩; exact ⟨((), q), ⟨rfl, hf⟩, rfl⟩
  lu_nat2 _ := rfl
  ρ_nat1 f := by
    funext p q; apply propext
    constructor
    · rintro ⟨⟨a, u⟩, ⟨hf, _⟩, rfl⟩; exact ⟨p.1, rfl, hf⟩
    · rintro ⟨a, rfl, hf⟩; exact ⟨(q, ()), ⟨hf, rfl⟩, rfl⟩
  ρ_nat2 _ := rfl
  pentagon1 _ _ _ _ := by
    funext ⟨⟨⟨a, b⟩, c⟩, d⟩ ⟨a', b', c', d'⟩; apply propext
    constructor
    · rintro ⟨⟨x1, x2, x3⟩, ⟨⟨⟨y1, y2, y3⟩, y4⟩, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
      exact ⟨((a, b), c, d), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨⟨⟨x1, x2⟩, x3, x4⟩, ⟨h12, h3, h4⟩, ⟨k1, k2, k34⟩⟩
      have ha : a = a' := (congrArg Prod.fst h12).trans k1
      have hb : b = b' := (congrArg Prod.snd h12).trans k2
      have hc : c = c' := h3.trans (congrArg Prod.fst k34)
      have hd : d = d' := h4.trans (congrArg Prod.snd k34)
      exact ⟨(a, (b, c), d), ⟨((a, b, c), d), ⟨⟨rfl, rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, ⟨ha, hb, hc, hd⟩⟩
  triangle1 _ _ := by
    funext ⟨⟨a, u⟩, b⟩ ⟨a', b'⟩; apply propext
    constructor
    · rintro ⟨⟨x1, x2, x3⟩, ⟨h1, _, h3⟩, ⟨k1, k3⟩⟩
      exact ⟨h1.trans k1, h3.trans k3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨(a, (), b), ⟨rfl, rfl, rfl⟩, ⟨h1, h3⟩⟩

private def IsMonotone {X Y : RelCo.Obj} (R : RelCo.Hom X Y) : Prop :=
  ∀ x₁ x₂ y₁ y₂, X.le x₁ x₂ → R x₁ y₁ → R x₂ y₂ → Y.le y₁ y₂

private theorem part2_witness :
    ∃ (K : MonoidalTwoCat)
      (IsContinuous : ∀ {A B : K.Obj}, K.Hom A B → Prop)
      (C D : K.Obj)
      (coalg : PseudoCoalgebra K C)
      (m : K.Hom (K.tensObj C C) C)
      (u : K.Hom K.tensUnit C)
      (_adjΔ : Adjunction K coalg.Δ m)
      (_adjε : Adjunction K coalg.ε u)
      (ι : K.Hom D C)
      (_ff : FullyFaithfulData K ι)
      (mD : K.Hom (K.tensObj D D) D)
      (uD : K.Hom K.tensUnit D)
      (_pm : TwoIso K (K.comp1 ι mD) (K.comp1 m (K.tensHom ι ι)))
      (_pu : TwoIso K (K.comp1 ι uD) u),
      ¬ IsContinuous m ∧
      ¬ IsSubCoalgebra K coalg ι ∧
      IsContinuous mD ∧
      IsContinuous uD := by
  let Δ : RelCo.Hom .int (.prod .int .int) := fun z p => z = p.1 * p.2
  let ε : RelCo.Hom .int .unit := fun z _ => z = 1
  let coalg : PseudoCoalgebra RelCo .int := {
    Δ := Δ
    ε := ε
    coassoc := {
      hom := ⟨fun z ⟨a, b, c⟩ ⟨⟨x, y⟩, hxy, hx, hy⟩ =>
        ⟨((a, b), c), ⟨(a * b, c), by
          change z = a * b * c
          change z = x * y at hxy
          change x = a at hx
          change y = b * c at hy
          rw [hxy, hx, hy, Int.mul_assoc], rfl, rfl⟩, rfl, rfl, rfl⟩⟩
      inv := ⟨fun z ⟨a, b, c⟩ ⟨⟨⟨x, y⟩, w⟩, ⟨⟨p, q⟩, hpq, h1, h2⟩, hxa, hyb, hwc⟩ =>
        ⟨(a, b * c), by
          change z = a * (b * c)
          change z = p * q at hpq
          change p = x * y at h1
          change q = w at h2
          change x = a at hxa
          change y = b at hyb
          change w = c at hwc
          rw [hpq, h1, h2, hxa, hyb, hwc, Int.mul_assoc], rfl, rfl⟩⟩
      hom_inv := rfl
      inv_hom := rfl
    }
    counitL := {
      hom := ⟨fun z w hz => by
        subst hz
        exact ⟨((), z), ⟨(1, z), (Int.one_mul z).symm, rfl, rfl⟩, rfl⟩⟩
      inv := ⟨fun z w ⟨⟨_, y⟩, ⟨⟨a, b⟩, hz, ha, hb⟩, hy⟩ => by
        change a = 1 at ha
        change b = y at hb
        change y = w at hy
        rw [hz, ha, Int.one_mul, hb, hy]⟩
      hom_inv := rfl
      inv_hom := rfl
    }
    counitR := {
      hom := ⟨fun z w hz => by
        subst hz
        exact ⟨(z, ()), ⟨(z, 1), (Int.mul_one z).symm, rfl, rfl⟩, rfl⟩⟩
      inv := ⟨fun z w ⟨⟨x, _⟩, ⟨⟨a, b⟩, hz, ha, hb⟩, hx⟩ => by
        change a = x at ha
        change b = 1 at hb
        change x = w at hx
        rw [hz, hb, Int.mul_one, ha, hx]⟩
      hom_inv := rfl
      inv_hom := rfl
    }
    pentagon := rfl
    triangle := rfl
  }
  let m : RelCo.Hom (.prod .int .int) .int := fun p z => p.1 * p.2 = z
  let u : RelCo.Hom .unit .int := fun _ z => 1 = z
  let adjΔ : Adjunction RelCo coalg.Δ m := {
    unit := ⟨fun x y ⟨⟨a, b⟩, h1, h2⟩ => h1.trans h2⟩
    counit := ⟨fun ⟨a, b⟩ ⟨c, d⟩ h => by
      cases h
      exact ⟨a * b, rfl, rfl⟩⟩
    left_triangle := rfl
    right_triangle := rfl
  }
  let adjε : Adjunction RelCo coalg.ε u := {
    unit := ⟨fun x y ⟨_, h1, h2⟩ => h1.trans h2⟩
    counit := ⟨fun _ _ _ => ⟨1, rfl, rfl⟩⟩
    left_triangle := rfl
    right_triangle := rfl
  }
  let ι : RelCo.Hom .nat .int := fun n z => (n : Int) = z
  let ff : FullyFaithfulData RelCo ι := {
    reflect := fun τ => ⟨fun x n hn => by
      have ⟨m, hm, heq⟩ := τ.down x (n : Int) ⟨n, hn, rfl⟩
      have hmn : m = n := Int.ofNat.inj heq
      subst hmn
      exact hm⟩
    lwhisker_reflect := fun ⟨_⟩ => rfl
    reflect_lwhisker := fun ⟨_⟩ => rfl
  }
  let mD : RelCo.Hom (.prod .nat .nat) .nat := fun p n => p.1 * p.2 = n
  let uD : RelCo.Hom .unit .nat := fun _ n => 1 = n
  let pm : TwoIso RelCo (RelCo.comp1 ι mD) (RelCo.comp1 m (RelCo.tensHom ι ι)) := {
    hom := ⟨fun ⟨a, b⟩ z ⟨⟨za, zb⟩, ⟨ha, hb⟩, hmul⟩ =>
      ⟨a * b, rfl, by change ((a * b : Nat) : Int) = z; rw [Int.natCast_mul, ha, hb, hmul]⟩⟩
    inv := ⟨fun ⟨a, b⟩ z ⟨n, hmul, hz⟩ =>
      ⟨((a : Int), (b : Int)), ⟨rfl, rfl⟩, by
        change (a : Int) * (b : Int) = z
        rw [← Int.natCast_mul, hmul, hz]⟩⟩
    hom_inv := rfl
    inv_hom := rfl
  }
  let pu : TwoIso RelCo (RelCo.comp1 ι uD) u := {
    hom := ⟨fun _ z hz => ⟨1, rfl, hz⟩⟩
    inv := ⟨fun _ z ⟨n, h1, hz⟩ => by rw [← hz, ← h1]; rfl⟩
    hom_inv := rfl
    inv_hom := rfl
  }
  refine ⟨RelCo, @IsMonotone, .int, .nat, coalg, m, u, adjΔ, adjε, ι, ff, mD, uD, pm, pu, ?_, ?_, ?_, ?_⟩
  · intro hmono
    have hle : (1 : Int) ≤ 0 :=
      hmono ((-1 : Int), (-1 : Int)) ((0 : Int), (-1 : Int)) 1 0
        ⟨by decide, by decide⟩ rfl rfl
    exact absurd hle (by decide)
  · rintro ⟨ΔD, ⟨iso⟩⟩
    have h1 : (RelCo.comp1 coalg.Δ ι) (1 : Nat) ((-1 : Int), (-1 : Int)) :=
      ⟨(1 : Int), rfl, rfl⟩
    have ⟨⟨n1, _⟩, _, ⟨hn1, _⟩⟩ := iso.inv.down 1 ((-1 : Int), (-1 : Int)) h1
    change Int.ofNat n1 = Int.negSucc 0 at hn1
    cases hn1
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ n1 n2 ⟨ha, hb⟩ h1 h2
    change a1 * b1 = n1 at h1
    change a2 * b2 = n2 at h2
    rw [← h1, ← h2]
    exact Nat.mul_le_mul ha hb
  · intro _ _ n1 n2 _ h1 h2
    change 1 = n1 at h1
    change 1 = n2 at h2
    rw [← h1, ← h2]

private lemma solution_proof : type_of% @OMA.S_mo_331519.main := by
  refine ⟨?_, part2_witness⟩
  intro K IsContinuous C D coalg m u adjΔ adjε ι ff mD uD pm pu
  let algC : PseudoAlgebra K C := coalgebraToAlgebra coalg adjΔ adjε
  let algD : PseudoAlgebra K D := zC algC ι ff mD uD pm pu
  refine ⟨algC, algD, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, zQ algC ι ff mD uD pm pu⟩, ?_, id⟩
  intro algD' hCm hCu hDm hDu hDm' hDu' hstrong
  cases algD' with
  | mk m' u' assoc' unitL' unitR' _ _ =>
    dsimp only [algD, zC] at hDm hDu hDm' hDu' hstrong ⊢
    subst hDm'
    subst hDu'
    rcases hstrong with ⟨ha', huL', huR'⟩
    rcases zQ algC ι ff m' u' pm pu with ⟨ha0, huL0, huR0⟩
    exact ⟨qv ff (vcomp_eqToTwo_cancel_left _ (ha0.trans ha'.symm)),
      qv ff (huL0.trans huL'.symm),
      qv ff (huR0.trans huR'.symm)⟩

end OMA.P_mo_331519

theorem OMA.solution : type_of% @OMA.S_mo_331519.main :=
  OMA.P_mo_331519.solution_proof
